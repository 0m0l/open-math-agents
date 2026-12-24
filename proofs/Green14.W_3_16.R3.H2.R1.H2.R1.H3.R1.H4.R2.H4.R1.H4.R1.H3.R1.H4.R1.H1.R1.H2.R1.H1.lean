import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R2.H4.R1.H4.R1.H3.R1.H4.R1.H1.R1.H2.R1.H1`: the innermost unequal reflection pair
is p = 111, the pairs inside p are folded, and the colouring extends one of 3 listed group(s) of fixed cells.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
The reflection step (`foldM`) reverses every lane.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1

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
    ClosedState 111 238 ((Nat.lor (Nat.lor (Nat.shiftLeft 1 110) (Nat.shiftLeft 1 118)) (Nat.shiftLeft 1 129)), (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 127) (Nat.shiftLeft 1 108)) (Nat.shiftLeft 1 105)) (Nat.shiftLeft 1 99))) ∧
    ClosedState 111 238 ((Nat.lor (Nat.lor (Nat.shiftLeft 1 110) (Nat.shiftLeft 1 118)) (Nat.shiftLeft 1 132)), (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 127) (Nat.shiftLeft 1 108)) (Nat.shiftLeft 1 105)) (Nat.shiftLeft 1 129))) ∧
    ClosedState 111 238 ((Nat.lor (Nat.lor (Nat.shiftLeft 1 110) (Nat.shiftLeft 1 118)) (Nat.shiftLeft 1 135)), (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 127) (Nat.shiftLeft 1 108)) (Nat.shiftLeft 1 105)) (Nat.shiftLeft 1 129)) (Nat.shiftLeft 1 132))) :=
⟨(br 93
(br 104
(br 103
(br 112
(k 5 17 0xad4849c9432b24f45d51306759c445470ca41499890a564c4b282b5454742a555)
(br 97
(k 7 24 0x690852e6a287123a0d256898a722345c85092220e4a896a2225a494888b95bc4bd2111528e4ac19c47a424fc24d131161ec5c9310671bc44d870a3a0eaa93b097b0e4fd110a320e4bc9089555c11c4bc6709c0f62dae64e9530ac94208e9285b15c11e4fd5722a53c9992f0fe24c8992d2ee5648389510711c328b91163b84746f0fe116c391120a1165c92149c2a29092527e2729390520e2428a89c921474898b90b94b4ab)
(br 92
(k 6 21 0x3a9150792265ccb491d113504b088d29250d2f0932268889c89d097444bf03a93a2a55907b1ac2a53d0ba1131ec348810fe2ac4886b1162fc2e93d4b422a568914144bcb2a620ea4548395923611c2e90511b2ac8f)
(k 8 31 0x15622a0bb956554a192a549710728e88d95523c9789328a1e43a8bd0ab2da6443a91a1944089d0c953412d05495651855a0e18c951262351d29a22aaa96f2ca23aa292f0ea19440a8229ab482a51b13a4283ca6220e2c9050a30812263d91b2822ac4942110a2b41bc41c7b1471744789310a03c9795224a2a48d08a8722f20ba4788da724bcb29452a43c89c84a22ab880da3d92ac480e5390f6174b89890ab0aa2489ca0e4bc4b083956ac8838174a925e4c4554942a6558c622a4981d91a2423a86547423c9091314113a3d84f14213a3c8478ba27a12a2728d85b2e254839262484ac92f0ca25d1d125414284851022b8909252b221407541cab44c97897a8a25e938650ee2043c89d20a64922098a360322a46492f09ea08812b216c4b8988ae488651a41e4b48ab44423d49))))
(br 97
(br 92
(k 7 17 0x25a1824b4588d990526c4989d2ca88826c7711e55c559051c229d150c11374153110505d29c9c8ea20a20a88a4e1022c44895927a0ea9788d0c28e8275150711dc568ca26e25e275395141563b8ad2222751312d0ad0c6274a79511221ec5383f15644d15047a2a3a8a2ace44507)
(br 100
(k 4 8 0x1224b42549ba0e20e409451560f68e871)
(br 156
(k 7 21 0x62c3c8428ab0578fa2b6ac93d2545883ea5e25ac083c9c226e93a224cc4b499847a5e28c488e14544b499ac22ca45531098a5e3a83e89351422aa28c11452744bce127a079274588955342548a9562f256ca3a22908b29451945045dd07494244558b183ca8a2443d8450fe3845586d23c4687513b1569092d09159457c53cab2551d)
(br 164
(k 7 21 0x2748883487d08a908f245448441d154dc0ea92ac25940d24792f4144bc90a8a1710ea1a4b388128a494790d628a988650ba4149e8e10a323c8515607523c408ab0fa53cc095312122a1049d2aa26257c558478813043f8ad2c25181fd152c411d450a128a8288a8ad28a41c2c49d22c70892024a228aa3a2aa54cc29750aa5148e8ab22a3852d)
(br 172
(k 8 34 0x7b0a329c338770fe1c41d88d09d574b284ea8a1543a8839220d21bcc102445730451a0a20a4456109d9a3494b693d21651c9884eca8a4a4c4a9890a6e234588ba6445195503f13713a2549e8b120a3ca2224a4f49393126ea695d1215144b5650508f25348890727a1c4468330d628e5187d0475844d89d3040f22ea5e3848f156091304ce97f2d656c8993127e54cb497514e4f4a8882a9a1fc498450aa2bc5888d0e22741564dd2111a2c4242c594133a44c3d8a732242c95847a665fc9d93d11c485110c106c2743129e92847a5e1514956510f20a328a0a0e2d2aa883a8a2c84792108f4b51d)
(k 7 21 0xc129a0852aa9b95d2da4551115141c89888afa54c4851d1372fa9884849891e26e8aa0a0ae2b48391d0c47081a52106918caa97117a44c7083c8408c64ed3106328c2b46516f1472aa97aa2222ae94d0a313b4844948f08f4bc28c652ca44cc10470f224e4ed2125e4550513722a8384c4b89131e470847a824841f44a857182284909134452d5a41462143888f12d5344e8e11e490965282a28ab))))))
(br 133
(k 8 27 0x4985c8b112218c82a62126ac84d89515c1824d921234122414b928e558a909b1822b4468a9236242a786929a19c3714f55c1dc548b92a21f43a83ba421726087b1251824884aa8e172568371250ee558878772fc1dc5c9629d898891236b18254ab16219c1d49b15a194445490ab131444b90a92344452d0914951d02449296b2c2534aaab2124a4a624548d89d25e4745f8a312a26c428790d22a4a709115a4743e8bf1460e44a8a1136136588570b21a42c47910a274244c10b917e46867204494538770e24743381752529e4d9920969154c41c8952a24d8478f22ac588ad146444bd)
(br 85
(br 112
(k 4 7 0x12d147226a19462b488865)
(br 92
(k 7 21 0x7f14e1644687b0d64c49c88f27a46c911825d424498a0a0a31b4829110d41544787d1224b4b29692924e4568bf06a184a894523aaa88295215246c4512d22615c95844ca19465944592b5dc17c5794329223ca2abe0a29c84789e2c6a3850c6d11e1ecb108b2a44ac8e95a2569b888a0a18224cbf4544e423423d1130475)
(k 8 32 0xaa51811b45567474a293725623423d253220ec9e9712b224c912aa2f44e8b11074b446c1740b49c8838fa58c8f2ca1fc2451508f0fe12a8385751d1d26e14641d2529a41449d2108aa9e3b95223a6488d90716422a11b1dca39464f4b290524a548970b28989296507728d311390908de23a4b8908ee0974753929a4dd1b13951c5383b9552d6544a694307d23c3f92b0b24949ba0e3d822a154b2953127414898811644692260854ca9192514aaa9223a8888d89da6e0ae27211d15ca91629293129a26e57d4313963c4851122a24ea4892aca47850cb15dc2c45dc7b41c0fe454af91e2444e87e26e4849e905111254a289151c0bd4948a8b22a42496517e4144b949304494c92bc1745189527611d59d4117a554d887b07224cad)))
(br 112
(k 5 15 0x97890a362b45888111b1922051d12d594aa93121e3796b08554c24c908bd44448505)
(br 73
(k 8 32 0x488590f62364444e9722365084e47b1722fca49592be5048285d59ca694312d1425d48895512a8388295220e928328d213a4283e89d24224a445072bc20a5c9670de2bc898414b925c328a1286568484ad10a4d82364daae2e42ce57a0e61c8f09095e2741fc7919253cae9511522428d82727225c9988d8ee2441f47128a2ee8389d89b1624cca495a4ac244a7a2a22a5ca6e19c13c1310ea4149b0ec3d8850a644c9594f55c5180b32e2be0f9332ce1fc2d89591508f1e537098936c388303aa3a20c2853119c1f4bf07d3241dc519220fa28c4e92e0fa27447a0e222214568a911e2c89c83e94650c9d86111e5a4ac93d282244a488aa6213a968a920a0ea415112e52f)
(k 8 27 0x2c41629ba3651c8786f10a2542a48d11b1f4569070b10fa8888108d13a4b4b918f2420974851b0de0fc87865172414a399212a4944b9071922444092d4742426491d27a2545e887ab25381af23cb29364dc2889525a2153b07611e8285906f2be2fc1f8690fe25d130921623285f04ea761ec8292212244c8d95109b4548e92d312274bc90220a5c825c829130a23d9921051ec2d03687f2664692120a1744a9252a22148a89292246c408ea1252422b4b118241d4d01f531136b490722222a1445886714e41c24a7244c32889ab2324bd4bc0faa49690ae1949b8910be59429cb90925641e4bd20a534348244bd4e40771ed1b16215c8288125651c8791120e1c4568b909115e8e9271362fd3b11d1222384d89d57c63)))))))
(br 100
(br 116
(k 8 35 0x494a887f1262154f0ca2845145352d49ca088dabe29e9f893a6628a9095707d4bca38af9212ae51d3b11b4d48596d08da4a65cac93327e50446d5329e4b4ab94708e25ac3a621214c49aac20a3a9e96ab624a8281b48587d12a5393b116584af8710d617c598a130a11c13aa295e24c33a8607f26c82aaa28aa48a28b128e0de43d3b2368684b93109c93a9094318a1fc868b113b55c194771265f829c9118a2fc4a8972ac494a297126a484629611662ac2cc9721a9b89b89fa1a414244ab0ab3046283b92a21a578651622422052730c1369692741c236488a12c2524a89310ee504b9)
(br 96
(br 134
(k 8 25 0x1255257d4ec695310a22f41554128e0485a91f525534524909311621c43689d0544c43509d9411f41f8d29222ea9794717ac685e88a0ca11a3e8bf13a27c5e9554e444ca6ada57446d810baa761543d8bd3325b48d8910ca5a4a6981226574a3b2a0254844e8bd29a6543695d2ea604b6b0a162244978bd0bf504a790f10f4ec2ad134d41e419425922102939131661024d848b0a24eb98a18c342c4c4cd94330a44c54a5e13127c8597e82820d2f27e53c8787d11646c4694729244cb08c328270827d311221f4cc8bd2e2554229411412ac858989866341f5250255d4b696121e3856509d13355509)
(br 141
(k 5 17 0x48a769292d25e29e9b8578ba122b283788e276938e1121424aa857a262268389087d15e538e7)
(br 155
(k 7 27 0x10905dc7b2825082d076124589832be2a4458e127627d2125615722c2763d95f2a64d4a690928653c8589386b27ca12ac2ac9706b2124143095312149c30d0f2924e4b290b1623844f93a162838578f20f23884c50509d88d0a2328c310515c2746312e90885a1e5544c52d1c2326578b0a122ae27d2709f41c9b061890a5e5549b0f64244bd0520e50c3389f1213845590221254c3b87521e2acaf897a7649c578e72fc1ec4f90f12542cb3)
(k 8 26 0x42c16c42d2126c3e84909b49c3d86d12520a54c21290890a4a55d0b02549c1ac7b0da4e90721e1530771d47d44c4eca984d9312aa4b4a993a4e44855f08e0fa4b84ea1e41c275131052428492204e8f6989270ce5248489b5bc07e848488bf21626cba86d2e241c96835abe5248109118c87853a4e1022fc8794954c508bd27c2a64f9c22bc73826c8103d86b21e4e8358a117d1f4b4a425383d8be1c44288d1ce27c29c5d0ee09b0a240a261e4494828e72c426c509162bcc31350458851741993924a4d4b384f28628651caf94929a53c548458ea208810311942146b12e3845cc1ed2b0ae0eea09470ca4d47d4840ee3e815e5090a11c4e8811220ee4f8970ca3d87144c30c3f051c6f07b1dd212ca54c4843e8651222749593b44c3583302b9225390624a54c61a1613a51c245050e227c4b9572c41426190913a25c9c8a729251c93a0e2ae0ee5789d2fcab))))
(br 131
(br 132
(k 8 25 0x8990a31612d20cc59272de8997b2ac4ac6516f2f6ac97d1414dc245390cf59c16cb287d14e6943a98518a97821513274204b91553021229c97126e5050d05b122544791392fc474868ab1fc21412a42ad239c9c87f46c07e50c4b8593228995926e5449c8a6a1a2e5330ab0428a920455a261228e8558fe1e45649c95d266534b88752823150d1274dc8d8e22aa474ae93931a5f44295125a21a17e939721e4b795913a21a9985548113a8993713b46c67)
(k 8 37 0xa905588128e30cb396d5d4b29911755849593301f95e1672bcaa95b09e24c33d511ec4b88d12727e24c5707d1dc6189293e26c50c6790210aab93328e89830c3d9229a838ab21561dd7d1752ae1fc4d93326a46d6f081071544b111b25a338968914bc1229a9721722a4bf5041c46512521e9b87912f24a4e893aba24a8682443e8af08226a5c949474878611620ea9789a8c5194244a92661729595524a149494a392f29a4e887a6e1622ac4987517a0f24889f0bd4bc2acc32825c45f8cf4340972bd3b10a33c26d5f46d39))
(br 163
(k 1 0 0x0)
(br 141
(k 8 23 0x2824a89ba5e494b393b15e4c45a44bc628cf2443f82e97267c475450f22c4a6893a4a0aa57a9e1ac26e578868b123a2bc6792239d610b14ac53c97867aa650c4e96127619cb796744c1451542086f4bc938a2aaa28a9582452f5cc8e965049a5e62814c971564341f85f1224a8e7037a5e1a44b8fe2bd0915125e24a4bc538955042557529a29e4ed130f257495aae16244c4e95723a328418228de4949b89d8b11564b86506714e2eea784192660c2b95b2e625caf1834ac4c4cf15712e89a4210629e29e12b44cab09d484972721e43485587f11a18c37ace1781e55738444caf2160ce33c578ca29e2444c4951c29b8679130ca02f152a7a5e2bc9da4e0a112ea78ab116384ab86795f25e9584a8fe1a44bc3fa6e0ca57889a7612e858b30651522bc6717424c2549d12e1064888995e29842d3123a4e4a695b2564949d9272262163c93639c85)
(k 7 29 0x558611f4958590a619c5988317e30c4d8453421a4858a28e25249793106228a5242162e9362fc810f22924e8988754dc5245ea0a20a2c248a722928782725591314220c5d09d0af2ac328d6276498628f22762ac6a54d4142bcbf0c313e4d898a1625a6784e8651661f52f04d98627c1749120521))))))
(br 96
(br 97
(br 92
(k 8 27 0x8a26e4157d2761c4155790da1a43d87512f1f42487495a15a23857c9b22c454458e9146414ab10f0da0fa51849c7722a4c4ab12d1a4444595152265691e11e28c23cad17c26c2e8ae0ee0f623ca48a31361343c87d1168a9270bd8ee9692b0b20c485844c774344245d0774442f90f0da5088389b0b22b4285350f605c9d03a8dba5a1c44092249cb7889a1a02d9024dc7524e124868471c20fc318ce0e24d845491284454709312263c8205412725249e96f24e25e8691a2ae3a50b1572625dc938a308f274958749220c42c846a1a42d0513d20a55cb59852de44c8688120e8784e92f20a888839570914e423c372d21b486893a1e5ac85882a223a48b27c0335cc2d9350da3a93b15627a878c192b26259455a220b62750514f26285853ca320e8682d936538e7)
(br 134
(k 7 22 0x24e2c9414bc49c22a5197a5342d9372e21b14bca39551acb78ab4248593b1372728890f1390510fa23cc28912124284948443d3512111a4e49b8bd4940ca2ac5e9220a4359b12c2614b786708f2745188111a1c44d833872588aa9151152851303396129a9890f276144b98413024bd051152664fca09812ce22c9b93b13e29ce9)
(br 85
(k 8 26 0x4783284dd211dc739070772429385b22a8486d05d13a195571090491bd2b09113a41d3524a12111e8488129c424538322224ac5852120e148838771f41021dc458af13e2ea428a116b4252112542c9884f26a26e8a83f2fe242479075241221bc3692b0ee13c38ab20243085b0522744088d2c40f62c8909161c48284887d23c4f88d4e42344083ba12272428ac93a2843908f1022929387d0a11dc7385f28c41c479652aa214555111494549a96708f2c44253905d29c4e493a0a1054243902ca72928908a20ba8995a00911e848a727a59c9b9210da1f43da5a25a53ce9)
(br 155
(k 8 28 0x4f9612120bca781f05a4ac1d90711a2749c8532ce2c40f22c46507d10519c3b88d0f241c691392741948396711a1c4aa89d4249b014c6b2453d08b24214cb38b112473839c9d2b41f4af14104c446ab28294127a9095d062d592629294d4e4585472d25245352d20e1634151511505915a41c8a935494b494925ab28a0af62427089284eab24c48a9752e641c9e83591a0b44c4bd066242bd9651554e4565694440f28290724e534a39311251948a94926a5647096224a8588295327a848a0a764782b4910da1244e9352922b29092b22a53c98857a5a242388670454912c47d10a07246822c9d4240ae8488b10a5a4a69250721a4a787911a15a479423d88387920a5749c9090e24ac4e51509b4844e437847b0a5684fa5a11e3e81b8f628411ec695514241c959152123ba5e29e3844785d0752425349f2ce594388ad08f2c423c7d0f61364e902135284e9)
(br 78
(k 8 28 0x13115c3395f2ee2c2b387b08e2264848892f25a49d4710210423c7115762c51c9394925e28d531531f49594f15a16c508a98908ce0d22b895a0a0d223d6114611c41431942292568de1462c20d23291e2842842f2f20a31f54f05315c208848e22925689206d23c5189f1020c6204349362843904796210a15d052124c4898410d653c5904291e524208a30e21f45094f2562ca4dade15f2c484a0e0ca1594147525a0da9782f25653c3e83e8c611e3d9070490d22083844f0c61ec9c94620e848b79360d627c8503310a0f434902538e7)
(k 8 27 0x1369681f276214be83329c2d90f0e255c568378e926644d9b087a5aa38a98be2c443c898fa5bc3d83c91a0e929c9f07d0a343d2707741c3a46706f22c1594e5251392769095313d5b441d631394c422a4cd614244848392f29a5549e92d51c4c58706744c2444fa1624255c4553324a41c5388e25e4fd1113924a44d0f12f24a2b4a39a531e58c4f9972b629a4ed110e21369891349c25ea9947384444829131274949d893a120d24245390b2e258cb393b10909ea3a422c29884d81d15a194e15bc8f))))))
(br 115
(k 1 0 0x0)
(br 112
(k 7 27 0x2929793132e614b594112f2344da1a156ac9611724e49e84088d0f25bc5c92b2425f420d6b11688893a262d2a9855a5a24234823d371d44bc5653112f072888a9122226a0882ac22c29e898aa628e958629274b49c88889b29c4bc9692b4dc4dc5450518a9093e147534aca1e1561832424e4829434bc5594d4dc4457d2d659ca390f12b2e4259332c254c89abe2ca19462a3610a13e3c8a92f413e0f24786f414b1)
(br 85
(br 92
(k 8 20 0x1130910da95895a86226968650915844dd1b11341c4f450d0528e4443ba4e20a859351134344ac829354545748882ca124543b858d055eca894912446c989d225a0eebd97e20a1228d9352924e43690d0248d625c4588f0be15c3b87b2a65648990749c124450e942d6912b12744cb59472722625450d0ca4dc8a8435314d44d49da0e12b4453d11346ca4895abe0ba8588d89727a4dc989d2ab84f86d0ca1d456844c772042786304511e1ac1dc7d15a4b8548ad0fa1243a85f1223d84ac9742c1dca10772fca3)
(br 116
(k 1 0 0x0)
(br 87
(k 8 24 0x8994726a5dd692ce67c9b87510a4e4bd89ca0a1162d651cac94109e18a469391dc2f82c90919410a3b88d22a22a17ca91f46ec9d95f33e5dc1986b22a13c3e96727a1940e53908d22c83023a124e48f4844844292e06548420c5927225c4781d0034f453c2596b27a1792207b27650c61465085505212ca55449d2521a4b49a93122aa48b488d2ca5ecbb9352924e451d3741c1b420c1948f0524149108d124b102491a09ca98570ee17c418908560fcbf)
(k 8 24 0x2ea2fc4e9070aa56446955086aaa4b4a30b654c328c511e24eb291514742c12554c968ee23649d0928e15295822c7717c329430ab86d1623ba0e2ae23c2f8b21165f93544c4844249092b5349b91526a41c9295725c10a12e3a8c526e2165f88f20e16c96a125949285fa2a1b4ab8b144417a23c3a89728d390a3aaa594419430ae2148a91326e4849c9672ae1b4478b1191565310b6a422844e9072f623ca994e0650b5a422765887149c0e82f053ab29e84f46523c568b214e2b41949ea0a14e9590d242242bb88d21645509083041a625381d26e2842c4ad12127c3904fa125185389e9212564d44140fc652562c8378e24189f2aea384e52714e83849d091064ed130b58ae4b43184f1022344f9770f642ca993115a4b8898852165449c8c1913454929352422c44249f57c91))))
(br 79
(br 92
(k 8 26 0x22657c7495926225ca896929229cab9372720c625a3a816d954bc2447917e0754bd570ca9131d53103a84b8c6aa88f28d11097aae29e9589718a1a84bd111140ea898ca22206d444635942223a8c543c44caca6a21244d330bea621d29a9413064b45792b2660914bd07051a0e3182d8c1ae61ad4713315e5dc8995725c4e50f12b28e41c565391d24249786308d25c4e4898e92ca54d5757c19c4bc1b88b1d5374544252705fb0649d0d13d12f22a226d488b15f444ad96f2c217c1dca11664acb6a822a64cc9aab21e49b90f13a25654c54c4dd0f49c97a722b2748a389cabe444938b188d12e102489334bc27a97817a4eb4a120ada7251d2743426ea090942c51c9389b22a44c26eac92f25c286979532665f88992f5849590b4c505)
(br 87
(k 6 16 0xe90f22a63a4850ea4f414c772d657c26cb58671ac1dc7b0889160ea4685d29a2a4428e93145cc9b86628e838a992e05e90aa395f2cc25d13)
(br 132
(k 7 19 0xba1b88124e24e0f649d21137205050b2488a917e09211c3f06507c4dc6710725c20aa397730e57ca996b0662fd6f0910ea2fc5082d09249c4e87b146318329375344cc898bf137484b489090b30612c3d89795f4cca98a10538ca12c8f04291e2fd690a13150510526e24e12921306214b79072264b4074752440b64b85f8afa429b89b142318205052a62844883f1746914725e5350d0478a906629c4b933142829131464ac1950d08f1d4bd)
(k 8 35 0x5e89ba0a4cc9590722a5642722c617a4d5391a43a9712c2136a88b4a825349798d2ea9281927a0e449c2f49b44443d2d1394555315712e19ca192117e43d13062a22226988bf5bc2d2b091122a43c1368994325a4449b9630f647848a4e136a988898a1214c5391135d49590751c22a1d48f5ac4cc9b83cb3e62c9e89718a2fc5392b42c23c4b90725643c32893a6e44423cbd22a2e643c4ba2618a31892137414bb9432ba4b48a92108f44cb592f2162f49590716415324242c9b0ca922979070f69ba9e24217a9c84853118c51890a261244e4988a13125e41bc670a65845fa0a14e8594143426c54ca391e25d5f08106321e3c82911a5c4368a12bea48939531367482a6cca820b49390f1163a49c86f1394dc8a8a0abe53c85952047a7260d2725a2b29097929e3a45188d0b61c459882a2657c9d))))
(br 87
(k 6 24 0x46c2421492344850929a4449691b1254f4479654dc2424148d14e4e4330a71e47484b87d1ac23d3314343c2e51305991e4183e86513923cb14ec2c45e8a390629c938748ee554b482347741429c3330e1d287a1a5cc7b)
(br 137
(k 6 20 0x248b61729d9270d62c45686292e0fa9082b87e1e48d29a2f42764689117a478330bd0b62e4338d243c2f847)
(br 163
(k 7 24 0x2764e48d1594542745093b0e92925bc9d8772164d93d2569890714e25e0c54145b2d253c23c244b49074bcbd11117425e3787728c4ec9793929a4fcb786b4cc5385e9314350910b22a9689da1e06f244ab90f2c619c42c8293621223a4224213642c3a5050da52426e8aaca4ad3121e5882728691115a5443a8868c61223d84d8ce1dc909491620de5f48493a0cc9ea5e29c26d0f1722424345393d1369d89dade11d27)
(br 175
(k 8 25 0x22a2129ba162e49c8bd08f12c424470be61cbb8912c60b14549293508f4844252d0ea2163783a8e91f42e484ab24e497125256484a49352724545188f55c1bc1bc4acbd0ae4949093b26604b4257325c424bf05e92e0bc6313717c5984690655c0be284970ce1b4ab9212ee564a892505707d13a3795d2a218cbc9492a626eb292d2723a48495510a26e5e8b291e2e453d1b4ec9b4bc0aa8de4843193711b594628a14ec51890925122479150be1d45ca5e3b907)
(br 94
(k 7 23 0x1151092cc1e47d0a792b4249d9791d25088487b11c4243291b0765d4a31331464aca195a09216ca71372a42224253714e4ac879155644448693d2c23384789785052f2561ad15236848b11460b65390f2ae1411bc879522624150d10f3a4445590832224b49a9332561948792510a46d3926c8381ec9e92d2a62b4849224143288503e24a509591520cc338a709ca1a494429072225648486326c2390f05090d0ce2a53b13623d3707b5bd27)
(br 83
(k 1 0 0x0)
(br 131
(k 1 1 0x9b)
(br 147
(k 7 24 0x20a2749a9490f22c433897234569251ec1f85f1061bc9084e8418ad25623c869623143287510a284969229d8bf14626c136286489412aa4d44452525a4841369c93f292144a198529e2a50d135242505791535442f84d8e91525049688514228c848fa4f46f0632768d821a4193d0e2314829221947b0ea2e52f08291b4bd4d)
(k 8 35 0x1150829150c628c628908a482b9592ba5253710220c4790d033a0a9c83f2ca9d82d0a20f23183caa23a4434a926a4b4545151422428491b26c6f1310690f206e468632e64242789d92e4d8a31660a24788518a0a2419229796b0be2e413a4dc488ad23441884ac609d4245694307ea78670f22a45082129b91a12c3687d21e5bc8b14614f25c4bc13a4dd3b0fa4248290f25c3c9530a2468172fe28cb782b84693a338a98960fc9b1370408d24baae21212e2ba3606326c8a905149234ab8570b23a50d025d054548d95707e1b4b902b92e2123788e17c20a4848d09b4c4569091220b41f91e8589089111623c3c8ad0c62e47507720a09b97225d1121a4cc9aa76088a0a4e8b31544454912f12c5496721e4941dd3d13b4843c8848de28c2e450a162c42e61d4418810ca2cc51a5e25c5890b13a3e80fcb921e478478d217c7b))))))))))))))
(br 103
(br 112
(k 7 22 0x8988d84e88991d2a49c91e2cc25cb914a11e5a88d882978478ca16a55d3d12f0b94c42753911d4d4711112aea19330852729589584ea5e4e48293326a568979131865dd2d12d15254ca28b92724ac86ab2172b38978568a946ca492b09792e4ad3913d2cca184bace4cd21)
(br 92
(br 136
(k 8 26 0x5841ec47913102b983ab0e06d2744f09311c0eaac92d10224c97abe07b1e4a488f25c11e3687f11609223c971541d45d07513e2742e95f12e8481f49f0ea3588a9660da55855c5549d2ba3892d0fe5f84e89308f1fcad12f09d0ba0f6568aa1d4838ab244286369130751e45f97111552486b0a12f0e28a89d07923c2383da2617451d0915a0dc4504b8aeaa2425554f4274839430ab2fd651092ee272988b1a8e15a9388a9312864e43f8674ad0509d10222c9686729450423c1e5131224f8b31561a45284790218c41c931161563584084f91e2cc358914f41c41987f1164b8318ab8ba5684885292e41c498811161e49689e2621fc4589d0ba4b4868932fcb5)
(br 161
(k 6 22 0x2d49a8612629c91b1075049582c2595072a24aca994726246c478914e5150ab13c1e47b1595249686b1ce4148992f)
(k 8 28 0x11541d2f31218b1e4aeace104a986927e174309712762ccad95527a4c41c441c4f47923c3e9310822cc278a12aa8e82b497156104bb90746c20e978812e24eca391d1425652b09aa3a8982a48aaa22049992b14249caca922a22fc98a1a05588d1c51515227c30891102104868a11664f447a8224e17511e938b388f4552f1564ac988a108e43423d1d08d15c5987d13e22c0ce978f622a4bc770baa264bc4e8aa95a2d41ec7912723d1b1ce0c38b6979410ca1042792b1ce57d4716514704f11ea08b60f2a29491134f413c3c94757c738ab09f2fc44ca38ab2c60d4a795f13a5245692711c1245f87b0f22be0f84f2927053b12728a51cb88ba25e49d390a10bf5444894114a5c51d0ab05e9585a575045514a485d1754b413d390711e41e48f1f45042e92743424e899450f28da0e8484f51b12f27a59c349592921e4ba93916a27c5292e2fc6b13d0ad1424c45989d2aa4d4a2a2656c869592924ad05)))
(br 164
(k 7 22 0x16a16a55430d272de222ac8ab0a34350914a03a96851911454a28978a34749a88a8a34c445461957414a19250cd8ab29e1a4968752be4c4c310508f5d44295a2ae529151af5142741dc939561a4478834944ccd79974341a455a3a28a4b94348453c93915097a128694126a54c8e88495650c9292d1f425e908a523a0fa869252ae21241c929452829384912d242558a08ad0ee41c5a95724a47851a8654939)
(br 132
(br 134
(k 6 24 0x670a91414744e9652ba5549995b41cc887729a23aa891312f46c4bc970a6942938284a51e4b896114d4c42048f11b4845044bd452a2554a994d24e4ec378ab262484c3)
(br 80
(k 8 23 0x2c244c1dd2f13125e1dc0742c8f61145e83490224e2ac5708128e5184e8fa1024b8a544425e2428893a27c3e8ce14f2b5530a38a78ce97a8a0974ac4ad272ea5349d8a50529450ee4b94d08e4ec9f9410de104988ab53c57c51b0e5542944bd1516a49cba8a30fa15a2083b92761ca2a260d24846746c0674bc5054d2362a69385708e8991e22a25a5345a94f2aa5442752b58428eb09562c2295590f2226b784e87949c2acb096f0f2c583387d3625f427d852b6544c895512f5042793b1ce2ac9687f2de535450a297a614b792b24e282408591ce535330a9474554a28b514a1e48a91d46d07)
(k 8 31 0x14724e24c548671ce4ccb388b12e1243285713e2aa454b39450ce39c4b8888ee4e97507d5342de8993305595223d4502e95a9e8a8a5e2de2a47909d13c2ad7d41c2ac174911ac041c911744e92129a478ab1465492b5841163e97e15a23c5591a0472743e85920c08d1f42c91d0ca4450706a20ca504b9274bd53044d1120d310ab2fa584a291d27a12217e23c9e94710a5592f0f21a44e9052a44151113d1153908388395a11c9889709724e54ca30ea39c9114527c23c5707d2943297a0592b44784e44e5270ae4fc7d1160f2349b10ee4ec2725193b27aa28672a49884893a1229788387729490a361212363388d946444b31470974bcaa8ad08f13e2144988b1560c4908330f254981048a0e1d43491b5042a4410a90de24c388a25c446d312b253420c4789d4441c4a500921f89723c9106a1643491b29a1c4529021ce598a31272fcb5)))
(br 156
(k 6 26 0x1110a349caf9872ee59c5f8770ab26225e564369212665d45f93d49c8a86712e59ca3afa4b44451d12123cb094503ba428d92517a41ca990d)
(k 8 29 0x3888515213a4f48f29a1529285494604ec8997ebf9471ce49c1686133220c4b9314842ac952943e8b49860f283812a20c3d8c38d22ac9e88391e47459a22222a0841a5e13a9289706b0f252922534298888ba194a994521a19c1c45488d322584a98651562d498946ac88397a23a2c22ca8d91e11e2c8888b344c4f45508f30c30c9d043124529530ca2acad08a81bd210822b42d49d0ea3c96128221457c938952a446d4525641428cab1212369290717b1272ac4b88f11341caa8b526a4545191d28a2a55924446c2744794710619c2e8ee4cc5188d8824ac23cab28a215312a620446c4847920a4c44092d2f627ca295316a41ca508a8f25644a89f17a2ac958811f40772ad112664d497890ac2534518b515a1e4429310979070d24c447ab239c9d11118b2ad41095a764948294122a4c49993529a2d43487910a58457079204565452a661856521434a1))))))
(br 98
(br 116
(k 6 21 0x27d1112526e18649d1124430d3b0c21e43284f9462c25988895e2a4a291b0af13e2a4839262628589b8812da1544590527e5c4af90b29a51c3c93327611e5ea1e09117e5494a0e255849c912d4444b9)
(br 112
(k 6 21 0x1390a490a4dc338a71428887517a2949785a88b10a2848293e25e489450a343432837913204498790851222be5187946c44469)
(br 92
(k 8 26 0xa291d25a8486d16a2049a9512b22a49c95f10727246c8f4bc574549592c257c9c8c1a5a4d53d0c34ac1e57113952407924c488498ea2cc2449f1454d424ca92168e84d55f1528d8b497143425c4f90b294a31091394ed2710708f08f4244992710d144a329225c46d310a3294424a11162344095613d28c549891024d4a496141428c4747543c2a24c448a5e4ecac97115611e28c97a8655ccea260932e22924e4a32d44b8490a321a4881457154427c979134b4338b8851a723d86912d2566b4a49272625d45a9391b427c24d5f2042d53b01989f2d425c6b2122164ac8d93f12e544a31494742047b2ae292ac89694255853849d134b41f4a32122b23189da5e1229c9862922124891a075244188a48a48aa614228fa1a45083d1028283e97129511)
(br 64
(k 4 10 0x479522444299911a30c44c5aa22222a4907)
(br 52
(k 6 19 0x22205b23c952362344989b97a0a62f45289321643c95a0a2365492211123c4983325e1042791b26a2fd071391e4a68388ba0e23384b50912d23c46d4530659c27d1d1522d4515131071e48293529a5082c8ca11ea4925)
(br 84
(k 6 15 0x2ac4843887d46c46c910712124788490a24ab88af84757127a5593b41c5089d8518a2b08869511420deb08a52f423c5c4712425345e890a369c8424ab24aa482851d16b4844f8a529a494a98a709f19c41cbd292414af)
(br 131
(k 7 28 0x12211e284c1896aea59c5f83fa261423c871146849330a1574444b515f4e42b2528b54bc4757d15151430c9d8a527a4cc9789ca8a0ed9129a4d4928651452b22769ca1a28e2ac928652fa534a293b604444869370b22fc5593d5c409e1268e8bf0a14bc188450c2234b895d424958519564cc9a945109434879255844f51b)
(br 81
(k 6 24 0x2b2888930ca5149123a2d48992d0720ee2be23c1c87b26221a3a93f12f49c5e9132162c28892b2e2414a19228484795608f4243ca922123e88694a19c10b12c1f83306e5cc4187b0a50fa3b87f14e19d0929a2ad1b)
(br 164
(k 5 14 0x9b8a25348f0ab14a23a4bc4ad054242150d2620f5111050b6ac8989451b49689796a11e3c943)
(k 8 32 0x10b244309370e225c4988d0fa04b92a2cc5790518669d0927227ca18bf0298552f43785109130cb886108a24c4691e11e1d830d3717415c1094f4968a9a76595370bd5f4298411665bcb09713064885d2262fc711051395650d4444754507b0868952ea4e4478a71664f43e8af2263d85d0a51c50925a8d8968af0854e48d88d26244c478da088986848612d425c8d89789791e284869913062bc2e89ca0a04a93e4896a46cba913444528bf0e42944aca11e41646503f9694248e9452625588d824a22222578850da33853c8992292851c489860ab424b680f64249684f564af8b32869b8a72c60ec9103da9e30886a722fc9e8388a60da4745d29a156b083a88d23d110619225a86503da2223d1b11b1e40f21dc7b03b8f6564b988d92227d09272194af08f2365144f8fa11b1268484f9390fa544ba92d21a24d1124a1e4a68ab21521))))))))))
(br 97
(br 116
(k 8 31 0x4dc0cc9284884896a1fc1d95727a9b89bac216c2845388520429e5a892292aea2257c2f6969561945289ba1a085435450a089696a544a395f156839712c29a8a2a6621a97892a0a21a9c8245254c417a92a162b42449b8508a743447850a6a142928205451423c86d03a942b08478ad1365a85089f0fa1dc578a715c62ca39561422b49392a15698a4208b02ca4a478311365749126261cb388115e1c4568a112a184ab94720e26e21a48a2219cb117207f51c338af133159172a398b2d6c395b3361874bc99abe2ac458b0a5a484928b0a6254c09b57d2f5dc5145712d29e19cad87f26626a47858a4a4bc859472621bd3f02da5e57c5890522256ca492124a4c49a93f2a666c4587f15642d6315906f514b189f2e648455aae2e62ac378ad29d15)
(br 112
(k 7 18 0x484988a4a5a504b086926e9795921e2a649cbe893a8a274ad893a1e4dc9f8afa565553905c8ad2824c4b4a5e898518691214bc5ca0a10525e569131641e44e8beaba25e574850b5284878a3ac62bcc084ac9d5444ac9113947444c9b92f2a2b485849d27a2f5750790790ee5a93d0b54e43486714e5945a4852269685392f13d4dc569394851109d172214329852d24d43b96128a5650d)
(br 92
(br 136
(k 8 26 0x4d89314616c0fe84956434408710592b44253b1a110562c5093b1051dc8391d2441552ac5554420a2b4910fab28568ab11e41c4d85b0e22849d86a1834546d0a306d18d2d12720a12f4153725a19c8393e1374142d93b114262828632741549e83fa0a1140c682946594a712d21227a28456a0a41c8eae22a24b4518ab2940ee434d886d66c3582f055b5a6648695d6042493908e26cac8931421564889d0ab27655ca3ae21a45cc7902f91e568938c64dc18d2f2d44ec5389d8b50fe9684787e49c828b122a27d0f)
(k 8 24 0x9784909d8b5122838bc9635251d2a620e999370b23069595512f43423c6b21641425e2ad3d20a9397110913a2e23c87d25a244a09552564d49b893a0a20a8a82755f24e4ad2f0a30a34150d12f28256cb39470a4abe8e9712664ac8692741c9da7217120a51a621470710a32445aa3a26a8a92b262554a093721a41420e414a349c9793b4e45094956409a94923d1527a53c8693b0fe21a93847ace146988baae24ad391ce5889d97f0f656cc39411415c49e847b3611c559052aa54c4cd4725611e56855a4e4c43f90f2b255d13))
(br 88
(br 90
(k 6 18 0xab09328c28c88845a622ac4e824ac22228989ca1a2721b9671332be9b85593721e5844e94d17a2b857c9d90f09e3c93627a4750712f1948f1311641fc69)
(br 72
(k 7 19 0xb388886f2e657c9090f1562b48f1115640591f45793d30a5bcb097912a0eeac8a513a888791112b47b03797317a2acb396127a478a295a276414318bd0b624c691112824e45e85b2a64fc988ab2c24f4a88a55e423c989369284a93922a584bca0e262484454828a50ca57c838f2434a3)
(br 160
(k 6 21 0x4e4a4a4259cbe8484ab1b44852529a4bc83834ac2194254810888da8689caf254c5253f2a2156454bc96f12626c9786917a584479672be54c86ab25142bd31)
(k 8 24 0x8e84148f4c48394f1e44a84453911a0bc2d8a314a18c3b87d12a3d9612de292558889024344549990f0c616c4095d0670ab11c3293520a57c8394639c5793a14607d274790920dc2b86915e0f68384d8d64d4328950a320e3b8da08f4544ea8a13944471081139274ad04151113a4cc9e90f23c2747115a0bd4549aa4a32e3284e9022623d85695622a2ac8393d26a4bc328da20eb7888a1a25ea28b209d1ec3f84449d1c44dcaf08295f494b08611495348e84e9454bc4944691327a4742ea2251c4a89ca6a1254e488a2a2e643d5923c29a4783e93a29457d0504743c739460ee4c44147d0ba1c44a8472f25645289ca4a6942d97d21e45451a1a0b7a0a2548f102455690888c24f42723095a55823d1108f0fe4c4a692b2e649c82a5e5845590d0f422c3c95f25e2044e84d8772a24dc458de2541f4590d258c234af1b521))))
(br 80
(br 132
(br 78
(k 5 12 0x538518de238811361c4978b521a0ea4142b9072be28c4a91e39c29c85)
(k 8 31 0x242a4823c58cb79612d25445289f25a9b96b2ee51c5ac954849f93114744d110850f2a982b48f2be5181252122654cb48bd12a4549882b14e4752f0770288ee2484f12615c4585f0ce2b4539bd0de11e4f9020408f68886b0be0ac498470ce28c3789b14e2d823cad2c24748a92b37a11c4fa6615a11e234444ad4dc8996b1464884782e94d4dcbb9552625248e8a712f10a29c8125615c73a8a0ee49c338570f625e5681b64412d5852f0c45a427cab0ab244535330ab49c9584552f095122524deab24ac2553315f514c1a6e08e215670ab0f229c239272664ac1894606212a2145d13e1463381994e59c8141c4cc14e3785b05a978a691e146988471154dc41c3a97a2e64dd211534ec254ab4340de5184f0be49cb983b12222cb589b15a0af8ee41d2f15a1e44dcbd10728cb09111534ec2791e11e0dcb08ad0c61981dc4f90224c5b1072be2b42092b11c57ca68ae39cb5))
(br 86
(k 6 19 0x4144e84453708a8d22948e92528a2054926a26eb482754953429247ac29088287229a5189d92144c0c22e8a688e248a4a820b2514ab)
(br 160
(k 6 21 0xc25a45581d12a21403ba1a9092f102184428f6049214485050d2564c39532c2a48b0ac623a5644891e26d1108f4fc0ee489352664bc958755444947111541c454a308f4b44445183125a5a945)
(br 134
(k 5 23 0x12f29e5ccb590529a2eaa391d21ea496308f2452113a2543898509541c484a3090a4ab084796a2b28a89b)
(k 8 35 0x10a1eca48712ba23c828519364acb086113b16949451c4453b2bea489596d5ac4444c48f4bc0412ad4953447440ac21c41562494607928c478a4ada414a6a8a13744497a2a08ea222e8478f20c4238c29088292211e2c65249695f26a56ca394d0c24ad2111554c5354529e0da23c578f63485bc9114d1a50715705902ea4255c6923cb580414445287511a9083126a585372623d890ad25744dd0703e4540e28888b2ac4dd4d1614bc41ca312112b2acaa93f07b4148e86720e4549993514654c54d3129a4bc4928aac81974448f0ea4ac7920e11ea29610d211e1c434892214b512f09693f26248443d2b05a2049794e4ec2886b20a889792be4dc179610622924285195624c4589b0e217c56414ea79615246f0be95312657c9d8851044db220e22c8879372420ac2b85f1261bc3888b1364d4691ce0a24788888f2d49d)))))
(k 8 20 0x22a9b88a9614341dd1321625e1dd05097a6eaf8af91521a42c5388e24e9e88689ea0eb588685b4742d5212561072744088f32a20e9b97120aaa8434bd107274569212ac146c59334c441ca504f91e04ea6e4784e8e22041464e8c63c87b12b2ac454152ca1465285848f1a4204242174029152ca0545592f5e48f2b45649887b17a8288515520e43441d2f2760f68288688f26c6847f1312145387715a2bc2ac98a7a47420a4ea429c83c88e85723c24d0710a2763489dac22e2868ab2d428c5e9370f61dc5a88b0a32424149795a15abe853a6226e4d84d82ca6e62c8e90723c2544e87b27620e4789597a1dc4942511))))))
(br 94
(br 116
(k 7 28 0x4e4b29852ea534b698d3025bcb48a12aa254ac85525e4d4ae9510388a746c8784da222841d4ad93324a57cb793b21e40a5a25e4950511b24e43c828ad28654888ac213643c8387943441cab26e0855149886912e57450927222564a508da225c4538972c22845886928625a9c84327e1e4559372664d4b5)
(br 112
(k 6 20 0x4452d09226ca09610ca4cc9a927137136504519612664d493ab21228694525625687897abe25655854a36236348ad)
(br 132
(br 84
(k 7 18 0x1f48385092d28226c20e40a2654c4f9372a249d2f09790295837a7639c49c20d071ce4ec478af26e558a793742c23ca68478de41c239392b44dc8387d24e19ca286b07b14149c3390b1371fc49a5e26e558790852bc57d1314a39d1b)
(br 71
(k 7 25 0xe87d059c4b922a987f1660fc938332d61ec338a74bc57cab29a1222d6559452664542ac4b12727c3e89b04b57d071070de86841c379225183d8ab46c20e9792727229c2ac4713b2221d440a3619cad02551b4dc6152f1151429693305350c3e89692f266a386714e8582ad372bc32893)
(k 8 28 0xa141c13749c969532625148a91b0c21a4a10be2bc3f8f60528a1244a98832c662c338b54449383ea1a0a125d1b0584811ec6913697850abe04454f2847b27227c285612b24f44d8de14a0ba05746c8513e13c17450a0e2368682b8f24889505719c9313710723651ca1266514299651452cc2e84094e2d48a883a1a4e45784893e1682444a927204ad1ce11b2862d53715a20c28a508ad25a4b8671ce2ce5389f2ea4150b0869424cc2f94703d94a4095f16a2cc4d89395a2365789f44c20409716d2f2be42c8d8ad0be20c599220de3f84bc4929c2049306f2944d89789707c7394606f03094522a17d2f284ad07e50c338470ae0ad25d0b14612686856a0e0ae578a71ce1d827c5191328e25c255071ce2263f88395a46c1043787f2f29e83e88d92d0ea51c5094639c56abe48839c9120c20a4dc852bc49c4b87f14641c8114e55865)))
(br 84
(k 1 0 0x0)
(br 52
(k 2 2 0x9291b)
(br 80
(k 5 19 0xf6226968310ce13124e42c20e5cd115e41d8492564d48295d11e9b90d22a1228d8ad1e4a289b)
(k 8 41 0x9109546c10f2e25f4cf9832825b4c696912642c9293f25e2c48282cd59544568b20e223c790791044bcc6a1a11e4c51b2c248823c55922634b090744c5549b2ea0b11663d89b15a5843395e8882b23c9050e212726248a72614ba8a51368896126eae821e4e44d95d2d2888ac93916626c8f13924c46ca30710ec7390b13d2ac2bcad1395040892220a869610a425e929052c2534559510e21554505191b1112b23d90d0ce29cb08af11e13e1c49b2269890715a8a84f50521412d0aa634ae89f09511e2c4792fa25a55897ad22628a8a32448696113b2b441c5692d2be51c559912765d482a7226d1128a2157908f14649c869070b244c26248859564498489362acb088514a504b507d1941a12544ad8b2be12f4e5071664886714e1391547d1392bc4e51b24a1b4429612164544901651114626c148794e45554125a214328490ce308588bc94a2b44286714e24c81)))))))
(br 116
(k 8 32 0x20e0a2a16408998314849b897a1a2bc42d532ca41483892a2252883a720ee41c4b9612925049e85b2ae4e43f90f2d25749896203e8ce43c9b28624c838a726a1bc3a93f4540be4e806e979432d65bcad8a327a2a453a4242d4520e584a995929e5045890521e4d49c91122a4f85295a0934ecb50af2622c48a9072ac28aab95b2de57ca790b14629c6a53306759c1f50712f1d44550d2824f42b43ca6a1845a8a915611525d3f2764dc5290f2e42eea28772de29ca99371522ad2d)
(br 144
(k 6 20 0xde2940d84b2b24e4a92224744d86521a10a2b4810ad42c848454aba8a47419d5f2ee4b4b784922625a558a72c25182cca513624a2b4b10f24253b09d26e2ac578c61371568891315e498e7)
(br 146
(k 2 2 0x88907)
(br 66
(k 5 11 0xa329441cb095659c4345f0af2342ad710a24ec858e7)
(k 8 29 0x539272de39c9d9392a41ce0ee518fa24c469350ea2944a93b0b60fcab956152b086d16a1a4a98572622229b8651390b22a4a493a1112c4491072161d49a86520a4b48e90d28a424294a31ce338ad15e03c87f4bc9a91d2b42b82b2860ba3a89d89726a4355715727c8283f11513e13c18d1110f204ab86d28c55cab11d25e18c2c82a8750b20c6468318511f4164ad0cc859154810932d45785694a8888896205f28c898462762ae889560c21743c9090c620455a1a1ac770ad0b521242c5884910d2624cc4693727c578ee0634445a86b0b14e4b890d0fa1468295725c22c23a5a50c2b8ab9561b454a820930e297ace15a4445594e1314bc2ad112722344d87f1162c49d84595a938af84089728c548ce0c611d4ec212a28b52a225cbc93b06e26d5f1c44e59d0ab93e88888830a865689391d08a5249b87526a444bc82c46d4545495623a1368493b59c27c4b8ab24e26ca304927286a0e39cb9))))))))))))
(br 87
(br 97
(br 85
(br 116
(k 6 26 0x18728e14a908a12a2584aa9495cc1b85f08e6ec22a8fad627e9283bb364449689fa6210eb197b08762c5dd4f12d41ca5873)
(br 100
(k 7 26 0x24e23a0ee9289ba9e47c9384287721c848929092a649c750771f4244d10da5085f2723d8a787e2c4328bf03b9824483282c942214244890853142f83d86e0fa238628ee4240ec6d0890fc5f84496245805f345213542c86b0875849c86517e11c4493a28e4f824a3b8b10ca274448f607e23afe23a28e4b46089f29e5bd1324e48c869490912c4848bf41c24e22c588561ac448772fe1ec7f)
(br 132
(k 7 18 0x8913911f4dc4dd8b26226e4f898a26434aa8a112d226b098229a4ec4b58322a51d070a116a8e811ea689151d2113922a1428e89ea4225ac589ba621421949f4441372224889f1ac44888b1627a4ec9ba6226e4e448ae64848f8bfa265349505927a49c8693926e5542246106544c8f931314164bf)
(br 156
(k 8 30 0x1a211e33a908518fa234968b521a1448910a2fc6289513a3543085ad2124a13c3091107e09086b3048922a084458610a22142e91e6c45fd4b11108923cb111a3144a8bf13a2426a8b211ea2823cb11fc164290afa3e48c9693b29654ca793508728c23e8aa8e434828928fe22acb88508f0961aa2b244a4e0aea988d06b4f41ac9d86e0b123c3a92d1942242f08911c23d7f10d28c11d4f304494494d14c428e9b93d07d53d110a30d11ac5892a26e444a392d41c910519221468f93e0b12249e94921a1625a851a422fc4b49526249442868a3e1226a8c5474162505670a248cc58bf07667cba89f2b22d44285549108f10a62ca794917e4b5071a2889350b14142752516123e5249892518a90892122164e1)
(br 112
(k 2 2 0x55537)
(br 88
(k 6 17 0x13f22a41c5e43690708f11122a4948911d41d591462549128a11548441c8e89282ea421b4839121828f8a312a48ad2182bf8194915c427a2ca623444e94d)
(k 8 29 0x5a87b20e0a111151ca28b513aac94d0ee03b86b14a5a4d5222a3a422e61dc3ea3a222314ae92328a2d44e89524e8384e8c127c5f8b20ea518908489421dc3e8a52c25345191125a4544a82c8ea274d11211842844888f20e214519611a21843901f88f0ae164214bd1134545c48b23a4888d0c128c4a8c514a1fc1246096a1633049f0912748f9450489150914942b247ac623a3d89520a445413444448ea92222a68244968a30ee2348692723e5348ea8225a535471d406b23c8996f2962144a8a329e15c2f8730ee0b23d8a7a2a888889a221aba94904b48f58d2509128e49c750911fc49d1f1111593049f0a093ea6a422e225a8e91f26a5cca68a313a5144fafe448a485aa221fc5288d0b54544a94513a4b44b4d112d4744444f87218555)))))))
(br 53
(br 106
(k 8 29 0x41ca108f1474b49291f169554912be48c9993528a144a69490c11d46910d0f4a88888ce27ca091d14932e584428b591f0fa0f69b9672925d4a68870912144988b4844e8a0a0e2ccc909086908727647511192cb90f2462cc4a8b2020a762849187729252d111260ee3189f2be1d441cc929a3c8608b8823a422d451ac21f451d1113a2549394d4e44e42b24e4914442395f2d25045654923e52c598c54f42764f49988f0e69091111149caa95115f5245e487a720ea242a689119243c4a95f48c51d150479274cc45a4a62c5257708725a454ba8b5927484a69252ee28c3d98b47c11c2b2a8a1e8384e464a8e0ee3382390ea59a209d43c8e890992314bf)
(br 96
(k 8 27 0x889225545982bac20f69e83f08914ca982b8ee58c878449252964d43c8631948388b2fe5ac688a714627241c10a229395e40f98f29a1dcb1896a4657c7384449292120a384b29312448a9550c648c8f9750b1921564a992316362d390755349985ed112a6494838e127287a6e22251cc190f04941c4453b091494228a110a53457d3319c4e42668a91316a4249092310f4b4258bd1c24495510a0921ce8494218443c4284f2aa0ec908a11a43d8348c62c42244dd39282112918491c22469889ea1244c915848f1930a119c598652fe5ac838632262c4458a73242aa64c5710e43cbf96b1a241c4586514629c7d0531251945986322652cbf8a32d64f84e47b0fa1622383397a1468488494721e41caab0a30a3184850f2723480ca3b83e8aa2849111664821c8920e4f88486912124a4d43694d0fa43d85192128488252d50d)
(br 131
(k 8 29 0x8e91513b4b4d128256c738470d12fc4748488f11543c73a8a27c5ed3712304aab25449c8b12a65dc5d5234dc198122aca5ab082455962c4f50913e44c8a89da4a21eb589c89f0b148d7d04e50f2748a9a22c243c51d7b4742744706893a5fa221625a4bd947212122919453164d49992522a1d44f85892a43d0d14713e23a445231ce43c3a94608f4445f90f13e11e9b8319a229a5185a8ea21c8b092a7232a969092266482c95921e2763388897e28c4f84e9924f473)
(br 136
(k 8 32 0x32827651c3c915224910911dc4849889d0f224cb11c263c51d2323ca58878f60b2194a5ae25542f69d832962214599552963853d17e9b8d113b13728e59c8a88543c4ed2d1c244c9884e89b86885e9224389323d632fe116b8847aaa11c5747709d29d610d117e11c3baee08791e4493117e52cb593b1634f470a720d12c229c4493a51814a3391e2589da3a0288b243c9b8771264794b17e11c43c9d54c4dc2844493743c8e84b0672fa4dc28470ad212c9091e1163484dd0f1372c44e57d12a44caa91d1374f45910f2d449415365c8f1210b22c43c8f69b8c992321e9e84e9615fc8992223a21e51c9d226b584702c24f492922dd9552fe29c7b52c5f8ae1422b649cd12ee24e8e8e613d13d28e96a6e44c9f92705845a9229baaa12cb597f14611c3991d17e84811250949272242274b12969b9312c2554928a309148c2d51d08e23a708bf4343849f)
(k 7 23 0x18c910f60fa0f24e9621624484797a1cc3a87380a329d2323c4ec9d0e62fc3b9771ce49cd109148429c7392708554c2c9590914749aa1e92843d25262868989270d126a878d2068a724b4b08a512a214509465545a9532c61a42c844a1ea689f07313a648648488a11261d4bb9353763252123e52c8795513e9b811c9142449ce1)))))
(br 69
(br 106
(k 7 33 0x12a90935292574a295522215c4f84d1265443b87d10a3c88d09e95a3090d2b21a4968c509f1a2608a505726e11c324771460c91dc2f0c952443c8f13e1251e4ad28443c4f91141c4749c8c91b41e4b508f1820ad0d2439422d51502c8950750ca3c84f226478688fa1a264864a1a28c628928932b41dc438630a22b4519422225043492327a839222be5cce9)
(br 134
(k 6 15 0x9da1e0870893054720a24c9d9774e44ec60843a3a1649ca2229a4249d90f14548d071bb1669284388aa0ec583d89da0a194c915f20e748bf)
(k 8 27 0x1dc910d14e4b989f10717e568231660aec989c9620f69285fb162422aa3c89192a2768291522606357d250ea2ceb58b50ad1a2a684dcad26244cb597327a23a3b8754241d4a315b1372b53910912722a9b96f14616a91a0e22257c349472ea574319491a25841e90513745457d3913b43c18cb512553428e8893541cb11ce47832a961071221ce11c8f3442b54d0914e4224c513e2d426e5692d0e62d6838bf1ce848a496728e314968a12424dc73a962422b828292a4252c368b52c42129ca62a28739370772b4c904893d29a414588ad1ec3448989c83a1a48385f14613c09e1a47526e2256107d2c42c48289601e5691e1074ec2b1ce0a11ec8709c91e3181d56f23e0911e4244b122611eb08b307e5fcb5ab612c1d4ad16f414508319461744388e24a444a69393260fcb18a30965ac41d612fe5dc7388762c23c9c9051cc0664dc24ac24448f8a343c4f54b0371ce6488d15927cc117311e57ce9)))
(br 61
(br 115
(k 1 0 0x0)
(br 135
(br 112
(k 4 7 0x15a4744dd1113a434b086d)
(br 189
(k 7 20 0x23c49423c9b8479aabc8a626e508dd94d17a294a988d1f44955511159c1a2dd93a2664dd6121a09ba8e4cca992323a4e468b76648a7a961420a63e8d12aa8284854708c3045086494e59847421d2d51c5c52324e4dc525951372f4a58aca9a2a682ae623a49ca38b9a0e24a8893b2c44ed13)
(k 8 25 0xc99a229921193304a68d3a1a1a2bf96723e23cb092513d41c0584e84447d23e6894d2c2354344ad07d23e5389b9820873050d14d59c54c4144390d60c8f6ec5185393b2c41188f88f0fa8984148997f4ec4957311306e3049995a14f2ee52c9995314e5fd3b0ce6881d91e08c2769b90d1462266a91f66c8394206513a1266aa722b45086a91d47c4854d17d28a1a28e89aa4e92830539554455070a711e24ab9907584284688b11825f4b295306a992b088920e23d130509a223d1111128a5e8514c91a2594918892ba5f48a9591824ec9995523e4742f53913954c838a2a9229e49511121222588b2b584ec999424f44888f12629cb3)))
(br 145
(k 8 24 0x12111f3440b24883149121a1fca4912345110d128c1228896128223555060a76928a4a8a29298856d4f125515731712c41d4b3089137304a292519c534224913844f45892121a2cc3a9451c28e8468888d11e4d50890f251507082a4e4dc59cb093d242ad8bd96b5145151d09128aa58589111829d84ea5a2c25985153723e708489aa9c81d4a31732c2534d1971112908869490f21b51111d2c415aada964141e555088a42598908772445253112d384a112504d414908c121a0f23058117f5542756b12124e1dca892d1822144849d0a2174489aa28a539070c12c4c9)
(br 142
(k 2 2 0x51953)
(br 147
(k 6 24 0xa288f2f656c328511aa3049a9530f2568cb8792f647ccd8baab624ad68bdb0e29cc09924f410ead8e129e3a49eaaa5fc26ead93d3026fcd591f14e4ec4e9554e44841f1462f69989cad65cc89947)
(k 8 28 0xa38ee274484a70a749429d4f30e0d551d1f2a623e23e6a86aa2661c1f85693a494bb94f07d4b022615c449111d2a38164944854f02088915d6712147cc183bb0e0fc3e953051a3e4cc8992507d4b34e14b2223540f95526a9daee8689314519c142909451266bccd9a70ce47c518e623e4788720e029442922889052ba324a0a42554c981cda72b4869450c52ca54c709452125053909347c2963fa9a1229a890a6616f53c21ca894d5ec5ed452a620a9995917b5542cd3909c85e2b54b14b5cd2502251127a1dc478872443a8c917b2969293512547d2d06890e164a48ad192514a58c18ba94513a2d29c89caf6a391114a306ca86314f11e344568b314f674188bca4a24abd830a1a0f252486a229da4211e9a896a665344b4a595327a8f9aa12228292a0e2b6182444a98b12ea24c478673062724255b15b5044e5051452b5bb09ca8e424a4969266544b295320ad3899b265548392545537))))))
(br 157
(br 162
(k 6 23 0x10f23a2cc3385d26a1250ecc90d144c2fd0921a414588969d227215b23c1e46483927a4e4a49aa0673243c949214b684f29a29c5f889a6a2cc4e4e10ec4dcb121208e74a4252c4e523)
(br 29
(k 8 29 0xa38ce2ea063274d52ca414aa94d2724389b87e6ec5a8b39470c108516a314528b117a5d4829554453729a2be9c81a53728e9691e26e49815921d2d0b22b51127257d9303548f4853505648f0ae32421d932aa9b9bf35665cdd8c99264e44dc3349430453d11121414304650b0a6e0581f0c90cc689772ce5342393d1d24e5310a392d2e219442a22304aa8c90ad2748693942411eafa3a0ca1e43987729c59c6a9412d25544e87720a4d4539110ca4c4bb8b3a3a49d6b0c687716323d591622d4bb8ad28e5ed070539922741b4891693a4294b512124c24c7489d354214d12fc434399074cc354cd84744c13723d83111166a388894e32429cc106629e9c8b117e0a3a7a4785f272524218b131e62c2b9532eedd8478a715ac9853a0a11e498709494d44843f12128eb58a495347419423d211c24745f87312686821dbb0e624c9a8a741c51d3316144d0f)
(k 5 20 0x3a9822b4a590d16265c82856a42242b393526247429d3908f09c23c7708f2729395f17f5dc23d6b)))
(k 8 31 0x26e28a2449ba4654486a4260c3c8b114d4f4ac856a6a43caa856a9e52c9f8b596f26e8f890a6264cbf9612a60c12aa1d49e88f48c489412b22c29c8792920934e4a313f4c42b94b14d4342b51f41423ca9a3a1464852d0a306735415c770d5304318b3b162ce9283b2a61cc4988f26e15f4e4b389f04e43c9892d21a15da7139182938e712c48c4e9392a65049889f0ee32614cb195518343c4f9312965dd3724a096868a7a3a51c5c4d521244c93a2216674907))))))
(br 100
(br 85
(br 116
(k 5 12 0x14508f90a66ca58c14fc4154f13629e5154309746c5c907)
(br 106
(br 144
(k 8 33 0x418871843594503b94135e5146286521a564b397d51cc592d44c1856314112d2ba51547292534d10a294f2eeb5a962260b81782b2a214f1eca190d2964b5474ec06b10e8990d28a3142392d51cbb9632ce52d8318712c1dca2a3e16909a44d4701754334453c4e8ee056d496728ab58b5afa938931272865f8438158ac8428cab494f126a18a197e1dd5f07729e07f53c419835ac868911269182193b07d1423b9670fe4d815d470851dc3686508527c1ec7f1060f64588993b0dc23844c7b38a664a79632bec3893ace24c49c915fc5bc20c50cd113631448c372c629e9da8e24c2d22a43987b50c4e861296438a3b061f8508898ca8d83592e11b344868c50d623ea28bf28223e3b84d26a49d37)
(k 8 24 0x438635692f61dc3a84ec9108226c3f8854b43e9451724dc2c5235040fa8d9454e41a23144da4a48d2716b2468f82824b42396f0fe5452546ca7913246162938a8ab21828f8850daa9847c8751c172488a1272275351691074b4a887f246314a394358424a6897e23e17e928b92761ad49085041a824e4910a944c1a91f15149c2f8418b2152a48970971dc2149b18a0a944c218732b21341dc5891f28e48c1cca191f4b46b0fe314a49352842449c8490fe0cc4b87708a164a48871f44c8bf4745046088e89ca9e4d4ae9071393049b91f24e488bf2461821f5490c144d0d))
(br 96
(k 8 20 0x3282a8ee2c220844d4707d25c9b89390e2264f8438961364e5052442d292889a5aac89282f1611dd5108712544d0706d3842261c2226928d61d42e9221048284a25a4d54913909144c9691f0ca10a4d88729a84841c1f87b2820949108a224ac9492ea1549285d2c446c9a92d1a9132928b11c2248368992fc1614c4a194929e5ec5f539063434c2a8e28e4392523625c9b88989726e49d3b11347c2763b82251316924ea1a8e2923591f14f62c494428750ca1ec938a48ee439671472260ae8297524ebe89706b46c5bcbf5ad21)
(br 141
(k 8 35 0x1a2036a7663c548351aca09432ce5344ba0e10a9191d34e4fc2784729e4dc4dd2104e20e20c274278351065088921c2444e89b11222c4b84f29e58820c8720e5ac2f83f87e11c21d130b154c368355bc4ec8994d2d648c989832de09c278bb92e4c8a980e0f61a29b93f22611c4b8b391d2c65049094f27eb582706c2124291d242498a9a3e22693810a4b91210a438488ca34454c9b1211329b8ae05e90a43875139212104898d60824dd211160d6688b106b2e41f43d8ca0a152c5c9320ae4845f0428a141c65c8720c3449ba3e24865d3b29e5bc8e8a7889041a76425970ca4fc8712315c45800890a769b89d9622ee15c97043ad68f84d85749c20e359322e8928cba3e314aa93708559c3280bc97424209230a121c1144921a4d448432a3a2c55f)
(k 8 28 0x9182bad62fcae90d28a504a590923a2123b92d24221c58844c4c49a9415ac49d1d4948690925a4fd970cba6e35854cdfa4a21d4304dc8525a9293f4ec246485772ce25c4e53722617815c7f1ad4dc430438fe54c3b8971214dd8309d9434848e92d05744c49c909352445152326eb78b483689110a438489622fc31e54a260da9a89d93a57421ca58504a890a60ca78b926e9da5a1222263d8b15bc0d68e9320439229c87f2465a50d12723a84a0e087226484cb9532fe9287712eaf844c850824344b82450721c58890a6e49825cbb8d12ce10a9b8a2a4e9290947c1312a2344b294910a41c84932584a09371623149aa72296968aa8852268e91f28a48547)))))
(br 115
(k 1 0 0x0)
(br 145
(br 61
(k 8 26 0xc10a89832442a698a5a8d87307928e6a82c4c11224c48d9254344b49897214930498ada1492c52709ca363554509106a8f25883f152654969751668e86554b2b42ee2892638453c2a2ba91d28a2ea166428c51a29b8a09453846552d0e14d51b16b4e4a48429821a71bb70c09c774ec8d98911b5049c9350770c6c189f0d15344dd450f229eb98a3b0e5ac0ee9daee1222b863c2b89f28e1fc488a92f61dc9b2723146044d49cd514511b4eca598d10a352628d1292534b393930e51c938774c5210a3826c6b4c44393952c8e8931c249c990a4860aa6988bb96f384b692129e22c9d94b0d12aaa28569210914949d0499252756b13114d484b29352aa514a489d4341e4b941411b244c790f34e5245c9374ec4e51d10e43507)
(br 73
(k 7 28 0x26cbf88d354ad91f20e594aaace27c928ce15a2748797525a4398703e10e2b8730b12e4a984848d94d59cbb95526a4fc928e128286931089172434990969aa54ca790d2422b4bf09121a2e5050ad5142760a62cc708a8a62112ba90d46cb6a424fcaa9352724144154d105276928869620a64c8bf0b141d370b923641ca7)
(br 89
(k 5 19 0x8d86b13252c2b8c125a12c46d4521a2e45150530e23a539471362fc6a97f)
(br 95
(k 7 27 0x43a1a124c11aa0da4e49915a3192d0ad1325c8a90d510e4e899a821310fd2102e0ad1946aad6132158428ae1aa2929d9ab33652c8394127256c448990d54840984910d43c2597b0da1fc1587714e5ac548ad19c1824d9070261243687f0a62a45686b09620ca595f2ee15c73)
(k 8 27 0x21ca584b13a1fc9988528e24aa289f0ad106474938a7029cad46c4c4c121c96898a1a236688991121dc15a8d8911321dc9394724a2989f20a1325c9160c124e8db7618215a90860a3615a9389920abf8182458c1a364389f64c106224c128a2e46889d10a1dc6b1450c64dc8e92529e1dcd50a71aa3381fca0a96838358839aa1aa9293713a4144145717247441c67137514b11210ad13245853afe41c73018c98b266083b8a7494bf8a902e0ac2729b84cd37194868b913a69d051051fca28828961aa8d831a3a4b413a46ca290f2762c46a89da92bf94121aa582ce4693121a1ace08608a75fc3089f0ee51c0ae6aa4e3188948418c23a339425686046314113ea591d2aa4e49687f41c9b)))))
(br 157
(br 73
(br 131
(k 6 20 0x3548d8894b4a99392ee474288b126a2e42750d12d11c04720c35a262c4629351335644c9221aaa482ce41933244ac8732ea2fc4e949494495370aca72878e9)
(br 83
(k 5 16 0x588762f4448f621c5f8b90ce4144889092523621a419d221e32841a122422644890f2a4484ad)
(br 155
(k 6 21 0x46c19c69cb89aa15ac6856b361aa18d612da2863547094f1222fc4d8893441ecb101f4d526a21c9118a224989610b3234588ad0f68da4255410a2b4aca4253d090ad414414990b096d484bba1e1250954d)
(br 35
(k 7 20 0xce24a4154509112d3548721a1aaad83543286a90ec68b13425052104f15b356908bd08b24486aee10ec18a78354b591b5dc419310364390d226b780ce9099b21a3445f9132a65dc4593123a2428dacebf8a78ad3a408335487236554748a61213a50f0bf07d59c9906ab4e2743e8830b218c5694f0e912c688bf07622d33)
(k 8 28 0x3a408d10e26cd51333a41dace9086a90a4fc8306d10a5f9510299062fc9c87b4744853504da42968244d543c0f82c45dd2121e4b4530991ec2fc852ce0fa6888915a4b86a8971d25643d8e60a62c468aa609959ca2a0a242848355670fa3445f93f2aa3a44950521e0d6439532124e82fd1d15a5c8829092423a53116b026c6720d412a62e48e97f03e4249885c92e5444c84e90d1aa54c5c81f1a222c9889950d13057c6559c15a898484d5244970a090a5e835b062ce225af09701f906909551ec5dc4483e12e12e3d8bd2de60c7908689b26a514b09063443e8892c421c990913a51b)))))
(br 61
(br 163
(k 7 28 0x10f49c0d121c4181e4612344d843c3b1d269c358ee6a889022d0f3547517d5bc184548b11162241a850b06ba86a83e272428c503a50d26a564d552c3552714e1aa3a49d19b4152114f4b424260a6241c41c96a1216912241943166226458a71214b4468892ca0ce6284595a55441c850ca4c4848994744b48e9492623a4b90e91aaa28ba90d16664cb0905212194989652aa2e44e89929a41d37)
(br 153
(k 7 30 0x414909132965ac5f42b2928b33026a44597525a5b4b295b2aa44cb09aa226a08c7aa651454d0521212e8e82f46713a264459531944949c89930a224b2945212524829a528210625da71d2584aa9132fe41d0d11d2e5671a766c44d0f0d5181434b09592b642489889a8a24a748b95bc3b841c8310a2644b8ad2423548788b0ee3a527)
(br 83
(k 7 19 0x2de13a5bd252a24d41ad2d24e4251b21e47443d050b79065442621d9360e64595b07349c22c4695b19420d61056aee4b8ba92537e49c9a8771a21949c87328a2481e51b2743058f21e28a56ce94842363689b21e8381e456856a8a4249682a95222446c51051274124a120c3990f077304688b910f22c87)
(br 131
(k 5 21 0x52c834e4ba83308725cae8a5a12272969490b1544ac91303f5fcad8d666c5653724e60c44d0f)
(k 8 24 0x9389d484485251720ce5895925a2646a91b1d205d6f04356c898226adb4e63c4c91b25c0d513a9093124a4d4969515bc4b91b3ae63d4f0b8aee2cec7a961aa434a890925a19cb597f2863a48991b0660fc0d86e0430fcbb8116bb81797726c1f817ab205e0d8650dc1e50924e56d6f1971c23b955029ade828b34dc20c0b59255844486515a418b90e6b785e14b35e44c5c8772d6b78362ee68805eb3a9649c8b35656c1cc86927236274328894dc296236296b39061791d35660c4ba9e43858486a424746a94b1324b4598e928644c8293534e04303669d211c22c4c98b32962649394d2924d482a6e87863c198ce2c48e81f34e236194508d52825e48e9bf20c4b8892a63444844383710d12e8d93125a474a1aee43c2ce4bafe54425c87b061aaad81429090524a14d97212434e18630f22744b88903f2ee56c969052123048795526d3709b1aa264ac92d22652cb597f1dc6b)))))
(br 131
(k 6 26 0x96ace0d4d517a2249f94715a4d4749392120d64e8430ee2348711b29c9389391d23623635a1a4cca990613687937)
(br 37
(k 6 24 0x17e43cb329618c219370a122c1adab1624c48724a60c4197f23606c4b82cca08630a657c4891b21e2c44694f1122b48719c3b82b55b49c4d933)
(br 153
(k 4 11 0x13928a92931132b394f25a43c5c873)
(br 33
(k 6 20 0x2c443c41a426a8e92964387497209c28e7494e1d2398878b949c3545c95a26e4b85cace1d24e821c732261342f8750fa274bf94b07e5ac338970ee1ac630ca10e1acb289d1a22e49b95323a4489b)
(br 69
(k 6 23 0x1422444b85e0ca053354910ee65c5f98312e46c6b1135b45841ad2520a5b43298213c2fc82b260aa1f4b10969723a8ad836109234ad1d2438c51120bf3041364187924e1cc3b90f1122b4198873a42fd1d0ad51ca7)
(k 8 31 0x21c0832446b15f2656117e53c688ad1122742785311a09c106438bf0ce539830598c121ca28bf2be5dca3ade02c28e0a9304748d508d2748710d11c833061a22fc4489d1ac43420ce917e51c8290925a2b43a5452a62e44e91d0d6538488a70c24c8760e91822658123a2b4cb91343c19c6a8650d51741f8d10a91ac0d83111b09c2c84517a54c2a4690ea1584fc8996b3162d6d396732e5549890e2fc56ab617c48446c20c4e8d511257c3587623429e29d1b4fc898d130656c2e4bf21c10e74a1e10e0d97f0ce39819c4f2aa4d83a421c3a45692d59cafa36414a98d523a21484906282355130748ad29ca391d0ea0acc18b11aa1ad2106756c398a388743c630749412aa41496a8a49420c9d09d66c689531723548690f17e60cada4e0539064348722643c0d95f04e60cbf8672b60563a4829092964c49390d2fe19ccd8b921e1ad471dc236358731aa3444692715a4b8848cba5a49537))))))))
(br 163
(k 8 34 0x9088791d28a2f68f90729e6a81f08e57c988aa8ad4dc22d0908b18c3551312d2125c89b0e94145141d24854f10647c23945354cd93326225a5c90911f15c21d0527e22c899661aa134748c12c6554939352624fc22d130c124e5741d87729e3189b2661d2a290920e8686a8651612645c8890ee41c6b12d20aa984841229c92732a5a4c2a865c450d4d23e1d4ae9652aa1429a94911a106a789927e6a905090a2649c9c93f51421d3120e172848458c64cc0f9535ac47cb58d521a5849f97f20e4d49986b226484a989b52c116a689930618ca987714b1052649b11210f2964dc9b286608a68995ec2c21943b94f35460ad60319221e44da725c8269431124145995a1434341dc1b8473543588b20c4b50727c24224e748b126a1d28290933627c4d81f2964c4ad90d20e3d8472be10e41c6b1324dc9d)
(br 131
(k 5 13 0x11d09b27cae8c117e1ac8494b23609243d1307e21c3552d)
(br 142
(k 5 25 0xa63189f2e643cbab2e2fc908872862b4d38b317722c159872ce1ec5386707e14470927)
(k 8 31 0xe910e2a6414515431054cc9ba4a2a69a8a7b563449f94104e9d22b46893926a4951f10513e2cea28d128221c8fa9611635809b296828a754ca693506b27c6094110e22c969454949f91f4c4cd8a28e915a4e4b69352c653d5b08b20a47d6b0a2a0a52c359371aa53cb589b15a5c8153544af93f272574ada8a19cb08b90976045150d26a65ce92c6344b594d28652c9b874a628d8a686513a6b4cd8d515a2844288d0d527c358a5a824149994f13646d21056a4227230505384053494a487354c43856ac62a64487726224a4d890a6653c2753f2aa14f504bc96d2aa174439330f24d4a4aea13a485672ca07b26c8da9a56458826c5c96b54c4ea0a4dc2924d8494e925a15d7b0b95ac7092110e5949aa1e56c3764da1a3445fa4e0a7a5a564ba93f20a5ac08946c9ab2e6acc594b2d62b44e8650e612487a4a3546094330ea983da4e8985695318219c4d87b2d64fc27d1324e46d09))))))))
(br 104
(br 115
(k 1 0 0x0)
(br 85
(br 142
(k 7 26 0x3548711e0bc508990fa5b45289396707a48c8f931236264aa9452441452c4478912a658c4ca7244c8d858a6248c2ea2a1729e80c92a0488a121c3b883454a310715258cbf0bf20e5ec3f94701acd52443f84909a28c28c8a8ca5141a9110fa1545089514a20c874b409550c3d91122a5b4b087727625c2a5132464f4989492c43283694628620c2c8a90f61f44b9270ca5bc9d9121468d8a10ea24452a4207b2a445)
(br 72
(k 7 23 0x8a90e4c4a38358830fa22a5c8a3a264f4ca9852aa1614b49e931564248a09120554e40b4448b29289187d262454a5aca6083e9152645849385c9aa5181d4b908a972504d5132274529251ec12e3582f24e28c9289d0aea9895047cc127aa196111f5c4bf9552460994548f923242495311c2514a88a941424e51d2d08748c5287513a254a992541c1f41d4890874544dd310320841c895139124454b907b28c30563125414bd)
(k 8 28 0x831263688906a1953907d28c2e84b092284829621d496858458d0513611458d2522a624b68d50922a44ba4211e1d41529c85a53c8988b0fa1065089b1b4284a326260824a448193043e8652a2534b18b115224ab29310a3a4282860a5abf82a8d5152b8854859226414164498ca1069284b17e1526a8751c23083548d96247c2b8552545283f84b453d154e42291b2264f4988b11b4519052e43549e90524a41c1065498228c4a8a55541fc0a3a729ba2a2548993d2764b482882982368191464c810e4dc7d14258841a8e49c9e93120e2729284791211e3280c29ca425182846d12c2c49897217eaa90525a295451212264545193720e2a44542ba889511c24ec9394520c1452629c9230d61248996f1262a48d92720d210aa0f6928418d55644543d1475c44a82cac65888a8a34b44493a01545921c928611822fc9e87f4e4498b113628c258950ea294bd)))
(br 145
(br 49
(k 8 21 0x5448889d1464c8930992fc355210992c426515049a42634c08a522ac489d89149412260ac22424b448a3a2422f54528211f24a54d8118d0752653126620ea29630935b41aa969222364dd210a745428a3c8af9aa4543a92d15a24439a3a9c88789b9224746a8871264cc4c52128a454418ad14a5045e8d20d51423c86a87b2742c5651451a4aa84e9324dca39050b11aa274a2a2a1323a8348a2a3a49845a5a21e4284188b2943543546710e484419822b54914514f23e61cb696326e28ea2a2a26e9990718224e41c9b9153545148ea621622a84589b1223d8998ea414b9)
(k 8 30 0x11e2a4b79060b129a2646a93312a21c9b8f208e89528a5dc7928d1b20e06b4cca92760832c4479830ea4f44a8d51523685ca5a4990504b52c2e412c4183f28c8b0a31aa2724c97e02517e624a48692362646a88b0562a451926428338b926c1aa4544d84928e58882a662b8588519068784d89326610a51809a3a524514e11322b4508a505c8e12de41c9e94b29e4ec988a521cb104535445537021c792964742a8751aa2b49da7221496a4a1623843592d106114a920a16228a96a9a3d84c54704c4b133229cb696359c6a8852aa3848aa7228ea2851b063064ed0f12a0d65f84a8ea24a454aa96325a1643a83f29e2fd4b0792b49d07517a41c928690ae294a587b142254828831c24884393b2361ecca8879aa4c41f8e120a28e4c48d8a92824f54d0ea214488ad4844eca68870ae4dc1d4439162b44156d08743c2a52109d90e5c9633045145c90709d28d27))
(br 77
(k 5 19 0x5c8499130359251262741a87d1ecd522257c7091d03d9aa58856a1e0f63a8878539224c85397e9d927)
(br 175
(k 8 34 0x2d256c090a764948e91620cd50571265c98b50c24c1b306276258a1921514264630aaa7644d9711e0a286620c4844b24aa193f22a44cb998b03660cbd90f13a64d6721c8f93304988b12d161484b29050a39aa2451d22a44ca289688e224c58e150c8f90e3594b0272a39722844a85f29628e418bf0c653cd506aa8e4788508b2b46092526647d6b2fe46ca98568aa85923e244354b90ea2b49311e3049711119c03a9166a88515a23c484c10c627487a8e4947703590e22d870751252449c94723e4547093329e19d3705f8632364dd3b0932e46097f21e61c3b8671cc1aa8e84b08a5343192123e514a786729644c478732664944e86b2365dca3)
(br 157
(k 8 34 0x6512511e28a484a093129e3285d1724dcb28992c4aa89b8b92366084393a1064a8731371d4428bf15a15202a858a8e418652b266c8712e60cada425541065dc359628793320e21e9391b0b107b4e52506b4b421c588ae21e4e85497207b43c9986b2644b4b6a6e106494968570fa49c9b8b908e4cc4b9072364744e9222b408790690982244928ea12d23a838e612e12aad89913a5bcbf354264e103d93317e4f45887320c879132f2106888951254144c8b90ae4dcbd11124a5548d91d1aa18c3085726e1d443c8b15a2443989917e52821c1b51120c16290925262544b288f2aa4b4444bd4e4998b1a0a16244420ca938666ca8a0e44c2c43d861132554998589451523ca3a2665c84e51b2444953709d2b493)
(k 8 31 0x27243c9b93219c4a88f13a51452885242504484139484a492d51c60b4e564dc890b0662cbd890a96296a097135424e5c95a23a4b50705c9325c460a221272e4751951aa1412c4a287522a6e45689d2629093325a49c5297131622c830b938413924d2d28a454bd06d2663983548387f51c3a8ad17aa68458c11624cd0509c8f658c8e93749422c568930991264853931649420d071aa26e609830e63185e93d15a162538470972e43f89ca0e2551b08f85883d8472920e40992d1f50f12229cb08892621724c83550f346554829730a61742a898a8a258a115a0fa4c48310a34e608a512d2625844197a28a2f44cadea3823e69c4ca72384a683d2262b4968a10be224539072663d89124a4e87311e1ac8d94612e41cbf)))))))
(br 98
(br 85
(br 116
(k 4 12 0x14f20e46c9e98f2c64d45a94322259c4c547)
(br 142
(k 7 23 0xa22850911e1ec2844528a1557903b94317b4b48993b26a5c4a1332222b69591274244b8b7a3690884a722922a4b10888b10ee2948992d1aa50c2aa423282a5792e4988939c20ee03a8ca908492262151120e08c2e91b2620625c85908a1847096a12e222938b924a1726a8e12862fd63)
(br 112
(k 4 8 0x2d64b89f051a7227d2726e4fc52955)
(br 79
(k 7 21 0x1470da2d45f3043f82f9aa2544286b0d50bc49c0fe1ac6aa4e1f88e05c50c3709091f044a3e3d9350b14456b12a05c358ee286af89892109391321a2b2848b926209547304124b106e2d44a88507f50ca3032a86225371111624b86098328a51c848a929a4b5070b512d2e45889510a2244e4a91074dd23)
(k 8 33 0xb124e4b4236909524442c5670b13544982ca6e23c48452449c9690d2465349b9128894507d35454951262a385492e0ea838224830ea5a858ac624e10d49c3594f2464ec9884d22618c1f8850772342c44695311c47c869512fa48c9d8855ec1d48f0892a40fa3b8471b4534584a78a911a9c88a00ea18469310965ec1183ba46164b994312144c3751c27298ace2d206d2344583f2da5a489943152a38ae047a421ac9888e46c0b94358c2b24793b24e53c23d6305e1f4269711622a4b493f4dc08f4254729a58c9193521a15c4e447a422a6889652d451d0705925cc100bd112c62229b9351115342385704183a8850da4dd110b23d83db06222518608595dd210890774248f149354a2a8e2a49291b12d41c589420752921b49686088f2850929a49483830a722122c8369aa514424a955422206620a2292d27a4dc8f10922c4996311a3547528a2a4b9)))))
(br 79
(k 8 27 0x15351c838732de2a43e94352c21e146564c2a8e5c90d24a50c508950e62a46b04e0dc112a38770fe2349894f23e28ea582b2de4943187319c4b81ac4b96b3045e94324a4187091128609c4b8a6a0e1cc8292549c1cc571261663848514b4dc748328b90be52c9989111143424d6b03d28c90893a460dca38b305f1472cc6710d20c152444939071222e4ada1a0f43284526e3b8709423d83683a92249c8387b1422145c44b0c1534548e935422625a4e4572624cc1d51f19549ca1832a9a0c64288e92d41d470e60b90d548498a8ea289c82b8c148415ca4a629188395f4dc41c170868891723283f1224dc928a30dc4dc2254741418c8292e2b63d8e10d53a48b)
(br 73
(k 8 33 0x26ea79222a4ba8222eba9e3843f93323e9c848a461394dd610ea2364188d84e61c4443f090962414aa87530e3848f94e26ad38890a79721948f84528c1622a4849332263d92126e48d8f0a35344744f53911253c299872d62fd4304dd111ec98a4a58c48d0f00c94d2429191b11c0a25489b9132443a88d9c228c8504492e50c91abe23e46ce912310920c7490f26e2122b84b2be47896819420c914ed2104892e1229083f2469c8bf057104a68271d26a83545c9254441398f31646c4445a9622763c8512d62a425c9ba12534444e941c10911288935292494348791521cca293306509116243c598950c625c3a88d3543990909715c46d6d484425311111aa5c843cbd23c0fcc794e122708b39d221e0fd074ec67)
(br 106
(k 7 30 0x4882929090d2aa29e9ca764d44ed4d13d44453c3f22610c3f8572b650ca991f24e22cb98f661c4ed0726e57c48422d391729183a9662224e4a311124222cac9712be5ac0a548446ad25548997d21a43caf92308e49c2b8839164dc3a8b31331d247890a5a2542cc6b4ed47)
(k 8 33 0x1529082f48f10a224888912c622c2b9d208f3a48784888f12e5841e85d0d22543695f2a607b46c2e87d14a2542f0ca1e4b188b08a4194516a28cb1058906508124a381f0fa41c2b88b14e25c3288f2a658c5f95f21e9d9822368483a53b1465c81ea6e0d22944a8971124445a9092423045086b23a57c458e62225249c8a11723a8584912ee4e4928e93122545a9211372a48e897182598485113844e4106909071724cc74841a1212e60892a8a06459a764dc21a23c7b2126943c95b30e5cc238571722cc9b88b51c3f90f02ccb91212f68682b90a09c338a708e43c4b89c9061664dd1b0e918d3b28a41ca98652444e5632be28c8d08d962534928752924e42929084892523449d391ec4f46b0961827089094a16152448b0a0fa448a888ea72838b796a2fc4452d09120e20c3287314a174348e111223cbd0e1142224851212a523)))))
(br 96
(br 115
(k 1 0 0x0)
(br 85
(br 163
(br 144
(k 8 22 0xb7a9e4b4a68aca2a5f453d2735229291821c83016564268630be15d3b1091dc212245611ac4ecb093522a898e907747c18d24474915226285431aa8686a8594dc26e13d4324e2a44b4ac9151aa5f4749496b4868770c647c5bcac999352654bea26c28849432c659c248b115247c20cd517525a4489114f4e4c29351d29e8828869151d24193525a98849c9d97d21aba91526210a8f8a78493543a53526e3e815c2888d1aa1f44f92220c3181c8479aa9c9131523a49b)
(br 180
(k 7 19 0x11321a5e45087d02d54d424a4843841a9a13e86859444414848ae21a22854a722fa9d8d549c4442f043a2296896a6e24e9a8748a9a1244c98a3e0da1f48694f25a1b88888d212114a69370e947c328852622d43e85891e3b907)
(br 90
(k 7 27 0xb122411c19a2620c7480831948f13c1a90e0bc2082ca9e1228385d11318426223c7528c21c28c892e423c488c60d51d4519321352449f0239070ae3a8870ba4584449692309a18c418ea0741894f26a4c42084b1aa114458990ca2c44f8591b41b441a1a11624411c4ca26226838871d24284488526c20e4792329e5849a93906a1728f8418960ea2c84393e4349884490a2c44d8990752d6a683a9734dc77)
(k 8 25 0x1ec3a89888894d49c8f90d1aa29a3296129e23e4c4a793d05e444869431065dc13af62128a845823a86c79464ec11c8a92221a23d630bc9222b81ad2d23e9b8aa8aaa223549b93517b47c3a53f1092f68696114345453d13089946584749392248713d25a2764c57b1314d470d050913a4ac828d2d4243711326e4e50708327627a9890522a58d23028d39262414aaa3e52c4e50d2c66146a84c5431aaa78b113948c9d8918a917212484ac253448c2c64da6225a8490d286615110893a456484a262464548494f41d8d))))
(br 143
(k 7 17 0x18b1aa3a5591872a6a696324a08f2d6cba624842622e56b36ea589c93130a53490ace11e7082444b93f2a6b88c3a7a5543b96344c194b993d236a18518b393d1394fc55535163414709315ac5ad8349c484589052ee4fcb193524e4c44f9974dc49523)
(br 81
(k 5 15 0x21caf95324248c7090906b1dc4f94309f20e9c835a2607e938838961075bc7493921249c83)
(br 183
(k 8 24 0x6510c399130c61ecaf97720c11220c870b22f44785f0c61f4174468b913217c3aac626c9103e90e2fc4d95306c0b243aaa27649d7b08315523c10c7b006114af9532ee66c6d03a92220cb50a788305f224430c615c5a94b0875dc328368572e4899971364f85a88f1dc4c48998333663c9694b2be286bb95305749c9dad2167106438a90b25ac1dd552a63a493a362be27e8d92312310c3b843aaa2fd370a193b25a4240d94f24646c8993f0aed38450f65c4aa84193e75ccb9535fc14f44493ad648d07)
(br 144
(k 6 26 0xb39832b250c05046b27a4c43e88d23d67336d5a7618c3b8ac9432c21ec3b9492e21f4469313122a4cda6e11e4b9772121124f94b18313ed683593706c60c23d3b13e6b4bb89757c27d4f09f70c13ec1a262ce4dc2f)
(br 193
(k 7 20 0x5908f1acaf8e129e4248692506b27c9f85a89f2be5acb4a262fe9384f83596a1784ca3612e24a564838d62b29b883aa220eaa88d09b8d68a97f171059112084589071aca785c8ea2351112327c23c9913d3840f6358b893e8484ba0a26e2628d93f06c27a54d6309f44c91844a0a4349b87b20e2649894f33638484a4e3a491)
(br 166
(k 1 0 0x0)
(br 203
(k 8 30 0x8f2449f9a32261d45f90e0324b8488752d414225c912961f42f13e07b4f49f96931a5dcba8bf20a4e4a589f2e69b82c8e92d22fc89823cc9a6e48aa60b23a48287b04a0dc4508f1071072d423d1b20a2c45f89b1529c87d1391ec23c250330fc57d690590bc0db8f6b3a7644c0d95f27e10e2597f0fa17c4b81647b0bc25c4f0c610eb18179aa05ea58af82f24e9b88d85922a3849b9092b2415770d50fc1aaa0a0e26e11e4dc0d87d25d5324425c2caa99632be4348a83f16a46c5fa6e5dc444b591b0c60fd6705a9674e433137222434b5884a364d48aa0e12e21d130dc5fc9b95f27c6b046c3553921c3e92227c21cb504790e8495320c2361220aa5c8a11ac3e8bf554b486526a24e82848a4a11a20c6d041a3610e4795502e1063a8bf58c1ac9f0938d6296839312ce4fca793b44c49)
(k 8 31 0x59c3ea72142aa8634dc418d88b19152922148f1aa2e4129090ea2a45a9130915545089f2461f4870af91e4b89b9362fc18c478ee2aa8381aa4f4910f627c870eeb883a84f20a09443877107164548bf06458c2b8b15fc296415390b527c4507b06c49121d2522a21aaf8418b12265fcafa3615f2442c8bf0fa2a43b96b064564829252be9a8bc8e9a6ea985f9371c29189c88a1b8328890ee584bb95f24626e4250526a1229284fa0e2fc58c5a9062488882ceb195521caf9532b21aa88a4a1dc4f8b91c242486843a2611569)))))))))
(br 79
(br 106
(k 7 23 0xad927136a389931623e9a96b564c194d21a4949184f49b53c57cb11072841ec58927484454a793723e5354b04da8e28e5c89944c20e4d8992d643c8f95910e44ca38ee2722e441d1123e23442897142a98a988388b2c65b41ec8751c83)
(br 134
(k 7 22 0x13714b26c57d3353ca1890b362824596316f4c4358e1226222226a9a4e2128f842487936246c99372aa112bf9492821ac424a317f22c4257514d61452d3917230a8894f20e50d470a093951c455351374ccd8899aa633654d6f0632a68883d9092722cd1f1372ee988d8844ade9184d884a2a2e4709952ca604aa8552a55b)
(k 8 30 0x20a988a126c3583586715c8f923067554a58872869b8af8878ae1dc848998e61b449d1108b10e9689b8a5a624242a9270e625c3b8672a643c6b1352824f49693324e54c3390f44c1b451c358ca3d81793d0ee8f89c911296919720ca9083d8614b92120caaf96122648491916154928920f606a4d8e12b422aa391f24649c8487927a2b43dad62a62e47488741c51c2264448f93120e1ec9990f24e316829161ccb924625ca98670be1dc508ea11326e25c4285d0f21ec9091649c919252a60d644c9b1423a44391212e4dca69312124448988d09626c26eb09130ba5345693d2224b4b785c93617226ea5a0a29646a8e1cc51d2124a172918852cc54c9296f24257c5484923e50c919071165881161122449191f25aa38e111c224390e605c3d97209c5e87516a1164c83704519c22cad03da8e4385ca0e534908438910aa05c138b50e65dc1b8472cc5888d28c49c83)))
(br 145
(br 49
(k 8 20 0x2644ed49099111524aa8bf21e8696b12146c5e8a30ad1cc4848f167132554a49aa162b08355494e4091354b08734ec878a326646d071552da4cc489993125e451947504504519330a33549c972099136b387d29e434a48490872e4398b09162ce5f8414909a726a494d88bf26c2c8bd2362d43aa6e0b11464b4b29413121ec5e9224842c88317e5556f4c4444489392825242c83a96a27a9d84b0ce20c9990d14d17e29cb794f4844e50f1112b42b688a8e222222828d509ba429c91b16a21a418ad1392f423d0f26d27)
(k 8 22 0x989392922a44e50f23e4682b0bf1ac2a4bd028d1b11b555312cc4352110d1724c5410a11662fc568a90ce4849fa6e0961ac8f0548d646cc195b23e106b793710d22c2b962236242b795b53c4dc3545eaaa5349298d26a58420ca9141664c4827688a8ea488a8991462a4a4ae22e25744157926a5344d51b1994949684509b524418bd4c42a492883125525330a68f223c276a3a225b4b591b1794c5210bea924c49b88723614e4c4b69375849e97323e9c8909332b45844e4d532a554c096d24a2f44c95317227688a1e1bb51ca98911374e4264b90a33542c86a8ea242b984857322c22c6aad62824854f09b20c4b51b1112b52711110a272828b13847b))
(br 71
(k 8 27 0x9883593d1521e4494bd0da2143a85896a11443c4e46b24a66cad93f2de49cd50e6096468ad0ee4dd3b11211c26649d3908759422a5846a8792261ac3290656d4708a21e3b83b91629aa98890e638421c54cbd29c5982f4ac8890ea4c43e943244848592a666c5684da1e22c8d8b32724cd371ec26e21c03a762343188b26654c5a8672644dc5c8b11aa8f80f649c9089b226ad93323624ea998b27e59cb797b0752cd3b16a09b12e1f4589390ee9b90f10a1d43189b9162845a8791c254c329225cc2383308b1621ac3183308e66cb99535ac338ae032ac246c8321244c5c96f21a2b4c38470764dcad8771122362b91f0e6af8a3)
(br 67
(br 157
(k 8 27 0x2428684b25a4248993124a1aa2c91b05d0ca4249122c398670ea0e65688917a06b2441ac8d81b4929354348294e5883c8f644c21a58ae206e21853aaa1d446c2a9520b146c9711b1cc568a11690da46889a8e16a1e42362243d91311a5889105a12c2186b142868970e69088293543c1229094f16a4343e8750e646c469412de2a43c8612721224b9aa4185f93214926e4c44890921a41c2451b22c898ad0ea29c449721720bd4b498aaa5bcb084ba1a15565c84835a723a51b04692e8983296f20c1426aa4226e8786a9372fc4944194e2b4b3)
(k 7 29 0x20a05717b5553724e4843c8632262b43b96b0d528ca584306a9222a42cc990751dc2e87d142032568878a31848b08d1322b44c48994323e484159075ac5188e23e4b45648b262584be92124e1dc56896224538a186aad60c69b87b2f61f45649f97b614838a71123584b56f20d4703e9065881947b2f456c8990f0a3906b78572be26288884a3e4dc83820c989975ed2724a8685c87662c3991b))
(br 89
(k 6 26 0x9b8888d525a3391b11a11a9089b9520ce3e84dc7b214458b509291b1724345548d09ea6e1e8851ec1386524456835492a6e1b81f07b0cc4dd0f0571cc105116a58e12423d94e20c5fa7611caf897)
(br 163
(k 6 25 0x86810a0771ac469aa5aca18590ea3a42a44686b10a414a110d2252115a2e4444aa9610b94dd3108d2fa355270ad26e0da6a90905e5942c88b29a3288294e24e5e85c89b1d2424538894b53b0d526e4149914654c7b)
(br 175
(k 2 2 0x90959)
(br 88
(k 7 24 0x1aa1369ca42444938f643c0c84520e21e9b96516a242244b29512d260c9983da9a4d48893d24a63cb7a0a21ea982429ca1a988b3a260f61f4418b522d3b04e58c51848436a7624235539116444a98450925345196316a4551b)
(k 8 34 0xb1a3e41ca58911064cc8a90f2425344cd0d2b20971aa17c2c8750671ac3547d09222c2340f26a93656cbc87534ea7835a7a0832456f1120ea328730972e45695314b1064cc358ee534434bd09b24a1aa909a715a9b81f4d528620c749531722f435a1e106444a987d142484228890e62429b82c91696843cbd24270849486a6e43c9c9332647b04c8f65381b83a4b78f62b86b15a12e418cbb7e0d6c189b97a0ea538539322d49fa3611a3a423492955132244555371065349998f4149e83da360f26a84dc869431063d86b23660c5696f2b63557716a58c26e544358f64e4998a71c220cb796315a9093f17e939074ec20a46859cd50ce5bc87887a4e2fc43d79045384a68a717a0fc4c96320e9dad611a46ca3)))))))))))
(br 106
(br 84
(k 6 17 0x13b03688227648c9107922c598930a3a5a9e88a95a24e4688a9d29c896a921a410f4eca39491ce3a53927e4cc9b8ad11a48c83ac221a50913)
(br 116
(k 7 32 0x5f93d282514a589b26a4cc1e4369630fe27c3187316656c5197304b2fc5095f26a52ca0933136908671474545148b1151dc3d89a9720ee8f89a8b946c22a5c94d26a4b853c58a2a26c4e9552a2534a092d24a485870a295116a54d152b226c588c7a66274b194d2824f45453b41c2e43f93328e53ca891f2f62c48d87b24a26d27)
(br 92
(br 80
(k 5 16 0x790a315621c8987708a43c5a8b31d4288590d21f45888d)
(br 156
(k 8 24 0x9f28e2229d96d13b49c738f20f2918368c225a9a893a1a15d44446d3b062222938e72464d424d0d24421a26e8d93b09326a51d2d24449d230991843e956246b088d94b25a48c5fa824cca284ed43091434b993d14351ca9843a3639c918a3858a763d86b46d13d1265cc738751322c88f0ee2fc8695621a2ac5f93d26c1b56111112253c5854312659c5f93d1ce48d5b06d17e2ac4796131a4f4b3a922c259a3a12d2445194b13654c4f8592aa50426d9926646c185352464dc1e54909129686847493296278194750c2504b085926a4b4368992ac1e56d2d40914f4cb95b15a8e937166049ab248a5a8f84d8a7956159146a3821d352ac5f9452a6a189a95152451d332360ee5cc8694912646d1f11d14b5dd231ad4dd15)
(k 8 25 0x4dc246a792712714626cab2e24ec31aa88a352c5553d0b244c9108713e21e4995535a664278164ab0ae92603a3a89e27c9184994626c1b42e89e95652c8987714626c1b2441b427c790b224ca199954c59a5a0871d4898770d646c9b87924e504aa84391b0f20c4ac9372e22290d10d4746644f91d22a0c5491491742be4f8ab12e0c46d2d4086a6e53c3f90f10e11c3b8652d621a8393f2960caa188da7a23c1ac4790f175510b2489620ea1fc8a95a16a4b49b999092126af8971662c4438d21074749d9652e227cc894b03ba4e1e4cc981126ac9492aa5d41ec55a9e44c5f8b310e3e88d)))
(k 7 29 0xc6908b484586b484c196d4ec20e4194b2b61a4039484b14ec24d2312313e5b43287509aad6439160a120d411071cc20d5309f0ee5196a07948d1b12109313e144a096a2349b1ce0950da1745a90706d16aa491b146284b105212c1e97123e51c4792d14a234429550ea27cab02090604421c1d05215c3a89c92748c1e49f23e284479410b212126cab13b2b49106b11646c4d9232cc4c87b))))
(br 80
(k 1 0 0x0)
(br 94
(br 116
(k 7 25 0x14b4b454cbb8a28f656ca599743ca096127e4cc9a82ccb194e19c9f95f46c1ed87047aa24456714512729e4f49996b222a993529658505172030a4ab393b266868ab093a3624e9992e2224b54711114f4b53103daf28f8548891562fc4c93b29e1a4b095b12a50c3291117223e28d0d2664f49896212d49d07)
(br 115
(k 1 0 0x0)
(br 112
(k 5 14 0x9392d2460f22248783c93e5ac5c89510e57c918a3236888ad)
(br 132
(k 8 26 0x9d91b09220e09910a8d92d15a4cc5aa7654c938559464f44a855a0a1a4249220888ae2aca693d46c24c7b1461fcad8a7089122a9855a6e2c25d44ca5a2a254882a662664444c9050872452708926e5049693324e28c9888a23649c6908947d390a311b146488a91e4414244338751321224993323e2a68a85589128d3903aa761ecad2e44ec2d4489454e41ed0514653456899166bf825c4b537444339332fe434898a315341c8f88895a4f88a85a93e4cc8691f29a44ca194511123c2ccad08728c938a1849c91444a28b514a2545048f23e5343295611426c21c8f1a449c504899372ac890bc9562264fa0e11e1128890d0ca418868a31323c8568ab2a547)
(br 136
(br 92
(k 7 24 0xf29687f1560f215c49c9f07904d8da3a94b23649c5182796629c4b8871ec1547d17e2b44caaa0795e42503da622fc1d421ca30f251d4f0b358c4c48f20e19c569b109f43d150550d424c3d8519622cc568891364ec4509f22a15c26e3a8b324e44c4b8f62c407b244518bf33e5b43f87d15a454c68eaa08452b2c280890a224d394dc0c93d08257417963244438a31621463c8990fa1249d8ad2ea82865)
(k 8 20 0xb554c0f2a88aa89b4e4baa1a21a4492d2c225a2149289691252c4d89f0f24343292315a49c5aa6e03d90e2c459922214b18ad3128d87312d0ce2b4ac925091a0a489630a349c2449f13713e46ccd96610f54ca38ad13e3c84fa260f25885885993e4348d96a1220ae5a89b4c49904c84994b53d372d658cac88f14f21c91a2a1a51052964f4a791225a89824c89164495072b211e438b12a22628a8839464882c49120c22a0aa148968fa0aa9891304a488448ea1945284493721420d510831b45194d1ecab))
(k 7 28 0x2364ed2d2f2564b590509aa3651d1516a0d4428690a321a13541c4c42452d2661949ea8e13e2ad270a70d63c89ea3e5c83d90726247c930988f220c368ab0fa4dc5f82649123c9691f0ea2549a907282455230790da24e5591f20a4488a8a32b44b455969266514a984da4e9d88a96a2144143c95204d8912ac126969454ec4b52315a5c8499522549ea369c8a89454944e54d))))))
(br 115
(k 1 0 0x0)
(br 116
(k 7 30 0x21e4fc909310a086921e554a78610ae1d84b2a24f45155b04da42cb9391320932752d2ca2d258858aa64d4485314ec21a9d9214cc19d15020c6731e4c4bb87d21e4b4cb8994ec55a960ab35643c7f26a484438432be4cc7709b25c18ca091110621ca192127e5aca587761c282a2a0e0794cca090513552cb9)
(k 8 28 0xb243c499722d43a88710a254418a515a41ca688924a23447424c7514a4b49b8950921cc4187d0b223448c850992743085aa122124dc468490fe274418a32242645295688841c454ad2e5410918569724b51108b4245988324a3484c84ec991461468e90f444418891e4424264ab2a428c8884395a9084453921e2468a9620c21432d612c4b9261dc5590709949c89a222225883a90f2242ad250ab58c126264b92c64951d0b92b414e51a8220c54aa622212e21cb52c24d44a86d11350c5289b95611d2d4b128a13225d150434992d215c58a223c89c9152141329ca9a2228483aa4a48441a6217228cb58a515a20c428890e6484848a90d62cc67)))))))))))
(br 115
(k 1 0 0x0)
(br 103
(br 90
(br 112
(k 8 19 0x1755851d12e23a10e4a92b46c1e55711b2ee4d44785911b1564eca90f225697a42236a588e88b0f24b49f856a46b385151d2ae2429aa3e15a58c23a4392f0fe25ca593f11e8d87944c22c9694309e4fcab88e8ee52c8996f2565c54712b1450f290a9a11e475490995642264c89093946c958a74c44742048d93f27a48c979322d23484ca56292ae88e89f3161a45394929621c97a7211e24c6189f1e45e49c84891e5243292b14e4e812c8e90e5d49c8328ea0aeab8a72e42544c91b2de584898b92e25a497985062204ad07913946cac8ab48511)
(br 132
(br 131
(k 8 26 0x5e66d3d474a58a5a2a23a5f8a98c313e898a288f59c1c44914720428c9da6623a44d2d08ea7a4e41789f18620caf97517e28cb391322a4cc96b420a947420513604a482a499902a6851a1a14d27a9d9893424e48e92d2a693849d3b1264aca68a32965252f0b7a5621a9d92d13b1268e86190d266266a693b14e27d5b16f52c24d1b0832964594211e30a5088306a25e2c8931635549d93d08f4ccb78a5a5a2929383a9392e423d1d21a23a49cbf13313b4bc9692b24e4348e93d0722fc850bf25a4bc9391d59c5542451b24e4ec5595a15a30c8693b0ae1643b8831561943a8690a10ca4985692214c2445090a1224f82c97e0e25c85188d90e4ec8f11d41066c9d302aa87311e1725bd2717f6149e84ea9a1c12042589f09f30c39939172968b392d14253599022c1d07228d4947427c95ae21461722e8c50d655813eb08ab05e1a44e902488478832f511)
(br 136
(br 92
(k 7 16 0x9709323c3984391625e5689ea2608e5f8aa93125649cc303b97e3883888f13e25c6d08f4b42ccbe9412aa61c968916144f49796525a4748d8ad6644c4369491322e8c391512e4ac8991b1264b4c2847a4e13c538ad2ac2fc8e89915a21c4784ca5a46d71)
(k 8 21 0x23c4749109d1cc264931862cc2586b13b24e484ab09915a3152b14728c2ac5bd5711e44830d2b22653cc48772625045052125a27c8e8571125085245b4bc5545189929a4f43996711e2e210e9594b4b4b18aa97161c4ac51a8e09f25e5944e9322fc5084c97a9889e843a2a568488732ac58c9e8a315666c2b97f14d51cab92b4842445248f475610831122acb388b2aa4e48e9273222b44bc9d0ad23aab8910a323c5292e0ad4bc9e8570e212e4284b91e52c11cb313d47411623c59879474a6a422ae244ab24e0989424392f13d29a448a513a594a346c2142ad3d25e1244588706523ca48bd0da154348bf0f208e23c890a12742984ac7528ca7))
(br 141
(k 8 26 0x9111e0f28e8478ba53855a561221262095a053a7a44cad28a4e49888525e0dc959972e652c1993b21c2747107310e4c87f16313f25e5697f1734ac4c5550854e4504710ad54c8e8371212e65548996613222642a96bb8132398912ac4792b25e2843c88715c1dc448ad069484a085090e12431485093204a587113923c970215212e221c98a764fcaf94b2825349c97714114e9591608f504509392629384984092e0a9102568c38ad11216ca11875343682586d27a4e47511623a5390e102ab85ed410e655cada4e14249c959212e2474af95717c988439325942a498aa6294a3)
(k 8 23 0x2962e29c8938930962aca921a28e51513171264b085051f454288559220b65083594b23e988244414b427456d27266908549411615a4af94b2fe55cba8ab2aa15aa98b928a594868912624b53b10d10d1c44fcab0914f4a4a3a12e2b223a499132729d8a717e274264b30914844f94714952c52c9391317e56823c9dac62769c94b1662769084193f47427649972296a38b60d652cc30a592e296a39461064eca58a59722964894128e98a5e03e18a08124cac942d398b0651dc2b4548e214242827d7d1424c89c8992e428ca7090926ab8978d60ec2b9271562429d850a3a5bd2b051a1a132989410ae49c9593b12229c8b))))
(br 136
(br 92
(k 8 26 0x25c4c84c9150ca2249685f8f28e86d079284354810931d42847104b0791d48f11d12e398528931024c4939070ba2b2508752261783493a27aa384992217ea584594e1575dc3f96f1260aea198708e1dc539470b648c245270ba23c1c50729e44c9f0d524e41c44c4983f5d44b84f85b2641ad3f0a724e8d82246d47413c2e89f12e1dc4901aa264788b2ac16c2449911e1d48e8a708a27c83a5e28e13e438a1015264cd84389209255c2092227e21c8982725a2742ac4705eb384385323c14ca72cc1264bc47a72244c083122a0d43c8812b4604528490d51024593109f4b45993f0490e25093b15614a4484f8ab23c16c5311d2564984786b17e11e24a2a0e24e811d5d30256896850a561249d8ad1742b43893b09e2564e8b32822245590d4e42b41895711e2ac3592f0ba4b423c81244c3)
(br 97
(k 7 21 0x4a89d16622c6295908b0d51dc16c8712213a3883911215c4284889213a5983c9461aa1e9421aa328408791cc12424245922478478459072264c49381f08e25e2d9421ac4b56127c23cab04f4575f4438d517a51c629074e41ad0d)
(k 8 29 0x10d09f14a4c841844d3b264870991a420c8b0a5354204355270a12952b23616f2642d8632c224c8d8a710a23c13223cb083920c499020f2c484528e1244f84b8e65046a84c96622c7504c8d256814e09251921284870ca18a3988d96620c124b09412b222cd515518a072ca965332455491494ac1cc518a523d1d0750b4a368e82b90a1c410e5091e08428c2f13a09958c8e90607928cd5039a3a5691204aa3a8995627615a4ad274e42a88d85706b12e56496a3a20c528a1132174438b317a1664082ba5e25a4f84f8ab23c0e48d92d29623c4c88b11b484979711062f53904293946c690b30872644793a1163c82788b29e21c1e48313e1a4938813542648d8890ba2145984294e062265070a72ac3548113e2f42247924c91)))
(br 97
(k 7 21 0xad20e5ac4488f23e1ac558a513a564a5883a5a14b27c5289d0e29789ca561aa474ad88b29214c83871256a386aa4e44c4bd0d08715a1ac378a323a15c48493159146458950a32144854127e4b41aa3b91e25e44890a1a41ca101588b0e22141aca311e509570d515a2ac2a93f0fe3b890a8215c4487320e24481)
(br 80
(k 7 30 0x3c8b688928a47d1b10224428d0d2ae1469389d11d4bc3a85713e1dc1aa439061465384ba761469886b0b21aa3486a88ea8229e9a949177514224a314f5349992303b4ec8f843ace2744ac8113e4bcab8a7262434931591572364993b07249c4b88130a1ac8687114e5a44494a908988ad0ad28c5288323c1529089114a65cbb9670fe16c3888b2ae29c519661164c907)
(k 8 26 0x18725e4c87908a4b4349672b22fd6947424c8d94b45421c5383092622a989570a61c44552f14f23a5985753123c0b298824e8d8b222cd6887474c088eac211436a7a10e175070932363c83889f1121ac4b89d15218c398a724e574bf4e42e22c89325e2fcad04e8791162cd395242562b49312246c3286920e1b4a589c8e22cc5593d50440897827d2f2622fd3920e2ad0d046c8f09522d1d0d25349792d0872cc2696b0f252c408ab4844c42422cd1b13b264acaee3544783a92161c35459ace1aaa392720e8982d8a0a3610e8994b2562aca304490a3545981ad1b092534aa88128e3544888b1461943a91e2d24c8a720e52883))))))
(br 81
(br 104
(br 84
(k 3 4 0x9c855c7d2ac0f52b)
(br 97
(k 8 26 0x4bd2d2a641ca690524a444244ab11e1f402f3544492229c3555310e534228510ab1c419d2101195624c8f05b515390551aa1e890942092a4881091234514bd0891225281aa4883791e9c95a1424543888f26208c48c3da7224c2d84c53908f454912a622ab88b395a2622923552147c89844939494224528950ca1c4a89712b24e54d12d12122413c479312443d14f5541aa1aaa78a520e44c988650895bc9295515a339611568893a2724ac4487b07a22c8508508e95a19cd517e0de5acad8f60debc81b08e9420e2aa8b627e1aa9590762c355670509aa14711cad52c1ec650498bd4ac4694b07a3e8918ada3a3989396729614c1d98b2fa214498888ca41c4b0d528a0b42a89120441c5251d54c454978a110a2048883d0964753112725e24c4691529a55c234672a62141e88114e41c329052620cea484aa223584a9161262145e86711229c4e88d10e0cc238ad23c79)
(k 6 19 0x368a489d0bf2621ac9191d23e5288e8f29585e89d5c42a898aaa1cc2553907d51c2623d82114a4884c93921c538ad)))
(br 132
(br 97
(k 7 18 0x1ac4e87b2964445843991223e13cad0751141cc1ac8927c4784e9162d2504475074342b48106b17e4443794b29455c2252b2d65dca694b12b44c869211024fc434489552fa4f495a4e47c989560ba69c2b433a5e24c45842a22504448a3a1a4144bd1d0ada0e4782ba238ad274428310b6488a394b2d60beab95323e4fc4795610a51c8888b21a55482a9a508584810b65344786521a5e8868aa91f2b49884e85688e434a111e22c87)
(br 98
(k 7 26 0x25e2aa19c5556115629ca925a2a2a2855a4212b0fa52ca9a5e4484bae220e4bc9587927a124b08890caa3897a622728285848909946d1111b2422343a8490ca47c3d89f25a4cc319390730710a54844ca3623d2f11614e368a9aaa23a5989fae22f446c9587b4444bc4bc8f51c54d052444bc8f9272a620c2949f1395c45392126251d0d071222124a1)
(k 8 36 0x20e4bc4b91b23e284439271610851454551b4ac45433145114a683d92f264bd11b55417a418a78fa8688da722569e8978a60bd1f493848a36154a994e1064346510d4741245e86517c12e49c9127a21c298651063984893e17a21c2a83508a214244930ca27c3a8328731e4ad04b10727c3a81929a114408530ca17c16cb3066474308930fa4782887d2344584688d9423885047d29a51c5683eace2365085f1154344bd050a28e610e1cd1b08529c1990521a5984387323417c56aa627a24449cad21a234a488b0fa41c8f10d25e8e84893e5488391b11b244958ad29422a5496120e49c8291123a4ac248651165f8244ad82a8a10fa434c29730e205c538f614c5f9662aa8d83e89113e4bc4786317c4bc4095a2944592720e1e4a98872564e849c7d0e6448414a90962945693109d444ab)))
(br 94
(k 4 12 0x97826446d2f4c4899221144f95914a5046190d)
(k 8 31 0x4b9aa474a19270a5434978bba3623a9584bac229ca906744521079179045a42449420ad2842e24ad2d2242844ad2123ea39aa0a12750703792223ca709d194244448e213a39953147434c3030d2113a5091b2a22944b9560d511e2ac86844af2618fa0910741423ca425543a9410ca1c48687d08a1cc2788b11e27c870790790aa1f45292b44481095a229880411210646710528e5b48a93511e5049f95a22a3e97f0795c422a88a3a2ba839860f41e42f9111d44ac455112864943aa621860ea4087d11623ca71525084eaaa1aa5287313e20d49019c514911474748695711d46ca922229c3a88313e909660c328e3545486aaae25cb986aa4e51455953244b088d90e0ab14e53cafa2225c8d8870be20cb09454ac2990711a12325649c8392528647cb0953236514912b53911b18a14a4e96f24e2ac86932152095ad656d21296504158651aa2425593f20e4c44e94a30cbf))))
(br 112
(k 6 21 0x1544a84aa3644c3584e90e1722cd050874b44f83daee16623a484ad29c4bd0d08da3a2428295321a4b42e52f50c11e56a8e15a46c9709722c4bca50530d62843e92f2ae51c850ee07f254868a526425cab)
(br 89
(k 8 24 0x908ad4748aa3623cc382353d2e405c94e8da72484898ad0a633839a9a1212b5670ad242ab843a8e12252856a921224c89c81ad3d18721d1b23a082a381049913a4b4330810551ccab89d2b410e3791e10e298978ab8428824751b21a296b08428d631496a4228a4849ca0a06b15cab08b2364ccabae6848294a7a8e11a9c855c9c95f22a9087b06716c484ab06f14cb983395a11d1d35421cab97e2420a295aa09150f623cac86d2aa2444c9231164e48e90e55c298648ae4144754927a29d25)
(br 85
(k 8 28 0xa097245439824e2fc1f51d1c50913a534a49230bf3443152d1132150709601b5071a23ea262fca49922120814244b8351f41fd1526441c49c83a264f48a899244314a50bf14a868aa84888395724e3e95512d5845047128e47c7b07b1743b8bf1072142583e9325349e90d0d120e5b46285910a48c8f96127a5549590d4e48a8a52542825f8122838850ee2fcc90ba584ac8c51328994914a4f52520a125314489472720fe508bf48444c4b89313e48c9e89911a2149f89d13d1744589eaa223641d3b29a52412e68a3a226388a894a2849290d24214a4a9aa01ed3923a094a483898a234a08a510227cb929a9e91521a4944a88da424148f)
(br 69
(k 7 28 0x23a1594544f4b4a3a3443f96b12621aaa89d29a51c9191b0f6838468850f646d2711d22a2e83991b172524408a131421c9912225423a3d8993243248d89d18a52d251092942361cc42a3a454929410fa2448f10918a2944f94724e90823c9110a06f244a512b1e44a8870ba6a905)
(k 8 25 0x11f1a21e4469432665244543545d2362c2b48a4aaa8e94d1150daa0859cd520e46cb49552829e83c8aa09c923142454d52e49d91b29a276979411325152d11d43422a344ad4144282e90531420ab3a2623a5292511309122659c4ecaaa0e1ac448b620e25a2da5e1223b8628b957ca284c94a18a264850912723789c90e02d98a1cd9b0ee1acc39450c51bc3687f22647844cb903ba36204439224b85088da2a5549582da3e11e4291d2b4282554a889d26656a0a1024e54d4244a82451312a1e48688f29a4bc3b84acb48590de6a8952945393908f424919054842b4629050d1089aaa84921107314a186b1cc18a83a1a0711cc9283b22625c8690521c47421d4520a1e43586d21a25d5f0c507b1cc9108990e424990ad21227468891214214a295f18a4085390748cc9)))))))
(br 97
(br 96
(br 83
(br 134
(k 8 22 0x5909e16c8f9351b441c4e4428c69623688114223c748ce0a38ce368920da398bdade2f613aaa836a0a4949a99206d4e48f92767c495850369313249ab6224a25e2c8c91254c41ac1b48749c30a64a3eb482ac850ca1244d89d067204448e927c13a9d9510c94c48f92721213eb194910210aa08a5a4a24a9c86486bcc9246338fa1392248f0a0b52a38918e14552112325e49c9c90526247c9a88f24a21ca312513b48451cb599b2769c93f1271ac54c5b0b12d2a888297213651890a961754d5631c28785ac1bc571943b89ca4224a27955057414398870a623c1950711f5744e4438b92128a8408848892722b9070fa4288f9d21391948390509e49c9189b4bc42c838e928c2724388389e1ac51832a122e49d0909272224bd3b29609e4d8b109b0940fab4a160ee358c2956306838a309897d24a47d39146328519723a4485091b491)
(br 92
(k 8 23 0x104555490da1229892d0ae0ceba8a112f4ec2ad27444838752f61c22ac438519552ca968aaa620ea9ea460da8f896888a4e4ac2287915a3a4a59556141d41d4a314216c4e8910aa23eaa86715504a0d4d299530a5d450a22848969555a41d452d3b30a47c93a1e20e48ca590f2769a85592f25a4e42622d83ca8e28c5695523e4389ca6a14b244e925629e91821d9543c70a2a097aaa68898ae26142455d044aae9a84c49111259d1f0209224d4a09310f6958978d128c256054a323e55caaaea14147d69093a7287842d992464bc5697d4f505)
(br 169
(k 8 30 0xe913524a4548f0651924e43c9151391d47495917a1f42a84529a43c0ca4796235847ad60430648492d29a1d49e9561572245b2960d63b85d48f1ec29a3589e8b64f810d2f0b65083a4158792041f85317a1d2368aba9a1922b8488ee1923d89f15a16c2448926c1562185b06f244a69750a21dc4da0a09b16c4786b08a5342acad12d27c3c82448143c3e8b19d24285687489126c478478ea16ca30650b611524a9789e1bc888ad13e43c3d8a30b242462d050a30f644868905214214278a32122243d91e4e89c9552963243683da5e2ae4f827a0a0f2bf83d9d20f60f6569462e6558244d11024f44287d1ac1d24889f95706e9793b11e11e51b162fa52c8a95b2f649c4bd4f2d25449d89c99549427c91a22ba8928ab41c73)
(br 176
(k 8 23 0x2486d25e55c3d8651360695bc911310e6cd8708a22d233890a122d2484ba90a21251824a2a0763848911528e7484488284f42c1c9072aa51c4142b22a09e3597f0394e42483790f242b48929463841a448cd14c425e85a120da3d91e16c2142143d8b627a39860498a76ab8aca8e20a9f842a161022784892309e4781d85125a42c6484f0e61584893d41c7483ba121591dc74a2a558524aca2a5348792324a34429e249314841c9350b889111e384a34e44948492120a284c90c92422445192f22aca89090a0a311c478a115615c3788519207c4f8812244b41b41f1a49d)
(br 81
(k 6 22 0x84aa92d26a0a41ac3287d1a2a686332a5c470a920ea1c89b11e28e2224b50f2245bc4495a0f442470849262488b89051c2534a387d22a5d53927474879)
(br 183
(k 8 30 0x1a243c4446d0ea1649d2d22144f89109b0f6298368ee10a2e813b26a51c988491ec630b24e8348c90b2368910349220da6486321e2d8218a615616c9f0eeb5815c8910a2224396327e5549189113e398488895fc2d64394935a644cf9832ce1f4a581f0c615a3d87319421c42866066086438438f64784888490a10e3983329a1745545b07311eab8694f41cc11e438c913618c3a8770448f621c732ac2ac330dc2560fa558ac8b643a0e13a23c3d9072041b45692b2921dc438c910726cb109183a9565242ad4723ca592b13632455c5b0e61368387713c7481947088543c1ec6d15a1a4988750911cc8389f1e40572753b2aa45414f484a49671a25549d1368784ea7e29695888a46246224490410eaa383d8ca0ae3993d10241c2e8791623a467)
(k 8 25 0x524852fe52c3988f1212c456439a0a3a41cd0916b45455c95aee03f4ec428b60ac3a50707342c4b49094b48c0b4a72b58c925a5543b93116cb18812924249594b2fe07eab88f4fc55455c24b0a3249299b1d224a9c84ec8f564244908b612210d3108f0434847d1095344854708f04f2150b13f2168a8428c91d2454a393f41c2149f9692ae0824887d1cc1223ea4612327605949442a562b448a220a41c8691c222298895a122626842b92321e494baa2a10e1f44ed2f06a4c4928978ce9c821d092222b28788549c494879920d149449493995524bc9232b651c709312a24e4b695d04132a8a90948443c93b360ca1551b47511121cba89b03e0c610e368f621e428b991e8285652510a45484b0a4eafa2ae0121dc4d8b623c8391122a42c55d2b1051cc9192d1d244879)))))))
(br 79
(br 106
(k 8 22 0x22a24a47ca39332d654c3195d0ea4dd5927a5353920e19945486a5e272535232261a72664b4bc93727a4ad472ee25a9384892d324aa8ac9154e422a899372564cc6493925ab888392758c52d2308aa2641c9293730248c5191f26686892a9a23e26644adaa084d94b21e4ac2142084588f0ae3188d09a508649561920ceac96611a2489d1251229c89c946908359712ae13424e495590e65595307e48c9584354f28c65c5ac8752c0c635b724bc6049b90f0c610e93855afe0fcbb92f69c69cb8ab628e2cc9087917321c97a2624e4843c95b2ee0b6899572960fc655230c62b8224ab27511)
(br 172
(br 92
(k 8 32 0x8385a83a9d24dc8392725ea48988f244c21c6521e03a8887101d274d28a08d296a3681951120e47c8aaca1161881d5152ca488a091506d5248d1155444c53d0968da9c8a491155419457c9d09a654ba9492825945a8710da4f4488b22ba2668a8468da2758503aa823a41888d1ad4c4cc8ba29257498955114554708aa2ba4f4a49611d244caf9852ae41c9991f5c43a48f9332164dc899272d243d351270570575c53108911aa0874aba3429e8a9a722222ae8f8672aa9b89aa1e4cd05)
(br 85
(k 7 26 0x2dea38224c5844aa652c5e87113a2b93111aab94f11341c21d2b08967c4ac370892a69387701b8ee17c478bd12209c3788720e18b44ca988f33e49ca88d610e51c9d06b42c52ce928c2457d07488642c9094b25611acb87117a1dc4e85b4dc3982b93720e44cb592706b23c3b92b107234a105b24a10e41c6d1d21dc9b018ca323c3596a23e11e9b81f8e644cb3)
(k 8 26 0x318a10ee52c2b90b0ce26c4584597d1412be8391125e2c24d8aba0a0ae8591e09d42c8992721e4f48884b25a16c4549b2f6554a99650362f48f92b296385471535dc2dea38a113659826d4720e494bb95b29e49c8f87325622ca585b21c5542854b2b64248592706e47c9092b25e2ae1420ae448ce4f48392725647c41c2f25e17d970a61110ca489660ae5a82847910c2d4aa90706e1e4730b52b63b8ab9070ee26c448792341d43c84394204c21c4704d9428296506b2241ac8d13314756cbd0a38d61991e32e26c2848f2aa124b0836a0e324468650ea4f48b09111e22c9588927537)))
(br 150
(k 7 18 0x15b1091d220ea78a7a2652d6125e4cc212b093125e08628d4f11652c99b062ee1b8ad83747c4c50b12143ca39270a30a494647851a261e45d4c3972222b28a6a4e3246254b2fe4f428c47a4a3a56f14d272494b08baa7a2847492f12726ca593321e15c49c7354c29a84847a4225eb18b18f255453d4b12f3844bd7716325e839311d249d37)
(br 51
(br 183
(k 7 19 0x42c4db0e262484225b709d214268e117a1122e4751752c28a8958e157d470bda4e5ac8592315c26d5b10908aa26524a0a1a0ea454959094849e87917a41533123222cb89382da964ac7724a24a51c1724595144c9a92b05b28ca78a688615c298a3a1e1cc8588f24e26d5716312151c829112460ccad92b1d21d2858a692552d37)
(br 216
(k 7 24 0x1415f48898b2624849293529a20e9188988490eb0891893a668682d6ab97d24a4f44d90d2466ac838d62aa99891a4e978b088f2664350b082a264c48892f26a494bf90b1c258c8692321ea582be58c488d660c4921e484da8b327a0ac48c5b1362b60a94d3362ae57c91a66212444ad0b915c2c6bd95b49c52cb693d0f2256e1a1638537)
(br 194
(k 7 20 0xae52cb59ab2b651c8889ea160d6555351374cc1229b90b2665252520e3842852b30216689858d212aa5348793528e53c4851311350495848a4a142649811c23a5610ae915292a088aa220c49e90f26a5c8c19411723848492f2d63a52708922a2fe848a0a0a142648a0a0e554a88e91724d50d)
(k 8 23 0x125246424909312224d4979632d653443d4b0b94ac4e84909b22c4dc8785b11648dd310f6ac65c9392310e41c4bc93a1a21aa689593a1574bc8795f52c2e4cb88f1835ec2d90f24248c838b31364f5371ac1dc2e49b18c49c8890d0ae57c919312422429a81e46b26e1a44e86f05616c1ac2f91626c9c89ab0248c878e145441caf8a32224f44548717a3282b90aa389b874a562744553114f4d458450ac61474850d24a858555370b627a22a90847b6e007424aa90d22aba9111554dd470b311e42457d0513711e198ab9460b6898e1a96998869371d223d071831cc2ae99b161474dc5ed2321e5fcaf94b24a2beab8ada4e0b6b5893a0e136414749161e45710927a4ac4f53124a4447487942d9b))))
(br 68
(k 1 0 0x0)
(br 183
(k 8 22 0x584888a4a624944dce904e26e2684dcb94ac4c47714738453499a2615ab483b9132b64cca388b1d242d570b91c22b4748e224a64842c530e61dc21d4b029aae8297f11e8489b88f05616ca10e90ab0e64396604711e1d2b1a6e38423d13111274b993111129a4385ac8753c23c5348703e1a41b87110a274b307905f53ca108701c21c270ee08b4c4569330724947494628e1d49b8e94ac2505191664c87923063256128270b90ac508772ae0ea18cab0a69384c48f12207c9385c86522c570770a61045e8ab0c622c1b45710e584888298b63a49b)
(k 8 26 0x1350e2a08848da534b49511c2444568691421569088493a49487822c750ca104368691c2a48838a30d2468348b90872845688493a1dca987a21223c5592525e2341c8519721dca986e0ea428438a69164d44d8651e47484e99224a41c8892f26651c0b48f0b944c3a5211550b923d371373243249d12711e0ea9b897a0e0ba4285ca262aea589ea1624e43a122187487521210e5c89993716a1dc6b09a20e28c749161721724daa62223c8438b92745b)))))))
(br 55
(br 85
(k 8 28 0x27a4e1aa244565150c66045893f2aa2fa848aca7a54c9a9311094b43557f0892a65d5111270ac8682b4b107515a5191e25674a8e0d14ac93921222354b185191e28e9198b2760fc8707724e92823c5886e4ac7488b4dc0a6a564d55727e1ac0987362c159670863164389fa6e58c55c51aa649c1aab995351c10c51a460ee49c1f1372c63441dd532462d8598871a222c4f1274351f04313f25aa390d246276ab8570e661ca792741c09e0f6688abaaa6049f81303e8f89384e0d149c6b05e03b08e938861922249597f09a1649f9372c41ec2b3261622b48f1271cc49c870b1043222274178592aa3449f94724443a0e212244424ad0d623cb483928c2568f94724253ce960c2242122188e15c3593f13618c0989b8e6162158484e921c55c5b056a123a4a30e907c55c284a313c4b4959055fd0b)
(br 81
(k 8 29 0x4784890d0e2534939112424f48f850a56154828b5424688868871f4274d50ee0f42044788d20e11e848ea0308ce205090a256833856a12b483d84e86527a2b50914726d5314707d2b295875262384568f210b1e4b090d28e3844d93343c1f4869d21c21e4b102391e5449a9252ee384a793108f56423d2d1095a423c791aa0f25086a9a211e3987224e1e40ee2f48f0f617a568d525699883a5a21c10e3543593a1dc2f1211aa274455092224b45c55351c3988aa1a3a43551f0d51f539)
(br 77
(br 23
(k 6 23 0x56ca39624f49785090d04d2350510e21aaa8318ba154284bd1053445982d06335421cad1d2338458ee24e15f0c21348792328e454671aac993d0d621c3552f1d21548582b9625fc5a8ad0dc16c81)
(br 45
(k 6 17 0x3384ea660dca99070ee1424845888915c2750b0913542244d10505a2588a9d220a4d4bb88728e424a990725a43c979553240ae599021222744387734401c998e92b451c79)
(k 8 30 0x4542845713a0c6454b113734422a588a10764cc8f058a6643c0388915b23c4cd5735621ac189993a13aac82691a5844387741415c2c4448a395121e478b30f63444cd551d23383e082a66868e906a1545987708923cd588700e0ce235470dc48448c5f55f4e4c192b058a666492f10e928338891221747487711a09e4e8870c63281b42b8b30aa10e4e89b8494c9434b109d344670890dc4dc6542c21a9982c50d2123242a85d2b23a49e92f51c2253713a484688561660ca134b11ac15c1624893aa98791550f25a8649020d210e4e8250ca0dc4e5091923a43b8b50f254c4095a22a23c2249d10f4342d50908f5240d25a89120a23496a721622586510206743c1b9392cc204ad10d0c6266aa9923a42b47922c0a21423192219c648870872ccd5)))
(br 169
(k 5 12 0x7b0432b45a81700e4cc1d4878d60f22b9391590f658856a8e15a2c49d)
(br 78
(k 8 30 0x21e07623c448ce194a391f0b114c4890e1b49981f08f2d423c7306d137192494b0939484284910e647c998b50ac1b42b442ca123d050b115a1f85689e05941557067142224c596107e55c8684f11a2c42f8b522c344588d608b23e5694729e2248682f0a62d44390b0d61f422cb11a22381aca11622b89c8b15fc1422b48721e55c2b88491e4cc8685316a1162c46b08713c2d87341c10e2d51129e48c8587326a544648712fe4e4ab83991e6a8242244870ea2d41a8612fe4ccaa86d03e13ca127232432847962043a424cdc728e17c2782f23e5695708f49c4ac4701d90e0bc939330be1f4734bc23c5686b2423d85887b06741410845aaa5cc5254f0e61acb3)
(k 8 32 0x2a91e021443224849070f21a42c90f23c1e4439163240451ac429166a820e439210ee5fd592ae9584f03a9aa2d8478e621e22c958c221a7481aa4ec93886c184f0b651c8f9330969783583544311e56c1247712b1cc87096164278978b621a1786d266bd88889108f1ac30847a1e14723c6d05b2d41847306b3243552b0671a2a7a160e220a478d50722683c81b49122ca386b0b60bc3b8c929e41c49ce909e0861c8078e62426a87115c4ac2082b90d1746a8e925e1ac5e8f6508584458825983c8850da15c3987b1223e80926a88b0961f4268672fe55c478aca0a21e3442286d22421cb30873a4a10748890d65088f1ec8d0ca0762241211c22cca4a6e1545a92522a4d49c92328e218344489475850b23c23c489071942c44b08f4cc19d2b09e16c10c7b00b4a111a0e62e877073244838871d22c53722c42c70a3e0730ca22c70a6e21c4e4910ea2895a0bd1a4278e91c22449687d21a35481))))))
(br 59
(br 85
(br 163
(k 7 26 0x7113508223ea48571ec8b0ca116b497b0712142a8811490b64d83a4852342424548b57c0b68aa0e1421f4588892f61ac2789091a2262589b1b45549093123e434358812d41214f44251310e4dc988ea2b44484344f2468f9b70fa41c2b4b123c2e48f94d0da4d4249212723a4478471c2154268631a211f54c748209aa5849096f1c24488f9162264b48490209a8ea484890da22c478e11f43a53116224244cad222434a3)
(k 8 27 0x4e4939120752252b07e554a311e26c4688509d8d64e5210c21c415c8726e16a458518b90aa5ec9d8a08c2214cb8b52120fc9b9690e649cbf95711eb783084589204cc90a31721cc9195a15a0e9124a68b922611a8492724a5fcaa92322c4ac130491549c88116b2144785c83f08b23ca98810aa5a8508ab916308908e91725549296d22a44c568458874244fd0521a48ca98939021422e53115f23c1f43f28c15ab993913f62c554b54dc116509928f88493911215c1f87126e0571d48f13611a3583e8b11426486486e2722581f8e63685a8a32a64ec939570da4e4d581d4a31ac64a0e1531395dc849492aa1aab598b2468f94f05e0dc68d3f15a336226648412625256f1231ac2842b81709c44c2b80727e1adbf02f41c27241c568875dca319726c5b))
(br 81
(k 8 31 0x449aa1b43288f1422d442422a4592329e49cb90b65349797720a494908390b52047485a92d0da04c9994b3165bc2092702a20a5c925224172448f60b68384581f2421f52b0af972424a494d20a4946a8310c61ec1c8811d2328a11d44b4828e908e4946a8a10e64c4aa88f54c11e0d519c8151c3290716a8683393602d9550da49c969091d23a9722be6a87912316a12d2e51f2625f4b09090721e5391361cc4790d08e4387488f2c408a5c8811c21444384108141c7483aaa60ea368438ba11e3189b06728423c748410da22c6508f1cc2049c9aa1d2868998f62a63c87a0813a469c8395f15f48cb902a1cc1f88f0f62de9084107511e1942d8da0f61d41ad2135435416c8a8ea0f43c92b0e64347091217724e0c42090724a3a8e20da1d23a88f21c4e47496248848533102244508e90b947c3a4550e6384ad)
(br 77
(k 7 22 0x368ae20a1743c816c16c6710506e9b84b1aa468810d218c6b10d1c4354328ae21cb90fa122648438e92140ce8688509a154368870ca2046108106123c5c94b1d222c438a1122568324910aa16c1f92f0da3a43c93925619c40a420ae18c2e82f0c25fc478b90965a83888d06705d0ca0350d32419c292b20c91947909c91a478b50810f256832a563a4b1)
(k 8 28 0xf62663090706e4ac3243985907213c3c8d61aa11d5707b1b43a44387320e4bc3c8390d24884b0130da4ac3c90912210c4291222a51c1a92501e2148287319c10c630349224848f9330e21b4a38390961249787b23421cad0909aa3a8438912621648486d11a2123a815cd529e55c839492621cc849922ee0f86487619c568b6508134849164e4308672b24c48892d1aa43421c7d0672124b430833a2a0f43c84b0b20e4318751ac1842b9830fabd856ad21742a86d1125c8748ca54c0ea1a4318d61122761d95a0691ac9106b21c1b42788d15a3d83d89092321a18c83abe25833a721231d41f8711121e43591604f1d43c8ae4783a8b92624442092d2b21ac368850ca52c2d8570ba1cc3c863256354116478710aa4490d08708f10a3588908222c2c8790423849108b1a49c96a0761ec8104584dc929155f48888720e6d42496106e4788aa1a2b4828435371949108b3242b45b0ce15a4692b0ad204b1))))
(br 71
(br 135
(k 8 20 0x4cca991f24e55c4b5390b315a829471594d42929b8918d22d412c5527a13a59857c43216568338fa90892893a0a47c57cb59813164ec828bd2a69a9330ad524b109ea425244e89d9054dc4149c9a2554999475b449c4854728c564a393541c564688b6ad68a84d88522a5b4a892d24a55c9391f316354bda2616b0b14145aa4e28421ca31215b4c29132c241d0d0d512d2d4b29052a65b4aa810d470ae9196b13742ca4896a2a0f22ce4392113b414b5a4e2c62b2858a9a4e5249f96b4945acc5946888ab92d222584e1)
(br 86
(k 8 19 0x1720334cc4d8429163385cab6276cd85c90e00e19d4717312326eafa1608588633a2a26626e53442d2119c9392f0f684819c8b27651c22c791622663488706726c1843484f08a3d84cc6742c51c5252120a288bc8794944dc708b510a10e1ec99a1244c929650958509384a1449c9232ac10c41c9295b0d2c29151c24e456d0926a48c61513146246cdaa62421449a92324a1a4448c59530f649cad8695249c8e11728f85a54122a2121094ec430d242d211461128984248747c28e9d9a22427084ec87121524ab94744414921254cb5886b188491151c5255513b4dcc792349c10c3c893916838af94726e49c839234cd6f)
(br 72
(k 8 27 0x8f8ae1122182ba1656c15c472264bc345552c60ca5546a82310a1ec348d151c15cb31a10b9074448731d4224b50f210e22c204ab24e5882245762c2ae588a60ab2242787321a2d4b988528424e212909131022b92525e1f4458a30ca1e44486926c22c858ce0ab51d07054c6a9a709e9394736e21c2886531641c09ca32ac15c2b1161cc338d606520e15c5a8b322c5887b4cc21c50823b0e3444d9072e64e8b18b91711e48a8872760f2494588a36749a8b1b124c4828338b117a25a5a8b39561f46a83a9469c85a89ca624352108728e598e148c15c338458c60da348810f60ca8287510e10e1424593a12f26c285595541624d9660d62222d4870f62468288127a4e41f8b303f0fa42cb093128e05433865112134409332c42725889b49c4288608890e508e613a14c4d88b20e1e44097204a24215c4396f2aa4243e90b162218dba8e06e9c9072ad37)
(k 8 23 0x1a444c75092157274449071365c844c8893108e3854707e5183a83a912b884b4b94f451c0ea48c3da8e494428651123690e146828518989423c8224868472843e88aab21366a93b0f621521054ca320e9689d2d42840ea57ca30672854706721482a1227a08e2245a8ea26cbd13d0852248a935246212968849724c492884a0e344829560908d151c2a8810fa214430b9274b483a91613c564b520a1129e8508e614c328b227a48c0596325e26c9093720a156329332cc1a24384f13a0b22152112112c564730b54bc1b50509d2cc2cc670b926c4bc9087b0961ac691050b926d330438ea5e8118f20462ac1acbd28d3915109d0ca4149a9532c20e21b8330c29c84849b22cb48490f612c408a308e1e408c8d16a2acb1))))
(br 78
(br 104
(k 6 23 0x115087a2a44cac93104a25a51c6d11a5d40a97228442c978ea4842a8509aa2b29285c936242558359220652443385b0452844445906751c409122aa24e9c8812b44dc85)
(br 137
(k 6 16 0x5ac9a89a9114ac4b54f23e62c52d0f13159c19d3f1772d62ad3b0a329e4fc9dabe26297864915212242888afa9a4bd470c91565f4a690f0a64b4bc8a32222d44bc5915a2e57504712f42507)
(k 8 29 0x11510f1f49a90533e1b41c931105634154c91aa0fa1a8878ca1248489c92221e3087302a2164488d1720ad42ca31312d449c878d611222aa48444d50ae292ca95f149324ba91528e1369a83d91a90890a62242848b91491844d49788d0b21a85696a0fa2e48487328ca113919511a14c3587d2729090a22221e48c86947284b088689da0e4dc43d4f21647c4bd2b1614c4b91051468489c8692c41f4ab10f26a62c8f95a11f4e4a696125e1841a90f20e434888519425a843ca110f0d4469920ce0b6488b90ab11a324878491b42f847c3b28c5a853067146409129f8524a10590ea848a595a4144acb91054dc8691f24649422262d2b4c42628aac21722d65753153c4445caa221e28c2c90d1723e828c9d96b2e45691f4e453c19d834bc1b4508849226488f94921e1f4648ad4d555)))
(br 85
(br 131
(k 6 18 0x8a8862b4428650aa17c398610cba723687d061114344568492345a88106516215c508b48c22d47491615a3249b12b0be44ca3)
(k 8 33 0x28c1723a4989252465ecaf89e14f13ca10aa142488852421643e86d1d422647c750360dc3689116c01c1707d0fc16c8904f10c0fc730898c205c94216c5e8ea5185e91205e4886d1ec10c2d96207e29e5086d1121f4118170be4fc570890fa0fc1d4449670ae0ecc18433565ec569492463d95526e23847cb79372465ec1d52136e5247b10201c588370e610c3e8651154fcb303d9223582aa208f64e41585c8e20fc328359121f45693f49c6049b08907b2e4989493164449c9730914ac2f93f24e1844d86b3440ac92244a3e112a38519421ec47c3f06e214056488070f62143e85f10c1b4688c214611cb116f28e2b82184715a0dd2711a0a387b06e164232be01c368a31d41f85710a0f65083e962458458b10ae1f43288506e53cb309f86d0f657c939471a248851127354428b51ad6b))
(br 80
(k 8 32 0x49c51c444839232c651c8f9832ce2b48592b21a1ac979223a464a6e26ea595f2c210d0ba4884f20e1144d87d0b25c85a8ad24e1983587d09e2f42c8250f2214a78d11922b43a8b610d1723585f0c61141045b0924684683d091454ac92d0fa1e43a8452241d2444a5a421e4aa82d0924bc9f90716a2e49586a0e92d46492b1841bb2423d90b24a4d4b08a79a252c8991f15cb5907125434434c943c53c928bd0a790a2450d0fa234215610915cc19c6102b8ce4d83e85920e1848f85b11a6485a9122aa4fc86a1e16a5c83c92534456ad211143c19c6b1221274449aad64943a90d12b2d40f21d4929a2234a481ad594ad2112112119ca0885584104958c226c11c15d110d61641ad3729226d070a48f626cb58468d6122838613240ba488c921e4483594721626c4484723e4ac5a8468b9222324938852452f3542443381d8b61d45e8ad0d143c4c43a8e92221c81850d48ca3)
(k 8 33 0xb621e5544b53911f45442d2f1153a44ad0705b2c23a49886d2be4ad4708f8ea8483ea225c8bd28c588b085b1122cc4287d26c43c588d62220b319c9b10a2e4244ad24215a2491f2aa3445a8754dc1445c96f0c2344248229121d4430ad10526a21e8a87d09218cb48b32e419cb10c2214908911464684949a83522a184388632d24444587d23e4848798110f122839130f214cb12161225a8d11072e4a58588f65ac3a88515c11543c9092f1d252c919112c4aa88790928c2c4318d621e5c8318b110211428d0f24e2e4178c90d24485190f2f4224b510f214234288e924e28c910b28682d8ad1124dc2c8569a210c2b86b1162cc868e601785b102449470460f416c750674344448b0d142c4d94610b28cb524210c3586919215c388b310a164d5)))))))))
(br 81
(br 116
(k 8 31 0x7911f24e11e4386a8ee2fc4d99b2f662caf9532c252c17e62a629696712755c5249395f41461d350ab5440d69696f28a92843896a8e17cab87712d1fc9a8bf2be52ca2a9e23e9983b891336554a695b14555cc39672964449994716a8588f8a2a165389692528a33854c5e9454953912d27e4ad0713327e86895855c25682a7e06c4da1616c589112da4342fd311dcb795b1314cca98bb90b37e5ccad93352cc7819d2b26a4c43c9530b615aa59392e6a3851c776ec5d49a8670aa438a990b4946645cd3f2ea57d1f0a89aa28ea9a5a25a47d7909f85e6845455312226a039770a15644a81b2721d45a9110a14b4358b141c5149895125a47c5f94e8a8ab830e3cafa5ac49d7324a6a86aace56ca085ccd52822545a8aa24e47893847544398a4aee66c5f8ab1b757c524af96762c538529275b422d4b14919c4ad330ad584969310b543521)
(br 132
(br 92
(k 8 24 0x21623e9581f12b19c3d89b038a56a58af9262962d92d10d13e5f89584997e988435c71495cd470bd25a2623385eb322aca988fa8e0a2a483395f43449d9b095a824985052d5c4504bf19127a5244354147449d054e425e52c9989f30265cb59532825251527a25e8e91319b51c42c8f18a2b44b49eace554b8ac212d5c43692b0be23c198bd09f2ac4ac5090e0b64994930a1265f8db99d5541024f89314259c978874743f85589613e256b884714b2f42d8a4a4e2924acbf1714744b51305b21c6704724e56a2203e5cc44c8b14217cc584b0f60b6c382d8a129c29c9b01790e1a84f92f1162384dace2e22f44389323c434bf12d2ad07)
(br 72
(k 8 27 0x8689d11642c2e83724e5ac6309d1d421a62a720c688893a0a09d21a2142e83b0d61d4a71cc1244bc6f19c12156c9590b1bd5f11110a1749c95f07741c95097a1a52c1cd1107625e8294209506329c9d21a15425e8698a21a3884e8ca0da52d450b0a0a41d3909d24226683ae21744709789d2d642ca59270ee31851cc51d48291127c27c81107046107454a107642cab0c50d626c57d0b17141c5588123c1074343084f0a64ac951562844789b2f456c5592b2423144596b2626c41c8790920de8889d11219c1dd4b29427424d5d14a1944848f12a20424cbd15656811c9d1075149885b21a2ac9c8538da20e3288f12f47487)
(k 8 25 0xa0897a0e5349f93304949c49d2112a0b541c7508e9565285a8c507b484b888ea0e49ca68a743454c57ca09112164851d10e29c93a7a2224cc97a261734e4938a72a65051f1391392226289d23e49c538874ac23c9992f08f24c8f92725654cad04395a2fe4ac9895720a4b45388f2aa534565475140c69588516a1251114d10e3a84ad3f29625ea395f2ce256ad89595b282ab97f0671029884089625e479551112ae4fc47a0e20e99895a5a2aaa684395d13a25e569552422aaa6a26b084089093325e1d5572ce29c4bc5392d2b655c99a0ec58998a597335697a1a12b292564b39570e683857d454bc8593f24e4cc8f89796b4351d04fd272f624c898de47c9693108f4bc23c470838debf88e8378eaa3856ad620e2f856a9629d5303a94d41c44495a8e42c568a390e4348f9312aca1)))
(br 92
(br 136
(br 138
(k 7 22 0x4ac85853ca120a4e55928216c2163ea5e17ad084590f41c1dcbf07d5b40fa438bf4741f42a95615652c52d2f11c2ca27d2b08e118958a58ce2b287a921364789587715635851cab1472aea592f17e0ac21d7d14e9889584b50f15a27ca08772aa2b6a38b533ea78ab1774149c88f0d6918e1)
(k 8 31 0x962f443c1ec9798314712f18c3d98a14e5c54b12743c1950b544988565510fa4fc2e88921e29c3d9672ca9c88b11e4884b49f1245c45eaba17aba8a39c21221dc17d472ac42c4796211e508968471264383392706d21c5c55709151c509aa1aa5680f62384d35408c7f0932f45884894e0aa18c6b043a721741193d1024b44f86709a1ac65142384988f21aa2288788b12321e564938f28284e50524e42c89898949142959471495449686d0912e21ac3690514951c4ad8315a23c86955594414e113920a87843a0e4e84e97106325a3148e8ce1dc5590529443c284aa90e13e958a38a525a314ab8a10e22251d063084224ab087384204708f224e504ad0ad1262ac6290d13a10e878e14e4262b88ab12cb5))
(br 112
(k 5 20 0x9ca3a2ce21c3c89d2ee24cb794b2b64fc4e5232569689ca62272b584ea0a2725390f09ca3aab8ad)
(br 104
(k 8 30 0x11d12d4e40644883390e10e8786112b11ea885595a1223e9aa14521c3e8472a6574b48bf0ee19cb695113952419d132c223c51d4f4544b4a78a72b249ca09390a8a5a2f54555412296a7a05e8da338afa1e0b6488aa27217a474a993d24e43c5b55c1944b51f1c43545454f282858194870b14e4938978c655c9d1392662eaa39232b25144e56725e49c1f45521e4ac53a0e04b4b44e4559574553105fa1e13910e8a88119c2e84e84212c9393d20e1c45698711452905)
(br 160
(k 6 33 0x12d22d5947c26c6a9752a655c5f9612a241c9e94f17907c53867102524c295514a8e8552962be998b5a4e4ac9784753920e91913086a72a282f4ab8afa9e29c3396128a25e83883a1a9c8811428a84795a2728290b)
(k 8 24 0x2aaa8957475872ba52c8589d0a5ac28a8bd13f22a8280fe18a3a57487828a43a3a5c5492aa27ea7823c3aa463169f92f13643c99a0e0fe4c52712f26a57caa95929e55c4c4914142be4b5232f449c4152327443c98a96056a8e4895616b13a1b44594714f11c5e951312224274b10662fd2723a2acb894b43448c9992725e958989552da57c9a8ad93f2962acbe9a727a59cab887a8eac94516203da6a43455ae66a456a3a0ca5e83a91d17a5aca71711624c49d47c29e9a92f17e52c109c12b20be2aaac94532e292339071562b2a8833a460fa47d1d644565b106b28eb0841c510511dc3393323ad08a394b4c46945e8c4af247c5249d266ab84e8bd0bd41c56821292244a714910e292289332ea828aa98b21a2084989188fa8e41cc490e0843184397a55c2d8ab97e17e8282d9571dc614544741548e8e21844f84720e0ee3c88915a43c2628eac223ab68aca562c22ad15071104435272d539)))))
(br 112
(k 7 16 0x13d242564be8ab15f16748ca58d8a5e4fc5350f039585390ab4b4899472de24625655969067524878730b5204479130894b423c790794c44b52f4441e44e4b50fa1424288d12f3144a8b11612b44bc891492ad1d09d12f2244bd2121e5450d)
(br 104
(br 60
(k 8 29 0x9090b22625a49d1126210e4445e95f20a51c671255f42445692d4bc06751d2f1052b5451471474bc4b0ad2aa2154d11524a24487a0e28a14519d7d0c65d44292d24e5644a8ad0e65545c5251314442b54d17a9c89c83dad651c9784db0610e44847aa6139484bc95357c4948d0398b63190b0872841948108a2551d02d93a2ce268311252841c86111a18c4986b0fa44c60d270a15a421c3f12755cac81309b0de13a8591d06216c268408fe24c4786b24e3385087f1dc4281f8a12244749503b90e18c23c892ae48ca38812445c4a388f12c28456a9a6a83549190f2225f4ae9211251ac9d0fa1944093d0d55b44a88520a0fa8a8550a48ce0ce91a8a28a8f8454ad47451c4090b16224c3f896096448565451aa4748a90510a2b4508bd1021e86a85511a1745e9050ca204910914c42f6a69232224b4928bd4e52b)
(br 68
(k 7 25 0x9c88b2ce484910ce2142284544e48710a1fc9d1f447c5d11a09118c6b08f90e29c338a21aaa68811252ac21c5590f1365248888d10a4784087a24a828329052e257c49d2b29a20419cd506e2ac8f877294194528470a22045592522a22cba82887a2351d08512225859cab10223cc39620ee2fca38a72543541b44b49d4549294d2b22aca084b0d524443d05091214a1)
(k 8 27 0x2e2244af8770b60c43989509628a5e8359aa24251cab08714e1fc87a561472742755b11e4943f8d50d629c3984797a3384e96d0d5244cd95a1472de41c6a90e24225666c3f94f4e44e51d2b42ad532160b69781c87d244454bd12f4b406b242488bf25a1b43fa72a093109d4442ac11e358bf1162c50712c6048e8a528e1f49892d22215a6a90760c08c5f8a70ee2145e87a12722c388810fa4fc889612264b4a89552625e54d139222134358b114e1dc3f86329a1943984591e1c4514811392b4898c095f29a4e498a4a1021851d0a114e1fc388731aa504408554b42fca51222f467131414490ab24e20aa285392224e2ad2126244d69)))
(br 160
(k 8 32 0xd508b0458a529a53c8fade62c5f8a710e1222a93520a909711114549793f0b10b1435390a14ac5656112554c19c52a5a15a6a8558ea2544f9120ce22221aa49252561d44f89525e908588ad4e42448103e142188459050fa254558750aa2f4285751b44457d08b2144756111d1425a82548924296818d112726a829d2d54c2c46a8a130629412cb512f42ca69054fc4903ea724749591329e1224ad2513e1cc4082925e12b4e4c190531a56cbc87323aac8a525a35545049162a8931)
(br 136
(k 8 27 0x1e859c35902878ad18a10f18c2748709d1f42759504393aac8248be10f5bc628953165a4be95314ea6887a0a1bc98814b4549d2a25f493a921023c882a421cc494252d24b46291d19ca11531622588a89d1940894745289d4848293110a5545a9714341e48ea7227c4143184386f0b8895224224872621ac4c46f18c41d9908914abc84a93e4e882ad211d4850d15b0d64f48a92d0a20d6b895528e24c56a722f24092221e15322419d491ac26d6f0631fc2c4a98f22461f848c6b4144749316129c4383793142c8f0490961dc2243c90f19c224ad09c92f27a4fc4088f316438bc8a21ac499471591b41dc3918a48844aae6a8434189221e43296f1024b45a8539425849597a1ab1ac32e478248dea38478be23a8584495a2b208911c4b1fc5f8a389ca0e4f82b4a11dcab)
(k 8 30 0x5244542f4cca0a61c5595d4e4b7818c8295f514288409495349887d1455f453d591475e40e47506704f5151d0895a451d6f16d5c424c5a53543c0ce97819c8e8a728e154989271261f45147929a4145aa5e22d4909d564b113e2a211d1e44924408b284892ac2ac62c8b1221e4878a393522a5848283329a22c5593a156336a392708f19c23c790ad5f44914e9ca4220a4755308923a112275390ea272294912e216a4589f13913a1d44f8bf11698844ad25442aa1a1394544e50d1569f88ea5a12221e25629ca111e1dc868ab1772b49382b5992d21554d14b15a9a89583393a2b5711311d413a3c88b244284534c5a1e1d4cdace27d210912464748792b15a57c4497514f4d53914f4fc4bc87a5a21e5348292b25e1d4e89312152509d06f09b21c5643d2ae2b2a684a8ea0828788f2f211d204b48910ee568f26a907))))))))
(br 116
(br 134
(k 6 23 0x26e5cc558558aa52cb093b1662768898504107c58d350621bc224154a2a42ba89793626e4f84d91627e5f84fca4a8e22d1520e4cc4bd4f)
(br 136
(k 7 26 0x1272824f4ac855a5a18452818d2d24421d3b07112222c9e86d0f25dcb396327641c93b022ba5d44f0b1b0e4784ed37172d089b845956b484789145452cc092d256504bb89ba769084f8b909218329e2843684b2829b8e62c4568b317e1fc3293d30a694c694922a6045289b0ad5746909b04323d53)
(k 8 29 0x51c5589584acd551c97933276968b798742c47cb911f256398aa8875dccb896a0e0d521c4d88f1722944884fa0e3c82ad4710a0fe2b83e11e0862ac2b90eb384ec8722c1365ccbf8472b2294d501e5213543994f1bc4acaa94f2b2c38b991e2e4a9a4e1564b45f85692725a224d5092194398b90ab15ca994b2b2216ad89eac25549589091653c49c9514a41c588aa24251c354a3a4e4bc9c893ac64eca795917e194a98b920e61d5708708725a5054715f4d49792708b2c45ac7f08f42c598ad14a4eca58bf4fc17321c9e88b05e5143789e95a2944f8ab08766c0dc7f16915d2116d4e41fd4b2662969789da56276938bf29e41cac93f16242d37)))
(br 106
(br 164
(k 7 18 0x4442841ad210b92049f2762ac1c93f0d2242568a692611e2b4504872242041888f0a23f849d210ee23c4287f2e21549f88b1125047508895a4e84092b06327c1f85325e08e6649fa3a41c8693d17e2ac3f9711122c9350a3a4227c959071125052d)
(k 8 30 0x4f83780ac6921c21c9f13b165212fe2762995709f0fc60d0d1611444488e93d2ac83811e90887244d08ad0575a4248892ea0744f85689f1148396527a2ac25a62d5d256284b904555421c9d93d4742850d13d26e09121c34a1a4acaa97508a2cd3902f1b511047479484750ac8a7ad655cc492b28a908245395842884891268483abe2b214a388ad5344f45c8311215a4b68b3a8a26e8a93f2561574ac1d537564a6859a725542563c8b91142fc574b941c485331214d42f290a3e1728685a43b94d21a9092b1657106304715a27c4e90e18495831afe02aa22474aa90ecc96d05c90eb28284b9144868b08a145418c3909214244935077514af94d0b21d48110d19921a2b4c28ab14228e4e403a5c90e166ba85ca76ae96910d565110811b4075711a94d4188590a148541))
(br 86
(k 8 24 0x13917e4dc2489d0d24542a94b2261e444969062254409612922e209523c911272722ac2e88152449ca11274dc9591512b52c8982ba48b164f41e51d484274b34444ec8893f1615a4a093728aa681da6a13a136a9844a4e4dc9591529624e504cc8731264f49997123a62ca592b26e9089b97e12b41c9e8b5a66a284847f2ac17e88829a56b08478914e42ce1264793341c858b3a4e6148a9372964acb914d2b6254a58a68b654c9591d2164dca389147d091490849724997f2d62129593509348421c8914d0dc2e4498a24e4424bf0399424cc9a9112aa4e54b28e22a2fd0724e2425249c91326641c1b8b924e9d89d85c9368ea5e2d208f275392264bc3b890aea4fce1)
(br 136
(br 56
(br 144
(k 6 16 0x1224dc9690911e26e3c93d089684408ac9c2112368c503b2b25d45f9474e423c2596222653cac8bf0b15bc868e11421e51d10d11e204ab8ab2722fc9f)
(k 8 23 0x17108f43c408850c20c49689513a29441ca125e10e7087904e8de0fe5588f14a384318838890fe2cc27844b421e48705d2e410e4aa3a3149109d156114398a111d23c5285110e1b44094d42443c47870886144c295d0d61223783788f274968791625d4570245392f415c22c2b9224ac839562e4508ac9c24bc23c630e123a4ac3f8ab09e49cc28a2258438a10de424558470ae1562e45e8e125e25841c4b4dc5f08921a23c12ce11420d2488531834bc22c8711d2c4770879720f25889d2fc6049c88504323c8596f0e64b4188810d2096848570be1847084e48f2e2314508e114a05d0e48995622c34909244204b317e1561568e93913a4ecae90d122384b90841c24e90707321c4790d2ae212558489162041fc4886320e1c2979412ae16c898ae9565c84dc8388f1e4bd0872fc9f))
(br 72
(k 8 24 0x15662c870761941092724a90e4f5070622944f90f09a24c474b309f26c2ac8918b1fc1249e9671360744e51d09a1945e5070871624848904aa6e5bc3282b1e410c93a6223a2a684ac218b6ac5f55b21e424a3b0e1072544f8b32745bc11d072122acac90d2c22783c8610792122b83c89a0860e89b8924842049ca3a2628681f93758441d5d1072243701f9122ba5885d12a2049885bd3b1e48b0872262543b88491541c8691d284474225370a541c7307310223a869724789c8890fe1ac4d8a11041874849c8b323c4089313e384c5)
(k 7 20 0x3b89f24e26c27d3721a142438bf06b04310e13e4744b2765088e96223a278e104593e5c822c771c23984f8bd1092249d8870c23853d0b916209670a72274102258b1276274458ca4784783493e2985889ca1e1745c85308523aa39770de4bc3489f10e3f8564b127e14ca78b90459722e221c890c22fc224b10aa8e85caaa2122e84493a0aa2749f0d23843d049896204878bf10e1424f9394ac1c22de4f9422cc4d8959564342f)))
(k 8 22 0x26c4f844c952aa122629672e213e508559371422e49b08943427ca38734bc0d6388359422244749b13a0e24f90e848438a14542e42c9712aa454868610a61745289f2fc314932920434748a92f0d622c10eaf84709e88b0912551d08b4cc57d2f13b44c4e51541c2457311f22a9b8a389f42c144ab42426c4488e89b08e49c9da124e52113d43c12284a62035a768389eab6534ac83b26242c7323c2e459d371fc4741dc9b13a534e1026c9d8a123e4c449a5e13c1d93f2b642c5590f23c7092b0b622cb1)))))))
(br 89
(br 96
(br 112
(k 7 33 0x3305051325e1bc4688326ea390d0e64e48892127c0d87b2d62221ed8716f5dccf81f09e4fcb3851c6f4ec4cc9093f2d659c8f86e46c51c8293733e5bc8f9331224b432847a422c41b8c548c4bc1957312d584a7082a2243459d2125a47c8991b2ac2ac2ad2123647c89aae1572ac8680d93e46cb592e08f28cb5)
(br 132
(br 133
(k 7 17 0x99a425049f93b2621592445e8a193111e4fae22ac8f96f11517252c9d91f27a438245614b44cc889312c255d3702b56123c5ca5e14619c1370dc876cc13455a9e222c09570a690e6056f12113a55c999875ac2b53f14f2229d896aee27e8fa8e043a62314bf92f27a4886b2428d89088f8d61d45f84d8732ca574ac84b414c9)
(br 151
(k 7 23 0x15715c4383b34e62c8694d09e21a4b84397a09a3989d04d2d65f83584710e3d84347b29c25d3711f14e62cb591e11e2723da361391362728d89a2749b8871bc2728d8b925a52c5f93721a484489132d6234cb856a6611e43a760b0a2a2c28d94327a614c18bf21c569334fc16b2624094d27eb096525a6148f853a364dcc9)
(k 8 27 0x48415d5702de4f96a9e8c520a0b514b2de2ac9f0c5485133225ec3e94f4c48886f25a1a723c19806c7b64ca594308f5853716129cb2896a7213150c9ba1a048adeb097b29228cae9592965d44c5392225cc56a2a0ab4855751c1132624343395918a524ab9415848894b14629c9694d51d8305854721d3f08704890e564a1aaa0875549096a10eba95714716f2ac8f18a08f48464a0a19244d2d08d24246c6f05bc8715c328852b652c9c82b8e646c6281f0b61acab88d8de3d8a08ce15527a8d92125a538899372fc314484b528219caa9394340ca4f4872b660cba86728e564828bf5953b13d13d14614c3386f0a350cab87b38e44c4fa8e25c51cad09746d1f06f19b2de28c8283711e1bc9697b06726c9f26e25d33)))
(br 137
(k 8 31 0xf6028c9916a11a649595853114b1162d5211216148892f11ea38a3a9e0b1132328a3a7a5dca7abe2b44b856a3626c56d0f21cab89984c54b29a41452d6f09b0dcaf91f29e2b44c53d51c8892525a0692b2a3a421024f433023ad6438b5b06262bb81f0a583e398339470f6978830aca8e87847ca5972324908ad13a4349727c2aeaf97e0c928e4bc338971694445c89086628e8795510f26c25cad1475644bcbf21caba7614f1aa28c4c93116a22c174a792e1625688f17226c5bc4721e43ace10e142244c90964445a835aae1923a94723e1229e8989321722448f048a9e16c989570d627a4b8b50ea2c86489711e4f48888d4842646490609eadea38b5aae1cc6489b25a21c9f15a15715cbf0c912e55caa91520a4f4a388f2a4ab)
(br 92
(k 8 26 0x2448d88daaa5646a89f0aa5a53d15925a5c48d8aca6e32896ae616b4f53914728c5056126627a8f8a08ab25a5851504dd591466d4af96f23e614a19614b499a1e22a9a86549f9812be5c4b092d2c62ac9dab24e49e91f26a43d4908725a9190d11f27248d0514321e48c869d22b64dc4dc9c90e246b594b27e4ec5a4a3a5e28e4ec5f2662de8d9570a313b4e4a084f2362764394e12f27c9991b25c2444d4a111105d48cb49354f4828972ae558a39231695c48793342c43c5191b0ce29ce953c2cab089f28e4dc1292f08150c339590b219f414a08b52969a94910b4cc26ab0a461f413348d614b42ad0d09b85d27d1114727211121a538f6554b182f136105454998a1a1648c51d2d27c194ab09f3a54f1993023025c4a895d29e5bd2311a1b49a9334f410e2d48a93226c6288f11a1564ba3647d31)
(br 152
(br 141
(k 7 22 0x14b246b78439564e44849e96927ecb843a8656c8f829890a7a5384b4ab4444d423cb124250c2653d0d647c7b05f29e5bc359212c21a50b053ac297864aae1f442c1f44ed2d08d324571623149705726c25a3289b28c911553a455c6f)
(k 8 30 0x4ba7612e8593f25e51c42c4944b032b364cca393b10e242a7843a866c4aa93f5856910d5bc204749394542fab084b887494ae95522a5648d053c654844e51518a4cc2350b4dc42d2d04b1d242cc596f13255c9b80912e5582ac975fc2ac3250d29c2ac12c991924b453890a7642c2c8e91041670dc872de2acbf8a726e918a793a09742c9c88aa8e48c5382f0991044555924222a7484f8f65181950b12e2ac3d8a323c5844e5213621715845ea5a4bc4b4e92b29e91f1432b24ec21a8593710b2ac2ad790b14ec9e8acb0656c4dd471374b49187d53c47a220918de4bd391921925589c89191e5dcc18b50c22045590e21a26e9193e13e21933064a6e52c5594d1462a29788f2fe21d0b09b8b1a2a2d2b08ce2344dcc90b608f4849f29620a4f4ca9211922d4aa91148c409810872ac2452d51c4b4559d20ce3a49d08711e5a423d59125554a49575bc9b))
(k 7 19 0x4441a443a424cc21cb288d48c42c9710f55ca092525e46c0ce348a92b40ce8693723648443d972963d819c7b10e46d55111216434908a91aa2b842c4b24415c4c95624246c554873a42ac8d98111b2924844392e10e1bcb490f24a4b53712151cc9))))))
(br 90
(br 112
(k 4 8 0x12127c4989b15a29c47887)
(br 83
(k 5 14 0x7529a6284f0ae2ac5c85e893174378e914228c438a5)
(br 106
(k 8 33 0x454ae89788ea8e55d3914a29e3893b2b214f2ce52cac8a321648d2d22a4349993523ec088d88b1244e5370810c460461027d2d2721b455a221b80c9425c8558720b93020c4308ab05a8889b25cb48a908890e48c328851062b44e82842593d4449b14a1724086f17e348591392865645093725e4ec9993523e1544e92d5241b5450ab94a13655911147041a8246d1d09e4e4888650ea26c8726e2744fa4209b8bf4ed210ae2e4919152b21429a89d12e4b4e908e8a091d0ea1948884f48409e9095a5548790e0e4248bf2ae27c2ca2627228499)
(k 8 27 0x10927c20c27c910be1724992313f23c9909313c1ac6f09313e4a85c87111e42437a261224249787f11e53c4593b216a3827c8893923623c2b92248c3797a11b2649b0b928c26c1794225e528ad0c53a41369b923282514408a52fc3144fa4210921a2c68d9392de4dc46c84841244445431130ac4348b28e43c4d88f10913c9928213250888946102569451d24845c90e22a294569411d22445c9520b90b927c9911e2f45282f10e2a44d8e92422b4ab))))
(br 78
(k 5 18 0x9b2fc3a521146152848a715a11c8893113e25c4791314224470947)
(br 84
(br 112
(k 3 5 0xaa83fa0a2541b8a7)
(br 86
(k 6 18 0x1091cc1ec4980dc24a821eca290e12e858bf0fe10a08719d4512a2650907348c214474d551c23490a6e1028299223c74891)
(br 100
(k 7 20 0x28e10a11b1341b84b12a5543886128e43812c9b0611040c24388b2be4ed7704b136298978e655c0f9aa8e9370438674749990f0de0e4ab90b23e2349792e10a27e4394d06a1c44ba120951f4488d510a494a58928d521c4089ca0a4c88f89313b0a78ce1ccab8822ac2d88b35421c852a226692812c6f26c4b905132898555090e653454499122538848b694121cbf1970b59432464bc21d25474348965fc2147d03e0965f84391a18549)
(k 8 28 0x27a46c528a311a1324993709929c2654913b5643155f0a52c428cb920a242a6890a46276a3806f31499424468a32962e485a5e10a4d8870a2922928aaa8208514622c49a8a564509570de4844d84728e244538970ae4e4479412c246c8a92d0874ece905450d13712e22c3d93324624c46a725c971142282474c086f11e42ca695521ab080d2a797296821d3914623cac9852664bd4323e0e92e54911d4f44192516248408f12a9098a4ec2989b10e504a53540fe6294713621ca089725e2fd13))))
(br 112
(k 3 7 0x46c8688111e55c53887)
(br 144
(k 5 15 0x4249127c3798a1ec8d8a713644c438d51022842c4a5)
(br 95
(k 2 2 0x528d5)
(br 106
(k 5 21 0x2c5150aa1fc4789f28a504889720aa3e853d2d2044288d12a4f45684393644c528a1)
(k 8 35 0x9927c4691d0c223c2e4a528a2c44e443c9c87f2aa1cc568750e25641e84921ca288f13e14b10e3383d08e25c1f423c6d27c51d0f2e410e8492d12e89827c672c41724f8aa09f2e4a52f411e8a96f236434408a114a51489abe02e4871b4bb9472de294a2a5a9184b844433a160fca191b28e4e49784c8b923e4f41ed3921e5549a9050531d4928369624397a19425cad09726c21243a2612e8e84394a2340fa43c919470e247c2e87b22a5c88f11a1941690515144c8e81ac2d9232160fa4b90d05a1ec1c88d3148a932204a2822686a5e0e62d88f21684825cc50532e43d8ea14b3154305521c928a50a88ce5893e21642498935136564358952ae494a394229c9104449f11e51446a12a482f44390b2228488b24617a8d88f091204389491362b4528a121421226c588a728a44cbd10e21251424a7223c6f09124a4b4e9)))))))))
(br 96
(br 132
(k 8 25 0x2d409a5a96920a1b46288894d28244cb58239029093e276c184b14e13e2b8ab9211bc3e88997215750caaa661929889ba4e2762e4989132224d8ab9430b9136998832f664d1504d93e29c64a1a1060de13e3199743413e9c97221a6485ca5614e4e8998b54fc27d370630be25d831572664ad130c95ac56a5e2fa0d65c92706b434bd8992d60ccb385cab622c568a71061f44d9461362e44e96f2ee4ec9f93304390625c339212661364f8c54ac26ca311559c2e4ad1152569b850c8b12126cc942c0da3595713e1814452b2262622b84ed1326e21d21093ad208690883aae10ea68939072264fd832724eccb8770aeb58b590705744c868b615749cb492d222484a713727e5a50b088a0e22c828ad12b5aca3157454ab)
(br 92
(k 8 27 0x13e06e5aca1842d31266216ac93e2a45691316b25c3b885a1e09921c6aa765fc21c4b1132624ec6713124eb48b489f26a12c9c9150c64cd0709f0d542caf82652d2829d84b1b44455722c00f2164c89893e4594f22654c5b06b4bc27c570a08ce354259332fe0ce48c632ae11a0e62f87109986d15c8112f21c9188911122c54cb512343c4dd0b27c4ec4e52359c8389990b0d248c8788720e184ac9d24d82d88915a25c3b87d0ea0da408919165385dc992822b4ab816d330891323590b075132988959332b6ab88293a22c9f09959c27d0713344c25c355270bc274a728c44429c0dc0dc8d20e04c9393b0b62241246b1cc4c8cb8c224ec1aae24e5492d10d5a4858bf90d1b45044c56944c4b52312720e22c49c9f1410bca315711149cb49132b4ab)
(br 81
(k 5 21 0x49c8d1394bc9b35624ecb9592ae60cb781d22649b235310d625c5384ca161dc198ad15327c3a8ab)
(br 169
(k 7 29 0x8992f13e03893727c24a978e64cc2f9772761844e84f96244cb784b26c5a80dc2d9365ac9f9432ac5244f13359c454834c419227d1341c2264dc41a6241c878890de218b7a4611c55c2ac4147320e2643186904e3149f0a766c1d93b08e16a3785909620e3587515a43c26c4f10756ca196b49c5fcc9a161563b84bd3124e4ec97)
(br 134
(k 8 24 0x12f484655231314cc838cdaae544a683590b15241c4b0c24449b2be4e40de15c8395f0ce4d9395eca193f12f272a596b1312ac32555113246264504898e92221365052126e589570ee2222ae6488526a538731552c64e4bf877102164b506b14e1dc4688b30621c9f90b2ad3b09b24629cb589f43c48414ea4936136989692ae136c196b13112c4bc908d6262a889094920e48cab2fe0daaa824a2216a10e908d511a4d44849f16b5a4ab90f4e44849c97b2a24ec98a660ce594988a710e5442c9830962a24f8ab0d613c218de44d27)
(br 137
(k 6 16 0xae4ac939572820398575bcaa95619c22d5b12eaf8af8c605ec193110f02f5bc2ba762ae2189593b4bc57d33)
(br 52
(k 7 26 0x43c648650859922a4978890de21c9d096554428879322340ce9b93e2461ac730651021cc1cc2d91124243c3593e29c3509d3a44dc4f96a0874ec8395522242c4e92d3549b04e83f2c4a195514e584378490ba2146287511a264398438ca5ac13b2c4872d421c9f2be12c0b243c2796d2ae4cd3b2461d4d522c1234c46a93607a3e88d152418ad)
(k 8 22 0x484b129c469831ab1acab0ab204328675ac9d8c19aa2462a41c8a70ca8785acab276bd89896a0752463548390f222b58b53061e43395b27c3549712d2d24445dd2113e2d4988e61930d141cb39434ed3717b4bc274939372fe41cab93312f0ae3546f21e09e0b64848716a43c0b6438ae1bc998a0939242ab86a8c94bc2724448789d21c21c632ae1ccaa93314e33a7614129c12c4ccb789908c3c84d2c45a84cd3b35455a461524bc2746a8ce5fc2c24094e2ad0b10b0e6123216988358858ae69c5488919cab9c320e9b84c92f3545590f2be4f82668aac243c3e87925a5bc4ed213a49b))))))))
(br 152
(br 100
(k 1 0 0x0)
(br 146
(k 5 13 0x2464cc9f89323a145294e92864bc9389f2421d29c913)
(br 67
(k 6 18 0xb08b105324e4ec1f916094308418d64b41ac42d2f2744ad4308b4dc9910a11d25a4089d17a1b4308791094349a8869624dc429261d439921)
(k 8 29 0x12607523a4ac9caee55c4f89517a59d1128a58414a4ca5e534a185d0e224e42c389432ce55d090b926c398ab81e52d4448a852a122d42647484ac9928a26c559431533a4ab89f2942387322a1328993a4340ce68a3a026a9393e4e8fa0d6408559261d21ac93a560eeb78978e942c27c370359322046d13624e458498631fc2f42f09625649c198612de26c1787f24622c318ce06d5dc5aa3a0e95548e93959c475332e4a310927227c2e438a2213214a13e24c2d511264828790995c43083697a5c8830ea132a69461723385192f1cc24d450992140ea42c992744589789c90917a1cd114ec2e4e90e926c9708585d0c659cb892d27227c3a9721e44288305ca22849232861cc57003d4f1d4a683909249c4a89b0ce264428591061728489193a3a44584d91a15c3493b13e2ac5294e09310d26c4a9272464ed1117a42439a6e09d28c9c93718a58c3489f2124752103c937264b1))))
(br 90
(br 116
(k 6 20 0x1414b40a64dc6a87113a5287508e12e10ca086908e27cb490e184c392d484588588a52a688888ab22ea4f49a90f2e4445150a54fc444a3)
(br 132
(k 8 22 0x2749309e95511c2aa765342486f0d620c5e8a506b26c21c4449313b4bc0d24592f2745287f0274872048306b26c2c8c51274349909d172126458a20264b90f24dc62a764989b0d6164a29410e21bc3988317424c85029d2f20e49c28972518418990e62564bca30ae26c9389ca6e13e568b92a42964ec9792d13e4ccb926e214a284dcad23a5144489f17a294358a314ea18c509ba861c45909920c28ca91375350b0d29112661ac1d97f29a58d3b21614c4d90d14605a4f8650ae27521)
(k 8 22 0x1e51d14b54c4552f0c243c5049ba460e24753b24e0931848e9aa4341aa9d849c992744586aa3a0e2355610a52244b4b493913e53c38a6e1262e849cba87113a359361753549388e13e428b489b1274e4a09710992d64ec4290b2465051d43424cad08e9324ac4484ca1a8988e90b2265187309707927c86839a6e55c27c7720e29c26427c8b11c24e3194a06a56885a8630e23a8593729e2565ad3b04749c5ad230919164744520e136868a18e62949790e13e2b84f8a50ea26497845040932959490992ce8e89c8ba66411c790d513b4750d04714f42ca310d48c2ae8e82f9464bc28c5513f1744e840a5a359265c8c544426ca908e83885e4870ee4dc4e90f09b49c790b22562768e90f1061364e839294165133541366a9374e4549622144dc890e62865689389f28d21)))
(br 81
(br 116
(k 6 27 0x22abb95b06e11c4b89f2e4a59332ce41c468a7aa65348783ba4a4f44948512b4e4534afa421251dc9084b48c2e49092329e5843089911a4d9411234445392d)
(br 104
(k 7 23 0x15608c9096f20c035a0e0ba3f8952a4ab0da1323ca3a12a2389382f2e49983c95324c2568ea5e11d12c970ab11624d5702647d14a8e86f26624c2d92f2963b8a70a70d513a12c6f26c0c624e9c8b92964ad2309b1fcb59430d633825abb9674744d8528ce8582640fd2718d0f08325e54ccb9572d64944e92124e1dcad93321e19d13)
(br 132
(k 7 25 0x1021522565c93928611c6294d17a979552ae2743b90d0b90b91ac2594d2f2222a595b0409071ad6112f5149085ca2616c1f50b15750c62883a1a3a64593e0a1abe8e98f0b62741794b256096c190529a44ca795732e484858932ac42c2e4a1abe5688e8b5a5eb38869432aa4ac5685dc2eea691d62c8695727a444c195626c319331fcada4e03742ca707311d2b644c45b1653c85825ace29c3789793649c0d69786143467)
(k 8 37 0x4b9530a74bd1115f4f44bc969792c24f4b3a0e29e8793314313e5553505ea5e8590d1112b69388890b0d64352308694f27c9190b102a0842d5928655c8395310b4fc1364ea5e4f49993509f49c969415242b2af8bd1b449c6109d51425ca92e40408bca928897115a42c1a85d2ea1b4791114b4b48490625944c8511434d4b905143422218c9392d1e4859aa5146289511a294b08a92821551d095836a4e41c0c51d2e44090b13a5588e8de1564746290a2722ac4b92325e26c1975152f2e243c49d2521625ca514e585210ad17225aa989925e26d13))))
(br 116
(k 6 19 0x5c8a88978970ce41cab9371574ac204492942a2928e224a5585c9255054512521a184ac941276b48928978b9415392c20831511fcb18ab2943099d282234b4a4213e8a92d)
(k 8 26 0x1a214a4c821c90868936928712748a90d0c91cc21490a3a13248445a26132484a99371214e48586b14a4f849c4349b4bcab9812e20ce4f88b4245c89384850909d0510d4830fe43c49cc90e2454870514871cc3f8994741448597229aab8538591bc49d2509f24a3244e88e0b922ca6a4654c2752f0832aa8995a0870c94843b9371061929384d932928b1095344528b92125583449d09b13210e688c52f65a4a28890994249d88d0832948a9562124086892e125324af89da1260c8786925e3982ad092da29ca492522a43c9b89d11a534a089b22c11d1c49388d26e8490f24a454a493e23a8688493b1392a209b144c92260813254111a27cab08e956458419a24284a8c914a204869152c421249c42493a1a2c4b591323a2052f083514106848d634413643a4627c458ce11645421c9b2e42764bd092b507)))))))))))),
(br 99
(br 113
(br 95
(k 5 24 0x9ba4e16a2222643f91d2954328a5549893921a484969710ad4a42b4832c2534b5867146324af893)
(br 144
(k 5 13 0x8307b46c2d50b26e4cc9382bcc314d2d4b094f0cf46c3295a44428cc51111ce5d89da3a15a2dcc9)
(br 158
(k 8 29 0x5451d2be33c99a0e4b4ab8911661464445986b2aa5c88726225a12e64c9142c44547127534418a90c54e449cc913b0ea4e42e8a32924fca3941102124439331520f4ae90b15e568568992624cc9f96e12216f5e4abaaa504d384bafe594c4851a8e22247838b626845ed1d15e172c888596e1892943285d062684409270c21ac3b8711e4418a919216e6288888315a4c82aa2bc75444a3a62282a6888a728f8938ad4a4276ba9392ba514418c915a21c9f93126651d61)
(k 8 26 0x8e8af1922a4c594f0fa4e45a8c528a5545b88f0a909cace3254311b56ca48b39752b45651d16e11d292514a0963272b3a9e222a386291129a49ca391d1395543994f4dc871272762aa48a0e03d8a516e51ca494159c8720e4c50d27e20e2dcb29452924c4a094710254ca188393a2e42950b2ae5349c85d16a2a52d0ad24e24e9c8b726e4b4a09474a44449b93f25a3145a8b72162765542a48da8257c46c9125a2dc4ed3111b1acc39931394dcb18a091b2fe858c38d3a225a5430a52364090e54c4b55711b2224c44c89d5344458b0a4a762456b093a222bca69168f893a6614347ca290d2722ecad8ad27e47410e8f9510de5149c8772ea8d8258b754c244cf25217229421cc549c16e8fa6628e4e4af0439292b4468b9141294968a6a6654c46d3116727422d5939c2bc88a0e2862628d8cf21a4a48e90710b2dc4e57524ca3))))
(br 133
(br 136
(br 96
(k 8 26 0xa696a5942452d09728c9791512f2de9b8b392f4c42344c89b15625c9097e12d5d41224c4651025256530a2d53d0b52ca25cc895930a5d44c5713025bc2d5210ab5345c5372922628a8e61662ac9e98a2ca4c4b795326e614ba91f18a4ec21c750e646c610c58ea25cb796d0c20d6ae859065146b28519164c42dc1aca30751169f84396a0624c84b0aa11a488a704254cc50be2de3d851ad60a71cc4d0d214128cb904e8a326e329862864c5150c51869788a95a2625bc9b0872fd2b05355925c5f8630f62c69089ea5a51c2254313630c26d6f26e2861443d9691364dc9095f46d0f)
(br 92
(br 184
(k 5 13 0x30a39c4b82d4b792eb389f97e55ca8843a3651c2fcbb12b5d42865fa7617e5446291b26255537)
(k 8 30 0x17aaba7a1972869e9812c24ac28d552a21ec9d8af85b4c59319b0c08c6af9a564460575098abe50caba82059a5e9eae611c7385989b36a4ec286bfb02878ba89e9269b94d1432ea27e27654ccdac69e852a5e8f8a98a6a7e594afa5a16614d17ecc88929255c468a498a2942286b0aa2745b98524c66c6d0b74b44787915a07924c7b12d16635c3c88d14a23c5b8bf15a9782a8a515a2cc3692d18a534a308716318c9b064424ca31e4de94a35c2e86d1122044897a4b85942d4934bcaa823c8128c286c197e11a878979862929d89592f4dca684088f1462f63da5a1262443ca3a27a4bd1b0b51142944b83887b32a4994d25ac297616727e4ec6b9430e64989d9472564d8c32a61365dade13717e8e93131635c569512562cecf8bb1365d4398c31312562fcba8ad28c51cb7b222622fd872a623aab851a3627e2a25d8a0a6251ca192d4bd15))
(br 72
(br 138
(k 6 20 0x2a626c8d95760cb794128e4dc1056712f2d428c8716725e5685e8da25a4ac55aaa15a1c45709592a574bc94156450c21cb31464c85655547428d75)
(br 93
(k 7 28 0xc5052a56154348e72be4bc1f851254b888116a30c4984107b27454c7713b1e450cbd13d35c4d85d14e15113d4fd432ba54c1569ea36242b789eb762f4a392f12f35c4f537159286554af91d2c21e52b1665684b838a7a2d5310908c64ac1cc6f0f61544a8811865c411cbd25e2bea3837af61d4484119562862e89328c66c9f96f15a0fca192f06930c8f)
(br 183
(k 6 23 0x47cb52243b8e21d4408671161ec7388d2ce10e28e3d88f2944c89595d1794845a95a0f64b8959362b24ec8f96754c294c506294a4984a9512f426d31)
(k 8 26 0x90b2614a4bc1cc1cca311611d2131425cab13630c2424b96a25e988314a308f1125284b96a51ca097a2a25e4b096d11d25cad0c55542f43151d2da6348f96926239c9b92f2caa182f4970972cc6d09715a1ac2084f2f61d42385d0da1942a89317a4b41664c88f12630cb52040e65588110e0942e83f13629c694bd28619c738a198610464d1d0ac8e66d4b587936228c978e714a57c338bd2ce5b4cd95a0f62a85291e1666286d0a24a84982cc478ad12a664a517a2ac36852926398c22744ac585311122f417a19c951125953d12617a9683aa5e0732f42c8a71660a2558c30bd24ca5043c4ad3f28d8306747ca393b0a34b449b1628647ca996d0822a24e94156459c34eca98b13b28eb094a186209414841d45588792b08d9268f9512b24b4a513d5dc1cc9b2ca27a59896aaa29d7512f17a36832821cb31462aca52655d))))
(br 93
(k 1 0 0x0)
(br 76
(br 78
(k 3 6 0x3c8a31661d4978ad)
(br 54
(k 6 25 0x4b9661fc3b89b0935bc13d5902322c2594722a0d726d2b26222a43c671561e4b509322a544950b20ba3a95d14e17c348a3)
(br 90
(k 7 19 0x26d3725618a4dc559431aeb784ad9311d5648a93f087524598751cc5551b1932ce22c9f8b347c5249589b0f426e4ad152fc1a42048725c5bd3109712a9782cc950655245fd510720e6279432a62c64d84b8951ae26d5725a46c2546b86316647c8d92d2620dc529569e82fc4587715a1cc3a95316640b0209b19c3c88f0c60e66b88fa1e25cbd)
(k 8 32 0x14a0ab23e5286329a51c8daea4c4a498d18d14a224a391b28c28d810a38d228d5d0b30f42952f0a52f42cc8700ca5292626ca7093554a396f16e1c4294bf09b0f44588f1ae174790731360941e95a25e05f92621c4d8d72549799917a5c4478b3574b39693021534f46b88f166ba8c098a12ab78d2a3a25e2debaa6e0b34ec5e92f26e31451a3615a2951f1752ca5545e9a55342de628d726e4745f8ad5242be5bd2b17e4bcde9371ae51cb4a6214a2ac2fca315a4b806c5f8770624ac3992f2942e8bd1261e46b8ab15a1d43d12b10e26c398d723a22c5188d13109717a5bd493142e8ab15ac68c2185314518bd2ba03c8e65291617e2f4930790f44c49b0c52cd2d0ad0614ad15))))
(br 138
(k 5 9 0x2b223a569751262565e852559274136a0a5e10e5f91b)
(br 75
(k 5 17 0x1acb511a4bc2c8388873143c85d0c635c568a70ab254478bf12b28c18c9d)
(k 8 23 0x57430c9d0da26c9514e4744997508b18624c5f843d4d0a18869d845ae654c4d89317e146af8c216e26c4f04f12629c6308f95a5584391d0ce18c3d89316435e878a723a57c8f2940ce24ca50f21b4bd04f14e2f4368ea14e6b85bca506728cc50bf04f59caca6e16523c5f96a16e43c12a5a95a134738790b710e1ec5bc1ed1d27a5585598a5288f08f1564985588b1ac2952f04f17a1b4a70d70d64d84587118660cab88109e27a2563a9560872ac7b1ae29c2d44595a1565e8c594d26d810a5056abe2acbe9715743a96508247443cafaea392968968ab3142944925e1b4a31570ad256475594dc27657d3d26e5a4ce89b2f25c443c2dd3f0c54dc5aa3a27a47451aca29c1ecd70551ae5689e82a9461ec459732de39cb896926e5d51f0a515a9782ad755b43061953b2c25f4bb8a32b254cb29691ce4fcce97925e5c46baba15647cbd0591432de5cc1da3e1265e98b15658443c6b1364dd4d64c73))))))))
(br 141
(br 144
(k 7 22 0x50c25c234a914a1dc134531435ccc88ab10235d1f0d226c1744889714a152244628a343c314751020c44e9260a924cb50528a9136474212821243883095a12e3a8a19ae2758104ba8a23eae89532412e4891d1ae50d330930970c4b30a295225cc10499221dc5a89d9925acaf94123229a9992f15628c9f97613b24531)
(br 151
(k 7 16 0x3245746284b9369e8ad0259262b49f9a528c4cc770911265051f1335340ea4991f2769884d8e3893574630932fe192ae9662761229e93129a2dc276b98a30ee548b089713157c488e99464989e8de5d89895745447c528bd30618c5ccbb16a9b8ab84d93718cd7)
(br 158
(k 8 23 0x604c29410c097a4984dafe2a2c98a88bd28264d3b27e3028f81d8ad28a694c10ce25443c17cc93125dc3c8a70b3544568ab14626cb5965182ae8c98931124cd3703a9329885d54129a23c569612a226e5e9ae2861662e456a1e35c4a8a1aaa5141944a86715a648b51824084084092e1b46484116a2551d09315d0ba4c8ad0872865989511f12e5189b1564882765ea8639c2549329a0ec3394126e2dc518ab27e5d8174b08998d621cbd3121c44cc6ba9a50c598e7059c7b2ae10e4d8b35845e459aa22a28c8554934dc2b5414ec126a0a3e23e5583249526e2f4d0989095544664b518a47c9907b0d62aca08b715a2ec64b020de1362650f1762b4a305153b5845a97515661c21c9d8ee5f49f8a1b120ee5682ea822ae9ba3a28a2ac598c5304a9)
(k 8 25 0x58c2325045c56523e4a88c99254c2e29daba2beb18d713b26e878792b6ba83e89fae29884dc9daea2628f8795545049b93167c1764a9432be17635d373422045c9812c23049f93153426c7397509147d450a18998ee624b19792da5a4a99931224a8bb12e544c896509a604a293f0d256d1d02a473aa22ea4ba665dc4cd3f1615143a8632ba28a8f8d710e53412a49a760a34c55b03169994658cab9732b6a8b021655848faaa0a34c5430e72322644589313666cad9572ba5446b9730ba262aa8a190e8a8aa9450914642d53115a68cc18bb1554cc60a6e2622629d8ad28616aa28a31374cca895722a59850d3b47567))))
(br 96
(br 138
(k 6 24 0x12e9588b10e644b38911362ac4ad614b42d945143504be9464dc4c5050c31a4414ad1370bd50c958b34bc4b55904d2fc51ce7)
(br 143
(k 8 22 0x3386052b1cc3e92d12b5bc4ad5916f6945bc95a4216e3581089e2de48947028c4d13d6042ad3f11e59c4593703d2b45baaeae85696f21c1850f025a51a562ac5686955c438a9a1e4ec9714115643cb5856a0a3149b9732765485347309e932879912f6598a38730c32d69586195a5ec3d93b0ad2cc2cca94bc2cc30ca715a174a99310fa5bc908a9276648c38c30c24ec87890916073574ad1665bc17aa295218a5582696a1461529e9ce0c528c45843a7a30c9d96315a5046496f60543)
(k 8 24 0x4ac908458b516628a16a5992b25a11a32875484308c515234830d2d08b4ec4b8b616e29c59a62242324958b52ca4c49b13f0a665cab9210c655895869186828af82da7e51c5749115218a87945156518458b3136b5843cbaa5a5ac989574dc1a4958912c63244c4959432666b496a76256d28611212a44c8a34bc10528ac588916a2644393d4ac184b7a62164154979430c64dcb98891f4bc8ad2ce23cbd04fc971465850f15a4bcae8611524ccad97b0e62429e9650ca28e559050874dc5e9315342a4e7)))
(br 151
(br 91
(k 7 17 0x166ae8a313b2ec3c9510479522d8549722861bd1505e86b11e548a1932224931614b42b51f0770f60de438b313628c4985d8b66643aa421374ac2f49b9122381f46293b23e2b52b1362f4998b325a2ec9719322a2ec4ba621260f21549b2864844849d0bd2b41f43995213f4649e9832e650c54932232968b315d47cc9)
(br 86
(k 7 27 0x8c91f30c2d8af81d9370ce6143287528a619612a21225e80b83228a1eaba2e416cc28a31128a857047b269989083a9430c6aea9213b23c3f9492ec0d25d8bd1ec47c244bb25c23412c732a211e3d94d04b47c43952276574c913220a4844a9450ea55c5051f1465448a8b52cc0a908f1cc4ea0a574ac91512a0c40c4d7464c385da562d49b)
(br 71
(k 7 21 0x909631264ec234bb17a2e44c8b985b47c47cc912e2c69e8afa621474545da6e0a95249e93726c26c5384d91a12a6186193a28c448b50c3294244bd10551c2ed4d13228e43864c4b9223182ed331ec192348bb2cc2d4414414c92a49309698624d1504d97a1722a20cd1513a49854ac62ec58549032ac29684935d19)
(k 8 31 0x5749327e6641224c4548c50bba622a4b697323e5d4b595958c198acb6a6644c56124cc188aa86959472fe2c699843824c674bd12a2949128e122ae98507313621ca931e262a48498bd2ec9e8ab9152b65149eaf217651d6712b50c2a5215446285da5a0ee15259c5d0bd4b43883529a51c4688c93216c1d19b1761dc194b912e26cab92d0cc1434ac5c9472f46289d12d4849894911a16c4914931e58c5d92d2423a82953128a534bc8c52ce6ccc193327a66c4389b2b60b924c958c51514c5631195fca3849a92258a389e92e61458c61947286504a28334ad1f28c11c618970b614a4886917a0991d4930c359c9d89b07a1648908292e1cc6289d1524cc5a9ae09364c4ed192d627435ca91572765644e8ea4cc8f92d3242a45296b2825fc2692122a2ecb3))))
(br 152
(k 5 14 0xb732227aaf96717e4dcb794d11ea1840a42464bd91f)
(br 91
(br 171
(k 8 27 0xc912b28ca294d1441e8ad27a474ae897056ac22e45287b2821ce3a89317a2743e86b11a119414a194123a64851ae22546109527a8f89e9411a45a85846b2de5749b9152e228cac875256448828a48b9184a691d2820c24544c91220a358a08d23248f86223a23e958349264ec5585906123e64895a0a5345695223a4ac5488c97227ac489729a3c8baa5a1710895053718a4cc49899ac612ab09430c95543154509e9613252d12d20a8a89e8ea1125185493d07328c4d8b91920e6465051865145cc26d81105454ae91f12c1b4ce9120ee4f5b74ac710a29160ea514ab26628c598951361521d4930892742cc474c91a413c2b4a912e5a84ec7731460cb484b1362cc4b92b29521)
(k 8 25 0x1768c93f3024145196327a5241ccb08b3912908458c31464b430d3f0bd1d49b9650f28f887aaa0ae146448b52f6a3815d0f0ea584b915314659c118ad3425b4b298117a5249d93d23e4c8aaa6610e21e0fa21c52a56474306a286948422421c5d5841f4732a439c7518622c1741f98a0e62e2504a92d421c22c8923c474399662828a82ac892ca1d45d967146454b093a0892acbd08a91239c1848f1162ccad08f116145484b30b31d4484ab1212745e9921464f4b38930e62f48a849a3a524ac93210f4f4b3856a2a47cb78792e5430bd0c32544781851d12e5cca0895ade59c930bd2b41522645a8a550c4d26e4544d8e70ee46551))
(br 144
(k 7 19 0xa503bade8f8a90ba4cc348b304883996f0fe24430c5592a1225295a3151f0a54b42441f89e122314a688113a2fc9311f14a1e82e97618a21e4987f1662a25593b2a414a9d88910e5243a8d2a188f9753242aca18352fe5ac5989b1762a4b5)
(br 176
(k 7 23 0x959464ec4f59321e2741cc5ca5a0afa56518c217a2244e9550914b4a094d2544fc4fd5d21c4749d887112b385dab217ab78448bb2fc1024b4b90d2564ae85e8a2c084b44d07524cb98e717a4ec8f096a1e1a47388f2822349d8499932564f4a893b47439cab2a44ecc90254a9302524328b90472944e887aba1845e87528cb78692764c8479591932f44b5670ad2fc34a2a10f2553750c54d19)
(k 8 34 0x2051d024457d2b5c52d23a2fca4a1e1242e25d95d1d42a45ea7a22c2445e8812b42e29691e5bc54cc19592d262c5495708b5bc2ed675044cc48a2a2829b86192d2821d46b8512aa4f54d043caa88b15a2fcb3896a2a2d447902574c883aa8214643895ade132a68a0ab208121e9595d29a9e8aaa761522b455d3b4754312b3248cb020c18a9514a30ea6dc9b93b0b22548c84a85c50f0be1d4b487f1662e44c89315622ccf9731532ca9e937276a190214d2556f1454142b2a1aba2de55c50ca327e5ecac9055045bc54ace089152568a19162cc5a97b1a1694605931634741856f1434dd6b04c8c22acb389d0a72e4ae8a90f44b4a0b223242ba322a292d2d2878b327e5cc739371561245c48b2de5049d92233e30ca09451ce278b393d13d5045c4912de2648299123c5049747c28221e5045f82b50f4f4594992929594d0931c473a8646439c3ba6e1664748f08f17e2a4c912e45551)))))))))
(br 141
(br 81
(br 115
(k 7 18 0x2a45289523228659c878c25e44e47d1391ac58d1f0ad29a5c45498229a3048911f22a46481036a524fc4588d13a49c529752a2aa89488fa721724989b2ae2945552725e88887a420a94a49998b222174358370a949cbb0aea3e4e4aa9152c256c47d191214cc910c107d4bd31)
(br 103
(k 7 25 0xbd0bd05e95225a5654ca68628a74742f88b0ea23429c58c108174970bc9f87922a1bcbd11617c3287114a23c558b32441226743288f2f481047952908438a9224122514bd14a5d89d0a92b4152a095733e27a1d42455d2b6b18c1a7e17c4ad712aa54c938499560eaa6895a52122224ad47c224224629391632f44e92214a1ec870a5136198450529224549c95508a8e82f4a52b511)
(br 91
(k 8 22 0x25e224114979824ac3c9512421c44689788924c58c958770552244a8a52aaa089589355c132c0a3a06b182274af25e25caa89b16653c988870e22f44ca220930ee448a510c24c4e8a527a60c438890164cc4bc790f61163789988e2824ac331392a62181ad531362bcb193f2665acafa1e18a1268aa3a12605e3083ca224b97217a2242647d12f1dc454832a41f4989192d217c9993f286242af82aca1a72a084ba9a28ab8953075256aa84e57367c4acb193d1124443b95333e62c831630ea52850d392e620caf08cabe0f6a9a1e8f8bb)
(br 151
(k 8 22 0x2ec2ec1f4911362b42385d88a04321ca887520c958210b90cc19d6b2f40664393215a21c5b15f0bd1bc5d87e14a1ac8f89614a8e89584b17aab8268a928a18c9993f29e54cab9b12341065e88f9521dc4e889172294544911672b44aca6aae474258d71760a247c9e8d72624e5110752224682d8770a90b68f8bb0bd1bc8a8ce3d8958a70b3264b9808a9c97a4acbb85b1ec1984b09114a5d84891a35c43b362ce09612b594c793d16525ccdac647458ca6aae0962d84b95f4cd511122c615f594a097528a4a48a939544959b330ea7812ca90951844486d10e1bcc789d17a038b18a8a9e122bea222a255cb398723256cb2aa647c0f6b3ae61573140ca2989614a3588f12a12e538b197a1724388e8b618a294891d493)
(br 55
(k 5 17 0x2e42e54f06e12c2f84510e16c4a88105caa623c5994a2b46085587b2f40b94749326453ca18952e61988d)
(br 166
(k 7 25 0x2a4ba9332ae47d5327226c4187915e2744c8652ca1524a84cc989272ae47c5797b54c54c750ce528ad14513a294890a518c27a60c9326247cc5933106156578ad1142a42290e21e47c938af272504b09311751d43389b15a20c4a8872f41d45698217658d21)
(k 8 26 0x5781943e89611e5d85d9452ba0fcba87511e4e47904750453cb18c22725951d139282488174452bcb912a15e5746d0c29724e82e64786b112594b91222648f95210e0ea5283a95e01fabaa092215e8a9390a0aa66b8bb0c11212bc9d03e8489272954128a544aa9391062042949922a2ed7508908924e8894522a4e45d8810da2451d15f2b42bc6b89d1822d814a2f87d47c3d8830870cca92ac43c4f457c4858f106a087b15a2ecab13a17954c4e87e21c65c8e95f049a824757508619843c8911447c1b4a912620c60843abe2544e8bb15a2e44889b0892bc24c8b0ab5442ad110c629463c991414c487b064cc7704887d0bc0c9a52522542a2b187534a4a454caf24c4387b08727a2284889222287854ace04a50f0794e55315221c9318219c418ad16cbd)))))))
(br 93
(br 144
(k 7 24 0xa916a1f4b721a2041884993a2343883f0ee18d731222b43288894a0a52a44d84d0488f64983da222042e85495a092174c90775146785b9411225a84e94511e0d4648de2c22d4614950f22343888115a2943b90d1141eca707b0fa174654ec12a888b50ee12a498ad1d42b469ca519e3243a9116042444998a1434446b87d0ee57c5495607b2a4e7)
(br 158
(k 7 26 0xa50628a78f21aca51ae4e4678f620c5389b20e122478c296a2865685a8ba172188594569722945a8498ce4083c99205924c2448108a19c6914314a4a80ba9d99e0b4598833023145148d0d61264a82453b1022344d86b2c233ca508391d12a499411225ac1ac8d27233cc38670fc5144999213b584a2a5211e2686795a54829ea1a2224cab0378c91532ac9112626c4c4cf2f41611a4a915625c4585492618c3c9512624444d96e1332a4e7)
(k 8 28 0x16e09b8d2b38971062d43c95117526c1663894a9d9650c1aca988ad0691844089122223220c258571361bc5a88d28a11a2a44e92b21a2ca988c500f2e43884b05126c488b509b91e2e87924c1e4a508f276245510b90b91263a8ae93a3145a88312a8888891921a2441e4a91733243253311133cc389d8d21f8a2841a22568488cf1116148c89321a3184ec790fa1d44b8c516a1ec5686b0de0932a45a8ad1364186314a5ba5e0f65584989b813c488f62765492b1364984987126e615114bc5588316e3b84885485a9022448f14a0a28fa254c92dc88864a0e1524dc5b9672b42b4632861393241787716a184b1833126444a68b72acbd14307d59ce7)))
(br 85
(k 8 32 0x14416e44a86286568a19322043e84b9920b516c4ed1f2cc47d3705b12b47c3b8aa90654841c5a8528872a55511a224409262867383088f8b1a4e2cc49d572ba53d3b047c832bcb711119241c418c50ee0925785697a114368b516e4a48e852929224a6818aa1a82084a896b0e2c08b18ba24e4088e95314e1fc488b507a1ec279321320f64895d3058502f58160cad893894aba21cb98aeb0658c2d8b36157715b23e0785791d1922441544496e4981ed5d33c3145a97523e33c2287b28a126b28bea3a5353909d90e1068f8419452bc21cc9102126528d70a5244294418b5264314a297a11a314c12a4304e71631662448889915a35c974f44ac47d3b0ba25c499630931522d68f8a515e5b8cf05b95e174188971021c448abe11d24c3d8ee2ba56852895aba20c578c113a0c2628d70b74744085d16a8885489139d21)
(br 89
(br 87
(k 5 12 0x2644187b02792607b4f45a90e2ae4a84994e21e998488ae1821269b8d612a1ec4ca729d915)
(br 136
(k 7 22 0x2760b98932e5651ad3152f06d55421c528ea2ba264410872b45749d0a52ea21c628971ac2b4575653044e4b506b0da1884989d14a2b44508d10e264b595313a2b467b020b521c81043891182234b099b2ca4fd4f2ba4a4a993123e17caa9431ae8a89dae20d72645b86b14e1ec3f86d0991245a84caa613c4089d12e4a834e239222d521)
(br 138
(k 4 11 0x2dd670dcaca2c2b999525255c56a5e0dc2f8d7)
(br 143
(k 7 23 0x53411e11e8c85301625cd684c89a2952f2d64fca190f21c5ac371212825684c8cf17c4e5291670c912228233c4189e21e43a7a1269b84396a16e2b49721a25e9c86094e484655194ec3048c8aa83128a5345a89716e5949c93f4ec948531ac1634f4a690e0c12d2ae860a7243ca199b4ec5745f2e227666d8109719e185211945940f6244950661943184a9269d9b32ba4bc24c970952622b56316a33d5314d11a4a4d7)
(k 8 26 0xcd84a52f26216c40852a4223c4597533c9c96712a09e3044847b29c27a439732ea204908c935613c5b87b20c1291a4ad18220c4a8862420de4aa662ba33c2549097327e348b91824e429d6709ac081bd2f0952dc970979322e65b85cc691ec4387e272878a0854ca095114a548750fa26c504c91654c43892a10e408b911d2724883482a8692a45287d13a2047b13706667822c6525c21c254a99754e4c683248f04218d630ca0f66287d13a2d45289c9721d44e46493209e2949110229ea8861d654c410648a3a0ae1bc5b86109e16c948530664ba5e23a0a93244c92a0f44ec750fa2e4408549222764baae0950d45291d0421d4628b510225c48871484930c90f616e1062084f47b2863050f049a7a2ba3049b4dc4f487aca2823042f09d1264b8b50414e443c1ec954641048c8b91364dc6788121e29c5b07b12e294654ec6b)))))
(br 73
(k 8 28 0x1372764c4ad96306493911aaa9670fa4c4a98958e22725b8751372745a91117a0ea5285ea2a2044a489254678b39ce2442dc1e43294d10e2ba2a89517a5d4c914e2d48a8890c916a3a88114a26e5ccda85b4ac1729ca222c21ed1d0a939c4c45b90609d8f63589d14e2d4419312442d48691512a2624888ca564a45291d2642745e8fa9780f6b392a44459c5a9192648693716e5149589111e39d0f0b7035aba23cb912a2725e85e96a17a3683692220433c9487b19220ca68871322a6264a897925e1e49517a062528b512239ca94f414a8685d21e4ac488752221925b8a71ce2d521)
(k 8 22 0x4bc5482a420cbd0832dc4311561c958418d72e6a985492e2bc10ce702797a294578b71f4ab82a48314c9bb0615c0d65b8970ee2bc4a8832ae0ecb982b9ce19c54b2e1ce54d5b03e9ce20c3393711659c908fe10625245452a5e4841f89529c30a3243c92118ccf15512e12e12e28a979212a49899e43c6dd371213042a4831811211dcb716a1734bc5aa720334bc4bccf14a57c9b88316a0c25b9310820c24a84ab025e86788f1824dc879291ae4c45305d24225e1f44e879122324469712aa33d3918c08a5e89d2ea8a84843595f0fa9d8952bd33))))))
(br 149
(br 97
(br 96
(k 8 23 0x1d4870ab14e2b50509b2d44457509d144c28ccab22aa1723b86916a204448d62620d4a313d2629689889c9973063595f2821d45a87f26651ca287725ac589682c84510e888311028a84455528a2dc9892d0d213a418a711c21d491312f427698a423165752f0ad09e8d2aa8311562f443c908b515622c43aea4a4a2845a2a2dc97a8603aaae5699110629c448909291564ec5ea860ca50d650ad14657c3a86921c44494a7214e4e5450448ea4ec124a74bc156438438ad28d1505e9565a8b716b27225e3492d242414118b91064e8af9534cd1f)
(br 100
(k 7 20 0x13d1312821849e92120a1cc3b9732ae20c504a88713025d496aaa5b89d95a15a2c89c9ae0b724ca091d2ca244ba93d09a4bc5c92d50c1ec1ec730fe274828910ee4846b93129c2aa4a48c831254988590fe4f43090524226c408d72ac22c4a90525e1b44e92710224c988913225951f)
(br 92
(k 8 24 0xa3048a222928786d1ac1ad2d0a30c42221c4a32721fc9d89b4c45e87705d08c0c45907121e4e4468ab90f4444887f47c47c4d8931ec0a543d1120a2449885911a2724db4a2d44442dd1f2b4126594369452e61ec948ad22a518750de2f45a87f08b234d70331121bc4890f15d23e44487a7a15a3f849a5e1465e8b550c098b023c887a8651c379460f28c83d10f2222484991f4bc3f850c6f2445a8199364385752f22228a9c94e1391128881b2be1461d4309310f60a31bc2c88a2443890f24c5a92d1051fc5693a22224e4e466d575541853b0622245a852a5e21c6b9730d72f496a6e13d0ecaf8878a64b49c8ad2ea1745e8a70a358d07)
(br 68
(k 8 34 0x12112a1849c89316a889150ad04e96e2b4539291a460d450ea4543284584ec3f28e4cc3a8f60ce3899d24e29c1a4ad2945bcab12d1fcbaa8624228e5b9154bc2b403992aa195929249c6792911c368528b25d5111112d49c92f22a4dc311371dc4444d1290450951161342283d0aa33ca3888b4a20d210ee5686b10e1b44449d0ad0512949694728221cb71470924a4559531d450c5d0ad0731161ec1887723221c1585125a24c950ea3886159d24eab8b1a5e2225056512f2d69c87f071194a281cd110f21d4528b70ad1344992f2d416aaca2a8f84443086b25e41c2e92a454a286514a62c178930871562293716a29c4d97a14305622cad2725149688785e49c5b89114e19c4985686716e4a411652a862544a50f24e5149c88e21c8a84890f0ce4b49d28c50c8a9410d25f43a8bd0952449c88791d0fe22d7525e1941eca7136514b28558952d42b43493a27e28c33a5a24cd7)
(k 8 33 0x4a814a2b9564c44d9a907a1bcbe90f11633c3688d03f0952729d97119e2ca1cc9e86d4148f88b2423d91507319443a2224c1a4b509a0f63b93309d2c64cc4c51f11a1d40fc7308890f2552d0da1c4cd8810bb0c44384d126518438ba19c0f69b89390f23eb197a1462d44d9ae0e22748311f2aa08e1343488a95520c51b360b24dcb18870b54841d92f5f412a2387e14c4d88f8ee13911c21d4322a41c491435442864397a3362a21dcb189d0542693714757c348a897a09a22d4335c20a0620aa22124254bd1374544f44d1215f4204b5111336544b88815544113b13a62cb690528a4748a951077555910b0a8601fa72da92113610e8f8834445e95119b6442f50728a8788f9434ccad0691632421941f87f1021e49c9510cf124ad1461dc499310ba5389c8bd0ee21c4d8ab1064dca99471264749690f1164ed19)))))
(br 85
(br 136
(br 96
(k 7 22 0xea1311d41789720ea089d89611a2fc6b0ad6b412eb58f61fc504a70731125b85054313a2c83985959449d4701b4215041f87b24450c605a716e122a38a627618a50caa82490ea084684610eb29b508751c4e90618a62c8f9552ca2742db360a320a2b4489370a2399432d62740f529106a989e93117e4849b)
(br 65
(k 6 21 0x15a14ca89931021dc14c9119e286b59530ae2dc2b4870990ee5185a9260a62f85fa0e2a64e84897a1222644e8f615a2449b)
(br 73
(k 6 18 0x751c435ca322a5944885d0c226c2c625c9b94a564178d71360f48285b17e4c84385d2d41d48d102274224bd)
(k 8 28 0x1750a62b8551c4458a70730f64dc3f1464a8cfa6258c4388d03b9ae28e1f83d0551461c4ae83f0c21aca517e0e61d45f07721c0ee398b21fc1c45184f0ba1644392e0ae13c23e4844936a1643f2be41c299372448a9120e21ecb184626c4748f85714e50c8287f07e0f41750cc730ae0331cc3796b0ae6b91d25a1ec1fd3707a15535c773141cc9b17e244990870e23681ec9510e0f43a85919e4dc4094f2c6524cf9912424c4828b706608c5f89b1324e8224872c65e8488254312644392114e5a86b82b85932a58ca482a23aaf97d26e146aa9050308e62743d90523a244992820b522a184448624144389d25c244bd08713a408a097e0264448e65ec7107100c1c48d0322fc5188107b4848e8b50c44eb365680c551cd70b22645a9121461cc4394150cb1821caaa869d89b15915a2d4ba9052c614ca384b0aa2ec51aa616a2548113a2a65e83996e33c5b))))
(br 131
(k 7 20 0x1772a65fcb696b2de244c18831822a63b8cf146a08ae84989daa69e9b32a2504224568c111610c3d85f2fc4199d0bf67c2fc7d17a2aa4d81f4bd28d291732822f42989d1362dc6795f146244499535944ed4914110614caf8931469689b82542e9029e8499465645d5412921029689697e2451d)
(br 156
(k 7 22 0xb88bf24c2dc82a765449883b9820ee3d85543154c2a462b02152b28b51292f448817a60a0a1311dc9917e50cb68cf49c24c938bd5d4414414a91053045fa2a12750c3b88297a2865f95a16141549051a4e9689d8a09733421fc4c9811554ec5fd9d09da4e6dca29572c6a1ab227eb88505552c60849495730eaf8cf2628f835c62a5247d3d)
(k 8 28 0x568bb2825ac116554cd9890a094a4a49f85d2c621c5198731266caa8b51ccad23a8f82e89924c1165689d2ca2ec3a95116a4b421c3e8b64085681ccad16cc905b12628c3987f102264a903b84c92607a548a52dc2c690a3e4c450c4d9920ad47c8155c2ea286a892616ea08a715a26c4687f05b8e24497f0a34c428c770a096e4ecb1ac214647c8102ec932dc939631025856b20aa981cc16c6499b3225544ca3e2dcc39151760b69685b952a18f611f0892b44c9510fc910ad0a32442288125a0c25b851ac64dc5f9310b712a649052f416e2441097a2c65689d0e23242489920c5cc54d57146146ba96b23e2b22fc1994f51c47c3b87d10e4845311f58c22c8a93113a26446846a4217a518bf2be245430a18f6418b085b17e10e3ba920f6484555574b42ba8f8b5a424dcaf88328a58c9f92711f2c65e877504c1))))
(br 91
(k 6 24 0x9d8349524a9450e64543a85491a41423a5483892a5943aa8207d2a52111625c484a091922a1d44589723a968a312d2945953109325e4ec9d105524254b50732b443c548ad2f462911)
(k 8 32 0x229469789b17e1e41157124225e40838a764989509098a26c18a4742f82c8ae1acb283d2944d8a709327414649abe5c8519062542e44bc9341d110489461060b91cc41a7629c7b07b204948921631111c44e9210f64989514c1cca193d146a484bca30932743f8a716c0a34bc2f87528a4e4a19070b25249996509215c9d8a72e45d10716528cc093319c5a820a499460cc3385f0ae0e29d87d16520a4bc7b2a44ec5545c8971ae3d9332b414309246435a7615caf88d2444444447b0ce52483a5e4a46907311120e10254cb90a61749c8908a31d428cd7136498674b4524464418f62e4299370fa4cc96a8e0d20568de9783da6e4ec910660fc4a8670ae26cbd1550979732544ec831264cc7b324146568bd1022942f52f20e484359370a91f441cb912d54c2f53313d324cf))))
(br 153
(br 97
(br 96
(k 7 20 0x4842b6aba0a4e49793116e0c24e89b12f15e29a50cada6e26c4149d09d1ac15a9d8de0ee5ca4e13947c3096626e94849c6b41c49c9793943426c50d3d43c9689790d2925c4aa8af11625e2dc4088910650c9ca3e8a82b45345ea721ce8a88a85111e2389147c43d0d11519c9892925a66cbd8ada0e22a4d921087a3e1bd2707b1cca3)
(br 100
(k 7 22 0x4843f981172c686b1262cc2828f89c8925d4251364bc4bc731430af4849890d1022e49c96549c2dc828b795aa28b7a5a15a2043d07924e184409051724bc5512f2ec4f41ec5692a4bd0702552f08243cb31b421e8392223220e9c96f3024b49892124e55c8f83495a1fc414af12f2e49d)
(br 92
(k 7 23 0x5e84649b2521cc9384794a5246ba5e22c11c2f4ad41c4a46b0a4a5e5b9151734340e71ed4127224d1f10723ec08478e72cc23ea6a1e0e74bc9492723e4349d26216eb8839843c9329a434bb1714e44b48e95723e2ea358ea21a9489c90f22c4e48faaa23a4b4a491f5140c28fa0a25e8a837a4e09a4d82049b1262443784d8f65e88f90f39ca3)
(k 8 26 0x47c2045195b2823992716123a249210a351c49d2f10f274419151ae12a1c53905291e5e85d012abaa42524318450e24a41083d0ba2ae3c916242468b513a51443ca305d0f25148f0a320412a3094529228c9d88f2ce2f41e9392320ec94ae23025bd6104a9164bd1506335cad0a314a49c4d84d8bb11f2b45291e0de178b3056a5e41931056a3ea184e55f5c411900c5a81795ab197a23215a8ea1e2864f53701a47115a5553b12f2f41789309515a55c9d09d2bc4ec7928a13a9683792728c5c56f1414550704d89d4bc4bcad0b515a93a421191194e4ad2e224caa90f26e4c45291f41491))))
(br 171
(k 6 26 0x4ec2645684653b12c3d8c911939c948e4a9e5cca915129ac98b1ada52456d3923e0f68aa5e09662d6b11554ca389099e35c57824d3b26c45943)
(br 89
(k 8 32 0x992922b4a792929a1bce38370be58c27e4a413234a7247423c9110264c24c9711d1342455106791e8fa5e12ea68c114f126464a491f19e9083484c8f65f8348d69d94716b08c93d1a49f84d23a2e44fca29929d8a529213b4f45685f0e64140589d03e2945c89d89a8f8979324dcb703d823cb98c11321346f0d69da5e0d25f8cf26ead811aa48bf14a4f48e8750ae18c4991523e9795330e33ca389126e2dc3f02649118247c12a5e4841c44892a534209812de4540f64ed2f3025bc9b94d5ec4554719e2fd2d0c891928e274969214bc608a52d61d48a92929a33c499ce18b39c388c138e264b192d28e5182e54d102484608e722c16e5247b2c65ac2f89328e22d4304c8d24d8d715e11f3049491d0b293d29a47c8292a9c882a8e39c534a30932324745197e23ea1a1e0d2106498570c62946786795a39cbb)
(br 115
(k 4 8 0xa0849c912b449d4d12664c338c9)
(br 131
(k 7 19 0xa913f5049509d59423c810932e45553d03349c4f4bd0952440cc6b04e97e3184a4a92dc244b892d16e514a89291e53b1464542525cd612c6594a485cd6117a6541fa3209b2a51514949c49c9691517a4882450d18c13628c932fc25c464935452f0a30661062e8791721462393727a49ccf)
(k 8 25 0xcf11d2dc6492d24212a0834b44d8772a4a48c504153b464a489d18a4341a47116a22a2691e35c33c5b8f217ea88a509528c232a88a512a1a41a45ba825ea5e03f15a2544e89b2521cca78a307b29467a5e15c3190f2aa409310a325a4ecb90bd0478c905e5e8cf14a11921ab189d28d2f21e2349112d05e8de17a488bf4bc2b8631922e446a860d215b04521a3a8b70662545fa5e25e9c95512f4f45e94928c25e518d72aa524b193729a5044088354c9d84a87d32404e979361922046710d0fa6793113b12f2a22d51928a5646795313b20a5c88ea7a5544bd491295341528c8834844646526e4c48f0b993d29256d2f2de57c488bf2aa5349b9315ac524b29732be35cb38b750c93))))))
(br 76
(k 1 0 0x0)
(br 97
(br 157
(br 131
(k 8 28 0x5249689d28a30624e3595b15e2244994d1270af2221ac5392224ca696150c5a83890224eb3850cad0b28e8350d3a4e4dc8e91e1372448e8ad46415e48a1a2dc9512d19c1224a8ad2f2112b39450ce12a8897a1121365a86716e234308730ad95130a938b52b48e94517443c0ee0ee9395629c1ec9311e14e3492a12a4684aace19c474b715e282569922be34a324aaab2544408bd28a948b918211d43c325612fa514cb8ab2fe57ca994909159c4b4892ae33670cbc8812a293893a6e12743cbe9512c257d931110a89412b5272ceae89b8c185e1c460c939922dca9aaa1370c960caaa4e514c1151175605190c1185294a2a529e84d85d93a12a538b735220429cb90ea176528af95a5142ed2909d6dc57ca8a3a10d11e5da6e14a0d64a95f26e434a2aba21a184b29822be1ad7f09513623a49ca715a0ea9b9293252f)
(br 135
(br 136
(k 7 27 0x2f447c9c9220af0d63d8b711e2ccaa8ac95a12ac584f2a226c948bb09b49ca5095174194870a52e44e4aea0a24e4e84146d2e22f4c10245752548117527aa48328145752549c9494740da9e9612e2534479c52725aca894909b2f4aa847a3a2dc60cb795326e204c12d4254224a52e620c2ba4884894a1225a95a2c2538ce9363222c8b08950d629cca975136c58489660f6a485a9b711e2dc5998b1695d45789e87213c4094914e8f89d09141521)
(k 8 25 0x2de48411f3053d21a51428a3da42584a88448e64b422519192a68909222e65249b92d172194b28bd5742445244892114e15e1d95a15a5c86517a24e5a8938a2a422e45e86523c7144488b17a49c5b1272424e84494a24c15e16620a423042796e0b718251c48a429b8908c14b4102484ad474274328910af49c5391d1ad43161242828242474ad50cbb05ea3e4a48e92d12626c5390d2921e48ca7229a4348e98b0c22f48f8912aa5c45d47914e23c4084586509e554488bd2a24dc8693923a204478909761acb8864a5aa192913941495))
(br 151
(k 8 24 0x19e9b82da8624c5d55b1854f4a481cc308768f8b1a5a2629f8328774342b256a3214a07656a220a514eae91108370c8c86099239c6b024cb3324608ad2dc434739652224d8538b9aba3d84855d27a2048c91f0ac20d1d15d15d15b58c4994d2ce4c44e89b1929baae106bf85c91f17a244ae8baa1a51423d1d11939cac9290672b48883398217a96a7202551923c911021749e91d19d4b43247126219c52893172524232478f6126a189b8568f623d1108f4a424d0d09d12a5b9760c2a0a292b2ae611e4a85693a11c2d8a512150ca8894a2226d27)
(br 93
(k 5 21 0x16a29447b4e5cc4e9391564dc8e9552225949686b50c91232434a48c9)
(br 171
(k 6 16 0x2221d40ee9e823136574ad13723c4dc56a3a2ea64860b3a5944f50509ba223055504a4ad50caa9050ee26c5a48ea7a1ac5b0b54e453519)
(br 176
(k 1 0 0x0)
(br 147
(k 8 22 0x254a68a08b5304968baa2214d50d850a3a863890d09115a26d670af1432b4ba8a6ace4357f04488f2b4a50ad16a4349e855a9a2e63a87e122304a091926e4349685bd474447b069d434f56505043c89d26e56a424a4444912325fc8696525ac682b5111822cea6949554524505431115549e9654742b4328aaa7a5c8908438910af4857525a26c4791921a194b29921851434f5692f226ca485aafa2d2ba86156915e5fc50d3d0ea56cba860afa5592d2321472c6a1ae631a44537147594868b99852524343a93d29a52555121325590c6963444b38a0afe5e4c8848a42594a89292b64f48c8c94140ad2449529a5f43a8651722ea5e9491922de6092d1675944d90d23241539)
(k 8 20 0x1822e2304a089fa2216d590ad6c42b59b13924c6dc5653750c50dab05c8e627a6082b27241593030539222bf9c510d58c5658312650cdb855b3e2864e5936042824195f26e2422d9c518264ca196e1ec192909672ca2dc5e8a50ca0ba448b914d4f429ca1ac60c9484408f20870f650cbfae69c89ea3a27a294a997f2ca59c438772d6194ac922091484648a1a7a59cac9912ca4349488f23a2829c931254614b294912a8283054d2fa15a4495d14a5d423d3d2e22ea9c8a9a3a2e258c5c95326e4e5434456f))))))))
(br 131
(k 7 24 0x2e21b48695d0825944190f272448b513a27a2d4b38a515a4a8328e24543c8b29492e643ca693710f23a27443c714b4b59721121129397a282ac84a8a354427a8e8a326e574348bd21a4542bc5695f0e254c9515648860c35a5243c9b96f30424445953126031a1ec19765ac60cab0bb4dc2ac45937292644bb88129a224a99ab2ce26e4e46b252554538b52de938c14441ac24459d5f2ec5383d8b6282ad8b39120d65b8c112d3252f)
(br 135
(k 7 21 0xaa8acaa6544b08e726e24cb88f6bd95f0445271472229ca3e5bcb09675ac54c9b8c12ba584aa96f28a59cc5b060ca9f860ca4b0a5ec5397128e62c5753f2c2514af84f0e64e46b0c10754753d08e9392e28897618b444a68c18b2a7abd8c913d14e6095f2721465851d4b451c8e93d29a0f69684f1765b8a3851c7b16d5348e98128a2d449c6b5acaf87327e13c5392d04ea222d4bb0ad4f521)
(br 143
(k 8 26 0x12207e458ba58c3055d0be24c0e22f946146478458a31e422c4fca362c05d15a3a956398b89291633048eade13c49c9fa2a1ce0ad22c739561462d8b19061165c88f21c2ac08e519160892ac4e90d2ca2d45988321c22c8f0a317c3c89227a22c94a721560ab055a82454179124a4ad16a66c8b1213244088f25412a4856b18f51ca497121a4a4a295f2ae62c49c1eaba24e1344987911e398a0a2a2d69f80f4ad2424f4c956422c53428cab28a54c539293042c8791272044547b23a2e422cc912722a4749c8270e61ec8f1acc988e890890a52474a095a2824b4650651164784a8a357c5653917539d5b02b45d0b51c43c8810ae21c5983288a95a6088f05b2e6aa844a522aa9b88322c3164596f27a4a42ac8717a15a608831ec22c6b16b2e4739534441d52f07b0d66dc3999317527a4445c9531ce1ccb9ade58cb7)
(k 8 26 0x147574125151ae3d8bd8d611290896a3a0d64b56312d0d69f82d8a895a4f4a483a9264a40bd24551444194c92ec2720f6a395e2942d47113a1161f92f08728c5cc4d0379166148f0ab09ca6e51c2395e2222b84d16b0ae3d95a14a0fe3d8d22f64845193d15e538518568dead82b44193d22c3a8b601b28c97972326304488a325e2e42245b2f44dc11d2b4891729496b106594868c18a75ccb7ace2d651c409bb2a61e4389392ca434aa82f4ab32255caa93d21a2bd7330a5349492f2924dc2d95b5444b430537252358518ad1061c49c88f2524bcb39552ea594a493d29a2ea684988752225e97608b15a2acc125e64a4e14616c3994d15a28e2ec8e85d99262c3194d1ecb7)))))
(br 89
(k 6 15 0x5c82783e8f611e4988e99229c2a46f0478f61c4b908d1ac1bc9717e9796f08892224c5f89b15233c53867294324445490aea68e7)
(br 131
(k 8 21 0x12f14112223c9312e16b4bc9c9290ae5ec9393f2e453853893093a865c96706625c7b0678932c62443c8a709350d2f5cc24cbd03c95233c830568b91363c8672c6504b28330ba3184dccf1ac106bd95613d554a894516a5b820c610ee43c5584a5412dc9382d8931ec2ad1103d9262ac5b86511a388bd1024a81c49325e5ecaa93918a25c4a8b513664c9f89d2c620c568691565f84e8751224e4879852325949e8548548e221e4d89d14e2442588e95623a868ae98f0d24fcb390d17a2744b8a706612c4d96349c9503892a474558ca27a1f49c89d17a5644d8b94a41ec1cc2dc832c612c9512664c9f8cf4bcc9)
(k 8 29 0x3d8245434441ecbd2ca2865d49c865136464a496754c4788899e15ab183d95208673888a9a3242e420c10c4199220a5cc6496112a314a90c90fc3b91e27a2b46290d2621c45a9830ee1ac408bf12c2e45714329450c2348314e19cb188f16a8889b064a8a2d42449713a49c5494f14a60c1ec52a226781f44892d13a15c3391d0e225c468954641dd0d2922e45f9832222953f02a44d9212524f4889935cc57d6323c4fd5b17a314c19431222944b86285e20c5f8b524c152468b292a31453c7d2a22741f47b12e2945049b2620c25e91d2225b89f85f94314a5689321a1f44d8b718d2f02552118a2d4d69652a656456854a3a5445e91925226cb714a414ba86514e0ca41539121244408bf17233608d4749494d2a24e4ba89125a5c86b13a1dc4846318a2d44b84e9491024848e8c516a2dc9312a20c4d8a717a8889c8ad39d0f))))))))))
(br 93
(br 96
(br 137
(br 136
(br 144
(k 6 24 0x2ac3b95911a5784b1751f423c5f08d28c5989f13630c27c691435345d4a691b136508314ab1421dc4884d0ce5dc4d89391e1a48589f1cc5d43515a23640823d6f4b43144514316e26c568c324e5345088d28e9489d)
(k 8 25 0x13d2ba25e54c4bd7d2deba8a6a2e24eac89ea562822289d16918a94894ae24c411452d7128646c9d8db1421f44896327e504a692713f2ba49ca384697e4f5310ad614114c30832dc115690550f613a5196f2361fc0683d12b24458d4127a2e2ba8351ad20e5d48b9275a4c290211a5d4c555457c3d97531a50c5bd6915f58cd38a3b0e27a6d93b2f62d252d1727e2c651c4fc8d4bc4bcc304fa5ec283f8b19562e65088f1362b4c28569223064ac9d15d10251a4e146114b74144a4204a68fe4ac5587d17549cac8cfa8225c0323e9460fa248959296340e640a6208f4f4284ab2de2da9892246cbd1170ee22e558670a341c214970a0aea3e89d862aa6d88b88c54a42058d0756545b8ba94213e2ac4b87d02a0941a8c32e44e8ae8599021565185f3625a45b8c35552d))
(br 150
(br 131
(k 7 23 0x9993d2f2a28a095666cba855a2a27a30c813060ab455771152be53cbab121b618647a5e1564f8115452e2ac85089793b23c7514555411560d2f2742044793b35a66c1949d2ea25e428ab2ee8b862cab13e514b90559722a4c502398628cc39330e617460d2f0852dc5549f08549c514651612b257c5ba2a266a084cd4527a8b85c893a82628ab4a43066197718a57d6f)
(br 161
(k 5 12 0x1a44285b93a0ca4598706523c584949552845049109f20448420aee16e9e8bf)
(br 147
(k 5 18 0x535170b22e4408a92d22fc4b89d19210a5d4db08f27c43ca32aa2ac62891)
(br 50
(k 6 19 0x4288f0b22445189b25c388b913a5dc27ca29670bd11e4d8910bd13a6d8af0812e51708f262558645851f48a8558ea13e1d46716730c27cc5)
(k 8 24 0x4f8c292e45c3e88a89f2ce6d8b499213d29aa9aea12f4a4b714f2e2aa84283b83f966c288309a28c5784e8732a40c4c317e22e134a101d2442dc8b90f14625c308910624d81cd1517411e455851851364e9551862ba48ae225e23c4baea2ea27495a42b081f454b0a26c599310b759c215170772442dca112916e25c8a92b0ccbd08f3141648b8c52e413e598c90d623c27d310fa6545d54d06b1dc0f4b908506a6d84e8f622e26c3e85d1141224faaa0ee619020ea13a4b91709721428cb71421064896918a55816e3d93a16e584a90c259c5081f4b715c6183993e0e62845d0a12ac1f47107d12e4092b0815540e64844e96e16e3d92b12211e244bd12925c2f4810108f63125e94b1315842756315e4ac4888f45c54c5088314d2dcab2141744292f0ae2ac350a931545)))))
(br 157
(br 130
(k 6 17 0x2be28a59c479932a656c3153d4bca38b0a7e2ac5852b17f52c69c47991122b78b0a1e28e59d4316929a50d31)
(br 98
(k 5 13 0xa122c4b88d90716425cb90d21b647883a2e42c2852f0ab2a4488b3)
(k 8 24 0x5686d96615a4786d8e622c2cc910ad14545cbd07b10d2f4458b31065d4489950e62aa3a9420c21ec5f1411b6338458b307b2b4555772fc2346507328e1611ec979070ca2152926225e8b94d2424e84685fa5e4d8a29210735d49891b0ca41caf1670755dcc9025c811744287342c46ccb92b28648483890aea24452d1711e558c78215752f2194ad87527a50d4732e296b383baee21a1dd291214ac98847a5e6183a8b088f2f4aa9412524841f8c911725643c5f8f60fa5585bd9746c2ac8b8ee50c5146da0e28a20e579860c9484ae92b25e2e4a19070ee5ec2acad07730c2aca95dd8504695615622ea589727a3d85587223641daf11e26c286c2969142234266428691425644b9290850ee5495d242a282a892a084b8730f65ec1554b156654c297513c5852b13d07b21430d4525687841c8d96127a5ec858770d2a28859361cc43c419071564f48f1524c4bd07d07323c988a11d4b7)))
(br 94
(k 8 31 0x4544bc9990d514a79795ccd5894aba102b181d95927c558156a3a8ab790f086a8e4a4bb98552c5cc3e98542c4554314154c4a4a18a0b0ac08cea2e15330a5c4a592b26656c55907514bb95d30221a50c3b8a125211499a822cd1b05b8c3504c091b2a621a979434fc185585152f245c7510d14246cac90b65458cbca4e33a22a8d92f4c4674b794b26243c4bd4526650cc091714149d0519d2565fc23d4515649cc095321a45d751330bd9712de204ac96727e5e44348dac2a28bcb0a2ac59ca79470b76152910d65451c655cc4a57722e49c3a8b0b3a4c54d01f450a8a23cb710258cb7887a5629aa38a394613e30d3310d5d451c9128625213ea68489b61942b50549c23ca594325626682a2e22e28e3b91b13e2dc93a5e25218650497a8a4cc5150f24e83b1e24e4a42b54308508e1368286517927c1ccad102478a092f17b4a4b325622e57c8d94d0ea574515434c53d)
(br 64
(k 1 0 0x0)
(br 87
(k 8 23 0x1592aa2dc5a5610b73146054b4a44890f2e65d450459d2922ea68b09554c43145916f2b25ccaf94f2ea244a1aba0b9156a3a0e29650ca09470a3a524f819a0e664ae9750b220e534c3117434b08a1a6231ed58b9aa6a28b9854a8e45c2484d0c22b43287512215a2c9314f410716e94971186c7899ac2574a297315654d150a796e51c559170ca164b09312823145ed4314552c50dab094a8a878b09756744ba421865ccae953156484a790d2869f894826c8511a4f4a99311425545e51518a5b90746c1b6122a9b0a10a8b9310a951c50d5918f2424f5751054fc2ba3aaaa1212acc51794542ad1b2e641d27)
(k 7 20 0x57c25e8a94f4a44b9812ea22a3a99d12f164858ae8852da5145152b1156b44ad7518b4bc4f8ac89f1d5410a092f2b2ae8a914127c3398a252a185cd294348b82a45050d2dc5594f15a654bb897099a1ac095533aa68ae8978b72a44f99733a2b44bd614142bab09434c416d534b728e58499886aea49d21)))))))
(br 133
(br 136
(k 7 18 0x4c4a484f57515f46c6c54b1742755d0558b9175652de22aac8c50b32fc27c4692b43c43c9787f17e244959b62ca12b1360b65fa628a995115614525751534b4a683aa7a19c7394613125e5f855a6e1cc2e9631864ec5e94d11e54c8d8db146b4836c558bf2fa4292d2ea2de9588db1619c2ac62a8e2361a88d88a27521)
(br 141
(k 7 22 0x25c36c36d2f05ba8a2daa7a421b64b8810a1276ae8a2ae2428550b2842a76a78335044f44f042aca989810988630fe29d2f0571369e84d9222b4558a907d23ca18a12f421429e8b8b729643cb88ab514242a7a76228988bd2865c455a2a18f2f416e3e87113a9884511a484a309e90a2f4988ea14e1b6398b9152244478650be25cc50455730ba978c52669b82f45594622ce7)
(br 151
(k 8 23 0x584b6a9230d8528e58c2752b143414584b298f29651ca795d29228d311215cc52c9597a10aba8e495d2c64fd3d0115044ecb905197a23c4e8b92b28a8c59211365eca594916e51d2d0a10d26284ecb0ac65a457ca71665e4b396d1435cc98813d432624ecbd163098ac62ccbcaca2fc59567192564a695f61c30d47054aca4acc28b71652f46d94717e2cca692153c5ecac9692be2a53d165165286958ad27a5a53f08bac29982f4b99695ecafa922be4c42e5170ae2fca493b52c1948b89127a26c5e8c910a6a4619474b54505ea2a2fc9e89f29222e968c307b4ad37)
(br 176
(br 144
(k 7 21 0x29c61418ca717e276958352ea5ada714551c4b9970b1a868b84f45d59c50cb30a6995136644508e6564205750caa482e90f0455ec4b831266de81a54927a244c792b14251c8288e1455ed3109d10a2345591727a2849594720a4f8398b73145354f)
(k 8 28 0xbd28e2ba4c4a29434acc89832ce26c5f94d1434f4ba851898ace17e6d959167524a693d4cc4ad7327630e2fcb9847256b19690b72562562566d93d2765a53f28a9685f97308d17282ade39c11c598bf15641457c4f8e727e5dcd695d4c4a693b0bf5bc9e92e14636cb29750db4ccac851ace53473969276a784b5314dc25a214a70ea36ccb9770ae1429d896a662dca68e728e25a9b90543c14727c5084296e2e45395908a2a425cab4ac5f98a14f39c619732ca2f44c4a116725a60c5596f2be4fd4911550cb190526e5346293d276a58324bf10f0a189f1a4bf2042a44f1561ce5c84c4bf4b44ccb318a2844789893304b284db0db0db12ca793b136564910959b6286998e618aa9851d330e6a585f8b34dc50c988bd92b58ca590f41517))
(k 8 21 0x2a45e82ac53a8a8294f29230e5f833a8e28a8aa8639c50d671155ac4b8415434dc4554b11e29a29a5b9b609d82fd634c50550c4cd6904f25687873972266a98a1a9e5ec20a99a7a13b58d5d0aea0a54d150ad5bc25c9992b36c4dd2d14d266a5a2e22a27e9597517e23c4fcab15a256a3895a7a25659cbfa66664be895aa6172b58e713625ca304acc528428d2d29a11a4e89b046a7613a96b2a5a44b57f1310fc12d1945ba8634851ad61495148b8c512e2dc5089b14d53c50d3114928aba8a2ad60ca47846a564281ccb789711e2fc4da7611cbd89f1465ad0509dac69e9990b79452d2429315f521)))))
(br 109
(br 131
(k 8 30 0x9d97728a12b4456518f50411e8aa5e5844ad0f21a45c16c4e52f2f6948a085191a4bd2708d1290715045489721eb993d1461d423c9113b2041292be3eb1e5e91746c2ac2d84448d1423989d2e4276284a49112beb989d2562aa879170ea2445e82d92e56c691272564fc9e9392e25649686528e45c8893b18a1c4458850e611a548a488f2764b432885204194910ea0e64e847839a36274444a32f65b822c732fc46c4e8a12e5630bf08f28c9493e0ab4444594709f4a48b85ca3653c14d3b11a4ac27c5ba5e0bd1f41c42d95205e558518ce2d25f89d20c2044f9392364aca592211a2ac518b918c27c27cab49c20c3181f48d2ac1a4a908d2e43888113e14c7f50c2049d8850ee07728c59d4525eaf90f0a14ac488508b610a2748315b49cc3)
(br 139
(br 89
(k 7 27 0x27a25ca183292258c8884b88f46c9d91a21a12e4797a4a43387109120c378550690ca3e8319721cc4b488887aca4ec9d08f0b592118a9e9612621d4aaa3660cb18b1a86276c283da5abb89e825c489152343a92d1943d8671721fc39a5e27a11e4849492d25e328552921fc3387d26650c8687b1721cc299020de1fc9486725a23650c8f22a548a10a793d2624bc8d0ea2c25087110d20c5e9290ca19c4e8821020dca18830de1fc998731522bcbf)
(k 8 24 0xa12361561564684694f2842a9151062141146917a07d11a559222424349896952452d2f16915f584829872aa4f48f50c0de3e88f14261ca584290619c53cb710d1dc5c93a16e2a473139165274ad92124e5345481bc7b11acd85497e17215247a7a0b62849686f0fa2e43894d17a2743b15b0ee9785488f1222854309caca95a661332843293d17e274468b709153c218ab25c2560fa4b8a913a1642f0165848287125a11a5083f8911d44285598a0694ac408c510a43455b0a25625c450831565f8a19160a1122164868e61d42487117e0aa5dcad8c50ea0ec2c86f1062f4ab0ce274410469425c88f08d11e11a1a49d19563))
(br 147
(k 8 25 0x2522ca0ee5088153cca97514f10a28441149454284c520a09d0e6c287f2d64e4cb91b20a314488ca4ec284a791a1311dcbd1291292849f096a5213ea68552a430a51921272244b585193e29ea18970210651142b8330e620c2f88d92e3e8a98851464b42f8a6558399331461564888b1552924e832ac604d63c1194950c5493b2e40855354f14d65c5f53b28e29aba94327210a87855197554488bd0774550d0ab03aa224149f9461c4ac94f2922742824c58327e56cb7871106cf817aea12d2ac9894910652c8d94104619cb7a8617d28d390315412b255a42146a385ea1e13a2ac548671729d9334ac50c428910910ee0bca109f65c5e95e1831cc2151b1724cc5e86914d2bd3d0a92222743488893e1ec4ec3da522e49684192e2522a4af2fc4144bcb927620c2b94d1161424283308e13e3390f2421062849d09f204b792909f2929e8408fe2bcc3)
(br 135
(k 7 18 0x2524449e825d21252598a330e27ab382b88d252868a394d4cc53ca2955266594bda7e12e2f4a3a722b628c59ca3aa61145354508f31454c5704518aaa8b3a66968a3921276a482040ee5189d2ca11c5ea224ed772524cd2b09691b1f427511252594ba83190a2369c96113e12e5790518a13314c8f06910a9e96e15552494890a7a4acc3)
(br 141
(k 8 23 0x908ea0ee5085c87327aa69290434851460ea469424cc2144693a22c5349711e4f4b703e92e20c8101ed4f2dc9c88127ab3842966142072504b71020fa4b8b328a59c32a7610623408a628655042dc3e8ae0ee379290aa2041f42152128a58c2a9970de9d83b91e0e63f85f17225c489561420fa4688511617c9e93b11ea182ac771332844b9672862cc4895e0fa4ec214a111e28ca9020c2f30a1042893b514298af0652ccb093d0e60fa408912861d48a88f0a307d25c4893d1063b8a900ba518b30c615c4787f0b2184b093b25d45284bd)
(k 8 26 0x4185f10219c3789f06b1cc3d9290fe5dc5f9530675842de399451464549499f12925c7717716e3484e8444450e25fcb19465d4a291561c4a45852132e2dd6b0b71462a420d154e4252b0a6609d1f41f5292a62154314b2864cd470a108d2dcc311129e4cc9f9632864ecb909497525c98890aee12e4ed4528617e5d54712928e9e84fa562ee59d0d1954542522b24cc9692e4e5452c65dc489110b3454428479521ccbd14712eb28c393f2ce2e6bb93d22a50c958c3ac627654abe32a30a889490834ec5157525a5948a84293b32a234ba9452ca27d0d0a92f41f49707d23c4ad3d2dd2f12105ba9e3996728651cad965186524989950aa1d4435751724f54d))))))
(br 141
(br 144
(k 8 26 0x13b0a28f60cc73963282122214312ac978104a127a23c3e89b0ee25c1dc4f2565b84e87390a25c3b83315a13c4d8a60fa0c6a18a92ce25c4d92f2c62848d16916e1a4978751926742dd3d2620e67383e91a4ac8314d1ce23897827a8a234b187553c1ce1dc9786319258cca90a2a4388ad1226f4c688d0730c94ec418770850ca558468c62be20d410b758c4bc3513b2c68b8559cea28428ea16e1452857333a39cb192f5b408b9065b8650b2428c937a634389951222b45487a2e85793b0af08d284b70fe25c5cc7705b9422f8a90a195e8b89da5e22e4898a2da10a5343d87532a2344e96e9982353b10a5983147396e518ae8e72fa4f461469085244575630ba18aa0820a9a2b45048d1462cc4ea220454ec81)
(br 81
(k 7 23 0x16e0e609215f0bd8f0731045148312f534b28350ea3e8979221523d8b32f457d070a912e50c3087b13a2cc5c8ad0e2204450412342dd5504b9652aa1fc4183511a2a47d11e2e43989114e4444a4ab24e4c42dc979651523029587b12f2344bd1114141c2dd5501d4c48684ba668a94211e0f6978ca29a17a989ce10618c4b87d21a244c5)
(k 8 27 0x7116e1a4514a197a2342f4a909e8a6a1e4182ac8793724ea58a712e3186f10212e5e8b91360dcc682ac2f26e4884f53b234092244ab14c31420ea29372ce634b758c0dea98fe358408a914b1ac0be428c52441255f31a398b30478a92dc408b30b726c5683591a9984283289f883a7642822a5228a1a85ea9a29ae083b31a2562a8548de1d46b13d2caaa8228752ca2789d95545cc908314226c8b9150a12441bc28445c9b27a5a48315a22e4b8a92344dc3185d0b98de4897713a4fc3d9270be23c5486b04929c7308aa2217a26c538815947f0830ee45d331330fe3a8082174dba8a1064b93d11a1b8a7030942248a90a10ba26c3184f0943a9112dc514b285909114e2a50d3142444dc26c9987f26e59c3d88308325c538912f445c3f5144e81f8114b72f493aca1065087532428a508271025944289d1363144888f26645c4b966978286888d620ce7)))
(br 153
(br 130
(k 7 27 0x1cea29372f4c0a2e272288738a1aca66c3aab222e594b6969302555471275349d8c935a26217a594ba8e72d2564468a145d5309b2dc4e4c30e70bd50d411391316649d06848d2a4b91432e6595151170bd2a655462a725cca094726e2e52b15913b2a5291173525b4a6931117262579552824a5710bd25257c5b981352644b893b19243c8b93d61427c9d8bd20430c7392b48463c8a9212724a52f)
(br 95
(k 8 27 0x1631156b4ad9692be4c44096b2aa4849e9451150deb285116556459d2f1651a51718f4a424ea69652be4ac9b97110f16521e469591161bc43d9f03e25c9387b0ee5d5170850d2a3834a5228eaa84283ba5e51d1517125a5c93e5cc31a2745c8af20eb296f2b2484aa92928a9d82561243ba2e43c2b87b0b951c9da9210f102a48ca0f6b988ba2a1f4af8aa22a13e434632525c49d8ad0fa2bd4112f0650f69d8970c625e45c9090d15249c4687727c26caf0aa0aaaa99212e2922be3993e1f4c514d22e274e7)
(br 53
(k 7 20 0x5d4c322a20c4b93f2ce10216c9f20e252878948af2922f44e5150a117a52495a4e11551d0752c17a95851a2aaf93b14d18341c6493b4b425a12d60cca9395851518a20e1dd453525b41414544b97a8694d10d49c4a418a94a1a9d8214195652822e462a4ea495f4bc26e938c939c4ec9692f1412f473a7a29a1614343147713657d2f27a4dd21)
(k 8 31 0x29a4a4a3850a1a234328b998a08a9365b90707e1543a8ad0ca1fc4189112e0ea2a43e8a1136144770969724085ca4e0c64548d050a0e27241c77252434908b730c4a44bc4789114f43459a2a22a93893a9a43c8384793e5e9462429e86195e24e2f4879ce24e5344ea7613a39c534b711a8b84b92912210d31e524b694d25a14253d290ca5945697a1c52f1531d49b8b91170be548244c31524081ccb70ee204284c3152428a290722e434c911611512725241c5b897172c191710210a3295f4bc8d15e06545c98a7a0fa434838c316e2b4509412e657c2e52d29e43c215292629d8244969864f49b8af192aa89e92f252628519ce24e25c8b9710a157c4f54b05a1d49b8472564c4aa85c8a14b4878af0713145182a4a14a44345092921e4dc518752f42e59d1ce4f818a27d0d0ea4b52f26e26e8b93d1ce21a6189eb7a2b41f4811376345852b4845d))))
(br 157
(br 144
(br 115
(k 1 1 0xab)
(br 136
(k 6 19 0x4a52750c508911362dc9e90f25e10a1f52b2c62cc1dc9d11e0ab2fe31446a4e4f4cb8b72ee24e4e91711e4bc730a0a0a4b4ba8c527a43ca488d22e26c978ba16f564a5882ac65249695f2e222eb4a6e11a2ad4f)
(br 58
(k 7 22 0xae92f14eb08ad0b74ac3b94108d5241dd95149614988a1a7a4b4a684e88d0ee5049894d27a4dcba88f0ca648bd9020de0d629c7312e1dc5793111e1f4ab0af15a29c48843d0530a4aca12ce4c4479861422343b8b312e244c503ea56204628b353c04b284ab0ee0925387d29a19429c811854a4214c525e25c5d)
(br 89
(k 4 9 0x4bc5bd170ce29c4b94d085434a78c5)
(br 50
(k 6 12 0x7b0732ac878a199211a1f4631430f6978558b21dc18ca490228a415410ab31450c1bd2f0f61dca0853a5651c4b82c98549c1cc4898a43c83)
(k 8 27 0x5155d2b29796712e51cad93d15f5bc5144b97d28e56c9f88f27a5242057532a4c5611315345254b1431431750f1290c4a785b897a8a4fcca94143441425d4511e28a8694758c30c4a52b26252ca090d061af60f6a18972c69796927a53d370c320a2bc568730398a2986d78af13c5f94f27a142ba8409491433165dca3897514ae82d27a4c52b0b729c350c30618509063ba5e59ca18a189658c5259512d5a41863ba6e17b214a68bda8aba83b84e98625c25a1e256568a1a7ac284685093111e8293d2b22c214eb189727a43d451635f44dd4b2de192a68a1a9e8b8284b71222a45798a2860ee25a3e94726e958a092217c6188f0c35aca68af12e4fc8694b2ac52430a55882a522754314332458d0d0fa1052fa5593703669c3887d21a204a49595d45dd1715923430c3510d4bc11a2854331527))))))
(br 130
(k 7 22 0x2529384f52916caa95905b45c9f94d0b197a4a4a59372aa535310830f657432a5628645d390b797a4ac468979274f4164651b92225c818aaa2744c48890224e2cd410bd0de2e4b08af174585370b91272825589d26e142b0895a72156538b31cebd8a0911614910cea5250ca9058d61124408248ba18cea9b13227045754d1172a44b95f15e52ca09392de4fd4508128649c0ba94a2223ca6895a722525b89496639d0f)
(k 8 24 0x17b09b9072bebd92d30630c8685bac6525451295ccad8b2a562c6ba8750a74449f82a8ad11a2a44289b02dad23e82da6210a50842a1a1864342c8bd2e25549109b6344f48798a17a26ea196312e18cb889791a52425d2b21e10643d651295bc9f94116352c738ab186435451744a4b313d22222249c5ed6b2ce9b862a562cca198b12d5841529e8bd2ba4ad2914329aa29311450851cc3a88f1662a44e897145124c88618ca12262a5e0c5584c59452a6b2888a721854a50d1ac1944bc41857a2ea29110b60de31897a9622e4ac9794b30683855ade282938a28491064bc5398a28a16c9b96f0e650486ac611a27e9796609b8f6a184e9063144da1e39cbf)))
(br 149
(br 97
(k 7 23 0x9891503494e2c64c4a196f49c4149d16e41c0fe82a6e8895f07126ea38358a1114142518ea272524455314bc4145ba7a0fe2f5291151944f4979390914c4a189d214554614a1a0a4f50f06b115284a1955282524ba92951428c9e96f2c254cc687f17b504879454b4284538752522dc52d372b64f4a095f28e1432ad4925e0854dc4e92906326e8286b1cc1d48109b929444ae95b2be584228a728e524490a125e5249e9712824a5451494c521)
(br 85
(k 8 23 0x1270711021f49092d252242a38408b65dca314e45c4840828289397252c8b9732841fc5b08d3141f4811114b44855f50c45c9bac214228c4b94525245d070a98c65b85ac518710ca489071112043f035a221ec4449f11650c204a718a514908b714c1f42988b90512e41ca38b718ca985527a42827e4089d28c939210fe2144688b0a327c7701ecb292e518a914227c5393d2f448440840a8e29e5391720e2dc9e8a3111154324bd17e1dc8315f04085f10657c3ba22a983e8a3244c6888a422422dc9f94f08a1543b9390a349c329552ee4a4b296120ea085cd295148b88b94b2e6314b183f1461469393716e4fc45561102485051172fc73)
(br 91
(k 7 20 0x8d13a20c16a221429489715227ca310a2229084b5214dca283e89b1495149b88b0a14846288310a31826d150ea2145497a1595145244f45c4841252943c0a360c731529e8308412421149884d0b23142e8550a32f426c5f21e25c222468921d505)
(k 8 26 0x17a3244a4a48c52c229c4e9463d8a5a8617a319530a758c4d8b18662c69b8b9019cbd28a5249095f11a4a46f1cc234b19470fc1cd3f1051054448794510a1743293730225e4092908d4f450c4d97a15324e26c5389d102378188b618c278c79925bca585e831aca2048385d1fc2f4673021dc730b2a5ea48b094504091a4292926e2e43b85b2fd1705d4b42dec681425c45d44449c6b1115649130233e9484bd4328253cb796b2c251caf85326ebd88292f2525bc770532868785ca8a0d6a48628b7a864c4af8a94f41ac9d04b90228a508770e24dc6290f13a42882826d532444289721e5e84290f2fc2849392927a514a3a420ee1fc38875129314a305fa2e1fc428bd2421d43888121e2624d8b91462446515f17e4dc4457128a17e8b888a8260c909614b49f))))
(k 8 28 0x20a9491508512111e242559532ba21e5ea0a204388458ba2225ca4e25a4a48a89e0752f44f89d0e213a9693d04616c338e716e484a3053a5252c908ab2de4e4458b7172c589792951449d0d0bca0a4bc868c291e2ac4f8b74dc1944bd272524e438894a7a5148890d2422346b10f25e54c888534c59411ce5688d35a54c4e8bd2ba828b9292554a292910a28a8a96513e4343592d28425e4f54d156554b290d28e4dc4bd052a62f4634afa2a5045cd29272b08515150814b44b5111712144555912222a3a88b2ce4e44bd272de25a8793741c59531))))))))
(br 100
(br 131
(br 135
(k 7 21 0x10a17a1dc4e8ea27a5b96725251c71829c4f88d4f44e98610a498428aa16e278498b72e2628a10b293a11e548bd0c32445c8ba9421544b4c50b7564a3a260e20948851ecc313a50850a5a1864085b8ee1fc2849309d8b71a4a907b14e18c474b72564e44692d1f429d710b726c2525097a1864e45493d0c629c4d8bd12e1dc911391474b45e90d1224dca592b23a38c9f25413e274314732143897e16746ce7)
(br 153
(br 186
(k 7 30 0x1651832ca59cb997d29697ac2554c78e72d660452cb39652c65c4b598f5045052b1135643e96f28e0e746d4d17128e504b9a6e11e6192716515230250a1a236a888d84fa2e4aca0a7225a21a5094b16e25ab296b38c25a5097213d66cb297319e30c4349f1728c88d8488594f41ad4b28e2e42447917e434af)
(br 176
(k 8 25 0x29a4f4aa9c727e53ca19472722341c5810f630c739512e617e2144eca198d0925f4b996d4bc5645512d59c2846117225ab88af12f07339ca9167434254bd4a44b4c396f28e5ccb196d2b24f473a8222e9589e8e746c4f48692d25ea589eaca252252969872962bcb18b489692a61c5c95917e52d850952f469d732fa5b42549689d17254565096a5ea189d96560452c9da2e13b5553d0e4aca50cc093d1945b5471736551308f2fe1d48b8cf04eaca33cbe9170ea46d67172336e090d15165519)
(k 8 24 0x2ca46c27c3a92f095214910954343c811e4da7627c7392d5544342104a90a1a84890d25a2dc5d0971242445110d1844a4c50912725e84784d92d0f25b45e8916c48108f252226a889da1a5649789d97ea686788f0fe45c408b713615cc288513e5b421a9d92f24c5e8a89ce464a90c52e41ce44d4113e45cd889125a5644e4412bc4345c9192722449693a0c630a52cb29132361854d25a12a1a88d07a12a2747518d6442289490a25ab388698a5089693b19e39c9791925645caa9671416053d)))
(br 95
(k 5 10 0x2bc5a45b1134b4156b48810852744d84e91a15638a7624c5ec7f)
(br 72
(br 180
(k 6 21 0x8e9172b20ca14239c5589b13a644ac9172553b12612a274a89272362e4b794744c5e88d8f252c15629c9f965254628b94f4204212e20b0a7a8d95525a5c4499472b24bd5d141434254e3)
(k 8 28 0x2b22aca1af6276938635414dc2acb28e728e50d3f13a2ba5c889ade0ab30c2f8979651569d8b93265bc9f9673228e8b782ad2b25e2e51d13a4dc89aa22768688e93b0ba9554ec5ea1a45c49a72276474898f224e23a9d893a5a23a358968f27184a8bd11a1343493f0ea29c5789319e1942a90d0f24e47383d13a5744289cace8d815689a5a2749b93921a50ca8897a4e2ca4e51b28e38d4b1131614bc9b91d28e43425c388af0ca33c5384086192a47a768c8a588318615544d2d2ca50c71a7a16b2769382f4428f61a42ba36156af96311b2ea61cbd95d2c65ccb792713a18c5093933c1ecaf12727c12aa0a6e28249850ab239c142b0a5e2b227a9ba2e05cc9523cab3064ac2796314e1fc3491725e33cac89f062a765487715e24d1d1170950954ed1d4345948989b86192a62d3b0c31d430d0d15e8c84787b23a4dc790ba94246c8b93d38d9f))
(br 56
(k 7 19 0x1c64ed7b22625c508a92361ac0e316c8d86b1025488313e24c468971ec39c3f8f22762ac9f83d23644c3e83712e2e43905592a44c3c88111a0770fe3d94225c4917b0732549d8b90c630c8983f98a2344b8934ac0fe4a8c509538c898631721d42848d0ca25c2a89e09d8f620c3289f09d8b61d48b8ab50c39d5b0a166416ce35ecc191b63463541)
(k 8 33 0x2842c2aa8c54a40aa942e0a768e850a961e47193d11d1614f4898811845441946291d5844a90d1555e42c85453b16e27c738c308150c44d1727e57417a898c20c2b1840a8e4342553909ea265444f97310d5952f11325eadaf6169474e30812f60a42ca4e276534ae94f2b68c8408620f625441113634ac84a813b2a59d254249592ba1844294f0965f45c8aaa4e33c5586193b25e084255595a42f64aa1a3d83d84a4978670d2bda760f4968a91065384a8ea1674b4e305392a214719131ac26cbd28449c8691922e38d4b16c4a4544aa91921a474209595ec9382e9421424e5b1119634a58e3644674a392f22e33a949130ca2e44d9632d6958226bd902226478e321a2769499108159cac98d5c4204614a10aa2522d84121a474164b088d8509612ce9d9471ce27c6192f0a14a4491c6434950652e4154c55044ac58ca1a7a19c4a831ace13c3c94712617a9795911b25eb988f31a38c7f))))))
(br 91
(br 141
(br 144
(k 7 18 0x3195d19e5082e95224c868790a92342848f14e274474869362542844d87308244c4997d2e252c3a9192623e84293d1a41749d82845d09225c498b391a33c4509b274ba8a70451f4124730af0732845387d3143150d262a28a7857a7a1ccb093121a5154d)
(k 8 27 0x412260851640d25097a2822847d0821c4278398973141241293f2bc45cab0bd23c53842926a28899390e624ca190d14e1a425cc515445824d2f10d2e22151323412e5e94112626c5148d4f42844788b11ad8818417a9794222cca8cc91aa2b1a1d4156a79372c64348983107d10638c4690d1049516504288f0dc4d9310aa14212a8a29c3a8952744bc498a784144c718a727a23ca90930492bc7908d1421d4628b091610a0fa248552c24a818a3e931126a792e12a10a3e93a2263c88992b1ac06e428494f420ca793d2bc5048f13113d32a4a87521a8c8349c62a20fa44cbd1c63064e89d95e2e6388899420e28689d8f217a9e9369984ed650954e45094511957c6bcb091954c28a9da862729b8c1a2e4ac8588992b4a45451d0c509b254468414f50f))
(br 161
(k 8 27 0x458824688997a314388a713a0551049490d1564aac21168288f0fa1e42544e8610ea17c9094509d2bc5e85d095154234c520a1f43c89d92d12a4749c90d266184a5899a0a4a497ae62988507b02083392a1e42a9069789307b12a3488993e22627499a1e276bb890ade58c44d3f12f2962f8508a293a8584e89529c4841f5132ac1e49093b2bc4ed1753c4849b86f0e2314979552a24e4989292664b4a088322622c8594511e1e424c2556125227c5791314c429861451cc498298829525a46191e25e428ab4f45fc309752721c44853f2c662cb08428ba1262744112a1546188286193a5944fa660c22f83e84fa66c38ac92d43c1c45091a2723485086918a4742b8414730fa42842a520c25e92d29e2165948e95625aa5a8a0e62a434a7a27aa9a5627e2ace3)
(br 113
(k 4 8 0x1332628990d0f22348e92d)
(br 166
(k 7 24 0x10d4bc27a8b92a514b29051174c453cbc9392a28796309f5544ecc3027449897434988792544bc5525a095434a90a91cc5784a97a0eabe83997d1364284fa7a21ea990507d11e4341f49b12e21a5083f12d43c145212d210a26c8693aa2a2609513b275212824e4988968e22f5191311774842d9392ac30a254d4a2652c6858728e5e486939061a66aa899a624f4b793f11330a5844cd0d27a8796b4a462452d0f2ce4c4829192824bd37)
(k 8 25 0x21e274a291d1414a4bc955035ac28b8b0a0a4c4b393d017a428fa2844ed9d2c20b627cc31454e5290d22264cc932ca1364843487509b2143d8338ee1143889f0f21266293707723424c4f083142548998959311dccd93925a4f48ca7e29c73026d132844cd2101b30c284731334644f89da6233a9c93a04d97a2a4b08751214dc5849d2323989508318a2844e90a1422145e883125634bc4ec27a26c2a48d12a259691af48444d9d1214c444ca113b4dc5ea5e2668791e15d2c2284898b0a8a2f4949390a150498a5e25ece89da1e604514a091d232b285098a29657955434514ab)))))
(br 141
(br 61
(k 8 32 0x1e0f238c3283d10622c5094e44c54c9d11a184258a91132e425cc791e0d23f8878e602f4455146714e3782f4950730a2484c50ea43c5caee27620c3e8b92262342686f12e2a85e8285674bc5713d24225cab13b33c25c5590a17c1f491025c208371562142eaee9d84b89d28a4f455b4e1ac8796b31e44c2b95e12119cc385712a142bb9260952f42329d91e11e5083fad62e44e89dae22c24eca1a9a2ee57897833a763a89d8c61266783c92e19e4f4ab0954cd370bd13b244578978914f412479131194255192561fc0ea8999e38d270a92ce2842549ea9620ce7)
(br 66
(k 8 29 0x558b3142898af1264643f8910c64e4478830388fa24c530f238c4d86725c24c2503ca9e4f4459a723250c499650de5dc5987f152274398ab42c43c5586f05d42c4706792e2ad870348ce4a85586f1ac1e4b989517a272598c51562e6534978ba0d6508af4dc0e24a8970ea2341ccbd1521a42852f05d26c4e89e95e2d26282e8c61e5270a6a6608a205810af50cb185592a53c9788792611d11a578f230a5348eb3a27a1214f56125e15653d7d14f5a44f4952c610f4f55d13d5344f4c294f50c4f5371455c49c89ba629d84d9422767189e85d25e5143c91d4ad170a9095244e7)
(k 7 20 0x9c8ca488c512a15cc48ab091057254548ab2f4314611612ca2549305d0e6276a29d321a908c384b97a898398bd2724348988115e2265586f19e0f24984a93a38c8c955674144b284992aa684eca91c41361564a8352f4aa8b911a11a6283c92618a5488ba8a29c1d5191c6ba89092f092534578910e65d4b28a718a254a1)))
(k 8 24 0x142968968a932650c948508c361cb186728e4f412d1716659d1312d47450d372421132f50d09f27a4b52717726e49854854d1324e5e90b11a27430c9318724e2748593e29c53485a5a2e49b84aa1a4851908513e57c8b8c326e29c2747717a32825c939470668991d216464285170de574908b9a1a19459c93089aca4f4499172ba4a4b092141444d310db95f44c645051424c444d0b24e434bd06f2e66193726c19c1363384a12448812c37952254279530f6284898c30dc4182c90d2ca0fc6786f10a2545487b27420c3794e0ba29c50ae613359c418a70f65cc278b604286ecf8a1226bb8a68a6aee19c9c85b22e3b89089d102284a095120a12a4351927a9388584da2e29cb314117a49c20ca71422cc970772324a4938cf28a4348e89398a4cc4b8934fd3b))))
(br 92
(br 131
(br 109
(br 56
(k 7 18 0x4f8732264ec2449d1ce2262442995611a44c3a9652ba1144e94217e2181d49118a7183994a18c244c305286295228447b1a0fecf8558ee57c5f89f13a39c3393b24c52c4884791b1fcb985b0931dc2789d21a126274a10a939ca308b0a127c5597112213e6284fa1a59c2993913950c2184f8ea13e6188d87f28c4e96a11353449896a8e17c4b47f2a24349f92b1114f4b589ea962528d856d7347423d3b1672fd0f)
(k 8 25 0x1264b42843098a24424d151434441dc5085b2043a849855a262a47f0508fe124878771228d833c97862a5227c4a52716c8d88986645cc18bf1ce13ea5850d7b5c41144a45b12d4545f8e72a445ca51472528784796f24e2ea4f9650932265283c93a2e6a5839d8d46c44449272a6839ca118c27ce30e30c6444bb94e09d16c879863d888838d2d256222898b60fe14c71a9614ab288897e17e9d8a58551dc14e5a83ba2223c2d57b0faaf82c8352ca234888760ee24c1a847092314a2862a225949d93f1522744107911a5ec3a89d152294a2b1a0fe0dc6104b45b204a593b0fa124468615a4236499ce3385593f03e1e427d0f06e18ca58ad8ee14b1dcad9632860f24f90219c16a3b93f0c2af8408ca28656c470770be2d85093a13e7383194e0ee18c9c85d22a4348d8a113d1d4a189f2c62ac7392213f50c9e9390f22449785ed772044e8c30ee13f12d5b14727c2b6b9896abeb190f23ca3))
(br 95
(k 7 22 0x8b4b44f8e715e2de49849a822e2c88a28c6152c082d8934cc1f46708214a24c6115a2265181f5134440e2498310b22a52b2c208d222458b52664bc2048893e2742d45b1462be4fc45d3327643c931cea182f894a76534af851a5e4748789da7e2528a9472860fc738af24e07124c738af14627c408c614a2bc518e72f643cb794724e18c6789f11a5841d8661ce33c4fa9626c21ace25e4ed0d)
(br 103
(k 8 22 0x1222ca0be3da661369d9af0860ec4bd790408f66183f9261af4cc410792f2ce84f852ca14cc284930fe22c67049af2298ad1331332da2e91926e4783188e24e4ecbca7a2660f624c3f86713e66cad8b60eca58a5a7a25ec1861833282b189b086b389ea360491f42e96706a1d41d8634a108d2a48888e0e22c8650a12d42847f06604f19c9e94729a4ec0f84910252ca51790472844983da5a14c2e93e04724c4687d1220dc9483993b5155f14b26c1ecad0b5049ac68a93d048a5e45ca091b14251d450490bab2833a764789392d27651c959568983887b11e49c6198713b1e50d)
(k 8 27 0x4bc3e83914e23c44c24c3b9560fc43ca528e45c2794b14e548650ea0932acb50c60fa1d43289214658c9b83f0b6094549390ea174611171564f48891609e4882e92f0ab28ca594714e2085288e9612848d04ecab44caf11110d2448e93d1c64a4548551134b49f13b12d4bc4594b0c61249e87528e184579391222347902852f57c5cc3312f4cc244470794dc558194a316c4587b05b14d4dc23851d2f4cc9f9272de2ac7703321e0fc4695b0a316c318672be26c9d88b0f6b38e302d481142478478b25742d5150625946286511a1ec528508998ee2389495a081284ab1a127c142af92f14d4b4cd9271361ec4993319c1423b87b1262d84548f0f61c49d44c25a60d1327618c9789d2522948aa2213e23a3b83b8b229444c4a50f2c64749592629a8884887511a1e49d98a9e8204a325e18c3288d13a26c43c9107b16c4ec7715638ca714339cc3))))
(br 136
(br 81
(k 8 28 0x57c26c4092930c44c9709742c5985a94214d2d48f08f2b41fc4907f31417e4f8811f418c12b1543caee4bc478a113f30c772c650c33926136538a19ce07d0f22b4619651421245a9474ac4791335c12735d2b27e42ca38e7186074154b504a1025285107f1245684091e284ab0499ae4c4a18c316626c478a157407f08a1ed2b35c5290b29629c7389b09227c7507d21657c538e70ea1ec9d0c5262061862b8a5a2ac2e91d24e1d44089d25e18627485a2a39c910e738c314b889346c24e3b9390be11c4ac7f27a25a4ac4f92714252d0f28603124d1b11b13d43cb19392ca4545990524435c4f94321eaf8409274fc49c6702796a1f43d94e2922488d91e13d5d4a09512724fc9698729629c128492ca2a624cb518a0c46187b25227c93a5e12f2444f84f8f2ae85a91b0f252c9f92713e126338b291e5742488a20a1d449c9f16a24c9d09f1267389693125e4ac5240ea479025389f42cdb)
(br 61
(br 64
(k 6 18 0xab2262a92f0ae1ac2283e97e29c4150f07d0b66d8b31422b48e8468ad1424547905f13e1e45987d0ee2843591d06e52965)
(k 8 33 0x44c45c8591638c7f2761d46d86b0424688f02214449831a6d8fe5784999e1263887706d8fe4f81ce468fe27c3895615a38c2e92e2cc164a10288b3414454978db1152843c85392e5342345d11e27c678fe6143889214215a1ac5789f1661886e105050a923f98513e25c2a892628478fa0aa30c6b88b1422cc5791d2ca1e46d8aea0a4bc6286292d171414988551052b43593d0f24bc2e8aaaba2c86283a0db52c02a2a2bac2833c6baea52cb88150921f4aa8c520a42c9b89c9ce24c752441e45987118a5284988f0aa2280e72441d36c3587d2aa20a2289306330c5293a1221b6828490db20a5249d95e1544b86190b29c12b414db27428445882892c28e316614d1dc9493e1431265d496aaa1243e89593e4a48e8db15e38cbf06f0d613c9681e49325262ca38770be1ac3f8e32fc598752950f))
(br 86
(k 7 18 0x6192246c498a18bf12b42c7191b1fc22aa1a5e35c478389554f433c7515618b4ac938572524bcd08af44c50ca50c311a39c8d89711e2443a8d71c624d0f00a9222d4228752741ae9e8e30b544ca58a488e1aea1835d3d1363185a88a19e3a8a695f15e4dc9c9492dac6895a1e0a750c4b97e0f22c8ba256256b88810816145795f17b5249d90f17e11505)
(br 56
(k 8 26 0x3146345923a2749685522a0aaae93d15d22a314358ea488628b313e5286182355d0ea48a5e31a40827c8111b5c49c9bd23a23cc699930a4bc468a12ca10226c7518a1645d05907f574790931161165597e1142844ac298410ba4f41dcd70cf27c5f8bb92e12e2fca52043c836c5d2441e42791e26c22c4f83912226c559864e44e96a02a8a62ccdb28e4dca190b256594978d70db15624d1511530a3c85589f52c2344989b10233836c9f0f29e8489860fe1f4bf08b84099e1d49c93e4ec4e89b12222cb503f98624c2c87d11a2741fcbf29427c2498516a4f45292f31413e458a11140ee2a83b96a136229152863148f5ec4f424ca197e38c6186184618a4884f89fad66d8358969b61c86d89d14a8d85991e35d0f)
(k 7 23 0x810ea0ea04f1863b9025a89d07241435d0f14e141554829b62368a83b85d0fa2d49108d3140f25a8c30925c4ae85922a2345987d13a0ea2cd2f15e13e488678b613a82885a1e05b1564887f13d43c44d0536c0e4c514c16613cb510b4544f50f10f5b48288a0ba21e828598ea2d49b)))))
(br 87
(k 6 30 0x22e04588d0cc3b8911566d86b14e4fc4552726611c2326b91314e50c9fa1e25c9b846a7a29a1742286512e4dc9e8f222e35c6312939caf839cdb19c45c739261229d84787912224caf93931456a364145f89f)
(br 86
(k 8 33 0x4ac9d8a088b11a6195508990213c1999113a2348f13b1e41d440a0a0c42744111322eb8823d3b2444ac4ec959265253910f08133c48ac2102c083394611a2ac9c88291313a0c4b489792258444d9d29e5c4a988ca6e63c8e9290f645c3f96f21e292454859552e245c2ea666041c454a9a4994b35c08291d5cc8b9ae0cc2c90f15660433ca4a724986b9051331dc558a724e618408b61e42754b1c62522d42ca260cf4bc8b95528e43c959271414e482a76118bc844d4124c189511154e4548790932744697e16a2fc2c2514930ba2ce408c21025583089a0c45288d0f21a8a48bf0f6234188710f228c8a91d21e5444898125238c470102829ae43c9d88797e13c0ae5fa2e21ea88949411529e8a305d23c4ec5188e1863386bb0244c9324e29d4309d11a2446193939c33c4982caaa47433c8f14a25e1a98108e296294790cf0cc2096728628d1b)
(br 81
(br 115
(k 4 8 0x3fa364a436d2713625c878c3)
(br 95
(k 5 21 0x4ad4925a4a4ad9730974cc4c4352c21ac86a5e49c878e322629c5354706750c5589b)
(br 150
(k 7 20 0x1520eeaf83113a5249c8a08ba4644a489ac21865758306ba26a68c8a4e6045850f2e24c4958ab12707f5248e8ab16124e478932e228e879452520d73143e8b52a409f49c508b62cc8788f1264090b0811424ac5a8911522749c94e24e71a8608e24c1f47712e26ca5)
(k 8 29 0xc300f87724c378a74bc36d4b0c525c14299a9e12e8c89595d4e447404e926b1abe29c4b85b4bc4553929651c3daca142c0857d735c42e66b8a74344ac4bd1d1394554914917320aa1a4e06da4e9796127a23c4d95f12e5cc8ca9a02663ba724987d09e1fc4b89135ca597708e126a494d23229c93947048a722cc538a90fe25c7b1272050f0a09264743d95329a52ca3895922204ab0c538c102978a90fa4ac9487512f0770fe6b89720a4f4959711334a41fc750d763c5590f24c595811668981dc5589724c1dc910ea2cc3e82ba3b9265c41384706e23c868a91226d8559ae49c53818cb50d613c3d8670fa4541fc930c226c4885512e1948146c1770f21f4b88752324c51b0de44c8692630c1b8470ce0d436d6728e49c4089d13650c2494a0820914ac898a52329791b126314534a92ce11c5583712e5c50b042c8ea5ea489792e604a190f24e1c49f))))
(br 95
(k 1 0 0x0)
(br 107
(k 6 21 0x274988772a252c4ba5e0eaa48810922d4618a73022cc5584acdb2ca50c3e87929a1743391312b1c4188811524b4a482eaaea362046194d0f26145494f2921cc498ee2d48294211e4cd39)
(k 8 28 0x9313a1dc988910615a445ca893128e49ca493e2cc3f8a706f2844d8970c54dc24c8984ba6645c3386b31e60422e509b60f6b38b9a7a0fe2a859d334ec13a3d91523a49c3588a94245c9e85d1b6594910ab1b63285094a2766045393d0a525c6d9650c61224695f15662a3613e24c4ec7712f2845589b2d41bc4cd4d0775dc26d3b0a60ee8c90b10b226a387f12d29c4e83f9262c69b9860c24cc5085086e46442c7f26e245050c316114c1bc47a362ad4312739c1669d88d13b36c9884fa9219e5082e9361428286792642c5b024c44ca1256bb96736d0f0a10f61b61bc20975141216474ba91a45433c53c3bae64ad2f16a12f1ec8789114e0d4ba95518a1545aa761d452a36185284c304159c1dc310a12628284ea720c32854911b4f411a4549e8350de154328b50ba2941c87546c3c89a39c39d430cf2762d89207307950c3f810a26454b2942286738b321e42d4b))))))))
(br 84
(br 131
(br 109
(br 72
(k 6 15 0x14628a25e4788d24e142558a2a722d84a85e1427191b0a124c2ac5089331e4bcaf89f1c42acb1a7639c28ca7)
(br 82
(k 7 20 0x4a926102968e717a25a4ec71867156524738cf13e5145f89d17a23440ac22de58c7191b2962044588d09320c678bd2922fc9da822d42ac5f87f0b5144d898b2ce1562c85aade0dc948e313a282a297b16743c5443917a1ec85)
(br 52
(k 7 23 0x11b0fa3885d12a2fe5085091e38c4f4bf89f23a168388a22742f6b08f616a1ed1711513d1c45b87b13a4289e8b516c4548d0b51614f54113b49c174628c223a504308a096a9c88a8552be52c5f89333c2844b4af94f584a487d27639d451a714249ca78b50ce4e453853106184bd)
(k 8 22 0xfa23c3fa5223439d1b06b0fe1ce4193b2265583e93a1565ec5e8510aa23c4e88d10242813a6789f29258ca18590bd10a14133d4d2922088f11a0aa308fa645451c624cb081c44f8b60aaaa91513a11e499512762c27389485192a50846ca30fe4ec9587107b5ec2851d2e22821c88d102428498679462ac4ac5111b2dc5049f1024ed8109790a455191cc2765b97111a11623c5f8968f62344f89d92629a52caf93b11a23c951cc4ed4917a8785f89304ac9328c3d8fe67cc689f07e51427d0f0420e41cc5d22e0e69d8bd31427c4a8bf11e2749d8b9a1e514358a70ab2aa504b387b126418e32862f53909f24e38c9e9432e245c9d8ab1161566288312a29c678509262f4b5))))
(br 103
(k 8 27 0x28a24e4884996a9d8499462762d4530bd2942d4bf08115649c2b89d27658d2b12d2922f449a2a2b20854bca79591425544ed6709e10a3f8508a794651cb396b4545b047146a581448f1420ec2782d12f15c228508d25bc5044fa8a46c331514dc0fe47a7a21a4dc3f88d15a21aa49150e259c1fd452fc09f1cc8f13b2fc5099b2365a82fc96a822343b891295330811452824794b0696cc16c9f0aa57c51847a360d24682d93660c0fe4792611e46c910ad1614b4731450fa51ca088d15a29e8daaa15a23c8d89f27a4b4b50690e62dc4989b08f244238a0abe5153b0a10fa5449d09b09b4eca505f2765f8959291454b4ab0558a8a5250a4e12d5849587d24e5cc99857d4528451c49ae2234a8ade2e61ec5e95517e2b43e8a160513)
(k 8 30 0x27c1ec9d89b06659c8690a4085115a28cb984593b2ac4ecaf11307b59c959932fa0cc8794d2523028682447d28424e8a94b1a44cc89a2e13e1a45596a1568d81ec914ec2b4790a706a43c3f83d9462d49d8ad10a26c8103b0912acaf09f0f61f4a52f40ab1045290a23c5085b2c243c5a823ca11a4b70b7136284aa88b11e2746104f8694b43f8ab05b1ec710af0ab4ec26aa21511ec950bd39c1362053d21a454244770c2294508791464989e82e84792a13c3c92f24c868af1172260d4bd0575fc2f52714638c27c4787b1464cc27d2f1cc4ec579730f649c97aa20fe28a398499462d4ab0579562f4479170714b4488691f423c3d8912761e4b192f0d23089d8718f607124cab03ba768b84897a22c1ecaf0fa1c64f94a6289d91715639c8d)))
(br 141
(br 109
(br 91
(k 8 25 0x28aa793312944c87867214389550aa4e43591502884f19e53c268690c20f659c83104179550e24556110f29e4a8a50209425a89090f266164358cf0fa458214831561ec3988995e106738bd4f40f24ec459062744a87d29c234aa94123c10a399432661ce9e8a50f22543d83997a518428af0d64fc978bd22a24229c8a84a4e4b290f0592943098b2ce2425046b85f0de2acb513325435ca314d10a3ea3212144ca788d38c2945093311a35c559550f646414245c949212145e8fa254718b293a29d2b)
(k 8 24 0x1ce3d8738e62341eca71262861bc5391d1ce0cd171c62744fc8ba660a339c6706f1ce9084a96a1262848113343c29c37abe1026b8738d72ac2344999e4ec17a0d2a2a7a29c21629922122b3829a261ae8c8a30af19c2bd211171c41cc931c62848f16113b484a795f08e19ca692913b1225383daa21ae678a509122e4a45187f0d65589f94f15e65c5948b08d4ecc38675042666b92f0d71cc29d3b0664a4558a30be19c5e9021ae33ca790f1222947105e9ae45d2b06714f2cc6288f0e649853cc797311711a2acd727614e5785f104a10d717a43c9092b29e57c9493b44c59414c5954d2d48b91d2522ca9e88cb020e24882ad65252604488a70f6204a313a4ec57a4e28a534e303ea421c4488908e6644508b539c85))
(br 107
(k 8 33 0xde1148c89526e15ca69391161ac9e84896a0cc28c9ea3a558390429564697125e484578428ce1a44e45bc07ca311353541133474b384aa6e0570e2a68a143c0732bc95956274c1a420ae29a508ab23a4dcb50cf2d620c8e8d2242296b2a5e5b82562a6a08821e42b90a4dc4e8330d21548e88d10643c9090209995e5b8cf4a42dc3b814c852ac509211364bc8f09e92f59490a1606f0b52dc408a32848595a16e09552c2053d0fe49c2ac915942046f19e16e978792422b51708ea1e1c4a08a311a1bc2ac234358792ce44cba99514154c8b91d2dc43c6f2144cc8102f9461e4cf05790a1568b8cf0de435210a885f214348530ce1c4478ad2525544a8fe1568585560409458cc792211e278332162262e835a961842269794219c1065096e2168784f57333a604b88611e4bd04292a5343887908d28ce7)
(br 135
(k 6 25 0x14e2048f2564e49487d2962265089b177314c3862a6e10a528912ce0f28b8710428932dc4d85f0e259c8e94625245d610d611e4a89d88f4847388d)
(br 144
(k 5 18 0xaf3022947722e22eb38470ce534568690de2044681a89b99e1bc9f88309e19d3b08f2dc538e7)
(br 56
(k 7 23 0x5d1dcb292716e274b887d3021ac5594b07f18a1e4c08ab284b389985b9261fcb389b44c1f4998c524e26d3b09304c2144d88110613c3f94a0e61f45592a0e6284b99452662044d8b728c1f4214a50ba5c44a9221662b4418951365a8e7)
(br 103
(k 7 22 0x9789b8ad36a58cc398f2caa286b24e2845984ac48a4e898671412c22b4b700951357c9b9871161bcc793b0f22cc4089b0fe2453307325e4cd1708f26e19c3b8b708213c4684295a1e41fd4108f1acb28b34f41f44d94a13b2b42448f16e2945996a28a24e5086b10219c529612324f45689b11e2cc4994614d67caf90d15f4cc8c96127210a9491d1260aaaa9b127645d81)
(k 8 27 0x45ca682448f07b2144e88126619c6b09b42c5b817a488d62cc4186711620823c4897a19c4e89e156508e709b24c2163f95f22e2dc739711e41e4ad0a087d15a184a584790626c4ec810852941dd5117359c5cd3718f49c338a708306a4a44d8a726e5343388110d23ca12f4284791660910f25e83b8be2b49f89996e19c930531674cc4192718a17c528411731e42f56506f1ac7f4bc08511e998999421fc4d8a2ace5e8812ee2ce4886744c10b2443c97129629c4d8479422c23497a17a1dcab08f204528e715a5a84287b1224e45592a17708a58ca68a70852dcbd08f19c16e428a1102c082521dd450812d4508ad11e314bd14e17a3d9812662cc7307342c49c37ace16e3143796724c57c5f0419021844994a0664d8489ce5188d)))))))
(br 91
(br 113
(k 2 2 0x47933)
(br 109
(k 8 23 0x11e27c9c8832322e65248aaf69788c8c260419e97a825c453d212d612123c4748ba8a13d23c9f92a5544bd1521617a5145088344c578a558423d6f0a89411335848aa5e5bc9f9552564852905305711c3e8e729627e1c45b3165bc95829aa64e4274851210ec5082552910c5ec8b94e14f1ce2b90b22e41a862861f43785f11623c294712321cc4a9561562549796a07d20c509472d64f4b395513e29c4a94328c15e4a86120a5150f12113a20c3585314e2264597902bd135cd5110b2265d4b28b520a5549690f28429e8785f14a4ec9c8af0ce1ac5390b16a28c9517f45c294578aa87b1cc518a291629d611212c2a488291e2a614639a320854cc9086111627c538a316a9e8909412ad4d)
(br 107
(br 133
(k 7 20 0x10a10a90a9a4f42151714f0e62a84f5453168789e92a22e28690ade2868a88b9652aa11e9eafa11523cbd09d22a8c88b91354c4f51d17125e9588a9412565585cd2f2b252c4a94f1569b8558a68a20b42145d07311e908b28398ad2849ea2e2664bc9b9535044dc6917a5a8a094d1374bc8c93d23a20d6b)
(k 8 33 0x9e83893d25a5cc5e9494cc5a8479424642b82844fd2d584be9731332f4a99194bc33ca309c87945c9e83b0ae5ac51a1e25e23a95aa2292a6838a1a0e611e8ca8212a23a519562da13c51422d612fa33d2b22e2bc73895a8243d210969734bca998104aa864e4a28bd0aa9593d4a42665053925e45ca994d0869b8b0847ae65dcd596733a63cc095d2a211e9e83b14515c519532e22bca392121a27e5ecc798b2ce2bca19470391455055f1414841059b0d22e6a98a9a7aa6899a2e2861269793a61c50d550a6a66a58b095615e2f52913f2524cd0f10f06e28c508b527a28290a5a1534bd1909d4ad13))
(k 8 30 0x388770821bc8b90f2560c4731462b44f84794214230827c498e623c3b8760e6418398930ee29c3888f15c5589d2d602c83590a29c4f89315a5e8e627438a9a22c23c8d097a822b41ac71256554a188308f08a508478bd11623441a7a142a585eb021065a87921e348a684293a0c4469192d61cc4784e8c222c51814d44d4125e10a3789f05a5192d06a45c9d88f1425e850d41142858428e243c7d0308711375052f27a17a8283e99d126958a710617a5194310543d3904bc8f4ec9688b146414958a14844a828639906434358773125849b87b13e1844689513a1c4a506113f504af))))
(br 86
(br 113
(k 1 1 0x121)
(br 115
(k 2 3 0x24c8788d)
(br 95
(k 5 15 0x25e0851ec3486f22aa185530208ea083b08342c4eccf0ee4689d)
(br 78
(k 5 14 0x53429242889a0a5148a81989087b16c2a8a4a0a4649ba5e4accf286254878af)
(k 8 28 0xa314902ba2650c8b8a0a4e22e9b897ad6828452840d20ba8294228c9393d2325448f2e21025249e9190c245d611370d22c8790aa2141dc4bd3721e49c6451710211e429221375cc23c855342389b8938ba1e4308a992f0d2244184a11294544bc9524c5248a85b0f21bca68b51212148135c0de525332aa52c9b8953726acce98f1225c443c8ba1646824d2f31e6d44f4a29532f49ba562321ae24c959374cc9394b28645c38a72030a668b91d24e534509212825784749320a53494b022826142a95d12f5d48796128a24e4dca29292261e453a8628aa683788f10a584a683129e1e4814ec266484be9290b545d4d30e2a6af93714f266a291923a27251573159296242664a5a4ea48899172424a50522a11308f12615d732724744cd3d19b1cc2f51912128aa48b60ceaf8409452be9d86b9730ae49caf96a26628c5994752c35c1f26e9789d92f4accf)))))
(br 81
(k 8 25 0x2f48121a46419ca51224e44d87307d4acbb850956122139594a094d102a888c8ab0824f44d88109127cbd242151226525532861226d9214bc2ac4787325e968670205674b529017a3790d296a78cf2e69783b0cf23c0b8a584e11c4684a8c52e623cab2852714303e91a184418731365090d27217c9682845f2acd702be9c8e654c408c192b27a97897a2614c1e48f12b53c4ac7f2326b8910de49824d390f651c1c49f242204508bd2568785f94742c27ca38505330e24849485448149c4981697e1ccbb88ca5635d2f0d72ac4b50f1474742050b1dc12b1ecbd0732144a89124e0fc3b84090b0ee51c6f11a35c4d93921e434a709992149ce70a71ce2fce3)
(k 8 20 0x18f28e9987b12650c4888c8710bd2443088513d2042987d0cf2345082d936136498fe0fe3b95f27627631407c5315f2e66787d0a713e8c8679ae05b0aa2541f9295848d1172324984f9361265084f8ee2588b94d0f627c0bab0871242679291422663b867a760de488465610ee5441a9171424a49397a1f415c284489215ccaf86f18727c829362761ae4649da66244c387d2ce56c539932c66d84cd5120a284308952741b6b283b97a5244a9932e64145a8c542c276b0a86ce84eca728e1bc338c511724c4d9662762f537))))))
(br 80
(br 136
(br 103
(br 137
(k 7 19 0x12225a08abdb3614a46c3d82b88a214478fe09693a11c9591b574228ea17413a13a2159b14abd90231a244970fa09d414074408b70b25294f0429022e87d1241861f4850c21e44883a89e5189587f1464ec96891236d884c5a52a25b49392903a5548389b15ab485287f10215a4797a09d4ac8b9552764c4214338b72569696a29a4fc5852d13e49c4794132a4a425d2b11b5b44ac9d18b2b521)
(k 8 29 0x4ec909062dc3d90510a0ccac8192b628d6124e0941e87d0c22443c89389594b15c9f89f07e28c3392f30c4ac9303e94b25a2d44d8828b6958a4840a0a45496a5e09e28d5d14b5a44ac912b22562c84152b1862baa596d29a45d212740ad4152b0e21214ac5d0570744e84189e5a41d4429461221d8528fe1060c642a921f43b8829162564086193e256499172ac2143c9312824848f0b997b4ac498bbaaa4c4455372be2949085720e11c7389f22e49c619694a428c2be20457cbd2ea5187f454ad93b29a0c65a93703fa5e1d49d94d2ca2d4930afa9e4fca593715a274228694842b85a96f2e649c9d93f26e136499152ca8e818ca31221f44585926e1043b90a1262d4a794a0a3204ae8690ae4a49d9370b24755546c0d25b4949491062944ea4213c518e720a51cb30831461d43d840a0a1ae4287d02f9462084e96e1263b83ea0e1022b8288771265542e87513a45c4f95611b104b311e4a4db))
(br 109
(br 113
(k 5 15 0xfe28c1d43d92253447848a7613a1a84513b314314c316e2f62448515e262898a697518a44d21)
(br 131
(k 8 23 0x14d13a12b58427d2705594d614b7a5a4a8a8afa0c35bc9d92f1465844ed8513e17c3f88a13e49c5389325e1cc3f8c19550e6274c6a5a44c9f92b21e4ec62a5230a5359912735a45caf95b2c643c4894b12b544be9752764bc1352d1642144ac4792a63422a821862754909111e5e8aa92b09529c4b88f0d213e4ad0f0248e63f8aa89d1143a90209d9174b4a892b29ab09491262145389117a2dc6196a1594b4bb98f29e4ac2ad6125e12a9d8b7afa2762287913b2d51d)
(br 71
(k 4 11 0x5146c8b9b72b667c1cd6f12630cc390f)
(br 59
(k 8 28 0x4a49520a4ac1e8c511a43c488f64b43a81ed132764e8828a693a498a08760b23983993e1225e84a8f22d41fc45c8312e56c9484526222e8992d0491ec20d050fa24c3a8792041ccab29215644c2188d8f64144e87525225e9d839a3a43c4ed4b22e4b45cca9a924281eca493b20c9785d0ea1fc5a86f1022f4ad8ab12f28217c9318c52c2d52b09490a939861025eca58978e629c4bd270de0e6084bd04527460d1d1ce256858938d717c2f491095895a8224824a5e4c43a89325a3d83082da5657c8d94b2b224c9692913a5589392b30ca312b12b20c4ac94a76256968a9a1623a9788794b03e51839a922a24e851b3e2de9888da2e13c4f8af12116a1f51309097b21e2489d29654c8d13b30cb7)
(br 149
(k 8 29 0x16e1f404918cb70b22ac2b92a0c65a83d9020e61d83d87d0c64188d84183a4846905b8822d46b05705b28d270b70f620c4f0a71462d45d02496e1ec3144116a1f46f0d70e62d47109517c4982493e67446c559291ae8b8970a718335ca789f10f2dc274b510f0a32d51b08316a28c5e92e0249464a84a93a3e81ecd731427e519560f61ae2f86f1cc2f062a1e2365a94309f30c484a707b35c1ec93097186518ab02c1ec8d85b2421465589d16a29c0bc97244414519290e220c4691702f24c4f8a70ea2364b8398d220a3e8399020ae5a8469563f849c6b87d27645c3984513a4144912e1ae408c325218c85)
(br 167
(k 8 30 0x4681a4b29550571d4409ae3d8bd09524c27850c498f66289d0be0f6578579ce0812869393b2ac48471017c4149c9f0812d435c7384517a2042797713a42ca3010c2cad23d86f3326149d92d0ba5241ec850852045e89f15620c3f87509f0b218c0e86911a2044ea425d462827c8513a164910a313e274b529c4b80922090658c3787309e1145e85e96a1063e88d8c62bc254a312927c1cc8d0411464e85951b25e2bc4f9292aa4748787613146c9097b23a4ecab12e4b4b70631412dc2547107f06328c3796a24439c9313e0fa5e84e91b22e2f4b99491534bc8791d2423d93b07312225c46cd731414e4a95612a0a18836945986f2e625c7b15627c5399927e249a92764bc6a46121e2f4628aa8b22041e47d0690b643ccc92f2741e9214a42f09096e10a938aa96a2f513)
(k 8 28 0x3222089f2b644c5a9592a24bc1056520a4ecba80753124227cb6a9a04aaba9895b25e25c90a825244ec8b92f292c28584978a722e20a5214e35d2d04b49888244c1cd6f13eb09531ec1ec8d8ab2824fc5a87311a9388da3a276878594988bd2924848792d584c2b522625b4559612b642cba825a429a517a43c4896d12a414899651056345a89f1ceb08b0a62208971744a44890b2ea6642c8e21131654bc1ce41441484cc889aba32a5e8a991b42c15d5b165525610e243c4bae614b2369891316a5cc9d85913b6149691d09d49c878792921c555)))))))
(br 107
(br 133
(k 7 22 0x2de14f0b74ac44d5911eb78b7b264c4ab0b7a564c56312b5f433897042a424082f4814bc2f47f0f20c345496a6e25a4acaf92f0c65a864d2b1134b49baa612e4dcaa8629564c4a1a3614344cb795129a53c8e91b26ec38234a1ab254d0f)
(br 71
(k 5 14 0x1550ad4144a8c52ca4b45aa2646c878cda6e5244b89b)
(br 141
(k 7 19 0x59a6e25c41a5e2b4bd0b728c1750bc9526e5585e96a1568e85b96b30a1145e89b0dea685a4b707a22c4d89731a2ad2911511a2ac899020492ba5d52f45c3f90f1312867385cc958ab1365b88ba5e4dc8e85d16a39c5995b22620521)
(br 137
(k 6 19 0xab4fcb69752ba5a44c41fd2b58c4b895a422c2b78979172ba244389532422b94d0909562de408ee2a69681dd530ab60c2b97f28645c978bd49c41479161256948414978e60544b85d2b430cb5)
(k 8 31 0x415210bd8b711616c229770d215c338bd0f62d43790f26e2482481cc494a4ae95102f2ac3c8248aaa6e2522ad3f292c196516a618519210de43c9b8fa1560bc930731565ad4f0909861dc5189b0de1e4948b50a32dd470ab1861371ccb28911bd5845bcab28e186d38b7b222d58329e186146559375ac6310529250d170ab087aa2c193754c0e2a98fe25d2b17309330c3b93f3866bc519173360ccaf88312b4a44ba5e0348e62ee6192f12120457ca302f946a985b96a22e3f8974ad63039af61632e6979af14661cb583d9561564b45a8bd57ca396f16345c9489ba1e29ea98974ad5b1490ce121146244a18458be5944695629c3c82f0ae2d4a787d0771362d45e83b8f62055312e1fc33a562928b8e725e4a527)))))
(br 97
(br 115
(k 1 1 0x107)
(br 193
(br 90
(k 5 14 0xbd0a389d4aca328617cb788b0ce41c1bd3707724c5b89b)
(br 46
(k 6 23 0x15320e03f1469383ba960eebd93f1215bc2785f20e1152b0852bc4851308542c28c470811c44dd0f04917b41c5189110b29c1ec472c6256878710deb08408ce2924542295a26c29ce3)
(k 8 30 0x20a5653714e554ae9470ad2745a44e92a524b596304756c2dd4b09ba1e26e5645394b50d6126210716e39a5e15a43d910bdac2518878a18852b553051a0e51ca49310be4dc1e8452964544290225e2c283aca092214838ee26c29c48456d2927e0945683d0c249c3883da6e39965043c388e658d2725e634cf96f28e1149baa62420d8bd87318a1dc518ad22a0d64a89b126214229912ca5b8594468920f62dca38c6292378830a341c594350732144841b22a4ea5608513a5383ba6e26d0b04713a1dc828bd10a5cc40a260f62a61ac4aa4e28c388a727e5bc49c3f0832741cc4f06351c4dd0b13641c898af244294b285392a7184ac2c8de2bc4a84f2de17ca3851a0e092898710361225384ad4734e0de1dd274841843884f0be41c8995a42cab)))
(br 206
(k 8 29 0x839272545e9512fa9d92114627e5043896d2ca58d4d2920c6a185a95a20e8e93109d92a5ccb59431025b45e9991436149b93f0e66445692118a948146a1a0e1791500ba9088312a5943995d49c7714d50c8a8a72924c4b08b72c628d050a492941c9696522a2b450c630b52741cd271155f4525054bc4849790526c0ee3d93714e5245194316e0ee97a9609b2d45396518a2549682555941c52cb09492ea2444f95d2ca29c9fa0a14e94a1e11e25e9b85a95a26e4889d14e858518c50938815a4bd92d41c8289d95a24450d150a70bc5289d2ac15c2482b88a93a51c4714e0f63180b02f0ee3989b2ca2424f89489b1e420cb505b92a838838ba25241c4d9461465e84e8ae8de48841cb52040491ed210e22048a8a50e658c4e8910de42c41c2f14e5588a87314a2d4ad4ac2829d955262524b2890a9a314e3)
(k 8 26 0x44c2ee8989130a25889af62c24d8732d617b12d0711363c44c9d29258c5853b0899076dd7d0a688f5850b04b0bd9213525fc4b4a44e8834bc24e2589da0e2c2b59632165583b89b27e4bc8e8af16e29ca488e95aa996f02b53b20e1ac51ac24a44ed6b2a642d0f02080f60ba864545e8ad6dc38ac2276478bba4e1dc2b50b05ea765a82593625e5b8a18a68968385692754d3710714712ce30bd09798a9690f2ea1568994d07716d42c89a4229a41d2709517a53498aba1490b519c96a765651d0b6a9a718a693120eb28a692d226234ae9492622765a94b5541dc5b895286124878bd0f65286542c98525a4a852c2392a564c296d5544683d10a14e4f8bd14a9488e8d2a9a61452d552da5682ad430bd18541d292ea1dd150911025b4a092917a45471936b492b))))
(br 78
(k 1 0 0x0)
(br 113
(k 3 6 0x4c45183d2d210a3f921)
(br 81
(k 7 20 0x418930534771f422a4ac7d25447820d530fa0fa108ad28e41c7913611b1f48382d2c211c4988a314bd0490ee2ac24d0b20e4749089714e4883c8a709641c4b92705a23c2f84523a51cb092112a1c4b50b72145243192912642c4888520e468e7)
(br 89
(k 4 9 0x2542544112e2d49b89b11313c35905)
(br 71
(k 5 25 0x15627c9109245c9885f236064858450b24a45b88d15e24c40a261a490827c4911a3984aa9a20c454ad)
(br 64
(k 5 18 0x7322a4143b9071063d91325a0795d49694a0f61e8398b60644987507f2b45a89b)
(br 86
(k 5 18 0xc292f1361042691b0320d42d9372fa2bad291508a14a3a96d1295344545d)
(br 29
(k 6 20 0xfe244a396b0ba15c93a5611b2dc419472864684293e2f44985b8bd54c4850b0bd2428985b8bd2ac2f48d96a53c4d879)
(br 94
(k 7 27 0x43cc6810b1ed0f1e43789f0d61dc730790e64184a87e10605e1847b2944ac9707b0dc08e09e3b8ae1ac4189f2441223c8730f42456102f09e1ac3c8fe19c0de4889f07318a5384ac7b2941cc670ee524b189712424c4b96a12627694a0e04a9223d83d2c620c3f8932ac1fc3988392289843d3b20e1065584109144c8587707b5a44b8b70732d45f0245150ea31441c954ac3093b23620c1751cc7b29c15c9716a1dc898ba0612dc9b)
(k 8 20 0x8d07f0772dc730ba0b42561fc730ee5285b8de2564f83d8ea45c54cb183f0ea2542e86728627d0508da4216e1515d4492545a89b93e2563388509f0f62e89ba922a63585ba0a2b88da260e646c458770ba18ca983988d1ec0e642b0a1a4be83485a2081ec7316e49827c7341c1ec9391b08d2dc2a2249552625648298d29c8391313727644caf01dc851cc3d11b1fc0c2908952941ec528af0be5648584f20a45c3fa9224cab04911b484348b511405792a17c9d8ab16e1bd5511a6642552121ed2897913214be9051264b529))))))))))))))
(br 131
(br 109
(br 148
(k 8 25 0xa184b8f60e2a08e70734b46952b1c60f24fc3e8810ea0f23d8c543c43c8f11b2dc2e82361287324e56c96a9a5f48e90d2ba1d4a392b045314ca88128c2360baa097b5ccac99125a49d551471471ec1ed4327e1469583d8fe29c544c88a52c25748687325a5bcdaa820d41fcc521410ac193f1869d8aa85852d2a25bcc7b0a5ac2ac5f1c6574398bda2643c13ca0a7610a3a895b2a2d88d8a8b0a6549d91d05e92a969130795540f4b092d10a62ad21861861862dd435a450c3194614e9f8a18c349c39d1b0e621e278aaa264ac9d0c292d6842f4e711b504aa8c4b224ed45)
(br 150
(k 7 26 0xc322e44c20851254912ba084a488129a2d20f6bd8c20d41fc7907f1144acb73320fa1cc5590a0fa5185b8b0a9a23ccc8bd28e8781028987530a5248785122e0e2258cf584498a717a2445196a1862d45194d2565d42c87d17a2ac3989112b215450b704190243c4a95924e184c68911c43c9450f65284745d0e20eea09812be534e30732822148b8691222d4c5)
(br 147
(k 6 17 0x2aa15660c5341c4ab20d4118324420cbd00230c504690a35641c4e3048aaa5a50d0950d44aca18cf0ee9d84293a13a978b79432962f43a99530a1a4719412b2534aa90f0a32d549)
(br 135
(k 5 23 0xfa418bba9a9dae625ccd96f1264fcc48692be5644ad492261fc4f87b1c630c51947)
(k 8 28 0x12616c1c5552b28e8528c351452d872de1fccc8388be93b5445b95f2962752b1af14e4783ea262c25e82dd452362344bd4d2d223a2d94f4fc50ca59630fe6641c55d1452045e88f29a38c1c4a195d0b66350d2b208f6345853f4bc46cc28935a41568d8bd5bd4107118528a1d45e8510d250c1d48f2b213d3b0558e21cc4f95925e51c9d8bd28a958a2a2e2749118329a2e689897a3a3d82153b28a274ce87f11e5eca794b1174bca693f0f6a4863cb392b4ecbd93f33238c8696f08da76b299517a33caf94b0ea51c1144292b18a5bc499890f6a28a29695245ec9f94b2825452f0852563143a8950e22451304ed635144892b45c46c276505732ca5251d22eaa88d91713e44c498bd1c65a8898505450b644d3b2de2e6bd89f9865254d17405147d5951b322584a58bd1225749789d4ac258c32b253ca38b1a92534a3)))))
(br 103
(k 8 25 0x5d6145e822ab092b2e6504a8a5e2763595f11528a504a892b4a4504949460c64cd3713749c812b2276ae88a85196551cac94925a56ca693b15917b1e51711553c11c4094f2ba4ad29274454252a294d2920ce8b87f28256d2f24e1225195f26e47820c136279271225241ec7911e1364ea5e0f249c634ccaa819ab610c4ccc312f18695893a6e1ac570e7252b789595625225e06328c8528a22aa091716a10652894aaa2523ea661063589488e1e4ac9371568681862457b2c64ad2f47428c146a5a5645c9b93b2528d808a2d8850ce1fc5190216a168a58ea16428c6187923c514948a09361d43d081294514478c22de25640a361f41649109f102244ab14d276594a095924e102ce92914f13e4ec515655744916114d2c22d48f0fa28a948a508f2b4ce97a0b088aa285944f45430cb50fa24413d9927513)
(br 97
(br 137
(k 7 25 0x25a16a1ec4289d0ea27c813062444fca2a5e51c4bd1516125e51d5d12f28a9588a95612a938e31511691595745196f2be56c9392b266214a692f0954b4c0af65142551515d6f423c879023064549f19d664c8a523321614fd4d25629a559ad2ba38cdd89d8ab63d4116f21e26c5a84a54d28a478ab0c2244bd)
(br 113
(k 4 11 0xb710a969290e24a8ad29a584a4945)
(br 149
(k 5 16 0x409465d4ac8710490cc475371065bc26e8aa6616a9385b9292741dc911592ea8786953f14e55945)
(br 147
(k 8 30 0x86886a5e22c2b94927e19c4dc4f8630e6434dd92f0ce5242d93f30610d50c4894927e19ca756443d670952bc6843313b4cc5549b8ee25ecc8b9afa3061dd6f0029730464bc8a91d0ce4784a85e1dc11e4aaaab585583d93b254be89d0774dc5796708e2b441053ae616c3398358c4a4a694109117a5048ab3a29c188a1b060e2ba84795666459d7d0ee2dea490625e4d82b2a08a72ca6449522a12a8e98325e5f4bf97933217a6049da5225ea489f90a13a4a45e98359c6b17728c16766d2914d4dc4b57512d292c889da3a4bd5b)
(k 8 26 0x43411c2d93b3965f4568ab1ce57cb585196918aacaf64dc87a522b2594b39475d414694a8a5245ed1508a93b1594b58d28e5252f12d27e2445a949352634b99372ea27e9799b56c534978c196722a5842a29798321e59caa99113e4dc950a339c4bcad1473064dc8107706227cbd4a41595552915a56cb294d1222525ea762c2ba9491292ce25230abf94d4bcd888aaea4dd0d4cc2aa59cb28b530a63cd88852ea56c738911294fca192a544a4ade13308d4dca295145460cbb94718a514aa8e72ba57cad93b26e948ab2dea082f54126e4343c97d2de544455452be59ca693b58c57c4dc953062861735d4b388d2c64a9691695142555b0cebd84a8f256423c229462c68689da7e07b4bd4902892a4a49fa1e5bd1d)))))
(br 78
(k 1 0 0x0)
(br 81
(k 6 30 0x739592265543f82d0a251d2925e4ac3887916a1d4ae8910914349689310a49c8e8558e62524694911e2047189b)
(k 8 24 0x694748690f12d45d3b0d3a2e5648e92d5144dd5f07324e9589d89322e4751b13b38c4cca296f1c66651309512b44c3f98328e5647189323a55816e16d7327e27c5589224c16c228ba2869b84cca50b643c1e5452823884284233aaca522c22361fd1328e524968125130b65249696e0f64088992d2822449524e2924559d0632769b852c491452922b92713e24ca0929434244185534b0a52d2965322504d890d56422a2042188312658c4d94516a245610488a558494a1a252c88b0a6e49d2f0a50f2254488b096a1685a87910203a2484312644cac83e92aba844c9112616e3095611b1ce17cae8ae24c489411025249b9591565689b8a280eeb099544c1d2b2348431360d4244b515624c2f91e256504a68a2a5208144d2d24e24e5852f1271134a49793723c4a43512b2b486b1221a1434bc3c9130c2a292d314bd))))))
(br 141
(br 109
(br 113
(k 5 13 0x314528cd90a2d43c87514d20433a948d228a2954311a25253d1d1221222953b)
(br 134
(k 7 24 0x254970ee274388b50ea2aca188524e2628b9552a22624bd4d0c6a8a58ca995d2ce52ca6ae625e8e83d94a2e64bd211212bc29a4c44692f2caa788e8ee45caa90f2dc4783b88b94d2dc2dd7312e15ea0a660ee0852dc99a8269c8b84f11e10a488a794e59c5e89710249d3b)
(br 149
(k 8 23 0x114514b710a274af8b692f4845388d2ee594998b28bd12a4ccdd8ceb1a6c41156116d5d453817921314214b6ac62e633cb51215754112908322625c49963594bb839a4254c710a28b52dd31042aca938c68a28c514308ab28bd07317a5aa822e6948a0a6625c49828ab9965624624851635d41a8712621d47d28c0710cf2d565262e895d34e262af92714154ca29a50f2275551450a18f65e93345c27e25c379ae29cc79532ee45c9794f24e58d1d16333e1c49093f252634d89891296746155d0952be5745287b554474791552ba9888eac22744cd1712943d81)
(br 59
(k 8 33 0xf613113154c83226b781ccb70471ec988fa2269985bd1323c514a7889a428781d8c793353c630a28b2842a8aa78fa20cae94610f4844a96528a54c518cf4746047397323a5049d93355405aa820851f4528bd16a174c88c5514ae95512f5d5732ca6054f0915b4258af14149cdd828cbb92716e33d4f37a69c5a9792da59487b460a35048796f16a42c8e99325e218b2ac20bd20d3b0a9a822e6b68951222f47330629e474909532826ed330d623d8513345c2ee5145a99753caa92923a43c9993b22e39c93)
(br 71
(k 1 0 0x0)
(br 167
(k 8 32 0x5852929a1060ba4b96511a274ae85eac2342a68b286a164cc88151418a24922312aa8535414fc2ca0bcb70951ec2cc9729612ad5a6229a12929a57c1e8ab2829899914d6145e8451258109d10614d1564a9462ca48a4e0ba3a8a505f09d0f25b89314a2440bd732d42acb98a2a524289885eaca1222b93f24e12e1465aa822ba244c56745cc938b330250d7505196e49c8b9292ba13c498a58f63885e95143c0bc3e87307135c488852ea998208a2a528e85a8d70a35344989106a234e28c52620b73145a8930bc5cc750855843897517325c6791714a90821e3d8b71044689512e4cc489132bc05e5744e91d21e5b8811261c53b)
(k 7 27 0x5142f56112a262a695d2da1415944c54529a312e98822c25a5a90731d4594a51653146959d1022da2c2b2ae608259585143274515130f22622dcb50a088150c9095d24e4bc94873214ba8b28e20954c4a293b2ea664ae87124e4a42caaa0a295517439a522ac9db4e0898a3514948826c457d4125e49cce9750e22a65753164429a15f1056104159d311264cc5990f27e674b991325e45c429272ea1c4c2b2e2765bd1d)))))))
(br 107
(br 103
(k 6 20 0x2b45cd2b4bcce84bc3da26614b5a2a5545154f02090208ab995d28c4bd310976ac1469392b63cb784bcbd1e45cc52c89a2a11d290a310244c94b0245c4bd1d0a090a90937)
(k 8 24 0x17a8b9650c24fca69412549593328a2743788a8c511a4a4a682ccb0ae644c478921d41cc8107b27499a5e26c12223c9997329a4752f2b41748517328c10a4a8a094d252b48a5895a825349884a8be44cae893a865190b14b4dc44d450de3028b9560c522a42c2e8f62b47903ba822bc898a32524fc958ad26e908a58a32ea554909ce30652c3993112957452cc1a5643c9b94512b17443cb9a2612a2c8a68a6a524dc4d8452bc738a2a162820ab5054f25223c4d8691ce18c999132624dd2109f94f2ad1d09989e44cae93f4bc6048e92b2624dc97a2e16925650c9892a44c87830a8a26cbd0a9a9e266518730b2234979132742542c8ab28a13aae8bd3121a48791d594b7025e908635cc98917079226254bd0854ac1d9372dc2dce713a0de478ad102474b5))
(br 103
(k 8 25 0x958bd0a519d44c4284cd9d0ee54d152aa1132f54b0bd25e208b353c8e897a6229e9d89889e29e4cc590851ac214a28244bd2ba8a8b315d5e4aa88a8b21362153123ab28998490ae10a208498ee1ac8104704f2f4454790d6155504a3094a9ea68a7a7617a988c28a7b322f45184290214aa69555941251d0c44c51713b14a214d3a4225e4853703590a28c2264b93709e2f49b04512458c3e9552265d51508548444ca543421423a428c64dcaa87527613c458128a31e41f4bd1151a428a518852262ac4785f22e4dc458770c62488a9221641a5211745cc4087f17a594358710792144888b11e28cb5)
(br 144
(k 7 27 0xf65ac3887f09618cb188f0e64cc1d9430ce59c4b95f07745c97847a1617c51818cb593314aa093b13b1441dd5d12b60c988b9a5e0ee8591712f0b9a9e45d1d2ce44d292dc2ea2343c8450c6254b70852ac278350b717cd8882252024b992b13b2e64a5bd21a2d56113b244504488a524c2bce3)
(br 81
(k 7 27 0x22a3e84187d26c478ab05b90b2c21fc5a8a725e20c3592711e5e92a12e318ad0ab1c428a3e9260fa20c4b8ad1561fc498f612a2d456929262514b388f12e1fc49875136408e702e92642c254b73021ec9382089638c25ce71361c4568f22144e805e9784d63cbc8b313a42c5687107650c1449310a23c539222162ac5f0ab4744a48d)
(br 74
(k 7 29 0xee5e81243b989062a78e7226b485111a1614a4c49170a2504188a521a1f45782d2dc498174492aa3092b02dc7d1ce1e4bd5d4314ab06923c0495042897a23c9112931a3884a42f8770fa1c4490c23f8226339151a44587f0e61c4b513a16e4289988d10a584a18e72164dd0f0490ee23c3f8ab1261f4988b52047191d)
(k 8 30 0xba5d41843d815c22a40892644419311150f64889e1372b4790794341e52b4bc0f65683d8ee19d4b0ad09e8583b8fa1220d42447518a2083c8751025942b4179221141a8c517428a544958754bc2824a52f174a590b1024d97a0f244c7113a2d4428af11323417a256249131022144e8791ec388e311a2bc398b51363584b9ce12b0835148696726650c208ad1c63c86b14344c2587513614503b114878750965e8af0e2124528418bd1ec610389061b80d63985e8f250c899065d4288a98ea2b41cc710965a83087521a574b387121e1a49309322a5a43187329620c4d875049226998fa1131248d12b10d4bc8b92923a4289d2dc23444c610be1d43888111624c5689d0fa244ab06918a26c3088514d23a29c7922e6442f50b11622a1a4590bd59c4887b10217c558af1c62348f)))))))
(br 151
(br 91
(br 153
(k 7 23 0xb4a261f49f8850f623ca88455144e89505697512e20cc889f276b0a42292dc8a6811ac25149b18f242a7866489a8a4b4469516842caa2a2a0492f4a4a8213aa991d17322e29a9094b14151c5d54911761c4859b14b53c33d1512e2f48ea1a0d72b415c22ab097a234428ad0a5164a89210853154f11e14d1dcb0a1a3062f4b3a761ae2f49b0bd27629ab9a260ee31aa78971365445685928a4148994727529)
(br 189
(k 8 27 0x6189f2164c44689511e29a276988ee52412130c679532626c4b1a764745186197329a5fca394929635cb285150c5e9150d745c528920d22b44f8a312658c30c8f216b3850cad66c3e83153b06e61d4f05644746925a51430a529d83b0f22d44a54b15a27c5199b2c624c6b87d216178479360ee4341dd2128e1268e88f15a26ca59531ae33c8a8ae1454345a84287318a20c8f29e14d4344118711e6744a90d2f459c248c21535ccad0732be5184c5454a5130ad2e64842b86f0b64dc4154910d52c15d4307725435d4f27416d1dc7312a0ee2484685192a4e89f12d29c07344c969065e88f08f145274178b513c65443461d8d13ec286198a23c1dc8b8e613c52a5217a9f9b6042883614ac91713e63cb6a5258c89893136274674d70fa0b6a484999e1065e8a390b2a24c48e97d36e60ca497528c8a851aca27659460c7d2525cd450832d52b)
(k 8 24 0x12ab2a2a2e6644c7a524b412b18ca090517a39a920834ad1704ea8a988b2a8e1b651d0d1732924b4cf8d72d24355305e9b6cd84857f18654d3b14f12b484cda6e21a11359420c86ae618c7715a5ac858970b652c4c5212521f4c291d0ad50c30c8e90b5246d83889d25215cb0a560b544c8a9d321a1f4518a523a12b1cc56a52ce85aa5a9f80b9aba39a8a454a083a0c4b48b288a6144a91d0952d4286a2a422769b82789b23c174ce973098a26a696126e0bc958492f453c9b93b4b563)))
(br 86
(k 8 26 0x18628c2ea4ec1252b2826a4b189d8a5a0a9b94730c3f89713b17517415cb533d210cf45c5255309ba7633d1d17d2da9384157b24e5a4ac94512e52d290a599e2cc8592930e294939632a650d4f02d4cf0b5274c394f24e2943d8909866441ec73524af890a0a28aa189128247494a660ce28a67a264542a60be1ec93a8652c3b852d9f4dc286cfa16618cf1492b250ca989493a514c193f4ac33d9b02cab2114408b544c1cc9b94a11a2043993721650c90a9e1ae4cc5ed3f2565d4b38a530e2d413ccfa6e19e4b87f24d7311307b276474a08bda8a2a6b095b22a42c5cd1330c9596306352c49c5722e4a45287f12ec78a28398a2a260d28a8812f254c8b9270494a40aa0a0f4b495d2b2102565510611062288aa9e01a4543512953445d4907f1e46447514520a1e44189112e22e9b88980a528504730c4bd)
(br 155
(k 3 7 0x124a996312e1fcc3943)
(br 78
(k 7 19 0x106208971221f412a2041dc7d19e23ca3122242958518ea1a4db0d711e1ae3889116a4342b91712e33c930cf26c102524d71b64684687d0ce1eca18750d217cb085a92924e1bc4696526245cd720a26d8903d8ee33c3982f0d72348507714f36d0b09303a86b90251c8686b28c53ac22563885190a1ec13c538b61bc4192730c1dd3b)
(br 57
(k 7 26 0xaf86184f2561b6bb830ca71b6318a1a6644c3f86da1610229d4508331413c9387f21636c7511e5188d14a24c4f8628a735e52ca29612ee27c0f84f1ec12a2488f18a1ec5289f11a1c44288319c2b84a44ac770e25349685b28629c3d88330c8990b0488ee4994f12b11e6d927093946a98bd0de6b85386d8ee4ac5750b0a74748989311a23c4ac938a513e24c469130e22146761c23c9b0752523145e93128250cb09132ee4ec4da1a23a35d17)
(br 43
(k 4 5 0x1260cc4194313f03349d13)
(br 32
(k 7 19 0x5d0ce35d611261843c9270d729616c968ee20c4347d0772442564087718a2f4c792d5143f85f12b4a424caf8cf21a4a43f86f1612442f92d53c1fc9b0378772042594f0a7234868830811f41dd270c30ec1dc910a08ee5848992b1665e89b04917c3f89310d33d73)
(br 71
(k 7 30 0x26c1025199e35c0cf44c308ee5ac3386927645ccd96330a5244f89308c2f83b88610a19848426c3c9135344352913359c8296327e4ec6f0ce29cc305054d09e5445e81d12264cae95328a4ecbf9330ce12ec389f33659d1304da268b91d24258c53abe1b612e9d889936988b189f86757c4b97342c41943)
(k 8 29 0x21a1025ec8587f0e214d17a22a678fa42ca4a9e248c50d7214b084098624c21430829e6d8fa25c9f91303e9b6938922261d894a66030d6d2c2869454cca795f12e4ac630db08697a948be20c3f8428791c44a4c5040986524b285f35c1f50b1263b82e83b849c81124268792b235c44c5b0d713c4683b0c2a1a9494330c418cf0fe25c338868be24c24e868d71840b09510a2343785f0db29c4b04906b8cf2ce1acc324e53ca399b12e24c3f8a710619c812d409a14e3060b47730c8690212c1287918321a5e861074214204939290ec468670de2d49b03b93624e61a5a0e20bcc188511a29c91)))))))))
(br 71
(k 8 31 0x9d82599d1c6999530e34b4b4a922143d8a72825144a87184d87b30ca086712e35c678504b75b438d1727612a5ea2656c45d3709b19e11c4f98117a6149f95b26e94a9a4548e9270fe0d75345b4bb94731e1cc2d50b21e4ec3787b0d22dea0a42234184ab14121413f42c9d94748440a0a29aaa83aa521ae488a3a2a2428e8908a48244c30f6908830e64cc71a862420b861a2628c3ba4e12150c05948499953332204ae92923a214a495516a61a4e0cc2790b22a9b8468fe2928b85751322e0ba5a83da766783f8750e65acb48a19462dc45d45322226b090f29242c2869391714344c169614cc1a83d08a5e95a1331c64ec9b96b16742cb18db077414515292dc9f9690fe45493a621c626c6283b9860e310a5b93f08a2f49d8c54a49b96b22a4743f85f12249d0d)
(br 161
(br 113
(k 4 11 0x42a4e234488a50fe3145fc9f1ce14653917)
(br 91
(k 8 29 0x23a095474410832b4254c314620a9888293a4fc07510a23457a1e1242b4730de29c5188330c42c4688314e2c9310ad4cc4f8a298a2ac35d4f16145c86a4223a125410618bd33a1c4a98ab42c5690d45445c998c314654cb794127e5cc4ed4f36c4c45690522a6ec9f9550ad4cc4ed45095594585410410a34354f2a6898498998ad2f21c49da269492d0a30528f2948998339ae2946115a27c1042b9260c24144f8791cc1f44f86306335c5690a13b124114851ae27c998a3126a28519752c645c8593b15a294a283e8e60c24a49313e5e89da1e17a5a80d4931b61643193a07b1614ec215052744f88304293a3191d2820b211c6757b28a27c8aa5214a6148288d296454c68626185595954d2b)
(br 79
(k 1 0 0x0)
(br 87
(k 5 14 0x26e61851c458912f6114c32929384893a11530c5d09e44c7394f)
(br 115
(k 3 5 0x9385ea5236c61921)
(br 167
(k 6 28 0xf62042287511a4fcdb22a2b4a32d65dc252594e196b2a6519274acaf9330be12936c5687f2ba5bc3790d51c34873093a56164a291517a13c9f8a72162542f4472ac2b856a2643c5289312b19c8b93b)
(br 134
(k 1 1 0x147)
(br 109
(k 4 7 0x3729c15637a4e24ea386b8fe5152b)
(br 83
(k 5 10 0x2a62c64ac4ac48a1e29246885a2ab093f2523069387d)
(k 8 33 0xae1463d8830fa1e43a84516a1260c60f615a3a8832ac858691161f43c8b517c0e88992b1bc1648526e2040c69592726e13c228750f25e824d0b19c15a31a666b8518e205690f1bcbd16a17a8593310a1783791723a49c989291562444e96512a4684089d28a4a45e89089b812c2ba0a238a329a5244e87510a2041d88ea529389b96a514674b99290ce52426e43d8348422c791466b811d2721e414b5a661775bc2312720cad0bd1ac2ee95a962522f5131370908824a49b8712926b8204d728c2688302e1ad610909ae1e45186b95620d0b12a03d8ae6b89e023ac24a49b85d2ca15a8a8de0831bc7b10a255470458ab07915a4e9291026b84747b4dc41818ca311620c8505917a2046717cc30ad26649c9892d23a0c28b8a2a422564749392122e3d83d0d6254a68791174a43389590259424cb503c84f2f4908a30d61043387b2ca25449117214388fe0de1fcc5))))))))))
(k 8 22 0x9d825c82a164c5212964e86ba6e33c5e9551370d612120a2545393b42c9d2ca8b8a784ea6e0484e8c326ec488b8db0ae4fca893154c4cc30cdb4340f69090d2765580ad0f0db54c35d4b4a453d4112113e1a4a08998d709330c7709f26c145650a5a1aae86da2e54c26c3b8ab0d26a4b1a6213a26d2d0492f412427e6d90a1e419d0b12627c0926d89d5843d8a284d07a664b087113e074ae8490c22743a8d23985cd331365449894f2822e648545161604294bd4a51304ea4e216618b514a5d442d672965544851312113c8784095f15e4cca495d2aa414a0ac227639c85a2e24e5e8a491309e5745b89321643c4e90554c2945ea520b724235ca39c744ccc95d146614dc95920a5e473917514266829292769b95a0428671564a4b72de1fc4b9270e60db2dc3a89f2bd1322e28ce3)))))))
(br 72
(br 131
(br 98
(k 6 21 0x11e619330951cc3c91709e36c8993b01692a5a847ade24c4b838a3611a2f4af0c329c24c3994528c1464ec9b88d90aae8711944e44ec36d394745193325e272565174344bc8691b06545c4e53b22213e5148689229c59)
(br 94
(k 8 25 0x21a23c4b53b0754441f8530f21fc56ac621a5a4ac93d0fa8c80189217c8796f10a1ec1644ec97a1a2b4889430bc28c4783e9361868689993e43c26d3b0815bc5782548f2b421aa593b0fe43cb786918644cdb16c5bd2707733a9581793b1461fc6783f91758c47a3611e1065291115a50cb78bca2649c2052d25605e8d87d03e88f0ea2d9362264f8ae14316c4f94711e45c898c32f230e9682da8a2728c90d23620c17c9d88315a179561114ec8a850c635c4a2888a1e45c5651912b3aa4bcd49455044bd0d14146c4bc931794f537)
(k 8 26 0x13b14a18c4081a53b3061697109d24c1ec8d28a1948a85d10a28a2943b83f13b15e318e32b40f6478a227624c2896a28c2764795615a1ad2b06b13a2048685a91e4cc5289315e1dc5193e0ca28c2d89310a1dc388ea15a2742784eade0b29582b53b2b252c31a6e05d164a2a662aa2ac4296714644c328810c40c440ac22e22946b04995a8d99e2761411261a4a29064b425c850d65284191e13a67886a860e22f84e9ce1ce3f825a30c7120c4996a11e57c9f09517425c3a8631161cc678930fe10a5288f2ac50ca336c28a27497961106618511561d48b89f09f0ea45c5588123c16cb529646c8684e9465381d48f15a27c578e71264d84a90d27228c7d)))
(br 136
(br 86
(k 8 26 0x29c9b86f15e02d2f49585f13a22c5388a88b06f2ac5a8850be4dc6312626e858bb8e239d430af13d4ac1869393b27a5e85793a24c415211ce2b28595f1645e461a5e2aa7182ba2607f24e4743895617c8795f2760fe718af1464bc1649d0e624c3b8e708c1474ac898b26784bc5925c0f6614cf14e2d47392f1264851b12f2261a4468e321e474858971ce59814b2f53d4ec9584110657cc589eaaa44c458e313b4848aa2e05e8b22cc45b361a41ec619050ba4a8850c323a2a8cf0c320aaa88116a4548f09b89b87318ca984a90214d2b12146c24d2f0d0a3636e978388585370e23189b8b6958c2a420ae4148115d28649cad8a8a5ecd882057564aa9a1242858908a31264148a8e719e45c2052f05eaf81ccab1052048d8b544c0e43787f0ee2143487925624c6784ac952f415d5f22a156828a30ab44c2b13723642c2d8a30564789592e2bcd7)
(br 113
(k 4 11 0x14a2545388f16d36c3a8b32aa39c4b917)
(br 98
(k 7 21 0x5384bc954dc4bd6315351c4983998618354d270571ac4dd050931ae6d84e49e8591cd0f09f10a9081469590b1cc1c56b2421d8a98578f6b7842d3724ea18a5a2e073126104579632862cd3714e9d86b89f44c30c1245980744927c61a7a484da89d90b1b630c484d724e2623b97d14c2f5710a31c45cc7d12e478298a326e49c3987f029a2e1dcc68732946b83d95e09328c57857216294bd0db12a5385e91e2d51b)
(br 94
(br 44
(k 7 24 0xa8db02f1661843f85b254878558be1e46782b88f0f64b86f07a1664982ac378f62084d08f1541bc2494f08222a0ac298f61acca8c31742543988b92b2624288f12b4549f08f20c0e8498ee0854ecac89f12650c6d9130b620c5995e26e27c0e87710b2cca5)
(br 60
(k 5 12 0x7311e20c3e8410ee2360823b9462bc2f29e96a11eb9898a9e14623c5d)
(br 71
(k 6 20 0x44c5992f09246c6553102ba6e46cac89ba5e25e8b9131b6052828559ae22e2d450d1b1245314616a46c7708d8a616c50d0b45428c44c491349383b86f0aa20c5987b0ea4b825c7510a0745790526c4dc979052264c47d)
(br 61
(k 7 21 0x2551b4dc958a315e4ec8b8971a949c4bc9393d07d4542903ea363b88a9132762bc559275e446cbc9434e435c4f8af2721cc4e4b357445451a5a156ca825c9508e5288d93b1569881662d84aa6e1f44912b43ca889714149c9889b8ee82883)
(k 8 19 0x50c98850c8517d0bc2f8832164f44c4a193d4dcab1022623b86b8518d71044559d0a32c698a3610a4c43792f10227c5787716c352559370e62045d03ea5e21e9683aa62156408988161ac2681d24e1dd7909783b946276988fa0fe28c6b0ab20c44ca793114a2d48b9370fe408559ae31e6151b105146a18bc851b164dca18b514ab982bc4bd792542d90b13e2f2a19314f5530359024dc4c4731261bc4f828c8117427c398fa4d84b8a39061dc1d8358e612e4089da365f42bc559ae0925183b8ea1054c42146b26c046c954ec6b08117c4d90a10a2382f9ae1d45d07f0ee26c2e93b13e51c2bc4a8d667435d7904bc9ba861d41692a318975441dc1d0471356107f0db25c5789f14615cb3)))))
(k 8 26 0x147146418678e214c16c9f15e04720c7712719e2343a8e603592a4bcb996108c909b60f61024bc1dc9f36ca38af2ca1c42bc951f42722bc1f4cf2751703ea4e4e49891739c4d808cdb29c22e678e72cc4ac3d90b2862345787d4dc2a62ac4f94a67c2693722a1f48288109d254578a716427c3d95f22e33c3a8710b22264c47723c0409b61a49b9950d62a8a52743a8b324226c4a93d0fe2bc518a71ce8d81ac18c8330c850ba25c6b814e6d90225c3193b08e20c4d93713a23c1c49d8810951cc1a49d09d60cc31ce2422044782f12e0a4174a711744c1689d0851442a8478920e236c7391723635c15924244c3935c4f8811cc0e41d10623c2a82d08f1449d88b12e4a95605329c478ea22e35cb309b24c528418770b31046b89d89e13a24cdb08f1744dd2b33cb5)))))
(br 141
(br 115
(k 5 14 0x7b14336c9093f2724ec5389b2be54c35cb515a21651893)
(br 81
(k 6 24 0x7b02f36cbc8650e22343185f0712942883f03e89325c77063c7d0f69788d2f223c6f08e02f0de23cbd33c4bd210bd2b4a183e88f1064846d9560fa09b1f4628650c61245592e85849a3a35c4e8a7)
(br 86
(k 7 22 0x1371664bd450a55048584ec12aea12e23cab32a4a91904a92f544c996122e1a4ca967342205151452ceb884a885a8a4648991525e3c84a850c9511e1a44b8775044551723224ca286f214bd2aa2344bc8b98f0e22742f9790a511e9d897966214cf23a0ba1e442a4210a254239790c62343291d13a484af)
(br 56
(k 5 23 0xd70499172149388d19e5548a86f1ae11e5589d98a6d87d08222c2785d0f2254166528f626c1ec9d)
(br 94
(k 8 27 0x1dc464971332869b9272c619e1748793644c3786d83190b11e5984b86910245c4d92a16a104cf02124c0815449d92a22e43d8f0921d46288f19e50c4986b2262b86f2141cc104d70d20f4308cf1ec05718c8c8532c657c9892a20c4dc4b87d27249c8f06b1fc3789316344c6d9561372cc2394315624c2c9311060848993b25649c6283d92e33cb18772940f64dca19664343e94f0db0f4c197323226c255332a6276a085d2be11c559270ee069254af87d2ce13c628771b61788313724c1ec790b344caf)
(k 7 28 0x434a52be5cc5390b08524c2784ba2604b1190a74eca50ae42c1fd732148785f31e1f4578930850ea24c3282f31e1f4598af25cdb0f21b61ec53a722ca57c419021bc49c9d15633c4d86791e1661bc418b292611c2b87705e2868598f05921a4c51726e14e5591311e26c628792d41025389b17416a4ec3e82f24e1d44e9b62bc5292a1512265a97922e5cc3c92f0d21f4268771362cc4685d26e4842487513a1ecd7))))))
(br 151
(br 90
(k 5 18 0x186408b308527c4b84f8b61861bc4cc9f0ea15c8584f8f24dca18b32f430c4f23c958db14a1864994b)
(br 86
(k 7 21 0x574dc6b8a31061dc4b92714533c4dca52422e64ec9091d2cc3288d05e83e4dc2787706525c930b345c2862cd3b22a475530a89792ce35cb197a25cc39270696449086511a6848e93363c1ec6b8a190224c4189d8ca6184dc8b89724e4753b22a12e4dd8f10b1274ec1dae60f61284b05b2762268a8de33a4eccf13b0de3b89da721944291e1454ec9d)
(k 8 32 0x7d1dc8116712a8683b93650c6296110658c5997a35c2146513a05b24e1e4bd32a174429210e22cc8286513a3a83b8bd2ceaf84e99e15154c2b8950f64b4a29610bd1dc6d8b1a2e50c298752be0ee8592116624e41885a6e03a3293b0c326e4e86149d35c2324f89d0ba2049e87510a4dccf08993b1541286521a2cc9090b0ea2666187110a1e42791d2be35c9b9364788d0650de16c9303a818a6d8764e4319591592828694508f4b41f52b16642ca30d245c14c5705991e11e8990b1024ac4a9365e9211261945148d0bd27c28c7126e4b84ec6f13e5381ccc521a2544289d19e2cca5)))
(k 8 36 0x2262869389392b28a26c578972964548687d02c62c9932e2644b097930cb39452b4af8af2664dd431665e8bc8ee12b2b49309997a8585791a0bd10b10b4146fc8795112a5e88f2724dc9397928ea1895a2a02524d192b4454b2a2617a3b8af35c28ca993114e49ca384911e59449d392744e52d14339c12b0ee9390d2f4b09670bd43c71816cbd44c858b312e484968e727c2829c92114e51c8596114339cdb0af47421656893a6e4349886b166594968e71b629c49c9f29412a8e90524249c4e4bd22642c8698a14124c434909273145286910b39c478e22aa2421bc29c93a7a4e414e43cc3414aa8cfa1620aa285f23a24e57849c9c9862de9095f28ab389391d0be13c82a6e242498e750c4b93329e52c599192269d8c892b26236c4f9612965c49d8959562cca289d22a6784ac9da8617a8c9133565544697119e474908e745c2146789516652c8b9131ae39cb5)))))
(k 8 32 0x14a2762b4812b2b4a4e4b43f8408ea5c4af883a5213ab58a193e5844a513262222958b7040a0e5acaf92b4cc4a44093146c13a50c9896b0ba15a4098627d2111b20ea284187113a2cc4791128c8b82942947f4442e8671164844f8a315e514bf09d12a1dc4fa9a2ca27c0fca51b65586188b93a9c8544952766282951111124e44c598650e22149493324216c8113a51447840a362dc2bcc508141c4d91a2620c34ecb091311b5343186f2564c4a189f1562cc2148f204205211432b48b85197e314b5)))))))
(br 96
(br 109
(br 135
(br 141
(k 8 28 0x13b242276468af3064b86f0f642c20885a660af12953c4c93314205f5850d16f4ecb30b2a664783a8de15c53d0b30658d170329663589e91322412145c9487b2cc4704896660cb790b1121ac2d86f16a2742184f22654c5307f0d642c508410de4184a4b32724fc5dd3b2d6444af94d1175944ed6304320c4785721660c870534b32224a4b796b0f61669d84b0b610c8710665c449332be54d1f17727222e998ee2ce5dc4389991a458a6965272244889292a630a3b96332e0eeab8444872c62bcab9530ee42c7d266434a30872ee1f4aba5641c4e4b784316658cb089ea7615e15e8b8b3276998439331544ed4f0ae0b347d0b059a7e9089989d9062668591f0ee22c578af8c627623c8596b2be58caaa2e2721068ba1a34841a0e10e23e3484695e4cd1304493b5144687722e4843a83b8a242cc4899222314838fa1174f4a992128a958a78c513a2262b8a3075554a99334a4b7)
(br 131
(k 7 22 0x40a56146ad93927a18c9f8a4ac215c4ad9722653c4784e8c32ca9684ed5b18644c9e9750feac8ad9552a627cacb062d22a64f92d3120fe54d390c34fd291110a15943153d25ab789495b18a8685b96306b4a461894ab21fc4f8a329ea28b78bf136214968c4953514bb88d1865d430d3b16a524b196551c4acad9390fe15cb090d28a51d4b)
(br 136
(k 8 24 0x2aa2920b5524a598310a4ec82a562fca793a134c093d09d2729686554965c54d3f1271271494aca319b2b616eb78bf4e49d8b7a5a0812d45bd4d13d4145b98525a618204c31361024387a29649d632e44f4a48c310e62c459592d62745c95b1464b45bd3b2aa26c9c91e0a34ac5e96716e4b45793f27a3182dc3d9832b64f4408b95bc2ba2e0b925a9e96627a52495a4227e16e29ea58aab2a2faad9591554ac90a7a5c454d3b0c249c4acad9532aa47cc6a722a64fd6912b2b6b689fa9a2d25c4bca5a13e1b44386931529)
(br 176
(br 144
(k 6 18 0xbf840b4a2764b89db0a5644ed6f09745cb68a4a1627aa594f13b41427c25ca110a28ca597527a958524cd90a548859172769689686b27a30a50a5212e2a42b9493142fe9d9ad3121ec6289f1462d50d)
(br 134
(k 6 26 0x28e428c50215336046194d2b645cb498d31e694ca9474a4b98adaca13b18a1ed2928aa59751132d44389113328a9c862a9228caa957)
(k 8 24 0x19422e595490c34ec328a34ac4fd3d3022562cc812ae16ea983295e2aa2b899a2628a10e165274b71329d8a32162265555327a2762e25990b1464080750b2b254ce08b510a0054916513a54c4b8b70f628c54c5188a44c579592a52d1ad09b4acb389f21630c5195327e55d4b05ca6656ca98a9a569c84cd4928a5dc5193f17b42c6196b13358c4f5532da2de5255704713b4f55b22627aaa8595492ee28c6195727e554ad9534e44f91e1130b3204479af2922a52d29616a9ea9a18a2842e53941423489a8e059d05614899422669689914f4e459c610991746289d9126541b57d0891941897118508a6bc4795732a4acbe90a10aa68b8ada153214c797332a4ecab9552562745c9521053065796d2b64ac9d889172194189bd34a4b462a7a10a4ec618a930a15211d2d20529)))
(br 171
(k 8 29 0x13d524ac87d13a4344d94527e11e2bd2d27221a94849c9b13c6292b2fa23e5249f92125a13ea38a395325a56cac92913a414aa88b1422f43d92b49c4b56507d58c0b71dc452a64d84a55b29a484bb98313e6ac4792e0f625c9113d21a5149c92925a4844795e27e4ac23d2123412e9592d42c2048f8b724e13e6292d2a4a31290b92de96894a2e53c4a54b30229eaa8a393d4e445d6312d54c16c57a3e2528696612e52ca698127e1149c95525227aa994f4ec4a41fc5b88f14611c9394b1668f8a2a4227a54d7b11f5ac4152b0b31723382851f27e4ac238a2a9685893895b02b185b93929a9d9862d651c51c9f2fa4ac8289714d49cc08d889f30a1729389b12e4ad3d04553c14727d292424ac9694f6b4514a6ac625a9f85f53d28a46890a762522dea285ba5a4ec9f92b11e24e2498130c4ac4ac5b8af0ee9e94725a5c4be93f54d13)
(br 166
(k 8 27 0xc30cda262d44fa666248593f1724144cc8b93f2daa29652f259caa94f2a630a0ca409451135e4b395b07b23c54ca797a6bc42ca9a929688b9214f45554b16525a9c85245240825d4288970fa6e56d07a075814cc2d5390a10dc2a8204b55550d25a14b2d4578a78ea4ec6189b0ca414b90c33122a65c9592f22a4a3a2615e44c9693b2fc2a41dd492ca744a793a3762fca79790bd4e49d9132ce56457ad621a908b3a7a938b396d13344cc492127a27aa593f15329ea285512728a4b49f94730c205554a40bb8c30ec2a8394349f912142418b308b0f63e8a91272040ca9d89f2664783b893986b7816c61ae62249384b0892dc3b8d394628a4f89cb32438225452422b65158527e9483296f42c30c42ca322655428abb8ee414548b32e452c9491326623c4c8b52b2594c292117a5249d88513313259d6f4f428c0fa4492949c5983096e16c49cb90a35cc23c8995231ea596754d1f)
(k 7 19 0x13b5f48b85918a4344e88f0d6594a484696528a2e44f8c32b253c9d8bea529986295517295872ca32caad89593b302a9856ca9a92968159552ca4ed1f17328a4a4a792d1365545152b0bd41428a99a2e22e5148f929434450339662be5549e9592a653d332ca47c26c831294ecbb8b59751522a65c96d2b22f43191f27a2fc4196549c4a4548b9a3e5188f986171524ac94f2f22a4b295523e9689991f4ac5f)))))))
(br 149
(br 81
(br 143
(k 7 16 0xaba522ae6199304eaae5c9551992724396b0b7252664a2a7e2222d65b839aae5589f95731e5642ad2967c4441224e94555c9caee12d2e657ca5aae20cc985f2aaa9821c3a83771c2595331627a2a4a28b50ea4549caee4bc5dd5746c274555471154149e8c0a5a222a08bd07d6949c8aa94146c0eaa58ce236554a190e485271432a646d33)
(br 136
(k 7 26 0x2e48705c9310ecafab607c399771631bc56cb99872bed3893b2e0eec58219562824b92f0378450eec1aa625ed592906f1290bc97aae1122e43ea7e2da49d1b0339724f8b70b191b0cc9489d1564842843e97d2b217c908ab13a468810891ec2e68d90e26c1dcb912919c134a984727c618fe0fa30641c7f12921c9f95725e30c4889f16ea18969571872e50b)
(k 8 23 0xa98b29612be54d2d1315f4b99550ac842d1554d2d2e6514aaaae5ac22a408a19151f4509592f48393904097a9784b54752c27cab12f0ab24230d5718a4e47705e8a12ad2703997a8d8c18368398a21142e84689a4b410e509721f44ccb72726285b2e22043286708d9730ee2ac9c891514408832f45549f173154296508509125aa8214349c9097313a2e4628584a113e52d6515760455c7709897a8a8aba6624e9e84f5575542e5394140bd5144b0ea5741cd051364f452c8707530c2040fa9897a8a83d957554284a294b50428461a7e1362f48306727d29)))
(br 75
(k 8 19 0x5b81d88120c2dc3ea6626646c5f04ea369484088326c266548861363281fc8354c1f475049c548862dc2c8d22849f12216e0d25f8632520be2847f13b0b2b985b93620e418ad9152222f53f15316e2749088d2225049886325e27ea2a162c227e8383596ec185f85aa16284a29052824849485097a9984e9070ce22e5fa4e1522f44848946c73054c838408b22447d1572e6504c513f0869d8988591225e84496e26c7315727c4295628a21c275170bf204515050a29365e897a2208d41cab11113f2dd4114149c5149892d222504aa94f54c4c49990734a21c8893d4a45549992722a574a79452ae2224687b0d24bc4887f0865bd1b17711a54cc185b2822fc5055b4ed13)
(br 141
(k 8 35 0x23e1dc17a4a42585f29e1dc3d906234b7087088ae671cd981f06e44cc79a736e484b089f89913a2a4a593957c6c5532c653cb7060d5d5048a9813166ccd19932fe4f4b193925252ca79732a65bc47c770f6c38b1a5e22229654c9f94f2265b8a92c61ec23aae282838a085e398ab87b15f21c6f083854a2658c5ca8250c3186f34e63cab85f0ea4447f08711a21820d9f2ae938cf945111634aba2e1411cd3300ccb18e6559452422042ac4507f22e2045b0f61d43e8690a100c8431065591a4389391f2640cc4093a4bc4f11712713c91)
(k 8 31 0x1f26ca08a923e2f48588104d96e5f9292a61363d8a106712c3a8910bf51c0774a48f9212c616e85aae504a393e09f2dc3d947136618b9ad613e17e1dc94aae45c2dc690fa12c4899f0ce4fcb59470bf44c5b061aae14253cb18b518647c9c8a91322049f8e623a6644451d070b921c114b19561329788b87550c2aea984d83793e0cc730732768386333e5ac8983f9570aaaae0e683b2e5acc19390628e64c45e96a18c8f94733e558504734843360fe558e667cc995714b45427d1f2d61563194762c0d24e87b13e5f8ab8bf2422d48b93b10e16a348a910a47c5e8ce17e4841cd5733e54c488a98a61ec54d39186b788b8be939292564a9aae2f4909411835bd3300dca12b245c7f0c651c2386f09e64c9987b17e30ca993b50d27077058c8d2ac838fe21c2349d216142618398ab27c3d92f2c24a4c69450b62dc83))))
(br 156
(br 143
(k 8 25 0x2962ce50c5b91717a2cc3991b17cbd894a7e16a579271170e628c4f9451869995d2ae9e857d3350428c5eab62b652ccf8c34bc30d3b1cb4b48a8618b5959302624a098b28aa59290b793323c5a859ad6234c09291431b4af1714fc17c3789116a21c5b87327e4a4bd14311617a39956186ae82f95225a4a4a095928c30c434a320c28c5b8c0a865549e92927616e3ba360999121cc8887509a2c8b91861b42a49d08b2d4468a32ba2288d85b94697ae61454f549)
(br 131
(k 7 21 0xa195f0ae8c31152928a25c57d531062862f888a921522f4398432aa444a486b0b28a97d09fab650d7304eafa5c4b796117a5148aac628686823ca315b49c419454bc4a4be9412ae4b4978fe07f4fcbe9492ea514b796327631486a8e2de4bca093b18a51c86a9608325d1716f16f5943f9172aa58d1b)
(br 139
(k 7 20 0x52c5a9450314a5966a78fe29e9688b2be29eab94708d3124c4a3a1a236b29491494ec15e0fe8ab7e2fcd78bd16e2ccab93b292a185aa4e166978a484887b17a4d83796652c2c8a4ae62e65b8549735545cc7511b50c21a469650b911aa48beb024a457ca917a1dcaa9591554c416a868af2c64c5ad584434a194525e5f85948d94d2bca28c517e4bc5149b24e15e5c8714f53304b9665243b92d1165ec4496f2c655cb095f17e23c9392f27650d77)
(k 8 28 0x13f2b612d2ca29e1ec4b96b5bcabaa618c4c4a309d30c5e48915750c56cbf0b94f5270bd23cb08ada1a1ab49d3b31a042a5a939532be5ac54d0515d3324f4b8a222f4b98b712f55c9d97d09f434c6a52262a58314ba955282868a90b22ccad8bd2625942f5432e65842bd3d11e2dcb8a6651422228c9495566c57851a4e2acaf8b725e5349d88697117a5742dc9eaca29698862a9e16e2bd550b717a3147516561c2bd275bc50cd58d60b74443f9330b311e579710ca214868bd144a28aa93d16520c518c52765486dd3308354c7746c4cc49c9e97d266bd8912c225a9898d16a5c42acbd11e514b98a193155c8693f2be52c9da8e03397a5b4ad99d1166050d27e2bc5f95915216ea19112aa4b51517d16518c2fd5529e6044ecc511e5ac5956315555c53d3f15550cb08b2ae65c4af94522a52d49))))
(br 163
(br 87
(k 8 26 0x27a08911d5b11f14c112298cb8fa2848698b04623d5306730c1dc6314b2ccb78a58752a69f84854b24430d3b22e296b08229272de5ed430a59432622e51725a63c6194113e296a695328a6a5330318ab49c4794926c56c0a617d430461f43195b0ee26cb093b2ad4f19727a0ea5194d13e26c3595b27e4ec6194f57c45452ccc9453a2704a092134a56cc0882a5221c9da3e22a9994929e23e86899ade252a689b152b984cc992fc4f415693a9a2869096b282242515313564ec8a84f8752624cc4790d35631e5589091254ca093b58405b534a08ce49cc39532d66ac8a8b20ee16c5592226649cbd15b29a4557308f1122aca99274fc5351f0750d211e618a68ca2d42250d1360d22c82d8ae0cea08be9891ec276be97e0651d44d88a3125585494326616c2ac9485b564618b327c5cc5597916649d5355d13)
(br 81
(k 7 31 0x7d1363b88918a9396b3362a41dc5a965134c38b31272841dc9114b58c49d432c251447813e9396552d0d2be25229693a2a1154b53f1295cc2869388729623c9f96120c4a45b15b4844a4ab92707d4c4a793d25a09f49d4312748454d4903e8ee27c96ab69782d94b4cc23c4e89f2a62dc9694f1724f50b08916e0eecb8b308e2a433827d4b53452d310c34fc65c8313f42c4a4aba7a14b1dcc38833525ec2593d15219c23a5e50d1f)
(k 8 30 0x4d8166428b09521840f9270a61325c92d17a9994b0ee1f402c8b936112198a790e3f84d84d8fe27c9494320c1872e49f2ae2524da7a07f26c4f2e602bae64e8a127a2244ca7e57c0ce1f44392d106046a1a4e5141dcb92ce16c4bd3f2b62668597322e0d28993b1665f89f8c323c5b850c5e87749cb08a189155c8b88f296558898c30fe284b994b13327c3184f906106938534752ac44c6190e14b19c418a126c1a43b84710e52c9f94516e2e49d90b1565cc8b92d1065f82d899a962ac9111302de86a26ab96522e1d4cd9812aa2a450a665244cc8295d484489731062ac4a54b58413e55c548b92b2938370ae2dc2388f2c245c3a8c32e6284488830b61415848989142c8f8ab50c8b0949134fd07)))
(br 170
(br 58
(br 164
(k 4 10 0x16f27e29a55d272661ec968b322e50c4cd73)
(br 131
(k 4 7 0x27627694834a5a28c4a49f1114fc49cc3)
(k 8 22 0x13f2362ac2644387f0ce4b41cc8d14b2261ac5c89eae65785e1562bc8b09d93d2b65c4a69290f620c2f25c1fca30468590bd330b7aba1464a4628da2e51f05b09a4088f8578a30bc4f5330af25c0bd611424f80751f30c22229e948d19132e42f27630c55a4e16a6b5531172964ec2528d9131174ec358da0daa195b0a5ac29988d85a8da28c559294f438855ca113a1c44688a11a2bc264a113e1885aa9a25a2c218ae2197146aea3e2e23e83d971164410af22e8a82bcb7236204b68571224a457411a578690b623c52c471cc51aae2361fc9495713c5bc438a319c23415e4c8e622c1ccab13a205171852e22045188993e54d331112362745a87d0912ac2bca31869389992d27e54c93a2a2982285b88da262794b1022a646c4189f28c46d3b15707d46c9708d4cc30c5591b08144c20d532b20c4a78988b224436888aba27a82894a662a69da4e2de55cbb93345c16154d3145477)))
(br 65
(k 7 21 0x12914b54c459172be4ec4d8bf29e58c8984792e252b085148aa9627c5188d292504a9a0e07f5342ba8887b22e4fc9693a504838a691317e5e49f888a922928392d2ac9d84ed071ac2acc527a27630c5192d4a4524a9a2a43471c83a8614d54c6194321a8fa4e22209760d3b0b51ac2ac7f09e4a454835a4e152066558aa29e1dca307714c8a828c62a7a1025583694210e4c94d13a24e2ac9108716e2641cc691665a898a2a1f51f05541d1b)
(k 8 29 0xfa15e598731024ec9e88f2222744549b13b1362a88a98610e9384d8de13a51886942226664c293d22a45cb896f1722ccb081895e1662ca0a0fe1f44149710e20a9391511e0fa4d82c9425588888ba768382d43135a23c4e8871861b44095d4b428c3d91716a1640c4508770f64b98a15d47c548713061acc281256f50c4e8ab94f4c4478b32b62869986651f0b929e3b88b16623d4d1435144cd490ac8a149d2d0488a5972298b311e22c53449c771664a4a7a6651452d2d15362c2ad5b65c2d4948c9a224d85192e2de29a8fa1a08f1369892945455cbf2c214317e23c86945282ad94b41c41c4f47322a5bcb09450d254c598a311e4349985b58c27455c730730af4142a93122a574b78c52b6444a794357c0734cd5719c57c471336bc4b49397e54c56c87057a4e2748a9610cecd80bcbf5dc4cc55ac603f49c7f2ce1428385b0bf26641c628a115e54c9744c9f)))
(br 177
(br 72
(k 8 27 0x131222266898a791b0c54c45a91527e08d25e5995744c518b09154ccad862a1623652c9093f2b257cb990522a42c969115bc25e408b50de27c8aa8a11a25e5993b26c46ca113b0c51cc8f1132249708b146a18ab98625a2ba8d88527644c20cb30a325c52c9f051a5a8a90e1411155bd1b27e28cab01a4974ec8a9132ce22c4484b936274618b915610e508a343454c34ea9a9e50cc28a0a42564ad93314329e2742095913628290a0a262618be8b94bc54cbd27612e9e90d14146d270a31862c21795911e1ac9d8970975bca990d28a46d070970b315653cb79154c49389392d52c8582349724e898891335644b5070ab50d17)
(k 8 37 0x27616e5a8632e605ed695f30254c4586d5bc54915132274a28ab0de8d89b0ce12e9694317e05e838218bf15618ccb8b549c9f89f92715626c5ba266ac478504b31ab22e5589393622e838fe0972cc9383317e97849c7f30c3564ec4f5072dc1a52f0fa1944089d0ce2ac8694911b1fc1cd2712730c49cbf06750c6b14f1071cc20e3f9732342352f07f26c5b8870b66aca311b11512e988584874b459c670872241f52f17e152348b38bfb2e4d8979112e62a44b9212924fc46c34a7a082a99152264b42648f1122fc4d96e25a5a5171868584e820d132162752d1615245256f0418e6a98459722ac15654d2d20a42c7f1435944bd0d12128425ca9a2218352d0710e15630c4181f8e625c25a5c8ce41c2e4a9a5e10722d4309943409a0fd4d20a99a4e1132dc8f14b14d4b4a296111150c4793316622249cada5e222454a29492828390d28c9f))
(br 184
(k 8 25 0x5bcb712152c1568f99b21a484858a694915f5053311f1bc5f8a0afa35aa5aae23e888a08bf28a585290224af44c970af11350498a9e23e2ce99b0e11f2dcaba8623e2bd7708fa9643855d332ee21cc995d2b248496899a2e09992e89a7626212eb397324221cada162ba22aab91609d95eb095328242c8aaf6242a78988af444a1825caf13a5ac889731052aca7a7e24219ca194622a4848b9770ee55c9d90d52c282cb93f21654c4b49face21c6145f2762de8893147c4ec829532ae45ca585ea16444a795928abe82bcb308d2ac8f8bd1322742355316a28221a204ae84d0ab194234af4ec4ed1f17a1dc571331ec1342a94614f4c51105f14647d0b1151d51b2445744fc3fa5a27c618a32924a507)
(br 71
(k 5 14 0x51851abe54c50866d331ccc38398ee444bb88315621cb792f)
(br 137
(k 7 21 0x24e2ee2f25352735e62cb790b55cb38abaa616a9884ba8a50c156938850ea25c8596728a458116a097e9989493345450c830579161d4b38b70ce10c8a9932668f8c799b5ec49d2f19713131230c5798b216ab95b2223168f857aa62ac2dda725e59c418872ee41d5f)
(k 8 30 0x97ace0ae30d5714b5bc2ac531065845f89b0c310650c8b2ee15757c379871362fc4196b10e3b94f12929a057a524487f0aa28cb298b34e41428c6f292a182bd4b2ca524d3877146338ad8a1929534519a72ee23eb596513423eb58bea66c38b5ade29222cbf0269294cc438a6a0a61c19d8f15669cbb8e60af146448771362fccc89d292504b787356450c8314d33222450d0d13a28c398beab220cb79862ca978cc92926226c3994f1062acc596f17e88a4e11f4cc579112de25e2869993d3162cd4b17e0e6b0841ad62869089b29e5b83983147316628457a6644497014d4b2be2ac4192f47c8898b2ee4c41dc5ba522b220cc3915222398972c226ca7aa626209a9992114621d0b1290a34bd07))))))))))
(br 97
(br 153
(br 81
(k 8 23 0xa683a8ad2ca5244f92b0a119d4b0b72bc1d49592928a2d482a860ea52d571131dc4a52f12b4e49084e9571728f83b97a0892dc909292b616e978e625244c9793921a8385689113a1224085c93e0ec9893907719c35e3791e50c1d447b36136198d3943272b989ea1e48447c50a1a0ea414a597a21a578369214a52709117a51c2f52b07e2b45243194231e3b8af2724bc2dd1f09f16551d0d04ea9693863c775cc2e20de4d91308ea392f41d1511f14d5548790517a484e7)
(br 130
(k 8 25 0xb785689f1649e9530770ed1f21619c899ad22a16527a60c9589b665272524ec594bd13939cb39b1067252978a0b0a2722569e92922a6155908fa4e9089f93d24219c7396726230a899152724ac30e4dd6b17a56c39a4e4bc4ac93a5215a5ca862c663498898a425545b88f93d2424ec4489f5bcbe90b25e27a8992b0451945349893a1369c9151394a4284c697f2765f49796f23e44c959292f447c8997d2b24ac3989b8a691e909292724c57111f17523e66d7114250cc29152e557)
(br 53
(k 8 24 0x23c57cbd2961fcb50bd1bc3d8830752cc2d4712520ea2d48105a93e3b84f92904893e22c968ee43cb90b34ec2043a8449168f8e708f2141124f98727e1ec418b309b43cb70b92762dc8f91a0b70a28692b04a1144bd151154a44bd4508323c23ce721e1bc454948730ea43c3d84296e20c738ce0e752c8790b17a57ca0845a8e9b83991309b49c959725083988994243c43c9b1154a444d071714e42852f04493e3f83f8812f45b042a961cc8782290d19c11c7f10f2e296822ca11b42b2458b628e7386f11311f25e51c3392721aa593e22a534a3a921364085a963256234614854849d13706113e22642a9a56429a9ba4e2442cd5714510a504a995913e4dd610852aa948648e609158493a2a23e9c8939932524ecac8a109254c86873272455070b5484af)
(k 8 27 0xb6ac621a48898a8e1ecab92d0ea4ac739372521470c925220ac209413ea1851d0d1043387b0eaa68a396630a5684faae2c248819cb3112059214ad28e4349d8a12741fc968a1a3e4ecb912139c10626c9d85722c5087715e1423a83b9725b839c8907f2b49d8bd0ee40827d5f10619cac99b2764b46487f08942caa82755717a49c3ba2a39c194a1a1e478284b391643c1294323e10a3b9590b623e3f91517a13a73a8a25a49d2f44c2e422c16caf2b24b4c193b2aa26c234a10cc4e92f14149d0702de19aae41c5e92b16e43c66527216898b30852bcb29452b24bc4895326e1cd3d0a0a1a2dcb296f2aa4c43992b2924b4388b50e72b4554a12b20578ae1948522a226839590e639d450ad1d415e8985706a55c388551ce4ac3a87f16e2b4408c216e5c8ab8b920e39c5b8af4f429286a4e1274bc9589f2de52d530af48423e49d2129a9b8ba1594bd39))))
(br 137
(br 135
(k 8 31 0x8d5145a98d2e21d4a6a426145197f2da554bd840847a769e8b0abe1943096720a2e41426156110a2aea39274a452cab94529aa989d822c86a425a4850fe5b43090517a5c4b395f146554ac9812962e4a9a862ae4f45353b08f2dca38a6b3628e9390d47c13b51ca29432da2456113e1fc5182f694a7650d5762c3069d89117a28c3f96d30e59ca98a2aae286a388f92928ea68a1a4e252c08c29454156b0a2a7628a4849e8bd2ae57cbda9a5653f0c08852852b02bc4d98316a27c50c8b534af93f5ec2bc214b71ce5553b25647d2d094a8a035a7642a5a49d07)
(br 87
(k 8 22 0x5b93e4f48690727e39cc397b09f4c409f5c4ab31a1ec4693d09e1649f93b22a4c55724213e5988396723c2ac4556b49c2de49c8f0590851124789113e28424eab94b32eba8aca3e514ab08f956a98c9a860ea228a1a1a24e5146722a1112d4a2855aae1dc454a124e21acba622de0ceaba52a383a82d45930a4783a9225c423c8d01d2cc8685088f156948c28b521a4f85090d1744543a8aeaa8284ab0854a49892d0ab1d42288d05590a2352105908e2449091e0ca8699208f55c09f515574a428e94a86252338ab8761474a58708f4541953f1ce27683827d4b49cad)
(br 81
(k 8 26 0x16e57c4797315621c868448b52562342389f2d66bc3d90b136112508870752f44c49692f252c987f13125a64c8290b0fe2869497515f21cab09fab665c4387f13ebd90d3368a85b82e8ce3084582848fa2a44844a5a22a13c40896082888208fe1b42842b0e18ea438bd12b26c2ae3b9112422aca196708121c9152c10ea5825a2a2744f87f0bd1421288114b50c52d1108766c3083b1150b63395a13d1755557d25a4544d86510e734284369721424e94319741c1d52921a19c9785f4ab2b44ada149c4b4e7)
(br 147
(k 7 19 0xcb91121a5bcc189495551c15d3117d4f45f53f2a604593e5597b25a13aaa8a594254d4d08913a4f49f92b19751c9691517a418418baafa106889152822ae445290ab2e4535531534acad04595a284829921573249592109f2f4569157344ada109495a2145ddb731e66c489cd28e54c5e8a137632486a860fe978439731292ad07)
(k 8 32 0x5ec5dcaf85595f25a15a4197720a478449615740fc8708750c5851522c51cb717714d5fc21ca384193639c19c8691f11250833b262aaa18a39212b451d290e70ce4c4909291dc03e4d8869665b888a5645a9612d1674446723e1fc9f30e12927a2143687b10213c5587f16a2449d8c915d1dcb898103b9569f8a5aaa32e989210a58ee16e9488113a42c4fa5627a4ac4297523e4c4aa9c70a250d470b713e26c508ad1021dc52cb919c11cb593b59c2acaf9310da5ec5b91e459871ceab8c58b98b984557152cbaaae21c4ec8f89b27a4c4d38ab2d621ca1a8e20c2b4e722c5b1550ab4ac5b8ad41c21d2f)))))
(br 133
(k 8 27 0x6b033a622684ea4218c278888a2a3e3f93b10e0c64dd2d11f6045144844391601d9164395727422c8d08759421c6b12123c5b8b291129c47c47c9b96b3524f48b10629c5b8672c28284ed61222988a1a5e25a25a3f8a1a5e8a815c33841484969312853f045ac2444ac88912f62cb58ad14250cab8b726e10eafa5614551c524a1a5a27c888a4b0a28a27d3d08f2ce4bc9e97a11552cad06f12d11c1bca3875172508bd15615611c1190e9588a8959425b8c58204915144f8b72968f94617a6b4c297131627490882ade604605492fa27a5c882a6e13a88851d2d0d61844d97f14255ca696b292444cc98b2fa2748f8b904113655c8fade41421c9ea6eb38bdab228c2e25cd371374f49d9812ca14d135450c65f44f56152c5bc4398126e284ac8a34ad0f)
(br 161
(br 135
(k 7 27 0x29c9c95f1469e89d88f15e28c188b92722f422a5a62cb597128e49c5c50513a0bd49d4d1475244ad4512d2c2b3882a6e07f4dd5912b29aa5882854ca2a7655c93a7a24e958a294613f535112922a6ac8a690511e57c738b72ca5d4b792b2765656b16b4e49689ea8e8f84f8a30a349cb3a1a2f64ec3594b16b2969b816a27ade2bc8f14d2da564a585d4b488f6156b49c4dc2252727e28ca5a1a25a27ea5842ac2c589393b4ad21)
(br 147
(k 8 25 0x8293b14e20aae85594620c4e85e8da20a948ae972146408d69162aa2ac55559524524b9a9622a554c19d51556c49d8aaad24dc5a9572922b2b18910568962d5536143069494b276524aa9371ac276829472ca2d4b58a14ac4e4438c92c683856882b626153d1152ca2d45c9752926dc8393b2c62b52f056a6e574a09312925345a93d2569089d9572b64ac3397313b58c5ed6b2ea1fc5dcb1916524324b5a422d25549f07f15e3249695520e19c3db1e3561cd870870ab534abb0616b116a69af2ae134a497335a0bc2ac632aa2e8ad93b4dc5ac9e93b4e44ecb1ace2aaa98909572f627ab9a8eb78b184fa9a5cc525472624dc649391735550d)
(br 157
(k 4 11 0x2be21cb8a3e4f4c095525a4c4bd86b)
(k 8 26 0x83a7e53427d1f1571615dcc18ab0b60b69f96b09f52c988ada5e0c622c52c96a3e16e4f88110e2b52b043a5e1acbd12f16341c6728c302af883a7e19c9897b2c221c5708b1492aeea8fe1724f4968831925ecab9312c241c909ce12b5d4d395927a4c49092925ea389593f14141c9785754c1fca390714722d0d0aa8a11612aa4894522254c58d471554fc52cad0ad2f41d53921a5183196e2ac4294e13f16e61ca99574ac22c5b95747ca3ade14d20a5544798f13f2724a4db9452aab59152624b4bd88fac655cb09412be51c8b4dc27e2b44387b2ba4f51f15720a52cab29253427a56d1f29227a9093f5bc52d1510744427c569812aa20ec596f116c198f1ce316a38acac20b525a9e93954c244a3844a428684a490ade52ca2ad60a34a4b78a710ebd882882a225344f8631ce23c869392aa20a5552911f296484bd9611ac8a8a6a5a51d372625784e52921a4bd67))))
(br 149
(br 135
(k 6 18 0xa29422aaa48ac9214ec444b093b2425f4585852da9485cb0220a1ad391110b9142828b51649e8348b5204444b28ca0ca146ac9214b45e8968a11024288293b1025242528289eaa65944ea2213a90843a8a4b51f)
(br 147
(k 7 18 0x524be9533022a6aa93920a2aab583694b06d414b7a620ab284bd1554dc524a3a428888293127a5244b4a592151c338519052423789897a4dd5711f08b262524aa8a116f4845553703f20d1118354d41098a8e4844e93720a2f48f9830bd282a98ea0bf9568298116a594969492722faaa8651022e4a993d4ec21c554a092d28d07)
(k 8 21 0x414ac8ad2d615a3383585ba7e142bf95f18b292a3882ad627e9e850a425144b4988bf85dd6f28eb589f306508a38f6b0888855ad68f91623e5545baea036a0a25220a4555952c1c575147444a4894a422b2c79164dc22c90ad62429d95314eab84385ac07082a221f98f23e5cc418ab22ca288aac24ecc385baae57c5395358c8385385aa629789f89d11155c839b10b54b49796128a2a61ad391474c42846718f66c5655f09f8b9114306a3a920c6a9822a720e65e8a3a8a2045152f4540da27eaf89faf611c4f95328a8289fa2a2b29c9554a41ec5144748422a194a725a00b2847507547c2047b11a37e2f89b1161124a41787514e2e44d96e02888e458abafa3f8bd04091f1cc870969724c4368a117a18c4f8810b91ac4884f10e4843989b1dc5dc63d470771943f88112155c484a709f1424e8bd07c47ca39312aa284c28c2aee204ab52ca3)))
(k 8 27 0x23cb394714b39c9b8b7042886a42a68909454145b8c90ea234514b79934e451d3d2bc4fc73ac641c514672f60be9490b254c9b86721aa68bd2d4368aa92216a2fe9e93712221ab1a0e0da2450509ea0e204c911f2924349b929484292444b521a47cb99292caa38be90d20e16a8f87315620eaca729396102aca5b36575272de124a689099220eb38b331654c8892928a5c4b093913720eaa95f27e4c5571552c251449cb1a7a52c59931242968429552fa2962ea939812221944f4b913a5c413aa48bd15e5c4b9ab230249d0d04f2b24dd835344f56513d41c2a69ea5a296a285550728a94849c6b252ab8554a5a7a594a29752e25249b832a1a565610ac9452c243a7230a2f4228b489eaf62a68f8b79425549fa525149ca0a1272d2524a3a6e4f4a283590523c5bc4f30611e538ab93a20a52c5ad4d47c514445854a4584514854352143c0ec58d0d2a64e4a4894a7a26d2f))))))
(br 89
(br 133
(br 135
(k 8 27 0x14d08711e2dc9ba760874fc21d3705ba9a514bd95b15a8d87d08750c4ec1885f0ce274a193f26e5ecd997315a0d65aa968f850d1b55c28a23d1b13a5496f04790e5bd5914527e645050a2a76b085253745c0dc26c9d222134238910ca18c3d8a790e34e46823aea2046289f16a9085249d94d16e286b7a425f88f93d0bd46cbe89f31652ca98bf29e5844d89d28c2741286b17e53c4b8a34cc2c24eca692128e438d58c25fc9b9592222dc10a4391e24254827aae62ca985489926e5345b95908521c6b13a292274a283293e2dc5484e89e5f83296513e2045a89d28d2d)
(br 100
(k 7 20 0x810e6564ae84109e4c45850529e25c6ac9e86529e23445ca793d116999050974bc5389fa4217a3f897ad2116a3a8a20a22e4b95654c9b96516528a0914f43f897286122c884d9421546b29e1d490a360ab0ca358ad20a27a20a2f8ad4fc22c4b0ce26e97845a2627d1f)
(br 163
(k 6 16 0x439b3046a665ec9b89b62c89811c9113d2d44d8ad26e2d6bd889a3e122b285ca2250c8b09b932204238e731621c5e8ce0b751421d611362d45f9460fe21c9f12120a44d4f)
(br 184
(k 8 40 0x27cbba962ac538b72f62ca514b0848a2a2c253c4d92e989592de16727c37a665344cc50c9997b2ca5dd6136a444d39992de5143794f11a2ac5b97d2da094ad896a7e0cc2794d55c4441345593f4b5210971ce9d87391609f44d170572428d899a9230a8f8beae627e9b88b85ea6647c90a0a11612228d3309e1ac3e93b27e27e8889fa3e46cb988fa424182654f30a5ccac94524258425c8db425044457509f314a488d90618a5184f9751d428d4d136438bf08d17a10e45c4ba3e2d44f8e71454dc485110a690e504ba9612f655c99a9210e5f899949454ad)
(k 7 24 0x8d8a494650c8b96920ac688b2964f425c22cba8c520a29c33afe2dd211614b44b53107325e5cc54d7f2368f82d53f4dc27827d7f0da594635492262368f88da2e17e9b8a709095a2a48a84f0d64bd570ce2fe4193125a3f822d7f2ae4dc8b91b22a4c496ade09f15744c9e9412cabf9530d619c9d8bd10204729e4ed7f244b988f1ce25c28d4526e0a6afe4f89725e8288b2362fd33)))))
(br 137
(br 139
(k 8 25 0x8521a2d49d8c90b91575148f92109f4f42d4bd21a578a396ea5853d290b517a968a592d4841ec9f0aaa96398ab5bc2422b54b39c4b4ab8555571929e95329e0ce9d88691e1944892e27a828ad8a5aae15c4b8e713e5f84a5572fe2f4c998d106244a3a221571ec8694f3565ac828651922445e98d2a627a4598328e39c558bf50c33621c22cabac22fcaf2869885149e8c92bc9686328e4c4234c4ade12c5b97707b39c55b0e0b711e2449758c1364f83d86527a2b4a284193e23caf08d2a45b8308b903e2524848d28a28a8284710612c730648e67384a5ad22c4ba660b64cc4f8911061eccd9631ce2a48298734a5752f)
(br 115
(k 6 24 0x9e8b78a910250c4889f2c623c25cb94b45197d13d306a0887a4213d43cadaa629a56c4593d2bc535051215ac4ed4713d4448a8b1a5e05e9021ad612de2764e88f20a5344bcb92429984eca5a5a2b4ab)
(br 91
(k 7 25 0x14608346c2783313a52c4294710e192c2833a1e2764583393e28c412224b44b8509332824bc9898511e22c968972e48f8468750b24cc444268da4841a4a917a0e642a7a28e146998fa0854cc8295330610a15c47a8e4448a89993e4bc9b09e9162e43e94f1365581a53328e2149782592e25a219111462acbf)
(k 8 29 0x7f05ad574f44791b2de26c1988334e2b4970ce2a63194326653cc184cd5b25a53c4cd9b1422b43f97b1369784b97e19254c7b0328b1a5e4b955236b3827ca351c4b48f9214fc24411d4722c28e26d2926687852c5dc48a3650c1f87b2ac419330c659ca390f25e28e4bcbf4ec1ec3382f55709f1724fc51a8ea58328fa2a44288b02b93e4684fa1e20c514bf0868f62a43e88b11a54c2b99261c4b87311e46caf04b93f4ec8a84c89d862ade5c4a18aaa3e535772b68d95913b23e8285dd3b4a41ecb0b060554ec5a94163c12e2d53b2f4888671771fc235670b561c0a946cad4bc46c53d6b30643d6307f28c234a08b52bc4f85850f26217a9f9432422acba8a59455ac2f56314321a8f91125ea38979674b487))))
(br 153
(br 95
(k 7 15 0x25e25e8689f12955c4bd472625945cd15064a52454b78a4a8e9693709b09b4ec324468c65ac4c8bfa1e50c26c7b04ca1e55c568ab8e625c4d8c925a458968fe8b8116868b527a56cb588315a0f69b89b12e515172bc27ce7)
(k 8 30 0x8b929104ac98f28223ea9864a76594a385b82f5572ca2a44088d106244b994913e48458c565152a65152d23e15b16327c5b16e2849727a23e1ed1b28c52d171634ec64a5e0b713e5188515a54c9e89711611a8b86911c4bc6491715a4f49c95304146c4b82e2364a50f19b28e9b83a8ae17a22ca995b24243ce705b92f0fe25d1f11f28c5796726e53c4d94722a4e44f44787305ea72988b916b2a69b8a19421652861bc4147c52ce719f4bc4bcc093127a2f473ab604a4bd3b12e8b8429592e26041e8cd8bd4e44dd7512e51ca797b2768784f9434a50516321a39c39d150a61ec25e8f83716e5187f11613e5787395343c2dd6111526c325210b08c92ce9785313e4b4aa8af4a40cda769e90d23e5b85b9361ec4885ba1e18c298652861fc57a360af54d370519360be3f8af11639c2b93b51c6b))
(br 151
(k 7 17 0x3990612e4383e89715245d392ae10e1647f04fc8a8d653cb716c19421c990aa47c214a113d25cc909899247d210439062dc6287b2ae2d4a306323e1bc9b95b27222a3e8652fe55c58cbd16a45c648ea19225c8b87f26c0c910e5499b6843184397a0aedb83fa2e56c2358b1462d4ad)
(br 144
(k 6 20 0x252534b497f2e22b4d699b28215d5710e10a8f8af064a7a5fc558869912862ee58d1f10d43cbda8a9d85b8c91d425cb505b90a694b695d296888434b196d0f65048d156628a3)
(k 8 27 0x13d05e8b928a106549570752353d13d43c154c92dc3187b0a60424887d0992bc4f49b8ca26e3f85b92e046a2e9c9451974c49f81f93f2ac4ec8baee14518a9da821062052913b0fe29c5e91f27e8781789d9165b8648651725545a8450b520c1e87522a504214916144443245bcc515e43c3782506a444d68a92aa21e3a8550538e642a7620431442956276276a287f0aa2dc2b97a0d215cb50a6ad69c8b28878a71852646d2ba5145a88115221e5944797a21e378a29553242f45545d3d06d08d20c218192ee22e4086f26e0823583d8fe1922348b07f2b61950f0972761989caf627a0d22b96a22e5cc3593f0860976ac7f23e56d6b053a725b8278538fe2bcb188eb390e21e434989392b62acb39372220f625d170c954ca089126c2829e96513d314509150a15844d94611545caa94527e534c88648bd4f42e6578c91172f4413021568895723e5042d4a28a94ec2a44289e54cad))))))
(br 133
(br 115
(k 7 35 0x2224c91510f46c8b9410f64eca5846c4791520c2b85f0f65d4b99412de59ca494b1724ec4e96e53c43891096ac625cb094f22e5bca493d2ac2dd0512d276898b092d51c28c670ab2b452c488a115a2a4c9055a3e4f85188aa7e5f85f91b5ac47ca993f21e51c6488715a2fcb793b22e27e8da860ab22e9694b27e444a491528e43c5694f20aab85c9174cc54d37)
(br 72
(k 1 0 0x0)
(br 86
(k 4 10 0x22c9da4220c9b92f12e4cc5c8a3)
(br 91
(br 85
(k 7 25 0x8513245844425645b0a2f53f29674cc38a7b3e1325a8284bd10ab09062961d42f08614652c3589e1162f442aae0a314c5b05b2e458c5918146c9b83e8bf142648628909121c4a58431462e4b094d2364b84b91e0993249b)
(br 81
(k 7 20 0x12c459721724f83a8da18a9f83a93a2d4909050b952c09e50a8a13e8f82784ac7d1123a9212c25154704faa64184584f2221344f8ce043a5a6287516a51490a1e2e24cca093122a484ae87346c28a4687d08a9054ac9e8552e44c91b2a41f42648310e26c8d87521e51cbd)
(k 8 29 0x2428d9152ae06b2149082e9064549b029c8346c751451924448aa7e11e5843a94b41447c6710e0d6a384389b4dc46c7b06719251ca11332e45141168a9ad0ce99839a6e5ac4791123e4849f09b07327a9f8872d654c97841a42958bf12b17a13f29cac9572225249688d0c25bc4f89920a14c5c9371364cc8b06b54c338bf10e1523da1e0399321f45497210c46c9b14227822c731372361ec6b0ae28a4f89eaa611647895a0a20a5c88708b2fc2789ea1e4b823e3993310e27c5e847514cd9871420958e6324508690ae2625ea8a4444392e1454b45087523e5c88897e62ca9a2609e26e0d28794f5144f80d645a8a485332ba136828551131d41a51525e28688844c88a8e43ca789f08b1cd4b069034916a296b23e4bc8a9110ea4b84da36044a2621c8b09b10c10d7b1922a44dc4d8e653c3a83993e42864aa62849d)))
(k 7 24 0xa584f86284728245498ac2b194f2562e49b87b08b06509f26c5cac21f5330994fcb9827d612fe5ccba98b18a1fc3e96b44c2e51109f2ac18b2652b15612e4f94626628c4fa5e30213a58c558c62e48a91130e09f21c9b96b2eeb78b1a8e0cc1b89b9634cc43c4f10f0d21f4338861fc69cc386728e4452b08b4fc214c92260a69d84f8992de2745593b10e4184f8ab28d43)))))
(br 137
(br 85
(br 115
(k 7 20 0x1412bd3d30a54c5aca68c594323ea097d30a106aa850d6f4f45fd9949ca298d09f1632b6938b095350caaa5a14d27c4189d1224148894f0af51d711272aa8a8ab891112444909450af27c5085ea860bcc699714320c8fa2e28a2aaa096129a4f41ac9f23e1224792e13d444a2a3604ba36aa8baa42564a794d27a12e969972b651d3b07f08b47ca385b12e5bc5f97113a5848b95911b514ad)
(br 147
(k 8 31 0x9f2423244284354d0908c2a865bc9f20abf8b4856242488a1b0611627c908b515217e15c9ea8629a4d888922a385a8a1ad2c9850d052422a65aa2e242534c905aa9a252bf890a22d895e1172bca698b19763ca198304491717e4c49e95e4841b83a89e5343f9d32b20ea3e88116aa382bc9f56c2d5530a316b3124845aa8e25ca9a9612c07f27d4b26c324ac922ab86495b15754c519212fe60c488e611151d2b09eaaa5044f57f3064ac9685741c5549494146c1ccad0ab8febb963)
(br 177
(k 5 15 0xab91b088aae9594327e2aea38889160752351f2dc4796f2b61fc4f917)
(br 183
(k 8 28 0x13e5c407327d174c44188720e62c55d432be094aae2d4c59892d25f4908b6a3815c45dad05e2d97f16a20c4891528660caf8b88e6c984482b1712aa50c7347c47d3f1930dfab626c5a88f20e20c9ea2e968a39534ec11716c7b10a4b44488715323c45c9f27e0ea4697f09d94764c2389727e54c2b91f14c0ac47b560f6419b707b2c2c39970b51cc16d0766c534988c525a4fc5f5971472844b58722a0b551d1715755428aa395515228aa692114f5c4419851555842353b4a455d1f28641d4b2bc5697725625213d2c25ccaf1222d54717369c4b95b32e2228f84fa5a286614b98bf057a8e9e92d0915544787708925c13e579922b5572564fc4fd071575dc9d9162ba5551b)
(br 79
(k 7 22 0xaa84d93d51ca196d1221cc5a9410fe454cf8a691116a2459717a32e9693107e28c8392b2ee0af9554a45654529a41425c9e9295045fcaa9832b69688f8e625a52cbe93d54c4b4a19550b247d1517f27a5844da620ee6495e4ac129224a69211165789728d57)
(br 86
(k 2 2 0x5193f)
(br 187
(k 6 17 0x10e5ba8e5d49698733e554b483e8bf2a6284c904488322c9592d09e2845e85b1b451cb51571421423992d0b62f451c872b65189691e1122564292e2ae3f891)
(br 87
(k 8 22 0xcf9462625846e5292b2ab8bd1d4b484287b11e14b50cc288712e2ae8b8ea8281928f8ea2f48698529a21c549695044f4b511729610a52d3d24452c988b20a351c8f94d16a54ca790720c28ea5aea13b25254c8b99332412e8f9222ae469075142ae949a70b265c8391f0cd8ea50cdd9612ea26c4394516a2448fa8e8a8a58a5b2e5c4296aba2e60c55ca9a762aead9934b461428e1d47b62410aa595d14b244e489755c6299b16a9084885f95332455c2f10e20c4687f157112a38a6a4241d3f09d8ae12255ca0aaa2a44188f9ab1452dc9f90d0ca11ca795b20e6482d50721c57c47cb72764848d0215453244689125d1b)
(k 7 21 0xbe1ecd599710e26c1c87313a314c185715726223641c276aba564542253f1ac9091708d042a3894947236aa8a084b86d32457ca388d24245d2b52c54c9087316a2c87b13f2420fa4b94529e6acb499f2ae27e25c96877324179930561ed830a31721cc44a3e12b1413247d0622564490d16a21c3983aa224596e046a7e324b728e16eb5851aa667c4d87b22e13c8304191a3f891)))))))))
(br 81
(br 63
(k 5 19 0x2647387b17e2744787317a2348d81ac9f28e235531022a44b84b2ee26c9792b)
(br 37
(k 7 29 0x1144842244522206c3394d504178432aa22c4387b0bd172a385ea1a0f6878268a12361ccaa90d0a68f83f09721e554e72dc1b47385b17a2d44393e14d2dc8f91525216c5e8872643284cab62b443c1cc6b12e44445839a661ec5685fa8e27ca989b0ca18c2d91a24450c8690f2624088f)
(k 8 33 0x55c9393f2aa20ea58a123e57c4896321e22c10eb598b08a8b0ab250caf083444438bd1024f89d11e2a5470af1164545349911e21c8892125e47ce7022c4190e52c0f88f2bc4089d07654c508a912e1ac8d13613e9591b09b055cc890d5845f93d29a66c19caf20e2d5472e621a4187352c9097b2360f655d2b05c88724253c95a820b41d89d13366c51d8912b46d6b0835dc55c95a5e1065e8238b5906b18398579724f82e59b12f18d2d0632aa51c4a47b44451c4f99b1472350f12f39c17a20c4689f15e39ca38d610c4e90d08912e5c835a1e2562747b136a982a487ad654c4b85c9ce2828a88697a1cc5ad631534bc27aa597321ea384e8b906b25c468359524f84684cd150c220c87ad639c8b47cb7)))
(br 95
(k 6 12 0xa295e0ca8b88713a06a5c8b50731333242152b28e2e48896e27625a5ba1e19b2145a8a925e2e43f92722e22e57a1a21a1349f)
(br 139
(k 7 22 0x4344342aa9988f154909852dc3285b0ab93129620cb192b6242bd2d5144c455d33414434aaa4e16e0651225793e2244e88f2d428a4f8551471062d43888113a15c0585b214bf82d4af5544b84b0c92444c50515a4acb1aa626697887)
(k 8 22 0x55c5c865042a1a1acaf8670a141498882aaa0cab593e13e3988f073035a0a10aa28730330c6434649553365ec4345354cd3842ad64f97315316c5703f0ce5a84145725c5bd1b08541c1924348508514543c9e8d62a62a68788b2821ed3b19b08d43c670c958c2149f08d8aa5055509f28282852ca997b1326499b2769884e96a0d6c182190f20c03e92e8da8a4b4cd97f20a1b4ae89f4bc12957c9f14137e4843e95952cc191b13a4ec20d9b025d41514cd959324b185053b5540e64f96a41420c4b4e099297a662d60574a4998fa5642a93d0854ec52d9b2c62d42bc8f0672e49888325ea384e84b8e654c3251b04a4846148510543c418b50769596e12b55c968bd1a528a5045692d2bc4384f98154c9391b25e5cd15)))))
(br 141
(br 115
(k 8 28 0xa6859d4d28643d3911f57cd689fa2a27ac194507d102245310cf89131a9c9830f65a4b79450be21c878c629a93937266306244a68e60514f59114d2ba2a4590a18a914d67ca2854a1e9c89c94d55412288a4e29a9ba9613d4e52f0b708fa5e29a938812a61391f5312c241ca196f58cb889e94d15e244c889d28a2a55513d43c9990610e8b8a59572d22d448a7617121ca689ca1e2449b9170871cc0ba9e9394ec9991625e4e4b393f1522bc3485d0b2204a288b20e4cc9b93b17a56851413c834ec579372da4449f93325e908c9)
(br 83
(k 7 26 0x112024a31525c4aa899084a689d11e13a3d851a1a0d61e83a93d15c20c20c5b26c26c2e9921063485905743cb70ab25e8b81ed2b0754bc879170d225c5489115a32462857484408418a30a34bc5a95f10215c870484210e626c1647b2ca3248796e18c0d290abe27a8b8418d60f6438558ae2048b)
(br 91
(br 100
(k 6 17 0x9b2661ec1cc3590a23cb385592129e5bc998c62424594310641cca84da7a1364395507d26620caa91f11a2a875)
(br 85
(k 7 17 0x17318330a0a3554a5aba16a2c851b322965e821c7d11eb88ea26c4f44f45494b5545a9530331461644d93b1c4c689d941136b183e9160a347c5aae24184181cd3d1523584f0fa67c2189b15c2bc1653d11613c3983594626c630a348425caf8b1aae0e690839a7e27e2783989722c1b96b05e2c62822a4e3a3e1ecab82eecba3e9494b28ca789b0439212a655cb5a3eb78418c645d2b)
(k 8 26 0x8324259c4e84f2964e412f4f51113f12e8f87d09e86d47c1348fa96274908b18358734443889d11f0bd830830fa25c2295d1522e44c9422c699a560e64bc46ac226683895a9e0be48447c831dc1421f4a790725c20c9921a2d4bd08326c1d44690d16a11422d11282484af28c17451886060d4108d25d1f00e73cdb99f30e13c57c371392bca30d618c8b93b21c1ac20d330f412947c9c8772662568893d28c26d632860fa3183729e27247c9e98326e2a4af0309462a44790628a4e49b99127a438a294d2ee909171334ec4846943c55420c872424556f04f2422b859)))
(k 7 22 0x1a712145c4c88709ea76a995516a2765e8c522a1d4a18a185545910e18c21c8d2d2504be8439224dd3d2e209faaaa9849d534e49b8871acc68a995705ebf830a9e8450e655c8a931286bb8aaa4e41ca309157c534af9110c625c5dd3d26e5ac93b0618a5145a9391229d81d45f1465f52101ac9b11e428991531f4214a12422424f44b8871cc4f55509b0ca23c45324ab))))
(k 8 26 0x15f08d4fca38399060ee111504852fc50c5f12e4584596a07322d5717a28450c5b0890faa981f53f30e1acab850c6ed5747ca994b14b60ccbaee27447c439870bc5f99f29e10cad8ad28c2220cc908518abaa68f86302f5bc444a72dc29646a2eb181088d2c6146a98ad1421b44fc590ea2d4b908d0ee1cc7f14310705b594a30e64ec4b8a18bf45c28d531395042147f2522285f85f0fe18cc19472d654c418370a796e5193b1ec10e28ca3a9658c1b96b3064f80fa4589d8e64283ea422223183f07d28c9b8519729384f85a92e4d891)))))))
(br 87
(br 113
(k 8 27 0x11f11f2264f95b08922c2d8889552ac2dc792a620c21cad9532a24453907924c8e828d3949c224504a14ec13e50ac209f0830ce13e88a965b8ad1114ec3a91d01da2293825ab610e1ac9106b23c29a2443a95a5848e9160b547c19d3328a4a462a7214d55c5b9932c215a888b6122242509561562d2478410ce2b42e84f09516c1d88e8952223c82d92d2ee4dcaa94528e4389da1a1129491313d13b44c5b88f13e4dc96a662765049b95d122444b7ad61561ac4b12927a44c969168398624209e664c1a3a296a095746c28c21c39d1149cbf08988727c9c89124e1d48d9b61374e4990a113e2b4a905a85694239c96a9656c9d93311e264b310709f2dc9d92d23a2745a92723636ca68911322b4b9)
(br 109
(br 107
(br 91
(k 8 31 0x242296459391ce5589b21a1348991227c4e96a4a4968691214cc224948c20892828f86323a4b4998612524a84ca2e2523d8998fa132478a9aa212a9884491a099a36b998b22226689899b06133534969292624449f83b47c4cc1844493347c16a3984f44c26aae0f628d470348e61ec7394b07616c558861214a54304aa362646313e0ae08d44ca1a66478889365082284e93e1428e89b11616c3182d49924218c2d91d1ac09e5089c93a52c570a116a3483991a1ec8a8f215623c47c1793226c2d8692f4224368a08e60e68b94310a19c3c8ba899a9a3e90f08d8ae44d5114d25a5083993e23214244a3e2821ac3387d11e43c8e9172661a494a425489491b23a226a096f02da369984ca3e2824c54d14d28e188a0889a628288f90552c312b08af91a104a687b45c18482a1e0751dc3987b23a4fc969292860d4a7894a0a264a111325a45c8d90f08928c9c905444b9)
(br 144
(k 1 0 0x0)
(br 84
(k 4 11 0x2364544288b08627c498951422cc2f551)
(br 92
(k 8 26 0x13a264469411228d86b2d656c888a584449913128a2d51b1cca1aa60651ec308470a616c0f64c88d23a8d83d8c61223596615c47d5f0b52ac1668895f3064f94727e10c4e44fa6623643c228790ee4fc9391d11218c468530e657c998ce15b2864f4b09512623d8910c2498a486d2d6454a892d27246425a4e4a4931444bd97323229c4649353c54d4b28e30e2ae5594b2924c49491512657ca29732c25c5430934fc4e430a8215349c5257128a4a449d512c22851d0a193e9981844e8f647c448912824cd1b055a725350d28c2224c8b50da1e49497328a2744886122a07ca08938b643c9f93328e89889898a362369c894a7a46499889a0a51c4c91e1611324a4c49550ba23c9988d0c61cc49a72284af93111b4442b8ab23a2d517)
(k 7 26 0xb6889332ca54c2681f1261ac3e87912e2d44d8951ce57cac90528e09516a8d97522e22e3496528e414488898b512e414598854444e50d036a36244e72640ed4111b0e644c0f657cbb949444a394b0d24c829a860f62184a51124c33933224504ab0852a2a282888283aa62488192f2114a392911143ca888d8d24b48f)))))
(br 142
(k 5 17 0x27611e8893330c16d4309e4544b9272721a4548ab22e46c488b9)
(br 84
(k 6 27 0x16e24c4289717e29c4c89b09123cc0848a2e4149388d13a1040c28d9151364cc4eaa2255391390855349d90525226c5f94711a2e48bae21228989c90517e2444e88d90a1a4468952c2878b3142484aa89f)
(br 79
(k 5 13 0x127122127484a50e64b49891927a1dc5a8888490ba244439272ae10a399422229c8b3)
(br 94
(k 8 41 0x1754e4539490ae454a294320a1ec43c4a42b61ecd587d2964e44b89b0fe8796729e21e49aa6524890752e41ed8322a4b464d170c610f1ec4b8572cc46d2712712629ca307550c89a22272c482245faea6542289b30a1f451865049aa64a839a0a2a6528ab1721d4a28c208543c3c919112338a98b921ab28e710f10f54cc30b689916e194a792725a1eca48a34445f8b931626c4147d166594869451044e443c9951c2724488d9472656104ca7234844416e19c8946d393125445287d08244c51a8216607723c5721e28c1789908d90f1614544d9192ca5148288f4e44b899a1a21e968f605b21e51446c8520a9c8d2146618e708fa7244527043c7b4e461851a1a5144e5610ae39d4709d91728e478a32ac910b887b18639c4d9221cc5c86924e5342e4b70e709b4548288f2761222b86908a1224a8a38ea22ea284c96e1ce5a8c314547d3909144d31)
(k 8 31 0x4cc444670c26044cd7131624c559612ba43c2ada31665cd3906d4a4869322544448908887b21a0c5392c21843c8890f4a894109648452887899894a8e4fc1c85d2765048927a4548c87712a554969312864e4938a9844a9222c439712424ec498a71662fc3b8952de5b4b095b2824b49894327a5551130c14d26621caa9512c24f48c92d2765b9211462550f22a56c9c85090d2a2454969312aa56ca18752748f043c5649684f21a1dcaa887b3650ca10ce444b716a454b792730d13139222174aa94112a1dc4295314a5849893d2324cc9d84e8a549c4791316a4891b))))))
(br 137
(br 131
(br 97
(k 7 22 0x13327a1425aca388930a5c422244ada24e325410654f455c8793d5742ba508f294821e4cca695551ca196730a948949925eca993f62c2aea997117a4fc285274544cc50865514324224752ca1745a95513e4fcab08f156274910ae9424f4648b50ba5d4b293f29a4442154528224455a762668c83d82ba5085d2ca4fca295b2e21945a9115845e9410852453b1ce2ac3256f24e27d2d)
(k 8 30 0x5689d9721ac8d8a513b2444393f27a5fc9690f15327c4584f9472ac2ad550ad156a8894824ce704e6242a499a822666243f09da829688d9061324394722e10a264ab1840eaa088d15252c4e89b0a22089f0ab13b214479472aa488b094117252c9f8412324ec2c8ca276214b593f25a1ac4e8a886d2822f43f0592824398f13e0caac95528e54d65324554a396a28221e0a6b0a594ba95546c1584325a5043988d09325cc98a922e5eca58c26489f28e2a213ab395526c4596e1ce0f25e89128c10a6492928e25250446861146288890920694ec913124b48b98a0629569d826cc914a454a290f4a45194213e51c568bd2765049f94b1228880f6bf9972de60cc51924cc568bf97a43d27))
(br 136
(br 107
(k 7 22 0xf616c458b523624e2821ec245532e43091710a2de4a8afa4212a5bc90a8e252b08bc9214fc484b509546ca68a091f08f4149693f13151caf893356112398612f4ab0489562d44691b26412d3145e8369725597b126484b70b72b415729a5b8910c23526295625c5a8ad28427cb3)
(k 8 36 0x2d89e92718d51c4893b2626ac2d88d09128c08427d7f2e42548f09118496821427c912f4a8ae228417d212ac2e44896613e4c8bf8e60f68d84f4b955473853cab2aa5b88d8449723383d91b13e146aa9261222cc4295a27424c488f2142554b5049a524b4938ab0ad274bf0bf855a8e628a51662d4308692aa5844787913239c8d89122c2cca38731222e44b48f236234518b70d21e43395515a4845089d26c28e27c8914b2dc59845942156b785c4ab61417a5588b16a194770b709f16a5d4b2a8e2cc96ac210a348a38f61220b64f8f20f6aa85591e252738bf09118514a2d4a088b2c2449211ce23cad30c22e5592712e1225e8732aa39c4e87906508f24e4883d8ee11c1f89f1ce618932360e72743991b2b42743148911e2d4a091b0e639c671360b89126287b1422744d8670ee2b48d8791ce5184fcab15a23c3c8c32dc122478b316a2dc4d91b1a428c274c32fc83))
(br 95
(k 5 14 0x28c9d88b50c5490d13a16c618618ad2241291848a92725aa193226c988ab)
(br 141
(br 115
(k 5 15 0x28a1551465c44c93d2c2308b7112948b521e244908ab)
(br 157
(k 8 26 0x27a55c930d6635511452e4504830ea1dc438892c23149093115718a2743b9220f619c549662aebf8514b297ab388b2aa2aa5588d1420935040b70ec9311e16e398510f20cc2dc5d13221e3485b88e09326c8d08f22c851b75542ea59c9314165cab9932de52c5555f1163a841814c9325d53055c9b23222ca796e08526c9315723c4c813ade558498ad0662e45088f1361e43d86b6fc1564287511a53cb382aca990a4996f63c10a4996712223c55c533140a92dd4121c5044399b19408d69c1f84e0ea439412ccc9)
(k 8 28 0x2f435c5553112e2829f96729e4ccb706b16e2f43989d23c2a649c8f85ca625c4ab0f22643f9331523d8a509897249c8b0d71422743c88b18c9095f03e90a1414c45052129e2aab7898a7e145142429550ca35d292ac9985b91f20cb383695749cc90ce03eaa60af91a2e54106d54c3c84113228a48420955534b716b16c1849732444926032a4263c32527262234b09561a45292226654c3d93d1454a50f0610209213248a8a513a254cd88d2861e44c8892dc4851f09322c938d7122284ad023c6b0a12d68f9ae19c4e90f127244998a5132234af87f15a24ca30144892ac35c990f219c4890f142484528ad0d257c4996a16e042b2e4fcab3248709306496ea086486149e9924854111f252484d726210a248a1121224ab06943c4898a0c525cb3)))
(br 89
(k 6 24 0xa90731d4508872b41e87d12a2944f8490da087a526495308e25c850c923c3248b9ae17a48850d292648689d1472e41923d88b0d61cc4e9152324f4969211727382489123e23cc3048a865a8c5)
(br 77
(k 6 29 0x4c450929332584c290a1675143aa420ad2148f1212344c43d1311424c8a68f26495d12a24232890a1a16e1e4b9021490aae1d48296e4e8aa8b649c3f86d1271ce548ab9122d451891)
(br 91
(br 171
(k 8 21 0x2a4c928e2b4b98bd8f604a458184c943c44828c4706481f0eeaf9510c223cc79161ec22c3328e6b84cc89132a589491727651cae94b21a908179210f652c3c95126229e6498a28e5084fc5052925a274a98a59326b8570a5a5a45c8f96b12d5cc4c53d29e2628c92932460c549412345ac969b724c28ea9b5607354c4c88929e22c8b9ab35a4649484992d5042b88d28e9d8a393b32a45c4a8a516a2345056b484324908a11725d4969552626295639c0f65687525a28c2d294896aa64543088b169584a2887b064488784e8d63385093e1a106b484891164c47906b11611e508c5324c3)
(k 8 22 0x4395a0f64cca785f2961165687d324224519150f21cc4993d1ac4c8879ae06143c3597215a10a6486493a2d4414a9062186868998e608952d4114128c1eca09532962d4d7151264146a8972a6835ca390f2764498a08908951cc312653c2b008ca0a9a13c534a58aa8ad4cc8f8771ec52d1530c398b918a45c9694209d21a2a44998722e908534c918a13c8ba5a296949152821d86b8358c528ea58c91264644ba620434a98d613c45a9a6187317218b22cd72623153f0478a34cc9f94b09730e1a4a98e728e1eca58d65e8398c9096a8a28e9092929e4ed4d12914a5e8a38da2423a88f92132e464b09910da53d6b0d7242544b50a39ae54c9491925a1aeb58932e239ca789928c3255514b6ac3259309930624caa8c94c41aea598a61cab))
(k 8 31 0x21a55855aa66acb3a4e156c993f2de4cc2ac732be5ec24e55a9643c348448f20ab2be6b88521a23cc189514a4585c9422a42f4990ab1ac112284ab2a65344e88f0d60dc238671524185189139d4322e4ec64812e19c8b9925687d12a0c2274b909f22c3c88915335c4ec91129264289310ad276af8999ce1ae5586b0913149302acc550c908a11221a4528e722e4ec498bd2d42744f82ba2491227c8a89d0622d4ad0ba08708915c6297113a9490a28a9d8164508771066447386b18a555291ec51cab10f144988569472440b6909612821e49d8275432846909493e64815c4397b1228791512920c2847703e61c1123da4e0ba6486b08e0fe5589988939c8f0b89450a347c969290824c45ea86328b0953434c3))))))))
(br 95
(k 8 30 0x50d0722446844a1e192538951075141cc9d1111291294449b90f41c145510c521e9691913728a9096f02549d0474a5110a7504648aeaa2938315074cc41d5506a2cd3b13b28286843c888f619c8695112c093a6e4545a97d2c221d110ee44939088912498530ba29c6b062912458a180f69d912839552ac27a889431115fc485712a2504aa90d27251455a966189ca2e4c42628b9320ce4d84987b0c62ac988832be39ca308d13209c338a52a2548b9)
(br 141
(br 100
(br 89
(k 7 25 0x1411555dc8b8730a08df8f629c9fa764342154d07b1d447a4259406cb590d29e0b3ae65044b94321a43ca29550bc4e51f0a129d3b05391a4c85553b2cad88428560d227a3d9555342144888312e2643092611f2143295a438908284872ae47c8513b554a6a5208729e1d8b914e26c1b4652ae0ca2788f15a10e3d8a7aca10e1949f94f514869554744e49885b12e1ac4c8ae0f62284284ca2e35d53)
(br 67
(k 5 8 0x13f0851529e8489062dcc684287316e2844e87b484214bd)
(k 8 22 0x16130a9d9212525348b89932a24422e4c55309124299965031aa627a9996e42808b15c8545cb28a62a64742848e8332dcb895d11d1e427aa98f6242a288b93d26e52d3b0b7434484a908f5957511727a274a593121a29cb294520c4c41ec998eaaa8b2890a6614b54c6b0ea3283c93d142244549ce07329e4cc5cd45484a99311454345e9652aa39c930a186baca2848386ba7a16e244830ea17a4f5752422a62a6b291e0eaaa8d612e1f44586513d23cc513d1221ec4b95706b20c3989ea2e5bcad841ae62782154306e5acc99072ca045215530854f422c3e9321d41169e98a2d6ba841aaa0ea20c488a123c23c65cc50da10a5485f1721143e890942198428bd12249c57c8b12e1cc3f82291e27a4c8a98ea3189089093641cb291d08512e17c4ca7a24411c7f60c4f44b88b11e56ca182dd434845487f0e63d8ba18a26c2f8650a622c3f8750fa41caa8b913a0d64789924cab)))
(br 80
(k 7 29 0x9089091128c2226b842a3a08a23a1b45d4d728c9b8b59770ea574989290da47c42a4224241c6b2acc50d71e4474b50a08eea685b95521c28c8b16f2ea9d894a1e264488a58559ae5d49b94320e43ca99670d64cc4c88d2765c89993618a18a909312ce60c5a90f2668b88e94a2b4738b3)
(br 60
(k 5 14 0x10704a9460b64c88b1262a26296e23e43835c39946909171ce2445493b)
(br 107
(k 8 24 0x3981b44e86128c19cb517a25498828d5326454c6926e45cb70a617a1644e95128614ce70e721e1fc3987d28666c8e88b26e25c3d8b922e3184d91a20c63cc50c548445c99921116314a09220ba5489e81ac5c9122543d87d11a15c112c798a4dc16e5185b1061d461152a082a55312aa885a8949724c8ba93d1ce12aa08830b21849ba220a60a63583095218c7397a06b13a2894118a2f4418e74c42a65e8a9a824881461249486d5dc1cc3e95218cb713a1ec2146126e474a795b1224452105baa6184889290915d493818c7356c9093712150d172ac2f420c7b10a484b3)
(br 72
(k 7 24 0x2f517049a2e3198d2fe57c4585d13722e59c3485e9665c463d5305d43c458ae0ba568211721191561069e8d62e4bc85b0c521c21d1508743c4c85f15a22c498f628c26c28c0bd8f2d65b4af91f13921c8caea29424cb307b60c2ad3715a1a49ea8211e28d55042a7619c8d0a091121a499834744e8429170f6908e7)
(k 8 28 0x42a824a82d41b45911a8884292a296b08632a22ba4348a92929a39c9e9461123391d11159d3914a07f2f4318a52c25445184342ca723a8671840952ba6296e8784794130613c998630825443e8a326c4e810a8e88b14a9e9670822dc4a85594b4e4998672a40a31848709c912bc85b0a92f42f4930a36342096726643c4d89d20c12a558a35c41ac6913b05b946878e7264568548444ab89726e1ac8b9321143a8692f4a08830612228e8ad14659810a0965a49319d634214b51cb444519568e89726652cae81a96690821c9e8e714654c558951061d4bd4c42ac988a30d21845291112625555))))))
(br 92
(k 4 9 0x2d51720a2347390f2a228499)
(br 107
(k 4 12 0xe73243488d16a504ab89d152284908ad)
(br 81
(k 8 28 0x22413e5052903aaaa93a0e4e41ecad0ab22c2256b1414f42749103fa4e29d73044a8e56d210871424fc5ba3e20e4fcb997b62c47c534ab51473855abe0e62ac938e70ce2fec5a9612d55c5391513a2ae508e758416ea98b5a8a52d0f17314722449d072965c4af9411414e4b08a5a1e8693116b04e19c43d8f28e14213a4895b1ec16c8b10f0cc2245090d2ea4f49090529ab9887b061272244e8c515a1dc3c841d27284278a3a2a23c3988e11259ca995716153448a960ceaf8879ce21e5b85b8a111e2b4ad8a9a4e8fa666188697a21e4c89b)
(br 76
(k 5 17 0x93262415392860bd54c9689caae604a69652e247446a2e12a208e709e2745a8a1)
(br 77
(k 1 1 0x121)
(br 84
(k 1 1 0x105)
(br 139
(k 1 1 0x121)
(br 97
(br 153
(k 8 25 0x2dc2ae26e5b94513a5691d28e448511430fcb88275272442dc8f0ce0aca924548c91d2521b45e9712723c9411ec1e4568b313a49c850a58ad5350f1371229e84897d21a515510e716eb088f83691e4344892732424e488a99426645e97121a454948aaa821474dc4e90d2b21428a85644915a9488a9ce0d6c18a096e11e9e92a83864a621752b45a8951ce27449d370895c49491d21a244b0a4208fa869b82b25045085b2b46493d2628f97b11f4ecb70b759c4dc911ce2965345556f49c52c5ba8a24e9c8a19573021dc7395f2764c52914d54d05)
(br 157
(br 152
(k 1 1 0x91)
(br 131
(k 7 20 0xcba4eb394308e55c4a49325a12a8e8cba6e10c3364fc5b26e63cbbab62ac474a98aca1a51449d692ce24ebd92d5d437eac89343c10a948a12ea5449b8b3a324754709683d942ac94e0969291048727e2d4ab84a8732923c86110a12a5ecaa95759c0ed1d0952ad8311d08f08f0e63585b10e2223494d2f2879412a21228c8488f2554245274f42449e89d15a5549c84506b2148e9191595c42795712d1e4c9)
(br 85
(k 4 8 0x1752425652720a5549e961)
(br 147
(k 7 23 0xd4a6e43cac89ba0a554a58a68ae97f5bc8e812282b0a5243a8821229e89490e5545a84482da524a84dd4d23a574ba93d6a44dc652b44dc3064853728e29d112b265ca593d232ab88284891d14e20c70c8f4448c93d2e6be8b7a721220d24395710522455c950ca464245390892149d089024511282c29554149c919292a980a111a8885aa924f44589ea524e4410ca23cad1e429aba99205287b43c2551d2243b95508251cac94b0f23590d)
(k 8 30 0x52c8525250caa93d0f620a4dca397530219ca69571294f42854b2a22a6a195523a244284488215614dcbe89d4850f13d5bc2ba9b94909d534598492aa2ee21c9e8571376a4af83db3652c32eb79a75acc985054d5c4a39550444a1a6e4a4570926045dc449972be24c7343c22cb51294fd1f07b04384f1ec598b510a1cd1f25247859846922174aa949584284a1aae28a32848839a0a51cba85d0ca2d4aa87621e08891287a862451d2b419447c539413024a54332413a22248a3e9c90d0a6a3e8c82553727a18a3289eb02274ac95527296815aa1a425544851123a4fc3241644120a20c0f6508da0b214a2526289321a2745a8c1a7a3585287221c890c92961cc5d0508f631a1e1712246494550422c22244aae4a88f94b2229c847855c50a1e4448e84595a2744a86d1064483911f3249c8a4aa21dc8c8f213cb7)))))
(br 152
(k 1 0 0x0)
(br 131
(k 7 19 0x11112d47443c9e87311d2ac2f15b22c49d6b31624ed5886a822b69b89e8f208f4745590d51c2ae448ad27e474c683690e5c4c28a52aa515290ab4544fc1ecada4e0f63994532624e458939562529e98b28255d5906b0f622c8687315962c4e90f24c4a44395d24e27a504590871e4c90a119b56ca7)
(k 8 30 0x28a51caf94d16e16b15f52c1383d90e43c4dd4714e4fcad0760f62ae222a582ba1e142a28870764485b2dca983d93a2d622c6b03094b2b4a284f10a64c539472a6488888ca8f84453758447c45a1a08943453af617f4a4a997b4f44f4b591f2525bd1d0ad23a554a39734542844dd112a6968489110889228f90d2524153908f9210e65690d2525049689110f1acc907903588b43ca096e20a21c3590d272084c917b14447c5387f1cc22c910853564f4a991d25a4a4ab98144422d1508b64c10645ade478a593f2ae60cbf8c92aa4749c9752a608f2b55928ead828210eb58ae2f4dd82e99323c27983047a42398a714d20a4e94709b8a71ed5312a568192c195aa583d8c94a420a568bd2529c847a7a1ac059d6b2b4a69536348e9834dcbf9470a51168789b8d621e3288307b5cc164369732744454b157242634628bd11e4b48e9390d61b52927a4490d49c1429393d0be27cab)))))
(k 1 1 0x91))))))))))))))
(br 84
(br 141
(br 103
(br 94
(k 8 26 0x17f08523c0b6a089923e1a49984d95a4dc9e83098a4bd2b0408fa3384bc9b64c12c5696e15a9c8730a11024e54d04d9422041a8c5113154c9067136324510b51422c89794114252cd70930f65f424cc52c62d452823ca314a142498498f635c3f8770ae978134a321c3493724420449a2e0a110d10a4d99211eb18590a2936568aba9625e9c8a516a19d3b0a09392aea89931511322144492210e44c8391e03a8b83e96e0ce2451f12b0ba0d4a10b698a0cea291527a20447a5208f4cc408230de4a48b9530ce10c584488e621c5a94b132214539ae28a122b989727a2853b0b516e4ec528a1534db)
(br 143
(br 113
(k 5 14 0x50428cc52962843c9632262144094d2e229a90828c5ba82484bc90d1725a937)
(br 109
(k 7 23 0x2dc14a448810de2d4a32be1ec478c3a7224d411425545cd2f0a0a9619c219553365fcbb96b2ae57cc99292a62745ca561412dd3305aae608c359391325541651911e2945c89353426644a7614e1564487b3264ec3587d10223c530559ae89854c5f05f24421d930ae1ae538ab0429ae554b7276284b3)
(k 8 31 0x5128cb51420ec4e8438448ad2321dc2f9ae4087d11e29428c912522640424892615c3488d00ae9f95610c3789d13254c54d292666b95f26e454aa88b2c64bc508870d22944b96e0b71c416c359ae1e43b86f10e1423385196a24c488810b7214b189915a4cc3485713a958284c522a2149097f2e254c4986926e534558a09223d8ad84ac12cab504488935cc3b8ad0d658c3c99327a9c8359132e42444c8c511614c998b726e32e56a7615a122629920a350450429cab9229e85181ad6b2e61bc8b15621c0e9ae137276a5ae20be2ad1316522a294a29632725b835c64a7a9080d8398b64dc5b89905b0f617c478ae568204b5284b3)))
(br 157
(br 77
(k 6 20 0x28a1390a2844b99228a5685c8f626453c8706d1bc515210c943409e83a260b641c3d8a10ee55889aca1924584885b2cc52889)
(k 8 32 0x2e4731121269093f23253cb98a117b107244528890ee126908b71722d5130b74cc5388b1210478a516acd864b02122a582aaaa26e43834829a6e54c3b29a4cc5f4649372ca2d44743588f58caa8671722da7a4349f852c8753c13c2454b5cc2442da26464b30ab2e64fc2ad4f112464899170ee2263390712ebf8838b32a64cc3397311d53c2ac59a261563b84990e2e6459195c41922d44784518a0d45b87b2c64dc8c8b617c3b84b142122498590c913c9086711629c43933174314790cf9571574dc3e94f36e19ca688f27e44cb32fe52caf8970ee2248ca5e2969c85b84c98a0fa428a5171484a284f11e22c9e8b0b9e57c4f58115712c4f4671652d453d4d0aba7a9982453d25c1a513091464db09b91728a44cb306f03d88221c731125b87711e26e4845b88f2d42dcb91551741549714e1e4ad0839925544c8b0a422425692921a4e4e3))
(br 171
(br 107
(k 7 25 0x1662962644e86f2148e8690d622c478234448a114e2048513222c8a88f0a66d83325625c28d0d2324dc2849b18a29627e9e96511a49c8c92b26e5ac2f89708523cab18124e464998a5a56a989baaa0ab2cd2909095614c77)
(k 8 35 0x8e96e4a49e87f2f222c9b9170ae1ec4b2a62822c8538c52f2274db0d217c1ccb3102166132629222c6c88598ce53428cad0b33243c8325731464d8e30388e617c314a508f2ac8c83145f22428ca70d211e19836d510f65c85552b64428cb715a38c16c458ad2cc16643495b525f49b0a8b926dcaf8972de644559924984892b25e19c568791dc256648e352c2aa5192916626c869832a638c52d0711d4dc938aa94d2525043c9374cc13c3593f324a101c5512820c528c3e8ce27a598770c20f44d8a1474a594d15a2524ccc960426622a94b3a1dc24d55306464a69372f2b886bc5a966294a285ba9e5e416cc50a525ca595f0b34dc23ca11634ac2564285f14a22c649831a44ace316129e4dd0d2321dc2143b8a526d21))
(br 86
(k 6 23 0x21cb50ae4ad130e64f49391712225241c93917554538b904f2dc6b813d4dc7f21cb302e942518795cc2e659a961469085c8b51dc5cce3)
(br 89
(k 6 16 0x8707f14e22c9305b35c398a30ce29e29e1229ea5e0979ae9ea820b68e95513f1bc4bd4b0a69814f51713d2ad65139192868278a14dc4fcc086f2964a48c9372723586b92f44c35d21)
(br 77
(k 5 18 0x16544c850aa25c4593d0e61e4718932aa1425c9211461dc8a8a5)
(br 178
(k 8 32 0x3d9b6204358890de4f42f87d08a1a42b8d724e2944288990e23c44cb729611350425c932ac2963989145c24c2dd1319c4ac23cd712b45d3309322e12e558d71fc22e4994b23218a5589911e5a849c8e9b64589f88a8932c697897a3a0e21ac9991d11257c0852f2d4bc86baba266ad835c894f42666b8a10ce8681d54ac71504298992964f453aaa2569c85baa623a4785b94a24424c1151d0f6122959550a1126108439912965545d13d4e43e8a513d264c52325185049c90a0109425188b2a25c4b51722644990d2be5543d86914a4654d04988f44c5388b3244f424d131dc2ea958a2992256af9731021dca590d12245ce3)
(k 8 28 0xa308d2265349e85d0aa14e23cb50fa06d44cb70b735ca582d4a121a12e6b8ab28d730b929410a4992216a34828c87047a0e23a5189914f1a4ba8a70ae49c8b851a5e1324590d14a1262591303f94625c4ca56146a582e5772de61c4591720e0fc9385f0fa15c348a590e2147b26eb984c88f27e52c9e8a324e4dcc786b2421ec4287d2ac6b98a14633831444c43a8a67c488552721743c889a7a5ec3e8a72961fc45ae664894889ae67184ac5591d5cc9e9211ae21477)))))))))
(br 100
(br 115
(k 5 15 0x13f036a2643c3f93f26e1e44892612a4d88708e4e471933)
(br 83
(k 6 18 0xb32dc2e88f0f21342824a9672961fd5509d20c2cc7d14518a10856862132488599ae122484e310224e1292cc9086a084a29421c64d8bd)
(br 107
(k 6 20 0x2164296b2424bc3c9292aa10a1ac3095512a11a50839a565b84290e132268508d2166214ad0fe10a134559450aa1e4949550de4d9171653142d64d9131422dcbd0a125c21654c852262dc8f)
(k 8 23 0x49823caaa6e0da10a9090e17721c9126609a4dd0f0b69d8a288f25c2424789788612e5592a03988b5dc8515611499848ace1843daca10a23c43c2086a1842785b0ab47c4c84992e62819d672ee1324b8ae15aa989d8851562b44c86b42c21c4b94211e8b838c4992a11ea28a10952b4244850ad154264410d609515c9b0a110a398214952962651755cb30ad11e0825982b85b0ab2840b469023cb312e19da543c1a50b13a4a8598e60672cc2cd0f1162ac1885b21613424ca28e61f48f8aa2262724a9952427189089d8991cc0d21ec4c8d6144b31191331cc569291321e460c871564ac1890724c2a65594232a718508e3234852dc14d1394a421d1f11e9783388a5c4ca86121612aa984392e2ae285172cc4c8fe0aa214bd))))
(br 77
(k 6 28 0x4cc8b8d62b42e9ae15a5082dace19c08f1ac8b9672be604838de215632e21429590f2f44193b0f621caa87912a484528931c62cc898a3)
(br 86
(k 5 17 0x42c8b05996e4695f22e25c9d87b08924c08b35c2b8390f24a4b72144c82b92a29c2dcb510617a738e3)
(br 113
(k 4 12 0x6d92b2665ac9f9070db25cab87f14a1dca3)
(br 107
(br 70
(k 6 29 0xe62d84fc8710a50ca994f0d655c8e8a128c2b9375041069ea164bc142519614a42846d8da1428786da6610a8b96e14c08247c34855942654979290a145cb711f464299661425048f13220448897)
(br 89
(k 6 21 0x7d13d2142ca438a125228c4a86106d0b4558418ae1424e8518fa264411611c444c438979322ac908570c21b5190a12a64e43891914655c4c83a5b88f90214c1b4b5)
(br 109
(k 8 37 0x15c2829088b2ae514a1a7a0c4a88790c215638845a1e21e2787d08316c1f43505b2a21a415c612544c83994225e4742790f2ae4ac8b84312a60dab04323e42cca8850d2438418762420760a0a7e55cab0760b44547c1992f1ce4744c9461562c6282898e622cca8d60c22264593a29e10a4486b13d2721bcab96a306c390b0835bc1c451a1e26428c4f13a255530951129996e0949165b85b90e28c4a853132274a994e1fc20c398545192f48b8711562642151310e0e72dc53a8614e29955146478074ab071284a796f0ce1564286b06623e2b83594e45c9995321655c5e92f0852643498a0993144792208903888a2d4a30d65bd412a61e48b91d2162668a92f14e2743f8910b723cb90a111e22c338852042444c85b2aa53c5592b16a10c908610e228c97)
(k 8 35 0x14105d27a0cc508730da10c4286b31428435a3a51823e6292b5ac3688544c2848105f11e5348e87110a228a98ae11e85823d132965e9212ac0a33149094d11e2f48985709e5bc9b95650c870a32421c43f8672e225c4391d0ae534831531bc215170d229c978594508710860fc4e8610ee16c1686d2ac4e5531212724dc8784f03e134308672662845c9430de0ec2b87314e42c4797307722c5d0216b8916ab89d1421462744a8330d65583c88a146c586d0a115c28c8313344c5113d12a5dca983f13a44c48410d22430882514aa85726e10c9f81bcb50fa4848312a16c85a82274369562421683b9428f820d211468e84aa5e05bd41104aa97547c8e88f0892163986b13a2545d48b0391dcc086d04523a42c4790a4388f8b911523a15c2d93927a534ab3029483988b45c1aca996b22e5443090b11e20cbd16513355c692dc22c388a712e21c978428ab066518910c21a48f9171022f49912125e42ce7))))
(br 94
(k 8 25 0x3381042d84b8e622428ca116a5bc9f89320cab89e849839b168982f2522820875044b14e5182ba664dc30e4fc97a821ac5b22e958898ab0f4278174a18438fa59c8f86d05d26650c8f87733639c8594d284a321a4ec2b8ce28a2648392b22e2248c9290b62143393906114d284a343cb702085b8419464cd2b0d2a087f14125cc993b2ce0f6073584830f2224378870fe5089309c96e2c825c5096e1e824ca706128c670830c215c298b90aa2942e8790f6a68398b90fa0fa1e4514614ac5587f2e22948c8518a224d5107d10e29a144438e64e485047d4527ac48b50a15349c88514a8789c89c8e62242987f12619cab88714644c28d0f15625c8f061264db05c4210ba6d91720e1b69d8544a34ac8789906f0fe59c8590f2144992211e1ec488958a510e1067394525214e2e8b1ace5345a9462664ac9b9172764a44ca1e21481)
(k 8 30 0x27620c50420e4996528a4849987d0f2185731072943d96722e8e8691221322e4518518a61a43e82f03a2768384292122c3f94e14e54424d3b19c4e42ad3d2ce8f823cab146264339872be52c8faae0ab88f4749321687811d10638ae64bc2b93b0b21e43387b0d60f6908a724c3088f2264b82d897843a7607c9b9292ae54c8b90b2142724cc9793708622c3887f2444b86703e2a21a88f0716045c9261b65184ec9112610e388f607623c488498f625c51a820a65284c88f12e4e4ab026932294388ab12e3085055513d28259c9ba7258c9498147c27647c4b94b26e20c9794f0c2438a30f623a5582994a9096603d58433843a1e20c16c9107b2148904b15728c529532261cc21d070ce52c9393321e0cc3488784394f14aa888325c0ea5609588328c8720e1642b823a3890e1cc1448506645c2b85f2ac12c539530be42c4492f0fe44c499171ec1086908923c9984392e23a8783d92250877))))))))
(br 113
(k 8 34 0x39c9584398a54c9689726e10e64828d1f2a6514a8a721464285191e4ec324b31431422ac4293b26e25c418c929a4b50b0c9126284478811162ac3d93b14a315170c51512764ca4e1171c41088f2822045088baaa2149495a24e45c9685ba422ac478a12d427c5b91f04394649c56a565c8a393716e14e26d2715a2d48ba0e15f0974aca38e727622c3f89b324264a34cc0a321d392aa5ac3496f2c64fcb095714241c5f89b14e0963f89c87a2724283391e2825a8214a327ca2843a1644c24d212662cc9694d12b2dcdb09524421c6d8a89731664b53d16a2fca59211070fe27c90a2616a4b8930ad4fc1c52b2ca116a281a43988725c839132dc24c19cb716626c488c528c10e2cca31922d419cb7102284908534732b43144ca4e1465c48b47ccf)
(br 109
(br 131
(br 103
(k 5 15 0x1272a639895a2667c22d7b28a2b64ac96aae0f65089cae623c122628948ce518b705911e5e893)
(k 8 27 0x21c2e828aae57ca98990ae2ac3489490a5bc25260cd396b28a8e8971392ac50c9e9452c64e4592be51c4889917314651c4c963302a98694fc47439a762828992f22e11d28425a948428a12acb1a821842884fa5e26425d3b15329c48a4e13ea5824ca30ae8e223c3e9550be21ca294725a284939130d24f5292964ed0f0b08b927a214629464a4ab93b07a2529383092e15c28d0f08f21e9c85188328439c3591708f4bc4b85714248815c972dc25c878b2142106519565e83f83893e18a4486b21e25c2e4a109f2442ac9510620422ca71362dcb513a2762c25a94514552c2de41af608b2de418a6156a383593e0e254427c4190216c3d94b17a878a588310c1ccc18fe2c22e4b989f96a28ea598313b43c5ea5610a6284589685a9029385750c22c2962c90f0ce3989b14349ca38b1a8210d571272562768782c90f1fc1fc8313f5844f56f15751c4a54344cbf))
(br 91
(br 107
(k 8 27 0xaba664544184553342c9e855d6144c485452d60ec1c49e8ae232a891d0a98e25153925608f2428990b03e15ca994f14e254598830764e49588750411a43c7309d22c9e92b27e504a3a962420c24b56111a474a894150c282a295508922c455612e40854cc9588723a4b47328428a2851f02341f1ce8f94f2c243c418891323994612a4f473945282454a19211429482383895714223ea183709e0e62f9612520e439d4d0862966782f28c8996f13a15cb186d22e23c3786b2ac282678b90d65344f99522e29c5e88313210694842aa60ec28ca10a354428cb50734842b84493a2552f)
(k 8 29 0x4cc448a710e2148f84ec5f8e65045388912a2148f89d91621d1d13352ca685548fa6621c1cc970bf19c25d2b07317e21c4a8c219e9fa721332fc8e88619e1291cd1d2cca389993e13e51c94a261834a4831330e6a986741f58b2f22144796110e398412f44fd43095a725584b42d8bf2565445ea665c867821c7d2c259c8c93312b2e4612aa474288b312a282448a704b1c49089f28c2742889e9130f6ab889a522aea4859a7220a5c8bd23e23d0f09590f25a0baa287d2f423d051054a4a38711565544689d17250c4a88513e474a1))
(br 95
(k 4 6 0x4da5e22650c235335848788b)
(br 151
(k 8 23 0x6b86b89133c628950b188ca3a244a995f0c535ca399e39c0cc6288123a1c49092e50c25c238b909e2642593b27e19e3996629c2f4830c527c8f073136314b511f18a4a43f85f1420cea3250d6123e5149e91e54c142204bd0c551c8f90625a2584844709325c9f0c52d458ce707d12253853c998912825146748f053144b183b0fa52c4288323e264c511a6b8678d707f2044d9670be284b304a4933145e8509022c29f95109f294b185e92242c8e91916a23e24cab92b0fe2cc5a92d454739725185e81131cc5197a39d5118a50c9691d54c508518bd32a45489a5215c90a4e1721fc9d)
(k 8 30 0x1b4448a727625448809a8784a52b27a2649328a1eca494649c5e89491d504348a72766282826285d12a474a387b11259c9e919132534a32662825e96f2768f84651f2cc4681125193d47ccf08798a2f43da2e15c49c52c9598a20ca98911ce23447cbd11e4ec8b8b32ac4e85e85e9410ba524348573148509e94656c5e894a564ec28d0f22e17a938951162745105c89f1061bc4c8b32c65183898a4cc504be96f27626c53a4e18a87887ac20e64883997a23ea29170ae5a84783d858c939564384387f087314b090618a9c86294a08590e604449474acb912b55c2e41c493a5617a1d8ce12b2e48592223e7384391f08b0be5593e17a21cb198b25239c8a91e25217ab08471ce998388a511247c314ab1ce5a84389f37e1729e8932660ec409672a2284b094f02e90e23a17c9487f2e4545151452d44aa5623c23c8513239c469ae0be544509665193b0ae27543)))))
(br 133
(br 98
(k 2 3 0x2ac398d7)
(br 85
(k 7 31 0x2d43091335c8b1425b8bd0da0f44ac8f9712be1b43882f07a21ccb98728e1742b95526e2d459a7e27e648226554d711a4dc5a8810d6a593f14a26c738bd55c5c851a3a1463d85b91e2643246b95322639c4494f16a2f43994d16c4f81f4c925c3f891)
(br 77
(k 5 16 0x214bd2264144a89d26e2d45c8970fe4ac528a74bc28cbf)
(br 91
(br 107
(k 7 22 0x8507110e14e4a84f43cc196722628a55d212fe22a4dd7504ca1e3596b12112125a878a99130ae38a9a07343d4b02e8a205a4e97f12115c4686122a28a53889a564749e84cc9d22a4ad1709d0734dc8709526405116a909131325155735e29c4cd1d22e4548f22c4ac2b9132845445147113324c509721331164b47320c4842e49b88f22c1f8bd50419d2f)
(k 8 25 0x2a211e10f28a1e48f24c2f89514e0715147d0570c234992534438a30399266741ccc92fe5844296b26e5348e87d0d25084b8a69265c4368390a22245697220a44ca292d23e1f452887296554a392b0932e48e89b94322d4102855124c3e93a2c22325c92b23a1163e86b12d25ca893707615cbf023c932f45287d10e0ec2b89d06e13c338b903e4ac378648324931125092e5fca594717e978214bd14d504b592f2de15c4483b12e184498bf0e241855d3711e276a18478a254c508b0a1e21ca68a3172274b309693a0faa297512e2864f49984baea1ed170bf2541cc8307d4bc33a399052922257d09315c22d4d0c917c5a8a514621d21))
(k 6 20 0x2cc2cca693309f24c9f9050734ec418912b43249714b21c25cbd12f21e3d8a50b92d42cc9912f12d264bf06717217c3b88d13e2148f8a112655c488872a61cc478ad28c2cce7)))))
(br 137
(br 131
(k 7 18 0x32417cbf12b3024982c8a30930ae488c913e20cc98972f4324a58bd4ec19220c932dc738938bd1ce4ec4b95626628c3fa7e1ce45c4989f24eab82f4cf172146499471224ec4b93f3141ac54c468e74ec2dd2b43c14639cab27e58c998b70ce43c5a88f15a2e45089124e24c8b)
(br 151
(k 8 26 0x33c2645692919e5985696a1fc2dcbd0c91664d83b9632142665982cc2148299224c86a6619c4386b33c8f0678678bd102234528b50de1ac4c92e1925b90d4cd7f09996e4181336344d94324c4795a5c825ca14aca383f8c927c738598234b325ca992b0972f4488b528e2e43faae13b2cc3e90d13227c5c84d92e5f8488b33141264b94516a20c6288f19e2dcd70d723e4b44f87d0812441d8c515a55c4ad450cf1cc4186f05e8d65b86b92b4a431467a6615f56c9591f27e2dc3790514a2f4b9037ab6598a38b71ec33c9b1ce19e2dc2f43b92d1ec9f84b1ce5f9461925fc4c95712d142a98c50331421dc6297210a6b89d0a328e3d8831ce43527)
(br 147
(k 5 15 0x4f820cbf2ad470d24b4509531ce5bd4319e45c6489b)
(br 98
(k 3 7 0x2824f49989935ca38bf)
(br 91
(br 171
(k 8 21 0x868908972824a4958d21921261ad0f10f1eca094b0862569992123e3988789f28c528cb97e13e1acb1955256484a393f13a4344787617a256509550e219c9994715a5c84e8bf0b31cc478e713e2d4528a3172458544bd17e16415c8b2ac2964f56b0665349f8144a35dc1cca2822cb912a2844288d08d0ec4347328d5f0de146484a6824ca6a3e1ac909432c22969e9195041ac4f1470ccab17a26422c6908d06922c49966142584a8a1e09493d11a2ccb094651ca88b52324ac2190d27e23c4b132a98c592916b4cc4f95360cd7)
(k 8 29 0x9692623c5e90528e434ae9193262e4604bda3e4a441811e4991f12e2648292913e45c5e95f172a6a666ac1a49988f23253c949472a62e56b0b32ee2d42794735c21e45d3362c43d8707328c10e5c89f15a20c908c912e19b47c7321a58428d4713a4ed4b0a59ae27a35c2791650c508bd11e2e45198712e3584e87303e5041d82f08615c4ccb92fc1cc648b51ae51c3599e22e62ca5899ad6172a394f14d47ca988f58c08b534534a352c35d2127661cab05dd2d04998b2ac2794651c9d89713b1565e82b97228e5f88f94733c24c67849abe51d331534654d11a9f92b))
(k 7 24 0x11f09ea3e15c418692a624c9087b17a17e7391750c2b4850d725c6485053312952ccf2761174cc9b04195a9f8322a189b55c990ad43c14d19e2353b1260c46b84a53b28228482b0239c22d1f0e72d4a995a4645592d1725992b))))))
(br 77
(k 6 30 0xa69425942a89532433d5704e076338d70cf1cc9688ba920e633d3b0ee25c4588714a27c938b91ce2d45f8a310629c5e907)
(br 89
(k 8 28 0x1172fc3d8e62544c94705a2846b8308de1fc4982fc4aac21bcc08852a22b4529051421ec9d07115c489411374842425ec9d96e5ac2ba3e17e408b50932e47382691f28a5445093d2524744994109323e18455c82a425445096e13c4889933c24c5b90521e2d45c91e0f62fc4088f25251ca309922e6286784fc731411353b0731bc09a5baf613aad8a51261ec2b41cca597b142a7a5215a15a5f8932a6514529052044a56b0b719e3250d06119e478b908f12e24cc528e1ce33c5b8832d624cd7014225a960ce3d99e25c378bf1ce2e44794608f1ec5685b1fd2f)
(k 8 36 0x9c95922ca091728e33cd717e284a986d14a3142725b8a530654ca39210ab8992dc529212a68f8930be5844a8730ee2e4a192704fca1ab25b86133e644a493927a584ad8cf0872344f88eb063148c94113923257c8aa960228a10965b8c555d470c549c21c8105b93f2b647d574844e56335c33c33c4b2fc51c8328c50491039847d3928656c218a0a4233ca322e264d71022444196a0b616e39893086284a999203e9462e4cf12a21c3982e52935c4888125c07d2865b94728c5295713e49c408911ae5e82fc5910627cc18a116a244a989319216e518cf41c146a194b1264e44887312e2647f))))))))
(br 97
(br 81
(br 92
(k 8 29 0x23e06ba868f92f28e41c50c8391f21cab8a195615a279994449884ad390db4bc5288f8ea694222b8b026649694111f1b450c23e97a565354b08f41c126a4896288a0a660ea8c822c9594b4450f14112d4458508fa822241a91914a4c50d049a664bc5690f13a194958790ba5844353130a10855847c3b8ab1144e87f0d6474732724b443ce73325042d90d1c41151318111e24c4750d28422c311332561421dc1dcd70c1a5652c3f90e18c558e71cc15a55a2640840856a9a2b68391d28e2929c83ba5e04495643d4908912d1dc810811bc1d46d16916c1fc9b0ab23d53088a2620e9590e34e54ca18838ea5088f90727286a4e12f1cc1cd1f26613c8e92b28659ca3a1605157c4386b91243457d1f0794c44e88894924c1a8c595a2221083a84ac858732b41a92640821ca8a22ca8a48888871ae1b44447727230aaa88228626931332b089c91115a2d81b5110ea4343c9421121d41290d2ad15)
(br 133
(k 5 12 0x28450cab92f0a129a2743a865282568e6604225150a1444444ab)
(br 85
(k 5 14 0x5f1570ea3b842a260c444c3f19e2424787f0d712c0b66bac639c2b42583f27250c86a4e0ee2b507)
(br 68
(k 7 21 0x31629623e5684e8a5a8a6b87512f47450c6b0c08508eeb087109a5152b1cc21d13145147282445610d65c45151f25a1d5150a58e22044e90f0ea3286b83b96e2b48a94714241c8508522a1ae3588122221c7391e21e2b52702d0c617c1f95f13a2843a83991e2223b91512641c12cad12b33c2d86b9ce0734ac6b96ea98a98438951ce55c711261d5390b70ca296a083aa2a0e236d3917e23a498508db27224c38865226338908a143d0d)
(k 8 25 0x2b48517a534738931ae08a8b1a0e4bc8894100b33d2b07510745467ab64083791e0524d8e75840ea408b62664bc6052b1615143894d2422549d04d90a0d6a192f2c6c98b589b43c1ac338a1a5643c2585f16e26c1cc8712aa584090723e2546b94b10a33c3c91d0d721ea69161a12044cd4949c5144e91f21e4448e9b603a83aa0e3785d19e0de6d86313a4085b0765142b4472d224c7390f0be2dc6b81d431a561c44e8792b62042d8db29a2545e8ad0ee39c7313613326c8f54c2b2878215614bc60d070856649889894b26ca091517a47d0d)))))
(br 135
(br 131
(k 8 22 0x959b62045695521a23ca184308924e5f82fd2b5bc49d6712b54c718a893d4cc36ca8a322762c254d111b68e81c46912639c5e92a06b4eca393325a2745c8e32c24fc9b94529259ca112b0b708760c568b94eca484f88639c6044889524c1ac49aa215a306448b911612c7390216f16e6d94238c2ea9d9192a6998e61275348c95f2564eca3a26033a3a4b53b26e49c2584a89e26cb5967050a764589e9674cc5f840a260ea9584dc1794254c4ec8f1262884897a38c85)
(br 136
(br 94
(k 4 9 0x5645e53d2fa2042154d322544a48a1)
(br 184
(k 6 15 0x23a0635bc52a5a564c98204914844ac9d2aa1162c29590b1435946d86d8914e4aa838a9a3985cb0252ca482254d0ba5949c8db13e4aca492113a2051f0851435bcac9492a64e48f)
(k 8 24 0x13c4f8a52ca47c49b0a26e4a82d2922740e64acad2046bc5d08923c25a9d96e21449c1364ac4f21c8e87326e50852d0b23a2549c92b6642844ad6f29647cc593727a5f52113723a29a908388b947c22d4925a4ad570c2a5613ca988f1ce12c214b306229a21c6b82f52423c950890e42545287309e24c4e94910a3285088520423c95b3228895895a765aca394b2a62de509b904f66449d4d18c0da3885642dc8b2ca4488316624c2dc9d13d2b4731272e410e4491d2965445985d33219c568a51263283589d1ce2961125694210e4285692640b0612152cc28b794b2ca5f52709215a2549691f2aa20c4e927204a98b912123c4848e8953326149691f09d08723d6f09b54c2145117227827a7227623a0715649512123c95a6e2044857d08f5945c847aa62a66d9570851447313b0c491)))
(k 8 27 0x4ac358db21626c4799904619453490aae10c0484f2a21442662429d98b28a664ad1c658421d7f0e344c55d2b12a1ac20cdb21650842d1d2444849594352c60c29a54c859472249b8b713e26ca48488ae5692711e9e81ccb72564ec289910e26ac11f2b47194244c9692114a1ad4307195ac08654a12764b48c9610e20e44086523c5bc71a4e11e20439aa64f435096942142908a6aae4749589629a0ec5b89f1262441421423c8711261d45b95a224489161495349d94523a464959d7322544489ab55c5fc4b2a6b58859572a21d44d8439223f84749591f5bca39932164644d92729639cb90910b34ed3917a2421cd71)))
(br 147
(br 113
(k 5 17 0x14312147cad92b13641ca893b2b42b49087f19c2850d08f5241bc26cad1a423d2d0db1dc5f931)
(br 131
(k 7 21 0x8315129244c6d85d0da1564291627422c950d210a4449d89d2ce44c6d8b924422c4e89f11e2ac5c9024bc4bc5588f54c102418be916278c08979228685d53b08336c4dc9f0b94ac569130ea33ca117a01aa764cd372d620c4f89b2ca64422d7d13a54c54d2f0bf4344eca109d97e5bd670730e26d91316c2946d88893a1b423c9b09d20426d8312d20c4dc9f09d1724889b97a23a2450d17f226508b593b2b62f4888914bc67)
(br 134
(k 1 1 0x6b)
(br 136
(k 8 23 0x508a693b0954aca5a6e2fc89883041a764ac3faa619e4ac508bd27c4dc898831ae4c4a48952a62f44793609b2965645730651c5f92f04191e9082289a454284b78caace5345f92f5246786788f1363f84f89554c8995a0b60be942e08b911e4bcd695a25636841aa62564a92113e4e85f44397525652c628bd2244ec4592a54c9895514a26c4f816c711ac278484959128985d11e558a58a184ecad22c5092b26211e5594b07311ea992a4bc54d1307313a54c6b86f13e26c4785d0d23884484aa862b42556f1364ac9794b2264c41d12f19c204558620ce2ea399512725e8408ad5f45e4aca4223a5c9220be90e5c9310626544893b12a13ea99492422f4db)
(k 7 27 0x3faa6142484a895509d8c0a828f84889a5ec3488f94227c5f86705e1bb22cc09512ce4f4b98bf3062ad6b08b10aa3a8630a5257d013d2112aa69570d2998524aaa764dc8eab623e244429672a25f47f136286a58ba96f44c2852b1411221fc50aa607354c33a5e09d8b640821d4323a44cab25626c4ec392a6644c497235a3024497d4e4ad)))))
(br 153
(k 8 24 0x10608e4dd0b50c9785b2f654c214aba7608927a8591f21aa689ea7210d4bd5b1ce10d4ec8aa0e14227c8397208341c9597e0a127c2424bc95942274a196e2fc9c8e71722454b0d725e5986b92b23a1d49c89d36c0821c48697114a4e5411122149686908f244738bd2623f826e8594d22647cad83aa5639c455072b45e88fa761ac4ac8311e36c8113b0ee41c41c4f16e1cc8692b0ba20e8c8a0a722868e82542e9592762dc9c95a8f8258ad0bf41d710b70b726c3a89314a2cc4f84495a4285c8f21072e55112b13747c8684491e13d2108916e1c44784f22a1e4a888142c98824c9d8632b48990b24411f4841bd1310b47417d2b1ce41c3883190a13a8a8378ee568b901a95a4b48ea76144a111533c8b)
(br 159
(k 8 23 0x8911e254278be9221744984792b2842844749104f0ca3388f97205c719610d74ac42d6b048a3e2e45f8452929c8718338e32764e4958e6ab847c9127a2ac448b910244c8f0a6a768c95a2862229c8ab26e09e958811421ce399191c644d0712b2260952b55917e36c4ad074544449582c95a504a287111e44cb7044a1645432869272282a589b8a14ac55d3b12b2042256120e2fc6d85ba260ba2945ba8a20e868569c60ad2dc9311d16e1d45998a4282e54309142ca98b312f44c52c851392545285689e8bf28e8582ac914acab8958ce2c297848a2620c5455309129423e5c92622a4ac9d048ae22ac2acbd3024783312b0c62fa22282484e30ad2865acab94727a4b4338851064849c92f53454cdb07195a52ca692d0a236c21d390ad2863892f17e08f2b46710a0e30b24bcad254214a52247f)
(k 7 22 0x9584f4ad0ee1e47385692288850d2b2925f57f1114542ac8509d5ac4ad4514138c245310a38ab0ee9585b2d64c48a95f2e44445c93132e39c3f0488ad2ae5b4a88d729a85a6e4348c8678b94e4122158b393e22a5142e54d2be4f49593927629ab38ab8ee51c0fce72b41572b4a121426e8888509e204a28e321a2e4170890ee285850a24b51f0958752c21c49da6e0ce4e90d1374f4b7))))))
(br 103
(br 113
(k 8 22 0x5987f11b276898bf08349c2a85389f13225ca893923a5688d91313e5c85591b2044e4910892262cc538ab142428348a6a96504c19751122045089122c2dc8da0e047c93a6246c22d6d4e49913924429c8da0e2841a4b7033a0e44881089142a0840a9a15441c4f9726d82b49123c474144b756415a4b9330fe49cba8b18e65144292d07320c4789ba3a27ca388b0ad2452102b4732924354d28a27c8392d2625645b839a722722891d0f254ca3831256284a3)
(br 109
(br 76
(k 8 26 0x9f0b717225d4d05292e28c42819a8e47c968529422e4498398969ae4f86ba5697828c9f10644c9d83992e1ae9596f444524444d70d721a24d310971642144b038a665c8bd4e44e4889160a1222938b321c52447cab94922a86838b0a0e23294b17a2cc36907222348198a52563145f8890e217a3496f3022dc8f9572e2102a68b0a220c4508871562e53f07311628c5991914212f55cb891f4c44284397a2629c85952f06ba5e47ca5a7a5a49894d2aa5c5110a32044e53b46c214519310e25543c8810de2dc3b86b8fe0fe5f851a8e2ac4388b144236988513023145f8891721ae27caa9470a51ae5e93912f1456107910649c518e214d46d71097a625545591b18a4b88b13b25e4b45ea0e0d746ca107111b4c46910d25644c4b88309d4ec5191f25a12e5e8a12e22acb70841a48989311b2cc2cd4b0de2225590718a08125c498770e221cb79070fe22c559065c491)
(br 153
(k 6 20 0x11b14225c2945cc8b2363148a8b992e2fc119130be5b85d0a10de1a44585092e1cc298bf214146509021463f8519261ae1c4910912cc4f8b9)
(br 92
(k 5 17 0x2fc102888bf2e62244384d14a18c9d91f27e274508e22ca49953)
(br 57
(k 7 29 0x2d91d14a52ca986917a4ec4e8770fe244890b21064591720e204898409261ac434bf0b72224b9310a310e4342c8792762fc4586920e2dcc50418b72a635c4b86151f28c8b86b8ee1ae31893226244891412041c410a0e558558a52ccaa89f)
(k 8 23 0x14a1c435c0bc9710624ca988a10a199470ea2c24f91d1074bc41d0d0831dc25c6903a9132b24b4a38d721c278772de20cab96e0822dc4393a12e0d24e85308129c49c509532944984bcd72a625c8e90d07621a2f939126518474b29464e4ac89d2de24c3390e06328c4b90a4488d8296474a112e8d9ae24c224a50a890a3c8a58d21464e8a591d41c2dd6f11f4e48a89f5142cca98ae23a04ba222145e91346c359ae0cc298bf28e20c214930a341ca989d0932946504e4a335c5b86b0de0b62f90727614a1f8770fe44c2b95312e24cab13f07107623a45cab14215d1b0810ab2964549882f2cd5704b9021fc2054513e9784089214e2e8830ab13c93849a0e20e9c8428972f441c8b10727491)))))
(br 137
(k 8 28 0x15a242164229932ca1991510a13c3989d1212442149925a23683888896a0e4f8e70132db90d4bc3998d1225545355325c12e8d8ab61c554450a15040a12b52f4544784890a2b6b3859c974cc2b5171ce22a5bd070e76044ac9f24c2ac838690b64ec5093313f4bc339060b58d24eca984388a8d83305f2ac7386ba5e27c4196722e51c46c9892d15645c8c9331fc5f87389e23cb30970ad2842788f1566043c9932664549794b14a35c419472dc1562292f3325644bc6d16e274868812a2102a591504bca12226b93118a1429092d17a958a596553424ea0aaa10a2843594b20c224958f225e53553021264112959552944bc5851112f214a991517ea38a08870814bcad10d2c24f81422294729643a0e16e112222228428e24343c8b31020ecac84d35c8386715a24c2049f17a554730a139ca3)
(br 65
(k 4 9 0x26441ca312f2844988911e1e443897)
(br 131
(k 5 17 0x14d1122644987712225628caa9394f4348bd46c1ccb909e1423c839a6659c5f92f)
(br 92
(k 6 20 0x398478cc8ba204a684129223688a7a2ccab0ce0e64388d8992d627c4994d2924bc5094b1fc21c9c91613c614ad26659c3c8bf)
(br 72
(k 6 25 0x1414845dc21c2ba961fcb78208b225eb29531214748c85086b1a41a421d1d23215c3d0c2a5e8a815c81264479660931acbd0104b32221dc318d69c83992e8d8908e713e2e859859242454498632561748b0b313c93879)
(k 8 32 0x39c5b4bc5f85d0d625c938b72224ec11d111504a99ae518810de1644446b0ee29c4987f2242646911e21c3c84f4a08e6033a3e35c3885121a01125d211112040fc39aae44849c890c41ae1cc8911f2221446d2aa272568a70d71c4224790895dc8e8b6454224224d72142ee9592702128a0b6a095513225e8894d2624844b88f02da821d9ae045644ad06d474869421025e94624203b224478a717a284a31ac10d2248e8970de23c408870ce0ec2e87735c256229421ac28251a7a146a6851a425bc264930a317c2a9172761cc8b07115c09a6b89304fc730be4c4ab12623c3c9324ec0eca117aa985188f29a5448693114e554908a129421c4282da5e4744e9390a11d4478508e21cc2c84c95722e54c218aa8e611c2d8630de2ac518a71261fc6b0aa085474a50d7484b30aa932434369410fe20490815d212b44e8a71a51b))))))))
(br 107
(br 92
(br 109
(k 8 25 0x15b28d1111127c89851a3e1fc47d4b26614328c9399b46c1dc10e5189116c28c3f0e655843859932b784c88894649c8da72050c8d90d504891421e43a83f88928e4c43c939286a99330425186f2160a5866a993916649c0786f04221c459322742b8911448b82646d0a58da21c6152728c599492822442ca5a08128c9686f13a27c8b8910f29788892727253454c890d62744596f12245c2b896a16878224a094661c4e84510e474cd90f0de4b44885719c52c43843a224b4a7)
(k 8 29 0x29625c3365193e09913d6143797710e474c9a362b444d430765bc9b897166226858a191b52cab11101d42d2d2924cc2642be1463b85721627e8988112229d110cda225bc968ad47ca194b2ad2b09708f25616c8593e26824e1dcb895f09a9591f28c9994b51c46d1704f8b32368589d0b629c3c8a18a70ee568a31470a31dc28d1111323c4c83a93e11e85851a9211e9684314e15cab22c46c2ad1111b2cd390992361322968d90e23ca490b14e1dd2f11314642ca1))
(br 64
(k 5 15 0x18c97085a364fc7390f12e399130861fc3a88f0ba236558a7)
(br 72
(k 7 27 0x26c5985710e16ca28a113a2552f09b04c97a6d84da2e2745088f2e21660730d65e8870de4b8252a6144208790bd2548b84d8991750b46c2cce728e16636c9f14e09515c8b8970de20c478e72ac0c60631cc4383a9660a53d22a13443c8f065c7346cab0f223689889a4e27cbd0b313d2acaa96528e1a4538e74fc2644d83a8880e65586f0d239c3fa364cc8789925e19c53a862364347111b484458ad)
(br 89
(k 4 11 0x26e142262a58850654449ca3613c2150d21e14499)
(br 76
(br 75
(k 6 15 0x9f3143892f266534858194519b64348311e2364586d85ea3628ca110b17aac80e65e8770ce42c388ab36c4e8a344c108ad)
(br 91
(k 8 24 0x8889d22e6d8690424bc4f8438a24744d88d84f83891b0cc9f90d47c1088d9ce474a894623628ca1086a3e3383987a17303754c4d81b13e58cdb0a6b783892b51c2ac570a5aa625a4aca395136c21436a6221c1cd3707923c43c9d06b2ac4a839a5e8589c85591b28d4303b8359365848c8e639c8e93f272254c19431464c42b90d25e2782b8ab91b0b257c8b88da5e398139060b4249cb0be4344e84c4aa86d17a26c7312a1343184f89d28c1c48936c36d3f4cc25e4c44a98136c5088711e27ca390b29628d1309cb2613c478851562ee262a594310e1e47311102c1c50f0db6bc36d3f08db064188d94621689842caba362ac5191313ea881a4db4348b)
(k 7 33 0x5e3b8310359272543a851286398592ac3787f0ce1564590f29645c348e711142c0e642c3387f0f2628ae21c24e55a6e1943150d0a34cca68524ab84f2e64b49b91131485a5e2b40a22b86b10e0e6448a8a1a2162788891b1fc9b13a0730731ac2c9430f221c4a8831161c51b23c1368d818a39aa66d942073156a986726643c3488b10e42ca58ad0b250c8d91929a1b44e96121a28513)))
(br 69
(k 8 38 0x7512e17c479390ee1140c442c4fca5a42594ab1060ae9988ea1a12a249130208db28e0dcb1a7e1772be5ad1f08651cb1aae5242791d2864549c92d11f2869589b26e1ac1152ac4525415d330ab42d410731341e4889412721242983302a18c4a8558624346d94e12126c3191323c236289ce07346c868d20a22ac229392740ee09e428372ac19d0d09a39ca309b8e72aca290d11e44c8593313a52c2d1330aba664dc8692146c45c8d91d13a5dd2b1330e623c4ea2622696ac25b827ea194722657d2112a2223c9330ce45c3184d1ce568a12244389f)
(br 79
(k 4 12 0x5e92126e25d3342c4a8870c650c898c5)
(br 86
(k 3 7 0xd24d9432724fc4a84f)
(br 91
(br 52
(k 6 19 0xa146c0b21b4a136c5388708316c2a8448ce1e42485093a29a86836c7325a1bc9f90a50c285130771ac36c4e92a0c60ec2695510e1e537)
(br 44
(k 5 16 0x318b992f2ae44c8b89d10613ca10d64e44a9310731c42d88f)
(br 156
(k 6 16 0xab28c2f428cab13a26c2865eaa64bc445170bd5842f5991111b447d0d46c444aba1e06d88a55ca32a61564d90f26e4cc8b89d4ac1cc998a325a278e7)
(k 8 29 0x1d48b95914e524a086329a50c3c80ca422f4022a3e1e4856142b89b26266428c7302b83707318cdb1ce42d210732f420c398ce8d85194b2540765185711b1cd150574dc46c8f0bd12a1244f095a368984d93a22236c4394514243c1e93f21a4644452d096a82584198db2324ad1322e28a338a725e15c4e89b2de23c9b8979751ce5841593f0ae4648e9450875043390d06705128c8ba961b61e84da6e8d850d1306736c88828239ada5a4b396313655c8988f06e66c0c82b0a319c8ba3643c1b68d87a2eeb7851a3a2261cc8888f26e45c4f1ce908444438632868f94712a4b49781922e0e68990f26e5bc2ac6d9362743a84d87a23c0e65589d1ce15c9791711e4dcb789e38897821a89ac25c4b189d23625a888e728c9b8519368a84e8a69111b62f48d92f1cca18ab226858a490d27e5ac5252127a2b2a99570de44c958952860f228c3b91546c9b82b93a23c484834cc89))))
(k 7 31 0x5190a22206d94709e52c7710e08a9c8ab91b3261f83ba5a5188515f15936c9703308a898888ae236859561430fe4a88d92e5e8a122436c670c51742ac6f01b9125543190d29c21628ca19210ae51c3387f14e2843990f2664491e0951424489b2268b88d846d111b650cac91221c38a5e1b62c8518f21a47389d))))))))))
(br 95
(br 89
(k 5 23 0x4aa22124989512ae4bcbe8db22620c15a474872045289b1464e42629ca1a5bc2b8e32643f873)
(k 8 28 0x12e2169784ca2a5c8c528a9594d0c5a56a188515541cb792710b2744bc2650b19c45c97a6622221ea1a6e12f264590a48890f226c9d04dd1122a8585f10e484b08a328a4996e0ce8689589b1cc2e40ee21c35972859271261cc41c9b2424f849c9914641c8892b0ae1364e90613b4444284b13e504908672662dca296b3022e64b8551371a44d8832c68e939113081296389630338812743f86b18a1722593202da0e5c87717a2945389516441d1d08613a4184092e09394b4c4b89512650d0e724c26434a1e5140fe838e609a10234893a865bc5e8b1a8a1dcb991318a093a0e33a1a24c9091213f0ee43c9d12f2868696e2c21a4988e70859322de43c7727a5145e89f2dd3313312143c9389310b2643889f214db10b26e1e43885926651451845951226274339570f252c9d8771121c42389709e4e49397217c3485c8e64844195a0db22e3489314a27c4b8a32260a34acb711742ce3))
(br 86
(k 1 0 0x0)
(br 98
(br 113
(k 5 20 0x2b25baae2549b8690fe20ca388b13e25c60c3a94b12e42d1b13341c93839a7245c9d84c8692cc41cab)
(br 109
(br 162
(k 6 18 0x12e20ca108328c328a710b12222487166166349890854e41a4210f214e1c84393e1265c8438b70d2194b89391262e8ab)
(br 92
(k 7 24 0x9890d226a391d24e45c8d95125e614368892924ec498558570ce21c4982121612622854c991fc1144c94927c14644b5a2ca062a491b27e15c3991d6651108587328c938670ae4bc368a21392ca54c9995725e51966146a082e2434990ea24c4393e614910871e42824f86d0ba1e44889313128e1ac9586311641c9d92d1221e48989321ca109c92728ca7)
(k 8 27 0x732722dc429530424ec1885904748708e96e2286d24e8d92f07341c1147f05d124a12921bcb88438f21a42149f1532540555534444190b2542c897276398870420ac92a2aaa48871cc54c5f14913cb68972840483126412eab9160484a1444288e65042b84f0a62141083d08919c418592de1a4930991412724393119446cb307f12e2544449f24428c2825b8e6604988a0a765241cc5193122e44cb19470aaab8399161312649511310e4f84fa4e1120d24c89da9ea189389941c224930872760c4971312cc25c83859a7248a1a14623621a4986f2aa1e4418630924894e1461dc4284590641c258630422642549f099164ab)))
(k 8 29 0xe62363a89102363685223c730734dc109451224988d8ca5841cc392721460e65bd1b10a17ca393907a0844a91216e2b8398891244ec4a8911640e6508f207328469059a3652c3b9070f222443c8e946868428950532cc7107507523cb9021ca32243c88f0ca4185b9160e62364bc9694721e4c450a1617c3f89714928c2cc8fa1a21a32814cb7106188a491e10e4882d9721392cc1896120e24486ae226628c4883110e41c9f0690629584a90f2562445c96f12e4b485a261224bca48399424344f8b24c82dd4b0ca4ec498b9111146c99810f25bc9c88591e41c3f89729c1211cd1b22620ca58490620843885f28e23c4c82290b23652c428428720c4108990a251ca30b625416c9706f2cc4f8b90fe55927)))
(br 115
(k 4 10 0x244244ab16e27c508a328e43c3c8a7)
(br 60
(k 7 31 0xdb146978672dc8797128e4e41d84b10a1324a88910f15c2889594e1941cc810fe12a2646907314d236644bc9692324f4b69511534544297112a5b85104ac7358d310a1514284810751a428c7f0959632866d8955bca386542c2a86d8be11228c8894a0e69b85091e1424f891)
(br 85
(k 6 20 0x4ad1110621c188212b244c27858d1b2f249c8394310e14c16c5d08a6d8a1aa22c6858488fe4c44081096651c4f8a3)
(br 72
(k 6 23 0x2222160b22143490f12a1fcb894111e42d1b09306b265530db12c4f8478db0ae265110550871d41d087a36208479365984ca4e4ac2e907)
(br 79
(k 4 14 0x4cc16e44c4a8e651c438a721e508a32722143f927)
(k 8 34 0x1364c81329596e45493942132b885b94a13123e49c95ac654c52a2214425c592721fc12b06a509b61449c85323e50c2e8448b216e4987f24e1422364489310e4dca19270fe4c8950339b64e43a9463981ccdb09791128425d0b0a22644cc9e94b19c0e66d8b20e68f9434ac9387f10e2b85084c83992d14a17c93907284b39b60b7444870b751446c6926e8784c4264a136c284a343416121e47c9793d05e13c2f93910a19c18851082254a18530ee448a30ea1545286936c9b89212b1a44b90f0959b6508a313623620c4d8e65384349b1942643991e11223611b25c429112a660442d1533a9589523e0e624ca30a35fc4ad4b0a292b1cd330a143c26650a1a1422796e21e47a261421b65b8a322242d4703686546c229652a61548686901cc2693241a6221aa38590a215ca28a709723c46c7f2820763a96609312a5188d90e15c2a85f13d2c606b2652f0fe504b30d21128388f0a751c81))))))))))))))))),
(br 96
(br 97
(br 156
(br 157
(br 106
(k 5 11 0x4a46d8a711f52c53cb30b329a5a488a422e63c8a59722225a8908a743436d2d)
(br 78
(k 8 29 0x4a42e47d032214b086714718c36d0d2ea2d42d51116166c4895326607d2b28f8d629631d232ae19283888a9220e5d8738db4ac2aa9490d16a66c3e97b28e20c1893311e184428a71922ed2728606d444349620551ec49caca8a53449d351271d41a89aa961063444488f23447d29135164234525272d228a3848532410a93a1a2d488a422b2b28a18911a92ca9595114349c50d5529a1211654f03da425982d95543418c41c9591166d2909112158559155256434431594cd0512b2aa2cc2b8a70d62ed2d)
(k 8 25 0x918b095e4cc2bcab8f65ec58575153714414bd0b12cc5bc4315536c50d1f23c1474352723e2d249d212224ac9115516d14f24476caf09e4ac5b8b3484c709120a5c8aa831d21244ab8e716ea5839d1f2aa20a889572a65bc2b529121584a78a6a5620a5c89096e0d623cb31612c55903c8911554a48894b2ca5794f2562e47d16d1211215b41ed7521431cbd1622d4554a4a4e5644a4b6a0e10d4849112111a2c4488b62aaab8829612923283292948c2d41ac654ac166a790d14f1949392b1225245a97220a5542b87d28e5bd1126c2e4aa8830ce31c4d8bb11e2449394929a434ba9432ca214918aca2216658491842a560c6a18aaa9a11e588a191211249d0d4144d491894aaaa588890d1628f8639290a65f44d8852f22ecbd95f0ce55c6882f15a18c31d4f17d52495848ac22c486a425382e4db17a2ec21c638c92ca584a716618e578aa91e50d2d)))
(br 112
(k 5 19 0x2e4aa98111e1e4ac92d0b21b4ba95f08551c938b7937484b092528a242948b1)
(br 145
(k 7 29 0x1811051621f4aa9972a64cc4848294e4948393d1b647c7389e91f51ca6a8a20a5c9c73365ec888a38b938e5841798120a5ec9e96733636c9faee105664414c710554ca396b28a3445bd2126a9383e96b2ce544a39612429481948711531ce39550bd65c275110ea2de8296728e28aa692952c1624849e8db296414a6a8a20a5c9292f69585e8d390e4a49f9712be4acc59614b450cb396126a4acb292523e534d5)
(br 161
(k 8 34 0x10e53cb6a2a0bd5ac458bb2e253d111374145c88fa1a15324e21d591aa2e44954530231cc786b27a57c9f90729e2d68684d4bb4542e29aa962be4dc9e94f24eab86392522c2bd2125626e2b2b5a2222a55c9992b10a2f4939a75b4444a294b47c910af91f20ec596534e5f4b78b91764ac429111052aa9395721a525c90b5b225b49f9672d2434aa99d2ea6b4a597d2e253cc09a12a63245c93d31a544b79372ca4cc95949584434a795927a62ca49212dabd92d02f47b2da4392d22a12c2d8b92b21352da3dae258431d3d0be24e13764cbd96f2d6454c094f494869762cc5a48b14f41c53c8f92d166afa8e13a584b694b2de514e7)
(br 109
(k 8 28 0x173242454a390527e55c948af1330b3ae257c9384797a274bfa4a4f4a68b5a6a55c9f92104328e8f90756428a869512ae58455d3727a5ac9f92120a41c9290a5245fc9494b1b34dcd198b0b70feb98b92da4348395710a525c7137086888a69595dc11c438aaade49c4857753c4341fcb332662c5bd270b75cc5c9112d65e43588f13347d9b25a0b7b4e1a5110694d45d9331275244d59d2e25849b94520a4a452c8517a9582cea7b362aeb7835ab22664a56d0853544a48f22a4b4bbaf6336554b394d2f216ea794910a20aa28b117a07b49c94a1a0acb364f95e0f65682d9372cc5184188d1124cc5a8b104492927caf28a2b4a494d2be2f44714741c26e4a49e9812f228c9a96b51caa8b710a41ca490d222414af94d23d53)
(br 144
(k 5 13 0x15933a1d4928c72be3e94d1112524f49f94929657d1f28a584828e7)
(k 8 28 0x28e4a4519052be52c288832925545994d21a1769384dd5919c4a49b9652c251caf94b2aa20cb691529ab5851d592be0c628eafa8a3244a54d29e2cc7d09ba2a49cb10910911acd52bc4d8328a98ad1a2184a596929e1f53716652449482a1a26e8a85d90541c5ec331ab1a149c5d10531c26ca329a5b422529086a4a554c78b322aaf97a105604b29730d663ca38d52c21f4a496d1675ac8513520a2cce70494b79675acbf9552924353524e4dd1f0594d6a224d55915915939d5f053a9eb88524692c4a28b5a4e18e5e85384296b13eb88bd2662b4a295f162ba84d55928aa68534bb9650fc638b50ad1225e9462b25545bd2d3542e639c968b15642e5570665155ccab92d2ea5559117a5bc31d2934670ca49331751065249a933162939452968f82f55509d39d054ac0b34cd0529e604ab97723e4a4739711a25e4a494725a4453d)))))))
(br 112
(br 136
(k 7 21 0x2244a45784291e16c4885b93a1fc2744689127e278a48ca6d84d94e2ec1129292b28c1a492a5a26e2e84dc9f9432a21648512213c468552ea274ac94b14612447a422d429c604af12952caa8911021024d85d9461025a8f216a4acb9)
(k 8 26 0xaf2ae5353b089292968a5885aae0890db5249d30251457a9a28abc8a584eafab498b12d4dc44d612145146508f25a2044e96a2b25255307951c12124e2bc3c9456146152d14959c369132152909da520d2a4aaa18125a514cc8a30aa5a4589712b22d54d2ea50c27d492f415a204589990852ae49d2117a5c44b569534958a69295241e82c54d13c2d442aea094a42664b89632b25a42d9755356b12d1d45355547cb28a38958655bccc88909089e6484094952c28c3d0a72924acb097311a1fc5184f95e28e8fa5209e23c9694356428e2baee23e2bc649290d64b45887f4dc55c5894913e59429ca31594b4534af2ec23c32835a525648f84295e2c45196e1852924792103280a32447a8a93a4a09d4a44a54514729aa48b111a308ab9610ea0814b5552ea47cb91450b7a42a69612a6544544494db26e5a49094d4a452d4712928c15c5197a28e5881b6a4a4ab284a53b44d0d))
(br 136
(br 157
(k 8 26 0x2f24a48386d1a26348f847d754f41769391f15a224188b329e4f494a922aa9582f247c5516d4a55525648c4530a1722445a8a58b549ca992b2862aa9e969149614acaa211e50c50ade07927a4d89d0b22cc5788b11e284448c213d52d2104852914e51c638873065bcc8ada55ca99811571f42924493d30655c598810ba6d83caea2eaa694b0912d436c9093a4285089116a6942488913a5d4aa92717224eaca5a1592e4a48612da5a4948ca25a08f2bc8fa4e11a5b8810632142152112d2d45b4b3129604538b4a9614e2253d0a11225c9aa1762da674328852d22b9072a65f48f8c716223e5389093a09d5657532224e5655511e6042754d12125295894a460b326c5e8d14f40c74849eab2274aa8bd256214919222e505)
(br 133
(k 7 18 0x3ea924e84ac9693a5645daca1e41370d2ac99916352c53d49274bca4a2b2c28908892d4c08568611662141ac4293629cc70851595bc9b94917647853d4b2e41729f9572da5c44952b12556460cc70a1949564bc8812da55ca787948450d2d26e8a825a4951521c4fd4b0a224aa889697213a59815d432ce55c9195113f4ac9694e256b6853a7a27a3089e90a6a82d4c724a5a4bd)
(br 109
(k 8 27 0x1734dc4dc8b1365b4418b30b727e23c488613265bd530d61fc16ea596b1061fc4688f1460ac48a3e4544dcb294d2d2544c793f5241f45b91f0fe5bd2b12b11ec08aca7a2ae2a68f86e12b2dc8ab0e0fe0890ae14c5992b0c29b98127a1fd4b11e1ac871372522244382b12223cbf9a72924f4bd9153265acc3895aae33843ace14f54d070a78d54846552511e2e453d4d0b34f43086b12b4548faee2525648aa5a107274929690f22e41ac275834dc5788b05f0865ad4b12b4fc4782e4871fc54d93125604454b7a5ab183f96f11e1aca98d51672e44a46122a47d2305ecbcaa659cca9692caa488386f2569b81fd4b19c438a98a993eb586749ba56b18568a32ce5e5831852569684f8875bc21cd514948d27)
(br 145
(k 7 28 0x1226397a14731c8708726c2746929a0f28289f865d152aa6054b28e4b52917523c292535631ac52cd5175053d55286438e714f31c21d6d14e4154b29a4b4b90b7ace0e42c8810ba2a23c98f0d66445b52111e594524891aa29e959532f6292ba8b129a1129688a972252828a78c725254c4792d2f64ad3d1ec2e42965c90e172478455794b48288929a50c6a92922c5e4535492aa58cb38bd0d653c2e54b15326c838d52524b527)
(br 161
(k 8 27 0x26e5a41e41e45701255315c3297d1aa31d5914d224358a39166e42a6aca2a176c68a5ac629a54485151524564a89932e2534c696720a26ea5b1e928b1ada22a3544554b29e4152b1594f42ec21c6145d853a0a5b4a7b0620a2b9931ce22aa3ab209d2ed710bb2145b56f15928ea68448bb4f45aca58bb2fa494aca92908b488512552c308bb1254545bd3d1596244ad5360460ca796726e2d653d1527a414b91211764dc3588b2565c4a98a7a7a968aa8b595528ebc8b532259c2a6a89912fa92890854453d695ad252aa242b68b506aa428a8909695f4a3ab22d21748902d5215644f8c717aa584846895520a438bb34254cbc8bd26e5bd7b0b4ab228cc796711a624d2951039225650c729654c5d8bd2f2a68e696529a6dc8a88a906204b79a14ac544b485eab234a214b4a9a17abe92b29635431c6a8a72965f4b48b52aa2c4a98da24a689896042a2439052e459d2d15352527)
(k 7 22 0x2e4948a69212ae2a6a8ab224e588c49290d12a2484bb98122a2e4638c1ada6443455529a2f44941ea52ac85f55917273a962422b2a696547c4a43287f1762b42449d15929cb191f24a1767386110a9f8a5831ab20ca5e9991722ea22ab788109d31c5e90e17a5882755910a908a9a9a142674e1953296194ab98d3aa714be9252aa1ac8f94d4a449d5118b39d4911f3024dc6a8852a22ec908e74f45642ec90a6e4f52d))))))
(br 144
(br 138
(k 8 21 0x2bd610c4a7e53c5152515f24661c63a860eaab8dea8e1a29b92752421d7d1615c42bc739752ee55c4e8c72be47c8693724abc89b94f08957d350a594f24a29e8991242d83057895a92b09576a41464489d18e49c91a0a0a39b130a5bc9294558427ecaa16a493726a1f493b321466a85ccaf21626aab84ea9214957cb89831aa5f489a7e47c7385194b17626c8597b29236c9f98729ea38b69432f226d270af09d5850510b31c47cb794529295ab214b2d6b98a4a9e1594ac2854503d9428999b14eab88f046a265790d1492965145cd4748c9b89197949d29)
(br 93
(k 8 22 0x4d4276a794214f0f69d850a5613a4689a8d612c4aca313b26eb485b8afa528982752b0ed571472ea5e54927a29a2eabd91e2d24d49e94f18b5150b12d1574ecd791325628cb58852044a4a294959c324a583490a27cb394521611c5154d13729e62cb390b4d422634a522768282dca14ad6114710a8683e85146f07e39c898a796e5e4b78a313e4e8a392723c29ea297b1e4142a58854dc86a4a28a414a696905d4ec1923a9055ec55d1313b04f91eab92b2fa5ed590a104723c518922da5344ed0b52427d4f1592f620a938aca9a5b41ed3513b44c4d5451052143254f14927c6552d1464e88284782ea769b95e20a5350d0a339d43)
(br 147
(k 8 23 0xa593b05911a2447b11e286649291aa149192a194f08f5cca399908929a8693508f55c94886923354a1015ca14ec2194b18e2c44f87f1b63553714d0ac942a393549423c4945ed570ce5094344c1929d89f0fe1e41429da9a276a484d10231c9ea5603794e21c478d521a9d89d90a29edb8a7a4651c3f88314325623c3fa9a2b24d482a4a2766d84ed8525230aa68a6a4aa48b587b26a3544589b31c690a1a7616aab94b3125ac2869dab226e3a9352ce53c4d5130d511e94853cd536c4a49da0a28651c5398e2961926aa4613750d491494342869d864a1a1926a84795a4a54d1472861aaa68db26e414bba4a578ab8ba9b65a4b78b4ad614d5acb7a862de828baa6e29a29ab6a56524b389590558c55d771690a753422ca6a8a2d45356314d434a58d52529d8ac9634d51f)
(br 165
(br 39
(k 7 26 0xa49570b721a124dd87d26a5645a94d4ec2593d0f20b753c86a522442e650868aae6a88101e94e14e244a29251aa1c43c881091104568870a759c5703543407cb311ac9883012c5701f2524e96e4f4588811222b4b38f61064d49e90d20a53491a8610e55d1f0a493528a4e834ab21e4e70872863f815d4912229c9a8791054a43e9891aa4ac8f94d28639cc714f24639c9294316a1c4a3)
(k 8 20 0x19529a35450c6a88b08ce3845b5628c28c585292da2489296d2864dc53969122868a498e2044fc6492926e2d4b19492d21169594347c28c4386386a3885356923e4345a94928a9d89d85923e59ca696d2869e8409ce2162c248c9295752458d4714324a3c864b062d6b48b09494ec495050caad2a68d587520a1f413ab094d5a48913b2da4149587d31250c929694dc2447114529e414918c72c29484e8a114e1426487d2d2244d51292d28690a05ba76ab985256544269c1286494a689b8d508b2ae2589d31e21c9d94232a8f89d98e18e7384d4a127624a4ed3714f3548690509a0b74eca6886a0a3548514f2524eca711f216638639ceb482dca10d526a948c71ce5189d9570713545b5990b5624948e74f43d))
(br 66
(k 8 29 0x11a15a649691a21924d8b48fa0fe1c8830e21924888f0c909121ab49420d24583e8ad2562445913d05d3248916a1125389d89e99244c5b44fa521929590b2462d426d0d0c726e22c868b20594f5450d524a2d48692320a42ca89455e444ca68638af26e9e97b20a5c46a52921a44822c7b2f627a649c310d11e89847cc921a258868d56cc2529e8895141f0b49375ec9e8a69aa50c2c94521a31d4f16913d192a19b525a624bd97328a47cb3864a265ac868a389636c95840a461f44ad250c71028581126491eab882a5225251cb49aad58578d521a31c4591ad285696914e2347909d07d0aa524408910d22b4bd8118792924684da7a1aa9189e94e3d9632160d426c56844c9b2cc44c8f0ba15a4f8b3a4600a5086a89b18e489921691ec1a93d36d93)
(k 7 33 0x469421972925d49d0b21e4388d52dc8f8e710231c50c8f0c92b42b44d0b755d3b02ba8e59c6a8e72ae66c2d87f44c9e8b509d1222d48692323e58855d9528a2349e9360914f41ed692b2234db175136d98828d527aa689e8351aa53873923252cc8509430a11ed2b12b28628a919462564a49188e1595ec95a4a11a27427423ad23243f88112331c5a847b3228d0b))))))
(br 148
(br 137
(br 131
(k 8 21 0x12d18128a4b5230624cc2848927a16e9d89daf60b72248505093b13cbd1152f6514af92b2e62f49d881136214519762461ac4e8a3a762d82765090e2aa2d8bd1462ed4f09d09b11e4ec958312842b933176112458be10e4ec2563449a8a311222c870da5085b19c102448a355c1b622c4eade65c8a9832564ccab8bb2f6568458a39572849e8850622d69197b29e4cc5e8ab91a28e518ad192578a79451734cc919572a6324142b99811aaa385d97a14295893a7a2149f)
(br 146
(k 8 23 0xa98ae09f16eb98b89576047046909ea385090e13e428b9a9e2e221d230bb4ac2dc10ab8a8e3390d057cb58bd52d8118151d350a291e2cd3d0bb2aa23d7b1150a12e2234be985176a38a695e998535450bd4f4998c08c0b0a5c48695351ccbade2de05721c3f96b0cea58af2a656426c869765ec13e2baae0ce2f53359c15926ca1036b023e8193521544281795e302ab8a8971634545151a2ce84cca128a69ccd96f2ce36cc1899abe2be42850a9e54cab85bb3ab4828cb888d13a55c278db11e0d24fa8a55455d6f1694f4cd96b21a4d51f)
(br 176
(k 7 24 0x6141a46aa768693d1a25b9710bb2a29a8178a15bc10a5b8412ee2e52d13b4ac4cc4ad4f2f652d1502248a9c92a22ec5994f4d4ce97910a52cc697d29ac089d86b6141428aa1a4f4ac97151c5b44093d2aa5c557057a8e344b88bb14d19cc28a785da8e544bf9232d654d352ae41567)
(k 8 29 0x10a28486850a8a4ac15ea293d15a5a42a8b73321d45088f8939732b254cb39b129eb588f93a0f2bc8b727a2f2a589b09b2d22782ab3a2ec1943a89d4b5350651474d4810a58db176b9aaa05988a4b41a4810ce2dd8527a4292b534614aa8b92565b4a2a7608523ccc9a533a2844f8b6935434598a289f47c2844097b256238a3b1a554bd09f2e62f4bd89aa1a48c95aa22f221c434a7b028a85b89f0a228a6a92b1552ce3397b16b2aa238c0ab228a5bcaf9770ea674bd8aaa0aa896925a17aa68518b3b4260c2f5810d14146054f2d2544a59ad102674bd9772aa93852d7933a27ca896d09d4ac249811026b4bda2a28a0891f57151c302a292b4f557))))
(br 157
(k 8 33 0x5646d83484588f0ca26c3888d1aa3026d995102274a3a1a20a5c8a7a5620abe8bda6e5a4266a7aaa52427e82a6a29e9682f2b7a9eacac215e3c92710510510526c6d8b353d570ab9b614e2f48fa0a188a588525a5649591f2fa2ee868aba4e41489035a1a2f4b697f2aa5c49587d26667ca39271b647ca487925a918a5853d8155caa8d523e4b53d095aaea28bc84283090e4dc1129ba4e478bdaaa14e189330db274414bb29e15e2044ea1a16e2ec7d06047521a308bd2562ec8295524e5145794220a15420992306414998c92ae27a9a93f31a112c095129e1726a94556507)
(br 109
(br 147
(k 6 19 0x29e3021428695115a5145242989b53c9b8a7ad65654d12d5542bc5189f55c9e8508af292a585097a14627c3f88b47c5ec4f90614d1365ecd598329e2bca499d52c8714f17a54d07)
(k 8 24 0xbd5bc2b94d53c3f8a292351c5d8a882b99d3026bc4390a5552516f5ec51483ad628a51c9a87f5a416ea7823c59a4ac0a6618748d1f0b732e0faa399b2de2e54b044ae641d1512510710ea78a313a4f42251f22a6a891933107524458ce19d21c53cb723e9582f5691369b89a85baa65ecb891f2f2554c48d527a29a5552322a62d2d12327e2cc9994b136534408e2a924b4bc9a9149434274d50871125c9051814acaaac210a26c5d88f93e53c1b90722a13e0f4429150d623c8fad65b4b09692a24b49f92b26e19cbdaae0bb2922749b92b54c2bca314253c1fc8314921c21c9b1511c453c44ade1af45533099a2a1c4a688310e41c9e94f26e5bc958a127c5cc8a91626e28c55c4948295f284b70fe2ae4f850966a585855329a4552d13728e4acd392d47d59))
(k 8 23 0x16e06f2844f97620c2ec8b0bd26e348c08bd26c0bd4544eab24dc64a92192554448831595348a95e13630811ca694f494388c913a24a9b85da9243493a962964341ed4f0d26a82925096d62c639512aa5341d89b584598195450a6a92434d490760459d8326e306b08a58a313a8a8d60b911622452c9d07927c5e8a59aa50829c53453a9e5b441d456048714f2aeaa82b222c89284bdae604596f26655d1526a5145e9535649b8a5992535494ac60449d51133454af93f2ee20ea78b9ac212b604b397724ea594516f14eaba0a050a969288295e2f46a95729a5844390a09b125086a589f89b584a392753ca6893aaa29ab6899a0e5ec51c8b0bd4ac358aaa8a2d60c910e5854b256a786b2da51ca686152449443945455230afa4a55d1f14d09b08e5185191248c278872ee2de938acaf63548f93710a55d2d12314b53caf9592aa2ecb09692ae4b53d))))
(br 138
(k 6 19 0x65428aa1a965c49990724aa4892b5219517a57d4920e53caa94325628d53332146bc8928a1b2a5c46da4629e494524b926e85827496891a9653d492ea5c4aa9795845e58309d44c48d05)
(br 104
(k 8 33 0x958b08b0a9241c4acbd90b2ca54c539232761463c89b13eb78390438ca448b78d20f2525570b90f41355246136c44d79079087525271494f42765c9aa968a490a26a0d2362a29b7256284a18c724e0d28597513a12451885ade2e29aa920e45148907a44d25147246cc8b8a0a20ac489586d896a764cc4d92b332274bd86d93b51d2712717289850a1626a4144ec8f2861f44e87a12549d932ca24a44ab21ced2850c790c786918151424a4a5d4939711724dd491aaa5828a99a5a50c54cdb2d652c26ea98290d628c468393a2694898814945c961082a4a85825a9a945292a8a761134d49d8292aa0f21c98910a204a394f2665d4a596b0a1494b294949c5249ba56274544492ec2840bb23c48a4a52c4e9070d65ecb693d0ba53c4384f2fa31cb789e90b50c89ab22045c893a760aabc873a5618442882a461f459)
(k 7 22 0x17b25a3025153d1335644b52b0e713a2bc8f96204f2be47cb78bb28649cac9334954b0938a721c1846b1761422791f434142a283c976544d394726e4cc9192b2ca5d49a8abac6296b896f3025b4a78b142c302584469591764acb127a52d3b))))))))
(br 112
(br 109
(br 91
(k 7 25 0x24a14922425c5793b0ea18cd69132f5291255c4b48948a6892a8a1d4a79132564ec3b912ac8449370892da555290626643897158445d3912d09723c990652d44b4264c52e4524b1041a4a548449460972f44f8b116a52c448a928a24826d2d1651943e94b1121545a9992e244c428969524e82744295b514524631461ec479131624dd210a326e23c9d9390f60d6a991f18911e4184a55315c5bcb944426624aa493b4a4a29212ae45d0d)
(k 8 30 0x9494728c2a851a4a28e5349c9172b20ec248911062643a8c52529695311a18a5893b0ae194428349292b48f8494a32c68889689694644c4291723e1543a88323c204b507f25247c8b9272e423c3d96316320c14d3302e15c4d8419161dc49c9b8ce2924acb193925a4dd2103d9064b89ba2227218a948a924a4444794b28c24e96845a8e89842a1a4f85684b88909b4a5250a34b4488551534443a84d96a5e8114568850ae948972ae25299851a1a25229293a4224e9288f896a6619c14d83346484b1a6e2722e494a221531dc2b9210ce58c4b91e45caf))
(br 93
(k 8 39 0x54d4b24e14454a8a5fcb494d2c25b45152d14f55c2b53f12d4dc0ee96a8e5d4325592ca4ac4791b24a27e51d130a724aa184f8a48d2908a184ba5a99827d2924a4848d88f2ae9c8b28a71222743a93912d2424f8c924a4ccac9771bc51c8d15343418d1110613e2f49091115a4ac4d95714e25ca3047a4a5884a489a8e4fc8d92b14e2bc4195757c11e4a5512d25144e86b2c24e4968549d252444c20d2d48426d11113152ac8748a990d1f56509728c4845495e149494b12dc286a28a48af2349683b94f54c1e43309e06f494b10b126ccd8c1aca106bb84d93e8b84d9211d224a518b128653d0b)
(br 133
(k 1 0 0x0)
(br 91
(br 77
(k 7 20 0x65d1328e4ac8511349454d1b1294e427575146272484b516f10a4e433a6e1d252c94a6624a2f5550e926627c869252b228ca988309a0c21348915e2f4484855144842eea3a264784e83c8b12423281514644c2742506a5545e88896a18944c9090a2182b8bba762c4b291b24a26eb591110d45c3a4898b154c4792e0b527420c6510a4345889929c194b9)
(k 8 24 0x1390a321a418852765142ee8d96b0a6524ac82ba8a25a9d9170d64442784525c214494a4a1a45c8893e236494a90578a905d0571e44f92e3a45190610a3a828c9f31420c7d2aa948b194e4dc224b907d2744783064f906274478a989e1062186713b29c58414d4f25c11e9d8b114e3185882da86b9894a6614508c5794632e21ac98a323647c4ed29266898f612957c4b4e909f2b68b829b3629a31874aca28c0994b54d44c1953309f252434a4939266595470b916120c748428e94a4435751294443191726666ca19392b29d828c330d29582a57712e27c578a723610c319492724acb294524a444a591726628c7b08da4a24a8689d2c48b))
(k 7 21 0xae23ea98830368ca588f62866495f13226c20c9f2c625299847cad84291a9495514e2f4589752ca45ce913b1d21d29491b24a57d4d0329d22442e8a719726c4c8752665d4b38909295649b88f0ac97a9d8b90869683c88b13258c4d88313e8888d89f28c27cb092d0ee26c2b9212c628cb5848abe22c6b)))))
(br 137
(br 116
(k 8 27 0x6da4e20a1b4144ac981062324b5b0a0a2549432be15928e93ad22cd4516e2a69f8968a9534515610b3136534b0915204286a899d2964fc8f96d2ea554c09792f421c1a5770ce2c4578b94ecb888d13f1455345149f14d3242dd3b11a908a691528a868a28bba428d85b82dd531924b4229366243387f0af1b45c4a108125c36c8705d15e5445d8b32f64ecd38a14845186280651145ca4e59c4b83ca0e1b4acb0a2b63389d1025bc204b7aae2ae968a796721d452ee2849f13b0fa624428a5aee868a89590815546492d14625c4f8c56b44ed9b02bd151212dd612352901fcb36049694508b1669d836d2d27c588a317a47d23)
(br 144
(br 115
(k 5 23 0x2761ecb88910ee4d44b8630fe146a58573162044387513e48c5796b25646c3c889)
(br 109
(k 8 24 0x21a948514948509aa3eaae2525a52d0a68fa2ecb4a3628e4b45f12528a2a8a6ada25246cb088721a614ac88d2d2454938b50ea494690870fa9586a88711251c5888d4fc21caba7a1764b4176a392d5bc8a9274d44fc9593d2d22149391b2442e64f8d116246c3b95727e08722cb707d224564ad09f26a5bcb593f24e1dc5f16d27e9e8939228f84b4870fa49ca6a4609710e284339a728a47c3cafe11ae6831b2e1dc6b5590d51123a929069cd55fc1687d2362ec869452525b85b97723e314ab8d52c4a3a7628e2463488d08d0f627d4508561c5a97508d494194b10b12c28a84a51523e53c5a97525a27ca688fa8aab85b93f27658c438c4aae2351b14d0a129aa292549c4ecdf95735a2ec8a9233364a50d0851524f43b8b116a284938790a93445f8478fa2f248c8692d27a4ec91354af)
(br 91
(k 8 21 0x2745889f0b0b2e5d42754524a14228abc9351626fd1b0ca2764f48f135236d584292526a2764b97513e598a2a1a4d89d93d26a2d4588aba8a09b4ed0d1aa0af1164293e69c26c8f10ea381f59711a23c4f8af20c2743595215b51d1507d2521ac4b5251522522da8d9425d44a51518950c2746507d314286bd91e2760fab6a1a2e6136afa8a09628e9493e10d2bc4aca7a76589760ca2a51f0949152b621c47c0351cbb84fa9a66c8d8a3a865b45353f0a14ac9e8509154d41125095225c284bb0974b4a3)
(k 8 30 0x11f1063d85b102274348853261acd388f0598489692b250c938812ec2cd2913aa3867057a8ead94d12e1668f8830b321cbd92d2564f82cd470af2ec8b03f15c312ab8ab95e4b4958a32364d82454710e63c588d523e5fc8d8a35dc2b6578fa15e46c409a72863545985d92209b51c4887509e23c6289d11243859aae075166bb92e09b2bc5707b18d3b0a2831a1a10e598b54ec968d51465f85f819c439666487f0ee1474ecb11aa15e518a393e10eb98b38ae2ce5cd2748c0b0a2a4f88f24628a49d8f15246caf2de2144b8162578f69d92b11550c4551f08a86b11e46c8f95e1a41e96f152214ac92b2ee25caf93b20d6b))))
(br 148
(br 109
(br 106
(k 7 28 0x12b07f214ab9270871ec1582105e2661e8431060ca4584f0c21dc3186927609e22cb704f90e4c9150a11f41ec6882309a46c2d868a2a10c318570c222c5b84f95215210e5c9230f62668a91e07d0872143d2841b44f86928a46cc282129e1fc3e8a113d23cb302390d27a1e48a9321795e13e2e48387724e2ae8aade15e1f45c83ea2a2de478a11d447c5491215734e4cc4f92d2649384c90e20c44899a7641c5b97e13e2cc9d)
(br 169
(k 8 25 0x13e086ab95e2cc4b85ea0e5fc4188f1070ac5d85145f8832b24d96e14716c990b32048f84da5a28a8d89d1272ae1362185f13216d4d09929e71c4096f20e9d82f4bb1a22842dc890be0b64c8bf0bf2042049b0b72cc4e84087713a2bc4d88a3e8508ab95e66c969551366fcad8abac24ac9a97f1152dcb381f4bb61c8f83e8b746c2244f98712e2dc389bf166176a392360415e274bb53cb589a9471470faab8a3ade59c4b4971575641142d88f2462245689f5142f84b8b71a42bd8724e2cddb1ec55c5b89a95551c302ab90d2aa8a8ab95b2d66aca389949c2f2a2a3e2c29d83ba361368397229a2a2ab90724ebd8c089f0ad55cb09251765353d)
(k 8 32 0x1832242252b2f666c23ec7abe302a792321a59c2f2a2a6a12d4d4548bb31a2148a95b15eb08ab935166554455611612bcc29231614348f92751c04551da513a0fa42853d354b4336c0a4e2dc49c550b6a6a5e84d4a3ac225ccc8d10aa2f43e89aafe56cbe9711a75644d56d1355ac9e8ea25a8f8604af4145355515555c5e4c2a8a2a23029992d246df8cd92d4544cc66c5a4a151c5e91f25a49cbf95527a5642a87d22ad689e92b0b353d1b08524e5ec2a92b15555c3a9152662b45d8a113a6fcb591b63c21c8f8999365a5251ec2e45d866c5ca9a59caf1524ac49c9707128e53496aae25a628b3822d1f2aa938a112725c1ec8f042a8ed692b21c2d26059b5ac4d49693d2dedf85ccab99951c95a2a32625a5d8971165ecc689d10a154b69150a155d0714d14d10a545472e26fc8a92b2ae2ae9e96b2aa59c4ac97266a28ab816c771c1114a68b31525a4af28a35a8fa4a4f93b)))
(br 93
(k 8 21 0x55ca38810d251426c51c5c8468a99363baae66c2847b0b31361ecaf03295e2985c90227455c970af0a61ec85034a8e285931462da55cbd93528a6144e8c1b1e49c95857ae60ec5fa0e11555cc98a320e9693e08527c868a10ea2cc5187915a25caf8831025e87d04ba9e8d857c793960cc1f44283c8832844790d146a997d1534541a53b04b0bc0690ea4b8771063e90518a136434850832a426c8b02f4543283e91e28d7706b0792845484d91e1d41f49708328c710af1424f82f22b8c91e41b57d22a21ad48615695845f4d11450f2388a123426ca2953274b7)
(br 89
(k 8 19 0x339230f6b381365794664c28c22caf21c8f843b4ea388f91e2be2be43a5a2ce2b6a393325a57c4797a08b21c4cd9b3269d8a693d276494a5afe14714647c5e94b2be2965452321ca689f2febb84f89b2beab82bd4b54c28c970a12ae69c8693505634ea6896af65f42842a49a9451a4a988517e26d3b08b1364b515042afa438aba4a12e998a987b13b5dcbd13d47c52c8f93e5b8d385e835b2e2a41597d2dc2dd4f08766c5f44715318c4f4a79aa2b51b)
(br 81
(br 145
(k 5 22 0xb08bf17a5fcb8a965cc8f9a726a514b599716161c9684f20e5bc549770b595e15ead8579aa9392b)
(k 8 33 0x1dd4722a4488b20e3541791455347b2245349f0e225c5489d2dc19c6a87b13a4c8811530a115e1b44f89d09e5b91a0791ec9991513a0f4af85112e08a22c5b88f12e2a44e93e16e4c8a98b60f65082720e204b907b15f35457ca929e4cd1b0a98d65cc3f88f15a274508670aa46c4684fa3e49c278a98fa2043d96f0c21f80f42a46112e2841d84f1ec8ab6613356c4554b15acd84489d11a318514b708b1a21dc20d8b2a223cb088109e5bc548e1a9611e3183da4a11a83823caf0f22b433942a390e11b2dd2d066c7b2364397a1720d6508bd4ac4b4868af2fc057a8e49caf9330d6a58d516b22c5e88f13a5bc5489725a4ac9f17c0f627d4d0a121c51c2f09f1c45e4211322042848d0752f49399b08a17c2d8962a62344cc57a8e4d847c4f55725a5b8ad97a49cb787f05096e47c8388f3165445e99b2de49d4712d53d77))
(k 8 26 0xd616737e494a9ad605c2588a8c61421b8770578ce3d8aba0e5ec54d2d2564f8bd06a0ae478970fa5dc1420ae3eb120c60d6adaa615b2aea9a7615556c06c6b1421a82a6454b492d5e4571152e43289d29a09e5e9551a42143e9531922844e94d0ca4ed4706b1424b40c91527c07b2f44f9121129a91e08526a4956913560451d154340ae348458d62743c86d09e2343d8773262148d89a93b52c22d4714209932e2788aa8e22c131cb27c51c835dc49463c8d29a9996e15e2b6a393b2ee28e4ed0748c16e434691421dc198d12465bc408a90b62b42287f13b15c4f8bd21c0671151ac468bd2a6a388f1475acbf899a4e1f4af30e5dc4b90710e4959b)))))
(k 6 25 0x15e12728d2328e15e439892b25d4bb93d24a204b987515f2ec22a5c96b28e1d4b98770fa6d8928af55c48c851424ec204bd0969725b81145d08e8d8408994142a4e7))))
(br 92
(br 116
(br 93
(k 6 25 0x4fa9253cc081a49f4549e93909b16c5189728e5643e89d1429494327e4dc998509451525849c9152d656c9f9432662bd052764348d90b)
(k 8 30 0xaf266938b727e23e48d45048cbd89393ea494d0da28aa79b62dc2bc9713a4dc8f84f98a948578975c4455610b74ec07b53d150da274a19632364fc919370d647c3a8c52762dc8d040a524ecb31515d4b48a78b8a5249d3912916e2cc4a55523648cb186d2e247c9b8db2d25d4a693b28442c5994e0af12e6944e9512724542747711a9497529a42c8b93f2464ec5a9632864dc5197e17d2342348a9492a229c518a496e25c45aaa5a4c294d10e2d48f88f977246a284bac66244a4a293e8681dcdb13a2849f97506b47c53c4ea662eea69432761529c8b31224dd591450ab93e2348122a25c514a90b088a5a4af14f4e45149cae229c4a44097e48c5988a8a92e24eca69422d2234a292343505055c650da694b687527294840a4e564488b315e13e244c511a544ba8b50c0a0a544ba8b54ed3d))
(br 136
(br 89
(k 7 23 0x29607a2e24eca69554e4a7a462468589d89e2729b86a92e0be4ec4ed4b47c52ca7a922726d891a0a2722728da2e26e5d84f51f56436c9d91b27a2043146d4a421c9e9712164dce08a315527aac89b28648d2d04ba3627c828db61452c4f8b71b645d630a5a5250d15)
(br 81
(k 8 29 0x49c49c4544e523524db1aa15536d3d14223c29293ab258c3553f12706892336d392e29686b12751c1ac45453d4b27c8397e2b616c4384b50c5389e9392dc5dca99272924f4b194347c0fe2a26a89393e1994e51f27e4f4968ac85a296272ac88a06f47c7b0d5284db17e07d564c292d29e4fc5f8a1454a186b14e95857d1542c14b1ec9c8c2a524b4b193d27e0a493949c7715a52c9e84b2c626c2f90708e4fc5baa642c479b62fc5394328e2788f92d25c48cc705789f48c9398d2a231ce708704f23e738c71321bc1aaa796e296858d6a5a1ec3149746c13a27d271421149691511e46c2589b14e25ca38c51ce42cbb)
(k 8 32 0x17525a2b64ed392be4fc1f581332534b78af1aa16c26d4f14f1ec5551523623cdb1ce29c638938ab93e11b554ba9152563d95125a51c53ca717e31c738b71aa2640579328a89f18a2852920e47c5b9710b74ac4795f27e4f43153b11526c829b52ce534a786291517749cb796727a9682a2938a6524b894f1273065bd4d14d4b48393f27a57c4784789b4ec5b91f5d44f49d86b1272769595716e26c4796723e41d810bc8a6256bb8452b234453d3d30e23c4ed072ae4dc18aa694f524b3a726daa608b18e27c5386b48c93ac626e4b49d91f11685853c4ac8b93e12c5793f28e4dc4149ba7646c9e895a9a5447392d2ec9189906621d43)))
(br 104
(k 8 29 0x99829a922bcbb13239c5b92313925a49cb589c9614cc4cd7f1535d483896a3628aab883979272585150d545c4e41f4af24e9184e52d14920e4ad534ec25a91a3e25aa79b611526a6dac60bf2369691542c272a291f2fe2644593b2ce49c8393d11a5ac538e718e43841d5325647c91a0a25a4154305788f0ca59c3e84d36c2889714e25a5f8454db1ec36d3d20e15e29e6d9633544cc5b04d11e16c6f08f2aa1f46a90e10ea183d98e1125b854cdb0db3544586b094a723d8a9ab22b2b597526629c639632868f836d1f2ea5ac8a9612862fc359574ac16c2664f8ee5d81aa948948de544488ad13a585452c68d88f8bb42c21c60d2339c5a4478bb414a3)
(br 133
(k 1 0 0x0)
(br 156
(br 109
(k 8 27 0x27a6a86aa4e564aa93f2ee08e3d90504c835a5a3d88f122414af9730a31943497114d27a53c8390d4a4cc89a94955c29ae299912255d4514759d5303d95ea58514a34540be0f651a5a5c4a29152525ccb69594ac8b8518af46c11725293893aaa354b98b74342d95911e5142e694a0a25232886a364ac5251518a99823c9992b29255c83aa69d8a383127e1b49e92b0ee2bc4c96b29a5dccc9ad25a524868b5a6a49c8d8a2a664ed1f1172de4cca98a911f51c9397125a4ec4b5071074152305f0af2666654f2ae1143894509b25a548baa921fc25a4396a2444689da0a28a9184dcb0a8a8a82a52947cb3)
(k 8 20 0x13e2343494f2b24ec0f68288289da364554b1462b29e86f13b48c46d1f2cc27c4694f2b24ec77043966a495712327a5d4a19712be56446d532769683689696657c8d8c7276564829ce2925f851a5612b2864690729e59ca48bf26e4f44ad2922a24e20a20aa987929e2fc9f2be1bc27cc793b45c9e92b4cc4ac9b94f27a2fcb598928e5248a89da862189ea364b44b4a30a939cbb13513650c9694735a4ecab999256524ba8bf2b21364a50d22a414b7))
(br 109
(br 169
(k 7 20 0x1572d65a466d372a208e614bc95b2aa8a8ab96b59c4097f0a4a2a354b715716e51ca7a8a0fe13c518bb25a26c56955266938328ab8ba604628938f263449cbb13a5441f4b71275145154b1664f54d040aae6a49b9551422645ad7327a4ac4e98d25a8f8c086052753c9591511e5fd230a30fa31453c5b2ce2850713d23e524568a113a53c9b9070864cd3b0770332dd1b)
(k 8 23 0x314274b091726e3159b22a17649cb987b2b2454aaab61429591f062a9a4554b0a325ad688694925a544a693f2aa5cc5985187b2aaa7893a6a5ec68cad9b131a5449f89b5ac51d6d25615d5707711e8383494b1893029390725620eb68a912d3148291f22a91824ec798529213e15555c8fab6454829660451ed2316d2ae95895ad615c8392d62499a8a14515729e3d8992de3158946c9d82b65992321a0f4990991f4378710f227a087184a5a9e4acab88b28c264508ea14653cb705091f49c599612e655c9693e11b20e14c5b90e4ac4ac9924e2786b51f21a53cb48690d62fc458532764cc890b30a64789b8518c521c8f92b20e31a4493b116548918af454d5))
(k 8 25 0x2c206b4dc9f20e59c378a724645c28a91a7a27a26cc69512662849691f1328d82e98e046a7648ca289b0ce60ca689913e454ac88d94529a5654b2cc8713316682821a9d8a65f8ab94f3065b44c9052b23544391f17e4ed2b0bb1474b48f84146a83d08a27c9f9450af5ad4f0af52c9591f18e13e54a4613e839572365180dc3d88715e10c4589b2da4d41744595326a9da364cc1772566a96b2a653d450ee10c299331161a44693b60c8a95929227c868bf20a5b82ed4d0de4dc8295927a41c5354b0d231c9691706526c4691f2ae4ed27)))))))
(br 87
(br 116
(br 172
(k 6 24 0x450bd094a8ab893f1942a849224a485901ea52368ad0656b4525891472c48b9752ca5545a88f9221495152d02d22a508a9)
(k 8 29 0x2d25e91718a2c48f8a79692c2524a196b2e252c9988b10e2449d88f89da7a52cad93f26659d1b18928e34832a7224e828828b7454244a18873025549f8a71162a49e93b0da49cb10b320a4f88fa9a236414495144696d02da325712a61a54f25a228324a98b711a5c54f2c227c9eb0a5345c55520e6640241bb16c518852ee54d4f0455e4c78b34543693b2fa4f4a69552f63154906518a5548d8620894542d08d0aa214449990d20ae36a0a09f4144689213b27ac2a420d21122b659c8fa424f95306149f23e4488511410a4f8da14f26cc90c946c53a8a94851d2d2662a44590522a2429d91f22e49c46ac60a6995152908b513947d771212344ed6311f2922ecb11476244f89caa614547d3329e29e948214468894a45494d28658d0511b5944a55507729654c9f8b314e58c438a91222c4b28525335144cca8a8e50caf9214546049c8a945d0d))
(br 109
(br 162
(br 144
(k 6 17 0x8f48c5857929e25c3e86a942534ab8a5a4a24a46d6314b4dc312519232765250d17616345c9b97310e5349292d02346c8686a8bb4ecb300ad4d2ee519752922b29c83e90a46c549352768f81ec5891528cb7)
(k 8 37 0xfa1121943eaa61665e83392e2844584491e0b32ce4fa664ec5c4c9a460f648c4ba3613e1231eca111e6a83551f24a6fc87125312318a68632dc1ab54d7930e22c4b86322e594b69692b22dc9a9552fe49c28ec5abe534ab96b29653c5d9372ce26e494b28b3a5248c6a93529a9989bab64ec14748ca947c2a51b06726a53425d534341a44548d165414c493b25254c4b85d88626a4f84b8ba2d41ec9123631254c5fa1a59a7214f189614b89392360ba6a88f4a44e55527a1aa9296116d5444a4a9a920fa5e89111a2c44a45e9354544550514b434a30650548ae2b45088512e57c48aa65849383da364b48b93b0451a4272438bd0bd10e195770fa49d2309e8f6318a4aca0f60bca986912e21cd5059c8929e1dc488ca5e4aa8a11524b4428d527c14725aa98bd11e3552529e47c9aa6623e828a4a6e68823c692ca35563))
(br 147
(k 8 29 0x2ce8ba6628e3397917647cab8bf4346ed5b27a1f4ac96b10e4b4c184922a52c55c23e29b0229a5193d25a29aaa97f0d220a4d5390a31814cd5b029aa68a8b696b31656ca5b061490fa9997a266318ad90e9484150d4844cc9493d2d621c969214ec53563099a6e58c5198129a928122a99291369b99725a56c54d831534ec5088a9468882a2888492f64349e9354a49ca4626a29a4d44b88b10a1ac9ba52146908691374449d868a6610e2c93914f48c9e84b54d10e58c9188d2ae4449097e2a4d5)
(k 8 26 0x598598631462b6a593f26a28e928d48fe6a8ad9814344e4a99112a28d8a99352b2544ad86524252cbb12d15c46c9090d27e54d231472a246ca992d2461f5331331354354905090d1ecb996d28e4e4ac93712e5ec5d87d29a0ae34e9b9674ccbf89996e20a889572d61556251b0b356c5a44dd391392dc5d8b327e26e4b91b2cea982647f26e1664b89f0ee5fcb583daae2dc46c8703e8c2518599526aa5227a2468d8234b343446d3729a5445b8b12b221ab189ba5a0b546c4e48d2928883b88f0864e45890d12ea984d4993446b5330b70334dc5d8ad08a10d29032921434a691114f26696899ada4f42da508874a4244b103596653c488b15a447c3194f0fa5a4ac93727a24621acba524c85b83911a54846aae6a896929272224c18b72c610c4b93328e5248b91f0ce21c9186321a2c4bd1375953b)))
(br 93
(br 153
(k 7 21 0xf24149687b16656c5896127a4dca1821a3da72564b096b12750c9b96527a4b51701954527cd114720e50d5113d11e4a55f0aca52b686895353c8d84e4192b0a2e4a4b2a1a5a4a895925a4f4a79074ec554928c7a2a4b4b68194b4a2e3149d93f28e5b49694d26ea484915313e52d292364f424a589290924ec8d92d2964f54f2dc194e7)
(k 8 25 0x27a53c2f2a78ad2c21ed5345c2f4d10d656cb696b2ca54450d4d14339c2f453d534444f5291390cc22e50ca696124a2f4aa8d126ea28312ca23c8890d60c39c5149c92927a23c7390659c29ae60c9174b30491621dc2b8390ea29cab88f2ee2f4b29531a214315c53983166888948a991a5144a5050c94d45557310d20c4d45696d122214ad97528a444a4a7226aa185987946c2146b02ea6e6cc9490d30609c429bf2ee2ee5987714e25ca2a4259420c909623d84e48f4b426c4b92108511a11e5889b17a22ea996520c15323c8d106298418a1a0a66cb28a10ba15c589520d60ca2ea5a5ba7614348411a5f99730a2729489b434968a4a224f4838a1a6e9389f))
(br 89
(br 115
(k 4 13 0xac88f2922b4508752f62a44c8c709935488905)
(br 145
(k 8 23 0x1aa04e1492153b08d28cc72a611c1eca714f52c8d8234c0a523251714320a47d390ba9324545a8ad1224fc908c90b40c229c9498926431c8d21c4e48297a09ab02308309924844901946a89b1fc9da9e10ead86b27247d771112765256318114718e264aa93f2c618c8ba9628c45d1528646c48a1a07b45c4d93e0f610a8291e0ad45c4786706b08f2341690e08d52c4909ca524f8a5a1a2426a84ccbf146414908910691341c8590a3354c714ea28515390d60c711a45c4783da76648994a42351513b4142346aa420551ec4688f13d354b386aa422668b8bf13625846cc958ca9)
(k 8 26 0x1292964395727e0fc9b98f2be27a319430fe1572c29da1a56cb288b95b4b44a56724a06a8f6438c908a2341fc3f08772c4edb307f66caf88b89e94e22e908bd11a26c4b8c621a29c1b2caa789eaa209145d5314609ba8a2763594f22a495392fe524132414a696d2a2564ad8f62769492d12953caa96712e4dc9297f2fc2a54311e0ce5191b1254f53313d045c630f652c9f9533554f2da1645689b1652645e8a34441174844ca365443095320a12ca39152b22a563)))
(k 8 36 0x4ccc793b45d0d2ee5943f95b17a14c4947b2529c8d126e5b44a49a94621a4392d14f27645c58a7a20e554e714f27690894b062a252cb096d2d226543042a42b189087916222a11a52421cc721aa28438638f641c3b8072a629c0f84d8894543582b09611a3283d15a0b52908723c4a44689208d4a47509c8fa1e44888f2f44a4d114321a0f66a8b129a4c86a8770ce4b43283d22a5ac9f1452b623c8692d121455631491492f2a293525a2f44c95320e145534b5a5216b4a4a19aa27a0f6638d54e426431c94a72284b590726c2524d91e9384789c9aa7385c43c96529a584a896711250c4c92d1841e8e70a74d44d56d2c643490a365189090a28a54835835a524349a9633244853b48c27a2362dc0c28d8c654c1f48a8f627ca18e753c185930d529e9c89494909251d2715329e1d8a994723ca307f45c2b829ca386b16e47ca331c54d3b26e88959)))))
(br 147
(br 115
(k 2 2 0x22c2c483)
(br 77
(br 71
(k 4 14 0x2f4379052764dc50a6618c8395722258c4c87b)
(br 149
(k 5 18 0x544b793d22a4b49a84e8318d21e51136c204bf13e5cc525331921b69c828d111944ccb996345c538c7)
(k 8 37 0x1292f44c93b242214888670d64343486f0fe15c4e8a11922c44fa4611113e9497b1d24b44a54d31e5d4b495715751c468b12ee594ac96f0a690255c418ad1d21c43a4650e951c525111425955312928eb585094741432654d2952c4b414ca592d54d3b0e915128aa6a6658c24650947276264998a34d45fc146aa90268855456a529c8a28e948422ea2a4a25a06f0d2c4a52344b595712928e9c9250889391ec58aa6162998aa85aa9e748888a12341ec224872723a4338b128c9d058a8a0d6514aa951242919252c64cd3d09d89986919cbb8871331ec4f89d9069c8438a652c28c94a0e48c534a10a15a45245eaae28a92891a4258cb2a1a1a74cc2f56b20e2d6b190d24255d3736c18c5f94e28a664b69672724f4908a117a13e5252920a4ccb297f2d62d6839170b122e54d3b24a20e2fd0d13356c22e9991a2a6a584316b20c4e4a326e444bb)))
(br 83
(k 5 26 0x4ea5647c509491534443293529a51c2b863a761223e88f21a4a4198452c628c5e8b10f648c5f8d5)
(br 157
(k 6 22 0x2c52108336c4b96326627286882a5614c2c4e925a1760aa2c91f142204484c91a24b4748892746a8872444c8b515252458cbf05f90d1621ec4790e91929)
(br 161
(k 5 20 0x3a4bb1a24ac8f9111062f4868d516a2c45489911e28c2346aa46534a48bf)
(br 109
(k 8 32 0x116438772564f83b8c609f2741d4651322f48882242255b256256b797747c968514d10894a47704a54d1ec3a92528448ce90e923427c7121c08a4398a5185188725c594ad9112ce2c4509572d64ac318972a6358524888635bd6300fc95a3e4b42a8210a4a8a3d84d1894443b69182752b5ad6f2c623ea98331622f4a317e28a27c6909f1ac5148b0fe41852494a4622cb589725658c1fca32a655c748525293145eafa0d622c5711f0994a45091125a5945f96f2921acb192b2a62f828d210a31d245c9d2ec24206513a2649a8f62f4b196b24a41c9599b04518cbb9651a22224087921ca30661a4444b115208911a2297728a1ac418331322a4589531fc2b8bf1f414d28a8f9752a25549293527a55cb293925a25a4e52b0d158c91896aa60c44e51109a518bf0d26a85d85da0a4a5371394cc53448d352924dc4b94532658c999531764949c8a9aae5950d)
(k 6 25 0x7711e5945e9352565d91724a47c508a99473444585d90645486841a2221c912424a4a496317e0b58f6134c59071aa3449088d31ca586b13e44523)))))))
(br 77
(br 109
(k 7 24 0x868e90a916a53ca48a121a9192122221a4e8888429d23e874a9a15a3184696608d58c3c94b11245c968571064b888a6e0692b24f49c9d2415651212ae4449b87925a218b288112e9585152321a338b290d4cc2d49c8b190d0fa1e4a69391352cc54957484998349d22f4b125227225c5f96334e17ca595726a12910a0dc478d65b8772660eeb784b8ae2644692b1062c553)
(br 93
(k 7 21 0x11725aa988b92d5149b8d10524b493d26e23c4e99b5ccb71929084891a0ca1ac2795510a17c5f88f135434b30a48ba214a791734e54c4793742c3a45506922e23c9ca2209d3a48d93959435e588bf2d25649e89105fa5a74a660b745c8593d41454c5ba5608f0b74f4a593754c41834a422668283b9026fc5e99b17e2cd29)
(k 8 27 0xe948488843454c4851120c3592d1534f51b1925644e88b2c641ca484f56f3a44848f11b4dc42c672565b885a6627a0b62143388b0f6748a110221c548bd02a96e56c56aee6fccd92b4a41a446a4611b4444f5290834848692b31c11a918432965645e8d130a284a993512926a2792125623c9b91122e25c63a0a2520c6c289909d4d45f9812a223cba83496256cac8a2a92534514e9043a42bd891a225944b4b50c71d28285494b5540d2324ab91b25a859112524b8aca6628a4b4aa9334e411a589212922de9189197e26a948a11522145a89ca0a0c945d752ae1622525b9d23022149a93322e2356506b266a9a1a25a46cbd8a92a6594a2955162434829214dcb3)))
(k 8 32 0x1aa264bb8b713d0aa2964949e9052be23c3ca72514548b731611e27549135244296554a28a92b6222afa3e6389cac224a3029caa211255ca587f2de42c46ca914b52482899246bb94624a48c5495528a4b49ca9e11142c9f05e88f4e4859661461f488ab21390a9204479663546395123664855ca594647c829172b251c11e8d95722e57c5b94f4f46554913e0dd21042c91a7e8893528a1112b651a924b46488da722924458b10b0dc34aa61211454e48895308616cb313a46c4448f92d27a534ad8c92f64e4418b50d64d4c714b5642249094917a264ac8c928e2143f89f58c42d4f50c2424e4b323e5a4a98d120a5644b8c72365453b0829172ccc591f25a454b18792362c468a6610b2cc6494f2c64b4a994327627c8a8d12d646c9c8be0a89068d8a793a56c3a9530a32869c9492662365e8a799227c5250b2ec24220c9d2362f44c89f10258c439231aa31d2b))))))))
(br 99
(br 133
(br 112
(k 1 0 0x0)
(br 136
(br 144
(k 7 34 0xa52de9d8c516a644ce97911a634c2a862768f97d22a59c918a32ee5aca58b728e4fc28e488316ac92221460cd72d658c6a98522a48d4327e6189b0bcab28e82d4538a31362cc568bb32a52c912762dc6a8954f4a484ec9530227a8e8c08d52b423c4a8770f62fcaf8a710e0c24d88e9464b421c850b25284e8c35648a9a207935d2501e4d52c24891d12e26c959250f61124988d18a2dd7102d5792c2314959224094d)
(br 138
(k 6 18 0x932645684891254c28c2354317e2dcb92d28e8918892544b49b1865749584b4b92f223c599671362248e947153525590c34945e8928b92926b94b)
(br 150
(k 8 21 0x17f0b923c2c8b314a46c518d12862f45b8c50b50ea0b94ecac94a126628b71aa23228cbd052ab23148906d3441e436932c08528ac97217261955256314a1ade26eb386189d96a2dc6a8a318a2743c89d93d344a68992144f41ecac9694eca696716746462d4716550d5d05655511e5c8c52ce254718a325c2cc5d85d9230e61ecc493715313657c970a5224294951535653d04ca7a4284c84397a16a5c9612be575191374942e4919535341ecbba560bcac659ca99851769ea8606d244ae8d66b84b95d1763544282b0b318c338531c628c918c52fc594a885a96f27e4895505aaf23454316f6645d4bb1375a4314b391916e5c839849a6eac860d3725d1d)
(br 104
(k 2 2 0x4acc3)
(br 146
(k 5 12 0x27a4dca586bb2a15a6194d2e261435cbd1234745f949)
(k 8 29 0x4892b0de89b93d4645989d34e2e44eccaa3a23a5e55511d59c6a8a1aca488bf296a889e85d2ce4dc6b87906b95334a4fcaeaa25e4b88b92d659caf96569cc894d23e2251b03c9ae474348812ea64c8f96f2562ea5c8851122fca594d292918aa8b184caa612e439550d21e426caab266044742ea86276afa7a27aa380ce489a528664cc29630da9e8bd2769f96f13b186a589e94b48c2de4c89e9722946b98517a30d1f04fd1d5d4aaab226e4f44b8bb1862968c92a2ea12252ca3951264aa943594544618bd2de4dc9d9554ac5d4a58b9102294228c32462f54d15913d13b5648e93250c9184ca9630c5da9203a23e8c84ec918269666b8932655d0b30b930c338489265740e2488f21a46a8b72923584fd5d17a46c919430952b215c6291d2e226c188b917a9e94d29211d1840c94b17222c4e8492648908eaa229c5e94d296574958aeab25f96a0488c32ce2dd371aa58d1923a2fd69))))))
(br 140
(k 8 29 0xa92664fc9584f4359663244994925629c5e8bb17e5c53b24215129a9d94b0952645293331628cb39360b5544529592b44853516729aae989099035a764d93516a524a695924228d7504a94b17e564b3aa228c90ada10e32621cd51220e61aa598439224c8498991ec2a48f13d2f422c4d953266274ad099a36354791766b85449b29a166264a50a5354519212dc4f454ca59222ce52c871372d2ac8192ac9ae4e895a4251c5f889146928909250d5544c08ad1222ec528bd10e1e4ae8b5146534c313b16e1b4309490a598627430d930fa1a5633125b4b78bb12226426c99a36574549a225a2e235d3d28e5245353513b52c61838ab2152568d117e5c8ba9251255444893d0f22dc5c8b54742a515)
(br 166
(k 6 29 0x3153b0628bb1c690852a3654cb48bf5143d86ab421aeb184489328c569525b428d592ca414ba93329239c5b8bd26a30c4c8b9)
(br 92
(k 5 16 0x39d512921d45b94b15a688bf27635cac8b528a4144b4c9)
(br 72
(k 7 28 0x35464813c7184d14324c3ba42554959591764940ea19c45a422247191b0ee6881dd212943c94e1a24d87b10e13b161474af96729625492a361644389d2cc112618a5236354498510ea5844a8bb28a518c505e4d123a9089b1ae39cb088928a494ad16a13b1465649596b0d29085124a1744a83f02e9266b848d211ec3557117626c136909920b54ec6a9592d68e8ad09d8e7544d12a4294990d1454828bd)
(k 8 27 0x8d821ca53060b48da8a1a410e47495a8a28cd52e22b460c9292b35c21c9591f0f24fc4e91b2922253b0871ec5d85191d1f44ec5296e38c8295224a4da422f461899027454a4a24a6196d5245151f302474ae92d17e2549d8d52365642cca488d17e25c4d423c791664b41c84f30c1f4a707d2a42b44b4c34945d8214c30e65ac9291b0ee4b44b91f1525b85b88f0621947187717e2a4448ad2364e89d9251264d905484389921494ecac86d0f22fc4c93513628c5d81e41a4a510a494d4a4259c295951215443687d0ad2745d83c89d56427491a9615a4a834e9d8d52665a491a865456d08d12a4389b0ad14a60c4844d2b212a1f896ae2594b69466185289b46c8289d8c32b226c9692514a26436a3a0829ce265511335249293b176548a4921454d1)))))))
(br 113
(k 1 0 0x0)
(br 112
(k 1 0 0x0)
(br 97
(br 104
(br 161
(br 82
(k 6 19 0x2d228c1c5954845256124a13cbd8a4a561122c89d93a07b246475214b4b88c1835a761449e8592f64acb3a222e2a595113b0d24449291d2665eca593d292ac89697206924495)
(br 86
(k 7 19 0x5b49d92b4e4888550d260c4e45789394e2764294b0692ec215112560f215cd516347c928648795152118328a28a9d93a13aca8ba95f23a52493a2a23a454b902ea422aa5949d24a1342745b13954c9e8691725149a93323aac82c9251272bc47d5f31254cb29230af474bd89f83d95e9c94b1724ac4851510a2ec91)
(k 8 23 0x112272b88ac9953060c63552124a2049d0d20851ce4e8bb57c4e45b49d3244cc968c92d24f4a990723a4954513b54414e908ea2be4e515085090923256474a32763242b8812968f8690d51d44a9072a24883a83aa4a4544b4630d21470c66a9394842d8512222225644a83da7223c9d04a84888b12a53c9ba42222ac9aa242afa761925c49098312a4ec8909c92a838b587b14e22c2d88912a5195e272564a592d27a60ca29510d21e41aca5a423244845194b5d4388194d515c1ec24e478d61a4c787111615c4a86f24416d6f12326a9588d21c26a5188b22a49c5d92b1714449191d27641d490952721923c92525a15e3d84f22a4ac5d96e03d28c1e5712764d4838912a21d4b9)))
(br 149
(k 7 23 0x9684a89d89d92a3596f1552725bca493d22ab8852a3e10e10e1f94613a2c8428690ce454a71952aa215294444ec7d11148c488b189d88747ca287d24623e9492d2c22724a5553544e4a48752764f45d89b2c22dd3511125248c9a83c87e1d434a0e09d564af8912ea13947d3b24658ca793d0624d42689ca8a19ca8869175454b09072b4292909592be52c999372a653cb293527a244aa94541455473981246514948ad1224b525)
(br 145
(k 7 23 0x2221ec4296f2664d4a89452be1f49e8d508549428d2d09d2c6444b391d47c474750a729e4f53b1a70890925cca32424f43491625223e9c93d2e4524949110d21d49d92129429ea598b25a5ec88845a761062d86914a25451ca7a4212a2595e24a828215052de4449689527229d07)
(k 8 25 0x1154e49289aace5844e4950aaa7254c9b96323e49c4e48fa3ab5896b062724dc92a5222a28e4648f94f4e4c18b914a2b460d1d62c0a24b4a312a2b4bb16b12a8388ea7a0f64948aa0a1274949693608f29ca494f0ca2bc8f8b691129253d390795442bd4512127a524999372324749a94f2c25fcb288faea23ea29512b4484a503f11f444c18892c25949b94f2745d48289094a5145912d0b21a48e88111a5244b55d27a2ba4f4b920a6145295128aaa88e9210f63e84d52123a5143494f1552543585797547c4847d1022424688fa7a1943689094e2249683d8a721408f2b47910a4b4b708fa42254aa94a6a814e19211caf14a909aa5544e52d0d62ec5c89b20a46491119057a324a86a8954444653329213a94896a3a294232578692442b48520a5140f2a888911a5c4b296d326574a29692c25248e92910a4e57941d3b))))
(br 100
(br 144
(k 8 23 0x9d88f88f89d4d447a864144144e94e2762149509e292a589da5623e534c594b28e4ad4513b2de4d81844ea764f44ed471472bccc92b14547d390ad04f26a4e4a288d2c24e8530891ac868499662861442bc4584b0d63091e09d4e54b195414604b588d0960641593904f1e49509d03093aa6a561512eace89c9664f4a39af26cb714327a9689108b0a724e1853b23a60416cad09a0fa2c6a788f11646421cad0e65783e92b15a4651f0af04395a274488b74ec2b8930d63c83589393a48cc092a08f2bc4a90a2762bc4288b16e96824c1193f4ec1c86725a1ac538950ad22cb335429e14c8c89b14f28a9592d274bb14d12b53ca58ad13635c939452ee41525)
(k 8 28 0x10a0852462dca59052749a9490962e48e8871451262bc598bb14e9293d1254b55114529ab4825507574464409aa20a2546d01f50716e47cb88d52324ac5454b27452c8127a308968816044b44114b50c46483892a66ac82551920a56426c791c451c9d9221760f2069255072445b4b725216e4384d54b25235ca191d23e4344990711e3084890716e2ed3d0b293b292839611074ad0510713a224458b70d726c869491072e4310b72cc2864ac9110a2ec5b88d2c24a40c50d49415e838b911626c2454b1762dc4a88217611a2ccb70f6434478891721b47109d0e710aa898111a254a38438950625149e94b2be5349aada29c2091f2b539))
(br 92
(br 136
(k 8 25 0x5545e9491543692909b4ec244ad1555641a845112234c28872721944ec5648f0479764e84b13b26c5986b2d41e49698130a474cc86b2ea28652c47aa216440818a7a25a2a87307948c1e4b517a52848848d274e48f93d4142f4a492d09626c9c86b91f5d48289ca524745d86b26e8a848c358312749b94f2762f44086d12260452c5646b23e28d390a691515a1b45e929575af1555441465296f30a204168912961b48a8bd50c194528e726c122aa89b1744153d0932d405916b47d59454274e708d1ac24d4f1362d487115286968528b51552969c92d0d41b44088d1592b44e50527a17a528b535d2b)
(k 8 24 0x565392861b49a9070b74b48a92309d2522564744b52909348c56943544a309b12b28c8f8b323229421cad11f48c2f5451235d4869431c41cea890d2ba26a8c88d28a50d4b0794f42522b44788d2b252c455231ce29d3914a5350504e4aa8f2a88ad2860c24b57527a52c868a8a32415811512d441c4b4510b994635ca59192ea5248f853c711ce4e90d23a13a9d89192b5842748f03893a9688296629d3909d25aa188c8aa2d57113b056482a564ccbd96b23e4745cd0d0b24984d97a17a4794b0a329c9d8b316a9c815cbd2a21345a86523a5848395a48848ca18b541c81))
(br 180
(k 7 22 0xad0f651cbd90708b5849694f043916939530bd2ec12a8396111226c5984e95a1365e84aa3e474254854ec5b48a92724a5854b175464286ac93f28e58cbd9530c192d4ec8912747cb88ac91f464b5869d214944ed4b2aa5945bd1d0de92d4ecaaaba28ca515359c41d05)
(br 145
(k 6 23 0xb69210b50c0a76568d39466541ecbd14e2ccaa8532f6bc84b1366642550724a12a4852b053cad16a22cb88a35e459a7a19529e3c89b125224598bd52c2aa93a0a1052e29c8d516ac48a5)
(br 130
(k 5 15 0xa52725555905b4ad272ac9532ca272aa88a97a2aaaea5614acc83caa25849e925)
(br 157
(k 8 26 0x2f22242f25aa7a5b4598a70a892a5282bc348612545992b23e41c3393a0c196a12aae9070f6174278bb14e2cca8af24ad6113d5540a253c9591f14e41caaaea9c86513935416a4e8359192a21c49e8a709e5bc5d94a0a523c2ec7b1aa29c9503892a438ae9662321765297a17a4f55509d4e425447cb52724853f11912741ca79392bc2cc9b8bb232c9ab20e65644a8611764e4d593f2a623aa788eac241c9b92b24e194b69951210b527e35559166474b0aa26a44e48515d29456555151464ad03da4253c5749ea3e3263393916d4654b)
(k 8 21 0x2720f612ab593d0a528cd708713a29c590d208960c4e56b14e1ed1f09d14624851b360a51464e55931235844854585574aa93d24a0c68a869044a2a4f4398b3126438a885da4e4fcaa90727a2c8b89532aa2f5391591592d42c89d1ac454ae8bb2a24e49293d7244e48a9252de1acb193d52c4556113d0a322453856824256a3e4b47b0891ac1eca31664383c97654c474429652aa23eae92d24ab88b98874e42a29384395e58c5a97a27a83af213a2f4b895324a5749e856aa21b48385e9211c4b18a71532424f539336958a893922a26eb089ca5a2425288e96d24e5445d9391ac929552fa306b28438d20f2bd95309c97a9e89e9214ac58d4b12123a69cbd92b27a5549287317663ca986d17a1474842c25798734e19c4590e63c538b32a68a85ea72acb12a184fd1f14635d19))))))))
(br 93
(br 115
(k 5 17 0x9d20a2d44d8ad1661f44a8a911923652854a4227a2b53b0ad1465454914b3242429d96e16e928bd)
(br 157
(k 8 32 0x22220a234a193d1221c45552b0ba2a45151b24c41d1912a5942229ea3a2369085ca4e111234a70b91070e22e42b85d24c7d0a71524846487112237841ca9314564b5049a362fc478c512e29c5a8649364449390a2226b824ca92f42fc2224f48d8bf2324349311a5947120a5a4a48888c2222408548924841ae4992215950c2449328a218b506b2142445488510217c94850c8c9452b65540a93d29a4cc7b2525643887e22c3982f0ca26c538bf20a524b3294232528c51ae1f45a8a70ba26c8e8c620e274d102724990528a4b4839792a66490d29a1ccaa9111062d45e9362a45296e0ac9071064ac4797927a465111ec6b95329a554b293523a204429392924a4ba94513926c5f8489720f6548b513a4fcad)
(k 7 33 0x4742220ea2a44e84b0fa454a311156440862a4a2145988316e23d5309d2442dc9b02a4b912223c5b88522aa98b517435c9e9452ce26cacabe0ac9464f44d8b7102245534cc46d3511118a2f4259652a22950512b2fc2cca682322a66cb293721a4cc9294526aa1895042a22464ac8bf1774b51d24c2dd21094a3a484c911b344a5927)))
(br 89
(br 141
(br 145
(k 7 26 0x324a89794849290d1aa2044a90a2d44e87115a13924c4e932192948a291d27aad8ada9614e0af32448864a3a498ad2963d8214870f66b86f14a28c1aa4f46488713d474484952a64949c96724c5396507b03392d4843d9261f45395e14a518ad2965484c8a29264ec5289c9110f62348719252c869720634e533)
(br 81
(k 2 2 0x27447ca9)
(br 91
(k 5 14 0x16d25a9481eca915a294968710a513657c3a97329a1c49490a9096523e24247c5ca3213227511)
(k 8 27 0x13d53ca28438908484872be4999f32e54c1f98f34607b4849484890edf95225a32849aea10e2642ea2223a26c3292a14aa580f62ea7a5c84f45ca224a42d4a908e9521ed2107b52c69d651bf354328d61210a95b4932721f42557505e2b424c6510235c6f0ad10c2e4234a94cc3521f44895227a4c8b9296538cb93f2c253c9b8b085d15a9e890a1a2c215a9089546450d510862ea9989094e1264f48f18f2c21c4a894b10e57d293253b00f1724448c88eabeb38354484950ba5d4888548da1d49a8971214e4ad854a521f4388a990227aa28df90e21a21c4a95b3242da9dabe4984b9292722943a9812ba1b4b90b693d2421949333257c6b8de03653d672962a207b24225c329512c62d4488854ed3d27e13b4f52d2725d4b2854d3b26e8896707b2d2594b69512724a4b188b52c54c6048693f4849487132432690abe27aad9a31ad77))))
(k 8 25 0x24c23c1329d94523a2a493184184d70d71c41eca506b1bc4648e96e0d65c8a305b8c91ae4d45a93d0de4753b2b44e4e71295341394ec6b94522a30a9212639c8113916ea185b94515e52c73a4a192414518b92442148a92d2b61c4469292962743e821d1d2444a4a911d09b4f46494b2b65844e87d13d12a584912aa4944f4a59052a4389294e41ec4453b53424a64a8a276056992495bb1ecd70888f623c4889528a2b4a5058cc951ca590d0de5bc5389348423c2b63025494b1ed210a211e4c8a508f1c44088b0c64444e47d0de6a8378ada3a35ca302de9ca3a47c870a356cb190d25253c9d83da96276828a5192534a29720af4ec4891110e11d4f45b495056a429d8ad86f15a548bdace9c89094a08b4749d97205b485450875244e4a307b22a274a28632425bcb38a527e2a4bf07353c1ed4b50d23))
(br 141
(br 77
(k 8 30 0x27a474648b911d1ac554b705c8d12bd7512552c53c919791529082a649a521d44c94d0c610cb193726628c2c69096e478548b92f407d53d2321c15e49aca2528c84e45c9292564849b94b0d435a2229a868498869191021d43888d29e21a4dc318f6444688ad14a908548b916a68c9194f2e69e89eaa610c5e84a90662c4f44f45489124caf90d5542f47d0af8a924c3194e222464af8792c654c35a96111242498432a62e4b7054b7e4381ad530932a49098b21a126d984312e52cd1b560bd5d44e8af15a2d4478a91724a5334ec4449a8aa9261f48e88f27620ce71112420c7a469e85313a2244a95e52c528b5106464538a30d62a4d7)
(k 8 24 0xaf13a15e29e4e91f2e43888d2ca0e25e857ac2204868a789705b972368bd1295141c4931029689694a15e48c3ca4228a428265392964349087111a2f44749324424448d1d21c1a2578be16e2e56313904888e5cc036a183698aa988d24c29c7b14f1725b85f10e17221c2311e1263594b25647d110b935c53c908990b3972314a195121a4986b31658c9985b9a20b7294d50a29214a53911d244468b1a3e17c6b9652a40fa5ba321262b44088f96328a5d4a193d25a294ad91d2324ccb91212a450c999192a6c185ca9a15a318464b92f4e7))
(k 8 29 0xb0953093ab61bca592b2d65843e93909d22a514545531454e4b924a94893a2224e3189c91f21c23e9c89314a53c912c62565ac4888f0da2944a83d93a6ac4098b3360f6a189ca96494628ad0b626c318a910e6b8488d75942861495849e9321e4839722044a88515226c928ad14a8e80da48a2256c4d8a5127274389451024682a4a5062922294a29291125244291a908242958a735ca588b09ca224887d15e1ae3d9aa09b27435410c6a8f63e8951222b41f4a909b2724382fc4d12c1ec4d94e14a4785391a11a8881eca515e20c2d88e1aa2bc3998320a58c9494b2864451f07d1bc23a4c90527a1149494b1364e4b911123e4e46a86f4acd1))))))))
(br 93
(br 144
(br 113
(k 1 0 0x0)
(br 116
(k 8 30 0x26e50ca38578a297515e46ca51525744fd132a24e4a582954551c4a48ea4e0d2408a390d2262a49114528e4dc34a5a28a44c9d16a6d82dcc1a8a2b4bd96b11666ca59272865d43a89516a20436d571425254d2be0652262ccdb15a214508295772724fc9116a1bc4a99b0f629d3b0a317e544b795b0ae23c4eca916a0ee50850a9614a938910f623a29494a6e16e1fc47a9a50c4a8a71cc4742268daae07346c508a929222c3799b13a9d9510bf1ecb39392be02ba36ab95e534a18b724c2c21755ccb08ee464329431662bd1313b0d2cd92514e10d24a579432924dc538971024a49ea8a1432525349d24a29c50949232939ad3244741ec8e97e49d110a513a8588593d2d64a4969252b64e49391315e46cc497b1452722442958916e4544a8ad1a45a90d23a4d82851d22a1b49c92d16b49c5489d24a5344d8b5216254af91327c4a4e1)
(br 136
(br 112
(k 5 16 0x4a4c514e20c5194311e18a8d8bc8f20b25688b88f0f2564ae91a25268829cc322e4e92509f29429d0b)
(br 156
(k 6 18 0x19d09136c9d23a5249e8ad2860d650ca696a2cc36ca19ae13a5f85bd3b34422cc50b8a6ead89b95e11718aa793d2e2534959431ae2d4499a51ce8d929)
(br 104
(k 7 25 0x2564dcac9490f650d3b11a49c6d842853ca197d2da9d8790c21244fd691435744a53d13e27e9594b2164a85650514e42cae94925651ca793f0954b4a113f2346a49d019092165751370b728e31a4a454c30c308f4143e89f27a53c2c9152365884ec792ea5acaf9610955651d)
(br 98
(k 4 11 0x13b4742091b22e4b44994316a244a1)
(br 95
(k 3 4 0xa54dc4e89b)
(br 78
(k 7 24 0x15109d97554492af216e29c15a488a714a9d91507b415590bca86ae8b695925a21438ac20b2a683484ad3b4154902b8e223d7105ba564ec429050be62c8a8e72d6256538af11e14e5349da8620a5244144512a4b442ac20695850b0b72d4a112b20a2b28a9474a4c31152da414a689b942276a487511a4943b94f0910a7284a6a5618629cc594d52c4dca513e39ca391725256d2704f94929a61859252294498850e245c3b8972048d8b3)
(br 82
(k 7 18 0x2b49b92d0d626cb088114e2144893d053d8b29a49cd78e7284408b11295252b14626e1264895d2924f4a789b9625354314942c26e50ca103d9431695ed3b22e0791ed1b15caf8e70c31064ac3b89b2dc18d0b0912921848114629e2ea9b9592be2dca68712ba58869d431615248512d08ec89ae186524b5)
(k 8 29 0x2bd3b30c598569029b856a561264283994f0d21e4be93d2ba2147b21624a0f25a8855bc36d1b0ea39c4683908f27c5184909d9262448b88123a4545a8850d72ae24cdb15e49c7388d13e0f61514dc5cd5907b0af26e5b9934a53b0958832dd3f29a51c1ec5bcb9a56a4860d2b36c5241ecb70d62d41718329e55c4d89f24e1f98612913729a1c4428b527e2dcdb2766b89f24e2bd5b05d55736cb305a9b6bf81ecc31492bc4d9732b61c56b03c894892959461862b2a48db0ee4785dd3749426e6182bd371a43c88f27e09b8f21844294930c9f95f22e24cad25a4aca7a8626e5b4b989b146574a68519022cc2dd4314349d4b042a924950b03a89690a5347916a4a47392b11a8d9422761e49e94f0921ae8b9472d628c8a90b12a494938ada7e2765784794922e534b494f50c50c4ed375642054b03ea92958474ad88d15a5844d8af0921648b8950fabca3627cb1))))))))
(br 141
(br 115
(k 3 4 0x1430e616e508b1)
(br 109
(k 8 27 0x7907923a4dc958b3284a289289d28a3982d2508f22cc958fa1a2468711462d22bcad0a123a44c850b119424c7507311d28a1d4d7204157214ae95f296508d72c24acca93d3364d415ec493a94823c793141e45892243435cb5085894a3a4aca69752c2244929421c49e8b521a28ca514f13b44d1909b94229a22ea2a9e0795146914d494312a28d1274474c50a157c4884896a42c9e92b2329683985b8399ae428472324ac5a8398c49575145aa2610a3e86b92225a8585dc83216528428a557c52d1709f8fe2bcb311749423cc511d28c18a8991716611c5185f14a498498b70fa2cc378b524a3142ccd72d69b9520b726e5785b9ae28d39)
(br 81
(k 4 13 0x57c9a842a525342696b0d73144888114a38449939)
(br 133
(k 6 19 0x328b129e1c43d8ad50c5b84ed4f05853d20cb113d4b43a9ae14e298648c61068c8398a126c1ec6484d90a598344509364686b98a136284629263069282d435d4f2ea2cd3b13b1dc2d52d24a5149f8ad1261cca5)
(br 139
(k 7 19 0xc1b125b8532ae4b4bb88d0a524c2444f49292d14ca7848b26648c18e2286708589911ae384a79930e62d450ca51612443892d19427a4194f0e623c7713609b15e284c916a2746b8a50e22c454966166162244bea862143992d2523d8a18b10ee4a43995a11e2be56cb493d2dc4887710a494c997711a276a78e125a26cd1)
(br 89
(k 3 6 0x18415e3d99257c62897)
(br 65
(k 7 21 0x25c1e53518329e276162c19ae1791ae6057728a8992b0af57c29e9da8606895f2d221456a269d96b474b703e8a12bc8c8b51d44682b44298911e29c949a20cc344af16a398464d12564a49b1831620f25094a24c434810b12442bc4996714e35c3e881122628e1)
(br 88
(k 6 16 0x35c4944a8bb95e1b4b715a5d468868a6a1792dc9a9832324ac48abe1ae9c8a194a11e5a8e113921a3242f86b2322d44d87712e1bcaf8c61734ed6b)
(k 8 29 0x4988f0c626c9c8a70de35c12a5345789b0a112a6896924a22622668a6a1a2a29755dc2a45140e62d442a76549351714fca795b44d1d0690953443305b535704ca92b24a53d5f11d0d11428985116a274a6a8629a4ec4da721433446310d16a5288e98a0a14ec6288624cb713b4640a8a5a898af5dce104d8a92724343d9430a91f4b89350665b86314a2bc498e12342956b1021a248823c1cc7d0af234198c52560f23282093a1ac4a83993610cb702714cb389701956118357c9589daae276a88afae256cb70a25342dc7b0a696e5449a85ba3a62c6293d07323c5485093b57d772ce8984992215270862873142274474af2ba6fcd693913d56c9f833aabaee5c4c5a9e29eaf8bba561267099b2ce9488e85b8f61264a857b062444685f0de1fcb389718c18a3c8e123a60d6b14329cc9)))))))))
(br 146
(br 133
(k 7 24 0x6642dc2354527435cb1042a8a50c81073604204a1a5a10abc8274c35a42144998125a1f4be8b11362344f8c196e5ccc596f2a416e4ea3207e214911a205b9424e992159143274599ae2a4a397317e244688c91ec0f2509461ae3286b9492e63443b9611364f49a86ba5a45cbb91e1432e6a292b29a52ce1)
(k 8 28 0x4fc9590d0939374aca785452b5157319308292b5644ad4d36c4994f55c14d5dd2b1664354911e2e60d1564beb062a4a493927a5a45656b14621449971302534a78649494346b86155929aaf94550c0d21f4518d730cbb8a196e57ca389b30249cb7a6a0ad28455c2845dd572754d22a28e3086d14d4641a43a8a521430c930a3ab2c0828ea2ab25e4b08692326d83a9192045143b8a897353455c6913f24c2dea3b02af8649220ea6882beb7ae69a8a944c534a49c229a142b08c503249d0e235ca386190aa6a8a2948c8a29522566d8649611d43288f1c23444898b26e96826a4ea867385154325a5844e96f0af2cd17))
(br 91
(br 161
(br 112
(k 5 16 0x4e8b110a524be86923a15c2746511d22cb795129a4ac9690d)
(br 104
(k 6 16 0xb583a91e454c32de0c6a295f25a2a48b85487307113520a56454ac215aa287d1750b64e454ade4784591a9d86194511a2a45189f2164fc8b90a0af2c46529e4ac1cd13)
(k 8 30 0x6185686915239ca391726a4e89f0618692b4399bd2d65445a91d09622c4685a4c34fc4f8710fa4785685249d35c1788b2ea1f50b0534b406930d3b0b25143e88f0f2063284ad4dcbe84788b1461ac4191312a12c186568d21b4548b513e1f45796213a4fcb08ca13730d390cd8a911a5789f3765bc858c30c30469861747d1522148eae62c450855cb993a4a8082b088b1524b53b28a284a73241e4215690792b2569391520c3514b091d12a648399064554f14f03eaea27c4594d27e0ea57829a0a474c90e22c44146522a2d4528a910a868428b513f0af325450af30c2d4b108f1943888ea722953d11d0a644c5193d1ae2945a90d0c35843087131411aac89f312414a49151495bc4edb90c30644fcb50b79922c4a793f29a5fd0b2722a4738b0abe2ea39caf96f2fe53c54ad61462a4a527a3152b)))
(br 156
(k 7 28 0x1290b11492ea29c388952b653c9586b15a20c68b3a4a45aa76514515af27a4dc324a923a13b30c499ae11e35cb791933625c4f8710ee18c588c30c320a4dd492566d84746dae630cba91929e0ee3a8b692a4544ecb510a5a50d13b1266286b94628a2744793710623aa49172564d4e1)
(br 166
(k 8 23 0x348af1451e415144cd72a4274c314553c585690a50af30d491614d4515750514d72d2524a94b41c44794512b5f59906919452453c4da7620c528a32a252ca393528ab7835e1f4b11643894b10a2a42ae58b362b2525770f6664c496913e28d0d27a061a265095912b35ca799d12a29e26cb68a312622c4e93e4349e861a921b6214ac8950d224d5b0a78d729244c459734ad771574d444d2d4a407d2c49d0b143439a322564343090513656c9a92d2924f4b784d89f92a2848293d0ba184429350c3584c08b78d21945889a861aea47a762560af44cca93f6749e90d4a421a89a8a252514a93240c61dc6d94b27642c6b87151430810457216124a484511e1949e8f21f45a98a1774b4ba8ad2a25645a8b131e23caf9572d24d4a590d0af524e1)
(br 137
(k 7 28 0x4b41a530a164c8a764fca5b3a648a50f257c3e8db1ae2d4474c527a17929e8e9835142844f54762425250b320b0a3aceafa0794eca89692b214294a1a04a9929d91d3125a45155f13b29e2c92b2c411e948528b52525153b13b284e989489516a234428510f6d78c921a5484ea320fa4543992d2b25b49e8a7a8a688e1)
(k 8 25 0xa78b12b64a4d726a4f48b94726e5ac868c927613b56d830a32524ed4b073314314a50d72768c89d95e1264d4e106492658424d0b13b4642487115a52c6d8a516a28c530ad95e45cb593b216384d10a113b2f225a8593519219d3247d2be51c9d10b6643257d28a041324c50d78822b4db01252b2844288b0d626c3e8712f236d290734f426c4ed3d10a284b98a3a9247828c9d2f227c39a322d2674a494f28a27ad78478e636c4f88d1465cc508b0a1612aa59a213a26c2c52b13542c1d87310a26e4793f07d4b49e9191166b8a59c26189590b2d651c8b858a7628c5290d192384a9)))))
(br 100
(k 1 0 0x0)
(br 134
(k 1 1 0xdb)
(br 86
(br 112
(k 4 12 0x2724a4a886f33a6043188b0ee2a46890b)
(k 8 32 0xf214a0d728a5097d11e4a422650949294db2c21a54d136474468b3849d492d2294a283c94613a9c89aa52142a5a9a29cc3060c9d2c445a2e13b35c36cb487722ea694b24e5ac518514af1eca388d2a42c4bf13b2566882d4db0af51452a7a09310a2bcb38a9256a79221b645d3704dd3b306011ab2938468af2962762394927e17c5aa6e5088108f1590ea2348a942214b093d1595a49c89d8d253c5149b93a4fcd109d59c4ed5f0ac8ae9a857a9a0691612bc528a311c23c5710218c3789da6e292a6a8e159414588fe0855142149d29cc30274c311eb4a2626a0f62c49b96111e29d3b27e10aaf83492626e2c48aa922bec483c93b2264f51d13b4e4579ae1ae58460d452d629d2b0d71628b8bf09d22e73c8a8b520a534b589128e3449595127e54a8626a2566d854a764f450d6123a28c4693f015ca1524c3159244bc8bf1590d268a160913529a88116a4dc5297516d34519))
(k 6 23 0xa191d0ca26c4b9a23c8811ae5f4b08af94d136a48a193e2943b8930c32724b4859c228e548a3a261626d86da5216273919))))))))))
(br 116
(br 109
(br 92
(k 6 18 0xf64a4ac89da72454409491295142448a97116611438911142314aa8a54744ed130af236644c095114254933057a522a4488a151c54444d15222524408569521229c93d49c27cb5)
(br 87
(k 7 32 0x2768992725a03c8a11dc3183b0b21cc9393aa78550fe22c284852321949e8bf15a5149c91507b11623a478bf23246ca909492725a5093917e2a44106d10a254508a22a644c9f14a0f62a48d8a506929e2949d2442b43988b0fe1e45487b14a23c9992611123c528970c21944a90d15146cbd11b0775148893f2922fc4e51503b4cc2755b14f2324744b87b44c9e84ea4e24a5096212e2f4b3)
(k 8 37 0x96aa6614bd97f2f25f4b99672b64f4589712da594aa94d2924fcb088f15229e49ca98a12225b4b28b08a54dc5d55908f1022f8528951a422c9f93b1420f4c686d086664c09712ea1543c8852222dc7312d4642453d0a9524322508b2a224647d2aa8e89ea0a049d1954c912e2524b0aa214a2769b93f2aa534a496128aae88e89da5a2545e871162464650c0ad24b4c89712a65b4b391129657cae9552a21f48ca3614a9288ea1a1024b52912524e4449693a1228a89392d17e2dc5e9712ca57ca387f126524b094d21a46c9d96a12528428aa88fa4344297116551c5a896a2a2a68d8a28d24745289296228e48842a7e2ca8c85352d1454fd6103e8498ae9685ba52414255191292b41989683e9423151d0851a41cc5f16a0ee5285947720a54c9109d2c4599474ed131571514b44289328e27539)))
(br 100
(k 8 24 0x14f20e50c4093a494b89752ca2c4b09191192364fca187918a534274b12524dc508c2a8a24e928a797a2a62f4e15442bd4913b10ac08488a2a0a42cb291b12a5849b8e15a420a9494f2e449494a1a28a1221f4589452da1c4c0a4e4a4b0857a362364a4b90b128a5848d8d23028c89d88392250c9b93d292565651c29c81024e9431229296127613a948bd12a43513054c9115e3984a8a123c9b94d13a4a4a284989b0e25743d84289b2f44884998aa88a993b1224084a945584122c29ad0852f4388a112a4fc604a689d2324081ec7717723c4b8af2522dd6144d2d)
(br 98
(k 7 29 0x732a49e9430c24fc3a8a7474228692a62549385743a922137244e1085204474a912a42c9f16607327caf0499c23c94d28e15328e7097a0bf24d3b0599020e4308a99275447094744c2a4244792ea5444f8552ba184368690ea384b90a714949c5c96a0578fa5849b91d4b45a96e22244d0504f8a738427c812762cc8895116e5845ca521694749485ea4a444a5)
(k 8 33 0x868e12362052513b24a41426c26d472762b4ab8a720e2a2938828a254830ad21a42a4811c213649c70a92a2899842a768c8548e14dc1c53d14503e962578650ea1a44b89510a9c849c708f2205750b92a25949d86927e1b4474b115229e4749f999062154b49592ea2c4a505cae24e8498b114a8c84988ea929285884e9525784989493ab08948ad1024dcb0919184bf04e8a52a64dc568612fc5796521a50cc88950d2534a490527a4e4b08a92322c48d91324e3855d03c9370972949e9192fd110e128414e49c9b13b46c89961142454348e11725a851cafa8a4ec4a8a882329390224e3889f12a28e889360e232893ab214723c3984b902708604ab936444199274ec59aa60fa1c24289712ab28308428b52ba57cb289f12a1c49c959276c08d20fa3d83c8730ea1c25a8950c2508708288429c2a991112a2cc3495e1c244c63c509132ae5a459a768d8bf14f4dc948444af2748e83aac296891))))
(br 136
(br 113
(k 1 0 0x0)
(br 112
(k 7 24 0x54c2b620c2ba8e54c9b9395544082045b8f2a79614b4a494307314e2045b9294ac5686193a2ea4289489116e4e4ba90b52c13718655c578b74b456891564a488113a2146286924c26e3445e9431e5170791468d817a3ca5a534a193f30252c56961102214a492949430d1d)
(br 104
(k 8 32 0x4ec94830c5ba7627c318bd0ea2bc4ec8f0618aa9b97123213e8b867d5511eae9470af13b2364a42e4619b61e42c5275545f8a31170f62c49528e4e84e84a98627c5b93613730c850115292e24e89515e23ca199730251da54e42e42545fa52ca8a192b4f40ea47a3a13a5656530a49417228c9d0ba2dc554bd1364f4348bf286114308172aa88309a2b24ec2d87b0e21ac8c88325618ca7943146134459862a827d55204554250af1144d89d1e48e98512706910a5391b26e25c4e84795e57c15c26e46c8e91e29c9590b28628c792dc8b85b93612b18c8b95f10a4f85789f21646c0448510226c9497a4a84e90b23a2045b9555940af5649d2c21a5250c30618f25b8610c323c428a31025848d9432d24a4a14b4828415273025dcba95b2ca5f43889d1534a49295d1465c4b0894a924fca78b8a5a17227d2b0a4a9e5b83c93657ca38a189b45c0c68e87524a858949432be36c5794722e17553cb94e515)
(br 92
(br 109
(k 8 22 0x3e8590969462341142c8ea0ea3688122eaa83c87d1468290708293a50827241cb0a6e3a95108a4a4aa9171075745d54927a478ce8ae86d5548e93d1c4146b88c1895aba1ae408ea2a69386ba724ec4b5170b230c2750524414f27435c911d4b3149122414d68c334a664149674a791b4e45923a204c095a2a20ea5344796b2da474ac9715d44dc250914ec27c7111a2b42494908ac281c49f06b9265193b11a26e5994d0ba124a498a14249c348a592d2043153d17315c1c4c313a2449f88b15b14652d070514dc54c6b08b35c9d8a695a45c5996a12954c9689388d4ac244ad08d116c189315b35c415390519ae9f8aa93f57c64d171662a64dc8f18347515)
(k 8 32 0x24e5349681072fc4d91d102498529861752d15a5242485f93a24e464b508b0f612ca48731ac24ca1a2e25230d390a552c368574ac93d5548d13914a5884e55d4153b0932cc6289f13d24e5191504997e06b8e24989f1e42fca71360f21e84993a22a2484992214c24c2755322e294ad09d8d745c2ae5f87722e244930a63983c87b2842fc1ec528e65ac2fcb10fe24437b1613915a6b8ba13e5a83d8da41c2724987714e25c39957276af8c515303d8ee498a597e518508d71622728285a92920a3f82c94a27a9684894e12713a3da2a14e14e4092728c4ec5a94b0fe1461f8da1466286647127c0ae3da0e6184e9ce9580aea7661a7220436a4e4f43a80fcc32d48c8b313b24c4e51709d4a44f4ac8594b43155b22a4786184b47912213cb50fa1864089f2be1d424cbf11a16a528968bf13e1b47b08f3324e83d85fa3a518654bf454a58af9152c428cc542c1226b89325a28d1b))
(br 88
(k 8 25 0x27251c348e713e56c4dd5306a4914dc275594ac85853caea721dc5788f26e6153b2be04889d1553926e4ad1b04dcbd38250c790592542555d534b0846d394f40c34eca194b29e564b295f27482a9209d2549393927628c3694d0f235d1907d16e1c44a82b89d1644f95f0d25288d89d23260c318b32c22549b85e8aaa565648c961244254db14a8b89ca3a17a9284885d02a9228c8350912544f9052924082545296520a4944f8db2d252424838ab250c5793a5f89c8389590910b4a78a54644e44911b45c11e50c839869389c92728c46d5d13758430c6ba5614623c4a8db1594e49d09d16e23a35d3752449c24d1d0e2294488bf22e40817ea9a72284a189329213a3c8910ba604692d435c494938c615328e9b97a2c28b861a0a1ae564ad90532220c518b330250d3913747515)
(br 95
(k 1 0 0x0)
(br 98
(k 5 14 0x9f0751cd2b2362e28e93b0af52d3920a13e40961244a4929)
(br 82
(k 7 32 0x4b5371532861cc12d2453702852b0735453727a4748589f0d620c538f625a839911e482824c732b44dcb7146ac8550734644648293d2561c4464d7204244610a321435c5e96a1752849ea360c34b45094b20a3485649120a28d6114f4a4a489d)
(br 80
(br 109
(k 7 21 0x4789123649430c26e0b70bc9d8412364aa9e6b8a795e20447820a4a9684889b9574b45b929092129254aaaba2048da562a282820830c414a48510524a56835c24d532362b4408f25a89d89141c10a2d4c322e35d49155079564254479595a4a88512924951d)
(k 8 28 0x13b061922274791022a634892b1a594a6893a924fcb08aaa526644a4ac8a31295244f8bd30e276a99992c20d29faba136ba95b13b2965a85ea2e2b25251d08a8538f24fcb0846a922b2454a68491cc2f84694d1bc4a49f9490deae86106b0de9b88b06f244275051ce27cc307926c26e618912c25bcaf91729a4eca195d09554cd709493a4283984905a244b502aa61a525944f88d36249c9296f29aac9890c3524308ad0ba13a8284e9221869b8d229252c814ac1831e49b9612e21ad2ba2f4a198529a4aa766195b2ea45c8ead2026c7930c6b82f42f46b8e6274790791ac4da5620e479611554a5590ac872b488510213a5191d0c350c2549f4b413730ca1831aa6ac84acc32544f88d22a584408bd115524a5a160f22d51b))
(k 8 31 0xfe4dc952ba5684d8e220cb086b146276414a715e1f4414930ea45c7384091a0ae8d81644095a11922a4ac4b9172ba5691b1465844185a9660ae5792d35c2cc6b0fa6d84089209da4e1bc2a895a72286968b524a414b09862d24085192616a8c85f0ee04094e1bcc325a46c2488d1645993a01c48c92a618b510a35c59a764143a9252be45c8d91e2b226c6d8b0a0a57c9f0ac92b2b42bc9ea762d44b8931360f651839a0a52c256a98b536c23c9593e2cc0b23d85445787510a1f4ba94b20e4b43b8ae938c1a8e1fc378a8a5649449c490af45c4e43c9261264b8c2a3212e23cb510526c5982a29592d332464c30f62cc4d93d22e2bca393e9b82d47115e4dc2bcb312626c51a3623228c4f89b42c11e569250fa174498971462cc4d905204bd))))))))))
(br 112
(k 8 38 0x12d04d98625a324a1a2628ea28a8ac24a45151723c5281e49f52c25a2f5592523888692507f4b447a3624a588a2a9201995130a60cb89610bd20d4d4b4a5943152594bc95f28e4cc2750d0b093a6496b09d4dc8b92b0a7a52a2842854a26928a68c32ba44cb28492d64d48696128624aa5ab212d22e4d464849116594a194b21aac96155c23c8993513a584a5aea28e8e892a922ba5889b8899372c225c429432929696a5b8428b9a520914955929216e96848a3a9c854896a2622e8d94f1a2b3854d1326a1629295a03c8a95644094b26659c959612922b52542c0f230d2525a4fc51d332d225a4e88e96e5849583ca6a28e30c5b8d113a948a695a23a16e968b9a529c84f9391265c89c8930d72c51b09c93a4fc5e94b2565ac2dc9ca5213e929591294344991b0e631856454a4a1865652d42ca3)
(br 140
(br 131
(br 109
(k 6 17 0x498ad08f0fa548499022b66884305cab6434a32ca126294b10a518c28c54906276a58bd051b06938a898638c34496846d2d2a429a968ad2ba9f92503aaf24fd3d14d49c152a6ace1a22c5350a52f48a85e93b51d13)
(k 8 28 0x3255f2dc68929064a26ac96b2964744089101c5132da5642493d324114588552f24f55112d184568790af1625949b9a22a43248d0a92d24e45d47d4743444a9610f22c42c8ad0a92f49116a9d8a504d468a263d972055d131f52911326c324af12252cb58a526e29a5c93e09a93e2bd132ae4fca58a52d646d670244c91525453b434325270950bfaa24e82145787b4a43988f1462dc9297515a2349c9a21e49e84ec9d2c411e5892213e27481058a762544f8aca8e2349e97922a4e53713f1754ecbcad615e324249692ba2044f8589222f442a1a09323c3486b2d41331e49f2724544e88989e136c58a515a2265189d8be5ac5890d0b65c86894e6189d84282e53b4b49c89322a3d8ad2ce5f8e3))
(br 141
(k 8 32 0x11a2dc3a87d29e4949a8b504ec4087d2a4db27a2cc9b8630de2b44694a55c5387b0a79ae858970b727410a6b89d30e25c5395729e494af93511e42c912ea0469b64e4969aeb385692626c07b2746d89d8f29c9952161ae5295d13b2d435ca92c40a95b4db14e1ec8592a14d2a4a30af07b1b64e53b1464b44dc932be5c825454d4b4ecc193d13d4b4b38a909542cae99213b5e49b8b9122274c488d2ce2c4ae89693642c9a8a324a6885955127a25a4a896aea2765286493a25ab096d24a19532414a5e952a68aba5210ab48595572fe5bca593d2564cc469290f21cc5c8812ea2443a88527e6b8a9a6a16225a4ac9aaa6ae86b96a0a516a2e4d70855e4c58b30f623cdb9250954a49a9b62a61929ab0e1b6126968b559d131330ad4ec9a8bd2722e4e7)
(br 146
(k 8 28 0x54cb1275472de35c9394d17a1ccba8a3922256548a9a2e4741d48f0b15a42c453c9d17e8581528ea1645c958c32045c42a4b10ca30c4789bab25d48e9b60b89b62bc9995230ca7a5a0c954c54ca52b2192a398d0ea5d48e93544c4e45c4db0da2724898d13a292859993424acba9135f411e5895f2166443987508587b2c49d45444d810b10c918cc08afab2474478bf15144ca684e90a2b2548db0ea2728b828ca94b56104cca3aa2585131922a26b96913a064a26a896955c544af186948358590a94a42b51d1392dc5448e91e28e93894a964d49591711d42cd1)
(br 64
(k 1 1 0xb1)
(br 91
(k 8 25 0x14d2f216a3169b861b3a20cb10da1e4b48ad03c9261f4419ae1240d2588b51b64f4b691e0a24291d0e62a29684b5133165ac2269696b29220c5193d0c26b8af0d719d4dc418a311e12b55d135441856915a2268e95212b27a54b020d62bc5491334427454a1a4cc28e5888d1461c49b8692da2b45e8589524b49e91d30236c3246d8e61625a89a8f226e4d4d10512ea2c45a93d0d21526491e9c89686193a44c5a8a58a52664749b93912a5489d8b54342c5590a928c214389b6b083246d98926aa6a5228e26e858d71b64cc55d350859ae30d6113343515)
(k 7 37 0x179245352ae39c4e44e429e9c93f30618c479ae44c938db23a5f4c695927a4dca896226abc82444e9514e46195d2ae164ac9370ea44d7509d2cc2e4bf2b4ca9850915942445987d21a1243a88d13e2fc3c92a172368b297a15e16436c588c314627c8f0d61f43692b3442cc95a5a15a428b289e8952b45f8d1162614a914a0b924c4f8b110a2944896a16635ca393711e8a8c9))))))
(br 104
(br 156
(k 8 23 0x10705ba760e66d8ee22a4ed4b07d4ac1dca307720c7188ea6627aa182dc4da762e46d8910db28c4cd1513327c928b60de4ec6d87193628cbd1271334948504a971474948bd13a4d49694711d5649385e4b74ec4cd6707952c5f88b95f0a20da9485b90a2e42dc7507b2f44e85b92e2442444313318cdb0390b71e4488491522748308313623a4787d24e10c4a8929525885149ba6611d36d531722fc8394329e8a8aa893a4a4a49691d2862e49f1c65785b84788b1224dc7189ba5a27caf1252be4e89690a2e22c4474db0a25fc5ca2a26a4954b24e4ac11e9d836c9d14e4dcad22a15e9292b27a13d291291274b4a3096aa61221e4a2a4a28e8a88aa525b44a53b2f4c3)
(br 72
(k 7 19 0xa19811d430c9f13b08f30c4f88e8ea11e8283aa2a0ee23d5f41c41c319021bc2850b03f1452bd1b13b1865e86193b2f24744749295e624328a122a0842f4811522e4ad12d23635215293a4a36cbe8ad22a42aa20a18f24942d93e42c9a91d1b646c508b92c2214414a928c46917)
(br 148
(br 92
(k 5 13 0x11e6d95f15e27c2668a8ad20ab083d8de38ca983b94645c648c3)
(br 131
(k 7 28 0x4142265491d2924dcb726a4fc6d892b121d4408632562f42e69da8a23444c9f12b27e53d1509f145214258bd22a29c2b88b27e4b46d8810c623c46a8e11d28e3e9460fa938e309d8fa0b744c5f95e9982bc7b1b64e846c9d95eb582488e9151f444d4725660c1f5352924fc4e8631c6af844c952922f444ca12ae59c469470a127c928a3a8a28e8a84f08113e5184faee17a4ed5f09da5a6d899ad638c4ecaca560da5382b545414c3)
(k 8 32 0x8509e9456c45688990616cbe94926e1c417a89b121132bc9ba4a4ccb71460a146c6487117e1fc2fd2517a29c17a4292e26e4948f15728c0ae5b92a3d87510225a3183e91a20a236969360e610a3e98514e28c5693524a554478de0899524dc3896e2044688f2b22549693e0db29ea292b1c628d6b0caad2544828630de1d44f8811924945188d12d44cacac201f44f9371ecaf28e6d88f1462344d889a764e899a2e12a1b62ae44cac93d30a514b70e26249283995a0fa378ab93e2344d9528e86d844ca92dc10ac28c917a51d4514627cb5949574514998951065dcad96d26e5845194f25616e474bb93515a59ca3a268a844c4ea2a30a2a25ba8a47428d592760fa968428c261927)))
(br 168
(k 8 27 0x26a578a3136584959812ae44ca18b90fa2545b93d09d95e2c45186f13627c50a3a0af96e578b9296614ae9752da44c6492b26e4f44086526a8d84d13b0c61f457cad0ca4d5450b716c23653c648e30b441cb929223641d5513a16e1924d45f8db1729d89f0c652440ac233aa188d85d11d514b888a20e3281c654c8d8c91c45c8811e4578a12c2d885b82e8c65183190b4952d02a8f25e832a92a8e2b45b8732364ac3e86488117e584b29074ec30d0b12549c4b53d0af2a4b690a1921243c8ea0a4a869393726a56ca595f13626a899610838ea5c92b0bd42c5492545410aa288395226c49d252fa085152a1aa658505)
(k 7 23 0x519450fa26a30cb720a01a43e9869a9335149290b4548b82dd154742be1b65b95e42c958a32a451457c9294730d6914512b4155d06191e5c84d4ad4ec2b4929351522e48ba4e2b25dca28ad2d615e5894b0ea2a4938db1474944295b13310a4aca3a0a4749d8e341c53c8e88e96e4cc578b91c64ec9b5248991b)))))
(br 72
(k 8 32 0x15a2c40db41496a566b87516628aa184549692641cc32da25aa7818ab626ea389691e1b6a592716f25a9d85493b4cc24e6da1a2bc36ccd96727a1945a8c531257c58a360db28c9989714e2cc5486d0a330c588ad11e1265a8af0f64551d2e47386303d9b62c4b28ad0b61a49389f18a55c9da2e9c8bd10a49413d4cc958e31ce45c45c73a362968684996220e5653b10712b4ed054e44d482aba2362763ca5a1c64dc8d85b21a1dc5e927152414a98e721645c95226648a1)
(br 90
(k 5 23 0x4746197223a3094646c57cad22e0e29d9270b926c1bce71ae9c8630d22945e88516e204508b1)
(br 148
(br 100
(k 8 27 0x5b89995e5645854b25612527a09290a66436aae4b424c975155330e13aa3851411e2b93e929520e63143882755325a314a385e9522bc274513023e91d12a10a1f49f27a17a4d84111a13a2bd6115323a2bc428a28954b4a12dd1315715e494b692b2b28b89e8c288daee2351314e51c9b89b0b74e444d9b1136fcb58a88c512a4e51d1029d84e84a94210a969050821423086d2ba4f4494abac213a4082143c8e29c98649c53cb91130898a11f4408c50eea893d17e1fc538a8aba25c2843d83da5a5782549295f28ebb952113276619361512ce6194f5ac13b544a493d26e574acaee51d5b03c8af0af25aa8a265b4ae96b13a4f83d94d49c2c2898712b61746293d2e45748d082aee4cc5649693d30d390899862345f93d18a2e44ed394ac15e59cb7a262a2969394744ecab8bba9e4f4cd88d1724fcb58632665749c96746d07)
(br 92
(k 8 30 0x9682b49c915544af20a2fc7b0af5c45389594226c8b8972924ec26a4e89b96d26653c9d9132aaa898528a4b48d90d18a5248e85195527a44c9d94523a46c349052a428a5491b6043e8475391ae3c828c62aa644c9b857276b883b94229e2b51705349d544458c520a6148698128a5c4a492d27a1f43f89b14244c8a986498a88a92e226c2884e8a913649c4b94651c868c3292284a511a0ee2aea88a7a5a4f81528d9b651c4689f17e314618a322a40813a999862341b4468a522a3895f12e14d26651cb0a260f25093727c9e8772925ac5795b25638c8d8b0a764142e8a38e32365ac9593b20a5484f97e18a31225a4f84f9515342a53d44c44d4513511e4fd1b08995251c8da3a09d1dc479465ac23cc31c6142958388a32568a8b0a766d8389610db56c9991b11a4f4a29054e411523d512b507)
(br 97
(k 1 0 0x0)
(br 84
(br 80
(k 7 26 0x928b588335c20c9526e4146290708a4745694710221427c44c8e84926e0bcb082b20a2749996e23c22cad36c2b48ea2e0771065b82f15a41caf0ab9b6414a29070af2b53b04285690508a2bd1323a254db2763d820cad2cc474a31c617a28a5dc8993b12a4b45191d1166b8c50db41c8292622e44c8d14520e29a4fa4e2362743e91d0d61e4a588514645c9b)
(br 168
(k 8 33 0x4acad96127e4dc479ae43499aa65dc7193b0714e444c7d09346c4292708e92a2145994a2263d88120e0b727246c4085b35ca30184af2dc42a9615344cc50ad59c0e25ba8e18a828bf11b04e9ae514a38830f25690724e29424a23c9328c2544191d0e2624b70410b71c47d06b92637816cd70fa408145130f6106528599023143e90a1ae2dc4288f15e5e9b61021f45e8b729649c718a712d2fc9c8af27c54c958a3a6649ca5907276a4821aa989f1ae4e49b91d0f2254930a241c9b)
(k 8 23 0x18a20545047a8a524db0814b42fc9b09b1b6204a493724c4ad170e28e29d8a28a214a1024ecbd1570815148b86f2d24985114e2351b17113b5142944d9892aa8d85d33ad088d84d93b41c6109b137294aaaba08303ea8a4ccae9792b255c9ea265e96e08124c9d93d11a45c968db2925a4ae9ae1ae5686d93b11a24c17e9d93f22e5a48d94a434478ad0a52dc0bc2dd1b14b27a2347714616ca48811134948b9ae1ae62ac211355c44c810850e2a294915a1a4494d74544ed270468832dc36c9311b19155c8f1b91ec5290d17e41caf0d704fa8a51c605252aa45c5290252427d5d0db2bc4b4b724ea68928568a329617a24ccf8852dc9e8bf136389470f62da5789291a38c5553b24e27d39)))
(k 1 0 0x0)))))
(br 100
(k 8 26 0x9a93b23a4b4b714522e4eca892b0ba2cc71937172474939622042665493b1729e842c8e947494851695344f55d13b12b515051272fc5649393b23a38d075243891b05b92b26ca58e321a1368389d0b3a3a1fca58a7256618a888511b474868fa27621a5b88212a16e618f61754eca493317a45c46d6721a478bba4e22e186b889d4944b41851d2b210445d2521a5788397e186185051332361ec9d95d2e25342286448d95717e584598e31866e54511b5d50d12a2a4b282746313655d25256256515050c324a9396208da7630c1ec7528a314792962fc8288693a5848b9729c913)
(k 8 35 0x9595a1ae8e87715e51c7389f1712fc8685894611d2c49586536c2c44aca31543a841d3b175474af92b544514a910514650c3a88f21ac0883ac215e1a4aa88d0c34346d09323a8b8568c313e1174d49995b26e54c8e9b628a828af11d41d1507116216d36d3b2be58473a3624e4d45151d1ae57c8b8e72aa30c4d89711d2b4c093d25613b35d0508f1a45488697e26a51c599710e24cc5191b23ab088d8da308544a49672a650c36a6a4f441d752c22a48b88b93d5541c5154b4b94e44a823a3894b20a5c86924e5949d8951ae44c578610ea5244698a2945e92516e214408a1)))))))))))
(br 90
(br 113
(k 1 0 0x0)
(br 116
(br 95
(k 7 36 0x464969952bab09492e29d8a505389d2da434a896f27e09b1cd574ecb599b28e48ca589d97728e528750a50ae5b828e34a76a4835a862a52106aa76388348b095e4e451a9e0d515e28e96a8a465890614cc4b4a2aca27c2f45290d13e28c4b94554c2468696225aac89ca2e0b14ec2f45189f13225d5344413b1a44989f0ae4452142c28a588934544448a9720e62e537)
(k 8 35 0x136052aa25b88513e47cb88a10d228c5386b54c23ce112d24447d7d16243443854d512b24f48b9192e24e43489f1c21fc508911262c44b48891e5f44f46290d2728f8888c52dc458872bc31249c2f4e12e22c5510e15649ca8a13b23d6109f48c1b649cc54dc58c4ed110e23144889728a2727091326e48d1b08ca7644cb093912228a57966274544598a715e5c847cbd2362e499a164549085781a52727e24c9c93726656451850a264648b0a51aca782648987551c3788b12e20c4f85995153426e50a4e1132cca52b22c43888936c4cd0d04b24447c36d272e41429391925a4dc4189f0d68b91b10d24e91890a1611e10d26451ca913a10c870ae22c9b8750e6242508369621b6489532ae41c23d270d610e3884646930a0c4278590ea2a44c95a224244b94ec11b15e2846906949cd09234842e8b98da664ac94f25a274249392e25445684988b2445c8a91192c43789f0ea15e8a88929cd5))
(br 112
(br 136
(k 8 27 0xb082724aa6e2e51d0d22744dd2b09ca565544e975524c898313952c4781b52d5644fc9593b28e2e4229530ce1dc3698512e5251f0a30e23a8a50a313e23cbc93b23e1a44a89729640857a2e29618652d3912650c4181eab225c458a32dc1cc519321794e52114e2a62ea564c30991cc23cb911620c4e54332260c26ca1883116b385c9460f223a9ba4216e528aa96522e409ae27210e35c4b9392ae29c57972484bc830a9221430c8f12145d5d0c51721a48e9211268d82aa968f247cbd)
(k 8 27 0x8b2e4bc8711ae11d28c8b89712229c4a8b12962bc6ba7254c42814c55cc336ca5a6e14614aa48b953436c4e4968b730ca99370ae26abc85910aa8864c24c388ca30c1ae9c91712e1dc9d2dd210c31392e4858e625a0d72e44ea7226c990d72042dc29e264b0a3a9c92b0b726a54c4b9ae5348f86ba5a2e51b09b145136254a98b12264dcc32c21948d8990ee2445391e25a484a91372365e89684b44f0c34e4d723e4cca583d28649c4b8bd0e611e518b956416e0b210a3886328e534348b930c4595127e28a4e9612aa9c8a913246cad))
(br 136
(br 109
(br 92
(k 8 27 0x238a581d881021aba22a3e554c30ea23e59c6913714c8384993226e0d49f9392be4ec8b9710ea2244e8991c44882293610224c338451ac102358ee17e24e4c96f2e247c3784c93e28ca59152be45c310ae8a30f2389420731a4af0872cc28c574a113e4f45785188e23e56861a2a57c3a9171320e82792727e4dc20473071102618618ce26e19c8b9662928e84ca721669d98a0b992b0e26190e22c0a8230d61bc2e85309a26c18877142204af87522e2bc4c8b31b44e49699912d30cb191b26e09a95840aa62723b856a76084204330a142c3595f0a12cc0b8a5a5196b06e5244886b27ea9932166378508ae1a48b89395e6b85651f13d4748a90713f464b18409154b421c9c8da48c24caaa56256a586b91d22c61447cafaba2048391d27c2b440a6e12b57496942272938248934ec35c408af0d6664910618a224c9d86245cd5)
(br 72
(k 7 21 0x27214b29e1cc409074dc4e98626c4e52710757430c9396314225d6f09d9862b553061a6e204d702baa610a4dcc315e2c45097a0954dc409211941666ba3611915e4384e93622c4989f1e412e30cd71265845092723a27c189aa15a124338711262544189b2322cc4ec33837a6e2bc5889f15d3264f4aa8650e65fc1249d03b144339671ae4645990e0e65e986ac85e85ea3627c99)
(k 8 25 0x2742743898618640861a0e48c4f8930159ae6a84494d28c06935cd557c5541cd49090890a966a95512a15e9b86d08913ccc96111d1242ea9ba92186a989b0b70e63369b87f1122cc5194d2c21754dd4912e6bab2042cd74b5592ca41c5754923a224a98d220e224a48b329625c812840fe3584b9ae30ca6a721422721e4d546c4849c98a0d715746cb729e49c2c45f8b34dc2749f10231499035d531123982110e2048d90b1862b25897a16115f3548e8852761273549712a2b44d88b25a6b8b30813145f88708930d81)))
(br 133
(br 107
(k 7 22 0x9b04d93230d3d04dcc3102bc8b325423d211aa26e3548a8975645389b91b2dc2de4dd5929a59c30c8f13b25c368c50c32dccc8909662645e89b90216e4a8a1a365089e9372c426eba93d52416e3985895924553025aaa90e59850986294b9)
(br 115
(k 1 0 0x0)
(br 97
(k 8 22 0x12d22a4acc1895ab259cab9722dc2749115d4ec2b2b79a507a53ca494b22a2dd3717547c2452108726e59cab86111218cc08b74741cc172ba957286c998b0c24848a95d095ab251ca19672462fca591f242b785ca92b885bc9b96e4f49191d0ba5e4448448e2588850731432922b29b9235bc3088512326e8a93d23c52c544a5957244478ccb0257458a3211525a47c87276244d08aaaea2769e8408b9474204892ca0bca424886522a4b4958b3332554ababa2422449e9652ae474aa9372f2ca89593710a5d45f93d296184c089123e0c4908b35c45449192d2ca2249e86924257451157464368b73540a78e2488854dcbd)
(k 7 29 0xd6a48458b32de1e45683b9462464b4a713e26ca586d2e44a8b112b25a16b0774543c8ad13e29cb910a2551d16220c53c5994a2922a85c8d24095d24216225a5c9232748d91f11e12d2e4c50355794748c94931647c2b95311e31424c9b13a5b81aa9e8992a253ca591515a464ae9590c22144a921136598e615d294bd0474d52c4ac8bd58c2e4a486a96e26c519422322e491))))
(br 97
(br 184
(k 8 21 0x106958bf1e4be94912b2461463c90710e2ae4f821d2b23e6648e92d284284b3107244b90488e62ce244b90c25249c8651061c89b8a111626c0881f05a1422b92a0d7294378bf24221c5e8338ae4480ec732dc2446d53727222ca48792140461ae554a6a564dca192d23a5c8912324ec8a86124217a4290208128428ca49752e49d8ac96e2768c93a276224112bc89b2ca41caa85653b4f450d671721365e9223028c8a19462045345c86320e254a49672848a91e0b92965748c922174d28b714613d25a5cb321424b55931a25a10e9e8398a12044494f2aa4840c5595d44648512b4542324893b184a4ac22764ac1796b0c6112bc8a314259ca599924233a4b49e95523aac8aca2a2564ed3913d464d5)
(br 157
(k 8 27 0x4ad5d24647c4994d09d484c09a90c24743484388ea422544196e1744285552b5245e9070508e627427839aa63882b8734645245d49120452c9e8ca1834dc5296123e41c49c9699d26e23222c950ae51c465611361124dc42a425bc91023ab2254bd1191945991e12a23c909594e42ea2dd37119274158610b72bc242938bd1615744a94923c2eab7a720b720d530651492742e92b0da1bc2947123211e4082fc9cade3388b15d5841c4838d22796214225a08f15eae9932de5cd2126eac9912c22ccd49552960c48e93d0792049c8bf0da464d509d04988e458a108b52c528ae94926c1424396613a2b45089b2725248f0870674f46d13d2b25548f91d2324e44d86b062488528a135c2fc544ad0b4b9)
(br 149
(k 8 20 0x5948c85c94b2324e42e4a10b947d4d0b714239d590229492424dc8b0b92045b89b0fe1b44a88514417ea688512a27c738830fe398c7ade1066a8459220e23061c4a123e24cc0815ca129223e4997218a1425d43692651850a0e0a215aa48c188a286b0907045194318890da4844d0508e2136519621593064e981232224b71392145acae89323e52c2e55527a4e4b29193545f4e721c0a324cb92725245b89b0da5644288912a20c4f89154c554284730d7204bd)
(k 8 21 0x4756113d24e4fcb91aa2d6318a5a6e4b45641e447c8e9724dc42842a92439271495342465c890a7e524a3832a6e55d6b18309e55c8a891316cd8b194d0925ccbb8bf1ce5649b8b713713749d832aea591608a88a972665a72ae4594b4e421c306564ae94d5acb78d525a4f49ca8626e354a491552c2864597255c8912d24e454ac91d316484508d5089123535611224e44b16116324ed396b29a4d8a193d28e47ca79592ae4dc8a91d25a245530a49365e919))))
(k 8 29 0x2ba45ca588f2ccb9132254204c52421e41665f8a72de3548d8629ae1661666294f132166454d713b52c938bf2e5231ce23a4e49685514a29c4b94b242354b70bf4ac39c9c8a510e5acaf93722e1e49d92728e59c9089f1266244e94b29248c5c93611b11e4dc9389f264bd09186b932518d52c435c2dcb112a604b394722e27c9391d1aa2fc2cd4b4640b74743145286d23248c9946c4089d26e52c938b91261325f91528e45c9d87394e2362e4498bf3545e91211d48cae8892321742b8a524e39c958b112335c3c9211aa48959))))
(br 140
(br 92
(k 8 24 0x42c5f849a260532a20ee4986f0e22243c91f14a6a84995211247cd70b31ae4343794908a2944990b23e5188f93e6d85791f0712166a88592e1a453a361aa1aa6d86ba7245838830a2629c4f91b116478518499b656844cbf41c4d8544a31360e4544a50691c44e88912d22c4f8b38932b44ed1f30c2a24ec9689db0229c9588fad646c42d5707749c4d51307330c8b9aa157186499513025cc9593b29662d6103f1466b85f9512b4a48498309868385856727a5248f91b1a44ac55d0b45481049a0e46c91)
(br 72
(k 5 18 0x2a212e4c8a909926c4284ca162742f48f10718646c4e90b54c19d6115a45cac91d13e22c598a7)
(br 89
(k 7 22 0x4e8a508583389e4dca92a6242519a52da664c68b8aea25a25a6d89926a5d4a588b0691c44b45388b14651cba9352da40ac212142c4f98155c2e2ab843ac236d1d1572bc2bd150439324753910b2ea8d86b8528af14e9d88f0aa2168e8392421ae28c2651d2ae4b42a902565513545e8c3)
(k 8 27 0x22447c939212948687736c1573549b851a365848b0c24e40b428ca9089132152348c08ee2425286323a10c278909465b83495a23e409b66b89506a89707e15c319530c221cd723c354af10b29c20c9f052887112564b890b13e15cdb2a6204568b70a541c908a30871cc3551d2ae4acbf06d9aa1ae5796f0a30fea989512e1644e88f28e204a889f17e8982a2858db21a2da5798113e474939132649b05496e564c09570fe25c3489f14e2fc838a324e4e45797a0db3542dd1315e1025f92630c1b65b82dd392765345354b0ba2764791524e2728383490765421aa688f23e24ca510713a3898645c474990a31862648a8a70fe25c4392b2ae2744791335c4089c97a12611226c538a32721bccd83395254c4e8810fe25c4788735c45a360d72dc61a1623e18c2945492112645435c9717e22a5791336c3788993e2668b89d90e23c5388f93b42c46d39354b1))))
(br 94
(k 1 0 0x0)
(br 144
(br 88
(k 8 28 0x51835c458af0ee28cdb0af12ebc9aa06528c890a950c1dc910db1bc2366a90e39c8b89f05b942498950b729c24c8f0a78650a255c8b8592dc6b93b11285857a465241ae5188995e49ca68a9122628579230db46c9b8d513e2a43549313a25447c7111e1aa45862a4e256ac9170d74ec3483b9229c8898869132ce48cbc9aa5f8b18bf14644c499231524d84794d2560e43c85f84d8bf2963c9152c24e44490d09d28cb704b1a46549da6e13909e28c4a91e4ac34a7a1ce40895a4e244c3)
(br 72
(k 6 25 0x3c95923e5849a94b2be11f116618530ca1ac3b88f27a5e44b88325648cd522e1868588523613e498c514e11e184258750ba2947389f2c20e46b8692cc9c89b)
(br 84
(k 8 28 0x2dcdb23647ca386b8ae50c9588111e0ae46c9f89f22a4ac4094f0959ae6da16089a3a2766b96e1fca385ba2e27c0bc86160cb720c4087f07307344cb58810fe22ca106751f28e2dc9c93d0dea694630628d1d12b27c8a86baae6d83b91e6a80d653c3b9c557c2dd2b13e17cb38a5106685132e225c4083f22a42c36d1d24c3541452dc9588142c9d95f0de6b94e2762fd230284c39512724f49193b354db49c7388f90b12d2ae23e9d94b09688f55c9f98542c8693729413d4304146c21c294db44c2143911b22642c9191f276408ab84f5e410e3484b0da4741c86b56421d150338872949304b13b22e24c4790e51cb094e2fca489da7239cb30930214b32be8e88f27215c53a366289b)
(k 8 27 0x9d0d2a68e7286398a30168f26e48996b32a15a408a685193b2921023c95a2954514d5c416ea68a68ad2755905195ab083909395a0c24e88b1a429aa28a31740d22948e8755647130c24ca1a6e16e8685786d847cdb55ca5883564338309461ae959470db07322a35c528af302474a381ac7909e6d93709d5bc4b94b564b705950c8b821cb706335d0b14e12b1162d6438938825e4474ad15e43421c9dac211651ab22f21c861102618b5a4603565420c5911628c389666a83c88b96e27c5288b0c32b453cd513616e5c46a9172569b8b321a4283482ae3b8892dc4baf28d8448448792164d4a6857882b69810e2256063224959352763982d0c32362b828ac227c3894d5144098a1aa1271474ec8595a6644a90d0d65844d8b71496543123c8c26191b085314564858d726e2047388b1dc8f))))
(k 8 28 0xa329a959230db4ec4e86d91613e3c88912e1aa49862a0e20e24c4f98613b36d7112d23c5693303c87128cac8ad15223c458690a31b624cad86d1522889f12e13c354b30b3264ab86aa2e1269d8a18710d245cbf14e8e94b0918c2246a893325653d150711353551b09d92b23650c9e92322e9691526647c478a715e15c619ae13e1ac27c59043926274389863144ed0711e25c5388e91b2cc4d54b0d52a491022c489869189923613e358a326c126518939aa30c8a8499661b68d86d8e245c23a48a3e1a50d))))))))
(br 113
(k 1 0 0x0)
(br 138
(br 97
(br 112
(k 1 0 0x0)
(br 104
(k 8 23 0x484929552c2544889492c62c49b96912924a5e4a89492aa4d45b97510550c48d1111f1cc5953752c14362d210f6474bf91f22653ca48892a6296b089d091a968895720ecd8a194b4cc28ea592317a53d3915725258c93a322fa24649d4b0954a4c1899a0a20aba853a422966744a8b717a296bc86b24a584c491f44c4a4a29252ae54c1488f23e5549b961222524a886b272b4894894891354bc93f16247caa88f29241491893a224dc690b091e2449089d2462669c889a4a4482b85145a53723c9392322c2d8651455440ae45a2226e272a2907222be882aa62a24e427e4387b0ea60c93851484999aa1114dc93a962f45241ed210a316c8893926e26ea5953275430a8a2631654d354656b09511f4e4474d507f31623c9c93f44447d230d6157354968911124fca88ad0f2898a4ac62729986a91f46428aa48a3a725a4968692324a4898bf494db)
(k 8 25 0x2c45097929e26e2fd4b1125849684fc9a93707b24a49c359452fa2c49b88f5ad43056a9621a4491129e4dd4708f1aa2b51d185296b1a422424dca388f21aa48479114e469d531591624749a92528e2fcb990d2266d8a18732f41ac53c39d4b2749693528e1cca28db21a3549ca460a31ce2148f24e52c9b87510e2344a8d516e2b25684117e0439aa23c838bf50ccc94911d4e4328732fa2c4b8a2208923c3288516e3490d1232226d9162ae44422c9188f1122dc9f9532aa5249bad61123590724a9482753524e58c86a32125272564a79270f636c9b91f2c533)))
(br 104
(k 8 28 0x14928a9c9622b45152509b2fc2e4bd14727c5ac2e48eab65544b51f06b4944d8bf5dd230a592d445272325195716e051aae5b84ea4a12d2dc6aa52232c586aa460fa28e3d8890fe4389f92925a4d4c187f13abc89aa3e2b5130918af9294e4d19372e44dc8f89d246414aa91154c3180a2a2a3e4dcb113225a9388fb062b6b98a59372426a89c8992922dd3315711d2a651c6a8b14dc99ac6222354bf09c8bf292a387326e4848892915a1d4b18994940ce9c8bf25a4d448d510fa604b18992220d2445292f42dc1526aa5226491835a4a4b49991f15a8989f92724a4dd191c26d854d5b26662c2385b0b11ad0711317a7383845b95f2aa9c9492ae444a79531068b848c0964389f2e4bc8d516b54c1ecbf1452a6624bd0b1484b482b647c5f89f4752328e9c8415271128995709f41ca30ae2264fc9c94724a5b93326e45d43)
(br 112
(k 1 0 0x0)
(br 116
(k 8 32 0xb929e6a810e51d4f2e49915b4644cc4e8792ee55cb995b2524d8999260932e4db0a2962b8858a2e3024cc5154b4945145c92514e1e44288f0e624c3491723221ca194b58c4a46da2247c2a52d07724441d270935ac16d1310722c0935acb90f22243988f27e5944d8db3022b4b891129e44c9991f292554968992528e8950b112250c3d9392d647c9f9250b622c6d91324e468498a19624f81ecb915226c4788b0861a44188512a2b43f89d14e5c48896610e23492a420fa508b7)
(br 80
(k 5 24 0x5acb92ae2152911e20ca888b13626491907286224569251522c4a483da2215c7389f)
(br 161
(k 5 15 0x5ea4e4749c9731122a4a49451ae919210a59724845897e2dc35d13)
(br 109
(k 7 19 0x3e9aa2fc44cad11248c44c6ba5225448499a7217e35c5697512a2249ca3228c4c89c97a0d535d1112913a464548889aa4cd271252cc35c5cd4928e54c2b5371392ee474a9ac22225f89b97a2c25245e98114627c9194b4a4b18990bd0bf5252718332658c999731662fcb086ba5227454ab2127544ac94543434e4c89d11235c9695144c2c4549390d5544b18bd464b905ccd5222274a98951521729b89b2c218c59a7249c8e91323248491)
(k 8 24 0x5989482a49192d27e515611572fc61136899590a94e42e5491192f42f42cc9913a47c478d71aa1a5110b9056c458651368888f13a518d523e35c869252e22344aa462a4790b322616654a6617e44c8905852324a5189b1ce45c4e8b711329220c7391711651c2b92516e2a44e88f28ab582e5392a222ca295922e4fd5b0d555c838bf26e58825a26c9f9722542b88f226274868a928a4d5231164dcab9252b22469990724426a6a92524e39c5989125248d21))))))))
(br 144
(br 97
(br 112
(k 6 21 0x214a68ae84e8a70fe20d4b2b49695914d1cc8e856a5228a32448b02286938514ad1294d53904e912a4857495272604a5a222c4214c50ad0ad2743985f16e1ac3a8a198a254588a728c2dd0d07321a4d525)
(br 104
(br 109
(k 6 23 0xa3b4e55c1847b12715c3f86b1122521f48512928e9b84294b0d65b849d4b0e4b690523a3168882c48b4ec5cc3f83b0d639814d4b27a2149113b4e44e44f55723c2843595758c51d23)
(br 91
(k 7 17 0x2c6358b0a8e5643c82f15d47d431432c651c8fa8a28c50d4b13d4a44dc5752923e53c8e9592c65f43ca224941251307d0a54ec568438850fa165690850d66497907d464ac9991570d61463d8f20f22a85294b0fa1c86d3544d4a28d52524f4cc93714652d39)
(br 86
(k 7 20 0x2884a88714f5149a89aa6e396afa8619c50d4b1474941ed130910fe60c14421c48a8e0c2c191314658ca58f247c0ec7314e1464e9aa1373542da9d93512744c8b0f65f40f8a30a3474b0ab214e2740ac911461848994b2ee4945b053a7652d050a194e9188991f10a0493553b4a41fc3d88b10a0554ec929052c2076348ae27511)
(k 8 21 0x14711617b0732c6a489da864f43c859574c084ea96888d2a6e0c1a6e6651149c50c9b9350eaab91307324e9284d44a49a94344d4b1612b208b21c3d9792fa215435ac52d4f14758c4a48895928e55cbb8a529657d7b14f0f6918a193f26e4742553d2320c29487d10a3a8a587b29e444b193f26e4941ad432b24e84594b1cc29e32a9b9812860daac8c9122ae888afa4d4605ab13706933aaca4e26e53c9397515d0d65d4ab92751ca8ad230228eaea2624e8e91907b0aa0855a4911929ea766a89a831a8ea864644293d296564d50d52865dc8c94927a28d75135494589374e413aa18ac8c2a4e0476bcbb9a12ae1a4918a518459d290a32868f842891096bc93d3544ed3713b27a5249493913948c3f8891163986aa4a41545))))
(br 100
(br 91
(k 7 19 0x4ec1ec0f69c9a92da4f48f86ab029d8230ae4a423c828c50ea3548b18411a184890fa15c4ec9d14218c731471422254b06a8469163085521a2751313b0b49123586710e0331ac1d92653c3d8350462341242f13a142a588c8c623a9e90a2964f81843c91e1cc2d84592652c5083d93a27cad)
(k 8 24 0x9d214122478b08530a110c3f919043274bd85f0da24c284b30f23d8498b316c5f8158a1a4e2fc8c8a1246539aa0f65dcc196b2be2586a93e26e584a294d20a354c09292ba52c3693b0c21045f91603d94e4e89314261ccb9372ee224918e616b306284438a3a7623c8b13a19c21428e8986713a308730852cc7b0d527a5384588713e2744988d14e91818cd50ae124be88708b1e42a8538ea4d49290508b2144ec7333229294810e4592313ab5a2613a22c50a962769b83c93e93855ca38c22744f8b316cad09113e22c8f8792461aa9e86a8b2122c08a192323e4dcb69594e41aa9ea261223d87d2921222084e9422c44f4891254646b))
(br 140
(k 2 2 0x53939)
(br 145
(k 6 18 0x2742254327a5f4184b124e11e514ad3322223989d8a5852a8ea493f1464d4a29811271f49690d2e644d291114e40591ec5189513e2444588f2861cccc86b2849c87f27a6a893)
(br 88
(k 5 16 0x8b28c9b8a750c50cb729e146a58488f636c30847a7a1128989b8b714e178444518c24e8bf)
(br 52
(k 7 20 0x494b090510524a4e8a789d94d4349394924a24e30630a2626aa185b8ae0e627ca18b347c1b4a707323c1846b11613a4144f86d224a105325253c5682096e44c4492a26e52c1ec2b4910951e44788b067224a113a4f4a516921435539)
(br 156
(k 3 4 0x14f50c9e8db)
(br 80
(k 8 23 0x15a1ec0f26a893a221aac0856a269d94b11158423cb081e4d52c213e8f95a15aa2ad6296518b583c9aa584b70d543414a5641c89d58410c2d8ad1b652c4a88304327c51a9e2264489695d4442e6a5b320a29123da3e26e5156d08f29c36a52053dc329a474ac8b34453b524093a6e888539aa4344dc53cd521a36c4686d2dd3b14639829e94a263061832246b2264fcc0927116514a68b08413541cca74ec5cc9497951c44d1f29258d5708513a3543542b0890bc355470ad22223c368b715c1e56909d25a49c20a9223e51cbd844ac20c4a794b1451223549d1842244ecad29e5ec738e613b224a591d11149c6a82b5270da2dc479952221ad594dc49c9b93b435430a1a6e434a38868855d496886a9a112a28a68a2112b18ac94525a544af8d52d2bc84490d604244634134d513a3c8a290a56889ac20896057114552525)
(k 5 13 0x23e9295d25a4f4b090550c5e4ae8a796d52c8e93d25a1f53b18a0d520a5d45287b24a9393a296c0885))))))))))
(br 100
(br 89
(k 8 26 0x16714e918c396723a53c4d86757c57d4b23e65cab8308c50d61d43e89111626cd699b1524743069195a23a3194f51cac824cad10a6b8970870d61eccb94b07b59cab8a79260932b52306135c48c7312e8982b4d706a90a4e43587321c5494f29647ca695712ebb8918d529e8b89ca4a4dc0a718c5090e3623d843aee22e1980ad2329e4643db0255c3553b11765c0d71ed2326e45cab88215221c4788511d2449307b2765686a9d22768984283d922464508d614d2be438a71428fa3606b48c9f)
(br 137
(k 8 25 0xa6853d2929a2745887b2dc16e1ae4289118119c4e85b879122469260c2df8a692e1aa5884b97510a4da760976952502324996e5b4dfa7601e4b724c588a112225c68b024b4c3abe15b24c495831a247d574fc26c23aa18d194f1a2244d3aae5348f8b14ec928d54f456c8f87b1dcb382b442b022444696721c24c30653c9f96323e284b709d89b24c56997316af8309ae12e48b0259d3515b1352523548f93d2dd4b15f0e650c4394b1aa4f826c4887b4ec4f8af8b72b4144c510e494a904e9ae2a41ecad13e5ac4d88b0ee52d23052cd50b218cd69d21361d2a29292b23548696e0ca4f93f2864f4918a910ea38a6874a8e48d27)
(br 88
(k 3 3 0xca48c48c7b)
(br 53
(k 5 16 0x224489161ec538a91a21264d85713e4e45086313d48ca38d5)
(br 79
(k 3 3 0x2860824987b)
(br 141
(k 6 30 0x1c26545087d12e29ca895f2ae1543aa525848691926e35c3194d24653c2141f447a464348c93726c5cc70a4a2b6a18bb8934d41e44783d89326cb71774ec24ccab3612662829d1913b5dcd5)
(k 8 34 0x22c21a3d94911f51d452ae5d424ea6a862524685352711a3993f1453845ec70ada286b5874abe24c13a29c10e4e8da1145a4a1919142232baa4e28a4484486e55c11a458a127e51c4488e0933559b09319c1b442b0a045ac25fcb596927e57cab9aa5dc773a423e6a8310c212c4986510a3198326e9d84e8932a24f4a196126e0f66a8ad12218c509391526b446a4a35ca78494e10692ee1143b8a914b1cc9d8a128e2346aa8a5b85b8ea16eac8c520a2869a8c18748b726a4692908a5343193d2c22524f4d508d5646b94f27651d171430892725ba3a22e2d6a393b3364743a95b2964149a94f26e4d84e849cd527e5b4c186732e55c5394b1ae9d8d10a71261fcad90d27e65cb388518cd68a2b122764d843abe1d46292508a2ba5b89715229a8b9472b24149a91d26eb1923)))))))
(br 116
(k 6 30 0x2722960d5234692ea2253b22245c968a725212c5189b12e4743d8498bd90a234b09754f44741e545524928a288d2a429614e6a90a0f252c730654ec1cc4b13f25c5484693a5297e27c7091324e2444a8a1)
(br 72
(k 6 28 0x1392d6284a32d219c2b92526e13e8991b3144991716610a9d8628b123c48cd7093166548692b24644e8e715a1ec4d8db)
(br 89
(k 5 24 0x22e284d50c548c1b48f2d24943084b0ea234a49590c6274348ad0ad36c8c8e713e28c6b911)
(br 112
(k 7 21 0x1124e4b49490da29c869265344e89b1464444f8d71522b43d84a82191e15a41868a3626cb98c1a1a4a4124a30a18ca4a4255992da0f2c18a528a4dcc51770f64e85488527c0471e4930d22c44e87b11b5dc9b8a502e1ac6894b15c2ae2c4c547cb705b93a6d873)
(br 107
(k 7 31 0xa307344ca788987612c218672842d9372c645c1cc8f2761ac8c89d96226c4a836cd529a3196e11e9c8ada220b9b0615c9b868cdb1cca795b11e254b70a326c2986311f4ec26d170fe29d1b0898731525b8ada9e1b6328a7a2e29436c632da444bb84b27629c8e85757c46c830d50d212c318570ca29c8c8832221d45187b22ca180d52a4b726a28c5688512e8992639c2a523)
(br 98
(k 6 15 0x790c094d46c0964388b06146c22d272c42c248cd50ea49cb688d4a448c9328c548548852da9d8588ae1464f917)
(br 145
(k 6 20 0x5194313629cd1057c6111626c8b93b34436d1b1521fc1858329a0c26a8a7060ca3344b3a4e588bca2643456893)
(br 83
(k 1 0 0x0)
(br 182
(k 6 30 0x1422526da264649a94b2924f455c6b15b58c36d370a65b86d91e3122188e8a518c2dca337e05496e6d89b0f6d588ea221b69c836cb721c738ad91327c4188da862864ed830fe274d1)
(br 95
(k 5 15 0xb10d12943591928e2344a8832226a8a92722b4a18a3)
(br 73
(k 5 18 0x47853c7b27e418872a43a89d0732b49aa262143299912e1f49c911)
(br 84
(k 6 22 0x1cc27653d5b02315a8f86b0ada9a4ed632324dc56d1716351cd51452240f61aaa389f1128994f4941cc6a83311a1ec3c89f23a53ca51451f48296e26cdb13f4e4a1883)
(br 65
(k 5 19 0x28614214268a261a45288f15a5b88d0c628e43894a3e4444f89724e45c9d87f)
(k 8 26 0x2845889d34458c194b718c8893924e234568113355572ba4e41f4db21a1942551d2dc4788d90e2342c49f06b39c9394628a15c348a51ce27c3a84310a4148b93713a23c890a606aab64e4db06891f0d115c219b61ac47d6315f44c2588d13a4648890d55c294651cc15b36d5715a27c3f8ababe12aa389d08f39c1cd1726c2b610c9b93d2224644b8ab88e8e66894b0c62ee4d91f0a65ccb72729d836c23cb11124e48886310a2ae4a88d0ad8e644cad2dc509161b629e56c8b947173252ab8a3ac24e49b88f07308b0f25188f3544688f8a694515a4948c89b44c8291711a42844cd11b42845193a2269d96e4447b0b72520948f63b84728e22c3593d0ca10a2c89da2214c564a30cba52194299112263e8478214a52c65cc568530a11d44781d4b18e69d97714512e22c478d62264f8479625b89494f316604bc9632d223cac87928c4e9a24743552736d830e71571ce60ca396b2dd43))))))))))))))))
(br 84
(br 116
(k 7 29 0x44c286524a697aa88a68a789b2c4bd8932d611e6d8ac88f49c53ca8a722724e858ad217e4357d1162668da4a45c24a294bd21a1844aa3228a8f846d253141b46287d10e274514bf10a27caca5a11b3142fd3911a2643695b0f626c6d893474544d50611622244c8951aab08b09720ce18a3b88d0ba1b4ae9252be1f4a894b28e54cb19050f65645650d15a0a66d9191364889991f14a49c56d3b384584368bf2cc2ca478a513e2e43e8892dc474a1)
(br 112
(k 6 15 0x1290b74e44f92729210e1ec22424cdb30229cbd494494b113255ca193b0b747446c47539286294d11592724943996728646d2d02aa7250c36d2d21a46cb9)
(br 109
(br 94
(k 5 14 0x122294928b708a214b286912d144534928310821f45f89b15a594348892728c8b1)
(br 72
(k 5 16 0x12627c469131330aa1f4ac9532263d8ad2320944a8a510a264828b3)
(br 88
(k 5 18 0x44c5b12646c3e833a462261788d13a49c528f61aa1c95f29a4ecab8d7)
(br 107
(k 5 20 0x8e9510b7008cb71e46112e294208891361fc3e85c8d29484a9320468c92316623450885)
(k 8 28 0x5149392327a53c5289912a2142dc2dc16c6b2e627c4a8a51cc438438a291d2669485ca2e2ae9d92710a29892a321fc4e85282b8f60bc0ae5c91622e4b88509a27c3f85c90e274d505125257cc191f24a4649d8a507b09a4e42b8e61fd1b11922eb184588908b2544287f1360b25689f0b921c9289d44c4e5231292644a492a0a6883d82947d10e4b48c8951aa494a696113a2e49c9332dc47cad1361251251cc3d96e1142dc5684508ca69050b71aaa288708728a1a43fac616e8985b84546c8f0ad1aa53482a462344c8c223e514c596311244c21c6a97248c44d0525a53492835ac220851cadaa621cb187f29e49c4c93b26627491a921252144949d1292b4398b911a1f4bf0ad92523e49c9b8208ad44c2f87d08a9487f12a0e68282f1120d6a488b11a48c4d9422ce2b49305086d1845f86aaa246c4b87d10a2b4b3)))))
(k 8 27 0x5f85693923630810e23a54d5114e919330420c4739660fa2cc6b09c95146c428ba1e4184a2a26276ac849439c850ba2fc9d89f0faa8a321664e505324064a52294a88c2272a4ac21e44a95920a5b48c85997e29c4108990d18444c52a324e4bd016624c853251b11b44c44cd72b220c458a520a25491087023c59992174b8831246104ae92652ca2a261dc5388312a46c21d510f2564d512922641c4f88b292184c5113021c3696652c4b971236309aa1e424d5117a26c5f8c520a524b904a91b2ba45c488a724c9c94326e5148294918a1365e96211d11d3248c87d0b145d1b15a2e44189f34412344c5989f26c5c88322e5244685690e35c3c89518a2dca1))))
(br 150
(br 66
(br 112
(k 6 20 0xc34a45ba2246cba9250c545c4a4e913718a9d8a4a3a2d2b28a4a721464489d922157344498a71061e4448c32c24e46286b2ce18330ca154c16e6d94a1861866d93a26446cd7)
(br 116
(k 6 20 0xc50c0aa6654b28871221143da220e66489f09151454d4923a2fc315290c514620c5989917e5146d88b08a6a84f92a27454ca1)
(k 8 28 0x9132446c4382451136cb18a6a2620c53ca308c8c946c538f21364486924e27cbd13d5842f422244c8e9328c9390d2224b08e61b65848f17e0c924c9d28a2a2445291513541848898a1114649c92916e1ac4591d1ae58426c912541b62324aa2219423288aa212c3d9331161cc9485f28a2944e87930c184450c31111ec2c8db14e26c448d718a574c08a528a2448994217e28a59a920870a1a269d86d2ae14a4587311e1672953d1462541a46523e27c354910fe0f6538a793b2f4c30918f6ad80bc3f0c610c3f8a70a22f48310712251cba8d513b1225d4a19474cc5f949272444ad8990ec28c4b1232764d839d3d0b728c89a362728b855d2914621c4e9632ca1614a4898693543c9270690aa888b4b0212a2225ea320bd445751114945454512524e48d4907b4e46849136cd1)))
(br 54
(br 75
(k 6 18 0x64891074992598db17a17a448748220c2c88b712a1d2245111421666285b8831223144e9c20e62f43189909a2725f89113a2248f8a70a639c648833444ccb90910752247089d0f2254508bf1ae39c9b)
(br 147
(k 7 26 0x17a27c739172a62744a97b2b207a9d85e8c30f64dc9a953106254bd8e722e12a9d8a3ab247ccb92217a30c6a91126e1869d92327a132929b62224947391211130ca10c331411628461a4639c4f9592ae5ec92a922528986a93911e41c9289f22e2f51913b3242aa5e86a992284e90a29d2494e1)
(br 57
(k 8 32 0x11d3442ea4e49920e2dc2b8890f650c32e53cdb1ce8d89f0ba222439723143e89507b2fc444a11975646188d9920fa228649261464f4ac8b7142495490265292e4ac9494cc254354b944c46c5751126644c9da3200a63d93223c6114e15c4384c97a26c0889f2e4449110ea084184c917e226628411862545084d8439720aa6d89518628448d4908a20c649a2c08309452b227c8b89509d1043151123a284e91591b63a44e9c206a96336cb9112514888bd1d21f4224c50b91044a85c94230c5f8284e91324649186b2b22fc898b30a2648354db27a1325e89d17e2246184510628430c95292324d10c517a30c4c93738593)
(k 8 31 0x449321924888ca92444628bd28a2841729a9991862dc9e8652921f4a288912a2f4108648924452906299212245ce09aa2545e91d14274874899384172065c59932a797b1365c9230db17c4988908a308bd18a25461855342125290949aa264d1107564ba86a89d3a430c64864862a767492216e1351851b1d28c89b94933a50c749c21b60c25b88908a26c4989d09130c254d10b92aa5e85c9c288aba0b353c6b91d27612217a264ab9722746189336c58430cdb564475430c3254324bf0d10e710e27c5e86d8bd1d4a497224c4185c9661f44493d09f314524c90db2fc122688489926187a122748648749222768892309330c8e8d10c352448cc097e11d524b904c9722544e8e936c3a4451842924e8c538539))))
(br 78
(k 8 29 0x1552c29d94526e04530c4183b49c2fc5b0a354c4f949028a7645c4f8794a45d53306a9864ccbd8d713e3983d8a313e4cd4309f2e42e4889631224dcab8a528a32e47cd50994ec64c5cab62c299888a9a1a2929b618612a88883292494a18a30b21dc449172461d46b95b284444a189f0b225492907266354619260b936c5f9662664b892883a528989a86da225b84d4688971ec3a85924a514488a10d2594228571ce18c4a8a510e20c498d52228d8344949371265853b2b646c24cb916e2fd190bf26c1863449ca7650cb38bf0ee2649292313e56c8d88984526c2c9493245dc8b93b16e35c1369c91124e294a289736c8d9c201d10e24cc90f220c4d9912ea164aa92528a2545f8971664444f8e124e614e9)
(br 116
(k 6 17 0x1275441263843da364891916e564a48991b603e97aa9a2201eaba62ac218a94820d3b22653ca28410e63244987b08a2cc4c9aa2a25f8a1)
(br 72
(k 8 35 0x5197a26e464a298612a2e5070bd264928918793542c813d2e4ad9b5332124c59c133a554b49795749b8790b26a89b0fa2cc444938612f45091f28a294db26a1430d530c8c95714a26d512362f4929a211b2545c98a232494c908e9b648c2f4b88b223a4586a8bd35c3186a8db1aeaf85ca322541b65c89527a18c939a22468b883276116344b091f14e6186b91b26c1ac354770d21ec3e87f11e49436c751361648c93b2221e4319322220b92f51b2cc3546198a2364ec6a8793244f48391f12a34436d5326e495594e436c5992e1721468c88e9b62ccac9431aa3145083c992998315112365849c9c220e23c1749d99346c4a8c514235513)
(k 8 25 0x5e82325e4330d24c85723a27d111165146a8bf05117e0c239c5b90724c9e9590bd35c17a54d4f20e50c9d9272468884593e20e5084fa2613e8c8972e428cc510626c44cc91120452844a9861863242e523276116514a123645c1cc990a32365e84791d10e18c919332364eca78452262842dc9c92a1aa938998d530c226439832ae4dca993e09a16e3593251449d2536c30c4a91b20c2844d44a9b644c9294514e4d86a89524e184738c90ae5148f89f09a29c448b91062f497344117444a989291e36ca897a3442ba20c478892f4509252dca1843a3626a9c8ba98a264e1))))))
(br 156
(br 60
(br 112
(k 6 21 0x45c23e5b89d0ba0d57510a53446d3511a4a4344c30d1514564c90ac96e3b89108e96e4c8689620a74a4c50db1369288e8952aa18a928db13e274e9)
(br 116
(k 5 23 0x3026495d10a554a290524e24ad094d37236c5e8b717e464348390b91442aa30a5227c8e895)
(br 148
(k 5 18 0x6d84dc8f8ad17a4d424c5c51153cdb14e26c4dc65153414b910727a918c924a514628c3)
(br 134
(k 6 23 0xd504e9462444485323629a6b83d96e1229d91720e26c829720872444108f23635c4489522c4647302c4d517a6d89f22e2149290512a2745b9261625f83199231441943)
(br 109
(k 8 30 0x9a8c8999622b51d11a6a95d1534d426c43ab22144749524e24c54c3551908a21ca28931126184894f57c34499a3615b515230aca3a8b89916d0d1474bf11935c5d4b694f26a5749baa205d2c54d13a55447c355191322dc54d1b2aa524264bf22e2aa6d48d8b11223546ba464dca684885c57554c6188911a2c45691f2465251d0d12151115522e48c5651f10a1949a947266514bd028d4559cc68992a26bcce8328aa554bc91f24e24e9a8930d145c348d708f9a24cd1d49453d05)
(k 8 24 0x289a248c5e89d29e2447387512513a3545b90e464a683da4e5645f8d709d0ba52ca98afa8e2d6475711231925458b1452f42751929a24e474b8a6a23a5153b17b11d4ec2e89d1cc34454d1d4dc3449b851c58a76ba865116888888ad2961d430935266464af92518b2aa1715b5432be47cab84e8f614616cbc8192445c5350bf15a928a193b0fa649a223a9194d354c304ecb113a68892935122648e72b22545f89313e4649b0a32224dcba95522e53c9d84297a1a25b8bf1ae324990d50a7494c506b0d129e55c538910872c4499330b71449394d13e2f48c95909335c5f88d98a5185ea8e23a8b93b2e41ac9288b1ae3146486193a4dc9d89922e26d05))))))
(br 72
(br 116
(k 6 22 0x59514324b093d18a29c4394711d45cd51450da674438ca0da9385c4d5064234b310d1c22e262a4a1254349d12523ad686aaba23ab28478b921a829190d521435495)
(br 112
(k 5 19 0x11f28a1d44f8851268e95b26652cac91713246c4e8d712532462911)
(br 109
(k 7 22 0x889171a223a439192be49c4453b0c353c53c9d91923e8d88d93d10a4dc47d752f45642554f554117354b92224643553b11149c6b11912648cb28950c64cc9b88535c2f46b9652cc2149904ecad30cd493a3aa3454505e9721269ba0a2222cc6892e1320a32f47513e2c449d050bd2cc3189d12e4744a8850ca30d0d0c313d0ee21c5186326a5ccb08993548d)
(k 8 23 0x1a217a0d128d1d48c8b9722cc6b8888bd236574c50a18d14745e8d724e554a391723e53c59a6a09190e8e9921624a88d91118aa5817c24c598d627cc910e474568319624dc4e8c51aa49d250b11668684cd4f1ce8c80f64d89518a2151b13224c5e8d1286444568872463553b0a38a70d61942b9252c222c4989d18a4ed2313b3250508e992ac82745848741c41c2d93326e22c9528a2e2324d50d12324cc45a4a52c1643444388d09653c8c88f49458abe276444bd088a7654ca58bd2464948c9332b421c495712321d45e9460b129664a1a23a22291a7a26a48ca293b414c3))))
(br 66
(k 8 33 0x3103592924a1441d93a12c4789f116688b30ba234344bd11225229e92ac226c09b1846b17a8d8344c94f429e9485d1ce27c5b91b0c2464494bd28c62810e6a8fa5944f92a1a21849d9292641ec2fc870ea1742589f27a2644d88911a2dc4586a92a4dc29e5ea3623649851aca2cc568d718a88824a2c89912a22c949a22dcb09451ae3144989b1121a28d8b31041aa5244a93230c56a3a16d09d1549283552951428a2a97a13a4c9a2132b08d723a6d8648d2073254a596113a314689451454a4a489924a7084c9372c230c568413525150508d0d22545e8513a45450d)
(k 8 28 0x30ca194b1262dd112665c48f96d22e494b092316646c948d711229ca285b89491136c2c5571111644a4b30308651ec5faa250c2fd3314e27cb90b135423c9b04fa5249c8b8632ca3544387d0b948c92836cb951448d4312a0db48cbf08f20e47c889432e257c5886b041c8911e1e8bf16221c53a4a28a4a5231a715336d2730c1f44392729247ca19332462b24c96528a45c8d8b94ec10e9492507b2242fc751ce27c589172364184ec7b26c51c0f63588f1622e53b24a2648b89f464d10c31272b252cd111a1a42fc610c32dc86830c8f96924e23443b7a5346a9621b42523ea0a45c30d2316118618668a8a2b22c4931721dc4f9922aa162a29651714945150512549c5856d2b2254e90339b14a4554d73364cca2917236276649272ca264588e92865d4e1))))
(br 136
(k 8 31 0x124524ac8a98fa47c448d10249a210e829251129488d13e252528338d209da4ea88a4a46589860689511b62953b24645cb1aba13b53cb391714648c8f8f22cc9b95b2865f4b297524a6a89701d8cba3e41ca49a331e29411aba56c9b8532ea58c5189728645c285252dc30c9309489530c6d88d0f2544a69252ea224349171262ccbf2322764a45991924a47c9b94313e1cc3d8b72644d8aa9513a427eae9c215129248d5d23228c599721231231b65945290510623c3087a30c28c11e9b96b0ae51c5e9051b661a4e1272ca52d3708e20c528a1286194748d52464289196611e13752cc34942f4971250a78db28e3549289f20a48cc349c4d8e91324e84ec6da4e264b08974755112316630c9b92523a6292206d88717a3144d87b26e29ea59722cc2e519132214738e91c2a88612d25948e87323e5346886d96e4a51b)
(br 162
(br 66
(br 134
(k 5 15 0x4315492d251c8b88b97a544919052263023c85e9222ccb88bf)
(k 8 32 0x2266488f86d830cdb0d2324bd0bd1741ec7714624a628c28da2a68d892a2e7098f2762a2898928c35c45c4aeaae35e06919229525614e296d14e06961452c8731e5e4bd2760ceab8c488f96e27c619671f44946d88245cd111327628c5ea0e20e4eca68ad1b6314bf4a445c918b723e56cab93f0f212955cdb1175d45f85faa249c9b93b52452543091848c99a9220e9494b30c52c6717e1426491734455c9b1262526d94d41416b17953cdb23e13a3d88f10641c458ab99248c5386d95726627cc88a728c8d9a2234628690f26a825221c9bb0a26c9995b27648cd789499245c5f9792a2688791514146a8d720e50c62a7a0db20e50c4993b2b64cd492365e46b8c51c25346aac22860db524369c235c6a8bf2e28e85095d30246c6a93d2c2296a19052cc414519222a26042293d2be51ca987b1124145e8b30e115a22454d25324b896523a24a488a513a354e9))
(k 8 35 0x10e0e6192c88fa6a850a9a25c4d91b12627d291d210e1863d91b13624c4f8da10723e56c4d96928646cd11d22fd890d15e40c88fa61a523a55914d194284b70a10a13248b94326e48ca6ae22343a47912952434889162252029cc352d29344324bf16224c93893aa224e74a4a117525611662923a4b911b2264d48b9231462cc6d8d72a225d0d07715a3a4689611ae7086481942a9d2594598a117228c468a516254493a1a4dc0da74a3a45c6d88b97a15a9a8d711d30c9188e8b90ca0845297119224e929692c246c36c611121a4c994b344910e91a230c8395722e5245f9433026448689191b584b88868915646288686a2d2a688d962087344ac8b30d2234c0991172584d55741b62e5514f453ca896b0e65349e94b21a5c49f849ce94cc5b8a120e2b4a48d717e2f4519370c930cb093516636c8b9230e94a505))
(br 112
(k 5 22 0x29529129324628c327e2f4b296330255430d2524e47c8e93b09d55c4754329245c74959)
(br 142
(k 5 16 0x54c5c87b344b097d12e44c4989b21a46c598c510a13d354c9)
(br 134
(k 5 13 0xe91621866491b1ae244464748d518a5c8a492928446ca18e95a4928748bd0d2224a6949214c0935)
(br 130
(k 6 30 0x544c90618d88fa1d2cd83baee104c69925a44686914a948991121425c89111348c4f8951462cc6b8db2743a4b109d5d4c082148f344a693d)
(br 158
(k 4 12 0x689922f4ac8952be2c49289f1868c923)
(br 140
(k 7 28 0x9b84d51301ac5114949c4b89f125184ae89b544208b10ee6482fd3324e748749464e827648aa28d8518c33542fc748da13a3a4b3058aa2254448ad12e1cc948851363a46a91b1e432436b0213a5c8588b927620c6a8e70c622c5984e99245cd70b914a39c429171662265f8e912a354a48a8986605691b61274ccbd09d13b12920e24e9d835aae1aaba93a6189b26a46c6d8b722e47cd1)
(br 192
(k 2 2 0x30d25)
(br 172
(k 7 25 0x56a4e25c899a29494d16e142648e912a2449d0a55f44a4790da2c4ba96528624e01e8c9162a59420a349c6b12e2dc3e89b274bc8d711e28e36d3729a1863247312650c49c489d29289496609906a98625c4d9a262424975166534748912744a47922e644a18b1574a4961)
(k 8 30 0x2361426495524e2144a8a54a4061882294164550c336c4389f3552923620e4483511b2641ec6d8a3236264ad16d3244d9a22cc1170a2614a5ac225c4a8a510a41c6a8c34a4b7020eb6986186354ab91f1ac4f8552b652c56a521a44c8db19246c5989250c276b088514a5c44a9d211329e68889aae3a49b8890d25245cb32142a68793222c427652c5289712626c6b8791322e43251b13b2aa89a5252455c850d149c5ad230574c31aa49d29276276554bf13228ca5a0e50c3444384a4c944c30c790821925f861a4e28c6d8990db2952513529248cb116606dada61c539670f251ca59aa5545b8592ae25c938b313e2e4529252ca27e899d20b944c9b89513e50cb2a9aa8829236c9b8a514e46c91a4a265511d2ba81d222661a4a192918c52fa4dc5895b1262cc6d95d1721728daa24ec91)))))))))))))))))))))⟩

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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.H1 := by
  intro c p hlo hhi hc hr hb hs h3 h16
  have h1 : 111 ≤ p := hlo
  have h2 : p ≤ 111 := hhi
  have hp : p = 110 + 1 := by omega
  subst hp
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact one_case (by decide) closedAll.1 (fact_or (fact_or (redAt hr) (redAt (p := 118) (hq (119, 0) (by decide)))) (redAt (p := 129) (hq (130, 0) (by decide)))) (fact_or (fact_or (fact_or (blueAt hb) (blueAt (p := 108) (hq (109, 1) (by decide)))) (blueAt (p := 105) (hq (106, 1) (by decide)))) (blueAt (p := 99) (hq (100, 1) (by decide)))) hs h3 h16
  · exact one_case (by decide) closedAll.2.1 (fact_or (fact_or (redAt hr) (redAt (p := 118) (hq (119, 0) (by decide)))) (redAt (p := 132) (hq (133, 0) (by decide)))) (fact_or (fact_or (fact_or (blueAt hb) (blueAt (p := 108) (hq (109, 1) (by decide)))) (blueAt (p := 105) (hq (106, 1) (by decide)))) (blueAt (p := 129) (hq (130, 1) (by decide)))) hs h3 h16
  · exact one_case (by decide) closedAll.2.2 (fact_or (fact_or (redAt hr) (redAt (p := 118) (hq (119, 0) (by decide)))) (redAt (p := 135) (hq (136, 0) (by decide)))) (fact_or (fact_or (fact_or (fact_or (blueAt hb) (blueAt (p := 108) (hq (109, 1) (by decide)))) (blueAt (p := 105) (hq (106, 1) (by decide)))) (blueAt (p := 129) (hq (130, 1) (by decide)))) (blueAt (p := 132) (hq (133, 1) (by decide)))) hs h3 h16

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.H1 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1.result
