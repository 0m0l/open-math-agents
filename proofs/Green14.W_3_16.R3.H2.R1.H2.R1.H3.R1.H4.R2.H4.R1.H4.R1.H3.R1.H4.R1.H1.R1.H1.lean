import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R2.H4.R1.H4.R1.H3.R1.H4.R1.H1.R1.H1`: the innermost unequal reflection pair
is p = 111, the pairs inside p are folded, and the colouring extends one of 3 listed group(s) of fixed cells.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
The reflection step (`foldM`) reverses every lane.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1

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
    ClosedState 111 238 ((Nat.lor (Nat.lor (Nat.shiftLeft 1 110) (Nat.shiftLeft 1 118)) (Nat.shiftLeft 1 108)), (Nat.shiftLeft 1 127)) ∧
    ClosedState 111 238 ((Nat.lor (Nat.lor (Nat.shiftLeft 1 110) (Nat.shiftLeft 1 118)) (Nat.shiftLeft 1 105)), (Nat.lor (Nat.shiftLeft 1 127) (Nat.shiftLeft 1 108))) ∧
    ClosedState 111 238 ((Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 110) (Nat.shiftLeft 1 118)) (Nat.shiftLeft 1 129)) (Nat.shiftLeft 1 99)), (Nat.lor (Nat.lor (Nat.shiftLeft 1 127) (Nat.shiftLeft 1 108)) (Nat.shiftLeft 1 105))) :=
⟨(br 133
(br 107
(br 93
(br 91
(br 77
(k 6 21 0x3e8144790731f42983895aa6886962162a98650572141f820906106468979260ae5286d099a1a5948d8ad16a20d3b0998209064549a9252c6908532b258420ca526e1164792f0fa54c4988d1423a8bd)
(k 8 36 0x5087300ea3994505e15cab22c53c770b64b43485f0de43c3383382e8284412ad6f0da0dc87919222418b794a14a156508f60ab22c330f21161421dca7906356a1820b2a29e889930a1116b18338928e6568458668d852a6629e106508fa0820a2528692c21b43e87926632a421112ac3692d0ad1dc1cca122a1f48793324c1cc3e89e1065e88d03b8931cc5e99b14a1952f16114102588b175211490ccad0da2f42a44f0ad5540dcab1252ae2ac772622ca8c88323c08b2ad57106156a182082b26a4643c91d2b422c571312f44b45087703e1e4cd9731062c6cf91e2aebd85091a2e655d33092a42464c5931142156b084910a4cca506f4bc20c3b92b0ce8485f4ab445130a58f24c450853c7924c55a6e0e611e9990f1564d4968419521949b8a5236a982a51308f15624cb88752229087943424c6650d2361062484694a13c9b88d9520b21dc2d96307613ca88b50ad1522191923cb1))
(br 86
(br 88
(k 7 23 0x163125174a194b2a646c50d0f12524218897aaa11e8c890a5612a208485252aa4aca19932c218c8c9510e217c1884792e2cc4da660f222abda6e13b4948a88e0ee21e4987b26625d4f11b11e23489877082544ab0a1524164a490f23a444b9)
(br 169
(k 5 15 0x14923a24a999612c64642e94115623a8491b28a24c9a913)
(k 8 32 0xb1808e17543232524b983322c4d85f0961fc478388750ba164258673aa23c1b12e082498a90ab285211721dc4d4a491a03614a90a6612611a484458ba1a89791b18e554a491926a494739d512e244399372cc0d4bd0b78bd50c95961172244a791d21e46c9b88d222b688892107f46c5c8d261c5049a84b0aa2de848912a251c8a94b29a2f45049da364bc0c2909592ea4d48aa562fe99897b2a1dc2cc0ae559331cd4f11122a9b88888aab21848b93b26a4692a143122464a585331c4cc69caf87712e639631215144704746c484a5857236978188952f412f1ec46a860cd4f26e116bd8a48ba23c5a83d91d232534a48a12a24949088f1cc2946f1ce3c8a288b24a4cc2a8672a24644cc97a1228a5e81c5450cc2ac455252124bc4a87f0d22081dd210fe19c9990906c184311152e44647912f1155148c93b2342aca0a222662aca51432d513)))
(br 136
(k 8 26 0x4ecab9472548785891523c9589b1434bc3a89703e8553025748caea4749290a0952c49292b08226d2111612a10a50ca895d4848c92b2c624c50c7915654c204b12624dca512f086a36454b123221e9288b24449452a2612f16a4a85aa26484aa87942411e2548a95f12644cb12342869092f2322cc989630fa44c8d8672ca69c9b89b0e625e2e8b54b4286639210ba594a787d11a4543990d0a08ee4c45586d1164b48f212ac84991525a22c599132be434b885895622a4b9090ab1744b4b52e4156968631625448e8851752d44b448a362c60cd2f0d21bc46c750f220cac85897213644c2c4b924c2f4498952044583a92e28612e4a95930611e5a8b943c26c5a94f0ee1048e87521e16a9588525a9085a93126e454488970f61e4978b31368483391b23471)
(br 85
(k 7 26 0x18caa91d2824949894f28a45cb394b0774849b98b0764b4ac8c18a99730b14648e847a4a24a52d8312111e2c4aa94f22e162a9a76162c38b9a5a1c51b20c958548851422c51311318346d1512d24c242a0a12023a422c42e9092621622a4529a1584104909421211ed4b11553c2824845730e4dc2e8b118c4b49a92526e4c4299a123a194418e62e51b2b244c95a8617a63897)
(br 150
(k 5 13 0x194594a512615213c598a54bc23c670934645c92b1362d44b8e7)
(br 73
(k 6 23 0x3c931242978b312e20ca98a98e61042c40508e152a7892a860ca2a44bc770e24c43c89116625c5c8a11741cc238415445650f0b99623d89530e0c445909)
(k 8 32 0x1bcbb94726e59cb187522e57cb28832861cc50814c8b8de2942085c88b91e48848a961cc2847103b9423187507b2f4238e707b122468379360de9ba3606f2c4a78a12561dc2c49b09b2f4a589708218c528b34bc4584649284b2861fc2d48b26226cb2a3631c329372a64748687307e18c7389112e23c46850a2a42806a8d94b37a5eca492f2943785e8f62045888f08522c488508624345c83e8a11ce22d150e20a11024bca52d4102479361cc468f2050ca98f6418851212cc9b898936284548a51ce8d828698a2a4ccae8792c655cba89b1524692b2540b54ccb156417a4348c858a4a2d43d9431164848f44c13b2da26d210ee5a4aa93346ca98b926e090a768d9334643885d23a2865891526a11b2c48f2b223495a1e1364c43c88f08f23509)))))))
(br 99
(br 92
(k 5 14 0x4444991526a204968bd1524bc4cc8a9092de43c4b87315a4791b09e10e5985d)
(br 60
(k 6 21 0xa514ca59591594442e87b12112148c8889526c54c732e212e8484a9322223888d17a1164383989523c25c912b49892d)
(br 89
(k 8 33 0xa50309562424d855aa2434850ab24446c710428d66484bc6720423642a861cc2948b12e24c46c1ed214441848886621a2ac8e9520852be47c8e95b28e50cc29912c22369194128a574a49310a2a369092d294aa8710a524c868970e6438548ba0351ec19d1103a0bc848c9254254979230989754452d29247c8693512d4945848b0a612aa599713a2c24c43a93512d52c9291d30224a3090946c26284b0625e494a4a662225cc5d26407f23a5154307a19cad87329a4bc6487126a18c3784b15226c4e8970ba2128fa4255443d3722a4644bd2515d28a52c8d92121c2944d89d1322444289707ca995a173444978a515252c0e68892f2b4a2897a664544bc8891525a1b44bc970992ac548c90fe10c4f13a07c35864a42125264439112424d84b49554d59)
(br 151
(k 6 22 0x2b49090d03a9362b44a90a4b452c9092d0ba455250931ac06f484929522444c84f0b62549b9152362b48f26215a888438569332f4630ad0c62f4971332d62949d0ad4242a54311b13a4847b)
(k 8 35 0xad12a51450c246b3a2a2144c9572121dcab09522c4b88f12d2863981cd1154c23691a4a14c2325449b95731e1f43b87f1168d8971192b422d0f2a6a5823c951744548d88692a5480f65951b21e57c4b88752c4a88b1ac22a569250a6998b285d21a224468c60c20c22144b85d2ae455112124980571d43891522d4321a07c4d8a6a4616c4e8350ad3243486f089204258208ee0f63387f0ad1743585689d21c3e89508965c4b84d89d0ee25c3785292a9981ec268972b4348850764b43387f1365344399706a12c3e8811cc2ac929432a42a4930ad24a13c438a522247a420a1a568491d24a52c9695728a2944452114345428643895174b584591e08d50c5592d2a631852a6624a6484c89e274494a90d624d59)))))
(br 100
(br 141
(k 8 27 0x15219c3e845844837484b708b0d64c4a988120c214910fe0fe5e8358912cc2744907f17446849485284434969210962345492a1814844e95311a2148c96523a514aa95116e56826d1924a5bc968a92b647c9b933286284a790d0ba2348e94515a424235311c42ac2ac6111d26c5e96911a54c8f09a8f61fc4686d16e0ac1449d1562a4b10b72420fe254ad1e40f23985b90a12c469174bc4c49a90d212296b38811420f4c08bd15a1845488524a16e3c87f2ea47499)
(k 8 39 0x4bc1f40af95a458b70fa1a42597b0f68999709a9088d12216e4c8458d61572dc4f85b8d60825696911a4e8790b71564d88126e54c918bd08b10a27ca89751225a4a99371325996b25e4354b0ce16e4b48b91d2564c4338bd25e204a988342444c8f12f2424985482042a4914948491d26a4c45250d2644bcad1354842b49789f23c1844d8f2099214548898792625bc1452121a4584c90651444c9092609e2645987e5ac22c5653728aa183c8a0a263383a8b64bc5844e96f2a64dc9890d45c2aea5a765b81ccb316e25e2dc4f1062b4a185d0ce1e42dc899265ea6624a588598fe13a26ca99812d61c4a597111a16e478ab9521742354314224425c9b96212259859902161166929322f50f047a6625c95))
(br 94
(br 60
(k 4 13 0x998399d22545884f0fe4248a87b10e52c87881)
(br 137
(k 5 14 0x8494525a23ca98a5aee43443892a2a4b87f12f16c2a8b7)
(br 135
(k 6 22 0x4aca1a2210a9b83d92e2da399332961369293522a16216259a32174a48568ba90e848398812962585488110e1cc428972924185a88715a2b8928398919028892614a24cb909323c544b7)
(br 141
(k 8 24 0x15224a4d4918258fe5886b06125415c732ae4dc2d52f22a244144a094f1524c43e96f0ee55c10854a5e16a3f84f2141fc7b04125e3a44a9372b421c4c95326e2b4978730b50d62ba962e63a44391e35628a3f92d2944bc9996e4d94301944159c2885703e0ccc88470870952943499109e204288632623f85a8ba12a748529064cc21ca58da2ce5549193525a4949914b1112d47304294d25a5045ca6e52caa9572464552f09b2c42b4398833021ac9284a94a26c4bc51067264454b124421c3996e5984388f0ae2b674856853d55254319812ae3a43b8e60b624a7493b25a5484496e294ab)
(k 7 30 0x97a22126968631063a42b51521a23c3a4a093516643454419c97282454869752e616c4f8312ceb096f0e9154465092622e4a98b996e22ec3937086a5e4945294315a3a54b0731512ea7490622a4a81cc8f26e1665ba5a998478e91fc2b4870832a211e1d24091f28648c9b84921a63c8b83f19c464311332cca588713e4443d8552c44b4ab)))))
(br 74
(k 1 0 0x0)
(br 151
(k 7 29 0x4384389a2649087926a2443b88f10218c9188a92e09724c172499414548489b24a2969085ca1a12e408991521732dc90881126598670b746d3309f15a1b8121274a492526a5744949926c468a91724ec8b85310e5b89728644cbd92312218c4089e12e5289084ca3627c8994324618c408a510e25c5996a13624cb1037a362b4ac84314a2c42d89f0c644ca19230ce24c7b)
(br 91
(br 135
(k 8 37 0x22caa9732da55cad94f14a4ccd38a92ba24c3caa262ca48a1afa26650c458750bab784391e2e42a2aca6e1629591f22e4ec29a594a4a965749288f26a4ac998934640e29a9371324ac999430f2b88ac8439521cd1d0872e28a8a8a5a14d29638a122a226a928278a92c4969095844945888f12630855c4f04f52c5887b2862b21cc931060ee2a45b13560ca1054815259afe15c3d93a2c23088729455c7309b29e9a89d93560420c4b01749aa862b44d91645c22d252324783989b1e41bf1cc8f24c47ca794b1dc1dd2b4843269b93b306234b08b310a46c16f2c2a1a42664ae92b2a6528b90792c511)
(br 88
(k 4 7 0x4c8b511e234a994b14d13254c79)
(br 141
(k 8 24 0x2a24c48c8a1222234c194f2c626c4184d8a51521dc468ad1512742944d88d132274ab3261744494f16a132b19830b3106a18a12a62a2604a294f2822de5153521229e989171ce39a964cc2ac10a4d8610ea47c8b9430fa21c548831cc2b4b31122845283289b10e11c558549120c2464b994129652852d732ae3b85486520c58c1cc772d413c11c9d0dc14aa0a220a5104438772b48b4842344c849452a9655c568aba664585084da964ec4f26e15a264468b9262a184d90e1b426d150a51ec7905289b1161cc4e87710e0cd2109a5acaa89908b14a41859a6e1744847911a39c67)
(br 136
(k 1 0 0x0)
(br 153
(br 69
(k 8 21 0x1444954b0713a48a8a6a62296bf84f94b10a1942084f14a8b8aa8e927429a388e9232495cb0b90d627638ac226e4c45d04d9d22aeb88c2296a08b984d8cb9251dc2a40f8475fc2893a20c259cb0c21e521125021a424755743464c8a8464988862aeb8a4245cb58c3a862c6928832ce5054705115a1e45a9172e61f415752c8a87310cb921a0ba4789311a30e548ab86621a41a262c244c9b8e90c24c8a594300fa961bcd38691364dc30941051294144a915a0de4c85d55c2749b90d28aa3843521534485171065980b69097d32260492919654149535211dc9b94b10607c98806a1a4b30c21dc448a916a908795fcb48b911a5056f)
(k 7 23 0x3a4274164710c248424ca916c4486b09b2643b9571215cc1d23b88e09e3787497217324c3b90a11a0aaa9a4d8992745c94315245d4b0ad1d22e80dd212cc1527490612526c8a87516f22a749171062cca29352845647488687748426d7f0ba1d2419172865a84992521a20ca088911a58cb988f28a26513))
(k 7 19 0xe2544ac94d12d03ba5a55a4a25a302a181dca528a5c54114144c989611571b52112d2ca454b59314640a94552551c484a68e92865a44691545c504b894526228a1dc3c8a513221c30a5a51cb5a3e0b0aea15c36a5a2b4209171d25c8ab8495192421e52d28a554a491f2622d45bd5104b5f4b184e9d29d84551316f4848c9310b9234aa9251329a88495724a50c5c5151d29b89d93509d4950d))))))
(k 7 26 0x25c8a89128613cb12c64249688d0b61ccac821e4b90d0ba1cc934440ea2b43288d8e2489090c6564a69571422d4498a51525580a8aaa1348ca364254b0c643c3490e2a4b58972b2204ab8932224589a93e4cc524a094b0ad4cc4cd6323e4ec45499a622944c45516a274a889b8a513e24ca994d28e50c8f92b2c64ed113a42c44cce923c2b44cc8793128a2c49d94b10e1149711e48c8d9431e40a54ed110973a513))))))))
(br 99
(br 132
(br 151
(k 8 20 0x2e4a38c104987914a9596e5fc5148a8b92be0969583314a14a4ac470b91bc2829596e5185185b25409512c4994513a2f4a1a565f82865ea565cc5f9150f218c478f62562c84c8bd324504ae9492560c6a185b0a35641e87351f25c12c4da2a0de3d9730764dc5f95a0312fe5289917f324b2896941306514d388145421c971265980c24795a4c45e82b0e217ea187b1662be29459926119204598a52e4146a894726e4fca293b1362b52b07b0bd24c4107b1432b43e8ae28664815c9b12e2b44796e2325949f9470ea564a294d17e998584a32422665ecb715a5642e945524bb)
(br 136
(k 8 36 0xe60ad2e69095312d60c4c8c4a82529712d25948a8b91224c450d3f2da0a52ba9093b0993162dcbf89328258d6719151d6112147459d550ee1432645e97e28e4d89f8b72ca5b4b59031165ec3d89b0a6644399932c6164bf97321e5bca389327627e2fd432ae0568a316e51d5d2948ea4254c4fd154ac5545f92128228d7509112a22c2e91d10f594aa8b3136073584a32ea438276af92d0934fc51a561dc5bcb092d27ea094d28e242478bf2f259c2749b16621d5904854d262a19032822ec59d552ea8d829415a3998b2e25e53b2f654d5d1bd073615412d2244a383d1471222797d0955b42b51d0ad554474ba96618518490a7e12b5642b54125c98a3e1462e643d432ee55c4ed4d28e4fc62d5923610e5f8972cea882565ec951cca68ad23610eb38bf2866f44d8479592da2b4958bf2241cd4114d47c2e4aa8b32f62651d17b4c537)
(br 141
(k 7 23 0x12228c449555d4952fe26cad93f2c6a08af9572b62aa9ba8a163176b383a9362ac9b8774c42ec58d330d62242e94d27656cbb95726e8c8535332624dc448871e42f498881276c08c909543c184baa3e2ce8e840c891763244d93104d95ac889d0ba305211671614c499)
(br 96
(k 7 19 0xb09462860b25f8b72e69593b2de4dc4ccad13121c58caca3e2c226250ca31435ac9d96359c28a4ad614841751d4a3143454ac88ab262828197d0a322c5988a93659c9d96526eab84e8ad1566489f92113a2dcb189b1322fc5bd2d26e4cc989655345d50f)
(k 8 32 0x2c2454c093f23a0e65d95618c4685b1ce08d08b295210348a548454d592a24cc9f8e726e43caa92a12a4483a95116150461c670b639ca312b12a8a95a17a3e8224488e72946b0bd2e42e42e56324c176909151c424c989511165dc9d9af26e43cb987b0bd2ec4a8e723c2b45c93a15a294559660ba8518612321bd4113a51cd287128a1dd212aa5642928f8bb1721a4af9552b29f937266568bd262a684c4968bd2ce43c9da864745993226c23eba99d11a274568990991c4b091929a12b1762ac3b89b16651c99825aae2568e94a1045d4c90e21740ba1043b8e61a414a3997629ab88ab13656a4228698855ca323aaa85ea2a5b8224a52aa26c242a195a59c2449689728e554a3121292b0856a2a2828c93121c4ac8a90f232474a893727659c4089126623a3c9311532557b13f08e946564a08b31ce5cd432925ac2f4a19492de57cb389b4cc28d3111e4eca690f5942ec5686910e2e4bf)))))
(br 142
(br 95
(k 7 25 0x25946143136494b193526656486946166888692647388d1521112644590a132544a48891a22345490e46424d410b922219c739252ec28cab08520e1f4c90a191625c519452662225c843a4a0c48395a24a58c9f92d22a2ac4d8d11761a4438b91154453108890e26d21)
(br 81
(br 193
(k 7 25 0xad292244548428870ea14a448811524c46892d0610ea2249892d1cc3e8c78d623d4311b58c4c44b23226c23496a0e39c2a48388926450c4652d2cc50c4ca3e28639c39a662de25ca89692b24648f84928a2b4989491a22a473852a060969993522a174b9)
(br 186
(k 7 27 0x5045054316e1d443856956664a282a525614ca9a70d15c4b68d3a6a2a291844a7e2ee55c5dd5f4ac2ad692b61528391f07509e06a8395712e5a4d289916e968a1a2a2a28684ad3f24a47c868b34441562b4a508946c3b9a90ad344258b3136444869354844cd19)
(k 8 23 0x172afab2171242c3a86264558a1854a660d4b6953246b185591612112328239ca550c929032aa568928872dc3122b54310a21c488994fc24288855a862452d33e12116e9f9114542b44387b0ea4ccb682fa8226c9a93146c8f82ac5f019ca950c428b721a47c9890e0fa4c4991212cc23cbb163132488485432be48c9995523e5689890d26c8c846d5f0d11562b5592825248ca4a12350c9293525a55498892936286b59195dc344529512825548c90d23e495111430ba2de40d1111b2dc5694522a55cb959c13530a2a47392159c9b1a2224958bb0892ac39c6895a1524987311b16e5c89091a4659515912d50c399192a226c4b54128a2145695324a48d07)))
(br 131
(k 1 0 0x0)
(br 86
(k 7 27 0x1162062c8468ab2144ca8608722d4908e54c9992b03387b50c6111b5541a89b11e1565b89723e49454828aa19232ea5289912247cbd9332ca54caa93724a59823c871cc1561bc3d9511521cc412ec0bea19112764ad5711b10e2865d8b72a64cc9589926e47c4b91124a554818911e48c84845c87707955c730564fc0f2468772a65c4a49252ec43d110792422a8a916526c8a8439662ad59)
(k 8 26 0x1b750d21087061494a9057c8932a4b4a287721a4d42e88f12690a3611e4889912130a6549695112212cb49192a655c1a85d2cc46cbb10322a0d45d91b6442a4438d12a65544c93712222d8313b13146cc915f2064cca99832e250d590b719257ca19710ba264439251e421c8d97215914726e4c92126c485831212ac5042ad5925a21a49455932555851214ac564909a22422dc9697111a464b29372d259c3389091626c8f90d12e45421cb922421c771632b2164428d12420e65c88d11625c3c91e15524a4390d13247cab95325623e2ae9bab22ce2653f5d4484bb07b2445646888911a4845d8b917511)))))
(br 92
(k 8 35 0xf249821a8192328a4b48c94d17e5249b1ec9f84926625e4786110d2568a8888e607944547071164a188b11125c4ad070932a44448a93f29a164a184728a1365f84448d28a8683aa9625c2092d0fa194739761225981314b48f9570de88888ab23d92328a4cc4ad0727e1768d9632940f626d1127e24cb194501a1223890e12610e598ba12b51483845232194a69852ca29488888aaa2a24c4889762a24c4c99114bc46488a8e21a8184d8a38960e649a2a29a43488ada2225c41f51521aac8244930752f4a290e39ca30b893658c3089707a4b42c8810e62cc5192b3040f29594d2765c421d1b0ba43445486a8e47c8c9631552224ac478930b221c1d459a2a2b24b8a925e96851a8a5b82fd11143135534488a1a222865293323e2fd592ce48c8da1e08716e294a687926e26d5927647c43d112364bc918438a317e8c8bd13514646cb192b29a4ecb88a50f247ca8a8a174ad)
(br 135
(k 7 27 0x969592324cc908c126a21cb2821d3b24258caa9110a64b49988f2b68d92326cb59430568b08850872b4a68930d12244a96550c488811614dcb494b0af963316564b79471124dc8d8c5b065a54314747c50d4d4444b44792129a34e8fa324cc2548d94b264584c88a90fa3445b981266594a18ad111565554ec534ac8bd2aa594a996b28e4fce8937266624408992964b549246529671552fc8a925)
(br 138
(k 8 33 0x2321825997320e2344992267c17a264889751265cc912ae41d710a34ac2acbb0ee4845f88905e92b286988991025245f92111621c7d05e9194c4ab9072864bc959112ea564a49211122fd7704c4912ac389072ea4ac9796d1324448c9491022144492117e688b704883050d51c428b710e60c4a91126e54c9090325e61c8d8310b74ac4985e8a5a1a5d83a95f2ad310888c125e21c7389316e46c5da625988d828c288ab1ce22cae8654c4348932449588d17e21c909490ea55c839892ea58488898911254ac8816444492326c548ad)
(br 81
(br 86
(k 6 30 0x624b592f18d50491a422c6bc8a0ab22c6b08bb12f2b2b394a25ea38bd20e4cc48551166304389551222a4b8a8a23e958599364d488919)
(br 152
(k 8 27 0xb190a5e8ab182274528750b1a224a93514b264b88b3827a8e47cbf84caaa4ac51da912b544294bb1160915bc2f4bb49424cb712530457cb8a3609950ca087d2fe1cca888b0bd1769292b0752ba6091b104534a592e9689685eaaa132b89591a21844b8732964bc9a90e1765c50d0ac873256584a52e23049aa4213225648848976304c9848b3e4bc2b12103a94d2be2dc42936274398d12962442650d099684aca4a504b891904dace8d886a8629a958b3851d252ca57cbd3062dc8c959256485634cc304584a09a9494a192f23e1763051b09b27439cb30bd1dc26d8d15f2fc12292aaa26615860a56a284b88891928eaf8bb23e2ca958aca662649090d4fc3445d88d1252942ec4da2224a2f499182122b88b089b4342224ca8e4848f8aaa5681826417a5f97b16e21c5592151d2511a304af94516752c4852f23e4fca185352d4ad49)
(k 6 33 0x9595512223d2d2962828f93f2ba40c8d833a42112a184396641ca51252aca497103094a144548050365942e8ab2c220459976256468bf0bd0ce484494b70f22244691b10e2449b091274388c15149a90d2324444c875)))
(br 95
(k 6 28 0x4c533264688892824d80989664da4a64971246224b184da0625cc112a4bc8c9210754441d48711a164958bb15211a8385497a50c9f8ad)
(br 152
(k 8 24 0x9f95646c21a2549791113221a43ac22c2a389697613a8c9662aa46c3593f0a65e855a561dc2444c8fa3443c92116e12a2be0f63249501e4dc1d851126558a58a623c324672de0c9554468d12c64652f0852dc4948ca6611b3247925624a2ad2110e0a6242324b32462445e88d1562224aa8e16e25446cc92ec9b0489494b416696a8e2ec62cd0963254af93f1254cc12a52d5546c46c3c95123258ca293f16e9785d88f25e4281884d9432ed2112d1614852b13325a4fc8f91b1a24ac55887264a5)
(br 157
(br 82
(k 8 25 0x4a9074444496309b23c2ac9910a1765b8c288397a2a4ae94334e564c09651123454d16725a8d84bd11286504c29912ea56481aa225a46d452924fc122ac951282998598a8a364ccad068a4a525470b18e60ce4992f2b610a4d86b11e21c59896a8e8c8318b347c2ba96959302504a988924a206a18968d62145694527e2dc8f9492329585d8b714314307b184ab0de0ec289590f219c5649707921c22d6113651c3493f2b43587d0bb214156568a396e4482dc60c5b957126254ab50c8fa560a194d31619ca58b32b43789323247c4746c1cc5984723d21)
(k 7 26 0xbd122978968a48b3232166968d6574c906b19c2157109362c1ac8ca1a25eaa88da6a24a3a89b88ca5e4349a94d132a8858c8692d4bc5589911aac82ae8690730a4645e8d6888429112b21d4ad9352aa43483886a66264535032543245d8c112a3c947159222568968889632ae5bc954ac16e0d4c90b6061324ab096344494a906496eb18329352ec1ccad12a2ae95a4223651c9690e4d93f))
(k 7 30 0x1762c618c306b195b12647c790ab4ac2dc4f0b3206a383ca460e64385691e9083ca661acaa8908bb2aa4bcb0a5a17640897a0e0ab10e5686b2f62f45488125e5549694b2ca8d823d2d15a5748d922528c15142e93521a46488895))))))))))
(br 93
(br 92
(br 88
(k 7 23 0x2329a91706311e53c518a789f25e7487495a116a19350ab4dc51c1dce925e5b44ad750ab4d4c094115f464510ad45d150ba3320ee45c56a3a464a508ba864749d92b27e25c3b94f0ba504ba88a9d25443a53129aa288a8a34347383a54523a45cbc88a8550fe23c6895f26e475590e90c60c42ead225e8984311607b4552b14144453d192e24eca894d14a838988bb91726e8a93508d23c1945d2c641c45ca527639d1b)
(br 116
(k 6 23 0x13b1591425d4b69912224d44d5552c64fc36a3a5244cd150f650c5849f14f4bc26c4f93f1565853109895650c97a262668388893b2944d547)
(br 141
(k 5 16 0x2be15f4dd032664ecb38a522e58c208b34bc838bb9460a6558e7)
(br 81
(k 7 24 0x2e90d0920815dca88a525e50486a2223c998ad29626c318af89f97e53c9989b11e16ca5a0e1021b9830afa5e4449701f0ee23c2f9352620dcb783baae14a4b83f09740c9f04fd7113658ca094b11e888b313e18c9996718250d0909688e4c4ab06093123250d2d5342443b92b0ca1f45692f20e0c6528a1136a38e7)
(br 82
(k 5 14 0x1071e4898ab20643c8b9672b2114524ad07b464988a9)
(br 115
(k 1 0 0x0)
(br 95
(k 7 30 0x1944748391526e0e23f95a16c308690de1b445c811075ac4549f29a2129783288d26a1d43695116427d2d1074643b8a189f444234474889150b65692d2ce4d43086d5543041b48b4c42b48884713b41c9704f92d304235110fe2c6498810ca3c84453126c4cc8aa1a20e45c3086d21a26c988971025a88a8751f4514a9)
(br 25
(k 7 22 0x11723c2b51921a4c445455c930fe282a284ec93474a493721a838478a125a2046f03aa5aa688a98212e51c6091742415425d1544424d6f11d25e5c49d9372a2152968d112f3043053512f4c4a6896a2211e8685688225a2a45a8c115a2eab212e1e50313343c26c8a8a1226a58969112ac4445f)
(k 8 25 0x2a48aa5e25e4ac8e87d23214c4d93e0ba8984d89e2124354d11311c13c2b45d13643c4b89f24c2865688208f13713c8b89f4bc318412963b8ba88f10d26c454ad12e2cc27cb54440f2888b51662a41b8a10b0a222e84712e13e608434889362781e48d08255d1711146424c8995a38857c8d22e2924f92b276544a683c8ea11324d2d0e22b4514410ca13316c8684712e4dca596a16529a5d5511824fc568792da5242294f26e1948b88d2962e896a2209708e49a3a83811825a47827a2a89a0e40c5986321e52c26cc114b1364f852d0710444c370318f22f84f8931bc0fe3c84549344ca695ab3808f4449f12225ca78310a65142280da4da2a3888a9423c8b31522221424ec8b897235131110a94b45d0ca11e524b519b4d44bc4b49783aa2a26c2984127c5986530422a97a1a2660f28a93b29a444ad5641fcab896a221cc379170ee2b4ab)))))))))
(br 132
(br 141
(k 8 22 0x2dc8c8ab13f1732ce8ca425a487837abe16e2e85baa61364a84fd215dc2dd43099a428b828d314544cd1d0d3a9a544c89532c253ca295f1225953b1ce0ee59c5d5712629b8242a7ada584a68a328a61c8a95f2ca4c54106f09313614c59941386338a799916a1cc5359b4dc67cd09b72ca58c9094d2bebb8bb9371dc59ccc85e96ec385ba7e2c653d174bc2829b8e70de2dd550988508b193623452a425b8b9a5e1064a8aaaea1fc8b8a693128a554dba6e25e5985b8832425185193b59c2e23b93717c5dd5f2ca39d4b)
(br 136
(k 7 18 0x2a62a61cd5528611cac8a391e53444ca58a32dc2dc47a622fc50cb0a420e616e5681cd97254478bf2ac2f48a9552eebe8488a52a68e8409434bc11e2956119c2942564bcb511e4a88d12225e2cc4d8a592f254a894d16a4acc297a2b411d1d081156164bf12f30537)
(br 151
(k 7 20 0x2fc5087d11a2b44a87b16e6542ca0d85d26e26c5089b93e478489461365a8568812942f69b88f28665415a9b88f4548b847a6658c730b3a262dc9d94d2ee142305170a1584284bcaba226598528b18e620647a621822be5ea5a08257c3ba4216e2844d8b30a24ecc905197e52c2b8b311e5cd43056b1a9b89b8c5ae650d2b05ba7618c9994b17a4dc8ba9222a4ac3293751d45)
(k 8 31 0xba2840ae4842d48f17a4cc60a9a44cb70b098225c9b87716a294ab0ab06326c651215ac23c2dc7316a294a312a147534a895d1334ec9f96b0ca292a288ca6e15689899a2a4ac8e95a0fa44c8108511a5fc5187916a2543e8931565f9550308a123c3e8910fe53c9f94114559c278b32624b4514c108f28c1412b4c597729e1542f91d26267cc395927e2f48a96e44c4888f2ac2845587d51c5849f04598325a64c3c8bd2aa19cc39332b251c9f90f2dc8b89f4ac45c9897727e4b4b38910caa584ad5925a28d5309f2042b4558810e652c8792a0ad1e4479614dc2425689515628c2a97e39d43))))
(br 137
(br 138
(k 8 23 0x28a23c25a2b8970da22cab20e1a45a85990d13323a4d49891e124558bf09525cb10ce11e5b8558c10ce2cc838ad16a1a45b8ea27e24a608a1a624b49a92b08f4bc5b97a0ab14248898a1a4680bd5848f28a165411422345a90d15640811e749622143a4a91422345a90d0d22dd690548952445894726217a428589d22b44686720e2dc5aa320ea5945a8b112e2dc5145107524a868a783125a5e8a796116a4ad07045a8a748748a991e8c9360fa0623297b0ba62c558b51254352115328a12d54caa99b2fe5c43f91911a47490a822c29a892a1a4ac989330bd4bc20c8f0e92825a44191941c41c479332621bc4692f286304cfabe1064344347515757c3048f19c73)
(br 144
(k 8 27 0xa18e909db225045ba225eca394a276868a1ab2047294408b749422d810c110a5ed3104094a61496a3a05112e4d9830ee1ec518ad2c669caf892af64fc5ece92861425585d0ab53d4513113b4948f0a529e0ce408d202a4b72be4445996f06c304b117e11c2c42d12625d3b11a1dc0ca7494a53c2345297f362674369112ea2888690a254434751f4102528a91425d46088f12a2ad1726a276444514e922e204558a7a865a852d173262ba282a28a1a765849692b11d2055711720c504a7ae616d6bccd8509564c49a8de29e52c49496a2e1fc888e92624ac2fac60ee4d48b89a982b78b08ce0ee2ae33abe0de2c28b91d26266cbb9350b628a4c49a94158cb79730ee478338ad16e998928515574ec9887743473)
(k 8 22 0x262869352c25a4569592be5bc0fa515511510ea2a43e8b797aaf8478d2262528a5a6a2ceb4847ab22b29d8b09351cd250c12ae8b8b090d3325a4c795d26a4fc8b8a54bc565070a30b6aa24793126a8c82c51926230440a8212212217a2cd6f08e25c1f47b0de2848f16a09b07528ccb892aca4d44a9672f4378a916a2855304183d92e2cc4d8932625e8750a20e63794a0735844fca519c54d1708f09b25cc10928bd12e26c9791e1142a93508f1d41dc3f0a11023d94317e304106479661bcc90379872e60bcb394b54c4b96e0a141c2849b16a07d24c3989b0de564a30bd294a18b88a245c6485e88f189544508512dc1f44b89109b204c11252c298a8a0b223c25cc11064c4b38a108f12a8b9430a52dc5a8bf2ad2d)))
(br 154
(k 8 34 0x98906608ca1cc3a81597a3422b8598e22329d86d12f2844689312522a4f92243c96921266524ba8b52ae534103435252ca5149592d1330f28d92113e05aa684796a292978a68bf15c1e49d8e62549b046c398a33047f11e4cc869752b24ec9694924219c5fa86117244608972762c44795729a124328f61622548119b262748b28b51d250c979170f64545e9252b41ce60ca3091564478469361464f8c91514ec284e917e4845aa3a0b50f223d1b11b43434898992262ac85aa8a3446094f15a15a3a4a28d11922c45aa3a0b126c3c87b06523c2f8d115a20ca18e92ca1753b01a8c913b13b494a11820ccb085a8ad5349b2864bc2e8e91cc8b8bd2dc11723256449a6228d6712e55c5692d08d9222b4ac8972768e848a0612ec1896aea262a587329a3a45b87717e484ab)
(br 142
(br 116
(k 6 20 0x8d94f2ee55c9f97315a2aa2b2d0a6e21e889070b750c8c8494b15044dd490a515a464a99111022dc878b12c64fca4a762e25589b93e1461dd2109b4541b531)
(k 8 27 0x368b70ca514868d12be50c3e86319212d266282a28c1a364c4a514223c8685296e3445484d87e518284a545c222529564ec0a54ec9f89f12e45ca3959292a783b956344166a795a08346ca095f0b72ac15a5bb222d4408671a228c4fa862ae4d8a2a1a29e99888a5a07d15a57d434ac46d3111b2ae4c4349431562b48f4842360a25188d2ea25c9293b0ca3e8b30a134446cc926e1543488f1564445a8ad1743445645289f1ce24aa39464449d92214229412e23d2d29e51c7398311a2dc4f92528c8693b41c2945048ba4a14a888b522a5c42a25b9732426c4b899d2222d438a3613e3183f145242454ad08da4a0c655c5496a53c5291515a27c9b18328c194a18549222d45286722e2865693703f1771dcab9430ba1f48b8a546c24abe10d24a4dd1b41c20e479370d219c5a90d15a21a41c8190f29e2625191526c2489094a2888d9032acb10b124a27e838a31562b4bf))
(br 82
(br 135
(k 5 19 0x2b2888852c24642c255c9687d2dc8c8b34844094b1373a42c4908be0dea38e712e9d890a922764a925)
(br 81
(k 7 21 0xc614b4854d2ca61cb495517a54c484318e92860e69883e89710a204319651524d883494544318790654844a828a6228a5489111b0852d032a8a124a79874ac1848d8910bd19446818c7d106408b3b4e29e28a82306535590a295362c1023783c92e55439d5307710251d2d20e4d83295a0de248b308120ca189093e06549559256af898828a9e524a392f256564a98ea17a29a90a3223688850d4508e3a48c9111024c4ab)
(br 152
(k 7 27 0xa6ada4b49294f28a4fc9589728e908bd05954c54d4914b256a199d0b7584a088da222324441cd5f0ee40ca38974bc1e41e4bd4dc4dd5904b4b71e490aba22239c9508312a1444b9412b24444884f2ac0b23288d8e6484559d21d246c5a89529a574b1)
(k 8 28 0x4db2a5443189f2d2928732561211d29295d534534ac9610e69b83b8a215a9f8c68e946c4bca39872aa2be9f88312e41c9b92b09f18ca79652d2d587497a16e46c9b90718441c2091b504704194730b746c4184f30e5f43b9472564dcb4a2e242524485172560e6495590b75d448895a8209eb0a5a16e46c8d0b18824fc8b92b12e564488732d22349b92d0a113cab51416e3a53323653cd89812825845593f26ea989523244446c8b83c8a6933142909431430731069292b27e505451432aa298b12dc2365baa616e06f4948ca424aca194b55c2ae8da0616ea3859d1b27e54c4d9021024b8a291b41c2dc3d84720e52ca99d218546c7494b4dc22c4947d2b25a49b88da220cc498810f61024b9412a65844885b86f284208b34b42c68392a14215a2845485f12e194468732dcac837a065541994b26e0f69695639d3b))))
(br 77
(br 152
(k 8 25 0xe6444b752c3f85b88d1264acb08ee19c4a8e712e51c23448895146ac9032ce085304bf0765ac1469287919453cb11250b71cd211251374549087716e978399d228e24a575372ee24a4459112559c2c49098225cb092f2ca0de518e923c2dc5188d2c62c4608a5a76534a297114b0b74ccbd13359459cac92f4dc1429288f16e5c56912f2c65a897a3225420d11434083534b70ce4ec3185b85a2f42dd2f0fe0ea4351106d5944a83287921420c1946f28c4348f13716719cb1abe0b7906484bfa964bc2785f2662544787f0ce1bc4995f26e3985345e89e2d44a94b2a62b8589d239d1b)
(k 8 26 0x12e1254dc51c969024443c88d3042fc8515a10a5b84b8b75542dc4681b28e25d210b72842dc3c8b117e5a88d9d20a490257488a5e1d25b8791624844691e1d2595450b714b25c53c29aa2ae65f45483296a6ad210b1aae888204791d45cd471252369b8378a3a6e2926488319c5256514912f445550791628c88512a097194bf43423c444929c108b5244798b35e4ac8c8bd2dc2dc929d219525e5b85b0de56425ebbae613312146cb72c6cb85b8862450d08789e9b8951cc2fc5a8732ba534ac92f28a554bf94125a16e8d88d92a4dc959111d2838e74ec8a89f))
(k 7 30 0x58828a5898222e3c9592ca1d50d10a12e5193703784b1265443c86d0fa588479463284cc9f3441668b8e639c2662c52522a20cbb93f1dc4bd2b23213e24a51a5a0bd4bca58851262b892897065232479560a128c9510d10d304454ab07723c3992d2328883b8588de28c1629b91e3441bc9b9562ce8c8a78a311c28d4b1ce8d84791b26e444929d29888124487921))))))))
(br 115
(k 1 0 0x0)
(br 95
(br 85
(k 7 25 0xa4851c9aa9615a9f8a7a2220c2ba2a2142745696e25a8b84fa9a4348c88aa6e26e21d091554ec1dc9ba5617216e9f88312a28d310286b79724c4c08b108888b2e451a2a3253f4740562dc6085b07a184548834fd21022d1d26a4c4368851524ac51a862626094d2fe818990ad13e9289b)
(br 92
(br 81
(k 7 23 0x12623a256a19332462a48c89b25e1eca590d41c474305352de444a18551521d48a93e266aa82388aa86444849872b441c97967222204a785127e1d44d91365c1f88a83a97abb85689f1122043588b0a20fc8e86f0ea1b824c7515a29e4f8ee17a2a547027c458ea8a92f11125ca683d89f0ee5144b94d5bc1131d48b52c45547136109144869122aa4e88a952474b702f92e59c6082313650d03)
(k 8 33 0x15a609511a25c49d92b22ea191925a434988690de13c2751116a204266504aca8671c9b91108740c4dd9f27c10ea191332e22abb93b2be59c27d1709693150c8b9472764cd371332764d45a84b2ee58c879431152b42dd832bebfa961115856b08d0ad21c7b16f34e65c5ad370de07c5b93b2261fc9f84f0ac1352b5432621545b92b09e45cb10ad1dc1c44e8ad2321d495923534308304b72d61f48c91d2265548688aa224b8969131154cc27c752a20ea8c89693a4445a90d41c1d413a888b394911d5e5032b44449f20e45c968232b395a99814cad43c5448792f0fc1c54d1351334547b0898892b46109e22a4448794d12d4d45346109f13a5447521225a9796e16e22211640cad21c8b90725a15a53d3313b13c40c5d1152224b49d8f60ea5a8849031844ea864988191511a2d4869192a421e48c35915444b189ba06226b58889031550da87ac213e978879032664bc308ea22286881a3a41c9b))
(br 77
(k 8 20 0x928b512e40c9583253122251c8c82ba1e45426632a5a13e2564b4a3a2243ca6a1221246497ad62de162889451528ea6e26e1664dc5325e1829981fcc14244cd130f64089691922a1fc5147d26e47507081a8a102838b516e0ec3395558c1944c812c811524b8b723a51816a90903304aa90721e4b4848930ea162598a910a2660ea4b884a1e09e4996e26643c1f9470932dc549074ac40ca327418c19d631921fc4385b8970872c44c8998b728c2647b0972f43247f494c489d8909154948c92310e4dd75133146a68998a34bc4c459cc940c1e48192f2d615c9f0b4a664555509f44432a54c5b9c51022a4a29592924443da4a2345aa3a0c2444ac95141d0d)
(br 132
(k 8 25 0xb50b54dc9092b11a3242d48a88529613e9890322648495845906132b088d44416a9b97a28e21d2f0c11541668887711a5687b08712627c40a8a25609f2224e98215c3052f0b51543c84e9122548e8770fe554328ad07f0ee4444585113a32425c9f22e204a692613e46840c952645e82b56120c4447b1a419c5e94628a22e44c888770be2ccae8b2855126878992741a42d09710a1b45e8772d41668787608d16a16c2f8772744913f4bc62c999651321b45eac21840b5192278392754b08528c8a8870f620cb7)
(k 8 25 0x4ac4c886a3a2b43b94d12a21a9988e89988122aa283ea424b82a44c89321c8e8ad1fc8781164c8ad2aa165111623444293528a162a49192822829192526643537022cb72e2234484c14348391112a58456a960971122344f8432c68e9071821eca590d266a984b864a1a1152644ba3a1324a89f4c45dc61ca91622d45695340c22a54499152184b88812325248194d20e4444544753f28641c5b95926253499aa623a908838194832f4a6a8a51852c999532dc598909461463f899a564d42cd192c24bc839110a316e3252d08b2b49d)))))
(br 89
(br 96
(br 132
(k 7 27 0x29e2ba22aa59654c49988a8d65649d8b0a9253450d45048a229696f13329229696aae1434cd8522e47c13e428b5156908a784b93689827855882082489060a651c90a7e12e40c8898529247c4c8bd14753c9088119409ea38ab12d21d730a346c5945c96d23e52c4fd212668781052122e53c26426c9744c9891b11324297833131594c909125e156a08bd27e2828a851a6617ab990f26e324ad)
(k 8 27 0xb1051c6f03e4dc670ae25ca58b70664b4206929925144847326c4c43a87b0de2043e8b72fe614418d609151c23cc92965cc4b85d0ea20c8b1313a42447f09b9221d24bc909ab2fe54c3a88322e9d9112068d8b89472369f829e26c9125c11c3788351c398b723651827e4dc3e95925e50c868ab08329e22caf9371561fc8894351d1523e45c928a1afe27e9684fa421840ca4891111e1851b4c4c297321c29e90a1e075584a782dc750fa8a90f09f1ac2d49b0b89223288aa1a0ea7485b8a7a8e9797211e21cad0488c93363380ae26515276d395f2ee0c94cd0d0a34848f92f1724b825c9b15628c8a93f1725b91713310422c2d48f136a3810d194af94622c368552c45685717a2844c88f18518448425a9626c558731725a4871472ae2f4a98a594622a1f4488b94fc4850d1fc2dd110b722a1d42088f0fe5fc5188727e20cc28b54b513))
(br 100
(k 8 19 0x1310b74bc3f89790a2628c822c6b55c1fc5ba4216e5881fc869361365891e296a1819c7d13b2364848b0e60ce2dc852b225c818994742c49d95a2360969892a0ad162255332962044850d0ad08255d4507d4b422c4348f15a2ac2ad6f24621a9793604d92e4788b296434a387b2442c22544996728e4bcaf8ad4cc2f96f1224b54312554d1302f14f23a48a7e092a3665c9b11913647a1e11b10355c950b093146d2112e0428d6a593f11e4642a8ad2dc25c4588111e8983592205ea8ab497f4bd09)
(br 92
(br 140
(k 5 14 0x25a474b889109144428c8689f292594548975d4444a6a8e15428c4fa6a14646cb514b4bc28d15)
(br 77
(k 6 16 0x10f07f23c108350e622c9995711b2c41fc7b1150f65343a90f1164cc6b0bd14a5194911b12e7482948b03d2744b83994224c4f96e0974b422d3311152d13)
(k 8 28 0x11b2b23a410f475370aa544ad9231772a28d88ea92b98a0a9623a998889465344cd5525e2a216252ca69552ce8d92f2929d91f11544c47446ca592f08890eac957266b986b14622289a5a23a122328e95140b711e06c875cd0911523a8685888727c988818968822c45189bab252427d350915141789ba2e11e998a1a4616e4bc589151465fd1b09f1331d4228a51469888a92e0814544257125a1cc6511525a46c91a1e0a34548492d0fe2a44cc5192225c47a26b0823a5189129210c9a81793561ca390e15c3684396a2a446d4b1260ae4f89d2ae4dc2762c4508a52924d45a90e27c27c9d1522762184f8ae10e49821d1b52c28c6f11355c41051a364bc2b89d22655c732662364cc4991d2dc4bd170a325e2125b92e16a23a748b122a564a693326a8788885710e10ea389789b922274ab9310da8d843a9a0867491726622a5b88da1e12227c5b90f23a24d0914d4f)))
(k 8 27 0x11b4947484dc7f04f22219c2597f07b1fc429222228688887f51c51cb509128c0d2528ca25e4644fd470a53a43291e9889ba661465682b4a294a5543e84451b27e5c48c819d1b4dc910915dcae8b7a962369992d28e9d82185291e878818296aa9852e64643290e2b51b11b19c2f84b5552e220c329191fc21d0f1364cc7304a89b4eca78a355c43d1709b131154ab91125a2329991721e4f843d3b2321b45593521a45496852a625b8aa8969511114fc86a62614b991910627c328ad21e4b84381a49704baae48936222209190ca141454ad22e16e23c86a8e8985683591f40c4dc27c8f4bc2047b09ba2a4c8a9823a5e51898a7613e96897a3226e999170a2a5e5244084da624b49992e12e28cb70870a692a88a1e0412ea28d4d13b5948b9150ad504105450ad644998308a34bc5b86b46d09))))
(br 92
(br 135
(k 7 23 0xab8a39d22c49f8acaaa474c1a2a56c4381168aab22a47489d50c528a18e92929b874a3e46c5652b1150ca46ca596114a8888eaa2236a6822d4b16f2c4748a94ec53488961093524368a51a2304998a94b44ed190a1a9a46509)
(br 141
(k 6 18 0x2764bc732b49690d52ca793114254c5193314f2624b49b83aa6641c27936146274a28ab15522c8392622a5888a9521112764d4988a959c5bcb10da27699843a2e1cd1d)
(br 81
(k 7 24 0x43a5a133274229132a20f639879136224b190906122c1ccbd12d55c184a51d42588992d0bda5aaa93f1494244496528aa5821d1d11c0ac238bd35e61c4b43d1264f82d9522122746f09992d4c4a08258c22ea888711624345088915621c21d1d1524b83b8a10b60bd8b6cd87325e1dca590e10e498890470de4f809e448ea5584392e1566883aa1a2a42562d8471362824b8ab2f515)
(k 8 25 0x32625645456ab2474b085d3022f42751315230e7485489f52c27c5884e94b1528b8ad2e21154cc9b9171c44553511d344a085690e22a4dc7494b26227452a7e4349d8a5aa247c4ec8ea325342b5110a4a9627c26d1511e10e4e8331262868984fa3a25654a5a2265242aa44c9ba964547513f1ac9591d06b27c52c999111264544f4248b09984da963a48b07a184478a130422a8e9612b224c179473222965697b1353a41882353f2deb286d11d22444d571524ac869561191d245c45d1507b2849788eaa2275331333044ed311332625c42e94f1124bc8f9194fc2b48709f4344ad1129a28a14a4588723a8488483ca2a1944394b2f44545e93b25e21c2c43895a4d889856a2a1527495626a2324ad1729a27c29412c65152ac9150652625e82c9562224394b4b497))))
(br 104
(k 8 30 0x44c55ac6554ab94713e2b43a92102ae51932398b12425f48b86d20e10c9287547427851d4b2aa4585b0d20b794652d532c21acab96728e13c5892f2420ec9b039a969d8ab845a969b85702ba4215a8e8b793132660cad83b0664b42184f2ae4dcb388923a4d8b7aa623a9985d0a5136588a884689b23a4853117a51898811a5194a4b51d31a554b88ad26a4542d86d182174ab07d1462149325e8d82a45188890623a8d8572a64cca52ca574368c10f24d44284ca2a4dd3f05852126a594aaa76296a789f1324cc55ca996b18220ca196124a52c328a5152ac85d08b2c50f03c851a3a4dc978ad10a1d51b2c224c2b9212b243c898ce23a2a420ca50da13c1683b27612c328591152b44750f0f23044fc6710a26c8703a89b95a24c5e8651cc8a9672864fc418a90b994923e4fc928ad13e20c8b2621bc8b94a14a588c111b2145585d25e21c8f)
(br 100
(br 85
(k 6 20 0x4d8e60ac368a91321745685555c5088308250c0b2899972ce47c5084d0ba5544244b8d617c41a9623c2d88da622428e93f)
(br 47
(k 5 15 0x11324c54897a1211b24c3e91a0240f85ea9623652c4b0a60ca4181949b184425430979263d877)
(k 8 30 0x9084ccc12a262c369652aa504989191f4514710ee2b416955c9723c1f4b0a5a2329f95302b48f4cca586d0ae0e64e93f08f1a44acc14244ec1f47543c0ad22d1310d2124c49785d0d662c2596f5fc9b9530c21dc5107d24a232569410de1ec9f9520e21f49a942276266a193524a1949b907474226434568851421f4878e64c89f8732964182b48b13a2a51b145113494b110d18210a46c8b26223624c1255f4a28e60e6868612a61c44985b2c2424478650ce46c242929750aa24c2d4cc58460d57282266329752e6474cd8970de0e68d93710645813d1b12e1da7609e09e242304988932de1e49d25e5753b4b42ea5253b266878508ee23a2369287d2ba4b44290d2641e49886b06b2344c8a107a2144490729e4bc7512f27c9b0296928d644c3a8310732249a82263e9822252d11310446d192aa12e44d0d26c4f85d0611e4104ad13319c5493f10643cbd)))
(br 142
(k 1 0 0x0)
(br 135
(k 4 8 0x26d4b14f484398e908729458893)
(br 86
(k 4 13 0x55c9708e4dc2d86723652c9f83895617474879)
(br 96
(k 8 33 0x9b04497a39a26214378b10832642491122a2345083b12b13ca39210ce15c868454434512562651322c4353f0670a24d48892d1320974b52b2742624b8b212e4785183e93a3a93712117152c9f1471360898caa396320c9b92b4ec25c25c419464389882697a41c4292146c16344d4b27e1364b8552622848d95608328c3a82d092564468a12421b42789993e5ac46c8b27e13e5149d09b15c9b89ba5e22628d4704f23c1cca58972ac04e518690e22345089910a4dc4e88f08a13c3688b21d09)
(k 7 30 0x998e6131514e909e2962d849a1219c25d3715726e9788994b0ec248849560ea43829a9593358c838e92ce51c97847c3e8410ca5f5312664d4a198522a59c9794720e53d4b06158427d5712b1245487110e0fa53c9a91525e4cca3a260959311f44284c47910e1c49a89b20c4f8e60c23a49a8ca1254528c0e2559374fc1255449aa264c50d1331d24fc8f09b016a1f43d8431849b0d2294158674c43685190a2a44985d11e14a3c93f20d1b))))))))))))))
(br 129
(br 95
(br 96
(br 115
(k 1 0 0x0)
(br 137
(k 5 23 0x4d42b94f0ce1dc8a9632226aca09272aa56c4b92f21e4acc184326654cab8bb)
(br 154
(k 7 28 0x2ed27156454c08b91065d4bf9712c2869392865043a893a9e57cad82ecb95642e54b1314ac25c8b09b48460d0f0439a726c8681baae54ca18b91764cc95a7630643c9094927a504b095b2964cc9792b2a650d6b054d310a719c4f84ea4e2cc9793613639853afe2fea58a31721365595b2560ab49d6b27245523)
(k 8 28 0xda11a2ac9e9412d29d8c71a62d634ca794127a31d233064dcb792f2b61320c90fa54d3b2566744ca4a234518909762142c4b513e2ae1acab12f24a5542a8451231a4a78572e22141f49911a28c484bb05510a28d4d0b510a4f84ed2f54ca88a58bb4442d55f13b2ad0d08525e242438bb16a15cb31390e65fcb899516a26e8895513a1624688884fa1a4388686525e6482646493348cc704e96a9092b1112aa4343688d2ac15c37976988998979328a93622a2ae558b50ea4cc9396b12e1f448c8711522c4450721e09f4450d02349f4549e9110754e456a5e0814bc5684688b444b392714e28c4d89720e43c3e8652ec444444ab12e4bc5a9334ecb90bb1111412225a85aa562e42296524e4f98505da628a8a6aaa08321d3b0158832429d8909315ac518bb22a55893890a822569795932509))))
(br 131
(br 132
(k 7 23 0x4294524c4e895063abe515432966749b91322a1761265c89594626c4546b13a292a28a19792925fc64ac297852488a762ec8a8c90fa28c4a9432de52c4c8c713ab389da6613b5845394115a5aca593f146524cc97d13b514b78c722a4cd5513b2a286838897aa244451a4e1761021c49f14e4cc429131322744750d24e25649c86946678868c72c222caf945126a68e7)
(br 142
(k 8 30 0x17522a2e25454535a1e4545491154444ed533325681d5412d4688679522043e845823aa6518a28d62a633c3eade125514b10b910e5ac408b12ca1d48a92f1ce15c2e4650b63383988120c5145cd4310657ca499d4ac0cf25ea188d11628a28c408ce2b42c53b33229c4b831ace5c8e7067972b786b2ec2045193612725e4ac9d8e65a4ca85aa22102b78572b2345550358591cc5144d8ca2823e9112142b4c909f26428c5d8830751324998e1922642c44c88910227c2a87526c678930e62a42a48890a1625d84c96a08a5183a8a32e50d)
(k 8 27 0x515252a23e98b2aa26e1046896d153554ad9331554ac44d8b15559c1f46515aa08c72e214507118e4dd592a221c5a97b13e5355558449c2649b3225c4a896f09b5049596118e4dd49113164584b90bc97224aaa9712a253493a720c91522743a88317633c4f8a349421d27145544638d643c4bc24a4da76504a68ad0ad21e5bca59371cc1f4cf12f1646393907d2e45556707d45433c26c8749c2e49f44449c4e4a88992de28ca984ea4e132a493610ed5893b3258c445410bc936a28b908e1652305ca4e4ec5444593344ca295321e534a48e750c1625442044949190f16a58a762728884e92627c9b06b5ac5c892a961725d85d12328c8aa1a0d64acb18cf15a5b42391328621ca289f06b49c2c84f9724e53d)))
(br 136
(br 132
(k 7 23 0x13e156a193f226504256afa426a462d3710649c2824dcbaa569d81f52b1bca684f8b92ec2d44e85917a234ad8552fa2ecb697526e27c9094d6345357112b4c45c48708513d2d51d0ad049a7621c9516a13ebe84ca3a24e2988e8ce156518b89314dd5505593757c418bd15f27c4bd412ce8a84284295527c3291d085224598a709d28c5f46702c9720d4378830d2534a0885166484ad17a13a4c8a08b92accf)
(br 92
(k 7 26 0x1f4bb1dc258632ce4dc27c570a32f49393b09f33c1c4939561765885d91a29c33c9709d1460aa1d49304643455936272474650a89462e812c6509d28d6501985f28c2496721e1d4938cf2765a85590e14648c6793b26e50c5388a90e4583881f8751462f49f0ae1fc27ccf2264ec4b86510e29c670a8a5e4ac9b82b0ca5042d52727a2825456507544c1d5c102088ed6999023a86c28a8955474575150a32f4ad)
(k 8 41 0xa88a8821cafad662ca79550ea2ed3f434ad820a866442c83e8e2224909390e621a5a9412564f446a3a2f69b84cac2166638474b13444a84b97a12b2a64d859ac253c5894b28250c3789f19e4fc86b0210a2c44690d1462a82d4398671164d8bd18e1168689f0ba33c51ab21622d49d05e93650cb295522a33cac8b15b42f44284d8f2164468d112a2c426c9909b13a6384e9460b12748b11d1162750d30e10e9f84c99e988a089f23a2645196b2ac554558b10712f4c2855afe60c2ad5327665417aaaa4a27626c92a1e272518cf0871364ecaa9392821cd1d04f93a61c2e84390a4fc398a32d426d2b09b2ed2704854308a8e88913220c5a8970e656ca58690a61e43392f2c22749b95a12e0ce678ab04eaaa11a5590e1569382d8fa2a28684c8cf1562c51d0972d628cad8ab10652d530b12ed13)))
(br 86
(k 8 32 0x5d81942e4558b22a44f8991928e8692aa2c53918e2744e47321e1849b9610a097248c2c51d2e24d5151660b125e9c93b21e49c22c2ad4518e5051d21c2ac59a42534276a6897a9649c484c715655439c6111625e998b922a475091094ac4ec514a9a3a898398598c70e64bca59610821c49089d24e44c872562eca99374942ac399952a210c8491309617c3487f13509d90e8e92643c4fd15089a42b085593e116ab83fa4e19c4253726612697839a562ec2764399e14b21c104ab2264ec848890472c24bc7126e49c10e2a51d5443090f2e429ca8aa625e21c678ab27423a24e274ab21cab8c389f1324bc4e9672cca99374944ec4398e39d43)
(br 81
(k 7 22 0x10d0474c70ce22d430c74cc505231394ac4e9272e424cab1314943785499e24a25667892a3a89839a4242473852c4546313f1d44e90d14149cb910a2a44a8a89321763788d1ce2126789584f97218c3a8cf1cc1723397a2be1d439a269789787d534474b88a916a2f49c9092565144bc9d17213a0ea5e9090d64acc712e0ce5ec1b8e72a644ca595b256ab84c9062ec9b)
(k 8 27 0x14109b156274c914e27c26d4d14d276868a095327e4f4a89654e44e51508715627ca8829cbd4c4b5a461ce6892b21e2ec2a26484393e4ac5d8a70711f44b89334264498a3a01b4934c49b0ea12c24cb30c20a2b885f0d21c41f4d126e4fc276a88b11a28788b05897510e2624288b16a1d51d0420c4b88612f632a32a5ec792a2184aa9711164d94b43412629d1d13e43c4594d09b4345a833b025c48100ce4da6254469995102136349812fe55cb5a4a5649f94325643d6112f2768988689592f44c9d09793e5244190f27e56c9588b28648c48d1d10244d151564c89392b23a848b9))))))
(br 105
(br 132
(br 96
(k 7 21 0x1310a790e2b45385d10d27c46c4129a979852aa13e46c95a962b255827c872364dcba97f1762b4958488ba276c28412be0d48fa7a10e11e978832361d4224ab15a5a851d2725647c989751412d48a83da5e435131650ba454a095508224498aa62aa156958b329a54c2c86710629c29c4d9763585a8ab0f64eca384f90e12e4684f88d2b42253d1360d4228bb0fa19521)
(br 136
(k 8 21 0x14e2ae22650c46ca54bc4bd212cc484890a724c265370752344f927256156614ca89929a52c3c9132aa4dc2e89f1265685297b2ca564bb1414541024c92b05d28226c89956224458679062ec53855a4227a4bc9593e11d2645389f10a1a49312130a4f4ad09f136228074aa94b226565790ca4ac14991062264b8921294b504faba136b885994a164574bb4c422a988911061943c8892b2544b694309f28e4dc5595b10652d3d12f4ec8985da3605da5e529410ba5b4ad1315342ed8517929a4c5270990832148a9314acbd)
(br 141
(k 7 17 0x4c843ae218e8e85a85a95a9084753b0ab244b313b49c2953103397a26c214a712621c5aa5e14257c63a562e24bd4d0b30872d42d4ab0951d43592b13b4742d55f14144c2cd4b55426c1eca50e22844a8ab07b1fc4ec930ab25e69ca792714a60c259770c69b8772ec15a90863aa25845e89123e44ca5847d415c498842a56048a3a9e93223ea685a89e93252d5512f2eccf)
(k 8 29 0x4840e6a18c5a4e244ab0ce33c50c932aa18eb3879332242be84aade5145356129654c084136104c70c22d44f937126568510ad584484810b52ea388484ad12a508912ca4f4a98854bc2d49913d25e5e890a1a15a2d4528872761664c8ab2ae62c869211065c4aa96f44c15c4c95318e1329394b29e9880e6639452265549b95a9582ec2f4690e61f4ac8478ea66c4c94b256979492aa2ad1512f0a72ac2424bc4795a56c4b8bd0ce20c34a9a1ac2d48b17124e5547b1a725e50cc70fa8f8908678908b31224aca198e2d423ca121a979551215051d))))
(br 137
(br 103
(k 6 18 0x11e11e0ca8e8811710654749112f5148690e2742cc97a8e28a5685291b49c46c938ae15a4b859859a362747d25616a5584a84aa3624e4888128e27a2b48f0a1584bb12507346c77)
(k 8 30 0x4bd0d24e5946888b13a889431822e243c8e94721c3988912a2841825891a2a4528a889d264c588eade262a2837819c239772ec419972de9d8890be264af89d1424acb58c116f23e2ecb346c25c2ed2f23e2f4af9472b406f2143d9432b219ca38589322752f11b2b4b88fe1dc16661c2d86b24e438c113a55c21c4d8de28426cbb15a16647c9390d0e24844e8c123a2949707b5ac4687723c2becb8990de23cc18570c15dcb385ad3d55425c8e96f4ec8f815c9111d47c1b92155c6ac21d6f0fe53c9b17711c9584891d256a383889e91e254bb15a2aa2b4a392b12e434c197723e2ed270484c121c568ee0e2304568a190e1dc3f9271ccab14713b25e13b2ad1d0d22c44c8a3906439570b20ee9590f15a136938bb2d42224b88f04b9565e8510972b43396f0ee46c2454716a1f463))
(br 142
(br 88
(k 6 17 0x9b0f60fe598a52761564b8a90f22d42e84549b09b2225a9321a2264490558ca5d88889911651c4f8a51f42ca9e846d3b1ec8108d87d2645691105d204910870b31364c43b8672722ed1128a53d0d)
(br 99
(k 8 26 0xc213b0aa214a9256194c88a515626c9109914421d832621d4544810ab44411e43aea09e8f64389e93625c9d86b18146cb309b10e4683584c90e6887d1311511f4538631490a921ca508723c13c529a214a888538d11ac10421d511a22444693613295a5e1565c4549790d21d48a8851a20cc4d9490825d4a084d9325682946888f0d65389b08a21c791430612cc2390d26214a478771061ac3c89308d29c1ec812721743e8a288f15a5499522a4d521)
(k 8 29 0x2e649cab2ae51c9d87b30a4ac978429368887d28a2444f52511a21a508489320b527e53c9192728a234488a115219c3d94321d6f09b09b23c790a90b313b29e5f41786711a1e45489c892494a70f61c53d15748441859aee2b64bc918472ae57d8712128410a528fa4ac57c1ed2f26c27e4395f1dc93a3615713e5988d12629c678ab2de1322e8972b421a8885b10250c388ad19e5ac559410ba46d531a20932b48885cd2f27a54ca793b30e20c4f52714e8d82cd2f43423419c9326c2a49e93e27a14256956054a7a25c3287510227c509220cc6884f16a24c3e91e222244558a5564bb)))
(br 147
(br 164
(k 6 18 0x56c2c48782d50d27c2d52128a2a698936504558d10b521a9184398e4ac5cd47063a423a4478b526e3445896f10a54ca51532648f84692f2724c43e88521a1ec5a881176264cf)
(k 8 21 0x11a11a4da423445d8749021368785a8e65bc3a55308331c344638b128a4c44d9372462ecab1352442824acab1368d8cf13715648c6891b12131c5a94a30633c9d9592f42c48792f2623a49904a99e8f8468b126e1624889b93e10e6792328e2142ec568a09362d48da5e1654dd5b043ab264497a7215927c21c68a5e20ca384d95633d311253a44945595d48433c74a562862141e4c71592d45452f0d14c4958bb242242568b10bb3a4a544406b3065593521c2a4cf2a61129d85e93b4bc5649c92125e4d89516526a5144b98d17a2844a85e8fa182bf96209b2ce438a12a2254684b10ce60d1b05453b26a54cc12ce5650f15309b17a4ed2f15633cbb0d0a5e26c8787921427227c871362728d8548ce1e49a8bf94d48c6789562c21c1eccf20d0d))
(br 152
(k 8 29 0x1621325749d8bb17a27ccc88509910654cc094a9e90d14353c4447710d1f45088da8a2364a88da6a04c8a627622c558ca15c508608821dc6793903e9625d8638b0a1a5e8a52442c486906336594584b11d28da4a47c9089d8214a72952b12f2b220c888b12562728f895176484d122a13e2c441859a364ec5587b11617a488a39763a421c8f0bd0d64283392a1e44684c8872842c4a3874976254a508f1d22ad2113a1224e4a384297668823cbb0712c47492e1d2344770e90ca1cc4e8ab29c24a8d892a465642ed2126e264959470990aa88812aaa0da2645e8832564f89a9253365583d88721452c4195328e0ab51c3293262d15304122538ab16625443853906639360a2936909232825c4aa94723e4ac4c8e922aa485649783b29e4ed3709b24c26c832560bb26d1b08514413e4d8e611127d2323e18290895a86164b5)
(br 138
(k 1 0 0x0)
(br 82
(k 8 35 0x24a23c2cc479872ce5fcd692531266c4b9631434ac9f89da6e2828f893162554b295a27ca38093484478ce25ccd9432b48f89d26e21c1589f28e2445152b0ae594aaa5e54c2425895328221caa94731227c97a7a1210a1514498b12b42b8b512227d2303c8b31625692b28e55c18e1fcad50c4f88f2c6b890f0531764949e9d21d2b48908e95641645e43ca5e1432b52113a0b2588459661f49b86391e2ee2c49792321c4bcb512f4ac2d4479d28885a892a5e2ec8d9413162cc4b88f10e284a286b1d243c8f90a18e2422ec5589e3445093f26e25c18e908f255ca38e911e11e5a85a94158c31c48d2553c4e96f2a62568f90f0a2a425889190a21eaca92097a7a494ae8d129a48c3d8b3444558a890e25499)
(k 7 23 0x17a24c24cb12de60cad8910f20b14948694e0ca558b50872cc2f45a8ea27a2ccad0872842c54707b254748598ad0e62048688316a1d463851cb31425587911a345211391261d4749571221e4a388b23c2428687516a5149a849a220f2478851d216a9b89528e29cbb10d162242608e92ca54c53a1e12f5547489713d29d2b))))))))
(br 115
(k 1 0 0x0)
(br 103
(br 132
(br 131
(k 8 28 0x2220a52c68d8ad2ce27a5c96f18e13d410ba1e48691515f5242d54b13a0a34ad472b218e648595272f423aba94b226a28938b92962f5531151a55144988b0e660ca493d1672b627cab83caaa53ca893d63c638c913a49c869534cc24ca090e19b49caa828d2760cac9112e657c86893116514a394b53428c4ac454b08b510a1a4278912ca28c2b4c721a5d8b6176a28a501b8c758c2eda52d624ca98c913a534a490d0eeaf88705e8c910e2d449abe358958c711c54d4b0e69785288f1722743995f12b24c5845098b28a29c3d87313a11d2f06e55c6394d29254c2a25253d4744588e94521c44d5908743457ca295729a53d1b13d15921c97a4e52d3b)
(br 136
(k 8 27 0xa885a84844796a8e89f17628252a7a5c42756d1411d431a97aca33623c3e97128c4757312f5a427a97ab22761465d8ab2ae634b8aba27aa68b8a9625e9385643ea9e4ed4705c4a516a8ea7e0b54f5550a345420c194b916362c194990ee2aa9e88a9612f42f4cd96a23620a6229655429c7915f4bc518890792b431d590b697a3e85a93a4852b0a51752f4568571322cc5d45da5e282908568d21664e8a093d2562b49096f2ee5a8b3859d412d446cb359513)
(br 141
(k 8 24 0x24e262a59130bb4f4569151652a6a297314f57c95829d1f10e5bc339570874fc639612aa10a988a7a761764ad3d12123c554c5a4e0a224ecd9552c615c5e8428fa176338c927615521c931872cd1350457c4e84992202c9e87b0752ca2828a8b65142b43312128c52859ae62829589596a256bf8284332ec58d4b4bc1414ed3d31e5dcb98872be2649f9272a6544a78a113d4bc4844f5412ee49c979732a657c9f8a129e2c96921a5944355518514a488ba93b5c51d)
(k 8 30 0x16c44844c598a54bc4e94522a49c19d1f1425689d89d8a12b48f13b1bc17489b162420ce8fab609795a23c8688128cc09712a2324c586f5cc5048307b1332b4a489ea4220c98ac214635808f165132ee53c2b8c711328ca69271a14c42282baba97897a921728691d0a34842386f1065d80ca1e4b58f6274508a48ea2f65386b15a2945a89d92e979270de20cad9322424bc4bca3276ab8328b913231d2b089847ac63244e9791454848e94d14552444c7311d4f427c51a1a9791f28e56c41abe2d649d5511f09914728d2f256a589e850a425588b))))
(br 92
(br 136
(k 8 28 0x3c8b28e20b51e48f049aaa25ca09850ca5945a8a71120f24789f2b42761dace0752d45d09e93113e554712a21543a8a52ac16a5d83ea5644c24ca51132ac4f51b27214a91aea17641c24cad45457c18e5283b95614c8f11525c918d627a2049184f15619c3a91609d0fe5d445926594bb856b0e51c5386722a49c9889194a14c2485d18e2363889f0d65cc4b90e0e21949188b30a5045a89793e29c528ab2e60911c53d2cc2cc25cab20e5054b15d13a27c1d4b30899264c45514e17459c6b11613a43856a7a276c2965113236a58598c39263285d92e2624f4ab07949c7b)
(k 8 30 0x15122655c5148d89f1414ac3f89d2ba5843c93341c515490a2847aa29788391d11ea0957113584a188388e5d831d2f24e29c4ea6a11308e2d44f8a52ecad8898a52829593f24e1262e84fa6a29c4e93b5641a28ea7228a2d45289104627cb98a711e9e8a488d95256cac9150a519c19d3518e1fc1747913a43847857d1d16a2442792b24c6b23e139236af98713956cb084f8e20b6ac86b08ea0e3d9331cc53cac8a0a7a5989388aa0e29297a1a15a4f428a9e9262748f90d25c0934f49792b28227c5086b4748aa460a2a722e84ba265581743d8a50ca4aca7957286504b4a3a25c999234c446c59a9629223aac91511d59cb094b23e4d49892315625c8b))
(br 137
(br 93
(k 7 30 0x13b11b048a362146888350420d532765bd250814f4b089728e4d4988ad0ad1944a8b316a23650cab14723623a8385692e19c55a2a1250f25191556446c4bca32628683e8b31a4254868ab44490883865322254d28a11025c425d1114163c46c6714f484bd88896a28e599590854c4a508d13b1464882e95a4c42a51d03da0e2b4b19422ac5990d2422d48f)
(br 89
(k 7 23 0x12513a4845851123a2764c50d11e11e5682387d1a49e8a286b294670e646c50c3d9251461ccc390d14146c19c6b11b4bc8712122a0dc8691d12f51c3991b65c2224088f15c30e3249d96323a8d851abe02c0f8810ae2b41986b0fe20cb38310b6275771770b50cca394513aa58ab)
(k 8 34 0x750aa92610e5195a54c34866c11c2f94f0ba214c6b0e27a4bc8f931131284a346ca289ea8623a9d897ace2ce41841ad609ea36a0a0e5a88d89317a3585195328248492a4e17abf8a093552c2b88d94f2a665ca59771dc13b4bcb524a4b843ae21310ad61d1b27e0dcb392729625d630ce0971cc3c87712a1ac5086513a2042b4bd21a4c4a5992055504649352ce15c4693b23a4fc1cc772ac41c4454b276a384851b2229584e88712e24cbf9710ae474339070d21acb392b28e1dc688a111e15a418f6146146a8959125444339470ee21c28c8f08f4c4528690ca15c4691d1562844e92203aa365141d50d12e264488592c63249d97a2945e4a597f27654cb18992b2324989111529291d1422747d)))
(br 82
(br 136
(k 7 28 0x4f4ad46c9885eb0e23ad382d09215a4bcaf94b2b649599102276b792b176564418558872461cc538832b29396728e10a3b85720e13b46cbb91d2de4c8970a70ee2ec0952ac592865685593d12e35892a961561fc4b8951242ec5310e2365188e89da3652cae8a312a204b30a35642ac4b8950f215c254414c4276598ab0ab10e8e9326389d08d932156449072d45bc4751b26225c938638d6146558638d24789f)
(k 8 25 0xb315104298e5984bd4514e1a5431421429395a142cc89f042a8a4088f30e07928cb51162742ec53c2254531cc392316a8d85184f91e9882784882798e1043b8a71564ac4b95a54c4f821d452f4276638d6242938b1a6222c53c359761762469d94f2962844194941c2ed5905998e4785e88d97620c4481499525653cad1412cc54d490bb2969783e88911eac92309f2445553113a22c31cab28d250b317a18e939322920ab1211128d851a4a23cab8b55043c955143524a98c22429e8991215641850706391b484a4a5e5442ec488992a2564a4848a4a25c4188b2a61665589785e4ac31d630b323c0bd0711b2d415a908f21514bc928910d641c4b8832b2344a494721d9909298e0249569d94f2b64cc95a42242b39732925644b92f07748c2b4830c741d7f08d8c7544958ab116184544bb2d22d5650a324246c2153d11e14e6892b4c51d))
(br 144
(k 6 26 0x1660792d53b14e14f46caf94625c184c747431c6b0b31a42b85a93e2224188d366236cc88d8c2a765d43b84313e20c4094d28a51c97a8215ab58598f62541ec9d07b22c142598a1a4e648639af49429e5a92f18e9894b)
(br 142
(br 67
(k 7 21 0x9d897839a7a2468886312f2844f53146cb383b8ad1e42ccb388619c4f8970b32364589e8d621a4182cc2854146c989492a21e41cc830a91662189d8ce1ac8f14115546cc908da1a18c6887911e3d849828c97966918730c623c0965184d0c61cc6f0519522d94315120c24c6b0339063d8164ad44419cd112e0962cc548862363c98e0b624a458c920e31d59)
(k 8 27 0x9a8aa5d94622c428590da5d424828c5988d46ca90ae236979492b222446c9905482514e48935132184a08333526442c94905692241ca3262234448a123c28c549310a32650d059a621560bc358429262345e4990ea27a0852a4468752226144c95b0f65193b59c2a20cb064c42a22aab2488988b61140de2ac4989906b644c09112825543a9224c5631415d4c707d07b05d25e2a223c8d90712e5192228a4697605585e16c339221ac8887b116328a702e92f11648ac60f6448350a31143a8929421224c9a208d9222a4ab86f2cc3887712e344498830aa2244686395a11b4f4ab05987b2444315722c730bb055222488a895a3c829e598929422649f8791122b52f324132598591a222256941152348b5))
(k 8 34 0x51897a362226395b0bb15107b5045453928e4ccb198e60c46d2f14154c565450a347c9184c8539a2254ac88b1562845d88328e2740c093a4a8821944781d4449984e5112c651d2709547c1042ba461dc27453a569883d84a96625c498810ba23c3c8a325e29c429532824544c4d10a325e5d898a8a0f24c854c8da625444b89928a494bd1521071ec9295a1084ad3112b29e5046888f15aaa9852a2222919652a651483a7618e4c4a79852be51c4953b25e5844a95528a47ca9a7a1614c45d94f28a4ec9ca6a08f93a5993d27c4692210a10e939920b324a3444e9222a4444ad1a405ea4e9294634425625cbd0ca8893b0bd2cc4588893a24e5388911a22a5084bd273242448d92b2a47d09f08920cb188d13a3248389527628435a1a05b28cb5)))))))
(br 99
(br 85
(br 132
(k 8 27 0x14e9d9472d62745da86174bc91f2aa21c488c113d28e518572a62649896521a28655cbb97513603ca687f3064acb591f12157c4aca30a324c5d45146c30559043860a369e84aa9a2643984894a185504a495a5dc26251aa615a90a4e2ea8a81cc2945950c438930821444c89b122324aca3a2f214a51c8710211c1a8bd1821743a87113a2642423d92a08e5189e8d611d4f55309095f2de51d3d60c485592ca2a660c5e4a549c2aaaf89b0ea27426d47173484358c2a76175485414ac484a0a6e2ea8a8b78934c511)
(br 82
(k 8 23 0x15313628c2a42254329a4dc9d88d12a164224a19224ac498a70952ed1b23e23a4453103da361a89d2c600295f1ac9b92b46c4d83523e2de9889096612b46d4b1461cc850af91b2f20d44d92316647d2526254c136428772462cc27a448b32d20c42cd2333a8d8a1a56146a48a0a3e2429889e86a5651d07b5542243a96306a1644889094e8882ca8e2ea4a8359762a848c8ea224ac9291f141524c19750a207c1889da960851645d87f12e10a2546114d48c8d83991228a8fa4211b47c5d94d292444a32b425499)
(br 77
(k 7 21 0x30a868c08634844956508da76a095328e236918d6a9e1522154522a242ac84ad3b24e20d111312569e86b4854744c40dc851522743890e0da4543a898a96106439a211b4ecac83051b1924394525655c9e91523aaa8688888989223d835126214214a922a4a89893223a21cad)
(k 8 32 0x6151b2ea2365489311b2ea51893a620f64e82a82a8ad4943444f4b314e2345e88e95a32459d5546c344648ca0c49b92b0e247c21d0d1271d49a9610870871468e90d0ea1ad110ad27459c4e8d14c410e8890d13128d8304e54f09d60c9da222a4950a890d2aa4c51123a344538891664dc4758723eac8439314549111d08328c990888aa2744a8c94840a34452728e47c48d39051d272e24dc959912aa2051159453d1b11f61449d9f15f1cc19492a7a10e4289ea6a60c55451a1a08328d15159174ba842a426084482828e911066524aa885068a3ab2a7a60cab9752425686b13a114989590912925d4209571274f4c112a10e3888e93212aa9ac62aa4948f90d22a24a2b8992a246d4b))))
(br 145
(br 73
(k 7 20 0x5c451a621220752cc53898a5eaa971106166878af94688897a921465953926a0c913a98897966928528aea62664ba93313b43ca48989064e49aa7a2928a88695207328c2582e47926c0325cb063245483c91121a4389794f11b21cb31630b21f48aa5605b1e42cc874ed1d05d492a3aa89410e21ec5e96126a23a8693129a3249593916f4ec505155142a22a45293526e8d95f2562749c90f0ea14a598870ba1c521)
(br 89
(k 7 26 0x11b2de43ca394d27227a29e8d93b22ab383133e60c26c47c875d446c331551a421d4b09890e24a4442295d13c8f86929414a4e437a3a62c8d94b15297892b0e11b265630a8a3a46ca4a8a0a528c9d0979364ecc106125e6489d92a06f2764e551222504518ba14a0de8894921a4dc2b852a365849c931182908b9)
(k 8 23 0x48853a3a10e244244549324d4244c10914944748128a52c3a895088a4e494bd11d2364c45f28c47ca58832ea4844ad1d2c623a538e623629d3b0d223a46c9094a1322425399212b28c4a94b2421649d9272b40ba488fe0790d49e84b26610e2643c89127a4c51d12f15c278950c915290841a22098a4a518950965e91512514729ccd9072221a4909890ea15297848a3a86824a5e9463244e8573041922544c8f64688a95a11d25e5385e82f24429c8d08351441d631453449d8c922a48428c9d00d51129c1792529612c3a8851465286490e0c91e44e95a319360a315a8e84da2218b445312c24e446c4da2a10e3f83d8a31225042496122a0cc9c94e15c454c1111174b9)))
(br 151
(br 147
(k 7 23 0x16509714d0762a44788917a3d86b2946089d075234146388a505e274b592211c53c9e8ad08d4751b11d16c424c905b2e43988e85e8ea4d8c186b0f6244399432d61bc6490e0bb07646c2586330623452873316cd9c30de2a2a181f06611d3b03a9464cc99)
(br 73
(k 8 30 0x49411246cbd2c22053b09b2ec2e87119b1664a84d91e17a5194d0fa5246645ea8a28a1769da424d426d3922a16629412e599070ee26c9126458c909113445544dcbd4345544dc9127416c4890e1362ecaa8690e62648688712261c8a8972a453c9b886a362b2c385d12e4f4a487913a544b193b0aaa760f657d4f09b41c4b8650bb2945550d27a595111614d411e88a620f6174519074acb908692241c5d99204728c57c529522442446f0b941c4282a46f29c2e45b05b1ec29cc903389da360cca726429c1e59b2422944393624253c358610f6294295110de4c448966152096519112624844692510a2422a43d94a3244897613b41c318851324ba3a09529c909150ea2e42e89594623a3d94d0e22741c4b31921112cc2945c94626cbb15f26e41c2f49b23d09)
(br 55
(k 7 23 0x17317a44447947294a314f0ec2ec478531123044a89d4242947f051a9e25d2b0a929c1184c4aa90d0d2a68f60bb4245b16318c2122ec4b1ac0a25d9661222f4cd95f4ec254518e60f60ea09e4c51d0ba599392562446888f0c61fc9911d3244ec87)
(k 8 33 0xa55158312a274539a732a534b586b27670ccd80b30e4ac0f83d9464742b83d92b15a4e42b8bb15229a21c90871544234c113a4b85c89b16c2385182e453ca31d47b28a2a428ccd95a16453a9611d1ec988490a647c9093512a46ca28750ce1743888515a64828c648871ec1ec971762749b9221152ec4394d23e23c2b51b2fe1ac4851d3164ecb183d93628e9b85d8ae0f64888fa5620e648a688e8485389d07b4244d9730fe4cc3485494a4ec5688f26e15c99026ca327662c971110b928c6493152c3b84723e58c33864a560bc2187f0d614e2d85187e09e2b84392b12c479371cc17235873212af8528848662649c9470a52961f44880b0421344b13b4cc2b41f14e08894a324875cc47c21d4b14eb585291e26e4240fb0e09d8f646d4b28a2b8478b62aa2391d12e23eaf8b997611e5c96613914647c7b15a0bc3f8a72120eaa389da3a16425cbb09658c4dc9d9330fe29c238bb19c63))))
(br 157
(br 165
(k 7 24 0x439369283d8f21744a96b27a60c9b9352de544b18648a517a32a54807036192539830ba8d82f0834cca38590c913a2cc5292224a5690f064a362b42e8712ae10e6084da82444b18528ae5ad21046d552ea305110b2174838ad21e4ccb9)
(br 61
(k 8 26 0x31e1762b242527091494b293926a4ac9712569c2550d23612e8e84daee15a0866548317608652a422121f470c9111c1f85e87951c2ee4b8660974242549114a3785c8e1a122e84b84b9591a42f8a91722d8b309d037a4e2a4ad89d2664a9492565d490825cbb166528928fa4e49a848a1a1222e837a3a0ad1a44b8752ea274599592421f45b09391d4f4b908892a4941f52111e2cc9b66c12e26a28e2b92128265c92906cd9c314a24e358a39271722945e88937e504cb9c30ccc195b08353c26c4321c3048894d0a51922f43e94d2a6ba9591322a69396521a41c475552664ad0f)
(k 8 25 0x23a46c929110e61ac1328891b272494b32b208d8ae4c9210d6114710929112425998223626c8d0c12e44948d8832f411a569252622cc1a4bd09b2941ac7323c0d6928b28a9214439393165549a90913211c3e8264a52cc4e8a085ea222149511124a3882368891d24a4d87d2ec222b3a1a12e214a892b24a26e5989d4c42745052521a4255905714e43c46ca510e19c2191d11a4252110928a4d48687117a2549087d10e2e84f5072e423a4391b13a424328a726a434998aca622ce9c84ea4241c274830a52544850f23c93)))
(k 7 25 0x3c91b11e62c3585387333657c358baab60e25da86236b1843d4f12c455830a759c46c9b064a3a9989ea6e15226416d3108d5d4a290929a32423e49c7b22a58cc185926a48449c4cad656cad15535a214a299126a60cb391f0da5d4bd17229415a4d8a52d687842499192598a195b58450c2d6419460f659a22326af89091115a9ba8e236274598a920e21e528a30ad244af92a262a581cc7b26e0ec2595f2362cc3592125649c6f)))))
(br 93
(br 85
(k 8 23 0x8e8588ad08323c474d112a2343fa4e18b11c9f08f4dc494970da19223a84abe2364244452715c59ca711d09d8a7016ab268a3a11e4fa4a15aa988514657c4b893a6a5544d5470654c429c28cad42420c9526e9e86090d23a22c8487f1a208f15c9a8930fe8d847a22222418afa8611657c4186f51c20cad44c7483d8810fe2144c4772b22865184a9d227a2546b18b26257d1323a1162a4a18a70d62b44890615a214c8822d211dc7483dab2254359420c21dc4096a528a185192e08b1c4518a892e29e588aaac688854c8d116244c109117c49c3b98b13144c44c572c663c8f12b4dc444445134ec2868e82951d29e8893713949c4753126a9e8a7852a7a1429598f2862262b93757c69c4ac1dca094f1164ad132d65d5770be2d69e98f2ce58ca19372768d83a851a4e514b188b0a3304435351624549b93e28614a989d20914742d51129cb9)
(br 141
(br 100
(k 4 12 0x2144688b085244609732be26c6f12a25e3f907)
(br 157
(k 7 22 0x478e92624f4b394f286498b309319c8487b0e90f65297708d29ccb85886b49c83829c910b11f4aa88492a0ce8985f2be24e29ca51364184d84988d23c24c91152254bb88b14a49d3713d16a4e4a69652aa4344349eb5e54c59d3f04d8de424b094f1524fcafaee66c19cafa3a1b71bcb28b32be24c911671ec8982e89b96a53cb28aa94f4343daae49d2f09320e4f4938a50c61ecb9)
(br 65
(k 2 2 0xaf8ad)
(br 35
(k 5 22 0x4f55307711361c5a86915a4ad772ce63c4a8b32421fc932c617c9b94d20e29c93909)
(k 8 32 0x272d79512824f52f2ca4949a92b27e17cd39772a6244b98338374742c41364ad572e62ee8e8854bc409a70c612c4695b1dc4445888124a294a09652b64ac9e91d29a938a6a9e3781362c6c1a6211a479a72ea9794d2e29b83f88f2e417a0be498de3d893ad626e03b8ce4988e8de15c9fa5e534a996f2ae28a9289b8c650c5eabe41c23a6bd2f11e234a71311770d6a994d12a4f401ea78af86726c9e93f33654ca6a5e22c1d233ace08c4dc378be5ac0dd630930caa5e988961374c4498c60deb98bb8f629a5390708698329a56c6f27a41cb592549d8719b28228206f5441bd4116623c4696328a9792b2864d48aabe0ba988abae21fc435af17a1ec445270888de4f4a29352c6434b49675cc9090744c17a26e3063b8bd11e4989bb360ee1f8b18960ee1b83791a0fe4343b8c654c538b2a4e28a8e85e8f614e4dc4695f06649c3a9615cd2f0335ad09)))))
(br 79
(br 92
(k 7 23 0x83a2a1741e51d21a3a4a9841d1523a54ca38b9aae524868a74bc43474a7225e4553728a26e4ac8aa621d22389792e22a5893d04d95b27250c4b85b08e838772a62569b84ba1a26e4753114e5bc23a838caa22a38c611d51c2cd570ee11c286c38e928a1fc19a0e25e868a3a621f8608a329e30e839371624f53303a86b47495a1e12e3042a85b21e1d49c93726251d27)
(k 8 30 0x97a4a4d8e93061823b8532924f44950705849b97a4788b2a25bc4454704160ca185e90d45451d3312f4f43b9494c41829785189516a1e48f2ea20e748ea24a2a64352720e11e8a816907222a789eb5e07c1987e22a22c1f9075144544dae224a30449d1120e51474a9a4ac244810920a8a4e4094a28e14a4dcb98a2a4e5052f21e5ac1fa4224a3a4a99472662f44dabe21a18214230537091434478ea14a9e94510d2224f4938999271363048f2f45342055f12741c16cbd0ae2941987e14520e40a56848a997716619c9c94524e2845cd2f14e25c3d81b2e20b42350d07541c518490fa2be52a3a097a1230451a1a26eb78690c1097a6e2baa614615c1f042a1aa28dbabe20eb1883a3a1225384294a12463))
(br 73
(br 157
(k 7 23 0x1d4888b50b92125688525c3a49b041c7512f154b926a26c8693103e1363788323c14523ccf8472de22c488976ac2b957262424ae95112a4d53713712e4c52b11d2265bc9b89529a3a4999352724350f09b0c908f2c45091312a338410be20cbb84712e2048788b4841bc26c2c5071a21d4a891e3244a90910a2e4508e91f42e43d86512a3a4a5)
(br 131
(k 6 22 0x57c1f43a8e925c332a095d2b29b8a2aa212e5285e9130bc66c530bd50caa889a7a12e44d2b2924e45152508f0ea8e85ca1a09629e9b84b87644c770a7a6e26e3f9369794d)
(k 8 25 0x11311eb898f2ce69cca93754c408bd26a534a185c5532ae2b88ea6623a444a6857286af85f0a9a8a11d54c7d0aa0e24d88f0afaa6474570d259ca69430a14dc514a511617d2514319c9092b10d15f15f4243453117a434a6812a4a1363ea6e15155c910989091dd970928ce26eab99722aac8af94d28a4acbd9570de2b8378b906f10957cab90d1dcb59635dc2122cc5487d14206c37a6e2f4330bd16c444378770ca26e9093329a2a292888a1aa7837892a6e172888910b6c3811e1944250d26c9996b28620457cb919c3e8912eeb38568b9121514a50478de66c0ae2ce47943256af8811443f90d0b61721dc754741dc19857d571421d4b095526a4c4c39092ee3790d16766c3fa261152e4484e924a53c2b89b97a4443a428d092041d5130bd434a692e97828c56aa611d54c5711d57cb188b21261c4748f11d1310ae8897217cb38672424ac47)))
(br 92
(k 6 25 0xb1a2a53c998a121e17c3c95111629c9e95528649ca093511526618d8321a1625541e4564972949a8a7a1a2d53b1551394745a93326a29e8690907e51cc39730eeb885aa6e14f4555f1151d41d47f)
(br 157
(k 8 25 0x1bc8491e2d45085e94e0fc868939920de258538c69789504949121a2ccba8b54bc838a10ce2543196222c4190f08e9090fa478971423241f4a3a1a28a5d484a0e21a3384087d21a53854842897244508a715c424568b11823285083e8de23c8d08f0912b45088b0ce2f8f6017a86a4e504af9452123788688f19c204970f2254428ba8ea0ea4683787e102234338c60fa2143c85b152538af992979071064d84b854ce91bc4194f2de43ca504450d28a4849e9512ea20446830a125944a84d9093241984d96518d2f0972944590721e49d37)
(k 8 28 0x25e0f628a74902528378ea14a3196f48449d0705a8de1ec9ba224e48789791e4d48a84dcb111e9889292f22a4243a8ae12a4dd6104446f2044793144c08118c5a91326d0d09b0ea64858ae222207b1524345182b8fa89899a4e21249c8a87f17c42448a0e21a338a294e20e585110a712a057245614c412e84abe12231844d2529442449d0d10d4c45290722621a44c2d9092be18c5706f23c9b01f58712271cb685728a226b384ba62144548de65c57454531066ab8424a72b2a783f09b18c3d93309ea225449894a0abb363794535e58cc3a8e084a1a378a92b250c8986d1a21ed2754c0ae4d86d0ca5443c847a124f45a84d8fe22aa292b15a0cc529072862a44aa6e9797a07d12712ea2946214538ad20e0ce478528ae146868c94740663e89b21a284248571370a1434752862a4514a50d21448d)))))))
(br 100
(k 8 22 0x53c4ec9288da1a0614ed2315524aaf83da8a2549b28e0928b146c4b89f2ce2542591f4c4a3ad23025684dab216f0b3a829d9590a0aee24c4a8ad21e9098721c4b81ed3b55c434514854bca3a261160de46d130d407c22632a5e1cc3d88982512c3a86106a26e4284592a25c4f8ad2640aa15646c488530ae194aa9355a43087306113659c5090f1ec870a2a762ad5713e15a4b8a728e10e1841a96f13e51c4b9492b24c80c23293229c4ba1a8e84ed2125e0ce10a1423090e1fc5392146c484978960934ed370911828695923e1222ca97a3a12e30447d1b14e1a8aa93e1824c45389113e2549b91f51c2629790d1313044b8ad26509)
(br 96
(br 132
(k 7 20 0x2c660d2f23e20c2b6b088aa86564a494d10d16a9089d1724448fa8e14723d370ad12151d3b08309b2ac4c922276c288f913276564a189ea6e4355511514727d330b0a6226ca494d2aa4ec99aca25e2aa2442287b25e4dc428ad0ea1bd3b24228d1b)
(k 8 26 0x11112226e0dcaa92502593b246b08750f64894309226e3981d44288312e4f84d90e1bd4f27a9885aab211110a45427a6225c5187b1224f45691e26a4949d1021471d24ec9288f30626c9e96f2469895643c16f244518e925e4f5310de25eaba3647c0912ac750d612e3289b06522c5bc8105d2228693327646c8f84fa7a2744f48f2e413125e5344089d51c9b10a49421e4549b9365cd390b21d4418911f427c4c48f09a43c5689d10225d21023a8e19c9796705711f276aa8ad0474bc13697ac623e5c49904ca6a1d45a93b296204ae8b92be5d4a795511f5045693d2b24bc88a8e15628c3aa4223e8790e0ce23e4baae8982224944290f1164890e2f44086f0a0a620cc3d89f04a0d4229752aa2d49a85523e584929560e62e5150fa484a7))
(br 92
(k 8 26 0x52ca3051a2a51c9f2761268e88b21e08ea724389d14a29d230bd11e11e4f8a714a24c8793b1ec55830e918bd21cca9772761b44ec438bd06d1d47b2ae2ee4ec5391f27e55c919564dc53c55abe8d89a89f12e27e979231522d4e90a309f2363a43d85d1460f65893b24429eaa93b2e64084f8a35d416d6511511424c8b07f0d427c204872d44c4a89732262c49d04f91d104ab08b27651c8f0bd13a1f49d8ab29c2464c49790e2743489313e1ac9d8ab0ae1eca505ea4627c21d372ae2c48994b0f643c1ec2b9561162d43a8b64d857c8e94a15c368714f427c4995b2be5444e90f22622c9e8ab0b50bc9d92e0e20ce1d21c4339161f448858a2a164398ab0e91b48490e28eab89d0ab25c4244993b4bc5e88a9651ec294a719511)
(k 8 28 0x12a4945a96529a564348730fa5bc9a90d09726e5542c84295a20c3984d96a29c9aa7650ca393f0b289b4ec28d551312542148d90d2ac4353511127caf947111294912660ce06710e2c43992f27a255312b68d935131434238a710d28c5a82e28d91126a5749c85f28e19c9ea6226c910a327c244811254fd2309b94a1234353114e14e51858ace5645a89726a51d450979394c45517347c8785ad1b21a1cc4448f09625e3d81795628d15097aaa51c4c84292e28c46c3f8931464bc7b14711b26c8f07f27a28c445471bc51c6508723611e9d8ab2b487a2628e21c44cad04885697856a3e23610e478da2761ec5712f236198a38910e615c1ed8d21a4dcbf89f23e2d441089a6227c8fae210610a8d8d625e9989b84ba2a44c9991b1312d49908891351ca28ad28d09))))))))))
(br 131
(br 93
(br 137
(br 103
(br 141
(k 7 29 0x2e6169504b99751225b4ce9791294b55f32e60cb7864979584aa96514f35e50cbf96f282a88325294244b4214472aa5d4b087116a53cbb9793065448496556cb18a183885b5432e6c7a5260d1517911e92853ca1a82938c78c792724a66cbca9ecc8af9514644a4d797f2a2554a196f276998a089492a9e8278bb86e61c3f9452865bc939632be1dd4b07b28a52d2b)
(br 92
(k 7 24 0xad1670f25ec389434bc165090552121c43ca665c44cc28250a2a948b2aa24f44a5190e926c3a4a512f2f6af88a9630a95055914345c13623d094ec295111151515949e8b52c62943fa96142958b4a3a0790d42845d0ca2c23a9111632945f94b1360bd2d)
(br 148
(k 7 29 0x889612945b9151a22348485e8f6c78339521fc2947712623c20cad0a528424c5183226ca388484d8f23882346728a455930712aa66ca79a50ae6649588d212106a384683247492ade0a114a2a495b4a2055114119b6745295d1872b4b091728a0f6a387924a54497a6615a1f45e8a88714241f4d104d902214a107d2345b14525e11e9d987286504a8abe08d25a63ca90b62b43c893136424bf0852a22c29690912f494c9)
(k 8 27 0x97a8a2ee514af94f02da5e2c2998ad2dab39850a125a50c8ab1ea08b38b0a5a1e4bb95f28e53ca196d2f263d3b16328aae8276a2a5a604a595b5ec2044797d30251d3d13328a58c97aaa2b625aa294729e28a9d93d0ad425590bda2a4ece915d1452ca624b8955296bd896aee664a098b2faa88a58b3a6616359d454944244bca524a8b89e8aca5ab78528730f6124c58bf1a22dc2b97d0fa0bd5849b15a888479472de52c23d0915a2943e94f27a8c8136849022843e95924a15f5552d22a958544504e95151d0a88e951527))))
(br 91
(k 8 30 0x12e97a8a0ec5c5511452861369783288a294cc841a9e9689992d4f42488481c4a79095149715c49457c9291e56ca1afa1d2178a08a0a8a8a8b18831452bd4714152c0e6968428b523c9294b1622951706d32416234a3222e1952b22222e8e892a1e0fa126459110f21921f4a105e12e6090917a0731c4a308d1263245e81905e22c2a8960e234863c7337623c4b95a2aa2f8545770d24ccae98923a2b41dd2f26c234af14a19261d414a424ab084287d1948c85716a53c88856a129f84b48e8b13365f4b29433025b4b3894ae2424b0894ad2c399f2a22beb981b8a111a2c4b29612a25042781f514578a0a7e2be879330830691c4af8a0a125141c51d032b3e4ccc193d29ec785cd4f2bc5548eace1655053f4ec5a4af838a8a4f49f8660bd5054b13b2ee2aa165410b15e452a4a17a286af94529e4949994b15e1d5630bca82282b691525a63c9e9832b6276949634651b)
(br 73
(k 8 28 0x2b8bca7e57cc48c94b44fd2508f27e8c857b1e1414259f17f1cc23d3d1336dc495ab161444c39632ee25a25a9f85c8ea1dcae93d3320a7a8a9697a172af89697e2763525e87519284884884ac64f488afa11e595191331cc19d8f4bc4252b08497d0aca5a99a8a5dca794327a2668c8b12228b828a8b92b2ee50c5fa5a444aa95124a4f425c4b4b925625a5fa765f423d3f2e6ab8574b385712e0b64798f4bc998a297a4acb89574544ec9f8749175151d057464a5e1dccd94331e55c468671252bd332121734bcb397130a294889451929695f312474bb899a2e9481f9a52866f4c78578ce13c39841b4e5fcbb8b529e55d1b1af26627a8492b2e666c5f9552a246c9f9435bc27e1425dd2d1af1d29493313d2c44a440a3a2525f8479722aa4ba765bc25d2b22a4950f)
(k 8 30 0x13314514545c5195d2d25c4478b52de2e52d2aa0a545c848af2c65556525622e1f93f21e49c5884ba2a5449284b4978ae8885dd1709522a49caa9454bcc1951276948589151928e896a8215f25c3f94b2ae4648891d11e468999192222bcaa9512ee5045896323a4949f91521e4bd4723605ea8a978752324249988d19260cbb8978339091142d92d116544b387107d324348af4a411a848752325949e92d2e431e9497d11623c57965282234928b14443251d1275bc8795719b17ea38a3a964ac8d82ca4a9922325886495e294234450af192254878bf16c2445490211b3252508d4442545f857942968578712f40a1295a51621c423d7901e1a45c8af25d3b02b45c94a9d8c7a1223c4ed1114b464408b0af21428d89daee6ec25c7116227646d1d05087523c4b9921574ed4712d4acd39155c415e1724b88a16c488650e611a4782d90231e5f82354517a2054b02e4a54b5790b9212388b145c7b))))
(br 141
(br 115
(k 1 0 0x0)
(br 103
(k 7 23 0x4ac4f44aca199b232a6847a1263d272d6146af97129e146424959272864f4b5a8a4e41362be4b49eb1e2eac292b28c3c851aa2424648af8d11424e4450da8e83445088f10252ca311a1a4b093d1741aca585d4dc1e4b90931852e6a5a7627627aa698f2be5d49510929a868a593945c2e529)
(br 147
(k 4 12 0xa8b0a419675dc319bf08363c9c84192a69c23c73)
(br 139
(k 7 28 0x29e2ca5c4d798716a589292fa4b41dd5f14e1ec9594d0a295ea5a721634e45686e27a258a58e6286162a5a7614b50c868b530e11cafac21e4998a11392545285a92b2522845391514a514b197d13b2caa595f23a8489485947350d83)
(br 92
(k 3 7 0x5145a8b12ce57c8694b)
(k 8 32 0x5693d08f1671414f49b8b13160a6b98b98e605c3d9261a227aa084e304358a12bc2a45704f48f1ec4a8a12445289e89331c16a478272ce2544185708f31c509360b52c55f0b112a2122ce5789b0e220450815d0d23a4fc528812c49319c2121f4528b51422444d92626e9e86b12c12a0fc9e95e26c630615414f4a708d03f20c4886334631c2ba9612525a1628e829424aee1d4319152d65bc8694f2125793f20c66c3326e2123990f08357c0775049c9250f6358b122a4354b0331064dc4787326c11a848770ba23c8691524ac189e86313c2129d90d0ea2f4c191525a2d249496a9a3c818c288a52c57304da7a57c9c8b125a5cc5488609b15e23a1f53b066144b104795e2f54513b27ab382ea9a21ac18732124984e53b29a9984256327e4cc9e925272514178508b1272228a90a55346890d28c53c24c358b3ac64cc3988f3162a286a7628d1917329a4245796b26657c325834a4b7))))))
(br 153
(br 115
(k 1 0 0x0)
(br 132
(br 151
(k 7 22 0x2b6a0902254285290e26b4ac84bac22526654d0204a125c4514112e244a784bb2227c4d97a0972844d89143458c2e49f27a2048b982382255512861723044a4bd08133cd49510692d4b2840a8a1724a45914543414c2f88f1ec4349496e2d88c90d2ca2ea5b97f0ca31cc912d2323168ba9612725ccd92d52413e26c318b729a0dc679b766c27847ae6a38cc83059927ca49171410fa514b099e324d683e92a31c2d43d949434bf)
(k 8 22 0x15b0b293d2962dc67a768c9592aa0ad4ed2718b24e2e89f19b27aa694522a4ac62c23439a96336254af0954ec50d3d17f59c62dad17156466d631828b84688b8569bb59c9528a9483d815e4a8224f9410ac83565ca58c10e253c9d84f0f62e4a18a62a2268ac96e1dc2548315933cb2a8e10d0812e4cf026c6711a2049f51c4b8398f613e8b824d412b45785114512a2e4610a3ae6b2850cad09f51cc12fc4a45d44a8b528a5450d2ca564968a523223c5642345b8953069489711ec78730cf5349383894d31c142c79262e4a3))
(br 92
(k 7 23 0x1491734a4ac96112f2529c88694658c5158532a66c8c88b90d29a5a86516128a528e927a4ac2c2a28a11194eca18a318253d2d0e917ea083e8bf21aba8cd87494a2d50f13b24e564a6945272588dd850d592fc3c85689b93e66c508410ea6083cada06d2fc208b515e26c4888f26e284a5a8225240897ad615915e8b87b2c419e56a4e19e4a427a9e0634b49c9652824fc9394528c5a42c5473a515)
(k 8 28 0x3a452ca488d2724a48693d1463a54505ea4a6b49e8812c4cd8b1a5e25a6789490f5b45948f2320a92bcb29691821e423c525654641647d0a11cc23d0f10d2344352f0af5642bd2927a2b24a52d07b21a1cc91057a4a2444352f51458c8794a126464868e90e62fc810572c628426d2511a2443d88f33c514a693d11e4b4ac92f161205174ec5949e98f5042aa1ac4792912e52c3187915a55c4bca510d2522a48d11933c2047b4ec68852922192a098e4ac31c14a678a88a115a2a4679734bc2d8428792345e8c915714238852b0217e9da524f4688b10cf0f660c9da4a1369b897831d514649113b13eb18678914344a49298224a464a093725227caf49c058d6945c509250962b4af1175ac51d411463a5450af4a4c187492953c40827d294bc26ccf0e231d15))))
(br 149
(br 161
(k 7 24 0x12d5dc9f8bf1294bc4a55f12251c4f9572de5842944bcc70fa55ca396f16e14a8e9294441ed4b0b09474244254518e8a84b4c733c2a2639bf07b2124b53b14253527052d7731628ab1a121f48e9112d624cab93b45c2ca63a1e4e422c1c49f0fe29ca896b09f58ca38a10be06260c3f99e4fc27d2d12f16c33d3b12f17e4548b9260fe24ca31152be5894d0cf49c1eca521e5c8e7)
(br 170
(k 7 31 0x3398e60c4f8cf0712044b48313d1ec18cad163504588a32e65246088ea2a0b147545296534a392f088a1263c6494d1094dc490c1a76504c395f2e65bcab9472962c49794d142515610930fe2b896a4a16e4ec3f8cf366514ac89dae64bcaba52064a125ba7e1732dc4089b98e57ca689d9362444f87f43c9c86796b0c6938e7)
(k 8 25 0x2121cc28c2caac97222a59413e3258b5b45e89512d6a5091a22121cd491f452c9fac220c29251c949612a25bc9b94d33a5044a8a556423a3995d2522524756f17330a5c8949468488a9062964bc949512ae5049f94d2049289ba1e5088e8a51170a158d090f66cca38a311c23a4547d1725349c98e12f5249f9510b9444a394129a20c9492527a2c49c8b20c61a706528cb289f1f4d9b1614c45c5651527a5345cd2924a4b4930b11462dc528b513e6cc3d9291ac455390d11421ac4a52f13e4e4731ce20d4516525a62c5f8c5af612aab850a1e5149e8b12720fa328831ce9d82b44199e51452ca31624f527)))
(br 157
(br 132
(k 8 22 0x33c5dc732ea5147916a22e8e8c1aca5040f223c278e6978b185699e5f827842aea554c90a50a533c5e88f15c5cc2352925e2bc1ccc716a0f65e896a964fcb190d26e64c2989b25423caa9590955845752f14259c2b44aa7e23ac5856a8a25e4750d12f13719d171632ee53c8790d20c1c4b08c91722844d8a525e5152906727e2fcc724c26c1c4294cf18e418c109618c2b8d639c1e460d3d2822f4b894915943431839a9668c8b88bac60f28c897a3a11d20c6b2dc25a5847b2ce234a490d19b4bc20d410bba4ecf993172514204888c110a6048695128a4bcb884697e504c9a5257c4bd3707b30a5c4968bf4745949316116e434938a558c1269b9112924f48ea2e39d43)
(br 135
(k 7 27 0x1164dc5e8952ea52cac8c92ca2342b29493910a4744194b2c217d7317e25c2525792623a4f4a598e2d43288ea860ca488638971263244696926e1c46093f16a2843e9752962fc810a515e20ca1962162254a18570ea2441ed5910a3a45a8c723c4a48ea1a1d21e4c591114a2f45395926e19324ccf86b1162f4b717e6cc418bba5231ca593611d31c5788f12e5945f8c911a2c4868c11362d5270e903c94a3d8b51625c8e7)
(k 8 27 0x13620c52c8897b37a6ac4b86715150c4a4831ec19ea88e95145454d25e22231d630e92229b857a4a3042965288312e2c2498911a23045a8a103d8f25c84db4e32426cb70e93164784f4b945c584748bf12a55c5294b2bc52c45cb297b2ba5c5630ae50c74a6e22ea285cd1113d25e24d431d29485cc7b14d31c5f9630cf2e49b89b1373a460a4e2f61c4a28e91928e8e74b41ec928bd1222144696325e3045c89b4342dc5ec93a5e4948c9291922fc8688d1ce2c53f08f07d17e1ecaf2224641d422c650f65c92d25219e0ce49a5e0752e4c704196223432854a5e2d4428975ec5145395528620c928af2442c429c7d25e358888b921aac8978b149c2e54f10d0b149c9492a1622dc4b8499061265f92729e4a457d2f26c292a29292327480e6b1a4a4448ba9639d39)))
(k 8 24 0x21e4b42b894a8e4f54f28a594b189727e4e4af93716252ca085354312e554545450955046089493658c9f8b10af23c5cc2e5294dc2953d0a193f28a5ca2a222a5857a5a4e44dcbd49c4449115b0b958c5a8952ca1e4aa94d2925046095127a4b49b8a54bc5ac57853481295190b92520c3a8626c3892f4a4a28b127e28a5249f87514a11cb90d2972b1a4e4f4ad85494507d5253913f2c650c5293d57c51452a6e07d4dc5c9112824f4aa8792522b45288127e285710a2a4e4fcb78a526e57cb2ad62fa594aa8528529721cca18b8a229b8af050a52938a19374f50f04da525144447d4b51d))))))
(br 137
(br 115
(k 1 0 0x0)
(br 103
(br 81
(k 7 20 0x2d44cc408bf14b1d44525e19c49c3ea560ea20c4a8812824d8919535bc2748d1451ec5ec5ba522660eca9109252284ad11e10925a49cae94322aa285290215a97896a525e849c50a562d4398a922a21ca98a195a5e48c92911a8d815f46c4287a27a5a94725e48c9595264c58d6f04f4544d8630ca28a5fa3a10223c91)
(k 8 25 0x4f11961ca192535e10a4948e8c09722c65b8bd0fe2d46050911d16a0fe928b907f4245ba821928c86495117ab7a364980b55049d9a50951ec5e8b70d25948c92946c934b4c995d056a3653cb589991e21c4a8992860ceaf89996a5648e92f0d651d152462765f97b10652c3249785e99d0f623c509650961d461c5095a29416cb902a4a5b0e6485f0ee0dc4787f14a39a3624a5fd5f037b0e2eea595d2dccd86497e2764196f2464d8152388fa2b4749670c608c238592862843d88d97207d1fca50b28fe1cc5085d12a1643a8c908e5cc8f0a51ac4a45f8c914223c8316a19d27))
(br 95
(k 8 26 0x998b18958fa5bc94897a665199b07d20c133554734ec5544ea1e27625625a7e12e2b4b18568e62d46907d2521cca387b2664ec878b614525d6b04b23a5bc4685915219cce90f16251cb912f276584a299330e10f4ed5713f58cb78570ce324848832d651c3faf20fa27eaa90e17724c979172de4fc3388710648cb587f50c604ae91710f5e424d8b115252a992328e5783da4e2be0f691af628a20c8e8ad24a43c55d290f65ec55d6b15b50c2ba9db1e0f6578afac6276bb8a092945428c4312b45c2868b93b2aa1bd332de1fc214568a32825144ca4616ea391624613f1f54752c4744a4c928e4cc4a50f25625e28a9189796e51c43d5322a25ab284093228a24e9490923a24c4a50f10f54c48ca29272b24cc849472be15d6f129454350b12d5550ca2e49b)
(br 91
(br 73
(k 7 20 0x11c604d10872b41ac970974ec54c5c8e94ac285092aa0aa54c4951b3025943288d90a6484cc3a4b92b55d1362524ac21d6313646cbd12d22a46d9b08b04f11625668a36574058bd136af89e933286474ba92d12e4ac508b116a554459152ba2f50f012c970be21d6323623625d1d2522bc3d95513a4cc3a9460478329928d88db3e544968972bcae9870d14cc46c7d11b25ab18b188626c9588521e15c83)
(k 8 25 0x11b08626c4b816210d3b16a464b291d26c8a925286878af9a20866484b8432222e44448b23645d4b06091524a1cc8e95d28687859152294688a291b22a2523a84ca3a274a313b0ea458d61361928e92912d4548d94314645caf08da822a6b194f28622c57917222474948870864ec478c91360d68790612e21c278504a3252264a195527a4bc4e86914a4ec2cab6146578ad19243c454570bc43c9495d2a25043d94b25628223c8e95f51497a8e2562368788d8ea2f443c52a5228e568a39061ec26c8b09b2e44a42f0a592d15a58c8b8576ac4325e1650912525e4744e90913d2e48791b2761162b8c911e9f851c9b07123c9498b0e615a978a585e0e29d8229922768d84791b67426c5c93a50c8ba66047a66b092b0e646caf94f09b54c4cc4f0c9274688b903656ca194727e43d83))
(k 8 32 0x1292f46488d2b22c48c91d24a6acc18ada824548490f0a34f456c8b2ae4fccb87f15b2ae4254714728aa584b44793f27a49c528318e6ad87f16a69cd589916221c4a58b1a21f816d5b0fe494a594128e4f49f90954c2462e49b5ac26c2743f1ac99826d2919254c4a8a51622b68e91124a192969830d65cc9f88b12e2d460887a4621c68a7621e8d86051b2fe61c9f95725a4cc252a9a1e152152254254554bd09c610a21d24895122215a689b7161282ae830a7e55c4e8b110f0fd3b16310f2e52309b2366fc64884aa6b789d95323a6048c9112d44942285497a1722c5230d22d4ae9091a24382c2a995d2ae9490f27e4b4998871068a862d3b25c9309da5a4cc508b118252d17)))))
(br 141
(br 115
(k 1 0 0x0)
(br 139
(k 1 0 0x0)
(br 81
(k 8 27 0x23a2a45291931c2f4a081a95a544408939322ee5384ca3a2844e4939a223a4283dade1223787309314524e6388323a52853a9614a1268e9521394755f48c2bc48a1208a09348d452965d4475150931d42f4a71234342f4810af23c474a51424acb9099032a4663d7117a49c8694b22a534b116a12949c968b93042e4608a2a1a22c568a116a4748704ad45302214439252dea09152324e44254f03086527a2643c97a424c195e1552f5291391671151d08a92d0aa234a895527e514a09750968e9330b94ac12c7310a2665282948352cc19a20d62de24c5c87314e5d458941474a908ea728696e1735449195f2a61d49994b127534254ad1232444696917a0b516e8e854aea2be8a95524a5343a8950a54244d8218d114221cad07d25aa7895a9614a148e09092f42a4569331094ac9399122aa28a8852a4a1d4458a130648a8214142561005e4887310e1c4569528e94d12a4345e94b16a9c9190c74a4cf)
(k 8 27 0x7b0a61ccb1813c7b3241accf4ec41863a820cf31c478a52aa4ac419632729e863a9e2b40e28692d0c21dc3385b14a2f43183d94e2bc5692a45433c63a121523785553d0a51524e4aa92521a6389d22a246234a08c922a578ad14249816cc921c5a85787930421cb906b2564f41ad2310ea283187506343c438932120c657d671722b4958a5a8217aa786088720c4ed332dc5c459ca915a23c5a8b90871b42a48121a1f450a3a093494b196d11e204a288c97a2545a8a111917a48d0d13b4743055f0511bc529271724544396214a204288830812545686f182212388cf1722dc33c8728228529))))
(br 132
(k 1 0 0x0)
(br 142
(k 7 28 0x87a2a33c9d99925e4f49b8552ea2942289ea221364ec58a4e604a08852aa292a285c95208b43c8aae2172518810488679522b4238e90c7434508b514516a5c84d89f2c65f86391605b514a892714a494d109397e3584d902519371ce5ac8793b48c1652e43a8459322944d95f14239c31ccf28e518b512e43cab88f2524dc5b93b4b409931c5391526e25caca5a49c5fa5616e9f8c9)
(br 95
(k 5 12 0x5786784c95e93857ae224ea59471260e6568739161265c81cc6727c50d2b)
(br 115
(k 1 0 0x0)
(br 99
(k 6 19 0x25215e1a9412b619c239255544983e92224e56893a320f6515710932e4458948a5a8a4653907d4ac88852d5528a22d0d)
(br 100
(k 1 0 0x0)
(br 103
(k 6 25 0x12925e584af94123219c9197f2e251caa93727a4e44189301cd152e5330a34ac8692525a1fc434a989125658c252494a35149c9150f64ec5c97a256434b5)
(br 82
(k 6 24 0x4ecac86b0f619c548852c655ca58811221fc4b8b116a45c9192f28a49c28a919271522b4469412a22d44887313a2c44092f2b226c458b928c9593f)
(k 8 32 0x94a8a2520c621a4fa8a0cabb827d231cca30735b426d6b0bd0ec2f55916e4dc49c8f13a57849c8a95527a4649692512a1d4b58690765649b8c627c4e9221bc43448d450e23d91725e28a6886094b3361ec1cd2309b43448d4314b5ecb595f26e274254d114b20c408570de45c4b92f53c15e12a3049f0bd1363d88f12329c408992ae2343793f28c3495f25e45cb596d2b23582465e94623c3989d24c05ea46434a30ea2544985e8a70e624c3a8951944e88f0764dc8b8b72bc8a89721e4fcac96b0d626c8712321a4548b048c5e91932e23c9f96b594468b713e43ca688b2ea4343a9172b24a4af15b10f11a182949452dc4888712628e8892707b1264e49f12729c9f88125e8a97223249ca29292462444590f1729d896893a4622c3490f1231324fc8798216e8a93705797a8c857ada45c9796a0454552b))))))))))))
(br 135
(br 105
(br 139
(br 107
(k 7 22 0x444b08b092a2940e65692922a6844a8f22c2444713025c45086b14e2525985696a26e4389e90214a2cd2109903f926568b50ee18c5988310e1bc5382b0f65884c895089294a194f10e132848a90a529c5088891a60c4e4b116b4949a858a3a2da53c4f54d4a42b4294598f690a3626a214578a72b224d0d0a51322149d)
(k 8 28 0xb28b34eca4859a425649688b2721664c85291a1dc9a91524a3443f89593e0f22c4bd12d24c9b811224c5a8874844851146c8a89ca4a464a49592660f64e82ed4f2665748a9192b2444b10bc9592ce4cc3b8b30c656a6e11ab19270d63a4af12722212c2e8731761ec408850e222c9594f2fc49c908bf0a72cc359111d222c95a520911cc6883296255c408568a11622cc7b0795bc9d89da424a47489a9251432e29e8bcaae4b4495291d28da3a0b32c45f9672b249d0d087087434c105085787b484b086f14e292a986b0ba204bb12727c5249916609f2643d90e2224ac4f9192ba4b4a495926e5e88883588746cae971142464a491d21456421d3d30426653d1b2561749395d2922ecacaca1822222d53715a5f825640a36244ac9711424b48c92a2a653c9689933a62c4596b1534dc958c14a459c4ccc143509))
(br 145
(br 149
(k 5 16 0x2a65dcbf89526a4549289d29e4a48992113e2c45f8c1)
(br 142
(k 7 31 0x2c4990d629cbf88b2765ac24a639211421ac3f8a750c31c318870de8882149d9514f44f4a52424d4b596f143554484770ea0d72a25dcbc87525a4855b27660c3b93527e554b79a730e5ac5090e57c4f458a9e0b32c52546c26a2cc99286284458a72924849c8a52d41ec6b9430d62b43887d1422c4931d244c2865242c8690ea1e49e94f2aa56c4698e18e688a70e22b44092116a2c4bf16b27c46d0d)
(k 8 28 0x59a42454928bf14211c4a84b1620c2454949321dc1cc9f14e2b64384eaba0bf17a2ccad88b51c9c87312617c8f94307b2bc3796523623650c4388db5a2869c91f12d1f46096531c12a4d87d24259447c5f1d22fc9cb2e1660b31ec5f89b31c1ec7d07b2042956519c5945949929c28e4e86115258a760771ed5308fa2253c7489f10254c4a9220af46c9f9291224950d1291672f2554a7a9a56c2b54322a5fc4a4e907b4444e44e4c70b64ec749511515543b9331364d494ad627a488ca85fa924a50d49c14f1ed250c61bcb28570e65d44e9932fe49c4694310248513094a3622211b14496aee29cb189529e49c548ad0528f653caf9550ae94888a9a2ee9c88891a4d53d2922c48a90d09510e53c9a92d50c2bc3f8810ae4d48a87d0e6284548a716a1c48689d1771622844e8a70ea4a49695129a2d49a8a946c9ca4215a15e888b121a498b58b10b146cbda4a44cd7)))
(br 157
(br 137
(k 7 25 0x9690e28e4d9552ba2a4398bb15e474b28a508e35c55c5d82f12a4d4aa9830864cc8f94308e2d4258b303d93d2f6a89553061bf10e3daee2bcb593323e63cab88f11a2a45a9ae4fcaf94f0ce8d85d85d94a244b997b1123444a89d1364fcaf94f16a2649991f1bc21c63)
(br 61
(k 8 18 0x3a423cbb0a51d2578949192cc11a2b85d94ab082b5091112944704710e5f8378bf11a8e8608ad1d22fd6513a16f444b11192ae3a4238bf29e47c59aa608d2bc6087d13649c4889c90e5948e8b119c2bd1b0b12322549083aa222244a48b0b326c2b49d1112142c4990b321c27294ab21764448f35c15a6b8811323a44a8b113a2fc8d92626a11a4a82b90e2145f95911e8685e848834a3a144485612364a4ad10a2425489091b174235390af11d4e4bf13921c26c4698212a4845f926132234b08a935a4a44a53914f4b4b589caca24c86ab212147c21c432de584498c113609e14a3c8872ea10e5e83b1063053d10a2fc51cb30a54649c85d444c7)
(br 96
(k 5 13 0x2ca2fc2852d08a4443790d2422b25e826d2122218cb1087244a98bb)
(br 86
(k 6 28 0x2548483b2ca4741ccaf0bb13c298278b61ae4589b97e3442bcbd09324424c9b0f20e924c630bf12a468499620dc4185a8511a22ec4c8b12525383987909220c484a71a223ca511d19c2ed270bb51c598c7)
(k 8 35 0x9484ca2217c5497723a2044788b0ce2449b92d06514a4d4ab88896a2444e8aca6e2f4338ae9ae1c45496514225414a8888a26e7486b976498498bb0922743383c98e16a2e8498c64d4388d117e9081c44e9d2424508811ae1f4488d117a26e5f86b8e917e42874a422226384da6a1d42363c94a2b82d4991d2588638a51762c49a8a11a22648d0931774845f8444749263a84c8de18c468498fa236588d10932ec564479752f42c45d88535c4894724e9c8b30991553025c4458a711b2cc2c8bd11b2c4a385998e15e23d430992a446c588c753431d611a29e888a5a434a495d1514d42aa8da521614256524e1a42653911129a22c2587d1ae29c5085994a2c521069254ac829d1b26e7485a89b9d22749490d1a231c5993511446c5891a17a1394749924e4649490d2fc87)))))
(br 141
(k 7 26 0x11d1022144789514e5d831c424af0c74755316a27a53d570a6a7a2c4a70ce11e9b9260425532524942f9262948fa7a4fc9589529a59c998c71664b4338de0c717a2a4688ad30665cc39674f4608b112a5ac598671ec2952126a21c6b913)
(br 79
(k 8 26 0x22224a2bca79190573a48f874a5a102ad8bf27a4555309607b2f44dc409d22cc608bf4a4b1817654c8f29e939371532d62c49b93317e409632b610e23d471664d81522c55314a4cc1d22b9254dc90854a52222a3976264568b51661025f8874741d2a787490250c4389bac6252998575ec4dc2845488e9d22944caa612c5687b0572f45984d97e58c438e60e6b08a9943266af81e5532c2464949630bf4cc1ecad13625449d210bb57d09091212224438ad16226cb08bf182458a192726e2fc9a9614ac10a3d93a0c154d0d)
(k 8 35 0x14a29c4d9270ee24e09c488712ee0fc3285726e2743a88354cb195b2be23c998d11663045f858a2631c51c4a51315a3045889d18e1cc3192723e29c1d9330d654c991532bc6b82154342423cbd04c8c118e4a431a8e17e898ad1661d4304bd2ee1ac999530812ec5b02cc444af24e56d432c23045092911626c2ca92a262b5471292fc44d7714727421cb10e62048691f2ae4cca98939763d82952712221c608c717a44c598b11bc15e5849a83b0962049b9630b6304848631364a5472261ac999530de2b45d91a4ac1254dc5297605d8f29287529a6543d93508f4742c58111d5b42d66b85b04e11c53ac653c42844435d252ea4545d2c65ac4e8a71365681e45ea22284a78a711e2b4a50b113c1ec928d615e2b45d88f2324a8888af2d444423a889374f48c94f2924cca6a1223a15c9b87714e5faa621c93))))))
(br 93
(br 157
(br 115
(k 1 0 0x0)
(br 91
(br 116
(k 4 9 0x27a474aa839aa611458832aca2425a937)
(br 137
(k 7 24 0x17516110d26c568a1212bb849860b0a554751211141f46506ba4252890a6a2d45555905456d29e5a45aa364f59b08d95a2a45746916a2943ea8612946d331512aa2ae9eaa621a4d4548a132448484a5659455c4b9291520bc68865336212a18c14b423c5d426d611af1c51b0a52b455d29179345191212ea15a5d4aa93d544215790ad1a42a5711795a454d19474584284d70fa1545289095a4acb1)
(k 8 30 0x1e483256464968633362aa4d446c8c89714a5b4435550c129c568568ba14a8b8d12e6444a4a964ac4452d54c52c9ca662224982d4568a5444389511822eeb0957052d112f2419350ca324568a911a1c44785689e55c5e55f2922aa57835955104688c154c5544597911e23420861192584688c11261c4548f62122e8a6a669e845c4f51b2ae4acac8d64b56511115a2949989b9ae3251d02945aa36324ba871182194ae8c72d2564959354f40931e48eaa6304b8949424969651424349ba8623226a8e91111d2d49997506960cac87d099a325292b2c45d42da4ac5394b5cc608a59064d83e9621a44d4af0d60d2c185a84b8af136ba8a714947495a1229a5284345a8b160c5299b0c66b85089a97d10a1a45451d2b49586508f344538c11521523e85859b142528474b085d1a24692d26a9b8b09d12c423a478a52d42150d50d21)))
(br 116
(k 6 26 0xa51cc3789b0d2484458611821c45089111b24c2f8498ca58414a539021169b8529725dc4748f0af49c15c9b8a51d42f4379132ca28460961172204458911263d8bb93714ea38999272aa474b1)
(br 139
(k 8 26 0x428a5604489392d68d95b26e284689612da55c9595d26a5245d5191612fcac835cab8af0af234848a746c46c529270fa58846d4347446d3948417a429353044f460a5a14e04f46c3585d15a6b94b2b211b29cb326e0de4987118225c478529793164dca192b0d21bc359590a514e9089e91a8485288b12a25c5e86b91e1c4b517e09546cac93918257447816c951545a96211e938614ad1661746897517a14a12a5658554c588528f6304af0a52a62c4b944446c4a8852922fd0d)
(br 61
(br 100
(k 4 15 0x254608912564a4549572724745891324e25c42935)
(br 136
(k 7 20 0xd7046a122b26b91b232568970fa252578bf1272e42124a87117e1d48c8c11222e5750d715e498499472cc1ae539271822444989717240846a3a1ac2352116112724449cb9232474579852c412aa69752962c42366b9294844a42f08329c0f24997229e3e8a182b88e2e4499a514c4ac238c60ae54cab9771720cc29d751261f4378af15513c7313d1ac5351908308b236208b91621bc5791d2cca5)
(k 8 26 0x272588a8a861a450d492b24ac1ae63a42142578ba8a52865456117a4a4244898812965c4508a7a4214aa186bac21c4242ca8b92a6a684ab2212153cc89791754f438a5a0b34a5551214d44d45d095142244bb88f0a11bc468b91cc18e8c8969ae5549a9791422356512d2a2554295294742325ea1a11e1212ccbc90d2aa174a687117a5cc4188f31c2b4508de2e49314b2429c85d44094d1169a89094a2cc368931522442cc5510d254b146c12a5285d2965ac378a129a51c8e9771712b24f57511e44c4988517e2044b88d94d1025e9650bc921166104288a12e2584a5a36564358bf29d0905091a244428ad242204968a71622ccc1)))
(k 7 22 0x5712135c8c84085891d2422bd6b02eaea478a790a09c398b50c767c2386bafe14f35d434444a4569214e427a5e8aa85c98e198a10e2244589af0c760d1b0b91a70ae9b863a3634e2997f2be0fc9c85f1222943789e15a2bcbf05726e1723066b89510a204398298ae0e64d92b444475430ad4e42e44297e12a11d2d03c8ae17c2989e0ae23d1b55c4842151b44c2e442842902194508c721a44c97))))))
(br 115
(k 1 0 0x0)
(br 139
(br 89
(k 6 23 0x295212223d9391162441ed1d0374241ecaf0e623a2ea363246085891e56414a8d88f1021bc849192f44b85792612c4f8bf)
(k 8 22 0x56a6618250d592122726b88496e14d4246b143272a78a197512d2fc84a221ae4cc4cd0921a4981e4af12ab382ea88a5635cbc96721a51c4ad4360c59c8f07b111172a19572724dc5788f2ce5e4a793523230496a7a0f224cba88b15e2dc3193721a58849d330d72dc2f5431625dca78a510224e4f51113324e949060af2c44e53d4741e414d3708549c5b8651164a460a4a4842ea2451d12d294949612220b24a94b0b0a9e54c53543256435090a512b286848d61114f4a99692ca2844787d2564a48692525a4d5830908d115a1c4bc8a126e56c5a89553c9a857aee60c8892b2c4474bb90962c2145a8a13064d4968a525259d33095095aea4e54d0d6234b698323a42448888af223ac783ca6e2862349a91d1062847108d2724a53309ca9e272a196216150cad8a19625dd2135c53c1e4a52e51b))
(br 91
(br 137
(k 7 25 0xa9815ec28930aa5443f25a35c428a108226a24aa8a3a564a3abe25c27e52ca1933153564a115f2b42b5470aa242208711a23044b8ea2a42329a92128e288689472f44b48d9471f44745089b2e28689094a2868484549aac22b446c8512b126ab854a8e2b2648388850d214254a4a0e2454608a112e5f4578d124224cb69691f42a2aba3a4b4474c7a66147484a50713a529)
(k 8 22 0x12907906529a67435d8354c6393329e9588f1095ac4448312b24c1534942857735c1e51105e9714ac5095d2d6525091092666b464abe2566386511e4355906b4d44951d04ad4d306124328770f66b8431060fcaf91d0af23cb1084aa64b49b863a3a435430d7222908a69211424cc18c4e52124a4b51d093116234c788f0d69e8bd14f4a4a598313f30666c5349311a18cb294307954caf93323a848aa8baabe9a84fc8307954cb288d17729e1eca50795ac10c7523a4d44844f1772b4173484948e62e8bd1622124846311150c999ae8d84984dc7d09b1264642a86514e22c568692724f5290e22c45483e91e17954ca79432bd1d07d534b09d208f1e4259350ca29c5a8a918e2941b84f13656c4288d21a5dc9e92111d2c547))
(br 96
(k 7 32 0x3ca6623cab93d54c959432ca1164ac9997111e8a894a1a0a6888a7a8e484929091472145e93e09127c9712b57c434848490ca204958c61224aca715a0974cc3d96617a588849922662665c9432be5dca792111e424af0fa46c41913)
(br 132
(k 6 22 0x12911b4ccb38a71ae5fd532d6464869432924dc9392d0d652c5aca18a99750f64986b2922852b17e48489947)
(br 137
(k 6 23 0x4742f447474c6ba6aa895b29e4f44b5711535a44d56722a24a958a992e4cc9313d2944d49f8731ae4ac9994b1728c927047a4a5c4b29752c24fd4711a3249089e93329651d29)
(br 107
(k 5 18 0x8894327a2b4999494ac9a8af27e4b4b6895a3259c4790d12b4a44951d)
(br 149
(k 4 9 0x29e0711271ed112b22849f26a46d53)
(br 172
(k 8 34 0x685374744d87915e5744a93f1a225aa49952e22928a8bd13723a1ecbf93f0f22fcd88a917a3449c9254a49a92129a56c524ad2222e21b45487912a2f49a94d25a9e86248f2724448e8ad2ae56c9ea8e1534dd4b074aa61cc4b8a515a20c599350572a64992122227eb5874b0615ea695b0af1942549993f0a21d4388792422b4418921d25e947296a784a4e95844a55f0a89d22228e86516a1268a8252889d2b885aa9a266af8998ba2fc1d28aa721e423d4726a4b4b918e43426e8e89baa61fc5f88a94e126af94d28e584478c721a4d490a8613e6488d)
(br 163
(k 5 18 0x2542bc8f22a2f49096d286204ba93f25a584b293713e4744188d)
(br 154
(k 2 3 0x27a8d927)
(br 169
(k 7 25 0x2ee5543aa3a5348c9a72ae31c538abace4dcb69152924b49486b10a2549394b1370911725843484a95e2948893e15e5884a527604af8494a512e99857aea0e22bc888912724b44e4b14744cc969020fa26c5a8950de1d4428a725a1cc94881154444525515b44749b92d4f407d12c579294749686f4fc4e45395746c2bc4d89ea225e9d20e623a538932c2524b68c90fa5d43288d16259c49c8121a24e5c9371061fc478c750c2b4bf)
(k 8 32 0x8a9331224b4af92510a2843a9672ca0ee5289f97924229246d370770e60ae4996525aab8ab84e2ee23855c7760c2364dcc1a9ec38bbabe2aebd9670772bc2c48f13725c53d3312d0ad4445889727e5255503713725d5b2868e89c91d26656ca19671ec2ae5951d15e544a594914f4a4a703b8450aa1cca510a4e4c39431522544887510223c50caf49c1ecaf8b11025d44592d2ca23c49a9a2364456105252916a244b495f23214a9e9753a425293aa226e928938a64e453d4d25a1545cc8b04a9d253c8895e16b27a7484b15e18d830710ba4dc5f89514a2149091111e1ec9304d9d2ad8748e615e2e43d9772424e44d8912ea22c2a96d10a49488a962cc1392e4969d2a185cac24349f1332f46488d))))))))))))))
(br 149
(k 7 27 0x26a6b94b26e126bb96b12a4842ee6acb28949421942847312965c4942e55527e2f49307311c494590c0aaa8d852caaa524cc7d08524a6b96e5bc35c9d92919d55c608bf2ba4549394b54c1cc4e8b524e3446093b20d1314f27a484408a91822f44a95f53424cc713362c7392323e50c8b89f)
(br 79
(k 7 43 0x252dd972a48b132a614439750e250ca894d13a23c529372c62444089ba222725391f14f4f41228e89d15e2dc8887f15a4f4b32ca254428b52324849292d05c9829988307349c4a45c97a23a64860a12344252609250ce5f84749a9396ec969431a26043c8430ce074a9e67dbb28647c2190d56c31859d430fa4cc4e8952bc1336ec7b26c418b38bf24c3a4a50d623e45c968571261dd772c664cb588b24e918e7)
(br 89
(br 115
(k 1 0 0x0)
(br 141
(br 142
(k 7 17 0x29410a8896e59c919211d30cc90e272276a89524d410e2a53b2953d16e2ea9089e9726384d9422b62649a87f26624caf95a0ca748548a52ca4944ca2e0ca1fcb1010ebba7aa8842a76126a986ba2615a5b8a8a12246114a1054a728b84d442a7a2b49c90d30ac08c0a5217d544c08690aa2043685d0fa29c329391522c5213244e4b5)
(br 88
(k 6 13 0xbd27217a9d85395245c9088b08b2dc54c1a93a13b4648992329e4f4489172e42551103e92522e1849e9111165b94a26a4e4a796524a184c1)
(br 52
(k 8 21 0xaf07b4ec9682dd614643784885e9ae8b96308c92926ea595542425511035a96528439721724984944a935252104bd18e2522e88123212a888608991365b84c8d62122725792613b22e428ad16e3049a85d2464b49293932416e30911294294b94f42bcc593527a1b44d88315257c26c8486492616e5286493548c2bd175dc35d2513a16e274c116a9084cc615654ec868b524a5542dd090b74d4304b78bd11e6cc6b894a3e66ca785b0fe56d7718918c584489261821c4a587315e1fcb7881122a9a26172304e9)
(br 61
(k 8 24 0x23e44c31a43a9e2aa4799708e56c9986f0fe2ee1524995b26650ca693d1134b421d0d07d4942e4a509d444b704395e5383053d48c21ce91132542e44e4672ae4cc9aace07553c8697510a4944446097a2551705b8873243f8af14e5b48b8a52229082cabd90d28662cb994f0fa29c5b8b93222bca58595932fe5449493925a2dca79232e606d770a194a4d44d8a723e90a761722e8990528992462544db564396731c31e2265ba766dc4391130e17a2aa8faee27a8b96713d0aa59cab95b0fe54c359820b72ee64a422526385b9c330e2428b8a52265545c8c731259ca5a8622631c8ba668484888492510a4c84d95a45c2e8a12421224a8a511622e294a70912e44e84d81b12129c44c9d14b1acc58832dc15a9e94313945c5786b2da55c849131fc48c47d53296424a78a731cd7)
(k 6 20 0x35c16e52cb392335c5e8a992a31c6088a08a2e835c950d6ba891095095132a988f2bc5955f14b2e454d131170a9a9a4d44253d15a1744a91111145c968c0a72228b7aea4a491a762a674921)))))
(br 137
(k 8 25 0x2c46484d50d11e26a25a8a8f60c64b8450993242157510221a5898217e8e965073142294589ae0bf1aeab95a0d22c2609652464e8c499b09d90e5653514757c4e94b0c390ebf88f2ee11cba93312eb7847455d292dc8f93528e1bc5689114a35c398af0fe16c91aa613b304bd05b93d2de2d4af98922a59cab8a54845451d2a64fc99860a5a2f42ce45a6a276204d70c12429194b50c52c12352d292fe69c3995f21c48d4313a23ca98d72ae25c4d452c9489d51c52d7714b54c39894a3a47cb70c928e54c5e8de2c227a94953232bd84e833a46266949261472dc529a730662d214942863d8930fe26c8c8972525dc3781f4529154a49f95308a50c8faae47413a26cb72843043e8a521c488811152c45e9232e4172948bd24a484e9)
(br 145
(k 8 21 0x12512912d4f4a696335c8e88ea864845890d1162d4474bf14a2749d8b90af13617a9d85c9ae19c21c911162d44289907b2fe2c4a197e59422a5ca3a27511053d111ec929650bf15a4842a242a22454265490ad2a42b4c912124d1d13d13b4454d0990851843a98b2c21c44a89e95a4444e94b0fa9c84c91124a52c56d4f5dc1ec5faa624a4ed631726385c8a529e74820c7b0d226c908c093909b4a4c19750de284748bfa96484539174ec408b90996242bd5313a2c4c1)
(k 8 25 0x1369d97e4c8a916a2f44094d1422c40f6a89610652c41ae4d93a136638bd1425b84d91e1ae568928bd15a4885fa86252214c10b127652a6613353c2fc9691912e5dc8f83da2e4f48e9372ae9d8a128635c8895e0a516a7498b13607b3a53b0931d4a395328652c9a894858a664745094f11d1d48a8a90e61f4b71333042c45d17a5c850cb72521828b91d17a2b43788e92623d09056a765443e943153424578912ee284588a52224a92113925225c2493d232484968a7a6e4945685512a2142dc6511e1743f96516a2bc87)))))
(br 145
(k 7 33 0xbd26610a4a8549625e4b089e8b132431c931251f424d2d1421ac52cd10509928e8e90219ae2843587f12626a6495f29a4b52113b3045450d1210d72bc732de1252bc52c379ae3049da7217a294b546c1ac5897251c9b23e50c5f84d851d254a44956712550c26c852e221a908569ae1bc74a2649ca48e7)
(br 115
(k 1 0 0x0)
(br 139
(k 6 24 0x5242c51d11e1c4a394d27a2749b8810e6294889272424b48c9250b646c4e4a39432225349e8852ea16cb291926e4b49296b23a2954f0931720f69397a17a41891)
(br 55
(k 7 30 0x3a55d1422c48c9110b64949b92126c16d632723042d4609592ee174b18730730f65dcac8f204f0e64cc9b2ca898b12429d82d51b28e56490a1217a4191d11b3441ccd707310c2764cc9b1a24b88993523a2b4888a71064dcc18992422c45a9630c61ec5e8d11ae8a88e89b2b60c29d8b121235cbb8732c62728d889a6651cc187b22c4285c9525b893012ed58928e65b94d2b6244484a70fe24c9b2722f4608a912a5749388528e648c7)
(br 137
(br 163
(k 7 28 0xc14a44e849ce91611524396510a2b43b8b526c13d571a21d25e84299221a4588f14a09297516a8688d2665b4b29551622bc8c91d1212b218c8c8b1336594b491d4542bc4eaa65e49a93d1152c25946495923c48494b021214a4610aaa525c95d1293a49b1525b943)
(br 146
(k 7 25 0x11d24c4d92727e604509212c23446092d26622c9a94b0cda661f4528a91292368e93d2ae10a4a43eaa6302a189a9336dc9688da7e62c0654d5973125f4c591b2ca2c4435952c254c549571ae1f45294327e4f54b22a47cb713f26a26c9e9671ae1fcb792d24e52c87)
(br 107
(k 4 10 0x50c4296e4d4b791521246499929)
(br 147
(k 1 0 0x0)
(br 179
(k 1 1 0x135)
(br 187
(k 7 30 0x1291292ca284ae96b2c24992d0484bf3165542fd1d252294604b906d15c8daae10a1322145a89097e184ae926278b095234446cbd08513d29e5858165c2f5934ec4a4c122a060a765acb194f26c458458e69a88315d17a7484851b0e6594ae9692125548a9291c14f44b99b2a62a45f95927ea596e0aaa769699922a4848695f2b208d96e49a521dc9a98b182475832de47c2d87f)
(k 8 23 0xb117e9d94b1022944c9650af2f43f8771a2324c488d96b23ea989707b3055726a18c07aa593d2662c23a42c51b09b2d446d652aa2369689aa521d25d44c8c910a2fc54a3a13653c8311b4cd3b11d2424b49a9151525744cd5129620c4d45b474a7613b46d3311b20d9712923a624a88b12325ccc591b55c5553d57cc191f0c793d2aa2a48a93529ed595b23ea994311d4fc46c594a995927e555510855849990d2422aa948a8a3a2d4544909294d44d5151352c421a54c2c439a3a455572fc1e49a897284932dc2362669a9571525b8833065bc8f87f17e09c2393f286181172214b72325748492113a5bcb082a51b4a45a85b97a3a49361c4845888da3a5649688e9525748a88692e1fcb785ba3e0e94ed29046d432aa544a78c132647cb72ba5bc4ba6a52c87)))))))
(br 95
(k 1 0 0x0)
(br 163
(k 5 22 0xfa46821c1e4b7454b91522443a88913a0ea478b510a254529252ca2643185c97a1fc40937)
(br 73
(k 7 24 0x5e888a2a1ec4a4a727a534969192ca214928a50af1352e4474c70ea21452857a1260c54c63ace15326cbd0650b90e92f4af10a1d45285498e1364389aa1a284c1a768d80a995e4da222145489d0e22943d881162234648a146c950434c914f29a4d4568b14ec5092514a8da42172ac89e93722c32a5e9592124549086914a1ac8e88b2d422a5ca861724b8d7)
(br 99
(k 4 6 0x1374ec254830b74ccbb853)
(br 75
(k 5 22 0xb727a174b92721849494d11f26e52c93a2229c5a847a3249496850aa25843892112220460883)
(br 94
(k 7 25 0x162278e92b69d88f23e4949382ae9d8939252660b68d89391e4b55327e2a69c8c13a44395e15ea488ca6a4542dd0d0912049b89397212525a5943494d2e22c4479491825796f26e2548fab212724aa99372ca4b5430b74249487f)
(br 161
(k 5 19 0x171474555111064dc4493d2ca2144a8a52c2484969251321fc408b5)
(k 8 47 0xa58b113924515152a79724fc9e91b0fe2244596524223c8f8631061cc4e91925a444554444b94ec9b8d72bca6857a6a1d49288512a2044c8a51a21ae6485453b01dc2a95b2a258c30972114ba8732b24ec4ca9e534528752222741887d25a2249b27e4dc8f9192ca4946651b0f6344c185283386d2668d91f4f44343591552c4ccc9099a7a52cd70648d11cc8515209bab25c97527a2c4b1860a3e2a447d1525a46492899a36594ad853933324474d11ae1ec8b06b26684822c4b47946c2a91510a2b452909152564479060688c933639936294ac9090862a4588c12d60d746c8c9252924343d8a90d64fc8f88f20c8a8533069080fa28439a3623cad9550ea2149489d21a57490909292276a58a5a6e10a52915054cc10e64cd1b5b456ca99a24d9593063196e01a4d70832665783ba9e17c1b88f0aa4248e8431331cc2dca712119c18c7526c52ca512a16e4387f1528d9271022e4b5))))))))))))))))))
(br 132
(br 141
(br 93
(br 144
(br 115
(k 1 0 0x0)
(br 100
(k 6 13 0xf60f6428af0590a11362296e31c5985095629c4a49513b14b5c48ea1a142a68a688d1d41a42b88d15e47595)
(br 90
(k 7 25 0xb324c3b8d244c358330be35c478428ae14e3c8450349263a86b946254144a10a71268884bc932224f46b9361421464990212608a24c9590a5589e89bada366b9823abe8e86b8931632dcd58678d22e653d4d1375f49d85b8690de7045195b1ae1266796b4f46d46ba3a1424dc6b936a08598a125628c2c69781ca3a5c49596e12622c5099e142a08499020715dc8e8812ad4505914e474899412c20cc8886b1662842847505a2ac28c8b902194a5)
(br 74
(k 6 17 0x9d82ad6d12627a9d9290d216114b5dc2537e28cc69513721a5a52b4c488508527628ca10a10f634c9893f2962152f0736545cd0d)
(br 134
(k 4 10 0xb72145789b07524c8c8cf32a1945148d)
(br 202
(k 5 16 0xe9abe6449e8c71ae4fc295171261ecb38a69512be2768c8b191a4bc95b4e11a2e8468ca16eb691d)
(br 82
(k 7 20 0x9b8428591792b443256a291139215aa094d14d4c48c84ed672d65dc6789b1665053d05b88635839813c6f10c678a895f2dc8cb7a14e1cca786526211a5b8852ac0c639893266464a68ee27a53d6114d2521cca08afa3a51913)
(k 8 27 0x2ee0715e51d2b43e853d1d33657ca598d04a1ecd693b28459d2914515a5fc8894b2c2a885094f29644cad86925e1f541039a8abe99d2324c425e125512be50cb0ada17553d4d0731361e828c9b02c8e61264d8792b4a588b0d26786789314e464469024f414622c730661ac4785d11725e142398a327e26cb707329e52c4595f13628ccf1260318ba1e47326228c5391a22634834a7a0c6534c10899752dc8e93b22e142a79190721a47d21424c644b694b14e8b8cf143474b9860a76544c49612821ae558810f21f46504196e0ce3986b07b1163b8c71291e42f815a584399065095e116538b3018cb72d65094616318c7d0fe05d2b4399190e21f48f0450792b49b07505d0a1114518b32b45792608e5dc598509261cc3585691e22ccf05990a3485083991626c348b309e1fc578a315a6083d88511e1a43e9020930e633ccd88f2b4a8989282204518a71362bc3e87519585))))))))
(br 137
(k 8 27 0x504ab1412229594527a16a9883783ea82b193327e06f49c67a5e26219e97af20832046709b12a20c609711292ac5694326622c5785e0671bca297359c4bc8897319e498a88bca7e52c9994331e58ca294157c4bcaf8cf324584b2837b0634d3b11127a09b30623ca9a82615630afa8252c8a9692a6584c588f09b4c4bb93d63c28a22ace1714ec710608ad63c2c88f0ea4f4529554a42be88af20e29f8a78852ce4fc2c977252154559920d226c23c592d426c1b84f0ee5e42299b27e19c3887911a0fa518ad4bc1dca10af25e8696e0a51bc5788f08324cb30c799e4f44788b26215c4195528a2544bd532860bcbf89791a4cc54d6715e1425b9711635dc4453f12f5e459cb30ab15e20cbb9295bcd7)
(br 151
(br 142
(k 4 11 0xb94f4a291710d4dcd89653224a4cc8ad)
(br 134
(k 7 20 0xc6b426dcc39b124e66c9d95b19b26eb184996312a9893f053a2ea586854d362254cc95b2fe998a28955cc5cc4c563336288594bd12a2d5191611454c4ce98d2fa4644a97329a6482c2a299b2844883917a14cd889522a26c8c851192ba85b4b9a8a254dc95b16d62591)
(k 8 20 0x10a29411a3d87f06f28c5983587b26e2cc5194a4085091e0e64d82945cb321145a9370c41462144d88f204508712445042e8912b40910ea5091110a2c84507728c638b312b29493182046b6e62c8a9514dc6988114652c1046982b0ae3d88ba6614211e5688516a26c53abe4a82147312a58caf93309124c23c9b3826489b8730a723c284932dc1462cc6ba9623c8b831abe4f45cd370a70a326c4796e2ce57d33163146338568a52564c46088f13657cd311508a865079214a30b323c9b8fa1361d8ad0310b726ca509114a8b85389b2d4146478ce378122518fa58cb385722e19c9d8d326e2d42c88515a2e65985991e0851849b24cbd)))
(br 158
(k 8 28 0x8c96e5289b0fe2cc29435c8133c188e70a19025584f08119420c7b09b146cc85197216a4785594e08e20c478b3332102504b524c08a33ca305c90220c2b861262558ba0a54449107316a33c998411ce13c3d89311e1e4544b91642e42e4429024685b9852bc085164ab3044442c95a032922156609026485994d044517694ba8baaa61fc33893252568c891e1292b46389b07e204318771ae1ec8327e1ae24cb512928c35c348812145d4af0a70fe19c4d9173247392a0ee12217354d11106122648b5b1219c950731ac329450932d42c29d885262b282bd111144ec538af1e4276b39371bc514309312c294866d671a459d33002ac22b4c8852a62286889a908a4ac648b0a6e2bc324931372451708f1221a45789b14a4c45984f15a14f54c958d72625ac952caa08359820888f211e608411264296e1061cc9994606926c528b333cbd)
(br 165
(k 8 22 0xa52dc29e9488a59c538b4a2e5b4a6851a4e464cc83c8c91829882dc3c9462ac488b32f42225357108c96e528b8a2e284590418cf2be5183b2de59ca18a722229e8b8c12041422045287d3324fc598bd504b8aca0ca4c415cb28228ee544454a2aa62ca3d96d14e35c9f8c94ac4ad551170a349c6b8770e634c5999e0bd57caa895a4e4d833d411852dc5947b2ce8c8d629e1162844d96a9b815ca99372be444bc8af29a2224fc2f95526ea19565448c9312541e44d9171461ec46a1a16e54c4186315a262434a78f62549385846b2ac4c54114545c2f44aaca9d8e7)
(k 8 24 0x3249b8a69194ec42965266a0aea0ad24c9d9550ce1155107b26e4ec9989160c4ec7127e49c15e9da6209b2ea9da1a13b4c4691370a70662bc2e8a12ca2343890d2ac3d93127e49c630ab4544ed29098ad28b89d8bb9414dd111ce0912f45345046097a198a19754745347b14123a4354f141262d68af9410c12f5910b197529e544bd4442f5290b721a35c4192727e31d670b194a1d4608a128a468b30d72a61ec9392a2664744ad4134a6448a8d2967156aa8a6a325144fca69a72ce9494f1147394606ba9e2eaa18afa660ee9f8418771364643392949ca327623c53855a6e2768b88b93b11e4644d86f23a514a8ace30481))))))
(br 105
(br 103
(k 7 21 0x15616a4787b0fe0b32648715724c3c87d0932245e85ea2e23421ca112116f474898ab0961e49b08728c1a45e8931dc2d44f51d49c199474b892122a284b513621caa931102234a589929c26e598a123a4cc978790792b42e8a324e4882f4a30a3294908a11561c453a563022eaaa89126228a959932760769e84890e484c7)
(br 139
(k 6 25 0xbd0810612cc3a8712964c98322a15e8883daea244d728a0e226e5595a1ae1ec3a9451e44c4a1131294114a5a560d25389598214e21c938c125697860a422424bd1d0b514e1a43d8af0bd2b48e92124c4848d)
(br 85
(k 8 23 0x519932de49d5314a09598ea98850d728c9511f15c46851ae20e65686b8ba13d54c4a9221668e8a109b8d71cc9383594a1d48a96a1375d44896f0ae29c9893b12b1ad5f0b321c4acc10c716a9082f47710e49c5a85694e2449b8d72aa2bc35cb352c2d4578872de4ed130870912f49387714106b2144c9532524c4d701e28215abb8af22a44c36898aca2de0796a0a25192109513257ca28a12624848a9294ac2442aac390e4ac909822563f81ac8515e234518911421851d05112a15c3f83d2426384291524d6b)
(k 8 26 0x23c908b791d0feab85e9812deb394b1460f693848426d514bc8705e9462bc91093a3a52d5316720c3b84844089525e1443e8831ec5e8912ca514af88e8de2765989331c15a9d8a51324443b93323e534949372d657c908c722a2d48e863946b884d8bd15a66c10aad99710e0f63995314652c1cc4f26655cb318e6b8284933265bc939212969589d824c952bc5991308752cb78a35542768e82cd514bc4492115a254a58d7256276488938b327a484c095f1226385994253821d3b083264908a13042945786d2be5d48a945296284518730de242538852de24c8d))))
(br 85
(br 137
(k 8 27 0x362a585285697a22c3f8af0ca254c1a7a30a35c43a521111722745996316e454519aecd8a8aee27aa78a7a8a15554d4316f4fc2b4aaa7615e9384c42aaaa58c908ad22a4ac93895a8a6085e8d759412b3048d15e15c48abe155604428912de15c2dcb324c2dc6b9892ee21c8a96a0852dc5a94512935c5199e19b15f19ea98d71cc514af12230a4592713b254ba90d05e96eb29893241ae5e95517219e47816c57b1e58c41857a4e1141148708724e608a21ae244458a1171304aa8cf15c2bc2bd854842147f1551ae598488733242eac085babe4549394f50c33c1165c89b0b2284418b52dc57926a08e7)
(br 144
(k 7 25 0x2746b8b319e3045782b57735a4ec608ab98119e6489b11e2eeb589e8c628c4193131230a9589da223d8508459ae17c4d8810da1fcaf889042a52399811462bccaa3a0871166dc324408e6ba8452960b73244096b2be1666791961433c890731fc368a30ad194614c115ea086091a11d2cca505195a638638731ae294950b706307333c519ae26c5788e94a5a8e7)
(br 158
(k 8 21 0x6b1722044c8264b32441642b98216e174830a0a5649c3d84f0ba5fcbd04396e4585fcbd2b42f4a31ce0da5784192a14330420c569431264742546d16e30859099244a298e10a2a639ca88e64c4369290a227e4382191e2624588d08d2e45ac910b533c114a30b50332f48e9020cf2cc568912862bc990888bd0da544448816144898e6b842937031c951ed3b07a16f4ec128cf16e2bc49a822761ada513b0a22e84aa520ae8b81ccbd514254451911328e84784298231c578d71322b46113b12a9384a891554c9)
(br 142
(k 3 5 0x4a543282c18b7)
(br 73
(k 4 11 0x3a94115a0bab02c192915e244a3192214b78e7)
(k 8 27 0x5051512713a1728a8a1aea1fc5a8bd1822825b8a1a622be0d6959ab2525ac17b3639c5d4cf131256252a894f6946154528c21a294b724e1fc9489b1223045e8c9214c9857a7627639d6f1432cc1822bc988b52b610c3f8a760c5c99324e4dc5996f27608a2cc2b94515e5e8c919e39c7314d2524c4b199329e2cc1853b26e1662dc730b35bc938e721c3251707723226c1094f13f03d992438b912227e538772ae2769393761421c55112192144bd08f96e2bc9b9735bc1924388d24e4dd630b729ea18b182b9928b8aa8b58bd16e57946146172234518a12bcbf8ba0a0b0a3991727e4dca88b91365548f96f29e22d2b0b328645c469532b42825992a2aa27e22a94b0a434ba88fa8a28a989650a68a25a8684a349c10e129292f420d6f26e28a4a51714d2824a843894a2ea19ae39c146289372524c4a785d0ee2b49586b916146408590a318c8b96f33d4b))))))
(br 89
(br 138
(k 7 24 0xa591133c33a622b4b3894a8a56c54c9306b45cc48aaa862529f8aa92a12a45d65094ace9988993147c9b85e8254d719b244672ca45c2d256a52146d88948da1292b49318e1263e85e96e2624ca5e25e8e853ccd96b2e62ae9b96f23e614b895550455533141624b2843895464ad94b1324744195328645d75)
(br 165
(k 8 24 0x3d92a26cbf864a5e5c45089d1822e2a28a305ea765383251754c4ec1ecc92bc17a979ae0bd6446312129e4a4ca97114f274284c10da0e62b4bd0d728c3250d2dc4eca684299244435d292624c853c4a4d71d435c5512aaa82745e9ae45c368af0c64ec4442caaa5c828cbd2d422e3992f0c62dcaa94f2942aa325572c61466b84729e44c29e9d90e0fe9f821c694dc29aa2a520b5534648912a6b789ea2e28a908438a693d1ec0954526e4442454122e568ba8b528a9799e02e25b97a649634ecad8cda7a554a193f16b35d65)
(br 183
(k 7 24 0x9b8d716a29c4087b1615d4cf14a23cb98c113d0cf16a474529172d29b99113d5d4b297f32a2e4aa842975052554ca8c24384295523a4886485289e23c60987102d78b294f2b650c9993f2a24c4b892935e61caa85b59c2143f93f25258cc69ab0ea5c40b6b9b2a35cbf8568c25acc395516a4a85c4bd0913242ca8b92a35c5a56b13b6bcc395520c14a5d53d08b1ae20c3e86d0821cc50a42554ca8c1185274b296e0ad4ec6ba262ae45d53)
(br 192
(k 8 19 0x2262dc504136a099e242c28a1a3a24c5851721a1314f569214204908b92942b4428c946427a8b92a16e5dd5508303246b15a21d9b0c9484850c95542147508b99229c63955254214a0aea06f66c330a7a7a5d46391316c10e42a3a59d3b0419872a256ca792923a55c7313b0c92152111d434998a7a7e1aeb3ae62ea23e4ec6797b5048b9310875a4b39611756545951911d2325948b94a2ceaa85eaa6172264508aaace464908a51ac694595752324344f5550b68981a49498722e498d725461)
(k 8 27 0x1ae1ac8c854ca117a6483d8932865dca98375cc4e865102254ad85691d23c8f88e8fe17a8b85e94e1ae438648d725247c1ad1711f2dc35c5e9674cc3251d1bc16d444bd08727a264b8951262254c90c92045d47f23ab486ba6e2524744dd210673369785394a29eb287d12f44c2653123e0825951733c2429787b23a86853886a3a26c568678ce46435d730d761c4a88308a5a85e8c922e60835cb709109d35c672e24749086b88f14f2dcc90b744c44cc10b71924586b96a13753c870a6951192644b08ad4f49489d0a74842790d11e10e89897ae6678318a78d72c6554b891d4dc29c4f5374ec13d7722e13b4f46b12f30ec887b28607d0d650c8bb9e2d85a88e94a15c5392f13a30e6b8c14840dedb92f16a4a813cb728621d130278b74ec8305ba764ccad88b15b4dc4189b8d63383d8cd89ea98438a52a61ec898a7906578e6c9941)))))
(br 139
(k 1 0 0x0)
(br 77
(br 115
(k 1 0 0x0)
(br 103
(k 7 23 0x1141dc98a4213a368a114e2445c81b4b71ac5c41cd2111e1ac448c62c64842653d2ca458b89210ec0da4847324c4847f0b724253c528ad2562844896f0fe1b5130792263e86b90e16e4750d0ad31c52c5d4732562e4ab91512b1fc4892712b31c528ad4bc2be5b8d70d752cbf92f22a53c4892728c0ea5c88f1463248104b07b28ca69532764bc4ac750e613c4888f04f324b788721a2b4bd)
(k 8 34 0xaf94b04998544c9085b2ce1f4418570ad5bc3383ca1a47403c9131420f8413263994b57cbd8312ce5bc57d4f1131444c8318ea10ab2847a7a6486ad1325657c6b14b03e1d4418af0b65bc3397a5b87f064a4222a3c94e2be4548698e15a4a8638648c71722d4608ad0ae1fd4f29629cad90e10e93815cb7086534a08c494117a3992722a52c484af12a14c99a6e0c109364ca590a2343c89d0c94848687518e2844391d0672e43285b94a6c45a87f12b18e8a89524e5fc2f4ad12297817a4544187d4cc9794b0d65b88f10e56c3f84394e26657852a3a2149389115a51854c9488f11658caa98110a5b97f2ce18c54cc28af5cca79372b64cc2dc51ad625e8a85b8761fc13222d4b1922bc3188729c5acad24e2e20fa9796b1022443f8952f44cd6f10625e61c6718e6b8a985d46086b64c44d552ca0f25288316a2be458979374544542f11528cb72b60c124218cb386b1465b94e16e439270fe24c6f)))
(br 65
(k 6 29 0x11f0734aca32ce4fc9485b15e554284d70921ae908630b21b435d0d11615c4789098e2b42d51d276324b73265bc73927)
(br 87
(k 6 32 0xea0b9aaa5942c86711a57c8e97223c35ca1242296a296e4f4328b51333044a84a9322945e89110e4ec2dcd294d23a4844388b2964ecad1553244ed6f1ce64c9b927)
(br 115
(k 1 0 0x0)
(br 155
(k 1 0 0x0)
(br 100
(k 3 3 0x13216e568a1)
(br 157
(k 2 2 0x43475)
(br 96
(k 4 12 0x514b293d01f5711d55514e4344092710e2f4488ad)
(k 8 34 0x5c8508bd05c55529a4a49796e0742e8892da4f4189750aaa9a2850d2e44ad652420bd1ae5549494d0de57cb75142f48a94e2044c85091a16e8e86512a2444344092112a2445384897a4bc6b89d31c25e2f4389411212849496e21c3f88f0d729cb883e9260cc3783eabe2348e88112a2448509549ca315502dc4525e5192123a9589514229c4785907a64cb792710a244a508a98e264b794b11656810e4cc0852f2821d45088aaaa50c498670de5196e17caf85723a0ac1e86914a2b4b79271725a8aa89584584bc8a8a2534128671325a861302132279ae51844cb5296568570d221a468518d71ec10a554a986f2be4443a946164948ad27443435cb522a2b4a7a3a0450625b94a11e454c732614b6148c9152524c49e9552561f45291d49c2525043f98f0f24bc3395329a21c3a88f28cbd03aa2a554a28a727a294a59790e2474c985f1422744592222a2b4b912b5bccf))))))))))))))
(br 105
(br 136
(br 137
(k 7 18 0xaf93d50cab2ce17716a19ccda5a176b7a762e2a38ad0cf25a21cea9592ee6a4b3a4e28ea88aa82b893947504ab4ac58c2ccb28bb16a5594324e2b5170ab9564f4a596f5f42aab793147c12d2cca516a5b5210d717628cab8bf2ca2b4428ae92b25d2f0b596657c294cf1ae51c2a8852561360d21eca512e5d85da5e0a5554978711561885691a2fc2aa2098217529)
(br 149
(k 8 25 0x5685697e47c9886d1ae1f44dc4093613e4b84094e15a15a228a712e5d83e99e15a468aa8b211aae89106ba7a5042f93b122564ae8970ea2b44d92d0ca4c48a8bf2f41762f55326e2b4a50ad4845845a94611f2ea1f45d09e5549086b14660852cbd1152fc204c127a2ba528caa5e55c90a520a60fc0ca5e95519e1dc5d85f0b53041ad374f44dc4f15a15a908938c128c1cc2d4d71124ec4b8cf1223895613628c1d4ab09095633cad13d3042b47122a2fcc7)
(br 139
(k 7 16 0x14a968bf2ae5ac9795d09095616a5d8650ab2b49b8d74f493861421d3d2952913d296b684c88515a654ae94d13b6156309da7a988969314544c439aca14b2ac535532d228e215291212fc5e5371272be5a4a59212ba1556d02ad8d2ba54cbd45543)
(k 8 24 0x58c5f95923a17ea086b2ca28c1ed4713e6645cc2acb517e5f46096d19e9085553752c52cb3a622aa28c50c26c9f56428c609125ccd4851a8e1bd5306b89baea286ad86507b2b4bd1572a25a4a095b26e4b4a50d76b4678bf153252a588a826d1527d3113d1434a59508e8ad54cbe95b2c24a49b85d10e4c45fa7613d2949b8575294542948123a5d8ba89888926c4686519e4ec48844a7a3683787510e52ca19290654c4ca9820712ec4d86b06d4ecab92713752c988ad2d44f4a1aca2ae4dc2ed4b2ca2d44dc5aa3a2ea4dd4713e17454d730a623a568871312fca0b322c22ba969412b65f46096d2ea90a5e1161ec23c2f9212524c49b8af0a31742b54b2b610a28cbd15328229c9b92911ebe9561465984f5530f63c8519213041eca5a5e2822fa1566b9932ce9e87714b62cad8831165dc6b03d956678505210f25a4b896319e27a9797d2625345a85752920c33c9113d47433d554ed1f))))
(br 96
(br 151
(k 8 21 0x11a3d81f47b0be25c8688f28c4884b8ad1bc36859147102524b30a34ac8b82052b29c51cb508109ba5610454cad1322cc5f9431cc4ad6b12b17c2b88aa5217e4349b0a12441ec2b90e23c5193e05506912b17c25c5d2fc9f06b1bc9d88f085073234a10ea19423cad09f2443e9760ad1ec6389b07b28c2e82e93e28e16c8710d11e4a4b18bb27a26cca843a262455b0b30852b53b09f09b2eca3aca16651c6509b2d427c28c6f4ac21c9587d1321cc448b51acbd)
(br 139
(k 8 30 0x49c5d8850814ac2862ec9593e12c3786314315c3d8a1aea114d497d08555c508e60bf2422ad614ec4a4a2a6602e91a9093d1944c4a1922085132348ab0940e6908992ca0ee4f93d176584330bf07b2ac5e8a113c15a4687b1452844c85697a204598b517e898568a111a2449b9290ba214750a58e613e3d8429762662f8a10ea13c55855a764f45ea9a0852442654713e226a198114349c0dd3709b93e318a71454a48707315a4dd5308d1f42fc9896f2fa5d48f893a5217e9b92d26654d15)
(k 8 21 0x22616151c9384ca5228ea6840aaa4385995a24e5d92b08724257c3989121a4f895a6e095aae66c869432aa23c3d93324e4f91347c0f68985b0ea1ac4594921a5d4c585f1761cc9b9331294ac3e8638b314e1bc95a7631827cb38c711e2cc4694f1765549b96328e4cc4da7a11e51aa627611a95839a861ec518872620ae96821d292765b4a394325aaa89596a2524f90d0c294918e4354313609e9d89911a938868915944ac568a3a4e28cba8bb4542c295a6e2aea9854ca583f1ccc08530f649cb1889a7651c5188f47c21c3993b13257cba9552ca54c358a31762aa94945534ab)))
(br 76
(br 171
(k 6 16 0x4cc24e9791f29625eb2aa65bc58cc7a5616ab0897a2625e8e84a95623a9b88b95127644c96b0a12b5741e92d2e215a4f8ab15e33c4291d4a42d4252a19565449893b2d633d55)
(k 8 27 0xe6454474a898e4a4b988915a979752aa0e295898a3e60423e6389313e25e47d29112a18a192b5c426259a262528b82f49891325628c458812945457530a2568a9553025c4cf0951462ccab04da621fca389315a5c4294a31565a84a4a3122578488989662bcc28b50e25d44487525a5542b54315647c8a9812e244c8f15129a33c8b9331122f4a491d122b788b8a99434548e92b24e9b81f427c8727652456a5e4748b91315e1a45a96f2fc18f45c8a95a5943694910214b4a45e97f2c62ba898c716a25cba80cd5d2961d4398812b28a9494bc4548b9134b42528b9065542ba9491326e6a44bd5119e2fd2b0958712b49998529a58c4295516a594968812629d859897a2648ac20398870ad4dd492d4988a72ba0625982bcb547c10297a2a16626c478da2a2898a4ade0814bd29027cb34bc438930fa1dc3d95511a2945792a2aca1))
(br 151
(br 95
(k 6 19 0x4dc8a8b52921bc485452c21b45982b92b2a22d43c8471124f8398650f215a3097a1ac2b4c72620be4690d10213e3e887)
(br 86
(k 8 25 0x4853723a4a452c15f234bb0e6142528cf4844f89096644c99891514938a090a4f4a989995f2542524a8712a2ca8a094519e47515028515286244a2af614a5994f0c60823d8a310a2be4984792a11c448254529761fc8995b27652cc3849a2e55c6792712e32adb8a711e3984a93eae811e39890a8a5d82c9ae2444d8a28f610a4dcb305954c1e49f0308e64aaea24e52c1361ed211261bcb08410c6114429765443084796628c51465072a48b09590921643a8890d25349491513711ea084888f5143c8a2927544694652925e84847b2d61c43a87f16628c5145b15308f4849b0152549983d81da764b89095d0821c4a494149c26667a2a12e23c4884b1ae2cc6f06f4acc7)
(k 8 28 0x10223c1ac21c4b8a38ce6443295f262434a494616410a4794b0924f97a22427c4d96a1361123d9311226385aa3a1229d8488b335c2c2989431ae22494a561361443089f2ec4cc5995d12e52c95a4209f23c438971ae4ac3e8890f62446384797a4984794b14f2564647d01d2ec429311ae15c3682c24091e5a847a422249d8ba035902ad851062104598892825149492b13652c488c72765382d43a8a32264d8cf2861ec538209662241794b25650827cbb23433c5994b12e2ec4987b0d22443e89511231c71)))
(br 80
(k 6 18 0x2ec9ba861b40ab2954325227c12ca6877146a285148425d3b05da864990d12713e4788101cca54848d0d6254438cf)
(br 153
(k 5 13 0x25257c45c9d8a1a4e58495842915276514a0a520f6468a192624ea88499452a23288b92256913)
(k 8 33 0x24e2542968f96b2be27ca08d711e53d2117e0b34849ba2e0a347cbd13727ab08b0a5228ea889311705294d27a8b91325620c3fa4212aa9951093504488a30d62243e83f8e22524dc8509d9762448e9652a65444ed1326247c3ea8a0f628d4709129c45cb50bb1264790d1020b51cc8b92d0f626e9392926229c8687d11224428c8f1764f8909270b64c4408bd0ae53cb08710d657c9b92b14e63822c909152ee08f9162f97f2b6af96b2a26392728e52c17cbb16b2d4174a712224c11c2f9460d74845ea2e0732d49f09594a1cc4493723e3f85d90a0519ae5a8bb23c23caf09105f17623c3886d102234d714a4ec4496515e08a5aa26122474a68d65589392921c2d655845c9f09e28c3085694a2f5291224745390d18e2829b82b51f54c969310bd4ec2263d8a323c3588110e5985e89f2564b4a89572aa2be2be909315144ed6f11744c27d470bd2d4276499471169b87d18e434408872fd43)))))))
(br 137
(br 136
(br 93
(k 8 21 0x6ba5e2563b94729614b1d51704094a9d86b8a52a615c468af4fc2d48bafa04795e594af8cf4b4a889b16a2156f0811c4146bd88f25652cbe88d05e25c9f8710452d4b70daa565f45295a19e4bd2708f16e1f49788d09215c429bd2da174b297d32a2d53107b15f23ca0a421790bc0c85b06b4842dd431172fc4784fc2f4c40f6569532aa2049f88d127644419312ca6b8aa8e216535cb515e558554ad10254c5987d1412f44d8691792341553125e654229822a61169693128e11e9383aa5e126228174d724e25ccf12b4ec1ed1715d59445c0ccab14a5a9722aa33c478950950950ee52b4a29655852a7625c5554712d49c1ec8b8ea2ba428a1ada4bc4ed950ad17a4eca38971ae2bc4d86911a2e4978b618225652a421a5554711172cd29)
(br 81
(k 7 20 0xbe8b18ae8422445f85c9ae2b52f10e2ca55825e9e8425a82ad2723e2b5850a519eaa85b8a52342fc294315c42fc4692a0b199e2fc579851ae108952e25552d0608b528e2554114a9083048d12f49d2902952b24e5c89507d2f44397d15a16e2d4d71022cc2dc8312113a1cca08bd15a678aba52296252a395e228a38bf1471725b97b15524c4ac9d15720451c4ea4e1024a4cf0a54844bc9516535c7b)
(k 8 26 0x15e5d42fc5788111e26c4c86524cb289514a2d44189897a17ab189108b1726b86b8fe17e35c95a2e17514a4b8ad122978578bd51c938568aaa4e594418bf16e19c5a82dd612fa62c3588f2de1729da7e6785e9472562b4b182f4b725c2bc55457c3325c4585a8853265b89935c2dc24452972a589f8992c6554458b628e1ec41891262b28488750ca2d4cf01d4b9554b693d0ca5944e8a510a4844a86ba7e4682a8b52c62b44189d1322144b88d0732f47f0851062b44c89515e5f9560ea07525a4849e8592ac3295e2fc948450aa0bf52c8525e608b184897a5043055517e33c20cb715351c4fc670a54845546795a17e116a59474a451d6516b15e6b852d750af2944a8d71ec25cae89b4bcb3)))
(br 151
(br 93
(br 153
(k 7 19 0x2521425193b25a24426c5197a294568590b389719251d61142544950d71cc50d3d0a563c23c9ea2e0f64a4c10a52dc2dcc591731e2ce63c4baea27e9d93d16917e6ece293f0e272ca88c1ac20b225ac617e25cc108151c4a4304816a4684568b71154504d88d23c5693d2a21145197228a2ca4fca18d75850d)
(k 8 22 0xa12ca2941c4b51922dc568b30ad22e25c5b8c595d36e5dc8b983336af85e9662a64aac6306c98498af9462b44889b14a14a4b840a762624694722e5c82b4338bf12e255630b7514150b4b166850d04111e2fa86a4e15328c529b715a3d8b198210d2dc608ad15c2945f93d15a26c20a522c2252ae8948325675155f0b6146408c395f18233cb915f54c2942d9af0732dc47a2e0b916ab39992da4f4bb8bd18754c2b5172521822dd1536ecd83b856a2e4a8d086f43416e284d392910a24c488810fe57c9f8de0cd7309504a92616cad1462bab9840b9e28a5b8afaa6126db94321a4fcd706f49c166378932ce33c3d9432760f6204670bd10435c9506f5dc2b52708f0cc1bcb98fe15a2f45289516649c5715f25a6bca1a2e1461bc60a1ac58518ad2fd7b))
(k 8 24 0x12a61c7395721a2fd332c65ac2cc5b936634958435450a124c51486aea5948a8a516a2e4488e70c933c45cbf11766c4a49e9194aca98ad840a563253f09d9364fd7f25c04d96e3046792e95817aab8bf2c64b95a5d4bd97f57425613324cbd0f22545a8870d62149711e2dcd728e16e2d44acb918221c738b328e16e2b45f97a16639c910599222dc948d6094abe11d2b23e56c568b316a2344c88719e1722d9ae1024ac51c1ccb70b735c7384d92b2b66784094723c5449958c94b8214726c6ba660812be0788712b33c26d470811ce2d840a7e5ec9983a97a2459903a8ce35c438cf15a3d8338d72544fc9994311253cc395928a57c33c6b0b726cb98bf434a316517e15a2e45e9652a61d4489460812d4d714a39d27))
(br 161
(k 8 35 0x6b85f92d262544508a513a58c418912aa5644c8c921a53cb28b517a3054b2662ccb386712918f1636dc2ac933065dca7845a8e2663392111ea08a58f62c6bd84f18b2be2bea597b306ab898929434a296e1fc2ad530a59562ba52d611414cc2acc90ce28e478a38f628e4c8a3b362aa439532f62aab78bf0932b45995e2ca09ea52af95d21a514bd96e58c3d82f452a664f54715f302b785bd5f24c3f8b7aa60a6252a7a5a28e3385c97e5d93f01fcb58af27aa08bf1535bc8685687311a2945ca52252388a590a28eb289e8bf5dc2b4871852a24785f93212a509932ad271292d2121614998b54f48685ba6216e5dca52ea1711022f45a8932c2244478c9182c497b37e4c4bf963266a2858d31595170d3a822aaab95f2de51cc997723e1768b8872ca9d8e7)
(br 81
(k 7 23 0x3d851cbb852d4711c7b0e624c4a4598852c62f541132ab811c6b89e4689492e0f63796e21c1cc8312228e28e18f504b703a98294aae434408950af2f45056512220cab15f12b1721945a86312a215471021bc3f8bd2b624c9397e16e5d81ac4ad571574a45051f1065b8991222ec2825b91a24c51c6f24ea985587b2b4738cf)
(br 147
(k 2 3 0x13aaa8e7)
(br 96
(k 8 28 0xea08aa524d8bd25a1423a89d1320ea5796e0f63185b9662d4459451476244f4a28991336145152d2564c45aa2e1215d4a292d2624a45a9152aab784cd1758c32422a4d8851422244796e2cc40a822762ea8baee12e11e5da7e14752c51caf22e23460cb721c4b4b78ad11a26cb586527a51c50498a8a21427ea3a4225a5a896a2a25aac853d4158c52c5b93b27e95828457a9e9489688f2524ac5d9632621945aa2e558988c90854f496864a5212d1d49daaa296204909853925d4c08651124f45a88522a5742c947504b185787d12e234a997b4fc2cd33057956154505150ee48845caf2b42cc5593315e2d48a97e12e1922acb74ac17e25cb70ea2042391719c22c5792925a54c3488d10258c3584b1324ac4d8970ab2fc338feab8e7)
(k 8 23 0x569662ac4d84ba522522744a44ed614cc5550d2a6126a284b8f65ec504a28e731245cb295352c2644e9561269f9920a514b1cc4baaa252569720c9184505332f42e49691f17a4855d0a5a82264b28aaa524ccd7056a5247c2e53121a2844c8bd2a68a82f45ca82136575473626744c864a621922e88a94128e6b84d8ce142184ad1ad31290849a2e578aa93332e5643b8890d61f45294b28e2524d84b9421566b855a7e0964ccb91612523399908b5144a5890c954c142e994f28a52ca39ab45d2b)))))))
(br 93
(br 149
(br 136
(br 107
(k 6 17 0xa08624f49b8851551141ccb51021461d4b91221f41465691a2be9785915f11a104338208f66dc2ac5726e4bcd08492ea204950950952b4559312822d48a92d16e5e84a84287b2ad21)
(k 8 22 0x2ca24e1465c84f8c294a564208fa2ac2144096a156538528c720c568518b915a164b99372fc0d6528ad18e2ac9b92a0fa33c428b71562b44aac616a2ac5b88308e164b98ad1c58b1264f428c1c4b719e29e5585c98e18c63c9b0afaee399410834ec28d2727e24e9b84a93713711c930ab2a253c5654127e0fa6787904727c28d7529615a9d81aca52965b855982b1aaa05b8398faa988aa5215cb782d95631c76537352c593d2f44bcb584b56174452c7f1534f44b4a78c764c58db703212a11aae8e25c452cb1b3a1465f8aa88318259452c978a316e8a8850822d4c785a92a2f5834c414a3592f16e5cc4991d2da2145a93d15a908b98a514617e319872c613b2c61aca713d54c2f96b0fe28c4749f17218e5f9564fc295771734bc1ed4b055a8e31d5f0949162424685295627c28d5316a5b81c49516a2b49314b45d43))
(br 151
(k 8 27 0x4c563304730a1294d28a2b2a2d44c4c92ca2f4b993d0c5a8a8a88b8a522a3284b8a62422f4a316322e8c85699e0ad4851d0afa2a2e6a289714a4f42942b23a948398468a550c5702be568e62fc9d91d0fa4f56310a464a18972a61465c9290ae49851437894946328a49723245393b1829f83048a9290e25193d232674284b1ac22142c8518d650c2325e94e45c9b90207d1292e458cbd28c4d8cf28a2a2a093126e4ecc705284f28a45c9d88d13719cdb84698e3980a8a610a31857c734a431c94a4218e4b85ed3718e5cc5152912e4986385628a8e89b94514245c9094314e27c518b512e24d4906712e33a31d732862b86f5294fcb7)
(k 8 30 0x508a3aaa4fcba88aa8a5dca492d27a0bd4a5311294ecb28a5a822444f5170538388e64ec2f8a11922f44087f0a7294488b92ac35879036a3a88d2b44194525a106508c91452d5212aa18e51851894a824740b94f17a4284ed8318e4fc519631295dc648bd23a9e96e09e9565145a8c90f22525096e4fc3288307d15c5c8812d631c3f9262760d72522529e95a554648a1122558810ce1fc9504845191d2b4a296b192204a38852ac4997e0f60ab214b730427e519752ba61c51c9526658c2acbf45420c0a35056b0a327aa38c10732fcac956938564b728e2549e96f2824ec93851915304b0aca15124e51860a7aa982e4af96f2421f42949ea521a54714230e5b9450ab54c9f0949592da454aaaee59493a9616e2964587514224c5285f93e28abd8a5aca1563593112a28a948b2a6649c9d91d2a68ba8622a48537)))
(br 153
(br 142
(k 5 15 0x9796d2fa4dc939652d24f48c9992aa2ea4850d3025042b571)
(k 8 27 0x3d89f060a7a29a9088d02b47966c4992150cac8284b711e204488791722cc9f2321431664f88d15a33c3e8b51265f89eb5a8b8e70e70e7305411612524648a89325450c6b88d2fe29aa39152d65185a81dc5b05b2f4af8751262beb393e5cc24ca107723226ccf06f19414c9708b89716c3789b2cc1022f42112e644c99510be1c43e8950f224e17a8a90d244d4825d4f28427d2109321a5249088516a254d706721a5345052724224caf8a49ae16a678c712e4a433ca11152547528c23c8a850936214a58bf27a25c488952345045d5210975845c927252514a194a18f2448c88ca820c2638b929a292509272a222a948b08e22da585212b4594a392d25249c9087512e284c90cb8a4ac258caca2e16a584528ba9422b4a5a424f44655117a232a08528a297a94850a2a5b8594a4850a4e2e8ad2b22f44d8b711e1aca38b314650450d151174b449c751614a41cd213052f0c8a8e33d55))
(br 139
(k 7 23 0x5689e50c5f8675ec558e70529775140ce56a425248e96b27a9b85f86e46423d2d1211a115a978e727a2fc58c2ad431cedb98b2922c65384786ea680f8c616e4b8c191d2324b4af0b752c17e97966242b78a692d11e60c32891102418a98c895a938285830a116eb192729a2869789794b54c58c751666084dd5307d24c0a65e9662ea4795b0b54c44c48d12d4bc4dd6328649d11)
(k 8 32 0x14a498c729e244aa8b1a622bcba8812de2e414923cb329618c5b96f4645585b8b330449c5294d2be514a788698e554989610b724c598af1ce398479060932ea8c9812e252c52cb196e614a0961182564a796f54c1cc578ab14a1f4418b314264ca695526253c908b74b41532b24a8a110217c2548f0ad1745a8b925a5943592f21a938538ce2bcb094f0ab28a2d4968c92fc4996316e57c7393150c4bc4f4ad18253ca5a520ba16e204292a2a424fc48a5e2fcb8a3a1210b72944bcb51615141929794521429297a3a2545f85998212631d6b116bd867a9651cb89852aa26211e869972aa6149e89517e1743896b15a474a496158c4bc8688b12a50c498e7534b78af1569b85d53d3025a4a08baaa25bca398d0b55f45ed951635743e92934256cc593f2e2614aa8af1061412aaae8b525a4f4af85b926a18a1a9a25e8e89b91d2825746093d4845ec9b8973164754f05eca527eae9634c511))))
(br 87
(k 3 5 0x4f9531ce1ec45cc1)
(br 149
(br 136
(k 8 23 0xd717a0d69895525c419430820cf1ac908bd33e53cc594352c4e84d9822965f85f8d749c2e42048a8b28ca33c428b52426b92711a2742dc8315a22a5f85b9821065e94610624c1f89724258c5187314a54c5a8fe14622c55c9716a2645292a15706b294418b70cc6085308d28c50d410ba274146614a54841cc908f607316e1c49fa42286aa8a18ba1ac4989d1062b85284e83daaa4a92213a4f441a621322aa4dd5314e0e22b84c8ba2aa4fc989371d4c494115527e5049e9a50b64dc2e95a1ac909ae0d2a42544ba95512658ca515528c15a529551d51d038a7a4745b95128209635c8e94630428c4a87b16e418398b65d5650991ae2341e9272b21fc4b8551062b4608b713a0d652835a424d85e8c1a861648f86b1824fc98a2a1371cc9089d2fcc7)
(br 63
(k 5 17 0x2b5432a224ca988314331c228b51321d4428a124226c52873)
(br 161
(k 8 29 0x28c14c41851916a384ecad1cc4ec4707330422c2f0a30fc61c6b09524cc722e2d4242ab9150834f42d8639162b4b737e05694a20c9d98e16e4ec73122304ba8aeaaa51431d150c72f4428b50731262144899224e1f851cc764c45b0623eb18938c5aae57c9d9612a64a48b8372e40a094a554b584f47c6b98e2f45a8911722143182f12618e60ade14a2dc5acd71921b4488631420712549917a2d45c8850d624c5718114a28446955102244458930c61b45a8b922a1ac5b88529c2426b8af9292dc4895922a574609274fc28c604319872ae45cb72aa244528bd27e49d4b08b07312751ca327c2b45385713a2145b8539510ae5554b0c61728b94718b49c2dd3f2d6264bf)
(k 7 21 0x12928e45c2926b89929e3046482e4b296e4593b08627a498b8a3a27a35cc70732fd5714b20c4f48f89f2965048bac62ae1825f8a52ea2b46b955142b7816e4ec7355d2111d14a52c2185b12e4a4c18571224ec35c9328220c63a7e2a693895))))
(k 8 27 0x11624252ca38c917a504a99822942dd9f0a091654c8ea764f44984f91f2643164f9532522f49e899126294ad12213d1ac8e91f1262e40b8911ce4b88f16b23a518678a69461ac7391d28e24c4b9ae0e61ac6b9411ce0e65f88f146a18ab98e15a278485171ce282a989328e4a94f1361472ae2a64a4d712a2fd4b22e39c1cc6f11e04f2dc5ed471ec52d9f09f56c9f81723da8e6b43984a47b2b4cf8d70d64fc478e70c63388a84da8e6382146f22a2845a89147423c948e727e64823d1558c51c4799f2b639c33d1d12a1ac5f98706352c45c5b99222a9f8b61724982dc27ecda2a2d94b1ceb58484a09611422d44e88515965c488e60e6ab9172c659c7385b1269d8488869922e4478244bd28c4ed4905b1924a83253b13240864a4215a23c4c98e13e6086b8359924d89d8731291f48a97f29626cbf25d2f)))))))
(br 134
(br 141
(br 140
(br 107
(k 8 23 0x275214ec4ed4d24e2a29b8b713f54c3c8a311a1469889885d2c4585950b94445d4cf2662429781f4b74e42962f260d4d4c4918cf37a55c535a9171272908b0952624a9851ad229aa89750cf1532dc5886910ab6834b0a2a6558549725a85853129660c5b8af11e2acb89652ae2a5150ab8d32663582457511a5888f0b158c16ea59462469f8a6ac2262a98d889dae24bc679614e458c28c5b93152c4796117a19d8107b146624a69612c623c6786961452c2dcc1851ade268cf1314bc3386323e4dc2c48f14b4fcb096521d35)
(k 8 29 0x5a83a8b52a69c83aac69d8bd16225e0f62f4639530b6a22534b393331aa79630c229d3934a654588452e44446905197234c638a711a2ec548b115e3e82729d95e33c638bd0d2176ca92a2ea0c25792f162194c90c92a6235850774542c4b6963176192172a58832be2dd711029a81d48726e54c538c71523245e843a6a28c5886507b254429222eab485d53b10a6056503e84d8b15d43a96316a6145fd2119e9d8baa7e29e5caa205896a4d42b99b29654c398a70f61ac5189510a33c5588d1651f4bb13a12f34c1d4bb4e41b4c69652e409326d2f0f22145194b336254b787d2fe2ac584af2e28a8c098d3242ec2cd711720710ba3d92f3242e22ab3a1168a858a722725585ea222764292209b1625aa42988222a593f2ac5185d962262918a6a5e2346784a9921562c5390bb45527))
(br 136
(br 90
(k 8 25 0x1a6bc9832b66644a8a31764bce89752ae5a4a19710792422aaa786b123272194a30a72245553708559c2ac4c962272a1a3a52c0a45c9552d22545194b1765d54d37a24e2244d9912c62ea9d98d332624b892f6545cd130678d2b089f89ba5e44cab93b28652cb19c50d2afa9c8b117929e1794e49b53458d6113f32a2f426cbb2c62e45bcd714b55c136a5ae26c45c46715745c2c5436353105c84c9ae28c5796713614e9c92324e8e94b26e585511511211a585)
(br 88
(k 5 18 0x24c8b9762ac9513608d2ec7113228c1e8a89826348e8b708a274698b9)
(br 170
(k 8 32 0x29e0bd19e1dc8f8fa4dc638ab1264a83d31a58ca1927137156b38a32ca1a44692f0b909789b1d453a7654c15eba9321dc1c4d70d2122469271b90f42e46d4e42ea4cb4a30431c5788714e2ac3c8579460eaa596f0751dc2ad2709533c608d32741465c8b315e534678d31766946b8c10945444a94f25e13b2744a897a4e1b4608d74e4450488b75dcb98a30a32e410d2f0ab25e2a2a5a4e32e2e48d09525e49c7703e92a4bcd715428d8515313258c3488d1ae4bc4eac208217657c9f96f126bb87715660cc49652d68984ec28cbb10e59c9baea49cc096934a1151d)
(k 8 27 0x1ae15b5dc2bc14f254b3246bba762969f857a6eba96307b4c41ed2717528c4ed850a32e404d92a1aea88b70f247cb09235d4a597a2745c9272864c55300e29daa257cbd172714da9a5312274b194b286655130992c6328a888a4843482e44aaea694698bb23415f35e66cc392334a5b4b48d3176bc98323e29ead93727e55c2e54b226baa5e27649cc10898a32646789ba5e584a58d30a308b22e4bc91304a684bcba9322444992a1145d8b95944bc544c727650c24c4d8350912e53922616eb982e4a3224214b291a1664e4989572861e45184c98e6d44499e34c5ccbb16f654228552426151d))))
(br 144
(br 142
(k 8 21 0x34c2145a97f5445d44d99e2be5883bb6a71435c8918e324c288d0a129e1cc18c509852ec698d718e0ba648508fa3025cc69a72272604b15145cc26ea2ab64ecb185cd752f25bc648af112af9832ae16a136af945544545b10678a769408e42aea6743d97d2a24fd8905aabee289d89d85a86d0faafa72674c087b2eeda8ab9836141c408e6388111a42a46548c488709b1a62dc5896a1f4a8842afa234329850f62856d0a1a6e23cb68a32be754e2a6231228ac9923302224e28b1362674b79852fa5b595)
(br 145
(k 5 16 0x679311462849d9711822343e9511262c4698b38f62bc5341ecaf26e1366b83d95633cc9)
(k 8 23 0xfa978a587b0bb58c3245a9510c6b985b96219e458cd90634c16e1057308e34c9889534e61c41898afa518b99572c6324639371a633d8f35c20c930a88ae1ecab14d14d3255f09b2be5788d2260a2ac24d9b92fa29657cb19a92de5f57714b2862c59b0d316152cbe95f4bc5f4998d322658ca19370fa5bc44d5f55c654cd9813b2684af9795b42554f055afa2eca58b132a57dad14b14b14b66cd69a932257d9525e234d09374c423423d7f2862746084da8a342308950d32d457ccf4e41ae4d97329657cb094518258d5105792566c4297528a27e5dda92ae53cb184d867a5e2c43e9672debe8caa624e4a8a9a9d850ca78c91ae16ea595117f614a68588bcb0aa2a7661c0c74e4b094d2a253c3a99b4ec4ecb52ae1dcd688522635d7317733c2ed37312b882152f19525e33c5157735a5bc9c89ca9e2e64689cafa4fcab9511394c45dd4d4ecc499b2fe13b32a1dcc39372ea5899b5c56b)))
(br 152
(br 77
(br 176
(k 5 14 0xd78be9392265a457d2f24c4ed6f13934ca686484298e918b7b0e10a5bc899152aeb885ba962de5f4d7)
(br 73
(k 7 25 0x53419229e5da6e29d2f19549429a9c8d633ca985b0589763789c9a6272428751560b958c870bb254192589062723d810cbb4d41cd23085132488af8a8a768982c5251922e45bc9908a1d41c52f2721545a85a90a8e83249ca5e514928a2a2654569)
(k 8 26 0xa22643e9692be25ea288d12a2ae8a9651b110c1f5950b15c410e9d96320c4881f4a59250ea254429224bd231710ea2dc8a92529a3d88a89d14b2d44a9ae0a2a5eb28750f225ea68872e21324a8a99454e41f5693241a657ca89634ec494b18b348c5354b27227210e6b96a2a65d89198328c8aade0a22dc468d49922544bc672d22c4af8b1a7620c5d9714d44545453b12258c9c89504cb622ec264af9b72dc69a5e214296578d31ae9184895335655c9c891b625185b8a58eeb7b760518fa979391726785885ba7216754c519632ae53c699235bc2ed831236b4679b11574bd1d08711e558db98715f30e4d44196e52c5bd7135258c938ab28a4bd13)))
(br 167
(k 7 26 0x5d942274d299516a3366ba5e34c2ccb116e31c6788a9262ca35c5d94614624c35cd348c25eaf93751412222a9ca5e48c5b8fa2662cc29972146304af1234942ecb093909148c5a8b91665449ba760b92d45b86ba4a0fa1451528a50c6489d976a584bcb5162494b295f0825149b877302a6828d6517210a4e52f4742c429d4317661c9194b1265342651d0e6126518b294d2f24545105114c598b90ee56cab)
(k 8 28 0x991390a5876b086b8489462ecb2ad29797112f5dc2656b15e0b09aea99652ee5ac9996319225e599430fa21d4d09116644c5b16122c19b52cb34ec1ec5b88d2ee61c8a9452a65a42ed3520c19b4bc324b729ab0abe4dc286166b7ac21bc3e8b09ae49d230b309148ca292f22a19c3c89510a23c638b50e61f4578a10850d748c9797a25e5a4bb34c1452ae535611a6978831160b12ec53ace1763e85895e645171372be5c8b092f30648c509372be22c6993924e1f45c99e22e4bd1d0324830e655c6786f07357c538c71a6b08a329a2c222a9ca5e64434d1d15f2e420c598b923a325230bb4dc9303b95744cb19390a72c459d2312328ca694b26e49c6b86b8991444e46496329648c9b9270a235c870512e41ec264934742c65897922a31a2c4b28ca14cd69570e649c8e8b945cab)))
(br 168
(br 142
(k 7 21 0x4ec494c88b527213b4fd132de2cd730b949c54d670b153c4ec850194b12ec54989272be85dad210aaf8ab88724e1ccb383f14e2bc5998f13657ca3050ae2214be8b516f24a5881cc6f2ec35c54d3b20c5c4509565a41dc4dabe5b811ca3156194990a331c57c2dc5b44114635c328bc91e898b9aae29c16e73c3fa264d84d8d32ae35c5387316a3c9270bb1461f58307931c2a46b972678b3853cc716249c3b9465cccb8939721cd23)
(k 8 23 0xb528a55d9126e27649d4d13b2aaa58751221372c46530a1763b8cf14548c515251270b9a96c09a928a4e5350a58f6304b915507b584b98b72ae4dcb294524a1734ed350bb614919710af1dd75055a8a50c9f96d2de5844d9332be12250ca98c72c25c52327224c67946063aaa919531232bcb689aa7257cb88b71272ed6713515b54c9d93713b2543c89a96f2a616a5196210ab3821d3b5845349a8de24a28cb39330951629a91e13531c990a2a6a5b4535331574ec9b9691725b8102a69355d4cf16f3365b4be8912d226aa587d32233c6502c5351469393b0574fc598b50772e45d4cf26e919ae1ad4ec2ee2597324633d7512367c3c8a58ee624a296917224a5196724ea785d93b19e1751462c573312584b48950ce2649d9ae26a5b89b2ae57c59cad93310a5b4a19532aeb897d09fa6a57cb78993122c4b58a924e6143e8c48b72be1d4ba97255cb6aaa53d13))
(br 88
(k 8 27 0x2bc5d86b86b1768b88b8fa1563885d8de296a19331264dc1bc6711722caf8990af1525b8a71450b735ca30d20af4ec498b721c35c488a312a2745a8712be4dc53887182698928b696a5149b93549c24e5d88f1462dc49a5e0d70912ac979172ecb68b50d726e5b8d314e0252ec5a96d1325c45bafa57d1d09d12a1a4af92f15617c3086711624c538bd10e4dc1ecc91323045b820cd71762f4af94b28cb306ba6a1dca78b729a5c4176d78bd114b9052cd74ec2ec24c4f23a57c4ec631165b85b93213b2bcbd0c158c54cb30b321c15e3048e8871ec498bb16a234d30930992a4ab06b9452dc5151d17a1844892528c34c5d8bd31a264b78af0a92ac9ba4e26a29c488b72e42f45795f4549b)
(k 8 25 0x28a1262145591708f16a5849790e33ca9a7604c95e4388d2d610e6388b966624a98930914bc678a71763d85dc3da765ac2d52f336624a991711e4a85e96e2de45c1ac438953522644bc692da15656d352fa0d22d55358426c7d09d9360f6558ba85f2e2428770852342ac32932488a592f2dcc49ae1811ac0aa1d52f2e29d94f0b521c308a2296a68a581f4b310622c244bb23e4cc6985d26a2d45596f2869d91730435c5b848a5e33ca799b28c53cc88698439562bcc10c92545a86095b29a2bc5597633d270a325e53c678b716a8e84d4a98a31ecaf94d19e24c229890912345b91d05eae22344749105111d10eb89891ec8a8b51c42ec49a5e1a4b9)))))))
(br 105
(br 136
(k 8 32 0x9f14629c598bf26e4fc579512c24745889d849c5ea5e534a89362bc9f96a07621c2895625e4ec558f610a4984894b2768f85e9552a62bc4588d13e2ac6094b57c1623366b89323a5bc4088911a4a45e93727e1ec8faa609b15e1e4b54ecb687d122e288e94d0f6194949316544ec4ed2f15e24e8e8a313e9085f88ea5e224559212be24c8fa8615515335c4488d0f65b43e89149c35c8525216a5795f1264758500b364d3926c8c897a3a5bc9f9374ec468b12ae52ca88af5d41762fc97982b289393b44c484b494d2a2564a193f14b2acba8830bb474578979ae162898aa95911e5d4978bd10a54d3b0bd47cb08b291213eaf89349424e5a91313667829c9c88316a1d45548d49c49d1f12627c33c57a861274e492a6209b555132e24e854c50c9f2d4aa9292a21f452c850d744c60891262262b286bae216a8e92548c21c9c95925e2c4a58b30d713a5a8af2ea44d17)
(br 87
(k 6 24 0x94a4a4e4af8c72f65188d17e474548479562d448cb10ae0a749c8726e24e2c5130a326c5d85ea7624cbb917)
(br 96
(k 7 20 0xa6a6214b4e4b48810a21ec94a5e13e28c5148d4842f55526c5588317d2ca4d43ca2e4fc05a4a44c48d1224d9630a21f43184cc5193926cbd2fe50c07352c9f2724384685f84e55526cc2843aa248426d6306f2ecb126e9d8a589da728b88b8a8aa64a49c8a6a4214b2453b143524398bb2ac22e50c5f9630ab26c9f0d64a43e93b48d2723e1561ccaf87d10e62497898a2e48d13)
(k 8 31 0x27c21ccf0a90a492909e1e43e89528a1ed3324e4784794228a285210bb10e678142939764851d0a129c4cc479661264ea5e23a5f8948598a9112479511252844085090e2544e91d17e4851303a91d26c4f94311244cb50bb22a4848d0a10cf44c4e9212ac1569389d2c24a4a5a2e0b097a4fc9b94d2625649a89509b4ec5389d13113e5a88711a33c558b31334748f2865c4a89171272fca5a720a149490a3e17e918b108a86792f2729397a10e6389311223453867a3a22c474a113a22649c4192323a5889797e13a25e4888314e2aa5f97110225e4691d14223a589362725585989292148ca993322649c5388b0a924c559ae0919ae5889f11654c89843a7210e4648a95f2465588308b33c8f8932d4a3))))
(br 137
(br 138
(br 170
(k 5 19 0x2ecab8acac22b2929b115952cba9892c625ea293f16150cc28ac9572c2264bf13f5e4565691575c491981)
(k 8 29 0x2ec574772d65bc939570f616e5cc5cc6b9464955926653ca18bf0a31351ae49cb793f17e2cd5930e2145b8812665acaf99e2bc458ab132304419212e214305f9635f4bb96f58421c93ab2156aba62514ba9890ab5cc8f95d16110e104d69772ba1a43e9590b119c26cb71761822c8750b735caba420bb146be8990f24fcae9452e66782652509b17635c478b74c4ba8c12ba5ac99a5e1614c57116f4d547018f65531584ac9452e23b2a995d17224a5d81d4ab55cba93551c27e665472ea5ccb888b35cb2892aee1312dc99286a58ce8419326c4c89450b2624d097524a35c48981172204b8ad22c254c9a8a58ac9612dc348988faa385dad228eb98c4abe26637820caf24e50c871335ac2c8624b59252de66c93a8e3389299e24c19ea38a796e54ca19ab10e2642a52715d28c4995f4bc51c3c89517a4bc579ae29e264928ab3125bcaf83ca9622c579352e2cca520a5a524fcb19712ee4d49789158523))
(br 144
(k 8 26 0x12e2ec312514b715652c64aae12e4396314707b2ae1571572bd4b51cc4ac2545250a296e574b8975276224be88535c544be857d77176ab88d1d40c92dd5724c6542ec558b096b1ecd097d2be66cbba4a17e234a315155c51d7116124c6b96d2bab980bb2c48f16e52caba4a66cba95d0bb5dc9393f11a15751cbf2d6ac85b88517d494a2a8629610aa1a460af2c44985b9462ac2c5232ea5a850cba95f2b25b88713f324989234744743d99e286948c492a04996a4d87312a1f4579712c62a25b4c107b23a6785ba5227e21cb18cf2de28c4a87b24a5c4ae92324e5b44992935d11)
(br 162
(k 6 18 0x4bd271592e65a4e295751caf92316e060a4eb996926257cd09435449d9352e2162b0897aca5d42dd1d0c4a4a52c9d9232c24bc85)
(br 153
(k 7 23 0xafa4aa3867a7627623aa384c4a7aaeb28550ea2625a898ada23aa18c90abaa2b88ab91a5b95d0a896e4eca3a520914948eb0a24a24a9d98215f3065b8b899e4ecb08bd182ba8a392a2c22552f0c104b867a4a8eaa25742dc5c8a15a43048d2ca244588aeae2286c298108d1874bd61181129474451614ec264951432d5551510732dc8e8cf24e1824692f4d4254b296119b4d517)
(k 8 27 0xa10479763324944e8ab2ae4d8b90991d46489298252d312ba554254c088528e6152904da6248862d250fe21c3396d0c1244ab9692fa2e42ed2912a0a34a4b2aaa2d55112513118256446989132694594acb3256cb48b512a57494a8e5785cd5930a544aa8892526b832a948c950d23185017d472ac9f8cda4a23cbbaaa5ecad855ad612a989170bf59448c6712e4bc27e5e99e1224284c8cf11a2ac9897b2b652c5e85c86311e57832922147554c126c30a5cc448754943496b10a5dc4692f2ca2e5630a895ebf85e87b25e25e58855a622525c8bf0552344d828c7b33cbb05c86951c565632aa5a81769f8c292551c25d73252558cba5e224d74440f66788f1822bc438bc97351c26c448b534a51ca78c117e979172464a535)))))
(br 145
(br 89
(k 6 15 0x25e31c2f46394621c889430bd19257890a7e25e30442a2a1514c46b8578a59ae53c559771164ed2510e50c889322964546392f28644491058a662e6a197224a2a4b7943232524888b11922e51d)
(br 138
(k 6 22 0x1821f453d5515551429ea1afe1c44857514322cb189b0c14944983e9325ac6785849f88b2eea18ea21428cd72e24bc48919)
(k 8 28 0x5184388313e5ac928652c614d28a4f9561512bc50a421464598210e2c8928ea15e50cce9611022244a89393228eba96b01f4af28c4c9755342bc752f413e19cc10d25a88514304687510a5194551cba89519b484bb96b1654942356331c2fc2fc754bc2f43049f13a26c468b10e25c44597226611a25e93a624649112128619c4592f2669f89399215e17e9394d151594458850ea4c45c8914ec2645a92f1222e4989250b9aa2999711422c48c8c94740ea31c998a128ca893f1065849d88b172494cf06792f4cc9d89b24c19e9794b10e254c39751262a44091927e604b8929242544588af0fe3245e9ae17e0544bf28cc49911914a5551815945946505592f172b299558c554a6b0a2c642851caf5fc2c4978989431325acbb97f28e6549797a1a45c96a9397104c95e9d8429552ea4949885f96a8e84d91d13a56c9f93b16a2e4cf0b124c13e4bc56c9926e2549d8af49c438931622f4d711d22d11)))
(br 87
(k 7 35 0x13124e4e45f8a291e5b4b18d723a1d45aa2e494af9210b98235730822e45388b1220fa9c9312525542e45897e584c10ea2dc5097653caf88923211a9f93716a9d84ccb724c49d5913b2644651f12a17e45d1108d26c51887)
(br 67
(k 1 0 0x0)
(br 93
(br 152
(k 6 24 0x2c64cd251460f4ae85511a1d4429112724748c8b912f16e4fca889f13b26cb52ca5149a855d4b45428cb09573224744a8b7296c389392527e4449ca6e252b4845d3327e52d43)
(br 153
(k 8 30 0x5f827c524bf0f6284b3925272608830bd28c2e451a8609127c518e622e4947d2322528e89524293826ca333c49d3b1ae58435cb71260b60932e61bc8f19e0aa214a911a2d4599ae2545b49717e52c2094f16112a2d4a313e2424651d09b2525085248b962cc8aab0e23a2c4b908ba72a286485093e1725888ca7615c2c44f8c6162188bd09b33c58c5090a1548ba4e27228c9289aa7e4885d51d1621e4154911ec08d26c2f45c93e58c2353906f2c43d89149c28a5552724a9d850a2e484b098212135c8e94f34223a9c85891d4646654b2d25842a83e982272a29872dd2f)
(k 7 24 0x4fcab5cc5f89c86b89b23c5394f2322e432835c8f1725a86b8b99365b858d1149cb2860d7510a534b2a8a1635f45e86529e4744893f4945fa5e222a589c8d71ec2445c8a1252614b88b7156444a796108d16e9098222c52c8c92f16e22c444b928a8b88895919e29aa5aa22b21821ec4991d2ea60d2f18352cc285f9561822fd3f16e53cb0aaa0ac91e3045b8c925260ca4a5e594a19532a22ac488b912752c4591712747537)))
(k 7 26 0xa31190d747c8e9624fc428bf22e0b135d612d21aea48a490223ea68a112f0d71625ba4213635cc711723a45825e4fa724889087d0d22145e8a128a5a49c8913029284591f23a2724d9320c7134b0a9e13a2dc9a88511e4944fd3b2e26044591d4a42428e92929ea185c92127228ca29825442fd31))))))))
(br 164
(k 1 0 0x0)
(br 153
(k 1 0 0x0)
(br 156
(k 1 0 0x0)
(br 137
(br 95
(k 1 0 0x0)
(br 138
(br 160
(k 1 0 0x0)
(br 148
(k 7 28 0xb90ca1543f88311e39c4b87d0b93046b85b916172b788705099e4d44195f2d223cab9452863045ba361421025c8cf2be1b4ab05c9369383e8e70ea2ecaf0e90a396f3a49a94b0ea474c49450ab50c2c9232bc4997b0c10ba23c8e89325e514a78a325c2a69aa3630e678bb23426c5b90a2422e45cc91959166608851424948d89311d514979430b21c4ad0bb25446c99152344698bd)
(br 140
(k 4 14 0x26a52cad2424b45a8b11474c4918d31a22f45c93f)
(k 8 36 0x23a131584bd893352614b991d2de1164fd2b29e262398aeaae342bc8aca3e03cac698ad226a409722541ae959520a92e44895a15626a5b9662b29292d17d48435c5596a07716e52d3528e16e8f9552862ba5149aa62153514630454ac598958ab2c42c8468b72ee9084693122c40982045956578fe2c24c4af8b12ae4acbb92525a554a795346c2cc4b89316a1cd2f0a994f2e4a28a92422d497a4e1571621024b9474bca194b05b28e939531436c45853f08f2ac51d35159304495810a1947584a294b0f21f42c84ab2e2149a8c14c415650a5a1472c4a991b0f22143e87329e2b4508815c4908b09250b5484988ab2dcbb13216635c4b88109724e4d83787511b2ccad13f21c2ed812420b23484796e2343e85b92f1cc98859cbb28e2b29384da6252cba8a992e24ec088da561421447909710e9f97216e4c99e748458264b328c3b9271561726b92f24a3445e9531a62bd23))))
(br 141
(br 91
(k 1 0 0x0)
(br 105
(k 1 0 0x0)
(br 115
(k 1 0 0x0)
(br 65
(k 4 11 0x31e0fe6b8ab10e47c4d92b2be24c33877)
(br 107
(k 7 23 0x94813c428ad152504438330de5992f2e66784d4678b32e51d08f2f42ac5e91d1cc0b31fccf2a619c4388b15c52c938851522f4398da15644811ccf0e61fc4388f2e61bc9907f135254a0839ac618cbc9211422cc4e89113228c4595e22215e8e91a15e5888c92d0bd1ccb5)
(br 103
(k 6 25 0xe624a3e889262514a589511a244c584f15116c26cad1322225289d14b3425c88749c29e5d8ee0ee498a0953176114b291d28c172938ce0de5bc9a9632a24ec338332cc11d5f)
(k 8 28 0x9396f1364fcad91f27624c5995f2f417a578a92ac4d49d83716a63caface23c5c8b38ce4bcc386f10a14a1265c92912a2042ac5298f0451dc8e89daf24fc1bd2f0d25046bc8c91115660ca895b29e5cc978af31230aa0926ab82b8fe2f258840ba26ec342378dfa962c52717358c1d4548a113628c368ad12a204428b11220dc3f8bd296598198ab17a1dc8f0989612a6a294f0a91665294126a254156ab90224e3d8371272f459d752c624ea584a49887d1225c89494a464348b312a1ecdb833aea2f4470da2c41dc8f61c2b42e9412c656c24d9724a5849893529666c5a87b484bb09f91112a2b4b08ab25a4845283b92754cbb0b1244948b92561769780eeb29769885d95f26c554c116a4ecb3aee0ad95e5c8ab0a961c87)))))))
(br 105
(k 1 0 0x0)
(br 144
(k 8 38 0x1252ea4d4548519812ea19cd29930e25743c8850ae1fc9f8399521bc4b89b514c5834ac21825989fa3a2545288f0a50ad194609471522543a88f14324c558c28e665c8c89493614ab084d96a5d89d85da963d8254af0972948899b16a2be3388f22e35d6f0b196e438568ca9564685d8a5204515271ce2523047393a1d21d294935097254505bd2864943a5a70a54442753f05d94a235450bb062568a095216647874a4617428c8924e53c2b45b8e62ac5a99e2c4688c9)
(br 147
(k 8 41 0x2d95e35c42a4aa287512e5b4ae95526a5f4495511025a4286204a597a8893115310a8c84d8cf254488a294a62c33c4b04799e2444d8d62841ae8895a15e589291530970652c54506a55433c550ea2142a56916a2844a85ea8e1224b48115a0ad15e47881286888a992f2828c8a88814d4284a50a528a255310c794a9497608f5444888114b444b486b2622b458929264468870444af12eaa8bb0ca21c988cf28a15a9a8c594a5c82952930a254408a92324b4928991622d49d09b1765545898239c64819e74a8a4444e8d106d2e4648c14acad8ab)
(k 8 33 0x8f0b705b23c24c972bc4582d87f26c25c54911116584bb0bb1c417aa087f0824448e9511162ecab2aa4d41f4750bd28c9885649889a9ae5593b11623c950892623c85e85e88b8b6a98a323a1d49914b4a40fa2acbb28412e5dc9b14219c810a32742ac9110e39c24c5e8811221f4398a91424f4b314a146184c49692b21044c86b9424fcb782a8e24640c25e84b976464a887158454c559414442ed430309d2ca86ba5e1411cc3891111621c498d22745291d262204b507b16e0bd0af09715e3987d2dc9787b3a4ae91215e2dc9592f282518559420d29f8644652ec2ec910e72cc5749d0730fa5443490228258cb790e0453a4acad21029493111e5c44c9113042ec50850952464b08890bb2544c94b1225c4515310bb15c2f56f0e92cc12e5b93a2c2888284972043a52914a2ac5a99e344648b9)))))))
(br 162
(k 1 0 0x0)
(br 151
(k 1 0 0x0)
(br 136
(br 141
(k 8 31 0x6d13d2625e9712a21c49f97913a4ac9baaa2ea4283eafa27ac288712217215ea98b111a5286503c97a3a96507514e64d1d0a594a5a84284287f294488af0ca2545a96523a5988e9310a52444c47b0fa49c4d88f0a52143a86d13108f4f4bd16a23a114a89530da28c3d88f1225c82953d26e23c2e8750fa254b08229724089da8214a2d4b113130a0555c4b92a25044dd3b30e2bc932ec2ec2e5554a42c2a79652e224c4c8b524647c95a2a09552c9d93727a5e4a894110e6148e87d22a594448912ea2d44ea5a23a1ed2105926e4642d46d0b52c44091f2626984c4a51ae176cd86d12210ec29271465d429e554bb47426d2d0b311d2149904295a28d41155069294a722a26e52c1e5311754f44f55112217aa09720a52ec5c8651324ac96915296b28aa857274cf)
(br 147
(k 8 27 0x578478a993662c54cd72e652c91852caf25c2bca32f412a1762b91e58823c9887f162224a197a4f8368af244e69b71554741f43d8a592e23ca094d23e35c408a1aaa2d45e9721532bc4f8a30d61ec4d87120c2bca593f262204990a52aa2d4968bd1329b85384f8e628c4b8af036932479a61720922e44b88f13b2546648127e34a9b92115a528d71062652905196a2e4488830d726d2b13b21c52c9593b27e1d44b8a5282468242242a69a61a63697b25a53c9b8952d49d0c59723164ac47aaa1f4408a30bb1044289111211e5e85da6e0eaa089ba4a17a4a8528ad4744189b932274cf)
(k 7 31 0x8b15e54c9e89910e26c4e8a515a51c588a9ac650467839a8629c4fd2309fa2a5985e85595e51c9494114f2529f88f10e26c5289d2dc428564a187f10a2645a89129e20d1511229c3e89516654cb197113a204b68a522ea59510b723a90845a760309ae458ad33e1fc5e94b12253c398b32c655c9193b1729b86b8b916a4c51f023d2d26e5749096a48c4e88511a2c4484550af2944094b0fa244b691d262698bb)))
(k 1 0 0x0)))))))))))))),
(br 132
(br 96
(br 97
(br 86
(k 8 24 0x13b484ba93d2060a740c5911e0b23b90f17a29a4ad1113b4a41751508f1151434bc4d2725140954b1210ba4545394b18eac8ab0574a4b798147c2055501dd1f5644794307e234488a4a8a0e23288114308f1d44d15328e2d822a5207749c3b0aaa56338a28c711e9789ca1e0ca244bd28c23c851550751dc5a82b8771cc8a88508250894847a8a5849083a9420776151f0bb4bc4a57725628a2f694aaa11eba82da2a10a13c5d9151455849092b25e4447f12922a938c58c5a4228ea289dac24448a8449154a457d2b056104ab44c47ca68c2a2223e94915296514c889daf25ac4ad2f07619c4bc5352714e24e515210bd0b65acab50c6653912121e40d6107525e224938af82c97a4285b29a1c4c292907a9e8b892928a5849592f0ce0d45145944c1641655755505)
(br 80
(k 8 23 0x2d4572c64bc5d8cea565844ad154dc43c3510610a9484485a0ee21c9b8b0b063a8a3028c890ee3a88a90a5581dd152aa0b45a88a13e2ad65039aae226a6889ac2226c19332ce4dc9790f0251345da8a0a28aea38910ce24e9b83b16a0c2878a325e4ac9b05d073256979211465383b8670b193e4497308743c1755516322a2ec5557758428ca70873526342c9492aa54c9d8bb11a28c8a84fa5e5cc4543444c5584f10e4a44a4a694351426d1507a48427cb508507a0da4fa1e08510e2ac9b9361a8368b5164214911061d48f)
(br 83
(k 7 22 0x1970410ba20a8f94932e09628682aea066a290d0754545148282e4484f30208e5184faaa25e1a48710f1ac484bb0891051b49b0750ca4780bc43a4e0ab21d05143276908a98b625aa28aaa3e2aa98890927434911050e60fe4094521e0d48694923e1ac1ac8f04d13c958369436041d48711f2f221a2d90f4a485)
(br 77
(k 7 25 0x25e479372764148989f0da21c5a83689f20a388832420bb06f2f48f24419c0d63383b2d48913915727d2908f31c4cd8b2560d6244a30355542565d893a92206b39130774dc4496f10e27c8d08903b8570de4b44b1acab04cc850fe1848f0da4842e87126e204aa84796a266a285a8bb24e958489464bc23c3b88713e468b798e12255a6225e4dc2143b9452aaa6887a2610e90843ac21852152906931c4e4ab0bd28d0d)
(k 8 25 0x2c60cd0526e5343188b0da21c388368b08652442148b2ac3084894613e3a8a18fe0a3144898492761649786730a43c1d49f2422264896a2425945a92f08e15c2ec9f09a43c28c751131fc349020ea16a5245d893a064848685da264dcab1b643c97ae625216c22a1fc470be08e8886718e1d41d48f0ee5188a88213e4888f90a0b62c85192943423c8d06508a12c8a8750b63582da6e0b61643590d2564393b12d09f41454c4e56f2c2a18a3b5e286ce8a4a7662c9b89ca2a51460423ca19811462a68893e4e49ba3e0852724fa5224e4e50d12711f4152119d2865948292710a4dc438a197a9584f88b076174178430d65ac5185f0fe259560a30fe31cab10e59c8688f0914e41d52f11519c8796a4481dc7510a49c44844a1a22c478a5a5223483)))))
(br 109
(br 52
(k 8 29 0x3a94211e629112861bc4385520a4549c8bf10a20444820c5e8870bd26d450f61644a49ca0a1c416d1505a11c8f8908fa12ea98a107b3142fc3b09b23ca9039976488314bb1242a49921a1940e621cbd0ca284a99112861d44c96a2260e643843a5647c979112a61d44c8338571420e6b48628ee21c8892111361459cbb0a91424b84da2a30a8fa520993142b82d30658c438652425245a85a8ea454b2a4e0ce21c94a1a22210a0ee3142caae584bf4149f07711a1bc256a283d0e2204468831224e44c85522a214970ca2245aa3612d0994a45553b28e28426cbd44cb985a52927655d4f1134544a55312f2ae869490a2a5e908b1a2212e10e2086546c56c8d94726621d39094a8e2844697f06755c8d91143c53c8d94914c02f2854f09126c3d86f25251c234a9048aca1bc2d0831422d44907f20443c5308d1365f811a5d88525c408872221eca194721e328438948ca4ca2e47cb3)
(br 57
(br 93
(k 5 18 0xee8d88b0a62440a655b0a4bc3d83b93e142268810de2fc4186716622e5488f)
(k 8 25 0x9092e5343a88d22656c4f84f8f614c56c3711e25a4ad2f03f1114bd630832362384b91b60c4bc46d2b1ac4bcb19390974ac5489793660cad8b554c23c1f8531065548d8770869d84bc9c8775dc5709f10a1dc61d1319c23655a3e2aa4b42b64c51109b4a52b12b1d41dd4912b58c2b89582b93e2d442a5e24244c6712b2ee23ca98ada269d83f8a98ea2382cd2921a9c88d8a7a5634e9d8530a919c46c5725a5256f0ab1661bc5489b17e58c4f95360c4585086f13d3661d4a498b2a656c9792d2524e4b88aaa564f85491e11d1f55c27c2222981b9132f2ab86329a5a4ab0f619c9785a85592220c338811321ec5649f29a26c97afe2a6b18979550914ec36a1a2c6908205554a4242628891365bca691b2a4434bf49c2cc1229c9562a4198a125615222c4d88d11411a8d8ea0ae25c830a10fc2345a8ce1423d82349160c1fd6312b2729783b92b47d17))
(br 72
(k 8 21 0x10227c204971564c4908a313b2ec25e8987b1464acbd0a292e3145a8770f6554a395d10a9689d94225e1564296512e4784685d9569c825a42a8a23d0f15d1121dc4293929648426d2b22e4bd110711021124baa611e15628a8996f0be4f8a347c2045ac890891ac2982f18a20c3d92f13b1424d87749c08707d45cab15c2cc8d13212e6285d8c511e1ac898572ae5152f0de49c8f8770f611a21c8795517a4c4a118328c1fcb546c4ec26c5590a43c5d9210ee47c504a111f554988438772d4144c514627d0d)
(br 77
(k 7 25 0x7b2cca493b43c9782cc8527c265652aa2268a89724214521e59a2e1525144f8bd2042f48309c97a51897a2209f15d530a321e2a44296f49c2ae4287d24225e8b96712e49c4495510628d0d0bd11226455ca910a19c9788d13e9585187d1dc27c55c8ba1a5a84e49892b0fe4f95610d2924ed0f11e10a469111294bc434bd2fe58c2d5551322265583512e4aca1)
(br 67
(k 8 29 0x368b308927c5584c8fa1c44b8b507f2145493b04928444c810939022ac4288b12e2f43e8a122e4ec8d8ea0fe2560c23a9421dc2cc850ce4682841b23c1422a48d17e2cc6b09707f28e5592d10a69c8283d17e4ecad82ca72194b787b1591d449c9f075236a686721e22646c8f10f4342a45e8851461c811cab0ce2fc328b51442de9693b12e4084aca344444c47887a72262a3867156504a58cba5645c8d93b4a44505588f1d4c288115219c5a96710625c49c828bfb422cc4193927c25cbf0bf43c57)
(k 8 25 0x811d42642ae3f91a1b41e85911f22c4283a88885da768d82b25c1f9560bca8a4b87510a264bd07710a28645a8e2569787b09720c1dc8f0a292e2acb304289d91e25cab11220c570a795649c208890ee22c51a1a2362650f0428970f61d51b2aa23445842a1a0ea2acaa8492264bc7f0468ee938111450b4b18a6a8e236214570771461d50f10607f10d25c1e88a51c4c88324e1794208928c8788f1763384ac9715b2aca38b3176104a9097176234bf))))))
(br 85
(br 67
(k 8 28 0x8a2242361fd411425142194f24252c519432524148b93b11111a30e28d6129664d470455bc57cb79170a5ac2a3a2608a51c4dd3956d2b10509cad644d41306078448f623c23c0a64693b16c116a08a085e3b85a9036242344790a0ee2f6428f60f65e8286959032364449d89e0fe5988507f1cc5e86b0b61dca685d11223ca11d44a44794e28a4149392b2624b43f844893a26ba8a116a262cb859aaa112b2844a8223c5392226e2b24f49ba4e2868a87f26243494898a2616a28451c914842ee9b92746c4a41dc829395554b051c9149c4f51b26224e948aaa26b789e848a2652c9492157c5710518751c2aaa1862ad6484585131469584452b4e44f49ba9a05aadeb590516f5a44f53714643490a4e2d651c8291528a094604c54a42929092924e5484a5a14b443451d430852cc628a72aa0fe0ea3987110a5085e85625644d2d16b1dd1710325c9f)
(br 57
(br 139
(k 7 23 0x47c296969312722269e95320aab9633264ec9581223d8ea27c2184f8ae4dc3e850a4249d4305716629847ca582f34e49c1b9871051fcc99532560b8ee0a12b4aa92b24e5bc9d88b13614c1e84b32627826c4f1bc1dc3e8a12ec14c1d4bd0664b815a2eade158b199365c05c4f95325658c0185b13d0fea182b34e64c4852932e604318a109e53815cad2422851b)
(k 8 28 0x328a98b78b663d051360f64b8a9a4e09f0ccc086317611847ca75dc5545db064b4a48828b3129224bd09b033414850c71361125389e176908a109ca7a3b82d87753c4148fa962aa2aa2a6a1a0a484c099740c314258bb1532b4238829662843e87e0412ba524868b5242939390454ac1dc9711a2989e95329a50c5da6e1362844a43f0ea3585e89b14b2ae3583592e1734f44498a4dc2ed2146c25c1220dc9715d1314b24244c4686f13e5bc17a2351b0ee4f4ac92d1164ec65db710a5bc1d54314240c5d07e17944444c6b1794a4174710968ba46c98a9a2369d827c773361bc5388207744cb89633362d52103754cb2aae11b189282ab94344cc08632ca54c5db4e02e07e4f8a712e50c44d2105612e8d86629627847c772c6524a2895a962441b89097625ac989591b29c4b50327212129d430bb54c1768991f4ec3783b895a3e50d3d5dc47caa87d09e18c5d91b0c29b88892125218c4ad3731d5f))
(br 77
(k 7 18 0x914144ec19a4e0330ee2ba264dc25d2111306a95848a3610a4847f0c20913024c4a69370fabe8d627627695a722260ae4486b0914ac2d9170c20aeb787704b1fc5f0770e24e4828258d61ec3787f0c20552445a88917c2f09f1171fc3093706a484a10891215044788993e2422f8258d613e2288a94220a2143b8971ec3087a22e5544f015c7110a1943d839102166ba8b544c47937292174ad)
(br 157
(k 6 19 0xe224250ca9a0a20a4493921a4ac8f88f8fa20ab282b91a28a2285e88520a898a111e0ba44c331131132ec629652723b84f)
(k 8 25 0xaa8a149ca31764348194f1271033152104c8ea18c0deb18a3a428883782f2de31d4306b2ec57d1b4ac15328e3a9112f21c4a32420bd1f0752422aa8f931236214a296553455c9087a2222c85da2e2624548f8a32865344852725a10a4b8958bb11f5dc93947504504a38f623d1308d22655caf8890854444c91707754c5183f8891422f47518e2969c86f06b29c411470898ea2342f48f0e21123d8d613e8b88b0888629082a87e26e1f49885910222c868a72aa1c42d43107e16a56881a422345d01553d0f65ea8a16a4843a91715d206539452722d85a8908ea1fc4b8bb11e47c6505d59414e31c469410fe54d112725ac478908922042346b0a98821c44088f1d415c970ad16622454d1f2564850302f16649cbd4141ac448ad11e12e5e85b28c0de4487f12e23c3883110229c85044a4229c4781504a654869312ca5545194528491)))))
(br 79
(br 139
(br 57
(k 7 22 0x2421212b43f8f658c142a19761112ed2f1052cc4bc8305daa610cb78a70fe20abe93612752cb19971765f852d4526e524b09630b24344289eb5a604319972de2ec4d8a122c5ec50cbb16c07f2b459a8a2ec5089394b2d44c81989b142428979061762b89e9611d4166a2a0a1765f86344c10c2596f21c4bc2c2568a7414438439420c6898439134a4285371272fd2b)
(br 52
(k 8 21 0x16b2ec05726c9892b5aca387b1270b45390e2563183b0a112c50c5ac872aec185da6628e5544d8b4a665843153113149c4c494b0230a5552b176674514870c544430a94a5a898224444ad13621c868ba5248105a87612e49c6514512452c5728e4ac5d8b59025544ac7708544c0ba164814b44aca5a6e32e88862911111614aa90d21e9497e28a2ec2ed4b21e5f450846a6e4cc939110ea9088f9311571dc5d927272674cd81b30218c888bd4144149494525a2de8f96b21a6045ac5152916650cc0aae52553)
(k 8 22 0x30e429110ee4843d89c9662629693729643caa8a104e4b524e29c8a8ca112a28a903f2043149385a2844290e2261742fd1117a2a816640936124a183b17c55c5d9111022845e92209ca964386313724498877106286514a495725e26d3d09b1456851309b2fc2448115c4cc62440936674b895512f4a49c84892f55c9b9490872665fa1a21a1022ea3e21a15f4f48693652c9b897a5a1dc8faa604088b244899552aea299d3021022ceab9361768882d0922f505)))
(br 175
(k 8 26 0xa620c24244961252234888ad27a4593914311318322d4b2b618c7329e0329160ecad97b33689a661162ee3985626651cbf11343c52ca38a721c4cc509634bc25e8693940c59d5308f93155cb19210c5584a389490e1022c84096a43c1cc9094218a998a99229584a432957102959830764ccbb81321a50ca992f23e4c53709123c43c888bd28e1dc4dca488b484315052062fc59c25a260d24b82c8bf204478958665d858d2f27a4c43b94708f1572524c45708f2042aaab88729e56d0d1472ec4c51122a4849792d0e68984bd3361c4bd5310d29c4b50326e30229d2b26c12ca3)
(br 134
(k 5 18 0x282634b4aca22ac7893a262fea4850a4217aab893a7217a948a34bc52d1f2e25548788b)
(br 151
(k 8 22 0x14905d13d23d530a3ace8987508f146224209132445089391113126c479210961763d86717e25c898e608f56c8715352c55ca98398bf2a681965292146889275f4444478c618a54c8aad60a1ac240a562862ecc192d22623c44cbd29a2562f49caaea2835a9589a56cbb88f47c2f42e9430872a653c2f92d0e63d92b0a3b2a9083a9762864798323e5353708985d4b48285e9122fc9e96b1992964d85fa7229eab8a313314555cad18d25a43855d6d4ac988988aba7a6a45f52b26e20ac69392968884147314617c969372a652c5dd4747d29)
(br 71
(k 6 23 0x10e2fa43cb391525a4d94916350c40d210875dc0cc10c871ec5383b10522c41443c872a6484568a749c9b8998be0d226c4485f2924dcb5b162265189ea3e07b51d7b0e62221221d46294351c164692925acbb)
(k 8 27 0x33621ca69b32c618c0d2ad9152425d48f9632ae89933206244454490b49025248a9572ba58cc19330812063490f27218c5554558425222d1310e49c31a9615d49c1b9ab0fe43c8f9332063d831499899292256a78d2242938a29064e45dd0f2060f8a79110439454acd98913068996321e49ca18818f6b784585dc8b2c649c2a844c8b0c62f42a9271575f54b21e2844b03490249c7b09487a58c938920cc51b16043a5295af622650c20561256154199032925d84192b049122252328bd07b55c49c570830811ec5994d2c61551f06614324e568b307529c5d8e623e81a0a28a51aa6146256a187b17c17d2cca48772724b4a9a8e59c51c5fa560ec398a715349c44ca106743c9b0339152562050326652cdd9430e655c5f9274dc05728444d111462265e894a8661cb2949122262818b0a420caa28485291368788aa6e4e49395351d6b))))))
(br 94
(br 90
(k 6 17 0x9b026d3b2961d48715c958210a11143180588f31c489412a60445394eca591b09b2cc23ca121c1084d08913231c478de1643a92b4bc25e43a2614b21ca3)
(br 139
(k 8 28 0xce1668787509b20c3792b07b2ec27227aa285f4bca183d0961643696328e1d44c88310e43c4289e1364483f92b5dc1025994725620c1288910e82844c8724407f26c379810da2144f166094948508421361e84d89651c2f89909720c8787525622448aa61121763787510451c15315c9b07e51cac84b26e1ec4894f29650c298752562149e9052ec5d1051424f49b92b0ea5dc198890de2648d8871dc13c2e91520a194284174912ec408509361362095a13625221d4528e43c3b94b10a12e9e84ba264144548293d2eca9)
(k 8 26 0x21482a76164959432ee28e6390e20a308a3a2611e5684b89a1d459c6b0fe09722a43942142c48438c610f07540c8a90e14743c48a260ae3593323e2b4b3021ca90fa9d94326646c9587f09a18c4c84795a1d44886b1bc4b44ed0f2364c44892b57c5143094620a2cc4baa611e25c5097610a41426c7b09b1041ec750d609126cb30da03326c7d09b0fc2446304951c2448703f8ce25c869631060e65d86d1225084891208751c488892361fc990bb0339361cc9e8632c620c438de10a488992ee55c8f92728e2256502b53325c1324b8a115c338bb28e21436952132139414690a926c3e89105b1ac13c6311328426c8912721c8f14515247c5d94315a9583d89b0d65243684d9060fa4c96315b13945487256124318910ca1d4c707f1062723d8492560cc0c63e91f1663a8a108723c244ad28d2f)))
(br 70
(br 139
(k 8 40 0x5da765bca393329e4ac408d2568890f6434a987d04f10a4d97104f16c488568ba4a4c485f89755454c488ee6044c5132e60da2fd111452845dc7509715a50cc084297e444514a107d485750830a14bd1508505515c3294521c1428a9321225244398a1212624f43b902564d69111455744c571111266428870da3144ca0a28a524a987321a4ac5c4a486d17e2145087b21a1424388926d650568b34a48285685fa9251c3b9650b32854510554c25d1b21aab82b4970b31cc50a3e1660d21dcbb25616646c3d84f0e616c8323e284338871120ee1168f87b25ca9)
(k 8 27 0x13b1b420c2cc4149491b0d66388521c1d91f11e5488d8e61d420a5149398e5685fa561fc15a3d9162421b44090d21e4cc959272261d43587f0de4884144288f3065ac3793715a4ccb30ce20c958890d64549b08687529e22487256508428a913b31d5f0911525d83387b09b2b49711b24e40c3e8911162ec21ca112e4ac3795f18c44c5093929643ca29461522cc4daa628a2cc2cd3914b58c4287f2b62443a89725614231c479492b6518568b3059a8619c730991f45485497617c3f8569421462845989112e4384b90a3d8398b310d26c3695713b2b612e3998e0971cc490ad1364782b4bb51c2cc5f0a91763e8568c61664c854a5615a23c3586d0c23a84790e15a488a488715a26c868a928c6f08713b2cc629310d64dca59570f6176819110fe18c2cc990fa25c4d8a32fd2f))
(br 139
(k 7 20 0x27227a4183523e16c29c94a5e22c51c3e96608421c0e8d208746cc505725e9b83182caae4b4458439664dc8fb1229a4f5530a70b221cb89632922048f85392929254c2c87525e1fc8f8ae25c4593713c0da2cd534142924387d0da54c318732840ae598752a62048f8bf2664147b0b310e8984286926e52c9588b16625c4cd1511526c369051051cca9)
(k 8 22 0x9490e47c4b91b09a087236b282690323e1cd052cc11b31c8708722643cb30fe25c3998a06921c398c645449c398aaa362143192929c10694863a5a45498abe11b21c4144094e1ac9b89b2be488a1889a062158914718a1948da562522064388192b31c8d8de11b214a10b318e3a84dd3b06949c6285b0d64543f92b22646cb514654c29c47cc503588925a52c9d84b0b646c8709a26c4f41087d1364b43d9221d4810910911bc40c672521224293701d276598448ea3681bcc72c24cc9694b24ea48518870ba4145a96522a2143e86f4e42ba538850da52431cc522626c5a86215d21ca104d0b34549d89107b47c9391b2c61fc4b88d88f29250c4086b29651ca994e09a54d2b14244c590810c521c42843a0a2263d889ac623c21c1d2a52f))))))))
(br 136
(br 80
(br 113
(k 6 20 0x899272a6574a692d2362445351727614a2ac7b10229c45c9096612e29cae94d2364ec8985d15e4c84793e2423c89308d9666786d)
(br 149
(k 8 27 0xcf0c32d620c499150a51371865a95a1143a8c60c64297f2ae50c294584850da2d49085d12427c61b3629c20ca306b54c294bd07f14e1c4528529869482b45e8fe30cab0ce8a3a5a2d4b78e2114cc9512fa594b695503f14e19c6d26254c948a31375245e98a19b2045582d52f21433cc307322c4bcad04f87e1fc5a88318c2043a93b1b61584f8ce21c4d8569263365385588705e5742295328c2aeae9154a42d4439372f44b07115a2041fcbb25c10224c54c4d8770c62b88b25a33cb508121c21ca322625c948592ba2b254c978a5aa22a64f825d2f31a43cd08d72b255ca489b4dc9896d18a44c5197a0b51cc438c52861a4db11a29235cab0ab29c9905a8558a32043695d5044c843a9614a314bd12f45429c43a522a2505370bb4842ecad09710e5448a89b26e49850d1545c44cb29a507152d3146c22a8d9372aa44c6d8ab2421d4214a511229c7d)
(br 77
(k 7 21 0x1852f05aa4e22ccd89715e2f48f03fa52a583ca1e11d4bcaa96711243d1b03b09f2524dd2f08f30c4690f15e3684a43c9322345986b14a4ec1b49321e3988d94617a6d81cca51122bc5684525228c3c88e96a9085e8a30b31d4529020c252c6d95616a23caa92226e27c948730af1b44dc578ba296438ab122102518db0db43c1b51b1292c2ae8a49064285e8b087523c55852a424c42291b15a1769481d56124e6a4989ad186aa84f8872d513)
(br 85
(k 7 24 0x2fa2241847729651c1a915102214528f62cc5e84846b8bb1ecb29152965554316d2ba534ba96522a5544291e17a988711322862148a95f23a554a3044a866d8429430c5484a595523a4ec988429b6295491212b429651caf95962cb79612a245c9095515553458ca508946c2952912150c51d3b1211025683ba628985194d2525548e8a50d6186908a5a6e1468a8568752361f4cf2622cd1f)
(br 59
(k 7 22 0x47c519864c452d1508546c4c48e99e2269688aa5222a568b5a6e17630c3aaaa122ac84f8cf4842b48193b2ca4543891b12747cb094114b21c29256a4236c4289ba8e4b420c4595715e264368bd23e49ca389f44c46ca309da924b421c6789f4dc4dd1b09f54c46ca3116478a586b94644d312d44dca393b0e613b4dd272a636c5551f1614c436d0f11b28c43c9092d24e4789692740cc5)
(br 152
(k 3 4 0x368a3454315ad)
(br 86
(k 8 22 0xa30814a48d8732761644983c8b511530c2a2a4a3a978584d6aaa8985192f1124dc4503fa5e44ca50d714b1ccbd0790b224c4488d0d21c4cc845146ac86785915e2f46180511a1841a81508a2941e4aaaae16a8789483c94a45427845137524250b5214571512b247cb694d08ea2a3c9552261142c82d84a6644b8af17425257cbe8971e4ae94123a0fe2d55927653446ca50a555c524850a51148795514915e51b0a14d28252cc296a29a8d91f2926344b85daba4a4b6a4225e2965a9172925741e52924e4eca6957079554878a8a422362f4a49a511b25258ca3941292ae88f0792041fd5507943c1e4af1665287a2ba21491)
(k 8 29 0x45ca5823a9d9290fe4c84f97630c2047b4bcab89784f8f65e83aab2244ae82e8da26eaa84084096a1b4ae8bd1ac8788b8a1a964bd1b15523643c399b617a6289691d1221843195d2aa43c5552928c27c368c31762aa3d88544c18a9b9131022d4ae92929a9084783d95327617ca58810e643c4f83330c3f86113229c0b61fc4c86712625c3997a8a85295e01d295652da28c3e86d1850da54c850ea27611e358931161e4a692120636ca994b0812a6518852d41cc8d05bd2750c4850313b54c4294b1b628c2b29683d21e948a1a26628908bd46c89))))))))
(br 164
(br 170
(k 7 22 0x8709d96a5f93715e0ae3e8a70af1ac5dd1717752c26c5f93e0f2a989b8bf1dc2962fc638f2574ad08726e19ea59571cc55cab0c710e0494acc54142d4a99b62567193210e314638b321e2fc7188d186504569462a638c2655914636c8f)
(br 93
(k 1 1 0x85)
(br 52
(k 6 21 0x2ca2d48e81245a85f98e166b28a514e14a2d473264c50bf2b418a9791e1327185a902484484551b6153224598c70923142aa0a0e3294828f223a3686185289931ca597d5742b515)
(br 48
(k 8 30 0x10f0a52bc628ab1ae20c0b31125289b4dc295052ba0a52cc458bd0fe24c4d87710635c294af2a61048298e234368529564c84bc9903a0e42293711a17e2a9532b42bc315051d4264599054544545584b8b317a529020fe2645291d08a4bc4385b2d243c5f88795e234568439662048511d38c1ae47c4c9560894aca509343c9784c8ab19421d9907b2f447d5b1b652c2245688520449ce328c17517a528518fa0f6328450da448828a318c1283d1655742a8750a320a428ad08d454598421122b48a93112626c2b4a325e10f314164c329428ccf1052044bcb31b64784144788910a4c8529021042f89b0425048e8451860043984791a38c544ad0bd1943141d0fa1b42651508115a2148291d0fa4e4628aa26831cad10515a0d65294d0aa1d4bd0fa1124288f1c623479)
(br 44
(k 8 30 0x2b95e4298d3aa1f44582b9661941ba6e1348e82eae293252862aca099294810c523a5ec3f89313e2bce30af2ca22c6d92123cae84c8da0a511e5e87f17e21c25cb324222d050629322fcae9050da538958a50d718c2084f16b1b65e85d4c50dc2f48f08530c47cb308f21c315212ac12f276c6821caf09929c59aea132558c30992f4594650da104490a50c4ae98e15d31a1b4328a709f5b4891024747904494a4684dcbf18610a628972fa1fc3688d14e1f4c691d17a5b45508514a10a264c52ca0dc2650f2426348e95d0810f44dc31121414168c70c71542948f06d665950bf04927d1501c90a454ad)
(br 40
(k 8 31 0xab14e072074b51660810ce4497528c5bca501589a2de5287f0e65b43d83537a4143e8850670d72d44297a2340ca5a9024c89ba9610a1ed030650c72ee5e8320339125a8a30928a85184085584d0cc990892341085e8f638c4b0b50b521c5588795e35c8291514a12816343c408c6e282254d2d48284ca2a18a1087b27218895aba1532d48194b08a4ac8a95d20a1dc5388a8fa2346285eb8a3683f8852da14a18e26cb522a17a828cf17e314990c51ec33cb30fa16a368e312b2ac3d0c521e204478528ce1b423cb52ba4145387b11a0846b93922a2f4550a32965748a84d0ca11c9c87311626c538850c52d65a8bd11523c3f8b31d438c264a515e2cc830a51530ea4148a8831ae578cf18629c4d8a30a516a6385a84d1864088d1e40ee314479592065ecab84397e26c074408b315e29c558e61f41024f43eaca214a512727ab79321e410a62b0a4e48a9211b61551d)
(br 36
(br 16
(k 6 20 0x214629212a2234528af17e08959457b1a20a618c693d754128790674c50af59413e338a315622ca510635c28c1514d1d41d52b16514a534850bd0bd27d6d224112528f2ba855039454538b3)
(br 70
(k 3 3 0x1324140c4a5)
(br 24
(k 6 22 0x528b518e2bc4f87d05290a27c890c52acac8128a521e4bca30ce30c3d82656518ac68811b6104315210e31123c90507198a2a915)
(br 113
(k 4 11 0x1461ecbf156104538892722bc678b3)
(br 60
(k 6 15 0x650e631c5a97a25c4585505a114538a314a14a414c689b8ea16a8a823c5a98d044578a70ee5b5392642d51d)
(k 8 33 0xae27c338a30ca12c378088c61542287310e29c214478089861dc6d8bd0c65a82d0af13e2cc4b8a317e19c6388b10635c31863a0a29c074410632142bc750d72ac17e28c1110a18c3b8d70ea8e86d9051165ac8e8bf1461d4c52640d631c3a8890fe33c6d9051561662ac732642f8c308a154224a317e25c539020db2ac4386705997a2148e93222c5392b1461dc5f8519023e827c634990fe28cbd2421142a8650da0632f485206022879150992042256523a3d817b29628c1d2f4558a7046ba82f05220c1a8b3186114578a68ca112b180893e7044dc7d1053145951d1757541281f90326228c9391d15e1944f94d3825a8c688789f5d4750991535bc4f8972964adbd10a154a50194110f61d48e8a70bf26e29c598bd2943b83298a26e6b84086d16a27c6d91554c990aa17c18e5a88211d2645a88f18a518c30e60044d))))))
(br 54
(k 8 29 0x16a0972963190f25e5185a90e25667847a4245419c499021561d49b8e327c2044f2ba09728d0512f29c10a8288725e27c298672f41565e89f0dc8909a16a3c8b300247423c718a3a5e47c298890e64c427d2b0b51340e4599ae1020e847a3a20a3c84484d09f2f40e8af0f24d82d46528c3b8408fa29c1ccab0d71122cc3113d0d633ca58ab16627c5187723a3a93223412e5189b0c52bc4bc628452ca4283ca6e47452d150bd33c314c70e629c598810845ac0f4791ec0ea5744690522441)
(br 61
(k 7 26 0x16b1862bc5f8a31321348914a2da228074bf18620c0ca4488311e0b48280109a5442297a26cb98ad14624e7184f8821328a8f214a3e84f88520652c9088f0fa2ac6188922a408638851861d45693123a35c9c85b0020842287d072454208bd1542948d0a52cc011206319122942156b31429565)
(br 113
(k 2 2 0x44899)
(br 86
(k 6 20 0x7318e5f40f26b8c71561322ac908cf126534892d48295d0ab0b6428c288a0c71e42312f0d41025a80210a478428421363288a8a51544bcb3)
(k 8 26 0x12623e21430cb51025589b14e15c9b8730b523c4844087a07d2accf08a1152ca5a8ce0ea5784d0cf1e421c18ade13e5f824c8f08f27c318089563141b86709a25c3f8812f40ea4bcb52562acc705e83a1262a84d16510a574312944684086306ba3a2d62063194b22a9b831b36594166408a31264dcb5aa65a8328a997a578214b311227c538a32fa26cba9056b42244d83d13e558448bd16618c4589329a1d41a94a03a26c6b88b13e1125e9052ca25c518a703296a5991d13410227c6529a1d4458731675bc8a8632b24788e9152ca13121c474b2a5e328752a62acc70a51f443c4dcb513d0ea478a509f33c21d051462a6638a712b2fc2723a90514e9784dcbf1ae6144b87d14e2bc47a3a3c8c28828f223d6d0318a314a088bd18e1d43998a2349904789f08a454618310e625c5786297e28c5390a5945292110223421))))))))))))
(br 166
(br 152
(k 6 32 0x28e5a8690e655c21c9f14e2ac638899ae5942d43525a4c8250c20676948515e34a36c9e92714a0d4638650c4008392da1542041d20a1f46193908a5745e8bb)
(br 188
(k 7 30 0x2945e8cf156714bf94b11f14a619b520644c4f8e32246554714b45cb89990b5204b284f55313e6d46b913176594ae9995d4b08b88d746c47c56a721132f52d05a91250ca99392962ec8185aa362ea5c4a510f2766648d98b1562ec9c95329693a6e14a9485a8d215a82955)
(br 20
(k 8 30 0x15a6145bd3d2c27141e49e8ad10e46c47c61a4252cb18db4ec22e879612e24283da2627a3385293e10a948948db1aca085aa5a2d2584909290d62c2bfb2a27645c559592be5a4358e331652c899412364b452aea3024a4b396935240c898a1b4e5c43a8852ea5bc71842ac2a384797113e9c8438bd1361d4a98ab13e40c4b94b272174338b49392e24285297e14a56a6e1f45d48d99d35cb291204f8ad282c28879752ae16caf102594b48bf18e29c519126542f561242094348555b415a6196115e82955)
(br 170
(k 7 28 0x9b8bf27a0ea939652d20b4b515e1a4529325049492d09a4e43081504a14b14649c9493915a4c91327a1b61e8528c20544b49b93d23e49c949412725a4be9b10d212856b1a18821e0e4bd93b2364b5c1204529b93624a49c9412d25646d8790d4b681d20a1543e845)
(br 130
(k 5 16 0x153224249b53525f4cc96d08a214b893918e5849e881)
(br 178
(k 4 7 0x9393254422571272504b5)
(br 68
(k 8 26 0x7a08f97a5ec81b4a4ec89917282485752b20e410a569271272f4af98715f59cb891319e5f450d2d0a54a443c94a6e09698e23c4f94a36c7108526414327a5e90a1c8358c70fa5fb0a2ea61595030a420ad21e27d210ea4b49b899206d285297a35c174395842963c91b2c256c9b88da1e1a45e88193e1344787d282ce84a48d88f21e47c538ad1560c42ea9099d31ca510a1f46b8aa2821cc818930d70ab30c498db21e51c818a1aee9084c8d221452d6f0c31ae36ca59131148b89d90f46c58c559474b49c850cc35c446c6b8c32f4276879af2ce46cb48d72e2276a196125a4e55309319e35c4f4c306b54ca58bf08119c4e54115a9b96a0b0893b0a40c9b8af30c14687927206204a093710e638bf0af1ac0f2a389f15a23cbd2949c92d0c20e8504ac94b0ca5ecb49612f42b52910f2fc2a94727231cca8812e24856d)
(k 6 16 0x6bb0a4b4348c725267443c44cad2941a40e29693e47c36caca4e25a51c9da265a836d8554c9c854c85286b685988da6e0e28f9390a54a53d26461941))))))))
(br 76
(br 98
(k 8 37 0x9108b8cca1e554a18b24ec43d7123e40c8291330a4c4b325e0e621e9b82983b23e0bc319752964bc968492a61dc6b84392222454d050fa4f88309f25c2685111318427c8f13d21e8d848839a5651c4490f294bd1290c238c8b0970c210e05721cbd0764bc899570d24281d2fc3322c91b24c6648192b25a5c4ac81d126224c284f2a62fc9782c8920c25e85d31c1cc5285f8c23f825243cbd2143f86b0720b4a988d09a1d4638490bd1f4b198d25a074448710bd29425e8d8911124b4611ae5183982c82c92d13eaba2628c2e9591b631c829562861242686314a4f454c912aa31ca708788d4f4428d725614a9485991631c3f85287d28c2149302c9665c49587d1464dc9f0852242522c2a897a4749eb0a1dc5c46397e12b3825545929c2cce30594851124b4a193b11a8998307f0f45291d07f4f46398d17136c82956188b5)
(br 90
(br 52
(k 1 0 0x0)
(br 68
(k 6 20 0x1172369e9910934acc58ad0af35c2951f33a12f256969272e661cbe8968af644419a515ac29a10815a42944f5850c48a838ab228635d712720d728e9e90f24e4ac4b5591b64544f54322647cbd)
(k 8 26 0x4d8ae8b85f99e28c558db13e10a6b847829448947584dc8713626648f89ea5697819ad214ac09a92aa25e6b86b92f0f22fc5183b8e628e4393b474474a1ae210623c6b8b8a3e4dc258b390e1ae3f93e0662fa979654c412b20c4990e1cc21cb315a35c21ca993e075704428f252c1fcb395728e56c3794b07645c258ad13e43c3c88526e5f8ae40842855a9631d910870a315322e2b9364ec8f9430575dc15c8f22a13623c750ce10e0e66b93b07333c49a3a1364f49587529628ccca5e1ae27a4d88713d33c1c53709a52c9f13d20420427c8711b19c1ad0f03f35c33ca890a18e1791506f13e36c532cc27c664714c46d27219e2624092d3221fc0d64d8b30f22fc20c8708135c4dd0f3222b8a98661361366b8b3262634b896946c22a47c412c24c46b98e0a3a5e35c8d9135844bd3112643c9391e09eaea704b895133a454114e4bd)))
(br 138
(k 6 20 0x18427c4d87f2364e4124a308731c31c248e62622c8638592bc2862cc612b4bd14e2ac0c22b8792621944584f8925f8584ad2041e5550610392f51f01049f2721c8ad2241e471)
(br 56
(k 6 30 0x5698e1fc4584f27221ca991d0d608c3b88f1ae26c2685d11a1f4ba81c65f8b30b22248e88f2944381d0ba2346b8c216c1943d86f12636c6787511a1f42e9392441e4350a32ac1650507a27c4086d)
(br 170
(k 7 24 0x13d1c61d4c892b10626c568a32c2044a50309661349698d06a31c9b86b0c4468db20a1743e8988921a52cc8b859a5a166b287d0ea18e558931b633c2e89f20415a638f22265744103c93708e24e1784f1461065994a0f621cc70fa4e44f85d11a5f86d)
(br 58
(k 6 19 0x621ac89ac236c33c790a56542050510f34a428414816a49b85d13e4e44484100c28298e529a92ae2143f96d1643685b)
(br 130
(k 7 20 0x31c45c8f8d295a16cb3a7a1f45389d97e2bc4f435d290bd51cb28ab44c21d4b06bac25bc9592705b25625e4ac36a8e35ca5a521f427a4f8b20f2ae851ac6594538ab50c2b6a18a1a8e2528f8c716144c5583995a29c29d0f0b0a8e819172cc1244286d1292bc2145b14629c558ad22417d4a45698d33a564590ad224ba9512ca10539064d6d16d52c4786d03312223cc0a7a4ecbd18e2acd29392ca9888d)
(k 8 29 0x5991d5949b8a58ad11628c558915ec2cce098b25613c6d92d1ccc29025649484bc948a310e51c9592d18e69ca503aae8d70ad2bc4a4b28ad28e5657111a1744f823eae91d15a9e92925ac887d05453d14b1225987d31667417e8795703a4a4e0959122125430ac8856555b167166ba91f096b3a5d5372265285b2da2c85d4b189f2ca57cbe8d74f4b88b0a5a5b4c892725647c949856a49c851c44d4331623c41b4a58c558ad072234b685b2b24e4890821b44ac69c6332223689823aba1f44484f82b8c69c833cb3112398409374b46147909f4a425ab096903a51cac9510b210a3322c9432260cc9491b0a18b287843a5647d3d07925647d9d063a7a47c3e96711ec894a04e53d2149392b26e104ac92d18e23d750ca2b4352f457c52cb88ab0fe1e44b4af12d2fcc6863a56d28bd1655a42d9372fa4e46b89f11a5b531))))))))
(br 82
(br 52
(k 7 28 0x18b1ec458bb1662bc989410e3112488c522613eaa8350810fc5a87190a1220489084a1ad2044908918e8283d8c718a38c8d8b51021984495d1c61226384297eb284089118e094828b50925549889b10a3382b90f15e3149888313e5541291e11f226a390517e214a193730a27d290679228e8c88f215d0b24497923e564329992de2cc389532522049b9550f2474ad)
(br 90
(k 6 23 0x9797a4ac1e9123320e84d0ca9e811aca04f2f48e8251442f52d0875c419881a420bd2246706206211e278811c42247908711e20c4088a0e25f89088128c4f555)
(br 72
(k 8 28 0x56a421c4c312e2ac4f8b32622140744ac2b28c89854d050e25d815c7929c31c4c50557c0565191e2ea23c539021862b51d0810f241820a9088f23643caa9710524c45191d2ccae8e310a4ac4988921c166438639862ec8289f2bc11249ca59032262ed2131421c9393123e4dc2156313d20a1782988915620d2d0ab28c20d2b009061414ad2f410331c4088322e49ca584b11627a8d90e1471eca88792823144ba6e27aaa83da3e0af0ce12c4990ecb9530534142243885e25e2ba46cc68553165547911a2bc44941352474ad12d20a4841e58b44c44c3c88910550caa91d23ece83c8ca1667185547118a664558810ca29c44855a4295823c872144f45e8b320a38d3116415e4dc499121564284490e25c5d844a3610a3888b0590a6598224598b2b28b290615632881844a422a69b9270891944289723c31ce3059aca408a70958851645e8a991e22c408e31cc6b)
(br 135
(k 7 22 0x27a415430c34b4bb8c52ca38c4b55314314e8d89f22e12d10eb791b0d654c3ca6e2b69389d89d90530cad89f18a8f8638bf2be27c438e323627a629290b24dc3587d4ac30a594c32e22bc7191b25a4285653d10a20ca987923e4acb490515a5e912474a8955)
(k 8 29 0x1272fc4f9a92c254c4d8e310222d470aa2ac19cc306189f2244a4c523628e5582307e24c224af10e25c5e94628e38d7f0e358caa8b307f2ec2a69e8bf2524145e9612825682f457861224568251665544191e0ac95a0af2b4b896925221cb19530a2ae8b4a8e4dca08c5067256ba85e93b0c630c9084d14e58c4d9271565744988b0622fc51a5a4485687925e314358872ea4b47312b594829312aa63851a3a06210213c628e326e1848d8ab0de26c4386b11e04f3147f22427c628c31cc0c5031261644b80c4b295d02a40c4b44d2243154731c31c3f2aa4745d82316638812428e20da514655c388fe58c595692242fd410b2204599312a21025d91d10e09485)))))
(br 152
(k 8 33 0x17ab090532a1e43320da082428732f4910921e4de8b51614b4c881b4bd25a2d4cc84916120422b1220a5ecc89bd5042f5b50bd1853d08297a2d4479991ae28cab94128651c3c85d0ca4dd6933a1672f4958fa60405220a2d4599370ba5e8790fa5e43288127248b1a22646c8f95722e4eca194726e674228611022d57114b18ad289e8b20c508f2144d9d505a1f4958491d559c458e3244408a70bd20a4e41681d102519a50ca1156d0b08812446906d1261a47181d08a1644d8ab0fa204711052da468d68af146214328ab0b22044daca08d18645c958712be0d4828113a2124948c705a2c6348551b41887d0715c45589b08a16440aaa2fc8a95d)
(br 170
(k 7 43 0x2b41032b4899754f49592d24e5b48f94b0d60bc578971741988709e5640a82506a36c62854c9118a4dc8e91f5c45f8388ad1e4102358632761fc598670ea13c3c98322e5645f94b1b62bc4b831124244690c209e94e488b31b43e827c910c52ccc88710fa49c5f89b1562047b07124e8291508a0bb1c45783508a4543a8b24e41e55d0598c3244a309e8ad156124939390ea4895d10246929)
(br 72
(br 98
(k 8 23 0x51a360a32365e84793e52c53a5e1534b50f03745c8e85e87323629d2704391e2244fa4216b31c53a560da5e41887114646ca891d2722369089a1465948d91d14e4844489593e2968b8c62d429c27c8f0d65d88b89e838a428db322424ac8b94b5c409346c1b92d25e25c328730e29e89f14e1342152b16415c9092723a10a4f90f18e13e81843a3615e46c8f0874bc6792b16a30e0b2438bb1c421c358b518e4983287711e10a4489f25d3714b12723c4b851a722244f8b51395c48e83d8b20e2b78c29211349ba3e23628d13)
(br 186
(k 8 29 0x215534f49d8531120943e94b10697835d3d2a68d8c72d225ea088d85989f4bc4bd4b2d215e58d4118eb6852c9f1541894dc89a3655858d1328c505590bb12f23c26c4f90a19c638a34b44b422442a6e28d0f0b6a2646c9d9532b2575271371ae2ec4f89b89619c4399d4ac2824bd134140b2225371561e4ac8db2f228c9682362ac8515345d7b2c65bc1d50f18e52c5ed2b4f48282d33a9c8a08598f65e4a988f0ee1546196325e08f2149f0b328c63d051135642252b47c0bd54c4f838966504898c323a1029785e8836653d14b2260969664285d91e2253d27611eb3985584b884d8a74ac4758b038a8224c939712d25651f11313d54c2154b13d46c4dd2708f56c214479272d24e51f5e42c22ed21102ce96a07a17565)
(br 130
(k 7 32 0x9582acad25628c5399911a5c4ac88312636c368af19e30cb095d16c16ca9a5e2c649c9785e25e438b09661c48b850cbb12e754b38af19e6f459a4216f2f51f09596b2c2a0947206544c708f226be96509323e30c578791124ac0e61365590a25e3d8c72f458c671461664782244797a2d89590e1c53d15312b2b42087131a59539)
(br 194
(k 8 24 0x92a886311e47ccc856af21340e4890428db11e409030852365e8a991245c664a88894bcb5081194b2a7a27aac9712d216a176564cc8972f4149652061b48f96924263493a825844ec15e4293d54c599d50ce10a4186534213711e5eb122a65c47508348420d130d20043d9a54b427a5e9460411412f65bcab824961544b597a4297131a56490ada1bb1065a86905a1d4a095123e13ebe9532e228cac86d2ca3882a6544b19792f4438a9a5a17a9e8692149d85d9b61c43c959242ae91d)
(k 8 34 0x1794dc8d953272544d288194b2c624c6b8be97a4bcac89c9125e53d11d5c408221cab14e24d7317d13d242daab60696752b19d50c1064b46387223c9c88513d2f4348a60b44f49585312426c538311741ac40c8d8bd5e4b4896b3a23a6d8d2a264e4a0b3211b4f4ce92d24e4e46391319c4849e95a7144f4479a123632ab886d9060e22b89eaa60d72c6544878bb34a4ad3d5f44f4a8947296474a1a5e50446c8792f1765bcb492b33a6555b0c3a4232a694bd4dc48496a26242e289688f12411e9e857090a566754713d54c27d2f1b67144f513282cc86911d2b56112110f25e2869093708f46c8ba7a4b49386711752c35d2b11d14e52c5690a14e6d856b3a2f2899020a58c6504b787907a4e4484ad4f48997133a7149396947c36a5e88115ac685385591e504b89ad0814ac4d889594b50f628cae96d)))))
(br 168
(k 1 0 0x0)
(br 70
(k 6 40 0x5788731a4dc2293b0ea20c3390f18640c939172364bcd296d0f62fc068310b2628314730af0fa50cb49592da8185792e2da9394b0622fca097d484b88a710244862a524e48e8252ba4542fc550f22ec59885)
(br 68
(br 98
(k 8 28 0xca5ea6e18c8990f214478db2421fc4844a46d28c718c70bd25c438730d214b4a4a093920638c4986d15306730c3591e05a1d4a308f21c27c972bc19e088bf59410a578bf14428c1b44995e2725d47b0821cc288192562fd050bf27a1a4378db0755b427cbd2ca4143101886d28c711290da25c3e871a6e46c638730d22a823caf18424c4e4a32d42143a88f94615e0551f4a31130ba164819170aa584b69290a34f4851b64f851c4b0b29581b49e93928c28c5517a24c4b83d0b2184871291c417c27c492fa0ee4582d2761ec165390a22f4c305193e276428932362bc8f0971cc22c485471855acaf97b07154c1c57d25a2a68b8a1ac25c449d3926e28e164a1a561854f4b8aca26e45d1b35cab)
(br 94
(k 8 28 0x2da15e5d41d4378810c647c6785792644c35cab2d48f2960f64f8bd823c9f4b48d97d024aea30c369390af43c3987f16a2564d83d9532c2968478935dc27d2f043c932bca5a369e85e57d12b2aeb098165427cc2ae213e8a8c28af4a445496ad24288a8088b50ea47ab21392ac4981b87f0da47842ada11e438b688a184639150b39270fe55c9794b27251c854a40f4655745a46147f09f114b188706e63463a820f62ac26c750ba0c4b689f0c20e86b8b693e4a4c695927620ca09390fe21cd284f8ca19c9783718e4b88786108a44ca59952b24e4ad0851472762ac8f0fe18435c6d14324c4b94b16f2c2a092b27226c5ec9592f0e643c568879392264bc26d2b15d21c5f8d895a948814f505)
(k 7 24 0x428cf6149093903a956036a5a5192135c2ac9b10619c47cdb0a333c33ca705592135c8f0c31468788f8a324c15624c8b9434f43c9710aa2bc6b8692b4455392d4184428812724550503ca0a2c8970af0cf2b425c592fc10e0b2a1e4991e204678ad13929cb531c44c8282b97e4f87d)))
(k 1 0 0x0))))))))))))
(br 141
(br 76
(br 90
(br 138
(k 5 9 0x8b8285311392f52f1371b64e4a8aaa2b42b48ea062a25791f)
(br 80
(k 4 13 0xaa849aa235cb79332ce5348994b19e36c878ad)
(br 52
(k 6 17 0xad2a4208951172cacc88913b1c4c1898a5e2768998509895730a97a3222ec48aaad22cad086b9551392543b843a265a4d094319e1d45690f152a691d)
(br 156
(k 7 27 0x5e85445736a26c8b94f1261d49123e979431655543c85e9174c4b8898a9a08415c47d2f10453c9b94323e534aaabe152558438989914bc3b8594ec518db12f0b61dc5795509145cc7971071535530af2562b48b87326220c9b86709b4bc438d72542c2254512067043899926e5c51d)
(k 8 27 0x3389897aa68752be36c499332864ac35d172762a45690f23a29a8184ec199370ce25497866d3b2fa6b4e08a510a8e8409462bc5eac22242c89d92f2ca9887516123ab48ab8d497a31e5791d15347cd712f262d082e8590f22546b91f15e5685e88b8409261cd611462bc8f8db43c2a44ec5b17a2bc9889890a23a81847a5e0aed092729623a4bc2b9ae164510911314bd191611ae152488db0853d05b13b21c9b92b2a62b4aa90f2e655c3187f1461dc578c98879372a4c5943256554989260bd4bc56a4e29a54d6f05752c54c9398531e464a795529659415d3b26244c959372ac31d5f11d0934bc4294b146294a68b317a678979b6a885bc870ea22455898aa628c28ccf22e36d71)))))
(br 98
(k 8 30 0x10e28c528db0ea43caa852843a721d41347910a25d3b0714744e48791d2cc474ab0a545c2145e91d1f412a31c438c21c43c8d20a92ac184b08932941ccb309210642863a1e0ee3486225e45cd705b29c4f41885488f11f0743b82690e54c9b86b29640d3915131a1345904c53b296ae96d0924f5c11511b687854a5644c3c8555312a2528d70a928c0b29eb5a0932945d49794b07d6449893d0f29c82ba1e18e6b97a10a8e85756103a40c8f93117a52c898a5146cc85e95d614910a88e20c25288519e10e33c8b95723e598a71462ac23e308ea26236d2b1ae31a8eb0210f0610a55449b991474c288912a2f46b86ba2e25e5948b8795753d12b2ba988a20934c4518a717a35ca109db4a15523aa89a130208444a9e43c9e91f17a4c447c3990f27a4c4999571121b62d88797a95853c7114244ca58b323a34845d5d35c0ee5485129635c43d5714e2f48f98123a4f49887a31e2f45993912529)
(br 99
(k 8 24 0x9e95a2a42b4a519e1d49595f2ba102575292724748a92f04a95240c528bd15e1d446414ab387b09521c2685d2a45591513b0f6568cf11528c21cbd1846b83081e97a3285493b2ce43c449190ea5546d58412621c4e52f2321e4950a22f42f46523ac888184993b15e548bd0ee29c41840ca52b42547909312a4d92b0fa35c33c2053b5542543e8d72aa33c5593d14a18840c6115e3a8528bd0fa094288ca256474978ad1ae2ac49095161474475150621d4408da14a254c69151461b4568d71c5510958832f46b8ab0da4ed310438a329491)
(k 8 29 0x5191510e2524f48aa2e0611cc6b8de1426782146f13d21caa840a2e23456821c951842b8cf23e54852ca90a933d7107b2a6554db09b2aa455310851b633c910ca04a21e9e91f2e22668c8a126210e488cf09ea7633d1d15a10a978a32941b64287d26e5543a85792a0b68194b10e28c8f81d4ad1c498a725982c8204519261fc359171120c2b085919e4a47b151454454184952265682bd6135c4e45349d8a51ed3105b4ac4ec9112b11919e52c21d39256b29851265d426c21ca51660ca6b98519e2b53d0a54a452d1515c1332cd6533670420d6131a24c8a87f0b08ca51898b2a23c0d6598a3144208a8b0a1464a8a8b62166254811121312cc9c89103a4a49db2223e0c24a95a294146988ad09247d2b4bc4ac4c52f26e4ec112b28914e429519131534878d208aa5e9584552f14a9488f1664eca689495a43ca12f40ea4a8d727260c958ad0ad44cc688b922174244db0fe28cab))))
(br 84
(br 71
(br 103
(k 7 25 0x6b1331746d8792a25144284998a23a43a7a1f4c08890c24348c8bd29a21a4f43c98f2aa4a4a6881a3a0d6b288c9461849d835a3e0cec08439b616a1e4ad4e415a2955520436d7108724e8988e94209b94a8e94511d25cc0856a32535210570fa36ca293324219cbb)
(k 8 26 0xb50874ec628a9a3a5fc9c89115e2cc6b8ad89726e4642791f11954c9c94d2ac5685591a9e9711420a726e47cba96715655d3b12229a5a8d70de2b52105d12611a9086714e49cbb09d8ad08110aa6a7a1a4229291425e8488aba1e454569871762ae6b92744c4cc2d49b8972ac639392ce2b45eabe05929a2f45d8671064e456a7657c3091311a454790338bb24c21cab15e10e2acb30672945cc24d3931c54ca091f11a49caf8770a62b4538911bc898b51ae1564eca125435ca30930512ec9b88723a1c4308509062b44087d16117646844a4210e4888194a0e621c5289b232534b3034a726281024382d8a2284bd12a314d74bc15e29a8faae2ae5e93910612618aa190e112c384492e10e25d1913b10e314a71212ecdb))
(br 86
(k 7 20 0x4a433c4483991a2042ec930d755c1bcb316b2452f0c705533c57a420bb5149ea9619e3c85e849a5e428174910e2284135432ce224428831ae31ca589b0f22ccb50812521e42288312e284578b322aaa8276978af2346789744c0aa6789b28c036a08aa91f24c95)
(br 61
(k 8 22 0x11a14a3089d88726c218e311224c5585989b0b622539155142484cf24e27a3b85994604399e15c4ed392a6598b5843a7654c528831425e85ea5e14a8e847c57966aa86f2442f42a92e0ba4e42f43485f10e8a8999221e4c0851aaa29423a9095629a2cc9c83f0b62bc3b8bd1129e80fc9b2764e4b58a2a4221d0f31c24226c9312e21c24c8d15625e489171b6214508731c64a831ccf10a2244a8970a30d2498af1512f45d5810db20c53caa91f21a6b44ed8115e45c9e8c21442546d94210e24c9b96b12e2bc6381d0a61dd1d0a10e23c91309123a5285d4898a1164ab057ae628a50951484c508d0ee22636c229424842387118a4641dc9312120c2fa3585f30e59c3993b0aa36c978cf2de44c9103b8fa3145793949c434950ce38cbb)
(br 89
(k 6 19 0x2de6d89b0b610a2448b99e0d217d672ae10e0ec309211bc5590313b4dc2944089117620c378e247c6385712e1566b821c4a8a70d225cdb1365ac2b8ce08743caf)
(k 8 34 0x12f21c0ba499222a217c3589a4541f8a70c71f44a8338de36c1f44ac872f44acb511f20c2f54d043aaa1f4a692f28410e2445e8b5504a688d2ac3142aca147412c4886f26c21d0f0ab35c1025589522a19c4189b16a21c770438348b5144a696721e1aca70a72448c8398a617c1cc8921a1b6378438ee2725582ac5398a4a8558fa1224185593618a5181362894e2443b14d2940cc2884392225e4d94d087434b384da1e20c1d8a32f41b62948992227a36ca68450661b42f8a55048e8832bc244e307189d956628559363881ac8719e26c4190f15e5085089797a4088982b69393926e224ab14619c3490f0be20c9992f5acd711a09b1ac238d714223428403ea284a5596725e14a2f8790de2d40e237906136878930ab25414233d17076204db09319c244a72ec85)))))
(br 80
(br 61
(k 8 30 0x5743a93b2664844a9661562cc254851465341fcd708756c9793b266a786b9020823482097a0823384390617a4b88f11d1ae28c35d2f1064d8558af1dc23a3f8a312e1243b8bd0b26789312112a33c338972ce45c979330af0975cc3986111e6d8429022d66b83e8114492bc8b85790a23c44cd72344984bc6d93b29a594a18c5226184478925143a87f2f417a8a89524229e254db0fe11e628751263497610a10a8e9132aa1a4478930ee0e212e17c8e95d10a23c9b92a2ac359132425d84299e1b60925e85b1ae23c9d92122633c438a315e629220922f4488d70ea2143983b0ae23c438af1e42ece30e309b474a511324225ea991229e24c5288913659c4388b9212cc428a31532ae484db43c4545985b11e1e4468691134eca686b95517614a8996f4a4a1894a2e0f2a291d0a54842cccf09b24c5bc909172ac11a8995e17a2bca30b31462f4810a3244ad)
(br 71
(k 6 27 0x33d2f2421b44286316a0ea398910b521ccd95506159c4755312a28c6288d14a122314890771766d8a70872bc2ec628bd15a29c4495615aa18484ab35c21ce3)
(br 107
(k 5 12 0x952ac21ca30ab44c44d4d0c519c948ad17a1e45a921)
(br 87
(k 6 16 0x16a438b308745ca998d03b9b65349b86712a484bb262554294690a797644c8b94326255c438912aa47c9093711226cab)
(k 8 28 0xcf10a2786d12255c2ecdb0ce554899270db10d1f42f875266244569551dc1fc7903b1ac10a0923e8ee2e85d9270f20ba8b86726c4384394609b03195a38c4d84f294bb0d21b42145d1461f48a87310e4b88902b9371fc3186b0ee4ec25d170e61f4448831b621c4556507d1b44897a10e28c318790d21cc528892aa4ac6786729c06b2acbb12219cc69550d21d4468a517a4a83a89791d11a224a514e5943691512a554931172661e4aa95124255ca19370ce26c4a8871462f449a1e10e2ca5190f2a645ca68e31761cc5284891214645c9d8b31c41cc770a519caa86903f902568bd13625e45c9d9572aa1ac6d8950f25bc5289b07e29c438518ce4996a18123a439550ab4a49d821092224a98558e61e4878469760ec97843a2e10e318558be19c4b8cf0872d4498bd0d2294c5)))))
(br 93
(k 8 25 0x2f49095625440c2ac4996a2142f49513750c6b95a09da6e5e93615653823c898954ec5595e12a12a33cad29433cb30950b32943d9b626e25c6b8772be2d45388f3142ac2ccdb1361bc678b527611a9387714e16652aca4892905685692a1bc1a48109a12a2e86b0a55944ecdb1561dc0b32bc4b93d1ec5589b2762542e95f15a1e427ab0a6e0d6a997a13610a5995507f4dc529212d4174908b50ea4bc529551b65949324410a1a43589b1b614a5a9222049e8d71c4ce9810ce8b94d)
(br 72
(br 98
(k 7 25 0x21c024538890f6a094617c249792424dc4a86911e2ca14cd386529e40cb30a755457824c3da721e499983042124978cf1b611e5393d2264853b1ae1b68789e8d70f24acaa88707b2346d8cf24229d1702125611e8794a0db2144792109222e5784389324251a3a16621c97877126214294a31c424cb5)
(br 90
(k 8 21 0x2681a473174b59432aa59c8b96f2261dc3c89506da8214e2b8871411a49789ea062b42acd706319e21c99a3a1192cca52142bc568569564746385294e554988671241ac6d8b690e10e9786f0ee12c908a614a2e2254ab1c42541365e82c86324c3788b8872ac850b30842150306e1e4aaa720ad12a558a710e9388e93b2a64e417c95075124108832be4649988e8f247c3b8bd08e902664a986b2424e4570ad14a97897ace1568991e15627a5292112a1dc2b4810852bc5e85390e14a978d708526d4b)
(k 8 25 0x57c518690f24ac978678a50632142947912a5683d8ea2064382154136c2b5170ee24c13b36c4487926e528a31ae4e4af88715624caf16b26e2cc9c95f2960ba9d82e99e1664dc35a5e25eca8978585451eca9a2e1e445c979b61272140ea1789b24e5dc5592e57c879460db0d64bc750aa26c1663d95622624cad1462d8578a315624caf8890ba438428871392cc6916b0ab27a9d8429b654c4b89b32a33c51843a5e10a5691e10e2325990f1372b4a50a0843a5e1a4448f62bc958ad2be5c48c90d2620d2ca898a2e2949505984a9469c93d03a634af89c8a30ae439452560854e4a28c703a558b589554c0751709535c124a508543d652f410e1452b50331c1ac14cdb08225c4a96627a9c8a29468e88e89d95a594378870ee234498598af28c33c5d272166429171942ac2089d98e36c36ccf2be45c5187712622e36c2e9392be0bc5185b11a24c5595e21d55)))
(k 8 30 0xb512a1744b8428228ab05b07f2ac851843687916a5e85694e15a5285a87f14e4088708123c27a4ad412ce52c4f4b51b621c53895106294408791440e61e45792f2b46ba4243c4682b52f14e2bca983c92b33c498438c215a2e895156638428af10e2d66b92f1062948798a448aba6216112115e24c8a849504338cf2e220c8792f14e53456843835d41144678a52d42948122435c498cf0fa294418ad11a21c3c90a4c48e8bd28c3141ae31e519120f48988d09619c41a8236cb892f12610a4d86912e2b4224cf0612943c8678d72769089088143c8e9552623d86b89b0ab2542c88d18e5548e90f0d21f4418810b529450cad12e11247c529460512ac1d86710643cb88811b61cc5289b6044ac9c90329a584b291523a554b887d11a26c3086d10a204932623884743d8f2a88b3))))))
(br 151
(br 76
(br 176
(br 99
(k 7 17 0x25212221ca491e1d4958a8a3a11d4ad9d1652ae9884c52b25c5988ea5a1264e453824c952a42b48e96a2ce4e52d12d2ca7049eb4a23a244c52ba17a958aea629d89692b50c2564387313618d0316716b23c4ad310921d4b98b59664cc3183aab64b51512b09b4a4d7)
(br 148
(k 6 19 0x2cc51c2a49b1b655c4b9a52b652cbd10e26e5cca58a72ae2a52b050a569d8478ea0bd4553901294255c548710ea4e49f157474474a88bd2625a49c98a30a9689693310555cd7)
(br 98
(k 5 12 0xb527a4789da6e694544a4a7223a328db2ba52c5e931)
(br 95
(k 5 13 0x9c850cb507119c4b843a62409050761372d49984914e28c65139206b389688317a5289b95a15218469)
(k 8 26 0x3692d27627c1e8d72921d4508490c613421c2264391e54ca38a3a6e1268b94b25612627d430d22925084092b13625a50a2a126284959432964dd5111335c55d312d42046b8b322605b09a1fc3a8b30c65a91e2343695d2441362846b85709e1fc810c64e434840aa62541d88912622639883214136244a59572061d4be8a5a762260e84d2d43484a8e6102a495d1942a4970cf1262844892b28c134a704941423210a8e94b2cc3f931226276d28a112a4ac53842aba2b451897126528598a51032d44294b0ca45421c7311924c36c970816342d448a7216a45452c674dc65c828ad29a5d49e95d31a50c9ba76040ace50c8322a4e52d09c8a910a4d95b12a50ca59ae1675aca193b26225cd691515a1665282b4a51cc8993945c1524995b28e55c898ad1ae26d2b08711e224369470d2564a6949131294898d728421c4b86728c0ba9b8910f628c8288515a2543288927cbd)))))
(br 152
(k 8 19 0x54c508871372942264fa2a1940e64d84f8fe33c1cc832d4244a304f26e4eca190312e56c8f9132cc4548f93b157285290b326e4a44904dc9b2321e49495d54c27c958851192d51520a25c498a515c2ae58c519692ba4e4bd1021c44381456527250c9d96649c81a7a2a65749c94924e4ac8b8871462ba9498a1574a46288316a40c9d97f29213eb19392fc27ca59290da4546b93925626c2d88729c14a4884d96a5fca48d714e252628a123c17a9d8c52d625c9484644d8bf294294b50a529d2b29240c3d94728649c2d25e92714e2ccb695d23e655150bd35cc7)
(br 168
(k 8 30 0x18a2769489494a5d4252aba6e1ae828ab95a23c8a8948575291025090508254c9393310515ab6856a9a44c4ad1911e10e4189b8a2142414d71196e44ad3b0c2aa6ab8a9a7213954d3d1291ae5d4ae93d14244cab99d6444f44dca5226204ba8c52864acce9225e86b94b2ea634a193730a4ac508c50bd49d4909d99e4744a9471065ac3f94b0c62fc6b89f2ae26c524a113724c6d89ba5621c898c2a2a5a89382444099f27658cbd10a185190e2284958c522a50d6518516953c529052ca6c4bf94319e634ab89118a534c893d2924ac8991d40c49ca7867a765b449d5b26633a8c88ead633a4983d9270964ed530870f66282ca8caa6b38c6a6e26e6b89ea8620635c628bd4ac32a9d9391ae50ca695720a9484d881a9e5acad92b454c7)
(k 7 25 0x1d41664e41e43796b0f64acc70c723c18c8520648863a4e1364ec5994318e23d2d12b21c898190a192b15a4f4d290354c4286510e664be93918a8e82842445e8b323c63aa62db222b29b94d04a9664545685725629529059b124089585b11f2b435d1728e47443a9215d54c2a66295223451816c912cc1a8750ad14a595050da474948950ca388bf))))
(br 86
(br 84
(k 8 21 0x3097a0944487909b13e828478aa126428a70e225420423c639365a84fa4209a24c4b0339262d41bd1724212c5397620a24c8e9790e24dc5a8a718e1544a9212442ec2ea9993d12e54c3997a41454d5728a13e2582d92223e3884acb54842764091f17a2143da6e0f6638ae2fa33a478851210f62c80e92247c8b8a10be27c8d06f04727c4187b2fc414428d71222544ec6122a40c5096620a2f4a994b0962fc504ad96a081484bb0c22668a839ac211ea889d881146214b30229021e45a94210a0ed2b0811661cc102348790c24793614233a4788911a24c5184796a45c8f84d96611c9582cc9b15c5f0b316a1a44285f93e2f44685d89b11224c5e9332ce1e44111e1845511310a18e828a116a33a47829c0516a13481244cf)
(br 72
(k 8 20 0x204a1889a8a48450c9309555cbe8c893d2322f44aace322cc94104ec811172f54358429cb3b3a19e1066187b1464ac3889b31c2868e8850232f46848e88257c828652268183189718e33c4289b17a9b818467a422f412a34a322945184a90a44c254a28b64783f855c8133c2f51711a15c33d3b14331c348972cc41489854d0555c4692722e2cc638b535c24c4dca52841bc2947b22e464498bd09523c50d05336266ad863a561662d895a7a4e433cb52a64751f)
(br 68
(k 8 20 0xbf21423c7b14230c30c7912e28c1ec8a90228658c5087f1cc47c1cc40986a583c8429466b85e861a6e35c5f8c74ac29ca596a26e31c4f83497e15b104c31415249982fd2918e9d88f0c354c5b0398b62d42e85099e126278bd13e0ec3f84094625c30c4291e2ce5f88a98e22a154284851ec4ec4b97310a55c715840208b213c730ae2a83d98e184518790518f652c4ba3e35c1d4a11272d40f2c695b28e9588f8694a42fc1e88f09e6142488196a28c939330c22d84094d2525d4294932544a41254541521)
(k 8 20 0x12e0f22148f08f18ca582d87527c5187f09f0fe28c4b9662422151707b1ae2044787913e2b88a8850ae1d41e4a533c2346788312e4a427c5722e9583a8850e61fc4b8960b60c23f93314627c47921186564a28810f24d82522f49d9492ea2484194a678850e60f66b99104917433c2b93629e4b83a84910a1148f0730735d4612ec1cc9308a8fe17f484a088f25645455d1d20644c9391f27c15cbb0754ec22e55c812e652cac8a311e40c9388533cb5))))
(br 71
(br 84
(k 8 26 0x1764f4428db0730a54ec2b98d2fe26c3d94722613c4a8a3a0a12243867a720ce5d96616612e2991a0cf14a1a4b310e2ecc50bb24c1348911935c2ec9b93e09b21c8c93929a11406a81a6e5e84289b22a44ca103584f81fa7a17667ac22848f84da1a4dc2ec93232db95327616cb50bb25a4a46385e89b19e5451523e1768990512a21a6284f9851064745d96118e3d84d9b613b3152108110d504ab89b3265442f49da262c296882a4217a81886a92136a691f1121ae4b9370bb1f426cc714c28c6784d8a619e5284492644c5849f26e5a833c408ce21c25c910b220c4696608516a5e8cf10e12216a529134ec25cdb067ac2574969952a221c3091f1268a8a8a6e28e829214659d)
(br 74
(k 7 27 0x16b24e54c3f8db1ac3486120a1d45988e8f625c4f93b14e13e5d88e93d25a54c9b91f24e1c49098a10e1ec3798e2849107510e36c650bd0870de5a8d714e1542787d0ce1d44f8b312e4ec2ccdb22a0bd2443283307e2cc4f84f12e36c468670fa5d861204284338d70ca234438a718e2d45b053232194a68851e449929)
(br 80
(k 6 19 0x1cc4ec67112176136a396a10ab98c514625c2d45d97a16a2c89693b2a65148f8528b517ab48972a24c49388f86928a9085e9764887510613326cd70a39362ec7f09747436ca7)
(k 8 32 0x19e36c6710aa39392a610e5189704d17a4f87514e0b3089ac64e4971460dc4f8898ae29c1ccc32be21a389b649c5a93720616a4dcbb0bb4842ed0512d0a5242678750de2ec538db14626c5e8d60db23a4e55b12e27c518c517a2cd1f16b16628c4dcbd18a18c1132cc528bb25c8e92136c8f84717c29c872442f4598599b63145286b10e4dc908475445145d81cc9f242434a48450da0cc2794d2d43e84893928c685310b231c2887f12629c6d8b30d21c45b021c9f0b65e8711020ea618651572cc2947f18e2ec4b8931ec17a5989b26e49c6385d09e4144385b0f630c2ccbb0b21764086da3a1c412e5748f92229c9b90324e31c3d90509e21c4d94a24c2f43684f1064745985919e204498a50e25aa761460db21a57c8e8c720626eb58870f60db58c819370e29d94a25c910b620c6b8931362ec610bd11229c0b64f8bd1464ecb51365244986129a2147905b14e4ec2e85927235c8d))))
(k 8 30 0x35c3394f12e36c419422cc2cc1547d0b32448e95312a0872f4970fe25621c9b037aa69383e94e0a114e2543581f0aa47cab94b2a69596a27c6b84b4a126247ca48bd2ca5143889506b14b18cab8bd12619d2b27a4644d9930c21bc9387f13e294c30b512721c308971522344d87d14a27c2e91240854824a5a5f86198a4e4214268388b31861d4249530ba1849393912a4889b0b62d45e8ca12228248454ac61943c8b0a7212649d1d07d5243147109747c30c890489866b8419021b6678358852d42f49388918635c5b11918a9884f8db13616ca48d72cc20c8e87b18a30c69c3d90e10e538619125084293123a204bf43409625551286584a082f4af9051ac9392216c378751061224685e84b2043189589121c4cca195b0921944a8751263d8528938f69683d92b09329489054a568f819ca530c4b4a892b26cc7))))
(br 156
(br 76
(br 152
(k 6 20 0x4a8bd13622c4396345ca183151736ab393722a3223150312736c18e9ea3e12a2ac5e8a31b69585fa7622a45cb0b5a14d51d4b0bd22a47c9993b3226b4ae92b0956951905f48b92b54c6397a53505)
(br 72
(k 7 23 0xa99190f623457895aa22ce18a9d8ac99e4f4358a31b693882b3221e96854a3a12b645a10b31d44282d45915a3285493d256214828bd5842bcab1c64dc36c9d91d1c62aca5ae2063314328ad15e5543a85853729619cb52ae4ec559050f238c6da2e10e2a2829372964f45656140c28c474c726e36d1f)
(br 24
(k 7 30 0x8b8398348276315611c4b398e4749511a5489f22a0e2156458350f627c67859146598a70692fc5783997a18e3e86289a115184570b321e2885f8f227a2324dc5994d27aa987b292134aa89f07315c17e4a95526e27c9b15e0ab3155d5442a49e8bd0f43148a90a14b1cc751552b42aa4f5512321f43488d2924542ad2b12627c9991741415c4913d17e52ce3)
(br 66
(k 5 14 0x7f26e2ac438cf1661a4468a22fc628549c647c54529)
(br 56
(k 8 22 0x4749684ac9310f3142551f1b618a8b91520a5488f93e0c51cc3f86b03316c9982b86b26c4ed1d1172566b8a309f0ae8f8398b25a92711f161475030b5087314cf02d4c71c65497e09a2542a4b511e33c8191512e1fc40c5f9ad0ca1d4469530871264a98e23a2d49b96606418e5487a074ae9051a42ac1e86516a4f4828932b421c638bf0a93148a8cea063c84a8638ab11e6281907a24c3a9191f425627d0f2ea1d4829651034544ad370958d743d330954641f45f88199e414ae8390d61d42689f2ce36c40c871ae28d270269522acb89150f42d45f95a0a910e628bf0f61d4328ad23a35c6105b2cd51)
(k 8 27 0xb693b061286b293d0faa894b36a57cac8b2a2e2b41087188f3226243998a12aa68d28255273324dc8baea8e823cc54b4594ac94b26e2b4da83d18a4b46d87922e328628ea0954dca8aaa15349c8c8b31192f5050610a922e1341e87537a1946292d5852904dcad2f4538db10e59438c31d512a43e845d613142ad2d19e1d44f8b54ac12d2a45687529a22e628c24745a9295c42a44749e8c2574a697d296414aa8b526e4b495a061520e61fc3594b2aa23c6d9052a213345ca92563089598e2525185e9122063c8b52328a91f))))))
(br 94
(k 7 27 0x5045250527a4b48f84152b1472a61468c93d49c598b528a4b481863a3e4dc8692224ec085990f2322fd3b11924e47c968c52ca5e49b8488f26048a88921a1894d08c96523e48847a662d4a281922a194868b321e1843c83308a604c894929a288828d22328b929082ab22d4328c7066454548211154a43495113e594a085121a4b48188f58427d31)
(br 152
(k 2 2 0x86927)
(br 86
(k 8 30 0x6392a574269a50d20f41888fa2a12a3a88290a0aa1845d08a2a42788f28a448638a92ae5145794b20645d7109b33ca88639511e41e41263992a5d8a088f9560e64994511e1d4a88cf13e5a81c9291129e830cab22a5543288f24e1525a90f19e24c578792a226ca30cf2cc0c34ec4dd1f18e2bc1fc7b20654caa9670d24a91710a2cc154cf11912a828aa8622a454c930b3234644a08ab21ea288b927232474a8903105254b091f4f415e47cc3126519220e25042385914127c5150318624c4a981092194638398f213ea897e1462a549)
(k 8 31 0x9493d4ac998830f651c2550f29649c828551362446d89f10a0e3296a0855a5619ca984f8770f65493310d18c37894a0a36c1c6a088f106174cf10d1d447c3f0920ee3c88721e134468af2a215f4348e92720a31c54d2d2442bc96ac211aa4821d290d72a410447c7110e58ca996129ea0843a3a13c1141911a0871c47929238c930a9091474968cf0922ac94838891224225270ba5443c9490911847190a62831d2b28e18e938512a226cbf01086b90d2251f23a1e4505530c343c505450922ee49d2b0ab584a486512b38cb5)))))
(br 161
(br 81
(br 135
(k 5 11 0x18b10a4f451d271522641ed5315b13e498ad90e102958e3)
(k 8 25 0x17a4542acc31291564489106b17a548abaa62424a4a70c32fc2aca398b0ea1e45f86f1061f43593312219ca98a73144545498e22a5ac5e92951410e42915122484650db12957c21d05156a588e9c609f1165585595e1bc528ad06e2445e88f21a2cc1165598e11c1d4509b6166234a701fc8b0ea4485694b0ab284278c535c53885122434c347c47c29aa098e18ea38a0a7a1ae4294f2a22568a887105514b090d1c659c98aba25220430c94956252628b317e1bc266c08af31e338578ab27c0fe4397a14227c438af17ab289495b2ee9684f8ab0f61fca38910de23c4f44747c5948f84720a2443787b29e55c5e8af90ea2843a1a89822c35857ad664cad951252558992621e4408db0ab2f4868628af16a50862855a1a1944c94b2b64ac870ab24435c44a7a1221566288326629c8f8d731c2f4ad08f0ad31c2ad73256314438449854a45cd0d1532d45e93d30c51cbf0b538d27))
(br 84
(k 7 26 0x5e95e949371422cc4a8598990e2284958810ce5849b8bb10a1264a91514d5142cc3706f20c7303d97a4885e85d95e5048995b166264a39ae1260bb1cc6f112458898b313b2f48f14e13d54c4094b16644c9394726e23cb511713d256a292926e2349382b92951c4788b86954c3d90515e4f843c850962425785b09f504818bd0e211a4495112a22c4c97e15e184c7)
(br 72
(k 8 20 0xab2aa24cac92b14a23ca99210bd0c313b2f459a8217aa89552e20b6408b395715e214aa95117a4f56116145c99a0a1e430c2ec492ce2044acbd2962148189da265c435d6b049206af953266a288b859a429b8499031422bc9984294510440c8f02e9025c5610d24dc24d172a62cc3c8992d44f430c52a42514c713b0ae98e2d42e9031025b5212c254c49c9d91314e23e49cc312120cb093708b57c49d2b13b2d423caf206a09331530814f50507b45c9506107b31c2bc61a422cc4285396a1568b840c8f0fe2bc508b32ec29533117376b882952123422e5791f5644849313d2651d)
(br 76
(k 6 19 0xab11f1845384d10623c3f89309daa65e88995e2262bc7b08e92ab8849857a2e204bf11715e3c82493e0ea44cc8933096584268890ae24c9396b28e5449d8af2d445c5789f23a24c5a8d20ac96a4a49f2262cca1)
(br 169
(k 7 22 0x2762542a87f2562d4b388f18e4dc9ea8206ba0a1fc9ea825849589322e4dc6106192a5849e95520643c8b91528a15c418b51c44548288798e4dcb394507a21481095062564aa9451021cc248b5174a88bb05ea4e47c9d955292604ae9452564dc4694d27a254b882c8e2204638f22928e8b3)
(k 8 23 0x2664dd4d28247427c69256242948bfa2a18451c750bb2bc2047f0618ea4547b09098655813e44c5705e6188f1561ec2182789a1d43087f29420c528529168b844d171565982948f16645ca288110a9d811d514a09292952135a2148a8899b55741a43894f13e49cce96d5640ab1244f0eaa485d23420c2047f16923c9d8ab2f42acb49261560c74ecbd14e174348830ce1fc4583095e1e4164bf0af0bf1a51708b91f11623c558c243c2a93324c2ac7114112644c3c8bb8714ecb50bd27c1ec559421334f4a48828952260e294857a6e252b38b397ea0842a8a5845850f11e1025089b850a523c8a293d16a2d29d94128e14a5d4508b549c4ed3713b0ea46893a0a2522761688f20a308509272ad2130c89))))))
(br 84
(k 7 21 0x2ae6b8a113d47c9f2762ec498a309d96a35ca498508a49cba94123e908498f60e64a90508126420a9091f26e254b30bb26e5784f97e24e19e8f88fa8a1125a90f12a6385d889a8a24c4c8954a45145f87914631c4781e902284bd)
(k 8 26 0xba9670e2266518bf22e29eb089da42142a58209492c22bc94a7a5c4a88565a151413e50b1212133d41121147514429552a623e518672c2618949550ab504398aba8a15e9e8585210f255cb79852aa4f53b1452828fa262a64f5191171195dca487924e47c54c9f14224e619414dc47c3a89da42121284a0a262521869d941584a48c72324dc5f9530a1554828950aa2146911f142544b89412c21569094540c2b29d8ab142104308710c32043385290558423d6f126276a2893a965e4484d726e08e8b8939132f449c31d2128a35caf91743c50482893a964f4a2aa627a10a5e84ab2a31d2910513b24cac85a8ce45c1ecaf14112c52c9f09329645848463851a8a44c23d715649e9531021841754110a11e4990330d1f0612c251c254a2a52524b892122e99831d3b2fc89))))))))
(br 129
(br 116
(br 97
(br 134
(k 6 14 0xa72a626e0f697a4256c4bc9aa962de56d3b05fa6e1dc588c216347d870672140ee505214444ecc1053a5e544a48b52d656cb795f4544949da9e24a4bd3f)
(br 136
(k 6 21 0x1254b423d270894dc6d2c24ac588ad14a2a618892b3215a27a9d927484314588550da504ad9752aa4ac568b224256496956574294909255242456d0c52564091514714e59c938792ae2ad31)
(k 8 36 0x11626c2c87717623c23c5293e2044bc8d15e29c2ec52d372d662c4595b256568a6892112b085a8c225eb686d089504224b092b2844dc9113711e4a85a9850fa2fcd599b0f652cb589b15e29c93a6a14a92a4228a51cab17524e6089592726e988852de13529c2b8b1a6e1dc9596d2824c45352525e12258d0533649d1f12526a61cbb96308f4b49b96b1762d49c89b09b49ca594754c47c9594511f49d3f0c128e4c4539872ce65c82957136294a894b0ce23e938871624bd590ab53c4bc4bc3f93f21c4791f28a2b42d843ac619c1568f94e3044aca4a424942426086d4c51516716956c4dd470e6204a08a3a7a2146086aa7212a494bb25a26e295770908ee254428c125a4e4378730c42d456a6a4fc2855709b49c9795505090e9589e94e1024d4478c51762c4b4a8a4c4a994f0ca5bd3b)))
(br 147
(k 8 36 0x4e8a7152284aa94927c4bc8f12a504514b51434443b8494549215cd3704ea4a588908e62424484da9e13e958a2a462566a82d49b11e20c428894f44f53123e14a2d51b0a908f46c6a88892b544c28b5262254ae98a1aa9a82e65293527a9090209b15c2186b28e4ec408a702458343cbb236968a99392ba4bcaa94729a4449d9a926a504cb93111226c9e88128a48c8f94f2568282bcbb2b443c8f92b2aa524a093d26a48427d370fa46cc11211aa096579232221ec589372624149290e182468204a510612c3589b1112c4438a92364b49591f1aa2349705a89b25e0543193723660c40a5a1f4529511624944eca70d64c48289715a51c99)
(br 75
(k 6 30 0x21a5d48294a24cc595b0ee4b48a93f5145788a8812c488849a3623c418a71520d52952b1122544c8ab131244508ad11b26e6091f)
(br 87
(k 7 39 0xa08ab12a1f4318ad21eb387f13e234bf88f22256c4ea4254c9896f2be52c59cb787653c4b488a361dc3d89f97628a3383ba2a2de1566a88d22aa38a19112c42628894f3145150513b1952d218446a42276878772de0eea793f222454aca1a2869a8628a70a72c4468d513a2642ce5387f1322742597e21c3b90f15627c9fa4a26221a5db0e1624c51f)
(br 82
(k 7 28 0x6705496726255d4515b2044e93b2fc0dc5d88909215438819cbb0e254a1a0670bf14c4c86a5382ec9d5fc4c485123102a7829d2554c508989221372762249599911e10e2595b2fe909652d41ecab0a897e28a5a96212f4848d1450b54ec488854f42fcad0bf2a243c8f92b27a4c5590a8a46494478ab23e828538672364c44095d3142ec48441a8a234ac95329e4c547053a42236ae88d0ce544b287b0fe23c558c52b227d11)
(k 8 32 0xee24c29cc110623c4c813125a4949d1572a4772ec5f81b94e2ae29854aaa2143049f0f21d43d83789f2342eca1153176a388f1323549b046c9b304ab026ca292f2d21ec4192b28e43c499112c53b12a46c478a11aa264670b111c23c0185b11a15c959252361c4c50ab1629b8484ab18a3543f88f1262a4a28bf26e398908d511e4acad0bf09d2365396a0484b522216a86854b2e2041784c94e4949889526c3396f4ecc391b0ee22c3587b05a9366085f91a2844f8ab27e4dc87))))))
(br 104
(br 97
(br 96
(k 8 25 0x9084e8890ce1dc1a4449421756109113ab78494a729e22c3e88f2de2843d8772d22c848a962423993d09d13d23d532262aa1d48a9022d2245050479425e88984bc4f23c9c8392b4122568451121c42d88d1161f4508670f61764d88722a484790bb07504a21ca4897a2a10e429424aca593d08f17652c459392b413a2148a90e4aca593d25e55c5d8652722b4414dc23c47c4846b25e5e44e97529a5240f21d91e276448829361122d94e2343d87d10e638a0847d59494a396f0fa544988652ca54ca68565254444845d25a61424a225594144f49caaa242415230591128a84885225651c490ad10e4548892d0320a45d931096a484892544cab)
(k 8 25 0x5d89c92224a24a2ac9193b4841749c97624aa6892aaa07d24a5d95b1162bc559494548f13953c4949b95525a93848cab0b612c4e54b0f651d1f04948f245051054ac898478911761c4a891f2562843d94f16244cab92726e5a490a1e12f176234909150b256c5594e2951d1210cd97948459d252ca11e8a95508f0e44751f4e44dc6912513a5889e9255344546c47925424a9189123a5058512113a499130a48f28288e969122204a99152c224c3085510a2924e8a2a821269ca5e34e5356f2b424209392224c1a97b11a2752158d2528e1ccc697f2e25549c89392f14a4b51d13943d5913913125e5049294912f2ed150ab56411e9c97117e52cac9410e244c9e94d24ab28428a14ac1c4ae9155542c490a3a142258439212725c46388d19c214bd058a2a4941e52110a44c1e5952b410e8a8d229282823c3e8a12b64f418537226474bc959484a509b9592aa29c92a1e4c48992b0e22ac5d91d4b511))
(br 85
(k 8 23 0x5488d92522a51c4384c8b2099454249054442bc379765883da5a14d28e3d95512a49c9289b10e4acac899274444750e62944882e9390a91371414849129a5148e84f4948a87d222594a394911a478474bb2b441424a4889b4e4bd11b25a4549084b2562648909112a46c388a51114848288e95a26c26488a6223e2647d1111ac2948731c27648c469224e449d2d13b044a0a4b49128e4c43d8732be48d210929228d882a3e1f44ac3a8ad132654c08412621f4328731761ed110bb10e0874144c9224ac56a2620a2648d94d15251c9193915a5243a9110fa4b553113454c1)
(br 145
(k 7 18 0x10f095a769c847a8a2b415e56a4229a828a2a5e0ea136494993041325792f28a2342bc9b2445e49c8a2a4a5e8588bd4540a520a5553b5249e92525a45449c95a72888488528479362b4a90ca21c408731162425788aa221e431c568a55145252d08f0a94bd2509925e494a297e8e8a284149922251c3e8952ba4b4468ad91e63888a3625e8e8a11392c446d210969224f4829210fa2fc958bd30531)
(br 151
(k 8 21 0x27218e8885f8c72648d93110510e3f85290a18e4e84c94211d26c2c94315217c294692b425d1f14529c284c113b0891ec9c91b0f247c4797a2620d65291d244274a299f1825a4ab97f236244b191d15a8984385f9323046388f97a2b444d1b18c244bb058a6e29426c418911554744391f0fa6381fd152042fc9d12b284244bd11d2aa4ad450c714a4788e95a136474bb24c2c41025885897a0ce56824d3b2a49b09210a528bf08e15a304a70b121c294650bb0ae3045f93a13b2a44e92b2ba5a49c94124246c888a715a4c46091531c4c44949909329435856a0a21c214bb11b26c46cbd0bd47c910a911b2c4888a297e2b5131bc1628d8bb1494449883793a176899050cdaa69292111b06f18c5f94320aa28a291d18e46d3b1455ad27)
(k 8 24 0x28e10a19c28e889252369c87506d2ec8295e1bc5292b21e47c4c49109357c908638a90b146c968a114a244444bb13931a928a197e4851d1213044e5271372b429a928ad17e48482a8a10a1254749913a43c0bf274a527210e5388f44418e52a362841d4c117a24e23a988bd244474bb15a12611d2a44888d14a478a709320a48452a6208c298a28fa2c42eca10bb2b45e85e9824d8139444969262ee8d8a531c9390524243ca38bb0a62f4588ad2bc1624d896858a361060ec2f88913650c47926264af09943c254478588f22451d0971112ec8d0852224385491b2941644788294a14a5684d91a2862a45708f20c2389c8fa24a415310a556c15e4c90e638548ad3047b4ec26c3045492523624446cbb14a236a2a761cc2c4ad1112f513)))))
(br 136
(br 96
(br 137
(k 7 16 0x13f08756cb399924e306978b497625635897b1210e1ed6f0b892b0f26a85a8a1274568bb1712aa869862421aa3152711211e9892f51c0aeb794725e4c821d8313210e3596f0c656ccc8bb46c2ae25d97035ac64ec9595516a0b26a88d08730c910472ec4acb1a4e29625c5d93e2b43549088951cab)
(br 97
(br 172
(k 7 20 0x4497a1a4929490f212c3387b0ee1644dc4dc8f2aa1dc95844a925584791a136274bb0ab1aa52c5e8791f42acbc8730a6122aa8770ce4bc225530f20da6382c92f1944956708923c1643ba621222e94e15617a9288d0912d40e43490f1764d84393a2924dc4eaa6588a48b8a4a2d44e851d3743c15d5514e25e8a855976067354559372ae4bd2b2845253d)
(br 177
(k 7 18 0x4853725652cb384e8a589b2565089597613a588ab1ac4956f01e489242929392aa538bc96529a4149c89baea554a5ab624229cd492f14127235848a4a624a89552de27ec597317686829d752fa1b4b7a7a27a4e40d236ad298827a5a4791214e42b15a55d9908aa4259c5a8b695628eb995524a26e0ce58a56242c18b58961365d83495a1aa4f8b684b4f424a58a6252d49)
(k 8 28 0x12315d2ca354aa8bd21ac584b5316a4568894e406626c9d8a113e9894d21eb489bb425448a8bc96d4844ec90a4a162484ab8b521e1ac4fa921554e4485494ac4dc1644e49b1aa4344f973112a4a5e08915ca389da72c08615050965242252117643c21c9f15a5cc51d2b13b14e27d2f06718e278c58d626219cb113b08929c2b90f26e4843d86b2e627c590ac5242d24d90f0ca2444492b2a29d89f1b41a498898a9243c4ed2b2e6248aa9051a53325452517645421cb516f27c29d210a10ae6a8989623c8aa891ada41492833b2a2ecc292f25a2aa95895b02ba8a492117617f5a52521e0b5435391672429b8db96b0a61dd550590d2494a09532de27c87844b9a2aa3c8ad41427297892a421dc588b519541431d815d4674aaa5625626c1b50525e31c96a62938484828d516a43d831224b4c09550ca27c259993124e53d)))
(br 147
(k 8 34 0x58c9d853844a8e19c628a110612c2f8a38d25fc31c6b16b4bc4ec7350c2d65593f6a44ed97236125224bca1a276ad897853912a485389f43c2ad372625542764383596b0a121cab09f1a41847312e19c6291b4ac1bcad1470832b4bb09913e0ec2590d26e3544685f0e625c8d8bb0891ec568a615625627ca3ad646ccd84ec870764dc8d88b5dc4b8bb14760c398ad1dc1569d835a862ecad9550f61629b8c595a4c55313912f11248843b2e2ec2ec531214ac24255a8e43c7d02f14e5f89c8910bf484bf94715a43d230558fa60cad9670ce15a9187b07b49421c9094228e3593103da7260ccc8bf2ca4c443a1a28e262dd93e07b4e4a38ad1062d4aa90f24669c5faa62568d84890513e19c5691e11e5d8a990d2762f43d8891323546391b4bc9b)
(k 8 26 0x8732e9796710223c4ed3d28e2764156f21a4dc4e5530990b331d2305718a1dd2d1530ee4ac8693727cb484f85e90522a21d2f27225edb833ea993e48d371372aec589d09d20c2f4c712f2ec27d2b23610e23c508ad0a10f22b40dc9b9623391b2fe55c2ce8688f2de43c508ad17a3d84dcb50c74144293230616a1ba5e39a2364394e2ae2f4bb4ec9b12b16f2764bc4f90d29c5d8cba8e2769b83d98e5a4631050ca4dcb685518a284478829120cc244b10be13c5646b0ee28e4ed2b2420a725a5649b2864f5390890d63e862c9113e438408920da5d9490ea2b4ab))))
(br 88
(br 106
(k 8 33 0x65c872fc4d8a11775bc3584988e18cc384dace45443c9d13b55c16a4387d21e2747715a19c21c9f0b51fc4549711b21e1ac3f87d24a59c9b95e08ea989593b2720b4b39371124bd4704d90e4f4ae91b25e2b44e8672ae15c31a2607f2fc6f06348c4ec44806d5b0d65f86d0de25ca992349c1e45f8932c6574a891513a1f44485912543c56b061ec57c484872cc07e4d922112164ab13913924c5f8b325e5444f9270fe2acb08711022844b94911244cc5)
(br 56
(k 7 22 0x31a0da8691d29a4f49ca4246cb28c50c22f4ae86913254c1ac86810e2ba1a4ec9b1160ec434c32365a86287d1591b44c9562b24341e46d132a88558aea368a8c490206f13e4dc938ae09c4b855082136294690938de4dca39860b2368771322049d)
(k 8 39 0x4145787711254ca89a930a5e4b38590da284b687d1762f448a4e4f449d131394342e86708a484242584a49532ed250bd1765585d8aa21a21a2bc9122643cb192b16a6288984892b49d1b139132059264914748a8106474e09372925a891264468691562ec2c8b30ba1142a86720a15e8a8bd0bf1f48684c98a495310912040b5256524994c42448a92b2ac8e9130fa22c339252a22625f85508a4149088121a2cc5d89d26c2742ac90a0a454ad1370791362448d8ad2b251cb489f4842ec9d1124c45a94a09393aa49311425a49281653924436867139434c284daea242ac84e9051e44081ed2129451c569121122489c89ca1a2725586529a1a4c504886d4845d03390f1ec8ea2a2d4c3)))
(br 72
(br 156
(k 8 23 0xaa8d514315a3556528e57c4c94b25e18eb395b27a14e628b302924e2cc3b8592bc58d790c5316274ce93b5c418e9593609d21c9e8ad13252c978b32be9b80c4c50bd0b28285ea5e26e3384e8aa1ec208792ba26c2fa5eaaa17442a620c3634bc8bd2aa2244152f2862628d9732a21062f4638870c52bc558890ca29d270c514e3388292f2146aa1a2864bc22451c438e2ac94b2423429e85e90d4c44989889897a4c88690a2ba5683598a31a554d488710651cbe8ad25a50c9593d3544f5650bd174b501ac6798a2d53d33a2b28686917126421a5a96d1e44f52f0ab4c51d)
(br 180
(k 8 25 0x9385a92f4c43b88d2b24742d5130da18a2c82d54122430c57a0a0ab2252104348d92528214c49883225210ce5944291d2aa5440b2439131024844ed370895e4aaa5a17a1293129458414c214872d4ac8670f623c82852a423480de9788d0f624c3e95124a414991124d84789083d8834b4338692da5287d11a1744d8852845748691d2421125287713e204368390fa1242c89698a544d50690692d444d5117a04a828852ba5683285312126c528ad2da1645e95126e0f68682c97927e5549791d35448505082aa2928508da24244cb789f2a62f46a90d22479)
(br 32
(k 8 30 0xc50590890ea21a24a4498a26cb08f620c634b0b0254c4f4bd0da2a24e84c921575590c318a5445e8e209954490b72554484d526217a21a2744c9211c48e83f092204aa96a061ab233c919416ecaa91307b0872ba4c849274126629aa1612252f161614315a11271aaa18ac8ce2268d88e93d54c40a5a16a2f4508628891ec4c8870d52742d5532aa5443901b5215644694132a0ee6a87b13a5f45652513d1240c5512aa47498b921aa27a6d49796d0aa124b3921166284c687511218e6282caaa2426a892b0a2a22250d0968b24846d564354224a5166388c5b02071224b56a4097b1a1ec8986738269432a5a2aab898923a494c3985142ac91b0b2354b688121a154908ba1322245e9232564bc5747116621a89981262828284af1aa1c407b21a44a42194a51592f430cb509b4f4574a396d09d544408bd13246c9ea262b28e95517d4c4538f222649c850a52262d4ad)
(br 172
(br 90
(k 7 16 0x691860e2438188f206b264528ab28230c8f07913a4342a87209f0756508f2f411e3187706222c108578f218a298930572f4891715542a623c0e8a14b4b88ba2428e810d1c489106358448f21dc1e48f2aa2428e8968ba2424f8389426a849)
(k 8 34 0xa622c558494592564c4b083a0364490d24230c3b81ec89274aa830c9390f2a22ec8e9850a23d84b4a523c539652aa4ac3b89b0294c72249d0723588d09885e932928da1662945d92b136234aa8d208f25a9e92b30a5548996121a1dc4d92111a1b4448521865b4b086922643446955089484670fa25a1a4750a892d13616cc289f242478cf0992cc6507509f256224638c312e52865176388224bd0a530c9583baa22ec598528e25082bc891321bc5384491e2cc398c719e1a4c5127052a425453b25644caa93d1322a250525161604164bd26282827a9281d0aa1d49588921a5e8ba15e0b21a4c30fa20c3692f0af314c290d2a26a80f652a42544b993f2864bc6782748f25e5d87523a286958bd13617a9e8650c3354988a713255479))
(br 52
(k 6 21 0x892d5210c3434cc8bb1662bc628992a62424c52f2be0f29d91d0991862ec598c515a898968c51642ba3c8da17482881)
(br 204
(k 6 21 0xea9295d22651cafaa23544c4da96a1662bc9187b13e51c9e8b526e54c574a983c91649497a6228e4fc9b95326259d6311a4c90d0c328e9089289e8ad2646a9652c22d49590d2628e88e9270eeb6893931414a0989)
(k 8 26 0x1e5272261324f44b51315a54426e6d44c94a44c868750b98ad5455524a0c32bc8995524a2243e86d354795e40a50ea2a26a9370aa3caf2634b294172414b2d497af29886945cc368a107aa89311e496a3a2f24c4929552da1d44c8a50ca4ac9d3520494af14a474368f61c5790c34842d85e9560f22a8579aa14a5085e99e2143287711629c4f49d90d2c22bcd49652262aca08c323a1244f4a092723a124969aa214b50a516a5992b21c44c678538c52c226c0c66195e1125584e96620ca9af22ec1068997a22611e44cb288524654ca191b25e4c4409550ba2657909903c2496a0a091290ada10e5048987717651ca992f2562a6249a92aa2652705e8c31aa4ac328f2a88c089e89b2651d0448994f4a08c596323a9692b1aa4c4591ac48505)))))))
(br 150
(k 8 29 0x2765f93113e44c3d8cf1362ac9d23a19c9084c49d226598610b362423cbb11d0cf1b56905297e2cc878a109238826c9915e5e93909d0af285150a50b3664988bd2d2194c484523a1a42f5151764082bc6d2a64f45f93923a6280e23a93125615d4c5992d24e412d0f11b2f426c8d9530e64f421d2f2962948314327a1c8ac93727a4f84bc871362ac8d92744c074ac9130ea474af18a4c8388d25a811e3b8d222a2089f2621f45287116a474959862c20fe4d88918a6a855049d9927627298839052a623f91308716c368164a55a45089596a4c850882142309c105f9326283e913256584ae93d224164574a51a42a87131230c85)
(br 180
(k 8 27 0xd21122d41c85d0b216a6a8c534a909550d54943e86a91d4541a45a84a14a22ab68b524a4743e8a49aa248b690a4c44844bd1526210e4d8bd0b55347912119e18c2087b17a1f46d06a8479362ecb5125484598c50fa234368cf17a1124ec5907922a22492ade22a55855882ac823a26c5ad27074ad93704b2bc524ad2d400893872614ba86953117a8a8979372a68d8a493150c51d4d15611d27203aa4893a9a1a4ad96a614ba90f0ce164369374ec4c51312f4142f5251393144548d26422c5591b14a19c9f96715a4eca3893a9a14a4c4aa8aa93214a6a85291a2865e8478da112428ab143454a10a50d25d90f0529422c88a8265312d549049c5796a9894737a2ac82a720b527d0d57421a23a92942354a093f2864ec8996d17a29551)
(br 76
(br 138
(k 5 21 0x2b22fd1d26e5a8bd1564140c25e8c717e24c958ab27201c3a95f246494538af2a25249b0b52745690f)
(k 8 29 0xbb94a08f0ca2bd59057294ab8ab49c4e54b0f62343499905ea72c083490a1b40c75249c95928e59d770e650c2bc9f11e15a3d96115654c8d82ae9896aa5aba24e2462acb51ac13e23d272a62b26387b06216a578810da1cc8d94b1562cc2e8ad18ab2803a5a86d2aa15a55aba898989271135548d96126e978938189490e61649787f272ae98515a3144086d17a82827654d7521e2b44f8310da564b50b527646c4f87b11a5255d4f42bc7d24a0a749ca989f09ca7656ca586b116584a997e12c398ad1423145e85585fa4e5787f1591b551139015ccda7222c3c99911e5a86720a495311312bc25e9ca760572ce5a90f24a078958ab24aba89394a272188ae8da13e4ed812261492d4690f6234a88810fa4d8664a48b311a1949290e2945f95315629c3489b15e614b88ad12e1f4188592a23151d))
(k 8 35 0x16a0f22265ac710ba14aba92f0770e4248412565541dd25137544a196122a22aa981a4bb2744547b14e186578439663145e84792b15e2945906d2565584796d29a4948a91202ec6d30c27caf4843988714a2f45988a9364ac67564121474208a51021a4435852d44e9370b2684c89a9166584c6849332494495151565b4a8955282314d508f184574ad1370c30871dc46d3705e33c26cbb17a3c8368f60f22c85a95a50c29a5a915224494498bb1aa20c3a8ad1664e8226348c52ea56c91844a6e9095328e4fca095529a5c4408bd2a257498999585790438f21049291d0fa544628b321e1fc3686121416629c6289295a9d88f0d624c2cd2f13e1e46784349283e9762b4564d5484c30b31864ac87044ab2434aa94d18a18427c1a872634cc8ae89386a634690925a84eca192b2d4b79531562b430a3a13b4bc9587f24a47485051cc34849b9252961ecb39434544ac4549b4c549)))))))
(br 96
(br 152
(br 97
(k 8 25 0x821764d9050ee0a427c5a44148988f2ec4383eac6104485391252c24f8ac8671764fd6b1a41b4ab8b2242918aca9a18326d2f6dc164349370fa0d2454bb1375c4a992329a4bcb18ca10d5a490a9e07d2ae534571394b5470318ee21a5a94f22a534828651245849c85e83397628458a4a5c41f50d2ee5bc1f53f0694dc25853a460d24f89ba5a4548f8b0a2624a4d4479532824fc1dd0521a27c8f9132462cb1606d5644587d10e48c29c36ad62845fd4d1024bd2b0a114e1424d88d1372144089098e4acae8b11372d4495151e42a248d2516a4d44d821c7727caa87928e47c959155241e53d)
(br 137
(k 6 20 0xbf13e13e21c6905bc6922a55c5652151cbd8732e228e5553b1992b24b52b1592ed610f2314c589d8b790e5051b0794342749589f0ee2f459026c9f0fa4c84ca562ecab)
(br 138
(k 5 16 0x4189711e2ec4394128e19c258c73161ec31d2b2362ac51d49)
(br 143
(k 3 4 0xab14b4e490925)
(br 77
(k 7 29 0x2ac47b364d4a59412a625cbf8c729e4dc485590fa5bc4e52d1375dc48c96a4e0d28683d8f24888709b893af2919492425dc4b53915655cac93e2aa2769c94146c29a9d87b29e5bc8309926a958bb05f853b368295d09f21ca8827d214e42ec3789d0f65881e50d52495819c8748c494868fa56413e1f4ac9372ed4d10d2725e819d052ba2d45093b26e4ac99236978cd846ab25bd47)
(k 8 25 0x25e18ea38ab12129e29e8d82b87619c46d6f13b1bc4ec90b064fc1425e53b5dc2f490a5a0822349a9692ca5050d1972364846514f14e46c4f9832f2564aa8bd0a9a9e554bca4a2652f09f0bd2ed2703792f29c438c725a1c4468670f609f264b317a23c50a4614e2c4b484c9661bc4188f12e2ec5e8418962729389f14c0a1584bea4231ca988324ea384f8b395328e53cb7a46234ac9411624bd3d15311e1b44949912d48ca382f1425592224e1ec508971562ec4e49194718a2ec4352f53c29c831f448451c9193b0fa1e49a8a12452b10d52448cbf))))))
(br 144
(br 137
(k 7 22 0x438b108d20451c9f28214224430c9d0ce3144688307726c5d8b313b25c5f8a386927c51c8f0691cc0fa3b8970ae14ca18bf13623c468735055911f0ae27a31627aa1a6ab08730ab2d29d8bf0fa448489414341765585da762c6a393d0ab4348a8558fa5b4629520c651c3549f0f6494b3897047986938a3a865449e8f21762ac568568ee4ad1b)
(br 97
(br 172
(k 7 20 0x5588783c9aa2743788f25e4e44dcb596229e2acbe9763d8b513e29c29cb598e4ac4dd8b0ab47c0325f57514157ca48ada6e14d5254717523e9584e89598e35418cab0592ecb38fa29a55c614b0abe5ac95b16cc895877112156638bb2c2256c591f0bb4dc62cb593725e478638962384396b16229c4e83195662d4b)
(br 182
(k 6 12 0x4eca6a9e0c4348a7a5e25e9a84496a5a421aa79794145a44d5391754bca68adaae31c27d1f16929c47c18a7a23e25ac629e2aea492b23e4bc8289ca6e43527)
(br 202
(k 6 13 0x11221c58c1347d26c6a87511a23c49c9d13e28e0fa4495626a4b45e53b28eb88ae83b8b5244a38245693542887d06a8d24544fa925081a482ad21d49e83e915524bb)
(k 8 26 0x2ac5a50d11a2d41dc18e2ac9589d6f4891423e833aba4b4c2951175141495490920a7244790868ce574ab89d30a524968d22b629655ca895b6f4a39495f45a4494969510aa4d4912929b85a897a9ec489c83da7658c4f8ad21e48cb89472ba45482af211a164122508f26a89b83ba4a25a5a8d520ab081a5bd11618e3c89f091224a489653423e51c9d8bb58cbe8d52d653c48d394f44541dc634690b3a8e47cd09411026742a89f1566a90f1414554915d5e44ec910978d52ae47ca689f1a49d90f2e20d247cada4e51c2d52d0fab48bc9050825d48a9762763368297514f4545a4b50ab0b26aa7214e2465a97522a15a828f229e20ab48a727605353c7717555c31ccead617658c2d097a9e2383a82396a415275dc26c3e89792222cb58a10772244f87912c494a09394f5a9))))
(k 8 25 0x3ba1a1aa598f64d45a83b8c98f24383ca5e13a5088f1472565584394e2ee5d8ae9390bb1229796910d27ca893d2b216aa384f8ea5d46284945893a2a93528221a91891b162b248c9785a83da764d86b1623145f91f35425e5a9052465043a9355b421c20c7b15a29c4d98e2722b2a38d987b5e421d830965fc9580b042134318ad13911262c3592b24651c910592ec6ac5d92b2ee2f8a18e647cab09da1a17e284d508927251c958bb23e5584acab21a2c44eada3147d1252562ecab9431392ad3749c56cbf9972362ed5f)))
(br 160
(k 8 23 0x1122aa8692d12d5649c8ac8d5887055ad6cba2616957caa90529e2ed811054e4b785591b14e4144db060912acaa95143444c694943782441ec6917e5644396309b4e52509c9229696d0aaa722ecac96326e2fc7d2b6286958548bb0ab4e50d4ec24a488590ab27a2ec7b17e4dd5312f1612ecad8ab25a5bc53937272162a993e5242e22acac95544d1f0b4a265b4ac97d2de54c6a9372be5249c87d29ea3893891272918224b54544342442ce9d9631769c86d2ea6044144901b0fa2254912f55c89a4a28e8f8057245053064bd2522652527023c9148c89a5a0fa44d1508fa7226c9d9272c64f43389ea0a4acaa8bb226139256559131761f4494a725e454638b51644acb112f5249bab21390894948f838a262d2369221123e84910d5248a85a2a6434ac949246b685d9552924b45094b1624e43985086d13e869472564dc63897a3e1628a88696a16323c4094f2922c49baae21a225131a4c3)
(k 8 28 0x6382cc5721c3b9772ba5fd9716a55c3c94f26a1bc9792b10f4b41f45894e0bd15c5695618e3549788651c5d854c9d869494ad94d2ee1f41624d84d84490e2ac6ec9f414415354342c51b0b12d429d2d10f2fc9e84895713e97843a8e13d4b52349c5ac1366a97f11a314ba95b2aa43c5fa76b68438a990f28e3146aa4e5749e97b31a2d49b87d25e27696ab2454246b38912aa4f45d9772b249c58c0ae92a4e5dcafb321221ac9f9232b21f48797a0fa5552b0a7574a68928c74d418e87a9e56c6a93708790e4f52d10f26a5254725e5b45248783598e4949b81bac651c47a2a0cd90f49cbda765c45a94f1792a21f535089534af83e8d627ea5887a2a4dc2452f1aa869861624949e92325e46d1f))))
(br 66
(k 1 0 0x0)
(br 141
(br 147
(k 1 1 0x125)
(br 61
(k 7 27 0xfa23a5488e81bc3b8972ec4d85da7214f2ecaf0b111a5986387e1769b829492976c684d91360c11d2a45721d212de9d86393b29a4e4275312aa9189d8c61d4494bd0bd0eea988e93213b14a23a58931226908630d22f43a8992aa62855c9b8c716647c3594d1024d44d87f4842a52313254caa87515a558588bb12212c468ab2a648c3b9452a22742eca918a1763c8bd284314528ad22423a55ca90a12eccf)
(k 8 24 0x2762d51d12a4ac6794d0c62344e8c504d98e23a6294a13b2a4b30cf09b16a5495a1f406f474d531a314958593326248107911d0ee26c29859106314a684997619e5683311a5486323c21d130910b347460cb509133c2592b0a9314474810a55349a8751762b4ab14f18a60c3f94d2b629cb391f26e5c43a86326a2cc2a4bb15a2d4af13915a44867a62256434a89250ce2cca98ad097a6255cad8a704bc912cd5130e5cca08ad15629e56c959452da58497abe27aa9a3a2f45a4bb097a3a14524d3b15a5349a95322a17a355250e29c8892c426e29e18e6a887296534cd9450914dcbf8ada7228286952166314b12629089293255523)))
(br 88
(br 142
(k 8 32 0xbf1770790791549e8910a11262c84a89227a5483bab215eb990e25e3783b98a03b87e49aae6a85488b3325f42b8491224343c88115e1dc4b9271432ec978f627651c5789318d211212be22c8f92708751c3d8b31764f83543553b0f6908810ce152598a72e221d2301524394f27a43cc3861256284628b53545786aaae5c49184393e1522844989f18a61c4b8812ae4bc7b09f0872a49106918c10e5990d262314a88ca29c24a420b52726a89328a55c568869224bcac8a71025245da86505612de22a21c578b51222ecab18618aa9925)
(br 166
(k 8 27 0xc1a769094724620c51d2f14a17451c7b21a27c5d82a420c3f4849e881176124558a50ba5a8c315a5e444813e629231664c5211762d4b995f15630c8f90f2de4349aa9218b6045989d33a4348f96d1862ecac9314e4a9840a0a4dc13b14247c928ab24655c939aa0a4628650ba1ec978bb14a2b2284791864c444a42a284ac8694327a294b09aa1ec619390c2a88a4a82012ca509f24e2d4a91366a9992721364085a8d2152b085a9562b2929314842949d0338874847d02b30ca093709f434bc95320a22471)
(br 61
(k 6 23 0x2cc18a25d3b136504c185490e0ae928930d548c938579564c52125e4144e8bd1761226185eaa614320a2ad212044ed0d)
(br 56
(k 6 20 0xee1e4d52764342cca91472d45d8314d524c1dcab0d548c98a42242b089d854a56454a090f17654c91a4a0a52762843b9273545a90d21e54c8a85aa824d9051154e461889)
(br 51
(k 6 18 0x35459851c52a76438898c649c4989798a4c427caf1769081e4d50da1f4810b49aa4bc5691328e5bc868c24142be24297943314b590f28e4148692310e5045e92215e2628990510224c918bd45457cc3)
(br 46
(k 5 16 0x4ecd51e4b79610c216a3686aa8254c5589c89c9368a8811521aa49c5e9221226190d)
(k 8 26 0x49c898891565681269d89b12e1fc0193915e524bf24e314a08ab3542be6189f10e4349107748c2644f8ad12213a6195324692827c958b321a2f4828ab0d44188929254c9194117630c488da0c53549d9471222b45d93d26a0fe6195308714a30d050b313215895a3e13e869134bc4f4a906a8af13e2869c86aa4e29c5d8869361aaab8ab0d46189126a5a84f8ad2622629c82daa622682856a8215aa29231868a8a3889a762a453893a6257c5d821d2126c1aa256979572629094a2bc2bc55c9c8832fe4ac5392f20a9d8bb24c26d5307d17a2cc5d8ad2ac2b42b443a4ab589b9861f89283185993e28e899231121dc9c85fa4e29c5d8539860812b4898c52ac98a421562f45d94118648caf16a28e30d1512423e9286a8938a52fc3149711258418caf14e10ea39570ad494988b317690857a2a13224e6aa2630c53)))))))
(br 80
(br 106
(k 8 26 0xb59661644bc930754dc458978c625e3f9271471dc488972ae0752d42c88b27c26c26c9f23c1dc21c9b1c434e4385719c26c5286927656811a308572a44e8f61260f61da4610e1dc3c89d2ae0bc56854ac22449388f11625ccf0a92ac51c4f92723a2443c8579522482182456915a564204791ec1dc930af52c4f815caf12c2d83b8791ac0c64789f10e16c978ac88211e569732d41a4ac96111e458a495613e1a43a88715615c3389126cc302954d06b0b2618a693648c2b11f186978678d253c22c4184f2461ac9d8930791dc9bb9e24e4bc630fa14a22c490a519c558974ac19c0f25285f09e2354f0fe23c3a91307b2bc2a57314f0742a4770a92ac244510a52042944692b10230d4904d584c5)
(k 7 24 0x3ba4a5248a88d21a5d84d8ea2ac918950e621c538a696a33c5285d8cf14a0f228e5a54d10212627d2f30c26ca91252ac598972b423c678b550c1221e43b82e8791265685713b29cc312e21c3e89b1524481442740ed4d2b49687d10f564c32bc43c3b94d31424c928538af0c24343e88b1022444354d30c4bcc51522cc43862a861ec6709f07930c2b4b50bb50c1792b16631471))
(br 106
(k 8 22 0x9a4d88f2261ac4ec5109133c24c8108f0e25585595752c2ac3b8c25a87b04091e1bca792b0f627c5589d0d62386709b4dc276678930ce2343d95a25c4a84dd470de1ac2387303714744c34ea394a27220c57a3a27a4a8a5ae60ae47819c5726c8715a0e62763da4655c1ac2549b4bc4ec4d92e0b2272439565984f84b89d84b8f63392753c23a6789f15659c9393915e48d3d0ab2769b84888125e53467838a76b0825c4f881294102499225852b0410d62bc558ee6285589d8879660e25589d12e244a50ab4e4b08958d603f12c2ca4e24e2bc8f08f0af49c6792f12e4ac5314908f2bc4a8ee1394344ac6b06b2cc9b052d3b08f21c3589b2bc83061122568478af14a524208790de1ac29e3d90f24e5241bd3d1491062d95f25e4384ec9326c4f44895618a50cb09494ac08f4ec91ac21663d8470a21bc81474c7)
(k 7 24 0xbb8bb99e898c70cf4e406f33c9147449c8120a226a393714a18e4387d08694d13a31c678a65844386b23e4dc23c892562fca594f4bc2b52307b15a624cd97705612c3591d2be5349189f2bc49456926272414439560c724ca38a70ae1bcad93d0d617f4ec938a52ec3e9b32962543d8af1472cc9594f2260d62ed2517e2ac9b))))))))))
(br 135
(br 107
(br 136
(br 148
(k 5 15 0x1864dc958c713b2ec6291717a2348d92d2a64f42a939)
(br 88
(k 7 21 0x20a1174dc30c810892f48293618c2484844495d27246c911423d88d2be2364189c921092234528811224388c91724a5989b95e29c2d445d3718a49c539321372724889da42498ae859a72918918829868a89591b126414ac8992ba4e4a3)
(k 8 27 0x1e53718a1865a9254844387322a22e9584ad212ba4548e88d5d44dd6f2a6214116528c7056a425743684d98e618568de3143a8528712f4b28294bb2aa1b4ae89b0aa15e24cc71662f4b28a9a4a4e47b0a121c4848108721421c5686914a1423c892a4e14a9095f23c2ec959272d21a4599390f23149095b1363588d24449457443ad626c9f9772c662cadace11e272a995f14331c3d95b28c2342ccbd24e4ecb08a132260c2452114a18e438908d2146a482d4a124e4ec9e8c72052309094a112242528f628c228330d24742b48d46c10e488ad89185d1372d53d5dc46c330da075244529251e43e86291a2863481653932650cab96f26e22c3da3a2a6b192713922e1665aab2056d1d21c3ca7a2443d8692aa5a4938ac94925aae88d2729d854d1b24e4b44887b28c991390c311e5e87510e234628478921a4264612420652449312324252890ac22a6448a98aa0f236917151204a489190a45505)))
(br 140
(k 7 25 0x1774ec8705793546c8e93314e2948a9621624996313b1262f4c08812a24743c88b0792643a88516a2944e51b2b416a5491e22e358a6a565644e48a98613d24c588910b145c9688723645525052a762ae8da4207b46cb792d1165749f9672c649c9593326a4a4bb96b23a898a3)
(k 8 31 0x4c8794ec918c72ca234ac9752be54cb58c52ae24c26cbd08d932a689195717a21cb294525a92889058935484448c517a54cac8931525082f490849a4a44c5d9521ec8f22a2d413b2c48ba3648853c5097656c9588b31221c5392318a2245a8a918e564af89350c4a54903591d1029494323618cb28af16a1ec6044e9622cc4688d922264a304592524e5ec5d9832769093930c09d0b11161942ba8618c5a84911e5d95f1121024dca289b1462d25349b87516157ca130c50c918e624659895a522a463a4210530d15030c9194512226c9d0ca18c448b50e623c63929485390b11768d96b0a908114324c50c3b9832f614c8d8552be2d48aac2244b592b2665d8af112595172a622646845c9a9374844893926646cb296b11a48c63a4a2265e89293256885)))
(br 97
(br 104
(br 136
(k 8 29 0x564272ac92523247c9e88522a9b88f2ce29cc0947159096ab25948aae22149caa61a44b4a516314ab685652b232ca84789b0ca6e4ca86b1162745286313728695a4e2e2b08969390a321c8a8ad31c17e5646d93954cca88724a948ac93722a28693b061824fd0514725641494a4212d21d1d09fa924f45e94325a4e4948b0a3a91844826e60ca51621f46113a1e521105304414851214f44149eade14ac091d1591212952d1851942151917d2ae51cb79294e53b)
(br 96
(k 8 28 0x1b62f449d2926e4cc3d98b2f650cb0921092ade9584ad2747c495231294ec26c4ed292d631c49d252c28281a44a5592da1f44f3265ac908a1aaedb89a95320a48c2a22789125a22490a4a25ab0b4a10526a594d487d5a4a88c2145494a4935276252b086f0fe48454d4f0db49c27c3309e26c5383ea56276a18908d61369e85d1352763c85ea2611a829761435249b86923e07d1a49391f4846d82a94549482a2a22a494939130bb564b48a4a8a55c9d90560413b24e568bb36c2e8b0a0a21c3d8a708f2843595109ea925e4791221f4a18592141129491f0f24d4968a70bd2525184291f2861f4b68b621c9186da760b6908ba8db45539)
(br 146
(k 8 31 0xa30e65445d8790bb51411ea294215e8f8a709f16c5148717e4e8ac8826048e80ea4795e11e509222a25284e847a86298478a122a47c4688917428494949272338449622723889b8a9a8e58c9188929245458929082294bd0d21272444e8a51b6684288692d25242851528a14736c43867246948a197e4148516f1422ecc796523e11cc09432b249c4a51544c4d4829294ac18e4dc3494550c5093548426e9c87318e5844e8a2abe1b68a893b062a28e8918d213a4e51915128a4544691d4a450c8ca261294e5351392c451419c9ba66b484ad5f48456490a0a5688c9511692749c95922a1b4508912264852d)
(k 8 37 0x25615947c18e9093d2262c4418bb14ea1977053a86ab9554ec3394732a276c18319465c4b5890ac221c24418c5243c94514a568b1484af1451341e4a494228a828518414ad0eaa1859079514898828da4ac2b49d26aa8820a57a86448bd091214408a484d26a16c1f8950f65dc60cc71131d48297112321c51cb107528458cbd153292485274545242a66da7226c4e52b4b44ec47819a3e4f4338bd25a4748aa520fe4549a89112a4cc4852b2fa5bca98b110a194898811a454ca793b1621cc43a3208f484a49830c659c4d8db27a5449492b16246537))))
(br 96
(br 136
(k 8 39 0x5fca731e6dccb9a509e594ca8bd20a5e46d94d2761495655525a2b23383d30e2b2ab993139604428573064f42b295a861842724f4588a12ee9da3e494b38a9939162214b592151c4ec27e949213065389e94351c4097629214ebe850a529189c92507f4ac6392127a19cc98870c223e42a6e13d1aa9d9050fe2744ed472ce1374ecdb146276454568a328eb5895a4650c4ecb115327c26c5d94eb78a68a9a9231caa96711e4f49283d2ae64c5bd7909b51c8f841496af2918c495922c22c9588550c2148f9213069d8348790d55e42499917a20430b021b6b4ac60d62c45089f13b274d485889d1eccb92d1366644ed372aa1362c4ab9432ce27c358a3524484531051434845897606f2c48284ecc74849b8a32b423e638a493a2f4494b113b48431ccca0a4dc50a562862b29d9aa14d5249b93916b21cc18671531369d9b60bb276a98892720894ed1f4a431c9493b2aa354b796b48d27)
(br 144
(k 7 18 0x1aa524ab92505da4e53c49c5d942a185d8b612550cb094f20a3556909d83da4e34a720a150c4b14328c28493a5618948c9c86d95749d990939152848d0918d255db311524e28c2394305d942ab86714765c3587f44c9e8459472525dc9e94d14d0c711e3d8d516a58caf8a74ec6d8afa268f89a9290475152d)
(k 8 26 0x26d4f28e9a9852f629c5d896aaa14ea9a9a29a3590d27e4dc9e89b84fa4eab89a95728a28a62cb597b09e21cc088559d4912708b11eab93718e29d1f10d09f28e509370d5554b394920a998a696f1764dd2b0872b24f48294514e27a938852aa47c5da7608d08f2844e89f1122b49ea6a634a896d0aa1424ac9e89f14e6a85090a10a82ac2053d472f623cc295327e508a720a36c99ac211463927113434aa8813122f428d4926e8a82925097314923d591336044489d11a4149e85394621c5bd2314555c176a3851a2a4f4959972ae89821ca11ac11ea287b214226c091543436d1f49423e5887525a2ce4388f933564938a4a1a16236c8fa7624a2c4ad16725a4ac3c959534534a1a7a23e4f42b4869b694847c5b25649c6d95328c59450d3b4141b653c8a943276564ad1224b45a90d0869368287d13709b434b10611366389e8b121c2ae4d85d27c1952b10d11e31ca32f539)))
(br 136
(br 88
(k 7 17 0x2389395a2fc9d27a4745bc1ed154dc4546709da42b083289213a244a30912ba8c8545191c426c508910925243489d2d421c9b91214714949c9d23a574de9814e44e4a383896f274b0821c714ec5255313b1742aaa695a454274a1b0624a5e8328ce29d59)
(br 80
(k 7 20 0xd52b49291501b47b4eca683c8a19aa47915484224478479252b4db0db27c2da455490fa294aa92523e24c5ea4616a11e4841e53b08536cad306105730a18db2b4b08850bc16a4792126c484a70db13659c5a925143564224bd21c49c4d88b0a75646d9460a23545e8aca5225824ca490e1aa5394d2522f49d828c871c45d83c95a2152b0a30871e51d)
(k 8 26 0x2d6ac93949cbb8db15918e2864384ea0a47c40a562ea969612c64642a223e6dab29b85dd2b2a29f8ba89bab265496af224eb389291f24e5ad4709b1764dc828db23e2b236d2b4f44949396111227450d5d2aa4fc8f92d10e28c6d96b2c6c18a18b517118d1d0bb27a4dca3839a3a1849c89b0c65dc6d8a392b49d2112d0854f48e85ea72918a18b595127265cb68bb2ce93961159554bb94725a1468c89b9b64fc8f91d5a40f24e823c674a88673555d2c25a48e9370ca29c2e8812b4438bd1595544285855123e828ac84396a9e89b0bd08f2d51902087126eac9a92ea34e8f99d13a5845a9552464648e92d27a5285788fa0a3e829d393153b)))
(br 66
(k 1 0 0x0)
(br 144
(k 8 33 0x15d28a5f463a565246d90526e4d4a392914948c4ac5d12b24425653a7602e94e50ac214c5f93d1361022d25089389f14e47c9d18e4a420c732b41813542aab22563c87f0961b44889b1024f4518e20a128c89093a862848a8d51ec3541475a4af96b2b5432c2654468a514328c868a73322548f0d509b96228c1a4d525631d4318424c524a111a1e49b92b27a4a45387f2ec1aa51463957256244af88f94949c9a90550d251610413544493d044942a192d2520295472462d4a292511a478a1a4e50833b560cecb85a9760f6c186f0fe1424895a169112565470a12ec9e8872f29da2627647c9ba7206116914ea792716a2ec0ae6d8164d54ec5d83ca8a0c69289d96a1aa4689f2b4369421430da2eca14542b5630d511e9185a4564af95a29c3594248cbc9251764893d0891b62c4868c728c9c95e27644d19)
(k 6 28 0xfa9c81a44893a2769c95520a29cad23a2728a85d09214cb7867139434448a69394dc398c70da204a28b525a50c478d5))))))
(br 137
(br 141
(k 6 27 0x6d89d89081d5214ec5292912105736caf0fe5d8c516a13b1f4c113b12d570db20c36d6b05e8ee4d9650db4d45dd5f0db19c4384396618c19c43ace2ee2ae3b9751aa36cae8b508e19c3593516659d190b32aec38a3)
(br 109
(br 106
(k 7 31 0x16a0ce09914a599330b623442ac25ac458408a523c21ca12b2274a92e614c3292b0732b409095e1bca907210cba87516a53c969661343f88b0a92143889f0af2b43ca32242938142438692a4c505b1426082bd210d64ec3486513a5645096115a464570af11e3b8308c12fc2fc890b51662fcb111922a214508fa0af2d491)
(k 8 28 0x12904295e23c3896518a2525e91f25a9282cc5e9594943e97f0fe4d49688f2844682ecad1a29086896124244823d251dc5945290208a89d1ec4789f4945a8a111a4c85f9195f427c8f8b526a4549688d2ca62cbe91914d485271615dc494b112214225a2ae13a5489a9550d6a6853ca12ae0d5254a44a57d2ee4ec26a494a13449b0872ae4ec5095913a5dc8a9662ae4ec6897e2ec2c29092210e4688f96229a17d4845493a3e9820a3850893a8a5acaa8c505aa685527647cc39573045d8a50e6949772ca2345897f2ea4548e9195bc2522f44e88d1625148f93b304ab8912b25dd0d))
(br 145
(k 7 21 0x4b49d2ea5744954515a1cc9390d11223c6a94d14d09b4949a95f24e4f4a29bb3563545344b4c122a544305450c12ce5eab65ec26a939672b6b58969a229a8f92b2769485982a5470de6a85fa4e4b42b8870a3314688969829084d4be93d2da554c49630fa609512fe4fc4a4bf0968d514a2144fac2519272ca2f48f8b0aea1bd77)
(br 146
(k 6 32 0xb3ad65945443265cc5198928a5e88d23a2d652844b5610ec58ad17e2cc6286b4a4c784791611e5d921162252ab88aaca2ae1825093a07b13e2c56b13a2ecaf09f09f22cd50689763791f51cbd92b)
(br 81
(k 6 24 0x871151a25142b643a4210e2242a98f14a55c3b8bf4a456d1f17a0bd1a25844089d15b5ccba93f0d5484a190527a4387d26647cc107b1bd470bd13e3185295a26c3592b)
(k 8 36 0xce2fc2a43e98201529da8e2cc8a9452f658cd52b2224b9a420a115ea3850ad6948162b59152c623cd515e1ed351195945e8b08574b44a4549150852349b0b322a2f4968359aaaf859afe276305751474fc4652b21c2fc604c155c2849089498256813b2a43c97d21c9a915112a38ad50c2b65793f13f5d4a189b17ac38548b12525d8136514c123a2c48c8470fa47d3b3442429d8c617a1666a8d12324fca1ace05b314b291917e50ca88d117a265271332a253c10e57cbe89b1c6908af2ae5c456d3d2c25bc5e89910a4cc1aa1ed4d11662cae8b317e5845695714a2748f85995e94890a3a2ae828528d546456c2c2949272ea47cc145458416caf50c4a4bb04ea8668a8e11614f25247cc10fa2bc21cd151c484ad232c1826ab094d2c614cba93d2ae1369395d17617a428d151cb2890a3a4648f812930468a8e2cc5891d26c5295a4b5770774ac9f059a8e4ec5d83d9363446f))))))
(br 142
(br 72
(br 116
(k 7 29 0xa78ee1bc478134a927c3a98a49cc883b89f2bc5c47d1065642bc5d92a24e21ca327a0592e29c87d1065dc16d6913b21c4e4a2a6e0aa408bb12a0faac8a28da58cb112d2764349294315e2c49e95929c24c9b12d464468928bb23e528255395d4888ad93d48429440885232444b28952b429e549321525d49094225a46d17)
(br 136
(k 7 27 0x9e8409325549293739267ca19ad30658496831314ac92706d9025a88c9761aa2b4790c551c2cc408ad28c3142653d1aa2b45a856ad6638d685a9795c4464db2729d98517918a4dc5e44987d30a5a4b69371e4508a525a1a4ac9614844644f4d50e3544aa9611025d4928b52c42846d)
(br 80
(k 5 21 0x8d8ba564528bb13627c1084912a5a87b2d22b421cb30d531424ca31a247c42925)
(br 109
(k 5 17 0x8d93b2a4b787924e1dcac86293b1669c8af08f2ec568b523e46442875)
(k 8 37 0x29ca90d257c9f92314351c4f90e22e358b31464d450c9f99726e294a38b34b42944688f13eaba420a287b5e52116a54c349625bc5a5270a92b409316a45cd52a49b93f26a4b44782b44ecd50ea90a4654c4f8549464cc5a5272de21dbb0a78ad91b4f43d96d0e6152518b0ad21b5210d22b4d28b089b9aa9684f4d52ae2b4492de49c096ad26a90d2da908ad1649a9556b409628a5851b26e58ca7834b6e694c989d95a4d52109da36b49332ca2c29689f2a649cb78a367c0a348c8b8b50d22d623d3b0a51ec5e4ad26a9088dad25bc5a527166c18588f21172764343e85a8b21742c46912a276318e313b31c3787511a27c4ed231369088f0e21ec2d4ad09f2ccb292d4e4c882f25a962ba863ab222e1c6589332a627cbb0498c514a1aa589912c25d4568548921522c959484b78bb2d21e4a99395448f88524a0874e51909ca8e24c8d92323e4ec968c51624c84c89d94a4948f95722e27cd1)))))
(br 87
(br 116
(k 6 17 0x35423c499762345291125a2ae4a8610a93144285289f28450c4d8653325f49e9332721844388d16235494a4e18a8b899)
(br 104
(k 6 20 0x48c7925245c549321528d8518aa2723a88312a1cc1945193e26e308589b62845d824a508f621c8f0549b648c8b89f2b42a4a5)
(k 8 34 0x5249c95713617e9d8c0a365a41ad15146254928d50f64a42fcad05a93b17e1f4932b21ed190874b44f9172646d94517648411b12a454bb16129443a4216114a594869370fa4385922a234998bb15a15c3b89b12647caa8c252404392a308bb14e45c9989b1061f4ab9668c81269d9aa4f43544da462b4a9949232638a1ab2236428309320db06d8da21d611849195949429430862051484bf13e5489082148735453d2d0a94e4c88bf2922d4318750d22344f8a32226286d83b84695a0a914e124ac87d0fe1d45aa9e4346d9271591523b9aa1b64786d9461529189f4844284f92310e584a888528628d110a32522d5490db26c4c82ed294947194227217e10e2653b14a29c3f86b1063c88d12a1aa3689c8c210e5189f1391ec5242d5214542d49b06336c0d52d53946c46cbb24a0793544c95238cb1)))
(br 82
(k 8 33 0x691550b31a4d51364349e820879276234459731061ec30917136499520db13624c9b90d2d6949572144f49932229cba8499620b34a4ba8991c65089096a56428e9093b13e1ec638b110a45c4ca862fc8f847cb524288824293a22a4847c8515227cb585aa222225a4b113617e6da321524b49b8950fe2fc6d83d96250cac9492322d4bb05152910ea898d2d250c9197523e284888b14940b25895a0875c4b286724e2a44780f2f63145891f2c228410e1bc5193f2e62a47924e2848895f3925b4b1961484e912d2362c4d1)
(br 62
(k 7 26 0x9ba2a514af957166222369210b328428ca92761664ed1b1152428b8db08aa224988894e12a2a52d04c95246cc70b323c1234845397e55c2488f1462044a95523e184599aa15726a1d4408db13e1ecac9652fca486d16644496a3203b8bf2929096227c8898a17e1aa8c90a2424441843688f0ca2fc428f63148c9760c7265250549761525f89f0924642ec9523e24c349910da1e4428a49421628888d17517e908d5137264e9)
(br 67
(br 90
(k 7 30 0xa70ce2c52118e14c3a8650e29d9550a12cc5f9893326a89d93226c67d491491ac4a9591461662fc939391365bca794512a4343488d9421d52313d1aa2724c8492b21d48f0a78b321a4f45f9aa1c44a9b61325d45f88f0d24e4228db2144445087710a23c4c89b27c1626a89f11e13288a3223228517)
(k 8 32 0x2224f4909390718d518a2646124a5bc9c93728a154b306aa421d24084991e51ca885308ba42538498a34a44ec8d9170d64dc9c925246524429661462925981acb34dc929b6234104204e927c50d59094a3649caa95f28645ca3849aa22343d8992725645189f2466d4a49254f44d9520e620446c4121a4dc4793d0ca524468da0a4942264b31d2222428c61241669d9492de4e4b287f0f6264468490ca284309110d51e44d8e32c409328e56d210920bd3b10a26ca48992ea5949284ca226380c24f45187135492975222598b146409f50c8b929136598a129e3a491a2a22a4e4538751b627c4a94525a23cd10c09d24942888d1392325892109935456c599214443a46aa2a0629629d92d0e64984453b26c264929a21373a4db0d5254bf))
(k 7 22 0xa12c52108d91e4849187b1212c46d9524b48a8919462141629096a1325f855c5895924e5543d8ad14e4c9370a148454d150a136c968d10b12ec2d458abe495111110991252a49331c31cac93b17e5d4b492d222175444b51a226e588a321a2051900a99b2a41793b26613e5f88a9252924cc9d8bf2c44c93d15a234e9))))))
(br 147
(br 87
(br 116
(k 6 22 0x1ec4a89d0771f45f5210ce51427c570c209d27c91146176538508952c4448830a11624d8a290e2a64c8398db3542245291e1aa6288d)
(br 109
(k 7 17 0x13a1429b83d97a13233856d152729489c952222908b58b5a72274399933442644e962132bf8a3068a72a290d12117e254d513725228ca293b26a51c5ad4d09bab68f89b9aa41456d3d21a53c8baae0e6266272b5a6e28c6a90d28a48525)
(k 8 29 0x48cc186395920a4dca28a12a6a191f2c610e252434a793d07b355231212b254c5a89517e568a108734415c6314364c1ed7f2ae12116c9c8908f62f49b9592525ccabad608e8cab62861d8e30a8a52344a19194cc2244d83d937444b186312c1aa8c8b518a2549e8b113610c62c888996fc2648885316a2b8314d52a4264a711148c9989ca5226e27288ad611924414c99224354a1087087444d105e9622a45092d132344b295350c13a4844295b292137484a91ec9e9550bd4642a4bf12a2d4688a12b42f5574ec1eca18b10d128a484e184391e17a3d91909f434ab8489aa31c3143b56c7194610e17a4da4a087444a494526e4345492506a91114255c8f94928aa38ad946908b5a524cc8c8e310d54c4d8d605095a2145f89b444869451c64cc5488f08e29c68829a4a5d84e45f93a4b44a8a928a17e6893d09d484274b112111150c4c9aa242272b5a5243517)))
(br 82
(k 8 25 0x5a83e95231c9da32514aa88ca1a564a48b10d54848f8a10a93144acbd05092b17e9091750c5d82fd2113e2f4a895a143494494bd1626889093b4143544b4d148c31ca68a6a429486284e93e2a65a834a4216a485370b531c9689d8c717a1bca98ad3449489d89d2647182d43d962276969211c68b838c26d53524285290f62f46289125a5ad2344423e908a1a224dc3e88f15d2144494f1214f49290507b4a44a82890213e5888890e3144ec4295210a484ad09b284e9)
(br 72
(br 116
(k 7 22 0x9694f14515129ea992320a2c49e93e4ec4849b09f30a8c8a28ce20c304409462d643850c9f27251c8f88b27a4ec4394e1464c89e89697628c5691e23436c4ecb53542e659cbb31e5e4c094526626c9e9392fa28c8b94710e2c4468d523e48525)
(k 8 24 0x6d877053a869d83bad621c508aba6e2a4918c71c690890a4a24a8684fa5a13e5e817a68887246a88ad2764788508713e1ec8b8db18a2d4568b12642f44951711e56c21d2d12a28c50d230e3246dc8304bd4348f8609b6484484868db1362144a8a911e9d84f84397a2c46286d91714654caca1a26a4c87318e16c42a0a17a3769d91f1b64dc4c95a9c83452513236c2653b46428627c29c774843589d8b61e4aa93d09d92b2d28baae36c3d83591e1825196512b47c428990b54b45684398e147485253542d6a393b1762b2828b118a554cc917051a5651c6a9172ca1aa3156d2f2465390a888950c4fad20c521c8b8a111e28cb38e324651d750c51aa1ec7190548454c8ba4a15327d1f05d4aa8f2ac8b52722c4b29210c69b891851a864ec9b89b17696826cb117a0f65d88298a13a4185e8ce13e4591910e47c6a8a336d11))
(br 67
(br 113
(k 1 0 0x0)
(br 109
(k 8 24 0x284889372522344d47b10d075284ac87d2ce234b191127a4aca324a16a7485a86924a548749212226a8969111d2c185084853730486ad61524a45191111a1465083491662815d1120a1f49a94d18a222ad92330a53c9e98328e5146a9255942a47484d0f25644c8812525943487d4ec26c888548651024f49da525e82d5374644e45e92534409f444a393213a22227d6b27a4d48288522a4b49489b21a13627c4eb4e2344e4a93044ec27cc13542a42294d232344218d55fc3547b17a494bf)
(k 8 30 0x4e49e98345c222539212a269ca496f3362ca4f90525a60d432ee2f43d8a3088ad62f55904452b5ac5194917a1ed4d14526c4790d18e4dcad87492104847b2b631d6b0d6664ac9a9444a4890b36286a78639a24f48c89b28aa38b5a6a2929484151118e4a454919242314c182c4992325a89090d0bd31c484a392d20a4d92904d96288894b0607b1dc31ca9234c10b5284264e90b118a17e8c8479823a4888a135422213a9c93623c2d84b25a2149e92923260ca18951d23146a8d110c2c45a8c525a4642869584d1395542c53d11118c9a91935448460a1a18a3052911e53a7617e3021824e8e9524274b5143136638909433445d4345432f450cb10a4ab64ec749475142b6252b6a72514588b2a8628a74a7a13613a74a9e222302908a198e2f41ec8f14f3a49a9295ac2762f4c143523)))
(br 116
(k 6 26 0x514a69824845496f272a49732c65ac9d90527a16c5089d25a1cc214468751124f4388951522c4508370f216cb196b0ee4f88f12910a5ac2e93335e51c9d92127a4b4bb2222ae4a488a320be92899)
(br 109
(k 7 20 0x3989d2422041f41dd0d16a2a4359822b413a6094711113c2f9251022a4a1075276284569a21062143d93d0d61f4408892724149d92b24a344468752322b83b8aa93944456d2128e29a4e46b1211448a9191a21825188a95a284928992c4554204a11624648694d10a2d45483050d4e4bd)
(k 8 26 0x4f891a7217ea99052561291ed3b13b234b584f90a0c123c3e8d12f456427c7d12b2fc9188f2424151113913e5542c4aaade20a5d8b517e58c53815a5626eb3aae139414969492565ac9e93529a444589372429285d8b116a15c11a3d92b484a102a4a987d24a274b79491ecc12462d417a2a53905a594928a72465883d97e254ac9194342c42849e8f65ac868d60fa2924e4b10774848c90512a53c3d93d21a05d29234eaa97f08d5ac91a72564a792b1024542a63ea224a49692109f2849e98209caa64b450879304548732c64f48c8d115a9282f2868d14148513d24a2d47193224a2c46b14717629c359252fd170359322225e8aa8962849e88f2d6434a3)))))))
(br 87
(br 162
(br 116
(k 6 17 0x969251aa4889d8d524a50cb395f23655c2ed4748424d1f11f27c274a38a92c4266a395127e2b4a196112627cbb91f45425aa898a414274568d52a631529)
(br 72
(k 6 30 0xb1024d3b0f653c8ba422b4315231362cca91b627ca98a30ca2d4998a126a3445e8bb056a2e55c8f97311e28cb189f2b24cca992317a928314d54b41574ed214341e8850428bb15c2a47b13e354588a354434505)
(k 8 31 0x14f36c918a797e234ad8a34a4ae91f2764dca493d26a4348291516a224a19612722c44a49e9492861242c8690aa21c5f8c71263140d65fc8d87b3542286a98a1aa314790fa11a15c3b8792d624c4d8c511e1f45d2ae14f3554d0209b651c7189b62446c629bf50c15cad08d45c0f62b51b0ad2343484b0ee5d849a0a2fca906a9425a831d4f27a2fc5c5611765d446c91b1250ccc95916a5245694a272152498db13a2ec4689b2922845a9621aa5dc949234541b69c94605695291854a761b4259171b6056588bf18a44855c3c99130e4f49b97d2be534a392d22a224c78c545ca49592c69285d8b327d2112312d36c8a863c852c650c359374948291714e484508a90a90a219cca9832e257c5e87f20a5745d9150c65882b45197a4149f07d0792c4ac89f11e28c538ad14a4e8519432fc46c9d98e15b48c7193b21cd1)))
(br 157
(br 116
(k 7 23 0xa115a254489aa23c4e8a90284d514e4fc54a5a254990bf294a48bb95b2b21dcb2a1a4141a5111112c26285f89d222485290a91ec295530932ec2a49091a10d46cca8a527e614a6959286554a493d2ae444ae8bb2c44b46aa661622a51f)
(br 136
(k 7 22 0x53a5a10a22436cb517e10a688ae126918630bf0f23d84c9292365282445716a438450b51a46286d9424142845dd811269082d51b2c44a41e8731626a8b68b10d52448d12323256c4888f23e234908db15546c588489aa314829294e40f68f9232364b448839a4216a6d9370772ec584b10b126c45c891052148c8524990ee4dc418731362ec6a9211125f836c9915d2c4568bb3449d)
(br 130
(k 2 3 0x12656929)
(br 161
(k 6 27 0x1ccc716615c539230ea0c2489170fa2d45f84e8589529c8209426a8bb0590932a4ad0bf2242c4d148431c670299aa4349c9752b22b49a8a123c2354910a264b2953)
(br 104
(k 5 12 0x4647d25247c1e454cdb46c53d5915b2545286911b2c42945da420c746565)
(br 164
(k 4 10 0x1b68c8baaa22c4ae95927a4849b90d)
(br 80
(k 5 22 0xd5019c4396646d4f0ee26cb693712a5d43544a94a23c3c82a4d5314448ac96a0f68fa422c442899)
(k 8 31 0x4a41ec1ec569260f6438db272908bd17e5540ee9096256446458813a5348714e45c2b8b09b624c9b91b03d97f31c2b93723686863a3e5acab88f98a2c4a9054aba5acab94d0824649a8f29097517e1f4029d0d1a458a425489d18a5b4b896526a4a4968439b613a5f9751191f4aaa720952ba534c711e5acba93525a55c6d87927a2fc1eab26a815290a362f45f95922402a4b351d6129a4cc2b8932362ba638591843e91f2b22f44d47926415236c4e8bf0ea1b61d43d89317e4343c89d355192ea4d41621e4a54842369098a554bc8908fa1661649993d2ea4d4b2953302264948515642326a97526a564629554e414a54976a88528b12425a827246c5389c8fa5e44e8a927a4ca323142a86923e434568892140833543d8539261f42e9522d42a49ca321625d863a462aa568ba90a10e2b43489d11a54c868d536c91))))))))
(k 8 22 0x1623548d9814645686d8a3966434c19052be0f68b9792a227caa8c5584918a10549422d26d95922a4e45f8a88bf2b61dc4e9692a64c90527a13221cad95711746c0f646c5e9326d82c8f21b65093d21a4146111b1665188691294943056a2e56ca183d91548c5389b12a0c746c5390e2b61ec9185d0ce16c4d8bb2c42b4930569524489f11b0a136c538c713e50c8a9461b650cc18a32c6414ad89ca9a5649aaae24aa48ada3238d2109b0991ec24d1b15a55c8b86287b354464db0ad2ec4648520a4884e899a36236dd84e90a484b187314e2369b95b1235e42742c51b1f446ca111755c11b45c7b26a4b49195114611c53a861b656c870bd18114327d392b471826c7b31cd11190bf4b4a693d11b314464b120a22a315251425244954327e1322752909d4cc2444f8b126611c528932ece9)))
(br 82
(br 157
(k 8 34 0xdb0a74b412b11c2f89916a554930fa18e62c8f0a620ca383d9660b33543e88332e2644688fa8e1a4a99b61aa8b88b8de1065e88b916236ab89b2a431cd11762b4166908b518a344b104ca3236c464b15d43145a8bd1765083484290d464548d12fc1aa12c23ca726e235211321269693d09095229c56a5245cab82c4932fc5e8bb1a2ac81666a8b498e1525a86a8f229c2d4a109d2fc45cbb09e9aa468388a12b468a422244289950c8285e8aca5a0f62cd210994a45f85f8bd3442ba909620c21662fc8f93a1cc5e8a113c4ac399372422cc2646923e5a84b5292142cc24c438670de31c5399b1aa9686a91e47d190a9a5646c9b9292325da2203d93a4851114223c264851514644f4c71534a431cd128a434b28a95244641cca38a748429d1f16b4a42d423d774442a48f88daba5888daae4145946f15a2ca5dc3d9192ae51c5893328617c4d976314e9)
(k 8 32 0xd511a5ac3d95928e45d2116612328e55c4f8c5286969250db45cb489a0814b5732a6594a495247cb788517a12d1172ccab89f2a41c4851022ae4d8549122742468d98e2aeb588fa9a29c48c9294d32251c8b9591b62ccbd2929484297e0fa2365e94324247cd107928422e388db28e55c8f879102594349492a65bc5e8851425a85181452310e9091724427a4851b2ec2145e95a18a47ca38909425a4a496f1a258890a1a2ae2b5050930a7214484b510e24a9b9472ca314e9))
(k 8 25 0x46c4a48f0db344ba89d14e1525f8bb16a23423c5a8a710e2fccda4210e2d43a8bb13a2f4469212cc2444e8792422d4b106895a82846c5488f484949492842a50d12d12310e27a3da5229c3e97507d13a51453d054e44156b08f5349b91b22e2c41732365899b0f64a4bb96d11e2a5391292fc638a72b61394a4a68db4149b92343411a5556b2a61ecc994d2fe2844794726e3449595927aa481f48d89ca1a58846b364d45a92d1429085253910d15c9592d26e4f4508a7149344bb30410ac28750692d44e4d120a4ac4a49b92b6d41829e959272c08baa322240f6479192444dc3c96f0f64e444919242244829622422429585d90a4147d0851772d4598b12851105890d246444a70a29763b90511e0f248c1b88f2b6438a2a8e4cc4448c9b614e12643a5a12623ca29474842552901b9332c5530de0bf176bb8ea17715ca993228e3d83b8a7234e9))))))))
(br 130
(br 138
(br 107
(k 6 29 0x222194b12324e413a0ee4496128a29c338652c4b387513e204550b32b42749312e22c1ecbb09d15a308710ad1e43a49515e15a5e87310a23c948c7)
(br 137
(k 6 22 0x1a22b213621d452de2acb8834ac22664c99d0ee25cb29951476044bd5112f1466acbf96b0c21b4999451562543c9650d150d310fa2c44cca8a325e84a4ad2bc5051f)
(br 97
(k 7 20 0x888a314f24e1460aa558a74ac224a2a3e08d44427cbd1243a98217a256889271262bca491f0da1f43a8d20a344458844a4e214498af2921828f8f24cc4445e898a5247c3e8934bc8c8950b190a2c6978c12664ac49893a3e52449c5ea2211e17a448a712620c871212521569892a156588988ee6889f853a5e49c514b11272bc9988f12a7484689512b214c70989292a2608b19590caa42a19610594c4369512468894f2922bc8c8790ea24c9d)
(k 8 28 0x111305532c2604338db1160b152c559352d6604a792128a9588f08b28c52c772720c14bc4a51127223c639472f427297ace222748b1aa2132344215292421a4444891522c42f49b2822a625e4f83049b6744a5431564841a4b10a318e95a622562aa51ca198f2f54f0949462fc9097f0fa4ac549452c629c58843aca33854d3160450c588a197a5149797919e31cb395b05ea86a788f2a6b985592118e54c771431d423cbb0a897a4a5191552b474a4e15528e3a46390e465231292723a5331291d2a491f0a926205749c9a9232424cc329a22c45d93913a176214a88ab2824c54512323c8c8588b2893a8a4e8ad2225bc9f9352c22aca79d21d2264aa8ad13a1a4d49773025b4ac93131623c6da3e262484b311131caf))))
(br 147
(br 96
(br 97
(k 8 28 0x249212a219431c4ad532724ecc292155c4e448afa1212965d4c08ab2ba5bca995b2a24acaaa764c49a93a5142ec55a1a15321ab495125627470539146614ae9455944c4a0a263a44849ca5217f4ec94a460959122b417a8228c3c8a1a522749089d86958c29c419d28f8a98b49212a24c45cc8f2744387b1161763b8d109d26c2444e4890ee558a98ba1124e4850691214e442a1a0d222442a520a655c9797924658c3d88b25223c4298e13e0da26cab1164684489118e19cc0869106248248911e4274b188d2725182c8d1129484a093925628caa84190a56a221361112244284109a0e2219552625586509e15452c690e618426c6711f13e9588306909b244bb0988dabc8156a09122484f8bb4a40e24896308527c2448f2b41a42b53931c4aca98bb1e45197a0da4ac9997910615c328bb2aa5449884cc911752ac5392111a9c89d0f23a4b1)
(br 77
(k 8 28 0x21a928978429670691521b525112a996d0ce53c6d8ad27a56d5714752c2152b08f5542154101c8868d2594a39594e4ad92b30a1b4408a913936c44969132152a893d4ec4c5130ab9551dc42855a2e68836c3d90d15659ccd8d12b2224a993955d2906d8ab214978d6276918a284f8b1494438a31562b4408a90555333122acb49511510e45d9a910e5e46d8a34e50d08224a6885e50d2248984948925e2a541089957554a39394a44e44c4ab31c4c43592f48cbd09c9622ec5594f26227c9586b22e48d2108315125221a9c86e15a2c47906d67c132d482f2442654d0d621c4349d09d1764a46d87b15a4e4438b11a42d29898e21a55c510ab2524ed8504caae5f8288bf2b29085684893e4781352111e448448db2625644394616227c8b8db24628c568912824aca38ce888e9)
(br 72
(k 8 25 0x17a5a4989893324341a4a190a604d295d0f25142f4568a718e4ec564ab21aab8625454842b4518a717f276494a39122b2a29811624c42ad6912158d1f0771312ac27c7954458c282b486dab255855b325543c844aa62043485598e0bc50d0d08f4c511131222176868710894846388d4bc2f45585185e4c84ed0d2a21d4a39332461cc3d84393e58c4ed111b628c569531322c6478c703121a29ca793515a558558e21561ec674179124cc3585691e4343b8a3262264418b12f5390ad0889565392f0ad1ec3888d1b614e4385694614e448909310be4e4a88538ee2c4918db25e1ec388a31024f85d91123c9d06451f514e9)
(k 7 26 0x638a0939494868970d24c44949f13945c1dc9d08f2142746397e0da5044c94e14e4344192f17e50c4b853952908514348a71211b44ca764c47496228e28e0d2555432464f93925615663a2212b112264568b10872ad110ab2f4429352820db55d451554a4479730ab95b1cca2a5e5ac9184fa8e2b651c1314517e12a260c21a21d49888921a50c47a2229c458a8a8a5181255747ca9933))))
(br 116
(k 6 17 0x15214e4883149f14a5cca193d2ec5689c89c91e5044a98648c8f8a999e2c4948494b113927c9495506550c4453115a4ac4494f24647c9d1020b147d45)
(br 104
(k 7 25 0x8511923c528875a4518a098e514618b123e2f431c5d93b1862f42a48f0c72462828c9220db2448116206191e929472865e46dab22a6514588811dc05950cc587d2aa31c912ad511251566748c98123e535310c7042a862ed454a4888a0821cb3ab2644ad98b1254649894f14648cbc87d31c31d290ad254448a1a8a1b4494a90c74bc444bf0ab23258a42063a5e488ab2862fc9591f2222c499)
(br 88
(k 8 29 0x10d24226c5f92b2aa54c9294d012064148a504e491464a30ca1763c89c8925e42ec9c8a30521249094326a4944b89523e35c4f85917e4e83c94338220cc887109d4643b9952f247c5296d2b42325d8bf23e1565690215a2f257486a42272389351a40954e4ab5045e5450c097a21a8888125e1b4b291f24a24a4e8bb0d22fd3108c8bf29e4cc28d314e44ad450d24945696919c2ba4890d12131452895a8a2045f87922454810ebe9532564e9330da2b48f8a31ae26c2b8791222f499)
(br 68
(k 7 31 0x2b28886d2ea16cd898b3424bc9296526a4f4a08cf09a624cc8852325f49132254c948548ad2bc3a2504435751d1684308ad24a6f4ab9590f21a4999294e4bd0558e218651888a4a4bcc888f0b21a46b88895a4d4a687710a4a45f93a13e4e49912951448481)
(br 98
(k 6 20 0x5449908f2f42a9910a314a8684890d176309850d22fcbc8ab2522422f4a90bd57411e90a3e286408908f22bc4ad31)
(br 84
(k 7 25 0xbb15a434949452da45c3895b29e4ac5f91f4842b4db14a21c6796509b2f4408286504bd14e485291222428f9462864c85e9512422449e8992ca978605390439532ae10499a724bc52a825644e42ed2f5a428da12522743080ae5ea4a17a5d97d0ab31c2824888f4e49d85043697a27d2f12f68494aa208f5445690248418e082144bd14e36c5fa4a5781ec5383e90e6384f91e534559290d62fc4e8578c210a408c0b424c897a1a47d19)
(br 162
(k 1 0 0x0)
(br 148
(k 4 9 0x88a325545691f2862f440931)
(br 174
(k 7 33 0x294518a72de2ac5faa227406ba324e4b682933a14ab393b2aa11e8991f2565e921244868909061d43488d0831364e84c95e09f164148ab14a5d84e8c31761a4338bd1044643284d0521043889b31250c9c97d21a2748508f08f4e43888d1361224e90d08f2ec4284ea423c84bc9d0da2bca186708a45c6d88d28227c4288708c91e554b694130a1dc4d92b0820641785b0ce28cc319e484a71392fc4e5910bf302bca2214aa6895)
(br 95
(k 4 8 0x814449d9432722b45e89b)
(br 136
(br 82
(k 7 38 0x2a256ab209da3251c518c709959c1888cb0aa8843a2627cca9890e2634c099d23e435a508c8b2b484cbaa494de831ea393f6648690a1542a29293a504c89792aa4c4a68a8aea2c62748f94313e644389312aa534bc9021a49589b)
(br 64
(k 5 20 0x2f44e8bb30a4343389f46490943544265750fa4acaa85529a4c4bc869)
(br 186
(k 6 21 0x7913227ca389fa4a5b46b9672424bc4d979544b294d28208c93a31cb384d0521646dd550961a9232868ee264912469c820c3e8a71329c8bb3326448c8672ae5b4a59472ca534a0a566140e25e96d2142648d)
(k 8 28 0x2422ec618db13e1145f450c8685d8af09b2b45b09f21c0eca308ca1a1482f8874c49584d8af31c4bc6193b282634ad9132fa434aa8cf2864e5632444c5790ca5e88d09913e29c4799925628c0e8cf02230c08f0fc911644282c8992b4c897910d4c4a693a01c97a0841e8fa30c2995528604d2f53919e1d46392b09d26c5387715a2340f62649114e11a568569860643b8b25e44394d0ac95a28c4d941484ab10d232164a096d1192b43c94d30a644908c2123132214a097929acc8af0f215a909851a41672f4bf98527243456a3250c9085e8d72ce484c886927213a868490aa08d484868f2ac8674928695f48b96b2464bd8910d4c4485410518750821f42989b19e31d3915a2343489c8f26242286d5544356529a5e471))))
(k 6 23 0x5f4ad4e46d96f2b249420aa24c48f88513927c25e5e939342b49910bd28cba8c294e2ac4a8810639225294d)))))))))))))
(br 153
(br 116
(k 6 24 0x29e2caab88d12e564b49471320a91325794f122a992f1255bc274ad09d2944ed5d0db23c6784798a21a6192b10247ca288f9822ca5bd23)
(br 96
(k 8 28 0x19918e4948694109f07155c4b8892d23445894127a58c55c6da1a2aea692109d45c2ce4c4a69691555ad0d2e656ca093d4e42ae494a89412525550d54c4ed6518e4d84a5312824856d0ab91726d59016298a722aa86975046a625b49ead66a4cc95915231cb98892525049b51455c638a328a5fcba94d2424c49ca9e22e4e543099129282264a88c710a51c27cbd2721392e69da2e4d9232ca97889898aae9584853147c24a4a4ad24211c5751f09123e51848c4a4ad0f4468851dc55d1312351431c8f93a28a274909760894a50d1452c4c3)
(k 7 23 0xb280a94bd3925251c4e8814644bcd104f55732e7052f28e4355122e9d8a32b228e17a4bd510979525055721a5f4ba91744c17a4ec8f9232924e463a5e2768695922eae8569132c431d4d05d89111f2b46d92322e2c53b13e9082a28995ea185cc5e9490a547d2f2b24ac4e856a862c486917272a289282bcbd4e48f9214c412b4851f22648c2c54912f4a48689d12f12f485191124e4c3)))
(br 96
(k 7 20 0x8f8514a1a3e58c4bc8727e28ac98670c2a3e23c9290d1dc50d390772ec989862624d92315214d4941e4a3846a72989450599314e4c18c714e5fc3b8c32528685f53118a9585d9b621a548918a92ac30cb1a3e23e50d594ec0d251c4c52b15a1dd3b0a75cc2969db061fca2a9e09dac25f531332444a298f2e647d17)
(br 152
(k 5 16 0x272588a52760a33452f13a1c4ac8690b225e8c87322e2045d943)
(br 136
(k 8 30 0x5841021dcb10ca1cc5783b93a51c8f8bf4ec2c4ab08ba76544c69a72b6644399a93326249189f2e25e56d09b0cab18a48559ae6286b93b0a32ac678971022fc890d74ac2e82acb11121864e8e22766884ac9131c50c4e88111a314a493923c4ec3b8d725628c629612920a72446b99312e449391362fc5d84e95e45d59052c9d95f2b659c9f94311e51c498db2f633a55ab22ec910c2644a696122e13a4097907934491858a924e40a587a4e49130c5f97d15e204479125685b4ae94717e5644d8894ed29)
(k 8 25 0xa5981186294488731561dc478c72525695902ec3c96223cad28a1f44388b8d72445f8c5186434639292821622448c93911e56ca786b93a4a4868548e22c29288718e2fc628c34bd3b0a192318e434a08a510e2c45589f2a4af13b0c72522acad95719e4bcad1ae30d1f0c32242966181868f96231c4b94727ea292930221c919392ee2bc4d8770b149429291a9e36cac9460ab35c388cf23e1e45f8c50a92243985290231c94a5615a4ac2769286f2ee57418eaea5e2a44b8ab2525fc6d8672868f8978f629250d230c720c5349f13b51c2acb10af2fc23cbb0af45cd1)))))))
(br 134
(br 141
(br 116
(k 8 30 0x504af08709b4842bc5717f5445dc610d54cc38854853a964e43093f2c41846f23e9d9690a754c21c8f09b1d4514ab0894dc8b829cb11362a43886b0f21cc5585590a14a4786f0ea21cd71531ae2c4529465a8770578aa9629d94213b5dcaa87b11a5a4559412da889650fa6048e84d89faae48455d4f0f627629c50a5e2424e442a3a1364843b83b96263c3887b24423a5292e08f515371210a91c4589375049a88e921444504478a12d4bb05da8a2a4908a110a4d4c1)
(br 96
(k 8 29 0xbd09c94e5891326c409513069d96523e4189d85a9554e51104484ed391e42485910241b1a10ecd84e48b88516623c4e8a1146164831026a4cc9892d24c5710892345057f0c61bc918db1562220ee16624a314a287d2c44782908d21c3c8c74ecad8a31b69c852d3b544a09131132245051f089284249220bd1452c43b91f2d228c56d2f1b69c98529e4c489a4e13b14b2aa4dcb491118a8b97307749c6da722845385e952226a08989565d89392f043854cb105e4d84b0de1f42aa48a4e47d3908724e1e4a913136d3b1315a42c45549393112e5fcb388f13abc8b30b236c29c8930a53450a22282898d2059d974e53b29a2ec2ed2f11321c26ca907948c5e51f13b28521)
(br 136
(br 80
(k 4 10 0x1365a93f24250ca09611551a49d889)
(br 180
(k 6 22 0x8c84e8c52b616a559311c62bcb896d28652cafa72232529412264889baa25349084852f1b655cb08ab2a28e8cf)
(k 8 31 0x438f24d8af07929ca188e90236c8b8ab1765a89c9261744b88d0fa1212ec43975274449650f613a598bd0b5314b10db0aa24c3f8970d25046b88723a1e4908a711219c27621c449650aa4649d31c554b11191940891ec57a722945198a0b1314a59550aa57c978b314626c719710a3162684c08b3136104b89995b4a09b532a614b0879232294bd11927236cb516514a9881e4aa97a2e80a4208d4912194224db3322043896a25c5187d11d262629aa17a21c978690ce2bcd499918a2cc518ab44c9113b156594a095319e2ec6b81c5392ba164308cf1029783a9b614a909312262344649d23a1b43489308916a3c91e0d74e4579510c514a2254b09e36c5184888726e36cb685ea3252cab8d70fa1a45296549c2725aa6253428c5aa3a44c3c89d214262654b29621b6a89131123543a8c510a5d435d212e247589)))
(br 140
(k 7 27 0x25e4791f3025d4b28af126254a594f2a42d4d513949c6d8cf1662043a86b8a524435c9385494a33c6d97663414a3d8af0f24d48a89b24e21c5e84a92209b1a4b52c44e4528bd28c0a535c9d22a5049188719e224638bd2ee654908b50aa2444d9811aa23d710598ab0bd0772ac4488f2ea1e44d8a71466b89315e548938952ecb88db21416224cbb19e31c5e98126a454b49391aa2d531)
(br 107
(k 5 24 0x1f41dcab4843ca761d4408a50d4a464496b11a21ccc9892a64bc1ed572ca1a428d1f17a45cb4885)
(br 144
(k 8 30 0x7b05d5772ce9d93714e56caf8ad90e1225a8690fa26ca68714e4598a12c4ab86a8bb5a42ec81029e9d9573540f2ba8ba1f42a92531cb08b132a614154a50af5cc4756d0c71c44ecab9512e6a283c84383b88112a2f248a761aa5295f19e8e98a27215e6a96609c9268e8692d418a5785794a5d86a92513f2cc5794203daae9d8cf10e20ca6a265488e85d831457a7648ca68ee5843383b8cf44c0f49325e07b4749b0af2945145292220ca911d6349886523c4e433c498832a45792329a518cba3e0613143c8630a21f43497d3121d45389d2d636c978cf16a4484ed391121394ec6a88731231c678f65a43554d28248d71)
(k 8 30 0x93a724cc9a92359c4b8cf2ae274b88a71662045d8a294d2d255c93a5e25e9889d92f44c62889a3a3542463593b0f212629cd09512e248c8511d2546796a10aa588e8bd28c4e448848822e48a7298898aba4d44e5550fe26218a48869514ab8f63543683496a45444c939520f6448a52c410aa294d26a574518cf112474369890c2204548692aa5a48aaca10e12a3549124a4d4a691d2c244c5181ec54cbd4e41ed711371843688913a5885895d6644e4db0b1624354599521625d8ab0b545c2c2548a35548a9692bc8f82ec5c48524655424a8a176a6871a6a49410aa2981042594389532ae4dc4a9352aa28a488491aa4951d1311a43a89d22a54444942152574988af2de52cc08a31620f65d897a72624b491510a47541)))))))
(br 138
(k 8 22 0x1a43c85788f8af27c47d4911f5c4619621274652312122415e588f61aa14127d212a42464bd2123c2b24f8ea29623e978bd2d64c4d706b92f1861d4bb8cf28623d1f17a4c53914945c54cbb05e9392a45da52146aa8548d721425e418a92664a44a53112f1292f4bb22e186a489792949c17694949484186a0a3e13e14563c6da82142619230f25c4c497923e5248b98155460454d491565b49f9732b62828f9432529c88faca60826a5fa9e2666b91f11f30ca892125e3045948712f48ce9)
(br 144
(br 96
(k 8 23 0x2769386d89f444c689991127e535390c32ec2b6575272c2354910db2769b85fd2726eb6945262504a795f0b609b27229cad8a2a4e9d82d4c1ac650850afe09b514bb046a721ec4f8bb0b65a47489d9864882fe348a14ecc69892865a4ca89f149495310a114b1624945d85b26c3d89393e24ea4aae24e0a73062ec9b1129d84f96a194ca96d4452f2520872924a426a4e62971048a7227cb493f2c2534494c31aa53ca293126e634949712be504771732222441524f857d251a5410d54ec36cbb0730ee948b898689852c9c9435349b8a593924aa08639390de19c598a912e29d3b09f0aea764953949c94853a5e16308a449691d23545492961458c4892925e4e4c509f12232a3e29a30c989431aa444948a92c21dcb88c52264ec3e84d927079444a194126253c5094524523)
(br 116
(k 8 25 0x2f24cc6785297e5453b09327633d4504da7654849957145294bb12f10e29d431332ae5dc30c612fe5a44697313e50ca58a715c354508c34741844ecc30bf0aeab95e10e9f81269794a4b9110bb1dc12e9784b8bf24c2d8a12221dc54a6e1864dca297314255c29c7715225c67a3e2ac16a9b8a930e59c4a877156185230a726e5144687b1562ec4b857a3e4e88f813cb5294519292821ec408872ae2a45785493e4742d451a8a266ba9230734449287d0ee24cd7)
(br 136
(br 98
(k 7 29 0x14ac2a4e5055912e097224ad9432c4a68bb272544a5852cc314b26e5c4d495f2f255cad91311e2845a8bb14e2cd3b19e11297858a9a5442e2448b536d970a09121aa2cc518ab26e695390d755cb48a113952ca187f176112c184ecc31dc5d55129a26e186938d72261aeb48550b31cc224a547d7324625eb08810891022d4368555245f929)
(k 8 27 0x3d88f13e2cc618650d224e389132d223a1e43282927e2cc49d3928629c21c418bb05229c499371dc44d8307923ca89692d45cc5d94a24a295a913b12eb081dd2709b4ec898c306a91d11e4d87b24a634691561366783d9662c616a20ac25084f8348678f28e9711ae61432a460cb9429283c94a2c8508d50712d4329020c32d4348a111315e3c8d714a14a2c88129a5251f0bb4a418e0a50c43b89309a1f45786d14e618559b617414a50d632725044994611e36cb094127224d690a51ec48ca12442451305288730cd711a1564f8cf2245f85f96118648c4e8ae94b12e504c48b33540b549cd552457c9f0ba1134ec5398734e4fc9b9432ce584a891f3061a4b195f4941854d09b28c306348592ea534af8b535c14a6b9120fa35c438499360d24f92305aab28e834986584194891663889d8d50ce1342c8772926a42e88d0fa5b4a194d0ca63452cbf0f629a4ed1f4e42cc354b52acb1))
(br 93
(k 4 10 0x16a28211a97943266549392522548c865)
(br 71
(k 7 20 0x15e19e2244f96a20c4bc9d88d1421a44984494a1f424cd70978c24d9190d70b51dc34a4623a19c6b95e06aa3a3d8ce8b629c358931335a441826c5aa5e48cbf93912a2bc3b9ae47cc703d12527c21d390ce55c8f8ab14a6795223a23a4bd270895c45194d1066185a8fe19426c5288d15616c519131062bcb3)
(br 81
(k 7 22 0x5a49789b4745284daae5045591f09b44c47c9f0db22444d710ee1369c8509862525249398f3061ec9c89b35c0ee5cc3d84498636d1f1421d54b1391064a48e9131271e4af0588d724e2bc898c30ea62826c43a5e548b32441492851d2965c4bc9290ea15e4f89148c4cc6d89798648d19)
(k 8 28 0x1224ec558af2865cc29c4985b2762ac3f1311fc3888b22614cb507706da4e2bd4f0a948c1053b01b14c1a8b092f13c98850a266283b8a74e43287d0a927629a9393315e4c4898390791d42d5390fa294468950f64a4c693623a49c9181dc4b88709e19ca58350674e53b26c3888d14e0f65798e09f44ca593f26e5cc28254a7626e9183da921941ec6d0fa2343a8492725981a49113e618bf0694644ec24c3593311a1bc4ecc713e5491319e1dc4cd3117e25e61853a322bc83049a7227c3e86518627293a3e02f6b0a5e48d4926e5d4a09792665a51d0fa26c3151319e47c988c317e464810a115e2445f8511274bc41897a720c64e51d1492cc49d1f08ea5e4e449c910fa2bc9184d9520ce4bd1f16624e4e47b2269d8bc89b24e106544bf2262bcad93712f57c5086b0f62721374ed2f22662850a9625e5989793e4385982bcc5254388a10fa559622762ae8983cac64749894127246571)))))))
(br 153
(br 116
(k 7 23 0x12915e6549a94b282534aa8a125e27230ca588d1462a42ec6195e544a68ce61c8e8abad213aae8b19494dc2bcc294917e4bcc395313a5846191d51459c2353b29a48c948b0a3a2754f0952ba51455d390b12bc418ee0bb474534bf25c4ec214ae9290fe4e4c30b147c549952d216a5185aa9216a3a9571021dc4b88d1266b86d92330447517)
(br 96
(k 8 35 0x5a86d97a1225cc5f9372c44e9291469c89486d97a5d897afe1172f47d129544604a12ca47c4e44a45893627c4a4a32a25942eca124a618afae2272b084d826a5c4d094d0fa2145fa2e4bc5d89785a2d6448792a63542fc7b08d5f44793631c949250349621f42c8c727402d2c49b252274b094f18e6181065883b97a5cc4696d29e59c5d8c326ca68c7252a595f12747d391429d82fa9c9622fc3b8852fe5c45d8a12be1b64dc911464a4a593b24a9888fa821862aa94a460428f22ec9793e224b1834a820635049123e2c45e89395530c9d87d44c24e5e8494bd4a4628d52ca284408b49291125fc358bf27254d4123e09da7215cb292513a9396322e514409415249184d962234a9)
(k 8 28 0x5745e96916629415d4ec8e952638428bd2924086b89da728c8bf0a914a6287924e2846184ed19122504b5013cd712eb08a12752f2e26044655112f157544b19751222846d9711864ec449272729285a8c324a58828d2f47c0a52a52950c36c6b9692be4749491924a48d3122e2764e4579512ba22446433c9b0ea5552722615ea088992222e16252a6213648c9323e15e27c4294911223c9b92712e33c6291d2a25081e53b2966388e89398e44c628a52622fc449714a44647d1866a863897a4e25c9b8d727245d45)))
(br 136
(br 80
(k 6 15 0x62982354ae82488914642875151564528628b48ee1d4428a50852ec9123a10e22e4f84c49195165c9f93b1dc0e2ac87222458caa91d5cc2c44d9762fec296a18a948e3)
(br 107
(k 6 16 0x2722762724887d11a5884f87b17a3c85d0790ba478588da31c408a8ad248c3064494d28c2945190a27e4bd13)
(br 96
(k 8 22 0x348638f22625543c94d27c2d24c54b15650c9d9222d2cc84f844ac6ba8bf94d5744944faa2262c48b7821c3b89b5a49f052064de834b52224169991a958c27d312a21f5491750f2154c889d332624ae869087524988bf0bf20c2f4c71642441e44c491494bb0b4aaa176aea520b52a22facb93754c3553b12f5545545892f26e6446ab520912d458aea1aa3e86d93b30c65ca31532d22ed730ab0792d4850b9a764384398a2ae5f8aba860ab21cc74e44a4448d4ad255585)
(br 180
(k 7 23 0x5d89b88719e19ca19495444f8ac96a16a8e8488fa2ba5184dd5158c5f8c51121220a31c64dcc59670ba36cad95d14e2344e8ab245530d250c5fa7211245c4089f2ca52c6295132a60c638790b26448c9252925545f8cf252474d5)
(br 206
(k 8 30 0x8715633c5187b09c81d4892463157529650cc28e32442c9192925e82d49c922714b68bd0f6154652621222acc2949474ca88d2ca1862d49d1594943146391d09128c5a94a0914e45d09c98a2625a95d14e146618cf24a59428ca517e2ec468ce2723485447506260424855332184518792ba12f2d4c886d8a313eba95d2b29c8970a8a32474a50b54c44684789b09e36c8b99512e1dc4f8cf2742944e4b531c948aca4a0bb1125d49118ab294d1c4544d50c31763683549113a3142e8693226249494d29222481)
(k 8 35 0x23a5b4988a51e45384390625c5e8c51861844e4690fa2ac4684f93a588590ea1745d809f26c50d3923e224b513a2ec4b9621643a827cb509628c6295520c2747d1c41aa588f61862f42c8791c62248c91d2621562f43b88713e5a85293912e328a8aca1554e4a30892c45382ca4a04ec895f44597f22648ca59432aa1c49898513e5a91d3541624ec57a724745d8a514e28cca8a1a2e60cb292530a4c45a98a488558448ea594928a723a314528449aa2fcc7119119354aa8a89462a2a69652624a4449021aa2d42451d0fa4bc122a893a186928b1a62534949490d2234448a893e0b51945e8751762353909f2042d4a88a310225c538ab11a294c51795548f012c8f95110e6dc7195b4e49130a50cb6991246122b9983059d7554454d852fa1b4638d52ae5b5191395743e8a894a175244a322616aa585b5391941229c8d20c54e5311195949294d2525243c89c93a2fc85))))))
(br 107
(k 3 4 0x2324bc94885)
(br 170
(k 7 24 0x47cab9430488db1dc54d4f25212f4ec5598b24a354588a32ea1dc4a8db2ae6c40f69d96312a28d9126c5fa720b14ec4794523a44ca592324a1825e8cf0b6a896505a4ad8860a45587724652c9d89cb6e0eeb69950690c426c55c7717e5944b23e6088123a295492b22bc2bca1)
(k 8 24 0x8e8162ba94d26e8caa21d49a8833022325440792c51935438a720a32456911d25e4088ea8616220c5349ba7217a979694c419e2ac618bd4642a28c8af28c3a88313e4c48f02c539464890b1284284bb0bb2724d52908ca7211e978a92742842c52f29620454891176a28b4848b024c49b8a12a29285752f14f17e26c8bad25349489494950c24451494a5e45c5155314f2f4791636a41e448aa22929b8a9112136b991f2760ae5a45394d12f5f454d6f17e276a28c715628c2d2b789f1562ec489b632e136b990e1574ec9a8c72ce36d5114f4a454c514b69810f24a443a76534a796756c26a9da3e17554d3708728a45d434e458c6d8a91864bcc797323e2ed1304bc4da922a44489127ca193b48cc1))))))))
(br 96
(k 1 0 0x0)
(br 136
(br 138
(k 7 22 0xaa92d0d249c2a87d2da52c4092923a4c4242a596b0ad4ac5888e95658c928aca3e5a44ad2d0ab2d449c8f1274c4c31532649188e97e04d96a52d2723e4e8524d72a68b91b1212365a4a395b17e50c5697b0fe2d4559612be474bb)
(br 144
(k 7 27 0x12914146c638b327e25c48cd71769e85aa8645c97830c5da769b8528d74ac14a30ce95b430c528af17646c8b92f23e25c9d1430a54dcbe8ab17e31cada4e5642851305fa4e584618af14235c49ca51562cc56a4a09f2fcb106194a48cb492d25e49ca39412a2564898b14742fcd50ab0ea2cc4785894624c468a10e62ec4f8b08974742c4490614f4ac98a0535291aeca9632c223c559752943e96d23a4954907518a9c8d1)
(br 137
(k 4 9 0x1764e85d9172944f8ab1a22fc6293d)
(br 107
(k 6 24 0x26e0da54c9f0f621c468931462942d45287926e5acbd95b0f616c3f96123c4dc468992a29f84795e08a1b51b13d0b54b49b94921403a5a92216426e9396223630cab12e5c494881)
(br 141
(k 7 27 0x1d29b9311b628c4ecba8871362629b88352c4c55b16554c9784ea7e6143a94125210ea18b2a721222bcc51aa0579a51325e8a138cb09852e6344bc871166051a5a23cae9c6529431aa49c4eaaa26e594ad13b2d433d4d23e27249c688c529a2ac568c72ba26c5aa562765442d4a515d2c44d85dada1fc678a33322053d0509d25451d)
(br 143
(k 3 3 0x12b13b23d5d)
(br 159
(k 5 17 0x122125544579851b452895aba4a4b08ab10218a8e92327a5c4a4931)
(br 90
(k 6 20 0x96937186034ade9393b5744dd49127244464a52ca2325793d06d48c5751730a186b084d84293230ca387915923c5389115d2c4554a512758c9e94926ea984b5531192564ea96664b88ab)
(br 97
(k 5 18 0x9b85092b16f23cb0862a6e2ad2d0b2574164a52ca234568b10f25c4a4955)
(br 174
(k 7 21 0xa524631cad8bb17e224688db14228c978990bd15633c5d8e91b6176588968da27ca487915a15e9c85297e0c7274a38912824b45eaea13aaaa4e1751622e659c4f941294aa8ad2b6284a4a4e4a4bd93d2464e43aaa2052a4e718af0ea654c59412fa4a4aa96122e5d4a493b27a31a91a9624e6a92b)
(br 180
(k 7 32 0xbd50d27176969252ea5644c8bf1625ecb889f22e554b68578509762b4588bf08a2ac409d20e94b51d11214a474da96524a1f4579590e917a1746d9252443486115a2c4448d11aa8c9610a526e30a74a825344b4b289f29a1b4929172c24dc568d52aa344b893a2ca27d4b0a50ad11e174448c52ca488550d21f449d2f282354a69612aa4944d98123a52d570bb5242453911d0fa50cac8bf13e2b45898517a284928d1112534aa8f24a449d31)
(k 8 29 0x1670b328c25a5b4b093d314678a30c52c4de96515a4744492f13b1462ec2e89f1625549e97a2cc9105f8db2ce50caa89918a9695e12f1763152d1a22b4589811364745f8b355cbd8214a10e91b452a6223a3f893897922314b59552626385e89b15e1c60e3494ba8ad162504912ca31c988d52fa5b4a69292aa5252752c49cb28d527a55458a722720c72942cca115e17a688691124a49c85ea4e3546789918a5dc6d92f23a2fd2d0915b44b4a312d58d230489d22fc3f8c71a233ca68749361769c8870bb1d2578ab12514658896aaa2b45993a09e966564748bb29a4e4b09290bd3444489d19e4bc938db09d2fc49cd51323152d15a2c4314af2968b8b68c730a2f4268ad08a1943697d37a1744f87510a18e9c94d2aa49479))))))))))))
(br 138
(k 1 0 0x0)
(br 143
(k 1 0 0x0)
(br 139
(k 8 33 0x912ca55c265551764b5310792be5551d12f2545e4b798111d514b3aea23a92a36524a384ca5654cb1853ca68969760992d53128610e3142c4b525e0b5122c68b58ce315b712e5153903ea8a21c5285b4951b28e1733222e2968cf46c3c9612d648c9b91925660ca39532925156f08d94aab9634ec2ec2a45d96217a4294311612e628cf15609526c8c96a12a2d4a749c294939432723145e8d12c22c498a7a1664c4136989750b54649b92b2ae46c5294317522c4e9322724f893a7a2364b8bb4cc2ae4889b4844e45a88b2fcac8a28999328985f8b793e2a44ec992ca13129d5711a1bca487b09f2149e8950a721c4b45f94a1f46285292e142484ab13d0a94ec4e8a52ccd51d235c578ad)
(br 156
(k 1 0 0x0)
(br 142
(k 6 27 0x4bc4b44b45a9852da1e4b090a604ac8690ee344a78d515a8c929048a26b294113b51444caf29224c4bca114f484ab8a9)
(k 8 30 0x5584945d9212ea9394d12f31c5591e354c59671622cc9b8a4a461769889f2e216a9584f8bb09f1764d82d4ba86913e5148f2f40f6478630ae57c9d9251cc4947d0938e66284f8bd21c176ab9230fe21ca509d91e9f89707d24a558bf1628982b62acd52c22d4a893f2ae5acaf8852668989f1761aa918a3a5a5544995e1563145f93727e1d44892308715b51cb594b27e1d4ba94913e2cc9a89314253c545312aa4a52f11349449d2b26412e9988c85a89125256cd38672ea1d4bd12f55c958d549c44c770bd16a508969562bc2d44d8a110e33d21126518e92862b41655453b0a30ae1dc4d8970bb31431a2609d952aa8bb57c3a8b50aa89744ccf0bb10e49d2d0a8a269592312b24c74898855d3b44d21113012a44d650d253d192624b4a19612ba9d9411aa2349e9450f636c5595f2a64d4aa922578ad46c618d7))))))))))))),
(br 132
(br 96
(br 115
(k 1 0 0x0)
(br 97
(k 8 34 0x5e48f8bd2e258c4394d2aa205751d45390d2220468872aaba8ea9584b04a0d41e8450752e42bc8f90d22242c8f0671122bd6515526c112538b20c60d2aa93a2ca64811a9089e21c859950c224e4489b13a0ce5192f2561148895a2ea2ac224a706a094228c913a12c4d8444675952d11f15a2744784b19226cb291121a1158513b15624e2a90b2224349092209789b1ac3b8ad08e4785b15607521a47c348771ac8913917c5ad2b10215a4c45984e9312d64ad210912ac4d90e13115a9789203a91e16c9d0b241c2584f13726d6705993a2b43304e48f1ac3996b08213c5686920e5cc238ab2bc26c5d2d466c978c5a5625e83953147524859310518d64acad89b166998a3a6e8a8b09311315548f8274b92de0c4538594ac23cb88312b45758514129a9084d9922f41ec2bd3b0ea45485856a562764d8bf81faae28cab04747c4ac2ac752be59c439272765cd6b24505)
(br 85
(br 170
(k 7 26 0x12714713d5acaca824344ad1529a10eaf83ab364c49682d657ca3504a690d47c4f4ac91b262444c192d10d0958916b095ac2a394d25a46c9d8ad5dc5656511b23e1069e8ad54c13d5051f07551c599652a660c4b8660871d56f1491464e8af9070824ec368af16626c450a491a6284889918a538938a0a22454bf0bf10e3248692d08a1642bc188ea454570a08571229e96a2de53ca38b795328e55cbb89ea7647d2711f454b08b792b4dd05)
(k 8 30 0xa983f14657c2b94f0a351c28d0b20a5848d85f885a564348d93d0a6a3e54c839433265f43152721a46c4ad0b2764f42114d1541f4a38c9a864c48f91b4545a842d2b28e8283a9430fab185a9570f646c9b08f90b414c907314656b022b215e3a89116a28e2b845057154444c512b4545353112b23e8283e92b272444bf5ac2824c4ae94327a25c579222da3ea4204892150cac89912e5a88d0f61dca785d136674c5890a625d43e90d0733141ac49d4728c2451514f26282851a0e106454bf098a0a6482d43aa8656883a6e318938939474c49583e946216a1832a1a4b45a93712146c87))
(br 133
(k 7 29 0xea57c489414aca694328e28e26cb38b6132449464ec17c4d8472e49b84d97e0964784d93a0ce538b50912cc28c3d86612b1d49d87b14e30229c7316a224488de2be25c5704d86e1369591b122438a38b21152349e882a3e4ac4ed4322246c242468ca23ec294d16a568469311222b5630c0a0a6489e9490b89225249e9461644148a95a32463)
(br 151
(k 7 28 0x4c89d03e8bd1ec0fab591f264a30d22a428cad2c62d44acbf02a4a79275ac1ec5488947ce18971224182f08615c50c3195a2d4b1856a362fc9d85a8d660c4e90e25621cb90a713a2a4c905191b0fa9c89930a31428d6508e0b65a9070ee2248f07b14e18c5e8c91cc3069d8998b5a9e14e9d91b1ec5f88711b47c4ec6b11b58cb30ad21a0f647898a8e29c4c92b16a3249b)
(k 8 37 0x20c28c3a88923e1ac4b8a921a46c8708708894d27650c3e89b26e1545687521c2597f2aea38a718a2d43989d91b2cd5510d2fc12e4690218315551c87324444bf92d2c25345a9650964cca091521a41caf91b1465e84b8828975540b24206620a9d8b0aaa69c8fb2e20a2ee0fd5508413b51c8312e62ccd98f20e55cad90d26e4cc8f91508346c1f87324227a4ccb308357c5191e121414968c919b4dc4d15b09ca0a25aa788918a2d486821c828bf49d650b2ace48462a369d873146454c58c61362e61369b90e57c2389717e228cd973047ca19112c24c499a8e484268f62f48d89716a29c8390611c1064dabe2825f8ae17a25c14611f234909052224545a90612120cba91116a95a8e10647c50ca32564c98313b15c4b95b0971ac70d1b0958af14641828c9591f20c478f616a8d8450665e84548f8d228c8d99b57c8712b2425fad61662560d2418890d646c870871cc318de11141553))))))
(br 131
(br 151
(k 8 25 0x16925a54ca68812925f450c2a4bb5045c8c514a28c2ed8b49c3983d93d5ec4e49b12730ca28932c2102152a88b528a1766489d91a2942047506f30c126b08c915a264c18499361bd5f064922678a28c51922946147458447453c932a49b85d93a0f64d89515160c5a82a5512b42c25d97a2c2448388ad2be20c679392a22244dc9b50409e3d95d265151610d6614b69872b24549e94913d2449b95d2e6504a1a56256122b189da3a2b41ac244c52865d85d91e1765442b8810d21cc5f88f112bd85d93b30c16c9d99e1261ec4ed3959c2f46184892628c6786b112318498bb17e2e648ad60932ec5f8b518a2045e84ea721ac3492b08f2444b8950e62b423c6f57c58c958ad18a4c85684896a2f4399061761acb38c326d11)
(br 103
(k 7 17 0xc525618f5049594d272314a32d612b28d3328a4ec49d0d22a29e4e51b0ab1554ec8d8b39536bc5d94f2722ae958939062568888e98a31e256cd9392a60de8d84c956be85853b4b42cabc8c52d6204a6b0e12b4455f18f4cd3d)
(br 97
(k 7 22 0xab35e4ac4e82b51d324be8aab0e5cc5049d89d15662cbc96128a5249e9875643255f1595344745853b4b42aaa0a6e0b792a4f49107b4744f4ad2ca2722a2aaa5623abaa222220d69394627626ca298726e4acb90a8a9a9982452743428d15)
(br 85
(k 7 23 0x910548715045391b18a584555111ec4488893220450d2d056483554ab91113b4ac969370de176c78892722fea9a7a2ea2724dc9592d2765498310258577095a7a2248dabe14512a5e53d2de12a4495a122868555412568a83589912a8e85349923a2b4bf12b2a62bea189d29a2649382f28c2820218f6baa764e43595f13b4ac1c59105047b5d58321a2649507d1944e89114121a4dc555532e25e4b095f0d612a8e94d56449d2d0bf2b4c9)
(k 8 29 0x4e4c19372665342e4448419922bc4e89914a27a4d8ada6e0fc378ab95513210618446c81112294952e2544225370c91ac56c5106b244314970bb1c42049b94d2925149c9711e41ad7d24c26c132324df94f0f28e9a707e5dc931554dd8307b2825450d037aaa9984888117a19c389373222649ea5a1414f41393707e12637a561411224f4a68990d60fc37a4eaca76081474bf22a06b0be9630b54acd3a7a2749c83097e2a62e47116723c9309318c26e489762aa4b4318af17e1bca0ab213693a768882644d94f2564b51d2ea2a63898313a23a5f832448a769c896a6e17e86852a36454ac94d57c2bc25873266534a3)))))
(br 136
(br 92
(br 130
(k 7 18 0x69c931869895d0c30b64c443a56186c3895ae653c24e5d99e2fc2b55f1c71464ac3897f16611eb1848b6212e1e848b0a146248ae94a2764ac990912b426c9584512e4dcb998d12b66c939152741764997e978584939152aa4ed9b26219c9e94f10e4ad47)
(k 8 24 0x7526e5d4b691511a24c2951d137554ab843a3654450d3915a262a4843a9eb3831498a1650d2b0b5146618369990b2146c282ca560b2a18a191a35a4acc292626e55caf88a14758d4911d30aa8895a722aaae8a38a52f44ec4ed552e68d89682da864ac9da629e851a4e23a09924c8ea760e24d8a315a49c3397e10e2564b87915a5cc4acbb22a4b49894724e14a6199e2c6524528650512d457d5d059a9e9685da860b211c9104b97616d410974c42c69ea6e07516d470d49671d4ae96530a2bec98912fab985d8b527657c5e937262114328afaca9c8c58b52e64dc3da560a3524264310b2154968911472f43698a2ba568528b50b20ad294bb0ce4742a97e1322f44e49314f51ccd85fafe216a18ad1370d66189c8c35ac2649894629e6151d13915d4c52b4552f))
(br 76
(br 133
(k 7 18 0x23a2d53d2d215a9b95904a8ea24c5e8674b42546d13a3823c896a2a5241d531044a6e978598b517a1bc568ab0f23149114325e4dc9697e1225544f4a4a3a5180f4ab16a294518910a52b428c4b0a317c1e58304b1265f84990e2c24d8a1a5e4c52b)
(k 8 21 0x23a23a5a8498ae16454cbd1221264bc26ca526e95849897a565ac478590ce2d846c9114e6284993718a3d86294322a4b44893129a4dcaa9275bc2bd4704bc0b697a8e439531221c4448732d46287b20c4682543d88724c4dca509b8f62d436a8e0d22d89d94e16a4d96610e2364ed2f05b2fc958792a62249d09b2565ac2f92728618c4385914e1ec26c8311a2bca38fe00d9064dc5990e0f69788908329c1ed1b16f60c5f8978fe568628bf09d29c5e85b23a26ca309509314e2caab9370c61ec3f8e625cb58a38950fe5284a8da27429c4d9370f62b45a91523650c9691d2442748e94614a5f83d85f93a579561262f4628ad11d20c2b45b0be08f4bc448ad21c2b47b11b0f6314528438de16cb3052a5e57c938e616625c4e87317a2945705d2accf))
(br 68
(k 8 41 0x11d28cab17a4bc1e8530d21542687910e18a2bc2444906b0ca21c3f85508a134348771020c4498f61843c82f066234378578790f4244498af2924bc9b92b0f22c855b160bd24d6709314cb194a0aa21c5d11d25616c670931371acb09633164e49598625c5f85594e0791ec5f8c315e238558498a30d2488c329a25c9c84717e388db8bcaea8a85e8a326c0951acab2d414728c2c9150aa18c4891b2ac5a89712629c4d9062ce256359370f233c1eca509b2d49d0bd1491371d4b50a52448a83393a25c174a70a528c2d45e98a0c514a1844087124c9b89d2e61645ea8647806e5592a51c578cf10e2f4618b387623c8a8618834bc23aa18a30761e4a50a52fcad)
(br 86
(k 7 20 0xb309094f414165550ec5a82392a336528b3ade0b320c9baf224e5782d43b2de2951d0a357c4844ac9088714646d3d0ca4e45a8bd22a3162cd052ac12a484858a32a249c3f8732ac3486311a21c28c23a9e87f2aca516745427a9d96aa180b2afb3620c9708331625eaf91d16a33caa89e94a47823d2f28e474959430f24149e9211052429d8950b329467)
(k 8 30 0x14a2561b42084f2ac268690ce316378790c602b62c8f0a61562e83690e16a4b8478ee0da539a10b34743365584110e1cc3c85d20a59c3192f0a62043b8cf0ceaf85295e23430cbd0bd12a2ac9b03124c25c528770de13c484bb03a1b44a8b514e2bc5e98a12627a558c510214c5e8af14e26c4a9060a52cc858cf0f22ec2cc9312a1372f4389560f24184183934212a978792ce2944786915e1b49093a087124528ee22a1568287514a314630aea9e11c2e93910e1b44192e17a2cc9b1ec4f425d4f0c52943146f17a42c2f54706299e4185d93149c53c8d8af57c4d8414679213142393d13649ca084a9862825e8874ac314314b894a2bc478b317a21c41a8623a216af88ea8e49c2952120a12a3289085221c4f4418e20bb50c9898320a1d4328cf1264754f2aca3)))))
(br 141
(br 81
(k 8 28 0x53c21cad94f31e31ea9a8219ebf96114112a3144e8bd2e247c4d95355c5d57709157c868a8a862e433c9922a13d53c8fa8a2824f54d02a4cf0e20cc5694529aba8650921e43a8af1262445d48918a2745ca72172988a78548bd14e488ad3060a8b52a79765344486b07d0dc4aca515f17a5c8c3af22a29e8b98c549c4782f49129a2950d13619e2b49e8b321c35243a3e2562a2628930931323e94110e0cc5984391e4342451f112c881793149132abe85ea2a6bc4a88114a5145c94d2ae505314bc244528a0a8a18a4acb88ab53c4acb0a3a11aad897a1a322be8ada9a18a9e943262908578a794d17a1264c8499720de1784b84b18c448ad13647d2f10e50caaace171504aa897a6215767caaa7a27a4d897aee858e7)
(br 61
(br 151
(k 7 24 0x2ed4114a2f645551167322454b9aba2a2bf8a7ac266cca9831735ac9393b2ae54c4dc9c93b1ce5fc67a8a0bb5d4a78795344dcc884dd5153c529690bb66c2ed2710e5053d0cf306174a6961336225210b314e29e33cbb17f4f45e84b93639c52a622a2276a79a31366bc9098747410ec6975152504a699b13629a4a8751314e42ccc514d294272b08914540ceb4afe3228ea1a2628f84c4bd2fa29e6286b10e47d2b)
(k 8 23 0x2254112b4844d9564c429aa988f927256475411725a53d12113656ca79775f44f4792ce4dc3140834f5551361e416d1d2a4449712720952444495a27a5389d13d2f42cab389b2d2648be9371222b4538830a753c5144a97626e62a420e25549b9729d82ce358e1906534939210b62b44dcab27266d3b23e53cad90e09726c9d84b1435fcb985ca6e242c6843ae226e6497717629a5853123e8586484a853a76aa85f23a2bc42c8723e5ccc19271362ac959322762ac484baa825cca687d10e678e7))
(br 144
(k 6 20 0x9d92f2162d42d4cf0f21ac3e89b05596a59c9b86706a42c3e9751922342297615e498a78ea2162b421cc925424c559121562ec5494a19e628e7)
(k 8 29 0x28226c9b94d2ae1e4409512629795315542c0a54ec248c516a62467a3a4e53d15f24447424d5f11a314bb1391761943a88117a4a85484888d4bc831ce12a2762ae1756929e61c55d9114f54c389734f48695f19216721cb987f2b65553907f2ea54d2723e4ac42d3709545412a86a9a27221c95b4223a20c648870a72be49c3f95b29aa190b0e24548f92b60421c12eaaa765fc558c92569889591d33c1264751516a47c95898ad61263a8c512a13130e29c3e96924c830cc9264ecab97314e47c3796623a5282f4548c516629c29c6516a1665292633c1749b2442ccc90c942d2f1832726044690b30a09312e9884a9064dc5486115e5353d21a082ba85a8e22ea1b51d1e427249ae24c84389e8488b521d0b30629c254379760e221c4084729e1bc630bb13c26e2ed0b1e44bd530bb25e6792b23e17641885a8639c10e1fc8595f23ea18c92acad))))
(br 86
(br 151
(k 8 21 0x1ec4b8308a4a762048f11d53c20ca30b203b184b317e276a18a1882a4e254244bd14a23a618bf1665d9372160591432d6674738f6a788705d82112e2fc73a9e59839ca1a9ebc81bb362a29b867b1617685873030a86478a39868a8c58830a52cc61a3e099184548912163242087129e4d89c97d2ae5144b89b0b25445d9154ac4ec4ec50d0b5143a8950a716b21c3999230a6193713b28a5d4a8a561524d82a48d2ec28c5d9432fc2249b9430962ec5989b175474a50872d521)
(br 133
(k 6 21 0x225855045057513239c4ad550bb2fc2ac39abe1ce3c82090e27a5c8c894128d431452a2a985fa2a25624451a3e316998aba6e27a6189b)
(k 8 32 0x50c20a2864394520c4b83daaa2fd3b0e6286518aa8b228212120c9ea9a1225188291a67864843a8659843abe12a28d5314355c02c89110ea099b4ec4e8bb28e28c1195f28a12246a86414a993914355421cc90610d4234b313255843821cb528a5acba8671521e45788f08328a3d82785595f10c731410ea598529852aa1785397e16a156ba9450a95543b0ab1fc51d6707b56c51ca31210b91ecbb50c4f4cf0cf4cd1d048a76176908b34dc33c21c33d391ec5596f2be17264d43055a9a51c48aa68f82ad391664849b1ce08fa9aa09471021044891d26613d29a938908c91229d9550ec9b986008c4e83351cab07b10c3c8670bb1fc1a81ed3b11c2d8530431ccd585583a89d21c8302553b2ac4894e0e657cbf02328c7551f2665154319e2768289b18695819e56d1f4e4619051765444e52b10254c558e73062fd15)))
(br 100
(k 6 24 0x26c9593b0bea6250c9b91f2664b4ad92b27633c498b91669c8c0a3a5c41956132a6145345450517257c6788d2c2aa8938ea2628690b)
(br 81
(br 151
(k 8 30 0x5f98a0772ec5f9392e64f48f87317d0fa254449a923e0fac9a562fa4ad1d10b58412c3d93639c5f4544a08e70a25e9065482952b12430c9d26223a29c6797910224ca2812ca785d11e1dc4d88119e5dac231e9c8bca2a1764e85e88e21c274b30971c433c3588733662c21d2b13642c3788f04b2ec829522540462ec4993a618a78a08a7b123894a39c91012e9091521a0ec5e87b53c6185daf621c8589b0e622421c5d0c513a9c8b324473825c9111a8e81f06618aba85b1065347513106298b186498874ac529272722be8680cc4ba568f8438c308e2fc59a3a0934744544b8c32ec630a7a561ecbd09717a4743d89d13930c599730ea21c9103d97a295471ce5c850ca390e112bb8a1a9e54cc592d15109a8e9610c626286853a4e12b42c9b08921623e29e98a56256a492716723e9e8b0a1a25616d1d5ac99)
(k 8 24 0x43825575151415271262e28e9771714ac2d69591f12b10e55c8e8490ea558b35042ec959492aa2f4c307b0b611c8293d12e2fc4c97229e282a397113630c9e8a0a3aa985c52b23ab08a38cf18661c9e95517e4b48fa6239c51c49c4387523e5592d2625043385654714e56cbb98508a24cb093d17547499953262a8851cab0ea5d4968a8a825143389d4845f8a3ace1222ee67c5f0bb4f4448528ea2e467c6334e24c398a0aa228ed984890e2be2a2398ce2fd0b043a8e54c5d8bf0912acbd02a49091551cd593112723a48498aa21cc448af2ac6291f0ea2621d4a097a59c5393320c73a860992a660ca89565042589319e25a5488f8ce20450cbb0bb4847385da1630d4d))
(br 151
(br 68
(k 7 21 0x21a4548f90b2421ec17b26c1d29e47c9380732239cb5a8e0ce1988109912e2fc54a3a0990c29d91f05e5345290b3262443894124c30c8e8470de70c628e72d6484244a50821364385b12e1e423ca70a542c4a8ea13a4192b)
(k 8 27 0x5e90d0e721a21c679525249b8932c22c22ec9994313962d1510d2cc8584f53947c13639c3e97f2a44686508e2cc3a88716a30d2116313619e418e7186a38a288d1662548a8750ca5a4c89511868e86180e952538a18e70772753103292224cc50619471c4a50a897650457cc31222745994326e1414dc4dd6145457c5d8e21222ed0d1611369885da161668f9720b916a3144d21623a478a50f2106b588eac612b149474bb9432d231482aa22569e94d0a1a3ab184e8ea4b4930b32ce1d49995d2e64144e91526e23c2c28aa72166b194d1840a9474a530a1d4b08bd1063145a959272274ae92d14f1064894d20a4dd3b052a3a868272b0a2a3883d89b0c527a50d5114a938b3a3e12630e29d2b23e294bf9632925349385a90622a53cb31151bc26cbf21a42c455372865a49da6204d11e3d92b04d8b34545a89d21c3c84da162568f9630a89523145c8b549c2cc6f14a1063192d51c99))
(k 6 17 0x286434389372624cc10e4da4e47c47cab1595541954d11d0e25847517326e4b48f92a26e50caa9573164cc2e95f12656ca98ab4545452b1312ee5ac2ac9893d26e56d2725631a9d8b32be5850513b0a9474bf)))))))))
(br 112
(k 1 0 0x0)
(br 104
(br 144
(br 84
(br 93
(k 4 12 0x8d9562b48a88524a1bca2897a4e24c6789d)
(br 143
(k 5 17 0x60a8243c9b85b20a52c8d95f08e1ec978731261a4858af)
(k 8 27 0x1e453c8713b274c1843a5e1bc269aa42c10e2bcd517420c851ce11e6783da4a1064687111d11e0e29594a23a5687398206b514a1885867a5651c999232721ec1adb32364f4a7862ccf11d1d28c0f6528e71822bc7d14f2762364190b19e2b43ea9a25639c2565190e938928a512b24d050488f60aa4387324624c828850fa49c6790b32449c8e84a8ba61c3f97506b2949188d0ee28225a8e88d2c212c184d520a1128592328ca68968b20775e4a797f24612c418a329a494389372d28d81ac2e8e220d6311b4e44e83582d24b4d52445fa862341fd632462249c89d0fa43844883304164358470fa24c3986a8ba5249288918257848caf17e1649386a8ba1dc5147d20a6495627249ca3843a3a4bca493710a48c5183508e9262947391e10e878830928ab4ec8d88725e254828352b619ca392324e4dca29920d54ec8e9271ce51c91a56236a789d9822b49b)))
(br 100
(k 8 37 0x143474939692ea574a696124a4dc8f9490b20fa4387509a0c4498ad25a1dc349aa414428671121371f48d86aa7650c3286711b48cb6818431e41a861e4be830a8a6a959282286b492d0961dcad8c326e47c4396d0ea4882ac7b22482815648b1a5bc8f94d0f24cc3989308530c339054945695e0ad49c3385508a1e44991b23a4a86191a1272ac9707b4bc4949789d12e2ac39943236538a78a29aa474b0828a924148583ea560f62ad2512a49c438c313b29c2986711a4bc569360ab216534298673161f456caf46c8e9051864bd3104e95648c859312ae474298a725e19cbf04c49b0fa428a712a2acbb)
(br 156
(k 8 31 0xa321c88843a4651c3a91d0d646c1412b261861a9e50c9589528c5152f12e1d48dabe051abe3589b2ee4748d95e15c30c2bc6aa9a4449189123a2348d8f608f1ec9882347b524a18974ec1865787f2629284ec8e9452562748d89725e234d515a2242b87f1364c48303594625c9794727620c6f1ce08a91d1824f4a79372964c58951c1254129a48c9d8b68fa5144d88d038a8e4a8af8939432fa5149b94b2c6a384e8fe48c9d87212a3549887f56428c48d15224928a391d4444448e89b46cab07f1565f8a28ab04530c4ed2522a53824e5592211229cba93b0ee1d4929410fe6196310a23c8888705245130cc492b24e49469c9594358c558624c32fa4e9112b48d99e0af0ee618a723615e9d94d1362fc504889562541645124c1f44742747d0ce6749e97930ca193123613aa289292213a4c51507912a4dca08ab24cbb)
(br 164
(k 8 28 0x28e618ad15942cad94314529442d310fe2623992710f2bc43d3b01f452986338a295a50c28d310fe958358518fa2145791f28615aa28692624ec7b03e88d28c4b12b2fc2949709d15e2b44948793b2246a9360bf28c538ad0f426c2b48d092354438970fa2fc494a522228e989431d42743e86b2fe2bc399310ba0f45189711a2942589b2ac29c988ab2a24984d93b21e4ac4b8a725e4c4678ad24e39c4988d0d241850c5295a8e8644499861f4bb0a503d8f22162583ca1e6188892f24a29d050c36344548709b2244ec5395926239c3e8cf0f62944495728619c730af21e1cc6b06b19e1bc8587308e6349894615a11d7f0a28692b51d12614e15e5690612530cbb0b68922e91e08919c879110ee1ac2584d94e18639c879112bc274bf0a31aa5586917647439)
(br 68
(k 7 22 0x1863a89b10eba8558af4948a982514738cf11a24c624a50870c351c8f0c143c304bf10f095a4a6197f2d2266305471472bca314f25419c2c9431562ce938752be0b22957910f11c4181ad4721e1645295e888578b19568d8c69152ea22246c612c22c2d48a0b324bc5052d2b25151d)
(br 180
(k 8 20 0x21e29c5d843a8e1aa519150a51842ecbf08d304414354829224dc8a97524a20c4391f0c150c5291b1365684ec7910f1ac529432fe186a388313646c498e72bc14e564244af1361f4c309b3542623494a12a378831ce14e49856947176678a30c415e0d2429151aa6188d0d528c738579260e71264889526e16c3788d1364386a90529a254ad03495a28ca69111765648a88512a46c9299e2e8568d514e28c0d2828d5236454928e72443d8a5124244ab)
(k 8 27 0xad15e1aa23e5687f14e5849b93129a34e9281ac6a94b1e4af09124a4544389d11e608518ad12453c8503548f4eca596124a28c28c9129a3985187d4acc30aca764185783a9aa91824a4788312e1c40ba47936534988a70a32547910a1f42b4591ec7381e51d14612a5388f0e20f23e8970792748a86110a4986a89325629cbf0ad0d513a4ac3a93b2c61a4888ad24a6191b10a15a4199e051a9e6189b26250c6088f0ba1cc5f8832c64743491a1461f44785192246c4d86909b1745d59122a18420c851311245697613a05ca385d01f87d354910564743d8bb2ac0d24ac4d9aa1ec478a3111494a5)))))))
(br 136
(br 96
(k 7 18 0x1061564d88f0d218c3d8af04d2649790f09182e90e4d97215637851a1609d19c4194e1062c8418ea24e2e4ad0468ce29a4e83391213a2c92f2762624384789625655885087292568308a7276348aa84685914626c4793a10e8a88911543cc28792ea4f49d97215a21436a0a0f228c258852bcc3)
(br 48
(k 7 22 0x19e30cc687337a6a49d97509d15a2ac3549394b0d52148d87f11e049594952bc2bd3d0c310eba8246578bf2beb687112e6044aa2a12a5d8558e606b0e49b4e41d4a5115149294891155a4294551311a457caa8ab10e2951d)
(br 138
(k 7 27 0x2bc4c4b904987f19c4388f1762ac418b68b9164ba8438ea1463883890b2fc4c49b0b91ac9d05f93230c3387320a1885d0288831765d45f8670e61c44d8934e4950991a42e4810b918644830cb91542e44d8ab08930ca489c8992bc2e43d1390c44e5b11762045f9994740b2265312141a4968bb2924e42488925e4942cad20b21325c91b20a23cad)
(br 86
(k 6 21 0x239aa50c328f246c978992ca1c42c999059d4725e1049e83d5b45c98d09b5953920a494429690d22948e855)
(br 150
(k 8 20 0xaf1aa1464386f09d24c3889298613114eaca5614e408988920925582746512a448ac8951540c0aaa6196924a174790725d8578bb13b30c6789710e204388893321946904c95e30c0c83117e0f4268450aa2ec558653526651d16913243c2092b0e2428475911435e49e8712623021c5550b214e1e49909a2ea104b295531a4f4228ba13259c9d99d1942fc6790a9c84bc4793d26221c4498626449972372262cc979276564359b10420c42c8950d23024484b23a5a4a5)
(k 8 30 0x12f1390499724d8cf0be12f4e4bb10e20c558aa95e246c08a30870ab355270af5942e4a78ca13642816a9a08f124a52741245505c8af14aa79612164acc1a365049e9250b917610a578519560f24d85cb1a1cc34855102294cc90524a988ba8a312b294438551392bc48c43a1e2ac0ca4c42a8792ea4e9722721e83cb020f25d93d20a4943549caaa12cc307906a96526219c4795e0f26184490e26242a72272ba8550d2294950415a41534e4b909594a518730752ac8289524a49c25853a1e15e4d84e90a20cb49320b63551d))))))
(br 152
(br 96
(k 7 21 0xa392d12d244ab8752865242464c9370b21d5250a321c4b87d10639c5f84c8539221f4ab0a3132468264438bf18651cc493d25e235234e42464bc9108f30c4289b2742ac4d87d15e21c2564c94915e418e70a330ca08558b21a51500cd8326e8a84cb0e2fc939230a34142b8970da2bc4d88d2e42aa454859322351b)
(br 174
(k 6 20 0x1ce2469c98333a64c59d6112352cbf848a165bc5f96b28256446d430a3294ab92f0cca565a4a49432e28a945)
(br 81
(k 8 32 0x4c85c95917e33c4094932a60d2d0c25b4ab94b194a096905109212221c9913925ea596109115e1294114b12e5c8594b48bb54583169184aba2a156184b091d1022292715328253ca4a461262ac9395730e52c4bd4f2da33c9e9412468d8249392464f4ac9615543c84890b10e25aac94b1ce33c274ab24e2fc978bb139184474810bb5a42291528292852d25234494550990bb274498cf11a2042a88e8c2654b49590af1e4c192a29448c4890b2821225d90a2a21e4ac9492562bd050408919060f25d9413064ad2d53425e9c92329a4b4428a520a50545)
(k 8 23 0x4a8468c329c9684995e13a9282144a94e2e54b12f5640f64793d21c2749692e049a4a488b92925c4a392b2c621c4689729a5650512b0b642c9d84b11e1f49688712f2741348311a2144a89191b2bc23a578b91ec9393213a29c264af2fc0ea494991251224ac9394d019c9526492a5a53885a2a51c42c928970aa5352f09923c1ecb912722a82848a8a052c7b28a24cc946c9791527424c479762364689c90e39c24a5d8b930c9b09c89c8f64a92510e164a488d11524a5942c947274a6885ab25142a86120a5581a4910994bca5))))
(br 160
(br 138
(k 7 25 0x13910a57a8a46c3a8bb20e4dc348ad1454bca183e8518470cf50c9b9230a346c9112f1a54f07d5d45a48d97530620417c3a912664c48ba20e46cc19872a24b4978bb14e2e46b2921aa2aca917e0c34bc3a88730248c998890d623c8f9432364a8438b58302aface5bc8f9b9312a19552ae2ce8398312d46c409491725184895a1aa2cea794948c28c6a8932fc50d332168e829ca30a74bc5f86b30451505)
(br 130
(k 5 17 0x9398d2b25544797128e4ccae82a5253042a51f1594ac56893972584a4945)
(br 142
(k 8 28 0x1ce33d4323e18cad97110221c46865172152528448438a326648c21d1f2a43289689d94f4e49113956c3a8578fa26c4084894a6a81f45296111e42ca946c2362454325a47ccf9914ac3554903e943122664479525e42c8b92b648cc8aaa05192714a584d54ac2449696153ca491f60c0a5255754f4051aea548690ca56ca9991192525436141561925482d8931aa3e8890d24a8230b223c1a8452c61943a8a715e2345c85594a25a31a19254aea4aca495b08a1943a95511a156528d6352c2852af28389c8a31670a36649c91f2164eca911a46c289751925243a881112635250a88c910e548a51aa5f8235752b410e6a8559232f2224d996129e11cab87d1b4494a508725a4882a91a2fc8391b0a92b4408928b217eb189c97206721c569921a545)
(br 150
(k 8 29 0x4a809541c358592ac5392559c9788709523cb89430a342c5e53d244254bf10729448d470c92ec24464a5624e4ed5915b15951428d2714a28a958564939223245947c2148389ea363494904a93d3541ac7b10e19c9789b11e28c6788d94a1461bcbb28e0fa5152b0af125245430a29472864bc9c89328c578a396719255a3e24a46d0b2a42ca489452ea154b90d524a0c34e4ad9751264bc95a3e58c1469c92f0f64aca2a4624647c38992156b4895a1625e0f65789346c21cbf04aa722366497611228c9b1022a2224228810a226c3890a0c9604928591022486151b1a4a48254af17e47c5189e95923e33c3f83508a6144b8bb256494a294b17e28c498872ac47d4725e0fa4d857abe42ca90b4a8a584b29723684ec2d03229c4d8c30518f611b24a3591f08615cab12f1bcb484190e25c1564496915e5446514e488492922043487d10a24e5482bc652e4c1)
(k 7 23 0x11f2d241c58d4b0a316748d511451452a48f9491124ed2f151634c3854842a3eba8a8a7a20e5f9430a942c14b4e4c32465d49e92f2c64ac249492865545f8831632a2578970ab49c568579520d64d9821632942acaf24624c858bb1365551b)))))
(br 164
(br 130
(k 3 6 0x9591f2b258c5794d)
(br 138
(k 6 22 0x50cb38918af8e72aa53c50d470a343c4e44398719e9189c95a55ca2ace4acc89834742fc6793310e358a2a4a2862b46aa1630c4e4a78bf52c2ce9190b30453d75)
(k 8 29 0x859632962bd2529a47c8393a2152d24650cc488d1322a42ed3b27a2b424ab18958bf10e28c9e89d90654ca394d604c48152555254ac41ab215a8f8b19592ca554839431522bca393b43c4c8690fa60858d25544b684bd2d24643c9e93b49c1923e90f53c2462086b1aa23c8f8a32ba4f4a99a937253c9794d2ea1f4429892ca5b53912327241cb09721554bc4b52328615e8f88fac64e447d3d25611f494ba967296b88b8a1e594aca8a06d0af2652506b4c18af2a6369711065495927a30c5f9aa24a1a854a0e1f43244388f18629c5783d0fa44829c7915632809551594408b90a307a224a511a1d42ae29454caaa4a29c9586a8f65c43e952a281526a9631923c88317630c5c8690ca2ac408a52b410661c558a32862b49187f06a11c5f9aa2ec5787391e1942a47d0ea30c468810a941c528aa14a1f42e8490468f29c86d1851d)))
(br 156
(br 138
(k 7 19 0x122dc8228870bb33c568a713646d1d11b51428caf1ce0a25155311d0cf59c73ae22be2bc1c9572a662c9b89b08e8faba95610e27410e8e9724ac4755f0de1cc4188e9560fa2e4cf10a23a1565190f28e67c419372449903689314e8e8a90872ac0fa9793226c50cc489b10a1cc8793313a5545793754c47497a8e3124892a0da2ac30885182274a28af10e2e4bf053cc3136978e72e2a5847d4524a4ac4a9b913259d23)
(br 92
(k 5 12 0x11f20e1221154513623c67824d4519e54a3a264ba8ba90f10e2b4918bf1323a955)
(br 162
(k 7 25 0x19908d28c15222448a3a4f49b828a8e49c9792b29648c2b4a3953296c48bf35410e5695925e5948f20e051a3a48c4794b244650791f42f28e92317e4bc329920569aa8e96d2561f444aea27a4bca595b2468d85653b2744294d)
(br 66
(k 5 15 0x4ec8394711e144236d69271f4678a3a3e12d2444111f5c449493a465f449c8d9711aa29c64923534c496d)
(br 96
(k 5 16 0x10712330c468872ea24a8791f13649c97851cc30e64cc738bf25626c5591b09148c979aa5343e96d)
(br 142
(k 8 28 0x17913b0e7276928b297626c4a8579564883d12546c5f8438795d41e44883d1ec0a725492a0e648968af0a3079254224c30af324c5864a3625c2549b2b6b38bca7a0f61e57512527a1925649eace25cbaa3e4bc324bf35428c9d85f19e1cc3d85b10626c244ab0a321c3a9320d512a578ab0a2324978bb2ea3082442556d175584ad87711e1cc1c828c871ec1684b45d56497825a3e4f4d50cf59420c990d51221e84d11a10e4ec5f8a711a23628c914941b45385d06d3549796d2ae2544517615614623c6d12548c9694f26c25a35e286bb95b5d4950a347cb89231f41ec978bf13228cd297905e115072a413b2b63c8be87521caf91b176ba89b1562445d56515f184ad)
(k 7 26 0x4b4b8a969d94311e564ab90f29a51c9b88727a4ac9789d9362b45d8a323e1f42b44eca592247cba9472b22ec47c53a1e2b25194d11f1f49798607389924a968a343c8d97d3125c49994d25ea78618a329e26c5f93d10e51c9b9531ce47c6a84aa361329792513d0ca918ad3129396d)))))))
(br 138
(k 7 27 0xa34ac479430ea5fc5684e97626c4199b4bca38d515625429c4d8ab04ca5e4894728a6643085502c8bb8fa1ad2f11e56c264678ab21e2fc39a865c4a94745782398654c25e25e5c97353c3598915654c958bf23643cb88af14f515070a91729b8978c352c25ea398315657c568bb33643cc49712da54ca2ad23162e46189942c82925)
(br 130
(k 6 22 0x1462ac9784907220423ca9245251255549189195a15e4c96115953448d7928e4ec3e856a8a24e2ecad89b2761f4aa99206b15a929232f22044a8a50b22a49d95529a56cb087d1322150b)
(br 142
(br 162
(k 6 16 0x1561ec41c518da1144782bcd51523c8648ab126184c309d943256014a79aa43859017952528369022b23283517e1923e8b9)
(br 92
(k 4 14 0x2caa18ca41cbc88f08a46c3a95527a5d4528a9)
(br 44
(k 5 21 0x5644c88f10e1141a8490c2204c68552ea25c64883099092548750872945682e8872ac264bf)
(br 48
(k 5 12 0x59c51ca193b07d32439c7b13329e50ca308743c665711553329e95212256881)
(br 42
(k 7 26 0x9e8d6046a18cf2a440857a9e41c33d2508211c328751331594f45f5432aa46cb08ad27620450c9e8de95a5846495909a49d7914327a4a8a1a0e14e0f621ca911e2b52f2441522e8791f41a8ba833c1f8732a651c999a5246194318331863545787914e3d8873240e48f0ea204928ad124254a5)
(k 8 27 0x48c8f0791ac189520da618bf0912ec2a4ab0498da4c824a518189aa254912ea1361481b4648bb2443906b10428c6489211e4c8ba025e4cc9e87f0d62a5251aa488ba12830ccf2761fc2b8bf17618c558da5d42288e09184a32455a4a354228bb1861ec3b89b1341a8ba83f9321566a8fa13223c438d515632824c619aa39c4c82e87d2ac9188f0871ec9d95e17d21ea1823d754ed070b3a9e302ba8af0994f4928a789150c4f5a50ca6351b0255554bc28d0712f2f2a182e8979952ca6c4538af10e64991082094268791324885488a5c460c5f8b38992a6a19070911861bd2f3541f4652b2968192329221224a8d527a5d45f90206d29c1e4af10e124558ea2ea0e4328c31922645588106a5682a46f12e2ac3593d06a2b492989102194a5))))))
(k 8 28 0x4bc5c8af2ea28cb68cf14a5144bcd53125ac1754d15a8d8e72ca30c2aa58d4f047494324c325e23c9b848a7a15e568618619221f4978b215e2a4a50991925c96d48c48c48d2f28612f325070b221cba896a7a27646c9e8e720cc48a19722b52714d1923a86785599d49cb892529a5d8969231724ec4c896a4e958a28c324e24a9196d2b61f4a193d1322e4bc93b176a986a9252ce52cbf96b2ea50c2648317639d0f12f26654c4c89b2965cc24aa6a564dcad94f17220e9d96d2f250c9eab2176a384f43e8bb25e50c5c94710e28cb294d24a968a50c94ac494c312b19243ca594726e1ec1e4c114a4ec9e8a92b62645c9790fa50d592465b50b))))))))))
(br 100
(br 144
(br 106
(br 87
(k 8 30 0xa78498a38651ec832b647c118470be1fc3997324e0f61815bc279061cc4383f07d24c9b84d23e5582c28694d03e474a292706a4dca495b046164428f61e44ea4610629820c651ac13a21c4687953cc310d0f21cc6186b1dc6649197e0d62acc102387647cad07b15a48c618960558824189d90e1ac268570e60f61ac932b660ca908d28e08d2a5612e62fca58c10268f621cad23a1acb314709b859a961ad51cc7a46dd87f1563d85306b2febb8558ae21a2ac9309357c9b0c8a9e07926c352a793724c53d432a29d8a78ae152599731671fcad83e9434742345915a47d1b)
(k 7 28 0x26c1ec811221bc244950ee32eb884db5a5480d69d9710de4bca920c06d4d0fe0f64b87d0c21d40955843b92b29e8e9510ba524428752ac6185991a0c3134549820821349599749c304bf11d0c25686193a1522c830c950832444988d0913225249294d24642c468771265489d0612b56b00d49b4343287724e3048f9431221f45f89d0b2122418f213a09630c9383593b24e3e92242c8f8608ee25c568bf09d21c63))
(br 96
(k 8 24 0x5fc2bc2cc268b3a0a42c2187512e2b44e89396b29c5ad412869d94d1ec53dad25e28e1252444d87349c4b96327642cab08510b15620c910856249786908525c3a8bf11a32e1224288d2bc2ac9d29a9885790d0ae51c9a91f2865acac853a161dc5f92f2be1365488108d2443a87d1e42ac2ac8513504d1ac4284f0e657846aea0cc2345d25e53405b1dc750a22aca682506a538224a70ba2143e8f211a2ccad0489360ea5387941429c9d30c244268ab1bc6242150b0ce26a0f619c9d20a214299860ee398868d246c41893a462bca189c8538ab4eca383da4642c8d94330a12c9112713646d41086a165f83a91a1564b8494c32b463059ad649ca192f0c62b43a8970ad1e45ac3c95227487)
(br 86
(k 6 18 0x29c28a618cf47c97828a722d6a78a90b5986134b312e13a558731361271868f94f2c25fcab967136c08a693925e1cc3b8af1062cc4713b46c57c678ada76164858ab15146c9587947415e4e89515629d43)
(k 8 24 0xb59564cc8f8672be2744681ad6b2fe19c9987f0e60c6266b58f6112a689390e2be50c9985324c4689d936578d497e33c30d0b0baa762fcb325e106414a695119e47c4b89da4e26c978a913b65c859391344ec4692f0731ac2799713b55c858bf4c42bc790a293653c4897613b5d4308a923a2acb590b0af23a4dd4525650c27457a620ea5991f04ea8a4889d9970f229c5490b2ae47d250b5a76978254912ec2cc55835126194a091f2725344e8a72ea494cf03292328242cb59971525d53b26e2c29c9a72e60a66540e4a8b0a65c549311235142ed7f083234ad92f19e29a0dc474bb09a4c4b353c50cad96b2248f8b59392ba65cad91f29a2a52b026cb099b12e42d8d4ec504448872165589d0f22a45d94d19e47d2521447c9893b4d51b))))
(br 156
(br 130
(k 7 28 0x928912664acad8bb49c3043d94b24e534ac87d2922546b448cbd26495a622eec084ea1a19c2a69199b1522ecb094f166a3821d2743caf84899e58c10e51cbb9652f2524a990f10d4c4b095125624e918f69d83085e8c14c44510f2464ac690489312645f86b19e2ec958932769781e43b93108a0d42e87529c5988536224c5d87d25e254c31232b448c939312e448d45)
(br 134
(k 8 27 0x1229393111a8d90f2b64cc8f821d3b4943194110f2bc2ec6f17247431a8d8b3a4e2e48e92509615c318418de534b88c141c2ad5f09520e498a59353022ecad94d2aa49c8f91d0ea5144989530c53c928a0a3a4bc305273541aab394b25ea384d89d17257c1ed312e221c41c931e449c8e8bd29a5c43c89d2c24d49d848a5e2e4a29750e24c492ab2266354ac9451762e4988932fc0fa2bc4e8756f45586a89da964888f9472ea49455ab22e44a93126449ccf)
(k 8 31 0x12648ca4826d0f15651cc12821ac1c44996129a276359412f20fa2fd2319e5250710f2cc2bd430879666a82ed07276978b992747c0d42448f8ea5c8564d552c2ca91a62098a461369d94d1aa57c952822bc4bd4b1ce24e438cf0bd2e49a8c085ca82baa369694515a07d5444d4b931a0f44688915a1aa428a4aca0da5056114134a5948387d2a4a282555923604aac2839792b62e45989910e2bcb6aca2a4a283592f3549113519153ca18438da5645c86a91b26a2b541332ba88d86a92225e5487926a2b48398128230848a3e11b0ca56425496b82b2a628e8354791662aca094b15a2144c8a917a59ca480bd5e454883aaa584a298d65cb5a9655c3c97129210c598931764cc618b3ab29d8e719e16721c67a4626611ca18b3236514c694129633d4f0a0ab2938b3a622be10a244618ab16647c449351aa2b4874742628e88e93148c3789390e5145157117a0d6878e72fd25)))
(br 160
(k 8 32 0x61a169790727646c26210630d6b3b270cd68a728639ccda4a5448391f52c99883a562e44952712f2369182a50756416692a6a60436895047cac85490a234448b95aca190e33c5549aa0e46d1d07105e90a474ad92b2aa4c4a686d514a189514e2e49a97e18613624c33ac09562eabc8a718623a5995b23e23aa192a23e5794917206e5f84aac217ea68245852364d4a68c32925145c90b0e25d84da5e4c425e5484ed4b19e53cba95934e49d972869284ed4b23a49ca78c329a69c338a72b22ec2250718c29633d1b25e438e74b441ca48b3a465548f88d21618498aba0aa28a2fca94342a40fe5490e254ad05591b256544838d6604ae81dc6b2a696818d251ce5f85fa4617e2ad27098a4a46cac94328e438ac9552da49d1f03196b2aa9d94f1252fc604c312559c8fa1a13b2fc73955174c1)
(br 74
(k 6 26 0x5851d0429066bcdb8790da124338a70ab104c198b09d1365d84d93214c38a5a4d4959910cf2cc4752f2b22fc8290d)
(br 142
(k 6 22 0x1b410e205510fa548438d610a1889a97267c4488d262a499104c8491862ec92a5e434910a9604042a5e67cb48932762bc538655252506541cc88891aa5f8538812b41022a52d1222084c8ad10264455981184ac975)
(br 152
(k 8 26 0x831662465148595329a6454b1324bcb4a365ac9a84ea0a524ac8bf0e290e10e4d4a2a362f4b493312d2fc296c8a161022750510549c2f5590b09221222f4618590fa20ca49af2152f08523525024505494b48c355c0964b4a996f0faa88bf29223453d3510b105134244a593b29c3a8a58d61669b8b4a6625c29c9d05397e9688d091ade43a4a266ab82462f5512ae56ca3a0a93819748c4c95321629d674b429c793064d51b0414a717e2f5254bcc108750c4152b02fd230915bca592711a1f4bf91b304358792d2524ab94328a1612f47398924e704a697f28630ca39492166b4b2a5ac089692b47c13653d1b17e234b595726a51497aba091514928928c0a9a55ca1892a1624e4149da6a51c4952f07d26a4951b3050d)
(k 8 28 0x41c4d842932354ab9431232acb58bb296246959912e225eb095928a4ec4bd0b12d1ac2fca594510a878ad0c228a8281364bd0b0ae2aca192d10b57c67a962aed483e92f5442e89da8a5c41568590f29e48c4694515a214a885454507d53c5994325a39caf2fc1269192b2864bc9d8bf21c274558a59554ec468af10eac848c5789919e534ac8f60e4958872ae54839cc10c14bd2715141525049d25304978b947c27424a1a924a264aeaaa654b2a7625e9a89dac625e2ae92a9e5ac16aea42c17e9192f3543289a90b123355811475a425e9196647c10eb194f16614e9798617e42c379472d230c48c871354bc8f8d2609591725150d)))))))
(br 136
(br 96
(br 97
(br 135
(k 7 18 0xa7af627a8584e86b29a23c5aa765544f4b916d5ac65d3922a0d54854b08f10e2743593722a4e50507b21626cb58b34945552b0c1af66ac5e53b2d64aca3a4e256518448a594653c52c471212d41b49b0d22425994914966449c9e8b25b428cbd13b25a494a712d20a5c89ca2a13b1acb590b4ad59)
(br 86
(k 6 14 0x7b0460dea792f1365388393b1464f4a492b5bc62c4d91e51c5249288522a2ac95b0a19b51cb31811254850b1211464bd2703d91212caf)
(k 8 30 0x164a68470d21bcbc8570c64ec5e88915e29cb390d16a2cc4789d10e03591a5c828cb90ca1843493a1cc51c770b211c4084d9121bc1024e88929c51cb324a14e1e44488721410c1aca723c224bd0a72bc670538d54e4ab09b92513a6248392325e448a30ee11215ca393627a9c85594e2e258c4713928e11853a9e2725989b89ba7248d9313d0d2be844a565444848a90529e2cc92892272aa859cab1660d65392509eace23caaab21dc6746d0a74ac838bd16449c59d512762729784924a48d0d09294e5546a8b514b26c9b8f227a1549192717a61426c5d25e1b4b28791460942682aaaa29c134b30a71644e4164890a21bc5384d2148a8a093717a2bc428b327a26d2509c9562d44e8a341d7910515910548d551274e4c292d0a59365a89ba2a41c9597229e2d43986728e28c8584da6e1dc5793d0af61c9583ca461464389e8de2f4214ab4c491)))
(br 92
(k 7 37 0x43819d3948c8387911223c219372ae544a994312e136978438b61223996f14e1594146b0c50841783d0cc8f61147507b14e1d4a312342c246ae89945426c85a361660da3d9714b42de9d92d43c55443c7b1121e4a88a34ac19c21c4b58c28d2709905d244858a318a224348790d61d46312f0ba21c590b307b28c4545a96342c15c870ea408ad)
(br 87
(k 8 33 0x879370911d43b96f24a5ac5f8c510a1e49388907b20c569070449361d4569a709641cb58b348ca188f04388f234430791cc1323d85657c264630870bc26c4492518a1cc178832de1d83da36246538418438f65e84788354c139244d513d17a4195326229c448d614f48c114a705e46ca195f0d6518b58a38a1a72302868c52c60cc20c8d2241ec418b213628c6307b10a2344d8522d6a484142c8721845f82929a6045a9412929882349889126ea38bf1242355509b264ab)
(br 106
(k 5 14 0x19c1248714714b2429d8c50ee4bc8589e96a2043492243c2c883)
(br 147
(k 7 26 0x3584489292b262554a48bf26c224aa88113a2148716f48c494438ea1062fc3309154c2ce44b065582f15a14728c790494bc5a815a3c90e2245597a09d2ac590109565382aa9c88d13a122909492ac1984708325c244b50bd5dc484732a62729185ea5e1e4878ae08728c558891bc14e9785325643c4787318a2242588d0832d44bc539361d41223d90f18a46c2f8730ea4ac559462fc9904890623469)
(k 8 28 0xf22b24b4b78bf05a6642350d0ce1d4ae94125e42c228610792f53110221629c4288696a20a28c15c3d94e24a4543989d42c28d2b0a72f442cb517e9880ae48a0a5593227222a315315b40674c4991062b48a96d5244c4550b304b0b52763187b26c3a8d216628e868ab2b224817728e2b96f24a60cb588517a9892f21623c959320bc518488a32348784309b2ac2649d0ea2b4870418992ac3d8bd0ee1e45905046b18c5394908a4bc9c8830ab1ec918bf0d24ac4384193243c47879102234890b515600f28c1088f2821a43590529c6f))))))
(br 92
(br 138
(k 8 25 0x14319e2b49c8bb1860d4238bf15e54c51d2316605190ea7a822ae9b824c8746c56435a0a2ce14f2645189d0da1cca1aaa1ac5a94715a29e5d82f55526c0cf1b54f2ba5b4408a328e2ecb30a31262cc5690730c0bd5540d49c8da5ec4085953ca38a79761ac51d434b52f14323c25a5e8468f61871b4c319e1364983d8ae25c61d0514b30ea4851c872161d4958cf26452cb39472fa5189790b2fc46caf4c41225046d26210c3589796746c4988915a2345a84c87a06eba848ab2132249990620da229390b2146a483d95e2fd1d)
(br 90
(k 8 23 0x12605d24d390920c42094b00e902122524b30e62bc21d0d05d0c42493213609e4e98612d23d8108f1263c8438aaa9256823c4d8ea10e26cc308f16c248410c30ad21c711314ac26d4b09310e4c84995e13210e67a36ae83a91d28e15c3f94b0d2174398af2164ac538971662ec438cf102358274770d61cc408710f226c5797e04393624c8d92d5746183c9760e2838311492648e94a0924e43595526e0c4368979321023c89ea3a0312057109c91e8689c9231760c54911b52c0d64d8934ac25e4744091e8384d8bb2fd75)
(br 98
(k 5 19 0x12f21a498b88bd0bd1ec8686715e518358ae0aa40897a0a21a4692706b4ec28cbb2441c44c99e5d45285d)
(br 150
(k 8 27 0x93294478529362621889105ec9111e4741ec478ea4ac930a50aa4c50b24615e15c4da721a5550930811ecbb0a30930f626cba97a4383a9070d423a5399e14a4e89908f0741ec4784f4a513a5543b92b29e19c294710d21745f92621c40897932244590a50ea24807f26c85aaa0946797a1c43488906a21c4e8991b443c489512e221c5f85728225c3487113242c9589b0da4745d84906214a51b0a13242c5288712625cb31070d60f25189930a2cc6501e5755544492729e2aa4e9cd0ae2aa959b72622cc3291d06a6148388730c1632cc9102211c2051d1434ac1b4490d60c49c861ae22fc286408ba0d41b49d09d1222c88f2aa2ed65)
(br 142
(k 5 18 0x3693906a714da97521a634b09312826b4a488108a654c2955)
(br 42
(k 6 17 0x12424c0da5743ca5e4aca4823946146a5897a4eaa82894aa884697e0a521aa88bf0d22f42e8892824f43c88d5644ac6513b41424531)
(br 54
(k 5 17 0x21c9e87932a544398810c62f44c4a31391144ecbb30a2aa6790b18604d21c618cf0d61ed65)
(br 78
(k 8 24 0x2f2978c314624418814697a72634b2963414b090b13943c595510bb5644eca51755c44bd4703a8a55b44bd054dc295431431435252b09cab22729d8af92630c2c971216594a18829764dcc08912a2868869050bb15aa48438b220a6792b2862fc4ca4e15f5744158d15e41cea9c536a5b4568aea462e2b296111457c499532964ec9594332a11452a3614926e52cac98d2ae50cda9a517e19e868829235c4ae93b29e9c89594a2cab696112b654a3a6211b1d44349d8bb12260cb29470bf634b0a5e2769b858c4896d2365cc9ba46e08b98bb17e938229494ac1c50b0a8a9e414a31392929889892b2ca30c9b90b11a114519055c4544b886256555)
(k 7 31 0x24e53c9584d12f614b699527a2f49d835ab205456825e2f2ba8af34a46c919312ee49857057114791751c4245472821a429e49c989630e28291a15f24cac93d146448828829364389d99e29e43c9b93b24e4ac4d9860bd15e82892062b283a96621a2f4990a31865682355d15e48c9393135a5cc1464c42b8ea5e8ad0621762489919e30ca49592caaa80f4238eac68b289920e57ca794327a4ecd688286b276ae8bd2921ec3a8ca9c8a5)))))))))
(br 72
(br 156
(br 152
(k 7 17 0x13251c26d0d29e50c3152d256574b681d49518621d3d1592342d4ab12f146414b88592da5749313d14619ca595920a314d6aaa1554f45589ea0a26ca39792f42b24b4ab9054ac9e96706926c414390620beb88595942d62645f1265dc5d8a71864bc5784a83a1d45a81dccf12515)
(br 142
(k 7 27 0x24229c29a861d4cb8bb0950e65a99925e30c498771361ad790ac96a3553d06aa42b884554f0f621c2688d0ea194cb89b2b208c35b3a17683811cad16a208a793d12e194559662f212424c891aa628318d51471564ecad1645c4990da12a29e5a98d08765ca895920e50d0d)
(k 8 25 0x23657429e909aa554b98ad0d398d4ec5688f14643c9b20e4ac2c661a7a286555590af4dc3545e54f13b554ac98d0c34f44ec31155164b8a5a2e22ad651551aa1fc328b50ae5cca38bb34e25c4186f0ea57c4983790e978a78b52640922f261899554a190d0b22244ed2f28e214bd04e99917a58c52d5127a6194709d2bc4ca0a27626c558af2361ec5188f13b41d2316731a2146a8cca5e21c9b8275a92ce8294f05d93a31aaca1a21a448545052f4594b516d51c55441cc587929e4ac9d89917a434aaaa2a189b94f256224a38b5286968a79550b541c9b8855e451cc699948465c4bd8d2f28da4e15915a29c4498650c4d8aa8d623c8da2a0f61466793d0c619c6a8b324624cc5)))
(br 76
(k 8 19 0x14f30a544b32942ce434a59466284795e1463c8518af2f410e5995a1025a85a9472c2614a88af2aa15e2ccaa87117a498498ad1069e8418529661b4958bd2aa214468ad21d5d03c96a29c499362ac2d49e871082564368592aa15a9290d0ea28c5d06315d20c4d84190e17a434b51992f29885a89d60c9b8ab49c4f4545994142b4859a926e2ac4d91b17a54423caf20a8a827841a5a2bc314a31564144685d0da1e45e89b2ba45456821d1d28615c3485d09b42c1e54b24e2bc558c52d569)
(br 172
(br 98
(k 5 26 0xa5544592fa554af9050ce58c6aa7613c4786933261c2251d08e52c2553110617a254af14e2d45188d)
(br 44
(k 7 21 0x24d250790cf4bca52962542947110e1765e90b01792a41cab11a15e2e843852956434c68671266d43b8af11220c20d251ec11e528955a420e558932621743490b2ca20ee08a75544ad0504195e49cb594321a1dc4792f186494d509d17a2569889745411e4b4a18449564ac9294a112419150a52ec53a422ca2bc908a727a4948aa3a0e21ecb3)
(k 8 27 0x928f642c438aa8af30c3a85791e15eae86520a26c8e88d0af3543985e8951aa5a85a94e05792a3594a1794b44784aa3a5b42d53d12723a4dd6710753c6f5250bd20e53c8e97106224c5a94a64c2bd852242f45288924a354b2955282474a58ab12b2d4b08a5a62a185e85e96ac68b305292a07b2ca96966174438358952625788308f29ca091d03f2ba5a818b1a414c28d235a1ec8389b3822f4558a330a2bcb89510c34948e8d54542f45a91d4344745789ba5a494ae83da6225a519515a43162bc5d89b1262349d0c38d62bc3d9b72942bc7707926e4bc938772a24149289b1762d4b1a1a1412ad5f04b4892951d0a312630cd506921a19e4e92711a4184694e27610d2bcc31064548e91e14a19e30c712cd21)))
(br 130
(k 3 7 0x49c3c95524a4c4c3951)
(br 196
(k 8 27 0xa088d96a35446c794844e890aba4dca581ec8d98b13623cbe90f0f211291a4254c4e94b20e4dcb095e2cc14a9098a2bab295524a09eaba2c93724e0b2a089b1271ac479072560f292955166619310b1ace1862ba17c8953c28da91764ac49c3ca4a5c4186d4ac2053c952256737e41c958592e22049095547422451d2729e17c30d831463148ead21671e5311471123153d085a864dc9ea1e9688e92145449c69d430830473545387517626d4f2562e29e8650a549450c56a3a10551)
(br 188
(br 152
(k 4 10 0x1951363c8a793d2d49296110a314b2915)
(br 90
(k 7 27 0x9e93641c679232822b49788712a11c868931761242e88f0f212f41ca7844a1a6189096749c5984b5672424f48318a13b4b4b591b28654ca08d516620c9189b0752acaf1272362ac4998d14a2bc6a8ad282aa915085169112908771363148688f2ca41c354b1a7a5551d)
(k 8 31 0x37a9086192a58493815e4aada1b4c690d2c2ca890ad25048e82429e95d20e5689d0d6434a092715e2a8a711d24e4ed250af1d4224850618f25d809530d510c31548e96921a3c9250ea6355516624a5596512f1868a8930a59121ccb492305688920e50cafb4a2424993710a6341e89736a254438ab164146224358aa214c598520e635951214941646901ea4aa0846c8925e2549b92528247483a1a274b2830c57aa224c5588714649ca092523a5948698d5541a48f1665282bd5124a2aa9388514a15c5590b136504bd0a327a6282f53b07928e4e82325e49c5d8a30bb146a781fc4e95ea184bcbd14f28d690af0f62c84f4af1a44948a96515653857a3a17a354c51660d618a3d87104a2544dcc314f4744395512e1e43b8bb14f28c4dca18c549cb984a8c308c13d0716929c478b32952d)))
(k 7 22 0x27614329e294af30e282868b0ac61668e8c54843c8a794641cb2858c3c90722a6191d4bc485270a9a6e41cb2822537176a390b12114aa18b3044a86474a78b30d24382254f28c14aa995d60d2d021d4f5848694324e28ca5aaa121634b895317a4bccb90b33261caa91d2ca455252a214121a694b69512946951d079554b28499aa25e628495512f42a2a7a960d28a8b216a23c2c8ab17a28d31)))))))
(br 87
(k 6 22 0xec2589b0461fc24d1507251ca5812c872cc4f4ab2d4a885914e28c2acb28a321e4e82fcab234274670a38932cc4d8ab0f212c2c91d22a3d84d854d592c64997a24621cad)
(k 8 28 0x2f48aa7247447425649a360f21310d45bd0d20c4ed0b26e51c1e52b11b49c2f83c91e0d28784795a4d81268e94319e42c2f8ad21c3d12f08f42c959150ba49c2b8ea093474b30952acb5042c0e93625c978cf1125a8429261d41e8b30f612a5586914e1652d0ad5442f46718a2f216617eb38652ea254a993b1791312cd472aa3143888916a9681652d6a45752b03ca5629ce49b131a604a191d18a5d4478ab166164a8ab252410a8ead243c5686129425a1e4b521e5945f95111a1fc858590f619c2d45187912a23ca48610ce528921462d426c2b95112a3c83114e2ac2d4a88711123148688f0ce2cc5585912d2142486121e5288595a1368a8e60b31128e82e8318792964bcae90f11a34a3495912c029361d48287b1461643995114e19c6d09d90b0a623c9187914617c3d90d1652769583ca8e21c8d88905949ca50a7966b1849a1e4549c85a9062b49d)))))
(br 96
(br 144
(br 115
(k 1 0 0x0)
(br 97
(br 156
(k 8 23 0x28c122448b3035b7247ab20891d54541a949262518fa11a9d8590d206b11c19c4491a0d48295e0fa4284d93715947cab092a4e1042e9312927048288f38e4541f47708919c29a3e90a10a1a81d48911e4c4a491520a5193d29c04a489152ea5b4a684e8d21222748508f2cc1f4ab1444acb195a07d23e3a89593a26ca39150752cc1e4570b9a4e57ca593725658c9d956cd81e52706b2bc258ad2622cc5593d2d415e5a9570ba52c2b84129e2343d87d166274958489462acd5)
(br 152
(k 4 9 0x25a266ab92f1474544bd2b156534a4925)
(br 172
(k 7 23 0x3a855c8947ca696108592f29a4ec8913621cb1b161a4478a695e12c2ae8f92d29a5844da8e2c2bc81f4a70d64ac18c3e8871361bc2e91223cad93712b24ab09220a323c9d07510e2bcb51472563548a89d09615e5a8b227626e879612b6b380d692a1e47c9992f2825245845855f4ac4ad632ce08d2248f12b2d56b04689222a5acc993716a494892ce5581a4b592223cb3)
(k 8 21 0x13d0b892251c3e94107755c5aca38f212cb68a325e24a4bcb0ac628e15af22341ec47cad0912141f54720a15c2446b0a726c244d501d95a2bcb509126e4ed770912cc4ec5695628e51ad229a28eab8ad2664952716128e1a46a847a9a2964944ed351255346aad22d2494968fa0ea3555143c47d2b02aaea15e6a8ab146504ab92f0751aa93853d892821244481d2a2c288ab7a4941a4468850b22748aa5609b1a4b508507d4acc695f10f2d4208538d25048a8afaae4bd6d02754d27652c9b92326657c1a94125e63453ada1541a44e90a5848a9252b549))))
(k 8 33 0x832725a49124e1f42695e15c5a89d25625c146578870d222428cad13b23c4ec4396625c4ec9d07b2a44ed5f14f46c2d86b0af15c8d08509c8b312e4ac41863086524ac87d2623d91b2ae2fcaf8a315a23c8d1391ac5a8a908d21c4e8a71252249b09b0a93548109c8912bc5388113a1f44e42d649caf51cb685b0911ac5c4a3a76274539120d6b189c8e625c2243e93613603d83dad648a4e448491aa318414831363152b0418fa1129390e272276aca621125689c80634e47b244b1ad61345f92b0ea1cc408a715a1dca488712e2c85784e4958715ac832a4ab0d50872346f0690ac9222a44788d0d519c5690f26d0b05ad2751c9596317e57ca693b09b2b44c4b316a29d2f)))
(br 156
(br 97
(k 8 30 0x21e9389eac653c4dd591661ac57cb1a3e24655828d1f5fc978a3a762b649d074b45648792f52c2aa918b50b24bcac92b4c4cb933062c5ad1f24e1bcbb9552ce2f43c97b28ca58b35649b94910f53c2c88f90e58c73887aa64c42e298a464ec9ea4a17f2662cc879550d22e4b989b2da1eca68a352ca7887a4e51c9892f43428e4345c9792564bca317a55456c871562cc4791f0d60bd256519612a62cca39071074bc438b58b353c9285caaaac8a591f0b239c55949256989234544f42ac2c84ec9115e4785c49129cbc8738592cd2513d1a44cd1513314e958664b888f276879272e4266ac833a7626c959271729892f13b0bd66cb88ab26a58c95a4627aae899843d3b66d0d12326e454a793156d05)
(br 115
(k 1 0 0x0)
(br 85
(k 7 24 0x12226c8d8106ac8d51122fc6287d25acb835a0e2b49591b49c51c2f08625a49c4b88d0e65049a88747c2fc98a1a26ab695f10528e28ca59372864b49591b086a784d8a395e4145fa2a052c892bc3b94f16655c1ac9b3265249895909141c26cbf28ecb8ad2560ae495230869d810491052504288ad17e2242c87d08a0cca7)
(k 8 27 0x2b48d8414bd2364d43193106b29c5f8b50672e4568d507b4ac9b10d28c8f85ca2a1270c656c43d3b26ea390726615c4d9252364541ec992bc20a21a9d90e47c8a8b95ac098a2a4b54721c538b90d526c2393724429c868e62862ce55d3b12d46c5391f2cc21c6f1472924dc5987d2a21d4a5899a9e5b4a689890e47cb1854ab21229585ca5a41c8d88289b29a5388d9271bc4cd3b1aa9789691b25e17a9291f266af81528292f15e57d3b21e4dca495b2861cc5c94720e1368a93d17e3541eca354c5249b8a39331a45f84da6252c4c42f0865042d91b0330f6538b88fa0854b4568a90fa25e5a9752f414ea4a6a0912652525613141417e46a4a9d8629052824acaf93b26a5c896a3e13214e4145a89d0ba2a42a48726c414b92821d457043a4e4146f0611464cc5499b2c62348f85d2824bc5f9660c649cd52da45523))))
(br 135
(k 1 0 0x0)
(br 152
(k 8 29 0x3125644b4b92ae49425a46cc993326e1f4b595148c8683590558c4b4c324e47cac83ca8655c5e44ed692c60b2859414942d28690523e50d2f244a484d8b50f228cb885914e5e8bf11f0b309926c1632652f2e25042b9770b21243a8330e65384d91a1bc57a465645e4488b7ad25653b20c306978979722c2858bf2f24d4a4a2a39c2aecb89b13211a4544d95756455d630a72fcb094321a42c8d95609b4bc5456130225eab9332c6286b78ac85ca468294d0d69324150d1515e450d4927a1e450d271435a429691a5a27a8fa8e2961364b5230a5a2aa38274992c628c91a5e39c26c5f8c52ac3c9491511cea685752f47c4545c94b2b2ab9270b946d2b)
(k 7 21 0x15113b58c20d2714e0d558c5ea5a20e27693a565b45555907b1a426c5788512282892a3e04d92320c99a768682a95a15a8a88a88aa5aa38b195528e0d6928de11225a939472569782450d0569368a97224a4ac4388f2922e42c8ad21a4d43a96b1464550b1ce28e454524751552a6928489155644bc919724cc4545d044a4a358aaa3e49c2253d044a4a42d2b0b921a2165695924a5350516324a2e421697a8e20e958e74b4c3)))))
(br 92
(br 156
(br 72
(k 8 28 0x13124c1948291d4ec1ec9b08713a1f43391a27a67843a1a4c87928227a05e8ea0e0f2618e715522a2f45493523a1cc9391f21a4ac1b86307b26c24d6b2462a24ec5486d11a2f4a283117418d0715d21a8282749b23c11a4d8f239c11ebd93b29624cc34bc0f64d92b2362a430d1523e50c4c95a25e25e6193121a41423cad19e0f68d8e72ec11a2f52f2b2414af8a599e43ca38e71863584e89a9320191d4bd21e135275051235c448c2f12315f4554121a2f22651d16623a1ec8701e4755e44149d09d0c43d82e9412a24b4712e22e213a9a86d19447c4790d0364398605e1c448c3d8c60f65e8b331422a9787b05e2cc8292e39ca3)
(br 56
(k 7 20 0x24c28cc34d44d4651ce2ca988c50c32f52d0872cc46c878572761a44c90711a1149b12724647c98a5e5042f4a90c225e5a830ca32964bca0a1a13148cb8a0a2b41465e89912f5dc4bcaa8632ca65cad977176a8849aa66041044799e25e35897a8a0a32641b48716a9884e97e28a4d50509d48d15)
(br 60
(k 6 18 0xd692b4b4ac9072460d4d098908a194ba8c510524e2d53112f4348f8b885c49313130c750fa1144d4cf0ca1a4628b528a0844488d47433cad)
(k 8 21 0x12321a25e136568a7897a36a096d4541ac24d1b2d49e8bf2b212f1850710d5c44549902a4978ad5843e85793230c8a8c20ce5f9594741ec41c8f4b40b31614746115a30c30c9d141414b6959454969711412a47394621a20a554a29155242284c8da4f4b695d2e23142744c92d34a5c4b690d11a1324dc96a2a2966789d896a464dd1b144164bd10525e4b4368bf0614ac3382118a234478fa9881f439c518cf2622649d0ba2fc510c25d446c5fa1a2a42651d15a314a085e83684bcbd184990820244bd410bd2a469c98b421265f849aa634e9184399e09793a2893130c69d6d0511ac2aa309352a648cc897529630ca08a913ac486189909a2f43a84c8fa1245990d565155442649d8e719e13a3d8c50612f43989789906d28c629051f4414410ce174184ad11d22417a3095223431))))
(k 7 20 0x2160aa9464d4329221b45da3655cac92f1670a311b264dda5e5642c2aa91e4d4a1a2a25a265630ac8a34549694551c4bcbf024c4e9320ce274a34bca0897a8e30c9d9234ac46c205150a309692f48d510858b346c9712f4f4ac8332644f5430a32fc52a3a05298a15c9a8e23c88a812c992961264887146c958bb0f25a84e8a31762fcb484907151505))
(br 106
(br 142
(k 8 21 0x2b47b13639c918c199e14a55c9304db0624d5f09b09355d391a150424c9194f19e21c2385961c1ec349af0de11c398b52664bc918391364189e91b059294a485513655846d410a61ac479610f20e49c9431362b49e8691ce13610aa48f65789c8610ab2bd1502a8b520c528a325a10a2554f0a646c3f83d98a1dc5683599e27a85846d4324ead83b86b0de50c3086915e1cc438b50ba4989b2442c6a489d87b5444e4911395a44ed2f2b214ac29330b5882255410770a41dc5908719e42c5328606921cc38cf1632ac23d572a21356113b0ee26ca085929257a1a33a7047053d1a96145042912e28cb09491362b52b)
(k 8 32 0x14f21e528911564e441841853d472823d8a50d2174598570e63144d8a7a4621e498a18a51ac7395e11e6780ee47ca4a8a52a562b415e1ac2823d90d25e4682d07a1144b89d10a4188f16a1743b84d0e20372448d92f08321c268e726c0f64daae20413621d4729424cc504109b60cab88d14a3c8244af14a1ac4d95602b89d20c4118a1c41c4a50ba1e41ec6b1410bc23c772ae2c84cc8308726cad0ac94a26d2b4ec2ac2c90f13a4ad2708692308e5044287312e2444993910623c8787715a10624caf11a39d3b0de0d6938cf12713a604968af0af20c739564a88f82cc47a8a49c3594921a5291b30e4e44d84d95a20ca3))
(br 141
(k 8 30 0x16310b10b0f62dac18a74ec3c92d47421a5293656c1ed2529a23a42c244528f65ccaf95b2ec9c853850c8693d4ec911365043b84884294a61d572b64988e8a614a57c4894b11a2bc0b4832723389da6e07711a4e53b0914dd2315f4ac8f826e9d92626e3d852a16204a88a2a5647d2f05d9560bb0c2498770d24e43ca7615e3e85db12156378208104ab2863d94a1562248d25609514a6247b11a3389ba5e17611a28abe534ada9e03f96626c8506a584a68950ab4ac26c932721744ac4d1064384bcaf84d8a195e55c9ba76294931732445d91e30e4ac276a797613b5149e961312bf88317f4e4711ce0910892942d84b29a3143b8950f62ec8502992557c9791e47c3899e24659c9798323e5449288129a42c42d3b17656805f21491096204958469124f449a3a27a53c959b32962b48723e31442c0d92328a2ec3883523e10a869b129421c9b24a534a3)
(k 8 29 0x15a0af4941ec4883d96648c2cc4b25615e339570874bc1f95a15a6789d2342b8958de1e419e2197611a4087d29a2760feb791f28a33ca68bb2ac85833c1f52b0e61443094b12219c598794945795916a474a392321e5282ac4886721e25cac87b166928691062b471042c8747412c8292d08733c92a5615150d0f10611a5d8d982f2b44bd871754e4256ba853443a1653c9194a10e9c8fa03d4744752d24642c9c8bb2ac42c2a28e86718a1c45691524a51485a864141552f2722349128c53c9292716a25c5585721e1a4b089115e20c5691d2724d8e70978ab20a1c49108f21c9d92509ba7639c8794d27a2ac4888325653c4a93612b28c5d90d21e2d49191d11e5281ec850914e45391523e4cca690f2bc93))))))))))⟩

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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1.H1 := by
  intro c p hlo hhi hc hr hb hs h3 h16
  have h1 : 111 ≤ p := hlo
  have h2 : p ≤ 111 := hhi
  have hp : p = 110 + 1 := by omega
  subst hp
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact one_case (by decide) closedAll.1 (fact_or (fact_or (redAt hr) (redAt (p := 118) (hq (119, 0) (by decide)))) (redAt (p := 108) (hq (109, 0) (by decide)))) (blueAt hb) hs h3 h16
  · exact one_case (by decide) closedAll.2.1 (fact_or (fact_or (redAt hr) (redAt (p := 118) (hq (119, 0) (by decide)))) (redAt (p := 105) (hq (106, 0) (by decide)))) (fact_or (blueAt hb) (blueAt (p := 108) (hq (109, 1) (by decide)))) hs h3 h16
  · exact one_case (by decide) closedAll.2.2 (fact_or (fact_or (fact_or (redAt hr) (redAt (p := 118) (hq (119, 0) (by decide)))) (redAt (p := 129) (hq (130, 0) (by decide)))) (redAt (p := 99) (hq (100, 0) (by decide)))) (fact_or (fact_or (blueAt hb) (blueAt (p := 108) (hq (109, 1) (by decide)))) (blueAt (p := 105) (hq (106, 1) (by decide)))) hs h3 h16

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1.H1 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1.result
