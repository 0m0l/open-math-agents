import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R2.H4.R1.H4.R1.H3.R1.H4.R1.H1.R1.H3.R1.H1`: the innermost unequal reflection pair
is p = 111, the pairs inside p are folded, and the colouring extends one of 2 listed group(s) of fixed cells.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
The reflection step (`foldM`) reverses every lane.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1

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
    ClosedState 111 238 ((Nat.lor (Nat.shiftLeft 1 110) (Nat.shiftLeft 1 112)), (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 127) (Nat.shiftLeft 1 118)) (Nat.shiftLeft 1 116)) (Nat.shiftLeft 1 135)) (Nat.shiftLeft 1 117)) (Nat.shiftLeft 1 129)) (Nat.shiftLeft 1 132)) (Nat.shiftLeft 1 105))) ∧
    ClosedState 111 238 ((Nat.lor (Nat.shiftLeft 1 110) (Nat.shiftLeft 1 130)), (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 127) (Nat.shiftLeft 1 118)) (Nat.shiftLeft 1 116)) (Nat.shiftLeft 1 112))) :=
⟨(br 102
(br 141
(br 113
(k 1 0 0x0)
(br 103
(br 134
(br 100
(k 7 23 0x808548978b64cc9b86d0eaa48a492a1c44d8891252644acab9374d45285989b1524944e8a5145265411762664dc438930ce4bc808ab0b21c43d8a914a2745995e12a23c40857aea16e294b30fa9885489541c20a2542a84f25611e2d8ab14a2cd5728e4cc9b90705d2bc4489d1325084782d88f2cc5d8b71244cc4dd25092908254790ba92f0f64dc3e93531a98966664a48598c20f23683694214a248690654744fd810a548511)
(br 164
(k 8 24 0x2ca0b71d4508a91562cc2dc670b230c2948551c545ad2622a2a296b15b60422c1424083b9121422c90a2ca51cb787d19c3224e96e0590eeab96208a2c45953728a184338da28a599762e65449794f0b11663084c8b62a233892a8a5857103693551c515652a25bc2465da662aeb9899a6e0a512ac4966b1853c752ea544478a914f2244cc5924656c8e98128a25eb0897ae64fd7b08f28a604a88f61160d20b258852912ab8b310212a308a9062aae1ec490ba8f6368b992f0890924d94129e8280ea588922a56106d262b28978b733a45c8ea8a8082c89989211e2ec5299522492a420af0ce2c5230ea5e44e85b0f6162604baa6a5b4a796326e2a2909332d629507)
(br 188
(k 8 26 0x53d1d5cc2cc338970e6ab84b0730ce12c9514a095266888ea0da55cab09531419c9d1860ea5890704ccb70f609a55913474398c31622261364987b0e6274618ea2949904951d0e62ac991314058d054aae2ac25875186294589071572557f16f09515751cb296e1a439849a02574559071862c571055a222c888854a6641c9293528a30d630810ce4743988f2c630c4e8ab2140dc59901282614b085b20e2c4132499331664d8c513a132174a914a4fcaf0b193722628e99a3a4fc2bd352ba30c9796505ba3a1a4bf9711252bc5457330258d610af1648904e9361749286b0ce2cc3888f0b20dc2bcb12ec6044cd570bb4bc548672ba5b42c93124a4fc24c6920e44521)
(k 8 32 0x27423c5b8850a9404298ee24238aae05b2dc9892112a25c4d87306723c5587d1020f28089d0ea1c4628a510a30c5d9261522cc5887914a248928a9164123404a90ae2ac618c51764ad2d03e8952dd331750ce604a289d09d4ac5053311d1e4629710ea2543892110a34830c5d86190ac4871266508246485412ca584a8a3a1dc978790ce54c24c584958f619c5097f11d2cccc963202254a907b1d45293f1765784a84d51d16e56c9996313651ca910a8391115109aac25d45885912a2ea988b28b723aa092d11d089a3a36aa2cc82dab62860ee6195306d162ab8a8a220dac78a508b4b44a849226a38811450ce474a911d4cc99))))
(br 144
(br 100
(k 8 26 0x27a15e3a9332de184a88a932215e10e5991324c3186b156088a7a514a68a92a64aca78752544986b1ec0e69b87510e4d8488b60d22e89291a11f292548ab85b0e65981a482ab62451115763c4445494a22247c571362ac8f0591372ac851121561ec16c8f09b15c9e93520423c2b8b32ec0672cc91859a9e24c5487b1365bc2ed3304d8ae57aae458478952b610a5291d0da60c494a913d27456caf04988f55c4bd110ba224408852b51705349353c4f51f0721262822daa220ac68368ea1164288b89c8675249993a15a958a793308b2cc2d91720a21511040a2e4d818c8b2244451309b13c26cbb0b32669788b89b13a57857a6e5b84d8828f62248b93516e2bd07)
(br 84
(k 8 23 0x4bc2dc4148f8998ee4fc9289b30aa49354e44e4a989b12a5dc2689122e22e3493d16a3129189ca6ab1823c91256bf88289126a8389595e03396e9c9260674e57109184396e2c4b189b09511e3b8892be544268af5249a8212268e8598474b31dca19331260ee4d859a562dc1265b91226a8f88e9892bc9f89555c2448b8515894749aa5a26a26e30226eaba6a67499847a0e44c988b525a53c6e4ce9a545c2da9a99d4bc126c28d23025052520a25e2fea0a3ed4945141032aae8e95d16b4149992516a2ae5aca99172cc54d3514118c228b711720454c578f620a47c8e95d27e2bd2f5e4ad)
(br 156
(k 8 33 0x4f4568a54448f80ae568d219c14f156488672ba45c25cb70ea22c5a8ad95e29e20b0a23a3895f1794bd1113d4ccc689d0c2a9a8f847c978d248c8e8915141c4a526a4a85e4b693516a4f452a2247c4684a926614c50c522e5884d51126c5bc4913f0ad0ea5049589d47c13ac0892a3e9b8b58ce15e91891a7a2fa8b88d11130e19c8b8f625e48d9d2a623e246c0a6611f1c44d93311a54c3d84116e4c4491352c424d6f2cc22c348a282ca3e244950954ac4d8492140c30dc5b9232bc5286312226c47a0e16a0592ac339170692d4208af25424834a0e294928b112f4ac12aa2925166294b709528a4949b1332b623c838c315e60c338b741426c5885d11648c528b731549)
(k 8 31 0x13606e0bb4f42c9a92be58ca6b0257a3a4bc2696b27e23ca989d14a18a2547322630c588630ad18f1452b4c092a22c23a5793f214ae8a5045aae2dc898632a25d89f8ba4bc2b53508b495790b108b4752d08b23a998588bb09322c9108516e2bc2b88d18a30c978b10932b51f05d93a24c529024ac2eca784589f963224a993d18a1dc95aae186db92f0851244bc7b1234dc2569785da0a504b30c308f2cc5a8c51162563da2226e302aba3a29e4748f89b09122497b0e2829281128e9168384b8c2922444578c284e9662c4529761ac2dc4e89114a4488e98a12f2ec9b09141c20492a7a8b84754d11e2ccb581ecb324447460497a56ca84894a186d28b512b14a474c515b5143a93f25549))))
(br 128
(br 139
(k 8 24 0x18d0592d4cf8250e6235492ca2ea3d89515a1529889c8f22469b88914f1c4595770a53241e4248c91866c4bdb4a11e2546c49131a2c6b28a7aae5dc124bca6216e2c4578ba9662a45b14f27215254d3113d61c445951875b44e4ad04aa723c856ae25dcb514128658ca4a6e28e524499572f20ecc55744445285892255c6288560455c568c099224415ab2b625e4d299913d6344f5490854ac2d52f47453ca19470af504b896519256cb6957061aaea48a4a462cc4e58112f634bb8c49752ca8e8814144e4b28479495e4ce83c8b514a2dc594492e2cb83d8b74ac408508af2cc54cb19952e2474a08812b61e58514f2566155708f1162dcc90852ea4482957527253ccb952152166cc89784955c488892b545)
(k 8 25 0x15a548ab11e1264d89712b1ec19c771022ec0e2499830a61ec4791626e16d6306327e2481921ec6b2c6958a1b46144429392f2183475495142924ab1a2565ec4b8b70bb4fcc68861414fc7310544c978c312d0da918959472724bc24d232d45142a44b95a4b42dd490b70e625e4794d176ab8958f61163884595721422d8d12f12a214d88ad2c6664c49390e24fc3c9792d41165ba46a985cd2b292292478958ad2845251f12b1a423cc695358ca68aeaf2256449110f21c44292227a16a9582bc5089312215254d574fcb78a9a3e0ee958528932ecad0b56244fc2a5570ae47c8e92d11647823c8b51c2a42ac4792b2621ccc48a6a3e2ee4e5110ab44d3f0a91dc670a926e2bc9c8f60b6514b70931570f612440a2247c9194716e2a475cb791e111192254408691262a4a2a7e30c9191d19c791570228a53024c4b191f624b789b12a4148f0c0aaed386189b51cb992b09b2dc0dd45524b3))
(br 130
(br 139
(k 7 22 0x13a4e43884e912126488a50b731456816ea295a548ad9622926197317d126578cf88f16e56cb30bca8ad8854850a725b4b28498b35256f0b29795147915d17956c4e56f3245044d854a560772dc8b18655c9a95b5ec122959252b61b4bc8a1ae655c64859634244a49472ae4d4c6a2229249481)
(k 8 22 0x9f86b14a1dc578b118a26c3d9071072243c94114f0d29c84e8e247c5cc5788b12251c58855a3e24c4e52b0b715ab2813664a0e1125b88f94523d4914506d0d256a7e0c9144d19330ee53c23d632e20a2488a9a0e2ac588a496e15eb797912547426d2b55ca913923e2843e88912e1dc514af2f62dca08a4a4ac4851c4394223ab297704bd3f0fa2744595d2669c8458f68884383d9362943b88d2de5784e4a154c1b44891e2a28f81ec371111445791f2a24742bd452661dcbb9a32da3c82bc3d937144b683da2223c5ddbd0ce5bd791355042848f89d13710e3d83395e28a478b12a406ea39375241522d8919162223d88711e23a49895893514c696e12f21c9b91d28265cb79253866c42dd7b31a18d23c514c94fc4fd77624b3))
(br 142
(br 139
(k 8 29 0x132214c3b02ab98d3a24dc524524bc8c312a51cbd87119215e9bb02694baab60a9494a4ac6141634c09b134aa99b51492decc858d414ac1952f055d855252d09e9c95d4628855f424a32892b1a5d4da99925ab88504b8963604ada6a0ab952928c526a0ee96975192248929712d4192ada8a28a31a428995945f412aa497117116e5253d302a998f0b55942dd890c94bc54d8326a29e6057b054849922a998f16a524a7a8614b4f424aa9af2a28a7a5a28a9b94103daca124a78c51252d5630c6a92604b2a8e9c85a8478b706e6845daae4d4428a795728654c7912a16f1ecb29430de9c89c9790b5494b285a92a1258d05b3240925f58d52531)
(br 149
(k 7 19 0xa38338339261ec488559164b442864a22c08598ee2ca41cc69852e24c4a0b2e1520dcaf1472a25243b98d13255d4f14d192265ad0634bc15e548599929b8116c08852caa485992212420e929522c652459a8a166649331340ca458a1048aa24a84c8ae124790b72662ccbb)
(k 8 25 0xa12ca479450b76044bc2d5312824e44bc0853735a1b4319a7162284c0a9229255c9686f51cb30ad15450413d51c615392a4c68af192514514b71766b54926e1c456a4a0f623c7505ba4a448be8b731411e1532dcb330226d3929a2b423d3714955c23c7726625c2ccaf2541265a84515e16a58965264254509374445242dc3b9525cc2d9710955d45a9a5147514525990af15a494baaca2ae988a389712252511027a6e6486f4971472a4a1a7214210e3381d8b62ac4d89509ba223984395e5984a8771122648b0af1571dd3317b17b12aa388b165292a2851d8128a1e44c8a955c2553324c2845795b12a664b284a9255250706709b266284a91661362d82cc6723c5d89707b0992848b0af2dc19c2bc399524bcc89411dc23c935444e44e4a894128e2c25a9524ccc8a5a9a885)))
(br 139
(k 8 20 0x1222eccf8b52464c45692b4f45952d15d12267c458c526e2e20b54f56b17157430d4753c9185ad4f58c67d3f0952ca274b19ad50c2d54b4e414296ab61314b55706912a18155cb33244bcc097f35258c958ad18a2d4cc895a5a40898859992624be97518a264a59470b5594b1b1a1575b4529650a787b574e08732865ccc696a29e64898ac62cacf8995242cc55d8117730250c959632445695d0c914451c6486e186968b28d62563d8aba922925a85a97b4e535)
(k 8 23 0x228b6a924c4265510f24e451d3512b26626ea482565b8a114a2b56526e1ccc913711f4cd3912b0c34e4bb86512e5a8998b50c929234a8e16a4892a0ae30c2486920455c3b95f1ec4d44d4c326626c4ac7b2469798915715e22c3254f2966a4cc95131a1743b94729a19c11ed18370338ae2ae2ae3491306d114ccaca2ee9789e8ea648c50712d44ad390ab9924e5314fc14f254c925e2043b88714a19cb70212723d83242bd7b5dc256d9a8e4cc9b82d96e26e3d83c9472ee5a83eaae2a21ec9e897b0a114a39651392d56b0b51161ecab1269a89f89f94713f4dd390b655cc30648454f42544f55723c55d6507d12440999262c48a78bd99f624c69572622aea69330bb68c9582956d2ca4cd471654d42d6ab8b727e2eca393500cb1a92598a394f26e2652d)))))))
(br 101
(br 91
(br 144
(k 7 19 0x45d81226294c523e126588672e227414a4492f11f13d45c9d22658c8e8a492622e4bc970814dc25c478da0772745889e94a2490d1a25d88f91d41c474a908915322e112978b318647458af21524995a23e53c58858a2e54c979331334142750712f12a45c1484931539)
(br 153
(k 6 17 0x15a25e5249189305b54c45897966575010ad26413a978b120a54ca0a7249424d3703ba5e2c4b38ad11224caf8d12a622d4710d41c112689762f24e51d)
(k 8 29 0x2921b45681b57b13a8b8a5058a3a48cb88932924c4990bda924084b9050da2ecd1080a2e3444989916d4d4c492d24a3c8951471515ec5250120e2ed0d05da3a4480bc4782948f404c182316c45c6f0be19c4b86b2be2bc4051f2262244995209d18a2249392325a1dc5290d45c9b88691e4d4a88af1494bc2249513934453c990992a68f89786b10147ca91012cc2b651d1d2ba54c9884ca1a2a58911d21a8385d8a493a3149691f2ba9e854a4aa28618a50c32648994f11228e5489327a21a4a82d8579766885296623a06e5d92d12a5157105da1a4e83ca62292b185da6e1765691f08b0a945c4bc8315f2cca29792a61668f84b8960a948d4314930c48c568a9224474414a90940dd130d124d0111728e4340749927a47c28a6a0bb45c6291f1664dd2555c20222c5986b26e28e628bb94f2028f86d1a213249af62ed11)))
(br 143
(k 5 22 0xc54e42b4890d62649687520a34458855a02494484a91394fcaf12210e5d86328e20445893)
(br 153
(k 5 15 0x274ab4bc5250d11a2244bc808ad2a4a9883a46578811162cc9b947)
(k 8 25 0x24c0f2628be274278278ae166608cd91e60c25821d5308612c52a5e1432ec5086b1bc2cc7307927e34419c9d11e13cc30932242cc1bc9312a344ad0c51224c85695220212f2225d91a3449b9350d1274404ab08f2c415740549434344990a5186448ad84f4872ec5688926e4953f02cd2f2462c93d23a12454d3912f30c3496f112628434589563588e911254458979012a448c14c2cc68a468087315b30c5485251d2729a8618c55ec54cb69752f24c4b892d2462b43c8a91744c85985d501524549392940ee46a2229215748ca18b31868089c9452e2504ab93126a4b4a9861a3a31492a7a08b4e4ad16d17062a725c4b186915a22260c4297d246294bb13d2c454c56d2329a44433925186314b793f14a13ab393712a5fc48d392c6a484a9062ac2555106f2a5212bc23aa88c522e12e2bc19cc526a15e54a422a69f862abe22eb28a7a8e15e3145153f43507))))
(br 84
(k 1 0 0x0)
(br 93
(br 91
(br 104
(k 6 16 0x525352421265a83c9211a4408a4a0247c14624a8a15a4289ca5a15a25e3e88122e2143ca222724d451895a22624408691648689a9122661475244923e56c558a30b21f4a291110221505)
(br 134
(k 7 22 0x10a608c514a1261bc45c3798212756c1bcc12bc15e36a6e0c11b52f12f1495052109b8da4aca9895a42a889589789d1063b9462a2808bb860a5e9991222e51c3699918a2149a8b112e4c44785914a18d2051115b2bc525212560ee808b78c14cc4909d13625c529352224ac9683693523a20c3289714a4084995e22c939171e411e28c93222204c9)
(k 8 32 0x112514a1981246644b69612625cc2da5452f12f5bc2788f2be50cb19311860fc268a7ab6a490224c1734bcada928893d2ca2bca09250bba220af29263caf96d27a0af505332624591325658c248c315344430c5cd454bc30aa084795e30c9e92f2c6444c9484102a48ad1262c4b293d24a5dd672d615e4ad2d47c809270891052225e48b16a12496a6a2424d5390c5116224498a316a4d4568af1624e493a3a1e4a3855d2113a314928a526a57c4846088e88123c3797526aa48428774145048e92b27a4d4968695949881a54940423d11062a8a116368a525a9c83b8a98c697823c3ba920e29c9210d250c4906d1e411e4449d09b214c9021413c3ba424596525e21c3386f0d626c82912126568a2a021e45884914930c4e8a52bc11ea488b2d517)))
(br 81
(k 1 0 0x0)
(br 87
(k 8 27 0x80966978c30962845891e1bc1b48508f192274ab08522c4349798225e958628a54844981988705d0a508d22c5888715c9188908f32482aa611eb186f2860629120c43985114a1843c90a49867064a422342985929e26c3b86526223c24c572c648c88905304234444a1182618126a48a4a8aad842a02182648aba2218acf87943428a27aab8772463143890523423d010de24a55c8e95d2221c4bc96d2722743a8c525a4149aa422222e867142294b345c3044588f126485511210b321c258b11422244283495640461a3e1621421a44284493a4449c9861e42846d1452acd112f2424743492b2ee49c919370490d24b51711d55c0d28b8ee142618369a25682c4558c91669788b1a224d33)
(k 7 23 0x1412843193526214a888609662d4908444379471dc3488d085514438889a22cc908b11829c88886916a1423c9262724f52d08110a11e5a84f57d2345897515b4949a90d0b5594438a50c106d1662d4358a123d470a150c23c90a7e2c630d0508524c4e49793d2da26e4293144451cc68b528a4bc498b319c13c2cd2f163444c5040a8a11123c9f86f634438b114a2cc49a02a489c89128a2d49088f25a55cad))))
(br 131
(k 6 18 0x51c1b4ad94327e0af224c50a14ac2d8578d22f2428c94342c4a3a7a1395949509555c0d29e93a18a4748109c94d3325251d2421a4d10c1a723451f)
(br 91
(k 8 25 0x12a8b8b126249c3b92f0ca9e8b511d4d42256510a272968518934148684b83ba1a57c112869462545a94511e215470ce09090a25e3b8932be0ee578a4a5615e518b594949d1d0da0f259849a0a3022bc959510d24b417c9392f2dea3a1a292484254af58cc50ad14743451c9c8b33152512b1020c63b88ea1a1394bc4ea8e13a5982c9061e4378ad05b3246888f44422e4a85b2f24c4939370b219c2488e9052c49687718a06f5244988f0ee5982509313a3149684905b2cc588770ce9c8af92f4ac164688689125183b88911e24cbc9110d22550d04a95e56824c952922ccc908ba721e4b5404254568790c689d0c62d9920de25c810ea1dc588d10d140410e4aa5624258cbc8c915a1dc890c913a828689320b34049c92b26a58d2d0814951f)
(k 8 28 0x5a94512a27459a8e24c6293f242166404c28d10b21e449a2211e3d89090a162244c10be86d544568c9166254146868a0a9260d01095314b58808808f6624988c12de12a918850ba4b492836a0a0954e4604c544444880a1a26a3b8a290d20a4ac8e85d26a1a4508ad34421c498970ea5c43495b2d44f424d012c44749908288d404449928b8b88c91122c5210ad2724ac9290521a3153f01e4954046289ca6a272bc8991012b464a5e11112e4184a8b2344569772be4bc5887528a272a08a2a021a2828414d12640eaa093520a448909010f24bc9a99218296849a4a8f95e13f2d46088f11227481))))))))
(br 144
(br 113
(k 1 0 0x0)
(br 103
(br 87
(br 131
(k 8 23 0x1125692f2924a93922e1245892b0ad0964d88d0568de2dc439170a21fc9995316216c4693a21a3384a8ca133274398f60ee6483d84d992164438b70ce2344a9232a415712c9509a2c43d87f1361246484a9525585a4ac8aa90a4a93d09a1dc1a4ab0ce2d44e87b27229c3883b9620ee6483b892234830b7a1a2c48b8a929413611895256164388a552c12a559170a21744d95914e1ec5a8534558d227ac49392b25e46287b08929c4db021d4d684d005c5929658c8b87523e54c7116e5888d03987b2244693965c164a50b72a48b)
(br 84
(k 7 23 0xc22dc4484b24a544439490ce294458b32460224931664949da821a43b92d2b4528568ba1432b4490b28b8b111a3022dd1d03b95a8f88b94314a48c99a5e10555c5b88ba5e2ccca9350974948f856a3a4ac2c83991221c4589511a295530930f6868ab)
(br 156
(k 7 26 0x4cc50c3895d0a22ec4989b14a3253726a5141c8c516f0aa96629ca182146923e4ec9195310e6d8aa92a5345bd4526a14f45d3d2625695b2744445908549446810a3a2220ee829350ad2d46294524a29c358bb14a25c1d49b1921663d88d09711a54c5bd0536c5708b92654cc09330db4146285723a1b42c8a517620cb715322c27a4a8c513a558b1)
(k 8 35 0x23a2d2958529062ec89434648648921123d82dd253365c4b195523a30c9e96b0921643387b26e4bc4b8a70e21d45285745c324ab09b20a5acaa87f31221c248a519d31245962112a68474851921c5110b71623488b96a2341929993a0a51ccad04144b24654c3a96e09d0aba66399124743282751750cad1564bc23a4d8970e624c5396343443456a220d208b4145713a1ec9d92309d50c06e3d88b24a1a5111435044cd2f23a4345588d324494888b26d82dc888d23124492b1560931b155456d8114a5b93f434a688894d14a1d49fa922224192a034a224f4ad13a20aa692511a524b3))))
(br 93
(k 8 30 0x8b89e96653c3a8832461b44291e2342c4b51922244097d28a42c52811e5acdda2e52cbc96732e4f4af88726e25eab8712564cc85a4a4d8428ce2ac45c9d08b16649827e8f9022144d89d2d225c9c855d2f316124a299d23e58c4e82b0b78ee9c841246225170812b24b49ca9a0d24949306d112c7844b02568368b312d4951305995a8e8478ad25a5a42b4890e24e44191325e475430b11922944595125653d0d11723e08526c9d16a21a58864a3a13a2485249d1a445c4e95a1928985252f53423e8b93d0ae19c898ab4e4b708ba725749688588b9864bc96ab24749e84088514f45c8e93d524294a4a4a2b21650d0ab22c13a4d8ab14a64855a6a056a6e348832d511)
(br 153
(k 8 31 0x1630db5340b75f48b2c64dc56aee544aa85aa262a29d92326a23ea08b111a26e8e8b1a162de2dd070ab91114a5544b8c923a45b1626e26c55d050b72de4593b13744c4f0569110a91122c48b2745b0449164dc839022c620e25cab49422c858b715a24c9b94126a474a8882a3e4ed5313b222222a48c924a868549512aa978928b7222968a191120a5244d92b19224a628b116642c86a7e15614d274b70a92b42144eaa229e4985689d4fc2dc8b1374742dca7a5a062a9e62c4589516a69cbe87716e41d9b0ab4bc868a7a3a4fc52a2226e4e5131fc09122636c408751ec1ecb31072d51123e4fc9684a8810e21a45290d25a1d4294b5214448a923a27e19258c9aa221569782ca0e0ee2489fa3e0912aa2caa20d2498499122fa4dca913f4ec14a8391f2a24fc49aa62d25652d2b473)
(br 131
(k 4 8 0xb10692dca69352164446291f)
(br 134
(k 4 5 0x23a2ae9792b13f4442acc9)
(br 159
(k 7 23 0x9292f13d0b11923144d4c326e1c41129d95a928619494bd17025eb78ee54c55d3d08f4b4cba2e53c4396726e59855d2f186a884951747c918b7a9a11f23c588b518a5449e85326a24c559160ad45c62a8612e49447c912a24f4aa98f25a276448c926e50d132560ad292324b4b124149a92d29a314c69512b258c2445a8b30692b4c314d26a4b46493a16a2b5770a898621c9b8a723e95a22192156888892d22a50b)
(k 8 26 0x8f8a29162c656c4945246493b22c3894f2e24746a41365996eab85ba7230d4b12d2b42963248b1862b824cb18b32ee5fd451621d4b58ad1868f833a5e8b88f8ab916a886195623e545370a9a3e898514ad42c02c96323d6f04305555c40a6e14a2492d25c6498b4441929298513650c8584449683aa3e568b1088905216b199336c54d2f18a30c22e478b190b2b44d9432765444444aa6e2a297aae22e4588125c58ca99052ac428e612d494888ad1064e412d52cb58771374449ca2eb194d0834bc25c88aa24ac919130ab92e858ab0ce3f88894129a4ec9a94520a26c6295310613b44c298632924445891f15622c3b8c51862044192e1064488291132424c2052f32e4b48889b0670e42b5130771fc44883122324428e612f25c6495542c9d)))))))
(br 109
(br 131
(k 8 25 0x23a0b11bc49c2accb3154f2be26a414a708b0fc1bd230cb0f653c378573022c4438fe2be53c690774ac8b9432a652c32c32c8ba7a3045f04498a9782ac4bab617c1f85b256524a18695cc10654c5699650c1bd633024acb98a32dc2c48b92f29a5443a8c925650cb19054fc1649c89caae2dc8507715728c4291e24a05a13a4fd391024ac4fd3d16a6289e9161a42d5494443021464489d514a192b25e54c3f8b7ad21868684b95252c565112e63250b055a4e2dc20c21c7322d1f)
(br 91
(k 7 27 0x62849cc51964945292b434a689990d564548ad2721390de3d9892ee54c4dd4128a4d4a88a92765aca68cb16219c9d1334bc5552d0d223c19693a26272274a48b515a1a4a888b11e888339114f40ea0755549c93a5242b4a50c34dc5a9113124941ed451551fc4dd4107f29c2bd1d0b13153d13d2044756345c414458692d62a43f93911e52c55c19c56a26494a588f28aa0857a22226224c31624bc2bd1711154d1f)
(br 134
(k 5 13 0xaf33a939591252c4c48870c91128587129e4446088f)
(br 85
(k 4 12 0x444444ad17b23d1f1521cc5189718a47458913)
(br 64
(k 3 7 0xfe4bc928851266290b)
(br 98
(k 5 14 0x8882153724a55ca291d11d49d171162165185898254c39889)
(br 137
(k 4 13 0xb58b12165fc93aaa56c9d96316a21488925)
(br 88
(k 5 21 0x8e88d09c9823a9232c65fc23ca72868b8a50ca14e6593529a4945a8a32a24ccbe953)
(br 168
(k 6 21 0x7f0928892b4a494128a11e4443790a234af14126a2cc4696b13aaa83399620c32c912568f844a162d4414a928613a9791d)
(br 87
(k 8 31 0xaaa6e0bca4abf96d0ca684cd98d29a1164dcc913729c46a0a1334dc4b1051fcbe8cd98d0bcaae294468a7415450c332c325110889922944687129232c34917274444b69952fa2d29a8b514a6349689d1d40934dd252de634a68b7a222e63987f1731d42b49d111234658ce8f9712c650c26e5349294547c468499330ea444c48c314e4e8ab8f654cada722720ca2720ad30d2523c658499392cc2947514911a888abae61529189fa8619639a2e28a2949a9231fc9394d0891525bca49231353249c8aaa4e4ecca84511a504c49450ad1945294d1464e95326658d3d0b794525a29c8f2f625a5154b1961864494d26625c3da5e16b47c888a92721eca19251464bc9b93d4ac1af4f4b78b529a2344295329d1d)
(k 7 21 0x2cc4d88524a2944488290b16619647c4293a2464944996325e4794e0a745c9291f30c29cb513d1cc2b45988f2762343e89b10a58cac9490b22444498209742d1d08f93a88827429d112be5049191d2c655c8fa7a9b8859461064fd5303249d49d33)))))))))))
(br 101
(br 131
(k 8 29 0x254c31ccb184924e57c5188d2469e8b113f1943f86329c5b83d88b93524618c9f92a28c5288d12219c4f4771624e84ea5e13f29c9991d1625585b8ab1b425e3d8589566883f93327e234578871621643791616e2c49b839a7a4744ccab544266aa8832044cc099ab25595a16d2b5171062dd530c60951125786316e6185b8ad2049388b8872a25a4a494d2ae4449a93322c415630ce8f806728c8709529cad2de1a44684091730c5889d095146b4856952146414ae92527a61c6089d2de514998971525589e9694750b097a161fc25c53a662bc9f84193a8680e62ac368630f62dc539851224945891f4e4b18672a22c855a3a5a4c89791121944e4398b722c4e49d092067244810a5434c5)
(br 91
(k 8 21 0x21a21a54415e528b2344bb0892b45154f09d26e888888ce12a4cd1d12f1a42c44e8954e449d130b498924a9b94510629e9ca7a13a27a2668ea6e4343395213a2b4515432a655c3788b222494a592d11d3144989a9392b22465789307e2263797629c474408be0972745989515229d2f0bb13a47a2e0af54c3152d13a60c828c31664cc2ec2b49d44c13a569331a427440a920d2282898ce2a6b18565531866343397f44425c4594f26e51457a720b12ec8f0632a62ec830930ce414a08832ac4144cd412762acbe94549d1f)
(br 87
(k 8 24 0x15a4fcb78c31052722725688915222d1f0c349c9193d0710712943481235f46914a5686d1169e82c98a1274f43698d11614a5d9120bb1122bade13a224c315207306f0590d2328a99234dc4e966224bb2e650c1948b1862545491a0731761b48f90e2344287713d3146745c4143b92f2b211e2c93b18a47cb18c30d14e42586d1525885995311e1cc978891a222cb188b95a3d814c4689eaa652d171171ec11a8ba6e63c4dd351524ec618b12464451d0891524dd5102a4832753308314f47c4b93723a214388c511f444ab0c524e2a45454923a1a50d)
(k 8 29 0x1052b49c97111613a1a22469e95f4e413d712b60b301a4411cc9325c54c6d0f630caf95a06d24c29c8f9221ec6185717c4f46f04994e12a608770de49c3d86511a122598c510e4582b42455724e4b8a52aa5fd0b45c15a18a9c89fa7a50d1727648caf94f20a13a314c1943186b89512ae9b85693911652c3d93720a3f8aa8a52041272b50b15222d6321a16621a939392ac4349c89ba2e5882b48593945c4e885a4e27e55856aa22c452d7121a978869461171564344b9632a652ca747420aa989d1564f48590d4cc27447cb182f07b1122c4438ab24658ca587f4f42c48b29c5190d12647891893a1613f12e53c3390e47c3181f91a052a7e598de0de22c8f1a213a4fc8104ea7a4984ea161261bc24c9d0c642c5687330425d2d45c44c1dca72245650d1625d883))))
(br 84
(k 1 0 0x0)
(br 93
(br 91
(br 139
(k 8 24 0x2bc1451948910a0e43e875304344c316a24658861ad2089515590a291224c3053d0fa648568754e45288e8813140972248f15a204cf9131360ee2489e9a25fca78b7b3a604495992c6a982056f4bc2bc0a6578ee29c528c5102525370b6a924e4648d10592b51114510a2c63b89320a4d48889e98a0d2968af2740a6578498b195a614ad94b55cbe93528221cc989d1691928994f1134e42bd372de1022bc4b9860931949c9a229c204498c313a3186195344411ea986f10e64c5386717f2f69689d4bd1f)
(k 8 29 0x9790e53c368a716a294b18c328a0c14bd4915149ca08b123a0fa648af12611e24c4e83f0ca2bc368852245042a2a089b20a4749192b24e624478ab2bc1125789392f1dcc10892942b63b8b125630c4795128648c5793a15e1825149d24650c33992182474338712565451100da448594dc8295e12e978c90fa2043391114aac8928c52926244287d0fe304a796b13a444409260a493a9795918c2660ee2bc894bc959514b468a1a0814dc69082912564928b102ba0a2c8bea6a2a2a086922c48c18aaba6e8989a8ab256544116888a4a6649458aa65e4aa93125a6244484595724aa08a0a0a292619450814bc4bc9596d20a116328b1192ac868ad68f88895315313a102608713122b4588890c95051f2d650ca2a7a12f34539))
(br 81
(k 3 6 0x4dc770c65cc4793f)
(br 87
(k 8 32 0x10e2953756c928c310a5bc08754cad8e63245888d12e60c2b22c41c9571254f4be9392222b4c30b611a2b9352d6478d11971a23284791127429421cad0368438d2928712aa4d48f0c93044e9660ad92523c9b8a730c3296b06619c4e8b312526a8883f58c0ea2b4529112cc428de27a1944d8ad1123249312f0692b54305713a62a2e13d2cd230c127a23c8f89315a45824a444770da2cc214a54bd0d11d23e2b551042a5e1a49c96f11a4f48f8b12ac25e2cd1f0923242b86f08f30c5592328649c4bcd118a4e486a0a10a24c25e869052ac568d10934dd33)
(k 8 26 0x22d1f11f3046183b9430619829783f0c347c378b311a0810d20ee4bc2c9691260e4494828d24b44953909347cb318629e5898229c4d8d108716224cad0c50ee4492e10223e4486d1a225e3b8c910e6050b0618ee47c13a3492e3444090a16a2922c4539352cc3688b24650c268851021250ea3484746f1dc918b511250d3d0750a72351105a8ee22d1f0939666483290e2224d8ab95a24c8f45c1928f9352824749c82caa648c3488f2865583055719230d0d))))
(br 87
(k 8 28 0x58827255c959792a22c89a91229cc511e52448cb141c1dc604c52dc3f82248692b28a5e4a487f1064aa5e11e3485704e4593145ba2221a4981d4ad1265a4419352824ecbc92f2a24349d20a075274479992d22c41814e53d22208c609252821ec8e92f2862c5370c516e24d6f08f13a555490ce1b4b195945c4344908894e4bcb308927a4e4d108b96227a27225e41c274b745c6c5350591a2b5aaa4b42b8ea0e6a2859a560b74ad1102746f2224a8838ea2143685d02eaae4992d20a0e63b8349a222e5b85389223cad1111112548309508511a1dc4787f1062c9568f88b83a8390612245388f926544a691e274c9)
(k 8 35 0x23e16e0a496e8b86f2d64eca692f2e258ca290527e31442889274a892516a4b8a309d2a28884b90e12e4145194e2223b82dcc543414e2dc8894524a2d42c86d1461dc62a7a33828ca721a858b184b89145c9591d21a1632dc4988d1364944e89127e2149598a42c8112709525cab044d390750c658c564b110a2725b86d11226c25a2e28c9711749ca88830b74142dd7112627412e8b94e2b424d1d21a09745c6723c13d2cca288d1122744a94e28c8699223e1dc27a14c498671464b885244449050b354445c751063248e88108b94e3250b2560fe568871a2434628e61350a991e4fc978b10f65389c9a25144e86725c4184b90e1b44d88f8b12ac2748516a0571564b98a0972ad0b00d2538b10921b48f25c688c913c2545b097204868ad013a5392a888ab10e124a28244c54344e5730ea224938538c527e1928584d1562224788755c6889c962518204a32dd07))))))))
(br 150
(br 103
(br 136
(k 8 26 0x21618a07f4349909191658c5b4ac2652f1594dc164b31752442ccb52661061662cb8210d664998b536c13d564b196536c36caf0f20e48091d0af4ac31899a8e0f2598bb0859322753f085a7e45ae22562a28691d28ec289589fa1a25c568d215e2b44189b9b6c4851cbaa1aae8a590d4d411412e4ca6e4f42c95721a1e4c484cac62bc2bd2b1762cc4d49d45c1421dcaf2164744888691609d2bc7b16a23c6184ac2988a50c4987312e5844189112b1ec594ad21615e618868854bc26e569632ae8b91d2644dc30d0d1222bd590b515e30d5d08f21a5d44e9352c213c6e45a9332564097614226e5a8b72cc07d1d48e917166132208ad5941044c98a10ab089116f0a451d7510d12e245010b090a4355d0852ec4aca10c527e5a8d2b484b8af02d95a2bc5949d36c5288b0c51225586197608b0feb28911869585c4752cc156574591162cd7506d88b91e4c43195d1162296a4d539)
(k 8 28 0xdb0a98ada5e63cb198328e5fcba9652624dc71a3a30a2ecab93115e2a4a48e314a4d4aa8c54e49e89d45cb594d216266a192b10248c9f9251470830b10c54cc57a5e30c991661125d85d9330d260453c5d897aae4dc5988b0bb45d6908b1022c44c8873121761b93750c9285db322662ec590a512f55c91ab209d2ec6708908720c918932fe50c20c8b2bcb71c328616e26d571242663a8525330891062d9324947b15216514353caf1452ae929334ac2241d4959329f8418544af4ac5d93358c1a42cc2ecb114218c408588b2978a891625ed08db0bb20c5489f93225ea185d96e47a1a14336cab8911120ee1e50d1022cc1cca915722c21a45a460972dc54a3e21aa3851c60d1d286ab88529a2ae5692323e4784bca952c2dc579372d616ea190d58c435130a912f2b455ca388b1263146d94f15e63cb188726e4ac7f4fc23a54a161132a69f9374e501))
(br 113
(k 1 0 0x0)
(br 91
(br 128
(k 8 32 0x11557286534558c5474428a30e21f43c8a714714e315372662ae2a4ad0854e44e941246294db112153524cb2ba13a03c95e2a4348a75a414a6d8fe4441e54f0999b6428b114366453c57b1212e338249469783b986152918892768688682cca90f264c21d430b258ca095d03fa1a9199613a348a31124e5270a922c48c2040d26da1a62ca685927254c5586d95221a68a5e0db55c99a6e11ec78a314158c5a88b44c2944e88f16a2c4174628b520454d392ba5241dd270d148ca686928262421a5889d2462b4a691222c8e9762d22cc6d88b28248c549494ac0812b4224a53321e423ca90b52acd108ead2959890af4e454c7713930c25e5da6e15613a998632d65346196510e4dc8995323a20ca386736c32c45a4e11e25c2a4cb2cd1f)
(br 84
(k 5 15 0x6514b45ca892b0db51c4983524e494528b515e28c9e89d)
(br 147
(k 7 25 0x151057314a3ab228e4c92b182494a18628f62249d86913109945c9a9860c3564599231822645389d2aa64ca19834bc5544ed5115129c2c56126229e8bb128686292f44ca080ee448a510d3152f11605da1aa3aae4d42ecab0c14946d98516a34443545075544b094d26e58c95a924e49e91f)
(k 8 28 0x889b6264928a70ee51c4596f2ba2245d9492561761762268887b1364e4a39230c624c8f14922416ccb1394f4538ac8cb31408a164318971128e88e902328204bb49425cb317b0974dcdb45c18a6d9460978b2264c89314444994914e558444db4cc4f4c889aa6622e958538f22ec4593a137314cc98918624c588bb1124e4a48b35841852da28c1c9394441847d0925843c93d1114cd652a226411e4d5392c4a488914a688a492f3225ecc09752ca5c4b496b5140a308b52d47112589690cb29650c3b92327653c4498a2ae5783b82047f13a136588f2584a08c0a9214a214a39122a630c8985b0941b89783052f18a449462b21e42748922c194d12a25d818a8b97613a8886914e2c428c992c250c314a1986958b08389125942ed112824dc6888b25626e6d9514cd0d))))
(br 87
(k 8 29 0x12f16686855880a1a6588691654c32d3528626a224a32762c20fe3152f5648e851a5626e9c84e4d12b42029185b23a5489314114b1562c41a51d0f22941cca297347ca88a915a978429414e4a988ea764d423e978b528a28c4391d48c32d3f2c64ac939591826d895932079126624bb29223e4d4524db1268e865a622a4568568931822a49a8cb4e44e89945c56c3c99f15b55cc48688b49012fe1d453ab636c598b498a4752f0db1245a8a315326a196628ab27e9c8629160f2a889944410114a098aca8893a28c5a8b14e4452c222c4c8ab05da2e3045a8ab13228c5928a224b49491523449391f4f415d2ed3d0ad976868492aa28ca28b51825243493f1120d2444c31322b4445511b64e45491f494162868a91550b48f648c588a3404b18a936c9582ad2f2ec5252527626a8e9591264dd33)
(k 8 30 0x23c68a6e18a40a221e4a488893218624cc109798a474cb0ad1cc5254503c97623c6095528e26459869186868a904d9764485a88f10230d3d0bb10222c2f8c51125244789914a222658b30922a43f91f27426e6291d10d56ca294736c0592924d5391521ed1d18a1b66093d2b258861844976614549391b62b48f8aca7a9286592f23e2749e8ad11219630c6d94513a5d49e8ad23ea0a1619603283bac64d4cb1861a50d24610436d4923a23c8fa4e182b98584c314a2c48929a50c32d391364f45686090d4ac8882b44c8c528e2742650d1268887b1691112cccb14952c1948f05da224588893736c23cb523e1492ec6d8ad1324d51d12f0b4a3a65a8a23a23a65a4e8b8979612a250c9596307712f30c6594b45cbf88f1272cc2224c92b1769f88b95b52451cdb27247d2511d0b128621c4c89d36c398a321a494a929c32c5d901166124264db22255933)))))
(br 113
(k 1 0 0x0)
(br 128
(br 101
(k 8 25 0x1490a515e1491dcc323a48c1ec8b2621b4a8841152868a491a2042ec528275452de174508ad0a5434b308d48c29c9108f1b42cca909195e1b4b10b322640829caf5ac514a78bb1164354311328a8593f12f11e31a2e0ac8ee2a50d2ac1668b8a713a22ca78869865445693d282474348ad902116a385795628a9c859a4610258d0b112438a389d246414b58a28ca2049f8ab2c257429454a1a1fc898632166886194947c1861864086b14e2cc458630af2ed1708b62c4182c4d15843447f2c611e5588b9410ca5444093127a2ac8ea4623a9991303f8aa94910a9785d8ee4e9650972940ccaf0a520c5384e90e15e4584eaa22d2524c503ca8a52424ab219f524b10ab95244c8f047a92d48174828552a51d034a3a565851453450d14947cb7)
(br 84
(k 1 0 0x0)
(br 69
(k 5 14 0x898832c24cc318ab0a496e9185b9a216e3b8a127e47c5990b)
(k 8 31 0x57416e0fe15e4b8b5254468570ba6189109791e58cb12268b8aeac229409d1a45d897162294649131228b95a28a3245298b2e658cbe87f24650c3794214545c851490ee9b8254b74ac1a2254b718c0ee8b897176538478ad20c48c89a7e0538ee44d2f066474b589121645ca19230c9292618a492a18c2453b09d12a3385d9421131dc8e89114242c9190a18635a1a16b16a2444a92b1dc4b85787f2dc7b0d10c310e1922949d96e254b181695e0924b8978ae8686193a23c5693927e5181764ec8f12a2342995e2d43186b08f1ec418b107b2ae2b49c85728c9b92b1b404922e3b8692dc438792a21745088b90a06192e5d91e1765693f2041a22544e9512ce9786894642c408a496e4e48995604ea923486d102314958830692545695f16a244524bb27e2345285b90e1341fc7b0ad96b21a978bb0de294af0c332423ca713b4dc508979462acb302726192b59c5153b28e4c4828ab2dd1f))))
(br 130
(br 109
(k 8 24 0x274838ab11a1a4ce98f2ca494b791d1425142b461a162ae988b7a822de9d8be841a8a304b78b796613a6192526e8f8a8a7e04495a1fd1f0ad474958670ea304b596316628ca190d2bc47492a2e15b1962dc1fc9d22e6294515e9c82a2628a52b61e49c94715aab82744c8ab16628cc515e2b4cb0774ec9f81e4c528430c850d23256105b9391fc1fc8920e0765192b15a28e32c6287723e50c670b722c48ca392523e2b4a186f6142ad3f0ad23e9d88fa6a0fe32c434998ca17c9c8ad23e4fd5f11f21a25c9985b0be9b8339230f620c598b79465849989faba4946590d15c5749a90d2bc2bc8f952135534858b30d21ec919392862726596114228c23e9a8afa728383b89c9964ec51941216ae86590a0cb1fd0d056a3e50caf274a7)
(k 8 30 0x918518de5889294e4d45151f0a723e9584c95a0f25984c93511e0b68695d2565b88593a1634345798a1460fe8f9921429c84bd0b2fa8b84782c4c495e16298852ab28694527e12e6086311a03c96e3b93a164558911422b455ca18a396e2bd170af0ab5652b17310a16e9599209d224649691a40eeab86928623c5692b27e18c4ccaf0b715a6197329c2dc6892512e8f85bd174e447c45cc12cc1861512b2ab96e21c9593f2be2ac771a24e44b88f28cbb01e4c143468842a2e2849f86923e408a90bb11725c3f84b8b75f451d0b2a213a9989da3e0ca23c589a20f68384e8d118a4748596f2ac28e8b90b2b64c49293323e41c5594e2f6514408992162ed6102d65991347cd126642c6285b97629c9ca6e10614e5d9311331330ea5b8ee16e3382dc991641fd5917345c1624c9a21762629995e16e8e8538d20832dea895918a1d50708711d2656314723a25c8b9372b258c3490b13a4bca9434cb))
(br 143
(k 5 14 0xa7514b79630fe42c339411524cc5d8b326e0fe42ca08c12662bcdb)
(br 154
(k 8 33 0x1511b62c20929865089d0f24ecbc9492ae186cf8a4aaa2cc132aa92532c5dd6919b0a223d1d06da92998418912a5510a74bc614b497338a524ac99b51430c710b12c614e62aea86892a62324a68ad1514e48b86ccb18af853996999732fe19650853986186584e1a921bc9d83ba7e2be8b94f4341968691e5045694d272a382a5512c29e853c55c9995e8694114e05998329c8ba1a16928a45c998ba8a2344479411dcb72a2978ad92f2a2918690439662c45b8a32c64cc4f5232821a444996534569392ec2dd13)
(br 137
(k 3 6 0x25e224bb18a5442dd17)
(br 71
(k 8 31 0xc316606910e5399614c508b194f2aa4f42d87b11652cb59730a64ec29ccb286434514649a927a4fcba9731a214d5b0a756410c5089914a448630539863f83b90d07701fcadade4bc770d24b98662cb145c58cab94327432c8314623a5484bc30c868ab0774bc59a923455b0b14e44e96b14a5649f94d2765045a89515228caf05b91713a344458a1ab212e5997613c318a31061ec538589322a4338c94c432c548a193b2c45987b2b2a888e89d1424bca38a31222d4434599622a49f82bc32c8b152868a516a554ae93112a5cca715a534a093927a9181228692554507)
(br 85
(k 7 23 0x2d45488b41c4ac5251d31421d0b0cb20e5bc8593f1a225c918a919c30c910af4cc568c910b1962dc9d13b266a38629661629884750708323a63cb793f15a4ac7712a21a5994d13f1b64cc858b34945655d0db32441c6491d5244594e1a29c8839390a75253d0ac8a34345b94d091304474810d24ac9e93915a5d941)
(br 134
(br 109
(k 7 22 0x162091264266a399624ab1949246162448a4a3a132378c90cb0774bc6491d24651844a860fe9594e3044bc18c1623299609929c851613063ba8e2c2999311475445243b89d2b245c6f18515548c97abe14a6888ea565b8618b314607b48c8e96e50c870852a25644cd4953c25e5392b10e324598cb29e508858b4a3a2c4a48c941c4cca88379515bc649474ec5e49883b2be3244cd3b0c94bcc286722e564af)
(br 101
(k 7 22 0x15e28a2aaa894e0692bc8314510e2949716919c2b69787f16214e919332d6204bb097a8a1ec9d8c30d22642052531415e2c8791521769298f2d619caf8a2aa24ecb710b1514cc629890a95a4409491768e82ccbb2928b8978a722e48c3da620671b31dc6095117c2443a88313216e998c32c65247f14622c9d8a48aa9528e82948ea5eb9848ca588b584428950ee9f83b87e2921fc5b88b25c2ec5ac7f10425e3ba6211668829c5f45d47)
(br 87
(k 6 26 0xb710e5543a88b25660c3487f1522543d89913a29c2ecb120e28caf84c4a491d56cab87b146176c7a5e16e9983b94a116255230414ec648b3)
(k 8 28 0x9f92b41c5284ecb48a12564fc3f98622cc50a892a494a712f1429885b879304564b48972a24746492b216ab81762948511664cb19552aeb29230f64ec8e9731828b8a90970892dc9d8c9182254548990f641d4902ed2f2dc4589122e2768589d14a2a4508ac8b4ab624a09210e448a39321d42447f584132b292b4c4c313b36257cbd9552d24c48b88358c5955112f41c2ec8395f42c3259329c28c858bb14c0a72dcbb2a24ac8b85193a58cb590b09d2843053b13f41c3d8c619b089524c897d2d6564b1b065549b9510a60fc2594f12e45d570c50c92ae12c198570de1ec890f22743189112a4fcb18a51424ec8585ba0e2a445ae63b8538a122e41c8589d182348618a885387d14a1943d907276315490bb284ab8ee2743c8628d23445488b2c428c306a48a52dcb188b0e21e4bc94f0b72925a48514950c2dc972a24c4918a14cc1822ed492ae1e4a88a910e284b3))))
(k 7 21 0x1752ec31987116554ad94318a2643c8c11120c54e49b8a131e32c5054f15e6d92b10b5441552049e8830c62645189514e324918db152545455242de0a141c5b98a4f49d9b61b45994715e2eca4ac24cc2ec579a2282524b1)))))))))))))
(br 96
(br 144
(br 115
(br 143
(k 7 22 0x4444989791b2a462d930de112d289516620e9f8aca721064784288dac661829c588fe0bc5e88f52c20c9705c89312e4ec3d89d26e1fca71862c48d8ea116222558812441066193914e564aa8b3296b58494932721d45e88919c2ee8d9630b34e4b7039a0e4dc558a92be45cbb94f12e5bcb188b8ce1ec8988f2d62dc9f09d088972554a7888ade244a993e29c1583f1332ac24cb11112dca284f49f4e42251b1862b25e8a92ec2ad27)
(br 153
(k 8 30 0x1e51109f1960e6a087f1465394b1114e49382245393e5d83f96a13729c7b09c93a598970b313e13e48cab8a72ec27d5325a554a09722a64ac9295728658caa89109225c9386517622c9c8831661ec24cb92bc1162bc5f4429ad29e5649f1464e51108a2ccab0ab296282b796312e588889554bc4e4b7a26044d51664959a72de48c9b94125a5a4aa9725f49793d4742749b91d2be2ec558b12a49d82b2888af93f2da1dc658b313a259762f24089f95f29c2e85d8de25698895a824ec9784bd7917214eac85d55450caa94124427c3c8a99763a85da3a26e4448384288316627cb90ea20ea089d13f3265bc598bb54c6584ad5949454d4f23a4982751114f24c599a123a29c5555925e4ed3912f2c5051371132acbd139256474af9432c6524ab849a22196408af92a12a3a8448f62f449495a7e35c5249f8aea7a2ac969312a25a49595f2c42ec970814bd1b)
(br 92
(k 4 10 0x8d93f26e194ab8970ba49ca08c3)
(br 156
(k 4 10 0xd20b42ea2246c5594526e47448ca9)
(br 172
(k 4 12 0x979130932c64449589520e4bc9d88f10244d37)
(br 158
(k 8 25 0x35c2c45049314e14e6b858ae61261c8a9896162598208f630c35c5d16a11246c950a909363c7904f08329c8145cb188382bcbb11e28c2c48313a1769f94546c2ed4311b24c2a45daaa1372bca724e91841c932d62045593714658d5f16914120d131431275ac5152530e63cb788f1562dc409132c64f853a560bd224538710ea1dc4b82bd1b22c5a9231662544088f1371262cd1713e57ca192729e44d1d04b8bb11e3a822c4fb2a20c1123484119b6242aafa52c20c7513f4ac9d05393e3291d0ab17466c8b96614e4a84a86d0ca2042914b2361c8398b21262048d8f213f29619c8da92474b54444753b)
(k 7 29 0x838930ea25a8d8b51560de4e8499224c4057a6ea098b3666843b84125a4495f29e4c4928832565d854c4a97725e828751e40bb414a91272556b155524254b315d2f40894ac318791461dcb796b2ee25c6593146d1d10711624c5494e2364145e8b3174106b1a7628254d1304149d0ba1d4ab82d2961cc890ae46c249252f288881)))))))
(br 107
(br 133
(br 93
(k 8 25 0x15217445857d5724c851571864bc9194d4b4504919332624b46597f29a18c9392f2520d42510d4449e81148115a0d41297d08b15249812a7a928408ea14523c869692521d4bd02597a11e4291733a1962b87f0d21bc32d2331e2743a92d1941264ad570de25e8692718618c8ba0a0f22a222c4e8411265cd452b24454f0bd0c32242e85486a5e40c6449726349e8978ca1163a89d08b4157512f29e24c2f8590f249c5388525a45c5c8753140de24c9e8ad4949192913a414b1)
(br 147
(k 7 18 0x618890398892049794e1025684b9b614e648409522c423c6d864a761e43d92f18611e18c7327c11e27ca29732147f22620e5352908694e4943a88116a4f48389115a20c4ad4514525c25d6f09715248c99a9e27cbd08113e25ca687b0632b4a29231861b648cb120a31432427d4514d4a48692529ccb)
(k 8 24 0xb38bd27d432764b4d488f14373c2be5389d55c59d7112d5fc112478fa27aa68b78c313a0349622f5572222048f0372e422c6da1a08150c4194b2cea98cc94b14c1e4930bd27c24c7652f4a4970db22e5f423d571864344e8cb14e5fc29d5f08b24c378ce10a22c949252be45c7f0a98aba9e2ae6183f0e627c9722e57c3f92958c50422c4f89e9025ccac8c9126a587f25230c888cb0bd4bd0725648c318ac94f04e92e9788112f4941264dafe57c2b8ad16a2e4a98628bd06b2d4588459b60732d4790b3ada4bd9312f29a50d4b09d1021cc4992a28653483b0e296af8a9097a0e9293e12e1065487515a32c4e89311612a3146f19c09c3189f29c1925250d0be12a4b88b15a1d45e84a90218a958b50a72e4a9aae08b4a48e93d35a1536b52510a0f25a94d2be29c9685889355c7f4cc2865041f97327aab97f13e57c55caf8b522d13)))
(br 153
(br 134
(br 98
(k 7 20 0xc890717688841d1166c9395d2e60a34455f15332c2dd5709723a2dd3b07717616e40a5e2de09527d112ba228e29372ae52494a8225e2544083b25622c8e9690fe4fc670cb12e55c9396229e23aab92f2221724285b9026d824d5d14e49c408bb0932dc6d9b123a2e5231291291152d)
(k 8 28 0xae8b92f2664b48c91531cc5492709313eca8498721342742509f16e58824c951fc1c95a4952fa4c4c69712da5451d1074a40b113a5b93f25464a5e23a15e548b717a4bc2f4ae8635d432d2704a9189f89faea1fc978448de2ba49c630951542f41d13e12e1282f29c1464bc5883baea4a84d0c9274350890cb2745888a15e6d92b0a706d8ee29e5b8af1969791d1492ae13e6d9266343268eaa212a0db16e2a89327529091a828385795f12e4bcb105ba0e5d4a693754c96aaa0c6a521dc65931654534b10975449683793a36c6515525e2041a9b52f21145d4b92522c4ca9761514449795529a25ea48c91724ad25))
(k 8 26 0x8e89785189525e8d86289d2d49696e2a42d4bd1952c4648ae95324c9d8a99b60a31765c9375d4049a7aba8b544454d4d1760666289d2524ec9796d2822c454a7e2ae1fc2e53f44c24c55c6d8a7152bb96f18a114204b70fe4bc5891b49424c23a54c730ad2044acb916a25e5388ea7213f1cd3d0b92244b529129575111622764e93e172136254cb9264a48d862a5e2b4548629761294dca705c9390ee2b4cba22ab84992f494494692822c44e8de2be938ae824d25252655530af48c4453d1231bc16e17f254baa46ae84f90aa093f088a522f491a5e282274b141c0b10b74bd290932bc9588b05ba924bd5327e83828d7316e4e4ba8930a64f4b893f2de5f4d599d27ca19252ae5345c91d1b64dc1b6ababe4b555))
(br 148
(br 98
(k 8 23 0x8b81dd2f12f46c27d1726e0952bd4312b14c4dc6307e5b84d14d36c9f8a492625e24cc99452be49c8b91b27e36d07083ae6ac82bd1727e49c49828a1a41d230979172ec4587b13e2e4bf9072961345a8a728640896a260de224918832961f43c87b12620e86917123274538bb11320418d1b32c48c8b89d2262ec5a87d29a46c46c5a96e1b65888e9729c89393f0ea4e48ea7627e29c4f49f2b25a42e52d29a46c5a4b714d4e4b695503325e5d8398a996e25c4996d29a0a25a9172462ec8d9392bd11)
(br 90
(k 7 21 0x27e8889708128c978a488b90711e4f4088952bc2dc41c7712e36c36c790a4538a32f216e4f84fab258945111236968578a30e4444b9060d635244b44ba364dc28d5501a4bea92535954f45745c96d2724fca689510628c9e8b16140d23b8950a250d790775141a44d0e20e49d12744c4fd3b)
(br 137
(k 4 11 0x6586585891e2dcafa4e24c8891b17626e9693b)
(br 162
(k 8 29 0x6d93a02a5b92723a32448c08128c9195341c8d93a6586d8952bc5c860c13e839125b43d93d12e6594b0c346cad06d94646c5b8c30da1bc5c86a0ca9962dd072363283d89b15a4ac518972c64fc8d96f13aa19390895340ae254b71722b46d8c913625c5d08119628cbe88b16e2a4bb0af29c32ece9632a20949596d27e4f42ed432e657c6588d95249cb78ce94e25c4f86b25e2a636c48d2713e6ac46c57186838cea9a08a8e8552f418657c8b99933a4e50717a25c9194d1764982f4b68ca9693b)
(br 93
(k 4 11 0x10650c959732c6126a592723a28c4e8c3)
(br 170
(k 8 27 0x3fa8209f41ccb27a1ed270b7a4ea79532564dca181cccb3328b82c61ec8928c5d0cb4744ac5b0b711e34841d271d42c45497a26c5249194d13627c9e939127254a705530e26eb78248830e6838938fe0a72550d0448aaa69392bc41c4090d29a4e495828d0715e5b9160a4a4e83865849d6f41d2f26e4b8a79370a492f246ae8b194f0fe27c9c8aa5785392e2de128c187a8884a8b112f02aa8657a2e2869b95329a15e95897b260a6ce8299495fc22e2552f2868e857a72a5825e57a22968a18a188ba224e4beade20e8e97f10d22c1a99329a48c93)
(k 7 24 0x11b2dc3d8c30b727ca594315d2b45789f926117126caafe4bc24da52720cb15ecaa9a13e4dc6bd3f12615d13c4995e25c9ca220cb1264bd1729a4e45bc93a0e8e86744dd5d224d295b2c65e5b50b715261441c935b427e888a912e4bca683d13a5b48e92729653858d2324e17c49d2f12f52c24d371168685785484195e5b8932964fc24ccb12e126be95903248cb117a1432bd3b)))))))
(br 158
(k 8 28 0x177125524658a9860cbb4dc2a6b789fb265ed17146326649670bb0bb28c458af0bb23ca1ac62a64b8bc94957430d391532eeab89b8a31765f4a18815b40bb204c553d110a492d2e6bb96216a5d4caa6215355c18a9c8b145c5d92347453d270c4a865dc3b9532722bc5b89309ca925d92d1b6152918a4992a28314cb1231945a8751264b45d93a2de54d410b7a4e2bcc48892222c4b189726e12eab8a32d253caf89d4ec4ac4ba9a1575f44dd1d1b6312a993924625c2ed3f13e18a13a91a4e0c517665a2e2a65052509b94688a260752564e8a9a8611e5792535624e91854a8a14513a0a98a13a408a4a7e0e6888bd41c162578578813142684092332c5c5852d209abb848c9d30c2c4b50f212e3485aa5a186ab8a486918623d410952a448cbd1922de1025d8af0d25744786f15a2f4648c312e888969494951b)
(br 156
(k 5 15 0x829160ee4e89faa623aa28bb09196e8d882a4a524c51054ec4fca70c544c568a9)
(br 168
(br 100
(k 1 0 0x0)
(br 98
(k 8 33 0x27d050ca49c890f220a4092b2465cca093b33a63420a9b9255d4d496d14f5742bd2d1432228987729a112c882dc8946c4ac899272be4fc9d89f22c22429e51a0a44cdb0930af564409550ca838659891764e88da8a10227e918c296d23688a922464ec24e1b94d0c64fc918bb0bb20442999224c889f92d524414a69070761446592d24a4fa1a1ad52422cbb15728a524409912244455f20a2d218d0722649caaa3a13e2bcaf95715d2dc918db0e62d44e8790732464bc810794744dd2d11d52c4fc4b94b1024dd130812ec4bd270811264282bcb746cb9)
(k 8 25 0x971861641b45e9892ea104958f25f4b492d29a10210aa99128886512524649c32a1a2a4435410852228d85b85ea46684939530a94bc2b853d1b5244995f2b2a285150d26257c9788111b52488888aaa2be8983547409b48c4290229c658971222b4c49730ae5649f83c9262bc8e94118682846c20d7722615c5396e49c8b03685b93e24c568912d21d50515744c4a8aab3a21a5e92d0caa3aa482250546c4ec6d96a20e5543e8cb276114ae89725e1941bc5512f46c5e92d2a429a5aab220a24cac94125a11ea494d494b10a30932a45392d2822bc4ac8b0ca1b4b914921a5343d89f0b14bc3a90520e24c9d8cb17229c9d)))
(br 93
(k 8 21 0x11e2b49f91323653c0ae5389108f07429c491131dca79020925784092e28c0ca8b91b20a58891a1a03364ca9143226504a69570ad2868b92614345c4e8812a657c2a45257b2de49caca5e25c5188d8fe24c1bd5727eb381dc54a2e444ab8b929231451a4a13f17a1d4ad18a27e4485e98f13a4146529e49cab91612706f55ca7a46b984288f093314be95326e57cac91d28a2264bd4d1621d48b8c2a8611e2a42bd451468d83b8a4a2e9290508912628c3ba225b8a185e95a4348d9111170f29284293a414c3)
(k 7 25 0x3c93f21a514504a292521a49c3d89726e4bc5051d20a4ec8894d1114b41462964988311c4b93b53c53c632e41622c90d1dc50ca09591075141e557222bc8838815541724fa260b92dd1b049102534a291d13a555490a596e27c4455514b24c4a99f0b925c41c9d0791941fd130c621a4453f09f91632ca499313aa98a995527e45d370af1cc2aec49492aa50c8e9692b249c8990713754cb11110b72bd1b11120489))))))))
(br 109
(br 91
(br 98
(k 7 21 0x9989989f2aa4ac28c4f27253426d5127a2721f81faae0fe3ba2210a275171572221e43fa0a22e08153c358771061fd1116c52c8b08b9164151f0d2a6e4a51300de518b1102515571dc9491311327c97886a7625ca484ba2e4f5270b7a2218d07)
(k 8 29 0x5c90549c9993d09f08511127c9e93b1520855554512758d2904a5c49585d49f4cc22c451410d22f51d0c34143b89591d2c64dcab2244747d08b2d44e4b304f26c4748f02e49f0c323a5152914345c8924657844483a525c4959390ee4b4ba91d08f12e4ac9c92723a5791320a11347d330fa2d4598ea11615244aae0ba1d4a308b14d49c24ea784f11e45d1311128c4d85547541c4a499a5629a328bea8a03f9124e447aaa1944d88b15220ea2a7a2564e4998a325e13c4f93d2d447c47d27414554948851132243e89b28a2668690520e4b93a17311d27248d4923e4b43e88b27658d171062a44d84d96a53452d250599275bd572a22529989f2fa2c650c918a9136495072a64ac4ed0d13928cb1))
(br 81
(k 8 25 0x8f15641450c3e8b50fe1e51d13a4e49318a27e658b9a5e27e888b916f1269488292948c958a283aa529389389d18a4bc2b8932563b84fd0b22224e9496d28250cbb89398618629253cc791d64c4897724cc182e53f2224a573058a7e95885a5e0a0a52314c7a4e3b93e8384442b8b91966296b2be4e454862a82574a289d25a31e55d3d0a0aa24789ea4635217c97a3a1564bc431514349d8b792f18a4b49d94b1269484f8af0fa2e44089d0af15d274dc2c533)
(br 87
(br 134
(k 5 20 0x27d5511a23c4b817c852765f4b894932a54488a3a164648912ee5d4a295722492893)
(br 153
(k 6 22 0x24ca89bf2961262ac7327e4945486f1536b44449f10524a4b49e953256bb8a8a824ec9793947c4d8970932d48e8b1)
(k 8 29 0x22d6f16a5890510a5f4a28b906511708553cb986523c4889f12527e5685997315a39882aa62723b88b1968f84dc3995327e1246587747d3b16f48c958a582c9628e88887b2fe2ac9594f28248ca994523a414ae8772b652ca1aee2de56c9729a15a3586585f4c308e926324ac84b98650543111414aea2e5fcba97713b2c41622e54b49452d530ee4ac9194d224296244969390ca2d49893b24a2e4a289b0732b464a2e54c5983a8fe5342251d173166bd88ba7e5dc91a5e2ee414a28b92ba2a48e87f12e24c94aa2024d5516a49517256244a8839a0a13d24cb988b0e64ad4514530c112828b525a4f55308f0e63b89c8c92ac2aa4c4a594124ca28b32724f5370752c51f05bc751665351f28a26c959372a69783aa3a25c9d923286ab888ac61431628b9631864ac4f8912a21ac558751664dd27)))
(br 143
(k 7 31 0x9398b2e22c44e9930b95344194127a5144796b25234e62c5ca162a49793908341c52c930b620e4589fae627264c449752b6544c593f15223c4a45594f32ccb97726624e5c96d15f4944a50b2224ed131cf18b29e564b68cb1664f485892b4a4a453d114fc1264453f6dcb58c327644cbb92f29a0dd5325a13d26e89802a0a1b4999712564bca59115bc2aaa69250f254cb59372724a42d88f25e41c7727cab917)
(br 153
(k 1 0 0x0)
(br 155
(k 6 16 0x35618a2b44895110727a588315072868e97f0a595a4e43795116a94861a4e2221cc9f0bd4349d8628c34bc5450511144c97)
(k 8 24 0x504589632624fd6f42c8894327215a1629c8852c64e8459264ec9285f09d49c5c52f13d0de1d49c8650f62c44498a23a50c5695d25a2d4378568dfa5a314ae9453269784bc8363c30d1111104593a65a72072b18a2a7e94849d295fc4bc4444fc4fd4924e8590d1224f8549362ac27e65858cc1a4e24c9f4a42961cc26c932c660c9593e49cc518319613e4995333a50cb104e93e1d4488ab0fe2c452493306478a584b9620ab25d290b61d4bd24612e25e12524c9f12932c8890517a9f8631295bc5448f07f12e8584fac65dc91ae617a2c44987508bac65fc428bd29e17a4189325c23d5b10b18a6592725648d570bd24e51425cb52a24342d5291722b4c341c12f18694a4e24c9d97325648c8890522620e2cc9d0974342cc2b10713e1eca289b166b195f0b622e4784f8ce0b525c8b2a62ac77)))))))
(br 101
(br 131
(br 87
(k 7 21 0x1745686709e3241cc2249785d2ad1f27a1dc488b11462d64a8c184aa3e124929862a68d8948b10de8b82669c9561fc219630f21748e8911461cc3791731409f4a49b9412de4e55325e1569987716210c398998de2a68b8ca152194338c91862b436824a2e24451a462464584191d13e2ad0d0b121a19c648a911645ca7)
(br 83
(k 8 28 0x36e1cc951bc3f8b128ca992f23e25e9981d0bfa16102978ab2461fc4bc6349c2544e9410de1dc9487911224c85031a4e5e89193325e49d5d1511024b84a8a4aa2868628c9124156af92f474112414ad2824345887d0ce112428914941928594523a2749b95324e0fc9195210b49c3253f2662f86192f2a69c84ba961862f48e92f23e52d1702b47324c8e8bd0fe49c8b0c32aa5c49c9a726e5acbf8952b62a4b184f31e60ca592f0b654c8b8b18fe24c9f)
(k 8 24 0x58c8b0498fe0cca5a662964342a5292169f8c189987f2a4671534dc4cca795627e5cd5f05f45cb5819c9ca66152a785194f4fca591703c5ec9f83318a2445585f2141fd9f12f0854cc4b1862e64ccb191d15230cac90524a194488274948ab3244092528a8584cc892f4274949450969e8519620fe8f8a298a22d270204a913a46c9ca3e30a555290de12255852c9360c1ad731534742184f98a17a2a48311723e27c9b91d18acf894a5e2da13e434ab0912042b91109f2f453c6f4cc23a55a4e1022f56312923e6184f9290de30ca301ccad4fc4f8570d64cc868448ad34a9489ea4e13e6284993a1454fcab09f4744fd1742c97)))
(br 139
(br 87
(k 7 21 0x2352904f27c2224f8b30de8f8618f60e64183248319429c8f0c946c27c911291921bc82a3a4e41bcb589f24658846815a468de50c3c83f25a3289114e25c478548e611aa991f04f27c1bc2a4568821e4b891f08d5e49288f122554b31252c4829760e21bc1663293e254538911620ca4192309546cc5)
(br 83
(k 8 21 0x12f0671764783f1431bc18c5f08122c12a408f625252c3242585f0ee3188527c5884f8770f62c4c513d09e8ca50c989765ec4a4bfae68583244f54149d230b791e42c9ca762768f93703191d2625bc1f92f0ee5d89f0ae17c3d8204730be47c8287b52cb98b1246a984bd1d059a4e5d87b2724b84b93b0de12c3253f13e4dc8588f081244930b59290974fc649392aa6cd1f01e0bc1cd2704f2ec54d1d2765cc1f85d8de0c64f89fa46568338ad0918aa16d3d0ba0962b49489f0ee4a847a0a2c4c3)
(k 8 28 0x14309317a2b48889ca3e45844a4a24a8590516631459c13c9289624c1b9131390654956f0650f293889aaa0891e485111085104c502ba2649c5989386e1bc194410c61988984f0ca4e931127414bb0598920cd370572545f41265494320a4948893e5cc554c514355c3151d12742c4a4224a08e6194888249110851a48293a174ad07924415c5991d2161942144a95a23c9297a044a3a60d2918a8d82a44f0f22549d85691a4946183c98a41493a720de50c8d8571261c41049d0d2164478830b31f453cbd09d554488249025f4938378451e40e85e87d11a1052509293e22c8507708b1bc5d0379132aa948932b424c59a0a5d92e09d2ecb1)))
(br 158
(k 7 23 0x12542cb58b5a525142bc5e8a70a74fcaf88b13f19c255331762528594109544c2de8993b49c4a49f892a26558489271761b427cb31262c425c8112944cb482e94e1569c87931449d4547c3b847d6331e24ca796f3365549caae05792a155444c52be2225d8c91794942ecbd1534cc5493924e55ca294147d370a728a918ab8c547454d1b)
(br 185
(k 7 23 0x5981dd1d434648910ce2ec4ec9d0bb204a285fcab42c28a858bb1464ec9994b0c543437ab6176192859392c652c49d1d34e216ab9870ee4348f2a625e2bd2904593a2ec558b113e1bc949532b455d1b09196b28a97a7e0c5434aa89d2a64e44f9592fa4b897a9e24c88913)
(br 87
(k 7 22 0xc92ecb591f2b24443f8a34bc9f85991f1625ac9f9432c614c9d8a327c4dc4452923e252b59453142c46290d2ac5646489995693811a4fa22a983d8b129c6345892929253c88a3a1529188f92930c544548a71765681dcb128a4944dcc924625c62a3613e1374451f10a514aa88893315646c478a931e8295709720a21458ad613e23e6195a20a5d8670c329c28a25a4e13e4451d2fa29619c3b88fa4e4a4c915924e9189d92722c89)
(br 141
(k 1 0 0x0)
(br 151
(k 6 19 0x828558bb2522144cc9f31a5c465d3912e0ee48894a3a2464a54516f2162c44f9292b42b55329c30cbd9672668884ba6e21a9f84b88924654c6191d0ee53c8f)
(k 8 24 0x2249d0892ad0b10b4ccb78618ab1dc2252903db0a868ac861a164e462881286112998bb27c2745584f90b4cc278bb252568858ad16b1dc44a7e09c91117a4f8ad0ad2769b86f1564b826e4fa0a938a692511129c8b28a2260af8c549ccb96714e4faaa20ca48ab25a4ecb69454a44a42cca7137276494c59292da5049725a51493a7e09f1592de49c5994522624d3f0b620d4d1522d6968c920a2d692a16226216226b194b0b622cc3a9a20c4ed3313354c0fe92a6e29aa28a70a993e0f29b94128a2ac3790b2d6828ca0ab414938792521bc9f963153266889391cc22c9c8458a718620c4993e4785991309990229a6488f28a1ccba98f2d620c891054dc498a996b25aa789b8a71162cd1115a4e4bb09f8de57c599392660e65d88b55d1f))))))))
(br 93
(br 91
(br 139
(br 148
(k 7 24 0x27c1a51b25e49c615412b6a295518625a3a850485474898c292f2863c9a90b190a17b2148da86c789689d2f246c2514f0ca1a8a29555742751f08910a0b44bcbd0da4b44b59513a8888da7a14323a458a493e29c4982e885204968ca93a44c3c91f3141dcb118508518a2c457aaa51539)
(k 8 25 0x811532864e49294f2e247461a8a63c88849413e3ca8a478a791d10a409130822a62eab60ca4f4491251af08953ccfa8a30a1c88125e12e61a3612e3e84493d08230ca714312524c8885793e10423cc314e63c899494dc15e3c8c308f1943b8850821744182ea3629c30c811d44dc3c9130752bc93840a7a5141e485082174a7aaa0af23c3b89f0b618c548930ba1b44f4448ca588969570ee4e4929132aa4d90511b0fa4e49785792f25c4f98a03323c4986d12e1c46288910229e3e83a98613e42893a5e0963784789715224cb10c34144d93a13d1122055306630c30ca712627ca084f9620ca6286193a09d54c410c34144b42052544d1f))
(br 143
(k 7 27 0x2ee54c4083508a4f461862a2623c3689ea4a1741568893d2f49892d09f11e2b24a4ab092a084088897a174969414dc0f247929082274968c3282174538ea2be494628ca13e9c83b92b1069783595251418a898a9a8a2a43a83686924c1ad25089a82194bd0c510a44c9294d1dc54c450c527451481266106979111868d85e51b2c413acd8a095624c2244e98625e40a0a18a4144f96312924d6b)
(br 151
(k 8 27 0x55c2244289ba4a25226c3b92325654cac95b2e6b7857a9e1462de40b0a11eba89b95355c10a44a3a10a5584f93a24a9984dd514151110546c4146511b2e64ac9b94f2a64a4a902044b49b46c958c3544a99432e65ec4f94b0e25bcbaa8a1552ba534a288923a948278ee2bcc50af49c0ba0b4890c50ba3683b90215e1a94ccabaee54d250771f4614a917714929aba97a10ab684cd692f25b5710c2a9a8e8579622826489d0851524745185b1922f4c69114a42f52b0412f25244746189b14e4484492e0d426656c8914e1dc4a49b2f45184293e1524e92b162aa857844a2226c4e8c909f49c8e92b18a828b9a625150d)
(k 8 27 0xab85a51d09195e4cccf87d2fe5acc7865434af93924a5644349f1694a44a4c35cc4cd4d042a52c29130d49735bc948bd5043125ec4f93315e1dcc2a3aa785048ea665152b0bd1a42f53d05aca90ec278a88772f4999231232362a2a28c2a0a5ac61aae53c282ab98a2363184490527c46d491574ac5d457aa610a9c88da7a10557d2510d29294846d774b457c1e4169021026284093a2fa948408ea059204428fa20a4cd2b1053061f42288524629cab91210a0ea4f8810431155303a90226c8d97d4f421a204890410631ac8524646cbd04da522746913d2aa4cd1d44537))))
(br 139
(br 87
(br 143
(k 6 16 0x1869486528a68c2593f29658c4a4530ce1862c43a89755c27cb912624a4148884997a0923c99b2d62c45989723c55c8b)
(br 130
(k 1 0 0x0)
(br 88
(k 4 14 0x18655d232361b4c289715226c2e8b1a4a27c1c893)
(br 148
(k 7 18 0x2b8b911e3362983b89f1448509217a1e44f91617a27c5988f0ee3a84d85e8de524a70792923249188b12614c479116a449c12a7a5042fa524979395146507911627cc518908311d50d4915a4e43158f25a0de8888f09b24c524c313c50429e59d45282564aa91a5ac978ad25a29c2b48d98f27a4b45152f2f4315110656a43a85151b3245d)
(k 8 22 0x324750c32361770f29ea4a4684113d22446c9b8731660d4ad10a15a2cc5d085089234b594308f3244512504f48946c4b94f22c4d92611227a2b98a0462cc1c44f0b25ac978a70da5c89288504f23ca906f24a24c2b94f0cdaee53c9398d23a5e4aa96907550c1689b86f2d6224918922a53d0412144dc5d13d2865bc97a8a3128d97a13d50c9787713619c9f09ca9250ca591b2d25c4a088f2a604baaea28a2a862925c9372a623c97ab618356c1f84b13d50ca98b349406f0e24c4569432d2348525453253d0722e44f99d2b24945731e17a112ada5a09a2248509e91a564c509f1e465)))))
(br 88
(k 5 18 0x451bc4b9432a618c4583e8ea30c2b89313a63c8d849a0a4a49185d)
(br 83
(k 8 21 0x24609d1251d43289487e6493112e0c62463b902a484f87d1231952d00fe32a8a40975174194ab8f22aa4bc34b1e163204129750ba0ea6489b13a8882e89f2140e64fd4307323c4b87710616720ca1a5e0fc5749f0812cc1a5232f40ee4095b122494858750821369e98a2ee2144d89f41410227c730650ee4c56347c0960de408e620c9c8968bd4bc3f8978c60ae8888f0acab682897a3e568568890890824a44e875114224479452f42249f12526c27c4089b1722744790a22263c3191d0ce5e49c9250eecb84095527250ca29114f447cab8ad414c3)
(br 75
(k 8 23 0x4a49b0c52344453d11f27c790791d4204c31852740f24749f2240fa5997a5242ea4d84bc570c650c41a8a08a3155508156c0fc750b32e41a51f0b924c2347f09b474828c317451424d052b42248d89e91f2b25743c92d126444aa966414428831551f4194c514f1125c8428720ca3324993a0fa47c3385b20a2143483908a1945e89ca7a2743a8590eeab85c98617a30c0d2328de2744a52f26c4112d13610218c8d07d50c4191d0ba28a34834ace13ebe8259252f447d0512530c0e84e8ea0c63784f9261863b8164948b924c164572b44f)
(k 8 23 0x1cc19c4453d23c4949b13d4e49491d111113159124858230e6928329660caa7823e92b366248e9692525553d27224c4446308959c194b91a12222349b1e41228898a0ce4449ea8649ca48ac826c814b45f4691494f426c9e9260ca4b4a79720932e4c512f1492f4c91131921bc498472ea4c4a78c347c2ba929594e45542252517a5bc2584505e15c4e92918a24c398c30c526d1113c0891d4bd172664c18978b342c5246513a0ca2f5890b924a968c190b30c26c889390ea494ad8770ca4289794311a6285c8b318a8f8a489d0ea988820ca4bc2443ba2242c565410e62b2a189b2ba474939452624e505)))))
(br 143
(br 87
(k 7 24 0x1443baa61acb784b44427d3315a23cab855d531922cca907746c4cc564970861cc558de0e6d18234ab20c1cc14d05122324598430660dc4fae60790e6bb9671621b43790515257c4f92614527c648bd2522229b87134623c4ccab19c538a2a4e0ab23656d1115313e82ac608523627c9892b2f49e8a72521c49696724e5143a94120a6183248889724e3b8750de2c45983314e24c8b)
(br 141
(k 1 0 0x0)
(br 79
(k 8 24 0xb90d0a9a4cd6f12f52c9f9414144bd450a65d429a8294128aac89312e53c9e8338a294e32e4784712730c4bc970a6166648a28b914eba98f09724d0b12d05c9129285327a19d6b06859312744c21453b4e4f4a498f25e324bb9555352910510514c0fc29a163244792f54c23c1bd4108f4bc24e82b1e24cc996b2523b8324ac8671661cc9397526250449a0a5b4a292d2525ac9ea6e0c30932264ad932febb8aca661cc3390b25e0ee1024b8672cc105274a71051249294f226d38a791320a4784f49296930caf87f252204a582992e5fc9986715544c598c51851cc2cd2f4dc4144cc1fcc325e9b91329e5584b84094e5ca222224bc5586511659c9394524a50539)
(k 7 20 0x27a398428259024bc3a98f2d624e598979292f45488f0bd0fc3ca1625e102858de18a218514938a6a623994b0ea4fc9b83796625d0510b504156a2845086534829920851252051128a5048297530c1054bc9692727a5041f8bd2ad33))))
(br 73
(k 1 0 0x0)
(br 158
(k 2 2 0xa4945)
(br 71
(k 5 12 0x494c302594e23458a4e5644086f05488b2bd0522617a8889f)
(br 79
(k 7 23 0x63c9484a49983321a60c448c309649caf2e6474c9967057a1a4449b95328a30c599921051cc539370ea25cad99363d2f044473252224444ab2561948e8b913a5152f21a64d5105eafe858a312712e4dcb183321a4fc588a35ac40913)
(k 8 38 0xa89232a46289111625e4ac459565795b0852044b8c30418a70ee9993706f56c6192506520a514c912e2cc4bc214a28b118a5f4a8897a465792508b534408b319712f2bc618ee0814bc9708117c5453f1734a415e97b0a4ad2743415914660cbc94b2824e4bd9251724dcb189730aab90d2fe2a25e85f49c9f89b05fd5114625d275cc6292b2924a56b03b9522f5530558c94bd0b0af1571a43b93914628a9796f17a21699893a6e50ca98c325256d5f0b312e41425cbd1864345b5332b63151b2261064a46191b12543482826cb3314494ab44448c46c548618a2956868baab626c598ac8ab2ce628794bc588599551d44593f53c22c2346489788b0a90ce869562b44889b05d29c4cd372bc2a55f0a954c22c570a620a598a490210a85855a3644c888a308d30c4b8fe1112465d430d512144d8a8a8a2c4928751663152d15507552463))))))))
(br 143
(br 87
(k 8 27 0x8f08888ba724793705e57c978b72d6a58a5ace29664848876056a968b892064a9625c8f112828888ee2d64153f256097166254588bd23c4e5570deb182c44493912647a0e24a11e4a89497a9382b8469662d89484a4952dc224c92562b4468a70ba1bc8882cc8f2f5ab0889074a42793927c5145643787941c2b8970ba144968569261645549691e20a3b8aca964dc9c856852d2f2ae28a83aaa58c1dd0525a4f424d2545c45cb30930954a4418b30f60f25e92b4444bca585712e49c9f1cc24c5c4ad1834e49581d8ee15a478838be4b42484497a494494598ea1124e4b707f17a4456309520a5882b9928d84b842a0e4b4398b128a2d48291b2721fcab)
(br 75
(k 8 27 0x141159554d998f0de2f25b84eb1a5aca684989f14e14e448b716a27441a222b24452f098aaea48449722222ae8b8b913e9c88ba764a44ec05492a2204ea9e4f4830e64fc9b93b28a13e2b80a9022ae968eba4a8b82b8812442c40a97a08327a614b384f27e2cca696b2da4c5552725381291a22ec586a55552414d4152c5142249f0ea534928832ae2ad0b12914d20eb592528a29cc79772761f485a4e1121065b9b514b68455d2d1256345154d27227229d2915354425253a7a22e5889493a2723a88896f13f1d4ac8831294e50717522e9d8b590b29a93ac60a72545994508f2dc9b89f15626e5acb94144e42dc4492a2451b)
(k 7 21 0x4f8b716a49429c8f2aa2d62dd0507f4dc205570b310c27c4089e20a3b939052c2d93e2ac3d8932ae23c4091b2163fa260f69d92f0b72aa29a4f92544413e09253b3224e1695708e5bc648b11264e45ba0e08216c55d3f07f5149b84fa4e16e8983fada2363e893aaa14e4fc4f89d4142264f93f15a29c77049cb71fc53a960fe2784fc7f23c23c3ea0e1261fc5548296e5892a11129c499292728b8bd)))
(br 133
(k 8 29 0x948bd0b90672249494328a26c55d1d29c10253992634b88ab92627e9684ba5e27e2d8a3222141089514c79052b223aab9251634f527093a9e1bc39893b1e48db72864bc25c4fa7e13e2d97112728c25c97a221124a43a93d22e16c3989524a564c792f0974fda509f97ac689f92612758d5d03a922474514a092325e4fc8f17145d6f044a4e55cad1292de24cab818ca32744d84f95a5cc55905102214c941c16a408932b22b464893a4a5c45193f21a5aca6896a5e4454b09f24e5980bd27d072ae2bea6a4e17c5a92929e5bc97a5612b2143253f0a725c2d88b9714bc4996b1464447f)
(br 148
(br 131
(k 8 28 0x29c348b713e2f54914529228a538ab16227caf057a1a0af29e2592309e4ac568572f45b84785707a4ac6487915a4a8a096d09e1d4558e62923188113627c5049192b10a6fc9b9930bd4bcbc93d27227c39860c1f524af94eaa8554750f21b44689f28a2d8a787509f12a578ce97a4e4154b10af16c2bd8528c2bc4f84f9632f4da857af22e45894f0b94742de4a8c90da205850b16542150d6e458c1129186f22e32456c9f27257b562b6127224589395cc64a7e11a13e29d630af25c1e85727e888518b72d40d22dd270a7324959392740a308b92a39ade25caf16e2044f87717357cc99260bd093615490952d49f92b15a4e51b)
(k 8 30 0x11729e2ac399392ce64ca987f554b589525e4b49192b0ee57ca682d453a2e2c62f4952d64e5272760bdaaa2dc45d9552c169b530a234a6a2210d2342dc8892331a58ccd87f2b24ac5698527214422517254968b509709e1ccaf9232764acb594d21a498b12bc13e14e2bc9545cb694d12f19d29c91a1a22e4e8b52764b45888a1951661dc4089697a674be97b554918c9326624b1858a722d4104a492d12a498ea015c9709320439a961dd1716e0af4bd0d0d622e05315d4b15a1cc408c925425d6b05ec9345d3929a22e25d630a1a1a1ecae8ad2b23245394d2d61129d93949c27c4e5272745a90a0474afb0a58c969a52f2a48ad2728b84a96327a5b4a6a2212a588bd46c2bc9c96b2824aca692f12b434b6a7e0b3a92324ac89f14e5e4b796324e09b525430c2adeaaa2e1ac5196b2565349c973276a282aa88a2e46d13))
(k 8 28 0xba927474a593f20a5749294d25a4ecac87922609724e0911cc3c8a490249c2722e92d192a289f92a53a2e28c292588a33125a46483a8792f429e4a9120a728c4b92612a524c29022829293f0254af29d171495150707f2ac898a48bd46c2361c4bb8572be1d49f96929a4ecaf09745c558792d53d044a0e46d2f172127127254a68b129e2ac8991b4f4b309b9072549789ea3a11ea487925a1a423cb31364ac5387d0950ae26c1c8692d445c4e4af1921d495926124a28671462e4444812dc5548e94125a4eca698525662482a1a0bd49c9f04b82dd1128a54d3727e1d4af97304f8fe19c222a989f25d1715550422e3aa5a5349da7a22e9390525e4e885)))))))))
(br 115
(k 8 29 0x54a9251ca985f2be13d4b4998af2ce544b289106f26648d2515a122a69792be5a4b127224c2241564591d2864cc618b70ee2f5474ac0a32ed252a224c9c92b4fc05f2a51d11ea58418bd2569791312f1ae3244f51d2544085494712e8f863d3302ed512a45ca7e8289686546a88b23e969230de2dc568bb2c22549f95228c9d04987727a2b44c8a92c44c5430be13d2ec48a7e57c48c8f28a4741629ea962d24a89d1734bc5a50545c0af24c8f8a39562b4af87d17295832d6916e4c4ae92a5244789725e11645c478971722ac9d22628d11)
(br 107
(br 134
(k 8 27 0x12526651ca48a89052925352306f0772dcd51891515052d1514c40da4955112a0a95445b26e8e84cd5d12b2552f14945cb110a5148888b06f00cc6f4bc8b9052965449b2b6164458a30a31fc1bc4b0be23c4b8c19671474bc494b1226414429861492c430ca30ca2344288b15c10629e4bca692d2824c49b3542254511e1949288517a22cb701bc772249d06f25e28a8b95e05b93a97863149154a88d51330bc8e891a6e136154a31794945156322e52c4bd132a41bc4e8369865c97616e2c4b0825a154772dca319628e5251107b0fcbf85d89b16e445230519231763f8aba0a16e0ee51a5e14645a9e04ca5e5ba6625c1322543296e2741f8850d625e3685b0e612c3488120e244468cb2fe22c4b8978731ec5f15d22e9f81e4ad96e174919692665789196f30654cc88812961465d888a0a4fc658972fe24657913544c5)
(k 8 30 0x31a5742dc2255d4bcb287d0f25d9362bc3a8ad2ce5344a8b913216e1eca30792144ac5da6644c5a8534b11961961fc648e60cc9628ba861ec0b7524968731928b88530c4b8589461493548b1512048981623993625c1d4c30c31e45149291e0c351d571162dc2c46b1472d48997a30211e28c4ca4a9182bd2b4cc0c69aa614b79650e25cc9b2564e4b4933106978318589068b85ba9616b0bc91a7a13648d4d12f2465682f49b0ea494888850f2136ab87f30c2968b9160b10f26192e0da898a49465da3a06316e3f815ea1a2ea78912262225185888e9463d8578be5fc22e8ea5e26629697a9a23a23a8ba5a22e9292312e574c50a3020c919430b115caf1768b9531929e9470ae9530b951c979134e43a88929a8888b902162ad94515b214a8957414444a094d0c906315e5244a95d252265112da544b495716a9e92b28a22e9293119625c898a32662a53f0cb16255c9d))
(br 101
(k 7 28 0x17606f18148c478792bc5da1a22c948b327e3244089d28e4441051bc978c92ec4a8a398a15e2d8752220de4449892d24a434828430f24e4a38a95ec3689ead227a4885991e2644e83c90241c2b4c308e95e1cc6292d0ba434b145c1e4839112f431808145c5e93f53c9721a1fc358b12262548892625e4151f)
(br 93
(br 143
(k 4 7 0x47a8220a1ac8992f11e888b3)
(br 91
(br 163
(k 8 29 0x4ad1d224418971260fc4f45f1375c43f897ace5744e92711e4142225252f04094b114a6852ca34dc1dca92ae4cc5587f0e2152418973541dc82a4e11e49a1a06525a58c9e91114624c8eaca3186a8ea4e42462752f22253c408bd12625c4bc9b0bd44c4793921421a9796911e67c4994b27a2ca30cce86930224d61272a280b52f10644ca58930895bc3c84ea4e6285252d04f0714346495725652d691655742f55127244d530d528a2c44d8650ea274ae8c5126948ab949272928869161334ad5f1392525949692524e1264b45e83333e2a4b3a3a27aa78a49054340da4d9270962c43f99f0c6a589294f51517)
(br 139
(k 6 14 0x4bc8889e8772521949b08b2bc354a297a18a8688690a0f24343e88527a5486193a2521544b87515e5744e88f1265881dc9b15228224c9c9632465791110a82824c7f2ae4c4a486355b4345e92d0af51525)
(k 8 30 0x16d1772e29699b1924750d2962d2619312265442d68ea4e2a2918578b4a5e828a2a7a2464793910d186278b792322c112584a494b286514919a313359c459514355d09e92f4742a4af186434499334ac152a894527213a99aa62924c49592d2964e49ea2223a0f2292999651925c498854b121d410aad9711460dd1d2722ba475510bd4f454d450bd59d2f25622d4f0c92f24e4a496b4944bc829232a64e48994315b5149288b2624cc4e8932ba4455f041463cd519253d71434b38a0a3a2a2a2898a4a58c5153d27215b4355d0b1a3a958af95d2924344acaf29e99a6e047553214518d50ca1d43895d09b4acbc93913a97a520f2146a79432c625ebb95322648c28d1d1574141f8518fe49422d2712e24c24c4b95e4f43493925257cc5)))
(k 8 26 0x1c4b1354598b913d444b2845a1a24c51c79037962174568ea0ee32885147292928ab91112630c588b30c34bd050770fe4442cc933141244f5450ea24c568889662c492845aba94897815c459411222ea2e4b42a4ab19230c5e8412ca4c41bc7509ea8a3145e9511525749f8f22b648ca8a1a25e3284348b92310d3152f12659485054a4e1690c41bc22c932ae2f2a29691a9474618ad169504428da11423c3295709254a2e4344fc245370a250c2b9392221d4498c95450507518a16682a660da514459231260da0e2a288ea7a8b8650ab31417a8b8c34fc99a5224626e1dd2f13652c458d612b22e1d44b95312315c61a0a5245e85d1264c49690d26656c949620de1b3252c6953282164988a912b2a6b589cafa524525571572f424d4525a30d1714521a648829561ac91933494af)))
(k 8 24 0x51c83a1a20a4b45e9225a49c849a7a4c45a9292c43a886a562b464812cb113724c9192d14729e17a3669495e1242e9051928b847afa20e2bc2e9231d412e838de15e0b65952917c2540e649a0e1245592d24e1dd2b0248750f21b494a2e3f895aa222e9782bd514351d0224af2545194d192888810b121a4e80f212a588b91922051d2221cd1713a4148992f0de544b305120a52c5dc9c92649c5e8bba561d4225411412c45454514d4c41fd25252274a392d1028f8278af04a83d8932bc24c5b2ce52c42a2e2a286a3a12a8885893622e4b91309312a4443a92d2cc4ac9e93a15745c44911058a2e4a95128a2150507f13a4082553d16a4dc9892f2725244e88909d4149692547c0b25892928cb7))))))
(br 115
(br 81
(k 6 19 0x5b4af85b4d74fc908499962fec18b716d2523b83fb5e32456c9103fa7eab84855f01d35c4f09f9aa2dc6b8c95bc2a29f8cb4142ac4992326a8e95230c2a200654a7e2de9189aabe13f2a5291062d4bd)
(br 94
(k 7 29 0x2b46a8c926a51ca59452be03790e2c4a926651c29856a8a1943a87d12132c6485715e9f86b0a92942e8ab14225c135544525254fc71892ade15e8e9222424fc6a8ce1352b51f0911c409b2bc3b92526a54c41a422ac3a89728e242528ad0fa1528f95f11f52ca28551425b854887242242528a115e3c8b5)
(br 84
(k 8 25 0x272b784a47f2c4a587926a13c95867065aea9f89b15647c4389a82453f23e438b126620cc19751494f44d48f97527a9682493f5bc0fe4d54945c26c58a621629191d0a2a920fe4fc5ca724ac9991f414d5012691a7e45c4a57f23a4d4cb10e47c55a4231222eb788509e474338438f2b08a389307f0ce147525052b66a8398931064386a90a162258998494841fca394a2a2414a3aea162b0843ad61128fabe0c61ae5148324650c9a92b23e274484930961ae1ae9085f28a4ac9a9231bc5096e2465786b92923e20cba9230fe27e828af2b432cc9)
(k 7 26 0x4fc5689b1424586b2ea2c49e95326a2bc1ccd70ee5bc2a6444a88910ce5dcb18b728a574a492b2ae5fc4d8851562bc8b4845a84e88308325c2147f13f26ca387730c1ae90848c6f12658ca5ade25a3f8888da21422cad04848293a9fa8a2842c4c30c32d45c8919c62bd170771964841dc5ba0aaf8272569862845a8772e624ca993328a2451f0b712221cc9))))
(br 107
(br 134
(br 84
(br 101
(k 6 19 0x29444c978ee4fc3987f13f06f0648f08225e4685b85e14a4e8909162d225e4884093a18c459454d4234594a3925194208632e649cb389095e2c51d08d1162989788345c4853708352c1dca3)
(br 66
(k 8 26 0x8717a8e85a45e8492fa4842125610ea88fa1214bd85051a5ea28a28998b3a268e8871bc4d8910bc8364082494a14aae8a280d9462f2e296336a48420c8e8cf26ec294b2a625e898b695328a9fa8212d2a2a0a4a2424bc5309794656c2ad3319e20c4d9aa242242a99753064fc8096524e59ca391322c2828987327421c59c0da5e22c44c00a822bc3f8cf23450451497a3a00da821088ea6690837aba4940ee2bd6723458cd5136918404b0ace52d17)
(k 8 21 0x1692a24ccd51221f426c352422469282942943f28c4587f05e484a886d09214692858c8ba9222c4896f2f248c33d411355443f9aa3b81014bc8705d1aa4495107d18335492a8258c3546f19e3b9370662a844c772826249d0d50911dc6502a89a94610e929212263b88323c23c9791a1123548096f0fe33c55c5196e28a3c89a8fa234588652264ccb292147423c4892d2de2948b847a8a2964856916928a4852f0ce404b285ba665e8919531062343992529614caf)))
(br 92
(k 7 23 0x14528c959472ca4cca99350a212c8b87d19e1bc1164287d1aa494a6905266444a093528e5585502784d116558751860da9594106d18457a5a12d28c7911a24a22ea29472ca0c42a87911a2248108509099e4594a1aa5885789099e4cc5884f18628c9d)
(br 164
(k 8 36 0x5e92106322c3687324a09097a1f4b78cf2fa17c3a9510fe30cba8c51464fc8b88b2825948294b214368672246585b91e26c3145e9aa1aa23c2911a29e0a79463b85597a4487d2de1fc4b48b1172bc3549b08b58451c8f1964884881f4368cf0fe2dc5184d27e449aa1141a83120a0ea908612ca234a68a524a5881ac4bc452144894b1462c24380d08554c1983691a30c9d0bd0c512210a908b2274928d52c240833c4dcb7484a2824e97ac2484a888b2a630c9d09d1464681021e953274298730661fc1dc6f11a1b44b84e95e1644846312229445ae60a31dc8f0b7a421344693516e0ee4e90122e294b11630af545110850851464e8830fa1643191111e18a488b114a22ca0a9e33619c3e94b16e45c6190128e154bd12335449)
(br 64
(k 6 20 0x10628c958651363c91d26249432c9126a16410a1dc26a5e48c2c8bca624948b935294215651561c41e4bd11e14a888d5)
(br 88
(k 4 11 0x15113a3b8af2025948baf22f4a0935)
(br 49
(k 6 19 0x2dd6920a5443f852a2228c4d85182f4a08550b42488b12121443865294828214bd26c242414851464b91225e6a88d1691561126a8590a35442489b244146629961794446d)
(br 68
(k 8 29 0x44412e5e8528ab88a4ac518c522e968cf0be1d43f89b0924148504b1b41b4731690ab2955d0a517a2c82944b8752ea59cae8eebc82825b953484c19652ea59ca586b20a4d49394722e4585a49686124219c8b865214249510c490a5e84f16952c2150510e2d23690151425a2948510e2a8ab98909e06f214298710ce5bc1c8a50be1247708290a6782984bd232949a94b10613caf0490cc6193a1531dc0de2141f89b5842c867a420de33c5788310e52a5e0cc8e87512d22c2dcbd0b2a5a534a8a223c85b8ab3325e43f92318628c3691e3124bc899aa0ee4680e63b9335a44b86a9561fc4789b13a2bc2c8578da22c91)
(k 7 29 0x24262c898492665bc294af0a631421c8f10608a1bca8936092c487f04393a4b44787f28c4b8bd0661d42945906f13c2024cd2f22e3e85b91122c2dc459130fe21c4b87513623ca892309e164cf05190a8e81288b2664681bccb1464882448712d2dc3787d15e0e24685d24a6648e9111b4544d5))))))))
(br 94
(br 146
(k 5 17 0x9b8b794326e26aab93329a909272d616aa389098644c948871494fc9197f)
(br 128
(k 7 24 0x2954f2a65bc2943781dd530429521a444a46439290875a4618c789110e318a98c345c1dd331494dc54c714bc16a358d54fc12296a9a0d52922dcb786911a2844494f4f55d097a5a57830c30d1721d4b0c50ab3544f04b1aa0e2284449330da2bc378cb48cb10619534f41149b88714921438a5e534279811694fc588d518a2e85b8a88a50a95d42ba5e30c99847aba1bd13)
(br 136
(k 8 23 0x2848f2a20972d423d4f0ab4749885a8b71062b461071294b68c526a97825a94a5e2e86a8ab2242d57515e26e16ea493f2565b49890a1291b46a89e2d24d4438de1290af3149b07d112528cb15a15a4b89491e214a686288529a5444508965464448cb987d524cc8ad0de23d1d09795d26a4f489332ba83a8c50e4294790c51364a4c30ab25e30c8b8af27e25c478ad90a1c494b1208f12e949492d521047a8e5d49891d26e4fc23c5aa7a5349aa263122c82b89094910a4dd2f0852ac4bd130aa1494f4d511a0f2618c5151164524b514966454d4d1494d491)
(br 144
(k 8 23 0xf28b84789195a15a214a93323148711613d45c569220452a442b122a62d4629750f256c398b115c26c5486f18c1bca508f2c61229195e2866d4ca8851434d56912e13699842ade24624619d5dd6706363c958baa664c4a6a9e23ab788e88731e44d3714114f50c94a2e2ea23c8ea922d410e4d45a8852a255c2a47748cb788b08920c2bd330832948981f8c6a98294429523c8a988f15e2b85a847a6a3496e10a11d2bc9a8ad26e23c9191211e94891a7e0ba4881994a057aa648c9f93d29a448ad12e2285b8720614a45708f2d42dc2156f31e114338a51131bc215231534fca908f2c4474918b51a4ab13305d0495d4a6a92112cc86911d4d453ca93162d2bb9372562ea184c99712e652434a622624cc54ade1625a8918f251428aa8b1216a948a48c526e4acbb93528a6d419c890af4a4569312952f05d1024ac1a93d2521369a83a9292b44a44508f2c448cc50f22d4c3)
(k 8 32 0xa4847a9604b4b7a9256c8b92b2e2448a10e2184569371b4d88691512ca56ca926297935091892e48abb5a352ba8359751451b53d0491432a58912925a3c8438b98348e20da4394d1429784b8f210e9e83c9864dd690a29572564dcb893106d5252f12f12f5a4a90c35bc5847912f2bc4dc43a7a534251294cc2a221ca90a91b4658ad2c405e308428ce53ca28730978d65488109b2c41acab0851e421c9711616e12cb88410fa1cc4d8971161a4548632ce4ac9a9232925096a31e4dc9996f1574b513)))))
(br 84
(br 128
(k 8 22 0x5151d10a4b4a099d2964a4588215174bc899330b694f2143292936a5f4999b127a2d255d6554c5258902353d28252cb58ab5149992d4e42929e8a488f4bc14d4b2260ee588979564a4b514902dd530852f12f32c168a196333c348274b7194a591316228255aea0b385e9786316253c1f93328658c4685b8be042b069788d2824385d52f162505b734613c3f94614545c1a48716244c998a32ae5055d0978821dc449772525044681dcb54743c85b9621469e8cb15e1952315705d162234579654f4515414fc312a488536a27ac299d2624a4c08c2a7225e17c4587f066195752fa10a20432ada5945788b87704649c9b93d136274328912ae5dc469415142153f0cf25e4b44e93f32ca5)
(br 144
(br 101
(k 8 24 0xa548cbe87f2a660c1414f4ae9061cc9695e0ba8e8a290214abf84a46f4d40dead9354bc1bd6f1355442dcad0650d42a222e54d232dc8527e0a783e4184f27e4dc3988b0b71fc2c49f98323a9e96f18c15b4bca79411bc45a660de26657a4a1354cc8994524618c9f92f0761cc9c83991e0d49284d4b127e53ca29171164bc9113a2a61dc588332265281bc4788a408578b72b4cf0512464d42e87927e4e43e8351024942c4378b723c18ca512c4d48b87d23a2824d48eb2e4fcb992f15a2044e94f10a4a469)
(k 8 26 0x5d33a05890e26ca31122443788128a4a44e85f43523c16eba94a45c24925125504124928ca1020b755c8b96a2251d12f24a9c8ee19e194928911022e44d88308a4dc9f87f08c03586620c20d172244786d2864e4958770b11e42249d083494b715314c23c350e65785042bd172dc9492f2460de26c3b92d1729a85b99e3485188111e22cb18b7a9e5f4bc9672e61fc4dd2327e2a248c9f92f08b33d5718352c292b7891aae4fca7aa64c44b45055b45c0da1ac489372864b44d92b22e54c8e8250842dc3586f1143c8398ba14caf15b1a41142051d14913a979370d24e415e8eaf24fd3317d4948504e84527e4f45ca6a10e5a9451122ae4289eaf210a179214870d245d1d0b75bc2dc31a66112be8428a5a3a409391354a423c459170ee244118732bcad))
(k 8 20 0x22625ecf96e2d4a28558a268c4dc630558d62263799e0de4d89e91615ea58378ab16a1966a86325a15e4cc368b52dc419392c40a2559460d628a2a2504c09670460fc4184d28622ca2aae289370fe438478af12d2b4129720de3321845e4a30852bd6728668c1155328222c10237b1e25e48c1043f28e174d181faa622ca09432dc28c4e5234dc2a62298f0b5354a188533c2ac5b85a91e2bc3f96524a20c469232c454c51a960b71aa494a09831dc0e69790a29ea58a08d54f410a53d2329661c1197328668ca088f28c55c4b54f19c10aa78fe11e26cab8d243a920a31452dd2f30251c21ccf29e2a2a185ba5a28a378af12f1cc938a3a6e26e33d334ac234bb833c97997282a296f16215e5bd6954c1b54318115e53c6596f1aa5d4490872d45a58f0af4dd17)))
(br 139
(br 64
(k 7 17 0x9789e8478a52c68891d0ca494b514932cc08659490da2d4419891724bc6191d4842846910123429489088aba414a29250ca23c2848526c20a4044f11a2ba09e909350d6a4827a7e07332c80a5e28a5089796a4acb293a02993a2025a92111ea48790ba2b491)
(br 69
(k 7 21 0xa18678b920a1fc6304f10c9f8a18de23c1fc9eaca14a3b818c358530465299629e1fd670b299ea58318661cc24250c632a6568478850e22749696916a0aea594201dd212021fca514c4888f16e57828631867294508b50e22741994b0228fe5b88f09e4182b63f8c61cc87)
(k 8 22 0x1061bcad92114a2b45a8ad8fe0fc4394f27e23c679b31630a5484588d510e0c2979650e62d4568cb27e3183788729e4fc478cf16e4e84b0a52c60a12954508f4f43a8569624846584198721c2140fc830cf26c4384f11e5b82b91113612cad8b72bc33c9d05d22239aa62a64bc26d2119e2bc569931222242989d11e14a509250e69684b423d2153c5dc6727261c2924a4b5a9e5dd9f14f162b1858a4e08aa386290e2a6272888a14fc2142154915a32c8896d4149a8484cb292a28c78890b114a5797913a61c5752710e4d4828d7a8aad8a3a4a918a488526a4043c9470b54446292f08f27a4144294225e414908631062c56f06508f26c508792dc284b29490a14b43e82896211c3287928a20c6a8c513c2b44291a1452845892d0ea48423cb533cc3)))
(br 128
(k 1 0 0x0)
(br 156
(k 5 19 0x24202188323a5b93f53c678d554ca596525a4948293522660c93947)
(br 150
(k 6 20 0x5685b8c514a104274cf0d6448b50b70a4224628cf1e434854ccf0d25c8a88ab21c56d35484a588ea8e44c92927)
(br 146
(k 3 4 0xa9a929091d)
(br 154
(k 5 19 0x15e0979534444889d18a4f4659021fc2d44796e172918448cb25e6785b95e22294a4259450949)
(br 159
(k 6 18 0xaba4609e888a69574bc204a298a1023697508b1a45450512913d204b69452464bc98aa6172578315531454bccb0cf50458a4251cae96b)
(k 8 31 0x13d05043095e1568886b0fa13ca496e5fc504cf12e1a48e8504a52e416a678ce1572949b0ab16e3889e91e0c648819842aa64e85b8a795e628579112b404f2dd530c665826ccf25232cbf8632ee1dc8985f0fe43852453caf2dd671332ae1960a22ae5c8c519642898ae62a6bc8628ba1c4568659129797d0791720971162dcad90a5aa3a186196979832665c4bba6e23a534be8a51122aea18958cb4dd450514490fa194cb0b514f2754d0e223c5c8ad23a30cbba5219655c5a894ade4dd3d023cb55446795b31a4f4be89b2da25e27aa794a292488ae95a5a42e4c50518c244814a308b9332544b48ad2eea7a5218a4f494a9a23a9ba2209d2d45b89b15a349029092714529ea3814a54cbb92b4845c90250c508af28218f14aa18b12565ac618a1a4644c9b822240a42369610af315570855949e8a2a8e49d05)))))))))))
(br 103
(br 144
(br 91
(br 64
(k 5 12 0x86978630f22a48986908b3240823b897a221d46488509b1e43493a0ca498348de1524a4b5)
(br 104
(k 7 20 0x4cc3b88f91610c2148292606312c7908215c2146906a11e2ac578670ee22855a2622618c458d60211164a49c8852561aca92d43880ca498d22143892f2b4126568ea11e31a3a9292921e44492e0fe1dc458ad22623cb112f0d23249b)
(k 8 30 0x29e45c5686d11e24c439331364a49ca821e424d1d0891a42b8ee0eebb88b86d2c4af82a65296353c58813aa799658d970761ac2c4af1a31dc4b9831a763c6357725614a9988baae28a5255f15616247834926458194968572665bcab8b122c444a52922bcaf8ab0be23c9b8932562b54304e8c68f8db96f0fe25c479452d20c28b92b15a4cd2f026c42912a795f0b217c8f8cb0d610c4787f06d24c5593725e64827a2610a12611642887063124225c10761bc18c6b1514cd1d08527408c0f1234bc12c4308754c266959172a618c3327210a22e8295a25e8f84496208f2146906a24611e4592b25e1123191f2662284288b23e2de8b92f14554c224b103b1a44cc6f0919161dc3f95e65855c8f057a4624c9491222e65a6a2a647d1312b14554c898b1a2e928a99170894bc948b1033a9e4948b10e4ac10d1f2725295211e22c58817469272524a68ab2664448f88b1623b92f14a25cb5)))
(br 139
(br 148
(k 7 23 0x15d0a0aba4e4a523a50c234c48bf95b2d658c6511e52c8e8c30854bcbb8a98a54b44b5410af2b5453521962b48e8c32ee4b4a08528e29e8b108f2d425eb6a221961944f09b09688b1364297d15312665a8a2d49c87116219654cbb95a10a8886631e5dd35)
(br 183
(k 7 21 0x3a9572226044585d34a19ca98344751366154915d10aa7857b2a2ae5a82d48525e5049b85a96217256a5a1165f45994a0a522c2eaa48a51d49fa620855242e9952ee2928e8a08c32bc1dc6715d4445754f1572929889222255c710348b5444a58450ad5a45495314a16a96981153126a485a8c90e248c448a915e294654f42a62a6b1a9210aa08a0aae4f4569710e2928a989694a62c598ada8215322cc4937326b898324a4bccb)
(k 8 22 0x4b4c3096a9ec98a0a924fc66d2334650c29e67d6d27e5c4bb89b0e22bd5312d292b586196d2925f427a22286286cd8c32a6ab81cd4329e15a2c4c31354742b43308f54c2ee3b8334b44447908f32412e569112e4344af12d2929285694f07f4b45886309255ca915311e24c8b093186344ab97f23a54c71092aa65fca78470ee1bc3198f2ae25c4798b0960de23ca78890d61dce78970a62c4a1b261532bcc5b466589a93128a4b4a4865afa23c53d6b2820c6d1819aa615ebb9572cc08ca78b8afe1cc619490cb324b5a46ad85688eaae18f1fc8f1af5141123a8a488d2a66451d3262ae928a4a86316648a9b1a312bf857aeead865caf0fe6ccbf99f31652c11977096458ab8ce1962183f8cb18c26c57824986888ad8cb48c4b48898f2924bcab8d118d64c9297f215830af1454b49b87113539e3b83ba2214560d4917153d63)))
(br 155
(br 151
(k 5 12 0x23c1123bade56c398c915232cd3b6e0872922b4bfa4652c4d9792d65991f)
(k 8 22 0x5583b94527e0eea88b19232eaa49112ee10e414a4a8220a4451f0d128a9e84354149455ca29252d48f14a4ac5785bc689771dc2d46d2261a2498bc8d250c1dc5444986f19244d412ae13643952126674c294521a544368774ac48cb789721a3189189130c4fc8110d444851514b41721e42d2ab9521523691e15c968af1929a888816a3b8852ee4795269c214891112e41724d8ea11e648549621a25792d07115299a3a17d2ee2e48e95226a1528e8571561a44d50516a29461b522c447c5c82110a4ac2b8c3162a88751690af2e4a888523e2a2829a223a574a29053262d53904286311aa082688a4ac890a92be68452859a0a2c4c194326630d250a94b44e5111112461865c88d204ad08d23a3122c42489d27223a5688112e2350515f1141dc5991329e25d93024a0a48d410891b71bc8503b83a52848c87226198a093d4fc2a460cb123a2fec78711922053518318b5052509d444cb))
(br 187
(br 100
(k 5 18 0x5c9162ae4448e96311626ca195333a60cb792923c2995b0d12bc5592f)
(k 8 24 0x25c3a91f04b9714d4a59430ce2342b94f0c34448f15d13d2d4690baa3ea2847cb10ae534a289e90e114a7a822228e88f8b6aa630c869832b652cb79434144d42048f4bc2ea4bd3528a2eac489aa9a23a5a98d24a15d2d15e1020ea5994a14129429e4597223c828671221724085c9a22d418ca914f23eab8a6ac60d22ae9fa221862deab9534ac23c570a911641440847c5f4ac3b90e10224c9f95726c136578379528e8528874bc850a893519c06924c5589e50431823467c8713cb31410ee4d482a7e4c44cd2f0a901c2cc1f12b2e51f2de0ee12f57cb18e630c9694310a2824994f14347557095926244ab8829665d4a091d25e1b8498a9a7e53c20905266214b795f0ea5345291d11c30cab9331665f41985a8d24751112912925a4149a9022b85048f9052a4c794d25e06f2a449a6a166948570ea4445295e23e27e414948ee2e49794f34451454d2916a4149793525cad))
(k 8 29 0x1865d4b88b529ac796b08b1535051f13f08b54d3513f20463ca7a2215e4451d13f5bcc186192d4bc2e2918a2a825b49984907530ca59110b34bc9593528629acd96b2be54cbe88292f2f248ca99431795b49893511e514cba7e25e2f9250bfa7e4c49992d2e230c166a291e534958bab1e57c515530449964cd2f1751d4434b112f17153c599a92d225e8e92d2b44fd110a9a7e5a8a29a331e5f4569712f256ca19972fe58cc2a0a25e9a9255441455ad4f4f42b6db94960c262ae911131474c29812fa5a4b6891a9a262a890518657cc594b12e524c198f34654c9593d2864956f027aa627e2a69a8712b662cd194f14130c57d332623b844a560ad1dc689354bc6482a4a0935192524bf85f1124f55321c15a4399625e3384d5970675045c8378d213d21c3314152454d5f12653c9996618624c458b32be6251147d57)))))
(br 130
(br 84
(br 168
(k 8 32 0x23e282434215252c6ab9352864f42e85a4872b42823b9570ba26c3994323a3785f01b51f4fc48d0d1365246893d286a285989e11a4989292f28e48cb18d111f2cc214932ba434a193d354214215574cc0f856ade4e455c3b8fe0b324c1cc8f09321c318ab8fe0fe458ce1572c651c998611dc4986231e47c5888d0e65c4ae93512654c9f84519223c24cb31360ce9787e0ab1245989315723c4bc9b1492ae3f85f28451c8f84cc568c26649a98f55ccb88fa26098398439260fc2e96f0fa0ee4288f1664e4508c924456c47d452924e49a93d1475a4149224851a299847d772b4471570a60e61ac3f88b122438b30ad234498b12725783b8999452863449793915aa399636e2bc9f868a5e2c4d88279aa1fc505651812dac793907728aa496f08f0771cc198ab0772146a893286aba6e23e266a19232722baaf8a0a6a2bc48cbba6e2668e92f0b144cb7)
(br 156
(k 7 23 0x16926c5253d2664d4439412ca32cc5a8e10a488ad32e57454d452562be282a29b12861cc4791d1969b82b52b2bc07732caf0961cc1fc9b05d2b4594a484da5628aa1811a7ad384788524410a3f9652ba92a2e13551c3388544c06d4f4912ba2744f5652864ac4ad694fc24573)
(br 146
(k 1 1 0x157)
(br 128
(k 7 24 0x2c650cc7ad21744895f2e64fc479132b632c27e438b730a5f4a5a3e25eab8a2af223ec088faea12b25e4f45ba8a32cb798912b5054905ba8a868c793d12b324978932be5d443a3a1022dd5d246077284514b727e64cbe849246174514c931e2448f8a2b026a45154927a62537)
(k 8 24 0x3d1632665b4b99452145b55d30248c4bd3f1624f455c9185f2ca5bca398112b22e48cc0a3a4cc6050d11758cd512315751c97aea28a55d7f13d47c25e429750beaba6a4869aa9b8449452ba2c45b96312650c9b93d24647861cb128a4bd3504f43d2e258c9597f2f22349f95f0ba55c32ca50c204a8f95b13d345452de1623548f887244869756242b62dd4504ea8a50c56d793525254712f45c23ecc9432da043b22ccaca624d49852921288f89fa66d885145152b51c7f15b0d147d570d52c455d3d0525331962929591f51c5789aaae6245dd6f0a4a8e9e899a5e0de214578691268b8214890578851249d27a1fcbc94a0b747c525475ac5d4a496d1aa9fad23325dcae8b31451b43993d22650ca485d55d4ccd49894dc22c4781f47715e2488b95d214224a124541)))))
(br 156
(k 7 23 0x478479251dd4918628a508a50772dc1dc9315e0e66588e95a1491dc1c9372fe5e4929bb07f244cb94131a2b4850cb222ae8318934d40ee524a593d67ca19372ba2ca2e57c9791314919214c438392e61e4274cb0ba2bc1b53722208ac48a08ce09151c4f17213a6a88b8ad4acb31490934ad33)
(k 8 28 0x44856cb19794cc51d2b1334dc47895a5e32d0d27a2ee3489116345c1e48695112b1a432b024e8590fe08f224d111725624457549226344c924a47456804226eb08672248f9470da204a8845a02604068c90795e4a10ab50445c692d20d20c25b97d1165a41dd330891175248fa562d22d254c9991f1696c4491b45e4b48f212b284a494d2040dab0ae23122f29baa24e85b8a481091232c8b09d1e4a508913a2464592206a0d21863790a194a384792610a408428aa11e25c5311a32c338bc8f225e24cb71432acd11510429a20772751725e14443a925048f86b35422ebe8a12b54515b22e6a4998a28b0a2eb4891162164ae84e9924ac6886b15a9a823c514998d20da194791022d2958c49224e8ad192164439661452825e4479652b64cc4b91d1664d43c92523e4581b9021746a8d115a1fcb9)))
(br 146
(k 7 26 0x9ca6a4ac869522920348b7474a93566046b0ee48c6186596213d2925495e16ac686592628aaba2e1451222b49a8711625ccb29571728e8b52cc03ba8ed281f07a2d42386728a244508932a42c54b5440ee5484e55326a5c4af90d1625988ea5622c949731962964355115e4384e42a551474a9a262265145a89315e5cca48872be55c9b93321455d5d0449624cd2d1134fc4091f)
(br 128
(k 8 24 0x8125e4f42849e8ee105170d52cc294592e20812146d23a0f2ae89795a1661e52d0be8b72ca4a4ad13ca885152f27a08115a35911252474ae88b16e2ccd513d174d10489662b4448b72a24380e4a510a89848c8916e44cc08652f2234248d51a210aba95d2a28686051723a648868ae94934a59468a725889e8438b315a16640a5e2ae4bd4126e10e23c9790d47427e3b99621a9182b4584cb25ea28234c912642842a728b8978659221fca509328627aa791f14355c429232dc27e25e9bad25c49e98125a4e4ae95f25226e6891f1668982dc652c4a915708ba529e89ea56544245391175d41269e9aa07345cb195f1ac24d372460f26189b93d13d1662151724612e9486b47430c45c792c621cafb062969691f0b3102524889372562842cca51562dc4b91718697848c5ba2e47c9692b0a53543696211d2cd1307726e2dc2094506b5241988ea2e55c4bc7912d2c45251f344b5)
(br 134
(br 100
(k 4 7 0x4da5e1521748f22224c388a5)
(br 137
(k 6 19 0x890a38b2a665499f36e164c68b914212e96a8254ca68368f216eba91d12f28e28e9ba6a23a504504855445441254f28651c2c8979124fd11)
(k 8 28 0x17d55c9b85b84908f514a6871196444578d507710a2dc998c313629245d9315e4448931a9787512e24c45854825a3c8ee10e548549661d52f1261128894a04291e32c999522bc2a8710b216e2143894d224ae8589aa5f44b88b1264443aaea28a4685898911a2144bd790d65144b8932226343a9a212326e30c588b34bc4bc59a5a2d2888a4aea2d29a8750e25086257509989b2a49588d4bc9f98d6b4614448b48979964cc4292b042ad24398f2c65498167c12f26c378b726624c459521f44696908a1c46a8d11421d4152a28f2c88b29352f21312a49994726a2622dd4516f266bc86a5615345e5710cb5044b4b11891526949a8ae96e152969455252f043a928893a14726e9a91d2825341523b89b06e1d43e93726625cd55445a45252d16210aa2842aea5c4a69311572bc49859a2225e444791161c4214222ba86d1264793a544b9)))
(br 142
(br 104
(k 8 21 0x1664dcbc8a8a8a1b49c98d2de4a44e42a865a8a55ca4a8e25a4a497a2e1332a4b1056c8ba8a5498d2262c44e4792a224c88a7a1512243887d2961ac2c4398b315a25ccb07f0b31dca588b0b12ac618734b44e4930932723c896a26172889aa05d077544d52722bc4b9111922b44f49311e2843887d11a0ba52c910b112232888a26a78658af2225246a8ea28e12d53d1326e5248b81229ca9216eb995722e4ac94a7a13d5ccab92d2ac5449c8b74bc4f497a8a0f2116548549562a69c8712c4b5)
(br 139
(k 7 22 0x32c5493703022e89ba92a29524d460ca196a5953d0329521cc24c771e40e64e43a96f1743595e29215250ac64bc4bcc30a28790da2e4568ba1d45a846a5e5984582dc6aa961d4790de30c3ba5a0492a64d95716e284658af0e64dc4685792226a4798309150c61836aca1862dcb50e21222dc6a95a588142458c61123987716351c3785312630c85)
(k 8 26 0xab93d06352c498ab88d286183584a99a52664b4b28b511a50c94a8e0b151cc496552460c9494951428e9e8cb5d45d42ea43aa64ad2f097aa6234d197711663c4984728625e95aa214754c21cb98af0a61dcb1a564ccba90a24654ca094512f524a18b492b4dc4984757c58ca494319c30e4ac9bb1e2a2a292d2ee51c9780f52f54c3c831a864ccbaa9e548a985899625e968671268984d8b28a3a7aa48ad0b944c60d2f15e5bcb893715121433a72024cb2a7a58d693362d2d3a6e6344dd2d0d54e4919510ce67cc889585bd692569e9332462922d5392a2a389b99b55c1394f5471aaa985049c911266544968a151c5c9311234dd75095a8eaf80ee54aa22e433931252284648711534e423d490752d46a9374bc33ea38a931a4cc5a96f1472724cd652e253c6a92d07f4dd130a907f1729a89a89a996488a106e1c45696259897)))
(k 8 21 0x4e45a85296e1420cb4d4912560871c4b513d2b44982b4b51a44c49c92b62413f4bc332da5951312b0394d49c84f2da6a85c9692269685c94b11ea496626a1d49c8abaca4ac448ad12b16a3484988b2566a83b9020794ac4116e25c1cd4914b16e4393a13a428c313d25a296244d514b2d416a6a8771261b45d0b55dc284c30d989b2cc31a5e0f20da9692f33e4081e55d1224d56916906d4e46a8820b525e3caae2864bc8512f1164f44f0478910ee2dc42859a5e3c9491164ea2e1662ea0725a8452562de4f5391922e4448851e42d44116d4a42723c83c972969491291754f43a96d0934e48988517450c979313624ac8b93727e15d28ebaa7a5244b55730a2becf8a18aeb4662456ad225e4b54b13c44d4d12f092574be88995a26a5093d30c4bc4fd1311e2249e875192524428d216a47c4f52d13d45c4792f1acd1)))))))
(br 91
(br 139
(br 87
(k 8 31 0x25c8e9120f4b89652224149c8750d23243c8a90908ca0d49c91120a344628ad0d21d44589e1124d87f16219c4b4124a91621d41fd2518a2944385497a0dc1d80043c87f0da2b66882d0923582718a05e4b83686e26c294670478da1d83f92628656d63484054ab690b06378629112ba1243153924ab283383b1dc1529e877414831491525a50d0a107f24c4b89b21a21c1248b08306e124bd0835942f52f0a51dc9b83b08c11e24c448a117a294a940417a41824cbd03e1d43f86f0ee124978ad14a116198a919229e9c8453360ba8ea420d688832aca43420c790175212c23590d25e5943b91e19223c8720a28624d0121406927255c9b8455143a9751392141a4a2ab60c92ae57d45252c485298a11e498529624d52120a4948690148c192498548d64e8448a10f2194648418772c46288721a20a2848504b16219c4396520a404628c21623449703b274c3)
(br 151
(k 8 21 0x3b9362423181f12e102224428872ae1e49084287625c4198612e3f83fb261a2574a29350c3214829010abaa60ccd99930d65a90d19232c8f0832a45286f04796a1492d4a593711232462a224d4828428b51061bc3495d26a4a43f86d196a28b4a5a2da2ba98a4218a8684194a0a4a4e808872a583047b0619f54c2f2f421c2525ea8a1fc4b58f15a504bc9210b0a8a5482b4bd5748288e98a18a9c8b108516a529c60c30e310e62aba4d45a861a424149e90101daba19caba2216721c4da522aea988f0e32a4444c908732c9d)
(br 175
(k 7 19 0x5146488b1aa344498c51122b41dc24c8290e4c49d1392c44e42ae80877274628a51452025089215a2847f17a16721c62c93a0a2cea9882a4a48c354e32a4355110929622ce8e96a0a2a524949328605a5934749356c8895d11d54c204c31651969c95718a2754b093065d5b21c59cbaa9e58c4f0ce1fc10c4d8de25267c3f9065bc4a4c307f31421d7122255d21)
(br 88
(k 6 16 0xb50891361bc269a267cb289314a2841a29684d96a4847906f27413c3787732c1dc0948f1164381fc2246d3545a9521210f23b84d0d220c3a8890832844d89710526a6886321a274c3)
(br 84
(k 7 25 0x10e09e0672aea2971484809a753c3187f2de0cacf8475451541fd2712128659c8526a29456c04c830661fc6f08743492864d8f0c6514cfa0a15b2de4a43fa429188e9433542f44796f26a2d4a98478fe29e6a890aae284b28a5a8e49482ac624223ce3)
(k 8 30 0x2847f16f0c323a55c88a7a07f17a478f2294b509e0814f49d031488aba2d49a93a494528bd21c52d0d04796a42830c9d1924746a8811a267c628ad14a828274b1aba1fc7188311e3780feb390e0b54a49a97115a594a388927254d4b047a96d789d14a1124a423d8d4449283f94b4344f56913d10a3444e8a13066bcb786b1bd2d0b507916a2894119627a96828a1a2524344f4b562410e4790a09b0c6b39630ee55c4190d2e2504919891bd450ab96353ca998f05e09b4a4bd2b60a2a7a2792931e2149d1c630c8293524a07c5a8ab8186ad86f0d6494bc91120a26c6d10a38c948349a2514ad1161f43c8b519629e4e84e8bd2b620cc923c2241843797a214419790fc30c7f0439121c43587d10a58c4d8b50bd23c1a4830c61bc4e8c31c64b853c4d8830ee448c313a4e4428b51c66282c87f29521))))))
(br 143
(br 144
(br 187
(k 8 28 0x558a91a4a792b0ea2142f493022437956458a28852a44985f0ce28a9587550423c8987524a4cc498da04617c20c8718c4cc9d05ea6a4085d56929a4945052910223c3c92e1124a43389715e4c4418a09525288989d44482841a5e30c224e304590614a9583b15e10a22c4b86313aa98810be4bc20cc312f38cc5054a6a25630d2908338c978a515323cb516215b28a248949560a4988591024bc5885e8d22a64797916a38c4e95a054845266a08670f25e92f0d61123186911e5e44e8549c60c22743c92630c588ee1520ca348ba9620d2568ab29a28a44d5f08a12924c428630cc17caf0bd282215332220c68284ba5e192618498b523cd1)
(br 130
(k 4 11 0x688891862ac529490814bc3454116b2a4a28c9)
(br 151
(k 5 12 0x408c31a22f45299f15e23c2a429ec897a23c8312b5cc18c2a4834cc4ace3)
(br 136
(k 6 21 0x4d49e97a2b44e9710ea2141c862a661dc68856b321a45a849a56a98c31492e64cc648d129e44cbc95b55c9c937)
(br 175
(k 7 20 0x25654cad16a30cab8791624dc30d3505f2742c4a92621a74a49a9b72561bc338a90d61dc4e95e29426a578a99525e4989852562b4589061854d5631452622a6b1a4a0af2829a96d0be56cd992b26253d330b3a6a4a44788b141494648c317a55d13)
(k 8 33 0x4eace5a4d38af0cc544c92de29a314c31521a5290a986532a2ad8d4b4ad98f2264c49985340cc224bd5149e9791a2524b496b0d2a98a931e10ac28c3226a082f541116ba84b5672e66bccf9b331e65cad9332eab1834a722f2b8820c71913504b89632ce5e49c98f2924ccca93d186228ba894a5a3a8478b1aa65a822ca28752666f4b48b5a9a28acba8230cc28b52c659d9b0c53521d4969852f256ca796d0f24c4998b52ce58c95aae152588a28cb16256c3b8a927263c34ea995715e20c589b70fe515412940b52f55333a5144487514a274a886586619622865a820a55d4a2a9a19b5ccc51794ccad85e5532b64a4719132da664b117528a5e4ad98613a6485eae24e5351531924e4a285e8932962f2ab8b11562bc7196f186a0a4a28216537))))))
(k 7 23 0x4386a98d18d4b52f16b67cb484398626a4e4c5096aceb89c614d33e55c5a86321d630b5152274b106325a9989689694a1f4408872ca2ac4b93511e5e8930bd25625a688c322280868a7a1625dc8b10116a89897a8a0ad2565c49aa8a0a0af2126a288f10a4f4d12da20c6590114559cb2851533126a486a9474ac71899992549114144b44b4524bd152324618af4bc345411625943689d25652ca393506b4f4988548d15155307720a50525))
(br 163
(br 90
(k 6 27 0x14228ca78ee23c12f4446330658ca191327a55c4783b07749d8f12668c1428e89359c4455f03904cd1089a5e5e8a89111774a52b0499a254ca492910e548919162ae1f88ea4a0be628c3)
(br 66
(k 8 40 0x1a2979450a31fc9c9290a94749282fa0a52cdb897a4e0890f2968cb2224e48289d1524a492854a3a292b284712f18a71854a263b88682a4628a519202c828831fcb39460cc208371c61ac5b49b2ee58c525272ae0fe2e8c793a57c928a4b6e50c1fd4f12f23c31e9b92725250c929b71e44dd4b5bc08c4b43f89d272344770a08c65486881a2461c82a45f1a2ab9250c323c4bd4b2861a289868abe0988987e105284146414773442848f1aa21a898ab10e25c4349d077294568c91bc0dec781bd0d2ce25e7193307e3b897a2244ca597a11353c1863b8aea26152438611c61529183710621a4b8c94bc3494b10d1523f853d4923a4a49299f59c63d39034461a1a52c6496526e9787f5145755f12323c246174718974bc8989329628cbd07e1d8869161274145e9332961a449c8e92924630c7f10e44c4594568c474a28bd152a98a89293025245e88b24e24e54c9987f2be53ca90a90fc888c1a5a59d2b)
(k 8 27 0x504b0911434a88691265246354f27a4a49c93a2ae309530fe25e6884456d29e4dc1b4d12521a28e89a91e21ade8612560894bc9c9292866048e8589a258ca7ade4f492a5a1561a29cb3e0a9ab6979332866249593d12f53ca492521a58cbd03b8a891d32c5582f94629444d654bc17c8f27233ea482303f8ee524319531c650c4b2c629238c8712f1a428c9308f2a25e86252f14232d4f0a506a90e8693d2c69684e8a34a49295222c26a869a313521a25ec193d0a9272718a48c268c898ee23a23cb7a5227292863c772742268696922c56c9e8d14141fcc190510e22c618bd1053063b94b4ad2705e8ab8bd0d14b44cccb4349e854a3a97826648cad8ee5493d1261fd9f12b4a49c894aa61536dc8f0a7a5e4f4ada4e494d188b51411e53cb19752ba44ca90d2204929352d249c6598d2ae1a249c345b7292266b38ee30652c8b0a95149489597a4455f)))
(br 147
(br 149
(k 6 21 0x1434148e95718a544a5949165202af93129a23a9a8af9774945ad0d13a2727184e98615e21ab588698696817d5f2d430d4f082b064f545)
(br 179
(br 94
(k 6 19 0x15f25a2e62d48e90d29a574a88ad90123a53c2d46318a2b4869c6224514a510148c8987183e3252f1452bc24a3551d20212f28c850452845295d143514474b52a448c8b)
(k 8 27 0x5492324a41438cad91326e50cb593d29a4d4568ab12e2bc54897a1a1c63f9230a9414d113a14664861851abe5bc3b02fa8a1863f897a9228c2a51d12e2041aa8e8ad0ea68925052952828948a32de44c868a29012de56c51886ad2534a88a4a721a294a5e4dca192310d41492b0612f38cb50e41fca293d24a40448d1d2ca4d456c60c525014b460d452ca21aa68a8a6a1a29e88699224682891a3a44d2f07707661823aa7ad64d43f55c2a428461aae5945887524a28a55cd50d12b49c8319921464387192e2925288693a4d46f0b513555c3446f13a4a48b0428e322618c829291aa4d49c8b125c25cd11960af5149e9292722d29693a31e22c5dd6926e2bc48d6311d3249c94513a5484296a12e2142468e952348458d11dc4b4548e329465))
(k 8 27 0x871aa4948292927a3445756325a114d1937192474a90828979c617a5488f6dc6189795f0e24749b8ad3443453d1050af4348b25aa296914125247486ade0e32ca8693a0a34048e94b2be21a4e8e328668c6189686e1834bcaf9371924948e94b514b4a922d63f8344cfa4630d3905252f20aa292523a2c49e88b2720ee4bc519520774349d22629a9485792f38dcb11d08f1292627193d26e53c8996307e4e4a687f23a22c618ee23a9296a22614655cd798b3360b52029784b2529894f34658c434c326e20238d5f0629c64e886a261525743c9311165353d11d4e41868693d16ab58ee14123a5493928682b1e10125e3b98320a0feb782847713a6194b047573296274ae9432c65354963c5cd6b16f4dc5bca795b23a51491a1a22c6312f1c658c5ac868e327244d8f25225ead94b26e6fc25e3b9412964c482850a264941b92913917c9babe31e524a590d18d35)))
(br 69
(k 1 0 0x0)
(br 90
(br 31
(k 1 0 0x0)
(br 23
(k 8 30 0x808eeaf9a22f40ee03c138b388506e4d87906b21cbd0418809361f54929a474a5b0e0bd1dc1dc9b55c21c90a6a44c1ac408330f244c6a85f10e165530fe4e412453c830a21a442851a2216710653ca31e4284550e31fc08c2848320425819c810fa2142855706ebb851a422a6899a212125a6887d2c421c6a952194484ad07710e5588992e2752f068894a2625c3f84b4bc7189323c2ce4852f31459c3b02022f93723a13651a5e0dc5588f12e69cc68933445449b94933e50c9e8971262043c97a25e628979520ec3f9632ce53d6f3460514bd4a4908515296345a5652a24049c8e34bc3f92d173524588519522ac5dd5718a2a621ca187f266a787193a24c6bd634ac4dcc3)
(k 7 26 0x50ca92224e4d114f2843454924649423cc318a59444cbd0a31770410fa3b8429361942582591e4ac8882149b18cd10ea10a349650792f4408ad03b91e1a431956058a5a524ab9a22f44792e136438a513a23a5247195327a2f44f5672524043889d1525083f98a30d2f)))
(br 167
(k 8 25 0x31ebb95f2962561394cd212928e9451934f4a695d2461c652438cb4a5a2f463d1127a266689711114e42f55109d4ac4b488a5233e18a86aa608127468a022a63451d05e8e3146c48d113a312648ad09d354a910d10d3446484b86f2f45588695323c21c479521fc2a448ca997a38c628970772844745eaa22ae958c927230c256869a22e8688a98999528695144c2042c8d514a2844487f0be30c226d59b71652d2b3a1a202688c92724aca314517a4ac96aba0f22ca86951256888146628774349d2145d4318418b386618c5d54915a2c464a66246c48649525c49c86290d5e42f431a522ce5d4c494b366324e595d2e24e42a5535144a4999a22ce2a49c91d29a63c5197521a325851110772f44e4cb0bd0ecb894a2a69585889495a314869862e65a49b9752ae5e4a48b8b6e4a46885295232465d3956c3149589d38d214bc4856f)
(br 87
(k 8 27 0x22226a619050a19260d230d6727a2943ba4217a16268a661629c84387f10523c5895258c1924993518655c3f94d2d62f43303ba426eca58870560cc998bd15250cb3b461a20330d632c388574842249b29a49462961202294a88b1142b39450a92144787f1861a29c84993128ae5a4610d09093627ace1392848692d16232c628a503b2f41e46515618423a66c9e90121a64c56933224348a1156324a920cb9820ca50850be4d95b0771ac1b8571530cc4844f0852842a47f48c294870b387643434480b064b82b63590d0ca4191e15a2ae6292d0ada5a5e844952152908c791e17ce31214dc484648652624445690d15b4e49e9652521a24292b2022426283330d2f04392f2243b88507748c549632a64cc558ad13623c1129792e50c2c49325232c9d)
(br 151
(br 149
(k 7 19 0x26c2f4b9a4255c9e871d2154c2f5011213445250508090a50817ca964c28a4d8ad14a2843fb6618a61852a2208530c348a92742ba62a1a2229c8284bd29271851529202294a88ad04626c3491113a1524dc9c9112a2688c514938c5e99336630d8b)
(br 179
(k 8 24 0x28d770be55ca98b8936514b996f26610e719651652665bcab9532a2b0929086891ada4da924f417c595771a22665ea021fc336868b98a2a5a5dce30e34d4b896f31221a64880a524f45eb1610e414908971369c84390d0a518b345011014cc405390e30ee908438fe3162584145f32ca912d0ee4a4c596f27a4e450862aca41480986042aa628c719235244b9db2665dc2f50126e30c56cad02f9465585e8e32844dd3927a2425950d0a305f4cc439232a654a3a10a434bc9332a226c36935129474649050d126a54ca92ba27513)
(br 199
(br 59
(k 8 21 0x22612c278c30831624388095a10a13c1f0d117c28c9484da426285e92123c2c47f0318f24485195614644c5e94a1369c8868969a25945a4bd262124a10d117a354438ab98a17a56868962294988aa2a24dc4797717a38c898a3142cf85cc8910d10155cb8a2623aa984490e20a5085a5134d428d391774843285e94a23c06ce32a4434518e30e33542ad310c64e8448969331015a4909a223c5289d08932c26cc51312f4ad8c6aba266bb8a49c616261868911242314829294e56f)
(k 8 19 0x18d24220c4b5011214744853902ca02474a918d24294854a661a24848e8cb1522da2a68e88e9294842a5391312744850d17c4f533083186152408d165c630ab90e4ccc58a31365e84d89d2622668e93505f4349c99f1332a45a44e8a4936434ae95127256c3152116d4cc55d9711d2da61aa608917c5489b4dc2f1311422f28693715d5946589997a2ba948a95dc0ec1fc5f0861525182a45f28428c28ca134421cbd02e1bc2a69992e1af13a3555321a4cc6897704cd0d4b4689215bc118d794655c9b09b1529c88691e18a48456869272618519832729b823c4b38c4f))
(k 8 23 0x422f98d2e665c40486a8a20298886a222da8e810c4f0c65e82cacf8be5849e9b32de61cb995b32e25ccb017ca95245e84d9a2948cb90121a898909012b64349e9290ca18c2798625a16230ca30be44c4845e4cb1aa1aa5288f2a44856f0790da2b48993126c5085b4c4a4221c898a4a1a2286891113623c514bd4f427a449291c4484a4a9a2ba434bb9112ca484ad9011491bc4793d26232c948a90a944c9d04da423444b5131132a4226418630fa4386290d30d530810c526c509312b62ac528ad15231620ca097715a6582f8fe142478a995d0e24844d8ad3441bc5197a266275132147703c90e10e9084b09eaae89825b1226c9494917717ab78dd89b38c246cb89b1c6b5891891aee38c4794d16b26c9e95b6bc5a42c8d999f434ae85ea2226256d2112d61c2de4d9134744846450123aa283b88eb3e44c47a52a9842831549484b29971215a46489d30c2f11d2429c937))))
(k 7 21 0x11d0cb29211e648a310a17c6187907f314318afa562945893348423c9d018cbd089625210fe5e44b8c3089324588a11a323c2049d1bc4754527227214926a2b49c962136648bd28a9090108f1aa968969454acd103b06895724ca1882a020968eabe0769e8438065bc40457d1d2ac4843f94b2ae56c9e86f0cc57d6b2c64ac256af94610557c4851d2ca4ac8694931658d330b1ad6d182f93318c10eb394517a4344794948ca9))))))))))
(br 81
(k 1 0 0x0)
(br 87
(br 139
(br 128
(k 6 18 0xde0a51e4508ad1225994309613a648648e6296b18ae848a0a9184794524c474d10919962943f83449311a52c3c90a1dc4388f2a40a91bc1989d0ae6ccae99620a918932c44bc4797a11e2224885150d274c3)
(br 130
(k 5 19 0x32c29a723144e9350ce2d221cb30de2d2174a912630c6885295a2baa0a7a44490885)
(br 148
(k 8 31 0x6d08551421c6b2da1dc196a2a7a0855145d0bd0dc2a47f0ea11d24d2d0508de28a648438c92a656c2595211e3aa5e17a6283f94a2749a83b8bd5745886282bea797a524c28d136e5e422d5d272314b196b18656d4504990a8e815d4919c246344856fc3152d0bd23a32424cc5246654674a492331e274b496350c2faa28ad186324ca8b32466258d18f4e56716d2949e83b94f2ce10a3492f2b64746483b967286654968ad2a4588d132c61462a2215d29488b520933145e8a51a24f4388ea28a1dc438bd1662d6ca96325a54c3a8b11866a48f0c2a864f53548430cbe8a499232d25)
(br 158
(k 8 25 0x24447a429a9492f45147930224238845b125e49c80caba9354843c8892c21c4ae93906522c51531186648c696224628264a4a28a4d43b98f0e62b4194324549832ae4741dc455152112124a58890a6212c3a9961452f52d0a91925086587959417d515530915c4549352822b4bb8b896215aad87f0ea24c28a65a4a2f4a50bd07929259c378891965149c8a91620755d4c9484969a20ae1e43b98a0cb5d4a282294a314448ad1861bc9d0a508f2443492b0fe55c4847515d1c42cc9d07124c324d108f2f44e52d2ca0794853515a30d11)
(k 8 28 0x9a91108547425e968a4b1a624359111a90c35749d11d5d4444bcb6223a5946198d0ea2948895d28625ab89635a4584a092d14a58ca79375141664e87f1a22f44b8c34c432c474bd12634454962196b382fa4295729e58d45116152658b9061126648648bd1869a85693a2c4474344c911658c6184529e2c48f0891a22b4a78932466bdbf0ad10a6149b842a3adb81dd1d6a4344ba95d2a65246bd4527e53c35149196172a2a5a2ea1694d4bd34a1c44e849b4e1bc9f98d0bd4b475032d856345694a09313a65d8d2d66a49a8a51921243a96318629e5e98a18a4d51108b0ee2344998915265ca789694a26a648b95c52156c0bd10e5d4b89a927e55c8926a5942c690a922a4569272625842b4c28a92f2585450c94755b49444539)))))
(br 101
(k 7 31 0x16614a03b1944197311a1fd6711e0b3aa65cc378752446d1122c4244ad17f08c0b348c911124a57736608e4b441a4e2145246b0a9a1a2b47306d274a190e08d48c1d9520da2a42985760c2441647715225837a3e0da33806cb325c06f4bc3b87f11e25c5089d25a2a4b79632cc0983b2ca50c9987327e47d371392822c43492d22c4bcd1)
(br 151
(k 8 28 0x29456c2c52d1b430c64aca38c80a1a12143467038d2343480ace11e9a842a5618637852a8a54412e10630c0d83f0661a4398790ce23e54cb387525c891924dc4390a4d44844d49698649cb992327e4348096512124e4f54505d4a4484c91c6478214c331423c570c512210e2ac37a8a5948d1365e9390a997a08f2f41bc8310e4dc851c65484d42891e19c5c8a115259c4b8c52cc152558244508ee4fc5bd052024acc32ce09d1bc9595312e418e31664cc2f4324a113627482a221862743a9621662b9a226a484b586b0e64cc9188913625c888571662a4468a501a48530a1cc6f1520a512e379b313623d2d0ca2cc9e8378ea152b289f8721122795312117419d2318615c4cd290a8a4255cb291f2664c42ba8a152112908a54d42942c937444bd12112c30c9d0c3414ad)
(k 8 30 0x4985281dcb8aa6126438735049a8335dc3389aac624ad393332e5242ad671c65e8559a22cd2115308f234b293944480854a0a02c9490fe1b4b2935262274a58a92ce4992520aa99932c61242e8670a64e4468b332458d370514afa424a42f53514269c2150525a3b88311a2744985e84f1264b810a5e9290c21fc2783b9221442c87112e235212be52c418b120a59c6290e40418a90a223242152b30c1371a26188d2ca294928650be2a429483116324888b9142404850d64f44e5350b79a2828b316237823d3514227488901272414a28949262424a4d116622c548bb92e19c3595a13523e4a4b289d25a3062ac772c4b48c928a0c51562e487282428a50d15ac48c9c9451862c50116608b4753d05588548c0d2689868285e84e91e4ac5988ea7a3885e854a4622c3f8d120a56811d2f48090e3444e86b2b430d0514a324588ab1bd27))))
(br 151
(k 8 23 0x56ca11224f44382496a274484cb10623a6a9050c311e3142059311a32c5684689b2cc30c53c7535454cb78c32f4106c998f26e61c619770c655c874446cc2d4c321a30e444b797f1364c486aa6414ba862a8a18c9cb7e139252524ca9572625dc8e8ea4348295d06598a90b521aa0c31fc8559c11e2e4bf9272eead8c52f266c9c9671962b5351b30d518c6f08724e524b395301f8c6429651a90ea64cd52aeb58598b51422b46597517a4444453940418c6a8530fe55ca5068a4e2149084f22218cd787f02326c219db13562c479b326e1dc258444258b9284318873524845881893a4b440567167142428071111fc4a4908ea6196b14a1bd83)
(br 97
(k 7 18 0x42a720ba90890a6a2420ba4283f962404b39650c65a85a9aa27a888a78b12745bc23d114144982d48f2221e4b28631262147105a9024384e5052222d4688bd10d59d7f047a422e4719650e3414ad94710a1254854b12610a2428893a292274b11212d53f0b90f22745086905e081484bb8ba59c1d53d07f21c8689087e17abf89308f4452d)
(k 8 25 0x1dc379aa24c2990d24a38c338714b41025aa7a0de2f4528e3166284568932442c45a94523c01c5a9a210e6282448732c24c4d8e321417259d2d12632c52871b4627a4e468962214790378c517a32cbb8430ae23d6f28614ca28871c635858d3918a8286a8688a117a4292d12d2c45a8c51964457f047a22404428a50b79aa3786a962282a297f26a4344dd050cb3145a93a25263ca29b30861fc6595b15b58cb589315b62c11850423cbd1969e94b05711e948b1049a8a2445c89b16223c8889e252b1a9e15a08b24ccb08620c871111366281fcad14a21c92881116318e34844844284453d20a07e439aa2744f46f142292588908b52f43589c95304619ca48a124224c4f0bd2b452c8f01b12654cd109305e9262245286b21ccb0dd8a618c3587732617a499051530de18c9b05332cc589493d282a485fd4368c4b082b3618d270b138d3f))))))))))),
(br 114
(br 142
(br 139
(br 101
(br 140
(k 7 24 0x1531414f4c495f32e56ca78e32d2bc94733a62c5042ed3d1b61cc66982164a2815e6091e184648a9a8a3642c9410715e4af8b0a1a31c305331735fc2bcb994136c08f4ccc12a4b8a7228295840cc121a4f4ce9792b22a6a284f547204ad90b0ab4cc5149e8d6152b88e3256b58a294119256c398cd2ea38c95a3e15352c528732665c4ad8811c697821ace98d09a1569e9650ea19221c4d982ab852ad22dc6d8c725e38d31)
(k 8 23 0x14106c957133514a9a724acad941139584879420ab3253115f484484a0961112264c18bb16e33c4f4bd14a5e4a29361823642855f0a14ac8598e1922349384c52f19e55838a96262504ada0614a8d9450af584858d61b218e988b20af55cb595329618b236a696b4cca292f13128a3648197118226ca08c72a69c88d9415844690b2424785094125e1c4b0864a624e47d06488159cad92b13616eb082a4c94c4a0a1a1522dc9797d21a5ac43a3e2be53c8d93113329e4d96d24247ce30ab90f18e2dd3121a4e4cd))
(br 144
(k 3 4 0x1332765cc2dce3)
(br 141
(k 7 23 0x13b4e4bf2a655cbf89ca9e5948196d17a0a0982294b714136c285572762e63244897a0a14e4bca0654c95a7a05ba7a4bc9991e324588990fa24452817ea0a7a5b4a987d12218c5494e5ec4692b2be42cd910b21a638508c933c3044e50d2ec3122dd3d56c5a4e3)
(br 129
(k 7 31 0x2845e85b332172438830f6234a6855c9893d2fc3988717d2bca0893939584508610ce1ecab1575bc11e5f9760bf23d531326085d94e08128e24c578a13049f03a97b4c4cd14a262648b10aba326c84794d1728f94519e14e978e3)
(k 8 33 0x16e302262508a50c652ca2889324b586124e2348587b0ee1c45ea56244b89611622565d8958d917a7184acd950438c9b0959332dc176aba62504a285e9c68c84f4e34e4334ad85ea326d81b2959020c4108711624e4bf04996e4cc4fce317e8f826c9397b27a9d89da9e5ac5054b2b2464535332a629c20c8c81b6a6b4a2c4319912c25a48c93b2de52d6318913136d7305da62ac87310d5142c65cd19504c18a5aa6282cb865d4d4cc435270acaae36c4694b32e49c5d9452842cea2ad6958998989391265144898353ca992717e4795f13d24e4cc5d94f0a7aae95a160a9534514bb47c0c65b8232aba565d93f2e243caf9452964cc939394bc2dc8588d1322f45889f0f62bc4392f27247c5f88f364c1)))))
(br 153
(br 141
(k 8 32 0x16257c2c42fc534b72ce5e4af97236c67895196193534c14845e8589322043e89114217a9b88693b28e2729b9532c655d410d92da548a786594f2ce5e5211222a456d4117a54cabae20cb4846c8a0a72b48bb8c792f2462446d93b2a6cb9574f4484c997f31655cb3860a6e858548ba999364365792d22f4a993b2ce53cd2867a7abd96515f29e59cbc8adae64f4b293b51407d4349ea726489c86093b14aaf95734a42c9599a1455f4b49854a44ace3)
(br 101
(br 82
(k 8 30 0x2e25484794f2ae22c578cf25e19c5f9a103084c956a892926e2fa868a8902548296549392b2c5854af231c5390d282b889cb3a8c8a12560e318e4355128249c5b8bf27651450a3e0b715658c9b9b509ba52b89b92b24ed573421d42a53d2a2156b698d1375d451894902142458c71661f45397b4c423c9796929e4e42240c5312ac9595f1c64dc8694513949c15e3894229e858a8a526485089b27655ca88930ee42c5b87117e4a49590d1464bd2112153431c23c23d4f23243c810624e429c8b112104598858a22325787d028a7a1f4c193b0f624c8594214b31cce9af25256c3b90b21e2cc559375ac464a295347c1268ca5e10a2cca30b31921843e84129e16e4095213d2dce31414ac5ac9c94d484d9)
(br 102
(k 7 20 0x2a4434a136c3054726255c2bd292162cc3b8a710231caf8bf16b2f22cc24c6d91e214304bf0de18259caf0a0982408e31411665152b12b53c5089c8baa32989561564352f09490d0e25484ca565ecc292f10a5b84c54153427223e8c95e4ec858bf12628489)
(br 151
(k 5 15 0x8c93d23e578a30c11bc27a9c942232b88b899e2045c4b724224c5e95b)
(k 8 24 0x4dc8f1b64ac8c8a72621565dc858770ab11c5398f0ab1324784e55125664cbd96d32e42c8196b1bcc108f03a98e5096e2ae9d85aca157c11e4c4ab2fc2dc12a3795686871a1e1824c44c4a95342a41515ac9b9522249599110a0892a4948a9a32609590d7ab24e4a116d30a9d89ca4215155ca693b11e9888c94753cab2be12b4349d9852e226ca793d08b4c4cc97d142142ac9211c65144e4c72dc2881ec55aa21534654112a6449894d0ea48423e548a311e1d44a88536227246463945262468b588f2ac24eb5ab26088f8e325653c8693124e5086093915132494aae2521c4484a12dcdb0a991a2246497e578252d1aae0712bc850a25d4498bd24211e5089499215e3994d33c4dc908364b7272254558bf544285591395044dca8a522ae52cb292928a33d2b13953c57ce315111e1952a5294c45042fca096e514b293147c7d))))
(br 155
(k 7 31 0x4c436c14f2bcdb3365642bca91b229c5f8aca4654c988a3304af9a50db14ab88578a3484588af84fbb25cc6c8b135a294d288f284284528bd33c2cd974e44c8a0af61b2b68c5a5642c31ca793114a2bc5485f855982918b69b618266860a9a2c49088b34a57c2accf55c282a69451628f8e3)
(br 151
(k 7 25 0x23e59454ab665c448b92e629c7194d05596654c2446c5191422b6399c62a493a7a2c44e4c28c91b21dc44982336614b996929a2a57b15118556d4b14b2a628ca695124c47d451394342323e99e182948678b70c2204588910fa0e321a4e4b716c3788c9561192a2558cf4f433ca353c9d89d8cf40c14d21)
(br 113
(k 4 9 0x53c6486496e9c89111a4ac8c8b9)
(br 129
(k 6 19 0x2e4558c91422c426c9c9192161ec55d530bf27c24cc92d60b597ea689f0f6504859562f4c10534ab2fca703e97e6788c8bf17a57c5ca3e29a9585f966232a2899)
(br 143
(k 6 16 0x6d8b30e65ac6698b2fa5b92728a2f41525c89303798254cdb17e2f5410bf2945882cd4d2fa2e4a292732469519)
(br 156
(k 8 23 0x1b22f4b2a3257c9e886886abe2ad5b31661c36cb8860a322f45b93d53c2c49e8b923261c64b322624a5212762e2ab8c59992425152314f2be29e60aa6282182ad9576141b23045f8bd0b753ca98af18e5998727655d9705b9662cab997924619e9e93b49c6145454f17e2cc90849cb3146464aba1a14616e598fa05e8a65990d57d7f13d17a1ec478511624843e85ea324c4499531462bc2e4db29c1668c93d0c136c2dd4f0c128231cac9572e408b2ad8b2fc29e60afa0c12cd4506f54c9485b84f94f2a68c8bf2622bcabb2e4ec2e433d3d18e54c94abe24e4650d59c2ac2cca88a1162434b710d50448ca327654c99)
(br 140
(k 7 28 0x324b19532d62522ce608690a2334648613325d45a4992f26c43896d0fa2945fd9342c304af0c128e54c5797e56c4c52313133c2a4648a71b22f457947132304a30bf24429d3d08589490d33442ca92dcb59530c131c5795b54433541)
(k 8 31 0x136334a594d17a564216cb8868608a94c442d292b64f4a28b9a82bf98331e67cd789face2ae49c668a9296a785b97f282b582849317c1565b8931bca986699e13645a560d6157214a5837a5259c4aca699a49c4ac6108517cc113e2624a48591e5042dd5b19e2525e829e989729e8949926d852d4f2563b804db8294aae5052b11e27c9915710d12119aab8992968595b28a29aa08d2aa21b155d310a6a569e85b98e60ca995f27627c2dcaf20c4c5230b721a1a4b28a510a2a4648cf2f24f46681563057324d31060a62544450a28c72625ba821dc578b99652b2484db2cc1421425f4c590d282959452dc948aba6218e918a69b61dc2166d91e5182b2204364c10b324d4d1621725485c9921f46d9292dc3b86d94254c9d855c94982858549461825e8af18e538ab86f14e59ca792725657c2a4a31312c41574c440b165f4939511625b860a82514214544939663349da1a4a4bf))))))))))
(br 167
(br 55
(br 113
(k 6 13 0xbd27211f32d030a125c544b10bd2e4988559922fc5448f1535bc46c9f91f1565b851c514cb2624bc9f8bf2dd2b)
(br 129
(k 7 27 0x1192acb097b11a57c8585588911a9d8a109b216519471414aca291b028cc14f4bd08d95651c8587915221cd916b1b62a4c911b1f44ec8d94a0c15049c9312c4272588793125bcac8bd262514a4885a7a1fc5f88b232294679ae0b13049911926236c6b99a2764e49394728a33caf1411923648c9512be62c6d95311e2369e93932c26264a5e2ae32d1f)
(br 133
(k 7 22 0x282959a324e4ec3b86496312133d0727a29a9b9830a11726d836d49276504a68c62563652914e172364d719a20e4ac66a3209b3642ac8692b2c2508690ab4ec2189714e4dc3182dd6322a518b13061b66b853a32324c10851494849491925629c6693b11b365530a11491374a4839192421ae5852b2ac514db0d919241c8c96e658658a512225632cc10c12e41b2559ae0b919255a2a12e868cd1072c493)
(br 140
(k 5 15 0x839731532829b91f14a264af93128e2dc97825e55a62ab89b0a994536c3e88f2625a4ab92f20eb0951)
(br 141
(k 8 27 0x11ed29410a11ae608b106caf657d690b127a644c915f2828692f1711751425bcb18a718ec485ccb7644615a30a2ae657cc10932c5391632ca14264a5622a4e5610868d9504a69473466445053d19159c979370935ec959650d9282a488114124424cb11392be304bd99222a4e56164c126b596126e5dc2a4db2764bc4355f65c31c658a4952a984f5690c98c14f49b885364ab97525e5848a92b5b45041465cd6f1622c6bc96e16e9d94525e4dc6949cabe0b75e4cb0b996e33c6b9361912f2afa8e1b629c5893916e435974845cc2ad3928e59497895aa6938182c4a7a64cc894108f49c518b3ac25249099d1621366b9792a657d29)
(k 8 33 0x51a5e12114258ca396b36665c5396e5b4a08771ae26c5846497d1153125f46c95235ccb16222a4c82a4ab162196b19831ae608548a12352b020c509465b96b17a1dc538430a618c678c74fc8f85489f898aae608cd16d2e460d7b27a35e8f8c936c11a2fa658974ac2ad1518e1568693f27a1528f88f24c16e97ae6306a285b4930db28c5b8b7ae68782ad3127a2fc5b97318e585511571615450711f2824c49b92f242af82e4b08c941d3912125629a484db28a5849c8cf54c2a641c8f96336d27))))))
(br 83
(br 91
(k 8 30 0x50464a7a68c18c558b90b318222c3198b15228c5cd791929e86c89ea7255cb0b3609783a505731064849302cd2911628cab9492f29e9671922c4b092142d1b0b31f42ee4e497ae68384a5734649891f0b98a92d6a590b32c1728dabe0ab464364a121e2048390d23e1849f9310c62c4a5055a3643c859292c24848693f23e9d82ac49cd9296598530c61426084bcb320c14b2e52f0c22a4b783b10263c398cb1062ac9314d42c4388db0e4ed2b07d2fc2a44a5210c24c4db0b32364ac6589905941c4ad1f1b66688d93627e4ace3)
(k 8 31 0x931b28ca5e6597718e20c2593f21e4dc4595b17e196468608ab8608cd32c909562c52b12f49c68cb9855a4e2323f95712f2322e4238af296818b10cd2344188b21c1652ad27534232658bf08749c459374e432c8194625e8382fc6592f49cbba3613231c2f4cb19a4a53b12f11a718558871962066b8a31c64d8a903fa364646389b2b220c588bf1c6af832cc11924348c9830c92cca59570bd40c838830c908f304ab08190f32c4d88316641ca594a1823c88b07d28c4854d1512a41566088d0f2224a68a920e6689112b2c45ca16085272464b09272a25e84294a26c46cd71072ac28c5d12224ea68e308527223cc711b11b24e5c9662bc4649c8512622846499a24e1925990b1523344d8e32062a22951932cdb))
(br 69
(br 141
(k 7 23 0x1b633cbb8ab276c495f09c9371ae31a9e9b240d41061714505490cf16e42cb10a095f4e50d10b55c8a8a49221394dcc913b13d504baada20e325611491362dca28b12c29585182dd6b2de598a49965dca298f27255c41d731b60a5234648b115636d5310d42c26eb98cb13728d3b48436c6490d2564f52716128251c2cd211b61fcb399d1613245ecb111a2e65044c8c92422c4ce9492c2d1859a165e46b8bdaa657c93a521b624ce3)
(k 8 27 0x2e4559ae33c588b721e20e6c91f0db4a4584991360d741ca3153534988a69074ec579831c623e4ec9892928e21c9b8cf1b22645598e3242822bcd29571926d9712422845889932e57ca89272964ec98a722cc5f8498b32825aca487f17a2bc8fa5612720e6d9190fe47c958294c928c2a66d94d0ba1c49491a1d44081cc3f942204870cf0fe4989d93226e49c8ca9612b284c70871526c8679062562f4e30cf2fc31cb09452dc2c29594d24e284879392cccb1311b633c4791929638c5ad2b23e42d03))
(br 62
(br 131
(k 7 24 0x2425e93912223c398831b626c938d91c65444bc57c719514e48793f1065944b91f24e13938c38d211512426496b14142ccb0e32e45cd3b14128c38c5c9b62428a96e18e6b832c8528e454a589928a5044b8a997a16e9c8d70b731c54ce32764bc484a32ac236648bd33c0e3364a48a9992484679962e4af0b71965045e8af27e2e46d8a32a6548324db24e2a46c9a52d224c979390db54519)
(k 8 33 0x1424b8a4a964c4ab8a922a9793f17e5642cca34aca096e26caf9511b643c859270a598914a6a4ac97930a2f4448d94a4908991425f4564e32a623e4854513143c28a959531c6c8895a821214ac5eca29212d651cb68db2762248799257ca9ac22426950b0a945447c5052149ccb0a11b22a4a89411ae23c6da1a09387f5ac9795f17a1c48a895296658c919e42c948992ae244484e31522be4bd314dc2c24bca88d928236cb74642ee0ab25d2f3064ec6b8db4ac879372a62a44888f9c65044790b2be49cb90192988b34bccb11e514958a317a26c858db24e35c9f8bf282434b793b2322e50313717246471a7231205d6241ae95aea6c96914b5145150d042a92648b48e2454285651a110250561059a824c8649611ae224a98a311a5f4c48c2972514b285ba829489b8b915636cb290d192244a924e1b22849b8a33221b2a08bd1524a48a8cf4e42dca289b38d1b))
(br 95
(k 1 0 0x0)
(br 152
(k 2 2 0xaf8cb)
(br 76
(br 113
(k 5 13 0x191049aa2659611514e49f91b26e4aca98b3a762a2588ab)
(br 101
(k 7 15 0x208a899235c12e498a32945445111e2566389b08f334524a10c92b22acaf08da825444690b0a241c5793723e6c852d4122a4e441c9e89cb22ac9690e2334408bd1414a58513b1295449b95310262cce894ace47c649521261262ac4787512e2bca110b3248c8a90871261a4558751b25988ca3e0b315242cb399247c5113935cc1)
(k 8 34 0x47cbd2dc6389790d2e61fc8795327e59ca393b24e23c9e8b2a165149b91f03ab1a4549493721a4ac21a5b96647d411122c42cc5c8a125e20c518a5a566b98216d504a294d1856a4bc9b219d2cac69752c247cd29696442dc599610d931d490872162886095227a5942dd5720e2f5590305292dc438a30a2564408712da49c448a914a2446c992063a8a95885aae4f4b99372a6644938d70b34bc4890723e8c88fa060a317a4f4cb94725e16e5987f24e54c81a3635c2ccab1524dc8ca7218e2dc5e8c923e23c838870932cc9c95e25241c9f93d2925d45cd5719243c978af23e4e551)))
(k 7 25 0x4b88f0b910b35ca897b2c2514ab21a5344084ed3930446cb112216e678cd1374a442c678d73649e82c25b98235c83a322bc27655cb794922a52d0728e4f46b95127e46436d3731c524b38d72c29586092947c14a6c8af26e2566089511e524b092927a3345e5190d92046bc49c8f27a544a915347ccb0cb0cb3649c860a3252503))))))))
(br 160
(br 141
(k 8 31 0x142704d799129a09b17eb69ae6c9a92922e52b0e223c11ea6a1629a52c3e85d49c19e959692c655c6db12242af8a98c72922ac6d8932d2204589755e4524a69b50925e4ba9522564c93b0ab0cf31e2f2a396b17b42c535b115f264e08b696b5245352736a1662fc638a30a333d8516f4ecd91b69b86795f29a52cb58db28e4ec499032a62cc6b9272ea9c89390330ab08938bf9ae2a428c2ac1bcdb6bd3708f56c5b8bf2be2ccc10ad93b2ee55cc8971534c298d2f23043e8a511a1c4a29992d2624408cd0851829b961256182508990a14e454a1a20e4dc5e8b30d232c9d8d70a50b72e426cc719e244104b317a1366b85b8872a64ec6b9826c85b83798236c6b88b19e454348a9284215c10b719609363c659c1364488d72a616e5c93b0be4ca7a08b2561fce096628ebc858a9235c5ed2728a57d29)
(br 101
(k 8 25 0x26e2524f48f0a949c23cab14717ca68b387d4ac838af07111e2a4ab893102a58a394215e37842d3d2325e4a495b26e2a4a990d19a1f45789394aaf893855a56818a28a59829c82a62ccc196b52d19152534ad90347c2bc8f855c958ab4a4a929a4e4a4a761272a49c8a52b640c499192fc464a594d2566783783f850a565b8b19492a257ca38a314552c8c8b32bc4dd5712729647850a3e2fc2849499e12b4dca89521792bcb38852d623c8589313729a2feb595625659857a3e2fd5313b4e433d0317f13b2bcc13644dc94a620c99b233ca28691762045f9692525352b12b434ab8710d94ec608951492f49ca4208f304519210d231c6b8938b72845983095625454c8c95127249c599032425784391933c3045490b2ee33ca395714641c4184a8fe49c818b726c2845b90322c2423088f23e29c5997a1465a4598a729423e4aca91f4db)
(br 129
(k 6 23 0x1620669528f8b117e26ca594724e4ac6c9611674642a48c9612b64ec9f15935c55c5397223e584bd14d4e4204869322ccc10d92941f4cf)
(br 156
(k 4 11 0x5786da7e2a69395f28e1728c8bf1b226459937)
(br 108
(k 6 20 0x9589f4846789916620e9f8a3059a563049d97f2d652d450cf55c16e959492be28cab8cf2f251cc72520bca16639451ae9b82ce958a914635cbca9a559511794649e883a4e1565f91f)
(k 8 28 0x26e31a1b62f4c11562ae2ae41cb485f2b658d4b16e638aba9a157305372de33d0b0c1a164546b95328c33c6da8a2e6a886bc8c96d19e59ca494d42d3f17e0db1455ccc08bd27a27a4c8d707542cc11525252b02dd611452acc13021f42848f0c12a4a697913293810b4acb92d256c36cc113f55cc08a3a922569b95141c2923a8cf11a2545295f0d255ca995124ea6a420b742cbc8b929252cb08992c4534172378c72f6514ab94b0ee2a68c8b71161f4539692925e455d5b36c4c95f47c23e959272be54c6b8bf19e4dc578b12422f4a48db0fa2ec4596620e1421728693d15235cb7a1624e5f91f14a0de23e838d728a4344587d14e6d85496b2429b8634b90b94844c8589526d49ea56524bca762ae18955caf95913f2dc59919305310a5824cd726e27651aae2169f8b728e1528f8bf0af2cc9095128a6098525649d29))))))
(br 83
(br 181
(br 113
(k 5 16 0x85234284b729a5442dcc91724644b8bb0b726c5f903042a6e4ac8194929a658908932bc54d39)
(br 129
(k 6 19 0x27a6c91912f324b793f2b62bc4652b0811225f94b12b4ec3049314947c47cd708f9964ec5c9b60bf4e497a36232858b1)
(br 169
(k 6 19 0x4646591b10b294908d91194ac32ca917e2341828c8a122a2ec9093d2fe4fc9b88f20e46cab0979692ee53487a964fd510bd20e32c5791f25e46d271612ea2bc0d4a110a2441fcb916f46ca693f36c49c9791b4e44acb1)
(k 8 32 0x60c1466d8c11725485e9b225e528b112f2a25582569793f33e56c5f8bb1b6c1a3214b32c9f88b10e56c578c72361525d85593639860d2f1fc938609832362c483a1614a2325590b1ae12c438930cb23c4bd8f1622b64ac9b88736c23297ade25e9f84ad2f2be578a88db47cb3039856d2f46caf96632c4998b1362ec5f86f21643c8f93b1b641cb70b307f0cb2149e93b33e63cc596122a959792ce25e6b86595225e9395929a4dc4d82185b93d29a4fc7323628c4989b2724657f2a227e41cdb0cb52c36c304cb26e35c9088b2ce41cab95127e47859ccb57c4dc4d95143c4ac49c9d8db32caf02ad2727ea294d2ae56ca495f2a22346680811acab4ac9b15228c9c9372fc25223cab9191bcac95129a4e45c85b90e52c4bd1b1661466d90713f2ac5f9761962ce55d29157464839212565350b12b47d73))))
(br 188
(k 7 22 0x2925cc6142354927a508548ada4e2345f8bb54cac88da5229285855a1a2b62c28d9022a629283a420db41c6495b28c2fc57cb72c4524b30648bf2ae524c4a72818365732162f45895313e8789e9c613b1c6af96d24e2a455d591534a4a68719621b69c894a169b8a890b2ae24e28c9e90238d1913724238c478b91625bcb495127243d3114d16e1514ed072522c51f)
(k 8 33 0x4984d8b293130a2cab696729663cbd89f15e35d7311b5bd3b0b72ec6d91f0fe1262ec6d95217626d190b2a96bb890a4e27620e49aa25644accd951136464c793b55c1965b94b56c1565da6e1265fc90a1657c119073324bd0a52bc2950d32c948658ca0fa5489b8a52c25f8b90a511a3045e98e25e9c88594946c2e44ac858a918e649592ec48893893996284988c71ae2ec4c9591265ecbf88da5e42cab0a6a164dc939072624f88596215e2a44898f20e27cdb09898b2ce4f46b8bb0a62ac83a9646c41d2723d530d1a5e4e49b85da765342ecc921e23c8f9592b61fca895308732c8c85d9362765f86592616e8585e8bb60c24c8587b31c578d70c9152204859510a147cdb1194c40fa6d922182589461562ec9597f2c223c6591b12b4bc2f48d23e24e6d95923242d030979424ec26d3727a4c44ed392a223cac953206464e3)))
(br 152
(k 1 0 0x0)
(br 76
(br 188
(k 7 24 0x31d0713d2cc308a9956192ad891a4e32c142838508ab3242a26ca7a5a4408409529d85ba1a272205371371390e255c9ba468c85445e93728a8389b2b627c478671ae2ccb790f29a4f4acac224e2ae5b8d915f4dc409691ae43454a362c21929b8b321a514c891929235c8fa5227a1072dd1b1664dc9d94d21a47cac90b2e40a949d1912627c5195729248c5093b29a47c8d8b940c2dc9496207b32c8d8b117a40ce3)
(br 113
(k 7 26 0x2cc519732ce3589b28aa897a60ccc93730241c8d94d25612b23222ca99492a25e93b0b726c598972724dca6ac21421449c94d0c226c9b93b32c3284d8cb18e3d84687d23225c9593f2766044d93729a41c911512ac408ce91b26e62c8f907156284b905e936544b1)
(br 107
(k 6 24 0x13f14a4344591f13643c5195b26e2729192b292534588c72762e44acb0a52296838b0a362065089188d0fe26c518c715615e659b20b13042851b1962cd0b)
(br 101
(k 8 25 0x5b5610d95449d91f0b741c3243f8a32b654c81929524296a88a52d2514188b730628caba321662084d903184284c711920e31c9b86920626c3e97a2c24a52b07d2ac2d29c92b29231cab93d29a365850a59b24e494919206ac83e87f0b7564638ab19a28c508512044f48388fa1a4dcac95316124e959196c44e49488f8aba5e49c3787f28a8c8bd1294ac3243f98b31e2cc5e90f2be21d592760ab24c9b30423e9492f1825248787f2064dcac886a7225e8c88fa565485e91925641c8f8b729231c87893252c888c9292925444a527256334508bf96e43d0b)
(k 7 28 0x10b0869671161c45287d18e524b73029591b1225445088388f0e24a4449b21dc2368392912b56cb0847a324d894a6e2323645195e1369c91f0b70d918e15cb39190ea1a44549c97260937095a5e8f850956236528710a22445796623e2cca910d2562bca49072c42dc9582acb74a4cd0335814aca88910b7534285610b74e42cd0b0328c72cd1b0b712325655a0e2163b885a6e64903)))))
(k 8 25 0xab04f4b95c4409491564849ba4635c24cbb12b584a988fa96184508db11940c7180e68f854a6e1525093911f49cdb2be24e2348691912a26c8713b4ac638439b22ec5f88c90f24c3648789523e5b89b9661267186da066589596242c488484c90b331c8693b07f57ccf8b78a3a722be9b89ea4e5f85ba1e13626eb68c74ac6d89c9ae11e24e5fa5226e71a3624e28a2ecbf0bb42c388a90d92dc6b9472962468c88f99624e6d86d8814f4464af9c61b238d510cb4ed07))))))))
(br 107
(br 111
(k 4 11 0xea5d8a523e27c948b317e2443c881)
(br 83
(br 81
(k 6 30 0x31817d1911e4fcaf9355044989515a0ea9880cd432c22cc56a42262485390632bc4e95729a6d840a022326585daa21ec1ec4098e1962ec8d21e36446cc111b4bc4d87f)
(br 109
(k 8 39 0xcb0cb1062cc269530fa234bc92927a1d42c8658f2634bd8bd2865a44086d13e4fc4497120247c85a3216c8a8a2832d450ea1bc405430da228551025a4448378f634e638228fe29e85895842a0620ca1ada08a9d85c8bd1762cc85a4e4d41844091a26ab7a360a1a6e4e49493b26a49c418b32655115103d94126a8d90b50ca10469374049c93525642c4d51f55c2362bca10f2274598c71762e446ca0a3226c8589f4840cb5142d98127655c9497106f46c6123e06e1ec811194844f93514326c4695a13a29e2251b15aa688c9011265644489f15e5340c642c3f8af4644995706627cb9244161284cb14346531)
(br 94
(k 8 24 0x42c48495a324a4c0849aae5d442c8786f27e4dc8a84124e2ed6b2b26093923e1122042528596d2723649907b2bc2e48512128a478608b31b24e455031a165d8a795a23493a5e17624c9591f40c4844bc4a50f29e5050b23e4e4468d94ec2ca4a4a09211764ac3f8af27e43c638909265acc11b24e49b14322c2e4ab20225e3045086f12f1669a8ad1022342cd671531564784690b22c2cc7f23e24287829a760e61749902706353c37a861822ac9b14f40d1b0b092f32a50cb687d14a5250b0c72e49a885a4243c5891f1b24049cabe25e1fc508870792144593b121049a824ec8f885aa6484d088595363c1fcb790e21659a8a102134368350520ac508413161649c8aa09354d593042764bd5312f46c4d92709323c4bcc70fe43d0109c942464ab13540ccb)
(br 175
(k 6 33 0x52c59973112284438810ca2746689106f0c619c4b86d1224fc8788d0fe4d49394d1b256c9d93911221c668ad0ca4c89b08650c404bb0ad2e42987310627c4a4c1)
(k 8 26 0x8799626a6c96618e8587f16214c46d4310b4ec3986d29220c2568692723647cc111b10a32c6388726c10a4991e0932865288f1121cc3f88318226caf13b22c2c46095a1324e48a91f23622cac8892922cc8c87f1b232d0312f2425d88c842a1640c42d3b2b22325d931081a1656845a4e304b90b110d32c5989120624c4790b15a2648d059855262454508633260e6404cd2a21192cc8d0b349c2cd5b4bc46d2110609085e25e278930de154319962441371bc1f88b464988952a22844698ea98a994f1269d86695718e4a44194d42c1ecb112906c90a2a6b5a3618cb902390b2e44d88d18e1026595a2162c45688d09332c8f0958814bc5682e51b0b642976119166404588a124220ca895326a97a7e5581b29d9824645c89d10a31c5988b1192ac9f)))))
(br 160
(br 55
(br 101
(k 7 22 0x9d9571061cc6d8a199a4c8559422722d96926211b136509822363f82bcc1236958609592d24a44aa2a0db3050312b0734bd0b0a51265d89599e0a15e48d8c711e24c5d90b1562942858d0711844a9a12a2164b4929102465210992361f44788311610a42c6311a26c8f87f206304d9)
(br 141
(k 7 29 0x55ca10a12f45c8a1a521b68c8509563346c85ed432c42ac990852864042c46307341c2ed1907d3644c81dcb13341cc5d9571b21443f87120e2f45bcdb2e5630cf2865f89794f31c31c6c8710fe234858b1080ae65d9352862e68f89b17e418256429292ae4ecc288f13a4349e9192e43888d26a2f43d88592e1fca188319e2025886796f2025a49394518e1744b9761b249ca18712765f89da3ea982eca79b66084d83f97a2ec6d91f13a22d03)
(k 8 30 0xc12ae5344089d25e23c908ab0c108595659424d2f13e5ac60a0e2bcab85590647c2845796b2ba304a495727a4c49493723e31c24c9f54c4ad391074ecb90db1425e89588589715e3051901fc932e4a511952442ca11274ec464bd0af47c99041cdb182214b592b11f2bcb917a1cd432020992acd9099156588858a98932e44b87b106404588c71164e45299a28624cc994d2ae2044791521a41c1026092b21a524949430b622c8ca1627450cab90711e5e8a528e2ac9b17e0bd30420d3910e194a689b01a49b4a45c9621d42e87d08f2146390113a2945597612709f4648685ea3e21ab489b9b26089d28a295030ab28636ccf)))
(br 48
(br 101
(k 7 28 0x5ac50c18e514af304208590c11a4ab88ca724c4a48952522acdb12615e6c8cf0fa272908578cd1b64349894325247d0101ecc111b404db12624e2c85092e12c2e8852525e8132578559b226c50c8b18c338871261264b8318e218e5e94a1260a65793a0c746c9793125233c8c8711b21745791f242418608d940c2ac6c92920650c4187323e22c4a89d19a4c43f9211824085e852a02304bb)
(br 131
(k 7 19 0x80a36236a193b2c21744091913b2d61cc959632be2f4588930fe50cb90cf3644e4711323043642c422cb909233c4085c96d156428a104997238a421724c895a764f49a92709d93660a1623e13a2944985f0f626a389514844690111924e2949112a11b2e49912b23e49cc10ab26c2e44791b50c2f46092e11e1c48c89133cdb)
(k 8 35 0x1321161222c6428c61564991f2e44a8464c712e39842cc719c2be6d91f1b24843e97a23e31c7b0c7063a366d90623ea189a83187b4bcbb0859724bc9888d12a50c3d8a120238818d1b26c1062e44da36244b104e46c9312da4fc9b92f2acb18970e25c8b112a2743b8730fe2944992711a4d4a88a12860a12ac978b12ec2ec9b23c2f4858bb40c11952494a364ec859032862041192f6558a118e8d9721c4588930fe4c4cd036c939032862949789127a55c4da324c95e10220c398a994314a2ec7b2fc1424c88f22a2ec4ec8596246c2bc4b8bb2f42c86050d4e442c669312f61645b09b4641323f9720651422bc24d570a146c234831366d92f31c2648ca0612b42c508b927a4648f9b26084042f4d90632c49491946c818831262bccf)))
(br 69
(k 8 28 0xbd13625c4986d87f0e2094cb15e4ec4f9392ca11e0d24e4cb2365244d06323e24cbb069102164cf1434543a88d12a19e4e808113c3997a8c93b25624c8191524420e508bb2565949d93d0ea4a44989d2ac2bc599462726694d17e1390a54854313940c2951b2562cc25d0b24e10a5d89088f15e2845f89f12224cab0871325e81fc2b89d22a90842a3e5b4579650ea0ae93863a965ac28d2b11f0ce2ac5797624e9d88fa7a8397214714657cb309d2fc21cb908741c468c727624c17ea795b2962429b92b19e5449d88d29a24c4095615633ca110b2569482f51b2645788593e19e274468991266585ea3e6c822a5c94d28d3104994323e27466a9e2ec4d5592da27c988a315e2fc47c47ca2a364c4518cd17e27d3b11f2cc1425d8679665445e94313e1fc48a4e091464678a113227c9e97b2a257cca96d2b24d48f93b36501)
(br 76
(br 109
(k 7 20 0x8f895a324fcab9290932aea1828a579829385c9294e42bd510c11361c44395720e5e89c90729417260a160b94648f88112225ca88c714a42ccd03484799a434c10e231c3e88114a2f4cb0cb0a32e51b0cb1265584a8930d21f4528af13642c3187126e2aca10bd14247c57a0211925247c6591b29660897272404a18a11465989c91b1962ac9d)
(k 8 28 0x4d48f9824ec4a8831561c42e9591024644981268ca5e5348393b27e4e4938a118221caf91f206252a19721564788d8fe16624c508d927a41cac8812323d81a4c126c46c46494a5e6388f89ca325788c84b102284104ab94519a18c49a9e23c5187d32c32c49c868914bc9f87f15e55c8f88728680831d4f07e25c5c89112628c40465865a321425ca5e23c9f87f10147c2cc978f61462e55708f93b32caf1291723649a87f1024049589b2762448708c99625e5991f0ce50c4887f13693846cb91b28185599a52815c9110a20446cb906e25e46cd909340c42c4bca89032a64fd6b1263988f08f26c50860aae0e257893a7225640c7f064d2f42cc710b25e8388da760d6126428a132cbd08ca8e50c8182727e4045191f2724349d9591024a49f))
(k 8 33 0x28a8596b29656c6385ca8646c5249b41c8688da762429a85ca6e2368f855a56172294a30a11152e4af88d2a249d2f2c222a57863a7240c4d4518ab20642cb30b9292174438509565a4b08558b92869c8af11e26c5e97609d0aa1b62cc710721fd2111b2f45907f2fc28caf8ab4a42accd0478a30a22945985597613eab9292e45f93920615610636c559212e45f88d1368d8818389462ec468ea216b39510ab3343d85946426a6d91933c10a8d8a311a1943989504294a6385193a23c146529392564ec9391f0ce484429722365f8858a3284579b21b627c558970f626c678bf12a3344e8a111b404365031012322e4469764085292121626e2365290b36448535096174136349b61c40e69097a1764086786d95e23cb490d0b218c859560a12accd1394a4cb)))))
(br 167
(br 55
(br 109
(k 8 25 0x55ca182854324e2bc8c8830b92ad531365441a4810b92442e48caee2861fc939511064c44d8661724786389312e26c4093d21a2446590f292254a893b23e465070a2a32284a888ca364c82e52713623c9b93b21a43cab951236b28b08b927615cab8b0a864849a89b262545291391564dc2f431a362544e8af4044045091a19a2e50b1292a65ccb28a120e43c2563994321e4984c957434595371022d61424998e126438a991e14250c9708c91a3189390621a47cb98835dc0c647a3619615a4d92942c242579192e4c113b1965aca191b19e55c4e8a11454e503)
(k 8 29 0x3188b46c41cc98671065ac9c89ca324c4809571b226420c3e8448610ae3645697a42d1b26a5444d8a9a761b26789d2ac232a495125e4e45b50123e4c4cd04049497351c9b172a1841cb11072562144793d1425444d9563649a91f2024c49c8bd19e498c789b24e0558e622c19a36b595130657ca391f2764d43f87114a18cab97711a50c588932fc57814c399391268c9071b25ac509512766384b8ab18e1fc958ad2361264d8568a54644a815ca52bc4ec8d0ab10a1e43f94342c50c9e9352164c4949191564dc8399e136464858710fe2348791f364cb0870d92c4484a10c626e9d821a362164193117e2e4579820994644344998242c668bf24e47d03))
(br 69
(k 8 29 0xdb09c9b64ac8689d21e1212f52712b2cc8d93d2765242f5290ad24451aa620e1c49591511224c4e9372324a469206196544508cf2bc46c6daca17a4685299a20e5585692112625ca690f19e858bf1431190ab54d3921e4f48f9370db2869485187f21e498909475b4a685e92b1662148f94d28640c90a4e1b69d847c9093b36c5f94722a4a48793724e2cd5f08ca521fc90a1628646c1c4db24e2ac43d0b2b42bc46cdb0912acab847a0e284a6aca5c82152126e50cac88d14719e9c95f2a24d4948579512ca31c2787f11a284cb15323c40c65a761964989921e41c2e49ba1647cd9081a864e48a8851662ee9595712b32c678598d22fc948ab11a98857d430ab28618c65931126a986591a1424d85593729ab289510628c31c558992bc6c8cd13a2a65f8a98a519a26c498a321d01)
(br 152
(k 1 0 0x0)
(br 76
(br 109
(k 7 28 0x2326090726a1193055308746cab860a86126a493d2d20ee198349226143e94d08c98224e43ca4aa6ac8244638bd4646090f6441fc308694e4304878910d228860b4214a2e50b0cb2762f4578692ca534710bd18e54c419372ca143114c107127451a02060946228ab19a2f4858ad122404a69021654a48c822a862ac9e9772924d49c8cb5441361cc5190111e15e639822ac184ad13a46831d1f18949ca1)
(k 8 31 0x9da56589652be49c478812a24dc8f8ad2ae949072325349e959142524232278599350ee4ad0b11e1cc508ad10b25c284932be25687894a4e47c05752c9388512e24c47a1621658a5e2069d89497241cbd12920c294cd15e11b2c4a30b331c0ee5989310a25c5286110226c8787f11e274518af292284cb0498bd147545191424ec9492721a2c5390cb14a80809e408c71224fc3483ea5e24c4bc1dd1b1964e4ac99a2c257a32146244b294911a2bd0112728411a8d9b21269d828d61434196978af14256c6c90d2724ed51139093464b30932c4ab))
(k 8 31 0x4849387309e54c6d88f2364dc8791f0ab31c3f9960ce36c938731561642e88507f2245797a19e2026da8625454d2b1012744847111b11a4888d8f22365c832cdb0ab46d290bd0429565ca160af2acac9352864ac8589325223c6d99a40c28c10a5c95614a3a8971221b64988d08f12e5e851a8612e8589b12b2bc28d0308f3346795146442c294624db17a509660812acbf0a51022448095112a2745089718e32c2369b91921a23c8399e2344acaf11b2fcd9)))))
(br 152
(k 1 0 0x0)
(br 144
(k 1 0 0x0)
(br 174
(br 69
(k 7 34 0x1192522a62fc4f8b319e28c5d8db20626c209a12e22a65c95b11950ca595529a4f4a493b0d9434879151354a41c527216b084f4b9252364658bb3625d44293b29a4085cab210b1849389517aa8832d0f24e2ec4791b22a508ab8c70a147c8a91925214247c938971262bcbd11f2542e68d8db10e4d85093a1362f4bf0db28c33cb313e36501)
(br 76
(br 128
(k 6 20 0x46c2466388d0ac98e9c8605231234a55723223ea28970af43c3e90d2366d8830bd2cc47c9490f2464643e8cb28c31c838a32964f43189ca52464b094d21a50c9d93e26e41c4693b16646c52c9f11e5583fa4e2762ccb1)
(k 8 35 0x6d9722cc0052526d91f23642d450322b22486910a654b68cd0ea0fe47cb1049936ab81fd292064f8208cd5841fcb93042cc284b9094bd85890d0b146ca4ad21825148f9490b92c4a306088fa526d90b166524c712b2862f43c8cb19a31c9a9071c42b29caa218e28ca50869624d4a895617208242c5297a27c9185642e54308a42c4188712e27c498ac9431265985e8ce6087d0af2942e4710c141cdb16f0fa8d8b08cb14a8186683894a1943e849166a8820d2f15e1a4b28b92ac5dc5e8b915eab8594b90c62cc638791961eca881294a2145588d13a51a3215717a1965798227c5286595628c2ad1b0b309332c710675244dcb10fa53450b021461826394324e1fc3889e8aba52564af8499822f49793b24e5c85e93618e4e86d93e334509021662e50f12f26e49cb694510656c9e865a3e2a291865a925344d543206256295591462b28685582f4bc8a127628d2330465a7241cd9))
(k 7 21 0x1022c22c294972524ac8410d91022aca11390af33ccb11936c9a8658815441364fc8f95321e31c3f8af2f431ca28a2a3647c46cdb2842ad610af1564fc9b8c72a65149387f23c214b313928c33c9505595e54c4987f2742847905ea363884793e36501)))
(br 181
(br 76
(br 109
(k 7 30 0x609270fe26e0ca3d93f07f23c609651722a65589b060a3e1dcb34642f4608d223226a83929236808568c11464682ca18cc11262cc59d511452d21991f1462943ea3223c558c71721724889ca0627432c710d255c50d0108a5344a53b2bc4dc8f92b21a524568731728780926595a41c608b342c47ca1)
(k 8 29 0x5c8b112240432c8ca5e534465352a22343889b09b31c544919b257c48c8f0fe43c8f88c8912028d82cc7b10126c4988f0de6086391b1452e48095f21e2366087123e9d88089190128c870b1236464bd96918e43c3f8711222048f8a118266895a86095a524d8a11721b259a162568183652721a52c9c85996915752d190561c49189a98e26c3f82cd8146c2850b20624432ccd0cb0b32ac8195a5282522449c9566687d1462cc27a489724ecac8511424046384891b2da434ac87d20e43c8f9b257c8594310b1fc2e50352424611a18c328918f642c9b8a510b4a41251902f0cc214b914203e4984a48c9432561f8ae9796643c4a49b09722c1366091e12326cc708b25654c638fe2a652c91a3e1194fc8f88f9b28188791f1bc26d3b07112f2726090111e43c404c70fe25ccb047a06151194468c70de244478890fe918b90c24044d8b12ae43c8393b2bcbd))
(k 7 17 0x1724e42324885c8c22344d8a311910a36c8127649d1b0cf2843650713b32c32d5108a90f50c4a852a360de5589d0a19965789db0617a2ac9314620e54cbf0cf24e59a022322e494a160812e42da8c926174464a51195242f49113b2ac3d89b11a544ad))
(br 128
(k 7 28 0x58c578cb0ca6d94729a5b4a18812de274949592c24dc4e4b305798e27459a320b347c65a8a0c11fc529461b62725ea7626e48c94a1e16d36d0d1192da8d841c9b93b2bcab0528ab32d2714314618c4d93b11652c938b31392ac9f0b6a464ecb1)
(k 8 32 0xcd19656c4995f2164ecb495729a41c9489f0fa434519232b2644598bd0c991b30a2de9395914517a8c90d0af2cc339b60d28183f9461b64982de4f8a12f50b30442c8c8bd0422bc3487b1360c4419031462cca695926a434c89232944dc9a8af17a56c8390d2da27c9d88ca4e48c464bb9572764352929a6447108c8c72da234bd9352463095620e60411e5299627c6690d29a2842f4c12044dc9190d236878519292d22f4859032c4464127464668b92b655c3f9b64ecc116253450a3e19b2a65b4ba8932ee4f4839570c147c4f55f0a548c5dc60a7219a4f90b145102ac89c8fa8c94d2764d4508b154442c638bd524272919031591660f2588812f48f8cb2362365590f0b1434d9))))))))))
(br 102
(br 101
(br 109
(br 128
(k 8 28 0x14353c5b840a8229c508892ee5b4ac94d11f16e989450ab3042149891a0a94a45585b18eae85b879112388a18fe26c4c44c54545c26240a1a286584b590f4545bc2ac5b8a93128da72112a88b188da8a45d190b70fe5ac8ca0e0ad47c8b8b72724545350f1391524d8a190214e8c83e91229a60a561562824645692b136564d39450f64a4b70fe102638b30712725085391211a1ecaf91f1422cc56982139514948e32bc57d0f1534c42850d057a8a23c2850d236204548c745d33)
(br 139
(k 5 17 0x26a4cc8f85495f24e9c849a321264cd6b099a628184ba862568a8a2912232be8988ea21e8d9822dc4e8c7)
(k 8 34 0xaf2663596d1065a4a2857ade1d44ac770a52242c25796f1c42bc47b0215e4d83891f2b447cb798e14158447d51614505271c68c8638e329c4649309988ca6e534612a241c9393b26a4e49596721a558a8ab24c8b313a5c49888108f95e2045b8ab16658ca393b2ea5349c90326e46c998a8a1649c838710a8aa65bc9887f1c62a29483095615659854d3314e5690723662d1912943ca91570e220c9d90721649c9591b21e4a44080d68c8fe2062329991e4acaa91526211e8695621e3d8558a611a4383391221a47c478890a62324cc4344686350c5052729e4ec95886a3e252ab94d1594e42893224e55c9995225649d151194c48795e13220c9708d91e25c438a7a562049d84da1a2244c50f22a42c8f92614326247c8a8de5683b96660847d412e64344d9612864ac938a0a6241c4ad0b10b5644490f2840422048d8b31561434a59d2a4274610f241c448512ea214b087111a2847d)))
(br 68
(k 7 28 0x5788b9452b25749ba3222e9389b1025444048726a22e4c81bcaf3448d8578994a42023895a09e22c689260e618c7197b2d22044d9352525e4ae97615a2485d9352844bc26a8ca2e5488088091e50c8f8a143ca5216454a48c1)
(br 91
(br 104
(br 84
(k 6 18 0x2b2ab8a4a664d446d1524e26a8787f10d4c42fc4183391a23c1789705d2941e9712c62164cc9584cad63f84c9260fa2a8610ca9482163f9325694d)
(br 86
(k 6 13 0x711291cc1c42e9320834a4810aaa1e8584cac2252a48408f221646426d3111647cb991516652c26c458f64bcc71331264bcaa94d29250d1b)
(br 176
(k 6 25 0xd8a5652c389693325e4939652364549a90729a5242287b2b21c92654100c5292649a9892b222ca69811443088a8f22cc80931)
(br 82
(k 7 20 0x20ca093210a20c4588113209ca08732f2132a2a525c44388d91f5340947113326250cb992b08555c4b838a8a21c10c459068c89491907522cb892b10e514359660431169988316625c3991a29e50c8b93b24e204ac84a52f4349590f42c1644cc1cc8d12e564aba3226439)
(k 8 20 0x9989b102093464288810e28d88c98e0e21e54514d2562984a5330f204cb79352626241d82d0ae31c389631022c843d6516b23ea089594342c2662baae25215c4791a11e4352f07311e8a89792912f47ca491907342c4ec6331c286a2a9a29a4a4a49813328d846d2b18e0d68f94158c47cd2886aa2252bc91b28a1c4cc8515510e49a8a0b021e48112b30a144b790b25e2326390d22a29d072640ba4ac458998fe2141fd2f16960421894a160ae23c312642884c9262b24b8610f22bc830ab845106a091b07315c3f8b2a0e2c637841a5e13620c87a160fa2369590d11e45d4312446c9487f11b5143983898e5345954921643cb3)))))
(br 140
(k 7 18 0x85926ab81845d236564be8808f21564ea662625684e8fe10d174a894126a9488b8459430c6a08c721a042478790b208f184571410835449a8a20ea266308c711458cbc94311e468c784798e45cce97921a21a858858b2346a18ad0c413a4a54121a564568594ac236a2899ac653c504614c752c4cc750314d48a8978dca6642d5106350c47ca79394acce8e213952c58d1b12b514ce9690fe62c8596160499)
(k 8 28 0x9391f4c453c53c568a91554ccc4a526148aa022365384cd31312868b790d45c4cd750ad5b42a4a1a9a08d31256c28875286115012eaae846a8a26250ca694522e45486ab215a9a82052922a515810948ad2a48aaa21024547112f2640b3404a8a52274998ab18e08a8d90726a51486a920925356108d94326262415c4908d45493893a0e13a38880a56434ac8992a44047f101544c08510b61b4639452e2585390ab9750e25349c8aba3649c3f9522144c8c48c4a02868c72c2514aca823025c43790f15a1650b)))
(br 85
(br 96
(k 8 30 0xb195714e5d44794b25e49ca28a1434b898926a12742caaac25b4ad8142979321343a92946c23d4d11b53c2d286a021642a4a393726a9c8a28a2a4e83821d39252ac84c90b3224d4bc96915a2844694d25e4045493913941d510a787f1645e42d95e25c97887126132868bf09320c2fc9b05923c328428820ba24808e479332643f8a710e53ca090b1d41fca917906120647853256468479332cc124ad4645444d4a38a74645688124e285310a786e1fcb594b0b641cac9272764e423531202132958ad4541745089728a504498611191d4b488692b06f25e3096522a4c83aa6a1322489c9192b4408bc8992025544091a202348235310aa5a49590d0ca464a911942d17)
(br 83
(k 5 23 0x179464a089d2ca26c8591b22e4ac8691529a5a494935272104ac8bf2764c423501)
(br 64
(k 5 15 0x2364345048d95255c9b90b10d22e46c991295144cd3115a584a6894a6a202838a1)
(k 8 33 0x7f08e4348588309b24c508c231c9927653cac86710e1f41fc9795124e80935049caf18e1b4c492f28449d470aa12c499152364d48ca724c42845907f4a44b8127464c088d142084612a2454b7959264a691b26e4a49a9390ce4c48089710a1f48f17e0b245c3a9672aa5849b9152364a43490b21a1f49d90129a4e45693526237846517106614948970fe0ec338bf29e59c5987d262404411390a4932a0840497a664344c847a822ccb4a322328588c89941c40420c610fa24ca783e8de25e8588f0c44051508aaea2665051921624824d0146c07d811670a990b464232b1aea4ec5f5292ca5743e8c2564aa90726a4e495aae0308ba3488d2722749a9295c427452575674405891010d2839405332e255c8585d22a5649aa2e0fa2342e9890de232a0a621312fe5dcb395b2fa5aca3af26a4c09992b22648196f2c652cae96926e524839892724d4a895721649d4d133284a9))))
(br 96
(k 1 0 0x0)
(br 63
(k 1 0 0x0)
(br 82
(br 80
(k 5 18 0xad4045790726e23cc689789b434638612a247c8798909242c9a899)
(k 8 30 0x9902fc7123c1cd0123638d1707b16c2c89792e18c2a50f10a22c4d88304b88b2a53b08b0994bd2911729c46545080a2e4081ecaf27215ca392917e2349893b202638544992b433a9795922e55c8d9272061249c84d25226c2c8830a8a325693b2624044690e1192b48b94110a1d44690f0d25c4868bf2624049308ba321dcc49770c626c9d88124e22e12c3193b10243c3787b0aa10c8d15a1264184994e0711ec590ad1264c88ba8e15a97862c932864b8398c719c24c8b09713123ca905711a4384383190312e1cc4047145c9b97926a26a9d840d2f54421c39a520731a43093112f4a41c88720e4d4878f622e0e49d8972a44bc8b90304721d472bcd1021c594649a945282266868670d61d4388970d22048789d1528588c9011e40b64097608590a1c458c93106124358572d20be3988728a10e5788b0858934cca90b643cd12721e4b3))
(k 1 0 0x0))))))))
(br 131
(br 113
(k 1 0 0x0)
(br 109
(k 7 24 0x13527e1568a93b5249394d28a14e46d390a122c49d790c923e49d5d0a10649228f8850d24e441163192d085095223227250ae223211a8f885276284938c211f524569611565148688ca6e49c9caa227254451149139285230b92325ac3e89716e3888109591b10a48c478a923e25cb589c96e4c98222a14e2a4a996b47ca793705ba8a9c88a96b14253d9330656450ca7a3229eb190f0c748d01)
(k 8 37 0x16513b3045c8cf16205095d1829389b36665cab8999526253910131cb6863a6a2024acb729a184408912d2264b5979063a768d89a95928aa48404a74544049ca9e091324a295118e868a7962152266959725582bc2fc690f22b45b88511257d0128631ca890d26a45806118216cb9a662dc9789d0c7404c0899a6a4e5231012b234857a8a29c93842a9e11e6790d0ee559792868c867863956858429193448f88691b0a51390f6184c929c46c8f916192235231362dc48c3492f28a14a45a3224657481127156464b908330458850d4511f2dc8a90d24e16ca895923214216c8d2ae31cd11450ad12323c4d89d2dc8693914533c31cc92ae2956308542cbb)))
(br 141
(br 128
(br 109
(k 6 25 0xa12da45c5385d0ce50c4b86119e1a444822ccf24645ca395f21e1bc4e8c611e528ab1022665484e4a92b4124549391549d8599173042ac54a9e10e33c710ad31c11a408a916629cb7)
(k 8 30 0x2524694509a6893625c1bc9d06129a0c43c94a16424ca90c71dc488294b71522925999e4e42a48f8d222412e22c999470ee599812da49cb284b0f654c4094f24621c8b86f2ae2722a487926588514a08b327224c4287d18e679421661f44592729e1dc2948523e60cbb8a12a631c8305baae594418870921648c8970da1d42986f09347c54869112244568a13042865b8b311a1628f87724e2a4488214b72fca9889142538378bf29a504a2853d2928a5350f0f621c2fc9322e17e9c8911122a43b8a126e9d824c8b96d11750d4510a22eab8569a2246344491452dc116a2a320b14a44ed39232345410b313a26c7d0b707b514a70811a263976166464478568b311aa48429022c448ca1047a4e9c89987b2a44a45392b16651cd29272da584c48c70b25048691529a1829c9192b623ca496e558e3))
(br 113
(k 1 0 0x0)
(br 140
(br 129
(k 6 29 0xb926e4543a89d504504bf2ae4ac3d95d2925c4be8ad0994d44d4932ee26a6485da1657c53d4709148c4d8a50bf1c42a4b309133c514d1)
(k 8 31 0x1290912e4af88d0b74bc919372663021324a4958bc93a4bc2e50d0851f46106b23450c910612ec244b35042dc2b4db4d42825b8911b6a2899949252b886385904236ca519e094a5e42c5d8bf1664d49bac25145847b0721644a4210921041899214f31a5b4a09452444345f972104568d24e42ae4bca98415844bd4919e294790bb19e2fc891491331751dd41272604a90638b719e172599262fc324bb1445245254f14f1995042354924c4b8a91222b42b5450a0a924dc63ada2569a84b97617e3b8598d268811a325732862244886f2562a49312e1a4678770cf2945f8db1c418915649aae4bc4c90b2a62ec584851b61432662449313236c9ba8225e9c8575732da434bd92f2564dc5153928e54c5fa9e608b08c75dc93829c9922a28a59859af655c489530d216e26a4a4a293336cc712e2742ccad0b72fc448a917615228a6d97b2ae2444b9531766086d8b33242c6504a49a2304648994bd1f))
(k 8 30 0x26aa488d1362b4588a912b1b66080c114f594589725e50d16655c5955b13a184625430936645484989d11656c368992ae8f88fa92a087914532447c58a6a23e505150a0a66664c08b15c4b70a08db2a4b08711364bc8588b1623449aa6e0509a250549312214c6844a3e2e4568c12ec2c4a50d10bb332245412164dcc7030495a8a1bcb70b725e9d84ed0d2fc5d8a2a6e11a4acc726a21a4dca1a4e9c85f89784bd1f2824ccb2a9e51c9c849a6a5b84289326453d890d157c3044c92315a204ab8ab136a2847d415244484995214153c2dd1f50c9d84acb91b62fc9d88d31c36c690a916e52824cab3245843095f0de23c4c989099304b12161a229d270c11dc3045693917e36c5598d19258447d6315721447cc717226cbb4a423c284b090b11a194b996628a9b96d24e53c5f8b72062044d87712b214489172822b4cf))))
(br 113
(k 1 0 0x0)
(br 96
(br 109
(br 139
(k 7 28 0x57c7f0e611c3b8ab0ce63c50d7f0de21c8793f1730a650d4f0420f246895a1621a4485726c50c505734641424d92e5bc4cc10d50c8a88a2443d8571921d43ba6248c50c9995e5149a91e286404af959276534a790321e4655b14f2561e41f84d10256c428a1a325b8548b71334c45696b2324ed1f1192ae4acbb)
(br 76
(k 8 28 0x2c25044781087b08a40c47a320fe858750af43c2bd150772244b8578ab0ee4f9230470fe8f88684da86418a188f28454847d4114123e8c88f8ea5b84f90b2ca48c8f8a914250551085a5621a4983b95e43c3a8690f61644495311e27c55886aa22848f894a8a2528a8579922a481850a6a48d5711f1122dc9d90b21e48c3a89724e4ac5591a0932c29481ecaf3028c894a562563a89baca4553907727223ca28752c2224ac8ab2a23249a90f11f49d4d)
(k 8 28 0x9b23209f1664e5192ae1a42724c53748c4e4a114340c4e48cab64ec5948ca9e15948c39893122514a096b0fe53cbd93527e464ab1192dc14c24d1907e2845b92342d331434544d48c8ee11e41821a99899aca20c5312240d27143143252308b31194e4438971065bcc093b4ac0531129b9452762143b8932d250c8095926a505332f25aca792b5348782cc2a5411022b45b88ca1a2e5331425a444829a022a65055725220c284bb47c1fc9594522a2056100f68c9294cc26d4f0895442348150c21a94b4e21c4b8419762ac4cc26caf5ac1f8b58ce23e5b847c9f15e2164dd0d2b2ab8e4929232244819610ea266558a112e47855d4f1dc4644ed1f40455c9d8579374653913b43c4dc3b83ba3e8a84f88f95e22485901176244b095912e2ac4d93953423c8c8b72b24ec4a4af48c6f)))
(br 91
(br 87
(k 5 17 0x4cc4ac5ca725844c54d0ea4bc418b10de2a48792328647c68871)
(k 8 29 0x2ce29cbb2662a2a78ab0b326225c4f8ac94f0991fd0b0ab46437855c55ab21bc9790d4cc42d170b340410b595292025349892f2be1bc8b92710648c9ca860a1a522e495a169d85388ca8648c9597643c850a70a709e5585f09a2cc588a928a25c878620610ae1d43f9390de2524693b21e50c4f8a7214bf045cab48c8f0434419322fc8b89721e27c434b32143f0d114e2665487b1362c44688130255c9d88693218416d1504f45c8782e4d148c29c2aeb1a5627e9989f13320c918282958be232c399f26a4ec27d1712e1c4359231574fd431455bc29c9d89493645c5583f2464ad730b294e5996b29a08e17c58d192ae5452f05c91753c3089909658c4385f1fc87a162464c48691e0a92ad0102f93627c4797611a1723a96128a43c868a090227c3d9430e25f92604994e9595f24614c46853a5214348c8f13320c4b957102184379172762651f))
(k 8 43 0x26a2a602dafe505572765cd170a6434538631531acad87313b20c3d854936574142a9ac257ca396b09149c57853a8617e3249d92681886a722769789ba9626249d330ab4a445d0108b8232999292fc33aae2849793f1225589709b21c5050309313640c2ed1922a2bc508a929c14e5da86117282578a69590f05d859c515174c4ad9553622ee2665153155c55da31575ac45d3b0578021fc9f95528a1cd372526542b68caba2a62728ba022d624c6907b4acab2fca192f48c2ec23c53a328f81e4949272464d844a3e4dc5685f1065889489f1021a4a288d12626c2f8a116210aa0a1616b40c8f8bd9352a25ac8c92b2fa584a286920243c9b91f25214d572b65cc2c24793b54c54d332be51c9c94353c4cc4990d2322bc9594b20650ca79412ee2844396128e4bc858b12cc68899)))
(br 129
(k 6 23 0x33c2ec4d9330b936c4591f2c2136a795a26404c9526d90b25647c8687313a294508d1166a194e1711a2a18b911a27c5895e0b12ed411172ac1365048b9622a4858892c236d4d10a2fcac8c9)
(br 91
(br 109
(k 8 23 0x10126652d1f1721e448c4cd1f4c40cd5b27617221c4b93914a2352b04d29c2e49890614323e48c208992e426223cb910629c2cb222464e5811311c4b585c9410f642c9ca52294468b6143264850a19292e49b0a95c42528f93318e2aca290d0b62144daa2216b082e43088d13e578a905b47c2b87b0f240485a3204e95a8f8852821c423c992a22765489b2045045c85485495b1332053147ca8845cb948c9a93911f49cb089b10a42c4ca9a0512e4b3)
(br 87
(k 6 16 0x1a223c2c52322e5649c9190fa0fa6483e9722324bc499232645354f11713226cb594d14a1ec4692f2e2545330d14042824052b17254871)
(br 143
(k 7 21 0x144a68391165e4a49a21a2c48a90d150c14b4bd2b4a42a4c9115262544808a52325d80ca919a24548095115222c9f05ca5e29454943133434b79012521854110208f34494894a46324988bb0872e453899a9a116d78ba95f11645c9994f14e4a4569265889487d19250453aae172504808a51292f6588a920c11a538831629d899)
(br 73
(k 8 28 0x4bc9194d12f0b90a09335cc3d8ab4bcc09512924047d29a0be23cb09292326889989193325ec599f11950494a861a2b388b1292b25ec588ab256534c094953c4ac4ad43454b312b2825d84c4b095653c2f9510a21c43d9011a250c5894113e22d570559069d8af943095a464cc8c96b4fc4654f2721f44ac9912b4549d85c93e33c9b13f11e2a49987f2be2e44c92f0be53d17097a668782cd2f2d64ec4c8b10f60da2f95f13e26c8794e2e24bc998a793322a5aca396d2b220c53c3f15750d2b16609e4ad730b151464d811574d44a43096d2b24d48a9811fc2655112f27c4ad1713f48c2e49f92b1574bc3f82d84fc4f29c4189597317c3fa9e2744a48d0aba86548435573244fc958d625259a3219355c4ac9fa862cc638a917125e5acbaa662c68a82f95a0c23f89f22e27e91864a8a1c4a8aca33a8794d42c099a62454ac9292aa53c599692a250486aca55939286234288711a2404bf)
(k 7 27 0x9790d17e53c4cc9c8ad0c90c2234a89272ac4c4999492a2504288995943888129a45c9d90112b1a223cbb2142fc63a2a2922e50f08311528a27c8b86b0864d5431564cc3455112914f2561a250483083564b685386256c5daae08329d2f1294ec2e4b30459062cc511291e41e47112b3244ac8111910c4ac9d8c71cc8791724e4294d1528584f84bd2b2861728595d29a2fc534b32660b92ad3b12913aa484e9924e456c9921523)))))
(k 8 33 0xaf1c453c95a82284a49b62329785591942c11a538a48a127217cc086b15e204469334ad5712b22c15e5c85c94ea1850a462a24dc5289d12e514a495b26a27c559612522044892714e478284db1191c49b139534990af2a48f8d1123192598b10b333c5d9012622fc0a614d4c48093654d1713e12b26d331175cca89812521368a89984293624ccf0db52450d610a12bc8791f06926254c4f8ab1222861ca322a621eb09321421025c98e2322e4bf05791913b2c43b96f18e4cca995f45c9b929058a72b588311753c5389f17e252a889923e2ad5704711926d3512b4bc4bc508b12cc2842466792f4044c94315e47c5c8bf1fc1362869c9b6204a29352a22942e5191322fc978b11c4202172498a72a65444f8228b347c175152b6524939350a1a668c8499220de5549a861292286998d222e508808492a24c52913143cdb119264978bf2a42e429c9da868585285d93642c23d43344ad))))))))
(br 147
(br 77
(br 111
(k 4 11 0x8c832c8b8b7464a2a6627c588998af3448593b)
(br 101
(br 129
(k 6 21 0xc1464a68aaa1a46c4399f13923cc694513a42c11ea39b20fe364a90c117c2a42f91713252860abe2ec3049b97a1565f8d1)
(br 153
(k 8 27 0x45c8c85f27653caf8cf1a20bf404688d916e15e33c6c8ae4c4948558cf464afaee1172ac9da420ce2049d84f0ae2dc5089915e0cea38678a90ce258a70ee17c2ac7f16b0ca478b5abe8682acaf0af2a4278890e21e4568a103e0bc2f85590222e478a68d913a528bb8a9142af84792921a4c85f9452f43f8bb95133c23c771ec3041823993b5dc4594f1522749492136c4a53708c907304464ac9374c44e8b5a1a4ec554d91072dc4e4cf16b2326888c97a1a9435295942d6908d920269c5b91913923c4855f12136ca19472620fa23d2914745c5153b29aa08214d929a24260847a8221a6889ba524f50b)
(br 177
(k 7 25 0x6c85284e96e42c989212522ac7d12a2b45ecbd1370bc6d8770be29e2bc9914113c3643e91e15ec686c8994641b24c98213b2bca90a08d9184c697e10e3129082851b2dcb090b0a54342dc9934450c5ed2b23642c6c86c99e2166885310e51c7f)
(k 8 29 0x50483236a293d2620cccd98712a4642be9d8452623198f2fe56c46c4184c93945c509561392ac6926e2f45154f11e1fc2fc4ed1716eb58a79292be5aca099e1191b43e95908f36445d0d1415ec98a961822c26790e51c52c28a2b8830be434b726e16e4e8790d1182278671122421e4468891824b850899204464bb0db29c548b58990f22048d94b10656cbb9193640d450b3e0be36ca50d114a5f89b90d13a1d4949192022a46c8991a40e64345f95e4c4ad91925229c3487912a264514c115267c4093714a3d86089920251c10c5f1762a49b8732f43448c8579321d43488913a1ec6084e94a2a46c85e97e4787f0459172364dca11790cea421e559344485290a50d12343a87f17a2749b8454642ee5b9b20f22747b0d106346c94a821162845d5410835dcb28d90fa408ba9521166d99ea18b094522a504d195527651c5153d0ab3048b8a0a564850b))))
(br 91
(br 108
(k 8 30 0x46c9195b20e14e2424345391b4ac918530ea344388b32fc3e88d91e1672864688f0b4a5883b1e1662acb99830b352c2cd3333620d4f1210ab48d7f1432662cc3785324623c3887d1ec236a792314a4ac5c8f210a3442145e9666782acc121a50c3c88f20e9f82791b2462cc570a506d2643e93e2365043a8b9336614a89210ce272998a525248cb106110730433841a8a2664fcb08a29323c97f2d65cc264a696648c53d352521f48da1623617e598a52022665c859899a72534808b13122154114e23691833d330de5593a10610cbf9392be23c598bf0de3443192e08a53caf)
(k 8 19 0x1011822142650d0d146c1bcab13a11e5884d090942678514a14c416658ca194248c3e8a714f4cc4e88b12127656c458a70525da721824cc2149f89d14a5145894f50c67a52117214908959565ec4e8b10de27c8d94514f16cb9059a668c82662cc4cd23252584a188b0e21f46898d5941b51b214bf04552911a1f45689d142464bb129634a58992662724848398d2f6534bf8710e64cc4cc1bc8d3044ca562e4a795e11a4340ae609422e49487915a294408184c11324287d14e22c4e98136c1c4a086d11b0872cc5148114e6087d1332144a491af60b936d211212524645991b2ac0e45148388f2e49712916646d0112942c232a298d272184bd9762723043d86d10254480899284bd))
(br 109
(k 8 26 0x918c25c9329c89711a1f4208891222a4aa8ab2a24a426e9c97f26253c17a948299728c8262b29b13024a44f95f2bd0d14107f2e49114317a8b8c08a197aa28a79561454e4a0a7603fa861bcaf0f615e4f8ab28ab085794510e1dc3f8859654cc869615ac0de5c8a941cc113312341ca513a17f0731ec515070f222e868b917a5acc10c16142e5430fa2a44089d2844cc4cc3990b2821f43397a20c4ad3b14a1ec58d8111627453a422722bc0ca9b846a9e2ac3c8b91020f6af93f10e6085c916122548a19322468389c86b27c5389d2b42bc4e42bc9b89f21a4c8d64843e87515225c4e87f2cc302244839192b4cf02450d10a51485881a4613e2cc3b8ab272a089ca762769098241d4d)
(br 76
(k 1 0 0x0)
(br 103
(k 7 23 0x1011422a44892903f86d404919791296049a85ad014e42b4c69175cc5988a8a1302488a186d0ad245191655151b1174c42f5210b316255890a6606f4045695e2ca1512b4a111216cc79813445650b0ad236a6826a5988d16b294504bd1621bc5050746c2153310748c558832ba2bcd9)
(k 8 34 0x1a41848d1126095614c4b8751161f4539430919824ac9d97621c48c9f1010b2a6691a0e1c422e0de27c4097e60907057a765585b08d1dcb10bb2369482bcc125441c8d9311624888d8839765284f8f215d22e9193308bac620ca1a5611eb9a3213b2143893a008c7f46cbd29a4fc948c129e1412ac8531e4c410a3f9335cc45c9714e26645caf05598246d2b11b294438594ab27c48d8d0ee5489190723629c4588da2e4c4a18bb0b61c446cbd055a364788393e1dc2b8872e42f66092b20e214a10ab2ee4ac869612b24ec3e94328e504a787b23217b3043d8a545d0301025649a8833052b27e40c2385324655899a8e0f64f8710fa2f48394f11e6c84790308614c41857a7617cad0a72561e4ac8b91528582ad1b13e2b45c96611b2ecd1)))))))
(br 92
(br 108
(k 7 25 0x2463428d853c5290627e5392f0ae4cc4fc4788692114a1fcb09410a5a668ca5e20c1fc5712942c0ba9586310e2f49708511e1d43f9565986896223256c9f09fa569d8bf11b29a27c94a3e1a29196e11e3428da0617b21a59abe15657907)
(br 72
(k 6 24 0x1b627d4123e5644792312e29c818873045983293222c8384f8a70b623c4188b20615e2fcab0ab41c2cd3124621c36d174642ac2ea4229e46cc90af2b4484b112142c6892f)
(br 109
(k 7 24 0x41c16c47c8b16e408af13a4e44f8458a194e2bc5991713e2dd211210c264857939116116558b316e27c990af16e2cc7105997b28654c2dd1f2142f4490854ec2988315222c8185b95e2742dc83a8a27d411071212eca109ea8215e50a662423254d26207f10654c228771664c83f9564c443857a8a28a9d84d085154908bb03b9324f83f8872c21343b8bb156132578712624843c8ba1321328f91211227ca91331068b83ba062b4c1)
(br 63
(k 7 29 0x2844ac60428285aca6092310b2562b8508fa194ab0b325c132b28d60852845b1a22b45482ba3e2745f96e22c47ca52a616e58869047846c332ca5f8870bf22c2b9561443891f2860e2598971422c4bd0a127c3b855a0610713e4bca18b348caf)
(k 8 26 0xbd21648c4482165e88f5043495325e20d211321dc4ecc105992b4cc4781d4c142ca108c85ea424a49896e42c478872461dc418a116c305030bf46c464319210aa20c5b8570e2264598a50f242c97931142a285b8b31824b841cab1664f89d08391b2fc4e962090a9e4cc8b87310e264a285097a2c48d96e1dc3c89f14e23648c858b322c8189d3242325b9211924c49485b12b15c439532762b48386f47c41c304a912e2743884b96e16e6485710e2c42d89913e2b4a192f1665789992f182204348a51622962c51f0de21c8589f2762b483881a36166a287715e688458484c14ec484a125e0dcb284595a276588a29922422d89d9a210a3051f0ad40cbb)))))
(br 87
(br 109
(br 72
(k 5 15 0x14c378ca1928688913321a604b08991ec8b9820fc5e8ab152274538cf)
(k 8 32 0x2cc5387d1562545489d21a6346793124247c1044c4298a70c60fa818772c62cc4c4bba660c24c965324294711595040849511a266232a988ca6e6049c98b22e5499611a2a4ad13313715aa993109d50c2f8568d62144acb70cb58421ca70cb6049d90d0ee47c918d083f93a2429982aa6e4f44dd5110d2ccb292312147c5ad8d0ee1c44289f324549420bb9530a74c451503326142599652c6242999922524c941055a324c4a932c5b8bd5ec284bb09591f32cb69590e233cbc96112a4f49b8bb15a2dca09315341450d21d44288712e234508ad08a58cb39552725648a94f5ac869170a2a3245c3190d1195ec6d32c91822ea59030d627c464331ec2994f08e48c4a89750c176a18b71bc4c4a0a9a14d47ca19170c60cc918fe1334e44dd1921a5b4c084ba62165514aca9a958a283488f91a13e4c88fa1a48d3315953c4b9661665148bac215a15314c4ad392869992910e25cb0917484c1))
(br 101
(br 103
(br 138
(k 3 4 0x949a24844acc9)
(br 129
(k 5 15 0x4cc459172c22b43d8870c95145149993a234274970ad1b44e48b97b31a5ac5694f26a544a09421a24493d)
(br 149
(k 7 27 0x131274a09612de14cb381b10e1fc2385b29e63c5dca794358c218bb9664849993706918d4844491915252c9c8ac9412865549c9b25346356126aa9807c8312c6bd4711914259c4dd330fa4041f47b22e50d6b09d119272484a08d120ca394d2d62329b84366c3244dc46ab22b2418891524b84485ad332843290114a254b98998fa25cab)
(k 8 27 0xd109e9a23254310e234c096b296544116548470b61d4369450fe21c4b8831a237a282d197d26ea182554313ac496f0731ac6742354313a6ca321432743251915ab08275192241433450d15a53cb5935296224a09592a25083990d1428088c8d920255816ea19a22744287d27237c2a45cc514cc192a19372c25046f9354c4324aea9e232809671129482996d0f64bca696158c14298856a6e2326c8529452524dc439a22864bcb098f2a6b18509562d650c8914540411668a1a605210390690a5364d10f61414cc9e8630fe234a904294a648a99422a6558549334642a4509190c60e23e93a40507))))
(br 100
(k 8 24 0xca9d9890fe20ca79af32e2ccb186f88b1a411634a5640c13215c95a865ac5089e9730ca4c447a720bf54cd90bf1be15cb9ac226290a2e10e27a4785726e4a4a889623e45d5f13b5940cd3310d2422a48c93112150c9987f4bc5b48c9072c226695883a4211945d6f2962d6bf8b9b1213354ca59292c25454f16d16d45c9da5e2328184849a94728a4f52b29a4bd310bb90d45c9491926e544b09076bc1f4308a919430450aca0fa2a483919264284df2ac364262a18ae45c83919068a669789791958c285211212ce595510d925e9d96e0a291f08e14c4b86d54d3b08650c8184b0ee1fc5993307e57c4ec1991930e57c908474bca709d1534ac98a2a08721a4bd3923247c9489991f3041b29d8870fe5acaf94e07d4cd210a90aa18c3f933232a188691910e5985089da424588ca0611929c29a622422664f4a12dc5ad3708737c7b)
(br 129
(k 5 9 0x4e42744ca32558a6931272a2898b1a22e2ac9b93921c3f91f)
(br 89
(k 2 2 0x52c87)
(br 67
(k 7 23 0x5849b90d092509b24c4ac8850b18d9295290a54643649d0492b42852b0730610733649597b0ae0ae3e98d0e25287f26418c5091a08c4ecb18a61b2344830d210112b484429421fc6f9292325588b8d92724648092b2c62644687f0fa51c8906108f45cc1)
(br 91
(k 8 23 0x3992108b10d22e4bcb687b2624844184f5392854550c2654b1411a21b4529590a228498921634465291291452643d8fe04e8fa0c66893d23e4654304ca86604aa91f29e4f43084d1422283e91a2ac3f83f83e94a4183f8a66c8a588ba862b44a8a114b2ac2adb128e22c989290d9464af96b64c294568a108b1061fcd10f614c4e8ab5ec5ecb988f06cac25f54b0a60f64196f0319b29d88d13b59c484ab58c284a283e84ba8a6c94b28e2b41563987b45c2848312a22c554a388b242869312322e620c15d193452b08ca8612431819ae621a4184eaf621aa583f9194a45588b2625484e4bb91a13c5456525622c545192620ae6885110d4a490809e52890ada154a89070fec797b4bc41c8bab21010fa51c9495f12aa288395647c4797b22e58ca188b2424c4a68a950533)
(k 8 25 0x7708c901143504c691e063364689192de256a98e607b52caf97317e99838a628b95110147c4645f86612f54c9588b12e8382d87b1012841994d2a2868435011533646888f2a44ec4794b12e4c423cd958c4646f85b4a49b84bdab30263c4e91f0d622c9d84717e1dc45c9728e58c2183192f23c9490d2564dc50d734844bc6f88b1a20f634906173264479312525ec25680a1a14b265191520bf2ce6c8772625ec47a2e1451cd4f0b188f404364a0a2e2858d04506154c949312f64bca29512c64d4830831fc20c548fa0a0a561eca990d26241c9784526a50a4237c11e309672424ecaa890a1a1b25095929e2a228490a6e4d45053d14115948507042a422947d0665554bcb38a116b2a251d7716718b4bd172b20b9b1e9789e2ee95850917505011534c40921a48d0fe464948a91be2a64192f0d61dc2843b912151232b59321328b82189923cc14ccab)))))))
(br 108
(k 5 15 0x419422c223450895304388992863443e92f14e47c47907)
(br 129
(k 4 13 0x45cc11172ac4789131a4bc4587f1a233ca2899)
(br 143
(k 5 18 0x1823253b2d6534bb1161fc478ad1522446f931232264af933)
(br 93
(k 8 24 0x2999230459c4354327a2023045e8a1a42162348d119251d2b51417e3454519e4bcc1a0e09f41ca1a6e2425cd1913b1be57ca192f28e2dc8c85b22eb18570b113b3249d0c120e106648bf22e37cab12128a2b46f84722a948809412c22c4b5963069276838c92524bd4b0a0a565ac6792f0c9434c697b162a98a396623c0b6ae88c9a24c4979532524e45986795a1bc4f4a9868a324c4325591664a4df0c92f4344c117d17e8ba462864a4508d114e504a9)
(k 8 27 0xd11be52c958529162dc63c54a0e2422dc389291a22b4a191729e43497a026789927604c9422a48c86912e194488892aca594f13e15c8695325250c9b9820f6264b111e1dc2421824ad391be1be9885493a20e9d94f0c150450420e91a6651cb1891a2e53cb0a0220252956344569432fc1825f9372c22844c92f19e2dc54c6f891a72272ae92f16e142b28a99324ed070b74c4a787716619ea5943324484808910ee1c4a28732522c44c88f15a3049794319e5e8a7)))))))
(br 82
(br 101
(br 108
(k 8 29 0x10b1060ce24218450a2e4789e87510667899a6e11e4c89987e1324e95617c3e83b8859325988d91928e54c2b89925e23cd10a785f0f64bcb327a464408612424ec41842a2e43846c4cd1913218c339561560f95f0f613a1793b11a0fc2f8c929c1dc908f2242465430a09522843e8d12be20c4692125c46c99856caea664d4bd8871a225caf91b4bc214409330c21988cac620c4648d0761172356711b25e3184bd1911aa588d8ae2be45d3b1412c63d87d1192769090b2dc31e5b96329e5ec3389719e4dc3b95341c42c8b8cf08113a2cc538ab2dc53ca927a1ed2b0b328241c4494f26e236af8c914f23c6888c91a166999030d254d1f)
(br 84
(k 7 26 0x17a45c8f2166fc3d8948ee1014a4a78c92a65d4ae95b2da0b3404a7a722728ca5e2ee274df93b1b62dc3d88d19c42c2752f4f423c5ba6208342d5f0b747c22e5349b8c911e4649e9472ac3b8c58f640c218d12fc1c44a46100d23ccf0a99a2a08df4cc2fa9985f1122044784711a20c3b9010c645c5b8db2565048b03e2625d897)
(br 104
(k 7 21 0x504850bf092bd8215530cc5ed8f0b35dc3b85b94e57ca393b09721c14e57c4c8752cc4391619e2dc65c2f93b2fc44a8a1372cc4b8ae16e2d61cc5999e1dc438a723e56856a1605084916c30af623ca8885a42324449034bc2dc33c858830d60ec3a8978925994706616ea085397e4ac5085711616e9d87722e51533)
(br 111
(k 5 18 0x4a4ac88722e47cae94d28a4f44ed3913a1c49887915a2cc40941)
(br 128
(k 7 19 0x13a2ac508bb12b106176a988f08950ca88ad0ee19e2dc8b07110c8f8bf5142744bc5b08b33cb30990be47c6790a15a2a64c86310623e4587d062634a89022d62a6bc8bf28245c40a761172ac9497d28a1e42ac9d02557c2dd4f0812fc9d85f95341c2650d0b747c21486942998464a7067ad64bc9d902286a78ab04baea57d170ab58c418458812524343ca660f64e8b592f13b45cb19762cd21)
(k 8 22 0x2f2508508be47c3b88f08b20c2643c96e141485630bd40c16e4a5514cc5ec265512cc1c47504baf223ccf0792721a53104289e1f4bd9562f25d8ac94f15623c2cc690e24bcb0b1a11633c5d9122fc4344c453cbc942224ac91f5145151910a2c29488faa2166224478bf14e4bc5593b256116428979762768ba420921ec710730f615c2cc8b1321dc50d2f1421e453a662422ac95a166486788704381b8ee25c1f4cf324264892ac45d0b0ab1ec4782f91622e3c80c664aa62fca187910a539031025045b8b311a1c49d))))))
(br 93
(k 7 18 0x2721422b52105f95a14e838cf4042b450a2e22e5b88389215a5888f93913d48c598bf37c22e4055925e2fc448b129a46c948df20437c838b710a564a88a157417a8390117e4f48fa8228236d31145089485190c9232818a9)
(k 8 34 0x464852dcc08214bd3644b953246558890d22743c93713e24410b2f4ab252534988910d24dc4f9522564c423cd913e17c398bd324a186c8a106c99e11c9893d1924294d13a1925488c91b25642ca71225987110126406ca7a1a44791911a54d1b24221c4590b2cc86813e6c96621d2329a4c4365370cf2169584ac4696e42cba89113e514a985f29a1c4cb86925e4189720e324d10bd232568599621b29d87708393308526648cbd12a17a3388f166558348de2025389711b20c3b89d9072b46889f1625f827aa09512724c45686f33c4b89f11920c8b8a711922c649591328182fd0728a244998809214ec4056f14e2666495f25e1dc418d913e50c29cb3162264509031ec4ecdf0af8a90f227481966544989350b6484488ad0de21ca993b26617ea6897116324838df47c1072aca191f324214b30bd16e4c8910c92a44f82dc599426784b95a19281864a9a4c4db)))
(br 72
(k 8 37 0x3d91b0ae2343485b0ac97e5454d2764844e8a917a2846786112a5580da5fa364cc67a821dc438a0829a4acab45ca094f2361dc438a112a6090647ca189713322e36c3b93e42c0f66c90314247cb3055a323e8232478fa1852f0cf0c927c8591f1b22c465c2d97e83836d412622b2508c922c2ca0e4ab2621dc3090b19e2843c91f15240c2fcb311656854c838b12624842585b0ee47c45881a76274af9170a62a4a197e1628d88d15a2844388f25e42c5994e0c11561a48b9330de184818ad28622d1912e27c5389d2764c8649be13b117364ac90717a5f94b10748c318a125e12f33cb313e4cc4ca0208519218c2d86f12a25c5f8a10ea678891165644087727627c4bcd923e41c608a713237cd1)
(br 111
(k 4 9 0x19248d530cb46454d1f29e2645b8a7)
(br 109
(k 7 19 0x32c8389928246440ca713e33c1923f96615641c4e87b514464ad0a928a5b83b85685332c324830c60fa5991922e48d2108b996325310a9534324bb02f4a12524c5530c62dcc987733e16e918b31452569d859a3e23e908cb20645cc1)
(br 101
(br 129
(k 6 26 0x3249e8a12acb197b0be1fc8d88d2b64ac458b321657c1f50d15f2ec364cf15a2325e86ca8219e2b4d10b322e4bc9e9322169b91f)
(br 89
(k 7 23 0x5ec990f64c48c88f116254358cf09493152cc90a14ac0d64c85709654c479a2234568508992f41424c48091b4ac3192f2be1cc94897aa62dc7f06ca961166884712a1fc6484b2a64dc9594e0b73650b0d12ec42c3252f3041b2678b7484085304859291fca589515a14ca284912e1a410a609b2324ab)
(k 8 23 0x23e23c6487f0b6214192a98a59b22dc28460895214459210fe4ac8f8e62a622e6488b91e5d84d49498518c3b8bd2f64ac5d86d21a484a9ac6282404908692621dc9582960f96e46c9592131a02d631952342388b11f54c9d26e23e2dc8314b10626e5e91b11e3444a8890832ec3999e1a220c648450fa5ec6784f11613a5d92e19e4a4484d112e2746ca160b758c3e88d14f45ca393b0ee5ec2f88323e2148d88b19e54c5301c85553c29c7f12f62c8383f01cd372324049890d242278808fe5ec95ae62824b8b7ac60a63e88b91e558979312565ec2f827aa62f43447f0b733c8f839ac62a645834497264ad)))
(k 8 26 0x4ac17a538a98b72369597625e3d856458966274b18a942c2d88b02c96622cb189d0fa254568531522ecab13e1762cc6891e16e29c830d148c2f4cf0cf14e2044e89f0b614e274ab11e508508b12623444bcad14e2a46089940c050a56344b708e5985b10b12f27219e8d85d0e22545688b2cc2dc6d0a609491b2cc46d2b27e57cb715ab289f5cc3495308b48c818991fc2525e44595942cc098f07e134649932720b0992156608b10734042f81999e5ba360b346c98939216b185991e16c46c6911b54ca688da061dd4f0a09825449493113a2c42ed0127240c9085d95a2a46894d0bb16c5087f1329b82cd4123267cad9631294ec3258d13e3448095126240c90a3e2561b4d186323e58ca28cf0504d11b43e82c4c113b345452422a4bb0559423f95341c094a1659860a824d4ad9212b25349c87b2dcb1853a3227c50460a7a236a98c289d40420d030b72369193727641cd9)))))))))
(br 92
(br 157
(br 91
(br 109
(k 7 17 0x1360d65e82b94151415d9d13956c4acab12b14c4844308fa56268564991412149c84da421e4548a30a620cc10af23e988988638ae0ae8f8ab1d453c9d129142484a7045a3e2644e9612721f45390d27c22ca092b21e47d07)
(br 79
(k 5 11 0xca55c909591212de4cc8791542c24d2f12341c2969eac20ca98939)
(br 133
(k 7 23 0x28618241861121454538871692964b89d1521369ea9e0958be2a54327a63cc992651420d6304849353d330935bc6381bc731266bc4f58f15667c1783f28a56c50c8322c56c498a71ac4aca28d923683817c8b8d14ac9986f0a0a965a49099329227400945152538958ab03e20e2f86f1061cc5318e9784fd211652aa53cac9431924549e949050a8258d4514314e90a564cc53d1b18e518a29610a34a4ce95505e2644f54929611c8b9792364cd0f)
(k 8 28 0x5085704acaf27a324b793f29a55cad8bf13d34565286918959825a48688694550448d290a6a829090f10722a5888a90747c59405753c8ba56484a09569885650732e57c9fa662e641cb1ac22c215622e398bc93931e45c90955292434ab83b04ca864e4aa9752924d8a153c55d5f0a7a0e2fcb08972665542150d0d66085390d5bc8fa8248c3648f96217e2c4830c128617eb2899a2e22c639152ce324b0883a724848f8b12524984d8595392ce345070919165f8ab0bf4a4a593d51426ca5917142574aa96923e58494a1e8d8304730c128cb194f10611f1211a2d18c664cc79832c609947d2914f62c3985190645c5696127231d1b10d41c47d332be50d2f))))
(br 133
(k 6 20 0x5e44a52f31c26448941524ac8a0a4218e5685dade25e8789793e1a258863ace25ead89091b2b252456a9a15a8b868a863045048395620e9994f)
(br 76
(k 6 32 0x57a865a48787734256c489811421c4838c0a72534b08a722e4ac8d95336c4e4472921427191f25e0e331c8792f23e25c26cdb10211f504af1225e87194325e454acada236688489622f6558c9)
(k 8 27 0xa721e2f426c8391b36c8f92b0db236204a191f0de24ca306c94a4c4b793f23e5242296520e2425eada1266889720605f26cbb0b29362ec5186320e4c433977083936918ad2fc2064c4bf176a98344a518e4cc5e9030db2b49f026e6d98927a5e9291061a43a8a11b241c988d117648d432bc484988b289f0e2294819a21f4348b092146c53828ca713e6d9173241464d9392c4484869292624e48395622e31c578ab2ae5348f8db1921465f9c625628227c53c9995d27e41c8a9366d91b13148c2aca188145c26c4f93357c2f63098e344224a706f22e41c9191b14627c688a721c2bc7517660822421cb591b36c2eca310a29cc12be14ea1899a0e2824cd390bf29436ca111b272c085f9c628246cbd0bf282a484f8c094e25c3b8bf0d2146558a09c62bc28d314a42f49114f0fa22c839431222845394917a2bd0f040a826c8839a2548608558e32a52f))))
(br 167
(br 113
(k 7 29 0x57d2931d1b09b4841fd6b05b98e378a592f20656cb09372625989109ba36a395311b45c4583fa860b7484a712e04b2dc4d95e15e95824d2b0b72b43487510260cbb9470c616ca995f14e5744495b20631c488bd15e22cbf0bf0972dcb102145d49d4ac9994b2dca496d2be294488a71164f48399217a45c9e93732e2b4458911322fcab10714146c949572064dc9594336c47c4390722e36ca9)
(br 109
(br 100
(k 8 27 0x8c89fac227a236489612b24fc9485c51b15e40c9f92b30ea189496128e4ac9f9552d25648193326e154811612846055f21e1190ccbaa42286b6aa609e94554cb88a746c8190f2965a4aa93f14245caf959272c488c8c655c1292328d90713252c5391e1843984cc851fc28d030a31dc8b92b42c57c5993720655cb288113d2ac5794914242c6929a09141c2787327e40cad94b21e4ac42d330ee21c5289095603788b464bd94649883ada4a45994d0c245c3e8c715c50d31)
(br 96
(k 8 24 0x5844ac818af0ea2848795f2b62ca3b91f29698937216232998b2a3611e2869991b1455ac26c4f2c2195290692564cca1a722162162ba4206f28c5088f10a0de558691392bc81aa6167102484a293622ed484d92164c26c2692210a124ab09b092638a30c7285410b29265988392b1061443290b09b20426d3323e28c26c5d0a12a4598508a65b846c8694308f16e85a52256a290710d4e432895b0a1662890f0d0a528f88ca2e5340843489b2720fe5782f83a55c3b90320e4fc5982511e27e42c47ace23640d3d09e8c224937142a0850d3d256464998a12725348390f56499)
(br 94
(k 8 32 0xa993f47c46c2dcb1a8254c858b314e1043089b1414ac2dca1aae286be8a9985584594a9aba286a38b0a7e94895922252504598af27e55c48a8a28281827a52cae9535c5192ee684308992565e4c99752ae232a2a660a95c45b90b266aa82448594146c4da922664a55917116e87854caf9454f444a0e2828b8a102f24289115a724b0a0e308892520c29588f8e61128ca4223229c9e8732662bc9590f2aa2ccbc8612ae4a53708b2522cc538992aa2865096125668450517242724504b71075e539)
(k 7 29 0x108694845789d0724f4b096f0e626c8ba82564a390f3062329f89f8a0a424f55b26e13a5b4ac98d09a2b43a9472ee9584e48315c29c4987528c5353111b4cc4e424c9ca324cc9894d28e43c9b92b54c2668c92b13a1d456825076434c496d2922622683ea6e5acc289b27e5648baca10223e11e4994b2c64fc9b92b5042144511b5fca389cad60fea49211495845788d96e2b4988574a447c908479465ed57))))
(br 99
(k 8 29 0x12f0a513625e2848788b24d1b0ae25ec188dad625e31897a6613228c0c68d82644f04f08a1cc7d14123c5b14d17c28e688790cc5946c88e5982f89357c2cc831414fc14b5ac2648f2be1ccb347c28cb2a0e29a2b8b58a6126308594b31364582b817a5e51c55c934cc5790f2dc10e8d80791b08b0ccb711b14c5389b0e64dc318c115a41c408992663f84cc4bd1b464ad8a11363480be8d84d2cc9b94d11e304569072d6a9851c4f23e54c22c8f17e5dc978690fe5e8b29471bc58d17)
(br 87
(k 5 20 0x518b74ac4794d1322c4af8d117a52c8791f192146a18b315a41c4392f)
(br 169
(k 6 19 0x86851894b3a505192ac8f87128617aaf85591f13a29c5686128e1a45494a23281a360a346c6493125617a0d2309412ac50421152146a3a7227257d4d0ab15c40c630ab23e4ad1705730457cb1)
(br 91
(br 133
(br 108
(k 8 26 0x94820c54a86959b709713c478ab09491e45850d2b0d14fcb334251c5154d12b0732cd8b12946c5d495a921493628c8b12aa564609452ea485330b1ade5643991b2c261c999733060c2c087f1462a5070b34bc5c4508b1312304a09792fa5b4c29752c22529797b2aa5649fa960ea4aca29490ba21c55c8b0fe2c44e8a91421a22ae3a9450736bca38970ba4784b8fa1165583f93328e524a313330426d6b13341c55d1b0ab4bc4a417499a422869f8c112f46cb343450d0f1451212aea085189b4fc8794707d4cc978de10f4ad17)
(k 8 28 0xbd11e514b8895a826044654912f232908b104297a22c958a92aaab8a08990bd23ca492f4f42926494213f282275211525649e97b29660c8d8a341c10a949492429994d14b08ca660eca592645c9f807649a324fd291192cc2cca30de2de41d2119b4ac55d0f34410ab091514e1d43e87908508567cac8731295948b95529a386a094b2d260424c312de0fc909613444846892f27a83985162166508c0a56204830484bd4641194a4851462c43c9812425348388e17a4cd2b05f25c50d0f0d15cc58d4904f2cc45c2f04cc4993f55c8795b1661cc2492115645c8390a25c8f1421bc4e93611612950ca391716f4ac52d33236688b125e28455c3c86f2a4a289d12e534a4a1a09b55c04f26450c5d0a18b65394525e9497b0d145c2152121e07f30ea189721e9590724c1cd8302f94e484689660de52d3314625e484a1133194c1))
(br 141
(k 8 29 0x2968f823895aca5188fa0e256a38948d9296256b29152c661c9c97350c5943090757cab857d1f2ae524b99394354109d12b47c5186f0933244e468936272838990c20c25086c97e588408484472e652c308992ca242a48931822fcab85fb1e4344199b08a51c52c365650c2958484b32e61848684557c5d4b8a72a09674644644ac1b28c96623c6095717e28c41a825583646884120e51c4ca822846493918259d3d0b12424e5330a723e5cc29c4192663c9988f0a900b47d10a19894a9606cd931a28c06ca710625c20cc12661a24c81f45b3264544b8a59a2214afad62c2344214a32422c48a9921b21b26888e21a4ac30519282b28428c128220c548339b25584b8b587d23c5aca9149614238670be399661a21a2498a12ca3186c83b0a71fc62c8f08f26423c6f0c25ea5e16313650c365395049098b2be2c517)
(k 8 29 0x10a3398552c9086095628c4e97b10615c4e4451712f44bd3d2b251c4589b1651771366c9ab12651cbd93d0fea183a9624c45082da3e15651d4d09893928e2422b956524434a113a2c44e42c4a0a422728c8869214bc14eb2a866c82284296664825d432c2524978833441b297825e609336341fd6b2b22829088cb0e25e558ac9925241d4868aa598a59622fc5655714620c930571430a34bcb317e2c51514124222c4bcab10255c998591652841bc9b2f412e6885e8731f4da88cafa34a9496f14e22c439331068fa5609e11c2f87f2f656c9094d25e33e41abe1422f45387f45c87907)))
(k 6 22 0x64864a2e119136304b395b2624fc5248f1064e48ba8218226c4793131620c693065dc08220c9ba328186095a2ca999560a19368d96b2c440c378c91464cc58abe15630457)))))))
(br 162
(br 91
(br 113
(k 5 12 0x50cb084bd2323663853a4226646cdb1921945882bc7114e21ca489913636c2493a25c45cae92329220cbf)
(br 133
(k 6 25 0x1b2554b49610d95bcac8c14acab90d19216f4845996546487890a364f4a488b095a8255d2910f52c26579030519116b5a4625e4ac9f94e15721e95a2e21e998909732525246d88c97a61cab97914e4cd43)
(br 109
(k 7 19 0x4cc5194d47c5048f8412e21e48c8a09022829097a2c2a48295392842c25093a2de505310a30a3a7215d47c83262639171652625ec9f9712924a490a4629c59b022422428393e09f0ca4c9171062ccac9612424a4a195709e2ac9c89b11e284c1)
(br 141
(k 7 24 0xb08c10b2abe284bc9612d6242ad8ada5658cab94750408a2cd654e40813451f139364b109e282479171170d950c9b16518422cab12b12b2e2a091f12b62ca193d246524568b12fc59c8f88f8bea5894a1e0b32f463883162344278610bd52c3995f0d119211c9c8830c24988f0bd129324a71565b424cc112b484296599b22564e50d15a45d2f)
(k 8 29 0x25c4c86ca1a5341b297899a624e4b094924223e364998a128e4e48689d2c4558b59922868c85045d304484bd2cd2b13927c5acaf11627247825e59a563048c931126166b588b2822bca38cba722b49e89f4a4af8bf87f45c4e4bf1292422c46894713e878458991a24a45589f22e4845793612128d5720e23257428c9f3022caab89d0d14a4b88a12424c42e8ad1825d41cd4d0a485524241c4589d28cb109f142304ba8bd52c5c4988b31629c85789b03e95e43c3faee1365899711e2fca594d20eb585f845a0e2cc9fa662961322926888126295a5e1022943e8bf17a4a49088b1b2558838992b62fc610af45d23)))))
(br 133
(k 6 21 0x6c8930db1764dd0727a1169186ca5614e648b785ea325683f966232a59172661669482ed2b26636486864a6e9786492f14e28c59a8616f264ad94322e52c9193711e4ccc1133236818b10c12ac22c97)
(br 151
(k 2 2 0x2ed43)
(br 140
(k 8 27 0x1764597d08393922d232623448b89f18222e2a65f89f59c47d4b13914146c488ad29630533068a462ed430bb0d148c5749f2860a548d3315a29c6091717c2462ecab2bc46cae94123e45c585432621229988d9a251c43a061464c8518194a322c2486f15e5f4d496717621c4c4ab0d245cc9141262244689612d64fc5794313e364608bd156598458c48994e454cc11221162b84593e5043050d0fa18e22d1b0c12cc1dc9f8b315e18b54cc10912f4304bb0d21224f8999034c4093174c117a2ec9f891505670b79024c4488b30e62ec609460aea8263cc18a52865a51b116282cf98b1435dc918204a0a36a98af0b31a446d3313315c3049f1332b44851747c2d6609172da22c538bd14a25644860a421f448afa0d24cc23e19a824e490b5214e304a09212d62929b967246839b623627ca3883a462ac5d8c90d6132a18bf26245ce3)
(k 8 25 0x15e28c18e198518a115b31cc79614e450d032da4c47f16120e2b88393e6d8838af0918648e25186f2ce17c54d1b2c65dc344b5abe20c5393350ca39172fc40c6042b8fe5689889f2c410748c818fe7184c94308a1342a95d112204b797b2da1e4a58a115a4ccc10c111b2ba4e5431622643894711621c6c8d118e598458a70ba5dc6d8af22e5d8ab1490d948498929050a462ae8ba722daa589712340c41c5297638c38c6d931166504688999233049485da424ac2950d06146c50ca097e2ba2c4439461564b9035ec36c7192943c46c27233a461328b8af0af50c48cd91664a4988bb10d3445f88b9212ba284c157c9b)))))
(br 172
(br 131
(k 8 26 0x38ca08b8a661025b8bd21a2ca504db29a2849c85e8a311651c489532c25044e4db26695842cdb0baa824dd2b13e54c9c8b59c6232c3857cbd50c2be9baf227e62c959922bc42c71a8e29227e4288b2825e4a99571364e4718890e32f5334842ac4acc09575049b8892f25743b9150ab1b690890a722bc5d98227e2824acbf93f3162a4b49632f25348694b2dcd906493f1b2242a18ad1522824c8a1a3227c16c20d1930e9994b42c3655f0a1a169b8af3441569091523227cbf21e2a60c9aee4f5192fc5096309990a4d92b2861126889f21636c42cbb0999822855d017e44a3236533286274a91215fc4855f1215bc36d0f09091ea688c93252c50c4595f4e523)
(br 96
(k 8 29 0x40a866049b9362ac438a313e1442142ad3706b10a1fc32a56464488872bc26657899a563a84cc9b0fe45c770932cc4cd5b1432565088c895a862f29b93306b27ca091721e126858a18fe56c1fca129a4c9b60d634436c50a822822b89312129c8789f82f9261564797922e126908abae625c4ad8f16511e9988ca8e52c50cb0a8227e328bf9420deb790f16156ca6a1609f88a1fc51ca0a169588f0ae43ca6b02042a56464a5a1636c2293127248caf93309343c3285729a598465432964548b961282484a693926256c6d8499662649f12b12b1a2194452bcb704fd2121e4a49188f0ae5b89f3641bc2ae42d2b11e5595f16648c23d4313e26c68976262262998d9032a86574c497f2ea48cb595746436c831a24ac598a740c55c4cc55d23256365172b65845385493354c40d4115d4e448d370ab28c2acb293931254c539412062995f286344bf)
(br 91
(k 8 25 0x48c5793f02cd1950ca58ab08522a52c55a6256c571654f4464db050d8915c909314e44e5410228db55c50ca0a72324b895b1a2485171432423445f9891432cc2566daaeb0899a9a1b2504b095722e2625f8db27c3062b8db1315944fa1a2464ac6da1e30213350d211812649e9872f22cc5389f84f4214a91b22653f50cc094d2c263c2142464285b4fd2b09f9492e6365431cc4582d93e286878a1a9629ab79a227a4ad411431b2504a11b62e62deab9152965045088f31c5255b42c2ae8b8872be27cad94d12e1924994b13616c578db2ba2fc538bd0af504e3)
(k 7 27 0x4f94226227e484a09150c9244988a12462469589b95757c3248307f26c0de5e8ae2320c6479162ba4fa8643ca30b293322a4c4afa3217aab90b21e17a4589910e1dc4f95a13ea69b616b272a198728e2ec5295d2824cc48d4d13645cbf0458ae9921f4af8771422bc4d8bd28c4392322e7181262ec57963266504a313645c858b3132a19a21226c8a08a690b15e4a48a9652b4868392da18c498c917a15442c7f232638ab))))
(br 91
(k 8 26 0x8f93f22a43c299230fa59810aaba4615e9989722a43c9f88f0fa5045712327ca5847d3310614c8c8b313650cdb0b328452c9592626650cbf15705faaebb97914236c8a8aba465588f8c112626c5595721e2ae36d2b29c116598c717e4acb790d14336cc493f22a9c822a5f9562bc9f91f28617e55d4145c5946d8a5a82b08a082d9a21cc344c715a2942cc97085324ab8af08345c4089d24619227e484ab89315e6893928c47a5e2b629c5089d17e22cb111f08545c308932822bc4b80fa8fa966389b1b62a4e3)
(k 8 27 0x15c6d8125170aa18c8c9872ec3a8498a727c3e84e4db1031c636ca52962cd330bb1c6a08568c721c117464bf2f2584a097b2da26cab0bf1331b626647ace47c4b88186da2e578548922065184d90e11f36c9f06d89355c2d89b24228cb69760bf1b6485174e426c27d6708f2bc9f84950c5049b90d22a5e43b8872c24e426c9fa2e47c5f16d43c5082526da6610323e50d1914227c91a2e61c7514329648c24d1721e54c5d8870ea20c0ce37a3e56d5f0a11366386d8752cc2fc21d5329cc108ba0658863860a2e38d2f09320629c5991f266152528af182464d106d8a188517e998b132a21c464e325e2ec2fc5d9a22aca30fa45cc9))))))
(br 87
(br 152
(br 111
(k 6 28 0x588589c62ae484ab2921c68c9431961232c5b90b15445197e53c38d1f0f626c32d330911c45688713733c32c1a4588e6688a08932cc22c548e31564f82eca2a464645998d4a42cd2f276156508b7)
(br 101
(br 100
(k 8 22 0x1d4594b71445383f89a95621e4acb710e1d41fd1f14e0ae8b94209c93a2b88216e23e4849c94219842a9a0ae4545590d16e2a81bc688fe2dc1f4ab08216e17c5388f45c3ba5e10a4ac47c959294cc2866892b18c2857906322c9a87717e1547b0ba09ca2e1bd430aa4d41b49e89d1241fc850ba534b68971a40c68b93321e454284852521744b9820de26622c850f61f49592921a28c710a193a35a998a71a222d190869a260c2085d0be1c44b88c8ee23c4648313a1a223c4292113a3488b8711f41dd5708c8ea4f43e9162c69984d53b1b622c5592f1ec25e8c94e5281bc9b852a6634438915116116295290e61562747f12f43c8511733e4782851f2ea1cc819432722ac41868a1a45c0f62493a3e84e83ba2e3448689e91645422e5e4458fa5086d91e3489492e29ca9)
(br 83
(k 4 10 0x468a50e4a126a2a423519252052978c1)
(br 104
(k 7 23 0x5d0ee254998a328a10a2a4a587306b0a925e18c8526a10a5189712aa18319354ec6388f0818a24394a1634bc99847a86514868452dc16923221e54a5e2dc155572948b89707222c2887f08b33c50c4293621c368f6146294a19412a61ec86ac206f16e94837a6e28a3d91708521c50d610850c26386d2b418ea48752c221a5144a8a50ea624b099e508c10869172a54d)
(k 8 31 0x13308ba66624aa93b1469c94911621ca796312a1fc9a94b21e33c559532064dc8f95112b4bc1a5152c214545c958478bb56457d49161654868a7a6a22eaa96d31a26a8a951054d5f4e533484434ac8715045541171244790647cb1894a6e38d571431fca583fa065444e45bd571362528091f2a240c9b85b9c6a780c25294b4649b92910d27aa8895aea252af91f11750c50cdb08d2c6434baa722524344299e252a484515a5553308f90d1c429446854d5745d191410e233c5d1176244651513336c2763892f2aa4d49e91f4a452c8a9571c62749991753c29e948a796e28453ce3176274ad0944a4978db1c68784e88ba1a43ca99372a2a695224250453c1bd2118e2868c90f1394343a91a29e504aa88f1194dc9d94d06f484ab1030db4cc4354313357ca9a2e0a1a2e1a4db4d45d8a08db15a2548791f4a42a4a3a5e0d21b68c9512762eca592921cc1))))
(br 96
(br 104
(k 4 8 0x3a87f2544194f26623d29)
(k 8 30 0xa131c4d5411529589d8aba662a255ca9028d2153d391334645056113745428d0f36c2a48693b25e4e4a792b40c1bc52c23c9ca66514c489f25226e548c92a62b4aba320de9091521e4bc41a860a91929b88328a4a4aca4626a454b105b5232a2464518912c24d4949152ae48455d4f2aca18a397657c53c81851a8248d3b2fc4cc1366d849906324588bb1529589091e242bc8a7a2a25636d1f21e48cb70bb0595572c2514ab2b251c2dc5f85f0e22b44a9470f64994129a60c2c655a1a9585152b0ca6489a8cb9569784dae615aa189f12b2462a4a19b612e48c8f1570ab4642729596e2444acdb2e657c5485f22a48419ade12b3251f0959b6998464ab40c2865f87b14224cbd9332e623c8192f2de53c8f95f0be27d53032e1c91a1a4229414ac249830c617e919330be54c4f8c911e2ae8f98e8b85d94e1b62a48c8a718f4acbb93528e1a44f89b0a950c9496125e2fca090317621cb3))
(k 8 28 0x14f4ad2f064a669c9010d155c33d4b28229c8b89327609d12a1365692b22e9c9b61463442cd232720a333ca58909a29994122e2725393b50c3448a9410d21a22543b94b28248c42a3245c9b8a723e2344da061362722845687b2824a4349b64782566892f11e5689d0c255c9c86f0fa29ca091f22e4ec8189f21a2946495214533c4e88d1424dc9c91f2761f4458a72824044f8c911723e6d9762064e43486124626c5d9171522a29995614648c8b8a71a2588434162649a22a52b22a48c5185d90d22c2ed790a49a24d85d8732968f89593a5042544bc3452b2965148c84fa4661cbc89b0952c4345612ec808714a499890849917324ab1330cf45cdb0919424e48c88b22e344c70344a59762ad2323c4844acdb2825849d97311624c519150e243ca694329647c9491916234464a9e5b82dca098e16e979c61262b49c85593b4cc4b86491629c30869282254478bb13645c469011522c4bf))))
(br 157
(br 113
(k 6 22 0x8d0a0ad66599d47cc090108528c9a957141266909291214ac1229e85488d5041f4d91124845099d2aa979610cb534538909622be9c8a697e2ec2acdf)
(br 109
(br 96
(k 7 23 0xc49292a65a52b1922a4a584da2a4e450d1709b4f445cad2a240c5644492b4dc9a89c9591525e46494f2a628c9a9032a2508868a8a528f84051748c45c4a52b2a627ca09371761ad211414cc1429991f099434185810469121543889a2864b84c8ee1ac3a835a520d2648b990e2424ac8785718c2244e45728c4348f93754ccb)
(k 8 29 0x60cb68a729640c9991722a514a8ad655c3290d17a2dc9c8508cb1265b49a8bd1462252b1324f432cb188fa6648c285432ca0e62dcb2923126958950712b45381a48a91f112659412de29ca1952246ab8389464dc2641cc559630e229e4c95721e282519424542951f12a196548ad2464dc8d12923e5e89f4041126589f14e1c44ad395d4141264cb5840a515a594cb1524dc918a30e227d015344d42748d17647c4f8ee0d25444e434a6a2725489f3242e68b93d1172c6958932061969996522a43c9185eaae21e20291a521212724cc8a92932ca30bd584a689f26c324910485392848f96726e24c9e94d1224a4c7))
(br 129
(k 3 4 0xbb19214a68899)
(br 101
(br 100
(k 8 20 0x50c51c6fa420c6608a308e2c2438a191f2e614c418a32ae4e55f2661152842387d2920894dd214d4d082aca127245c47d2121a1858112b594584266508f65b8868c0a724549b9692525481cc6327a20cc48a916e0b42490d1452ae4cc5188311214d291212521a451907266ac8948b714620c86aca2524845b90e45cd110d09d484a693d2862948b9150d24e4a28891463052f04c8974a4518871422528a8a291f3642dd171811a47113d07d524bc95905a294b9961142554b28aa89253c8a90714311663c10e32aa61dc9081ed5331e3194f4dc484b71212ad51)
(br 138
(k 5 18 0x4045190f2920ab5f53524216e2a4a19792a23056f3162426388b14e45ca0855a7a4dc68810e3ea569491f)
(br 81
(k 5 11 0x4d41cc7115a10e4490f1420e2428df136304112558710de2648d)
(br 91
(k 8 19 0x434ab93d08d21a0e64cc9930e2ae9783987613231899942544132ae96f0e25a4c08bb106a289489e2ad0116f4840754ac639794348394f10d4cd3908b04194b4e44a91f302584a127a5a428565152266484ab0b6a025149e961286a08c745c55c8f9690da43c9e93510e58c264979435142952109709212e548f628a5043d8879522854904c8e62283a8450ae1ac3d89494a254c71490ad4a4833441f41157323e2861749488b0a23d83e87a08a548908534cc4a44307d294284a09872ca1d4548998a94345711708698b0c2134732aa4842649d14a284998551f52f11f0e64348b90e09909423eb192b284a18398f6024264970ba4a45288b0252a44391a08d514328732522948304e5212848692915225c4c9552acd9)
(k 8 23 0x1011a22669a880b06282549612b24e454d290a2aa64ac99a421a24a84848d5cc4048f95d2aa4f4959452c24e44cd3510d345171792d6604b493d13d3643196129253cc486fa6e22e2d6909934ac43460a722422f654a5226e9a886aa241cab10d0a09214acb78df2aca895f26a14c2acb0a6e4f48384d4468f6574bd93d26e31c219291be8f85486126a4a44a86f33a1a45349c95126a558df18d63045ca14849e95707a12e6c880a1a264434a911f4a4364950665449b84844a545142214c990d09918c7b12a574a89a2a18b18be9292662eea2a024dc4d56130e234345211372840f6639293642a46c9295444aa1e0a5364b48832fa1c4aa85285595257c388ad21a2d64c97d40445d390ba524505611433443449994927a53cc591f28a50c26655ca929e808c2a42364615614a44048714315218e235292aa26e8788fad61b28388f90e63ca49390ab405511173052f)))))
(br 111
(k 5 15 0x24217641c4a51f3244e96115313a27d4929e29c9994122e26c9c8ab)
(br 86
(k 5 14 0x249521c4488a284520e688a114a2fc6389d29e2644f933)
(k 8 26 0xa490117a54cab8a92aa4a4588bf1220609569c89d1222c42fc4592b0b72acd90264b3a0e5585ba56284b79574041ad2948c2c50d04c9569b84ad392024dc5f90f1224347d0a495926a51c58a0e4dcab8bf34456541139054a728aa9e16e16e2dea09564cd2115d29e5049aac218e1f4d78a91623243590117e2569e8772664842dd4f45c31c4690d0b741d2f01c4d129a54464a8a484809371292148a89d50c5386889f2ea264998b12d6292544b70952a22f45888d41c80a3e2c21068b895136192a8895a02252a084593923e2c5072420a908323e26c83873124429170ea5d4a690d2dc4a5590399412ae15c97a8a508690b12244ad372a6688559170a14aca1895886a2e26c9092320e12a2a4d12dcb48605170d43451f040517514890a95b42725589f0be2fc3289b2524843594323e3482c483112648bd3042f41ecc910e2744689b29cbb)))))))
(br 162
(br 145
(k 8 25 0x18e116718b32864e45f89d15a36ca595d0648d912a50c9915a5086c8b733c23c6d9192520e65186da3e50c36cb33041b6182bc9323645b8ad0e233cb89071262fca88e313c2729e9072da1668c8558c252ca69291c647ca8a661321466785e9c65885b976143464a68db1551af50c2f8b14e51704e55d1c65b88f0e31922a2b793913a4c92922e3e8b5838c6141c91058844a0eb58a31223649b8711b62cc7184f25e2b460a422722c50305d8a22842ecb10d23244489110729441c2ec1cca30b12dd4333c2ed3705696e4785aca51222cc5897e31c2dc51a5e166c089089b12a2245da9a14628639932232608a6a066886882f8551192442487d14a2ac4e9922dc4a4b1272192508b30b138cdf)
(br 113
(k 6 18 0x9092f12f2f44e8b18db2a62dc9912125e638a719d4cca48b327a4a41b2b584d26e2445988b14e4652b1be1b65d8539622565f903)
(br 129
(k 6 21 0x344192b095323e8c8bf21a26c468bd13325623e978bf26a23c9b89f1b62f44689d11f284b8a861a2505170999a24ac529512b41968c91712a294468bd17e26c4793d15a5c5390a323234491068a5ea68b1)
(br 109
(br 96
(k 7 22 0x1414cc6128665ca98999962ccc09610a088691a2cd192aa144c0959192958a1a521a429a95a421194cca087347c488498612864b899a1e0b2a32958ab0e647c288632a203747c8686313e1ac59a021654aca58250fe43499a822023489c91e18f5ac8916b0e625c9c8054a4ac899a1e13623c319432324984b9224c850d2b17a2726595514323c9a9571571574ac4f12b5bc574a5a3e31e4e4a79572aa47cb7aee272464973024851715122e4a4bb)
(k 8 27 0x994ad1915a50cde8b32a64cc4e8a32b222e509492e219623c4cd43136284286658a19428b8b313933c50c8910d2ed011392869e895856aa6604af9352c223cd0a4222e4e4c09613424f4a089355ca88a08b2a02284a89214dc5acc49514a4256584ac9552be624a895737a45ccb2428785bd43242324519813421cc5da3e09983e94a65a022ec638bd16e3256904e56345c8f9712a250c8785712a23e32c8913e624a984acc94849b9415342866794130232491))
(br 101
(br 135
(k 6 21 0x2861334bca7a020b58732649990d2aa20c2e96e0c95744e8a133c52c8d0b720252a56346af89495f51c4a51f1434842f24c846912564c48c945ca88508b76044bcc1)
(br 149
(k 8 28 0xfe22cb087150c5b82947d2744848099e2b46394111a13309d192a18a099e8b95328e28c1cd2f2845044688e16b2dd2926e141484484cf26c22c324b713a8c80925b9424380a66ca32598464c90fe11c4683996e52c9489b2c64ccb98a326e2cc9909c94255828e90b36524d08a093926e55c55b2e0b750d2f2a6282b6969312324bbaaa2e658ca9a0e1921921b24e46499e5086c9a233e4c8688a521c2352f0649331066c921116294324d112a264a396e2024e4c49211924648b95686867834ab24e4b48891924cc4c8bba0e192c7841b2e4a450d6b26a09a3243495326626ca1a2e51c59ace15a12e4d48c9430d92dca50b74a4d09491325f464a3e22e242a191f2da464c1)
(k 8 35 0x4e42ee6acb8a722ae6f45751f2de9a8bb91f2e25f4aa96f3a2324b5b0611f4054d29226aac84844e8df29a564649572aa5293d1172dc679492deaf90d2a21929b8b350c47c9baca0d92c24f54327254486b1222ea99410d10d12dca893716623e648b499e4f43650d1bd54c485492ba50462d3914b5ad2f11f25e438979462a6b988f88694b14325caea5e5649c95323237ca0ac616ea38ab0a59b12be264458a750c418b31462a2a99791be5048c9392e633c559472d694845ca1a3223222e2aca38a31664a5390b7505010cf4dcaa9531192864dcb997f1a2594a4a1a0d6a689aa5e37c2348c82696e8f9514cc232559432a237c9c92f26a4dc5451f1171c431855a52484438ad12a6084dc80a3206b4cd4719e544b39550fa284978998b747d07)))
(k 8 36 0x1a22c4a698316651c4d8ad26653c8f91711a504cf85b97a3652b02dd1715a4cc488d125247d2b232639512be256a99370242b596e1fd2b0b72ac1995126e9781b29596e868a88e208698e959461394642840832acb285b35652d39162344a485da522728696e464465730b122ca98d91414cc218469261a25985d122224464710b31a251a561dccf12f14b33d0f0d10bb33c8695321e4650712f23c11a2322860da5b91917a1068f95345c2352112f29c9497612a68933093264464c910d119264839210d6244c70bb4dc324b34ac2ac5b94657ca890f30422e12b11226d67252484ab286608530ab28c5e90f2a257c3888f15a5f8df))))))
(br 113
(k 7 32 0x684be98331d4b2e2574bb8a0abe224b294d1be1bd1f12f4d4459532022ae9b93913651c5e8ab1210d917a274b296d2825249a84d2dca5a5615d2dc6d8df29641c55a662424d4ae88527a554ce97f12b2b4979531be5849c94912611ca3901266132638ab26e948b114d2725984d4cb1b6818bf)
(br 88
(k 2 2 0x2ad2b)
(br 129
(k 7 17 0xcb4546792b137344869332a21b6196a1864a721532acbf11f21c305170fa11e3482ad4118254432c4126436cad06da86584958c904ca7250c648a7256398609565e8a18bf26e488b31432d259c3e90d0da2445199e19668a321963452f)
(br 109
(k 8 24 0x26650c2849992b19e132869512869c84789930a55c5ea6e2a62a64790d2244cd290992cc252224bd47c2868f8ab1364dc5995217a4890f0c7534286a996526e47c4887d15252c3b90f0d245cc91292e248423c4697328e5b4ae94d2b2a193d192584a89372a64e454d33087a523256511f2de5857709ca664dcb28a713926ea8863a024acb0a3229621c9a97529a31c9086f25654c9c890a6ea084e91f25631c90a2e65855d2b27a252a194d21a202b08a18ae082649332a626a5048d03ba564a5391295445b4a8a6e28245c2352b2a62cc488a1a668c837837a8643c9b87716623c1a533484c1)
(br 111
(k 2 2 0x64893)
(br 94
(k 5 17 0x6499e224808a921e45cab8ad25e52c608c716e41c4791f)
(br 101
(k 8 29 0x2c25297d22a11511752d2f2e64e4b7067517584a895710e31c518ae08a275331171a445d411434844688f89795120229cc1a964d4b2897955242a093d3024e4ac88ca661148a8694a42664bd2922a21cb09171bc2945b86322a2c28b8b310ea388c93333c2f6a19392e6b78948a0a2e25e4ccc095918e504478aca2e8caa622a152285332ac25e9989b2c6504b586310e5f4b79611332dc8ca0e0c90fa978ab93333c2b86f16d51caf8a6aa650537025d2f1061a4c094712933c468c1067ade50867a6e9099314328cb38a91320b719290a3e146ae88fa9610e598a19772fa2cc9ba720b34644654326a2a44c95d54c27290a6614211a3e9333261d4809672fa4a49a8a913254cab0398fa604ac89d26e21c559612025242526485598e9a8a18d2192b68948694844689a8c92cc1a2598a9ab28c91f4545844195322a55c55a2e9585b92120e57c9e93329a50cb094726e1a50f)
(k 7 35 0x33c18245c8304696e5ad3920222c2346086f22e28c9b07d4642ac950c124c288364608a326c210a354c2dc570531a43883a9222726488906495645c378891b29785b9521465282cc8698e45c378892652b11534433cad04599e344568c12962f812f31d191362b4318a922e958d11dc8785454b47c1b251a8629c4784e4ab0de5f907)))))))))))
(br 82
(br 157
(br 111
(k 5 25 0xe6648ab26a5d85729a5149e9331022445489b22e504a78ad20e4c44c90b272306718b7)
(br 101
(br 135
(k 8 20 0x9895222ca189314e31c5686913245c5196113307b2142a82b9460f65386125e17e3184c84299d12a55d292dc5dc8b12b08b0c65b9522428b9a20a94a48913a27a47c8591705ba424bd2b0b74d48d92912a1a49b9b217e4a4308a31514bcc0945236584249210a9344508a7324324bd14f0735dc8b86307b06110a8b8632e65f83d9162640f46f12628c2fcbd0688a11322744b96e41d2f1550bd624468ee07b1cc9989317a5383488b10a564509892b501)
(br 143
(k 8 35 0x17e28ca99370be15a4397b28a1e43389d22e184db88b14e41c9788509d146a18405432ec48464917121405a50bf0e2c082fcd158c2a29a94357457c90a360931c53303997e2844590614622c8b87b0d24bc998ad143214538de18ea580e628c9895a38c4c90d13a2043e8c91c4970538bf29a5d4839333444488b13a1e45d85d8814044852b2da2848d0428f66c85189997e548284534bca8a5045fa866044285097617e4e8a92ba52ca893103447b4a4908bb2622756321a0f6638a28509a23649892f4ccb7)
(br 95
(k 7 27 0x484485332ea58420295aae57c9c8809122da24c68a361529e89e9011c4a88959214c46488da6a2ea434418c603787d20c3996b10264c8d9592865d4248399a218ca9071aae5d95d27213aa289c99225c4d446a4226a63a2e3161a290a6e1a2139434b19525448d94512e484b711b1414e507)
(br 151
(k 7 22 0x2da869522b4508d919238c6388da6e2aa9e8469a2252434712c22429881469c9611421c4a28c714e86a5608d5b51713d2422725044e9214cc9592913312120d0d13158c58c632dc0d1484b72d228c5e8bb2c62644844ca2e324ae941152a190714f2824a4548d12ba3168d89eaae242999071294dc8ba16143484a08a117a31c5d8a92965749c90726255551)
(k 8 26 0x584858a91325d4b49512965149a98726641c7193906928a4dc64a1a20255c9496d10e342a096909b584d99432ba4d450d212962e631d0d12a3242a4809c624285871a6e8d8a2a7a139485312b620230658cb699d2e654cb08c394550c4ad312ee0a35dc4693128a2ad8b1c628a9b8648d115716e6c92129a8584843ba8a324a88d126e46c94869152868de56d6f0948c746c8393920232426cbd05e1534dc6494d2729088095554426e908e329655483a6a1c64d51713322e1469aa620bd46c8ba8615655cc39372fa5344394118e674aa93126a57450d394ac0de624a086313a3252123617c3f11b12e4cc6c9520732162862b8c72c28d9312422e64852906f23417c632dd4f)))))
(br 113
(k 6 26 0xa1a2e15a2c4389171424043193310e36c6c94f20e2ec29cc90c921431cbd46c558a1a5e544958838c709b2b5231072a42b44d93203e97a8f83e97e2ec648b12624aca3)
(br 109
(k 6 19 0x8315c8f8a70f21dc4482b51f0922148d2a61c44fca30d210a6490f0b727c43c2a51f246838539222a628c6493209b2dc9b90f27a47c40891126534948a320e264c7)
(br 129
(k 2 3 0x2fc6891b)
(br 93
(k 6 15 0xa108d2b521095a425444f90d4e4988a311b2fc256519522364189c88b3244a4a0aba2365050711715a504b1)
(br 88
(k 5 20 0x4bc8d9b247c9b90d272274488791122a49883107e1dc508930278f6348c9)
(br 99
(k 6 16 0x26e29c24d0b09b2dc4f5332460fa518b09412564bc4f93521a544878ab41c98829d2f20e43c4d883a3654426d4f09b48c3b9372626882852120e46cad06c96e53456a3e0ab46cbf)
(br 80
(k 1 1 0xd1)
(br 100
(k 4 11 0x2c24ccc09394a4309211224c48b951)
(k 8 34 0x2522fca690726e2740ae2ba5f9452be4349a86ca0e4dc87817c7b47c19825cb723421489344146688891bc9c83645f9364dc388791125e89146c3455309e89546c1393105fa3609c869312dc3448b0c22746c95217aad85047b1a42dc4ca2e08faa6404278693443089711b41c8b93121a2749c9260a08919414cc318aca2e585012fc6c93f11625c4c95617e1b21e8a927c26c8708d9412b62acac92928c3189f2621a4468ee28a61c448871262542fcab0c61e44b8912a65384cca69172c2a79510d627c575432b64843c89715233a4189d28a5bc9f8ab20e85827d3d21a5848095b0c24846c87913a1cc209512724c483a5e0a69a22f4b70a341c9894f22e1a4a095306c9210c22a4c09451565052942c1011cc9b885a52434989461a48b8be13217e91a720d910a51a5e1364b85590e1dc50ca98d925e538489269582fd290ee4e4348791121c4488931362f4ad)))))))))))
(br 152
(br 111
(k 5 19 0xcb38caf94329e21c998b711626c4f94b27e1e44092f14233c4e521)
(br 101
(br 104
(k 8 20 0x8b858d592a2184249751334654314d23e4a4a91295a4306678a721e1ec5b92b23e4584294d1524a433d2b0ee2864b94714e1ecc908322e1069594123e1774a53309354c52d7504320445d0328a1369b85497722d5712b064aae192a6aa62048797514d2cc248a8a06504bb9460b221e2049493750c33ca311926eba94d072568429171572824dc87ab2604b496f296638818a69754ac870491462a451447d3d4a490861286544325034bc0b743d2922e4d561)
(br 100
(k 7 24 0x13324c338bb2a441853d2908354c5d8de04e91e20ccf12a1dc2a52907936cbc875126084908a122c4ac970cf2cc4ac8705da325388c8f611920628c3719e5148792126a4dc998712c64a4af9470f629e10a8b90d1764843d8a71bcbf0a99522cc539730ee584c48db29e4bc71aa204a885272464a286e8b897146084a8929054a2e4643d82114e379211425585451f0a90e28b87b21a084bc8a707138c3b8319424847d)
(k 8 28 0x5b94312e286234c6a8a26c6395b26a2e656c959b5484b19512962ae8196908114e8c890a6e2be484b494b1434653311724250ca88810a7464b48974bc4850f1462745646949996d18e2acad87193643cbd856ad227250d5913a4d51712b624564a28ab25e5a5210792d24e45d5330ee2fc71989296bc8b4a3e808b49792324cd0d08090d2044052f23294825cab23e1571568b96331c5190f0a11d4284bb0a14349b8b304d8412843ca425444e871a521dc5f8fa13314228c18aea634108b327a274808518e258c2e88521a5a45a529312a088b9592824d4a99512424ad4d0610ab06129e71aae22ea188ca5e2aec683b83b8931856f0ab5a426d4b2a22862ac545530e624c6f06f2ea53d63099aea9b80c27196e8f84dd572a2404bb07126e3e8a086f4a426c9485f22c1015b5572d25449b8a0a524e438a1a26654c95a9a1564644587128c55ca18e326e4bd0f05b9164e43894d1562528690f2cca9)))
(k 8 26 0x54903059a3248c8b93721e484cf2520f64986793629c55901040a2e57c4592f2ec11948d571566385d92f2865085692f206464e308187126e1dccf0d12fc2fcb31421f4718a722e2ecc91170a898e2cd3936c1464ad391c64a4a0917246285810a692928222c8b8db1c663a3e0599234044e5171c643ca123e274a594d28625c51830871aae47c4b8a329a50cdb11f4a42848f8de2b24bcb991f06138cb492911f484bb12f46423ca9038d5747c434ab2fc1028f916256538a1894966688508e32c4b7)))
(br 108
(br 113
(k 5 24 0x6595b236624958bd11625e4ac7f13941c4994312227c4d8b31924d4265370a148c5186595654458929)
(br 101
(k 8 22 0x1410792852b13546c80885a421262754320e4f409255a3226640c4cd1b20e4dc3794108e45c3d9160ab5bd5111925c1425589d1161248d03d94e2643795112e50d1f0ab11e4d8978338cf4ac9e95d0a7ac68f85051b1165c4ab93523e8096b08651c52c80a665644ac9ea2e14147c53d2b27a33c1cd2f12f1ecad9072ba5aca391766c47c3395d2ae5ac3d96f25e14247d2b27a565890419570c233c99a564644789d0868585351f29e29e9798714e5aca595d12b4649c8a5a364cc5749c92f45c4850b50c4ac5088f9325748c90b2ccb710b23231c4d88d2864ac2f8590f247c3e88b28c10429cab23e274c9)
(k 8 26 0x10b0919065189f25e1fc9090123e2cc2565754328246ca3891b0255c99961296092858fa17447c611421023c83ea722344e88586894613214b2644590b2dcb31392f45344c90b26c5388591e26627a11e8c9010b717c3f9662b64646309b4dc4dd2307d28c2dd1f22e23285a366382dcc729653c29e63a3613631c439165bc97846c7d24626c4a8892865444892128c5391f09f3441cc8341c48cb109b25c50c83858d1b246236519330ab4e4978a12dc6485188f2f43b8688b120c50c28d2b0e652c2dcaea461469b895a6632294851a5e3028da161462dc5d04a9462464188f0b1344558ce1564989c89982b04f3451b13e1468585ba464bc274488320d12a24047d0f4b308345ccf06494d1a22ac589464bd03)))
(br 101
(br 104
(k 7 24 0x15f04ba865ec5705758450ccf2e610cb722e0c750533133282a38930c729c264b301892e34856a063244a4959712364dca38c728255c2497e0c916631c2c8ae2b44c89328c28c1c87d0f612e1cc504cf1c422cc703895a5448729a206318bd94ea982dc62c9719d31c9b8c25c431c69142604518312d22668185447121c465172825344848c9035642a91a11711b2b4818c925c538c74bc40c89)
(br 100
(k 6 23 0x2fc18ca108948421ca725e2428592910b544a789092925e45c8f81104225c2e84116142c8c97a0894849c9291e44c84c9564cc18c4646125e2428590f2662649493a2421883e8e2116598df04c92b1c43c8891be22ca3)
(br 128
(br 160
(k 6 21 0x1072be9c9352a25a4949192c253438cb99320725591f1662fc9981c91709319ca891f03e29a5d98e1322ec9d14d5c420c5d8bf55c2eca3)
(k 8 28 0x54c25ca792b2324d4e32525e44bd6b0592644985e4972b48687191e25e5589493526c5f8b326622e4cca986e4b71e45383c9262eca588393623e8c98e0e32ec398ad272534188b30e253c9991a19c464a188d12e4e4598bf0bf2ec9d12b25e47c8d84ea8643c5d85b90f45c31d331192f243dd12044ccb78879325185082f976126569471662345b9160558710c66384096e50ca889b2641cc8f94216e4b88d14b13a26c4b88f8f654c468fa17e4482b5531662dc449162f21f4a312f2d65d85d839a5e1dc4394f0be16e132224ad22c4785b93a2a6318959c61c65f90f15631d1766c4ccb391708738c16e998e62249792b071a2e5d85ba1a5442751f13358c2249989911e1765ba861761f44c90629e29c31d1728620c8f94215a87853ca991714e2ec45ce3164408ad17e43c2792e17946c8c8bb2cc4cc25c9928d77))
(k 8 27 0x112464a18bf11e4d44b9333025042f44489d21616ec587118b2864b8a08724cc990308b72641c8bf19e42c8f93508b224ac9332e22ed791370c42252f08b134c68435372ae50cb594d31254cb886726a4bc5daa243c9084493526e33c42d2b11e153484a8a862649992f0e33428b890a1e1128f90d28447c8b9532164ccac9891425849c92b25e224188b321e46c4ea7a37c464a894608d9322ae8f96b26650d1927a2ec448df2724bc1890f2425c529))))
(br 129
(k 6 20 0x13914738c9990d24647c345170599a22743087b0f229c448ab1764e42e8c9464236649b614e4c851a9a272ac89991f246a88ad)
(br 143
(k 7 26 0x11b13268848cd115c1fcae96622ca329645c508db0d21e4498910c229c4e84882dcdb1cc5e8a71660d12cc9322e55c29668a5e2025098e2240ae41d2316e5045689f0c229c8b97e28261ca196316624c519232ba2028b97617e5886d86112e2ec9789f11948c8b9513244648d92f2e2284589012a2998df)
(br 94
(k 7 27 0x1210ce9c8b316e4fc8590f284918ad25e52c41d5d2662648b891a7a242959510890e264450d5112e4849ca32232544a3090a0e28c8c84096e5d8264e32a20d29091750445c5d93f0714649192b1024bcc699167446ca19412562ecaa93d1125c49c90f25e485290c71c61543898d2164844e49092f1262fc718590fa1c48f1662ec1c97909928c948b992f544c9)
(k 8 34 0x2424acc48e326a9c93d2a218e5690b21e20e918808e345ca188bac217697942464948890ab324a686789217424638cc719224c7104792b5cca69430d21dc488bb15a22cb30c91ec38ca308388c8b32ee5acaf8b71c651d7322e2369495124642ca692f1352326498e1664889728628c9913915a2cc3887b2662dcb48a314e4a4719620e2112478ad1365f8b99be15d12f2cc5888b5cc308971362dcd10404b70f654c3498e2ac568810e32ec4e5210cf50c3883d91216e4188baba4a431d1913a2442725099218e48c5b93216e14e648a7a0e5887197e2526f855848a022564c8a7a16272719430bf2c42ed2f12f5bc2fc7115a1426788f0c937c930b117e264808e316e518498a334557))))))))
(br 152
(br 72
(k 8 33 0x12f524b294b0f643c8a901232274cf10353c1a25994247c33c9305f99e52d570a618448c274c90e621c8f94b1364585145999e21c97a565042869996225e8b90d1412464ccab0ab4ec45c5f9c608f38ca703f9a226c4594126645cac91923e4ec4989f0c938cc705fa064544d94b15a2063c856a2e4eca0ac22060c2568a136c0931922468cb620a4268870fe0d23a86b06923cab1036544a89712b2844cca31171362543b8a123e28c9f08caaea080ab45d1940c9b93b2a257c5094b5842068c8b250c3c81bc7308f40c53d37117454a585092e0fea191f14114f2868c94627c2b2ab92b0fe5a4a1a666d86484da065882c4a186b0e65049989b157464bf11e18c4395f0f228ca70398852822345886906e465332c2598498a32761bd2f1a26088f8a49c6344df)
(br 111
(k 3 5 0xb126e4a47193b)
(br 101
(k 8 28 0x568ab8971494843794222c6885b98e21c1854d0fe28c5384797624c5f83c92a304204ab8d24dc43c55a5217e2668b95225240c49a2a2764ac8b83da8621c86871a4224c3f8a317622c344a72823049b90313ab08266908a318e58c8697710e63c4587f2b652c54903276508c1256454a89374e409ea786f18e28c5d84297e1fc4790326e1a43896127219351cc11412a51906891524215d5728245c15a409a92a21c43f8bf0fa22ca090d5143982dd2936e2349097f2ea52ca2a661025088b91e286878214569a2a684a4d124243cad98f29e25299890a32535371292664e8949192ac4dc869454e40814a4d1584cf06f1c64dc9587f1392ac5394d11716e1c43f8a325622e63a0243ca590323213a548b2a525042748788b25228c8c8a729a86845ca158446495057d174e42b51926e1745152b102254284792824a486894a1e1191bca315210228450ca91fcc10a7454db)
(br 96
(k 8 30 0x24d4f11713948cb0915206124378249522ca534a884915223d0d2520b722e4e52b29c2ad4128a5f87912a2b44aca126e21caf94306f286102ab94d2720611dc4b8670e42b47b0f221a48c8790322a348999150fe534878a12a4232594ab27269c3f9412862862b54521a8b840cad2542049b86b049a865343c91e434a091a2725b9b620648c284548814cc9485b17e518103194ab2862dc4697e24cb104ed6145ca292b17e4dc3492914e5d88b8918d226e6d90f2824548c86da52082429450b61dc5089b86f2b62fc8a90f0b61dc6b0f206d9294cc8ba86498948fe22e5d88bac211945cb714e4f826648cab0be43c4385b11e308530f21265b8950ee1592ac24cb72844ec6d8a12aea086d93e22e538a331c48c8c89da7e53c6388f21e4ccd108514214b43454929242194399370b72843b88515631d33302584b3)
(k 8 27 0x2cc5d82464a4518a126e679152c22869d8a1a7e5d81eca10d2584438932cc1a50d0cf10a1dc4694f27e5848685d94243c8b91e688499232924fca39512b652cc397926e166999590fa9c8a70a10199392ec5996e2463d8519022b23494125229cc70428c72ea43c8a96126e688cf0fe22c5389b8d24f82dd392ac22e2be63a726d84cca79171162c4a1063a562b4bb0275390d263929282254a6893286234538b336c9da020958852dcad4641b619e9495a54853cb73022345994b27e4dc9d9230fe15a4f8ab252464548b1286524e30bb286818688a91562c4bf)))))
(br 111
(k 1 1 0x117)
(br 95
(k 8 27 0x1ec7318e20249a3614e9586321e20c41d231161871ad17037a4618c6594623659d211570ab2822f24051b09f8d63890f3640c66c9965b8274449561526c92111a4a82c25b9b22744aa86035a8248494a364045052b13d53c658a0a2e2465194330420453c4a4832c2484ac9812c665c5b84293718c2a56d272112204730a9544ab0608d2266254d90f6498a8922156839431468680c14049089c96e16e4e83d92225c2dc8b4349a923139242a1845a6e8d91506097b4348a94926a24d2b10d236948838e211cb109b92b4a4b089111a4845b84dc90a461d48685b12a32c4494624c8b8fa01acab504af9352a25644346722a50cc11465244593322e818948732b25248a8a48920f6589a224641c6396121e4545394326e22c3e9491a2484a092916e2f49f1170c1434bb)
(br 93
(k 6 15 0x1431432c26090313f0a11432dcc1292286afa16086a4268a9a2be2aea28e326e9185b95f5ac16e95a721164ad0709b8de24c838d10d12c51b09b8932165ac838e32f4cb13f27a4349591b1968b86589f20e46cc7)
(br 113
(k 5 14 0x41c272544d39752d646cbd48c46c2fa422c45186f0bd50c4053f)
(br 109
(k 7 20 0x12115543d012822f4af93732c32d071394348a92309d29c2825ea5213a448839222824a4439521560de5450d0a3264998b71171423089b93d20e59c8a9332464a579080a1e22e544b6a9e2dd551412524dc8695d1ac4854310d1412855f3043044e490a5648c9e9151224a45398e20221e4c9290ea24ca188b14e1f49f)
(br 129
(k 1 0 0x0)
(br 145
(k 5 17 0xb712110f41d1b0bd4ac2f53f14324c2f55b0c12c42dca19334a43649d2ce1dcc78a913e27e55937)
(br 79
(k 5 15 0x9096e1ecaf90f1324d45e8ad10d286948a922a2ac83937)
(br 159
(k 6 22 0x12b05389e20c504a29210aba1a52c588abace5143ea524550b1675cc60c5597a2c6ad88aaaa31c364a294d22a5ac5893941c2c54916340441d332dc9a917)
(br 149
(k 7 18 0x10f64d570be5b96b22e404a094305ea9e34453c6f2d690945087aae564d488926e284ba9012925ac4ea2a2a418ec9a7267c838c1837a862849b86c86ca1a554568d12862543487726e304548b590729a22c8b8a718263a1e2fa9c8574731a2605450c128ccb)
(k 8 30 0x52c9987d1426956736e63c5e96e4d4519452ea2745694929a2c45495b10d32c09d4044489532c6889110d284a68a195a1dc63865a7a28c548c12662c50f0932ac9c91510141c08e5b86921620cb387713a41c59cab0993044b8911a21852025b87b0d22ac3b8a713311c4885e8fa0f2498b19a2378285732666386b0d104ea9a244349652ba584aa8890c74e4a490153cc19631460a353d074344a49085e82b99624c568d10ee80868a161a431c7b43c1dca90c128a5881bc504cb21a6744a8b10bca9e59caf982132524af9673441bd2910f4f4b7122a18266b3868860af619ca189c92a1843444f132a784c879252404d186f10618ccb02531cb70d61a4488a921e2fa360c115613ccb0be364a19011a29b828680a9e1a4448a92ce2b2484404908692b24d54f28a31c2f98f1566586093943411d6308160c32d3313d42d17)))))))))))))))))))
(br 134
(br 129
(k 1 0 0x0)
(br 144
(k 1 0 0x0)
(br 147
(k 1 0 0x0)
(br 96
(k 1 0 0x0)
(br 107
(k 1 0 0x0)
(br 92
(k 1 0 0x0)
(br 135
(k 1 0 0x0)
(br 102
(k 1 0 0x0)
(br 109
(k 7 28 0x1fc5faa2718c920e46453a3e474b1a364448597627c9c8cf2be53c08095e15e57cb714753c628a38ea20c1e51d14f24448caf8a524a1d4419392163155d17627653cc30afa6a648618de18a42cbf0fe2722be4e99e13a51c9a8c947ce32568d864a324a48898e4c49b917)
(br 113
(br 141
(br 108
(br 137
(k 7 26 0x9ca8e1392a46995b27e0dea384cad2272b08a79792deb685e9a2979650930bd31d3b2f63144cc2c4d14d4176978a955c28a4d5475444589ca4a0874e4a389796e2a45d8731165f85c4aa9611452152f57c52c2dd391161cc348912be3149a8870c7494659922b657c9c88f2ae4eca38689461a4b68c51a62ec4893510e2647b0b12a249448a3e14f31c8e9452de2fc6294b2a257cc3)
(br 142
(k 8 25 0xc72f49c8d319628a28e999552de4ac31d4f1334fc9296e2e2a5858976204c082dd7127e53c2bd39302508bc858a9a2e2a29890e64949d8993024fcd12863142f42845898124a5b9921122c44689918a5f853939162284c308098e1cc6588911a23c408d11922c424c792da22c31c5e89324a2047f1a61845d82dca10c71323f8d12d22f45888d17634ca70992446289c8b11765fa2e15f214398d129650c9c8c52b621c3faa21a628c9c88114f2dc32c9909b2ec6385b95e296c08c09a22a26289d8af94f4e4a10b715f56ca39231a22346f0cb15e3445e8fe1474e4a889db029f8489690af96258c3f889132624c29c1362314b49814e5251391362c43c88916e16ec087d102594aa89cad248cbc8c532507)
(k 8 26 0x9331c9784e4c70b08a1264518754bc31c4e52f524958d318a2ec0c65c49f9572a259ca7a469985e8b134451c5e4935342ec63a6a13f0cb51d4532a272aa96d058a5ebc93525626a688bb2dcaf10732431d0b04891e29c978731a63446486f1ec4bc4e42724ec4689140433a5e1a6838c532a1d4af17620e6488b26a50cc390e0c70712bc9113b5848596916e2c5250b113f2f24c97e25e4945d93547c8b8398a287f136c096d24a18e9d863aaa30221d1f0b496eb789993b256d2863a9622e3b85b97616e5785fac62c6a88af93f2de2bc514bf10128626caa95153c378772c65ad390489392c41924d94e2742f4c72a25fc628af19509d214b70b72e23256913f1dc4ec919762722ec544af58c4ed6d41c4ecb39454d4c3)))
(br 105
(k 8 25 0xab857852922638112578e22a4b70b74044e4aa90b18aa888b97f32a6043096d0da1e45193b09131cd10d11dc4089c8af2a2494870bb18e4b89784995e4d8a2842912594289010fa19c6586d0f2274a889b1465b4408a929c2bc5e8772a232c45ca912e5882449c8bb13f45d452da19c3a92521683832d1717a21c8089316e1465449293f216534911021b4bf031c7915e2c2839713429c9012a248c4686917e22e41c405332d229ea892508529c910a517a5b8529a220436a3a13b2a42bd393541622024aca92bc4d8548890a2428590ea3541e4c511d18415ea28da272ae880ada0ea4e89ca2e204cf0af17931c2f4cf24a1dc4b854aca1764e8b2aa232c17a9c94104a952808549622663b9250a91b44049d10210a4044096d2ce55d650772fc6596e0f621d3b09134513)
(br 93
(k 8 24 0x2bc9a8b30de5bc518a51075753b23a06730cc70fe2868b9571350c726a295512e628c64a7e1862956d04e922918b391f27e45c4795223a2bc518cb1aa5f814a4e8c248c3f8851a229c489891361bc8c9354bc45c8ead215d2d24ac9c8bf21c2a43d91d10a9785327e3444588f9868983c8a913a47cb70a191e10a23cc725e10a0ee6196e1a2658324b74e4214a891914623c919475fc45c4788b2a44fc30e99a5e898a191755c29c6895e15e10a244c314a1622f8cb0af34458c7f13b4742bd390f68383d8cb2fd45)
(br 84
(k 7 23 0x5442655525e464b18a084893212326418491544af1196042448d0a88b3514a516e18f5044988516d53cbe95529a644c49750af28e45d392a20f6265332ca29c24cbd246808174b711a244498808872724d4978c52645052508717a3084983196e52a26139404af89723e4945399e3242725b85117a226298691224ec85923126272648a722e234a1)
(br 156
(k 7 23 0x2925297757c9f9b90fa51c499132e64ec2745289d9869a83fb023425e8529924744bca29972d65ec9f91723a44ca39730ee4ec9113b28c30c8988523a678324a508f4ec508508ee5cc214bd07b28c30d3519e25e898af8832bc9b01f467274528ae94f404a494722e2a26588317a30c6491d2dc13a528af18d1428e8931662fc5b86d2821c4c5)
(k 8 29 0xaa93314b4ec3c820e45c9119e99923312584245251131e4aa8c91874ed5d09909d92252c9f8d138aa0901312584508412461e4649550d24958d14f4bc54492b4a186cc89da3a0a55448509917a2142a871082624978a1226344b89a932a5e4b084ea32494aa91d0d2ba8a793b05120224ca0aba4fc468109922dc8995523a3145e8cf604192a38a89225b4aa91d5a49a856ca7a8214ab88488c3192624a49191845245794b5842bc6d0c320c524b896729e584971193442464ccc493a294648f2342aa97909354452c8b8cf2da42d0114b4741741ecc923a48cc488d09da7eb094b16e33d8114b25e0e4469712a25e85e85792326c28e308875444ecd10a12dc5c4685330e4bc84cd472745844889d0e22dca511314a8088e99e2be10157c791a218448ca71222f4999794bc404508792c25c467a162c20ce9da32428a59814d545))))))
(br 108
(br 156
(k 8 27 0x31c27c9919634cb098d1561a62444398d186284afa7652c628659522dc5788b94351c60d7113656c8095114513a44c628d32a256caa89b24a53d3305ed172a62bca3a2665c4898918a50caf9510b7264a2aae16e60c9995f1324fc4fa564d455cd4a52147494439460c71552dc684ae96918e624b0a8a18eb889fa3a2ba554549691561842a869161306a2935352698b898a8989f0c51a69d8a792229c4cd5f4bc2be6182444993630c998952c29d8a398a1fc53cb70af4bca18a1a2e09130c27cbd09f1225d8711592bc4c864962286498c096e14294892a8e8e8a792517a4ccb088e936698618a1a3a4eca388912a2446289d2b2a888b8c351507)
(k 8 30 0x2c44d45a4b8a8a4fc688c7a962e23e8a5a3e6c4ae99124a52494a5e5443243da9a54c5353b0af11f44c9711d08ea5e6394e0c529e524aa9354bca6a8e0fa1a6a6a2e15e4952b11d1164d4538672c62bca793f18e26c92986057d2f514a596e4a4a494d2a20fa9f8691a62ac4d49b1764ec284898a913a2f4539231354bc4593b17626c9298e0a296e5451328c47c8bac622e544a6a8eb5847d251865449d94d28a4882a8a6aa224a6744c9554a4649710aaa5227c7d15151c5accea8a2de53cb70d216926c3799711e5c44f8cea8a48862a5e2928b85d9a68382c5252524d49190729a29c9591755c0915451d29212241ca4a8a28caf84f8c918a5f4a8ad22049293525213ea792f13651d43))
(k 8 40 0x2a4cb0589312e250c2588b0f24f8750b61fc4b9552945d84f9561b45984795e29c4e93f18b1391962c445c9d0835942ecaf27e1624bc352b62825e8bcb2a8994913f4c41968b8ab29256ca58831765dc772dc3457506594a204588970de2ac5789d27e4d96312f35422e4ec52a7231cc78b31622044e9432ba488ab93953c5751906111a948524514af4bc3a90113131d230b72721dca989726292816d2f2d632c4d87712e2aca308096e5e4b18cb2aa1012dc5389795e5495b2864d48c9290914942dc8112f314a78d11aa54ca48bd5a41629c89714e32c4e5174741362ad1315e679510658af2aa5d4b896529e26ca693519e15e2ec38a46a292924a28ab487541c1572dcb78d516654ca18b78b32942f47f45c2445b94b2be54ca18bb16616e528be226b18a713a4741228baca5d45792529e28d2b)))
(k 1 0 0x0)))))))))))
(br 115
(br 132
(br 99
(br 113
(k 7 22 0xa30912945e4a913910457c810e22926589c95a14650a360a932d3114d504a796d27a2369089891b47c1b69c9452e22e4908810921c4b095328255c6593127a53c9ba5213647c5d9212624e52515717213f47c831022525683097627c4dc9d14a2429294927a504a79312dc28e8d96729e4dc27c9d99628e55d33151534285990ca272488949451422045696f23c2dc2dd4726c2b44da8228a46854a7a29e51d6d13745c46d1f0b749513)
(br 133
(br 101
(k 7 22 0x27a5493121e574b59172b65c4bf8bb11922e13656a6e21e2752709f5842ed3b2822ce49cae9172e21ccc111b30655c9b8349762743f89895a13a939612265b4a0aaa1462cc125551aa3345d89d15a3a8345572fe174338db1aa1d44e8bb2c29482b4c117a1f43057149424c0d4bb25255c3e8cd1661ac4e8871022b45e9250ea58479)
(br 106
(k 7 20 0x15d3048b96706b16654c93854a762e2ae91714536c5153f47c49d331452668985488f97644cab96124a8c9490399522b45d9360914ec999492f22dcac9552322e88f92526244c31848a66604938711665f82a449cab2448795722646c2624ec910f2929a20a31a244c5d8ab28e24c5baf62f6608a92629b929)
(k 8 26 0x31a4ec898668731455c53715945cc488caea58cbf85b91f50444c9d1d72ae3a88f9335ac2e6aba4e2ce182ab8c5a4e58d6111724e51d3d02cd4123e5baaa24e2ea8fa1e16ea48334b71372a61446688d1161b4409421825687711f2945e85b9560ce5f89b15328c6d84fa7e5253109f1b62b529051c60a4e57c499892b2535532ce14613e43cc14f417aa396e32651d37048a6e1f4598b911e43cb7ae227a948a99474ec30aa993b22651cb887b2b451cdb0912a61cc5195752411e2b4669290e636c3d95f2b227d671492fcd499b1462ce87a669284894909b9222925fa4a4a4a08488be142584b908226c288b196e16e338268d25d85d88f2a64cc6d8a32b62cc5f8c11364a44e95215d2a62a69e86da7e53436d8b1452c6a38558b19468ca3e27ea48a996349c27651a4a126464a694529224e5f90f26c15528c3aaf6122a38532e660d3716731628c9b9774cd1b)))
(br 103
(k 8 25 0x15a1262b4a1222898938be26e3b81face156a7854d270a9a4e1cd132cc1225188b1264651f12727e348898ad14c2b4508e207d1368995916f2b42d88b0a2408898ce2923d856972226444a689b27a8b8518a128e4cc468b90fe57cd10bd08b2446894f0b624c3d8b923c544978972ba4fcb896312f2f653488a1e2ec8b8732be1ec3f9190ad2225c98655c17a15d49ca10fe2e48c93709117b2b41b48f0ad2e41b4710f24d93344ca788b0444a144cab1272ec3d94927e57d3905589344c5b4d117a5444091916657cd5)
(br 93
(br 109
(k 6 21 0x2a459d3312708d3545b4b70fe1ec8c86907b2e428c6709556c354bf01a51b0c62765b92727a1141b9060ec5f8530f656c998932a420c5c8a113346c5b8730f230c338d617a92a3e0d52fd17)
(br 101
(k 4 11 0x555510fa4c45b86f2b25ac9e92914d2364f517)
(br 91
(k 6 22 0x23611b2da50ae6274298ad0ee8f9471265ecb896716d30c484b398b2322b49e9752824c43797f2c23548896f27214c4f93f58c4d949)
(br 97
(k 4 5 0x2221465086708dab64d87f)
(br 141
(k 8 18 0x11ca52721bc3e8ab0fe1e42944688312a49cbf11f2ce584184bf2b4a9849cad92224c2fd1927a4a4a30bd5b409d4e4c896510e24cbf12a1745eaa20ee594a98a3906294438a30de4e41463092113a59c288872fca9025a3e54c558a90fe51c2f86f14a4e4ae9171260c6b394217a2e4509292224dcb39471264d8938468931472a4939292228f9392f211aa487d06b0fe5e49d92922217c9b14917e34817c3ea3e3c855488a721f4b892123e25537059464d5)
(k 8 22 0x26254451c5194110657c20c398d21e48b94923227c1f8938ba564d51424a46449096126261c8c9594945ac8b94d0ba2943789b13e2fc949412c2494670ad2e445c929272de3544f95f2ce127354a09751412da4c51104a91a24c4f9172845e8275590ee2944f9521514457b2ce2420a6a99b92ce5652547c4941648d2922a4bf04886b0fa8f8771062847f11f2424945497223e8ca660998bf332604af97b56cbf8aaa7e284c793d262939112ce4dd39))))))
(br 78
(br 153
(k 8 30 0xa0846ad6aa9592725149e9251b614144ca99592b665c4999311a284a292f2224dc59a2e24a45cad0a124ad28a0a3e2822c68f9171b62d6aaaf6242a389e92528a87827a549964e4898a346c1ecaf8ad13e4948895728248445854a3eb38a78db222254be9452424dcb391b2444dd3f2922a61269c8aba2e14a8d93f2922e490a3204747c8c91121e61846ccb1b65ac5f9131662261b5670b347c44d470c2a728785487125424848a4a4fc4f511065a36a485495a16646c2cc488aa17e888a524a3348113930d51)
(br 140
(k 2 3 0x244568d5)
(k 8 37 0x12a664c286711e508792c22fc9b93f0db49c1b62cd5d0ae9572b225c9396f1b68993f2ce56c59942254528690f61c43ca7a136a49211135c411c81047a2622688997312544558a30f6294ad89397e1a4408b31aaaa86d93e236af824c4593f2765bcac8bf2b61a44195f13e13b2fcab574b39533041822ac6da724ecad8d50f62524d8bf1672cca492113e5486a8ab1465c4a087b11627c9f8b92b42dc478a343c4dc2bd1311e2cc44d0f04f5449098624449c20ca088e30c5055f25e2bea2851a6e09111d510388c144ca928e2b42b66d93e11b51c1b53716f234a292f19a25c5b8a918655854490a3649430cc14ec3046a9668f8898b915619c568c12be4bc5195b1665742dd3d0db24aa988d12716e47c569524fca4893a422a65acab94927e4ec6a86716e4593713d43c3da9e0714e45288105213e20c928390e254cc115a43ca499618618246ca791f26e51488aaa27c6a9712c62b49094912257d17)))
(br 157
(k 1 0 0x0)
(br 101
(k 5 16 0x43c4f93d26e534608732d613346c87a724c443d17136548750879521cc528d12824c49b95d22e4a87d)
(k 8 27 0x2a28d8299732ce1912a45c97b18220c338d113e28c55a261ed330899524fc3d919166ad8478752ba2acbd93d2aa2446193f22e20c4f88b0f63f8665390e62bc2a4b32de22ca093f26613744c59af622e6189113e3048c90f54c4cc6a88f21ea782a46a91144c8b9b62722665588722645cbf05fa7251c9e87721eaf81754713e20c5594f26e5bcaf92127e5b86d844cdb0a623c43a3654c5c8544ab244345110db22c22cc10f61aaad86da660ea4b84b88793d0c120c9f9312521ec6a95211e599252e20e22261066a95223c23c7b282335511511563f82e4911d446c9093f2ce4dcb709157c1462e51b4640e24951311e2dc8787b3264849f95f2325ed470aaa224cc2a4d524a6d8358d11723045487b11e399261262dcb185f17e64c47855aa64cc458c11464f85450f16622c6898b2b614249475182236284b72322ac6d9860c31748995a8f88992f0db2a49b))))))))
(br 102
(br 139
(k 7 22 0x44d112924c4b58bb05593ea193b113464458811330e26588990f2a40bb5ad3349c15a1fc468b9554c68a0a26ab85c936196978889310e230cab94b1362044699e14315b4dc8d10232c978ad1524ec938d71365744ea3623e46cdb03fa7e1766085d8c14cc1825d996282ab94b1ae1969390f236858e3)
(br 109
(k 8 34 0x9b13e4e8a4885ac24c4991271dc46d630991cca9894a222165188f91e13a558478ab2a251c830f224c6895b047c4c8fe5ac9d9492e259cb996312146cb729656ca78871262ac344af10b26c2c62c69f9412761148329a23ea794b0a646c3b949126518b291f44447c8f2e424259d1b222998aa89930c2a29489d0e29c8e311b2761e45188b12e20c47d4715e4e48894e2c64e4a393313e2bca10af09496e46ca493229c468a0ad624eb188311b42c4788f9561e4a995b1266b84a5271272aca58a323630c718a732c236484948992dc534b92924cc465130cb4e438caf2a41fc4f87728e4ec999672b64e4aa9191124941c8c28d728c538510a31f4348790d71ec28d0b2e219c23e908590f6468b70508b20a3285212661dc5390b16e4e85ca9238cbb)
(br 137
(k 6 27 0x2e242c216b88cb2762bc9393e6142e5533444455d0f22e2608a10d10a342d7f09488523e5b4d12ba5344587114230c3a912092ae25b4bea5254c478cb1866148895d544878cf132274548ad2aa4649c941)
(br 113
(k 1 0 0x0)
(br 97
(k 5 17 0x4684696e286518ab15e5c4d10ce1e44a4a113a1825d8cf25e4e456899)
(br 151
(k 5 22 0x51c51d5124a53cb89312c2504ab9272862bc3f8a7266909490cb43c569390a92529f8cf)
(k 8 32 0x2164c48889b853a16608a19021e49f10b2421c43c8ad1023b95715e05051f3049892922255c418a715e1e45688127c9ca66266a58398da1824c4a90a92aeb888f06b93b2dc5489329a51c9c8274b72ec438ad46c2ec6b8444bb15a2044793e5085d9270a71422a52126c2bc9084f8fe0b9a76505210f652c2487f2d25349c95b15a1e45c9432165d890a66b382668f8b92865d4ab88327c4d86d2722a427cad0e2236578d711e2055305f93e4cc3b96b28e2b4ab8a71265548f89b1375348d9391ae2bc99060a4251c85a1e21ea485d90b09f304ad87915a264879960a72362dc40823c99a362a4c104f9825f94f0a732c6788f97235d212165c44c9561721725593317e28c29d0f0cb3044389f24e1fc1724dcb717e4cc5551b0a32ac544351552248f8490e253454d2508b27e54d4709f11229ca99711561d48d94d125214c113143c658a942c2aca10932bcd1)))))))
(br 93
(br 133
(br 109
(k 7 25 0x9d0a9a3e28a9489f11f4fcb595922e5042154324a4cca11411425297112914650d610954c42149392213a244a29252c222e989aa0a147c354a714a2143394113e348518d72de29c9f89f051214338d52663c8929662865c447ca32823544f97214e19127a2153f2525d45949fa628f98b12958c4a57b13e1cc8b8a9a4e1aa1ccb32a412648927252494528b92824c4bf)
(br 139
(k 8 23 0x17e488989ae2629b898a3e122498b306aa1e1fc8f93b2361bd431312ca524aea9a1222f51913e4f433885087119266598a29aa4c42cc970989264f8ab0ab13e2e82e97a29cc109d1aa47c3393d13e214309811263c84388f9aa1f4234879662fa5389b10a4dc5357b15627c568bd2a43543986513a2deb091b0bf49c2493b0f2658a493d0c1684c891223e1fc4f8cf0a71ae379551452b4a11a114363c558cf0f65d458d4d2fe2f5411431722ac5f8a995246ca505593727658cbf94d3043051f13d604c2955282644b09710f252559)
(br 148
(k 4 9 0x2863541aaa19529f89f2822e465925)
(k 8 30 0x988732ce52cba927304c58a526609113d2a44a9552e25143188caa21223ba3e284458572be2369986aa621829b8cfa8223e93a7e2662cc988a7172a482cd312be4f84fac226c50ca291f16546c6a8ab0f6236568b92fc1d46a8870fa234569510f2284228a54941664899e14718221d251aa5143387b35c59c354989272a4cb0ad09146c32c2893b2324fc9e8ad2245ac8f8aea4a2cc999193544ec9f93328a2cd9130213d51c50d452d6244c1137276b0860a822d62368f88908b494998ad282508305194c446c9e84fa6e4cc59a4e0a21431ae48a9262452469174284548b726250446d492c22cc6594a0c151c51933282174988771ae5582b4d50ca2acb883b1661443554714e27c4948917d614a08a3ac204312ca9147236a18b58e61f43121a45495a1445989f3024c47909f055174a113349c14c4a88d27e26c3f89f3725c4598a92865182e9961425bc538b315232ca554cbd))))
(br 135
(k 8 30 0x1cc51cbe9aa5ad3b1360ee5b96d2c211f50cc12aa29cb88a1a7e0ca6b9672b62be9e9170c295d4eccb14753423e90865aa253498a4e27a354b90cb52449d111534e49286a84e91a11a5e8c117217c3b8a71432b63f88b9532e65485e8d528e938b7af6186a4845cb328a47c7b14359c45c8f8b931e5b4c297b2e622caa967272524929110d6b5850d451aa65a6627a594b493332247c9f9b10bd6046595513345c56c9ca9a2864a8a1ae24442f5492c22ba614b59691ae5b4aa89b196584a4a4211f0a92a65553b26632cad9aa312144d08592e256cbd13f284b08144bd30ca68a18bd4e42f4d70bd4f488aa215313351cbd2be28ea193f0d224c5ca4a8d8e3)
(br 139
(br 158
(k 6 16 0x4440a11ec44a22998cb17a5849d9310cb2a42149b11b49c222448b65a42a44ec55a862f4bf85494346c4ec49ac20fe24e99afa29aaf850c9f24e6583fa2230cc1)
(k 8 39 0x2866a85f8578ac97eb38b196711caa86707514c59d5f1161772fd5b0fa166568af89120c2cc354bf1ac2cea18fe232be860a4e1663c85f8a19aa54856d6b2ac444774cc4cca71315841332cd5b5bc5ad5304fd5b4c4b3a762624d8989ae2be354b691913350c6b89b4dc1665949b9674cc5689b13a35ca10a1a665844d83fa6e4ecc30bf10e27c93854a862623c89b32c24e2bc832de1dc9d8cb0a1a668889b2fe266b38d70a923250c3f93b4dc890aa95ea581aa2b220c3a8a71728c98b2a6608910ba36c2e4ad14a9d84728224c54c505194cc2866a9333025c4509591263189f9334c414e608d557c3544cd431fc4cd6d03f98261830c2843a9b6a1a22091354b592113a60452893112284b88c32b2172274ac8892aa5c490a2246a3e2920cb485372fe35c2fc3a8db2ce35d431365c4b098924e4ed1b14113332c8d92138c172939192c226ccf))
(br 141
(br 109
(br 95
(k 6 18 0xa48a8a725492509209e268b8972122c68d50458950fa54a522a25e44a9295841ed6527a15214a4899125229c189650fa254610b91aa2e84f4b914e888428d22ca4849d)
(br 113
(k 5 10 0xa1a72286bf8af0a130211aa8aaa5bc28d3b13f4844ecb4965266294a689d47c2dd25)
(br 87
(k 5 16 0x234908a7284af91917a1ac528b915230c9986709d12a5b893)
(br 84
(k 6 16 0x9f96f13f25208948555119574399893622425753b08328657439a8a252b293d1472e2a6a3e0d5544908a10fa5543d94913f51c91049a3e5cc3d8690e64a4a496f2c64e4a3a661264cd67)
(k 8 24 0x5b8c68948771ae518a3a420a310625cd70de24c42a7e24eaf894ace23e23e4a4d70ee4e4afa8a10a999421ae04f35c559424cc9d028a7e51c208550fa14c3793317a6a88f88f84aa7e518850fe1ec8c93315648842828e909970fe59cb7284554d52922448c94e2be09297a508911113549982b0ce3623d85588a8f85ba7e25c244a71ac121144118a1ada6143e8b68de2da2a88fabe2869987509e244938ab1262be539424645f0891271265549f8b747c9e9330b70f65385b8e6242519392c216e5089987b59ca50a128610a448d5127274468671a435c5281ed112422f4c0a3e03da3e214af98550cb78930ee5083face0d550c550a55242948d14e2ea21448a323c88f8ab07f28447cd51432745387729259c23e5289999f29c8889d24eaf8908488c28c85288f9062668c94928cb9)))))
(br 136
(k 3 7 0x26e528a11aa304ae8b9)
(br 144
(k 8 27 0x4ecb38930ba5a4b5835cb1982464b492517ea3844a9211f2e630c51a76c88a287f54cb6854aaa58454cb08a32aa57cb6a7e15f5545c96d1422f4d08c124a4ed3315332c0832a45f88930a2551f1965b4a485fda159cb09251494fc3129d945292bc8548b250c6b9551422764588f8b71a14dc4985297e32c449432a635caa8a217f23e54d5f24a5b4aa8d72861643b979116b882447b1525c4428952c22854754451ce306f13f1726441dca8a3e6a96911f1723c865ada2f45083789210abe9470621964488f8a197a2e45d0cb58529)
(k 8 30 0x525750d54fc294a318635c554550021aaea8ad3621372a628c470b21ac3e9892da152a18a3a3249c8f9250ea35c9113a15251c4687513a28cb906930447cd08511165c49b87d0d251c1293917215a26e4e4d5156574a98b90ba35c60922134bc856a524f44dc9d5141b85289214ac68489255a4126524b589128e2943e9524f4c69692540a4aa25f91a17434837b2218c47d531961d42449315630d330795842a4a104a9822943554911a1f43485527626e1569393b0fa2a68f95f13659c39867d4928a4ec8f9aa4882a6488a515aa8860a8e57c8f9252d24ec13648b126c434981124514a48a511f544a303ea72146a1851a6e6c49d95228e51434a7a276574a98c127a32d6109ea3e0d23f9a11890d25855f15d494a1092a8e9486e55319657c6e4c10d24a4a1a6614520c0724185d35c304c32ce1823988ca663162e28f8a128c146a8a86146528a194514e4ec8f860ad223e519472dc5c5374fcbd))))
(br 164
(k 1 0 0x0)
(br 147
(br 109
(k 8 23 0x14311f2ac598af13e23e2425187b2742445f08891f28e4f4309412e4771112545b8469ae2525e85189d03789f0fea186b97f28c5b85304893e2f8bd47c1fd632721728c8a0ac210a234b30b31121846b9612a2275252621a4d509d0c224a5c8912724c42894a0f610a2f51f2762dc14655820cab15e14c7f0b74fc4f8dc972494b587b50c4444893a07b4453304f96b50c4e8732de5994215308d2cc4e93d1424a51f0831512cca69b12725ec4f8650832ac5c93b142a185992254850cd52521f42449d24a1ec528691662a4bf)
(k 8 30 0x13b5ac5ac2cc4d8bf0fe5bc6586f262684d513e1aaaf8cf2c24952115a0d50d24945687f12a57c5789f4ccb094b3a22a2c489b1ae2d66585128250d5307305d354609392aa9f82f44aaa614c458671361526584897e2723d85493a5bc274659665342753f2c22ac5694a4a41961126aad65f45aca90de1dc2a5892fe35c4d9392c25342bc3796615256852aba4fd8f0519532f49093f1ae5349494328428232cb08d51829095b2ba4fd1109d8a528c14aa08772962a4ae96148456890a225c850c4ccd524a5ec44a422e48f95b27263c18221521272ae86a97a5045695325252c888d751c4dc0514ec892f45083b98220c50d291ae4fcb7))
(br 113
(k 5 17 0x2dc5094d282a18a198657c4189daea4cc50ca0a7a16e48434ad61862887924a2442b531)
(br 109
(k 8 25 0xb70891432dc4993d2743d87928a4a42ba14b1ec59112245112522942894727618450c92933484a2888a825c8558a31140f252a32156c284892a1462aa574a394529a4fc225511fc2448d2ea5ac2353b24a1122349d0b946428cb714d4c4d50a30fe2dcbd0891aa2f46905b849444444a88e65aca687914124451c7b2660d24e94509d1260be558bd14a5d42e827a4a1ec4fa862860b2469725082e54309faa24cc8c9a1119644c086513327e988b884a0a2598b9133224a589d07f4a42f4488a70f61949989f1725745b94b484d5143284a9)
(k 8 28 0x152a893b2aa1735453f28e17ab69890a88284c15652102fa426a93d2ca2be9486aa8e5046ba8628651c4fd7b0de294afafe2662665b49f5345049d95a1aaad83552152c2c62d65e9412be21c2e89328e5fcd50a752c1332a44397b3545f12a2ea3f8cf1ae50d530a085d1465544f86a89651c378a52661ed3b1dc458518ad3321fca385ea862e4608a1a7e9289d8608a913e4a44e9413543d8908872ca4fd430d55442762e4d5234a38a5060a425f4a38a52f42a64693b4944ed4b15a5989984656b1eca9846a4ab39710b7a420d518254a86504a693f5742f4305431532b43b8b929a6182f65e93113a30c5393f4ec928b594327a1aa5e84ea4a2acc1116152a696e1121229096d2ea56cc285994a166a98ad0c32843b84e9165c450cc105f1542cd4b16e57511)))))))))
(br 96
(br 133
(br 139
(k 7 24 0x33e31e5ad3107f2fc5f53b2f64645394512647cac93731a25c5cd3307f50c35cd50b352c09d25cb31aa58c6b8ab5c44cccb14326653cd98a929a52c4cd3b1614f4d086bad61fc4489d0b32e450d592a60ea31e9ea4e878878bfa82ab89b8538d74f51b)
(k 8 28 0x12210e6b89f052ca722c4f8b712719c27c538e613eb386112e24e598bc95a4c4bd0b34cc27a8db1a57c5f835d273364dca1919266634ab87f2362365395f13e2fcb189725424a8dafe2ba2cca315315d46c9894b5c42ca9293b2b25842153d3028788d88d91924e27c37aa65c49896b2b2274a695228622c9305196b2a68f9472b6354c98732ce4640736bc2e8970c24f51f23259ca384f2dc514bd15922c5357f27628aa09310bea62574ac94d27a28435893336634af9632ce514b890f286b08b8a6e1472cc548bd27a5395715d27a51d1b11911b29d334fc35c1fcad21e27ccb09da8e28654d0f13d28e938a5a9a24c1164f56724e9888da6e0854c428c98a865e450d6516f5343095912a2a4a5ae22ae1068d8d0a9a5c48795958c5641cd6529a49d3318b0bf49c8da7e13d584be96f27654cb397144cd1))
(br 143
(k 8 26 0xfe077344b703f94334443d3f0ee5b450cd72b6618670b720c2851708d9ae8c8af83f96e5ac3386b2f41062a95204e96e6191622e28cad0d749c2b4bf0bd244a380816847f16e4f4a68db92755449c711474644c8ad46c549172665589f043c559521d45ad1931e684888ad4cc4989e916152a586b28e27c22cb72cc20c4f87530a5c49d9252de5044885b8534ab49c208991065bcaf8a92da564a091252c9990f15a16e61851af6111345672aa1525984f93a2fc2963f897186694cb93b2de6244597b45d13)
(k 8 28 0x8ba8a494b31130cb11643c5c8579668b9412224948d92627e5f868ada236a9865912057a2e25c5090f262494932da224a993f1fc51845ca929c9c8af97a054a2e65a4212f22652cc9a8651cb695329e4945e93914e55a661174bc28624c535c12d65a4c8854a3660419459a1e255174ccae8afa6e2be9885990f624928a3054aaa44cd10d15b409f32d172361349b8751ae28ca39392224945594e21e4bd3f0a92f53d045a2e2b44487f0ad2b25585995e55c6592117a28c8d97f1ae4e44cd532ba8c85e89994313a8b91922622c2748786f2cc126999a26184fc418d72725945e92146cb7008e5584096628447a7a8b85f4814845549ead614f485472324948893909f5748d93f1ae2dd27)))
(br 84
(br 101
(k 8 30 0x2ba38ca493331a2cca789f0db1c6898a5544a691710f099a2e8597f0fe5444b94b4c42862be419551c627ca78b32d628a89aa253498ac6143524ae95322645c5397f46414f2c6a1a5244c7189d11629c38c50d0b3625acc49750e2a295d29a5248b90f232b8826c5195a9b84a4ad2ba53498a5e15345c8d9372a25345984ea865ac45c94a2621e97a7a0b3aa2948ad2b657436d532665249e92f14e43c36c5397a1f444cb32622368ca722a61534a4859b643cc8840a2e9384ecaf8a32a652ca293126e60c8522e5acba8e30db15c308558fe4bc36d1b0de3625298912621e6a8498e32dc5e8a748423c1fcab2961ec9796722e574908570c2594ad9452925449983908e4c43e94d09396e858b30d22944bc9306a2fcd1)
(br 95
(k 7 22 0x2f606242c832141fd6500a10a238998f61b6398478c20e64d83f93211653a3613a22c8594f11b23e49c388810e653c978989564184eaae5b847d6313229ca68570b65180a74ccdb1561c4a486107f26489a3626c5c4a331a4888d8a32765645b96b24e4a49795726250c8995a2425984e93e2862c626459d753124dd1b15e45ca693d1512b49889f38c25212219c4394538c468ab0b28d9271465249e855a662b4598bd13229297853a324c539)
(br 113
(k 1 0 0x0)
(br 156
(k 5 27 0x93156089aa20dc2d8a511a5b86728a4cc5798110a2645189f2b64644d8b90e2244988b314e24cdb)
(k 8 30 0xb990f2c649c509532964ed1b2668f82aa23c989066a8a3aae24c28a87a662369494e06daa28d94f2ea23caa94917248438912126b5816326243c832420de519aa264b39492765b8a1266a193705397a4d88f93129245c9b9271364cd4d0a74bc1323f9561462ac4993b11f36ca493314223c47d431312524ec9988f2ae1855508953c4a53719c5548b94d232545131750a72422ac939332a24c4d52aa214911132744fc939312424dca491721e42c4c93e16e28c49822e4094e27c9d94313a5c9132b436cb394f2262849892713a43c5b95e14d4fc948ad2ba54c8b92f24e484998db2cc42c234a74f40de8d9330db47c13e51c3b85b95654d2906a1f45088b2a25342dd1f44c2ac44cb74dc27c4191e22620ca31360fe23e0fa9495d2ce524b742c42c8d94e28623e42cada3644ca493343c46c4292222643c858b72ccd1)))))
(k 8 25 0x12912936c3889114315a5f889a5e1b61d4389861126b9310a74dc2f4988834f430ca114315644c5e82554316e1f419ca887d1268994f26e4bc508a327e948539130c619cbf1864c4d1033a665982345e8bd9a29987116e44c4da1e1124a4355132a64dc9790f15f27e2b49790f0db2849b88930c8c8b927436c4a4d127c0a1a522451b08329c509a21b44e89992a14e458aa96e2f451d3729e0bd50cd713e2cd21050c50a1e6189115636c4bcd11552fc4d89997a27c8c9711ae8b8898d104e8bd0bea19a32d654c8993313e244db1aa5748b84a8b92fc2fcb349c166938712de2948797115a2329988914652444c5c8892f4559211864fc0ea13652d2544c26d1109624e3385992720c28cab09b27c49d4f22e29caa9a222ccf08d8a14e4a093d2a62ac9989524a1d4a388d06d2445289c91617e6d8b919e2cc4f89b2424c4e3))))))
(br 135
(br 102
(k 8 31 0x68a8645c958658a19674ac18ca70fa2845bc8f1324c4368a4a8a14e6884095214e23c264a94e41f45095e9989aac217f4aca1aa61270aa2349c8b727c5249c95d2a4448d715e4fc5c8a72a64186892f24e4ad3b09891118218c578b92a64fd3328c2e4aca3e092996344a78a117229c9f95320e47c57a8e4ac5191748414e2eccb26c2b42b45ca5623c3895b13653c408af16e3445498e121058a928889732c568d715e31c2924845b9432b688976664c4890a7224260858921152518538bb584525650449a251c9f8932ea5b4958832661a43c9252ca264a6a3e8d82c41cca92c2a28bb0ae194ac8d124a31d0b0b12f2274ac9492de50c979072c254ca28a30b94e4448a7102484cf0579828985a5351120b114e9a86f4cc2c5652b214eb686d15a304af86896e58450c8d96d4844e8932722226789b176618e3)
(br 99
(br 113
(k 1 0 0x0)
(br 128
(br 133
(k 6 23 0x14d054a9a2dc5198b4c4514a12da2bab388f1452cc122a2aea29aaa8a6af2624a897f0a6a5649c59a6a22e9e845c7958422d1f056a56a48d1)
(k 8 28 0x15b11732cb58bd14a18428a524c489f26a5fca69962b42d9521663e921133126a78b58932ec1829a93f0c22ecc49592e2484a31331aa2f55d0bd2425248b12728445c9b0b32444ccd10a6966a984c51147c1c4979862dc166214a7a72534608550a2a726184e8a78854e4b70ac9751225089f1262945e9930fa1ecae8b726c30521059ad245ca78713544c52f12f3442b5490d520424c8b8bb2a410a498b714a4845e88b2b25d4574810ea2746a8a4a224bc2a4cca72344cb4ac05b28c498714e4a394d09314a5b46a8714cc4d4cb10229a332166379265484ad3926c18265a5e0c626c514712da6183052f1351025b432d452fa56cbaa6626a24893b125c4a695d27a5a551067a7226ca89672fe5d4c48852da54cae85e996354b0ab20f22cc549a209d1265496e2721963785b9162665997f0bd1f46884e5514bc618b247d13))
(br 137
(k 6 26 0xad95d02e4a124e12648a6a2cc228ad0b22346a8a517a575332a633c6589b0fa9c8810cf5841824e90a06113a1bcb287d2a232c9d95d0b654c398912e226d391465491f)
(k 8 32 0x4949f94728a5b4939892a224abc85d9161cc4f94f0fa3551f11f244ac96127a24a12f4d4c116e47cb3060a6659c8d87d1272cc2a88d0b95c44f5651362448fa5623640949099a6a5344d5692aa5649794927209d4cc9c9172deaf89aa7a2ba4843896d4acb2830d3d2be4bc4094f09e93a1d4379252cc909792d2524b788f2dc4ac565393022544091726c27220c9d2425bcaa89b49c4e48d89cab24bcb6921122554c4838ad25244daa2166a3a220b64745d9892fe4bc2b96b13645c3e91f13346ca904ccc115a4bd2b29226c9093b4c41392e52b12a2f4a996112b2844689995a354a88a30c347c4093128a484cf0958bb27624a4cc9d23626ca89314e43e91756c4ac928b30931e41e47542c21623aa792628c909112ba5245d9962660b32566095942c5c92122253c8d8cb15230cd1))))
(br 96
(br 128
(br 106
(k 7 20 0x3325c442d592d635c514af16e166538aca7a0dac484897a14ea78959170b21b42296b23e4bcba94d2b2448979460b34aca194f4e41663caf2266332ac8bd31228651c8ba625842f5812721fc99226122132286ac8b72a2599a213b2ed21)
(br 71
(k 7 23 0x4ec04332a9dade09e49821a8a1dc6b84e89613a61859ac2658ac8cb54450c5345499641ca79392a29983a854962518989331222648b9472c23f89791744425ea894354c584b70a317a0de5889912221c578b72a69389d868a668f859cb315222c519852e22f4a98b715335c688a2a3e8584589c9531351e44496930c5789f10a1849e8a91321622652716e5c513)
(k 8 27 0x9f12a2dc254859321762ce659432a44d5131220cb27d3909f28c2c42c4cb484264519a215205f2a4cb0fe25c9c84596635c4888590e1ec5189c98618453824d430ee53cab86f20e4e4509532261846b8a19072ae5d828a65926b58870b329c28459986348289392dc2cc6190b0fe45c28d5916e4fc9912b2d28889c9131221ec858c314e184148a2966a889786113949ca890b27e5ac888cb16e62cd89712fa2548b8b4a423a93a045ab26593914e54c518390911e449d0b05393a6184512a2646889a89d4bc3451358413e9c97112a2a4a893524228c89)))
(br 137
(k 6 25 0xac80e4664b3196564c597d0598c334261ca194f2de2453913e5f4ac96d515350933553312a06aa56499122044e44f9461514e5530892f4b08b1)
(br 136
(k 8 37 0x6a88b8598c6254589312b21664e493169634a69812ea41cb6a662a6a393d23e12a27c551435444c83d8b32ae51c9e96d2a241c8f89322c49cd709f29c3f807b604339432b26349f4cca594f10e264ba9172e42ccb71435bc9085709a93a484b69432a215cc306187b2749a87f11222c8f9812de45c2a9752422c46a8ca09c8c65645ca662242a89f0fe4789a83196623cb588b0fe484b88b728c26622ebe8635a4b29a531a2cc5f55b27a194c09752a213a909962864d429c8f34450c225271722dc3f92123e4089a83452110a354498688aa6a4c49572962a6a186331a4ac890d232c9789fa8e16913a4a95110a9995b2ca12aa69171322a245d3d05da7a51cb912b4e51b)
(br 92
(k 7 27 0x2b29c8b728e27214528649cb89214e4928872760e52b2ec16695a3e0ce6186193328c266c79812e213aac8611335e4b793b14649ca78570e221c5b9a523e4f5350a725623e90a3613a4c8224518910ea49c4fa3e688959025848b90b)
(br 144
(k 7 33 0x538b7a0e4497b2f25b49793b46cc49451524c4598474c30d22044f8d150ca79271610b3296a391b13b2ec9287f14b49c2ed4314b30ccb0a8861a8635d1b24e53d530bb276ac92b02245499113b6155133a6544298d1532a2b689f9262a6349630b3aa657d5515152ca392b46c2a5452b25d426a6189328e5acac8a911e275432f627c2754f0a72046a93124e0aa2a4b31533160bd46cc31aa5ec4f92728e4c459a4a8f84994324a46d39)
(br 152
(k 8 32 0x2a245c31e4d4a196709e5a4429712b252c359661665e96b04c902688a108f2a445c13cb10b12ccc18d10d12f4b184932c2a4570a594323a2656f126518a296e858545610d152cab92f146538a198622e0b589332d1729a30c5194751533199085b3253c6b94b2053f08593523d3b10b2864bc2cd4d2ae30cdc9694ac264a68a92564fd1f0690ba2865e9761452ea1dc2591f2d215242d6513324ca385d2cc5787f0991472a4b589316b2fe55c97a7e1fca713e1262441dc9513e5d885a762165b82a53f1225189993d33228cb89752f2ac84fd0b544d514f05994f13d50d2b354928c324e15cbc8a32a251c9d8cb2de58539)
(k 8 32 0xba539122dc23611b24c6a8c3276959761529f97911b50c50d6f16e35c2361bc938b72ec838d72f25bd3d09aa664f42b8d528635cb897925ea294f11e9c85392a2640174d132a5e4928631162bcb72661ec6b8910ea21c49a365655113227c5d946286a38448284c306b9454d454854a56564224d50832dc495431334ec2851d2f249cbb4e429d1f2f45882a4d513e2365b88524e17d0b13d24a5bc1683b09223c53d4323a49c51415f354a926a95893aa624a5185daea256b3849c9d3165f4ada8612454c8f1394bc8e93f4cc8f835a162c4b30498d729e49cac89d0f627a61a6a26424d2b34e2662729a92727a2642e92f5145bd0b13524e2a58b0c35f4589961592cc9384916e22429c5f16f32c8111b23a26493834996b0917)))))))
(br 87
(k 7 22 0x15313213a8088097635c1e45d92f05da568887f0e2544519aa13a2649f0c34c45b8bd1010ea30cd10c32c408f4041e4b11761624e8bd13624c5189f50c3289128e1226aa421214e489095a665486a8ae854a6623c518992d25244d9662f468961162484b9041ca1aa22446a8514b12f46b85d9724ad211214e412b354bb1324cca909524c4445493a2a2b2a361723440852cc5ea0224cb895f1722dcd52a62244055115246c5886193a898e3)
(br 113
(k 1 0 0x0)
(br 128
(k 8 25 0x3c89f0aa4cc354690b230c5b84844d8a32749e94d2240fe6a94354c57445966174196274b12341868892a09f4455115d1b41a41f4539311e42984926a17444911244484a509d2224cc3694d262584599452f2254850a29aa568958a9a424d4228ad56416e49cd526a33cb08d71665e4619452622b5390b70e62b4519421213542a8652622945b93d26a5e4ac9491425e89a91731662424c43ad62944d56f0de0b1514b714628aa884ad335346257d27e2b4a9)
(k 8 30 0x9d975354188a324a28a3c8cf20e4fc8fa422baa18a10d554cad90b1212a6958539721074845e9861aa998549121423689095d2a24d48594d266524569072442a4550354b32e4548ad16e54465a720cb13b2c48f87b17228d2111f1f42e4a70aa14e28c910ae94e4fc6d2c21aa4a84e4548751722c52111624cc397915a254b09422ba9589f8d72c232c959252142f42848b30c859652b64f499a3611b22c8592716e32ca48ae9520cb22c3e8a32c42a4959aa1464f88f8a3122284598c329c4ac858c32369293315a4e854a2e09f3549a8952425f4b79311425845a51b0791aa584b1135242bc84a8ad16e6182752b26227c51d2152425690ab228e07d4aca3983274cb0a113e1426b84e9aa0fa30d4319644861859a725c84d44d499a4e21c5388d1364e858a7a14c2e9590a1214254c30772e46b8ad45d11)))))))
(br 141
(br 102
(br 104
(k 8 26 0x1069a96227e684535495546a490abe292575432ea292929451116d450d8d1211641674ed552a64bcd29992b61556354329212b444998caac26956d09314e4c93f0d89323629593351455527041962444ad89327e20535033932549254a4242549791614a55102f6a19331524d5554a45e4c12ba44c9b8418b1544a495b29a5d44a525224162909451865e4514992226249297529a162a88aa98e28d1f0db1125242dc2aa429724d4388a91623052130229a30551049a42b085757b44458c58a3e1625445486f13655c5f8750da225131290652c4af8390da3043052b17e29ccb0ab0cb2a45098ea38ab92931a0831022c5470e616253563544554a318e58429d111492523052b5c455c5844c8b12be284548b9554a393729a4949fa160b9182499890a3224409710e249cb089b13242c91)
(br 144
(k 8 24 0x18226a5896d2be664c48608b108b2bc9f8bf2ec959430e244427214c9796d28460951162998588b75242244904ccb11061a4b893f272244144bf256458470fa35ca1a321422ecc713545c28c50c29d2b20e2868c9b60318c22bcdb22e1c41a5192224e85dae222e558871622dc4d9720bf292519171432a22345b92b2ac6d88b0c11a44cc890b926c509992041b6a38418a19791465243e96211e4e8db0de18436ca74cc1f44912219cc49172a422c5d8d717e32c27e509b64ac429b1136186a1854b0e2045b8b1099a8688822d1152411688b2a31c20e6d8ab29219c5d8c728a5844d972948458589865143392b2aa50c9995d10a2443886d8b72e42c51904ecb726a0ac99891256444a99550d24584088e154a18b9304554a3860a6629c9595204697644a4a8f8e3)
(br 139
(k 5 15 0x26a2925e4478ad3529987124e5c46b8a921655492945)
(br 109
(k 8 28 0x9d14e5742325392b286554ae84fcbb4e4584992e40512e4a3a72664c49611321f44586d1524882a49111e104b28b715e5e494a9238c1128c94528652ca98d72ca554948c716e8f82a52916e554cc98d2ea224b595d1425c4b090208f943464a92aa524418671962444295d11a31c5b87513a4d4408ab15528e274559394a45d8a11aea88c30b59762324c82354d1434d4949530de2aca482e4af2ca1cc458a130e2ac1eace55ca885912231c5e4a197663c544a493a15a50d3f196998a48fa2924a48109926626a4885daa22744092947c2349a8672e22b44983d16e1468c84c8e261a220ab9421c4998892e44090b23e54525)
(k 8 37 0x8f94532a16d990da2bc2bc644c130a52c4494d4d4445652ea5544cc71a729584653f2b642c60ae204893313a4d59127e444b898137a5ec65a325549c855136284c490b31eae81acaaa7e4e4b38d75243796f17e23c8b0e3204519611725e4a88958a31122e45c44fcc12861f4488608cb02893b2dea6a6a588a8a721623485893214d2c45689914e4e5494643024c96733a4ac544ad3125c450a522665345691908595a60957102265791c65485081222265c9262b447cab292998cb136272618285331366c45f9952c25e4a4a5218643a2217222c8116e1021465c9521f4858e331c2042e56129a5746b8bb12264453889132232588c105d9722bc658bf0f62acc89611862dc538891323053923e54525)))))
(br 99
(br 113
(k 7 22 0x28c478a52f2554af1331865085193645c274bb07d2fc30c7b12116124211d452ca28c5153514a5c8a29350a15ec5f8a52342456d0bc81854530c8f9421349289d14a594495471761b44696e13a4cc810c317624551139242056a88691765845b8a108f2723c92914a5e85e996272284229793566545b88d17220445894ad22729995a2325448f9352f25c42dc4686928449881048aa29082dc438fa4e85ea520fa23c285391c42f4ad16545ca9)
(br 133
(k 6 33 0x5440bba8a9b99f2da55c4395325258cbc969604a89731968c91d2fe4f4aa95b13647c929712d645c4596112527a474d10bf0ad2449e91f1525c48e88f3044a4a1)
(br 93
(k 8 24 0x28e266889452a25e41a51f2b60358fe4d5210a620c9389b090a669b9610a256c186339422424e42f87f13610428a8a2225697219147c258508be4eca915112b2e4548de13908d4846d893156355330a269c2e96515a272b09712225f82a42a51926e4ec929394cc2a4bf2b6524b38bf8de1461ec8f91110e5c85caaa1724d92217e1fccb05486111a2545e9b50a2354619890a914a3544d93a266948750ba245212c24947d1331425745b8cb28a4849491626648517)
(br 101
(k 6 22 0x532a4378bf0f24e48c9111824982324846095524c2be49a7217c23c7d17e1fca90a51566888e94613a95849a222f53315a1a23a88b09d49434517)
(br 78
(k 8 34 0x11f4ac569350f25ecc30ce08fa566187f0ce509492725445282e4509868993712956c242618c12224dc2b95b2924e4a88f61dc35844c4851f26e524305190ad544c30b92bc52a663545f82529c91116e5c8af0da254a48792c223e9089994a54425660cad9722dca124c4088c9160ad4e45c95b232304a592524e488525112965745b8810f249c2343592710a5fc569712f230d191332e42fd2928c36c16447cdb2e46097b51c232609390c34a4a492f2ac484929362421b69493f29247c8c85f17e0a4558c10f65484cd391861e448899a323e80b216e5c8c130d3914a4a43483112a2569a89c8c123e545251292fc2dcd50a116e4d4949161b693888a9220454a7a0c14f517)
(k 8 29 0x152908cfa32142948791722b49283e9861792ce64cb994929656c8ea5e51c4588f2be1469c925013c295514e4329972da1f4c38d7aaa4ad132b62444bd192a6524544d10c12220b28c8d10fa4accb9252aa62ca497b51c90850abe99850a7e15d2924d44693f2ce205331562aa488a51332ce90860a7a1f4bf0bf45c0f22ca509862143397b17e51c48890860a32558a90548b92448c9462222a441a261422a52947c3062725248bb76b189c986122e980ee51a3ec5899a8e23e9e88f87d1424f45497f2e21d57310e4749585c8a9296585134dc930471862fc479250fa1e49b11308c9393042bc528752e428c7b155204284d50931469085c91a2f5330fa45c28cd116e2b412634450a66558c5a9226c344908a31b615e3c9251562f4568a14a46b))))))
(br 96
(br 136
(br 156
(k 2 2 0x9f935)
(br 158
(k 5 18 0x2f2bd96d12a2bc6b8bb12b30c9a8ae8f21542d644b120b9605530bb544256c0a2e0bb574bca862569f9a9)
(k 8 32 0x538a18574bb2865351f2c4da88fb22332d2865a8e2b4369810bb2fe6e4c49432743c8d71695c4951421a49ba6a0b11aeae8225350aa336ce99913511f4659125423e8c93a28447c691351e4535a10751964c8ae90a08b51da50953422144dc9d2b6c08a391f5c44cda90a145c50d8904ea3236a562e468423e448a14d465842b326a4c48a33440da28651c478970d64494b1171e4ea89d2d61a56929a49c4292f2e213528e21c538b11322dc9392aae81123aa8e688d75e414e4ad5d2b65c42ad1f12235c5689d1461b48b9020ab9a245cbca6a2845c88115a1b4428a393a264c0aaa12ab28b494726e4fcbd88fa665c4a19793125b49786d102c689b8438c337a284bd8bf1ae244da85947d511550458931863f89f96e4aca38a99565551f07f16e40869d79664545370518bb1372c4951422dc5f8ab13a555430419163481d4a32e44d51708f9562dc658a334521)))
(br 140
(br 94
(k 7 28 0x8f030c3985b1061742b88f2424489529c1b4ab24a1c8970bb3425185bba21c4224b295215e4884d55b6242248b0d095a2a4478b714414e5590218914e5d9961962dc5d85b8e62ba6b9632762d29aa1628e47c488af26405308720cbb1868f8ad21610651861a6e0d430d430ad1224791309151c50caf08b2d615e378d60aa4089594729c4cc4799613530cd714726417635d5d0763549d9532b650cb0951494b1)
(br 146
(k 4 11 0x2ad470af4ac568909762d29d95f29a594ad90b)
(br 107
(k 5 27 0x15328a64c4b93b12223c5f8852565a4b39632c261cab93f2722bc3b86f17630d2108b51ca190b)
(k 8 27 0x28ea28308bc9472ce6c4bd95727eae9430bb24451d5b053aba6c4a1a3e12abf8b58bb372a684a95a15d17658856902624a1899ac626658da10bb2454504a8bda8e588b72ba0e42c4489572da2b4b3b365fc51858b4250c658ab30a175690539332ecc082c51f072b1899ab661a6a6342b42c47f26e4bc5395f2ae2baa68af0a6a3e514d092715e6345353f14562c9b9832ae15347d4704aa6a2c53303694747c3595f59415a2a44a93f28e3551f2fe57c592ec4cd430c344c3128f95620465a560c329a51c65a564c82c4bb146a889985d89aa662ac518890425486b2c20e4c49514e463457851cb11866248b12228c51c4d4a89472c422cd50f62e40725d95628c2c4c34cc2ac499022662a25a45b55d1355142e8519025ecc2a3e32c57d571955ccb08b3a6e26697817c8b51c144214ab12e488af841986a1ac62be51c9a8b112623ca98ab196204a716b28e59d7f13315d51d2b1334e521))))
(br 76
(k 3 3 0x17a17a9993f)
(br 133
(k 4 8 0xb891f26e50c8e86a51d2a4928bf)
(br 144
(br 143
(k 8 25 0x750831524ac2a53328a0a6bc8b728628e928750a72e4ab0de0a9073256244892acd105b902494a88b12d23444a88b2fc6b835cbca6a4ec9795f2d629c498d11061445e8448d71fc6245d0894aca298617a24430d2b28e2a44597913535c690a726a3c80fe9997f2c6225352e2514b5854a6e4fc9594b16b0588fe998d512a1d44395513529caf85492614ea294b256a9866d334ec11644a8e1332f4310ba15661857d3350c5ac22cc32864aca38b394e5b8539721535a42c579494bb)
(k 8 26 0xb582a47f5453f0c324a244224b997708954c518c32ec54c692c6514b6961053a4a3c84a8692fd350a94bcc493b08b17749539081053ade4fc3caa26b85d861b12244b09990d235c9ca6e1864948b9891c42ac53a562762a25d97f2c25149a98f30e574408a3af2274af8bf0d24e468a860ee0fe0fea1ad257c20c7908928c23c50c8931e5ac4987730c41c3f94e1691fd2508b32c5f91d26e2be958a182ac691fd390bd0b1254688a115413524d6f2725447106320426a838418af04b2ed4310709332c958bf1622f5551552861bd391552868e84794e1071cc979772762fca3081272275372a5330a905f9760d14cc224a924a499561bc2a47b09a176518689860ee4e887042a6650c3792528a584812e22dcb9))
(k 8 32 0x4ac2a46845154715e4f4a88a1a6e15e1bca90a149c4ad872aa5e89b8f604722c99ad61d413a458a12dc5bc20d251aa6b8518ad32c5442e90e1430a135c8397a618bf2ec4781a10e5334d42884f0bb1965fc978774ac489269c824c8987b17e21c4e8b72869caf225427a9a92528a32c4287f27203c8870e42889705251c5588b0da508d50ca0b726a9c9570634cc1e947224c085b9350aa105690d25e808e5e92b554c585ac6a8871264ad392844acaa89d0d24dc9ea6a0a32851d1392cebc85191e5484492a2e4a70d52d26a4cc9791462fc548b728a49461a3e1420a2a6a2dc55a72538ad11624cbc8853121245c89d5840be448a32048b8b1))))))
(br 144
(br 84
(k 8 24 0x13f2a2144498b71220842285314618436c5186929c1b64e8920428fa28c53aba448b10b714e658044624495445897a0a50a736c58a3e2844ed6720e50caaaf231294829d5d0b594e2e5552f247429d3b15f4a4a19aa2ce1f48c9371465ccaa9432569c836c852ea718238349961bc538af17e06115e498a71162fd392762722865f8951962763991a0cb2344b14317215e539b60a6164ab05f8c250ca992b27e6c45c8951160c26d94a0ee2fc3796217e36c378a72860e6aa92b47c2c46d8d512a15e538ab27450c1848d27622c4e9191222ac588fa28641d3507d23e124294cb12641c4a8ab1624481489115638ca107d2d25246a86925232c589191425ea660a5112644839774cca4953276624a28931b64d517)
(br 139
(k 5 17 0x2e4ce8e32f252c9d935162514b098924a5246a8a1a2211a6589b)
(br 92
(k 7 20 0x998308f630c2145f9261bc888e310e4a4578578c626a2664693a26a55cb596d286126a3a0e0a6558469192922249a8bf13a2ac9136c2bcd50359552349496d12e224398af8ba10a52842a222be5086a92259c3c90726a538af88fa6a514b0939252524a195713f41c29d3717e5189b)
(br 140
(k 5 16 0x6a84d89d32c528d718636c5e89103e97a2944e89528c2487b0da21453939)
(k 8 25 0x6d93a5b44587926a0db6249c8950892f42bd330578a6514e30b717c18c6927e0c338c99ada2f24e44a94557c1a4c496d28a254458932f238c7902348916e2bcaf85d6245593f28a6e49989517aa889584aa7e5fc578e31ae11a8f83397a9494205b9429c9892c217a1f4a987332a928871260d2528458e32521d4468a315621cbc8db12633822d391c64885d09c889284948ab0fa21c49869214284951863f85e8e3252244bc8d712a4d84584cc8916f2526193727e1864a899a7226c1ae3d916508234a15aca3a222fc26c2c9aa32c2fc658a51aa1a41a4949332741366592a1aa32c949330621dccc96d0ca318a488b1fc1fc791122c21e41a9252f44cc92877112518519350fe2544592258857c24a36a6a252b095d26e51428d511892525e89a8b74e41c64e4948ab13a6db0a10a2de449375b42248895527e514b09396c418c718d25094907f1e44d8cb17e11a2944e922354a7)))))
(br 156
(k 8 27 0x29c4cc2bcb738ccb8718793625349fa6a51c8389b27a4dc2744a4a95442be9992218636c8393727a4d4ceae21963592702de6d9a32562bcc7b422fd3350c6b8266949522fc9f9160bf30e224959690d25149d89b59c5456b4642be998fa1332857913b1422a2b19272ee4ad5d0618a71aa2fc569792d26045cd3336c36d2714a51d1111949450c6b87d17e2f5610d506916714230caaabe05fa66b39b334a20cb893720e2894314631e9489993729288850a7a0a129ca913d624286999254642852736cb9)
(k 8 34 0x6182c4bd1261f46b8c30ce2dc658891aa4d424a321228895529a4740ad4d4a18b717aa88a5142122c49792ce584619750d223e9394723a4ec8393729a2768c87d36c36cb904888fa22624bc93711628465927544850a10f222c58a7a0fa36c1249d0b921450971514275250999450ee1f45388b2e2284448b91b64f49d026a2222c8e8bd24492a56172464b49610c32c41aa9987f13629c65a56444448bd24a94828632d1127aae88d0fe5b49390b45c2a2bc817aa88589966445f8499b61bc2c92b30294856af24f48f9754ccc38a1aba2442cea88a316212236cbc95d1623551f19650c0932b436d1f1535d43393b544958b3857b0250c49a8a126c895d11f28c4accb049164b7847d511aa32c9590a15abc9354cd1908d2e42dc7d1650b74a49a94d062224a88ab1264749e94245ca9))))))
(br 144
(br 99
(br 139
(k 7 28 0x36c274222af9412ec6d8c11563166585d8a0a3e27c80a6a4c412f54c60b162843a8912be27cb18db2222e4a094b49c27d4909aa028c827427c528bd176809a31a265aae26e8ea665fc49d4f08f9769d86dac20cb2a4488b914222cb593f13a58cc493b38c47d2512f26a494cf)
(br 113
(k 4 13 0xa0933312214a792515523c618db17622ca389f)
(br 103
(k 5 13 0x998b78bb49c619252721fc9a82852b24449cb91364642cd01)
(br 143
(k 8 28 0x958958a596b2f25bc55a5e4a4c32e213f2965acc32dc5185b9b6166338608a314c36c4bd2b184a384e93e0711a4608bd172284910c34045484652b1b627414ca9252244d512925e22c49d4b12736c7d0910b715249c55a562568089f344444418a90b73044a4d50ba5e4a888b0d11225e47512b4044049f146c485b888a56464548b91821a297afe1425643d8b92525fc5b9190fa4042cca92ec0519423c9762665c8c8a8e344608b32e29284a4d509f494608451163453b)
(k 8 32 0x13f101282af96327205553917cb99350bb5043f868aa2af88b1561bc4acaf4cc5ac5785e15f4cca293f1662396115f13aa592f0b59570de4c4889252ee51d330ea196a58b92e64fd8b1572961dca30bb2c62bd970929765e42ec929512cc9c8a35fc2cd6f065a664ad3b07d1aa5849a94124a444bc84fa8e5443b96b14625e1dc5c9832e651d8b32e10627c3fb1e2bc9f96f54c2664bcbfaaa94895817a8093924a4446092932ccd94b15527295a664c54f1010a52020ea6a8a11024a44f8bd4cc3587f23c08c88d274cb1762f46a8754cc15280982504b09252221966887f2fe2e4bf1552a64c48c9511522dcb194f07d32c5189b36c4044ac285114cc17e99946256a78d10bb4944a55112b26c608608bb32c22c8f0bb4ed37)))))
(br 113
(k 1 0 0x0)
(br 96
(br 143
(k 8 27 0x29c45c14e9d9415d4166539172a6b59350a1952b18971175bc2397653c4ac1e43396623c4dc7b17e58d2706f24ca58710fe28c8383382f46f0532a454c952ec3b88f12e154408072ac9410ea244b695d4645485acd52745acb92cc5ad3b0812b21dc448bf126af83346f4d42e45588c9aa8b8354bb41c25c710a30a62fc3b88f13541c408fe2ea11e5487f20e152378932da4d43c94e9982248087f30a23d432be5e4a893f14e2fc519350ab2dcd115316f4cc8b05591604905326e3f8b90de2f26a89d2ed3310235c6885d94e1a22a8b316e8882665493516e2663796697816e54cbb15149c4cd69102cd98d1371e44ccb907224c518550e25fc6b9474942a6b489f9460b1254928a10f24ecbb047a865151912b2e44ac77166256458388aa9011624ed352961d4888aaad2166a183a8d12e41fd2b1930832e51926e22250cbb4ccc3)
(br 157
(k 7 30 0xcb2cc2d60aba0265a2e355792be4e49f897147585191421626b865aba266b6862d6b5044cca31a22324cca7119266b3899a6212712e659394bc55c345272bea18998bf97645c196a3a3254c2c5430e622c519671ae564388a725e9294f0a18a314e504af97652c4092f172564a3a6e13e3452b0b309f504b70b123a50cc3)
(br 131
(k 8 30 0x5484ac6b8fe45c2ed5f25e23d4b15e30c2d6578619562044f9531461fca38b915252d430c19769f84a82f4958852ac66879142a19371161169c87f1523544089f2962fc5c831829a6e4acb39012f61b4aa83585f2ac418bf2de2ce4584f9522541524593a0c69285597a12a2e4d514330cbb01769a8d2b48792a653ca59252826a4958549412da4944988126e6a4892c409d554c32c62046a94b2564dc354af0bf50ca9b2e1692ac254c317253ca704fab2224a78af17d1cc388c591e1fcd48790931869b8811113541c5ab29654d510cf8bf2962bc6316f0ee3f8549aa2042b29a97231e27c5f96913a30c68881296a189ca5e23c29d4f2a6bc84e48b02593e318bd0532a4a588128c11c1528085484e8d22c8a717a225550d64e43395117613a58c9f13516354c810a90d44e5251534ac54cb7a9e2a29b9969989284e98623c409791722c45194b1252acb7)
(br 147
(k 8 31 0xa5a8e28229e0e6ab91122c444cb1724e4232aea4a1aaafa5629e1562442ad0112a1e4af8afa562bea783552b54c1bd252f629ea583586e2a65489d14f1ec2de9289c95252c358bd22c9796616f19a274b10961ec4b8ab09d404a19960b3116a391d25e53c5f8a926a2c4af02a4cb22c579430de4482a659a022744592515651858855a569b8258a9a563f85885887317a162548950f625c5191d2726586f1aa2284f83784595e27cb314222422cab0530853544a88b2fc2fc7f0d52f45ad530ee13a658888a92329b97615613e3b94b15e5ac519351664bc4794f1022fc6a9729980cb274ba9431aa1d5551762bc8c8532629996303712ca983b8ba65c176ab8d524a584b191625e37859b0632ebf87f29e35c88a2e0cb2ac599450f221c9a8a32c21bc5b8d512a4dcd1)
(k 7 23 0x52c5d8cb26e5fca987714e5bc4593f25e17713e166579672be6ac4780aed39664bc588cd5ad431011766189faf626a5385a54312f2cc5da962f64584191955c2d2a18b92fc464bd93110657d6f0ee2ba564448b1afa6344096b0aa23c55a222dea9850cbf152355370654b4959554a1a022ac5559f0b4a025043b92e2ec989370a94744f91132d33)))))
(br 131
(k 7 23 0x714acd1116224ac85d14e1ec9c8850b12444ac4e425227d512ec4892b286256578d11629998928430d5f12926c5f82c4c32dc4a4a309a93e5ac978559a257c5f89b16e35c958bb22e5649c88512e29ccb09d1394aca90419111ae4accb20451c2bc54a6628cb90a19764a49589faa6344b189fa8e26c38828cd12dc28ca9156122a884891625c6584acbb30cdb)
(k 8 29 0x2e44fc579462ac8c95112926c9d88f93708527c4e83a8c21a41ec8309f2a21a4a49290c220c8d04f972488949ae23e3e8a711f46449c5091226c0f6939490fe4ec8c88922cbb0b91c447c810a32fc1c4b111f07f13a28c4b8af1262c4b92dc1162151130c24eaa89b2ae28c4888305ba3e959610f668836cb72a41765ad3329e524928811a2224bf93b1865c4aa86d9ae55c29c7b1522c44da2e0ab4ac8ba5e1460a358cc323c26622c8b8612a25488924a5844291114e30c5d8222a1a4e2ecb3888a6e554388aaa8e4c451d251174646c52b0c4a4e549492c4cb)))))
(br 102
(br 109
(k 7 27 0x1111192d2222a097620428c9928a2244acd111144c444d72aa584465511130d747cb0a5226c4a45c8d11324cc51aae23e2f25ca4a0894a4a88a12662ed470bb4c42ec509192b42642525b97235cae9450f225c488a117654456a161194a4af06888926e2b4b72562e450d192a428c6b92b28e4d45b889252495390569112329499624a4a48f8724b9102584949351220594cd390a1102a88ae99626d1113361444853d512a42a54721645c9d)
(br 159
(k 5 15 0x18e8c9392964c488830a639452ed2b10b4d44c49916318e689291024bca18a9)
(br 149
(k 7 25 0x1164e87d1252d64d42c43fa225542324f8fa2845ad392ac2c4d70b12dc2c46095e4dc8b85899e2326388993926c4082225891708133cab1825c8465332a45042a4b119e31c3c9394c42a48909f2662e42758b2861843e9550c1286929451121654449296b18ea094716947c504574c133256c3693928a8c8328b92c4554a19961124dcb713906d465312ec2646591f16e62ccc8c71124dc899a204c956a0881152194638bb13a1e44486097255d0b)
(k 8 39 0x51c9289294114147ca888893628eb08979474a5132621313043c94d2a256c5c91f24a4a49ba162ba23c978a11465445c88924432d553444e84bd29172304449524e4266ae99e11f4444455d2aa1f44d95b16e32c948999425d828e859a29d80ab4449f2f65acad85917e1ec4888d16e2bc5189b10233cb095144c3c855a1628453d290aba52aa94b2622262dcaa93121628ca8889089102a0820d5528e4cc5793111e2fd5714147c489a2156344858ad2aa4a4b9048929544608ad10b4c4a910b0b9504ab8cf252a28949ae13a33c27ca113635c54a720b09465150b18e5acae8b913a4e53b09898223e8893b2525da6a1762b4bc9290fa1c46593b13a1e454a3222217f28e58a26514aa891252a182ed332e64d49293b0898814cd4111153c9884e9112826584f9a25fc6b8b594f2ae44ca593b26a2629996342d17))))
(br 96
(k 8 26 0xad44c4a895ad62845b85b96609d2ac5982ac4728e275390ab2ae32d1909a9563184f8aa204978bd4cc09d45d0128251c9a8bd12a2048ea7a2564e52508c93a37822c598cb4e48e88724a4f42293f28c4f4d10811963084584e9964c47f11327e32d4b1194ec344598a347c146545131064d4989790f615a6586587f21c28c613121968c86f17a2049d8f210e27c1c8491564c48e8b09225342c95712a13e508ad146544156b491d3445e898902262928b742c2742ad170c228ca909d09d28cb9)
(br 84
(k 7 25 0x139404378bb2a25d4b594b2761390b332d192fa36ca287f26a554b5aa627a85865a564fc42cb59130a220497aba0fe42c9110b0fe2eca112f2e40f29ca624744bcb585f2aa4749a90b27a624c896315e574c093f2761fc488b91428b88ba9a2662f69490b3540f25448e92f1fcd10b70bb3551f)
(br 104
(k 2 2 0x3c8b9)
(br 133
(k 2 2 0xae979)
(br 128
(k 8 27 0x8c82cc2bc488ae9454d44786115a2dca135a122bd985079295391028988c9760af44c528ab232bc855ad245c9f84cc3544448514a4d45694253c3ea722043d85796e4652b1111192149f8a525416b5049991915e2fc4787b1569c94f2d24ac9891f23a4fc8b97a2d2a588c82c8d50d24645283e96e0b7284610a51e457481040a224bc9a88f2722ad7944c2fcbb059a228f85d8d514a4d49e94f45c9f88988129e1025591711147c285894ac2954b2740ad17ebc8ab27a4d4958b30fa4e9962722a6ab9612225a529)
(k 7 24 0x1a433cb957436c3082f645a2626c9b95305999e554284d516e9582eca136d1113356c4ac99a4a9c85da7647409b9769992b4449c8889662ac9f93b1b61fcbca322822449a88f45c09d1429992b11e5546da224088c8cf5146853d04e9514644793b2265ac5b9791423551f1330cf1722f45b8d525e20513176474b493f2825149d91f2329487d1532561f45f92529e45c5e9352b652c9e8812f25a49494523e988cb)))))))))))
(br 96
(k 1 0 0x0)
(br 111
(br 137
(br 104
(br 106
(k 8 26 0x2645982a976266ac85daca17622c911592bc1225d8d2045962b390322e245a909892a244cf09f91249cb4b1a12f2aeb4ae216210a15e438b28ee1a4164931374ecbb0935d427c3109f4fcb592314216e4ec9b92322c2ec2653127e184449225487909f93d57c4d85dace5dcb589ea5e48c2541769e9368b84f967282594a2a2a1265985491a17666c4d8b89265accf0b326481a32131454564b898d4f5610911522cc638b109526222e22448aae154bb2064ec3cab6276858ad84f8bb2d28c9650f25741c55906b2242c54111a2cc2bca14442c49e8852e213d514a915b53440cb8ab21328a8a11225a4b090b0ea224c913113d152514468c92ec818b329a1e48aa3e2ce47d0f09113b0910fa5194313b2544488f96e5d88313122c254bf16526c594af09a15e3a82155b2762bd190af27c2bcb331a44509)
(br 103
(br 99
(k 6 21 0x3322a45d91547c8c87f2821dc28cd90a919c21c690d926c2ec750ad20c2ec5192614626c4299225e24d0316527c47c4d96623e27d11)
(br 155
(k 8 27 0x4d97662c3d89723e15a8488d16e1542f88f8ad2445948a9660b3244d92220cb26c8896216225c4d8aca621312b47913109e84856a86196468aca1e162b284546947c464b30b1136504469752121e4518b30961644b9b210f564bc8d9232b58588f61362c4a087d29e12c2c8972225d43c93f21244826d092321666c9221762b4b70cb22228a448ad3247315228615e4f8a92ea1e41583b09643c448c90af28c32c5912e16c1f47b0a9424568ac89f23242454a620cb5ed1f0bb2dc2bcb306caa24242ccaf0f247c910ad0fe5745b88d122254244a321eb593f15c1f4b385511f1455bd09091544a793f2a65842dc65a8228aa58a88c94d42a42ed094c44656b09711a2547b0c944465)
(k 8 24 0x5682a44485495a324bb2bc3f85d9b212c4b8438f652c225090ad12a4646c8a927e5189a9432a2424cb0b7234464224c91f44250f0af192818288ad2cc2ce45c8396126a49c2bcd92825d9032622cc9101e4ad1266589f10628a41ca097615e0e42ecd90f60af15a27c8f8d2a287d0f2ac85885dab2448bfa322664fc8ca2e0f22c4b313f0934c50905d1b2166849221b2424b709b2865e4b495929a21cb092312628c8a90727a5dc8b92726a15a8c8913247305d92a20c2ca494349350435046b16f0f29891f0b22da126989590da2143494127ea9849a325684a8fa12726cd904faca3649104d9b224c4f88d16e4c4b4824c9147c8c8cb2cc2b464a0624a448971610ce145544b094328249c8b86724a1b49f8793644b9031121966483489747cb12042c511)))
(br 100
(br 133
(k 5 15 0x4d4a793f27629659d0925e4cc31c4988319647c5da7a5a42dc9911215a5885d8ad4545f8a9)
(br 176
(k 6 22 0x1765094b2d253c9a8c727e32a494ad93b332424c2889316514b29571534f462d3f206a8884a4e2a2a188b8ca674b3959)
(k 8 32 0x15a1332a6654c49a9232a897919640cc099d17125ea185b52f24659d3b0b145c4cc51ab625e848195512f28fa8a2e64ccc0899a7656c5451f31a1342ea9a2e245d3d0b127a93813f24c50c652660ee4ecbb5445457f15754cce97908115284a8a49c9eaca133514978b38ca2b4be98527a9a80e65da8aac847c659535145089b17e6149e88a8e615e818b10ba4488a9351d41ec4889d8e62c525009913e26d911f4188732f24d456aa225ccea8a1d4ac8b10b14945491724e4f56915b44457c2ec2ed2f2ee32c49aa248c15d3d27645c5145da1227647c47d3d5645141cd672241629d9333025648b94b1965e50305b49115a28657aa21f45887324e45ca6aa61174f5110750caaa2514408731f45493d15a564a1a6a9b83e85155126a45c4f5112d25644397625c8c89f22a2225444593f26a4942a9590e22048c93640c284a30f20e64949e8692d25648c8932144549917e2b4c7)))
(br 72
(k 1 0 0x0)
(br 88
(br 135
(k 6 17 0x2f20e6a284c95f31e56cbd9572ce40d31131664b28b5aa62a66c89ba5e26a4f44c9710f21a466a460fa448a9)
(k 8 31 0x8b8b721627cbb2c2224464bf9812d6584889310671161846c90240c5fd3f0a94d422240aa63e8d489517c0766c89207527c27ccb116578a78a9902c684b8791411b42a86123e2a26c90e0d95145a5535c40f20d209b5a4790ce17c2ba6234cc89332ca53c9b83787a184919021044b989132568624248d31665ac3594b1364cc889195fcad91f216364b896309f0971d4888d92e2b48a933412658cc197911a47d452465bc8b87531a20415a499670a093e34d3b0ad63458d5d0ea40c65a3216924c8b8d227a1fd1113d26eb090b04fac65fc8597922e48cb591154c5e42dd695c4448d90b3a8a12c4994329a56c4593b13754445d2727a28a2544389f574664691515f4bb8a8ade42c5152323e494504a2a6a2ae494cc8590821a4c586d22e47c9398f54c2829391f5a45448f97d2de184929195c424e6c8cca8a22492ac21b247c918a9a7a4cc8ca222326984f8931024cc918b72a24dd312ec73))
(br 99
(k 7 24 0x2b22a50b1264644184391f1091f49d84aaa223e398552220755742f9311522a2b391f2b652cb88392ae504a109522c9a97619a0824d8f213e4c88589313b2ed1509313659c8f90b0ce0ce26c939171520c4b48a30d6464889090a15b4ac91f0be5d8508fa1364c89704722c43ccd3642b48794b2222a46682290f364b3)
(k 8 24 0x2ec91a32359791062cc9887d0b21364f9711b227e3648a99a4242664995224e28c3d9590fa4c48a8d9136544af0594f41951f13308b99d26a5d9b249c9e92f13e4242051f15a2a4989420d94548b94b23215a4993124e4ec9e85925e1263646513e47c99135212878204a8976564b887927e4d4284514d49712ec2ec75166142878af12e6c840a2a15a9eac21262ae45cbb0bb1945ec5095a126b58d9a222d6a584f9514ec2ec8b1631761d8998409765e4848a915e444308921761cd1f04a9762a4c687b0c6264b588923e2cc4593f13f2b4570bb2662cc39a1e10f1cd3d05089f0ae1943393511628c5749515252cbb0be1ec5f8b32d63f81dc2ec9b14545ca112e2cc579592d622ca58cd1324fc2ec6536537)))))))
(br 129
(br 108
(br 97
(k 8 27 0x4e8528d71265ac6493529e25424a4e9661369784eafa5b49d88fa8a4cd510c22d652cad8aca4a13a9a8a8a662ca8b84ea5e13a509220c90d747c2753528aa889aafa25e33897aaa17e53c750c245c99af22a249497ad24542749788ba6a8886b92f27a4ec3a98d2aa4954115d17b29e9a91558416264a3204eaae59cd59735f46b87722a45cad87f185494459871464fcae8db8a8aba4d48a8a2932315531333565a4b295511628a9a9412a24fcad95d19c274a89412b652c3e88d3565749fa32095244d49590da29e9a91509d285614e42baa0826d2f0ae6855130a25ecc83e9921394bcad9176442cd81050a72368879255d44bd150a8a5eb481b52f2ae54d7113556428d6112f44445d1915b47cc7)
(k 8 30 0x6781f445c572745495b0a5514294c70de1ac1452e24f49126a2c661ca89614e453c7333c45d1f1263d9370bd94528216cc589318e294cf4bcb312e54c20cc913614a4c8659421929d8d70a52824582949b96620c6b8cb28c22e4bd45136454928c730a5cc8c9112c232c44953132668499172fc2845f91928233c889512c21ec6590e14a4681831969ca2e5f89913719c1dc970bf57c22c9126652c4d91f0cb2cca8859a5e1ec0566591e11e6688117712e5182fd2f43c16c3695f14a65cbe840b0e15c3c97711a1664e8591635bc258479960eea985190e13a878c912e67864a765884e424d2513b4bc998638d20ce3d892902529652aa4548c8529522fcc5))
(br 136
(br 103
(k 5 15 0x2c44bc999aa554354af0b15bc5184199211e5289fa622fe2448111225cb08c7)
(k 8 34 0x13717d12e27a8b8d316655c5f89aa6e4e830c64a666a9610cb54c2fc891023342cecc8324c296717ea88571665fcb78cb27e52d372d213eb289991e2728b84a92213a369410b793a25c9b89b4d4ae83daa61652ba5ad394f469864ac21924f4d513956c0d34bd5131621cb594b19656cb78d513ab184f90258830c50850926a98832aa4ccb18aaa76334599771a632c6b8812ce4dd310a531c14d122555713322549e93113954cac93a5a44489916725e264518b315e398ab91726658824464957162bea3235c0954bd7b19652c15e64a76122a6897b5a554cc89d89ca5e35c9f94b2aa2b9590295390b22b94b45c9893313a9b82a2648bf4dc579ad13a30c3244523215b45c599691ae25d7126223c65052a6e4089e96d2ae58cbc89e9625541b5651ae1c46496f0a327e5d49d89d142554ac9125a41a5192b6204d512f31cc5))
(br 152
(k 7 22 0x4c93622c5991903399aa288c93a2ce9c8979a619e4b84faae09b54cc50d321c01cc8b1641c93324a9c96f2324997e26e6589c849a7e47c4c8471395ac978ad0ce294a0935196464c313918655c4f9411964783151927258413a9c98634c9a8a94ec25ea296b1863149989e93262cb49611614ec2fd3713523d0f2c463959)
(k 8 26 0x1620af29a53cab8d55e42765ac9d6442bd550d51e422a6649433d531334dc24aa98892ca4ecaa9370fa644c0aa209d49443ab618115eb589b196544ad88b2768a82a65092f0ca6145fa2a5cca19551514945dd331ae45d3511525e638c295d0af19a32c5f8c52ae2649d95254449459d452960f65143149314532d6f1514eca69410910c30de59d454e45142ca8ba664f43a96f5ac1f445d4532a5b4409aa58cb1049a7263803699abe96215a4993d1521c49f22e5045f856963244639391ae605371710a94e43a8832c635c5d0a2abe45c2aea896729e26ca59153125dcd69394dc9f8a8a7630c13b57d372d645d851394942a2afae228a6a89b98e15f4dcad8c5534c94641654e4a29370ad99eaf89ba76534a089fa2a8c892a6a2846a93d5841ae9a91717d494478d52de2769b89b8b38a926e23461a321c42754511e35459a661aa9e961282ac91f))))
(br 139
(br 132
(br 143
(k 7 21 0x508c907335c698498aaa22324a287730c4445b873166324c297613d1928892216e1a43d95911a2644e9520c9444651112fc2748911119267831c9fa22529690bf145224c0ac626e274678992222cc2455912a294b18d72d2388aa9812045685f93f15a15aa195b145102aa95318e52cc29735c42a4d5)
(br 145
(k 6 22 0x2aa18f4e4b99712a652c5c5651022a4c889ca3249c9f99e2964dccea8a264c08a128628aad8a296116e27cc09394ec514648b72f2594a99b10915c4c6963302444d9)
(br 147
(k 7 22 0x19e3245289f1591c4aa9c129a2ec2c93a254ae8c51520a10ab9424ea7a464658c531c4e5110a954c2dcb08890e62ca678d95042ec27ccf2226a83654115250c648a515a4089e8c736e66cc68a09ae2eeaa96b34e58c31d5b1615342c25d8b762c4f54b0bb3645953f0a554c26d2f2fa3550b)
(k 8 24 0x164368ad1222645495d18a514a08a094529a574b396315e55ca18b78ad16e2a5374644a93b1420b6b0250433d611ab302ae89c89f2dcb78c2a760a1294648b73643244695519933c5649528235c4f84516e57d110b096d5ec5994b4fc585454dc61a7a18a4fca197d5c48595b09d2da2a49d9531916245c4b687312a2246533a322c286c89d5e4112b393f1364ec7109d5cc10b11ca119e2ec5f8d931c33cd517150c5154d19156cb49190c713a3645491918a5ccad94327a28a678ab9aaa08a685da829b8cc98526e35cba96d2be2a6ae93f35266cb493b2c633ca08a0ab626e6c8c92e288a5e16d19e50c6a4d92b65cc8c95326e9783556531e55d4d09361465897a765bc4bd110ad584c0888ab255481))))
(br 136
(br 158
(br 99
(k 7 22 0xd72c25ac284c922c265550a556461dcf0c954c0ca45a721b222c649532f66149ab7a2a621845852aa6cc92f0b755c564528f21b2678bf0bb14b5c4a096126e4ec6589b12a4d4aa9591424e86285294b19d6f0a51832ee5bc67af6594ae8bf2961ac599554fc36455)
(k 8 36 0x18a30ea58142cf97f1965ec3f96f23ea999535227c6555528226c9d18b2bcb68a5ad611eac8a9abe4ec4ec5b49d9872b226426cc330227c6b86511f365535741629ca322baad84e85daa656cc389b27627d570a11713326a49d4bc2eccf09d4d42bc2ec628911264ec618a1275330b134c2b28f89f15352c4d8cf0d6192ada7e30e1b29f9992f22cc6b93b1a6564abac21b25b8ac82cd5312a30eb59bd1b2284aca722d630e665592e65b4a516e5042ed5f153324136bda7e5842dc4fc5b93b196c28c9554166489611922dcb698d0caa5829a648b70fe4588f27632c5d9ae2aa9aa6e13a27c57816489157122574b2a72588d72e21c43c82c84fae24ccc913930c30ca11192ccd5))
(br 140
(k 6 19 0x4cc5cd651965ac5885d99e35231cb18d31865354b16f574978812765b4af93f09919a4cd4116d584ad85853f276614ae9631ae234c48732ca5046393716eac855cb69625c4d5)
(k 8 31 0x2661335fc26e615b312a59cb9af211eb194b1ae5c4ae8c72a648caa84da7e23e9d99128227eb2a9a2aab482ed33364594b9a4e18e978998bcade364e69572a66ecb88c7058aca30e59cb28c35e46993f16e1b26786c98e4ecab84fd372a6b7b0a644ae86c8a98c2a6e588458ca5c4be8ac96e2de2dc65879142638d35cc4dcbf0b29995e4a684f92a324488a51735c49d0244b15944eaaa29619eaa9591b24ec3655318e2fcb49572e2574bb4e42aa09519ec29629c8691425c45055d2da5a49d88119247cd51712de2ca6cac20bc971296b7881116574cca9a5f45f8b716626cb09271aa4fc9795556c2cc2c42c6a5af2204c29915bc3656115d2b652d3b09dac25d9410a5adeaa82f2c2ade8f8b0850ae6638bb8c7186294b097e17d162648992724d88f9794dd35)))
(br 140
(br 108
(k 7 27 0x5d8cf17ea28cb0e65f4b78c30a299e186be92217632c4a8bf4dc2445999a28a4dc489ae26e62840840ae26480fac884d2821542465d92a7042bccb5144dc9cade25c1e4cf0673349f8479412442ecb71453241f46496b0f222c2a8cb12ecc8a293a2de504b6b622cab885d8b71162449b9414f46452515d1d4324c32c42ca7049ca8a5e4ae8a2a82162ca848a4a31c15e488c924a4e8b18c960561)
(k 8 25 0x13204f94524e2b45f9370c2df9ad336999891165dcc90810e635d411710bb2a4629aa2822dcaf0b89222649f9b1342254698c715a2cc3244116e1e4448548910aa34d914f4244710c094118e15e4e8a08ce1842457f1922042bd712a43c8831a667840826ccf2a4cb0c519e2ec3249d30c13d63caf13329a27aaf99d2ca34c4e9962ca5b8c78919962b49f94b33c29a658cf32457c9f96309352d7312516d63ca59672e62dc67a821454cc810a2a664dd3b02caa2a729e8cd2c6204a0aae2962c69b8912ae4ecc894131424c5953b25e494349412e6ad85154d2962042bd652b62da27aa2aae266b182d966276d884a8d26a85789c9965b4409252e656c9f85d8d555ca19415c4b10514b116e49c9f95b16f24c24cad33c428a1aae4ed61))
(br 106
(k 4 5 0x26627ac089eae21f45c4a1)
(br 108
(br 156
(br 97
(k 7 17 0x47861d7b2749f92f08b2cc5853b3562765ed6f08b0cb23c770950ee5bc97933162564d597627e2c29d98e2de4fc5887b30e2ec275232c251499a960a12745796f0ee5049f8bcac217652cc755c12324c2b93b2de60c4a93a23c2556124e11ebc86599e13a978b098e50553)
(k 8 28 0x478489162541dc1222c4378f64e8b18e613a57865282162458d71325985998e0a52cc439421622946792e0a524ca098a0498c919abc8c51ae2244689120e594b09162642585b18e2a44799b10615c9997e3062c4574a5a8255c4189e8f65f448c9a87b06e2cc9f95914ab096e2e6594b0a761921841bca51ae1542462fc4a9335eccd8871ccd78a9b561162b2b1a6e28a4dcd598d2b2494b2a820fa28241d6333c2944f091ac63d8cb9712ca1ccb19221922549186b1121dc1f88312321c279410f60ee528488a91923783999e1425995e28214a6396e163282a28670a54dc4786d16131c5b8bc9872e25487d352604245ab1852cc628ca5d8a284789d8ae26ea987337ac1959282282a58e7a660725056505796223c448930ee13a2bc39a82184cf1532de48c9394b1162829bb561922dec097d08f29423ccd176564a09610961bca2aae0cf0a50ce5893a4ccbe8f6020a82528ca282116508a931ccb))
(br 180
(k 6 21 0x92854d0b204ac89fada5e49a835d0b2964fcb1a8a41c23d3d2ca14a14a5d98e1252ec890bb4ec4f4cda5ea09a932227ab88678e215e494c9)
(k 8 25 0x2944d57732225c5498107b04590711e5290221c6b89713a322629222fc2949e96d18a25c928af1966485f8af1c45149e83994a4986b99127e4dcc089727a2bc388bf13a46989048952b284884794a314274c90a2618204c926428ac09352dc2c6b396d35e5944b89997e266cd84d59752cab89fac217558d250bb4f4c685294b27a19c4e95d28a5c49f98e2669d8b1aa60bb5845954518e2fca197327a4cc9f89d49c4f42ed9b4bc20e33a529533062fc9a98d2ec15eaea7a336b093f4dc2949a93f2da6443988915b51420cb093d18693865d454bc5fcb0a6e1372044f52f24ab285295e6ba8209a92f2be50cad92520e6b8bf27a4cc26652c4592f26a4f4a52ec5148f0bb0a26782952754c23cb1504be96f0a08a95143a98d362604bb95f2ce6a4b998527a5ac9a96f2a6574a5a6e26a254c68b1332614b895d58435c710af32579)))
(k 7 20 0x17126e15e4dd332fa0b895e498cb51422c2446d1cc4485893a02452354c9f9734f4ce9250a94dcbe84fade508b88509220da2c5372ae2de99847afa1963298a0b132c4899e0c0b3256455caf2e29eac21551715144498519a5644dcc560c1c8368a919acc8a2aae22854867ade9a84984cca12ec244af091184388a59572c455d6113d0e2674b0a6e2ae618589961223286599e3b83024ea7a296b08730f258c55c8b31c59ce08792ee5cd3b))))))
(br 99
(br 108
(br 103
(k 7 18 0xbb1369c86b1392cc4285d86123e4648886d27e1ac950f21362cc378791462544788d2a619c61aaa1762cc2948143c43c9c99a09b3346190621626c710a5102648338bb14121ca589b2b21f46487109ca5eb884e53f1368c89d08143ca9)
(br 100
(k 8 25 0x24a3349308f12f29e49c9b96b2da1ac9f8571024eca12725184d9162a24d50b2c21025649a89f8979422ae614b89790ca4daa2142308a92dc27441a2215152c1d8c291648c3492f27642c43873136584ac94a21626c4e97e26a2a69c8810ca41c5f9852d214ab086910e26c5b95922221419ca92ec265151452221c4b69611028c85849a91f1765b88f10e1a4a991127230c418650a1164a798518529430d710b71b45c4419252a4839150810d21c44286d2de23c418bb46567)
(br 84
(k 5 15 0x25e19c25e9aa7214a4e84d93249c40955504c089f942282418aca1e1068c871)
(br 95
(k 1 0 0x0)
(br 97
(k 8 28 0xa287d19a4949389712a508690672825294b0a128c14a9faae083a7e508b230a504c19192b2a88a88ae935504cc8a790a6ec19c5135241cc28452c219a4687d12a1e49e9452b24255516d306594b593b0a14bcb492722a564285390c2878339194444fcb89ad30a4d42849a88cae21a48798518555d39059444284952742cc44428c7528a1a49d09b284b08852da334469571c456492893a825ac5042ea6a2a6888a894126a9d89faca2829c893a2a17316d2f14127e60cb89150d6264b593b41c8c9ae08881e5992705e2722b9511260ba9291912748c52c8a92324e08aadaaa2962dc6b0b743c468aa99a1192746f11926c439062f2574b084f4c0aa250428d2f13966c939070fa5085288f59cc289d88f2823385089310a5b9592320b2888498d20da4d49384512a5648c91126cbb)
(br 93
(k 7 19 0x428930fa314469852321941454dc9394243c59d4b15d424b89360e62c8831160b8a5e49488926614d088115342c9a885a4e47c4d44296e10222ca99852722344a9350e626d6710b24626a929411114bcae897936ba885862942276c59850c58ee888a9a8259c4bc9d897a82ba8b22168394a2462dc3e93921e23c4953b0a547c48c9325e4d4468832321a487)
(k 8 23 0x1231531369c84ec2ba7256ca289b0c185906255c29a7297887a6a5843092618a10897a8225e34859a4e47c4690b079222314b886112521e454a293d2840da5455d4e4c288788d1264f48c91f2724b84dd410cd2349794521647d3513714f2c25643f8ea4644389759c2642cd232324585090b1662c8888a12824f48c9450aa21ec585049927a464a287d58cb885921427259ca793d2121fca29852e2aa83a8859421bc8721e4e856d2f24a48c3f91f294b7022c93aa69c98326a204b38432c647c46869216494cb13f0228b26143889522a31646a725d4838499320aa9a84996154cd5862ade47c8594610e24ca092713d4bcd71232c64948f93f16b31483)))))))
(br 154
(k 6 19 0x13b47c13a518bf07d0e247d5115a52c9e992272b089392f2c229441c9356c275310991fc2943e99e564408b895232ca090b)
(br 100
(k 8 22 0x8b27485a7e5ac9393727613f30c9da224e44d8b784e9530a10821a452a3e2144189b24c5c4d508895318434b0a5642943a8ad1c442c4d9112fd3d2320454e45649d09f94236a2a28a47c8c90223e24ccf15112f106056b89090da9e9690ca25e9c89c955614ac8228fa272a293b11149c2852513628a40891a2a5d84e52f2da5349b92724652c9d98903e90b1024dc439424ec9787110a47c3c8cf09b2ae28c4387d296284418bb09b274408855c5532b25a48c9a12a428a47c50a1220c4e4a892529649cab976454c09610c0a768c88519e44567)
(br 138
(k 2 3 0x936b539)
(br 103
(k 5 10 0x2507252c3c93d2722f698849a821764e8ad9192ea42d3f)
(br 132
(k 8 27 0x4c49f97725ead86b2ca1dc494bb2ce2629d8314a950453c87aa22b424d5704593b47c59cbb2f25b82dc6a97655c2b4751264946ba162164f84d95313a15aa8985272464c32c20a52ca628bf2de35d1114121e658bb90b11f262a98a913e5949d8cb3022eca0854aba5853d05710b24e4dc9e96e0aaba8174bb0aeb696f2ca246ad8ba95a0a24f48797f2c64e4b782354c418b38da21c5749929e0ea9f95702a9764f859c9b2742764988b1464fc4e90b47c2545b8811325b4b30b9a5e09e8f85d84f24a66cb09390a21d4b58ad136a9849a7649c49d4111f4fc49c9792511a2ca9f91f2464e849aae6185285327e3364d8574531362749313f0c4136ae8da136519b11232aeb782c8951162ecd894f54cc50bb2a4a1)
(k 7 28 0x61a3e2946293f0c50918bb96e4ec6b98a1fc4ea2218a4e43f8a32ca5bccb8cd29e20c4e94b136a989eaaa13a3685baba13b2dca121e4c82dcc527c4e44c91f3545f8ad0b72a4136ad8310aa22c61852aa65448f976222284b58cb1465bcad95315a1fc2a4bb14a4090b)))))))
(br 154
(br 108
(br 100
(k 2 3 0x2c450891)
(br 91
(k 6 15 0x1510cd4dc678c311f2940da6bab226e888b0a8a0595045888d09d284ac84b19eb18458d72fc8589793626e5848a8cd43c065514b09665449d90f1062bc9f9151169c8bb)
(br 89
(k 7 17 0x4a8910e69184dd2f3342c53b06f2fc48c9d10623c2465291524c3349711f25e6b899049ca51620daa09591322822e8b8a22478411ae0820a52449dac20ce58897091151564a29711c45f51113948c9d0d724e4f4a130c1044d9431261dc5ac5bc9d19a2cead94b24426e48afa141555530a593a2c8aca8a2941943b89b2ec14a9383d93a418938588ee4bc66a1e145504a912721e584a19232960daa78831335449f83995e25e2b9534e4cf)
(k 8 24 0x8f2ec2b92a0c392a5d8438a90f26589ea4e589750bb20c14a27527152518298820b11522ec5292a4d81364e9272c4548da24c28a5d88793624cac93f12230c670a313a43c5487319624c4192e26430e6196b10628c4d92325e49c32ccf2b265c196588c311e4ec3b9230de28c4687b1064e8439262641424a88f1865295e186174468831462746589b24a48c32c4d8af21c4985d8c32944c91604592a32c2552307625c9789393615cb114626430d0f1062ec498732fc2743b9ae04530c398cb21e22c6b8bb0a088b5148f93b1966a4888b091e54450451082274a513215e5f8ca19616228254976122b58678a924ebf8bf2964ec15ea897b17e4fc5193b48c2c48b12f43c6b8994dc23c6799a0a8ac25d8a32221646b86513619e209592ea4fc3c84893a1c44b88b13233481))))
(br 172
(k 2 3 0x244b7951)
(br 84
(k 7 23 0x1910a293a998cb4e40b132c5686b0b625d6f27e2cc5184f0c256c4999e24417e4ea3e13a85885a82302504b896920e49cdc8b72762853d15b1310fa859830bb47c529331424088f9272ea5749f94b1364ec5098327a9b865)
(br 69
(k 6 17 0x91048cc309934d3119a32c2dc498f25897113735c262454b127c1e44c90213e5d8888991022745d942324324a290724e56c59a722625a50b)
(k 8 35 0x19e44497af26a42c8831861c4c911123c3f86b92634c8a8619222c64d8286648cf0cf2a265a720a42c8691861fc6baa623423d3d0af0fe5090b097aee43c59d270ca41cbb09b2dc14a3895a12f4e44bc9112635c348cb3520d4af24ea664f48f86516e4a88a9110d7222a893d12f25434b120cf1226a45d8a11ae3345f8cb544a59274dc544678cb1ae34c328bf23e2ec999660cf4e459ac209f1a658a622b60696dc7b27e3243088f96f13e8890b09e21647cd308f8af21643d3151409d4c4979432761e48f8b3062644c293d2b6574b1454325511111956906055f27e4bcd09072862cd6950410b2b66848391f2c5691662aa8890229e5bc444438a31061f4399632e61d4498b74c44d87f22a1a4a289508f2fc328a107b4dc26c478c32964e49992333458ca513735c64898a1620499)))))
(br 159
(br 89
(k 8 24 0x18a47c4993a2a44b8b3a8a35c514b70cf1cc5953d11f2c42b68f9392a25bd990b162c4c44b9710975449c8af1652a4bb93b54c4ed611655042c53709926235c579aa11f2445893322a3142b4a920415a54462a76204a29372c635d190d710930ca11370c3254c595109511e49c3b94f33a27c67a4612e9d861ab612a4e88495b2042a24e4955f4998a99554bc52cb1a322a6b88ad8b158430c5894235c4640fa67a726aa22152296aa83aab230c30c6712e27a2b8ac9110aeb88978ba12a4c89b9260b1a964894a23e4584188b1bc5142453748c1bc4bc674ec204ad88314a30c979450ca5b8b39771614649189316e2f69b95902755356d274e413a938a0a4a47cb785b11f4ec318cd0655149793735cd9)
(br 79
(k 8 28 0x1424ec939372c222467813a61aae2dc10b294b2aa66285095249c4496f16f2bc3153714b35c23ccd0ad204504d50c91524dccf42422c6293b142b989ba2a4cc314999152765449196513b0c926ca6835a5e1169184d96e5053913152c4c50b19e5883b8af34c18a4980d8a7a9bae641c9357c5b97725e1dcce88526666c478c288119a9d8b9a9626e26cbb9231065c55703b9aa6988498611516e66cc79771a61269d88f2c46b9091aa30ca5ac216225ca299726659c9b98f27a4bc418d35bc3141624553b15e314c91524f424c2553b30c418999a652c9d0af33d190cf18557c6a95915e63c989532ca0b2574b889510254cb088f106284db8a51aa334618b72ae0c9186458b72ae54c4aaa234c67a4619e938a59232a2cb89ea5e192998999614ec4dc246a597119e1cc575192c634ce28a15dc9992f3322bcb38d75bd11)
(k 7 17 0x3389c9925793d0d556c9b94b21615e1268484d9b262c9b8b72964c44251f2162c4cf05b9315144e8c52a623c83041c4495e498ad2b6124418810d542c4789d22c42c42cc92fc162649375bc2c44245dd71232648d52d21aaa08c28d908f33d391234dc50862a6225e5f8b70649023549c93110b26c830cf2b4a3)))
(br 132
(k 7 25 0x6793128a4e44dd3d05b2b44a89b9393144dc59ca54bc315110a960449d65047ccf2eccb0cf33429636527282514c30850d9244888af12a3348f9450dc2449c94127a4449b91a25c30c5688fa7a23e6c9321864bd3b0cf1b226461881282494a29260389b25b5511225048896135c0e6204d91322824e8a911a24ca113719e35c658a127c504d5)
(k 8 25 0x3c8c315e514c29712c224e5c49111158c264ad19a43c5d816b15c5da6e4c46689724e5943c8979868892522a9c83c90218618688942222a088f95227a1768895923e53c3289715a6588f854a6e678ac89935c44422c49c8f0a11366648795127a5c49793a618730399452c693a4628a4081945d95512291a6e048cbb15cb190f13a35c5488f4dc4bcc316251493061a3e28a97a7624e4bca186529624a9e89312a48cb089392f23e9b866b022a4a2971102678a58aca4a264af8731024dc12261a5e4b858a2a0bcac693a826c85883b9311114bca7a72514408889325646b94124a33c9393e17649cb49952da454678c315e47ca28d70e2504408a9132564d5))))))))
(br 131
(br 97
(br 108
(br 113
(k 7 25 0x91123294cd89b0fa6049c853d394944ed7f1762464a8ad93a33a4fc4589b13e2744a8932b660c2393928666cc388fa7657d630a51a42c56d17f26414a94a1624aa0814aa18cb0e21dc41a4615e9e9532ea4ec99955136544244b11322c29c89c93a58c9f9415145049295527227d59)
(k 8 27 0x4cc8c8a29432664e825407367c5512e9984189f19c5248b0f2528a9afa5a4515391534940ca52a462765149f89727225420ac21c42446588f2e62c6a988fa463242849f08a5849295e1165f848858d2312e9c8573324fcb491f192494b101cc95515190830b214aa482c4952fc58d9911f35c648452751701169193a564b685d2de3243b85791e27c6b8af9768b8668ca3684e93d49c42c518a79195445455918349cb19530834ccb69151495045749b4a427a508c096722e514a885d246194b4a761845451f0d25b4285272b20c29af33294a165b4a296b27a54c5b50f29a53cb893905da8a4ec3da462a24a894a4e56413693925504216a0a2e16d22d1f2948c8710b09154eca095513e5448c85155147cb889da462c212aa09512925c539051142564bb28cc7))
(br 100
(k 8 25 0x314509492c61e438852a7e54c6584848c8cb0e262a2e264308ad05682c69993b4a4a51424f861132244b78d524c24d1f08f2a255822e5d88f2449d1532423a85284b8a318a2443591710622e5585d90a264294ad27c2b56f1aa2750b16d24e2a258454466caf86712e61ca130a13a8789315129e0b4215951322b4478cd4541ae308f62a2b6a522928b84a4a509d284b191747c4e5254ec2849d8948fa2ac4291f1062b48596d22e9185087d26a5dc919395c44ed59048c8f8b6a164fc3497122e4994a2ac568e20ab176308ad0e28c85653f2924e4a994f484c709a91e464b1)
(br 139
(k 6 26 0xc50afa8a27258c56a465c49084919a1264c962564a48790c61b44f8458962842856f2a63542e850afa31c9a8a5)
(br 72
(k 8 28 0x29e588464b12aa4844ecad11e5144f89d9562546a8569422eca193914a7188c8ba13b5aca68b59162ecc08ab2422d6b2838cb1464a2a3e12514a47c458a138cb1b420d5544ad97b2ea26cb78a11514fcae8ab2be5344f98128251490a1608f47c9906ba421bd1521e1622e2a2849336276162a2a662aac095713d2aa9c85c5455b49089eb325340fa9da3249438c772c2334b1a464d44652702bc3a89293ac8856b0224ab8841a3227c4d87d1190a547c950ee3626a8a8919514e30b8a7a5744d89f42c38c92a825841d52121e3349391518a4d559)
(br 88
(k 7 31 0xa78bb24a25c49891b1e15e9489c8bb1dc318d300ce5087548c19c7719625c378932a67193b22cb496714f47c4e53f0f2276a88691235b432c949532724fc6993b0ee1a4a28a12b46683793910e554a295f58c55c604528cd0d21dc999452b45da1645422c13f4a4ad1c656c3493915e26c3d8cb53c5593317690814322d5b2d24fc578a1a525348f845a164cd2149c25450d392aaa089c84e9768c90f)
(br 76
(k 5 15 0x2da2ac2b4a52725542c6949232722b581232184e30529c6a08718a50ad284c724e454878c5)
(k 8 35 0x24c4f88f12e1a44a8af2aa0d2908d5042d290c254ca692138c8f89095a1352949309f544629150ad49c5189497643c045aae94a865543685d0721dca686935c92895049d292a65bc2954331e909352ca2526b89322a5449da7212138c9c98e29e4e53d1611554849c8c532a664938d724a4553f0378309064e4afa52b18cd09f08b55c19cbb1064cc295751390e4185550f658c9fa8a50850995322604c798d2fa1bcb59332f224c4194f2a62b49f94d13e42ca89252c62949d0cc9810e2719451452864ec8a99522c5f8d31462425144a8930d242871a7e12652850aa2194284909aa29e468a293a2725149d8650f64544a98e314668a20292b44a867272674b284f81495a578752aa2e22c8411aaac8294999c62144e9251332868aa8213a1c46aad20b1a3e5549c92522a2ec6b8b1a861f49d94519a5090f52427d19)))))))
(br 113
(br 103
(k 5 17 0x2e222d5528260c9298728a5b4b996325224a3e88fad64645586b)
(k 8 34 0x871510cb47ccd9692965745d9332b64dcaa93903595e47d254ec176658544c189a9294ec9e894ada4f9530710cb2c4630de564af29615e23c3ea722742ecc709f18e39a461792a25652315a68847c6bd2911f2ec9c93709f554689434ed630ad15231c688671064989907d2aa2ec569560af1392c43597913a42cae8a5494b88a12a22c29f89da6a276999432d651c418bb26c1b52ec345250f22744593f26e5343795328242c498993649112334c0659424f4528650f61cccb93e34410e659c50e615e6c86127261cba88d0672a421c8b09f12c3d8a79a654cb113a31c538508b116413e529262aa4185793215313e658d33165585792223c5454348c4da8a01f44a9a24f8bb0d2604b095928220caf1222144088d1522742acd313213e639432e257d191231525048c8891024a4689aa26e51c9a94d2b22b4a09392d25ecb391f2d654d21))
(br 133
(br 107
(k 7 24 0x1262a226a9494911249c2aca105dc9395131c129564e84e8e62a227d4308913a8b831d7327650c4b89b19c2f66394a1963b8a48f26488b1432ecb186498a112a084ec3149291f29a18aa598e324a52e650c939150861cc419b226a4f4468ad29a2244894528220ca39432fc4a8d3)
(br 106
(k 4 8 0xc74ec40895122344a8921)
(br 102
(k 8 27 0x1168faa6156548bf14e1926389f1424cc2849b13f53c49d610ce26a11693ae617e24e5090a116c08ac9969085653f2a2265152c64ec1573253f050ca110a2b53f18a142b893e2fc28cbc961142638565212a4156a1923276338584629590b16444288d132594a8a7e33c3987b3642c4cb09f09f32c9f95d19e314638f2152162b893b22c31c5493b58d2906c8a915a588790ab2641a5593441622b4519653024ec8f8cb2ba674bc88314a3229a8bf4a54508f94d2ca58c9d95d2aa9f93528a8b8909550ab344d3)
(k 8 32 0xc0831c62a4a4cc9f9b25b4a78d9ac250ca693d292282ce95b26a2b42c213614e4994250c31c3d4a4a58690a145c6cd33324294991351768a8950604a909331c4fd17146649561428f8b095327e58c458c72965044a8d917e2345041e52112a13e27e409b213e3a88b14e0d948ca112120c504bf15a5286493f55432499032d213245089d1215544595693809b584c089d4a427d3324a18e9392329e2ea9099222ca0895062a76554a693328653ca49b23982c64f9232aa9394710624ca49351a626433c6c9762fc8b8ab21cb889f9a224222c196918ce252314790c9274b989aa3e2826893f0c513d2c26494d12a5553b13f364b89470d158c8b9620294c931cb19434a5510c90459522fc5da4234c47c5093d2ca2649d956274b8864a2e1564fd492a25bc9102525288b9425048a9272a210cb097648ca99b24d49f8d313229ca38bf15a2acaa8949625c545))))
(br 105
(k 7 31 0x5888127224c4789d1aa1624a840a9e19aa893d24a19ab194926a5641620ca23cad14648c3c85692322c3d84c90221c448773344288321e32c4a853922234498bf08ca465d9252c653cd10b128654c4e9255044e529066a42528d7)
(br 159
(k 1 0 0x0)
(br 107
(k 6 31 0x8b88109283e91f4ec495290ee1fc4389f28e5288f12e26c219730e620c4eca315e2548791524e2fcd91354848c88ba862446a899)
(br 101
(br 157
(k 8 24 0x1354a4af2a46c8810c95d4438324b10514b14d440a521924a47127c4a47909b126b48b2ab205193e56c9e9923656109489f2c4ac94922c22ea4891902c38948b12c26689c97f15a554ae9155041022c5172544a56305795624c9188b2826881f44e90f2b29a945252294629411b2a884cd2910261cb18952823652706c9532b6284a50d924c8b9832ca47c8a90f06610c2ecb18e65441b2544baaba2749aa46554568d131c47cc58504af0f2315332522046389b2a228c498592c649d19)
(br 99
(k 5 16 0x1611429185399a6c8ab0a145cb39352925044d893a4246468873)
(br 164
(k 5 14 0x73294688539564a4b189310e1b24d88ba720a52ea99a425048c8c9)
(br 145
(k 8 29 0x14717621cb12e24cc4a94b2ca554ae8a929a0b14a53524a19a8c8688ca24c09f49caf30e5441ad192ac15654ab226e26e2a29aa522ec8f90f296152a38ab29a494a527a1562b615733a6152117d4dd291532ac4dd7329a564aa89ba3261c9e96549cbb9514e415ecc9532ea224aa9392baa2815666a32485171172a649cac9b226e2422ac9b8710da1dc448b12bcb89511273448b88132445c4a44a54514553cc59512aa2844a9622242bcd927420563)
(k 8 33 0xd122a04183249093ea995e69c8c8679a25ccad852aee0d12bc52ad6254bf8ad2ac345450ee056aa6908772ee1cc21a6e2324082a440aa6344790aca524e8484a552d270d121c4654730602a4ab1029988b0ce9094708f9a23149c92911236559119514cd05781425793e59ca8a42204194cd0e65bc484952ee5940e6579a215e4e9454cc318872d6a7851c8114aaf82bc2bc9b8972e22fd391165548f93510e26cb49612b22ad450cd464908c945c22c931451452bd63)))))
(br 93
(br 157
(k 8 24 0x6482949f31cb39152321ec439411aa2c41a45851918a13e5091f2461929c88b2665142725284718e23c589b22926a85293715ea0a2e23e232548b491945cd6965117504324d51192c411926d172444a4872042c41525285710e194999692ce4644790f13647cd922a4a86483251927211c56a2e28c318611025049489518e558498a52e648d510d949c0a12c29c9370b493e9488106713a6389cab2246a89925144a88b4d466cc794726e534aa9572ba1dc9192708150428657947152204468ad56422aa4b0e28ab18c70950c21f4aa88b28a2c444915117524b49aa584ad8579b21aaa88a4a6a1335242bd192d25f49a8a88fa2a2c58464af5642bd25151584ad8c7324d1)
(k 8 32 0x2bc2bc1435e4af1025d48c94d2aa2449ea462524e95b28a52cb3a4e28a8f9172ca24c3149a8812a25044994258ca4819e2ea2824096127a4e4438af141106399872942948b11e8b9152a24a493a8a6c84f51724226a94abe0932d61ec58a8a2349080488a9574cf2bc46951464b892124a9195b12352c5144f87b316544b789356449d610ae57c48c813441222c44689d18a5a48a93d2a21628c95e204ad9292962246495f3540c788b4844f9431332544795e21d272ca24c50949024418c25a8a13e6491f0892c4548a11771ac3d86792623caf4ccd11492328b89cab612112a2152729222c5094a232a595604648a9172b2cc9753453311a36433d390592ce529512d24f48793525221c8f94b14656d470ae9295149098e22e49c649652a23649b))
(k 8 31 0x1a20992c49c95612918319e578d12accd899ad652cad93d49c28cad13a08555c812c62422bd4f093a32b28909aa1a24a8589292fc4f4770ab47c2fe554ab5142424a44e5452b651c9e91910a494ab07123e24e9a99a1dc5096329e5482bca91322045094f0ee47c4a94a1526285291f232344c705f9472c261c8f8ad2fe5d4639552e22954519228490a2e0aa9a245c9c9290f666cad94b18ea2921192498a88cd15e244458579a20d12c4344c918e2944a4a927a51cab1122548c89ca2e35462a761a21165489c93d5c4d9)))))))))
(br 129
(br 107
(br 100
(br 136
(k 6 26 0x15448a424e49f9630c2a76555152a6534b291913229caf2b61642486294f0ca43cb193f2ae1244d93929a52827caf1cc9a89d98e22e5fa6e364438c3)
(br 140
(k 7 29 0x29d6128a08a2c2484c587132a52c658a38ae1243988127c0654ec9f09f51cb28712b427648b120961b47b093185371aa09d29c4f98e18a618514a31dc454871514fc29ca18872ee8f83026153b1aa55cd69992ba5c438a724fd6b0af18a8b8539b222e4e4bf09124220525)
(br 162
(k 6 32 0xc315142c56937352574b99790f658c65a6a594a69433425c45791747c4d8890d926a9f9690e21862bc4493f2844f9472724ec53961)
(k 8 29 0x1cc8b8892b6594878c52a609f2445793b14e2145087149432881027d35454ad2d22724dd590bf24a1c44197131c2ee1ad1949f15a126408a5296564a9827d4f2da4ec4b8a71021048a82949f0ca29c40aee26cc51530ec454490cb1363995b03295e6a4b99950ae54c7b4dc29d7d14b31c314bf10e0a74ed0b4842fc568712a22f29a93f30c18e1652513953c229590da1229a8610ee42cb991530250c448712d2204b88bf3641772a62b9125944b87b26a29cb994f17e42c568630b6a423285789221c28c9287b296294c314714e4fc6c89113220c3785712e5648589d0f6408498c331d1f020428c9d4ec9087326e43c195530c742c669634945f8891252bc8b8ad051a4266c29c350c254cb289d51c14e90a86b0822a02398a4586f272909222145f96b0ee1c4af14220c4087f1322244390f21630cd5))))
(br 68
(k 6 24 0x810d22445f94d2b228c9e90f31423c658a31268889923e234a508b222534b78952b25149e8cd0a62345f8651265796128229c4e91515a46537)
(br 64
(k 6 25 0x10442ca88a7a765b4b894729a6c8650ee3423c90f23e528494a5262909693145188f9251364848a96b11a29c989662624c96110e24c8c8ad)
(br 140
(k 5 21 0x54427ebe8244992d61c49da8a5049288f11f31c1c4d513d2b4379864c48892122a51c538af)
(br 86
(k 2 2 0x8f90b)
(br 83
(k 5 18 0x31c6c8631362444c8af21634c418cb0d92ccb590f23e27443945)
(br 76
(k 6 24 0xd91352d628a9e8ab8d65eca58a130c9d88f2824e49b8d3136334a3931025d311461c44894a31cae85917e5443989d23e628d528627c858af)
(k 8 36 0x49427643c418b313e5290b28e18a8b837a8250c6688fa6e1cc9106398a27a09d28c398c710a504cc91f2b29290b08f28217ca697330a24aa89390fa5144946533226ca530c314a0a2e0b222862a6e1b4668a2023d6f2fa6844a89b30ca52e25148f94326e186658c74d447c610a29463886189e98a1cc42877444159275255844388891a12223e18c2b95f1365849c94128c8b8690c242c8888f2fcd90a7a7628c1ca6226e578a49aa1b28a84e4af14a455210524af93509b544a0852aa618e3ba4a27a8b9860369861ecd09774944e90b3148a94313126a4eca986383ca1647cc51664543d88728290890ac223ea2828d211cc27a62a2222e23d3706f2bc30c879372c25049a8870e650c9291f22a2749e8d223e4682a242cc327a1a4a194719a5293122211e1b24586d12e1dcc50fe5145987322a4f81ed37354a1))))))))
(br 102
(br 140
(br 113
(k 1 0 0x0)
(br 85
(k 8 23 0x998d6985262444488a09264c9991335c490832c4da8e15a494468209363693714722c50c9f09fa864dc9991f24454490966262cc88b86d58c4c84f89186d2c2674bca8e32c5997124ac289b9632fe5349293357424427c6d15d266a3a8a5881c52320c04c8ce062a89212c42c48d07f18419c9314622c544c7106a3845a761632cc9111714523ea393b06129c22ca8a462a25b5210b128cb4899a4a0c2989492b4d104896216245c469595c42c54733c08b51d371372444dcb18ea2fc91826e259225989990609bac648a3e08a1b485163494d9147019c912c4bc86caee1ec2188312650492ac628e458a095e4cc19e3e89127c48c252b25485c53f2a215c2c57515e0fa2f8c710a28c548319362642449f0a89221f55909b58c26d110b11c43645487f1611a48896315a5f84f90608b29c7b06330cc9)
(k 8 31 0x123065826c6311650ca78930b22449d83794647962a38730478cb2c5630338c588f14658c4893b1329b87d06726c32d171231ec2763589b3465ccc58549961fc4391615d23c1f926024d7f4ec519770f61fc99a6e21c4dd2322e3982fa47a6e32ca3a86136649624f89d9a60e606751c5788d0a31d48f89d82993e28e6591e21c24c22c8f24411626448a8ebb89b0e628e56c9d9925896b29c1a4bf09f23e324c307718623c4296f23e24ca48d11525982cc8f1862424f83ca8e5ac448a70da2640e66886d24ca484dd513245495a18623c4908f11647c548b328e324cf0d914e2a46791f18a1e4b198e2424cc428a9065a8e534ba8854c4c098b2da26c2c4ad18e564b58b7a2e30c33d111b23257104f98a58c4382a4c95dc578189860ea5687b0c32144684dc4d88f11a504af18a448d11945149991f11a23c83)))
(br 113
(k 1 0 0x0)
(br 143
(br 144
(k 6 20 0x28452820454a5e31c45829d8b4dc999910a92bc2048912f42c31d4f324324c311725e2a4a687311e5e49296229e9a89a95951c688184679522942c88515a664a88c30a5284588754c45b4d3)
(k 8 26 0x61ac628c50d6515e29ca78890a52c631c9f92f29e292184518c73521223883b9425e4a7a6a43ca3845a2a6c8b18a4a2a4d4a6b222924bc389792ca1569a9520c71b22ad4918a156528b32041512b26c97e284c594b15a1569992f15251cbc8896840ad545493122246192f2b24cc9f9915b42049a89f88b96526a58c4097f112c8937342192978cb296a48524408d315e4d4388a964559149149544ba8af1a6c094721ea282ca25e4d54515e53cc90ea51c6284091a15e4488f22aa88a95a453c494772c458c1a6ac83584c95a18454a8a29c5898d2f251c578bc9452d263499a2a5343a95653c879a215a54c5483396317f14e4dc479472b4518a9147534b68568c332224c3b84c8e65cd790ad14c23d4f09120428e1f4b78a92644988129e1e5692c42b4a509133c15d8d08593251c408cb0aa5ac528cf0f24dd0f10b0ae2fc5388f16632c43aaa132ac83398e0ce29c97a9220d31))
(br 146
(k 8 26 0x9d82864590f36463ab21b2538528c92ba664389712f2224550269164d4bca421e4698af0a7a16a885596114e678a4a7e10b484a4a5e0775649da661b2294878811522acb88ad23c2aca88aaa9e32c6390f11a2bc569791529b82a521026ca5364918a7a664fc63afe4dc8798a0559b2aaa822a24bca996124615e9d8790c94d4b289dad22a4a084f8d9604324ab0c95c4bc90f2c419613b2944f91e2fca9822c912ac29483097956648a88bf166142559414dc122478c91121664199e14212242cab5842be9b848a8243cb1365630629522f2858c726e2c6a898d2aa684a488595a48c4190f1a94ccaca62062c5d26e6c9310d232c42c831625585594e31ca795b11243cd1)
(br 152
(k 8 34 0x26c628af1662fcbe9330399623146d2e228e2c8650b12051115a5444bc2a2bf9b92ae124c690f35251c4196915b1864794329e554992b216250979292204328bf45414a50a421622a64dc4187727c5f88715a264a908142c20ccf026d1511529c9911e54cbf93319e51c52971102a280c4c48611065644084fb32548c317e444a88ad1422164ca4604d94f444c48b30ee244b124642c538411062bc6295515a30cb89590ca2149b8a158424656ca515245424ccf31c332888b32d252490865286292678cb0a742ca88392b22fcb09232ac1ec538b794510f48cb096b07554c264a1956204b11475e428e53aaa2f2418455371fc0a72646388327653d150ee1645f8b31465c4aa8a924643d2f07f2224ed490588a71662fc41a2a48c549261264888a9532fa194639612f256c6594f1021648787942c2c5211115641625793f4ccd1)
(br 98
(k 5 15 0x5248892f14730a14488af248cc4844ab2292b18791472642950f0593648a955)
(br 108
(k 6 24 0x4bc2c6a09652f25b4a896232c6389aa4622a6494d2ba192a29590bca22528919795fc455331155543254912f196878a90c2a9a564548a12ca574a39152765141dd49282282688c91128b8325170ab48c2cd5122243cbf)
(k 8 33 0xa892f30251cce9670d62fcc919d1d4324692b6162b09792ca1e4c494d1490b692f324a3a422049a95b3025342c51744453ca91320a7116649471524d52314f50415253ab21514cca09652464fc3c8992b424c5e56d2b26889a849a4223ca68d1152524ac8b32ca5048ba76024c5389b324a08d14845f9795444c8a929214e25e589673322a4ba96d51c2c5172ca17eac94d22445ca0a8a282544598811122a4ae96128a56c91ac6163524c59791665dcc48592fe1d458c29d4915a292c59652ce50cc9163292688648204af98b0ea29cc95b42486911a5e49aa420af1622cd631493454109f1e4081544b115a2fc65979224b0816288992524ce8b328e584a098b53c26aa4a8a282c6a2a14e1790ea29cd145430251d210bf564919892f216d485512ca584c915356c9aaaa161050a2a538892b62a4ac9922c50f))))))))
(br 97
(br 140
(k 8 27 0x10e2721dc4784ed7f45d450921944b85709c9221914e4b1a8aa48ea8ea179254b291f22e365ad14511748cd693b0de5584fc55d391172aca59c12822ee99962604a8aba0910b145d630d2604b6b0a262908b184fd4d26648c8b8ab95a2157d0eeb882ae28a6588bab6918b8a3e22e5692116723e5b43a93f31a5c4aba6658823ca289c92a1f4b12424cc3189b0ad1dc690b11e5990ad1964f85198a13eac84c853d392f2594b185f9b25b57d3324c455d3d2fe166ad87713629e658244ab2c511053c2b95f296a89411964ec244d916625cb108f314b38b194545c1628bb062e22b5652b22a25951113b2ac2b579058a7219c4d96b16625cb295d2e2524ac9212824c5150ab9224fac222253cb88792425649889f31c2c457d3317d4945153924656426c770ad1c44cd1111f24415aa4a760452c462ac205132c9f24231cc91710fa2144a8752da5644688f13e2cc348590f2104a0961242444d5)
(br 143
(k 8 32 0x2ee3f8a309921e458af05f95321c9d12e988ab2c46491718e0a15143996518a28a8788512a174468118722423e85127e494bf8a2ac64bc28a5fca12c65946290f11ad48490ad1a43c829e9a8a10f632cd69852baa893f24a484678c522e58ca509fa8a32c5787908258c90ada4f498a9219251555058d4914922c518c50c625cc90e216439855a622b44a84b9661e42b48f142488274bf5642cc2c41dc62ae2264c394b03b91e5283994655421c9d22e1b40fead96625c911515e42742955943c10e25c9128a21e3999b10f58caa83797ea4812a3b8472448b8971465e4438ca26a43cc70519422c4658bf0bf194c90a89590911c44797e1d44b847aaa17c6584896631c244952da0ca5283a962284ab0c9162b49b214629e5093f24643c9e8ac95658cd5)
(br 146
(k 8 25 0x1ccc52f258cb48cf15313332c2c69c91e5944c49c9635449d84e49d26c276a9ade5889ca8217e2a24ea9214a2c4568592821b43252108f2849104893aac845d0b194324988a12ac2b69c9661926393d05317e05fab65bcb393b15b1951727ab18a8a5e1662b95513b25c2c48717b1612c5570a51dc56c5953f25e1dc9b0a32b6648ad97354c4e44d98e1662b2a592f43c45c9f091ac66586449d12e54cb08871465a456cb11672ae26d5118e18e555410b11392fa878c910e48ccb53cd9)
(k 8 24 0x21e0339362ad2f1166051111e52c43d3b0b1922ad96128a266ac90b0b31b21ac628bf1624fcbfa4616f27259d5921e4bc5089ca8a55517097a224cd410ea1b24f81428b9534ccb595116221cad94b29e4549a88baae2b2b3891ac65043a9962b41cc126c39672aea985f977276b7817ea991e17eb789f2ee2b8cf0b12cc246a793f51423d0b25e0972c4909151425582bcb132c132628b32c22144a87922a33c6512325e52c6591143c1669e9352ee21e2fc55a664544a85190e55c21c9b13e21e658cf11512e22a254871362721ac672e614d4e4cb16659c0b29c89144429e439152b459d0b2c49d043c9d4445298e988c9))))
(br 87
(br 152
(k 8 32 0x8e13a2ac479352c4889372fe06c188a30ba29c3194f11625e48c2b95118a38c4593329e9c8478f613a26c539110c6254629262842c44e4a91322847194a246314d31773440ab5ec909151a621c9196247c3d8a71165ac4e8bd94aa384e8c520c4f8b79770998aca469ba7222a09d21c3e88b33a23c5c45488a22a4a82599d48421d350688a322226c1b5192ad692c448c339112864ccbd9411525389c867314294e351c0b1464548a12924e4ab1c6314539235ac34451ce320ccb0c5091a8e54c929151325044991e19c4f89b94a34c4e8e34ec2fc718d15544848896617e5684282a42ee689225593315a5551f27e5bcb088b03e8852ad430b149432d23055a8ea98658ae19643868a420671a44887920c344770b115a398458b113a538a29662722aca38870ab16666c9c9632a65ec9988759c5394f09732c3448b13a7185fcab444cf)
(br 85
(k 8 28 0x6891f03db2a8b9530a89629d82926497351446a5e1a2478d30c932c4dc9f12f2c617cb996b2a650caa99b2fe51ccf1191d4544478cb22a2c450ae215147ca391722a26c6589f5a42c54112f20c0d13248c84697e4544d89f2765054526e064a32a288d2a6534b892f19e525474cc4645fac228a2fc2353727e28497a7223e9a88f82445893b515371195e4479731a633c438cb0bf584a9971142554192688bf27221d5126a918a3858c9119620ca6989464b895514227c9a87514a5053d02ea8a9922a4b7a6e90833c4c89d22a27d450d12a65a4a39512762944e8a8b0226cb888a9711c4b099228a5481228ca8a9e86894932c9a865a821d49c9215644d468a224944ece3)
(br 157
(k 8 35 0x4e4d501cd51292534ae8a114928e1c48a8890e628ca696f14e8898a2344c95515a14e14e629432ce54c4f84586b1263985393a124146359aa45c4d4444508c189329a554b69452b245c8c845132214d527c4bcd10a79623144486f2ba4d45186351c3149d0652a40f6a894d2b21bc7709f14711c8b08ca2ab28a726c4543b86b26a574ac8c51c4c92829b92503249b2aa62cb7a9e48c4f91728a9981ec9b8752ba29ca1858926554509493149291e2921228ca7a192062a42514a089f15a9b92522c5194a1aa4444c8a511e6986296623234ce3)
(br 162
(k 7 22 0x1926793f28e48cac832c8f8a748ca489f11a2953714926e1cc4f96729e34c599174bc26e649172c45653d0c92724d96b28238c0ae338458ca26e5ac3d8cb06d2c42c4a90b11ccc90731925681ccb112633c5493e1522666894120c0ca254469411122a4cf13e248a489f2c232c1f4b39621966793a0f6698e30cb23c1c61ecd1264598458274c932c7197e19224c9c8cf2fe2d6a39aa1a22cc544c926d19)
(k 8 33 0x2c4a70588a48a3a42649351254e49e94113218a8c86a92f285370a720c325150aa9aa688b392e4d93f28629459859abe34c5f84f91621c274a999e13a28e6aa3e1aa4bc20d530d5344698bf5ac62c438a748c494679c6116478888b1048d21544aa9772ca54ca693529258c9c87527a1121f44a93511a8a8545214943251915a9b9672822cc26a48c9e88d0ea2b41ec8a8ce28c4d89714e9b942192688a9a3e0ec324730c193e47ce31232325049c8e321c275430a709b91226c4b869106629431374e49a89ba2a59c5992527a47c544710bf2464388d282344651471230871d4b123ccb)))))
(br 95
(k 8 36 0x294244310ba24ca795b11612214ac69321cc21621c42ca914a24c5689714e5dc38ca793f28a2b52f2864cc9126e634399692c4bf915056c559622a5530d6534ac8992d69c8488588a52ad1104ea1638c8896118e55c999372b2878488cc89526a2a42a51f11f21ca797f27a1328584593d5c42aca709e90e4bc3185743c264d32c4bc95918e91848cb132c25e3490b1161b4928a9952524418c726c29e8595b22a47cbc96926a56425e4895226c9b9492fe48c998832a25d52102e87d47c90875222aa82b20460c45d07e1cc47c692d64849182b9264888894e2c44a956164d114d0dba464ccb12ce53c62871091264a193f2b23445ac8311f29e568b8a22505194c44684bc18aa2224ac98126632c9b9992ea4fc5899257c8b8d5)
(br 152
(br 82
(k 8 27 0x24c5344e4928b692521ea49424fc4e533314ac8ac9025441e53d28a0624e8b30a738c438ad062a428f82929098e58d0b0c71c6558cf2d21871360ce9c89f484314b892322c8f89c9664f4b199921e4fc4e95212269865c8f26e2721164f88732c23c930cb26c4dca709128c32c390c50a95bd0f13727233cb311f1632ea6592f2a221eb489b51443c54c65a723984e454a9e12c438478b30ae678930e62c8484c5137136658f211e1ccad153102698598cb25e4446991f0f219e2447712e26c4093a23e7196207b27a50511106514a893308154c4885095621c858ad15247c99)
(br 80
(k 6 17 0xcb1a221c2b89d1022644994914e2a46381745888893a24c5250b149484524851224fc9b15229c7195647cb5923)
(br 99
(k 3 5 0x338ad13a558a9)
(br 88
(k 8 28 0x13e4783395213e928971461cc24a62a162b451cd10b0a2a878991472ae5d43996d22a5049e95b2661fc4b8a315a3451908b07688851c8590214722a4090b082124288972f226454867344870c526e978a388725e6988c8cb216a284854725e4ec4f9c60ce06d222a39751fc4545392534c32d0b2760fe9786992e15a9f9561561fc38cd3152314b30ba8a921e444cb06d1e4929a11c65141cd5327e4ec978994d43149b8ad1664981dca791e2cc16667825451d213142cd3b0f6478c588227e998a3a8a14e498599568c8a2a3e27654c599362c64849c92527e6649796d29a9b8598208b698a459531462ac499521190671a4b7824c8115c9e90b21e4956128a1664e58b092166c491f0f254cd30cf2322a29995a0fa2a49b8b20ae9a829e58d1f14e51c9299e7182329b953272628da1665147188f1521d4992440b24e47199e1b49195710e5d42cc5708f1a49a899a8e26665865af22645489326e25c9d)
(k 7 32 0xcf0ab47c2397b10a50c22d4f04d932979250cf25e4e84892e27c2ad3b0ab4dc37838cd10de1d44f8991a61dcad12a32cb326a1a2a9855a8e3141a267a1e42c918698538ab2c225cb32a65bc3c9371a232d1106796614e5590f2464448595313e254ab9470d21cc6992612a1d462a422de38ca29230722b4a390b24a4849b9790fa0943c8691021844f95313a32ca90d121c0a92cca715a1dc9b8871962aca3)))))
(br 167
(k 8 35 0xb098a2644f96728623ca8864962504978d692f4449a85284d9a911e22cc527231cb394348432490ade09b4953314918e8a8589333542953d0d51525648c8ada725b46c93505098a8a9332ce50caf93d51c2a5550c9126568928539626888c86294a554b321e26e2a262888a7a9184f8a5ac243c918b307d01e49b32426d470f66286293a5545990f4dc4654312f4f44dc3d94721eb7864939354688ad2446346c9612be43caa9472a25049796f1aa858638a725e42c6895f24643caa86aa7a2448704f93926ce34ec1b251a3e14747c859430b1324cf0d50204b5877484b296f2822b48793525e2749e8e34ec6886310e42c6796248c8f9a60a947ccb)
(br 172
(k 7 30 0x2324d8649522646c9110538a526a2349b2461924488c9321c4888d921e555371114f44e4b30a538c28d610a55043242c6918b30ae234b2953352584a0862a429b8e326a4cc8791722a18a8c93f2442a4d109093e5546489127242c889153541b24dca69452824d4a89112424d91922a4cc9e8d50c91474643e92121648c8a93931c7188b27e23cab0e3232438528e334d3b19e102658a48cb0e22cd1f)
(br 100
(k 8 28 0x1735c40ca3b89794ea48731362a49c8c58ab84641ac4e9471422a24f8d10498c627c40aea8a820962558358933153713949424ca50ab42c999364fcad82c46291526a44492a6e1028c8488ca1022ac8a92512243c5093a15627849a46164368d115a25e8583d8ab1b24e4b094521e5948a91924642c8b1611125248c8ab09ba42524368311021e49296f2445093f15a2749f29c26e4d92f31648c4996f2be3549f9472fe464a189f1565188c8a71192929b93f0a313aad8ad142344a909d03aa425948c84d9261e45184d9521c41ac6509b2b4b08d14dc1546c8fa1dc928a4a1663a7615626c5882928a919152344464628a136426d2f2de9b92324a56c59cc72169d8cf58c244a89062a2524cb051d672d2554a296f4ecb294d21e4443b96b2be45c419352a64bc9196d19647c6391519e24487)
(k 8 37 0x1392a2224b489b2ce5048590f29250c6982322cc3692125e27451a6e29c5090f2ba364a48a93140a396f3166e55113a8899d2b65743653d21e45c45d811622a537352163444a29810be1dc9a83b2b648c5992131c31d672d252890a4a116244c895d2c64bc9295313a25c598a327a524b68a121e364484a550ca082646394714643c978a11524d93314e364a2a720b128e4444794526a4bc8794914e2949b27a69955099a1e6882322aa978a91a245c9090b26c919251254e4c716223ca18599a60d64895618e494558b114a344e34ec13b38cc721c4181dcb1aa28f84f891a8e42cb3969286524419170e25044d90f32c1a61e4419332922649c8a126a2744847198e32c3449126c5492323e33cad))))))))))
(br 133
(br 113
(br 132
(k 8 29 0xc3056854cad32c9e89494aa188355c4d86713153c27cd912e10e4e8a313d1561cc5197129c2b44d9630ee17c418a52a42866597e354698b71a22ae6784f53f2aa48455c9f9554ecc714517ea389889f2a652cbb8972ce57c3b8851424fc698d119e5949d93d2ae4894905849f2429d89126212155d4310627aa38891b22dc364bf0bf53ca58489a633c31c5b9a2928498ab2ce204518cb14210e528b70c317e4189e93f55c27e54c5195a2043b8ae15a2949715536432c30c915c416e2945597e54821c3497e2ac67095152132619aa11a32c988910fa3543b88b1526782ac4895a688c395517e54c91867276534c70b718e294ae94d24a224a785ba4217e9e8a12864ec6c8d151d1f)
(br 97
(k 8 30 0x32aa1b6e14f14a5649a89d2824c5430ce4f97b2c668c5b891a7a2f6a48b8b1e18c48c5ba7e5bc21c21cad57c16e948ee10e19698a422524b89184ea62638ab9210974f53b01896e4184389f0b12ac338bf14a2ae3b93113b48452c970b12dc1e4c749429ea196517e4ec558d914a31cc697f098a524f53f12e254588912aa252ab89d59c1164c845942154348710fa15a4a83b0c613c6c8910ad2fc3b8b59232524d4bf9432c49d85b92e2fe58ca59560831dc278631165dca19570ae5285b8a50ad4c4c709f8c72ca60431d211212dcad0ad1d46c8d55651f)
(k 8 38 0xad0c74c4ae89da7e2344c883056465885112284ad3061dc2787b122528930aa19c4595d2ae2743ea3e50c5454f2e255416715a5294713f5551f2e229c929731965f89f8495870ce70ca48952b65fcd7a7666cb986f12e53ca19591062444bd4726c908a994d0ea264b595b2be50c9789d27e2a43b8a52c60fc538cb2521cc4d94b14255cb108b27e4ecab063a4a4a4d90ad1366784e9510ba22cd513b34c5249da8a1366884e82d8b1a525287d2e25fcaa9211b2594ab96e17e14731cb797f2961dc948a116e4bca187329e34c9a9251b25295d27e55d23)))
(br 143
(br 104
(br 100
(k 7 32 0x13f0cb1421d4a88a7062c499223a8450de1acaa8c58ba306368359461fc459a10cb1543e833857544b795618b5443b87929e2ecd50a31632ac4597e1524f4851531162843b8cb0d21421f4a78791162a49310449c539022dc5bcad424b48508a924628c9298e2649a949)
(br 132
(k 8 31 0x14913158c5b9732461cc9293d2ec3a80c6b18931462e66391711a5d9830952dc245230e25584993f15631c39ade28e31c6b0c71765ccb396f2468780be4689531cbe88514622e4889329e56839a8606d1a446851286214448810c72b4678a90d645811c1b9671521ec3b8c710e5d85591a0bb2ac519164fca18930ab1261dc4494b3549190f54c0d09592aa5f53b12266492a9249cc98cf2625d94b0c628cb990f2461523695714329c2b87323c0d651c569561ec3e8c1b1650c2ad6f18354c878910ee23c2894218e0ad31c4386d484a98a30ee2144490f15266828c933065cca19171560742488f2ce22c15698ac649c3196f01d2a491851a4a4f42a4c70ab19c2c8cd21e2dcbf0a394e56ca79570fa22e668a32ce54c3b8bf34c1232764c4ab14649cb38c714e284ad0f212c2c87d10a224548bb17e43ccb)
(k 7 27 0x564bc94d01d553306334ab49caa97d2de35422c5894b0ca43c438d50f6176164338cd15a284910d548c24c3d8652dc154a30bb04599a3395232c156669a69882dd311e421c489120f215a51c1ccc724612c3b887116262a99431464c94d1594949093d11e1566a90f17612444aa22b22aa54cd397d4d45087b21e28c5887d2e22ecd903c85721c458891b22ac918cb2865443699e0bb2ea1cd515241265bc5ba623354f)))
(br 144
(br 132
(k 8 35 0x2a26849799208b2aca1869262524ad0409924885cd172ee554ab94d2ce5249f943322b78a312e0ab324650bb5e4439971121925285588932c2ac5089110e1cc4491e2344fc9799e0c954d4f0a32e6262678ee15a14a6592a0ad0f21b43a86712666c4b8914ec5194f0ee334989a62e624e4597e14a2a66498a0a1254ac88b1926183246bae62624594927e2e6c18d32dc5fc548458a93246b9b5081284564b6b1a2fed48b3a5e106c8979044a762a55d2e2112314b88d75a5290d49855449d95d342314ba9692e2564aa8d729a15aa483b95251c3246517e10e6598e030952b99851a633c554244771a60c4c298a1462acbf0951562384a9860ab24424c9530a2fc3e8d714ec88244a910e25c2394f10a2fc63053ca33146b8ab0d2134949791b430c7312923465c549021c43c8b70a931cd5)
(br 100
(k 8 24 0x14f0c320c358a728624c8b1432fc2c46d1120ae55ca89b31dc2a4654a4b9809e9d98649c548bf31c2c46916d54c2521ec3aa7631cb996f0d26dca998b1062e619d271621b45f8a92ac408508c58410ee568a393f2b222cc70856841163095215258822d292b2614284811b42dc8933425c50c50d290ad54c8b09753c26ab98756f42ad8b0ad2fc2ad6f0f214e628b715332c2b45089330c54c7708b12651cc735c11e938a88a89275cc2f9873164bcb78a89024fcab08b1dc619221775443395912e314448cb0f25245d849c8919b31a6152916d27e2c54322c1566ba2e2526185098e24e54ca195123d990c706749cd5)
(k 7 27 0x112949550a12ec1762b52930c4a46b9961565f8618f21626284096e1026785895323c2ad170815bc35c55a9216e224951492442522b4a119a30c9398d262244c497902a65d92529a49c9895726a6b8b1284559730ee2443291623c6a5470c61424a9692945e451d49354ac82acb117e20c5b8a50ba19e6283397619e94828c911766a8438f232ca91272a62acc389318a5d49f8a5a6214ac185694619c3a9470a95cc18a509473342ec6517e564c7)))
(br 139
(k 8 31 0xd493d0648a112656c6294327627465965524c30e65544394d1522e60ab2ae32c624d486b12e524c19161566194233caca7a2ae5b89d8ca12230d3f0a91425cc6989d196448324ab50c3129e95a30240848ae20ab4fcbf4242e248a4a13d4245743253d15a2fcab0a4b22be89d13b31c4f53f09d35cb682b53b0c94f5450b193f424328bf1aea694a0554c72a6286a286b8f684854a963553d0f2264b89635e41863245acbb0ee8485cd091cc5ccc70c71e44e850ac62865ccb19021026995513b4952f14928ab48524d927a9a83253d35256cbe96b2ca5bcba8893624eca58832c635ca393f2d22fc4881b2a29224d4658c756428aacae2314569a124a38855889212668b1)
(br 72
(k 6 19 0x171191564c93024c4264b107720464493131314324d515a2ec2125d89917e2ac28ccf27e2862ad3b14e19c498ad192a484fcc9334a90e627435d51)
(br 88
(k 4 10 0x264b78a114a0fa21c2eca5196224a918a364b8951)
(br 99
(br 132
(k 8 19 0x9930a15aa4991056a624a5970931465f8a8a7a12e5447916e132276498a33229f8a293f1534f4c914507d4a443d3125e2fca88d75c42042ed8517e6c8358bb59c5ec175512c65c4d394d25e594928d9246b989e8a995a4fcb38e612a1230e6a88530d6568d72e22ec35cd930c544545492e2156a297327aae8ae85d89e1534f4c90c91d45744f4c926256ca6a5e12630c478cb10e1cc9192529a4bd570439566b89ea8e4ec0ea9ea7e1231dc5193f29c2eccd852a1ea48ab8a914a2aeb78672b4a1)
(k 8 24 0x2924fcaa8cf21e3bac6564a994d28e252a28524289ae62c9186927e2a4bf1514ec398870a13349384a4c9204b9835d3505099730c294d724e16eb987125e3b93b1452763145486125e4fcb692718665c65055887544bf36413a29c05a508a50f2498509aa19c5f8a932430c690a1252359231855a430c712e632c398872b249d3d1530f649d31063041165144c30e251c9a97b07f294918cd129204538668529861d4539462525455924e2ec988cb0e621cad))
(k 7 23 0x3345f8bb1563269389aace26aa997f31a5c5310e2574294ce94937261467a7e325292760bb19a292b193d08349d292e25d58105599a5081965592315a29c499674c45b85d99e2aea98524a53141f4c90b72844c4cd424524668a136420c2ec43a924f45090f1926a8b98618ee53c4c96917e1a43e96d0c35646793f18a64493855a123545b93d15a22495)))))))
(br 146
(br 104
(k 8 25 0x6389d9312d2564468ac95a20c918d356c5495317619a26245c812662a4cb17e2441541611fca9917126658b1a764d8a711624424c5886729212252491ac25f81424194b504999211224c4568a73342ce5544794b2fe624b4ac64bc5395911256d5113b34cab0a99621b22a6588893345fa861690cb54cb11a628c538bf2b22b4a48a9122a784bc4853b26c2fd4913b5657d03989d91619553049c91484ab1022b26384db0e19cb195132419c6c8851271272c2a0ac65f463877116544a499e0bf0ac93115a5595732c398770f253c6999a17eb48b71124ec4794919e3256f06494309b1a49892f24e51c1c8a729234c54c8b0c931c4395a2ce5d85bcc92440690915c5650c229c569925488911a33453cb708f2fc57456d470c25449e8cb065aaea9865ae65ec54c6595949c1cd2329628e988489652964c49e95b18ea48ae96f2929785949315332c24d2f5c42dc659b226249cbf2ad09)
(br 99
(br 108
(k 8 29 0x28e5049395112e52ca490f146142619361644f89d9761020c42e84583e9272aeb087709e252cb845862142498c8a82174a5197164288978f209b2849f1611cc136a98790b227c2893a14ad49ae0a5504849230a2544618cf0d61e45b8851941969384da12b983b854cd70ca408b733435c710ab052ac62149d86513a6b8cd24e424ac8849021ec564b70e228c5d9920a12a243c9a94a2eca39532e632c8f06b86ba765297324e1cc97871049a764bca0ab648c5198a03394a524cb2a42a4bf)
(k 8 30 0x528a90568bb25e43c6b9472ce27c918a3284188508c2164624c30cb1862883909b5c4388bf4242928493d2764d4285310ca1ec3192317e24884ab25a435c4d9a12ca21e658cd2d2212a89232c6144ac9710a12a251c3294b13e4ec91a623c865854ab635ca8a5233c5b849d9902847358c6b8ad55c29213b2948493d03124c559aeab84d90a2bab284d557274c305589b2b60e43193b10a664499aea986b9491522146509b16e3d8a49460a556c548ad2ce5392309d92156c9a95129658ca486310a0ba6195313e48d73093077524bf32448541))
(br 139
(k 7 19 0x16e28627cb19610ee14a2ac4e87335c484c8ab26487103154313a58cb09924489a89093e658485431965c4508628a135c568cf10e604529022de6684d89daa632c6996f2c416244a8204593620c4eccb484939992c6274a9090a925f817640851d271424eca494b13e574d7162b084e95214aa1830d4912e6a4388ca176294658b125e3b8659272242a4bf0ab334d9)
(br 144
(k 8 34 0x22c938584c90ea1266289109f1262a6659622c284893848a125d8af88312653c5194e2a64c4ab99e408a18ac90918a409ae2fc6186283148b08b30c9a9512e25cd610721c43c84d0c62ae4286294e16430c6915352428d6f08524c4683b9532ec29ccb0bb15a4485d8da0c913e6b8cb18a2348119e116142d59bd2e629c5d8cb13e5bca89622fc4c43e8870c5294314cb2fa2125d8ad1122c4538bf0ce548529a647829d732dc5a449c27c67324679592921961d50906593e29444aa214e5b8649760ce16e8484f9926686498619226c938830d21c4618cb30a2dc368a519a16e2eca135c14e50cc910652435c324a7284334b11524585dc439532a4bf0b134cab)
(k 7 26 0x14a14a6b8274c3324a98a392f2ac468d319e28c35cad16350c2445596150435c669962ec364b09494ec2844894e0cd0cd2e29997933a949752826844e88f2c4282245592665d45397d49c5a45e5754c44ec18a98858d31424538b19365545689112651cb895315655d49149574668711292844ccab8a72c44c5410a1252156a49b22925b8245492e2648a093149ca9)))))
(br 108
(k 1 0 0x0)
(br 152
(br 107
(k 5 19 0x212156a38a8a5e508509aa2dca78a9a4e18a388a399607330c5b8f22fa9da4226459d0f2d25649a929)
(br 101
(k 7 21 0x2ac1560d1584b129e9a95314f14a84852858aa629c9d147515270c75c429449c668732c449cbb1532ac53d6f0791360f6548cd51c2a2a3884abe63a4218e19e23cb69452f63352743c10e04f8d2ba9452a625c538a3106214668bf18a31c9b5a51509399e214314a95645646395b31650ca78872124cc699510b1285290be8ab342908bf0c757c8a88799e18e484d1524484c3)
(br 157
(k 6 19 0x18a17629ca9109334698ad0a131c2ecc32b29089916915a13e5b85ba122b6638699764bcd1027cad1a69f8c74a4152a1ac6068a8e2943b8ab2a627c61a422745685da5e334b189909b2c4910d10c72a6adaaa26a4250f)
(k 8 36 0x9b173424a48d319e3145d8c317e50c15214aa1a921471749b27e18a554a89611a633c56a9e49c668c30c71092aaad866a861ec204c50a553c424b709b2a45e4a19aa50824c54a8e334618c52e21c4568689765fa420b734426d491868782ec5b8d534453c950b22fc4e95924e30d1504595115a9082ec5d5492fe5c4d50e65844796328a54c4088715a254b3a122744f8a50bb284314cf19a292618ba8c54546248a89d4fc23c790a95641269089d0f230d3521e1869392219e2926a86a94234c6688498609b242ad98e21e454bf09f0a13446786919a2a49121448c2f65dc2d967142a392710a5593f1152dc628a514327c294b3a1e2a46193205dcbf12ea48ad1562dc6294114e24c6a9272122ce6398d27a334a94a426c23ca114f2862dc918951862a4bd89113a4c8348a929c9484c97e4fcb1))))
(k 8 35 0x43c1361ae938cc8a613247897a7621e539b12c2508a319651c5f893055c50ac262c678b717627c31a4e59c18eb999615910625e64a4e51cd70c724c69a2e10f31d490c713ea2849ca12a4a18658548cb09b2ac519922fc5b8d329224ca19a253d09084a2e9f864ae22c252d35056a121960a38d72aca58c72be3144889f276b9a2e59c32ca50d133c2fcc30d129d272925c42453529ea086b9aa54c4fca29593022940e630c3a9920ab21224ca135c35d411761425485094614a35ca731c284510c72fc284710c953ca18324639422a49393b14f6044fc9914b35cac93e063952a0961192658c283094a2a4349594d415b5846b9b12a6848659923c8549120c235d714a41529389d94519630d291225886b8b08bf50515063a1e4d4a9aa21150c945ca0a9249ca8a6618631c9f89115259523))))))
(br 135
(br 113
(k 1 0 0x0)
(br 105
(k 7 26 0x28a065a5250c4e96259c99899a4a344a2a6a286ae8948cd54c4a44ca3e5644ed392921a28488f14f2ce514a99491062dc5f88f23e2641624bca9a6a4e4a49672cc84884a865282c55326650ccf14922422252a2e22e6b845c8b30c54cd5)
(br 101
(br 99
(k 6 23 0x4985d8a729288a7612666894ab63128f9770f649c4086cae6222598a303da3e27a50a464e445d250e25144f4c09520a7332524a8a5259d31023e9d9b23d93111f284b889ea2e59d09)
(br 104
(k 6 22 0xa184da6e5dcc186f29e1ec49d3b1065bca283da2a192af8a1a2e47c59833d312a2998571452763284cc5493b4c4cd064a3e4c44c4cd48c2c48d)
(br 145
(k 6 22 0x1874eca29ab2da8b86cab25445386ca4a5f44f5291455c42c4a91022ee2ec679792a21764f89528629d310a747c29e9897331656caa9432723644a8b32ba1948f8a728e14a938892223e89a8b1a5266909)
(k 8 31 0x478ba8a296d28493a2e58cac8528e224e4a86196614a49c811272a428a5c4ac87d24a35d4b4a42969489b2fa584ab8812d656ca3937286325511170949865988111256c6ba2216645cb891133426e8892911726c2cc54ac628a61cc319a5544454f1354542953313d49c29a5296328a49d7512750c13e94aa24e53b0a1186514a186519e12935c2288326650cb58c50d223454835d352ae6192726e6c94719a24c5f8ad1123251f027a60cba9792da2b45488127caa9453368b9432ce9b81a493624618c4ad626e9c9652a226e8f9712be292678a1a4a4a509053d332de5e4b59512b66248f91526a2fd4912a4eca18c31494453113d24a51453c9383c85293a27a548732c2665311114cca28988599632665fd4b23e4dd290670ae4cc6498626e585172864e53513b56cb1))))
(br 97
(br 99
(k 7 32 0xd72460a49924a4aca7633c4ec5097611e4c811e52a7a4a44383b0e21acd916e8f85b8fa1b241852d11069d1f142889b531654ca4965020932284a4a2a23e5fcbb95f22a9488fade1b21ea762223586cae21d4679452cc364531492b411691a2e24635d6116d26c4f5270d72a297850a4a4e4166544509db2ca6744f5292469d94d33249cb696b29214c4197b22e57cb896128a4e44d92f24a8484a49a86b1761d4265152c22b4a8a7698967)
(k 8 26 0xbb47cb782c45ba3e09554d2725e2b44d9570b7a7a4bcd74ec2928fa962222cc4d9676645c4a495150c2b2a192f3025a454d514942e69d8b3aa6848336a997d3025c45892f2224ecb322a9c8424a9a7ac5859ac20b74ed450d70a99ae6c8ad17e5c4b388f9624252908f9274a45f9432ae4e4a988748c35c4d450971274479331361ae888599624942457d0d924a58cbe9493365f94545c11e2945b883364a894525259c22e48a4a13629e479421945686c93229e48d1127c17e06d49c92a868b9112924bcbe9652a24cc23d4f09d4a4b7884a8a47cc90b335416e35cb30bf16659cbc9624cc5094512924e55d2321235531))
(br 107
(k 5 20 0xa49292a20c68f849c8f9b25a4a492914e08e5088f44414245881174b289b91228ca19312722b44e8d5)
(br 145
(k 7 29 0x2e2ada3e66cc297b2d652d291b24bcc729a4cc588a5a6a28eb0866aaa2a6489430a9a12689572220a74253911f4f42c46789d2f619a9491108f424638d54c41b262c648a318aae8b113a354a29552b62a48482cc6150947cb0a522449c894a620a2a1251c4388b2f631cb191531e6146ca3e2c49e9a223ea1a7627a27a598bb49c564314365274f517)
(k 8 24 0x11724e57468955095364978a92864ec58867a6a5c49c8b7a7a222275311535442c5450cf2924ed291aa262262514689291aa598d91652a497868aa213a8b89e868a9227a9384bca88baa2a9b8baa4e4241dc7b3066384daaa146344a70d150c15d324b796128a9b9271374446c9933064e5170ba9512ba5cd112c4275331370d9294478912e64e42528a92712929ca295f3244a55126621d350c70b734418e3447b54c9997511a1524989d16218e9aa3e0e631c45cb083d9094f44d88f09f49c499b210931c62929136584569155444249d272344b30a899d1162ccd12da614bd9432d22c4b093329a4548b884a524e49e9aa26e24c9a8a911e47c58a629d9760814a45886733228c9b89d272344345312a232525)))))))
(br 139
(br 140
(br 145
(br 132
(k 7 25 0xbb0ab0c530d4333a1fc448b093a1a2429810be1dc668c70a913e2b4419922dcab8b29472fcb98cb14b2ae56ccf13234c31433cad9452c66049d8cb1324e8bb10a344b30cb1665c44a8510c26c4bc8713026440be489a2334629b229a0af192c499b15211a678bb344d684898618a225911322dcd089d8bb1ec5c4810c32862dcaeaca2cac082ecd13551f)
(br 102
(k 7 24 0x9b9621a12c4888711a28f9330725c4ab0ab36427ea69452cc9288893b1669c8ad06497115a484929472ac9c97e23eac8484ab09f574a38c909f4e44d0b331c0d1515913025c49094724a308890c726e628bf84cc9f152478bf16647c6288518e564b88ad1866588f8bfa8a50cd3)
(k 8 32 0x5f8589430fe438832fa2422445891127613a6595617e59864a66162628b097d1661965593e0bb514d10ab264b98a199e2dc638d50a2a864cc88891302494b68930cb1a224c9f85f9564453718b15d4dc5689916e2746a856aca5353d14326e2443e99e2864185898a1431624fc38977147575452ae444b5a3e28a4dcab88fa8e4455913b1451769b8c558c4e5730931a25983240c4a91a2658569760cb62d3309d2cc5b89f14535432c7749cb882c25bcab18a4dcaca8e28e5d8b30bb4cd212bc0ae8ce9c81d2fe4ecb68610d21c46487517f25428aae8fe12a5d9621e4428651452644f8d095a5f46284a9610bb5143c959192264cc93a2fa27a4589f1b250c6587718b4e57115b2e22ec6592713e4ec888a2b021e4ac8ad145264648b216d585210d91926384c9aa6181865d9470d12b51f2c211147d7f10e27c514cb166204d3)))
(br 153
(k 8 26 0x15e2742764451f2b251cab94b2be5d86897e5fcad84ec9b18a5bc32e5589d13b2ae56cb1126c58b5b321648f9ab19e2cccb05f50c1762ac588bf2bc910d528a19e55855996162a18d909d1aa484678649a22c432c9513e1dc32cc51662dc4c95e1366bc6585d93abf89d84e8915149e9212ba58d5b14728658c20cae8ab4e4ac8fa9389d8b12de3c857a7e16250c5f8a2a3e55cae95919e1325b97f13b32cd30ab13e1fc2ad6f2b65f4428599452fa484c09392b25243992215a8f8cb09f2bc514b70ee1e415e5591e0c25488918a2641665593928e23ccf192668514910288452825749e96626c0d2be92a2dd110c208528a598952645d8ac9393143347709d2b41966e4b391f2ee5949da8a5c4b10d91e42c45149f324908d530c272504a3a8a5dcc6857ab25fc2bc5d8b158c3c85993a19a3e8990af3241666f4ac8992c62fc688c915656c33a8a4888113929226464a220ad3353f0af48537)
(br 157
(br 101
(k 6 13 0x5d42c54314733451caf066962698d498a28693856a122862acbe96d2b2424b78669264f85896628a618c48ab1522b461cb69bd2c48f8af0935bc9c8a1a8e6486493d176504668c51862b4d7)
(br 163
(k 6 19 0x1430b0a6e2ac9b2b647c8485d8f608f4248d0631a22bc3594514314d271323146384d96e2866f49e9452da6a4c0887354668889ae1aeb985f)
(k 8 31 0x3546284d1b22c44a86f1272044c8ad22225c639a919a174644b182659134e2c4470472a458cbd95e06c2e83191260c30cad02ecab1ac2d86f12e3985899a8f81acc315e49864849b0e1929b8c71522b44b8ab0ba4d8558b12c231d730614c32b224d8d18e5149ba7a0ab204b58c909b18c2b6889862dc30cc72c20b1986558cd132324478e6186c186f12124c26d3712e2c2b9afe1591122b44e96118a31c5b93713628250cd51865daca15612647ade18518a648be186186648cd132186274399aa18656837b661864793d12e5cc28a619623b8648811261bc4b8d52c2314595372e64845696f0ee4f82926194518e4dcb7881152b18d51a2264cd85d13e2dc30cad2cc1323246696118a488711121b44092111f444b79ae1622442cc3b9211766b90907730c6a89f1364942c4c52c2698588c914930d39)))
(k 8 28 0x2cc3244e8cf18a2a46694750c910af94d2ce2dc6686f28ea296256c19a30c5986f50d271270a2a4e4254316e524d11274440cf49ca588b2ee2dcb38bb28a30cab2b256d411474842e69c9472b64f46b86ba3eb784c91f13e5c57d06b89d162a195f13651cb693921256c938c52de9f86b815ec595693a4a0a19561566c9493069f8b8ab65bcd09812225044d8bea7249c628ad97d14347c9d58c3642ca6ca864844e56f1431a6a3869ac62869f92558419651ccaa86564b69212b614332d0911135c5b8a1ac655c8f96f27eb58938162a294149cac9491a249449899192a18b30fa24e8496f12258c9f91f2042ac69a5e2ea63834d09354102a194113615a58868aca51c24d3d0d75bc33d2110956d37))))
(br 143
(br 132
(br 145
(k 7 25 0x5b84eaaa5cc50d6d3362ccd596b3521b2c28b6a8e32c5d87b2b6342a593733a34c5089b9910b7a8a554d12ca58c698c32ae5c5791592c65c4ad8bf2a65ecb5957322594b999d30a27eaa94b6244fc9baba145322c49554ec32581)
(k 8 29 0x54a7a13d554cd98d1125fd3b2ea2b4ad8c0ac651c32d451551c45557925e664ab85e4c350cb495902b49d996a98752ee2344892f2e62dc418c91aa116618c70c31dc4ecb317e51d2109e986514908b71520ab4ecb58b717e58cc925e27a23c908549561cc419971962fcbb0c935c244619aa31d910514ab19232c3b9932ec2ed2127a664ab89718e1eca587f12f24c23c6593729658c32caf25e51c32cad2aea98bf3065cc598cf16e6881aa2046c97625cdd8cd18e32c558c90c94f432c650992cc27a559a22c6b98528c32dc485834ec418d728e2fcaba220b32eca28cb0ad4ec5b87730215a2dc5d9a22645f8489862766684899e16e6a8c534c2fc9e8772e64844e8cf15a29288a7e0d117e5ccb197b0ea534a29a632c5b94715232571))
(br 136
(k 8 28 0x53429a998ee61cb485325e524a586a4aaa7a19b04723cc30ae5cc772fa2dc192b789d31430cb31021763a82ecc922458caa9671325d4ad94d2e6315370c91866a8554c331c2ed4702acc913a619471aa31c338752d2224654ec5342cc6ca6641899b2e16635420cc334c30c4ed3d1572ec2945d8670ea3b93718e34c1dccf102224a38b756414b246b18ab30c6388116663433875242292ac8d30ab51ccd13d2924543992126a2ccbb9550c2aa65bc9a95e30c6993310665cac99619a5546997e1862843981222ecd92aa5253b1425595b0ee2dc648d517e0ab30c9935c0d4976a493d2b251c4c8792e648c698c0aaa9d95b1661643393f2ae52cd1)
(br 144
(k 7 17 0x5d850d3b22cac8204cb1064ccc915330c0e6618ee0626a86453b5cc32c6b92a1966385085da925a4b30a9a76698334a98b715a9d8d71943346b97e0bf336558b319631c468cf16251c6a8c92aa688d48c515a1566687932e2fcb98b31064fca9)
(br 88
(k 1 0 0x0)
(br 105
(k 4 15 0x31652cd585312a234ab1961dc5f8b327a1ec5d93b)
(k 8 28 0x2665289909ea8a4eca10a533c3a94708f26608f11635455a9252cb88bf13a6197b1066484e8d5077284d709d31c30c9315a13b292618c517e2843a8bb2cc1492a66c8644c928a1a48f244bd96514917e3989d8c22923249eae21332449d26e35456a861b227aa59432ea1e4448af32c2e2618cb1923881cc4f4c352427a6b996bc89985d8a106210c5b89d27e1669d94317e51cd910e24c324cb0e25cc568612a427616622d632f6634449791ae51cd91966680cb35c639b128e54c648b32848a9353026c8cd2e2264b98ad204116c88ad96627430c5157119a3896b2962044f53b17128ae094708132c244618c518e5d97911291832d715a411e32c979252b255c6693d0ab1961ac669ab4cc3b95e2b44088d0fe196678ba86721c5a4659592fe594cc8ad0ce55c4689127a60c67b0e2645b95b0a295322a1dcab87d0ea334af19e214408a112e2344c9691966c8791474fc334b313352cd1))))))
(br 105
(k 4 10 0xcb159444929091114e4345431ae35440921)
(br 146
(br 145
(k 6 27 0x2ac9dae69c98b14254ccb8c931a60c4095729651c9a93d1766c94311e2b26582fccd27a2ec9f9614dc565790c35c4ad8d1)
(k 8 25 0x13b27a1429c80e24595614127a458530d72ed4306520c448b736462d6f14131c1426c94113a2b4810d951c2766c9472de2dc629632c43b8a909b2926886c97e2969b81429b9765bc63877152344bc835cbb2ac4194b2e62fd211431922b4908c73341432c6558b79ae31cad852976204162558c518eb083344e93d2443c8811944e4b717d2fc3b9b22a4689660d954c5689b2fa6786c8588a19922ccb493527215e6ca4e5bca49712ca4f461d610a0961364908af11a2b4d70b134424e6c89395e564ba86cade2aead9560a535d8114124c35cb08c530c1b26b861d5b3243a89f31a2bc4dc49a8e50451d3d2aa2b4688a094727a364b118728e9c82bcab186b2a76055a82152285391a952452d6117e0a2619b21840d94e4b0a76589711764e82869396148430c589b25242bcd10fa604b793733ccb))
(br 158
(br 101
(k 8 29 0x648b3849cb1145324289731331c448d712bc4b8919161335c5590ae9b29b8ac8f231d39127184ad96d12715ea094b17f0e228464a7606ca6652cc3942a4856527166554498a499e3249a923296688325452c25049a95b14a30c3458729628e9d85511631c9b0b10b12465799910e6c452893a8252c2c53b09c9426489c8c24e8504b79372a652c458bb2d2524b89b2345ab0a49372a61e4ad94226ea097135628262c498bb0f252cd59712a64e5433326b845831d2315e59cb089b2a6192998c38af2c2564b38734dc598b7afe0aaaaa761766ba2213e1764ed6118e5645143254b4dc2ecaca823444e4cf1c5282a9826d3944509)
(br 97
(k 7 29 0x1611450598bf48c93848a666355908f17c50c513525fc5b9b20be3d859a220d4ab24f98d2aa9d832491ab25555b15a1065d8938c22861ecc58b33565ccb695b2765883253326c2724d4d92226b89d9430f24fc50d271ae50888a965a4564938ad162a086385bac2614e29993522c2aa87f18a2c24789328a4e4a58cf2de54d091331412766c96122235d49)
(k 8 32 0xa195631d23019e9c9666ca8a166588d10d921c2b615e599473643b8851a25f94b2ae5b42cd3b2120a13649d8478a660c3654313b1a25997105995e4dd330999b2424ab9062864cc611452c41929988b35656c6a8a50ea15e50d272ae5f97613b18a23c639b935633c6a9792ee5b4ad9654dc939671622c2a18971065c45f9572e64d4559361093456913909d94217e56c9d1165d8ad1a251cb89612125cd4901371aa4cd8d1a259a761acb497f2ae156a18c6a5e1dcaf88317e52cd49352ecb89475040499361acbb1664bcbf8af2e659caea7616699a2214125e6a4c49655748a96924e514b08ad0a5296a48d513a2dcd7)))
(br 101
(k 8 21 0x14715d5244e94d2aa5945241dc364b1166579750b1184c4881276a285954534428ea28a556415ea28bf1265cc568d15045655b0c944416d324af54c2eea2a9614922a9d851515045a426acbbb0e242bd890ab2648a28af3444ed4b0ada2a444ab149504bc96527233c9993609f14129ab69550b2a39350ce1ccbb93b1335fc51d211414549c827c919a2a28458672b4cd090864a8e5296f26a274a28bb9414e456cb32ca2b42bd150ba93913a6c8b32a6484654af2ac64c5da22192399ae0648ae5d94b1121ec4994d2821d4324a09b22a6aa9491562b427c6c9772aa678bb953246bf8a09ae4e509)
(br 165
(k 5 15 0x88849a124d9891665246c97919e5946b95b2864e4bb)
(br 145
(k 7 22 0xcf06b0ad8ae1dc6796327267c6ecaf42456cbc94a212a19765cc514cd0bb2fc5549c9454544245f94d31424219a9c86727e6644e9565e53313959416227c488b716129450cab5146693b3644e44e5091a215a9089ca222de9d8a2830a8899a9caca19a8a96619a4ed35)
(br 169
(k 6 28 0x588d92420244c95243249d149314c684d9625ec59a76294ae96b2b2664549611b2424a09792ec455651335342ad3f05885917e2b4aa9412ba2a5634e467947)
(k 8 35 0x2229d9211162a4589651a24246c85ed3b64c35828e8486b26a2b53b10926c192a4a2a1ae6c884af6594678b150c0d52449b11a2544e8ad1562c4a696115233cac84f94151cbc96f2ca364630499492f24d89f2b2244b08ab19e364848e611627c4086315233cb78910d74446c8b10e64d4a504f9091a21fc9a8892de294bc8cf2ca365631dc5f8ac8628d91162743ca9219c3a89fa9a22a2c8a9132584ae888a122b41369da4235c9a9660d10a189d0e6704a08a915a22449a7631452a92122c496f149594ca88d13b364bc94d11135cb095906c88f0fa35c568b12ba8aa6a27651c4687711e908bf13b2cc679764fc6695e055a82b186517e2b4548912429c85795b1490d14cc0ad4cc732821a2ac89d11610c4cc931aa3b9472c21b2ad8ada121266b849b26276a184254919e478bf068a66598579623022ba2a4329b29c97618735caa89f1aa31ccb99522a4e4668ad133344648b108d2bc6789b2ad45))))))))))
(br 143
(br 113
(br 132
(br 93
(k 7 21 0x1a2276549231121864e89195a4a44eca124a2965b84e8a14f413a2448723430e2544105669c9e96329216ebb82498154cdb98b1062bc6196b14218cab12331c0f69d94b0fe087245431491dc364ab0ad30cd78832522dca5)
(k 8 29 0x9fad6186a59310de16e294508d1116a387510e2bc59861aa614a658418872ac4fcb5aee083274cf0a894f4c52314719e31c5ba6e0d52dccd89713a21cc7863a8e344bb8cf08348c9b9530952cc338cb16432c619492a2484528654ec55465a8619e59c9d9770a15546a8ab0c321c519370af2a45acbf03eae236450a4614aa385792328e4ecb88d5344911532764fc4e93d0be1964eca511e1cc48caf08124c1b9550ce25c4696712331c488639325c4598658abb4e4c4379771422a291891a7e10eb3986095264a58af276a389196e08754c4787910a28c2793f116234a394f15e31c59873246688a984c55327a6593f14b51c32c4b33cad0870ee25c518b318e19c2b49317e1ec2fcb71632ac9d85590217ea384099e27a4685591228e6c85b8cf24652c558a119650c9d9212a40f62ad6329648c9d8cb19eae8419aa59529))
(br 97
(k 8 30 0x5cc998c79351535dd912860911dd3b1260dd97620c3d9ab13a4ec3f895644a18de2ac21c18b0e52c13263cbe96710a366508eeb281893b69c21c2c6509312ec598508831662643f951554488ba10665832ca18de55cad0aaaa64ec5694329661c571332fa69ce59b72ea63c3a86d30e20c9d8b8a962d69e9a92ca26a54ca5aaa254ae85453113cbf8b32864fd230e599b22c5993f3064ec61d8f2a659c33d632d6a78918a5ade66c9a9850fa1ec2e8930252944d4989212a221cbb31c1bc5253b15e4d41d48b1962ca558a52fe2749705d942176989350791321dc4a8d61766c84b8f6306c78284bb5dc4fcb12425b824c5b8692b4b1887079274294751b2276b38b88c62cc244bb0ab25c3b8b18bb3542455508b13a23cb189330225c908bb31d59)
(k 8 32 0xc73160f22b94710658c1d89125e2c428867152274544b30de14a498b19561f44c92127e0a92ec16c9185d8ee07b1dc4385d29e51c23ac61763482395625c339221569f8cb031484bf2660a312e2ac31c431124cc9088f2b4d788d0f63645884d4659211462b46390e2845588f2ec32c930ee19c4e93f0c72a44c4b33062643ea7609d2ecd51512c621cd117b0d52eca98b31424cca593b07512668aaa2c64bc2cd6b1462ac54947126678a985da762629196b0cb2ac4c8771662a22ec54a5e234246368631664d44c9b22a26a93f04f0874c44c8ad3442ac9d88315a2649ba660bf14715a6590e4bd4f08b1662624892629e1565484b09e5a4db9a312a262689672e64bc9f96b11a162498370bf25c22c548bb15a254469963642ecd526e1dc99aae045ac6488971122346a8439524cc4a8670912ac4189d33c344658cf60caf015a688d63543b8a50b29894b17660cb7)))
(br 145
(br 104
(br 93
(k 8 29 0x1350ca204cc97d1aa4544245599d2fe56ca594328e55ca69350e62049788d19e488872f25c4a985e55112f54ca38b733a212ac857943122db88b0af4dca595b1094ec5998f07d0d29a93d5141d42ac9e8a3112648a90e621c6795315a5c49a88d1022c52509788512663c5b8b314622d5d109254568b110e4ec4788d102354d0a3231c232286848a9aa2a29250ab4ec2345b8a999228a588b319e9b86ca7a24a5c48c9021095648c9aa232639151045143991530a5549288f166354a98da26615657831ade4dc638579aa0692ac6d0a12dc12cb10b14d53113b0af42511)
(br 132
(k 7 24 0x4b15a15ad086f11a1ac6dcb317e15a5789b8ea15e6a86a8b34ec324438950ea3d8d91121665b85c4a397e1d433c7d14e2045c4b30b328eb18b714231c494cd0912a4166b893f11a284aaa9a122a98488678ce55c2397727631c5b83a94e2fc29c871421224087b06791621c7d3241d48914509314e928911455e4d095a2768885685bb4219c6a9c9142494aa9b531a544bba62558a18ab12a19250c514a72b49d8c732c262668951221dcd3)
(k 8 31 0x151514408d926e31c3d9532f25c445a8e31251d3107528a69854cb153c2ac9888c95e9d824a554cd2ac989351525c5590d31642321d49ea7e4c49a8cb0b223c368811422544287718e1e44686910e5c4bc8a92b424c3a99e15e59855946145554c6859a625fc579151125c41a4cf0cf19a8c84391930e51c4797111233c988b30eeb187b0b34ec1a4d329e488aa8a31474c4d51450b11652aaa29950fa33d5113f53c08f464a33464fc5087511228a589ab2d64ec58cd525eae8ac8aaa8a3b89b9353365bc4bd7b35a68ccc96b30a3557914354c514559532b21b40c8791525ad7132419aa69531374f4aa8669a64c4b887316628d11)))
(br 99
(br 152
(k 5 12 0x84aaa2ae142a8ae621c4453d19a2fc67aa619c8c8ad)
(k 8 27 0x20c20c9f9326197b0831921a44985f93230c208558e230a8a86d0c9494cd0c31e44fd710b9895444671512524ec53a6a132294810518479261fc16cb70a66486499a0ee9a8a794e07930c83284186336528a729e26aad99219ca58950c0942ae8b9a761b240a8a2a227453814661a7e648670da254b88c51028c85099606509e4bcb6986264b30550b194b26ea892f27a54cd90ce1d43e88aab25b4a28a71021869d9471962fd5504caa22844a9353422cc6595a30a4d4514a8a7a5649d8812ea3142946517e2b48c9761462849e9552f2464658bb2e2548519290f64dcc087715a1cc2ac991514bc2aca115b252a795515114e9d89f864a6e4ec3b95513b53d1118b27627eb595b25e618438555712aca994f12f2b46195b27666cd0a8a13219e4192f0a12b45496615a658a892913a254cb94715a31434294b025c4888bf2ec5c4a28cb2baa686a8a895d0da1ecb28bb3246c945342604658a946509))
(k 8 25 0x1222ac61c10929ea98bf2524ec698cb0ce528a99aa2ad771091425b89f99a598848ab1063345b9920a72cc950988548993425bc98975424bf83d9091163546595b1562dd632ca2b24a55d29a4545ed4527a5993b1929b84189155c14a5d8bf1422a2668a92fe15eb885d99612255c22cbf4c4254b70a2aa2204ab8a110e4ecbc97f2b22dc4a8cd264254a99061026485995a14e152156ab95e1929f8730af21cd08610f22646c85d93d2843a86495a14aa88549020a33244699a94a6a0c94246c8bf51c1525795716e5446a8ad1a6204a59470c5166235094641192dc9a8912cc58ca99b25545555708e0b316e464b896255c9994b2b220d310ac8ea2b4870d92ec4ec5ba12324c3017652aa65f57718624c338cf1560ca4c49d8a122a33c99a6e2dc668831aa61d11)))
(br 105
(k 8 27 0x2cc2ccab0fa33422c28c812e258c225291765882048935c2c51115e3162c495062a1228632c811712c44a9330448b12b45daa6122478bf16658c2acd72944a4484b12dc2422ec448d72c6559092922bc3b89518a8c8554b15bc14e848b7252a284893a1665644a96f1562dc6b88f28a52494a6a1592921e4579792524645b91111a2cd2135414e3145296614f274358890fe56cae8bf18a294a99ae3546689328e424990bb05da76558b128652c4088f0ab54c46855825d7f2c62dca383f932464ad1451dc3e8a30b70ea45879053aca4788517923411a5154719c51d2f1120ab11e4c92110a262588895540e65b8b213229c2e88d0ea5448c9226685b8989223d82449793b11e24cb186f0ce17c6585716654cab85992e1f45b84786b06129cb187d262204cd0912242dcaf2ac2dc7b424d10690d70b8962a98d52222dc94a42594c3)
(br 101
(br 157
(k 8 27 0x4dc53816233a424c43e8cd29e464294ad2aa0a5484c92ca4981baa60bb24cd11332a6579270a511c1a4464b112629452d53252438338998933246892e2c650c498ea1624d4aa8ad26254c8494f2323444789d2541292324c4479154f4328a715a344bb2cc1b29e94f08e4dc5698e0932946389d0c7364578a58a111a5991935c0a492a6b8930d2509692622c44092109e9ae1d4a4929194ac8891311b2524a89a21628c815e939a224c5396712e18c568d70ce2144e8a5324464649212623444495227a2a6569192ca3244486715215324d21424ab0a10ea564c59452621b29490922215a588a7992464c3)
(br 153
(k 6 16 0x29e0ab0d66894f13a23cc90ad4c415a599860ad2cd8f0a88672326c91119241861963334344930832042b4524c929419ea98832ee2043f88f17e262378bb8ce29cbb)
(k 8 26 0x318319210e623cb788b1214a45999a5c45d8909921666b8524d11aeb2890a9e2ca849450424c90892ad210558ea164a4821cab2b42bd452ea1f42b4cd17e2345d94f3442925596624a205710931e424c6c8ab2c45b42ecb34a41b25990927466c25c9317e4dc8b0a50929a222ca7935292648af0de2c45d952a98116aba425b44e9452c661c255492ee1948c8a484f4d954cb308b2ee4242aca11b24f48ca4e61859549058a6e2045592913a514529630fa15a54a4e15349d912e25449e8aca6a1a259841a9e2326199e1922a64a54713a424485270d158cb386c98e50c2124386899a4c446483040a12908950c7294334431632a44249d16328e60c6708c98e594a1931292424d72ac2c63444687b0a11026b9561f45d8b12cca789091115a2c4485090652cc9891915321c49d4f06712e53c9e88d12a51c558b328629c589a227a4dc90b066784841c942174ab9192b2444588870ea252648cf30d4b)))
(br 97
(br 99
(k 7 19 0x27a24c8a9510fa1c44e9650d62ec60d1908f14f0bc438790f61f4208bb07d464c9049a223b82852927a3a83b850976464598ab0e22343247548435d310c9424192a885449a91524a5142e9b25945d89d2326b93119460c04a64a2a464ad)
(br 100
(k 5 15 0x2d6a7a5262c29e2486b11e2ec499151229d9552e6174cc8ad8ab0d224c5d87f1ae5c4b594b252a9919)
(br 89
(k 8 26 0x27653c4f448498a9e5bca28ab13d424ad8bf2920b150c4992f2b2544a281b32e61cb39a72de524ad0974444854b55428aaa875252354498ee13b2de59d55302544ae8b71624a4c6845232b28488735c41b20d90e5590a9aca4984594a4bc3793b50c1228c96f14a52c6a953524545352421428a9310d61fc889ae0889162dc3586f34e2a63987f29624c6a96504c93a8c9ae4c43650915a1dcb38b12421885649d9b22bc3c9310ee2dcb395111e464b88d52422e8424284d91226b94b13f59424c7726244449d53094a7658827658a7e4249a95a27e4d48329eb18558732624443652732e2d62ad63127276bb8aaa420a1484ad0ad2dc106a2a3235533)
(k 7 27 0xa78a9a762422c62ec5f85da22554d913b2c4389792d226a3c9310b19221f42891126224c524bb27e1224e8b128458c5653b1d42ec41b161566b8ad0a4a42a192a0bb524a1a8a2762845f9aa15a22c99a960c550c69cb131a2fd2923218a2841dc5687f2e21e46b9a72964a92942450c3653b2224c965))))
(br 93
(br 157
(br 104
(k 8 26 0xa724e51cc396316311cb29691b22245095631c3b8a90a910c5684399223458849cd51422b4179372a62a62f8538f623c2ac530871dc10e558de2ce9995e127254468a114e08c3996e16349ca30af11e31c558b724c08e5588715a284ad98f2e622c28cc915e50c4685dd530d50d2a191e18f2ac329a13265cc9796f0ab1424097d15e4446494e1aa2843498e2ca2926a9750fa31c428a12a62b44688f15e3983d864a6e498408a306924c578ad24e29c2c66a90e1cc7706b11e5244689309e1dc6f0318a7355670558fa4842998b2ce2bc3996e848b3)
(k 8 26 0x1aa849472d250c999250328ae9292a44c4810c9284a4a122bc588670c5185204a5057922325cd0548a50e629c888a116e62aea14a0f624c538b708e64916908204a511a594398a125e2c4b31733641426c92909119449d210fa4c535028cc93561b4ba8af18a18a549290d52cd210b3364b286a8549922046ca92d485b52119211c6c832aa25942cca70e6444988a122a638a48d92522dc6a89d2ca6b8549350a3484a18ab1ae4446c90e0a1574b38912ca5a44bc2745299244484a9215e94884a4e2a662862a620a7364d72863540f66c8912ca598939629e8424524239522ac46a42274534b12ca1cc2a498951222638d91ae2cd19064aa621c9790926628c54854ca135c4e89092a594468d51b22c4890a90c72acad))
(k 7 18 0x6495608349ca9820c95152678a9aae29c284b705499e3b95e1564082bc911aa598156579523645994a1a21a298b1e26e1b22dc539112ca5acaeaee1b2325495445249d0aa9212acb782bd9b2dd350ab86f15698965162224649a731e4d4548b724c2e66c8499a22045895d1bb54c538912962752f))
(k 7 21 0xd115b58c444ab2fe678972ca4642acb28b12225dc3b91929e6688c98a24e5f86f0cd19e498468451192c4ad029cab18a9893216b554af16331a978b5859c9154d7113115a2bc9b9271424446285fac64ec2b4cd294152aa85495a1ec2a8790ce5c49389d2dc20cd5)))))))
(br 132
(br 146
(k 6 20 0x13b30cad15229c4e420996554204ab28e12222cb08931865f88d161224698b313915f4c4bb05690251c9c88d296145810bb1562fcaa8c2262184b71471766c8a394f2ae32c638b726e4fcd1)
(k 8 35 0x3164dc27265aee2724842386314e2744288d13224c4895e1cc2d8ab8cb30c3d8659371575c48b14336430cb895515e19c2ac5fac2a289097f2ca564ae95528a36432caf53c15abda761862bcd50ee13e5b8d30cb34453c578a113e54c9d8b7186344b3179142554a298e26e14a658d928a354698b31a22ee6389ca765fca7ab627214ea297620c31c528af13e2dd4706193e2445485f15721cbd95513262c5994f52c15ea89212ea674a194529663c5545692138a664d699d2da5d4a987555c554cb04b27cd48aa976272d08275575c428aaba522aebc8102345575449c8af0aa26e3a85d07727c4e8bb2e2c6856d552be9d82653b10a34c5f94b13e3445685397628457a8e18f2f252c4b2a6a7a6218e1b25f861a862e6c59472964ed3f))
(br 97
(k 8 26 0x4caa221d3d0912aa2bd3126a2aaa28af9512ca4d4bf95d33e2b49db6e16e4ec5694f176998a78cb65c0ce989732fec38638872e25d44199704890e988b70f62eccc9336344ec48a4216d53ca2a7e2ee61ca296d2fe12d9b0b10f25c5190afaee555431451514c4338c70ca24a9d94338a9c84c4572d6262b794b2ca20ccd8459790fe564a98ee32e9985c5311424844e8a556c5458d2522622846c97604d4c4a895b2aa4ccad1554ec3646643baaa56535094ae263415a9890e0c2d1a9e19f5157f16b3565dcc297f33e56450d3b4e416255a7e17629e4887104b4c4bc8135311dca99992b236454c9d4942de4e4aaa62638a294f0a120c578bb12a4fc4c4ad2dc2c45fd7146557)
(br 87
(k 8 37 0x9b8a785955d27a2b4a392926a0ae358472724cc2b5573164f88f0ee2ae9d99620c2765888b11a2a51917f5ec19c990b15ac488aa9a61965383448ca7622cb309b966498ab8499162b44197e19615514a4ec9f0d64e4548912d624d37232274538bf5644e45f9aa0dd883272a38a74f4479572ec4dc5f88910a22c9f92f1aa4646989b8ea20c5d88f2e254cab15528a1969d8bb26a4e45592f24255c87068a8e27c4989d0e22b4ac97b1064fc9c89117e2ec59a4a2be12f4f4bb2ae4949f8772422b49b96e14e2445cc5152f2ec4598b15a4e4a782ec87106634909332aa34627c3b8a92e60ac2baae69c3782295619ccb05b8ee6a84f86b276598af8cb08755c5d97e1552fc658a995a2cc5ba6e0c62c42fc8b2ae24c358991aa27c5b93b51d31)
(k 8 30 0x2ae17e4388513e4cc9e8b30bb34455d3b18d284336ab99d1262fc6593908b13e2ec638811321d431ca133624c5592f16620c32cbf077245310afa72244cd88d2869d81262fd31062234c08b155c998bb2b24d44c55f272244ad0d5ae213a6c9b931a24c9da7a528a28ab90e5c456afe17e514b98851664ed1904f422ca195b32ea999627a5085dab23649d85d93a176ba94a2342e2ab9392f24ccde99913e574aca4a2761969882f11e264d32aa3446a97f054a625f91951c14a988a29322762f9570f6234498a91562c43997f2aa3542944997e3453727e0294ad2ea2c4dc8670c26f4b9921266b8a6250c235472a64fc32d451313564fc4c93b1f429cd92fe266698b32aa14e6885297e3554f1451425b965)))))))))))
(br 107
(k 1 0 0x0)
(br 136
(k 1 0 0x0)
(br 135
(k 1 0 0x0)
(br 147
(k 1 0 0x0)
(br 138
(k 1 0 0x0)
(br 102
(k 1 0 0x0)
(br 113
(br 129
(br 103
(br 87
(br 143
(k 8 26 0xa88cb24a5dcae8c710a18a4d49d1a222c2a4c196d3025d48d81269796b24a534915043c94918a5745449d11632c9593553c8c82a232c5ad6d26a5354130e52c978a0a4a4cc6389790aa7a422664941bccb08722c3e8d12824fd310911334c44c54715657c958c52325a4ac9460c8a425b4a493f2624f55111b2245c848a4a34450824c970ba12ca99592624f4b9925296624354852be36ccf88b2662aca912b14946c9993127abd84ac549aa494c505492e12e3788732c46cc74242341bc8492f5451d)
(k 8 26 0x1250ee29c6294926658c9e8d32a224a988988fe236a295926a2b254d130d526229d6723208d494a313928a50418c6456b15a29c598d14acae8989b612c34484a7a22ca48689334642824e4cb4d412e534a59312a417f354a6a56629852f2584459a714636c50499a3258c8e8852a24e4ae9354844d43544e8539415149a8852924642a4b32421a68e88498a32d2b2a226aae96319d4e468a36a38998a894131e12ca293f2425dd1b0a11090872428d8b334c568699455b434d2509752c23684abe1215acc518332e9c97f0b329d2b044d6b0965441f8d127e69d6724a559350ad2666d82851b5242853d08510928a8d92108d5b46d8ab18a15aa8a3a2569880a606c970fe306b395f2365bc4d4872ee9584ba4a5244253113129c9e84b8a74cccb53c0d35acaf98b30e31c65a2624a428a2951174544d109652c29e31d254844951d1351a2568b393d4cc4ac5194e069a8e958c714e8d83b8d12ad2f))
(br 105
(k 8 28 0x9e8a38d51561bd132ba5144a8bd13a08712e898f65241225146287d2a4a38b32ba5244e99114e14746d09106604b90b90f6b08478f21593554309d0309222d29295d106274b9145584378548a225427c5c97a4286a8bf18a604479020bd0ce8993f2c6564a288b10625c538ab13e42c6a94927aa889291746451c558b94d40b318a9592f2f250ca88bf3544e89510627ca286f23229c9a93911e9084882452506f4848f18a2e484a6211e0de8da3a0fa2e4b1)
(br 99
(k 7 26 0xad0a90d61226d96d09113a8f9672c22665094525e5741ac9797a5ed1324229c8c86d89295a29c8ca3a24a2666dab62262829c8a8a5e2d8ada2e25e4844851742c45c45d1d0d14bc85919091494538f614d27a4ccaf95116b47c4391d2b4b089ca2631409147d5f2621fc629392b629c89a4a848b489d296135494670c24242a95d28a5c828e47ca2aa25b49a8b944c628750f62b4688b329228e8491d10948492892abe212ab8a722e4651b)
(br 81
(k 8 27 0x97851d5130e28a9988b4746a98d2444bc7326a11d2452b1316048591b1525a4ba92504b925475392825741f407b4e41eca92da4ac4b9622f4648ad51c5f84ea3e15621d4110a15c2a25e8b110e4645f922282514998be12268821d1f49425cb58e689810e92892ad65b4a295d28248a4208d11942c6d885244458cb24a5749c91b26a538a19190c94955709115a2049582b464945272494959211c4cfaae28423e25c9f1924849588515a0572fc910f65485484895a27c8e8db11656ca994b2664ac5591a18a2f86590e1122a256a8e27218a8d8732cc494a70ab2ae3f849439a3e5346a91b14e1f45f8b342d09)
(br 132
(k 8 29 0x2963389717e27d2b27e242928a10194b29aa234428893125c92514e1f4b38a12441264489f22659c508a724a5e4ad2a22824795912b2cc12eaf9452a251d3305fa824ccbd9452be44d4d14145c5053d08f9472ce29cad1b612cc885d2ca54c4b89e9332a2a79572264fc9589f0ad2e5310b32424949995127a25cab047d3d22e3491b2f24cc214ad242284308a0912544399961562cc2e95f28e2565f93f4e432c0d26587f27c8d83912524c4e5512ce4fca38929aa484c506253132c508612f624c4089d0fe1b49085095a21c4889ca3623e2455115f236a3856a7e2564cc8b931514c9)
(k 8 27 0x1662b224210e4593353cb395f089464469aa4fc2e87d14e6248584ccd545c5e48527a27a9793504713a568184d512227c4489d10a5f4b296d2c64fc9a91927a4bc3ea3e14316916947c8b95a5fc9a92b1661f46295953cc08236448c553c30aaa15a29e4f92b27e694d549424a4cca39cd0aa42c8f981162654a08a72443084293a4ac3e9451b6314ba9194c46583c8c3a9e12e8d89323e4fc4284d45f8ce478d51672724383394510a57c32cc951c35458ccb25e4f88b84cd312822853928eba8979722f60e69995a23e4bc184872324d49594d1aa46c3585cb2e2cabb84ba6651cb384099622e6488d8fa13ebc83c8a7ac625c9f865a36588258b114723c4f8931aa62ad289818428a388fa6245dd4d0a091e4888516b4c51327a55c47cad286484859191aa22d51))))))
(br 139
(br 99
(br 76
(k 8 28 0x2722262720f29e92510298952272268cb04895227ca38d134c2f55d05992258cad979136528b9048a8a858508ea26251cb08b92662042e55d2b62b49d0a2a82284569252728d80a5245375155f04f4d30fe9c91b2f28e8528409365d48d92523a2e45098a2f647459841859a3a6985298a2844f90b2c26c85f85344387f11a56cb289b4f45c95d2d2524cb96353c8997f0cb17b4e48d85c98a14e50891163216a0a6e16b4c45f88d172204ae96931e5fcb196134c4f48f0c55bc28462a6613d272aa8a12d662c478c557c14715a9e96317254d311313144694921657c99aae10219656a3e1722851d4244c519)
(k 8 34 0x262294514529211b247909069aae574b493324a1369c91d23e44caf84b8bb102629190e22fc418628a509cb2220ca296b28e0fc33a7a29c595411020e46c9530c214ab4827d092ec3995209b2a52105494a1f426cbb0ea1cc8d0bf21ccb08358c424d109f17b07928454a725b44256913919c2a48d216484ad0a509093e548d11424249307d125294408d91424e8699390fa20c499533125344d8a10d92fc5d8478a72125481c55f2b43088d2444e4af941091514548bf11e2ec8ea36236494b90a294a5045388d13623c4f52508519c8e9692ba13d4e49115f2d25689293958c4e51b16124a5c85298a0c234c4f8309522b41f4c50f2908899b25e826cbc88493a5684d8ea184ae82f5452b62cc3a94d2125e492a364842624289717e57c3891f28a4dc57d1b28e4250b0a53641d56d13b464c9))
(br 108
(k 8 24 0xcb24a4e4a38c91a258c5e8c50cb4cc4c85084f9622ac3889916624a2649112612232cd10929763f8429922f42f45d8b123c50d6d18a8e82a4bd0a932c2b68e96614a558529632ec284c52363d829d330714e4c09612822c69d93f242ac86483c8a51925888f18a51423a4797a344b08fa19629d3709fa8632d1f09e9a6514d091f0c8a72a19712da162659590e64842c4c918a5f8264ab0cb2c43d9470bf2ec528a11261966885897a1426485098a21513062a6e2fc4789311a264ab8830bb5048e838a6644c3989d2c651c9f8911664ed09)
(br 105
(k 8 31 0xab8f69c94515217c494d512546417262a6214f24a6aa4227a4c4908afa7263cbf9571aa6585144f49c8488852ea38a62132449692f43a86597624a5984c88927a534ba9812821bcae9452c251c97a7612226465a3a0a51312a4cb2762cc369623142649d14748447481131272485090911135f444890919204d513924c9f0850bb16213259a721b4688a91311562c4a38612e44944c93a13e15665a121624752129c17a32c4593216b4c44f8612b24bc32d3d13d20455579072224a91572126286594e5844c497966126588548911b41269d9452c2bf82444589f4e4ba95d2fe1168993a2c68c89e80b124484a724c84e4992945985d0fe2345e9590da9889f102554bf91916413a898ea0a520c2c87510e2357112546c5d8424589751815144f979196204b09328e89284893a6a84c45888b236a288114a2ec2a861152424b9131484bf)
(br 84
(br 95
(k 7 22 0x8b0ab0835acaf97b2769c97f16209d92218442d252948c91f2fa2262d69ca620ab4e48b23c16b4e531226644a0ac62864088995a1390ab2162956b32a989410722344c4813025c50908491e11e899763246c55909913e2ec448bd11a1f42ae4189f2946485d96226240845ad2658648cb0fa4945e8b14845e45292546c174b9)
(k 8 28 0x2b4a294e2049090914246c5895f23e44c478770993142124c4558b114532456464a722349f040a624184f8c51563b822c9f23c568628b123e23c468bd2ea2125598710633828e4f92f09b93e648ab28a23c9b0d22b5211755a42d84f8408611090ee26cab3245688f1322349723665829cbd1fc3244d89921c2ac18a4849d88126c9f3543246588d096354439091cc2b48d9452e40965e9222821aa92933102484988ac9561aa62840a5e2c4354c915f32c2d91b15a20cbb09c89728261c26262a1212cb79251455a44dc7725e09613e41a66162478731766591b13216c4887f10e2aca504b9922e4b3))
(k 8 28 0xd522613927c9b2424ec9884fc4f8c927251c9e9310632b50917a19652865a3a5644f48fa4a24a9da8636a4845293d2ba2c48d0ee1aa13e4d91e09b32c4749f2424c54509b2123545e8ab2ae2e43f8693144846a8ad5b42c44f91d1874c51911328a2944f84ba122b49d0c91aa24a3f88d18a9789293b46c50c5e96d08534426cc90cb4644e94e1aa1212624f44e9392caa1a121b448461226109474aeabe1543552525e0fe21c8f12f514355191091924bca995716244caf91932c50c52a36314bf)))))
(br 99
(br 143
(br 151
(k 7 27 0x316a896915a53d132bea094927a214929630e6282a58bb23a2964749f1422a224a8e9b2226474cb16b1ec2445d8c915e24cd10309525c8478cb4842d63243e98b08720c5faa232c2d86b176504d296d24a2429aa6209627c439792422e50b)
(k 8 41 0x216848afa9e58ca493d12150468817e848a51326d97510a58c2150b4c428e4f89326a4cca589295f18a184b794b1426d884aea5b4ac885176212b495d5342124faa23640bd42c54a4a13727a859331765050928e36c13a4caa2464b694f2444d4ab95128e5b436cc52ba36513051cdb32aa095f02bc9931e5e4e29692e660cdd97f3625c4ce8db424c4975296534d39912d65b44189160451d9f176324c58d12ca2be928bd2c613728e60c6c87f29653cb5a82899190c92d29aa360db2451d090a6220c28c4f84f97e5342a85f0e61f4479591412a427cc50d1494908a9a6253c21c83050a6213e9e9b64cc57caf4242bd4705493736ca3a2628e5d8908a517621c5095d21427c529b20db4251d1132f4cb))
(br 151
(br 137
(k 8 24 0x2824c85903e95e3798b0fe2349881a2b39792aa8d8a510607126e164b393d264b097a4c551054a3614a5f8af23c2fc4989d13b1521d4a50e61325c8962845ac2bd1b1ac2941f4498872f4468359a228434cb921426415e4c91b146275511a62949b01c55124cb488129a2a44ed3124a5c42946b31410e2a45051b136a895a17a1646c8ad18a658489512ea14a32ca92c2534338751a22b56d04ea7269c2e8730da10e3c92526653c6585f9b21ac98a6a15a494c909907932cca8c93164cc5c8811424c4545411515e43a86993a4d4544c5052aa2266408b894f0fec88a12621ac1514d4255046489d1265492527c1bc2f46c8cb142a09250ee23c648a906f21c5c89b08a344bb)
(k 8 40 0x26615f1550f62ccbe8d12ce1a2358af10e1a24d852b423165d8cb5451d18a12254a7a51c09b5444f8d10a28e93328e534348ad17a1c43e8af5e4509572ea52c2c6d9a825843152113b3249a8a8ada0a797a14e548914846949908729462cd18cb18a34d6f09334429e344a38cb29a5d4b096d2f22a55152c9a94124a14e5e4c912155d3108f1212629293a098a6a909720915445d947262324538af26a2e4ab9752824cd49052d4f4955d0a51462a252c1f56b2641e8488da29e6c833a662664f898b4a284908b5abe274648a926a574a09554e41223645eaa234c689472c24845d9390a132c4f8a926a2746496d296a2866c174cb24a4ec408578de1464984f972908c913234452a6e13b14152caea4a534be86f14e2ba529572d64d4a38b5a8a5b4a89672924dc9e8d142c2725b4408ad1b22844ea82324ca9871a25745e42bc68d555449da9e15e658554a796113aa297231415e5ea424d51b))
(br 175
(k 8 34 0xba1f44296d0a0a8a4ed9d36260cad8a0aca5e46889da4a1b623a3628ab08212a8a76bf85e4b2a4a524a885355cac8578e6212a69354dc478a084ec91362654a88c91a2a29594649e8cb021c544db0a64885095a28ac986da9a58537145324d389b9964f49a8832d623d4f06da6e2fcb49572b24d49e9454e42c6102c093935656c5853b1b25049a9452a22853727c5746daa62765144245f8abaaa1d4c389da4a1b26884c9475042456d1372f4514db46c4955911e2124f93d0325090ea51ca48a92822b46289d10a26cb29592329b93d13e4ecb92d624aa68aaaa658d0b11b52c10915a6ac64a4a4e46c8a11a2504a895328e514aba6e9991d)
(br 163
(k 8 33 0x1b628a12e6d9354ccc395d08f184a08bfa9e28a8e8d144c2a298ac22a28497b2da262698659311bc4e55b13309f4c4538d12ba504aa96126a5ecb59571365186d93948411331498a72514ad93509893eb08bf8de5b4bda6e29e4dc7b036d31694ae9352f61ed3d2921524ccb0a321192625b4c394f44cba89126a4245489d28223a9c92121c26c8e926262314b68a7aa2364ae9452aa4f49094926e4653b0a542c24c264574a08a115a6fc698832bc3795730e8999f14e344bb89ba121455449a9692eec796310919658c9a9131a64395b15508d544c389ba82534b688318a23c69a9e2fe4d49b8af17c2649a8ad2ea5a48497226e34c9a96d135294c395d14529c44cbd1a29d82f24c84c92612c6288f19634c4195e13a9aa3215e17a9b94f48453d1d11929ea4824d4f0de21c2f93b2724241f91d1ec44c9d99242d1b)
(k 8 38 0xa682165749f13652c8d9892c621c38a4a344578a10de504b68912b23249a8bd11b10b28cd910a132214488d117a524a68c926a3d851a421928c84c9552de464bf96317a3144faa29d82453b51417e8d9962c64848c8c94c442d8315717ea984f8af3063148c9331968985489893a3144c88514a16d4855121644c2b49896d1425554d14d51449490a321452bc51498aa2489b61514c45f84fb362268d94511b60c3d87f21210e90a7209b2728d8599313265793519224a53c852421223d96f0992123f85c94529a4c42fd0942c46c64a3213a2625194f28a544848a127c4ec9c93113e28d1311b60c93)))))
(br 143
(br 95
(k 8 28 0x8b13a5c9511761268d84895a2a24d48f1132a220c9589715a5789794d5b42ba89ac632c27499085a4a4ac478cb27e26531089a82494ae9775a40ee4ac9f951262484ab8959250a34fca1ad6505770ab8964f86314321c3989595e1212ecdb13724cb1a1224a12eb5a3a08f36c558672d646d4f09109797d19d4f1724748d90910932c4b95759c0cb425551922ae4f89127e59c569632564d432c92a162aea182828490eaf827ccb29442490a362a2a982456b28c4ac9291b2bc42caf9531dc2bc29e2fa2f4a9a62534ab10e1ac5691b1962ec64935141485514bc17624a5555708729a9e85294127a4f8c944c9091925650c21d350db59c44d59216b48438ab125484978612ce1f4424858ae5c892828d252ce23c6591b42cb488597244c5792e13e484648990cb2165dd094dca9044d2f2ac5d88b2b232c4bc9f21224a85823d0b10932c9f9572d64d497a8614627e89aa62ce4d51b0bd1ccd9)
(br 87
(k 8 31 0x48aa28984b9962ac909771aa0fa25621c979964fc9e93309f264484850d527e4ccbd11612f32cad0ab2d64845688b24422cb312b2e4484a9a4a2d21065044297d2e25e4528991622ccc48cb2be534b1a5e31418ab4a5652ca493f46c28e90865a6aaea9e28e26e354a687f27e494aea261dc3a9b62561ac6d91b27436c5684397a32c908d52ec1965b45ad2b15a26a4f94712636d2114a244598b910a25e5e85e93214a4e9414c44cd1d16b2be2445089d11a13ea6819cab3546d88f0a121c314a30d559c5054706718a146af96d26e5c86589f29432c6d9322fa51cad1370672e49314112b2ec6295f26e4944ca360a9314b34241dc25e12e599222acac8849aa36c588cb544d1)
(k 8 31 0x1720bb3540fe5193d0f66d85daa221434871424478730c9294b1828d09116a38b30ab42c2752f14219256828d254c451cb10fa2641cc354b914a204508b10a34c4b198a151484bd05da121c4628ab17a2845889926222c6d92f28e1a4cb29e14644ca88992324d4315810a20faa08a11574c442c770cb51c28d21131242544731692c44386d9412b421cbb1222f4484af8929765a420490ab244cb194f13a5c811cb927e51c4193712e274568c91421769088498a2f46581495610e2991927a6a8545310872c61e4c69751721cc1b89d24a898bb4bca915124a2be658ad29e4bd1d15f1771762aca08a150c12e5299624a588a7a5e18a4c8a91252f4d9)))
(br 95
(br 155
(k 8 30 0x9104692259d5146c234ab0ea314a193519213a57d2b2f20964f8a72b622c2ad531b611a5c8a28b942c4e525057913544ad0a317944d310d51510b928c9148412657d5111b5c43244094558442d4111b2644385195615a9e828d1b274b189d90b4ac3153918148428d1306294644d314244acae8af26214653979121495190b114a6585048726a1326d83595a28c5053123215e53852a4a29e95843939146908569722724ec9894d2368486489f196534ac94f1724949892b42ca910b0afac232485a4a212399390a09465e4648b11529795309922643935181484d9)
(br 159
(k 8 33 0x2aca92be113172408d32722442e8c92b21cc3f88b2d6295571552ec4d4af2a618b2ac424ac8a0aa22aec1892ade9d892ab622c2ae92aa616f5dd6b28c2a2518c51bc34c62a3a0c54942a4772a24c51910913e2746c8d3113354632860d94948492f13a62ca782b8d93068988b2864984252536c4250b0d51b24248cace08c946ab89912f14f226695252a428297a8a3541229292f4e43186f12617628c498a5274698ab9b224a9a90b15e1328e91e24a424319352165682a4519351724ac3baae23a97a362ca226a88d32ce50c458594a329e6ac69951226464a18c1a564f84fa7a21246cd50a918c1b4bb11e054a12294991021643a89f1925741254c499274a28bb1aa2724891923a6d89a8a19266c821217c5293d16224d432ce9593511946ca6a164b84f92528a1252b4db2361a65144591b286498979462565a44ad0915a574a893529a85842ca3464424ab0488b119227d1d364a7)
(k 8 27 0x53c5041224caaa10e378368fa2aea685486cabe928a8a6a65c504a69351642ed5d09f314544af44ca183b9725242ec6293b27a26449563172524a78a91b250c5692b274538699352a250d212ce2a28584792516f2e45450b12558c3e890aae162658a513215758d1328298808f0fa558c56f45753b44c1f59717630621c51969504b09a90994c4a492b2ce29d390aaa264e49a8aaa7658c698a78b6354358cb1922ec958b329250c2649092b4c4858858b91aabb85c8a513a694cb95f28660cb09391922ecae9792a25249e8d559c11e9095ea286c84ed4f15618c9c8cb0fe0d959d6b2be5e4b08c52642bc770a71cc2bc5504cb0e1fc3391e2b45d84994613292a3a10e192a88a30de244b78d92424d49c91d15e524c196721629d1b)))
(k 8 29 0x6889c8aaa6259cb985ac9366c5444da265e8a3a6e62c53c4fa960d33444b0a32ac1372449997a568569762265c810e4294a6582faa28bb44cb59492eeaf8245670da554704554d111e644c298b23a534658a29662ed513065bcbc867449a6e34c47a825251b08d0fe26c338772ee5243e93733a2cca68b114e2e48e8d35b414f59c9893b2c657c599a6234c48ab3065bc8e8ad1465b52b0d34d421c17332c4ca8a4e46998d2d22b433a2629c5c9331662eca90226548a1196b68ab13ea28750f25744293d132694c89612923443782eabe17a2cd510bd4e4999aa1a61a6378a311e19c3a89115a5f4538d51262da19153c2b5872f22ac6a97d54429d6b0b14ac4ad4111e34cbd17206d4dcbb8a71722b5350a72ec99a421524d44dd4f12129c8995d23a9286a89916249424cb90ce4dc3b93a0a7a8e1dc3c89d1264ec6aa4226e5096717213a89830a3a23c8d8a39524ccc5))))))
(br 132
(br 139
(br 105
(br 106
(k 8 27 0x5c8205490ab8990e25c4a385395242923594558bc8c24ec4fa6246c2d93909985da8a1e49c8cf594b99690bb524469410ea634b30972542a46914315665865a422620eea38658de48c3498a28e4c46289f1725f865823531214b71490bb514d284c87132c32ca91451322045490a13226854a7214132c6104f8990de55c0885989a2ad6511a9881b47731425c598bb18a33c690bf10a4ec5487919e2ec5b0548b931e55c4a889176428cb28299a560b72243a8b904d9726789909f2fc268c50b61a513)
(br 103
(k 5 18 0x1dc4c41852b2365ccb2835912484b923a4e48988e8e65b85b13e26c348c5)
(br 101
(k 8 22 0x6393d29a644a0945126604399310a52ec4acaa9392a64f4408970a52fa5ac918812aa5357f0c21dc538449765484090a1232a4990610b219c398771761ac27c959122665388e9b21b4514851261b24c96e12e27c5d92a09f29427a5490b4acbc97105b2ec1529591213e9183092610e6c84ca3a5f83088914e0e24091d29a4f44183890a0f242c9f04f8f298838a8a2825a4a28830e62144093114e1b44acd913e4c86293614a4981b8d925422c9e97e3785d87118a90827c4084ba3a4c45fc890c2528670da1e45d93b13624c639a213209753ca516b314ab95d2724842d8670be2425481dc9f26c1f4688b710a368958d12ba48c9091d272438a186f29cab)
(br 108
(k 6 21 0x3f895abe2ec3792310e5b82e93e24c558a1a7a44c9d87129a2fc4a85047d1662564f9630d221c3a8ab23a2449d93231c62921)
(br 52
(k 6 22 0x15255cc09430b2134b491d2c22244b8932fc3f88d97907f3145994a0c52945397910e25d491315344686293e2ac688bb)
(k 8 31 0x242214ab9790be4cc9184f4a19312c6594992fc4a88d95242c2a54d18d2344589b15609320c1265495f2de60424a562aca483094a256918aba6648410a5492a06e4846713226636e5c44484f0c6604b087728227aa1a5648c5292112a5349c8fe2664845391b1322ad7305faca48499957106a388d8a51bc13d584369913022549c90a8e96e0ee12a1e44291d1321bcb71361fc5b08d94a2625842a8990f21f4389412422fc2d93912a294b72cc5e45b8a917e5d8428af96f0b61dc8994d1574f48e8a4a9e48c9889e94a5b8911762acd11332366284c454a722dcc710b0e22ec3688b10e26c558c717e5043a89129a5946282dc852a42565b8911763b9213024f814a2fc4f92b2a69c895102272a095d23a514429321325e43a89b0de27c62a8609f4e54d0992e4558d127a2ed3b))))))
(br 108
(br 70
(k 6 34 0x1ed332c248c9b9410b24ac4185da3651c5587d284b70c755c1cc850c724c9f83993e17c538790d214946c5593d2ae5c4a087911e2864083f9a231ca511625c16e40892352314710b72744a85b9320fa5f891)
(br 159
(k 6 19 0x7d23e29a1924b9471164ed0b0b729c5d93d2262ac12e14229c9191f2da534484891025d96e10a8595b15626445a8623613e8587d2ee44c5593b23c34891)
(br 177
(k 7 27 0x17647c3096909747446c550ee1bc3889928e53413e25d4307e26450d413025bc2f91b12255c5995b1561bd3312b42c4588d9432165e4ad84ba3e2cc388992de574458ab29a3f88722631c2dd370a09372dc5d91f2fc9d953)
(br 101
(k 7 30 0x18a27c369652da6952b1925a4ae93d3122649b91d2424b88528a1543186291d31ca691b0e229c5ac17d4323e504cd98d2e24dcb088729e42c2eca7a3644c918509333244f420d3355c474990c328a4dc8e861a6646c23a52ae244ca0a565b85b8bb2fc10e5d957242514a68bf0c61cc3e88112a24c428c32365b44c8a722c514998d124221cab)
(k 8 30 0xa1986324192508ab9a21bca789e9455bc9094111b142b088d9062364cd471332824f4aba9a1424c84e8c92fc13a9593329a51c649575ecb715612e14a4ccdb84b3025c4a394f282ab94923a4dc9092329a4f810a2044ca66604b8887226584a789d2425b94112227c3393b0fe4783f850a36254528ab16627c5ad4323a6295d023d5f2de1fc3792323e54cad947284348812ee2cc438ab08f9713222ccb491d50ca08830de574a995b2de4f4a50454ac10a5b9922444a8a18a125c5f93b2265d84acb484b0ee5fc4794d2dc688bf13e858479160bb4f48d89f17e29c42ca5276244c7)))))
(br 99
(br 141
(k 6 22 0x2922929c81a55f29a244299732844fc670b74cc5154f2ba634ad8aaa16142bc85e499a9234a9c90b1ec141184ae942344489455ec4e4a9097152568908e22f22b485a7604f53ccb)
(br 101
(k 7 26 0x1e4a109b29c64c999392b42b2a08812e2654a996b07218491952282a28504c52e2344408ad1645149c840a6648cb48ce11f2a4832421613151d0a913e5f8529330a9534b5976139132629412b624c2a96b2ae484a286d1061f46894d0a529c568713125b45f8a98ad072184b88bb0aa5490b4c44f457c9e9362d23e8aba262269b8b790e0f621d7b013d5f096524899370de998e62264f54f12142cb7)
(k 8 19 0x348af8b593b18d1a53913b16cad13944c2a44e8548ab9394ecad0a657c2b47f1235957b098abe4cc5d89ca921543891323c5d48d07f24c2ed1f15723eb6853452a3e26c8e9411571263d9370cf4e427eab9332e6266c394228a55d9b0a116c2668f9762ca2825cd332ae16c3da7a2be2beaba922f64e5232dc16e54c4c4a52825fc67a7227c9985b942474b892109f2e45d91f2b66289093d28227e28255490aae324c386f2dcba8b7a7654caf95b28a58411a2b4488a72bea393b11e9888f9494dd0b)))
(br 93
(br 101
(k 7 19 0x16e092142628851bc2586315206e1a43a89e9921aa6293e29c14ea18d52c218a9c89996e1244184a16e2d95d1331a2b48654b7abe0dcc496d0c6574b493b0ee20c2d8e62fc2a41244497e1065b86714e2be4d95d0a916ca988fade13e62af62460e65f84f9369080dcbf12b2dc4d90e16511e4cd4317e5bd1b)
(br 106
(k 8 23 0x2be13b4c54313f1314ccb496f0815acb68c55244c56119146c21457c4793f2d25544491b13f0854cc4fa9211e91a8614eb69a22be1a4548a74ac4c4b70852925745949f16b4fc9191b18a3b8b48912fc4c4292bf93f2aaa18b7131594b0a722c24fc6113f2f65258112b276a082a8a0a9a186a4854aea5b43488709f2444c425d332f62a59f14d634634bf18a5751f13113350c549691432a6a08a1aba18ab089b28a56d2104da624e44682dd4d5045049c91e2fc9d86918a16d13)
(k 8 29 0x2865647f1022acb186f27e47c4689d13ea48344a695f1369983ba6223ea09232ba4fc2849d1435acb0899a722862851b13320428468a7a6341a2a4ad2484b70b75ec684bc85093a46d810a193d29a234690aa1743088f13e1dc5c9393025f81865b9424e4438690ca1e43a88f92a294489920bf11a27d4311e9d85b9432a407912b2f6574a12269c96e21c5c8352420b9174b0a86124548bf0d24ecc509c97531e1fc5f4c509246ca685092a5b8688de1863d87510e47c3484a9025041e96902dca10d254cb49864e8a917e2e450c911564ed65)))
(br 141
(k 7 14 0x14117b31432d210a112617e959121424e8a0a762864cc65a9a17e488908fe1a14aca187f1662e49f891242a2832d5d0a0912485552de604a68cf55c35432d2b3024ec6495d12226591065a562ee6793f28a56c5154f29ab280ce9ba424ed79)
(br 95
(k 7 17 0x4fd2103f8c916e4ba6227ea08a19234e4b9855c4f88725d6504b89f55c2597515a17c438da2623253b0184cb112ab9231574842dd6351425c3092202f86b2c64b8830f612c918ab2b6ab93b122278bc864a7a20c9b93914a5949184b13e244ad93b1ccbd84f8cf26e56c9187f21618c468871565ec8b)
(k 8 29 0x9e84195633c27c678da28a33c9094105b2ac528690ee26219230864a7a15aa089e93e27a5299627a16e98abe16e4f4678fe19216e6795f0fa9f89b12216d33ca393d2824844d95f21650c418a12e419655a762869b82ac6796e256658914e49703992109627c438b72b64ec91aae53850432d31246ab93d12623cbd8a12421a44389b31419650c5398909624cad90b2e648caf88d0f62955704a1fcbd89110a2e432cad15621cb19160a29964ac4088704a274918671221fd57156354991661924ac9e8ab2e622c348a714a2642dc12d5f23e20c1929e95a27ccb0731aa4845694511626c89045996b293b04d8f614a558631aa6285b96619647d9712211613e658ad12255c4b99e19e1aa5b89d2764f4628ad2e533)))))))
(br 143
(br 99
(br 141
(br 93
(k 5 16 0x2a45994d12e122478ad1462e25b9630b95944cc530db1fc624c90b74fc1fc5689730c2dccb)
(k 8 24 0x830aa906102ce9871291a42bcbf09949468b022cc5184b93a147275710db15e2cc4f09724a5c4a50871324880d89129a5449482cc62b0e3a84b91a09d42d710e21514a54f16e29a4949d90626e3f89da4218a65aba2aa6c42450b1215d4508a31712344dc9912128eb1857d3b1864cd2516e18a2646193b2a2418579790e25c4b192113a594598911a5b71472a259451d4d6942e4ad0bda8e2ca9f9892ea4ecc2894b2219d2eaa095d554205632664dc51cc513a2764dd790830ad504ba93b2f2a88ba94234a5d4b684189d2fe5cc858db504ae9252c64cc9b93b1969089d9411514849ba9a2664fca893b26e2b4b19252445295216614a2c629a160ea628579422eaa88c30aeaaa3f8b713320c2644b8bf13a594408b31223484e8915c456a921252dc9b97b0a7a424ccaf9a114a55448952216b28aeaa21a4c9))
(br 146
(br 63
(k 7 25 0x5ec6d95d15954c03d902c0a6e30c5d9133125aca99912e2315552ca26e44ca98db312a69490a4839af6ab91309e0ea65861041ad6b19a516f54c32c9707522c534a4976485310cb2c653ccd8bb1b6594b49534a45ec5ad572469f8a68cb15f23c6505c8ad2dc659132a6688b588b1266244795319644d3d0c913209a568932444dcac8912265d4b29692c65342b53d2624850b)
(br 41
(k 7 20 0x152b584f88317e30c5787523a3242a49936c5686197633a45827c6d8634c45d94927a658af8ce8b58cf58c7b13132c3148e9b62c6ae865a4214a5d81c92344cb70ad28e58ca69532921d4649292d24f490a161061464f8630b24743a85498a36442cc91231cc2084f8e230c578b315a27a5d89e16e55c25cad3442cc398b7ac6133594a91b22bc618ad1162ec91)
(k 8 23 0x1520723685f8628e24e91d0ba1d42dc5494a0f65686d8b6152648b595d4844c45682a4b91eca48792528585489d27e4cc650a918f274aeb3213a184bb06532c6889884e89895a10b2b43d95213a6484f0b72ec2a451041a62308aba660b72aa5d43aa62cc89baba176484c55c40e2b88c53322665ac57952478d908f0f2688569020832a4569961381350b10b09c910910f60c6af9322ba21ca491d09f91eb88c31761cc5d4a53422e25ec85a620db1c42dc8127a1d49d88b1765c84e854a621c84193f26e684268d90ea2fc5d8b34844a49895a15a688ab890a165ec688b913c4c42e26d8a523c484b71b2264c513d2762a4910c51522b433c8f1b62e44ecaf16615a2d862b4a5ec15a9993d32c314bb0a9192908d161c3d)))
(br 101
(k 8 28 0x12e0128fe6ccad2fe1423e96e54c9d9231b624c1a49f16f11636c499230ac294a313b2fc1f54d0ce0c63a89995e123132418c214220c3e8931325449087116e15e3f99d0ce27cc506d0eab885293315e48ca68db07142c294bf106278bf89893e2ae8585441f93e1cd3717f19c9d8419b648c36c612a624c23c282c69a50da348930fe4eca996b16e9e82055504f87112cc097b2ded59890af54c6294d2c613e3e898aea28c498610ca294266578a55fc992a4226132aa9751b654d572a25349094f29248c9d891ae258d5d0c516b3325ba3a10e14a509132a648cbb)
(k 8 31 0x4f4a093e132398488a912eb58c915e16c26e4c490a1617b04dc531cd0b28e2743d83992e5685908593d1262bc2585114c6183f890b3a2a4b19470f41993e2624f4c907f0a64184f45362d570976dc25da50aba16504a791d27a5cd6f051ad625cac99b23a4f4259a52de62d5f0568f62a523085a8211355d3727a48d5d05483445d4a49094914a0ad14a2623d9214a47908d3641c49d1235746494d55cc5ae21922824194f312252535630b62648e8c211a2b4368a513e242a091d2f6ba80a920c4fa2616cb895f13111351d2355cb791d36c152ab8b28a88a91662641cc4b64c918b38f65bc544a4b0234e8ead631458da517162cbda665b8b594f0732a42d96d1a45bcc09514ec1cc8b057da72dcbb))))
(br 108
(br 91
(k 8 25 0x4cc55c991025342bc859630f65ec25c9f825dbb4ad5709599650d33065a66d28908af5745306d12e558438998e61f44089d1425345294626630cc9121156428a18ba94a32c12ea18ba2141e8c92ec25c628bb27e13a998710722bc64a4a1560ba5087129a0fa4b83d10a688ab92b12b2ec64a961a22751b01b49927c2ac5098a2042bd1d157214468578ce0e43d8629462ae688858c32945051b05b15f52cb39b734a5bc9e90b24656446c4299625c50d3f03e942ab89f9022de8e87114b0e2624408854852b01ec852960344f91327e504a108d2bc314c31412be34440885292ce8908811249194d2ec30623c3c87d1065288518a9283d846d414ac9d0534a1214ae95124a4f4629923f85445b48e8e2164c496925233aae955292504504613141a8d1141294274850bb1a28d861a9a32571)
(k 8 26 0x2ec1863f82955714650cc50ce2a65d8810f66589113a12e5982ecc51542946490a13e4c8a18c61dc57c438671968d84ba8e25619c4fa4642c0871fcd11966044e857a421224b90b192053314a188730255cb59532be1ec528d128c4c85d9029284283149589929a474af32c598c91761dc4950b0859922eca32ac146928551320f413ea192e1a4b78c316625428ccb10e1225782bc6146c27c7311b18a5d97e0a387f12a628a11a20d4a696b2a61bc3d90b28c2ac992462148d))
(br 93
(br 91
(k 8 27 0xd12524846488110e46cae8618478973543f88d2ea20c1249514d1742bd7b102092568579962424386d85492a2d839887314224a31330ab12c519a710232cb397b36e46c4a87f2854114311b5049ea8e23a9182a5311a2928568395a42045694a0971864285684e24a52852942286908b39960be2866192516c254a31331dc48d4713e10e57d631ec2b446c5692927a5242a481694988551425045ed5d16f23659c8eaea236c69632be51c14b36c7328c1e5690a13256d02491212e50c5d14130c505290a92142bd4909d0974842d92a13a4084094a082484ad1593241fc4485b266564ba96531a6884aa3a15a2146489d28e1861cd4328410e428ad1429e84096b4c41a2b491b2ce50421d430b6484a5996087354648a10a1294ab14b48d2b)
(k 8 22 0x5441aa4392328e2364a8832a451c89091112274b90b91d450823ca9314274508de2421fcad0d53440f26a8a12662444292513a2b4c30d51524cc508891225586a92e10a528af8598a32661a24b88f152a18b918628428c548ee24a629671470a391a9089092e18c6347f24617231a3fb0e31ab384394715e2349115f10a2bd7b06d8ce28d333549f03f92a2b45484face294cb13f30e28c2449086915e19c5c88f13a146548489921bd1b0872acbd85295a11e4b8630a30b39029095f15e244244b93541dc16c871fc23427e3b8fe9189d9212365ac9196732cbf))
(br 84
(br 103
(br 81
(k 5 15 0x3892507e53419ca10ba2b414c730c527c14c2e9920a66a86490a13e658494cb2ac32491)
(br 69
(k 6 13 0x16d1b10aa38ce0dc55ccb26e2bc0ce658b90f621c4b93e0b8a62628871421849e9513240d24793d24423cab)
(br 100
(k 5 13 0xaba620d29e9212ba23c9f8a796e44c368911210d28d85f)
(k 8 22 0x32c1570dcad11e2ae2d8ab8ce0ad13a0e4468675c4731871842a86a8a61429987d0d225627cae88f0aa2045b95118a224309210fa6592e19654cb884c49ea561ccbb8db26e60ca995f2a2ab854ca38694854d0ad13e9995e15a10e358890fa2cc8995326636c398bf13e4f43d8579965fd7b0c192511a284998d518327caf18a23c5f89f8658ad13f42c5c553256ab84dd2149405d3325c328da15e0ce2dc998b58b728e16d570854fc4087d11ea590b2c632c4b05d0309aa578a11512b49988d0d21ec5f8b30fa4885f8ba9571415b4d285b5210a38b6bd80389d1b442a565cc55d4b12958c6704a57c5055126e2824dc13a11236a820af555474845441b4e4ada2a2c0979057614d290b16c52d5f2ea568bd86a9c54a55d0ad1215054d13f49423c4b94d2a2694428772c6485331210b9354428ad1661a4b29228d824c6a9531125343b9252bc9b8498892a22589111e58cab))))
(br 95
(k 8 27 0x1961ccb384180d6408770a2b193e2cc27cb709e8224ed2b0ab3242e8555312a2485750110a6a68b192a0b74ac4f8e62162ac9128c16c870a319619c7f07f16b2ac8b0d2196578658af24a48c9d8912c6b78488a323c2dca68c92a24946596b1022449190b2f64ec5195a0e216c928c911e2ae8986318b5345ac731162444854310b2b455c6912b2aa9193b14725650cdb0ad2bc24a3b93e9f8a08a894151c28238a4228221c7f0b916e2353f08353444ca31412445055f13f19721cc596725285895ac628e9b8575472429d85e55d25652816ce08ab96315e245210ee28cc8a8e265250992a22bc4493b12228c9295a14618a545ab3251b)
(br 72
(k 4 9 0x2bc09c610e6264568a311e224d5)
(br 91
(k 8 34 0x7713e254559652be48c9493728e324958550be19cbf89991a28e0ee959791261564ac8d0670a44f93712918152c1895a579aa0412349702588911e25cafb56234b292946c2aa2b4a39aa2424cca38e228e6d93708a1754d13208f13e215711120e4cc87b12e0d4468db3029282344b95708a0dc8d83d354bf8ab20419c5044fd510731c42a9063241883f0c91dc4acdb07f224611211f41f4a108713e42c3d8db2561b63384192e284598ad0fa9889984ad7f1062428d841aae63c858958fa5754107350c919370ad15ea6894ac60472bc9f1ab49464841a6265857c4c5574acb994f22657425d6321615e6d865a9612ea88579331b642d4d28651c9293f4f41b44ac4291a1743582928e1f44f871166254509462364ac4acaf13e5281c4ad08a072408290c24ac558a30aa234b9)
(k 8 32 0x51851314918a11160aa1944e93f266648930d221425628e15f276439064cc2e4999570524f98a6a88d29a2424288b2bc26262862a865ac3092b2822aca506926411a578a32860b918a234a78691424f90e157354730c922c55d6f09f2869985c4a39723256703f264db0504873144688526623c5289946c2bc3145783f0fa1ecb588b25c1a81f0af24663c4b0c254c19c8f057caf55c5e44b24a5ac9d8d513216c908671263241a8389462043187b0a542c2143f9561464787d0c254c570919252de25c9f2265ec3d8632864ecb194b24216c458611261165189294d19c2950b2d654d372361cccb089894a46494a19632964ec418930e625c9f27e46c459532161ec4388d2420e440947146274478c92b44ccb3)))))
(br 91
(br 142
(k 3 4 0xa125615acc879)
(br 149
(k 8 19 0x2426049885594213a5c86d90a1964caae5042e44285335435451c77674142368c30de4fc2d92314a2e43b8ab9063f89e8990f43542ad573443544e8c614b2e23688914a124d284990a6745ac6311a274ad0b91261dc318628f22be4e899155284504439475241c4d146c214b297130a5b42b541132067634a114155421d490971a22d8a0a42274504508cb30c554b69213541c49e9652da694919816e42148325418b4c452d2929e5a4ac8d12da60441955097485572925049f)
(k 8 20 0x18a23652c5293755455d2515736c0a591261aae4e8508b60a593a4f96b2da1148da9a2963384197228227c4a9aa13a4c8cf0ab94b14a3549286f36c5c84b26e688a683c9aa29450836d570722844f9a2264929233660d148d9d09335e59c5b54b0c520cbd8b8abe66c18a31a6e13a264db46d4708d8da29a2e2ab8d506d25235450a369f81c89729a132398a107f504630cf0b61cc619231293444c88967415f12cb494d30c5088d24651c4c8d127c5341746a93e48c9288d19e298a586190a4a95a1292b431a9e8c6a665a4b88892464f83b12518c2b49ba360c630996172284ab)))
(br 98
(k 7 21 0x3822561044593b246468679121125180f290a8e92833d472a24e8659565249e865a820f2528388d21565c8248cb2764aca08691aa1b49f08d28e27c458531262943497111e28d31043a5627c3f88d2462ac378a52b251c5189d2845451d)
(br 92
(k 5 14 0xbf03789e30e5955f0e625c26979252484d50c2214688a3)
(k 8 29 0x5289f0bf0479225543e8610e620c33875354958fe51c1aa4e99e47418617e8d89d0da13d5113e1a26a92b0d25685051b13e354998512cc19e09e524d5544790ae8cf10a6bc9b8d12ae475515ec2ae678bf28c0ad1fc2552355c9d94d0791bc6d83799e10e418ab085294b586d8ea0fe8e843a5614a8d99605c49133c4f92327622c6d8ab2de1443986110a2555116b15a0d5244569a21a42b47913a618a094a7144dd8315132c958bf18c07f52c6a8690ea1bc3389309e2cc5f8972b46d94715633cae8615b41226a94d0761dc5188b17e36c5587f11e214448489662545291a19617f544ad0ee25c27d8109d64432c7507d1816344e87712e988671552fc25d470ab2341bc46a56474236a89692f628cb326430c6895316b2443454b1811a2c186323a19646c6d87308c3084897e51c278cf12e92855c9f09599627cdb0ce1dc9d94707d33c4b8a515630ca1))))))))
(br 103
(br 164
(k 7 29 0x4ac09157d372de19cab9630b253c5993311e5c4aa8a7a3a534928508c51722c25b8d51a22fd472b642c29e5c9a615e1423a93f12e42c3383d29a142a08810d32442149d0b223c8914712e244398852ba4e4d38a7146694c388118eb28408af0cebc8b193929656c998b729e4fc519412da16e9588910242cad0af15aa8a362569893d)
(br 152
(k 7 24 0x5d32c15a659522665ba6e23c3382a5371922a69c9751aa1644f92b28c146579221472bc5193a16b4cca38a32562449713928e535630a0a9626c3fac2296698578a2933284bd96f31c2e2b19532561aa31d3315e15eb78bf2c2b28a98db1aa12254caf27a514c790b2be5b4a0a7e2ca16e2bd4706d95eaf96f2961fcbb8cb4951314b53c90957)
(br 133
(k 6 24 0x1514dc4894118a59c2c8670ea20ca989f27a15a94848946282c096311b4fc4e9132ca484142a2894a7e27e518ad2fe614b69690a94f44e89ba4a5d4b09414ac28a9b93d24a324c7)
(br 137
(br 146
(k 6 20 0x12232451c4ac60d1b09b2dcb5ae22aca58db2bc13a4292e1521c4770a3891594d2848ae64f4a59262bebb82dd7131c2bc53cb918eb08c589168427581085344408cb)
(br 141
(k 7 21 0xb5ae69c8ada565e54f0c760c594771461652aa244b69422b45f95151c2caa38c311e26c489690e65849f94b2bac78a09734dc5956f13728e53d4d17b18e2dca8a6604b504628692f25c4c095115a14294abe30215aa783d0fa5442dd8b14b4fcb789715529e998aaaca2664ac911290a12dd730aea825453716d1d42d694af216e6295e1370964496f0b221c3a8c90a926c4786492e28c3b99616512e28c409521466288f1365ccaf8750b2244d3)
(k 8 23 0x14b1772d69988f1412dc39953051a960ce9989f4a428cd51225944e5470d534ca913715aaf89993a0ab32c508ad186a68508af89c95310e27ca132ca596d16d35452c999a21aa488a2a9a1334e5510c0a6e5344f8932ea65c4a54f1b65b54106aa564a4d32bc0ad4cc324b726c6d85b2de638c08ce9c129651d41322234ad89b2a657cc797315a574a28ce9aa23ca896d1514f53f0a58cb4acad9792a64f49b8c92de2344e96327e23ca885098e53561)))
(br 146
(k 7 21 0x2b55f1612dc6a95e2746282bcc528c9c82e4489612bd730c52f24ccb49556442be4898e3245c4224478c9166388c52a43145c8c703a354648a90a70b327e2fc3b889147272c588f2f2388c95c427e488b718ac4aca0732bc6394f11e6249499115a324b4933272595a13020854ac68465cc51922b44e88511eab93f2d25749b9894840b717eab8ad65c3989b2e656c349a52c21d44890215f2aa579a2192484cb)
(br 176
(k 7 25 0x314284c08b9102234ab8854dcb795b2522562144089b17e5045988b11aa78a58ce142b2828a5b95e4b8a09652722344d95d2b62049094d274a885394734c55cc913915eb983a867316314ad8bf0d21cc6189b1925453f049a6e3d88f0b2937284a892932c2bc51d212a228e9c86717e24c285572522de4ac4295f1125e4a8a9e4fcc595b0b726e204b9aaa23cad)
(k 8 33 0x59416e50a522cc648ad133296514851025a4628266514d49ab724a599930656cb19753261d4da98d2daaa8a327e2cc62969484b78d112160455c9d051c6a975594c0952274248ad5042451d0b718a2245f9711662749f8714e46182aa90a8e15a0daaaa821d43e88b1461524889d1a21728e8aa91a2da34cb306928413a298b71461a4c518127e11cd28770aaa7ea58fe0fa28eaa83eb3a28c688cb0a5ada6948e9651221125497b2842a4b35142844e8b31264cc6d8912d64fcdb8d328a9c95e12232c514b6871192574a686bd412b427444946282909421128e84e89b11a5758d0ea1642a4b696615ea88a0889089196548d1151484a68590ea142a38c923aaa86055507b324b99572da484a38ae8ea1648e98a142514628812d6274ab8554ad48579043b025c4a28d12a21c42bc5ba82151604ad05d16e51c932f20af2b521050b028e8548d21dc24c7b31d37)))))))
(br 99
(br 155
(br 133
(k 7 23 0x1612aeaa84a4cb27c688554cb2b4489711863242ba9496e15555c55d7f50455d510548b887f5749f44c32c5bc7f5ac364629732da284ac85bae232ca98c92a251d231290a35ec5697e16b2dd450a9aa2988aba9a09f4a4918690ee1d448a7e196a48af93f18151c17e91aba0f64b9710d9324568b717132d1b)
(br 137
(k 7 20 0x91a720b7a72358992462fca796129ab58628992464d85b8a395e30c349514cc2dc7717f0b72644f9512ba1543684f98a5145f96f2b21d44e4568b713e9194d16b4cccb1b2152544a68ad4ec5ac53d4719d4ecae8b594f17e9c8b6ace0fe6285baf232d1b)
(k 8 25 0x2beab8930ee186b58579362a23144db364c84c86049955c3da4a1b22b49f0a12ae5b85284f14e142578671521556ac9f02595d2ee57ca9aaaa789c9263264d8cd89f2dc1851d32c2f6aaa760d926cc914f0439329d8349512be2463b93912229e4d8f6272b984895228e388628a955c099244bf24c2fc1848d1bc1dc53c931fc1a4ad14f2424e45187f2a22fcc909327225c9997f15260ca39422466c82b43e86748c544b30d64744d96b07e28e498751511bc544a391a14514255c994ccbc846946181264569514ec6295e14a1bc26d1d15a2a44999614715a5ec2a5332d6302a795e1ecab9872be6ac4682714f31e2c8284612da484c3a3a1334e54509325c53c274a095f35625c5287aae8ab8d932457c2b53931e165832dc23ac19410af4e41529c8c55440fa2594a1bcae8972b69f82647709b284438910f664c2857f32a2e4bc87117957426d5103b25c598ad30d1b)))
(br 101
(k 1 0 0x0)
(br 152
(k 8 27 0x1b62da54420d6b2bc2dca129a2464f8bb0e0a7255d7b09f28c2dc91b1e1ec56c9195a272a48918bf0d61ec278c916e23cc794d13e25c6d9260995eca88a32725253b08993b2924b861246584348a111e5450b1570bf2bc508631021bc4e49f326157284b70db2444e46513d1a4518770a304daca929832ae306b98628fa24a3889cac218cc989d90b25c5b92629cb6941266524b5a7e1331a6544bda8e27c3f95731e5245f90b59c01dd392ce56ca4932091494a519227c5d8b748c55c8d27e284348ad2d64f45194d2c6a3abe13e14715e48ca91811d42a55315a4ec398bb2c2929652ce948a68b74842a54f)
(br 164
(k 6 27 0x27e2ccbc86991e5dc34d4f0a61fcb88ad0e62ec9e9394942f692a9a132b795704787f1a64f5252aa2766c8a315a514a786957c1b28d96e28e9996705fa4a4ecc52da544a08a1)
(br 175
(k 6 24 0xb896f2661714e4ac97351c6298513b5e4205a1046d574fd6111b56c48c7f29a11a5c54f07742c9ea4a0a915758455d5d2d2594a993d27629c85a4a2b4b39554a44fc9992929e46cc28510fa6895128a504348a1)
(br 137
(k 8 24 0x554991765642948f2ca65c6d9511222e236c61d512c29c88da8a236555411514cc23cc90a927c34c9ca9a0bf89b2bc830b21bc106c09a50d3674b29330ee364c786f12e8d86db0e2366486d93e1b69184b8a61425d96e1425544793b2b438a2ae5159d2c257491a5261c4b8bb0ea244568c913e594b7ada09f4950b0b72721392dca930216e408c5099284999590af2b4688ae8a6a665554115d2ca564b08a129ad286291e27248c16d555442dca30910c895223c628b749456d51302302508811a22aeb089c9515049313b14767491a8a42cb6a7e15b494688a10ad4cd3d)
(k 8 31 0x165062aaa918b2aba12905193eae93f34a2bd8713f5946057b08dac242cbc92114c48caba722722fe6052913f5957151c31691ade16151cd3991176594399752425a4ae93915746d730146858c561c3ba76ac842d471572dc398530fe27d4d04a45753b0f4b885327e5cd472b230cb79235ac3142650b58c5bc23d3f15a2046887f0f65fc908a329a4ed530aa96346c48cd318a15e4ec619392de27c69aae1fcc28d2afe99811e6997b19226451cb746c299ab2d254cb196f31213f245650b74cc5bc7f19755c2dcd953c2fd3d4940ab90b27a479b7326694b19394948d8d91763024f455d232522ec494a912516c6c97e5ec8e92127e53cb6a8e2b4a896f266ad94128a1a450967)))))))
(br 105
(k 1 0 0x0)
(br 95
(br 177
(k 6 27 0xc48c92425849288b2e65dca18912b251c6189f09594127a6c9292421cc9ba7e5343487b272354568aa945252484a68d52724f49892b4ec46c5199627e42d4f11b5248e8bb)
(br 133
(k 6 25 0xb69596b12a22c648ab1226c98129a51c9e9132629f87b24a2424ac5293d26244c929461a4b98d515a056a6e494419491868d8d54ec2a4cb)
(k 8 28 0x30c4ac4883f9aa2ae4acad1661aa46a4628c4f9472921aa11a9192b4ec2765492e1226c8c512b2dc8e9212b61220b31c42cc3f94a354870a9274628d90ad0a919cb70d928c2724c87312e3545c8a524c51c590af4742dc5199214a1dc7b06c8c52bc599868d822d1b14a5ac94a860c5184ae81c51b2a4a38db1564749c8910995249d8d513e22c30ca097127618c9b961242474245511062a25584c91a314af0a89552bcad057a564b8628314909aa919760b72366ca8603bae2564a2838ac29185b102604908b72ce53ca496d2825446c91e56c9e93103f91e19c1322d88124a0992bcab28a1a44f9522a246857af60c90d25498a1522acbb0ab364b686c93112e30cb70ababe6a8ad44c2e42264dc98943544928c516e5749919223c4f84695a1cc93064a622dca69832ba4a49091d0b74942bd6b0af29c9e88dabe0ce3989714d27c44cbb2921569b94328d3f)))
(br 108
(k 7 20 0x47424664c4faae6944293f0814952b2c650c5194d15518a344c4871141284908265812f292833ac2534474bca8a5445048eae28d8314a7a36a3807346c7f0ce5089d09664c89890b82494bf93d1466488e94752c27d5d12b0b5a56ab92e13e29e9f95d29644ca6943246494a391b1253250b)
(br 133
(k 3 5 0x4f5a112b32cb98b9)
(br 87
(k 8 24 0x16f2920ee0fe308b797f2f695a7228c48d211390ad1322251b1569f890a4a2e41f4d11551a28e86589c87746c3444b2ba2344e8b9146508aea524f446c48c5acb7b1e60490a3a4a4928d53465cc605832babc865a6214119c13a6344689332628cafa364e52b11b69457c6d07f1cc4b9512ba6281dccb1364941dd3927c25613a514b887d2e6a094d23a5e4a492104f53c91a365444fa6619613e3b9311ab1ac9f97b1721848d94d2822462b56b0e628c354ab11b25668848d2b28448c4f95127a574c98972f260c4a9312722b4c3065a4662856896ab8b5a961a22420d60ee4d9aa4c4949251321a2b097f27a302518ce28a8e8688aea8a234a88991522754d11b4e465cb6a962fe5689f2e6a384f82199309e544a789732c27a95854a6630c5189317f2565558128a4c44a5392ba6ad5727e17b05695a462662549b09b51c15a3f9d1132a584f55729663c9f956145146a38ad27e30c6595f46d13)
(k 6 19 0x4986842f87132449864af24ac449472828d87703989e17d1313d27c1dc4997216c5289902588957c4f93d14a27a5696f11b25655d4f24a48c9085b0228fe33844d2b5ac53c5511352ccb))))))))))
(br 108
(br 141
(br 137
(br 91
(br 95
(k 6 22 0x9c8fa1cc3890109e2f4ce8c910627249851a8e2f24e81f52f62c1cc5186a23a1cc8f139314315a513f25e204589470a920c3db261528f83f8a92021641f489192314478991841dc87)
(br 131
(k 6 18 0x2d69ba8a53c41987306504af95b2ee147266c78b584b18a28427a9e948aa941494a58c909294f51d3915b0fe24c4c91d15e294809712a25146894f26e4cd3f13929e4a4278af2be4dcc3)
(br 143
(k 5 14 0xfadea825c45ec7f13a26ab18b8a6628e428b8a962829f93719b152978c9)
(br 146
(k 4 13 0x13f2b653caa8712c6474cd8af1862ec6896b)
(br 99
(k 7 24 0x5044e41c43787d2962ec9c9c12ae59499a8a29e184d106f4d43447709328c5153f51c1849a84e2822664c93f13f4e428e25a9e1326887a0a7a52c7ab60a7b022a4418d12965789a91e4cc5058f04e61cadad60af24c478872524d44dc4b17620c7f1a50992a453d391514cc5454118a0fab68a3a6a126648b397613268a5e0774dc7051d1374d4c3)
(k 8 27 0x4ac2c64748517a202afa8a23a2c8afaca0d34bd4f2b60a2a3a9b8d34cc4bcbd97511e4ccad96134abb89986893721551085256ab8308428d3694a0a8e0d12152906889b5142bccb13731434d2913a33869868a8a4cca79416dc4bca884bc7d514c906052b1ccada6a29e2662f434d4129e17a34c590da9789b86f23a3b86493328c4bcdbb3e29ebda7215e55cb29512824e4a78e0aee618c083b8bd4e4648999466c49a94f12623a688d34fc4bc184a898931e56cc19792ca2854510e5ac25e33a8e2f45144055530a59450a7217a9f8c90d306647864a6a0ce949520a927e314508cb504d893315b2be55c9a9552721ed7333614ab397620c4fd4b))))))
(br 131
(k 7 25 0x18f29e5a4338c91960c52bd3b1a218a4dcc30a31bc2bc8d0af68c3d8d32be0c50fa5a4a88732962ec1b97913c2bc992ee1bc45837abe18a618b3a7224a57c6321c30c57af60d34e56f0a295e30c998b68de3445d8d326e9f8d38c30a315cdf97d0965dc318810de3245ec851766384945490e31cb58932a252cc48d32de4cc5453927e3b87f)
(k 8 27 0x7f26428d1d2669788d05e1d44186726a09910e3d84394724c5895f1061cc9d84f1474fc21c8b24a0f62c4b58832765bc2793f47cbf1420891065e84691e5284fcb39792663152f34c34c9b1a22ec4bc21cd311a2848f9932de314a5852976204458a312626c3f8a932c5ac9787b3244dc2bc9ba3e18c3d89b26a59cc32ee2141261024a4a90578de404b097a1264e5411392fc4e4c50874d468a5e2aac094b1250a131434ca586296726626a92a72594315912bc0e22044891e4dc5093314a404a907d2662844e89b1165ac12c9953c2945f04995e2b8264af32c0fa578de03e932698930bd31421c8d0b213cbf15114a282404a92ae1f468a5e24a10e5490aa385488b24a648a889b30c4e45ed2518330c30d8f07f2a4a79331394bc2f59318f4dc26c51aee9f84bc871865d8548a50660fc2b863048a8e5445087f2e2275812961766584390a60cb58c947cc7)))
(br 142
(br 131
(k 8 27 0xa71472f492926296314c714f34c13934c5396711a50ca28a790a5e4a894b51cb88a121c21c9d94f10a31ccb1252765d87f0bd8fe5bc4389318a26e6589b95e34ca186297618a928bf8af18a9ca462d6494688c54fc18e928a70a750c6299216214e5e8bb16726e494a527627e50ca10e232c62a2e0c708f2c45284e53f29c9b04591e628c78e60a74e54f1695bc1cc5e8e218a5798622e2de9194f0a296f2c62347f16d53c499551171e41ac3994f2ee58c18c795ed371ab14f4e4c30a163cb48b114f26c5bd4703ea726989b85f28c4e4bb0a31423449089b246544c7137162264a58c514259c90883176578a396923c52421c5887111224c4d8af17a314a594f4dd250bb27224c58d6b18629c5a44293928e2354f4a4604a48618a51629c955085514495472a22bc948a39933022ec5794b2aa26d214fcb7)
(br 139
(k 8 23 0x1012ec264d304c99658921142344214bd192286214c312513950c8f29c388c50438c32845e8811a2186b886d2da2c426430d492de3c85094f1629c89c9a65a45152b0811a61fc688c3494404bb12f145404b897512f4ccb7842a7220c1aca19762de95817a8090a2645893f272b484cada166698c0a4a528ad901322614999792da5bd21021c6193280861877256508a19620991fcd118d3145da9a5b834ca70a750c294bb2f63245e8b11375b4508550e21ec469220c0abe5c4ba8cb29447921312494a68931a25945f8bd06126429e539422725d82dcbb5b4484c509134cc7)
(br 97
(k 6 29 0x2024c93914e21c578a48525451164e42dc7f57cc28a2aca494b685e55f15eaa8b687f32dc115f2fc5b4710855fca5a6e0fe1ec3888f60c4fd4313f2feb794d0b76acca892ad216e6289ba9e26e9d951)
(br 161
(k 5 17 0x1931372f2b78b3a72494b73065fc2fd470f66549994f2962ec4793b)
(br 99
(k 7 26 0x1372461334fc0deaf84990a17a204b74dc2dd6d0b75944fd750c4a6e27b0228e30299a9a26e6889ba9627eb48b6a421a652c489952925a54f12316e1bcd894d36e56d511372d224491a4a04c95e4ccb28a70bd21492a6e5fc5f9516940a14dd7914b53ca890e33a4947b0c54a417a52c5ba0221c6243d94b53c404d11012bc46880ada2fc698c513729d2f0628c621c499252422dc97969322545391492f2494428d34ec48c928b3a5e344bb)
(k 8 27 0x4c8d11a6272658a392b2c657cb69892f228ead817653a02a48a293353c404d2a9a2c46884c8af0e26c4c49792c651ca6ade1762152916d52c9c8a68930bd2646045355f14563c918a2a92398cf84b29ca39211214e44e4808d114a9f82f5332be204bc8a11961fc85085272978a4a9624209ebc8bda725c459a9e0550fad298d29e1b49c92114d5541f485192b7a6e5b8318d32444e53b03e8a34dca49011762444c97e3261554dca296914634cb705ba5e32ca78d329c5f94b17613653c59a7225e28d3b1166549490e1492f45f88714d344698c51762649c8f613221431e9994929e344d894529a5b842a8e6045554b0bf32451d3b5442fc1fc428a6a6621ca39811a617a578bb1a25b94b276478315790b12fd25))))))
(br 97
(br 177
(k 8 26 0x4ac5f8c3b2a2544d89d1224e42cc8b0ce16e404418951225245f827166494c892932a4ecaf1951ec47c9c98e64c5dcb382f53731ca189c9661ed7f0bf15e32d69169216a784989912a2441e54307f2941fd6d21616e27458867216184730731265fc4a8911dc4e4c514f5bc50a2e24a15e13a45c5096e23e638750ce3258120250c4893b2825144d5370c715ebfaae16e5d8a78284b71849b97f30e18eaf8a790a24421c5ba1650c4ec94a3e2be5d82ed5f26c50cbf8615bd070b729e57cc79a72ee194bf8bd282244c388b13731d4b)
(br 157
(k 6 20 0x2ec64862a7220c9185b10e8396f17e12a5794b09c8d263842c9fa0e2ed4505da0e42c5fa0228a18ea5a6e053b022c4d28790e65142548f28611e5da0e52cb791f0e23145789ba6a2fc61)
(k 8 25 0x7f05bb02808302b59712662022fabe9c8af8de4fc2dcbf0af32c2bc9ca5613664a6e0c2a19ab32a1ec479691760c24dcbc8772d256cab9232424cc4e48f0ce0fe418525432ae504999222025d850d494fc18d2949189319223cab95b27e3f8835fc2ed6d0c0a028592b45c24226d8f2464e44045ecb3a7255c4889c8de4fccaabe2ce4dcaf08f27e8597f41ca5841d232d6504af92912145c2152517714345d3903f8c2958a08b5a7e31c4fc852ae4ccaf951286256b7a3e08fa7e524c928a0e6a0899a022aa524a2951096b892904c8932dd2b16b2824aca494509d404a89292fd951071394a4b585053949449494a1650c2f5011414ac5dc6394e2ae5f839852a725bcbc90b45d6915f13f5549c92b2eea593702793645c544afa6e2fc184c52da1c43156f24622ea1842a1610e9494b5fd4f)))
(br 157
(k 8 25 0x6f14120e438b12022544793f0bd18e23c930cb4bc1260d29288d34a5bc549452fc1d431c91202284688c54dc658b11762461c46385311e52c438c0a8a2ce1672f49312a549512f22842a2439962a25d8d1067315070a91a631c628cb0ba2f424c9baaa2ed2f2bc18e9ba160649522c46288741c41ca71ec8b8a286393951c31d3f1063245d8638d218e146628a91422c4398cb17621c2642a4cb2bd070c91a23145d8cb26e34c598a60af1468386491e1765389925442c2a4af1922cd011395bc31c2bd014bc9a94a1a245ca7a8615e14a2ec6587126a6388f0fa18e314578ea14a4d46f0bb2fc494a08a3b02338579063251f)
(br 100
(k 4 15 0x2f68094b27248c538a1176624858a31624d465943)
(br 87
(br 167
(k 7 19 0x13326e0439329b89b89341c919672664a42f69c9335a5470e652c13931ca598f17e48491a0231458a5e2cc48cbd84991e928658d34ac5553f051d2924a5bc872968f84994711a4ccd999509628251d01059ca5aee63a7e28e9188089e57c6049c8c51966742a5472969b82a47f47c2749b84f4ac514604388fa2946894b14b4acb78808c74dc5a5395c40c280894a563569c9231a64cc4e46f1a21968f94b4bcb7)
(k 8 25 0x8f05b941404555331169c88d0ba6392b0895245885545492b11a8089ca6e524cb09599b29229ccb2be2544596b166398067505551661f499a6e34c6395132a57cbd0809374e45497e1964e50709ca5e4886393304696e6992114e2cc589951165042ccbd2562fc41c916044ac0994dd011ccd10c71414ad4b0b58b5a0eaa92f17e654b09791a21cc4e4b72969182aa5b87313348ca5849a72838bf2be4ac830838aab365843c9490ce5b8b311615c5f9010de5d848865a021ccca8bb1064e44dd070a74849493529248c87))
(k 8 30 0xaf96e2344da6e5549788b14652c10a356a785043b96e9c88b07b29c4dc51af68085997b3125449131c29e5ba7e14e4992926a0ba8582a49148c2442be5ec458930b65b4a88a337263cde98e116a790b11a55ca5a0218e9fa8e0890b353cb74ac202151216808d12c651c29c6f2ae25e9590a25e5496e24c5188b32c1965b8a927e5885491714624cd30b705ba562c97a2be2f24acc49552a24cc298a716626c9a8a933652c69a5e4fc4592328e5d829c2029c8911fc2f57f1624cc2f97945c65880a9e28c94935216a185b8a7a5641816ca784890e52cad94340452d4711628c1cd6b1995042a58f0c742c29d5708527431c658a34cc31d3f1064a49a8d31622f48f09ba2e1434dc4dd5526651c5194b11e22e9c8a7a7e5b86392642c20d230931464884e5172f263c9f9760a34e49997913a4dc4888f2c507)))))))
(br 144
(br 97
(k 8 30 0xb715e26625d4b0c918450c11e928b112a8f97622e52d6d05b95e27cbb89714f1842dd174fc16e5059b2aae08ad97e04292e5ba165145e51d1434e49d852cb707945c539251622fc859962664fc5e8ab11250cb78952c21c44287b17624c458672724940ce5b92e29d2b045a86808308cb4dc0bb0e6d59670c25749a9512525049294f0f656ce08772c25dc4d91d2dc859452764dc9c98e11e55c58ccb18e2ec9b95113629c31d3323a40495aa609c8cb1163b94f4dc3d94332a12ca989517e2f44e93b48c2141ec9b17729e4f84191e47c54d6f2c60b6d585d88e13e3b8a88aa12e27c710bb1cc43843aae03b8ce4b9372461c44986f29e1f4a989d11e628c709b9390672ecc51161764a86928a2745895e16225d0b0c517626c5389710b26e50c9981b53f26eb18b8a3e53c554ca92e28258c4391d2bca11ab0f642c9d0b1a662ecb12dd07)
(br 133
(k 1 1 0xc9)
(br 142
(k 7 23 0x11712e5bc5dd4b18e04da9e5b87b1964f97927618e5f8bb1662ac64c65a4629e26c4b8bb156b585b8d31392f4a70a709b2965b91711a22c658b312e4282c48b9390ee1bca9a0e22c538b317e2ac9d8cb17634c4391e12331c558a707d4fc4dd6d176508398970da5546392f13653ca886911e2ad331632a6654bc8bb1395ac5f8a7a5e4ec808ab11e14b25e51ca99391561cd4f2a24ecbd1514ccaf14715b4bca307d19652d2b)
(k 8 38 0x1962fe4e41732b2c49673026949ca460fabc96327e5eca08a7a8e2ae9996d41c4bd1f27c2c56b0b14ac27c6594d28214747c4cc548658a918e2742187917a20e4d93327e4693e34c2d82109f25625a9e2825ad392dc296a78bd2721dc4d8612d615c2592b17e28e8f8a727e17827c45a0e29c87031c5b48b27cb5a0e4985b9562ee2aca38cb49453d530a5ad616e52ca993351c296a7a462c6338136b1a0e498bb9561075ad3f15729a958bf20c26e15299a0e27455891a5e4ac598bf12a29d0115d13e54c5394611f52c8f0ab13e3a82dd412ec13e8f89718e51ca793f2c255c9b89aa4a2f44990127229d3b2bc42917))))
(br 133
(k 1 0 0x0)
(br 156
(br 131
(br 137
(k 8 28 0x25c48c4395e28c4e854b160af5ecbd1924fc5448f06f2f66382a4991362f4a39251964985d88f18e8b88b854962504b0947246ce85fd5115e6184c8c310e23ca104b87f1266594126612e548bd16228c9f8832b61ec15eb393f26c59c2f16321c6bcbf93f25e5d84fd6355452c8f1014dc4e86f53f13f5648e99210a31c4787112e1fc2189f97a2964e8b22826bc9191723a1ec65d33284b705786f25e4a4498a913a3065b8c90f628c565332842a5510d216e3e84e9916042246513233a27e929170bb4bd410a5192474bd31465c5bcb191d2461128b8c208321c4b87d18e489890916ec2ce48b4a27413ab38a20412dca595923a48d5109122ed785048b8826282bc7d4042dc9185ea2e28c7108716e12e8b892a465888bb1616e4785d89297f27a28c58917266366b799655c47897ab652c458cda9ea384d9174fcd3)
(k 8 25 0x12330c48d5f1550c70b12bc6445886b26c388adac22a6a08c34953b15b2462bcb714b15e5554508b16e50854caf1fc2aa919a6276b38a092327a5bca394f1a652cc29672f66f4c08b187119251c28c7d0c29f8504c34dc18692a525c430ca131429e2b248c80a764a42a4a528a152c096f16ebd85552334cb894113d1862dcab942123564c511e998528c350c5ec618cb11627c1c5230504c327ca196f4cc4fc6f29e1869b8a09a60489a659c6294a2844790e1fd1715f1a614a91a5e0851170f65289f8af936619762640a72449b31c6586397a0c726d4f09b2c453c8b8a72dc22d4b0c31c41fca313b14e578488a196248cc085894e698388890fe136d787b146194698bd0fa2641e98a14a1ac14c6947d2c41e8690fe31525474292c389f94d644af92318a55ca58ba8c52ca5353b0c529ec089dac651c998c8ab21f4c2861a024dc59cc5a5e4a4b095528257551))
(br 139
(k 8 26 0x8b19625cb10a52ec4282eca3b222865f98d2de59c479653425c427ea1a7a4881ab2eaa196311e5bcb3b22488fe27ec09371632842be3f8b731c32c638b714223d330bf0a514926eb193d13a2fca796e55c4aca09a61a6488488e2a28215250b132c5e8c90de1625f8c72024cc47a760cb0ee4b92b18e1543386d1161fc9b93d17a2cc388bf16e274c5157062855c9d2dc972869599711e2ac9d82c5434fc4ac3f848a4a2c4538a6a7e16e8e93b0f65d81c4972464cc588b310e2ec8b0c51434fc5597e0c525ccb0a131cc30b7196494b8899a82244a9034d2b14554c9994a4dc6298927e4ed2f0c70cb08f1966394a624314ab0c53243152f17a2c46184b9760fa23c619671422ac851890258fa202a793d316698c716b1a6978abb3e13d294bb09712f34c730c730c6cd3311e27a2ad3f2dc1524c8a096e32cc694732e1543f9751161a62c8ab27a4fc274c5202276638bb2fd13)
(br 148
(k 7 28 0x5ec2a431c196d295e20c528adb0e2ec6296e50831d9d3225849797b176a085791e0c72ce979a60c8b125b86918a5ec69897a3a6a47126a1911045e8952c247418ec29d112a5847154416e5454f11e2ec6992e0674ac4d9511562545e98625e4dcce8c312a6a4a295515d504b09352f65f88e85f8cb2dc699451362ec9a9621322fc2fca322d132be50c585250bf4fc4f8a7)
(br 157
(k 7 29 0x544628d315251c9a92314a89849a9e18e8e8a11622cc5d89a92e1ec29e2fd2f2ce25c588bb2f657c9a90e09d4bd410c94cc5590125613324a544c71762fc8e9af151314c28b312f4ac21d55087404af125256618d594e5244f943)
(br 137
(br 99
(k 7 26 0x26c629510d65bcab9534bcc589790132c488fa2eca58a8a3a22c2a2244ab95b4bc4598532e52c5455323a142629322d6bd8978bb2969f8ab8bf9a62845d891504504504a8aba5141ac911764744594625e19634c9fa8252ca7869ad6564c088b4d42de5fc9fb1665cbd87f33a2ec4d9350d62c6aa8c54942dc9299216b2945d8af11d2dcc3064a5e32c4dc9788514234c9a89707123c619573165b85baf611ea595b17622d33)
(k 8 28 0xaa81bc9909926a2025285e9522c45d89b14226aa084da6e0b24e96e97857af612f0632bcb71461464c98a0e653c519922d6a98519550a34ac9a9471a65ec5d97e3064d4a3a7e15625625e998d32ce52cab8a092f13a2c4508851061c46489b4fc26d472dc294bb2a6bb82fc4dd6b2b628a1f43396e0c25d85b87d4fc504a10713152f2b2ae859c59cbb12a26c2dc770c628a294af26e0ee518528af2ac294694bc4997b12f474a99962d645834cab9321a626e5baba1ec4284ca7e324a58bb48c2dc48a4a1371165ac3d97e32cb382fd3f55ca59331362ec479861a655c3387f1921ecad8bb23a21491855caf15b34c9e869a462fca796e5ec504a311652c2fcc324a4385b85052b29e28c578b1ad621c459532de51ca895715657451d331369b88f17634c97))
(k 7 21 0x7727e16cbd95b1564d44d8c7296254a188b1762f43d89113313726655c958b313a5b8bf0c31372bcc72962ec31c8b26a5d46989ea8e17e31c91286a292505b942244ba94917652c699911625446ec605374fc2a2638439a62eca593f33a5d43ea5e13d31d2513750d1d))))))
(br 131
(br 137
(k 7 23 0x5041bd2f1922f4588ba98a16e30c80932714ce897b4a4944bd9707b0de296a39a60bd1863788311625c3dad632e5ed1708f5bc544b788f1874bcd288b9a631492a7a16b34c5644688312e1cc9485d29e13c9796e0ea6285b0cda8e5d861a4a336d18c5a7e52c4585945485d18a51c3989b5aca58c62ce4057b0bb4ecaf)
(k 8 28 0x504b709f04fa865d8c728e65c4182f89f2a42ec730b748c27c910a523c58d6f51450c7115931422e32ca0947146a28de27a6945da3e1753153b07126e3249b0ac89e3148f8693021f4b59772920e445d412ae286489531462765394711a2a54d04c9472025657b36265cb49752e258c6194d2825781864d9875ec528b111e34462a4a22e28262a5e09b6045094328a23d290bda52594ba94d27a284689012f25c4468b718147ca492f28aa78554555452024c8c91765c42bc5b9992ee55ca1a3e5d4a694117120263cad88f27e51cba94f28aacaa22922bcaa9513622149e89b0e24a44794d06f494d3))
(br 139
(k 8 28 0x302a68a117a2c44595302aa9a4686d1f4ba8958cb14a59c9f92f0cb23c534d351462842811c514971a62744593e2c418d3f18b23c5d4b1a5e5dca508b1c464c58a9a0812945f1792a410151579265430bb1964acb78c917a274458b114334c63937302a489b96f17a23cb89595942155d0e2a8a286264b89494045895d4f44ac978c710625c458bd162314a396517658c4bcb1aba56c9fa26202ab817655c9b9472565ecb719689a822ea44ca391d4ec1374ac5387711e0f247cbb10617cbd93f0bb1ac1cc5b039a8a6591303c976ab84ac9713a1ec398ce1572ecc72dc4598611e31c91)
(br 143
(k 8 23 0x17b18a32ca50e20cb27caf31c5582452525c495490c750429e57a6a2764744baee11d2764f8a795615e95977282a68638c512e3b892a6e25eab812e628552e22c43e9960fca088f1222a28e93b0c62ec638770f6214c30a094a2444792f146a185accb25e63cbb97b2be2143da2614a053156184a50fa4f43445e9322851d11d3325795d11d53c5659d0b4a3a1a289a4a125475810a12a215e588d153455c5da6a13e618a78614aa942664534b107a1b44286517a54432d3d47450dc52aeb88b892f5245fc979b72864acb8899504b7)
(k 8 30 0x1414dccb2de2cc9ead65b95b29253c9f86305b8d1091264478c913e63a4a0dea988e89f29c4fd3b0a51ec5585594711e20c5d8c92924ec3d975252a282ec05e27ab185b4041d96f0bb2bca52ba2023e8750a518e6552944c31c4c8d23240de5787b2445449f0b70b727a2c55128e53c5589e95e0204852dc48aa22bd1304296e389c533a4a444d971513142ecd319727ab794b47416e31c504a885d2ecd48bcaba5a4294751623251307b1c44fa6a1320c92dd0129c2bcae8bb09619c2b8b1152324478b58ba9761526599b38a34cae96e1363182ecb72ac0f627a9e16e9e8398c70b7404a890a48c4f8a7296a28638c54ec2c444cb73324ec4f8a718e3452514514aa4a5e2ae24a638bd12213c3d88f13e53c5397530c26457c8528a2749f8714aca6943))))))))
(br 105
(br 141
(br 137
(br 157
(k 5 20 0x428ae8a50912f45fd5128255cb390e474c709d5ac2fd350a094f21d8f15d1dc4b87b162354bd93f)
(br 103
(k 8 23 0x428fa0911f42bc5d2f4a08892d64d43496531e2045c820231cb72bc488488870522dc9497a0af5a52b1471a431d351025481f4af2e6224349a90b21d4429010c26548e8b92662042824d47d23aa888a1520e25789525657c5f93f06e114244b112e2146a8839723b831d470959465ec3d96912e5483cafa1cc5c854a6a20453051a7212a2c5472be23cc797912e2e46f0ae8a30f6a39791624bc4b8bf1022dca889c8b223c549352744ac589072be474b89512c24041f5790d64a4245551812e6554959074e451d350bd4bd45)
(br 91
(k 8 27 0xd10d1584852822c459d512aa16228c9f95108a504a68c20612f4bc9b902a1ec1f4671760c44c8a310a32ca906110a4e48f04c82b8fa1542585f146548a39721644e454a8a25c4084b9961326883c94a2728e98e0fa4d4bc91d2825455f03e95e5949d0478fa17c438cb1465ac2599f1dc1f4808d516918e2f45c8a310a0be3e95232c5a55f2b612cb285929635e9c93f1474d41f4428da11e5d89c8bb494152a3b0608f2a57704cd471765793a10a8ea0e0832f4bf)
(k 8 31 0x17a5cc5c89513628c5d8b12a2274c78bf03794a54426433a294e0a72314c589d12963cc70eea38bf863a5e56cbd9513025ccb7b6617319663af20bd1722754714618c52ca51965ec3b95b176355411392fe63d0710215b5756502a4bd31cc097b31e5ccb78772ca275771411329a8a78634ac1611225057f31c4d8bb1962c4b7a4a0478a951c198811722743898e62c5d97b2e656cb78771965f90e20e3d85945f86b18a5dcb388325662c3b89b51c6a87f1762c49994b13a41c4b0c70f6ab98306731e4e56b048a5e494db8bf2f64ac3babe2e69f897))))
(br 151
(k 6 33 0xaf1931666dcc68a72eaa798727e57ca596b17e274489393565bd2b2b623c6784841bd2953c588a293210a688cb2665e89494f2b623cbc96736e5bd570852428e89ca9245c639732ba5444d93b)
(br 142
(k 7 22 0x13312941cb49251070a38f24fca18638bb244244cf49416250c6390ea794d0cf2cc494c50a199e9996b4e410a1625ea7212a2f4611392cc4958d0a51d41c4c52f2555170a532c2446d1334042964e54f2f23142f54309c9268b9231396042bd330af32d2119d1431623445c8bd2aa8b9452029d84291718a22eb2867b0232cafa5616224a2cc5d8af2d21dca38a314e2e450d212a2489230bd4ac1ccb712531cbf)
(br 162
(k 8 29 0x4a50727216ea089d2ae29ca48bb16610e5882dd073440992f45893314f23267a8e0ee9189d0cea9e2f6aa96712e4885899614748cd11194fc5d808a544b2929176419390de83983246264678638ce274b71712aaa489196604c8870ae594ab9290ce12c499392a4b70b7354368913062ec5989494f2826789993904b53c1f4b129655c469491762cc9d04aa5268a0219e554948b357caf0af1262dc67858a0253c9a97e17e03e8c6404a589d316678a716628c2589f8d614eab83e9262944c8d12ce578cb4ac30ea39011365e42c8b32e657c9c9554ec2ec29491256256244bf0ce40467a8607d18145c9118127429aa3a322dace88b97624628e5898d2520fab8a0e2765984a45da8ebc8959175546343890a13a20c5d8bd2aab085d8999792862ed073441222f4678b32aa585472e22ec33d2b0b3a0e8b97327690859cad922164bc91729e2a4a495531cb9)
(br 168
(k 6 20 0x48c26628e48d072e6594af98129228e2aa67a722da948a398a4ecaf14a2cd4f0af18e5ccd899516634499a3256c5d943)
(br 187
(k 7 37 0xfa67820ec0a722646888f2ba5b41992951c51ccb07d6ac2dd732ae5942dc83a821474e4c7090a52c78b30cf52c17b2dd074cc2dd3f14718eb589f90748c4ac99abe4ecaf1072954f2161668b95b09b50c15e9581472f50753c2bd2b27e5489914616e4e87710a31c5d9724d45a519)
(k 8 28 0x51ca093b29a5254f08b8678af51c83aba162aa89fac2344a0a4a083a521a43e89129aa79612ea52467a024d44fc0a190e29c3aa0ea38b327e23c5b851caf122418839334042f50b13348c2aa5e97945c33c33c9155c24cab8af2fc2f53b53c504cb4842fcbb0bd96951c4889334e554478b320265cc493b2be48d390998af27e45c4cd2310720c4b867a0219e428cb2922d69c84aa76a78bb26c23d1905392134e59463d570ad9725b87d33c9c8a0a2e5244c8cb4ac2728393317604a92220c5d97e57c9f86f0f2214244a72e241c3f93345c4e5292562dcb693523252851c9f9010aa97229ccf09345c4052318a3444e4991011a44e5491964ed4f0b295224a9490110a29e245391321528b9492f433c838850ea4043f93513b4e4b0967292274ad93615e2e24e55d152314c1979252504ad9691023449a94a2ba4856d121464c7)))))))
(br 153
(br 131
(br 137
(k 8 27 0xaf0574bb2a42ac914bc1ed47076296278670851bc3f8c89456042bd7b0a932c4582a45595e23c9f8bb1dc51c9707f25e638345475942c6b28cb28e3149f95529a5cc4bd4145c23d7705493628c2a4ab16e2045888f18a1644199e0cb5c44d94d0ee122ce98116f594294b10c715657855a0216256c32d2f2de5949e94f29abba720a90a933c5d8b5af61d4af08528e9c85baee1ec2723e9792aa5dc62aca0b9215175a451c5b9732b6164458ab1762d669c4494f2722350118a5dc4084b0f645c9d05595e2ca0cb404478a52b2594af29e33c5d96e4fc97aa20ab5ad57)
(k 8 24 0x2f65584f14e214a68972c64e41d88328e19e48c9b1a24f416e604a927a2b25e8c50b21d42149d0915949a8bb2e45cca594310a978d98c09564e497aa20b9484aa93525e50cb295b2a2948a7a922021d46889932c2e4a50bb0bb0af05595e2d9222c4548b72b6918a3a2e2a2a7848c8b9224d8488b21122465d8b722e5e4948b1294a6845c9129e554b992f2522a433cbd58c5c48ba720ab2bccb0d122e24445ccf15255429d2f11e4e49494f20c51c5d8852742ac65a02a28ac85c99e274b587b27258c164b714b4bc2bca517634525))
(br 144
(k 5 20 0x16e32cb49412ba8b98f2725fcad94309da2eac85ca3a23c5192515e53c9592f)
(br 146
(k 7 23 0x16b4bc1acc744c63d590c7604a90ee25c19e22d130cf26ca194951c33cb90a528e13e524db9a714a2ecac8b30aa9392ae898b331ca199712e488898992c465889863ab65ad3f12f4ed5d23a2f657c6cccf4c462c9d94e152958d1)
(br 87
(k 7 29 0x63c27d570cb2326389b05769c69d3b11965cbb8b30339512ae57d132de554bb96329e32c9e8bb59c18448a3a0de538a2a9252d2f11306586344d2f31e54cab8d50762cc2d89b0830c648c9f2f662cbb9631135645d84fa761aaa794912316e28c8c96b4c426ccf27ea38318b740413227c1acb72be2ec62a2616ea788f0a2a266a867a621d44e51d16b4045994927e9492b)
(br 139
(k 8 24 0x808ab85349f27a6583890a2326a89e9620fa808c09322442d265a765494305293e5343396b0de1fc5c89114e33c5b8690b72f4504b89555d4465632869794926209798f4f426c8932c3e8b5aca1441f45e9aa14aa090112f16e589810a55242621c4d528e4bcc08b12e43b880a7616e2e49d0d50a94bc27ca192f214529322021962dccb8b10ee57d3125ea68b29473022742d98f2b248cb58354b929c5989718e2c43b8a524545054971163244978610915041c49d0bd1fc628b10bd18e2dc628a513a4ca2629ca1848a6207f2dc659af14e3b852ab225632cb5abe13e50c978970fe13e8987715619631ca19812021fd7f14e5644e936262a4832c6396b17625c4c4a5136898b314e262a49554ec1221e53133d390a509d8488b12f53925e554a686d0c24c8bb1962e51d)
(k 7 26 0x5e82763164ec4e8aba9614c628d11222593e1ac4589b13b53c5ca2613b57ca7a625ac8c84d83b97a3143485b1626794951c9f823c2a53b0d614a6589ea46344a48b916652cc714e2a255c0860be23c890fe4f99613ead8b91451345ad9b0ce1525d83e95648c4e8b3292474a596e978a68bd27295943))))))
(br 131
(k 8 29 0x2c44a97a4042c89c8e2a78c719e1742d8a711e1a46a8a306306119e0ac1e8a311e404ac97a25c5d8a718e17a4e52324429e48aae15d18a5791216724a488b11dc33c9d15730213c6a9230af19e8e87312e29c0c25cc7126a4a4918730ba1223385528e09d51d5d0d5162c09721ec26c3598e172518c511e4984988e86f13a23d7320411724d1d15e5b82724a54f22e589250fe1a4a088932c2f492858b0226a6586912250444844aba25c6a89d14b3145d9571b409e5e81e97219e3988f12e172538bb0bd45c244c70af2dc2bc3e92a14f2bccb1013554509d0af2c46288717645c458578a32f43143b94b11e25c4087b10e22c8b8c71764d8a3a4a3c81f42452f2f4c798126a55c9f8a3a526344e8af11e1ac33cab88f2526284184195e3b8a5aaa04995e5e8c518e33c9b0a79229c89799629e58d010b92eca9)
(k 8 36 0x26c62851cae9592029d9432aac398f29e5aca99932c64fc3f89513a13653a2e2cc32c8f09b25c3555709d9aa5f863a1628a31cab89527e2744388f14e2fc8589724c1368090b2ac2324bca698f2c253d3b0e6234309552d620ca9962122678929460bf3552b16e04899e4ac948870feab86f29e2fc245232862c497842cb71170ce4ac948c5302548ab1221d44d8b127633c930b710b224c094b02b96e3993b2461bc3f88b1662ac4d97a2764bca308b9526385b93a5c816e5a4a69552a61ecc19012c4b189b45c9f88f18e0f25e89125622c5c8cf1468e8c194b31a4a4bc94731e4ecce8752ea1bc5d91920225e6a8a3aba4e4af))))
(br 99
(br 144
(br 131
(br 101
(k 5 20 0x13e5488b53cb5933282494284610a90cc94256cb78972dd4514e54c6d9172161ec49856902176628bd)
(br 142
(k 5 12 0x2dc6196d07d0b7284bd14e17a568690bd2e4408a592220242951)
(br 98
(k 5 20 0x2e47f08a1dc3c9524e44d95516e23c4084b0b22344586f0ea29e4e861)
(k 8 31 0x2b4cf04f94126e5b499ab21841f5672522bc47ccf06153c1d48311f2b42b5790af4d427cbb145164b909d1e42e45493623c4e4aa8bb12e1b64d88f0f22b44089310a244a102968d93f58cc09b331236cad88f26a5554f16d404ac88093a29e9c84e4a115a4044093613a2c85793e2ecb715709d47c5089b0ea694b690b1596d424da13240548b397241ac6a79252c26449195514623c538929611e4252a79792461c84d93e32456891a021521e9a51894e45090b176214ac84d2325e829e8f93a28a28a4794d2a619c9f929139274a798323e22c5c88d94e5084ea160c63a8809391c411f0e4b718113c338bb0d21d44587b58c4fc9105509729c3893955c274a796311657834847a1656853c610ce33c5153526c2ae8591f28a4cc9b8af27226ca994f21413e11cb936a5c4d090119e29c478c689d2443b89b18f2bcbb979464274498bb14e5043b97728a2bd510c69225e82ec9117a2e44b89b5b4c3))))
(br 133
(k 7 26 0x5c836c9d2dc12e8f898941494549733425e4a89612524bcad12326c2dc9494216e494bd0b75b415a9784293f2e430c570ad5fc495574ec2e4274c316e4649190e064b1a1d5252444bc9d85e81ba76928b713e276b19460561f4949792a228cae8a71165645d52524652cb08b70ada4a12250986276ab88723c30c47cc90c349491a3629a236a392f5141d44f98a18616e97a0215248ccb)
(br 141
(k 8 31 0x15d2dd2f13a63c9f9333668f8db27618a6780f4b71064ed47136276489c115a0a38a953c378a70fa296b094d10a57aa20a095e5b8915145d8a7a7209126e57b1214e45cc496d0ea22c419331764e5a51553241a4a29232725553514734a5549a8ad56c3242e49c89b1926542bc4b8a914e418ad53c3a97926a24525099a7626c2e45ea8222c585252f2266918cb0a92dc6795d46457436c9796d15a1a43a8a70caa465e97f28ea78cf1164cc8ca020a0a9e5b9352762445389b0c92c65b44d8a72ee23d1914f4dc2e4bd0ad2bc544cf14f1365089d9a71e42dd390752762b523057a6ea285ba0216e4cd1730c26e12ea794b2724a4b70518f262850a661372dcc314e13f2dc6291a2525689b8d22045549103e9921e5511724ed1d)
(br 139
(k 7 21 0xbd15a13913a508989454bc9297315b2e64cc9797217a2ed192465b824cb72a64cca698613f11d4bc6124630d6d09f1929d89784f8c33162b49d8978fa9886197622c56c26d3f4944c5ab18353c4748732610a30d6f13317a8091e2c65b42e52547c2325d87b0fe4bcc588b2762769288d1521d4b593918aab8928a92ba554ac96329e514498a11722349c96d0c24743a8ad24408b184a115a2a4276cf8ce1e4c994f2de55ccb)
(br 97
(k 6 22 0x23e0c91aca79452825849cad64dc8082844193f55c8e9632d625ca69b64944c48097656cb72760b926223e9a93a4a4809372c21a49c95a29a678bd11f4644889b)
(k 8 32 0x13a4c423e4c461146234ac9371364a44e8a7a8e27c6d95b2dc5684ea8a14c28c8b0de29cb927213e65861ccb1e448c53d4d09d494978690f232c9c9514cc47813e6d86b2825b9532c65ac0ba2348f8ad1161cc53a9e23e999412a6658c6a9a152928b188f2466284597a24a1a14bcb586917a33d4f11616e30892a8e1d451c8f11948c60d4d52c53c4f85ac5313e5043495a1bc5389b2741d4509462c60fe5b43491952c3a95312f48c4bca31165c89787d27e29c4e96b08b5c5452725786594f07919697a3a0ab8a899633d4f2bc5d87511a2f427cad13165c26ca70d229e4386f29a22c26654a3228c9c854a4a2041f4c90cbac6554a992919748c2995b15a1bc5388b1761d44d92f2e417a978509968e90a0c24649b89d27e504a6856a4a24c648a30af4bc37a760a923c9995d26e4644c4298db0ea62445a3e49491))))))
(br 156
(br 137
(k 8 25 0x5cca894b276624bd8a6aaa5846cd5b15b3245552507d29a5048e8a52ce5a49d8c353c33aa0b3614133c5283b8cf28a5b8bf15e282498cb1551426d8b295d29ec48b999b28c2dd1d4dc30c5493f11e1fc6d86f28210aa88cb0a924c33c8e9690ee544498929412a236c4c89327ec094519630cb714f28224cc188f2961a49d8c307d2459b0b72bd07067955122474528ad17e30cc09af4dcb3ad60a093f3465ac605af65c998a0a4a5a45296e2d6cf97f29e244545671691b6494518bd1266588f17e4ec674a29671961a45f88f27638a8e0a1674a79010da2b4488404a297a32cd49b92a4b08549291429d94113a4cd2f0af0a121c678a30fa12633d5104394a33c3a8e21512a5bd0792dc8e98a20e1414bc509a732e4a49997720e36d732ce142a3899996282a88978ca4ed35)
(br 128
(k 7 21 0x45c918aa8fe29e5ccc095e1865b8af8ee704518af9490db2bc57ca09472c22665cca517353ca49652ba5b85256945c2a4295735fc29c57857a8253cae8a3af616e838e0a2e1bc9914f03babe53cb730c1c1292af94a24cbd8cb2ca36c4dcc31fc26457ca513a4882dcaf28c16e504c594b186584a494f2bc3699ea2856830c7f2bcb996554456c919172ce4fc978cb1522feb98284af15256c3d8773822cc388cb13226c7f33a59589)
(k 8 22 0x122a393f0b097a594295491962b45140fd1d2845ec26c5397a2ccb28599422b4658fe12226c266af94257845c99a3a17c584c327e2665786d0a22b4b704895e0fe6193a2ce6bc4898519607930630c5f8cf122a2b3a3885b861a8aa0a6e28e14951cc08b7312555370a125e27461ab65a46752953c136a49c116e1c5510c0a3a544c526a15e284489650ce94f1064fc978a526a314af504a89522820f4949614ec554b294b1234ccc195b038abe6bc48ca91921bc244a51264789dac62c6a882a55f36c2922529d936a78b194f45c2be504569866bc5054f1c1294b70af2be6288b8e095e3f82bcc50de6246195f26a1dc299510fe5c4ad8b74fc30c9a8b733c2844897d0fe2643792324a192c58db1261368b85096e29ad786185096eb38a4aa229e62a3a28a2bc294c50cf26c1e51d28d07)))
(br 84
(br 137
(br 180
(k 7 16 0x5f8838b70b7494830532b42b4a08208a78851f434a8e4c84d5635ec204abaaa28e204b195513625c4985ba4a678a511914f1849986910a494911652ec0fa418468c236c528bb19e2383399628a6485b8408a51f4c48ad10a4fc204450db14c438c912659501)
(k 8 24 0x58c579773022b44c865a8e23c544578834cc4cc9b88717c2bc644cf41c4dc56c8f4d47045e8fe0cb36cbf13315551cb28bf5d451499a760b71b6714a595b31e51c9a8a393a315414fc5ac6742f5972da6244c8b89474dd45099ae6a68a394d30a6245512969c4a5771454fc20cc51515d49da9e16d5ac264a6a8e154528bb1922449da3e0bd20c488e2a024ec4e8c908312251c529011925aca68bf5445e4c51514d44ed1905b9322fd91176694998569969785dca392f2765b4408a512629a4ca9e5044a4bdaca0b920cc51a1202c4859541244a8856d6564406d1916314f15e26c5f93f4045452f2761022649114a238aaa6a133404cb176ae825d3326a4ec5e8a519e24525))
(br 157
(k 7 26 0x4cc095412444796722e4d46289d29e4a458ca39061268f9251415a414841af22ba122339022322aa5793531253ca69252ba132b182f5412e414834af2122408c2147464b484c902c882e89b1225d8949252b426aa89921195443c94f19223c658851021f4a51512ea574a68b1a823242668ca8a2e49a9251c4514a1)
(k 8 28 0x14f0eeaba02274a89812f608555c599470ce2f42e4914dc53d330e4a5e41ca78bf0e20d68c91726e658a8a46106c494d08c922b28b28b72854502c642ccb16656cbd8c917a48ca551448d072ba45cb294d5d451d250933022851f16311f2b4648bb2aa31453c488c9184a392f3225448089792932c4c9195a432c8b90724629e9b88baca28a6794d1015a4245252a23249b1734d440441d19246294a696d10e33c28e33cb499d1235ed010e220ed886b2be58c598c5080a0e5951908d284a885d13f625291072b4488b683ea8a234498a79325345085454f504538ad2ba978594a78db19e24c4d8b325e808404e0a8aa384c8b71742656d1450fa2f563033d7b5155514548c244a7a0e32cc48ad4dc504419811475e4aa8c52ea5a494891a0e5c8505472d62944e8db27e5d4b193329a8f8a3a6a28217aa3891494af)))
(br 162
(br 66
(br 128
(k 7 28 0x1bca3857c0fa9b86888e41caf5ecb487f06221c478d795719ea78a79472be9f8c92dc5ecb30b747445867452b321c4688691322443da6629e6f4aba2e2f62bca711d13226ea3aa20932bc26ca716e8c88b93f42c132de95f4bc5d85b899abe1612dca4a5e45c1fcbb0ca29c2951904ca5e8589332c22622c599172844891d2d242c8c95117629d65)
(br 131
(k 6 17 0xad93327e584bc893184388d113320c0c28e96e2c62e248aca1068c868868932a88b093a15f66cbb0d116e5c4a890b17a1c529)
(k 8 35 0x1232e2057c5189711a4643589d184ab9736746598d2ce2cc53c604c923a6342dd5714e50a6e2329d92f09195f1329b84d27658c65a160a133229ca393f17a6953759457cd1584186b08b3051464a396b544232a3a66276b483241845288eb120ce288c193a5b86909b2643d86514e55c0ce5091a42c8c8659a21c4a8a6e0ce9d9695e43443d08ea6e0b75e44e951324b48b228e21624c2cd1917a26cb986b0fa63c38839352594a6a6e674b48a122e488999232f2418a78bcaca30cb893f0c929e55c8c93f122a691d1514ec53ca39a22664dd9d1373323249f88f58419c4c9960cb2dd2f44c0ba5ecb28972465ccaa96e30c8595f14a232418bd1d954459d3f4a460c64848a1623c5ed5f06133c1751719653c4653304a56c9f8244a15943069b93a048b1257cb993338259cbc9612ca69537544419295244bcbb)))
(k 8 32 0x99099137185012e22e44043257b5843b8648bd8b727e4d4a0a9a508aeb7a10153c710211921892f0c94ec58ca794715e4049790607a1924baca13230c648a50ce1ecb690b10b24c9f88f2aa5245e94f1364ecc48a111a1170b24ec8c9321a2a68528d61325187709d1f428ca11556f4478c21462e46795f0991fc8e89b11e53c998618ee284971010508a511928c2943b932c08c223cb288d0d42a2c09655d450480893142624b895115d4ec7125e488578185014dc9f93b0712849a98125e545a51012be5c441c80899284b08d12824745b8a4a5e4a49aa96033651c010faa883db422749116e4a4bc8711475846882eae23023c9a523a308b091929252caa9075752309185d2445e89da9a5d8cb))
(k 8 28 0x266a38b09474ec3257f09130c4950713b26a0e25254f32260c97ac6187294810c32844dc9da8228e4d49297144c55c4986795f2ee5792f09128eb88c927e5248fa322ca5249a9192ec6448c8428a106d0104da765c5231410d144c12e59d63264a58bba7e17aaa975192232a38998898d1296174b28516c4648cb5c44dd4f1192ec44d2f1132ca3c8a392f2f247c852b625e8e8a790726e918adb1210a324b996d2ca51c1a2a393253caa848aba474629894ec2442ed2f2461229f848a761e44ed0726e32cad0afb0248d610858871926c4b298513a5d49114e60cab96d18a5e44b95d20e47cb193726616d464ba8ad2f255462a76a48ad96126e5b49d91917621465a9a2261fcab94927656c97a6aa8929)))))
(br 131
(br 137
(k 7 19 0x648618ad8da5456928a16ea584eaae10ea382dcc35042825b84518a284b39520af59c370c30c357c8b13f28c30c54922152214618429425bc1529fa725442848b09d1dc2dc3708d244db0db24a3f85ba6612955c9d9332725fc5b8f615e2dcd1)
(k 8 31 0xaf0c7810eaf91e11ea193526c318a72fe2bcab82bc9d17a1623b8570c626c688a712e5fd1915f354c30d551c354a90d52ce468a308f1ec5c89096b4fc2bc7f11727e528bf84eabe30c4845092e12ec78b0a82344479b614a48ccb514b78c7a3e1222a4588528a915e26d410ae59c99821d5d2a24e47b28a0c24785306d8a295e504929692742bd5111947c528ad0a506350c850912fe9c9861192bcd1052abe1ec6188d13615edb94e1862845e87715a2bcaa9472022a4529391462153f13f24a5045288545d3b011e9c9af30cbc9630a563c524d52e64845e87f10e2a4658a39670c317a9989d12e52c9195e345452de47cb704885b89123c2f47f14636c23c5f13f68d392da31430d8f1a327e908afb2a14e9484fd21246b5811e4292130d510a89865784a5215e4688428914951d))
(br 139
(k 8 35 0x63c9723a32c5e86f50c8f0cb0c317a634ae83f8d55145994d2aa32cc08b12d620260ca50648bd0ee32c3796b16621d452aa47a72af8c7ab614aa09472ae19b16261a465bc29a474b0a8655464a7e11d30c65a4a1924e52f11a17a32ca39412ee4bcab96324649521143163484c5030c50a92604b286f1222346aa8a4e8a1890a8ab684b8b12da30d3b0a51965f84fc274971625b45695724a5045fa864ec30d212e42fcb795f18a4bcb691d4ac4ec6588517a284478a713f2e4a9)
(k 8 32 0x1672a4428429364ac3486310e5244e83c8a51bc488528a129c29462a76484484b90bf1728c85556736e63c9a96d2c2266a489cad62cc958c7830a264d4909612922854112b52c5c84d8b14ec1bd1914131459cbf2bc0de5781bd73162464c295b3225b4a888524258421d552965b93b0c62cca48a75741012bc5088f1bc33841a563145495723229825665a8a68a5e22ca192512e03091e354af23a324529b6097aa28e93b24a50d231860de354b389513a2bc2825787b36c24a9095a1fc2bc9701eca913a5f9164cc6884b98628e518cb05293a6042886d1025b43f8a10774848c8a085514a208d12dc2dc43865a763452f015230a26284a3a821bc408b126659c9788b1a22f4648289861525b89723c1863453b2264ac949432151f))))))))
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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1.H1 := by
  intro c p hlo hhi hc hr hb hs h3 h16
  have h1 : 111 ≤ p := hlo
  have h2 : p ≤ 111 := hhi
  have hp : p = 110 + 1 := by omega
  subst hp
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact one_case (by decide) closedAll.1 (fact_or (redAt hr) (redAt (p := 112) (hq (113, 0) (by decide)))) (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt hb) (blueAt (p := 118) (hq (119, 1) (by decide)))) (blueAt (p := 116) (hq (117, 1) (by decide)))) (blueAt (p := 135) (hq (136, 1) (by decide)))) (blueAt (p := 117) (hq (118, 1) (by decide)))) (blueAt (p := 129) (hq (130, 1) (by decide)))) (blueAt (p := 132) (hq (133, 1) (by decide)))) (blueAt (p := 105) (hq (106, 1) (by decide)))) hs h3 h16
  · exact one_case (by decide) closedAll.2 (fact_or (redAt hr) (redAt (p := 130) (hq (131, 0) (by decide)))) (fact_or (fact_or (fact_or (blueAt hb) (blueAt (p := 118) (hq (119, 1) (by decide)))) (blueAt (p := 116) (hq (117, 1) (by decide)))) (blueAt (p := 112) (hq (113, 1) (by decide)))) hs h3 h16

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1.H1 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1.result
