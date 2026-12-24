import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H1.R1.H4.R1.H4.R1.H2`: the innermost unequal reflection pair
is p = 108, the pairs inside p are folded, and 8 more cell(s) are fixed.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
The reflection step (`foldM`) reverses every lane.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2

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
theorem closed107 : ClosedState 108 238 ((Nat.lor (Nat.shiftLeft 1 107) (Nat.shiftLeft 1 103)), (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 130) (Nat.shiftLeft 1 115)) (Nat.shiftLeft 1 117)) (Nat.shiftLeft 1 113)) (Nat.shiftLeft 1 109)) (Nat.shiftLeft 1 131)) (Nat.shiftLeft 1 135)) (Nat.shiftLeft 1 139))) :=
(br 118
(br 114
(k 9 27 0x558615415ed2f68c52cb5a6a146a796664cc185752f5cc28c4313514631a3649c418930a31412cc5e95251c24c54a5612f25620ca129224c9c8ab48c61a32166a188d88d9422942ecad29650c419233440a32a4bb2462b4598bd196948468498bd2ca1669687b063cb4a968d83d9562044c8b51062a62d4bb2842365d91e1252a440935147156509468c81768c8b7a3648ca14844849194b16aa18a1a625342a4d502b5250f65d4b094329a1bc3c98611a5d8194bb28428519345130cb1332a49091343422c25e618458bb4dc9687b0508d10f69b92921a30c968c520c4989b09387b30c29957126558408d121a4ba762cc164c29732522043c8990ca2249c85a82eca14dc2d44489925a41a5e1762d52703c96a24c4b413641a6e354a113722449c5095612f0a6475372653b0458569429b93b14626c4b8ab56ccb23216a1ec1362ed6318c2985481ec514ad4dcb99421422d89c91216a3285a932598318b51bc5049b89f1363c8204bb25c3982d45493918aa094629a142a291d2424e4519292621762a415c91272a093b2ac3662d45496664ca1859ae61f42f4650de1e42a4a1aaa1324b85198a1422ccab0a13452d14f1522ecab93916b26e16a2a54f0ca2ac9c96614228c688c61762ac518e60e6c1a328d898864d3b0b53544789da3618746c9da869681955549c2454709fa8e0b52ed272f624eb595f0d14c49691b465130244ab2a42945685594244c6a90a1942a46f04c98a4187909925c264598264ab14ca182789744cb595b1414ec2ac5b0ab18c2248c8d62ba4ec832d41561683290a2cc9491b28c28c46c399292a49b0972f42ac930bf9563142da4495215a8c883136344c348d11)
(br 102
(k 9 25 0xb307f13f5142f51b2d22445180feb0942089284a314161452c9d9061bc649662be5ba5a0a14b4648a349c4ac648774944b49fa3a1352e44d85c845a6e2143f92d284548b712b17258413a8ca5e09929e99937284bb09d0a1464a313325e9491f0969530a0a5e324b74cc3f8bb2525985987707d04d92e1e5372f40fa5991a17222c6484c57b08512916c4dc8f9316146526a5984d8bd152998c52844dc5396a0b29555849a8b532a5989b08625c2d47352c2f44cca11662d42cd1f4642de4bca789b8b32d4a5919284bb054a822dc0450da6294d0814f51f2322324c96a26a1612aa5a9292048c9551321a43e87b11a2248c8ce17c43a9610aae89a98a1b423c5a94e0810811a43696a2349495210a2825a91d25225e8c9352cca128d1b0284b528c56cb309697526a28c3b9425d85c8b54ac284990971667482d4959464a45d96e2821cc0de52ca127a5d8978598584852d49e84f98a1424b8e9504a346c4ac264534bd1425d84bca116616651a368c88c92f29620c938971322dcc944d0912b15f24e4ad4b48c14646c54a5a6149582669b89a97630aca9191351145385daca50828251851a328d92d13211d584a12de4dc26e408992ecb5023e51a365a9520892d4b701a923a4387b46ca125a5198a8481acb1946918424979492762549287328a4dc8f923266464b3325210b92560519425992b12e5a52d2e61dc25a4c42845a8734644d9764dc9580da26e5048e9555ec5d8430c63d9632665089716a26c54a3615522627494949081135282b991314152c4189d0814a4b32565084a54125c4652d04cd1b0a586d46c8106544ca12d4a31334e42cc25a469725b8509d284852d2324515)
(br 132
(br 93
(k 10 21 0xb5854ccb03da9a4cc21a963c8398d62b29c9210016a988f12e409964a45592d0b54e4a314d16a61a4e2dcb08284464bd028519252c2902418711361cc13a54cb5041aa6939370334849493228c3e8074b30e65682445a9064b82d6285192cc2e9630ee25ca98792e449c25a5b429690a925a88f2525087d12d2e49e9410b925a584b5242234348932642e4ad07706328c4697d11e2e42c94214930a08f595215845c9151042d44c8ad2fa484ba8f222a06616cb508f2e4a90cb04093a4c8275531e4569352f51905a85c9962f441a3286a66979110b19370935eca10a152c285650a11194bc284970979025a9960ad0bda3208119cb52529785692f18ca11564b4a30978932845196e2422d410251a5e4c8515372322d4969314e425e3c9190c352c9e88c8d65e85687d0a4a5e2f41469796a8c897a6e4f4968ab2a46e85688e99619654cb1a5e4b430d4b0d65c82d53d2ca0b54f4c307924c4f46b0b51372852f0790c32d5210a092d2845492928d114ac15a0f22e4aa9350d648451a326596513d2425588511a16608d1192cc4f2a64cca7a5e0c62e8a09192662e4989552963c88c85544150453d1d266519422e653c9085d222214b28ab2a42e6146979590ba12f2044c93126aa59ab16614690851b3a1464858f2849b84f4ad26e0a128d550a12cc98839972888509211dc2643c8a11194bc1fd4b0a11324cc4ba422cc25c4fcb31ac2cc3184712e23ca332cb51ba0d6266174970a104c89d25e5aa323c8b189794227a998509669b82ccb552c6e97a8d85684e834953284b28bd10a106a596a1424cc9489892923252cb75045048692e2ac0b516c9a852c909352d43d8936044d57312e2acad132518464b54b41650312b43988d5044c8830e2b0856a924c49e90d0568a08ca0ca2b49585d23ca121a264b5028573454a989705baca1ccbd1530a1524585730baac2b286053f266504bd25a1069396a1152f57d4652f09312d12b2842443d8478b516d1907b25c4b4994bcb90244b52825e8ad172234558b980cd350974bc5cd3f46416a4aca2aa666cbba963221325c9564a411c4bca998f2d49f8ba854a5e21565504a146c11c172388a90772845053d2d4428990fa12b11b504b528a568284b51451f52d12d16a2b4bd44513)
(br 84
(k 10 22 0xa14b4e922c0e91ccc356c11a618b718a3245a8d654c1cc4ac4598613e998b511e325271112663a4a98fe17a25e3a92b25c0e94cd5b0b918622a4ba5614230c8b2a64fc64926133119284bb9532d4888b09d2282a2899a1a40812cb51cc969864a4628dd12e23ca30519420bd28a969d23746493609b4cca588f899a964448b29e54ca39291861422342d47313316a458459929787f26e045a66978c32a647d3f0d6598518598af823d2d141434554a124e4a45b28d5b19246418616cad17a264968b319225c242509d2a582b44cc9714625a93ab64649309312716c3f94b16a030c888934fc46963584812524b4a31924cd2b44c1133145aa22256222958510eaa084525247453d6103aa829f98a3748c946146398b3045913444c3111126ab851aa60c528c4295152c0b5222518b94acb70a092e28d4d2ac46423ca98e912f1d25082d8bd03895a4288c9426488f8f227a6e93610a458b916e3145a91305cd2906284c8e2a593d47c4fc55c6290d1e48518344426d211cc18a8f91111f0b54445b0b5a224b91944c242629425580844b82587544416c9f11e0ea42a82282aa91d0389512b413347c8891205f11cad0999125544ccad66421565504444c196b0888d22224382da3e05510a4e51105f47c3c956a0866c4b8998b6a092755c2155325e628428214ab3140ecad52cb5088a821128696e1414fc15a2964cd2b13653c870ec14147c909115840ce1d4388975043691155410436a5e408a0956234474b72847482ad2b23a47c47d5708108f214b515a2a26285ba9e12b52c2d654d2b2d4a13740821123888109987604519c3a87112f1b4a9902508155534412664bc38942348992d47489995a8c9461551110890fe518a587f21c204855ac28c3791354c1996a0948fe26e9095a0872b54b10a54c23e56a264bc0ea5a8a082d96a4094625e44cb91550754dce92842d68f81fc870e62d4ad0a1214c908523e464dd05b0b72964286e889484509130b9444ab2cd1b)
(k 10 22 0xa491104b85147c5051126a8d88f91a4b45b847d1b085444278b725a11e16c504ad09e2dc96844c5b1e44442de4291146c5ba7a25a29a46d410ad27d2118d63042a36a9888847d39165161296a091d6445048d224408a085052b24e5152f16e11251511097434204992a628a4346b05095aa58444892ad130909120651321d43487118a4346e8a21b4851024545cc3686e94107121c3492e2dc4c88e9160a24284589752c1b44bd3523a505270510aa8ce5cc104439530fe10e34893aea05a9618c0a219c4711e21d870a597549c5ac3199b10e8a93316c19c2293325c812844ccc8882939c918f6dc63116a08991ba55425e22c891ba31456a9615627c4090a30a05116c852a625c19c1b08714152c3b2b2508204892669c81832056115a1c43ca96214438632b225c535334551f46ca303496e28a24e27cab2de5ed1107104a37454cac82895914b484359535051f05651f1e4504428a22c63592155c0510b61a48c8c6564890da27ca312108a19cac9551222e49ba222f51b13f00c6b98b75048946caf95308952c96a5e08511b25aad912998474a08f258c9091122c7302664552f2722d9461bc9b95313208ca5e458259132a65187f52c358ab0631422d611f5ac379161fc5690e13228442ae625eab8b985ad4b0b65088528c5acbd09e88aad64cc9f8a5aa68f8a9aee5bc534bd26a4bd130a582f54b19c458ab11f4e4518192641e9150672146b46c27a1422b29c92f4dc215310a0a5e8a88aaaa8d92d444b30b5a2223c508910a32644440a3435334bca98ab2cc5b9061272b4133256af840a9649d2f28c5582144552b08b52c52c5b24e4dd2f04e88f2b51328422c3f9721164ac910558c8a6e2e52713f1734aca34444cc9388b13323c0d2959469c98626e26e2e48a89b98628c13c812a6515851191463982fe45a32ac88c92e119292a98a99592d69a93d0b6a924f57d0ac9864d53749c4fc5c86195654d4105085098654d2f12726e488ab2629689f9450b0a9224e98861a325149d26a5bca08cda6e2ad210a32c60334bc2893d2be25c144b293f27a514a30ce5658315605122c4bd371721463992d1566183469796660c274c3156cd8c7a4e06d16624e40a9a30c4886f1562dc04e9786f0664baa614618328ca9afa2e4488c19422cc61851a4e2dc28cb09164e54147c28c2851d03cb0aa5921050a3aac8a68a68a31ccc305090e0cc6185ac8928c9683c8afa9624553242a0814d205852b22748689928c6453d23a4852710d4d461428aac92124ea588f921524a08a0a7a192868b995305658158452c8a97249c9c84a4344ba3209630ca29531224846dd4b4b52f0795bd330c30475212965087927a2d64c9162b223a9e8b0a424b89b8634bc4cd530b094518c3a83f93209c957296c891225c18c8504a558690991e4296a090214110a52d6114123c9a8a59270fea9896941514a128d2b0489661e41cd7313d1740672254128c28d890a3474282939391850a32cc3389395526a146339391874c47304ca625059b14d5bd4b23a14f644ab96f0359321322085d040a82518911cd3d54c2aa4c8a08ab116264a68f247454c2ad4128c54c8e8baac8cd8568c629e5191d21c15b58cc98c6908aa86915522a518b186952cac8a88911465642a29aa96a98b2a220969b84fc3595325c0732dc870f25683995632251a821334fc318ab32654c5194122a22aaba3ac18282cd9351350512c6a5b0a0ec7313f10e59816ca114f52c4483692e4e4a308f2aa55cb183587954c1b4a316626a5054b22aac83c8aa94b54d6f5dc12eb9862931142a583a93118a10e5090d28c2e6398b33242ccb985988b52ca08408508816148694612849c2851550462cb997f0c666c17a50a2a2cd191734e42ccb99632a62a63ca96ac8ab8b34dd2f46ccb)))
(k 9 28 0x13a1ac2145d13d09e968a113d1429484892d5642a5253844b49e8949426885acbf98b32660d2f2e68c8a1963444264558910f61454a42151d1ba564aa86ea32a9832ce11a24ec508660429c234450aa621823a70aa6c182dce110a2f4568b91a23184649c9c24a42149d0e24c4ac9374cc565630b92c65651117550c790330dd16a2ac5caa646497a960a91dc215110b54c4195251432221dc658332661962e95a4642b4428cb25a978dd1429089518306e877214ac891172b289993f4bc8c85948f23a464889215947f08f10c238970de2aca10709114fc9596328611e1dd6f07709d23d2f050aca5594b6e407760d6f0775dca98070a14bc9fb3a13f5949787e1114fca195325ed58091384a1266275512425140f27090ac08b791163c4fc2852f11126a3448528ab9810a2d4b489108f484e1266b797f1a24445b85ba5e9687b17a4ed13166070a261c2a588712a5c8709524a4979211423a46891145493844c4f5612d4568970ac8f22cc2d53d4644284bcb50ad44ca8923131023d111320f26583ba5e0864a976282439130772329896a22253c9e95551432c25e65865ab2232889764f5392468d972032cbb2e42e52f1568d9132464a49d01dc8ca5e4e9c211b4649980b325e5a84bcb54dc4da2254c13d4dd112ca4284dd112ac2d4a0a762264685593b4e45ea361c2998dd0564530e644459a368c97626644d2912e0b546d272a416a133294568a08b51bc2d42cd114dc3849707322655a361330ee8da32374bb246908891d23250d05d8dd24652ca192b142444a9011d1552a511272868cb0d2454bb2461352ec50a324c4a59132d494a364b4448911d2344a3))))
(br 143
(k 10 27 0x1514d4a385b53528a1a43789a8b491a4e4bd0f2968b293b2ee53ca28288f28c8525351365f8316a39a125c4684b89528a4dc6f0972042353514526a2c4bf5042765f89b8aa26d7114109728244c9da6a604ae825cae89522cd485f15d4ed890a726e17c9d939464c943427aae81922d9415a4464a095155c55d370da2fd0d12205e98132463c6494a14e9aa1aa283982950d464ad42c4f53125214a053a32ab9414f4689630ad1570a5144970e6274a095d5946cd4d464428344a52fc4a8575331332765384a83ca8aa0826ca54e49b8b28811121951913f2dcc91374a50d04d51b4dd130a2a1a15727e869332365e9194b52104cc8d14f524a88b194e03bac6af91b27e29225445a666482464094627c4f48b30e25c83026d3348cbf15f5cc55ca68a782ca9a8af22c4bc999613026248108b27d5729417c38a3626611a8d96213d2344e899838a9e2c453aae1168d9920de29cad4650d016d5ac61a1a4cc8d1229a8690ea25e46cb116527412a9aac2564a6a5a8a84551b27a4dc8c81929e9372325ea429391d12d04f894932505131525ecaba6a2f44b53f03586482653524a4ba368986ea7655c93a4222c4d9332562568e9150a924e53431a146262ab8c946c49d514d4b48dd095535410a147492864844c9ba362bc236a893b1061525f98d4fd4124a52491a8a26a12e4d4a91ba49c3491d4cc5045249a8bd0bd97a64a36ae83244f96949c6ea562563249a83997e14f27e91ac246d150af12713546c92a821cc5f99903984c946494bf116a2815b2fc545575145c9275057d1335849489f8b0a3622c55c649271162c24ba8a16e9ea6e15b4dd691ba90a2211d2a69b888a4224e1168d84451b0bd1722dca293d22d372c69a82529aa6e46888828a4e893a4a2e55f13d505210b4a2217290a6a0af22c22d2146cc90c94ac5fa160b920c17a1aa0f22649a97aa08354a94843492e136608b74b415a1465492d2722044f4b90e2304970a94cc2a52116e9b854854a7614609928c4f85e8a51329b8972a51b0c64ac50415f204051329282652120c2a49726c102519152dc8597e25a50415ea08c6644888c109695e48c2f495045a42242518af26a41896a4a4d8484a30419365789757c594978a3a421a5150b2a42157484484af4cc2644945f92326d3f0ce1820954cd2124a518349652428a96e18208126c51a363884849717e2b45b8908459570b61dc31883504af42cc90b73750d334e916a2ec6c909)
(br 116
(br 102
(br 132
(k 10 22 0x9581526aa565844f89d24c9e8959731949282426a9410ca549112b427c888d221a27c85055ca923a5a49097310a264891512f25a4b906a93e26a54cae91d2a42e47b4ac5452504293e4944942928e9e8484d55841029293a5e81fc9f1112a4a30851351523a83a854a6a5e86508529215a9aaaa6084291113f0b927c518444492cc46ca5a4211a608ad85527e5ea6a2221554d1551942a229e999352f4908a785ea6688895946928204889a127e5244e889614ae85248b0552cc90aaa2bab28a917a0ae045524812a2040a3615cb35cc892ae408af234c89131822882ba3a15e15d2bc8126426e46c552a22e62b97a2924ac5cd3d18d4dca782baa232e4fd6f444154458a31525244291e30e23c2baca04ad7322646c5b5ec999212ae17a4f54905488a154468bd59422c0aa4597a309729a8b28b2a5623aaa87129e4dc898ca12f26e32a9aa09152844449b85e8ad925292548b58ad4dd5f14b6244ad350b7a6e23c55c4d95a2bd270a9952898a485bd492b6958ada6e4449a89ba261cc9f0bd127226a08275412dc24ca08a2282c08928288af1666a8b7127504a6a6222649c8a9824689295d1252c29585989997a2d293a6e24e4fc88a2609d2148aafa0b4a4a4845d2264dc4dc2726aa981fc9a88b24299845a7e17a548494bd4dc4fd130a9a4a4f4aa88522a9389f146479422823045051343422c3364685b2bc4949713752c4353314b2f6908549351821265087910643408925d3527cbd816d13234354b356d2f4b416e0d64f8814fc24a0e6869372f5330c128c5c85c86b2cc2e55b0b925a1265b91b10a14b2364d47324e0d63f97a0c124d2b0bd09b0fe28cd525a2a44996646859c418e62cc9381ac8d15a26c7f1bc2044949d09d28c4ac9aa6e2924dd270a08608b34d4478b61365e93f08d132204a32421469ba362365c9421350d55444c95a28c0e6126a592b2b41cc6b1462848d895a225481cc5c8a3104288714344088311126c1369080c649ab646c4d93f1425489aa56102869821111424f893136204468da08f26c55c4d8c60529382da960691aab599b4fc26e52ca91ac26c4f0ad9511ac9f09b24a8d89a857c932a2ab86b3264dc9fa565e92e918bd92b0c656c2586b09b6ac1ad371061eca585e87715243426d6309b256c988309788d58c484958370eec99370d69f8909631ec2043b89f07f20c548978f6a592e1234fc5488612e1669589fac64dc4f027d2b4d43f8a90f61aa4d8b629658c2349719c1525ac3b89f28e62cad85689f52c971230975ad0d26e3989584752b2749a824c8112b27cd503b2a424c152cc8614ac3d98711d52ca3a6e2ca26c4d4bda568684d8428930d26a94b58ca30a48e620c584408d516e4d82141fcafa4a13695ade2824aca5b1612e5c892a6e1212743f9aa5e8524a926e5189b8b70a8a4a4d8830a928d0d4cc25c4cd2f22219c9594f42c28426e5097a2b424a4d9232964fc4693727c27c5e92307c4dc16c9f0ac0da1c4929230de5086e17a2184da1a15517a2d9520ad13e4dd2129e55c6b0ab8ab8ee4f96515a44455c8886d081484bd9521528685c935047a6a494a908f0ec0ec9b2f47303692e15227c9b24612327c494bd0bd2a44954726e5543b87b1cc4f0468f6338284850812a42843d8bd19c4f84d93a0b62485049b0dc2185489e234b308502f4d46a91d22206aa6a4089a8f690850aa226a444a921a2224f8a889f1a4a346cbf)
(br 138
(k 8 17 0x8d87d12b27e25a5192f2d257cbf2aa52c66cc90c942c4682a4bf09d97e09348c9b4348d88d9422342545850d28696894aaa12a21a348958ae20426d2f11a6494b090aae44457864a562850b4cc27e4ac86a5a266aa84356512e6246a88d24e9194b13342d6b226057d473248892f4ac4cd2317e256948a117e2e46aa464b44695523652c222514b326664a7e12b444324b91aa4bd2105784d89f93a5b99225c2369d9491725f8a90af54496a1a0b9484598bf23652c86a169288685095e2dc10b484266ab92729e95886966649115a42bc5091a12f13342c10286a9e21aab99215e9382bc5995707b49cc928a27c2bd0b2c2205111332355f1331650974a43a95914a8693f152216909490af0c9435250be972254599421392664f498aae50c9393b29a5256b5544cc4952152c8b)
(br 141
(k 9 24 0x89a265995222c4b89513e4f4cb92711324e958b913d22614b2cc96a564ec5799225a5f86497a9286e854a5a4f491af65b42666e86ea4a52c4cd2d27a3244952326e9a89ba620ad4d4578bf2a24fc49455c29e929464686311326ab69450a349c4896627d29025a4dd135044c82ab1e4ecab8714d451c6e9372462fca926622d2111d15709f2ae2cd374d4494a7aa60a127a64a522ae50492a42858aa92524e55c9b1211274ac9a84743256b22c9e83892713554425ca926422c2a5514cc5ad0b4dc26e4c854a664c415225d4523aa48b348c2ccdd13f1215444fc9b29e1924b5130954ac2564d8a9474615491ba0769e8aea1628e4c41ec51a6e2bc5988b09897e9f8a8a4e0fa27c544ab92727ebd89b8bd18444d650a313d4844d933264a10a11494cc9b9271bc4ad2d03082795e5e92116661c568953242ccdd4d5414442042944ca9211e474a48a513220416d3b08144427c7707521c2429293611221cb32a426a5188f0de21c23c2049d1cc1f47b1362a860816d2d0de0b63044452d24245844a461164fd7b14712a4d8a32a426c2a4888c11f43d97e2aa1529681cd3526e152458a35041f42f47348c2224a9362a92e26a2c626cbf13b4dc17e3a83e87526615cbd0971464c8a5057116379531aa28e494ad9232ee12e44d6f29e12e9ba5a54aa204d8deab97727e4bc27c8b18c4dc5242f93716c4b8f20ee444578e20a0a222f4972764cc25c5ea5e116ab89b15e2cca7a1603897aa388b2ae2929783e84588a4a8968409570af22c4aa8248c48d3b1254fc132a08891021eca288f0ea254598a52d6494bd0568c22545052d4453512d12a282a4a9e25a2f53709293306d16c4b95e0b63365f4b9a9e484bd2220b932256d4115516d5708b4dd0b3250d)
(k 10 28 0xaca562760974ac8994f2920a5a8a9589b1451fc9997a4f4c923a92822c22c4ed2526624a419421665b8458b62ae26a5e8c115a4ba164fca48a34dc53d31085966153292599424fc8ea521351353248e8a0a4a5c8a78c95ccb489f89f88592b29e9a89a0ae308aca662de6494d14f2660ca4b8ea26a4fd5109712b325254dc15a2e4951252f44dc5ea3a2825489f23c29e42cc913f17aa0859aba192daa8a13e14259a52888a7889a824cc9aa4612a2a4ab8b314b2aebd850a7e166b293d4ac5693b09515a999511334d427c548bd23c4cd6314355c5792708b11e27c5484f94f2f44fd3d286b7849c45a5653d7d0929574ac15abc9512ae9384aca917a20d334dc4d45e8e617e594a79250bf4d49e9515151113354c13b2b69aa229492f05ea225ecc39412664949aa4652428ca88a295326e95851ac61455957b05ea222224ec9f1522cc2229f9374ad6f16552c28a5e45ed414fd5b015e88a7e504519321bc5754b47426452d274a5130309322466a85108b24a2644a9920ad2fc6ea2209f48c8305ac2f55b504ae9371414455725c1461165eaae6086e8518dd4441924589d2cc2cc2ccc9184264ad15212928e30892a224ac3993725e5f820844cbd2a45684d89a95a13e54a224b83b86909591653cbd3053f06102f4c926c34863304948d52222649a81164c87f0d213651a22224a88c113a2b69196e17a5f8282648c1254ad020a82444444511ba304a94cc24a10656c45a6624a958c225c54815426d3324a648928fe24a54892a562089aaa20c925e5e98226a25c95a2657a1a96828a9394313b4dcad93d08b0c91ba2fc3ab0a1324dc8e9575942146e92714c264a51651852b0ada8a918938a0a864dc918de04598926e4d4a8a7e2fc4d983286b794531661c09f2e54104baa29ba4e27ead893ac69285946ea4a2e455c9fa7a4a4a1892a6e11d0dd2dd5f15e25aa19272a29584f45ca824a423d2d0971929b8dd22d33444a582bca12ba49c1466489f94227e9b8518af2646e8a297d25262cbd93725c4ad2750449c6f16513551c2e44089f0ee2bca08a3a460ad4fc9392b284514c92646ea9607b5ec378a0a7627e578a60fe324274324a9a821fc5ba564b425d851ba92a261334ac1fc1dca926417d2a42a4b927a9b9160ad8fe2cc5795d5449287b1164180a513e114bd13241a464d82668e96d2a64dc971162bc898de27e5b84d89f84d9252fe51a662762d8518ce2ae9b87b15f2a224a4ccbd8fe9592f0928a326c359371cc0fe9589b25cbf0a4a7e48c3024d84d8a39654953f2c62baababe15d24a4f4a3abe4dc89b1213648c6309f857a829795d2ae44c9bada13f56c4bc126978af62c4bd5b24a16d56c3b88b24a6253f28e4d81bc1bcad9550ec1854fd672aa41822b164daf6034a22afa5699820c4cd3722c1264c946132578531572762bc6f0bba8e2769f9452da44d252dcc91ba868ab9350634442ca9e90d2264ac4f450c9e92b55c4d56912b27aaf96357461458ca18832a65bd691431065b498981554afa6628a5bc3364ea562de5ca4a1412864cd571574d492a966482668695129656c24e55d4127252d551414ac989431654d443492a8a13213a5e89114a1369384d92e25426cc11420e6568bda96ae84956f2ae5049396664a5e08314cbf42d21))))
(br 96
(br 132
(k 10 22 0x909423a92d10a48c9f89f8908550d1624ae850a3626696aaa9b850825c3b8a310a508ea2c425a12654aaa1349e8d12345f8588755152b0b7133026c9325646c5555ca48af25a12e2a4328b792d12e578548ee2822fd3905f16e2aa6a468b8a8a09b0bf2a42a51911927c5346d194b10bf08d48c27abe89725a4d45783a2362f89a91642815e116549390af18535234589450d22147d08309b2fc1dc0614d491aae26aa09262c42f29a858aaaa48af234814342c44188b0b2039a7e32cb12a4dca724fcb095d27a52448d55099ad64ad2d1352565f81dd235c40f646c771964e86904da464654d05484bd5f22c9191a5f44b97105488b2354d0932fc348fa0535192355709aa46a48a496229a5790224611a0e85f2aa26a9688b2150d0ea2561894b4a94751507301b90b02e1347527c9084b4751372745ca3a26a2a50d11511d1d4690753444344dc2ae49a1a9182c5235248c88695e05b09a214588ca24c5f4ab9331495050d0651d427ca58750998b69b8109a21ec734b44fc46d3521a2c45251d25a8a91a10a10a4f82829587b4349308d4b4908b388d0770cca91551a427cb12fc2743124d4a9154ba88513e2322741a48d29a8a89589d4b4a12b429c8984751909ba828688ca4623248da503292f226afa5a1370aa266a3a320ea194a96241949b05527a5c4a6ada06326c85216a28164a994727e52c3f8ea1942151b13d514a09490652828688c8658ea4ad2d216b28968328a2a8e4dd1923a44c0cca2a462ca0fe9988c87f25c9f896a463a82d923214939061522bc27d2309d24c5b91a0be32c464968ea508a289708e9231d4418539022d63284ba1a9b8999272a64ac49c6f10648c2b85b97d29e4dd0d4b425ca15d404495e44c8354c93853a361492846f0834b49f807d42c8b2842787f0a12dc568a71261cd3721a12f1cc8993f2561331164fc4fd134b50d08b4dc5bd270652841429b8af1375051b2341428d94504991a86a460fa0c625a2e89691327e1126588313728a2d89f1d42a45511a3980fa4f46894e1dc658ea07507544c731365681d4a7154490352840748501f4cb01728449d3f13d58c9789f95a9b873157196868908a5a8a89854a662bc0b65790626e1d42262092315ec593346c65019654abe5241ecd11451f537266042918830832bc22c9b204974d4bd)
(k 10 23 0xa2a324aca4aae57c938bf01429389692725d3513a14c25d3f2f42b69fa3a0972f4c344c12e8986f14e48c6488b10b4649994a1334644657d0c95a415d22cc92523454b19b49c3254111d2845fa7a26615a0a72bca513a2ca99a321069696327e26654426c4cc9b952b684ad332b623a91abe157474b28695ec5248e891aaea089982a5334ac89ade1514a44dca50689365eac628c858af0b284097a246a294155c99a321860a69983b9a29f830c45a8a17a34a5a4b827442a662b4294971465f89788b26e12f216ae84ba8212e8c8b70fe14e5786f55c0b2aae4dd6d2ee2b45504b93659422c9ca16464a50a54ec1cc654cc4ac99a7e64a1a11d44c8c84f43244b8ea1950b142554918979274b4bd04b97a42842d1d2344842853713e8c89724e56ca48648a3a328986f07f0aa1f4a12b215e4853109b9132851d2f4918bf12123a2a658d2f2f256d2d2529a8968af0ee12e4748597a284949232540ec8e8ad25212e475132424e826a6891613a17d26a9ea325e92111926e5244a9922324d825d1d44c5f9231464a4a50810b682794a8c9372725244a8852342544298113e4e49b88b0539162bc792f41f5711232729a825448c276998b995e9a8511623e95510a10a4d441234a28694b427651a3a0ca0fa17a248c997d0fa2a446a5a22c8592a23a544850428468892263e95128a9691d4d426c5394a0a95449697d554224266bf94e15e38a321490a522c5bcc32143e8a4a5a12b254968d12922a414aa48fa149544ad08b29c22d332f53725c2346889684d09d15a2f8ab97210a2a44fa92398349462ca528349365f856822c8d2bc9686d11327429c858630d626ca512a0fa13629d450aa14e2348c84d8aa4e842c9713d4e4a50550ca12e8589da6a294af2f4294aa89a14a292aa8d264a1a8d816f5748b25629c94a1646cb994f14b4d407f4d45494a0a530d130af1352843e84d15245829d45484102908930ee27c9d4642428caaa48c29644cc952425e5251b252968aea7e2c2084a89392344eada0de209a9046d352664bc8d6543c8833021a459c5845b54f05ba9eb285193327ab895123432c9d90616716529e9fa925456b0b129d2314f29254425ca725aaa80c61dc8d16e9992f01469d91a12a5b8794cc4f8a713b20d234a423453d2327248448d291025557d05191b2165ed4f2ba30c48c979472aa4bae60979654b49991a14e2669692eaf89481c4aeaae28caf0388971f44d4a309ca6a4d89aaca32c2bc774cc5484b8af246a6825ea795e4ac9183c83c92626c51cb390625c5384bd3b08b42c9595e2ca4d4a39969984cc2f92b1f43c8711065194a15728c234b28a94cc4b9621652942dc25c8b13e2ae51a5226625cb12740e217ca514e2c51b04ec8d29e5157f12e56a3214f2544b91b0fe4fc1a4a315e2c41264092d1491a4468530811bcad0ad0de4fc7702bca78952da4d91a25c1a4a314e458a786912a32820cb116e29ca784592a4e820ca48999962548b04dabe25432d19126ae94f06929c22c632460498764583792e0ce578ee529928688c83f82981d9361cd3308d8e6548499460814d4b285ca521923b8c20ee37a1a21a9089f2fd15))
(br 84
(br 106
(k 9 20 0x435911614b48988104592115a46c8689f4dc3997a1164dc9309311613a4d8bd0ba13e3b8ad0711344095e17a48452d4d1214b422d0d32c22c99829d332f444c5e8da0c34cd2509995e3f83585784594e30c4d1a22cc95aae28c12552d2f029d4b51c5ed6f49c524459134fc44d5b0ad296998a392526a21aad9134ad2d11b24e0a728c3f8688410fe968932cc52d33122918bd86712546c999721161168c8a692d49c1869694646c23659893266918b94dc8d05d23a06d26d0d13a52c3584d256102296434658ee5c8a312b24c3a8498398b9525250932b446cab92706326c2daa491d26a1488d97252c2829a9212be49ca88d61364cd251672622da9f83b95110d6454924a658514cb296234a3865a7e9583a8504cb5445154b24a2ce9992724cbd12b1512424cc2825752b2a265826a925c84893f2245c9964fcb694d2921d44689d112b08c6865557504999511574c45b4959570cab08298ce9124ad4512b047a56658a726a9097a3440de2f55b0754acad1462c53715e1212564fc488932662b422c9b2bc2b5272461d49b89080ea86ac225e4fd4124e0c29b99624e98832c148eaa484788b0c6538cb92b494bd0475371374349891222c2985399649412b1947511229c9393613f4ac7730c14b2244d2561129b8771361225383985e87715e4da4a58a5a15e1360d126cb124e1ac458e209d4852515a28c4acc30730618ee9295f05213a45892a4e1814bc9b06b55cbd1330ab8da8d92324e0d6a58a329c4ac9992f4b412d30c4088f0ca4bc5397a1ac5187115a2c53713524229c958af0ee4943892608b54c22d3515108b2425454b10d23a1b52b31a2deb9a5e1fc322ab95148c17a4752b2a68589195349c5bca585eaa29b806ec59162d662c4f25624254d374cccb46497)
(k 10 28 0xcf8972f696861a66099a6a9689722c26ab6a3615146c25a91af625a9993717e495491372664980ea16e2d96222d6506b2564dcad8410aa1845046522a1d53512625aa491b28c4d4a095e21a25a15e46d0d08a8af24a4b84ba5a0ec9b196588588bf2640ea2e52b21a2fc12e918af1810d112e175232425084d97e1334dc939212469686892b4655512d026c46b12959b117e25668aaa5c48c921114132909190ea2c42fd710b1344128550bf115450598bf31a265812e22c457a4a08d285154744849f8aa8b1196958ab9190b125c1bcaf17e8682c45baca2bc5f91d4b41dc3a90217e1969b919115412740ea8e8af1162642c52509296201469f93349410428a92b2a4657c5253715e15b1234acb14b4408968378935940a746ca31512263f95b1654ac99a462bd4115b1411256043793546d1d116868910b32848d05f8b30a49572669195f25e8695923a588274b14b45086f0f24d488a2a4282ea24ca14744b859a362745c82923aa8208f4b5b531a5248da822a646c55c8592d4dda11372445c9312a29a91a1a125a4687261402754112e3a98f25a9b919474a48c89212625453504ba3a1caaa0b90729a8ba0852357104b44ba6e46c750722fd5909ba3a13727e4842e5494755530a4d54d0755140c22664fc428d12aa9683095e46c8d24225c5fa1a0e625c498af2641423a895a5a0e65f8992a28884994915e4084fd4b05d5543164690d48c2fca5a9a11a9683092b47446c4b8ea14e23495875465152b42a69a9130ea4345889a9130b75945884594e9682c496a66928b091932a2144b5254dc4b42928d8cb29e44c3f92105b4dc498a4823d274dc8b1134fc6bcafa6611e46c899370ea8c84642a91624c3f855c8b4dd4b07f13722d2d4d42264e8b91131a14651b5940fe4849d1812045c89f8bc89d22d371190fe8da4a5088d9251722748992b26e32c4345ecb3ab60ad27d1b2564685091b4641cc5ed1b1bc1369a8545352352748ca2823632d1915e4fc46d372ea868a1032942234939754b42048e90a3c85c8811311543a8a085506b1023a8a285524d0d12b49432c2a89a94e4949b045a6a2749596128a0e60a2444cb111044514ad07307c751350b422c8f4b40ea968898a0a364b44acb924a9a9420aa26a52c7502ea6a48c95839a8a0ea4085388112b5150d55c89890a4a12d52c24d252de26c57862c9b2560d53351c4d45383522624292a36266485274640d624c4592b15a07351414489256204750dc09842cadaae544898aba7e1a82a94923a23caf8af83aa3aa28b606186a1cd351fc28a3aa4a10b0732243088f2a211932c754d426a3aa5a232928da029ae610d6343511e9a92103986a569610ad2424ac7524aba82847511224a8c85c95a99a6e10228a3a89d06a0e62229aa5a1451d4968968a4aae0eaa2a820ea90a1a28250858d3514123a9189aa1a24e4352d5d41d5250810730958ad56ca896f55c0d446cad1162845ca429a93312b14e1d44756151492a6e0a8a990d0ce04d08f2753709e544a989992f2566590b5144b44b54544c5c848caf9962e4a58104289968c845875113284a08b14b498aca2624b4c59792fe14225691ae618b48d670509132ce9192d56c32c26a1a25e55d1915711b18d42c4596f28e5e56b11e48489827a8a1865453f4dd351530b396548c50a7e52c65c95a8e26652c2c51b14728440a322ce93895a6e17d28e9791126e42d214946525c4640810b11753f23a42c8ca4a06125a1bc4513f1944293551c2144fd2556cab8fe07623c9f89989992d4fc4cd4711d4dc2052f13f23490a4a23611a9f8811122364fc8693a2689196e3989097b07326c9f09281d936998c61b34cc6706526e1341cd452565244cc4fc4782e88f10299936485250731549709721a1dc0aa4b88911a1ac378a58e69a80d4974944280a432a4a26a4949980baa29b88d8972661944d1fc1cc4b92b27cc32fcbd))
(k 9 26 0x2349a89b2644181134346a8c21aa9884c93a1448d0a39534c469069113194a2ac21124c4830f25e85ea424444881a4504991845f5210b30c20f6af89b1e40d26aa622dc888912b42344d48e8ca2a60da2685f0ca20c14425ca985c48d2748109726525040a4ac28a395751420c7910d08988319444a424c428935594bd13545432c4c849a4215303790624d21274b30968f24584e8fa17b5542d86f07917c46d4524a90846d77069534b692b54c4f81d0aaa422429294d03716c1e8b30de454710fe4e8650fa40810220c929510e250445571274b3116468c6820c811261ec4d87f27411c3c93228a3e85e481234077485254acbd06d0722424c915141242308834d40dc5546d17a32232c2f8f21021c48d1068685149a94144c869510810c444d211355b44b84b90d29cad3551905e9272744cc41842c92aa65e84d8328721fc46d0d27425e8d8c213627c44a56245190968bd434428a6a2a21a554812965048d2c40275415548c9132ccad22a508b9))))
(br 112
(br 108
(k 9 21 0x15a3d93b116a1a3214b61446c4ed3d4849591323c4fd5f1194e4614458b151cac85dca115a51d0909da424254f09e94f4845093212a07b2b4aea262a490a2213513555c1951332c2a251cc107b55c9aa222c4a716b14e444cb11127c11e588c32a44acb909f162a792a22255c9589d1d41312aa538b1242524919822a44e935090aae6590a252226618aa982b08242266959292540e87d30a5841784aa7a464c11622ed4d0ac96248c4ac9a9722ed1b08da7e226bf9772de59caf860847a8e5154d0c155c162328a2aae4a44a55f2620a625232a8e1768d9192266584ca9e4ec8d13b0a732425d5709508d55c121534953241a4870ba498498c91ac55d6114744c5c84844393d2262647b13e12a2262d9728884f94d2520954a53f2c44f4908b111144cbb09e9764fca389f0589769aa3606911a4c49a93d2362c5571cc0ea4b8aa92944c48c8d0fe2ce12e2353f4f41b47b16248408a1ec9710a1fc871115bc51c9a93e13f194c184f12e5d8918919764855713f57ccb2b50d)
(br 132
(br 84
(br 110
(k 5 8 0x8696e2e99655c24d294f43248712b52c32d3f2523984da6621cba92346c22c97)
(br 106
(k 9 18 0x22239a9181aa265948d9751235f4c29251492c58310e292b09751494bc1fd6709724aa99334742c56d01aa5aae82e89796117324689a5a514aea7e05b13436888a4a44c734daa5a5745f56d4d41129b93327e1764fd130162b597644a56aa84084f90e224bc89b92f2964d45e4444c790e55d2512532d3f092b461534b49192f049ade5d85aa6a9f892a368988d94b1263588985d8931969f9332ae0fe22226a9697643844d3f54c4baaa13323624ab390e4bc53a565685882c52316c0e62da5e26e26e588fe2da9583f93744c368a89371374a4b0891a4a4ac0feb0a2624a18636a5e9f88b08904d2ec2ec58936136349130bb2b44985693732d330618b60c34bc5d8ad21c16cb10cb1fc4dd1308922626ca4a668da1a0b10ec55d370c31fc5684d0be44c5a8524449629988b08b2dc1a41a5470ee2529f83c92644c2462d84396a0d2998a2aca0ee89a5e22648c4bd4925642c8505b10a2fe4d89325e25a4788994963c4bcad4dc0f28e95512f23a96856a268897626a15a2ae8e88ea220f2aea5e25e4d55908552c8990d46cd1)
(k 10 27 0xa102e942b08d113203284b8aaabaaa46c514d11424ac0071110da474658feb38a119430c8910e12e194550ad97644c4b8b712647824c6513f1550af17465145474a9ace2c20e82fd671762a97d1a23982ec8f1211cd754b44454525646c4f5332962fc1a5134fc26d591130c1a2295a8e55c17e264afa7e46cc312913f30cac91348c08da7ac794b2ae9faa615e85840848c3ba7e27caf0bb21c478974bc4449b9530c94bc8da421812ec61893475252b43445545545ad5b4445b8cb1022428d92f0c312f4dc1194513f54c2052b0af1114fd8f23692895a822420c1484978e623a8daea568ea0494bb266958aaa3a1cc6581cc949230bb4bc99a4a5053f11d5d4ad1f42dcb3821c979210e623d3727e11296830ca1256554b38730ca17ebe92d08f0e64b4a0abab08968979021cd531132742c2888730754b4538cb51448c5d88f2ae24299a3a04d24a8e8cb2264fd1b2b46890a12f21448ca28752843e850aca55468a9227a196194c293714108f4bc61ab64ac25e9b88f2722224dcbb15b0c34dc30d5746c2ec3289b4cc46c979571861d84dafe27225ca70155214f43588911b5e4cb4744dd130689114748984cad64e42bd2955417e2a22364dc6d2848119212e26c5dc6d0af24c46cc31812ec6501d44c8ca324191cc176ec91e18654d291530916942fc9793d13e5092132224255c97992c2a4a56828539132a4a6a0932b42b52b2aa15a608c09571829281454cd3f48c8592923a1643e88912528442d3d1a215a4952f4b42154923411e4a44fd532564d4ad29225a4583e8ca15a4442b51b08f2dcd1042a5a23456a8a1160da4789e95a4b4a11a108f2226889b95a0ea50a3a0898634f48f0d22644295611d12d0ec4f8888fe2368995a25ca49860971dc0b155c968ee1a4ab08b44423cbf14e1561568d84596e4447d08508e91e27e96858965236428fa264bb12f10a116479421322ec1dc971426182048887307311e9697646c52c52c7f55c1fc6d26625cad494b51132425fc2ae3293732cb58ab89689084ca6655c4b0cb0d223cc915e2052f59426e65842a5e15b48c97aaec282e8851a23a8a482d697842a6655c90aca2cac78cb15e26644cc95042e8a3a3a48d1b11b0af10a32c51d2d24628e8e8658ea97854523484214ab90ea28998ab83b8618ca9793d32c19d44c5045f0ea4293d0410a2c88991928da6a15e2fc4284c9160851fcc311e28e49815e4cc35494bd8932ec4f40c64cc8b4bc4281948b2fc8983291e1162f25f8af11e268890aa112618ab92660855d4508508556ca88458ab17c1dcaf226b28428ea15e59525023ace89a428c11234954946c8d1350fa24c15642957126b295503b90a6586583ea6a24c208be176478429675145381bcbb2243a96e0ee11b25e25e9287326c4dd7f2bc55c4bd254b44b4c0857a5ead89694e5cc09e102578974bca089f0d625e4fc9297546c4f4b19294dc4dc39ab212e5549292948416c6304ba5e26435a46658998545352469f89785b996b994744c5842364bc3593e659860aa2c26595724a24a4385b92512532c5d929484932b50d)))
(br 96
(k 9 19 0x8529c4d8b700e6a9a4251c9494e24a464972d446c46cc511e2661cc49a3216a8e9320379361264ba422fc4c9122363e84991a0bb26c979aa16e05b98a90a3a2425a8d527415ea9888a6624c978c313325e54c9588f282153266222a28453152901951325e22cae9294f4a9a3627a8c8a98b189911a52c524b51863584cd112fc589134942c48d93312644c9d12f15521431492a5a4a4499113553f12f11e4949b92912d1265693d23613728aac9412524f48d98a5f456c9984b8b5116b7836a52514578b1a3615a44a2226e8e8b29922752127c4cc17e15a4446b4fc32d132924f8195112665949e85fa169084f85b97e6a89d2040af4ad410b74cc9b93d09d2524dd2113f44c4cc9b8a49622668992525aa3816e3b9194cc9b84f55c2643f89d15e096a8e29a9f8a3aae32cb115e3b82baab8ee5e48d9294842fc4689d2041269fa269182e817442a42ab89ea5612e2794713e1762b4ab97e28e35856d2148c12eab94927a176494318d54cc2148d8d553c4f9621332c4358bb0b213e3193d4dd1d03b89996e4284290223624a22cbb12b204324af1124682149d1545d94511255d4708d48c26c5890a2bc6488114e328428b711629c2c863102162328fa0b11929993e09f23445823c4e89f2342a8e62fc3e88516e368184bb1332bc26c7322615e3d8c30715cc5149289732cad0971060e6998539160ee918b715e628998b112e12e418a39162661622d97613317e4d8832dcd54bd0d)
(br 93
(k 9 22 0xa98aaa224bc5a965494a488913a2169e825c3b84d2225a87d09925a508891212143548d1211aa4e91613224a5a92f1428e84acb982d9965696d2ca52410e24c449471232bc4ad2d12d2fc2bd4f2b43c88d86593a12316c5789b5ec5b87f15b2261c4ad07f1366a8568b2a5e909623b83882bc4d8714bc21ccb09793a4093728e5684091a292204469aa15a4c89e13325c5689313732c6308722d0d01568e88f4444e8534b713a1d48d8ba8752368e9611354e423c670b7444a108d9424296a1110572845889d2d49f85885893f16e2acb508524488a5e96846d1d23426ac08b502696a8889aae614289825e1dab62524bd370b51374d5131372dc4d444cb515e9c8348854452d0931c4ad01952d2144989795e0de5b858856a5e8da1a13a89a32438b10fe134a291d0620fc4fc5ed2f23a2d8278bf10e2c49b16e145274ab11d1a5490850b590e4bc23d7d2740749704190a12e3f92b11e27403abe8b65889782d9622f88b0912dc2260e69988b12e3489487a2662a879129234a289d2ad2d09104b9551a4a692d52444c3eaca2c42683385b54925e44ccc811b061e4488ee4e8852d42443c92616704d0d2198b1091b26266be9222265ba5a29e3895a0ad4bc4d89310a2245f879226889aa688dd)
(k 10 21 0x4d44d46d02652f4340e230248d2f2de8692b2365880ca648750de8691b4849c82696e3b8648992364f8811122840729684fd5313c0ee10225c9b0f69789b8d62521021121d44f10a9789f0b9a5e3d89789f1ac7343423697a562a60cd4b04daa60ba999a215b4352314d13e52c1acd124c26e9288112509b5550d0cb4d4434ac8b713e20415963d251a22ae869813255306512e3584b49f9332528693548c2a69291d29a29a4950d15327c93484ad0558ee0ee428ad10624c4f825e56923434810f22364e91a22c4942451b28a16e2ac3daa60de1ec731260ab2dc1ed1b25e9589794210a46822d330e22b44d8a28f60ad1969982790a2363da420821ec11a2795a3988884cd2f2a64f4cb20c0cb4d5590850e69988313f494b10710e61062b4892222446b06b24c9f0b727e494495350534ac9494f0c09254d46d1354dc4d454c2aea9ab21343c8e660c649330532dd2f02e90a10c3984b88d2b4448b209090a3245baa64cc2148d22c0569924cc1353554c9ba3626a928ac9964f82dc32d6f4bca7929306196999611614948313d24d0d15103b8f24fd2d2b21969489348c4e446c5f0e2214124428ab4cc086248530d61c4ad12923a5cc5689ca6e3989a856a724985684990a2c4398ab48c2243092921a2144890628a183515211334d44482e87115a8e83d84995a9e8418d6889a26282dc4ba5e4a44790b27e20413a6293529a8d88e8914442666289a91d11e8d94d4f42669e945089933204604578ee9a93704cd3d0e62fc8144415685a5a30a29a8c825ca5aa6968bf4bd251ba26646c578dd2b418c15e4f4a3a36085272ac82045b89e9089ca7a2ae5fa6609e2842fc8f1221aa4e49794e3184b4b752c8b07f30c91a560c618a4b44bcc954c25d1312f51c2b5630428c511e2b45ad2d4bcab09691b2143f89911e61846456a5e204a49aa2fa1162263d8c34b44cc568c3204a48aa83883f9332b52535458c9992d2d65149488f2365654d06287d244478ad4f51104944a53727a3fb020d521456a660a14cc4cc8512f44456841b0e0ad4cd630c35ac4bc7b043a2230c89a6e4b89294914244422d2d13f58d3903d94228e2b48512f44444c25da51114e53f0a4b4a9ba360772ac4dc7b1065782a68c8af4bc5693f07311e4fd2525229a4953714946c46d6303f8974fc358732be51c4794944c284194a4a3635425d2d11e61a969a825c578812642bca4a3610230cad15f15e46c236898c33149992f2928881d53717f4d4445132162ca44454d2d4bc478b2a3692a422a630c46c618a61630b631a722369984f1332bca5a564f825c9c88716e3555312d10a18a1aa8e92d27a8884f95e2365089116e2753308122248c21429890a5e9689e8892111121c9711a2444e8a14cc2223395758c284b70b123c2dcaf20c1534bc9590b22ca393f24644c6b0408a991e41812e34885216419aa44c5691b52c1dc27d11089a8e25c4690610a5888895e2444e88f15a3989089aa264649492f23a53c55d5313f22c8592b09714913e5cc4784092e3193f13715b1492229ea5e898a48e655d1b0858e62266a89f9422dc97a960ad54c1cc4589f12e60c532bc2165794b20c7b04cc8b0670ca55d1b1dc1881dc58888a262488b11354497039a360914e4b72bc46c998ad0814445783891325c4ccb71a4ab344b5))))
(br 96
(br 144
(br 134
(k 10 21 0x2761dc268b91652ae14d4745952f12f5255507725e2a4b289f4b424696a3625e2882788b14d48d412142145151b0b759448c9713b196648a69575546505ba361524b891a7e09e378aa05d2140c42c55711106f2a43f25c4ec4d08f0f63b8930548bf1269f8e62dc2a49e91132c1262fc58a7e42d2508319c0a94ed3f2c6458618734bc4aca98aaa4611624639a7e0ca95291ac609b29e1023cade24c949065782a4af0830c62a2aa92e0ce26c978e61311550ae4a55d2dc4c89722c5049b8bb822ca903f1cc18c85474325530baab89f24c1cc0f42745b952282be839a4642d570bf4bc2a427a8e9261c32a48b44426c24c5749b2a4af08b25d9515732c0ce25c4589364c1cc538aa0f2ab8aba620f225264955574574cb5d455c9781dc9b1629f92b22692a660e654c444378c91722dc8b0d60ab8de458c6152919130b2aa64bc3b9632223d84749730c0de9e92f32d1b2544cc2e51b1651e45f85c8fe2c405327c8308522c1e4951571454ec7709485a4f4cb10b2ae1362155304a2669e8b11740ca2089f1624e89325c22c22c22ca98b14bc3391b0a64b84b88b0ac22c6b1852324f4cb1265783688b13f06346d5315332c578ab83f84d46c9286625c9b04d8669584aa9e08b1342085914c0ca2697e1163184297216265a6627e15e27a4d95b46c4ba4644c3244f899a8225c579265489985054d4fc4b55311123691859441a229b84592332c1c432a520ce85889ace27e44525045a82102858505332e254c25d232c49888598f5941e4858654f427ab2a22ab81b89705b8c63b89915322c26c331652462183c8ab9322c4948458774cc9191920d2f2eca503da2224c22425cb921457ca69292ca50425ccb1cc5340cd3b1865056f0348fe5489189707f32c12e9d92324c12654a3aab85c85c897544348c94940a625414c9b14e1dc594aa84b9261faae09724cb7a9a09755ccb0252164ed2515710a32c24d3f09526c545251cc4fc2224a92529e2949317e33a6624a1364b87b4bc136918530d60caa988912325654c9f89f1023242d9262a628248d3f1364a4730b7a669784f8a992e2147b2bc11126c3994118c6584a92544c16ca098623aa98a2a4609297a361722ca2e44993d514428369124a4224618932a42c5252ecad1230ce27e22c931062368984589195346c928898399260e640888a36222278a52520e691a7e0968e699a5e2224dca7ac62460a748c49a6663c5b8a555d9311b1570c79231e49295e46c1cc8d8c6e192922629415e4b5574dcb1aba1161fc5043f86f06322c8512620c16e99aae28222c6711b57412b1e49693f214a991903216cb18651ad14a4182b2bc2ba5b831a361e88992f2ae42c4451b05fa22222288650f2464a0a6639ade2ba03b89f2ae4a4529370d69d97b24d93040aae3429f9b323a4a55308342c4451b1111410af42c5895323aab888a7e06344453b662ee3985299624a499374cc09d0e25286b10a2643d88110c4cc57911102418730836852f08113b23a42d1144c3622c4511294b41e49517e24d2325cc5)
(k 10 22 0x2b56f27a216216408a908b11e26c4b92a09992a12a57a162ec3b93f2b42554155c23c8c88c85d8af204ad1333245b88c8ad16252815e8c94a266514ad1352f06f0632951b18f14a50d3708b0a52e49e9310168a28d65748b16228a23c5c8978ca3a8b928a12e529162dcb5464164770b92149b815b266458a54bc9196a8d88d95222424c136a793113e2d49284294a8d84f55713e2950b26e56a5a13117254d3b29a524968731765e49991b2465449e93744c15e46c9981d5852525494516a1523b8d4a7a5688b0bb0ac9652f2568bb06495a2ed3d4dc2ec165564164a92b5372f2264a490a152a2825cb2aaa4cc27d2d0ad12a3684cd650ea5346502516a1e9729280f4428a909a2ed252364a4a51128881bc8595a16e25c398ad4649d0cb0d21c44981454513a694348710a2a7aba84ec64a7a515650a91d4594b90954c44cc4446a4891364cca5952aa95a0c911b2a48995a1970bb2a51b2261e424c5d8c698856856a62ba945054a22aa854d1b12aa490a04f4c92b43c9852545d8750e22145c83aa923682a44a4a295a4bd1b2263b83244451b0c94cc444932b49f06492b172ab81524a889172ab93346c2553d2aa24c9791603990a4a89e9061dc3884f97211b1624ec9e94b2544a47730c15e5b92f14315e4cd1108f1722c88d8e24596a8e83984b89b46c9282d511292554948af474444b913a14a0ea5784b8af1cd0b065a7a225130b71410a52b28584993a2769f92e1535652f0a9a5e4fc4bd451ac4f497a5227a13b4b497885a7a4b8978d64cd11025cb942c3995313a4bd1d042c9794f54d1913a4ec8e929574286c784cd115dc32d5302994a0c65b873266a085dd4129a60c565532c6ab855c3196e1ccc1857aa68e8998b714a1963194d306444a2a5e8d91616a16a225110f2222c8919025e27aae2748b10a32c888a524653d0b14d2b62745f91925c16a8889b857a363d9332a648c9d91915712922d0b0cb2ae236464858f6294974f426e9e923266aa88c84d1531722944ba1646d2513f2368990206594a14aa088146c49967137031a9e226bb93346d1112557c2b4948429330e68d858a3242c8e95e23a44c8da961535642951b10223292899a222868ea5e1251726349c89707a8889495a12f4b5452da27451413a97a5a8c85dd1126644d3d0a9a7a44454d4546d3f27cc5))
(k 10 21 0x6a8b54f497a224b4a9941062a229492514706494722c5d8864dc97822c9518c298af4742968e986065a7a35444ca29814953f25a29e2fc0da13456a7a9f91344417e998634744f46a8c32d623a9593125a9b818a18a889131869e94d4fc9691d4bc9f0958b928a6a81aa2c489a924488d0bf2b42fcb913114526e235491922b4950ad9512caa48c1a8eae89b8a5a92a786184e8e644c998ad4bc12a3249d1aaa9a3a0a2a3aa4a5215e55d2512b2945153f2a432c27d331510578a926291a824cc3daae54c5bc548d52aea385452325624699aba1412a4535572ee4c41b4791412aeae89892352424aab8d514948d8109b4dc8cb2229218a525414b4a7899865849541266ab8a4a6ec194f47447415b55d1d4cc618abaa64b423a12a998af55ca48c30a51aa644bba5aa08a491d51c18cb9829499a825155322230ccb16903ba82a489518f32cbda4618326d111764cc4a88f16227c3d8cb18ca6858d411cc504c30c32ae8e85ec5789e32d234dc594b59230f655ca39534fd3d14110a4749e9310b628e9293628e3ba9228e12a4da221534758717908abf8b692518f2ed2d08e92d51c4cd115bc25a58d472ca5cc88888b06458a08378ee26642845a5a0528a6a98732ec1363544b8734cc5da220a912a4d9511114ccc189f90a2923ba46ab854c9e8a62925fc5ca46a78644731ecbf015ab496d2baa6862aa20fea0a6e54c92931183176998a693724a9f92d44c1cc4d8d501dc579530cc4b89526c4fca984d83b86699a4611a31426cd52b60bb48c174c90cc7322622229a249451ed9309711e6581aaa49a9124c303991e0f64f99307b30c23cbb17c09b15c164772943489f17e0852945485b052aa62e454a5a1a4631794443d8a4846a6627c2ec5d14964c55d730f63982543c85f2a6528bf1762183421ed531cc4cd110a918c1aca520417e998af3248b06303b92a5243888613c0e23c88f13a5d8a486314948c2926a8e24dc282429312224a93618a48caf0f644cb74bd0d))
(br 134
(k 10 19 0x1166883284092e1cc4788b32c2689e8855240ea2944cc8b13a4293d08d3441b46893d2b5450a503096216e3c8892a214a54549274770ad099b8e13acd848d5d6152f162544b79592bc2b23ca2215e24654c7717e1dc579610fa19c5691a165214b18d526e2bd414cc15e468da1132143b88d1fc26eab87f13a65862541016eca947295335848e8b686d1d458cd52b21fc790ad03c93d23a3f93532ca485bc772742c427aab8ee6a86587e0b711e5887f049172524870d61721725685f2fc4fd132142742144496257aa215a1252b25248d214578a4a7a27a658a088d26a10a5f94a2921d44d88b07721c5e4a515e9784bc1dd23584a8899a825246186190e4ea8a08904d8f2ae9aa2fc5686a8a28881089b93544cba8a4885474618204cb1322149589894a282b2842a92978274cb10a578429635648883784295e0fe6591110e5682a2888995646592f1512ac1b4790a4a5e32d330891364ad3d3542b4474852fd692a4504a29811232a6ab899a824ac9a962b197712328eac8ab8454f427a346b1a8eb7854d7527a4e8116ac9335fcba92b0b12ea2ea26436ab22a6b295b1232b64c4459774cd570ee4f4870a4a7a2e455d5953c8985289993a0e64380615248928a30c1b4a9232db8ee0e6066458c32261d8999572825144f08918c28a4e95709d0f2584ac88cb022aeb48a910e266274ad96508713a55d192b2368c9a8ab6aa69785055906a9621b49a8a496f565571355d45253d0a4a7a48d4f226c78b193331e2222c52b4dd2d0b71320652dd6503ba463441dc6f21432e918cb0d11dcbf97726e4fc97a8a22c408ad94f0998af08514d2f07732d5312d4440a697897a22ab8a99190978c0aa699a829f8a08cb4dc0c69793d10c13a54d412de53d630772b61534cc6327a4dc5fd3f48c28232d3f44ca50a9a8215e55d8f2265fc55c3b83895e4f52303784494aa0aee23ab7831832a3a9b83b892aa65fcb79961021dcbb92512315642a7e08a0b22b83a9520de61a222220e23b8cb26e4ad2f2b521)
(k 10 22 0x15355c14a4587727a4a48896a1c4448b115a1164642b5650914442bc6585288516208a56aae4dd2516d4b53514f2221dc9ea3a1721c430a5ca3a4dc9f8ad27425e25a528be88e9721729a93d0fa0725089a9294944d455d2d4642ac0ccb944410c4845360c242528ab18cb514702e52d2b22194b27aa188e8c64cc9489693d1221725aa22157475253548b18695842848c1d5a91722ca9e95a4dc56cb295325e9a84da625252d1352242d44c89e89e91324222d2d2922284b53526e5249585aa7a9785a8d28885045649a8ca2fc5a95a0deb78a0a6e92832832a8248c979111362243e94a23427aae92b26a27a9696d09a8de569aa0ca4ac9d06a85a95a8889d13d53c16a90a5a4952916f037a2622c278792844d53324205d08aa48ad96e0851dd1326e32c8908f1162bc194cb2e430c51d1327a09a3a86511e2142254f63c214770c78de95a4212d51cabaa611e978438439120ee4795314444c3f92f28421c3f83ba4226655c97a565f95a0774f41d40c6428428fa4397211e4ac908ca2a64acad14207723c9583e9165b8889325a82fcad0b563ca98378a12744943e84e16a9191a13527a514ae95325a07307e095692ba5154906f2e48916a4943c84b4898de1fcad0cb1352e492877194d5474a90b10ca26463caf14211313a28a268994b40ba9a9421a4244af1025684fd454441324e8ea01349d4d51d1f44843590a15a468ab91929215aa393710a12d16e90a5e26a2853d12f44417f4b52129e4dca393f0ad4652312125e4449594727e9488889591e2c423c8d0b14b423cb707f29244c3e89726e18c459428e96a05496a8e8a482c51d27a9188ea5e16a55d35058a329c8a4817952988ee0b78da2d44e9475243c95109d6442d5310891dc9c897897a8e1fc46a324f52d12221427a1122e9370da5483c96a1d43889e8fa1123f8388ab1124b8810972141743c9362b51107709b282194a911d2744684d8a90a9a323b8b6aba2c6889354b42753f122949aa688dd)))))
(br 132
(k 0 0 0x0)
(br 114
(br 136
(br 140
(br 141
(k 10 22 0x48a8253c294d10f6264398bd8568e6659130314750eca303327c50c8b0b495222c5d8a330c244244598cd216a482ccad0cd264518398a33142648b02e0fa23c5694a9b84d06f13225c3a9962ba2445690212d1244884f9465b4134c322629e4dc5199629e25a619412aec786587d2265988999a5495610d25a4c85cc1d5372461bca917c488448751225283488f09a1c43d8549961b45d8659323448b08f1321ecae8ad048916598bb1331494a4a92f449c4c8d112422cd902faba3468683a8de0be2498d1362f4b69822264cd29316252a7943246ae84cd5d4e49b8584cb1795645ecaea9e28689a5a2b25744e52f2c2b681c56509aa08574a917a1220be9995a1b54906d0fe116998c11b28681982b5493164883f8be1b45e4d11413655564c06930c1a4b32a4448910c31a22242453706f2e64dc5f0772ecad0c316c2a4568868b628cc10bb15611e1f4a91221f8d909f08f22c244b31325e8bb8a4ad634499a26152174264598910b2a9ec795a22c3a854a82364122264ad1525e996be85487b132132558bd0992ec45848966668f20c30b32b45249b19a31491102136448bb15609b0e64889714a60ca18ad2262ec8f0491225183f84589f4dc898ab18619c075116bd9a313e9b89ba265187708b2825984d88b166c783795d1162f44f8752824d40d23e89f193134ae87517a2256d19a389522722b4a0943364146488bd1272b4668f614608126c9f0812ec3d85f09f44cc12fc2465189193e2cc5d894a5e0b5a5a132a2ac21134b4691651bc2cd7705da8a9a8435bf67425c938bb63427c59aba344751871765e88695929e2d25e93514552455c969351572f44d54929e5947515a246262ab89aaee24e86856a66286968bed485984c94a25a15a2fc3e8c3156548bd244264baa4e0de2ec8909163411c2ccb990ebb85d84bc3324644c772f64bb26031537264478619331345bca302b8ca4bc449969682a45d1c4684448658c32a46c97a0a924e51444aba17a4c8910daa485984098a2943c8599a20e4bc8518d1134448d94348b2d423c4dc548b597b2fca78b2b0626e8597726c24e2ca51496a6e5d82fc7121614722d3726c4dc9f07126ebd97750c2865e82b2525332ae2693125a49c06e99a6e4d8bb0beb98268ad2ac5b4a093926250c2ae4d9490aaaba6245d8b293e5ccb5adabf8a1a4e4bc2daaba1617c0995949b4dc15a269569185e95d0389372f49690b50c5698f1566584589918b07d1847131a1523a8abb2e0e2b984cc750a95942d4ad07d0be4c8dab1a14a2b2a183f5e5370ad066aba4d5790ea2f4390ad17a21ccb0712f62caa7827cad0ec5e82ec3b634248ab19aa483f9370f6449661660fa4b425a319520ea598bb2729b95d15d1595944893528aa483e8658c62ac5683e9332cc4cada1652a45a8991561b462916518a19471475e41b57114352428c59ad634428e5149936e5d4a4859a4e4b498aba2ee61c9897f2c25145dd352f65cc2ee59a865242d659a6e32d3344ca1)
(br 133
(k 10 23 0x1765756933e18a6358757c26d392ae23c575592ca24aa7a8a4d42724b432d3529259d4511ebb818d61461577494b3965514b0820d4514532cb897f2269694108f13e9cade64c12564cad14530e2a25a9352f42b4afaae11629e5e9551e4514cd091132294c290604f32c24461c9920c44cc30cb5ac68a5a94a862ce29211e5455d1962b4669392ac26cb08524ab11ed78b68cd17a195a153cc38548b591319ab0abe044d611964c95653c4188f1cc2ca6bd6716b334659390cd0e634eae8ab1962ba9cabea28ae8a18cb2d624452a8a26c284418b316ac482853923d770ab10614f28a329490a555c5eaba1822b4730833341f4a794514a29e5243eaba1b45e8cd157106514ae9594b4794a4186bf9450de2ee2ceab8bba9e182a29a3136418418c3182b68514b55242643c88f32c0ca5a8cd1522b44084d09932cab435331b12f650c5a853d6155c2cd69151554868c19932865a55d1732a2c68668559520cd5f494aba2ba3356d16d63414ab68cd15286a664b49c8999570cd2ae20d612d650cb7a6a0af22c264548ae9732d4b309915239845902284116d192e1494357b04b90621ab994323d774bc55c5591d2da4e4a08bd8a18a19570b4a08b9b0ec68bd9431bc5b450c6f5ac30aa195726d4515f15699850d295fc52444c494a4a669494159c59c949450bb63c504a1afe47857d8b4bd230435692462d2b9b6e50c50cb392236e5a5651652d45b48997364c4745690d1ab08e966c9859b1e2e645863286326474559865482b24096b63cb9993286156618b315a5d820c458568b6c08b9a3a6ac9f041ae615656856a4650ccd55cc09752e25b4b08c31bd2ecbc9654746698b16d4d4435512d2186544b996953c2a5135ec0b99762bc40aae2d45b4abad2419a332650c89ade2d216f55c5e56d2a22aea794326cdca7215955ca195115a23a6683c8e65ec4754f11d434a49130ab0c13356d037a3a21a4fa721520a1244a795a2728e96d5953309b2ae2ae3796f2d25f464c2b5571515cc23d8f1a3435591594bc2cc5d8c35ac9a889959594326ac8bb2de5ec928972d62ae6191358415a5ec978cb64d951732f6c089996d16d2e6ac85532a25cc0abe16617661a8606526447a3a0c355d394b435e488264ad2d4244244510911ac30c9f1164b8c29131560189325a906b782d2a197b15620d6f28455c50859ad630aa199a15e1326284b97a398458a10c5525390af1662e625c409420f25e84089a30c284ad0a10735ac618ad224bb0a116a2bc25c6311e15720c99af615a618286b78c60dc3593612e5bd6704e4a126c5787b27cc151537)
(br 137
(k 9 18 0x16d470c30f29b87311e26e5182d9261bc5944dcb69464b9230544c34dc5a49696f0e6b085953729259d3507325aaf86f5ac9fa8a2d6478a285a95d544be8cd16f19a4992d4a45acc489f12e1324999309912651cc316b23c142b589f66d2714526e185102b08c28cda6e30a59a8a2bee59775ac24eb58a2a724fd8b16b16a478518bb92d1cc93a52a18f63561a5186488938f628c5b1523564c8d5b962ca15c34ace23c2658f13327d6b0991ec5acb51334753711d2ba554af95128e13266af21320c3244ad16b2a4b314727e5449bb761222665695d0cd264578c311d18a1f449cad2d41cc4894611e1669989a94654b1628e0f69f8ad11e28c4fc998b60590de2d9930e62a44c93349c16a3d8730730de4c82d91e28c544a94dd9b2ac28451428466c40a4a2241f4b51373064c89b9a29f8c58ab19366c4b49963c4dc9a92709950d7b09926e598f60548e659828a4b49913c59b1e0f6bdaca1834fc4b5370992acc3060caca7e4797d0ae48caf89c94728a30d37137584264ab474bb0558c1474bb96513f16623a28cab11d1a409e558775941a49708f5dc9911d0ab4ccc48a60c21772ccbd8598f60f69f8968ee4c9891e41dc4c85db1e1374cd7b1bc25cbb8508975144fca48d228e8e96b25a0f633655a4e14299850a869284781c4bd0910da4c4a108f4b44fc3b95a08f0aacd8af12e328224912ac7b0328ab26e568d226e2b20ca54a8e15699855abe5dd1d2d416a4a54727e50c2b45e9020f29b86f1250a92049b8a525c25c518c7947244ab30ccb)
(k 10 21 0x1964e49898306184796a504cb0cb2be16ac18e217a494bf1069f898af655c49d4704b89f96ab58832f63d88b0419450a292724a61d6b3262d6cd8b5af69b92913751cbb98613f2ed2f0c5a8a2d6948c196b4dc24ab5a4e24e64cb49472ee4d498af612e9785e9761b426497a5a3348b16b23c13f49c8f09786f23c568e224e1c5290bd5142e6938a113f4bcb308f252bc8ac82f47b15aa29314dccb50c5582f56b2525485f9024346c8931a220cc319a26e244b315e284514d915e2cc5f88918ac58910bf102548268594dc4353914251822432a6e28a4dc948d1166418a10de4c8b591e0e21e44a4868570b6194170a113e30c2b09f05e89127c1598614cd197e17e5186f0869661a21a25997ec488311e4d86088306e21a3164194510e57c30c6f09b4dc20cb311e4584d859906204378b511ebd82cc5a98922d6b06c96a1064d8b625813c8909b8ca1f4a9083294578c514616c6684d81cc9113e26cb31465684894223cab10d28a2cc9f8479b217a9489103c93224c378af1cc508948af83a3c94a0e9410de1a42cd0d30e20c9311d0e62b4b2a8a12724c1b0bf85155d5cd852b250c22c6092669443419952c1b4628249c9ca6e0398912a49385b074bc9565ac272c18548912ac4dc244ab5044dc55b662ba28eb28f20f25eca193f30c2a49b9730ab57493850a86d389382a5af4dc9fad61a31e422c711424e52f0dc36449d45252252ae86ca720ad2445e4c11cc1e452a1a12255b121520a960c258a0ad61bc1e4c34dc0f24c8ad43431426e5097a4785697d2ea4949a86521a9484988112228c568548e64e45785b2ac5132d330b30328de618a30b213e23a3282f44c8ad4a44189730c09220d295f447425d451465953726c26c4c4518569869b82fc9b19a14648a522b8b585ea8a4a42fd9b10625c2cc28c9b13716426497106358430de3981641f49b0a95f41acad30c24aa293728c81026d375ec5a89f27e47847847a7e4944bcb33462ca4084784797a08a4085099a099204a09490e61b56516d2821cd891371468e8204c1081264c351428623d3714557c978575412fa9f8ae2ae15a618cd1272f5292ec11e668a309b08f4744b95230c5a8ae8ad2042a4890cd0c32664bc4b89b19a568a90392d4910238e61e44f8892cc1869285496d14a18a6689292f186568629650f22251d04d93e1bc15cb389e23c174dc4fc504ab93f272545370ce24d7903e88625c50889102136494730810b44fc590de09b27c2f0b51dc05049a4a244a48a10da24e568b52cc2d4628cd20c992ad23))))
(br 134
(br 95
(k 9 18 0xea4d82ac69045a668e90a2b458952598c5026659ad6af8b534e4b4aa88f49c04daf619d8325a1372f6c189b66d3328e0a918a9692929253c9bad62669395530c3587b0c30fe0ea1529b94624c186aa99326e57d270b5a4e4d84b458925292618a94cc28cab0b11ec535574ec2da428a319a0fa4ccc11372ae22d3716d2ccacaf62825ed6927226e28e599395544dcbd89baae5fca7a6227653d970b36242ae4e4ae9695b462d4729e4ed331331334dd2d2a45049992d2e62b44787b09f0854dca307503493e2d43a9a22048b1330d1266b98a329e15228c8b26cc512d0be644be85493914f5b53714f5cca4861a7637ec1a4e8d85989b9465ec4189308f16628c4997b26ca886327e5d89b97b11e2ec4dcb31972ac2ac4eca312eaf89286ed5f07b28d3b23626e57cbdada3f85189b82248528c9f13b4fc4b44cca92ac2798a16d534ae95505487f27e51abe3645502da51952224528cd2ac2d851af62d63f8c627e2a42a49d8b31769b8810fe364314c103f9864947b5445ac5d84f8a927e514ab12d2f62ad1b49d13)
(k 10 21 0x15f18a2a49f87d44c10a5886294607f1ec990872a4c30c5152568549162bc2a4619262365cc254a326c49c4c9760a5152484990991e44d996176186b98ad11213232d13152858d90d105183b59c1469d93e0765498613c9f8518518ea3188b063c6326c9397608b2ec8301fca34ec56860906658568344a3182318e61522c4578ad0c35acaf8830afaa218a2a4a89a32f61a22a43b4ec3a9462ed130c30b153c4d8a91131fc30a61b2614530c730c320c568b39410632ec3e8a529e22cb48ad08b26426ca95cd0b4dc1461b94514a4844e490859176309391252652f28e4fc42d3b04a90a6184c8b357c5196212a116618cb0a542c31a660b142d5111b216354528810d22bc4b93610a23c5189928e4fcaf93b2662ec6a8cb0fa254528f206198a2365d9462cc6586296705ecb393932d6305eb995b2ae11b276b08a3694c28d29861960dc429669988e9632ce2c206eaba5e53c92a165484b84851319653c4581c95746cc50a34cc2b50b0ad22620ca799a09f2b4518b31f45045694a2365ec9f95111b55c598b6a2642c0a20a24286f224c88298f25045444c54129a26216447b0a11e448a8a52328428b353d332a426446cc5099952598549964ec2a4c326c28c0ca62821465146549550a88ca61a260b9a6654a362363145993f53c30cad12106f186329412aa56c4708f1aa30c9b09f0a95ec9384f4ec4ccac839a9e2bc4b92506d2642ae1b9520de61a1658a6e14f2ae998b68a3a669b82da61a664bc9c85ac9926e13451a36628598c557c166998c616726e54862a7e515130b694529e294568b34cc44d370c6a884c85485488d90a1b9214cc2d86d12e2bc9b0a90c328c3288f0c33543d8ad028d7d264ab98a448bd89ba8a93839913026caf3345688990a998899334842b46d1662260dca942c22699831a3615261861aa21469d88d8419321212649293344c55ca91134e4c50b30a912e8d9362824949d8b68cd4cc61857d5b44cc084ca8a1865cc9b9455650b2c52d2ac0b11829d8a508b19c47a4e08951d131854842246c951242a295713b116c988f49c32d492d216290957052459b2632c47a4e85844c85b5ea8893963534a7a524fc42c2a44f93f24eb18b3186978979451494ed1b12f2be294ac94522651c355892f628a8d9211135458316f11b2929783149d9462cc618989964949f9522361992ba9d83151b28ca91062ec598e20c50a91a45287d0692043ca3612f2a42a49d87911620c51a9e388549a2305890c557c07711c14cab0c31bc1dd5f17b0e257c651a254a660b10c331459a3657c4cccb1fca889084ecc32c453c10658a92162388d1116978b313b0b356d8d17314f46c59a3a2c62424bcc3166345250d1236236a78de29299a16a08658a393b0b34bcc7827a2654818632daf5e45d8b314f28a4ecb98a294f2cd1b0e2a7e89a4e15716622c6584c956549454cc13210e549861d4264cb05483aa76ac9272be899333140d22a513166504ab94f28e2ee57462a66a885d88f2aa55ca08a29291126186332628a5984ec992a21a44ecbb9125551304f4cc114ad015465264568891e46c8449552ae4cca895210668a16968194a90bb196898659862be134ab8524a95ec1c55124e1065bc938629591911bc49d292a2342d495232855d29225a30c30690fa1ec42c790de1462ac8168c4495a03f10c4ec1bc47a160868d9ab2a54f10b12e07b30c5288f2364cc6f30418a2aa85b4657c939a22f215f2a22cca911d1f49382d16f1692a2549271957306518a2084f0b44f87b11e3542282a8791440b4650da1f4388168a32043795a10b44c2a49485a46c2a4c524e1bcd11131864484a4a88c525cc28d111260b1a05312a898ad8858c61ec2791253c1ed3b1731128d861a6622611e859060ab44c3d84483b13e8d94616f06330d0b27e1128993b2ec46c629592524ec8987b10649caf90b344b14dcb5))
(br 137
(br 145
(k 8 18 0x2253b2862cc65176589492722642869d88616b49d0b1271bcbd955544a290b0991863348590628a28cd113b5ac9f86302a4b5194524991ac07e50d0b2cc356a193f1665da6e0bb344176589a30865ad450de24c4dcbf1cc27e2f4bb12247827cb11860fe41825d3b2ca4984ba162cc25cbb028c9f63430cb110626eb592712513e8588f1432ec5996a18612a5a8990bd2b4988f204f2ecbf4a457c5a88f04496a2ec4894624c1262a53b2165085d97e6a82d449d312a45682a2a6952618a108e0b589e13251896962b383b11e29a4b42a5834fc20c1cc4190a23cd18ad186514c68b527c5098a15549cb695115aae827e548912d43552718c3163153f0a9544a286349406f2d49913725a4e4a295b30c6548f1455744b52542cab)
(br 150
(k 9 20 0xaca4a0ad2449295d49c9993504987749461952048a164c44cca930c890a315227c4786124a6286282b49f9629987b0891bc498518a94945312515a3e89f85e4449464f8998a3164668cb9521469289292a1dc2c56106299a5685690b152489322c21460feb08278aa57417abcae615e328449792e657447ada2163b85995d242314ad2649888595a1aaacada5e4478a1a364dca893f28a34a5b4668acb321962bc24cb32a450d5d0cb2f5611931462a4c54ccaa82a4ad2b2132b09552a215aa1856a8a2c25648f4942868d8598ca4eca28589393548583d97617641893344a108594d10e5e56b16f28a6285889383b93f162a2932284478568d2122548d94941850f4c393f314294ad11e9b82ad550a909d9122444ed45194c50654946bd2930c286519291b2ae8558ad09d98a6195d46c28c6284a8618d924e56cb10a32a43146c8a92b418ca2942494651251cc4ec619062bc1ec931766892e2be15a2ac448568b646d3311b5540fe569552544ed310b115262826ac79512b44dc9f9434ec9385493b08907b1a4913142768d9451aa4dc93a620f6bb8d930c1651fc1ccd52b6af8528a34d42de9aa362ec57c9f95b2364cca915f49c1ec46ca3314d10ab1522d26a96128a365252fc13c54820c8d88d9521c8d90ec4c846c68872224490c31aa4884a8ad0ad26a858a918a55825430d331325e491039665290ab18a42c5691e13213247842c770992b4ab0569560b4248d211e2b4509aa3641248d8688910feb085daf20af245554a47b0ad07715a1a46c889152244c304c9563385585d2cc4c4928ad0b10ad58498956344598d91272847b0ab1066a8418632665ecbb90b18a50c3f8a923c61418c284a924eb084c95a15222450aaa1122643a98a364cb0a69331914dc9f8b32a432c27d3b50c345351a909f56c4c8b10761a29f8d925c0fe1a49718a3d946328ae84789732c2cd251860a9284bb2f4b5)
(k 10 21 0x574c284c4655342046a91b11e26a5dd5b15656823c8d9451aa2acad19315aa68a8ae6a38a289a9872f68d9514ec24e5689284b8af9565699620c174a497d1066182acad2cc354408a495630c61044a4e0b32b44aa524ec2b49724a3e82b51b18a549221aa584315452a248420498a9a18a8d86c9492fa2ac4c48d91220c3695d4d424a568fac18b08a49121b2928929860ca5986ab0a5e89d91b1430b351c488bd2d45753f16f16b4a44eca91773646a92128a9289a890a524c49c894a861569f8a88a31b2a28929aa46cc30a38bb2d451ca89864fc354b58d94952707d1332b45352514d344668bd06516210228c8918f62462cd915b1cc1c4939761a2a4a8a2861524f8b11062a22c49d9271ec49cbb4a45ec27e3f9461a25d86324e6a8298938a326a508911121223e8998a32a437956af97e11d194658832160ca6183294508e87a27e162a28d8a9a32b0a5584d41954d30c66a6213b224475331aa334608a623a23a55ac21121614cc3143143d0fa2443c8a91aa4481b4b11aa314c32ad4902c5330852166184c98a5595a02d93e13e3d921106236a2a761cc5d9a22362ec64c3f09c93f534528c52da4b8c117aaa8bc890ac224e0cb27eb286f13e16685847956568b98cb16528c530991945249c9122da2e6989614753309ca8a2cc42cbb344342b090b23a6ec1f4d11529a95528430c47428e99854ad63149f31e558afa7e2d62acb316b5ec2a44b09f9222cc318971ec09f28c534b32fa13e2cc5d14d5151b3445345497609f53427c5495537e51cc317668caf8ab09f63d3b2fc5246885d2b25242c48949c49cd11674a4b482c4691120bb2c4688ba0c63446f1668d82a4b14cca8a9a03293327e5554d02f9524a8991745095158406f49c448d12d24fc99951534b0aea09e0e43d86518a146688588a15546d02fd491122c57d14d24e689312c26a4cc8b0ad2265451291495840ba3896b112a6825ca3176688990891b5351651651431aaa4893a5238838aa20e4be84b8b2a4e6347f1271121651c499131292634345271fd4506aa925150b06188612e2ad8d31412e948a12d24fc2d0d515627983176c688905592230c6f0b58c3244acac2305550c505f594a8837a520ac98a9384fa66c69520ccb224a4a91822ca30c5490b18a4c8549a229244a6a568448859662161426a94d32c2ccc32f44d44d48919557c8585598a1525f825d49176a28a4a424cd1d2d537)))
(br 146
(k 10 24 0x8588f0a68b15bc2a49dafa1694ed1d0a9334ab0a103f1423053b28e0bd42d2f514284669aa1872f46aa8615229a13e1bca930c598d519a0c32446595a18640899893966588bb02e2b0a66548619621529a8548c31023358512f2642c423c911591325995a8582a55908a94613f2a5331660faa182caf26589993b2641063453b2ec614286c2902584a78d103b09b0f64f8991765688e8c6132418a89452f259a16508484590c32a44842bca913e29a1f4658d22b543065a7e344559321421162d29fa865d858d3f1562be8aa521322a2618a8a86186a28a1b2618664d2742c974dc10b26424468c3556732c4595211e5d8d150c42c8308f28c5a46a8992162a4c30d2831a1626e348bbaf226e4c865a8a1522989350c41959047a1619a9b8578bd22c499454cc20c22d0b56c564a30998ac8ca2644cd474dcb308b13f32c2d285979106565370cb5153b13b14323c349765082145495f2a23142c8598c5265330b09662852f0244c34cca08549aa166509960a96352717626613234861952132564a2966859563652d0688418c35053b584568b349c909692a22aa1565146aa4e85893849d0b504a296925256d4f00712555542cc31462ac9a8bb55c42c58d3b15528c56d4f57c364c18a2859d3b23a2cc5d94f49c4795b5046a9294fca383485e95226453c2a41f50b57425cbd085a9e584ad99613f28c5995aaa82cc5258355432ca357d2f17d04797ab794d1a215a55c354a910b4a46c8a09a2aa8bb8d951455ca282a50b3555f50c998264cb95f2ac2ad0b11e2cc06e23c6a97742c5494d2f22cc93a861612ac2a4d528a998d94b459c2b58d26a1322b45498615a558948a95842b4b329e2865d8d1097932186a78599352b42cca78b11a453c2b53b4a450c599a28582c28e89f1a2548a79862c42b4a78a2b0a85a669b96a12957ca087330623ca295115756c1aa61a4e51c1ec57c8b50c56cb30d92525ad331454b422c3144eca92f2544948b10a1ad6999869b857c498e213721422c38a86618204c328a938588f63044a4d511e143042986998c11429b9464d85985acad8a330ca9085096a662b4c32c4214a12ac4dcbb2fc56465c5498a58c4d85ad67099292cb8671ad2b451a761493144b4a96245a4548628aea663b82786522a2449b62c564be9551522ae5a54d282b68b394112f51cab95f69c62c5358508a95262c9b17ecc89793f5440855045a89115abe951266316a489942c0b35357102ecbf5655113326425eb8ad20bb2aa56ac6344c78628c0ace334688668b359c588bb11d30c4097e07e644ab0bf6a45a8d12a4344590cd1562ec9909b1462ac564850ab3342fc559662ecad55c5342e2344a90fab4854b522ce5f97945455c59d511a20ab23c2d43717612e689322ae05f1864bc656342fc5189716a5882c57d26c57d6305e8faa88b695a29a689520fa16235e57c990854cd595e4545156142f2b1a7e9b8d91512160479762846687316924468a92248ad05593625c26ca109b17625c13cab2da5680dd0b12e20c1cc4b9812ac42c8f0b31365db0a34425cc5265450a90a926c1892a53b136132558d227626d9b1761852b2122544ab17e4d82ac652a457cb50cd62428c7f2c428c55cbb2760864fa862d625c418b53766ac4fcbb31612e2cea1a762a2559860912d4292b3a6615a9b8b192e604a189b866a8641855597286614c3a8a85a520b21624d8950ab09b42ca10bf0b21dcc110b2b44542441dc830a1a16508b227ca8ab20fe1225a49b09142c244710cd2ba4084b8bb16a0ee4193f05315a5183b8bf27e559620fa2843b982348574968ad2b225c9b1492b24fd433442fc122b48498fe5688599a254ae8669821625747115d345290508a6162518950de24c618bb03799a42c9b956185194b50bb10b25cad0b5344a935523)
(br 155
(br 145
(k 10 20 0x2fc9d94362cd095a24e368971061223e8c10618a90e2186218c12b45896a1822b49b0b505f9621bc2795a1f4890439465083c834952272bc94d5042b45d97a10b272b29711514844e5a9185514bd9694cc30ca92b43045a49c9591222a2039615394ccad06d0c32b48918d186c3b2a16223c528bb26429a1aa25cc3106d487914d0912b4bf14d4cc50af20992f230a998a69525c4535552f62ca59cc69712aaac95a45430a56a8ab58bd9591392a4a6a82b6828c1a41354d19a474bf11e5484a4a2936474d50b697e588474a910646c9906a936264619821765a8858a31432f246c7d2aa2143a97d2ca0a95ec5650b2da8e88a9853354126c2aab693b24e25c8e97e24e4e44e4a88a32160b3334a924eb284d97a9985f8bb2d4a113f14d1625586f10b5ac41861b0e12e5084789fa9a1622a51d0fa5a842c93a3a1f4564b9a9a5b5790548851626186f0c25f8b192704795629a5f8a15b533224048aca2649b1aa4eca117e2d4264bb0bf13e6182444ca1668cc38a12d64cc14cab8c30912649b16a5582b8299561140e6b58791842147d17e4bc122559862d4b32b54904ba3a614938bf19a2ae1428e94529a55943106157474b30a691e11b2a45793623a4284f8508ab2726ec9b1671493357b2b6b68832be49d3311d19a17e309762be5182245695257c50cbb15629a938b32d4152ab85e557534b18b3a665142c4bc84d85f054aae9d8c14756d0b523a3f8b387f16a4ecad14950c59d2730d3108e9823345e82449f1f45689905ac7d25c504bf28c264830de10a2f21594fcbca3a3349917313223c6f09928a5542149b1123e86688f0c21464cc7d2fc19a588992b4ab0509524742c48924e20c568bf2d42242849985d16d3049b0ab2b43582c93925c2b47316a0a92ac9909911e41a1609f1342f4268518851364f9522242b4b109f19913e13ea49a331e54ad617e1224283e89128c26cad04189f5548904d2aa588aca3ab384f9320a3474aa8be8bd58ca28264ab056939512869f9866282ed27276236ac89d8bb23606f5043c93610a4ec4f90627627cb513425c4283188d8bb284276bd9063681b51b13c2764193e0dab3ada14214326d4d42c20c2fc588990a320d4d2cc25c1324b858a3663d6d16a13259afa145129594bb18a27c5a95f14118a594a315f2868a8aa9521365990b08f03b26c26c31a3628c10c46c9b27c28d6709910659ada3e89493917356431e8d84c4830f2588589661625a85d8a32ce26d6508513685a9a16520c6d1740cc4084084088512e589462d42d4d50b146c9782d93e136858439661463995a09f1cc0e6428bb20c3686f03c89f4ec1b56727e4b8ad30cd1)
(br 133
(k 9 17 0x10a23c319812a4b10fa1b48f31411e6293218a2a5551aa3345289103d96618a2cd730c52643153303ca922ec354534a9162aa83788e27cc319a4a8588a910650c4592917630aaa8bd30cb588b1690e64c84a90623aa0a9211203b2c45b1322a4264a484d952224a79220c32c46d31497054986326162628d52ac5ac991454cd2d03780612446f30c3b13327cab09f14c27c4b94f1cc4bc6687b1122c44296650cad1a22f225c6884788b04f2646aae619a4081fd2d26a25a08b3447f5b446c6d0bd2442da6552d05346c9904362c46cabab25154304e4635148a9595ac4744bc315735ec4748b16d23a3682999aa78688368b4939152215a108562c1fd1d0a097a2a4ac94503d97a4591d5242a4439968d84288d8278572ed6109aa366883f15e4c8344428fe0392ec99156244ad2cc2d22e6aca5a4e4a289ca920aa525270cd28a40896959282524d1066a8a08614d270abab232ca2a5a5688d8b09695cca7858573564a2847a7210a584b89675b51d4cca104329e16625210c912b45a4949121bc4184389f30c58868cad0a950c5992a18d1a5272b22ca99893aa255c185452b45e91d01789a942d189a95a186378bd29aa78d18ad26a448449452b208930d1d14258a9228a2242254d14d53c5e51d0c3156568478a94ccc5143096a865d854a662cc2ccad344b5)
(br 141
(k 10 21 0x35463224478c79a22b4658329730d650c0d108728c3587f1e41e5a307d186548a4a86bd8769d84497609b0368761bc3f9869d98f2e658c39863176c981a2a18730fa4d8a309927c5d8ea34663c4f19a06d2ec528a922c1666194126613614949cb114a334569221961665252726411212a3e8aba3a335490a0ada4cd310a302b92a26cc30fa334658b35eca902c54915a618659329a84c8a088b09b11e0290e56b2649f04f88b15a1c8612aa55c4f04791631818da52ae264459861863698a5582823343693e2821a22c4a093e2185acb693e164a19834cc9b05ea664582a53332c242a087b2ec03d9a212e58860a9e22c998762157b13251830450cbd5046291d02ac54a82b182f946bd85e93e17a28c8b04d87b0fe22c7d13e2c4314bd88b15227c52a5a688518a1a7218a5485e93922d3318c1f44d4c51162658f06693507d1562d633457076b68c2ab210a4f93626a026ab24d83b2421456d1644e423a9689a8fa63d151fc5ec5ad911225152716b0991ec998ab0943343f0d3959344c596350c58d9b0cd061346348751334746895215618c38a5e5994219625c17c2189730c264a3166342116628509421e447b42564a695516223a4d44d5693144a8ca2c2a1832c204a328453030c8b1bc9a88f08b2ac11c6a9462cc5891206f2aabd9431552c4690c30a326a5945093e32c5995a0b153427c58a5a4d43a8ad0de146459a2548a18531352cc14330c8b2a42d2a296317f28ea18c65d8a78bc8d15ac9d856816966ac82cd8f524b996317317622d83061a76a1a4e5a817d730c530c2d46b0561ec5040d24f9861d86ccc51523984fa4e15b30cab0fe2fe5ed330c30a38abada999353266fcd396f27c4b4a30c34ecc198f17f31e5ec0984306612cd993b5cc9b09f09993eb692726a1ec4f17626614618628c3a9522ec10251973284590c50a330c4cc629421461f498834a5a3345e83ea92292298629834cca90b69529ab221529382145e8c598a2ac38ae64d427cc31cc8b13b0b79471ec218573366897b0e60c527c6a89d8be946292a68cd34e66ca3a82458b504db06998c1827c378530ae54a762c4c313b2ed430c79861eccd838861829ac8b6638b1e28c14c7b14766c56ada1223441a25556d2a4322554a2936508ad5ac2ae5adb30c351c345a34d413c548d08fe939432ccbf)
(k 9 23 0x23a4bd4f08b504c78ab12d2d44c8a2ace658d104c432c8b14159c9b04f1c4485b308b5443f8c524ec18315832ac1d90668c14c2784d8a08b513c5245091631421ca332d7305b56720d6313e0c524eb38991bf03e9460f64b8761fc3f0162aa3865aca39631a262ca4a6a94849c3f63c314584910790865685f92a0b62ac890c50b52b49904b8b668816c970fe4289b27c4d49383e92a4c417a948d10944a4ab22c25c3c83ca921066884b8b995613509d2159c244688548972fda312763c25c15cab22c5902d8988d10ec971062b41a21d8aa1a2d198f0fe27cc130c2d4504bd8a6116418a315a1425940578c617a629420c6b086f0bd2c23c916b5835432ac21aa4486a97a1791ecad1852c29796a0fa2f6c29732c217ab393129aa099609092e458ad14609cd114d14d4c449d4904d0ba628264951b40d2628fa2f4314528628890e62ecb113e22c608194b51465489f93226a25439a920c54b53125c0f632839ace176458b687d27e5343334427cad30c18445829213cb558498812f15c7b284ad32c30c831a21ccb3018a549492f64d8732761272424c4c525a2f45ad491aa458628988ba0fab689da5a2cc5358b14a6883997b2765898617608b30c489362cc518cd20caf97ea1809f3152d5ac0fd27045ad64b49c9412d2514215855ac908713149894915a62c2623149b4fc53d7b2b65f850cbf51c4180fc65292136262549560cdabeab822c7150c2c4388a6142b597e1570b150d311312ac5d0bf28c284549320a128c4289934415f16d5b0851652841e52d1864d8a92b422c832cc2f45691d29a23c474a901f4a930cab1625a82acb58a79312ca5044c4b0a3a524512a44a4b5a4e2d62cc3993f2f6de8b2a422ce2b4a48b308b3153932d33))))
(k 9 21 0xc52668d88d922294a2860c1dd630ada9a634c31668d8a08458938bb91650d270a93146ca821435bd3b196a6a362769989a11b1759d0a95a42ae4ed1b18a514a393f13b4bc939672b4af96a15b1164eca7a3650c2ad332825f82ac1d4628a51735b49a8a4862af64d43c8bb2d41865a92e133254ab46c46cc11b2a088947407946c2cc999522ecbf2d225ccd0584cb24e0ab2cc28d3518a0c255c629351521bccd1a50c50cd2a57729299a3613326c9d87b1163544189350ca283c91d2ed411332b40a918a8d96aaa9420b357c939431574ec50c6599b099942af95b31e13632c58a766a8bb2de1734ec5b4bd9652e212aa6ab65fc4ec26c5344749556cd0866ab2bd89db12166cd8d1996a78a78cb4cc095504689330a14ed6d0b35ec6185887318662847430cc55ecab97f2662f69d97315b65c2a47f2d57714d2f229a9d8b350c2852746c50c99a8a96830c328b559c1a24d84a9862d454a5a25a5d8da8549868e8938d48688c30c325d671424db4e05495d5ec9b16a49cab0999566686183b9565685684db7e146354568c30be4483a8ba2ba248558bb1369c94d1333346ca8a12734461933156352d595d0ab33529055c5085326c949aa1aa4b54301fca30a32a428d1d286136619aa335b51292ac62a760ad2841272c55b2d4378a68d12ba4bd4112d0bf16a0cd2ac2baa48952854109b1c57b0548a35047f0cd156628a4adaab89382925492d29a26da955cc31891492bad2a660c511d254c31a35042a4b54ec344618a30b514d1bc688c3525430bd949504524c515a1422a45a8c52668e8a4aaa51430d6d0c52ba335430a94bd7f46d23))))))
(br 134
(br 108
(k 6 14 0x4eccb18249ca8aaa2d6127204989968c8af9274e417d55c4b9962fc60a3a5689310225caa94727615a60aca1275555904ad294650b05248d17eaa85d0eaa684196226428cdd)
(k 10 29 0x11cc4ace5e4ab08b1bcd2996272468659aa2d659a821965052d1412fc6ea66057ccb3365ad411412fc6ea66b18ab92d1770b309326665ae64f4a7a8297825cc30cb4cc96a6e186cb85f93725a93832d3712d15526e4b4928ad2925a8bf26237466a661962cc9f94f30249cacad6a88504194cb4ccab8a89414dc4ed2754c2ac55c9b9811255648e93132c4ccaf1260bb93123ab998f166659810a88528b1a6628e8e9810dea09962c2ab96ac48bf1ba9582486596a10224c619462a22fd5324e5d82bcad1962c2aa8dd1614b40fe968dd2d29c8959aa898ac94130212f5049b84dc40aa25045d9962a22b497a5a5a96116312f29a4946a96a5842042644b440955256658d516a44c2bd37295332ac15a6582824dc619964ed512d45792e1326ea162662b42b52b0c328c4bd1d0b52ea4745d49991a4e4275611312829789992f2d63a85444c5334a49b897ab249c8105926e4e41652f07912e3894a2c2604a08b09394750b32c504978504595614bc5057d0de282ac9968d811d2a4cb24223aa082a95a4b4a48939415ac1520510e254a3a658ad29e335574cc1528e8474328a39451c46285132d6113f20432d4126e2b2569214ac22c4cc2d5772be55ca79595044cc9390218616d51cac9270aca569f99616a2e6958e219aa48af25ab082668eac26e4acaa617625665a42054a820c35055916d5c430c99a42658658611a40c2b98812422f8a48cb1c51b4bc08e5982951d15a6591b2924b45792b4e44cc15e9791b1dc4e53704b034ab2979390ba2bc37a9213718490a5a25a484a08b28a263cbb97125212e8e85a8de12b4745295228a408b095d2d25142cd1b2e23269089baa2ac996859328c85b53724a4cc95855a722825245795324a9782952f097a369ba762765682a4ab0a925e9b9aa26e3546289ba4a5f85052f2264cc5fabe37428d2d0b31530ab9564ed3357ca88578a3276958ab851a765d8a68af1aa938af8a4a4e2cc618ad2a21394b4a305a95e57c568bf5343745fa4a89825c9ca5a0ee3552f0b349453c5a9250ee0ba97a922724cc6a8c34ec2669d83f8d25684cc9913657a169484dcbb137236618b193625a2660b35652508d8b356495a82859470c34dc4ccd509d9475051d1412b2948968d529aa888e90b15e4d88584b86290aa093711b474948af10b3541e4a318c4e5272ac494a788904c8b3a5a85a765549f897a6e49c355131271029990617609930c7726e49c4bca08d218644d5f0cba92aa89791b09942c6aa5a1465796a0ee2669d88524a2b4bf1ba909621491468d88e9962bc474bb2b654c54c32ca34ac2be9d89d99649d290c30fa4a4b5a260835a44c9532262d2618a88cb5eca2a1618632c4745449da5242ca492e2a21969490b2921861a4418a492f28c196a8a522bc9750432c30d0b26e032a822250b27e4191313c0992525250b5048e9770c55842829d8cb12942c3b98630865a4e5a8930929462ec9393325618a899291260c51529dabe5f84e4a4a6e26e5449392b09596a89893852aa2998bb08915257ca986924e4ccbf4a44a4294c79572d5215544dc55c25d2f2164a52b11d21650426411d55d0b2d6a094710b4a53724e2822652f32c23a04991a308992944c45dca991a20c938654a419c9396a65a6626e1962d432d6b216999861bf09711a49c4cafa1322489bb2665866a928da326089689691a49c2345d8a908d18a9b9270bb242294b54ec234b312d4cc2d462a5625a57c22ac685f92d44c4dc8d1374bc938939761392fd212ae9d83545f986998152af95725e22c93a765a8999661762bc49a569485dc8d9a34bc4a5331862569ca320772ec23628220c6f0394942c45d2ca25e9491a1522d430cad1362c4d54b42b24a49b94f2829782653746c60a3210626caf42cd1))
(br 138
(br 104
(k 9 20 0x2860569764c44d9251433544784ec96a26504a34a49784b46a94652ca188b1269583a860a268c835494822d294ed37129464c308ca5225a97a364b860a162323c80ad5b4484495492ecd50b130c8c91301e4852ec0ea5d84e962a489795e1468987308530d370a31820e60ca1cca306926cad0b48a31825d89d14a244d50a31aa61a524b89295713e518850bb354bda86292a88c326a3140fa4e53729a23ca489304d95d2929b851a9a6a89d849a4a4eac61814953d0274b1169079146a49aa9b92126ab69270af0d5214608a18bb24c5989a89d8e251a262da8c906034a6e494971374ed1b48c2729184ac811525253516644c3484e5232925049a9620b346ca50ad0b14d43e86909a9414e48c90210a528c142c4d418248d0b2822165a4b10b109ba8291a364d891a2628645893354a111304294d5044ac9a89d09b4dc589414e412458a4a14a2c4a91572d21663ca3691931030c1f4bb22628c2ec630508fa9ca466a931152a48528932828c85742049d12a2a53b0a31862cca507d1aa494488b48a3294494899824994911b4b4354b14a4bf)
(k 10 20 0x8595a3e88b046a6a61885a4a21652850d1b15624d410e21561262b4124b32349583782ac912345e8a0a4a85855c3886e1562494a6581fd411414944d4c348c52432ca526a4b4a313512529e9784691650414a458aca1625e4e935156658598a784799614146d2542c9ba862962742ec8f20c2b42ec8f1562049315d44c0af1f53524a5185289ba4a5041bc44d2523d232842fc3785f86586f2c29b8c3226474950cb2a20bd2fc55ac25047d11d19a2c253c9192b193195544b086f0f26195a11a459415240ca8c798d6448d48cad0ab0cd2354112a1c44ec354ab0ad2bc30c9714314b2acac9963282ccad0e21865e97e92819452aa25044085f89285d0618d23299648806f1a48d13a658a51025847f0bd1c432c30c6914a4b43894611e1765e92f0bb146ab87125a2bc7d04b8ca82055d5648d0712f5250378931464b88124a2a2122658c7a1646a9e1e425a18d2eeba93524446d271024687930c205612b5190478ad494dd4a411b113236928a593732c24ca5046996335411461462ba659160691961265691a15a4e9869495206591a25c558a094245832c08d294a118a45a32ae925014a8ca526593b30d2f06194a28c478cd1d431265a3a0ca52cd50579132a455d252764e449461a5e354814c420c6a897a7626e8e8568a0a4a3750b04952f1468c8bf4ac89830a469084dd3b21644c61d231ba4ac1869d8292b18b30bb50d41042a3a618629468d83553b2369289d91b44c95a6213123637848c37455a920611dcb31572ecad0558ee6a85582ac6ea922ae5da4615a8988323c2b4a309b1ba0bb48c770ad2465588308328c22628cad0e23745f8568a32364d8b69d809b25c3f91a568bf1ba5e8518418e257a4a08d27e4ec96844cbf1dcad30c1bc0ab1bd2507730cad1134b44843b91e2bc954a4b114326e20c4a84194325658d0b0a13549d89d91b2fc24d1d09114f28cbd89791b09b15e85a3222628c499420934a48991d2fc7d11d04197b2ae50d0b0a14ec28458c6f2728d86590b1853714313746c4997e0c213e4dc53c812521cd0b14346c51a32a088d96d26e24c28426cbb17e1cc4190b0a94f44e49491d0bb2ae8d94220c5789a9462fd492163e846d571841845188321662826c93a362bcbe88325228d19126a09131194ad2310b23621632c50d1b0a344d290a186f32c8d8a692942d3708da165089b90b3544644ed1326e46cbf1290a89434a4a4939129464418a109b26e8581f5292da2b28591eab87f026cbb13e2a5570fe284a09aa0950fa498d544c2c65ad492da15742d7131e8d86a816a521292365348d142286a093611a5891928d234940cb9431dd2923692841a7a09492a4b93931e2344f53f13e17a92a6e09ab9a4fd292da46cad26212e04f97a919351968d883020a36978528810568ee21c4f90b14632c8d1a31bc4b8834a421648c4daf61963183c93e20d3708305199646c8d1951930cc1))
(br 140
(br 133
(br 96
(k 9 25 0x36af64689714c9908f4740ed2314a5088112308c224248af242188b99230fc2bc479431342bc5b0a10af604a486712b23d1310e24604fa365291d0a52661fc8f0f62de29815c1711e4c9424d82048d0a90fa0a62353308d50c9b09f26414c4d88109b4948992e12e2b45089b0ba3d97a09706895e1354326c0ca34627d1b08f474a483e8532f49b0ea50826c1c9423d8c603e90e5e88f1a21323789b09b0ae318508f6204790d6014c3e8812f48d0de4d87b0f239854850cad0a21125493e1524b84b94a2ce27c9b30c1f48d96a26612e5d82b25e1d4528a129214a2ec570e60fc26c508b60aa478c320c08f26aa98652de4a4830e61064f9b21422a6284a794325e1028d92e4cc2ec83097294398a903b0b514353c89830a66a984093d0de4744f24a07b0e64cd53264af04b8610ea20c4c84f0ba1bd531fc25c2d45089b8bb2642d51354c9793321c14a264548ad0fe20d7b30c16a999431531762a6528762f41b58f24a2a44c91e1064d84189a85a8368c24bc54d4f2948f0e61ec3f84dca11025789107306f68c9b09110e6184787f2a46314f15a2a43f8871222642049b1420ea2f4528528b613644c6291a4781842044caba478ad04d15a9496a0bd20497094925234514bd1355b45b499a8209e488a991315d4cc4c86d564654accb)
(br 101
(k 9 21 0x8729420c4088f1565c42bc8e88d5643c87f14f2446284cd5d4d44b88e88d5046f0af15a63c59a4a1760ce20cab1662989a9332f449457437a825642ec5a49baba25c96a6a3421c44b94a24a8e8ad2d423a2c85695d2725049e94517a4084194a2c22e8559a90be9a8c98ab15ebb8a788328664c50d1b0418c299899a720ab4cc7312f55c7714f1372ae53c1fd1b04d8f13d25a419762a6899931862de218730c346c0a6a987318626cbd1531534e4928c36dc46da31431dc574578bd18621c4d857a7268d331332869789e1222862acbd8bb30625c56499ae62185313928a4cd1317b0a609744d930862265d85ad1360ccd9731362ad6f0530972ad534ac244484790912ac484bb14232631a4d4564832ec2e850aba035872ac8af10e1dc612d42de9a89284b4dc2d4a12e657c2e8792f41e41e44396a2ac0ee3893a13a448ad0b52841dc4192216a358af294b32645942aec689b1a11245a8d21546bd292662d625237b2a1a11553502e97a25240ad212946ca893317a4d4911652524d49e8a086f5f4a509e8922669284c8378815749e84d24aa084d95a0ea4d4928ad12eb084944d95a504b4899a7a29427a2e8ad55c234569575f4910ad24a508468c9aba11a5749915d5049e8a55440ea9a8a88ad11a4c8559222c252a5aac83789284306b31e399561224cc5095e1564ccb51330e6618174732cc3f82187325d7709913d5442aab093d1424d5330a126a1bc4789707354d4313326e4b4b504ba86928b49334e51308914a1d40ca55aa211a11a99a8211e3f8970e20d6494b51a30a250a3a5488e85045096a5282354325c5485295a30cd9)
(k 10 23 0xb50bd1532ec4d94212f05ec8d0e422c5a97a50a6a1e43485d2cc398598b5364334ab0349524b43a88d0524d122c0f44bca513a474a12d427a474551430b491a44c8e8922d4a9091a6a0da234a125268892a5a5d88d822a4a1029982a88b2d452822d4326e32a9991d24644ca90d611616a408f61cc05a9586313e22426e5088da66458298a91143e93624a142459225e814d250f227c508a5286102419393648f0b6951286b78419210832ac5e96b246a4881052906478a08bd0a105594250d6f20c1715d11e2e62454117c294574a89735b4710830b32842845f0b32bc314478a152417cbd584116bf834559524294971562b22b23b9069485d86d06d2cc4f4b51590a155ca89355242d43587b1762844b8ab28648caf05995e2945cca10cea96ca848b025ec9a9434b45b44084594a2da619232f53704ea6a2841165295e083294ab0156369215944788d284bb0d15c413a5799a14a618c50388ee0bb2945994214a918308712a4284c547431e8e8ae8cd1565c4a11522da908c51a43345b5450cd274266514af2caae8918a118a4d51d50426a908811130974dc458b32845045091a03716622c9d073544508812421023f8b89123897a9c8a0813a38a52484b50e60da274d113323c1bcbb0910772d49a95611d5bcc511d5844a54518101ea8a0dab788105a5a8ab284156508574a12ec598598d627a408949869496a5998b28a5844d8810328522422c9561bc0dc4085f314204830b327422ca10a911e688cd1dd571210488b2104771020d625ca90411223e85588112e1ec9d02ccb522c711410e2668459421525d89b1a2578a28288505492d44b14324419448851054252919712c22e29a8b50e49089b85da46508489211740eecb88f0d61cc3d89b116284979025e8175372c218aa28acb2a6244dc3909b22637a5a9283b96f0918eeab8bb02eab24d4919662ae2ac9f157116cb81225a8ee1125e85daba51417a51557292928ab96b09eab25ad4914a54d4f0b35dc2905844097a5142d5590a53705a8d22f440957594122a48bd26e18a68a5a17a16abc94209d0e62a4b31161bc5d8a50368bb2943f88d0fa5085099a3145f1410b525208f4dc8b11264c22c790bb334bd0de12f29e5989f0de2a45281992355c494a288b2d4668ee25c2945a8bd2847146c990b511a14426a2bc8d0af4a421c4f87f11a5aa460772a4348a109c50ab21fc245352723346c89d0d20995645084ca6a5a8720e2242348961321220fe1cc8d34424ab59451c4234578d94d4b092117428a2ae4849b8915644a52d1424c9391e41525987913e1215649905249956416a55d292a4378ee16c122ac82e9521bd2d0a91d93453530c364668af0c34a43785b0d65288f12e3420e69482bd3511a15e489322944e8971524d8528494508308eeac81ba6a29452513139142969325585283695e1c49a824a4dc38847a6a4caf224ab591309923448c2daba2a6a78b528408d2bca9aa25852915905b2345a85aa461e4d1055cd12262848d2a4bb055c772ec4d8a50f22ac07f26d3514f12b26426d352eca12041ec5c4a888108f136508890a525cbb15e4cc0a2598972446185d891936548d92f4ad)))
(k 10 24 0x11b2822fe52823d252621312d63894724a2cd1b08dafe608c685a95a5f49285d2ba4f428c8132c2b4ba9431a40d24e94312234427465a4a294548958275255ac7d054aae13a2d5432342562955d12227c194a191a6083e8468e232d1b14911b5fc1bccb0bf494ad5dc15d1642d58d2c265a4e948518ea08f494244ad24e28a918948c326a53cc12da5e8948ab85496a4d4cb1515f44a49297d28c28c45ade152a98928ab8a34a43998229611a304cb4e51d06f14514752d5927e5c4524bea6a0909492e25e85a94956451860857553336329991532f41825e986c09765ad4317d1492f260d351469c82f4478a31a29c8ab143304a505144796917a9c8a92ec2d8c98d615ab589ba56132284ab052a7251aca0bd2863654b15e2861f427c7b24c30cb097605dc524b5264998a91824dd4b50c50cbb0790bd50c3d8bb30cad1510da4cc568304b5266a19462a624d2b15615d54427431e5aaba3d8a58ae16ab282ba662662fe57d4b24e5dc9b8a894b54cc30ca85daf23b93709e15f30c274a5aee598d496f2a2a9a86132122b8821c469322aca286f0994cd5115136425a234992d42f4469521862bac98d919325a514d09325f4132a59330e2365710912fab08d794516a13296aa224ad66582b4bb0468c32b45d93d52c5241247b28cd10912562f451831e48b1a5749e8bd13a2662b44e951204cb0711451352566585ea922569985e9332fab08a32444ac2f477204b881c4244b52f4568cd5441ec6188324c9903d8bb264418ab1a1312658a32bc2341f42b4710ca25cbd10628c2d463c9595a6584f8bb196579820812fc4184096a2f432cc33640972b44ca9628c1a52b14515a6c84f89713220caf1892ecd14946245a4aead6256cd82d4bb2de0d95532c6c8aaa921b2264a49551a5470a4a8e4f96514b2d261849466a965959705e8a49865a42ccd951c524a316f2ba5a48d0a48d951c669b731eb596561c292c3a66352b98b496f50c6842d46895d6a4cb98f262334b4aa616151cae8b51a26fc525a902faa6a18a2ae60c163cc998d52c66a4e15330c1563b93332cb589293e156c7865ae65946892d14b3657f0a59322a660863d4b0c14aca182faa625699996132584a597d266968598b53441465a8a391a6c85599abba369485d8a3a9610e1f4930ab1591690a552ca892d284b502ed4b142544b52a42b25a982658a28cb0b5194264ab12d1ec2a4a330c11e49852cc2abe574a882a4a50ab2854717b5dccb0a115651a6619628432c8f0a528c51423ca12242f46286108f2858b07f2a428a508a32ac186659820bb1461ec991f42ad4b09318615e5589b99699a720af14932c498c25c43e8c50990932665e8c516a20c578a289d12628a5e9961320ca5a8cd2cc2563d8af1965185d8a32aca108f1692acb08612520fe4cc512a42842ec4796a1335842ed4533423ca90a928c710a12962925d8a4b1e2565785d8e60932844b87f16a30cbd0a132cc149432c608959466ca3a8992f))
(br 142
(k 9 21 0x9892b08d137584234266af9523744493d4a4bd86185f9821825a85487f4941aaa58c49962be60a52988a585853127a60a6a18214630465a726285f82c48f4c4558cb0c1051d8152d25272948949ba24a50aa289891863cac89326a3145094505495f4a4b497e48d2514b24a6594d0a58d5304a2a7289a921315a46e8a32ae4cc13b0c32a42a4b5096a9a62a2613b1428995d10a9a89b11327692851a9e989620c31465dd311762fcc10b69370b6a6e608dd44cc49354e493a360a12c44c92511b48ca69395041610bc932969424c4619391ba13226a4dc6e86596a8d94d3140e2264d51865355f2a206296a9b9233041a52841e4bf214609391ba99a2653ca0a42057a4a4b55912b26ebe8a5092895a462461594944f499a365087112a6642464d8731332bcc515715709b46ca129aa4a6e4a5410cb226196224a5a7a31452c32d3d494b53040924cc3f8974949e8a79412d491826ca10e632c61982234bc8ab5045a81362eca1156a08b55246286a9629b82669ba4a4b491894a92959520529731864cd3706a93646c35427a4d93e525371492ed2313354cc10a144c504589564b5391490b5266958c51824f4a7941484152156998832269292d3750b0a09272ee53d1b2461821422a43885bcb532a2b6a09692769a94f46ca88a9a464a531032d5309a8a152cbc94f14f1465f94146ca89294c44c53d2beab9390a916224c60828d352361c94528413a509264a54114b1642825f8fa14228c548bd162c384e84e97e4a55f049a96388588c120c2842a45e87b18232c85899162479291063781957d1424b8b79450b791e51493a8228214f2b6a091e8d8acabe29e988a0a520a123c5197e5a8958ab94f46c9d92908b0934a4658731311621665087108f2fd1b52c4b8a0abe2be11b42cb5515690a919746ca8828d4557cb3a46928548a8847a965f88d1964e51307517e4ac4c88d89a96a57ca8946534498bd374d9)
(br 133
(k 10 26 0x2865341821795252b2ec524c30a12b46281065da9223c4f95715e2ccd10265572849b48c5342852b25e504ab055d2b48c1429592f1962b4b51062822d4ab0354b52e2509414f5551ba25620ca785d8b3a460bb2d5571dc09b2b49d11e2ec668a688d0288d2568b5524ab0398ee3344b8713749b83264ccab44c4186a96a4dc61a760ad16626c8d0569364b8dd1865e8918b512b26caf0588910bd15e30c971572cd2327632c2924388d2cc4089f0714ecad17a25c4dccb17622c2548f2d432c20461a6e52c4ad231374ec6543ea920952266a9232bcab07108f204589512766e95206a96a2ad554841492ad6328620c2acab8b532c669450b54842ae919431862cc6703e89532c918712424885986e8a18eea485a97a4ec578831ec524855042bc15e3b94912a5582bca4a46348244ab1bc5e8970910ca0e25e93b1515642a8952d41f4598ab0bd1a4dd0c79ba1ba1ba46883157274668971dc2ae9183f9baa084b8770c416630c770fc106374772565053b1a31ba25cbd1234dc0952ac174dd1dcb50918952ac958bb2bcb104f0ee57c3788d056aa24b996156909321350a948c55c2c4ab2bc5e8cb03e956a08a292e12e15932cab17a9b8ab8af20d294e430c4ed290af12e52426c5656726e55d290851363782f4469365242b5574e42b42bc971ac1432f49f1762bc7309f1132b426c4bace61a4628665858858a4609f31e9195e418296a4ace094a7a328a093253c5694932c29615a328954a49f1374ac9196a28a9098214117a5a8c515957c568ab1ba0bd4dc46c0e49e92b12b1bd4309b93655d2314332c41a82484c114117a214af86d15a4d46e8992c44846589b2be2a4589372466a9422ae4d4ae9690d54e455cb1081166c78599510834a458cac84d9aa11a4784693a1768d86089116d490d198f354af017d5648d4dc8daae2bc8509d26a27246c9bab22344dc990911826a86a82b55756551285230d50948b31dc2844a4b31a5572421aa0ee22c8f0f620c4889f02b8d22968d9352cd4908b2bcb50a59764dd3b14911a2365a8b3a46075162264a107f2342a4912425345bcaf16ac08ac85dac626e10a468cc842ab219ca78b316a2449d0ac9762cc7b08d18660afa0c313eb1b1a535570b11822365a85a91a9da826884ac6896a32c0771942facb9852563e94d1a25b4b55042644b9821325984e83e9025084e9231221a25986d09d284568429865885a8409165e9b2928544468a89762d4544610b5aa248d490bb2c4d52c224631e58a3605d56c9d8ad98614254c4b8b34ac07a2ea861321969994a14a54cd126a1593552348420c508494c49aa2f4b8a429e85a82f26a93225c588c515a11e28a524b113b2b26a8bd494a68588cb4cc618d14849ca2608b16a6a85794254816648cb09a2928cb5046e850830c390dea8a6e1ba16a68a523652d)
(k 10 28 0x2ee1a228a4d41869a8a3852d6726a4f5491494fcaf9aa534d12a22ad23059d2b23426ad699b1af30c5e95a18607d15a9a84b91a2f4478af52cb509aa46544b084fa860394d52b5542341dd2320c2864d4ad04fa7646ca31762eea897e266644a880a9563544b85a91a27c2d4c8b124885e8ad0fab09431812d6a88a89672fe998c152c54431aa5a9228e5598f0912bc9c8b3a765fd23017a5a81f53d15a6592217aa88c152c194935dc1566584892313b31e5a8ca0bb52cbd0a5a7699abe0b313b30c48ca31a4b08c11022f4bf2a448c5dc91a920f60a32fc5d94b4ed5f14b0488d22a251a925a82be41a463124b95e68a52375131230d10d11421a29a97129a5649d8ab48c6585345faaa31e1869da9616a23650d3b3045549d9260b512223d4b27691850d231465784e89132c2fc329563752944d31077504292555350a31aa30d3b05d9454c41aa68868a8e9c850d494fca8a462f40ad1469193b4c44c94d2b22966a88517a8d8c113b14b0b51a44d41529594b1a4bf05aa962444ed2b1dc234549ba898958b52bca09370a2951296276488b31514ac15248a9289a460ee0e20e25a8dd2ec234b32824dc244bf1365e8c7aae949620aa97e9d92b2862b24d51b0910552629a95f12616622c498b11131c54313520c11e5a92ea5823d4b54428c9a9511022a40bf55cc5a6a0961065185b57c52d51049b1295a5215a18659a369184d4af8fe12e5494311b2d493a8211b27456545284d902b4990b51326893926649424e688bd2663042b449c68a7a4e44d4a8aca9b8ab4a42525a86184b996608afa662ac928a155424ec986294623c1063884183b17608125cc34ec4ecbf0c3276ada8618a15e68afe186ba82d92b0992ec559421462ec6a96a1860931432bc7127618c629a22ad4d48c6ea2650521050d230b52664f44a8c324a6a8a90a18a1ae25944954d14a9188d4c42c53944c9394106ca465645e8991aa4851b0ad2921fc5d89b4a41764a44ba2623493931256059c8d4951311e4a48da4624235450d292724ac98a7651ca09a29692f)))))))
(k 0 0 0x0)))))))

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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1.H2 := by
  intro c p hlo hhi w0 w1 w2 w3 w4 w5 w6 w7 hr hb hs h3 h16
  have h1 : 108 ≤ p := hlo
  have h2 : p ≤ 108 := hhi
  have hc : p = 107 + 1 := by omega
  subst hc
  exact one_case (by decide) closed107 (fact_or (redAt hr) (redAt w7)) (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt hb) (blueAt w0)) (blueAt w1)) (blueAt w2)) (blueAt w3)) (blueAt w4)) (blueAt w5)) (blueAt w6)) hs h3 h16

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1.H2 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2.result
