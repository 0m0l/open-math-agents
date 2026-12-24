import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H1.R1.H4.R1.H2`: the innermost unequal reflection pair
is p = 108, the pairs inside p are folded, and 5 more cell(s) are fixed.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
The reflection step (`foldM`) reverses every lane.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2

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
theorem closed107 : ClosedState 108 238 ((Nat.lor (Nat.shiftLeft 1 107) (Nat.shiftLeft 1 131)), (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 130) (Nat.shiftLeft 1 115)) (Nat.shiftLeft 1 117)) (Nat.shiftLeft 1 113)) (Nat.shiftLeft 1 109))) :=
(br 116
(br 108
(k 8 18 0x51d2112146426c831828c9592742d51109f31c4082752117109d13e2de4790631d195b4222222638814644650923418d46490821274408c7222a0841888a8a918af8a7a4645ca0888a12ad841972161444a48791172669e82fe47cb74a4b519907907957c938a92d44e95151428a5aa4229a5141e5114c44c50908f25649c9f93b27a51c20d232625642d509554256a69512921092dc469232a29e890a625654b33448462ca0841aa623c63a3218e8884dab62b6918b925c14d48d29284698444b516213e50c4ed191191fc5bcc791e232b993f4a40fa5293d29a2b44a8cd16256488a8a16216aa2897142304ac88152c20c4a51916252cad94912925440ac231c5c82b261898898a221268b94b2e4a51472ca4a8272529862b54d04289530c849170fe588b291a2564f56f08129a2e5610c316f23c14261a7e9488b98e0a14a44a4a694a2864fc4a52b4444a4951292c4b534d15)
(br 132
(br 138
(k 10 24 0x29226615e0fa434d524c5185199a5c86b1121aa1468e93a2b40cd594af2dc234b10af10a5f4a485947114722e2e2b585ba962a4b14cc2bca29493549e84acb14e42146aabe1722ac1c42bc913553518b08d2b6c68d6b3a352be93d2c28885bc444b896b31d5513a2e44d4b99aa9386a8b14bcb50388535172ae999312c4625350cd142978598c70a698e51cb15945242aa8b92f2c5590509522aa4fc5798213e66866ad231d1d11d14915a56d2b4442861ab24c55a561265098e18e444c995b22e5192f2c612629251a9611128c3f90d0b131d3f57c0399022445895e15e86a961665a89f18e6a97e18e11e2aca922e2d448830430ca115a1ec4acd393e638ab0b496a868cd0348c70ad2d49112a15a5bcad30ca489312a091144594abb2286886a7210d5e5c108b21a524a591368428e86b12608cd0c723c19a5095646a6a2aa4e84a8ab1525242bc5491e0a1956a687b2566390d09d0959332350d15631d890c74bc434958a95f41272fa4b8ea2fc15e5fb262dc50ab25884fca912b16e49c568b7a7e2fc25613e9f9822da5b95233c9d0ab15a2c48f0b713e2acc08479495841fc713342acad86b0fe13e284950a11a43049d07f14470c468a4a4e5882b4c309d284498ab16b2c54305ac9524ec78b35841d416ca1161342618ab162548cd31d1d05b92a050c712be959624cc6186b07522c4998e56c2d4638398c3254ad95211a0fe6399a19a2da6392b5f430c27c4aca931c31ccd08f5756109f0c325426a5a98e2442c95d06192a334a909518e5789314218e56850cc71362fc5696255a2222e022d352443694721a5ab222cc24c49ca49436449a98e16d2c49a867ab254833ca90e23085a82a4b512e27c3b90d244618b317e0ea6385f8b1185a1054a9a5942e95917e33c4988b8c21224eac216a31c2c50d15ac0855cc318e9881c445ca94c4cd3552d1310a595e3544bc6a98e4f4ab92725aa6886ab218e18e98835463ae22ae31d3125a548266b58869162caa591a1d4899453042aca108d01a47524463945644b88d51425aa6a057857ab228c99a8e59caa8aca9e544a293d0b54e44bd4d434899628c8508548ad24c0a22666087124c31c55942262578508c14b41f45090d26233438851982b28608558c131c668c20869824996516a3591a04a9269a88697e3043a8cd204182514ad1fc2fc668c1564182584be8cdae229a508b8aee26a9691a12d234c0b121161824c4b09452544d50d594285592dc1165b8508b72e2548499453045f84a85a43c92a05ab0885169234932e422e5b8fe1021fccd474304254408b795128e15f50d1d5242b42a4a110a9589aa9a25e2b51721a3a84696a6183a89305a9562045ca560fe2a4cd07510224c4ccb945c156224ad1061c4548b905595a4698e888978af1495142aa4a8558715245a84b15b1acb384aa566385791716518c3d94b0420dc639720b7554b58a7a5a4640dc31a5e1552545c9654ad0d2c4d3)
(k 10 25 0x12717c5b8419824b44b4b505796a25a6693214228a5589f8c296f2b2938c0aa64183c96b27eb297a14149c97ac60b52645e82049f19a01da4e5a97b2ca5e9062dc4d0bd16529a0fe106484972f44dabe2f68e831c4fa3a2345a89088d2f42fd2f25aa195156c5040c28ba5a2822f5211172a631d1905e8ab214638ad474a2ada11d1224c49391a5c8344b5057a8216e96860aca8685585587510ab689692a11aad84a85a8974b4918a117e4f48c9362e42da26d2d0c128e8c8b388c861142b592150422eb5a9a49c4085f863a5e919065e82da26c868b6a465e88716eb2955102264cd0918b7152968812aa5144f51924e1a2a68ad5642f451d552b2242919191191522322b68b97a116688c705b12f485232b224295a5a17e2f4850bd514d502fcd3146968a194f06b56cb588b232274959270579565498e2e460822cab25a09713145c90a5a1569e89a9725785493a15626c2497e09a9529696531c0fe54a4611a2ce549273540d52bd6d0834b463a3223248c4e84a8c710a9698226a5c46894912d44495a8a5e88c8a0a4612a2f25448d1231d490846ae2a48505495342744ab021352f2584388911a24689d4b42b66884295e2aca689d0752e5650a898e2b49913518248c4e84e98e0832bd190c126c5b85589711a6242dc5ad414d4a92f422c2ce549192f431cab2a22da5f8ad1a22562a4b93550d24d331471194cc13e4b8a296aab93f0aaada5785785aa66b2868a4e0ab48c8c8568f615124c5e9652264bd5b31c25e8c9492b65049f8a8a4622e52449a6615e89891a4ea683266a89f133444b5064d472d45bb162842466aafa12e2a4c713f27e2bc3697d29a354b551c4e94922649c15e0469996a30469a2e142638b35bc25616ec89852d4b69192261dc4f8b30b51a61471a25aade304518c745d65031c752262de8b845d4764cb50a196a4e8a10d55f55b12b0af45c8c89182fa2e29ec48a1286465332f422e6993f0559a69595a9681571452bd194e451857cb69193164b82fc1acb74fc498b313f25d4b02f48d2d47b03fa7e2bc9b16528d2d51c17d11917caf0b52a44b4732a225a8ba8e15e518c72ac69851851a825142a4971415445044b55b12a5a8bf15b34c2a2a29392e52b1410a30bf5042fd2b51c524c70bf34c97a4622e1364984da4609b48d7b028d2326c09730452cb512c5f84d92d2ae41a32a389689b14725a5a96e16f11e4d8a909b34c2dd7f1174fc63ad612326c2464da5aad85483889b0578be8c8a4aa2a388ca5e20417c930c748c698478ea558524bf2ca2f4498a30ee56c24d6f12353c31869a5e16d2ca6252d4fc53c9695746446497aa61bf4b4c71ac0e29695b13f2ac16e579a61a65c8bf4ad334348e89685f98227250cc72a234c45c45c9f84e8ab2f431d2d17c2f49689abf8464608c724e4fc6944e8c156cbd20c18e558638af22e8c8d3056a2e96ada11128222857ca1a5a4bc9c89fa4e4ac45d192f4b506388b96a18e938c12f42dc4295a515490b59192f62d6464834cca394b23a156978a08a08c74b4578579a61414ad5156c57c4ccd323211a4654b0bd4ac1acb71342d4a693323a594a2a928686986395a08d52ca097a5ca7a5881ac388a28898a093325e418a29326a95d04e9aa9691d0d54342266a95213a434b10d52b4079484d51162248e889932434548ad1bc9a95e245190ad28c49c45899893a5621a45a5a2ca25a256a092722652cd508ca1aaa852cd523a4342cc868715045ca6a578435330d69184ad0d2462b4a32342bc05b504bd1229a8a32324f42a52d2840af26c4cc9d24e5e85c89d057a6a2ca2669aa5a26a9791d1354ac1952315b2562a848d332150d2342f4459350ca2b4a130447423aab8a94346a8bd2fc1522849b04d9069192b09d133434a994617a15228d2113544c8ea9615115752d230ce5e42856f27a938469612bc2848b334cf))
(br 105
(br 138
(br 139
(k 10 24 0x2c4b085089ca3a4e94b21a4a4b487f304948a9156284b48cd1462d42786f18614a24caf5cc988b182c559584bb8b0a3a162162558c14ac475311294352d0a52865345344d0c61814ad0d27e8f8274b2ad263c16e4745a95e53c24d5f0ab2849512b28612b2ad5f0f658d1f22208142c27419cab15e2de4180f8ee4a84bd0b1565ac5352b27e5450d0954a5730b51522f66ac31929316162b18a3ad61563d8999312c257cb5a564aa5a23a2de14a579561a92758b13129a4088303b92d2552910b1c4bc82054f2d2544a6a1a2685645352b2861ec8592a2fb460930d622c3d8a315236a618979a30be126509560de5a834851ab23469894f324951b52b4c70369292965282be8f9652950d0b531c1b531096b1e09331c30c6394d2c51d11d0a123a5a54f5cc2dc86ac61422d24a45583098e58816952325590ab23a8f88f8811422bca51550d218e2c51d29a4a45a8c90a32958105498e324948b14c4950508fe3248f87511266814686921222234a506494a2fc96a522525a8c7129156324ac8851622946908d25a98894a3a23a1fc448c9222668e2c889989517347c5ac12a28d610f6588cd16a16b23a3590b2dc2e68f94a09b2543b9924e89e93f26a216979334340f6bd98ebf85a4bd8a598e5ac8596223e294b710b30c216588a590b2bc5b91f3242c4578c71525a83242ac6395eb98b8b1e1672bcc08c72c45ac5589b262968308b593115a28d292e24e4528cd5944a48e9310b715e5885892629440ac20a224c568b51929084588e8a916a234589330c9294ab0c614a4da3e4a8949312c22c25452d18f484484c90468ba3243b8a515e42cb116b2525348e8cd14332452b0216e12a58896992498a58c7ad2408458ab47c5f0ad1162a4668c74442d6c7833446a16b481fcc9085a5216a5595e2fa4296f2a222c1fc4998e26a4bc9f885434192234af1dd730950892b45aaca066b164cc4fd7b2acb78295514351f1290a2968458a91863343f8bf18e8889a21a29a294b51524443245288596e5885490d2226685b85599a4085a85a9623349d0468953244b4b52229485497e16208d2c4ab17e0d25a82b235962126b294d2742bca9222638e2b68a78a88a10b547c60863a2212a0be6384d95e588548c714a304935bc24c2bcc91fc5bc2bd6b1334b44ac4b56b66c3d8969162deb985085895e1bcab4a44ac4989b2962ac2844d94b05f2ac549621625ab3226606f5bc2f956858b98810fa1025a48d0ae2d66384a9520ea5a85a89521623e444b115e12a49956b0866d290b542ca58a790b32a6acb49872da9a896abe2d660ca5a7e47c4a4b29ab2e261c9693f2d61365ac458cd14ab18ab2962da52c96aee99a1aa4824cb18c317e2dd8b2d651c5a8a32f620c55812ab0951262468c3102b48498f62ca12a275692fa53c368b531e14ac0a1625614325e9082588b31c5196b24c9f88f8f665cc1849a8e09524cbd92142d730b70790be4cc1e49794f1bc5a56b17e31c9313312657a9610e18921652cc92522a44287d0792049316a444430948d216b4742552913a15a649263088584b0da15a4cc519161ec47c8104bca59264e98e21c9f8274c72fc234ab1862b840857c7b2163698d0c32541b446830ad62041ecad09d0dcb2ad213a52c55a662e65a4a596b31cb110d13f52458d1f16530490890b1628e32eb4ac218e2048587b2922ac2ad87284948a691d14f32431d4b10263d7d12127a52440b0214642c3d89a94724c3b88527a53c4f44ac672868f84095143431c9090d16d2d4b194f5255f1352562d511022cc32d44d47722228425445a4223e3682792f0de43883023a424984988b31c1dc2ad1f28c21c2944b2fd731d4b9)
(k 10 23 0x5854f266668b083a9165c8498a515e3e8308ad30c11266ae223e4c4c916a23e24c28c8d266292a28c917319439849a522d4429820e6182618c90a22ad2d13321628c3f94b0f62ac1f49303f982334619162d4a102dccd0a525214242c8f2b430c6687114255a920e22ac525452d4294294c319a2f89a96b2f616b24c9aad252c2946d1460ee1a4c316f4cc2ca3a96a5c8498a515a2d2304304a30da1fc2e4ad57442ccd16210229a468c10af2c45bca527e1628f9294cc5bcc906d0551dc8f8da2ac4396205b9628fa8a28a2182489a05e162368c21822c46b0a48d62c50b03aa3e998a314d22426658a5a6181552bc694a42c47d09d3249a84ea8a2e4b52552b02e4a54cc2e46199219a2286106b47430c3091d57415d2e51d1f42e4b5055a3e2e66182864eaba27e6188fa661ac858a2a922662742e8ad1561fc9329416e5a8b908f8ea5589308930c99a220b914aae93f0d61fd1d22c47c0f2a28b92b430c950c31262bd1d03a9725089d0c323a6085299a2da2e4be992408a394928614912f284c30de16ac787f5cc2b4bf15e2e62042d5111262bd7d16d4cd294840b147d3928651c23d2d1594c45643051d052a8a28a5a8812c428a61861a224485a8c225e0892f6618a396a5ad7313652c2ac5aa5a3e84bc7523e4588e82d9164ea7e0930eaa489f90b4449782dd3f2c5331492622229992f59c266498499024fd5d02055b5340a4a289d0969861d8a28fa2d4b109a162534711a71452ba3997b162173514409868e857ca50cd2ac5a8448b71264785589a8881ccc32662944988e8624449c8b52e52b0c3075474508af0ab0c34fc24d5d4444453348404d2954512a2344bc3045848130c4385c942234969111d44bc4a8c30752944443396a0de858af2ac5b48f08103f0618ea4bc858852922d5452944388d11e1cc2d4ab1ac3225682891121649c478a12d4468ae0cd09517223456986444408ea1342546311e222448c20b09862e49f8ab13f2351f21611e42d1115e464a58224509569696e29e0999724446f14f2668f8a7ad64583f11e1845784596e49a6a5484cc3d8de11e22c26612d1a53f224a18be618618379161922f9455241341709711614830c7508b102378968754bcab0998be25cb100145f17e5186f15e2564cc8891e22c3b0b111123c459722663f81f49309aa96a78308548fa55853c9322c1565088d2624a4408ad0750a112c4d46f13f4749083a8ba204c10408a95344fc972c4c302a9312920348da3a94229242986648408509821ac568379521a4618c957495056d2f32456d291621624a43592d2964ac24c588968faa6a660a15751d049a3a1269485d1022b48b2744fc2c41562bcb15ad4d08f055a424e8950c14b4a499211a15e23461a5e524428de15e30c588379562d6a28b94a40c2a8846982484509454d42ac348b9444b531c4cca78a7ab65ac9e856c1d54f5853f2562caa5857d3f64453c47c815c456ca5b16152205590b288a1821ec8151429e8f8aca5652d51058a661164ccc78db9360c6ad8ae9334ad1f1551454ad650b5266a58a889595e52d3f08b1691d44cd3f2b657cb991f5254d08d06f29e18e3e92b0a522c930b10432d459431cc94ccaf17314f56c5584da324cc5652b0a6902564b88930c622cb0ad28f831c9f94b13a5893316a234458c14b42b653cac8c2334528c10c124c20423c935c5354bc5744bc30caea8ab28b529e484648b127229e4acaf27a1dc1165953527a4e54b04a94d594305353561dc2959d16226a42a6616353c4bcb51861dd8f1711021510a292660a96585350af484588b0921162a69592bea4a1632618226c58a664e4b58b8ae6564a6951018296ab63497d0ee11a56ca4ad626657a7e61c4cd1908d12d4cca4aaa2665cd2b4a50d))
(br 150
(k 10 20 0x5443a9922843b9451162dc6384d45ba1a284a298206f16e868c12a42d431c2ca488611828683a92a2caa88d10afa8216e2ee3a95d1429995113304f31c6896a4c52109551cc9034a825948d27427e12a869454cc4c9593348e82dc4a8771a2484938972b46384892132412a2d64590d0ee26c1cd172b45b98216e0b722c2fc45c931171165b8af5b56b11771c2d44ab461ec68ca18a7a7e2bc27aa79571846f0ee2bc50d2f09143490899a7eb685a8e25582442e8648ea1a49511a6443688b26c1924d90613f19a908c995706f4cc30a5aa7e8685a93212a27e484c913224cd156c9d0951352ac9093f04a9274d56b0c30c331d5b05589392a9a85046454f14f316b69472aa4a9990da31d170734840c29091156cb51170774846499a1322546089f9211425a89391a0518d65aa2e22e2ac9d3445cc4bc25d3327e27e53cb9b02ad8b1b6a15aac89990626a1564a8c99ab19356c9982dc97ab662c8b88b5bc325812d42d4755b419722c6925e66a1a44a521a22825b8c305155b2b409b32418cb72b46187b25416d62cad1172dc61916948498cd0ad23a305451863284a822e4c8c316e0ec950c31a29f81a43f8c362c8b4a4958a902dd292924597b2b64ac752d426a6095b15b4a4234498cd0c32a424cad224578ad8951fc5ec1fc49ab611a9596e05692a0fe3dab615a4d89313f4acc943415a648a903b91a25427e2e6459232d44b8750ee9489914216f254c909110a2548695a4491d19a5584a91d11d0ad16a90b0223a484370ab11711762caeada6452912917b2668ba7e2f6ad80f62acc92d44589908b304668bf3444fca28c119a3449088d2a411630a334989612548b8d111a2b64ca3a2d4254c94ac4a4234930695642d42545f19a2423a84a9171a29586d3250d2751f02d5112b652cc705aa5216aa494b22e2526384695668817cad4644445553f2a447c938b78309566051718226c9511f1290772b216a9483b92ab685b56f326bfa2e2a49d0c78b6a7e564afab604aab6618d109b16e444b54a456d8b0d15ec47d172a213606753cb587715145c63ac655c22e3daf691827ebeab6544c58ad8da18e918770ad877246358a798eb5a7a19248c498bf85f887126df87512eb58770308ea0ea549360c327e4d87622e5ba6612e1412ca3588306b6444aa2e22e53d3325e5ec9fa9609484ba6626d3f2be5456b09b48c4fc7b25e2464fcac8c725ea584da3e2585a86393912edf8850955f4c9857aa223e3b8468ac93a514d111f2665495686856ca593927e2465053d2a2868a8a8a4c4a49274ac274644a69452c22ac619794ac5485ad3f4a44a455a2e16928a9f868af64a4a4ab60ab2b4c7474b1)
(br 144
(k 9 19 0x14a44a8a13f2a4ab1272ba9489c8fe1525ca3e24e52caf0892844ac55c9d2a626c5b92a2e4688992a621c2ca4e856b1e4acb709d1525fa1615e13a85956256292568fa1262e4608499a202bd4561cbd957292958d142d5b15f2ae6185b823cd12fc5789d12924c5c85f8b95e41fc4ea2e2ae6194a8e84fd1f216a38859610fe31c5b5294cc22c25ca084e94507913a5c8bf15f30c6395a0fe24c4e94a282609294753d063c8f0974bc4cd49099acaa595f0b1a5eb992605fa664985fa52ab84082da64a66254a893a0932e45b4c94a45482747d2941ec11264a522dc5296a57828249a66888648b28c90c91a23a92661454975054ac604f1fd772942545296a16d093325952ca2a430c9c94a252ba9121412dc126a0a22222c7a8a07516a58c9c84b995254c928a29a25c548689925284a88b16a345292751f0ad14a1fc2e6515a32ca14a25d6714956c2fcaf92f52c9309363c1d5530afa923b8c9a560931394aca0abeab84747d1333241724a9555041b45296a5789e85fa66888116b28c9294294c314d152254b896a1923a85290214a8889ca5234464c5a8ad5051f42d0d0750868fe6892b116b996947c1324ad1f2b6574810958991120695ec8b47cb702944cabe8fa7a4742bc7b05cc7f2a60a55cc408d20e64ca3e5249e8d61424388f844a1a648aa89a8991728fa6652c558555330b74a42aa1dcc912945c68a9a264a283480aa521a23288faca324a50af47429a999292849d0b984cd11294bf0bf594265571163245585f96e09d57c378971dc9784c8869112944584a92e2dc2dd3525222e6483b8bd84587755cab0951fc22c831451065f8559922ba5149713925e86ae68f89984c8830c21ec9d0389322547f08e92a2645cc8945c4d47d0952d4af42ccd)
(k 10 25 0x10b0b511e3245c8c315a2bc47c891730cd05792a2e4a4ae65f50b18e26c91a529a89d1262c431a5a4aaa1612613ac88548a09915150b1450b7026a3ea093a234668a51455ac2949908530c950c315228c579629585cc9d14a9f82b452452a16548859821322e4cd4d40a528a4e9821465888f3442166084994516e458b12723352918e8e89480ea8896a25c578419129a89316231d510a4822c734ac66a3a9e88f84a91142c9ea6216231c9ea3229244444419ab694b2d22da8c83351149d0b2b22328f8934d44646694916224c47c668d1445451194f4334b391f09305fa2e85afe2ae47c950b52a24fcb38cd23e5ed491720cd26d5b13f2460ee4d8a493f282584b3a2e444b48ab87146426d5b21c2ce4984aa3e1ad2f04995556c8b85251742cab8a6a3e4441c452a3223e4bc47a462162924dad6216618b61692e4528c716a222619160a8a96498948ee26a4290b2a653497846ad22bc2d25ecab1162a6ada3e5542c51953c45ca88a492b15d2723025aa3e2bab285951f5454102d4a8a3e5943aa822ca8ba9a16a888a5a5e23e24c12224ccaa9a4688512a0b916a4448d5045945d17520445c8f895325690ab9652542bcb54a4594594ba971222429950c917f0ea645112d5191110af6948f965156bf95b172a899b32261c52d391925244e54d1114a46694a22252c4882d4b114a42859c9b3042c4a90ab13a66866a5291aee1532160de19249a525dc465872d62523baae504a58a084aa52252b2b025a46044797f48c232b293926a428c09192d218291a5e09d2fc9796f12227218e5a89c9026ac335792a25743245a8b60c2ce8a92bd1709b2a2272304a89412c445cbf94f25e85842d2922c544214b51d452c4588ba163f8cd524244294589528884e85455304997722d412c60e24db16282cd825455b2e605690b718c524b29355ec9f8a093929a604c386356c2a24d8b714625c5587715b5ed2347d6d042d192462fc4a8b90850c7464959623345b8126a594a9a80f24294a2d8a793f1dc57aca2564080fea09c5232594b725e0ea334528498fe9a8a096248d1f0a5162a482245a8294a910a5889e95a8c93f0b7b162d216aa0ab608abd89f9568f88f99a88a8a868859454c533))))
(br 102
(br 138
(k 10 21 0x2523084f9aa083294710a59292948693518e448a58908d50a51c47f0d524549065c5345b8a55453528e2e29992f0a54e54b2529d85284f82cd7315a51c548c712e12c999aa21c7f2841d40af284a7846aca4e857b3a11a50ca7aae2dc9a8a88ae14a2de9a95952422e3b8a142c2921e46912e2d46b52cab23e4442d62342bc44ca12b22d68e8998ea559490b54d442ca39332922dd3b52c88ad207f4349f92b14b48452c958ab2bc354c709d1212ac3f8d50b29812e6ad8a3284bf8b903fa96a4a2e15e27c9d8fa0fe224af122284a510e15c3086b2522345b89f14b1d4b508b8ab19e2dc4f88b91aa586a96a1d42bd1d09f4ed691171461422acc712eaf91f14518e27e8b96f19e55d112fc0af2cd4b12f13b52cc70af43431d551570771652bc6f0c1524524610b74ec564a30b295e242ab886a760af31d4927e4ad5511f10d08d29a4ecaf23e40886a921574853510d4ac2fc4bc4e95e2acc71711e42745b92ab4a6626a3062b45598eaf89089712907f07f2bd212e20ea2bc710a315e9d8912cc2529d92a2a28f83f9691668883f93b12a13b10d110ce224234af31cb502d8fe5cc858ad91208956c558aa84da5e04d8b6b1a16c08102aa93f2a2adb3a18e1aac0b220891c5730a3156a58b92bc29e3487316d0d61662d9732be28c16d9b050966b58af93f26c958fea485bd5f12b31c55a2208d28c57a3e8b9920aa0fe4d573057a6a4684696f4fc284c709f25c5b88f9560fe2bc13a5794211e524568a4af61e48b0b74fc16e468fa06f354c705688b1d4a48af28e1bcab04798e166a489792a1dcc953c27c638359aa33c55a5608d23c33d290889520b71d4952525582bc535610af4c4a93542ac989111354acc70c4a6a114609812624ac9f861325330a88511d44b899897244244bf18212f12299992868324478ea354cc89527212a9484f855869444308710752dc648d54d40914d56112a4452b0751295850d09f302584638a952439a6492b10e2a4868b705591314611a4b84fa4e9a8d502353531cc912912965452d355247517f44415227ca3185511422220488ea2845ad492221464a93e9486391a12a4782cd291111226399216e27651d291928685089f1665444d44533216631d0d0914fc2a23796121a524a93547f2d426a5b4224475852345f05226c2743250d1c4284a90b711d29e9a89aada1142c84c4d52a43589a16a274549111422ac2d4b7254a4828c3b8b32dc16e2685590d1c44a9161465f84a4a321a4f8459513542ee51877324156518c119c2544484f91a4c46a8548a89aa234478e22a216646992638ea1220de4f85249f0d25082f89f1292548d0d517413eb990e2568883b89a9aa4344a83488d31cc905aa1a274b70648a131c5b8a92fc7f45d2d)
(br 133
(k 9 23 0x9484ed551aa9a93125647415312a32a5225258d0d08b354b519e2744a46487f45c54d7b1814cc25499899af25746789d20c2266492e5785a88b85a8648e6448d512e33c4e95e1314ccbd5942bcab02d8a9a66256bd95d2c62748b95e25c15e5e97922e18c4f8d12c656d652fc58c2bcc90b544c27c999162c64b91d2842524346a96a1dc558ae8a192b2a226445894af25b595156b789f27a5fc678d117f2de99aae0832ca5cca512219c4c89f0d625c2bc7b1a212f3542662bc652f422c9917d25e302b8a1a2fe9a80fe4597a4d4a886715c2a6578e62e4b50ee0f613d354b52c22e49a91d13a44ca109988316a579670af45c2bcbf12f25c2d4b33241af2621329795e61c2bcc88a14cc6893a1424584ccaf0ea4bd6f1352a22bc4c88127c2044197e1acab52c1724a426cd52d42962e49496a4185a8d51022745c92e2ba5089e85c96a4c9a3064aaa9982f5555e468a4e90858c58c9a99212e16a5e88b8b52bc45c5a9352842d4c917f16a33c6085797eae8d152c58c2d45999222cbc8d155c20c5944d99213d3249726a2c6ab89a94215e5a88b4cc22e22c9a84589d5f44d52f1a2a588b93309d4bcc90d6558a99350b926a5a8d149d211514456909e85a85f84f4975f4a3aca324534b29423023f84f45595d22d5752c4ad5509e99252d274855f)
(k 10 22 0x4e4952a29a84ecb531cae94913e34426c33d3b1a29186893a9493123e52c13a5787f097304688a88891562444e93d1d415113e9a9770b717e2d489097244214d117a1a22149d47c5653d2642d4998b726a09147c89061144388b0897a3e4e4a49553042754727a6481dc54a6658cac8bd1552bc4599e0568bd17e2bd1f0e23f82d8cf18424447d5129631c459126a85645b93a2ac6a823e50af24c84586a89d1fd6b05089d22c558679baa78b984ba3e13b33caf15d52c6f09d2ae68857a2e2ae23ea78a7ad64fc274d122e448c70a11820deab93f1a21a22bc9d09952c63ab68e8688418730b522d3f0b51364b8bf10d2bc22ca30b501469aaae4f834a7e358af136ad88b9132c64cc20c5b89f0971dc2546893513212a6a9161164fc5784b0ae51cb35ac11731c938d62bc5b0b706316c0b65193e0b61632dc8e88d10e518a13441ac4b56c18e32e2fe3fa4e1069988b27e9a91d1ba44d3b09f04f8b615a2cc438d51ac608609929a8358731665b82d4b712e45a1a132544134ada9e1425451708b25427cd11ec13e4888b98254450936448ab1551aa15d142305172348687528a2549f88b8aaa6613e3050d15e5b8234ab50c31c68a4e0953246a84aa2e2849b27428c2bc5ad274d448c4ed2727c28a37845a6a59845a6667a529684d44ac3245f94617e548b317a2529385b0ce0b74347311621a57a5a6793f44416a4ac4089b2bc49c4596a4acaf2ae20c4d9322dc3b8a193f28e16e5e46889a89527d5b05b8d25145e90d0d51571bc2f6ada8e22c5b8458d54d47f47c51d2b4b4b481651fc5c8d555cbf2b649d5f04d55b4b45a89b16e10645c25c264869291aa3f83f97e968d124e8f8ea22e4b43a84496a28625a45c894a44ac7b3242c65195724e4ad2301162dd2d052a5e4d92b4a45b5531535a491912998dd15652c2f41dc96a7a25e1462bc4d8a5af6544b18c745cbf08babe29a26c574b71062e493a7a4bcc90990b70fa648a5a2e23e9f8a592ea38a1893abe22eb4b0e11f136b28d523abc83252d11726c1169696e49d290a518e918969293446543249689382dd5325a64aaaa68850c92aa1925e94a2644b4aa9274a43244b56d17e544a58a88fe2a2a384da460ee0d24a85c9925baca14351c648a52ca48c48c26cb2a6222c48ca907358d7b15b17f31d5112349cd54cc6e93a02f4594c926c4b54b1aa0b627451a462ca48c4b0a34ac458c29980af20ca493622d332f257c9392314c26c4448b14649ca105b49b1169992707348c0e64d97e2a6bc86b0f63789689490d1525187b06720c3787315e11e4592714b0b754c28c3994b0d6b289595e4bc2bc7b097a6a939920b71cc548bf14249c3fa464c8dd33d21)))
(br 138
(br 99
(br 140
(k 8 19 0x931594cc50c515ab29a5ed911270b9ace97897a1ac58458b532ea5899828ac8a6630c834ec21a468469313545686a9269a8a6899a5e4a427c4f45a8589b516a8690616a4588693330d3b29e2be4d597152234589ab13a59c49b0e32ebd98b24e2aa51445a6626a5654b09d574715fc60c56496818637aae59447a6a2c42bca2a529992729a2aa11693957296b98162868c12b22a53331e1aac28998c93045489f1623543e8c263c325851164e899af6192b884595a06a926999314d41bc4189f1161ac3543049f4d4b510d26661a76b682ba9795652c4997115d4a4ac82acb54d41fd3b08930d13)
(k 10 22 0x86ab253c9f9211554bc1268b96b26655d4d0355492a51d11d0898a92a2b59262042a21f4a4952468978ea9a85ad5f29e27c1422aa7e1bc4e95a142162b581058128a888888de30c50cab1112a404f8de34a524445891a0af354508b12762de49caf8d7a2eb5830425c8b08b0a13047f27c5986a93f0d63d853d492ac2bc894d54b2d41fc5cc16c259422f62853f45c9d8234d51624989a8a129a13a284d52d42ad1109d08d08d4d4284d515b2bd1714507f28a9a96a04eab28b96216249a96162276498a49569989482bc5949d234318711528b8558a61562b46f1594344748884f95abc849aba222162a296aaa97e34e0fe53c9d8de564bb8338af0869315fd3b06f23d3309da6632e9089daa24fd4d0b293b2d449d334bc29e4ecbbad60d2a691327e4bc5517314927256438a6a29227449aa229e1335256d23517089a6216a15a262618b516245c4bc545291848891ab685442da61a765ec8d18c252869310fe3883fb025641dc29294933256468bba7a2da8885b48d2224a95950c15e5bd2b25e2665653b09d1eca789598693aaa3323560d54ec5883793b12ca183895657a6613b4cc5949da6a26ab595d61c26a1ac2fcbfa764ac55a665ac88aea25ea88428910558b12442448d2bc535110534af50d811871044ec9d1725a84acaf26653c978a1131674284a4a8663c275810b993a4983592b445170a7aa219c10c8f25e61ad207b2da3049792e1060f68891e2a25589d1432960f6938a311ea78958953065bc4ed5b13513b1ac18c432241acb113f15c16c46a8613b10cb5a4e61853c5708626aa485992b1fc4fc55a222da52cc39268babe648578999421460ea22e38942948fa4c48d24c1f4b10934cc234b305191a619821862c4830ad9624b8a1956044946619270b11fc1fc279660a330d3303a9424c44b93322230c488de26a559920a14745786f1224c4ac88312e458126469492fa594a887d046ab630c4585f8fa5ad29093214c11561d424cb685d09357c57cc910a564b143408a888444ab18637815e60933254a893122212a4446194d1223791a0a111a304951f41f49f04b92a1f4418bf156588589512224295208d574548b123a1662ac234a921a2da2993f53c2a214f2c48d56c5457f08d0f62ad6d0a12542542c52929a3882351d08d2ac589528b84a8a313e4593a1351541bc468ae112458a882b8aa61815cc349c5485655115205b2845598611a3e981016c7527c30cc930448ab604fab64488b1562184686188d5bcb10c11922a4458154ab0633248908657458b2e129222469310c318c588a94cc129234649593048884f8519862145586d2220fa2aa6a11a988910c92d64cc8b9620ea548d62745940b63993e0a127c52cb317e8b8b2a660f6148b11163f95a0911bc0fa21a30c568d23a8a915114430c2886924450849c692240fa388912ad350284608fa9a9815f4224a484491a28420c3d85f1c42da44c9396f29e225351a41ec9d03a8e222453cb68914d4ab13b13b2864fd972b63fa521061065fc751121042548d09530d110af10a29a1744ad271175956b1520f61ac5592b4445ac9d2c41fc2244f40f8bfa223f92203d8fe1cc9149c0fe5892f26a30c1c8ab0b4274448b12341fc2de4ba4e2549c89d0c12344d42349544469324b50971560e2988b50ab0712746915a2da4c41c51732426610c2b86b2b224c4faba2ac29a5aa922a2868ac8892b4234568568b55444fa6a1331bd3124406f27449922b082b5512622442ac5699227c578a20c32343893b06f0ee4cc9888d05d144ab16a5485655b16a0e2234618498772a42a4892ac9d85349d9172fa3a8c908d4d449a560ea2584d4a48268e223c2f8831548b1350af2444295b1352d45485aa763f8468a90a945c9d28422e434c924e5f4ac8931524ccb13552d))
(br 90
(k 10 20 0x11f06492e47c15251a56ab8598b69464a89d84b9662924ec9509d9663247f13b1625484a8bf4ac2852f4fc5445c819cb34845188f13a9385184782ac952442450d0b32e411f60448a1a209925156911123e25c9f11604f95e2a4b110d32416664a4204e56d2c50d14913e49cb12c49515616e4f8b32bc2dca109f55c284c34a44344ab02136234b79651812542428686d5b44e9923480c48d26489f6050d11623c4108ba864eca493f1568882e89e8d6a1a274b12522424f49792b21a4cc755142c44f816c9f0f62165f8ab1125781fcaf22c274909492cc2744ad2916325e8693310d22d3b099a1a428266a6a5249c9e94227a4a49588f1568882cc5893d2bc2c257ac6116998a122213a4fa2e08b91e515112a4a55545341828688f27e5453508b146304b913325e182325490ca62c27c732c20ea5c8ab1a4584116a29334ecc594d5944e44ec6955c2cc0fe938cb93e4cd3b091484b09aa276588b88a483892754425cb10c2244d52422425c85898216f1aaa499226a242458b127614a60947192ab81825991a1f45c8ad12ab290a0b3574569161841fc672661cc478bf0a525c448a93544e8b709f2c4a105c93e29a1661669093a1ec2fd0d10d4d44794a1845582844f44e94a25c4696609a8b64ec7f27c27c508e62acd506a9666488589f06d4ac559272c407e2da6488d2cc3988f156448534b12543543789f16e14a9a8ad0a51a4558568b72341a4430868fe2685b85225c8b2bd4b06109d16e254c104aa2e434b11520a10ba685291162a42a48d26a1522fc224c31621643682dc7522d510468510312c45095d2dc2842d986b0821a4aa52608fa10d30c410b11292cc1049f15222c9a9aa05892a868b6966544c905b89fa5230c7d0952ad110b7047a220511bcd52a44e9290c91521d5350a90d51fc55a2e07f4d46aa1a16417e4b87f2cc2c4af05d24e1fc1389d21a0a13543a8de0fe5b8948b72c41d43fa224f80ea4d8ab10d2bcd531e02e89a3a98611e274175292dc88916488508890448458fe2b44d9aa252329662545888b8e61aa234578b32742cc255614ac4445b88892a13a1d4b31625585882766081c4c11fd352c62922d656c5196e9f8b5a2e9481c9864445593e26a0338c25444891a6183a89a9611221064fa52544a586d2dc0fe3696215a26c9a8b33544d4c9434694b425c1fcaf18258450857a2612e52c9f09f28c998478579aa2cc2ac6aa7a2260eab6a6a1aa568429929089794d2741fc4d571156514a90294a2a6a23c398fe2ac4e88d1922a55d1622d60609169a94d52c5351f08b68c4ec5988308913a13a2c46d52c1fc8b16d116b18a590b27c1844e89d9061d89d8b193e2f95e13e15e28eab8e227641896a96518ab85791627cb58a911f19253cb5ac60c14d414a9d90617ca293d25e4b54b5fc2746189496e0e26a815e9d9624846d036a3e51c35458a76bd8ca9529986089f04cd2922cb728e1229a86d09f07122c579aa2421a4c91512a44d43519)
(k 9 22 0x998a4a9e9a97d14952cb88518578b34b425d4b0a794625c619335c4c909a9574b49989992e26ab983ba965dcb19715842ae5793f29625d510524555b5550999922aa26aa789b05191630c116578a34cd6d2922aeada5a2e529094992266564a5899896a525f8409922e5170bf12d4a445cc924e298948c953c4cc6f0811f41575748d12e4fc8b11716e1174fc9591a20c29624d172fc4b9274749d0648388408ae97b0c648a6616e45838883104129135331548d093214514b117b30c08318c3c96b234be823477061ada2dc8b14720d2910a3ea1a44d190a321a45c0834d442c20c0ec7718922c35a6a998c34344357d1452c433d590a58a5a5e51d6527a26abea428c81d4a30ee25c4283aa3e2bc9ea322323fa6a14b4655f15d2664655913a474810a3845aae2663b89994f18648a1a44d290a9012920c8b4353313e116a7897aba2a48995946427d1718610d464975540832bc4ba1a5f4434c332424cb90bf1725094a16608b0de2928b8974a4c592b1492cc54a5a11a4095f2961334a4bf1350be1355252d0c322e2aa9992932452c4592e56d0d13351411642ca5a1a5ac6196d08694517ca793e2a459a3212923245a260de4ccb92b44744748d16611a3791704a42d5b50d0999424e825c6f133044a521d4c309116e8b93113a9688686f13f30d5f3242721352ae6c53b2d626c8ba52468618ea0aeac89723a12e4e8fa0578934343289a8e6468912b22748e89722c0c94a458a66294508989290aa295170868a3324c311613a8e94555495)))
(k 10 24 0x2dab7aca25a1a4a99920a912ea98c912a408969531944f433d355f4224bca322549f8792ea26a6490257448d652962ca96ac227a2fa0834f5952da4eaaa08b4b44a89893a16d4a5352b44d4648e6091a7a3242f4b710e27ca997d2164e83aa6a1924d51f15504d99227c5ba5a4ac85a525a8b908f88fa525a8cf126254282858a0a5a24e54cb512626a6792309d4f4bd09727a274815142bc20c8f89a87f19e0974d43a9028c893052d0b1044086927442cc914213a9197a2e49494a25209d56ca58ea4d4428950932945e89395717a29457a1612a2fc5e8a533c25d234742822968c92d2464fcbd11916a2fc1f417cb5186648a09165456305a992be8688c917a4fc619331452165445c8695056517f266294918bf192408408a524694848cb52fa2142e895054d2f464514d125252850497a321532bca593342c5052d24633cbd04ea66294246528fa0894a442d1f0bd274b50a527e4645b9551335954b11f30cc95b427c2463485b92a998648af29421657a9615e4081f452d332bc688c32465e84e91914a16abe85b54b5942bd2925a45aee13a296858cf4750d1ba22e5743d85955f1174b56d16622e3585b54b5445052b11617a8c97f172232126a18a889712d2ac54923048d771c4174a9274989aa2aa18c464d54f417e4988b1fc2a48c9120c94b4b508b2b4312498918d508b0d552d414645fc2a49d544274c922258d0d4cc2fc9187b25622d1d0574d448ca184bb3625a48d3523a2b450c6a81bc3faa296825c309aa2e4b686aa3a4983f8d518c11296a6aad8448d58e2458a1a569484ec1265c56d24257424d4d4ccd512110609d94b2aa5e8c915a28a6aa324fc9582f54115a475210bd48c5c93a0b6a324c43d93959c959492c42f49093f0c28d52749dafe2e4a496a9e93525a26688828a4e95d4ec15128448ad6564d519248c16a9da6a0892864f59b2e64ec15a2d427c6b1731ec9d5741463586a8359865a87b1269a9494b52949cc7))))))
(br 91
(br 108
(k 0 0 0x0)
(br 102
(k 0 0 0x0)
(br 93
(k 0 0 0x0)
(br 112
(br 105
(k 10 21 0x12713904aa3614b46dab126a4860a828e85350d1964e53109aa368c85a51d29e4e4a192b262b685f5490b512652424e6497a4a81fd7d32c11e4d45a51d2542724aada23a2f8cb46c2928ea8a0a94ad0d48427453c4ea425344652f0574249885497713a2ce10f1355317ea08bba9a04f22c298428961ac21c6f146037a4eb795e9785bc9d14a3fa1a0ae1842a50d0ea214b286944426a9096a998bb825414526a8da3aa48cb4f415e8d94b1334844f52b43487823aa489aad6434c1a7a23a9794149c45d3913d4c49d5446e85f90f2de2a66ea4a2a65141772a430921474a684794915e9a93946c4594b16749c4e52f09d09d17a2fd2124e4446e854c54981445254cc54c53cb7a364443752521e3447f1331ba1674bc54c97a6626a8da1a15e88912ad80fe5082546b27228c774746584ea664c48890924aa3857464c54a4243d1d07a4cc4852717e4d44882a55d2d20da4f41b49395a908b692514217e2bc3d12a49c68a12304bd0304a30f411e2bd2715526a28c92a1e45c43d332a44842bca904a95257465a1256a1a22e4853912713d13d45c8794924e2d643d2f0da524438b90cb4f42a5772542e4752aa90a3a24e99a6637a5e1bd772545355115325460a5e28d0f0cb2a4498a94cc938864a98548412699aba086909170ad49c9559453c2a52f04f43c4bd2722e11612a2d8bd186378ea2aab0856c4a9520952a52112f242659511950d0658659725251d51424e8e8652662ca8691746443c548ad18621a938a1272465352742a49c87124252824e4a92111b45d1d15a24e9a85e91d464b5093374095152848ba86eaba2eeb289eaaa534a286e9529090f2665e9270a90a90ae1a43d84ab02374d6856aca9089ea12242938c34d44d5191930ada42939171412d229ea9a661612a50f2de15a24c888dd544254152a493a294888498a92222b44e8dd48415a2bc88a422946e8eaae85188b895274888dd3045cc5e8af4250d225290b505096a264498b78851964ea3a4644a40a145c7f21e13a9384e86d0594f42b5514844a44e4508af2742bc6528e214b547416a9aa124a812a26aa488e9428d8872d42bc3c8851945c9a201264e8ee21c318832546581ac9d1f51d24a5484a8d12942442a497a420da5784890a28c3c88e94105495e0772a4cb11d1e42bd1706d594a4aa24e85049523a4bcb2856a66095544548a3215090148a7a1e4e93300f92a9084a85d24a5482a436871255094a42424984993a25e42865304152948cb26652a1a374b1)
(br 132
(k 10 18 0xd529232495102344931424441924995a1266e824cd513a33c4a4dd22d331290b14344f4459332746a84997a93845a82354459772464bc93a6658c658c308b19658c8e92f246678b61620952c49e9961164e8ad04ea666e8618cf11620c5b08328422cbd46c116498c31064942d81aaac9269983fa3a17a4348e9122660fa86816c872422fc9795a6784e84599e30c4f0d512658a1e05f1ba4994609924c4a9354f4518a12460952a449a664e8868931d41bc8514909308943426849a7a998d101853d24c950a68499274f49523a4d5292f428410a4189d2545bd332c41529989333c48c948948bd10a26807a4993a22c4492a09d4cccb2b40918b663cad13321e5e92724c508b149428a2b29a93d4cc4aca3048a6654d0d1330be1163883895613e26686996248948762a605b16722d6f4ac22242a6604d5dc3ca9649c9304f87f28c6150d06d5bc254b383b13e498b78ee13614c4997a4e8b684756526a0cc5193d2545b49ca5225299a8609aa66bb98f14154cb591d46c26c32c4f0a7a362b2999431dca99112569198a5789a9212aa2924e8d51211624bc49ca1a6a4453d11604a93a22d352220fe22caaa924853309515128c479a22de23628c5096f09e58a8e135254254d124a09d0fe4a87510227ca12229484d43b1563741fc4a49594626ca12a64841dc254851221fc50c7b2bc28c87a220af48451d350af46c4e9160af5b48e8ab344c511b2a42845591d04f10a20d21256156548578999522992333c2549e8532f4b50a318620c12b4cc4a50f2ba49c9524c2564744aa9213a498dd0933148b13d0933144ad332524f84ac7f12b22d5312923623caf12b0a91ba998af44416c45816d3d274bd04e94b1262a493a3a2ca62846d5d17a2a493a5233c999251ba9086283b85489d52413aa490a4a4358a3953252458a08a092f6b44649792560494aca9984f0458c3106a092346c256b994949c2964ad4118654cb9813ab2a6630d2f252878548dd18a51824c9524654c4848310a5789488b05b27422d471294f4bd434c1)
(k 9 19 0x19e274648b55246288b95e2a51d0a51aa1464cc9d0af2466284a89991667a1a1165e828d3d0c959c2251915e9482c48318a1bf505331862522964e9250b7ae62525f85b31424654d0d4cc6e92614611d25eb290ac7849821a3b92a9487510a2d420c5196208d9168e99e06d07f0b69193d255330b52824f52508b10a274a51baa4812922c4993d13e54c2d92a1fd3314a266628dd4440862ba9491652c18d2709f20c4997a01534cc931624a8329165489791d49c22ccf09e0ca2c4854342e428c5b21a10a064930a227a3286f10d26cc508106d1944796a09524e949252f4af4842229a888a8a3542546284a921146458a947412120d510f63f8bd13a4644ac8e9210c554c5489096220c5ea521114d46a8b14cc0a63d8a59060fe90814cb9a924aca584d10a44431460468a3a4d48c8a950cb18a5888a5e999166784bc9d12616a8c8254435212565888e96a5155122208343443488a6658cb5a4a1268693a22c274951212f42a45e92149c54d4d0bd51443424d214d42548e92f26a569390512d44e5254a410c20c56c46d5150c9996a23a2a49d1331852d52501b5214944e8ad2944cc274531064850d090a1a4bca1a56678a887f0c19462182306633c4ed274352f272444909462765e97b24aad8a2ac654c0ec28867a862984ec3f9464e52904aa2299890822c854741224587a1229a84297a49c43434a562c493314af088897a4a5f42e9550fa2862c44e5290b2a724bc9498a292a0a3a9081433151d14a9084852f2529288ea92408448952225484bc4a92912728c9d09d252498a492926613c4e8a32c42c4a50254930c64288308329418c4f33c28ca292909550449c97a66282b78458930fea984f13b2824bd4b3150d12907f2c48e858aca464a29251554444e9aa24a48422c08b25533274418a59268684a92f474bd3050f)))
(k 0 0 0x0)))))
(br 114
(br 112
(br 140
(k 9 22 0x27c5782ac2fea9a46126a3b0223426a568b515316706354d231c44d45f0a2a4692aae1452a62d5235242849f0a104095a499490a52ac688b5594bf0a50a3b1a5f4b28a98fa508528ab15eb6848d254f5410ab13e0e223c9314631e4688947454c54caf4bc2bd0b05589b0af1342b8752362d42ac9d5243281ec2e8be23c0691645d13d1534bc8e9122854962417db108b2b429617d2f12f49c9982f90b19d61047848c891020d42086b2745f02e2b44d8ab2144bc9181162993a15c9f0ce1f4438630430c648c528a113a4796f0d913a5842b88510223c9311d28e1ec205232fc0bf22c90aa648d1b08d887126a391d2464d8e208f48c5153314524cb789183da7a8d8499330d212e9e9562164cc57d23685252f42041cc1cc8d05b4742b50b2824982b4935bc979532161bc4b95f2044d8632822649789794a27c831412465182925f8a517a498ae28a17a8584093eb08a08a9a46136858a093e13e48ca325e24624624caf1464191e28648ca98630e615e48d4125e3284da366084cd5713f15712e2bc97a4649cab0ab25ec08570e663c2f45f92309085b1ecaf24a28c2b8be0f62f4650a0a4a5ac17a5fa468d8a992314622c9d31421649842d332f449c6310b1cc418a31561b42f52309ca1617a4595a2da17a2da5149318321d3324e4c427ca48810c611e5e8af4bc09f4bca797d4cc409311262fc579535dc2bc4bd472b23796b0bd12649d5f12f15a10a4495608528c5795325e20c4ccab48d5d0af087156428ccaba20450825e2acaea829c86884e89f2953313314f134931414c5472d616d0a31264ea821b4beabe09e5b4b4921306a982149089d0e29797a0a12664f84995e1335b52f1332f44cd2103ca6655a161574e42752f2ce28cad594292342308fa2bcb68ad0c52f525055aae12629622c54c7351d3924a20c878a98a5a8e5ac41a5e27255caf90f28c24d271571475742bc4ea7249d23474b9)
(br 142
(k 10 23 0xf25c957256e89bb34a1be6a97931e042be8bc9562753b11e29252c544a09494ec2e5390c11aa9ea1617213e4ad3b09d4f48794b17eb585c8d521e53c0a124a2fcd50970af16cb913a9d9931214ac27c35e9dad255d4b24c24ca393110e43d5f0b92763550b09306310cbd947236558c560c13ec79354bc0fe11e2beab8ab8df2ac2ad652e4d983186b2fc17ea493e17249a8e64c5142ad610c38c655c3b6cc89a09a0bf18c9368c135931570532560fe459263c972172578a39622d42acb08f613517e5594713e62a7631e4d460c9ca8e97813e1e88f12e2a4b92de5148d98251808f2e50b24c9782e44996b296a4b46126c085c8a32bc2acb597e12f256c098a20c7305c93e5f48d92b09f51c2fc5785c96f16f51c8b1471dc5252b10b27c51c9591e09d92b2be5ad612e45856d62c9318a09721e31e939772aee188f146070cb91322c4a3152498c117a2724b97b51c6285eca321cb589f25e318284be97208b28e4ac1f88f2e4518a394d24249c28d3b2fc49c51d491474ac988771349316a28e6296b2ac2e413e28c9351c27d2f0890519212e4930ee274ab01729ca8217e95a8e49cb592f28428c498ab21e548af98f2ee49c51cbf12b5ac979620979565c95e296302a396b3142ac59cb595f2b65b45252b12b51cb942c51c9883889f2b646ca309f42c428af25e314c11cd7300c6a49124f88d26221c4a89913a0bd1424f98a13e13e3497d10a5c8b50b909d2145a85254715d4d4bd10f2843992e13e5782a4268134bd12d4916a3143143b12a15e524be84ad6b1a45e93b2e40c25c8530993149e8950e64085c85f9162a44e8b109aa1e6284095e2d42702a4732ae5c8c52762ae5246316a2e95618a16213e5f8ab4d40851cc9d95727a584c52042fcb513b16a2acab9aa26a204bd0c51022fc430bf18a2e84f8bb8c7a765f8bd18c7b0af0b293b31e5c85a942408b10579026084fa6a418a488f14912a0e2bc9211be2144e4a389d92e588bd0a14f4bf0b117a20cab132274284879522624e4524bd2bc15e988449622645487d10b0971c44f46a9122764f87d524c10cba761fc1fd4709d15e1cc3fa722a2a2852cbf1495152b0af0dc5bcc9a422c28797249aa617212f1425c95727625e5344b88524a2e4bd12f314ab0548ee4d86a8a48a395726cbd0e620c628b92bec7864d6711e4984ac1729591b162c78b50ee4794604f49b2f460b1e1bc6289e18213c2acbd146bf828a9795f28c5f1493021ec2e43187728c5a8c513623c7f0c50c111e256a289d0651530734ad6924e4ec2a6b3a825c926126cd8c98850b94e4a28a4a4e288498a497ac086088586f2e4a92bc59c3784ac850ce23c398a30452a4ab0a2a564d839b9624e2bc5cca4a56db8326959562bc2f88f0fe11e3db462ae2363d89e11b59c5709b12e2bc5c8a363c146ab9450519a555d2b15b6dc938c60af1cc2a59329a57c3d89718f46d5306300989754c55c631c41cd4d0bc97215355d3127a908b395728c2624289714629a28cab0ec544a294d2ae574d58a34ac932fd23)
(k 10 24 0x2669a84193b2a624ca09354e4989470710fa07127c9195127a1d44fa8a09f4f44698d4ecbe942254bf1322c25a83b8b51425483053b2b411e8594d26a504978a10469322fc5045925e2845aa8a578b108f08124c2b25ecdba46524195335144f4589525e8a590b2be5144182bcc158c3d92f5bc0f654425c6313e2c2998b09165bc3990228cc509316f2c44a81e442893942125590d20b2a48308fa5e8c38912b405e58a721264cca489997e2844a95204d4ec918a915a518990a289ca669d84fd792b21bd5706f1454ed230a325c116ac97a25e12e9189a946578c09231ccc509917a48cb51065581a5490248a10bf1a445a921e4b508b56427ca90b512e4c44c8a92ae284ab0b52b4588ac89da92608524b512320c2d5571423b812aa48d2124ac8c1162264568a924c284244592f222c5a8998d225c1a52309989d926ac891ac609e22d411e41ac4d49e923276184859261d4589525e9aa1450af90a0de578a955c0f24a8990c60ae4593f4cc2c58d056a465245a85754410a918bd12e19cc52ac22c9d93e15639825d4d0ea29a578a91491455041c8879522ae5897a2722c430221eb5b4a4e4652b41d4428972a23e8a88a91625092658c2845f46104bd5d284acaa20c29d89193b55c59c3192612e5883095e1d4830a084985d5f45a83a9029d8870428934ec3484ec6952443a8e4bc5783021b88f5f43ca460fa509465ca4a02e4a30de2929a89a8df21d4708502a46f13c5183b2fc5e42f5492722fc8f01bcbf13ca11571dd23494a9a36236132b294515e15317a2bd5b2624944195655c162564ab092ab20c65289b2f40cc33afa1bc18a2a65c95626c5190e2a618a55b06a08a193311b153564999561bc21443caf4d42a620cab21d7704f8b924a5e84f9061dc3985c82245c89a2b49f0d1274314398f62b22e4bd2bc17aaca9212562c3149c8b954c2145c8e620c564a9a92558608ab0a52e440857a6a51a5e2a617e5b4a28e20b154cd110649427a3445caa65149f9270b94acb285bd2b32653d8f0b793f6ccaa9452fa63c9392b5cc5253350454c608b960c50c12a524ab8bd10a2e4b9aa6a08df14f4cd7724c2fa4e91b056b021395b4a6aae1f4bf0bf15eb98770af13515615aaa836a8a1f4bf24c5a53d19f05f91b2c44ea9a2ac3e93d28aa483c96a1452b45253d30455c124ab3145040b128c7f11e14924c5197e0c09621395e29297a9a5c81744b8c109a449270ca214388554892b43c85598a12624ea69725ea461452b44784e4a9902102514c109323c4c89e94a5786296215e524b504995e4cca485791e6885a89911216a4f8971364e8a993324a48cab055855a821e43290a17d214a191629222c4d0b613a2b423c568970feb992619524c9f042a6648c5aaae0b6a9a29ad2979194a29253221565a8268b993aa095e5c84484495618ab485dc4ba8a5a4a6972116112498498fa2d438a9210a2e4274b11564f84f88512e4945bd6926cbd42d21)))
(br 106
(br 136
(k 9 23 0x143345a710d0869626889b14a33c3e88b15a5f88d049af2609630930452c40b648549254988ad04b4b150c3c95f1432b41ec8d34425a6891291825c9aa7634412e68a865a80c2578c710a5040e625c544cd4945a9220fa245271792c490a4629e284892ac0bc524a154d252c611cb98d128222c2994325a1cc3c8930306a082794134e345732d41ba7650c4995720c0bcab0fe244879532a42fc51c9395719e54d6b0d108910a344344d581147f26a4589691a0af9355e4a11c55d2fc54a7615f4ece18730f658d2306392205e4b48b2ba21425a50a6a25a448b512125a2d5271620874b4a92ac1261522f8af0499a25fa7649c2a4cf03d8ee24d230b52acbb44c4ec5489184689b18e2f4a119a0bf2445b16249c5492110e5589396a17e2ac8b1a543ca0a660a128257c44855ae615e879064b454845825c54a5a2b4bd0b995a4c50f30658c528c71932ac5d92625a2a45e84895a20444833c38a5a152bd9352a215693942054a5a508ab1225a850822d3b25e2aca943d33021d3b15d2d45d90610c284730c619e54ab60ab224bc81e4a121a4c49996d26aa09511332a55305096a16a2455f2665b44b467a4e19e54a26658678b4a5e5cc89947135156594afa4e11349d53089176a18448aaad62b420cab15d2a4b690d09d8a944c9795106951c41a4a19a4944988914331c658de0912ac2b2578928b21a425e928f2508a502bca12a4951592b419a92ada2242a22253b2da86a6624a28e19e31d332acb596218e234588bb3446444ec508ad44c2ec55912142116a190615299844cbb15e6882e6bc92f4ed0d2d52d034a4a21a2764bc93834a4aaa96a4b84885585e83049b1f55d12f31c304508a92d45145447d2ed490568a12d44aaaa25a2845742ec2c45d95d31aaf8f2544408284b156545034aba1e533145292334910cf28a28a578bb25e608a88a49472f699952928234bb12d20cd148d0b)
(k 10 24 0x9282c97e1be2822ec9281a47124e9194326604aa4a5593658a622462462951d1e4176434b12464485792b2442ce9289726448c4d92711253c9994214326c26c2f5251426244692728691848d1d26a4190d016292a769a95302f64da4a1dc26cb512d4cc4296216a5d82c492a6a234a192728444a469888b46c09d1569a96205a54914b694b113b56535494ae9151be4cc45a2626206694f0612ecab21e1534d4a189a9765a9334c42ad2f2c411e26c668831822d42d4711422b424a43c609623345aa3a9885a8558b508a928329325da46548cb01cca94748a93b12643c9385a829a55a1e2d4505530ab08aa82499534bca90a94ac2ac630fe49ccb13e14b20c49c932c65d82d4509560a11225e4ab494389270fe919430af4cc1562de53c8faa65487117e49c4f87f2862ed1b06f90f246574a9a3a10e54c9184593e548390c62fc3881bc8b24c54ccb3068eabe454bd88e8cb1fca192744c2ec0a90fe49927475232366097242c16a4cc9b17e236919130aca5a0e612a93a462bea08858ad5e4a783796a12d2668595128249d25056a4a9a95608f16a2944a89292e858aaa6a474a08bf09948cbb02ac69089aa64c89b2862d299a6a282958af9810bf2141cc9309b33c5e85ed492b62652716a25c89a460e215349d234bc12e4587926a26a4d8a5050d7927a2ac8993205a8ae4c87f19e458564854cc565250bd18e4cc931be9682acc724e5544b8c08a4a4e6785e96a91a1650826a4d8832265085d82eca0a7a4c893a664c52309f2d48798203097918d232be246a388716a44c8d89f02929184749c2e6918c6999692be44c8d94725a2468e9560379251732bc97a5a25e0ca57a662666f89111312748cb52a65589684bcab4cc928df16a50848cab23637c8a88120c0b124655a5a2d4b18832860a524a9687f0f24992e06348c25cb524a37cbb0970498975e4c39594b49784b96a0992d46f97649499ad21234b4a189696a1fc928df57ca7a1622651c9987f25e236a095f32c879729089188d2424544549889aa4a484bf0af0ad0e61ec478b10b52bc5ca5a16a20c5288d2be2a4cf0af04e951494b552c294654af48d0b28205aa6a564a896309d42c1325245caa25644e841a16126548a8a8212f28aa499d12f50424d1f23419ea0a7691a4a1230b485059955d2310e54a4a49c2d44949310e899432569882920991c4a68a954523226928872761061522d5512c2858a6a625cca19354b415e2b658c544831c41c4bf0a28e2af83e8714d41264ba4e9188709d1a320ccf1232865a84e84ac932fc568b51354b4458871328982d44c87d2aa9197328e1e4968ad42d2113545416a85a1a5d809d1ec8596a5d8bf12e17e9189f46cd1))
(br 103
(br 136
(k 10 23 0x44ca18bb0b51368581065da1628c4d9422fc2ec6c86586596a2ec2da821e44185e9331960bd4cca8a168c82ec2d96a232af88cafa2e8498a30ba26c1f4bb2fc2f54d0bd07917aaa8831b46688c88b2820b62e645a162265d91eb088990b08b22656c5d8b319642d611cc5743ea1e48c106292b993942ca68aaaf65ac44d5b11332c498a321e51c44d212ae282a78b694924a5944fada53416d5accb2624ed2d0a51b466a662d651c9d95f14949caaa26149059a8244c49a66b5836266504a895726a49cafb0e3065ecb98cb1362269d9062762846294925ead88988b2425daa21e4b395f2ae524a094d2aa5644cd2d3024744cca4a7612d5cd271192aa89a16b0923133133314ae8b529e0ad2d5551232665085fac2152162544ae90b16d2cc97a46928a89230ad0a95b49385999a4e53310b19a4e44f9612aa266a393544d19059a6609b152a8a4687b160a314209916749497a464cc3490b2144598a13227c59893039214398a32b42b45a9021023c8998a6a462fca489994946448c8121e6686284ca461325684c99642c891410bdaaea4891a5e49c8796b19628c0b45ac9292d1f45ad5d14f694494b58ba33447a6624e32d8f2b62169d885a9a5485a8aca5aa695529213e9ca460ec9794f09f4ec5357b0c51524e49d92f26a3b81e4a493e43cd197b2ce5053304fa4e90889976133314a484ed2d4944d55529e2e623a919335050b1330a4ae691896899ab6a094f18c12a3083b10644c92854932334b32c57d2ac49c628b11b20d124a4ec9ca26364bf08942c99828ca116aa0849cd12aa3142ed250bb2fc24a4d8de9185a8518c10a32d42caae9761225f8fa1b462844ca109332c51889ace4944cd512b415e3a9770f6364bd46451c9789b2864cc284968c516224e5aa1631e5f84597609b2845f8b510644c938cd0ee24c169284772ed2323c2fc48c519361ec2cc8b09b56c2da5f87b2ec3050b0bf0c549c9794f2161369992316c3648c90b5040bb42cb113610c8c8bf20c2bc6f07932c730b308c90265a1e13216a308890a112d15e4c8609231e42ccbf16a93889ade07515a2249917e2d55d19a13632c59868a4607a2f41f4d115a1126083a8e6ae8cd5a42863d92313622c574a30aea6657ca791d32c030aba5a932244494ae943284398a1ade85a320bd15c3d85aa821468e9b23288c88ca464d4a786688995a1322d46688b31498a9a24650849c5aa46133245132720fa494cd19622cb30910cd18a9195b2764e45d88c902176448cb0cd4cca68b6246908554ad04cc9117656a325044944c827da12b4b51492aa2925692a1222d4891ab1325285a98a29248ca09252c42cc5692312226653ccd15d15aaa8899732669694285956a2849ca39312d42cc2d86f4cca089b0aea7605a8e28c92d2a4464d90b5282609962be2f62cd2713b55c2149b0ad51c3d97e0ee5d81789388b11925a2da9793b2a42cd6513e15254493962282464bf10215244a662ecab1332b25442b6558214b1272998a91a2305412ae0b515e13e608cd14134454a6657c2da99a5a8c8cf89c89ca5e8c96353c24258aaa15d08b2ecb502c54159cbb8d129e4bd3308358d3b09d9552d52742d0d)
(br 133
(k 10 23 0x24a24aa293325654c1765a8929421422ae4d4a68a52d24e4a995699896abe16a0b3106998508a668c379872c420c9b1769185096953c28417a2d5492da314caa4627a3142662ed134b44d4b52ac2c42852308b2d5870a1a8a2f29e94d16acd89a92314ac881425da5ab48899334942d428496af2af94f26460a4252c548484525591024b4a115208158d250928bb46ca29531021454948d166918236468a526cc111e2044e92d0f611662942378284c11962749689097a314488a91e44189a8c12d4494ab04d8909966084d98a23423691a4a12146c9294511a2749696a14a558a92645bc0c61949b10659c659822cc5592d45426c46ca684eaaa2f42b64aa5a0b3284275632da5345a92d4942ac5a98a9085584e9425cc9d8bd11a4b5392c420c292909591664e4b115286a821021764344b4b32961669a91a0b34b52112514a4d4448b325a0f290892848a6aa496a04e9252c455c8d14a20496afa0aba4a49cb346d2312d1028a9a224a2d4296bf89c9962b48991b16a2c25fc65a822ca2ba408e223ca5052945272a0a465c4204bb27a2bc8316a1eca489e87532c4e8362ae96a388c49393142269c91a15e3025aa4a12508d19cab13a6685585a9020665d8cd2b5351230fa5044943496a26aa78898cb2951d0b30929663888d95a27c4789188f26c3d84789b20416ca4916136658478cb294bd05091e2ac11aac91d14a07a9a87114b48c5292d11a5a8731dc504568621231454d49696a1f80e51312546ca12cc2843c99a1566285089d11a2265584599a17c398ac8ac94256866936578294a193522c0ce508b514a2bcb314322653c969230a122d672ec0af1842796614a2ac9c8794cc2cc4e8e625e57cb58812ae5d81cd5344ccb0cb2962964849d11614352c4d44b11b2944797322648c4097619617622c6514a08e4e84d9021662744da46278cd2f49912f09111a2ba2ac2e8811964349909995e23c568cb1bc264658f211a5452d0559414cc2f94aac8b518127250823655c9695d564204c50912b438932b885d8509662365a89b1961492823b835aa65dc8988995e2c29686583e902509560de32c96b0e2b22aec0a469a822d4b13a2048995f19626c9197a07148c65855d234942d49ca262463f852a9e4b51d2a42864d82663184955927ca12f68d85d95e1ac17a4d90232c26c4d45290232c8307931e3985d8a123c13e57a1a54cc10af16526a0ad23446c1e46351b524c5932106528af1dc264468a554c8692d1425985291e0b511a26a4093a29e8d84e97d242ac899141434bb34519)
(k 10 23 0x141051a424d4ab4ac54420c2964ea921cc1064c8a114a558a4a4a2f5191354ac3168ca722c49891519b2f69089a9765984592b22aa185a9312a64cc4b50d4ec4acc114b055a96488b52a21c45093209d2947509d2a41ec28ca51524084c90d152468388a915613a5084c89995240a6a14b1662d40a69995222c5093a4f42a50d50427428e2a64993aa597a21a296a99828c8549312b24d4a894b29254c9ca562829d822c92a3258c9da2a17b49c508c125a43d2132c2ec5184e4a089ca8a468c50412a40b5350a362cd126213b57cd90a09361492ae4da6a1cc4ec176aba921a4b19390a11332cc26a5893654a62282628304a110a26a599461661625049c93b5b44f99716b2b69a81348d135274a3141314d11b28d83155728a60c9992f0774ecd39472be59c9c9562361390ab2142cc968e624e418a32c42aca517a23615a2c4ab26c2ac994cc26cc117614513318a1565690f59425aa489d04d95ab29555f4b10611325284c9820af2c4604a14d41764c97a2362925d96abc854cc116aca84b44d49393a1c410a9698a58849ca1127524bd182236524c09272a62ad3d50413a1468d84397649c2fc732c41c49904c9355148312b24c49c50d1b294d14840acb1a2ba9a9760a12ed7b274b598b15926a3589b04888315944c9916a494266508b51229a9990519325cc5292562c125292baab22a64c97d2a454c2a654a92495412ac2ecbd05d98227c1224693615613a2f4b31460af264bb56429611a4d84693a2ad6517a264a509f0b3146296358509761cd651562284886c94b294570b2a96a982fa4985b49f635890916b40752eca5949345650b295d345311655e455c67cbd96b5945249b0d127d43068a962f53314b09912655aa69a80e2574b352c4d9472e65fc1422ba60a96264b98929732cc495472ec5185a956a0a8a17a08d1429a8569361764c83787d0522641d8b52a65ea92326124524a119a17ab88b59532f25b53509b4c426c6b0e614a51850c9b49c710d90ad03b8ea4c85b1b22f54919a24e5096619a0ee2695608d28c9a8be059adaa398714109b2822355955c5b45255952c35aaba6a92a368ca4615632a508389760996744f45a842a92096a6a5249946ca110f1c48684c8a33157911b22c31446c2365a95321e28c968ac956898a6815229885175185572e626aa595346d2309295648c6f091af29596222d3111b242a781569294f2c45fa725740c529218a909626242ae54c184b316a28cb128e9a92746c26a8d8b529aad891a761534844d87b116242598931469584c492892a465897623610627a9194928486932236514cb0c09573153950419624a508a98659970cb294b30f24e87352c8688f146142494989411250cb2d46682cc9324654824ccb4c43c824ccb11620c890832465085b52cab1571230a161ca8a8a23cc18ab2c2434b784eace62c28a9188b5eca7891a5e2462462ac432c2b985154b2f660d272ec1f4494ab08f2d4a9832d250a30fa32c298610de4e9530870928ea4e8a51966243496a2a64783d892aba60ca98a52aca10b52623c85080e5613125a85d2721c48914714b4e4969352e2272a993d14548c0ca52c1bc7b5142b85995648ca12651346448c146a092313907346490a8a5d851a1a25632d530bb4ec24a2840b1505490614c463d3d08d1422fca393118a929365ed2310f1424c44d52509f4eca329e2d421e519960e6908a0850996a9a362960bb23c65a324c48d8b5242899822ba0430de27649a4e294a38a9aa20de54a822be49cb50931c4449310a10e21525fa961315048d13d0b5514275251272f68d88daa64c5230b143455ca09452ba28e9c92524e48d193651d)))
(br 133
(br 94
(br 140
(k 10 23 0x9109d11e4bc658c723619a52d3311b18e23d23284142488f229e57c979761412fa584b794246cb304792f2842e95609332c638b309327c474199565c85e5413422f2be91523a60826c65082152488329664442685498a136274710af88f13e498b329e2c6978a7a36236c188d863c9351497a460f625c6589f44ca10710c732cb884f8c62e2214a591d2cc25c3c897996a09721232fe4f92f0f253c4bcb317332d330bd8a7aae52c4f85954f282998548b95bca991e57c2222845ca66979562984288116110a15e4092e113266478530631664289f1265583c8a22863223ca821264941ec0ae5597312e4784789e898929131fc4954f14f4bc1949783f8f6bf8559251022948e88f19c25c575130b65049992f17c1fcb928424c16c21c93284136509020b61e457a9614210e4981c8f2198751123884d4334470b624ca11561745682cd4f28644d1524415d28657d1308f4cc9794f0895144bc99a9212e628998cd494a10ea888498af09f0492662668989123c1dcaf126558972a48b09290213e2cc1e56527a9991514749422653c8f28a4089f0621448e956244b908b15225e23c54956205410558259665c8410a20ab2e4488bb13624c3d9024b862854912494b689708e1445845b097514388478f28884cd1312e4941025b4b4afa144b0972172a08ca1112a44091a09359c14d7b0c60bb18cb393654c1264698e236599820e215a26648d452de5843a8b322a9295309f12331d130bb18e15f17d2522640892840a9e8d822cc704e0fe4987b222a488984fa4a55845972508fa16d1965242f8598e22a43ea82314194891222361c8638bb11e8884d865166608368b914f0bb57d3d13e0ae1c82b87119c4bc930c70639161c8cb19a18e9e89f09e1022e5231fc06617c8b15f32c8908b08b31cc52844bc24a4f47f07f2b46289d2962ec2785f0f6638a1a9e03331c8f05d91e1fca986b2369181fc9332c4f8a789d2de48caf92f2cc790408be49491823c5bd5f22c358458f627d130578ca4bcb3121121314368a52e42e44e83f22613a2e4578be4982e49324444ca994f32c1723b84f0c627c4791b1fc9726425c224225112422cc0e24949b09d2cc19d2313c2424e88111e4b83f9964c8888444b307f48d2505b0f613a158d687a22c7109f44c1fc2789b32c116438b30f62649728425e4e91b18e20410c8f12f48c899762ac23c5249295624a1d44fa3632ca904f09b31ca196f22654c236a587f11b25cb3304b5)
(k 10 22 0x8511e0e2264274b319622c13942246504614b118a558314a595632c810b304f94108f1664ba8a0fa6384984da82508a097691859ac260859891a8a31cb5494aa852c898ab2822be504b318a9294311329424c4ba4696848c49493166508156a9a8244c0712842696d13aa08990ab4949314757c24a508ab48c3429193d2ca6088d4e427a4d96a1be2c2a0a5a0b948c62831c93102508ab16a58a3a2d211d11b12623cc116318e92a822825888b284126a09494b4aaa2a25e126479330b696528e5dc2ee42a66cf849b724742ad134b426455966096a4a4b84b9be53c40abe126126559961562f25f4b293304e1029e9495045254f2653d09d52431d25136292a1a8211e55899ac2498499330e429e9e86f9415e49c94a13225a32c8992e5f42d8ab2729a9612f24754722654c9394f25e2ace297d14737d5f28437ca19332da29e10249450ca99265f49a91d284b692d5056909c89cafaa08392e218f4e57908151c53d351125a5550508c2474a296d0a14940fc4c9252e423a176a291b11e4b864d252ac265134b42cc46cab176a785592d4ccb11692924d42049a8b149444825c994f4b50b5125264498928f24e45f5492da6082926393618e9985b0a11944cc790931ec5786b0a12cc1841ec8d92e5a8284b52ec2a6162b6842aee9995612f0e25fc3149c89727ca11562c434649823c8525e558c71625ca8291a421960f2079554b54944c88902ecc51392c45491a11325c8f0651e40ca549791333144495622631c9996a0a928a92aaa968286b0932132a286124a2cc3e82d9454cc5844bc4e47131c2649991e16631d2509709f31c4798a12e54a8224a10e659132ac494495150ea314810a9844a8aaa97908931c4c96a508d088f24a25c5cc4f2da17313c559532665aa922de5f42da4945d9324cd450b35e49c88993331c5495a16d1f45a91318a28e525250af0b1142b480d847ada25e27a921121f53913907b23cad1252042649c98aa2855826d5d10aa48568f61e45d85d84d8c61363d9322920f2928af1322249331c28aaf8c713315a558a098a2cd5348d11))
(br 85
(br 136
(k 9 21 0x24e24249cbf95b2ae60c59a6a4eca78c9a5e15f314548b692a2957312656c41a5e24418e978b9a6659ca989d92f57ccb13315211d4ecc70c724a20c50a5e588494c72cc20c9996a0ee24c4188b2ec2e618c9798a2cc5ccbb53c2666289323d4112704b8c70f2588831222a45a8b311ea093e065aa64bc5a897a6631c184bb504499132bc15327cafa922bc1f451d2f2fe28a050a8a5899aaf83352f2cc31caf1529282b46155413e4c8a1152494515333140ceae8a92d457c928af18f55cbb1451334e40ecbb06562ca991e9189296d0c551cb99131065045345a94149c5cccb05042a525314aea465cc494b316a2725044496731c9f058a265045a8432f631c318cb063c58a26434cd16a24a6293e24d3b05a98a13b24a2d4a89352825158f55c4997b12351c6595e0c548c6585aa4e13e8996167c494b694d1135cca084fa8e16d2545151367c37a6632618ab99575bc314928b52de2b689883266478928a39450a9544b2af60c5a7699ac22c24955f2de26624ca38b364c3355b17355456c2da6695d51c99a4697a5a29e28e44ca295312f53ccd0fa12f0c719656aa21d42b5794941654109998a1132669299a50418e178cb272524418a087e141564534bc1dc494c523c4cc929230910c555ca98bb44c32c752bc33499831a9e18a4744d4999970f266a4a19a41863a923782346115e2ec268a51f4a10a114f122568831663144cccb22431c9996a18a4cc26637899a5e1e449a4a5b4a488306f1331dccb0318de528b31331165a82de9caa624c27d23062a4aaf85b52f2be65827cb99495fc65a666380c26394a1cc28e1f51313332ccd29224caf09723c44c578c72ec990968a7a66658969332d45d85aa8203ea465daae08d4cc4c9990af55ccd0cb25a44c912a519)
(k 10 23 0xc295126605d0b8aae25d2d12b2b5850bb5449996224650481494b294d14a26652c958959255a44955f09916296a1a1622969292d2820af27c378a4aa62cd5706d2a655d4f11316c1415cc5995352c55ca0a4632d450a8a5a54cdf4745045045b0922b455c4354149436a2a13d07348d131be53c53cbb13d272555411350a44e4ad91318e2688324a52448c9295a2cc1321325d92f4b44bc0f52d4cc23a31c26a9249426697a1a27d4114123c2e631a9e07e4ccb30bb2d45e461d2d0c75044b84495e53c2bcb5145494c52c42665289ea824941f8df10225a44cc532c14924a4cc4952f15a3155914a4c97d11b0b349489857a6658849842a66b28b5028e4993246d794742da398a6a666f84c84292e176578a99392de1242985d1cd73106644264094730851744195e218b98a50e697822c6327c53c8d8a10de24c2ae59c4192713e53495886b98a489964c1164194a14f16f46c52aa6c191e09310c4195315e6585788d91e99801da9e1f92b2c42c45d1bc9988b16a2a61cc459332bc5d87514a13831818c9914a97966a088e8498af0af25c25d2f15912651c99a5a25689862a724c8c984baa644c9991e28e6f88e9412d5690428fa4f4968ac849a3a2b629256c85256a084c8ba5781cc9961c23d330af2d44e55f0991492bc5a93e14d504998a52569782d4992b5232e521133032c490cb4cc8119a9a85cc919332a61bc15eac99627c59aaea089a96a3062d496847967171226628b319a32d5747415e63833499a264bc315a311e0af44c8b29e9a9412922a615ea08378134af54c59a9e65827448cc529e604314659520c52051315911a568628ea9aa4a0ae2c24942de89a96458a50fa504a782bcbb20ca483794132d1d28405d1bc5046324a0fc4692f06b0eccb13e22c05e6588b2cc504c708d2041bcb524424c6596101092d5842c2a0a722d411eac8920975845d0a7916bb94a1335dcac94115e0c21f90a0fa929711390aba72a7847a8a48c29e47a8227c23cb525a8e8899592b4b90830a592313a4b49985731d131572e45d8a389e95e4944951b26648d410a514118c8f0cb052ada2349e8a7b1ea08b6899a82494bba8e48d2f14f0934357116d27c1846288f19a4cc418bb29e11e5241f4a11265c8cb0999530c66594b11627ccb81cc39133282174631025c8bb24605d2e45295324c44cc72bc28e9695329e31465846d215049e8638a79969989693333457c9e933282918de29e504435491611af62d2517320c3d8544b918b64c2e4a518e1726585c9662344ccad5b42e5234bd590c50b326665856a9220c1251bca3ade32d130b292d3145a93e26644c968cb106668bb11e9a8a08bf94712552cb988320454c639262265286bc52a9614164cb995351c9a8de2a651ca483797220c96837a4a57d6f0a997247855d73166a785c8408a11492bc49a8a126c588f48d1d26519))
(k 9 22 0x50c2225d95315e27c83504448a098a28611ea59a2282af844c770bb4440f65d9062bd5504c85f4c752444424ca98b326a31c31d1111a4c8498de4945aa3a0f624c4393a31405d8c724cad85d885494b90b92cd1d26a5546288d2229c821c9d345412840fe1844c8215410e20c64c92b64c932362952108da42418264264b916f24a64d4121a23c8da425d8132495934846f18a334972d64cc2cc26692892926639492366889b018d6f2726389b2c2514418166a29430de4b99a3141069782cd2f27657ca192e5da2215e2cc1762bd454444789f14511e3d85c88f20c495390cd4cc2cc8d9a21bc23c1cd450398520e61f8908aa638398bb1e42e4b315f1fc23c9f0909761b48892e4cc930cd26ca10485432ec8692518a44c689332d52d0930ad836a9231c9930e2553918a29205d91a284d111e27c5784692663859a360b331c8d8c14e455c57a8a30a60c1b44185247f25c55ccd15ab892b085344b911b26d250969725c4638478a10ca26c2841268e8b32e42bca48ba4d57911d2543c82e4bb20c991450992e46f0bb2d42e4ad14155455cc50832a62a65c91b09331c27cb312f2d4d114d1362641fcb306f1324b8b561c16642850a7249d33484344a098f16a4cc5785d93316a194669410acb0a2da398b529224c5d88f49421d5518f26662a8a05dabea28931a2408498428bb0feaf89f031ae62b43d8932ccc744523)))
(br 136
(k 10 28 0x9b1260bf364711192cc12e234a08753645909f116142498f20f636489043966494c109713b43c968b504b89319aa3a326585781ec49a324e51312d21e48c89959184c689d8b5a26628d926403651923e4cd532824949d90f22c4d9262765d85a9130a0a764993332c0cc878de1794ec5f8bb11912e2fd4716a43c7b16119654c9990f4bc05098a5d86f5143d84995344d2320424c4d8bb03db1e27c4da465bc24c50aa64783349392214917e2348b08c8591ec910f21223a8850a48c25688c98a1355749989118a2345a912898b6844a6a9d84ccaf9410fc9790f32c2aa1228c8b544c32d3322a032629022265d8266a49551334649116a179245251023152315310e18a2252303b19c48cbb19611d314315330a998a89891a922d54d2a4ab1330ad1968996302ad3332c97850a765b4af88a92249855936276a18156ae8712725088913291826c0c2499422d5231565d8509132821ac5a94324626cc131c51c24ca082aec1a825a4a2855abe5ccb194329e0710f65f9a25d8408de1564c82ae0ab1025488d50419c7b286418a198e1065f97654c2ec9b2d421a5a946055b4650c3444c92628cbb05d8bf25e27cd112f31c37899156b685cc20cab2ed5b1934952d4ec5982844345e8c74b4b327601fa5a0852ad4719b54cb48d12ccbf16a56d330afa624ec5352123a17a1665683d8a62b22d6a48d924c31c450319563781ccab27c28a1bd3b5a408f2ad550f60ca5196a9285d93b3444c9330518d94ec5985185189296d1cc494cd57c5793317e558276a28d117eaf97613331e132578bf2ac598558f6b589fade31e4fc5a8498830e628c5984b4cca198e176bb88f4b51304a827d330952645a84fa4a6283b8af01e2cc2ba4e0733223349f09954c5483e13e54c5a85e157276c7862aa63789d89d93e4c49cabe16d5f48d1532824952f09988924a428ad242266a997e5585ac9284697a2fc315410892d4ab0a6946688931251a2598bb1ec2f4668af16a4d849428c99925242628b319a24a5d84b4c52d4276929212fcab0629412d68e9332923459970c26415ebc95316d5044b4b516d664334a12aa4c45695625a928d16d404190a579250cd1764c84c95a24a978bf2ac2bc9b69c18a28e25aac899a9a4bc4b497aa2928908bc92527c598af2642f5550c51525a85997e5589c9a2c582ae92814cbd4cc4b94116a31e6685a94154c4cc4c57b2d6266299252fcab1412a65183b9764788f8344a69025245e9764cc4c83982f9761769786295e18a3287f0651a22ec970632fc2fc8317a3d81ec7307b1943f90e1390c51eca327c378978b50632fc3286f23e1fc54cc7839a3e5189f15c4c42ecc38235872820e6629466886f0ad9025a82ec8d0e63152511f4cc264bdad62585d8c08bb17a3d96b44c6dcd187b0bf2ec4f85a54312a5444e56d143264344a1266cc85da921a29095324c4942442fcbb1b225d6b07f0bb23493b5666c2458b04f99abd9332cc1b2bd91f316598ca56ca196d0de24a4c9551462d462840a82484146a08e652425d6b0579322d4bb26c0ee2f47b1361bc498632a627c534a323c314988178adab292892aaa0c21bc5a88d21c2342be9285ea485f9662d616a99a4e2aa90956a2820c2847114d2fc9284c96a5d91305083897ea19660b550c898aa2ac1e4559512722f2c9850c1794663c5786f09e1845fa760e6898cd0178ab09e9795f12625e3d838821493344228b52fc479764689c826495226494ab19a628498fe63a46292494989770b32f618aad93b0b52824cc548c50c71595f5250a48c52aa2d55f51431d312ad2343cb1)
(k 9 19 0x968499270c730455a824accb02acb913e5b4a493d5051b1392cc5d821e8d93649c38953126514504608a29760492e4a94e459a460b3156918bb2562d4b112718a26c0b65c92b16a26d231820a998a5c8712c252448c629368d8314bca465d8a492b24c284968b525e57c8799690862857d7921e2e46fa4252c24a9c90f304314b144c5842e45aaa62cc0f65981b49d08b21c6392650831c9316a54cab1490338995142ecae8c72ad2504949d11e508e20e2b88514bb204284891710ab956a0972918509230cb05aa96a0aa6246408498e218c5d9521765c404597640865942a397121c17e04392e4c9022b227e3c93d285450da09d1429293f2f25ac52d3d55c1321c54548c08b4d56b27e2c22855d54c2657124c2722a49308f17231c5a8992849f0cb15d55c4e90e23d812e21b41ed0f4946395309d5846594210e0f2509721423e8b52ad13027c5d926898379962a6638b33051909197e5b42be9289dadaa08a0a3216ab784648b54c628504970389168c9721262462e55f2a6234a38c5564d9))))))
(br 112
(br 108
(k 10 28 0x12aa295b1024ac5045059129a12a8886515322e12a6191212a46d2348448425c951365684f88d98651c5055b16a5150908b8de12a4f865058ab63e827d8f09557cb7a2228e56cb0a7e030d5f0ba2b5932a613aa38ad85959c4592a15a3282549f1f5094a420427c27cb51362ca320952b4079165292424cd110ca242bc96104fa222b48d89d4c4484528fa14713e236534c3191484952660d4b28588fa84884860a8e4ecb50830ca1823e8b113a0651ed450c12d42943042f8ca5343e84ba224785295a8cada9e97a2e454c8896107f13627c0f6304951bc5093f15b5852912346c09f0953045f0f614661a528491906f23248c51890a9658461861a12658595212b246c84890a7a4ac9992709f90930c30d5f14d54c2be51a2e0de9088b89b1fc2b427a3d8a315a8887129a27457cac9532fe908baa324fa5217a11a4f45e9190bd5fca6a2249c959174ec1fc53d2127a4a42a63f85f19630c84abe1468ca46a298a16b5bca497f06b1522c53f1670ad95930d3d08f15b24c9e89e93e58d7509513e4f45698a13ea883faaa1924fcad9632aaa484a96521d5f0b7a7e9889f893306879770650a913e2f4648931d42da9f97756c1364985d5512d24f93f0b15cc950c489f24cbb86f2e662812e23d0915f5445653f28c60d3d0a321c554c11523065e84fc952c4c302c49527aca9850cb05e92a4f84996213a27c24cb130d7518ab581bc2e8792ce15261aea4f45f44a9620ca0f230c957145d5a518a0871623a93d0bac2ac6a382d64a98615a0e21863241fcc55b45c9465dc2f479162a38594c89869884585f4f52b15504b12621c849770deba843ace5bc6fa6625212e5744a42bb0e252b194b28a4f854ada1ec5e861ace195292aa514a685c86556430cc897d2c4a5a7e2ca09527c2d6ba84fa8e172aca7e9485b585215311572fe3785f44fca310a52cb916227e648fe0518fe2a21b5752b230c5885489b195291754f45545892b27a564a4ac652cab94557ca78568a90949865884b8f252d0f0c115227a5e8ac97227a5698303cab212a1bd3d27c0c325c418c12be10a4faca28c30c7517258a4e16717f30643d751621bd2929e9982e44f9462963c8a798614662830ca33041e49897a13121451c594856342e461aea5893d4653b01745695519230c458c12569491b254c18252648b924c61ace2769e899a4203991b2424a94d10a478752c4cf062b025d42546988719633c324b393a13633c4b8c30f2609590ac92a4f84f84a93324c11a4aa8e2ca138678ba5885bcb195a12a998cf18652555159315290870c92545e8c31625484fa4209502e96212abbaea09f2558d0aa31529242214a2972095162949312ce52c325215348daa609508730ca989d2a46283f9723045e94f0c92b458818a5c8fe4b8518c912e31428cc10c32f453cad0be278588a90ce51c2745892e20c6f061abe6581a45c8851822aea98274692a46192620c6582796267824d4f29215a3f861b3e29ec793691832d771320952e44c91a12a6483493605512a5486193212e5c84a8fa518549210952e48513309527a4f9231324844d98a09b30c4986f19e2344f89faaa194429820a930c3d87927a2542545d49493d28a27e95ab212a99899a424f97a0c12544f8d319e136648870c928c4a57f18a27e2469e99614624c59c8719e27c710971464c44f97228a53c53d33484ad4450d)
(br 111
(k 10 25 0x19232c1522b417abb8bb992928a885ea822a4d11211496243c8ae992869261264f8d6a9a2eea38bba1e4c451d2b24e2960c924c6894659c54d592a25044d53d09f4c487a769989382aa4f4b08a928a3543250d13e4fc9326243c95a82999472248e84f8b194732c2a626d0d1461dc1332f45c8a3434988ad27c8705599651c5aa7a26a29456848451a7e152a392713e1469996b32c2b4196a9a1a285651aa34c2b28692115a57829249caf94a5ad0d2fc5940f4ad08b27e27e4cd532fc5d52112152431e9f8569752929089f17e5dcc18baa6649c2fd470bf5ad0d098aa65097a498498ad0a91251426487b28c958b51722f53b0bd0989961425f8c91d44349089392127c4d8bf294262a9a8a1592f45c9aa1bc27c7b09f09f2f56b12b29233a5250d51c2e4498ad065079564a2837821863354b29092fc9097a1546485e9960a94cc67c8b1465295612b28c8ea7644a5212a087224bf09d0a14f4cb1aa3242acb50b917e1ad25014a9997b2d2574b195712643aa655414a5ac872ae504a7893524a393b26226293849d3116328654d290a51263253328e5f82d2a9949474a19670a49269d93352c5245243a894aba5f9412ae49c9d823d79172a5895494bd0ab0a5a764c51d13b60c5248715f2c656ca597b2a651cbf057a3a60c4e9554e42fd331315644ed673444c4545491270b283fa92545254ccbf09297e545832821832c6939512a650464ab22a6544a6899a8e50567064aa62822fca98c92a2b39272be564ada5210632c998bf0c924c988d32a651d3d1451274f498a9e14a254a483ca4e3444d8325252922644d97e0bd504999312a4494b952d0d0790bd0ab16f26637859c7951c2acc90fe5f8a1a7a2187b08b05588b2fc850b61dcab93b02b49b32455a7a2c65e8c61164f42e9830b91ec478790549924d8a61922e47301fc6315f21c2e4509161ac1bcaf2fcd34ac2522644d94a2042f4d31a25642bc568bd32415a2549e8d12bd571551022188529627cbd09897a5289b0bd34c2a46f2b22642bc698bd3442825e8732b4294428ad324891490d32f44f8ae17e3f847857992106408d31564a4b505f4695245e85792a33e528448449514cca190a5c81fc5584193e999960c920c252564ab2a22521565dcaf5f42bc40864aea5450d4cc2bcd31ac1752a2999572be5689f2b653c06350c2a4a9916494ab21a21a948698a51a32a45789f0af21533045a1a5bd4b2f4544a182f4579774cd530af34418d8f02f8d12ac8b0a552c22d272fc17e0825794354c54ca914363c54c52d6531e3c89293e17a0aa3c8ee1254cc6b324934850b)
(br 105
(br 133
(k 10 24 0x304214d0824da12aa1d4275650c098252a52116a282fcb799f6845893d2ae95860945256604a692f145292d08a91650af182ae9754a4295b3093545c500a92544b926948bd30465852a322ea4284295ebe8498525a15145883c8a91622fa9492f3045fd514941265489d0c132cc9434494b50ad095a7aa48112a295a0a586d2d6a888b274b9192262589729591e1dc9788b10a2c44b8aa93328a658bf186548215451654c45953d0851a4544cb30463c30c12aaf9262045d4c9145564a91512c410a5497e0ee578649451622fc5794aa4a1a23a21a4bd4531e1969e886ae20cb51567282060ad25550d11d14aa2a92296ae97a0b12a4046aba295491963245e4bd2a45c8575651526085495e1822e461aa21331a4989872b44c49996286a4a1575442baa0a3a2f4489a20b14acb50a493308f196544998baa9254824c6595215a2bc9d5742a2c6aca15e5282fca792f4cc5e93d0ad24465982868a4a8a2d52949c304a885ea8a4f45148113d0b897e14a97a8a17e57856aa212f08754cbf1265bc579528682a5250fe5a8d14441834748ca924ac68a7231e23c2964491927433e5791151454c27a9e2ea534888549192b4bf15b31a49c5dd4562c2564a95b29e634535274a42bc4a4932c42b43a83291151419423c55d452b4951620398c1152498af2221b4ad2e41265c91622e3b8a58938cf87a5d4369722f252d452f411e578bf2d5250af09509323cb90991dc254b112e30c4a45c98212a6584e4d1186304458811723881725d49492a554a284a8a59922e56524c4b8bf0a5957504694652aa17240856d55324af196444ad02a649a964f4938c31964e8498ad4ac7d05c95e0a92bc648c118621c4b84f09323ca78491164e8a7a8a34a152aa898b46324810a92c48897a15e14b2057d1620ee619112d51d0cb296296588c311625c5f806a32cc915e4a8bf186444a90654a79521fc4b98514f2a6ba9261f45f8652ca51440869222608ba8c12a465860aca204618bf29a25c2fc6915e4a985159514254ba8fa1529284a962444b90888ce2a46087b11e22c53c2fc6124c2bc97196093144aa8b39922c4978bf15e9385f89117712625d5309722c0ed7b52ca50b90a52fc618970c8a562bc53d312fe192ad87124a342a29410af1650babf84a8b92fd3324c4cc5ca2229e22d2f07f24e658499330971fc978bf2c42bc59d6508f15eab8971161725fa9656858d272fe59c189634568b149c13d1949325654abe31e4b895aae152a9857c2d162a7812ca787e22c2b88718d2fd3314f152bb8168af13a14f10d8f1922c52f059c5f24c2792f0932bc2b49297e0792e425d19116524548c12942bc47992a597a86a4225e4a4dd)
(k 10 27 0x6599245c4cd3512121c13306d2f0f65e8a4ad604085794a4f49a8b54cc8ba5e1ecb5a3215e4bc958578de15c90a3a0deaf84753d56c2421fc508af45c43935266a985e93527245c9090d30c0b525e30445c574753d13d21c2a4c35446e849d1d2820af17a4a91914a2b44d415e5e8484bd444b927a09f9774842b8972322153529a234811215044ea6615e4cd5109e8c4a825dc872a42743d484baafe6bc6050f29e15a5f8a08bf5bc152bfa96169324528b917e27465a6a0b9152494872222961784a8e2428971112344445752112e4d54d4cc5dd1d4355305eafa54d1710d2126e92617a06f15e5e91945c2f52f15a09e21c458ad019c658852569a8428a90674846094f21e86926a9a663744d4578bf42437488aa24486186f0c32f45a8dd1961a22122829a892a56274930dd2249791b4cd4708eaa649c9f825d271962bd0d27211d2fa2869a9861864387715e909330ad8765bc95810d214740deb3a6a0a30de568ee00ed5f59d274344ac282959352922e693a1a4750f0a2a124e525064cc0a4249c4353d28a1944353557d3f0424a2ace25c9f84d49fa66ac8bf2f45153d2722744fc2b53d25664c09550d5f3662fc50cba96529ec7a3a07a4750f2669080ca90a6a30412e5ea324f49c94a27e27e595810ce53cae8484b3977292ad93525606156c6d43c5056f21224221c10e878af2a4ae85697e9989715b13f64cb789f8af43c734355310d3749309b0712bc3246888b12a2948e84a9962845749097a3d8658a315c64c8690e10f2845e9861429c84092751411686a7a0af4349f8d111650ca98c114311654d1d46429464a663752f01a28e93f2b44cc2f4bf11e928dd24c425392c604790e8ea36a3825553057c4ccb921e3044b88754c5184397e49856a122bd0d23a2d44ac1114948c94124d3316a46d471fc4bc12225e46d452d24acbd07549c4e8a54f4a493f1a201ed3f25649c9319228c6089d4f461830d5514a374ba9652b497a4224e8c830c5c8a315a594658af4848487f26629412e575211ba0c3196908a312a54887a1249c930bd51c515194d417a2b44e84e86d1225782f4a512a2e4a904e97a2a4889820ea2546ea129782baa79091494842ea90a7e25c0bd19c8712a5744b9214cd530a55ac939262a643c9a96b05ca1ea78564bd4bc4bcb198313f5ad270ad24231817a4aa42958568ee17a5950922261a1a4484a8ad1492a42ba4a93a0632542f5930658a0ada524aaa421965253d13d5bc57c8daea4bc9d47457c9f8cb2369a854ca4a7a888dd23249486a2e94825ea9933252274951a224230c2128d8274329862852926221c65a7a4cc9797a1292d5470658712aa5ea2e1094d49484d52f2d48ba322425289a848a4245c8c8852365682d65aa365bc49857a5226aa48a901ccad27a4cd534841271529a9862664994125e5e84fd1b45cb08a89722941725ea329283a91b11b2d4a384a443c7321c2bc9a86912643c9d063d2927521127256484b903048490f1cc429262e44d843c939264e8972b495049935484468950ad43c1ec388ad4a44843ca3626a24c908954e422e578bf2d4275471470934a48da126884e810aa892a17c9315e32c3e9520a9a4243c4b8a4a4e24e18d2f18145d291172d68d88da6a09730c4e94b09b45c4389351c49cb92f51d1ba13321232c2429995e28d2f0f62424382547119615a488a31090baa42b38632c64fc658771eca9819697a42438378a52a64e86595209397a378cb305290848185414844294d12e99834aa98af2aa9097512e67c2a439a1e212b7818230aa625d334a49392613f21e4cc9a89990a14125253d3360c43d5f2ee152b590924e49aa209315a2f5090c113a5250f17546c55457ca994d12e4757d05d1d4979254844285c843d2b24e2122453524c4d4a9a92095a1e4990916b49c21e4995b2a69fa52a89861590952bc65aa229517434b1))
(br 132
(br 96
(k 10 23 0x972362be938a495519602f9462aaca0c32f44988b2551d13f17a9788e96a0c34f49293f13d2a46a854a4602f13e236a38934f46a97a27a2428e8a08a330c929234340950ea8e95f16a1572c6c796f30c30d274f46a92514148c9c93f56c27e5bc9090f25c938af146979621471ba4e95927a10d27c588632b237435486a4a5152f22221a0331494949b155484658de515231230dd89d1472464a8c95044fc4f965484296a29551546ec919aa868a092337454c4fd474949e82de398dd2ca3555328a889269982550d0a337413e30c4594726648d0d18627d6528e12aa29792c248c6e9125e827d1d1baaa89e837a1a5549195e2d40cb224b2a7a3745a8a30bd2bc7512f35492865857a4651c27c1bcaf12548cbd01bc972f4aa8379474349198658828d5f2662caa992b28e196918fe065a8a9ea2210d49c28e999531532bc435211212a64ad3d254a289994749422c4e8971864850f0959466e8a3828d9b18924a3755f28eb3886a4254cac8b6a7a9f822c9521e48422d271625e8484bd0bd25425451a4a17a4e8b79ba3a85889f17e274d524d2904a55f15f444a592624ecd8634fcbb91b0515431969fa5e222998ad93323a49d7112f5ac2fc594a1abeae8888dd27a28c445a351c4f4af27c0578729f947099a4258d1127c25c588c614b23a4f8dd24d530518e654c6a9210c7aa624a52c93abe4f860c9f4bc52c429ba958b682c5215549294726691865857cb124c4e813f57d6521e4cc9392660c32c630ee174a315a14728a2fc8c92123a498b15cc2c44f89b54c32c51a5e2a647458aae11d24caf03b94609524caf12926c514cb16291a1a6289089091d27c408a908da3a5688e96a0d64845f8b10af27d2508912b495490b125e2fcd50a7858a92584aea461aca294711608f13e246579622363588b5044848e92b4f416299a521494ccb98cb2ca978918a489f4cc5697e25629297857a8a15e998931492fd0f434cf)
(br 90
(k 10 19 0x17a9085e8c914649d2f16128425e14c4197a25e438a315f4853d1210ad4f48e8a32924f84e51b48c4f547049c9c8972ac5085719b27c2ee52d4d2f5354cc1272365ea7a5543891915a618dd0a597a6a86184b28e09530c51cbd49468955055855a8e28e4f87b34490851c4b921254c313d15351c3d97a8e817a9291d51c25d2935413951cd12523546183d97abe8908a911b1aa236a39a24cc928bd2529182151b097524950ab92a4a47709549c60d0f24228cc312927c8c8af0bf15313f30d3d07a52c54825d3d13c30d4726612a0caa390a43cbd0a493327cb99570972f4d511b25e236a397303b8e6106578bd2ac25255a8612925c544af48c2a25592913e4bca305789720c2148711b28c2fc57a46999a29a962111256a989588e93d26a4cd114bc2fd470dd0dd214a288eaae10a25e929112523883991b0b596d46c0fcab28a4289d1914f42ad112529a823a4c92928c4fc8711654c274972842aa8e8b69452229a92307f1350ee48d6d55c1059d1454f4948dd13a9081dc42a6a4449195e4a81cd3508b4ac1fc358952bc0fe8d92760cb182b4af4cc6041cc6e856a7a2fd3f07b4ac4fc95a721394bcaf44446c8898607b1694bc9a9394440e63751132652c93a565182661cc22c39aa60f6518c092730d3511a2569789f9bab2899873146578a993f25e8890a2221c460460c8d93327a2756516201b5535b47123a274af24e9a88892211d2144e929085444c94849f03e9112ca558349474a45b421c9d4bc4445152f2523d8274af12f5145091148c51c55821d45162ab8918f62bd5512f13a11b27456856a229a8a127c1162744a87f2bca3887028d0f13955cab13e888254872851d344c50998fa354918ab0ab13e26628e889169585493304f9861ec4187f214a58a985085590a9991617e2ad1108b55c22c55a1e9a8998459334acaf14d28a4cc9e84954b09d6042bd194d48e827caf18648cab845a2262888952374a4a4221e17e1165792924255d1b094aa64bca38a613511ea988623ac9854b062de54c4d497a1e419630ab48c1562a45f8af4d5330bf156444d5344cf)
(k 10 23 0x28c21443c672f49184cc23c99a6a5e81e90a5543e861a3a11d4f4c909f2b49d0274409265e8c3099474518ea1266e8328ad3546889290d04f93f2669e9230a11334f52f274cb0930de04fa6648d0d1424448e9921926e8d51a23f8584cb12a0499aa13a435352ea5e9554cc434ad133544236998730fe28d471a24481aab9821a3992a28cb0a1e4744192524c1ba434928d50869aa3c93d24e4986e92523c12e3749324e46c6b02395a3a97a05f2f426ac0a1a63caa8951752c21862acbd2aab98dd2243f82e95324c24c9f25e1266195a4e43e96114249415a9a97524a5e89f9352aa4488d9ba15a4344e9aa658878508892f42f44999628c3fa2228a354d11351751412b41864a99615a4e93d13928651c95a3a4988e9420ad434bc96160410d1113524a5e8dd3252911d21a5f8aa80ca3992a09e0e68781947317c4f99623c12a498fe868378fa25c4685597e224274d106188d5243f8cb2529285585589b43411eab92e0d147486868947554a0a9208695651d552542ac4fa4a6a829212650465354972f4519621572b4b994914943427ccb09307332c4da6613624c7f12f05fcc355c26d3319623c32c7f2b455d1d49413555d5907f266344b135426c25e56a66a58136ab8a994256cad2662348689290d13a4985248d2ac26a889aa15630ccb43c25e5f916374cf0484653243449795a14d26a1d4d12c4918bf1534944285549e89b1329094916509d514d111b27c1524993324225e39a4a15210f0c946d5313a48c54d3328a4a4ad12f112688b14d41261532a48da4a5685693e2c46890a22ccf05699e4685540713449d4a42753d4745f93325413a0860fc28ac9aee9489f129594459260a90d14a44f48954c54c932ac4942c44e83d9831ad3d4bc11b4a55304313d4bd4310a2b4193116a9a7e55c8794b24e49ab613e06b1024988911625c41a6a4bc37824d352ac5881989f16292a6625e4a45887b133495232f415a4f4c910622c4288d12a27a5584e89a819d330cc8e92610a5889f2f424a948a492927c588ab09fa52688f627a4fc2c5332de1d43f87b32c033a665cd350a932c26a4f8329562523d9924e8ac8ac97a2ca5045197332256c8ca6a58a5e252054aa22a2689624e94928a4bc24c5f84d89e32c258ab0bd11224d530672a612c774cc95a460e2136b781948da424f4554b10b14d4a293a13a3444990a28aae82c49d2640cb086328892743a88b1261ac4d95206532ca292f0d64f44488d0f624249897a4a5699e8689581e48b2ee2c4ad98309b12e0d24a8d62fa4d4b28c92ae444c489ab4e25d3354c1a2a9a860852c4564448c9222908458f64f4430de28c25639852cd105d15a23a4293d06b2752105f03295a688b22b64d46d05f08556c134711a22b68ea1a12122d25021858a661f8aeaee22c5b54b2f413a474ab06d23447521255530951bc9308684849c943232b2a6a15529e4658128a26a86a664ac1b449a4a24226a1ad1b13f49495b1e2d2093254711654cc5683888d933125214a424c56d8131e8e84a81b53317a9091d25688aa628c9f0a99832de6589b08b0a2ab226ac181ac5366ca193e15a1cc4f936998431350e64a45cd0d14314ca286b1ec24e1ac929351ec52c4fb065144353328c56c27e68d5b28ca7862d3527a43464a6614f19299b0609297a3029a8c94ccb985453f56d53099a6a4acb589a9468784ad451914949e8d117ab7821864a3a2a69aa8655a5e11b4d4224ab2665142aea98ab13a4981bc55551266398b393a2349518f494344544498f24a49793312931ea9a1a0952da49a562b617c4d52512a5ea4613a11a1563b8d115326d0d055843564564468e60ec489161352c4a592b0b68ad27aac8428a2998298d64f868868a962424f50d14b27c930772b23449593948ccf314af)))
(br 135
(k 10 24 0x2a4a4a6a09708311655a3a13643819297a3a1345093f2565189098623a2844d4bd276588508bd355291350974ec4bcbd302515192224941564ea6623a23a9293325223a9784084d4812ac25c3069a8c19564a90a2a645854d571dc27ea984c91d44494a5e9093b03ba76284428252a295a0ce8ea22464d10306a6aa24a88b2de1114bd212665152b3144447f05252f15a428b2aae10a6182924d4979651dc26aab99226a22c5490a55a3a1569d823a595352149d97e1a250850a5212f1565484c8a52c621d21027a522ac3389a8c307913c832543f8908952ba242a68a18f24584746a9352764cc0cca922c358c30870f63987f2fd11135116484888c3464cf10d04950d4d45dd2b11917a4e4988a94ec58911242474474c792b1210792664ac90aee326b2890a722425948eb1ea984655369cc518f18f484bb89091d4355b24c2eeb98519631ec0bf74c470e473086bb89b01e64c9354c3f82f46283097e2c5534cc09d152a993924c63c772ce4858304850d54ca28a9a3aeb886b7e0a92324844ed0d24da709f83152117a4e4548c9972a99261f827409c2bac988b63d5324c5a896948252a991124d6b01d45293a2d420cbd16251492a5250d2f13913904653352d3b085544c507326654828a99a5e4a49d12f1ec9088692112f544b112918a24d6b1bc146068953475834a48c93a514528658a89532c50d086a524984e88eb265e812a25e5e8c9274518a897e2c50d1432d488a66058aa64992f2724845aa4a15215b306908a94a44cd5110d2c48913314509d5dc9c92109b2ee4984949a90ac7aa624263d4317528c474a9b0626643490983146d38ba8de26628a8692b09521a51810d8328a4fcd5a422b64cd434bc13a49ad6629560d14d42a660c49a4a44424c24aa591b594a1a6a28a94a4224a44499a560ad2424a53529a2b292a320ad484a902c543274628ad13206f22290929254b983245a8953455315324c252909490ad24c299521321064a8a5926095274a92869a852cd11354845049291b2524ecb992f26a6288d15245a3a28a2a43984d8a93242a5350831ac52419c4993a12f274a92544bc54ab22c42a6ad897a5258d210549621265d4ac9452542a58115348551434cf2bc095126224a99252a51d1410429264ac6aa7628d0d2b208617a17528d0d0a482eaa8b069da1a4a8a509da1a6a8b78974949311d15f25e4e56718354c9f92b09306f11225c2d92a12a3284b96b2c424d254342b44e893514254d530d29094817e9384592752c295294ec649262a6274be9510fe28cb14340de4b9aa24a88a662661452424950d1394a4484770a8a76c784753b5c4b392b10d2b65bcb29392664a4939191574854112b44448425d294fc16c9394b256b589d92725244492939242af9266282960c92faaba86514a9a3a262504ad0b4a3aaa92925e252888a504ea3a5a818cad126445254842420932a46492a8e8b52562048891952419631814a45a5e11665a66136418c31261261412156518655d2b11b4742149589988b4bc2bcb14ec15e4bd412921651532a5812aa2cea89754cc12abaa769483484d90a0c6458771961626048313d0d09328a30cd533cc1)
(br 144
(k 10 27 0x13e26c4a82a6459064e89724613a618549264cc24c4b8b511b48cb106f1862c52709f14b25c2a6a59632bc17d3324e4a50b1572820ca1c4bc9192b45748b96d09fa2e65865a5e4a5a107914624c289191b454424c7548c172b6a221392bc9488589490b5945f085ab6ab92303292956c5aa2205a4448586f2ca4a445d4b06f2c4cb05d0ad8399629491b102274892722ae32c410315b4504593224aa7a6285dd1722215352c9389742c3e8a310b2221f4518fe2360f211611e5794a32d0b06794a979111b41b4172528cb1361cd0b4cc2365296211e42c489260b52e4a285a93d1cca082e50b1f42951b22262826c61a8254c54c498a52bc54d3302da3997724d3344418c4789992711625c5292604a5c89999e11e0c624c52aa632c7f0b1aae4454542c26645817e8588118623c9325e218a30ee266678ea22e58854d1925e28246d592222ae50545314ad022c12caf54c2b8938c630c2bc9316285835a6646cbd4943146187f0a924c588628679720e62e50b2aa14342c8f1532e6a28cc9451bc42d4f0c798a444678c91522f55324cc18948b6a161165b45c8773142ce6295512e2c4950cf2d424cbd50c42d4f05495324d170b11532d437906b789f05a8bd1625cd434bc2b4588c510223c53d0b5ec17aa49312aa9195e14555ca3042c6f192a192329e1fcaf88b2ee54c6793a05e93acb84998a2a64bd5517d2aaa286784998a5c84585a90224c8f10b0205a1314256d097223c9316a3c833caf3254b09315a06f27c524c34a45c82e49f314918958be8588a330d8317d48d3d027473524458630b9047a924e9262b41865945eb2632d3d0a4af6418948bd186c18654a2a9231457a4685a4e18615a2c4852e62bc33c65c9d32c594b905a8894f52913d09b13e2d4cf0571f448cb114522431a9227a2b4594892f427c9198a8da3a1410a53149e9634fc4cc932a2b683983992627e9f89727d334a42c5872f629e63d6f26251429494ac616f24d2b2ae27e4f54b13d46d530c79264a48d81c92b57d1d02955d4cc53d292ae1269e849a925144cd2b0b1a7eafa2219216226654899a525744fd5724c9591b23a3184a42fa928c50c950424d294cd53236bb84992b1bc27c324888a509d27d3314631e27e888a51466284448918c0de9996297815e589063143f8bf12e0a92bc4b84ea364d8505510b114959d271a70af152a987f0bf1bca78774cc35259d7f24e11e3b8694a45152b24c0fe498a524e5ecb191b1962b86589318a18aab862a3609b1265f92f18a998c6918658418972c42c4930ce27a5181cc5184ba7e4aa52618a092b05249b28a31452a4622c4198558c978a9ade14125e2daa4857996398a51492824bca90a92baab8684812ae2dabe90a1511cca494f149214528a912f60d110a99261512a64bc950931365295215e4185497e91a660e63069988b17d19247440aa615710a4d95148c61a36678a9859d6504b9712a669462ae615eb29260caa82282d294a2554952c53c8eaae28259525058d232caa09255142a612e498a795e60d4b1969e8c7a522a251419239aa65ec91839aae958a58cb0c61ccb98c3116978126459511651263c80f257aba25c588a4aea28254a5228252ca9b2e4a86593a2ca5e84f92f09752cab8af1412fa4c4a91655bc15e64941232ae94a0831165295d2a210c4a88caea65c594792140936354b17909a9892f2ae2a4ba9712ba17a55d49162545250b283ca96d99570932948898a9985784a53318c266be8860bf4cc5306f0af294b389d13325c2faca93e4181bcaf0a664cb9b1e15e15e658e61331222a29595717ab482889712b2fc52afa0a2418418f24984b8478c61bc2787317e2bd230af0a52ae4989517a3466599229e494a298693a16868dd)
(k 8 16 0x464d515e28c474ad18648d3d02e97a0de0365193d45c22cbd10a4f92313d146174c34742a64fa964e84ea6609f0a485aa7aa38cb15e8b84a9522f51d11d48cb104289f15e8e9233146e89585886f1928b8a917a4cd2504f84593a26c4acad0c630c4f52347452832d173144ac2a53d26223a9296535423a12aa4a7a5652933c1cc519232ae2fc57851c1bd17057936918cb0af28d512c4274a282b8b145c274730de28cb185449d48c48cc54f451c17e58a469984a84b96228cc305fa622920ee2149b196a086595726656ca492b28e9e8648a38e660c31a3a1622922147f0b614a45caf48c1ccc333d0d)))))))
(br 136
(k 0 0 0x0)
(br 103
(k 0 0 0x0)
(br 145
(k 0 0 0x0)
(br 151
(k 0 0 0x0)
(br 111
(br 106
(br 133
(k 10 25 0x2ec2640e65649513d2b2266b39765587f10696855a964d4408329522f412c20d0d2564d409e8de9694b50ca98bd2ac529162bc08b50c999121cc6687b1062fc6292e0294ab4ac5488317a14a4ba5a61825d2b07f52ca104ec8f93521c4b45d2ec4b8af17e30cb50b49162925a412a458c72a54b05ed312fd5106918acc8d5850c9993518607b52c932fca12641565496a5d45780e6349261d41d42949326451d8b09527a28e5dd0d14720c2f2a48832d417a988b528428486b16548bc84194d2c25090d2b605089abb93d525810a4875284868991e41341dc954742621cca11475a44b91d0f26285f8c31524d42be594999422643992620c578bb0a12d5131575652d0a19591355f4a486f22cac81c956a585514a5f84096a1e44b8c51865d457825cc509730c13123a2a5470954d4ab03926a4c4990c31065285496a5d85aa26055a1a594bb12e315594b4b94844c40611c5912b6214c693d6a41564752d15e4a97918a1262d2a393529a5f424db91136a41945488225abc84c99a1f4a111d0faa488114914248959053d792447955414331c988a48bd0c71525454b4b45248703992690849d330f225a1124b4aaa92438488a9484b50969264ec52d1f2aa4855902a54326609c2ea5a1e4b92ac0952e54914909352cc1821c7359c12d49c95266ac95628610ea595911a418b9a260892a44895514b1132249d2d42a417251d2d254488b5030a5a4982552d12224c5a90612d52c5a89357c25a54839554254939329097610615724c5e87b106a583490e156548b5226314a10ac9510bb4846286b4b4509132bc4c42f490a9657c54c8712d4d489285130c60deaf8379473143a9321724781a4490c21e49308714b24c910898931225092a05f24d551272625249985e84598a2e44c8a12669682f8ea57824c8a849a264d54912d262224a114958424d510a64ccac8af27452c2be4d55344ca895b2aa51c24d2d0fa4ac8a9165084b4932bc7b05791635852c4e89112a1bc8b26613a579062d45645256d23a60ca9896a8647c5c45245ca3a9585f5332568691513349c12d52454c49aa2126ac9329a8b489924e5fca98530c61124984a87625a25a498be1261225e8af20c286969729895608b13a498959272bc2d25596313a21449c2595e2345aa922868f84689305644d23aa3834a62558590a392a174b584c93111aac972085264291472e61063d8930fc1a451c9a9322a8264930f6578b54b4bb2fcd10bd0a109e9212c650ab6264418710a95e4485492b25b42ec6189098a5c84f54922e4489989095286a5a9489691313509d3442251d08945c4897e1cc2a46b0931ec474448b6a2e2e4509062d28a89a92b1524549b0b0812ae23c93517e868558a94f412d52c9593d2245085086218e3583b08a13c3188117215e057a5a4ccbf06b4d445d3b2b25591534466aa22a61424987b1060e24d86d0712a426d0d0868f2284a181acc72fd2d4a41421424ea921723c8bf2a261852d170730af4cc47cc34341f4554810ee2a4930c715b4346509494b266869062ca1d4a595f06b1492b6499562d4419a20af1cc2994f266524618830a925a4994205f294286ad84d2a456caf31431468849942898264c52e52132452cdd)
(k 10 25 0x1292e4ab1a24c4a089f0d11424a429618cc89a22e4af8a68e88f8e64f452c5f93d2cc4a468850cbf4241cd4708759c9ea2e27aa09560c94a5334ac204548b92625046890621254c5b4b31091095251d0ab4c4325351494a4232152504ac8955aca993126a598598599564c8a94d42e8812b251c2ac833445b4c94cc0b345d4b1ec3253d2740b950cad90f16694916232112948a392911f3249981668fa1218e6493a4852b26c45c1431434755f26626a1a28bae65589f13643d2b45413e9a9192523349e89497225410f4f5291474c468a561663d88b4ec454284948d12422329d8b945c7f0d11524ec9490f232498c50908282b59a2558931669a854459cb89614b417a46a961024d54114125a909a237517096952544a089316622e90a521529885f8344bf0d10e4258514b952d172b224c9e9214644d41332ad4b1514b44d50f3444754114b035a962cca1a2e2d69e9591268c8a090f23231c59a523753b21223a4a451d090f62cc3181744b5352e408925a2645a95512d2a54713117e2a56b4744254150c99899a525584f4b94ec1431475248f97e2cc968814245a8dd12d52c99a2e21a2c6968a1849caf97e60c9995645d350a92d487840846a6a49d411350432ad4b24225a0ba156a38e645cc194b2820d25a8b347443d3b3452b2ec16c4b48c91751cc196f08b5ac2a417e45826ca110690a522529e92604297e49a3e136374628b945417e2651908b13e848c90e64e822d1513d314c196f5ec28427a45ca10a11c49d12a2e4ab09511d141484524aaa6a9684d50943c2e4b51212528c9762621f4176315174640a69e9420c928424e9ea32a487104695222e6285d23e454b90a48389522e5291194f462896a625055912a9d89d91927e4340e29493b262324969412a6ac96717e2542551758c4b41356444a473292554558b52f6bb850a2e565210c505b126548bf09d2acc91294244b4bb0bd22e2a25d97227a4a4a095912a9dab61472a4908c51265642a40a9525195642f4bf12d4852912120419c908dd2442a53513b1562322b69093d09d45ca90a9204c90a94c42ce628bba424546e9312325ca6608b4c42e89512d2a4a0854a421ac5f8a119216721c3c8951222645f87d1ba4e847cb390f254949210f225c648dd17e84832447cb94a44c4bf1414846e8950a90b93251d3152b30c4f48c88b0c32624ec8c8999a25d87518a22405c97e2d55b1ba464bb0bb2246485d9861422ec464464bb2826885d9522325c93d04a8991722952d4846485c91930d33099a324843d8af096986458d131430c5789f0bb274598c9425170bb1868a8524c90c91ba90864a764248c95318a498498c947513))
(br 133
(br 100
(br 144
(k 10 22 0x5215a2c85690227d330a615e448bf09f15e0c64cc96a1a11f434650af14b4cc8118e45d250295294cc214318a52644484cd3d24a2851752452c314a490231c548524448fe2846293e0ea3146350c28425cad1cc12ca992d152ad8dd05492d4346e8a10a92bc4483a90221a5f9060e623c868319252bca58770971ac0b65793e06b2bc868970cc17ab0a261021cc23c5044cc97494508578e664c4113652c1cd5113ea98104a9226638564a91123443b8851170ee2642a8912f415e868770ae194a50bd31c2a423cbd1124f8f20f210415a25ca98c613354cb995e52d0d0a997a94857a2e26c5082852531c24a23caf12231cd12fc9306d12223a076528868fa3c8731513445085287d272106188d11421cc4110a2b46645786d1a22042bc528638aa2f85e85f10ac985f85f13e2952d05e94a2085a87907b1060f22197a0c61b48559c2bc5289118eba8488c717e508188268451e48a89f17220c318d10d12d46e8a5102a8912334252ac8218932b28b92b2f6578790e626a4f57556c56d270af1261ccd18a9ab264c0e6498bd5d499a4a0f22bc3455920c3449293d106a88508a918e968929411a224aa592d0bd50c1e46895a15a9e8a893d3356d1ba3a8499250b98e62a20622652d1ba99839ad222ec385e8ad24c610968b692d10a2f4688895fc418e0ab2375332d247c1f1331335dd3d1acab026cc71221b4418ab10224c5f8a92844b4b50f20bf54433879089aae27c869490c25b495a5a3e83982096a1e43689f1522145f95a2924a427c3b95a07d24aa489331c0fa968554340ce1544352d1f4290ad64424c96ac227a434591ac6e8b90949522e45d5170b915445d2d11f1268689693e629860419522d52d13e0be048b561592625a998f203395249824ca51e424c550892445a85d5d415a4f8935442f44f0731025782ac890ba2bc5a8a9093104430569562045e90d15216427cb906616a2f44113413e558968448f21cc9315c4cc10c4a53327c318730811042d49b07d24c7f09715e2f454a261872664e46702e952294498b91e42a41b50d4b41cc26c63252578498a10971dcbd04f0af44c4e45527cc50594acaaa505330aca665bc2ad172fe1dd730a0ab22f4a3aae28e28e61abe56c8994f14f47c6b32c294558b50cb16a1720c528231a1a2acaf2444c8a110d30c3f80fa558ad43457864c6d1044c8a124c5b42b47711f53c970269133141acad1132244185797215e508489961fc2649a83e9421d4970a0ada5642446b23a558104c50412a6568569421e43b9264084982aa409472849713222444caf04891e25c4cada2d4454448a5524285250791414a4ad0a516a2b854c9495e3284cd49282266a792b09752c5aa1a0791fc25d2d196224b908f0752840c645d7722424c6523a1969284b95a2e4ab2f422e4981d50d2442bc9907917f244a481d4730be23cad1125a450956061142558558f24742bcad0fe264bd03a9561fc4496a05596a4489926a2b4b9344d3)
(br 148
(k 8 19 0x95aae4f91715218e4aca19175041e45112b0ba3084e9420912823c8489864d4c3a4e2c29c845c498ee69830ca913c6e81852723e50c8b8a14b4172509812c2b484d495aae574969710d322e488d62ba25a4554912727a869332a60a52a23c92510245448a2e34c544dd0928c51e4869815a49aab22be2e456857d4315f524bd15f43412758cbd21a4ac998ad50447c6b15f1ec2ba4349306b58d6905050d27a499062820c6969522a650c56856a5a5042d8a0a662a24f4af8d6558284c08ad9494b4a91266197e102544ad85795f34c54cab0a14d42b5432660a126c69906374cd)
(br 156
(k 9 22 0x698a89062e64cce088b9a6308b9ad25fcab2c61dc45c9b0ab24a1524d8ad17d2c24f9261526381521849d4752511215226cc52aa18ab2ac205ea4a435532da59496a820c55f57109f5442a6928b931c43421ab0941117684aea4a5c447c11e40832d412a4698409228b8319170fc4c98a2ba5b55112517254499a2aac89d8d31061565e8771252bc2f45787d18a2965491524cd10579a614b1a269844a861ccab0fe15647845452a2e2f4830c5152618be3c81364b5171172bc26c5118332c4c8a5a7624a618bd1e44f14212514b2c2a8a2e22e959650da1525449f1332565246b1712ca24cc714b17434c4e9424353d06313a31c286344928378a91222993a1523588f0454af3448306b18c50cad14a5587b04795e3144c84e9421f43188d0ab115284b1855a4a639260a4a4a3097112224c638488be05f2ac3e8b911a68a1a0468d60d24e84b9425495130c1ac2943c8ad1122fa368928d615e2ac710a531c9309315e25c5c8f61261545c8690f619c4b9420be494a9892a3a24ab18b920cbd2fc11e6385795312e1422f430ca517e639260a914222430ca517a6384095eb085089f08b8de18e5f8bd16f25c9327427cb90b92c224c25c9d32c0af24d171a231c5a8e609d11e5e8d117e3d827c4cca5a2e10225d53057902689262e4831170d12e22f52b18623ca59a6898494868d318e156418d62b42b45847715e12286838ad221a8f93617a5c8a889b2c24488b8a918e50847cab15ccd)
(k 10 23 0xc72d4898af1ac4cc968f22262789a89a95624a998b190650c8992b2fc52c2ad3511a4ec52c9314b4942acb547434c92a2a14b45c4b50d16a2ac294548dd2e230854d2b1565081953b10a4b45088931c1425492221a156498b1ae29684b9a6a5951058c412da96a5657452d5710d53c5441171053d3322f468a5a9d91515d4742ce8e94f4d44f42ce4f49aa5a32c57a1a4ad331ac2a41ac0d661953296c39af0658d61dc5090615e69a7a2f44f0c72762ce49c17a3455352d2512545c4ed5d2e22768a9330d10c51a2548bd2e29684995915712d2caa596d49499a1a4ac31c314a92e257418aac92b4344f88b88b90d2a43189f18e3496d11721a48a7a3c80a5494c70bd4349309e18e4345926611e548638a918c434d10a39264cc958a91ac17aa98f6112122528a920c068b3e4f44d95945c638939336449301650d322498a99a2298688c72ce4ac998d62a49d0bd1421269284983c88952c478990d217a488a109d2bc2d9a222e998998c743449486952558868a130cbf0cb2c213e0ee6585f9264e8d10b895b2c64ec27d171715944492655c49d67256638959172bc266b39272ae4788b8e613524c7b1170dd30c83031c4fa965a4932566dc26a27c6592612639a4e0e64ec27d4b27a564a1aae0932f48b92b58d530969332bc4b8c32ae52cd344d4108a94215e2d45490d0fea0815230a822442824896a2c231d5105489298e499511a613a0fabf96913554445cd31514748f89a869afe96892a7a5584f85dc6117f34c4d56927a4ecab18e5aa96092a664f49d96313610a49a96102b384d499a96ac8104969751a445c126a5a4aac85512b60424d1d5042ac4091d544ad0912bc6b12d09e83e8c74d4ab0a596a4d89e896a6a474aa95211a0d352cb518e3743ea4a2da266a591d14b34cad15e18e2a831c57a4aac8a0a2a358a50cc2844485a8af35e358cb3365cc4f4d313c18446849d3d12527a969695840a9ab24fa2e27a638a917a27a4544105f4342ac3892b22e2f486a4aa0834c6e830a5a5a5611442748a8aba3a594b08dd147434811251274348f8bd0b91ba9592218e2945589f5442acd10969560b515a8689695649ca89254cc49c9291d156a9820c9686892d4cc569564e88684f9522824cc2ce92aea5442652d0992d28b95621807e969063d854ac623aa189e855a4a69a9624e4cc17a9288e952224495632a2a582f52514a5452d0558fa4353d0aa15613aac87d159434b285594a224a8892a7aba843559454931e42f427449c4197a17a31830a8617a594932ac11249851d250934d4429a2a985e9720af15526a5591f24a294910b215358d4109e18d0d16130c1a24e88307f434a912d1752a250c9692619c5948692e28624c9d0a558c47812d2ad4b2c6498d66384984998e3d8558928a1053294c70549424e83b08a152278c88b218e868638a518c469365f84f4890d127413e4e8af0c62a413eb08971accb05c97a2d4698d115e06b32c811ec2be4b91720c5f82e41ac7d0e22849f12e1dcc30266419864e8d317e1ec5704c89d2a65789f1cc2ae3598e09e31c8b89717a09695a6389f27a584418bd15e358891521cc3d91e0cb2745e89d93e0e68b8568a917a2248a9020812bc358c317e4784f8992ca4ec284bd0992243998e49a26a48cd))))
(br 104
(k 10 22 0x8f1351120a65085d176458b51260914e4125410f2624be90d18907f51d532d204190e5a84e4b544c498899425d896851d392e60be4185f44b2c254d43021d1d4e49314944cbf22c55444cb786d264308890b226a5c810c872265a8928f208b2fca14c49d15a0a3a1a54c898aa93123a244a084cd0d45c93172274bf023d53172274bf20caf03b87b2548989329621c4688b1322724c4669422b459c25454d471475844c88d14728454d332fc0f6508ad07724d4b23c4c4262b491212a2264388d2a626a061125472fc296a7926a485b43cad22c89a88b2ce4c845c524a9b5a24a51d5f11e11e9aa960be97e8b98f60c9581fd2b29689a724e895852c9aa725a49d1392ec2fcb53065d4b3822c932b466a1a1692a6a38a995a2d44345d0962725e44ca6a90808317446841a925f87b2744092112a16513aa38810fe4d49903915e478ad2e4d31911224997a1522e8670ea54449c51d4347451c4a8a399a5a854c751bc2924cc9c92a408988a3a9a4c8264275392fc1accd2a24c44e583133525350bd13351c408c3a6a4749d8990b65456712511f4d428e3a95e2428eab231a0a397a9088d049afa8e92525649c264a4ab25f93b57c5442a29982fc9354c266928ea1594cd172869a850a4204e926a98b906f31c45d0d2640672649347c4d49893b13954ca1849557524272aba3e1063d8a9b068e8d68a98930f2584bea925a45244d49310650c99892849a3a47c99a722728bb5608bafa22e9a95f4e58712513aa3824abe893274a18a184943c926a988322c0fc92a8e1169a8b94c45f422d3124e474869612f22e5752f54b0bb8274a492a24caa895a6a2b51d1352642728eaca19f51c90a9a11d2e4b4a62a18a58991514ec939312425b449c264b9090847ace4a8548b91325f9760ba1a4b547426a5b4cc92a23aba84aaaa595595cc22c4682fcbb15e3189316a3861cd1720c23471535256998b482d29596727221a8e13122c9284592a4989088d12a3181748b22e418a184ea729a8a39351729997a9682044388d07511a49559135095564959325d8968a592d45cb506b242c0821c254992eca98b396a9884088d0ada3e454958ea6685c8cd5b42345a8ad1320c60ec9592a28e8f81a4b51ac4e9530691d44e44c9268e8909692da5c45c8b88891211e4931212721c89c8b694b266bb8ba2b65b445549256cf82968e926c888105dd214e45dd494d454d830691724757511514726a90925256b388a8790512244943904aaee0fcb692551c4cca597524c1ad3517298825539334bd34c22412a2649dad225a4ec8d24e5d82349392a4984752d276358408f248454d6d272be967342126a498f14951c1249c9022721263c94758452493a6a102348a582e90d59c90893272b4867c9309111623aba8650915945aa9610e409125e85e889102284548990891323a84a8d6274634b5044ac23c95e03e24a45c8d13349d5914927654c969271bc4841d41cc692a611722a4b54327649c54d210763263586f24c951212844849892525a07c469272760ccc1953142a598e1254b41e42489124c1556512d1514753509d1d42742748e8ea5789894224e26aa181f04492a2842749354c0ba268692349909304995e4484e4b69264c4938f2262c781e5310d252d7d26a5e97ea095613a2e4a98448458b91222a463a96116298418d62b23187317d15e4ec2a475010c791d4bd2d42664a8af0bd2be2a4830e631cac93a0d213a18e8e8ba17a3585ca6628e52c8d1321734746f0730831ad352b29695624c9f)
(k 10 27 0x6382fcc308691730c5fa826289e9562666681752d2d257c41850855a82262af97e10630c22c87294174cd10224cbd0b28bf2da47c65854a5a94896a1a08b23aa39392be0652249c8a49254b4af9560c24d493177174106286449162fc1952d15a3154b135156a0820c5f8892ac868af0ab4b4a08c529421a2ac52cc726a2fca98af4c432d4122653c9715529624c51ca987b13509c54c930ba698cca8212a524928a4aa6272aa8ce1a4a495522a1e4548890ea988116989265f822d4b49c52d412ac2241525244aaee224c59569686995325a1863494117926249452d3914b49ca49412aca50418890d296826254a5a2eec39565056f1490a4a2650cb4b3e19c5c461d8924c0f25284e4a50ce1d57d0d25f896a6a0988f219c9313e4d4aa8b4a5a558c0849c92b3e574a51876e434867504c709aa5a294af94114149d2928408aa724d4b48524a55943a8b4a52698a92842664ac1961e94a4c4d3224284494a492966469a825d4578912042725f8a38499470c51871351265f8d315496b02aa9490d20d34d44089698e9882ca9693531c40883294314bb96925a94942434992f44a4554434bb020cbb2a42aca526a968509960e22525098626a488619320558ae44ca913e0e2284c30712658715e11e6997a5a84d48b01348110e4b8bf34c4f8af017a3ab0e2bca92accd1ba90850c9f12e09992a9888d06114289852a722e24a52111301c84b26227cb58fe09e4189728446889050c4b1063f88729226a12c44a5a0965844893a5ac18c25812c298a190e3f88304b26a4ea9609d310a38259150e531272af97e2862fd2922c25644c17c3b88719107e3d857c4383f14c1dc831531ec7f4c421c630afa62408645312241449106112a33440898942b48baae2096256528209531424e88914b5256125c5a412e5099a9481320ba9692e12e3d84c90621c7f22e22d2109d15a2240e48a84181748312c14c57274534890892b41e45083122a4a4a54c42969a92213a1354354b149224949612b612552d5318429408e29647496aca0d28684191252850ae219f23a529690b3aca50a8e2924c9291fd2109d12113a5288b92b2525089107f29651c6104e2e22e8528662422681fc8998124a5097104d484b082849d6148e8834d444a725f84a4988f65a412c9d2bcd32f428e54c18c96a425a44849695e12248445d134e4485290262959a654ca192e4a428e69a42458b08529a64a434d2132c22c25d2d04ba5a90890a9622612e2588f31c22c9f284bd16a628bb0a113d4e422c50a421325656908b90e94847425c8997a34d3127a12aac9290d345c132a394313e34c5086f4852d0a123a4a4549170b097e25a12d10a9597e9889112b10eaf857cbf25a2e84acbf1e4086438791064a9130be97e0f2968a129a4d4295291311254b4870a12554914926251c898968a497e51d611229c97a5449d1570994849696a14a0d20864c8a521a69976374c3052c0622964b469afacf84d0a5475310d3204bd1224493527a564a882ce4b46e9512b2439124f529034c5dc528a5b421310e434c3c93129434c5d5f59f0a54a4bd16a5441a494a3a449710bd204ac935132908cd2acb9)))
(br 100
(br 139
(k 10 25 0x1151153449e93911d4a4a08b691f54c8914911d28c4f54113e10e4d86b0d113e3984ed3d54c22ab68dd5cc9d16d04d1ba4a49d22a99828ca12c6564a892905693321aad8bf24c284ab2a62e60d68a9334ec13d13359dab23e5585453356450d9b1332e6c58c0af613326d6309b0ba8fa2b4ab02f88e51835b060874cd670ab66c28d734ec21a5597e13b4cc9491f2e6a993a0a11562922829d9094f428d292661362ad1f1755cc43458ca12fc1569eace4ea5614308fa86ad88f92d4cc5b2a60b6b9828c4711e59c43a5626615295896ab65f84b4b18969469597b2a6af98a618b0835828533025a925cc5e93e4ed4b0ad2662fd2b2742fc5b0811263a8408c613a3984f93317e16cc315313a1320852749f0c613e368b79525184f9861262bc810a32e4c509f0bf18a204b98474cc2a262a7a24c3145b22412656d333365ec51906898a985490d0a9aaa494810eaa59290a92529e8c32e60a34a4244bd0da27c42955081296141146438792ac058830ab1bc07519d750f24b45295203597a558870ab2048524d3305048697a2e494a662663ba2a11d28c225150a59468f93d2129591316d2324f44991d20c28c873462824184395a49820d975ad331331462d49b0611024fa962ce618a08999391611495053d52c8e92954c24c4f8a361c26630c5095b20c23a568a128c5783e13d27c4d8934ec2324f53308354c4733602e55352c509462bc4d8734ac2825185443a9771262849d9460a124c2e49f2f64ed4b4cd730508a31720581f1862964f89d9534f45799b30e89884827c54a8224450448a262844d5514f42969ea8eaf82eea991f52c8a85045097359c5dd4b2aa1943e8504811421b4ad1610ea86851977464152a084f9222853d0810fa4a4548735653304089f28c15c734acab2741dc2244f8a382155f1211b454c7715c8f90e2a4a327614a28c9b15e09d10d0d427419946a58275412aaa99870a157c908a88332043792924c12913a3c8a324c4312114618311cbd90e24c2d98614614621a4397b2de1dca9abe0b6b393b0de5ac4ad731263188c8a585097a4e9211211614648117743494826c7904daa64a45ca4206552c9310d172518544a097525aa590e14661b5e9984e854c8c90215e164b92de48431aa20de998a917a8998a6585689311a256578434c510a2644483793a20c3f8a10cb06910a5a85b1321aca3115048a1a518c618a0c24e8652421c454c9495d28c870cb12b09e996a98335bc8f96b09d23ea587f0965c8194a894b28cb59211361cc931dc18a47c8a8ee6182445713a13ab09151611a4619561290a324caf0af3145846acaa9594cc2aa9992159c2a662af6266b584e9674ac24c62a9644ccb0af0ab0b60ae24c5786f32c2bcc524299865aa2b981429a97d2724346193a0892d52910aa48524ab0cd4ac2924ac9b2841425593f2862e57312b266b5a2a05b0c624ca313630c1e4ab062aa60692ad77186908908b5296266558d621a4252b0959722ac5686b0ea2bccd47c8110d09291921a1ac9d09d47c4cc7952c8a92912510d52d75050a66b592109d50c0ad1ac928a51421754b1251e44348c95924a4e8aca8e2a69484cc9d59c4cc4cc8745424a4983ca2a909563344845c86b2bc898578872969597a24228c27428c4392524c35651a2a558558a0821c2b956bb8831495653309358c579131ac21a4991f17a6282ac90a3e1428a8c55ec2bc54cab22ab582ad3322a47c44caf4acd134c09ca9663863a760c5204c316c3986193a54c5dca0a5217a1525f82b88913e4eca30c72b4464c31ac1266389f0c717e51849ad626661863a762585684683b95a27c4085693a13a6284f9525188332cd9)
(k 10 25 0x13e1229589691905299630d2531427d4913f15299852ccb266868658ea1523f810289a7e4348911321a30d15095851a264e8ab31c1b44eca917a15a0a53349b1064f82a44e9464989dad614a3d8bf09d93e09d27c50d652ac9990914d2762daaf933212a9854cab26c4685193d112484848c55046e81125e93b2a2558a32122350f2c6958276c187310654c0791bc54a7654487ac6ac8a9a562de4b40c546487565330a0a561cc2a49d90d58d3d0910a22e55f10625c9f12b2045596f2b64d49727e504b196f2b647c9385a52b2bea388321e2ad0d25a56454854c9f4cc54c55926093abe4f88a89d126204ab21e9d9460b4aa651c315094ac54c9325a909960ab2be498a383152109328c668870c551c3daa6408558b5a1a9582d2a985a42847b54d2124c3596728612e9582b2b3a860ea21e4847915921d530d6242959561566697a15a3b9a608713b4d4ac93a1ac5185187913b34e8f98e18c126638911b44ec2b53d1dc6984649f93a998a79591461592a49320411e5089291f0d6548cb4ac24a9597e043996958bf05199699a1a05b0c724c659461e45fa2a28227a12e519331064988708715925a998a4a7a65899aa6146a180b64994613c3588745415d2b1424f8ab85290d09b2b49314132c5a87b1564ad2105b2be54c5484f8b0a761ec4d8d30a14aca3047c914ac50a7a1961229d8d35644ac1d4a12fc21c8f95330e50c5645b1a6196959022d234c23eb6a562be65941026a8617ca92662b632d2d1ba90821c5190f4ac96825a4da4221e484cb17e9989592147d0d3142ee077244c52b22b29f84eada5187d0a321c27e275251462342444eca3314a91251e42be5194a6c9869485f9432a2151524c186b52c669090ad1722748fa5218c39850d1f256504c311924a498a58a325613f28c54c28c9d4ad2932c54c2f452c5185d2ac6186b2563351f34c8985680b3abea189088528cab0d11ec4a49f2d62869da5626c418932242e5130cb09f0c730c699132b42acbd1491a6276899a218627c689724ea2a09d4ac8f88f9a613e8a8fe061152544a31021ac2f6958a3895b062a4a312b1e44ed9117e564c31a625627ea99151725bd1309596525a5845c98609b1524084d8a930ccb040aa652d1312b12932c4ad53061a56555511260872e54b0cb1868993e9089d94304e8d309d24ccb17e1263caa62ca8997a17d13b256a993a34c47849a8e6898a1520932b4408c5153494510c51042047106298651d6f125292205290c209310e52d252322f45f8185292b5413651d))
(br 97
(k 9 20 0x24a4845151312a28eac8912560a14645482852b2325f8b511934c54d2117313946434d212b24b4849724c85cc8f91628c4d8930509721e52d2b22a42d8bf28252856c5c95317ec08a1aca1264845ca663029591912d47c65a523152951c949a647c2b244cb94b4aa84a4b95243585f8ea17ea085f8814545d89311f2b612a56c8f95928e15b285290bb94262a864b434ca0a6608faee5095b2665ca420ab0934cc4ccbb56421c24d334ec0794ec418ab564698d62c22e46396d4842742a4ab2fc2c22e5331260b69d95f0c54fd134640bf142958959a6465411264fc9c92d0bf1a6126564c525a94822cbf0bf4ad1f14154c4642052b25a89a125e84a4a0ab617a2fc1e5294644c8a50a4857c52b369283aa524f49da822fc4c94227e44cac95312a2529e93b08ca769991f234d90a90274bf12aa19531764ec2650947c12525ab08792e454895976484484849264ed2909d92b17e98a2a11724227c5ea12254bf93b08121e256464a994328c47cbf12a5642fd212a4264a8a2627613f59d1909fa328985e9a60bd22d530a39514b52b052a5a54d2121e5c98a18a2262fd312a229412e8986f20457d5913b2324949491f29e06b44d312ce2d626cbf43c2742748c89914a32a8213a28a2e8bf132294a302fd192d2504878992aaa88aaae2469b28e86289593d2b24cc3aa5218a8c865926454dd09691326617e12696a525542125e9a62d4435412768b91d0654c417a17a50cbb0bd4544ca2e474848b948535)
(k 10 22 0xab08904ed5f58c4190932c5c9334a42acd322a44c2ac505291328c81212624a42fcb92aaa185f8b35ac8913503aa868f8bb282689561765d4948a91729d89314752c4f84ecb92421729594706b2a4cb11f20c28247ca58a5a122e4ab0fe314172484ab32d53098a320c559416554d4b15a2bc22d4314b116558498a4a868fa8e1490f254cb59569589c84ea928a9a207f12b274315530659161e54b14b1ed4723e5c9a62322b2454d11762a5130a28928bc92922cbf1524988314a17e6384b8c743c4a4b314b51c52c9f3642ccbb2ed4919a998931492fcb49590bf2662d46695925a2965da721494b5091522665c8296b09126445d9410a991d47d2d17652ca98598a597654d4152ca0999356335394cc56d0934417ca922a16147c599725584485597e4cc4189316a4b4266a09769485d4bb2961769689917e2e42b69687917e5cca5942908558176999561662acb51414ac50459a5a688a94ec09d2342349332a1dc4187f0832841263b89681990e468a12ec26490afe10a5143f9729984388309f9562e494966a18c546424c194232469662bc5f8b53441944e9420d14b4ba8af0d10d12845a93a5d8284bb23c2ed210578579768c9521212fc5d95915212609f24c458961ec5f879464c514117e4b5090284d10b2a12a49592ec5f89690931408f2fc934855b172898425531722749997701668fa965093b22651c24cc50ab4cd2d0c557caa850850a12a08284a0a669488f8ac8f2296314b908f972908969414242cc9093318a4a4a119a0f22ec1425c9333149fa268c84383c8832264a4669524b427489972468598bb2d4cb06914322a47ca39532522b8898f60a591324a5092927e0ab1764a4a14cc5705d94232c578ab1a451c629291ec8ea3217e4b42caa58a593a32c57a3e2ac204205292241125fb022b25dc594a991328644a4225625617eb0a52484b9a2a13a4a4429212264951911f0bf52c968872521968c844a2a1fd3311657d3925a5acb192b28644c52d5914b464999290fe62972049a664340ee998ab274594909768c890a521634654714945495a8215a2a6868b926a1452542ad4b2265d8a38930f22544c8af28224413465947142948b93144ac684464be94d2b2254c491d4e54b0a117d4ad910a14b42e52114516150d2947d0914b04492a264871432ac52d2b2420558bf2348708d1212ec0ce469565ac93046a724848c941594ab09202f8eea093a2328688a2e415649aa60872ac6904083f93a5645c8892d621d131561129083597e334574cc24228492aca02ca4aa58af22650c52cbb2564e88c90206b24c508439762bd333142ac24d2117b564668770fe13a2920929289524c13a3b83f0ce5994700b03614c358fea581bc1ac2b1650eca98531664e92b2fc11a3384a9265d88493912551c52d5913960cba85c97e4d4908f68f8558b9a6624c5c9450b3976b18b1a561ec27449a3a8a9a26983c85045051922c1264595a2a409d1ad6b14156c8312915220c5b16b0ae5997e4ec6387b0345250934748f89126616c4a8a09162a4474ad2fc3d85f8ca93a5985f9332354b07127cd945cbd)))))
(k 0 0 0x0))))))))))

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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1.H2 := by
  intro c p hlo hhi w0 w1 w2 w3 w4 hr hb hs h3 h16
  have h1 : 108 ≤ p := hlo
  have h2 : p ≤ 108 := hhi
  have hc : p = 107 + 1 := by omega
  subst hc
  exact one_case (by decide) closed107 (fact_or (redAt hr) (redAt w4)) (fact_or (fact_or (fact_or (fact_or (blueAt hb) (blueAt w0)) (blueAt w1)) (blueAt w2)) (blueAt w3)) hs h3 h16

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1.H2 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2.result
