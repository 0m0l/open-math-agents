import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H1_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R2.H4.R1.H4.R1.H1.R1.H4.R1.H2`: the innermost unequal reflection pair
is p = 106, the pairs inside p are folded, and 5 more cell(s) are fixed.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
The reflection step (`foldM`) reverses every lane.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H1_R1_H4_R1_H2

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
theorem closed105 : ClosedState 106 238 ((Nat.lor (Nat.shiftLeft 1 105) (Nat.shiftLeft 1 133)), (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 132) (Nat.shiftLeft 1 107)) (Nat.shiftLeft 1 117)) (Nat.shiftLeft 1 115)) (Nat.shiftLeft 1 113))) :=
(br 114
(k 1 0 0x0)
(br 99
(k 1 0 0x0)
(br 108
(k 8 33 0xc326e9494f17d0ae84794d0dc4ea4e1cc9484789a94d2525bc4ea3e23eb185251f252b39552322de9594b15d4ec0ba688891720e60ec458b7a762e4445450892e69885fc3e8da4c45f5731329391e32c5743f97d3065149493532e18620d732a656d1f4dcb708fa6e49c262478732324ac9f19c32c9d95330a56c5c90e5292f4945689582222229a91e32d4d27e304b729e0c34dd3b28a1f42841424953b18649c26a9392b2760a695d5a4ad8a1186929494dca291e4fcb70d64bca5172314b503588324e53c18a98a6a528ad0c530c5c8b545c2dd1514d15214f5340d13153724e98898a2e2c45d853c8f454a50fe22a4393b0931565c85a44c4a6ae65acb1868ade4a4a994a0fa5c82b6479532945c8772748a88d2762b4b743c2be0b925e32c10c8f495731254ac8c94a2b4973a4678bf23a4346d8dd)
(br 89
(br 135
(k 1 0 0x0)
(br 141
(k 1 0 0x0)
(br 85
(k 1 0 0x0)
(br 138
(k 1 0 0x0)
(br 112
(br 144
(br 146
(br 134
(k 6 18 0x29da92e656c555571731bcaf05e4ac298ad0af25c58a5e2765f8770a58234af23c58912176c2851a5611e5f8478c92f45cc710bd30429ccb0578a52242bca92d6324ad49c2b4cf)
(br 92
(k 4 10 0x45ccf11e59c444a70af49c5cd1f12e15e5e8dd)
(br 110
(k 1 0 0x0)
(br 143
(k 7 14 0x14a19627a32c651593345e8c9065305450398c497a295454442941cc32585515a71730c293919545192cc86585a8e6be8ab855d4526229a4f4a72d44b85297a4781749e9111cc45d3b26217633c668c913e254938548a50bcafa3798905d046ac859ca5334888e606627c8f0a508f1bc989111125fa8a0e60cd1bc564668e6a2911664ad)
(k 8 21 0x1450ad57c4386f0fe8b88f12e22e978538af82b55f12a478a4971224df8c6b0e2e69792b49c52c23d2f2b6ab8dc89ca968b9532bc294bf07702bc96b5ea58952b45892f22223ccf0bf0cf97e29c6585fb4e9383d8cb15345daf0a704b14a1bcbf59c4eccf1af18749c33c57b3e33eb38e62aa0b2224bcb0e0b449d6717368c2bc668de5ec2b45ad5517aa5a5e31abf8cf8bf16b4bc8f1310295491962245e89f1310de53a4e15ab385eb3e5ec49d8709ea928b9530af14e1fc44a7633c49d4b5155f01bca713912f1bcaa94d2bc2bc43296a28b12fe0b20dea28b12225f4cf55c65)))))
(br 110
(k 1 0 0x0)
(br 134
(k 8 15 0x2244ea9a05a1020c252a961bc9685741852b2945d893b42478b28a30d107523d273246344399611e4b8254a519656c6482e2aaab22b664a4e11e4b95a1a2224a484886894a4389715b2b495a229785dc4790e4ac4a8bb0bb4fc2ed270a509706f2bc952b41bc5687f0ee444a3127304bf01943895e2245181223244a9122ec3295ea5851a569784a9620ca6094e1b913aab8574a51523341a42ba52a221024a91e12a1dcad5dc0eebba9a0d4a9a56a9e2c4cf)
(br 142
(k 6 14 0x4c456856856a4e3445c9311325785b54f15a4c4694e416427c5383445ca4e579932a6b59570cd1bccb057ad62e54d07f14e6482528b95a67911)
(k 8 22 0x57a228f89f8ad2fcab82189487347c5888f10e65813e65a52938888b506595545c678bba22a98658ab94a56460a3e4bc0ad47d5505782b57752d550c15252f13d4fc47c5549993b4bc9f93d292c6a529681968b8bf22455c0812649ea3e2b225e949115545555b2b495860a929685e9572568c8449655342ee96a621964a93951429c578a915a3045554d0af4445952d09ea2e27aab94d0ab99632455cbf8c92b51f11f445530448a94f42bd1714e9392f1892722620bb45c4e45ecbb47ccb1195343d82b8cb4bcaf04a845c939126594d27228c3d8a90892744b95e324ad01fc812b4ac8891315348c97e1964645f8564bf47cc108719228c32c528e65385fa22a284b4aa82049111f2545b42455b12a3983b93aa288c93954c09525e5789ca761dd4525a8b95a6799a0cf12f2bcb512f2ecb9)))))
(br 147
(br 134
(br 106
(k 4 7 0x15255c9988f0a94ac568c1)
(br 101
(k 7 18 0xea2f93f04894a0ea25c1cc8d1744a84b99a28c1ec5702499a29425c1dc490da2445d12a28c9d2bc2784e91e18c4389683a92d07927460ac24f83a83b8cd1a2aa9ba0f225252468aaa14a28c60a2e55c9996213e1132344f8ee19a5283293a254514a883195214a3c8c10793342bc9d0972553d0b10af1dc5289505ca7)
(k 8 18 0x1460a33245ca8a17e29c051b12aa94a578dd1622e52d12d25256856cad0f621c21c5189a5484088f14527c4b4ad1615ac648d20914a45c9312922042529694a324274610c91e4bd0294ad0a7324af0d22f4cd0c90af17e5689494a5082fca914e25411a548bf13e568588e21e4514cd0bf11e1e45889f1ec1b456b1a15e2fc1a4ad91e684648dd24457d3315d1123741b4245494b4224589520ee374579852b64c47912d2c2538ac82b46112a2449599214e548bf334a3494294588ac9292b44e9492d215d2752f5342445c54514509293e2c51709d29c3345f8a7192b28d211751458825d17494bd09f254c1)))
(k 7 20 0x3295e27c5c88f17e15e1964e4d10bd684810de5f4a38a70689022c45e8b514b16221cd511f51c1aa5a97ea485789e84797e9286694e17a27a8f8b10752fcd54ac28c4f8b50cd1625544f8d11722544f4bd32c2aa53ccb2ee5684a85a93e608344a315a3782723a9025f85c8b505e89f1d593495170a722e648db4749f931))
(br 142
(k 7 16 0x145584ab8bf15e194aa8b529a19614e6683a9622fc5a8609135346da3e9691124a13226e15e6491125a65cbb8672b452d1f22e678d508f85185195e21c478a72d446425d132b6574a988719a51c44d375952d0b09532de9697e04e96a4944a94511e569491323248899e35539)
(br 153
(k 8 20 0xb78ad2c24a4668c14bca28969964e433d250cf53ca3832ccf99a2d451c92942524d54649b8dd0bd12928a9685fd2f0bd12f334972ce19a3ba7e17a2d49f13d55c334a701c4a299a524948b94fccf0cf4942ba439aa10e4bcaf93f13e4b44fc5f89f276a28b913a29d4713d28a19e92856a5a25c4f8bd4dc51c5fc9f07f1dcbb83fa6e0754944e8a3aca3045692e33cdd4442aaab8518c11aa2b4354634ad4fc5d82f4c127c9726e32c0ea515111dc19a6a90e2ee5382d225c812ae2fe146b4b1e0debb8c915d29655c1c4cd0ba28c54a225352f0cb57c28c670bf1ec25c3b95a15aa792526e5784fc9b89b95a8886724a2229788714e152554d533d0d)
(br 134
(k 8 21 0xeec297f4dc2bc14c1962445a454a22ab89719a578614af2b641aaa066aae2968895e5d8ac8972fe5684393e15917130aa595e09d4a49f0c995ebf8448bb29c58a6e9780659524684e8554872443685d8825282948f2f44dcab95a08910e2499a57a5ebb810e2445d85e89d0872ec8f0aa92e658ab946578c88972b42bc9f4bd3f05dd3715c4f89b82b49d15297836a2636c2b4cd44417467052a22438a733c5542bc448bb0a62b256a5e4ac4f847858a6e5245399e9285149b93b2b42b4a48bf88995a5453b1254dd6f051b26959531551552b44dd7752c44c4eca317615ac996b4fc5541529295a1ed570910af13f2aeaa858ae215e56a320a35bc4644927c2b4aaa5215e2aeaa8a51625bcbf84692e548b932d170910a90975142e8a294e595173042b44eca994b25627644cad0c115a2ed3f45c3387704ba5e294aa95316d4fd970a921c21c9781d57725d1112f33cbf)
(br 136
(k 8 21 0x7f15525c4fc871712aa2aa2f49292e15b4fc5caae5785d939344554db17713d55d532562560ca27e3347524a4b97f2fc224948d119c4ec2fc2e29e9390bf554751965153f15e56c958ee13a3749f13b0992522b456cbf07525c27d451122e42649d4fca58d12a64ad6715315313d15954c5cae22aab3b260a54fc5cb022526d85799a52c5d8a91535fc449390248ca32c9e9a24ad370ab8cd0dd36d3729659c4395d04796a2241f4a913e0f64e8a51ba0dd28a4086ea622a49904d07617b16a9ba2655c2744899a19a238669ba26e6d82697e56a7e10e5152f0ce67866821cdd13ea985f8c22ec4489d28a4bca58bd1a24ac5c93751c55423ca297125e59c3395d33c928db2a651ca7)
(k 8 22 0x1b4ad47c0752b4a3a5e2ea6589785691e48824443a2e2ae97a4a12512255c5195a45c244cb0812844ca8a14608f5843a8494910eaa995a3e817aa2a2e1628f98215e5c8568c98cf494a692f0b14e414e578c22e4a54640e6929521452b45191a04e4752aa32c2de8ba5e17d1d53f28e568588ad2ea8f865a8a1572bca54645393a15e2968b845d2f13e568a715325e304bf19e23214d465452ca2953f2724dd2909c865a3e17a4e85794613a67a3230427a2c4488cf46525054d1f11f4fca687b464518c119e5645492f51433d3717e204cd1ba0b91172b4b391f2ee55c43844cad33c53844ccf17e9288b853a725186889d09d0ad33c5fa2e22eb385d90e29ca38478689392bcb94bd190bf304b5)))))))
(k 1 0 0x0))))))
(br 116
(br 138
(br 139
(br 101
(br 79
(k 7 15 0x334908be9594c49d02d62e8a54c450a9e13ab094947409d21cb4813a9eae6cf87d47427e4e94f2bc2a223a9c94d1734f49f93a66aa63844bd6f0b10ae8668b6a79552a69891d16b4fc4fd4925648470a521214f4a69352920aca624e9613025245ad6931aa78b9b264fc275532569390d)
(br 84
(k 7 15 0x25a625f94f12623a5585f4952b228e2dc2e89914f2949d10f0b126a9895626213a95a3a15d21e5356923a634275215ccaf0770af0ea234ab0890992bc7310f24c2ac970772fccd127131156b98cd23a3e83782d22593a5f8771260d6234b70971442a25b8ea16e2ac49a1e2bcb909f972868e1)
(k 8 20 0x95858a5e4fc9982425b8908a62fc264970b7674b92e218a13a989512e65a49095613362c4382657126aa789491d26a1f44684c89d224af03ab0e3329484cae224cbf33427a0a3ad217d53d0f27e4ccaf04495d0c4468412dd310af13d48461274c91c20af10e2dc26609caf0fa384b0ae24fc4745faf61335c59d0e111d1c2b894f2528783e8d20b643cab2742fc9314e5890d1dc0b52dc4f12767c62c538ab09899a35e538b90f6a784c4a496e2ac3989899a3ba1e0b64d44a5270ce4382e47919ab7852a5e1275bc9714f07743c86a7e131224868a390f2ee10f614b0a6628eb998f27e3b83143b84342f2c499b5e2852b02954949c9582c44c9722fa958cd0cd2955912b4745650d1c2cb8c68c685b97d172878ae95631ab785896ad68ae99f19f2d498a565e416f2c47309d4a44acab16d4f15321a274a72bc95)))
(br 164
(br 95
(k 7 20 0x7f1862e4564530ad0b114c09ca9e4fc95a3a5293112921c868429863f8b0842b3a5c8299aa3148106195a21c5c8c51dc10a43c5327c4c4434852a42c4618b08af2b45451b03ca522b51d08d4342bcb510d35571052a5214a4090d0812e4c1)
(k 8 25 0x2b2b5895aa6589731dc4acb99065787f2c6061ad223a2b5272e64182e52b18635ade16949cc58c32e64f4929392425644f87f0772bc9891b32658d5f0b50fe4cca71270febf94b27e43c2c41a452d912622963f88512624e1fc1fc755cc4743c81dc2b493644b927a0be35e628b723458ca9a4e878878369862521b4b93242a25c8b9a4e5084a54b1720a12e50f1aa21ca31511822969396a0b130c43cb91923545a89ea4eb494e03b972b4a5614b146316b483686494650864a1e0ad43cc504992a5a94e4acaf53c16343c15353c56a5232a9a97102b5892e4bb97163d2713315329e93ab205c94a878fa24ebf8564b957c53c56887856ada2a4b49725743e97f2be988608b529e4f811ab9a4e2522c25cd270ab4c42e53d43c8729d67))
(br 87
(br 185
(k 7 13 0x255af2be1b52b1dccf84986496931a0da928c65385396a0ee6344a52514e41897a4213d2625392924e51c3b96125e8781c4538831863847725e2e431404e53a1e21ec8887b260e22dab490f242668669720cd1c44489d12129c5c94220c8108696251cbe86f12638452858a5e92854c54d7125eb48a709d43c908b92a4bf)
(k 8 16 0x21a12f58c929bb24e33ec598318b46ca5858824d8d2d2368a582047f43452c7718c346b191b16c5a88692a1d89c94b1f54f10605f49c618cd1352b2654c998b099a4eb58ee2fc8e8e113d5dc51d4f4ac25616ec88ee2d41dcb914e5b4928bf1c24342e4668d512a534a590d28e4bc9a92b53c2b29590f3222e41dc5fa6629c909520954ac419252da2dc9f5941dc1cc0feb493a354558c592f34686a9e20c0c39724e8a7a4a434274c51dd2b13d262434af955093b464c4949910a72364a47f1a316c5a4b90a728d4f10605f13a2dc8310d2e44347f4ac3149ea1e40814241a563143b94f27d81))
(br 80
(k 8 18 0xaa58c40935564cf94eb985cca730c4345a84f93d24a2e6bf9861355cc8787f53cbf0928b91524341b440ada5f8b689aa7a2549293f1ac5cc8787f31e19d4f0be27a4947733443c8305f861aca4cc4cdc7564d9841b3e2b22fe5fb162cabb82de4b8bf564999729584844f97f2d65bc879632be4d42d29ea9e4a5730a9a66534a7a568e89e90f29e9385c85652f09c886a5e61a9e0a553d0f29c3f8b713e04b94a2344e87f2e29e830d2f25249499a1a13a3b89f2fc43c830bda5e2fc5a87712f13e2fcc34ac266958d54742e42e52b09eafe53c53d2b12b6442e50d0b8a7ab684ca4a10217c9f2fccd02fa5614e172a789f2369ea4ec08e1)
(k 7 19 0x2ce1824845496916a5c82d4b94943151d08725c3f89f04949f06d4a41e41b45c9162d49e89f2eea78ab29c438970fe2564194a037294928b90b92048697e25625e4f87712a668e10511aa0621524e8aa95a2342fc5107f3553116a1aac082e5311aa3889a91d5c414a5f85a94e608e112b0e219a4a866a4a20c2a44a9722620ee5c94e256868e124d65)))))
(br 134
(br 151
(k 8 20 0x1212e4bf93d294478ad13eb38ac860972594b890a0b661a765f85385387f11e9d84085a97e05cae65f92e254459860812fc538c31164386189727ca1029d4f2424cc20c3542d8295695649f892256369332426194251429c14253853cb923c04eb38a707627c959970a75dcbf29429cc34eccf0a10a79421429589f30c27cb294e51453c2c4671865cc5c8872569d8d22422e65c93b24c06d2c53b1822e4514a914e6585dd5b0bb93329c0da4cca712a2f97324a14ec3a9e1922c4cb09728a0bea7857081095594ac9452be2325545f8ada765145542a4514b10ecad8ad53c2c45492128a20d6163ca715b32c630976dc4f88714529e4ecc9a562aa16a439332be9f95e0d521cb38578a11aa2e41f49f24a1521fcc32fc186508af25610ea799e28a33c5c96d050ada20cbf24a4b826a4397e4985a8bf32ccd)
(k 8 22 0x1812caa7857b0e29e9a973057a6a8c899a4256494836a5615514512b4ecc30b91862bcbb88753cae9332fc65a7e0af1865144994f2765fabe186058a765244a90e30e10e298630d64ac30e4388e1cc3d88b1760dcb9047a765b823c4f88b0fa2553b25617eb28959423384cd872363b82849497e6689d93325661a9e090986bb94916561caf8aa92e17e53d674fc0c64ad4f2ba58ca291b27657c4cd3f13f30c9295e05093b08124a578ad146998232578c6cf831899b1627cc309ca762e4a48c32d22986497d13b594aca361ad4f29ccf))
(br 144
(br 135
(k 8 19 0xa954c5b97b13e69c276a38e163c2629d8ab252276a99612aa4958705355356ca493d32a5ed7f29c9788b0ee28a262a3ace4fc14a51cca9312929d80a75cd3b2b454aba59c4c52f27e15e27a6692f152bc8445474940a527d1115e4a47096a5f809d4957315a584524a6a52538b3a622849793d28e4ec57a4e052529232c7a765ac334a68c90a92954704792abd8a384aa8a4a49e8cd59c254294af4bc5e45256b16a9f8b197b2d656cb392f2522ac2653f27ccb)
(br 147
(k 8 25 0x14219e5297315e4f4468cd13a2d4b90812b4524a90d627e172578ee19e2e5670498cf2e42a5490a12224ec5a9161525796d2fe4792511220c5b85343688913a1f44688895a11e292c89723856714d4bc5a88894915a548af14529a52c4582e942524a993d16a1ccd529c524478cf16e2bc950a724a4c4535492221dc418cf15e4f85b852a4a1f46088882bc9d3344fc579732a460ac21612058b030cb7644444578e6384b90444892bd530af09d5cd4508890614a4784793a514614b933c57c525733552b0aa8a29525b97333e0fa384554cd27c1f45f1254bc9f85a87d09513ac28510ce1325d835e9588a13e3084e92f2643e9520b5254a72bccb)
(k 8 19 0x23a28e4785c861942978958a293b2e60b929d5b12b18f28a6a95297897a6652c4c42054b2563b840aa657823c98a5eb38978bbace4f4ad898a8e54c99857a564ed5f0284c357cb284495e32d3f18727c2942a4cb0a52bc5089312b204b88a2a6a28a9488889592e15e4445093b61c30d4b08759d3f0991c230c59d4b1dc15e4fca51312048893b51c13225c204a516a9f8e11262c64f8528ce29c59d4757c52c2848e88e5ecd52fc29c65898a6a4a49513113352c2844a53b4bc3b899897ace9584ac444c31dc1dd332d661d3f08e8a14fc5798b2224b8a592f14559ca733c14555466856a7628a618a2a5632c555314fcb7)))
(br 149
(br 84
(k 8 21 0x8f020d690cb2aab78a691d1722222d41aca55a48f08ead2a796e11eb9a4e186af80cb2746d1253146a81863b87d24ac784c8b7a4a4784c8c31c25841bd536bc494b594d53d4509315a125514c5142c680c31dd451944e8b909923c9881cc9932c508e12552706e18f08f2fe53cb72be162928e1089444274a149c559194cccf95e05a8b913aaa8a31822ee524384989512c25796f29e59cb594d33aa2a4e09749c4fabe9f84c8c324a4eca78b54bc29421c5ca76102668a11862de2e42b2b798711e2e5472622babb84195b30caf05cab6674c39712662aab08c10a8a7659465a8a2664ea7e25e2eead8c10ceaf85785c5554fd4f2fc2dc4fc33a5bc4297d4fd5f5dc5dd8f2ce5cc4cc5249f1822e44a85d49c5246a911133334a108f1691dd4f25e22216e3b8c3051a7e3592f5944fc5a48e88894a2e48f14f0b916e47af614a518c34ec16c4fcc32bc5dc474a116e16ea48294b91869d9112fccf)
(br 74
(br 159
(k 6 16 0x12e5849893b18f292939670b551c55abe11c5b88730e4bc6581dc658e114223d8f17115e534afa924ec2925b8a2a7649c5789c9862b24399e2925749992e12e33d2f02bd6114223c98949276938ab27d55)
(br 163
(k 6 14 0xa4b222948f29e61cbe85a81dc5b2045a4438e61065c83b93a1325185a94d2b2478a288f4bcaf08f5941590a21f4af21c338770de1fc498ab11e25ccb)
(k 8 21 0x5780ad565452625245d53b554bf82058f14a2842f854d8f0618ee9d97f0a996b2fa274ac8eea78588bfa7663ccb2bd690b590667826a28a9db5e2d4af2c25ac1dc9d89d63ccf97f5cc19e5656b2a64ba4e0fa2bc358fe10e9782b254cb09492bc0ba5858f5542bd7329e9382d2a791933cb98d618f2bd870834bc05d2924197349c970579590fa438671261fc3789729e65ade0cf2dc97ace17106114a2d4af021ccf2e4be8cb2e62d44b9422e6988648a493b2fa515912e223ab08a515a0e25a96e93828463cb749d6714f2ce9785ba323848f0578670af2c24cc988e123c52463cb999e28c9749c162409331272e44ed8711624cb38970fe23cbd8ee19e978ab57c61c20c15e418609464086d1451245a8418e61c24e8a99672be3ba4e0ee5249499f2f65bcb393b2ca4bd4f15623c21c5152732c9f)))
(k 8 20 0x6e03733d5f16e16e9d85f1c22ca11ea485dd3f33cc38b730c3989d888a7e5ac2dd6f2fe2221dd690be5cc30d5f04cca497228d9118a6785a90a24c182174cf0c323ca149c4fc1ac2f9692326790e1fc0c51ac2948f2ce1725b99e2b449a9e1261265c98f302334a7830d5919a1fc5a9424ed2f061a7e24a3341dcc313a1f45a81dd7f24a52418a30c8113a4185152518a10e3e99613a5a95e18a514294b71672b4730c323c30c4e8408ad14230c328889491424790667a4e24a16a2dc949450e159d3f12e27eaf97e12e0204872fc659555bc9f95f1734c44ed6729e15e4c4570cd19d8708333c47a5e4f947)))
(br 84
(br 159
(k 7 16 0x16e29e2fc5fc8f0ad59d331aa46c9c853d1d2baa585654f1969385fabea493525e2922928e8329aa3842fc7910f2349a97d0791670bf23628d4f186aa85111a29e2fa8791e57c9a8e159423c6785c97b0831729982e56746c43caf2fc274878b932d3b052852a1e5f45c96b59c16e87afe16e578ab0c309d5745696b15d12e314b591e32d5b0532fe6792744531)
(k 8 20 0x2e4a88bf10656caf18252c2bca163cb38508c12c20569265cace56c544af17eb993b22232c2e41b45f89f2bc544a794759449c538b732c51865a224ed310a294e1f42626a86a95a5c84289399e618a51912bc1cd1d0b92dc23a03c89e939861720ce6199e538234cf13328a6a8731324784794a11d2ba9390e19e24e438a527c5149995e11e14c24c6b2dc23c4c44cd27354a29650cf4742766794d2956953c57c5b89391e418a5ab60474a530ab496e28a14e8e94d0b1234af0af1f4cb0c314a5f84e4bf2622b25349da6629a9385c84794a16e8e8a3a4e23a3b82888d29c4749909892716e8eae212511e52ab228a11a5f962a782ce5ca9a133534a513124e8e85588e89394a59d45574cb43d49))
(k 8 20 0x27c678c323c2dc6b5249d8af0a492ab9987232a7812a1b45193353ccf27a09f18d53d492c20a7a8ab9a624f45144f57367c27cb514f4cc51a4e0a527d690a9a768c94e56c5fc27d4927a14ea79962e628a5c54f51c59cbf05f89524ca884a99611b27ca110213e12ac793d2bd2f06788e97e14a0ea5f95515e32d490acaaa43817eada7a5249730e29249c66ace19613a5b99718625c4792719e07d2dc378e118625c2645288759cbf4c49f10f22d3f))))))
(br 144
(br 106
(br 142
(k 7 16 0xee29c558bf11729452c93039986ab83b99e2fe66829c67aae0f224d490cf1943497227e29c4794905f11e33cc31262fc9a94217304e152ab94929c479451352aa9387d27a5e44f4c306f13a30d3f053ae652c9f87f45c19a4c8c34acaf)
(br 147
(k 8 15 0x2d62a2ae8af9865542ae2849f85746d525552963984983355d09fb22b5862324770c32fe15e38824d5514230c8f94e2e45d1730cd31a0c24a45d1571cc0c22eb424a9514d41b425c618af19e5685d86b0ea3e85099a0e65a54d13f23e2bc7711c524499352ae57c3788f2d411a3086d155296a883595a12a1341855528a2e82bc5d06c2e47509311e4fc8f96a19a4e95209d2853d14d14e1d4a282e8aa94d29c9d27a18b256578b915d5a4618a130e47ca48e627a9989a9b569c81)
(k 8 20 0x15e30d551652d60bb19a9795ea694b0464af4bd4714b15b14e2e4a14f451c7709783b96722e61a9a8f8afa920a130c868a4abe52caaa7e24c4bc11697ae64f45c8934a425e5497114a33430c678b99471dc4d54b0c319aaab2213518654afa2e4322569552ba4f44e9021551dc1222a45e48130c4ca3e1e847823cc32b430cbf173296578b91e42b45296509d4f42bd4b46427e5d8bf17213a5446d1223347d0932d452c24c5ca5e4fc2e4cd22d450b91730322ae9755cc9eb42674da8b985fa2e5744a93a09d45d651650cd7d1552e645c368a90265652547727a2fc5c864b02668555531714cc9794529a5945f4ae9192545f14b2fe595512bc2fa28a54d731655345351927e27495066abe9e89a8da29a28a4e8afa7a4088b95d1a12ba5c45d29a54a3e22c2faa88654549655455552531)))
(br 102
(br 95
(br 139
(k 6 13 0x14d294cb274204b94c424d35236196065a3a4e96d54c4984c8609021d4b916d0c124d1b03f90257a7a12e27454d4d14a2da8da4a2da1825c8a689d30a40a3e2964fd29)
(br 135
(k 6 11 0xbba7a27ead8aea364bc2825b98513b27d1f16b4c447d250989252dc1dc5b93124a21c57a8a474a91252622044c860a82a384fc8fa522d42755524a46cd1)
(br 143
(k 8 18 0x21a49597052b0e0a12955f2525ccc30972b646c0c34fc831720dac39254ec2b6619460da498a982954d13525656d9315f5ec9708893561d3b236c5863d8b67c2949a8932e6b18448549061d415f02d8b28c5ecbb10d58c4b8ceb384988125e5786189911115b384ae87d252265452ca34444420ca54345c8b55dc0b94d4a9ad257cb291113515b30c8d92516a274a50af186a082e4812823b8d151c19c0fec9ae630c30d6926225c06783720d7b0fe9d8d167c0835145a8c31a29da7e07d2044f8d158c2c6b98b95dcb7)
(k 7 19 0x1532c24d48d8b90aa8e1222614265450ea9e93b26227a9a94120419628e578692049893b0ee5045a8da07513a594aaa8a294cc8b50ca1025c9612529584e93d2526889593114532ca091127c1a44ed1116a12e4442aabf967222438b52945b5294353f0c397313b59cb8a1a1d4468991c22964fd292b6102a6830c4ca8a5545a86594d2945150d4ac132a08c32b658c68a8e2ca9a85c90d4952f))))
(br 101
(k 8 17 0x9884ca3e11f504812ec5291727c27ca904f982378b905f0ca27cab09893e2344c8a9039a2e5593f1dc47c7f16a0ca55c1951707b4942a41dcab13e2041954525c4a8504adaa613ea281f49f5342648ba6a132b088fa5244845c9a94506728a9284a9324484712e2d4a509f0fa24e7089912a2622e47728e5d82ad4713e1dc7f2bc1942240ee9893d2bd171722d45d86b0471fc45d3f0a691d2749e96113d2eca29291723045aa4e19c4990e13f4ac514929272564ec3693d13b3451f0b1a9a1729a91d24e0d14d56124a2c256c95aa64356916904ea7e9587f2b6435871af2ce256c78b0afe65c3f95b5542a6252528bfa629386f0feb98448a6a7a4c427a6891729447d2543cb7)
(br 143
(br 103
(k 7 13 0x1422be4c90f26a2ce20c4b89395e2dcb48b94942557d0c2ad246c94986030d5f5b4ad95725c0bb62d4518b17c28a4093530c5cace13f20c1324a95e5b83393d24ac083b8c292a0eea283b95b19c92a7612b51419d532522e52703b8b7222a29272a541)
(br 91
(k 8 20 0x26a4aac254c9e88b9721a29290d1450a295a368c88ad55c2252710d2522984358508113f25494840b024d49395a2f89296565c151435854ec2e444a7a09daf6419472a664c93a560b68da568c195b224958d63444a4398af1654eca98a2925172345272ba24eb481f54529a5a459cbb5b47750424e4a95b0ad1451269490d20c0a22fa6c4890b524c549060a43887d0dc24c358948932b48b87d6b454c55c8365c1c428aab90628a56b022ec49cd10834941b4a285da622a6948ee22e4944b972b98282a29125745284f96a14a2d53d0954941b4b91253450f)
(k 8 20 0x9eaa629a30d250934d417c6186b2ac06b55c9fada948688bfa824942382549a95a2944c92508130c5a9060ad56c4189908930c30c4aca50de4a85da4a4b89a8c124e344558c301d5650934d4ad0ad2a44d4c10ca4192516a2b84a46d2be234418991520514952a65ccb2a9a4d5412bab684c9356d40ab4d56d3222a441ad2041a7e9aafe17698846a4a3b8504771a24c4928a518256c4c8a916a33862c5f0a54f49a855a628b93e0892a618411c49a8e13f2244f8a50fa4b85a89319451d3d0671fc25cad13a4184b94215c09e08127c8927e0dea98448c204e4949d20d2722e0be8bb2544c92e1fc2346d24a20c1764b9420a29024345cd2930c4c8b68aa49470886992448ee09315b2949f0fe11224e9a90d28a408b6893a4a3b8204c30fa4943385d146434830af8fa29aa095a0bea8a408a2a5222e5292512b3841dc449614d49517c204504ab22e12e498992e4af)))
(k 7 18 0x811454fc1725088e88e93355c284a28a08c31dd3b4fc494b4a2267a560514c333c5b87d4fd5b11151c1254ec4990625d2f030ca08762652b12e5cca384e8a284e92b2dabe9611763b89585e12b0c92da5049a9124088e19e24cb90b92c21dd7f25293865c94895a8a4d49290627c86a5e03e84a8c25049291149d2b12b4bc4c50f12f4345f10f12f4ad5b2bc2bd17))))
(br 134
(br 143
(k 8 16 0x911522924fc6d29429c952ea15c3b92516a1020a72bc6089116a0b52bd1157c254c30af46413a578578ee22c30256cad30a5cd11029c452745c9023042e4950c112a618578b92d5410a711925c09e92eaf92532454b120aea5641825ca717e63d5f5942bc6494d5cc5cccf93f2ca5b859d5f29a16e30c53aee56cab93f444a551430c11a6198f0ae8ee8887d077244498c9054abe3048c85f8892d4a505f8ce238678c315d6715e15e0d2222a299e1f45a8459721675054d0b53044885955f15f324c397d2b64a4a6894a720da3994a5385153f1652a45d8cd9864e4ae8a28c364c172c995b5cc22491083272529192dd3b)
(k 7 13 0x615dc5c9872e6b18b993f14927e504282888932965ca8a186af89593f2bc5fca48cb12e8e97e05297e9f95b15e0bf5dcc395b0952b6a0a3a2c65399e1922fc52494843a9a1a28c94b29410ebd92b2bc2829585c82ca5484b2fd41176b38b283494aa5a7e25ead84fc5397e65a760ee5149d856d3b29d57))
(br 142
(k 8 20 0xca5f8cb2aa8b95b27e0a6a2e4a93b27e2fc43c654c42fccf0194cb4f5270939161f41d89317e19e1962546d0cf2e4264bf2a4708c11a29588b863d4b2c65148d93b5244795f2ae14b2fc5787f21e9e8879492be09755c1a28b9312aa5388f1172fc99996c589989d93143d7f19e22e1525fa7e1452526093f11e55413e60ae62925c8af152938186678cb49c398af2ba0d624ca91a21525f83aae69583453b30e0cb61c2f23444e97e30cb70cb4f42a52b15e9f9772ae21e67ab65281262bc52caea925f9352665fd170bf4ec2a53f2ae13e16e2fc9fa1e5dc29d5756c13b29d5b27a4fccf13d49c16b23cb996e27c2e46795e30455493867afa19ecc8ab2529f8bf4acad)
(k 8 22 0x22e299162e6328cb2562fc45c4f84d09723623410e9d93a2e4bf02da7615b17eb187312e2e51f24e4788b8bb23233c478ad9125789317d14754c27443c2251f2a24654d5149791726a1122753115327645d6532c444a28b2a5e9595217d23e22e9e845912464a719e56c6592b15e6485b81c86595615623e5baa698845c9d32422e2a443a62c585b94d49c8d88f8ab30cd10cb14d0e65d8a297e45c1b4b938425222211259458d732fa52a8a504b486585cc8f29cb38a2a3230c46d474ec29cb90952bd1f057afa09f11e2249e89e94d126688bd96e9d869d4519c39827c5749a94e9d9691561cc614b496eb385f8d151c57a3e2e447cc316738413e8898917e224439712822bc54ce114528e28e5c93d25ea6a1e92824a8f9868b84d54516702dc5788d6bca3a4a448d10d1554569490af4ac5c85ca7a4a54d0528af0890532944a93a928b95a4bb8948b93052705b89f22e2bd1f0b94eca59554fcb5)))))
(br 135
(br 104
(br 142
(br 102
(k 7 17 0x1ac19c4193f1964f85b8de1961965bb0a5dc20c5b85f0de45d310da176294338f61964dc2c66591f4c45b9770da3b85b8a522e2b42f8bb0f63f8558cb1461ec3787f13716e294833042ae315370c12de2ed3b21c0fe0f6aea6e22221d31008d3721cb194f26247c65a7e1824fd9705293f21c142409321422b8a35dc2389b87f19c4dc3d8991dc4fc21c44435aa6102ae94a14a6096e1964fc284a545cbf)
(k 8 26 0xbf11e11e358cb2943d8bb14e12709a54c5094a14a188528fa1532949d817e488c5295772b614a399311c214a3e858b0a2629287a14a128528ab16e2a48d0ae8ae96e2c4a50924aa7205583596e8f858996528358f6c682dc24421cc5574244750fe2b2538b12945515d184162398da13e0cb2ac9383a84fc4f9964ed391a53144e58d0d24094a0ab2956502a94a4a9821563c8ae8b72b41960813043a85ba2e29ca9a721a45894a24e368bb2ba1843c877222ba8538bf27e14e19608f32ca9aba27e9d9112fca50f60a7196529821255744389f89fa3e2ba32d3117c548102659224ecc122208faba1cc4dd390dc4392709c8be8b9112949f03ea721b4708a90815d427e5880dccb0cb29c88aba5282948893e45c558f605f89f32d39232284c16349d))
(k 8 17 0x6093104c411e548ba4e55d0b103d0ca5f8c92742ca5f85fa520894c4b71623248d19d08d444b527a52854852a7214a9398a9287d0ae94a9d8e10558bf2c2989530bf46c4fd37159046aca2ea888b1a762225b97e1568f89891f1dc29422e528b70fe5f84f9422aa5d85f96a14a559969484e9310fe1ec4483d888a621394a427421c654dc8d94a04f8ae2248729e46c992fc2fcbb08d2ac53c32c8b95d4dc4c51f07354c1ac529565ba4a6684ec9113b29519))
(br 139
(br 142
(br 102
(k 6 15 0x9f2e655c3585485cd2915657862b164dc4984989d2dc254c10af2e4cb10e146060acaa793727c13e4e8c61b429a53c775cc27d5314d13e508b99721966acc085294231481081196578578a12a4bf)
(br 96
(k 7 24 0x10a10a6582d2299812ea2fc8101bc810f61c49f0921f45c883156658538450fa2746d0d224e274931420428be6049394e24c3e8a122c32ca929453c5085289f1261f44e51929c0d224c9d09d664b89492fd6509d0b10fe5f8752345d424c9d2542942fa9c87914107953c930aba9e8c89c8d25386590610a13e4997e6285f89394e5685085094a5d4b7)
(k 8 17 0x2949d09114a15c558988a5274c51732bc13a9b8bf14a5b84c54925226e24a584a953cab9332820912f26454f2c24a4aba9a0a52a4850a94fccb024c65a6e504999624fcab857809c12ccb2fc464af1561622fc20c6b2dc24cb9294538b98cb08318723226292996528da05894a5b8a7254a95a413a9893f16e29c24c2bc5f98a2545b8a108b2e42442bcbf20c29c9d045962428494af17220ca916126e2dc378bf09f2bc948a715613a27c2aca916e2fc810b12142a4b90a9254cb29408512629d3704fa7e658a78f2628578f613e03298aa4a9e2849b8a48f21964284c4a72e4a517d39)))
(k 8 18 0x139172604614a6a4e2e6988284b2a6e16e15649c9f32c5c82f850a6e14a314b28baaae1023b89f8a117e11a4faba658b94f415d4c4cb26e142a6aaa16e15e6592a6685f8302938bf2723341964c57d19a4fa7a6296515a254c12a212926e988a917209d18aae813abe8730af46c55a622e4275271c25486282e465ab2384a927a615390c91063145b91607914c53ca91124a94a0b74c4a689889f04fae209f4c452abab986d04f8da508a395e29a5497e29a2822624cad216b16e98a521a47085b89497e2bc7094a6599a92804e458e105394a4dd4d0f664c384bf4944a4c514d2249f97708b304b5064afa4a4a992526e38519))
(br 140
(k 1 0 0x0)
(br 84
(br 164
(k 8 22 0x2d2468889450b156470aba12729498a9a92846a7215e5684ddc90d284398a18a9bb762c4a50a533c3d8268da14a2aead8ea14a1612957d2822847d1250bf3143bb0211b56cad09b92724a528529555dc24e629795a4ad88f99e22256a8a14e4dc34a1d58d055a6e4c49398a49413e329625286289f33c0fa588f6132514ad6b44fcbc8b28ad5755903a8a792726e22dbb2ca4945894a14a678a14e433c5f8ad0872c47085f8832945098215324a5544d07d2c4bc852aca1d48d0298654c4194a789886d23c53ad214aa28ad0f633c33cc10b108f14edda722622b4772551d02345955d2952515a534b5)
(k 8 19 0x7d13106f2bc17e6285c84c97e678cb0c51b45047b33416e9b94a19a9d806786e988a30f64ecbf33457a66a29552a21591325f8ad13b17e14a1dccb53c1b4678c103093e2dccd05686e33c911572e43764f8b71cc306a7885294179264bf29e2582642147d0ee5f957106444874dc0a559488a6e1ccb193b15e17e658a78ca06e5698514f65c4dc1969ba9e5b95756c13a0b11944194a2b45f96e61c53c7714f2642dc55d45504505370a10a13357947d1d05b887334b5))
(k 7 21 0x11f2b29482228f95e15d07d20cad043a6247cbf13732c59c6f0891329494f25e668b11c2295450990c508d2652915b2bc2b688a629e9510cd3049c955056853c429111f4c51822ea264cd38e05f2b4a7b3e9b83e8669972f2ab93b2c619e9e94f14a8f84186699623cb70cb0658eeab88f6140c51dc7d1823345b97e19f4dca795718222c874744444ecbf0cd314b5)))))
(br 141
(br 95
(br 134
(br 103
(k 7 12 0x1dcc361c258528b913e276282b294921c21c8e8ee03b29cc31553354f01029f9421dc9d91161d7f0a9b0a494d0ae61864b8618c3a7613a4cda11460ec27c2bab5a8a28c5954f16b4cd3f02ea3a20460935222b4851969029a6610d3f1025284f8a2a765a49f8cd13d37)
(k 8 18 0x57a724cc9a96516d2fe4d42aab29112b2b3858abe26aa08335352722aa88820cb390e9db0e23a2829c8b3a76cb84192e08714530c4cc61a3a235112da13367c33452986235650a1266a7813e438c3306218ac8c8a8a474910ad1dd494dd3f0514833469f8a704cd114fc538a625cc59736bc13f4ecc08b995e524a51265c42956511a2c4a0a5e0a29392929b9864eca782be5394a5b44e525282c2a3e1174fc538618bb0f623d3727625cb998b64c30c22226a5aa8a11f30c538499722ce97888b0e45c57ab229e30c5caca2222bca78a71425851d29430c22252a3a1fc5797125e46ad213e1262ca8e99a26a5c8594932345a85148e88ead29b84dc9f5942389b92e1492143484723e59c4b93b4fc25d2f05a450a7a2751d19a54424d6545ca50a52c4c1))
(br 104
(k 7 20 0x1250a705389d5a48e8aea623042a5352929b93f25e51c4e448829d3911a928a926a8b8ae91d4a48c91129412253d4923e2ba4fc9ca765044753511d0a75752922208f94aae89da7245d2511d2722728f9866289f89b8ae5544449fa6253c928670ee0772457325e24a4f51f028d374d430d5b1824bc9face17323a4d49345c45d293340cd4dc9786722e5293f252464b5)
(br 139
(k 7 14 0x334b48b915e928a902c4214a929424c578a3152294215870a666a4a2b53110229e4c42049f99a9e8a781fc9318609327e488a327d6509f19a508284cd1821354c4b495514a4fd372040c15f4928a1594c7850b0254831a5a43fae6604998834c49f8b9b2e578102c598213f15e4898a1b44c4771692a4304ad5251d)
(k 8 20 0x2f65389d8b519ab382762b86788130c4ed2508d0b4262294679221d99a07d245192d21226082953b1865aa6e4bc0cd4c51127653c07d1324ec5289d2822d4c512e5751113713730c9d99a53d454fc0c305f3346d452a6a888a11654e44e8508fa24c9da6e088a7e66a62142505252a627e4e54903ba6ea78c114529d1d028487066942618b48a51391dd490a112d37052a929d953021c3ba6e9f89fa760854fd5313f4d44ba622bc5a452c53a6214e21c59ccd13113f33c3349f98a295370cd2742e45296aa2898aa623eae89fa920b92b44e95d55426ea0812eb494533cc32ba29c998ad93313f13f5a499971276525374c4afa3a8882949d91131430cad15e8c8528ac8c3046ad22d2628a31692d5374d45255314951c334af0aea3ea789d494a9))))
(br 143
(br 134
(k 8 15 0x182c587716a66819a239060833349711e19a2d4888ae2ce5a47730c2c54f09d0c3304ac8254469864881b55914f1654f56912f26eaf86095a2b26884f89a8da8c8a796515a5c94a12228a528a91822d48929c32412e5caae14e13a1bc274813249f8aba82495450a98da18c4f93f2d45dc9f9862ee106b983b89329e2545aa826684bb2e57829c9f1370bb14957ca88bda722be61c9c9825f459d3729c09eace1924194e595772722a48f2949f8774ec0b153c770972944785148112a2341b45794a2c4a724a29e61c9f8bb13e23ccb9374ec0eea082b6c588f1592bd412ee304ad27615a2823ba9e14e929721622b41bc518468ee4fc5295227e609862222be2b6ab83ba6ea08c924a2942824b8771ac1f577334cf)
(k 8 24 0x15a2ae5ec9ba824fa8a0be19e4c405f27cad172a2a8219e2829f8ee0a95049709f93e1ac99054a6a578a289f5ecb399a15751427ccd54c28d790a929c26a2a4ad5742a5490a518a15a3289f99a2245796a16d4d498a7a15d2d49e89d2621374c4cd34449c688528938c12ae14a33cc509f3345c95b0a72bd355cd2905285453727a4ec545272729a8a2af62c4b884d5311370b149c23d352944f4830cd1dd5d0c50c54d45a8b154c9f28e049cb52ba2ac2d4b10da6887912a514a513a1dc514344a516a6294e146254970cd33c29c5786698a5f419a988d10d65287513a2c4a90b50a518aa793d13b24e4c4a08c5345494940c1574b694a3444a80914f53109e9a25294e26a33c6191e2721824e4a501cd5b5149ca624f45153b2a653c9f3144e45a8a92bd19))
(br 147
(k 7 14 0x5689ba7e30d1d26a1524ec579113145a9671a24785a5171452d205f45c4e98225d1d0304628933265293e9a8bb95322e5685a54f2d4294688a913a988302a495d4f529014a68a4a5a89726216a62945152b38678b52ba2a42751d444a7)
(br 83
(k 8 20 0x2bcb584cd4f6dcad9112e613702ea6eb29354348897318a2d63bb46276302bb9b730ebd88e90d0a921a9ba9217b06b54c5ed3b3162a6ad8bda928691157c5149b93b29209e9a93e14f5741828688685758b13514c31a6e8e93e21abd95355c0abab668d4f0a7aba1335ed39182514cf18d13e9ba1a2d4989294bcb38d128e26226a97827a9c8b9294368ad152544042a7a52931474a092f13a2b4c102fa62628b50ae8b5314aa9510b54e52904e94a0d12944e9811469c8b5494181434949312ae61912a788e8b486194ab288ea6a4c4628b50b90c54c44ba4a06d24cc98971424bc67d7713eb986080ea608b15a4548972622b51d16a315494dd17)
(k 8 22 0x2ca266868568618569828e82999a49428c5a82956916a508568a516a3154927cb9849a9e11d0ad30c8316a3f827ca112653c8711d0fe35862861a1a17215a8e886a9e29e444a2a620a661a7e18a92826aa28bb2b4998b927a09f3342a5453144ed490ad0875cc53c5681d93e3144a815a61b06aba7e2d29d81f49f9865e44e93344427c4e4a95251d15d4642ed250bb14526a564a088d2e4a787f1b721c9d84451d18f102a293b23c2845693e31609761ca91494e42b4548da0ecc30dd87b2b4618ab8c32842b49710e2664e8ab89f2a42844cc9292e5c99a868ee67a6e51c1172e53718a334b3931252978af011d4fc4f88698610a62a6e27224a25ca965ca499e2d4b391e51d5b)))))
(br 153
(br 134
(br 139
(k 7 18 0xbf09a9292945587713f2dc33e9fa6e2ae32c3b92e17e595635b404d5634fcafafe5f8971632cab383b1061429b9860cb3357716d04999a5f8b72e40d65f96729c58caf25612e272528508b08c13164baca142bf84e8c0abe5384e849aca30414a5099a4e4bf0b70c115d2144d452a720d10da528ae926668a92fc25ca713f1bc2ee2fabe658c58bf8af92e95aae196162548cd2bd1d)
(br 103
(k 8 18 0x8c86189799a5f95f28a4742dc94a7e0af12ab29492520cd59408f6251d25e205692765245309494e55c2fd690dd8a529d250ec2941bd1d1925dd5f04d4a92bcab93b14a23c4ecbf1861dd1953c0c95a54f12e2dc5a4bf2ee5bcb3853a5229e8c91111d55c4194162c4742ca529411294744090a46414a94810294b02668a91811392951d0c58834755711d2725451928457ca094d4441520cd10e5bd652d231ec5a3a8888898653c92a8a5253711d14a1353044749a941302549391812944dccd2842c453cb90648ee57cbb99a214528a313720d5714129e5789b857ad2888579375152b)
(k 8 19 0x19a29e2dcbb82c5451414745ba5611d26a5f85096eaa895a2252494a7e494a591904ba56af95703054f053c6d0fa8e85f4fc4496e060a3a2f83731623a4392e2564748894530c0c15bc1f53f0b530cb72fe186a789590e3f85b84ad452ceb797f0b4a3a4a53f14923247495a9e5295f09f815288a7e24d1d13f53c6096e57ccd14f25615529e9496929a5056508732c574a6a4a29688852a321655a42c52b14d4954503b926272304594b706d294a10688c127e14c870871f4cb0ae9753454f06694261851497145294a985dd454f4a0865d6953511474a497e9b82d5412be9d80da53cb70b729453d450b730caf84e4214c14742a4cb186196a294911d14a8897e9b9631192bc9d94e2d218615518646a524fcb497e1869284e4bf2e4ab89702fec793f0edbb15d68caf05face53ccd1695144eca293f32d2f)))
(br 104
(k 8 18 0x8e8b50cb33414d01396ab493123c17c14ab4b1e5fca71850beafa4a3344d52915509b94e274a51828ea4e26e8b81822561dc2accb3348b96e23ca4a6e3f814a304baa3a32caa88ea7a4c45a88f4dd3f25e2a64ac9a95d2920658b2926444a599aa693b292554b3a5229a4dd1725e14a8c888a7a19629e24495a7e5bc59428432888893294294751766686d0a11e46084993918262a6e122478668c52a4196066ae9530ae4fc5949f90e4453705f1dc53832d39137335171422fe9d93a8e8b78888a79114c42ca66953534444c30871865085489d1692625283f96a65898939256142aea3a9b985494bf)
(br 139
(k 7 18 0x2fd3732c2ca55d4d2ee9594b2ce6691904e965017d8b2943b8408da0aa9690f64389754c9499a658a92fc2a45285c8ad18a2fc4e830c8b2142747715d17e66822c9312ab882fca12a56505f92e2ac498b7029460aea27eaa902438c512a29caf9969b89faae2bc09d2bca904094a5f85297213a568c505ad5f17cbf8870bb97e659570fe2ae5b832d6928257caf0975bccd0a996f05e4dc9a92e1fc24cbf3052b4744c4948aa99a4d4d5)
(br 84
(k 8 20 0x2e4cf19a4746591128e11d0b955d4f10608a9285097e24c65911043ab22b25f8474bf30c2fd5f05fa3abb8d50bf5147085645baca11d55ccf196a784b832c3710a5f89e28a1115bc4b99e2dc6a91e9b88892529e514a09352622bd474ac4dc1692aab293b1422225b97e0832fc3d99614a26e4e8c52764789586597e4b84a88897255ca98564564a159453d571b344461a6e6785c9532bd1d11d0b722216ea797e59c2229b9612aa59ccf0c897e17e0772fc7099a9b88f16e32c57a624ec5aa8a3549aa7e24a9782a2b4996304ab9612824440ad29a4796e4e425d252be53c16e528970b1444534c50c2a4a448d52bc6084446051d23ccf4ac53ca726293833cc5046ad24c4a994d14d2e455a4a35549)
(k 8 24 0x11923a24e928478ac82724aab25dd3716553c56527125129315810cd55ccf0668568c31422d4a49412724aa6e4f42924aa4e5b8938a496e16ea79572829a8a7a620a10fe4a89b8ee23c2dc1dc1dc951652953714523c9399e24e23c5695760429e939968e825d1d26223cc094913733c810658974742745699e2d49a8c54640a524e668c533c2b55d16a8888e8588448a52be14a66b1e5249c8d511d4d47096115355d27282464989292bc49d474ac354a2a5e0a28bbade8e843a5216e10e2dc6cd5728a2ae2dc8b1968e85ba229b8bb95e3552b25e9f8bf)))))
(br 106
(k 6 17 0x29223e529a12c22bc915ccaa8a109116115729e1ccc08b15a42d2c6858a8aa48e12a4184549613344e82a49907095225cc3093142458b4858a8aa4a568e93d2a2122988b5)
(br 142
(br 102
(k 8 15 0xcb12b18626a628bb0408bb4d46592913a608488a113755c3b9a21428b93e0cb27c8704e88326e26e2b49dafe31a5093d2aa0eea78629964f8874fc27e1b4cb17254c519450658be8f88309327e29462a560ee102418cb4d4af08f83c8d14ac8ba9a19327623e88a82554488565114dd3f05c89fa6ec69570be5ccaa89fa8a23ebb99625647c12e8f94f0b91b49522204e26a2983a8be5541b49528a22292996b4895814c9526a3451f3043441a28f90210245ccb09f1a29489d1765296e15253c2f93d0a78a792a3584a9062a4142458ba11d2b04ac52a6e4a44ad1f20c20d3527ccf)
(br 98
(k 8 18 0x29204eaba4e4a793e3442b48f47c43917008ea792524461ad227e3453910612a5781229c9968b85508f13e4dc2986b19645ca90234910aa9c93529c45c958f252828d1f09251432c9109f0932a42b4a527a122688a78a345c524b129c14a41a566085a4a68a98a6a9e5fc9ba7e1066093e21c15d4fc1f45285284e2bca913f2551f23c8b8f611e44427c5749d09115d2748f1491ad2b09f30453820c2648f27c304950c1575350a313f27d3909f2ba29c15a9b8e624a9c8958a507d4d49fa9e22229c6b2a4cf)
(br 86
(k 7 13 0x1172c4aa9291571a24e93f26a157185504c12521a23224893aba85888faea33c3289d17223c5794618209133c1a4c14d45c49b95f2d6444a48a0a9e5549da7e0cf2a4274911c21165893d05899e4f86798295a8a0b127c2f2678612a433c9f93a09f4ac9f98210a53827ca534581)
(k 8 17 0xb9961524a78911622c25144f8b114553d6905888309b9626595212a478b4aa64a55d08fa9e9f8a722e4f416207d2c4cb5249f8a114e0811734f4cb45c45cb91171e5390204b71860ea15d1f4b111e658b922254a5613e2045c8a127a32c4f4a7027a3aac24083a9728b832d174a4c11252aa2943053d11f30a5549ea7e33c2e42a4cf0a919e588529021722a48b08b0af11e11e2bc8f92e222528498ee29e679522fa2e450817c610911f44589319e4a9625b8b4a2e1960b947cb73052b0c124a5381329f8a52c41853912e29a4fc9c9692a46089292b0b14f49fa2e0578871c29587d2c4950a523c304a727c9d08f816e9b973244518931629c86d13a5285089f12a1d426e399391022749132a13eba935304d1))))
(br 146
(br 102
(k 6 14 0x7095ea28514af2742bc2dc488a1234274a52224f827d1f4d425c9897213b16e2e42e4a113e2bc2fa562225494f09547ccf027cb715c13a8f8ca13a528873445344b86594a3241964b8af2e517)
(k 8 20 0x23d2b2449b8688cf17c3d87915226a26e98aba0be33c9d15d1b426a2c5391a245c890144a709133c2a4af186b48b911aa685349896244545095a6e1464782dca8a562de137544a993108d29cb7192314d122e488b908b30a09127c20cb157414e629173449d048ad24a8aa9513223247085a491255450e1044a6a4689a98122213753d310588434ad855742dc9d0d78af4aca294953420c3588f34417d274339962dd1702692a4444e8b90b723e2bccb25c12a8f8888a289547c21c8523c5799e5494a0b714f5bc5886893a43868aa629e4acc328a2e47084ac8f13a2563449f25e11e05d29a4f4b71266889d09f4aca38a909c1266894e04e8b80a49f0c594e68b262bca502a9470de5b99315e314890296529a24ac4a81bca545d8515e08732c2a44a8a523c54d1f0872222c4488a528a538a289d2bd696bc2944e8af1ecb5))
(br 148
(k 8 19 0x6941b46c4815f517304a09371373443449f96a15ea28cf2aa1824fc678cb14947c345371172bcaaaba29e47c9b95d534137534a78c2a7a57410e9ba7e5a89b8cf29e13e33ca704f4b54dc2d45753718668a3e19e19e4fc8352c6155130429e33caeae652465a8a16a13e9b833ca70c547c5c982569550c291a9ca6a26a1dc4fd3122e51410227d1726a4fd3d13f2bc678688157304d12625053718d4fc9f13f5f4678af28a0a9a7e2ae5dca9a9a9b93d12e2e4a28af1dc19c4b94128a658a78d15cd1f09b8cb26245c439452544b8d11ac2c25156f09d85195716a4f827d75225371a109f4c5730c32bc3053d4d44d4cb05aa6e4fcd120ccd)
(k 8 21 0x18747c47d3116109f93e23ea68b08a933c57a8a11e1865051f0ad2e64f89b94e5a8b4aaa122504b485351f15a2bca94c4514614b532d350b514516a5493f2a2575490488a511627c5c96a13e5793112e33d2b054cb714e5a9a20835342f961029a9f9069b89d17229a5499e27e3b8535412bc4d44d54147c02f93e13e678ae9b82d54d4ac2d465172a88a59530c514aa6a6213504f98a29a3e0be09f26e6289d20c5aa56b482742f89aa6e62826e2648108e644834ad750ad0ad2056d0295614d4b6aba14d27e2745493e1dc5a8c28b089a33c5d8a504093f27c5a89aaa656841aba8f8b95142645b8264b72a45742625b91f51427c911f45a99613f13114a5b83a9069b89d05b93e65847c9f4ac20487344cd))))))))))
(br 111
(br 104
(br 92
(br 91
(br 83
(k 6 14 0x334919251494ec4488892d24a132444892148693508712d4ac8f8be1121b4ab0cd10624417e4892d06d4ac8d06d4754d043cb12145c4889852ea4c91d26a4953105890a2624c88121a8a82c41fc991b44888d09117cad)
(br 95
(k 6 17 0x3f9150ca18b2643f8fa0d215c3e8f209943c13f17c8b89928c8986d0f622c83214214358c209893221d2b09943c890428da4682588b2c41fc4188909911221c58a1e4a891)
(br 137
(k 7 18 0x45c0328c28cb106522a4c8470ad254488458a312a19212ab39062c4959120892642248311a2bc3d8a315c0fe518b11840c908899242b4e4e4bd0fa5341ec369060854fd8b058a9a22a2b4bd2542551714d2244fc5891a21c2b4918648918894f4852ea4c42b49192a2d28a8dd26a4c8d6162224468bd1230b10fe4a95a24453)
(k 8 20 0x6d2f48888d22e0de4c91d07d04292d2645e8469563685e88d17c04a01e4b4a310e1b4bd1622b44c4ab0b126458c8d5bc3351701e91547407e5191711a4184ca62a68518ab12a2642a266a3a4849c92d12d30298a462d25ccb28b09352f445511097a62a492d1446b27612a1563f8a31162b69f8430ab162a6815a4a87f1dc4694d1445cc0ee519623d8234511329180f53f08524a2b46d1251448b94d06d0a24953105e9464c4398810fe5345f0f603d1cc2f93115e28c3d8812ac22c2463b8ab0fe1b44595a0f4a682aa52cba8b14fc9287a4c45d4ad1168e87b2546b0a68810ee369230c212a15e3696217c3d8ab1221d82464bc6b06b1449902f8af0810f46b0f64a817c3d5344888e8f84c8418378429064c8b10814448793b4ac2f4771222761ac3e9110a61dc86842ab210a4188d32489))))
(br 112
(k 6 11 0x176ab85d89d1212bc568ca28c25aa6843a7e15e4482252d1335344714d43443c958aa92f51d3121408e87a21c9ca8e238ad15e55c950870871ecb5)
(br 100
(k 8 15 0x2ce12353d2510d45445d3f292139454a7a7614e0ae86853a76ad827647a4a4b43e85a4ada4a26a5388527eac9174f413a5392d0fa1442c25391248c1b9174ac2464552b12b2c4ac94b4742b23b8ac8b515728e55851cab56c8b88b8ad94e4945cc774ec890448a72962d29d96a1942c42fa6a1394ed550a715b1ed4f4fc0f6ad90d27a2765653f2223683c8a31628e85545f21e4945642b8bb8519323b8b894e2f55122291a3e073224458511061ec27e2c8630b529c1591dd1f0770f63589f8de0ee1baee0774d4928ae518265232ec59c53a2a08526a2b87b1061121443187b1dc8a95e11224a578bb45d13)
(br 94
(br 85
(k 5 9 0x8732c1ac438ae23e21c658be0359228f92512b4544490d45c47c2428f81e8ad122ba94b51c8f)
(br 95
(k 8 17 0x28e11d25620c632742748f14721412c8911a23a11e2754710a20caf01a8890fe275472442441ac475470448ca25642888a2a9889891d494262c3a1a25a898912748704193a4a843c04a0a6878594c45a51521c10e8788e4eace1124543d87f13f22a51a2e2ee0aea38871222720fe988892da6689aa2e22a8e8448591151129882254747d4f0988da1064485122e4e88f93144c9908b0ee16722c2c93a4ac06b09c299131151649d10a4382748724a224af12a45cb1)
(k 8 18 0x510f622624a9690e0d62b92b11345c21caa825a439961ed6721a1ac5f0454568ee8991704952b23a45c8a90e659620cb16445517113063454770f63f859d3129a56ca792b06d24a4387b14f20d4705f07b12d4d42e8ee4449194747c0da4944289514748c8a8978f623a8b8d61224383591213a45c8306b13a254418be24627420c7b17d4c48a88944c1152646b0ee27447c4b12a5895e15e2b61064a83195e4e92129601289121c3b883274a303b9963f84391223e2422428a87b51cab88915c8f12b0ee21c8b)))
(br 88
(k 8 23 0x2c25a49524a4d51f11f5544853d27612347cb4a9e15e1cc9d81fcbb32c1026594615e5584a86b53d311ba01554c4449150e413881255751256a42f87108a91d05f4d4929462344b32c16703522a9894644c929962ec4688b1322c84c8951563590f09d17617d13a1f44284aaaa1e53111a44c51d2b27e6590f0989351651114708e1649a92f2264fc87a5a03c93a8a88d0b61b4164af24a4b44b2fc870a69961022142f9350d63749290eab8658af97621e04a8515d53111222c0a2af94d2fc2548d2ec4d48a8b222a5188f95abb88e82c97e29e2fcbb21c095534bb07e265571ba22212107e5d92a4d426abba7215e8a855c468a217e968794751310f1312ec2fc51ace1465691d4947708e8851122de9aa3e05107a4a88553464d2522a26a95a2e0da4941021541b46322cad1462648a88713513523425636aaa4544c99a21e44844c9691f12d4ac4b214a7)
(k 7 14 0x29a48cb493f0e61474ec978cd26201e8d68e8a3a1e0d617cad0c222244a3e2b967135031ab21b51d0564ad1222f902264234890989768882243b454a70224a38a711a4781304214c35a564385787f07f15cb381ac8d0c24388932c5342b435a3e1514fc3d92b1768e9250cb45517))))))
(br 134
(br 112
(k 5 9 0x14b0a10bd1dc15cad10e10e5fa7e12f1e54d0bb16727c21cbf13f25e4acaf22422531)
(br 102
(k 7 15 0xa127215a2f8438aba720ea4447913545ccb0ad29cab1120752564f8a70812444e447d592b44496e11f224b485cc988a32aeb48cb16e2ac57a560f22262fa989552245a4cb27c488c49252aa4d452c9f8be0f6b98aab0a2f24d49298d5a4495310a31962fa958b72268aa725e8db)
(br 137
(k 8 16 0x14244422414e4891a1025184895e08516a538ea057a823a95a2722341d44ac690c0a7240a6a0b52048928429c27ca317601d53965421d312d4428b4aca508508a723456c2853f2ce22d830755c5112dc28c204244554fc2fd4d22a4c40f24c4871732242dc5f922bc81ed3907b1121e434a7e29abba2e1221549884c446a722444e88b56c348e60af9124384fc7326213eaf942069224af0732b445c9c946c497a07b0752ae57ab60b51d4a717545c17aadb0a14e32c5daee1772245104498a3682f41dc7555c458a32ce0ea244b715f29c1dc5b8a216a0daa0a2e9f89f8910c55049293509fa822f4af12d27a5051105ba424bc969351f52313d03395ea0a2a648888c926a56cdb)
(k 7 20 0x4949797a59c910bd4ac5385e85ea5e2fc5395e98875192102ac824a204ac9229887511f1150979261b43d833a421225b87727a3a88a93918cc91355341dc242488a32dcbd0bd17e29cac90e16e4f8959b657a9e05595e2f5314442ac8d))))
(br 169
(br 112
(k 7 12 0x51d1f25a25a4842752b2244848f89091261cb38f613a47cb3ab605223caea9a0adaee254aa91e61d310988951b42f898ad228ead855d73262a68324af17644844ace16a2c49d8f63985789301dc931ec4796a16a4f8449762b481)
(br 95
(k 6 21 0x13a9891d14709d4c48784ea3a23865aee13a1b847ace19c122478ee45c23c28e9891d21cb39174941229884ea3a8f85789d12423e57947159139474872ce45cb105793a4c847448a622748b8ae26210e8e8ca36c5b8cd)
(br 101
(k 7 20 0x1110670794c4cd0ea10a12a16a558814c4246438ad2ce4845587707345428e3389f494cd1232624e9625241d4910a08518b19566696208726a589114ec4f42049c99a27d3112215646a56055ab29892b22e5542c82c5314e51d01cd310670be2444a8712accd0908cd4c4892922728e97a1151265888f16a48cdd0cd1262c42bc968488af4c46727619a8b8a39174751f08b92b4743c96711d4949e89f91527a5dcad9674ecc9)
(k 8 17 0x3248ea4a48c1a4478ab1210aa91e8e8a38b73348b93b454488b384096e4ec2255722ea685e51d48d2b27e0b488f16248c9ea9e57c9f93b2bcbb95956c4744845442bc96a42478cd0812dc9e89d4ac5593f162988988ee3742b29184fcaf4ec9e83b8388b728e534a4a3a8889f89fa764f49116948413f484aa9232bc4896753c2ce204b72222c44c8bb8254912dc888b11dc1dd1d0af17aa3a6213f2d22f82ac5e8f298856557262918498af1465645891216e2c4993351f))))
(br 176
(br 64
(k 8 23 0x5648890f1062dd3114e4b48a89122e016265ab22dd712ba98a3a59c4e44ed750bd05ba722ac6b06b18ab693b1352226599a139222314cd26a1a43348929a66531123324334db13b6244e49123a9588e93b26a4554900f69aa76222ac89ca625780fa58a72444c49491594c51d11d0892729897a11d1563145889a96517d390be9355a5310d20be2ac34ab218a3685b8b1224cd1832b22a25651d29264a3e15122e53c9893f4d43a82b549594448a4a2a07d4d44b5490ea2249c94244425a4c49513f2b245ca69412ce4c5353326242561ecaf27262d690da14f4e4afa2a224b104296e2ec28565122246568a708927c8d09511d47c2c8a136a2464fd352ce2928a89c9124c44d48ab125e85c5311352f412a66ad22928aaea13923e59ca491d5941953f03e96e3024fca115145c539674d43689faea224c90b3aca4749c899b0a1d4db44c214594bd272324274550852ec4fc7515a7084494915a2c4dd)
(br 85
(k 7 20 0x870f66596722a26a1394fc7929a1a51f09f02bd392c652c5b98b1165349694748d1f2e65248aa3a0cb22e29d1f23a9d80755a51126a13f61cab8a72be9194723a6688aa9232419a9fa7622211e8f8b72252b1492226e8b3829cb123a4e52b0b11162844e8af0af2544483c9228f88f05792a14e444578aa2448e99627210e27c5688f23a2447914b2ce32c892f531)
(k 8 21 0x5d44d4914c4149222cf857a3a5f93b0910891223491123a908579495d5472f451c95890a3a6488e9b625a28e8f8ad13f4c495856aaa7087088d12a314568bb0e132453cdb24627c4851d1baab8225312222346dace4781e48993e589170b12b20aa4683e93e45c1392c4a495955c958930bd51c25517222578ac91305882f4772b257a264ec4ac7355cb38a7a8e45cc902a92507904e254b12bcac90e2b62249c8ac8aca725889c8afab2445134c417a162988ee098ab25890e5346494725645ca4898a2a8e845d132760af44c9d8c51766494d0c92b28e85c5394c452c648bf24c224898c927c4e46491a48853c6495e2264491d36c4b42ec56aca19222432aaa262a385a4655d451c8992b23a3a9c24e8318db29a4ec448578db2746684391a4c44f8b129c2c427c349422b4b7)))
(br 183
(br 91
(k 6 19 0x4bc17a13517c5195e9891747ca58870ad0af09aab25d45f2541ad2b4744c44e412a8ea7e1b48889fa628f96d3346e8449312464ad250ae89899a4451f59cab0ee20ca78bf)
(br 78
(k 8 22 0xba8b10a482ad315644732c32c830af23c12a23a3a2eaa782c4af0ae36cbf51c8f85791f1422f436cbb44c2fc4ac4f8db23e4fc5f8ae0b84ac5f82fc378732e62395ea385f2b647c27095afe08e95e5e8db2fd870bd1bab382623f89525ea387b3842ae7091327ebb8708a78b3a764cc9a91527e2b453ca344c5251d113374c384fa621c236c8f09695e2928e9871c28f8bf03a95e1131962265f8fa17e32cad95e58843d49226488518ac95e648dd0a312a2c4e114b36d771dc14f4ac26aa492b16d4e448a2617e61c51d752965dc52513149312b384aad2988899571134e44c925474bd1871392b2146ada2626451c12a4949a94f475310994acb397e1134c4254af32cb109893e4acab11d36c8705a496ada4d51304d49c8c92f513524545551135cc4b56706d0ab2bccb03252d44c891134948a88991d4ad17)
(br 137
(k 3 5 0x15116a4c4658ad)
(br 59
(k 5 15 0x1c21c247452c9147c32c872f44ed5913e1c2649251b64784188f59cc3917)
(br 43
(k 6 17 0x8b99a1573343352b2623595b0cd21c19a5593125628ccb11f264262558af27c4188108f956478494af10e5f8ac99217e708db)
(k 8 22 0xa482fca589f2f4648e10be478cd32e028c8ea8e5e88e96a65cbb84a8a31b624cad8992bc8f162439870af0ec24647aae2ce2fc59d2b1623846483b0a783187b2fc8f0d611e6584f87623a648379c22c54730e2384ac36caf19a3854705791e439872ce4082bc8f1b665cad84749f931276a3a5613119cabaee61cb38921251474acb388e9b627c4891e324708ca11e324ab8b397a11c588a38db2bc15723c8765c21d771023991f22e2720c5a725dc4fd4917d1d0fe4ec578890ba89f9173349884893121c6b276958a4ab613f27c959970ea57c15a9882399a375472ee55c59c3585f0cd1baa3a4a15a19a438c915e0b82bd3b45c8f99625612b51c4723c09199a2fe98a5649443a8e45c2568bb2e0731ad6712329a196988be2926e8b3ab623c19a989172465dd1f19cab))))))
(br 190
(br 100
(k 6 13 0x13523a4ad3f09fa264747327444d5b1134543488e91e156384ac88f9592424ac979134fc12f55c9d1ec2d28faee117274978a72268a88a88e9564781dc1dc97aae4e88f25619c5b8a756caf)
(br 78
(k 8 18 0x1670bf224bd0e62acac88114e988db16219606b4e48703c8ee2ae9c96210e48821c488bf2ee5e9692b22b8449b629a4fd1714e8980cb4c4b113144cc4949256438911b68e84bc4e5251024892b23e5648888d16227210e5d91715a1cc2fc9114e898588aca6229c8f92b22e52448a3a2f89285f8ba94f21d470bf15c9d843aee1395dc7714f55c12d4e55744c27e89a2e2561642620924aa721e48723e0f249455d712b644c772c428e9895527c10e988b123a5644f9261122442246b0be23a8b9562b66d95e12d1122d5492564cc2eaa3a62131224a0b1247461c535574e4e1)
(br 112
(k 1 0 0x0)
(br 71
(k 5 12 0x27e8f898a562342d406a4a95e8e84a94e59cab0e611211d5fc9a8bd0d45646111d27c3b8a317e488db)
(br 57
(k 7 15 0x15a444ac8cb02f8958d61354ad390795643499a25648853a922b659d2511204aa623352b1694948895e3742044a8bc84fc5f4e49093b1692729886d3342c41c4538951e55908b97523a2f86d244484b39595243341ecaf1a42bc8947cab)
(k 8 22 0x98a8e2bc2f89890245c5b8a38a615e3580d61fa6245c51a5613e3b88317e29c1461e4952568e82f2b188aa3a4ec2b4322c5a4618548caaa3a0d23693b47c51cbc82f86d47c47d1732c2041428f93b09332c8882f86d29c794c46e95653c2c88933422458d692b24c4588cb44c01124fa62659255fc4ac9886b1122389893b21ead895ace2922f8a49ba5585d94e53c3b9130b720c5f90e08d4741968f8ad0671165383692614e9889893e11a4ac428832dc4499a2fc2b5131b62045702764c4bd334438892920d63346595e25647d1d16929cab0a717e224508af18a2f489a223282722f25ccaaa3a494908ada761b51f11d52432cb3816cbc93517d1f0da9889186d272958dd2ac4c4891251ba2243b94f25644c4093e36c91))))))
(br 71
(k 5 16 0x2d44944ac26447c929312ee57a8e2563396710e0b1a3e49490a8e4c4bba3a24a6eb16095474a72ac4e8e1)
(br 57
(k 6 14 0x284b48b3a4a0b74ed311962ae9189308e816853b1a14eb392313e9889d84e4cd4c48e96203ea3a59c6b09513229c348aba726693b122958928ab859c6b2564fd4716e6689593f16e8e8a4a2e2e69d84886d29d1f62cab)
(br 50
(k 6 16 0x4c4a894924a053a562562195b29224214627e5a49311a1a4cd11d2451f03351f2928e88715e2622bcbd5dc4c48ea4a3758b2ac2ac5ba6a23a648e1)
(br 78
(k 6 16 0x16749412a8ea3e5584f8ee10e9588314e1594744c8770c59564f8524cb1064ac5388915e4e5a70559964744187723ecc8bd4c427d4f17e196898e1)
(br 64
(k 6 14 0xb48b1196264aa94912627e0cb33421caf4c432d3b11f5248a84391f47406695e218b123e3591d4ac6e95613e2c4a489353c19a2d51320c244a7)
(br 43
(k 6 15 0x4742453114e5dc218ac93f2762d42d53108d13227e3aa3a8f9562143b88317ec585688d12221c65856942898e1)
(br 29
(k 7 12 0x888b193216e2e2889311624f8cb28e24c0914c419c17cb74744eca395e12232c928af45c5384984c88629c24c4c9620cb29d771ba02f8f29190f2d20fe4ca3e66b1655841899047caf0989966695b05f4ac2249102c499334a71bac5956248e1)
(br 36
(k 6 19 0x32c55cbf84fa224c4b71412b4a4823e5391d11221c19a2646b0fa2768f8894ac17c9108f9311acaf1bac584fc9894e2bd5b0b48950ea22448a4a2bc19ab88894c48f9652924d413e9891f44426266a3a4accb2ac648e1)
(k 8 21 0x1221a4989562923b8b7088a264184444693e5c4568cb0cb2c4a489907c2dc27d1101e49f32cb129219a112988668dd0910ce989964ac19a47c4c52b122225391ac5391d08e85f47cad8cb06d1960dc4389f8874c42543389324a1629891529ccd04897a5781fc47c5f3345796d28e12a9893b0a621c53a563c89582451d47c504bc82c541494cd1ba196246439690ad1ac5b84894e12295a623495606b07522a06e4a8a73340dd1d06d4ec6e95644c5f8830ee3144293223e1468e9921624444c8ac83a80f243a621a4cd2c48b9570cd10ca489123a08747429c2547905b95e4c8908d26693b1229585393f56c265770668be16e988919312bc45d3b05f24a53a3e1126e956e8b16116564a489113215a2265885a24c32c8b8672ce24423e59c6d22a224a71ba047c673358b1121f44589156c2452b2ac03)))))))))))))))
(br 112
(br 109
(k 7 19 0x10d12b145252185214872622524b846843a52b297e24c17ca712a17e929422661cc8e92d2ee234988368972642bc812b44f8a30ad14712b2bd3f2ee5a43d9921292bcad93a1251243989292954c9696215e12d4fc8e90f2265694f2a623ccf)
(br 134
(k 8 19 0x852bc9593d0c61924587719a3541dc55c5712623c5188708727c4b897897a265384f8f212627c354a312e29d2905d0a33243b95e1922bc2bc53912669422ae14558caa89499229d3f32c2565e95919e15e6592a25a32444c0ae6691212a67aae0cd2261dd575643343b88e14a2544fc5299a4c40d65799e538458cf0cf29cad8a559c29e5dd6714e3246706b06b29ca78674a42245e84849292f224cd12932c3492e5682ee25caf2ce5e83292a0854ac3d92512a234a48932e2508959aa05b4ac3189592a5284684594e19c5289489314a4b95a11a294569765f84cc5d8ae08352cab92d2664385d88717e9793f0458bb21c4789d32e484485571469584595a15a08152c8917e14a204a28bf4aca70538a512c4e8204539464182a8812ec29c6b1925cc204ad59c19e2f4ad25cb9)
(br 94
(k 8 20 0x25e0935245d897192948a4a26147614b693f4b44b49496d162958b2a8228e21c335451292946aa6215b3244c43984bab659c890974a455cb3a9213e95a4a1122522247713e11c3384794a59c4a497089162a395a075093524589425a44e91d2422249504b84394a11e5791224a3c828c5091e2b4b58d62d6294256494a115e28c569310ad1ad8704394a2b5771492561d51112e9484b88918425c4a9aa0d54a4b10891aa11d164a491e14f43c2d47724a9483c92925c932fc59c888a981cd5351d3109fa5256822698912aa89495b0f255d2513b13f4a45696909faee5e53157428cc909112d59c2745d89f44c51c94857284584a308794a28cbf524494494ad2629099608893a28e8e92125c1c421e4394a1ecbf14215a23c4a8bf11d21caf04192e4845f8af1ac25ca313112b13f23a4ba8e4a49085d2c4b9)
(br 144
(k 7 18 0x59c5f8a494e08909d8b65294e28c3e88712e5c82b52914e5f4aa8ea052a765385692e59c4385c8e624d250cb02245792e474958bf07611c6f0971745297211e338a725416a12b16ca512e5c8539961d409129ccf15355cad06513254c568cd05d99e5a833cb523c3aaaa0b95545398525429c2e4cb15e2b410e294b92d53120412e24a44931089254204cf2b454ccb14e3b8b38568b132c9f)
(k 8 22 0xa69160a15744fad206a91622a62053aba5d8b511e2524c4ad1572225c8af17e5286a95d32627c294294b9162354648cd16a2bc478ab95a1125fb0a2c84582b84517e20c4793d0b926209ca724ac2858aba14a568c613d13eb494d09f1aa2d456a623b85c85f24a2b5710b515e32415c4bc5294e5c8cd2042844f8ad1721724b45788911e439571b44f456815a5852b2b6949551654f48b04fa5255caa90202e48b29d2b4c459ccb12f44c2d4568cf17e2e52d0528c928a2748b2ba1b43b88119a32c9e8af16717e2bca116a8885156329e8fa7e28e02e9625f8a513e32420cb515e10e5c84595a95881196a989785f93d0b90d52fd470b9204ab8c916a958af1961dd4905282954511e568a115e2745882bc872e42c4b50a127d2b22649495)))))
(br 100
(br 101
(br 134
(k 7 19 0x9189123e4fc28c3b91710212e2be3b851a92579390a750545045ca35145e94a0774fd2112323e0d29996701d44887d14e2e44b0ad1bc9e92e2043189f06d102c18578bd13e3ba7e246b88919452b215a2041d4770c52aa1d4a28a2a5a204349590bd504974fc145615114cc1a4a0aae27ebb8a2a92af82f49593309f97aa492e5a44f94116a2ec4fcac84ba825784e8910ad504a545d13)
(br 137
(k 7 19 0x27e112518524af2041dd770af06b0963b92e2ec528568538588fa246454ad07b3149d11711710229c4f0af28c56840962a289f91e4f82b451a7e59c4fc9a8224b915aaa84498a2aa5c5230bb2d48108123d210a324655c5685714a2ce2dea79610810284691ac2987b18a5c84493a2ee27eaf844a224856712c1cc1647b0fc1212b44b1dc0e64e8c50a617d2b15f15c970a092e2721721cd3f0ee0be528968b8bb09727cbd)
(k 8 19 0x4a408257a764d4be95548445d6712258c2d25789151425ca78a29110c653d670ab51c488224a529e9097a13b1028ba3a12e12959cb90ae58c1fd1d15e2ce3b8a70628ad0ca408b508108154cbe92913b2525c95b0c54745595e4542ac8e92d2f429e5e94a9088a8b38af295174ac4544ec5548e8b9484810af27c529622d24842b415c892465c85329e47448ab211509128a28a9493e4845ca569e8308a11352c4504588ee12e8e8911152e41465ca4224212128c8a8a528a5c8b08e64744897a2564a45284b97a9185c93b24214a3989156d25)))
(br 98
(br 137
(k 8 17 0xbd25c0ae42a562565381114fca72722724b93e12e27d4913f039a924b92b1465ea8a0bd12b44419e5e89d12b445492b22924092eb781f45892e29cdb0ce0458d24bc2b444a8a14c9d13f23a32845aee13a284a545c9085396722e11e256208531124b88b89712114c4782952b22a564a722c2ca908c29165e453c4592d55422d451712b25153d1b44b412ebea568888b8959151a14949689692b4e41053f12b45c4ac8ba422422448925cbd2e42049691727a6a85285e8918ea5d8ad19e0ea6184092b13e578a303f05046d57c6d89f1025086323e17328418caf1113469585795ab881b4b915e2681f84095e678a489793f53c66c891215cc9c8c692d5046dc14c4b4444fd851a34acbd25c2bca58a123e30a3284f8968ea9e896a560812e44884092eb88348af12d47ca595a15a47c2b5771411645246509f4f4cf29c2b25789f14a57cab94b14222c4886184b94a2ed771890ad5053f45d0d)
(br 143
(br 94
(k 6 12 0x16714a4a44888b94715b2923c85c91d4e54b11d2764ad1105c87722e518ba0338be888812e24eca78691229785c52f2bc14417c5c8af22e9d89112f0a54ed732aa4b521)
(k 8 18 0x619671492942c4538b94a428408f2953b0ca948570b287d4ecb912d66424d530539721dc614c3126ac84ed5b0578771654ed5925a5c89d8b9296948b29552440ee2e4174b10a64b986408969aa9091d05dc974e45249e8b14fc4748b09c95e67828d2d1b415e15e15e5c96212e97a724081dc9d8b899e5c8d548452c4e420d3f19eac8a5a3a245290830c22c49094a8b82cead97d2aa54ca493f4ecbb94523a888908b881b571075142495212925796153c146274771bc4982bd6924613915b4fcb9292ac94b2042b25c8d214e4588b844a225a4b08b0ab215ea4a8a1576a4a493922e172949610f256453d212944a45c8208b9484a497d14a0cc5194b28a4881dd2107759c529231591464b8204753062e89fa2e14645d2f30d0d))
(k 8 23 0x8b85c89914a908578b91862049e88b27e36c0bb8ad1dca586308e47847ace618cf13e0bd1425c92e2663384fd5b2e61ac05c2c8f21729e95e0ce55c8312124a17c4187914b19ca28a329497a1aa78494b91210408eaa28348be9251212049795e1aa50897926a78ac91629eb382bca0a9e0754bd452950d10d27c6d94e029eadac29087723c8ba760db29c29e6d91e27ebf853ae65245e91747453c2848893d22e8684a54f2bc53cb90fa11130c9092f1624894906d85796f5a42c51553c91a4a29e29e4e4a092122e928bd0c34356d04bd4f30d810b12e24e4a48a4a522645e9171251f42949114e27a434af055c8ba52929612725ca8a0a725c1bd5b2de10c2888922a22a3b83b97a45d3b0db4752b)))
(br 92
(br 134
(br 136
(k 7 16 0x4b97311208929c57822c8915451822c1b4cf17a4486781f4450d6cb8a32e63b93aa2829c478912e625c7d4f427a5389e92e52825cc28a656ca993f11e28c8f94b12f4f5350b730c13f44c9a8aa2ae529532da958b9833c5388aa299a13a29cb5)
(br 72
(k 6 15 0x3dab64bc9588915b25e4ac9ea42296485231774cca282524eab61ac5386a9129c814e45d774d4ac88927a5149492508d19a918ad977484484949aa4b8a293d1394ac1346a9291122f41acb54841aca106b30d3f)
(k 8 20 0x18913913914e2ac519124ac550c21125a828c614d46a8334a7897a2629c6aa72272aca2a59456c5191525617453d2f0b522a66a5215a29c518929450d24b83092956451428a3b92e9c84696a48c6a84b80ee5aa9e30aac8bd256334baa52246d08a4aca5546a9452044eae219a22625a5e8ab22e0aeb992314f47c5514f09413a9cae20aa22a9aa561354e5690b98a79395c42a87725c8a92349414e0ab4accd45412e48d714952927a35444c2e94a5083e84e51f0ee4b414e6cc5557759c4488f15e15ead8aa98b47d3f0aaa7ea992315b52d5911f4ac1a92bca48a114a948b88d211e0af12c0fca11aa53abe0d625c7b1690d54a51f1772dc29414a9f92311f4bca4ab205929d8533d4f08f86b53c5d98625a23e2aac695718315524a294cf224525155649e84fcadaaa2b6a494b24a27e9692b27ab28929655c51304792b14a4b8b8a5a25a4a51f2f521)))
(br 137
(br 94
(k 8 17 0x45c4e813a8ba725c4b38268bca729f83c84130a59c445554d44ac610289732561dc4483cac22aa208348412849d5249092e0f62e63b84b48baaa13f20d1f2242c88a897284b719f28c07b59c9c91528c1d88b04893915d570630f610a27eaf8455395dc97aa208420856c7b28424a28935042104958ae03b1549114b0532c2aa9852a222448c449852145554544497053cadb364fc9714655d210a111f25cb393309292ea58c2aaa2e69593f22a09c8a29f89aa56918a7a420ad1543b89f90a4941649aa569696e29213f1cc2e92e4e45148916e8b8d60d615a4787b13a29441830853d212e615eb08d62724b4b088522e3b856d612a262d490a506b4842889093328a55428ace4e45313f2ce478525211040c22a84ea4a2157115508526444922132408448b09735544bc9fb0a1351125c59c8f89c93512224251517554c284ba4a0aabc8aa88fac28881cc3b10613a3b95509e4fc515170854b5492dccf)
(br 139
(k 8 18 0x3b82bd3519d5c4418fa122bc83b86226a5089f89a9162251f0cf112278448545550711128f8448fa3b8388da23e2243688515e4bc3c8a32441dca15242741424eb4e1165d8b51645246783b8348774e44292e2921dc4f0971642346d1ac1dc678264611391163889114a4b8459620de368c318c5844b88f98933c509710cf145224c68615242b4aa9624748109d02b45789d27a2653912e2147733c4e4bb91608a5248915526a3689e8775a4529515642c44583b83588b154328811aa2d53f0aaaee14c890b10da2244cad22ec15a4b8991062aa5799e29521)
(k 8 17 0x25c2244ed61095111552f213a5b8a75241ac478a2c285389cb6e29458458885222ab9974b42c44283c93914a53ca4ac23e825c7709fa5a2c44b11e0a22b9422fa5449aace12d1542b53b0fa55c3341e4ad18c2281d8448fa3286795b2d431663cab8a11551953f29e19e9993b57c62c9906795b17655cb507d2b63291d5240a6aa95f45418c29d4935429c1ac2385291e2e28f91118c3b8928770b45089da92222aa816ca712e3e814d551422768f89687d57c3f066ab64c9162aa47c2952d4f521)))
(k 4 13 0x48411f29c13c991422c4b895f22e9092b204b693d)))
(br 146
(k 7 18 0xa282f8a294f5a4a104692e4795e2ec3d8cf08f30c8e81421128fb0a24245438971142142a099329289852a8a1f433425d1314e47caf0518998ee27d130af19a8f83991e2265299e23e16129e8994b505230a530d0d025caf95728259c9192b44c6d92f4344ac8f8bd05119e898a553c2ae24c33d1f1dc5599a0978a329444c550288ee47ccd434b68af8db53c4343a83f1563e9162466193b56cad)
(br 86
(br 97
(k 6 13 0xbe51417ca2a460ea898145134544546d84588f44d7705851f2960cd1469fade5dc5f0a223e5246d2e68b84a4a08eab38519132950d)
(br 157
(k 1 0 0x0)
(br 134
(br 137
(k 8 19 0x3983e88b8350c62f53508a2b60fa9c8ea25647d4512d1354e58525c25a8f93307d4e42a85f07d2c24b49c8d22f4cf08f92f2be4f43899e2ae4e4970a722e57cab8a1524af1450652724d4a14fc4ac564b995e8a89c92b25e4d4cd02f88f184524a715e284a5246157256aa8968691631b4919812729a810d8d2d41d445d355144d45ea2a12e23c33c2f497104538368e2284a50750cf1cc6f09a96129cbf891a9e10629d2f13f04133cb708919e25eb9a2e2aa2d5572bc56d4b0a7a8a58c9994b2be4fc4088b16e59c8b957335410690a72bc55c770db11617f6d4335652eab8834a7e3a8a094914f5c5671712ae28827e1395e284c0825d3d2660f47d18714c528b08af2823484fc754b4a482bc5714215e3b8db56d5f1832ca52c60d3d47c29448d8114622a224af0a5144bd13314f5049c9650bd14e9f9772ce2b6a481a47327a12e52857a6648d2d0a7aaa4e51f33d21)
(k 7 19 0xa089e891853a72518db06b5cc4ac9791524630e12521123256484750db24248c4991e13e508978a12925f51f0aa94117c4196ea795e0751171acaf2c625257c5591728457c9489f95e5149c84fd4f2822b6948a7aee282b193928aab9351294bc3885954f2828a81a4ada4215724d4148c57c9194126a958acace5388b8c18a153ca2923139121584c092f28a48c9a93d5642b25954b4a45847147ccd))
(k 6 12 0x157066a8e9f81d4cd09f95ea292e95977096a7e53852d3f474334cf0525674fc3284b53f5bc508b0b165f41b425a9f91d26653c97112a283996f11ebb89092d33d13))))
(k 7 21 0x2bc44c4a46a94e22c9689d11228c3347312616514712d4fc44a8a3352b29e4d414e4b4a7a7e99895a2e0d220521053a8a142a7a5257867857a528e827497162618539766d8538af27c5e91f04894e2ac5d94511e2f427a504a2a564cca989ea4614244ccd0cd4fc8b92f1235643351f14f20caf14a30d0d))))))
(br 92
(br 110
(k 2 3 0x55448931)
(br 106
(br 144
(k 8 19 0x1691714f4579731674b49993529623ca4809658a56122b882049aae64b5b929232ab4a621422d58114b2e657d7704a95e52c3bab22e64d4a394b246a782044ac874c4ac840a261dcb890d19e2f44a8a38fe418a485f4a72a6988ba92248c9a8b894f0875f48ba8e058a561fc5a8914c455d13654948a3ab22c829a988b9a6651d490998bea8e2fa5854b14b534b8a6230c2464a90d5645a8774b42664c4690692d54f04926244c3695e16151cb295718b564a5a3e5d8ce88f1495e44fc9514b3142540ee1e94f16aa4a622f21791a4cea923142d91612a2b234ea38a894748c5452b27e98852531132da8a4b1a4a44c49f98a2be51c4c54d27e55d8b05249922c194a516abca5a1562c4628912f51d)
(k 8 24 0x5a457cbb1592442452309a99a17a5948f9572daa29494ac19a959174742ec5c55923a9685251d0c51630a887a2c49514d5c4255451130b10f4810bf14e2584a9062be204594b4a988984492aa48254b115e3b8b50a70b11646289129250a5628ece9811471471474d5732de58c51d2315153cac85faa6524a5a3e01644491618a8ea5a9584a9062bcce91f12252d3f0bf06791621c669060f45084c8b22bc16925c4aa3a51c5096225a55814414535246c88508baa461e9225e82962acbb4b46753f22a48c4885452d4ac244bd43531))
(br 98
(br 94
(k 8 22 0x18c288ab8919228684848b90d30a29891a9e6586591219411e8694b23a3b85084b4a324a484ab8af20c08520d2f0b9a62b39112422464852525c16922243ace61ca4895167004ab3a9e4392e988c387e2c4ab93904b9574b52132c26211121d6716225a909961ac458c315ea38519250a332c4292f15c09449490ac2474878418862148f16745c10eb384892a484589251dd2b1312922949c8b784ba5628e968988ee2469491728c23c204770225470f60fc518912969885923a4b8c8a2e4a812e9582bd2b5c4a79069782f8a32c20a23ba2203b23a43c770cb4e425d2b22e51cb10a394b12b4b4d0a62594949111732d29da428f867455c834e45241022c8a4ae648d3919445c4b08889da6232a3a1042768e94b4842849108b11e1065791227214ab7a9e2b62b6a68a6a5a15f13b4fca492e9885915504b962ab92f11e53d39041a5a909174ad13)
(k 8 18 0x14290821c8109592e21d1143425c20c8f2948e845a4a23a4349505a90229490a2e0972044589509d92e52852a2e8985cc17c44a3e1dc44d3d4e49283b83b88b1e447ca71292e2139564b8aaa2c9470ac9229291d09532c96a4243c5549688e92d01e8a15f5111221f4909162d24a84b92d1212620764b9290de4584598628c5784892a8f8949214944c4889292ce51ccb050a52585174acb1121226254458b106192e45c7714e4c84a820458a7207722c62c4192e4b52111744c2c45f0974351f08921c4a43b93d24a22244d21111434af09ca1a5548991d21e5cc4351f29c0774851f2ae29c8f12110d14b21a2425394947d3912221a8991d53ccf))
(br 94
(br 134
(br 86
(k 7 17 0x4c49a93909548433c8a8895ac44c619292962428f8cb17e22cb5aee12d4c44587211a2583f8510be17e448cf146918ee10a0c2262a8a46524aa93911a2620955446788d14535091898a6a31891a522ac910610fe528410551312aa9183094a908a8a8a4b84fc4d4aa8a54e453d31544a483922a12b4c45f54f2242fd2912d514b712b1631514d494a7251517)
(br 149
(k 8 17 0x5314612eaf82b94214657d232661468a8b38b71692842dc512a21424d5390a31c44c51113f2b648c8a93144c9d09a94527e5a4971354a44452313f2be2a24a9354c44a4b99354546b13508526a98939102294610810c309721ca10872bc20444ca11734c4b71510b74c4a503f9352c6a89312528884e4a11395443888894a0c6294888b390e98894a2e4e84e82622e93a205351463090615e2dc8f91216b25a4fca88611022558d14f47c44a4212d4c48889496d25a51410a2955f10e988fe2629c88913111f19a4b93911a1e4888a793125a438d629e4a444898abe47c8b8b18cd2629c898a225f84fd3918757c4b5232e227e98a260fe47c4c4a795723e219254844b05112f09557c2fc7f15f5bc26a88aaa4b89d05f12e5153f0b7851222c38bf242274ab8b748c2148908545c91)
(k 8 17 0x32ca78509310954fc1551122a2625297e12e07710e5faee4783f8274551dc52814aa88a113a8b9710814bc531554542e2a489aaa22bcaaa9e89812f26a5349faaa89a224a4a785122e07711288b0a22222ea897e12e5bc544294892dcb192d17126616f47d5715752c1dd3544c47c16f44d4f30a3b88f912c38a597118725e9a8a626a2049f91f1428b8a791e32c4fc11a2898b10e2dd510c25c49097e9c8274b392d1124389716e56c57d1316732d3120c53c1acbf0bf0b714c0ec5f8a7ace14c53c94a7e3592e13f0fe5f8ae0af1344284aaa20aab29291dc28c5f848d71252508c22ae53c3b82f97e16e1dcaaa464e89c888829554288888f24485354b2ee5544957345c91)))
(br 137
(br 136
(k 7 18 0xbf09a8ee2dc5508a2942746501caf2112aa8555671164e85cca59334d429244a5ea885294b09d4d53920c734ce89a93928a4ec9192f2ce584abaaa0f621444a7e26a289220914d49689a8a52fd2105153f25a4e45293133265455575274b098d155544555211620bf4fd354740b24b88d0b12644784c56713929a4c43b02e93925cbf24625e59c6d0b712e5bd2d55416e4489893a284a51554d52b)
(br 144
(k 8 17 0x29607752c9993b16e554b893506798d112b0a7e524ad06b15b06b4fd672921251ad9716295806b65c9757d1d0a12ce102584918a7a6a62cbe92e15f5dc5715e095aceaf8ad26a5dd2d09690653c1ad1d15a4acb70ec57ca582952b61ccb8988a50c321d3f07f2dc1125b8528b125d1f2fc2c2ba9952ca1124ac6523e2ca5ac91aaa2ca92aae2c21611629f848912aa826a9faaa2b5391612ca4192514a16529652452ac25acb3856a664ec59441a5a6782c41845892a2be3faaa2aabf841a922954d13f13f2eeaa98b47517)
(br 156
(k 8 16 0x5b8b08995dc2dcc3a5e1321328f8bba3a919331734eca5856caaa3e4ecb9865cb752c99a920a52fcbd88910643852d1d29a2d6be85b8a8b0e4945dd1f2de2f2a59610a494b5dc8a94219e16ea6aaa2ee43a6aa78ad94f12d5244b49aac261c2c2a5a6211215eb0a4602eadebe82c4bf4d42b48112f4b4244b75553f01748f2965e58517b5544b52324aab8c395b2aa2e62fa5b830e5f92e225554bc4b57f11e11561d4f05e58d24a5852d15b55456d6f05f45915a57a46aba5630a1944bcb796515a4fc95a6a27652cb9ac227e6b425a9a82eae612aa69655e47b08f92a4492528a0ad07c2998b33c09d1dc1fcbf5dc1dc2745318667864443afa234bb91213a4ac4c8cf112a68244970b2224b10972e631227e58af2224224cf0895344c83290220ca28f6aa8ab8a11732eeb085929517)
(k 7 14 0x618a315e408958ba48c15a919674d430eaf93526648ca585f59d2962453f29212b57d2d1355dc2569fa3a438bb8a2a5e106a491525a4cca5852abe26a8e8475550ba29456a7e0aa88559c2de9db0e2fa8aabe06b112bea5e2949a9234ac9705923e2b45dcb99231554bc4bd6713b4ad5122a4cca58b09550516153f12b4b4b7))))
(br 101
(k 8 20 0x2a22a64d44d4319531212eab99a32b619f24425cad0a343d6723aa38774c49491714f5a48a82fd31272484a509c92e262a387748c087274514bf59c0a114a4b86359c2b8ab0b4ace51843821d9f06306912d6708730258d872e64e97e98808567cbf146a399132e55d491174e466847a422420a121c3688912a5e4cd05719a4845f8518cd2422fc8751c3b803d21cbf21e988c88a294f4c48799a1023b9570a397e90b0e0b257c36921028c5510a2fd3124a4544552112c10e988c623c25cab59c7f0631460851ab454224950254ec55a624b48712514228d2127255c8b9629588e89d09d04e90ea38894c42beb389695551c44a7617e5896309722a4d4774441064b84484188d0f6334528ad0690ad1fca30bf25a908909124b84b826ab197e4ec7f22e2395712c12c4c454d7723a5bcad93b06b334971470974ac8b94655c5707b13a28c8f08f1463183f85691d2764b8908ae23a8b90f2ad1f)
(br 152
(k 8 21 0xdc823d4f1470d628c4b0632bccb856d4926a61851c4b15e58c619d761c47090a8e2bdbf06e15348c4489a93f4748791127221e2eaee4bc28e3687b14718612c5189295e4e9290c214a1ecc38fe06351c8915c2a23583592504ebe81393a3344482fa4d4bbad252d4727228e5455513547429e4194a106928962b6096358660d620c4587b6fc1ec19a5e2560b4a9e95a8e52c9f848aee61820c4b0c644412cb10c21ec3f02445d2bc618473224bccb83faee2a29c88915c2ee358318fe0c65ccad8ee59c9588317730c20c3f0dc970590f6106358ad0a792e1dc4888b045a564e89588b0ec1ac8306562c4b08b0961183c89d28a0ca28c7f0972b428ca512a244370a78b186e4187b0ad1325341eca52aa25911224b7)
(k 8 20 0x272a28918419454e57d123214529750b6a72b28284a894712c4e44a92225287a9a0c332253c4d33e545350a510f5152d04a9354e4528714745b5110145474448b71ad3f2564e49aa225b4b48bb99a112b1857a9eaa829e9aa5259ca39174944e44752b14523a9a8a2a221554fd970a7a52b389a92b2cea38a689ca3a8bac229643c8894714b22251c6b17727e534a39514e45442951147454488912a482b64b9692a62949f92b1355544d5612961692dd290ad1dd4f0a562d21)))))
(k 8 19 0x13b14226a554489250291423ba4214288a2651c5588708e84389714223a45a725892945c5f82b4814340a2458af1961168b8ab12349425c558a72224a51f17e46810a8b8a744c99065902474958992544544fc2244a91f2629c89193922ea884a9314ac25c9a889262262959164351308f9029484d44ed1d11512a4c84088d22e5887d44d210468b122ca70468484950954ac8b9292648ea3e434bf04ad1322c4e495a1a43d112dc4d488825c4084b92a1fd3910659c13515e4aa725b80ec4ed171dc4ec950488ad45d1f4842bd0d222898871561064588688d4941a44352129ccf)))))
(br 136
(br 110
(k 6 16 0x508988a49294f49f09783a96e32c2dc7f1863143149112f2c44485893d5fc11250a1a4f8ac92f26216e86aaa18645a262c64a55b)
(br 98
(k 8 18 0x1291852c25ccc32aa54c256256284c34a48e84a4b15f42fd5328a45845a922aa6784c87712b4bc28d4b04b92330c294244a304898650a625f852a420825784c84b97e8e849899142102488bf2c4bd0409470a393eb086d4aca28771610a5044a62b3858aea9597a6584a45898b2a695a7a2de2ae244bc8990ab90e0592744f91d122346a292ea48a4ace5e8a29162c4264514284bf13a09f2752b0479324484b957244bd06b17e2444093d01f93a16445a56618539629f92144c2fc2049706913eb38be9292f45043494a2d444c94849a3e18725c8fa7225e25c44ccb93f04ba5e58caf90e9c929089872585312f405f4fc9190e47c528d25088f8a5050a6248912186186b185f973097a265e8cb17347d3911f22447cbb5dc0968654e4a12922bcc2a26ab8a719e868bb898858a5656ccd11e2ec5f82645fa66132958af9762c51313130c5644ad49474db)
(k 8 17 0x9f21a6587714e22c4c48f88f93f05f2fc5089f186869220b743440a260578a75952b1062dcdb0cb026a3c840929284cb27c8988b0e69591f2c44c88697128e0b7244294274890594357715e27e2f89590e14a3288692b30d31145252668b0a3a0595e49c84489a2643884491e10e25c22c89275130b521a07916a17e44a6225ca52424d44c54511f2524e4cd23a14604d4349710e2ee25c5197e899961121968991f12e58828a6594a0a51940ea2249113f07513a488a54e4bf087205132c613944c730b9a2661c44c52a6251c43a760a522665c14a98955226b388985f9132943aada10e44d6332d2b06517e20c3b85e49c9561969496d4ac8989933412e9489d14551c4386730c0aa4887526a196528af8449394fd1304399ab18a493951444c4c54919a9783b98655d0d284bd)))
(br 110
(k 5 10 0x6585a53506d494918998c50b7265132524f89aaa622d31)
(br 88
(br 106
(k 7 18 0x23a23a958aa8c517e6d8458db28440951081097038a3a244449132fc26859113284bd0a14d421ca70a136caca621512e62562bc991122e2c2857af659ca993f0cf4d4474898a10c2264bd12b1328f89aab29892a12915e62a2e04c91f2543e93d29c16a1422bc47246988b48fa244529592fc2f47925216929c458bb17aa788e9130a78b21dc53d3f56444c9914a2269888ea526284aca133521)
(br 137
(k 5 9 0x25636c5e8cb2b22d219a9c89f89c9b64d45ea8a5648117e13f4e49d)
(br 95
(k 5 14 0x25c388930ee2bc22e4849f92b30c5e81b44845e86722e6289218a8e8a747c24a45cc514e5788714a948cb)
(br 98
(k 8 21 0x2420972726d85a4bd2424e4aca3e3b9470d621c4aca718b24a14a2626d829c989b630c4c889116244918a51241bc52a7613e5789197a95830c24c48cc32f4538ee0e61161cc578ee9584ac2494e2991747c1cc2bc6197a4949e91726236c5f0db0249b69592d1ad2912b090a4a4985ea8a0488af27d2b12621c8b91f4a4cb11d0c307715a225210908ee1224ba5222c4a8cb0af29c25c25caa86728e9084b91629c4aa720910a54514b03ba5a948af1395ccaaa2e8f86192d23a2544f89105085a49f0f24e53125228a4a91714e5789123a0f22425784fa5245ca532c1292956924214a44894a728f86b4ac81)
(k 7 16 0x9892909ca6215644922097284a693f10209185088115a9593e167494bd32c1022bc2b4cb4ac7713f2563326595d26a22c5594e9482aca10ee4f45683988e956958659029085584ecab2722245688b132052a7265902958770ab29c2f45d49a9154ad294c4cd03349497a0224ab2446697a9893d32c5396a1294c415e90898894956484bd1211b4cd12a29d1f)))))
(br 144
(br 90
(k 6 18 0x4a45f830c5283499a44cbd2ae8688696e27c6d94229c10236ca70f223c2f4bf23a6a82fc9d8db0499232f4578a52ae29c5ba1a4a4a119e44851c6d87711e6a932129284ad0a1252628ab)
(br 68
(k 7 20 0x8112b0814c48aaa6658ab024ca52fc408898e68688984ed53113434b5b126297a0e646862a8219694942564314899322bc0e6161494aa92e5e89f12228c5289514e2b4678b711f2fc8984e42fd292845787510228c4f89514e2b4678b72b25050d18a264cd)
(k 8 21 0x1aa2645244c8569863b98a44c348498c53344a52d0692bc2ca4a54f09736c292a0830236c8f923122948164972942954930c3ca9e8689914d4eca98a58bf82265f94730d1f0c549440ac223e12e5dd3907716b4e44392d3628989cada272b48314674a447caf96b2460a51269c86930c2d69c8b71e49497e8686549710e6595308b8339968f82c252a3e21c9a97d2a64784a465949314c58b72fa54d2b0ee44d3b2f447cab02044789ca26be85295622a32a2a68aa724950d091047c91314bca725548a83481e4c5584a388115661862ad2b897a18a4c83c8bf4d53109c8ada525f8a722623e4c42956d0da1532564353912b4a44351311f4c4bd09529c2c996093434c30bf23e2529c93b2624948985d314256949b6264cd095a262ac578628a388330c29d132644882f44787727a2bcb4a26122628d48a55dc7911317a2bc61a9213266929354a1)))
(k 7 18 0x27c5b99a56c4386788d26a2dd13056a565182443a825c67a9e0d2668a14a433c8ea26628b713215a4494e23a5f84c91d2ec13214e2962051d03ba96b393321e4ac5091328ea498a22696a620751730478bf59d491264b4bba621321322052925c8e98a61827a4c5130914744992929c508226509225944991d2fc28a50986334d516121a0ee1a52914e474af)))))))))
(br 141
(k 1 0 0x0)
(br 138
(k 1 0 0x0)
(br 112
(br 144
(br 110
(k 1 0 0x0)
(br 134
(br 103
(k 8 19 0x9d8c12d65245f88715719a2ec4b89685d81dd7714e57a9a568750899672fe11e5389f2b42b4cd0412743344d29215a388568568b24485289d1125ca220af534950bba2229c5c8cd162294468951825fa7e4942ce3385792e13b25cbf09715ed182b4972ae2188714e12e1524ac5c89715e1928889597612e13aa28a28da1025295a1114acbf16b15e4aaee12a55c4305c172194a7889294294bf06712e29cad12d0d24685692a17b0971769f95a27c9295e2c8958ad2c52f)
(br 147
(k 8 15 0x12b27e2b24a42eca917229aaa8529594bc0da9f992568a68771a32b41624f98f4949e9961462b44fc5694a29a659a20564ad4ad4d25e32d57025489494324958b913a478668e2534276a68a695e27c9f8ad94d0b6979312b42bc4994a2762b49284486495a33452926608528b116b25e27c5795a14a9e9965382e4952aa27e0b1534952d24c4b299605c92907b2254d2564a9820b926265949322555450ea2d632a595630ad6342bd2b0ad55432ca32945d4b289f94932c3a89faaabf859d4527e53ca58a6a921bcac8529594ec4c4af4bc5345e89716229a524cb0a317613e65a620b5b0e2589306f1a45295a0b90f249849a9232c1a4b1149294c1494bf)
(br 79
(k 7 17 0x1762a4cb4fc338a68a713b12e2c45b4439551769fa5e1d597197232254a692f6dc14e0a7444a6b164ec618870ad4ccb49631469face0ce59d252fc32c494438772be32cb386084495a5382d0cb25e5897ec38a685f94623d4f)
(k 8 17 0x15a5c46592e0a92b4a705f5fc6485d8a917a2e44a8538ea2b256cad0da55c2b4c91b93453f05ea3219228c8929e3444f09704f12a294a719c4445d8cb12d4cc13cabaf6494b890e2ae2ae2948f17713b14a5395a0ce518368890b9444874ac2765692b2ce14b28ca71810b12ec57c1492ec48ac6d39870beb59962ee18759ca4b1a077196c399709759c2b45294eaa8aaafe02b2aa53a56888444ba84baaa65865a9a1d44a88f2564380f624487554568bb9760ea0af1b5851555ac554578ce0b1564b58bd5c44089f8618ce2049102f9822b4659672ec970874ac2b4519710a50725c4a5a7615a5d82ecc112a334548751162e246aee03b32c9584a95a5884457130c4394e978a48978bd25c4387753cbf))))
(br 102
(br 162
(br 95
(k 6 16 0xc491210eac8590c15e4b69551551c432c578f64c4564ad0ad24c8884b45accb2b44a8691310775548929a5640eaaa893a7a3265b45b465a6223e67a2e9c8b3a2240815a9c8aa93916a4c9592224092517a2b919)
(br 83
(k 8 19 0x398398894f4989252b42c83a844823e9c99e0e25288911f534ad1cc1f8499821862aa324b895a23e60a5e0591321c4a510f24c4388d32c324a32542321c43489d304518528932b48b17723e11f55c22467ad612aa6826461a3e9295a0ec495111463b86589d03a8e6114a914a1c4490a509532c2a5312321c424c658ee53412a568a51121c52509314a45822c3f94a62c418890892323a8a90de6082ca223284e44e4c116a0fd1f25e33c47c568a34944e511056aae4c41f8cb1dc57)
(k 8 24 0x29424a1ec9e91246412e4492a21e37893852a2e3583ba7e262112529765784497a15e3f819e49465a2e4ec2548ba7e4bc1cc4e89347c0ee32d172645292e20c618bb14615c25e929160ae2da6188932256c9f91712a40892a4e11725c6588312628c459671fc32c22e3789314a19e4c92a27223e928cb2a41cc528654bc0ca8b83292a9382943da2e2a45908b8e611c248771b432c57052a7220cc883488927e4a95b13f4442254d0a695b262969960ee124a68cb49c812bc0398ae54c53d17204af14615e54829e8b95e3796724e15e0af33d3924a28c204cb2223247708b95e1bcc312722e4985781b51f22eab9671fd0f2b427e2c9270772ec87)))
(k 8 23 0x8e820456a7a2322b496ad65788711d33c2bc19e4a95aa686798218630455c55d4d0ac528cb29c32c439a210f4e48b8c114a32ca316d4440772d44a9325a4aa9191a229c27a4088721e33c688a70a70a745caf4e44fc4e8968b212e8f8a732c27a5689e99609d4f4c1232ab84f4bf21e8892508faae15a24a18c5a8bb0ea2c460911089132444a547c45d3f29c1f87b0af0596344982584c8a529d1f07715e589962724443b9a20a72542b4771a28786587714e3f84f53f0a72648790e14e11614a8b95a63c2bc554a74fc4a88b87e22e2f87f25c2541924a83a95220423e409392d64fd4d2b423e339821eccf1cd53))
(br 142
(k 7 19 0xad17a5f832d3d2aa2e4ab92ead8a299e5dc9882724aa4e2e4988ab95a2f46598227a32cbc96d2aa3445c827a254b530425ccb0164b51922bd3d2da568d114f18d0af68c58aa698a72097182a992928a5f4524a7a7232ec995f2c612e93860a960a7305572eeb5a2e0b595a17e5a89d12912e57a4e55ca99455342b409f2548b99628c534b695a3d817e4aa9217e93982276678d113929e98a1e15a2d511)
(br 146
(br 92
(k 8 17 0x29c0a707e308a915e8f853a1e5681ec47a3e43c4599e14e2fc30ca949c43c08b14653aae25c2fd272b49798b1f408b24c618b11929886594a07b25a5499e8b85f8328a52a48b8af0a533c7503f09314a5f9672ae15a878af01f86925c294bf0fe24c57a2e21c950a8875055224c113221c578a70bf09745c224a716722e67829c9792e258a504c4ad2ae8f8cf10ea99522c43691a17622e5f85f92710e28c8b05fa4e4786795e19e294a72d42ae49caf0a526221c224972fc2b45f8871468b8498af2c4bd)
(br 94
(k 6 10 0x15a2bc2962fc658ca0ca4446084f95a1522fcaf1928fa8a1570c949c6095a0ad47c43a1e0a549cbf23c2b4b1)
(br 162
(br 86
(k 8 18 0x8faf21c4188490992229e8c92326786493d342464bc98213d31a9395721ead94d2620a919e378711220de348488ba6841b49322229424c6786f0ba4445293213e2ed19134304348978932a445d3105931a5345cd3149c888c954427c1341a424ec59522bc8cafabc83a8679524443b919192c685db4225c1ad6e5575441928f8939829e91e13e49c549120af14b4ec3b8578a932c52d2d2628b898a1e0d652d27088a5e1525789f02a52d45ccf0a90a51d426a1ec685e5591590912aad992a112104250950de1b43b8662b23589c8bcab22e84997d19e27c17d33c9eaf212e498ca2624c9521325649c84992217660b42176304a505d0d627d1147c73)
(k 7 19 0x1265f46502fd1f33c5194e4c4a68a68bf222a889c91f11ed182d0861822c84789388d29a4b4c10f20b22ecb50c125a2651710f17e36814e20a9206517625d492625f8a32b21e4649190a7164244891240ca5388917e28c5705d85d29c5a86d1cc45c134bf11e0ca4495d0891cc11a328b20d60e44492a25a3a95212d3048c88922ca5))
(k 7 15 0x670c12951716223409d8ba67864aae19e3d88912e12a5282e8bb2c425a4f9828b95a1872b44b99332c29c15e568b552c4b85e455cb395b282ac8aa9325684784c89315752cad2d4304b11cc33c4789f14a5d8528569172ae549968f8bf))))
(br 150
(br 94
(k 6 12 0x9359c57844c388d1444518cb09747cbf05295a344514296aaa525f91914547d2f052a5eab89d85a4d14fc0ee55cad262a6821cd12322e458a5e30455ccb43c1454bca9ad62e4252aa8cb2a65686592f55d17)
(k 8 21 0x10f2e4875551113247c2656708145c1728894928c5383452f55c2fc979491f46093d040a5e8c931047c409729787713e17e6893115717260a9a25259c326554ac99715959c5554b27e1025ca3e15e0814fc54d6729cae89711f27d191a2a68478aaa8a59c4e9291723451105656d0b1464aa8cb29c368771525042224084094d1745899e345570811a22ba11e3983897619e555572da3b8a90ae929534548ce3041dccb0679815349f8bb2220555543a8b12242fc5c9451962ec4f94a304a743c2e68c97f2262e4c2854cab967514aa8ae897294cb13f4a4a5a2e1451452ee45d4b0b943c9993f2aeaa84f945102265d114522ee18a2b6a16b129514c0aaa62591064d5522e1b5293126d58501224cd2929488aaa625a712947c2aa55c184a72044b85655551416aaa93e0aaa2e29c8113e1b52966411222c6146423cd14bcad))
(k 6 13 0x17714a2628b88711e5d41825458d53c095b125249497e888c6a2e9f819c5f87730e9488f10e15a47d7713aa68554bf2920862c44fc5cd5f0da5f94d12947ccb49c32d570444ad2fc15a88a3e45caf)))))))
(br 135
(br 142
(k 8 22 0x584af12d28c3f88709699aa99a222c4446897e0d14dc9391127c9285fa920f62549c85bca32ba5ac146be8cd2c22e4cb1ad06589c93e334510bf1ed4f2b4a08a796b554b18b98cd2caaf8668b12de6445f8b951c584ae8a3a725553745c26e9d9474442d6ae9712f4575250888bd2fc9b93913aa4a6209f644478bf15d5d466a9a0549312325192509892a2624094e2e43c88c894ac228a28ab097228e9297e0cb274b112513a5e8989253351711e152a498208513224a24aab99a1e4608b145c4ecbf13e444cf)
(br 136
(br 104
(k 7 17 0x1712bc2bc214564b51b46d9674fc2d49f0be5a41934fc9d13e2ecbd0b528e2b4146b2ab2988429122ee5f8948959672745484d0388af13e4dcb5152308ad11252a5a1691534642b696a529f931052a32a385f9592629d85a95252451d395744b447c9993b54c9b9472622a69c855c294548994fd2d1314e4a3aca2fccd)
(k 8 24 0x1314dc032a8a9895e1428f9b61f4419530ad29c2bd2b1962fc0874ac2e5772b64585f8b913a988a90428a94ac18653895aee152b385393e5f859d3f047a565faba0af4ac6b16754cc195a14e2c254a5e13f28a9887516a294cd03b89919a26e1b4932ce568831161fc438a291e27c534c311a2a64e8bf2ea554db4b40aeaaa1728ca5e4c42bc569b6112ba8979963342a49496d04990a33519172085464988429724397e0508be9f821d2929444ace0b211917cbf10e4fa5a5e9490a5046a925482a54954c10e548da0a95245342a4a3a925a860a6e4f85383999e3b868c578b21424f8bf0988872fc8523e5e85352b0c32fcad16128a6684b54d152334515310ad33c5f9b69282d40ea4397a2b49f0cb03a8ee5e9460a327c8b1b6334dd))
(br 110
(k 1 0 0x0)
(br 90
(k 7 16 0x27236c51a8a09f2dea684fa724bc146cc96f14e15a9485faa6515170b90af32623d292a64c4d11b6968948c12f422c45c95066ad65654d26651c534a506d19e4f82ae4e48509f45ca519e0da51b0a0962947b2b625a22e4298236c284bd49519)
(k 8 20 0xbaa72264b197710e51cab89d2143a9452aa32260c11e438b913f2de8ba5e59cab84c45552f45c15d28e23cbf0d69784e9622525e8a34fc2f5530bf2b2958ba9b615514a9f9a25685f9471311534fd1725636d3946427c1268b8a317a27cad2926085e84c85e8978e62e51906db322452b08c95a2c45c8c2969510f24e44b45e9393042e44784f84494d2f54532625e56896ab61125345e9b64e420ccf26219e25aa6889544294c12145745e91a0da33c294488cf4642b4c1254044a8ac28bf08b2e45685c9820c1515291291725ea324c5170cf0cf4dcad8872a5250428a295a5782bc15a3ba321b692a8a5bca9a2e04ea9a36cb7a3204ed7526613145cc129c43833d3924a15745c732bc14e2bd2b4fc2bcdb465452540891925792d0cf4e4338c32b53708919e548bd04c4af25a20cad204464a99a22fccd)))))
(br 147
(br 134
(br 96
(k 8 25 0x12620c9f32c5c84f8b915a4e85696215a27c890928b127c5c92a8b88f0b18b127c5488b17213e4784f9466e852824ca512455c959aa19a294a4a4a27c4a8850b084e895224c90c92b44bcbb1494fc4f51d256a285a52f03f1a42ec5f1654ac4f8cb4cc1aa348458d524c6588506aa922c86a8de14a4f83c8891924a92211624a568a592a2746a94653894865a625242344d0335b31e405f11223c4293e4ac528b1176d98ad1220d45c929234931451941aa584a69261a56912514a96829e4ac9336e6a4c392d336d985292f2ec61d6375c35427c6909f2243544a94611a5c89696228a548474934a42524894ad0823a6597108d24d451894b4948498a72ca4b5690a512514a4988112a51ad60ca244b993b0cd14a6588d0cb2764c5b11490a6afe5245d92b214498ae94929a65a6624a2952d12505c8592549314a354a35f4bf)
(br 106
(k 6 14 0x6f244979862c4658b915a04097e196588ad0b12a491172a88b4895aa2ab8548b91b45a42fd514cc24c4b84a97e3c8538cb17e2b44f4ab8855641529e9374742d229d2b4c4cd)
(br 101
(br 95
(k 7 15 0x2b5594f49f95523a10a4fc2ed8d09fabe4cd552e29789fafe2d62d69f93b5d44fd5109690aa4825e9e96306d25a9fad6988488b397a45c4f88d0a2aaa4ecb597f2c69f8b58a29335dc4995a13e515311172be2aa4f4a4ace2aa2444ec1b4fc514aa85da5a4f86852f5fc0ea949a219a568c3ac652ac22662949d8aca8a9288e8a88792454d)
(k 8 17 0x77274968968a72662749f12d14eb48a891e05d94e27c988be25421829d312ae5a4510da1ec5295202f94e27e9e8772e65d8ad17a2e54509325e4b814e5889314a2ed592d212e5499a2620ba07951448ab22ea519695844a84289d14a2c54d096ac22c6549a313f63c2c49f12a9e95704b10e122274ad84a4ac94a9693e2a408eb984e0ec12c4f9922bac7a5e2c21452d21ed611469f99a13a5145488517d106668a6a3a27c4f2bc27c27d4504a8c914e5fd6b29255458453a7630e254a2b1617a2ec874fcab828c0a6cea5a4f95512255c4bd6909793e438950bb13d324cda8a334a5173292544b497531628a2ee3253f1775ccc9ac24944fd312bc169555672ae2a42f8ac9551555dd3f14e25e3169f97615a5c8bb97311a21c4f8bb2bc19abb9695c44ed1d25d17))
(k 8 20 0x44a8a2744b42946e89527ca28cd13b13b14c11266a5a276b88e192d17a9e94d292aa85c8bd12a2943d8a90b915c4f99208d1225f8830bf1d44b4a28bf2f42fcb90bf2ec648234a929c29c648630da2544b8a314a3445c8c317a4e82ec4ea7e514af23c5c427e548b91925545283699a4c58d02bca7614548c913b13b29d3f1721929894d1595c54504bab619a5153f29a19a2853128c2953319f15d14615e5293163499a5256a5e28a1ba12ebb95b2d2534325490a721c5a4af0bb23d2f55c2bc66d4508b2921b65794533e5fcb7857abe1b42b4a50f614e478538c927d5b042ab28b8c48a2ab25f8a282a5452b41525158d2142243c9372965646499a28a52ca48bf28c25aa28af137594a7173151595334c42f42a24ac852f2a29495342c2518cd37525))))
(k 8 25 0x6592505fa4a2b4a798f5842b4af1920354a12a4458b529a3053d1720c33546094e64411625cd552c14e5496212a29c9f0a28b54944085a9aa51c9c8c12fd4905ac5129c5f85e8b958429c17e5a92a2ec4e8ad09eac24946a9522f4c105f8951aa274968bd304a79462924386a86a94e2f86a8a497e2e4b10c117e6681aa5f88f64417e929790c15244e8a167c354b127a3684f4929824f8a48ad2bd2b0ab92a334c88b91575dc5689c8a285694f17e659571614ec5ea7a2c295894a921f42fc5a92b14e5c9821722725fa4a8b82bc953446da3a4c4b393f))
(br 142
(k 8 24 0x668304b11465aca39571725942324f8ea14e32c972aa8b88b8584aaa2e65a6e2b610a9895e060a2e2f5612fc5a847cbd2d628c6d8af11f1a265a9a4452d0b08c94345d51125a45c4ac2e5171bc1945351136ca499e2ca2caab86096a0b5304aaa2e4ccba91112a4946aaa21822fc8f94d11754c08f3051f4ac678db2662549ea8a19e19a2e5170c128ca6813e9b8bf089a2e1d4a396d16a8f8d12629694d19e1372ae9691f22e514db21a569251aaa5809d304614614cd2ea1953108b2e45844b9310658c12149f15e1543295a8b88b9a20cd1622642c4c145cb50a9a625344b9492b651ca596f2fc09d15a3793745ca989f33d2d1aa25539)
(br 153
(br 134
(br 103
(k 7 16 0x17655ca4a6e0a6528bf059d652764655704dccd594a885da262fd7f4fca2815e3da6e26e2b5574943394f0a29762741c4cd14e08890a6852d111274444cd17f1025044a952568a297f1572ecb895549419c22ca73252f15d28aa684eca797e10a53c3492e25e9f8254ad55c15abf89f4dc1844bca912e25e66866abe6dc25c33aee25ed386489725eab93712a539821821111425fa562b4d5)
(br 95
(k 8 21 0x19a4ec3054b4bca89532c624a604a591925e44c9d8a8b0e4c57f12f29258c4bccd2625344a52b2a2bb8c0897aee31eb193b17f2e24444989f2562ecc109ea5eb4ace0cd15a88888b36534aaa8a2d208d44459481149296528a4afebb9554b45cc12ebb9552261d96915e21ca905c4c12d25fd6729a21caaabe0ce58c9d91312f2ee2ee5353b2ce58ccf92e1dcafade035902568076529222c44689505b27ccb1161763184f9261025182052f06525e5dccb2c64b8c68b3aaa3b8c5894aa64385fcb19552ce658334a7304c3aea12f30489a9a2566a8bb92f0bb196334a8853182bf87b054d6529c3b95a13e4654517f0bb514b287766c59ca3256355114fc14a948978899824b8772fe21d4f)
(k 7 21 0x2e4155374a88952f45695d28a2742b46e99a4b81124b895374c105197a2842a492a6e2c49f0bd13e2a47715521c688c90a932c4fc9785899a256548b929c5d8aa94f2e22b432c0ec258378d63344a84b8ae9f94e28c3d853c9713c5dc6705fd2d2ee9f90e08732c5694f27c146cdaae534af)))
(k 8 23 0x6a9612fc58c5f8ad51460a3255ca68772f45789f14e3440b517a969652a25f896a8a55c9e8cd027d2f17a5151914e5794d4fc0a74bd2d27a898dd04bd192f52515233c4652b26e0bf2529786585f8988b52a49b844c5aa7a4c4cf0ad28e27c9b97a9684f42fc544a299e2d4ad2a4bc867a62464cd4fc92892a9225a1529b93d17e51c5ea560a919a928494a713d1526786d1025a45ea560872f5450a912b2f45c84b95a9f9aa0a399a4a4bf26e6880ee9f93e334679491721821824f92d1aa10a528b52f4dd0bf36d11))
(br 134
(br 139
(br 101
(k 7 18 0xa116224416154cb99252ce4ecbf25e20c1525653b2264a49f13f0a95d4a7040a7e294af0970972829f93114acd95a2da524b395126e0a93045389d9534656115321c14a67c9f10e979712aebf8a484f8da07510eb5836afa544b7967167306978a9a4ac68bdb522f62cea2b3625e5d4a895318d5142a236975292b59252449b85284391325c60aae12f5dc1b531182b897616f25ebb96927612f4653f0a555d55)
(k 8 17 0xcd17e524b285688c8a597e25ca4ac204d27c4b9522f4a514911410617e2528995a4ad6119a428b913b0bd14a0b114ebfa7e304a31132ec2ecac8a52e428a60ae22846349d97f17713b58494aaa1a1625132e214aa084dccf17f14633565177554554bd95727a6353f564294335713363042e49b99b2a4a0a8a56a5e11a2ae56867d5911a2bc588214ad0f65c8a299ac98a28cd684a485fc2b4b128a21c2b4cd54c5653b4c40922245e81b4cf17e5c90a3345494a0ee19a2f4850569991b4a88bd2e58512202bd6f2b53128c2e42fc2fc895242e48514e3345e8ad30525))
(br 103
(k 8 17 0x9b8ad036a6e5c8429525244dc2ea9f94e27c418b924a608670bf24a4781724784e93e2844190a5c40892952517e5d87b0bb304376ac8a28b3aae4087f19705d55c5dca526e5fc634bd88527e55d671b4514c693e32e4dca28a294ed095a9782e45789f1421062764b8bf14e2a45782093e5697f17b14555cbb4bcb192b0ab8ab94e334ad18d14e5084d11e0c32b5130a73041fcbb02b94e1fcbf0af08717edb9752e46ea7e5444ac668a518223c0da54842912334948db2b41521b4ad1b65c8dd4dd11)
(k 8 17 0x10e4889f15214625e28c48a2228a65848a4a2c65497a24a32ccd0892e41764b868d6f2b6bb8ad97755c56d7f0a70ad05f2a4688bd554152539760ad2a44884085f2ec5e92e2aa56c874fc55cad9294dc1469f9451694dc24a4b85f2fe4dc494895ec4f05a55b12e9b8a115a4f95e2ca13ea28a4a4a608568a494a07f1722ec8715544c568a291e3045185792e02b2feb594e888244a294a0bb554539631dc5fcb193e2a631a8883693e6dc2c63a8935dc971611292445d9750fe4383057708cb4614a53ac6b58bf98d14955456ace6589f8338af0ad2ee0850ae5248119a528899829f96b29c14ec997b2deb38ac8a48da08128a9f88b14606ac29695542442058d6842d2b393e31a568888d24b8b484b8cd1822b5775c52f197494bf)))
(br 136
(k 8 20 0x2b45f97a6648c9592722ee2aab38bb4a44e85695eae8a719e132334438a11721b4528ab97a4c4a39520b917e5eaa61461825a84c8b52a42d48b1394a45c85aa561852841f4a923213744c1b44b89f17e17e539312a4ad09f22c29d2b0a92e4cf0284bf06097e464659372b44493e1725494a05490215cbf2321751462d4a929ccd027c972ae2049b814e2ae9ba7a14e978cd2a45c99e0b92a52b2b4528b52bc102224668479475a42c86518b2ea548b90c24a4bf2ae4dcbd0b48c12244c84cb32564948429726ea7e13704f95226e36aca5687d0cd214478478a72e4244bf2aa494244bd11a2742f4dd36c27eab85d97e59c4fc9f0ee1122d54707b4dcd1)
(br 146
(k 6 13 0xa28a285297245821c7327c478db1522ae9b86646d0af33d1f04f860a8a2e25c8a28ee8b8db23e23c9b8a92d46e88b88f11727c5491f15e4dcbd)
(br 90
(k 7 14 0x13e29c28e9f88baae608a699e28c1b651c68a7e14a172568a70ad172678bf8b92de2c4539820c12b49d0a728d170db2de8fa720a50ad33c554bf45c45cd110e15eab8608a529c4794711727e08145d3917651cb908bade304bd4bd19)
(k 8 20 0x2ca15b5344e4912ae4288fa8a568a308f097294a389d13d11327a5c4bb9554fc27c5fa5e3124bc38a8e6585557722e57857aae1474bd4d012cbf1264f45888f2ae6586593e2bd1f05d53f2a68b96b13d2bc4f89f9a251c28c9f84b8fe1025384b92211627c6894a56ca3a721b64ac5e89f95d2ea5c44ec9f9968b845ca29025d46d2fc23e28a27e5c87f51c3397e2bc1725f92e1b653a9a02a69ea7e8b8bd2bc4e4a692e23d5703a96545c529451b61b63699e2520a5112122679028b89497a1472f48f09f27433c2753f2e41b4529a29795a0a297e9f89d2ae13e2f4a4a3e1624bc5d84085394a1b4678971291024f8651292f4ad05195a5d4a4a8a2ca514b945cc146432c15e16c4887f2fe47c4ba3217aa28459823988c87358414e2bc32cbd1a28c8a927445d2f1024dc3041b6244ad14a265391524bccf17e668dd))))))))))
(k 1 0 0x0))))))))))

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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H1_R1_H4_R1.H2 := by
  intro c p hlo hhi w0 w1 w2 w3 w4 hr hb hs h3 h16
  have h1 : 106 ≤ p := hlo
  have h2 : p ≤ 106 := hhi
  have hc : p = 105 + 1 := by omega
  subst hc
  exact one_case (by decide) closed105 (fact_or (redAt hr) (redAt w4)) (fact_or (fact_or (fact_or (fact_or (blueAt hb) (blueAt w0)) (blueAt w1)) (blueAt w2)) (blueAt w3)) hs h3 h16

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H1_R1_H4_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H1_R1_H4_R1.H2 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H1_R1_H4_R1_H2.result
