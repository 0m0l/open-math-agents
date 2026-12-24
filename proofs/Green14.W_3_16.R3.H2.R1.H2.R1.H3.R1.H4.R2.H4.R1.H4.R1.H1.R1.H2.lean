import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R2.H4.R1.H4.R1.H1.R1.H2`: the innermost unequal reflection pair
is p = 106, the pairs inside p are folded, and 2 more cell(s) are fixed.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
The reflection step (`foldM`) reverses every lane.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H1_R1_H2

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
theorem closed105 : ClosedState 106 238 ((Nat.lor (Nat.shiftLeft 1 105) (Nat.shiftLeft 1 117)), (Nat.lor (Nat.shiftLeft 1 132) (Nat.shiftLeft 1 107))) :=
(br 115
(br 133
(br 137
(k 8 22 0x998bd2225149193d25a1825e4b78504bd1068f92d0c123c18223d1d27c44850a222cca7a7217a548664bc9332f515052a6e8c85352d23227ca38648b923267caf92d4cca7899246455670de29c14113e478a73044a88893925a5985289698e5c8d50d54a42b4599152520ad4cd6f0be2a44a49f15e57c4a54f3244a49997aa488e95d0ab08106b2f464ae21025c4156b88ea13e1fcbd304a7a7209ca3a60a9a1c457d4908d06b2f5290c911a428998968bd0fa17a8e95d051ade29c5794f1ac3aa724c96722a68817a1712b48116e55cb1937504b5a7249cb29230519412e449cbd1a2a68246539728882825aca32f4ae8a715a8ea1a0b91192dc9693229a23e2bcbd0b92dc8e95a17a548599a2324db)
(br 143
(k 8 20 0x5991d0a523a184c72f214a5394f13534427c9915d0954d44d4d12f427c3d8bf9922f53f13511d0535642823243f21a66afe26a3586694b0d1264670791060f2869352ba3d8a590d23c3245ea7a17a29c9a89f09914223c5c8852ccdb0599371724d4539a223a868ad13e15a6d85688eaba07756c4f9a20ce598b915d29653c3a9b61722cc9726a5e9469c861c5c48114a564af9823145c8b884a93d1923140ea6099a9a864a52688558ad18a3347d068ab22948c9291522b45c4b926414a5c8cd4343444e4771321a22649f0ad2ac1f4972f51b03349f27a60ca097130427d0d15633c648b30b34d411a2a45188d8ab1323b84f29c264b32e419a33c558b30b31bc4087d1162950d13e19a6086093227e3055d0b328c64af20f24f4c74442643e85994e2f4d5)
(br 89
(k 8 25 0x1290b71aa13b4a449d3d21a2e45389492ac19471274d44e55912912a999190869463145394712a56575129272a591553c3245c849d3d2322aeb598211229c99064982518a7849c9aa9e5dcab98f2fe5bc2949f15e518358f20a31acc114e3153913f56413953c578911ac9da9a2824e45195a27a888a69b609e29e5785789c94655ca69a213f1dc5f11d29c264688a512a2a44e8b914e314608dea5ab62be55cad95329e14f564a49531e42554724e27251cbf95f0c14748a9114f42723988891523a4a46883f1324788752c6d8a59152bd7311126a45567)
(br 83
(k 8 28 0x28833453c889415544d5392dc1b4ad1d4af8ab10e2464689c9164744aa1a26420ca5102122272889292622b4468991564f88895227e678af11d09915a334a688c9313165e44709528462c870439314d4bca922364793e2664d426e2053f13e23d1d0fa264a93042524a9aa0d521ca38ad139091a9613c258691061d49a93d10ea6a1a334c5027a4a53f1293348512a8d84a48557c4f94f15623c13127d1b27256c5284fa5a0874dd1d13553cc11460b946caf344272919410da4cc968d106d2b4db)
(k 8 22 0x22c26a2dc6a92a1aa41889142a78990950a123c5c8c70ee999412b611e36c6695b2b421aa78cd18e56ca08bd31436c519a2064a9e16e8689c9a2479472a64fc6d95b1292f4638d60608d553d352825549894d28e544a293f27a0fe8d90d2224ec8a95b25ab388d97f01325e8fe4182f46aa9e2b4770418fe6894617c4383b8c107b344a096b02a51d304874fc1421461ecd12b24194b1b65044c95e0771423f84c8b913c2f9412d62bcb70ad27e6395f057a72678548549160c94cc234ad0a522c5b98e12aa7856a821726d90d0a50873043049c9292aa2bc254c9146498c50a931cd10791b62dc9923d37)))))
(br 137
(br 98
(k 8 22 0x8684b4ad4e44192b122a084780ea448792b499a8215a8a965031c8b266204ad4640da568f6484a508695a4282565295a21443a4611e22a4cd2b32425e324a4a2a1f449c99a8255ca19392f431c5492b29a5a46494951c03fa1a5e88107f234ad0de2e44388f0bd26c4e832515232484a908d29c2b44acc912b2341fd2127229d4732c4ac2bc3d9a228e17a568cb11eae8a746c31c1ac4b48f15220c22ca7294919473041521bca0a42242ac94d25e6a86a8958de2ac2ac2a4cb4cc2a46a96629ebd86a8b31065384293925e355710a70bd06f51cd511f46d210468de6386487b34529)
(br 78
(k 8 23 0xc105c429d5f30424e88a822824c93e4bc5088d15e1325c8264c122d2b12a16616e2e457a82908a09b611f4450d04f84ac874449b94e5943788d1325485c841966434a509515b1322462dc6f50c8a84c9960c22543fa662668d85091d292978b092f0992a4519160cb4ccc12f4099184cb10a23c888d89462841bca92e22ac5b8b300c238a861bcbd1425d48888b1529085b94e36c92a5212b2cc9792915212215ea38831664ad210afa52264ae9572364bc9997a6a82f48e8b328c12e51cb3256474558a395e1c43d9492529285c49596628c8512f24a66823a519291322e4bd46c4bc998b8aa21d45049f2ce4ac4bd472921560b8a3a2c8a927c3aa7a23a9298207a0b223a4c8599434a4bd1333044a4a709f2a41fcb932cd1)
(br 83
(k 7 18 0x6591f0992e43e84c8cb090a4a5c84ca82a38b71522825685b84795a47c578cb48c47c9e895a8e608505252564349099a04f825a665148d94757c26695b1e5bcc115e2565c84f8549729090d08697227c548c12368fa2209919668855891a56484868689664f86f11e47c568af16e8e8658518489961d450ae22548d8ab19a166549492222dc3348891f15e2a5211b694894855a422bc53ca392b2ccd5)
(br 138
(k 8 23 0x28e48c15e9789b13e28ca08b30a0966318a09321a2af8978d148c09f4944796665818cc72dcc90c925e949125843251b17a15a292649330f23454d152091a920ad2a4a6996196c49790a91a4534b70ad28ebf8a68f24a4bd028e2dc3793d2f25e91d574a92822248c9292569788f10a2e24a468a362649285184784bc4bc8b31c4cace4acad01644798e62c23d1f2b451a4a24a8d8a792f32c6d8358bd18e1b46593d042a9a47ca9344c91d4167164474a30771061324d8ae9468d84cc3e93e26c9794b26e658308508a2ab225ea096111a4c8a0a922824ac792b42b44bd412dcbd0af4947f)
(br 143
(k 8 24 0x9c89c98e5e8c915603e89c9324cc31cc113e494072544ac97a1225944c8b25688f0bd2551d22236d5d1723347f0559b6b382826495a598a90b90a3139544bd23686814614b2be09e1dd4328c99a3a5e8cd13e2145585ea364944e4558b3a8e6085598e3f8b334415a27227c5e98223ab48b925a172928cd1320a3a3a595393449488891b17a3450d1b63f8c91523a8a384f9291461d4528ab2646689ca8223c9291118e2a459a421721924c89695f1254a4b323624a172978d11564a4c71415742725c91b48417125e2ad672ba63a222526d8a09114344bccd0c70ae956888c930489)
(br 63
(k 5 15 0x13617a504b71124f44587d266494528ad1aa334608d1)
(br 58
(k 6 17 0x23cb91a2324344668bd4a4484b3a8e06889f14628454912948ab1aa2f4668c11729e81a22ac488a322529152354528cd17a3045c8ad15c29e949112824948693d54422533)
(k 8 22 0x5c8b30bd2dc6482bcbd0b32dc6111e12310c25aa094f1ac8e9452b44e4a2a8e046a7232cb314f2dc548b915a3042569298d0d14b46687d15a648969aa2948891209915b4b466a5248c5054715a1f4888a51aa11217c528a313621cbf83f04386360caf0de19a3049f11e4bc6105691e09522459a521a22725e95e0b74a436d410faaf92f1ac17a9c83795d2246892525eb285e1662bc64823215e5e9329c92936c86ade2564e4256648a10b3354668a917a948558b94844e55d2ce9982f5411121b44789511a15a8e864a5225215e518a517a5348e8c13455116f0c917a2dc378d111a5784792f10a2946687d2ba2b45790d224570bd1420af0af4ac6d8b7292648ab172284548c119a354889120378d115e64887224558b91524746a8bd0bc0429a25045b95f29e948d5224548c11723345e95d10c1a236c8695d5bca08689251662a45e95e57c570fa4cd3d))))))))
(br 134
(k 8 21 0x1d4b1a9a9197a4ac8d826a4dd552f427d4d222504b18688c34742864e8c319a2e4a7a461720792745c94d2ba659114ac9c84e9412253d04d4ac94d46cd115a49809a9712e55511a8d9632822044fa7a47452827d1b29a4e4d1015f235111265c81dcb94e4408a94f4688cb4ac5694e02bd5b4d495a360ad296a693527a50d2304e4cd0f29596b2c255ca691550446d270790ad0ad97a95a82122b5895a6a5748d92732cc513909c94a286569724740519265689d0d2a08a7334639752c20790b906713e4744746b3441f4ad13522c919463f94f13a5e81726885ca7a9a95d093334bc96546c0ad57c3a83a8ee0ad5e48d13e538810a618c24c610fa126458488a095a558518ab2cc548c74442b22f4ad11e5f4b89650ad50c9181ecd14d4c547c11f14e07eb19728889f29a4749d85051f2f449d372461411dc4f8810fa22cae84798631c52a56314cf)
(br 136
(br 102
(k 7 18 0x50c658458ad4ac09f95a4c9832522ac8b47c05d4ac418a3ab62fe9f89122c649432922e45199e19e24c4388d156538608b74d418727ebfa3e25646457c4ca3e25629d472b41026091e26c06929c47853891a7e8f8679266092927a5089e85954c1d4164c152447cc914614e5b8b3a4216723e2ce8d87d29c4088d24e3244d8a34d42365389b2ac9f)
(k 8 20 0x2c64cc9f26a8f92f2a6524075494a110e24c47d2f31c07d22c3f83a98e49425e9285f24c598a916d25e4f4892842cc4393a10e33c0fa1d53d2961f83cb260962984f1571ac4794e95821ca732c28428ca903ea7a2562568e87d14a439390d628ca7133095a7a5494723e4bd3546c12113a5984ca7e8f829c8d0ea2424c8931861863ca560a71e451a364bc0ea5344ca56166a388fa72998cf01b4a68af05d1d42683aa7a9589b33c5c51f31cb904ac35a6631c599395644994b12b0d608331d2f27e2cd1f146454ad0cb0cb08e8f25483a89c90e9586b1465383c97217227c5195a4852313d1721250c724a9786392e1dc9f95a2e4264b315b28c28c9317127c54a3e21c0b34ac9791f4944593315230d2902be3595a2cd2b0c712b4bc5193d47c2b49f0791465484bd2b1526583a8ad525150a523e1724d89f33cc91711522ac5b8cb19217147caf83585d4ac4cc870a725657c33a4210e565292ccd5))
(br 147
(k 7 20 0x13229a52cad0b30c95242f4a491d4f46385194f28e52d5332c29e152659a2978db16b17a2a453d2f11e284518ab14a9086591b0cb51d2b022c4c97a6588f2dc0c90c954c8914a1324e92b2cc50836c9f25653cad053cb327a52cc951ca692f15692a2a33c5046d921252474568c127250c95a3e4649f935)
(br 138
(br 141
(k 8 19 0x21c9786589b2d65e91d2e227c2925eace0184994bc4a84dc9928c5356927a23eac81fc994aca497aae8a489b12f0bd51d2b14ea982b24ac9b91f4cc2b226c7f15e4ac54a5e5ac3e8c31592926297a16725e5655d28cad13309904c97f5744389993e6584ca3e1464189b936314bd0bd5244cd792d611f25e998c52a4928c33241969d9470834bc0fe28cbd4745389595e2a411e9798629a6285ea7a2624f4528448c328c474979520fe28c6597a3125345e98a0fe2a4528a3a3e23c9532412a2f52b1460a34bccb4a4d1)
(br 143
(k 7 21 0x1511666d86da8213a6892114e2ac5086494a48c14f3152b04b81855d15d26c3592b31c448a9126568cf0569364c8c508f0a5314d13245052115613625431cca85f2fe2b20c2648a926cad13a1324693d19e2acbd4bc26426cc90954741e57513e07124a6489f344344db15629c5489287d2b4a308e88e9465e8ae95a494b491915231561)
(k 8 19 0xae992978b711e4846d8618c517a68a6e2423442c22c2b38fe0fe9794f12f0975ac6895d1d422cc52f459c1acc92dccb030c6d94512a649471962dd370b889d23c65a9e9286294e16613e0fe5e8478af36c51d5f29e56856846a9e59c23c6b3146883ca7a21c18e4785282e2359310932648b08b23c31c31c8f30cc92b44e8618469325485694211e3143e95e050a6e56d5d30e19ea78419861792b46704c95a284a78cf13a4a83f8be1c4bd09904b97aa78a78c72ba1f4ad13a6586482a4c923c618579320e232d1d12927423ca11712a25284c9291422bcbd3452f1470d11664c93b13a28451d2914a28e5681664a992a7829a4ec8f2a254c598b8a8e64ace047856ace64864986b88a1252978b382e24a4b32254f29a24c3f88f13a4dc59d2f18e29ccb4952b)))
(br 103
(k 1 0 0x0)
(br 140
(k 4 8 0xa78a313f256594969392664c91f)
(br 141
(k 6 12 0x17a192b892b4d44cd2d03ea6aaf89aab217aa984395218a4d4929790794f48f93348412a53857a4a152998bd4a42f54d)
(br 142
(k 6 13 0xd102b4d8a3e55ca32f4618852660c7a564fc54992244508792523454d05999229a5684ecc947c9489d142928b7)
(br 146
(k 7 26 0xa592109917f16d52cbe9712ca50c2148d2e46389695d48c508d515a294668c104c9b61b6568cd0ae932282a5a46166a18a08cd5942b45102b55b36c1dcb309952ca1a8e24627e568a518e504751714d4c947c4d49196b2a6246a38874dc1926a9354f41664d4d513547d3306484488515a15c4e966284558be9455051f4ec4852f29a0b33552914724254c354af25e4a44f94f27648d2b)
(br 150
(k 6 12 0x139141192519332ae2dc0a72dc57a422561329094918a599aa1aa30490a6a54c9d85695727e30c578b72729194d)
(br 156
(k 7 25 0x4dc9911e28d230a097209d87f2820770fec99463081249b1421fc6b1566d83fa8e4f44ed210ea5e8a714a324b8a3e0bd47c998851aa324608a52561f466a6a10a3548929a2c623e518b710a3545394d112234648cd4a4504a692324c6292f)
(br 166
(k 1 0 0x0)
(br 171
(k 1 0 0x0)
(br 145
(k 4 11 0xbd09b1724c4568af28c6196752c9f8b7)
(k 8 24 0x14129e4acaf8d12ba6d8948b1a3e5849a89f08f94b3552b2d61aa2646892f0fa30ca088918aa1a422be5640a7aaa5644987f256949aa1aa8f8aaa5e57c4fa425ad3306a92a3341aa4a4bd1555f44cd2f0d5264314cb13e252958cd2da2dd2115a9f84d4b32ea28c9797f2c22f45685ea86a88a78cd28257cbf9432d65846292f52414e5549797f3549a8948c50d55043152f13e3245c8a31822b51f2d64cd4504dc9993f4a44095d0c5266979aa0bd4a54113ea9829e5995f1262ac578b705e8912a4b4833ab2628999350c526aa79414a42cc5e8b75f40d6658a10de14e5b99a6a89f894a564dca096125e1aa9a8710d51ec2426a945264265431822b51f51c27e29e1524a4a70fa1162f494a822565fcaf92927ea984a4a95552126624255535135324d525e9e851c29caf91f18a909aa28e4ac4faa625e6488fa6a1aaa0858cd519a94a620574812f51f1924f4a09310d14a4b79372c65453b)))))))))))))))))
(br 137
(br 109
(k 8 26 0x7711621c67c9f96e5fa9a2f627a2b53f266335390de16e3f88691e11eab84d88b08b2ee23c5345348d9574ccbf0c22cd370fa3442f46f0bd1fd1d05e8d103a94260a3ab7847ace0bd5355f0ab91b15a5944fc8e91b2f48a97ea384cc86a6ea780b14344789d42c308d12fc9705ed3f22aa089948c03395f2c44689d0ee2a409e469725b8468359622162d95a21c4ca6e5385693e0ad08a9325b9434dc8d8538d1474af01fca11825e85645b97a8e88f1412648a885832458a169694f2b2262a38428bd50442ca6a1a2662fe5353f2c2266a385092d15e3e8acaae0c95154114e8e8a391d16223c4fa2a5698e0a705e8c12fd3324231ea18668bf4e453cc715e9b88593246d290bf04c8bf2f52d11d434a18cd22a2ae0ae8a74545898e4354305f3343348f143282324af13e0bd3444c8b119a53ca395942c42cc115d2822654509989f32450ca9474ad05f97a4752907746d1f)
(br 133
(br 106
(br 98
(k 6 15 0x13106fd3d27e51d4f14222c28e508a914f57c5794e908b310a25a4c42bc53a323245552945c2424889695a2666491e15e1291a4988a91652bc9109128423c23c559422a45795a6382bc75147244bd)
(k 8 16 0x4fcc59372dc27e27e5085753f254668eaaa88f08f31c16e0fe5087d4844482dd2d2624a51713f0a14b48892926258cc7244af83e95e30445c8309b93d050afe1dc5ea6263cb794f51c262a393703590610629c490fe4395e23c5948894d2e24849b92d15566cbfa7e053c6f13f28e2794e418b718e2596627e2dc2247711e2bcc905f08c8c62349793112d29e27ea28358614dc1fd3306b4bc9896e8b88f0a488888b911524592ee1525e96e2c48b0b311e3243f8fa0f623c668b10fe2f4990b70b711e2bd2d0a9444a708907f13f22c1d44591e5341fcbd4cc112594aba7e5245256f17a8b8a68fa11e4c8b785f16e16ec7ad607d23c2ba35917232458991569788888f0ee53831831a2e174af31cad))
(br 136
(br 134
(k 8 18 0x5b92d5044b9772465ccad9632de59c27223c4e42c55d13e47423c5cac645a7e2829196f2966396b14d14d1614fca513f2d6a283caca0938c72b5652d64e4b19720594ad4fcc759d3304cd272c41162b5272f4a08af57c27217e66a7e2945196b2c6234b389f91e1824f899abe2bc6384f98f27e2bc2fd5f2c4a70a729214e9c95525a51414c568998c204f8ea2ad3f29cb798e1552c56b15523aae8af55c19a55855c59cc728a2a431caf09f1f4bd14e15a66831ca48638ce5681f94e2bcb111ea08a10558550ab9623a85691e294a715e15e5e97206729c25cbd2fc2c40752245dd3915658959152568cd5751f)
(k 8 19 0x2b422c63ad64fd2f0b5a5e5fcbba6612e27d5f2ae5040a69f859d3f22caa858ad62fc538ab15557418eb09550990faae8aa85fa7e514a102452f2aa63ace57c31d572f45543e8bd12e57c538c127c2b4554bf48431c5b95515e2f453966968568aa93d18e29c304b72fc6489e8c72f51d0b10508b69552ccad31c6481392851d292638e32f4918575454bc44845972a385f82fc7d4e463929282214574610a0a7e2fd1d1728f82e49795a2f29fa4e0a710a2ae9f96613f2ccb725e38c27c26490972284b28a515a4642ccb72fccd))
(br 151
(br 138
(k 7 18 0x28ec795e25c4f92704f97a4c45289d1a217e718b91924c88f0969622625e8c79525942fcaf1a217e2ba579596142f57b1925683a8e3142594578b92dc08f0850a08fe5e95a284b908f324c715620c518872ba1926889718a27d67)
(br 102
(k 6 14 0x28e2625b814cb72e44f91915a38c628a39a2284ab81bcb71c631450a2e13e8f85885698a0b72fcb89672f497)
(k 8 23 0x45a524fc0b623c2653329a0b6a08b384b8d647c5188312a2bd172e45555d059097324518518fe2dc578aa97ea483245285f962638a115e9f88108f8a12c49f1560aa96e5242dc5726e3f83f03f83f132568d609e3d84715628c162298359395249708b47c5788315516b524554584aa94a2042e2aa96eae9410850a516e5247f162bc97e14623e528c296e1d4488c91561854e59703904c8aea88750b718458859cb71fc59c5b8b09551fc532b42b49b95e8b97a968a09572927188f80ae21c6b4b428cbf1560d64f52912d27c2fd312f4639a20bd18e2ad3129e4cc17a638971929e863a5215d2b423d2914a5f815a5e8408ab15e604379929894f051aba12e5ea528b8999394640b12b42b4c90ad2bd170650245172ba48cad25cbd0972fc4389e97f11a3125e8a497e2bc8c98e18e6088f4b4c5)))
(br 156
(br 134
(br 91
(k 7 17 0x24e1625254d29c1ac968a7a924581422f57f4ccc727e13f29ca78ad5640ee5388b47418e969371574cd410b10b14fc5f8af19a3789685685328a508cd0ea1422b4891592544b4c113f52415aa08ee04d15a2847f1451d4bd0568a30fe588c10ee4b4a705e87f5cca48aca5a17a9994b2ae4fcb903b9725782f52738d17)
(k 8 18 0x11f29c558af0a0a3e5e8b88a514f18a4b8af0a629e1dc4f8951425e84b8bd2e417cab1c617a314d108129d1713723a564a08a723e5f82341cab219a29c810c509727e17e535370bf49c8b0811f42853316f0a124e524bf2aeb5847cab89f1d4a48a4a9a18e5594e0ca0be62831c4fab25540b95155918e2e98f47c96895159215172c405b45c9f11712e2fc6329a52429e4f831a3e29a5f9420b60bc3f956528af17d0a697d052a828f8b598a4b8b145c3b8b582e645ad69387723a47c9f9412fc294af04dd172664fcab94a025a6e5f81f8feb598e0ae1dc8f9272ae45c812f4ad03f97f45cab92705298e9f8544bd08ba8a5885398e14e528d127c1625385893e1a12acb6ae218e5ea3e12a27c49ca523a2848f97e6081026095627c8f))
(br 102
(k 8 17 0x27e8f851a4208e9a24fd1f27c09f474d11723f89392e4dc1163785883251f29a4b95a17a3f825a5888fa8a5943a8a72b43d8bd1c64f8298392e228453c4f9852fe465570a11fc53455c9f142b298f0c992e968a728c4642f4d1474232ab97309f47c5e9828b85c8ae9371a2264a313e29c1c65ea4e4fc428c115a5f82f4b30aa9312322545291d45c2548e94e574a08968b32b53f08ba52a78448ad2324f449d71077574948bd27c27c4fcbd14e5f88b8b9484b7)
(br 98
(k 8 22 0x1292f433a194a303d95a4c48c895514514ab1625785ea9a0bd53c57ade15e438a72fe8b93d27e12d2c42ad3d0648f655c45c19c8b96620ca314e2c4af08b18505eaae56868d2928266cc196f2aea794745c9e92e8f80ce4f4aa9594851f15717f2c49193d0b14dc9396b4b4b794d07312d5fd3f31c149484b10c74b49485189b8298c64b851a4e2620c6518f611c1f4514ae93112cc714115cbd0bd2144397e15a4dc8f0559621570fc116558a72628f94531cb7894a9e18e4388f031d4923e588b32fcc1)
(br 142
(k 7 18 0x2dcb313f05643f10a2ae5092d232588af2ca4f4b32b418f45c5f856917254b88fe55c2bc5b8d615a25c51cbf132504b8a3e0fe63859435a629f8184b711f27c9f85b8ae95a4c4bf2843a93d2f42c4c9051cad2e65fa421462ca5984a85e96b2b621c2653727e3f8752bc2ccc10298ea2545792d0a5264c715729c28cbf099324d1)
(k 8 24 0x16b24e29c2cd410850b104b96652cc90ee1624fa3e13e9f87509f1fc5381ad3f0755fcb70952bc31cc145c294649a219229429e938358595171174dd3f2925ac5985f16115a4a4b996b0b34dc7f4b4b702c8ca4382c52d0fe5bc9707f27c0fe579a20ab45c1acd11171fcae88baaa05727a579661664b49f47c4f4a780fe8b9712925b96f29e484b90af3454d03fa7e2c48f95715e5ac3b93d31c2cd450b738cbd16b16e52432aa394f24e4fc0772aaae89710e31c4fd791fcb195b2963442b51f28249d2d13d4a44dd311410ea4c49494f28e484999272dc53c9393751471896947252214b12f4bf)))))
(br 96
(k 8 20 0x28e435270d12524645b91d0ea1f4568e31722844b45ea8a19a4345097529c2b46894a8b89f98a12d2b48e85297a314c70399290990bc19cb117a3251f0a70672ac5f1061ec5186390e156a7810a8ca3a5b80a52c50d2b46688697a1a28e9292322844348c93d2824cc6886114227421a8f91924e4f46890a19a5396614945c8c96e0d129cc727c21a5691d18a47aae10a117434b10ab23a2944a82b50d23e45cb129c2b4c904c93a5e84b45e8a545cc3977068a3a334a4a8e3f85e8a721c47c6491e4dc45ca390d10d474528b92dc0a54750d05285290a5888d1922844795a0ad2d62dc43a1a27cbd31d610968b0a1a314b128e47c29a9692728e528a696e284bf)
(br 143
(k 1 0 0x0)
(br 91
(k 8 23 0x28e529422925682b549604b32e613f5250d15e09f0495e4b32521d45489913711d2743a83a95a053524bc92924e508624ad264bf13f0fe2bc6b2f44fc5f9272624a45e9732ca668264bd38c2f49685e8b14343283351711e2bc4853f29e2942d6396c08ea524b9a1aaa835a2a13d2f466a8e25a132aa843431c8bafe5e83a9454b42f54f1fc2148f08697a2a4bf0c72bcad2e40d65887709f2f443407329e294b127ca295531e0ad21a9691d12abf899a3229e94a2e5994718e1669b8ac84b53708e94513346444b1610e27d8345cb30bd14c2c45e93226607713a8ba5a3246f4fc434474a799a1170e66694727c13e5895a538af11e0ad2146489103b97a5242390d2bc9b93d24651ca792726625a012299a5a2996b2b4a293d31c8f12d12237857a3224616637895334b910d38d57)
(k 7 13 0xb922e2045983c98e31445c8a88aa4e47451cbf2321174345ac62a9218e55caea3a26e31d15062a928c9421492425f93f09945c57cc52462425ca5a588a493f12d14e4f851d4914949c9f97e1192cd5715623ca515e0939412d6a495d0a94fc51c504a51165ac989722ba4fc992fc2aa6354902e92e2ac9f972314a391d45c25c3f93f09f17e22ab7a92116bf8b59320565489197f1770fe099594a4a8e5f85fd0d45c2f95727e2ac5331cbd))))))))
(br 118
(k 1 0 0x0)
(br 106
(br 139
(k 8 18 0x2220c62ac27e5696e5bc9786f4cc4d89f90e2be2de1fc6692d2241bd4f16e3241fa522bc2c49692913621c9293a2320ad4fc28519224a0856a22484a68598aa9312422cd3f0b995f2dc7f0418deb78a48b31322848899a31a5685853f305470c48612244888d1614452d09fa222ca9092d2c455c998aa9222aaaf850a424ac96a52252214ab8a127e4dc8c8a4a5a2aa10aa39562b54f03a8b34a44892b16521c5895e53855d290b313f29d2d055a52244568791122a4a1055a525e85084391a4d8538464ad5943088d12d1291d5330630a91bc9125663853d292f617428e46aca204348a3992262549190c9131594612bcc5)
(k 8 20 0xad16615215e9096b04aca70fea396615699895aee4381669f8569522f54715e28e5888f2dc5742c42cc6586f1525385389ea825ba4249c95abe13a17a2be13a658bd2dd4918a02bc870ce275491bc479660b75245789114e5580c551cb357ca78598a398a5385395e12a22c2bcaf9962cc6496e9082ac142908c52456b2c6324c70a48af2becd88b4ad29022c4883f9625b9964ac52813f2c4cb17a4b45747f0c92744ad1512b1222c46498e5246f2bc2c4282494c52bc5b88921c4189591e17a18a43821ccb4ac9b05498a18a2644597a23c554c728434a638bd2ac030a323245587d4549f9490b74f4c70af2a4958c52b52f))
(br 112
(k 7 15 0xb726223e224aa94d16229c2525ea5aa489292f25a9f829d252d61ec9695f25e56824a9392f12a5b99a16e8e89e84f4b757ca78bf27e47d2102c4b757c8e8bf1414fd0d0a12b206f08d27d4727e5389d17a1725840c12aa4f95a2e4a4a7215213e2e44c95a14a5982b89733464a4a09f4fd1117a8f829d254a425e2c4ad08f95a15a53a8e2f44bc9d1472dc94a3a43517)
(br 136
(br 94
(k 8 17 0xaaa5e9e8af22e5c8548b92945082baa38a38972b45c8bf4f448cc713318e868990bf24627c4c93a1552720831fc5189b27c63a1a8b80ea4f95a4f463831d4143427cbf4751f09d07f4f52911f2720ab0af45cb9252968cd29212f1791f4bf1660de0ea3d97228213e9990a9e84f55d1320aa9691728445c45c5c8599564285ca462fd0d09793e31c2e42aa8fa1a8b84cd852fc23e508b915e4c85247d1723a8ca10626cb585fd1712955c4cd6b24e5987b25e13215a21a998b91334b49494745c9792e055a2e5ac0fc9f1728686f133264c712d21c12f27cc72be61cb386393d172a387b14725e43996050aaa8e81f4874f44cd0d2fc2e42e53d2bd452c4106999232722dc5849594228a97897aaa266a48af1392a228e638af16e21499a7a18e4ccb90bf49ce3)
(br 102
(k 8 19 0xa2a8e28a2cc5944f4a2a9227a5152157c9f05ca1a9182ad451410b32565389ca1a4fa4e23e48c9589f25c5e4a49191472e419409f4e4a49664fc538c49852a28695a4654502b49fac68693913f23e12e869720c65081565ad4921a4b44c95a29c9f5951704da2e23e10a15a3f83f9468b88b0de599230f625ca51174bcb111e16643421abb856abe998908cb08b29c8f0cb24a1665ca7e1725248c94d0b900893e07e3f8a2a8e569192c41654fc8c848a4a5c899a1a21a4f94e8b858a5e0ca9493d2dc71827c57d0d2dc598631024a417115a27e5c91d0ad51d652324bcb72522644a5252744bc928ad1424a4a50f647cbf)
(br 134
(k 8 18 0x8b8af89293a14e8b93f23a22e7189f4cc15a53a7a47c27227ca716514a2b4938528ad13927a10e1528ea669f96e5f8ab15e13e0c62ac578b955c1554f4c79671725686f11a5385592e15a32c5c8f62fe93a3e09f47c57a4615d12354442856a669f855a3e6385555f18e48d6b19716e4cc608294b304f94a17cc702c8a50fa4f8ca0b22941fc998ca5b95a18e27e2dc4faa23a827e4e43f1561124fc2953929aa8895ab25694e2ca272c28af93f2fea290a16e14a2145fd2b1fc07e5ba7e2bcb905296627c538bb95f15f27cb292312e272ac8106ab98e9f8b183faee0f2bf96612e29c3f89d2e4ad47c304e345cb1)
(k 8 21 0x9e9722ac95a5e45c25c2b4c727a09708527d17051d7127ca511e14a6396618e978d6a4627428a9093f32c31c7547c3f8a3a520a395a274918b327a9f94e13a5f82e45b8d61723e88f2da71821cbf16e2346389f1924f49491f30422e4bc4f8b318e304938a089787d45c9580651fd9f2be8b8ab2cc9e95b2422fc9f84bc5c96e16e5f84583291914a5993f14e17c97a2e99962569294b414e508ae84e89093d142214549792322324cca52fd3f04654d00aab0a8a50865aaa4c95a04f95aa38a91d429d3d0a5214468a38a52ccc72c45584e8c7324142142aa9512724f52f232324e304f84bcc718348d5d152294b12be5c4558b347d1d))))
(br 91
(k 8 27 0x17e54a6624e27e11d12a51cbd4dca290d24e9984dcb595f24e51c52a662985e84a82857955452a6e464991455044f4a938c4c4b912729c2729985e4a112a9f89c8ab8b92729984749c962a88598aa97229c9d05c85ca925ccb1099a9ab28e315e52810a5996254811d2cc9d0b31fc3aa662e49c97a8682f54d51d170e309998d2a24e4e317e8e875044a2e4f94713923a22ca4a7a0d25898214f2f48691748c23a0954f41849eaaa274a12f447941262524449191522e458a5e0978a5554428a72844691927a09ba3a49c8b97a23c954a42725c4489552b2594429612c4608bd4b45042548ba3a2e4c90c921a92807f15512c9915e4f4bd4745742f4c924a2bd2f11e25ea78a4a4e05092a5e93e1923390d0ea2c4a3a2a0694285334e4a4849d514b4b114e1dc5ea2e56c8a95a1271574b4b100ee59aae4744e43b95a1665ea2e5dd3324656ccd)
(br 100
(k 4 8 0x8d06397a2751d2924549e8c5)
(br 134
(k 8 25 0x2b4bd0294530971ec4080a69b92e27ca30ab8a347c9f87f2d609b92e17c3fab25dc4096b1ec25c6f14121c6398a2627182951f30411f5047f1c69997a29d3904e4c518e2845789d544b2860a6629d4d0c14940f612e298771469c88713e38c27cc10c52bc928a72ac2465644086f15e5e80baa697a28a055a8a0e45989f47cad10a1bc71ab263c408a54e4539628b85f8565172460588a2ab228d3945ca19231968f8a915927447cbf16b38cbd0bf29d1d)
(k 8 25 0x18e11613709f4744c8c131c27c574bc3b86584dcc70cb4f52f13e28c8d90e236af9670af0cb25e508d11654f423a97a6ea387b15613eab8a392f53c55468897a7a1ec5591b4fcbd14e0978aea8e28ca11470a32fe97aaa0a10871f4a09962544bd4f4f4bd1723044e97e1822e525060a7a93809e9232aa639422943787b12a46c428a30952bc21cd12f52f24a2465c8ab24e8a812e3e8c755c4694905098e1dcb9897946274538b11812e6609254751705197a4941624398e294b583aabe1829388f0c725c21c518bd2fc2729789c97a25c93a46272558608a345cc5))))))))))
(br 134
(br 139
(br 116
(k 8 23 0x52c538c0a561551ac68d6526a0a11622144b92d4dc2dc9d15624c2c44998e3f8638de4fd330c7256b98af04f94e4cd671330d64b429d354544d429d331dc2928a941256a785c91512b4cc9b04d54953cc097f07f06716514b15aa48fe2922794e5bc2853f10e25d3709f29241871ca4941236a791d2fe4ccafaae2bc53d7342c4d42549f1712c4a089fa3a11a1dcb909595122c2946d09d1dc970b114a54895852a6623a9f95a0752224744084094a538b127e2a44f8952ac29c8e9a211d26a4f8b2a221265c85694a668588772bd1f)
(br 81
(br 156
(br 118
(k 1 0 0x0)
(br 113
(k 6 18 0x18a294294b7057d732364c44c48da564f8c52f453828a6282ce3c8961bc2f92a0c21d47d18226cbd10222426c25561112214a114e18a5585e96e0ea314a28a72c4cf)
(k 8 21 0xc621c3788311a5980be8f95a28412e8f97212e12e3443499714a26a2c47b47cc50688f63b82ccc5059c2992e9d94f26e15aa583f47c7f1a5097097624c512b12b47c59962378628645892562c418555c5926e3584aca28b91149b92e8f9260a53143787f1264397a0ad47c0be8f88f9068885e9262543b8389a24f81d4b911f2cca70294834ac3384196d17f14cbd0be0bd5bc4dc752564d85894e14a0531e4bd47c14a4593708b5ac4f19b0531365e92a2d62f49a99b2822c8358c667831425cb129612e3f97a0ee578cf2ac1163455113e1dcc309b8b924a24c3a8a711a2844a8bd544b717513515e598b10de24c3b85794e0ee618ab02847f11255c5896629cb796e0b15c49f13733c29c2c4ab9661664dc53ca993b0ea3f89f2dc67afe0b32f424c528972b46084b98a08314ccf1a203e24c568cf29c166ab93e0a633cab47d0b)))
(br 136
(k 7 16 0x5386f0e30afaa2514aa8850fe538be588598b68a488338cb127c38cb715e0b91064b84b8aa9352c6136589725e84acad29c4ac9f04f8a2a6a4944e87758c958a529629c5796615a2c4ab47c2765885ea5649c548a71562dc20cc124a678ed)
(br 141
(k 8 20 0x1669d9230b9a7648c4a89d8a08ba941524e32a659caf885a9e48d7f24e4f82cc85afe33c508c513629c0b8ada9d93e59c27d4938c5ca5a1629b815c15c7f1265e89d1562c42f89b9861624f89ba1629c7695a0ad1368a8c519e29c718e11da98827d732ce4ec9ba6a0774541dc4dcb326a59d0b13726c2b4a703c8d11625345b8a927cb795f38c678ed5540fe24c4549f2f4bc88913a21c12c618932bc5382de5eab218624caf29e13c30c57a2a1525398a07114e4dc4dab22c4448cd33c708a09c69585645096227614a5e8c114e2dcac9272be718af19e3b51d)
(k 8 22 0x13a2e44687711d2f44ec2c45794b2f44f8ab0a730cad0c526c9588589a84d4b9966474b110b2e4b7256ab842cb30b318a2ce85a9a15295ac233c718ed23e0bd0a72c51f10e314618e112b14a678e31da0cf0e34ec830ee2b42cc9591f112256568d127c4ac8726e2565388f8cf47442c4391d23e29c6789a94d262959412460e34ad3b55d5107199e16233c4989527c3b4ad09f19e8ea4e13e47c708a791f42c7692b26ea583290b23a1dc7196e608137554bf857a5627cbd14e1554dc5994f42c7695a4d515052aae42c344e315a3148a885a3e18a4accf15e9684989589594a6287710e25c4d4af14227c6885296652c1351d4c514a304c315a2e4558b70cf3342dce123e3b525))))
(br 96
(br 102
(k 7 23 0x55afe554928be48c5291d47c0450795941e4a5444449620932c50b1c2538998ee5689517a2841fc29c10a28a5696526a4fa224dcb109f2ac709660c32945e9a225659c619372164381948593e4cc9b8859334744e4952dc5c8e31353142f26282acb14e45084952b2e4aa91d1c627ccf)
(br 88
(br 186
(k 7 18 0x5ac832e25549b12a38c5589316621c3147198e0679066289529c5b8214bd11229c4d48f92a3b49f05150b29c8f9651da2d6638e12b45441bc49ac25349aa3a18a23e44447c4551423eca99e6a4a882b4954743e8ed0c538d39)
(br 193
(k 7 20 0x5293913620443a923b4468ca2243e8e30a731410a2f49f1c646c9504487d17a9c8b20a726c1d97312a2cc2f49f18e384ad11f0a72cc71a3a15a3b4498950fe4d46187696617aab87690e1669c91123638c6286715121647c888b326a27e718c51da538598ad18a638204a72724ec458e322231c6189f33c83)
(k 8 21 0x4e8ed11923a5683d85e8ce4a93e1331da42cc991f0fe14c470ae55c339064dc2325249c885aae28a295112b4598ed29c1732cc9f23a1ec9b92b14e438888b30ad42cc70b312a5b8858830fe4ac6398a12a0731da294b592b27c4447693606d1121e442a2214a5c50b1da538859112728d8e103295529c8c8a51f4ad10e38c42cc50558ce2d62724d90630c4f99e2dd6704fd4925a46429ab191120c4445905951f246b1aae15ab89350ad5543145685694a9c856a561da2551b0ed12a2ac528c315f24c6729c236b2a3a16642c294e318a2164451f31c0ce628314a51492c647c9b16338c6190609538d55256474cf0a52725b85e85392b1c242c7695a2c22325993910a4a8a914526a3b45927d91)))
(k 7 14 0x25619e5389a96e5942dc59a3a09c9c6274b72f438c4d9062b42dcc70a71c625629d6715a708165670e32dc4193f1da4382aa2249996e2944ac719752c2102294c533c8d92a1e4568ba13317a0792b51f254768cf27c42c2f51f25629c4e4c50b344447c8889531c29e29e4f9372aa59885a3a5b8c31c23b54b)))
(br 91
(br 113
(k 6 18 0x889620f2266244b15fc2c487096922b882a657d753064ccb39a113e224952b22842f551087295391272a64cc565651452951d09f2a427ce1)
(br 89
(k 8 19 0x15507f3345691d03391d15a22c2be1797f23a23a2f9351fc2b48e8d615a336c891d29619c4584449c91d6457f30612e1fc4fd4915a1f8e985f11165c9f4cd7304093e22c4695506b2b44e47f53cb10888a128a4d49984d12a234b1133334890a785ca7227446aa25386688e9510451714b4b78852929c93b13346cb11332753704485f0fe4dc4693f06918560c60d3911a2e2cfa9e13ec88b9a3a588214284a528a254b119f27ca79190a4962c189d1125680d25892227c1a48c81a54f5c45f4bd1394d44692a17a55d1d02f87f13a1e44490a1dcad5d413e554b113553c2c53902f53f5353752c474a917f13b13926aaba9e46c294a713f2725bc5657f4dccd0468ba2f4b942c554708a495a5fc9b88729649515)
(k 8 15 0x5899e27c928ad0b12e42e25549c85787912a4544e856a365e82f54b4cc678e14dc4384e50b0de27c6799a3b88884294a09f49c11427ca28b612293a6610a1fd3705149993eb3a1658810aa4a164b48e8a6a669f824e5893111a859651274b54f13914a222568468ad139294888afa663c81164291118f4e53515a4dccd0428ad1423a8349110caa924b53922c22c59122589720515372c4ad145584928525712fe494ba94b05894b2e55553d1512d24e4dca5925384a7)))
(br 86
(br 118
(k 1 0 0x0)
(br 112
(k 1 0 0x0)
(br 97
(k 6 14 0x2bc5fd2b23633469ca6814aa48815342952d1514fcb124a24a6683f8931a2204548294851269687746c59d1108e8ce444af29c4cc9f)
(br 94
(k 8 16 0xa2a222e420c8f92648c2368a8b79150ab47c26c7b2c40be588d608f9564ac2b8f246c3598a0a15549356416242c8e84b4e41fd1525447c1663c8d395747d5921657812e6287b126ac8ee0ab12a8f90b2221590f68f94d29e2ac9b96226cc71391371571372928f87f4e44e44dc79314af2d612642c952222c54b047c4d951564a594d2663f90b12607d15929aa291d1e44a96207907f564d1a3e0831f45254511f12a644a2ab25885994b42d3914b2a49f)
(k 8 19 0xa7066afe53d4129a2553902ae5fccd0c22cd1f4e51d0a746c29e4182f81b465c9fa8a61452a224dccd0fe254b0a3e11f5642768f97f4441241f42b25294247c2143985705747d11524294889060be165444ac92d5243f0dd91f5245b27c20d3712a5981ed1f25623e4f93603b27c2ac3f96f07f10a4f8b18450a50a54cc14ca5a7e6695547c30a66a56205112c213e8d859d11534a709323e1269f98a0be2b22c62e69d8c18a72b29ca22292b08888ba48cbaa3e1721562cc418a74445296b5fca685651f13e4cd2b1394dca798e588af)))))
(br 136
(k 8 23 0x970b1274469720b931c4f8cf05c8679062443e96252c508ab13e2bca510e26c18e38cb10b129420c4e91f27c5796626661833cb92a4850b123e0f252c998cf09991f2e428a1068f93e59962428438719624d838cb1284bd0b399e2ac8f84accf0a547c2acb32c4438e329c768e1004f94e2451f2ca266b984f90e1564cc972c4b31864284ac614a728a26cb29625c82562563a9452e4850ce5944f99e5447199a01248729a7191f0d609b52cb908359c2e4af19a5e89714e0a292b334aa972678c31c23b471)
(br 165
(k 4 11 0x20c708912aa27c9c91d1563348f8ed)
(k 8 21 0x6691d11a294cf18638c7682345052b12a2cc8e8a513eac826a4556f12b314c1965166ac89f09518aba97a2164543a9331262745093714a29c870a730c04f92a1f4988a51e44397a2a4508a738c7688e9c21c66882cd49085a6e3b539139282448858baa722249b933172314768cf5cc09f4ec539372ce5850b19eaa8678ed65c17526e85889266644b318633d71027d0b1da59a3a13329c33cc51612b28a89f166958538b29272cc4188d1232f47689314a272629c65882ac2ac9b14e678d116619e1565398a18a34459a161663788590e16229e59d0b27c7199a139142274e311a5c48e9351da3845485e8768cf09f10e13e67897254529c62240915353714a3b4c198a14261826eaa93926cb92c40fe9b82e4b12aa1dcaf13e454454629363b412a5c8a89371da9c89f23a678628ed21c68820c24c2749f254bd1da3144b8e10b12a4689c6ac80bd26c7513925cb915634426cc513e38ccd1ed1b))))))))
(br 147
(br 109
(k 1 0 0x0)
(br 118
(k 1 0 0x0)
(br 103
(br 113
(k 6 13 0x214b725609529d1d11e23a8888b1461469282169c85098aa789d11a16254c29d2b4cc2769ea3a236c3823ca3494c10c12762fc468c52a42669c88b146474bd)
(br 145
(k 1 0 0x0)
(br 95
(k 8 17 0x60a721434cc22c5096e8e88e93e2e2408668a528c13e2a6459462868e97a23a0c123e858b732a30d392d60b742cbd25a55d3508f9822845e8c34ac12e27d4f16223e538a18589865cc4fa3a18695885a6a8d809f4e5335ccb393725655ca196b2369d85486919a9285388125622c14e4f84f94a18c274810a71f45548b304274c308b2e430c4cc2142709f5156d058a66204518c320c2143d92b2e4bd0a52562245c91d30692808f5248ca6650c134c35c44aca717213e1a4ca84faf242c61a720f22845ea3a0a127d2533511)
(k 7 20 0xb709f8b5a86419512be3343a9452668889f91117a4acb59432aeac972111143162b591b16e53cb90c513f53d5924a083294ac88129d39053a7220c23226c8b0c6272638bd44495ae216e1334e5110754ac55cc50960c3444638bd18a28c92906a689caa616214e08f53cb923e44495a721572724448f91b1d460883256aa89b24a9a8544ad861a564d4b92662668f9374ec4f91d))))
(br 112
(k 7 17 0x32d3d24a4cc9f2b25388e9430af95b2968e91b2860932be1965849f4756b1615644654d3069e8599612be5c4a192511d5345288eaaa63c5698329e9996e19612a17c0ee328998e227a4a85491e284568b92742542f8598de588998ad2fcb727e1623044e85ba86494894ec23a23a4e8a52dc928751064ace3)
(br 133
(br 91
(k 8 20 0x5e8771390cd08d2e45f29c5686184448d14a29aaa89681f9394443349c8ab07c5295a2228e8b310e53a7e26eb781665554f29cb791d1bc2e253844414d214ad11624c1fab614d2b54f29cb114229a608568ee4ec5e8c327c079274538a694a0f44685294f12a569722cc15abc8c34441d49113e4744391e0a547422c85112029a760c36cc60a92a697325a14a8d82f84094e22d1109f5c4b10aa8b10852941ea9a1644cd112e42c421d1b25412a29c9f97929e5885894f0ea1e48b08b2e461a721124cc528528a25aca785d0a713e1ec4b48891658845a7617223c4f87730cad161052a729682a2274795c43aa222664453b29e668a98ad2d60d6269770ca254bd2fc29ce3)
(br 99
(k 7 16 0xc115a27c558bd13755c57c2ac58af227c22255cac96213e5295a5382f41d4a55fc9b8ab1ec2aa47427cc10c14e4b10531660631660fc26e25ae65889f2b62345291629cad5ac2b25696b10a0b32ad3934427cc30ad2223448f)
(br 95
(k 8 19 0xf21835654916b28a5e8a29492945489da3a0a31164d41d451ad628a9997a5642445142f4969455ac5c9161f4b10b123e538514b1294378871a21461dc2b49f27e61a7212a27c438a794a07527cbd23a344214b884288329ebf86726e57c27c418a504e2c443ace6185e8a512a12a588455711f41395a0b15d45286f1ed1b0a30b92b43d88713e47815a2757f34e46c29c458c39452b56b0a2a663d9622fe0ea15a1d48b5ac5197a1462b4b599a03597abf85388b2c45fcb909fb461acb9b2e0cd27c2257759c478a330d1109a9710ad4b45fd3b14f47c29459cad444b113b474c1)
(k 8 22 0x344c105e9a28d82e4568c52ac0b33357118a38c27c5648fa7223e8e95a0ad4fc1bc672ae23e458a65882c4568874fc2b49f30c2b44f8c30ad2ae27cb153417255855a9a23a618e206685595a428870b5ae24989c8d258858a9a15a8f96508f9629a88fa3a1626184385123e2725591d294c129c3d8182538428930b947d7910e05f29d8715f09eb588f8de588ab13513510a2cc5291b3444a97a09e6194606093914d4f4c310e254484568952ac234a329c8f04f8b926a194468890a295a2f21872b4cd564448568c399a2054b07913c1d5210b92c415abc98265462d332ac27ca50339561dcb313f30ca710e38c5ea2208115a2be8d8ada2215a1bc8e9260de528ad855a368f8b398615a2e48f29c97))))
(br 136
(br 143
(k 6 16 0x6689d0a703ca664e41e49a83a8cd29c319964f86f09f16129cb317214e27c970bc94e5f86696714a4d45c89a9961965fa7613b4cd8314517f15f32c4d86f13b2cc4b8b914e99aee58925)
(k 8 26 0x9716e56c378619161662fc9598e27c0fc5145e4b72b46686f18f04f8524b5791d4535231260b093e569535ac2a63055f16e48ca685b97e43819a9f95a558bc856a724ac8d0ad2566194e24a03b96e928752fc4d8b30c32e44192b1521212dc668812465688d12605693a6692e16e4485b94a0c31024e93e1532fcc105697223c468a524624c1722a65f96ea592113e17e11914432c870458f2244750872940f245845aa60cfacea98ee30cbf2dccd29c17222ca70ee2744f8b313655824cb72f429c5e98e0892b49c9732560428ab2c2668a529c8c9731120652b49b2564d410e5396620c9f0b72e432c5cc4f86b09f29c95abe294c7017c9f2cc6f15f0535450de274d2afe9d82cc3794a2144e96e1992a48c9732868e8a98870c6619350a50a52dc5145293e11661a7227214527c850ea4d4bd05e8a554d2b2fcb14cc31c5b8258911065289297e16229c9d1522f4e3))
(k 7 18 0x2ac2360a511e538bba7e5689730d2306f05895a6193f04795aa684aa725b8618b74ec2349f051a720594e4b71229a8244b72f453cbf13b4acaa82b4bf092aca2ca608b129cb9865825cc32fc4f86193322c498d12f446c2a48c8c115a2c4c32b62ac9d1510cd2b412a4dcbf2f4498499965b82844f4bd1625b8a191b187284a71264ec5f97913b494689c68e80cd13928d5f0f2498569624f94315631d1f)))))))
(br 143
(br 118
(k 1 0 0x0)
(br 109
(k 8 21 0x4cc1723a43a56719a3b8b1504126568cd1629b828a4554129e9d8d12eeac84794e55c638558678b129c4f8c107b162274508d12bc63a4628217e3345c8a093713e58a7612316220448a822744a8cd29c638a226648c4e4468e9172a08c71744e431caf8b295546d4118285821433d25146276599452344889f17e33463815e3392a1824e8a718e588d20579252e45995913a2a89f1462ac5883f09b85529e469821d2304858c71662745f8af1a235a6a27253c48c9c8e929c99829c469722fc74a6a3447505948d95e6888b26609da3628c9ca6e59d4113755c9193511b33c608c72f455c344568cf18eac9890bf494bc82fd333a51d)
(br 133
(br 104
(k 6 20 0x304558348cd05594a5694e0cd1461e4448853043a88d14c3586096608e93e668ee11a628b915e2ae0a34e49f2f41e4598c50ee47429cc115e4789a8a52b223447a6e26a4dc8e85e8b92945397e182294c7)
(br 94
(k 7 13 0x19e51a723e8b888895728a585550a947428c599374e4292b393727255c638a60bf4445991614b4e4c5504276be91b15b0752a44f4b91791722c91b088971184a788b2aaa48638588c71f4126ab8ee14c459370c72fc4ba72a095a16631cc1)
(br 83
(k 8 23 0x59a365281e428a1e47514a244ad056aba8c99a225111421a44085280a51e51123a5583c8a50e92054112a568690a54d4274b3304578c713513e5f8a911a28216528a468752aa4d42784494a116668b32ac07e56828a568894448d146c39722364645698a15f126a097d0ab956ac89c84a95610a10a55a824d51b0aca364d4a28952aab8857cc509fb5a654ad23a2545248e94a608af83c95526a9c94627208908e134851725584288a27a328a54446b4468ac94a7484680fc2dab263c918a511b27c18eaa8558f211232a4fa7e09652a225686f05c9165185c9d20de628ea5886684aa72272608608ce1c44f45f88c8e2305110c12364f83c91e28c8e85945648888929e5894a4849a93d28227a5c8a793a28a11a9a95223ce9060a7212ea08a3314cf)
(k 8 18 0x668cf018e1ac8b4e41f51110625cad23613912a564ad1821168897e588668950bf47422c8897d27e529590c2594e90b112e378b08bf2e262852cb12465149f9392ae1bcb289c8578b93a4bba6a2361f49753c0973a4ad1222a419cc11720f26385698a2925f937059897012c855fcc70c7524ad0c13147488897218e20c184b90ce5f8668bf18e3e82fc9712628c74a6e12e27caf0971bcb104b97e2729b8af017222638c11370a62cd3b15652860827a46a6a0eaaa9723342363a46093a5f84f939294628c733d41))))
(br 103
(br 98
(k 2 3 0x162a195d)
(br 116
(k 8 20 0xcd26e25c9a8474970de27c3394a04b89b2953311a18425c4491610aa094f2c412527c3493a102508ee1522ce928a52bc246029889136b188888a99937272528a913e5887915e4d44794e0969392921f45789a574116998aea3a52826a9e13e9d8998c64fcb119a4d49508b06912b56c8d16233413525c8b14e4dca50515331a44687b22a53c444b1276494a0846a6a3682c54f1364a84292526a4441394515d2825948a93a0ea4a8ee5c8ab8348a54ccbc827c34aca274a715153c1dd3b12314a46810a474a529c2e93b2c44084ea820791724683394a085294a74d4c1)
(k 8 16 0x274cd2922a42c4a50a55541dc5549c94e2942146730408528a4184d5049597a4942f4928a70ea1f4304a5142b88a08a70a71dc2e84e8f6276928c7119092a7e4cc85163304478b18f6418485252ba4cd710830f217a5f844962528a28b12ea27a1423a97a0a731ca50bd1642955d4e4141334bca725c4aa93324a112528ce09c8d25644293d13d4d5773365e456c52a8228258a565c8888888b120cae8a726e0a7444cd0830772540da5284a93e14a588a329c4d5373042a4304548d24ed2547444523)))
(br 136
(br 99
(k 6 11 0x17e32c15a27d3b12645824c792969183c8a60f648c2b452895a46458af84185f87b1964595a4f8658a65883a8851265385545f13305b05b214a72c4388b314a55925)
(k 8 23 0x15a29425ccd11a08b29cb90af8598fa4f8af06108b27c970b90b92949e80363c9962945f8e901362d88b1d2af87e568748658ca99a2459b1d49f11a538318de588568bf196224578815c41724ccb10572fc47b0611627c7b03a460abe1bc3f9830c65888f0569165c84695e498528498a527e2044695a1fc3a427cad2c454824c4f94e4945c996304478af48c1424f8af17217e45a7611603a9969d818ccb0bf2955f0bf25c04f94a16c5984f866cd84b306af94e1bc25c7b1262bc2b5230459724696214e6080498f218ca0831aceaf830a765893e25c4792517e668ce09e93a14e5696327c578b91dc0f24f4a714a2a43787f0428ce08d0428f25695557c9f94e5880b66683c8b92144e88129c6085524a29523066abe26c7492e03c95a5c89d1dc9d88f15e5582745593325cb38932ae0be266658bf13d09a856afe1ec7910a18c52a664b84d53355c4cc5f8ee4f850465a8a5d4528b948cbd))
(k 8 25 0xa524ab882b44cc8d22c4eaca116ac9351411b4549722048e86886727c3447f1351571623389508520c2542151d14511d4cc9c89d14259ca889f294475a132a1464758905290a3442b89f1562b40f2a295729227c9693d24c4eaca2ca255350214812b5410584d113a528550da2c43e88910a5046929c14e8e829c8124c27d350ba2347730427a5c8529621369a92e0ce23a2c22668eb021e4ac8d12824d4a717225ccb08e95a4785c85384749513a2947d2c4af019c8923a45404d0d29a9a25385397222a9d85c962528474474812c4ac94f2b42949d04f95a335412fc27c498a313332c5f831ccb286285231230cd2466593717e2acd10688ee2fc4b89c8c732c519374ecbd))))))
(br 155
(br 118
(k 1 0 0x0)
(br 103
(br 98
(k 5 13 0x4e44e55946cb29431825c49283aa824ec4953512d2b241963)
(br 116
(k 8 20 0x10e08929c9589725a2924e49695923647431d2b254b10531dc478a30950494871d44cc4589314e469525b81251dc4588f1625b8930fa548508691024b4498851124692b1064e89688104ccb72a492a3a5f8a89652e610aab8a31525242fd3b08523c2c4b7126528508508a711e5292d30c25648cb28a912618913353d231065cc25cbaa564ec8d292a690b0a512655c5452b4d425652ab22464ad410a52464ecb114148413f0a736c6191ab29752aa4d4ac8950b88da52a365c8aa8a292a085254b111d1a44094d26a16729cb9851a562922844097e52842a8226a1464a8851422565291a6084788b0224a530ca113a14a594c112a16e3b8484c320428c4ba822e4cd)
(k 8 27 0x61ab21ec4793d146304998b71390b14641628e822d2d1462928ca7223cbf0b70750a91422c8408a91623d8428fe19a518b72fc4e48f0b10cd0da234b914653a3620c16e8e9412362e49a9828584ec47a561420fa8e8428b11022548e94e2fd1b12b4d4db02e4834945b816eab95250d1d11d5344753514109e9528e96b46ce10a108d4ac5051b02e51b214928892922843e8bf91e15c348872561c42589d1022a4528cd0b128ca705ba4a2564d45194114a46ca71d42e4c105ca565645e8b12d6b182c51b47523)))
(br 99
(k 7 19 0x6d8b12a224a5144a8344930c32c46d8428db1965685896e8ea662a29d8bba6a12a2c425430cad29c4cc569b69189594a14348c9a93b17e24c5b8cb2f42c4958d11962f49aa2a31413f2e29688716e589332625040c35dd1910e234b589317f2dc9a85baaa4c54d2460538c360457a9a29a68a3a0be21c5b89f94e23c2dca51a2ab88e93936c0a527e52d1d27248c9695a55c6097a858e1)
(br 91
(br 112
(k 4 7 0x4b44842deb5a364b53d0afa3a9997f)
(br 133
(k 8 21 0x1669c8598aa97e36c9f9428e83a45ea3ab294114d4c44fca78b314a52c58aae23a4fd191235242cd1525a02fcbb87f5351d12a0914756b26a53c8a92d2f44745f89315a5884549195527ea697229e29a5f98215a4788e9d245846846cb114a2caa088da664d49888da4611917c6d92355c5c51553c968295192ca11e918a4a2a0fe1428c91d1263a95707f4b57f08d16243822a588cfa36a484e94208d94a3aa5a0c15951d2fc2b258848ca48a12663057f2ca46d4d26a0a553446cb155411a5053921c4e4ca8c11261622b4b2a9a8ea7e5389c8cd14a2b429abf8a523c1fca49d21624e49a85194a2a47485697211636c5c93a5f8b28e910e2721235fcaa94b23a568e953496a7e618af)
(k 7 25 0xa7a9a0669162043349532c5388d0bf2a4608ad02d29f8b15549d2a6494304a728429c9347452949165292a092d23699935276186186186588cb12a16230c9d4f40e59d25c4a99a35348d0a727e0d66196218652a661254fc2748b186304498658952c457a3a9185048d0a689d97217c8d15e91819d1b2424b45793b16658819a254a0a468dab20c11629995928a46c2cccd4744ec57a6a6d814e26a47a464ccdb45436cbd)))
(br 109
(k 6 13 0x958b10b49822e42b4999628d895069056ade9d97a1829a82c41d4aa97a1a23d96512a8d88da6223c609351394b50b)
(k 8 22 0x4ac55453429d1d165274a504ead6a0a6610a2053d26a2f423a2d64ea3607746c29d530814aca0a6619aa89863148a8528b5ae214aa09651330afa922e4ad2aa2829c81ec7d53c554d12f44e4514b289c85d53924442ad65e85d16b2a42c4a511e304294e911b09114e52ad28e82829f9622cc3b8688772e65051d116ac8524a51412f44785e94616260853a9a9a8688a7a766349c88130231a46d491592d6b88285652768e858a6a2bd1908ea3629a9ca6215914e588d11332ca8d8c126a96852850ad60ee8c84588169c999310bba9abf88e87e2e29682924385708714d3f0a914e3b8af14a0ee14cad07625c2f43b84758f14a4283f10e418138770ad63caf96b19d1b0d10aea36528c523c5c40ee8d93b296504bd23a23a10a8da9a31e9a9461651674eca50ee504b98ad13f0ad1dd1d135524e930c63c63cbd17f16746ca54550b))))))
(br 159
(br 99
(k 8 27 0x1233a42b42827499b0bf5fc5c9594b4aa93923248414550d334749a891a7656c15a91aa233c5996224c30c5d4aa9455444f488ab256c23423d1d07f444cf057c67b0a888954cc504890cf29414a2f51124c1d25444a8bd27a5c8d115a32d234ac48c18691865abe2ac5fa224d414a9599e5389298a182494e31c213e56c8e88d1261e44a8ac91d2c6b586b0ad1dc3d8ab84ec7b2fc0f621cbf03f444558c30de33c5303d8bd2fc6b0ad56c10e5f8eebf86191e0ad56cb309123a55cb71c6858ed)
(br 103
(br 91
(k 7 19 0x5388d12a4945e8998a48b92365f92528619a14f3344d49d08b2944a8a908d17e58a16494a71d424a24a294bf4cc359d201346689542c5e9312ae50cbf2824ec92afe46cb995b4742548e93338c069081234a0a9e3048f31650d23)
(br 83
(k 7 18 0x13a4589f102224558a915e2947689a858a3a4c44748593e4b4919631574ac4193902e4cd42ca181d51b4d49989f0cd474928b795b27a18629a5648c708ed444850aa93912b24666972294768871523844a88d98a47850456cb393912d4d4a69064cc98896a2246d0b05fa220bc4455f07a2222ca56096708ed0b948c152889231262951d02856b0ee5f91b23a0fc4792327cc1)
(k 8 19 0x959722c46093906d3a43a45c9521ec2fc831252bc558a48a09d24f8bd08d38c628ed0a111d11d254a48c110623a9293911b2564e42f4834447683057f11e474295392368597e26623a4b45cd1b2fc2c45fa5617f256998de22c275411912ce46d250bf30c4acaf3a44949c8ed3148713b0b923c9a84745e8c546c19a4ec8755441b0e019a8ea3643888afe20d874cc3049989b15e222594ac8c12fa5344a88d26ab39d2111182b382ca46ace74a46182284748930e92a44d8e31c207d2a4af1112f45584eca7a365c80de5c92b3a52311b31476aae16744459ce918a56c3a54f42c2225f8999d219a8d8ab11b09eade9589526a5c87488da9e8582bd2b17e5e88d9c6216628ed5dc77)))
(br 145
(k 1 0 0x0)
(br 95
(br 118
(k 1 0 0x0)
(br 133
(k 8 20 0x13e344ae98b09f1115dc4d4bd30c8e814a304830a52aaa48c52c44f862986083444bd07488f25a30c832923143041d2ae96225aa08d12945eace11b0b23047493a1ec628bd17c61cb392a438b393553c56414a5556714219a9c89517a909352621651bd1b15544459ca48bd62c96822d4f04291122d390b105359432a295213164ed1112a9989c9114b422c5c85ea5a3054113913b4b4669864c57f05049d30e2a45f18218627cad139294134bd1162551d2dc0c34449a8619023b8a507f0b930cb72c62b814a4455521c5689682d91d29a27cb71492b419a6189f05329428a221a72151b5fc4644e4428a22bd4f2be15f2b459c2c4ad2724d488a362924e48892d02f25ca2220458a5a484b5890a9a25a99afe29a5951d2dc7529c29ce3)
(k 7 24 0x5b8ab9692568e88d97a4d53301d40fe3b943236b28bd116214b71026549a8b394a9992b133116494cb93e8885e92b30c2942ce5951114123a10e4ed1155c13e99a7a53c6186196e8d830c8717a2664ed114acb113328211b16e8892b2c4890b70b72a626661827466a3629a6195f4f51129c5ac6193b38427c5b8c1256718c5)))
(k 1 0 0x0)))))
(br 167
(br 103
(br 141
(k 7 17 0x42c2d94e14e7193e25a505530a6a929c8858c615365cc789f2fe16238c5e8b9554970bd0e314e9c8632dc2349d8bf0ac9d2a09551dc1dc5395f2a625d2b0b948c1a45b8a115e2549d8e90ee5340a0a462c49c92d214a72e4608bd25614e5f9b612a708ed)
(k 8 20 0x1821829a9412425649d8e116e3b44d436d2529a294768a91622f42e4c10c131433a4612a3848c91529a484768755540e2628314b129c9696314d4940a750d234d49d8c10ce5545b9461354ad330608e12ea484aca5628c494db1da418999151462a291a161c242c5e93e23218a38caba76276608538a34ac4d5251da9c82a52b22a4b44d4c10a92544e9590284b723c4d85ca5629ca51490a55349e93b13a26c9696211a4ed4116708b26a50ca728213ea292d0a52c412a234a70c1294549024ac10ac492d26c1412e48d15128a608ee11a6380509725baca27ca086723c234c725a30455c9b162cfa4613b24a5b97728626c959570ee6682925387f11e9988a8ee504ab93942ce9))
(k 1 0 0x0))
(k 1 0 0x0)))))))
(br 133
(br 110
(br 143
(k 7 15 0x9f2824c94f28e4742a29a84c8b8947152515350e2ae85f98e9784c95a0d623c2fc8e8950cd23a4bd511315fc4bc9aaea6089890a15d4bcad08f49cd114f2ba141554575474d451c989b62aa36c2554729e3789a8bf28e68a3622c132528a0833551264a593e2b6554b389aaba2828d96613d544a59415e45049394b524294489290f22e48e93d07d524bd44431cd5)
(br 95
(k 7 15 0x1624744c45682a4ad1326d88c94a11d2cc9a96e0ea9da9a0ea0d60d69395a5e8304b326a23a5e96b28c1292f5371315944f93b15d4f44289892952425a9aa320d211e21c851192945e9a223263a5e17336ca485e9495fcad8454bd53c36d1911d4d423a5e8b39b64d462a621b6294474992a429420c4a97a68a3613d17a4cd531672aa504a3a6a0c34f45e94714a5554913d31d11)
(k 8 20 0x969332a2534a2888a7a22c4b52722a17922c4c84548b1326395a1129a89508b2a409893e4554f14f2a4b712236c454d1091314608b923c0a693ea483f09a16e4287718aa78912621ac23c9895a8c91d0548a7aaa9a82dd3f1825685285095a11e3b9a20ad3545e449c774b44885189996e8e893a6248c9492f2f458430494a9a2a4668bd16225cdb4dc12d2f4889aa2644e8ad14a28c668a918a464988db13e2e4689061752644752d2922e61520f256a6e5744c8db2ce5249aa9a13e9494f22a29a10a56a322b24f53108e88b2dca39462ae2628e91903596e23a2c4870fe51d373044cc5255711e10eb3855d4110e9e86f1470774cc7f08ea62bf823d3d56c2442f4772ae51d4f0ab14a2b51913329e264b746c27a42899a92292ad8a3a6a29450555444b3)))
(br 106
(br 116
(k 7 16 0x508af0c30538be3149891f0fe408388a72922040ee6295a2844195e14f2a28a9492aa64a2e18a292618da2ba3144784795e2b4a906484694e264528a94d426a62a2e464a48ad2424a85488514a25c558a7126458459621922b4cd)
(br 98
(k 8 19 0x12f29a24296854a7a45c5a4aca2a4d42253112d1532ce45cae845cab14e4fcaea5a15e28ac08a2a5a5344b5594842a49497a1123e8ea4d498aaa242242969171a127aa784cd2d1215a429c31c53ad630c22cbd22e4cc9b82bc8f94e2949791712f2f5654a4548908792b214222c5ea524dd4f55422e968a522456448453cb14a422c890f22424388f0398da2c43e92a25a1265392e30c47cab95214e45ca112925a4d44a91f1625e8ad82354f48445d2d0fa57ae215914e908a927a2f44853107945d47244514a693d24e4548c8509562be2ca978bd25c5988ba3e18e45c7707d11945c25ca92bc5749088b23c2c40e64983595e9094e2ba2bc599330b5a424fc61898a2e8c85891214e224414b4ad04a453c998de4aa6a16655d530b309525d211860de2b69095e12112147c8a8de0d62424b9865485894f25e4848a95314b25e484af45cc9)
(br 86
(br 144
(k 8 21 0x1863320752a4a70c329e4cd5913d2222c43c88f94b28a51c979655655b5542e25f57f2ca5d4ae91525a514ac83cb6a1264c8498a91324f4a702aacad1af262422ebf8990a7afe30d590951593345b94e9885fd3d2aa0a94f55b155254c909115213224cd494a49c648cd17951432430d7919a9e84aa5a624296c497d192594324c70b298b220b729c31c5e91625e4fc939864cc5fd1713d1735354f0bf97d2044f4c96442ba358b10fa1863c82c94e4cd110a28f20a28b95926228a51c528792b24089e95d2442dc6394e325655242b29685593322ebf8bcae222e292978a7ad618e54c52467565551334545ac5791f4f445c1e4c71172045997104b12630c9959453c3352f27a5241e53f53519)
(br 138
(k 6 14 0x27a464c70ac87529aae84ccc754c1c52f1ac2bc618a75244c8a48f203c986a48c72a45ac22d1116629cb10a48f22842e92d25e4c42f8b145c11630c3ea7a2be5889ea62264bd)
(k 8 22 0x5895d4b49789892f264c70c925e2c62aa0ee2bc525315d49503fa924bcbc95160c4ca5a0b725e96ace06b0eea483591aa5852d2d1675c412e8f931554ab8a1334184a48992c43ca2e2aa2b28f952262a685ac9891f133524a298e18e4fca92a69385554919a22e5894d2a64fd1b05387529a4bc4581f9864ccc72a62628da7a2964f40fc2689914e6384596e112618266638b72844988f94e588cd0ac8b75c459d4d1622ac4ca5e2664a84dd4b02ca7e2843589f96259c1fd3729619a8f8971c12bd2d0cd4c41fc1fd2d4cc554534a125a20d2f45c29a358950aa18645c5d0b710245c2ea8a54a32117162594490ba254b693d0b214b684bca621e4bd0a392f22c13d1494bc8b31ca98a4a7e998224ab29c0d69798624e11e9791f2a44cc548c32f511)))
(br 89
(k 8 17 0x3329613c254af27a096288288fe09622c3f29c2b8ab15d1120691fc3c8890de8b89b9324cc870a594e14e8da3e06f2241bcb11733268f84395e4b85883e8874f42642648b94e21d3109d2bc2bc2bc870af1bc3f92a15e15e53857a9e12e8f87f2841320f84c8de15c3353f0c623eb785e921262be88f08f0731bc6690e22e0d6438a90de2745e95e4dd5520c2a23786b09d2bc3f81bc669124841f88b85790e988a11150694848891712ca709914929e2bc8f83f26e4cc3b8a68af12c22e4483f1fd4709691722a4849b9330fe2ad475c4638284b282c8692544c84c95ea387304a8fe2848921c675fc2624b8ab15229404b4a48506f47c1fd2d2544b43e8832c44c86109686693d53c45c1bccd47c53d330c24b87d14a264254a484aa661f445cb127a6388f224c9)
(k 8 20 0x9a840840a9e33439a4222c2a4c10c112d02551727a4fd2d1125f42655d29a6384aa321f445cc319aaa829a4fc1398e2c48888128431d3d06f464668208285851a46696e908ea00da9492a4647527a53d5504f4618ab15e5088b14a2c43694f555211823349a8ce1620c3484770772244848127a04f4845793523e30453531162548988af16e06b2dd2125547025a2853f292b288122e13f254892dc254a90b72c45784b495292224a680de4aa5a4455511a1f45ac49a621550fa4f47348448444ac66382085092a3342dcab23e2bc2a4c353c91)))))
(br 113
(k 8 23 0x49c2f44dc9792728223c378d14a491891897a722b6aba22146908a716e9e88b92716e1343699d3025cc3e88f1322343245e8994bc8d93b4c40a34bc9c91b1824f5370b727298845ca116e304ba8715744f4d128296819e9ca7a46c2dc22e9b89496e46c9e8d128296845ca331422d112f5491310b74f48d9212224e8968b713246ca50b70418428832f4a788b992aa8b3ac61125ba5e17a3449f0508b92f4438c916e888aa8b72c24444fa928a8295472c64c4314c913e4b49ca6a11527a4b4458639a29789f22e4dd19)
(br 116
(k 8 22 0xab1262349893707708d14a4a4a71a2085234ba98d13f14a59c5188b152aea2e25245c6d47c17d2f11f49c4385792727e4bc6891e0a714a3e86d07d2bc2bc20447afa294a92da5349482991a6782768c95253433c5287546c9497e9a85788514e49c13f22e50868a765289302fc9d2a44996e22e58a6e08345c5492715e4fc4d4bf13f17e68a3e8e80b70a9284588a50fe22c4aa3a9ba7e2be5385fd1724e5451f11f2b66894f117464889212925681262fc569273146492f14227cd113a13e9f856a429e8a489382bc938ad2a54953caf95528e4bc2caa79293020c54a49aa924cd17053a9e8c93d11119e45c979194844855b45409ba525341d51d344a38b39374fc4fd2109f444bf04d5294dd4f24e1160a54843e89084f932568c9156304628b95144a89f9a219e1372fca503b97e4f8ab4d42b46885fa4233c9b8b94f51f07713e53c9396e0ab05f27d1f45ccd)
(br 138
(k 6 16 0x63805993728d173069888e97e24e9e9a251c67a361714dcb70af16e1bb2b63145c8834ec51cd127a2325792d0ad31c1749a97a5f8648639172b4a388c8c928e62a6e97911)
(br 140
(br 102
(k 8 20 0x518295370d126a4742c4a34e4b3a2e5388310e14e33c972361465981668b8678b129d350bbaea5684f4a727625c3453546d1f04d53915a0751328ea3e33c4d4b929c4a8db16660855c10a284c111d2b4b689545cd10a72cc418cf09aa3e53ca68a546c9f0cf12120c4fa5e4441dc33c14e6d87712a264bf92914a1fc9aa6e27d2d0a724c9d91125e5b80ee9689d8d25b84f8c321452937096a7268861a9e16e46c2729aa5a67827ca68b196708330d3504d4fc9ba5a26a429290873452f013e9c9329a92923a4fc60a3e27e27e8e966236132689210954a427c67937294599421670855fc2cc771165142cc5384d0e22e43596e9f91f444bf)
(br 98
(k 8 19 0x23e344639370a34e4598a6a8a46c3d86785789c91714a2245499e4dca310a1a429c5280914b44d4bc8d85b1521dccf0751a48f0478a32fc9b84599e45cc34d44d44e430c12231c5dcaf23d3914f58d3508f4f52f11b2148111b052a5e678539569485388b88fa6a678bf2b24a4c10ab1a231c5995a10e2fc2cc28c47c9b92d33d170f61464288715e25c5f89a98e9c81064594631ca68bf4bc14e8b8af55447c33d3915e4885981f51f2ae30c438cf25e4dd3546c0a74dc9f8ab27655cc716614f5651f14525e53d172b4b1)
(k 8 21 0x9d02762757f15e4dcb1029ca52c5394fcbf2e633c2ba88a3e0c7535170081294bf2c53f2ae45c2e29b825e5e4c712f14a909452c42e4c31454dcbf02e54d4fcdb15e55c4bc63a2e22e31cd113f13e23cab8af18e5995a05fab25891d47d2d0ab91714a8e81422b4a29114753f0b147c6792f29e5f88e91123e9e847d1d1a24e8689726084fcbf16623e03a8992c44dc630b12952d1825f88e9b62acad2520ad31c608bf2526892a1624442dc8f93722e4e82fca525535)))
(br 143
(br 98
(br 150
(k 8 19 0x22cad564b12ca2c29a813d564ad2c4b28478cf4d456423d352cd390b1146146979572369484a9213244bc09128cb8a723247d18e0fa2fc2c8c92b4bd0ad0588c12e256cacada2cc9a94b11e17a51a7217a17a51a3616266845a5e0a72b4648c712f1c52150422c528811661ec5dca385989c9470d2274772f45c53714228e5589b9474bcaf14e0e6608c734425e29217c9c865584294890833046894624c554ad1662ae058b0a60852ac29c8d11391552c4ad29c28c648ee041a7208564cb32ca224a312a106678ab16257823415a2f8a14e45c8b32c49789531d17)
(br 154
(k 7 22 0x51c764bd0af18e0bf63c574c49932d2bb92f30e12f45c2ad8758ca32e605e9068b94117256c688c717eb38bb94f4ec4bc598b097e29d4748433d2727e12111e978532e63d84e47d0a31926889ca8227659c8f05799229d3146c4bc2348d99242833d5503355553c5f97330a19a688575172f5394a414f33c579372924f4a318e23c3449e94eab8b68832924c4c1)
(k 8 21 0x4e4c70bf28c69cc992f0bd0ad20c368a90ee1625984ec5333ca318e8b82c4c717a24c528c90c933c2f4710a525c2b47b22c33c1b4c90ee378a385f9160ad2429c89328e8b856890820d2f166519470ee8b96508b08345ccf3242b4a798510252428e51a5e48d750bd26e2e5414c42b45c4b129c0bf28cbd09788d28ca08952964fcc914e428c485185685e8ad3243790651c5fa4231c574b28a52b253d390a529c4bc85282b089c84852f33c8f0c70970ac87714ca4814c973061bc3b94b20c59820c6f2bd1728c2343a8771265382f52f18e4fc854a4574a48c72da1ab45c6f27eab85e8c714e0fa22c688a70a7ae256a4217a53c939732763249b8cf5042723445ea36324a08c70de22d292ae0c93442fc9497a97a7a2520d14f53928e2b4c1)))
(br 104
(br 142
(k 7 18 0x14e2b66387b0a618e3b8a311e22e648b314b194ad15e09a94e1fccd0fa584468a311e60815a31cab13e0d651a72528bf1b61564e80be5182523b9264a829413535123254a327a57845c6b06b28c5989f19a4c83f9272e20224a97e13e3a8c14e4bd)
(br 150
(k 8 18 0x9791b2942949f13918e23c2949f0630d68d8db21424c18c4e91e4a9925686694e19a0910c26688f2422cca525228c648c725e2bc9a95605694a5589f3045f82f636d470249511b6a393764ca3049b2658c1fd7719c2cc3b8491352424a5772a28d82363b9bf5dd610be07f46c5988b019c7f4e42949128c2449d2fc0668ee2cd472ce5186493a1ec4c89c8b32b49f0b313e03e9263b84f58b1ac370ad17c29aae12a52c2649f45c2be8b95b0ce14c5c55715622cb3822d475dc2f82f93e97825493304bd)
(k 7 17 0x458910ea07546c9d1421ec4d43588512926227246c51d214d4a32bc4bc4d5393348b851846d294d44e5310915942549aac226a4a55d11b55c9793e28e4bc27d391212c65444e92f1634c49b97e4c97a23c2f429c17cbd4a4a38db11e31c5f982193236264bd14e23c609491925281f4988579311774f45089346c1465fa5e12f2fc990a345c24255c97a7a27a9893e14613546c3897e264cd2f42f42652129447aaa0c94c4ad)))
(k 8 20 0x4694e27c05c93f1161fc509325f467a725e8a71922746689c89caaea085698296867a6a14104c84cab25252f27246c5d49fa8258a5a13298890a520b926455531252205350cd25e1628d9352942c4db2221210979729a92928c1528884588884dc3f4d4979465c9311392b54105c9312524fc4d44d5551f41f52719a29424252a5a4dd4146c15525ea08909469e897a5abc8c797d07d12a51454a8e584528164aa9414b4ad04e5454f4549552522942a4a14442a488a6a12e27a13d4c55513d44451cb3a5a3e94f2528daba15d4d40c44faf22f26b45086d95a4c40ce6dabe26266826aaea5a26a6daaa9c89a8c989aa5a49d5546ca784a4a10a8a6a27d311622f2968ad5143169aa224c97a5f807f1621375e4ad4e4bd2622720ad4e4bd27a3353f13f3046d898a6a5f84e4518c12fca722e55d1d)))
(k 8 25 0x1392624848d1392365892d13a4d4a3811b2726682642654d3344e4c52524d5274c45798631c4b4628c12acd114a474a7010a0fe5ea2e23c579a256ca78cd4c49f8c50ad31c888b72cc97813f47429d29112254cd2921dc548a129e2e4b71321661329c97a23c2dc4798219a53c9695a07729c5e89513203ba3a284548b112a538ad1662f44c88f2dd1b05b97a4d4af08e88f2b49a98e0534cd4c48e93530c628a50791921465e95e2624389a98223c324c734497a6e2c208da826890a2c42f5290ca10a08d92f16549ccd345310b71554d13329e2dc75098a36304ac8b125422c548b92b42524e4a384c9a25e8a30b74dc132b298129246c9ba5e3053528a1721472b49c85095128e4cca08c30953449a92946cbd1823341394c4d11822b52725e9684e9370ad17a8d96111e2626884b4db15a6089ba7217a668cf24e8e8a51390692528d98a444bf))))))))
(br 136
(br 118
(k 1 0 0x0)
(br 110
(br 99
(k 7 15 0x12224a13f2253d4a4598578991562945c8cb0ad08baaaa592f1323544bcb91820ba559122ba1e42b299a5e5d4b384c93306b5741ad1731ea58fe8f897844a7a43825e52a3e26c458c112e21c4c88f9412bc5c97e0a11675642846923a2e52f16613d2245c9550c34bc6954723a2cc6b13d21c13e264752fd15)
(br 139
(k 6 15 0x4d4a58998b15244f9551264a42b2458568751261624f8ab1331fcbd0448931161f4b10ee2acc147c2c48715d1354cc948b13344d81629ca3e21cb095510a454b31294942768f89f15a26d19)
(br 94
(k 7 13 0x5244d48f8fe2651509c92f1fc9e83f9394cd5d0458e125e30d3d54c47d2911f0a325e21c3c8fa54c4581782e93e22ca987713623e35a661354bc9909730c930999369f827d3323e09ca7a5c94905227a9485957427c578bf10e3e8aa93230cb1)
(k 8 19 0x162334b08b709d8a893a8f8aea2a2c42244e9291624e4a3a6652cbf4d41292c6554558af1864e8914d4588ad1429e88fa32232a985f8b126c47c23ea8a8e4f4b992d2960af4a4608b10b14653f13d4544fd5313d2325245b9254ec4952732c19a8f8e114a2dc27d5308f94a13211f2fc949155248c9591250de9e8366a4a765193e0f207951c4894a4f432c811353844689920c17e1591e53d27ca191954c27c2dc4f919204708992b49d10e13a22a5b8d607912e5f97327a49c0bf55d1f4cc17e8f89716e21c94a8626aa489aaa609747c47d3326a54c439291328a85694a26a8c9620c89832864ea6656409f495792924e53d1254644944949e93e4e5294fcb3))))
(br 106
(br 86
(k 8 18 0x2ac29c0f2598a194e5b85388b17a61a7a4642cc5ea5a14e95844a2e1522f43592649c978515412da4ac5552d053a422825b92f2569e87d22e5882ac55496a2e4acb10b12cc13a95952152a3aa21174b49292101125b8912a5491622328b8bd4bc20c45c978c90c23f98e1664784491729c19a5384d91e31c4644bd3d1924aca39629fa662b651c57c7d0ab29c319330ab4bc929770c71ec20c31c6330a2ac8c88d0b15549289b13a12531c7f0ee14b31c558a9059484a71331ec504a28a72564bcaf45d1f045c7f1ac2de3f92b1e451c8b87924eaf83c92d2e24f4ad8bd2b250c24d2b2bc18e29c45d2527a23d4b1565651f07f16e18e2f42bd171842dcac91615e3e854926b38548a52b217a1e4619170fa295491173252104ba3e2dc9e89992114e3f82f861324b10c71524ac31c22d790fa485251670fa8b8c94bd15)
(k 8 17 0x4f4bd14a304244b70fe47c4782c43b86b1868b88b89f88930c4f44888f2dcac8af13d2c4a909491f4942c52b33416e1cca10a13341dc314844f4294135214942aca106b30cc729c087305172422bc5e8fa3240894944b90e24a5391f09f89f89e2c82f07a2bc1bc588a145c25a5606b494448b107d15e2244790e27e2c53d20c23e9283e9170591129290e6483e85883e83ea7a12e589126483f9425585888d24a4fc5496e5982cc58a2e1526388f13610609f9064ccb145ca74640f228e0af4549f96608b51c539625088921c17a9e8a902452f15d554bd12f4ac17a1f8588fea385894e2a4a124c0979265498e22c29cb34942a425a5e8a924451c48921166928549925b8418b7464cb))
(br 102
(k 8 23 0xad1dca7136929191028b93d17e0214409425f93527a28ccf1261c253892a2e2b4648b14ac11d27a678934ac92892a4210224cad15632458a3e10e2dc2b51f2322ac589272cc28a4c8574cf4643787b2464945584accf04fcb151497a3e8b8b719208fa2e5893d2ccb9051c2825c94533c5097e17e8ea3e49c5991716e5e89388da7e4f42152913f28426423e2562c82ca7e4c84109d1351f4910755141844c9828c89594910a204a108324a3292133c4ccad05092533ca513f24e5b83e97a4f891943053858829d3d252574650a488a56a8a1544f4750b14748c93e14e9a88f47c284bf1c20ada329792716251c5c96e13327c9a93d25e4847092b25247d2532c1869389a85c89b2b626a5f92b0c329422d3f33c2fcb708b16e93a420991162924d451a824951f18623e9482821064ca3e17c4381429face9289713d46cbf08726c9199e24c2b5271562dc9f05ca4a26c94a2e748e3)
(br 94
(br 113
(k 5 15 0x9e8378b70b74f4418cf2b65245787d2aa978bf04c99e5052b050a66505270b92924b517)
(br 143
(br 101
(k 8 16 0x4f92e65d2f12b48d1527e2ba2768e82a8bc8bcaba8a8651151d45093e1bc1524549c929574935542fd6d0588a95549186507103f8a1265551528a86b0ad1d423a2c49924cc708313b1332b4a393e28263a920f624c5f8588ce2562fc7f0de25cb90bf09d4bc49a6a0791922e53b2460499721d44d91614527d332822465698e27648d770791723d8a0852d410fe24c5c88e5144a4bd9412964fc1552c4b931c2843e93e0fa64861575470574a093e3e88b1bc1152425149c97951c32e555475741e5332524f87b09f31c24cb915c1fc5543f848d492f22b4a08f22aa1e475045a66574a12524f8554a131c4e8b925d3d)
(k 7 19 0x19e5e47d574bf0bf4cc5e4851492aa5d5410429625b455945126569354f427a2ba116a28bb9325e408e9a8990f6a099e2aa0de9a93b1215152f2fc8b9720ad0a15544e8832fcbd8575555c44cd3d0bf31c4ec9ea7e4d51d05089e8aa9471ed490a314a2844b89b0d60fa5889909733c9597227a2665c94907d1cc8305dd2f19e5c9271bcad85081da922922a4832b62642b4b113a4f97e45d1502c4ad27c378b915e45cb3))
(k 6 19 0x13a08e8285472de638b95542e53d26a0a10aeaaa604c72642fcb90b11f5150b9504455290c749c09f2b45ca4e4fd334ac4e8b732c67917)))
(br 86
(br 138
(k 7 24 0x484bf15e2a42344c92b12e918b314e8f895851c9796212b22c908909321474acaa93308b31c2d24bcac941256639332645394914927a3a9628f9961491323245796b2a6659664f84ecc924c29ca51862ac5b91713304f95912e2aa638b94ac5249b0c748c908bfa5a8b88f16e0c327c47a4e4f40fe2664194531c548b750c242538a8a2e2bd1f2b62661528f94914a2dc4f84f94e30cbf3a417e5b89f13b25e2cc4992347d25)
(k 8 19 0x18e51c539d21d28b92725e04f97151423c4ba7655c5393d09f4fc5985397e51ce12462ad1f02fd3f3a497870a3e49c8ba660e109f47c09d8994842649727c9fa3e6482e4b749c28e224c92cc63a4a2c49585893d18e24c5b92f0e127e2fcb595327649c958c716e92aaa6586392f1254fc18e4095d2c42565ca2e24a9e91f46412b2c4bf18e24ca3814e5893f09d4bcbf47c9086486480da4c95d2c49c92547c8c8a927c708b711f2cc4bd21099855499266194a0a3e1323a82fa5658822d2b29c9298e65820cc717e29c5151f3a51d))
(br 82
(k 8 25 0x5893e1432c44182fcbca4e8c9c61828f8959d21c416230c7497e5485f96632424e5c82566797202ca4e87b4fc4497e9989713648c938af3a4949520cf1822bc498ab2a453a3e1472e5170a992b49c5b88b12e2bc5391738c47c718c32324f82463a9724ac6791f31c172638a913e4a48f8cf3242fcb30bf0932a45b823c508af27c26c5fa422ba2e4a933c2fca7021ca745cb3385250b90a7034a42172618b733c578bf28e1720b119e4b97e21c5b9521524f9d231c978b31c625638c29d1f45c0b91c68b92e24e174cf15227c45cc71661724499238515)
(k 8 22 0x548a132c132554cf1665c82428f9522dc4852704c92b33cb92a67481dd2b23e8b85f9c61d213e6585bb0212538c11e4f99623e8b8589363493d0cb09f47c38d175b423e4585b8af45cb912f2a4c91c21550bf2aa0658ea5f8854acb28b326a25671a3209787d464bf1428f9620bf0678aaa564f4558ea214618b716459965033c5397e8fa6a1965944d464464a109aa32719821c42828f82fc9f1552a53f3a417e16538d272466085f92b4fca385fa3e1d24f8749962cd250cf12723e3e8b73251d))))))))
(br 138
(br 94
(br 106
(k 7 16 0x1310bc93329a9095a0a3942418592a60932a42c83593256a5e15920c97833a6e49c2b25ad472c29689994b25e13725c4d9692c4ad0a1a9e9e9ba27a2a66e83088b1622a42a43c9814f43e95a03c942a389b1522b443a922cd710790d222e31c4b95a6284bd470c327a16e9891729256a823842cc628dd4d41424bd852f2142988438832421d4714a44a42f8618ad1312ba65a5e22e57832cc526220ca489b4d52b)
(br 141
(k 8 29 0x1dc4cc9ea8e3b42ba3b5554bc618fe1328e83fa2e49c9b820c6daaa51c8e93727a38c8702b8ed12630c830ea4743392713b2ce53c8525e1668f98f05e274a69370f632c8b92e10a2b68e83748525253c769175543754725e1ba4c8b39c61ecaf0af32426e1375551d38c474dd2dc14f38caf12e36d2b11f0b91fc578990fa30c4c54f24e50447d370dd48c979171da4acad0b11651725649b9b64bc3d86e9271bc51c7d1a25043751d13130c9a8aa9c64ac948e12fc256718a7a5e51c658b717e49c5694927a4c48f93e14f22e51d2b0958c938cc594313b1dc4d86498a5245f8b12ea9b93d26247ccf)
(br 101
(k 7 23 0x15d48c116b595a9e943106554a38a7a5e4d44c92923a6e8264a786b31ca393b143344628bf13a32476a620fa08b5acb08d151c4c8e10992b49788304c5793745483f9a24a51d11d48c768c912e31d372660284c70d68ea5e324b19552762fce30a314750c6389315a28e4f897a3a13e918c91da25cb0a3e1c2344978ed1929389ba5613738d4d)
(k 8 24 0x19e4ac718918568a795d1daa39550a34b431c2cd6b1a23b52713724e3882b53747453cb7056936919ba33c2dce30dd1a249c5f8970d12b45051d15d53c76a3e0a48750d62c4428d159438935374768c90f636c51c6d8ed16e1885d19e385330cf0d147d2b50c1f449ca78a79064743b9230dd2dc5f88f8ed2b448ce319229e958d150c9922e09d93e8b8af2b61da53c45c519a24a94324e09905945c68a56508c70992465c82bc5d1066283986387699e5089197222e628579a222e64a6e29e50c7b061a6e024a3a59c9da6e4c9ba13e4745281174ac9927c2569195e688c913737458c7b12b1465c869d2b314aa8e229e9e85184c8ed27ca3a621a21324b8c70a32fd1f04aa564dc27ca31ba0994acb9041a56628688dd50c9e876a3e4c428cbf214106689530d61a24d88f89b2645f89e9863b4ad0644e30ea2551d1173244f84f8c94f4569312dd2f))))
(br 118
(k 1 0 0x0)
(br 110
(k 8 24 0xd508b9472c44092911a2642fc65a6a2e4708c320ca987500dc94a8e4cc70a6a4bc558b722e4a82ca5fa8e6882fcc322e52470959162aa88d8cb1c2554b30ab28e3846a98e2523849a84a4cb13a2852f04c4bf04a53123e658a13444d8c74bc448174c71fc0fe97ac24c8ab1861325980892753532ca4946098932659171665b8509490ea12f07f4c4992ca1e49e9a245c70a4a2324bcb59624f8464b118e166ac8ab057102a48c30b125412f23e3f875264408c32922c49f15245c09e25e3581ad714f4c70f216e8b8b135423e27ca29326895a09bad6a98d1068a6e9782ea598c32f21d5993124f46892915631d430cb0a112697a620d113297a3e1814f51b22e8e82bc9910e59c2c4bf0589665188f2b20995045895a28e50d1d0b34d4db)
(br 106
(br 139
(k 8 18 0x112598568790b732429c9b0c758451c9594215a063274af18e24a5383f90e15a44966a58b08c92c42b416e12e5895a2aca113630c52c3b99216eb38458f221c1623f829489324b1853c7f2b49582c48914b21c6f0c91628f966a4844a620fe494988750c720c10e1426194e5789b0928a7292166a395e292bf95f2b40665387f18e2c51f059a6264a4212d31c57857a3e9782bca498e2960c74b44d52953ca384c8de47c4b44687d2bca705098e0fe5795a2944e8a696b2c44d82744195e21c2b4c714a649d22562b40a74d45b53125e52ce92f22a42a47495a2da9595e0b12a229ec0931102748a51892b43a5792569685cc4c4c88ee4dc604810468ad6444c45d26e52d6d0774b4af14b25a5d4589212ccc91210e9274588a515228429c9b0811524b852cc92cc448c747cc5)
(br 112
(k 1 0 0x0)
(br 154
(k 7 15 0x166628990c529c31c32c9691f314978979862cd2b0b325e418598234b314a26c6f0c2264629211860c35b49e8379965499246410a5387d0c723434863cc71264c811a5494e4081f49910e47c890a914e4589b0c54ac47ca48a72942a5210b693329220cc7324e9)
(br 160
(k 5 13 0x2b66191f1565689b10632d2f15251ca48458cb02a5252bc8f8569966293d0fa52521)
(k 8 27 0x9985789323e594324494c51960812b2578cb2b429e40a3e0a92b46d14d2e2b2a5e0ad284658832e65248b4844847717325a3244186495a15b0ad2bc9691f196978748961642b4670a91d42b483192b885a4928cb2623152f5ac1532bac092d3a457483196be8a7a9262412d2dc6595d5c4494ab1711d4418969d229ca4aca11a24a5695d2924f52112112f4c49e874a5a5255f02e9420834bc5b83a986568c914a14b3a48f13632c54cc55642dc5582b4af1590552b42688d1261f4a11332a452449c979422bc499627487492532465a9a6380de6584b91697897abe25e6393312f126314c304b99657ca48c754c53a561861869087484098a32c558988a795e24a8f95215e3f85488b21c2b4b74bc3ba8e2cc2345642bccb4ac748b112b1b429c588e95243a4614c5484196958958cb524598c927420d2d0978da484ae8565494b44bcc931d29)))))
(br 82
(k 6 17 0x2e48b8c72e209317e5188f3144bc8bac61664f88da3a26e13e9287b24e50c4782e4c74bcc91c22c4618cf16e2b47491f)
(br 139
(k 6 16 0x106aa82dc9792a5342dc4e8ba90a9299215925e5c89f4ac2565c95238427c929a210a1925488718e2cc3d8ab314e326247c748ad)
(br 112
(k 1 0 0x0)
(br 147
(k 6 20 0x4a8c50448525432545184a8b91532dd251253145944953b2a4e31532cc639922fc2651923e32c7486d9a227c588ad)
(k 8 27 0x47c29d232c41327487496b2e5350b12368e9b6048d1f09aa3e538bf2be15c4b9325c8b119630c5b93a2840428e91dc2986b23620c4a89b274598670b133d1f12e38c51cc716e32cc90db02866d94d2dc519729186d9350e32751b1410c73251f0bf05ba464a91f2c465a6e23623612a2dcb933d4f0cf19213a46cb70c92a463a5e1960af274648a0a4a27c8da3e0c92368f8cb0af2a459a6e1324d4bf11b30c639a217e27c578a3a565048d89ba3a4ec16d282578579324cc45992282478d101263393e51cbb88f0ea3a4a19929d8a09724745889194e1d22668e97e2e2246324af84d28223a47a8663a3e11d46cb72b426a4951f13a28e534e913e2cc6185c8a393704c95e3b91d11625467a3e24a2b87493a21c4b9922360954dc5893b25a9196e16e7182e51b27a48d4f09b9722dc558a94bc658c72344dc638bf13317e15ea78cb4acc5)))))))))
(br 139
(br 118
(k 1 0 0x0)
(br 113
(k 8 21 0xb912d10e648ab16625c60860cb325e2ac608b928c244b714e0ca26e9791b0cf4ac9c88daaa0b2aaa1644687d1622cd370a52324a92b2762326798225e928e126214a31c59859946688166518b7494c94741c45844e49528409c965285372425d442ac25b81c51b16e2549f139262b6848424d2f16251c4f89b9465085144292f4dc9510e2ea4c49796eaa8519312726884a84f9390b3a36514589752f29593728c4dd2107b13128c870555392542e5311425b82dc2e48d8a15553713e3452f0a116e29405f28c9511626c428b315629555162344254873052d07505152f2729b8c1474418710c15242847d1212e4c72f44c453c2ac648fe9295f27e4bc464c105ad372ae54c9d85ea5630455a720c14ad2913725e1b4a6a42312575190c108d13a1266094614697a4a27e25e938bd13f55c999290bd2ce564978a11629c85598246c8533cc5)
(br 110
(k 8 24 0x26aa786aaaaa3941041912b28b92b25844f82dcd55241335fcd52b249c5c9655e48ca5a5bc4d8298b71825544e44b93646d1d2c49892503ba722aa4dc8c89b29220cb1171274988b1a9a4948da520d52449486187751c5988331411d2dc3352d03b96e0652dc994a44757f0b7584baa6e464ab92523612926cab96259c6288324c07704e92a0b93e0fc930a608927c4e8f62ac2b4b10b12cc5042254518a1fd250358a12f44187514a22c498971722ac638999660a5a3a24c951662aa25a5c94523a5884a9120b1474aa9591e41331fc8e899255312b407f1ac2f88e8ee464ad0992e427cb33342824f8a117a11613e339621bc24c24c7f1dc1dcab08931c1fc53166608558a08e12b459a4a9c8639193551f)
(br 104
(k 1 0 0x0)
(br 116
(k 7 17 0x5445bd3315a51c4c453d292965794e274324b123e2ae2fa5794d0578aba624d477544595332962a22bd1923e6283b8c715e15e56817caf07710e4a8389166ac234c71335fc2bc9b26e2b4c514215a6685598614f4a45095f1020da2624a84a88b262116b58d212a9a82544d2041dc913145683b88130ca709518e0c2409492c52d)
(br 98
(k 8 17 0x4b459ca5ae24bc488b11712a40ba23ea392b15244aa212b2ce92854a5ea084492f0a9255310aa95219d3505354551c2f49148424a1d44885eaaa4ac5c54d5e4494a926a3c81bd8f09a91f484654aa962a38449650c2830caf6ad4f32a908b114d242a98a791a488b589f8aa88d4b4912669780de4a9372f4ae94d18f4bd2b4a426e2bc3895d266bc91f29a2424bc2e8a395215e52a4a4b4539312b42a41dc24a2acc70ee508358810fe5791f2b41525694e06f4b49546413a47c5287f25456847c4854f1349f8692cc2ac5b0b3162428a90b31523b8b69370814b4908a3859a96274488a894b2421f49690e4bd25025ab1a8e9089285d1a94854b2523b95e0be52c59c8f94f2bcba842a522da5fcb155cc9)
(br 92
(k 5 15 0x96afe539570fe4bc2949747ca395a08b1accf16615e4a89d0ad2362dcbd)
(br 89
(br 140
(k 5 11 0x19a16e0851fc3796219c2b4204970de15a5793547c0de35887162538c89754a4d524a23e3351d)
(k 8 20 0x2b4cd2960ca29e6a830a661655fc952be17c4f96200de6694e2bd49354588aa93712a5e4a48c926656a8e0830fe3244e8af1421624486499a1620a39622ac50a9e3395501bc3b8a53348932457a926aa5203788319217a569622bc0fe2846729cd5112908aaa3a139054a4214e4a8cd3544ea8e27e998bd12219a6489f04e94e8e8ad4c404eade5fc6f2be284d515a1629691d0fe25a1aa948a129e17c5791d13e4cca74ac3840831bc4c88d13f21c959aa25a354b723a27c5594e2b464a4a0972b40974acaa8c619a4489a962162638588fe13224a448970ee11a5795a19a2c4a70b10b1484a587751cd50a747429612a12d5d4a5a561ac20d2119a5389284c8964b9aa4746f0a595a5581624d5512661fc908252668ad29e4b921058ccd2423792a96866a4a24aa587715e6a91d32419c8e93e0570de6a97a28d1f))
(br 86
(k 7 19 0x4b45e8cd16b2ae2c48e8928b127c4b84a8b129e5ba8e27457829664c9f2fe1ecaba4a192294aca5e174358a5a421262aa4a99a25e294970499632fa294a5a4a4bd2d14719a29cab962126484af17a8f82c463a6617f1ac4fd470b117f29d3311a0c72c44c9429684b444a662d8a48ee2f4578908a701ac8d08d484c725e2b89992a1dc31c630971ec2325292d192588484c914e578538ab3342bcbd47cd5)
(br 106
(k 8 22 0x4b44485b8bc8a1112a480754b4b7524b48ab2541429098614257a8e067495510910b185599a3b85b90e2a40fe5b8af25495a8e20d31030421c96a7e9289299aa393524257ca78af292a58059525552c2594a88990a496e50a5a5889985892120d1929c1420b74846684a912242508e15549286686692d095484368ab152aa86b09f96e988aa98e30c9292212a1b430ccd19c4192b29c1164b4a723231c32a9692a2bc5e8539365892f19294812a19a60c9294b51c4b44a962609210cd15ca714220c488554a705594e48853a56638bd1922bd1f)
(k 7 20 0x1920f212629c55c97a3a2dc9530426d450a54d43052d1621160930fa4c9490d20e22744287d29219c328de1d45283491617747d190b98ee2541c4a491925a52c46557131194cf2dc1f4305572324fcc329c47cb1334022c67495471865aca719247c0ae8950de3392d51c3a96b29cc113a0ce5192f2362c452912146304bd0a717a2545b91d1192c22528d8cd2745282dccf494a1)))))))))))
(br 140
(br 118
(k 1 0 0x0)
(br 110
(br 143
(k 7 20 0x1390968a192f53c30ac61892ba4c8b14e5350aea866d84c8c765436c9ab0e1322726daf226a0a312e2a46da6a2723b8b353cca88b32e61c939791bc58c4f84fa7231c5484f9665e46d8fa1162721623e8608cb15a4f88d95236c6388b53d4923a04e4752ad350931394d51d11d4a43588d9b617246c4c8ad29415a4f93a688d5)
(k 8 22 0xea9a83384faa20a793726abaabab89622a210c36c6b1a2b28a897110a4d4570991512c55b24a2b20ea9a9452ca15c2646b5342a2588fe26a4fc639121322c4930992742741621629da861c44b53910a5348b0b11bc2745898624c92a7a0a593f535370b10992ae5cc61a7e24d5118e3449a858a7a4951d0ad3542cca511b17120c5944bc5b8c119627eb189323c53c9f9664f8658d64c418e418c324a3443fa861829b8a584d88f0930b15e4cb26250d3f12d2cc6389f9b68e813d4953f2960c14fc68ad65345e52f14f48c9393127c9d4a4165245250fa2c6588d515630cc5))
(br 109
(k 6 16 0x1828fa3a48c9e93923653c4754d132028a558852c25546794e21c4ba868e84dd1f4a42869196e6689188d99a92935)
(br 112
(k 7 18 0x90a5e2424fcab93d12627e9a8b312f38c94a4a15a9389d04b49493315a22c4b9274bc9d1664ac538bf19e8e83049ca3a8f8458458a70ee678ad1862dc27a5b87197e47c53a421332dc5392727e38c8f85b8a71c65f89095a4a89d966668d5)
(k 8 28 0x8e2a4a98af24a4984194f2c427aa98ab25a534a48418ab26e9a93f29cc70ea30432cb71666a93b058a3a2fcb5832cd54bc355292764b44fa4e2aa1427489d1162669092f30c13529c1262ad3515e4a89d0c72a4b38751664fc2a5213545f89f98620c9d89127262854cd546c2652b11d0c12dc9588ea6a5144752518e9185f846c9797e9292323a2465389113e07a4bc2e52518a638419aa23a5589592724658825e8e8b2982718892da274a692d2dc3a4c32942a66380fa639621214b4a6916126156638cb1866285b93a26632c579251869ea5e16e31c5392a13a4944c85788f132498a72a45995a0a913218ea793d2924d52f14e4a459a3e1794745396b2ba514aa93512b4b44cd1b143051a5662895952928b933c15a6a8b718633ccd)))))
(br 141
(br 118
(k 1 0 0x0)
(br 109
(br 110
(k 7 15 0xcb8570851fc65cab81d4c319a4789985705e59815c830ce2c26047f51c30c60c8f595430b328ebf8418b359c3345e8a09324385cc8526651cb28ee12e12e47a9e17f23a4288f2620ea5fc20cb10bd1555507528ec5858ace266a78948ca0d26245891d25411e6194f594bf0d10a3a52ae93308d4c430a94a5a0b3215411415951f)
(k 8 19 0x13b0b751c4b8a724623e1fc4188712e48cbd08f47404b2dd374fc594508c32de4c4a093f096aaa5d42dcbd05318629d4704ea664eca392b2a62fe3790a14e30c688bd28eab9654741862c4af94d4dc9d8990992825e95a01d4c115e51c9d474b294d282152688b909d254a7899494122284bd14e8f97e16e47443868a520b72346492925653c8f14d12d4a4a091d29c29c919552769f89733423e9289913914214f5952925a5548f85896e1a44e48d24a538e9096a761411221e4338b129c6087b0a72ac4999a5c82aa9d9325f84a4bd09d97a5c92517e29c95028642aae24c968a10a75cc37941334958bf474cf))
(br 103
(k 5 13 0x3349b25a224a489097e19a508a513e09694aa38a3a3e4dc618549922dc578a123a928b9)
(br 113
(k 3 6 0x2dc4c51d17e2549a925)
(br 83
(k 7 15 0x4f433521050a4219a2445592a19c41aaa12130c4a91f4ac598448b312a3140b72a53d4fc9289294927e0d6378a9966958a7a422da0b30af4853d644225412ba494afb0215649459a3e16696a8e0af14124aa3a5630c47cab16e06d25a194b715e24c2dc890fa0872a4c515630c32c5599a4883e8b320d35)
(br 98
(k 7 21 0x1225989997a2a406485f5053548419690a661269894f354355290519222a43b8751260454a43244f5474d44a52b3540c94d449a8e54c558bf27690a4a2423749b93127609113f29e54ca1a8e524bd0752a4988c9272948e913549421d2b10623cc3155186504555354bc68923)
(br 88
(k 7 21 0x10a4b466866837a7a4b440825a4f4a7966a381d5292dc950fa16650894894966908ad3549185fa3a0d54853707092925c9da3e14257894894aaa21c4b53d0ae8b32528f89497a4f5350488cb2aa2dc569660c151c6a9552722b46197aa489a94917aa98a98a3966408a9a3a2725553f15d2a4dd032c0ccb34a4968ad15e6a91d25e30c30cbf4ac17e2849397a47c968b711212f474ad14a4f8e9)
(k 8 22 0x468e11310d5495351255e42dd3b12b4bc16e57a3a5643545e99223a4f8b908d344918e909b16619624c989aa21c21c4d4933842349e91e48c8e86aa6e0dd23a4e8cb1a23a52f13e9984f466893142304619120af8a95249a93f1266a96e06496606f2dca93548e9962622ccdd0dd1669084fccb1ba2cca783796e1962749e8c328653c598fe5e8508dd05b9aa324cb4941664fc50a8e30d2b0931962ccd114927c13a6e89e912578a391d1ba4ac498aa8cb3452f1d29484a4274d12626e8ad09d4f45e91d0fe5f835466a6a2fc3542fc6a9661b41d4d127e52895031e1c55d2666e97a17a4d44c8892cc478bf2563452d06a92e0fe4bcbd15e23c9588917e9892104b9ba1ba598af1d20972f4cb17e17b2fc894a44f8668dd27a19a498274bd2424c4af93e13e929c213e51c28e558ad3544793b3251f))))))))
(br 142
(br 147
(k 5 20 0x36ca99291961b64fc3753d1964a4b788f4dc688e924a0992c51f18e4ac498e313a33c768a7)
(br 151
(k 5 12 0xc69b871cc726e928cba625fc24c4d44d4c727c5f83447f19628c3449918e2fcbd47c30cb1065962a98ed)
(br 149
(k 6 20 0x494688c31264b4508a72864e8b11462ae748c914d1d2568cd0a3982564649792823b4cf0c12f42fcaf07705195e1da67929276a18999d215150d4747c282568605852ae27d3308f30c9a84fa4a15a4a8a708f47cc7)
(br 143
(k 8 21 0x34463ae2015268a6a1ac58926ab98212613d12ab894b0d18ab304638cd24cd114618ea09791629c8ed1451522f4ac86399212a1d40c931c7d0a922d5d0bd2862a4d13045140a9575434dc9894125aba82aa9992a19eca860aea5942e2608ed5143043558456429d432823b4850689412762ea918538ed2829484aaa21da504aea5aa19462b22b22862a53330464a6a6d82cc5f8a112a1f463aae33c5e85e8578c750c5f95a51c11a3c94e9f811a24cc92b413a608d115a2bc2acc917119c9f0933743253712e15a324c70cd29c1b62524e93d1464f8cd276264bf14a3b4708668c933d2504f85492668996125274e9)
(k 8 27 0xada9a49496939196126534aa9312d649529065a7e2f43b88f0bd24cb70db25c21c9f06e8934a4af12530624a3453d2624d40c34dcb989f304db2baab8659295442c4bf0b113927e24cd587f15e9baa60c32524e53719626e58836d5b55c5f89f093162578b724aa582fc4b49c93f2ae589353745789f06d92537457a522dd470659262f45298e27415b09b262498750fe4d4c105e8c34dd3909ca6e5884dcb111e5989f8549265b8a689b93d2c4bf09ea6e929ba27426e56806a968a61bcbf9572fce919699831c8f0608ad23c618c9162c096519a2f4578dd0fe3443442dc9ea7e4d493196544a3a463b404799a9ba4651c5f94e38c19a284b087715e2553717a678438970db2c432c16621cdd25a16e4b8bd0ee2bcdb2de9b86e93915e344a895d242a384cd3f28e494598d119657c5293731c4e8a719e0ad4fc6e92528e29c688e91969184e5532fc768e350c0ee918af2e620c5995b1232dd3b)))))
(br 118
(k 1 0 0x0)
(br 106
(br 144
(br 148
(k 8 18 0xa38b716623e5584bc57a8e2664bc9304593a29c968771262f45796e25e4d83796616e2cc3b8bd15e24cab5542cc2665b9961169788d6142bc2ac5784698e2f429c8b1864882c53d15247c750a394e418a39661864bc27a539264cd2b2841c447c1905a1042547908b186508588a713d2542551f03693d254254bd554104a28c328455451ccea8a548ea2b22bc4f4554190a90b4750b31522089d1641522f4751544b4a5021d2f28e10e4bccb11e4594f0cb322254116aa8cb096aaac89854bc6f13d13f15e47d4729e5382aa2aa238e2284bd30c9112f0bd15f50457547266aa8ce9862aa4bd791474f52b02755527a3799113d30cc931431c5349e89d0da5ec4594e74859859a9e0772dc32c9109121c1d493256538aa94f4cc16613a5b94e1142cc8b25e1ec498a98af08b4bc27e5396e6594218e7494106694224c458bd30d49)
(br 151
(k 8 23 0x2d6284091152509260c2254b715514258a6608d2844e8af47c27422cb715e1fd250934c42dc5584992d1963245e8a90fa18e4c845845962a4a6612639e5ba4a2bc184928a189b31c2346347c4ad3118656856cbd2fe15b28e17aa791617aa08ad986ac925043a8e2b61bd13a29479594aeaaa495790a917a0a91023585312aa386195b165505591532fe50c558bf94d56c5656512512d812bc2aa4d4a69225942c86a46f0b122d5915a658a094f0ad31d2d0b88f20bd196234498711e4d18659525749a895564929b93524b53315502f47515a15a48aaa549255a415e3c88f10e4cc4a9650cb4b42a4931352624099230a12e4a8bd1591e42820f95231d1f3142bc2bc7f13a748dd)
(k 7 16 0x9983ba8e24c9f8538fe15a4e8dd0969925945e8a747c658b32b231415e0c33149891f5640da4f49313d23e539522643e9220c311f24a5589309306d30c998a3a3e5498a13a5b992064a4a578254c92ac5b96614e32c831ba0a929c9f91f3a53504a84a8b48955842ca8e2665b862b0a18a3e8628951529e8dd4d456979142524b1)))
(br 146
(k 8 19 0x15e315470c792a324608a5292978c304f4cb13f4a44a4af12620c274c925e26c9591f14730421c5798a2a624c51d1f2923345b8af2ac954d40c111e2bca71969a84eace14e708a5a3e12252c26a48a7a2ac0872ac9e93a648ad0ea628c085688312230c64822c9312e65a663025789f8c08ea1966498a18a27a498ab47c0ba1226588f3152b4bc51c5144fc831222c6ae95331a9e823e9fa7ab88a3a6a5542544f4c53244bc24ccb14e95a525489a8539892922965793f29e27e196524a7a7a2845787f0873152913f3854723e2745b9661220548ea97854a9a658ab0378b4aaa0932a49115a9798a31e5389f8b28228b732c2aa6286d29a5246f27a978b314e1ec558c34a4182294628ad0ad2ad2f14f324708ad9734d43d92947cc7)
(k 8 20 0x959310c526a60c94aba08d4d4a093d17f27aa28608c9524a909516315260d311dc2829e854a6a408958e152c9984d54713112654a7e1291264b93f2964cc3f97a2520934c4999354bcc712f1262ac2543a499099375352921324a49a97a2922ac53caa9491ba15674a6a378568dd1d2a0855a7e18e12931c569412aca71334ad2d0a899252c999662622961d29e898aa256c99a6a1d45553f0c518e26a549922d6264999660b14bc5495a18a4d5710ad91f11f4c499aaa2b4bd13d23e50cb993352466caa93354c19d274488b698e15b3144d8952e23345b82dd2f32c25424ca112f3148f9225eaaa1624b4e927a18a53c8f8cd1512646182ac54c658c72dd550a930c254e924411e4a8ab1862c88f97a12a33a6a09aae21715ad3d17a534914fc59823e5585ba664fc6f0c2264498999964bc47cc71863a4c94a430c57c538e14c48f9534ad27)))
(br 144
(k 6 21 0x47c5692b11f146344598bf2665349b9323745b92f1965e84d51f056a7e33c4ea46374748cb25e968a18dd26a66823e9499a37545051cad2ca33d1f2824bc70a4a254528c5)
(br 103
(k 5 11 0xa1129129304bd16519292941276276505451d22fc9a8a7)
(br 110
(br 109
(k 7 14 0x18e1351351629984ca522669694307d31cc155ca08a095a5fc13217446a8a694b684caea17ab28a59462829689d850afe28d550d14d41574a55d1474eca584c8c2a5223458a9e5e41669aa662b21549a96d2622b4bd30539)
(br 146
(k 8 21 0x2440ce1ec24e9a8a893acc9312fc3f8a12644d48d1352bc568a384b8993342bc9f0479a29e8609465582ac2724497e2e53522c1352649f15a5489885599109f4e5352e217ea286895294813e2fc9d2524e5350d611a3f96605f8c118a2e5351d5490bf11a13e9789ca5207f27c9931c20c4c82e4b38af1d4488ad3445184898a11e66824e6897e146548ad27c4584c8a319a1229b82fc9d15a345272cc13e2b44c97e11c298930bf07524c6b31ca513512f2a4e1)
(k 8 16 0x13216253c31c992829c82725555d2f4709413044e463966197564305415244cc4c8ae94f59c5654913959470852a82978aa851d5107f52c5f4515672920cb1341fd3716628d654e41a2b2aae314bd09912f2ad411c29882f2644a5102b28b129214aa0a8614f28c31c89089146504bf13918e3d9330b10b127c628b90a32f463a5e29e28253cb117a1625f9965cc4e46249c97327c27c29e9caaa13eac8b9574a0947147604c10a3aa2122aba629a8978cb2821493055d09798232c4bc992f42743584b91e0aa93e58c24d4555c5e98209e9575749393e09f52c1fd4527a2657132cd10529a2264a78544d151d430b10c117153c60d5515561c9f106182a3891aba1914b5434d41fc09f53ccb1821465f8bd06099a1fcd14d40eea78991a25985293531cbc94106685f9822ac9f0ab31c224af1661325e86686391252863863ab63f82daa391655ca08449324dc9e9792c55d4e529)))
(k 7 18 0x918c71621290d14d44ca5a1a2aa95127e27e4a4518418578ee1fd3526e9c8a193531c284c12f45046391e18e1321725b5710990eac3895156648559822829d8bf4940612760c255992265252b21d45893e01dd23325252b20d12824fc99a6a5e93a0b948c6894e0812ac318752b21929d8b117a0b355c27d254a4cd0b31922b4a084fcc919a928ab9622bc27d2d0cd29c4b4bf18e4d545))))))))))))))))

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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H1_R1.H2 := by
  intro c p hlo hhi w0 w1 hr hb hs h3 h16
  have h1 : 106 ≤ p := hlo
  have h2 : p ≤ 106 := hhi
  have hc : p = 105 + 1 := by omega
  subst hc
  exact one_case (by decide) closed105 (fact_or (redAt hr) (redAt w1)) (fact_or (blueAt hb) (blueAt w0)) hs h3 h16

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H1_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H1_R1.H2 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H1_R1_H2.result
