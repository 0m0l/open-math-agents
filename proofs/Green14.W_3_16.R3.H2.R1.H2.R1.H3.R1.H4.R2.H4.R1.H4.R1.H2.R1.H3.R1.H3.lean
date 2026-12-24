import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R2.H4.R1.H4.R1.H2.R1.H3.R1.H3`: the innermost unequal reflection pair
is p = 107, the pairs inside p are folded, and 5 more cell(s) are fixed.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
The reflection step (`foldM`) reverses every lane.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H2_R1_H3_R1_H3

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
theorem closed106 : ClosedState 107 238 ((Nat.lor (Nat.shiftLeft 1 106) (Nat.shiftLeft 1 134)), (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 131) (Nat.shiftLeft 1 116)) (Nat.shiftLeft 1 118)) (Nat.shiftLeft 1 114)) (Nat.shiftLeft 1 108))) :=
(br 115
(br 102
(br 103
(br 92
(k 8 20 0x558888da05b2824a48887b2864d8888da2ac5ec50cab484af12d0589115ed27141484c588327603749cab1fc2d69387f12756c4249a95629d0f44c45c464a70af44ca895711112644d2724695893a1637c29d3f09509093f48c4851f09e07548d2d11f43c9c93225a43d1709904ca464a9391640991b46b02d9324fc9c93620c30a5625612a8b8c613612126d2306d22e2768fa862224841ad414ac504bf27c26d0911f25645c7711742cbb1130a7226909512722428f90b0578c210a53a1e24229c37a9e13548ca096523200ed1326c814bc504712525440da40a3e07526d2115b43d0909191f4245093f25644c4da4e2524bc8892337cd3)
(k 8 21 0x24610229c898712625c4d3027d1f12649c4b83693b29cd303889a93e2d89324e89851896ad889820d1311349ca327655c6b07f15128c538f65684f93622c6385ac9b2465d89082761c8419261bc4852315725a2ae5b5272fd192ec0e255a2610923e4ac48cab91f28614c95a4e5d8811272428993617e1068985fa322242463a94e25448cbb1565182546f42c9922214615e28d211162728595109e92b2a24ec28d1749c859562429f8545272524e444a3208b282908ad34c15e4c9192722250f28408491149c7f10931c26d2144c4b95727e43c0c61fca18d71ac0814fc9386308144d630b5a12aa8d726c2b4ab28c0ab9368492115b49c1fd0f48d3b087956232909272464fd2b02ae848830b24a490aaa4d916022cb393f48d570a616b424a30ee246a1828d5709950d210a347c9b02da5a4852b0a343c6b9761191062ec8b24e0a74b52912d1166391142cb1))
(br 145
(br 133
(k 6 15 0xa31164fd2912a53b0e2e4ca859c98aba8d91917a0bf2645e94b1314448fad61371315acc917a4a5271111294c54f)
(br 143
(k 7 16 0x13516134c6f812a51a521062524c976564408519523162a4ba9a6968ad8224b713b34c49887b42a08448b5828d0f50d411ac2826993613b2dcb105b943504132a0ac25d84c8878b75044ecd317aac8112a0b92312504b15542c45d89b0a244c698bf94b13e594aa93f50436a528485f9610712825d86b1be1be4996f1421464d8d34644fd11)
(br 148
(k 8 18 0x29c44d91302c386128612e2b4aa82ecc90a32a587584645950951696242656d3022c4458648ad2feb0a821650b15554114f17628258a8627654824cb91526984ac58aae584a197f28ec3a421722da2929a962684c094145c53c649110cb2e4a193715b26c27c32c8f2b64dc56c9b242588568cb44c6985f8bb26e16156d1324c44c7f112226c3a4e2d224e242196309521522544d9313244c4a088534c184795845c89b9312c44c48901612a57b2da32e5b89b29c4f9460c91123697534c28c6995e2fc2b44fcb110665aae08b5845e89514b2c24d44ca62132a084da425d85889093e09b554ad0612822c4c903f99622457afe162a38a08c6a424c45884d97a5da868485e8bf0a72e4df)
(br 93
(br 173
(k 7 20 0x1552625648889893d2b2149445271324d449cc90b12ae45d192560c6538649a64f8ae86488b49caf0af262a58a49311fca094f026d410835242f853a9e2bcc9172968648cb05ba6253a1e262342ba84109509f1840a24a91950417c4a8820a2232a097a4c8a089b1e45b4b08e212a584a184f936648b197f2e41463e8519361c44b8891722b44196222d09)
(k 8 22 0x19227c5884f4c91190a75249f09f18d3b0c4a1227e6482aea09212544888965449c90a2217258814e64b06444589214f414e6493d15a2c44f13d32a2c829c956e425a6492769c32484a7619227c631d44c43240f63f90f4254723246c27ab0a4e0b90848ea4da8e0b951c7b13d49c4256f1475952107f1210a74251909b49c5f843d6111b2869088912108c951272429e93e0c9254632641194845052d51c51d1b0914442fc4d8a71128491623624e2caa095d4843250f1b40f2224589925245c88b2228b80a2b497b2aea3826d4749c28684a1e05650951d8d0ac96129ea3962162b2a42244bd))
(k 8 21 0xa38b711b13e2f616746c5e83b13e245212962129f92d51c9589eab61fc9b08d93109f4849b0d2236488a122c2425493d121464cb04312128e5383f85751b51c51c3fa7e2621444f4a943c4b55b2122ba51d2732c11915d46d4713d2868792722e424cb17c45caf11725c24e4d89092751c3252d13d43c3242bd0956d1305f13246c2649b0ad51c932c42dc484889522e4d312709f1528789d90f2921d4c482a5a9312524b113e9084f9261ec29c45c4ca8214ea492732412a64a225189e85184888da6264869a8253889a1246489)))))
(br 152
(br 133
(k 8 17 0x1112a41365b8af09b2ecba992132192ae9621922c6888fe163574c7111036a9e0995ad373245894615b2242b25484c83f94e45c28ca92c4b585c5792459f36216263844ad21171469f96f0892f208a9eaea057ab64dae22ba2b2b5a6e13d5acbc97e0a72fd890a594e136ad8bea7eb09922d2a1a5a0b729c578649522b465919222284d303a9321324093f09949c368850bb16e448bd18e27a508449222d2284d31892a488a721750c95943088929c4c9172a26c42b44d49115d264548bf8c7abe1929f8f62be4b8e1a2e22426c578bf1964dd9f28c4dc5185f2c41368b85f9161163b8cb31d1b)
(k 8 19 0x97a3669855d1b4453d13d2ac1126489922e5184c917122464849965444b443c511432a232c488b1884a6a5c4648a21428789e9268d829d3d25c2ac464cb25a484544648a22ae2425589910624c974ac24c10628927116504cb51c544558b715a51827a538c926c878ad12628463912588a88cb04d4c908b2c55b0c711232509089143325171328d89fa560c9244d32722a246d2d1094840b10c92449ca222255b26a0c946c8c8cb45c46c225354244ca4e1173249c8d326a50490845cc949c88a7a2122326592b2362868b927048a7669853a7a2d29aa1e0a0996589111694ac49cc921218e32c8351cbb032d2726a4bd091be4ad29))
(br 159
(br 133
(k 8 18 0x127127574a792944427a6494e264ac89395b195127444bc951112ae94f0af4a4204990750ad992bc97b091224a894e9c822d5d29e29c4c851112588949110144a71429c9590a15451b0c25c864a2e0a722e32419117cad1121a12c25394325c64517244342644ad11230a521922f20c2b48a322e15f5857b18e94b020bc8c2b08308f6224ae8b956440a5a0da2aa13b2b4388b10b11464b8b91126052d058a764dd5116b284a70565793220c22c5a14b4c6969264544bca720970be26a3694e1f4d322e53d19)
(br 105
(k 7 15 0x8fa763461954b51f2de27247cb79572e54113b594a49211391391d4149324a728222cbb2be888888908df2228f94154432a37d1b0a9142958bd2be43d3d1114bc222b585d8cb12a284548b927a4bd5d49c1115e425cdf2861bea7a3e4ec9b9411164bd29)
(br 101
(k 6 15 0x26411756d27048a228d92d21e51c45d1911924e50451d3b22e4c89390f424bb10f2a44453d14924e4d48b9632a615351d2121250c49d3d2825889682725da4e29ca0a122c529)
(k 8 21 0x159264588b9484c185049aa3e4e412e8f836947465210834ad3b0b70b928cba92725660d5127a15126a146a0a121394452b56c2229390952c49d2d1114dc2dc10629d194eca394b26a8788c9412128b8abaa60731832c46f9062422764e46b9175443694613728d7309108c8ea2fcc5a4237c5895326e5cc9a8a310e0a329d3d24c276848df04a8630c90ad4446d13b4d4a31be2325f47315314405d28c9a93d1922857d272448c18be5384489b26ab98ca89910e0df1b51112e49a3e14e54c2c4a32e64589a8a89720a74d45195d139172a8a2211154458a321624c888a2e16224cc09172a61242c49a946848654849732725aca8a3228e9d8a3972444488b7484bb46c2c2939112ae4dc969174a40bb2a6ae95f2b22245890926a37d1b25e4a543))))
(br 75
(br 187
(k 8 16 0x25243c53c830bb13227c6f8ab47c8b89394b22e53c31a1611f14b42c9327645c28e4ac932164ec4d8d70af9268fa36c9856d1b25614e8f8cb2824248784588892129c1429c93d21e52c9094926442d29212504930990af91f5e49494e2964ed170b788da3ebc95d22249d0b28223e848c6b182c52b12d10949ca09172365d8a111e2364d84252722e6590b1bea185bcbb1112420da3792d1be31a4850947c22c84a4e12119629c64a124ac888a10de22c6fa522764b4c597329615e47d5b1964ac3792711b1f4b594f42cd3)
(k 8 18 0x17612b222a194b1429389494f23250d0b10b29c50c29d2b34c17665a1e19616243c84ac64ec4194325212658c264489512523253b13b28628c94a4e13265895a2204b2c4389472920c721e9da824a4969350710cb50c49a4e2868b94b424bb11124e2bab1857d112324e5512e635c26d430ab2e650c29ca313237c84a3e11f14e35d630b150d471961322c6538518c945c2328895e23e8489ca1e5da3619653c3f8ae88b87f0be96829d1b1bc938af0a353d631472760fe24c5188da3eb18b1a2249d9309319646c4589b5cc4ac8f8a320c5ad4342c2764aca797629c53c52c978a1222538959be4245fc28d0950413e849674ed1f0a74f453c8f87d0a746d0b34d5b))
(br 173
(br 68
(k 8 18 0x6494702c42ae58a124d8a151c518a4a7a8d8c0896a820c744d0947c2ae588c713528ca8a320c747c8d9511bea188f8c74ec23e2c4638df26c9e853a829589c90f09da5621e58ca3a3e8c88fa864dc9a8424a4a762a2a194f1222129ca4e232504879430de4d4a492745c464849810849629a9390b95448ba365d831c5ba26226488a12a21622848b95149c958df4a422c22cc71ae23e4d88d8b718e22e9494f28c2e453d2949d0b169056a5a5446fa52226a489d8514642e47110223e27287a8221e46cbb13b12d143272a09511520ea9d8bb47c204bd2e24d447c14e37a8294a121264a4a11292924b44084e453a1e16e9493d11f2ed4114214e4651b324d3)
(k 7 13 0x444a0891142057a364d88d9461161fcab2a245c28c84a52538cb1a60990995048ba1e34c35d2723654428696849a4e46c264712e45449491721e4886591b15e12a5ca225d84b4af29e11649ca789695e2852912734c2e51b0bc95e53d191372be53c3787f4450b))
(k 6 10 0x24e50429d130c928c2ed43093a525449591914e698a3a1e2a225253ca9091324245811428589482b52934d09)))))))
(br 111
(br 105
(k 7 17 0xc512b2cc5e8a51112044a9792b21e427e8884193f4a49c85388898a54c96ab6286bb894976252252a199e5c828d2909ea561564e54b176888369222f44a91214b2dcbe8a52b2a6888856cb1a5697a3217252c5b95925e122a9a1222256450d394d44f44a54b17a28c4889502cd2b28521212222aa8538b32b24f48c9760952ec2dc5e89517695858d29232a68cf2e5230cf0cf14e848a123e4f50f)
(br 145
(k 8 18 0x12f0a72fc5b85fa7a09489117a53ac62dc4f90f28c2545799e31456c53909163165282444c54acb786712107552c628ad8b1912418958ce948931215544a453ce104ca3244470aaa2e4cf051a825845096527a8785393e598aa91125243ca38444b94ac4fd1910922243c2c6112258f61ac87946222959068f88f8b187323249ca313152c2f21d4952a429a52ac24f414e8c8a902942f88326429c7119ea384c8754f495484424a584c9464f417ca922417c57a220d6232548a5112174c50a6aea4a42554b24231491012a84a8e4c4489324f48888ca52314bf0a3a5a07aae9550c5464c093529a4f417d2905f155464bea2243cb905994629c2e4bf384bb)
(k 7 19 0x9794712d2ec1ec2dc5a4a89722f48912e2cc51d3f4a41f4448bf27a12aa392f49c49c949262524bccf0b30b312a2ac890e622214b47cb488727a27d2904a48547c4d84851f2ac4f887122539721472ac538949665e8af04f48347c4a98e2229384a54b08738454c59983444264548b923e9e85991f2529097622213d2e51f04aa222229e9765042ed1945c2a48b91911f27a888a393949c5098a9585d91f1193150f)))
(br 105
(br 132
(br 103
(k 7 20 0x21d5b29249c13e569711028988b12e24c1021060f2898c25693128c14a598b8a26468504ad12e5e8524a5049c9a90f28cb32b55300c2a09661c49895a9184b8b32ac0f6638a34dc44c5281ecad31c8f1361662b4bb06129c23e9789087f5f49a87712f48c4850f12f1ac5042522bab2a820820e628861252b88948e2bd84db1a282b4840844a828789da428980fe9ca2643c8715b16743c4bd1f2a250409b20494b025052354cb9)
(br 143
(br 145
(k 6 12 0x6360caa9652b24dc36a684ad1431262ba9799225e30664a5a5545d81d4a696744cac889a5a87a8234244c1ecc592a26c4bc5b94e2cc5e8bb584146b08569222f45caea17a25e648bb1720a7244969375d591)
(br 157
(k 7 13 0x538ac96e2b214d3242dc9159c908ba8b75dc3245693e30e6392e0c9282544ad15612e2425397209129cb71520e2244bb29444c534ac8c92542449b0772e47b05b8909762043a8a088112a6490609f2b253aea1922083a8ae59864d512b25f42b2ba96725ead84aaee0952b2a8a9a1662e45d8af883544a512f0b72a2a69790d24e4949220a092a12a4b8a89665b8254a32045655b02490662ca68850ae634a55c489)
(k 8 21 0x2962722cc89b0a1062a2245850a18bb2cda150426ca196729e1460ea3422f48944cb78a188952d4111362452c44d415f444d5f232156aa8a5aa2171504af96129eb289c822513504a893713952d5956c29c5596726e2b6bd95f09112aa18bb242bb8a5a3617a286225411412cd5304883f9922c6b0889a8297852d414e467d5124ea681fc97828d4b2b2baab62f69c8ba8be3268986d19f10a1b4648a092e31d4d0890d61722dcab2961263249b19b1125da86122136648bb05c92652c5d8bd0a31bc52cc956c5ed7724244c7b0c91612a42dc288ad0c2564892cd29)))
(k 8 18 0x14d02b52d43ca69435649c891a6252c9a91b04aae26048c857a822369892d12350c2553b12343d6714b2469b807a2143c8890852a56721e26e32d3b46ca0aa214f08943cb689356ca5891ad293853cbb93712e21e93a7690823c4d99231c5c8cb12e097972479430c726c5b4b309356c890a599f5d4bb242163504ba9610a31362bc549921265c84a8519964892104c4b0aea504ac8af254a58b30a94842cd4f2ec0daa0aae9181ac6496352c9b85b95715e4a848537262ba82bcc914b53ca329c2de2ed2304fa46cf95f0a0a464492f4ec14e6044284486f19252cafac60bd2253950413e1bc5389a84f8a5aae5bad22f42b4b30b756489192b8824523644244244c933eb092144d29)))
(br 84
(br 83
(br 135
(k 6 13 0x2724ec9a98a2248713909591d4e4874f459d5123e1394ec9e92328c4f48c95d1225449513d23e8989d8254b347c2ecb0a464bd21)
(br 141
(k 8 18 0x5a4c50da4b4a8856cc915b1b4bb1692a25c94d0369724490e19227a8894627a8981d49d88f936518224369722b64f4c921c445135745749e92d0ea4a89d8b49314f457d5124647d2115702f95713eac9672ec278b2a424bc858a346418a10e4f5692166484aca592f21c9e86594688851a3247c27a438ada1614697897a3e9c89ea262624649514b13f4f44ed1f2462552161c42c32c8f8b748448449859521204c515713123e13d812d210e2891312a648b395b13f3148992123e4884ed1923a4e4464a3544544204908511124391f226112519232e579)
(k 7 22 0x2b230ac224609509128c28848a3eb092f226bc8bca9216e449954a44ec8584392f524810325614a4710ad12ec8891848a265c894aa20955e4628859469884eca310e1469896b29e4ac97a3214609e01f8b728c832568f88f23a2ec52c8b0a305cb308b17c2cc2508f0ccb484a49e8da93d4fc57b661463142569f89ec391925e2ed2305ba3e27a9192a12b4a46284188f02a8ea5189b1223151f1964b84590e27a2bc978a34c521)))
(k 8 16 0x2591f25e24c1ec23ea59514a45a44883aaba306a8a1646442d3149c44d2b11312613e24d1f4843150f12125221e484b308720c858a6a3e2b4bb0858244438792ec9c92f5742ed3d12f22642c3c98a6488991d25e17696841a7224d29098a7a1315748c98a5450f1134444f460c4f491976ae89394f54494848c7724c89a420aca1e5d92710213b43d210879766484ad214f442c8993d4441769390f27a44848d211215442422ba1e246bc96f0b493727293a7a21e21d5b08742c43c8892144cc55ac8b))
(br 144
(br 64
(k 7 19 0x31412b48d411132465384195112e49c3c8594959395049d8c26788992308daa21235049690f1b4c55e40de14a5984b8c58de6794b50426d3f06d02e89120c2f89f8961ac630a32cc878a092f1d452823c9702ea76444a09532261d46d0d66794e8f84ec4ed232722946113f0f2234c519e9e9721f4458419131262cca1)
(k 8 19 0x2265449491f08795d33c4649498a0ae94a2cd392325449e92950411f14a8c8b308d124610494f422ccf0aca3e48d290b32bc5589c96e53814e30a723e9420308cf53cb595d0fa15d12e538cf47ca11a425c528da0418ab24625c498630ee4a4c51232f45791f16610607a10e2a88b24e5989704fa46246a097a27253c9b9562465799e1f4a11763c82ee5da1e17614a67a3e19eb592303d92e2948f98a4a44a41dca5a3e4984d897091a5649c8799e19e2b8254a091111326ccf1d43147f09b08d1365991b0ee5d81e4cf0c64989f8cf16e282444b30bb2948d92f47c6f02769fa3e21c27615688a365d848a4621e2342b2634712ec308439226285291d33c246948c523e2cc678ea3693d0a528446c0da8d8a10be9f96916643c46c8f8c244c4a448a4633c7729cb9))
(br 150
(k 8 15 0x29e276a8843c21c6125e0c289a8242c2823b93514a0a0b7a4d49da1e28c8129c47c59c1bc7b56cb484092f25c214892453912a0388c0a16b591f13b544a71b425e0baa4607e5b9355e4a712a488b309115a4e4918bb12625e0a72453927e48d1f50447c47c6f216a8a520b5902b8895087a825d8224a70de21ca0a621024c4564a48878a5a26a08b4a62ad98a14b226a08a0a9e5651f08f82251318491a82234baa520de2521851f09f15b294504438de4c49498a10e5d8898952524590b14b07f2c2292b8a1647c25c1b46b16153d290bb23e23e9792b21e21c4a5135041125da6222627e8595e0da22c3b88714144c8f98a539224f4c9)
(k 8 22 0x1672564dca723e505112520c927ab0864902214a893109aaa25c84380750815accf2844ad1f29c68436a4391333c56c51af21665d82b68994e628ac92f5bd4111323a9e85052b27a0a72829593d23eac853946a89721f4458b08ae8fa224508184678a1042902498308af15624cc51765c89d8628bb0c51855b3243ea8206498aad8812a233c8b1e498a1e1929486492f03eaba898458de2e511008717ca12f214a1d4812e48526214e172519b12f65a42c86313e0fe3786118e888c946c2ec3144491f13e4c421c8106b324a71371462e50b0a30fa2ea8892f49c44c8b28217222c22c6f0fa4c444c22d2f146538b3aa22a25da1e25e2e52924539)))))
(br 99
(br 132
(br 137
(k 8 18 0x641bca9126504308548ab05885895241893044952d0890aea2bd2904ed472c5652cc2cc64c2244fab69487f1962f8598b16143444885bc8915c578c95a4282568568e23245489689311a688558fe368604112488a916668961162948a38aa5754d09513b2a44d88d24212668854b0a5d4152689411b4344598c928221847847946c985b8be12a2887f09112d1472b5712820a90e45b96608d534be92925a689128f8a6819c7f11a2dc56d2714126c344a08da24e5884d8892cd1f15e52849cb10892cc24e5287f156688bd11a26ccf)
(br 103
(k 3 4 0x831362c42c4b3)
(br 89
(k 6 18 0x50408d2a43a8a547c2325d9623444485484482c57532452ab60a950d470da8780baa3e564a4b8a43cbb2a4464c1912504689575453b16b0a8996c197517e3448f88945c97841811f184989529d88916245cbb4a449c93)
(br 161
(k 7 19 0x14629a29a5195b47c234308a314a17c2992708311f07b10f17c5651f12e41a7626a298ee1063984dd470a091225498846c7714a2ea8f9620a547ca34ecb395a5d84dd1f34429a262a896510e49cb78a6a3e4fc8b9765f88f0bf1761372de49ca4a9a56d3b26a45c559361761d414c578bf1365586310e4992f0ac96756cbb94f17e9481312c50f2d6a885da4e4d4a085885296b4c45485daea8b8a88fe24c97812a49a4e2ed29129344cb)
(k 8 17 0x20912ac9210911515357514a8f8255272fc2fccb0baa3e4c537041a3e648ba8a4975152324a345c20c244cb141112564548c928d0f2ec23e23e418bf2ec45873056ca4ad65d4a688ca6265851a3ea888fa8e0a947cab2c42ba9f89a8cb4c45185491225c24259c9b0ee5942ce2953527e162ac94d32c2542b2bf90626d3b13f51c45c2c53b0a551c5197e5d82c54709112612f24c710b71265884189b18c244498b128c51c9d9a2a682454d1a214aa895b13b4e5850b10b99065d86d0c651c49a7e8fa362ea5dc5f8cb2624bd29)))))
(br 144
(k 8 22 0x2265990f2842942ac44c931665085999e45824c5989b1564ec44c8b2854112b1132cc9d91b1f422c5991b4642821668f9374ac1e4cb24e0fa0dea78cf44c28289892042a56598a325e2ac5d94107943c659160795640b35e4878f25448b1475245bad646c0a544c792361fc5b9270ac949236628cf17749c5b9160b31e47d262ae88992919e25c4a4712f22263f83c98a49c1274ecbb08532c8da323084b88d9160f21bca52624896224e2568987b2524bca90c513112e2949389fa3e4d84999e2c40ae90622ca12761c43999e2262f827d132964bc9b9272c48f87b12f46c24c4694a4a450c9711f244ab1131132c4a30678afa3e24c93afe13652c528b70cf49c5483496324e504930a92ad13026c791262b2468611520c252842a528992f314b3027ea8966294979310511564c44fc7124ea39292c44c47f0412344fc9132cd1)
(br 135
(k 7 16 0xbb03152b16646ca19474b4658a105d88b8de2ac1bccb2c4a38932a467a6227625a5d4a192f45c8d9414640792ccc91529c824d3944c1429c84291f0cf4b52b11f19e226549121525888f82c4790c52a48f83c99e95896847ca388d2b23c93d0aa448cf162898ad92255807925a448911528f96944c504cf2a25185dc9f95b2625494132cd1)
(br 160
(k 1 0 0x0)
(br 141
(k 8 21 0xc91650ca2d617517e5d8935a445d7927242d1110b3248f88f8fa488e1232169296196518af3328588318a10a42c17cbf11f44c3086d12e32c216489462e20fe4289329431479024c418f61b45f92f3145091314a28caf02f8910c48ea628831461423e89309142c890390c534a3c8a31062848d14a55a722c4d1028d1742c9e91f0489174c4b12b2116a8885a7207912e62851a62146528a1a8e10b12e5593124c564a889f2164c45191218a27242a7a2a22a2448c92c418c5e4629592ac58a3e689191c29681c2659620519762555132a61cb595d2261765753d0cb2c51128e24c858c923e4649c8054a8ab24f424c9b8a8a86858a307932c0ce5189b8a326d1f1c216942c498c544418aa682b66288d1462953908d5e48925a0c55345292d56426a9c8a55a5130cb4c447c88826d39276ac89c94a2ce9693f26297811241aa20ad893262a893e658a31c2444b1344a9)
(br 84
(k 8 21 0x12b2cc3d8c51264a49e92f146a78258e144c6f02ccc90a6a1626aa8a569893b0c94644ad112263844d46494f28615a5a51319622688a522324449496322662a2e4e406d44c9c9511669493b15b4ac6583c8898af24c4884f4a89111e49f8b316e5d48911e1263f8478820ea2728990e0b71929e83c936c188e913122a583689c891224478cb28d0b12b2722222cc2a95d44c4e47931444494a5e16b0b30ea28d912c6555513020f42c89f192584898e125a25a949112c4d1)
(k 8 22 0x24421644c9122c56c5cc2950b19e2c69aa2618a244ab0c54bc21648946216146af96650c9d82bc7926a958cb34432495a6211325e448cb29a25d290aba2628e122b58d119e4a48b17632ca192b44414a898598b8a56085a8e2e288862a5257a264ec1668597e2163f867a5e32cd12148c85ec2bc3148b0af2cc559a228e6492b44c5da9e0b490b272459174442868ba5210b244a1024c528b310a5f8890bf52c9e82f83aa7a28ca59422c50b13e50c4f52b3447091954426a26a89a2e044a262cc9892b45cc9272052d0b1629899232c9d9432265456b0b10c92d24e5132a2a780ab24464a522944a53516227267a2645ca389ea62272a8859a761562ae8988517e2bc5989491a4f44ac4898a112a88a5162858949961222c4793441928ba323852d)))))))
(br 132
(br 93
(br 145
(br 173
(k 8 16 0x4a42452d07550c2a58126a286988ba8ae83faea5a53131a5ec24e98a1e262a58bd98d5849510f2964d4b5a8213b1045487d15a2544484c94a0fa132308309121272645494123220a622760f629c41a62254a09922865c8b193624e4dca790f1274c4a09350cb23eb384b936489462f64b4a1830a820b644ab20aa8a6a6a49d9f17926ec693146c5997f18d18d13527c4c52724467c5f12726a2457f09933ccb09382f8754dd9f2fe47c6716750c47ca58c0a865fd7b0b315213e2ccb90cf17f49c3f99650c27d3b1361754ec5054b47ca314305f531534c4a4e2629694143cb1)
(br 143
(k 6 10 0x5356d0a5adab08a5a8227e29615a9fac2132a0af61621624196e1610b120d3b0cc94167cb5828c836345aca0af69fa322ba4eca589117e6354306c4b1a5216e26d2d28625a8796225a50d6115546575)
(br 148
(k 8 15 0x2d8a1a42262534ba92209392252d9130216950ca396350426ab499f29a98849c2fd432b252ca7ad2594a0a424a8a1898966286588b39752e65fc4192212aa7b0e296132242338244388790faa183c9324d92a08315e5fca78a197e29c910f416e19c952f632c1364a94654ac21271ec9a89b1460beb3808c49a8e136aa88327e1a3276112da936c68988b6b1adc8c293b296bfa8614319eb38ba9430826bcd1ade4fc25c2a4990a6b3e20893946bf820893aeab98a093b28652c5716120ccb01513226c4194e2fe504b1935090aea1acc49415545556f2b24fc5a54d175143322aa94d26258d274dc7f)
(k 8 20 0x1591212ea554a697b464c384eca69963f84d43d12124e8c89d8fe262a6aca2ca26c5bcb30a30fe5fac21620672c43d2962fc0bd26c9b87a48858a4209b2c4b708da4217a265752da5042ca90ac207149cd08a92b2644448c916224296b1a12750c8d8a0a6e13632441a760cc9129a1275d4488b6a36cf85952127614a067484992bca693f5ec2862b25797328225cb69661dc8d96719729d0f25415e0b124224d6f26c5682256f4dd430ae952338d68338995fc6797e15d292555432da286a68bfa4e8d8938f616f15a9b96e0f646c5b8832422fc4d94e3f85fcb126e16ca1830943143584b4955634585312822b2554c196f2865e4939732c62fab49412ca0a913633c5eb1a214bcac2908b99592ce4fc4847b1435fc539372c65a57b46547))))
(br 141
(br 163
(k 6 12 0xe24fc29a17eb188f93554cb108317d5355117750c544730610ea5e5691fc59c5451f15150d0f15308926e4a84d88350c5384aa3e3624fca18a19935a4bf1712c6a585f9514e4911830b9132528bd12e4ed21)
(k 8 19 0x4c5431694fc9b8beaaa5b4c684b89109314954c9f94359c29248a962a621c419a15a427c9f9469a8b3a7208515658ab217119f12242a6aa686581fd9f05f4913162959f32c1fd8d4fc32ca314e50c2fc528b716327cc6a6e0b113f1b91629892222452c5567c27e5f8b8ace2258d191564524419469a8635672e221cc885517210a2bd4b14656444ad22b650c146a6a6e0895f531044a620ea50d275a42a414a5fac6326b3a6a2761469ab1a8baa22965645f54d12659c9c8b99674d4ad89d95926aa1a1e2e6051aea258910b1119254518a92dc574c95345ad77083294c88b88a6aea5653947c5641375f4b596517e9885f49104199626cc59591465885648531a5951f4fcb88b95444fc9902dd7326ea88b95dd21))
(br 157
(br 135
(k 8 16 0x12120c28641946242db95314362c0ae8c93105d12d2948356c544a1ade242b98286232ad9063ba8e1512425284b24e132162ba9593249a8588cfa42262a8a8e5985448ca62564a5853a4249d650b9a326783b83b92e2422b6989170a54b58303252d262ad84194a18c939352cc48425d1917f2dd7303f9461594649933c5445d52d26a0829396535a4854332c1445984858d03928e59932324488309121c41192549089651c2e8b75d4132909412e42e44ca9629a14d255750baa86598a093258890943112322b09752b2c58418a6aea2969c9412b428c5448c96614ac98b729d1f)
(br 139
(k 6 11 0x9b27eb182955154ca191f08c94347c9a8cf5ec54c60cbaafe4d447d431fc584a6827ad61065253502cca52c4b399e0c24c81849947cba847c91149504548962b62944fc83324a3)
(k 8 17 0x15327c22ccf5d427e51b0629a4a54b12930a908a68ba996a184d55304f96f534b74dc48428d5330e19e9f96f2865fc9c82c55b2fe2d833d2117cb30730a313f16c20aa22cc17c9fa52146679212fc2fc54c770a30ac2ee4a8b91362a57312750c54c152ae94a234195271222ca272c69924642c4850166294b2a7eb0a42574488484731225ed6351c57442a860e228c2fca1a822445526428c192cf85b87f192a08ae93f07a588715640675ec5b0f650c184a32fc07f5849cab22b2a88516342fc9114708d0b75dcb79430b3614a50b325c4645656b0589b9544b194f2a6654635295cc5857b2829f85999e909061660a39669087256ca68a18a68723f89094d244518a98a3242082564ad8a712151cb30d8946a685199e258c997714356c5d0538a3534b75d51f)))
(k 6 17 0x9f93109a93f16e9499713f59452a962cc2dc9f0c95bc52d5b2d627e52d531290ad8ea27e4c452d27544b389750c54d6f13e8b85ad212ee4fc54498a2e5649c92d26a878cf))))
(br 75
(k 7 20 0x8d29c52c9086522e4ec4a8a68ad94e0cb296484a711650c1d4254b12cc28c588931fc4849f06594e5543c88f26c2cc890a596632cb715e948878a6858ada0da204baa325185996e8fa462aca913b0916c48792124e4fc48c5589f192a38b70b150c1625395e09b2a450c26cab2c4126539672864d4a30a92dd511968d8cf)
(br 84
(br 143
(k 7 16 0x43c5e8b109da9a5998d0b12449085c8fe27c5389385396214e4393617a0fe3d8930ea1b443c2053b0ea1fc1b491236648a511219229c5296224625a40972276a18d991b12316211248ca74ec2c54f24e5b8419565182cc56d47122338a529a16e8d85985896e16e499461a22dc519231fc4e42dd2915f312a692114b2cca715b0b11325989da9a1669192d43d13)
(k 8 19 0xb12bc14e9d8878a58a1a76588af32a918278878b9aae58a9a2464c96617507a3243689126e44ca71a22e51b05342d2c411b4bc9a94e899262262f4ab05293522e05299628c9aa3613532c8ca2e1965593e52c236ad92109db06484a5a7e2ad550295351354c45cc2aa5295b20c5fc6324e2b651a766594f1128784c50f24249cb304853108791728c4ed1b294cb1362bc498ab13124e59a8627e295472c5510b30a7ac62444d9130a7a46a588f08f2622cd3b14d57c67d2f28c44c9199612144ca58952bc09128d234fc31e3d83f82dc659223d8578b64851327e03a996345231232dca30cb4c444c44cc91b42bc5f1561a2484a594327e544988cb2cc44d2f24c1730a32cd133444893f302544890898af05996e2bd2751c344ab14608f48ccb27e0fc28c0e26499651d312c529))
(k 8 19 0x162a98bf2ce0be49943051c7326c9a95b2321326786788f12926c5290f28e588948c92b62c4b784a8b151c879260b94a413251824eada5ea399e5fc24e2f95a02d91a67a1e09b4a43c99259a462ac52c4c8bd1270d152c5348b0688da66c2f96928e5543243254b14b51d230939922e55b1235bc9304f85b9162186d09f1ec558fe0c91d4458b92cd2914a1325ec9a826c90932938a51412b4534b119317b12756d2f2fe5c8b08811ec0f6af8cb93928e9393543c34427c369725599e06d26c2c53506d5bc10a48c9b55c56c5f04f2461364584daa6a38af94a12f26c3d88d33c234b329d1314d0259534fc529622ad51))))
(br 135
(br 93
(br 144
(k 8 18 0x9f8723149685994f51ca1847d472628d816660c5e99659ca789da563148b23e2460fe27ccb2ce5ac51d430b3246a792b13b1472551f2646b88d94726232c4ecb313b4ac2bd2329ca912b5041064c84191624c2565cca5867aba458a584fa764c9960be2ba9daa653c1960c28c99e4fc4ba820952649384a9529188c92b0831192642e8a50fa9d88c93b18c2552324e598d72c40cb51c5953b2a61969186598a53ca18b2a5635ca92722728f9410991e4911230b396f4644646f065a864ec368e251c3152309da8632c7f50450428e504954644fcb30e223410e4298a24447ca188c99e368af24e4c8c998511946c12ea891f4ac3152329cb9)
(k 8 23 0x225311390a747cb096524404c89a9896126a45c8f8a74b40cb4c44cb326a4dc9892ca5e4b091d18a47ca3aba54895ad2065962084208610e25848f9812d25487d14e1b55908b22e0d745c8d8cb13109522d6b0658a1a2e98aba548968a692253aa21e412b286a591d146564565350c532cb9246a08ad8919474b4146ad8b126a315410b167c56d9114752c5a5650ab9412c21dc504cb14e5c52d332604248612ba9e8a1a3e2d209d95298a5aac848c915d456c584634a956456c6591b26223ea3a9623615b29c50c6592718498a765193d4e4c904ac8b96214eac943544c089d93546c56430616e518599872fe28d592a6ad8116c19622b254aa21712a24194f51d3b1474d451d434b450c96ace0832a628cc8ab64fcb089da6246ca1aea5040410fa192504614ecb391b28c5052b4e519))
(k 8 16 0xa18678344c5484649312cc478ad85d29c588648a914b56c3244bc9c9a29e82e4c524c26a9c9170a8a72a093133c5651914f27a264b295715223297a420b12323442a517544498988c512127267a7a08345c9c8315394bd5b2ac4c433d2148c20c35a3695823d232424e4a30a184c9560a124e4c8c54841434e49a9a25999e1329689314118a166139504cf48426462ab6156689722441263443f93512251c8506898a244b2a425389084392112a242629662aca91470204a096614b56c6d4e49198a28cc9091a42143484cf2c513))
(br 144
(k 8 21 0x13648c4dc4745e4545534fca713f26412a2149929418a29c4aaf29195250c4fcb58265832a658c4fc54ad6a384c82a4368398931842648b5e4265650e212d5e47951c62951294264b1053aa2988159276bf9632d25949951c5884fad650d234644dcc48a74442a22fc6291f5ac4fc8f89b939444a72864881b44a9231224756b0c197110e2ac2faa227e3d8b4a3210654c4b57913e528a393d48ca72865c827e4c825448d6509189ac68b126438a8e1d4458614648893d2863e828e32c5783298a4c952474538b395718a54d3109d83a89527629ca951c0794dca1b129ea460b12951112e25a0da4c8792e55d)
(br 84
(br 180
(k 8 20 0xcb324919472b2262544e12722f28c84598709545d1108584a93d22e28cc94c4574295172d688851c7f3844441fcad93d22e9883f9c29189ca9a1111fc6b89b9672f28c9430d7384895bc23a4d48ba621532469393521645ca1a221174c49927a2ba3c829d1128c4ac35d170de29c5fc7f2b2a88575490895d44c9c22725c8b595904a28c2b61d51128e544a74641ae4ad8722e10b2b65392b5ac444d09592d6465511bf172ae891ace2642a2bf9473846d4fc1dc445170369c228c8911626421c9b18a2225393e12a2221ec52a2e4e43784887b22c4c979172464af)
(k 8 17 0x13f384458a38be27e8894d23210e538a527248c52c5c8951232c4988990524b118a52c8f9395744399f324444a49c24892d070aa22c459c27a988c19234451715d4fc3857f1312649c86489fa220de4889b93906146498aa2538708224e1544648a49324e58f6c41fc2ce3089116b4449b94e2944c5172462659f1511324f845c1fd235fd2d0539114e4ac92d2322765e49c963119535511622951f28c4f41fc5bd313844f8af098943444c7888afe27e56cbf9c209b4449f11d26257aba15b29c969720d74444451713f17f27e3f84d8be7087097222253aa222222c9b88894e1964f44c8a75246292d15d564c9020c5e4a32a653845a222c55146557))
(k 8 18 0x444184a31924c42ce4fd530511cc418a30d71512fc27d9b0b195352c4e4bf8af60c4c4bf1790a34e5752465385f8a71f51116208714642c5c4988a518a5f94e14e4f9921350790892b4248a55a4296aa93733e5ca221115259917516259d7945c0a42dc558a31372b5690795e4e1244064a164c5790a7184116bc98a4884f8858859725b44d8da2f56b0c51e442d192642e44c84592b2720bf143145390f25c8b39712b60da519753246c4444a34c425688888a2e5892226e709575741315e4b59325244ec6d13b4e4a895d12205fa62488a48449495c428c5fa620e28c94e0a310e488de0858da989a126456c98962272272538bf2b22c4611811e4c90539221e4ae856d7126a9c91915b544919722b60914c45f8a51722c619693ab6a489898a4f4a8a2e079292ad92326221451c292c68fe28d6f1691464f8bf8adade488b482256f1352e4588911163f828c8927c27d77262a881fd232fc5a53d3852d)))))))))
(br 144
(br 107
(k 1 0 0x0)
(br 135
(k 1 0 0x0)
(br 141
(k 1 0 0x0)
(br 101
(k 1 0 0x0)
(br 142
(k 1 0 0x0)
(br 109
(k 7 21 0xf60f657853a265fabe56c0fe2fcad857b0e4c55f0af2265095129415e5faaa0618a52fcb486495514e5084598a28c5ba9e1429885099a4b8244bf0a894298a9618a12256c57ca5a6229c52c97256226ab94269a162acdf26e4ec9191f)
(br 111
(br 133
(br 110
(k 1 0 0x0)
(br 104
(k 8 21 0x6b14d14d2ce539530fea38bb15750c6793918717215eaa93f0b708351c54c2e45489918751d2b28c498a3922106aa85c976918264348b92bc3e88a9224fcc908b08b2fc8d07510e2dc64942029c931723d8432bc678bb0af244b506795b2bc9b1231764fd4b53c48c0fa1692f4c792d20d231421232bc4896a52c2bc0ac8d29195e4b57f15915e2ecb92fc1794b59529a4da8e32a2fc918bd1230b50992fc54a8e0d62a44d94d2dcaf042a5a2d4b94ac15e16eb997e29650a72988a393f0c3a8e648a3ab6144575152e605797e36abe2d4988cf01592457f17cbf2b61266484885f95b2bca705595e5da4605fa8e9f84895b48c5d93152d2711115f15907b126afa7e2d28a99227e4c464a961924fc98a5a262324bb03495211613f29a53abe53d2b1436a420d9b019cc922c4acb724ebf87d0af07e4986493127e488bb48d13)
(br 95
(br 100
(k 8 16 0x22a15e292458b39494b48f97215e47c910a722a30c631361725285c92322a29cbf93f1dc06d4fd1f0212bccd17f16e25c11648c9995e08b334a129c20c52ca72442849b0af2944fc5798622a5a5490959161422bd1506d48c52894a7e5ca9e0a105929c4889b17c68c7b0bb07729ca508b05929d1513d27ec8851ca71342e6918a714a4fcb9049a7e4a43b8afa2aa4a4e0cd29ca498e18718c2885089b14e30e488ea2ee256539322dc264c713d5c513)
(br 92
(k 8 16 0x4f4309150298d31ec51c6d01a8d691848cd325c30c6992312e2b82dc7b44c9f92212248d2b12b0ee27e4548b04d8da4885588b67c5289729c4fc698919712720da22c5eaaa0fe6183b99a44c910a70a75a496a5625843850d592a2a3891a4e13217349caf2924449691607e898a68ee5d84b56707f25c1dcb727e03f2dc2d29c92b24655497045a4657c3d8af07ea38870ae2ed4f2260871563687b14a0ee8884297a5390604b0a74b4a88614ac4a87f2922f44f453851d2d1845a90616a10a2bd2d2ec2d49117122a12c1fc3586114a2545928531)
(k 8 22 0x15e1c82f81c8a527e2bc8a869ae22be1448b0a512e888a5a529c89cab229a0a2444492b24a5490da488988772645549181d89892717ca108f898a964889929c4ac9c92d2b2524524889232451312c0729c86987b0d34a44c461891a26458988c32f448cc712a5081dc1ec378c522c52929132508af052a224d850986248ce14a2562623a84a889a6212a5284d22a14a4fc5f4e444c4a8a55a42445289929c4e495a5250822a4895514a50931524295591642542441a652d391394c448c98a565394211114a9c83a939264bc95944c2be9e97952414634ca513917cb886d246bf849c951220afad2a797913252c9689caee17a9894e0a12624fca1abea495951c6913913f53c949062561424888314609953c4986d12e5784a88984a8d217c3e848a4650a4e12eac8244a126c12a5087f2b22568994a3c8bb)))
(br 92
(br 137
(k 7 17 0xa529c4691630c5ba462465a8a686790608322d23554186919152442ae91a9615e55c5a8aba5a5d8aa8bb5c41e5390af14e13f20c2bd5723e5cd390b706d29cab8a54ac1ec9593d14648829c3f19e5d9a60b98a34ac4d8b52e234c2f44ca723d84394a09b1ac9122a50818c4c9231ac30d7709906b09b2647b19d2463184f4a4abe8a99f14a53831857ca32e24099f2e630d271762dcc9)
(br 147
(k 6 12 0xaa83b856cc526c2dc444508fe13628e4594ea7851a3e6486189b234324919561221026496a0a70c357cc94ac48cbb)
(br 152
(k 6 11 0xa580ee524a734d3913d15153ca4a8e2965d89b0a39422d45d85db1e26d2b02fa7a1992ea6541657951c51c5c53d2a2538c54acac8ac8b52ed2d)
(k 8 21 0xb492d12d51c3254b16e21c4b85386b192254ab16a4d89689708324625ca709750c1326484a4c925c9b09b25a19247c8a95150cc298616750c4b51f2beb98ee12e14614e51cab90614d2a229caa90a2d41acc30b29597748c9c846851d5120cb397608f28e91ae60b508b0c34ac5382dd6528cac929214086a3b4610a2bcbb2ee9185952b57c9cad2146256132222264a31224289496e68c4acc32ee9193928410c545230f222d4b03189193f1422c8a513230c8b1231861ec3ca962dc11620425d4b29c18c8f28c958ada3e14a5d9920528a7264c199212e13f324a8a969494716e21c2d2b8aaa5346793612248caa8a487715f11e4b8bd18c2f4578f612e12e3257347c5a49183596918c2bd5f4ac1b42845292e618538478ee678204a725643821caf2ec14e8f8911291642954b0862d23f853a465ccb734d4f))))
(k 8 16 0x11f3244d857caf0af2fe52429d5f29420c9123e14214e15e54897992528bb0a55643244a4a10f248a4615b23d4b0c326d4f0c94b415e51ca92b204a8a7624a94b4a58912e22eca49394c40aba56324a10c947d4f2b22ec5385084c4a12044891f2b25791134c262534b894b1235a4a129256430cab82a8a5922294a716e5c4c91494e4192488bd12a28c2bca1091142539a689848857ca50aa2b64c881061abeac83b856d5f23c2f8a724423d7303ba7e14a53a9614a4d84d8ac9326a4509953022056932527)))))
(br 137
(br 136
(k 7 19 0x2cc5c8dd18648c5e81223252313624c0452e55f2921f8bb0bf27e56c598ea4e42e49f05996eb8a7a27a57c8717a5383249c9265c45d96b0a312614e59abe375330529522926a413eb881f92648c5c4c32942a4753244cc3253d1a69c864b022b64e55904e46d324918af9a62cc6e8bd2e4c505c5772dc599551762aaa983d90e2b254caa92652cb5a3e14e1392cc3a85c94e5a8811363142ec9c9a2374cf)
(k 8 19 0x28cbf29a2645c8aeaaa29e1a22e429c9395e9e89895555c1329ea5a1a25e97614e05d55f4b595282534ce86253f594b9a7a262ab85d95717a638655652a657d374ac2bc4c8c92be282958aca5a282564bd0992be34c1062e52b1262ec508968933245f87a53429e16ecda82ad831d2b051a565b92714c1725d8feb2820d2d15e30c4985797634c18e9594224ed483c891634294ad94d17264a7a6282cc938951a6374bb13e1765c8adad6678648132ab94f2c2958959a66a58712b17225624c8b14c146958751265fc6e8d21fc4ad5b0a6a5650c9bb362be33c5e8791a2c682b2bb98d324910d32ea26e9587f27c1a2ad87f0ce14d56cc917a34cbb45523))
(k 8 25 0x1190c6aa65c49c85ca8609b2965cc64972176325194bcd328e3445c42452f02dca52ae2cd2f2c25449f96b4aca992d26e26e1773143246d4bc4bcbf0a54ac678bb96669894a8e555090979862961865ad2f50cad897aa62a63d85c8c32ec11930c464b74bcaa96b2a64b52b0d315530c529432e656cb58aaaa6a688c92d51d4f0c313f29e5c8cf0c35dc34ccd4451f052c5d95b27e16e6795325a5545554d0b722259a3e4ac9b95f28e4a54f4cc98826e33d1128e464a6a3e212a192f49ca0923)))
(k 1 0 0x0))))))))
(br 142
(br 110
(k 1 0 0x0)
(br 156
(k 1 0 0x0)
(br 90
(k 1 0 0x0)
(br 107
(k 4 9 0x384a0a366094b15e4fc6390f)
(br 112
(br 132
(br 103
(k 8 17 0x5898208797e152a38790bf25d3b1964dd3313b4bc4394912326643c3c93712309b30432d3317951c5f854b062a23990f2c424651cc14bd570ab97e5d49784bd815244bccb46c52432d2f09a214092a4ad226a99853cbf24c544428bf1262b6659632562d8658bd9629b846d7325e8797615713b53cb11574dc438a7a9224c4eca4a5e6982646991b26ea493313543c1262f2568b34dc24d0f25e12b29d4707b306306a09532565449a9471694bc770a75fc4948792f6644d43d92f332a4aae15b12e22d572c6161504a388f2feb79510aaa8e99855cd30834cc38a9e52416f25c504d355ca38b34dc9292f4eccd)
(br 135
(k 7 18 0xbaa664a42b424cbf18621c56c54456d332c42fd695d425258b223d9a629c4494718a0a682dd695d4a71061e4c69252f429d5b1693146888517e5d8ad8b484dd352f458a8e4ec6599a09308b1961263b8852dab98a9ab65d846456d470b119a558b716b2ea29ca08795a451c4cd354bc2b54d2ec5a4669861125f97a4ecab8ad8ada5251c589524b82ae4cc932fc314998aaa9a5bc585472b69d8bd0a729a2fcbb12930cc1)
(br 95
(k 7 15 0x15714d155322a3962634b48a3155335272f214d34c918a3119059aa228c9194d1624986694e938b49122762c4499413053315d292628498a704aa76608cb4a44d44bc5994329a127304a312716658d2351ca58cb02d8b324ad083524cbb)
(k 8 20 0x66b3a4a417b5a45e9612b659c949334bc1124393e5d833451a8e12f17b5a45987f11e089144a351cbb1194cc51d2963c30c519190bb5258112919a9d8464334ad4cc27cbb252658af92f15256c478c555c4a44a53b13b2ccd313719a1262c425e5884b9265bcafa52698890cb30c4a54f14b1960148cb0eeb494f286214a683d2ba949194bca49760d994b4bc25ccb182524bb18655cc50b11460618a4a465d8b35a4668a914629a8ca5e12e48cb9a6625ea58334bd2961fc9327655d472a22a22cc19a998999a629e5daaa1762aa2ec935a42ec5353325eb78a898a14919a2f4abad2162bea8e17a6446585a55f11e53c979a694818231458a92a3a321663147949cb7))))
(br 135
(br 102
(k 8 18 0x33a55ca093b4c4a72ba12e0a725c4991b0bd5d5471d44643c8da1522687b1820a90991523049729d8d03491929c610464a095a0aa538792ec2ecbd2762841692f4a730c890892322a4b10bb0ab29c2866596e54c32c60a761965088c8baad2296988bb2fd3308c96128212e25434c930772362fd6f55c4c851d795a45895a13226825c5d8ee1e44385b9521322a4608790c6498b62d22a48c8d21320ceab84ec588ee608ad8c60ee5489d8b70b734c3386324ca718104489929d693124282f2989552b407334d19254588a9058a7613424c8958442ae611b17e30c8916225425519284cf)
(k 8 20 0x954c4b10b14a49789d8812ae5ad130a0aae0a2504329574c44bc5891315132ccf17a5d8284cf1623d8970254a6a520bba524b8a089292ebc85cd2956cbb0bb2a55124433c2da2a4898489a649ae626a18356cb38b399e52c898a891b19ea38952a4508bf18aab8116539525e83d82ec2ec7712a2b5312a46289992e226679961763145f8ab99e3cad211317223cbb0b933c6989985a51351ca194f2fc9387105f842aa22dc224a72ec6984489333c0bf2ecb191329c254cf05f99eda8ee24ac686988c97e588679252c224ea898aab833d5114644ca585889f11911225c9795133c47829ccf25575007d554891835cd852da255291294c4a68589290b790a554cf262a88a79512aa535330a71614a48cb022822ee69551634bf12918d14eba8aaaa26182658918950454529172464c54ec30c5a4605290ce2ec892a22dc3b8b12f4c1))
(br 141
(br 102
(k 7 15 0x5bc5b8af99604d8ad146378bd1968b8a494f06f224b71172642b6a49314bcbb1372825444ca6609bb0209194f50426c656341a4b31b5490f203c92a4f4a4af62fc56a220b2304498951522f20e65f8f21764c84d8951524483886d0f22824a84bc6d5245d83c86e598d4824c895e4888992b5570b10568b12244caae0ad08930c5b2a455d8d2840498bb53d510f26044f54155c0aeaf25449a8f2dc8691822145697d4442a4a14cccf)
(k 8 15 0x18a2925a455d7714232d1706597651c4482b44c52f22e26e6897649ca48a0962262ba8ad88b97659c99947544b70ab926284888a897652434c9a8a3a6e57c51d5d15d6045a57544c1761a6a88951dc428cb2c4194658d31421e52f33ca9117246534bf13313609703d22e4da922a25042f517224525271322a42f4b31725d85c8b730c2da215510a396945ca096f24ea48254588ee9e8a494d24c5a4aea224ccbf05f84a8ae9623b82c59f21497aae26e4bc4994f28e28e2244aa2656c4bc8998a28e5f89892529ea883ba7aa4853d2f25650c3093718a4c49e9811475451133cc1))
(br 105
(k 8 17 0x12f12f15d4ecc10a11e4304850c12442765989794e6685d8cd53c24c508c12622145c8a9050ac2ae9291575a42a4215692520d28c8c14bc27aaba6e12f50cb495d1794ecaba226782a4b31722142a45c942a8810a678a11a498881097a32608a7a5225e5c86784b9823c8912fc0d2a48a4a5256c12e5b89f08f13e0de23d5f0b34bca71691262ecad8a75742dc4f8da0952ccb488f09724c7b2a42324b8379332d2538588b34f44982cd172ec2c46d028cb3142588f6152858538930f2464bf3345845852953409a2c49e97e09a214a912a0a72a4b30bf1e429c2fcbb2668c84ec59aaa1e4254bf2d294829c24c85a66a89692920ce948a48d62ecb930527)
(k 8 18 0x1572ecb312a4cc4992e126284ad023c5b1754bc5188b0fe4489115a2644bc338c10de2cc4ec7712f5a447837926292508a4860a7a8c8b48b495b1bcba854aa22324797a6188c85e92f0ee4489955ca70478a905d1fc1d4970b315222d2f07f0991524648f0854bc5448b48c0fe4589731e3d94e05b1224593316216607122cb10f606348c598b12a2328fe1524644786724c5d8ab12e5b996053a6644859cb095510e32d6927626421c59926112265990f2a88b4a320b34642ae538cb2e62cd694f45a5490a70ab126a486090a32cbb16116916951c51d2b27ab985a49932c2653b42cbf)))))
(k 1 0 0x0))))))
(br 88
(br 90
(k 1 0 0x0)
(br 99
(k 1 0 0x0)
(br 87
(k 1 0 0x0)
(br 109
(k 1 0 0x0)
(br 112
(br 105
(br 132
(k 8 15 0x5dc56a5e534b5953095aa224c544a74d42e2634aa96e4ad3b05b89b4bcbb02697eb28ae832c5bcb35545f98d2dca685b85ea562569b9335dd290aaa525342525385994d2fc51a761294ed6514d57c5d8a485253b29e17eafa9a27659919182998b88ad1332ed2f49c27cafab604bc5b97ea695f2a62b4224a70ad14ead84f83594e4bcc14cc32c32cb706d12f534bf17729a6089790e112ad8494a50cb53496860ab653a5225213e5f44a5415344a45f92b4ed5143c26e0b2aae2d93312e97a7608953c4f8a70b614e5686915717b56c949334dd2d01fcb312ea788d9372b41ecab93629c25a9b9295ec7709595729c3f90a0a52b44b422c22d5d4ec4389f29c12d05ba5ea094d574a715d2a48543ccf)
(br 150
(br 84
(k 7 14 0x112978bba2e4fd5516f05ba5e3055529c29c99a562ec26ead93f13329c9f03794e4ac4f9362562ec21c4ac1d57b45c5b814cbb1dc8908b0b721c3da662144b8a489fa565383693e6784bcb7062551584ac8c5a5265ca712f33d0f1370a4982a896521633cdd)
(br 92
(k 7 19 0x1a56317609a25c9b10e2cccf24e10a135252348a51764b8870ea8b92b0428972ec4487b1362b4bf16e16e51828cb717e878da05699e2ec9587516e28c6d05b8da9384b97e29c63067963042c679764392b16625ca513717e568a31b43a8a712630895852a1e05b17e8791712e42c0bc8710f22e42d630534ac850a70a733c4b86d0f42945909707a144295330b22243884d13624c2950f0fe5d82563694629c7515a458bd)
(br 140
(k 7 18 0x17e32c8595b1b42b4cf16629c25c0e242a52296214b095710f4fd990b764c9882dc56a5e2849f8a70c22529395356c9e85f86142c106cc84d33c6c41c45689b1b4aa87a0c84b853ab62cc678623324cc42c610fe2562ec568971062944487f33c12ed893d0c21764f48591616e998bd0648799a19e22c5183694a24c4b84f51727c1b4b309f2dc9380648509f176448a72fc0d649c9894e1b45548943cc1)
(br 148
(k 8 19 0x52a1e244214970ad90aaa8aa89e2b412e678a71222fc5691217e14e4489b15a0c8978890a42fc690b217e244196488530d23b8c612217e4489708933c25cb714a10f4fc678ac8ea25c5689224e0b65bb26458ad88b8bf244bd16609f2cc2c64486910a18d1dc3495a6785acbb2fc2ccb705296e2fc2b4cf43c6d04bc592fc14a2c94e70409a5f90a2cc388c208358c2245299e2cc4bc4b1260fe2cc8b96e49c0ee5392213e2ce9f92f2fc33c24cbf2ec175224a729e5cc2256143cc1)
(br 164
(k 8 17 0x2fc850a799e4bc830835c420c5927a0a558ca08b72166085ad632a253c42d2705fa1629c5293527a8b8b888b97e5b84d8cb3749109112f4f4ad91719e19f45c46d3528216e978b8a7a25ead89986d18267849946448528bf9711b46789996329e5545390a2e61366e92226633cbf12756c45c4cd2f4f44927c14a24c6d1061fc45c12e3693314a29829af655c5b9121c41e81648597e3745b92214a1ba448750e2148528891ba1c43905991266854cc1214bb)
(br 204
(k 6 13 0x3f8124b899e66817e3b95742c6e83687733c0921b4cf0cf42c38887a2637433c4286d13b43d5b0bf13637491225590851a442d33)
(br 220
(k 7 14 0x29c4fc32c59a1614ead90f10f2161124f4912ec2b44487733c19e2dc499061371b58b17aa88538c0a5e42ab21a4106a88418dd146878bb3164cc859753042a212f29d2722e26c8921e0ad2b22cc8933ccd062d51304504a89064ccba93d2160b74f46e89eab624e858938cf21e669310821c55909797e4282fc8925e12e678da1a449)
(br 228
(k 6 14 0x14c3f93f2824c43349990b1240da85820c3b8da67833e3699e634858a303b99e216368a3124890bf10f1064ac4921455cb895b2363355105699e30ab22a2348ae98d2ea5c4505332ca544c1)
(br 236
(k 7 19 0x59a7645ca99272ee37487aa21fc335412e22f628c878544ad8ad12e4bc890448b60c87106217e858da06d0c43d13d14e1125f856a1e2b6a88dd2441fcad90aac88792706d2fc6113b27a26e4f5172824cc8597530430459c8d841a7a4955105b856334508710834f41fccf05692f12746c891b427c678c218d284855643493312449d31)
(k 8 20 0x49c56c8508b04512f2fc8515a194518710b2c09120944f42a2448ae0ee858831ba488458bd0f41662fc8903faa2b28711510e42fc9109f97e49d0b025c772241f88533c6d0a506d4fc6e83699e18827e5f8832b6c884894e216988c204f48594110f4cc5d05d1dc504450971944f8bd3044f5b10c69824295913b13b33c8586693745c14e68d8d1a1554c1262375512241886162410656c910da33c6e8a116f0830bf10f334d099e27a48885b16ac85689b1464bc9390f1262fc5b8da3040ee4dc56c8514146c9389106d4955927a097634c109d982aaaa244885a6606688325627c42b1244a621a449))))))))))
(br 102
(k 7 18 0x9997530227a0b332d330bb2145e8a1256978133554b71229792b4ec15a8ca8213b49ca994f2624650b0b724e9b88ca2e0448a945c565352769387f19ea8850423293949554a722e26c3f89395a1492c642c36a4e4b8939769f832c6f22e2844bc2329f8b30fca712f1fd4b0911362cc5084995a0448ee5684da924cc3a92f0d2214cf09b17a2852b46c26a5380158eeb292f2243491929c508a50da678cb03b9262448b8872ed0f)
(br 96
(k 8 17 0x13f5259f25e55ca712a2cc524ab97e1763692b044922518538bf1664f84f842c5b97e12f2dc9f26e33c8512517e4644ed2724c24c93a5629219e258d22625ea662760b74ec5e8950de2cd2f20c1224ad1726e141266a493e1669394d02a49b2ec4f99e12b2152f2328d82769491725e55d751522ea4284488c88ca52ba941152988a8845cba912bc8b2a322765d5292fc5e44ed295cc262539511762a4464948a92559915114e2558d129113624928a7152c084a9ba2f50f)
(k 8 17 0x1dc10e2144fcaf9124cca494e25c4f99e10a41895a4e2ec0895553b2561763b96619e4d81644a4770a65b8a727a6583229885b8ca6589991225c49c4950f37407b32d0f1ba4fc4b92a0254a71dc4f856cab94e1ec8943ca499e0b9aaa25d272565986793602ed3f2fd290895642569faf205b9962f41125ba769486595227e5357943c26a4a53f16e8b8929ba04f97e53c8baee1269f8659baa4922a8813e4889f8a945d5125e054a822f2a6aa24bcb709b33d1b)))))
(br 102
(br 103
(k 8 18 0x630ea1b8a90b64d92b55c998850418b609716c41a8e0555474cc8b27e53899a5606e5d87f05d8548418f23284d13246c9b1123b85d91e15751c4cd2b27e50a5a0e63682243c97616c0892ec5b045936292548bb4cc5652b0751123fa5a28414a998a12324196606e13641849020d9926c1069da661669791b16c16d2b09b8b65d84d814a979372ed492ae4ec1c49b92e2ae9582ed4946c20ca71dc11625ca713320c958d20894cc854240fe09b07b25d1b55c25cbb0863b897a6628411e5d93f0311571242ae188b646c7708923299a5a56822422444c2ba8492d20c851523b94e2842146308321c20c232418ca1423888907b2b41dcab10e0ee3993325c1dcb707716e368294772ed0f)
(k 8 19 0x28e4c5570f209b1315251b0fe22424451a5a3b92705f24c428a380b622c09a2f8ad1228d94a2a4539094bc4b5172dc25e968fe02a44ca463f94e0a71fc9108b46c5185390e2628b8bb0bb14e1fc458be9384892715a9f99618205949c5d99616e848a327e4781dc0eeab83a8b61125186d2cc4bc9688926c4c88545c9990925c25a538831462c69f87f11e08ca828d8a392d23212e848ee14a20ccb11e5d82f8bb2f414e65a6613151c368a522e2dca91472850f))
(br 93
(br 132
(k 8 19 0x24629a59448c4891b4fca089688522648c26a5ea38978cb2460be9f8a392315d2909f1a228e4994325a08916643826a8e978cb4cc0a54bc8c99626c344429120fa6084895a5b84289797e25e3b84f92228c9715b1475942b444c9f4b442827ca532c294a915526a4640ca4b8ae9554fc9a8b74b4659a2878a38ba9252825ec5041d41d45b5ed2f2560b60b694a6e1322682d97b4fc344854b44bd9f0920c11363f88b0772a41fc4903b952599375241d444d3f0fe152b38295294dc1fc3705b124cb0cb1a214a32c56c571328988315a8789a88519626e8d82d93f25253465aca48c26a5f91323248c318831522244d8b35244b5250bf1471662b52d08713e264cb08525d2f4cccf12d1474d4a889792d07a948488969125694d18232cbd)
(br 96
(k 7 19 0x54a662fc33c1c4b71062665f879152368a303284897e1244185589f225490a88bf55c79152464770c7a5a8784f8b606e1cc1356d15317c1cc2fa66236938a3a2642827c5f8ee5989289189b1668d92725242c9b8b724c4789691935c5e8dd)
(br 141
(br 150
(k 8 17 0xab6246b9122b4488879522fa166a38893441b4b915b4d42a45f8bbb1235c2645991331213235d3333c33c53d1748c28ec68a314f43c5f84c8870f26244b99e35cb950408955d1721e0da3328ba822821b4b94c41b467821d4126a2fc0daa08991344b8932e41342e46d04d6243b8bd224332ada622457102b55b6340995049a8ad8974bc6d0871fc4f56333c63c9113549c4bca30b74dc56ca78adb1e19e9a93726251d0f56445c5b8d706584c89a28c54cb954435cad9520d72a2ab8935bc2fa918a951c6d0a91ae9983a85907509f2a44d1721c43d04a0bf45c4395b15b2dc6b8368369320ee3f99e188112c697e2a22244dd8133c545571462dc55cd7152428c79170b22dcad922a486342caa794917a99a5e0999535b4ac95733d4710a28c33d0f26249d19)
(k 6 16 0x10e25c9b9270a92dc35c19e26cd11ae5485f8b724c7710f13448c5b94d1ae0fe678b31720d12a422ccf5741bc67a626582dc6799625c5f9490fa1a24487915615719e6891729a5245f8715746b8b92145e919))
(k 8 22 0x8509b9a250456cad172375511295d417e2e46e89a9a24c55107917e3b8344a922cba91955c1d41dd3f24a61c988938498be37498aa21ba2186e8a922c8c9961ba5e889856d51344478410a2302c48711590c46586114a0e456c18a3211225c1c48b2e427c9585055b08f51c194990972e425d193445dc5442690e5f85c93f1444ac5f8b71065284a48c951744dd9962260991942e9a20e66599e3c81dccf133224418a510e5485c919085172a09994c4464ac833c21c996642dd812b4a889b8f22b2418a925204125c679192240fc978a0a4a19e898cb13f464bf0970972dc558438891412644599e14654d17344294564bb843a262accf22e0e64f84390628c10e4192e5c83088b15227c28d17086988da37412eb0821d5b27e0be5f84ba6e23c294cb4a42f42242c8da16e5282d99628e5fab20b6548dd2452d))))
(br 81
(k 4 9 0x1dcc112e27c8b8a71562cc3450f)
(br 84
(k 7 19 0x2263d86315726c13ead83984fa66528a72461360a725c5b0da0ca3f8554b98a095713ea39362153307546c4786149f32c46c3a9a22369584b48907329c3183b8a716e22c4c97332c29d3343ccf0a706543d2709196e29c9542408b0fe6791b07f58c4388f04599e5383fa4e25d09256598d7)
(br 147
(k 5 12 0x398a485c547424949224ac2a24a54d12918c12644a665cc4b5130774950f21635c12cb3)
(k 8 23 0x4ac3fa7e1162de07722c850a725c25c3b03e94e278458b204294eb588b0f225c5293e13e3683c82862590a25ca70824484f8a517c8309712b22c25c4594e3181fc9890a89a1e0a397d14a9d82da5a05b10a1a4a74248b0b2016c4b29c8312e5745293e9989f91e13e4ac16c95a664d88c84594e4a84f88521e0a50f24f84f91246487a5a0ee4aa360955544bd1b08b08b09315d3f0851dc4b89551c51c46c51c8d8b728299a120b621425d1b0ee9793e23604b19e4a422c914253f11b4cd2b04fa92122399310f68b89685b85b93e45d4926212a959191642dc1745387709522c1ed2d10a0f62f8c614125453894a8e09529a55ca18970975fc5b1294c45bd2b25a9d84585e498999290852ae538b1a5a4bc4315705f24d250a59314ec97822cb72629489da8e55d1303b90a64cab43cbf0a09572145c52d2326b825a2db1a55c4fc8b0fe4ccb3)))))))
(k 1 0 0x0))))))
(br 113
(br 111
(br 133
(br 97
(k 7 18 0x5b8106a59230ea1f42697e5a826420cb52fc559236440f4288b5246be96908f8af2fcac8ab2c244453d2326aaa85589514b48ca9095159156918e237451d2d12713d14759c17443a569689692a2ceaa94f16a374555230af2920af254a59232524882696a25c9897e5085786b12a37481)
(k 8 18 0x14d2dc9685b89795e21d2b2b2296b18cf029caf29628cb51d45585a97a15ea3897a723021a4a897e05796a25647cbf1a61065b929296a79220bf0c621c5ba9e2aca512d26c4bc2d54712916a265710a358c91828d2d4ac16a9689ea465785084b53925614e509470da52858d490a494288923244bf13933c5b4a395107a5d457d7d16a2fa5789cae628e9192d2f5311630a52d4292b894709a10e2bc2bca70a72441340ec358a72454957cbf0af8438af2844c97e19c4dad227e12a2fc2f4579429c8578e61a2204b50bf0af2f54714a0a396e2d4a10a11e4468604a12fc590671391a25a8cf26d2d05ea629185b94737527))
(br 145
(k 8 16 0x6188b06b4241d8a514b12c5e8af18702395e29c5f85489530c5290922c2ca2953d0c32a2ac8b6a6217e84af609625a57c949861165fa96a383593d5ac30cab0af0af57c5f825caf8ea618bb8c626420c15e5fa8252c96a121865e82549e92f2bcab5544b453ca39412bc12e2dc9514b2fcc89864f4978528af1424442fd2d29e17e1223595752c5b52f4c451cab92d0992fc5846895547c2c24c5752bd094ac2fc4a45f94a0548ea579272621445e8ab132978a392702b9229787712752c264730992fc6b09394a04898318d4f0812dca3831a4e29e5e8ab1325792a15625a3a89917e1dc4291f16552d090951ba28e4f48330cbb)
(k 8 19 0x9b0f2969272b61463d96a25e21ca58a113e6884a94e2662ae49cbc8a7111554b1a5e5982e225a5794652cb52ca9583389f256594488b32a412f445391335c4aa825aa5aa22a44b4a12ea2222697129a2bc0fa5084b94ab2888a5e958b28aaa5a4e53f09592d52cab93f4641652845a8a511a2552b1129396e12b0754b49514b49cac98625a24c2fc5d92b14b2dc3d9530a594296a8e0d8a5a574c392b51c8cb06256244ab2ee33c15e3452d0fa5cc4889b0af2d4528c0a9252d4f1631522d452c9712b16a9385aab2142654aca7a2442bc9f82d86b0832d42447f52cb992d2fc094a4e4fca8a9625d533065ac2852d2ee558b08bb16d2844fcb1aaa4cc08751d632d6418b09552a25ad2b464c30939864b4498d11392565b84a830d6b252a592d2fc2ed7719e2c2545474251f)))
(br 105
(br 147
(br 100
(k 8 18 0x12a28c9f8a4a7a1564f45191114a2f84b46d2aea782445d0d228c182245171bc9d89315648c0ea51a16038956488379822a44992a1f4244574b28613049c860a2a1825a94a12d2768b9234241311b44d92b17557c2ae9c94360c5a51527a2be998449464ec4b51945c4790e102246ab85a8911153054926246c88a2653810e13c2cd2f46c8594e11e9985094f12f5242449c94e8983695704394e488e608927a4382f9224551718d05f27a9695d0f213460915114244272488d20ab45c770874444e513087122398de113224b507911144c5a8fa12663496915424b7)
(br 93
(k 8 18 0x4d94a52c4789525c25cb31522ac2d87716a4bc12a9f89991109890e0bc16ca501fa5a2ea2e48d2f11e10e23622a4b52f294918b51bc444609560de25e8ba26538968608b5156294850164c10e2224164a51132a48529c1224248507e5a44253314a4a83b82a52f29c1dc8f55c2665481b485266538549122d42d54d087254384771341024a84793d25e254a90e1102a484a8ee2d45b09694a29c89a225b81823683844a8890f28b8b60a745d11294444b30870912547708b94e48ca68b30914ecb52fc2dc898950ab21c2a45591222c8b8c516626cbd02dc47a66849150da0ea4eca684a90e1bc810408de494204b89115a4ab861272628bd11b24610e538999562dc44d090a65480ee43a3623c48cb7156272898dd244af)
(br 156
(br 51
(k 8 20 0xa985e96a4ccaf0f622c5189b10b46c54c9312e1425588da7629e8b8858af22622e9999e042966244af0752d46088d97a1ec2449312516a29c2bd2f1364785395629e4b8a797554c4bc29c6f45c09116a5791117a8592b2fc2bc348bd34224cac85a9332844cd111673025251322e67ad203ea2eb990915e17342d530aba168993308715e44429c910a127a4a5732a25589ea562e68d96e0a928c2165f85d4b745c6092222e29c2a52516c4948baae0812bc9a91b2d42bc9b13b4252d0b3a7656cdd)
(br 44
(k 8 16 0x14e17a57846cb719e4488998a4a415e5e85796a1dc4986793b23c5585a94e0a72d44a8771228b88498a2e60f62bc49a36226459292564f4bf16e2d889850844d17224488678c21265796a2f444cc111731429c8992b2fc45d2927ab18488a111b2fc55814e5ba5e8985799e12253cbd0a13142dcc112b1169982fd2b0bf46c458ab1892542dcc112b156214bd13b28c4d8c545c870284a72dc578950fa53c5e831a3a95e04790257893184284a52525a84a4b51a40bf0bf57ca525a5c4b52242844945391712d2dc332e6112112898610d6494b50b5204910b50a12bc284c896e122b89610a217e2d4c08c215e2dc489020fa21ccf2223c85cc51a7a55c628b53050b)
(k 8 18 0x25a859570bf1534b49da2e22289812653aa22a24b84a94a14e948ab31a2a43088904529a16c5382248746c5fc2244342c27a44c5a4a714aa484a8a893d25243a5a2365e8de0662625385e12a3e8a112f13f42c9691e5b89289317a5781e52f08944cb51730a692f2762d829430a2e43a362363d8a89532769593d25214e24c8b0770b50b429c5092a14e458bd0953725744342cbf2446d4104a48538b516650b42091204204bf18ac884084dae6b097104109117ec08b30c23145e82d58d0cf2142189b0433023e8ae897a26d08dd2842f4598cf0912d462ae21bab0ab22122164896124c166548910a72fc22e61d8d2f45a4c544475)))
(br 149
(k 8 19 0xaf29a678af90e067b1e578b518231a5e94b2ae19e538bf44c266678bf5dc4b4930cf14f14b5dd1314f2eeac92d0a594d2624d51b0b292289abe5b889a2229a9d95302bd5f16a5385393165496896a4a24a3149729e27629ac392525a25a5a97e29e25a9299e25a4f4b742c4c4a689d8b09511434c4a5063534544792fc0f25f92529a4eca30950a316e5f82f94a17e2be6094e13c57c6f4f427aa88ababeb784a8bf25aa780bf55d694f51310933d17)
(k 8 18 0x872768b894a1614a24d5129a12f12e0934f55d29c4f49497d2225f98225a5782368b97e8488995624a22e42d291734f40b25388f0fa54d0907d5440fa508a71dc5449e88f18c0c6968a129a1b4890630ee224969170892868d8a695129c952dc142494b71254b45797a17e07629c4b531296858578d65a82bc1f4b52f4459170ee15653822e37946494a795d12d21c12a1dc459025383e95e0ce5089692606f0ce28457a162768b96a5f84ecbf0bf45d091520a74f43b853a2e444102444a754429d29126608284bf12626c1bc4a94e2bc548ab25d63)))))
(br 139
(br 132
(br 137
(k 7 16 0x6099ea485a8b715230464a9a999412be48c3b94f2524ac1dc3f89f09d94e27c5297e31448d4910a2be5fc9594127253c1dcbf2dd5706f14d2624f8bb2de57417c37a9213e9c8a0a522ba204bf2464ac4cca495d2de4c4b99234eccb)
(br 95
(k 7 15 0x11615525a528314a54e4c7a762722c6989290b5a9250c8d92248c2d69c88d92e48d3b0aaaf20e65a8a314359427929164691390694ed2b055d394b4a19231394ec4ed2b1342d44ac1fd2d16cbb08127c27c29c970a30732545d8552243085d89f11b0da4a95d14625c910a313e3c84b91a12a10e4088d16625c244a330428cc51dc0da21c9f0910910911849513b14c4a4544615c44e4690dd0fa9894a09555c4b94e102518518912d4cb)
(k 8 18 0x4e5312524b44b49b2c64ec57d8f03ea7629ca994316ebf89d87b1164f812e418aa94e608911562cc164b70b72a46484398a27c14e2d821ca721421c770a71a4488c505f2a429c9b1462ac3244089106f304428c50871225d92e2e22441c848a52134215510850bb6045190210e244771392522444109490e6096e1764b4754852ae28c1576dc5190a598c50852dc9f2557509f09c8b71bc628bb06f32425a5a455957146314bc8b7254438c927c17ca916aba99614a3145185d8c10d22143b8a32f64a813c950428fe29446c95957146256af90e06f2154f3046594e0a71a42049b33c2544395213b2d66796a18d32412c3092a55c6785498a214176438f2152518b527c1124a84388513916c4cd6b4b4215570850f634825c8714a1f46b0851e41fc4f8731dc12c29487152658a32dd67)))
(br 138
(k 7 15 0x27cc912f21d3b13b28c13e5ac29c874ecaf86f2fab185253b33c0f29da9e4d8246ca8e126d3d16e2fc2d609f4b4873062d49f850cb3a825c49c9530a753d2f0e128c46c9582e8874b49724610625627e968b227c1f8cb14225ebb84fa465fa762dca5)
(br 141
(k 8 17 0x5f85fa5a4e4164bf8648910f22d4314c14bc2ecb7b3e5440c25f946c68598a7053a5e9690a2aa4444e421c4f2922c89790a0b22145a93eb385384fa7259ca8aee1650b46297725c1224445493e2aa53ccb9734bc2d4608fa28c228b684098233c304a5196324918b529c28c9726c27c10e3face2729786e4892fc13e438439922ec5a85a9512563069c97e14a2845187f1ac21c378b510aba8224b51760b5225394bc91097a7214e518cf26d31095a5a16e5d8a908717e2f4388b327ce1)
(br 153
(br 137
(k 8 15 0x9e1bcb50b532c21c85081262648988b52a42d55f05aa5e5584fc3f09127e2f82fabe10e2ac518fe6094e1692a42a4a107e5741d4324a90912ec468a512a18d324508a91e4cb05d8a54e4af8832144c44aca12d410e444a92be2ba5298a0bf96f4e44aae657cbd27c284294349524c43e810ca917a18242931244122948892d421c6093129215d2a49116a3258102ec894bc4f8b5a9a4a455d3d34a9c96e17b16320c7d1394ec3a82594e10a5585593e139304204a70da4d84f9524accf)
(k 8 17 0x2720c12d6444b296129a5241225394d2e628c438dd0b55255d03156750459d554e4122968c14f49b05552d59c8c949032d4127cd6a723042aa969412322046089518d272304870a12d4a707f0953049c84f25c29caa95d15d27d3d2942ec48aa215104f94e489190a74b42446788a25a4e4550975cc5a9365fd754ec58c54c5949eaae6242a66593f2c6374a4ad69682952b54409b2144f49157ca48cf1ba9c832c428a30aa4d8610da10e4f43793f2be0a721c7f0d648aea2d531))
(k 8 16 0x9f0952fc214b71662d42544e49e8a8b1a16a1648109f5cc20c4f47125c28c658a725e2cc850912ce6ea760b21226e98310a2762249495159c214a30de53d632942d633e33d2f09f12a488aaaf625e1fc6590e06e5182796a5453b24612f4ecb3a9e1229e93605b8de3665e8ab0dd156509221b4598428dd2a43246b09e8fe14e5193617632c32429ccb14627d3d0a30874f48589f24627a9586d2dc1fcb32942c65c43f922284bf0529512fcb54c44bc4ecc10a71769e8cf12f0a9a5e5ec8327a5b8978d613e518a112f1465e85485d2cc25c2949117a2843046d2fce1)))))
(br 151
(br 138
(k 8 15 0x14e2d4504528b684f9672824385a94e2ce9189c96e16685a9e2169582d52b58caf0a710e58c9b09c8a796716727d1b2bc2d4b70af4ac2d5235642d23045742249f504b7102133324b192b0b727c5e9425cc9d826c8716e4ec9585b97a678b982dc5a87318a3245f88b6049182d4cf5cca11363384fc5d92b29c4f8468bd14a1025a89594e141134a90bd1332a4c68e22b22957108d8cb0672ad390ab0ce4f92b0cf2d4a159c1964f8bb0da2f432ca9063204b72bd13)
(br 141
(k 8 18 0x28c0614ec8729417e55c870a95dc5a96744c27c14d32e21c912ae1b4bf0633051308984d2d5310594b45494e0fa4d8a795d2f229e2ee2fa2042faa7aee4453926a999310911bc282134791f4871310da5a8504b896a21c62aae02759c21d4f4b453cac9a30a107524539051942244b51132f25485a9394c4a72bc19ce109c899a2260454a26226ac85aa9e0a916a89869126215a125a216155304324224874e51325a10e4889cab218270b1a19e304448448a2294438ab9c24b5790294892d42d5394c4b7)
(k 8 22 0xb513632e2c60ce59d571163253906329c05d8c25793e60419cab2a4bb85744296a27c5a427c5e96a2bcbb04f09f534888810893249ea725b85a85593b2bcbb89b16e6782721ac7d0912d4b70ab0c65388b13660a260518a71364ec83129244c138414ea78c9182918b782fcb555ca58cb14a16a5b89b0b51522cc5286f17e858cf14e14b29eab96718d2f24ccbf9970244c0a7e538539665cc92a164f53b14f2dcaf0a3166244244bf14f1525d89b14e33c2dc5987127ce14b41c2ab8b30e167c3856719227cb79630a52fc9d85ba1622c4d8cf14e2165785d95b0898bb2a4578899222ccb719e15eb193b4cc2b64ec31814cab27c59ccf44c4590b2569c89d9824c487)))
(br 103
(k 8 17 0x16a2a45ba5a4642bc1fc9d969564989832ce2fc9ea9e2ce1394ec98a9e858aca56152304e109496305a8b746c2d5354e4aa92553cad9311394ac2ee0fa5393b18f46d4f09ca9e4acb712b27659c94911282ca82dc3aa9e4ad5f26299a262725547092b15542c8d89f0a0a364b4af262ab842c58c831c22fc2bd2b4b43045ba2615e07d4ad131368a8a085490b4b53911327c56428c2dc29d7744d390a70e22bc9f1130c129c4b93615e9589ca623851b4fc0c510e2dd131575642a4b309da265a8349673054f04fa3644cbf13128d09)
(k 8 18 0x15712e2fc5b82dd4948ca894d28284899a724d4859110b50b50a51225f85f90e17e17ea092a2a42d4bd1669d8a58674cc1574ecbf25c27cb705e8a13025455516e91a5a05eaf24257109a27c2fd6518a48ca8a6209f4ed1915705e96e5a8c544c24614c479532ae0bb29426a2b83a9261ec5d89f46cb18a8a569d89da6238427c29d1b24642d132fc2d45f89125629c1252fc48ca72ae9d8ab27a52842d632aa4ac5d9c205aaea8592325614642d572bd2d09f12b46c5d8c90bf4e45785fa5a5b82d5554cd3f)))))
(br 132
(br 93
(br 139
(k 8 22 0x418618608c9634971464a8ab0aa13325c64891956234912fa14f48d690254b723e4888d0aa53c29c5bcb726c2de53c6896e3c86194f1364784a93e9684f8e62d46e85d46e92a32ca78c3a7e27d83025a91941096294b71224a8770de04d0eeba93e2ac26c6e92d25c6b020c20c9996e24e4b89f4b5751ba43815147c544b494f25d2310eba88f96a3759f0c911f544a689da9221c5185ec5eccb0a1a6662992594a4a82246b4893829d2728c4a8ba95214e9996b08d5ec2543c88a9922a653c8713320cb74b425c204a52d46eace14a1314b49595529a2d95128628614329448a9214a46891a4e2929685a8955b4504c5023922314871dc2d41dc7f27e167524a50bda826289147c324154a532cbf06596a2464fc98939282534b714f18615c9d86f11f18a4799218a53c8711f19248c9f0b710a558938c52fd13)
(br 143
(k 8 18 0x488b50a916a276a58122b69362a44ab620fe558c51dc2da17c4c96a33844c8d0972864aa6626630c25d771563748727c93869c3b956276439672ee51c06f2344f8ce1dc5584a92e32d231ba578314a89551ba4b4378648e191a2a54727c5589b2a649ca31530fe0911235ec6eaea2ea48d6f12367c9f91b25450c4aca09231554fc939221222491b0a4a5a5046e8a7a463f94d5642724b5672469985596a28e4a4a98dd12d1ba505590872aca312d16b10e12d531610635acc90c951c1acb88438a32ca6489553420c5aa523740d63f89548c67c2aa5fcc58fe2bc282438a336e258a08912955329e5acab52c51c5a8ab12930c504aeaa627e51c998a9a82a5894a468996e1324a4a6828c4887f25cbd891a860ce27cbd8915dd3b15607f1662bc6292b0318c259c258b69d8ab0ee27c870648dd14a50c5a8a30f69d8ab49c1224682454b1ba938bd927099314a351cbf)
(k 7 16 0x16a9188d93e4b4708cb4fc5dcab07f53c2d97e2140a71565f92b0bc97e248914fc9991b2bc438b7089a462fea585b8a310e14e296899562261e4b52141ec5597e3240a71dca588548d3b1ba17551c9d831a539695d45a84a5752ce5b85d4b71acac84897e918ac983296929394b406b2ac9d93352c0b64cc6889111e2b28d87f1e41e4488318a72349506b1611e4ab16102dac24fd6944c46c5597e918dd2bd27)))
(br 96
(br 139
(k 8 20 0x16e0c25384b8959492dc9c94d2821921275d4548b72d655c9727e13646a5a12e324b317560c9516a2ac12725c25c834b4a088d02196a5b8ab30622a6494619224626612e539272920c9152af87f061234a34b57508d0911864b85391512e46cc9096a3e11a3f8b728d671741466489496a2929192744c11a9684196a6785245acb72869f92b2762aa4ec9192b46c2dc50c28cb707f1cd3f12e22c1352b2762768daae13957ca18c62ae2769f84d09525c4ed1b2341062822c94a23e918a48d2628594912461929692b2722926292949cbf)
(br 103
(k 6 11 0x5583f96a49c53c1794fc8a9061631f4408994e4b513b4ac93a2611a4ec2ac9da2623e9384989946c46c9c89715f49d2b2fc2fc87)
(br 143
(k 8 16 0x549460fe28cc92ea0a99292ad4b2ce1352d09b1744a44ad151463148d052c7f13946cc91464a89f95519246c39a26067226688a38b20ce1fc4d2d4255231572e24ac27248d4b22651cb3a822f657c95851851a2a44d4b04d5b44ad272d42dc52cab2be13c2e8a911a276234952ce16a5186890eaa89482ad4b2445d52b0ab14721c4d8a320c9c89496a9695e24655c48cab16a12b2542a649c6716a28c21c2699211b2564a8d12454b0a31711924a4950c921d672dc9713b03e95615e4683d92eaf848ada064a969da4e0bc8c22769491a11a21d5f09311c2354351c4ac20c7f1929184385ed3928ea08529560de51c4ac9352c4ad233142341f92929a11328c950c949c1fc871292d428cb3059127244ab127127254972dcbf)
(k 8 23 0xab28c5547092904d5242364d4a391524e9f8b30c524e455672524ad3b0914b4318958de2765549688da562dc931565f85baea29e12752415551d1b16e2369392618cbf15623d4b15f0933248709593949caf09f97e18a9d8c31921922525f8af2dca084985fa4e24ea5955282a384c92715e24e30d472d43242ae5f8ab2769f94e8982bd290972446496700e10bc5b8975540bc6702f2457902f1292bc4c8a716a384938b751c0dc5a87f06405e384910ce2ad8f4fc18c1ed3b09724c0da57ca749c25cb715664809233a8e4d4b32fc2bc5b8a39272fc4187f256898338bf1ad23))))
(br 87
(br 143
(br 104
(k 6 10 0x1270a32dc554a50a30f25ec0d6a58a32dc938bc94d2728996a0874b42ac358a995aa58b525c5345a88737425cc5)
(br 72
(k 7 15 0x20d5118644cbf92515327649c5055f15148cab1510a932cdd0872344e52d08d0951baa897e2a211a374a092d252208592f2d08618558a5aaa3f8711362dc26c5f92e2a6159254ab4b42945691a0fe4acdd5c42e22d94d2525e4524bcaa25a816e2d85b88a5a8dd11330c2dc711230ce92e6185586b20c6e92a28c4b42354b2763748715d12a1ac4b4871461364b9960b68d83743ea4e2363f8952fd91)
(k 8 17 0x3c8314290da2343e87f132d495150425c2347924e18a49cab04395653446952b08a8af206d50434a5e56116691867a5a2463486054b3745f85582fc8724627221c4b956a08678b70ea31445095132c88b089397e598418b315a282438a098ac08f22822fc266a092a2b4968dd5c416e8a8752d42aea0830a4625620cbf1ba0fa5a8a58bf0bf1845f5612924c8ad54441029694a5611aa387f1756e49989593369452492afa9192d0a914717b55d232562261e4ab236535410cb15652d71046a464c8a592b374710c316e0f232c5b84ad1524e569510fa5a83f94616e4a8870164c31fc4ad2328e0ad57d272fc2545f92e2725fc95a5a0cb2d44b88d08d2fc5b85a8ab95a27632c4da462f25b8498a596ea68c60a32d44b99e2764b48760481)))
(k 8 17 0x23628e1460ee51c4146c98929256a08d125a5a88712e27627e958549224cc2a56115548c6889caa2282a494d087146988518a50e23145484890e929ba2825584c86182ac2f1320fe318a888a24a9aa464e424c14e4c9868d89198a9f8628a69291329fa8e5f82395f12b29629630d472fc46851c9354c4acb719e2ae30c21c5aa762dc454314bf1652d217e5a89730c6787557d1b1bd10a1acab03457f12a3c89aa26544988ad99b0b7186244951312aea5848ab2a38318339665f8ab48c21c5aa721512444d94b07558463d2b30228e28d310b5344564a897f0f24947137416e4886124a2629584895a12a9c981131204689714b527))
(br 90
(br 137
(k 8 17 0x8d8a394608149c674732522ac324534c3a964fcd12821410aa95f534631562f24892947c4fcd11fc2be1a4559291928f84e515344a32dc256a58c94c457c4e4659292562828d96e1124ec94a8e2829a8af9810812dc91a4e30e147225270fe27cb19394c4bf08d15f49c558918bf55c2925f96e2149d8cb29c1fc9989f8bf0bf57c9987254d2dc8914d2be50439141149225a113f13355c478a31d42fc9991f4a455c6483b8ada92afa4e8b826a44aaa26645c7f22a684939312360f24e424ca493b0a94c49491f11f4cc730548fe61a82344cf)
(br 95
(k 8 16 0x25ca39232561b4670a59231ba339320672648f85e04d4ac3d07927c0fa418cb2920fa2f8a509c8ad14e3f8a587d07f5645284e44820820a3e29453045c7f30c99504060c692a28da924ec4982dd474b44ed4b11748c890514a4bca6212623c2648b8a71fc2463f8cb14a29d5f07f127264238a71dc1ec1fc9922c1124992e24645c29a8a8ee4688b82ca9a0b29496e16e4f92227e4ec47d8105b23e46c2b4a38a50c62c64692b15f20c9a8c09312dc6908d5040b62c81a51723e568fe4482455f29606715a348938a62566796e24e2a88b844a3e32d870568722c60d2a69124688d893a924e448c832fe236958cb4d423e48d3f12349c22d4b18c2be5044994b2b49191f09932c246568ca1172b4911fd5111b13b49c47c9313b24e9692307e0911fc4f88fa561f47745481)
(k 8 18 0x4941664f87715f0a8a360e644857c3f07f144318d6a59291565b852cb74fc1264f92e0f227a3e0632461492568a8910792254b1153242b54d0791595244f2525b8a492e93815a27d4146c9399e29c8b8495611274c48a92909716e2b4aa8a75441fd4107f0af8fe5384496e25a2f8224b760c19253a7e8b85b8aa8658b72ceaf93b0a393917525d5f27e96a2e6888b8892524ac14e8b8de2ac8f03aa2e4549f842a362345b92927c5544fd3924a2829a9332624549485ba5a2a29392b1810112988d2938b71529689993b065215510831541445f15b504534cb0b71f51714713b1272da4eca88d21f465a2e6899e0fa073236d9832c7f62c9d8c18be16e4da821360e6929a202252827c7f13327ece951192b083f83f8de3258704b8e61125b8dd2041f41f4b724e17cb882f8a550417c529a20a911a6787f0de12e4f8b71cc530659a25580fe2dd5522a2b48112516e688678d112e4a52d1921d46947ca3)))
(br 103
(k 5 8 0x1ba21c19c21d2d49c8d9331311ba2dc8d94614655913)
(br 139
(k 7 15 0x1964b45b86052d0c94c4b294d2c2b3898a2654403fa3e4b4c9196518950ab8bea662dcc959d410a52ac4b42dc910890c528c89a62584a8aea2f24e44b5810b714e25d4111f282b0951554254dd096a6644ca18898cb55c254790a760c5988b0c887125a184951024c5752364fd23)
(k 8 20 0x2344794102d91a4ad231290ce23e9684a49fa5aab82f9264b80ce0a438a3e4a95637412d21c9508d14c3f8ab12253424cad2241468f854c9713928d4b11f24cbd81b8290feab89591f53c2462ad1f2561e53f153146a39132364196e0e64fc6189712748c234ad14646c8994e16e25c338a30518ce2b51f0b729c3a96606128c4d80e42682664389145404a518ab5954147cb709fa3e22c5192b026a3e4b851a76b089194e46c89848ca58b094d2dcacaca6842dd1515f16e5cd390934d496a4e0afa2646d654c4c90c30792dc4583fa2646c3246e94629c9f02a64b9332551f09505fd1f1fc559950ee5ba9622c2ce4f94612a28d1b0ab44c254a732c2966e8519564fc8d864a262969892315949cc5)))))))
(br 138
(br 112
(k 1 0 0x0)
(br 96
(br 147
(k 8 21 0x4ec77244509292c227a4ed7126a0a15c45349e861a6a4ec2687713d55d4923e6489a93f29a122a8a5623e99855c5f88f22647c2acb724422648afe1295c4a696a09325e5a8c315636c43ac62ee54cb095126a9583449293354cc193b23636c978c32ec14429ab89993222e2d196e1dc54d1f14d6f49d992a58958a4a166445251712b4ec2c8a4b020be9a98910b0a345c5a82e96e64829d4913d45cbb25e0bfa164ed5d2ca5ccb396d23649442c5791b56c9588d89daba47c9291755c22e2bd3b54ca884f429ca311e1225fa2e33c3250b11b23e5d84896a30d495c41492dc3449309b2ec9126a22e528b8ada94a5a30e54c648a997630c54c64a668c81dc2449b17f31444c8f14e2fc266bf8a72ccbb16a22e29c8992f1954f49a91932523)
(br 137
(k 7 15 0x9c89a89a95f2fc4ed2b16e9f9230af14a1814e44e4934d448821cbf1410db55d63256af8578c6a7e9189f95f12b2e22bc428bb272ab8aba462364acbd31e5ba5e0b74fc5d897a364cc4bd4f3242dc9d8af52c2c2534bda8208d0ee55830c8da825b828cb72fd710bf2aeb182dca326630c479921331925b83b92f2fc619761061dc3399e0c32ec2bcb748d1f)
(k 8 18 0x2da97813942d574bd4b163296af9410ab12f4ac2b97f14e918438439422d4499232a242c4ba3612d5b4af8a992b16a5351f11f5c425643a7242cb712b27258c85a7e23e4ac8599e05049c9920ee8d84c97658c42d2f11b21c594a8a5607b07b46c9724a48c978ab03fa364397747cbf29426c0a74b4518ab2948fa7a14a2ac50cc921c46d2f13f5cc09125ca523c2eca892d0b246c58d431925f82fc8f93327e23cbb2fe29264a468b820d3933c4bc24429c5dac62fd8f12f4ac11958d0b0bf4ac5d8cf4fc4fd350a316a282d985d1024d459c2d52b1768ca3e36c2ec4ad1f48caf4ec2bc2ed4f0a6a7699848cb752c6796d23623eb18db0914fcc3)))
(br 90
(br 137
(k 8 17 0xb7085a46534b197f2720b0a6a3b85f94e2dc4d45ba72a0861c9a8eea5a7e32429c204ae94d2365b8a908da6a6786d957056b0229d4110a2825e885a76af8afae615e6045b9571264ec6717f28254ca789f8bb4d523192978b189f2461231235b4af93e3b98717e09f93e3b91b5dc1dccf18d14127e4d4bb13f13f52cabafe15a3255f09f976918a695e192296a6a725ba3e02b25f922b1abe4fc999352462be2465b8a712629e0b648d8d29a58c4d4d11b62dcaf1491a30d65788f17ea591f2b448c8d8a717e5d854d6116117ea68a726a9585b9590b7604c90bd33d27)
(br 109
(k 1 0 0x0)
(br 97
(k 6 14 0x16e1351f13e20c6597721621658c8f865848a3607f46d3f09142c46d2b13f23e52d772464b88584c8ad1fc91a2e12e2b23f96e11b1232b43b08f09dabe52c5e8af0fa4880ec912244c9614941844d49cbf)
(br 147
(k 8 17 0x17106f324a5973244568b3056a962943e82d8be2ec5084d1923c8b886892f3245083c95a0c94b48c8bd2c22b4a726c2b4a88d625c6784fd2f24609b494ad92f52c159122a485f1e456d2f159097a9648a4a29cad0a590b1e52b2bc0344ad46cb1a5a2ac3450b2bc3449b0345252bd4b0a5324a302c84b20429c3587b09694e4982d92d17c224194498b75242dc41132928bd244296488fa246b0829c2947b0a729ab892b2441484d1325081fd6325614a5d9231cc4bc5242452542c8f9232bc216c092f18148c24c57c5b2462dc910a2584194a12b4bf)
(k 8 16 0x11946c28d1f16323e48c5451b11b55c2465fa962ae51a7e09f4fc8d85fa962ac5390b25c282544a308fa864b4b993f2da42cbf2468b84e48f85294655c17e8fa369d8b994f0a5a16b694110b46446d5f1194ac9a88594d2dc4645b8570ee8fa5e1412fc2ae97a5625e2dc8fafe9182dca093b4bccf2bc1dc2cea795e48c5b8a68a78b72bd4b14614e192519512468b93628247c1025f92e48c4d9570bf2448589d87908ca165f82568fa9e9195e0f25b83c91f29e6783f83ba3e50c858cf027d1946c24446ca15b49a89d96312d322ab97716e858a095748caf4bd59)))))
(br 147
(k 7 17 0x1a29295663c8d85f99260cbb8db1864bd4b0d145c14a27a05d29d2f244518a49028b8468529222ac5697e14f4bcaf05193d17e8b8c3286a8820829c9716e488bd15e6886192547d2d09996e2fc538d130617e97a320912dc688c310223e649831b629c97a260991e42dc59a9e4640995843a95e2949d8bd12f6053309e9192bcd11861291746d94e0910d15846d8a5634344488d629c61956276648a797e077294a89811a20f24889b45d23)
(k 8 21 0x4941bcaf09d95e2ad8d27258c5852b2a617e2e621d1919208d07516d26455a46578bd53d2f12318a1972465b82bc5e8852dc649562ee48d6d0cb2765f8295412469aa5e52d1318624a4642f24c98d5045589993e099232438ab09748cab8b70b71bcc092f09da46bb854d4f14f25a464715b44d45453b58c0dea591b2762a4abab257831a9195e4d81924fa766884b8af0d61dc48d7704888352cb730c156a08af27613b59c4895716e4f82647f09955c30c4c93e244bda4613e4bc9197e89a3e2f610e27c27d2d25e08d2a22a52d29c54416c5c4413145ed431925f897856a5a558c31413025444d8ba98691a765a517)))))
(br 103
(k 5 10 0xfa2720c34e5412be1bc0c54e5132fc26d2d1648c8e1)
(br 96
(br 95
(k 8 22 0xb392e1dc1062b8a095f1ed3f09912e4982323156725c3f0c948c24d2f1b60e64bcb38a72ae25c87009c8759c06153c8708755d2f0ee11a4ac5d87725c2ce9d94e04b9262ec4ca769f95e0bb1651713915e4b4a494d12211718157c6f23212aa5aa212a8f8309512162684b4a495d232a891f24a4e44b4250721762688c8c22a245c1c97125e28442c4d0bb185a1061324464592944b429c5295d1644895114714725a648de1929191906b2ba12292a962a23e8ae8db09d9224950b2bd650929172ec47d393143253549c15c21d1f03f98a97843a6a25e2649d88724c538db11f14d2d43e96e0c23152744c1641dcbb0a3244e1)
(k 8 21 0x324a30b51060fe123232b2891aa29383252721ca393f59c0ba93a5e538db29647c59c4ed4730616a1394ec628b511931eb18308ee48c8313951c2969d92d2ec958919229782454b05088d14e49491272969190d14ac244b51194bd270b50b549c4ed1928c6d95e05ed272552d07f4649193f11f60c594cf9692721924394e0a74b40a7244971923f8a145c6d8b530c08d51caf18649c6287b1b621d131c20ee3245992b29659c63c3251329a2441c8898898c6bc88998a21d2f17129a2f42cd1f51c29a5e464a26594a88a34fc8b825845d67444899470955a46d87727e6186892322e4942ce9692e1a28c93914232459c518959471764948b8974b428d191b6b285396a315270a49412ba534214c54bc2cd27384b7))
(br 139
(k 7 18 0x2fc26c4cc5f8a913663d3125e969770a52626485b52f1511361369897760d410a502d56f4b53117eb1859ccf8b54ec2955525ea796909f15229498a4612212a12e4383d85a89a5f8b70752a22dea38de26c59d4f15b4bd2d49c16704d4bca504393e5e8ad0792fd2d12f2a4e112d02792e27c54941254134c927e2d4c3)
(k 8 18 0x2453b13e02896e21c629551412342d4c944c2f2324529232dc9123231a9d85e53117a5492d0a495b224598ad0c21d45e4a93852f0b488c8c68f22445b4a926a969394bc464b72a225caf08d06d0e115297814e268da3f83d08915a26c5506d1852d08d2144946894f1e411a3792312329c4b4c924414a37a7209195d5444b4a9232469392bc4ec9c8578870631e42bd690de0c32bc438da28c0fc7f16e968db25c10a5b88997a16e9692327625c6d8c32d44b45bca38a398324a9c90e24a9d8969512d42d5231b65fa4e0b512230c3793e2968989c93b50451c8701e51314a9c89c9862442dcb532496859ca3a5a2d44d92e296938469191865dc9d95e0c521c0c23ca762d44d51311949c2d56b2fd1f))))))))
(br 111
(br 133
(br 112
(br 93
(k 8 16 0xb233c1dc652a43889792b2ae44833d2d2564c4991111694b44ac88a625354702d8ea1c429420c752244285285f07a408ab081264a706d1025445491a08d29455d2324426c3b91e04f4b444d110ba1b449c5594601fa524289589a53c4490e2a212b24e408a725e968b6252444988bca925497229211322c469510ce4497a2d20de2e4678418b92ac4c4814b42e55505b54420d3d0b9234a68549222f451ca193d26226251951264d10439724b421451d112ac498a48a38a3a464bd2d05724c9908525a528a70911dcbf)
(k 8 18 0xa329c558538ab8a314e448abb0a1122994f12e4197308728e48c2a4ab12622c4b88903b9061061068989510e4483d8954ac14d1ed2b28c1944492e5380a31ed2b29c4b8ab2e4bd12b01ec8912e4186b28c3f8539564d812f4aca72e43389334c2ac1314b48889691129a5590616493972688524a886112a5192208b0d21242c895952554a70f266851d111554f4b8898ac60be5b453a5a08b14a2a655a8e11251ca719c48c3a89609525e2853d13249c24e51c4da9a2264bd3f524285512440ee53a5227e1420ee2256703aa622254717c5283a92a2622f4b1895116538b184c9469382f4358b249cb94acbf15712f4b4cf))
(br 104
(br 152
(k 8 16 0x5d82fc830bf2ac2e420c9b14253a222c62229ca2624e284910898ea256578b90991421f4a5a7217d14e194bf1424885f85f89129c0f65395e21c2fd671132848357c06722444cbb2a25a822c9910e2be264850a32f436841881151214b52e42044f485126398498af9471ec5a88119e10e368a92bc20c1122a8b38831bc5c4c5264319511950d25445d9712d46793628e2a4a884f5475a4654be89eae257c579514e4a109b09b2a4112418992e42a4af2ad2d0bd1420a720c889720bf2865c9761223e8a782eca384cab2ce8a39565f853b0e28e1ad5b13d28c2fc2fc8367c1222eca728651d2f2bc33e2229795e27a5ca5630e116af96f2ee2dc4997f0b549c24e5f8832865bcbb44d23043a8e4acdd)
(br 136
(k 7 19 0x12d56c2a4a7564918bb029d2d56d392e48f93325616a284648b92aa5cc4d9572964e448c5ca3e27e958dd53c27e648b194b2b62b6968538648c632a3a8bb48c30691b029e85ca6625a2ed5905c52f25647d5b4e44fc2b244a5e574a794b25648d690a3246678dd44c25a2e491a7e53c9994b0550aca5a554558c90fa26c56cb94e421d4726652c919120891721cc4d91a075224c911348c628da33c6ea4e19e2d24b47b09b37535)
(k 8 18 0x25a48c9e95f27e25aa38ac94320caa9724cc8a809158d352862eca3a464fd4f22e0a348c968bf4ad51051c8315b28ca98adae62fd2d2ae50c4bc15e5a88f97e1fd5504acaf63cb988728eafa9e09691255cc6ab24cca68bd52d3909f8ac8ab9121025653f4b45f8448654894b415e204c94fc4b49797e52d6908b27ea685ca2a2fa2dccf4e46e9230bf57d130968b4a7a0be8f8ac98a57c288b195f12f2b22d55527e0aa11617d5919536a9f8ea9729691230255c62a9a16a22c5599e9c8dd29648d27)))
(br 110
(k 7 23 0x5a4b518a449490ea1633146992233c6184496e12d2d4791312aa4d41654fd8926218458d811315e48a8b2a6a0794457120c2c94d0b8a22594aa92208915f1362249124e8894325aa48314835a4b90a126230ca4ac20911462dc448b50a74b5110eaac8969322565e4a9127059d4b1834fca3a2229214695abe14e44c40ae250caca5a2e24c9153244ac5b93312d027e8888729a18d8728d2b2e44b49912a31d51)
(br 92
(br 136
(br 100
(k 7 14 0x53c1ec8b09707b22cc28c30a7a7a4ccb6a460a592ea79634fd2908b2942da4d493a562fc4d9561852ac2952913c1162954f2ee2525b8a78b713c1b45f93f18a9385197144c510c315e186b185394f57c53d6d12f252668b69232be554c497327e93825c9e8f60f662ae23b8252458f62da528c4a7e2c891844d772464582ac2ac6d0a7315894fc48c6692e2ee48c30d3f1491a44d9711dc63)
(br 93
(k 5 13 0x25a25e2ac9494f4c44bc8f9a6614678a7aaa05fa8e52c9795655c8f94f12b4a453ccf14644d23)
(br 163
(k 6 11 0x48c1ec832c617e34e1acaf8c520c870a31162562ce538bf4b44b12d09ea5a958b50832565f95714448c9684b5234acbd04597e19a959630b1916539562be1424f52315127aa584496a31491)
(br 65
(k 8 18 0x15553c4ccafa26053a5aaa8db9231555651f1394bcb71332de14ea5ae225a2aa5cc9696e08969d130b71ac69cc50a75b52b0aa96e5ccaf8b9a96eb8998918a58a5a9e2ca5acbf92b4fcb694ed389199a0a752c9fa6225aacb8e0d64fc988a5a9eb185655515512f58c89a5a4d4a49532a247c5454f2e614e2a696a662aa29cab13127e5f8ad85fa62a5ace09e95334c0894acd34fd5f0a7a7e5b49896313144d4b15113158d231672561654ad3f4b45fc53c958c54fcb197312b2bead89fa4648852d5f2a653ca8ae22262e6ad92b18614e4b94f5558712b2e627e4ad2d15b554a5829c9b2d45549699e27e918aaa9e2ad57)
(k 8 18 0x5acab8284b8a7a54ca784c4a114a27a4683d93114a69a7214a14a6998a116678b22ac17e4f57115658c53c5727e2b6958a70792241ecb514f09eae253c57d134c48f869ab61754c53f08d29d4b02ad4b24e98834c6b1312843fab624eafae6314910a8a561134ad3d12b2b29889fa5a9183581a63f88d4e43592316421cbe8b50da15e34c970ab04ba7a35a462469f92233c3d025cd356c2053f13f48c5cc698bf0d627a918b207f0d648853a561632b296ab617a9189633d55)))))
(br 148
(k 8 16 0x5d92b1dc9c8c897aa883b992064ab65dd71272af811aa788952c5788a8a59151ac2966992e5f82145ea965583b8d32d409752c52d571dc5799233e58c67d9107725c958b1aa20ae5da4606d14b1dc9fa3e454428bd30c910970b2830a565b4830c32ed510a2604649390c92bd69052d71186389390a249d2d0d317e48c4d83b9921a652c325231360f612c4391624622c5baa2a783583587d324116629066183f82a99f32435a4e08b48c48c7b13617c4b92211511f34c5924620cbd02f59f12e12e3b99a314544918649235a54f4ac52ca78c898148ca928434c34ca114b01dc91524b517a17e0570fe3158114ea58a52842bcc7ad2b192b0939422bcce8959069185a8852ed31)
(br 152
(k 8 19 0x418b4913113113525390775ccd324e0ba0de288b513934c91115116a382f55f2e62929389e8c52849794752c52cbb0970578a12d2b98a726a26cbf176958b18a5935040afa488a3ad25e822d4724e5785e8b2122284c49696042a249c3d2ec29c5e9734ad2304386117128429d6727e26c67a7a272204b5053a7e6982fab3885296af95912b58c21428c42a7a5d4439a329656547163256898628892e229ca89362ce16e9e94b0ee56489ae610e25c264a72fc830cf0712144ac6f29644c4d867a7e2fc4aca7017c870a951d3d0d3256308b21e85a8ac9712ac0c25f889654bb014e958bb2fc624ac96a2853d11293829c5f9064ac565632ee54c4f42a21e9714ac5e89597e2e22645e8b2a38bb12d2d)
(k 8 15 0x9105aa5a2fca793d27e49d5f115097244c4a2e12e4c88a95622a07d22c9104594a25c8a8aa53ca115914708b4f4ab89ea5a4cc7b5c429617e52d4f19a8f95f22a2c62aeafa562aab6820d1f56412e6285789b1a625e49c77604a883ba9613616a5c464ae612b0ee6989b19ebe93f47c544449133025e8a8820d811928f889a9209a5785197a3022a25ab22aa90222625c27aaa95e55c2be2bcab8ee6488992b34ca585447b0a8aaa15e4b8534810da1dd4b15b3258127e5251f0af97e15e25cd327e3148a97a48856d591132b625c31571159544604a884195156ca199e408ac851d1f2eca19270b744c2caee4fd2d09faa24f4324192af99a256698a74545281641ad3d2663d8a549c2449f8a50874544b8c225a2c623e9798652c6998a095a5e2bebe96934c12eb888132453555296a785ad3d1021161fca509a15b1351ac7b6342053f0a51a6628b494d4551328539))))
(br 95
(br 136
(k 8 18 0x13627e17a254c30be18691829c43a9e25c69891abe578af92344c4fc4d8a32240a74fc5aaaa4d494a4e0691125dc2fe37a725842bc5957c51c225590a315629c8982896d1949ea72043b56458d30653149fa92a583388b1a69482dd2b48d311131a5254699730bb48c5a94a4896912b0aa986a787515e18e528294aaa9e288698be29e3d9930a56145fc49d2b28e25661a7e0a34fc8916d1122d293a46171524ae93327e12269899a5648c9686992d27e4489593f5a422418a33ad21d49ea8e2960ab54caf8a612d5cc9317f34c34d2b15328c15eaf8c353c2bd334e53113f0989534aca7ad25245e8b48ea24421c9881f43aad29f897ae29c84e53f15f4c45e857c6852727a988791122f44913f4cc7b04d98e528b4a468994215e11a9f8a49861164b8578c636c29c5fd2329214e3da4e14248c9992d12d49d6d13f1695248903c93f2241d4afa465c51314905f10627e54cb9a9e3b913294c9)
(k 8 23 0x52d29086509131362ec5389315e05554d2bc991b4264226989172565089491322e578f61862dc4d92b099a56579172b24b8b193122625257969294048a3e1a497a7e5c4c29812d22c252a722725a535246454b284fd2323e07a57987057922af85106b11f30c612d29492d0af81f4c328e9f8972e615e4fc772aa4891525a5a54909715525a30e8f94914922d3f15561429ca4a2a08b0fe9c84598e25c4e5155a49184584598626c22caf0932940be4599a19a19ab68a531d2907729219a458a51646d94264814b47d291154e49692708aa4ea48513242dc2449c992624aea2618429a899423c854c4cd4d2d252d1327e454959652462f48f8a519a4b43349991f11324c3254912a4c45e92d1569c80ce6688b1a6c091f14b5245e92d4a416519ab492d2924a44fc899224549199225498a4e448a78959312bd51))
(k 8 19 0x19a554a68a52262ee2d25294d18e5382b68994245c4b96e292284950d330c29d4b1331861ec5293629657d3112324e0539a64ac5ea529892d11309129c5b8c30a90af1312a421ca51869686d52d5a428c9694b4a4a494209c8a3857abe4e4a94b53123e53c9709597d2264899127a4a49696911317a2bc44cc31132e6a49421464495934d1105182a4b0a9e889152bc12f244b99152d293a9229e4548f943246ac891a5a2462bc730a106f03a9523d8911124552726c0a2c195f22e528295b505194eae8a5852ca15748f93623e1489f8910fc2469e8b4a5e25eb1893ab24b4af4a404d28ca129e14a28d8102f946b88518821844a4711490ea564528ba0a11748105f58414653c20d4b27a94971444444a49b622e2dc6b30c0a716ebca7a6444b5812da5a48a8979530635a53909156449c4492f09eabe288b752429c5b939654294ca93d2b22449909c94a1429fa2e2724b41a5695c513324c5))))))
(br 137
(br 136
(br 143
(k 7 14 0x2d6b18488b596a32467aaa166698b18c92a630eb5a460b72aabd853a4630dab07b19e5c58b0b5a2e2a66497152c1d452c91a2e21c2d4cf16e5d89b9530b910e33cbb2e21a92255513f2fc52c5dd3f32549059a4e20c698bf1924cd350a527e1372ec2ed552f6bb8a48b52aa254538c51a2678152aaaee5cc67ad60b918ab9ab652d39)
(br 103
(k 7 20 0xa70af1361365d9724fc830f227a3a82ed552a41fc918bb0792cc9f18a08348c549711412ecd127211214e24e5788713927c548998830d21e45489f28cd12aa13e1664dd391930925d9725a829c314538c30fa9c8bb09b4f42ec8f16e2d426cb30bb0814e4a513919c26c4195e5c8a30ea27cd3041972554dd)
(br 98
(br 110
(k 4 10 0xa12244acb90b958cb8aca56c2e44f99217298959)
(br 105
(k 7 14 0x2ca27e2cc29d2352c97896a6e0c952ca097326eab95914b52498826cc292b21ca587b13f30c6dab602952b30a438db56c4f94b26e45d391791722824c4bea922929f8bb9922624bd390b92cc4c5850a718636d5b4cc29c508508529925649893e5c44cc9790e179324c08a12e22bea485c9715951711730d3d)
(k 8 15 0xf61422f44e5174dc4e5410da27e3124e498942448a089317e5c4a51662564e45b51756c32aad9792de52cb2ad216928ca09490a358c2949f15736c59abe1722da5495b1655a42e5710c32fc2e24f452917285391769685c8a312227e152a089112d5a483137176ac841a6212216320c10a41afeb2985063122ba9594f41125d97e918b282252d2e25941eca914b27eb489156c4cc97845abe45ca516927e91862422c8956c549691332943069196927e2464f8a915f295655041794fc9101f91607e8b8c310e528b894225e9995b1a20a56249c9412a4225814f42b6979330b94fc3184f5793121b4be9753525b517524c9)))
(br 93
(k 8 20 0x25a15e688e148c2c652b0a112049294a9123384b34f448ca592726e2f470a625a46e82a4e108d14e1171b6438518e64489316610e45cb69312a42cc7d1232bcd10a92943848f0a92444b49505a84190e112549313449b1baad82255b2725244789515b26cc28bf0a91c236cb3055d415dd310d122e2fcc91ba9989e86992d26e26e4b4ad9163745fc969272c655c9b9a948c56c96ade0b556cae94964d1708b14a4c46e90e10e26e2f22ee69a968b8234b31bad4a66384b9)
(br 153
(k 7 15 0x4dc49a92508af97e2629c8a919229428224caf94252c9689c952384b30c94fc1b62dc4f89bb0a4992d1bd4fc4e5313445c81929e9495c41a53f1220c2ad6afac615e9c812acc8910b92cc324d357d2b098abe6d94e14b4e4dd)
(br 94
(k 1 0 0x0)
(br 178
(k 6 13 0x26e0a91892e4bc854897972aa89fab21232e42a4bcaba1b6acac614a2cd710a514b48c9f99253a7a52493935)
(k 8 17 0xb312b0c1aaeaf9710b30b326ec187b2de56d17284648c1931069b669584385493638459a5e10e0b327d5f1ec2be17ec28b92ee53c6495b21d6b0871664e4db0b70e1554b18c913e91814a5b89f1661ec2e4b18c948c6da7a0b31b6af82c8874bc5d4c9a466ac554e113d2be5f44a9675bc8902cd3d57c9185ca5e5c44bd6f0913858d12312f2ccbb96927e5bd83091845abe334344b712a16a48a7a13e48d6f5e46329c25e45d390508e11922a44f95b137344272508e11a2598db4f43694e3744dc179296296ab96a5c4a727e16ac88952724b450a7a988ea09887950469aae53c55c18c0d622d5f1c24f8871551d42e4911b653a7a49c36c9b9832e252c93844a2e9c8fe0ce1574bc9196f2c64fca594e13127e48ca58b32729e8919314dc750754b44c49790e04c4d14f44894e324968989525bc631c249c93))))))))
(br 112
(k 8 16 0x5dcad93f26e13e9a827c59a7a0bd4bc4cd35554b190f29ca9896a462622b625aa9853a66bb814e5b8848de54c851660d156c56cb34b421c5b1335bc10e538a31661bc770bd25a4f8a992d2aa9ea5e2c60fe4989e86888b24c3f9871272ae24c7708e0d124c488ae10a5c89696e29d5b48cbb09b16629e5b8a4a8629c9f8a0a6e57c5c8c395b0814dcb793d56443c9b96f54c2cc5ca9a08952496a6217213e1725da925c48784c8204a913e294448409662dcbb18d2ca5ca5a9784fd2d48ccf)
(br 132
(br 139
(k 8 16 0xcf172698c52be1a6aa94b06996633d4113503f8cf504a6aca2545c8d148c34452c95841aaa918910b897222415ea0859a9a4d448a4625a6889698a524bb0bd18a3cab610234d3709698a648429572aa4e45792b1491664fc9c98a17a5249b9552724d49686160cb084894d26a6885d92324e4dc9a94d2724b5972fc15230815e19c519a65c8750f21322545c906408136969392e5711221a66284d9233440fe488d10919225d949091314bf0c53251f)
(br 109
(k 6 14 0x5785345dc63ac614a64aca5d4b79393022be1732fd4d1661668785ba722825353155c2fcaf4bc0eeaf9552d2a48d3)
(k 8 21 0x4f86897226e594aa91f43c4c4b895f08153caa9a6678c909799e4aca59592be2eca71652b228617227220cb087521e6791a9691f2be554a58c912f19e4ac8f9a6ad897931049ab612f33c56cd114e16e8f8752c246a5a23e26e14e2dd2f33cd32cc4bc488890599652ae9796143c648d1534344bf14d03ab0229a1370c65cb022f44ca3e40819a29a5c902c093f33c2ed3532224447c29a3425da3e6490f1064d417a2a4bb21e679a20688b91bc53957106ada620615846897e918ad98132a564388a503497a5a5232ba5c434c9192d4c42ec9693752448ccf1711a28f98a2b62b69181dcb326e5d88f12a2b64d84bc69966538911920bf2b6126b4aca4fc18c2fca717a0c624cc70912dd2315b25a6985282ae0d653b06b2a46649370958d34bd3106b2466798a0a71341c8ad8c2324c68914d541)))
(br 104
(br 109
(k 5 11 0x4481734bc91454448979665a4bf0b323413242a1e0bf2bd17)
(br 152
(k 8 18 0x2e22a69a94145455d3318a1769e828cb533c45426a4989b1765a8bf2ae2248793d14231499ae62e62bc08b58c95a8243c57ccc9429e85a90f2ec4f56f26e37410e5085e56355c9c84989c942ca8b91412c656c958dd2bc27aa095721eb8a2a33d2f10f2ae4fca994d0932fca58aca824ccbd25a1632f457c878bb4f44dc2e45ea1e2bccf3522b62444f94b25a2de87b3608356c4881ba5dab6bc8a10cf43c4f893a7abf85052d2ae9581a454a7a55c4c895853a1e14650ab629a4f49131523)
(br 160
(br 72
(k 7 12 0x15b26c4f44cca324656cc50c516a2a46b0a91fc2dc9194e22e5e85f8b714e13662897a6e18a2f28a93f48c4dc9795e2e627c4286b27a9a92622a1ac534a706b13e9a827c28c6b4544683246b4f52f22c48c8a9351151632b2325231541ac8b05545c2f48b912374bb)
(k 8 16 0x17615e9193314e2466284d857a66096628cf06b25a43a5e0d62a44caca2ae136968bd15e13f2b68b8b32466285d8ea1763f848c87ada3145a8a911a26ccf083097ab69c85d992192629261812eccc8c90bb1362643c93f1894ac678c0a5e1429cab6ca88212f246968b2857a461362c62ec9cab69799e0633369198aac8648968ab8b309b15eaea5e625590af4d4325174f41264084d9420ce248c517a2151507f12f1d44c84d84da2a2bc368a9a7e1ec2da57a46628ad8c95644bc27a96936146398af09948c4f94e12320c2a6ada1e27c4d89195e6781e4a309f31433c990832722344494e18a4d85e8ad92f655152cc4bc5388906493662862a4645891887844a2e2cc26ccf26a2b691a5a2bc2248515910f4e4bd2ec55))
(k 8 20 0x5ea2a22aa793f05caa6bc8ad88799eb78204cf564ab94b26e5349592718a4f455d3304494d21eb48b319e17213624d5b09b33c33caf1590890ca912314bb27ead8e5a7a43a5a27a2ba53ca99576543154d4dc6e82a86492233c5a81929b95e2ae5b8b496a0912043592663d4d057957284285816541371bd732fc9a9710a143c21c578b517e5e85c557375150dd4cd2f099059a5a33cae84d97e9794b1592d44bcc90aea5ea690f47c3145086e99e1954f52d0a6a9626e5992d47d17))))
(br 84
(k 6 13 0x21e968b56046e82249ea4633c9a8959ba4cd310a725e16629c62a7227ab49652842849a92f52412f524684a12466284bcc5604c92c2035a5e4f4c48ab8af48c4384b5231ba2951708713d45c9193e6289589b29d41)
(br 100
(br 110
(k 4 5 0x11615e5188906195e6292d)
(br 145
(k 5 10 0x6544dc3b8af18e4c863942312314a709930e31862a9a15756d17)
(br 109
(k 6 16 0x29d371360bf14a5782a82fd4d1262bc9e94eab853a9211215e5393643d2f053897a2a4dcaf2b69982948b15e50829aaba5e22a57a5612f2665fa2e25e24cc5)
(k 8 18 0xa692616e30d410c32b6294b90a511210223e49c913143149b0a52fc9f86282fc932ec2686293611522c408369765781b9551dd414bc1865c82043144d90e1d58113225a2880be5784f9a6a688713243c225551815049111504c8a095e5d8c3244b589b057a2a1448b0c231cbf4bc4543228a95b136524504c525a47c2926290297ae29c85dac205f2bc4ac4d94a22a31cbf08b0d6a48378c316e2955b26a14a9989aa3e2e4a11330afa2a1ed4928224c5285b85290e08b2854108b24c50559049a2a2842f8d611512243c314a109b5043b90e67c4b49f17924c3aa722924aca097e9794e06d11f2242255b2d25c85dac2116a093f0ea28414d2bc388a12949f95b02d8af56c9e8408d2112294a152414a5d85da924f44489914226d1f31517))))
(br 92
(k 8 22 0x4cc5551f11a07f534448dd2b64549111f4b4a9959026d5718a224910b5122578dd1550bb6552d0b50c317626c810a69152b6c08cf1862945b9a68f83b88f8bd12233cd32f22345f8dd27ab8a5e087a3e2bc20d2d11a2d4812f24541222ec968c21a65f45f8dd2d22bd15296c0a6a0535341fc22cd32946e84d96618a3583daa6028b2a9783fa9a8a85ad1f4d41ec2dc3d9665394204f8bb50c4d92b2e64dc2ed5327e8a94d10f0dd2bccf1121364ac44885097ae65798a062a1e33ca9b02142b9a7a2b20c514e978bb15e18c9917a1ec43c6e93e2dc4555f3125c44f44bc4b11218cb5a9a54d5725a1422c64b4a725614e4dcbb2ae2f42bcb986297353455c9917a24e6784f54d2ec1bc488cf2255b48c26d334c41769784f8bb45416a6782d4cf27e8f95b27a117285711891042845106295b2854d0892e24bcad9222b698867aa64d447d154e549)
(k 8 18 0x356a68958791162bd410af1d52f18729e4cc5dc8a85cd151594c41fca555c09b55c8b08b1262625395e2e6b1a9a1574c4b98a11d42653314d5a418eb18792d22ae8aae230d2f0a11864cd552fc0795e45cc4c557264bf14d5241865f91a16e3345fad22fa22d352ba26a99abe19a11a214b1aae16517129a9794a5f89c98a2d225e2fc598f21329884c92f1544bc8b2850f0a134c34c0aa1f4449420959022243d94223ccd07f2944c96631c0d34cca113607d2853715e244ad84494a5b8bb0a53142cc2444e445997312448a082aada59942122578692d214913303aaba8257ca52fd17))))))))
(br 135
(br 112
(k 8 17 0x17ea3a82147564cf12d0a705491229d2d2ec1129697217650cb98951dc14e25d471a25e8a997e2852f08917617267aa21260bd4bcbb12f33ca8a620bd5045059929a2e4bc854ac24c53314d1769589a8a1868ab62b6519764cc49a4e16529c4882fc1dca32dc53c9f0bf2ac2fcd3284478538ada5a244479312ec6785a4a795317e9692b2e424c4bc5f95616ead84b8be27c5185c8f61d420c4f8ab1a625e2185f17e28c2fc5184987e3d94233a98828c558f62fc2f84b9122669794e26628cbb2f529)
(br 109
(k 7 18 0x4ac9b9632a623ca51372a64faae1730e68482eca510a31477302598a982fc85126a59592aa5442d2534bf0ac94a59a8251c9aaca22a4a4c308922e5949499a2ae68804958c99a824e41dc4ac4d4a49899a21c4888f18e324244b716330c1229882a94a54cbf0534d325661894aae51c6697353ca1)
(br 105
(k 8 16 0xc5262508cd15629c598a508f8c0a9e9c91712b22ea8871246096ab2a8891aae1465ea521026488a93314e314a89230454b753c48ca7186949420c50cf2f5430a14a42f5231231dc2fc9e92f55c4bd731572462d2545291292d24bc4bcbb4d42edab4ac2fcac93d4b5312e423e0ee918bd2e4628c32622942e498942374a089324429c29cb90892eca897304894a3256517a24c29c988918894a45985f95729424c9504c49f17e488a509317a51aa214a4c46916725a2cc528951c4294790a3166294b90a5324c5044a6e29ccf12347d09)
(br 145
(br 132
(k 8 17 0x948a8a3e1312824485455723e5394328e5f88f9a225a2ca16e5f95b03f97a4798a1290ee31d8b31e17aa594e25209796eb285fb1e45c850bd1dc67d2d4ac1a2b295111e56d730585474a4408d129a8f9460bf31425496a3e11f2fca71ba4985191f33c0ee24ca51511cc08953c7f13224c2f4224cd2b2ada5212f314358951525385a5292a25c895a3e2044c4d11730f254410a49d5b17a5184199a4d48f99e598a688fa5225e0b7504969471925f82fc49a825fc98a962968f98a33cc30b317a2fc1665eab60835444998a33c4c45ea8e4a450ca884ac418bf2144984c966a0868a6a10a24d2959414753cd9a822a4314a5039966408a78a94c4618a39720e62fcac92f3452d0a8a8651c50d2d47cbb)
(br 168
(k 7 19 0x42946344ad8912ca55c49b065d54f1850a7a6a6894d2b650d590bf30c47cac93528624cb2a962c650d3d12a04c8ab4b462852cc51565e82f43d33cb90a522428d291269882cc1725995b60ccf97553c01e94653972988ab27a1464a49114a24c4a4c312a50941)
(k 8 27 0x3c9871861c4539590d229460453d1f022d4f156c091f2561165f94e31455c010966c0a5251c17e5e9565e44485faae09f4f52d29c17a9794b27a55c2fabaa5a6289793d33d31062862a5a2fd3130c55c429292ec224811291522144488d2aa5a45d456c2b650a62109a90a150caab020fe3151f10217ab9b4229e1572cc45859a7a2ec96a6230c3c8e209494e2ec2fca794325aab8949129891f564b9049c6711625c969664c461ac213109897a2a91f18612955cbb0c319cb90f258491029d690b312d4ac56c948ee1464484ad2d14e9e84499a0bd4a45d97e98895829ca14c5a113d0c225a5eab20a11ac7108918a408baa3e262489724c8668791863145392d5042445082fc939425584998624e53cc5049877122294bf504244a09761265049689686197324c8f95b0e2b0881564c90459461664b44b49917a5c87905cab2584509272acd1)))
(br 149
(k 8 21 0x4d417e26e2d64bd3155c3a8ab99ab19534a414e5c8d14cc4c41634d53155c284cd4542626890967411284aca4b44a51f027c5ba525c95315145c2044a4629725e85ea2a14a2e45393222e548d10a718a18a212538812a24f5570b92a416e314a19192aa4d440951425650c534427a5ca2a428ad9152a24f4998a8a2e4d5730ab89e9294bc5b9722a4688752844252d12947cb308b98a0bd2cc68891192b28599420b93149aa5a0b3424969312e644894a3e51817297953152504b285ca2e2a2848c90a114a9488ba5a47cc530c26a84859a5218a8c9271090a32cc24443a6230cbd0488a514e1c440aca3b86e8d1262548c91721754bca988ca2e53d5716526a96853d2947cbb)
(k 7 17 0x15117624c558c928246414652c5f966166b28668871222fcbd4a41192e46897315b4e4b328259c96a5e0bf13e2cc2fc55ada9492f0bf59cc315147c28c418a7019e31cb308b5ad191312fca08a592d424c30b92ac4b4c94bc11f30cb92129a8978c52ec4bcd150c1869985d85fa523449ca4e4dc4646799a42517))))))
(br 139
(br 132
(br 109
(k 5 10 0x2bcb34ac62855c5a4a6a82428af2922569797e56c2bcc9)
(br 105
(k 7 17 0x529610cd0bb2fc95aa219a388912242557147c14a5f8cd5942f4294b319a1c52905d8cd224b493610a2fc578448910912ce5d8535a114d64c465235451f0bd0a6923256a5a3e1165d92d4a4b91ba2461c452829496a565042949f1774e447c2a976448a59412ee4dc2953911f5244d8dd244c512b0c51068f85c9366486685d97228ccf)
(br 103
(k 4 8 0x27e51aaa27c4fd1f11e5d428d37)
(k 8 23 0x912aa8f8a0929324358504c91d45588f9661925d8dd0d117e2962a25ac5298a4bc3153926e14aa09350a59564dd292cc1724291f15e18a544c294129452cbf05c90ab48bd09a94b26e26c97ab6688a584197f2fc4a88126a2bc5e9370b928218c9c9372de254b59552a6204528baa3e969665d85284b49730a4e4a894107b4645998a618b29ba95851cbd17202f5632ee2bc31877544bf1020fec0844ac28f85c9161121125f92a17e688dd02942ea94a561065fac616e4f83eaaa254892cc51c56d4330c2cc7504b8a0a5628264866c8360c2f4b294115e8c946296186958af1630914dc7b2fc17e968b90bf2443891629610652c2a5614acba84c97e3444f96614b30c13e96946464953142cc4a417261a5a1065994352c58ca692d0e649cbf05c8ab1ba0c347c51906a58488a512d2e4bf095a962d85f8eeb28a892d12d2cc6eaea0912fc6895e2ea52cbd2ec4ac2252933523))))
(br 109
(k 7 22 0x6989ca56598c70692b65783f956508c902046187f0d32242a87d0ea5083ca6e264b30cd01dc958d666966344af1062345d8ab1920a12ccbf0bf1b42fd1558c18e668224a10334a4a8250ada20c46966314284bf2ae2bca5)
(br 147
(k 7 16 0x3146e89e9151192aa9988ca924a45ad392cc52cbf02ed6d14694891a324e4a48c322a1565985dab6bf85face28e46418a508a39551765f8948bf585231194cc14a4a48a9861128c8dd52427c284812c22a43a96616628462a722724f4ca94d2c268a8617637451c1765847b15b2cc4496915b5554b18350d190dd4d42ed3314d1769c85da7a4552b)
(k 8 23 0x4542444a86489189692330a2564294915126cbb091a3e5cc9592d0a55c4c903d92d07b28cbb25e4fd1917e5c8dd0bf1d412a419662845245f87514237459a2a24605094a51d392465c8a693923e4fc998978be2565d5231668c8548a192b285411ba2465f89595b04da9621d1f12b4b45f82f9234642bc2949b25a2462bd2b50428ca591f0bf4cd49324c50b912a67ac66181061192a299a3e34c2ec34cb998a52c9b58c11952d5b151172919691ba1364392f091ac65993d4ac4cccf30c5fa220b913717e8a92b0ea6982e52b2cca382e4892320b3224bf08932488a4630c9e834cb91190b319226cb922488a660a89562bd231632fc4642e48914a156bb91534c6184a44ad392ee449662223aa3e09526ca988911625c5b44d95617146427d631a65999e668d1))))
(br 109
(k 1 0 0x0)
(br 143
(br 145
(br 132
(k 8 16 0x648a316611226e5c9760fa24c4485b83c8be5183e8af2ec5992b3443444a8cd0891a25c8bf5541569f85ad3f53453453cb352c6683097eb085987512f2ac4c8e218a3459105f10656c538714a42ca5f9610538b728e644c50fa5194d0791566892f0a70fe314449722542969faaa48818d18958cbf29629695b2229644a5234452d3f28e5542fc5c9375f5510acac61024fd5528e1461d4d10bea8e564a196354431cbb00512f48358cba8af2ee2c65daa2176a6851992172c0a6e14715958cd14bc54431653c5396352cc192f332b28b2b22654b09894ad19)
(k 8 17 0x3d8cf12b1a25b84bca89294acb30910bf3449497634c2642656532a4f4c494d28e232264488a8976224d105da326784c99219e69867d2b16e4f4244bb13d324a3a520a8a56a592f1554f42dc16e94a562f42f49715151ca317617667a22068ac62fa4b4ab5445b8a8a8e097b361669b97668c9f8a893f1a2a3a3228e4fc28e9e86317a55c9b94b4457f0a5a32aa828c224794442daa39635445ba521320be94992ac9720ee2a425417e49883284256a398a166548bb16332519095a322321fcac8cf25c4a4b72e44649584ac914a4649630b32ac5d84199e889860638c22851906303694e28e544cf2ac28488a565c85c92934c58c930a130c2a217288a5628444450a525640c72a4538498a119e3c8a58c722417a53972b1828aaa16e4ac1ad1153c4085c8b18b94655920cb30559222845485ca2234c61881324cd))
(br 136
(k 7 18 0x6184bd392c68c8ab24e0b34649f97e244648448978ab2cc52c52d272ec2a24fc9c93d2da628b330a5cc3589ca4e554c34ac4cc20c2ad2b296106618bf2cccd067ac62ed372b20bbab25c8af14229c0ee6198a1765983256d2c61d49f8b30ab29ccd16333cd3)
(k 8 22 0x17e84a864e45f44ccb198629a6485595e1025d9094649a82fc598a51393352f171244849612a254d2b00bd314914244491914214a408cd0a12cd2f34c05b99e21c5f4b299ac08912f2041465714cc2cc6994d272618324a694b53d4313908150d590509a60bb2aa69a664b5352a62964d429666d4f14f2e22457d29a4b4aa9a114f4d5330564c92665c52f272a1a921761220ce5d852992699394241a61a62dcc319a4252f2a695867aa25c852c8c97233c938ab2a6564849a20464a4a865752f18a52cc3272545471092a63340ee9584da5a5442851905da561768c89fa5a0da3f8a899e5c825641a965f98625e52c52cc312f14330c6795358c4bd2d1765993705f98611925ea19530a13342dc564c352c52d4f0a5aa22852d2e450c2e22952f166a59371375450934d29)))
(br 93
(br 74
(k 1 0 0x0)
(br 87
(k 1 0 0x0)
(br 145
(k 8 20 0x2669e9512ae3141b43b97e0a3ada5f92611127a7089e02f96d2fc4c8b70bf29c9e829d2f2a46445552f13ce1186969650539065e805d29ce1172264649194bc6284c97eba82a4b317e17e4c85f95626e9e8822a24a43852f12f4441753d12f2e6278a893d28e27aa797f252172ada5a59413cbd5644b49e89104d2641345397e132244d197b27a428771332f45989f2ca55c6b0bd0b9926a891111117a17aa8ac60b93844c9092ea24c5509ea4e09e29d472b630d2d2ca5194b)
(k 8 21 0x3589882e44093121c359374b53314627a28c5c8948a50baa62968cf4cc222969a2a3826634c848b726c85054936152194418b995667828cb9344089504409093455b0949724685dca929c10228ca92cc20c2e48914e34428e449710ea368519664c83b8a714621c2dc5b2952d0831664ccb994f1a24c4bd0ad88b0a9ad23395213e678408a3112598224a72f42cc8d12212926c5484391225221cc89720c2208a305d1165994a88a5e25a29459888a6201b485222979722cc488774a421c949265f82f4ab1692224f45ea5e2c625eb4b0617a4cca8a9a0ce55c4c55121226696a8e0ab2244b421c55a222f43ba6216525a4448708718c4f87726e528224872dd5312f2cd2b3846181472fc6890a16c5981525c8a72b614e5190a16c1bcb32669784a48914623c28cb32f42f456cd106f2cc77022cbf2ac930a72dce12a61c24f52b18644527))))
(br 145
(k 8 26 0x1665d4cf0792ac2945589914e2a44a8a117aa382f5472666686792629e9494b1814f44dca39462fc618558948224bd29c678538cf2e425a5397e12a24d7351c618d30a72cc670b302f4b3384a705085397a1322544597e3454715e34c558c3166498598cd1a628c5599e3a8448508a094e4441065ea52a38dd27a34c618b92442dc518399470b74f4a794e5ccab8af1a630cb295b4ac21220d650b355c5952d14225a9898a0b933c2cc4a85b92f27a5386052f0b71724455912d1812dd3d33c1d45399a25a26625493091444bf0951791724bca72d2564bd3848caaa14b306849331a24f813711e51a8214e4195b314c90b1a3232515)
(br 147
(k 7 19 0x1470a50bd166448a396e2fd290525292fc91147292aa858c2f5474a5330224bd16ea386d0f629459926708c32a61924bd152561861128c8a909142464898a666281a24f9470a39264cc518b329c4c52b38451d0922a4e4648c34d4888cf)
(br 149
(k 7 17 0x11105f93d51c9f85f94a14a5b85b8a31ec28cb309490e254a393d1722cc9f3844c450c51a8e0be5e93d2b658c579574bc28c2e52d1832ca598c902a248a12619190f2122518871362e4af14b25e5081664c4632e4648752be25443a226289789796e2ccd304cd310c1a9e16eb394b15d4bc169575114c52908894e9e84bca7424e118a44915)
(k 8 19 0x1064cc224ac94e27c33d711334f429c9989b14227e10e1575645642693e10688a5e6785912f0732e64ccb199e339722665e89997e9685b8bf13e49852c0ea5e51127e2c244a8e5c451d634cca893d12d33c97a620cf4dc21c4dc49959146bf89b14e26e6793e2eec689ba7e2449785189f0da22c1b49b17709f0a929c9b12d14ecb98529e284b69722221429992612f12d5b4b927a678142558a722453c7504494e458a30a593f4cc932f54705182f53f29a1fc98a6629c52a8e5fa5214213e5384bce126229c9e9722226289c8e1454848a5a324a4649a615614e6784c8ee096c38c712652c9f92f0b18f24f41469993d19e8897118a14652c9993d0ba1ac4a8d34b48a91908a8d35c52f27c4cc0754b45493319a7094133ca59091a64655513322a9c86891950cb3064a5e24c4cc7f29626651c96967050936a188f3141729996633cc3)))))))))))
(br 90
(k 1 0 0x0)
(br 109
(k 1 0 0x0)
(br 112
(br 105
(br 103
(br 132
(k 8 15 0x9693628256429d2f10f26655d3729e23ca91ba25e24a9b829e6689a0b697a5a17655c7712f1a4b313314e1022eca497f4bc6e8978a72768984d99a4284d89996616689859b3e55c5390f2342a425a5494d276524478bb4bcc304092b12d43c9d89688990a25c9f10f55c4994a5f85053706916e55c5f87312e5442ae8c95526a504a888133449466895a6e3ba7626e1a48982a54f4a499889a1e2fc4dc685714bc29ca09350aa95b44d291374bc5b84bc8355c4dc5ba662da5a0a70ee53c49496a6e137504713343346b2524995a14e17627695a5e14e2ed1309299a14d2052f43c29c27d3723c2924b8a08ee2dc4d89d8b725e524a705392543d572fcc1)
(br 150
(br 102
(k 7 13 0x40976184478b723229c25e5d8409122dc8c83388508322ca73040fe22cbf10650808e21c8b9125d88108b4ac24845c8b2843a9660811fcac91908f0811fc8911715726e1a42dd610de3f89b2cc1d44dc4791226e4989b2ec284972b42c2ab96908126e4bd3312f0b715b2b53307555d551570b63384fd334ac21c24cb743ca9)
(br 96
(k 7 16 0x4bca50b91521292ce979510ee25c1529ba7a4cc4f5572ec4ec2ed1322eb1835a564d844cbb13e4ac8f01944f27c1021dd131168793d14a21e3592b29c58c5284288108114a22836a324f8a08a0ac64a4888aba5e5d8a89a126695845c6d2662dc4990f14e25c4cc9f25e1784083688527c224a71262e45b84090f13e528b642cbf)
(br 84
(k 8 16 0xab9332522c226e5d888aaa14a94a5e2668792b05b026a5e16c4bc372ec16c5d93e1244cc34a5612925e5ca1e438878878b912f2ec9e8b321c410a710f4dc4ed0b15512f27e5d8491a143cab90e2521d5491494f55908703697615a2d82d8855544cc9f4bc17f2aa2da5e42ca89332ce10e4bd3d14c4bc6913306d0a74cd2f43c4f02095a27614e56a6615acd8ba8920ee368284ad11ebf8ce95b58c2f65bcb488f2164f59d09b10e978369432c61b89f93716e9985bab65d809eb49761dc4dcad2b62845393327c2665b8c313e29d0f44c43c4ac6d0bb1a510ec690f2165552f0bb10a0da879550b60daa4a264f42ecad96305d86d4bc8d9630ce2d90f13711314c9e95a2ea3492b5a46b)
(k 8 22 0x1292da16c1f9762524182ec4d2a216c812e43b810e5c90220c8f16e11e4985292e26e25c4088327c26c691111d425e44cb90d229445c7311927c4bc5c92e24cad09713716c4388b16322e4ac4b9361345b89f12644826e55cbb2e48d12904c50f1424acbf29e25e21c8b8959024d8630691b4b912e20c5249493e12f29c3b89f2242524f894a1e2e43f86d30c13ebb8a72922e51302d8972044184389ba5e44c418da5d8958831261d4538a123409793614cbb2e4d08a110627c958a7021e4395712e368a70fe30949142172524812fc22c892940ee878bf11e24c4b875022cbf43c508971064dca79724ac5d96e4293d))))
(br 135
(k 8 18 0x9786112a13e1dc4fd131021ac8513b24c4bd5729c29c27c6104986b29c8505b10a5297e17e5d85093b28255c8d9252c22ca5648d894a76af8a08da60c14e285294bc2ec5ba6616121c4a42e5675cc0daac8bb2beb28438a096e45d5711715b504948f22529daa22ae14e979820de1124ec4088d29c508ae93e2ec2848713b5cd132a418644c4090a24c2dcbf17227c55c22653abe37427c4bd652ae2b42be4396e22ca10ad2a234846c9581787557cb713e2b4b38bb1dc595a1044cb728533126172369522ae0ee548a15cd6902a48910e1522563393316e4994e2042b24a90a2ec24c4294a06d26a498ad83992a2942d8a72242c85389d9260ee24c5b2a43495a17e2ca3f9330af8815942095256c224ad284cd)
(br 153
(k 8 20 0x4291115a0932b4b714e25e53c6726e10a25e56aaa1414bc215135fc44d6311313b4bca083ca223a855d6726e2da4c5514ac5749f088a2611121c569132ec2ed631134f44a8a492927a55d5515726e958c393eb4897826d112ec2929b86744c4988c94e13e4a89e9114ac10a5384f92e126a7849aae2ae958b72fcc111908b504428b711912b4dc9302d2989610f2495650ea4f45da7e0f2bc949232888abaa615a5a41ed794d44d450a9e12e1d45551929229c2b54f4ec2dc222524bb2944a875152222568a14bccd)
(k 7 17 0x2565249e84d49e8b7a5e9597f17f5256906d2babd84daea1364f8a48222369769789f16913e8989504d86d2ec6349f2fcc115b22655c9e89513d4acad092a824d4222aca6e0c1524428a115a5d517544126444ac8972325d8608499021dc4a85292e2dc548b3142ab8889575ec24c4f4bb19c2a4750acaae4bc888ab92f46455ca91511a45095a136294509491262569b8548ea2d99a0772225d97f1722547f)))))
(br 133
(br 147
(k 8 15 0x31a5488545c668528ad2ec9992e23c608b191715a30c4792224c958af8afa6225c528cb16606f2442448f3042623799a2ec30c3352b08f244244ad196146598959822ed3f0a9099952aa9490c324416cbb1420a92244a88114a428c14bca70bb12912b304ac8608da2e5510bb1229989485392b292a89550c12ed691290910d29f8b30ad4c4244c10349221b44bd495a42cc528b90a506d8d4b41422ca17698ad2564891962b2968598f21a422525334bf)
(k 8 16 0x15a1465392b12b226334914fc4f46088310e0a4a22608bd2ecaaa5e122ab93715209758c31a569630979521524894e0c12447f07f08125c8309121d170910ea47829c5c8c317a29448a2e14e56830ca733447aaa016d2f2325386d07712e2e4598fe5bd1711e5d92b16b2b22cc6345a57113d2ec24459aaabb85d85294e6084ac58ca72440da958ea14e29459aaa10a085204871221b44581b45397258c4888925c478930ee5d84886d11929cad4fc29c334ad0a49225089da562d62c64082b8de27eaa92b28c182539762562442ec6d295172fd2d))
(br 93
(br 153
(k 8 23 0xcb16626c2dd4b1273349e87f10e29c5f84d84dc932b4598a914e27cb3843a964f55310f13f32cb98ad0215192e62b42b9972ee87a5a1b4458b3136524ab8a788b13623206d19a244a50b95dd2d0634244494d1664385395a5f821d6716622d2706597e4b863c3a9352ca5f90f1ba30e2a44b9532ba658082b3853a1e528970b397e6084f4b49f17a0b3066891294870539824f97e2a51102269691211227c8512d4644b53d15a16ca712e12e5e88492712713ead9771526583c88915aa68dd2dd2f)
(br 148
(k 8 16 0x122122538bf16917a6085b85b85ea5e10e4f89b244a789b8fe1229f86d04fa5e25e48849c4ba5e369632fc182488bb9694bc1dc7f1661160cc25c752a253c21c4893e1114bc6d0a515a5f8b78c115a5bb1a2262445ac9f8a722297b3617e29e33ac68ba5a08717e4295d17224456810e9f94e09f182979172fcaa856a9e0a74fc5fa6a15a9ba5a2f44c42a4a532c3045485e92d1964c5595450f0428cb2dc10a2b8a917516c2dc410b720d2f0ad18225c4d98617e4985489310e26c5989f2f509)
(br 173
(k 7 17 0x53844919152528c10a730c9b94f4b49f86e8a927e1dc4983895a30c2dc9f1722cca689f8ba8008b096e465492ae9794d29d2712d14154c8c92709f19a10e8484fccb2a46e8b90872a65045c97326e968659272b42dc4f97a97a1e15a24c22624c8c95114a534ad43c4f84890e4fc4bd2717225c59a360ad12f11929c569134b46e96e4fd11)
(k 8 18 0x6b2dd4b10e9b8b484892d52c60a2e1229f861d172e21690dd0f4299525c421d2d4d460a4e0ad16e4b88b94e668978ad09792225e3f8549962eeab8aca224c52d2a252ca783044d92e244548b7016c6694e4481822d94e4c45295225c29c54966089335194b41125389723256898848a5a27ccb45c22e11e6594d1825b8b311727c4bc2485252f244ac94d0a94d4a749d3d053d274d509025aa4a2e2c6539822b44b5270a509b14a378750ae1968d896852996439533344982242043a9272e44942d93e112488cd0912b45d47945c2e487126a89092fc27ca18bf05c8dd4d55929a152a08c122e2b50f))))
(br 83
(br 153
(k 8 25 0x15a97a4e2cc424888ad152182334938a91722b52f0cc17e9793f19626c418a91669d8608961271bc6304d52f15257c2fc5493544c32cad27c2fc63172878608a6856c8b43c4f85f8a34fc2e4714ec9304fc574bc598931521525c90e4dc1363352f2a24245485f9723040b82b09f0fc2fc672ae2cc9baa613b22461c15c9d98202a59713e44a764f48c8ad56c56d9f15512243a5e2d25f843c8713b3055f0c153422422456ae2ab856860ae2bb8aa89f17c9584bc5f90a07f22c4299a528848c110908910a16d4908b32c8c93d15a2852f2560ad22454a6a2b6182a6a769384bd552323346084f9064acb30a92762fcba92719a4b4bb9532ae9884ac48895a222f84a92b27c5d50f4dcb7)
(br 158
(k 7 14 0x5545699a52c081256b789130456822d2f335170cd23c3045b84f27c3053f0af94a06f30c56cb70cd4bc5984ad693048905b92f182534912aea4845cad464244122608ad1669698d4a52705b88713e8b9630c119a9782541cd2f27625c9492228ca68a69829397e25a11720c938c155422e9388f13e4bd2b15758c49c95a7e524a9)
(k 8 16 0x2aa5a42b45a4ad89b8a92b48914a0912949f1612cd2d05a42fc9716693aaaa884882a46b13e9684189e13e5f8a314a1222e8953041466183f867d2d27d1715113b4b4bf2beb182fc6196518f17e20d3b554a982eaaaa4eaf84ab1a16e32d2f42427c2a4ad0bf16345c97a5a9f84ed2f4ac57c1422ca978b95a4891960b9224548ad4b44fc6742252f4b49d8cb244585090cb25a4fc2dc9112a2e4a506f127276152a88214892a65d465d374b4b71964255b0295654254d15d12f4ac6586515a0ad574509125a53109f0a0a5e244519132dc3b8950c312a16e5842926263d3b05b89f94d4bc51aca3784a94a13e2a45d4952ce20c933050f)))
(br 148
(k 8 19 0x4bc27d170a117a5b8938da12e2dc5a47742417a10aa793b2dc0c10752e52f12f2b45996e25eb784ecb7326b385a52f53c2445bcbf5dc4bca785dcc152d174b45249b95b12a2cc5c85b95b0b72cca909993e60a4e03b95a4ccaf88509a9b965425550c101fca307f27c28cc113f2fc2fc6b45ca993b2b6968a90c14cc4ed0958c2de5f888a664fc8ba5617a17a1869693e2944b4368a502c9371350bca10ee134a914d214b712a097aee9697e09395a5f84d2ca2544284a97a56d090969466085b8c108b8c3116304a314a0de30cc485b2a52d12a2622b4bd2e50f0b706593e2d25f89ba662ba2fc608a557c2e45fa9eaa99b1334ac2b53f011e9b92a549750951122950925a304276284b70be31e938959861964f9460a12dc870c3027cc116c212a7a9a49cb710e5f8568bf19621d6743c93)
(k 6 14 0x4d89a941276aa8b893e4c48d91929e2b417127d4d2ba5a4988cd1820be0c127c569552be5f94f2dd270225272625ba560ad0b621cbf0bf27c959374fc26a4ecbf12d24e24e9aaea0ad2dc9d99a172438baa6e59d0f))))))
(br 102
(br 103
(br 135
(br 95
(k 7 15 0x25a4ec24c44d3b14ea384992a1125085589d97724d5707531a276504368b614e618a08c358c27653af227649ade0498ee44c4ad1b2662dd411632040bb21d2d14229c55a5e45c226448994c444c24c770815fc2656d0891322b2508ab14e2263b97913535159312302bc9094942641844990e2243487925565)
(k 8 15 0x1022243dabe4b49d91726e25c4b4411565bc4182ec419322dc5582d92e12e30ca912a0722ca308810992262948316e06d20c8910e1064b4bb1dc4c44cc9a8870438ee4184cca95052d096a829281d52d5d44ec9992d17f1064b53546456c9a96f05496f2f2a09a12a61a56546c9302a4892821123b92610e618ab284ad01c455926398970650d210e378498b655ca90890ce4282d8851644d44ac4fd191194bd3b04d1651cc49aae09724ca9084a824282244390a50c498a92dc770b188712620d572663183388928415216c4cc7b1560c24189983a8ee4b95a284428b19170894ec898a93042b4c34b4a7))
(br 132
(k 8 16 0x932947f15229c25c7510625e48c2aa8c893093494a88a8a462aa5446904c8b1b423fa5a9f83d8b656851c7304487e418b710a164558991822fc4ec16e9d84baae4b4930931cc25a599574bc2a4aa9252a23495a9981fc2cc58c59a46aba8e16e9985b8a71570c129c3487951c55897132419160da13655ca78bf24a99a5616e594a384dc9325e0ee0ee33a6a495570d214a4281d449966a4a3614a20450565044afe0b630852aca10e2dc4d0870a5266a3966968b18a39662fc8b0968a38b65bca09512b4b28c11dc26c0e22249b11e9a855899504851230814bc5584b4919020ee4483881b8a0aaa5bc890925994a09326c99524bb)
(br 150
(br 153
(k 8 15 0x418b713d119102608134459761e4238ab14e4c8a926c0c12ec528850ea29c9b1162dc890bb0752620971d449b1222429c6912f0935fca3b5254829ca38b62ac4b8692648c95a132294294b6ad22ac5691314e0a52ed492325f822456c899892a48c95a29c5588b1065080b69e9650bb28e4dc891522369594a444348041a5e529715a44eca0b12448490d21e44d0650655544d84ed5522451d632563a81fc832844bc448a50e626c2a29295b0894dca9236464464bb2b4b3)
(k 8 18 0x992a4ad0ce09218c3f9060a90a916c65cab89a0b63c82d94a16416d2b51c4dc152adaae44cad46c46c52418d551064ac5b0fe4584083b91223c4584093225c1650ea3f91914a16c4d02d98225cab8731161d44284594a4482c2bd8852ca0fe98911232608b2102318464a494a3b9360179322d911019c83224772b40820b609a0942aad24dcc086129424d75224224792ccbb056d9f17f166898bf89a226b192526e3f89b856ab62b6aa8b48569635d41fc9959425eaaa7aab85682dab4843aae268438ea2b411967c4d6842cc3b1fc1fd7509329c2cc6181fd752b43751c2264f4ab8aba6e569490ad16429c3392e0fe4582b49904c95a5485397e092598ea10a5243c8a50a39364c8b32ed7b08b4ad3f))
(k 8 16 0x5b91107956414f5649359415a0972b45b06d46511111124222459192821662da561514441b53512b15a9b88ca7e53c53d7324d7b12313f0304852ec528448b319d8d1b5490464b32b64dca4a8e15244cad2841662a47512e1cc18b1e4a50595248c85288c93644836897264bb04b05b9523a8b61192921123b89192609551cbb94f2c6558bb8a3a6a54966264670645191c4b189507328e2cd2526e15227a8ca222323483b863132a19231371472224dd6f1792321b93524cad0b30bf2a650c91a8e2144d8970b212625cad05991655942ab82a2444790eabc821d2b2545049e95a14a28246455d4724649912119444a88d209755cb29192642b4499472a42cca388ca22c48548214c1132444599761654909728533))))
(br 93
(br 95
(br 135
(k 5 8 0x4b52f1562660da3985192608a14a3b95632c50d1751c4bc63)
(br 147
(k 7 13 0x9162c4c93308b93506c4fca894914915650d474b5bb06303521ccb12f07742c8509924c216dd91314e5252309108128c55852420a5a1b49994a09a4c8528ab16606c9302194e065524538024289685386d1dc3509321628ccb684146494a1a5a2ac8b855a261562cc2951752418c1c89132d87)
(k 8 18 0x222264ab04646d4fc448c126234a40a5e25c2b4b309112f232528971463b814f15d3f55c1412156d2b2a38cb2c625d2316d0a390aa48cb10e4f5170b30b348c2ac8724c22448c44d0b19644481087041132292449020f2228ac8b21969ea5e1122cc9315626642c1fcb3256216518ab0b690e19c4b8cb14e0814cd7f4bc6317b2825248d8b491325621c97a7e55c21c50d0b15624d471dc2c2b484991225e8c83aa9210e19c4b932458918599491331352f2262c69ea9e05942cb2843919122316b49120ea4f54914714618c292409234f49945c1025743aa920519122b481265514b411621c2945390a10e3ba5e0ee55859a4632c51c9309954509)))
(br 91
(k 8 20 0x46cc112d53c9b16f1028497f08c909091a669682da7a25a88936036a360794f52d10a4d89691252cad855c88936102968968b69998209b09b4b4aba8e2ca8d85389e86091228d2d2362ac91a664c4ad97a97855c9193146ca89692321823e84281c4374b48945c22c5e8a30b69382248b1fc106428a308991228cbd43c21422cbd1362044b8408b643c205090f21dc3691e08da7a3787f07709e91296a5e28ebc82248da925e51704d9124784494956c29d510b787f1bc9788f2b6a584bc8923699845a4e25a8792211943c9193725a4240aa9686d24e24c2c819c89464848ee0ee2d84490920445d112b402cab25e40e5494bc5950f2941e4bd14929c295190714244988c92312e244849512b4cb)
(k 8 20 0x850de12e22c4793f14618cbd0a481a9491bc16c8f1875d4bd0fe2944888b0ae0fe244ab48c17a2252f1162ac5689121c27e9192f30c0b088714aa39191654f5491875d4244574bc3f8ab1dc1161dc5e9592250b13205e83f92f16c51a9217a159120979754f5491496241fd5149c1364fc6f0ada92978528fe12d2b57546414e448204c114a8d82cc6f25e4948d89b2f4224ad2221221bccb0ab85397a448a31222942944495a9692e25a25c1123045696650c488a31360bd2322d89129cb68591bc8f0568da2049909924e0e24d8f28b849820ca51121d4089226379194bcbd1092324ac17a55c831463b90e2569985044bcbd196ad8c613f25a50489089464c30891195d5171325384b428ca9a2e051d6b4b436912438ab1dc08325a1b54151c9309732c998812b50f)))
(br 133
(k 8 16 0xad18615a3f85a5192c256452c98a2e1221471023a8539472b295917089244a3044947122538cb25c28c554910670eea38fe0de1466599f26644c25c8b2b53f2fc15a24451a7e5445e9560508892fc658ad4fc459570bf1964b883266599370c30750c10aa8ea4b9861520ce659660ce4483a8a39962c8af93f2b456425cad0ad05b132a38a330d2f0ad0b09964b4c324a3044592209e9594e082089584a8932132b4856853ac218b6d4196ceac21552652d2cab480f84a8cb0ec55ab228e245134f4564968aa93d12d5845698d2652f0245590a751d2d1692e659456a262545a5515d40b49324b45ea8e3384ad2d12a24c5eb3232c2cc4b52b56461c898cb2b44b432c10a3b94e4c8bd1d53106d0892b4958304bda5a4c98d266245252fd27)
(br 83
(br 101
(k 8 18 0xa9051a462a448d61262568989590675253522e2329789d84594a2cc34ae29384b463c2652d48c48c8b0ce2c24653b15f099564911614d52726e24e2325a4ad1522451755443c43c9d852a5e4a84a8ad2fca983a91621e488569522cc48c5293126e43cb74cc4ec5e89f8b312e9793727a45cb184644ca7a0ee1fc910b71231fcad15517c87a4ead88b898857c2907515a4c9314f4ac8a113352427a3f93f11e54a4e24e84aa211628c4b8528388772c612c438ab4fc21c5b09309730d7b0b715148c4991693849cc322659ca9a964dc2944b88f0ce23256d2d12752c378549274fd171370b726224c8b27e9984a80ceb28c2634a513f17c3488c89925c1c4508692f425a4984b9862dca943c4f418621c498ea2548c82f9422952712712c585332cd47)
(br 95
(k 8 18 0x59d3b246938bd0a34ac5e52f12745c2849d9252d20b64ed2723214225c3993f55c464691231862ad0905b24c25c848850e6284498938b6a491106f11712758c2629388a618a50c32dc16c5ba121ac4b4730672ac4385b8ab43c498ee0ce1460b60ceb198624c43a4e0b60ce938a34b40ae21c5f2620e6232339128797aa38b184f5630f62dc5a45b10e9384fc870ab4252f12745c8b075034897245270922b409322d2727e44856b125e43049921e1232623052727e4ac6050f1368c867c3495a43d0914727e09fa8e4ac752243090906911225d0f10f10f51ca12f533)
(k 7 17 0x26a48c4bd3b13b1220bd1323a8a94b41dc7f5544ec4995a4ad27045ca34b4b182444bc6713d1325488f0752549703b0bda5e122378ee4ac4bc9522e4ec4791225a2c22254948c06925c3389e14619c6f25623cbd0bd077132488a30b22a49598293854850820d4126244c8b9252f42624294117a4a93b224224ad0bd15a4fd2d1315842f42552f0bd63c2c84aa765851943c0ea13525ebd94b11eb483704b8ce126548b69384985b2dc958832cd47)))
(k 7 15 0x598ad18f43c3788309705ea4646527044af210925c44d272cc4c85a53516c8c95a24e958a992729263c9109f93108ea38ab2a60b70bd3b1790b65049713549d0f2fc21e3f84d0de3882364b5530b6a3643ca18cb51cbf16e0ad32c528b4a1256d2721c43d37)))))
(br 132
(br 93
(br 101
(k 8 18 0x93894b3e166998ca2523b8ad0de539374bc4996b2a625c0b633e9989985325c22d231ba9789793321c03e52a262d6266979231ba9383b8949a29b84baa25b83664fa662669f9512fc44c29c2dc61c3b93716e4f88329417cc50a513eada5e0964b85284192eb58931ba8784fd7b07f4dc1fd8d10e1244b816d2f2364fc9b8372ceb484bc872325d4295131a24dd3312f13f44c9984196e25d0f043843a6e43c9325e29430881152544ad0a513e25c2950f2fc1043f8c38b65444b92308995a9b90f264cf)
(br 94
(br 135
(k 7 19 0x15b1866893e2a456851ca315612928c17d2f34443817cc5194928a990609f09e68854d2f5fc24cb71064948909ba4e0fa20c3a86521cad25c31422408e3287708952cc527c0be4b89798a518a915a9f84b8a327e112569411064785d4890c2a68c1097b0a17550c21c0de2dc27aea0be21c251244181aa5a9789f952214479120de204c113f0ad03721c5b88313f30c8917430ca30938c31129792e538dd)
(k 8 16 0x86568a6a3251861a962242cc6e88921c11a40851ab21ba6a46111226a524948ba24896a2625e352448a918756c1dc6b08f44c184a325608f4d5712322da4e28628d3729c4884a45a4911491ac96848af609f29e9492328299a6e1ba438918b60c551c919460f229a4cca3a9e5bc538dd14f2b447a4e0a18a32565e5690c116c504ac91b24e918bc9655354712d17948c4d8a7051b1e5e5691793042464d8a915a27c538b606b10a4b90e0f2134bc8ad5353314729a18a9188306f05d13e6084d8c52a64b8bc9472a691a66b78dd14d05f0688be1f4a688f15a29d7f256b484489b3042242241bc97244548794b5294bcb7))
(br 150
(br 135
(br 148
(k 7 13 0x2ea18a28e9790a18a1dcb992e17e6093f0ad2941f8528ad33c33d6105195a2fc930970c527c4bc28c9798a3b89798208220ca908923c49820c7709728c20ca92b45fad615a15ab089799e0eeb588f12f2d65f85b8cf0a727d7516117e628ad8a324e2dcaa8979131469b9333445b)
(k 8 20 0x56cb2819ea0a8eb38439432fc899750a3a82ac8a396754c50d6f1412a6999370cf08753c99830c5fad223c6796b27e2d251a8e2d6aca6a0bf0b65284288d1472fc9f0bf2442fcb095b3041868c8e217e458ad9521530912c2ad94e2a4770a520c51c8f0a93441324f8a51522dc9b8608ee6783b84b99e568dd1a11ba1a2ad8345475d429c5f9320c329c6e8d120c0ee5691307720c9b8d133c316538712e60fc6e8d115a25c56ca38b69991212e11324ead9370ad51ca707733c478dd1d42b6d284d09a89a5047110a1a2178428448e394a3746121c54ca18855bc171185474dc04f8be13e5290e3044d0876e44fc7715b0c350421c61a862e65b5470c8a8251da55ad653152f))
(br 103
(k 7 18 0x3b97e232116494b38576952f12e2dc1329790e08a1343f0b72ce898438451a2428b383ba5e9b84189915a305b104f89a194598dd1a21374bca50612b56913724c51c2942fc4d90e2cd2f15a2264993712f0608be524bf26e34456ace0b34bd254cc13628e5dc26cb75ec4f8d11669792b16f2529b96307524a9f851ca4a5e58c4d5235d44bc1793f17726ec0a2614715a56c59a5e998a397d32625c4cd252fc5b)
(k 8 16 0x2052f1495644a4ad98a2ac63cbe9864d456caaa469382929784d2862c6baa4e12f1348712226c9ba8e539330891131464289b8518970b6246488a515214e594c129624616d774bd4707908f21c10abf94b326518bba2609715a6888b0ee6345485688b152214a54bc23d234a413605b204428893045484498a12e688ad1ba9789314f2d29ba665b8a38c784f96621c429934bcbb8a3b0612b6d458d6748c082a388f126b785186e25e4949f8b625e488584a194113eb380b65290e14a4289708548c135154609231344294e24621cc1a8e978ab12699842842afe2945983b94e2868988b4a4bf)))
(br 73
(k 7 15 0x12e67867ace19e5b94b14609f3143b88f43c5acb397e0bf4ccc496b2ea16d13e9a95b46caa86eaa231a928d095b464a6a8e16e4942dc7129a56d2713323617e46cb5a7e52ca1833d1b2469b867a3213f2baaa91b29650c4f96f49417e8d93718a28ca5a6a0852fd275242ee146a38a3a2652d3f0438fe0fe5f85fa662b22d8a396711b4fd1333c0b72aa3b841116949331323142fc494ad4d50f10f22656c5f92549d73)
(br 66
(br 164
(k 7 20 0x1469180235271dd6111620432a8e0cacd94e9789391e14e1dc9712f53c16e21d271464f8bd84fa664d84d8b789b29c97a6e1472d29793511e2dc2344fd3316e4dd1b11348ccf1ba09391b4d54727e26ab696b07714a315230cf2d6c380b628cc99432264481254714a59d6527c10ebc98a18c19e51c52aca244814bc1344c8c522cbf)
(k 8 22 0x4a44fd2710e46c0b61dca70c51ba5b85b8f20b62569799ebd84ac8997f5ec5389f1565f83c9131270e23b8628bf2241dc448c60892dc678bf10e1c48b18b204464949820b64643188b26425cd15a451c1dcc51a22045486296e374374a528c29c29c9f0cf29e0a39350ccc193e18c5fca54bcbf1520bf51c9b14d13533c2fd2f2a69f8dd0899524645194d12e2fcd14cc4d44cc978a725616e21c770388894d48b2ba544c50a74642254d0538c52264f97e25e4684f99e2826085b85193e29c609590c12345fa5214d08ca5e9994e4a43892b28220ca50c11132249a952106478449350891529f8b692e2348c9a23750f))
(k 6 15 0x9182d83798227e6297e26a5b94108d04f865125294468912fc5b89b08931547152978b0ab62369b854849060a5e4dc5b0a52fccf))))))
(br 84
(k 8 20 0x4a40fe4bc0b694abe264a492b29c49853a6e2c651c951a2252598948b721c28c4a8d125c2c69493e9389584acc094e14729d2d12a5cc58496aca1374a5514fcbb8d143c48c25c9988f09716e3753743cc68b310f1332b43b84cc555234a49792d27e374a48b349ca732c21c2cc43a7e12d10e87ad648c2463c93746c24c8da4a2363165b88d996ab8b284b4970b34cd472760892661fc4390a1dc55861a5a55c4ccc143c2cc4395711e25c5389b2b44fd490c31372644288f16622ccb09b84ed0f0d62d98622c398c109b46c9993e9784cc87133252a389f2c65557504386592d43c26c438da618c12c61e4ab9331332dd670b388da8e26ebd8b71fc10e569471822dc51d1b0cb27d3305689f0f62d814e978b6504890fe0b6659630aa9969b84a4ad21c5bc770851966884996e16e58c9b95b26651cab05b3050f44ccf)
(br 89
(k 5 13 0xa392b09f09715626646a8e48c4a98a1fc27c932fc13351c4b52926e4487112a204b710614749ca7)
(br 97
(k 6 17 0x4a44fc08521e16c44aca1369685d4bc52d130ee081174a309711e28cbd05e9124ec555270ee26c958b72924aa8e10a27e51d3b0654b4224bd4a449c1fc9f56ca7)
(br 95
(k 8 18 0x55a1e21e5bd4716549c9188792f17944c0d297822642a5e4ac4989751c4b50f4ccaf8a389992229a4bd0f2569d8a39131334bcb1a462aa246c9848d472aaaf92b25a9394e12210210a8792d0ee25a4885b29c7f10f10a51c16c25c878b75cc4956524c22644a5a14d2dca3a5e09f21e2ba9f94716c4fca3ac613ea689d9555e4a7052d4727687855ac61260f653a7e3f84493b1134b457ca749d290a484551c5e52b31e2542d24293e1dc57c5952f12b4ec9186449111327cb192f04f9463783793b19c4acab51c2be25ea393e2ce95a669f899892a8e4bc12296a524ac49a4e14e08d4b4a30bb93b2262d9272324981a4454bc604504852ac4b52543cc513f15612644c51d3b0da58c9f0fe28e8d89189f9261164a5334ac2c69689d88114a12ea3a6655c5dc9d83d94e4949343ccf)
(k 6 15 0xb713e087a5e24c4d8993140e6a393e59c4f08310a5289588c9133145d1470ba44cb19572562260ba13ca38974ed0f29c25e628a393e2088f0ab23648c13e878731068988f097a76538972ce58c6b))))))
(br 135
(br 96
(br 103
(k 8 18 0x6181eca7186ba8930932825c810ac088b0854fc9994e08b25c5bca72dc464a528e18b25653ad21a94dc30c30d19694bba5a27610a5392a5cc282b79331194b4b90a09c560cb994755d2f0a90a0b022aa9689689d952605611764482d8671dc4c585129276b9a260611169d89d92e18c3580b6a0827a76b784a53b25c22c2f24c29c4f89704b93e1125391629428e2dc5b12e49a5a1161dc4995611614e0bc9308b14e1fc1747b12e4a4b90c612689825c2d9265dcb714a27655cb39471131dc5399313e5590a12d2aebb98b15724ca19132ecbf)
(br 93
(k 8 14 0x56c4788caea17e1695051321428e4947731428251aa2141604a892602a52951c9312912927c4298a2fc97ae61772dc1dcbf2a624aa3862a2e0ab17e42a5e24e4785485f8c3214a71bab285055312926e44cc514f45c22e518a7a525c84cd1918a14eb08a083594e2a45c9192144a48c97711e2a4898ee0b9186b688f2ee2d9374bc6e8948948a324e4cc8993e13e16c6314724c178a7a2e5fa5a11222c429433424cc13314694a5eba8dd10614620c8f1471a94a498a261e4bd)
(br 95
(k 8 21 0x4bc9d91925a27c5592708b10a2761134ec850ae2a6c78f62ac23229c16d2d4ec4b5531776dcb385ba4e4982f8a7053aea4b53b15649d4708525a97a660f62dc4992d04294e22497a8e3f82da2e0a393327c29c7b1751550da1785b2dd3b051a8e2dd2d07712a5285583e96e27612a5382ea278914ecb70a71845dd8109f25c5b14f15651c89a9a49a520a386b27c40a5a25eab849ca325629ab99632a650c9783f06611617d330a616e35a7612c1dc5709d88b2dc6305b8a72144b427c854a42dc278a752c2142f0a712916c3d09f14e4949724e498a095108b4b44b52945c10a9492d049a4e4a561129544215412acc5)
(k 7 15 0x27c2d65484a9131464f92631a368b4825e989275a5651261129d92531a2aa50407b224952d24bc5197a059c955ad191520962dc8911928d654a4099106a3a32968594b70a94ec5189692651c40ac22ca5ad2b29c4ec4a8a30358954a4b905b94e17250cb391b11e5cc20a8e4b45185cc9d9724985d22551))))
(br 150
(br 60
(k 8 19 0x54c2dc438a389726eacab610e0e21472f55b22626a9b9120b626ad231e8c842844c5188e22c4b9125c813527c2d9724488d03785b2e55b12224c6d1320c21124ac5b2940e210628c6049321c50c9ba4e53c970a312f25ca518b64c03f24c975dc2951331425c2949f1134dccb14718f10252809a9a9124384992e2cac997e0b9122438631264dc10e5193725cbb95308108921c4994a1125484383b97e1c42565c91217e4782d22f82fab2b2843912688cb26e4f84d45952f252b583303b9a2268134872fc9b9562ea28d174fc22663ca905f29415227c8728255c21c9714144c8b97217e228438a89a29b889996678dd)
(br 54
(br 67
(k 8 20 0x13f2324ac50c8c89714126a4995a11e25e0b6a395a15aa08ab22ead823c9594f4fc850ad4c4528c69292325449f14708927c4d0932264c4b705b91244c8c8711dc0931644c95a03b2b4958d6056afe11c5b2242f85c8990c42a47712b1344299e12e2e44885c94a1844d4930cf1dc2c8449521344790610a2dc262a3946152558990311062dc3b8ad33c27e5695315259c4ca2e2ee2143792e16e269a211210a4f84492e09325c16c9f10a9484f8b214a5c98a26619e51c899334d4a194f181147226aca7e5dc4bcb2ac2172a88a895319e34425c89089132b4a820e68b85283997244d292625f8dd)
(k 8 17 0x13e1865dc971772944cd5b1ba1866782d9430ee9f815a4b88d16c63ca505b2a45d05c8a95046289997327e948b093f2ae8cba20b61813144f8a919e949713324fc4a44f0a08d64c8c0a32d2856d530ad30ca1a6e18605b30c5f29e0be314448b927c16c9589723c988c18c30e68b82d8c326e178529372dc224264d111e12e5688a374a305b42d9590c69f8be4c45585289f08f1262d8a3a522e47305c8b5b1e4f84f8c645c558a3926bb8679170bc16d2729e5f8688b299e5bc2d867a521754a537094aa64fca18b929e9a81129bad23749f98a2d24dc2dd294cd13))
(br 72
(k 8 21 0xad84fd2f2c229e0c652ad614e16e2fc56444d9327c5588b2946cd7535a23c5903302d94ab59755a451c27ca506429c2262d94a1ca5254428e4dd5b08993e28c568ad91e2fc5386294a94889a660ca1dc2d8bf0ba2ac528bd0bf2b453c8f0ad29d6902dad217ac990644852856da1564a893214e23656c9f8438a320c478ad1374cc891320b65295214a152ad8752a218a4f84391e113224bf13228e9f8528b712f27e9b8528c55ac5acbf15b545295dc266bb8a78559a21a25690e1063585d09f08124cbf07708306f34462875112148991025185a43b97713c569270d613e5f8724b8dd)
(br 66
(k 8 22 0x538a507228c204688b926425c25da12621451909997e2e40c46b1a20dd21cbd04649721cbb8558d6374c50689122e46e946c084b8890ab59cbb89897e132678dd5442042e429c33cbf2ca4c44b865204990c6374448b685290e4f8358ee05f89a27c993442fc264b290e344388979721164498a2d65e8448bf14a2e83b82fc9912e464948c53445e86e90251ad20ab1832e48b97e1722fc89051b068c810e5951924e374a5169314d48bd08119e5bcad972978458d11462f529054cbf54494b5a12f56c2e5290a34c46e8cf5d42322e44cbb227e4489494a3743142e5510995049b975252b485c8ba14e2fc3445c92e374a359c204538978872fc20c5c8a52ae46d470b94a4658449a210e5eab2308264958731314cc4186b29c26e28c890894fcd10b933c59ca505b05526e97996374a90a515216e5849aa6637498854d2f14f4ccbaa522826280c563cb72244393f04094e528cf56d13)
(k 7 16 0x2f63c44cb711e14e62c2dc8321c22e2dc2f0b094e43ab61510de44c999770ac2b2538b920d3709f10445c51c9b843ace998439322523b8cb33c29c67833d331060fc870cf11e20c5b13519e9b8a2146174344679374cc208cb11e20c4c8be0411590a327c8962c4bccf0cf26454c684cf44c14e5842fa5e99a7e041933225410be10e67828aa22b24cd470874dd3102a93e20c9b8b710e528dd)))))
(k 8 19 0x5688b84c97e322c1853ca32ce44849ab2ab84f88b84f8da146499326580da18a44926b9a522521e4bd1ba126089a5eab98b22e4cc95a82282aa8499594c4504b28b2a7e42897ae61269486785b9791e44fc55094a7e0f2999270794940f89f8aa2d889a6e2c2c384983a96e20c9289f46c45c8b32c17c4486d2ee33c3c88b88b8ee10e67aae0cf4d5730cf1732e4930a3262658b295b12732d4b1baa882b656aca2e4316132c393f236b2844a661b41545390623c5c8dd2144fc56c989065544c5510874d41e423c898a71dc5b19e14e0a3226a096e45c9a95308533d8b0dd24c21c47932ab8b28b2aa21e4b0a520994c4948cf060d4744c399932ce24ca58948b75cc51c67a6613e45ca35e45043c95113268494894b16236998834dc146a893f1064cca183ca262d996b48a88a891214e224478832a22f8dd2f4a91790b3a6a22e9b9335a432c2f8bd0da2e668a5237575)))
(br 93
(br 96
(br 107
(k 4 9 0x20c4684188926c2249110a1124b8a6a322e413499)
(k 8 21 0x48c5042ae3b96e4ac4fa6e2269f8b92ce52c4f452ca78cf09b27c4b53d4dd1101dc3711a3022aeb493113d444524a3a5a1374f4bd0892141e49199e5b85187929a6dc898a4ace54d33018d3308b44c6196e4f8c09490395a4488cf1322b844c6526e3f9369786189e89e99e2344884d9522e89ea9619e3c89906d04d89e9793e1361f4448bd11a58c419468b83c8cf022ccf4bc4bd1129625e428b717a17a359361722f4a325c9381654bc7707914a8b83f13e5b94b0a4896a325b8978ee2684bd1725c4bc3c8911562648990a1692dc95a4e09f4dc933140e654d4b08312752c970c993e28c45a5e5981b455d3f226428b3889855a7e33c8515c4b8918a69572ca42a4e28e02246f172a8a5a4bc214cf2caa48a48a990a2cd410b94c451d2527a8b845c9f0a308527c4512e13e114cf0cf03f90a2295624610a528a35341bcb31dc59c5354714d49c9312f0a31dc51d3f0cf25c262a4a2e13351d13444bf))
(br 150
(br 107
(k 5 13 0xda5f93d0524895449e9475a4439770ad1462ac43ab64dc226a09370da27aa4a5e1461b4658a48ee4b8cf)
(br 103
(k 8 16 0x214890439572a23c8972e458c27ca50265f821cb92cc25cd1147264568a90254dc1524448722e26e8985989b17f214b898d4bc51d3d07505d04d1263a97215c134990ca09a2e489113234224a51e47f0b914f2fc8986e16621ca49352c62d221d370b30430e630c5990e136468658d114a29e5c85c9123c9374bc4bc4dd691ac1e456c9793321c5653722e292b1b0618721cab96303a8415b45a4c8ac6246a192b51c2e48c95953cbf1410872669793744c6d)
(k 8 19 0x56c17236a9e4f42e47f04c8da196134b92924c49f0a30438a31fc56d2f634850892a413e4bc8892e097224528cb524918a92442223f88507f1e497aae296196264a31662c64f84ba5e3789184d8a50c325d2f22e0854bc568bd14a4483143f94a2145e8f21a25481864492b22625ca1ad24c537045cad9133441dc4512e21c4d9122045e8a51414c4919462a625e27c5041e52f5bc1cad21643154912b2a45a4a50cc84391297947292146525171521175c53756c5243ca464896e0b906d1fc55a460ab15a26c5189112663d2322414622a5e25e25eb492524e5285a46d2cc166b48a3a4eb7853d2f59432c89a7a13d1172cd8d039a2e53d6964c14648c854c4bf16908914a2dc115233260ea16471065b1a5255b14727a55ca795b5dd2f1664c533)))
(k 8 22 0x2469e94b16911117a44a2e0f2cc8659320932644497e1322d25fa4e1352dc8885b94f48c9f899564444d7018a2489b1964b86d45c2fd271121125b89b9aea489b8cb14625e56c17a56856a5615acda6e1261dd7909ba8e4c4cb2dc26d63009e2f4891bc4987f2dc871662b213744ca393510a4bc88a6625e2223683caa22929e8439472c64bc7f15d4cc5049a9252924bcb193d605570a3a8256ca994f2624fcd08a881fd412642feb2a6aac855d7f22266cad96322645d8b1350dea48b192b06f2221e4aba8e45d8307913714951c9fa26ba8cd86890a4441dc5b9969785b5472924c4b794f0794bc1fd374cc2925d432c991243c9331574ad3d09317255ad2678a392b16945c91a4e35ca9)))
(k 8 19 0x14722e48c464b90a355c4bc9192722e13e6b88b927294244222629261652224b43b8932326293e1bd4704443b93e35c9598a2553d0a31fc5c97e12710a4cd470fe244ab12f22259846444d490938ee464d70bf4444b89310a629712dc61855845cbf1645482592a4bc16c17944c9b22e4f46289e916b489505322661c3b97e28e28e8992f4cc9f15d13e2e4d713d0c535c30d2f2f655c9702d23b9362545c8bf12d25c16c36a2e4cc6b93e05a35c4b02647727a35c9f164bd9571cc22612e978092899364f462a6e0f28b8951ae4f8bf1fccf))))))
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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H2_R1_H3_R1.H3 := by
  intro c p hlo hhi w0 w1 w2 w3 w4 hr hb hs h3 h16
  have h1 : 107 ≤ p := hlo
  have h2 : p ≤ 107 := hhi
  have hc : p = 106 + 1 := by omega
  subst hc
  exact one_case (by decide) closed106 (fact_or (redAt hr) (redAt w4)) (fact_or (fact_or (fact_or (fact_or (blueAt hb) (blueAt w0)) (blueAt w1)) (blueAt w2)) (blueAt w3)) hs h3 h16

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H2_R1_H3_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H2_R1_H3_R1.H3 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H2_R1_H3_R1_H3.result
