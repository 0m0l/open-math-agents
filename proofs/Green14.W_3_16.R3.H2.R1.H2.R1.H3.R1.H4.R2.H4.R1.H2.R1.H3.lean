import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R2.H4.R1.H2.R1.H3`: the innermost unequal reflection pair
is p = 104, the pairs inside p are folded, and 2 more cell(s) are fixed.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
The reflection step (`foldM`) reverses every lane.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H2_R1_H3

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
theorem closed103 : ClosedState 104 238 ((Nat.shiftLeft 1 103), (Nat.lor (Nat.lor (Nat.shiftLeft 1 134) (Nat.shiftLeft 1 113)) (Nat.shiftLeft 1 117))) :=
(br 115
(br 99
(br 137
(br 136
(br 114
(k 6 15 0x1174d42d29a91951415648a524745453716b4e427521083028c4294218c4a9512ac64cc514c1c4599472a23156b0b350cbd88f4cc14a4d94d062a66344b3062ab2166a191764c45cab0b330d4b)
(br 105
(k 6 17 0xad1d49e8a30448a625c3987f0a11ac3b93d2ac2b4488972e42b4518b60b92b57b007319c43972224488d6b594a2cc2d6144750ba0f20ecad26c06b4d56b3161515acb3af6648a4856956484b5)
(br 147
(br 102
(k 7 16 0x1250af0c21722989113a3149315a24a51814cb903c992309360a6998b10389424e44d83c95a558194489722ac0f2559421565ad2b09113e4989595e15a314b11432f2214509a12ea2bc1c493162648488c916251a2e0e9296518b1172172498de11e2ac50c478d6154b5)
(k 8 24 0x1e424cb50aa15620c294b91466089b0a334424ca2a4a0b5a56254530d622e308254851822ac910ab5144cd390958c9254b51353442d42ac6898226d491470835ac1b8910d64bc214b90c21bc528b50c109f2d41ac5a89b23e2ac478a50f23048524c1e43788f2cc5884a94624a748d15745d00e61ac532acc514623c0ab01acaa8ea2554311e28d5d0a8ad62ba559474ac530c260942060926628952944d8b304293926cb91d2166304c90c1344256498c92d46d03a5510c628c910c926c2cc22e3c936136a8a8a12b2456309c8d66086284cc4f8971410be3198328e1ac9293715d47cc114cab048a922a25996a56895813705523cb9122378a54ac258c112b1845a9265bc979430c128c1c4628c12ac2e4309363449d))
(k 8 25 0x6687489a8669723a4b68e21d2ae89ea562664ead618c26651c3386b73cc997f1fc2de3a46b2c628cb68b62cc2ee5a459a6616c4199309eb0e474c98d66289a8e925618614a14211d284b94d5771d25b4284cd16a2bc9308eaee3a4588af19aa199304a926398748b11825185c851a86598bb8b111706f23c274608812d493093182a187332662a9601541b8ba1d43f942609251330af4742d29982663143c9171754304f48323a42a6a1942884cd3d23a4e475284c1146294388a613920c8b93a24415e5081a56930c4e4a324a45c4899a2d40d2244509351123892a2ccab0c30b958c928a48c315e4754b1630a619a3098a4d8e1))))
(br 116
(k 8 22 0x1b12322d66694323a4a42748e8bd484172908ce232ac85ac969832929389a8455272721b35252d52c5bc59aa60d6e59bb53c1290d68aa96cd88e8bd4840d693b16296878b393728e15ab792d0e620c3150f4ec5049092d22a4755d11d25a53d5b0ad25a484bf9670b353c24d154ac6f05b09615e4ac9329e70c3996314c3049584e493975504a7a3252c668a2a524742bc1ad271624ac314b7a1e9684684f9270d625641895a325891d4547d03ea4e15149c9c893a5a43d4b14b06b544b907d12d13a59a7626a9084692721e66852c6312d2343f858a324d55b031083274066ae2b5aa29397a2b62ccaf02bccd1260c9534ae9664b44e83e92d2c4274bd49c2f5214ad2516f09a8ae9474ec3f9532ceb794348446430e588ad2351514f25a15e2348ea420b30d690a6a50d4b02da7627666af6146ad8468cd12f4649a9214acc3)
(br 96
(br 105
(k 7 20 0x2d6528b5a6a3585a8754ec418891220518963e91f102224528910ce1fc4f84191e1dc20cc30c591e5544ed1f16c0fa2245b13b28d6706485b16a20425c8907d20d6b1221fc4bca3097a2abd8d60ee102449565685ad6f08f4ec26a2e89aa7651c28c4ed3528e2597a11512c9094750411e0ae438d627c1acc306b12ca504d56f041a6a9c93d1ac8a8b3896648488892aca1)
(br 97
(k 8 25 0x4b8812d2112588bd0a0a722e42aca104705d12b2f4528a31261f44b8b913a2053906b15644a6a29625c3c92a3889c96f12a1069993d524968a5a3a0d60d620c4394225c631ca45428223c95aa23f8588a18952f450c52c952563f83f8bd1540d62a8971561422962ad431e41c4b90894941724ea7211e3fa6a04cd5928ea1a3a2c44085582e94b1622f44ba8628c2e48f4d4634840768789992f11e51d2b13b66c21e95b162724acd2993302bd95d13b12b56453456454d3b4bd7b0815051504e94a5c88a8a328e2d82850f14a55872ab68c8e1)
(br 85
(k 8 22 0x4b422a528388794d43191d4e44d4a8ab221e0d21f421e528e526a929154e4a112707113e2994b52412e3e88e8a608a14c3988a92e2044e94a8c81d45291914d210852825243e8568be8b8484a1050839a72274754d4464b10248fa4090623a0d2a082e9420a624c9082822a8930e611c388a69992f1271f47505d026649c752849695129a564534d4589492328b82f9024488e9432d422a0814d4294b787d282b58a0a5a2828ea722d69082049313e484671415fc5309ea6a5649d94d23a4b48781122985f4cc4f9712a65244e52125a52c93a8221e35a86159174474692d60a1a5aa09152fa40849943534b51430a50a1a669a975093a72a0959162298a1a9a8c849cae8be08ea82908a66bca6a2e11d1cc41a5e62833851a4e688e1)
(k 8 18 0x72877092a6a53450c20411d0f22a154628298c51d56b5046b03598a2d82e53947423a35816d4b5049a85a8b58d6929174842842d6455411aca49924644e44e45252f504bf96b05b494465272c64cca5ab609d2e46481fca122e1f44943692a528b51250a89271c5395ac3565ed1908ca4aa8847a72bf8272998a65fc8a92128e4745a9173145049a89a94d2828c892a3a26a484a398a3385ed1524a4d48ea5e9592622a48449d3504844b0b68c9512864b53b0689351f4a88938a123a45468a8202a95a2289c8fa3452509285b12ead8a11268c85682b4454948f2421a21f48e94d0d108a21e3947d2940d1525274d4454bd0ea4846492a35818d272328b85acad05295a4086890e06b324b58b10fa1d41d91224c0d63e87311227c5e80d6a0ad6464ad9023243a92a23c0ea8e8c917a21ca114c1c48c84ed190aa3e81f56b1354ec9507508a8fa9d9421191f45b08ca768b85320ca3))))
(br 86
(br 100
(k 8 20 0x53025aa1919504286669454d497a1e5ec6b06b53c43d3b14105511a4b4505514ed1522e076998334389351aca788d26611a8a91752c24aa5a4e1512b249d150cd05bd531295249594b4543348554450c978a5ace57a4a58c2045048511e8b89a8f205190292a5a14125a948a0aca52ca2866a723e88a828242aa2272454af494184cd1411f410a40a5a26a1f4a492d1e50f26c5a8494272a8a82254851394b4469490a308552c2823c9360b12152b49c272938da09591e9396a16d4945a92712726d15050499a762769292f1368aa3259818c18c6b56c51d9b0af12e56c3388f1069798b1450ada5ea09552a24dca393318d1454e44e5514d4136b3af625ab0ad606126a4d98b06126a604b087156d4d1351350c2508714945ac59c4d89724ead94f2f623e258a7897af609715eb3a7235ae211e6448a97b2e2504a8847ac216123d2f4ecd3)
(br 92
(k 7 17 0xc209a8c22d9024795b1220d65789708f0bd1395042507611aaa92d23e4d9a652c11e69a6650c20c699430d31ac5548f8c304fa32a08618bd1a62448f961125042aa2618408c2275414e49b43c4a4cd19b22e56cc591f04795534d6b12550c50469a5222ea589a9254ad27)
(k 8 20 0x25e4d4102ae9351b4a087f0660ae5180c25189728449c27259d2f29e49ca3942b58505990c24d8d61275ac9a98b09b5ec4b12516c05625c564a30fe136978518fa5082f88203b284790a32053b2f41122821f44cca3184505512f49115614305151750d2707d5849d92b22a07d334309172b297925055a4a7280c69699a4bc4691528c1129a87f1ca6196226c2c69a8792c25c440844a5e2c47288a92250cbd023cbd1221422992f59c225710914d455a72948122b3a522ce509492d42724bca68ab2824884ecd31250bd2a68a9430f245c4e8610fa4d88ba560f26188b9ca14a59892872917314ab28430ccd0a0a4e07d24a20ca3186504949510ab4cc2ad2728e668628ab454244bd2c519)))
(br 81
(br 104
(k 6 13 0x3940e53922e47c9b9412961921664945284d8953243ea5a2721f4488b21224d54d2c624a4fa4e26e2c45c527454102358a8b121caae91d0599ca9c94115652d43)
(br 89
(k 7 16 0x810e50da508a512249c2846f29623a0d63688e8c2a083794158408512d3b4cc2323596b29e39496a861194ec4888527214b23499a522ce1a69d8854b41bd4110f4f42451d1394d41225346152525143143244b5a2e64921)
(k 8 23 0x45047184c92348e95d0915048c896a2e1f44a9364847289d14a2ce12501acd359ca282ca1e49c61034d251851f2aa12221e92a8608e8b93604da5e4e4a19021363886f0da1cc21c358ea1024184394a299922823e81c43e936478792425e8c31562c402bccd272a094f26e47c8b99225e8a9272524642c52123a358669214ec1354e521252618e503086f2de11f5747d4e420d4308ea72272908b10c94bc4d5291154645058b1ac48469869a7624e50c2b06b10e1d8648a6928a285d4d32ce9c8e51331ca21c3790f4ec49c4b56c4849c8a8992a597a11d3248c866a8210f4bca593d26e4749c94324e21e9a850c66992a088c9390eaae97a0348612f44390617a488752524747d11945c0bd4946123a45d2102b8871431644788d0fa1d4bd2524743698622e7293612121e0ce9c849935464cd2aca1)))
(br 146
(k 8 20 0x13908789d19a33211a48a429a8958912c4b929a2c28e82049685793509b33496a425c915139081335275047285c8be89094aa094d23a5a872a52018aa2a08b88a1a6a28a136668b4a7a54493a82578a58b311a56c6726615b102a0951162968a89274544ac5794b12a949920e5272454b32661cab391f13949c10272a8614cd11c22422ea4642345744d93a908908bd24427295a66142274464909366684f8a54b4b91ca0ba8bd0454545294b26d510ce6486483345293328444a425a8b10a3830a569089108a4b48e8b5042a4e0c22144893323aa88673247296609c9214ac0b6939664b4b91ca1626485ca762f4830958a3aa22829c8295335d52125213b485190909422429c99a256969860369724ec3085b0e21f44489f0142b78da3a9362cd4709f2d41244ecb517a9c81acbd2447284d8b3a76649a63848f)
(k 6 16 0x66cc928e4d4299392d6232aea4e4d8c32660a126d1525622a252619621861672842f48314726c1221e4bd25a504b3a72b58528b6136172528834ec1d56306b2ce4ecc90648b65986493b2d4d3)))))))
(br 135
(br 89
(br 116
(k 6 11 0x20d2527615a30a8615a475190552e41025891a24e234272a188d22a308215251bc0f6938a625a8c9921673248b0a1893504c5)
(br 111
(k 3 4 0x8f8bb4ecb9)
(br 86
(k 7 18 0xa14444bc16a989352324442d5391411f42d496a4a25e8a88a92d45d2b14602a91a15b0fcaf10e3d92b0790470aa5a88c8ce28c11c6f255333240a58f62ad3325688813352d111ed27142234911113940874acc92c42d207d245494ac9c88c8f2224c5)
(br 151
(k 6 18 0xb54ac4644e418ad397d2424548513a19c588b54ad1114b54cad816349c7b11652d110b9464ada6618b3245894b28c2a6394a334c34d3b)
(k 8 19 0x95832450d3d4ad410874cc988e516214b5742948d25a2742b25285043d13314cc908b56c2057d2e24d53d0a513a588a5a626885889593528e5ca4224a1169c93b0a489895311d50c4b49ea920ce8fa722682844e4a5214272a191f2442be4cd2d2b2b384094106f2944693a92899a2a6886895b0d150c9d8832c4244969434644949681e5334e4bb24234c1a2929ca5182e845a7a254bf8a1ada286b188f9432fea582d4632ec3144d8bb27426c5586893a0ac6284e5431b41b4688b518a2984857112a2ac2e4c54f41225c8ce9584aa3a04d8f24549c9a22444a8274b923a938a889d4641432429391d27a2396a09b344648c60c6136689ca3d88c8438a10c64298606323252c689154cc61c9d133394a31a68884acc911714b1566292709b1ec11c1745aa5639433a861726185089313631a2246411a49d5b296518d31334ed4d)))))
(br 143
(br 105
(k 4 8 0x15b2a659c5c92124a3044e533)
(br 104
(k 5 8 0x143444b51221369682ad114e422cc112d12d30430539162274a3)
(br 97
(k 8 18 0x119334830892d415425650c950974ed1924a2249c94b09a931232359212723898222237c5681e4449192545a81c94a2acc117c0d6589250ab48405d18c8309599a0d620c2d47950c7108304e96327e66a8621cad4441c44c49a8561ac1c43f12b46458c17c43326299822861c4a328434e0f2b288916b4e42ad912626695314352c9293b1430a324a668a54849b0a29192963d8a58b19352661ad6b4449283889593b4d4c113937c25406b15c4687923aac95325a16c9b0fc1269a9532964844709528a097126284528e212113a2b8418f64d8b507111d112321621368894125a2d43585289b4e4ad1be1192541aca59422745289713b0ecc150c4ac2764452b2d260c2ed7328eac888ac629aa595313b66c5352d13504451911a3d8330764e84196234e508a504191d444445412ea4b437d1926c564235212969c84696a1cd4311111a0f617688a321cd3317cb9)
(k 7 18 0x44406655a6605f12a1825695621c534ac22222210e99a4eb5825650d33334ab0ce27a1f4c11be4182ad2b14314c4cc8317a58c608f60b92ed4b08890e31888892972398989430f61729c8c90b53042c4df4ec18a4185ac64919254628674cc3593b22c0674ccab1922e49313b1192724846491112618c92927284299460889922f4504ad1725d88b1be4949b))))
(br 149
(k 8 19 0x4697207d18627c1585b0d619a5d95a5885d8cd08305599aa196224a9784e88130c1ac1a95b2e51905332627aa19920d6688a98a09191514d4489312b46492f2422ac68a7204e9865689b25e4c4908ab1a23d80d6a193304d99a19a4e8ad119172589061063d97610e3b84e80fd412e645c2b4531171175446493d50c458b50b916a14d3306b1064c47b2ec33b320871360b91c4429260863593313324a45c4585320cbb5f4b184e4669422be99925053224488b51a25580f2a88a8b3203d8d22864a92f26c9d03c93690890838aa22a8a886b4d45a9332e40ad26c1c49c86920c3389e90a165665352844a9493345451930d110888a08af0fa10634841962294c509c9068c92514312f24c418d649c2b2298832b44f4908b12962f8d12ac1d41435053524a48471232151284294ad2325e49ea724542669c89c97225422256897a728c89c9112142e41c4a11624b8978b14548330cc1)
(br 179
(k 6 18 0x10e5ca723946688926224238a86324172a993119a484558c94bc4bc7b0b9214a5848472a86142428c91569282e5253442424e48c92f044986929722bc518ab19a394628c9122888df)
(br 59
(k 6 20 0x8526c5e8a51622d42664941192b42352520ccd17a2d46492150c20d7f1be3a4a597625c4cc931432ac458d3)
(br 161
(br 65
(k 8 21 0x6b0e610c0b919a5688894726a929769997f088976bd840a7609d9624949e9210e624e8897621cbf8de1193349c8950e913e2bc7b18a1ac7d09d9112e51717f1761d89315637c2c45789312e274668bd17b0445193344452106693a1e4a89625d834982508505ab0428474446f82755911a569761822324e89ea72bd8234ad4ecb906093a119304950ad22432e5fcad2421394ecc12841624cc5ea321c72fe5ec9d0d221c4486b12e24c5e8e22feb588d2e43b09c8710c615a3a88c85d93911288921144728cd1022f49d11a2fe4b8af1ec1e41180ba608c64e48c82f962162444712845648d0af2244a9566184448c93d04753d44497888a8227a9c84ba425c88930c488af1ca3145e8ab26c11c2f4334b14eca3)
(k 7 20 0x174d10f63345ea4a13a17a464888cd35e19abf9423942049114a518a88792ec628ad04292d49411d2424943d9412151111128a3891925a0e22821ec854e497847119272569865c84e4ad4ec27a5183097621c4e55912552c504cd25e444c90d115a558df))
(k 6 14 0xa30a98792b49e8308ad14927a9c9312f4728b934c928ab296192688928e519a314528ab23a5345c8ad25e428df)))))))
(br 136
(br 105
(k 4 6 0x1564dc316b3a3e1ac4d96b)
(br 149
(br 138
(k 7 15 0xfe5889309b2ac254bb0771269f8ad04d9763a5270c51261ec568bb13625e559270cc24c324bb182299570c51763b48b8494cd22e315271c22b46085a4531265588b92926eab9062921222d4b698a24e22ce91423242e61ac9389545cc295926c23cd11c259822c5597510615645c7f304508b1136384c3060a4e1c42f8930fe0b120d5f14f0ee59c9b98a2d68f85691e1a210662966071334bb18638533)
(k 8 21 0x1330b4ad652c3387b0b123c448b52ae618669d2a88508668832661ec8e8b50ce618669d2a18b31822663045992926e5245c98a0284c31162244aa3e15f47cb51c45997605c90a4bc2987b12222c76a3e23c558a518a2cc9b0ed1863f8e102553318a2b466866815c8b314284ad2864948b8950f63b4830d10a63595626ca585089124c1062665cad625413a334831361062890a0871c414c9524c051334832b41f8214b9090ad658827c18492906b59213342c4230532ac16224a668e219a55886142136648b910e2d493296a1856820cb93345a8c91ecbb11e22e11d1ec4796a04892a524b50792e4254c952c0ae8f64a96a3446293a15d274b102865a93a1d4458a524450885162147274c54842924a9251626446495a13a9c9660ad1bc144610174cd13ea889993a1729090612a2bc58a4a1af20c29a8e0b94946b0c52cc2cc8b3a527))
(br 153
(br 114
(k 5 13 0x913143149895d23c558a788f28631855a322725696624c1a25997311620ca78ad156518a198614330d37)
(k 8 22 0x22e06350cb311e04e9762bc9c8c116a45c49b062fa5a45a8c51821ed211464bca5822c4bcb55249c83ca3212a4bc5893a2141e5311460a59395444e823962c18b518a4bc55a860f628c478ab296909669384852722e30cbd89091e9b81725d92f26a52c11c2d4459474bc588a197628ca59660bb5a4a5a422865593749c6193f53cb382e405519202f545832ecd58af50c50d7b0bb4844581e4bb0b91c4b58af0aa314bd88b4dc8326a9396725e45ccd05d8c31565ac478c54dc5994f2863b8139172428a32ec2ccb5182ae8384b312e24c2ccab19a28c16b4e460906618384b31563a8204b32ba4881a422cab3345181dc588e24a9351430d20892747b12a19cb90b52cc7097690816a939762c4608cd1263144188f1464f85a94b474334ad0b129664a3e2ba23a4e4938ad4dc618c508b1a24fcb396645c19293a3e38515))
(k 8 23 0x728df296144bd8ab4dc1ca4d8b396646451ae60e52cd3f10658c5d94f28e24c15d53cb58344bd9465cc909634dc8f0f652c1164848f144498a095120c5d84a84891513a498a7b0a2be2d6a78a371c615bb04ea9ed7814573126d199717314f54452c8b13a4fd8b0454e95cccb8a30ecb19212cc5589b49c5cc6f8609462ac598cd22a484418931768f8c325e0a3039a4a599392624845d9ca2b48c8a3859a4a5049093749c8e860a5e3b49e8172938d62d45194b15623c4d92f3340712ed6330e4fc0419724ea423d8274834e4bd8909560b19064743a86d2e4528911562b4648c526c0aa1c49f9426689094624259a3ea18574c987316238426c17426c9d20c709762cd4318a3343a89113e3946f91524e5ad17))))
(br 138
(br 104
(k 5 13 0x2bc22c1292925889b22c8f0f62bc4e49482e88f05d4b4c92cc5582c45593359ca34941ac8e9331564e4c1)
(br 112
(k 1 0 0x0)
(br 105
(k 6 15 0x13b1475ecc3856939092aba08326c64d4f54c17587324cd8ab0569394eccd86b15660a5e8f8408c927a4bd2709d84c54f4bc9ea4eb58a992f0a9a5e0c962ca30ad2ad1f292998e9)
(br 116
(k 8 21 0xb5893a4a2a6025a64a4e3148b54cb30b35242a297a962964bcb58d624ea3a9e25e12754ca5a9e4758b0a9a9ebf8c58ee12562cb5947186418ae8629272ba599212929d82f6614b5a9e29eb7a4e2e62ec9db46116bf8c34fc11649c2983b11a5889d8f615d62d4b4cc2323148b0464b34bc5957515e3049fa9e5456709511e30c3266288d2d6568568ea23a564b3102133464628c306d2844997d4a44a45099a2320470aa93824d2512a1845091a564b3095304478971192b412a8c847a4e9999214d49c5ec4648b2664184e87612e2988d0408c288a9293329e232ae94208220c3e8b624a464418d6055284a8885081234c308d5241dc5ec830d62e25352703048329e1acc313a14c1922e830da329eac91628e938b4a4a4cd190969061062986b11c5347108b25a1ac9391a4a8274a89060c3062418fe49cad0bf88f22c22d330ee1163594f09f1c4c51912f61254b52711a314b32c52b)
(k 8 15 0x1768c892892851a7290a762cc2b42cc61a5e4752b25212520c6188f0bb11a4cca084c4c315a3482f4ad2668c8c547c49c55931085232928c507f12f2348f4ac18a129314ad20c4a94924a59962094a2e23c2552f2cc11a49c9f9665245251726e29a95a6627649c4ec9397624e8b84a4b32be26d2b0465274ac8f094a562569395a9299212112a95953056ab29982b53b11e29a95a320bda5e569531164ec578974e44aca114d12b2b4998a113b5044ad390a68ad4ac508a5464ab04a98631493098933242959272923249da9628cc1)))))
(br 105
(br 153
(k 6 11 0x11f05196647c830a130c3042f52f05e942518c30609425a8478e52cc7491627627659896166558394b324e25c5e844844a4e13e1da44a3e07d49c2cced2444d428d2f304554a791f1591e4972b447c599723a47b)
(k 8 21 0x1251935351f2de4e553017a4da3e0a326c9285ec9b47c908c20ac2787309b4e4b7aa625c55a5e1ecb583249293918221c66d2f1d2a987b04bd4f2aa484598e90f64789b020d355bca09834dc3053d5ad27006197b2b55d47c5796f06bc6b15e568b349c45a5e21c9e88f88f9923b4528c11351274bc831123940a7b2630a3e23e9383e8ed0c947c9b12f2acad098a4e599463a55312ead81195d4b79452ba4b4a495a29211647a4e4952f2420cb8c92ae25cc395f56cbf93659c4794f0bd4dca304f4a125e56d27172608448ad861d5b139534bd0c926eb389c96630aa99463b45a8b9167056a6e1921921f4a78324a34e4a111230c04f4dca797a56906ae89c9633b41ccb50b3b3619cb94bc09b28c64ace2d45c830e97992aea4a25e0b95748f24e9e826cbd1662e5211530648ba2045288b15623c0ec2855914a224a3574b3823d5d4f4908b93051f056a4e2e43b94f3a53b))
(k 8 28 0x176252688b30102a193627211a9489c8ea598578e21663d84b4b11121648f16a688bd15a2ac609311769288b9313242ed190c14749084d9867285c89484ec4bd191350ba1948c93613659a865ccb930c9b82f4bb05da32568b30b3a32009ab68c8949765acb198652c2c2618814e4a989d9392d652c52a425c88e86d2251f1d2384df013928d371561acc11362cc16607d25a8f85985e4f44d0e24dca312a2c4a59630b318d5b11f272b98648b30c924428264a5a2668e8a49823264ccb9a72928928204c14cc4b4b31564e52b3444994304d85991e6893125224c5194f2864cd1711d2ec7491924220d27))))))
(br 85
(br 104
(k 8 20 0x2048e93903d0b114649c9f06752d1113d19619651913113244a516109d4e453427a52444d2d504a89311414e563149262b28a8a56062a4ea49332961649ca3a5297d1390a358cab8be8a7a6ea58a5a4e0fe95a226088f8b314b27a608889325a4ae95125a13d4ac5991f4e4266538835844ac2543c92d4cc418449661fccb09598232c9ca2a24e1cc588398d651832c959824888f860a2228c3c888a722c416228c7d0b24ac599962649d02c4732de6594b272027ace27c7322e4e42993b28ca98a59393042229892b0b514a8e93562c6b89b139265430a30564cb14e47c7302c5755641cd4962ca98c12722e449c371275dcb50be35c4d86092292a1e06b05e418519a35fc8b94b0be49c2a69c8b1132272aea5635c1ec9c92b26e43c4dca310f55d1512b14343c2794b1622546b9134cc52c519112d4af)
(br 114
(br 96
(br 97
(k 4 9 0x4ec15444c7f22420485266658a51132324c883)
(br 93
(k 3 4 0xa1117464888bf)
(br 101
(k 8 24 0x9914a3b8e60ec6fa220e69c8852ee2229392b4cc27a2ba1cd192622fa95a6653d1701fcc69191be5ecd1a224ad3360c22e399462ee0ce9392b56c5f51511711924299aa626223a3b8632a64549792124eb1899a1e21e22e5189911d4549c8a54ec4cc4cd272762823157313725eb1897927256a48629272764ad312a64e41cd1521ea582883a8a611e1dc5646d27a4c84c96a0ea18a4c8fa2324d4450445694d4a29752b2474b08889355448a93d174564474c51a43144453515a1328c93d2041fc8b89aa4e4ac9e915099494ac9611355444451d534494488488fa18a49c54d1926452cb55242644d5111029084751929513)
(k 8 15 0x11e22e18a4c88f0a12328a8ad20c45c630a10a120c930529594e49084e48c94919a2b5354944944951913226e6292b47423a90a2e23aa68b116a17e12726aa28a647453c9391d1f44d54b14d23a4c8b6a420a35bc9a94b4e463c314994dc314b5445130aba624849c9190a50751029c93b22e5244d5211321392844e5214745649b93b314a68b104f8bf2ce2ce5683d92723c530c5146264370772d4244628fa18a264b393522e52c2447d2851144d33))))
(br 136
(k 8 24 0x24418cb50833143988c94a29e3c8bf09159c1f451c56864d5922e53c464ad122998971364c8a314b29e12609152cb349c1542d0865a82389393226ca532c31404c8b511c4295d2c6d794f11627cb32ce2ce9b8a78ee2bd3317e26d5b13703b8673141dc53c529392cd191670ee65a662ce3f89b22e618568472841be494a89350a630c459661dc53c630aa4dc3f84c8b3314b10a326619a1a4224af146298998ea0ca28c0cd214651462b4530428c5194568b30dc1942304d8a69284cc4a8af12e45c5309730c5183287923d6d127186c196206e2bc518891f45288b8aa8288fa2142788b902568750d20ea508a51624885556122e57c224b316123c52d51162314b503f92157ca794b2722cc8b85a53328a47490850a726284da4a2964cd2914713727c585452b6524a585a94b32e598a2a2e166a7a4e14524eb089393628426cb094a19ad182c98a8c932898bb)
(k 8 20 0x8988ea5604ea6a45c9795a22e2cc51d130a0996959570fe26c9c8275592b45051d0af28499099a824e456935049d332649aa5e628136a09324e48999a8c88aa6208a95a4cc2cc66a2648841113205292964ec26a948488990599514a452d3517149d2516a89894a5e12a2b48b8929423145fa7614645cbb0928a344c8a92f18a2ccc313b5042a625297a2e494939211669880a34d493a2647863d2526e28d93135484d396b2ae37c14694a925049892f4cc4c44852543cb1)))
(br 139
(br 111
(k 7 17 0x16648a6647c9e9372aa2c45da224ec2ec88a422b46a83c88ea4243c2b44f93311d0cdace5fc9b9530912055125a12a4fa4215a3c99603c95a52d292760854851d12a43cc3059c59d1f58c9e8af26e32d334442a24a9112765d97208e890996a886d25a30c3f8cd15e5c86193223e5d89d0cb2b519)
(br 102
(br 137
(k 8 15 0x4949792e968732220609720a32fc3144cca117295a2293830563222908b893525a4a55504a52f02f86e19c28c530a32d44ca229395a4081829a9022b4485251274a40c6245270fe4ac398a315e889191b44842861724b88895e908ad58c17462c1ed6317e26c53c8f2668888888f0a64856b073d7d32e8891950c64d2509a95a2c44c9469381634448f18226c53c53232939211934942c4a31274cd6f27c27c508af2320bf2441228889958c8ca4e5fc11e5c95a0af44462cad4ac2e4409214b495)
(k 8 22 0x27d5b31650c9b91f0ee998c32ec444608939768a82c49b14e87806724c2441d5490632c424c9903faba5caca2fa24ccf8b154511093304a9a4e25aa291918611e2225889917230496959232999291252921626094d1262f65cca892915e0a623c18ac58c612e49d732fa27d630af2da26cc30af4dc23c938950fe99a228a84f9330b193229c318770b3a661651652449e9335241e4a11435646309b2658b1333325c84c82e5631dc3684c92a2849309513629c58986888578c31269282c662829225b164ed4305d24c13ca71422824d4b91dc9398215a304305432b24954512554c2b626c5d26a26688a3287a5621e2621760af2ed430bb635110c5454aa8d74cc2865da7620521))
(br 135
(k 8 24 0x4ac116888b397f13d2b25d44e8893125244889950c2444cca59211c4ad824d49172938274991626283196688844461a861e49093b25a162939514c4cb14e35c07133229231898932a1858d4b166938c50598c5524c599910a5657513d2c431458a2a889452a69596a0952c4908959724ecbb0959768c80712c49389e2344cc6712e65946025c8a86358d2f31632c2185313e2c49ea560bf8b958c298ee0ad24c2e8b108889e4f89749c57a862564f41644f52b10a4c8af0671f483049c2324c9061dc4859332d434ec13ea196728c2966291622aa983b825ccb22aac83ba960ee1780c550479162444cb1429e84987722a2f88a89ea4e418454774bc51a6605f32c9d897ac604b296b185f544a991929c14b16c1c46710617c5c8ad25a2563190246425ca70fe6181dd2b2ecc1)
(k 8 28 0x958cb25e1634ac49d510b12661c4cb4443f819c5889f444c52d42d4ed1421114cc4ad2704984bc9322c398bb44499a9654c2ed3b18604889d1060735c450d5d27c5c4a79da8991d1769397b18622c8f92f26e17e314c682e5631552841fc9397612e538aa98aae84191330c14164d4314e3164fa3a2d655488a7a11d2de5ad1332d3313355c44d5322a22a49d3b1272c61d41dc17258497474938938ed26648a262865d88b52d2102c2898cb25c56a962c655456a664ac5d9274b42a249c62a2a32c45493893862a7a95a6630c9a9434c426626ab7aaa8c98213e2960b192222252d550ed09e4f97e22427ccb44c8e915142908c31162765d86096a354a300c515d58c4cca127c8ea266086b48414f314c14ac6b89b12a2ecaf))))
(br 144
(br 105
(k 7 18 0x335131122344d8b30cd49c4eca59da1112449784c9665a81b49e96a23447ccd19c2221da3346f95347c9392f089aba3b4a99330ee52c979426089b15e2cc75048a260ce4b5470c12221be4451f09144c24e44c444770d62cc998ce22496937126a39025c8494669822e4bb089a4a4bc9da1e0b326426479182244d5)
(br 111
(k 6 20 0x5a9114744988116216a59859ad61329d94729654c8a92723213522299a3e22c1aa99820c9d9112964a86b2a65c9761762d4c30b91c216a889190b5294cb)
(br 89
(k 5 11 0x9992b23e3392211132c234a0927264504551222864ac338c6878398b618a458e1)
(br 102
(br 137
(k 8 21 0x28e127444991110af26446a5615e6a8a313543c2d49123212702a84e5672661dc9596b2fad393260a8230c314a12c20bf4e44889529251887891272274608938338732725c8af1061422e4b28b543d411354ed2502a8b90a12bc4e8c34e5290114b904521434a4a304b112b13905c8ea2a8591410ec4e4a31224c8504995f45bca48c9a72618938910b94ad2503192b49c4ad3314630a5796a889021630841474452716b17e5045b1544442c4c164c49c3b04d4b916b2be504a1b2693a4a0990992e58f2823982d8af2c64b8298579623041625093247c4b815e2c93215e11c5312e0da5091f2e45042144c94726a8884a45313a9c85f3142e4bf11e99814cbf132518298a38589824c96526a28e6a9631464ed0f08f0b9444234911625a83550f29c9f)
(k 8 19 0x87897818a888929392844da1e464518bf11e3043ba864dcc304a8bf12711628417e93899255112625d8418954546288f14e4646b87725e0831321d429688976304478a322c30c9a92a2e44e51947c2c64c841942304814cc2bca89932c652c4b83491f22c132aca2a25493813238a3e3144d81543052526452d7d0c5ad2ae95149c1630a14cd1f5444c8af11f50c6287f56426c4086296230c5a8a712a245490106b2a4e24c61a6e9c9294442865785044c847a66255270852d5110ee1022d51f14e5c88fa3213e2224bc992ba182445410af18214e4faca1625a840a4a081286888a49624b4609862224946642d563141304991112c49c9531aa4ed3d43d2b))
(br 96
(br 79
(br 137
(k 8 22 0x93a7a1b5630752749905ca220b22e4af0ee23cb525a18a8e93b26a0da2fd2516f16c132889350331fc4189e8a61272ba3393b23a0f413014c672829383e0671395052767c2222744953549c1e93b23adb8a396b26a384ac91d276b79150c505913527638b322443f850c5fb324185f8f624a3b84087b2e4730730532fc4486719623c5b0c59393143149693523a5c92e1061114e4b698a2b20a6368d5132454a11a7474af4cc18ca709d0c508926a20c478bf16a0fe62a3a29e3383f93a3545086d04c82e8b21328e8b13140b23d8832e4730aca3a968a086d26a93a6613a2d44bac6c98c9829c5b4d4b185049d25a17451d3b264314b11aa16a8ea1e05313249c4e97e518565631271cced)
(k 7 15 0x2fd114cc8f84c850a22464bb2a628cab85fa4e4542863b5270be54c9b9632ae464cb11f4ec0cb264418a116aa196714e47ca9a1e12e2722154115e2ec102a0a4e0b149d631591628a893a8e28e3186a9414cc4cd1d043d636349383188798a64ca390a18a588b1a3e13a4f42e84ba3e3546e44dc85475334440bb50d113b52b))
(br 101
(k 7 22 0x28e046a0a864f45394b0a64d44cac603f93a2829ea860b2a592d0ce29cc306d093274a389ea722f8988bf87750c418a34ed0f05349c99843c6d06d5bc27262a6a282a397d0471412d451c43c939625c4590592669d8a718a3842722ca6a4e89d92b4b44d53d44c7690224e09152ced12e0da9990f1390a59da4ac33a4e1024b853a2621e51841a664e85a85d1da3b93d4448a91d)
(br 93
(k 5 12 0x8b2fc8f86d26a022d272fa959421069991f4444551913b43c448b9)
(br 69
(k 7 16 0x4bc9c899a2253c8f8384c52321428a820c6291f44449a4e28244492a1e29606ebb89989653ca70889da47ca992f23a43d634ac0e14cd1113943c315272964483b4998c512e4648a8634aca991e0b5a1e12f43d8320c399334ec51850919266618bf)
(k 8 21 0x1430478972c2b1811d430732824894926a25d271114ad13272454145286899152de18c7f17ea3829c41820d2f3148a9274ac2e51f11e0a743c51a3221e29c9e893aba2742c68792731451a220ba0538f25ca2228d3308f14ea39350c50c52229e88f0630d654c27a8895324e2e9191c214e9a9721724444796d13531418a938734cc2e4af146368a193518a9683154114a5f4b88a31625649a911275131271274cc4cc4ea8e28249d1525e2268897e25622612e448a397e4e49aa4e769020a724e58c43d150b69594b0e625c5193300ba9ca66409430da20c338a321e54c95a269d843c2e4711134cc578a32048c8831122748a81d42750f2044193329c5098613512d13d1750f10f1fc23e8883a94e9988793a23c2229582e93a6289e89d2fc769023b91d)))))
(k 8 27 0x2668f8978b1a4e1fd2b2722566282c491126658af02e9328982452b3b48c8a11c212a1026aca58409320852652b0772ec8f97224a618a71161166289d1964ec594a1896a8212a978c50ac81c5492ba4b45912a4549393a2449e879081234254389122c211a529721624c8408da658938951ec0cb2825c89123e2644a8a718a35c8123a4288b0a09724f8628a527a2348ea722720b91326582443b93a4a8d718aa1814330cb94ad3d048a2aa58a1a3a8896a87849c95027a28657c89ace234cb2a649d0f2764cc8f8bb2d4459622948c8911423b4a3))))))
(br 149
(br 89
(k 5 11 0x25a0d718c0c617d0f11519c89a4e1125ca223842d929)
(br 102
(br 69
(k 6 14 0x1152324943151115e55c0991622443391e24d1103f895444369251224182444789516353c4cd3708f5f447c5f12688840a72508889ae93929)
(br 150
(k 5 13 0x4ec609252c46a88cab21829a891102147465510991824d46a9374e44a81aa8793e2048a93913b46531)
(k 8 19 0x504a393e0b116ca5a4a8994323e4c42bc14cb914b16347c4293215e2848fa661761b84c829972278be92e08f2d49289d0ea48844c4789b04620c23d43264244630992269283703fac60fe9984326e17d19c3f89744c7d047a260fe218832e40812d43eac655c4b83704ba9e47c2f88f4cc15e11e5c89b44c5b0b92ec5327d1104ca322624d4998265193042669a8b114e1024ca82232205251aa050cc14cc4e8d5332595352629c93e2c609b5244307d18b0ce4c90629c0f64f89e942304c18c60635f44948320412a9387f15e29c2b44a89117c6ba6606226616a20cb39252660be29a864f97214318cd50b924c28620c9913661a228792914d14d3044084a8938f20ce5f4990c55642654909f4dd111271824953b1114bc4ed392528a88f818a9992527c304a716a13e13688915141494499392642c63049f272354a99420991624f93925e13e888a14642669a9252ea1764cd192e50f0b952c77)))
(br 96
(k 8 21 0x2ec7927a2f68f827d190ad44527058a4e3587684e4c54cc6189352c2641c48b1aa26a116454a4a662663c9311432d44446b13530c2ed252a61869d8c086b0a52ec93a821729ca7a2320fe3144d450d3318654c9d9391322e89c8d64953d20432c27c53a662ae1161f4998a70ee628cb20c3154315724a50c6590224e568c32c41263b82594ea5a1e031a6a4645084998a354a9a1e292455450a9a1e9c88c98623d2f04d4c989c9414cc6a88ca9a1329d91543c9388794d58c9f22252d13)
(k 7 22 0x4a8b54444cc5d96238425445816227d430a892a38853916116264c52d51114254c6a85a9724650f0e113143d4510f22650404595143c3f96a44c768b95f494a224649701ae32d0f11f063455631265a9990954dc2928792e162628b94448991949c06b226588d71725a8bb1aa5786285c96a354948e111122d3908f812a58afa4e50f11244c7689914e2944d85d90f162568c51aa888a11112bc8c8e12740ce5a8af2723544d4a09723852d))))
(br 154
(k 8 28 0x4cc9294d11ac794149d133340d543d112525d887a5a4a8969624e42ec3225083e80f24883f9423e8b94444e52514e899432624640a6898a72628799a1769d8cb27c254659be12937c30a6f89b18a50d1126244c8c8a12cc15b51c489634bc9b93d2765645183685c94a23425a5988d07a1743e922272408a1146898af1862ec5685388f3342445689f43c458ed34c172172889be13a9c94525a2ece1023d2727c3592f0a152c0b3856ac2475391aa2c439a665bc28c668b10e68c9110878b14cc4e51149c9f08e8cd5048c8878a32769c87315e21e99821e939392b66ad410e6574c396f2664448c8770cd204532969282150f30e5bc278cc8ee58c4094b29c3e82444491e1749e9790298671223a9420b2408969da4bc6a8a517269a2637c2224f8bf29634cbb02de89a4a4cc4641753317e2c4518a626237ca71da4f887a224dc37d272964bccb08893e21e6991630cc1)
(k 8 24 0x14b0c144c22289a8e4ed270a324e9e8a98b54e429693a6e6989e9274c49291d04791327620c5f92530462a5a32c1a629225a69a4e15aa58a0a22196a3865a6e4e4c145444d290d32ec34d1917250c296a489d11d1be384a093122a12737c266b084cb1a8782b6a193106b26419658c911325549c91d37d490df30d4b10a10f52c9e8e14548f91344437c9391f22a4c494aa65a81e52704c88f1b44883d44c46885033a5e0814e44bc1f5274442650f091222358ac94d49549127214b509924a37d1f079073524d5125284113264b51132442225aa96214ae95a12944ced34cb306f93a10f2824c48a8b154cb52ba00d662a222444bc6311a5a9192268786f9c22c5490fe25c518bb0a5a26608af19ab381221d4ae8f2174518c3142698af1be334608bb13e4580585432451127626489a92234a988b25238409396a8891515a4654916213d444b91aa6f96625c518af17633495)))))))
(br 92
(br 111
(br 94
(k 7 18 0x4748c9222724644a93a2325888b91d485332cc3582768c9392425644a89d0560ec1628c8d63a4b306b13aa5a4622e1214ec25d4b47445c4646b25e56c7f21e11d21ea88612ccc304f83387924452a42246127464b315a9f88c92e242ac89fa5258c0ee49c4ba7e4d49d2a226aa489083587912a4b8aaa321624ea2e127484ac9674e412a22e58a3252d0f32c0ce52c8f0912cc578ad10643cd3)
(br 89
(br 144
(k 7 23 0x551aa13e08d4746b0af8d6d084746b5f5cb06b12c23a8b849d1d25e4cc9291f1c2354589356d429edaa462e89c89523a3796b2b2294474196a5a2e34c29eaaa462aa99b3e0cb48c0fc65b3e1e4699334442ce4f894ae254449d550915bc9991f1171a632c1e9062229c9252045fc5c5171a612a052afaa8a2e444bb27210aaa8544bb2725a8444174391c22645292a5c4b28baa5e8eaba15113223445ca54744d9862462462ecaa9624e519)
(k 8 21 0x87897a725848f840ab29a893a524f44a8b105454b2b69f81ed3f2be48ca5a6627e9e81ed272469796721e8888893f1622ece11d21514bc1224e4aa8b51a697893a968892525212a22297a3a24e4446b1114f474a9202da5e2a224479162878e91c2a9847c27caa8672b647cb10f24e53f2ce10247d5914926697a3206b4a40e64886f2b62142446b0f258c4d8590ce08d1bcbb16323ea590f2c44cc94a5e4f4204948ab8392c55912926632d4914b24e55c9f89f23e30cb192f032d6717d09d2d55b43c0ad1f0a592a5d8b14cc2ecb8a322b64d55544517))
(br 139
(k 8 19 0x2422422868c92313a2bd3712e47c4ec8c91e0bb4847b121030c968af484bb0bb62c4856b4cc485230961ac4f95b252204830ac85da4256cb192930c17690aa611f30d4b13e4d823e4197648c578972ce23c4da2215a4843d88327a23a5289d048a864f49503ba422a24f49513a1e49b09f93325a908791215444e93e09f2444e8c310a1cc2448f2c42c448c9f0b11742c4692662042752915147519079094965475212d656c9e973106252a99331334654904ba6607959c9f27e4dc25d4b1495c45d955444cb)
(k 8 22 0x999111764ecb194318643c918e902551d3848889ea1e48c668e927c1291232c4a48e1272544b393d32c48d1127c6191f1a69f81192c49e8e90664449f48c878ee54c137204aa93d19353d232ce54c2546596751c30c5d8cb4cc54411a5da3a25cb58772961ac4789b18632ca9a862222468ea7e23a2ec99a762464ec9f8919514ccb3891967444669252a64f88e88e93630c538d34bc1065d85289d93e6588149c2766995522230c5da3e09d89192a51ccb2c42c51f46521))))
(br 105
(br 94
(k 8 18 0x7f06f244244a12a6484091876bda2609b19251d1312218d672a652d2f04d96b27652ca9a5e9b8a9a4e246598d8892b368f85784096619a123122b3aba4d94b0ad936a980cc0792225e41854d233246b027aa989162444a5e5249c81acb31251494e51323eb289289792509ea491f08fa5ea98cd5c45112325e47c2cd130830fea994914f16647c324a0a262c8648a1282878760a7a5e1534bd712c6918b392f19a9c88312f1414e51361443d2104bc6b14b48c1ad1f27a13b4bd212cc2cc0ecaea3e478244b312f21c9e89719aad8ce4c89b89280648112247848847a723581da9a89849c0ed1323c03d23c2789d92e898139362269b90f59d2f0ce47cad0590832b423cb38ad14b2449b0cd2643351f0af2ccd5)
(k 8 17 0x26e06752c9da3e24ec28a5a5a2aa50424d3712f5948892948c47d0f020c67136336a38914451310f0de28e26a3792d26c1eda71412fa29c968aa09a469aa2822ce4bd110b783b26452a9a4b42ecd50a08da3549ca9629a3548d0478a1234888a38a121e0938ce8994b44422688847a9a2352f1b49685d9aa9a826488a9247c968854f40d64693d0d091a5089781368794f15b49c26cadace9794b12f47c6b05f4a6a5e494c92ca4a4a0a7a4c88f09b23e3c8d554c354354b89352c24a52d113276c692704ca5a3552f0d525a928a09295b449d1103d94b4449a84d9aa4b55d07b2964ec9990f2ae49d3d484b3))
(br 135
(br 102
(k 8 20 0x47c04f95e4d91f2f4a5a4a09d89b28a52c992d60c21369eabaa184da4a0bd9362f6a3a86b384dade17a136a0846a768fa424cc1391224bd331332041ac4f93303f9023d8a3b56102bd83ba9656c24a9a83ba9624e9592aa088d0e913ea68959924985ac9a8d51625ec4193b484538e61065e84e87484f93d50413e286a9a8e57a422c4504c929a24a9589ca5a0b12f4c696f2428c84f9254d49b44c8b84d8235250649411424c888a3226a225254ac11f504990994ac468d526a9086a92723214350535184484b51230990f6a193b266305172542649289da4214c10ca993528248c498888ee2823082c8a10991ad254ac11110c2985f06121c3f89f8e64c93526c234b507711126d1727cbb)
(br 96
(br 104
(k 2 2 0xac93d)
(br 79
(k 7 19 0x4cc6124a484a4849a7e13214c3f8932660a64ec7706b0951545f4ac8b97620c53807b0a629d3512b14e2dad612d5ac6b1aa4749312b6accd98b013aa0a6a14e9991d24c5a8995ec2046aab61262d44c91d4849da2623214144caa89988e314358a60a544c610f22824ad3d097059c97255250f24e4254614fc4f4991d22222224e84ea824d48e89594a908a08970974841c55906292eb391945ccb)
(k 8 22 0xa7044c4c8b514a4ed3d09916a27a539864089d23a9084b92110a13ca585f09e9261fc5284d52105d4f43c8e925c81052c4f0e21e51711708889d45c8e98a494899270fe4b8c32562c9962561969097612112132c978c345c578da10222211d32c8b9732b64cc9193509a89e8988e1bc2f8af25621c20c90841996222959762224ba4e30c45c61811c4eab214ab384ca4226a2a97619c1255bc9992649d130832265785692e8c83c8b505105120cba96704f32ca29862849184ac8312e59c44cbd95b24c5786192b1325d808e498611d45d8970a22d459c990ee1accb12b4fd4112b0cb50c50a322820c32648c82eaf21dcb38a12565d8af12e1129284989732c30c6f0c30409266596a9080ad30cbf87750cbb2ce1ed171fc95)))
(br 104
(k 5 16 0xa185444f421d2d2bc2944f214589661c42647b4948e88326a0a1a7a5aa2210a10a2c4b32741accb)
(br 93
(br 89
(k 8 18 0x26a28627a658a1a4a3a49c847451d4122ea19254844706588e178474e922255c2648b94b32c1bd7365c9584ca3e9384841bd3b1326593313d1322f2908359961e5391aa468184e90a2a221434ac8fa4208521d2d0aa4c89185454b27a9c83a94527274891a5a1d24e89594711a2c4ac935485251112468b93622e4cc1832c42755927e2424fd7550c495730b156c2c5330f20992c49991d29a1e4ba9220b7a2e9da5a24e959962429c8ac8b14451904c82869da428e94d0a24681ac8d3242a832d4b444b5)
(k 8 21 0x4cc154286b3936151484590d665820ccb2224288888356c13688a560a513a25c4d9968c8498831ec14320cb12b42441ac162c187b2ea59c2752b50c8f8a14646a89909b214504b504d4c30c303c9864d8774ac6593a11429660c2753d50c8fa8a14c4c84eaea1431fcb544426c2c52b0832564c93b07f10616750c9b09649c18b51c9f89750d6b0a092750d2308b8d62749f9473169d826d2d0b12745909b0b111a1265a8e620c2d53b0a6a882ca566584c94205aa3a658992223d84ad1147c59c469aa9084e89f9327492a4e42322c4888e924410e354912b24f5390d51d23c8464a0a5a8b8a88cb2560da5649909aa4a308ba9254b451caf0a895e4fc50d3d0d524a96a822864ed1706a91750c958f29084c8612ce1322f8e90e91192651f2741ac10d2b08fa461fd112d49f))
(br 90
(k 8 20 0x5994108d4e44845244acc511a12125a628908aa2742448d08d1ed392cc11a28259a421fcc3264052445d2f1ec9e96711c9fa6615e9184ca565985505f1fd110971c430cad07302083d14a17413d1111a9089ea26408918d628644c99a5609ea421442e91d0d63f89091a4a9390a198a08d484ac8c920445d3f1111323f84846288d2042ca5622212d2044ca420c9027a86bc890a92239af256938238d60a24692a07a9c92622e040a224b89d13223452859c9745c25d1d48425d3930c13c1cd1d13a0a246813a4689914a1ec49a3a5052104c8e68883981ac2f89929a504a392d1923d88107313a9088e29246917256938908c9111139314348a48c532431492b4e4983d8e60908f631444a224e849849a425287719c484552cccb)
(k 8 21 0x1211eca710607b24d130d656c9f84fa5613e918918908d64a80c27493a17a4449e8bd98b504023a8666d472b28993252d2104f95a2f53527e48c214164aa95a9580c2748992465e93f56c2425e94e4d91703146f25e5254b0939234848893925a4649924a18b2824c82f69e932bc953296464123123272584c5a8e9091912f4b49950cb98215234949b1111394b49f8a285ea722752556c2923a52523212754c4e5195044953513d0d626c9291948413249ca399b18a9c93504d9329084da320d552c749191bd5d44c2643584b0f62269a91929c28a10a4da228b8a08538f626c17a74ab645d5112d13d24228254c9aa72929190938851324d93918a888315213552b06a89616c3d88d04bc7b214354791434ad390992749681cc7b46411a2d91107b2155b4ccb3))))))
(br 137
(br 96
(k 8 18 0x4c82561586b24c4886d1431fc4f88b92e938314968cd2043884a8c614e0c34744c8ee8b8e104293210a4ac4894708530c214cb254196158ee12a6686693d4e44e4a18cb27c4741ec274529964f8830c623a6184d45d17d4444ac88a7a256669020fe4645292a23a164318813849708112a51c4885b11128e0ee25d1d272658409171ec24c4a94718c32c478da05b0b25844b99926a45c9327c418e69981025289932c2751122e0c513a6589aa7a3349f10609287a0d66690224a3a83585d15d4ac65a2213e574a50cd4d427c9d24d27484266495351414b4538990968538991742c86a85d0b41ac630813348e8b585aa5620c74933254930da90853a2e578d1)
(br 77
(k 8 17 0x12122253464890a7204fa424c9111212044a862a2e29c0de908bd26a1848b8a76541d2a0aa251413e90897a2e09f4843a55314e45d6b2b6b781645e92b26492a722562424a8bd192a595e12f1024ac8f0bd18c23d7b17b65c8f8ed1211254641321322a97a9c89c90a12a0a64dc9f4444acad1fc3a41d223a4a1bc2322865accba42239452644ac4ab5e0f6184264e9197494ae85e2462b49493512a4453712b05e8b95e9385e84a8bd0751d2242928a75bc50caaa2e24a29d450991d229d9b12122e3254b2bc73)
(k 8 17 0x9581ac5783392a1fd350ad2aa27c9996311e06b444648aaa324bd7b45c2223a4a98634d44455b2322d84c8409172b492a5a04aa224d46715e3247492d07493e4b8774ac2222bc81035a4e2bc950b625d4b24c39824a56d273766ac2586b24cbd849888a6626453a561cc9da7215e5e826433a4e256578730155334ac58d4b0a15449689597b06758ca59330e64a859c8129618c3a52b2bc4cc4c84ba561ac77099a228b89387f0ce1ac578469d24f9264ed21)))
(br 87
(k 7 21 0xba224269191222648b93d0933344743f86327a3345a9230399828886b24e2348c92a2224d850d17266444359270ba4f449ccd2464fa42029a66958418e10650a114125437a22668888cd1743344d13a26646a422668e848d2746420c4f84d99a4ad172ec16313e1c25d98211a4a89b48493a5a2f4688b3)
(br 96
(k 8 18 0xa11324a93b246093445170da47c7493911122e2229993e22e8c8772ec1191cd3312e4f46684749727e4a8998632ec0e68c91709a87f5747091923e25c359472ecab93e49c25c3a891a7a33412e1fcbb0c312e9182ec7f32c23a9993f2567092a0831325d87b09521c45c8f14e3684e86591d13a4acbb08e9963593713f1965f88f23e2042649984799648c6d49c1171c25d9271274ac591274d49189986e46d13a2c98d32c24e384bb0e124e9587f2c620d770999c28f93e8888f89713932c1963151145c15145c4e8aea66a196d2be2669a8cb2563548e87123e5d9191dd21)
(k 7 18 0x2c64cc0552645a9510fe9584c8a092e4944945a8752ec3fa421763b84089d09089d20c5f88f49c2d85a8e61dd33099893a4a24a958792ec5a8a727c26499a728884b861d432c61b4a786b49ca993f45c4ac8ba324ec12217616aa1a424641369095b12e20c2989324a29c8b93e0fe9584b90288888a721114853348c50c51c48d2927c3b93b11f4ad2d)))))))
(br 106
(br 104
(k 1 0 0x0)
(br 111
(k 5 15 0x87811d211661f49d8892ec4d9292c44748f9c25246282ccb12f448d17)
(br 105
(k 7 17 0x12322225a9294a44c4d84d97a24c504948578ad0c25e8770909412da135231060a3a4ab598b136a98ae94926248428aa4976a58308a0a424a44d88544cb3264484a70e20309664c8bd12623c4d8ad10a334810bb3a41672ec1762b57952c2b48906b184bd14b23c748a714a4881d54b083574c1)
(k 8 28 0x2fc568a19290a88999160590a624a14c474cc8f8aca6a4a87709192a4195f0714acc111a09148ca193635d211314ec26a9089f3a4bb1310102a38715ec4687b14222c379324d4a588309b48ca88c10083304948911d2265432ec950f648c6ba6629c62a4209092a1c44c8ad2ec468c50c122c1065d9369589a9431324995e07484d92a1bc4194f24a29ccd18a4d44ad33485131660a58952bc59a424cc9a888a564ec4449aa4624c1e41e44f9220fe50d2104f92225a9891203fa82909d20af484458b3264469760e916257a260a5a6a0d750c246359474d4bb0952044c848d352f54105d4954ac919250fe8888989948459c988d722cc143c2c42c49aa56658e1))))
(br 148
(br 111
(k 8 21 0x1220c34645789b08f97a598bb29249c464cd12354c9926a48413d48c4884ca9626cc51a628e6186591210e4e8bb4442b4e504fc9796645c166499ca47c9113e1225d8a31865a89993b2a605f24a54cb3176056a7e52d4f26e4c49e8b093d048a2a4b49e98a9099650cada4614706294348cbd32c61a324bc1668ca3e4d47281cc45996316116939632661ccb313e1661cc5797626c5fc658bb2e258c8898613672a2e5888e89093e22ca993515a708e9)
(br 114
(br 104
(k 7 15 0x8888f50c23c06b21481157136194b150c8a84e8af444a303d1ec2e64dd1122c1fc8892511328d3909ea86444c90889165a84d5891511320d261d4d16a2969e84293a92817c4b5712653917309d1f5112cc0993245a9661324887f136274cb)
(br 136
(k 8 27 0xad2961490c6a59192cc49c12562c5fa862661fd130812aaa588722a568a18921943989511e25c2b44cd192cc1a54d32c1669391616645c9b13328c2cc51a461362325699a28632c32c8f16616608f594712742263d9330971135149c845c5f49c2d44ea66454cb12726e9180bb50ccb1c4274b30aaa582443687f15c579361664795a09b2b45ecc30832ec26c8f3349905aa6615a2754b0be93a1025699615a918c317626c890711860a61862f68ba4613a1a545c4c8ca117244ad50c9b0618ad29a9192709b0ca2745a84c9868981dd432ed4b092a4615a50cc333408518cb315e99849c51a465448b2c41f4534535431462fccb03e96616a166a69968983e8534b532c3d059996ce85989a16a264578b10cb2fd8d0999663685187d2ec50d23095334c9)
(k 8 28 0x2cd2b09394545c478b332c5a49b94348c96893a6624a66849c96ac250c25ca315e06132c316658d659c478a29332e2a18b39694acad44c2cc16648a5650c998cd55c50c998cd4bc2864d81768b92d28230c30c8b92ea195327e53c9b93327622ca30bb254958bf0b3146428b994b2a28a844d2b01a54b1328993655ca088b09b45c8f02595344c5195709b50c50d3b11530c4acbb026d4b256898992f62ec939572f24cd230ab9860bb48c959062fc479330479368984d9468b95a186979622d44ac2fc1c4598b89452444b82a2a692a50c50d452d45f996898234519152826589f15e22c9595746449cbb2460950a996aa1822cbd1264c88309713128cbb0b54cc302488bb22a5f9964ac91a2e1462cc9993b2564652f3243240b544c939191766489b13a65a3a09b0399368992b50d21)))
(br 105
(br 94
(k 8 22 0x26c9d850a4a2d44f844c0f28994248d351635349794609aab623c4d961282898b197b52c0898f22daacb1a51415448b229a95f28252d392ae0f62f6a795b1369793103d94b2b64c5354dc52c9789b47c296a6931102919252b406d4bcc90c92841e45095a19499052c8f12f51cb18bb2845784bc8f10e5bc47d2326c23e5cd2f2cc19a6497114b22a9289f28c48c518b34e415f4bd5b23e4dd27028d8559cb78adab253c9993b0a324e97824435a968f8a597656aa61064dd21)
(k 8 19 0x9b204489572e25694d2221121e4c314e28c4b425e4c9da0aba4aa98ac96f4bc8d29a4445c44bced12f12f3b4889132042b63b52f272494592b4b3052c2cc9ea76a9992444928da051ace4dc9d93d15347c899924f81b55324a44447891054d2f272204b3234234a713e4581424689f09f4c440a464f48885692514e4ec564968a88a12b49e94515b5342b5110ad1b4b344c11a599160a144ced4d411127d3502b51315b48ca993e47c619024942252f116264cd08313e2ed2109e94229e2da48453a3e4dcab92315a53448d3954cb5))
(br 102
(br 138
(k 8 22 0x26614226c26cbb05a9864c8934452b1928b93b1460bb284234649672c25192b18a0a11768c8c927227c8b868cbb0de58429cb1027d3f30e5bd1913f28c409364c89991e256cb98913b028517264bb186b694b494504254c90c928c588c512518647a9a0a2ada8b8629390994acc313e08b284bb4444ac254c32b5230bf0a5a9e26d230a32b49793b49c15e9293925625613b28c4f84d97a9c92f24e50814292a665844d94d15349d1909f146484b10952b5130998c34842bd2b08f22ce9)
(br 137
(k 8 20 0xc915e3d84f87b45c2c62fca34844458b14d1ac9d899a560e94845e9252b65442c45e84841d290af64c86f0fa29caf26a56c4b46491145d630a28bd5ec972764ac9b0e915a12a64874a562c44b51717a2421622f4a32aa51c578c915a4da9605f8af24c26c889320338af2044e9424ec4f9463a5211929c82b45f823cc916217e254ad1d2a58888ad1624f8a58e916ca313520c26432445c8105f8f63a45aa422c42548ba6a1922d4568b127c2844e8c6a322c4bd28d7b0af16a0912b464a2e1d21d2508c911e4f9260e954c2bcbd162099177244810b115e648274b19225ea2e08895e8b93e1395ec1022f4a4af6648950a31d290a8213e56d350c93b49b49c015e509021dd392569094d24a2b54b09da724ad330953a4c3)
(k 7 18 0x409622bcc32f22565a91f14e1860a126d232ec1365d9464bc0bf24426cbb48d170192a194f2b64dc17e8b91620d231174fca309f9172865193e0bf45c4f97916a5d93549c0a330c26e4d91691895a3e9c89182fc1dcbb13917629cb38d722d6d2962a210623d2759462a422469f853d274d495a668892d)))
(br 90
(k 8 21 0xbd51c1751732c4f9621169d8ad27228e97831a56204498c3030c244938bb45c3f8b6a422c25e88ba4a6589f2c4518ad272918b3032c9f96653429a2b4cb1762843f95145d4b0b32669586298611752c1664898a1fca492114d4acc689395a91a2209397a4ec929620a130d2b13e1ec518931668985c44e465a4625c2cd333143f8a32a257c4cd2f088973096996ab94d52c45ca491115a25e59a664dd271494ec2cc32d2f16d4949c89f44c5b432d1711718a578972be166255130fe958a589b93349ca992514b4ac9c93b09548cbb3241394cc32498a962bd2504913a2e667d4d4444ac28d3944c49c5f88e94632458996688e1)
(k 7 18 0x551224e48d5b49689597a13213a28cbd4642145196249c1b51148c28e232919620b11662448d2822ae4cd271272f4a89924848899615132c93826c9289bb2661d2314d52cb1895af62a212b5349514632d110b14cc26665a4e64a2e2a219693925061962495232725682b49b05996226c64a4e4cc909d22660952b4a5a56768e1))))))
(br 155
(br 78
(br 105
(k 1 0 0x0)
(br 116
(k 2 2 0x33521)
(br 112
(k 4 7 0x2222542791322e2663f8df)
(br 111
(k 4 6 0x1322ec32ca99351ca26cb1)
(br 114
(k 6 10 0x22a0a3932898bb4642445a9230b528c4c856976888659190832b42f91330c1768889088a9464bcac88530c4c9132c42722648112526aae8b518a32cd1)
(br 102
(k 7 17 0x928bb097a32618ad0a118627c7694b2562ed394540b127651a2a30c3d95b2964b411f464bb11e2465187b4cca1891a566088aa2e041a424bc4cd2b26a6182924e4a38bb26c348994849584598a4644f93348c26c4f89915a171154bb26a93a222424ac579191274d4b289c829ca3304bd09b2c445d2f09f1361369385689f28c3b91744513)
(br 87
(k 1 0 0x0)
(br 150
(k 4 12 0x1465a4a4889a2e465211162ec59cd127249cc1)
(br 136
(k 7 20 0x958658d14e4588518d214648c7913318a4ac9909124c474c3065aa25d96a14e2fc344a31261a44aca592322e344cb07f30c0a50aa494588ed164474aaa9651c28d8d25e4d44fca5a2e6581ec5196a29c1dc4f9968985088b24695844c6326a1fcc34844ac50d270aa47c9a976464c1)
(k 8 18 0x4c8047a4e65a4228cb125e28410268a725a865a322b42f48983d94b0991da4742d45389928c26451a2a6592b11d30c18a9195911247c4d5170994ec49d2b22d21062a8268828c95a2a24289a7211528c22a525271a2659692b21469c8c355c52c31428cd1242224b495926a45d230cb4aca189592330c32ca193949d3f0658951424ed150c6246389352865d832c1f4bb24e4fc48d2b28e8a92f12347ca19172268c80f63f81dc9113e5bccb24e89889a5648c48c4751312728c6888984c8a532c62893186a081fd474651506288a8aba9293951123464cb1a24ac8f865a2e11948cc322c48c4544654149c9c9172a250cbb4ccc1))))))))))
(br 50
(br 105
(k 7 18 0x324518911764d85ea3e4cc26c888a349c245130c11923884d8ee11f2f48309b15e28c5a8c11f426c4f91207b0dc3052309e98293860a6a26a89889946444334768bd0ed0ea4f4c148414648c898a51235bcc92422d4488931862bd2f28413e9a8cd29c748e5)
(br 114
(k 6 13 0x61828c9b2c49d8c10c34548c84644a94d28c52c3da2226d132562b229a88888a926884ed2314d44c418999824acc905199211614d304a308b30c23aa494b102564bf44430d190a326a6888997a26ccb0c12322c4bb)
(k 8 19 0x2462a28b92b324524545170a89966896108e86299228ccb13e30c1468e87d15e68a2228424e649321921164fc8b8ed2c62bd112ae9896a38426465a324bc30c4cc1925d8939469192b27c52413eae8ba288a497e2569687d07f1c2176a4a2e0a0932a6911344282659da60832d1118a44c7083f88a9462224cc1ad2744c9588b1130fe1463b5111132644444884aa2635ca38e622248c8b91629217420c2948f3b51532c44c8aa320991c228276a2a4645e976608918bb11929c6b889942106628bd16a24c4d95e3a521088a26146304449571132224cc3d8c1276a195925e4ad2124a16296822e524509612823049091948ca32568a8648918a317a2548b98250cbb08ba2a618e933416a13e70a2228c668bd1761232f462a323a4df)))
(br 64
(br 105
(k 7 17 0x27c29c2760e64594e37c938cd4843e9823b41227685393b27cac87d1125a85399219a3a497913136192a586b2b41ec03b4e48f94649ca29570fa4d8af09b5bc2768995b047a2649c7b08f52c1ac7d13111e4180946b0648ba9787d26c2a24881d9925195a14a2881851311322499844a324f44192108f47d5903aa4613209b47c9a8aca26518c311e07548d6f16a4852f13355c939425e8e5)
(br 114
(k 7 16 0x125135544d11411829c93124217d28c28cad444092936918c128ca395926a56c1f5112564cd190c108b0ad4451926a132ac89c91215a5893b12d16290986286648908c11450f2224aa92126a33511093a224853912b1351424448a87b28c244579368c828cd132513)
(br 111
(k 4 10 0x32c2466585189f464b123e24c4d8909c21364c8e9)
(br 102
(k 7 19 0x12327e314588b525616a2bc5194330ca5a220b29391d25187b2a256ca593525688a4e4ec30c74a66061ad62f4a32f656c9d94b47c48d1707f013657a222fd4116a1322725196111150ca117a29258a4214f5253519214674a2613e02bd2348539284c489109393b18a919822823051309b2c41369c9492762728991725664a2a117324618b11da5652d)
(k 8 19 0x14a458c90989922649091115a5192f0d115a8984c8e130c22268a9202d5134e5910c552438889062a224d5231863a444d1905246d45ca392b24647c8c8518518ba28ea583695e8989593b24632c5896549c45aba13544cae851a221ae5793f6345bca593311148c9f92717e47c458a3123226658aaa2e3a53d1512861468f92323213344ccb0a345cab93f24e22cbd06194a768504aa84f9632aa1fc99272518584a32725251325613926227a4f9a2282628ed256458919922263849302f48988f23e51ad649c9993b11648495a320951fcaf89f9574647088b30d150579c22a29a91922a49c648ed4b4c1)))))
(br 71
(br 114
(k 7 14 0xb116a30448c8a8569365192123a056936519634441224da260a54cd4b0519623045691317e418898f616244c56a5617a2262649286f304a093118a2d411c2943196a224244459461ec2d49918a8884c94b4544ac5a9a226ccb)
(br 111
(k 5 17 0xbd051ccb15a8ca465245551723a47ca58931364d424e6289926a888569a63a42c4e1)
(br 105
(k 7 15 0x11f0a10912764fa4e116919131462de5394b0cd0b626a6086b2961fcad0909390c648ca99161eca58ad12127cb50458fe6188a8b193328e55d2327a484a583047d44c8f852c8995a1446496324a4e527113296ac89c92f0a112228e4d46489f4ed130ad0766086692f4944ec56a4e1475ac918d62462465094922c9994b5bcbd)
(br 69
(k 7 16 0x15d25616318a8a94f0e628d2322e47d330bf87f22e4ac61a2aa5853c61a6632c978a355c11558c999464ec9589a87f0a355cc311f52ccd1331963352d0bf08a88a97a65852a562422325e89097e4d52311533428ca1121232324968cd26a5898293835ccb1864b444498898a4a28c4955d167146918c314b4ac4c8a88c512b073264518a549c3051d127324cb454b5)
(k 8 18 0x32d31064946689391c20c31fc2d8b18ed25e4b4730d12222b5270d124e1fd511e415a9986222e1fc146999a22184982d51328c9586585a94645c7f14b17a618430c355c444918bd23e4648b82448b91d13e658498751fc418959868984f9571ed330938bf22e2c4cb27648c4996f12144c61844c32cbd4cc16293a561dc9d9171a23f8998bd27210c688c352c2548c89192712744c9997a2261492f48ca4e65814a5ea926891728d1508ba263444f848cbd1574848b93522658ca31151a2a58b66083041ac9a92149c8b9630bd1134848f93913b4554b13651852c58aa24ac6092d0a3a2648d152de0a344c91a4e0ee218518b60fe28c4f96b0b65bc734cccd)))))
(br 43
(br 114
(k 7 16 0x15a4e51548c28c9b19656c4ed4b2864cc9582726198226c50c9aa321465894d44c48c6588b32428c49499196196609a2242276608c9256115504ac91d26a30c65a3250cbb12313613634513056946658a1865a6698849ca10a15ac246a19151f4c582d52324a568ab891a8662caaab614368d3117b58ca5976162162a1913123286214ad09b162668b517e16222c578b53146584549952c2964ca6615a28c464cb26a18cc130d11)
(br 111
(k 4 6 0x5e946162658af1a613111732cbd1c23a4bb)
(br 105
(k 6 20 0x9b49c4d415e13b5bcb1ace8993111630451a5e4cc4e42b4a309cb0a1f4c149c4d5252f44e47709b07b0bd22ca99276dc1ec4f47c0a12ec8b1632f5211d223e53923)
(br 102
(k 7 16 0x3b2425193f2662268c9170ee2ec45822c28c30cbb1d23152348448d170ee0c12c690a261360a12546b8ad2ec3a4589861dc8ba5688845d1315a30c5a8af1622ec45a5a16b4ec2f51327e4bc4ed2b0bb45c76820c0f661a2e95a220bb04aca122c628560fc299130c92549925e22227e5ec46a2e5185d95a24e2ecc148d15)
(k 8 21 0x45c4f49544453927096a2e51828c4ca4e45d1d016952ca34740f651ac64a92744c1fc6593317649cbd052ca32545d95e0cb49c32c61a4647c6293b22c8c8658ed11119619648c2c48b923444a08a5a625d8a72d4688e10939162222545ecb19330fe8b93f24a5d9131a21172ecbd3241491425a8bd1573247097629c8992208ea422ce344909964a8b10bb24e47c898d12f4444659165189d92346430c5d895922464588589172f4ad09591630c898a31a2578578a3064976344568a348c8f9131c29c832ca34bc1fc0d6625212624452718a30c708a887691124619658521276938c322e24e62a9217a44d390ab9462de9f89f97e49c578539166884cc9397a8c828d1324e48cc930515)))))
(br 114
(k 7 16 0x48ca392f29a4e49913b304628c90c932c3054b4542fc50cbb1222bc4f8a18c310e27c3d8af24619630cbf1622eca30c3314146919368886086597e314588af106051ace2945789f2649b44c1465887d2aa22c50caf0af314d1)
(br 111
(k 4 10 0x6584183f9965e8a709f23a7089b19a314698e9)
(br 105
(k 5 14 0x9193927c9b25e294768c32642f49191326a648b5121304888e9)
(k 8 19 0xc11d22c5130bb27c3840fe528c516249c162619168888e93e11125427d6b2961ec458bd18a35caf13604c9964a8bd28c8c84744189b2542f650cb596f3045789927c27632c539822c4a30518af50c9c8cb2f432d2744c5845851d27232c488519ae1ae6184a91623a27c9ea2233435cb12d435c918b11122224cc35c31a2e0ee9191f0e260858a324ec7097622274a4222e266648c323e17a9d8648bf48c7085f8544b113b49c49d1132c9c892a4630c8981925194e14eae8771165cc899a2384b5123226978689131465788f82f41c4c928c908791222c462a464bc2c4c308ca728984c8f62462eca5a2266829447c8b92a5d8932461760992ec8b93e52c5388ca7651893a2613b0ec2ed230f624e4643d86f16a4c47d22e29cbd00e4532548b07092a1768c93930c4c4898554898d659c98a42324a893925e45c7091932c24c4598a0cb25a19629c62c835251d15e27c9c8c508322cd130515)))))))))
(br 162
(br 104
(k 1 0 0x0)
(br 64
(br 105
(k 8 20 0x4ca2205f4bc9a856a1e10a4e5132c26496625e9083693530415a4e51f26a54c14e8f89b1669d84e51f16699847ad655c18220c3d86b1468f88f91e26c6192d09d982898649662c690a5e11f30452ca0a2688844d2f1472765a9550ad324a13b44d4e90a12ba5249197122a4c42262cd192922b49895927a87851d1329e4549e93123c2b648c9daba8f8b381f4a1704d4899050af654d1f2f223ea892111f15a5756115d4f42968fa62122a48568bd91e54c45a9e0732645185049907a1f5390994544e44c83d0ea48c89942113454ad2cd2f01491911323cad10e2645a88b12e608569be5e8e5)
(br 114
(k 8 19 0x1ecc306f9624642f4444b12725192726c2464d8ee136479530b152c45d671434ec22ea193b24e5f94f04c98643d3325612a16a27a4b5173242d4649320c11432f5172828c89d136232569390b79221e4c095d2965649c9551590a32ba8c9821325a8c5444cb04d97a242494be8bd2aa2d4c125a544264304ad2ca2746289a84b89d2725e9428c828c6097a48832c9a89b0f2186ad9850a148cad15d6242644dab219662854462a3260856ca113618a488d218626c658bf1463053913913666a22146304889621464d4578931434b4588b532513)
(br 111
(k 6 17 0x264aa9662bc5893931422e0672b2658951662aa8ba46246a18659474cc4d84b847d332465e95d30cb109c9664ca32334748e1)
(br 102
(k 8 19 0x1211433250f05e9929c84191517e6082fd1713628690a2211724c4ad2f12f12f0e625c9b0713049e89689b58422e9694627a50476a4a14615a96897a6aa88a4a2a6486289aa4e4553917917a0c55044d9354e428469292908648a09465889c82d53915e24ca4a4227299849c56933525174451311112b43c13652441a1e2869c84190f4448ba424b409d15e508792669ca2609a95a3c9132b24449081e51523c3493913260986056936a085784d97a8989899217aac8c688b12a30c9e89d4444448f98a2422b4aca2a09b49c58d5b24247c49cbd2669a8325154ace9)
(br 96
(br 135
(br 101
(k 8 17 0x2da27e5184e949042a6a1f44b9274b45892a1224593d16a0c51f412e4aa5a1929e84596212d5049a93e08b4e49d4ac1629593524a28c0c63c9192546b8910fa5684d54909ea92296568628bba4e34a2224e4c89a8c55041f44c53d3240a5a929389710a314bcafa1c49e93527427493a322322329a9274b51705389f1162641a4970ee49c4193a13a6284e9652fa5a8a08a1a6a51d2d052c9186513d6f24e2d43c8c510a58888a7a90849ca30de146418324349461bc4c8389161868c89e1ec3b84587d08b1864192b15a1dd3904f13a1d28c95129c262a18c223213a9a92e0711192549f9462644888b1d217c6b8771fcbd)
(k 7 15 0x24e23228e52c9da4217a4ed490a327c2b45385394662c254832769a84a93525e95a2606b44c9f84285689912e5ea5623225c7d1352328f9430958f20c64183c94e47c4ec4552b4642f4992542564d4a729650d1730c4589c92725a5f4c49592e25243f943113484e912b242628d7))
(k 8 20 0x9d89da2a4bc8f88aa4e24c46493a464cc14e2fc11ea7a4e11948d1f1394bc3d893a768a9464d4282282a98951d2524a313e4ec9589392516a2826585e93b25c5884c8cb5c428d5915e3b5210a31d29a80ea2752150457535192498ac847d270fa2b4b696318aa08c90974d428e9a95e9c8574a329299a261464cc4ec8c953242047a422424b8ea19c5693352d1311927e12ed594b2264ccb1a5622a25699a3e22cc3058d492861a43c848a764646585e8cb1da282aa86593e0a728c579064ed130939966ba424ac20c1fd1530c6493345c0bf22d492721172c627c93a9227252513050d392fe5554948c13a4189530c14630c6585798a9c8d704408b1e452d9114b315393b2c480889e85218676b52286aca424c48c9334445548c9712b223c6293d16a2fc5255112f47c2969a8692b25248ca263a52d))
(br 112
(k 1 0 0x0)
(br 135
(br 90
(k 8 22 0x8b92d0cb050c938a19624f4a89968b84b95130c6ba921232641271ec4f9515253303598a18ccb2cd112f222e5455908bab2509132560f25e85651150409109d122be996285112a64ec95844462932619130a1222588564a114e244a48a49590be1dc3289112a29ccb0a199648c8fa222346948461c27a4c8a31864446b8a712232d214e414e4c48b946286504455390a593b28c3d85690a46899133256238550670aea724c98a59823450d170b148cb293b524162a498a2f44953d13d0b328692a563120854bd2b2ee56ca596b2662564f5230b159450d5f0c5504a3a6213d4c53932cc9)
(k 7 22 0x9b3a49f97a1d2628911334d44a92b1532563a43589326445917159089a2a5e885074aa64649892f15b5249f8569254aca18a395d4d44945688545cc905e9d226c9d05e89b1167498a06510a4ac4649915a64a665989580a53122a282929352cc28ca714126262a4622615a22a9c87b0da1154e48c8ad264454a32cc4e8792843a42f474a2648d2104cd3f3a5111211d248cb109097a444c3))
(k 5 10 0x9982b5233144c48d2cc2b4599422925849ca2609c9510c6649272cd2b0a12264944698618644cb1))))))))
(br 78
(br 116
(k 6 14 0xc148416658823e45aa60e28c8c103b16f59c8991f0ce50d210af2429f97a24266a1e04a9822ecb14544845d887966888d3)
(br 112
(k 4 11 0xa727220c498992321dc4a89f0cb0e25d8df)
(br 96
(br 105
(k 1 0 0x0)
(br 101
(k 8 19 0x990878b545c588c528627e4bca1aaa0170863293e16250c950770652264f9324d54904b84144459449cbd07f4449918a1c4264a1832aa2ac85d9da099292a582d1625845259118a24862a5a4d5210b78d20fe4c8ed0a458449cbd0af9511da315211211241a46d25aac89526a1c8aaad20712f49a9252561469985e86924a1f47689949c2d513076aaa8aa7202597a3491724649c3a834ad207f49c3e9321166291126aa08878bd24212143c594bea8631450d111ae54d170bd13f5044542f4acaaa588c522e4452312121e45d130879622468aa5610f4849c96528e4949982de87913565172224b491b1a0bb43c3a9114d519)
(k 8 19 0x13528645c26a29d3944c06922c4aa464d499a224b452c1eced0492b24d4a1a464ed2110f22a22e12a8793f4cc2548990f2f519043d192424e4464a150c3485e86689f0df45c908a18df2f5191172b434a3e1214448c97e35cbb044c754643484a8a103a9768c8898d22664584a946889261350d22c406150c8ba324a8ed1ae5da5617a2ec990bd0418630e225c3d87f43c8aa7208fa6a9c9161daa889088b524a089c9214441a5170bb2422f49505891f1be5e847a420a092a8f841a8687858a2e1628982c45e8a127229c8ba1e1064588f4d415a4aa2223e6ba32264c3)))
(br 118
(k 3 6 0x48d111a62f4a48cd)
(br 88
(k 8 21 0x3c8e528c6691515915911ea18d224630d2f0518469ca45c8a9664c88508f0b321e4ac4f54318948cbb02d50f25e504918652f4a32264d4cb028d0f32c9a82fcb527c599131431550c32cc28d330b315526c5da86a48af88b891986a19412660f29aad20ca4c9ca88824625d1726651c8f86fa4e5746697a54ca493525648415724a4d44d865a865d85d8b328c2e97a2865089515a2d66fa1e1962cc2ccdf0df47c3352b45488893925222898928df2bd19)
(br 80
(k 7 21 0x3342666681bd0f15d18690848d3924250c4199a4bc50cb528cbd10a05da4e668b326a4e48c92108b9272d48ca1e8885a95a34c02b5332cc9387f0e228c3a88f17e48c4d8d209c87222c319662884d8ad2ed1111a4841764e4a32f4e5061a222f4c5)
(k 8 22 0x4f877334314569ca5c49916a4d416a9086291345c34cad09f33427c6d025e2fcad242574b524628c57a4e37c8c9131a65988c8464ad017c2d144979251ec0c51453316c9096648c09e2963d95a1dc6586f44c44c9f03d9665782cc4b83da5e48cc50e21669383f9265a84f91628c32c4593f22e1f44197617644ccd39445c6286289515a47c53a1e26c2d425e31443d272d549136464b3062a962dea191f1369085a95e4d4518df02fcbb45c56935242314cd0ad14e8984184d47b11325ea596622e4d88b0184b7a32568870c50932de12656a925a4b517e4d43a99613666856a4628ce51a648a22028eb08ba6842452317e5f43143884117ec88b08a25641bc2cd230df3145f8cb50448c598c517e22a394cb485192649a9712a2184bd)))))))
(br 57
(br 116
(k 6 16 0xbd1210990f21362bcbb12e1f4588a3131334bd06695e64a1e09f95e2fccd09fa1e5d93319231493a224d419a9698209b162324bb1828a8d3)
(br 112
(k 4 10 0x2ba8b89913e1328884fa3227e3b8950b52969e8df)
(br 96
(k 8 19 0x5f81354ec0c647a968991f0752fc3247b28c14b44c52d1122a47c8c8b7a6a51a464a84a828d154ec8309da26226a593f11323211928cb5a2a9193325a37ca71171ca27c4541ec27c954842fce544c930b122c13e5f82768a92126a4aa3e17e888c31730bd47c3887748c1465f8fa17e0a32fd230bf4ec5790612105790630d1726647c9550cbb1ae22262872889a4214644d1510a1ca4c9191622ec192a5951222464b094910a4fc6f8a994309544c888ed48428d351ca938464910d21e42624cd152ec49897095394394589322aa5a82f4e50da3b43e92d22a2d4c91ae8b82328aa265399609f47c6484eced23ca493507b44c918bb17a264d3)
(br 100
(k 8 21 0x2cd4343c8884453345c45408e59d0f14b50c45c8f4cc5396a11713d2cd272a20aea965cc52d49047b16a98a327e31658a4e5a84685a97a50c49ca884c4b50b54cd4345c50c99a6a2c24f53b43c4cca1a5a05ea4a50d0f0aea8645c589534c415145d0f44496a5e1625d4ac893a2a54d1932c2baa18a1a4a1732cd1108b2fc50d1712753c4548884591e29c4989391528cb523229296a462924b42f51544c31411a27c4c8b991326d0f0a5a2a50d2725a5984948a96620cbb2bc28ca184bd2d22a8984551322e22e5da4a21e8899a12227c232889132645e91712e24c2662268b97e26459923276518658132599228898a222578b105893548ca593b2ece50b3a1e2a691872a26444d3)
(br 88
(k 8 15 0xa484dab23142651f1668a92f18648c395430b327630c4bc658a316626c2765e865a2e4d4bb50c5c4aca46878a3830c792922642d6394bb45d4312745450d5323e196117117454cb2f4928e517d18a49c8aa929984848b9352ca52445ce550c5f94f23e91a620af0a33949b0f2214394b30950ee65a2611527c8b8df26a33423ce51461464d857427d4d394a493d0fa30cb30df1164cc599960e518a4f43e9361ac4a8b319689a220484cb038976a1a1e5e849cbd17643cae9be1be14e5189b17645c3c91124291828d3b18666826ccd44d19)
(k 7 16 0x90831966314768a59a644c4d8e509f13629ccd4442d4bd11137c2d44a8ed1be394cb0e5113335190bf28c22a5d85d88ba2229e47d1514322290815e909364eca5a26668519661666f824490aca2628a84134c24e2cd1127210f24e4aa865a817a276a192d2ec5385a946878752266581c4bd1192824b49d8bd26ce50b51131365349692f2722425a93111137cb331499))))))
(br 71
(br 114
(k 7 19 0x659462b4508992c626c58a2e4cc1ec25ccb1461272cc5f89713328c4f94b324608a11621662c48b0a345c2fca1a4615a22e58936888888b330658ca9a4213928c3d83d99220c598b108ca4a2c49b12552c4844654732ca6829e5998a2a261cb52ba1fc4b84f99a28c2cc4f8ad16a5f84d84c96a508c68c6a963146598215d26c668832c51144c24a89921091196324599414652b)
(br 111
(k 5 10 0x9911917f45c2aa196aea3223259a464d4b1135444748e1)
(br 105
(k 7 15 0xb513e1da48823e518792cc2b4888a7a469a99252447c991d206b44cc11471829085692f1665ccb384885642b25e4cc1ac670ad17c0ad7f52c0a122c28d3b19c3ca2a29624624a9dabac3827633aba9c89182e9254ec45850a4220c9992e8f81342b07513e4944b8a21222083e8ed132455612a248454447c8c8a6a464f55d15d2f697836a4a48412e569da5084889c942648508751061f45a8ad07627c4e42d92316a27c43a761ecc144cbd)
(br 150
(k 5 13 0x29689818226a5188d17b4649513615a3b89f16212a74a2622ccd)
(br 69
(k 7 20 0x30452d110cd0c11465251918a5444d85092e117314b511708c9469185e93b28e58ca99172a24ac62982ab82568b8bd142628c1146a586496638515014b32cc9132544c12623a51516208b99251c4fa2a4e4b50cd4640cb45d2319a8893523e1822a65aa5629e0b10348ed48cc1454cb1ae16a9d91f256908919362cd27)
(k 8 20 0x65827c2b28c6d12e065a4e4ac3d93510629c61849d23196a5a2655c3397a1967684b80e4cb19c498b30c328c234628f208b9923391312e93889890a56a88e1051c64a4e4ac49c19d3345c49ced32c3b845ca30ee58c3192e13d12e52c4c8a716216ccb0b11fc2f4768ad2563589392624e1968c97b23e24e358a7a9651a460919461461f5191065443d97a132498ed44c23228caf97a232959212de5442f451aae52c8b8e130cc145406b119455232664ec4d95128c08c8e915a6455126c4f89518219d2727606094690864a4e22e484748ce1e54b0ad0ad272484538b51824b8f60a32f618c5889f25693906182998908484324c10ad1925192a1824f89b0b69387724d1307f0c10bd2c47484a9468a82f4a319c2551130ccd))))))
(br 116
(k 6 15 0x2b224a2e84549513d1624292d2cc628c10999621d52b26a23e5e85e93525a89850c579323041321b50f4644289122a9084d89292143c62885122454cd0cd242888d3)
(br 112
(k 4 7 0x2444ca5a0b545d3d10a13e5d8df)
(br 100
(k 8 18 0x8b81966296a29250429e659734cc9f88c94917e9da4e1768f8658b10e22d41fd1115d176a091948c292494bb2624bd2b0b317657845ca333448c2ed1f0a7a4e8b898a5660a2a28211728ccd26a8985744c52f13322a889662f422c3e92517a50c3f8539264c44ac4f4889960674454306d222244992ccb505988d27a2c5252222f49b0cb06d11a4543c8a18ea0d622cb527632cb30b32544c4bd28c2265086b10a22617a6592a1963d87d11660828d131824448b99a0c213e116928991664a89891f0854944f4991665084888526c14948d432a2304999461665b4938a4a6a1668c8ae848a324f42a87950ccb2ed0f09308b0cd44ca0a662226593b0b348c48d0f2561268b8266244cb2cd191821965d93d262222464a339414617a28d7133213236aa624a4c55d26a23e27c13cbd17620cc1222394d3)
(br 96
(br 105
(k 6 13 0x22a4f9420964886b44c29c42a1e1429185e86f1211ec42a3e226388358ed10e53c9a93324656c53829c4f94219d131dc23e5e90f1f426483)
(k 8 20 0x162878e516a1f4c317a14e30d131162ec3b4bf18a24211f1ae5e9991ca25490a1e3148a89a8ed22aa48769175641ae29c5191f43c8aa821ca12a91a220e51151d47694644428d4918a898f205d97a4a85e93e17a89821e538bb2f4a30c32268885392204b8bb0a344d0f2f430d1122a5089591310f09730c2e92a588d718a8c81fc898832f42845d8f23b488861a9217644cbf18a34823e2420d68797604743c6f8af17c8992a07530c5e8df2421b45851329c29c7d0ee3944ac8b4642545d88b10f4ad270bb2fc629321351e43152d24a5548a8588bd44c1621622d4bd1e410e588911a48a8ed4843944f4969492b22f50f24a24e8a93207d18a4c9890b126a3c8ae93d0e51e4aa8728a71f4368ed0c52ba4ca92888394454bb26443d110990d6146238a19765e8a711117aaa8d709931443c2f5271222543085d18a1272f44885d5bc3154d2ba454b1464cb))
(k 8 21 0x6996a45d1115d52413d43c6992b111484b50a19272d54d0b5504990ea11326622c2e84596a1b49292d27a504992f24c4e526a234564519493b41228899a1be334468d3146254618574b32645da3209524a1449894118a8c82ec4b93d3942d4564b89ca4c88c99a0cd50d51099504988d3284a68958288a1136699172261c52f0bb32c464df2f422e5a80f22d41a996454bb0bb2bc62830966908234991662ec25c8894928ce50bb46430c8c8bd17608797a8c9466682648ba861ca8887289a845d491661665da8647d0f48c8c92b4c4b1))))))))))
(br 78
(br 183
(br 105
(k 1 0 0x0)
(br 116
(k 6 15 0x43c6588d13b1968c88f17e2268aa4226c88824a8797a4cc939591164b48a84fa226685f8d71969f854c2864da4227d0f2ec0de878ad18a49c9793f226598d1)
(br 112
(k 6 19 0xea5389990630c4488f1ae1026586d12614e3b87f117097264a51622662c4bb93e22235c918b593f2824cc9c8ee50cbb12a23a6f8d1)
(br 104
(k 7 19 0x4952441841a722641f51321e2cc0811cc46a4a4548e827906554888b8a9e14358c50c3196a4ec8b83ea2a04f43cb329e554cb09916a554b49392fc4cc9ca260a55249c91e22653cada4e518b895e26c50c889152765248b9270889622829c889494022599321392b25989922245c8a8a532ce5)
(br 136
(k 8 22 0x5ac2fd4315722c3b88f14e26ca592f0ae9212ce3145a95b50ca58a71ca22c4f87743c2d24e4c10c10831a11825a44496a1824c88793e182628ed50c5553f10f4bd2106296a8a95b1be12f1322fc5d8c32ce25e87a86314e50a59821213045aa4e4fd3332c24a2aa266349255643141c4b11da26a5dca7927305490b5133304890911e418a9993d29e554d19835ac28260a3226649c9932c5096345c2543348b13e21e2c42968a8c515515518a4c9430812d450ced14e908953048c8df32c0953048a8cd48422cc530c3149b2b617e32c24e909825d830cc50cb4fc4fd2724a24e8c88ca668b845820c47a8649cac9621365f889122264e548c4842b49513e14b24245cae93926ce50a19ca4d46295113e4e49999616a4c83b8b602d9461224e42649f22e6588313330d2130513)
(br 140
(k 7 22 0x1be35c37d3b0c516c23c394879324589189d9be588c58bb25e4d48b8484a34ecad90f3041332550f1ca13b43cb325e48d430b10569ca9193604581625e9164e4aea4608722c6308b1dc2f49517d24e55c48d3324a5249c893a8e4f82c5232729da2a4d4c125a50c8b84c862d5512150cc115a31453a1e15948cdf1ca6584844850f32c11e65a6a474ad91713b21e66851a4e182498b30bd22e2549b15e12150c1f53939513)
(br 96
(k 8 24 0x12d210479434848a90f1ae618df1131cc4843b52c0ec2849688f22a9c9414ec4cc9d92324e45411d12c9a9252aa4ec52d3948426a4ed2113e8792744c43d5b28c0bf28ca78c5126919160a31234bc9d97a44c2469cad24b48a89aa4e574a9849d414fc4f49293545c1392aa50d0f52c89aa224e29650cac92d12d22e9a8c52768789aa5e0bd4d51352424e53c49cacaaa8a92f24a24645d4b11252413d4304c94958c16448d6730caf85b48108958cc593514a1dc1b8a58419865e89913ea185fc594ec50c45c4749c58ca19ae12e2944589f26a29cc543c14b48d1524ea98264a78ed49c8b95f26a50d330585592c427c9912713e51c4897a14e17a44a6a24e8ba26908df32c0485435049514224a9c88b12727cb995b2ce87849caa99659c3e95b14253d1717e35cbb)
(k 7 15 0x64ca327648c12206324489a4e43ccb25e8a8d70524a327644c4ca1e6182823497132c50d250918b32f4951ae5d8af047a4a50ce505ea2666830d1321e1ca4d8669764bc918b313914319a35c4951327622d0f15e39444d1712722648d1528ca1))))))))
(br 176
(br 112
(k 2 2 0x2c4df)
(br 116
(k 5 12 0x4b50f24e21e2bc979270939768a9334fc22d2111518a464899822f4688d3)
(br 104
(k 7 19 0x14913227a11d11ca310e9c8428be2b6264a7143304b3851a3e146658c51432c427a3141f41065f93214a6585194e0b228c4a91e315412a24e44e565142142144bd304b487945408e17d5d2fe88899858a4a49c23c8b19624a24a9c9271254ccb3111314e5)
(br 105
(k 1 0 0x0)
(br 96
(br 140
(k 7 17 0x11f08f8bd2b266c9ca2a9995b04a9272ec5049a88b9592b62c8baa9231445d3f32c4d461a3e1869086194354c45ca743c08332c5088704a9065d84a8c522c4851f0cb27c18a8bab611718a6589f29299832cad8a165cbf91f28c32ca743c5ea7609097615947cbd12131617a554bf93923c116908b227e6299608b32c9f8aea3e61a2a4749a91748c12a8789a84984a98699a4215d2424e5334544852712745d13)
(k 8 17 0x11750c9c91504191f43c498bd0459592da62ca34552308a9355044991744c2be8a840859272ac86fad213543c8a88ba264e4538695244c9862aa1449697118a49c08e93a2e25409562d4111723cb3a92092825d674d46292d5241a496ab222e3149922a4e54143c49c9695d2a645d131be65832d0f22aa889180ca62a46159454b489945c186918fe4d4cb17623a1a417a659324e52723e28ea193b0bb0ee1643489918a2924e49193b0b550c49c9911d07f264c505da86ac93532c2551f0cb35d0f08e82844aa3a4ed4b28c28c7b0a125c1323d9061862b24a8b51328789991715f13e59c7f32e09f1fd0f09958c474475432e258c879155ec21ea1ada14631845c5e8a494a8eaa20b29a9960b525450d171022649a9261392f52744d21))
(br 136
(br 88
(k 5 14 0x1f4478bf23e5a95b08b96aa18909431369185a93e44c9a8b312712125ea182d88f1469988b17672919)
(k 8 24 0x544a4a1e47418a65859a860ce99a420ee13259923186544ac8a745c4f85f8b31270f2509512ecb510f1765282921fca8aba5a82ecb312a27d1526a5686282850f2cc5d95e37c4d413e2c8490a12463486190252521334196979da2428982cc3a8b544c2322d450cc3133314478a18b2658569250ad49d130712944f8af14605915a2389784cd2f52c8798a16c909251430c507b11c2da6693893a265981cc4189f2ce1c4564cb3148b1272425d93272818a05f2aa9387f0a8a2e8a95f081314cb52c07d08b45c2cc9313e93a9229c8f8495212928aa66093a5e2b6a59661329092323ea184542cccb49c49c90a865d96a4d412a5a95e0f2314df136166264aa8af11652c26449d332d228637c792d4508658c683e94316a1fc4599620c990de21c4f8a115e2fcc510226a1324644088724a554cb22a5689b394454a312f3b44841ec951362465199a1270f62d4ad98119a26c56d4b242728ed44c91))
(k 8 25 0x930b133472889915066a86494b11da2725e84d8b117a5789c9ca1ca43c39513244a31150b543c9297619a44c348879662665d899887a26928f60b244c588c52145a4ac82ba1e35ca188a97608109a2ec3296a519960df08f48c51d332a65249a92f2c4ae9272724b49082c5472b212515937c979212c49ca468a899a261be09537c9115e4849c95d226408979da43c5285895a0a32f4e518a8c811e6f9272664bc8f91321e589750df0a1334a495d14a8a8ad18a39541065976334a18116518a716647c658af14144d1525a196938c54648e9170b543c11608e30c51c5750f24e598bb32c66a321c451c7f15a1332f4c522a0cb44d3939499)))))))
(br 190
(br 116
(k 7 20 0x7d18212d2a24549e92f24a294af0af4fc282ae97a0c21765453f17a22cb109297a17a9f9463050f00dea1a822049295d0b395e29c184bb51c50c9909947c2bd650bb2950f23a4448aa420ae9962051513e4643091328225c3ea560bd01bcaf1763052127e27c62a1e0bd43c4f93f18a3087d504ac84fa2225a4452b11624226515334688d3)
(br 112
(k 5 11 0x14e14e64c8b55c5d87713e50c22e5d8ab91652c409961124a8df)
(br 104
(k 7 20 0x2ba1ca9291d1431492ba998c514e2fc24a7295523a4f49a92b2925782cce52251115d28265807d574e5444b502b63d9232cc56485394b195523a28d4b1494fca892d03949689291d5754314b10a28296ab61125391f28c224b88aeab2394cb143296a885a87291f52c4289a8174b32aa4485383c8f61662c4cb0791fc03d2bc5d224aaa922d22caba88a1e30444515)
(br 105
(k 1 0 0x0)
(br 140
(br 96
(k 8 19 0x9514303a8bd19a25d4330c2547d09556caa84a946418c509529d0f121176058a2a5daae2425191748c6f84849517e2f4454454a3242918d749c2aa4ad152b613b4aca094709328e18d2113f0b108b4bd2b16b4cd55049d414acc588e3150f26a24e8884cd21256a984c89f09948430c9509f4454305e8a08b14fc485574542aa90a4e314a198d26a91831456459143484254908bb6350f26a5dc9692345c6f9962921154cc43c9725a9584cccd30256caea6a45c32c1968aa1e1cc266658a71265ec9711728d210bd12614a8b91149d13)
(k 8 21 0x59a4e07d2cc459422ec618898ad176519ca3b48785e8af11327e4d92b17655c1ec4acad0ea27c4789b01d51749ca314e1222e8af4444488a9866683099637c1be2262cce5256335110ba2f46198a2941be504b30df0244df23e9792b2d257490966079146658a0921454554712ecbd17e1664ac5d95e286898ad089887986978ad12627c5d88b33443c6f8ad444768073122628b218abb9664ac578931462ec1169794a17a282bb8a08959335dcae94a24adc9912e20729085eb1a444cb19a0fa50c335591494fca99471594bc22265830a66245252462ec9595a176379ca4c89780f228e879961dc8f8bf264a885d1431961969194623c97848ccb37c43ccd2f424e27ccd44cb1))
(br 136
(br 76
(k 8 26 0x3f8c513d2c579292aa82a2cc5d8ed1be5a45683f9ca13e66830527162394628629232261649592110250c9395d15a598939430ee2b427cc51ca047394b305439479504072a9643c8b95523e4f48a9661162c8c13149095f0e532c8994324e4ac388659da2fc578b11941ca458728f648426622d492425548fa4e22a95899a4a1660930e2a4893a422fc9123a2b424a599ca658196598bf52c9291f1164cc9592130c2cc9083f8ae96630ce50cb48c48449982a184f8671ca2fca303c966104388389121ca569760938f672872a4227c3983b0b623a6092b44cb5)
(br 96
(k 8 18 0x9189587719622c5d0b11fc6288a9da2040318a31be5a9022869587532c5043787d2ec11e196909460cb49c3a9762c8ed02fc43ccb18c5904f9215949e93348cb10bb0641760ca2c9232545688f14e3b4c35241862ca2609990f52c18a878ad2d28b88b92750ccb04717e1f4568a12ec45c9993f2424f450d5948c2425088a99629c6286587f18a87a560a319629d21186898d211e22c22cc30a74ac7689084194318c1743188f0fa9a8878fe314769960a118c9397637c89)
(k 8 23 0xee3482fc4a83d877284691364d5690a1174bb12713e898569022bc22cc312312b11724634881485590911863c81fc2849b2b43a9ca0ae9492d23944f8ad49c6188e06592a2b43284cce5285430a11492d2598bf12e2b52718c2a8728fe29244c518c31c4166319230938df2425992325647c498f222c2cc69226284389152041e41663c921574929553521c4242938df0e650c5d923049c47116998630fe1c44783da5629c092a18ada4e1cc3f9690e265a961bd490e544c0f2938812845d08987f395592d41242b4204b50cb5e45f8729662849e8d230c2e872ab2628b49da0b2050a422ec3ba562555919612a22c508bf047a42668d244c2ec5f88311644c6593e4d43c8b304daaa4cc18628c9b176a1852c7914b5651301e4ad50c4a93314323c26d5909b2fd49394b10a104ccb30be44c3985999622c166729423d86f2d44d85d05a9962ccc518627c168729023b489)))
(br 144
(k 8 18 0xa3932a192b26648ccb123155454618939322fc6b9432d442857461a1e28248c4f93b1764ccb528c2d51f11544c57828d131320b28a9ca17608528ce5284284cd02be8782550f30c9391f2d4b11da186668509ca45d2f1150cb4cc10293a864ec25e8aa56055dc10ee3f9964c84c88b9555644497652401ecc350cbb254aa9270a5858af2a88b1a4e59c9a849cb518626454459cc30ee2654b176a18a193d0bb4ad3b32c5445654335d0f14315528659c8a99627a9aa4614330c1dc2388f1ec28c3b0a316c4cd3b25624e27a51c4891d13ea18a1aea2968b85aad629c28e9391d13e4c8bca6a65887876a8641850c81052481186a09961595751d1324d49344cc1)
(k 7 19 0x44c22617a2eccb14a22440a1e37c44d275253502f4d1913524ba95343c96a4a26a9f88b05197a4b4898898a71be9a93e17a17aaca2a04fa6a8791347431429c659325a4449492861431762944c90617c629670ee12a25a2c9750d212aac8a4a5e06918c8912f26452cc532c66a1e1794b51345c17622c3e95125a20450c49ccb0594d4b114e24c25aa19860952ec870bb33462892a2626a97a1e4752b))))))))
(br 118
(k 4 7 0x4ac659230a325e60a2a45c4ad13)
(br 112
(k 4 7 0x1391194bc55d172865ac898df)
(br 116
(k 6 19 0x9f85392509b1392ec17c224bb14e4e52515922c9d8a32f49f92d08b0bb2cc9f09f3050f12713e958d10182a093b50c2ec9914a19c96a1e45521051a825949682f54119b25a50c97a428795922a668d3)
(br 104
(k 6 11 0x29c8f94316627251963051a5a3c860843d25196a0a2a19643ca893949c524538771251714e417e29ca30f2408b1454b511509ca6a65971135504e5)
(br 96
(k 8 23 0x8a815930c9d9274ac564d72f45389f0bd28c89a1e0a48754d49f9762045193b10f27c37ccb065a56898106879761866b8a311e29c89889a7626a2d837d2332cbd08a92349c8792b10f30c8f916a080a192a0fc2548b4acbb09547c2f4a712627c51a1e1161622f4cb25e4ec3462c5654ac4aca0a4e47d1512b24e4d51346427630d0f1570a52664ac91a4e17656c9d8cb50c6fa8244d17119022d190c645c9293b2fc3897614122e5b4629592ce16b2c4a495705a4e4264ac9492722c85298a91a2a634494a493d52c49d3b32c454c30cb50c2765c4a0a4e30d2b26a1868f80214630e24186f30d432ec4981fc8b0aca825d88114a24d2b24628c628d743c52c2644a8bd22e9382da1e24e9aa26908d3)
(k 8 23 0xa1851a4a44c5788f0c30a88a3a4e5a99624e5989b10a16a5190f2262bc9a82845a946265432c469828ca1395210518cb484a51131a62262ec2265095967409b484c3176c49465d41429090a264cd0908909232265189090a508e51be32c528994e4568c511308a8cd2c42f5392ec5084d91e14218629c4d5131250913124e4cd454bd05e97e2cc5893213e5694624a30c999230b3264488a12bc628d30599325049a8bf28623c569ca1132643957725a16249c4ace54544d93532d19)))))))))
(br 169
(br 64
(br 105
(k 8 24 0x5697a56c2f8770fe2d4398a721e21e6192115b27c7284f88f14647c908df2cc5548f89389c84884b527324768b50bd43c8f9461469eab6484b311f29e4798b12755c6088f9be3a45b01069794637cb3182232448e91ca1dc87ad62ae4646185e9422b429e97a3e296918a715548425e2d456a461392f490a4e1da4289794f24215a9394647cb31d22822726493543c728d613928c56c5842453924647c248a12cc56c5d1122b60572cc3588f122122268874bc4493224eab8519be11e122518df294bd08f88324e9799a30c4f817c939664bcb50c929c56c8f9823a4729160be12343d5b24e2725cc1ac11ca328e1390ba97a1e2725d44ca4614620c871674f55b12f55cbd14e1160dd1f13e1229089a95b2924b44e5270a30f2524ad23e4f4ed043d272465e9570e22148f89f15a484cd1be3a49b)
(br 114
(k 6 14 0x4ec5f88f1391210c91825ec9689692121ea1a323582a251a724846288f1262d94b44c4592b0504b292a5645e8649462640e6998aea868ca2e0a345cad26a2324d490a2665848c8b94644c44d1525632cd1)
(br 111
(k 4 9 0x65ab24c44890f2924e44c8e9)
(br 102
(k 8 18 0x4bc21e136a192725e4c4c92729188785090f0a147c21e8f94645cc34841165f839850d2b2bc5188b30cc106b15e15b11728c4f93b0af4ad411493b4254bd3041828782b462899286a095e6185e94324a4d8524509465884d58d28260428243d2525e25660a5a0525274946093b27a50d171252bc5e92b1494d55112d17a14693a721462bc4993b25e27c28d39454c944c4845ec4d4505215ad1311352c9e93b2b624a9f92d0bd12d4d490a3e4ac99864a2a22ce9)
(br 96
(br 138
(k 7 20 0x12b3441d24648b29e4aca708b2fc116a79672965443f91921e10f0fe465671069992f0bf0b7a32a78aaa4e91845ae61a22824bc8b97e49d3b12347ca306b1393443f89f0d149c8785ea4217a9d92b44c5045651324c23e1ac2f513464a582185e8560951fc6b4ac2d917116618e108994616ced)
(k 8 25 0x48cb59170b64ac9e9130cb24645ca192f23e1ac8c9461175dcc992352c15d20c9c8d72bd5711708ca5a23c498bf29e32d6f26a594b692b28e4ec9193d23e30c519162a2594458369391d24644c9172ca4ec45aba93849c52caf1ac2d92b27622c8b97a06b3444b43449292f22c8b92106b464a70c606b55c9ca5623e4ac830c508b18ab391f2429180613445694641a861dc6b82f44849514b4ec74890981272539464ad1303e9211ab4ac4ad4b2b61462d89098a8988b22e4984ec50d2b1134649506b2568f89093b1351c44ac9ca325385b11661a1e10f4b49187314330c27a7092345c0c54852d3025751908b32c93a7e0d11ae23c5f91628c1168791f48c4e4c312603d574938a321e1f45692d0c227261a320ba5ac9392325a2f4a58a318639891a2e32d33))
(k 8 20 0x24c344495512b21e4344b12ae2844c961262484a30648a89466889891a5644c92f2c2284909661252cc2a2314c944c56868a46264988a12423b5390a130c7088a92b11622a0bd26d130852b6464518568a324a15b26d131434ad2d1132568a9666484b5130b30fa29d39186628518792a24943889c89c9574f4a190a2568a9a214328cb10a18a32f52100c550453ab69688b24a598bd2961668a9213a41432264ad2d12322cc91620524545672cc8f946688544d150456899142115544a49620952cc9308d25689a4a0c909d8ce569662f44ec564539a244c6b94622a50a722264ec6b8939664ac28c9348427238851962314c32d44b410e6491349421cbd1394bc25a524c90929a244c528bd5440a7324469662f46ba72518598454969664ca3231424a504852d426cad1393a43a52108c95e3a4b12450f))))))
(br 71
(br 114
(k 6 16 0xa34c44c53325a8b8b332c9094b2562845888b919119304a08a3454465230c103f93265860aba2425a88ca2e8984ac4c91722a658c516a2c4d1)
(br 111
(k 4 10 0x27ccb13259ca788ba4e9089a93147c748e1)
(br 105
(k 7 21 0x304cd0b5a4e524bd92d0ad0ad136244bd4649e8a74bc49d330c61dc4f92529622c90923021d230bd1e4a393359c9093b24e1460f20ed2f5ccb304552314e5bc8b09a85a8b795527235ad6508c90b62b5270648b54bcb32765ed4f06b16d0a349452c4d93b4bc8a8284c149c49cad2f43b85e93e17a2d44ed27484244209272cc1166082764594724e5089da965e8978792cc1acad19d1f)
(br 138
(k 8 23 0x5282668b8d12b251ccb13e588a315a14a9c824c49d1723e24e91a96093a6255ccb24651c59a660928e622e9399647c2543fa6624e918a890e51832d412baa68ad0cb4bc3453912f44cc912b12227c49d231424e44991316628d2113318647c2d845a460e63148c807919c951321cc8caea2ea45cb116a16f4652f0390675852149c3148c8b626625625a918c92c4688ed1fc539960a8a2e4accb1422b43164accb48c314a72ce2fc8f8d152c266484cb24c32c8c8832428989389192f23e4c4899391232728c81fccb4cc52d5f1192266197a2924e4d11191391ac44d891274c46188caba908584a086f4cc899da5198211649c26c4594612549c618bdaae24622693a9623e9993b2f430c64a2e090a9661a56668e1)
(k 7 18 0x898296899823a4598b5484ab91916b03049c9355ac64a261922c49b1353a4a30a31fc24d2b2760bd0e95442569285e9966083046b16232c4d93e2828ba2609f2724acb289344cb5484688b349c0565173054b24e2cc9d9231322847491f1629091927245933)))))
(br 104
(k 7 23 0xc90c92944387f0ee25438851a269282da96a862722bc10a598bd11a4b4a32ce254538d723e9288f8e21624d86b91f22d0f0a79132d49ca4e0429461fcc932c2968a9430e222c9103d08793948c9994622c1ac08d2cd4314332cb39463145888b4b4e50519ca0299925186f04d91328caf14a286588a718a9688aa4a4c4991d21461961ca12d4e4cb2ca528750a09132ce52ca32f44fa2a1965388b1ae47cc1)
(br 112
(k 5 11 0x1232860aa94a48c8b4bc9d91f13b27c1b422c5d89795e47d2d27a27c4f49545c898df)
(br 116
(k 6 21 0x9513e1413342ec1472f24d88350caf146908a5122324458c516217a5382c51f066a3e92a7e87897a6a30417e5884f982234668c92928a8d3)
(br 111
(k 4 9 0x8a88a858916394b3136314454cb1234e42cd0f)
(br 96
(k 7 15 0xbb051996898a1822e3894a22e8c8bd1764d4cb29672819c49c484a35ad131964fc314e51862ec6b0988bb394969274ec45813145c9997e29a4cd1f1730bd465232ec538394538d620c2f53b44c0c65f84aa3245827e8f92a61820d2f2a214b14b3b53118b48452cc949c45c1f5274ec4ed1914e1ca14649cbd44ccb18a8a8d3)
(k 8 20 0xa59961969d94324639443c1665191350c21e5d88999a17a518b34942f421c254bd49c9e89b18a4bc89859946658e548445426d0f1660bb4cca19231390bb43ccd22e05792f0c22950f16249c3c89126c9da263b42cc5e913394629320e517a454990992ec629968c899891a1e3342fe968a1a4a1668a93126629c990b3059a1e214488e516a4c89c9268982c24c4899664c8e519a10f2649b4bc4ec494b312512548d1506b45c4d472917296978244bd26c98853d2521e4c44953b2ec021d2d2ecb313e44c9aa1e2268c91717e2d64ece550c2ec4d48b887a3249cb34cca308c9311312665193539428cbb2724945a88b93b1332622ba4c4b994f49c8c9764e43952f0e544c544939330fe314a39412724bc49d132d51532cc90b994f324538cd12513924a5040d61da48a5e4842093d2f4494c90f221c3248784852f47c76906394b312f29c990991c4d3))))))))
(br 149
(k 1 0 0x0)
(br 176
(br 71
(br 114
(k 7 19 0xa194b25e5991712d2624848e91925e454a3026d25464a684849b09b5ed112960b5264930bf0b52ccc903da6a324a691d30424c830b513651a2618b4cc8b05282d51d0fa4c84c8f226d1110228c5f84d97a23222e465330c6266519630990c21f45aa26226a588ca2a608a19352a23144c8a313314a28c5fa222f48e8388a3464b1849d331465992d11114d4c452498a3aa59390851170a5304710992cc53c6309692a5aa26648608a3344cb)
(br 111
(k 6 17 0x45c45d332462962b204ccbd27caaa468c8519210f28b9964d432d110cb1172f48888c8f25989b0b3119554c308ca2e4851f2c4708e9)
(br 105
(k 8 17 0x2725685696622622640861a321dca48a48ad2ccb8a7628e358a48c326c13b4bc8f9822cc649272462055d07b52c47c2053b2e25248a91116653ca59272465748b0899664f89d899a3e58c8a94f24a30a2b4bd8a49824949ca262923588b24e226a5893835a9e91858ca493327289849439a269d84ba3e22c58d4b59c292488265491468994d1492b49293114f3048f8c95c428c2454b232454ab8a58a349c3168f89948c48c938b61fc504768b7af628c3f8569822de3b4a144d5d2f4494136938b351c2d42e2be97a56499a3e2ca28e8fa5e19a28c598b522676860846aca918e90cd44521)
(br 138
(k 8 24 0x1e4598b12b2032d2722d1112e4c8931864e451891942246898e10b194f2ae2d69394b049d411234854b232899462928b87b133025a66242a3a4e25e7681472f4b1a926244f9552ba93852527484bc9591494e4484c51c203f8630ee25cac95751caa84bb1e4e4bd4652312109f49c2f54944ccb127121121254cb11d44c930aa83fa2652d330bda329191f22e384c305392713e0690f22054125a51a925445053108b26453d39344c10a49860a49823a4a314f0ed29e51a429184d92144c30c45867069266464938e92ce51ad6091226908e952ccd)
(k 7 19 0x2c69185f9d24ec5e84444d8a309b48c9da421e4a08e9093ac61e53544c4849da322920b8a960d22653323249c9a95944c0f28993b13246412247513132464b19964bc8f851a4655c15545d13276525272f44748b1da909820909464ecab99a246334978e952c1825652115a325330c92d4598d14e449c44ca318652c45823aa193523233476a2631474a422263b46693919249cb51663452d)))))
(br 114
(k 7 16 0x1422653326a4b49d82d525484265391112c46485198222268a260c1162618a89351464b428d3927617a9084d8ad24c4442b4c130c4b4d144d4301468c856ab289a223049c851992454bf11117a31422e554929224b49d93517a564ad1434c44649a94111949c4c53b13252c9292113d1192b50f12115d4d49ea266084d49da269c822d311351064642f51328c9c992344cb)
(br 111
(k 6 16 0x18a23e5e92126a26c51845c4fd1926213e9390f32c4649b23e4d4244998852cc097464c526a61832cb30911912b4ac82c8792cca3a460ad464c32f4b10b1334708e9)
(br 105
(k 8 18 0x26565059b1a4543ca32132ae81f4a347c504545190beb1a4648a932051a4615a8989d8412264c966a4851a3e97848a42113246ae93915d264a12f40b29132cd490ee4c96a0a396a16a9c8a719a4c85185a942554a3889a76569573b413d2d4a113123e4849e9da88848c25c50a3e4ccbd15e27648c879332cc2651314e1324282965993d276ae8a726643d5713e6484184ec3b52125a2b51f04b44cad93321e53876a9248c2b49f2ba1f423e5197a608e9)
(br 102
(k 7 19 0x24249c4d89ca2a05ea4ea493922a22a578a11624444e42f4304a3265210929924850f44c0a34d4a091121e898bd27ead8608931131829091152c52c2b428c504c12723d94b17a22290a269984d45e93f28d3b090939142324bf22c43c55447d0f2264e4a48419623052117a6188a93517e24e2bd1309b15e44d0f1212f4e9)
(br 96
(k 8 20 0x6593b4cc2f54724630a57a2602eaaa9988b2464ed1709191723e4c45397a4b54b1354f452453cd10ee1a24585448c9332f43b89359c28c9f0a3a2690813eb394f3445895928e4bcbf14f2464cd170c547c70a2a11927653853a9e56c6b8bf28630c6593555c2ce2fc8f822cbf29e29e8c91f2a2518e145448c9309530ca18cb4fc3449a891a2e4ec3d95b1630e9484ad8d144c6b88a92617a65a4e06b28648c99a5a4ec2325e52d0aa214cb2a21464d4126899330c548cad13f11918a969964f8659160c329c2626295112d4d49289389da5a8c8a091950ca599635d1705510a286454968c527c459715b448c18150ca59592924ec96996314a88d745c50cc32261929aa7a26a23e44c564cb14e3152d16f1654f44d1595b52115914650c3e85646347d24a49ca332c1f45d0950a710a12aac89a0a32947d26a1322e8af4f426a9689694eb69a2878898568a722647d4b22e56c9d88b196324ed)
(k 8 24 0x1220ce4c96627c27ca34449c9131c20b329245cc9088925093897abe649410ad24462a9259824549163574c69591464f40a8a6648c27286e384c53d104c91868b852491941495392d42269ca6a16645ca10146a4898992658a498644cb526a5886491316230d1913927a688a49591594e4898ad16a03c81052f2b257cbd89787b44cb5524988938c515ea096609f946a187d2b229c588b8a4a6893b15b2762bcbf89b24a8b9922268c868a6a968a09393a41272cc9c96a2ce748d12268a81514c49399630cb52324d4898e91a24ba1e2f410f1da32c89a22087af2525114f432c8d1594b4b517a3a521)))))))
(br 114
(k 7 16 0x68a96599110c116a4443169195128c9693123224c90a861665f859a4e18218a8891529651c989212326589a8cb45c29665915166978a58ad1191324449b03898265856826cbd484970508b14944f94f14b45c9106b0a3a22658659925a88311912532cb309b16a1f4b386485aa226596328d13)
(br 111
(k 5 18 0xa093117f02cd3b2c4d1a9e196a191d25a5ec748e12229094b26a919670b11252aa6594914b44517)
(br 105
(k 7 15 0x16693a762660cd08108929cc127d350409922d4b3135445130999823a48b2961ac14e608b309f22d231134bc1669d92f059a4a26d23025e4cd4d16a5085b4ec22a9d90213b166408ae9429c816a50a762cd2501391966c2ba97a7649c5652312f5ac1424880cc7f1225686511a3254d19f19f66d2526c4ec5285b16a5244f83f85b2b4c10a6a6a4e54b44cbd)
(br 102
(k 7 17 0xc150d1126230c4d890a664bca493517a2468b93b25a1462aa3a4a78c1132909491210c553cc34542428a8c126a45d1903584e5272864bca32c630c39ad62722c47491113e45c9b2760b516229cb183b0b620c970589435444c8c518627c9c8bf26c2c69a89a97a57c768b3a2227c5ec60a4e45ca31391829da420d614b4848c8a59923a4a324e16227c9b2769684b54b139276909114cd13)
(k 8 18 0x8e92e25e6584f44c8ed49cab91d186a181fc61a229988894b13d4cc1b52723a1c261a4623a9d9190cc8cb28e5f47694306d4448b84994722eb588323a13932c8e9869986b0a305e8c328c928c625ac283a8bd0ec2f477088a3a4a8c2a2e1bb2556952c4d445c8899628e27c3597a3b52744c48c444911262849d8c316644c1cc22c5e8ed244518b314225e618c38cb44d2127222e146a8845c91996162a4a4e19627259a26648e104a87108b4954f25a0f25f8294c92cca68519630fe49ccb051ae29c9a209c91924e48c97a2617aae946119226518ed4848b8458ed12f24658c2661bca4a32518ae9130992c4535492ee2429da4e31644d512965e85c52729215549c9699224e0e264a6618a3854b45ccb08ea4222e9392629632c709862c614a14f474409111065189f5244c853ca34e4d130515))))))))))))))))
(br 111
(br 101
(br 140
(br 108
(k 8 25 0x45c3b93114651c538711022824a9ba2b41449d28a1432269c88f28e4cc8f9172344c4792c4a692905153922c999250fe47c374a313e4a44e85915a6482ea50c5890e55c8b8970ee28e5154b0da36c1bd132b4234a74742c4988a31311fc4b85693f0ea36d1d0f25d455445d1d274ab0ad11744cb30b11312444689f99209145d132224a48e95212a1ba27445c6e89d2ac274672c445ca3045d1f3165891a23a4383a8ee25c1e44a93e0ee29a4a84a93a54845c9d2ccc3052c51d3114b5dc950b319436a2228a5684453d45c4f48d18b28a8e825d111028984689522a4948e89d2c4b9)
(br 114
(k 8 18 0x9482f4579222ec498aa9569384e8b515e58513048af21221a4c50e624c64423d612a28986b47416a9990e252474a793713755c9888e8af9274a4254ab30c4dc0dd3326c06f2353311d5ccaf12912950d6b13f23a50ca795f1314dd132a44cc324a1a4ead80c949c4d952b084dccb8b59865fc49d8b0c353ca909123c59a52106a2854a264c412626cab1920a9244998c34a4325131134dca2a3a13a43a9636c2045984a4910ea2664d9561563789715e038a9630cc29552a2474910349221d48e8ca2a2448af2d41331e4911460b2398a590e1943794512e474bd05793717a2a4599222c25a98a15649c314af0af4dc52d7309145c28d6b09394f4cd5b3242a407e4e848a6e5a9450e607b2f4274af16a12e595371526482d4af152408598b51523ca2636d11)
(br 110
(k 8 20 0x35a8214327a5189d18a56cb99921e450d292a44a83da2208b3244a89d0c9314598ad09caae4ec48d5b12308f56c4db06314504c3087922122569392cc4dcaca2651c5d461822c8f12ac58254911ac62a965882ea664b10c92748b18a2b428a4e9021025584e8f20baab224ae8962654be96508b2cc46858a825349116a16257a8628e27a6489e8434a428a648358915942052915a918a192312a4e4578ad2cc51c93067145325130c51295945a8955342b4314c909e4a428a44d4b2044a8a39132c5412a5171712522341a4218af12228ca39620d2192136b79625f43252928e4e424a6484949d91362c4a5431752d41252448f31448caf2c57145c2a4b8895534324254588a59464e4a9226a080ee03a8ee48a464c4ad83ba7650c5ccad94329c968735c40eec595f4e4b129a4a4419662722c4a38c94453f)
(br 100
(br 139
(br 92
(k 7 16 0x2e91a4f811e46902908898ee22c242629451563688995a0ad44c44d210a293e468d628a0ee1ac44c9f2440d64886d2424489095a9e8286468690e20c22452322c09b1548d0c55342290215e2e87703b831916488731762ac6d12322626c26c8d6745696213e0ee2e647a2611a27c1dc8f2c41cc8b23e2266293a0970de2a23588f102899211162b4bd13d13b4849391323a2acb5)
(br 87
(k 7 17 0x136328b78368b1102162ab941152a291a13a568ab0651451d492a6e3164dcb515513b0b12744cd135842057d17924a4ed371254a4591550568a9554651624a450d3716a2ac2304f8752241dc971062264888b0811b46b0750ca484568b547c226b7826e40a2649c6523a1452265bc99902589210a2941205610814a40ae0d648c9993b0b64f9122b43186f13606627c8991d0c61b4911065183b913274c5)
(k 8 18 0x52c2d46518a11a908409620c5544102489555842d45bcc50b51cc468588d247811a54922314244b10672b54508d4b42d42f489011e2ca8215d6d1123994508f0b22d4690772b46293a15a1465e8bb16209f194911542e6398a914b1464e8be8988985184f89d44cc5156127314b10e22340755dc519892821335845193d08f5bcb51372ed13156226588e6ac84f897146113194a90b52f428c8989d3145582f45695117626e51a26398db0b52c51d05891e11e205132f208f2c42c44886528c0ee44c59106524518589021949d0932a4558238a18b244cad4948f82a49d09f2b42440b2b093a5884e956aa805ca311606544c9d0ba2b46d8ab0469462444e87515258a8a08f1029d84ec3787723c319332c49b8588a3474568488b795222451a264a41dc9d3149b)))
(k 8 22 0x1222a25754b2764cd1d47c52cb909ca22222a887118f244a088e88649d1308724e47cae9415c423e1225180f64ea22222c392d44c44caf524a908b48c22243828d1d2445888113b26c5793d05dc91048a3a5c8acade584bd09f2462c85c9875c42f549155246368538b513a28c438af20413ab88b7a9a4cca089b2a42c40aa629721a412228c4b93e4487715f1b429c5e84fa8a4e862952584152624c50915cc3149d1945dc5c93d15127d551410652a4750a92de5aa222962be4b84682e577444aa91d2f44084456f2a53b44c2a4444588c54748b0aea22474409730b148c4fa4e9f823d1336c08f0914fc5784097249c5449f16518a4fd3748c4fd4144d21))
(br 94
(br 92
(br 139
(k 7 20 0x4a4392464688f0e220408b51cb28710394941c5231064684f0ba2548893a0b30a5a4a162a28d61623b82a8f61cc4952105544c4191a3142cc9524452c4449d19450c43cb322623c418de222274628275110de4844092a1330da525550e620c8f84a9660b12cc3798a12a4e9223c8ad04589f234328c521e5484e83c888a2606544cac92a474511132a42244a8422222088983b93e4883383493e30d21024455544968792425683c91320497)
(k 8 17 0x28a27e3147904b98a5648a90e43c186a4851d1f474a68a3a4e13f44491ae20f630ca488d08b474474b30d8a2250d0f5649503caaa4742344ec445392aa4f86195a26e5451d24e9f8315111235448e8a8a921594753324e5957121e89823e2cd2313e2b4948f208e92a4689d26e459622b215a2c454a3e51c12e15a898c34fc5882ca1e92e3b89b96608d21c8b13e15a41a4628a23e4aa2203ca4689a4e23a61ccc91343c28e8f9234a55d0c52a20f2b289ca2a55521))
(k 8 19 0x4dc25c9fa3a4a422625c7b4c42d5332ba2c25154119b2262968ea4e23a4fcb8a4614952cc1a1e2262d41e45a93a25c204a345c09d2551321e314a293e093a2e359132a4910a592d4a44083a86521e3c89d09516609f2547912e12a5a8a5a1e0975642547922e518a9244274a282448eac288a266183148111e9082d445c3c81e4632d49d12e0f24f844c8f2a4912421a489093a462a29b8a894709ba264cc4fa4623447d1d0ce4794507922c5150f0a8a969488984483695f5547928a10e22a49c791132d52304384391e5143b86748c3998626e2751d05698a4dc3791d16a94a7e1392cc9989d0e60ad09c91e629222741cc245330ee28cb544c26644c3891e28d1d0165315131e48e9222544f88b1a4a2837a1e09d0ee4888b2342444688b12a2d4177244939132da1647902c93a0b23a8912d4565290b51224a94523cc345c2d4314790bb18616a16a478c18de2349145c2451f484b1))
(br 139
(k 8 20 0x30c49c5a8692544d86195e16a2cd3d1b61028989f08328d112442e87902e85790230c9492e0ce2c26196f11e44c9b96a15a3c84090f03c8af204204c35049b88f12244430cb5226514692a4204ac80ce5996a25c1364a9062962552317d4cc106a589e888938ac9223c84f84096a5551306908309d43c6bc9f4445d2425c8308a5912106348910692d51d09ba2628c4d8ad1861a48e879112137474898c315e11d4dc4092e1e4a911e3a85c815e409222cc2047b02049182e489162241a4a91e444cb50a915c2bca313e03d9864892726e0a95bd1309b1230de18619c81040972898378ee36c911523c94523cb1)
(k 7 19 0x1661524087512943ca0854a261529189b91f11316a28cad94b26651c4582e51d07523a8992315e1a444c4587730ca0a7e146938b32a44186184cd3d2a50f4442464886715a51ca088b16a58815e245110a8a2260cb589fa7648cae972898b316249c9f01e48f17258a4211328a4a53b23a21cdb)))))))
(br 137
(br 100
(br 162
(br 136
(k 7 17 0x1375242f51f24e1374cc9391f30a4b5670a08a911f0de49c6513b26cc50ee5845bcb9185127266a488917326c314b12aa4fa7e09f5445256516247cc2a6a13b04d84bac21f9912665c84d98a4f827cb918a348588e65051713b07d1331cb26e5c52327d3f05889f93e5447d09f2940fcc545d3d03798a2f4e50af1126d8d1)
(k 8 28 0x2e2929552664dd49141046a92b0a5a25a6251f1628b88b8185492fe6152d2e643cb194323e53caf93326e4f4a6aa21492e25845255925a4cc58a2e5453b22a2c245c8a8a897a22ea9a4609b12e4dd491251372ce4b4852c227627e5848f9251849b84e9222a2c0a925e8b10bd167296a48b145d1d04e8244a89171c51d52458a6a0bca4a2751703e8c2568812823749a84b54904a29c8791d314919522c212248cb08dea6615acc827d330eec28b084e8af2c51f0a9a4a9ea2e28229e5c8bc94145d3513558c2240664e8872e43897a9c8588a90b145cd90650a9a6a15247a5a27e8a82ce5951d25a9f90f4ec59cc393533650caaa2e4f4db0b0a3a728d1))
(br 52
(br 155
(k 7 15 0x8f286504629390a518a4cc9093b444a9824921474484e101b53d27c3a8b505aa42614ad1ba151444c545c49c4f4ba8568891721947745c70a9218a15e1f46b0b525c1c47095a0ca908a09ba5485c89127622e628a4a4227e4e4c08c51225051d2f42da62891a424eca48a49723846e90207d474e5)
(br 92
(k 6 16 0x328a683ba4a2429e91f23a49c9cad28b95f15103d92ea597a1362bcd121e0ee24a23cbd13922a4f8d124e918e10528c522e4f89716a34511)
(k 8 21 0x48d172bc17d45c2b4b28551ba9085c51723e4cc918e1495611610d61c4a495129a42858525504728c52049e86d86b12e5f42c446902092ade5493f24236c2949f0a929c14a24a4b8a71f4398911ba1d56111233833aa21ba3c84e46d9512924956f09f19cc517629624a9191d2f44f445cc5089524225211b62725e8623948f03985a92e61c72a4222e12e9091e2ea48cb29391ca4089fa2a0a0a464396712e05b14625c8f0a50a4568688e63645bc23c9faa240840862aa212e5cc732bc1cc5545c70a4a24a314162339171ca478ba9a216745c9f95a1546ca3a24a4fc9e92347c1cc8ba4ea9850444a4a364474a0a9223a2b46c95129a2caa088ea92b0845d2311750472a7a0ad5849191d38415245d3d0ea1542c8b544407d45d250b219422e9c95a4549994909e912888999c2b78a89490814e45e8e11ca45488afa22e27a22ea0aa65a4af90f14148cb7848d6f444c51393749d)))
(br 184
(br 41
(k 8 22 0x1c8d127c3a83789f0e25e8688f226a3d8650e63645884681c92e5784f97617225c8715228c10a2f68b972172579410971cc6c84f9762a415a398c528d5314e2a610e5c93624c2e46890f23e4e44848f95154c59d272aa1b648c9391f2c6a694f08ba5a53c9da922be998689174d454d4109f3848116d1ba43c45d2311f0fa68852a8210245ca99522825e8e509717327a58c9988e4d4a793b2aa50459d5f21ea48d904faee7089984f47d4d4688e509993e8b8d94449d)
(br 78
(k 7 15 0x22212ebb83bace61c384a709f204584888569c21c29a9492a418a8897a22293814eaf83e14e2391f13f0cc1f45c91f49c29d2305d866bb9a2088e50505251364cc9693d15a2e6688969414e44d42e53d2722b54b1412a2918d904418a4f8b944517)
(br 30
(k 8 16 0x11127a14a8b9720ee07745cb924692825c579724844d8e51521228b9411b66281524ba465cca082e4244c545ccf84b829172c4aa64d425c5ca220b79521dc3992e6d815220877244be9950ca5b46b23c45c4d88f14621cdd0b117a2a45389f0852e4d10909172e417a5cade5f439935282194ca85c8970fa49cb3852852a2e2e47322a3148faa61b6374c395f29624abe857246b68e12b425a4281147517a344709212820852e43a8ad17aa884e5235952526a39481)
(br 183
(k 7 18 0x22245c9189123c5c8e11111721526d89f09b4e448d530911728b845cb91cc971a214a2f4928b922e34448848ca51223745c84d92e38468852da8a785e8ee344329610fc2a66a5670d150c445550ca0772e49189753cb08aa0af2e46e8579a211eb08711ac1a24b83922a2a6328a72b46c82212d34429d2324236c494e12660dd484a689729648c4fd492724b517091858a2e364114d481)
(br 19
(k 8 21 0x26c2bc518a72c4584589221244389312e10229c29c9112e24ca088a22e198184d12342044d8a510e2346502049b15a102578a514e25c5eac23985893e08111a1025788707d24d6112525c4fb1609f204468a71c22944b8ae0b9952528bb04f9652a46d89c9623e88b9ba27e628bd23c584408551c2be8344bb03b27c498a30db3141cc148d12bc4b4584118710ae124329b533e49c292a436c688aa1a2314971b21251b6146688e653c8a839a421a29398723e48cad14912d3449c941151246908e1205530910579492663b8571332c5172723848884b92327c27cd11112f4b9)
(k 8 26 0x928ee524938cca2e5c94f0a90712c46e8bd58408a214928a51ba2c25891e4846284fd110ee4d4215212e46d8e54f40a594345d3d23c9387b06329c5789f0db25c27c2353d2e411e428ee2b826cb93440ee5c9111ba17268847a82be83449714a1a24684b8ee2a49389b2c229c518932b41225c87711e36c5e8e51cc033870a7e1aca9584518e50f22144891e5f4a089307d27c398a715e344628bd15a328b28910aa524a692d1ba21445d250dd24aaa8e518a2e4564a487d091504484b91252ca3153962c5849c8b90b93446c8b0a82cc836559242504a89494d42e4344915f42723e8b923c2a4569c24082209f08105caa29294923e8b85c97a3944b450d2523e48cd11b227a47ca88dd17253cb0923484276969b609f59ce104553))))))
(br 41
(br 153
(k 7 18 0x45c45c7088109a93927c408a795f2cecc98b2e42053711122e5e8e51a20929611554dca7ace49cb9485b30b922253caf937292b78484888d11ca2de4b5176cc570a795f1673842f48baaa43db32925046502b88108893e38427d1704f1dc408d12e5b3282e4873)
(br 57
(k 7 17 0x27a6e45c4399b0b7a2e59c8789617a23a28c4d8af45c28cd121e3953b0e558c3955f03b8969022f53b10e53c7293a12e2f4278a71ca4dc7b0d149d9d1b60e51a236c5e8b11170ad16a294970ad1ba344a3097315c50ad12e12e4db1212e3db3a1365d83da4e1dc2f4870772bd53)
(br 206
(k 8 16 0x2925842e53927a504c597d49c5444e48124a57c3144b49a972a489193949c1028b862acea093d54c38491a3e23a4e4939231232f44e4812824f4548e553c2f4588a70e12a42059316a1932ee2f664d171a24b8af90e26cb904face5784084857b29e5c89314e23ebb8bdbb61588b8812ec45ca34ec15e5c89b126172438a712112148c709632042054103ea6a9393d19452425c0564ba5a49c364345275cc9a95f54ca78e101f8d149d1115322e49d1f0b4a3e2e625d2d1354544b55f21e9d89a8b78a345c708d148c9d0e11110772b41d53945c4e48113515a204329272a415e5488e93690822e38454a6a568e207d4448e9230ee54c475491353061b43c84f10a26c3288145cb90570970f22043d9112e4bd1ca37537)
(br 195
(k 7 16 0x214a917a0ee448548ca3953713624c4383446d93610e9c89c8fa5bc49c928872a2484a78aaa5a48d6115352445d351491ba9b8e12040bd45c2f56f11759caf94f2464449716a3445d8af2e426a524a92a249c40953246137172a89392760814dc554b12a6b78a08774f41529ba3e2de9192745c0c25c88910e204bd1c214629cd111d3949d)
(k 8 18 0x9293502224b8544af2244548d1352ec9f08893e484a50554974848897a26c6897206a22e1847d18a02e47d4d49393e888b09112a46884f9c23949d6cc27a4e49a81dcb926aa791f04f8772e4a989314621d3b09f17a43c7089ca2e3449d6cc4849aa4e13a9b87609d9531172f29b9722761729b92757c2f25c9270fa47caca7a06d12d2f4428792e4578db1caa789a91f2a23444445918a3849d6cca089209d2be25c11153d7722e5c8a721e12e54c8ba4647c274a9a4e1462bc4e85c97a07d4d49087510a8b856952395376ccb18ae08e85514a21d2102943693e908d12e44d49ba4e24e3449d21e2a2484e16cca494119411f4ec5c8972461729b9350fa3444dce121e49c1729d9532464dca78e14e5b329250481)))))
(br 195
(br 30
(k 8 21 0x1170245115bc9188d0a91ca36d6509e8fa9a8b7b161b6be94123c8e840939122454908c52f250cbe93527a5248e85449732a23a65458ae62729e88123c102478ca10227a47a82a9836c8b91e2c45bd1116f62c23c6528247425cb98118fa3743742f0ee01323c8908f23a32aa626a11e8b92324e12e2bc5d8a89461955323e50cc58ae1b6be8ad29409fa2245cc52a64e4a09522229a88915a15a12254a421222b4388892f4474e51492046ea6e15a708a4824549102a888ea42594368b11c24444945297a344b9)
(k 8 22 0x10e0a512e28c5386d58413f49425c6725a0de18c5888e9235cc7d1bab082f96362c359520865e91e08f07d49ca1ac22b4538971c22bc5727611713611e4ec628654f4a913d2244fc224a52f46e8384a912e2f4ad1ca9b84b8474a511a444bd1362bc689721388f93a14e2823648fa2e4845e88b9a23946dafa26ab780a323c708db09c9b9971a2c48152478a524e2bc2726e26e23ca30de11e1ca9b84d8ee2bc290f6b989313710e568138aa05728c4d8930f64b8488d110e5c85893aa982a64eca08d924e8b89ca3e3445846289097237468890a829185d9c22462ca2e46888b8fab08a0aaa385350909355446c96518a505490d10d11f44385948fac2918dd1515241f5371729684e153117544a484d55158445cb911747c6c853aca21c14e2b94110e3452309c7096f49481))
(br 30
(br 217
(k 6 13 0x242a588126a26eb288889ca9e3948f09ea9e2f48b9721b23849096950c1629c8d10c51722daa191f4846c8e154c4d55f02ca2e22e908a997a2da4088b93d2a6478dd1b618a728a988b97268aa2ce94d)
(k 8 22 0x49426c12e22ec2891a7a18ab98dd54c3591e122be81f46e8e526a524a89110d64793d2faa78a991526a4749e87d1b238488949194688ad1772d25fc5e4b497d1215b453a7e5ac5249c93b22a4d49face5948785048e97954ca48e122243d5f08f1534fd630b68dbace67c8b8969764f43858b54cb188ba864ec53aa21b6938909412a24454f1cc27e45d3d2a625a8e9231c2504a88a4843d3d2a23e8590551c49f1172925689e9114d41cc2a491484246a78ad2f4444e51ba9b89c8bd1652a24f496a222c411a4f9114844943b86517a8b8e109b344b967416d122be842a5a3945245c92349409111e5aaa6a0b3a1216746daca33a708a98e14d481057d1108b92123ca895f2ee2925c8a48e14953b12d5ac4456508f172384810971a22228ba462464953508ba2213e5253b2725948a8e50731729089c92148c45cad1114d4484e14dc4845445b4be93d4851713b36c57d352ca272918a79c2a9b3ab794d))
(k 3 5 0xe621c4b95a23a494a7)))))))
(br 112
(br 92
(k 8 21 0x5d8121266339251534b45cc2a93a102238a8a1e1332753f27c6505d89d27c9c91d2cc2cc6f0a52356708761c2b88f09f13b32e54cb791f09f5dc43c411a23d86891d21e2ce3d84389d24a2549f0e459ca9b0e02953b0e427d35222cc9232729f859c18327caaa66a7a6a52ca991f17749434487a7648c29212aa8a6a2a491a3a09d15229468a9e8884fa4212d53c91887a3ecb84ec25a569490f6bbb3248d3f11d27654c9fb0e3292e2424ec5691d2460fe15527c27c9525c1956321e4748fa6a12e13e4e93f2a426a4f89d2725984a91e14a2a44e88f2ed37)
(k 8 18 0x1529b9661764dc8f0e62141dc9312d14a4f81e8a926e488408910e65382a4a994a4a8d91490652cc204792746888712e12a4fc688b31b626a1264b84b8d921c9d09aaee4ec4e92320436c21c811352742a4a98b493a32ace09713e1cd613160f44fc8d23a16cbe94e2462829f93b23a0fe1944889d1525983a9410b24c49e89d2a29aa6e5682548f09215c87847ade26a23c5483792a4fc1fc734dc2a42449688516c3c94e2ee4396709b8f23444a887274b1))
(br 108
(k 5 15 0xf63b9722a51d1862c50f2a6504888a313121c8b8b3)
(br 110
(k 5 11 0xf25984dd390aa8ea244a895d07522e9a96216698a2227a548d1)
(br 135
(k 5 14 0x8e891812a98a3a184408910aa4b89aa6e1e4939725e8db)
(br 90
(k 8 16 0x4491e23a1a47d2a43989d0bd08908923a23e98a6e15505d23ea48872549d07b5bc0ea9b89d1772549c8db102628548d28886daa64883b8a314e4dc1129882c92a3149e8629110ee4c49e95247827a8891e2489893a13717a1a4ae87726a5851104d444ab21e4bd4c46d9171ccb10448a48ca0fe2963493a14a21c8f444a99ca246504198938a61fc504398af83187b61caf1272825d8af8af27424e9689895eb989292748d5307325a539a223a2340871025d92a9687f0a908113f2a4938b384494f27a4892d19c43833a72112908438ba8884089545cc50d2294b9)
(br 114
(k 4 13 0x14b1854b43b9612aa5488ea624d4a9a6e1e48b8d1)
(br 98
(k 7 21 0x4dc9e89b0ca13e1554dca2a2e4845e95314a13eb889b84e94527ca9a46222a484dc47d494fc9095347451451533504568a288109d4dd392a43c82bc4083a93e888bd1110e6488ad22409b4dc96a229884f89689ea469c827cbd0ce5a45292d0bd4e42889147423a3288eafa08717a4891d5543382a49e9554fd2d04327e22ea594907f4cc545210514b49f4440fe8889ba469897204fa8a5048e9532a4db)
(k 8 23 0x1462a49113a4b4928d104893f1595442a6be959167594baa42514a691511d4d445c9d0a48f29d84ea621512624849c87907b4cc9f11f475110ad0f60ad2c252a3a5ac4e48eaa6242a688ea760421053504cc2b475110164b393a88939117544474612864f8529114c4408d14b4bd2e405d9361765189f14e0e6568bd34452a5a2a44888e88e8bd0f645c4389b34411d25a5e8812e29084dcbd54497027c8e89d2f52d22a295392e46d91a04f8da0564b815a6e2ca8e856a3e092938d12e40852e44484911e5e95514a17c04faf247427d6522e344bd2e4a98572aa2044792e4f42b4688950924ec9e8af2c5210870a70b94dc15acb8d126e4ba4223e05c91d2f4478af2969f93725c53a7245d510d15041a24dd5f23e9885c827d211222b49291f0f24c44e92e344a08b12a415528a4f8d10ea2449ea7e28c528a90d148453868aba2aa8b8af44523)))))))))
(br 110
(k 8 24 0x45450d292c43249ca968b896946246454b30c90b12cd1111525413f11612754cb313626e3b9628a92d29620436452d612922045992726e27ea78a39592729d89b44430c61c878a79165885696620523252091a529a8529b25483a91113528254c54a4e48cd14c42b4548b322e08724e399170da1dc9a9391864a4458a914622e2b643d291a2918399174ec28e8baa61296453f034a824e49892945454c919172ccb1494162598568a99920ab32411e948548d62ac56a462522997312354c2bcc30e6588558b12449d8324a910624c628c315a19258a8221e59848a928b82c4a927e988950a589b9228b8b32c6272ad889192888929511550c915262c9aac69393f0558c949d4914943c29d230ad1621a531163444d1032e43c56d172c46b14a9188aa860a562cba88327e43d3105893f4c5113653d)
(br 104
(br 152
(k 8 18 0x13a1251c24d4a084e95326a5aab24384d95626643c8fb4e14e58853a7a02a2a7a464b55927626c5393f0b52c42d57521c878ee05b05b554554a98de2eacf96a23e9e83d84d47926d0f14e2ad770c396a2ad2105e844a3a10e5c83b892abe47cbb0b9176968a31562aa2ac9694e5a89b03c83c9022ec26d4309b1062f4731dcaf840ab618b2e44893e28c474ab07929c29d1f43d670b92462f4398a313e2b248413d0f02f56711e2394f10e4f93f20c1024fca695b1674d45050f246b0887a3e19d2042bc588a34458b2ac09526c5198b15ea092354c22a2ce5e840a82a98b924627ad390f2d527)
(br 143
(k 8 20 0x21e4ec2aa16a919494744750f048a2e26c23a48c649224b4a72ac2bc810519561cc8f5f44d54f10f49c26ab382748888894947535272b195b13550c9f849c4da1e9d88717b2e25782bcc95a4163525274b4a79235845449d85244d89127e9393b2a2558324ab5a423d2354c1764e8951521ec1624e95e2ae559c206f2d42b52d09125a16caf12d11c4d81bd4332424410d552ac2aa568559922b85785655327eaba4608f58c39837aa6b390f12d0b51cc2acc949cb9)
(br 147
(k 7 18 0x1611624844899206493a4cc9b164478a0a5a21d6708f2d408e2924d92159cad8af2ac4b4879392e457cc393908115ea08479215842c4a4ae62769681065199236d9909b17228d0f0ba858a82a98a0ac2484ab5545545c85ca1e35859c692921626493d06b4e42bd2109c9021c84e88112c155484c91746db1692923)
(br 112
(k 6 11 0x2c44cc950ab8ee19d2112161c9f84fa1e2861729088113a438255334440ad4842ac953065655727a9184ed1d1654cd77)
(k 8 19 0x164aa848c9d2a62aa9d8ab2bc0d64d4aaa425c855437a76bb8555350af316544a9a824e51d494bc85443251d2821924da4a2ac3245c85a9224cd1727e2ae9191e26a3e84ec4b4b94944d8831254745585053b25a2769c94d2668b90f15748c9fada2a62be8e94f106162918ab21e14f544b927eb1811e08eb3a762d4879230afa76aa89c8ab9671569990f24618b4e51709dace162aa92a1624397214f23caa8a8a2e28254d6714f21e9aa3a92ab20b489da828b8a0aae1925c90f4949693327e266a787d52415e2041cc9b2460c1a722b6ac96a26c4688e8af3249d11d13a48c9691e2ae12a26c58a3a54c204af2ac5442463b8a88aeab88b8d622e53c3ba42162bb83b92d242b38968a8a46439721412d42353b13b324878ab5bd252c2a182be99826cc91414b53b15e48c2bc332ac9352465ca862ae57cb095327648d631432465054f4953d)))))
(br 112
(br 136
(k 7 16 0x6d8b28ca3e95212d4d42a44b53527e2cd4b2b2484b90690a8a6a4cc9f97226612607b2a4b32aaa4854a6a8f92303d13327c5487727a9081e49f3649504a89f2425c91d2ca13e3647d14e2ec5509505c9312542546d524439350953646da8a09d2cc5d8ea0a91334d4a2a7a1c421cb90ea36c909920c94f42b887048a7a4f8b6a6252427a4f96d4842e82e49f254a5)
(k 8 23 0x2b22625c8b12c228229ca3a7a919490bcb0e47c5f4a72ae5dcb39470ad1b6b08bba9223e2c44f9414c4a58bba669a8a3821cad47c388b91b623ecc8812ba23e4f4a59674d44f5492be4cca7a524b4a193727649490848cb109c8249561dcb10952a45445d14b14b2543b8d664464a6a2462549484c4b92c2325355d413912e584598672e46485c9372c25489da969aace0544bc93927cb94ccb4858a3e3248709526e06b47c9da9618547cb35241524282156d054a6eaa923166568594a8953215491354c44cc276ab97223ca78a7a4654c2bd372924aa421571945888f1562e62c47309353c599b68e85485492a10a504b10f208e19c4585594e156b085c85dcb925412a56a9615614e4a4ad2c43709312a4cd3b058ac6258a58be09c92a569912b222c47458ae65843b8810951e4734d44b44b5351474a44a53b36d0f))
(br 146
(br 108
(k 7 17 0x2e4204a28244874749714629c55cb315758c588a184fc9104b504b391f5dc474bb8be57c17d2315708114a53ac614a399560ca09d27e1f5390ca9198d15758cc308ba9615645d2312e3782744092e2e55505898616245c6d9292ac5848109a883116b48652aa27a4b97212e16255a3a878569490851622944482c5511f428c734742b4a72b203b94aa295220425cab065244c9)
(br 114
(k 4 9 0x15694937282548549024c496921)
(br 135
(k 7 14 0x8b823aa5898a465e92a4f41bca30378949312446186195a5e8b515658828d1d17d09b9462faa1a3a56c2b6518930d6a2a2e16252cc19292b614cb917d0bea3aa58b94d44a4588814cc12922c4b89f2e45193548c2b4bd3244c4db)
(br 139
(br 100
(br 109
(k 5 7 0x1830a528c2ad7314550c2a49da9609352c515430af5cd1d14328a2c529)
(k 8 20 0x3061f44d84d8a492149cbb94615628c1e86924e4f490aa62b25c89399f2422e49e860d2123a2e8518d64185d4a30fa1475d45f5872825292d1532e44f5275142d2554b10578d60cba725c93718a5cc1cc8914b4a4214ad2c44e53d5640a5955484b49725cc9eab228a948ba2a2524a5946504484418909461592e290ad2162455410a35cc4853d2964e5270b111f52c4dd410489462c5294754305182048b0d61dc418ab2e452d5117c2744685d0d656c6a447c2053962cada8a252518a2aa2578c58af505230a09431165cc2de9c85c54128e408e64dcb10ba52413e5c85693d54c1cc5c8c514c2b454c7350430ea196f4dd2129611611626c650e611626e4095e13a2bc5e95a0ca2e61cca391e2b4a509114113a348750d62f4c528c25a4d89b8ab1465dc4f84f2948e8558d61f4930a30852942e42ac628b926e579352c42a53d48d3b))
(k 6 15 0x13724649c8e98a25a468484971451232a24a96709e48425490a6e2b2a497a4742465ea525c84e92911249c8e9412425882c4c30588c3315211725a8ab))
(k 6 15 0x184a3030a924a4328ad21cc905ea525881bcb118a48c55a62162262439292922ac0c2439925c82d44b89fa725e8ab2924a82b5311622464dcc89929a85a9668e921)))))
(br 152
(k 7 18 0xa90812ee51c9a84ba762ad0f0244a91625a87910621e4cc970224438a51868891d04aac223a449625a8ad04a8b1152488c343c9697a26e2f45250f13d29e59843cb54a42b53509997a968ab2e410e25c29cb11521868797a12e8893d48c9082f8c313d2ae5845388943c2549711d4d4244ab91d10e28e11c970a32c453a4623aaa9b28f8e5)
(br 143
(br 108
(k 6 16 0x23a4f426a5c8a592230c292a5a3a554ab02449aa7a5e4b929e254a6843d3d2c44484f4b9294564a2953554172a295a1722c51d48c1622acad0ad294c9)
(br 100
(k 8 18 0x91a7611d08f4ec4dcaf45c9188ba52274c50e24d44a4292579232964ed1714b2a64dc9192d1174a4c529e2765248b8af12e0a48af1f45dd1751445c3ea769ea222229388b94912d162b081c4a34451d0a98b14ec4295929e1ed212a40672953b05898a8e92714e2224ec589212bc8904eca513a0825782c45f26a524bb9532769e8348632ee44815e316529624d5230b14eca98830caa2826e2094b0f2a188326c2c51d45cb9021c574a52a68e91752c14c7924223a091474195172940715444489713a8e89121c5dc0ca8e9461ed110892c253c79111484c50a5a222225286503087122243917584358a9a425c97a1510f22b86512921c544b9035a3a54835b02152b885ca4211d584908a91b45895a0ab2762b44d420cb90b13149b0208c62242b4a32bc15e9c92d2521f44894b0569625ca8a8b94f0a949c81)
(k 8 16 0x14611d2245492248412a9c84544b95a2a644a460ad4ed211450972b4bba5a53c2522352d1222b291a3a0a7a3a23a4fd6148d1112315a4a50f2e41e4356a59231228789c81e440830ca5255171234749712917a8797222e22e488570a326e0952e51725c2cd0f08b13d09d43c5192e54a221392e45692d29e30d21314558484224b315228e5540ba20c408692554b10e5c84754b11d13752461aaa4ccbd0a30892f50f1171862f5234442222a42450f23a628ad4a4b509e8254910ea4745dac2888ad25a27a47456a522465c815a55488aba5ea1e2acb1)))
(k 7 19 0xada1e0519369491d4ec908968b8814a49aae94a7645417552c514459614ec5553f2e68e95b27a0ab47450c9da8a4a4504734d4286948b48a54ed2145ca98873241554743988722245487a6a6c82424d494a2e2aaa293f324af92d2bca78e5)))))))))
(br 116
(k 1 0 0x0)
(br 104
(br 137
(br 109
(k 3 6 0x2ce9692154c538af)
(br 93
(br 110
(k 1 0 0x0)
(br 100
(k 8 21 0x2f82f93620c674c388fae24e8a8849d712741f4c71723848885e89d4e44d43e8b794115126a604bc96554c639710fab38c399d059504b8ac22cec58a7a2203d5451f133384274a9a72da8aa0b9214728bd09c8e64ec3e91115426d1f01490a1f4c70b913624459c732c21fb122a613eb384930e47c4d8b909f11f54d2706707d49c6505915c282b38a597254c5451f11f584770a58eebb8938592dc25a93896ace5444e8670de1dc8f98eb9848c9ca86454939352765049685056709dace4549b0772f4578b397238459072a724ecba94909d89e9a8691f41172bc7707526c26ca347c81)
(k 8 19 0x8106504a90226c568bd0ca5f47091a4c52d0a989c902264162be8ba2e69a8a996e468e60a988bafa1dc59d3b24a4698f0775652d16749c8897202a441aa627420414cad45c4d84e8691dc5844f2352d1bc08e4685c48d22e61c4189527498a820b71dc2f849c4b4b712712257896946a98979272742798f20c1891024c41db0e43821d5315e494830e65c89f48c274469aa11a49c9793b05b52c49c8ba8244421c4fa461bcc71170e105184292a2f4831cc5c89154c588a91111492f48f93a27c2444383e92f1124e8e115f1a4328a909aa5a25a2b51d11a52cb917716e48c4b4b91cc7709113a6a85488f92a2342386f13e63827493858c9c8b754cb78e62a459c939723541bc4f98e968e114cb5)))
(br 145
(k 6 14 0x29e2f48f82dd5309f94e41861d5308e439020b73143e9311532052708315316e6491115c5f49f95112d2866dc9894e14ec795313e49c9d13926a4fc4895118713a439615bc3245398e354a3)
(br 90
(k 7 18 0xbe9170be88e5047329613120ca58a71ca2045690e25a3e9461dc9d16e1271af1cc8f84f8518e62f48f87521c3383796e298af09389396e09857a7e24449c9d13e0a09025182397a2dc4a90e19c08e398af45c830761dd531721ac6a8c7)
(br 81
(k 7 16 0x204b10550b2194408a08a594e5689f31c2a56f13a0e6204bd04b4832dc23e8b8b0ace10a54cb72042dd4b2be06f6bc5055f047204bc91f49c244a71530c520c4946b0be11f2049115c07320d53194106ad8a995b316938b09112b620ca7053abe17c530830f69793a09d45c6bc732beb780554b4a70ca1a48d0de0b607c2a86f2144e98e648d5)
(br 100
(k 8 20 0xa58a9a4e47c11129d4b5f452d870c51594fd411ba1531532b47336608356c578912e42b4c713908bab696ae625a47c57b0e2a649c5c8569150ea17cc70a70c72e46b07c2b4b981f2724eb4a01f22e0b607cc76945ca5e23e31c6e87d11a31402798e5c89f5246290a2c410a639522dc5301e4852e43e8ad0ea2c42182e4851225b89d15926a5051712f29c23e5ca4e16354c538a19723989289d04c8ea3c8a922a2f250c8531d3d0a99271cc49cc511a2c41272ca2790a04f2145887113249c5d16915e1742a87724a39822e42b0a5d4b29270ee3c8dd15a5c88f8af2445383095115a1d48a85244888e164a586b1061f4b718a2c458450d412de2e4af14e408a909c95e31e4542a5752823b85053910a1cc2e86e12f1722c4772961bd77097afa504a596129c222088af2a69388b8a617329c8b87356c9d09912d4d452d490754948886904b5491522791124a504850a7454c75c49b)
(k 6 17 0xf65c85045c9ba2c49b18a2dc5382dc52c2b5350da4944298e1bc1647091120c1064693a314234b10fe2a49b4b45e8af)))))))
(br 143
(br 85
(br 112
(k 5 11 0x15327e2b92325e26c9d96308e59c12a5a8c925e2bc67)
(br 142
(k 8 18 0x26a3545a8f2ac92524e4e49f93b01e496a964d4ab8c66642bd53316b184d8538f2a186485aa1e298488b913a3065a8751aa398a985645d1731515653516e5d52d13509b54c9d9a330687831d0f15e5ccaaa8606358d4b25409c92d2864d57f55c5b8c724a0f25388f296ac8cf84c8d1a6a2c654c9509e13955c9292d3463594b5644e5910c712a52d8317d2309506b2bc6487115a494324911230912dc5683e98b2ec6486495e2f84891e5183e829a762ae9387318e19c13b255391aa54c5c80fc2d8faa884aa622f92508baae5785c8578d62788884e42784e8b93629cb1)
(k 7 19 0x6a9111550a48a6a9943146244c904d5272a64d8a31622768884d8fa8784d81cd1115e2c44cac6354a9a6206326c51a9613a2c69c93128615349caf1aa968578a748c49c565351aa2a6878204911aa98849d732a623cbb15521e09a5389b50c09921e62ca192d55c2396713612253ab22968b848a4e2ed6312308f06b2d4630da26c329920730f2ac92716a324ad0458b510f244734ecb9)))
(br 100
(k 7 14 0x18c1725387d0b916329c2e49e92291829c638c6a193b0861230fa5c84288118caf0a914c709161591dc242a98b714c1c22998e2b25242c458d4b4746288b95e296474a7aa638458c5c54949c6326c48ca9818c08c7724eab84e8f623cb108609b1745303b962278bea5e2a6909760a594e27e5788f2a62b248a4e09a98e2642b2a490a0824e8c526c26c690ca0de5784d91e9d81a42a8c526c4889d474a3)
(br 135
(k 8 18 0x1724d8b109b1dc244870f60e616221c5f0a65d84e84eaa65184a8544b92925d454c4da6aac82ec9928c0bb5642e22ecc58a75653926a0ee4d972588acaca13222c518588a327a18d3949c5e84387b0e61531ccb70254732e4a593926c5182ec5c89b1745382717526a172458720ee5b853a466385c8ae296254518ca14e14c154a32751d2343140e65397254c1522c4568994745380e4a321cc70a71463d8a9810a8889a87a5391d1592b4a98b731c628409620205352542551d162399724d84d85c8b11dc3a86718e1945e828d3123a5384d9221363d82989b21c9d1e426218e2e44ea3a5d85324e29c3d96a13926ce1)
(k 8 17 0x4585c9362c654caf0731c22929393102a8c7172468c52861361cc6392a8ea5a24416c3361592e458d395cc70a5a4ec8d25e50cbb0bb28c25a2ec989270b191ab996909691aaa86f18c4d54308115a2f45d8d528d87167012a8e8c6384938d51324688e89b1aa51863a864c52d52c07090e49c5691a9692f24250c474a30708ad2354b0ea1e4488ca2b252c1572c49e91e22cb90bb1730772ec35a3a355393161721325da9e2a65185b8bd1462b41dcbb2446c85d9c22ae5793148c1cc23a3843855321c299271251715242a4a492a479760e65b8af14e1ac1aca30a73541222744790e4bc90852c8725411e5d8f62bc358a72e4b5))))
(br 110
(k 6 14 0x8f276524879111434949888324e0b920c8893b2864c49194e192494a198e4589289e91126250c9992329c444832ac1154ec93ae613149d530b71624c533058a4aa1853d314449b)
(br 152
(k 8 22 0x2b423c589111764bc96aee05c92a2748313e0af29ca31624f43787925e14328c5d87311e438c716e49c04294e5c8969aa2dc830a72fa50c439274bc639169184e9272ce54c968c7136a081111cca993650c7098e09129cb704e95b26c488af49c0bb254690b61ac488c72aa112588459332a657896a766a95610224223c9e8b112a4bcbb0d608717ac39062bc0ea908c72ac5b8928b70d69380449065d8bd50cac911474938a9053d4920c910d631c5b89f07705b53c5e91123d670ab56c23c938d528c0d24449d8732aca78a195e3546394e5a8bb85dc938a328259d5b15b16e49c4f96758c999362ac0bb59c59c630e614c3588b21c51827c2047314921d672764d82ec37936cb8418ae19c55a860d2384af92f14613650d5b24e48cc708b12213a2dc9b026d674445884095a19459cbd2e4274ab13509792d1e48e8690b612c1cc96a224d98e1352e4b529d0f)
(br 112
(k 7 15 0xdb25e2d2b39492962ce25ea4a6619c17615a20c872e450c5557730e59c568b954c59c6706715e4b4ab4842ac5555313a4b5410a99929e8ab89e90e1dcc9973167172292ab96129e998439334851113906aa862762bc3996252d8f29e54c27d3313926615e9d94f0b08deba84b1334444cc969392c44e49693b52d7d02baae648db47422c4bcbb07912a10e908af0872c42ec9092f1dd570d52ad23)
(br 158
(k 6 13 0x2760b24ec2342e4c916a25a5585c8a331ca759c54cc5091034a4e54c91ab60e629c5a92326a5c91e18a5782bcb393b2e4969650c75049a85885649b4ed530664b95656350c14e23c2dcab98b28229c5793649cc953d25)
(br 146
(k 8 18 0x2149684d55b1562aa2c4b38c74b49b0b090aa78bd0aa811e33663ab6274a32e625a9985394f1175cc733249b0ad11a274ab0275412964d8bd2445aa761362721629d92f29648c54d4f1062a653d355540ad2c4c916a48c558a723c52c5649a94e29219253a4e14e478539622be192aa94b162a7ace09ca9e5387b21e4ecbd2e40a09624d92f24224622a4d95b09b2b64bc6dae620d5513b172359922d45595e17231c52c52c675852be648830c9296d7847a82a782f4a748c4cd0f1568e852c9191e1766486484688529c8b17a0b109695625e525733241dc6f26a9d855a96192879361624ec8705cc774ec539232bc24215e359924185dcc914e0af2a2648aca4221cb90734ec54c544b92d54f010e5a89f1cc2f49d20c4585d95631c156a583b96a2c4b91b61511162ad5748c1564899217253855c4a9065782ae5c89d1dc478c71562a62e4648ab13a2bd491394ec9b47543)
(k 7 17 0x24e1761729aa462c6969411922925582e52115624e969411922d5590b525a9d815e55854caf48d352724cc9f86d8564ab90691a8657c1722386b0af20c5a8c510e1564787d4b4a088d1433251d090a462aca714f1064d90f))))))))
(br 110
(br 105
(k 6 11 0x13754c4c44c898aa65988ba4626ea58598cd09b27aa58a58d65244397216e2b4488c515e2945589b106448e5)
(br 137
(br 108
(k 6 14 0x1228b858a6224c8795507d294c310e2961aca31314ec0ee5c8a915a4ec49a66133262a58a520c1069c8930b130c408a917244519)
(br 136
(k 7 16 0x9c8ea26e2ca4d41ac98aaa3a96619c2cc811122e4016d674fcb31dc439372324889892d2661331ec9520c1394c54b04b55520cb909958c27aa08ea638b28b932426652cae9224ec18648a7a50420c1712e4790752e24c9229a85c89d96296830d2d66c1024895d1122c496b1a26ebf8254c31362dc12a4d41e55526c2c96208326c8914b1365c85c98e27e2d6999669c82cd330b752d6317132517)
(k 8 20 0x7b14626a2b24d41e8e52c49b1390629ca16c8b9622341329c88d1622629696605b394a31aa0e50ea5f4b116e31c5294d11a354694ec2c4469331aab284e44696609b0e52a53122e5895e166a085990a27e16c428af1022b64b49c84ccb78a92b2b882a5414f42985796b11a31a2e24a45c8117525a6393610aa887b1ca648262638b14b4b2941122214c302e22d92330e9d96627a64859b1e0eeb989513916656c26d3f16501dc9b274594af5142b6599832b29fa7615a4e54b01e9391665894d0ad2043da5a8b86a84d8a593911ab384da2e3553b0c91674b56531c264649060b14fc4096530c59431c4fd2d21e2d89515e5184d87b15222e59aba8c830cac9322e25696509f90215b45c995044b4c71aa43c93)))
(k 8 20 0x4585308b29c3b90f2c44985895620c548ad0a731d3122e0b14c444454c4e5114c49694324e2a49484f49ca224b4948e515a2a5370b993d19a50d4907b2a69b93543c27a2b64dd0f272205112868b9661110b5a229b9432cc8789b098a76588c915651a6609fa76588ab2b6294a49351529284e4a78c74c4a4a9605c53918e2e54f1568a97528a204b291129a28a6487705c4a0a728a911145324328444a2a722049529d1908b9922bc5387711520c498638568a72ac45cc94642a531051a6a3944b5170ee5882048f15e2a4b9027ea09220aba765cd3f15a58a3258c418589725547288c92925a56c50d174e422e94a1e21e989661162c45fd310459223254f04aaf28c9731566ca4616245c1262bc2649110a8b88c93d2e498a862522728881dd314544c50f11522e9289187729e59c87891ab68c96612619a1729688a90a24d432226384548b364c3)))
(br 98
(br 109
(br 135
(k 8 20 0x25a25a5055322245cb192515319328e1dc58d574ed2908131c45c49873296a289486f4c41cc3b92e0a3a524bd3b24a648d307309dab6276b985ed734c4a50ae95356c3c85cc5192d2c62b4588e627c0e6888691bc11625c518e60bec59920c954cb18518f227c43091152294934ec9b04dac60ee5cc58d530863c99a9b82c4cd09920413658a620774a426e52c9b09b24c4a54933426e4090a4b4204548b11290b64883994a26e4649889b9654a4cd4ec79094962a2856c7334cb3037863048896ad95312e27c7703352f2cca38e621d6714b1314a4888408970812b41dc1dc9b126528a356c25e4a4912225985284bc4bd371376245992d4c48b91956c4f9532648302b4b9aa62dd2d2fe0a554c2824c8b294a24cc70972c464a5e14129210624ca54bc26c2c5195342b48c9929b8a493b4c513)
(br 105
(k 1 1 0xa7)
(br 150
(k 7 19 0x1626385491e20415229c2a49b444589530211628e92e14f474a494d13f504ad95f2865f4a984ba5e0da9b992058a224b8950f231c4f8850972b48c88c8c91372b51d166398648c70994dc4f825c538ad1364c84099297842a3a2cc8344c16c6494a0568813245b8648a992e1bc9b025c5b23c3c8fa13215325cb110e5142b48516e2cc7344cb0854d1323a9b86494a9d929)
(k 8 17 0x4a4408991620ee15a4981bc932b22dc5889726c25c1e53b28cb1a6e26e24c14c7956c294830aba965cc2f624c9f9521525183b9629d88e94509b11e1dc2ba6e2765cd5b2942c4a18fa6489d899102444a29668b93111114f0732f603e98a2223a24c434fc25e328f20aa2d83295a2a21321325389c93708129c9713e08619ca91372cd111171e429c9784b8792044787309931c930a6a7e6644fd392c40b720c54a7e16e3c8488548751663c88f0e6499511628ea321391262dc58a3226c54426e2c5190cab7a2208f47423c58ade4dc4db0e0d21629b89ba3a294aa9411e4a9a761620ca4c90a10a1414dc4389722e1211634dc85474ad0971e41f4a714a04d94e978972324841f44d93b4dc4381874ec439934753f2c623a4ed2123ca932513))))
(br 105
(br 114
(k 1 0 0x0)
(br 139
(k 8 19 0x28a0b96244c8b12b215c52d1d2829b859a460be0c94dc31658c6194a2b45787b20c650a626e3b82b2be844a224749ca6e5989b84c9664d84ec6548c162618a51650775c4978a526c1864c97a23a2e68896611d11d2c46f13944425ca528e1620ee4d9929d84889925e132588bd14a58c41af60b122d23090ae24bc9e96154cb947c07616cb315e17a2bc6b025a721744f5551ec5ac630891223683592e1064f84c8bd0b317a448a5937294514c91941669b93607b26420c594912f44e4a52e21224d8428c61363684b9925ca2611326c5288ea6e244d5061454d634dc52da308327a2ea9bb220712e212234a96b0896ada8f862d1f2965e435a465ad29)
(k 8 21 0x9da9694852ac28f94922227caa91d22c91941094a969e847d2925e2b4aa92323a9b9310b94948c89ea2629612f14a14aad89b54c0ad4a55914e0b14dd1d4ec0774746a962224ad9491bc4a521098a7688a3e13725e8886f12f564a09211aa8989b852d5724aa9a465984590f1214742cc6b0f652c9d89ba4a5248892f0459461169783796225e43d5b044a5e908ad847916a382cc519161584b9371aa0dc2a661a520f6a784bd371262ae3b8672ce2f845a8ea585c4a4864a8a252a3844a5e52d530ec5742cd2912c192978b182fa5e9b854d592c44dd2103d9214a44983b61c2c29b8b1474a3a762428884593b08b28c15d1dc9915a28cb125e91a3e1110f60ba1ed5d4bc2254b0735044dc3d9114ec4792105caba918d544cbd)))
(br 137
(br 77
(br 100
(k 8 18 0x282b88b8a5a2c49c857a422e2b791905323c08225c3796e4e84289d2b49b84289125e2c4b945c0f8871271112c44989783e8812e618c2da2e5789794e21c45c5ccaf11723a4bd3711e21c8527c12e4e85390206b24e889870ba9025ec2e652ca713a888a552447a8a0ca504162b789f12e2de2192d23c5bc9d45c4fc45c2753b11115ebd8c9a7e9e9671029b89d89ea6e90896896a8247c15e909594f4bc8908b89022454925e0815248ba7229243aa612e1944389128229c5049d06514a50537474a9)
(k 8 19 0xe69089682da3a2bca925e1520752a44fd1d06d2041fc1cc8e92a9082243d395370e52744b44745b31d1121e4b88313210f1224b86f1aa18e3521372a46392d0f4971668e89f0b5a1e41848a2e5c82a2504c701d4790971bd3f2ca5244895227c72a3a12e4085488e98e1d45789728a274264369022e5170a09454fc2e41e48f25a8b9622922a22451d10205ba923ca822c437a1e14125a24c4089113e4844b4e526427caf20c2742e4951392a4272549710408b912e8b92a4889f89d4744f82dc4090625413f5c4a893d1cc519322a4c716615e72a2235519))
(br 97
(k 8 17 0x2b4b51450d64ec20c5a8a793a3285e8821669e8a29528889194524208f4454905aa223553904096a2b5310b527a355410f24889687b13b25a1ec5b2960b32644889ea7220412e4f86706545c45cb31550a64f549139276908339492428ea225a82be23d1d25c5985aa723784b4972723c82e29396722ea583384f8ca358264b312a3d848c652724848b93d25c2d45320cb90395232049e84747b23c53c9e96a2b4b1153262524a086b43c0b25dc990de15209d91e5e96226441845d4925a4c48895d1ca2a458a9629287a8a1022c41ac8e8a5835a3a5ac830de5e89f8b622e27c25c8313f47523029641966b38aa85aa728b8870de22e4b89f89722e52c379452a413a52c999061bcbd444b907935519)
(br 89
(k 8 17 0x4488b84f97218e9fa22122a0931056d1117a2ca8e97254d2115a09d8bd45c8e89d87331c5b1262745782444e97a5c8d509d0e624c2922965e8b92649109922e96856cbd2bc05a5c86f048b16a581bc7b2742e4c74448346407b45c4ed1d23c5c85c87314e5e8d52c44445045e83c94b1110668ae8bad648d391110b287a20d4b4742f48ea7622272a329b85e94915d464a088e96226226e8c9232820f24f4b14ec27a98ab613d2e48ca5e246a9a1e0a6a622628e848c5b15e9c9721323a89d89da3a5040ca4889d11e31c3e9262bd190cd98e035a324c88112353c2453d03d9222bc9c8831ca1d4409129b83e8911ca4f44f4c72a42441029790618c37820c4891214e328aaa9e3d84c94f47427a3f89525e4f84fd1d11d31c62d1705d1022bd39464b9444b5)
(br 73
(br 100
(k 8 15 0x5041ad2f06511e16c9f2b609f4dc2047b2b69f823c9f2742761ad1723e18c3787b296a288b82982d41c4af11e27d170af19c4b88716c3d902a9852c22e3594b465372b612314a2444b93d16ca787354c3d839a3a445210a28af1ac514a4814d1754c810691024dc8887b1451ac8f081274a90a98359021948e8911455c54909125e4dd3f03da6e0caa292f2e2a085146b14f54d230872a60e69b91910290810626e35a8a9f86306515e28a39af60ca23d7101ea6e90a220a9ab61412053b2bc2594b08f0aa25ca545c4444188f274bd)
(k 8 19 0x11d23c474c710223a0bd0a918e4c8f248d310af144908919020f23a85495a27d190af0e22f45289d09094e10e5e9321524092e0c726ea083a899102355190579521c43985325c8902f45b31c31d1d22e4184dc970a928a54c811aa18c3684197a27c9113f0bd18e8c87b0514a913a9f8632421cc20c548710871acc707b0a64fc8108345c2745293e2241ac398a72449702a46b25c4e88f18e3789b93d12111d4ecc713918e1a4b1a9211e063a7643a3a1d44fd372a418e4ca2e0ea4f89d1190ca2242c627c655245487313a4896a888358a48a94750f))
(br 100
(k 8 18 0xaf1ac31245c5cc4b85f0f25485495a2d85489615221c2a4ad4842a4428d64787b02945b23c48c8715e09145c6b0f6296a2852c45d3b2a69f87b0f2548ca12323c9b88324e1ec7307b0a62449d0910592423982951729e46415321d1d22e9d97d2220861cd4516c5156b0104328852a21e4a289095a2d91ea584854f0ca2425694508f45c4b13b2744fc5789d12214e398971ec03488baee8c91e1e49115e358b98428832b427445d3b4644bc29511122b58889191224747b06b27648ca884b53d372f42c42460e69d8d620d370a492147432aa62764e91706b23ce5)
(k 8 16 0x5e84ecbd15e8c89d04b96220cc714a0bd1214c4548ad9ca05f1e45e812c8f0b614c9731c394b52c42a4a5025cb14849906397a48427d3713a17a54861c638732f411e1512b4c72f44ed3f1e45a96239457a32918d507b17a43c264122a597a4bcbe89fa4627e968af46403a3c8bd0464c74c5670c708c98e246479622753f05492ea985ba923953b0c702da5a54821ca92d41cc6393218e2a4790a91ec6a8834851d0042a826393f334972c406f2465e89f2c43292212e4dc969521625a84e9068b81948b8b12f427ca909739423220c968af2f42c49f0bd2763984c8ca12e728538488ca1fc9e88914a1f4a94dc2540bd5dc539228c8e513e13f16c5e95247823c13e9b8751f4439522644a8479ca5f4b50308894645a93a08910e4b8549514ec8c848c830834649931d11))))))
(br 97
(br 140
(br 145
(k 7 17 0x2aeae89d2f41e41e4488774ec52cb30ca2764b8cd14b5140f2ac90608350d2745c2cce50b34fc47c22e8fa5235456cb124a53c47cb916c2e423c9f8970af20c9797a4844f84196606924e2542c8f22c23a82f8b61944f84c8b920c1065c8a91221954545c20ce522c0f252c4a42e449d5b1614ec7950c52cad91115e418d5057a86a2a2e53c6b)
(br 153
(k 7 16 0x2c45ea3e2ce9d94728227e4744da2213a28a8f96617a4744453b23c5148f8b12764745ca4e0b39665045ea928788889f92147ca3859a1eb08d510f4a42e2948a323e23e5c88fa76272888a916216a3343c8a912a2c4b30990b95f42d4a916223e52c47d5b63c498b98832cc2728fa2251c7b0990569624a44c8d52043283c8d5174a389304c91d2e44f89d126418ada2243c9b0b125228a12756d292fe5cc9b0b09028f8d516d17)
(k 8 18 0xa4977152b892f22c4d9450b11572cc116a497a8e85c845a5eae848a428f9410bd0a597a5c94543c4746b1aa23e0b36049489d52c4b89493635451825461095204106aca42122358a5841936288978ca5c826d1f2a4204b10b917a8782056117b1595952915b2c46a856cbd05d1023b8690bd49cb914b1595244a97f172bb8f20b0840a5247d5904893249a962c4b545c15a1224b825c2e51d0ee5489491e9f8a49660dba4e599472d51f13e2c22965c8a596147c6a822c2047723c518930951728f833ab627c9705449b0811ec51a3e146ad852cbd2cc47c598651721c88fa2223888858911146b085cb322c24e96a0b323e408991aa2da2e22e08e5a89b12e5fc4bc8ba8647d0f050c8f14d0912c45e972048972588991e5174853b)))
(k 7 16 0x45c172948b12465048a9212d49689b49425292a1e12949531222052c59a1e9d92d10648d2927225447422d290f65e8918969628b84582728e94b2f49729208b17c918832ce87849d0f2cc2a44a96a08b08b20d2307b2d44da2e5c891826d272cc4182a4438b543c9fa662f452c4f4831232d49d89b45d1114b1114ec2d52d4851f))
(br 77
(k 5 13 0x4b4a48b09372922e42c40ba5ca3a3b89311709349d291412bc6a8f229213aa0a228c925)
(br 89
(k 8 15 0x11d1254a4909172221ec4fc524a5a222228b92d111484978ae9628f82e51709323e2c51d08144412272a620f22e4bd1113340229411e50f5243785aa224749f8258588589723c88888e2bc2bc2c4b91bc244238368ba7609926248848a223345c91f1170de588d504c9ca1068ba3a2d820c4451f22e488b115225217a4a47908b97a8e84711f16c4f97215e2e46508315e3784888883ba2e5c88b91f264b50793347b46429443d1f12212543c49415ea9a3e988878cd4a49f86b03589f20d1706b13e45c4c96a5c831c31d312a68f94124a45cb118905b0b922c63aca4bc5893b21e88921030e3ca9608b31d9f15e23a23a45a7e8f9210889322a4579ca1461621225c8f233427d4545c24e20d171723582bd1706b2e46693123a47cb503c8990b149c1e4b945c1d46f18e0b645d3f0794753b46523)
(k 7 15 0x4a52523a4793121e4445388308798e4fc4a887a5208b2a46385b26e8889faa60830b114a64a8a1629da2e8f921053cc71372442585f1ca8e87308923e2c46a89d0654444886f16a1e4af063a3e29c8709149c47c47cc710622c5792133519)))))))
(br 92
(br 137
(br 112
(br 89
(k 6 14 0x1c9024c44e95d0aea220f444499a6e26e8f89b1346144fd6129c17627d4f2c22344489b0ae13e26e26c52a223f8a70fc224294571520ae5d93906e1125389b16c254268a9033a624e89b2dc29cd9)
(k 8 21 0x9089693e4e498a2254ca68888264c90955549ca42242ae898a9a08109516a8893e58caa84e9929f890aa616a4e49d88709f554a98b70ce43ca909d88893e90857d2123ec784f12154d1d1ec04fa7e3288926e3d94f0ac96b2224e44193f12a3247b13f27c9ba920f63581949f1cc5b8ad4bc4452305496e09f53d3714f21c1b22145321e30a474b386327e3282d93e4b8548b706c92e4e88213714c4b8d923c5ccad94e09d15a4a85b8ca16c2744b55127c54cd920c2a45a8ad1622944ec9984d0b64f89991f10224a5496718c10a548d609ba224f8e61b223c588ad14a59c16c9f60c444b715b10653ac29a83284291f09b89e5483d854a3e4cc6d4d42145488748454c3d8548c64b8ac96e26a1ec3249a911194294a920415a5493b2422723da7e0872142a4469025382553710e4f93612f102a494d0a54449184dc439522ce4dc9f4d4bb))
(br 108
(k 7 16 0x9c9062724c42fa9c8792623da222344e4b11aa57c0834454b47414e26aa59430c754cd598b2b64196b1734bd0f04651d1224b8792969d8878a914e358731711715949d8a52d2564af93515917a4d52f0791aa1622321749d43c5489d94a8e84a88897a5649a92f554b3)
(br 106
(k 6 14 0x25a1769a85789ea5a2d44d8918969764f85d9a6908b2ac61a64d54912d4c44d53b09da6a8781232bc968b131a5d97f45c87a32090a5a5d8af2321bc3c81ec2254b4c4588790b5484b327626d1d)
(br 102
(k 8 16 0x9991d27a45c9aa964bc4453111d234174979351029c8a888fa722bc2c48e85e89ea72468d617a10635a6212c27246a7627a4c51148c2fa9c890a4616a9882441449f2d48e93b44537098a3a0b74bc2a97a2729a96123e10a24e2d8bd48d0f0378b715e5ac2c45aa2e3b923037a3a48c5b3022722a28e92f0de43c474978f223a8b837a2a5e84f8911374f45886528a88a321314d447432a9ea328888b88a8f258823932058a3a9d91f132292b1a1e11727e16257a3221e0e28ca922329088e90f47c4291a0b88e2a489d8214710910ca3ba922c517063a5e8c88ba3a1620774fcc7484194af01e5172721dd4922a4845791f03e4088c92522a1e49c96526a11245caf13b15e8e857a424f85149a93e31c03c85444c926c27243cbd08527215e0aa9caaa2b5170995245552109c97a1928b921444d3)
(br 94
(br 105
(k 7 18 0x1948124a276528568a89392766352f162132878912ca1235bd7113b5344bc3b85ba761daba272272ae9631928882c498b0a1660c961452af69782dd23495351494b44b52114510a14b58c9912e17d1acad0ad2942ccb28594ec1222646b32517)
(br 100
(k 1 0 0x0)
(br 89
(k 8 17 0x27227c1b52f12727252c244234b08a593e9085ba623581fc6b0ec4e44b03ba729da461a716e9193b474296475512b68884683b02046b0f2174889235549108b8f20f2919114e424aa585b8f68e82048d15548c5391116c07f52c3d93e3288a89611a37813a24a48aca4fc45cacadea58b891d5442a288af615113aa58b748c8a82754b0c331288891ae25855b08aaaa979068c85ec5bd3b4c4a292525a25a13b6153147437e9897101e5854c51d5740b63baa618528a3b92f4d412c2da4614956c5251d4650f)
(k 8 19 0xb5a96aa92e2942220d49728623c3593e15527d2114b25e5685853b0d68e93109115a27e12c9892713f0b60ee4b53125c25c8f12d1175552115526256831c4e8c29550ca4b8963ca961251324747712a23c179730770b6419274e458412cad0ac2aa4b87612756c8d1271062728b96b1ac71c57d870d615a485174ed230918ca14c61d3b43c5640aaab2a58968b8b881e49517b5147b444594a2a462a24cc48d3116c9782d8ad0430b64f891047234878488f69d84a93b14f4456b13314518b4454b14b4e42757125e48c106aa8b60b69d84185b2b55b09f01fcc71224f84883f9061e4ad5442222a9252c421ca91ac4bc61d3b45519))))
(br 105
(k 5 15 0x2045526a4683b8ca1b42347d0409364284b8ae5dd170f6594978a5)
(br 61
(k 4 12 0x888ee2bc7d0ca0a65a829a4e5d9211064fc9f)
(br 77
(k 8 16 0x4c89c92223c4085d87706b0551dc9109d0e6224388ca46813a228552442792d18c194a509d0c212525aa89024f48508513a1945903988567c4b81395a1762c442953204478a548424408a4882748e9222ec6511c1546b11e2b51945c5242e214c41a5e0d68b95e29449d2d11715e0ee9a92d2ec9f01064e8971dc3588f2aa8b82e90a48453a221354ec1a5170ee1029688511d12f5c44084093514a1444749a9171855124aa488fa4229629652893a5a5551108ea761210710c2a886209f4d48e9211e42344352422445c8544445c9791d0a24e83982393a8c8ca2a22e20e23c83c92d27aa8a5e29690844a220d223a3b93a5380c2a49190e2a8921454c7)
(k 7 17 0x6b1321992944888f24e2648302048513a1a42448d0a61cd1713249caf10e0d612f24243ca5ace9a8a49211dc4d5112460b3ae69a8770aa2053712d49c4f42c29dade54c5141b4a4b122041391ad892bc5289d4dc13c08e9bb069682349113a4b447a968b93e2221494bcb52422048e83593e1dc22227c8e8852d43591e1b4204308fa05b22a9d8652c62648f8830aa4b4428772344b4b10830de0a45248f10e1549d11f294c7)))))))))
(br 140
(br 106
(k 6 13 0x52cb34cc4a4c30c32b28e817571102474830a8a5223a52d1751c51cd30ab29620c1063e93e34ca18b323a918408612464f4388559625d93102bd232ec1312bd2323ea3891a66634b8a4209f4a50f)
(br 108
(k 7 18 0x1890ca292a892516223c98a3a20451c8f9430a5a8e4189f15147428eb3a2a23c286a28a29022a853aca08d5155b08f28692a520494cd17498a3a598204a1a96246aaae213104891d102b3a8a53c9d90e10629ccd11524a58847d4f10614e5154b48c20d1706b30c1e48e90f2ccbd1232542d6a784184590f59c651671e4558328cd0f221e4eca792a0a8ace4a9565982055514b5144aab62aa5145502cd3b2548e8a723d11)
(br 135
(k 6 16 0xf22cca291722c15b07f11127411a8b9623d83c89659859a865ea662a2524524c318e534a392947c0792cc0be99a2e1dc8a9372f53b14e13b45c9b15634c444cd)
(br 93
(k 6 9 0x14b2420ab5552f03b91f15408aa28fa13b50d252c51712315123e9094f24e21cb5021d230d64844197347cc7)
(br 100
(k 5 15 0xa2a3e1770552c54534c4795b14550c9992516a28a4da2e524638bd)
(k 8 23 0x4442d44748d1629989c8aa8469629184193e4745442355b2522c44e4ca82c48b2a2aa8a88b149432835aee09523c9709f1dc564459661062964e46b51451ca28962968e88e8479615649092f0b32353b30d4308f2964ec4ecb30ad56d6702354b23a1bc7b0aa8f225841ab650c555234cc4cc3286f27620d372f4162a6823458a468e9290b54444742548e84749548d950b15c4b282468e88d25413a418aa296089255231e5550a912e2c408b0a258a3a2cc4e82e87b1324184195a4a85154b13a2b41e4b311601ad231450e4952aaa893312325e4e92920c12a488974ec5530c14b47448d4520c9d81164182593aaa88eaca6184194351c20cad1942449c84895516b27648d2f2926184795a2663da2a5e88e9368f8b885b0ae85553f2cc8a88b92a2a51f25e11e4f97148c9088ba925582f40554e45697a8f89b26e8b91d25e494d3))))))
(br 100
(k 5 12 0x54ca193f11d151222979592760b54742bcad14a9093e4944a52308743c4091f)
(br 112
(br 136
(k 8 21 0x13ea495d24647423e5995d21e51c51c2a5494cc9b8a4a524b54b0a3ae62aaa79490591cc9188316a17313aa48a53326145ccb50a48ca3382baf62aab8853aba2aa5b8792cc96a5e12a0f6548b30aa27c43c9789f2944cc5996aac89c94914925e9491f23a20c47c4749c8b54bc949661e496ace1560b5156538871362624a93e4e44bd5709709b21c194a71391644285952f554194671ed3f0a4a6606547427c4c51d5d4209851364a854aca1795cc135850671e42a49b1914c4dc94525a5542cd374bc17d52494a9e6a4cb95525a2aa254989365e54b04f89b4cd614d427c2cc266555510395e42696a4a43684e5292954f0952aa448a883c9122949a84faaa4b49b08b11d4cc8508eaf213f4bd5548d21)
(br 159
(k 2 2 0x48d35)
(br 135
(k 7 20 0x5685a975524bd9852e259cae95128a1529ca5e47c9294d23a20c1990929369791f296a493b12f4cca90f22c5530b684cc9b2a4870871740a922d492d2ac86b0655d46152f1629485a8268d94bc2085d09f1e44b46c8850ad4a49291f5642526ca960662ac4d87911608b5645e52f1b2298978d652ca9097a8e07e59c5448309b0ca42a3e2c613422d7313a544339855245653b13e15a6c92a1360ab2b49f2c535)
(k 8 19 0x29216d47c2996129254c4da7220c272544a294947ca592f4a42c255897a3e4ecad05489547caa8b129615a978b311f4e452d294d45d89f25a494908224c290a0832156513b26a18f2a69992f2464ecaf13a22cb98143224a99312daab90a5cc92819d2124654c5e54324a57aa225ea382b46a8ce1f51f05449d9434d48526e134b786907d47c1ea924a84a84d414922d532cea3a5e254532ea52c09a9a8850d24b4a194b03d4dcba825aa48b722c22d1f3525d52f18c50c50d37053595211792aa1a75841da6a51c53d8f08524231853d213322aca3aa615e9c929262998ba82bd6f25a90a4654847cb10b116c2dc22c4ea6a2629da5e135296989671b9544554312544bd5d13503f11f4c4aea5ea482da422924845a87b11a2924d4b3a6e29c1369aa5e5796613331e5cca88579214ec4ed491212924cc21d614b45254726e9a86927d1d))))
(k 8 21 0x9a855a5a13d4c4a989481e50f2629aa76043a5287a6625a5a98645ca5811654d312ccad93b1312ac43c11f2549e95615629c45a1e13e588bd4c41544ed612a213b43ca8a62474066948cd22c4a56b13b52cb34d419a5588345d230b10b9a760ca5649ea4698827c552a25a89da962349693322e21cbb11d0bb4a48b92d5241769485d9511862ac4c5470bb055a62a399b2b662c1958119a11aa79271665782ec2bc830f21862ac8b55d1d09e91eb284597a9182ed4f02ad1d29ea199b2d66191706189f15151cab1310a38822c57914f4f4c1976918618a7a8eada5a2462465d8ab22ea5a420919862525984f90650d0f13d5148a91f22e52c5b51d2926c84dc4a5471228b89ba3a4c45dc908b321e9a810e45aa62c4bd1371614b44b53116521e9a84597a91815e5eaf2162b694956cd3)))))
(br 89
(br 114
(k 6 19 0x54852c9d2ba26e549454449e9312422b49aa2629411d2a513052c9106b46454a2609944d372468896a4a415213291a325049792923417689962494444ab)
(br 112
(br 86
(br 91
(k 6 12 0x254831364b43f8195531063b81a69a8ee03ba6a4ea5a8981622b86510213c9116c4742daba36c1dc4dd1d23e4b455a4204ea2632851106484408ab25257493)
(k 8 21 0x2a68992d0969314ec9a93d4fc4ec40a665147725ebb89088992f28a3ba4a1134d4be92113554c5593b47c4d49092f2961774d4a989547d9725248c4d4579611611dca292916d2262461dc9d88311f24692839126ab89a86e28a33aa623e4d4898af69c25e3b889a42cb8ab9b68e856c48469a7655c44d5325e3b94517d2c24849da3e2ac9492361c2382c29aa3a36c1344f87f1b28984189f0de92826a1988996113c9d28a3346d8ee25a36c3b9022765583b91d4a41b68e933252238aa91d2269088e8db0ca2755759c24a5892f18525a9096523e24c9185783aa5a2429a92913147c47c4cd2354c2bc948a936c4b45789d1b649a3a26a1a63b8c387f1871dd3b01952d2ba3ba5e1761fc9312a12606f24c7f0a916c52c950dc34c4bc9aa5a5044fc9312a268909350ae12a9191d1594bd1f44d37))
(br 146
(k 7 19 0xa48f8a91564a59111a4b4b10ca5049189519128248ccd16a09123423ca909b4d44bc652921262dc1cd3715323c23cdb11f2ac4e5353342547512908d2c42c4db1f41dc479372525aa3a1621228f8930ee1744a94126a48ca524211d2c2478b091223e9e8478adaa609c4f43d0fe276c38bbade09d9224d4aa8895dd3f1dc978224b08b09391dd5314eb38419612dd13)
(br 152
(k 8 20 0xfa0b60b26683e8751020ca228ab2a4888d905da263645555404b2a4650e22c41b254c418fa1e475102152c293a0e2335450888fa4a4918474a947c908194a913a898810229522ac4e89b8ca5f4a29323641624e8e25041f4cd4d45bc978898bb5dca78999114dc918419392dc4449baae13e5045da5213f4e444cbb47c5252129420c8e9aa0af0fa2c84dc9f0312ac7904ec9f1e43a8478b25382c8792ae0f24e94a08f1f4274889060f225e898db27c23c8112416413e3e91d26e3c86507d5249083289f2049311d0ea5486d87907953c9e8652421371c513264b508306aa6a624998b1282aa94b27e4ec48d2f2ee4dc5b853820d1f4dc6ca2603aa6e22c33b361525b8514752729789c8832ac26c4fd375f44dc1b2328b55557744426e8894127c47d2105715747c4d51103715e5485592619c47c548ab2dc6144494e1572663289b2641d49d0a726e5a84496223e524d547495)
(br 158
(k 7 19 0xa49352de08f92a1112558933e5bd2f052a224492d2a63543f03f48c9492104dc8912ac4a262462221492724fd3722248c548ab62431655b3e2926a87e272948fa09ca26c28711595c45649507d4d46d847c95484b98af1544bc4bc44a7655c4a8af24616a48c5552f4444444aa42ae84c89794e2468f93512f4444e52922627cd9)
(k 8 22 0x55d1d0750b11528ea6e22696854a6a4a45282c51d22613947c5048f953474474a99232ae4dcaf1370af55c8f8ab4842ac1128f91d13e44c91afa16a9ba2223e4d4d95549508e83f10222614f1aa1f93747440a3e5044752f13923a9092a16c1949b94f1024fc9991f09526caf0ee1529684dcb50a9194368a78fa065254cd06692aa285a93a295112520e653c5582546692f13b4dd1d2424b43e89b88f44c1564aa222640fc4bd112958913a22227c4e8bb1524089789ba3a4a422aba0950cd5151d5cc334d52246ca9225214a2251326647caa85148926a11e4dc7513a3545aa3a48d61)))))
(br 106
(k 7 14 0xa9296a485da7a1529082468e9564a87d0474a0a9224652c5ac3a899ae28981cd1315e5d91d45c1765785d841a2625461a2e9093214b2628e88125248c908579765490f46448c55c3344d9564b43b91317a9894103b91d45d192420fa2248e95334cb10a090643c8983e88314a9489da3a24607948cc32264a84a479524d9)
(br 90
(k 7 22 0x13127445c9509893a4484c49d5f44c499444538a484c90213248c99a622721325b48a9652445790f133475194dc92813127e4e4a793d189464a886b1029ba2223233889244cd01dcbd2460b29765e94d2c28b8244398791171c44a9321951d4656f026e4aa2223c911192642f56f484a98c712107523a63848a2223a15a9091e2424fd530a0a424d4ba94d0f24448108113d23cb795318eb195289929)
(br 135
(k 8 28 0x2320b8962162504b18852044983c8b1902469451566d94b18634d2f2861532ae29c8c9414bcb08ab22e31c2aa53436d192c24f4792ea34d374ec93817b4dd49224594a48b72768c9532f4999350a297a31d1d2460db141292564548ee214498bd23a9b9611562744bd350bd48c638b3a329884985884890212477026c795943784089f2c40b24094a244854a426ec3897ac64a4a28b188c9564c44dd752c24a4a2ab62c6218a28950815d54b44454ca58931a61022249890a2445e8a925a52444d194942fa258a88988ad1e44e9672c650cc70b71ec14a63a5e20c409612b66c82c5230733651f)
(br 139
(k 8 25 0xf2282a18a5a6e30a9d89bae64d81c4934f459cb98b608d2524089127a52c8508512f02d8921e5412043a8429625695622425a4f4a489113290828a33489524aa80f25297a2a2a282bac25c49a9412aa28a5895a29a4d53d34c54823e5e9a688a262764745285b10a44d251b215644c2928984794512248c44c930eaa08dd94b16e15e54a3a152514770af5644f91f2342ac89a224a45e88111d1222ec990378ca4449d13b08113a10248c9c91d0de2256118e4dc1dc5ea8a0792256525a445131112ac4a96202c24891e4dc4a8990de1325147315e5ea26494328a915656852d1d36427212a364979652f44f91d11a3722449909930c4447d0d92b463a26418204329372ea5551334d19)
(k 8 20 0x4683c829254a6e1cc4791a0b88ea48945444234c70454794ec639628c8b089aa6e6985855d26e4fc1c42a2aa9452542ec5549115e5149904e937151515110ca448578de8c84c45ac5b9312b492a5e52c8c827cb7965225231231dcd309795a16513a4dc7509da468a945464928952c418748c24a8ea7e29c4a87b1234ecb111912a494a2a5e54c9a89ba920aa96214e8ca4690848d4500e658a3291a6e2744644aa5e54c9a88e86f5240bb4dc9d8a716e91a424c91a5e89989d88328a8e85dd1d1bc5549c8a5a3a9f9b211d25e1324849da32232888d92f454a5a898ab)))))))
(br 94
(k 1 1 0x121)
(br 106
(k 5 14 0x4f82448e90a554a089e9c24844d919292136898409a653917)
(br 112
(br 86
(br 109
(k 7 15 0x16728614c2762186d122112ab8a94dcba86713724c2c52d093046a6e39849a9e26e2b89da525ccaf1750735449684a54326e57a5e0ae097aca9b86692e399610854b44749b842a5a478979028984d8494559922a4589454d49c8928abac6545412762c69882152f2a689833826c8558d2909a86d25c204854b50f)
(br 144
(k 7 16 0x649512ca4f82d49f44c0d34dd3b25e25426e9d83aaaa4b4a8a3a226b289b86f55c7304fa6e2b89693f2ca23a4d9521922c469812eb793744c4b4bb2a4ab8545572548f11d151594529354a41121a49526e558b684dd2d12613f136a98bfa6e9da264cc545231564a4979022265941529899d25a6d4b297513b4f4929792aaa98ab25e4a51f)
(k 8 20 0x2ac4c497a8e55d2313a4e4948418a999a8f89716223c162334a093125e55a7e2463b925102048c9308f2349895908f5053f1765492f12a5f49b8918b70c64dca08bb25e1cc41aa689834d3f1524c49b94725243c5a8af27c8e8b083b99a2aa4c42ad4121e4a8418ae21e589650952264dd2f13d2263692d25208713a27a59424c504c91364eac22ca47d3744c9481362824993a4a4ac9635849886743c1764e9454bca90b293904d8b89768992f12a4e952152bc87328a2aca88bc84e92a1242c8ab16254531474254564a9a5e226989292c24089c82ec8f0a5a264989990243ca91564a5250ac8c90a91373256509d4cd1309b992979290d921c4a8aa92522634cb11291b244d310afac24dc559294f424a9795927a4a4af27d35)))
(br 77
(k 8 22 0xb11923e86990a1629f93111210a5784fcc909893a16c26e49494a7a24a275493246684e96224a9686491d1e426e9e881133494559294fc7d15e08515e44c9f8ab14a335492224495210e0c92863e9522c44493f16e45824d1d12211d099089aa64747927a5b8a514e102be99a2c42bc3c91114a398650ab2a42625493a0af265454d44d53f13e4a84f8588398349625251d1522945b92a0b4248a48952042c48f024d1d0af324988872245285296e23c474bb1711929e8ca1162c4204951c444c44d1f25e928528b28a5215294840e60498ca1cd372bca388f4742bd2f27e0ee8783e92510a474328814b42c5290772641d5130a944412558c4590644c948992dc0f22c4478ee2a45585590a5289785392f07d0af21439a6e2244dcab474438a51370ee87913324db)
(br 158
(k 7 19 0x13b4dc36d2f11f09f2b6b0a6a25ec589f93527457c97ade8986da522ac44c44c9ca6e9088989548c1f41f52907d244448548ea23c908b188f0ae4a8d914a26436c4799a12a3989a89c96a4e9450b50834bc2b92913a16a3d9652bc25e4a83993e5582464cca91292ac6d8fa2942d46d8e25144492132511)
(br 68
(k 6 14 0x2bc0af2264293f10227e6688d24ca913e2ac25413e55aaa584b112113e6484988127e4bc948830979628991115636452857911324db)
(k 8 20 0x8d23a4a41b644c499522d52514a27423a6d91123e48c8b0a91b6252294929710db0fa9a86da924fc908ae5cc2a49092920436d4504096a4a84a8e627477022ca91f408113a3d89327c6d86d96e4842d4a90951b6584af1dc55a620db10226ecb93f26a578669135243e8b093e48413e5a9612429889292103a96a3244588993f1ac474c692536c2d531584a90db2ac24c9511309310e1f44e8a5262b09212dc51415e9b92f36c4f8d911d3244087311e2749486d95609f21e4a84aa5e48c969292d42a45a88893e36c36caf2429889785aa263e82a50f27e2920f651c9492f23a4d4a93245b8af0cd25e21cb38a527e4589514b36c90a4ac2892824ca923c6988b0e65144e8ab15e2dc2de5a8a519a5142744589127e548af2541165482d5614c47d1111562dcdb5cc65)))))
(br 86
(br 114
(k 3 6 0xb125d3715652c25d19)
(br 108
(k 6 14 0x1928a94e4c4ad94f22e24a0a733450ca52ac3b95308304611c29c7d2a618ea78558d60a731c773251d0e604398e1ccc913b54c98a2628619a8c91e12e54d0f)
(br 150
(k 7 13 0x9d9360468e61a4428af5146389b8b394f31c1dc2bc4b8e629d3504b8e62b8b89020e659d3b1f46bca48c6a9e5146bcc39454ec0de2769f8b658c3996d59c2949a8cea8a31d4126e4786388f29e25e27e39876c638b66ac23d630e6a7ace33a59d3747431c4dd630752824094f11e2be25d9350d13)
(br 100
(k 8 17 0x5ccb18215532b64d44d4b198b4ec9b09759c5ec24c525431434ec6b0498e63e89d89d8794dcb385ec49a761342ee4753b7144c86950c1e55723c1f4a195e26e2764784ec7358c26e2a9263ba2e145292a190629ca785048794922e1f5352e614a1ac9094907359c3e83994145c4d5734dc8c8564b092109317d0d6a183c91e1f5491636053713f5048c84d87d5cd1d03e90626c5441f4c99ab20c2d8468e6a484b87307d31c6b0cd0e625c10c4b8fa49a5e06a0791870e6afa42514a08c38794744751911d0c41cc1cc794dc8f09fa3a1e439ace2be2ca8a96722e5f4a091926a27e4d4979430438ce329515140c41cc7907133443c434dc4849b8cd14e408d61451cc479371023ea762820732c62cabda8a4fd372424d45151d135032a6e978b4937474408fa0ca13e1651b468453282bd82046d136525634dd432bd13)
(k 7 15 0x1221e4a48499520d24783c86a0f2588a50fa4c450c9d87913711d0d68989d9572c4971411624da2e2861f49895f29697844d450b993b29234a6e4bc928ab25222a58a321262e68c90608309d8e654c794dc26cb114144d0f)))))
(k 8 29 0x23a5298e22a51416c89026ea894a97836a8a4549e897a324441f53508e8f24449b0a51d4c709b89b18e97863a3a548328922c4077294c70a94dc418ae0621e48c91e20410258ca92a22761d4454570925441734dc4b9414d44bc81514b095e23c8d0c71352bd2144cc90b999211123c0570751625481f4572348892e12e3c8a52bc2148f2c69b88302a49b4bc9083483d8c486b194af0af4ec8888f14a22258a6e6489b96e8989782a44dcb125c4bc5448915225e9f87d0674f4589213251307520cc733404c88e86712124c4f94a20cc71430fa4d84910e0b62a48f15e25e4083e89b2c40fa5493707b07b204af235133252d0c934c4c4529564a43340aa8e91131d4b))))))))))))
(br 105
(br 114
(k 1 0 0x0)
(br 85
(br 106
(k 1 0 0x0)
(br 135
(k 1 0 0x0)
(br 102
(k 1 0 0x0)
(br 92
(k 1 0 0x0)
(br 146
(k 1 0 0x0)
(br 151
(k 1 0 0x0)
(br 91
(k 1 0 0x0)
(br 118
(br 109
(k 5 8 0x2e647c3e85f1420be26c2151711b12e1f4c508da2e5098211e5d8b3)
(br 136
(br 98
(k 8 16 0x9f17446d2124e0f61d42b48944c06d224a31321640c42c86316613e36a262821d46b1f409f2d4990b25047113d2428e82b8304731460e63d8ea1211cc898b20ba44c9f0aa8e68e9520590e61b490a822640f62b83047d5042b52166c1329086d15206d2a40c43a86d0ee448590ba4dc7d27c28d1d15411e24ca909f2ca1ec1f53913916c499122f86084ac7515a518958a32644aca08d607e2b84b96544ca50c111650847c9f0d61521424285191295850a7611215c49c8f15261c3f8a744cc3)
(k 8 18 0x9109ba821dc448852844f85086b07d4f4a70852aa284410a508f4f48a8b21122443e823c894f465089844a8a5953d22a554508448ba484504a526c1d423c912d423d610a5122296618c712b20416aa58409492ba4545656d4ac4aca322e0c30312d55912b5b45187d10245d1f0acaaa27c51a363c82c95d23628c1e48122e0ae57c8e8ba9e8448b514522e48893945614508991451d413c3c82ca8252a4212b08f4855f1865bc9484f94747c4ec7b0ae2aa2da618b549c2aa3d92114613ea292b14a2d51744cad07d0a10b28980c4852242e8a30892d5310c113d16426e3e889524b08710912cca904895a24e15ca509eaaa2c8568ca1132b47109f4c4d9))
(br 141
(br 137
(k 7 15 0xd90a111e6082d4370af8422be1b8795041dd6f05d594336a593b15c2be3989e1424f94e10a4b8bb89733e1dc25d972968f8538484a727a18a98a822ee9a81dd4127aa7b0e1362ee5057331e10a14264aca142a685093d15a5642853516c4c52923e36527)
(br 144
(k 6 14 0x1d4142a28104b32f23989ba6a5685648b8931cc5d97911e5a89a8ad8935c4bf92b09b4f48913b26a0915648f89b2b5190b54c46e824c8f92911f4ec73256284c50a118e2b45991f1313644884896a1424acc11372eca5)
(br 158
(k 8 21 0x18a3026485685281990a26c23d3b12724c6389709317327642aa2548771c44ac30a568824ec8902a46b504528ad192b083a93b06b0fa24d51264374264648a531411d1c4c55041ac474c5584511b21923149d8629123653109b17d2143b85546b13e628ad1b24ecc10ad0c916a2946b11a0d63688c93e28c810c103887d11235a3e3745682da7624c1ac609b228c910ad192136364648be16116a388811b210a648e61553144498223e5544c85b10a364478c10d62a46489b13b4646e92204b15a4e45d98224c8f8c90850a9324911023e82f8dd1554ecb49194c45d)
(k 7 18 0x1751763c82444ed7114614260ab21ad5514107d224428ce8a30c9544528568e63c8c11426289b85187331583141122b088f9ba146077142ac96f12656a321429880d64ac5d83a992ac860ada5cc449192845a85095716a0a26ca6208e5186c83b9422ccad1ba07d55c508732722728f86094a628b98891424643d891176324dd9314ed4b))))
(br 96
(k 8 18 0x8f85192b2c656c93a7a15a326a989b0aaa4e23c4b8ad28c2569e9291ac4f55b094a56908909551429daae1460d608b1743e92723e9e89094214251aae2ae23e50afea5845c988b695a2562b48b88f0894853d55c2789382728d6b2260fa14e3588f0894844c4909422922429e95a18652d5901fa4e518112368a4ada4f8b514a0e63a8988fa11e5d89495d2426744298512716d51c8fa9223e9d95a2fa5bd3d44d4d13b29622e47c7d05b28c529133145244ad2112b4ec14a5554b11e8f85093b45c1dc2423b8a5276514a11875540ed3113b15c2249714945c2846194e8984f94606510a25a5e446aea23e3a8b52253d1290a145c8a851ca10ae0ea5391712e8989592955417f5545d0bf89e6151347c6fc509465685292131561)
(k 7 14 0x1574f41f45694627a9b83e8504a91324c4c5048a7a1e450430ca347c429492b428cb54ac10a2d4518892646e88b98a0791dc2448507932628ca0aae56a9611723e4aca495a9d83c84089383ea3e45ca88f228452c1d8b313b45c4984d8a523d2107917f47c9d93d13b30d590545774d45dd3b14547c2929a93e50447ca793d2aa5cd29119047ac6b494b2d693a26568a98d60939425689915245c6e8c728d4d)))))
(k 1 0 0x0)))))))))
(br 139
(br 108
(k 1 0 0x0)
(br 106
(k 1 0 0x0)
(br 135
(k 1 0 0x0)
(br 91
(k 1 0 0x0)
(br 118
(br 141
(br 155
(k 7 15 0x126192aa8b54ec28a6492b0cd554a10a127a5d86b0c918d2ec4f4c12da3e850a621424489c81d9732b4358a9256554c504c46910a9d9660b34f4544c50b35846089594214218a9eb121929897a25e5ac3c8cd27c2842b49e92e27a498b31310c50f226d3d27c314a28bba7a4c45093b4bc2a4598c1136285890c548511)
(br 110
(k 4 6 0x5d24429635ac25c450931)
(br 170
(k 7 14 0x648988a70d2136548a513e608b51460608c91753d2961a42e29d8f2568264a709315a3246087b07725c3b15727c518ab8ca628b30c91594d42d4ab8bca6a32459a96296a293b29a0b526666a622626d9421394ac2d46293d52c9d86946dd4d174ad04896a1ec790c14c511)
(k 8 19 0x1b66288884a55d27262a5e2ca9d8a9ac225ea6862a662a29a86488e8ab9b6598971260652cc6485286494e608608c92b47d09123a23a5282d55724e95851a721323044894e2cc2a45f0913244ac2a51d334c54f42b44e42ec2d53915a334b34f44e49e98a2c250894921272648584a107f071152358468c60a125ca513e6289e9362ca5d827a6093555ccd1651352845d9112d44f428cc52f42ae9e84f98a64a562c2b8a96059a72474475793261664e54b1391ad3d3162c252c58577316628599393163144dafa2858726212125216a4556153ca29272664d42762140ca5997abf85e94a2d42ec2ccad66c10a56a3a9e85e8db0a516a2ed214c409b4f48526230a5d4a132569))))
(br 136
(k 8 17 0x2fc1f4488f61455553d14515a5ccbe93927a9786293125e3496f3361635149b9550ad0574845f8c504f29415a909571a455d2f5dd6105251f2c25c4a393b2aa4b462a8a15a25a51cb2a8a3669ca7a5bc0ad18a9c8a51769e815c408c50e65353d55497a5213615a58c5daee4ecd689e97717d056c48ae13e0ac810e9aee64c485bb0e616d6ed8b0b34ec7b0ad28a2dab18a2ac25252f4dd4b0811462445242853718a26e52a5e27a524a584095758425e9bafabb8b58a5a5e3e81e5375bc4eca599118a326ac80fe62a6e9796f1a41762ee5f93d2b4448aa9824c452c5545543715552d773140832fcad155304988be948bbaca9584485a94226212f58ca12aa4f4a393b51427c4ecbb90228a9792b24e5684f54b3144ac2d2bba7649d8b0bb2961ec15cbd28ab7829815aa2b122245289598a348b585685198a1cc51ca1076a59270b62ec66c9b27c47c938aa942224988850a12f452cc51ec5ad2f4a513)
(br 96
(br 148
(k 7 15 0x988328570538a91dccd14a54cc50775a405f554ad226226428a516954c29d3108522462c899533151f11f14a2e6628a5afac08428b09712724cc8998a2ec4da5a15a1692b464ace2249697a26215c2f455c575841ecdb0b08caa9829561135262aaa2629e36ca99131242c25546526e958296b0b3626e959314bca1)
(br 64
(k 7 13 0x7d14aa282242955308a4547d0891641f4712c2086224488bb13e329362ae0a9aae3e8555534e45252f26cb785d8bf146b089d9332429b8a295326e27c894c42c244c8916155462c4c54951454c9d94b2562624f8854f4a711305251f26d2f13b11a5d95511f2264ec29d3d17a2aa5d8ba17a55452c95a3e518584a2a920695553b2fcad)
(k 8 17 0x2763d8b5b1219aa983db4e14926cb9826d631769d8b1a969785f8a61535ad331312920c50a144d2d0bd4cd610a15bcae8b09315acc38b088fa7654d4d2ae45452417128d890a5594b592f58421452aaea5825c8aa3e5fc5092d2924eca996b55413618d26d3b0bb32458c4d92e27c2ed4b256978978f61762d62949b0f69082852f1123143d99a14b4bc0fd2b0f627c99896b125f85857714d371944b49b84dd692aea499d13927a36c9b8a285ccad2c69793d1635fd3b47c238979630a64e4590ad26e44d551134c41224d826c4dd314bc7d14905d4f4aa95a0cd29c8954c73)))
(br 86
(br 151
(k 8 18 0x911155e454c0d2a696a2946144aca59795b45357514aa485dd614e4294615530912d53d08fa9a4e51526a408bcb2211f535211492ae136b084ed4b089ac60c65852b284811391c455c2cc812444ec730a154455c5246564490a8a1492e695826d4517b1834ecce8fe28a4b8bdb6e61ca48a292b52d611192c235258d7b296b482cc52d731a49591f2d45b4b09222d227a9d8b4a92296c3aa21921423f8a59452a214210a4f5614ec52d4915c23a5096a0fa3981cc9713b174916443145989dac6324ba9a92da4d48ea429b826c5856b5ccab89b92b47c898bb26618a5146493952d29)
(k 7 13 0x9baa22241f422430ac213e224812a20d24c97e1525cc5e83e97e1e53d0a90fa26ca319b08108128c3c92126c898a295713e2421e4898599464d8518b6c485989baf61422f4aaa961554a56b0b31421e5531ec44c66d4b2a65d82e23c955142a9a7617e514a989daa2137544aaa962c25088f94f29258c9393525290894a26bba9a12e4f41e462aae0f28f8409464ec91))
(k 8 18 0x488214730bf3743a9352aa1372cc3c8a497e5a848a522a24c42ec733345383e93732427c0d648a52628628cd28c9928a14636c5485a97e0ea4d84cc7d14654ccd08929c27cc910a4083489594b2a62848119a3143340e2959224e4408a926294858ca29425e84491916a2845381165d96a2449594a12d284cd1521422149a8b527a4c4c909daf605325d6307f18d2c69d9020fa314a4a960fa2045eca11229584ac8e8c9284a493d0b1aa23e93113b314370891631532962b92b0692d4a11523144f02ec8b13c2d4c918a27c31497194324524a5902c3a6e0a1294244649510e2484c512b4542f5314a49907d2620e205b4c47d54c2963596616a4489da26192539291cd2f)))))
(k 1 0 0x0))))))
(br 118
(br 141
(br 99
(br 116
(k 5 11 0x21c225110fa18a9d84894e5486904dd3b1a41ec9112e096ab94f11129c5195a26a4ecc1)
(br 158
(k 8 15 0x5cc515750913142253516a2945443aaba13b2a4ab84da3e15226456853982a789394603e9525689112e49c5d15733a604314568ea1363053b2221226cb2212e49c54aca15221cb5554594a997f28247c1262588f89326ca8a5e12626eb597f336438ad9532aecf8c08b5aba56cab95149d2b08895a24c329810a52221949916a49c6e8599b21223647d4740e25649b12223e5144b8fa262498b507d2f41945aa32648b08c52aa17aa89311826045cc628c1166554751772d65751109b47d39)
(br 144
(k 6 16 0x2cd4f0d95044acb293b0b2a9e5051d0975a4c5026d3b4745288e9262cc2b51115722428a8889323a2cd8d4dc2be5693b1368f85aa3226a122a296510e232528d90a52d5710afa56988348b5232648dd)
(br 151
(k 7 14 0x2946c89c96a2cd7d1352fa2d4c90c94ec4e495aa216a0aa14526c750ba8eaae84d9513528a95a0992b4a515d24429487584166222bc95b11e0a91d4c2a3e5682b45b2f26ec9b8874ad6d0329152f48f93b13b2945449d8a52d5191114742cc11d1acb9a9e499351370914e4bd0870872e64dcbd17953caba5628251456854a7249d11019cbd4ac88a6247cc5)
(k 8 25 0x628958a695a8f8991260b62b489141444066aa8a317a5844ec28cb6a828f84accf93549c9998731e5fc4ad5713957c1d5771514dc0f257d1f1662f89ba760a3504aa93923a3054f31428c26c9d9872be8f83d89b4dc47d6113c0e29d8bd137444544c51125845d564122519370d21dc4e4bd1ac15a9989d9271925346446289314a2d5372c2ac86b60c11f2762f43895aac86b272146ba8c916a8c8388b091129e4ecbc91d2322724ac9a911232aa82a5390692d48e9554dd5902f49d8b2a226289dafeac97122415b4e423d19564958276a7ab2aab2260c4d90e28a2724657529e6e931)))))
(br 147
(br 90
(k 8 21 0x9a91d28421c2448989905e5083b1131b61e47127c318aa98218a2222049790e5c4468388ea4749c89f28c2a45304c98a28c6b09913518a534b893928c890548811a42e8348f20f22b93d2b428c6f11314b1133242395a36c4486b10e2947308737413e4c88515a5d8b68c2ab605f08727c5b09f14c27c730ad18c498cd8b59572cac79a32b64aca91394bd3d1192841262f48894d2a45051911927c232438bb2844d52f0792b55905f25e528628b2a7a2828c92f1572e24aca9a623583194d2324f4cd91128263cb7864a5e8984acad90e294a30a12622aa4d5852562724493d28213e1b4c505d32ab899a478a093925e4ec2b48f92b54c4ad3d11f4c43524753d1124e42e6a98ad4ad3509794154c5cd3b13b1c4d18ad4643044286926a26a23c9f1772a62a69aa5614111234935057244ad25ec288c8a099a05711a474518f2568db5c4a7)
(br 108
(k 4 5 0x44c4ac8ea7a1ba44d550a11122f559)
(br 72
(k 8 19 0xda509292721429a93d0bb2aa6485094609b214a78752f42565094a17a8c8509d230a2aa28d8b29e316428c594a2aa4c842a3a0bd5b48c8e923e555752725685e8a52ca13e10a5ea6a28c890871921a41f4851262641b4a10a115a5285b29c6e81422da4f4a7aa24285eaca3243ab3e256325570c917ad884794a5489582c8a893b2a49a9322244f4e90a891329c498892142480ca499d22648f84394e5284294214e14e4398213e264bd0e92b408213e0752b05b22427c730a51959b0bd2b41cc29c5b12444c7d23c1b63a443952124508225131d24f8c11ec17a3d88f14a0e221c9910a2566087914e27c0c4ad1b64b85e855d410822829c9524749492f2624d44b85ea7a17a23cad29e12e36c650479521948509e9392f44928cc5)
(br 81
(k 7 22 0x18b0a12f4ba8dd10a2aa548cd104284539321123a46d1b64740b99555ac8892923a5495b2ae4bc9885ad412623053d26a0f25e91e52c55c55429d4b2b6958888a62222848995a1422a29e94107b52d730eca789e8aea6223a97856a6a2565e8ca2524f4989990da1429a939124c509f1b62b4464748dd1b481)
(br 180
(k 7 14 0x4faaa3a43a4a729a2648e84c89f1825c46d8e955c6e806e3caae64808f13e3caae5c46d8870d62ae4d86e5e8324282648f2568e91423741323998a1353145094e17a368b62ec17a4b856a3a1267484b8f615a2e25e93e182438498bd1825d8dd13510a31a5c4bd1ba294368c523a4782d94e0bb5e44f53132449)
(k 8 21 0x14a0f65e8c908513d192276ac92f07d0c529ccd14f2844f49b1123a41d5192a46e8aa83998a3a4ad0478f228426d8d1354ac3583392636cbd03995a3a46d81a4bd1e4304cd0ad0e66284f8e90ce13e3c94a2960bd14226d5d1923c85ea7a0cc4f4c10a118a6684486317a358e91b64b825cc515a0d63987929c370bd2aa294538c90792b42b45b10a0ea214a90498570f627c6d8b613e1283c97a0b6538a5182628261821825085097a3a46e809c9308529c448970f623caa8c931455474936368294a10da2049a8c92e215a1b6508a509f33426a508d65e8569bb1925348c94e2ca4d44793728260892ab8bb))))))
(br 171
(br 51
(br 98
(k 7 20 0x88afa564af95519a4bc2a4ae9612424c5450ea2629a9411cca88a10be05f4c49e89a90a166308af9552a59f0c929628a9491d1ba2d6aa83352f31e484b5a822cd4f0cda9663d2b0aa8e915a47d411414a450498a8a5644c5111294745548fa662be544a28afaaa9586492b4d58b13d0a515a1dc3f86914e2987b05309616c3f87b53c53c930c94c436cb314b5553b)
(k 8 17 0x8e85195a2441664f89e919146568910b091e24c59a764ac2b49d92b2842e2a68965e8e909e966484d91ba16612217a56a7615514a214b317c258731d2374a903e95a23e5e9550ad12647c35a7a17a0a662cad27c9880ca358f621423c4893e2aa4c8ad2ccc905496609d95a47c7526a19a329925384789d88f91e24c978e62cc35822456a7a2846e84653b29e538b3095a3223eaf8dd485c91b60711a4a313d13b0d64c88d0a723e2ccad0a72843f85286928d4b08f13123a5082649f2aa29c958a3464204b30a311e4499a26227a5688e9423746d90a0bd2b24448f11213e508dd0ee27653c6e8ad27a4987f2960cd3169d8388e64aca794e112598db5bcb5))
(br 43
(br 89
(k 6 15 0x64866875276a583693e4744643757111227d2107b11a3344887511d4444f88f11219290a7a06b09118a152358f623cc94bc2a647c3488f324554912e227a8e89b9714844f8e211f2a42a5372b4334db)
(br 83
(k 7 14 0x1554f4474a6a5e4641ad3112f3342d42185333636c3045a82d9212445285a99a5343a4ad12c4c45695119a09f5e49098a56c735dc1ac398cd1420b61825086912c319920cd15918a65c615311ac568e912c504db0c6c5816d8b4ec25e608e91924c49b)
(k 8 23 0xda2c942668850b65bcb523c3b87f19212c3d806d614b9aee0bc2585f284298771124f45a9820478228c91223585b0fe14c3716abb86294d12cbd08c8d61224484306b12c2d8359420cd0aa16c5e91e3d8772a42f4731d217a6e80f6bb93b4bc3f96f07302987325c1a53b4bc325211e40b6184488ba2d59f05f2760b85485d52c21417ca909417c9d8823a4ad09597a4f425e5493d0958c91375848ca5e15a9e97a2e8508548aa8a12b45d3042b4284c94843244291d0ea6686694a3a49b0690549551825bca587526c3253d15511ebb8488a917c5d0c6192264234449823166282d46087d15247aee0fa4299a1363349783049b0dc2986685d3147302f0a11dc2f87d05f18c478f215206e569d236c9f)))
(br 83
(br 77
(k 5 9 0x9eaaa4c474a761824657d0ad1d4464cd0c109f4c465)
(k 8 18 0x8f66c164cd04796aa988115327c334b31460b24b8430a60b554d8312b36c1ac6d8ee2c20c90844fa6209f57caaa561022524c46906927a4ac7d0771122b4388812961a46d87d27c2823594abb814a9e9413144f4cd1928e84883710a3342d82a46b25c4fa5e2582623a4dd8d212e52852966298298692324c4258970ec4c58b18b24c46465cb30ad1414f5bb16162c5b4ec2424bc648b24ec09c6d1665c424c9f0ad18c6d8a589799a0ac4b8d915a2cc3b0448c11641a4608da3247487495a4844ecb314506b4bc8e836ae6628920ea304569520d22b46485198240a9e3523a4a78cd0751416ec2624f51f60c314e91664f8988cd1d25553b1210e94c4948cd1a426abf8bfb660d29d8e954c0f26487513b0c91e4358e96346043a58d12415264aa21826683658d13518a4c49e992335a94bc1e4b081e5512c22cc88835a821753d16948460d5507710a668e947473))
(br 89
(k 3 3 0xd6142224cd)
(br 59
(k 8 22 0x13b0710732a49f091234358630ea1a425c4794f11a124328f60733a47f0479525098a3646e89b09f18a1120b636cc5822a9e17c245210cd1a47493e1aca10fa2aa3a49893d26c3a48109b2b42b47306d93e2147f15519a3a4124908e92de568991522ee6d92e608175212aa3343c8db0cd3a4930b88c55644d8a90ea13e4d48cafe0ad5c54b14b0d226c4dd3d4ac224548a13345042d9b65e8b78a918a2140a60cd3d2d618c9091e28209a47875102224cd0731ac2b423c5695227ab783992b334930ad142a584f85b10a1ac478fe36cb5)
(k 8 21 0xad15514a3141cc5654b2f41325e8c12aa314398e923eae85e8fa4f85c4bd2aa142304399921f4334c515a4785183591e26c9d8db1d20ba0a30ba3aa2211f485a92a253c9d98a1361a4cd06b14a26c53c13136c3715a3d8230371fc5285286d8d6318328528c62560f6bc8d6258b291e4ec1ec9b304a10568cd27627c508a3314248a510237428c448ad0ec931550d64f4498790ad3146699215a2946290a2823140a11acc90bba566289f1351925689d94f2ee3ca5e06b3254b0464a932456a7a0d60793252f27aa68b89462560d6508dd079142478958c962c53c9e92b13e6289493514f4f4a363c63cdb0a12563244f99a5e92e2961ccb5))))))
(br 187
(br 83
(br 183
(k 6 14 0xa584c48c8e92263988713118d44c770572be464a09530ee2da76276334959262b64eca596918a8888e849a760898da2d8c90925a4408a9604889422966c82d81b1b654cb3)
(k 8 18 0xad09e89a7609695895877284428959261514ec95a620a144c4ed3114b2f695813cc52622965aa22276498304370462628897308f44cb28931734ec1f67c5e45e49588ea42628e909da426688995a53414cc925c4c4c091361c1cc0e62b53b1a46c8125312724a5870b506e4685a93913d272c3a3a14224ca993b1826686c825b0e24cc90628d60f81ccc529a24c648608d21265692ea780d9532cc334518c504ed212222c860888a424889da8a076519350c91b43a48125c0a58969593d1ac898648c12264391915a1cc4f0cdab2144b51660730d621c4f99b53c5991361d2f0c50a099b25d2f14d2e29c89caaa0c9504a6a62306316c399314d5cc4fa8a14d1cc4993914117b5545a93909727232449922db89c84f12e12eb8b3609662d454ec12d2b0a08564bc36e628b524d5b11327a05b4ec488db126a08aa896514c3866915464b4836d455cc2aa3253b0dc4ed2f256cf84b92b54d1f))
(br 59
(k 8 22 0x760d20ec488430de3043d86e1fcb781fc9913d304908911d24b85b04baaa1826288512b01b8a29691a4970da0924898217a3e8d60d23f8c08b647423c7495a508908e90d636c3c8dd1b2334930958908e65fc9904799a508668965a88e8608b510a5090e04a0ada424e58728a4ac930a61ac3d86d09098a488870b667c2762d48f09112c2d8975bc12e6289e5483e9591b71b7564298733042f41a42f4629132d636ca98cd16cb2af61423146d922182b48d95bc5544388c866a7221cbd17b28a484a961c1cc226b796b39e67c14226a628b6c38531241c54d11f075285191265a83d8cd0fa224298731524b8498fe3a42d42a4791b23044f4c50c51f45b5131211a4444e92b49f09708d244428c28fa1131f49e8a29d24843a4912b4b28508452f44445e88527c24c731b211110a5088d1265a81b8613341a4568912a40dc5e8cd1261fc4dcad16a08c36d6f27644c2d4a923cbb)
(br 67
(k 8 19 0xc90a526428c28cb314a5e8a593729e23c448932d414a1325984893e28cbd0c924d1904ed6f464278972a41f42d48930423c1224f8bf8c92cc5494512e1665197a1924289d852846445310a95e4aa82a4bd13228cc115b26e4ec978a330e2d8934f411c5e83c89597a478959261c412ca30a7afe3d84b8d63641d4429920d65281223d91e15556c9f1463021fc3e8a31b613e248974ac07d4acbd2aa36c548411acc104c9924744d519099146aa88926e599422767484445316613e4293b1420472649314b28c2f42cc991821265285196f2a47d12b13b13d5ac8f29617a11e5093b4bc2f45a8a913ea78958851421554756517a4c46566c0a628c2f45b2224f92109e1b405b23d7b242548518bd95242836a7615228c4792613213e448a92cd8102b8d62aa3289f27614c368508532944988509905315c4297a1822f4a325cc5)
(br 89
(k 3 5 0x30e5d8358fe5bc214cd)
(br 75
(k 8 19 0x27a27a4c52b04d04d2a42569b97a24c428528a928c294a13145d89e89593d2a42444f976648b0827ca111323c37a560e20753d0c6942a798218a13e0d2444c129423cbd17607f1464d4959822f4898334c117a19a4fac24741c49baaa06b294c50a5244a11940ba5a43885e922334528b493228c909428c8096278591022f52b2e24e4498530c504b244a905727c39912222748489ba0f614c1fc73017a198696344c8fe8993d0bd142324388591e403c8bd165591264f53713d114899220ba0792846097a2454503b11116449a422ea314a309b976748238284bb1261ec14ca303711c7d2422944f01a49e94f23a4ad4507a5d464a425548a85503b1f4314912a4ad)
(k 7 16 0xbe8897323e4ece787307316f19a4ac7482798a2f82585f27c9305ed6f16a2949d8e62de4ec5f23c0330c1876dd95b0ad14a3e93e5cd8716a1ac17a479730a517c2793b2ec3708889316f2ec4711e0b8314958259923045351117a2389594a1210994bc3c95a091104a11753a44ed1d2ec2f4628e90791d25093e3f82593b01249111e284748fe2945489f2ec11c730b99763d86b09e47c57))))))
(br 155
(br 136
(k 7 13 0x4f44ad2f079185062a7a95862a72438e915f4845444ac872be97b8e062952438b52b61cc5d85995a8e82d5392aa29617a9c89e989554c517d4c4294e90df8663a46152f2b413eaa94217a6349595509ea5e624c117d4c49b0c51521e41e4b51d22851d6cc32697857d45474565552e29d8ac8aa9212b4ba8c50bb1527484fa9661d8b)
(br 143
(k 6 13 0x62b66b9a5ea28b6b162726684da7a55460caa973564a58555850ad63c27d710b512e64866a82a68ae8db89e173634971ad5c4a58af8cd5553b)
(br 94
(k 7 15 0x4640c52b45156156456519262a08998a1141565830629392c2335415d42da465592629a8a2a962b29d8a684ad9d5053d04acc6ab24c442a8260c4ad3d296d68a78628a7ac246498b1a31a5ec3ea7208f6752b08f2e62ec95b8e0c94f49c8ce95a4649894526c1735ed390a898ac68c10c919d2b5612324c473185131574a293d4ed2f)
(k 8 17 0x5298a2325b43fb5215ac6843a560f2464a58cd2c25d85d9d20f66cc5d91e065142474b50fa29e25c958871324d4194a531453cbb18b3a417c4b95128262cad24c11e2b4a10910ada826295208e9324988f2965a87490a3b8508509922cc2f224d2f0ee214c58b32b4a593d26c10e3f83f91e26c498a909115d1fc1a4bb5042823f83e1661fc6089e18d504b98b4af262c50490af62aaa5b9e15217624c66a822145046925c4849e95932415f514bd98514ad4864b6e28a262ae8c56352f0c692e36e278568669452ec2ccc56b425c1d44f50424c2ec911363f819a6294f12ec6874aaa348f61920cd5058d5bc2844b8238972b42849b1762c25748f0bb2cc3e827aaa152314e94753b))))
(br 195
(br 67
(k 8 14 0xc944c9994d27215544ccb8bf93956d312e64f427a555291134d48e95d2b227a44d5b13d2624cd4d04db8ea0ade05e941165332968c82f42cd7d0661d4731312522d45e8921661ba249734e499899827cbd4a4ac8ca13363c948db12908a3755f2044846e9a72be132948628e94cc9c89b4754f02f54f0b34c49aa7252c29c2f4c51655842d4712f20ca508538a10712cc2f4c54c42f45085e8b31ed193242f45acb32be4f824490a9e3a4b089b4752f)
(br 75
(k 8 20 0xc51225cc548890752b429e628ad32415a5293126a0e2374228cd2eca68a72422a45ccaf8c094553cc91350a5226629312423259d0b994553d8f04d99a2a56528453c29e5d9423b8568c90a3314850614a5897aba334548db1414854f26a03b14aa793623c19297a265087330453460cc925e152af84d955284152c593e18a27ca309f2e252857c4b18a09f3158b1360926495a8f83151f0ad2965c5132e65ac18a8994b4bcb783152156c5da2219d252a78ada3e0a2b0a31eba9655b4614b698a3742b51918f23e9e88a4c49a846457d8b11e5684da623742ecb091918d4c46d942a68a783e9522144c89f0c12b4314989420aa1d519324bd)
(k 7 16 0x6c80ad5b44cc58988ad02b44b06d8963354111ac58b88c926289a3e28a4d4124be8ee1d244aca2c24c4325132855f02599a2966493625eb98316d891352d6f097839926365b333e1d450aa618a2144c49095528a5348e8b2a824a4a10c110a4749c99a00e08124c4da5eb98979b22a6b7854c5093d2e25bd731d54f)))
(br 83
(br 211
(k 7 16 0x44c21c8998356c4449b11365cbf85cc73025942445131364b8e787347c4443048884390a07cc589b0a8a564bc932caaf84da3e5fd9f12b09ca5e62c7302d49aa562aa568c2992af91944c3168fafe3388c8b29363668f898b3ea9825eb494525c18a10250a820a119c608e94bd650b51dc14a44d652564e4850629262ba1923046d242509396046ca9e26a5945cca0a561135946da622ca9c8afa223656f)
(k 8 18 0x2846d83b8348e637616aa591319ca988c8aa965504a9b3e2424ba760d26c89594b2262224c49c95d2422623569587715c4ac93085242a7821d2b5cc5cd3b50424c15d3b2caa982453b2563243e89b2822947485199a2265685553b10e5a91a15d314aa9212722627486299a12b0dc9c96a04f314a91112b40ee1269598a534908aa95a338568e925c5544ecad3246957c4f46481554f31436d2b1668e82849110a2a6bd8a998509e98a464505855ec52db119f5d42445694a19a1b46db1a9d898ad2296888af93b26217b4ed3d22627a888db2d42a6a59133656f098a5628428a60992474749190c91d25685185084c8e64443251325c21c57c9713c52dcf314454668a32d44ecb30e910a2045487313923a9d85196a4446c86295a15a898a78a998a29e9893d09944cc919d2f))
(k 8 19 0x2149e91926215a2263241b4a911a398853142a4888852442b44891236251487089952234a988529e518dd01dca9314a11451224d85193b33413227a8888f27624c4747315a6289b2940ea264ad0ad4842b4911d21426684894a374bb06294a0d233453ca510e4ec4d94223e21c4d88111e5184695a155314294ad2de88815c9b1222be3a46295a18a47ca306b0ee508fa18a14223ca32a4c10c131e2762b49e82294a6ec9c8a2b1e248c788711315ac68fe1822b44792211e36819d530a788a4f4988c523e23d4108f1a429e26d412ca1782289b0d623c3a8914bca30a315a2ec4bcb49751b6c686d1312725b545131272b8a9a152226508628fa18a98919324bd))))))))
(br 136
(br 99
(k 8 20 0x12f0c50a523e28ab992d26e9e88704704123a174c51932ba8f817f47d4531ab09292a25e48e8294ae89e1743a94108f2d462a7a569394bc4752708f8c34f49b91d2d655c9c92d0ad49d550791454bc1368f9270a530a1125a89e24eaa95a11213d224b52aa2085990e315490b513d4bd314ec47c5a88f8b52aa23e0f25ad5522aac812d1f2d65188fa425686b05a8e29889e91516a2949085a8a53022b4890bd14a2485aa6216a2a47123c1ac4995707e1122985d08719c10ece91e0de1391c4359520ea4491d28c4e40e249aca5385182e91d0ca4393214128cbd0564a092f6044988f05e4396a2b411206c8714904f504a30c2a824dc2252d4845052f29430a97824ea09392a2164a4ab254897a3a146968d262a5615a1122aa1542f8892b48a9654ac3d847889122514c311629ce9)
(br 148
(k 8 16 0xda2ce27a9d9712f49c9610a54ac17a4ac575552942f452d372da49c98a2a0a297a988ca2564294204296f4f4599122948a9552a46c82b625ea3adaa29372562564f4a5052a7a1557913705e49f2943283291f2cd5d18d137295850792a467c81059b1615cafa8aaa8a3937454ad01e4991122440c22455519414a618aa2aa47d4505921426c398b3454554812b4369311c406552c97a7a296aa96d054aaa116488890abafa0aaaa8ca6144f57517b2ae10a329215b42aa2b9472965084289727252cba8a51242d6ab93b18621c9091e9592d14b13755498a4e26228eb6856d7327652c5683997eaa864d4b2fa47c9797b2769e85bd3d15f5552b13b2aa52d2d44cc5)
(br 155
(br 149
(k 8 15 0x14255414255d2f2424782a8a522a568710a510a4484549e91e5541796a0b525a5085288a9424848f1242723583190e5ec93831a426286291d1867482f47d13627a5488517514a448b50568630ba25d3d11508516a2953d4bc35856a424783e85695226c3588f1c41fc478aaad622a9788aada5084b95716b27c27c4b85617e1f83327609eb663585d10e1f48f09710e62c4488f18c11e9083f97e52cbb986628908bf0352a4e915c2da3489f23a4bc4b8e90710632b4c30ad2144bc2b425cbf27c27cb691217417e42af611e3563196a628ab8b52da5e85256d1495544bc4b94b4f4c114b45465)
(k 8 18 0x2c206292e18ac9862a963425483053d2ed630c989715262a3a4c53b16127c5444f4b505094b18a9d8b317b59d4513b56cb69152b407ebd92d51c5148a92d4e415a3d89116a23c23c9b176296c583db0611eb980dd3b31e5cc3caae2da5556b0872d655ca5ac618a276568a11767488e8c54841675553b34e4c4bb96b242ada4e2422765543c97309f2ee4753d64c2c28e94b4bcd38d6b1607949c8f08f03149751498921326978b6a9639ebd98b0d6b182b4792624bd5b09ca8a4f4a695555d1f))
(br 162
(k 8 22 0x23a1e40f64baee59c63ccb8af9710c34e4a32ae0ad2041cd3d1311954713d186594a0b060f29da962b24781e54b0d6ada3e23e17f28e5c4aca3e2fd4b11e296a095b4849680d7ace4b43ea7a28462ac62cecb829d1f4749c86285995a2f68ea9255d3b16909747cb9b562765d96d1635ac4e415a9087116655d1f09b51c5d8c3ac6a585d9392f651cb1a629783d95b32e4849696f1762e22fe594b893d25a2ed5f52c2b48f96f1865c53b07b1765bdc716312f4ec5c52112f4b4205310c316b4bc4bd3b14b5946559c56da704085bd6730d3105cd1f4f5892822ec64cd5a5e2c29093b51d13)
(k 8 21 0x4f422a9387127a31e28213b5ed3d5dc4d90e13d1521322d90e364a712e1774f49d8c52622e8968792e6555574ac1422da9ea565acb193b51c524aa94759c2ba2f69ea565442e69598d16a58ca696927a4ed472ce61c136a38285551475452b25a93a2618612d49cc53a40b1a5e4ad3d29a4b4146338931328f96a27c2aa52cb52825349092d1554ec2565a93b12e8f8a494b10a25c9685aa7610aa089da3e1ec97a2650831647c97a962de4542854b1c44282b92f26452cbb2d448a6223e52c4bc958a54f442897a2a25eb68b4a9a1852d5212b46c8619d22620874bd3b24217328e5f4a0a7a8f897a5a23eaa949157146564b992d01ac5195d2aa488bd55c4d8c308521c5d84d92e9e9491492424bda71152422e6aba8e0c625c674a75052b04c95a15a5285d9422a4554d909ea5e4b4908bba564c4b5131256484618bb1c51323d61)))))
(br 116
(br 147
(k 8 13 0xa48c513b4cc3146d2d64ac4891905ac8f31430cad09d95a4b45297613e5084794f0bb4b4a905d95a14a628ca0d21529698209b4b42b49690a1829d86099a25a4c8a494a2924ac51955112146568a72844ec50895986334224c114a54902a9827c5ccbb1861243045711e508618ac976276204499224cc909572b45445693118230c1ec9f3142ed2d015c8930c5d8ab95a2ae4ecc50bb23c15c47a66484a94dc1022824c4c50c53048a8d20a33052d12612b12b16cc52aa18a358438f645424d6b2a4c7)
(k 8 17 0xa90638691865689b0ca958a71614bc0c34d4a48a92aa9b9421525283489113222c4bd3b09ba5630c11e959221cca90c715a4dd330518e25f84894a2c25398a0bf2669b8731374bccd1370d698228252d2b5145140bf1a537102608932944782b52f0734dcc31371472b49897612d4dc479354cc2b49593731c2941d52b0e623c9784ac4b306294c794925aa29652a434a23ca51024d4cd48454c5554705da665bc8f04d8a754d4f17325a5952f095a925954514b1cc5249998e12b51c428a726a294978934c51504ccb09023a92b17e23c9b8c70fa14714e9d86392b55c1d5370c7aaab9890a5e1428a95a09d8e69b88f29519))
(br 96
(br 151
(br 98
(k 7 21 0x525472c64e4244569212764cc504a493723c4a5752ca4d44dc47a5a0654ad7d056494a422449993b1954508f09b94a9593b14512c58c5f097244490ad15ca99421429384cc4888f15a15239a5242850858d73514a493b44c0e68992d17328a256ab86cd5d4ec4ed391794b529139524690b1a5614758d4b22608b59c9589718e9d9a713b54c28e4593b2729484f53b4dc4cc9d9131ed1f)
(br 152
(k 8 16 0x94853a8a23429cb517a23e51829c673362344d8b51464782ed5d11514b514a48ca0571944a4349120cac28504672525152b02526c13e528b566c8f015d5d4a4a39492fc47c9d83b4dca104b87619c31c1025a89f055294508a319c18e5288f22a1dabe129102af97e2764e44a53d29a2c2be8aea9631db713b04d02a90a9e8ce23e18e9593b10ac28409292fd4114b102256639415242525f9154dc710d90970810ca3242c94e8f84d8bd5f45f8a109593b28231d1f23c54c2088f49c2945da6e44c7d)
(br 86
(k 8 20 0x1a4a08a39792962f4ab858ca593644c19c4b95920c20d2b47c99a8a242be82ed4526e4ad751411929c8ba8574a45a84d96b17651c9c95307152ca785aaf21429588fa6e8a813b575212d65cca989ba9656c4f15328c51457d1f4ac5f927226a484789b8a491eac8a917e292c28b495f0a95cc9b95b47c524ad88e32e4dca3a9616947c7d050a9223c94af2a6893a6a0b385f26c2d2b192926e9d8a2a563245aa3e12b47c4703d8b22f4408a923c9a860c64a3e28a4d56916abc89d8bb2f25f52717e9e85e8850c0a264848f1793640ce4784784b8caa2894aae2529389495715c455372844dc99949226b38b994b0a59135149b11356c958ad92b1d4514651391428a8b547d6d)
(k 8 19 0x45431a5656318529655ca684d24256ca2b6a2fe8f8ae4ac125cd0575b447c1043a93e594214b50cd2769b85d51528a4852b0752248f13713e2c6a28a2a8e25a5d851521324a9890a9e28a958ae9454544ac5d8c92da4b48aa52328a2850a420755e4514a112126e4788f8b531d2b0ae95726a959332a6a3814243a8e5151308f09729e4dd452a65d85aa7213b07154ca591293a921121129588f97d4e4419131764dc7d096949276a28a284daa619b26c890478c722464cb1aa6186a29414ac12b13cc707d5dc9b8c94ed1f04daf29389993b0a528a3e93708954c5ec93a5ab38102a28fa5f84e5454a53d))))
(br 176
(br 137
(k 8 16 0x9d8a713b13b19c8f13b17e39833a8a36428c2d5450810cd23c7505a91e47c9890a27a4c45a8ca4485188914a455290490ca242574a5032aaa534a088a9412423a93b09f14711ca51124784790a0f617a13e4284d86b23e4b49094a2248f115252248a7a761d5750852d42ce32897133262a383fa8211e48587514a105a433a760814ed4147c8a8b3a6613d28a9daaa266508aaa56034a8e1dc538b616a1ccc913b266a689e89da9a9091e0aa22a52c999521945288f90222a2842d97a0e6649214a4ad)
(br 143
(k 8 18 0xbd12929c284329292aa5249e8891ac2145498a0f65d4628b50ce568a98a114b15d1591a49ca525249e8a99930be30d2b1292847114b28a178a99292f656c5b098b165546199f30ea68a395358c31c54d4d4cca30a519351404f2954752c4ccc714b61c18e9dad24b4294568a15341ed370c50a54ec95a522762a45191e908b18850e22943293709b15308f4ec652822142824796329619c9d88315c4ad1528429529153053912a395514a27c7301b851cb391e3393712e9d85dc8f27695890896628a38479463243a8591322f44f8a92924099a0bd23c4482394626cdb)
(k 7 23 0x1652622ba14a314295891571b2469850a55d42eeae9471121985690a11ab68c095754c1b246a7a0a12945e9869494513114223d6501a56516525d5728e634c09752ee5bc9c861a6e5140d2abaaa2bab99534ec0ad575571522045e8d906925223cdd96b2ee5b4afa424fa5617a364ab8a508f2ae4cd3b5042f4102574a28c70cd4a45cd4929695963262a39391494dca0a2a02845a8bb2352b1025153b2de59c4ed4f2964dca99332529694d)))
(br 166
(k 8 19 0x284c593b28e4e429e5195a11e484bb2b6a494b0195490651692ae9b99a28ca10a12fc4087325253c3e8c75544dc23c14a3ea765e4569672b61acbd29618e6c9294f40a14cc650bb52c4cca588f10e59c519364844cd3d0412fc4dca591298a4e02249f54c9ba922caa58ab8a306b14e11251a964ed3113148428c26d5311e6d4458b395752c9b9294f428c4d85192952c1742a4a34f454cad8b60aa8ba9ea76568a987d0e628a4d9b68f80bb30c9b12722449cad1474a48f051d3525252d6f25a4ec6523e28ebc847c5725a1490d2b792d2f647c8f2761f55509491f2b4730aa88f276569020ad4a53d13d25223e4ec3eb0a4d45aa6231e47c5396714b28e9893b51513)
(k 8 22 0x12927a8f96514551c47cc725a4c447cdb29253c47d3b13b5bca99370638cd47d3326a1550944c4a4aa62d49b9290a315a2cea493127a63a4e0685272c64c4af9554f449cbf4ec9084f45dcc5081554285351bb2f2988314aaaf2325734a422c51851a525641dcc30d2638628afa764a5214ac6c45d5553224b49d9355142aa18a98824af20d293a5218a4c4a7ade5254b1752424f44acaaa4e4c4c184f53b2621ac49caaa9661a6e11e514db12916951c9683598a26ea48629290a592d3353129295856a7a19a49d3b1b6a98968968c94c49e8bf2424dd41054d3525653d2726e19a28d5508f252628555292829889aa7a4b44dd211291492429398e18e9da6633628c14714a669363145684d94625a958b38cd52d5312b1925e4b1a8a13d32ea396311e4cc95a422964f42b5450d63342b4a10674c42845694a2625544f5bb315290a38ee6d8a0a6e8faae2568a913))))
(br 151
(br 86
(br 176
(br 95
(k 6 10 0xca102152508d24544f434a521663983998a0bb4ec3985d8730dc619870c525d370550925144983f8810812cc4489f12e5088a97a214a5)
(k 8 21 0x1cc9716623ca3816cb514b514176ac8612ae2a53705dab23283998a2ae49853a262089993b23e0bb1151042447b59cad8ad84b29c4ba26226958a2a96464670b509b8c714e11c2c89311e5d44133a3983390a0734845f0c72264d91518a1425284a1860c24546714a26c294912ee59c4286292e10253833862a5229c2f89b12e5484ad1f266524c728c26c5085085095209a2f4c91d44844918a1942f455015ca111e234a9112125451b2112102508c91b2192315450ca348a892b04b4ec23cbb2d41cc2ec508ae1a455c6717c284238ab91e0812a5370812245388a98e6181cc5d96a31c5e9222e84983b1ad1cc8988314a65cc38a3089966a383d97614206751c810e66189b02a9362d46287318628c3708305ed3b2cc3d89b10a07b26ca94dc571371262ec2baee23e314a28812ce538948b1855152214c3a6e124970c08810f626c731411d48a82683ab023488aad64a46184ec8912e528c531c4f))
(br 99
(k 7 15 0xb623225ca28a54ec2ccd95044c847d4126c4dc5153b0995245a8d954447c2049b929292a0852847da7252a0935184bc9190b51c4504c51e43249d8711b22e8515411024548c8a09125188f8d923216a998a28b514a9d8c54840ec27a14e628f21353b1371334851f07936447ca306926c91)
(br 148
(k 7 15 0x71089ace10a598aba3ea08650a32440d26051512726e2f48f95726c4894207b282598b69764eca592b09b324a6a8a102244a50850a528a9e94b22abc8b69852f232414648854942192c294b64428ea08e226e2f6a0a560732a450441604c51370c0942364ab895a6eb68a522aa882855729628a9d8d916d47d21)
(k 8 17 0xa5122184590fa4541ecc523e23207b30c648990c31e4348a52849e89a93d2324891e0a3b02a482d51917a214be95b13b534c2aa214949d3525615f285150c0a9a8f860452a321949a8b510a244af92b4f4810bd1574ac4ac47461aae256a88a89574ecb18a4b225084d4a152c2a48c88e93b1e4a58aeaa2488ae91d47c534a8a2a18d0418b34ec3298a1b53152b34a4642c69daeaae8ac96a08f12e26d2b12658c8fada4d5211192424acaba829b88f85ad13504635491635e428e50a5626e8a83656d644388349a147444d5105b51f52c59947025c614631523252b2845996715947d37167505210a0a76292898479374ac0ca95a4212b4856b09713751cb193929e4ac1da96628245514f545))))
(br 76
(br 99
(k 7 17 0x24420c9c9122a44f4bd07b1614ec389491394ac0f2489472924dd1f08eac2308b0b42252c092713b26e53cb585a8a54ad2111d252524b487b0934dc5eaa216658c93aa6628a9858d2b12b47c5eabe15b54cb30b52d24853b13b4dd3103992b2d45e85984796a329151462a452a321460ca648751122949b)
(br 148
(k 7 17 0x5d4669420b099a29e5d92d284548d9122474a527a2761462ae0d6488a3574c2ac2152c08335612842564897a2964dd510539226449c93d4b42561ccc948457414eae9929882c8a130a2a48f848ae64c44ad215b45749d9812a22765b5213222a61669db0a0f699848a7a8e98a1512f46c8b08bd0a14ac8e865272269852da2a515)
(br 155
(k 7 17 0x1425cc2ec4c44d8a39313355331a55c52cb546417a4d8b547c30aa5849aea6484c54b272324b995731a58d6b0c916a8e8c985d93152cabab623a58cc50b6ac62ec2252d4842d49684b5192ec2325aa3a14247c3291d262214c90a50b522c5484ba3e2f45998a9d8ae84991e1a44285d81244b98a908b50b526a8c8c9284544c897a2a23e8a8a2a4f52b)
(k 8 19 0x528649210ca21ca688904199a5096a17a2945a88ca42232a48334b52844645559421c2846d1511649c8a94541453d0bb1192e628420c5710e5a8a70b52cc6c8e20764ac5089593328e5252113b2565a89594e10e5989f17a628a581ccb50ea214590892942688c84896a32852a7a1c42d44f8851765089715f05aa2621c615152425093d0bf224968339152f4cd14e2a46c8428710650e24b49e96a05aa5a2c9390e24f5753248103b25612e5283886681b51914a9d96a05aa4e6686514a508508a5256b191e01d91e5d8a31f42f41648113e28c28ca52242940a11acbb13113123ccd49c9b07d1190812d48f2a453805ea321f43f53c539024ec4d9662762cc9398a14715117a2ed2718a28e9e91e0ae22a24e8c8cd276478c511955d3123e11e4b81acc529c14b23e29d472943d89b11e2ec2b93b16355cb31cd53))))
(br 71
(br 98
(k 7 13 0x2cc122b995215b47c9394922c56d13033441584ce8852720a7584528a612244a761162b650850a7644c488ca17344c4e4899272c69d9535ac44c6488991d5ec1043293756c2988991222c6b0418a35ec122bd98606e3022149c9863591313717ab182a5630ac44d731812a248593052a762beb18c30a94dc8b19712951cd396128a4dcda86313b1f44b9135052b)
(br 140
(k 8 17 0x1892845a8a70b52624882294d2945984acb527229c5982d4a129451cbb03396a1b44f8a10ea294ae8612244bac20b5294c716125616a1732d65a98711d4cc51cbb18eb0b3a2cca995225613623a9db6e16a3f8971392eaab85eb0e9b85854114a4c416a38952256908598c22ec30c4cd1530a474ba95308b2764ac5d96a0792d45dada14a1764ac8e96a3289ba6a22a14d2568a97a224ba91d5f4a13342a63a8194b52443e85aaea2ca5089c8b54d42d4c70712a4c9)
(br 152
(k 6 14 0x58444c8327a22454d49058d5316322455d294ac58c8314516a48844a722566385a9761421c45a992af8c29630a5574ab8c2a525942851526a1424ad451151f44acc7292a088a8b194a2d537)
(k 8 20 0xa38972ae21c1fd3724247c448a384f8a388faae4082d126668618471769b84ad1523a214872d425c439360872d4a709f0248b53352b1365284dd151294ac4b8bb0bb08751d132f426e4aca50672565a8a089f2f42c28f92d4e42ec4392708b0f61512d52b16112e49cbb33412e5d8a526c47c4397a25616a8ea6e2c21765aa8a50a921762f4518870c24889089f0674ac1e9450b50b519d2444d9455845d9422922cc66810e8a889284bd1641125a8e25485a85a9426c8a08fa25202d8935849499a49c428bb20412227c892a43c82245f2761d42c93516a295912a20fa6c8b18c391f5849b9292562ed410334a3927204a68851b214489194224134b51222ec6c8e29e84289397a17aa8941025c850ca4acbb10e5089e94e071214509522d4c9))))
(k 7 16 0x368b692b1334749c98a4f498829658cb5a8a44c514b192101f52d2b1290f6a998a142214b51945483485145497e4b48f95314e2cc890fa1475844285f89710a9589594708302594e95887186b096a14e296a388751421c598a71d4a11154a44890214b04b90649c22aa992d29a4d45057528a52547204262a38834a4a113e18a4897a05494912cad854a6625644824d2b1412a44492725a3588b314c7))))
(br 156
(br 86
(k 7 18 0x5645e89585e871584a48754f4c083309e23e374112acada18a189495c413d4ac79544554a5a82282554b79530b24a44cc95a7a4084dc811592aa465412a2308102428c09491595049ea3e4d4791264ec410a088122a15752c9d98127a8f8f2b386389b0a4aa64655b1272f416c56c7b47c47c408bd26a4654b0911a111f225412920714a49395327a52ca914120410244a6a9594624e4cc15c30a5622a49c81069264bf)
(k 8 22 0x29d2911e31c18aa98a99020a94648f1311b6b192949c2d4204a924e5ac1029394511f4a463ab62ee6da8e1ba1229388f93d0910bf19cdd08920449d192525484a527335330c30e20bd314549270a93348f17e17a408939352d424e6292927a464c74ac0350aa225292a62144f53718e9594d28e4ccb285f8bb4d44ac752620714ac5f8b329a51c999372d433423c23d3b2d4262a6aaa2149485a9ba1129a82a6a893d5cc4893126e554c549c4ec629610b354d1d1332568a85a8bd0bd16aa59291ba252628989813342324c43e99a29c628b318e9d894a5608f314db47c99))
(k 8 15 0x5152126654c9a8a5a3251c2d60c75ad670a928c470bf146146638fa1464784dd710518862154114123c4f551104102086a088e26e3e88f2a2308524a30a34649b89497e508294c716a4d45089ea5290a4e12753c949611534649ba2a16a27a27a52c10d412e23d8f21531ec9e96306387e9998b28c2fea58949465842053d2ee146a09bb33625813e64959159284564c71e431ca326c4ec5048c8ea1945854b1451365289d96a90a3e09393323c38893aa2b78a59330814f56113d0b54eca2a4214f6342c25096951cc291f27a28e1cc9a9773244cd554a513)))))))
(br 116
(br 106
(br 99
(k 6 14 0x488ad835a564787f1521225385aca91124ac9316b12c12c9909912d23c548ad9262d8b10bd8911625944ca5624c5395e06122a24d331520d29b9271623d86289198b29c2d88f18624c8b)
(k 8 20 0x11e2943488918a244498b125a081048a9a4acaf1842b4ba95d15d4d48eaf208304d25613c61136408a715b2bc25e578bb1261d44789b17b29d794b4c695109314eb2856828ea695a29c611162f2ad8538ea544335651651646948409b1764095711a2bc5383a8a7264b28bc9652e52122a2c4770b90a24845d82bc1a724d5b1355e46688f1845ca421263a8ad94a2248a9021025387716231829224c4492d4ac589163682a25788916d232a28850af2444757b5cc9990f04749314e2bc8c8a88ee9aaae25623aabaa60d092356d2b4b4c081262bc5443a9361dab60c32b44d26e29c604b90a70af2f24cc96936ab8a392d1260e628ebcaae25a239231dd2104995a2bc438911861c424c8a8af2e428e479231dc49c9a95d1352e48aaa20932e4618ea29a15a2ed2325e076968909352ba95896a4e0728e8a283baf68a93623a5882348b0af0ee2149b06b52ca7524a9))
(br 102
(br 144
(k 7 15 0x12f30e08e26a534812c2a385713e17246d5714725c27a8e97102a8772b446d3d4d4928a54dc26a47496a6e26e408d614a4f48b092a6613d204aaab609f4dd0f0c108124d2709f23c8302a5554dc9798522251c9684fa4a152172a388b5941865290295856d471471352045049f46c2568d94d25a4952f06188d95727c97a6a2aea084ed352e2634a89495744d491aaa4b427d1d11d194225254dc1845493b0ca5949291d222114154992e4bf)
(br 149
(k 8 19 0x6d2b4618870c12042e2a994f03b05195a2d91ea492549c3b8bf9252b6b387f12e13549d5708f4bc31e55c49ca30ee5ed492fe25cad92f2ee8d84bd5708a1942048502de2d8da4787912e5281a44ec8355c4944905b1b4bf036aae628408aba36608418fe2e214b2fc2f88f56c3f9469b83b89d898a9e4445291e11e28cc30ca14a4d88d0428a523cc51270a54dc9a897902508a998208d08124e508b714125e4c84d8ea4cd350b893226c264a12668e893923444b922ca38b0853d4946c16e51c8f15b46c1baf62a628e54c454a7aca2d95505b8b64451d147504b911108711b11ead843972222dda6a29e4545bd274746d15716523abd8e222292855c4751125a3583595713ead8928ee51c54c8f4dc29e8d88e8ada36236205110a115c6b0a154c30414a88a364d89c95322249c6291e51846d1d28223a6092d15912d444a0b3a33a5dd3713756c4dc3b8af14c5542052d24a4749b0a091e475274cca9)
(k 8 19 0x469410990992fc53d1d2224781c49891e528750a685f91e8a9410ea408444bf2821d4b913324ea98528a397e236878d611e2aa454811612a6ad83b8e229e2fd1b0a549453c409724d85055518d475371470731535ec314234b923c98a9e46c49c6b26e093a9e4d94629eab84d92d13748c338970518bb4dc4ec6d14f54d272ae2b613756c57965634cf8972f655d1b27c46c0ada3644537246b69a12720aba369b91524a4ecbf94f61c9f1492e44945252f0a948d6711b26627c4f0a118cbf02f228d3b3064b4a995a4f45f96b4dc3989695356c4d90626e23aa789f1dc08f09b2e4a953c9e8519575cc28c5f0d61dc4f48322d35)))
(br 98
(br 109
(k 6 12 0x918ae81dc43a765151d0854d496a9e08d0b14549aa8e18e969770c732e8ea5624631ca3863a4aad89191559c26c17231cc696d53d2328a4b557)
(br 99
(br 149
(k 7 20 0x309150b612d12d1a43b825922146889624d48e89a91a1224c90624c2648897202d93217487093474a90a79524e43487f09920c5311113e1fc4c92f29e24c5488e0368d2418a90f22643787f12256802690e684a92644dc8d16c3a8832220f249c368d210e4f89312208d16ca3099126444b913d22c8f08e9520fa23a3494623c28c3a92610e888a783491e174ad0931225c8d611a0ba594a0893a6a15a8889a89a09a9782352f4743c90653caf)
(k 8 23 0xea2444f8a911a04d16c24cb915a27c459322824d4a3049d1b23c2b41cc1348f116b785892228c2647d15d26a968c116f2e444456d872a53b047a223584b4b123a25a57423d452b4690ac9464d40d20d2b798b4ecad888a36568b917c2225486b11a304519260c5a76478478a293523a54a361fc4182a53b2364984c9163ba6e2bc24c9a862d4f1dc969111671114f49691d13709ea6e56b4a15a4749eaba13d11a9ba6a26e1269e91922c66412d6eca3a6e26e9e9191272ae1787665cbf97363c388b9a9e58d3b0b3851d3726a0bc8316763cb194f4ec1b137041876116c09972aa53d3b0ac5042b4ae89ba7a4b53b15d4744557b1730b122d4f09b9734ed3512c2e24d53756c2b649897a5a1dc889271ac0d62c4710995cc9a8ae91d1274d49d8694dc162bc93554c49d1146ca7))
(br 84
(k 8 17 0x9184895a4741dc7514f49c968a2896a6e46cb888f091a6e11ead9593620faa09328c84c9514944dc488c117e5282fc1d45f95a1dd3725a26d1104993259455c8515e2469d893a2298856d1b10e11b55cbb8a506544419497ace09ea397e24e3582954f54c21c46d4f2ce1d4a98ee0ad56c29ea28514b12fcb08a7aa659c730b385e1d94e1262465142b53325e4c92714e4448f0a8aae2a246d452ba0ca2fd1d31a17e5457928e2229992d4dd4912709a97e36e2baab8d623c939554dc13723c2b9572669a9535bc23c23d5b5845251505f51d23d2509baba26e56c388ca2825689ba3aa284dca28b114a5440ed3522abe8a89372ae24d5d17d1c449c88899a6e1983e91d1d4244a8a4a8d84cc8f2220ae132478bf0ee132459334dc22227d371d4445254b52b03e849aba9a89395726e4941dc5288f524505611228e84d8a3a562da4dc6d444b9)
(k 8 18 0x8f05688949c2142da7a4b48e844a224653711d514ad89388f26c0891329b98723c978c115e55c2b64991113653a3611b07b2142d91125a9b97e09123c4dcbf04998223c4c94e4b52311126225e14a618932e41224444ed272949688523c24e53c8f28c30c9392f15c1365c98222227228c5c8ae588aa80a45b0c117e1f55d15a30c1584587f1261d8474dc05720d3712453c1c52f0874dcbba360854dc4d49b85d10e618b784486d1112452729406928d272b421d2f23c9f09304dcbf55c9f11e13e3384dcbf21c6328e9581624597f4ac4cd4914e1352365b4ae92527c13e9587f27229c27a7a4cd3728e43c77))))
(br 86
(br 138
(k 7 15 0x27626c2462a69a91d236a4a9e4bc8c9521310ec0a348c3b0964cc49c7b09923a8da9e1ac12ca3906638478b928a04093e2c52716e2d8970579061912bca993d0418d2a486f0d62d83e85187711e2d8af53c29e2d9726384eca786b16d2f28e95829ea4a661529591b12d4bcbf)
(br 150
(k 8 14 0x8895215215522290ab653c752ba2322a8a090a2b2584428408b109f55488a6e1524789ba42958444a0a424f44848e93254c48440a922c54511113e386186b5a5650455c4092726ea98488a122247851c9baa6514aa923485350ac8af23aaa8645272ae9a89584cd2b5545bcaaab60888d64ec8313326a95ad615549c99823d354ad7509a92e21e398304a4ade1eca9a4e2a4754dc4dc5bc8321e4bd450ae9374ac7708ea5649c2043a91d2ba49c8f53c4bc1d4a289ba6a9d97b29cc7)
(k 8 15 0x21e41a6e23ce08a713516226a30839982ac8a78a711b56c9bb4e1060d25f9460762fc0ed3d484072bc94502f247a6a5555b2344c824d3726a49c8c89bb422c2bc84da563a95209594a28c3493e264152d084d48529c9e88311e3a8b11b41843aa661352f24bc2929393317256cab8ea958b4a8a28abf90f0a98ea4d42461429a8a30ec2de398a727a2aa761355bd111590695bcad93b555370a493523c538ba942a798e0ea26e6049e92331c9090f10f27c77)))
(k 8 18 0x13c8d84291104710e25c9b29a2345146b09b54c445371112325f44684444d2a2224a796e11a4291e5482225f952060892194bf0be24e2a49b12129d1b0bf0a921e53c939372a617c418a709ea6a03b4dd213049f1cc61c4289716e4444998d23c4d453c9b8932a48b47411ea4846926214595110b394e4588896502a4c1594889370da15226e888ea152bc8369422c51d0bd8a9474a89314d42668e845aca9093d4acb91020793222354914712e49c5148f0bd88b2349e86d23a444b909724e50a561626948305194511a4bd3b10a2222148daba2ca52488a6a5f89287129225641854a4e10e4793e29d15)))))
(br 98
(k 1 0 0x0)
(br 92
(k 1 0 0x0)
(br 112
(br 109
(k 4 14 0x51d1d23d250ea2bc408853345089108f23458899)
(br 110
(k 6 16 0x9d8a382bc66a728d9664dc2cd331494b42cd6711b43c8894b0cd0b316ea4a3e11b292599021661112dccd16a45929)
(br 106
(k 8 20 0x588a595a06d1325e44889325e4a4ad1622153501dd5d19a2aa56a4a44849889089335492a45f89a91112f1492ae4d488a8e1328ea4a23a2247514508895216a36a4a958468b116a222494528893341fc54aaa26a5f95a03299a19a4752f0992fd25584b303684bd472522928895d4941fc448a511a4acad0f25982cd4918c2b4811c426a474aa96111134a5552508f14a5a8792cc5249a9612047d07d097899a8e26a3ba9210e334528630cd2cc54a2225625ea3866a225f85f83890e49a4a45851d3514726aa49452824cd19)
(br 102
(br 89
(br 141
(k 7 12 0x504465210b75242d52b14d5b42845b88959414a97aba0b71362b4a9a5ea385dd3d2da5242925085491e55c90aca0a54f55d444112479391872b43d81eca111e978509372922224f5475b415aa3a329a88893515a23d1d047a8e2dd25)
(k 8 18 0xa512d2ae4849a94d05488f96a979351f42255508fa8e25e8e92125644cc59350692ae30ea9a760a4a8e9d86925a256abade928528978b716c4d89e8ea4b43c8979120c43b8694648f05ba5e3d8a1055d4f1534ec54c398a9a769791323c13b55c25e2b912a994a092a5ea99472264d895827656d5323d2f13b53c578815bc54ca12b44bc1654bd3d5248e92d0b52562b52544413b0a50e29e9472a24852525a25a4491f095912a493923c494c4a220b55249a94223e0fe3a80f4570ca3d88916e1a454c4ac7d0753248f8691351242254d0aba6a4943a96e4783f8af11e5bc8f8579354b4a51110894bc4453520412523c2946d15948416cb54ec1a52d23e2bc3b90614a4d414a9aa4a23aae84949a8b515d2b081194a12b537))
(k 8 19 0x2b54d22223e23a5388f92f16105ba5e3053b0a711d142bb92f51c51c992c614a2f84ca9e13b24a4c97e26d2b23c47c1122d4114a14ac5d84496e2c22ecbf23d4912b1112de9792d29a5548122c4ec2d4a10ad93727a9087d17e524509029a85b53546c2949a8a483046529c29ca496a292528a493608946d352429e91d13d554224195370368a4895a223eaae4d490829d2f11a474b512b2248f2369284b89a89a9924789596a0b523c878c920411e3252506725a59d11194a117d11149497941112204b682224bd3d2a243d37272039a8ead89e84f4dc3095111244d1b16d5e40da5082846d0c2e88bcb32225254d4494652c228213d4dd3555423c47497a4a20427a8e88d88f5dc3a822902224236499864bc4d5414dc1944487529d2b2b4a9))
(br 90
(br 146
(k 8 17 0x2952f24251c6512b23c182538e62761cd35055c7716e5688517e0e63d88b10e12b1740f62e95a21c8989a8fa234b889597e14229446a9211a4d497a424784ac438fa284a70a104ad3d09e5688f24c23cbf12907b2848b08f0b1214a7194a908f1852264653509ea6a4bc265370e24389b85890a252a3843a2223c154a74ac1523044d11a9081496103981d52d276209354dc24ca711e46d210ee51c4d5132b44ec0b28ca2b4a6a36a3a6a4bc11ea391b21e64d2b09a8714a4a4ace2368f85e53b25e9097e4f8a69470474dc53854852c711b4870ad2224b4a38888af21d3d043843a229793b236a488d843a5e9a8564648a526a9b843a2213b2b42b51159c5395711e46d2112d2364a4c28ad24259d130235370e6908a528e2a6a492923623d1f0aba5e14923a47854b1e5c45251115aa396724246c949352fcb3)
(br 142
(k 7 15 0x5985f95217e10e3aa9223658823c23ca72a423c388a727c0da4f832288a6e9a89a92f54c2564796e4e42364dc9f06511123c43952a494226e55c8f86d09951ca985499214746c4ca6a59a7a554908ab92f09baae1262a42a5551d494951484484bf024246d3763cba95317e4e4ad9523b829c5e49c8765484f4a92f2245212a213eaaa6a25a25e2794717e5995a2564d40aa0ad51cb34bc958b154d19)
(k 8 21 0x14254847966a492b054d594bca693d48400caaca5e538bb1669092b54c11e5992b5bca2a322561194bcb351c10e9b89ea428886445095a554a69392c21522cd534a41374f426e9e87b52d1b1522362e85646d21414752ca89332ae5942eca5a364bc57a7a1ec42a220f6524b727226e96810a1ec27d0f28451c8f46c4f41cc8f4dc7d2aa2a609f1325090f07d2ccaba360a14b49e87b15e978b746427a4f89d8444548b71553d25656496a6e28e8d89baae29aa793928a29a55c8daa618654d1912115544d0f0abaa64f4899374bc4bc2cd1b2a60ea4f499a42272948ab8a930c2bc5f88992126e9693e3656d2b535)))
(br 66
(k 7 16 0x5149682fc648af0a12c5251454b4ad0bf24aaa84bd2523a1948d27c1b414e5f88f11d4bc1692d2b4a910211e45a5628a46d490162a68535292fc4cd2f2f25691b06491b2b43992f0ad4dc4785092292887a924f88108e8568e629cbca4a0594a52d03995a448a1102524a908f22d35)
(br 86
(br 142
(k 8 15 0x12e2fd351452aa27a2aa42137485a70578970e646c4f49429c0fe50a6e4a451d3b23e5889a826a2e8a656ca99454f41cd5d15511b4d49297e1752b62353d15b5e43a96124a97812ead823d374f53516d2aeba854511555212a424a29c9489a8ca26a2ea8d92928a1254acbf4f45d4732a44ad711575740d4a224eca92ae9b90f10f5149494d484588514a92ae26e908b154c7713711102aa6e2762b9254bc5b89e28e25a494aba6e2dcb7892a5213528448a365889791e0714ac929352fcb3)
(br 146
(k 8 20 0x51cb12a64dc1fc9a9452662bc96a5e2368991f0149351334b4c085ad2d07b13cbc97f4ec5452f1621dd3711143c2643889daf2224324888774dd1f12f12f4ec3baa60da19c3b91323c8da420bc93d4dc652ae0ec5649694516e9788917927a12612caa86f25a8f8e602915127a2ca6e22511064a4255c4789b95b54c5f91326626e8789b88f11297a6a0bf43d290a98c14f45f88f21e4bd2b0ada6a2aea391f46ca909a88882795b02347313d9316e5fc47a764cca8a429b89ba52236b7852d3555c51c9488d13615b485371372c44ed5716e23d2f00daa3a561cd3b26646c909632fc4dc4dd2f2ae54ca38b712f4444791b04f4a51f13544cb3)
(k 7 17 0x9796616616658a520834bd1921e1ad531522041ac5f8b12829582522b2b59712662c5554dc8f94f2a650453c47d5329655c99a9a2229d83a937162364645292b697827c9d96b2ae27655d7554d194840a72aead9454bcb58b11b24ac9c9470ad8754dcbe92b26636511111266aa91305355553c1862a5552a62c53715551d2913313328e9788f46535)))
(k 7 18 0x1cc949163287d106164899822dc03294e458d61522e88723c11a4797e11623c6309917e29d3508f17e1c46d14216255c9a847c8f51c4c84ad3b4bc23521047c8da92a39292ce2dc90a262422dc448a1252438af01b55d4bc5f92d24251489a225983248f04ed8d10ea493321e48447c479475149a97e292574cb96712e4d51316212e21d3711f46c9f))))))))
(k 1 0 0x0)))))))))
(br 114
(br 97
(br 116
(br 140
(k 8 20 0x13618e15a9396625a8da2a04855318a8a8e62cc54881266514cb11b504564564cb4dc8e8bd09f0629222a4908bd4d420444896a6a3444a92e17a4c8a894a18a2f51d0ad17a25d65171048a5a9a8be97163c5f5810a925a3b97323a5942f4c714a4684089725a56469025ca8a6e54c3c9523045e89b14a658408a506f0bd0ee4091a5784d85696627c2ecc71460f632caf12e26a294234cb30468a520fa1352b446a5a1364dd812e6252b287514b2643051d0492948344c4b4bf113113514d09651121cc30249d451a2122569061024b8b094b2fc4942fd350ad14b1529a9220a21cc4face11d0892f4489451e43e8c51a20e6528968de27c8b04f97e5185697611d2946888e94b2a45192e9b81343897e0925f51317d6a42fc5f0bf1bc4581e4c9a6a25a4585f8de9b84592e8d82964893326e1fc5196b15d26c8d8bb2b42b4bf12e345290236898f24cc50c969592369b89b8de2ecad31d11)
(br 160
(k 6 21 0x65827d5b1962c42a45887f46c4fc9712126c9d84da665f86592a0ee2fc2fcbd1e417a5fa8a17e37825d3720c4cca79434b51111a54c63929)
(br 95
(k 8 24 0x4a498a5a2ce494a4815a2d94f52cc587f1469a87b14b5444953f2d628652d3325213553cb682053556ca5a5a13112e549969b825a25a6297d244518970c549456d514dc4d92951419755c27d2d0fe9b92512551494a7688815a4ec214bd4dc4da2290808518a3349f1460f2528b10adb0e548628f62d20e6ad92d242b6862b362b6998a5ae61352e62946b0f6c58489969ba2226c18a28c528a91374b44da229d95f2528e9531552b61521b31524f86f0f614a3f8971469aa6e2764d8c497b1465b54f22a57c13e88848848a6e628a311125c5549b0b12345649aabe296ada9225a9e8a493b4951b)
(k 8 23 0x50c032a965885319a2ec5e84895227c1623887f0912a4771a2888418ae14a908a34dc4d92f25c4451b1660b2a364954f25e20c11a418c7276a18549968a8204a893145431d2123a23a0ee9aa3634230e9a8cd4a46bc4d4a19272364d89f8ee32c9707712115a15a408349222424a93119a2a48d18a378214639121e431c8108715a488ca93e1624a8990c7334598c520c1224449689490246c14c5725c518af83292e5b462a3a0a619440a8a286638428974842c4688c113e2cc568888a516c3f93b2420ac834dd13))))
(br 107
(br 104
(k 5 14 0x55c2b443c10e5692255d492329b84f8a611b244a191912a2e867052a6e3883f8b327a27d290854bc2b4c1)
(br 108
(k 5 13 0x2465b4459390f632d572ee2e6939670a353c32c5e8c152c3053f)
(k 8 16 0x2a256a325595b0ad4c428c9b0ad0ad0ca27c8c8970e69b89b50c544a19192944642b54946c1cc0e622c7b2f624e4da8626ead88c8ad46cbd0a2a224e4978a30568a4a36889412622a29c9294dc17698aa615a2ec9786710a28c4bc1bc53407eb595a4c5110592629aa6e3d81ec87a62176908988ae2d69489b22429248d7b46d432c425a2aea4a625049ca9632c15750d6d25258465856a9612929415c8893748c534196a68e61c49ea861370e64452312726e1cc9090f222a195a1292224f4a9a4632a6213909f444ad2828d89192907928652c27d1b0a194b32c4292a19432c88a5206d15a8898f15928632cc797a55c891594c5375544dc17a9b8ac96b17624ca797754ca2a8618b2f4388934fc1942b873222938b685188895a1dc418ca1463994b0ad54c1c4931570aeaae419111574dd2948c104104cb0cb1221d45705713e4485daae15a57427c890ad17d110571dd1b464c1)))
(br 104
(br 140
(br 99
(k 6 13 0x11a96823543222a49250730731dc5d85693619c5188889689ba221e84f0b31cc1dcbb1e42ba8897f24a4b51309b3055903093614688a1e1461fc5288b0d6378af)
(k 8 20 0x4085b09788d2cc2965791550d2914611a0a5139234bc8b2be85b45f4a511a2644cc9120cb30de14320c6b32c0b265a362360ba46d1111b26a408f20830a20a2468b281d444b311113262857af200d3704d8cb4443a84194a1762741dc1dc48a5e11a2a45da4a2749910f2bc1332b45d90615227479444444c103728c55c5fd430790b291a548830c2599969b896854996444568bb04d906296599431250a92b48d18228c20c46996ab81764c9431362948371410c2b4a91463042789b0de1844e85698d25a26d4b245290a48cb25a1962a45d0fa2943f84a4a92b44d49d08b444b30a927c378c117628c2ec548c11321165185499615c2cc9d26d1b5641f45188119625a1069a88894632c4d419454a224c8b2a729b8a514913a4680d246a920d22bd4325a32c665114a513))
(k 8 22 0xb3a224e93912213e60a461434b49c93f5fc4a4b490241894a2a1664b4c72c206950c09783d2823ba4630413c2de31cc581f282ab891ae6274b32148d0428735cca1843d292de4e89b2c24188dab624605d162154489665543598e58441a5aac8a1a7649c18d4a4578a32725bc408b3a224b52312d1666396144ca781324e87512a26c1bcad1024196d2360730852cd0f129164a684ea821ac8d32d2508d04bc0ec2652d0e6274274baa52504b32aa272628a888e468af2764442443985b51143c55cbb09f13a5793b0469324452d0ad304830b38de2145784688520c9c87732d5924e928888f253d37))
(br 137
(br 101
(br 136
(br 140
(br 85
(k 6 16 0x27408924a5f47b29e4e8772cc2a46b02d13529659a5a1250815f49d2a230696aaa1821ac1e5551349882492525a544be98a1322a22454b16b1329395d27228c2aa4d9825682a4c507f2cc989472962951d)
(k 8 18 0x29628e0bd244608a952d9313309490ec98660b364c51b0e08ebe823a8a10e17a4e8a90a92fa948a505493a1992e14617c28c9718a2941fc488439b24e853c9715c5b0295792623143892e4a42245685f274810d90ca2046f0be8549663c86b0de6a4a8a6e3260ad244608971b228c548448c11b22945f0970b35f4bd1e51b13128a13a5148b863cc397f5154b1454fd8b0a89332444d443a8a14cc58c11521d8584ac935494245930815442a45f07c52cb085152524e5682cd452f40d6b0a5a28a8eb4e08124424460a8a1b2a38a966413aa18cb8c588709d24c4baee22e5e97f52c0ec8ba9e2865dd6b0992920d2ae93513a495470b30a55ad2d4a4286bb94b07763ca389746c49c3095137a604548974dcb50710712743c8ad09d2249b8aa8498892749b8b208e26e4890225a62c8eaf22aa46c2a4c5a86514350591466c82f8914c4bf))
(br 95
(k 6 12 0x2d43289d1360de4a8ab07d0ab5542623f93a0fe5a8318ca0f6554949372a24a84aa5a16a5a49992d155585252a4122122d4a62528aa89895650c5285591227e4e8a312724cad151155494d9)
(br 90
(k 8 20 0x4a5272b56118a2a45449da9a18a8e8264c5097152a4a6a03a4749d8494c431449c3e91b0ee18a599511265bc870c54d42543148726a318438811c41264e8bd50c19456952032a524dc408a49565497909515a3889493513a625310892c21dd4308904f08921c992e62a4c562c49ca191d152544ba856a6a2f4152948ab149274274412c2928be8bd5e4390b0a4e24a225490c63146c8daa580a6474449324c449ca9314b08b08a90ba1e4988558c51664c95a0a8932b097d28a50c44a4a2946ca5a15a12e12a40b060933061f4a91832546510e2741c4a692d0389271a4ad05d09a1f49695224e3c92209d60c0c249c9113a1b57d09118a2a4c1a9a3069a8a52241442746295a614b08530ee19425248902089524a90da3d8489251820acbd07d36555)
(k 8 20 0x1310810812551b0a923662851a9226e9482bc0eca914a2645ea6e07f2a4c50d952c570bd0a90ee2f46293f0c511d2a45eace9b8ca1029284c93a112099ace5494f1270ec23a54a7e30a5998a4c43c8a50a35542243e9271322749107f1465683b85694d2da2a48e9120fa2b531304274524274448950b31f4159315a43c9520952a4550991352da524998b6ab21f49b2622a4c1098982a28488c60d62666089d15251d2704c95a5282d8a49332a4369453142a4d952c0611fc4d92226e548568a95542b525097152628d94b4ab))))
(br 148
(br 108
(k 4 6 0x13a4745288d1552622d6468a54642347d)
(br 96
(k 7 16 0x2922ba2a24b82ac24c8d45c234770c626a4d827952a58a496750d2522a1e40ca8a8ad27a15a55a6e2922d41acab48445431831a3a49451c90ace29627a1e0871ac2a45189b13725cbd09395a2557d0b5b1612ea1a7a0652f42f46b5741ac5291712a21c990710d645c9b9432342e65e88d1730d60d4278ee11a11a554a1b4645c631435ec17d531555757923a11b0be568971432348791d4c519)
(k 8 25 0x50caf8ee27417c52d5154c50c4b89d1568b8122468938f25691d0ad23a2341241e465244b50a196a234710488f61c49d0249225e9660812f41e88d03727452971019a8638af229268cbd95314908d4c411a5a4229512924c41e84e8a24ccab12e13d2ac8b8b32d44c44892a929712f6a58a78a3a625845e9712a2aa84882ac4952c3fa2a28e13a57c59ca8a8e2cd2512546c31257d254cc5aca3a2a5ec9da1e11d2624a85f95a205371713225848ea5a0811c45e8a9a6e15a4689baea1022ee2c2afa661668d84496a28c2cd510b351c5f12d0812b56b05a8971c426c5588d03491a249222042d44b4469664dd5164c0c63889928e0c6b08389664dd0f14716945caf9552665848e8450692cc4755113a92a3254921)))
(k 8 19 0x15148436454a9612a584a18ad04e89717918a559323055916118215950c5646b264811532fa46828e4e8ad1bb61d610ae9312b215ab0a7e316a395618a4fd3304cac22a54317906b244568c12e2a585757d0a61d49ca8a9a85849918211a132518a196a27462ca9204bd4642c214a266a5a7253454cd912a314ab0ca274494bf25a2f20b54dc991b22f22cc2442bab893513362d612a4988d909b304ab04dc7504ba6e52865584a28bd1b2156608ae31415c2955108d4c460a720b35842cc0beb090f4c4a914b244629251393649d46414b43c57d374c44c83ea725e4598c546c46c55a428e814b29a55a3a0ab4c5372aa204328791172d4c117e4b53b)))
(br 98
(br 141
(k 7 17 0xc226e292a595214c15207226ec58d25983d9460ce0e24893e15213a349125f8298a30f6244970a303f8975f48c8870c6488652f413c4b85693e12225cb51124080ca5693e53c2389b09e4c84c84d93e072694b311913e298668c629a554690492766fc810da55a2217b0b32662fd6b2ee88826e2ad112cd8f2ba51c16618c4d81992e265112b29a89aaa64948a88889b17e17a1d855966908968b797e54d3b1110908cd444b34e4b1)
(br 136
(br 85
(k 7 16 0x9709726c2323d85889b1fc3099f07b14c26aa292e214184145494841fc2747b04f20d3311907b52cb52641060f6a58850fe4c88c93e25c5f95519c2644e86f09920c062a587f1661a4b504f8fe3e84e87f224368852b40ca5887f0f64dc8c86b17e5185a45913725a4fca31a54cc1371ed4909e5b4d399909ba965ac5985619acb8530cec881ed691462d428c8ca7217e464b9a6615e19d4b62ca9)
(k 8 20 0x8c8a64c8389024b8c89a72d650c9a8b10b10e42646909f1244a8a30369624496a0710652d5430830fc264970f628c9101ec81244519392325f83584c96626c4183d97e17e25c4d96215a12e548b20f61f89d94b1361c4910710c89524657b17d63c1ec54885162b38b59320971ed3f14b27c810b692e0c61ecbf28c17b14648ca1a7e2cc1d83d89627c5ed8b03b4eca585b2fc152152519364641c43d8852962a23193f2fc9707b12e4c8ae9b89289108929ebe84387b17c2b25e57d554166a589104885b49c514cd27252c4f90628d190995bc1063d8994dc132a5a761222962da4616a19c6f12706f52cbf0a587b2d49708326c17e3f9332a49d))
(k 6 11 0x2ac9913a2142c4a34e4484408ad25a3b54308108346491091a865484c82fcb12aca48ed23a27454a4a1170ad28c2149d8a34948a9623b531)))
(br 95
(br 108
(k 6 11 0x989512fa5ccb4826a2d90a2d4b48988a355452d1b4948c9171270934ec1465f55b24a2149d8b116c26a49d552ac0e246c549662ac1c49752d11)
(br 84
(br 136
(k 8 14 0x1da27c5688ca660711245689d94b0aec58651372ac46c3293a15691a9202ba362585694902328c7b11b4cc129465ab26e4da860e22dea1a4a12a2324d81f42251b4649b8f60ae5688513715a3285ac8d8fe4e81f47b085224ab12906752ca192325a9296606912a0fe568c59463165e85624448c166a3a362469b92713b4a416655aa2a485252913a5852509b92228c0f6a88372d24ec2f4a314f4952904b27428cab18346c575544742e92d14926614c8d8be3524dc4b87d2523d88c9560f609e27d1b4ec6a43d8ce27646c5995a0b11ec575294944d4b6842b520e4349251334a4a31650ca2b4388b2b1a5a43f89d33531)
(k 7 14 0x4310f13346c852864549186acb98b594628613e518a58f6a493b0ee9283489290a0ee2aa42a762aa5e89893d61cb48b4a9643c96a3624a4553908da4a1ec234b31da04b27d4b2b52912909146c409172723b415a8d94b12e26c9c93710210250c9c91b28c4e97a0711ab2f4a305197a4b51b1342cc5e51b1dd19))
(br 81
(k 3 4 0x9525c5e8ad)
(br 88
(k 7 13 0x11d1294942861561ec9696618c9f91749424a449292728e90a03b25c3088d89511a12a3890a9089294304b14d4c41fd5513b1644549295611b24a4547f0f612cb30651c5290912869182cc7f22e4e95a02f90a49d311360b62744a47b49426c488b513a10a3f859aa20971ed432545545908919c1695148d937174272aa8b506919417c792745244ed314744a43c8891363d84e97a3884e89389107b50c968229121025289d91b2547f2b511)
(k 8 18 0x11b2cc558610aa16c7b0cd1fc334329260fa1749192e1564d84983796a4e83493e11202da4a4e91b0b312424c590f20b61848916a3888107b13e3e97a13a2ac67149112428232d489899a5449193b1c42a88caaa2524a8ab2944ec13c8b9250592cc7b07b3341fc1fc2ac668f65981c8fa0f698a320ae2ac3f07b0670811ed1950c1fc4b48524e3351b1372361dc3288307b11b0a5464cd15b544429663881a4338c985b2968c9560fca183b07f46c3883a23619455859154ad)))))
(br 89
(br 136
(br 90
(k 8 20 0x31c4e867156a586512a07b2bc3f86749c05e86904a4754b0b62ce3e8ed2b68c8771c45586513c18e46c7108219ca78ba03d95631c4391b26a1c892855b023f82d87b1c4ad063d4b52423a4484f0c209e48a321044a83d93714503da864ea961ac8d8c71c44944888c8b593a5f4b488ca524dc27543181545450890e28e82d2a58a1aba8c9374d4286a59272d6918724c82247b28648c3388ea6e09a9481748e91b194949320f64dc8d95a5481c48ea322a4d9)
(k 8 18 0x17f1c44c9272b60ed0ca5854b0f601c8931ec4f07b1c4528890b64e87f15e0f61c4cd06731c1f413a264bd09146c710512543383d8668d21360ca275590e213a9f9322f4ad0388aa8992749109b2b4a511b2520bea59520568ce2a56718e46cc99123c82e8690712f4529b28c80571ec0c43359163c334488ee0910dcbd08905f46c5b1e5191629b82249a89d12a26c338992c43e919024e5545f46126a3d87205b544939252663f8a49372964d48507b09e4d92209b0fe488851e407e4dc7b11920c3f8919622249d05b1451224cc19cc72721f4245271368c83ea6a10615932568278670fe1dc3283e80b633a3248c968fe27c4a82b0b126cad091214cd1273641191dc990fe2241362244c8ca21427444a96244194cd0911f4296279372542663ca5a3d89984a9311251b2a4ab))
(k 8 20 0x15e52c9917a0b51dc57850c9948c5e8244994d52503891d2643da723b48d85d48d15e2ac5a84983d8790fe234454548d626c9104b4a38a52642a4669264888a97a8d824c9917a17a24c54a365d4b59311c41ec4189b12d2d5514640ae3b8a916a13207b4b4264930912f51946c418ab5842b45a91d534234568992140d64c852c910990ae16a5695211d1525a8e2a485590a16a5ea4a4e5290bd28690891887a420258ad52c3d9374a49c89c91b4842b446c389234a50f52412322410a98a4aa48954742b4091a2a5588d2b4a1856a729488ea624952d0469230e250c4e96127219492a525e9621352322d51b11d264d9))
(k 6 11 0x1566085583ea521644948d1691114a4a192213a9095a1112b4b525a0852aca194911a3044d952098ac226c1ed7d14925a94a2254d19)))))
(br 140
(br 101
(br 108
(k 7 14 0x494a2a2224ebc8a3927122aa84a8348e215259aca0651a4988baaaaa082222c8d224449d452049e8888592940692cc1a5311555fc9a8a52745acaf859a7e4cd8b4a408b4c4929510b351435a221665293d1745542ea4cd2914a5053123405593abc8a8a62c5855d312f2a9929071514294194a903d9564e9292cd1d)
(br 96
(k 8 19 0x14b4bc4c494ab22aa998b0a86262a289494115928a21ea592515125298aaa1d44c8bd09b2341529897724e16124aac8bd2a656d4b15b514471451771454d429e17afa11a5eaf2504a389489a9292043a89928212e5eac212921ebc89a8e2d282b4832822f458497052a522f41956408ab08b08e2a9825d614854345c20426a568a989716a5e826a4095a55a2e46c9b8b231e4fc575171374bc399392b654d1d02b44f2864dca288e8c62bd4b1ac64ca882057914f0774c51b24e29623643a8a236ad8bc893a864c537020cbc93113c9b8730b222e4d877112a595656841843d31286568514cc0f23b8ab28a63d6d0a19122b42c94531e4cc9b8949555e41e46b2f44c4294ab4751112912f24e53c4dc56493a523585952c26e52846a52988569372f243c2b49b92127a9391b50d15)
(br 84
(br 136
(br 41
(k 3 5 0xb50924c42f90f)
(br 197
(k 7 16 0x4e89fa624e4a785a92512943c9a93909d4bcb6827456a1e13a558914c42ac13c3ba5e8ea9609152c8bab60bf2445a90f13150c52d254dc43d6b0a510f2fa2ac9d1431942b46f18f4744c4bf17a08104eaba3cac213a9485fa6e2f45746f09d4743282551d0951124e8652ac4752513f314514cc13c564328f21554c4bf0652d45754f1592f51b)
(k 8 16 0x13107927455a7e45c2d4b323621e46c8bb1e28613a296598c3a66ac850d4f144166a7a360268a24b8ab3144a4565431ac21ea58aca86aa8b08314514cc46d4b5dc5042bc4dc28a6646d0f252988198ab0ae92d43d312aa2f56d10f10f2c2a18a7a6e12d43d312da2f6156318b346c4dc8797d5ac1f0314054dc52d31475a510f10f5845849bab213a9384dcb52cc2fc4bcab08108b4dc564bd15626e8e96a15a4b51713a26e23a286ae93a2ac2752943c4a44e95914f4756952c1669b85996143c4757d1314a42fe8792750c50c9b97e13a07b4c4792fa15a9482b5310ad4a46f0ca1124c44a84d2ac0d29f98a28a66094932a78bb8a5b0650c5714f4cca4850c98aba5555913718f15d2746d71)))
(br 139
(k 8 15 0xac8ab2d44890f2a22c21252ea0c893ac2bc815d4f23a228408e2358565292c21c4b69272a61268e8b20bf55c4bd0f2742ac12e5a89163c4e98a153294be92528e4e49a82053d4c415a98ac221e124c093a0bf5e52712924a15a1797d21e12eb089889aa1e1249d56543159161554584aa8989021022649ca824e85952911414a4e83a2b2c7826ca51023897709d17e2ac55d8f0bf1c4510a98b0ab25297d2822f49a9795b42342884c43d87718a1b9568e85f94349d33)
(k 8 15 0x14308d46d4109d12a5284b97a0b89662f28d92224aa08a5aa24fc295370ba91a08d2b4694c5291bf25e252a183f92f46d270ac8a98d62752f1314dc4dc374d44a468c4691d1022aca0a6227e4dc4749ba8e2be63c4a54712956456a962522054126ab089b852c8108b23a4fcaf922949414945dc2057304f0c62cc17a9488d13a2f88e98b65d4b1972ac1a14a5311565f4b69595fc0e64b8ad24a2cd374bc5641fc4b9412f69b8651592049f8b0afaa185ec35a525445558b28250d6b1311a168c564b315f16162ca489915a3140ad62d592cc998a0b469794346d0f)))
(br 76
(br 161
(k 8 18 0x4ea5e54c9f8488bd49c5052145454d350a52362a6194164a596131a5990f09d20472d374bd591af2d4a28ae8be9350712949d04504727446853d792b44f4ab9651c52909088e51ca793d54c2823145e88927420c20c9d2a2569215642243149d0a59065683c89d1cc4a82449d19413a9a9212a254c9e8e2296604274814a54545c28a28c9d07102744f24e4889ca8a569066144a84ea4a09e041a8a53c9d2b48d94157412256a5a06128a488ca25c15a3c95111209768c5181d1942897a04895a4d43b8970fe9f8bd1465acc51270b34b49298b2364dc46d5d15a0ad1a924a4e98126ec592d5143145141556524a4fcad5641c4116a58ca25cbd2d511)
(br 141
(k 5 11 0x5684b45ea2212256824d112941cc4693a0e6559352cc09eac85943c584a091121e084c5)
(k 8 27 0x2222c214aac94f15908b294ad8af29e4dd5d0ca1225585dc830f29388d01c5116f49096a0f65e9661569c8474c29592a6084b5b265749398a0aea8a28c4891d31493929127295170178770ba21c9115e0912ae1851d2f21c45e45e412ab23164bc390ee53c9381d179154499370e2234234872b4106568f20730b649cab23ad782e87125a1e454c3b95a2359d1792bc6b12e29e4e815a9484446110f13c13c2451d1291851727a1758b11a3596a12e0b25a97a24a32215ab8a5e16a12521e4895a2f4a2ac2094a1e5c58b2664dca292d4d449449a3a15943c0ad1ad2f23a48aa217a2d441079065244578a221ea087111d15909d23a5a88e0ca968a29511514dc5652513743c545270a2ab21c95a21e5642892d2f424c71444b315924e66c05b2d488a8a28a4e88e95d5845ea2e1595853302fab2a982749145413a49445a2228aa388ea6a54c979854dc08162c9fa2e5dd0f3154b)))
(br 75
(k 4 9 0x15ea18b50c519455843a365f4b691d)
(br 165
(k 8 19 0x632bc830d21348d819313c7124a09e328890714741ec1c48317e2059d08921c4993a5a810e5a9021752d0e625a12a1e57113a15515e2c91d1514b5a505513ac5843c398419264e9512363894a13a4cc2cd350615ec275175b44dc5a92f3b41371cd5125a5b453c6526a2744d4a4a4a26624a4a49793710f525592ac16520d8d2f62d43c89b956274b6a4e1472525252514f4b42d55921e11743d65125316b6ac21669888b84d4ceb1e1c43b8879661669bb1621d4514946c01dc4720c628e62d44e8c78f22928d8d22622748d8a204f20ca504f2ac332b44cc1047324e13a0e25a84997e26d4923a314bd)
(k 8 20 0x7f1351c422e5688e998c50d295a87855a3a29ead8628a78a250c1456d26a3b435a6e2b24b51b022d6115e4e87309d61ccc95109d5f42f6be8812b410694a5a4942f54505691d0a2238a197e17ea7a660a29b8c293f5ac2d45692d17e8d89985f49295a2665292d2cc988ed0d6554ab49c0c5a7e5c4bd95a1164e8a892d2d428a568af13c8da865d434a106b893750cb68871da938bd05984e96a24e5691b50c4dc6f0b55ac20c9392d56c5e98a47581)))))))
(br 96
(k 1 0 0x0)
(br 108
(k 6 16 0x2d624a45d5b2522b65ac4d54504f97a2a40be1e55b2aa4e4b594b2464e8e22b62557d0a294b2745fcbd4a511053d1125411d250d6234ab16b49c17a5b4519274451b)
(br 76
(k 7 17 0x2e6ac92f11b53ca29651154b44bd3523a28a26610650d3f11611c3582d56b48c1dd810999561b8c08be9b891933054a661ac5ad232969f821e4b54b1522acb5272152999770ab49c2d51d0dcb3066a6e0b32d43746c27e549812862445193688820ca289d50d17)
(br 84
(k 8 18 0x26e46c5a98a26226d3304a88d8511a44898a194a19292cc3ca2243c23650c99a2251917023662a223b91713643c2366288d2ccad0791c424645c22ea197a5692d21e0ad45d33272056afe254519310a353d290e28d82f8289162544f83da860bd1ec4f96b18350c358ae1370fa63c7b1311c48115926222e4cc7b13319c4c4714a426e2f58b05f29226c26d8b0f24a5330964e82ae988ada3a9b98b2865ac4a52711d28c4c46713152c4a57d48c0691461dc9514a134510cd3143e89f16d23a9186713a558262919274a4ad85255926248d371371462053313a5684c55d2da26256cb697f286968bd0c53345c52718f0951125989894649cad0a31662ca9ba9e21e4e89896d2e2524c297515553c14f2742e94928e4590f24eae8bd08b3344c5351c51b444bf)
(br 81
(k 4 8 0xb58e656cbf18a46c4d933)
(br 56
(k 7 14 0x23623a4c4a281753546c2b46152cc08b59453262928da4e25c0c224abc966236568928d2544cd0671352ae5551b0a599346c46ccd126c581f90607352d1d0d652830ea284f12528a9397a1a40ba2b8a489628a5e91b2b42746114b13720c9994a25c2629a899a8a66a865f8274286aaa4e24a106634cd2a222c4d8a497aa282f5452ca4c42f4ad137295292fc2965fa3a31d23)
(k 8 24 0x39334690fa4743f92a25c4d88101cc55a66b586b06952cad9230931668d82744ccab25a3487228a2ce64c669354cd8b06b0472ac5712729624e8d8598599561dc3351b07716d330928cd0e6598ae288164ab15413a15952c2d9025141acab0390744f0d2334399060d2125204598952924dc358571ec2cd1b1fcad0349662480ae598134731fcad0922d44d89f13a5e82cd1b11b166999431065297e03d8a58b30ab1cd330ae1274cc359061492ac528391021bc2b8be9069185983b46c2a8668fe5f95a3384dc1bd4320c20caf07325e274b312326c438418af0a19452b44593712a25c12e49d372bc8113326c2fcb309d17e166398d23d8a18515431ec4b8ce16a26c1a41025faf64d44d95a8d88780fe46cad2fc7b13a5e98a0bd04d459106544ab3341ec4e82b627a661661ac9ba9646cab0ab20409a2c86b1cc0f61ac9199a0b23983584d52c571330fe50c8311b154ad2fc5d))))))))
(br 95
(br 101
(k 7 19 0x5cca5a8e98859d17474b593517358caf94329e4dc9d83483f95a24e2a9351124a44d829a55b1a29a94899a6e1a42256d14d544a185b4890d259ca08ad0ab194aa83f9331f49d2a40d44892913a5142444e9025ea2246c2ea45c4a5432a48da2a24e262266475112a452ca8a2e4d41f55f2aa2ce2be3ea526c8224ad48525)
(k 8 26 0x5a4254568fe2d51114618a8e9330a581f450d910a438822c5e8e24e81cd370be8a2554969150fa5589da962d5613145a4aa8b10ca0852ada91596452305182b82e238b32124ac87b2a537314328122389593140e26295239818a54a6ebe8be95634809126e14ad262989322a282545689d13627c5589d83521e4dca59430711a4565230510fa2b49d1612aca93148105bcbe8d22a4c5162042a46629330ca2b448956a4a2246c27602e91d2a43e8ad2ac488a5a860a9059ada5e8a32f21a44b4b14dc730352042c54503d0911449d31427e4ecc50ad564314ac8b115a55858a8a91a2210a8d9122aa9c89da529293d048c15a8d9392e615a9d94345c2145551b1ec46d6f1475149b8548919611464cc9d0568d224613e9d92d24e4cc2d59b29659c9f9526e455c9994b564225791352c5371990b15a54512314619c3d89fa662b4ab4449098a16f4ecb091b45525252988d9))
(br 146
(br 101
(br 108
(k 6 9 0x11d54422254ada0991ac2049549c2cc2ac6b12e9a82cd1d57c27a2728e952448585271f424e8888896a4d555)
(br 136
(br 135
(k 7 12 0xd20fa5ac9922e6284a89b8971a4408b9a5e26e5a84d99723a4dca69565488b93f1634a4a298216f3142a89b15a10216d2244d9a9292b191d2a458c4a59726260a6a2c618359c9f9631669b82648930a30452cad1365754508b18359d6f50c2ce4d54b2ba4a40a29b9891594a44dc6258513f584ab16111d194b52a533)
(br 90
(k 7 20 0x26a122a18144349372452708924e4c89bad20329321a4a7a4ea0834899155252a189e276ae8938bba869689692726e5482cca926e9984b83d9291161163e83487209e5695221c36855a6a07d4a455887244a289d03e9522741f52915a4085684c8492443294f0ab2a52709d1520b6489122f2608628891224d41f44490215a4c8568b3a6e2b85493513227ea18ca2baa282047d4a45503289e0392aca90a94dc368c118d4b)
(k 8 18 0x3145e86283f89394b13a9d86284cada4888b2a42a4af0772862f4a59829b85053b08925c4740a253d332a24fc9aa6e548a0922152aa8054be952174314814b40991cc93a6e224aa89d2b44a45b454933032936939354ecc10811492521822c86d0d24885492e1522fa9493224ea28488511da264890c587d244998ba23a4cc95069094ab224ea49222924a88913256819c7b13618c2d86d28a0a24a44c88926a1f49112e4e8a28288a4a665498aa595605689b26a254ab2529d81945689b15e24c4a98222459a9627e2b499099274969430ab31483)))
(k 7 20 0xa893f06952d31282a3848afa4d459c2be9999722d5943c624af8a8a3a5052f14b5ac098a96b394743c0f53f2824bd6314726a57c3ba3653c2ac2ad4f23a282879312a28b8aaa864ec2624749789d43d370a78b528a4ec5052728628698a2e4dc7682f22d51728aa594326e4ed2911b48452c9a91b4749984c48eace4dca296d2b219704f0ad4c5672b22f5294d49798f14918c04e9495f1294fcc7a66252a08ac95145c45d1b14550c45d2143cc1)))
(br 108
(k 1 0 0x0)
(br 96
(k 5 13 0x988a494517a4ec4493148c51527091959272524ab15249d4b25e484a1933)
(br 148
(k 4 10 0x10a14b071514912923345e8851464c523)
(br 152
(k 7 17 0x91887858a462d45588102e8aba7628cab0b31574dc388ad48ca18971372d4a9145152a482c48903d2a425a558a21525a89216613f2aca18266b8a9a5a8aba469b82e93a12720c55a8a34a222468d891834a36222a1a2e62921)
(k 8 22 0x10f14345448c2462464d9561bca598a2b641855a6604093615cc596f0e65144189d3154f21e2d4058c772ad6b1462d69996129e43c4b8c590616d4cc939350d625ccb96156c04c9564b59121eab8264ab0acad86f0f625c9b3145ad4b157136077332ab9691221524d98a18a41826a558ee1c4b101f8ee5a85a8510d616c4e826cab09b4d49182f08e17c3588b0dc4b88326451a769b852c5a45649f98a9b9330ca4b4910772464c8a90a92d42a50f2b424443c1064e9371369189981b89d0852469f98126426c1fc8908553cb085309b1ec1dc672a426eb59232b4ab314b30198830be1ac49d550ee2c42644fcb148ca085aa5a13a22cb589b43c5484d89113a3784e89925c2241324189b13a2bc5183b9524b84d8de27620c5189b48c4fc8795a1521523b89d2d53731463a8688939))))))
(k 7 16 0x48894a4614915a26ca904f8912ac2b49b30424531060a6214949c9195a2d46282d4c515a54a761362cc4a92d18a2d4a7891a6e4189384d8914dc9682d49892925a9b848a5e9d9961823140892d4628b320c5482a2aa96a5692924496a86888024428ada585372ac5a95a24662a22909330c505598a48c5195232ca993347448c8d))))))))
(br 137
(br 140
(br 104
(br 148
(k 7 16 0x3e854966888c114a2440692cc8749424a16a2ec5295a349732ca0b5574b789b14b2ed110bb3048305116a10628c6908320420cc114a08344451a86264af0ad12d28c54820d2d2ec638de0a34b47499209292b2ccad0695944b4a31823a48d0ad1662ba5a89d26a4f42d52d1511bc274c90a8a6e1bc2cc7315e26ca912d2eccb14905295a15a5792550cb58c112d32d15)
(k 8 18 0x15e08a94257a6a314648b513932c284bd8b50d22bcbb0c3a421962ce5d8c50fe21d2d0472cc4f949096aca32c6914319626413e418991969a95e398518ac932294648a98b7abe4d42d9731d265857856959196484b6ade2442bcc9135234a115d14a1469a95916a13560d3f44459452911122cc82bca324a0e63a4c91960b416d4cd4f2e657cad9230ae8faa49254444d45692201ecb3575112de4ac5d93d242ac89a91a15e52afa4e89696f16f454264a48ae94226a2baac9960a5284348790a5234a48b29352645a95a2ba454c1099325430a8942748418a11929c82052d034a924b45a4810815654b14b5cc2045689aafa52c4e97529e5253f1654e5114dc50c2844444c8a6234ad0a104695a4443fa8621cb3059a222bc1391f42bc811229a959284a30a103f95a444b308d4e4a502cca350c2bd3932409913650a6a0f204f1e55d4445a84387723428cc92ec1469a9110872cc5d8b5494c7))
(br 116
(br 146
(k 6 14 0x29e574aa943296514bd2a213951c8eae215110231cbd13e2448eab233a484c789115e9a85085ea8a8888d88d23a54929)
(br 76
(k 8 17 0x15c628bd142325350af14a1bd2959427418a2d8a94b4204bd087284244508508de57aa629628ea8896a6a468564a11655449488d28a3485e8c511a8e8a39452c25c4a18a8a6e49c8e846d2d44415ab099115220488a6a095ab24d4969372b46104695e25c5191116632c54c9687d23a5d8c08611964ea522a262aba0732f42bca899625432423c3c8ae1a4b313e26c2cca309b28411e5e89d1422bca507917a444c502d89b2bc2424b97a0e626d1106f24c5095a09754487952b583c84e8a32cc9681992e04849d0ccbd32c6384695e25a274614bd324324224bd15d17a59911136b384e83c97a102184c92ec59ca911122a4b55115125a25a94a1e19627451864a222a4c505e92123a5d8af0f24545286128579)
(k 8 16 0x1962bc4888a8e615e2f4a32d234254c2b52926ac484555318a2282bd1113a1a4528bd18a17a649295941425e8c54744d438857857936294a111d6442f5810ad244a880b65695e29465a52468514bb04789a5441fc5715e2364d97a1312945092a20c2a23484d44395e43c811421472bc5187f44454c5dabe106528bd2b420c204af14224c5d89513a474c706052914a2fab991a5644a51d17a608c09312a21a45e98a0c515a468b99822a20932ec4d9420fe5492709b1ccbd0af17b284a50af0b291a204ad1762742bca54a411d5ecbb2ee23a5e8c544424c478b2942274c953c7d)))
(br 101
(br 136
(br 142
(k 8 17 0x122af9354fc2662754f29226a9c8628af8c11223245089b2ad3f0c963cbbafa05d932184bb86f5f48f12d055a9e99ac226226a524ab2ee4fd4b052a662ba4d5610a54fc285310a54e45852551c1424795d2fa49439852c4ccb357c1cc57459abe0e89a85983a545470a10c900d3f173315a31a32f6156598a3ae62d2a58be8a124ade89a9594fc370c516a304224c909f91e63c9c95f16650b1228e52c6b5142bc64c9c94b4cc1bd63d7361c4b86b28e1351544b8a28d64fc594b328ea789c9475e537)
(br 61
(br 196
(k 6 12 0x1bc4b8bb0951252f4378da17a13660a2e2aa5149496a17418a2ac9994215f2444096a3642665599212294a5a0752844a965252182448d95742868b8398b30d631525059956c98d90be15c31e26c912045142ccab284ad)
(br 178
(k 8 19 0xad1522841563243b27420449c525372624d4d18c3a8a4e99501d01d10e56a661b408107c91296514ac8550be1b45d8874b4b512d05a8764e8b69425f57908716b4cc4d8a60ee2bc478558af12a24c36873136998de098a8a5085d0b51365685a8de3655d0525590ee2ccad1594b42b4552640a12b464c9d51c13a48a8605f51caf13328e4d8b094560c17ea18a1922bd8275435dc62cc9ade143244584a92f20eab68569b2129286569325745b52d52d17)
(k 8 14 0x24a45c9116f14b45c24425d6f4949893a4cc51c49c9d2d42d45089b204244b598326250c61d331432da684af89d5ec1cc4d5332ba1225fb16b0848811e9293a5756f16f1cc690a591e13223cb521c2b44d8970c112e3985a8ad15f4b457c52d552744b92216a1a4be95d0732b4bf4a4122264ac9295ecc293f05aabe5dcca85a857af6b58bc93696849c968bd2655d09109127e2e8a132a2f55508f13f156488568b62ec598770be12623cb50912fd2512d0994940fe4caba3247303049123c5a9430912acae8558e628e5f83c9762865782dad08b6b5e64d6b1434a45b57116f5dc274569690ba2f49105697e3aa3c85f1cd4b45d9b)))
(br 52
(k 8 15 0x3c9662525f82f85bcb5494e291b14a6b42fcb785096aae93a0c92757d0d6aaa149245291322844949f9332a24e57d0b546c274365290a1236278a5262ae892b06568b79312662668dada1311b22786c8910450a657c9b89e0c533a5740b89e5a88b8b509b2442856d18418a279320762ba5a98d08c9d06f1b25742ad171172043645f04e9220de2f8812d41bc5a98f1662749b8a890254837840a2e0c245d7b0b52cca1143142142c797b13a3145993256aca22e15624e2ac372de50c49d1b1492f69b85695929227451117554314284ad192365395949285583c8ab0792849f9252b46c8bb992be8da0912843792514a24a2ac5149483985546f2ad7d2442f816648956508572b42855d0be85fa4a2bc999310be4883642d95617c2bb5e574628a28da0d94958317589)
(k 8 18 0x1cc2cc5a89916d45c2313622e2d42d59d1321421bc3191731425a528a9166b686d0e213a2e8378a522e26425c7310256922236ae83c87115a2943149684d95a4084e8509932b496922091284628ea15a3989e1b245c4c8c90a13157d05289b4cc2fc13a478a35bca8851a7249ca198b26604b9424d9335f42944da528b8b488f266102274a30fe26c1ccb326426487047a2e4cc9b89d04386f03408c9914208f08d170772b56d1590aa13a68c4c83f966998285335741e4398af45c364998de27aca14658450c9989927425d2949457))))
(br 139
(br 146
(k 8 16 0xc58a58a59ad5dca894505d51d290ea2a22bc62ca2932468a188f0914a4408c51b2c48a8b2a09495a274468c52646cafa0ad26454ae21022fa5dca115211a1ec545290c50dac4922121564be8bf08d304c48e65e824452c7362ca394f09116d2ac27a408aa91a53cae88a0c553c9fa42b784d87327418211a488af3123654b2e2948a3ac229e50c364114c152c53d2115d3506f0a5ad2574ac951694a28a28b52522bd8f0ab3142fa5095d093316b093a136256488615e51d)
(br 156
(k 8 15 0xbe88d23a6486493a192b8837aca0f612b234ab13a14253d6d187475350ab0b088112e0a64e97a5c40de4095a1892f51d0ad2aca10bd08f28ca9024ca12a25848f0ae23a234ab3049b0812d24841921023656523a37aa609b11e508a31823256f0b28bb23a508c1192a28478c11522bc498a30f2152648692641b41351d0ae0a41a4a88a11bc1542d0a32b4469560ab2648e93a0b21c4508a99022b42b4509562294a145192145612d20d6b88a316136414664aa209717e325611b254ca28e21612644d8aa9654d4d4a421521525844ea3a2a264a620bf2e6be8990bd25c4688eb522ac6485596f64c5bd5130473)
(br 176
(k 8 21 0xa1050896ada274a517a4a44d452a62b284c8e62ca3a864856aca194ca96d5f42b4b2856936c4826c684a9932365652b2242648661b213f294a1aa64cca8aee0b9aaa229750c98c995a15abe87507128445099615652445f43245289a95d25a514990a55d40e6478be2289b02292d594411474cc1794fc45266bb81e1220cc15a5289b31a14ab68478a11025eaca022952364a8aca32473084578aa94b2de4d4989270b5a8a152a5850b129585297709b51439a9e04f5954312d04ba4ea1aa62a62caa787712e578ae2b21cc265290991794a52d09a2622849d05dc9d28a9a8ea04e95a1cc991823685a8912b21b49689d0ea3645d03993a26c5684cc912a4244328811525097a3d861d330388a551cce98f4ac5fcc098f62cbd89aa5a5dc15251db725a274c79812b2575730675472ee5a4bcaa2a982d4bd9696744e98b12b51451d3352d1d)
(k 8 16 0x1711c48f1226bc908590b89262b2bc8b8a5259456aa227ac5811e9eade3122e2488c12ca9482ad4f484a8b260908b2528af1451890472f45591e62cc90493645681b54527a574c15f419227a6099d23c54d5108f16475023cbd26a4888d0912a46484d8a31563485d4c49920f66095e628304912ee177324949655455512111e0af624605650c111a488969335dd35057b5e6849e9773240af124389923484c8d0a8a23453d930ae24ebb881135274a997a16a11e12ed0a8a12d49c95aa625a4cc9aaee08a2b4608992aca52841322b52714a5a4b895d1772425a4a895d1924f5530bf4cc4f5311654d4a58b28af06a2ca4c4aeaf20e2c388d16b3244c4690bd2d6908ac8c918124eb595d2d2595ad1810995949893a262cd82853154d450a592224e4b85c54b13d2fc490608c949d7d0c95545f460a8a54c5c426d273021af2bc4d89337ea59311533045f0712a6595514a543))))
(br 148
(br 146
(k 7 15 0xee5a80ba4396a598410ad08d16a598a4a3a23c910bb8c24e83d90205996a25c912a25e831ebb902234598af23a17a23c2285e9472864f4ba8695e42341ecad2cc524a396147450cbf244302bb947544a903505197a0d64a93d08d2b42251d6842644f17950cc10ab2a211e3784890221cd9)
(br 90
(k 7 15 0x870c11652aa488a3b024c4ca8f614b5e553096932ae8264968c91ecaf151060aaa2294a0af2a22a4651772a2292c99224c45e8a5474132488d918211e2345ec998f6122a98b79272bca38be2c2604a38c115e1332447b64c132ac94714a34857aa2a18ac8c99222ba60953048b1a54c2952d5442944518d43c5444c8d214330434a7ab58488608913524c55304eac2c98608df8a517c8d09d11a8784c9311a51b)
(k 8 17 0x3089d17710f11443c2cd5d31a2e2968a21651bcae83a17a5ac3706131eaa8578958d22e24e91a548b29433642a4b596114c12b2a5472a25751d161286c48b08518bb0712f4244ab06b2bc6f16615ea189d055892234c083788f23a5fc5994306aa885440915545d2864f4711bc308be5498914326656a9e065234479312860d4bb98215d1e4558a8895a66479950a5a662786b1470c0aba329352ca4b44aaf22960beaeaa611e13a5987715f54d4f08105924456452ae2304a988a8c1102645a91a92fa5845f4c10e20e843835b160bda92a598b256584b35444dd0f16112228e8787110f304305535e56b15d0b089162cb325654ca785988d70414aae8489823025dcb28892e2254528c14f42452d5e42cc574696bd1b07b15a0ad1e49d0a8a6ea98a98de1651dc9702faa65443b91a15a2a2a9848966348528bd1822ec4b86f2a65444f50c99)))
(k 8 17 0x15254c6c85586b29e1c55118a2ee264a58bb89954c2ad331a15142cc9d28467cb489ba6654cc11774c453c4dca9ae2644c0855a62545790491320ee5a4bb81852d18f52ca98dece8a29694e44dc559662f61acb49513263266142f539264515895e4744c485e4bd1524c8c1166ae851ca9a72c593114f09d2e6514a897957c9c95d17b5dc2baa7a562fa13a878ab14b4ac1c4a10dba729a95d0532fd474cc23c5493318752c438bb02cc8f294c783090e11e2ba528bd2246247108708f1ad375b4028878372ba4e838899039174950b3142578ba85d46112e574c787521c63c1c89d284184bc875099284af03b06490e338991c4652d56104896a11e52ca91b23142f21222f49d5844c8ab11a1a4a10912c221cc10a3956578548c11cc5859909f8a489aa96489590734cca395621c4cd6162c56416aaea8e21eaf8450751bc468194a1055244629612645cc438912f408724c8f156608d951525))))
(br 98
(br 136
(br 85
(k 8 16 0x568cd0e619a474c106093613223c91a3a099474368fa2bc284cd1942846ac3381cc418b210663afe4c89b11ec1822e6089ec48328d183987f16a3284f4742a4a30ce0e6224ad04f6246907303995a2a45a89eb282b4a10652642b4c108b93e2b9830e40fa13c4b93228c3f8998ad23a6084c95215228a28a0fd3f264cd04e8511829994204d4cc164a126c136a497f19b20caf17914211e3045f8b61324e8b318b23a54a4a2ca0da28d790479821a45789913314c5b13a8b82247d13a264608ad2d47b)
(k 8 23 0x4e8a28d61ec132b588f2662fd3718e13e0fa99a3611e4dc8d89d08f09d12513a31ca283723cbd0c24dc8d8bb8c78f69982f46f06945ca30d5a862980de4e8f61843a85318e57845d4326e53c9285910e102c48d593e26e5e82056f14b31c8daee5694217a4c81fca10f61944098212203488163c2d93e027b1e3d922275330ba0de5182445491e5f42d89d494174c117d45cbf26c21c46ca92d428c05b1224083d8ba0f64c9365689b8a30c927426cc72bc204ad94b2fc5a90607b2442648f11212d1a4a905a84a8a923d2d14625a4c82d54b47427c09ea29320e65197a6485a8991124dc5689b87b091a96399224180d246d4b26a23c910fe1b43e805b5dca595a474a78631444f85d20c4d8bd1521949d01eca5a4a09a94b14b514731ec51862d452364785193a999220f65484896a5f82e88331cb3))
(k 8 20 0x1424e4609322729a8a48ad97aa1817a17a2994215256a4a15e608ac8bd08d28c548c12649b0a1099564ab05e9326485089929618453c999820a903a8bd2843090f26c4c8c110611e28c735bc5785cc1bcbd16a20c8f0c2544488af1321cd4505194263a4a0114cd06716c3d89d494648a32843049c95e5940c231c51932969312ad1d04697a17a12254a3a1329c892a6a4b45784c99259824a0a318e27c56a4a274bd26c0c726cbd16c2b4518f610228c832840a31bca14744945e8a313a4c8c905793626aa198223a0c795e2f53502d8bc97aa284781297a638cda420692f44088f274a11524d8c94e44742852509991d2e6509253340a15152b564b287d02bac4b1e595352bc649568b91b))
(br 95
(br 136
(br 142
(k 7 16 0x28a5842cd4b126123244be8beb3628c23d451da17a298c126c0fa0cc76ab660c49b160b0a9653c2f55d0bd2d48f04f96653d5b0a664c0a63b45aab65189609b52c5a8a34dc2745a48f26e64c5a8479465d804563d250c11f45d8b523c9b8f607d1224795f07d13a2989894728c574af8f61461f41ecc91b2bc84e87d4942ba3ea463b4ab)
(br 79
(k 7 23 0x28e9283d88f1f48d8124478f645c2b8a13345592219c19c9507325c4e81c4611da1f44189b2941ecbb046d4b1c49687b12e2542cca12d41ec4e8ab20417a1f4559221363d91217a5181f4a30ee18c39850c9b2623352903e93606926c8d922478a48408750cd4a476b1e28c7b0478571f4769761425945d96d26a9b89d07d13a2ca9b9565483e8a90910a62a4cd13a45c1c4bb05328cc90731565688b86492a494448b50a52b4c1)
(br 178
(k 8 17 0x5d94f0519520b315654a665e41f4c91333656d07d15204d952ae8ad0ee0fa598e25e425cd91922782665987f0de5ec2858f2a47b02cca11f456c1545484dcb30d22044995a3d82b59315223c51956171152c9a3626d332441145754911b059ab615228c648f646cbf89395628848b120c2a3a6629e4cc0f69992628c6f0a78d91f40fa4dc514cc1bca315d6b0ad048936548ab09123c2acad9b205b3645283895251828c5595a5143a8f68b8478a1122093244ad0488f611481091274274a52d449ced)
(br 187
(k 7 17 0x2963493a266b084e823c1bca315c3e9420a523ccd04891e2c25195250c609360c79524d818c4d97a5982789313634a520a928c0e659833419a9a97152c9392d2f6599221466089a992948316488b50510d2549662848f18f56c4fc5757b31e20d6f14b25224c998a326c7b)
(k 8 22 0x1291a32965ecb5a8a09515ad183a952ae8d18bd45c0b6608c90e60e6548584ab25207d3354514545c911444d89f826c5158f574491462be4896b2e25ed6f16f16f5742cc5197a5a8a296125251ca58558be8fa2f5170c106f28c3f83e94225428cbd57428c5d8b311e5a8c95547682b4a112a2d408ca508113c2848905991e28c2fac78b328a5bc3885586f4a4ad2362d49112d16d28c23cc699a6489b0ad08108b94618cc79120e4388b312a3e81148912a3a92d11b2f41a48b8ad17a1f44a87533411e928448a117962c334bc8723e82ac891bc910490812444796a0912b4684cd07d3043045a8ba1223a8c224a2d42ac518b53041250e42f931244ad013c912aca18bb17a24a5999a948398509222f4244b3146648ed1ed89)))))
(k 8 22 0x284810e62ca5294917a25a9482a47b14a4b404654813a5dcb093654c3d91d1612a4bd25a8ba721029494622e2a41365095914a4a4a32244a491039a3a4a4d90cd2fa36415d2f4468ab284a31352a4114564302669424785096a0a914619a4991e1f426c731665e8be9b28e813628ca58b3674a10668912845585093528c28d7d6045154948c1a44ccbd1b223463c810af9491b22cc8e952234204b512b2744494694809659a5258450cc497d3649185e94256a4a13945c999922ba5e4b58911361844793729e2d40558faa795d316142478b508f15646a3a24a63c9b85b2c29488e992a484a47d364494b082447507d12254c6491a508a506c92694a2e6083b8cd12d1a4928469921c421e548695940e210f27c9b2a4598b52f453cba9264c40e2499533046ca3617a0fa26a5095a4b4ed))
(br 96
(k 1 0 0x0)
(br 89
(br 118
(k 6 18 0x3d899325350b49424b4a995f16aa593312d53d1b0995245945bc8d95b27e53cb09472662f4a99232849484ea922a4ad09aa36087284bd1065189284fc7b2ac8d8b511b4b452c5587b4c511)
(br 136
(br 90
(k 8 20 0x1312b26245dcbd26e31c2f49f0651b222450a5a2ee3688d8c72465149b88f09927cad06a52d25423c7108f2b463aca12a2642e8ad28613a1ec710ad59413e5549d1a42652d0690a58d256852c8d955274c49776749282d0710b293a27c4f1742544791b1122b44c87f4b41121c47b0d65ea4e0690c72361c95a27c0e4594998a5a8e49c0e4ad07146d9d2746103495a0692b47b2a49109d07b0a587e488389764781849119c34862cab64c51a3a11d1ec28c249421e4448911560d22ca508912b4048a52248f60d28d83d8ea2aca907f2f464813c2d8f63183a82922e9520743a8f627c8f09f14203b5949485d1a417454a3a1425e82544e8f66c85e992388fa2aa6241c4569431464f91d0518b606d1c450839124296a38c58df9222855f1474dc66c4f9375ac9d1ec6395e046c9d2a22ec9f674ae8aeaca4b48e9b530a11e3e88e94228ca5)
(br 62
(k 8 26 0x13e1c9223645d83d87120c3645b0ca0793647f0c62544d84c8710ae1e41e49f0d21062d8d90fe26cad03c93223c3189b0b65286c9121261e43a99a00a2ae9654cc92899a6a1142d89b1ec9d0fe21c4f8b293207e328bd1230fe4dc3188728c3385745e95f15d52c4f95a264275270b295a5da361261c4338be82da6a28a34828a362f49b89b1eccd0aea365294209e26e26e274bb8ea5091d2a4122c487904887223cad1522643f8266c58f61e4264690a92856509127c12c47a3a0992a4a52ac27e2f4711762bc1ec8e83994b2445d97b2364c8a931a36449c1b4cd0ba12c19a1cc9b8f646c3907311e20c94848a6e388668b61291ec9b95e08f18cab1b20ab68ca94ccc9)
(k 8 22 0x4f86688f0f22b84492d19a648329560892446904d8d21225288913e3645495a0be09d284558ac93f19a2895a104328590e21d43c81445654b66c23cab2ee5482b432952448d903b27e648f60c952c23c8314264c6ec6c99308f2a47b09b11e69ca39568e81424a47b2444d81ecad8731364888a21c0f6c495627c1ec15b3760dcb59432747b13e5083d8692ac4a88f0ba08a3899a1d41224e84e99a5e83f86913e2ac5e9120d24741ecab3641443168e95654a4a1460751a447ab220c51411cab1460ce1f88f4744a43c8a95dc1564a8f60731e46506d0f22ca5d94216d274948651425444497a1422449f09f0c75dcb289113514533e4d46d1c453c2ed472961ac55a3a18e2451b0a32a4c907103c98e0a58f65446391b0e4915dc348b6aca26c26e3d8791762ca8d8892841a44193e059d452da1e49695d0d21cd9b1ec245652ac17ca92b499)))
(br 142
(k 7 14 0x1450a128c5581925198ea88aea620a30692a5490ee24c668468512f40692f43d94664c2d49d1565089a9b29282bc5196a132338ab19a14613a5e92519a9c8494992a428c6387d26264ac20b0a66284a88c7156494488a907b5242445e96a4cb4e0fe15616aa483897a4b4ba932152488d91464c48f)
(k 8 19 0x5e8468e631c990264a12f4389ad26a6252519a29426a1225e8a109112c5a8bb264528a88136639452645a89d17a50aba0a10a198926448b02ac98f2e208923535494ad04c91a294a90bd3242344983896a0f62a429e648969612d4913020a94b57115d16a3893146c4c4a30468af1260695ac6b0f629e419222ec1369996b1c42442bc712d44b4a486fc2342a4b519296896acaac89a8691544b43244707226c549264883b8e228a11c1994b17643c5a97a8d88a8b50551065649117a1c5510bd0d215e1224dc9197aa185128c9914b0f614a8d9b215217a2d4548e21522880da48c1c54726a5e8610ca24c13cb51562a4990568a9524264b51a4910b592b13a2a45a90f1264c8548f628caf0184ab26a488872c21f45a9b292a5217a4d45589a8a54842b4ae8bd0990ce5294224a5489a8bd32539))))
(k 7 18 0x4844a51b0811221528d97a14b46c13aa396102645726c51852d1b1ed3509b2ec919532f428e5e8a32a6548a52841425692d24246cab051ca149411e2ec8d893284bd33421c4c96a3162962ad3f23a48c5dd7d2c22961465da5a46c2a425cbd4a424c5da62888b595b26657c4f49aaa653cc9))))))))
(br 136
(br 100
(br 104
(k 4 8 0x2e6a595b4b44b4a50b31f45a4b993a2e64d537)
(br 116
(k 5 10 0x25a0e226a2bc8da9e2cc62aca18a49d7707126a3d8b1)
(br 98
(br 101
(k 7 13 0x52c8727e8e82d4c48f608f2d458d334742968ea9e12d14f1f51d4d48909ca3a26aa794511d29ec293110414653c9d18546d7717d28a08f2d4578731664889b8b35b4b3aca1392364dc2d4891428e96515209e55ae603d08f2aca2a3a554515851331a42744cca91ec8b8349371565154f19428a1cc57c0f53b28e55a3a2f613d6509746c53)
(k 8 20 0x4884c8a953c46c4dc4787b0b611b2fd452453304f8fa4cc46c8f02da665f829e4c86146c46c8f5f48504f8fa5781ac850c282158b1350e4bf29e275332461b4a28971f4579562f21855a41548d9451522bd5f023639abe4283995252447ae69994f14c26407d0e61b4852ac4789d2620732ad451229990603d84297ec988f4ccb58c9a9e29e2b8214732c40f623d3309d4fc691bc46c55855b0a296b996a29e07359c53ca291b4cc5313f16646c4f8236298e6195730f60ca2cc9126426414c4cae653c53cb35ac1663984f86314c4891209d8a64fc732fc2a4b528c0d64780dc8516a2742d897132051aaa4b4530691acaf2ad17))
(br 101
(k 7 12 0x15529a4cc690f615153d1d0710a545c60c8b8fa2d41947b0a193a1270d2b28a79335b47d0692daa689991b62549055aa28e92a0fa26617e2b84e8998ae3e810561265651270a94cc5f8f62caaa8548998711f46904b5352be0fa54a9e1524d5334741a4a2a2e5084392d03a857535330531124e831ab292d4cc18d791f459446ca916a224aa94d1a45551701dc7d1a92fca930e284bc88947531)
(k 8 19 0x8512726424e2a4b489953c28a2f28e8910fa4c8e2a48a88752365a41f4156514a584487d2141ed4318c194a911b26e31c715845194224e13ea49321651f450c50882224950b2a6ec2a660c60e446c7123a2253107155450c134968bd071474890fa08949c194712540ca989525a8a88488fa4ec2a42f24a91b17637a9212a3886108f0912ac598a32840a30cd155612969a8524852522744787306f0530faa492a0792924a946548a495f2621669ba4e2624a49b8284b31ec24c73059a364a8939060f6518e21421491f4630e24c4519129985585588f0e2262498a327c4a4a585193a1a57715516d2ecb145cbf)))))
(br 95
(br 72
(br 146
(k 8 17 0x3483493e4d87710632c162be8508552b46695611e408658ab10213c5880d22291e4f8772a456c6594b0cb0ad88a479521525585985495658855a92b081c9b217d136314692c22ac4485193e0ca6c93a15f51c19466a665bc2157d0ad0a68cd694651b20a41945103917a5a97d52c0e222ea6b4ab48998cd5c450c2d54b48d290568b319ab894b16a28409b2cc4e93b1569187b2c417a3349b13a5b42252714609b524c507d1549f08f1462ac6583d8fe24652411571142598508e20bd225216240de16693b1216a3882a93e3142749b16b2c40e64d8a314952c55a46348d951417d57c5093a54412323c3387b5bd4b0a8a46136a58d95145bcb5171584364548b32ad1d02a8449364f8d90d21fcd5)
(br 139
(k 6 17 0x54a5a0a6a96939350a14b41c8a18fe2a4ad056a964a98505f2fa284564bd0bd1f41fca59272b42b4a95542c4285615e41274fcaaa5a274b696928e4eca298b0a94d451523252136a1a62136274c5)
(br 90
(k 7 16 0x13e9388d8fe11d1292624f8e20e2548478670a91247b0a92b4b30970971fd3b0970e209f1c45684983f1ed2716c354478a10d210c23c25a7e0d22d81fc409524a43492e27e13854b1e0d513a3f9a313c11ec58ee0fe0d25685f0ee1f44492665846c691451523d98a07f24c83)
(k 8 15 0x5682b53f50cbc89a82b8558f60aa6a8712b4bc8a392a3e8328ac8585592523f896872524548712b4bc8c223a5340de548cd0a919a56a5a1aa3882256925a148335691440e4df8fa49c13e668379361d426d3b1e5310c495957c1565493f28a3353107d5242f6988c79375245ec499960262cc56956a58528bd26abc8225372be2745fcbb93f0a957d651652ee9a91d0ad2965a45dca919a96ac250844850a3652450c23c6092d1145187d1062d615a3e9661361f51b4dc127224b308dab213abc844b0a30866ad213a378a309f27e61c939775257d3141841660faca2c42ac3e8de06f0d2545bf34a5955514907d07c1c856ac25548909686f2aad291d09094d1bc3e837a5a474392546944dc6f16d1f4c50b28568d2474525691453146f2fab881bd7713714519b594bb8de9f8569662ca3e8a4a3a23624c772854f))))
(br 108
(k 6 13 0x2ac379510b314514550c6aabe928a58b217a45c8f1256142b5611435e424a3b48d8d23545eaaa12516c555292c2316658929273542b56513946c12d1d1f42dea58b124e45c99852d290ae4747d30659531)
(br 96
(k 8 21 0x329362ac6a84f84794326c658d522e398558948d50b49aa32d3116d5148d93624a1562949f8fa45d351352b426c3e86710646cc516c2ac3145b1524cc5285499a14aa684a0ca0c563c7d29a184bd8112be8c24743ea6624a8b8509da248658508f65a89882782794511b16c7b1aa3e85694a0fe354b794523645d8312913163ced09b3063b54d13924e5148dadaaa81361fd5d114a89270c64fc13c2f14609b262ae93523aa28aead626209e8e87b2d63145b15929a27650ca2a622fa2620a914d1b63cbc98a0fa94a6611d5f49488e99a2523e82d9aa31e354354a11316a494949515250b693e28a6a9773b423609e4fc931f4b557c262a28a684d96d02298a50ca896d12569494495791455ec27c9f9460e626c519da1624746a8fe034b1e28d89179354328fa2d5230c51554941daaf9362948b91d2462d52108e96d2aa3e8518af92927252c475592d298866850936628b5a9218a58a6635537)
(br 88
(k 7 23 0x4b45152504a83d8a699899a9e12523c7f069053134710548a616d152185250b21c4194530651bc8f0f20a6408952740ae5484aa8a4a462a2e14f1fc1e4228712c28b92e3549b02d8d526c8310a13628a48426d2d1429284d88f0f64a5172ec2a40c21649529e0f68b8ad09f22eaa8b304f8a94ccc51123989891707324a53d550812b41cc4298a23c508771bcab0bb05081a15a59ada528b5)
(br 80
(br 102
(k 7 15 0x29210227479131079525451490a41aa999370e4184a48b209f4cc27d4914ab483fa4a45c0e227d4914927445d3912513ebc9260371e45245283f8d22a252d3916c2044ccd527409e3793f18a4d41a5494dcab05a52517b53c8b8e215423c9b2ec0bd46c7b08123c0a69b9565483488d8f6494568ab0711564e84f8ce214b3)
(k 8 17 0xa913a13a0b091b156998ea2ca27c812a45303892511e548851841241ec4f8a62241c46110225cbd09d04e89e31413a5eb369987912528c5d8de0c50de2be92a3a184242b792d0bd5844083493f0bd5f5255dcb285e966a784e84789d2f4a286945c2a4ed0908c7a663189f1da6a8499770e22ac26e2cd3313a0754dc8d8fe1361d4ab11b156519520f6a285589d1445140fcab136768b08ad0a91c42b5370b60e22a49d2f2152ac854a7225c8103d9525243c91d0a21960ca8d89b9023484d51d24e0711a43caca4e96a13713e5488d8fe1e4a288e96a24c5988d9465e83484d84f1e43f8cb12627c5a9aa3e81fca58cb126196348971761183124287f1aa44826c851da1a55913725c354b513c4c44d89711d2ec8ba721562cc4986f17645c5a8f22f4a5))
(br 90
(k 5 10 0x5189246c09f146af8fa314810c611225ccb09b97632c8f04a8fa23cb3)
(br 153
(k 8 15 0x13128623c969490854dc474c526c14645c9faee306b2937137474cb09b93618c5184dad656c57d3b23a04d93e25ab2a62262a1ac2298a5b1613113b27ca4936136bd89d83b28c3ba3609da36314949254b41bc26e9889698a4d88f1490e66584a99ad284b4a6a6e14626d5f125584ad98b0cd25a8db2224a52432d370fa62cb0a962522365249b26e26252427d371a41a42316122e658cd0eeb48f61020ac25ad484a8ea0f666a625846c52516918a1f5490a498a5949d2ac13608a2b43e8d23164a8890ee0fa428f625a1849b8ea294b3)
(k 7 17 0x98a4a1f41ecb331624a1bd290628de0d23e9564dc1369d83711206e4a92d0ab0bb27494a4a25215f2923eaba2545312561c24a1947d286a78969495ac4dc5998a27e15f4749886924a6583e9662523d83e9563fad212d2463f85847f5d4c58c545c123194494bd156b78b3092abe5556115507d4b4988bd272948ba92945c4ecb494f46c5949f8bd1669b8b694f294a30b311d58425a3fa52274ed))))))))
(br 90
(br 104
(k 5 9 0x12d09d09d4a4bb07727c50c651aa31c13a2a5290874dc4a4a507131cb30328fa294a3)
(br 101
(br 106
(k 4 11 0x127152274b18770fe0fe3e92621c558af)
(br 142
(k 6 12 0x6a47f5244a92d2a2142928bc84ba6e2b20faa4899262a598a0974d412e574a14b4a5ac22963885d835a6e23c11e2aca78a126ea589bb5648846d4b57c4c52d07d294a9)
(k 8 20 0x29e09a555610ee0de15e408872b4244c51312942a41271f52d2ba1525e9120bc62caa86d25a1c47707d0912acad17d14b0de1d4558932444c82e83e9020725595a18a18c5086d19457c4c8b31762f8ba8c11b21b44c8711dd9b12525a55452c7d0da264244c56b407f1e4ad1b22a42ac9905e12d4c4775941dc12615244abe3147d03f922568650da2645508113a2841fc991b20652844c9125784e877312312478ad0ca438968c291e0894a47d05f5842b447922bb8f624a1f4262a5846d4b14b494aeaee62452d372242caa58b78a9494a6937312a78a582e87d236bb8a6a6e2aa24432b362aa314489650e24e8aab12b982749393109d10e1d8811c45555124a24e5dc378285274dc7f08123654852c9110e26e19466c9d2bc8d8a3156628bb91b25215d2a2bbafa122a68cd82457d1529294d52c29aaa99d2ba2ad651654dc082d487133a314c894b127524555656355f2b469)))
(br 82
(k 4 10 0x11e08f1122649130a53cc19662623e8bd)
(k 8 21 0x8f0359aa13b10e6a86ca964a4b09312b48d88d91e2624a92612e46ca30931f4244ab0872ec13e3d8991465dc1ec8f11d2ec6c8a59372a41943483d9522484b44d4891ec5dc8e94919418c3f83d9529b83d91d2f4aaa36092364a786517a2252907f31c194548ad1560d21c4548f623c23c558871745e81c55f3641c49f1f41a49489907d28623c4a86509e53c2389915a0760f62782581ed6727e20c4f95f13cbba864743e94f1c54b0ab0d23f84483f95a2643291d0238f6478349562969188e83295a9b9520d20989472743e8afa5a2f47b30abb96529e2643283d87f07b2a4c483d956568264c28e24fa4e4896608905b29628a364318f6122948ca142092a86388d90fe284449550a1a5218c9093166c7b23a4e83598e5993b15657814b274328c71a40695dc8d94526e3d91d1da1d48907b6140d230a9e4883488f2a41f42b48f132558448328328d21245588f2a44e8af28cc5))))
(br 145
(br 80
(k 8 20 0x18a10a2c4314bd1824d8af14a1b45b4cd30e13615e5995a136748b78b7a8a1562cc26d672c42a4dd855ae64f8549d204798a2ad7318e52d1d0c511d2ac638314c71262ec9f65d250e91625e41732ac5682c94326cc54946f0ad1454955d05589b2ccdd9731f4272a482ed4327e638568a32042dea5a4a24a32937344136928933541566a84891e1665686a91d1944089d1452f4629da0bd0b115e2743584daca28a668a62441f84ea861622ac830970d22a45589128cc504d98250c35883053063afa242a296f1824d8568d61364198a1c49f1262ed17)
(br 65
(k 7 23 0xa194b244b31023044c8552b52522e49c4d84c827e3357325a9288f0ca559850559322fe4f93623a378910acae626c28c5b4ab494b109b2bc23c31c9b1465684c8c11f42862bcc11462743e82c49b245170a30992c4b331450c2b4529323055d05198235413f3149d8a52644d891296354ab0ad2cced13915d5242daa1a6e4949685a44f0ca948a6a422866a9a21620b156c9d92913a31ca5a4a1bc6687d15a294e9)
(k 8 19 0x518b99526298515a1a44c82c45188ba7262a8a1369489313a4dc5d81cc5a4a49aa474c11622a48b8990b103e88914a2546123c24a5489d0fa5944f8a526426c19cb124e264ad0a53b4b30991663b426c650de1321322243289f1f44d91e1120ae16c4b41ccc719a4293210a478594992045145152514545c691451dac4833463a2e1cc18e5a4995ac214b6a4a2bcb1039ade548a608f0995fd1d15a15ab58813120c1214448ed0fa4f87e23a1940531cc8515e4f96506522e589466295617a494514b7892ab652cb10cd1f426cbb3a4132569310970d526ced1d23c8d1)))
(br 150
(br 80
(br 116
(k 6 10 0xd211e4c8318b29321fcc70fa29e4085753b2424dd1b0bd06399a1945e9322363eaf2296204478c70fa2ca9b9215ac31d25)
(br 104
(k 6 14 0xa181e561204ae82ed4331c5e5351431525753315d4e49386d4584ad4dd3f2b613609b31cb090209e598a952c4dc5785198e328d5)
(br 101
(k 7 16 0x10227e46d831225b4072a786306310e14a2f579242408a7a6e2b88d88719415c4c8bb23c2646bd6d5142945495629e12e8d84b91e2a4328ab1221983ea4a0ca25c488ab099314288409520ab2a47509b0fa244bd1ec4dc0b32a53314ab082cca91f49c8448a929e6285eaf217a314479328e8489271672a4d5)
(k 8 18 0x1251334c4ad17615a3c85d9522c24c85daf24e423aa79610f6075162428545611ec2a42a42b56129e30a6e998bea4a0fa228b48ab1253345da8a13615a9b8ab2642aced1450450f63e8ed076abe4e49b93328c2ba2a47d162568238a32651b09931cb31170cd10a2964e43d9272768b945236b684849927231c1fc9b97910a184cd1522bcab0a2a9626410aa59565a42ac4dcaf64c0f6bc99a26e114a94cc2b28b89994329661ca9272988478ab28a2a55516f09b29e9b89b88f26411eb7a2e09b2bc66887514338c71bc7682245bd770891ec31c590af1a49b1529289c81bc41936b787b28a46c1624c8319529b8ab02da72114af0b11562bd2110e12e4e46728cc5))))
(br 104
(k 1 0 0x0)
(br 75
(k 7 24 0x5b49b272146a28990ed46c5ac4fa6e26e3d84485a43d8b613f16c7d0fe0c4278cd14d51447921264334811972a45789c8a926cab0811321329b906628bb12609395a122548f62f45284c49caca1e4450c52c21f43b8b383db0a5e4b08a50ee2a447aca2de929ad264448314bd11b2b577045152225890399322f454a3a658d912526e49c9a89b0c64fc26e5e89b5e44944fc5b574e9)
(k 8 22 0x19a598495312a413b27e52d3322e9883c8f62049299612a2a4d50b32644d4b284cad645c5181f42645d0fe48834912598b39aa27cad0564b32a249cad2aa1669285992a45c4c96214618e0d2224a314c598cd11e1844d89f87b13e13e5183d8ca2243089b03118527c07b5e49f13713ccc91b16699846d331661f42c99926e2d82ba42428a794509e1944d88909f93e42b2e0d2214668ce27e53c9295a0cd19f15a564b4afa515711461f47f0ad19a26c8d85bd8326646c9f8a7ad62998e4c86149f1021644a89988126caf031cad0c726ca79690a61125193218418e4c88f09928c6f0391f539051ade1469b8cb9371fc99952628d9))))
(br 155
(br 104
(k 3 5 0x9381ecad1764d549)
(br 80
(k 8 18 0x5e8b7a3a5b4668a18cbab26288e85251d08e8bd524348fa554cb0b32642ccad0418ab28ea496d2ca23a6386924e05598e8e86517a4c98a18a23a315592c432cd553c59426cc52361aa3154f0852cc3e84ca4eb593109b1a90b0834aca308a9161264ad0a195a1f8a4a8e2ca34a514ac9756a43e8a34c45948da9e598b9804c95aa492127edd9790614c5652b2152b9936628152598a3ace569751655f49f8bd8b32423549f93a2c6df8568d50512a42a4c56b45e9960b4a9e5e5591311443e8a913f6ecd49611455ec4fca294b15f53cb69668ea660fe49c4754f1622a4e9)
(k 8 24 0x1f51d18a2ec0ca1624485e9d2bc9320ad57cb68569664d41f44ccb891d2645b54f314315310b311e07223ab498a28a19a4e4171474598ad2ca535835f58532215a2ca62a4e2d2af80c710ac286929e4c96531410a599622a56d4cc16947499965314528d51022c4314b35e45b4afa621e81f45685693259858af20731368e951023c9f5cc535851621f457c3d28a49d330a34d41528ea9e628d5194ab02cd4f09923a0692642cd6d53c5498a0532a5312ac510ab09132c6a93b2522cc74aaa2ca31453415a18f315495344a8cb4cc6a9350c514507b1621e9651292721db0a18a31d6f1aabe819a4c98a2895628a74819655827d45314749323547d02ca629796943e9972c24d4ab1aa3a569049c992ac2ccb11aa3a54f13b5556b05882144f96223c3ea66244c51760fa5982244cca318f53c1ecad2be2ccbd98a2429d8bb1364c8e920c0fa0612ccad0b2a66658548244ad2cc992ac2ac8316b3a479)))
(k 8 22 0x65d3124a509290a12ec1aa4a49c93123a46c99897304588af18e4d81ed2954429a56a4e15a4a88f1590b12643e831c9913a0f61a49119a2b24cc4c91b2c49b07b28a4fc989da59819a3e9661bc2a9174d40992540a47d0aea660c29898d194584790ed5541ccd92cc1847694254865cad2aa53c2b56507b030b1e4889513a15a4c81a49d18223c5794213a52859cc127e4cc48a3a4d8304509363644a88e0613046c8c623a2da19b124525971ec4ed1d29ab484d4989492768e922142b28d92a427424579354514489550cb8bca4a3d94f66c19d331170568b62cd330b35158909d3552732c22406f2dec494f14d4fd2517117d16d1d09946d6908d8e67691704ca4a45c26c2fab591b2648b8cb27427c970a112e588474cb2bc2ce63d2515545c76982a284946722e4c48d98e07d16745d7d17d292a283e88b99a21458852461304ad0568ce26cc74ccc5)))))))
(br 118
(k 8 20 0x2362d65f84484c44a4bf1424cd4b4eca8a4a14b22494a460fab98bd16a4544b4284b51252fd210948a59892a6534ab0ab1552869496112954cbf0ab35457c5184693621cb4a422d4c125aa484a52317a2844b4b52640ab4a53b24224a16a9094248821c6089da7a57c4745a4969560ab2255f16a305310b52425d852ca695623c4b4b32be948255291824ec50aaa08548425a4f4852962d45e96662a36524c901825f8852be52c55a920fe4cc7712224c224bd09127a9684a9929491d16a284a902847b49414623455a522a28e97e0399569494723a50cb30732f4152949922d4d9)
(br 116
(br 104
(k 1 1 0x8d)
(br 144
(k 7 18 0x14215e6a843c4e893534a393512504c8e68787909957c2355509b48c4d4a992325c50af24dc5297a374648c115a1ba1ba96828a0b68795a4a473122324244b314228c4d85e92b0c95a42b495a5a26c324a12bc2bcd50c90d2529323056b)
(br 146
(k 8 17 0xa48a897a13b28cc711d1bc334bb16720d2314d2bc28c8d95211a5144ec9496f28a2b628a4e49b2f45d89d96f20c5349fa5a9196213b2b25352326a47416291858ace53c5d8a610637ad20cd05b49d26cb10c754454a462728e831cbd2929a91b28413b48d45142af8166588cd48c3789d1762f45482ccb489148ca112e142c6a960b4837946b793505e91a1ccc714917a3354548c4d54b252aa82f420c20c4ea465894714b4742bc6f5141062355b0d663857d1d46c2352943c14623cb10a15cc5447710a33426cad92b09b256b98c4a76474af18113215e309661895140e658aa24e44691d2f41322f5594b4dd)
(br 76
(k 8 18 0x5745a4b10c221eac8448b895d564a1122135284a290f0b13756124626e2b2588919596043545e8a918a1521365088d1915a42a45d2c52d08d14548d7108d942b089185897d4ec5653709b5c4b094543c2c24d95b2366eaf21452c42044884f92e57446cc71469691d15d1366e89393a21e1baa899a0912bca789b2940c91552d2ba1929b9231362c4bb08d1ba2449b851c8d0af26d0f246568136468972b421e399620b12a24d9ba08d1623998e28c528cb12d1ba598389772a664ad69488e8b12de4a44089d02c29a95a0c72bcd514607a589424a46049108d0c391a9a95f5445846a92912260479050ade91a5a2462b4830530ca2bc2bc7b11a12a19453d6d2cc6289d324694439231965e4518579924b85692d2a63145751d2be58cb389d92d2da204b395f13a9196112952c4a5470d550c5753f43d15)
(k 7 16 0x12b12952c9a81a45684d9aa1365e942604a88204ad0fe31c4488f19625451a520af4a4c94b45f4325652e258415e46a526246aaaa0a14745da6e18a28c649ba2b253c53c25c4895a2944e8bb030aa23350f09d32460a5226217a3150f15d304bc8910a90bb0c712b6355d06f46d371262944dd4b0c726e878639374e4a147417a8e9ba48c7d)))))
(br 138
(br 104
(k 7 16 0x8502c55350cc4a9217d54cb48c113a9c9250518ad15232d3506926a9b8a989a8c150cb5a464944e44e44e9612c57109d05989b0ea9a9651221a4c75246a94209d1394dccb139171246a9840a6e26e6589d2be5184b5432e60829c937524c913514a59427a3995f15131cc91aa14256a420830910d2a48a196b29ab28ae8ad29a42a464ec2444e42b467cd59461fd4320cb0a5a122294cb4a42b4dd)
(br 174
(k 7 15 0xb30dd169494990dd114298ac97e1064c423cbf1bd2918a50c0b0b725f425c5faaa2c2a5a523e92318e11a6289930411b1f44c80fa4ba6e2cc1f50f17e564ad14b37426e6590f1023046ea62949230ac99f31a256879bd4a4c494d1aa929520fa1e4a1)
(k 8 19 0x6485445f85098a649611622cc6ea7246d1d0c730456858854a86126152334ad1ba5f815e54aaa6584a94d09546c58a9211a2921964e53723a608811564b41826592217a6e8fa1555449c8dd2c2294b34a4474d50ad1424d448d3d0b1314a3858a7658465891af253c3145992347428459a1e05591a25451871152a490f2f214f4e4408b10b15ac5e459a8613c639ba2922c24b88d1565e4cb242948908628810a31c5390dd2843751b1262460eea892129a07748d4325259853d1d32cc902925656b4e44e4a123a32cc52be52c3150f2523241423146aa6ea79824c93102bc9c9515c4a692d2c4659491322f45a42ed5f122292518bd136292a1893131026d0f57c48d432c45796629e13b2a446955272a3943167264dd08d15f2924985c55f204c10b10bf2f41f4c105e9626eaa21ad5dcc4831a34a622aa28e87aa226c8d28665a521712c4a11aa48525)))
(br 142
(br 110
(k 6 13 0x1b2b68558b319b28c99aa21329a8a893629e0b10e2684a9302296b8a522522c4c91422451b0a9162364a99394c409306b2f4a91734ad291424e525)
(br 98
(k 8 19 0x17e28c14c99a3624a5a91710f24601c932a385d2961372ad330ab45c2ad3503e9565146389b48d391492d44cc48cc708924631d3117d2fc48c9c91e2de8794549426eac8a596a26a285390aca622563e8b52fc87a366088b93329e5a414632c558730711f49681f4a9215310b5264a7a36059a3668d4932a6248bb0218929a659335fc5088b8988659569991b3022cc4ca7227245c5a96212d22e52d39544c914513306153c14c53ca49850b32ac993241849b05189b264a146c26c9e832c6f13715932c9d932a797917e48d391333041940b28d99620c598ab0c12bcc096a45d21)
(br 101
(br 108
(k 6 16 0x29e4cc53c4d44789d2fa1565098f49443a9629424a5587115f1f53d13d17e6089291b4c42a4b3098a9626a6096a29657cc9)
(br 100
(k 7 18 0x650c65082d245d35584585514e446853d7b4a40fa5089c87d26a038ac2478ab5454f1352365a94d0174174b508a48809e2e96a6147d0c22bc4cac2304a68a6af24e4a95244cc4e56d1652562369e8b38c2a7252c52d8927a63c52d2b27e5ec9484aa9a29a8da660b6a72b494d45ca905316a2663e81f56145c5085a44933a18752c8b91e1cc7106f0fa45c5095616a2a43e8c622e469395442ec5488d8e252c8b8a14d531)
(k 8 16 0x10f27a45c510fa53421ea691a1265642448d49462ca48a88c7922878bf0e24f4bd8ca071262b084b8ba95624c3f8bf2442445f098a4a1f46914a5a8988988b55853725a16a07f2643892e14a4285284dac25d8bf0891328785fa6645d2113725a9c89882952926a51ca7a36152998a127e1512249e8bf2c25ec346b484696a2525a4244b549531092a52a4824c999170c6559454e44a42ad332a454c9ca6aa585aa421335844fc4cc7d0c29894914926430648446adaa78c5b2e262bd85855f2d4236988a929e525354dc0fa9296707d4ccb093d0948922d459c58d6129a558469334dd31098a66294570998fa4c92143cc1)))
(br 89
(k 7 13 0x26215f3644c8be8d928e14646a5221e28e3647d2fc23cb50d94e491a4a246908292ae93312d2d5292721562d4991421622d49e9490c72922ac878b51374f4994845f4988b528e4e4498bd4944c44d457cbf494d946c123544549321329e9311390b0a42508224a7932a48b096a21e10a3ea628d84c8b5534c9)
(k 8 18 0x9d8609122a26c8bc86c8c116a448948d9574cea920fa5256113907d30423c304648fa2d5492424a8be9391b20fa364b51374cc584a89211623257922ec5816a6cb3a22e2925159d1494a4af894a762d46c9821b2588af8d95e5250c90fe1bc4e49311e28c4d8b12662669089baba2968b8b50498fa6c8d501d4c14d44689b1615445490f1629294209346caf8648a59493045b499a723647d046c3e93e4ad3358428d4d0a3013d1b63c9593f2a2998de35408a292a884ed471265a52927c13650828cc110a1dca9312c784f9621269f8d949406f2c42345889d2252516f3649b8929aa48464a6a15214646c498a11f46c8b129a1824889a9aa5a8544c145d31)))))
(br 146
(br 104
(k 6 17 0x919594b42d93b2e625a2ec21cb128416b4b55952c52c5456f4d44b43f94b05f2bc6f1594a459c830349664b4658a32d42e291810e63a724ed3529a484948911964e858ac21766a8dd)
(br 108
(k 5 11 0xfa5545dd43073624bf0f6948a109d26a0bd152348599625f89a8b31ec508658989665a88da76a58d5)
(br 106
(k 4 8 0x919120a157c225352c490a622a4564cb)
(br 144
(k 5 13 0x17e2fa2b296936264578314518bb2a2969621425a84498217eb48dd45caf90f)
(br 96
(k 8 18 0x7f5f4bf0bf52c2bc9d89a85689582d872468bf2c45142ce284c5302ac8af27d3948c2fca59960af27651523196a6898a922f42045a84c8348992d42d55f5dc2b8a18612ee16a1560d85791214d4ac690770871565ab76a589aa724683f8d083e8932923491a4d418d770774cc4d411a9a8fa95a1e0488360fa9c931286468931750ae031aee9a91a302a8863c7d57c7b08d1441dc1f48d2569d82785552b1965dd5115165c2688d94b1762ac770392145493b5cc2341a88f27c5444785e47b065234cb11750c0f65dd5d4ec32d2b1a426a2a2aaaee02327d432be0cd27d311772d4256bb8a22563ea925f8292398ca50c1cc7b1494ac50c9b2c529)
(br 148
(br 84
(br 110
(k 5 11 0x9583f9620d2c488d0f62ac1f44ecbf214162b593b2662acaf0478d2264b095117a1c45788d24c5acb3)
(k 8 20 0x1f41f4a315546c5a94314b09989e428a30b52665e92b4ec26c9194b23c214bb1665f8990711663b8428af97a5a4a585f9762d44d90f2b4498b093d13628c2352b18f16b14d5545acb151c5d82ed554ac5454308d8bb5557304fa669d94f1ab2564cca78bb27650d7709897728cc689157cbf1771560d25ac5889343c5dcbd12e1562fd8d52c2be6245888d2fc51c8f1329182623e94623c5e8991625a82d4329230a21221848d2cc4c8bd13e56a922465784cc772361312ac9e855859aa2998971312d4205810655840de1dc5f8d227a5584682e92a3d8bd2454b15d0911710ad2446913a46817ec4a6625c5a8569223d839864469244b092b2e2bb83e97aaa80d23d8ba0b351cbbabe0d20f42047d0912d41ec89624204302408568b30ab1f57713a4c47b4d45c4aa87d2f41662ce488d21ec54434a562748d43ccb))
(k 7 19 0x598244bf00fe328d25f93625cb491e264518308bf0912652303b9352cca88a343c2fc0991958f28612211a23cab1765f8950e2a490a0919222ec1fc690912fc668558c211a1848509989121e468690ca26cbd2ccad0635512365e45ea92b9855a762d417f0821fc4e5592f4a322e2ac136558ee6e8558830e226caf))
(k 7 14 0x9695915e1452aa564c50ada5a5fa2e51ca6859c6294626c8d94d4ec15e6ea6a09da2e2d4bf2ec5994914906391e308568a493523c334a12ac2cc6e97625a2982ed2d50c5793b15906291eb885d0e24d4514532924ec5793625a2cc578910c5514564dd28d23)))))))
(br 104
(k 6 16 0x19f021c914a4ac95a26a106a68a68595491515ac8d27a948595294e45242b5390ad50c6098e9185692d27a27eb294258462461c312176658e6a1aa618e5b5390ca15e67d293245346096a2464e850cbb1426a8dd)
(k 8 18 0x17e1665590f5346e96217ea18b52b4628286b58850ab3145182a859a861512cca193b14226cad2c45a932918cb09c8069565652942fc275392f4cb28427250ad217a05e942225393144aa460a52844889cad24a4285230cb50c50caaa9a2d41391624d94d48c448cb0b117e4882154d4b4c52b45840a11469188526c6598a4c8dd45c1ba58857d292665f894a7650c4c8374b14d4658c546c0bf2d25a8498cb2642643c93d2d29994928448d3112a6a894804f5849a996948a12d42fd2303995a28c9a89715e2ec4d8989565445092317a8b84ec9e8b5292918cb29e4ccc5029a5248d48cc527a1b45e929264c1062a7218aa18cba6a2d4998c109c98a304159514262ac8a798a2cea6aa603a2857d2a2aa9350c54f45345348d4b42c296869624cb1ba8b82a89ea723045242663d92a12a46996375290aaa52292a18a196a2849d93546cc9)))))))))
(br 142
(br 116
(br 135
(br 146
(k 7 20 0xee284518a903199717d4fc5b89d2de12ea2828abea7e27e99afe27c2c428a9f97ab393617a2f8c756c5786b15b17d0ca4dd3f0b731cc588b0a115b18d1b14b4642b69f86e94546c9b8c72322324fc83604b308d8a129aad94116d18f48c98ac659c18c9d1ad4cc9f8c48cd0712f4448b1514464244c54dcbf0889520a91f450a6e12e2bd4532c33529)
(k 8 22 0x2922be56c9f9665842cc62a7a32c6043145995912ecba6e1969485ea32131129524a993f2cc4653705b9666284dc8b1bc4dc57929262658a495b2ce4c49b17e1612524fc63a62524585371aa0bf4c4c50c5262564b39192524fc9b1f55d05497e464a497f2ce2cc56ccd13b4dc2fc9e9491663349bac60b71492a47d0ee18a419191322c44a88726e39830e27d5b2ae17e9896f2ee6fcd395f46c9d93f252464a296726c2749b92932c1826589b2bd4113f02fd316b49f88d8c229415d4c49b18e4fc7d132ad85f8be15b4c5670ee252514cb05ed612cea593d18e54c31ea295327a52c638cb56d190c517a0fa52cbf0a52326591b4dd33))
(br 136
(k 8 16 0x59a4618e23629e9393b28465a924cc2ec17a5085094a24e5d91e1426592313524e598b9852962418938458cb25ca913b3153704189b48d3104c8974dd2d0a10792e614aa5a6e13750492a462964b89a89b94128a9399617a11e31ca11b54dd3304794a24a599068c81cd370cb1bc4e8b105bc5493a28448c8f494b094f2922961bca79334dccd13346c48c56c575335148d93626229e9b91b2f2574a51251372a448828d371222dc4989b53c2a55d1372369984ba8a0732a427ead91b28c4d9333144e8465331424fc9d91b14f4dca51f4bf)
(k 8 24 0x14a12b45446a461571f54b0a11a10c71aa2dc2dcb14543e8792521aa235910a4a36b093153c4192311b2fd2d12317e9b83093717e5c498822c22d312c29688306aa5a264a114a17ea5a2a25a46ca5830a6e2be608faae89389395e15e254499522c43c8bb1352fc3988750417eae92e4cc9288d83792b12b22ca58b9a7ea784897e56c142a7a7a29e9b83783794b46d311310a52fc4589114214527ea78712725e8af1f40a95cca78a494f46c185312cc4194b0b318a5a4518a113f252588a914f1fd2b13f11b0a9a36a7a92478398b11662a457ab60fa5f84292b4dd4109b0b108526d3110672c4ac98b6a15b4c41bd1b0a62c4bf0772fecf849c8f4dd330b309156ca78a908f046c99244b31422564589707f2a45185155b2dd4919f31a3626290a29e4ac930971522c4bf04fd4928414638ad2564308518972c4bd0aca4e57a4a6e919)))
(br 110
(k 8 24 0x2ac4ac23c494b74c49c8cd2cc2564e51b16a494a32964dc2364597315e28c4c428c5ba4a18927a47847a6214f16ab99630932ae9292725a51cb30ab0b328cbf1ae1262f6a48bd4ad1b26e9481dd5756c4c53913954c46c9895352ca903888d96253ca0854aa249cbd9660b72f65cca914610a55ca995b46c2cd2d1222bca5a624f42e646ca92822644489124a9589c9429985a85ba4a152ba8a313332e9ca46018459a5628cb712224698a9a17eab856c4c5392f659842a5699828d4118918a2ac9597e2a629e4e42dc8b13313322cbf27a98848ae61464cc530c22824c8b981f56329e5ccab1294cc22cbf4ac22c3d8a3132bc9660c62cc1665b91608b27a5494649c8f46c48d3732423c2a49584d5312565f898a7213d26a478630fe2349195f256ada3635cd9)
(br 107
(k 7 18 0x5844196a54c2d52725e1460b6926a787321e378256a591e4e44a895a521cc87a826099627a8d860a461424aca0850a9e46d2105596a1bc48cbb12946cb11270585532ea30a938a3a5e294cb15623d192724587d095a32524938a7a36534d9)
(br 101
(br 140
(br 149
(k 8 23 0x9312252cb992905dc53c9723c609422f2282508b219d1da2244a97923c20c388479265f42f9424a424e52c448911645493a5285593317357453c47a5a988518508bd1462fc370a13040baa89334c47693608353c1d5270a32664d98ab0a2e1174a4be8d213a18a0933244cc4897a1466283149126460ac2182cc899afe08f5857d14b1062b84e8d21829485dcc918225c518692ad1714ac483489b0615af13612692a2e24abe94254c2e663d610d22459d0a09455cca997f29ebc93f2622cd7505f18353d2f0498a30ae946948b0b2629699854933326be8a38d1a9ecf94545ca984cc508c0aa651453ca9ac228a4da2e2cc5fc8ba62bbaae0649062c229ea9956514295330a39532a2989894a42aea99468b8b32bc9b887)
(br 153
(br 136
(k 8 19 0xbd26e17a648c11520bf4dc910439162444a86910628c5f8d9182a284895613618a2a57d04d94f2453709d17aae84990e1591562cd5d26e1cd454fc578598bf06d3162541848916a1bc29ec5af255808a289394c4e59794dc60c5ecab27e508c18ab16e1cc2844713aa294a0c124c62c9b8608bf18a1b8118be14a3484c88b1cc4e845ac2c185f81d88b284bd0f608727e22ca10613043045f0d2192398d962429430645b125ec284c11895844fd371322a49b1892b2584634a294149c9b8a9244304324910d92dc3149b152be8548508874dc284a5054a5a4e49a95d0a55444384593a4fcc90b089d244244b35f422cb08932fc5112f2b625ebd8690a79524e45ab061522d4a52ac8f)
(k 8 20 0x5cc52a5208f62ca58598835dc469564945d4928d213a438c588754ca28608e614a3661295fca511e52c2955b5dc156575312526c44589d26a2642a4912962a614a5594b3058b0d295652cc48989894a4769360be252be95e1520c22a48f0558c209362c47952192db83258b1cc5094a36e4885284e85491e4d87352c366398b99225dc6299d1425e5930c494759423c1ccab5cd270ab35e048a8ec5af214762d4b17917e2f4609362ba988ae8b9a9639a520ab56c56d7d2bd6145c49c2d4a11462f46084f0e64fc548ae94b0be35e9387313f4a42a49d08f54ca533a2a6628af4bc0a92949eb165ccae8135472a21921565fc4d94a5cc4993752c294a594164c24c96abab0857cb9ac24dd290b88c1134244b34940a52ac9b9529fa1e15308d2ac4494529413a5857328a0549922f46085915628898af2182de817cc124e2f45b942c5823ca10bd624768c11521525593615657a2e4dd39))
(br 77
(k 5 10 0xb08612844c8c123c62a2e13124ca29290452ac60ca393f156888889171cc43d375cc53d93)
(br 87
(k 6 19 0xae8494371edb30a553c319412cc0ca16a4e9665093112f127515a313764d4b092a1e948ab22e039a1e63c0c2878b52b22ac968c6a58a5a2e18a22eb09372f25f55b5cca98a3)
(br 165
(k 8 19 0x17713162c9b96143cc392729e02aca29372d4232ee2558314f09e51493aba2c253c4593730e3656d1611661264e8732f429ea2a8288849c2c2938ab284d789d1274a45a4735cc1445081c45087323c37073073252498ab1ac1cc948ab3044bd2762c2c2d78949712c2c58d928a16d58420ca160c252514930478d92848306b1cd9d53d17024ac5a5e4dd111770548be1cc2a4ab12e20c49a4a878ca84492513a598caa6e24ad1a4e25e2ee64d2761c56d410ab1933069b86c8e626e938931612744dc3989324e9f888a8a4a54f2a63825140c916a28573306514ab87b1565ddaf14f20c8f2a616124c9f9292ea4bc4bc731812c223d2508f17e0e65e8b512f2ac6b0498a112e28a9396a2fc624b713a24e13cab08f1cc8362c10624eb091e62a2e4884bc9b8c196619c4bc930933164ea2226e39831ebb95f26e51d1130a66c5cc935145653f25254c87)
(k 7 17 0x6084e8e28b9872f2ab94106058b55ca894f2be29eada4a13f1174a49a97d2be56c5927a26aa2855942528730558a14952709154c29e3098b0469564d51728a27445a7229e5dcc48b6a4e24488a8e0de22c608b51254a487))))))
(br 135
(k 8 26 0x116152a081442c655973054ababe9374fd110565672a207324d7326e548b74a4093504ab26603998b0fa534ab17e2c69b8d28c64cc584b32a41564889d2d44bcbd1495142a4d5018d4958c514931164cc5989a8a970c62d3f2842ce5593f29260863d97026d7d26e398934fc9944462c9885eb1226e5cc7d0c61731945596616362ccbabe5042bc4d8a912a60a52a5a4a09b1464cc498af9330a92aeb98b732e94a4a1734a47314a8d824cb54ec908c9)
(br 146
(br 155
(k 6 15 0x19927e2d220d3508f1735a4afa6612f52cafb5208f4ccb896732e56d59444bc9292820be94128acc8b514220c31ea58a12b6b4a225e494a764e49591b)
(br 160
(k 7 15 0x8f2d4314ab05b28452c13ab08be98d52c564d5099515272b68888d9734e44453102dc651da508b313a10e1dcb50e61423b41d4bf0c633660c318ed1324885090e8d8bc8b1a5613aa285097e4f44c54f0b25582cc3ea363045a8876642ee3a87689d1322a4650b211b2dc5492713a3e88d90e1520ca508770a12fc2c89d0b51f45e4690a121d3f5f421c5f82563196e59c911062a45a9aa6c81a49885b9472acaf9521225a8bd1824ed29)
(k 8 22 0x548b51126c89395132250850a725c4b08c11364ec9885a82a5290c124c628832ac988a11664cca481326449894f1825581565f96e5092225c0ab1942c8b312e1f4911421569895216e5a85b90e6ca9609f9455cd2713b0e6998524499630632cd2709d57ca89670b33145493126a51c9d8938c52ba9f8548914cc51c9f99730653c18c58c9127e122938598e6978548ee1065784fd270ee9d86093611e11e97a66558b08399561b2a28a125c16a488d93542b24fcb49332444cca9182364bf52d11)))
(br 149
(k 8 22 0x27a2f22fd292da11b2a6548a14c49683e8bc92713b17527693853cb707d49c579425b4514254508a35ecb694a13a4f535584a6a82544448559331335a45349ea361064e88db6a69c29e8d9355045a4a8aa61695cc99a52989928b93729214f22ea5848817f55c95296948a594f46c2daa9a5a9893709119414f1945795110ad889891b14f214a897d674ba942264c90ab95312a3253114260860ac2048a2e4dcc94f51514108914f50438a621a4236a5951147524978a8941324a28d51f42d45094b4f4d908b2c20a991b12e48848ac2a08a31731455849895e1225155114113260828c998c1504a914126d1708d9925e54926e628a4812ea49424a4aca6e46c9693119222521)
(k 7 21 0x584908a49925b4a111214127e1929da9246c8b94f2fc11b2845993b22a45c60a823253d02b28895b2e649c8bac22a46c9392a63244796d2852d06493b27e54d4f2926281923645494929a9689717e58c4b55346c236889531523048ba8251c2ed2f083169324354a12422a4b18c125228d3b08889115230494a364bca9abe5cd3102eca10ab3151119228ca9898a2a4a4608a94dc504244a49850634c4a09422224c4b51414f44ca961394c533)))))
(br 98
(br 138
(k 1 0 0x0)
(br 139
(k 6 14 0x6094614126ca592d17e324a98608a7a5e28c8d94d2c650428c565634952b2ac4953b02dc2dc831468c94d28295a6624a9c921)
(br 149
(k 1 0 0x0)
(br 136
(k 8 20 0x5a8a91564dc0914dc23c31c992ac2f82454b1565a822c6f49913e0fc8f1122ac8304649116752ccd91e18c5582fd370b38fa5595213620c1f44d8892ad3f494588a283da6e22c9f84fd452c2ad85a9566491b4ccb32761371665bca28fa2fc4fca310e17e09723ca494511631c9b276296296a289918e20cb30a913718c478c5a925585047d0b326c9d94b089152276558a297f524a597e9f85144fc9b2cc304bf14627eb78c76a52504d87d56c6393f2ce15276826c9da4a2dcbf16a2cd97055927524a28a1122c284943162fd2519acb9ad19218c5995609d8cb956aba4a524649394dc26cc74c42fc608c903ea4e5044d9930c64bc2e9570e62bc60a6e28a26e26e62cbf2a427c970479369c9462f211e49d3765c11c4b8399272ae5594b4fc1ac458cd14552c52c6496e1322c84793626e638a32cd190a346d23)
(k 5 14 0x2c41412de2468d95631c48c993049b11b0c14c4599192fc9b84c92529a5048da663249093b)))))
(br 95
(br 140
(k 8 19 0x182292558b3133296122ad89496633460a4a26c5d94702ed4f494a994b0e626d3f09122e939372c20bb92914648849b064d48b8cd4944d8529252ec24a4882ec99982176244a345c5dc5dc948fa45c66854a9e5b84994a2664daae9581cd250fa918918c11462cc5289b1769c83e839824cc90c62a40ea4589b1cc26c572cc22c2944d94b0509363189316102955d5859b0d95145854b53c4c5372cc9d039a8a1369b8f69982b653ca595f0b7514a39669996f26e9384cca784a91e2ce60d2712751c4c5370b756cb32ac1af2b6b794609b28c9d24e28e25d370a30e60ea5484789d22cb309b08b23c398479570a926cb31822584d88b1ac62c9389b52c19d5fc9b86f6aca58a293749c2661923e8e64dc23d271dac58549362ba4cc52d270de26c9298255a4628a24e479371825da220f60e62c29296e28d0f)
(k 8 23 0x8d8609250b253c47926a089d949126af82769296ea58a08d207d494731060fa4ac668a52ac4ac950b715646c669254c413e282959824a4548b122220cb9936025541524ab2f2152768bc8d92428d86083e9b246c364b127e23c878a94942227684851b093a82244ab19a3b54906c8fa1aa458cd2220724d8558d24e4548b121e9296d28449cb548c14122e95956495610284d511e4ac9894d09098255a822d49c94f22e06093126c365275051b04e86094223c559b226d252522a464a7a1b20d53645587315258d232423248d8c12762444d94609b24a294c12a61411f52b07d46c8a8b11522848b97624a4e4a993d27e4549b9661294e533))
(k 8 23 0x439b2484a12c208d941192a793f284919661662ac444284a096629e64a362464184452316146c8f0a32462cca992a4fc8a896a2e43d3108894948c1125994243d37141123111254ab4ec08b224d918228464a7a06c9563344196e0ab0ab48c4e88f364419372cc948b1182234ad91716a43d251112464f46092903351b2cc5792915230458a624949b00f2989428d8c926e1428b9492a62249e88da4a48cbb29624699813655927444244599321ec2d4a3272584ab9252b62dca9a32161125465171360a288f2365b97527a4c541112236648b3364589211824552b)))))))
(br 107
(br 118
(k 6 16 0x1574ac4852f12b4c4418b32a650809315a958ab32c2d4b32221565193f12b49ca10932962cc9c8a32251901069389ba4214b5252f256659424e54312f04f9568885094691929)
(br 104
(k 7 17 0x2929191e26c2ecaca5218c3587b16622c03ca2aa192b29e49c52491927534ad1125042b22ccad29e9488b4dc2929b8949669781422b45a96653c3888f5242845290a166588c10a49665da360912b411a2ccad14a0bb2b4b504796a2cd8946c236598ba056ab22d4aea9220ca7a860ad2cc710b31365784d83093e4f4578418c61ac3992f09b1ec2bc0ec8f1025d9828c82b4508914b4419150ad23cd5)
(br 90
(br 108
(k 6 15 0x2c213a1422f44ea36204624508b68cb50440a568c93f15d17a5f49aa5226a3128ca7a0cb0cb5051927a2552729a142224a69591024f4948953042f44a47d44446523)
(k 8 24 0x14b11b2b412746c0fe8c93a5993102748d96625d190c657ca8852d1926a12e8d93149d5311903927446c4087f10c4788c93d18c4ba866582751927a4b48790648c2044651b28c149584598274b0881124cb04928c9188daea8c8b091e13a9884095a5d85d962508518d504085995a08d9612f4408925d40e45995a65849ccb23c9188d9370814ac2ed2328d191aa5082043519627432cad12b53438a42448a29314a404d4c52317a020d27465432c62cc49c25e49ca293f585430ac94550d1911b4b53711b56c2b53108c946919428884848789e90611e16c56a320939291123186150c1304491e1184186614323c43041a32a5821a360b643823c41a8654c9591b25c25c5308792e46ca332c25d233041ec4c51111b2ac224b1106488db))
(br 160
(k 8 24 0x3344e92f25a17b4dc9093525eaa9532860a1a222c44e88d1b28d93f22a5749795b25aa4860a7a52ca11390ab01c9663d81d4b3444518d946c5788d982050a86ab96d166514888a32ed1909b94946c951ba4c42842ac6a8c614aa18c1031942254988a9a32142464c10b65a454c8b2ec3049312128c29263c969732ca4f51b2cc1ec7d05f89a8bf146508a546c5e8b124e304d94ac0e2468a18aa9822742bc958248a99432f48b08b14c24c9d46450d1125a5085e89d25aa48182379429e850cc127a5349689d4c42868892b2424a8959b21432f41432845292b23643c8d2c260850a622bc5592d10236421e469612924a89d1844dca192d27a4ac948fa65846d370e624c8a92927e2cc878af0bb14632c9f90f2946e8a188c92911a4e51b334db)
(k 8 24 0x11b12d36c9492b11e1b60f636d1b2f4444cb12a2746e8a314a354050824cc115a4dc579534642ca47a2a2ac6f1534a451a564bc8892732c13a959661422ac4887317e1424d8a18fa2cc948b28518b29668ca228d823cbd137304528a315e4fcdb53c15695931106444b104aca32463e8bd09f444658509822c4d90cb17a29e36c529792ba2eca18cb44495812f4ad6113a5b4518ab26e9094912f5ac2224d5371394ad1b2963749e95d00e21c96620452a3653c499432220b317a3d94f28644452a6e20c2aeae8369662a628eb586311b28aa18931572ba978c08938a4a86b095d2429584b89789319350c191b354c4bd150715954f2f42349e95e658a34644646a8bf2229888d896919242a190f36ca1135032d4f27432ca146446d2908f1422955d16b2f42f5113648b)))))
(br 102
(br 109
(br 89
(k 6 15 0x1521bab29591422f42361a48d0b74644788c94a14228a8c89b444185292721e42dc4a47d14225646952111284348bd14c58a820832c4137464572845148d0b146c46cbd0ab4a525)
(br 110
(k 3 3 0x468d61622b48f)
(br 98
(k 7 14 0x43c46c4788796e4544888d952a084589da4a53c22d1b2c48c89d8214ab1524ec4ac929432fa46d235043a82294309b48cb145c24a26e8c90628635841ac65ac8b89686f056a5e4184bc8346420cab14310d4f08314c23c9d90f2363984794122e465230b4a4a152a094f1451568b854a1e2468c93603987d4dc8786f0dc2996310615a106588430a650c4d09b18c50c8f1dd11)
(k 8 16 0x9289691950cad8298692322052b08c8a91369494d1024ec8ba9e11953cb392d24612ea1937054a6e26e919434940d2465250f241853d3709126c50c810812a47d44426ca18710f24644994a046a36a0829e4948f4bc8d87b2f4408a0a1e2365888da7613629e24c8d94a123544545412329584ad232c456c6397a02a54123d1b0bd4645049b28aa1a2e2821251c44790613756c8b9361369d91b12516d5049894f23211e4dd2d2ba26ea288ca2e14153c9da36a1856c9b24a2ac24a4d9194dd230ad11b17c46c1a4c753c2d887156236b189b2e659c9d8a190643c93444a1))))
(br 93
(k 8 26 0x26449c8d99225ce90b348c949374540b33a5154c4929411152fc768b105984b53728423c9717e4ec4d8a489893626a368a2a4e31d1b07124ea1845941262919d209aa8228a939d21d2505231062b4598ab4951108f1362fc92a2e17e2845694116614264a562ae15724a5091e4e4a5851428238a4626e6092d0b64951114511148ca794714abe8a7ae254c0a1305110f6ac8444608732a68da6a3b49485044c4a2a3688893af616c369920a123c56d2745c49422e469829581ccc1224bf16e142444ad08f1424c80fa8882749ba225092515a1e4958892fc979668c8dd)
(br 89
(br 118
(k 4 12 0x564a10e24c4a785b0ca8c9232728d88f)
(br 140
(k 8 19 0x2520ada8a5f450c929412bac497e28418a4793e4bc0a11c413a1e4a11a450ca08bb91e2ac2742944d91e14a568ab624912fc18a488a127c97856824541316141245772525f8790910f2282558ae4bcb709501f42f86159c4d9272fc2fc5589d18e4a4c5a4a0b5a8a5f8c913a2ad5b02497e1cc6383721e22c3c8c950c911423da6626a1411415855d29e5dc9493725a2ee9297e4bca909994109b052936a0a6e266284122a08fa574244938f20e664ab603b2544989d13613650916122284a0a9e2825497e8da2211b4a52b12914132515)
(k 7 16 0xb125a12d2fc912828888d3142ad2927203b9629485891a1c4488bf17a8da4a2245089e9921412a292a560c904a99297a9e11e4445089d49c26a4c4c92228d8b2a6e31223449d1148c3255d1ba20c11b4c42852706517e17a4da46050a36a493122d11098a222a52d11aa084e85fa3631c9494326e87831c31d1526e17e43d29234ac858ca5ae62964a50f30a53c4d9274442621b4b891512246a360a1445350a12d21fc4593728a23cbd494e9)))
(br 85
(k 8 21 0x13650a322621f44cc2963244dab68c84ea821422325686aa621894646914513aa0aba05eb28a096b4dcbf29a0d2152509194951108895a5352d02e869445290ad24a8782846092324a4ec55d292fd2b01362b61524d8a14cc498ada4e8895346424d4f256494bf22e8d82851912a8a82924e4bb96d27a4d9310e6282b195325ead826511141056a762b6624a0936888a484ca222c50f272142445194944651548c45ca9a9e11b1325e4142d6a4a4549f336594a9813211e938a94645f88523653cb1a2254d411154ec444b126a2229790f4dc2b68b939117106282465232669291b25a26a8aa566288d899a4a4acdd)
(br 110
(k 2 3 0x23620d29)
(br 69
(k 7 22 0x1d450c714445ba324c4959251025f88918e2641328c98a04d95e2544189111e14220c4799225691857a4a8a9410af14226d1114a24a5493708331424a49ca125e48c23cc911a4ac4497a26e2a462a36748b104798a8b893)
(br 149
(k 5 16 0xac93529e5352d12525e91a2a57464937266504e914145c87919)
(br 116
(br 138
(k 5 9 0x1434b48785649d1434a4c58c749421e3549b5ac8d84d8bf0bf14226c8d08f3254f)
(k 8 25 0x54a365149b26220c5057f09b5cc26d671261ac3b841a861529ba1e23c29a28a4dc5152d5042f47d0b3949504348b756425c5cc9b2ce4dc568a54a45149491b2da2529892d27622a1e1452f494a661bcbf29e24a0418fa16e3cac20f62d25149689f26c63a86106b984195b59c4c91b2520a1a8a4da4a08dab64da920f250c26cad1ad0f04e906494a114311b28aa08a1a4a918266b094b28225c63a622849293b2523b89f91e11b26d4f08f3242ca2a449cbd23c628c703c8ee4f84c96518a494a08c720ca7a6e28a4a44d491894a765144cd775244b4a4ab625252426d1b1bc15c5a565093504c58a901ed4510215c9da6613a2a5413320fac5a1e316378999434a45052307d07d27cc3849a668da6221e2462f448c91514275330f613e1ecbb91e4a52514d09d87b2a4428bd13a23c4b8a11069296511b4ccc5a6e2be1362b86923628aa086b1414dd4f2fd11))
(k 6 13 0x9705088d314a4848d312fc9c9824a525097123284ed05649497e8a9351320f62a4ed15a8c816e04f1749f244ae81ed3309e48ca90a112a1f4c12fca797715a26511)))))))))
(br 147
(br 82
(br 110
(k 1 0 0x0)
(br 116
(k 6 15 0x3549186892e2d68a8a7858a864f42749ea2a22a9591b1114dcc9111046ada50c222b689727a658a28815742bc8317a45853d111f414725eb6a2a484a29322ba998aca564dd19)
(br 104
(k 4 6 0xb51414ac5b52326e1928a929)
(br 101
(br 118
(k 6 15 0x2968a94326625e4c94d27a51450c8a9454a49b8465550fa254989632864cc9e929504968a0a421370b50ad2443eab2255550b52b298822d4b25a448a1a52264106a5a32888d9)
(br 148
(k 7 21 0x26619d4cc5f4396644c8279b22d416a1156b0d22224585fa665f44b4a1a2e08b4cc5a917274469222360be222d78bf4cc2dcd95741332ca889172444d88d2baa782d69695d4bc999452ca1a4a98b984c84c9921e47317d24c5aa2e0d21e42689b1663244b9165e88b8ae97a5146087112a2354126e0e211633a4c92230515464244296564aaaee2f54329e29ea084a9162eed18bba5e26c598db2c646c9d9374f43e921)
(br 109
(k 1 0 0x0)
(br 154
(k 3 4 0x4991288917)
(br 106
(k 4 7 0x911335645a8a94444c8d9)
(br 157
(k 1 0 0x0)
(br 62
(k 1 0 0x0)
(br 140
(br 139
(k 8 19 0x2ee27ea582dac226c8f0d62bc458a992e4cc4c84cd6b28218c4317313a5042342649d2ba4b44b4aa9925055302c93a2657d02293a259061615041c420d111524e8b088f17354d2b24c11c54c9c90626d6f0470bd0bd264999531921614ad591334448f153505450d911e6744589b13224c2eeb59535144f52109917e20c11c934cc54ca284993253d4b14f18c11e9982b57d04e9222f4ae9415854312c73054d33584a099b0c62a6978a592b5ac12abe95d0832b4a08a2a7aa182649d25a2b448a2212e1cc5f8b52f4810730c610649848850a564789c96125ecb84cc730c6ad813ab09315942b4692ea09d4cd392b24445854104b4bc468a58471b21429989591eceae612633aa98832825f86dcb9a9615cad89b2a64bc64d2b53cab)
(k 8 21 0x14525e0ae5cc4dc694cc44966122bd93f16d1224cca189d12f4b48b13728a166166458daa084e8509161164481288909a278d911422c5045053329608f1823246d156bd8368a10e22240d5b44b49988b13c12650d7b2666743d141266514458b28b24fc9d1450b71169984e89a3655d09117b2ba998ba039a664895a308bd94514b266978aea825ea22234a982d8a7a962a6504a79a35cca185984189950c116a7a96236a092228290a2a0319332f4161554bd1561668da5e26e275650d212f4b45949d2440e25ea828896d27a164b5))
(k 1 0 0x0)))))))))
(k 7 15 0x11e11946c464ab1b22c4ad2c21174a48ca7a0ad2ad310ed2324a49088317626c890ad2542f428a8d9430bd48d112664842ec90933246465311112d46c8558bb232569422cc20c1aa76a464cc4852b05b8d2114a988d2564b4252608b6a225da3207f09d15299a221421ac5d96a4acb30a783496a8c8ae92312a4f48a92d5049d9352524ac8ba365f8db)))))
(br 72
(br 109
(k 1 0 0x0)
(br 116
(k 7 16 0x4dc26e458ad1372dabc93529a1323e93129226e2868ca661324cccb137232928658b324a11658a9e8884bc20c991623552d2d625a4b86a94227a11e4f432a9e2e64f56b14f4ac3799218a20c6a8c11423e8948a7853ccb264608a115e1bcc90fa8c8a6a4a8a8dd)
(br 110
(k 4 7 0xa18a492546ca68990993444c4c9)
(br 104
(k 5 16 0x5a85aa8206929a4d51b26e2a4a891a36525141264265212461162665a9aa24264929)
(br 101
(br 106
(k 6 16 0x1520a92d49695a4984947692d2e6ac899952126a49420fe2ac498a0a662a4730a158c2ac634444d553262264504d9)
(br 118
(k 6 13 0x22a4449685ea324cc1924446310646420cab1264cca111b36410cc5046ca1464888a99434dcad041af22646492123654c99863111464b5)
(br 140
(br 136
(br 150
(k 6 13 0x17716aa18b08994a456c8b15618550c508ab2b6166192a196a978a192f4948d9370b6ab6a785a94b17161c52d7933228a4dc5849493752ca1af653d651730734bd17)
(k 8 19 0x2c22ea8d85dd4511b5249fa960990d440859a8e2e28d85dc690ba1d5316344496a5f45cca585b8b52caa18b2a662823142ac5aaaa5d42d5651262858d3242d5251b205f93a2bc599921920c24ea6649445c992362a460ada27e04521c4988109916abdaca29613a0b7114815944bc2145c52c99a4a0731661095612552c62cb296d64c8b96b14b56c1068b96b1662843c8971251843992926e24a274990b319d204b550c37e28ac395f17c17c730b52bed78a10a12ac5f863c514dc5ad254cc7b1452922742529986b53351453d4b050966ce8a5aaa266b68c22ca102a289d06d0b255a2e055906b283706d1e452c3cada3169f925264284635430a8aca2ca55455933634ce859a8aa596a16a2851b1a4ad1251162e64e84e8bf1022d56109d4cc9b92916131a4dd4b09ba66b68c29371330c61425985fb1616150cada963164cc9326e5047b5146345a94546cbd))
(k 8 20 0xa584586150c1668d8bda862ac264648c22e6b8a9e11b265530544a98ad12d5844689d50c9905b22c55ad6053cb58ab2cc5445916b13cad28211a296328712a49909922c2cc4e95323615e11a4c8e2254c91829484e94b49495a2a15a998b50bc91a1434f4a99331432742c8a18baaf2569322866c8569822fab081784e8399792b41cc6d2640b23149d0b6484b5182285590651d4514a184c8c51b24e86d04e98a36454afa2de9ea8214302888350caa9312a69495a4b44694112a15a628a09823648109912928a5688113a1524782524b88d264998b2224264c50ad3045849792514f4ac53d43284bd1430235436345d46053d5f44f4bd0b42669e88652c2aca992f5b46252d04b55554cbb9410ca274254628990ca5057d2ea5b56116b0ca17d50c56cb5b121c4691770af50c0c6b5ab64c5532c25054532517))
(k 8 18 0x968565170d91424d48aa8257ca592d26e2a40a2c4899059a9650d2d0d914b2c64ccab4bc23c365451142cea18a1a769b8296634ad2ac329771a426e558634ab5cc4dd430652865085594526e25d4f12d52d410bb92d0f6504a791604220c156599451ec2ee598a94bc2b42cc4493a348a48c6a7e59d4326ea582ce45c4eae6499431169d814b2748928223c7b17709d52c6913b4bc57d3758c12f23d4b12f5dcafa665a813abb94109d2d49b8d2224204a48ab1ec4dca9039364bf4442d46ca3692929))))
(br 89
(k 8 23 0x2d4a3a964840bb91e554ad2362f42665696a888af0c94b492823c2b51b1160f616b56d891b21b24f9474cc2d54f0aaa364cd410c681ec7d2b44fa66142a081843d89f4cc8d9410b689f59c7d0d41a4b5075615650afa36968ad89d28e53ca18ab296505254444682f51b454bf02d51b444928b0a662bd2f4642862468d93545494a7a1730a78648bf0daa0a228d8514c52364b54329616b2466bcc2aca999292a64951926a9b807d4cc3a83089d2aa2b63e8a2a462469b97e4b5110a09772d51b25e4545b49e99226e94a329892b)
(k 7 20 0x14212a2fca48a10ed2b5110a14f49a864a5a4a48a94348c56d251154ac8b8568888a0ab22224c4ab132608d92922c445cc91551564c5291532c650c7b0ad24c2d48b1152fd1b08311615620ca18a11165cc9ba221da4d94b0ab4cc14f2fc5aa369482ad1b0274458d25044f88f236888711334dc444c112626cbf28691876a564bd19039a2256c4c94f0992861e446a92494988b126a4acc5)))))))
(br 87
(br 101
(br 140
(k 8 17 0x264948235412524e82d42822c91a9484c9422f8ab0ac91a0e64c8ab65c2344a5432a628a54c9953c1b212e6096a0a44b44e88d1841cc992040b989618d436bc20d2b2964bc04a20c2e85e2ac27b2e02f20c170a10b608d16a2049d20c5f04b4ccc945c0ab264a092b4851526e14313c45822c6503193a20cae9291a4069194b51162964c966bb8665434bc19259ada2ba5ad3326e1b24cc4cc5988b6bc97899adab28349d23164cc5f543059ab64cc3242cc4196aa18b0a5a2f88b89771c18413a4184e9665a894932cb8ab0b2ad69b8f614316a4cca293a2869b95d50511)
(k 7 20 0xd104cd2534445c4cca194f444265212a64540fa889154dd410d91354ccd51251b23a5731371374455f13328a3554b2844546a8d91d246929121182266889371b24a4ab1452523a4629171aa2a6688d94b44cc9089a9a23546c820c999372242cc998632823484a9a23644ca224a4b50aa931167504b992b3a44452d25e4f49b917242344c9))
(k 6 17 0x3044952b3145d8484888c92524589b04d9424dc6aa4a688dd017d191111065088d19254c94892a42a197311153c9584da2a374e91b60ad1212229489d3a44bcd1143374b3))
(br 77
(br 144
(k 7 16 0xd11960bb1410a0942a19962cc32d3349474a222864dcac9291d24ad152621968b8999152762ac32cc118a2c45992b2fc1425f8b3262166749151da2228b8c51a291891859826559166314b8941284a4a864ac748db1da8c8dd)
(br 162
(k 7 21 0x2d62ac568792b650c4b92d284cb45c8d8d51da12302f51932c2f4bf0bf0f2999232741a4629562cc6d83191b1b62cc8b284464bb09d355112520bb1b6889621662ec8d92905da2e36c56a3248c558dd26407912e56a222f4589231ba748d11412524c41321792668ba52504b999648d191d23b460c3452329a24620c97137196a188ca660ed4dc9d9c33064948d8db1374cc499562323b4bf444c1)
(br 153
(k 6 18 0x8c808f52cab0794dd112aa5049591725216b1416257b13211e4a42b42b5292a417a50850926142b593a1422645681b95255a2e2222dc8b464cb11918a9182a45898a5988c9d216d494959a22926e8ed)
(br 189
(k 7 20 0x349d22fc559372628888898a4ac6e8b19233548b8919da1d294853ce92225884c8628a92e618a918a19962651104fa36608888994a49a85548c93127a53d1b17e14c418cb3b458848c4193d3b4a1a763742848d850a8222253c315414644b8dd3a42c52b076a36465171b63f81829192d27a7692b1ba0cb2f45f88b98222e4c8ed2522cc2fd231b60bd284768c146d1916b23216b46441a2237446c8c83f97aa08c13a46d)
(k 8 21 0x22e5f8d512e2aa3b46d92b2ac45492ae61964a4688e957c1828d9291a23a41d250a221423a48a8bf584444d55043a436d290e946c46d171a21d26aa5a2b650c444e90ab32c9496713e4ac6d8919da45d190d111e1a28a8e93741da5085d9322144e8b10ed05e893284598711122751922e4946a88315a1e4196508ab10a4c86296288846492a221254b51511b53ce903152345424c2fca908350c8c91b112264141284bf48c1e4b344422254a621ba9486e9622329582754322a3549486592e20c6e9d236c7f12b03f94220d251d21d2469233458d)))))
(br 144
(k 6 16 0x929662ec2aa5a8d132c1625aa6e1667489b8d112654ca792b25c285150e948c3a51912b3246e90e45c6d8ab)
(br 90
(k 8 32 0x29202493a5bc52d451452cc408318b32241ecd91aa659370b32ec32d3349454a220b326a1529ba4a354a99a217658832c931064f43d92b3040499422e6a5a2223c4a9964f4ed19214b494998d52a62ec95a6200a10b4284b31e40b48f2d69986096b13f11653c933261592f45696610223d2d52ccb0b32ec0f29989f4dc0dd6f0de88a3248c0b34cd112a611612532cb31a2a593b27a4c4959231da62807b14b0695cdaf1734cd112d62224795346462c97b2e0bd4654f26a65805a2e6a5aba53ca08bd2fa4b49a996535491194dc9193d4a46e90e36c55846412f0329262f42d2960892f4b332c37923464c187b2623151124a3746d90e8d917)
(k 8 21 0xd126e2f4a192b1fc9c931156928db08a96649436d430b156c4952b46c3a54512545c4b40b622ca115a65953074a3659825d2b4644a48899248c6e8648bb0325111da8c99608b29e1f51524a24a889193a44b4d10e912525a68895a321963a51b09b97d2b63548d9424ec37a221d29182a5191d26485b9373742568c8d11921965b8a91624b8fec68274e92320de568d113e2c432c8889f1a21a2568dd2ec54c8b08f48c4ac9308caa622274888966142689231154ac6e8fe1922c4688dd1821663144193b2463451108ca9e32c4651104089d445411a2748da15a304ed5ec3442d6648b9a8220c96858a6e4ec4ec9708b2844955b0458b30fa06924cc924a6598352c53c2cc5d8b996e2f460a323151b0b5976918d14442b4ed5146d90e29204594220c608b31a23a43788c8b31521526299288888a462348717e45c55a6624a3444b9291ba2668c8ed0608a913a8c88f44424d2317e2acd9)))))))
(br 152
(br 87
(br 116
(k 7 17 0x429925544d92b2722563149981f41f48d286325151571bc20d334655d1194b44654112e0a514526c0d299996888b30408b12749688d5043244448331c31d151aa11613a2dcc915159c12a4596694a1e08b08b1771029585998e4ec9689d1aa46a2a5045751153c9082b652d453168792949450cdd)
(br 110
(k 2 3 0x16687915)
(br 101
(br 106
(k 4 8 0xa48b1942a58a92e64aca9933)
(k 8 24 0x45c2a54112f52c504b328616312943ca9a56505151b22ba2b5112422229693316a4dc2825a94b2664dc4dc0ad4cc97b162549b84693a5cc5a95713330529142504ad94322e878574c489d286948db22e4ed151b207b1b65048b98328687896a762be50d331434dc1522dc628b7a6aa584ea8211629659a6e97a229284487d21e584554979412961f4b090f2524e9451026486552f0a1a6e21e94aba31e9989e92f51ca782c2ae9574bd4103d8a58b31465a8ab0a61bd0f2b64aca7a6a10f50cc595b31e53ca381525695d4a455a6626650537057459a962acb52da97a2254c1cc1cca1a9e27443ca5a828a809b4cc504776c4a782228c135252505b12c208a56362a984e95d08d1530564e8a2a52d8a86040aa6528a195326636488a520f69a95a2a62524842750f50d2f02c91a20c09e41902286908308761421922993a0c950c998663462ba998b62a62b8468e62862a4b993343c5f45d19))
(k 7 17 0x2224b44693621e9583189b11a5b89c9462cca12526d86d82226d86d91a4a487a4a9b94f22e05192345cdb176554969214ac4182b8928e6598b52b49991908c89c9251552328890f26c2b5371112cd2305049aa2e4b49c9562b491a56454c5))))
(br 82
(br 110
(k 4 10 0x2b42663e8a9162184458b522e94941)
(br 118
(k 7 22 0x4ec8d8aca2a3e84bc52c2254548c2d44b8479568d84aa7688865a2a4885a4c120404b96e224cb1263045f88d95626e214b308dab21e446d452ec16652c4088f27e2accb4651115704d8f22cc2cc9103c8e28ca361fc50c5f9615a51515545c24c4548328695826cc116a919330cb23256ca392b2a626c9d9172461964b89b9762148a9334b4a11372564ec9988922e48c8ca521123048ca4222248cd9)
(br 116
(k 7 22 0x9d832d1952c37a1e58cad93f29a4d4a994325e57c95813a64a562fc17e94a1e3551508b26e8d88c8ab8414a49d84652f32c2fe8ca3656c9ba9e48c43c2be28a8d86f07350d5d13f4dc91aca2e2c48a796227d1105b97e4ec8c92325646cab88b0bf15d094aba1bcbf1a41a4ad15213658a2299921)
(br 101
(br 140
(br 139
(k 8 21 0x5dcb996555c55d8b28e4fc9c8458b705bacaa295128e5c4ac92f0abb3a5149d0832b45dcb2ac21524f456b5a06b5155d50c2ba68c4bc5124210256a865bd8304b27a2c2ae96f156ad820c272419414f490894a8a2ba4689095aa1aa6182092182408a1156ae851b5a1572348f0a92a620ca28912724ea5609596a54c54aee62c568bb9532ac4d8735b40932852b272324b89114b458424450d8359456468c4b5615945f18b0e62ac8d18313a152d193d183156ae84693d4e4ceaee1295942aca908d60c2a4692ee4d82ac2a555252515650ad144908962221c44693d50533)
(k 8 19 0xc395d28625ca584986e28a18b1bc5082744f50cac9475942a4910d90a95744e94b13634896b120648ba21c7114205a2252d2d45752f4440de0d2488b525e16a4ea2218308d2d11a4f54f22a54c4441528893d09685d2a446aba64888942175222ae97612211e5496e13a4b4978592d45755322c2341842850f57422d111364cc574b51a322a9e94f0dea082a6aea2a4dc594152595112c255d5d06f144aa9892a69982cc5d1921344085b9b24588da8233a4444582c9923649d02fa1e5a8458b54f529))
(k 6 20 0x1e4182535412ac52c45d1b156454a198743c5f9371414b42ac8d9b23249088b0de12d5043ea224cc2a55d1112d408345c1291c517324a580ae9497e3ea2a236285410a095645457529286878254a922c968b52424cd2b))
(k 7 25 0x27609c9422b212e56a1e95863a86554a7a2e1bc1c54108b95a8a88b2ba2d45991114b4cc45d292320598888b56cca098346c8b88d8b328c67d5346404e84d9522d45696616a2745693e8c8a34449584da2e998284274489661bc3186b15620c67c4d8e62d48b81f94624d19045c5b8932ac13eae8ad46c51a322225a97362cb192b21e4b5232760c115a1bc9693f1414dc8b856a568c85496a4ecbb11929e8a82ed17484bf)))))
(br 72
(br 118
(k 7 17 0x284082509b248c48c19648ca113e14146c23c8da4632cab0224a793f57c9728d113042ac4e98e2466282ca8895313a4a4a1a468b850a4211b45c2668b89d0fa1c49499631c62923117304c90308972426596a137097a568b9232d5190b50b52323088511b2466c8c9266484b3057cab1961425198250c9592d2322cd15)
(br 110
(k 6 17 0x2e22be315490b29293546cb10f208d91e28ca19622b4b89352b28a81152c448d2523c319352768d94d1465489310a236508548c52be10a5f99236446ce9)
(br 116
(k 7 19 0x236469162c44e99213a5f86115a2323ea2a53454c6aa5a4dc4a53324229653c598a90c50969522cd4f02d93b2369995a5f89f12d2c428cc90c91064548b4444b8b4888a9a29a18e62d112c49a92122a4a42c49d12d46d25)
(br 101
(br 106
(k 5 12 0x12d2c65044197308912552d554442ac632364aca9933)
(br 100
(k 6 15 0x96ac26341ec13c398b5275110de4a42545d1172342d48ba5e8c88c8a19212522151725a9e853c9e9165b423625462a2e5e494a5631296911454a687d)
(br 136
(k 8 19 0x9282252f29a3649d03e85129a92ada1740c25585d26e21c2288122e5685044e80a852d8918a57d5528a534509372b44cca28892d45b4750b5175251a45056508ba4a3645685d4b418a2d42665a95f1332fc1cd0f05d5a41a4a12b41f54114b0ad43c999411b24e8408c511e514a1a5a2c618aa18b3a962969a9412669ba4a3d89991716a0a912a998b51ec4b40f69989a53cba9351d43646904d47b2ca3ab3a16a2545d054a66b689495514557c9988791723629e50d5f0a94cd6510f22e152595331ecad0c6a9645ca790f2365b52f0d950519)
(k 7 17 0x25e055a6a549171333051925a069235250a0a2e6c88ca4228253c9092d2366d843c969210b22d45493713a469250d2a688b93d29a2a4a087d25a11b504db2040ab1f51526e2668c8236879176b42ad1526e4649985f849a324cc234aa96922a1574cd196b4a92b41525696a15ace84948d9524dc3c8b50a5a4a4ccc1256a682d5190fa21454a7a13311a8c9b227529))))
(k 8 20 0x46c8b89491b2969a93711748c9789b21e027a826151b14608328a27cba8c9152274b31469985684dcb304d8f6479294cc53c568b52825b51b0a315a2d4a089b48c45c8d8612962d4a789f94b4cc4d93a5fa228c85fa2a12d0c726e222b789748c9d92122e2928d88d8b32a48a98a24608d962918a58b7a46889153142cca92fc304931b24a525004eaca8c8a94cd1111145cbf1354848a92f2764941361171268c8e65f93b030a221625fa4a2d4b1a46558999412da45c9e94d25a4ec45d2325e31453d154ac2de5149b1561264ec514a14acaa88d8ab24225a5091753c29e6291618a2c418a47952a081848d2ccdb)))))
(br 90
(k 3 4 0xb3494508d9)
(br 77
(br 116
(k 7 17 0x2820bf46cdd1760a93752510f0ee4ecb126a21e4d51514111a23c568a0a369692108125250c13a46d4f21e8aa321620fa162ae86f2768d88b11b62c2fd4f24a1612c4658852322dc41a6607d46c9998a1575052309284ba1e22cb10fa53c25caea364cd451554a45744b95a888d5)
(br 96
(k 8 23 0x13308d2228c97e23245495a36494027ca92b2a69562696907a284ae93515a21e4685091146490856c5f90f1175042ba4d444aae40a4a4851b22a2ae9598a14518e4a44acab28655517069494444234b14dc4454f36c05093d45d192424ecbf1194549297612a2221528c89491121e2ba555255dc26a4ac88a2e5349987d5948101f443d554a52522e21e9588897e4dc690929024a54101068aa569493326e46c4554114b1352ae50c9d95a2528aa1e4e4b688ba9a4846d91a6581468ba4a2ec9592109b95525652d6345452ccb0c704295655c4198326ea5891a762dc0ca0fa65caaabe5093b0e61425ba362ec2ce9195711253ca38bf17632c8b8d528d111174cced)
(br 140
(k 7 15 0x1422821423069a82a48150c5053345c4d48d08b454cb14317e4e52300c54cc5758329e2aaa097e548ad46c5042b5171392ba9988b0bf10f0fe3469993a28c4ccad15d266969526585496616d07526617ea0a362ac28cbb0c52cca915a9183144cc59aee54912888ed)
(br 118
(k 2 2 0x91963)
(br 88
(k 7 20 0x1412964b45bc9b8d50c522c4e94548c4dd0f0a1a2e9089ba2a46c31409745ca694131487a3618a888514ad2726d8ab0aa8ba28c879522752512508ba36234c52fc315330b78ab45ca0a561165d82343c88b3145f8a12565982b50f4a4236248b712513a3484ea7216949446d3945c3c8a9005b504690fe8d88b892928a4a524cc8f054a365181fc1ec559661cc504a346c2cc7721e22e2d94b454dd)
(k 8 29 0x2363787a569522145ba1e2fc4a93710f274495410e215a3ca521d49691532c468a104b41f48a97e0ba4b45592a12aa09969291b24608131c09d1a45d92d2849b84952913a46c9b9521e4b299627cad043d252662829b87932c9191b1d4284559668881029493343c9694116646c5f88d4ac1a409d32ca10a126e1fc878ab14b16f48c99896a6e26e6da4a2cca9092952a4a224e43c92b0792348d98a08b18e5089197e50cd505598a36c5d82a40ea2aca92523da4a1a4284d532c9591b0a90a92462ed110d28b88d22445c354a148408a0b32828d93b27a5944091722a1252ccab12a1664e8791a4638b74a45088d26a1d4dd))))))
(k 7 20 0x2a45345691a4e403f846ae64d44ccab13323c2cca34941265252527a4d4b293b16ea192b46c8b82acb49661665cc7f17e4ec51a2a54a521d44940ee0ca2746912a2845696625c18a2b49aa4a13a5f9560b3494a32568d851829eaf93546ca0892ae6142a19472cc9f9372768a84ccab45cb11330b113a3145692b25a8d9d236408b2865cc08b2fc2d8a110e3794645d152b64cc95a361f4c9))))))
(br 157
(br 82
(br 110
(k 4 10 0x43c74a562dca08bf26648c9691b)
(br 116
(k 6 14 0x8113d454689332b614343c99a4253c12a8a9922469586a9420c143c508cb17a2a45d9234dc8d8998d129e26c4dccb4444cca193725653cbf)
(k 8 22 0x9596e48ca19b625a8d8d92c22c4a10ab4d42729592d2aa12b45d0f26e25a8d8b12b464876a521321428b92b1461172569194f2d257c9b91b1624ccad21e2552108b8a18a15ac46c7d162574a795a2a4608c92824a4aaa2a2525f85585b4bb2b4176aaa4615a8d856856a6e2845192a0931062b4398892ec648bf24626c51a86888558569430ab09350c514a190650a222224c888a2e28287850a6615a9a89791122e50487a4212f0a12b4448969aa26451a229b89690f16923650d172424dc76a7a0fa59ca79552864dc5092145446ca1851a2e9c88791b10f2ac519112864e44a93326e5482a4ab11a2fc5a93317343c8a9374a41228b95f24245420d0f17e4449b94112a6084dca0a4222a50ccea1e252aa8ed041943504a991545d2b192658554274ae992354a6a565049988aa7a46c9a94b0a119256d2d12b2d29b84550f4a432cb5073444d1)))
(br 87
(k 8 21 0x9787316e1361f48d09b256879b62d415650c09f4446094121e4d8429469b82b46090f4dc558ee6d89189b9111563b976454a108889b36c878b51564a88313908ba82149156dd863b5288a464cc9098a11a152948ab25654c5188316a2842c697a222565052104550f484c10aa9214ad372662424ac60a2e1b616a50c4e82854115690a2e4d46a855a524cc4bc8b92d0db34659c8ba8635445c609561520a958cab1cc1aa50889252264548a61522d616a41a96998968730aa9428a94688a4a18a649962a213a1374d452420d390d6649214545349ea82958b50a19421cd110c94a45a42ae889332425a8b782058915250850ada4dca6a8226ea586c8c70a14dc9989ba861cc6aa5a26e28c3993313720cc54941068a84a8519964bd292c232ea18a943cd1045c9b50cad88ba56494dd04a9494ac324832961968785ad0f48499887a522423254124a09b196484ad9331928796724a53c50a22374e9)
(br 67
(k 6 18 0x146a08bb26e4852513736c748ed25225224a6892d09736c74a2a46c35468892a662ec6d91b1d288856c9092b16e6d8608db4544a4e908d46d231730c10c1284689463a44992326646d0f12522a36c689ba4d891)
(br 144
(k 7 23 0x46c28250ca12662accb014658c25d434dcc489ba5a26e5f9964ccbb89f495111432c422e65a2a0b128425d251434b4b09291566d82f49b84ba864a4db14222c768bf2829586385f54346c12550c8d4b431c7926620cd1045d5729a6d8930cb22c8d9411a250c5fa1e22e4dca191521e46c5f91148c17a878c11a24cc9e9252564548d9d23749b)
(br 116
(k 6 18 0x28a21e9494f14217e8d93904594534a28494a229693d2562524fc998cb29e14348c9497e4ac4691b49405a49d2c4468a11529293d29224a4ca4617e8d89ea1e355150948bd26a8d9ba4d937)
(br 146
(k 8 23 0x5f81dca946c498a088a85f8ad31227ca182693f13a0565c459c5327e2dcab0bf624c54442ac17e55a228b82b45f8504ab314a1a22455490156bea8266cc51aa9ca460bf444bb065cab28628a182a0850d41455370a162450d7717311728c28493286968549432be0fa419492fc57c28abb8ada5a3d8b58bf1a5330bf2c617e999aa8885fa726581cc11729664ca49153052315a22e9c9330f65598a5880f6122c4a225044692b32d2902c5372828889bac22342a51516326e5588ba560aaa2a9b8b748c2b52936c11712350d411431964a4aea2a609490568ed0bf48c5ea2e2c42b26297117a35494a2a4b53946c53c28a28c63916a196726e4ac46cab3745042e29684089d0a30a32ed1b18e3142363798212d16c8d8532e652c4196e2a541040a6e2744dd6d18e88935284504732662822a4999ba286949a24d8d9)
(br 62
(k 6 24 0xbd43c5487132c4455b29e4dca188798215a9189193545cdb17614230413e569b68a848d112fc8d88d92922e4f49a92d3b421e45c43d2b1374544452336c8d9393146e936095a6e4f49b3446c8c9)
(k 8 27 0x4dc0930c526a65a56554a191136ca593702653744523137087a2e48d3527a504c1055a2e9c8bf0a09562eca49da4cc21e21e5145593224cdb29e222a08d51764cc76895a464e48ba5a13950cdd11146c9b06a8bb98a1b6658dd26c4586ea822842b46e8bf142588559412ba45c5d91b19653c5f8a144515137236648d90878dd272325153442e66591529e2fc6884d868a2a2fd2b2361628893d1da94858826e889b61969593d043d454ad171393749991b26c2521368b894932252489112b4648a145407f26c519b612336d3725e4cc8d89b8dd1463249127a22e6598a2fc222609da21e099445372b221ea894126648c8b91b27a09b50c9e94f1428a84da72222455291b24ac5f8ed1929684a52b344691371371371da3049a93d48c1daaaa5a22246c35a5226e8a8919ba4d88aace136a184450f1114dc6093325e53c8d8969962fca193d1da4e46498a34473))))))))
(br 162
(br 82
(br 104
(k 1 0 0x0)
(br 110
(k 4 10 0x95a6a46c3a5291b25042b52d0b74f491937)
(br 116
(k 6 13 0x25287a42252575191191f4bc8244b0951465332724d4a7809aaea3248450c9995d15d0af07d2fc56a6646c115372468caca11b1a44642b4878d22fd3327e4857713e2c511)
(br 118
(k 5 11 0x29648cb095a8b853c790d225e26eaa93f1554b49099613e4bc9092917e5685693748d1107d4f44f4d9)
(br 140
(br 109
(k 6 12 0x2b42869a90f2362d64e48daa64c8bc93515b12b17d60c32c910cb5b5795949493d143485170bb04d2dc8b08d1175b541)
(br 89
(k 6 16 0xa894f27e4ccb588f2862dc568990266c5922a595d2722ec3e82ed1b2725084e8bd896932132aeaca26ecd814b43c9c9a326533142bb83882b9421a4b514b2a2364ae89d504459961222d49f44421e65a5614752d23)
(k 8 21 0x5d8a102ed1b15a918c90c924c4e89110616a51a222369988d80de888e626c9ba46284ab04a4bb15b2acc125a9585194322e8782283794b2d615d50c50a662ba878aea7e122948b6a6e06488ab2a5a14213aa18a32f5110a18d6468999392ba4fc9488d2fa704bca8208b0bd14313cb68ae51c2ee2b82ba8651d1b27e2869b85e89d26ea0a224ac4cc2b54343c46a6a12aa9819250aee4a4a58c19330205a12846caf2104269292220d396e4c8a10a1204608e227490aca0e62bca78a19530bca9e5fdd12b64b45bcbca5663c68d3313a365651395542b4958be8ad50ca98a1a7a15a968a9a520724f422d4b1cc3043894634606e478714cd772422b8a882f4a11922ee27464ab29584e88f4445453d27e04d942b284e977445390990e2444aa9514a4908d22ae25420cad0613242b4910d6224244d9151272304649422fa9091a12b08f4cc90b5e12b4e4b0af21ac4e8a79612ae56c889535554145ccb)))
(k 7 19 0x6d94b11e50c4852d0db4dc99826a4c89ca8226a2cea095b28643d1736ca1046d4125a4dcdb252bc81324d95ab08879660b736c5992955425e8d94b1354a460d171824cc4bd4312116a5a4a794122e22e9a92d0874a443d554ac6c8c926e659231230cb555110cb159444bf0969b64bc50d0f26e48d3d))))))
(br 118
(k 1 0 0x0)
(br 144
(k 7 21 0x39a1e45c6e8959b61892522cd432563a4648dd23245d6f0b31ba918d109794d1d265843ce926c498a30cb56c21e74966314a984a4614ac5584dd432566d9231a23758111713736c958e92a648c688dd2ec26a57c9792b26e504cb1b6344888dd4e4af)
(br 72
(k 8 26 0x12b2669299624c284db16615a6e95e2fc4f06c8629371564cc59a221b26d95e0a193725a5046a95332c9489315608c9968ba561b26d8dd2bc9191b60461023243c88a862329599616c32c7b0c6578931462ac2b46e83ba6e20cdb1252226288f17e48c8d92e0274568712cc418c91428889722e4a4498ab02b4b714313c204c54449a8d905689e264468948c91842822789911a18495973166cb93721e25ca483d8811292b412922e27867559132309251ec9d09d50511464cb0464cb50c878930a118c599b6374af17ea58d108c95e48c8d84ba2215e4644452917e309d225a0c850425c309294441552523089732cb7a32182558b31ba22e37425cc11626d95e15e748518320cb09ba86889292e624c518b31ba21e748499370c628c599b648caf6048d8d126c49473)
(br 116
(k 7 19 0x4b48c89727e4ac9793724a0b0a6652c4a5110b33164cca09472d632d2515b1969695e21c10650450cc09ba6dca3a4a1e49f857a5a1431629296727a4fc689411964b92926c4956f14b4bc9ba1e13a4a4bf1252b69185686297a4b51b)
(br 104
(k 1 0 0x0)
(br 95
(k 3 5 0xa48b513a25d1b)
(br 98
(k 7 21 0x1821929c90f25ea19832a6182998a5a5a544a0a2e4dc45c4e49b871117594a690f50c4dd2f282296b181b9394cd11166374af01468c81786046911a28cc929a3042355132c5e80a14e51926a584a692d32d411628b8b32bc97a5636c15688828c9b09b445190a34dc6e8b348c4951b)
(br 89
(k 6 19 0x24a9985ad191b6a180d66594724a53c9aa964e432cbb2669ba224ac1b68c82d492a9636c99a220cb2868cb022f4444c90db1cd0f1b224a6e92305ea4a4d464a361624cca091b1561e4449392224649b)
(br 67
(k 5 19 0x15d266364cb1829293527a464949372562325d88c9b62b63750f11e46c4d923)
(br 62
(k 6 24 0x21e2d4a0937102124948890a126c57cc12a265845a864ac286889392528ba4a4b48c80a3444ad4dc6594111915a8b84a47312a2850f36c918c91ba578d9)
(k 8 23 0x1173042d4b3a223546c8c91291124442644e95311a11222e1199236c08c64a52a18d9464cb08c99613716a6583296d0e288888982a18ab1432ec958db2463595e24a13346424cdb10648c518358469b645c32c468931462325da8648cc10695546c95e5681128883593321e8c8609b61969b84446c8c111a4bc4d50f26e65a8648caf012ea193332c8788312628c918dd08d36c6c95e232aa95a39821e444c10a188d31e4dcc14644e8d532c6d8b12460474941a9ba1ba3593608d9b648cb117a3645b9371924785889b21e48c648272275432b64f4a99252a24b43242f9554cca0892826aa59392828ca2e05693611ca0b5e52cbf9674cc96a22192234568c127a544c1864a66192a084194608d3252d4ac2f64cc51a329b8275254bc6a8d932c2868b8889254dc9785691758c28d0f36c918dd2bca1))))))))))))
(br 82
(k 8 21 0x638b10992cd1b1463a4ad8bf2664dc3a50f1172524dc999411a236496a6a48c3a412b1dcdb0518e62749081dcb78832c24e8ab0a32e650cdb0568a5a7a27496a8694866543256a985589d04ba865cc3594b4a515464998d51631aa54c399412669b99602b9922851513a4845a9332cc22a4dc508814ac5a8418bb9961669a89c8ee1f43894b0de2645e459a6e0275c34d4832664dcb5aa60cb1cc1646593a1f4c903989aaba4193d1522ba0e6659513242cd4b4a4196409428c9a208ca96232998b0a8625e949962ec32ca1035933464aa9634dc2ba8c8a125268a2213a324e953caf)
(br 87
(br 167
(br 116
(k 5 14 0x2323246f30e5ccaf8649351622054b12b0cb52cb9a862561325989489d32c3ea5e8a9252824cc4a511)
(br 104
(k 8 19 0xb113916a3648118a2cc4c93aa0860ca309b2c44cc9929a2cc4f4a0a6a2a5370e692953135454454d50659371324e89baba6482d52b29a50ca093d26e1f48aa5216d16a5746a855ca14dc9989ba96928508fa3251104c9112842b4650de2ba194c91062ba408ae897b462b48893928c26432cc95cc0b79469a9372664089aa72a98ac8ab9110a315732d410309064890207d2222b22e8c520c2046f1662884449a9965643787d1423a81845d9064e48887d0ee6489927420c20c810cb192444388ad0831bc4c93a39850c5ccc114309b45cb705932c4ac5691728c889062d409b1f4aaaba999530b5091324b34a519)
(k 8 23 0xb19190ee8b92d0a332446521136959292222ec99836422e4849d2668888d4946488ba2a1cc3048b92d1b2324999212ac2924b51554c9e86094b29250c2869288898254ca4a5e25e9993d192485290c51114953704e9151492ba2ba8aa5256d2f2de1734bd5304bc972e61bd4351c558264548ab19294864aa608d4a5351025052b018d73252a58b293527a5a45752525e25c2d69486311a494ae846a6aa5894aa208258539242a184eab6336a98ab1410594a44e84e9062ac5dd534ad17097894ad615a8895926aa5859b2628c4d5532829b89492f4cd191331b2484d532c14b14658cab1b22b4cb1170a34aca19420a128c28d114dcdb)))
(k 6 14 0x21e1b6a19371564cc494b310f48c4182b42cd3924a2c523454494b70534aca864a42c54927a51d2514320c3b9532964b4e9))
(br 116
(k 7 24 0x2e25e9292b20a12c4564bd50d252a646d0f29653c284bd9570faa08948bd2365055d05fa4a9b892a662824a52b2da236b2856cbd292a684945fa3611b494b326e52c959434b44a44fc948a4a664b50f10f594a0a4615b27e50ca593726646c96a1e48cb29532da244315414f4245350b8b025b539)
(br 108
(k 1 0 0x0)
(br 100
(k 5 12 0x14328c5f824541142564a894327225a458d12cc2144ca6e06946cab)
(br 150
(k 6 20 0x4d45694b2564e49494f2826d82cc992aa141264359971165492927223c23c23cc522a2dd4f2fe09723c2f86b2e62b495a862864a53d17e26d1b26645c91925)
(k 8 21 0x17a8b88b8b126e28ca490f50c5593324656850d291565045895f13d1432522c5412cc2a54f1493143147722a2fc4d9232664d51b16e0a197a26c2ac832ce56c20c1ad1b15a958a311b454264b336c9b9230fa4cd390a0aae45c2ae43c518bf6041a4408fa8d8aba662a29585dd812b25e84d5231891590b42cd155241a416e1665485993634a926542aa360568d24d9592f446ca32c41542cc6924d2511b2522c42a46055108f22c604b11594d45041520825b8b5504b0b324d44484d8c70548ee574b316eb485049b08d024485544990b21a4b30478f62b42149b64c48d6f2baac863826e3487f2a4d49660ae9435fc2cd99564568ac98e42a52ab82feb895b0643a8b10459620a122c3688d0fe4788315a1524282654d28221e2de54a5221e1d4b12cc690b1083162458ad1041321058131c11a10a27a349324542a24c952284b324549494d1))))))))))))))))
(br 118
(br 108
(br 138
(br 110
(k 6 14 0x16a146458ab035a722acc7028d4b12a9c8baa6a24c5a9832622628985197a8d844d1b2725c85686714328cbf)
(br 145
(k 6 20 0xa1554638a09492424e51d11d0ab0a596158c2a64baaa5a4ae91d28a4d4cb0cb46c28ea0935304284b303e996a4a9e23a8f9721554bccd02cc83334558bf12e928e1)
(br 95
(k 8 23 0x2de28c554899111164fc9594d27213f2ae94a92254929630bb2046a8fa1763548e9611562555907d53c5541cd13514284899454c42ac514b695a55495a962523544994f0d65144593121c1aaa58ad2f611a304564d512f24d2b09f14224c56a6a54c12e4f89309f15aaa9761aa8e8c58aa87d2eca58d623a1554753f1432f623a5552b14552d2f1551769488ea62255110ad1aab485089716e52c4991d08b35456a820608d512e4f888a3a458ad0b65ec7305bc9f21cb38bb12a296ab858c9f19c3b8730bb1fc282a792b25c284b50b3a82474ad08b08728455c7505752f53c998bba564f89984fa3a56aaa13e4e46a82895ab483a91d15a5b99608d30432c196bb8a750c7709544427c4a91d2b40754748d0da2b4b70c144cab2e42045242b29294b2aa94932102a28518e225652c651292dc2dc7308b2e42565089f354cd)
(br 90
(k 8 17 0x2925149c84d51b0ca21ca28ab4c4898e10c10c129e4f83a9961944bc4bcc1095444a3a56354b952c44cad23a1470a1236b18ab17610e56a261a453c8883c8cb50c3285307746c32d1f1432b45848d91d26289856a923541d49c89f1166097233a25e4c4b92941769780ee4793e2ed1b2922dccd5042545085852b17652c29ca314d1462ae4ca3652423cb73342b21969892b1c4a091147432c1cd132b44c4a6898982528e114703512f4448b0659169c8870a10c44ac27c22c87262888ab08732c7114b09532c4303893112a8883511e624791411111e4ad03ba22156478439960eeaba3628e28ea58a0ab24bcc12e555)
(br 160
(k 8 17 0x664584a789288546c478cb16129e1dcbb4c421c9493128a53c8d8d547417c1dc418a35dcb194f07721c479821612cc1ec15abd9662443108330425e5857b2ec5cc2ecad1aa2f85d91b2945146a861c8723a8d8c153c1d4122229632425b88d92511b1dc3e85f2ec2ed4f0c12f643847448a3651c5d96623a2627e0cea782ed5714629d1b0471dc4799a29223e4c48999104111b11c8f16328e5b8aaa9eb083c84a94f1041d4650970d4cb0650a3a260fa4b97621c1948b30451c999aa19a8e972384a109a922494495451255645489514703c89511a488ca525310ad1dc47ca79290ee32e98892a4214623c950a711eb98928ad514a508d8aaa3e50c7915a1822ec284a3a6a0ca5b8ad44c2b4a5a524e41b4114568ee15c952e41dc5089095a4c451a3a384ab)
(k 7 16 0xb94a4889492424d4928488833229885b8a71965144c438939182236898aca221acb94ac1729a858d354c54f07307544c44c608cb5dc2e54f09f0e62f92528a3b8514732da27c4894f2b452463d3115a2cca9865a8e53c9291129a52a96474ab))))))
(br 136
(br 95
(br 92
(k 8 21 0xae93f4745e52b1561829888e84b9965d8b694510e47498a4e23a4ad39032a562d4298ba93e1d40e20b8430751651d09f13a2083a8d613e25cbb0bd13a3389508709310e1cc9489f62c97824c43aba5145486313e1cd1d2b4104ba9820e22b89794f2ce25e9f8bba5625e93996116254ab5544ec4987514327c4ac6b1551cc554959961aa32d2904e926568bb9292ec27695a722aa32cae94327a5149ca9e16e21c398aea525151314f09fa76aa85549d12e9584e9960ad5756d1552a40b4bb0594f51d044a3a2b44092912a55abe0a79962c82c92727c555610ae8b25692b0a72ac9ca4613e2725c4aa99614532c5b84a8ea989132521963545ba56246568458952ad4b)
(k 7 16 0x14108709dabea281cca949455a3a254614a28a90cb0cb50c928810ad3544590e28a9e84e92a12a35529156aa9610938aa93a43a6252c0b22cc4b05916c4c42cc9fa7613a0d552c830e609d2b49307d2cc5b0a58b64ec3b55449c5dd315c40ec6a82b49d13b62c5b4745542dd1d24e5586a9512824a52b1292ed13))
(br 145
(k 8 16 0x6389d1412ac0b35142ccd520c4ec20ccb2365684ecad19651c518572ac20c438c708325c574b1ace4bd3129414f514b31aa25c5393115210663829c6387315546d3d0c728cab02c95a3ca3a08e8d532c53912584aa8ad12a5a84489e897aaa348b1b3615c9884292f254e112f16714f4c5553064852711d12e0591264b8538972ac2ba46c9fa7a5ab4623606592eb393d164870970ca4f52f032ca2a9e4b8b31452d45053b262a5832c9890e25635825d4f254254ab1bb2629eac231cb9)
(br 90
(k 8 21 0x4ac3852f14b0ad176a288da7a5c846ce128e4ac9d92f48425ec585c832cb915c9ea960aeb282b90e0ae5d84109526452c832262eec28bd4c40ab14e9586093ea58bb29452d6924e4744c413d2ad3128a51c2628db0a5e4a515a58427a4792b2c228a5384395a8989392a27a33295865a625d49c8bb898a964e55d13d474a284c443614074bcb1a2561761085d9162b42044a9851041dd1b584b950420c4c49390e4ac8e84bc5b19646cc696129627628a93839a5e8986aa724acad04bd5d4c4e114a27215a1162cc1705a979271612ee958c38b085a4789593d10c2729592f166a581c4574c4294a393913a254558870811d421cad32c59c44c10c5d8e2bb89799623d1d07508b0d64f8479962b4c12e555)
(k 8 20 0x9918229c4e88915228a2c244969145554b30c887527a288349a527a328d2ac20ca2e852ad20a94bd550244652cc872b42fa2bab48545290caaa96625c3c92a14a14e14e4f92b1e42b4652ca58412b544b089728e978c695d4c4ba9392de0a6194b692b4a5550655f4b90a2a9653c3852b13d4842e53b0254572e53124a0e10ea20c5d85f056a96398f689833627c4a45755414e4fa625154b04fa9631d1b07b49427c9c9455949124e12552c958bb29455c52c52d132aa2babe47425c939250ae95a1d449c952449882b85383cac61224f4cb18e2cc890cb25428c254cb16eaa9471762c64ac2da2ca4e494226afa36514ad0b1a7644c5192718d46c9e9312aa4ac31c9512728e658bb0cc5749289e95a4851d29429425c485272b4ac88915513d244bea262ba9898227a2ca4746bd3d1644758d0b2a56b0898898a26a5815d312549c82047914e0ee3589546c554c695949cb9504ab))))
(br 142
(br 110
(k 6 14 0x48c2ea9c89caa224e9fa865585f93d0eeab8648b91ac28c7b05f9462ac8b0a3286bd8518bf4ac1ec4c91e04ca7a146898c74c4ba829cb50891272d4a313d2e445a8227a1525caa23251b)
(br 145
(k 8 20 0x1422e43355535427455432d45112264bd8a8aa6a48459aa31c2a44b832d351c450972256284bd86b1162cc649229797117550428c97a360e2172538914e4272568ab065285210a905c9961066a8ab0ad46c9c84cb9aa885491209116a544a2a721454e4cb5c411a2399905135446c915040b353d1b4853d1b1256099085674a718e8d8978599422ac5c91f28e32cb38717141550a32d51b2ce2e4a728e2ce65afe0b529d394c412f156cb9872ce4fca10a2a9231d8108b1974acb39531aa31c28d1b0cc94a55aa227632c5591b4c41cc638d50cd46c46cab50525)
(br 100
(br 170
(k 7 16 0x590932a4730ae2acae9351321943681494bc8d95d26a4988315656825cad156658a22e6494ab81e4ad46c65a821450ad274870cb1143584e8498ca15a4383296e2641a8ab2fc2a44386d44c2753528424a5099a0ca4949107113546c4e866a4a1f531)
(k 8 18 0xa282b551132614b69592ae328508cb2b647cc29914a4c08929294c44bcc715624a1254c58503ba4a515791255b4912722b24c444c891292b4bc92f46c16a2acad0ab14224485272514ab91b08b29221c27ca911322446c691131cc2dc911490898ae164248874a421c6115631c3990a5641429a94915266a4a292292244850429422353516a98a820a0a865682b52f14132c9c816663a425bc5d5295b4871515e40855454905699d0e228a65899524a12f23e91b149145504142a08ab26a5f8548c2272d88a0ab212e2362ac4e935285130874bc38821ca111329e4ac12c8504590e44c558a2a4865a6a152a083e8e21522a82ed2f2364ac9a8bea88c28d20b344c504bf1cd2504a48513a0a12ec59aa22a5250bf2dccd04d48513a614a113226a448cb2455f))
(br 160
(br 95
(k 6 15 0x145021c8508715292a5228c28c65a8a35e10cd511c5582a43e8ad4946a86a96a898b185d8d519612e3393f11cab9720a311ccd0a188e9083e85caae355990615251124d45590a2d531)
(k 8 18 0x5c9910239723549c8a22ce28c9a95d0b244d6d062199145492421aa16e59cad14620c0f2a1a923085a5992a62e4332449aa2363545c85d8f21aa8995a9e8cea621761dc574ad04719a478b5042890aea4fd2912155cb7090a522864399608f08a9282dd2526a484428ca20cc897951432cb917517714644c8712256453c448899461a744dad3221912ed830a95642ecbb8da928899212941ec0f69295729e5d89294623c548b53345e416e95aea32cb902c913214c0a628d84ec9390e1064aca492544c10e598d66a9422ae129495450a123c398b918e4e4970b312e16d12146cbc95a55416e90a7a0c29294a05689e5b82a2a195d2b43288f1165186b02f1e49113d24a28d31052a8614a9e89eaae14a9896a1252cca909896e32c2369095950cba8ac857c9114e2b43b8b344c32c6b08622d252849c84d41245bcb75d45684ec794f46252746c0bd570491ac659392e4ab))
(k 8 23 0xac86c44cb325745b8564958e253c49a5e989892ea3545682e4438c8a922ccad13b0468bc9162c8350d65c8a48b9334194871651575146a8fa25655d851c411c5f551604322a48820872b4264cd4842fa4a4875b40e232a4a2ea252ab8d501dd572e44ad1319a2a451856a862649e85c84192b17613a55ccb2b4510ad3555117726a2a44ac714942e5595546c44c9352a64a42e5570cd495312fc46cba88d9322b46a832c712e42b23e865aa20fa4a41f43a88529e32c9d16a1166a9355242ec4b83547d28d1306505b1664ec4721c04724c3e93ab68b899128622c4a4d51765c828c5b822d7732c9d03eae256454443a521646509f06521cd526a0ca116264d53342dc0866588b1c449972aa84e8ae972495312fc2646a94a5084c85c8329424942845453b27a564d501f454a4a2e4b69424f5292fc5246127213246d315a45449881962b4712725a5712620e28d97216e5092114a55891)))))
(br 144
(br 110
(k 1 0 0x0)
(br 112
(k 7 15 0xc384f09d1134a455ace0dc3b8398a8a861768d8a5082bb95a22446c59c19294b0e5142524eaee5e44782d58746cad1124389e92f13b1634f45b54506f5e46717d28a4b84a8aeab826aa18b6a9a08f5d4c5883304ad1122649794e2721762cc4f88712e0e25384aa72a69350a6aae6592311b11b2cc5da5e988ab83a8cb28a4492f27a4a549)
(br 102
(k 7 19 0x146264810a119452c9d0a14a422c28412a5f91b1262365d8c709f275252141524a8275252fc3d93114e4c89d81b44e94e28a59892926448a92dcc91310bf2857d09516e46c9e8649424682dc5f91661c2a851a3623c6496a0bb08117624c5b8a71521ec6382cc85254c90a28953248304f9425f8c694608e47a4a2d4236449254f54113112b28c418989324f523)
(k 8 20 0x28a27a9185fa622a46384c49d2d4504659433242fd251432c653c29ea191f52c5dd7f2ea0a595a3b84a4ad112286a296e23c51855982af825cc924a262a5ac216f3245055f05b95a5a8928ae16a3b8af8ce1563247546c192a1a8e28631a8d82752514150c52d1b0929262355f3244c4b509293d505630c9286a390e8985354505095a9d8a6a8e2ee2241962dd2518e95865ae227aa386392a24a3a8bb0c1057d43292398108de24c3b8b210a20c3f9660fe47859a8a1435b4a497924a8f81143789311e2345923e9395a0975d46588d92712b5145154b12ab685591b53c0895d46094f28ab6a26236296a289530abc84adaf1124eca785154f15a27c4788616e22495a3629e3b82148929e89a4a50a82083534a3a6218e0832ac569961426091b48c11e32c5dd315bc9797d04f94727aa5a8a27460827ca146c46d232d4a5))))
(br 146
(br 137
(br 100
(k 8 16 0x15a27453c25cb2922558a79655545dd61155296c48b4898a960ad29c938e626266839aa253d53050aa22a2aaae60305694c4450ad1491315a48925653ca28b3ac255459d591ed3b0970a12ee5b8870398ae6093b57c2628d8d20911454ec9d2d21522848104c9025d810e29d61204b30e6978328418a196923652d5310e2ac598ba08a2ee2b88e27630a2b4438912562e85a591266b98958625547b08513a2b42e84887d2ec25c5388769d2f02ad1b54c5b8b30b309d2ac7b25e39a5234224e4287317a2245f88710611b2545095625221cbb8ab06f46cb30a125c2a4a7024c912cc46ca715225c11cbb0b35942a47309a9222a44b9565b83e83092e1424295a17629c5688730541)
(k 8 19 0xad29c2242792b15a28c3d88f14125c9116624e2f8568b30a596625c8f8e623c4192b1465b8950554b711e25c58cc11464ad4112a52854cb70ee0ab0c195f46c6aaf2958a515a2aa4382b42b51b634a89662a2514b38a7156276c1a9e0b621c519493040ca598d511e25c6088311b52c9582d956b1a822c66694214629628a322948d550434a5650c439310e62d6132c88948939771aa95946256355650b74ec24e95926aa85b89daaa598388ad2ac2741f46aa561cc5989395634e97ac65f84b8939022aabb8ab050850ac6408a7a364a454d7911e0ee55816e9596102292250ca996709158cb0b4e11b1f54f05724e669421564183e89525c514bf11c2b45287d594584b3504bb))
(br 102
(k 8 17 0x14e2826386b0e629428a5e94627d231160b18c71633548348c489662a45d822c5e47b04710a3b84f91e5d849cbb28c1dca52fe4aca58a914e8d8b70990a758c1ac284919164f829627c8b3543588516e28c499414ac5d97e166504638b72368f83d8b381a48746c2d6a088931c9789f0150ae3d9662742a4990a7aea15c4c9732962ea5989124620ca70811661bcbb0a72fc21c15c22ca90652825d82b90a48c55d5f1268d87717e264a108708722c3b89d15229c41a3e06529c4e89f838916274499551524acafa36264418bf2dcc9)
(k 8 17 0x2ce52c228a312f1670654bc58d53276919590ac8822f54b0951231923294517aa0ac20ab1412856308712a56431d2f28a64891a724488d84c8bd324538c10a3196418bb0a32ad4f05399223e5b8bb1dc2aa9d8ad256043a8a8d8bb23e0954ec519562aa4b88f90615698a8212a29e50825ccb2b4274a28a29964185196315a55859d4118e12a6aa760a7514638954ad23294534979670304ab47c4b8609924f40da13d6dc9515a684ab0ab28c3484a8e61463e8870873251b25ea0a4e0fe24cbf)))
(br 145
(k 7 15 0x5085848b2361726a8830b92ac334488b92cd3b04a99a52446c59a7a6748f8e60cb5145291f19a4388f8a1276585810aaa5661c4b8a710e47ca4b162ce05c91a2f49aac2608a515527a8d852a9a54d310872ce1415342553927e18298a7a2cea48cd09eaaa4c51b49c1669e8c105f59ce1)
(br 137
(k 8 21 0xad1425d57b05daa2d38574ad38413aaa9722c22dc2662a2aa99249c3854b1661e44cca591a2ec384a12b452d3518551451849d552965f8a59274f42446445513115a5b8569820e6528c8972282de8e12ad4305f92b644584524524410854ccad262b68568166aa95a648b915421438551254324554956d4254285556949e8ba8a11c2ae92709d97e4ac2fd5509317e5cc5d99247d4505faaa10ea392b28aca87094a978a293b0504871764aca1043aaa64abe4f4a582786727a14c2d8630d61cc244a347c5045b8ee176282324b72ac52c9d95327a2ad6f0c91871355bd550559928f86f16b32e5dd4b29c191325552624f52746c191504a10a12ccd5)
(k 8 19 0x25e0854bc21ccb0cb15610e59a72304e10aea5e5649e8ab4c415d28531141514ac8988a52860b72e425ab255a9610a2aa254910914d42b5453242b42b45c95656455ca694293a3e1926693b050829495534b098514b1c23353514b2653115a2e426297851850976334b89395045dd59156b689d84f92b28a9884eccd0c94c5410e209f19a1f4659450656145152b324911312ac2acad0b306b2ac4397228a1452445ca62176668ad14b4ec7905c9563242845c99a468b994149d550e11725649892719a21c4ca7a8d8504cb2762e4bf))))))))
(br 102
(br 138
(k 8 29 0x29e49c46d134644a46d2da5088c8a208c9aa50ca12361455908c8b3236644a130a5b4610fa0a3464910e206aa32c092d2ca47c5e87108daae25a608932ca47c5eab218248a6211eaa84f8c11224ad2506aa32348618bb1e42848c93220423659869131117204aa9854b4a88a38d72aa4ad191132ec8f8bd08f24c9197218623235c284a39631ae59822cc130c4ca664ac5d9235249c82ecb950408b30ca12c252c4b8bf24655492830ca1464389390fa504a912f4844a85c81464b84e8c118653c4f88326c598a90972dc91a269695712616613e0a69492963045b25cb793f026ca8aa6274bb49c49cc3236124cf891030d272049f96313a25c6094612e4aa5a1aa23ca914a24659a262e4a117e748e1)
(br 141
(br 137
(k 8 24 0x4d99247c5e93b0194448a9192314b0a4a3044bd292624b92128404b9213a4609424a54117a3b8908176c39d2294284c115228abd8498609429083052114a2f57718a4b8b91660b95dc908c90bd25c732661822f44f97718a2625c8b316c1322826091d61c909771761bc25c8d166314a30909761dc598b919d2d0b91462ec4ba322ee1764b96a09319c1764b4e109e4d84d9120f6598c50e628c5c96e064935296b985185491a3242829a94229ebd8a9a8a9697114117a929d225a2ed3116a465270b3155464a7)
(br 139
(k 7 16 0xdb0a124c4d82729d8bd089284db13211a5c8931369185986d93b17a26d231721e49aa9604d97216ca14b4648b51212721f44b49c98a126bc8950bb1311311c49305992662898a7218a96a3a05951d2dd311762944c52d2142622cd1d284b6855c99095ae65945085d88d05dae2bb896aca58d575648e824c6442cca15455732410a64a620c94c58d0b31762e264a42126152968c94e52538409f48c9589718a508850ee2ec498bd29632529)
(br 140
(k 8 19 0x498438db0972f455cbb18e49c8f0c61532ee1cc448439726d8a914e4d47b09326c2ed330631261331269aa3e14124c9512b4b418c8f1b62f49d87317229cb709d97a4dc938c713e24d2308b06324c47c671394b45e93b0691cc29e24c43992181324670b70b725aab8bd276b885ba723d95513e2ec324468872ae2ec234932762f48f1594dc16cb50928b6538c72cc16622c9f354244244a113e4ac5485097a24c9682f57333a122484958894b54f0bd23e24a508915b49892718e12e5d8b52ae264a3)
(br 148
(k 7 18 0x3140ca4acc5504504bd16626c504504650ee5849589b296aa862821c5193b14f10a539b6329790ee22448c9b1d25852d0ce2ec28c1dc48c2f5cc1ec5e94e25a1d88f31622425ab989189692314b314a310a2254f0ee50823d231ac9592e246468c9)
(br 100
(k 7 14 0x8522ca286708f1265a89991d274608389760f65985d94211e181284b310e2dc548b55842cc4993347c08d2142d93624c3381945051f2de318b309b24cb70b7264548478a909b2cca10731429ba4a0b61663395304a88f2dc5d89995226c194b524d3d)
(br 90
(k 5 14 0x24c26a9e84bc8b4ad2109728423c328950951394c4328a122d1d09913123cbb16670889172504518db)
(k 8 23 0x12101f420966254a924231c988790a33045d89b0a313e2cc4a88114a628894b4059a5a548918e622c5d8792726d89b4dcac854851a7229c498146304538592722dc2f10aa7840847952958528ee629230c12242f458cb7126ac92e2640478a711619c50c5996e174db182468bb18e4cd2d26a26c36d232e47484981243149924c4cca513a0ca1e44b92a1264b47b0958660794ac4949123a3189326cb70b724a5485b8b191d4b458c92ab247c4dc96854895282274b74e4b309d0930fa132929362cc329767080c528ca905da9a051952628bd5052b02f2e418c498ee08f1dc4952b30eac8a694112e4943888f0c111ec488514632858ca19260d217d734dc91848cc1224db16626c9a85c81166a9722952d17a07b24c318bd166a083c8a29725d88914626e608990990db2e5231594853104d5252ec2ed1d0f623a599c23a4a1)))))))
(br 150
(br 99
(k 3 6 0x46411a599d22e49091f)
(br 137
(k 8 22 0x7489296114614628a608b712a74a962965bc9b0e94a44992f25c478d51720e90bf18a2dd212a61822dd6916a1d256c9092b1825189325c3a45dc8f1ae14b3a43b9021c2a98fe0b73a49593b5145ca7e13645c52c9f0d51221364f8e620c5b91d1924ac618930ee28c534971ae9986084a460931234478bd0a59461ac4d92b17a2743f84a47f304a116f12b5144796916f142bd8479524a49708d314e917213e284538c11522d45c95b3248ca4e08c850ac2978b724a70892a42324a292912a02c88125ca787d1941785332e32412e9384b8978ba1fcb287361c3246f0f224e13e5ec9095b2be4094201892e938b49424845727630e15d4f26c085204a119c4a44789b1dc07f49c9b13e1dc4a49094214251aee13625cb70a113525c2dc504974840524bad21363f898a4e08f25ca3254599d22e4bb)
(br 139
(k 7 19 0x2faabac60bf24a23c9716a3989c8a624a08f0ab818a4a3e84ca324d9c23255312a2845c97627605b2ec4e937192a995b29a4bcb1926047a4a56ca587b2ecb3055c4ca4a182989751534e44a919172534bb306176a59734ac91852cd54cc938a3)
(k 8 26 0x748db18628c9489186d86da5e4a448c55d2f1d2a58c313a5193b26e908a593b0489522aa6093d2962f5292563149894124a3245c8db49c1b62a4a318a504988792724a4618891323a4708c91728e89781cc49a3a4ac648e9182ab9231720db55c5bd232522749b93b4843a49498327648ca9891a4a4ac2b88113a2e54b24e4b89082466d9992b29086da8a1529d91e5f44e95326e2e4948b99232568e84acdb494938c34fc12e1b628ca12b250414260a521464a9551c23243e8b927a978992723a436d2528e30c292929394ac939760a59820a150c9592315754c5254b27223a94946046a869f8772565b9b658c938c312e8f8aa9490d54c49292f2562eca08e91923849091f23a9985b85b9764fc928958bb36c07f4bd3f13613b36cbb26e30c30d2b23c938509aa02fd5927c988831472e4d523a2446489923e4ac2dcbb12e9986d8bb28d19))))
(br 139
(k 6 16 0x4bc5993b1324a54b1b6908a592e24c9591309317e36ca193b24e24a5992b2a625e899760928c50db52c4797d5142cd6f2d213a8c929484a992b55c1b69095328a51933)
(k 8 25 0xb99572624ac19c8c9731d2618c9282508182aa98658c958b54ecb292510a2f4498bb17319209b524348c1032529152c68948a928c488aaaf6192b4864a9663ca10a1172315233a4285190bb2f4b2a261d24951f1b61b60b194a2d432460929215231764ad491610a49292ca40a5e509270a105091e4a52b24eb78142979b625e5d848cdb22c3f92731e9b8958ee17b2ca544b1a5648c938a0ade4982ec95a6e9d9330db16630c998ac8db1864a52b55c4bc25660cdb25c5192727e48d450c114625d1f0b708f0db1661ccb75bc4ec47ac22c251a3224a28c4c8e91822dc5f8c32740b351c7f12628250927252025459ac226d3b29209b4ed7d057d65584a10afacaa29922d45f9192824a4bb266166246508b728c8fa2631d2106191924620c6712626c6d87f0e658c0a930d1925648c478991723a464893242458c71662425d94527228c9993f22647d1d)))))
(br 99
(br 143
(k 6 25 0x46438459852cc94e4979612b24c451856cb314128c7084b10e62cac93b24e8c8518a1a96464529312ea5649d92725e54c48a521025044893124c4da36474918c326609955c70a2a1152cc9e8c312a4bc4d97248460911)
(br 94
(k 5 12 0xb94448a81ac9b09b2a4498b92224bca087b1768d8b5)
(br 136
(k 7 20 0xa2a3a568a8a2a4c47089b186918d520c9c94125a2ec8d84a8912363845c9391aa20d1914512b49cae94103d92206b1ec870e6548a716e23a26e9395a3842e47097623638495a2a12d244a314a26c971272d4574a58554a916a3c8c109554409512254a4e4645a8c124a3157528a4e49f8aa9252962248c8c54b49e8a324246cab)
(k 8 22 0x5c82a4958b92aa2ed192b24bc4645d9395cd1b0a949c748c912b0ac9261468c8e11d28d895a961264a474a8a2329f824ca5a2a9c88aa664bd570dd0949662dcb924a2366086e8b92464ac92a2a0912564c45a8b92aa8d8bb1864cd1908d22a7481ec99a364649194324a152264b30ce2625b9923852d1291923a460834a322ec464608e94541a48aa661dd4909289ca6259ca59493241412cc4797946c928c529230c1561ad1b0f221c5d9252ce28d314b44742728d9571274745d92b1865488d982525290999ba4c497a2a384234e921446424a52cc90ad4644986714a1d410a6492925e48a3630c49cc10b32e45d8469d23842645c95925e58c5d8e91829888d91910e59c7492f2668e82ad1b4fc06489926650c5c9292551b1863849291d182ba9672963a497a729d921))))
(br 96
(br 141
(br 112
(k 8 18 0x398630529452e42e56d2462629492d1e44dd6124a16e2523c98a2b44a44b44b4c516a4cc9711f4949b89686b2dc31517153594ab86589c98a5cc91a222b44b45a9291753d07309b8e627262a5a2e6568628ad4442a63988660c4b53308892e919314bc2ae5691125a23c11e9294d23e32c214a695a4442b496a2eb184c8a1839a6e0f63b8a18c660cad5b41c44d8cb1129885693124a99856a4609495a48cab14a4ac58c1054327c0c6b196e62a4223e12e11f1dd2518a28242aee61c25cb725e24a5fc5da520972145a8b744513)
(br 90
(k 2 3 0x4f4898db)
(br 136
(k 5 11 0x11617611e5c88718c4b8530e628c2242ba48a9e918194b92ac2e53b)
(br 137
(k 7 17 0x2be07f27c8a8732565592123e2f42e2558554ab1cc5052b1d20e62187489e2821424d87493e23c7f242968c0874a5a1421561563984f8fe9684da2aa0929242a5826d2d1ec08faba4d49098a4940da74931242508748a125627cbb8b623c1f4a74b45b8ab28c14e49c5e8e664811cafa5a5d826a4d8194a31ac4f83b97626acb8a74b45051f0850a14d49892130224e8f848a2a28a5e8ae62c97)
(k 8 27 0x2461f44589917a27c4788928a6d8919961b65b8bb0919b632c5d8b752c4e8a70bc850a524c42c639a766d81949732c5391711725a4a4132b2a4221c28459517146146659874c45394548ca50a71b614b1dc36c4793d24224223c7723e968851420c54ec98a2e1171e49499629c11a3c95a5289d8592622968b9350db4a49c8fa55827c1961b6558a71cca1a760c650855a7a2ec315390734bcaca5a1b68b9330ab196918e926a1b61b6559234a44b9722969381ac9f25611a9e891a524d84b8ab11e4e43989913a14336c6296e2f453cbb26632c123284558533062469d825c732464794d0a15cc22d4336c7483c8e92b45a4568a124a28a4ed2125a8b8cb29408d1711f53b0c65352d0f22842c66d92f4c49c9332463a46589726a5c9271369b8508792664a4aa93d15509ea5a3c92b2ac4cc875041e40c6a59368a8c9)))))
(br 139
(k 7 22 0x58c928db0cc965276b18b194b284bb05d9c2659150929c24bcb084bc5688f196418a127650cbb0e6c18978db08b2621c24192f11e2969d836d4b2956313914c398ab0e132c8a92e44c14b58c9722650c2248b1634951104d8989252ecb79c217652870a964b55705948d2112128c99927)
(k 8 24 0x2852d25e6191638414aa28528a2a625352d13b4dc2dc0c41cc9713725a4aca189ba962865d8a35144dc8f29e28a9494a2c652c9a89d9425eca485f9635149f94314698a5e15650c4c4a314b4ed1f0b28ab4ec9b8a348c8a9331869081ec1153a439a926048fa964944fc958a58e6296b192525e968a6a762ac9718626c1d213a508bf2425144193d11e2e4b3a5a4ec23c5ba4a5d80a117e3f87716e5cc5d9362d43da2a47c618974cc4fc508bf1560d25152123e49448c515212a6242514a9a7e4bc12e90a824a455a5a2ec999462f5130959234c45d91f17230c9992d1c29c828a03c90618d6313e4bc9c92e2b49494322630d4b1650c51129e844a92112195254fc5f4b49769081852522acc524a9f89298952d21176968a34442c68a869176026c974b45c897894a5a509453a425a5cce952c558bf16a25e98855a8214290a26141455652ae12b4551127632c5e88aa3e32527)))
(br 93
(br 141
(br 136
(k 7 22 0xa297212d3a4a192b2c21a4aa896972172a2896a4e1522b47526244c4d91528412e748c28ea1bc1e4554640f2464ad13e2a4a512f1421ac264750f216144c908790e2428a59132b29887d12d46425c474978f244cb90488f22142e49d143226358a9242529c212e13a508a50e6244bd11d24e28c4a91317255858497895a7a0465c8a18724643984f87744c4ac8f16613d5dc5c91d25eab9c211e226464a127649caa9311962e491146254b5)
(br 137
(k 8 20 0xad0b69253845a8470fe2acaa9312849094b0b5302548b90dd0e90e917423ae61ba69c5292f4b4a789f16a09d54437447a5a0a1174b52427092e2821552848c94b0c92552d12e12e498a095a2945ca4e15a2a45a94b1721d22444c8a515a2e48a8b524224214226c6e88f4b4e125c93aca28265d3b08c8a989d27e4b93124a574142969462c219293a8a748910a12a43b8b522a4a4bd03b92d11e3741ba2449a8b52624952d0b52d25945855126212292abe5086644d88f4b45344652d5ccb28508e21f4594ad27a14298a5e11916a48419c19a9eb28c3ae60ce96926708bd2764fcb7)
(br 138
(k 1 0 0x0)
(br 147
(k 1 0 0x0)
(br 139
(k 7 20 0x374a189b2b5211525089917a2e4375391374c4948b52a64b46489482c6928cb18c3987d12d2e459a9637456896a6207d192ab9392ca32c528b526a2b43593112d4a53d1690b52d2498b305d32cb2a3a3661571968e8c091d53c2cd2d54c4b5834bc24a4980cab68e653c9e99660449427aca14a4953125a37521384998a3)
(br 140
(k 6 12 0x4b8470ee9d86709761cab89b2622dc60c2cd330a689d29425e96a6a2444bd212721261ccb51e416e15a9087926c3989e1ace1)
(br 91
(k 7 15 0x29e4c42e8d24b41ba34a421643e929132508c91362a42b23c86595918c18c4292d0714c46ea4216309b4b46595718c19a961292852f09e88612e0ad4bc9e936318318d6a9829e26cad4843e8dd14254c2b45a8dd0ad2a53d24ce1)
(k 8 27 0x13132c0ba4bce12b49d8bd1d21565c8968e1126484a10294a11ba49823d2d14232c998a799709e5dc32d2124ce103e942518e91924b82b4658790d612e979213844b43b972d3859453d2d3845e8cb27633854454a821722b51d12d2946e86e8ce2d4648ab17326625c5695929615a9e92516d0ca26cbc92d0494932b4658ce04f2b49727a196988dd4844742b454a4215292856a7a3b9c2ab82b2494215392b49e8711329086b0f25349784e4929c28e8951420a112f32cad12527a64973514484494e1132474a50b092128452a5a1390f2b693a2ca5cc968c92b223a2392f14a534a905692f384b509092f25a32ce10e124c384b3266988528971569d89897a14a7480dc3b94212a2d44893925626c284a78f626499a5a25c659352e537))))))))
(k 8 27 0xa4830c94a86524ad0ad17729a5945dc5aa22a49310ad56452d294ac2b430c584b54ad19030c794aca58ba9611b44e97a2f62d5131ba12b2d44ac1fc1fcc32861cc5991e25e25c7b55cc391704ad3712b45ccb12b30c59af60b98ae104ba9194ad2704dccb25e959512822569cac60f64ac1992f1861cc4c4b352c4b51312705b4ac4b8bf0cb52c59832d2b282194a78bf296b18b2a2633818688a5624c248cb023d111e449a861544e9512b4369532665c8710899724444448995a256444b72722224e5630969132e4598a313a2945092117aa188991152ca982e52b0458c1942958a1a5e889190a3286a5953041a5e8998625e99925196488a913212711313a9691d12d52c528b92844b93317e748e1))
(k 8 28 0x2722562aca59aa23e5684cc9582926b9164e43f8951322acaa8bf52d312a24fc4b99612b44d1b093a26236598898d728c4bcc311354c22ca691b48c52c919572a624c4b88b236508284c34ac52409892f47c959270e24589b9065bc398ad1462acd752c4b850a462649f953236658618d725644c4c45095932c8da668c89582e495a5e52cc32360ad1aa5c8831662a51316b32c91095af24c4aa811e6194922d3f09148c598970cb2aa48ca323624ea5a220529964bc23c23c9b9964bcc316e292888930cb222599422ac898a9132908e1))))))
(br 116
(br 102
(br 135
(br 146
(br 144
(br 95
(k 7 15 0x2964fc5145494b17623456c9b2362b68f9651532fe5045955b0994dd6314159d891890a951d3113714d51458c7b0b912f5149b14152c1929ba6226e5da8631e5944fcb28bba3e17a52cb725aa986486497a17a16e8fa825c5450b5aca5045da6e15b06147c499711cc4f9392e41cc19d8715d4b51113746d6d)
(br 77
(k 8 17 0x5956709523e08fa264b54156c9785e94a2b65a4b6873322648a089c87367427c3259d47c25d5b19d25a97b7613ab896527aa991108912d2224a8910db8a0af2449270896d4bd0968de5543285b97a30a4b93a13a614a513225a9e8a184092e2865e82bda949c3228f8ee044ab62b85ea825b83296664a8a0a6a862a53f37a264a091111117411132e5e8e60e61669c8b62ec9d14d58c16c5088d27cb901529f94557c8f84a96328a3ba8e54c2b844d472ee4b88704b89fb2e61d415b51b)
(k 8 15 0xa6823496a9aad84197a1768f82bc9691a3241ecbd0bd52c8d85e976a082bd1311b2cc28289a5a4dc25a8999217a2a51f1bc60446cad8b31065eae21922944dcbd06b47cc58b785ba5a2bcbb236298ad853462d4131c8a87b0c756c24c5183b9528d8a6ade2825ca2605ba8e3b94327e2ca888bb2de56d3716d0891ac4f94d1768fb2e0c711b2de4492711b14c8d023663a26468ee15f46d1f16f0b7a26296cc91a09d2354323ea68468a30fe0d613a3b96e284594299666484a84e91a1762989f25e114a5077445850ad9372cc20c5996e1669389f8b30b3514a992d50c54d1f0a546d3d)))
(br 99
(k 8 16 0x17a2bc9fa9621c3996b16e0ca4b42a4b59972e246c5d8ee1764485d93d59c1ec3591b1769fa6e07b4dc5d95b14c17a2bc8314646c5d8be04a9451bd8526e2a62a65243d1272557308d4f45cd2f04a4a9ae64694146c0f60af2248d13d474988de11215e37ae61411944556c2b65493d24e1bc50cc914c18c4b52707b24e4755f2ecb30890474af314284a925a6142a5730caad8a0a4e16e49c4b0a4844a5ac2854ae6286224a993f14c6b08e952166b6a3624e0e24497304b8a65b97611a46c594a396b2a41ac4196e192284bb1dd13)
(br 94
(k 8 18 0x2e209b2b657a7a15e2262fd4b2d62624d9720ceb793715b4b4b28d093701dcbb4dc4dae20b69884c46527220464a8a28a1663d91d13e888aa84dad644cb92745b444d5f46c262504610864e4b797519958c65d3d236134272afaca15f4f45ad710c24c48da8aa489e84f57156c13644cb394366ca381cd4122250c8e95f56d45044c5f91f5159b28ed38624b6ab650cb2898a3eb58468a916ea584d91316617628e4d91f1662fc7726216d13a9c9312923249746c1eca588ea369ba7e2b20be4e4899372c6234af98924e508b713d5242be49d391395145544e4a128aac8e21362e6b88bca92c88b98bf1841424e95b23e286b285ad71144bc84d8c22e25e48102b0a117da15a41021dc9d1bb18424e2da9696f16b5a5a91a105f5a454b0a2d25b96322425a448b728647cbf0bb4f416d2f2a2a3e57c29a8fa5a50cb7b222d2a489f15f12d49d3950553)
(br 89
(br 164
(k 7 16 0x910a51768889b2a64c4a08a111a0a54449896511a504b79531423782287718a15e4d93d17e222114244c9514810a90472bc3385d13f1274f42bc9b1141363798a08a4fc9c8ee5c84d86e88a948af857d796145f97315f2e66293d46c11a2365fa822361725088da82136939921923b88da3a28a88832a523085152d15e19cc58432361dc9382bd272ec53)
(k 8 17 0x14b26e514948bf3361732bc5fa3622851cb91634dc8d8a3a824a4a115b4b452d1505789eac6a58b981ad6513e26c452beada2212d2eeb1843a3659c2187714c51c2862290e1dcbb0b92529789c94713913928e129114815cc3394124e184af12263c324226ad91527a282ac902594a6a5a2722dab98938a556450d650b9a725a5910af2ca4dd29282127152a09591924dc8d9914b4a154c5dcb292716d2864dcaf92728428eb281756d26e176a19272845944d92242864a5a0de294b1822992534a593109f28e56cb2a2246c444cda522624a52f4fd5d))
(k 8 18 0x5f8af1428d96714625c9b84683b97e294b292d1ac3d88da9609b2622bc8d50c294a19762ee59d5f0bb08726c631371fc0ad8d64383ba6e5f8af22620c2bc9b2ce62828c4c4a2a222223d94b2fc2e51b11117e2dc2fd6b1dc1eca595e2b60228e6a0a364448e94d47c2225c85c92e46c1dcc51112fc9b0a288111a52c26d1b2bc6e84d94229a5044d9110c25c84b49b2e6628b18670b92de54c5092d27ead85052d5ac474b2a365fa9213f2bca582d856ca2a7e4d94b2e49b812d3f13a47c1429f9365f8a594154d670a529214246c5c5310b95251d0a556411f5153f44447553574a9)))))
(br 76
(br 144
(br 181
(k 7 19 0x12a28a9b82ca6495f2924452d5848a8a0a860c95851f098943514ae861c9b46cb185532a294bf13128605128ab095e5744685513ab3850d152ce224454ad282214ae99517edd82fd455544a42dc4c5452865f8a5165254aa9151676edcf12965c20cd514522a2b64541365691b515130bf2529b8b2a6212d252b291147c6ab3622a4a44dca28830ee2d8418bf27ea5854a362ec97)
(k 8 16 0x5f89b0b70b6aca968ea1369e94905e8c75b4409272142a94309b28652489aaa09190a2dcadaaa4a43aa3a1451bc9694923e324a188eb761134b59711b13623450aaa4a89491d12d143236a094712a44cbe85ec95475550bd089b2e56c9b92ab283994a2525545289509d2b49e88995e10a4d85f8a91928da8a0f62845f8bb1066aaba4540b720c16e9ba3a215652ce5542922b6b08a909526d1d04da3aaaa262aa5f818e8eaaaa184a49547c2f4a185b9552369b850d552fd3d04d97e44ca18c4ac251c1d44a96e15a938a1840947214aa8754f5450a103ba86cb8a1ac22b420d111292fc8f85c4814f5151431431fc4f8a935579))
(k 8 21 0x794551126caa95925a504179282294a58e63b91b15756c35a3a22223a21ca3a365f89d91b16b44496a6e2f2504b2a26286059c790bca8656d57114af04520c4393628c26cbb12e2e450cbf08726e19c4e91b1462e4c51231464683986b11523e3b8c5040a2246c46d1d06f3149b1461341dc15c4089b4444e97e54a7e057d77514509792829e89514a0c2514b293111227a554852222841dc5955f28649c5cc8925454cae94a8e89b88d937574285530615252d123354bd088820d1d4ed430b612c15320c62841a861063d93f474298bc8cbaba4cc7725a5ad37018a568b75741e54927e5acbd90617cb385c8f60931061ed3b2f616ea58a115e3b8534a41ed1b1760b916e32e8e93f0f6419492f657c034a761d906a1871152ad849c548f62ed1513b13f0ee12d1d11d2ec6a85e4628a9574b59530b75252d06a94549c628b615e252988bb25a1769d93f4542351b44cc7))
(br 138
(k 5 10 0x52888a3e5485b84d84da8a8f95509b59c9e8bb4fc4185ecc727e5ac23a9f9362ed43)
(br 153
(k 7 18 0x9b14318ea28a19061368f8bf0bf136534bd0c2a8a04b87b2fc5783e9462ee59c9b16e57c26d43514a908331d3f1ba0f646ca093718e5953d0c713b2fc2b4578b72764189b13b47c0af15a3148331c5f91f176b3863aa627a2dc638770970772dc2ed2723631c6f0c20a6aa9310b38c71a714ca2aba1849fa864dc2a4a18a99365f97a8e89888f9522369b85d98e26e136a18bf4445bc8d8a1a223545faf623ea99494b42969b8bb18a2dd29)
(br 160
(br 48
(br 142
(k 7 17 0x4d8b309b2424ea86166525370c705c8b752446d972864d8908bd18e2cc830b34dc2dc4da262222864d91326ed4856a8aad8254ad8d215f44c275434845489897a448770a90c892356cbc967654ba9452aab085488913627ea285b97d13ea985495a5846954947c1752dc8fb4226ee2832afa6941a49daaa51529)
(k 8 23 0x8f835257ca397a2b51f0a94dc23e4e8810a22282f5a90894dc9551415f5151f2865252d0228bd5146908f88fa4e4dd45214226a382248117e2b51f3242048d12129a24212a5b82044fa3e93a8a31c5346341d86709b4b4b35249ba5211f26c584535492cc63aea1522364d89528652425456a5a236cb8851d44844854515217d252cb9a918e514b0a2615aa4937286b28c50ab8b78ad27ea4a9a274bc94726e22629244c9b0ee5e96509b863856a92498bf534aea52aa826c8108d31c9fa621a518927c56d3729a524cb95f4fcca97508331cb68136a295f4fd6506255b4fcbc92728e59826d45152102a48adabe5b4939432f45257b0ada8a50c8face11f0b697eada8a5e4d29492865952105b45eb12594afa8a49c5994928629a47d952eaae82ca5488128e989214b511))
(br 55
(br 144
(k 8 17 0xbd09d50c9388e9812cc3b859ace24e9b8afa265b42de5251d0c744ca387727a15550c899061234749b23ec28a195729215494a9a17d6148d86144e8ea15b31c8931aa188992d2dabc87728e4a4302b78c9a52ca89492d15524615b5e5850ee8ea9232a30ab683b9855351f1274dc950ada3e5ac9f95728e4ec56cb6846ace9e88faba2b6a49551135349baca09c832b524d92747c1dc9692722449c4189b2b426c93ace27e5995509317909b225a91721c44dc7f0a69551948e8950ea48ca90bcab62be2a51f61426c9498526e2be56b1209b47d2744d45)
(k 8 19 0xae8a1ab64dcbd0bd4f426c2dd5d47c54d7115359c0b92cd852aaa4854d1f2ba254628ee18a246288632be1669384dca14f45b98e063ab649ca396144c3b95526e2f615a4dc44c772aa2b69e98eae84dc8998eb384489526c24e4284d98a0812cc4d92a4dc60a9247d290949672ca4b4c715b252a4a620b3a262b2988771362a65ea3a4dc5151f4fc0b624c5e91f56cb7857d4512a3149b07523426c772a427456c23e4d84d95b16e59d452a4314774fc6143b9064f42368fa9218a594475491494f4b30b917aa18b394527a9b81e4ae93d292a19451494dc59d3f31d11))
(k 6 15 0x4b447c9c92d2b64c49b93e09898a5484da5257c96895192a29134fca989384196e5142b43b98a6384b4752f42f53d)))
(k 6 15 0x16523ea193d2c22845c8a289ea625e85ea3628a9383488d27a5645091105088d44c9e98e9485e9523546e8b08910ad0899024a98e102d8861127284888c917a2a52d))))))
(br 136
(br 144
(br 110
(k 1 0 0x0)
(br 100
(k 8 19 0x49c5b84dd250474559112761c11d6b1275745445bc8aa4e2e85f8e629212a5151f0551332dc58c5728a9b8bf2560b94951305b9454dca488994730a9292b2ba6388d966b2844c8fa4a256b589592518c5b44b4b191e2fc9d8a38fe9985156115a938d226a24e16f49d2b4942be5ed272fe312b395b17e9988b11324e5f449d4b11357d3f0479274cd371ec13f61427e4dab68984fc4da264ed672de4cc51d1b2da2fca493d1251854ed2b089ac6a18a1aae16e4d48993b28615448c3fa8a495370c689293ac88a293d5ec4d46154522c44c4d9870c61dc579512dab2a3e0bda2648d4509b2cca49372864ac2752549d41)
(br 95
(k 7 18 0x2ca9a84d54114a4b48e85153f30ca90731553715b23aa48ad93612d4dd331411334fcaf96d1374f45b56b48c4dd4316d15b595250a325a1868e94b2364cc92a5629248ca092b048d37514ad94946cbba8e2822be9d85056d10e51d1b24a2b655c16556c9f9855051b28649545035a8a2da1529fa3650cb59772762ed371615a51f)
(br 80
(k 8 20 0x9728e28e28e9591311c25c9f14759c27d570c726a27e5444e94d26a26d6f49c4b411d1361c15b5b51b13a53492a3e13f23ec28ab93f4d48aafa25612b27cc725a5848a84a93a47d6904e91b2924f49596f2662368f9572ee23ebda82474b6aca089ade9f8bbac231c50c89a822828d95702551d5bd271572368fabe2de5b4ad84ca2658494889a6a2daab91b17456c2fa51cc5a265bd412c24ec9e89e93f46ca19332ae49d4b09391d08d95aa08569860ad30c8db6a23a45a6a09f186475a74f430d2d09f8a55444e92d2c64d4b6858da74f52503f8710aa9a8651162c29692512d4ac5489d2544b49585b51b4d42646187144c27a9aa3a11612a1948e8a249495952b2a6e23a504475651955ac968958b345523)
(k 8 20 0xa4a822824c83494149caf8b5aae15f5ad3704da822829bb2a27e4dc31c9b91d26422d852b624eb0b0e24ea38c494113644c4f54713256c27ab5a6e27a8e8de4cc29656ca292b2c222cb59354fc44cc31614cc9e91b2462be4cc5149b2ae48c5ca86286938958a2a2628e4ac45a4627ab38a2abe55c8d9275048f89e85694523a56c9e92b504968a5075055152274128a893528a3a95a0aa5c82a90a2949903495a4749692b2524a8a092d15a15223a21d610b74f495aca9989689f1514ac3ba4a11d2549495128a4b427d6127a28cc34dc97)))))
(br 138
(br 100
(k 7 14 0x14327e4c43d846cb947c14949c989675149491b29e2ce2dc9695728e1bc98aca4d4b32ee26616b4c55f24a54422c2e422d4f5944527619122d271251163d85785dca791648cb92ca3482aecda9e4ec939669589f96714f48c93899b3629e1274cc2e45ba9e5ac92aee093116a78b4851a9e998afa4ab2a5612a2b58914f095a9e1168daca246c49272ccc7)
(k 8 17 0x15227c63893942a193d0298579864a85491608330d2713218616e93a4a2c246c20cc728e13e4584a93212a998938be0c72bcb29a71664fd252852b04d42bd4352cc386f6442cc2bc5998e23c4d93b27e2a48d9875fc9e8b7895a4e69d252daa7859cab9471325653f12708b176a79250ad4ac9f2661524ac4d92e04592504513e47a9e4ec939426384f822c9384f9329fad64cc830652865a42ce939575ac2a51f0f24cd891432924ac4ba3a9184fc95a362ec4b86324a13f1ec2969293b28e50d231232968d92d07d0c29588d89fa668f8584a3236274990b294f27e27d5f14f52d3514b236619520a59235254f26a4ac48d252ccbf))
(br 141
(br 110
(k 5 9 0xc526a19c4389ab0e55c4b8b9a4e0774d4578c511e18a5994f0c544c95)
(br 100
(k 7 16 0x9509194b2ba3496513657ca0a922929383889389b27a2fc24ea09660b35454f1374cc4a82cd5131d450b35945155d4fc968968baa4e9589b8aea3e12a898bf1374ac5e847c49c9b2f4b088b15a1361422992a4f45f889a56a08318614615872b6255411415746f2cd35)
(br 95
(k 8 21 0x28c994dc1221f47315719c2ec9b4fcae84d8a34ac238970438c88288770fa12e328791cd3728e57d4509695756d2b04d814cad8e628ccb95f4dc3143b975504a5a7e5b496a62137514a8ae215b4ad5d11f14151c30d3713711e5184d8c325c9992b4d430c04c8c34c5654dcb691f1510c347d575142ca61a3a284a095d524a913715218a0a9504afa7e53c2b64d49f4dc4fd332e25243152928ea2854aba09ba7e629414f44f52b12b2629690231e31e4d87726e274296618528959469b91d151186ab8af9363884d8c325c09e1468faa2684b692d1354acae91d073274a92f451c2829faae1469b88e94114b26e61a922be95823db54d4b3)
(k 7 18 0x2a2899452629385e92b18e08e2e456a4e13e25631c5514c15a4752727a5d4a28721dc0bd09d13256a7e31cb886248f4cd452562a217231d654d44fca0a3a2566195218d4d42654527a38a6e17a4f444d2b26c256549271272542bab292712d2551d292141475850c68b9a9217917ac389547c2da8f93f18e58cab94959447d2b2a2a08594c30c32e6c68c8af22b5372529a82694a26a0e29b97b25a5953d28447453d3f27a4b523))))
(br 150
(br 149
(br 99
(k 7 13 0x13715f2dcbd87f1371521aca392a50c22c9a8a921c05323c4f8a35bca38ad49c132418a344c2a4c305053f2d616c3c8932644595729e9184e84aa860c3255272a21662f45e4c34942264a88326e0a656a6a1662b44d07f166b289284993a12a999524f4a108b24a14224a599331325944ccad1252bc7f1134d409a3a8b324a0ae2ca4c8b291624e2993325420cad2dcc9)
(k 8 19 0x4ccb714603611caf12230c30cc525493857c5baca544b3025d791d49a84d5610755d5b510a4941666e98a408adafa24e13b28e1425a4c889f504a7a4eb78898b728e16f2dd7b1362a45bd2719717a2a49ea4a08b48cc54fc2dea794752c8f02cd571ba48c5f8a334e65d4f1612860a1584b994b1522fc12aabafabb89198a4953f0575bc2a45f90e06e11eb78b78fe2bcb705953f5bc27eb7a4a12a4295713e22c970a78831464a8b786215e2e9612ea27c62a4e2f653c1ec5e86e90226454834a4ab785498a5954727412e5b8494b729e2de9389f1865182392212e2d2928c32a412e54a6609f2fc5489531453c628518c51162cc53ca9594594691332f28e89a98616e332af9a55dc2eeb78c349c2dc93b221422cc9f1fd37))
(br 159
(k 8 17 0x9b12a16e2a53718a16f28a9297e13657c5ed5b08330a4949ba8617ea797a99820c9b87b136a1a6a27c18ab59432f6598598831892be28e5989ea8692a4618a574ba9451252d627c13a929351413243c86b53cbd89296b50c6eade26e599472629382b4a297617625d7b0a6a4e2f29a88331c494a927631461c3f89a8b713a12e5697609a95aa585b8a64a89a8c63141aca90bb1423b84b8a127c0d6a79451861849296626e1764f8b31523daca14519b2f64d52713eb787716e4d82dc5e8c34d42824e8b72a44f8b356d13)
(k 8 24 0x9f18f2dc54458452c619511322ed4f2c69a8970575dcc7063aca25c4d93b2b6548a797a0336508dea78549866397712e0a14dc9f18a26d6f44cab9470c70c39422d618e898a60a69d94b11d13727cad1369a92526212aa1863850a6a0579866389f44d4f49c5f8494639351baa785e97e9986393114550c4ed1313e11e2a2898c549d8519514326a52d132be5fc22650893ade3145b9510cdade4a55d1baa785eaae51c53c2553510657cab9471ba9d95b14f4cc4d4bf14f4c49eaf613749c49d4f2624f4a189db0a24ebd81a83f90a1944a8dd17a16531d25141324ada2659923)))
(br 110
(k 5 7 0xc69510ba4185f4ac2a29593b1912f6a082e97b22cb3)
(br 100
(k 7 13 0x4cc53c8f25614f2e52513605f136a78b7af65e81fd2b0b364431d45059a4a4cc1a55d14331c5752b69c49424a95b22a68a28a28d2bdaee4d42f41729282f42f514458a7af63d8928d21252cc4cc92a6e0d22cd4f22663b120b925429e4aa6a26a2548b18d5144fc4ac9fa9e4d4bd16112b23e53d3518d5b444c9d5ec0daa8a4600b4d4545452cc5455d15d16f5144ad7524a47ca88b353541)
(k 8 20 0x4745c89aad2bc84fb1a172a885ca9a29e2e43288149409f053544834ac27d131661475d54f0ae8c23498e2de256929470c75449d0c716e2ec2e9a716b1355d4a69720bd65c174c717208e4fa4a0a5a4a2a4a6aea09aaf25343aaea1f447254474a089d2da23c5486f29a1f49995a2ea2a25282a427cb906b2f459a5606b166958c72ce47c650958b8a7e2945daa22cc8f94f282b9a4a5f4b682f58d15229e4e91f474256c697d14f5d4a896d52430c0c75bcad2c24ad912a2282d389584198e47c31d2907d2ec26414d251fc4593e53d352853709aad647c9995134ea2811650d375ac5451308f041a7ea09311362ce89a9a5249994f0b7a825086393f47523)))))))
(br 138
(br 95
(k 1 1 0x9f)
(br 153
(k 3 6 0x4d423ca91364ac568bb)
(br 137
(br 100
(k 8 16 0x938c71c4288639422442cc7707125411a638a4a4e29694863ace2a69f90224e3d8af863aa29a81760e249c134b715a4798e1ac3da9e15e2ec8d93615e29e47cb712e2544d8ee18e9f8a386395153d2b0478c2a6a2540a65dae263863b02bc93213214726c5542055f1dc58d1f19149c2bd2b4844bc2e2a786e2bc16f15e2eca2abe28aaa92f51c470ae15349c6714b0de2bc771272dcb30b718527e30a358229763b85316511a5c4a495353c4eca7a5e11a2dc9d92d29e2de9785b8d62052b05dae29383588311e2e57331d25)
(k 8 18 0x9a89a98e0b089931c812ca1a40c61fcc70994d52903d8de6a8378a94745357753c1762d93f048a4e8d84789a93e6382a45b08127c3d8952bc24e4a8948d22a4a330c13204a946598932849798e3143e84a85a5270eea784082e899284c7262578949821464ac3f8af2a64fc05311e93942314670ee0af284378598fe27c26a4a94623cc730c2643796e468598530639660c25787f2845b8a320c0ce23427c46a4e17605e2845b15a14c3284ec96a522ca9a91d1bcc714b1514ec294bb23a9f89a92913295816646a4e3ca9e16e41a4611e1328e8a9a5214209549c4f85198e4fcc30b093252d6b0a912730d1f2c69a92325c2964ecc714a1474a52b1394fc54ca892b4b525))
(k 6 11 0x6394251c204aca4e2eca5850906a489594f176bf82b41e43f85f1344c92f28413230ca123a244834d42456d))))
(br 153
(k 7 25 0x93a3a4dcdd09746c64896896a4a5244d9272a49892911d05b88fa4e4dcdd0fe25c9ca56524918a9236324989252545e89198e15b04e8a922c204b915a56c5d87348c2384d8de0c72565092d4dcbb826d232a62953108f142a582b52d20c2f450c5e9712ca54ca8a625f9aa09b49cb1a6a494b693b23a46d21)
(br 137
(br 144
(br 110
(k 1 0 0x0)
(br 97
(k 7 15 0x939353165f404ba3654a6a9f80d295a362ca9a9511510a94d4c7054a4a4d8ad12750c4797d51c5352912b23a28446c9f96d2a2468236449422869f846ca13164ecb5aca5444ecad14b20d354dc11e2debba7e0a58c3ada479434fca897731c4fc4d54b23623a5f4408970891429aade54418e468971769486385092b52c834dc2a25051b13656c4184b96b29a50c468835dc578bb47d2d)
(br 146
(k 8 16 0xa588f8338a951c2cd2b46c2248faa60a92562654731c1dc8f85d91226c9302e463a8e2bd975ac13654ca494328a2dca692e09b2ec2a623cbc91f2564b8a0a8a5b8833662cac7a7e12e50a5a17a47d2705b8b2a5a4491b0a696ec281dd854d454d4308925ad482bc971651654b4bd09d1dc8d93619726c234c75bc57d2b0a998e2cc9a94954428a31eb895111b525892562aaa997702f49b16f2345dabe52c2ec7715f254234c71872dd6503b858c9326a46849936b28b1a9230a4acb72a6514a1a82a384d8b58a3a5652d8f14d282a4a4e3163221769faa649c49cb1a8a05125a4da3628246d8547cc9)
(k 8 18 0x1471550448ad2dc4d95f126a2857c9351cc904d9929a85148129a50d1f049a8a2d641a6e24e1652f53528449c555352348e81666496e9689182bda912664840b0a13f12a19cc926e9a85c92326e469490ad1365091d1515345fc30abfaca09b56d792d2534af953292968a292d0c91761924b8a2aa69f857d8717612a12e524813251b13f4dc59cc393f28454d4d47c2549a89b8bd515271bc4fca38d513649c4691d0a097a4ed3509f85853f2dc9b84a952468bb4b41ac14cbb0bd14a47847a561c42249690615e3b82a9721371fc528a0952568b593f17651d2325c5049a85d8958aa08d584a892b2e456a6e2ce25d471352945544d94725a9184d43d15a8f8a0a4e15e6a94216e4d4578972aa59c2f55f13617b47c594a89554fc31d85256a085954117aa392714109f89b30aa096e49d4532499))))
(br 150
(br 142
(k 7 18 0xbb96323612318425d454fc2eca798e4a5411413742ba5949494114354c8f93f2be26c9b8312a798e5743b91f26e9a8de25ca10a0ac212a50535050af2504bd0c52a40bb26a4ac51af25098e2ea47c235654c44882f4a10b7252a089153c990c4a6e2829a8b293f0b79b525e638bb27e112a991b4d43b8c49354dca123e4a411b2353730e1220a22344a9424a4c75f4174244594a12829a89aab657c1769b92b1369f91f25253497095374c3)
(br 146
(k 7 14 0x236544bc82cd270c724e9794b5348f91a2924c827d410b756c534c74fc49c56d1b27e5bd2b0978cbaa648c8d91a15123448a56b2825c98aa646c24d4509748c4fc12b224a9a82288b2a625345044e9026383f91b16527e5bc9798e5097a0a32cc50428d511510a62844492b25c54543061234bb8772f4514a88a293a4ac5996e0b491a4c5a125652416ead85ba7ea09271495442352f31cc9)
(k 8 18 0x2bd6105189f49c9b89112729a3629b902354c32a20a58692843faf65144680fe584d09810a1554a88c50a13557b1610bb4d5b11515154f1bc5ecbb84a8c554c978c328a0fe5ba8259828c9392a4dc4887702bc9553ca2902174648fa12e1764a84a942244990950c92a60d646a9e29297846a6e0c52442454f1352042b426aa79765085d84095116d531491492554126429e408469421271534d4288813022dcbb0a120c468a326448aba2a65745753708d204234489812a214426a2a81e4c08aaa988512a524a11aaa78a78c52ba12a53ca28c554d411bc49c2ba4694914f11b28a93902b584b0684810a31665844291a08114d272a211a4c9422453508d0468952854f28a11a2552725e5257d0479761dc9730cc7)))
(k 8 26 0x12e28e0bd28aa897757c9d9922aa9481662e250aa25245c56d31c4d95f23e1660bd31a2cd2b0ce11e549461526382a53f5b547054946151284c725c18ea8a8a1666e8c5505250c909580eec393f1666ed6531e4ecaa9425ccc72de57c256a3844951256256639733241424d92e5182f5410ee27d1f059abe488599ba9292f4d425c31c26c975051d0b094f5bc9c94118a9b8ae95f2b651454d5125e4a417a92a3e988b39471472e20b8aa263a564fd731512bc3428da922a20bb5cca498e5c829ea3952524a68d08892f4b48b9a6aa985d8bd1368f8b785cc5b96f0932bd2b23628c25e2989f951524bb14b63cc7097aa211251d4514109351ca994627e18ea8a722a218eb8ade5e852c26ca1b7612695a921465e8379125985d8a297a8f99228a15554d350b72925754119302b54b28549079534aaa6e12a8fa529381672c6a5a9ea48a794512e5d84d9455ad23)))
(br 144
(br 141
(k 1 0 0x0)
(br 146
(k 1 0 0x0)
(br 160
(k 1 0 0x0)
(br 143
(k 3 5 0x8d17e3749b88b)
(k 8 22 0x2842bc5ac57942618cda4e29aa582bcb5942142186b5a6e4c826a9386382e4bd49c8d22c3994548c14263845a46418bb0812fc6e89680f8b18b92b69197712d26a9b84ca620af4b4c312320ca2ad625a5f86e8bf27e49c4689747430c4592724651c9d93f1bddb027a63a465146194715749d6b0dd4744b83f8972fc6489391d1264b45e5652769bb9a04aa4e2bcbbad630c13a9b8af1ba13b4752d28430cbf19225dbf040976284a58a2a5e17630c8e88ea969b8b5a564eca185da8e24652c6f09bad693b6209549c96848c9bad6508b790611abc8bd9632bc5d8bf1ba555a301169b942b182353730c2bc6f0c349c22c2f5271722ed2328a0c7514830812fc6eb2a04696317ea1a5a52c6e94727e4ec938c912748c48c508bf0f647431ca2b164fc4754b2769b81dd511862bd3161c2bc63895859a6e1ec3f89b29605d31c4755711d52cb29162c64d4af2845d8dd08e92f4b49b9061321fcbf12e3255d)))))
(br 152
(k 1 0 0x0)
(br 156
(k 5 11 0x14f4945dc93a568d8469526e923050c619ba93923127494aea3a0a91668e91b13e2f46392b0fa4952d)
(br 145
(k 5 11 0x1270c22d64b4a298e5c40a149cd513e24e4ca6a2929f92b149282282ad93d0a7a7a93a3a2828f925)
(k 8 24 0xa79870b795e2ee2551b16f50c9d8bf26e20429e51451a820b7a922deaf8bdae69393729e56cb2a3a57453d570a5544b3127046d272cc9d8a2a9e1dca182d97e929372a427a30c11c55d1d2cd1b0b323c5048326a4dd3f37418a4d4234634a29515b428cc52cc2e6a4a4e186a19ba08b2ba664a88458c723a524a58bb634479424fc418974dc5fa520bd85198695891152574b593b2a26e8812362b69289f17a4fd1f0ad8de29a45856da130ca48959ba063ab62644e8ad8de1364d48b285790c35940af13711653cb349cb69430b326ca14a45f8618dd2ba2fc9f953256c088118254430c94a36185474255351022a541022d1d1526e85093e2f49f91b47c2562cd1d11d22ca8881030cb28634d4ae84c8c357ca0a3a54447527136508bf20c2542cc639422448d0a92564b82295129247cae93f2ca535254b42521669392d46cc9))))))))))
(br 99
(br 106
(br 135
(k 8 18 0x1450934549685152725a31454a3a1652456708d23a9891912725a9084185492608311a0d652d155743994e2ccb38a095d2ec2a45e8b30b62ed2144c2fa5142f53b081316276aeb1e458a08b6252bd82d8595215f49993b23aa58b289d929122ae859a4229c9308b2a215d22ca112624e52c6f07659d5913b12951496829c8b15a0e2418a14556b0568b60fa29ca593320d5b0ad9520a720c5485b27458891116127282378772b24a41c93b0ca204991274cc2347d0539521224193b24e2764695a10656c791ec22cb5893a9624e9d8a8af60de2556d02da521948a98a14b504bd9732764cd1912caf)
(k 8 18 0x2ceb7a3212b4b42755d28454d510a94cc2a5352464c42ba2844ecc31374d52d2465148c8bb4a42c66191326a2262260a90aa8e9134dcc326618693893a5626a5ad4b1632965794222639823a61935284b282855b2ca899450e6a0861c49d412664c449c8b2bc28aad94d26a2a4c31768c84f8a90791424892b17691a42037a9a48834a624bc14e29689a8626652d490c349ca112711a4cc41a5614252425657ab22264196d08b4742f87304ed872842992f2da61a6a09d5e4a782b56d226142418408284832969a86f2425395e15e2849da4e15213b284469021bc11a5b4b88830811553b4d45cd8b242618bb46428419c46415446942142429661b45d8911192a42848c8bb2b42854930c8e8938a152c1847d57d15))
(br 135
(br 137
(br 146
(k 7 17 0x192106274a885b9763b89386b152b98274969761f4274b14640ee3591a12652d1d08c95ead91b0468b613a5782a22bc5b142ad89529628e5389c8ee3122588d8fa4982d91b28c224548a70ee3985092112a2a44e9765e83689682c45b17aa5a3266cc58378d60bc14c4109123420d6b08525a10e5486b0834fc8913f46cc5)
(br 138
(k 7 16 0x174cea520d662812d292041a460c8d4742b4409761765483b81022d95a464831762a4b105b14612a58411a2d95a4191901b44695a24c5483992a4653b1dc2982b23b95a5ecb8847083126ae91932ec385945b09659820d7313b464b0af22ba0e6569764c85743e86d464969872d614c1cc7710a18a4680da9da9a568af12f274a7)
(k 8 18 0x5047d2b45249914b2a644816c49a8213a5e8992768c82f5192761e417a8ca360d65694e1122640e6244a8a760b346c4ec731060a94843b50456c531272ec2524caba1acad08915a8c84a4ad1f4252358732f6524ae8bd0965382a457a422ba2f5192744bc5355309d86b081574ad23615d56c9da3216e44a524fcc54b42a42f4a70538915e51916e276224a598a17a17a2c4b709d2a42a4274b11668c83b89d29c296245193155d02446b1bc2e87311b0a4962162989611f418a37ade11b1f45bab20fa94aba1661cc50c62afa5642a4bb0489065b93248cad1450608d2968af079242949790b32742648c86291a2dc4644b5f45749094924c52c315a12f44b559161276485235051d)))
(br 89
(br 98
(k 8 15 0x25a8e97b096a9259c50442a3a4c8a2a6261c24ebd8949734ed5d03791635842a4a0d6ad854a362ce5242651d0a24b426493a8a23a328a484ca3a3c89d9390b747449c2651d11c14e98853a32b2aba11129ca2b0e2322e63b8a4a3a92922040a8aa092d22a12949c5052d2864c40d23c965514a703b08122ca0a9a14329cad9414740a9505674445cca99292c65141751d14162c8da4a5785843b854a928e97311d4c4474a2a7a1415151117925247498823aba8a84a47723628a9e95b494b9)
(k 8 21 0x172264578a70b92a42984757926e2764549baba055561184509524449892914b2ba4651530e578aea7a11d2349111b1724444897349456d2d092848a2a468a10d25884e53b2b64b5412741942bd1921c0349228ca4e4c4c914508d09d89d8ba8a95e50499087091574454af2829389481d8bb21c57450c871421dc8d8bb0f62f257843a82296b382788316e2a4378af0b61ed5b2640f64c91b14c56c15b11237837afa444af0ee20c990774dc61474ad))
(br 83
(br 92
(k 7 15 0xa994115b5d52103c95a15a2a47517513d06f2b4852340f6428391164ea3a0aa2a41ec4448e8c92b4508931161f442a860f63883248ea762b44986b2351509ea8a2ce8e8525455cc27aa48bd2e69b94314509ca3a3b93d4c44a4499512340bd5148e89d20d1113d14927a50c8b0b3a922aa5753d52c35a2a6284688d85084591b1c47711a5e9270830831dc4698a26e2f53d16327aad84a53d47525)
(br 87
(k 8 18 0xb3a3214c5489e89091d13d5249890a1214f5450891792824753d13d4456708d254276262ada425252d14308d254a284aa7646c15d4b47912a25a608a956d19096abab988c84b2862340c212d2a4891bc9e9191211c4318f622c2245ac8525a0f64655b20c64a4a5e8999432962964689488d5cc2343d08d286c5859c8b5ac2385107704991912222d6752c24ea59435ec52cbdae611ab585320c2455b1431692924448b0969d85343989650c6f03ca3a8d98a08559c1f42b6a582a89291aaa82048d21449442a8a5e89e91d1e42966488d4547b18a0630760f6bd96b03b56c2597a4184647b12f4c51b27451c1214b4551291524288cae6222b384448503997b63c4485d1434445547420c548c9143235151ec4c40e69685353b4548ca425ec4c40f69da862861ec2e91b2fe2b6aa919474b3aba27646c998c52f65753d0830e61ed490ecad)
(k 8 16 0x58c2a55b13349d5905eab2a18c7828a6e0841457d1372b660828d592846f15b15a46d230c514b2c6a483197a2343c8a108b48c0a2285650c55240dea597ac7ace079314429410b397a608a124c0d68a849a9a4f49682758b49412d63041111464314a48951422f2969165ad2711956c5751b09d14b17127a4992308b444c54744481ac5f14949c2047322a5688c84f5691321161b84c89a24d1513125246490a5a1494dca985849baf24cc448c149c18a9b91a26e588a11520de8ca3a0834744647306f252464c514224d5b4ec91)))
(br 155
(k 8 16 0x5cd390e64f525292444989292e4438568b93144f53b0ad24a968508244872ba1ec52c730399224b95a1522b49513310e6084e9492e44f459422d5916e4f42dcc11f4bd15d1264f42445ca9616c568630d61392dc7315d46cc54740ee24a6281e5214f41dd29139584b913b4b4252524c52324845e95a2224b44b52715a274574a99214ec608a11252e4910a10c152c4e8ad0931ec12a3e89d07d31426499a5aad85b9492225e4508a59620f656925244116315772866cc9383c94962c52d112e40be932568a1174888930aea5a484508ae9625b8888b75044843e9820de5c83e8992f53b47483)
(k 8 18 0x24a4cc2384b51111d112578bd08d2e57b0d615e11810e4ccad17a17a0c24e51d22a494af1723d84317c49473047423a9995a578f61cd4b09d23a504968c115925e504b988aaf64f421d2d2b44745c97a2ce928a591122a1728eb161ac62a4e0fa11292ad609923a1325e8f610e504610e60990843c8fa5ad3b0444990de494870908de22a2425c94123a4c82e48eb0eae8bf8fa9d871d7b4cca5813ebd98b10e3d96b276938aa94526623a194ad1414b44a89da2a3142e5252bc3b0589222f445438846877254574a6ae65144ed3d02548d4545f115494398a292527227e4e85ba3a5e97206512d2dc8c921254254c12220ba0ba5b91a0e2448810b7244234a12bc2bc2b84c4579623486f0b12043a8b92822f41225791a0c125a514b693b2625788527c15d1758324627c3285896e8e824648a3a5044f8489622f4429321224442e8811821f49d3148b)))))
(br 136
(br 138
(k 8 16 0x6196913a12a57821c9513e30ca90508a90a91064a93d0b113e6297223615243a3a06d2e47309598a53c4f85c93a2368e9229186185d13a2bc938690bfa565245ca3a23a23a5c89d15e30c831bc2549181ac8724630d2b09529c97007325a9d9069193327e2bc61835942a194f08ea4659830c832922545c84b49925d2b2b40588da24d4f2dc53c2c54d14f4b459a4e077245310b117453848810e458932dc4ad231dc2dc7f14f49c2e421c6320c1fcaf08b14f49ca72740af4ac4cc8720c3594f0b923c264b308311e46c4b8a795e1322865c96751ca72b4c9)
(br 147
(k 8 22 0x998a915e26a15e4645d96355415e5388e8648aa9a8324550ea4c891020c36869284538aa2441a53f30c226508ca26ac28509b32152d01e4a39794b55d0873244e9212542cc244579064b4a39292a20f636cc90af4d461a8a25a2448996b29e4cc8c84394291814c474832645046f0834cc5392e568a79330972b4b90970a92852514124a464112515250830a722696a3214544c41a6a5789a92506b16cbd8db25c324908a793a2a4b924613325c29caf474574a89422422264ad35095a8e5bd2d24a1b4429450968ca0b623c89041a5a958a72322a49730cbd12b05791d0d251c4589f4ac5396b2f636d2d26a1294649b8a19372448992d514c5)
(k 8 21 0x1422669b94513725c21c26e998992262aa2664b9520a2a6e5b9131fc4dc57abe25a18650ada22648c99a865684b8a909718c4fca12e51d14116b1134fcaf9574b53511332430d4724a23a13514251ca2854a3a9b89a92d1429fa2609730c9da66039a8e5bd1332447489a462265797a17228e2845c890a7a9b94f13a2bc9185483c9354645792309a89aa329b95f2622bc5945955d0a102f95e30c898a75743a8851e4a29851b6a79232b4514898952be1a44e8912624ba5a0b912215a508c313d2f537036c618914b4a08bd2a54f0a117291a3a17244c53d2d12a21c489928d8c5)))
(br 147
(br 142
(k 1 0 0x0)
(br 137
(br 138
(k 8 18 0x2362341424bcb10a14a57329a29646c15e9591b176b99920b65ccc50af12a4282ce9484e992b992619b0af29c2bc4e932648c509d15a428274c924c58828ea9a3694b0214291853891858a963154f0c9654928c32baa4814c2ec8f07329c5999212b4945390612e6187d05515e0fa4e88525e48c10461a521865382554f32419499284534649232349a82a61068c9231f4398650a61d42354f0a3075284539864a8c93045344a41946b29a4645352b24a469592466281422344ca6a26a60931254408b118a5484ac8311916c27c5194229e23c29e468b635e4ac8330c30c418a62b25384186d1522444e854a324c8b5a46069095234a88b71b6106acaa61232343ab124d453c4092930c6f14d04c8735444e8a113eae92e2a629c1cc9926236cc92b52d)
(k 8 22 0x5044ac5d89d14f52c90849a321123684e95218b2925d5512422e46489d2842bc2e5555bd250a12a29b8a0a465e92902044684c8509862baa79bd0c36141f577246a584d46b0ec5746189629e30c4c8a29668d8a5842a9e14b234c35242846197636d2915330a0d24a8db0ca514c1864aa21d49f935504ad25629e2aa5e82f4a592a65cc19792a2ae85bd532b25e52b46403f9423692b0a92c54d1514bc4bd41151275254b42a69481f52913a2444a8c10da112bca960a724d1b2de4ac9784a4a695e2965652d0af62c256968732f40b116d4b5ec4b44b48d46d190c14d42929491948cc5))
(k 1 0 0x0)))
(br 153
(k 1 0 0x0)
(br 137
(br 138
(br 151
(k 7 15 0x29e5d84b4a115e1629d8db11c235730b0a5a4ac8317312b20c20cb103e91a548bb0bb48d1911926a284548b925c26a9688d14e648324509062a4538b32364ac5d85d8a10af20c538b34642645bd2514e9193a05305949aa365086b1194ecc316c538958a725a36c83039a9e6482655d192284972465682bc46824a579069592d464918db04746cc5)
(br 159
(k 7 16 0x11a26a61846962073234c10bb14c256292468516846d9311bc30c830cb961284534b706f26a234b9a9e286d18645350645355653b17636d872b42a43e93a0fa6281b4ad13123499050aca9288e89a9491352925844292b53c8d02d93b53d2d0b9a9e2b44e88d0c629e598832842925897d0b12fab2a4a9180db26a54a5a2c49513224a5c83e8bb2b49700ee4e84e8de5ba4a264388a7a6a21452c4c8452342641bcb32b42cc4e979184c9)
(br 167
(br 100
(k 6 15 0x12a2bcb885d94b06b2345bd2b1bca493504091abd85d8a610230850971264234850810b3087284234811bc2146b2b452c5c535286544468af13a5384e85945513b2346f08e5cc318712965251b)
(k 8 18 0x1821821d8a3afa9d8948569350c13143589ab4a1b54b13548ca69531292ba534bc8a697b5a4254568a71322a53503ea6aa8a7615d1029491d18a1514a54946d2d1512ea304264a68518fa1bd2d13530d2b035aa62528d8b92ce5c448d2b0b952c8eaaa0fa2a43224a4a8a7613516c9da961ac52d1b0912520b660a5a5684ec772c42c49d13b2361229a98a2fa2c4c9860aa64ad4d464146568b997f15215a958b983487f2b56f12b48d2d1232c4c982b45998624c254589761762d85da46c38ba881059a3a4a430d350c31242cc618c612a58a5aa584a58f132204588932fa564b2894aa28d846d1d0fa2049292907d2c45393a17f21c21caf14629c4989d24660850c30d7b23654495a5a18710e9693a2baa5aaa03e9465893511a264598870af30c488a58b10da2644084891a246a68469292b2664b08814d4ad0770fa1acc1464274a691d2e4a1))
(k 7 14 0x2648d09927429c9505454b275250a9a9627646854a4229c544628d62ca08d4d53b30c13a2a462a4a2b4caa5626a1622b44d58f252a5aba2961325097613535ec784cb0e142c08929922ca9da368c8494c90a12c4468930ad5246192e13a276b382a22c5652746288d52cc38c3b121a523))))
(br 144
(k 8 23 0x4d4ae8c10d21fca116e9b89192e5684d4ad50450416b52cae9531614756528632429cb684ca6a948a1aa260c5ad1b05514e2856315b4fc5745dafe2ca54452d2927e30ca6aee09d90e0a9474a12a21429a89708d29c29d190993253708ea6ed1ade2b62ca9a92b292a095a9692528e24a13226a25aa0a46284349254fc694af12528213520c4ac932e45045f147282a686909aa82554b092329a3985b93551456c92a5a648302a3942618928cab1a5740f2b2a8a1a4a889d4642b66194147459453846531172296b684694e2964b45d8db2d64fcb688d54d3508ca6aa284b84b55d14e39a3a0a74d4ae860a5a2f864c5d91b4d54103faca1428e94528251c1422ca4b95251c2245692d5bca1a6a079594a8a326185b861a5a504694dcbd)
(k 7 16 0x11d2ba5245e81f52923a264bc98a256b2821529544594a915d1252aa594a91252e65ecb8949252a886da7e24a9a9420aeab654436c5995a4a44e8b998a96a5e163495470a784fd5d050aba5853515d244a29391395b56513a29e62979475370a10628fa9c8910bd1866085ea6e14f2a25e93b0a918a53caea6e26e37a8a1264e8a98a989bab24ac4dd3508d2c56513929ead82b2aea9e94a5a11a2844889d4951908c9352f49f92909d494c9)))
(k 5 11 0x958a1115474454474bd48c4ac11d4dc971722bca922a1c51b115053a2a2f4a2a5a4a8c5)))))))
(br 96
(br 135
(br 104
(k 6 14 0x4a447d270a50b647c6586905a0ec4687517508714e49cb394a282908951424e85b929052a728f98a18a8da3a17d294bd)
(br 144
(k 8 18 0x8a9312748d8813249482751559449d55052916a683124ea2a2949891314c13e25265a2aa2ad64f44ec5144594311b4f54108f9769892726e44c5297a16f11656c9303793a5b8458a1ade5148da4611694a3a05497a4a44509e97a23e9681dc458bd4747550413a8e847437881504bd1222e485050494a5aa292a2941162549d1024a450d5309d27d1509b2362521a45794110a1463a95a2521d48119211d26c4756f26e5e84d8852624dca194a2262f45b8b92865bc948a54e44a5270a4a5209f1164e92915a1891d4558729c27a2d65054509d49c9b97a454438910bd44c5c844d154a579)
(k 8 18 0x13328a4e84387d2262dd37029ad25282fd3346c1729993722c0b91d49b91f11b594ad16222d4906f14127452426ca746cbd09324629c9f47411b13a4e53311d59cbd32a4c4969414f4037a825484f93a4cd1d0295332368e85284753328614a4753d2f25ac47541274504938ca2768d93628a5544185f23a23aa097944c159154812824744b4652bcbd54c0504b911346d4913a2fc52a3a1415254d0be9332828eaa62c4a90bf27e2352d27a6289889985154d2b2153524b289d2b29994a25a2344e9621728e8a4af2548a745450529)))
(br 138
(br 153
(k 1 0 0x0)
(br 144
(k 5 15 0x49c9d0695aca711914c52c450a7654c92465e429d5d11a30c5f86f)
(br 83
(k 5 13 0x25c46c2bc2549184aa324b8a11061534b48d9928983993e9a84aaae1064589d)
(br 109
(k 4 11 0x8d898845a5a2ba8d92b234a392f12e2fc64923)
(br 84
(k 5 16 0x30c97af653ccfa362044ea5a23629e14746cc34d44ea3248c26a8c94f13a4749f949246a2a262fc3788b)
(br 97
(k 7 15 0xcb0b92944d8244b919449ca28af8912e49484185715a2344752d0e611a5ca6a554a992a146146959020a6a8e21c51d1b13529a978a2a4e4a89a95a8c89392952423e32c8d94a09c968392a629a4094911b24e1fc32c948b925c4d8810f225244c8d4d42944d4245132928d895a525089a86b865a4e26aab93d29455cad4649f)
(k 8 20 0x2048da5a514918295450b92349484fa360f48b02e495234b2ad605b27caa8cb25a3245f852ccd9161162984592e2522e44e94213e308bf192ae9792d69f8ae88d146a988d8de102a485b81bc9d11d4a48d88e9722964a85cabe45896a26226918bf08b02bc9522c22c8d10a44c2c84293e3295314f09223a1c48b13e5251b02e8b722c528590b6234648c88de18c4f8bf1064e816cb089111a4d494916254b95740af172ae83885745b28a5c8951221fcdaa9614b2be1da7e4591309a91612a8c8bf46c4f8ee25a0faa785c82f95e458898c20a61c49f204119246a791a12a14f2bc93898abe468948ab97228c692ee4589f5ad2b)))))))
(br 147
(k 8 27 0x5784d86111f30c5393e26e08b26a4e55d2825786d0af5f52b11f34411657937095214588a727a968db09a8d113527c26cc335c2bca72b4102a085392a53c3e8a511f30d132460570fe3444dc5f0571bc1bcaf12e1163d89514636cd70d61a25389b0db282899424c41532bcd72622844b49f94927ca088f9a236c91a520ad2546d99213e53c4ad4114e4a4988a51a24e89693712a5051908d24662a3653427a0a715c25c4589f1241442b84aa29a1071316125570fe09b30c1cca7226368db0a088b2244d826c6d29caf35c98814a27d352ba4ec3486f28211261a6e2464094d0918c344d454841622a6a891f26e2943a8951530975454546cb392b27a8c85043687f0de26c26e6b86f29c4653d2628d8cb0be2944193a4ccbd0b88b7aba28227eae86f29e958db35c4dc9a94e26c908832464651d)
(br 153
(k 3 4 0x13f13546c6292d)
(br 150
(k 7 19 0x14e9488f85794e0c34d5372f430d410ad4751316f4644e88b0899374d41365e8898bd09f4dc9da6a54da106f1364ac18c4bd131369ab6e26a44c35d5114e11f17a4a91326caf2be2a44d425ca29352f45bd3746426a4dc2f55d25653d132528e85e94f23e17a9ba920af116194aa895234af86b95211a254a28a11f4db09b12a27c8995f2524643e86b94e4e889889935234a098a09b26a12e61830cbd4dd1313a14e8c91d2ae4bca388b4851b)
(br 137
(k 8 22 0x1352325cc5785386184c54718657429cb7846cc35848c8464c314652a6e9092f4d42429aa7e26a30853a9a5e89d12b03d89f08da6e618bca3e4fc9797a186a685e8c21192f55d4d44ea8a1210a997a3d84dd2130c30d2f0bd1853527e534ae95a0224972e64ec2e41126198746c9c89d2856f2529b82f44dade4a4538c21869791f2464651d0c353c2f45392b026e61945484bd0a3a368c88fab22a247c611729a93129a4a40bd4d449a3629cb395f29e47d1d5044dc51c2851d4d47d13511a628d1)
(k 8 29 0x8c97a12f464a388c92b4dc2b2545373442ba8c9375542b623a4a8b94ac2f5370ae9ae689535049184dd1906d4ac464af17247d3927623228e1652b6bd9364752b2a234545029cd116228c3a83995a2bc3b89f08d1a2a98564d117e429ae4ec5c8ae86193b17e688af2e2528ae9451a29c854cd147495a7a4c413d47cd14a42fd490439ae2e49889514a2b4a284dcd722c8e86b95257cdb11f4841452f42baac8b4a3258c4a4ada8aab8b18aba6e9789493d2bc28aaba5617aa3825c26c8b0c34a4244d1564344bf30a8f9ae4ec9891d12f485350508ae92b15509729d192f44a89f35c47c8c94a09b8de1dcbd0ae9ae4589f2569e93b1724c4949212751b11d28223a26e0bd4dd510c326c958a89b6159575350a89b623e9a84a9364ad6b0af0b92564591d09f5446182ba6ea09ae2fd1b4fc14e55c8e9a24acc5)))))))
(br 93
(br 135
(br 104
(k 6 13 0x914944d8551744951108a2542fcb106f4e423eba8cb0ba4447506493a4c44287326e1e4bd04ea421524384a922544ad)
(br 144
(br 106
(k 7 14 0xa291d2b45f92712a2e49904c8bf2742b51f02095e57c93b022468e88b12727a2648e972a081fcad0d6244a289d2a214a458951722865f82bd1d28a1411e445a5a30aba0a522624e5c8f24b42ae4b47912d2651d17a4c465)
(br 110
(k 1 0 0x0)
(br 146
(k 8 19 0x2aa8884591149c98854c9b02849112e4588506946ca503f9163b8af04ea8a5c84594d4c454c8109d2624645c8a52362649525a64864951236214b28a996513e1c49d25a898529652622fc4c89525a5494108927a4649b91125e0fe0e646ccb96711c3d8570189361368d92e28e25c7744c4b449aee0a926ca1851c4b91227c465670b609325c650b71c42f84b8ee8988991925446cb32bc19751c6f26e4bd310af15306f44c5f44e55314d5154313e4d84e99608e5993749c2748f850ca395327a1268f9369387726e0771124e94a236598a184bc3494526c3293749c6112d13f29a51d452de1450972749b1471cc51ca554c26d1b44c46c1a49793a5353132426c5b49d14724ea98a889d4649e937284bd)
(br 160
(k 6 14 0x26425427e2da8d88993aaa9750b74a51d13729293820513514ad09b23a5549b9274f46481fc4aaea49c275652aa1752924d9534741042dc3f8d247513044cb6a5a554939472ced4a8a4dcbd026c9528a56c8993d274b9)
(k 8 18 0x204a685c85d4b91bc73d8d1454f49b8a297a17a5d4950bd46d5d08703b2224a49b14a47411d2228aa8647c1bcc926e5c85ca7a15f5d48e97a4e89d84c51527a54c949111651574545ea76ae85491d49c17a22aa1aba22a8f937515b111f19628612a9d93113723a444a29192f42948e91b2a55d01bc9d4748f93d2e5a30659924c41b414550c9891d4549d15323e4c48d93728a464bd5740c95744b8a54549b9722559502751509b2f55d5e423a1369d9452f52d015226cad1942289f1168e91109b04b8caa297a05495a8e8ea17a26c8505f93a5c84a48e95a4a83c82dcaf04d294295294742f4528b927447454cbd11d2752d07f2142b48c8c92542a4b088e9721525685f90a1924aa2a13a46c24e8eac24649e8c917aa2aba05293123a2855d22628a6597a2e45f8a90948c923aae89f1528a89511d12a2845fa5aca832cbd1924a4324949314541a51f0692949b8bf5ac99)))))
(br 94
(br 146
(k 8 17 0xc204492ea9a9a374508898b627e6583b9272cc9b82048d9921bc9b8dd0bc92e102649370c90c95247304b8b32bc25c30936328dd5141f42d846d453242cc6f1baae83744a95e236192a98dd26c2f24b8a9a4e2c51326e9690a0a98e22265b95e28a4742a24488fa4e205530ee24c2dc54d1311349c54c8991b54444571262648b9832498a8a5f47759c9b03782fa30aa68982ba6249c8e8c2898a5a5459726c058aa64c49688124697936348cb25c204a884ba7e324a508f897a2612e47c45a5aa998b236474a103b8e22dc4a8a10712bc28412d49d6f1a41dd1d0812948888d9114c42c4989110e2a2936ae93a01146f51c890ae011d272ce37aa62a64e91b26c13a8e8a115e2943982bd532248d8ee4dc13637996374a9)
(k 8 16 0x26c9904c425594aa89d5742bd3328235413aae9512aa354c297b153514575394f444c226b28dd574a909e89d5757115d14a44c6e93959c28a9985ba824c4504989694dc4cd1b04b51f4cc2dcaaa820e2a284b4392c55309baa64cd3904d0951164e8274aa8c21342cc5689b685410968f2c08a509b11b0952b47913a355310cb22616e2949b25c27463d5516e4dc5294213628442962aea3a11f5145142bd3d24e2ba47d1d14a4e89e8992825983245093a294b88a2a3a658b792d28a5485051d4dd111370612f296891a8228226eae8a51ba5496b2665442ba8e92d51549))
(br 106
(k 1 0 0x0)
(br 110
(k 1 0 0x0)
(br 89
(k 8 17 0x12709d22a5688712a0720f65689f93a4a458854c9d2e45244a44a553162328810a48a4a4e4bc8b0a9254b90872ca514ad17f1324e8a991315a1bc3b89513a51d3f454524a9a7aae808e0ca43894a4e08e9f8812b44293215e4ea5a04590e49c449192543b9370a11651372ca8e93a52444d2d54c1221161253d29a6488123a1b40da4f5392e418c3f8891bc28aa48648b914d525591264fd1513a12626eb2911262204a90475491142997e52a4a113524236578871622a65ca3a49541)
(k 8 21 0x14526e14213a504458898fa5c8e20ee1f49b0a11fc16557446d252661bc4945caa64bca511515a4c8a9a5a2c4a08398b097246c5784c95a5e4a0a3a236508a09331321e41f41d4b92262244d90e2221110ba4d83a9728e8de17e10e1111bc7711148c65a3a23a89a4a2dc114224137494aeae2388b147415d5f42bd1b15d4dd1d15d4ed3128e2a62fca6aa223e2629296b29a5553911b079236b493b2a2888aa8aa8911628e8a38ca5843c88e9370795dcab9474442925f96726eb59315140e69983884397217e3b8f20ca9291302090e1dc6f1650ee65a2a1372264495322a1e4b72944ec26d1517244c5045547506b1364c84dc774cc0aa4387d1721ccbf474ad024aa9a3a4549d26e11d495132853f2a44542668e85284dc5c94a504898998ea8e88a9372648c82b4994b40fa52aa63c84451d494a912e32495)))))))
(br 110
(k 1 0 0x0)
(br 138
(k 8 20 0x14a5c84b84c99227e0a109d254428a516690949325252ba30d130db0a496636cb593348cb10439472cc9a89f12e9684e9522ee59c4b8992fc04096e15d2a461a4e25ca125213a919211b6898952665684e9330b924e4741f49f13a5c4524ad11d2a4264bfa4236d230a147c17212e1f4a3a3623e4eaba15f46c4f93553c14355d4f48c2769fa4a14915a2469f89d2a496a665f81661dca148c5692a24626224a4a4a504592d2c527242598bb92327451493a3e24e999351b664a220f20fe9085b49b2cc9693335417e40824e15a21c992ce5e55324a59893a421352cc619aa8988b03ca6a4f85096205846aa8a4c4a684c89d2944c47d44c658f22c42dca12a519)
(k 8 22 0x47453ca088e82a5372425444b9271b689836d2d4a45248f896a6e8895a23a9e94227e11d284ad48c2ba4b4a12269a83083086893a53c59913474950c309aa6e53d1312e8c815a4ba2653c5994a0ab9374444849893a4b45092f2a42661529a95f4744b951232569472fc2fc9b92d2322fa68a4a324484484af95d13651c9393528a11d186a289d15e26c9715214213a8e9450f21f46487315ea0a221429280ee61a222bc8f89b4b44dc9e92526a9184d4254c3444528888a54f4b89252a64851903a83ca728c86490a037a8e8c84dca528464a421929381844652104e9929387726c51c6d0e21fc2944e9420ee49ca949428a25c50a4e222c6825d5326a8c830d3711f25d214b40a32841fcc34dca79771362a51d44cbd))))
(br 144
(br 146
(k 8 21 0x2266493a13aa9822d4513a14ea584b0c932c275652943251b1131925c82a45ca8a8894104e9132e493897b16226a88b591325aa991b0978a098925ead93a2d656c4f8855442dc9394715b6c45492d54c56c16c3d88b2ee58c9696d296a9931093aa6c58b584fcb71ab51d5b2c623e458ada96a291222651c44c9b2628d82754313e37aa88a92e5a909b15b03993616ca593abe8a0ac617293827e4b497126898a746d9714309d1534b411220952898e48c4834a8e4e8a3af22a6648cea825454512d5951918917727ea9911116286a58a3a3649c5ca7a5e8dd)
(br 110
(k 1 0 0x0)
(br 106
(k 7 15 0xa193e25454ab6544938ad9020b62262f23889552c5088d264264531475ec514bc83d9795ec3998b11d56c2883d942538296a296316c4689524e07916c990a628453ad614307b2a442ab649c50c28ea28b2a9aa091d52c988508504a91ec988a3a9654450c4b1530b31ed2757409620d4b5ac6f14d11a1745e92d25e14b53497aa24f44bd290b95e4296a2a824748b)
(br 69
(k 7 18 0x11f12623ea994111f66c54ca0a860792aa5154314309a4fd1f2e53d15d46c11a32e0e628a659524c51d1428a854ad6504143514a9a2abc96508d4a4449192364a85751d08f9195744193d2a620453a2a4a48d94a2a646d2d)
(br 83
(k 7 17 0x17d44d41276174b284091a0b6ab65ad4513b073464952aa5e89da222b644d290a297a46d311421192f4c902b6514a595a09b56ca593b2746f63c2b51b08503c89713a4c88d2b57d0a1ab68884297215a515294742224e9530ad03d95aa584e9968e88896615a4086594213b2d62322b5532045a45691a64856a520e64e4b945427607b2344d8632b6ba9650a9a825e5552f42144ecbd4b432456a2a9e88d91d22a32ca5)
(k 8 17 0x22646d2d12d5d4aa85ea9215a46d1f2322a647c5951313a23e948598d2286234b90692042ccc91532764748c97a2762365988112e9e84a53d49c6f11f13b2b613e4d8a391b27611f57cb68de5eb52302c28b323a464659672aaa284743992711311305babaa4a3a465652b4428594428e610a4e88994746c5c97a11304db2eada3a49d5509495344d1f09723a2824c48e91f23256a8a286504ae89d23e05628a9381b88526c2147709724e8f97a9e82cc8e97a5281112b54326c11126d5d47c2589d8b615a5947b04e8811725fc6f52c2b454d1f252b582dc9b14b28a5acbc88513a948a519289a2a13a4bc469290a50a92744694127a4a51d1423249688132c99))))))
(br 94
(br 136
(k 7 15 0x7b13e56c58a4a11f2757d1023748e847c9d46d5d09d09d8832753f5a450c9f855d4347c47d510c931493862b0e5b419ca1839aba29c9d047d3f474988c2a4a548ad91d1621e48f93d46545056d5d27456d452369684b862ca8a3e46c30aa2ab627a538b3214514611451e549)
(br 142
(k 7 17 0x11f11351423ebd94b5646a91b09c96e04e9365b86f32e309571aa46d5b039847c712746a91b56431096aa65248f8a215b3545b9264f411b5a4266a593b236a284e8da6042747907916e5646e9522ba8c9410a95241cca28b90b95cc8da7238ae227e4bca193b12506f14e27e898b32ae8dab62bac1892b4e4cc8f82a49c9552e5991aa4f5310651aa5244cc929690c61eca094909b4fca908d952ae854a7213f12c85099274b1)
(br 146
(br 84
(k 7 17 0x3d82d87b07b29c62cb29970970f6272504afb2e8d96b1dd1305b5fc29c52c775cc14e3d828e898f6594ada96b384b8232ad94e3da8614e0a70f6448e60ee25a3e12e1bc3288d8f631847c7718b50cb99190ca14c8b08d8a6224930aeb16082026a2aa62a651d1b11b15d4c5650588ca46c226ad898a369f88da922a21942c48154c46c46c2c5531742586a4b82588109d18a3789f2e4312b885110a2e451d5929a5dcb28710852ba4fd313749b)
(k 8 17 0x8d94511b23e2368995b27227caaaa618156c9c9134fc50c44d5311356c23ea3819244a825a451c62d275442264dae2a98a994b2ee47c770c55745453d13d13609b54d5b2aa5ac56d3f59c27a46c5f52f5c54909b089322a994b2d612c5651b5cd4511b28a2c45948dae21025445896554c574b39470fe49d59046a8e54c5897223626cb39452b249c54cb950539214316bb96525e08528619c6f14a27a47c8154c0e2a9a3611347c4114d0630e211a2b238a262955315359456c24d6b15946d71052d1354d670308d2514528422e61c4528194648c22948caa61884b882a8856d454fc11f56d4527252c0c2b4a51d4526c47ca3b2633a9c94b0399395ac2d94b49c27d1927aa989c9270a98e2a8acea083882e93620412e4d91b254b10dbab646ca18ad85b574a598b4c49d))
(k 6 14 0x28230e47ca913e2c5450a1abe534a394b0e249cdd1454f42b62cd3d040a821ec4f8995145893a2b218a2c54517d60414a6e8c52aa534314812a4b88710459023254108125a4e89987913a9eaa616622cd5))))
(br 89
(br 164
(k 8 16 0xbc8f2324812362e49913111525a9482b5152042b51b0ad3245caba0aea3a8d87711523a4b53d12932cc50ae94e444dd11511547415d194ad102214514dd14a4c86598a3789691d1794546e8a28b2a3a4b429c2e4774544a4dd5741728e81228eaba6284b45398a9488e9ba939160a598a18a6591b1dc32453145142244dd11b4b42962e53d454374a90a90a925a6e91b1941dca19272b64d829a8a8c55cc9513d0ada7a27e295512226e89522a4a5854943022b52922249541)
(k 8 20 0x5454511d2269d94717950c25ea58aca766a88ea7a23a6e8899434b403daf6b294b2364e92927a14a28a9491d3142f23d9aa2766e8ad893a3296829a555193146a95b0f6c38a192706a8f649d4b4543743d85653845420cc51ba8c8968d522a9e97f2ce2ce4e44f51d24e2ba5ecd525aa191613931493889a524749e849d294b54111313956c9e91d13646c16c52c8b1360b6ad89c88e88a5f51b15145426d275cc5149e92928e17213ac8a9614251cbfa362a2ad864902c794114724e96a4a043a3a07696a624a42344d82051508d8ee4e9412a464889931077474ad09d15a9e88e9ba4c80874548eaba628dd22c4f458d470dd0c519ca9ab61ec4584e832972a583714504bd7322601ace1eca189b1dc1dd1b16761c050a3612c3d8dd1dca3ae6236458409360eea5aee0ee1ec4590e13d25252d772b661d7f4953f))
(br 159
(k 8 20 0x15a29416d1518a4b42542e48e81cd1514c4754b236ae88da8214156c3d9ab14746d2511d0e631a2624a475110bda26a184c88e8b908a972888ada365688f9672b64e8504ad2045148d91529a5044ca4a03ba828898a1326e85c4dd2262b655d1d23e2d68a9624d8a28388a51622e22645143b94a61cbcafa4e4a08a111a8e92d032a3a6285c51d1471361323b9624ec475311254b4dd07b11a444b912d5842c42c48888d264444264b9a3a2c2528b15142c450ca291f2657d0b12229288e9728a9960468e223a5492d1364c8a1097106588968aea3a0b58ee8a91d296a1850ab62ce898832b405c9962e91b2744084a8cb15226cb149447c1524451d2b54111b1421a732c7d29410e0ce6591b494ab86512507744489a826293e136222314588b91322044691b0378651026594a548b39ba20c8b)
(k 7 17 0x25aa98e64445c88e80ba8eb0a54cb98ac8538b19368895aa294d08b2c4114b904a97246a2a08b0de1942e49328228a88a3a628538c525e4e49697d17254c5052510a234810ada3a26262a360888b122c898ee23a3149299652856d7917115b56456d1d0ca53446a4a29450ca894b2765149c92d32cdd)))))))))
(br 147
(k 1 0 0x0)
(br 138
(k 1 0 0x0)
(br 112
(br 108
(br 106
(k 8 18 0x4189f04a8b21444f83d296c88a916a598c12fa0b52963344a89994b19a28a2528da7a5988d9623054702cd752da634b491b4f49dae243d190b513346460929152b085889529a2cc2528d8c151d4909591913b2ae28e9594b0ba93a52c4ed3d4644ac4d03d194951292664384ea5e246524cd2cc464b5182aa848d631232563344392f2742ea4a84cc6f0da4e99946408aae96d0da2a4cc97528abc89791f5c44f5692360b325eaaaa2276a684ea8209d2cca8859a7a4bc12a59a322325a89e9629495a0ba2b4b9)
(br 102
(br 136
(k 8 16 0x1c53110a23c6189914a2a44e8478fa055a626492b25422c4e8790fa24448ca696a1862553514a8c84889591e20c4ca7a0e209d256bb94746497851d190fa59451c950be92a9f8a553412f4ac4ad4732220c950ab2d46447d11b4644ac7b135135595610bb5f53d05113d2544ec9993531a30c3da322ed452cc6248c93d1614ac27ab2a42312464a885aa7aae84c53f21e12a2d48d94566c2c25a899afa0a7594652329e836d4545c4f5891ec5944c414e3da6646d4507b1cc5daee1191924e8b309346c478ab4d420c1b69f89921e3d84f48d92a2440e63da32122b09662ec45021cc95145145388510e23d311615744d4b491b1355756d145087584ce979242574b511b0b314e27e5596a544528514f42d4bb4bcad)
(k 8 19 0x12a1124c86495a909754bc9993f28e14e9d84bc398544674845049d2b4ab98545c29d2311746412b2cd210464398a76b4c2a3e29e274258870e62c5231414ac998a788ca3e52c4ac8fada61c999312a29094717927e29ca388ca1e14e90a762622740f65599248d2f2b453c5550f27e4cc989472562ea8ca86a681cc535191512862ad2118d4bc485452b44bd614f423c13a8f94308753c47ca7aae5448b8a193f22e1cc126126a6aee5fc5d88f13f21e538aea8e23e50d5754c2fa4e8bb1561b5410a710e1cc22ea193a58a320f6286559454bcad4d408fa6a50cc893d5b429eb68bc92a44d4124625ec395a2a648c15a4aa5e9881445a86d14f62c4c80e2b89262cd3d2b464a2e256a485684786727a2c456c2b51f505571450ab47d77043a6a186ad96f27a3d82557718d5154f014438961332b685886744c635772929a856a8a11ea6a8e28255d234651b))
(br 90
(br 154
(br 136
(k 8 20 0x11b4f412e3d8a736224c9d07b0998669f94707b27e3a890a1e568a58a712e0f687836aea13a25429d3d45c46ca297f51c2e48ba4236c9f16503da962ca4a93a36c29c8ba7a286a68ae14e15a5c8850da2feae80f89f023a965c88301f2cc5388b8e62968d8f62f25541ed192622aa01f1ec8d87544cad098a26aeaca04ba9e45c7b60c24d4d0464a72745caea0b92baa58ae10f555211b6bb82624eb32262a288795d22e2cc54854b5ab0829c8b3269e85ca369784f84e972172498a930c2e4d7)
(k 8 23 0x28456ca48951b42849d18d4f4584b92424c404b84369c2a95f2ae4f454d0f266a188b843aee54d1b07690890aca5a49f9612b45842422a95324655c89917155594b091b27e5692b4e42362b69c94327656a5227a43c21e10e4e8bb27e36d4354c29aba97f23e51c9f9b12c223c9f13f15a30a514a68b151cbb890a3e8d815727e4b8732ca46cbb95a0ee5583994e27e47a8635c7b07b0538f627ca383d8b927454d5714746c55d652b4619260f62424fa2e05561c8d8952aa4fc14e569576b4a698514d30c45824d7513a14c3d88b0e26142b4a7a8635a8b93e31a23643c9d11b6b42756d116575651629ca320aa93d2ae90887a9a4fcad2c22848d9320c09725352114e099a8623654a421249f95a5cc959611424f52f))
(k 7 12 0x161256256908a39112722de60a32090a725c846c8f28a44519292ab88c854d4f1474ac5da364453d0a494f14e2853928e50c888a993d28a8ca2e0a4a562ec60a7a2c2889171720c12a6a394527a8ca7e22230c9e8a70e620d23))
(k 8 19 0x2e84a8910da13512a5893a1ac2c47328e22c8f1921724f851d2b2ec88a3629c46ca507d09a9861425da92292b683992a3242da5d8c32e48885caaa4285c85394129e59c8895709d4845744e8419728b8a48fa5353908d9769e85894d27a3244e8a492a29c2c4c30a384ab0a1068b88b93e4e96d2e5350a511a21c4b89d07730c53a46658274952565b4b09130e25049082e92b27e2349197213a13914a48c954f427c58ac28d84f84e4b92744e4a509d46c5346d2462369e8a089c94d29521464c1))))
(br 135
(br 102
(br 109
(k 8 18 0x5583995e3148b845c8c92649451424d5309c92623e9292f4fc7311f2624bd1315312e4dc9b09ba26418278a9926c3826d25276b189b8a912f44c4d814d391cc0745492613626e9c8692048ca5a0972a624d4121c5145053913b1934b44e53f2b22ea8ca9a12625aa9a4a58cab12d0690f6499373060f62992f068d2f514b184ba7645d732bcad11725a10212e9b89b92a3269789b20c0ce4195604a8f24b5531362988f8a98c52829696344cb703d8ca15a6e8c514226c204a90af2ac25a5690629216e41b462563185483495a3985484b8328631574b4a929a5642bc50992568c51652ac2ac830a48c62b4b758c12611724c730a2a7e4b95a2dd730c94bd11)
(br 84
(br 110
(k 1 0 0x0)
(br 136
(br 146
(k 6 14 0xa130c1425580a2c8b022644fc4d1829b85598d3242652d59433256a8a1421c80e626c90a6e2fc538875944754512a308d5)
(k 8 22 0xca9693a13a9a81ed3509b98f0c6574b7853ab63d92b58426a3d8d607b09a8f65384d5844a8291ccce8b08b689692151412ab2a6a3db2225a01353524218c450454b56514e07a97ada28a4a93609d4d45388f8a75142d24849caca5153716a254c32b44d44cc2669a95a195612b24e45a8951f425a4ac28e47c61a7e5756104aa362ca585374d4ad61427617eb492a63452845ca111b0ce304bf14aa284e89b0ce29456ca15754913535403193ab0849949135350ca13213a3192a6043c9214741652bc9d16a2d222e0751eca3a7e4bc0f4c35145b92a26a45c0c69a8a730c4981b856d610ba9f8632de4cc7b1350c69792b2b45a409d5a49930c978b72be5743d8fa25645c1325685793316556ca2a7e4ac7b02753325624c5a8f65085094530d2d05093a6a8c696529270c3c95d47531))
(br 144
(k 8 16 0x494194a715e1647b15624c224b70c346c224153595253043045d12547c9b2722642fc194579820672ac399320ca264a70bf1565b92a0f609b4bd6d2364ac56c9693531e504aba4a276b784952d18c4b40ee8d84b52526e4ad53020a5a3193b59425a31ab6b181ccaf1364d45bd2d50c56c9d892aca8989d843a828f80af50d55474a988dade2aa1931dca9a8ab28b295522e96864c89a82204a2953296928378730b652ca98aba5a2f236a76236504a991d27222498a6a0d25b4495792628f92628655c5556515e4d435e57a4a1120e64bd654b42b2b2849a621269292d46c51496811c4c44f46c9ca6a13f1bcaf14e4ed1f30cad)
(k 8 20 0x8f85784949b46c5392d13a1242e98909b305491aa23656829c28e8da6e1fc398578bf4bc29cb524a568ab1255246aac223626c6500e52515a5151b2d2354a1013aa995a25ea394144c8f9450ad23e5157f15609b8f68d8b7182a48d51350ce1654d46489a30458a4a9c86089912f1823556916915a3557b18d26ab883a9254e496a6216928e2624dca3af25045142851b5844b48d92f28a9995a0a18ee988539252829984eaaa3d82545b8892c23d9252aaa485b9563555d09d0e6192274952aa16e19c6509d2840929c9552b41cc5089906313b0e66b44d14130caa95a2fc4bc9b4c517))))
(br 74
(br 144
(br 143
(k 8 18 0x5faa6514575dc498bb8d223424c2b54d31654d652d64dc2b44e86704e9552b4928ab0ab3145f825d1b04f49424d4d15e4daa62a624a2b68c88db2624a3795a2369c8e60655345591b05faa692b462a6156928bb8368972dd1b0735549ba260af28a2328d8ab0d6494ad093315831191363145349d20d410a09320852ad1b18209328a0de928a75044089f95355cad30c29a5585a54d30c565371830695dd4544446cac8a98a99592c661c9ba3624a20c8911955c4654d2d22829c95a0a08ce55893324888126568ab106a085e4aa95a2b29288354c59d65093106618af09b186cb83397e4c854c5793619c4983b833aa62bcab2dd35)
(br 183
(k 8 17 0x1cc4645c47354c8b852ca4a4a53463d4303496e444670dd0ce5353b1112ca2a89593731e45c494390991b45245f8ad1a44482dc433240e4b28aa23a4ad8b215630a715a3749302144ac93595252f2464ae89897947416ea6863d852268ea9229a97858cb716a2b51711d4446ea3618620c26c498bf2042b4898fe11209a568bf19433855c889362b4898c325c46c990811065280ed3729cc10448f630c3986915631425c5b46e96925e349111650894746e992093286a292f464ad16b15a8d8a49430230962321bc8e8c91124db7e5942f288ae232e9d86e89b28629d572dc9d)
(br 178
(br 95
(k 6 13 0x15646c11354c7b07b14c8501b4670d2558970fe10c7711b0c90c92ac5390a1dc7303196e4d81028d889132429862d2888368b707b11b2b4731821fc93)
(k 8 18 0x1390ab504928d88ab4bc0c65b8a095e4d86909329c5651114116a1562da5a88992f24a475cd22e4c8a6925164099495cd272515592d23062649c89c8d22744e52b29a55d5512b2249895a061a2e112cd8675e446c504aa8c323a2aa504be9675e4419322263292622e50446967336dc846d1318620c4689b8b29c8928928bca36236cc89ca8a568d212530c4956328aac84e5815a42d20ee8d91224c5b539275970d09992b458c49a561130e6191274931914fcad12519cacada13b14e534a296316329a4db2e9881fc9b524c9064a7e4ac978b7163494186928418a093930cad1812dc4988b8f624a9f9134dc30c4493118a524aa9825340ea5b861112294398af04c4930ea58cc915e1dc24c64912568bc8d215e1a48e94d12e524c308d3151b08ea7226a5b91b2923043254d27585))
(k 7 13 0x464830b72fc25c1a4832262c644ca98b718c20c6b2b45385688514e4443b8e616e2264ec55c73274928505254fc282ab97746c1ec6051d444464972ac0de5688106f274a991110a1025b8ab14e374af0a4a362eeab85695e1fc2748e9372220c54751b5ec18a5791352c1ed3b08b9532ee10a62a362343d8e637493))))
(br 140
(br 106
(k 4 8 0x1cc998890da20d1f14d1e42fca1)
(br 139
(k 6 13 0xa38b787316f2b4508af25e4ea3a25ead89ca4a29626c1941952515351c9307b44454d43514304889862a630c57)
(k 8 19 0x17716e2ee524535532be564aa96b504aba3e5748892525e079514558c3a862649294125e54c0f23989d09d12e5baea1412565b8990932b4af0770931cc5587b0af2dc2849746c2220ce4993a077274a69112dc2747324a28413b2b49d14544413a3c8e628471053aa64c82d4c50732fc2ac499112dc3146714316d55cad0970ee50a36a38568bb9a30730ae5341cc872b4cb98707351c4ba361264e8264a28ab30c56829871475110a29262aca99410c50af2ac2b89746c6709323a15626ca6aa620cb747d352b609d4ec2dd1b5bc11b15649a9a444928a382aea3aa628e8d8e62742649d95630c3d8a2857a3650855d4528624cbe91b25e28a3da2215917754c9913a2b25b4b99692ce274aa88daae5684489911115a389860932b413a6191b4454d0ad15315651d1b19c27455a728fa6a56d3f)))
(br 142
(k 8 18 0xc62786f0532bc1424e8bc8ca5a44c9261970974c56509b18c7b09317e2d47306f17b2924983d8e65a55b0ab8a0ab6499491426483184d93b24c126568b51cc15a4d8ca2854716f0c151cb48508930e62bd3930c0f22891704494e26c29cbf1252625685395e47c73039a6ebe84c87904d867264928ad0794e4524495632621e4c909b2bc4d071122324b2864a721283c85a581264612ac4441e5394cc142a0892aca4dc4e5110c94c455ca99655244953346c50c9b9111ad52545012e9b91b2e63ca6214e448325312b4504c50794e4a493a35535)
(k 8 25 0x51c4dcc31691421694dca291b1422d426cc91e41e4bf2560ab58ca18736a5650790a430c8f8721922c807d4dd65236da9752641ec15c4ac7b2645944e8a50ce46cc913751c13ab9a5e0af5ac4e895a3e61a9216d0bbadab493227446c3d9921329795a0958ce16a8d93f2644e8a291b14913a97a7262a6a0ad30ca387b13a4cc30cc517d292064aee2dd1b4c4cc8c51812d2236a48ac95a9b88da3e95a9a286126564565391491ed2b3366e8c882b2008614dcb78c12646494912b574a2a4a28a05fa8a988ad139524ac8bc89ca8a2fab68a293752499031a8a5cc9d0d2b286449aacaae8a4ade2920f69c9ba28a4c55b1452ca3252545c5a4d5))))
(br 139
(br 64
(k 8 19 0x59132568af0569262bca10dd1cc34aa297e2726282b44d42fd4550d650c624c9b0dd04d8c6b18ae0e624a5149b4bc1362da229255946e8572ec09a13a9b9792b42ca0be969474c44c5792844e4bc92d3144fc62a921325152530c4943085fa620ea1a52d14527417eac826c498c8aa62aa494c30de4c95a5a417b30cad1369c89c8d252565125136524988ca096aca9288d12e294295350bf14ac282652528655d5513a2a64d9492242b44942b55508d51432acabc8498264c3272515251650ca4b54928662816554c9b494988494968992765245a89754c7312510c06d1a49689b1325688d24c4dc5a88d9766184984d98662ade37521)
(k 8 16 0x2d9361e4a395508d86493631ac64dc2fc5084e9361941954750c18c136b2850ab6a18bf2ec264568e61552b45d8a709b2dc2b4c1056a360ca4da4a14927539131132399260b70bc8995dd1b24c2b62dc5f92629853ac613b1ec6296350c2b4730930e62dca18ad95e5d8dd0631651455242655526ea994326d21026c5b97718c9d0f623a15ea2a860ad2749a92514326c9309d15c5bc19c26d6f14e5685693a56c7346429c2b68d85947b64c1ec219572b60f28daee1babd92629222846c514498a717eb28f610a3283da4a51d430628a28c6495651264d89ba5e15c24c578bf0d239822822a36136398572ed11))
(br 110
(k 1 0 0x0)
(br 98
(k 7 14 0x990ad0b52652f04ca76969a914366425e44ad216f2ca9784b4a2a5e554ca82fd4559553524614b4826cc6aa6a48525534eca285b4c346d4d14d16f5549285552f28ab28b54e405217e5a93225e4492d12f12f4dd694d44d41322b496a6acc9552a62244682ad355a4c494947c24a0ab2d59928a1341496d2922f25356914a4c8590b54e511)
(k 8 23 0x24c449430af12d2ca3289789911224c328e247d250894ec2a612661a6a3043488d82651b5b43481868fada6149591326e9c864aba26eaa953594a18c0ade0b4adaab8a1a6246c8fa5a0e24c451591286224c282b8c34d54d033aca1655555313b25a155294890d2419434bc55c9f89fa6e54c4491f1862f2132325652864b52f494ad12d1774ec8f89daae27658cb708321c20caf126ad82ca4b5531862748d88da624ed6f23ea484c84b4990931d4ad192186448618c11122ae5685dc892362a6ada5a9782247716e292c297912e9d88d89fa3e15a9d88da5e9897e0e201296a634b69325a4ad27252511)))))))
(br 110
(k 7 20 0x2b52d2964dc9889125605b9162152b4445886d88d0e62c45954326654d3909b9b63b836ca18958db60c999534e4950950f24a44895b1b60e6a2a2e06912b09359cbaaca4a87b10e4e82ea5647711621ca585d49525a3293f07758414e16e43857d433061c441ace66cbb9160f6644bb8bb955564cd92a958db44445c958db264688aa84e49515e584ab8b728646d5d29a174ba94525a252439132b4b50cb2a424d25)
(br 90
(br 142
(br 104
(k 4 6 0x14307f3242bc484ad14b2864f8bf0952ad11)
(br 139
(k 8 15 0x2521cc4a4499421922dc4c8b989a94e588508f22a608b5cca74bc4e5211dc22c46c979211dc6198a25212f0772c51b077274949420f2142588b70a14bc418ca55457430d2f0b160d310a188322ca589f06310422c9318662ac2064a4aa88a286492f5444ec4c92f105612425c818c6293a4a424cc10e61452dc3994e12d264b946405d22c51d1b1761ec494a4a6a4288d88b2644948d9262a29783182f91b2764998206358c58d292dcbf03f89f30c1b4908928735544946b1212fc8d92603392655c7331610a618ccac63182548caaa2aa4f86d2724182bc951535945f92d2424bd291570c34b42a5772ecad)
(br 144
(k 7 16 0x9c8aa324e098a16e988968b281daae0aaaa9390ce4981090a172888ab96504c4930ec24d290614d5c1064aca19294b4e1574dc9c8af15416d54ddb4ec554555512ca18d112544a44b4cb8af34e2146a5c15b42a8da2522aa4c5770994d44b93910a0f619c26abca36548ee25252c2c9a71a714d4c4c91a70aa9a86490a4f95a1a71434442108b2dc22c9309caa644c55d1b22230c3b0651525545e545154bf)
(br 154
(br 79
(k 8 20 0x15654d4328a4ec4954b12d4dcaa89ca5e5c415a4bdaf0ad61c539a724a6f519236232bb89ca922964bc525452365dc58d371395d4286a297e888a9897854c7b4951317325e59d4b27635422692a36a8818a8885f95a15e9290e1252b45094517950c0e6428af4e40ce8986331450d1159c464928bba265549707915a214a717746d3315f25e524bc94315d4dd310b99112764b4ad0f22e45d82fc6a89e10a328a76f41945391b1763b8de86528435e18c899564b4508569265541c5bd29222c5116d2c21425cc96a5e25e648de92d464a4aee15a1a72b42b51b0ec4658d18d15a42888ae629246c5c9194941e4d568452ca8a62a38928ab1751934e4530a9aa2514969a71494e47b0793551f)
(k 8 17 0x969511794949c84b9722640ea44cb959c2e4a2a9626e15110ed49372ca272c7a2624a0e6898545132e45454b176b39452b4194aa8f21423e81394b0650f4a704594e292928b94bc14e25c22c872e4898438ee18c1165c8771cc284568b711346c998398ee47d5307515aa282ed1b594bf12514e4e4b112526e5142e42756d072569551550ab14b039236438ab0b9324ad495511511563243c899172989491531392b4889310ad11628e2b5672e42e45689d62c2b44e8ee0531ec3b8af0b70ee4993346c0935454b25e1528d99330250c651495157307115a0935251b0f22645545e51313259cc69750f24e4b928a5f82a6172ae93a5687124a0c239819c4895a558498ad1ec2ac989320f6302c5955444142319810f213a3d89909315622c6296e2fd4546495))
(k 6 13 0xa38872e424c24ca146c21c32a222364449507b1dc1111264286322c9694e1534bc28429ac225246c5d89544c5596e04952922cb70e630c5c85ca2246c21cbb0b71861163992d1291768d88da22a397e2aa44c99)))))
(br 136
(br 106
(k 5 9 0x12925610e2ba9587928a2b4b923215a52ca90b91524649889da565152f)
(br 146
(br 86
(k 8 19 0xe64d4548ae8a90b915127ca1a6a35a9b82a4c35149685d84fa6a5f90e2cec181ad3f15b13f0c433952304a2a960b921c6484d4b92a45593126e266a2a5e56451c4a4a9053952a5832956172cf8a2b22152978bf09f893186948612ca2ac578a585f8d6ace51cab9722ce614bcb162ad51087316978b1a6e9a8c125435ac798317e4bcac89492a13ede856497b5ac2843a7e2ae59c58563534204498c912918658c951562964bc9f5742c63249517e608ab860c6195e172584acac6ae8a6a6e2ed7705f95296a5619b1924c89a85dab2be92d1511925654509508123e24c3b932564ab09f812b3213558d7906d1d55107547cb91511722c6b29529081020d63f88527cc314e2dc4b830d2125e1b44b8a70ee254af0908a1a6e0da4856327c4a4771372424a90626e1c40a434ac64841b4a9192318204c32ec26a5c830cc9aee2faa292d4dc5dcc90992fc989268b8db)
(k 8 21 0x4fc59d3516309f4a49f8fa0daac82e45447d0c12fd2b0c18fa9ab020bba524a8ba52452c4fc4a4952965640e29f94d0394d4bf1f42eafa12a2ea5fa2e2a46d89596f2fa90833943242a281793054d6045346d1424844d1791b61b65481ec2a44f94220429cb710643850a321420a727c3b90e388419591861774654b25e358db4a40e240899807d33204618fa186268948ae5f84cc549634a56f01c45d0fa948e610e36c388c929a4854501c47307d29c408bb899a5e2e817461922091664ba8691f4549429486d25426a4a92f2ac214214872ae1c44cccc93f09315e1c430c2e8498f64844847119d672ae0c358c38a2e081174a74ac1740e29f8a94bc0ba43861a5e958db58430c30c4a49513e22c1e8db21c2524aaf22a21754d2421163897e0811742489a8e20b4cc8a529a0f63aa325caba12f2e45dd2b0b95641524394213e62820443a7e27e5c97e1062fd1705452b17e5ca4236d2d))
(br 150
(k 8 18 0x27e2642ee99a621314cd2b06190e3695504c4872c6266bb93b13356441a561522561a44e9292e53f0873148b2ea151053ace9f90e14e27e05ca7eb38835dc8705c5844fca118a17c41841a62428584b927615b29ab085694e25242a7e5f8544b90b38a18f66b4b916729c30d3709994328e5c8c367c874d42fc09959c870f69f83695d5657527c5444c8bb83d8a74fd1909a93aaa95b0b92a427d374bc28420cad17230c2aa3c854a6246456ab21866286197e8b8a889a95915927e4d4d4b725955516315b2aa628bf4a454a4205a25242833aee0851ed370bb10a2422195a688db)
(br 154
(br 86
(k 8 18 0xb289085352126448461972464144a693152c8108c902978b091910e22e5c8da25e52d2b04bd5d46447d5108c97250cc306d5944ad8526e2c62520972e5515dc30d5d11f60458d651814e45449c9324644dd2f554185312541ec4a8b902b2c2618a5a6217e979520ca54428a32b5a6649591b16723212b2e5ad272ec86185c9069785c8670f65f85c89f9430a19724a92b59c5fb8e1863888f85caa24e4410998f650c1ec870731565452f29c50c47cb948446c2caa193151413451cc08325c85c95226294921644484b28bea5225ea8a6e4f8db)
(k 8 18 0x4a93719258cc18525772c6ba9311556049c8db06da52514a185dc61a5246d191915845fc6d84f9571864bd2b04b8a63682ac4f27214c6712b1c44ac988db0bc14c14d7725eb985dd330952c294a325c8619610ae4bc30d450b91f45151b0989864cd292fc26246ca296128446d2f2aa5b88c8aaa5e5e498898aca53aba2520c61724a43c8a8883264c31372dc1423325c9495dca88f64a8338508508f62965c8c52a23e81f87b2fc12a5845fa525e4aa824a922566490a29217e8c9550f44c8ae8bcace2ba59d912722693e10a555215342841723d84923614c59c6718a4f84f84fa320f6439731654ad2f0c317412f2e43d8671321dc4993e18c368811423c85081ca32286388508a71e42081cd731263285c8ce1732e4c90ee04f1ec9ca560f25b92a4849d))
(k 5 12 0x102358458ad4bc5f82fd4d12a15a97a7e197252328c33225545f8186c8b0a56a4222e534a59495f46d8d1)))))
(br 140
(br 109
(k 1 0 0x0)
(br 106
(k 3 3 0xc229a2754b)
(br 104
(k 2 2 0x20543)
(br 154
(br 91
(k 7 15 0x4191624c5884391729c4acbf11f10629d2112925e5082bd651222ca8b95a06d0baae91f08111346d25242514d884ec27545634589534e44c84e8912b42749d87123e284648fa0c094b0cd5312e4e4978570a72ac418268ab13a47c948f6b684b93915e5249d91f53495)
(k 8 21 0x11f27c4b89521c409972842841cc9519c49821d1f0972729997205d5dc7712123eab8bb850896a7212d272c69723149f04d2541b45d139096a8e8d92b5344b4594c527220c4a8b929a9082e45d89727c4084f90624c3b93a4c8b292d45c54c9c8266508b91ec1ed3929a8d92149423614e55c5791f276b29832f2d095d25a50c30c388bf1290611729c98d2ee2b261b422ca54d432ba4a84a4b292a9884a830c952bca38a14bc15624c950952ae3d899a7250c1560844189d2542547b59422826a5e2846d04e92509d4bc90aca4a5170b98aba8e2f24e44ba3e4a92d25ea688f84a9262849d81acc30ae45caf25a95854c9988996534229d43604d28b2a962ca5dd5d2624a42e6ae8aea5aa6843838b42484126d08e6535250af10e25ca5a36322236a2a8e2368f8b691317e1dc9d8a125a25a538a2a3e46c685470b9a3e2e54d11f4fd3927cad))
(k 8 17 0x10227c155392862722b45f95d27e8b91b16e4cc535290c32b214e2b4618932742d69f80b256a7e978a68ad2b263c990c313243889a864f8b714d14d5944ecad9130ac9534ec4bd436e56f0c125ed186094512f12f5dd6f16e8b84e96247d2114946d2d08fa725249f91b11716ec692a2764e4a595d29a0450b72b2908bb5bcae843a725352d16b4a42dd1b25e95829c9f0ad10613e628a72bc15a5152b2842ee95a9214322c4c8ad0b90af292a9a422845344592d12d30490a7e978978b292f2b431415ea293f28615ea595a29d210498c313cb29822a630cbf1621921c5290499025ba2e0ad25a8b88b9822dd4711707111b15d2665b8c6982958a2ada94849a8e132192608959172b53f14b1772362dca28c14ad4d15322e2de45d6d16d24d2125525)))))
(br 106
(k 1 0 0x0)
(br 144
(br 104
(k 1 0 0x0)
(br 146
(k 8 17 0x9581cc95aca10e2b55704195a57aa665c2958529226e15a2e52d2560a76154950c18c14aac8e60e6a197e29a25a2e4bf15e25a102265592b4c302bc6d6144dca99631c92a24c420454ab266446ca9a722b24c84992eb2852d592a64e44caf22ba25c3244c8b9544af0aca6ec095a1321322b4264775945c97e0b90b72c657d792cab688318a29c2fd85030b5a5343a85583d89f184b90ab2369c85658117e2369c8971764c89c99213e1d45c9512a429ab191b137236c98a8a26c395a8fa6a0b292d1dc8db2e25a5c82c61cd5b18696896aca1324685452d2e4bf1590ee126bb98b0931431cc2fcc355c215630831772ae594a98c556c1263988328a2e55116530caf09902ec734dc5917d2e52d2b517)
(br 149
(k 5 15 0x11b04f12d214a98932524e45155d2aa28aa6ad663c524c904288b1631dc9da8a24cb73142b531)
(br 150
(k 8 18 0x15509f151264bf05309b91746c97ada21c4c84fc9914d2e41645cab227ec29025685448d84fa2e5fa9201198f2b65688d97e44c6a5430992dc265555b4215492a42925f89922c0296456d2b212964c5915544c13546c438da204a91dc1024a49782655745cad0aa8812b59729222c831290c129a5c856a5e2523b8b71162a4a494e25210224cc10812dc27e46c812b42de4584095a4c865c991dc1943b8f22e4c505c95a1861724dcad46c155430b953531)
(k 8 18 0xc28b583c97e5245c98217e24c6493210629a979532dc1972dc7917eae80c29f9022dc9c853992568328ab89c98a8d9372ce2364e49b95d2f23b817e4298a2dd1328608f89329c6296eaa84e85496e988578aa9261726188daf24a4a99672da25e2c68da6e272899810930ab1324b88d8c32aa4bca9093324948b6a722724bd810b6aaab38aa98504bada8d9911594c44ecb744d65064c8504993e204a897212e4c8c99925654d0a690a27c3181ec9f25d1b09f17212912aa683393e5956d2b25e5811760e63063d82bc8730c59d134e40ce25cb695f46ca98b6aae5545b9528f9432b535)))))
(k 1 0 0x0))))))
(br 106
(k 2 3 0x5444e925)
(br 96
(br 142
(br 139
(k 8 21 0x254a285f8494948c9550950555212a4930da0da484968ba27c9784997e5c84a89313b2fd470909266483b84a8de3245709509c92a19256965332162c29554c4368a92922e412a9493952c555670ad898ade594a293b55c4c54327211226c949a92caa4a425842ce1dca48aaa764a4951760cb4e54b46416c64a5e4e84a850cad2c63789092613aa385699212a4bc9b1632fc13627d2117e1e4368be92a15aa39724689084989d2522fc2b91b2545144b84126c26c4f84a92124c3492d13c2fc5b08a0a615c12a299722c85889f18c27c4999613a1368d92f11b50c6584e9062fa2b8ee15e25a25249853124a18830932964e84e8ae28612a4185ba424bcb922cc5)
(k 8 19 0x3e8899120c614e89aaa1922dc498a58de4a430ca891325e50d5525412659c9559422c22d4b5140ee3e8ea09b254b108b05490a1bc4d91208aa287505486f1064d8899491266485549b44420ccb25407a4a8428a92244a4a4a8a27c3a97212a0954c51b11155411355488ab64e46497515530a9886496d14325eaa93b045444baade2961124a84bada0c34c44c4932a45daca4e8aa956514594aa94519294825455d372a64a497aaa1b42540b23794d2a6aaa824b45149f07525a8897256824c2555513e1269889496d08a2e95a12a64844a924684441ac930c64d837962112578a70831dc20c9d0b708d91150c9b2a60de498c29550d4aa65b84985054b2dd430634448922c1565b9112fc568a189d0892225c8ab14b4a425c9ba364bc0f4a09294e49f31521))
(br 98
(br 144
(br 156
(k 6 16 0x11b0bf1850ad91a498634935e42e56d08d1e4a4a7618d5ac88b1611a2e4af14126c17c6312b15a5345051954d4502b53b56ca096d50c2ad13)
(k 8 20 0x5048db1a25c22cab15a1564085c94345c9b8a6a5e11a4bd6d14d09f0da418a494d2ae22ece8a6a9647c27511051252554a0ada278278320af5ac2ac9312f6848d12b16e1e41c840972236448b68da2fc4a54d2145bc14894a9609b13d192b4185222aa94127410c8d03b91a4985048d18d274a1a32282a985297e1261dc18d192b49751413724d7705ba2e4449793726c22e4d8b11175dc6312f26e50495b060abafe4da860b95c42dc26c831b4a1ac626e898a18126b79722ac4e8a4aa6102b4815c81624505290af1262ac3f08bade8d9166dc89846b26083444524811264f82b4832a650c77214276a184daa606316c4291115e458cb11910227413c891361e45690603595e64ca193e13e9d96d17e13a5692614132c4d8632c613a419431dc47c524a0aa64fc9b89fa762dd1325d2d))
(k 7 16 0x579112b4c684457d45cb8815a8b97e4bd4513a1192fc5884e93ea484442868c91b26e4a4a98712c64954545c952da232a68be85688885f9262bd25276275192da0b7126a29512da4e4c09632764bd4d4ac2ee45cbf0ab4ac27c45d4926629a978b10bf4ad1905f97729a8c88ca5e5c49ca4a44d2d))
(br 146
(br 86
(k 8 19 0x444810ac92912f2e51122e6349c97504dc6b563444c6a2ea28c09194fc5148baa646c9505f5112caa593723614b0b661a5e4e41944644654517225c951196dc9c8619430a64e4498d646d3f09554c2e4328af10a46c1ad4b1114bc96a564f827c8b86e5f84f9172c422e2e4951370b6324b3a5e4cc31a4a49895528a3292d4fc5f95225e8984b4a515712e2c65b4324b1aca55d3709554c9683249515e4b54512d2e54106a4490ca3245ca820490caa0aca548554b91594b42e4650ee324564a90c35944dc5c844ab2a2a222222deb19412ac2f2ac8ab12a0ea5c8691591725e48914b176176a1883152026a5a55c8893614e6189e9791317e4082a64d84d90a319933060368c6b18f6316888cb17504126c930b114b58c8315b50c4e44b4930a59722ec832bc2445bcb1a5a12a889868b8648bca6e194194a922209f504b91562f26948147d21)
(k 7 18 0x15690a8254cc68485194bca392902c93116d465211925645c8b12526054d08c8b9484a38978b927c889394b42ae0f52112a25c0ea978b14b5490594a9a8232e8fa424cca38a6a522962543692f4453f04d0a08ca369291112e4a912f12b292888b11f40bf041135211721f52d1372c494890a22255170a906b17e9489492a1f4192c68852824a5650932e432c8b8c22c48d))
(k 7 12 0x4c4bf25627e8c89784e44f46425e888ba8b8b1030d291262949f089204214214890454c452ad20b227623698b6250494ab215e08a428229295142bc752825484b89f1b11131945708120c3a86d081176529752e415e30d17262534a183289f0932053b46521))))
(br 87
(br 98
(br 144
(br 161
(k 7 15 0x12d0b4a5a9b94b13a534495531371728e888a720c2b1e3254125a57ca9a36ad88d827d810f29b8d4a4a52c5caf22ba4b49b8b695d4955126a13b15f4744b84293e4e4324ad2a629a8c8d156c4ecb59952e24bc8d93515abc8ada9654545)
(br 97
(k 6 13 0x22455ca08912960ba309964e40ce4493922e4283683991210230824a720b6204592b43c826a5548e99628a888659a9524959124e44ad2525413eb2829d6532c47c9524a8c8d1)
(k 8 19 0x11709a8a52aa448449555e46156912d1163c93932c5545b5792d22941dd391a2888294892b425a4f88b0ad5344b52515745c594a58a593e47511064a360a29a846d5b1a210aa49554b45252515b1254dd5d0c093f32c6713f52c7358c19446d252764dc46d2b15a15a45c9d91d4e4889260a212a1d84ba5a2525148ea2e13922c9305695d4dc20d4513a46c9490216316345c83232218c184bc8e906a292913a2996e23645c4b466c35a4487710a9683ba2ed493905125a958aa92910cb711716e16e4b892a724984a8830810da1dcb71563388e92b24a45c2562f28eb525b8e20a6174106458814b44e893464494494498870ce4e5a91cc6889f89f1220ba2744288c9291b4830b204707359c9b93e49845c830d63b8d12b553)))
(k 8 20 0x13aa596e1064f828a0ba9c93a4a94d08508d9392142a2449964649512f1e51d0999969684395a0774e52504e94d2548111d29a5842485d0e24944e44f9512148b0b714d2552b4d413a4aa7e23a6889c8a199604aa7222c68a9609d50c4191b4bc4e4b14740b1594851221b430c32d1916546c9d4d42c4474b74b4296514488b74743692d4940ba9795a8b86889f0a6a8a4a92515a59c5892f0d11629684984292a2c44e8c31a221c3c841a5e27d1d4a428a22e658b7254958448b92322dc27c871171753506193e28a8b88b8a28b90c34e53524a2aa8e92a344850950cb27430c6b24a2b45551d2442b52d0850b0a8a3445693a22e2ca555352a2b6848a4a08727c9493f2b660c9988b1a2968255331164b51d4bd11))
(br 142
(br 69
(k 1 0 0x0)
(br 78
(k 8 17 0x14b17246c9792a2ec3ca6a28615a9c92f2224dc2b46589781da22aa88fb2e08e5d82ea525485c8f2b385b8d68b70f255427256a5e46d35132a9839859c54c56aaa4a8a10831e45d8874d477015a4397612615a268212924a85c8f29a9291b415a1394cc4a89a2a225e968a915132d55176071444794d49f04ca5a46432c771362a4b103b9121724a84485b8c3254cb2a611232c9f07726c11b5757b2a62d254d4b0b94e412d2e4b2ab628654d552a41864aa6217632c4d8951063b84d48719224c4d59727cad056aa62a6548c34a52102244c939484648ba5242b5191352842c24d47907925eaa952142b2832c771362dcb113e06e09a658a1aca544ab85b856d2150d551514e42dc791392a694827cc31069792a8b85688c84a9960f69c94b5f42544ed214440831dca99170f62e962324d1)
(k 8 15 0x4e42c92a2864dcae94506f155254b91550952e4a293126ea5844a5e2a62f2998b3aa2a09520ba27c0252f2ea968a291b2440ec21d5517212609c176b2a6a0b264aa62aa4dc94854d5b5145d1430c328626e4bca1aaa1d8aa8b92ca2b694aa64a84a9352aa14c418ee2aa2aa3b8236bd8b90eca94c426c0ca88aaa0c23588d89a26e498439921269493e9084d4418c22aa2b6979522aa4bd4b122242242296aa8b9a522aa979523580943789ca4254aca0534dca99451215e4494a5a8217254d5123215246ca2a520714949b9312329c8912545540dc930724a46493e8b84846f17d52c17487222324d1)))
(br 146
(br 86
(br 109
(k 6 14 0xab839ae61811295cc4fd511cca90a94e42bab1a5a29626c4e4730ab88724cae9522c624d2d64c24c4306760c4a427e544a9054a5e21c5b87723e4acae93951496ae64dc53)
(br 144
(k 8 16 0x63c5d82f2a28912048c93916722e2045d8852e48314111707e2dd4b11716e2d9261830c7a6e8b9268d88b8a1a6e204af94d13706d18511088ad657d451374bc58d1b1cc0b28b896a825dd53096a6e256a298b2360e616e55d1b25e45d53155095ad649b2e11754cab92b14b02ca28a5aaab18a995550c22226e8b92658c26aa982185b0d613e3d9721268dad6286aa8cb0dc2ee352ab94554ca58cb2229f841911111093504419434b450c3b8a906628249aae5daa208b8f620c19a6e27e4dc2969b85d5194d5592c64aca6aa62b24980ca49a6e10a4089ba5a1dcb188baa6c1aca2a65044b5651391175046d0ae12a4d48b84a8da8d81bd2d106428408a92442da54a8a6185dc30d354fc1945c8a28e63249a8a092aa988d95353424c24d2d0c36bcb193e09520c7713f13e30d1109f0831dc9f9532051f)
(k 7 14 0xa68911591451022e4a90c306b28aa18a190e15b2a53326a28695a5e05d2449f92b03b2ba4ac4a45c830d17584655451220ec9a92b1ac1863592f2562e952a5a221524a4a285444ba7e4289ba5627c4a5190b18c30ca54841922465172ea4e495)))
(k 6 14 0x45c5385088b1dc4449f1b60c24a8a911123e4642993525e0894849c91920c50c41939594948db0408ab20d8312915246d730b14cccb))
(k 8 19 0x60c5285daaa1cc2a43229b8b393e0d62090e1334bc5d15145d3514316109995230c5392959c8722e9f85b5371062e52b26204dd552629f95d28a5489ba2eac822206d4d4831864391727c56c5d4642225852f10a68858ca2ab654c9583baea0b2529351372ae60ccc854ac6b289b8c8aca618b58a525e5d4a293550c25e9b9114a46a49f89aace4ac3b85dd1b27c32ca9a528f84f80fe4095b4444f85651145c9784192f1dca1a6e22e2a49a91f286a98c091f51454d2955447c9d84fa360c08bb5944b89b54d2f15345ca1a322ca2ee4ed572b25d44f860cb713e46c61ad650ca6a622ca54c5c92922e68a4227e24c59c8f92b21460d370a64bc2e41cd450854a41cc5b07318455d635cc21c25c3b8871ccb18b926e10c298da244db))))
(br 86
(br 142
(k 7 18 0x931570fe4b44e8831cc4dc2c52526c23628513087274328a8a964bc46cbf089ada33210e5fac29685f84386510a5149a81bc9346c50c9b4dc4b49a95525eb38594a2a36214770890de2b68daa2093194b7484272272b28cb484978bf45c4d40531944394108218aa29281b87714521cad92f17e2a952122242378a190e444d1)
(br 146
(k 8 18 0x46d752caa998b28620d212220915448d84bc5c917222a88692724644c8328851344b47508512444815c09e9688526d2f22227e1ccb2a2e136358bf0379368d82b86e44c614848105f8312364084d8504931cc30c2864384d88554d2f12f4fc4b5110a985b26c418931868b902908484594999534b4814ac6d097a5a2fc5048d8c30e692630c50c9b45c2362364ca824d4a992f17e2348711b22ec588d96e0bf1b4774840b71bd1b57c5449686225a4fd3313f154a9)
(k 7 18 0x13718625e8b89893721c45d592561374bcd104d8c345d1909113ab38b108d09960c2055319126e564c319650c164d4b0206d24c0da9b8851a113450c368ca06f644992a465883036a6a104428a50a8a6e132b292914356d911962d226e4d52920c815b430c514871524482ae9a855d2f2de50c832b625e8b90232d1902b830d2f2644386190a40822250c9b0572956d12e3689d2e41dd310948de68a421350b72a49b97527e32ca193148513)))
(k 8 18 0x25e16c888a9089972116548b132c418588cb45c3244c4a91dc28e47c8b8cb27c32cb116e1dd19023642b0a329352ca554a491115213235288865992448b7484214224a90ee4642c4b726c26a4bca90de15c4b84f2ea59c3694b11601dd135245049795654c319172a4a596e0ba658b12843241d5113440a9174b694d4444682645ba221524282da2e96848a72036a365f85c89907345d2d11a1122e84088d93e3884189312d0b947c850ee2342145d1171c48993628660d1104291f54c8991b2dc23422eb6aa6236898ab26e44444cb713720d650730be44ccb484a5))))))))
(br 102
(br 141
(br 136
(br 139
(br 110
(k 4 8 0x17917b1632d4498a18f653d391795dc2d589)
(br 158
(k 8 21 0x478458bb8229764e56503caf2564c49391ec2b44c8e6a1856a5e0f63220e23d89550c2b8e9a5e5249b9360c5192bb949165272325930c562412a3a8ad1221bc9a8acaee15ac68c197713650d2b1ec1a4325892cab99260f2564284ad8b68e20ce4a9494bc4986d49129234831238b3e56c56d8d03892f28e2dc4d98d624ac95b5143129796a2ee9089794f2960713257715db316b038a5e3b88b0de0715dc6908b2dc5dc9364c0694845ab264aca395759455cb88b8826c478ea294c94bc5d8cdaca33ea383994715a5945c5770b62ec578d2d181643154b25e9c89b2ca4d464d771732e25644d8ea272c68b983c85f19d2b15e1522ca9c95a06e26c57b862962b43c8af0af2a5a31ecb30590de918194ad17e29225632895939132629421425d83b8a1296132bb96a2f29a8134ad0fa5484881dca10f63389c8a92b44e4af0674acb30598508a396a4b8c124424cad1392bc1dd2b254c3)
(k 8 15 0x2562a226ea2a7218d58c5c44bca131a06f544bb2ca0ea9ca8a2e23284a92f325490b9a725257915b04c85fa72b28a9514514c92565e4b7a6228a28a165651652a226e28a9896d0d1a8a50932cc89c8d21426e4988b6a72544a915b14251ca8af2324ac95a2924bc292c199929e6143daca5bca39512f24ac51cc492f2de5456d5742de9b89b94517b4e53109926ea38c294554416a26e48a7216695852ab204d26591314264628664a895928e5156d18a1a4ad56d2d)))
(br 144
(k 8 21 0x31210e16633826d4f2dc39855cb3126294608914dcc90e25e413644d7d29a6d4ae95b29e9ca7a4a84c84c89faf25144e53d3126282fd391a4ac8c91525a92d04ac5a86085dc7b21c1a4b70874dcc925438a7a5e46502a453c2cd570b347c4d87309b4dcc94f4cc89eaf24ab22052c2ca4da6e5dd7d2ae53d3d34a4a95909ba5696ada342274c69512ba294b294d28a26412a2ae9f91f15756c0e62d4958b3644a8a6e4e4c9010254aee1355dc591ec2545717d30c55ca7a3a30a9c8a56a44fc4dcb51c53d06925acc8166968b22a5590990b18812d44dd394f432af205a979264812726295a01d481264b525e6442ca4fca78beb1230d3925e16627a9b94d16329aab8b73245649ba564a84bc8f0c544c5da3aa48dd)
(br 149
(br 89
(k 7 14 0x8f8c08791c447c5354f27e438dd099aba3146453d25429a4f471052a321731452f5b40743882b8f613c5692a25a0a9254510f20dc6351919ca4aae0e2464574bd85ed3d564a885655d13d6046ea7e4b40711452f2ca5fca491d1bac6b6625a4753351c19c8f8a38b192f29631aa3a7a4b46e8a24cc0a24596313c0ae648ab1bade88c8a3a6a0a2979491356445dc8e98a2ca6e8b65b8a49592ee2aed383d97b1810a23889c96a578388ad2ed37)
(k 8 18 0xbb8f626c2dc4b5472ae14f6dc9f83b21c26c508aeb28a3a3a4593714d12a0a3aca53c8b15d5dc691390f66e818a5a4d45cc26aa39168e81a4a4849594bb899204930a184aa3a45857495176bb96326e2192f08113215a498ab30c0d24983c84c9392d4b188ea66126368ab8992ac3589b936578af8a195f284093284710be23c4aaee3744d8558ae4bc8b09312f22c8114c11e2ec29e4a96f2dc3b84a95728e3381149b16d650254b72324588f0f60f6a189306492a5fc5d8ad1bac088ca5a1dc1363c902bb84a949474978c318c2bc55c1dc8f28430c2869ea8e5f8b70479429b8266b2ada47457819d3d254ad13d16e1428e939524a9))
(br 154
(br 89
(br 40
(k 6 14 0xae0913253708e15e438770ad9130ee54826c4991312a54a8e0af325372b4284710950f63c84c4c928e26e56af20a11baa3a7207147c0b6388388ce5dc1cc3895a28e89a5e8c84d82445b1ec4584595624cb7)
(k 8 20 0x2c2091165712722844e47b12a8c9631764744646455d2a24e4989920a3a5e9e93103e8a12a24c45b99215e568bb6a41572a5a9474324b69316644f44896107430251c4f51d2626492d0a9665b909515a27a0e9315e40ce4a84a93726217eb69615e44c59925a1f4548dd1e42b46349117732431a13a28455a8e978062b631a62d472c25345ad4b37eb88bb4641162bc324734bc8e9471652ed4968c2440e2509310af2a4ab82d8af0ad19c3da32d1848a9258c28e549794744653930c24419c47cc328e8c833a725245b8bb0bb099a722c9575940635dc573245244dc58577324178671654e47b0c397655c285771220ce325471474e423e64a322720671c54730dbd14926e314bc93947437))
(k 8 17 0x18c3585127e5fcb194715e0da6493904d07b25e8989789b8f651c1ecc909b474511a91924981789fb0261844c7b23a3588fa7216a9895a0f614226c26c1b5992b41ec6b07b325a31f425c23c1e4548a125c631432bc1d84cd2f1ec36e4dc7b28e2c61ed1d0ab1ac4d89995e3b8339260630bf5ec5492e10a5698626e4742664d831aee26e51c8e8a930c971571ed8f030d195c4b28a91322ca64825c7b186464ad06e92e9c88c88cab62329e931192978568a90ea24cab95e9f83386490a1b421491026cc92ac2fcc3018992244cc9512f210a9c8930ee5685694a1b82643da32147604bc81843a8b2ae9512b42b5631471e451d490794745484d8a4a8e21c26d3711e64b461262ac6b1cc950a10570f617e16e9c9472926b41d4a3aca17e64a660f651d432542ac62977136374731262e614325547149314b09314748b))
(br 150
(k 1 0 0x0)
(br 110
(k 3 4 0x2dcc90a4aca9c87b)
(br 89
(br 142
(k 5 7 0x12f2a225e9e8a29654dc1c547113314244459310b62a4b7)
(br 164
(k 8 20 0x15921c21c634634b992355c309921dcb18509764e5450ab97d2be30e8f90eb68a585923e25eabb4e0a28f65653d2fe58c8f9791764cc27266d3d1c53718d17b1c4ab8b6a722a5471452da4dca3aca27a31aa3899aaeae8294a2a322ca648ba8c9574b704a98618953c2f64ccab92328ec482c986564954f41ec6198a2945ac339572a256c8f8649331ec244c351426e4f4a78f65b45b8a6a8eb28595452ec3704881d49151d2f048b123d83daae0ae26e3d9475344bc4596e1715ac0929795913f26e55c7b16ec4897976a289c9190911ec5785930c03)
(br 86
(k 7 12 0xc5048a7a44c00d7715b2322bc5648c83aa28ac91917f13d51c0329ac381ccc94dda3048a7a12a244578732fe15e4bd5b21c2a49c8ee2720872bcc94dc5101ed39262332a295959423e399450ce4c49b9860f60763495908717f4dcaf119244324675dc3711915b144a88592ca4dc19c4f4cd9771449892f3242bca90aea32544ac8a90741929e91953557)
(k 8 16 0x9b80e61dc914f4a2ae22bc2660e64dd5708b21d3d1195145799214228a5d8ab89bae29e8515190bb26e0ae4dd574f4c92fe0874f5391c40954f49115b192ab8a2823a7a8ca8e09b15c3253701cc98992164549394dc3b8f60eea387e16a2944e84e8651f4514a109e976988c515726e31424cbb2bc4905d8751c41b88728a298388a287b4645d14531a4e4514255a31572f25646196151cb885a9764e4898e21a347c898c51474e54d0955fc6702f69b84a90e398438ce55d3d28a28a09555c2b644d1916a48a7aa393114512a15705710ed192a0e6ad9131454dd3d324226665892ec8f))))
(k 7 17 0x9f89c9862bc7b08f10e6482dcc904395716ea48324951862c85b89719430c55a8e9e84aada302b080ac51c9ca929eaba2a207b2ae9fa7a324a109f9929897e0a1524284910318871429e9924d89b8c08e2992564aba7a1229c8a28a296a9895a0b50ca1422d4bf23c4d897b5a4c51d))))))))
(br 140
(br 89
(br 145
(k 6 14 0x16eb992f0d551c08f24c24d2551c909452660870b12dd3d53c4cd2f142355490a4a9a0c324c21ca151c54d6f26aab8af)
(k 8 18 0xc90d2a695d55c2ae5785355747cad0ad0ad12b5349c94a3b82940b56cd492b647c95a9a3b8c512a1a450a8e0af15c192a690e1dc7b05f07715a5287b226968348db957292ba834a9a1162e2116969391dc9594a1164a96e2ae4c452412a64a422ecb8a7a2aeba89cada29a97890847d212ea64aee2729582e69589095b19154d7747caba8a14d16d2b4b8aee1eca495b2669f89e93f57456d2514531a5f48f939052a4a5093d25611ea48ababa4cd475044fc07b22c57a7e3242f0508c098615ea9a7e5246717131a2c4509760770bc15a508ce2bc2b4bb2920b719cc94bc56d392562b62a62a621c228ee23c57cc31620da24a62aee4b557181354898c0847a2668c6aa9210e1dc6a9491764b4a151c10e3663b9310a424c5f0ad25424c6f428a5661ca4823c6715e648ab9764e41861b9a30a2a38e20c68becf8584ba8ad6057727221cb716d12a524d547d35))
(k 8 21 0x54d4525e49408726d4524a958a092b3142bd2311f2840a9afe634ad0a6aaead93918d2a6b6854cad286579495044bd6f2ba0a29260b76144fd213025ed7725e55d1f2ba9593309315e918d51392ae47cb893f4f42ae90a4a4a82b54115323e1425249322cab9331864b547157192136b893906182fe4b8f62ac9128457d1f097ae23385baae0ee0ee5f89b08b284618d551c07751cb71d41cc51c509212e23392609b22c284458b722626cab0e62d4c902ac4c89316a1bc4b8e6324bfaae0892fe4e4a389c86b24c4b8e6164288d547c2ac1cd1f11f11f54ca392644c672b427aab99725e4e43385b9772a68f95e4a80d6338bb88f22c126458672dc1161c5530ee2b4498c630d1f02fc5a8c51364948b54c18a26d532964b4b70c52c49784995a30d474ad35))
(br 144
(br 89
(br 86
(k 8 17 0x11d2ca55c3022f63795e0deaba820e65dd1f13511d282b29175f409a89a4dc57ada5345912a1652824483b8930925c4a99174d5250891c44d4449455e416a47c590ca18745d2d4c55905aa6a06707710e57aca55c5142c6daaca66cbfa2e47c16e4d4aeada978aba3abc8505251ba25427ac09251ba5784996a16ace86ea3ed489a92f1815648e9254b4a905b0951225482248e94b22ebc8dd24c2822257924a8f92d3323489e9250f644c4f45486722e26c55d252bc2d8928af057aae4ad3147c1ec448e6126c08dd3245ac649230af4bc4d41cd2f61c8b8b715d24d39)
(k 8 19 0x29a1c45343248e8a529a3281cd4514a3aa924d42a4398295411925c49111f1c43253527225a32459049a2e244a693516a5d92b4942a49592d272b683882c84d89d224bb26a2a49291d0394e424cc94c429e45d4918723e149324959592622a4268a0a4aab85aa7215724d172263393703a99227a9c91d1cc951ba22e1172fa375392564dd4926a3028e808e8bb0265cc397724c2565645499b1dcbf848ae21223a91d12b22e4989591d1ba34aae1254dc4388e92f1ba3485b06724cc9044a3a5acac8b526a204224c927226e55c95081315651492563748ea5a3d8928a48891414bcaba56092ab21a4910912256308ba4a4c43a85d1ba5c4a909513d1a4988a90893151d092a3e374375494e40ce498b289e92a8f93508b4c424445a4a16c6e9920d224c1ed3713cb7))
(br 110
(k 1 0 0x0)
(br 98
(k 8 21 0x25d3923a274528b71632724d85a9260b74ac8e99116a4b415e4b4318b74749f92514a4ac8912b099474328b212312d45d6323e4bc0c65ba3a4fd4916312f2ca4c84cb022bc2dc918b22ca8b9490992353922c25c2d8b50ca4b4ad0b505914913712547c4992e2ac5794f27a5a9234e4d2846a5664415624c9910a2bcad11216a6445112b19418958d1726a4bd2d2041564c84c82fc2ca924f44f51f4e445d6315e1dcb502ca721e83b91f14a24c8934a1491562d51d64422451099234282558b54ac95)
(br 86
(br 84
(k 8 18 0x9292d26e1025781cc772548989989f937286604af12f4b44fc2bc0b84b8762984b8c60872bc7356c4dd1312a3d88e8a09351350d4a2ebe95d0c94dcb69792569eaae27a2243d84d53d2f2ab91d60489827aaba6a45d2519311712b2b653d9316abc9313664cca98989374743251359426ad49b927a4952d24c2b2978bc8bc93d26a49892b522254147c1bc26a9e858c6f2724d4acaca495410928b61e89297e2828f8d486f4b415e24c9689a18d1713523a45c3385b2d4c3)
(k 8 19 0x5e4ac814a4caae2ae448b1a5a928265572b22b296a622ae9e861a722c626e494a0a722ae24c969412642da38b22272348a095929e4485aa7a093474b18499861261e8655e56504948f2d41ed2d0578aca6666cb505459127a1bd174b499030d2d4949e91217d15e8ba721374d444c578ae3023d9920ca22469096a8a9789292f2da4f4328c953455c4b53127225e64a464083794117b1394f49317b4c43589b0ca16a1430de21c8ba8223e5a8a08b6a6a475992642d4590930f62fc890b6a6aac865141055a62ab9923981374f5411cc1412656d0b29c89c956144329992b22ca2fcc9065040926648514c44f0c909ba3e55d41049a82194a995e1995054d0c945d250448399320995046916d1b45ed1d08710c3d91324c5f84d4931dc0771cc9914122653c8e92f5dc5b8690733249c9562ca2624988f0934942b2ab91f2725590a0ca578ce0f61369c88925c95))
(br 77
(k 8 21 0x4093d13d47c2d8a506a24c304a90145391649a87506f05ba7a1d4af47448815e1cc469354f51d122ab8930ab3244ac97a3e4a80e66492a428514548810bb295494b425647cb2a7a5049aada11205121425caf1261563992a25e2149a84a9924089a8930f4294288ee0810bb5147130a22c2bc9523420495a5a11e26464952988182578a516e04891d2264293d2dc4acc114a1ec952242464491710a4084909591d14a4f45792a2c87711d12a5482444a9824c42e92f0504892151d5e44dc45c49a9215e4a85948927a9882dc95474254a2ab238854ada328c686508912a4ccb299257c9688b9221dc325370b289545c3289125ab894d04a89124c5792d0ee07745cbb5045244b44b48914b524524a0aae5d9350b7a2e6495f29ab18194c92c62044aa3e1652928b848a6a325390a94ad25)
(k 7 18 0x13925612e1524588523e04096a3d91f1cc1dc58c5491d25650549262264c311d24c9514a2ae5d84f42b92a558256348c91524a8ca0f622c498bb13225c42912043b024585b0ad92650cb68d604791629433a9ea484b0be11eb18a48a91ec29233a2612326644c4992a5596e13f65c324a0aae2cac38b88c9272594618bb45d25))))))
(br 139
(br 152
(k 7 18 0x711752bc4f5651c31925bc324254ad8f2264548649c312575056c791ddd905b26aa88ad99b2ba505ad12526a524a89762824d59955c9c816c5f2b65252d0d6965176ab8a8a4a2559f02cc711251dc448598598f22fc370b30ee5d84d892abb1a0a9254254991391c42642fc955244f4a10ad324b5)
(br 164
(k 8 16 0xb32ec6146152d5bcb98b784296f54c5d97918662d810bf0c635408d1dc9b16e0be578c94940ca22cb725e628488c0912234649661922442dc930b32bc95634594be971302324ae95113d56c56dad5142842849716e1424d84db1a19cb7824c9526a598c68509a126d2523c2e2c197315b724dd92f0c125a56cb18d08a15c5ad09a9415c4be8adac6c089a8b8ab65d8b9aba2e6504be92b5e42840ee95895831a5ad698a3544ad255bc2c69299f2de26a3152d256a384a92514730a194be8d1a6a24a264bc92a3558117356c56cbb28a9eaae18626a1429285092a24c3991e1321169297612523cb3135314b5)
(k 8 15 0x1aa1c4a10489120992bcc8af25145a8609524a8ada6e12a30ac48ada6a5744d4ae899544c5151664254254a1135182a88b532406311e4aaa24dccc9452ba614b896525a568cf8a98cf83196a6345b82d43192664aa212242ae616a578aea8a16a1126485a8c966c5089eaf23525e5a51760c62cc5dcad9125c415a3284904dade4785cd795d4a295228e2b66496f27ac28b789ab462dc23cc910a2ec99505570b1a86285654944dca18c292a2860b2a994528e52ca78daaca9e84d45454b5cca38850388f6b28af03d96a244a3b1a515251374b539)))
(br 89
(k 8 16 0xa389785584f51c2b537262504a101445b6a44992555c19c5b856a8e64897854aae59449ae60f60a0a7ac0a6e5789c93728e968ab897af21994c54f12525a2a2aba8e02b4478c658458a4aab92d50451c9689696e9caa612a4944f4ab92f4dc1475452526e1372245089b95ab09520a15845e53d1e4152a792f4c41ec4942841ec9b2bc4a86915c498ab08723ca38a296e64a5619f4944a8d68bd8672c623d4705b08919249b1a514b70b72ca23c9a8b528a69d2f14519f06923c969232c6a382dd23262d694b08f0e24d52f17312f62416a97ade0e6478371ed570595472245a9312ec23c5a8b72de09a578b7aae9b8be816433b02508b535451c3d8730b64dc51cb544d49)
(br 84
(k 7 15 0x32426c2822545127212a184c92e64984dd812bcad0aba6e9689697e0ce21c24c2d47b07712a19da9144495391aa23c504302b0a8e26e988d6508648a2936234449350955ec2347516a354354650c905d1949a83d92a0f6174b51810c66a94226a2d4448954c42344a88f142136284912262d4a2a4aa48968459371aa5082185b2fc21c5588b1262dc318ce112284af047ac22f2514cca4a5444a9312b52b)
(k 8 17 0x2545789305a8b798122c9ba926288f0f20bb26616c588af22c498c522416a4989e92f2dc3144a93629226c24d370b230c9795e23d79033a8e4dc4994208b1264a8498952846d0671470c124c8b14925e5b853c8b15ecc81762189516e459364dc7702aea3893214509362ac5a8af25e1b49b9920a151423cab2e218a28e28a629562bc324a29494dc9984b8632d4950628c904a2d41d89b085144954bd3505246495612650b0225c5a93305b849a864cc21cc922c61a561352720b74d54925496a5e126254a49532c6116998c353cbf0890a3a6aa08399924e4ad)))))))
(br 144
(br 136
(br 110
(k 1 0 0x0)
(br 162
(k 7 15 0x7e17e3593d324408835244b9710e23285f4b287513a6481951d25cb68a494f32ea58b891d23e58c322b192e544246649892e230c38a7e12e07b3253f1fd3d0348a22d4af2540c2a7e5a9325c45244ca72628bb0598821c44e41b8a527e31492859b22272e095e2fa0691ec9289b45c970cc9324944f4b32ecac830c292a4ad)
(br 155
(k 8 21 0x928929652b4bc9392920d215f64c7b2ae9e8aba3a2ca2ae9695104b49b594629794fca48b297114f6045282b45983d875324558a50a91929289698a4d86905116a314c34fc0c92cc4c8c295a2ad3f14a315b94f44f51d099192156618914d47f17713f13f08ba7eb896b4f44fc54a5a4d49791d1fd4b135152091266d4856827ea5afa3d8c34e44189c93227262a7a0ca16a62a9209d0592a462a7a5251d025a2c8f615c628ab1261a4ad2f21524c8ac9069292e1520ca2d5250618a22645ba721666493512b4b456c3529e82cd253253f16b4e4b49591655b43242102d5394f4ac8e20b227e4bcc09929a83293913d2729f9695e413313a9ca7a24a54864a6a1b82cc7527a2b69a85ac994952d0308b224ca52b44ac9c98a0992545ba9209e935254372928e95e0b29250995e42c9020bc96a4b4349026253d0692ccad23a524bb)
(k 8 18 0x17900c35e48eb2a1c434a729e8c9254a48568ca2142a49e9794d42ae3b84a92f0ee0ee8f91d05709c13a598a91fd3313f11d3148b12f0e62384744bd1f4cca709c98a5782549a8c34fc2644988323a2544598a2b4538ce15a5d816563d3331230c30d2309744d3d10a2ca9a8ab8266458b192e2bc954f4a6a3e4b48eafa1255448f8629391925784e53f4d48e8a4afa24a5db325584cc5fa4a1c459c29cbe96725412a26d4953496a7e136a785f829d250bf25d3f13612eab89fa9e2ec8f1392ca3248e93a0b72ec2553f06925c25c4ac9793f2046491e0f64fca90c9274ad1690b523a4f4969321244b45914f27a1949692512d4bc813140654945a9652ba6443898513d5e4b68af2b40b51ec4991e26c95057a7a5381324795a968c545d6f))))
(br 139
(br 93
(br 110
(k 1 0 0x0)
(br 86
(k 8 17 0x2a60aec589325a2ae8e8ee1261121cc772bc304a192511234815d192ca30c450349260ea5042895516a15e8c8ee9c81cd570732bc4f1320ae15315c7726e26e578b2165044a3a4e8ee23a0d22ba5a31825caf0c64bc2089947c24c0ea494c10ca24a4d5192a219c770970e6578da1351312d2b2a7215e55c448b74f42148fafe1391a56b057a7a4d5430652aa9785652f1329689c8990c325e22415c5908a1a52d0c4ac65782b84caca634a89791121a4595395542d414acc9a90d29693555c2bc6549481)
(k 8 21 0xca24a5a808622ca596f0c6a48af54c4987326e514182248928b23880c2428c1234529920ca368459324d815e4955326c2fc4d0d248c49a321821828c84588c8ca3241bcb10910e21023248d304514a526e928b1892ade24c9896e26a28630c31a4a1cc4942046530459065092324851251825f8ee054d2522c10216c6506a24cc115e50c428409320a48ca23c4e9160e24296e4d8772242444b40b61cc651121fc3688b1220ba58a4a4d49b08d25a3a8b5089274b3)))
(br 87
(k 8 20 0x246408234952324c8dd0b72320469322044b89d4e438867254448c50994bc6e8ea09b0e62746ea720ee5b90a26e0e23984dc4bc2c8a926e494388771632547329c1ec815544949b3040493154526e1692dd390e6089136399824bd1d073032a320732045b9124d8931ba648b307312d28a29e514c68c923aa982cd4b1869ba5e28a498a2a46136b1853d3d2624645956d2aa1929a88c8acaaa30658d972d62ca9b8a55146ea722ae12a2986b1361dc978a52dc1dc0c92055304d9523d8a51ccc181924d86f1742a565119294348952cc2d4102268969192255931e2144a93530c4b4409350da0651cc388891022ae618ba3144a92692829c9530a0c30f6ab87114aa28328ee6645145155b25e4089f83b8c356cbd99d15b58c91a6e0774fd5350cad)
(br 159
(k 8 18 0x24c5288114518654c750628b29829e8bf15326c6ea7213726c21448aa60c64983153919c4d4c3060b5219c4983ba322fd554940b896351491272aba862de50c4949696510a24aaaaa69782263d86306d1cc7713b1a44292304c8d21ec9312f12f1dd2d2b404d8e61225884897e14d2523c4e4399321324982766486f1a48f85a8ee17e4bdb512f4c4b324604caa6ab97d25ea1828aa192f2c654d5505949428a98925119624409922ae968c48b1244c122c4b425a9798d2f224cbe95112f5949b95a2da524a28ab92d305551ba4d49e89789326a6484dd4911e54c5b4ad1ba55c9d88526a9c816f2cd93089aded18ad8bc8d25956310a07b2b4930b511a6191e0a95b45048c9224f4224c927255cbc9510548cba725b48114a5556554c5c454c65d711dc3484d90a1920a51ccad24c54d550ad30c56ca4ac6a28968969324e5374947f)
(k 8 17 0xbf09d3043985391e374978a196312509b58c978929862a2b8a8a17e58c5151f1264649eaa64885382ca565631868fa8a54c254304c55bc1814f5531646ea7212a24c98813a1c48526c4996e0b75149a98a8e8474a196311e3b85b14a11d1cc4793609d26c498c648c1ec4945b0631a428a8e926374a909b0931dc6d2b417e3d85a8b594e3746925a1028f85f8dd1122d82fd391b41a46b0e60f6374a90c1095152102429222742dc7526c07b2dc9547423a5493924c5140bc8caa60b791d23c25ea493a5982d8c892f11e9daa65b84eac6374166315450690c90dab192d11f63447c96aaa2c69c91e24c3245f90a92839932063272b188f8398ce26c6456354c29449b260e69798211d13aab95150c8b092a262260e64f5392ae4bc1ec632a4a183286b286274932b54b))))
(br 137
(k 7 20 0x2465fc9b88f04d4812fc5389a8dd27a27e4995a2ca1191365c44e477106c38ad2ee9d9670aaa7e58d1f49423ea996e0812469f98226ab588f85f49d169272465532ca5249511f2ca5588fa9e27e4e44a81ed3f2465691d5bd4d25c1cc2325683d9524b85694e18b29a69cab0b29569aa4a06347ca796e23a9ba6626e26e2465253f0ee4cc97276a185b82ceaa9312329684d48147cad0b725c1ba40aee0ab47ca0a4a1669b8c113f50cbb)
(br 142
(k 1 0 0x0)
(br 84
(k 1 0 0x0)
(br 64
(k 1 0 0x0)
(br 155
(k 1 0 0x0)
(br 140
(br 89
(k 7 15 0xad93d0b78b7aae4fc3b916978870b7a5e5d8968af0835ac2a697a4a0488932ad330a50ee2244995e2b6478a282da6a1263b93a13a54c919452ed570af09f8e63baee11e25a47c112a98692bc7321c276b397716f55c2eea093b47c29ab78bb4bc2ad2519cad02bd3b4fc9983b94926a4b454caf4bc7b09d18923e574a79331562aebe916514b7)
(k 8 17 0x18210627e568ee14e106568d22762aa8fa960ee157494a18c129247d3f05ba7a4ea660f64983047713f5145b88f0b72747f04185b8d24b86295624c67034a7e47c4ec8f93904995a2d446860906302b889aa72a98e60e6304570ad2dc0d2266378a29864d44b95a19c224831534bc9d06f0c32d49909b2acaf0a2aae4fc9593325a2ae4fca1a7629a1b55bd3b28a9c89c9330a6992514cd9792724cc96aa62ec9594349451415699a7e9a85b84b989064aa6608bea72a089a89a96e9989f9392669da3e2463022665545dace25ac3853b2e1354ccabb062aebc8a692d47c47c4fcbf23d5313f2ae0c51cc684a70b8aae29cb39870b518232ab20ee5baa616215e4a8a50b72564e4c52ac132928893242646487112a23c5b93a48d6f4bc8b))
(k 1 0 0x0)))))))))
(br 109
(k 7 20 0x9b88150c3b8dd0ea29c428930ce48caf0812ac4889f9668880b68895e0e618c4dc0ca1b95e889232a42a51f0af14147d392261522ae28a3493914524462a2229a4bc4925648c5152523e9f9192b42225148522c55c5a49f8910ea4e42cab4a264645288e92322625e55c429234fcb124a2d2a292e25e3f8b323c314918af0c54e43387f0c522c9291323e464b7)
(br 136
(br 139
(k 8 15 0xa589318609b5bc569631cc4c49e9192b652c29c45afa4e852d635149b8186a386925c25c285374e4569022c627426e5146189d2654b2a4464b30c527a12e27a4ea7227aa284eb422c65fc9cb2e0fe2ae4e8bfa8aad88b02b4c351425d89116a38a286e8a398a3a8590b52b437426c4e8bda6e314ad11651cb1856a8a3fade13d2845bc4ea3227a2c8ac859a324bd5b050986a39229f826d371664fc2c87513158c30c2049324629452cb32b458d570a10ad194628599ba4649d16b16b66c58d3f14a465452bc1142c80de4c8ae4bc619590d24083e89c95a5141029c9329e84c8269130534dc3183c8ee2cc1fc5915d3115928a1645998949451461a32374bb)
(br 89
(k 8 19 0x1521572a446489a66164ad1331e44748b057952a584e9762323388c91e4e4244928a72ca2723a8898a72ca1d4730690594e44cc5a9252a42d69c9130c50acac65794b0bf95299a6eb29192b42ea9b91e24a29c9c9161ba2721a4ad2325d84c4aca6e2669d9670ea5fc2d29dac622c5d92f14e4e55b12f2ca44c6712526256d474fc1568c96e0f62b21371ed65144618830ce28e4dcad13747447853d7727e14e4799923a52c4fd7d28e4586e81a56513a1fcc19512729b8832320abab25a53724a1029f89f93a3d85d03f89b13a2b2b48f64653305719caf0572ee0ea4e81b89d23cbb0af4ed2b)
(k 8 16 0x590a78f21ec5713a1a45dc6293213a3744c8b2a4a9f8579654e42651d04ea668c83486ead24654713d12508f284912621d44c53915e1131635847b0ab94b1ecc2a5e1426188f0275612263f8a728e0fe9283fa7a0299864e9430dc5849104d9372c2b283294516a26e9e8a2ac228a9d8f60c7a6eb2a4a0adae2b09454bd334fcad0a7b5214f26e56aae58c26a3a1421fc928568a104956527e5dc7b14a99a6e1365588f07f68413129c4da66284284ab11e4583f8bf14e23c5588b2645851d4aca9)))
(k 8 18 0x14925e1669a84e84d8c514909d11e4496e292988a91664e5572ea28414e55cc88ee568c185498658c59aaa149166314b74bd170a195255533052d4723e20d5708fa96a69432724942f62724e8b52ecbe94516f63c9282944787b147515a514530c498318730bb24c9d55c2722dd5725e4944788e9390a588f26c4757709d1cd5714b1a516d2554c578928a12ec8b45c52c8f8a2a2e9a8ae9354cc25e25e5f429c8b2746192509791614a045a5e528c56944524aa98509495151726a21ca6a7e0d216c22e8985bd3f0b608a4d4ad4bc7f28a22e106ab84796111309c564a3ade0c252a5e15a2982b48f19ca29760fa4d462945149194b709113a22c51ca48ca2761bc5b01cd534bc4bd612b4a2a6615345c23c23d575bc272479454f4a6847a8e14a16f0b29f95d1fca295a27e9984fd3d14951c176ab97127e2d56f06115699a5e9284993312f2dc338978a796e458f61352742664e906579668c881)))))
(br 96
(br 144
(br 98
(br 69
(br 141
(k 8 20 0x4291109ea720e232e18cd39534749c9332c60f63660ea1268eb1eb686561c65d2353c970bd93e1223ba3e2c6af8bb8a4a3a97814c9f23a48c475971222b82929e8b1a2227ab288ea5a25a91a9e2668f8498a7a5a4f52b24a5b831829832d5312613a54d4f286bf93e24a9c83ca7a30654c968cb09352456d432c68e89ca468b84757724616d48c99a5e47c5dc3ca2e22e4cc919255fc5293f2c6ab83b85652d0792c665ade2ae2d8a895e0e6888a98b7594d7)
(br 136
(k 7 15 0xaf13f13212653c9ea964e54511d4cc5149993f2e413c9d0b509d5549691d1724b82754b040a7a4fcb52d213e52d2d12d2bc919334a404da5e17e4ba864ed4b12f05f8c696a662720974bca6aae9196314f05d4743695e2464ac99a5235c27a09d4f49692f52c9490648c49a2e0b91264ec39a5a122a6855a6612e4e9234fd6f)
(k 8 20 0x12d05551929e96aa6296a1a5e4f414b35d2d24a2049d8a5a5e2aca893d4aca28b392f2828f80baaaa8ca5aa992b15950c8f94527a9f849a3a48c9484e4b910212e24c204578a516e1024949351413e408ca13a23a2dd4b11d27246493049a9692852a5e14f24caf2e583023aa5aaea295d272a18cc85c9269f8a58c79492b2555432ea5749692f2de9484092f23a2ba4f539097aaa4746b84d88ea7a9c8aaaeea589c89ea96bd897892a5a9f94309d1224f48eaaea9813aaba8a2724f56f1554b52345c0a1a725789d08d49418d2d1394fc4749caae8b87325648d630464aca5a979412465349491f27a47533)))
(br 79
(br 141
(k 7 18 0x8e92e4989293d1132928ea6e12c4089b96f12e33aa295f56425d5329a13d25c2969e9651695dca1951165564a2a6e23aafa222820ab2b24449736ebba3e0b291f2665354127abba7e22225a474aca6e2ca5acac94d2a64b92561c0449595dd2d177474bc8b1a7a30eb788eb4e4b93f06617d2913323a5152f07b0c610a08e2787f1410c69c82fd4f2ee4b88e95e49857a8616f12696a220a52bc319968b89f84b8c654cd7)
(br 87
(k 7 19 0x2a68b84084a89345c45ca98a5194134b906610694a9612945c29a4a49352d8714d6ac28a9c8ab2fe19c9e8cb1390cca69195ec4649d8a4a2ea188c8a1a2e9f85ed5314c19413c810722956312f0b7a32a98a5a3e4dc949631cc2b2979411ae4a49ba662fe8e88b835c83156a1842a6625c1eccc96d1cc0daa192647511)
(k 8 17 0xd09591ec4eccb2868b89b841a9e29e4993b4446b84745299627aa182944a5434b4a4a9e11d27494a2253492a262223986593b0c6294c1a5e27a2529d83da9e12ca98730cb27a2fe2b5251674a5131534651f052c1223189d25c65ac68895312d05592e4dc3a99914e296c58b924a88a262260bf0d625497444b5919006054138e61130b44e93d0e425c899430e65288b89287f29a03d13a4ba220fe3984b99609e13a2e51114e4ac6764c2fe9da3212e27a4e83f8e625a5ca2622ea19269f82729d91f23ad986cc9d92e898899372524758f03f89a4749e8408da2b41045c844a3a4e9294444bc9291f26e1374b5112522524dd1356533)))
(br 74
(k 8 17 0x2e42449b13a172b688e85ca4a4f410289a6e0931cc1bca727494a6623a44c8c9491114fc0a64cd3d47c4fc8508511d1ec8f9372661cc11d2dc528814dc5c8474b92724ea2214513a3ba32ab8448a2828a224949b17e4649e88d52c14a9e945129474274b911a27a929964b85b8bf0e60f22fc2891126c25c7707524a0fe22e5aa3a11a2792609716e9ca3e12265a3614d20c2822724689ca3a8b92b2465c86b2661028884ad1d29a2049991124c474298ae2222228e8e610627e398570ae94d514b946424c1e51d11a1dc6b89112e8d8174368de0731bcb108320445c8d26caf)
(br 64
(k 8 20 0x2d93901bcad1ecbf03d8e6558cb09b1aea581747324c35c4fc9b92f1fc8f8948948e68885347f24a89a6622e44c2e8790ae428494464492b4959391ae1d44f08307b05711109ca3226c7b29aa593320c5d0ea1392752f08a0ba444d724a4b41149105d1224692e1564dc2e8932462345552d1394ec9e891a8a4a41362729e88d25c3684195a129174b18322149292d17b17b24c0f624c46aaa08354c4d52c94813483252218a59772524e5431b74fc28a46a462ca106929571254b56313c0b63d816c7b24cb18f28b815a28a25c4689e4185158d4e5172668f80b520d3d10a10c3996d06527e369331ec228b79631221d4529554b44bca28892b409758c4f14ab283685692326c658ae8895e18d1aea889692908d04924cbc9121ae8c8852b41dc24d374ac9c88b8d717c26c165391ae4acb709688d13c5fa4a1d51b)
(k 6 13 0x3f85684c8490824744493a0f2579250ad13a9b92e2ba23a4ba5219650c418ae13615ea184d8c60a625ccb04924d1b)))))
(br 142
(br 86
(k 8 22 0x2345a850c0dec2a36449112262d53d11b5b4478898658be9511cd1b1135b49d9920733244791115e16555065a861969e96525e46cb68c92769484282aa8b8de2349495e2229996d16d12e8d97209555450c1cd1b25e9484a832124cc84a97d4c40de44b121641bc949551a44c42546f246445390af26264864ada3b82eccb2aa06f50caf9532ca1292e49e9392a6c795e4b406325c5d8751a9554504a19722de98a2eab89499215e9d92b25e4cc5a4989a91453251b2462aa32c9da260c19774f435cc346ca196711b4ac4c4c92522e4aa92f16744c9db0a0bb2faaa89d17213a4291b28a888704932361bcb295519235c9789b83ab522e5115b4a9025a4b83714e13c33a864994d0971130929ba362362582a5772aa57c5c88501d43b53d6d1368883991b2bc6b82bc4491b0af30d114bc2bc2ca8d95524cb192d45c9f)
(br 90
(k 6 14 0x9702545924dc116569c24c5d246a789484a972049a2e444950ec2dc88b4e5f853d1b4f424c550254bf0ee27a57a2e15e9b845a56164a7017517236be8bf08b48c711311512bcd7)
(k 8 25 0x970732aa5791b2542bc2864492312e32c950c656c5397212a4f86d045a6244c524136a49528d84baaa0c65553309514909b14e4b8bb25a88898a26262998c285492a35c4dd4546c8908504a96e24c3f87308b4bc2e92e13c2546308511c3a82144992a4183a8934dc22c5551103a92a35d1b1bc368228b69552225145b0ea25435c17d4f13626e25c951bc30c3a8b74bca90a71ae20c4b93e5c93a1360911921d44f8b7254a2a361361a81bca9134988588aa29d3d08b0c90a914e4284584294b25eaa86d13e5c93d05ba9612e378c91264a84aa621430b955c6586d2240de449521dc9e9764e8a484a9964b4b28550208a097227c3b93a13a6145b8932245f99133a428c2a8a1b43a84da7a8d84a95e8b8988972362c80de5c87312f2748b045ade989130851ae0b72749546c08955424c950da14e2ec7727412e448791365ca2e17213ab28af2765249e93e3882a445a9e2243b865a6226c8d)))
(br 146
(br 86
(br 139
(k 8 18 0x205130c914a1924f86f1cc1ed111532fc18b1349b58c2c6888c613661840836896aea3994b0f6244930225132de4a88891328641865aa61724b49304993e4446314b2a45d4a98ee12254c3b89304492a2c48355c2c4a19112a220c47d4b58c970104930da4793712e20c2b8651721572860da5c9523782c94a06d2a447a2212d10637893222295450136968cb54c6dd6318644c57026816d2d094889361c45288511e22423cbf1b41a49308d122419025d851448a964ec9f820c4a8ee55c5c84d8834b448ac62a225aa29373662981923289e2ec198410408951522695111209cac8e60ca2987f119295531530b92222943b8149924e42545c8492048360c0a960d2d1832ae4089124c08d1dc4a8831192d49b902444209865780cb30c7712224d8f0adaf20eea19a11620eea8aae0ea3525c8be95d5652d0abaee4b53d0b1b2e294499512ee5645652d5951b)
(k 8 19 0xbb9654dc4ed3f07f17e2ed2f02b9724cc2444d95e4fc148690bf225110578890eaa991116d16f4ec8884994e4ad3f09b35c2244988d25e54c9d93d4dc4f1551762d51f0bb44c32c57a362224cc8f8a893327e12e8f9722664493908f92e89811e888e6514c9032c594dc27e6597220c4988d186504a99392bc15eb79330478ee0e657a5e2ca5c84ba8a8c84b8428af13f32c8fa6e54c28a58d4155c4654d46c9503a84f08a2b2b2a6e1a46191f226234a281d444a225944697246c2da23e218378af1dc47c4b0af25c5f4c946d410bb236a98d7025d6f2668897923e514a98c94bca902d650c5295e30d371568882ee31a22534589532aa999411191534cc4b8ab23e9784ba260c95949e89ba3e8d85788da5a6b813b464731dc19425a5a47c1cc544b9077325110972ac47c24c9728289824d1104f58c619412a6222898b19ae3f8558498ee44d1b4fc9f))
(k 8 20 0x3fa262264b89c95929a11b44d7730e2e4236a096e59c5394547c1769f91b57c47c64aae2de2e44b455c6d1728d9ae0235411722ae9e94a57496a3647c9d9534dc1ae4ec2aeb695d5e44b475294b293d46409a514a50a51b4968ab03d2e44b4851128883528886d1625291f11a18327e5280bb1952d0da5282954d1124085891aa989697209a55a3230d2f020c9517e0bf12a324650e24644656516246829226c65145464bb12a0721649b9712ca09f514954e4574c91652928da7a1621620972c42ec8326c6b8a70a49765f85da2632a5a2ca1765f972528234a50bf4b48545c46c6b814c27c41ac64ac2d1ae1dd2d07a09f8ce5c93727247c8989fa2e0ea5785c89346c4e48c9ae36855c5793f4649b91f22e44489826a6625ca708fa7258c958325172564e4a729a17e88a7a0c94bc59517234b5))
(br 158
(k 6 12 0x1a92a48d85a85aa36b4844a8a1a945c2ae8b9231a4a09110b2328a29652fa16a27cbeaea4ed1905ab529495a1292b4a5)
(br 150
(k 8 22 0x5656309722213e9f8a895e4cc52d1f09744d551ae09d5552b2d44bc4f86b93716e8d9111361b56d2e43b82e48b06545c8991b4c412f172594a294d236bf93e45c2e44e8b12ca2fc68557286534a2aaa8c8a91312a632c634aaa324dc94853d55186978948592ba8884da3615926629644a624a40ea8886587545c45d7d2ce2529d9720574c51305da2e1769798d2568c8278750948b95444487514a578a88fe1572222243a95e464898831290b28ea5c9192b25d8ae23299aaa40826e89a8645c50d3127e22e8f845d31276614b686d2824cd571594bc0851265d88f12eb68948b91452243a95e8885156d1114dcb28d722e8d95215e1864dcb184eca2a22a589493725e99ada12e252b6a260572ea54cb592b0da2bc979415bc44d5b2664ec94a7e2d68f9311671831265793f2c68b82bc14aa792e26e3b824d4147d7725e07523eb692f61c2e4d70af45d1b14306d4bc53897a2e4cd1927cad)
(k 8 15 0x2b422c0be8d88b5e4b90ad25eb689797626e13a5d8ad4c42e44fc256bc9724e8b7a9a12e2048d95a1b4325510c90d22e56d12326e13a419754c55705d9390812e44bc2bada25cad13f5345e46d44445c5b52f0934ac9fa320892544c4aa88917d1343a95a16f12a569191dc2724993e22c15a24c4195d5bc4a8891b426256955232a695e2ae4bc9f9450ca4648d8a68bb1534bc9b93f12e46c9d0aab326248c9455b4274b506316360c97858c7745c27e64aa612f236a991127c54d6712f126c988883aab21bcc3097959544812b4134578930ea09d134b95744ac3248d919176568891b565))))))
(br 139
(br 106
(k 4 9 0x5fa924a49186054926e4c49192926c61965)
(br 148
(k 7 18 0x968cb1261964a9492fc3c8b113a8e85f98a14914924c4a8cb1120c5524b90bf1b416e2c45a8c5176a496125e4e86149f2b42ca5685697e1632fc5896a32d250cb1252b4a9474bca965640af2545a8b7a9213654a3a13a648bb03689524a8e95a2e62ca928cb18a4ad392ba0c532d2d4f44aca5)
(br 152
(k 5 14 0x4b5692fc2e95a2e22fc4796a15232ca48af10a6482753d2dc3c8378b52c42dd2f474a28a5)
(br 164
(k 6 13 0x13928a274a19630b927a1342fc2fcb76045489d0b511e30d2f05c8c927425cb717e2bc1264796a4bc9509b18a588979768e8a5)
(k 8 24 0x1253025a40af58cb09792e653cad2ba0532bcc54e44e5110fa2740c2a725dcad494c48791632a6494408933144dcac9122a44c9694b42b235d2d18312d2b448858897314ab8a532c2a66492a2b24e46496a07312688861a5a5a5370e225a325254f4674629412722d44a92d12322254c618932ae15a2252d4f45947113925ac292551415e5689d0d215e659112a218a9697215a0de2dc42947056a4a4992d09e95a65a720a28de51cad6643c88913217d2b4c90ad64432d8913d6042b42bd5118332cabad216a2e6595390cb2249d0950591256a4ad122c282bd512ae27abe89d089604ae92d2d221427a56b0a5154104989b9430f29c83c912c2849a4a2decc8aeaa2628ae98529e51424d5131224aa08578b75c4c896925e5c84acbf13e2c46489b84ea7262852c4b8f21b44f8bf2e42dd2f036996314c48c94f428a5f856a7a1e45887d2a43145a8ad13e2a4658af06f2c5255851d)))))
(br 149
(k 8 20 0x27e06d22d5715e6b8232ab9ae6291f119062a92a0a8e28e5049ca9a4c43022d5474a454d2f0af0c514724d1916510aab8b2a5e4c4a49255142ec224af4f427d37045972494ab93718646455dad2e252440a5a1ae29414d2e4d70632966293e12d27cbf25e17e9889d2920a593e6292f1869e83184598a30c3f92a12a28e1984f8ea544134c52b5111331ae548d50ad172186978b105688f06e4997e0f2578d70c310a16e12623a8e35c3b85c95e06f2745b8771aa4d92a14952c3154f2ae4cc524a5a8e67c0be4994729e5f8371471dc2c58314b14b51d3d06318114cd70b729e9791616e35cbb13d07725e2829b95a55c55cbf1aa2e45b8d72a51d)
(k 7 17 0x2324f4d708ca5e30e62a22504445451454a41ae629532665154726215b604a28bb8974a4578b28b9272604619ae928928929592d2bb95d2da3149895f2825ad3727d3f1aa4b409e5149e88f2742961366493a4bc950d612e58828e42b0a2dd1311a2fd1d))))
(br 110
(k 1 0 0x0)
(br 142
(br 90
(k 8 19 0xab85ba922c4428ad25e0ab91e44c770630ea1fc488a493524cb709b89b91325e3b9174d44bd5313922e9295a122234478fa5489a89322c0e42c29aa8e25c23d171264449f0a11621dc4f8870a794230d2f0b4a8e4dc568a28ad45c0549f2229ea5603e92b23c4c95208722c650e207d4d45092b12e2662269aa5e4f8a489304993e2a47345c44c24d172b4bf07701269b8abaf21d88514f44ca92b4a4a4210e28491895a2209921d47095a5e9a81ac4515a24c51d632421264784ac48c5f92f0e6458630d64290e11317ea392111ca912b4dc1ac908398932fc3192f45c4d426a4454729e48439097a8e95849a2e1423293727cb908b08b2845c9ae1722ae15a135264568ca1f54724c10e5c94711328e56a5a11e55c3f0994bc4d4908aba9233a26424c7d2e51105c92622c4f8372841c488856871292a389285f0ad1c5571dc172498630ea284928992469b8498a10ee19c3c8a48e206e66c8f45cb3)
(br 69
(k 8 21 0x2424291716e14510e5b43b88a1722844d2621c41bc508588b95b445d8518522403786753c8bada35c449720de35c5589a90817290ada3890a0378508d2448870ce1dc451324c438a7a4e82a44d4cb256214a1154023d1725650a8a484438909725b49d13d09a9a8850e22c46d032448c5149690a27ca3890a6a4391707113c6b9721724485c9522ca13c2e89094721c2e5350e2a482cd4926a508388a49213253d274651210d713e2c43684d91a5c8990f224435ca909a4f4448ea09a90e28448895a5e27c8b8509624e8b311a3e925)
(br 86
(br 89
(k 7 15 0x28a0bf24437a5a2745a457937048b461844692b0745456f09a92f28a9693124a2359926408f1263a88d03a95e2ca5dc9315132c6526454545484274390451611b45149d16913a3a851465484285251a4144a991716f4b41a5214e422e329254a422e9082382e889262908774dc1cc545210ea6584845d10419c46a5e28251495890a6a438b78874941fc13c929351dc4d48744c1cc1dd2515344cad9232fca9)
(k 8 21 0x8d1791694849314758c03b54c32c49224498c617e0ca348e608f4844ea8612618c65849aa61cc215254e4224c30ccaca5744883890a495291130cfa8e035a6e9e8a385144d69266c79570a154c54c8990a1320ee4397e0d62a65fa5e12663cb90595791d49a83a8ad84c49e9794d4578ea094234bb94b5953708996e22b1e05fa623b90a5146b846a5e29ea9a4212113d1ac7707721ca5913077286a385a4a0a6252c2ae9aa7a26abc81cd6951ca8b1e262234b09412260fea389b9422fca292557426443828561175531aed189884c5212a25c89ba7a2c25054b14708c505251571ae5f92f4ac0d632d4b18624cab8ab865ad251450c6b4f423424c24c578e61264c5371352ae4c4baa8606524ccb1bd2125e0751ccbf45ca9))
(k 8 20 0x2845144443a824cc919425e30c3990e24c3c9114d45dc888a8a8e8997222e9e88504d4cb11e484b92c40fa03a9264d53d1432c43194222497a2e32c908ee1172425c84847914232c7508a1422a85942253532c9e867262284388ca06722e90890a9626e8982b9624f4990b90a14bc4d46592f292bc93d514b311109b2241242348932c6b808f5145d2d21f53d0c34bc1dc5ba260ee32c44c8f1755bc6d28435c5984f9474d53308508708f4bc89892142368a2a2206544ccb2665c85985a46510a1d42149b0872e45d53926624a6208b8650be429370ce10a889721dc59899117112658b705f1d42dd3d1ae909524e925))))
(br 146
(br 84
(k 8 22 0x132214beaf24b42dcb10cba2e4dc890895741961ccbb9371323285916626e4da7a5285c83289923e5f96a2f2594122348dea2e35c5b8850eea082ca8b8d24d44d43a91f04f2cc45cc19630cc1946916e50c18c451ae27e89a8209f9571d54125a35cc31bc2ea32c3b8af0ba8b8b726a35c8faa6153504504a195345c6b97e2ae2ae30c3b86945c1dd1f2d4ad0578932b4478b91962ca32ca49572269f8c913d0b297d5e4ac92d17132c9c95a8b8ac96d57c10a2ea224ad45caf88754c1dcb88b92fe0b32b4870c34dc9c8c947c5945893d2d48d4845087d)
(br 79
(k 5 16 0x27e5f96a2244d842aca14a468af1968b95f0614b54d51f0a099610a8b92b1369b9190a551c2d529)
(k 8 18 0x13527e5987519222c15e5991f0b132ca514922659455d2b0a388b1868ca6a4dc5251723e5a856aa21ae1632b517166968a384e47f31a8b8b7a5a2441222c8492ae3b9371174fc1dc45a6a4282c65455754c2e57705a8b923226c4b986114648588b922c0af15d3f1625282b44655754c2fcb12cc5b8ad9ae9a8b281dcb530c958b308a1a45888d4dc1571bc55c55c2390e2fc6d04d89e21d372b404d26493116488b916e3242ae54d3f26e09b0b321d530b315a4dcadb2644c5ba3e15732c2b4328bf2cc7729447c855042ae1142fc2fcb3264428bcb920dadc9a915709b8eeb28c197f1322fe44a5aac81dd654e4ad2920ad184a09723244589689312d137594224772b418cb71531715bccb07f2ca42858c77112196408b91ae2965983b8812fd5b14931a5c4649394f4a504c97e2343893d09325a264598972b425aac9491dcb545d21)))
(br 90
(br 150
(k 8 18 0x1669e91309b8ba4ac4bd35226568d74441e56d11716426e4d41a55728e45c97a2225e599292da5c8650b922e2525944d4948c8ad20ea5c95a16936a5c989265a713723c48c9a93712966c52d711172fc95ab217215a8b8b7704564478ac89a8764a4898aca6e5696622245c2dd294f41722a22e5591628ba6235d2105906b9592565348fa425449497331a5ca9211624613e6189345c45ca91334d458cb311144c52d310d72569e9532da22ea492928408f21c618439669a91308f53c948b724214210e2ccab8a123c26488a9e2ae908b7226978599472b519)
(k 8 19 0x8f92f4d44449c93d524594a3a8a1c44984e83e93513a2e4b694213a24650c619423243489912655d3d45c139205112b44f445a6204d21c9e85c8a11e44c4bf22624cb304f51112f12f4f4b295a2e4a49790c34c4b69531629a95211f28e4dd2b06b44c4889597e0bf2453d27c2e42cc1228f8752ca25c4e8992b447cb28530812b4b90ad4f42b42e256986498d74d44f51108b525210ba9214f457d1302849f2454914d6645a5310bf2e4328bbada9488884b85f89a07d2cc2fc9f24c27c248ee07929a4f49928412f27d4712e55c95a220732cc9795a35d3508b2dd19))
(br 79
(k 1 0 0x0)
(br 150
(br 84
(k 7 24 0x53c9326e1a4228264ba8ea2824e8692a2514705651bc55cb297e2ca4acbe91a2c65fd291a92b2186b2a620d20b2a092f2a64acb74842821865a53524623497a425145dd2925654d85061ad251c978baa824c4959b92b24e494a7a5687d14258428a052b28891355841a4899422665f8284b32429795a06f06f1348983795e5698612b24255ca2ada5d4368c32e445d31444a48a5)
(k 8 22 0x274cb15325eab8ada2e4dcad2622e42e48b0892d2a4851c8ba92464bf91f29e2a62f9374ac40865a522ca04509a2fc97861a6e0ba5995a1666582e93a4c45ca2e12f5b452c4dd2f13a8b9194d44bc8b44429e56407556452935184489660612822bc752a226a9482b90ad4819b821a410a408b326ac8806516e1663a8c2b289126aac89bb52148408b35a40cc514694f4244558194a89357643a966274b493d2642ae32c4ead24dcd49121510ea28a4088508532c134659451dd174c410ab697225e8c95a0851342956d22d21))
(k 7 17 0x464ad0528912321b44ea422924ad4522ca893d27248c5dd370459234852f1214d454d4708d02e83a879274a1514275691451b43e89114513a4489c95a29290832cad08b2e56d09d15a9e832d3d0cb5b427549023429524a11dd17)))))))))))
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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H2_R1.H3 := by
  intro c p hlo hhi w0 w1 hr hb hs h3 h16
  have h1 : 104 ≤ p := hlo
  have h2 : p ≤ 104 := hhi
  have hc : p = 103 + 1 := by omega
  subst hc
  exact one_case (by decide) closed103 (redAt hr) (fact_or (fact_or (blueAt hb) (blueAt w0)) (blueAt w1)) hs h3 h16

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H2_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H2_R1.H3 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H2_R1_H3.result
