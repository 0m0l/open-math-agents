import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R2.H4.R1.H3.R1.H1`: the innermost unequal reflection pair
is p = 105, the pairs inside p are folded, and 1 more cell(s) are fixed.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
The reflection step (`foldM`) reverses every lane.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H3_R1_H1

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
theorem closed104 : ClosedState 105 238 ((Nat.lor (Nat.shiftLeft 1 104) (Nat.shiftLeft 1 118)), (Nat.shiftLeft 1 133)) :=
(br 114
(br 97
(br 136
(br 145
(br 50
(k 7 13 0x8d0832b4518790512fc0e42764996227c448bf14528c27421c56b4e5c44f91aa48a58bf13b18e9c90f2bc0615148795a1b4988275451ae4c4a31821062b44e8a32bd290b116d0b643ca595a2725184185893a27c448c51821e84a89d13c8aad208b13a2d8c713928d19)
(br 37
(k 7 14 0x732ce4dd712fa5bc2b83d92f11652cb596331c2d2419a70ce5ac908a31312fc63a9a1ae31c3f0790e66781e4ad1162c4608af169534528a6912a282a431c7b0e64684e4a31525f82bc548c150c2989b11669c8312745529)
(k 8 21 0xb58438608b6b69411411ac52d1508318e294548a319e2d615228c532749493625a5044554928a2fa5155d19559415224aa60f20ae4192913aa68578ae96562c731ec2fc2525f94646435d0f03d95a63831d4918a2044a59928246813c3d8ae0aea28a08b38f64ec8a98e0a91ec518e61882d8b1a2a4c4ad93b03e9063d88d2324eb6e04688313a529391ec4f83794d2c43c83d88b2b61e44d89d13e4bc58b8a15e298988af1742946089d13e3383d90f2a41cc9c9293322a4a307928a2345287d2520e63491915256831c1f49d1ec1e4730a194931c9b8398fa2a410608e3d8f233c378a921e4e95a15215a2c4c71823148d07328d6d0578399462a47b1452422789da82274bf1374556909d07b2944586393627c1ecaf0409821f44648b08d1e420c46ade54c5789d2b44a4bf04d98e2942949d1c41ec3991528d9d)))
(k 8 24 0x17e504152214bf11a1523d8c108b2b45782fc8b1831ec4f85b20d3708d26e08549cbf0d71ed2d12914b2352f0730ca8f8a38b593714a52d7125a878469372ec2141169b885294628a9063a5e58842a4e2bc4e8528969121360a91ec7f0b61522748b0448949212947b24e57a6e5f83d85290a8f81bca527e5689696e30401ed694dca50a9304b793f4a429e555292f21ed5d28623ea496d03d84ea868f93727ea28b68b7929294a288527e9085484dc2a5931eca794a5dc9f8a190a2525ba5a87a761211452420811cca283193a9b84a8ee0632747f0f65789b0f224c4548b11a5f8c125e2dc568a323e6582d82d95e8c8939251314a43143e8948a34c49f82da4e262a99210ae5f894898a4a40845a8a1690a50fa9497e1e4628b4a8a9684a44c5534645152d23513))
(br 135
(k 7 19 0x24218e0a910a2aaab89e90609b1bc5b0a22c23288d4ed2922a6089d8c15ac9992315712147c22c57c45a2aa4815a60a4222c539130c147d3b044a2a57847d1505162ca3063a2a2e4a293d0c14ecb7266a18a28b091527e5ba5a4644b4a092901946b1a4b79430e6584638a190a27462a9212351448c48d45524b09352425051f05b87b123182358429164196b2bd25)
(k 8 24 0x146286908852a62529b94b15d097a924dc908a5a86286bc8b925256a4623e938428ad46417256a724946585dc246a5ac62929394f2b410a08b20c3f8b92a69396327253cad23e50496a8624692829450c54cb94dc4d82884a5372744487b06d294af32c9197e2864a435d191c24c49295317e53c659468a8939820c7524ac8b91234a44bd2707b55d3b2662422522522422d2534c8a52252548c520cbf8792d623523172569612ae1525145ca5a1291292b45bd451451e498a4628cb0a4a0854a44a49185b0459721510929692511a5252908b274454988655742e4a928d4328a5f84ea3211a292234524af23e9494d2a61e45c9823251313112f454b7)))
(br 101
(br 100
(k 6 12 0xb702dd2d2861f5312522ec54c17624d2d2524c8891290375349d0d25c831869286224228a98ae464439772bc11a488af48517)
(br 95
(k 7 17 0x6789b82252d14b4a5171174844dca5a2a10a8c94a1174ecbb1170a0a422669491523252a4e0a29368b8d50f624e4ec2ed1128654c9312109d936888fa50812ea99450854a4a50a5284b70b708a93314a1f4448772746089715f266518b745c9d85b9aa5c824c50a564dca381b4931691cca28a5b0656c2a68c87b0854b53309d0bba5252a868b8a9a7666856455412490a5a3d84b13a2be242a18ae2668ca2e354af)
(br 140
(k 7 14 0x12654c2dd2f2142e88727216e4c43c9722bc0f24bc9912f1324b84993a252264b9171284528af3344a49794b28e2bd270b72366784c4b796e52c4cc4da4e12e4e8a30cd2ec0a34e4972e456c5095e8b8254528af1325b8ad11b49d11)
(br 75
(k 8 18 0xb72a628c29aa99729692525e95851a6a57ca082e654d172722eca2a5a49c3f91f2829d92924219e0952bd2d13b5142dca291f5042765b8c14c44985d92d49c51a2222a444182528679762bc5b9061068b863517145444a09691374546c8e6a589092d0b708715e15a6786a96e54c8312628d1111147c9581cd4b4542dca9a2e50814626c488a545ca085c8994542b921222968c115a04ca2e24c45c9124220d2d03aa8288854d2d454b70730a28832dd2d52c14a9699e4dd1b)
(k 7 19 0x2522525293945c8884d92a264444c724e28c22243965163454af95308898267856911276978bb0418732861fc4988b1462bc2bcb74449a85b8978cf26e49cbb15e21d150b73654103045da7624c5b94344417688a4e244444af0a54c52122e22e22e5783c89912128a578d92dc4545781e5312dd4f09d8ca214c087d28a24c870ac96e1e49108a976668668af49c53ca308895e2624448919a244444b4885132484591b252a5a508b9)))))
(br 93
(br 137
(k 8 16 0x30454d3127e8891509f25292846a760c11f44d88533d4b14624c66c4a454c8d17210a408af30464d3b0de2864982583492924a49850aa65189883496533c4c517093234214b10732421f49f4455f2fc2841b42a2a6894a3651aa611a25d3b05f0a10731529d8548ae3d95f0349422645492688846d4d2225152517724228c46d1111b54ca2850ac20a192a5fa9a2369299e04aa2255c690f22a4948a994d2524c8651728ba5a262096a3656ca793f2925185b2429a95728e13e28e4fc3da6225a1ccb291b33d110cf1274c5174642763d94d12125c2e86703d8fa6795f07b1c44844f957214c9)
(k 8 23 0x4ed2109904ca5618c4194b2a650c9492d1374ecd712b2e44accd4bc27d3908f2dc464a1a4e1361451b5391190931b450a5e16e2d256d2d1424b8b4a961ec67896a9a2625789c83996e9d89da868b86693b4944ecc10a112d2ae51450caf1069b83d91a1bc678b724e26c2345fa2e8882c6979371ae5249686b93733c3351708c99a5b89ba4e3841294649692645c4c8c128e524b94ac4fa2a2222dc4f816e3192d0a333ca127698851451aee27d1701ba2e66825d114dc1262652d28a5c8368a084ca5e27ca9a2a1461e4b90f633c93a3232455c96830a4c921252a68b115a2a4b722e27c124a108b8a313e4bca29374b454d190c29265ac9b963484973851b))
(br 137
(k 8 26 0x12e1069d89191656ca5a220c1111294498854a42145093a1420e288a8a2e49b03e8a1046a8a28a4f9474c49fa2209f4454d1265184555b2521bc12928cada5a3249a90f1ec2f65acb294914256c2848128c5494519a146418b913a9180d25c8e128c0fa94961102334850e64584548b18b48cab87b51c28c94a2e52c24c52a7608d28cc150c5a44c49315211c27ca109b2341cca31623152504f9164444e95929225a959aa096a761628b97e0a2946354b125226c6686a9822e40f6498d508b2c49d89b2fc0f62a494899444488c125d230265231ec4f8510ca21c96a9616b48c4ec9b2424a44189743c445191925786a925286304358329152d650c12e888bf14a24d2328c11526cbf1265091b0f617e628608bf2a417e4da960c544420492953252518992362a46aa5a142314ad232324cf)
(br 141
(br 102
(k 5 16 0xf62b64d841a5e14a4589329a4e460896a621368b92525207329a4a48b88326c23e4d92e8a887a765b8a1)
(br 147
(k 3 7 0x2224d87323231448893)
(br 83
(k 5 12 0x43c2321b2464a128a4893b2962948796e0b746443d3b12e4d8c9)
(br 103
(k 6 17 0x28250898a464ecc125a4cc4945ba2e4d91908c9364982665081a4a12dc57c9c9334653128c5489b95a31c628c9)
(k 8 22 0x9194607d10f08b91928a268a1a1e12e35a5a5c8a128c2944cc1bc3c9464289701d9465089691647ce10b958c43c25a1ac972e4508c91ccb70a51c204338425c509411c25196e1c2a78708444a5232384a319248c608c51f44b425d1913e45c9b8c9246488039244a350435850a3223c25cb9296324734c49d838404d29425c99085284294a9384638914b4384c192f22c8896e1c2a2873098822e488c54c4262269452952d1625cc26246458a9e888d92dc919460c69d90604c85dc0ed6b53c9726a1ec2c531384384a10972e446894a3258c3996e02443c8d94c4a112a1ac4c81aa1c49712a96972234b71522b45894648c6493b14a4985684b460a762e62660e6bb9414ec48452ac687888ab65343051722a0c630650418d632846c9392524cd3114118344494a3210a24ce12dc5482dd1916325c1cd0f1625c81424b4a69174c41cd0f1172e46c8b12dc7092328c9b)))))
(k 8 29 0x13b13e15a8b9472bc4192b09f0931392fd1710e54ca325e0a32c4d711726c12d45caf22227c2c4d708b858a8a0fc4c94224c22252825cae94a43d45116094a624e48c92b2d64948d26cb18d52fc5148712217e4c48b963232454b909c97e708544a292d4bc51447a2250c514529192a2ae915143262398a295e4a4d711721e6294691855d170e14bcb0845d2d2e425ca32965145152109122e5149c96118255ca68930a69c28f88b1364852927e12945d431172429d82e51922e998a395326a534b09171464eca292924295925090a868791122a3543996e29c0c697e26ca30c11221b2444a513a464294a113e52c4589310e988d718a2b45493b19249d2333c02943996b5151112f0e66b84c4419624a445919136314568af21e428b91c29182bd1124247c9590f50c26288a722568a887a66518cf16e4ecc7))))))
(br 108
(br 136
(br 135
(k 7 16 0x12b12b27a2c4a18909372ea4e45dd550b49390f6aaa529d96e48c2464853b31c10e5c92153c48c5f89496e1822943a45fa524e45e4aa87b0d623d2b1791774acc70c748d3b26c928608bf04398e558b9043a422c43794a56c5552349c17225c9b89f9569d94f22a484929270de2dcbb08704693613b234a5286454c71160e207b48cc722a5584fcab2ec2c6a195b2760971169e94a27a9f9252dd1d)
(br 95
(k 8 16 0x994e4608850ab32c870a91d5272fe07d57d2b02a9822ea9d8bc93125e1574ed5513148d2b12b19c09d4c4a7aaa5d411a2055510a60a7218213aaaa4e13b5545553151457d1326c33c5584687d2a48a855820c8719628c9d09726c1f5155541f429c9593a24a5543e936918328872c40e65b93f16208665a828e85148126e1264d97612357c558558ae2544d83046528225e48d5f0671562b84594545432c950918575548a89b12a2ac7511513f53c608829c86092917719e56ca293f2769c93d226ba8988a2a720bd5552324e5957117901693f6cca5aaa15628232aca2b29e84d8574c42ac6792a24633c5b9291554bd154ac1d455849946116608cf2ec2723e9431434fc98863846a8a1f5550890870ca9f8673626f41e9a530e28a4e8a2b1a2282f85d8439962accf2b616ea089b262156918ea27e146988a7a5e2aa95828d4f48d15474b9)
(br 145
(k 8 18 0xc123456d1d0f212e11a14a4d84b0ea0ea3c84b95a28c872e42b447497264474c28518518a25c898ade0ea255270288a324ed884bb0a529560de14522c3689d21c3c9620992c43583b95625c28c275310d65145bc519564748703ea8e569060ab12a4d89794a0b112c13259c670650b12948da3a4683392b4e42ac754c430a9885c92629c9709b04624c194b114e16224d2720c2c41ec2a4a52ac398438b39561e4499361625c8aab5e1262ad9d1650498cb58c8daaa4685591d256c58304870ab1e432c974c426c24cb795624e475551624557909d18224c2a49b14e418b2093234471d263815a5c90e20c20c6386f0ae17231c378d2594a50b91e4304659851521962e4572ac2ac46cc713d18e68cb9474cf)
(br 85
(k 8 20 0x4395f13117227a6093f2344c55304690e254748a298e5285b81fc28c5c96e21d3118953c9d89eaea172a291a0754ec1d4a528666c4398931c2e448492a762765285c99653c18e988b96b42e58918921c7b07533c2e56552c176a9a4e14724249450cad19e5b867a568982ecb90bb454b49131365891d13f262125304c72be4dc9d8bd1152625b84743aa3658c478831474fc678224c713f28c4b96e10e28c8b17a06d4aca38938a320c27a24a6260890845887164aa88f12159c3f93d146254ad2942a46581eccb1d223c790aa2f40d4988890f245446c5530423a368970ad1e47496e4d8528262a39060b24c51d1314ac50cad0c112e4d96e2c5131760751965144391d16e4dd3f1131766084dd3f14a8d8a38b712b4ec44d1d27a4e49399e2368a814652a3a1472dc6d0792b2254a59131d41d44a8a32ed312e541)
(k 5 12 0x15b01b0869d852a62264b71064bc32c9d8fe06326c438ae0c74ac930b116e1f44a927106264bb)))))
(br 138
(br 144
(k 8 20 0x25ea0865a4643c73855850865a5e30a6e11d58c9190f34a18e0cf58cb7504738aa28e29c5045d93119a32cb08b128a508669314dc0cd2eca14bc57c28c6f22621cbf02fc872843993133c15a8e8c748c738ce21e39c5f8cf0a51a526423cb1156176569421621425d8b724610e1ccbf21e39c294738ad26228c6793917e2ec8e9562888e8a291d11f43c5f9372dc988e719e16e4dccb19a2ec6522c28e558bf0558cf50cab8bb17e1a54129e53497855a6e39c9198211e28616e89945504988e72464bc4c53729a3c8dd)
(br 148
(k 8 19 0x9589c8a693922c4757717554c2154511d4fc60abe0cb0ba5ed312da19e2fd1308b474ab0a5a265b4989475a40ab2fd432c256ca4815646c5fae22d85d85d94717c55b1e1428ea620ab3045f854d1b02d9426794717a1825597617e5ba2618216e5681ed132ac6694515b4746392f2722624745599623a5f90e5354109b11b2ac13645a8a1a510e46d31286a08a0945236668ba8ab0cb2fc9799930e46d1d29aaa85289788b18e10665851d2f30422c6097e29655848a7e98a6e15613f494505572725b889a3a8789f866a4a918e7)
(br 160
(br 103
(k 6 15 0x1760ea44c4c4979762b51b0cb21c1464bd3123c409421165c86087329e1e4a393f11b5145252323e08311315c91292106254a50f2989562ea2ac89a3a09546cdd1ce1463045584296e1064c54b11d32cbf)
(k 8 20 0x972ecab3064dca68a6a5e11b2ac9292f57c11d05b494bb1364dcab2e2535530c121ca392314a04586523a5891b48c48c7b1822ec5c85c8518972ce4893915a1628e88e94a0eaa2956336162334a14bc4c48e83aaa65f9960bb15a558a529c2865d92f14a3345c9232f42ec4b8dd0ad2ac3751b0dd1ec1422fc2852f2ec4588728c918a724c2c4658a315615612a528dd46c19a8d8dd17e49851931304c70b125e28c2ac07d28c4792f2843042f4a32ac914c41cc2a6b19562c68d97128e14628e558b890617a5da624cc46d2f0ab25e296b192e8981cc8d94223caa91f26e4bc44c9709784b976928c1146215312724d89f9372664bc2ad312e4156438a30a144c98a3a3344c42845489799aaa89fa264749c97e05d47c8e8a98e62c4478b917e24a66889a664e49ba1e5b8e7))
(k 8 24 0x1ba97832c459632569797e20c26d4711b2ac878a7a9229466913052450cdd2fc47a7243c43cad17d292284b719646c9586ea5e292b995d0cb5551d1391ba17e9781722c5632369c9792e29ba8a16254c5f46ea5e2ac878a112f51c66955226b08e711b2661ba978e705d8bf13239c559471969c9332369b820539585690c714f23a0f2558cd32c37452d492ca32cbe8a12aa574b087929e334991392141162e44da721e4a31491726085c8cb3324bcb0ad246d230295452c258d232269285885f8d2a5619c5d8638dd0bf2e452aaa2452f10614eb896b142034a509764c8a515329e58825d771822fcb71630a19764c85b83a94224c5caaadc8658c1922439a70b74e52f05894b25c5f97a5c537032cb11825089b90652c518a718e33d470dd0a32a65dc5ac51286a589317e558588aa97e58d1d1ce98824658c7399a19a528ab5254d))))
(br 142
(br 115
(k 1 0 0x0)
(br 110
(k 4 10 0x9c8ab0a516721c9789e932564c70e223c5f8b1)
(br 135
(k 6 12 0x2ae5944ed5508f9212dc9d8b29254e5770bb2aaa182b49c9561562be928928cd54c5c855aaa5ba7e13d11f494439331534fc9096e15621ca727609f8c72dcab50ca5031c99494c295514a2e523)
(br 80
(k 8 18 0x33996a295a1d48d8990b12ac54458a4a334548a70cb07d514a982ac5b84d9469286589b0fa3a832c4706588e67867afe56d751491564cabe04954521c66abe2643e8ca0249590eaa2aea4c42a63293212326c4e87306d2dc24ccd495552fc15a0e62ea44cad2dc7517546c32c19e21ccb1760ca46c452b41cc4acad23e5ba8a0b718533c5f8811f4438cd1242e85184a45192e23cb7196196558bf03a96e398b113617e1b53124611315a2ac1b44f2444786b146146658bf33c2c4cd4954104396e2ac3f84ba4222c3592325e29c48ccf162334a5)
(br 145
(k 8 15 0x4396229ca985f8494bf2aa3349d14a2a4a31392e45687b15612e12f4ac59cab2b6518928a615a2ac7b1310ad2769292f0ea5153912f58c0fa4c4a31061e43a9550a34945f8ce2ca554528ad0a349498ad610e26219412a4a125244470bf1f4494350488ca4952f1391d425ca5264c7059d25125282aa84d9211465585594a63a360264a290e3284394a5686b1460b928a568a2a42264294a29624c423e32a7246828c529620c719c28a4a4182e4274b1256328750b9162a29252fc272468379628d89f821858925275852365044849b2a24e45f8438a32e4274912accb)
(k 8 16 0x22628d2518517714346c478922420b25b95a0cc90ebba4a5288f9432725c86149094a58ccb16216b32c2451324a28c22621cb729458a7e27e494bb0b714614a6594327249450c92939244168518f61723c80f625d751d4519450519222948fa4a8999e11317660c478cb08756451a4a2c4aea622da2720caad93f2ea2ae9ea8a11a1436254561426c990a484bd495dc652ea55cad84c97548417d524654e5650bea7e33d250cb06d2dc196a192f08d2dc28c65aea2ee4c99e1462dc1566796b32d5909d177264baa5214621c55cb727ead826d2f1320652e42196e4b818e4393226d2503e92512f26c439321cc5b8b94c5550ba8cd2dc5493928616e6793104749450c558cf24a518b1504bf))))))
(br 144
(br 115
(k 1 0 0x0)
(br 110
(k 1 0 0x0)
(br 102
(k 6 13 0x9d10687831ca51422c49b26225e6594d14611a58c4d83888332c51ca109b4ac284a521e9184ad2329c2dca688326248cbf14d18524a1269894243cbb)
(br 137
(k 6 13 0x832dc33d2b073025d635049893b1414acb72ac46cb10a5a52504bf0c107d5044f543162a385f9760b70b709dada4f5754a5572865949285597e2750f)
(br 82
(k 8 19 0x18d4a48d8b7a4e2763042dc9e9272365352b0c10872dd6319608b2dc49c6598246c832ac284b2a8e2ca10692a960a32965b94311e3a4c985ba9a286678a105b9564b830810e42947116a09424bc534c732c32cb151451ca6a620995dc47cc29331060e95dc9592923e559472b212b214a12dca795b0a3956608515474c41d2a392925e6589da4e9b86385588d08d31d450ea51c418c5a5618e5185699e196988a71522360ce1275948334a2b49599629c4c4c730420c9584b95a29cb108d98e9da462861373a49e85b8ab50d3b0c756450d4f16248d0f)
(k 7 17 0x2ec2b456ca12dc16ead8f605090a21eb296e29c4f4ab1252ec5f9822fe4f54d11b18291820d0f1362c4518a71764bc498a299e25eb986390f2fc26c11a439821253045197e12e398b5ae633cab042b0a1955954925214753d450a690ead8638bca8a9e84e855065a9e3e92a9189d95b1362ac51474a462ed3749c1654e52334a246c38a129a5649783a85d92a2ca51460a4611a1d45109d12a3c81a9420bf29c5d89b9472dc8512f1372fd2526d31))))))
(br 146
(br 115
(k 1 0 0x0)
(br 135
(k 6 12 0x136448a09372948984b9331753349fa525b8aa97e1126394f021c22963286a096e264504bb2ac2fc4a48348c18e2442e89711e559531412ed27)
(br 145
(k 7 17 0x2ce08329c284cf196091306aa848854d4b0f2aa8990a2638aa99e4e4499562725884197a988bf8978c75547486b4209820a32acc72fe2f458a6209732c568c116210e538aa93131d6304b894a62658a715624ca10a913d3053b2944e429c832565f84e8bd16908b2fc3c8bd2642566389310e518a51632c414a41996284cd)
(k 8 20 0xcd4ec25233c408a69310f633d1b2ec25c9b1820bb1362c51b2dc28c7314a21d41028cb75054b0b732ca103a4912aa294b71624e45692709784fd412dc93aaa16eb18a905b92f2c66595a508a70b731d1f14b0b744c5185b94e32c438c712933c8314d05655554c589690aaaa6489394c41361961962543d936a983331203b9962dd5326e53ca552c58a3649c3041089719e27ab18570c104792a28c56851a568d94a15549c8711b2764d8564a58ea20c488e6ac62ed3150416e4ad29028c58cc10f65d8b19650ba2248f96e0f658d2b2442445187f24ec785685b9570bab18e62564d85390ea08b144cab12f0cd106a085b88e5a45d8c68bb4c4bf))))
(br 148
(br 115
(k 1 0 0x0)
(br 135
(k 6 13 0x4b95625466829cb91564382ecb910a614910cd26c918ab8e919a1d2a48328cd4ac1329592a0aa3053d10a1d2c2a760439823a55531a5b4ae85f92e214c2a4e03896eab98544c3344ec459d248ca5)
(k 8 19 0xa32dc4d8338a38b74c4cb0b728a8993b0c149c668ba85b2aa534bb043a6225466a6e12b554a1854ca5514274a688b14914a6094507346d3127616e46c60a261452628d95310e534a495d5dc4f44f5130a2a364c41cd1363c4ec515312262d8408955344c46091321d411552623a4ba93d4dc2a619e5694747c3051309ca82aaa4e55848848a6e2e225e12255aaa4ad3114151432c2653128433c65a4e1828992e2be1829583896e20ca197e11b26c6781460ca6794d304748cb5542c25348d8955bcab17a2aa5f81d5612365ca6221408d956544748bd17eaa8854c4236575311d2bbb0a15105ad5532cc14c48d8bd1722b42ace929415d27a65ace3125551b18908daaab3a9a60c294e9060aaa272b597e938658a717e6682e45f99608fa72d5a964c45ad3d19a46c2b4e951523)))
(k 1 0 0x0)))))))
(br 102
(br 135
(br 113
(k 1 0 0x0)
(br 109
(br 141
(k 7 18 0x2ee4194a2549c8b12dc30a15327a41aee4cc468632dc5892e2ee5788ca5228c4f85282f9462bc5dc2f2554628a24a416cbd54c0835853b1552f5830c62bc4b53325c0d6112b792eb1a820a35dd1709f26e29417a4ec5290627cb713b4cc4cd1712d0bd2a6a788d2ee58ca303193b25caf30414f04b5b497282578578ce27c53d2d1774ed23)
(k 8 17 0x8908708e9f89492e45c624a989492e1614ec25c31a5a0e69591758c294ad86314c54c7b0731722829489faa64aca30a530c276418a30a3ae63d83852d232a98c30952aa56c629874cd392dc3152308ba7217a27247a462ca314aa89d5245651f0830690c34ec3b8af23e4dc8f13a9084e4650a91d44ec4194a694428c54a44a44ac645210c34a53b16545d4503494958c15e4e5694ec5c8aa8c54a4a39454b411a1e53b1394a4235175ac47ca99330f24b4959175d454c4689494629247c96865069234c316345c14f4a4a313a4dc969532764b8618f2ab98211f30c4d87b27e13a13a4d97a14a4f84193f2ec54848c4cc8f25c514792bc1a46188923228a548bb22e13a9484a49723e20cbd15e518b082893f54c54d63342282c293325228258c54c8f22eb496e0a254c27c6192309706f55d531069488d0f22c227452ca9879152a292951c4ac565534dc4dd1730525))
(br 97
(br 96
(br 148
(k 8 19 0x13714f5542852b12b0de4483288e11ab9837895912a5895aa60fe4f84d88511a13e4e8bca7a09d5246544c12b23c9f29e0f6214a10a548c294471120551a41a4454d4284510ea16c08728414aaa328ba95515e2145648f2e614a9685792d11c5b4a120c13a44d8b2f25cc2964389125a55cbb857a260ca4494223d1512d12d1694d4548a52ea22447a762968a8deb085141f55511a9d82148d4ac5789b8af4cd3913d13a0851ec1ec4506b2564394210e9981b442a921fca584513a47c8d11f2f6378b791319b2be26cb384296748cbb887176508898d62dc21d3323e2d84ad6d4dd25)
(br 144
(k 6 11 0x20c55ca10a514626c0855b53b10e509391ce05208e34834a4627c9c9062763791e1d11454ec2a451a46289a1112524246a1b122761d4529255642be15d594d49d)
(br 160
(k 7 16 0x10e2244889f1390f24d824ea1a5a55c5d895959332584a292309b176b4a4a2c2998bca761614d44fc21d231769293327625abca7216b1ec2849b1768a91e07d28c5284955927625ab49550faa2989051a728a82f4a35244ec5bca28b2ac624aaca5615e3d8b5a2a2ec8f1945481ec8aa864ad37)
(k 8 21 0x3d82ee26d6f51c9d12358439c93a8a4dc2861915c4bb9475852309b5bc9ba2a26e3a8b584ac8f14228ea19572f41f9370eaa9852d452fa51cb79531532565152557c0ceae292a465d49b9574f454c1f44185d0e20c2a5a495712244698d2aa0a43a8449026249d08d1a4176a194b4dc20479095ac648c50d450b8a5650ccaac20791425eaa617a4953323d351492a6514515430b7a468f93711f1454544694b2669a94f24e16d48ca2828c5d902246b8ade54c9b850c54ca2a465dd911522354749428a8a8aaa6a584be9372be54d2b09aa4e246a3a5a9c813699a4a52c8f89589989996f4e41e49ca569294509c87393a95a5a4dd3512519559023ca989d4b53926e4f53b))))
(br 91
(k 8 18 0x47d6b26646489863a56332464a48af4ec4dd2909da5261c8996328610a584224af0864e494857ca38a750c8992919d210f22f60d220c579750af18e448a90ba9d89da722264d8bb4b44ed190224c72be5bc9b9531411ed4325226c968bb14544d255a4504235570538a94a42a4c728a9d8430548af1391cd3b28a4dc8915754c2256307b0a24ac36a860834eca9929256a58ab890a761bc4194b294899330639612a6af828d2b21c4653317623e949134953f09093f50c959331434d4708b59832f654ca296329644c58d335041cd1901955f474a09470a9ae210eafa664ad391430655045c5532264ad250af4a515)
(br 146
(br 81
(k 7 17 0x133044a66505690bd2be4b41124db161550e45f88925a2bd3909cb16b889683497aa082754b4a52302352331c938672865283d9290d69f8a48651362ce22a53851d4b19d2906b5c51307b09191a2bd1307f24e51cbf0c728ea1850a662be0c65389f2ee55c29c5f94351c54d2711f31c6b033a464d83484489619ce75ac10acb855ca72844f8a50a11235bc3faee2fc938c74ac17c4fc6d0a11ecbb)
(k 8 18 0x3062f4b785045bd4b2245bd7b176a189fa26176a3831c9ba820d650d492944652b0a509d44d770bf2722e62842755723eb4895aee948578790791610cea484a8d22442c90e2242bc21d4957c4e451d492f428457824a9247d2948c50cc289bad211a1ec06b22493a665056902b1474cca52c62d250d535acbb854d430f68a8968339292deb595f17a9180f24b473a6648c7b24258caf8448c6258538a0a2a5d8a4839c8717a9188a9454a48c84ea6a5652b12122a5a44a4589391ce9182b8de1ce3c8bb26c8f))
(k 7 14 0x18eb59122ed2125612b48447d1d48c48d2d06915314708719c21ca758460d750bd2be50458521124a11492fd150b0912474a0ab229625a4fc8a86f31ca912728e7082fd3f28664c8a9331331434fcbd08d2528f89faee22a23a968bf25219c4b49497a10a9fa462464cc2fd6b1621024495e2965044d9ce9c89194717e2f437895a2a474a5))))
(br 93
(br 96
(br 91
(k 7 15 0x3a426c4b53327647899a2e11e16913133292928478761240834ec8f14644d211471255049d92b1334e48b8a294311e9091519428a4955926e1469098913722e4ec90a7225a234be9432721468b9532651b00563e86b25c5711e0576c48328213246847847a6618a8982d07605e8d846c998d23a5455f42664691313b23c1a48303e11e1d86f52444c5148f4540d29d8af0ee2ae5e89209225a4889f24a12e27c8990a1bc16c5191a2da9091519529)
(k 8 20 0x9d2765043a54506a214468c526a26402649caa6aaa7613a468a125a19409d14e4c8e91429d90a5147b4a49284b55312525694831a9205308f4ad5364c46d8313950c9d93345c2341ec5dc899329d8bb8d2624265652829084cd392ee132a7a2a266504ab84e8a99415a4cc8a0ab29289697946c4ac8dad61254d4af9334e444c57c57cb950495a2a0a64cca18a494626e8da2e09d5242652526e45c9e9590bd4e496a8e1551941bcc52b22a6a29d209d25a5f85646f2ee25c771362842e625d4f17a55ca394b04514c4b53d2922b29baa616d524508af29e9981363185354c5ea5611e11b1dd4f12d12c5e9462aa4f4bc89d2b69389699b2ce2ae1ec74ade25a46c53abe51d134a41475149691b44cb289491b5049b9432b212d44d3514345c4792b4849f))
(br 138
(k 7 12 0x117139016d2b4e499a2e2925043487b2a6a193f28c4948b93951c28c709211c425a2a69c92145c9491d28e0b68bd27c8ea7228e92a661bc52492a264c84a8a3a32226a49290951774b4a4a7228644d5709486925c91039a262bc7708f29255c24aa4939514639621571cc9b88f2d64cc26447a8628a4dd392f4b7)
(br 159
(k 8 18 0x29e2646382992e12e8987312924244c6d12d38418e66cbb91d1620832eea98734e42148d9134841422143ea361c48d11b2f45648d91e11346d570bd3a47b4ec23428c5e88a2bc9b8b10451395cc42851a9e4ac9998b16b08a4749695f08c4ccaf0691415e5131532269d92e13213525c0d53b1a43b83f12d1444b48524a2f4710a712928c1068d8a325c25d490a307c44c95a5a106579434841468d847896a762b28d93725c46c2764a88d10a2bc97144a188625226e4cd1d24a0fa0fa8d9594845049d8aca524757907723a23266c511c444c2651b15e1d8aa96528a4f4b094923a2be928e96142d68e95350c6d2dc504366a39130bd5052d23610a949210a14745f)
(br 75
(br 187
(k 8 16 0x13e1a44dca109929227450a3a57ca584fa822f431423d251251374b43885e92d2ae4a49d3a45786f02293e17a9589ea2e04b539274a08a61c5251c253d1b54c4b48da761654dc0f227696896a4a29aa62144e4af2365b82c53917a3064a49c91d2ea5acbf9690969291c28daa60bd46c96a4a5b9062721729583585b9361ec3b8a109b0f68b8bc89617d1b00f52d0992145ea3649c2185b29225aba93e10a11b53c93a5a25a4f8770812f405ea79910f61bc46c9f54c2569c92545c5528c4a42e409d4b49f13294a3617912146c5e9254a43c8652dc594909493a513)
(k 7 16 0x4744f92b18b2be8d87b17523626e968af2dc13a474e966c2be4dd8b0e967c4e54111b2dc57caf1ae1ed8f0c59d24dca792b0c61ec5bb0613e28252ce944c2b29b92725a4748989b9d235d5308cb2e12955cb74ec094a7655c9baa64847b1290baa6653ca093b25a9c9212dc4a45ba4a2a61534a52544c274504a28aca6e44d2d1274cc9e896a72484e95a429e8d89d92d12956d53026a8c8912643c8ba96e9ca6649517))
(k 7 13 0x9f50c2541e49f03793ea18469462c4b709d947266968bc94326e55d752264c8488950f227ce90a7063a762c48528e06f3a4bd0e92840dc9f0ee45c9d14326644caf0990a70772845795727cb58b10f212954c8e96e23428c9994f45d1b)))))
(br 107
(k 5 12 0x9694348ca58948f60b950c87123172958a495b45c73946172ab93b)
(br 81
(br 115
(k 6 15 0xc646c504bd10e2649c8305391720fa4b4b095e2b6a185543e93313643856d2d2645e94352411e43a4217a24a4ca3691818d412b646c5e8992dc46c29d492668b8c7)
(br 99
(k 7 17 0x1210810c52644389d0972dc44a92252b982dc4485b0f674925136968af23e294a1856ca796326650c2944d84b57c8f8bbae65b93f15e8d91509d2c62bc13a428b615e3a46913916352d1f08d057a863d9291d2968a18470965289285391a4d82344d8318d21ec57a5a2041bca509921458a36918215230875249491f2a6099a829693f46d2b)
(br 95
(k 8 22 0x7e0e64a4b71021fc53a9e0d62525b89b51c19c4b92916e4546306524a1cc4d89616e25a495472d63d89493e49c51429e60a5229e9e892a720e15152122a49c8c93552c204a98b589b51c949274cca185e82d2a0ae2a281365baae28492a52205131630a7a5258c4d93322a29440925272968409825145794345c45c4946b0c114a4f91527e226ad88ba6650c9d096a865c88995327250c8ba5608d29626c5c89d59c4b41eca589b10a2745391a2bd470338a711a1a52907b2045c932071136a38a707b11cb189d2f40bc138a58af2c627429c6b0bd26d47026d8b51c3f18cbb8a4834a524b4508bd13207a09c6325c2c6256968bd25c4e8a5a8e4f84d94b49c1435149487313aa484e9450f65083d97a13a294af1392b6968b945d23)
(br 139
(k 5 14 0x242a193924a15b1cca296e2e413d56c57a524d4929432663a425aad8af4849c92346c2352b)
(br 67
(k 5 13 0x20d235ac398810a3a4647cb789394e27c5144e927252464baa66a588f05154348c5bab62e49589b)
(br 83
(k 5 10 0x3989913f1353051b17215346d2904190a5e83591b4ac0ec8d2dc2dc63)
(k 8 21 0x4e4a18918ce12c5084c8c65dcab8770b18e666cb58651290e60e62d89b56c4a41954512926d330235292a6a489497a2148f89b15ea587b2862e4958af94723e4cc9695b2560c14845792d23e23a0d63d85e94834834a524683d8a58d64cc9499b06b56c958e62ae56cb915307326c3569691f10a18218290a523582f08f8851ac9f8860d21cc4b439aae54c0debb95f27e6dd1f56c1ecbd1a74cc9744c2ae2ee2c623a3e4cc9708d30457c4ccc19430892724cc7d0c631457c3f4b456cbb831a265f51f12d384384afa3209747cc19631c2b5852852abe4fc3191f2b65783e97aa085051923e5e417aa0ab25842f454a5a26463cbca72a984cc832b609ca5abb92e2ee05e315790b998a4cc358b64857d14a2429f84b4bb91f25c684ad86b11a2bc8f9821065288fa7ecba520de2b625228289aee50caaa5a4fc294af4751b2dc18d27)))))))
(br 77
(br 99
(k 5 13 0x91a525c44d4529320b718c53abe96829d232669d8ada3e8d896a4a51c73887)
(br 115
(k 4 7 0x2e4495412360b394e2c51b29223d23)
(br 138
(k 5 12 0x5f8ab82828f8e65e55305f92d55d292dc4e825cb913e1725f88f902274c144c47939)
(br 145
(k 5 13 0x19ca112e24a898a38992ce9683397a09d494af11e16d25cbb89f46c4a457a2e49c0fc8705ea36264a7)
(br 95
(k 6 17 0x25245cb083a52d232a988b982274928b70891292945b92518227457a8e49c47456c9ea5a4a44e9194eca584b4e922e4f49a9392322dc929290813053326e4ac17b2dc4a47313aab8a124a898b9)
(k 8 21 0x2d896a52ad8790f63049b8b92dc27c294749352324943624b4c10e60e63788311f2952912907555cb92dc3048113a8982e494a2652c9d8832722f2ad84b9d21131725b9821132b65b87f14a3d88722e2264faee042af24b8c14ac0e62e44e96756c5294e2ee0793049f12112e2a66093345c2323989725a05051f26a2b8661e423c4648d17309117a2e45788d47c970f6399ab11f5bc47c44c3596f25c435dc998066a0b6654c3d843052a5225a4a43c93d44c1cc8f9734641cd1d14158d7714128a5549b93916d2268c91d5ac1cd1756c2c6ad8999132be4eca992e1e4630448428e24b82e48d16c4b4790de60860814b25c52ade21844c9715c998b22bc832dd1b12924a25a0a5494449351cc9b817a5211f55cb92dc5842552948424a56cb746407347cb729d69))))))
(br 83
(k 1 0 0x0)
(br 115
(k 1 0 0x0)
(br 99
(k 6 20 0x25c5540f6554554b47723425c993a425a12a3b91a4cc8aa7225a9292b13b46c16d230d247c15223444a9212e4fd3b10a2760964c85b1cc3d91525646cb71722c4528af)
(br 91
(k 8 20 0x1cd2508d56c968852944b4ad87b2242d899a3608f1ec286b494a578073495692324a4a511246c464af1b44b42bc46d2d2948f85791f14aad93d26a1622951d2324942948d91f27a4948c8da14a99b0a04a4552942655b13e24a1d8e62bc2d87b236bb83d8528e62bc5c91b44c4ccbb83c835a5a14a268bd0f60b69493b15e46c48494a264655b04d0b61ed690c19135dc495691494a49d9064b8a593b15709923a4a496a760d24b8bd12952c734fc16c9d92d3048a92b)
(k 8 27 0x16c4a44284dd1723a484968872f65095b14f0fea984b54f0ee45c4b88727c20543033942a384fc9748c5ec830748c126e509472d65ec418ae2a45c8f608710203d9423f88723427e3d81f89621ca510610e2d816c284431ec9f13a748e605091a2f44c8b183fa7e5284f09f94a419d214a608b913a15b4dc938b612951c938c645c21d2312e9d84dc9491d17a748474e92942527493220c5c89d93a1329c83da4a14a2a4c113e9980ce438552941d2a29290a130425d230a54947b1570a4ab64b85b2d64f8294812644b48307489f1cca90830734ec5093a2e46b13327e578a187346c95913))))))))))))
(br 138
(br 96
(k 7 21 0x9f1231391232643994655c8b8bba4e0489469c94726ea59962845484194e44c0ce9c88f26620caf16e09ba460e69995223c274bd16e29c2465488f102578a330c30c2fe5486111e4588109d2f44851313227c4b8b714e49d2b09794622427caf8aa8cb1161443c9322dd3915e54489a3638c4d8bb)
(br 137
(k 7 26 0x15f13e09f504ba92e5c8832a2464509ae4a4528992a62f4a317e26c6184b81252928c22cb90969190ba3287912e26caf1292ec58c5c8791ce2fc4ba5e4cc2be5c855c6528d3f07312b4a5532dc172264a32524c46190227471825694971133584e746c15e5184f94216e4892b0c32ce51d8b0b247d250a585c96e2ec1952302e52d28d2f15f15f106979232924986f0b91e4d714230c5f92523626543)
(br 113
(k 1 0 0x0)
(br 101
(k 8 25 0xa29314ac49820d2748c624259694ccb108b08b49c9493e1cc4b83a8b10ce1e4488970b127c4a49512913e514369790f2a889d46c2aa5889528e2744d98e136618524690b1224a591b1324a46393928c282518b113e27411e58825d331064fc338b5a4e4e8148488925184e84e82a1463e89f0d22c40549908f4c44a55146c4cc9fa82aa87304a555099b12495272745547312e5f4a084b96e2721a4a309d2c43d019c9f23c5448b895a9259c9d1e44cc4b91b2822897a73822c9c92f18e4e87f0bd09d27ca309d0fe3c89712326c27c9516e50c958892fc5d8af14a2e48c8a1)
(k 8 28 0x2a62deb18a91722c4af9472324bca7a462b66b897a7e2466391723e1729381069f89123a51c9c86b32622cb797b18e91a8655c928172544579ae31c5fa4617239d632e2244a395716f0d61fc538b128e20c4f91723e50d3924aa584bcb192d35d2b28c073a725189b48c92943256998b70594931292dca99174ac3889f2724944c97602aa549ce58c39854a7e959410549ce968792322fcb726616e256a994b4942bd2317649c2aa7394650cc3017b122a98af0b248c4089f5544e84c8aa8992dc2889d13e5e82bc99122274a7112252c8820c5b122968a28f2132548b10b7106639ce1ce509361510399632a25b92217a2c63469496e2bd3905b8bd4e4a8a9a15e264968a917a2c49f04fa628b9ce15e50823d551062244e525152106538b929e50ca8a46519412322ed1b)))))
(br 141
(br 115
(k 5 12 0x9489909315b09108d4ac9b08d635292c65b827c4b8895c4a3097584608608932c24cca69632bc58d21)
(br 137
(k 7 21 0x15b2dc99a3a04b96e8e93114a5355709892e0e93855b29a3046447b0f220c5c8cc91d2dd2d0bb2342ec9785d9262c51914512a2944492b12220c4c82ecb72e225e51a324949497a47c3844d4bd1574bc4949318a514a109093108556c5dca103b92e60855c971bc3ca5a4f8a0a7629c718af)
(br 139
(k 7 19 0x514842bc4b8f24c4329590792ec9c829e6d89b27624c6592e24a3c828c972c4a989f1c69189c89723a64492abe0b132c608b927629c718b723427258caf17612636c6592e234494bd0af1769d86d8af5cd3713b0578bd0bd58cdb28a13936d3b126919575545d4a29422a25649c8e30e113d2645b8384974c42893329a3043d9761765085d95327247492955256659230518c51822a45c92e2dc8d13e29d2d)
(br 140
(k 8 20 0x26256c4e44a8a0b1a55d4d2e24ac5349594a2c62729a9225b8e312f02dce14bca98498a696eba9292143845b8a6aa60b755c489814c53512a5d89594d0b74e4978e31763d8488af2ce38d2324a5549d89f04888d1469f836a9a1622352312105b2c44885e9462545489f19641859d4d0af58c58d370a748c6714d1dc2bc146968f65b865822c909065b86d09f4cc518af294294534145211520dcaf0922f62d8578a890a9985793b254c684ed3323418c91146126244a69761460da28ca88d21f42c933199294554518a5244bd09b91e11e578a317a5892e6d8c7)
(br 99
(k 1 0 0x0)
(br 145
(k 7 25 0x2bc2bc2744281b44786329cbd08f2c4488710b128c28ccb09f3042447909da524481d4af0a74a5890538ea4a4a936c28c498a73145c92e13511d314378911522958f17a15e6da6e12e1b65e8c5152252214a713624c5884dd392bc8303399618a5391a14514626c418632bc989290de2349d89f14e12665a4e152508e3)
(br 70
(k 5 19 0xbb36c4d8a316e0691526d8a51d25644c8a317227c5e45c99656c44a5a4a42ed3109729c508e3)
(br 150
(k 8 26 0x548a50498995dc4a8a90318429462243991f0d224cb75344d8810db2944e85493e126538399964b813a9c8691125647492e6144c89b14e1e4ad89f14a5e852a621332a6a797717a58c9c93b3045c8564749391722443a52125c56d850990653a4948b95dc4e4c104c93325c608f22a6989760f63a45494238c4e45d8a09770ce282af894aaa4e48e89f1c6126a992e28c5095e1462a46284f57b29a53c0b24ed4d2960f22a57736c146bd9821b61b662a424b85ba6225253836c5652125cbb14238c54caf0c10a92b224c9496e2744d8a71c6252564bb1592bc509311022f44fa8a4cc83)
(k 8 29 0x2ee5bb7232c56d2115b07b23a23a4496e2eca693f262a0836c9c92526a38c4d8cb4dca98909392dc08f2f4608c526a9b92f17238c9089b1462ec28a548bc98a56428d391375d49a8731725b9312524944fa820289b6a086d8931412dcaf93b474989251e49707914d23a4953726a0ea2629a84993b15e6298524aa08478c56e411d1b6a089d8af6449720c3d0474af1964d4a68a5504988a09760966d89093d1444fb4a121624ac9390db09713924cb713e9b84b8a2a3a3c832d210c0a425ccaf9292764b906494650bb18a2bca103128e96e254529594f411d56cb696e584a194f29a47c95a8257c998a093354c9f85b8498bb2664bc4ccb713e47c4d8e325c0a936c4292e26c4f8bd20c474cb4dc50479059d751969b8851824fc6291d4e4294c2a6228494afa1632bcab8cb1421ec20c6f1411969796724e1dc9d89f05d9b627d3752c55c549391c6aa8a7)))))))))
(br 147
(k 8 23 0x1ce26e5449f85092e44ca39312ed2511948c718db18613b2ec9289b23a48c6182649488b35d131b638d2f1451232e48e88f13a39c619291b615b1b64ad8b34e5bc478b92a647c4e848d290d74bc618369ce252a987393a4851323a1215146d9131134a51750c17689a4a232514618db4e44b48c92523e474c71c651827d131b66085e92903052905249754c25d292624fcbb09f5145484091a8991f4b490937246474e914d0b797a3045f8af0af17636ca30bf50c5bc5f94b0b62ed8b2668b827221c4f8bf4645ad171d250d6f48c9291f1891d24e51d12d1764745f8e72824948f9022e4639292a64dccb)
(br 144
(br 99
(k 5 15 0x13f28c974ac2c44da762952f2863a49c8b723e32c6191d)
(br 137
(k 5 10 0x39c9d28c9294d17612e282949d212a12e7396e1862ec5fac200911a4652dc428a94b4970c139d45)
(br 78
(k 5 11 0x15e36c4b4c10cb23a2c52314e09745c969762de8c84698639c508bf)
(k 8 26 0x979b605b9765045092e3293323a2fc658c30fe2bc91811ab78972d64744594306d9464e46197d23a9f8991d215ebd93748c3f95717613f36c5d89f91d28c3f88b4ac13236d6314625a48d3f13b4752f12b097584c588ea6e504418e71429991e13f6243492529230465825d2d0a9234509411ce2bc4bd2323c8e86d8cb0bb24a47465a5648d371d24e5450c50db1822bcbb90618a35c971422dc9588d28239c5f8bb1862466593b12b2469b815b4b4499b661c5b92e234508e717e32c619332a24fd2f161475291372762bc9494308f0af2725189926e50c7494548c1ae9186291a20c738bf14299896a3a3982dcdb19630c519332822342b8e714225c47a3e08f2ba534ab93926ab792525e8c85d8db0bb1b6a28294af1b6ab8478c11fc23c398af0a6a466d92e17636c1ceb78b79763146091e194a31234cc4eca59630bb11ea19230cb1cc25ca59b64cd371454a517))))
(br 99
(k 4 12 0x922924fcb1a5e5c44bd4d07b5a49892948c8c8b7)
(br 137
(k 8 26 0x146057ca192b23ab08ca5d43792312e2fc2b67393116ea694626c2dc991765c88109f902163136524b91763848e9469786b8bb0bb2f64ec9313620454a4a15e4fc4b8bb18626c39c5c85a489194a324a14640a8a2e211f56c9f25660848848ca327c9591d2622ec9d09505082d92e5d93f03892e5ccaf85b0de5188311aa9814d04197a448ca1c42682524a244b725c408a951454c3b94530c2dea884b84b95155c51aa6584a293a749190e70a31452dc1464f9ceab8a717e20c52cd717b0c104e92ead84ba9a4644687b2e22fd570e90e95dca18c12be45c61ade2b6b49760d71322dd711362ecaf23a4cd29)
(k 8 21 0x55c55d3916e8c943012e6da321b63f91e22d2f04ba9e9484e88f4ac4096107b2e4a28e31334dc23c4fd431b624c4d92f48c38429432c1a4a525246a8a564b18e714212f29451a321c251445a462329885c9123044e4971c68f825c71a3251c9d9311194cca1838c9ba329f8c113914d494658c12f695825d4f4a4a29760bb4acba8b70cb25c54d1915747c2e52309727e32cb0865a660bb23c7b09727e4ccb70e31c251a5e157154991d24e51d09b0970972ec5286b29a3057b0f60b755ca29251375a4bb8a51825355305784b97624c38aae6585796918253573091176514a994d56c274658bb1724a4a99461ae3a45d925272304a6a961764bc55ccb1824944c5394ec4e47492529a56c608cb4ac5bd2326638d17))))))))
(br 99
(br 135
(br 113
(k 1 0 0x0)
(br 97
(br 145
(br 143
(k 7 14 0x2ad1109c93a0a34e4a9336b392d1554ec4953d0a30a30e25592b1691114ec25a7aa285849296f28257c62c26d5f0fa9c9150b150d45051a8a9496b52c514d714b145444b788892b60413d4449b276c9832aba10a47892a5a5ad63)
(br 83
(k 7 14 0x1822761466089b1a41824544aac29682da4a3544b4a5a722a212550c52d210f6288478ea4a42589b0b235c8502c4351464a42c8f623c16c830965784186703da7627a5586a27a144590ab2c41641653b4845185acab0558de4e54b59c52c1ed3b11c59caaa522760dec393f35c1a42587b23d11)
(k 8 19 0x9c8d509ca4235c850830d72ad110a3242286272b28a1a2a0f29692511e28c8507b1821165588eace2c44f458a4a24aa58a58a19565195e25213b50d211a464c5ccc397b2a662c53cb9a42156b3a8626ca584957b143484949ab276252cd85e59352c19c4ec7b2c45914603611506cb38d247a22a3847856807961464b564d41783e98223d432729094b4ec53d250860a18ae5489295f28c5289e9255c40fa9092512759cab042a7a9d92913d4e52d03c8a9172274588691674a5550589061ec0954842308b4f48733e28c15d672960ad06a2553914a28c4485e05e23a8627a22a9094527605ea58b39722941c42ac7b2c45909e87e1063491e88ade2c253c9e8d50a92722a24294b08f524948d749533)))
(br 161
(br 138
(k 7 15 0x20c20c4854128e0fc8eabe49c12a23a5489113a2146083d94b16b485111ac13a419354ac458418b64389084595e2548f8ea3840d64482f093a824d51f11f2a449d4911f306a980bc8e946a382b521296268c18b127209d2249c84492a504608ad48420c1ec95083304a90a354d110225831765447087d28c9c9494b4ab)
(br 96
(br 160
(k 7 16 0x2acaf0a325a88b4e5d4909370158d657c939332c2a5851ade2fa15c4f089214354aa8570a5494a927216f2ac5486948512d60448539296358a994723e156b7a4e036a3e448a910a0bc528ad0855bd2512d4cc2ac2149106b294575a44ec4f452a5a484928ab2be538c28a4a4a5549a8ac927152c098d2ea4e475)
(k 8 25 0x2bd252924f4968458f62425bcba95528a2e4a48b7891306122a88a7214c09370a2a429391f2b211a5649e9129d8ac851a8e9c89693b5ec4852b092945484519552ce4e56b04f593276a3aca1213269dabe0ab565532962760a58d23c9391562244f44689cad2c487393923eac8b7a5a908b9266524958a793918b5649ba4a9a84e48b093b06a58a3849c871ac21c5714e05e8fad628a12721c8fab224ea592d14b4845ac5152125a5ed8314428a4b5211aa272aa93d4ec564564b590e4ed2b16d08d2246bc5194b49c0d6b6a42242c18c1a3e11a2949c95a4b41bc438e74ac274a72ad11))
(br 159
(k 7 17 0x2bc9094913d13918b5151f14554c5d84a8c2949514329531835745ad394751117b4cc958558a78c188b474b49464f4b19752c252490a5a38427257abe22257ca49514944849c92d24a2222c452a3e4cc5195f2a673862d2112122466d2d24a39c9b8e10bb54d35)
(k 8 24 0x1569693359c44559011f2154110e60c708a0ab29093316f49ca9857a760f252c9293b13b22c57d631215d53504953928c9393b1aa4e84a855a4a354b2a2227213a21461c950952dd211aa4cd5d16f13b47c54d255140af494a48f62229c89127a10a58cb28d51c2a08275214ec28d272665491254416e16e23c954ec3688727a59c518449165ec10e138d52ac2ea9d9112726049a89d9ce54c2229da8e514708f62ed2d5a411a4b46b13d0548f690a7619428ca59ce4ac51cafa4a2822246a8ad2ac484a48468ab15d15e5153b24ab4855a5a2e40a58d628c892ac339520a91565193d08d25571444224548e70de152146448592ad1d29423a30a8897529490935052d6d484ae93d2a6594aa9351221b428d1f08fa765249b92729447d45266135225255a4222448baa424948e8674e593))))
(br 106
(k 6 15 0x215294ec888939634b49585781ac4b555464ae896a8251454535096b06514539374443e854a525e53b04ed114b4178692661f52b5645ed67)
(br 136
(k 8 21 0x4581f93a2bc2752d12d16935c8515213a2a4ab09d1945b411a3583d9565286503c96d25ab493d0b24282951f2546144b57920c8902a5a727229c4e9c709d65c5852119316e94a9e0fcb588f0a2ab25a4a59790e12742e6a2a424e51f1972424754902ed594b45891d11d1529ca329f84845b57927a4282153d1566151f14f24e47c9c86525aaa853c6b294c14ec8a8948484b1a4e24a2eebaade2aa1290bcbcaeea58a0855a7a565813040d6478d72aaae84eda114948458d5d112548306358a316e1ec26857176bb8ac9129689da721794b41528c85d5192aa9689690a4f58312d306908ac94f3065d56b0aab062aaa5892ad6608ac8854e4302106549491555d40fc54aba10a106548734b46b08b15c1ec4e8850a32a41c2968da5d835a72bb8438a939d3f16b0aaa9ec1953051aea2aaa5ae21565552914935c7082a48707b2ace74552b)
(k 8 20 0x2d294a7a2aaa59452a22d24f41223d863234234548af2dc47a4228a5bd2d30225a1552a4aca7e11223a8f9552324a8ba9362e62dcac83dad65681b452c2b47d0b72a47b03d95aba8cc83d95a58894ab29fb260be2dc4fc892de1f847d7505f214aa8a49125bc9695923c28e3d89f9192dc47844919524465555dc26a515212da23e94927043a52aa94925a60a7214f2ca9094a9d8a305482a52d2349385793920c3c9822b414f252a589523e28d394544a4a54cc4849c92912923e39c0fa304ae8bb5d4ac9834ed3f11f13f25260ad613b13d3053913f4b49a912146484a512d242d782152d051a5ab7b4213523e4b5394552b0a709f87526a428d632e738429ae4a4aa810aaf93d2966094905195929660a8e2948c89fa3a29229451a529982aaa58b123e28d3345525)))))
(br 93
(k 7 18 0x12725c1532663852d2e64b96e23a2dd492220b707d08631e318488e625c1ed8d172ada3a49c5dc9b1ae9d89c8b951c27646d1d04ec910b629e8d83f2920e91f4970ee8e92756c709112ac09ca7624411a4da5a514972dc3794715649c6b8b95a40e916ea795f28e62c7d0b7244bb92b09c8b92423a54f4ec4ec519252e652c9593352442846a222566b8e14fc2ad15)
(br 85
(br 145
(br 107
(k 3 3 0x99444444a3)
(br 142
(k 8 21 0x3ea421ec50c871391aa46c314cb8645472be61c9f82483c95a43a8627ab092552428c6a899143454265651cc538909363b850d212944889082647d0874e44891b14aa1815b1356728c3992114e5844d8a55246aa5a03c8910b12649db2226c091224568953665bc3e848ab65188d1364f5674e4c1821c48a722b41469ca4a3254147c28c57c2a2a4a7246c3d9610a3a864c89ca7a53d5b0c083c9475e4af8a9192a1b0613292850c4e55b28c9ea3e1622fcd52bc25a4c8578b247c51d430e62422fca51aa13a5683c847d870830792b5ad2e2089152a191f5bc10c8fad6039a3e5497915ac18f6438528770a562c398ad28c08d0e651a42264143484a315a2649694a62a2202756f24a12a90a224f4a490e13a9c87714e244e9)
(k 8 20 0x6aab628c09962c7305885e518c151c488ad94708c418448c1292218609892363547d060861cb2a865253925225a50d1b56c4f5470518861e454857444928d50314890468894904f03b9824380d91128c1f451925089604bf2a4314304590fa354af2940d51823e88710651caf24474a8a2224941823d91b0c116b56caf15aa29360c14f42bcbf05f9824e46aa5a2c446c52539484132354bf162a184a852aaa28a2aa52a822bc1ecb11aa888888439822642fcd516262a760a35249680ae4389912296828d831652a6455472bc5953b0c122a56a864a44b4579aa08d2924385888d51c0b121c43292a2859d6f32e2c4570af17c484a58e629c14c2a44ca8628ca513688a4e28a50c4c8c10a28a32a45154922a2b494851a4a43815b2c44b54128d4502f94627a298f62544c95e2764d858ac65ad1f)))
(k 8 29 0x13f026a7e0e90734e4c18634dc1222dc4b8460f22d86353d5b22257d2d2d61c23b81f44889a4fc56c5b3025243847754ca38444378b72a651c7b04393f4b4a491209a1dc7d0da2b648a864551d14a26c6b9271ce47ca593b11f08312d50d3b0a088fa860d6a987310608c1cd3b49c4549b27e888438a316c444d71c22a660c2a54339d2b15e15339c26a8f95b58c20c73aee1824749c91f14e4fd3b03b8ad92e58ca18831f412a4889a4454f09d92d30613a18420ca9224318184969125185b98307b50c444a34fc244548613046b13f4e424218154ca18e74e41dc3d9212a454c634748c864d8f4a44756356c15357c112a98ae298632c68f95e0af0ad1321ec635a453c18d4524a484c104f4634744752956c10c8326c22422450c44a42318a905f0af1ac0911acae9434b4b5894a22a7946112bd82a68888fa82448264890af28c94a3a2994a3851b))
(br 81
(br 149
(k 5 9 0x2ee53c56491a5a5244b4292528851412528fa46a288888735c70927)
(br 145
(k 8 19 0x791ec18c4a4578b11ed450af58c3788708317e14b16b56c47a8a5285791114e8d8960ec56c5b0d510e2fc3791608b1323794106f2225882fd290c122a4c8f65c88d8af23e2645c9221291822fc3e81854523e4b85cac65281a95e4d88895f242494948b90b952453c3d95e3556d0d52420c1831a42a1b164f456c485395249a9290875ac8b0872caa583782d9322bc5fa2a011c6350c315492de29c8b29e888889369389296b09b28627a468b58b68f84db3610626caf11f4b415e3c91f11116747d8b08d2424885ca5a27450cbf0a61322949b22a20c8b0889162bc8f92d22a66dab03b85ca5a445471bc29e2bca722226c4b53346c32250c770c511e1ecb095514a0b88de939612bea18d54b450c46c7928a5846a8a52bc2b45288d12e4384b5493a460c11ab3a728f89c8a1a5a3a56556d1d0a70f660c2194b2b621cd7)
(k 7 20 0x12d4745b9973064cc1c29687096e5cc56d3353c16e9691154c4452715e39c4d94b23e50c14a4449c9ce2a652c9f82c296aa62bd2928665cb182b2a994523a58ca1a5a5ac73ab629e286d58a9ab62455f14123a29e4b5532d6998429332642945c456c94abe4fcb915e18c4ca3e0448c12bc54a8a4a412ca511913f4441bd291325c8578bac196e3851b14e1c226c8a8a52861ed47)))
(k 8 23 0x4b5110ad97b21c09d5ec8705b0f62dd5b4b4574a4ad646c3545b9228e801e4b90e3045387d25a4285682649d1232b658a3a3045f83d82baaa9451ec6091915b264872a42b4690919521ac5545687b10622c62a3a3540871dd1d0d2214459322fc7314e08720c1124194e1aa1328e9372324fc8b0f6304910892dd3b1c235c5c8a515e39c95815c998a524205d03ea42294aa8ae2763ca7a11a4a94b48c37e9085d12a258578192918f2304468f61f810cb394b24a91aee242af85053b0634f4b589d92a5dc12d53c9c88657cc3825c52a7a56caf98718d5311f2a6a586085720c58c57c6308647d212dc54ce746c2365ba5621c9b))))))
(br 138
(br 113
(k 4 7 0x2449c88304c94e97a4628c2ed19)
(br 136
(k 8 21 0x4bce723e24ccb0738652fa24c5f93725a4742c55514625a988949ae384ab02f8de4b4458a30ca146254908b12aca58484510c12ac549ce14a5f4255550a319443873a6e2b49696e08f39d2530c1444992d2ec10e738952422aaa58bf1464b4cb4ac14a7385195624c2567392a53c4bd3712b2c4a092d46c07b4fc5c92912626cd730e29e4fcc311632c30cab2de46ca584da4e2fc9c91d48c4c45c94f27219c8e91f25e5fca095528e2b45d8cb23648d43)
(br 101
(k 6 15 0x4dc9797725a4641c2588bf24225451956256b588728e035a4ea592b10e12660ca0a42136978498958e6528bf08ea3619c419462722fd330491125a4b139ca1923)
(k 8 22 0x52c399830f65cc9288314d304194969aa2b4ab0baa5aa1a560ba96e2fcb98851329593911e49c6092526c5192f06085791f12a475392ac348b125a1392ac9929a2ce9289310a23c9789f92d28a5ac24d732864949c91d15e5248f9469193302e49325a264a193924a54c678b7292959760555672ae52cb992a2e69791f25a06b24ce726c12a20cb991f25a4d8650de39c9788203393652c418e72549794313c568b10968d623e5544aa860c6255530af1c2588b392b162499232ac09312915e2ac4daaa23c2249ca624889fa3a2524189ca9a1228f9ce33c918ad28c5da360978ad23e4e492a32958830ee5245592d2a62bc2d825e518c1156a696115e4e4928832929194326613330411f2b5392324a495060a9624d9f045286c1850c754bc4e497a466e8548a59210a94bca6854a5216e9c8ab4ac47ca592125e9284e52f04719ca339cc3))))
(br 147
(br 136
(br 96
(k 5 18 0x52ccb1d432c830a548c8d85488b13a21c5288f08b20c538b92364b4ac8bf1469589b046a46568c3)
(k 8 26 0x918d50588970832b462a8a5d42c44a94b15aae91917e39c8508e98618628cd70b24644d85292e08b28e59c9d92330c4d91d2723c88710607935c9c88714a5584a8d72bc28c6a4a714a20c9c90a2fc35cbb0a315e23a5289b204254890349291d24e4428891b44398a31a26c5786b898aa65dc2ec691b422d6518a214978a510e474990792e52d13f13f2ac21c4b9961aea684d91233c5280de6b9764284298629e1e52315e90821c52a8a4b42b4b90e31769b8af18603d57430cbb2565a456a3217628624c468a314e4b45da8a30c579061069c8518a59964ace71231864e4ab09194332c9597e14339c5fa424e81069691919e08d51d2313b24cb590e10e5194b0579aa55816c5191a2d2294ae93903654d1924612c4196b1432aca598623a25c25d1915635c5c8af17e35855a361ce1ae559362eca9))
(br 96
(k 4 10 0x1ba1569693719620c5f9211ce48c2ad1f)
(br 140
(k 7 20 0xaa9250c33545345293b1aa4948512f1aab28979251233554905590655c6194724a32446cd52bc8f8cb0498c314638d2f0578955743493b2da2149ea3647c928cb2441aa55819eb4a7656c4189b296574c32562ec5451b2a42548f86512632cca9550dd2146aa7219229c4c91b15e1f44388312226c24a488c925e718a517e2e45589797632c95a5a0589652b461a9a14624d2f1d20b624c519492e62bc99a4a32d21)
(br 144
(k 5 15 0x9919247c4bc6e93124633c448f224a2ac8f9220bb4bcb594d27250c748c22bc28c5515232c4e91d)
(br 141
(k 7 20 0x9b8ee1aa0ab1468e9222a6ab8932bc9d9731961554749d23e4c4504648569ba948658489ba928e70ab057877544529aa4bc5688f1d228c5d89b2a42626e90a14b2ea18c359632b25589b1c614a1e4930a533c5d8831463a49e9531ce4bd2d)
(k 8 26 0x618a8a4a126658e7244244988e92820cb245292929186b86b8a72a620ca5853a86618539514ac4b89293226c6286a8e9286918e31960529aa958564d5324a3883196244ab17e1aa5784c9762e52d009516cc9354324ad0a748c3f8af10e618324969230f22c4d52ac748a310626c5d93d2a42ac2ad2d0a92bc45848a8a152292968e1055a5a5752911e28c749791b45146114525a1524b4c313628c718bb1c23c832412a2c454992559aa23c4d8bb1c628c244cb5451d04dd1d2ea5595d25a1ba4ec4749695653c9992f29632d511c2186988254c323a0d51964a95621ca5a5220c4d8bb1c623a25232c9511d2fc4394b162918a31d24e83751d4e430c9292b1c632d1f))))))
(br 142
(k 8 25 0x95a6e4b9850c292a3152325e2951104e92d254748b125e2ec2aa4e97525e4ec9b8254294974b49db061844ed8d1525051127a1572864eca79414452146c12a579111ce073a229595b2365046493727648d2125a9f8192aa86518412a384ac8a50fa5593d25e2825189b2a44b8e712328659c3c92f3749086aa5a5bc398bb54409d29265cd498527a5845888d14a50c6294f4449fa464ac1626a8e914f2862429ea228da8a0374af12e1ba3b93b19639c2b4928a30f24f4ac92f6055113a8d86aa8a12e9f9a50518c92b23a4979211ce48d1b5741526aa5a2ecb787324404993629c518e32bc0ab3749695e61c1566eaee1dc1e55f0dd4fc979216044e99d1964ec8888893739d1b23e9c855cdd25a99919)
(br 141
(br 136
(k 6 16 0x16e25a5c89ca462bc528ab13d29a15647c579431262e53904f4a94e49b03d92650c670930ab2a4908c116350d2b060a56b881ac659822c555046a72519ce1368c8e1)
(k 8 26 0x1312724f40d548c738c914e2da568b906a95626c912b24bc5d92a5140bb8d639c468ad14e2ec67a8654c9193a4bd4b0ba28c9e8e94a4244244a58c08911855127238c518bb1369280432546a8990ba558532469493307924c5892f14b25e4d8bb1d228c50c4ad291c254420cc097317647d390a64cc4988f15a28d3d2a44e413607d4ac8f94327a549391262b4dd4a49a92521416e6587b15212a262a584aa4654cb18c92ac498e31d24f4978a30a529c5d89b1729685284284292235426d5524a13a4aca50d55642aa558cb27a574518bb136a7aa201fc832bc9591f2ac5289112b26c5d8a32a41aa988bb29e2ac4c8a912a2952d12d25e2c4528a312a12aa88791525c82ea3e9364c424c4d92316254c7493d2ac998bb1465cc6591f25a2e5391c28c8968791d232c4d8a327a2969292925e60921))
(k 8 25 0x5da7652c9993d0c224647c948c91561852b1370a52464fcc315b0c35254b0bb4c48f8594bb027e918f251a9255c458498a48f2296649861769d8458c30095f430d3b65428d1f4ac99a5e0a490a47c4ac792b20f25688930c4c86197614a292619465cc99a4a2dc748a92722741769d9652b608535d2b0215232ce544459ae12358cab94730c5949691f116a595b0bb1062644989514a26d3b4bc5b9391d212b35c594c325a2bcb9a4a4cd1918250c27e50d2f0d08b11564b4c317e64c4d8972762de2ec4eca395625cd706925a5b4af94b17e2954d0e7156678e14ac1294ac4ac7907912e4b4ab094a56619ae5ac45825cd74ec2acaf2de52c4e8e148c0792ac4589714a23d2b3051108f12b2525a49ca864ec70870a6e25ea292315a2445793126647ccb))))))
(br 96
(br 135
(br 97
(br 137
(br 148
(k 8 16 0x5288522a14a9689d9aa4941162ed2d24a26cb594b2e65f56717a28e47c2b4308569524384390a2ec59c6a91f49c10a358ce2f247cb72342946a8fa2ae15f494a395714e28a93a3e29647c5da761362c28f86a9129686a8fa24a5e43547d53c2824b51f2f4ab09f0851ac104bc94e15e51855ca713617c0a995ebcaae2146b06b27c1041055719c29ca316c2144f049c20aae2b8ab94e13c518294a71252105a4410ca3d89111228c9d1350574944940ad7552c0cea295224a428519614541a46124e2d66a90e0fa21c21d152dca1)
(br 144
(k 7 14 0x5649d92325a2b2738a311a2b222adc853a7654873b421429a82a5591694ec429122461e45241fc4914e26ab48590a75644f020d4b29c3d0af13b29cbb1410f28a84394522a4485149d90e08751d252ae39ca90a3a8a23e5bd2549cab)
(br 138
(k 7 18 0x28e48c8f93324a5849693516d2e21f4ab80f2caa46514b89752664acab88f8a2b2a49d2564447c61ca38f29a8a18bbac255dcd052d435145853524e14a928e32ae508558e328e2dc4eaa62865849a9571725bd2d5241e455cb92fa24ea288314949420473ac238c508459791726a88f82b91f16c16c8f94e0bc519471ce0b65ac2b4a321c28c53a460a35252501f5575e5272ad41)
(k 8 27 0x4b447cc9abe5eca794b27e49c9593311f0854d493a4625aac947276a49570b48ca524549351452e42eca595612d5859d1611272ac568b950c71a82286c482149a8a18562b5415fc214a4afa1c6b682e5411c6604a29434f410a2949a8a19725652d04fac250d4524e51c5149aa4626a25a359433121e43e97d2aea496d16115350d3d0429454b5415442149a9472a225ab0aea2a25056b04289fa564ecb6a826a8a5827869c792a6429771ce14e54a922d22756f0c08b88551e434a922246a94551c5a42a420547156a4b322ea545590274a11462056f2c21e429649cab2c21a54914954c6aa6a2d2286584c589387a2fa2795621422c47d270e724651cc6967092a58815145643c9692ec5a45a40b25dab255838902a98438192da15c2bc5514a548284a92b251cd550525))))
(br 109
(k 7 19 0xbd11e2dc4f8a909a11e348548fe06b2a43f8b614a52c2785b17a1e89b97612d2a48f83d17606116c348bb19421c2e45b2ae51c3393a12d2e44d1aa0615bc3f8309462ec8f2344b45c84f85b4e41e8bb27628a4dcaf04791f4e45d87d2225d4ad06910e2785688893ea585c85691e4d8929112a4791512725dc3092d0fe5b4a28949526041fc5da964845144dd4b47c7185651117a4b48fa5610e2b41b9370a92dd3b0a348c4b44dca958c6f)
(br 144
(br 149
(k 7 14 0x509450bb95969cb09451ce48c4448a94560c2352923c21c428bb14e2a49c9110bb2ee93a7622210ad0896893a76bb84393b59492828d2930647cafa2a29e4ec28d4548c7393a03a90e4545d84b2840fa438a544469c4d06e159445371492525648f88d14657d570a123e4552711539cab)
(br 145
(k 7 13 0x549696e4525891492ac34ac25bc53c5587d24e51c47a8a2be4ec55a7a0a8a6a455614a453c9688a8c5a8a558a496d2ce948a2a7a1492ac9491e4ed110514a75acbd96729614521c529564ec5bce70a2ad64ed270ab2be454b093d51d43)
(br 157
(k 8 19 0x29e50c8724e39c50c52d6d2c221c8fa6e26e5b93d015c37a6e5bd5710e2dc4dc8f13d51423d1f2921422bc5482ec9c8f62157d24e08f5049a8690b44e54550c56456473ad24e8514c2935224514694a41496141eca94dc4e8a508f272a28348894a421cab4447d1370b4aae168a5afa4e447ca49375bc4e5990cca72ba855cab0a3a86be8ac9434dc9d09eaae23c4391f2924dd29094ada4dc3a9352ca16e15a4391a06a7384dc8d2ac224ba847aca11e73a7ab085289d0a523c55a22cd84785785d88d1ed4312711e9b85d9432924e9290a71562bc9b88716e4a54f07d24e23ca1a7a15e5bc3b03a9762140c5270ab1e4448c98b48ab50d3915c63141052a865849b93513ab48b4a522da5145d94b44449)
(k 7 18 0x23c2928893a142a2ad624e2925144696925a4f51114749449c4516b294ab11f28e738c293724e64c751272225a4beb062962ec444655452fa4382bc53d4b34254525183514ab11f1d4b0ab230611615d370c6ade5645bc753165b4969a52ea2d2524b68b1ab292852caf222be89c9ce55a8214115e5b4ac9564fcbe96128a2eca5abe11e57c13c8a8891765849c95631a39d590b1ad69b85585dab25bc34b062b210a448c8b2a39caf93951535))))
(br 81
(br 145
(k 7 14 0x2842f0a947c5158721c339972661ac4ac57d4b14253852d2513d4a4bb9492da50ca799b51c21ce70a494352c9492d49c4d4cd85e95f14144444529286a585c9520af06121d6322c10ec59564e42ac9c93349c0e729d4f5ad67)
(k 8 19 0x28e073a825584e4739532ad5111696949096a2ab194505d8de938a096324e52d1f08fad62dd590584b7a822e4b69455d4525671412ec9e8aba964945d4968d52da5bca29254e4604a293947c4e5594d460c316439562ec2ed2713f52c5a4c694914b4e56b11f24e8a8b58bd27a2aca5893ab210e54a4a8884e421c58d271aaa09530b72921521848714149c16ea0aa6968a288f97321d295dc52414b525453064f4b98a2aea9485e929292a091f0b19795045055309a89d2aa29492ab2a48a94b5a113914f4a4aca7e2be54c2f48fb06156ba8abac629293a2a0baa4e8a94f1272ead092914124a2aa8a92960c6348a9392aeb5859492b069f8a4a7a25aac8a48a997a089274870872e45c4b71aa2b294aee88a560694a451c4ac225254a46a94224a3c93d04d8c24a423cbb12949d5114717a47d39053c44a52508949395d51511528a5846a893a52a084b53539d33))
(br 158
(k 8 21 0x2c64ed114ac9394513921428a9c8ab48c3a8e32661112aca0875116214bd93b2562e4999271115bd431231c650c9992b5845445a5294d405b1bc5490a2f446a5a2862862464088d14323cb09296accd87b19b26c4e491af6246998449434ad250ab15e12323c28a11e4f8a94b5432142a9550ea4d424658c8f0e716950c23d232ac4e51f11f28e4ad4526e9284292315955448d3926e38c2b2aa9394ac665251794b5111e45242ed61143181296a48a924e5652509dac2276a9aa22a69c89c951276a284794508f18c4ec5713b21c2a4468a52ad1112b2462462a943052d1128695aea4cc555611714e45855f10e1d4b90acac22e53514527223e958a2ab20ce2d9271690895d455d2d4ed291c63585549c8aa1024287526a38c5d)
(br 165
(br 60
(k 7 15 0x24651c51c8124e50545454135514a897d455431392920f64e48115256429c50d6b1ce55821cab2661f8b74949b823ea1a2a4e4b9029cbd0bd20451d9530649d4525606550d3708128a9d85e87d12449c2b53b25628ab89152e458c5085b12316b51c87256256ab85148a94724a43a4e16b28643a6e28673956888e3)
(k 8 19 0x22c5393e11120c444ab28627c538fe27648d5f0ab8fe5ac928175dc2f81583f0a61eccb9571565784fc9d92314c3d9430558554a70fa298834444ad572869385dcbb1060fc3d87f11c55c5b116378918a708894ea195759c11c494a751c4a44f84f8ea444116508a213e468ce14a25650c650654444ac47c8885b4a4a193326a0fa8a9722869296e0a752422c890d214e9c8b939c2aa949492c24ac59d1f13528223e5852345426e8a95923ea192712908fa52224548b72341684905491f234ab16715640846a6e0a2afe5643f1ce13aa1848cab0ab39d6b28e4dc5b86a49d2501ad430bfa7639d1f2cea293f1451695ad2513752428ac7a2a4e45bc654e72ce29c55855a4e1ce8f833a8e9182eea497b2deaa93b2ce5a44ed1f2ea4dc929594a4306bf93737639ca1833a4695a2238c87))
(br 172
(k 8 21 0x28e5bc88b265444d9372660c23489dae61aa5494913b1523542a51113b4e5291112528f894a4a28e1169a9411292923553b25a9389d8a094924a96ac608f847d2713e55a8a24e51525444a889297d5041bc8f9254e4999352c2a18bb9631ce11f4e4494d5952152c186d22c6049ca6625a4443f860c8b2f6bbade22226ebba4e286038bb8514c095215a9c9161521fc5eac60fe9986e13f1ce5c88f2723542b0ab0a10592ac47cb922c0388f0562182eebd95228a3552713f29c37ebda7223e29ddb0b923e274bd81594e29e21b5634234222cbdb06b78548968d2b189e1aa4a49a8549394b4355111ce33a5638c2dcab937141054949494a98bb5dc9b8a2aa24e45c84e5352a65f4a28bba4a4dcd7a5a4fc9da562729984cd412766a89c8939534954308f1564b4a98d551c24e4dc5c44dd3f4ac5509c96f5549d97719423e4495529215649c458bb50cb1a8a3545f4c097528a928bb8b79aa96a2238c79)
(k 6 13 0x14f6ac51d7b1355149b855a4e13522d3313613550c9389b306b1899ad618152462cbdade2222ac5c95224aa88b5a722de93a4608519c92860d4f2ea57cbbaf613951d4512566c5581eca48bd4cc9cad6948e3))))))))
(br 113
(k 1 0 0x0)
(br 109
(k 8 21 0x1492664a4302b2814ca50468ab0f232e56c9726c8f22246d231235cc2953305354c6aa761451454a4c09732ce5d4aa89da7a152b29251294b45e94a21c5d90609a0c23b86928c2744eca52660d520c9724614a25cab11f28c488bb1f454c1a49295329e12925c832942953312928d5918902641d4ab58488a7646ccd92931228e1f47b48c46d7326e0d223c8d977266b182193e31227cb2ab20794cd4507b28caf0af1aa02369d8ee4ac5baee4dca3888ace2989daae47d5308d4cc1552ce4cc5315746d530792bc4d51f56425a4453b28ab18aaa9e04f8d213a21c7b03d8a21a57751428a8f89f26651c9e92b0654a454cab0654d454c35564528d528cb9)
(br 115
(k 8 17 0x2783497a25820c872746a85e96e2c6119272660d60f22244ca365f414230a8a132295152c23542948f06d2e49395e07f4e41fc6113956c5b89aade27299830a9e2a49388750c57c5048717a2641aca19350faa489296e0992745294116e9091b44c0794e5532c62a627249d3d4ac25c9ea7613b4ad2110e12b54423e95a22c1831888828c6b68cad92b0af24a27a88857a4206b2bc5d14d1b52c2224ec2bc908329c96313913e58c2b31653c438a789e09e52d6f0af1064ac46c331465489ea4ea1853ca5a6a2968d82252547c4d5531354f455d2d02d296b78a291f26a938a912d28247d3b0a4a4aa386642241f49eaae4b847c970f4584a94ec6645d0b0a7a564a49452864ac92a9615e9389393e28a2fa9284f15725d410a5b161128d8449590c513d6f2c249d3548428e939612564951544cab)
(br 93
(br 137
(br 91
(k 7 16 0x1410e22ee1565153b0bc8f22a44d4ab2b24942be8da8a1d22925658f1942ac2451b1c5414b41f44ec4ed7727e50d3524a0af1e44f98a276a29470c5057a363e9452ad210572764d83e815692945504a38a2a764ac450714d4bcaa626a5142ad614544d4429150468fa4b8a284294555c9a851a2a136b08e90913152105dcab0961ec7d15f60c53cab97f28a9d855aea11ab09251d2178628518fa2a4558bd1c529)
(k 8 19 0x16711b053abe949410ae4883f8790ee25293817ac28a12ae9495114b514749221291951554c0a61ec518ca50d4708d15e408508e917a4d89d15728628c4a43b92d23650d5307751c579724f813d265751d226a968a1b0a3d8488ba932275210852f4629454ec2aea995f2c20fa15e629472b228e8aa4251448451c9095e9a81d52127c28e29d3b14555c1e5151d248857827c4c95eab84897a2a6a4a4a1272bcb90a98fa15e4f8baa762c255d4f07d59c2bcc51d21222a23e8e92841f4bd4a44d425cab92753c5381ed4f0be29c8a92217a4f84b95724e578a483ba6a29c5d4b4ab))
(k 8 21 0x81137154a2a2e2f4949350214628654a499892a8e274ad93e266a188d1324ac3e8508bd2425585186311e15128c9110660c9984e97e50c9492145c27250d171212ac949114ed271532663a4b71211535e44f57326e02ea7a9489e8f24e453c9ba361531ad352e650c4dc9e8a1af29685b84285589918c2ad410861a441a865cc1a43daee2c2b2a429d81ed432e62b2a993b04727250d2110227211cbd14b1394841993d26e4fa8a0b6282564791291748b93b4cc042932969210a98ae1212a64c9565046304c8a64e52928a1324093313720d3b2fc4dc90890a869395e25224e24e46c0baaaabd93914ca2a520ca96a76a981e496896a6629a2e25625a9987927c0ac91727aaaa7622e49d2b25a889752664d54309693e2222fd2b4540974449a87b4ac2ad1712727c2653328cb9))
(br 95
(br 153
(k 5 13 0x2524e48a9172464dc938b926c4b4939150a793d22a528939729194625228ca988b24e92848c6a9465792b)
(br 137
(k 8 16 0x4d8528f62c61ec5712d2421423152910a1dcb709b4ac2d85c89911a3548b09d0fa9d8142b085b14e2b8b71722048702194211c2c8c527c50c83052894a8a4ac6a8fa33a0b2bca5a0a38ee2dc9592d1aa3e9612468a86a84555b2564f41f52d55c4b5610d49289a94b127135242a38a0a4a57893a5a2424b45b14755c9da8625a21c1125495e15e52ca53141d46a8b08d52ea43894a6a10e9683f8870b68a851d6b0fe928a794a26c24a0989e2ae026a39271aa54caf0939322744d88b14e27c6307d07d51ca3284ab)
(k 8 22 0xfa22e2dca30c620d2b0634ec22c871272843b95613b4a41424ed4f22a444bd9561564d92709591153ca30650ac8a14acab2a650c8a88ba4a445650a32e42389f2945781ec25c41a8a23409494a3593e9385c8fa0ada924b45c83f29452d2712c5082524c9391723d8d52bca30408e9294938b926c4381f8044ab627235a8a4396714351c3b8f604314f51c8702190e509391322b9531aa0c21e42a4a511228c4088a578888af25a1ac51851a9e5c82b9360a92344d8a113c2d6578a358c354448889465949a8a1077294296229771aa5789b1111112944f49cab0508318bd9631425052d0614a440889106578b922215e29c8b2ac58c1594b1164d8974ed23)))
(br 87
(br 137
(br 85
(br 148
(k 7 16 0x63c9ea960ea04847d2254b454528a298aab85096718a9282ea3154b55c5d1aa0a115b55c7517a2968d8d525a4f82a54b48c27ca98969aa9a8454508551d4284b394a22a6aac20ea07a0ea1ac9714b21c51912050912a28c514a24a4395224a27c610ba13e938b089748d1f)
(k 8 19 0x2ce0a52a423654961514515811aa04b912ac88f897056b483543689b1541d4a52a4294a58fe92a822ce3084c8a883bb0254a8e0a9a3e51ca88a590e2a4b4a4a524918d549c564564b49815056d15328e9e86b54925a2d224e52d5911b4b491947505351491490a488aa992748c10ea1a6a1612a6a18bd25a4f8d51272ae0a349cad92354cb08d50a1a3e4d447d23302c49250896a45848f8a36646042dc28d572a62947d5240fa2441f4a191220d5308928c92893a46143224b09a907d605496ac1541e455c893a23e83e95229477021d3516e51d4327e29693853d272be27cb185b55c54d2d09f354b9505150314a95046aa76246152a3862849d432360fa2aea29524489386229446d4f1a548cbea821460ee4941f4a3152c597d0771ed1516115228229251a2a46c93b3603e8ae24e3a91253c9192e0ea25c28a3a92d2465491527d21))
(k 6 13 0xa98f20d626d410f651c1362968d9465b88d88d96e9483547922c2425b88117a9d8264790a351490833a525846aa460a38f2a296113e4a46a90e16e17a3d892a5216e8d85baa626c6a90611b2dc359231721e497))
(br 141
(k 8 16 0x1ac2b45b8f24841e49917a11750c20d5314b60c2992315904fa8a58d210b924653d111234a55b09285648445ca995b2469c8ac8b927a308299232a44113b2424dc4fa3e0b62a60a1302a2a4a2dd4b25a1532ee29816d7748d3d13b02a53d5dd2316e47c48d830c690818ca992eb182846a85e484831acab14f0f21562ee065444195291aa2da8a24aa79171291255444453925a228c25e4908a593558c15613ec78c253c60563242038968a5852a224a46b14e4cc554b926a123252a7ada15152d630f4a3)
(k 8 21 0x52c871b902292149cb195f03f21d4b34e1ec49cb1b0e129242504a7983514939611aa4b5771ac5dc570a5a4e2221171ed212824e494a8a4b55b125286222a7a8e24a52cc18b19494856723e11628413e418bd1323554b2c604fa864b42f525514908d51e427cb9021c6153c8f86b24214321d4b0610c628ea58ee2968b853c8758cab18711f5dca38a71aa9c818f514a3a224d54b0ab5449493925a29650d2108724260d7749ca30a92961329c91f2864446aa7628a1451e490a960870f6c393b043a8aa389d8ae2762429c9255dc189444752a24b49a97254ca08928a5a22a7815d6124a28d632ac50d274f427a114ab0ae1351f5211722040f65593227c9b)))
(br 137
(k 8 23 0x8f87717a4d52928c08fa365288b18a4ba5a07d46ca10f208d14214294821d455249a8bd03da52142928710528d620c1c82f0863152125c0f64ad2964c2829291b604a310a06910e1dd4b2764b44a49710a458ca08fa961491ac4d52d18a15f2a6a28c547c7d24a07b1948728c11a519161d850851a3e25c9b08d88d01d8510cc318bd0b22363e89484a53c5085089e3a4971291841858126c5486515c1e41291a4972943a8a5a6a5c826c28c7d4a41f46514220c92832a8607d4a48b4546a8438992523544b4a517a06b2343188a93524a354418a51dc438bd52c1eca38d564c2824d51527a10e22421d1f4958103b87b11a177285250774a54b14b2525e8509434545dd2d1151744f07b08d284370990a59151aa3e8912244849a92904d4542e8624584182647d09e2947714249409e2346448b0d63b90e548505250634a4a793b24207497a3e88714a2343d94f18a9686b25cab)
(k 7 18 0x1450a50ca9494127214a8f91725a24213b0c41354f13b153564444a31532c68f97224253c6306314a0c64b93617a41a565589da6617206d1450464cca553c0da2c65289a16c4b45c9291322246926a4945e8a112ca312d1170634454526a14a0a30a32944b4b41b94f0c6ac81c4a79724cc41a523e85185194a4d89e84cc54c634f49b4ec29429c5286b20cc18a328690804f14e4293328a5548fa764d8a51290d52e4a32451b)))))))))
(br 141
(br 110
(k 5 13 0x4e42ac9c96317144c949552bc3c88b14e1564a426d132dc5692f)
(br 115
(k 8 20 0x4bc4fa225b8a711316e455511152229c84c8bd22e44c91053451a2aa583a92b2c614e0ea265391e44189f44416320c5bc1e4594e51113eac825c9f12228a9394b2c250c8f92525a0da4b49a89128a9593b44c2aeb184fb3e2ae2c9451712b253451a3e256be82c95e44cb49512764949a92d4f4ab052d1110635820c4ca2227c488bd1e453430624a224d4a304ca2222251a5e25622220c4305e15c99a2e296a899604dd5944426e4c5632feaf8bf9224acab11128c28d2325e4ec8ba420790e611127d131351632264f5112aaa689b93d24e4193b054a268a9564cc9192f1111ac2628a94d0a50d21f51128c1592ac9fa224ac9992f2462225193b4848b)
(br 145
(k 7 23 0x4a4a594d26e4f4568a128220caf0348850bb92925c5594a314468d536c6782acdb2e474a7629c27a11a5c8af36d1712d22e93857a4206aa766d8ab13b32c53892a2e49c9c8e92824849aac6514156578a54444449b12725e8a931)
(br 150
(k 8 24 0x4bc4a4cf2e254ca685b84b9524a53b0cb28a1fc5197707b146a793713e58c831326d86d88f0f229c4f89d97632c519352e4ac8a126249c2841221cc4c89d49cbb8a108113e2343992e1eccf11620c538b71722951305c894894a8a4e55336cac833c9112e58c5c85c93e8984ec948b936c7d1131224d4629760d527689a622269384b99655829e6d87b29a4d4a095927a48458d7719627c9714620c36c4f95f07920cab2a644caf050a6a234418ab08d176c293614a1469389d9270f24e4908e92342949392e1765c9311562bd1709594a14ac285d936136295452621b65c9130af2ac62a2215e49c05e899284cf25e27c55a4e5197714f25e17949ca358c4bd1126244d15)
(k 8 24 0x9d8d515e4849a94f24e1ec4cc9d8e317632c748a189f1aa5593525e17a41825cdb25e469271429b93109d89d9562c61b69d95e32c50a6e4c493a2e14326e354949561371964d4ab45c9897226c36c2e4ab0b91d45158515549c42931106314508a513688813688a964bd150d544c38c0911134ac5d88995e226b58a5a9e13557d5925e5b85da4e2263d81f45ba262264d89aab24bccf14b15533d3b38c294cb13e5089493b1292bcab04884ac9496e22a5e9110c6898af1565093113e518e927a1550a11525a49495e294959562ec658a322a26c9ea4a48541)))))
(br 144
(br 138
(k 6 17 0xab4e4a3a4615695832c51a464ad6313714929e91a2256c316658b18cb4ac3a891a8e2569989f106a59430aba4e28c9593529a4a4bfa2614948c48d3323e17d2752b11e2ac6e83a8dd2bca186ea2649c519862b44d8bb)
(k 8 20 0x15e1569da6e29614b2941f4af2ac730a520c2354326625e2bc28a2f29592e11a55845a3e4cc5794a968628314a52e62ed3b15e4ccbf09d84ecab5944ed432bc28e579164cc62a466d84a455a8a564a308f26a25a8f8550ea48c4b45d87f15e9b88510639c508ab30ca0826a94a5a294af861a8a14ab48968a28a924e25c5158b1f4348850a2956948a10949424d4a2adaa086254548c48c9d1ba2bc5f85dc488939632ae4f98d2764ac55d4b2ac1064d4ab58427a26a62c6e95e2de55d27127514ba857ac2494ab266a385049a95619c9188b2ae13a58c9f28ce744c24626e959860e65594313e1964b89195e26e52ca29231435bc57a4e12714551c1d54b1472bcab44c68cc688b2262ac9c94b28d11))
(br 93
(k 6 22 0x113284c288510203a5e9430fa2a46789f5042bd2d25628c8889714f14524a374a4a2651c9f8a90fa50c2e87909128c9c93122e4ac2f52d05794552d112ac9b8bf)
(br 113
(k 8 22 0xb188988995e14352d2712759d4116e5549591709fa2613544d4b27228a9591716722619e54d2b14158d2714b5541069388722e9695625616323e2b49589392b52cb3aa621c9c9565acaa95f2662dc58c1f4568732ae244959428991728c1564d456a265149c9550af91352ca2a560cf52d2712d0a144ca322e4b82948994f5045692b4bc5245782d6a292ea785796144c25d3314e45c53d670cb4bc2452748c18647c55ca1a4e0f247c9725ea588b92759d37)
(br 81
(k 7 22 0x24655427d110458cb48c619112ae2e4a79314e42aa524cb12329432d2715e2e4988c30d6b189f8c313a3d89b0a28a493a7384ea22ad87389ca46246419111361ec12732ce727d531562aa5c41334bce707d19653c6192245c48d1f12312c5c9314e448c8fa2220c4fa9628248cb386b0d52442e220c97ace4f91f2fe4d4505512524c51328e50c5692b)
(br 136
(k 6 16 0x296618af12e60cb38bf48c2647f2ae18605b0a51562847f1960fe9395339c58c9710648d4b1312fd2b0c329e634b194515ea189b)
(k 8 25 0x173374509434cc9f92725a2ac0f26194d24a186a18cf48c21c93827c1dc5b13a998a7246142262489632a29384496e51c2469c94739cc31ac0f21fcc326c4b88308759c27c2f21164f89d5c4dd0af1fc69450a8e20c9692314539c5cd270494af26a4b46791f1ab296a993e48cc3827caf5bc33d3f1252964c48f92913f15752cdd246a38a38488a928ea092d2469389492725c15ea593f16b49c832ac16e4ccaf28e2449289715616e619362465349a849cab26aa0933262b185595a898558544e7172584a4873a724a441a960ab524989394b41ad550e712e9b9231369584cc47c5e8fe22c4e4e708b1429587392744c22d2330c4ba5e24e0ab073892a393f22c578970ce5ec39c7f2fe16c959330ab1ecb18559068997e13927445cab17e28e45c9c8f22464f85291712e52d671394bccb))))))))
(br 93
(br 135
(br 138
(br 136
(k 7 21 0x29c49c2dd831625785ac9d6ac62c9ba8e1251ec8b12761c4753f0938f24fc5baa612728ca3a5a61a8627caf9172b61271375dc479862f42e56b03022e57549cc192930c3d8bf54c4b83993214607953d530bd25223cc327c45d5f0939860a59869384c97ea99832be0f28b9561722e26192d2d6186a78318c327c9b09b8f22d655851a2e57c9693f35c26e4a4c311e2acb71c2958e3)
(br 146
(k 7 16 0x244b08752be6042a54504e8579566945259162c274a12425154714705712e28cab59d130358b384e9422dca930a898bf4a42ce558b3a8a2742ac5055328aa18509364dc2fc3b9134cc59c2a4b38b744cab8bf4a54f054d132ac4c92111e1322daa193a14144c9f2d62329994526e9380b650a261a45ea5612251517)
(br 156
(k 6 16 0x2525142c4968a30a32f4a294b15f4854330c4c828a5b94712a23caf08f12e26c5e89d2c4b383d93228c2bcb90b747453cbf4cc718e1)
(br 181
(k 6 20 0x256ba9832964a426aa095129228a08f30c4e8ab2fa5845495e62cb4857a9e908a49ae0f228256a4e24e1466ba562925ca861c24c85c8d724e998e3)
(k 8 19 0xb15141e4d715e4dc8e99330615601f4714b457a92a98a4850a5abc80eede95308b5247d32aa5853cab1141f547048b1660ca9a7e0af2a22a5292c2908a7a8a1292a253ca28fa1e49f92d2ca95a263121450ba62c71a4e17a95aa215325645d5128454454c5d6ac27450ac22be54d3f0c30505791e444d69117525532fa292b0855972ba85a4c597517530c5d2c23846ba5a04a9562e47714e1a4525171132f4708e22262825245e55f2a22be524b48ab48455c2bca724e4dc5b30c2d23c8b91dc2c5171271864d49b861a8a0f26b9132f4ad0d70a30515046b8c1a6e22649d4730c30c30cbd15e35c7b05ea264f8e121444c24489a4e0b62acb915e384991490990f29a95127e484959372fa30c8b8186a493f1c29a8afa3aa289094728245c958e123c0bd4b44f85592226a4ca26514478951625449f9372562822d29ab06385532dd43)))))
(br 159
(br 54
(br 109
(k 4 8 0x5c8571462449d8a99ae46c38c97)
(br 97
(k 7 13 0x4e8a1444579672262223782b8a112a12a44c8515912550c8f2be53890889a4aa382429d94b07d4ad290735144ac4b53b23a4782d8c9194b711d1112f44ac53a5251ca30b72a60572e695aee9b84b54322654c4852b26e4a4d7)
(k 8 21 0x898ee25a474a89492724449493d18a3e89084ca5a314e102c48326634e538a782b94e8983f1ec44c6f0532263a477113232aba7623a314aa9454dc25a7492551c53c2847326652c57d4328e12915c2282d0ca1ec378b113250caa89e9332445785789e8e644420c750fa2ae94a368e92b039af23a44b519071554b09450af52495a761520652365dd1d28e59459561484ae92b2662929e83a4a48e646d2511b464282399431d20ca8e8a0ac22652d44cb70514732dca191335c54c1ccb90bf474a49211531432aa1cc5094f22215e48a3a28627a88a8a23a9d8299432e51b256242264e10972562dc1dcb928e518bb95335c0929328ea360fa1163984c8a92bc14c911512f4b7121236464a985ea4a25c6b94603e8de24ab096e9681bd1d25aa1a2638cab)))
(br 75
(k 8 17 0x3851323a15e23a44c4a4e127423a1f4e9256968e32ac0ee46c958e11c6558bd0532bd3911d07705f226226968fa244ab2e653c226558e131653ca31ae20c57a422264283d93902ad1353c2992b2921069caee34644d5f11910611c54d392222b844d1b1bc99a7618a25a508e90bd13b5142ad2d26a3e89d8e909d82b46146d2112112153c4797b1563c89d9110953a52d0915947d47455c488b12962763c911044c47484a9a364ccaf02bc834ed3903ea3625a99829e4d4afa428d94907d464b28a8aa630a96a264e4852dc4ecdb)
(br 47
(k 8 31 0x8d95650823a54c3f8911cc4088544c504c90ea1ec9d9d2314aa9450d21bc1d28991b1222365553b1f45883d83d83a47744c7d11b0ee4ec28a3b83b9d213292a26558548d20558e92849e8770d2214408ae23c518429322f49155c0e63a45e95b2d64b48895638c9993b0e92223b89da72a382223da7604ca36559731c64cc572bc0951dcab2e444c2ad4759c11b2ac54828496956488832e64cc1772aca98a91f43d883122324998ee8e8b94dc4a48896b28e5cc478a32660ee55c8991954ce1071853d214ecac93d55c51d1314759c2ee88a6e1572b4ac93d1114ac9b9252ce9c98616228e3d855c7b1bc28ce11722bc4704452130cb593b2266b84ccaf12535cdb)
(br 61
(br 107
(k 5 10 0x30d2b4449d9132862929284ed215442dd451211321a565)
(k 8 20 0x46c53c5cc730bf34e51c58a324cd3b28636c2a44a49d1730d3a32a9a765c89d8db17213c1783f0fe1bc2e49d8ae11c910470e646c419332d611b1f49b88d19262c348af1725ac60d3b1dc54c9daae26eb389d94e2922ad4707d14355c8893325a51c5d448a760f22ac9d8b12bcb74742fa584e914f054aa653853a422a6c3a36494a188c8a711d54c4ec7712d49429d4355cb38494e951c2a49693d2922145142da9d8a2a3a8da422fa5154715154c5148d94927a54ca0ac22b29a8398a9a368c83a848956929432dd1305e92d494495392d615e2f4ad0274ec4e54715910a286a292527a28c9589544414f484b9947444b393d36654c998e32262922e288a862562768892528629c2759f08f25454d3d13b22254d7719f4dc50d67226568ae14624220c3595324a52c518ba8924cd290518e6a2812529286b083a9211114ec9493923c23aa19334dc214652dcc3))
(k 1 0 0x0)))))
(br 75
(br 180
(br 144
(k 7 20 0x5dcaf0ae5042bcb14ec6d92717d15a020c7d5dc2547b07d1bd3b46c46ca095b27a5244a5792fa236b0abe2824f89d93a5942b4ab1d216e9285440f69d8ab25a26d7732e59d1b2ca5d4939614d5130948ab26a8d91711e36ca314f1564a44e9370ca16e444a494f0ae4191338420cd7)
(br 150
(k 8 19 0x27a5d51b0d44c826c954e42548f11b16e5186b89b1c2888579b627228c25454d3922606944c9917928d1b1b64884891349446c46c2aa8d9321788f17911426499a6e1192bca78e311a26c70a22153264c90a99c21069d8c91b638d391334947904caa644c7096509b504e90bf064a764f4af24e2e6748a318f36c2dc9d82dc4693528abc9532ca2041f47b15c5e49493e1d22d86544c63c5f9bb3846b8e32142a642822e3d88546c4795e2fc12a578bf4e44d83da2236c49ce908f3849d)
(k 8 18 0x5052529e38c519272ca2524ed131ae3846b444c5b8b62aeaf863cafa7653c7093746c1c28d91e26e4d57906d9170db63caf276384b2a8a4888b89b91924a2765c85f0b91f4214bd13b44c4d8e146c08544d1b2e6594a48bd2643848f009d6d54c9295d1c6ab93a1c22ca929d22522761252bc8509d385451ae88812926d7549c3e91123626616e4da7611b4a446417e8c94b16256cacaa69d899a4a0aaa8a4e8794442dc9dae61675149d9b638caf05e8db49c4653b13b46cab8a089b93d4a49d8db1c657922222232a992938539)))
(br 187
(br 113
(k 1 0 0x0)
(br 137
(k 7 15 0x12d2a2428a10d226d2912947427a9683e8b91ec55ca5abe04c89a968bd0d213b2529095d12d252a88a99c24296e29627624551018aa61792445c88e4aca08e14b5350690ee1352dca104a5791325b8b907b32437a768e83247d12b27c9d13512d2f23b89497a314709568d85584f92d10aa88b72525244d89d05592290a4a25a2a6a494b2ca274e9)
(k 8 22 0x384aba521413852d027d373851124a24e4882ea9095d272255372ce5549294902aa6e7089b13d24eaba3a57c4a54b0e129651426d271170b726e46ca4a7627c27a2e51b4e42225c83584f9723152d4ac444bf09d1367485b95917e708959ae2984e4b98a604751b2824a49c8a6a8aae2849583e9394ec2b6a88b71d2554a7927256c0874aba12b12b49c4f53b1ae384534b42b49c88da4a27c7494f5146d9221d227226c95a4e46c2588b95e1bc3d8b71b61361bd3b29e35c8554c12d0792e44ec46c92a5a5788513e29aa614b17e1e4478ad22e46c5791d14c5e88527417a0ad1bc42a2e23a5baa6594a7936136908d708619854caf1ae13649c708ae5cc27a56458aa62a628a8889d8994744d8e146c4a45151b1c2c196e16e4a45e89949426d2b1b64188e8e10bd26c5b94f06f45c54c7093d12d1c22f49126a26caa9251114e442a361174b488a5602ac6d4b494a725444b445d1146cb91ae36ca3)))
(k 7 16 0x11713a59c9b92711b11b45ca984b44fa229584b4e12dc6d94616e1412325793e2bea78e14cc28a46cb3aa613a93896a762765b84daae236b9857a66484531971652422bea08a78314a4b717327c29e464958aba425b89915a27d8333654d130d992917c18546d412a68988d8255374b44b48993a8e815c3126ce909691111d1c2a994f4dc4755f1451c251857857a3a2a67089b59c28c95aae1294cc5688f2e6938949b615565d3b4e55b)))
(br 61
(br 97
(k 1 0 0x0)
(br 173
(br 107
(k 5 10 0x1432420cc1210c42dc5d4ec398c616eb98a31b62f250d13)
(k 8 19 0x4a40a68d8bf05d53730a9d9454455329614546d331b609ba4226e504b28b16dc485474ec4f84854545c99a861114ac12a9d89917336c7314638c9985152d30a25517012a96a222644e9751629d93350c14ea989492d31653d1746cb903b94f154228a988ba6610caf13d2524853b1215944ec9510a4881f4888a14dc2644b4a08331921444692a0f23244686f0d226e50ca12443289b93d55428c7493d26e50c1f4730754e54546c45c27c5b9422c53311b0b3a36a983cae648463c99a862fcb295e0b709d24232aca242399330653a427454aaa0fa274451752aa274468ea0e94843a54524415499877050a862c4b717e634398a72553b1c605fa224f450cad2669d84dd3b54c8b8a30771434b457a3638cb947423625a3b96e27c2b9b732e16e16e9696527a1564a5212c23a5772ce30e0953a45792b54ca716916109510a2caa2aae5b88e9d29d84749096e274748909431213a57551d13))
(k 1 0 0x0)))
(k 1 0 0x0)))))
(br 138
(br 101
(k 4 8 0x7087092e9693124e4dc5f919)
(br 136
(k 7 27 0x4a411e93a6e4bc5689d146618b122ea185686d03c856926242508951726b85ca4e53c8e8a48ad12ab29250b11421b44a8a925eaa9394dc4b85c8990b112a2492115225d6104baae94851a5a20c4e8518ad0f65944a9210952c44f91d2ad2b2a652c8d82969392b28a508518a5a4e5591725e718bf)
(br 76
(k 5 18 0xd6284b72d62e497a3250c8b8e129e5549891d1264dc5f92d)
(br 146
(k 5 18 0xc315637430d430dd5540911462c44eb0a50c338a912652496b16899372ce2fc50931)
(br 141
(k 6 16 0x44cb725e204a987b50445ca98af8e12dc9793122696824457ca12dc5c8e10c65ac3d953464588cf12637455937)
(k 8 21 0x2860f29580911f44bc951426194922ea18aa85086b9263e8652a22ca9789517e46496a564cc4bc2e9650b90b94bc4f8ab2a6968584930b930ca286f13e2525595355c3884b4795341b54944c29239865252428bd13a51822e27cbd28ce30a34e428a4a49aa860cf50c559414848e88994d49c2ad1926e0f24dc505271135a45c92909ba4e488dd12b10a8c9860f28b84dc958ba4642e4310911ba4849b92b594a7a5e54c998a194b0914bce3272568129124194790d22a55710626e8c8970e12aca9a560490c34a448850af24b4588a92a69592f0d2a1828c70a564fca99372664bc34929152a693912b23252c979c629a5a44bcbd12f4a4548a68a912f4642a891594534931292bc96871a92129194348a90f225ca9873033942718dd1311315444a4af27e1c43c849a562a48e9212ac2ad2d55c17955d2918b28a3c8a90d254d4344cb7))))))
(br 110
(k 1 0 0x0)
(br 136
(br 162
(k 7 21 0x1211d24e93f0da134c283697a4f40da3c9520a25683846d23405119eb69750da7091315e4f4a68ad0fa1ed4b18a0a3274628ad1522342352d20caa8748a989f1262a69784999e28c4e4b703a95a749c24b84b8b92722a441a822c60fa4fd1d07b29a398750e153c9893b07d27e8992707b2bc588b92ac1e49487093a27e549130ea2524298d162484a1)
(k 8 19 0x6794d141232ae85b8ab0626545c8369711e42e44d83ca265184dad211a54849ca30971428984d8fe2bc52c978bd256708d49272767349e8748bd1524f42a4690e91f5850bd1853859512a1c257aae42a5a2d213213129a52c9b88326c950952e41547d4b55512d1691c242842aba1b42d228c55a5a25aae92a4e84685783f9c242842b3e28c558b489b2324aa72175384a193927a4fc4b5372965045088e93f2549d8a195e9082ac2149709f48446846a724fce123a2a4c512113d121574a694b1215057512125425cc523255411a909b131a464a08c52aa9c85051d2ac75))
(br 137
(k 8 24 0x5a4a68fa1061e4468c91465e4b893d2c25a58526604b8fe429b107093325c2f8f29a87b14d4c41c25d4850e16142159d27a2e44688c89993514655c3a9c22e45793a25a32aba04d4ae9d242a5a4889484ba66252ab8a30bd14d0f61464b90a33c99a5a29a0fa5dd350c21ec5e8b91fc0fa4c87115e324538da25a17a1d229d634d4b693d12d27a2acba8e247419e9691d5e44e9222764748c8eaa8846433ca5ae656c3993b0cf53c4ed314b4a892a2c61932dc60ca992e4c52d31412a5584fd352964a4a10af93e53c469311572ac52c7b2ce5352d18a13129aaf93f12a314b39262ea3149a8ab849a5a4b96e0972be53d2d33c57864a769089089da5a20c4689692116e27c5e9332ae648ab0a5a5a24c9d9211564e89092d1cc57a4a136244558af94b2745052107d2ae9684f8ab11c21411d2be4893e9684995613a5e8af27653c97106234214a15142769f85b92733c928c528a534a9)
(br 139
(k 8 24 0x135244971454a44c44c8c52aa4d42ea4acaa85cac24954526a54ca79462764a825cbca9e9793d4b42d29693117a5549d9774e413112ea89224a4429351512742f44c44ba5e1364a8af4e410a4889b1394c4ad8975149e8b13244b458cb8ab6a585456327232c4b46d96324c989432764cd3714526a5649689912d12d58c9b8930b712c6593b0932bc28c9b2664b8c914290821450a5a2bca593b2623d8a90b9136a68286908a1a6a126c1896ac625aa984849a959296ab8ea0934a4ab890a5a42832d4f4bce12aa23a12158d2d2669b89697249c9d99e1722bcab)
(br 140
(k 8 16 0x16d27a17512f384a0895214328b95744eca79310e129a12ea793b0f630a9890a3164c4b94b40e129a4fc851364ed751752e53909c9c24f49893b29a2da4f4851d42bc58c9125a564ab95d24e27498aaa0578cb4e42c5571574c428cb73849681f52d097244baab21c225e15e3c92e29c9887726e5c93b4d404b2ce4b84b89b19e2ac1dd9f2c6ab86789792e4c4b738438425d732bc12d214e12821ec67a9e2549da420854fc678912a41392429d9532bc9387b19e24525)
(br 100
(k 5 8 0x4bc314ab55c55d3705090a4c4b70cb08f29a4bd5714267874a4e0cf4d4b38c50cf4bd1d)
(br 80
(k 6 14 0x5cc1292dd772a60a31b5590cf14f66d2f0853a52d06f4fc08a948e924421531096b662bc4c9314740cf4a496a5e5e4214e92744b4a9)
(br 85
(k 6 15 0x11d2ae0ee4b42dce114f27aab92733c2dcaf0a99412bc8e89325a13267814c774ec538b71b4384bd04e893a6a1326284e97a7093b08f2bc5c92e1ec4d531)
(br 65
(k 5 14 0x2c44bd3107925c2c415e908b117a28c970a30a31224b8994b432d1d057a6a4b4a2a622a4b71b62344b53b)
(br 165
(k 5 12 0x9705baae4fc32ccf1274a44e57518a2bc25cbd1932a65344dccf18a15325cb714129a98a5a7093b)
(br 170
(k 4 4 0x1522744889493b12d47497)
(br 175
(k 7 16 0xad24c675331c62e4266678a915e1469484dc56832aae678588c51b455c4989f2341e424c5b8b155c57a62909c205b8f25cd2117a4a49b032c16eab90a17d213845c89b1312c632d1d0e12424749aae619e32c4b91a1c25e9252764b46f)
(k 8 20 0x1834bcb58c505189f4b490851a5e23a25e90a6a9884e4a993317c5e945094a9a5146d2dc26a3c89692928a10aab87526a908ab85baa69799e25e2ee67a7e0a2890aae25a4292933c629c24c49d91a1ec33c4889689315a2744b4ab8969462c45cc1b96314153c4bd374844b53121454c4984f146658318908e924c750a31291313a52d12619656824ce90e92755751454c2dd7710a27c4e52f3140d64285152f2b2518b113a1e4bd3842b53b1370ad1291f4930a618c7195e0cb4bcb925c0ee32c5489317a4e42824bca98796143694509312928c748b125c850478ab9262744f8cf48454c979962f44bc5dca98e91464ba5a9a824c9713e4fc25d29314e127607924c9489f0db0969b649849a7654c504631c64b95e24e0f24b93b12a5c81dccf0854c42f45b92e4a49b0658a195708f1969a8679269089797a26a2dc988cf4b42dc67939262a29c24ec6f0952345349494149569)))))))))))))))
(br 113
(k 1 0 0x0)
(br 109
(k 8 21 0x27628a27492a2229e04b96e2652d15a4d48c89d0a9485632964947302dd830fe47c7327e8d83c8bf12e9c85b92124a0e6568860b11392965c8f216c9289fa3613e2c4ab14a5183282f8a31e45586317e298ad82764ba7228c28a428a9224b117a29425c3c95a2fc55427c5887b4e4b705b92ec28b48d7494276588b74fd3307915a276504519352c49085c8ad4e42224b91f28e5e854a4a1111eca89212c64e42749c93219cbf1ae91847d6925a2469c83ca4a2dcc3)
(br 97
(br 145
(br 106
(k 4 8 0x4ed2d51cbf1521474a51303597e53933)
(br 86
(k 6 11 0x9d1455ac29c45a2a2d69094b17a14b14259c908f628a45a22296484a38a714aaf89c8888f644c64a5224247ca793d11d14526a90a8644d3b1331512663d93922a514bb8a2a8e02892911c8722d25)
(k 8 19 0x1ec94a965094318a0f68f8998a70530b6252a887b17e0f69ca9605b29ca99470e6a194608744c159292c64cd7b14306703521c7390a48493851c4388fa525dc73a4a4854b14b5ec28c3248f8a34a4438f60e752cbd8a594649c94a72358144a1a8e21c28c738b094533652d47214939160e716151c8b13d1ec2a692851ad6a191e0590fa1d43986d07e16c418518f61ac9390e2ce2b9564ec21c50cc299b162478548f611c08762cbd8f60572ac2b0961563599b07b15227450d212c614ca2a76156458b08b0943484b39452aa4949e91e52d4714732a1e45488539c10e3d8bda8e252478bd0b633859d4b02c6458bd11d470ab21d8b2d6518218b591e19c0d8bd0c5a8a4749d8f617119c5e85310e16ca314b12ca71a72ee54c514a9a8e1569e828c8152c58d6747d11)))
(br 138
(k 8 18 0xa9aea2fc28d4b2422ac11f44c44ca10e6a5820421d2944d6b11f2acaa854c44ca59422329384b21452d1f2aa226458266b5b162fc4a54b23e518ab51d2512503ea66b59571564848f14724a29c938b184a95a9b87309cad64d5450a313951c9393724a54c5ad352744d45693752c21c3f82985e05c359572ac5a421ca31c20f22c549093a82514398938ab28d2108b2b42668e8e14e48f50c0a511e2869b9164a4a9b160a391ea191316328a9982b9334dc23c7093754c55d295ac3984cc898e1242a29371494a54b2dc50c3065581e4bca824a56b0a19195ac5b099ad6282b28f6899aa0b114b306296188aeb0244858b5214649d79055912524bf08916b524a08b081e56b524c4956385210b114b5246914728a0a09569095d28a60c70ad61255ad495a54314729252caa8e72ee4b5390730e12743854b05aca0a8a474a7a6e20c295472ae39cab1aa5c4a902acbf23ea1aa64a511)
(br 159
(k 8 21 0x8f69d6b1290fe47c9a94121c4dc8895a2c62b95f010e64a525b89d14e2aca285652d252584a5896aba524a28a4a3a25a9084e8c1a8a5a42ad392428fa220a75644448c9695d44b5833553b0bc95723e9d855d1926e51d391aa28c9eaa64940c1ad6a2a4a24aa88928a48ab2225b4a598b2c22dd6b4e44f55911d2a214b565834845144851d4dc2152d13928a3069292d292484a5a3e2fa584a994b39c51455abe1391812c254c9b912b589c95652c70a6aa1854894892ac24599b2ba1255156b17b08728e459aa1512d2574b5ab2116cf8c0aea5fca98564d52dd3b4cc28a928ab16e15251ca295d3542049a95352d13)
(br 82
(k 8 20 0x54c50a8e4b52523a4f41ac2740f623c53c834849e8d613a5884192a8885095a1066aa7628c13a418509aa898948898a58d64888893a3284848513a28e4a49ba4a1274a4d50d544cbf0a90d6354b48962667388893724e23c0b2a39aa55849c9281a4444890854eca12fa112a0828952908929415458514964c2ac23c28cab1472969b95f484a8892a4e0ae2851f0b117e28c4e858a4aa29335a4584a99114f458417e0b455961614a913b28e4942a42fc85145585115a48fa5a24217e5495d0a92c48f85947543)
(br 187
(k 6 19 0x12902fc7094129ec18a8a8e968508358852fc54a5247c4b51916e2c44dc88a421929e8ad4ec16e9da9613d10e1129691f13b485692323d925)
(br 68
(k 8 12 0x9ca76514b722649c998559472a615662cb594b26e9a821c9395627249d411c24dd21028521584be896a6e54d3b50c28c4e53b4a41444dd7b2d623e55842a5216e1cc9b8bd156a58a1a6a28250c5cd2912713939c94956518949392d699a4a30618326ea28a59394844855d15d14b5149ba4e1563062a8bd1c296a8626e9486283d88f5142542529088f6141a5451452c4854ec23e16252d452424947b04e9211451e47b1cc10a9da5213b15cb72a511)
(k 8 18 0xb0ab22b2458ae92d1161e42ba9485924e1e55915151430249cbf152888514bf15a23c48a8225225a5f8a915d5649518115d4a4555272ea9a85f92d28a24454a3a2b22b217e9393a10e54a329d8ae84dd5d2fc4d4aeab2232584a92a624ea18565335156b12918310a252b58f61592d2998aead649c8b59c574574bd8ab9161525753b4a4152b5899a52928c19592ae514a09274b45b496a32898438731831522ae2da762524b57b13709497e4653b2b244c44cac8730d6548ae91906b44c5951c0ea4a8ac922218252ae9512741aca954cab)))))))
(br 137
(br 85
(br 106
(k 7 13 0xaeac29492529617228e9a8a925213551d8f0a7a52b09654544d413e1d4369520f23e89107d2e541514147494a956428e49494a2a2a6ba93b46417e8a9292ba3249d13b0d60c51ac48a8229e4a47f24a0d68c8ad96e39d2d)
(br 91
(k 8 18 0x47447d210448a11211454749488e9291d4a962447c9f941252b08920d42a44fd5d0a95a45d1211e411256c9f8971ec05e2485d15c9106b0296488fa948ba35ca291f08f8ba9f8354542ca5855b0590a0a7e9d89dab6cb8c5a3e968284731224b4245690891741125044a8da242112969932956102c696ac20755851d1242545d2a45253f08b05caeaa095b063584a58438cfaf210ea396347c9f95105d4851550c4749095308905d4b43d9455a42323694a15d1ec5289724420d3f14527e2545282b8332424ec948614892542e93f584a946c54c23e9491914715c9daae22aa192102ba424d565161094aae8a8ab92e4d44553f11547d1d2641324a51505d1190e69f952136255851150d6a78a89155946045053f05e282a18c522450454d3f18a4b83188a85e47c4b5650e64fc2851912e5284d4a10c19521124b94b3562829089489b4546b02442c87911464a821745ad211415949a92947c514c55a525)
(k 7 18 0x48c0b463c4e8eea396734e21cbe8d74544894511f10e39cba9510fe9684eab2312124a297d1ce5d42c4994842c4b482c5450a5a86a893a24427ea592730a1ec548974842652d0a30a12fc5ea2a9288a84e96235c62c6b8911464b45fa4ab081ecb38adb064b93f19727eaf93b0ba0771ec4ec65d5f4fc2656955c484a315b39d1b)))
(k 8 21 0x27d1f48ca383da3656c7389082b64294b12aba9454a410a47c7b26a39c418a103325c3243d95d0da29e5084b48506348454c8925c488ae2664ec7346c1222543992e9281e5792e4b70a093326a0fa9496e26491a2a0968ada424549f8f24a4b084b51b0448ce2644a5154849f9422664196e28246ce710e48c30a15f2c54b17e4b52314b0e626cb70a10d67382c4a2b0a4a46284296e2fd6b15327e2f44298514a8d82251f1291ac6293e92946056c9e9352664ec7b15712947c972dc5148aa8e11527a49c2faae4f96726c4193f14a48c24647cc9094a3e5b8d718a928872b42961ec651452a64f8ad95351c242448b3862c3d8f2285470652dd1508716e52ad608756ca385c85c97aa0814e43ad635c939ab28e13a22ca38c617a2c48e8a117eada922b690831a9603b8991e4628c62e46b0ada4e4fa460a0aa65b8a746c0f6a291b15b544909cea18d5))
(br 141
(br 85
(br 143
(k 5 14 0xe6a985b88894b27a4d4b392954c9c9435144d5632d60e6708bb84baa60732dd4327e4e53b)
(br 173
(k 8 20 0xac8e716e0b21cc39c47577564a58f2484b182e84b1322043d88b11e27c9089113a5183d8d514658804b8f23241e4b76044ea3a12e73a7224450c505531ce2be8893d4b4222a9a2e4640a6bb8a994616e4d8c932652c4ea5216e22ea1a4208f2dd6309092d23a2747714f23a57c9722231e53c88a2e59d231ac1ec0751ed3d2449689d07b52c2dd2109d2c44a8319232424c8184b71620f65e87393a4fca3096a466a83d8d512a58c224732a42f11d0b107b14d532c628250c29e9eaa65b8a2a461432a61744a8a609514c9b9574744746323c57)
(k 8 25 0x1aa588909463f83f8f60e660c4d8830a644839ca32942245193f14acb83992e48c4fc2248b95f27e29411813924abb91914ca792e50c9f8a502995928a3c8a95a424a4645327a2ee465392864fc52aa22322c49d54c08a9e92114b29e4449084627653d1748c16e484a92462c48302460c98f0b6444791ce9c89d1225185282992e1dc244d51062425b83b89d11e17ca3185ab0e61415a44ed7710628c8bac60892a652c2c49ea4611248c8304e83f1221e946d595d03b91208f45cbfa462dc6112325c152d594a1ccb18b1b7ee984b58f13a27caf9210544a94749689da42bb89face276b689dac61112769eab227a4b4b7052b1e4fcaf9232cea1855ca94942dce10970a60974f4918f650c2425ba4a11e50c7701796e274a351473b062d213a2446311e4fc738a992d31e0fc8b8e728c39ca51fc6b)))
(br 81
(k 8 22 0x11704288b9232e43191f27c3488113214e288448671aa2f86d18a0a25e8f24fc528264b109c8f28b8d514a0792e49f17a1dc7b0bd2ce2468b8a70964181331a49494a418359124e4178294a784892d4cc60ce120d691214fcad91f090a7e13f4743d9112c64855b12116212a3155b11d1743d93f0e6448b188947c792dc252286252a791d4844852d1224cc135484851191b44883593f52d8113522225a8e91914f4a46108924232e112708f64fd5d0512528f96e0d518c1f9171329194216e4e45c8588b92642c5170a52f4e7)
(k 8 21 0x1ce16239c4cca08a096229c5e8c69184a96e27c2c45f03596e368a98908118f229e29c739929181ac370760462f427a2c4233252313305c971ec09889099a2e57c2b85c8892dcbb93b1ce0b11e4a08bd2669184dc8ba6648cc905889d4cc568850ae13a3187510239c0f6919171332dc569922728f8bd25c3326c65c2dd330c60b14cd172764fc919831ce29c8304492d26641a862a613e27627c13b2153d22423cb3a466486497a4d848c9b484418318e70d63149514c13ea988b88f86b0da174b713e39c1ce6489696e1b44c83c912ac83d83596e39c4fa9616e25d21064a2e39d2317a4d84d90618a4a8e611110a7383996e60c0974dcb389526c7393d4cc12e5ba762464f8830f650c8b)))
(br 153
(k 6 18 0xad818a8e9290874946b84e4bd39c49cbf0871ce5ca462b65ad5f09493962ccda8e45ca302fcb3a465189726e39c9d9175840bd48c629464ecad1aa2525b943)
(br 145
(br 81
(br 173
(k 8 21 0x4781dca3a8a0ca249212c64f45151d14320449c8e91710e1ec9d2c42c4c517708711f27d112c62549691d2e414c25a05e58a725ac4e51f1dc51d432c614122a3b8c54743143144b05e24487093a86222a2810e8aa8a4b5392e4296a28992a25dcb19212524f5172ac16c35867462a8e45cab53c13a4b51127212150c2e51761c6c577584127454a89625041566b4b10c54748a96d2829082d2a29552ee58ca79411451328a8a4a3a58a224b49494209d09d295110992c2a19771432225040b9b72ce5dcab07b1568b8939392d6444bd2fc5149e91d25a1729c9ce17a568d5)
(k 8 19 0x479628b8229632e48e82e2ee2e45f8558911724a5171dc238a58ce132738889ae22e39c5a4431724a434e39c928d513e35b86086478730a1a9624e27c6b888a96358e71aa1ce10d2514510e39c8b62c3543558b66c21c5c850c2708921c50cb927a938889ae1151dc6b8d655b0626c4f49c89394324a60cb38a29152c45c9db036c58938968629060f2a190e18c5f85f05f0c520c7708a9623146b53c19c5e93614928ac589b22c49c5fb3609d4449c9152a24845c9292cea581623b9563142acbf1168ea8e17e01790aa288f2c426c18cb1204264330c506d2fc4b07911e4a45c88321c4e4e7012c471cea585f86a23c4d97a354a717708751421cd58bb9830b150d452ac2eec1ac62729e83eace272a584891113a4b49494235d1f))
(k 8 21 0x27a11f314a90c523a5884a92235c9691514704aa3a04891514cb3a3aa3829a4e051dab474132b65ec5c94b24e35a720d6c181928ea7235d1f1471723993224e514b3825854a82b285249ca2a2e42485e8f20f220ca92c41520649d979089484b160c3224f45b54c3149c862808cb160ca91724b41392c55b4551d14705ad4b2fed590e11221c485472fea782caa194745cb594f2fead80fa2f454a8a58b0e05551d3b0b128e2fd1d19f2424b864d4f172162adace13d4b49d8b12965a452d450a785cace4383596252d1518763c90b0635c7b07708f0a64f423d4521c2a49711d4ec6ba3e0f209202a548548a145c514792c49d05893b1ae27c630bf2ce2a44b9274744ec6ba3e2e41b473265110730fa20c2fc9514523a5894b05f93a31e5494744413aa293b4a4d5))
(k 7 18 0x15b13f28c27d7309b9572ce26c8f94b12a27d5324221c1eca34445685a41464dc7b56cb193944428ca545c2ac948a510a2720a94448914c254a593925cb703d8a50c1a7627496953272358a797a8887f20c51448496ad24d48e8585390b74ec8b8ac91d0430e64e5214dc4852705ba7696ab624e4e44e48e8a525a5b8d64fd43))))))))))))))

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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H3_R1.H1 := by
  intro c p hlo hhi w0 hr hb hs h3 h16
  have h1 : 105 ≤ p := hlo
  have h2 : p ≤ 105 := hhi
  have hc : p = 104 + 1 := by omega
  subst hc
  exact one_case (by decide) closed104 (fact_or (redAt hr) (redAt w0)) (blueAt hb) hs h3 h16

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H3_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H3_R1.H1 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H3_R1_H1.result
