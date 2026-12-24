import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R2.H4.R1.H4.R1.H2.R1.H3.R1.H4.R1.H1`: the innermost unequal reflection pair
is p = 107, the pairs inside p are folded, and 6 more cell(s) are fixed.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
The reflection step (`foldM`) reverses every lane.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1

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
theorem closed106 : ClosedState 107 238 ((Nat.lor (Nat.shiftLeft 1 106) (Nat.shiftLeft 1 102)), (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 131) (Nat.shiftLeft 1 116)) (Nat.shiftLeft 1 118)) (Nat.shiftLeft 1 114)) (Nat.shiftLeft 1 108)) (Nat.shiftLeft 1 134))) :=
(br 113
(k 1 0 0x0)
(br 117
(br 107
(br 103
(k 6 12 0x24a4f88909f5244853108b0e250453888831a925a85091a13e4d8919624845da5615152495895aaa1420b23885d8b70ee4492313e98851c91aa229c5d8b511a10a5ba6e24e5242853949517)
(k 8 17 0x4dc204205470a089b4dc5ba921425251345c142898ab1062cca495112326ca1a7e24e9085985447f4dc3198e0aa95863d372460b71643f846892a4e226494b705224e9093e2421c8898d224a22c27c4492b524292888da1a51702c9121622dd4922213e5240e53115650814232a724ad252cc2be60889a4e2b4990a108d2641fcad0a11324c456a720b2a48378d263a8e53831c58853a464ac14e8992b24a2752751c930a895a16a4d8af96656c4482055f1115e44bd4915f624478a489b11a27e2649c86949453891a6ea8826d4924a5a44c8598772256d0892621325686f51c51c37844a5a2a29d937113444b745c2cd0f056ab621e92a4209b09b45d5b18e9597628611126c9184da36624a89250fe2dc988b6a2649c9f05ba4a1628d850a9244c126a491249c2562c9494c4b31232922a2524589424c48992731c29c48ca192728446cb748529))
(br 101
(br 135
(br 94
(k 7 18 0x2aa47c498aa94e2c44a4a104ea4214e4c9132821e48893923a4a43b937094aaa4a8a7a3ea385387d23e2856d14f2422d46192f14225c11a95a7247425c9a9414a49b84e43f8fa29c5885a83794e474a193b2843487147c5b82445093e4848e94316e8984ac7d1863ca7a050a569489589347c1f450a7a23e9c82653f23e4a49e89d2ed31)
(br 144
(k 6 13 0x58925187272272a78c32825e53d0b126427c272899250ad265472b22cca714716ead85d8a74642cc4fa3e27a4d4938b70b744d29)
(br 89
(k 7 15 0x13e2524f4495192625b94309495b5e4c39110fa2d4a3abe29a9584a4b8a324dc29c49a565bcb294730c11a9592759c23ea395f12b22251cc35744f427a4b9470fe49caaa522dc8ea7603589b8fe618930c3494a3a7a2eeb28bb04985d51930c890c314702330c8949458a520970e2ae86f24e61c3f94147c12524c8c89291930d290a25382551907d14e24c63c92947276948bb22429e495294ac4642c96228e4ac49d3b47c4f48127d35)
(k 8 22 0x29c27a0c622a4a51c378bb0fa28e39c4994e9a8991462844f4ad23e14f2ec5189a94e28426a4e8930ca26a264a712a0328f25b86189194e44899494508939462465d9134a4204ad119252264a0927226588a7892a7a171122948b14d55d09a81fcc31311429fa524bc93a4a44d6515f59c1768c86304a4932dd2556c044a525344c98612924c91976928ad1622da8984751357c4952751c24a4f5350a746493a3e09a94e948468a705391a5dd2927e5d89496216214261a321191ce4bcbb56c2348ca3e162938ad4ac9f))))
(br 136
(br 115
(k 6 14 0x4889493e2045689995d4ac51820c9588715a4643c87522caf8a78519130fc12695abe48c29eafa4e27e0c29592706c4a46311924e3a93e588539332524a825645835a4e20c1ac530de5898e03eaf2162a1a561acbb)
(br 99
(k 8 16 0x24e0a151c9394e13d2852b25e0a75252515a13313357c9792653c56a3229e24e5b4ae92f4aca49351194f44645ea2624e2b5472c42565984d8a724a49c4ad19079524a101bca129c594a410e56808a14c792552507102925e4a8ad16a0f258a325d89f8524a113314e4a8ad28e2824fa8a2325257513f5e4252a4ada29216450aca13627ea19792a25b55d0a10389421365392610e8c8570a4a323184395a17a1d45d8b115a2045047927d3d0b513e9a89489f2922d4568a74951f)
(k 8 18 0x2c41272c519126998bb28e24e2cca394f27e48c94a4a12f4cca391d24a8985e91924a4d53d0599714cca18752be0ea57d2b17a286589131194a4a704088714e1454fc28e3e93f2769e89ea420f2465352c42052506714e4a93e0a723a2c879053a7a9584fa32568b514913f2524e53d0a10de03faf2255471471e443843945284939611f45393e5e826a92821c498f22742845e89513a3384383ca7a4d4b114b4a47d13515a28e92a4e0ce2846f057d3d284939492564d4928d329c1bc9295929240853a324f96609503c8fe2041e43f89528a5e89d1763e9190b31429283e95a4f80de9e86d2ca495492ba2d440a464b82045089524a4f8bb23d1f)))
(k 7 22 0x46c46d2704a44ea42091a525e88125a464b115a738959214cc8e80fe588af96e24ca189097929e50c2f5534a45693939c4a52b24a4c48ea8e0b71232722bea393d484e72569b8a49664fc17a73a5e027d532252905052d39c4c8932564e490894a8e122978a115a13e8c93f2c48e92314e638bb44c44d1f)))
(br 137
(br 115
(k 7 18 0x2f43f89311e095484b71120b71552444c8b12329090f29c484810af85894e908c912a30451919053a422c4b711114e5093e2b42ac14ea4853a8a8c91f11a26c518919114a4858c945c25425427ca712947c274a1484858c9112304569a611e34c34ca386994226c9388d27c318a38da28e3b8810a7254304931921a651cad0a71365ea5625e0fa3f88b11742c1928595a0fe4f84f91228242c9296e25224e568998ad46496856a162dcb10a12f4c7)
(br 99
(k 7 25 0x15a4749c89889eaae3244c539067d3927a554c393355c5d8552622b51908ba7290a7e22e2fe22e2f25b8ca50c554a59612ba54ca2ada13d1bc55aae13723aab8bb29d3f24e96847456879284b59575bc4a44495d16a1395548e93145c14e8ba5a4dd1f42cb311e53c0a742c23e27a459563854711f49c2ac27a508539334650b1835dc8f8aba8e14470a7e0fe4a44996e24e4fc8fa9e25247858858a7247c6492b1252ec96a2e59a2248c4f92f)
(br 135
(k 6 17 0x27a23223429c46c33aa6112ae93e9491f08c8aea525395615d55cafaee1214a5470931254747f0a987f1212564f9254a541095a5247853824ca389555c224498b110a5394f4a44a5412422f4b72cc9192f)
(br 71
(k 6 15 0x1764f4498ab047c498bb27c4e49394e5993f256176099abe8ca8a5744cd4923e1192cd250c48b127c6493925694a2e285111174dc9192f)
(k 8 20 0x47d1701dca745cbb24e24c5585b93d08897a51c49a3e49d4927e22e25a4488ba1648448529023a52a2e262a3a1652495abe22eb7894a9e14742caf919046452a1651ca7a2eab9432369f81768c93945c8e8afa7a54c121292272c28708ee55a3e4acb091d14922e92a8e15d4f50b4444b422e378a517a51d0b4dc2c447c2ac6714a4a4a0a7224a4e51125693842c20c33ad68f8525272de1569faae46c959261112b41174949ca22a393d1271311311644f5272329c84fd172b50b13f0a989893d4fc5e8bba328593325253d3910b51ca095f4dc17a1452ae8b9791564c49e89317a9fa1657c88a3a13345c4454f0ad57cc92dc5244f44855f2ee0ceb589cada1561675155f24ea491d47ca98b703f8a72aca9a4a0929392663fa9224a5d89493a2c424a4e51f11f2665895a4b51714f045d895149292b4a44b5330bb16e9f91d27a8c93e5992f)))))
(br 89
(k 7 19 0x28aa493519c292a390688a3e2ec5252b29a5382be8f9394d495a3a54c6194127611a07e538a3044b0a4643b8b584b30623e3392e37855ca8912318c301f9194fc29c568592565249c84b9572ec3ca3e43819d1f10e2f81bc338a351c19d1f15a3f84dc544a72ec2ed2b0b22b48f0a709708d12e378a52ec56ab60974b44b429d35464b107712d2245894f15a23cb745c089292165472724acad94e25c4791926647d2709d22e24d1b)
(br 86
(k 7 20 0x4b4b107391d25abc969216264545392ec99a2e2164b49c91d254a484f87944415345c9b2226389f8a725e43c4785d92e1a64f85d98e9593d11711709faa250426c8b9926388b89f5140b2494c75745382ca564744ad3927a88895a1e22e8594947c1250e72be30c63a669591f15b5148e92d4442ec514515332e24949c92d44487a2e13345d0b27a8c921)
(br 83
(br 99
(k 1 0 0x0)
(br 140
(k 7 19 0x29219e4cd3f2727392713f2da8f858a8a4b51127a5348e9290af93f11f33c8d9532464ac2c53309556ce71164a49b93d4d41dc13e958a897626a3b9252724b5110b230c5b88e91116e28c558b116a30ca89330c127ccf16f22219c1949f22c56c58a1e162948888da8b84ccbb0448438cf3043051f25445a6a5545893910685921)
(k 8 22 0x4f891a6216e908448e113d2725e8cf0cf27c4ca6a0e713e9a873a8211a91a3e1392551d43c2f48791d2422ca12a1f5394c4524a889a8d225487826cb722c1dd1f0da27d2509ca3a4956908f9491dc3689f12a5e4490518ee10e6187125a2844d90f1761b44f8ab1622f49913105b86f14a3b96528a5fcb5a9223e2ec61a4a2628e8186678bb1dc5891f4d433c3d89296e4a839c9543c3689f22499a2e4a412a0524e122ccf0e74e4ac86d1a42ca5643c938348950bb1dca38495492a24cca3ad212a9c86d45c12a24851cb71a458a421624ac368bb0ee9482b25d92a8f81f48f85b9769489e9822725093e0594f4bd44445c6246784a8c11168b93d22445d291324e45889c89aa5226448c9a8751064a5312f50b)))
(br 74
(k 8 23 0x4d8a7a6a45c26d0b14343c45d3708e90a24c23649c9b22e8893f26e1168588f21e5b8991a61162dc8b885936474879252565185b8a313245d21051a2211a26d2b27c42c26d1731c5280f231c649368893111e2ec8790b2ac4ac878a3252274529420648530f22564f9594444c89a95621e5191b182738a11a642c42c8b98e2951f09583584449b0d62747909d304448992ec1325d94634c63826c8ba2223cab39c2ac50860946878a504da2227ca892927a42c8793711e5ba321322ba858949374d447d212561324d894a364b48e894a2e5849c955292444bd)
(k 8 25 0x1574ac1f51f2ec5b8ab12b192459ce2564cc8f8a51822ec8111f31c22d194449888923a42c13248c8f89f2424aca4a624a48e9112f42d40699162c42c51924a2d496a56484518a533c558c316d02f91f5b4c89625fc389251862943f8932922d4c717a8880991330e5312d69c9472f50b2842c44b8c31762dc4aca393929225667827cbb0b110228c6392515b2ec608bd16e4cc5908213e50936888545252322c4949332b64c42d4619423287388f91117a67933163176ad8d315613e5085f18e3e8968bd1429b84e85b93617a5d8e20b712227c5e99e1575bc8895125247cad8732ec559730e728c698619423b8559251421cc5d8989111424652314630c2c53323c12d2ec5893630c1769686d16e2148e89114230ccf0ee4480de4daaa4dc5d84d8ee18e648408771824494f42d17023e2c49f33cae88129e50c478a339c9081bc5751f2567397a30d0f))))))))
(br 115
(br 133
(br 139
(br 132
(br 154
(k 6 16 0x32c731561649985793314e5d86714b2664c4ad0cb15a0bf20498aaa14e648b1131684998539822665d94617632434259c8d93b266a695717e538a78bf5cc4d82e88956c2fd4306d52d630b58ab2863243d8c15c513)
(k 8 18 0x14d26e19e25c4fc813425e43094635cb185188147c2053311f3042e21ec7518229a2c46795a8989682b41bccb14e35ca90a73042245d5f456c555330a353c5953f63c2ba5d8ad50c2a44d8a3196072538775344fc304a98952ec369730bf58c32c5f98e18728cb195355431d4316f0bb2fd331ae14f32c9f93316950c438af43d6b067171053aea26d8928c46d7f2d650c8f85687331c544bf09511a2645897664a62152114988b48549624b4c92ca684162b88c90a91b43249517aa88588ba0cf27e4c46f3424b4b28c2535290534c12a2258be971312304a68994c45884cd37050d755c4a6a6227e8f8534ad21e2ec5ad374b42e435c555312a460afa3784b85d55128698898a5a27eb68c132519))
(br 140
(k 7 14 0xa18af266304ab1311626585389614e1ecba9811423045d1920548a15ac9d8989922c69aa9e4cc4d42993359c658658d650ca30af1721766083989999616b5c4bb0895f4608518cb43c6f15113f226b88c109b2a422458858ae2184a33243245d0c11464ccab8899332c647cb14d52d)
(k 8 17 0x31246c489352c44d426caf18231ca90b10b12a53f09698219654a660d71965893349c1b44486b04494e658af0f62ec55a1e0bd2c49389525a1560ea35cb12a5690ab0d715a146659622c88d84b4c15ac3b86d13349c878951024c85f8a70a705784894e8d86726c6313723e26c2e84a88b08e5382ea5a0fe47c8929e5184da8614e50c7313717e4ad330a792a08954ca18a1a361cc9b2660732549994e5d83468d94650c95a6a037946146d09732664ec5894e8799225a50c28c8d8cb2c450d5108d4c45093324e22655c44c5fac65cc2c4b18a315515a54a5a3025453324a50c2fc5d8af16230e9fa364ad3519911b2664ac44d274d45d08f92e5fc15eada361b42252704f49b46c8f95124e9f84482fc2a4578bf56c3108e2251b11b2eca18731454cd3132529)))
(br 99
(br 132
(k 8 19 0x8101445f0e698857d5b3221cd1f1d450c9d22224c28eb28e24d83f8518ea2b49509722212e0711fc3510228c4a859c3d93f1dc4d8950de49a622ce4e824c98a1e2b42309b2222dc518b2658a193906586a1655509c8a6aa23a9294c48fa6e0a307543c770a38a38ea988254712ec1d44c44a9762dc5105128e2c819496a3e2f49a92516e409363061021eca186f0f21c47711656843c409521d44a8274872b4518bd143135544bb09b26613643c4dc6f2a4498a309304f49c5192e989964485b8a911f19e40961222898548bb15604f27e33c8f912274a3116176498972c45f85182f87b05915b17f2b6989371d48f83f8ae24ca905f2349b0bb15e5f828c951b45884fc2986326c368952660da5195a07b2aeaf85714647c2792e44cc9)
(k 8 16 0x12b14244c2369889509b2ec17e49c3193b4c48991624e889921791165653125a324b11524a48c88785888c9122043784492216246c93a522329c8518fa658bf065a362362c42a495142989270bf1ac1bc9702ec5343c508af116958cf4442fc9b896a7e25c4499225a33d134cc4c45791b2a249c9c89388f9131312b45f8c62be28893b2a24e99846d394ec8890f3241928f8cb29a2844c4bf4a41128784a44493956c9d9333251909d1221e426c5f81ec5195a2fd5f08b4ecc94b525))
(br 94
(br 132
(br 169
(k 7 21 0x558a7029c5ba3e2ac4c48b58cad9131121564a9372864183383f95720c519362c227ea3b1a0ea26e41830a52b8826628a622f2464c110250c3c8bc9729c8a89310b487f3169887d22659d6332c47c4d49c8289122d2988a3932539430ee0a20a24c9360c78994c48932c3c80d42bc7d26c8f88b26628c26c892c4bb0c111918f4d49c94e2e50f13724a33e5ad310ba4a4d7)
(k 8 18 0xba1ae609690a3962289611321ae40a4a0893223052546c2c51f147272a8892a4616b10f5a5654c414e449692a25c429c658ea2057d0878ca51c9ca9a1522c47914f0894dc26c1fd3151c62d0f1691766585917e2e634c3b8d617e495790bb52c51d1328612e2ec678518989765441e94f29c4d8bf59c545394d41445384d49194e1465b845a9e59ca1ac61021029c9722544e4bf13916226a989962461522c4469462043049517287848c9b2b6a3814e6086911a3f8a191214e998a18892728785892732c2c4a30f204148c992ed3f))
(k 8 18 0x5ad2b23629ca10a1053a72928348791129aa1e081264950bb35c46c27a50955684c099127e5c847cc12ba13947cb395b286264558cb43c6995217244d6112526a1331ae6096b0b94951b5442a461cb58879124cc50a362464c96216e284548409232642c5990a123e0fe89a722e52706592b2e424a9a9312664fd1b13509aa664e4b949c1369a88f92546cb116e94828553020d3529c578bf46c4d561145266588929335442a4509312be2657104cc832fe264b89390ce2ec4e48f899266b58998f28d97929e9f89f8bb09947c29d331aeb38659292a651c5f54f15e958a7841a4a26623ea9846da359c47d730b156c1422c483155272ada7e1621563da565389a99614e3042ec890ea2a4658389722989943d19))
(br 149
(br 84
(k 8 19 0x58a622dc659331ae1311964d533098a32aa85934c3251f04c87518219658a622e40c12bc589161842c425ccb2651909982726096b5dc5b8c90e62c53f12327257a624d4a71ae13213269a3e9689885093f15e1ec6594f0cb4c53328647d1109a84391f26a88850a3211a18c5ac874c4ab94e07523e0da4384b42d1822983a8f62625b863162538d724c24c4189715a4e4a185917214e8c9961ae5583253128635c558539a632c2a668c47cd324caaa324ca1e1424c529)
(k 8 19 0xc472443c4b87b4b4c129c6589b15a19c264af1560a716e2bc55aea2642dd4d34c324a108794530a309691753242f624c2645eca753492857a8a8782e5ad13a08534ca724a96850d692ae4b4a29334d4c106d12d3245c8615c42ac4c46093f34c4b94223e2ae99aa28c8608649329383c8a10a99354649398221e6486491919626c408911429f8b92a288898a5211933c5d8ad19219e2c42645f4c92721b54c5594fc2bd510a71772bcaa8558b22b4a889b13f324cc89996219e9aa3235d2d1592ca5354f0a14a419e284359133045d8ad4444c44445789b4e41dcc90d34fc2ec4d99e14226cb149c8b))
(br 84
(br 159
(br 101
(k 7 15 0x379462dc3984644642329c46d331330a2969270a304196e8793342442499179266425294c41fcb109ba122369a93d24e4b4949391224442dc15a848f62444b4a70672c46988d4c41fc5681fc7b25d330d450c37838843d1b0a32b48889690225d434245543092753cb90750890b707a56c830e28489126627453c8495a2c44d83d88326459)
(br 83
(k 8 17 0x2125c49da6a4cca794527a2320c14d4aa96743c5c89115126a57cc927a2361cca7a222324e5230d34a4a11394b4464968ad896937464948d312255456d1b28c4e56915b514325331092724a54f09d90656c5e4ad9a614f445a30891714e52d0d346c1468db1687867d09161222878b28325a12443b93b46c24c08ca313c43c0d51b0e65881496130433e8d96e2b21cd2d59d3105319334e52cbf87343c5b8988c6a9a4f4184988b1424ba8849190ad4d53907510e88898a525182984487e2dc0ea6095521e324918ad28c162519312524ba5a0312ca5fc1b4444ad2629c856912304a3027aa6498ba89b0ae39a360c15849895d06093127aa29752ba8d89b8c14e4264a6a5a1394655115d44461d2934d1f)
(k 7 17 0xd788c91b13117f15510d8d4249b1374cc4254f1420ab936418a122caf0a659c3b91f025406c572aa50c3d9068488b28c0f608da12a184c8b21329886f26c5953310953c5095e22c3b91f17c2245c81dc990be8f8a10a322cd3)))
(k 8 18 0x6982798712e12e5753b1822aa4649ca9a8da3e1425794f29c0b26589189da3e26247c47cab8a2a9ea688fa768c8c90a79825c53914f0b398243a2229e0825891132ca70cb50c55a1e26e262539672261fca7916252252aa9190592321bc889964f4558a68ab50c535134cc1a628c9ba9e2bc558284af0ee4c48b19626d270a6855a9e21c4a94b0cb59d0f15e51c6494326e26c10660820d4f07f67c59c6592728652d0f4c434ca1ab62623044595e1294c453a4611829cb126215532c16265ae22ac8c8b943c5342c4bd98d5545693322655d6f13616248c9888794e4449c8fe17129c55491a6e44caf13115720c2e47b1922bc1ecad50c3513119644ca783dab60869183f98212a2349488715a32c8916509))
(k 8 23 0x4fc9105d92d15e539252e22851917253c304968cf25225a4885794246d332ba047cc12365da322b44a4c9102ac8698a5a36a885693314f325270c1018ca357494894a8a64864ad29885391910611911253821c988cf29d6715e4cc14ea2a9e50c266a1906608ab08923e5c8cb43c2841a5711273245c8b8aa214e116b58872328d849d5b2ac43cae96933c26649d452d294a2211a14e50c2365390e43c2985f0d616e2bc8303931aa6913304113594a719626c568af0a721c710d210e5648913b54453479051192184b90c90c94c481050cb743c418a316921e0a2c89820d6a88ad0bca5a234b912d21e40840828863134388c106b544c95c41ac28cb4a62948ab07911a15a2e416428828a625b80883d8a25d992184134690e20c66086093121c5588144509))))))
(br 137
(br 103
(br 105
(k 8 22 0xa11320c216924e9a8224504929429aa664b4b080fe9aa664953930429c9104a9824c82726089d4d44da222229493e11918495895912254968912b42824ac23cab4cc9390f1825c830511014c53a72444969829a8ad1721b43baba26a0791829a893a324a9392221dd490a313e408164ad4242848482f620c990ec10247c9c84c9224a56724a4d84789b4ac2649589e18c26c264811dc1324a9425c82a89589108a4a9822742764c89da6615e4a86111e2448493e27652c3688109926ca307315e244508c1222424ab04f86f5ac4d88d1562e44794e90850428d1913223cc10d627428c609192520f21f4484614d423d2b28414c4c86f2425c82e4952bc1472641dc6f057285210fa4d82e459c7526c20c8914643c4f8c1424bd)
(br 85
(k 8 20 0x1228b8990914ac879330e603ea2225251414c3ea920baaa93d0595f4a0a2e2652728e129292589392320f61e4b197224a608b194e9a93e24a10f14caf0e22444e8b88a4ac61172bc608b10ce28c5321e0da24446a4a1822545f89b0dc4e93e2820270a117e6083f8764f82ab5624ac381cac624a49a8e4ec4e9172641428788f29653a4214e254589250b1119484489292828b89904124d2d0878fa2328b8912920fa9c83e92125a94848a2222e1f41f4b121e4b45331c0fe2661fcb90b108f49c999460fe2c46087d2bc2bc990b943c1fcc727d0913503fa6a1c4b907f4242551909294263863a9645c77)
(br 81
(k 7 15 0x2323045086086093e8893902c55b23e5686711a266266448b107b58c9f1328490f06f4a11824ec810d609b284af0aa94926cb114e908424509061322850f0419364647513e13a4888784648329c939825e8b18b122208893516c282448811ac1e96224e5085892220cad11a15a4d8ad8b121226caf31c14243d2110f13521e96911023932909822422bc4f8891324cc96a5221e13e60a322b495)
(k 8 21 0x13e23209e9588c8469194840a1212af8d64aca5a6a5c89d43c4d80f6879825384f95a1211ecbf24c8b8bd04649f0714244a49111744413e8b8aa9025885551713e11e84a420ea1372e49f1b42e4950a111e5693609f1325c86d13a2b4670509215ac51d2b13a2b44f11715a1b44f87b07f1365c8b608491726c4a85e9423f8ad13e5f84d49c982484849430b594311c8f9724bd0f49c21e2121fc9097229c1ec9595b2660b6539822fc932922f48301546b08e1fc468630e25c8a701846b5041ad2514e256ad93306b52c3e8959324a8408a591728229c928a98aaa2e59d6b2565c858c9f2840ea0f66742d85324a4fa424d40bd170fa2429584f84c87d2f427a4a45f45d5549c1025c9292721628ca5a24e24e5c95a16b48459cbd15a4d49c82c8991624fa124d82385c92112b2548884da121f49307d2c45bc8497a284832bc169484569421cc9988321e4b4448bd2122c4c7))))
(br 96
(br 143
(k 7 13 0x9085381e49f2ad351331462f5270558fe8b871023ca70572542ac7f1125189f2a427c4a85395212a5e96e13b2123244c841952538b909da82282848a92544d45493a12313e509092f44eca592d212449a60a750488853a6a2ac93)
(br 153
(k 8 21 0x25629a2f6a092a1fc256324a69261ed350a392a4449aa422844442da499872769a87f0c908da5e4990f04984b1cc4493b1629a89a8f61fca90c38499523a9351229084bd5520ca70a7051caf0fe23c9a94e5483aa5645818c9309ca8251c9a93b484bf0b11522544087b45c21e20ca712a5e80c68c9350fe12a35831aaa50c5192608112a152538a324c3f8892e416c8f0732841d418ca72fc5893b22e4f827245c20c9f2fc8784197a518a92564e849c8b83993e5f86d17a4ac478b905d0fe0f64284248b0b796922c9da321223889a8fe9082e49f57427c4c96d122a488d85ca3243d2b011c8b0fa8c8da2561424fa2e1161fcbd08507b1fc5e94f0e613e8babe5384887524c0a65c89f1625495612a125096325490a94444e55d13d2924a89c83fa8e4eca598f04fa8e4794f0b9265210ab08f07f0d42ad1b1424f8954d4a70a12f4d3)
(k 7 16 0x12134c458a12548889912622e5583ea720d32548f14113220ca393b2be4d427cab09f45cbf2753d1720d31529691110f4d4504bd22e0a920c28d39126152254d30af4ac256ab89626a2144993e2364e50f4840ee8d83b91b2a43588b09aad61169d827c4746c57d4b484236ab9450d622c4794b4ac43c43c5b09f22c3f81684248b11cd304587327c7b0bf52cab15e11b52413e8d83a95e495211694d413c4f87714b1d50f11b2ac9351ca7)))
(br 145
(br 143
(k 5 8 0x2ba1ad0928c9688894145c224849360bd43c56d2d296444d3)
(br 135
(k 5 11 0x9f26429c29e4d4a74f4a91421a61ec369721432c4a348464909)
(k 8 23 0x2fd4b03d94e12b48450c548a1222043484b92924d4649250b14b53d2324e49b090936524c5a1257851c44417a9091122c9a9170ce9392d2c48499615e58c93857992117484a728c11e5489f09f424d302c5470bf2849c85259513951ca91414652109b4249693a0a71a61522c64ac5b9472c4af24e0d365c4c89caf64d42c5272741552c56b2224e453946908c912115d29c4ed4913a84aca1092a459ca712d4f49a92b56c28e5b8a589b1255ec4b5172565782f4baaaa27c649462aa484cb0a5a9e1468b94158c196534a1a2e24c52d4f24aa2826cb6a2e09b5542dd472769092b0a328e4accb55c296484484cb2b64ad4f112242a092534c0a929d211a6495391390991412c52114152427c648ad17e11e0d64f8bf32d171492824985554f4d5271372822f628d21126242b18908a952c17e498b1112938909390a327cbd0951521fc49d2132c2c41fd4d4d4484a38ad2222f4d342529)))
(br 166
(k 8 21 0x9317246448827205ca6a4ad7919132445a528d941244879250e246445ca4a12538464615c443c32449d3313529651c4d51717a26c5ba125886109524429ca11331269c89a8b921245d1f11718e32492919256a08a49354f40966452d051a2e26c4c811653a2e10663a5a26a9992b1272a45e96225a9c8c889a9332c4638c6a4a8d86451b25ad0853d5b302308d098114e50812a46d814d4054a36bc92717aad87f644d312d12a24e5e92b50413e2f4a0962162638a0a2e68430a129491214e14e9c89aa122f48b84485092514e584152488a124d350a72f4a09170a74ac84a5209a949322a38a32c2539414647b)
(k 8 20 0x23253899899854a5a8c9620a0a665fc9297114e9aa120b92446389d4e449c639332729e85044b45931c3693514334c5b42c86d12a84854a5694826a5495a24c5f85f82753313253ca91162222448d9252122545f89d1424f9414a426cbd05c92910251c5095e2dd2b05493a5253d08b1552a44ac9f0a3284424bd11943ca71090509569488894e8b82c42c4848488ce9a93309b1169390f0fe2845193e2042e45393323e4a84a425a22c9111c554b110f4648f94e284a902da365e91702d95a51c9e9331062844588f9362f44a4a9133464146648648a10be1fc37a52424b131c2524cc458a12a48c850a5620484884895a525e84a8949522744d51f1025b84d49509a96e4f91f324d32255b)))))
(br 135
(br 101
(br 153
(k 8 17 0x1a12820308a72822f96250d3f0da0935047b0a925c0fe0ea1645ea322ea93824d3f08945ca91272beae962988224a920410c9683aa3648854a7206f13131c9a88f2a42a5170a928c3f84fcad22e09557c9f2ec1d48b89f176538298a72ac2a455845cbb1564f9720932a4810938478832a43f935102312918be58a2214125e51c5881bd192a451c932469f88c89112a0dea0a2e4ac2f4b92722049914315f23224a4453114d50d3f05e93f2c48c871119504889551565349da6a08946411c5e9232c429a988aa13a31c588e226212c2c5232a42c44789720456d1145d09)
(k 8 22 0x4f97290853d5529c9c85ca8617a4444494324698829d3f12653ca193518e8c824c419750b1a422186727e49cb3a6252c8d89393f17a91891a225885888b850d3113122e1fc9297a849591094fc4fd390991a651c8b94346427e2868c93e5c8565194ac0bd2249f12a2344189131cbb046cb91a62869f9091232c4bb0fe20454a220b11325d84ca7e4982448b8990b1424424bd18e5d88c9524eab622e55c9a88b838a461171691f450c559471264c97d0a41e853c9926a2acbc83f95245c514c4b1131046ca94844489a1212a59f29c3c84c4b127e1892c52325e45d2d0a7058923484a90a94d43c8c75844b55924a12e2fa585230bb17cb904ac3396726a45c45d2d4c45c96234c3c89d50428c5488114e15f2862f9624c5110a9147222538b94e53d))
(br 105
(br 149
(k 8 18 0x1f49f3249192a13e608b927244431a21941131232428218852229e8c6aca1693253529c2229e91927425521027cc12ecbd10213529c5753111254810e5489509f4e41ac1ad35504c12b610a9f84f94153423c4f84f93f15653a2215608890a5394d27c24ca94c4304889022f5330870892324987513a2bc13327a60b3e119305732ba1062863ba624f8594af4841dc3e8a744455860976204464254991225688c9212e427c14c3c9422e48c8af2f4cf04195b27c3886b13a0a91324f8359925fcad1762dc13a4f91e484036a829893d25a2829a89da72608c2942145232a694109f4e4c90a92728889d911484a70444ad27c81121232504b90b393e5e85c959122172969351412845484b45395f2baa093b3244c43245ca821921269a875175504c14642ca988c948c505212551f)
(br 143
(k 8 20 0x11946ca08b919904a820d8d29cc12ea284305314642ca98a725053b0a9029ca91728d8ea88809f29cc11332a40f54f4644882ec9da624cc9295f3244c46798b2f657c31a8c95d4ec2a4ab564244276539822b5390a19824fc989235044ec5597214e46c5c86b2ee4c49f8bb445350a913b27c8105ca36494a08990fe04a961272504a713e1fc508b94ec1d4933043045f0991ac284ab06093f4ed310a095629c4f99e09d10929c9c891304468690911c44185393209933cb92ed211430c12dc3044b04b28c0ec2864193e5084948493e28c90a3609127cbb1561762f8518ab2e41462ac7f23cbd)
(k 8 16 0xab13327418267814467a8e08f46419e8c982505330834f4950b90de18284952a1a6a0af13b2ec4649d15212533ca150cb396548427d5b11b046ca790e1bcc127653455a661929e8cf13d0c12ac0be8dab613d4d49986084a99251c4c93b56cbb13522228484aba08da6a9994111b48cad953156b393e11926a9d93d2d659c2582329a9232b662c4fd3d1354c56746ca915518214753c9faa658c53d692764c42ce9e84a9769189199e9094e067921262224c10c114223d191762a484a862e4bd)))
(br 93
(br 107
(k 4 7 0xa0921272424425172220c12f52b)
(br 83
(k 8 20 0x13b2561210e41532621991b0a6264a3a322663f84c9461465b89aa4660869135244182959192363463048d93111f4ec9188d931246958bca5a9a9920c128e4c5351332244c82fa3e56c4c5174249513b045c3301ac330724a9175ac31a664851916b017c631ec2994f4cc9d9314d4ab82987b1334c4730959474642321ea3e5d414d5b46c4cc4485323429e9aa460950c6608892122421b44ad7548c8d831b161223996e4f89d95b2661534ec4c5332642dd230d20de3892b0929174cc51c4e53347c2624e51923e4955b09ea6a8d899a5627628ca58952dc4841f5090fe27647c4e91b4655314f11f4d523304bd)
(k 8 19 0x28e0fa4d4908a785b8239060d69a84199e95a322864444983093e3c9171231064c98214646c7715a1235ac268ad4240955a425427c6b1063ca224882121f420c8750c488a331cb11530ad88d2824f8318b74f427d191ac3a99209f09886b27cc109f2649515b1822646789346458939061098a124ac424274c109c498b71224a8b120c89017cb38772f226a2353d27d2b09993ea792109988d1ac4d42648d2462464cc7f2b653c8301cd191ad67254b901f44ec4189d25a99898a12106a398228e4ac99098a129189582dc2dd314acc10c12f40ea2dcbd424305215044cc9f9352421d43c9094441fc9109106b2dc3041dd2d0f24fc57d1127c849924a808a8491927256815aa08933022c499a124483b8530be6498e0c24844d446c1cd431ac918489462329f93e1111094ec9f1dc2328d83fa6a41849827d412464c8830ee1c52b2e51f)))
(br 85
(k 8 17 0x5359c8b8889392429e94e14e49856ca71522e4b112113b11926a53a621b4ad9531314440bd4d44d55329cc147c6b8535331524848f8488369529884c89325c11929d1f22e08f0e4269170932e429c754cc25cbd0d660817c4885c92e4f84f98224212e8f88ca625e84b98e2a4b109112e2c417a538831521f4c12740aa418ad122272538a99331228b89909949c2446d0531c446824c5305520c4689131c1322a88311a45c3897208d49521119091444464b913224c9533d2b)
(k 8 21 0x6093f09f90e1312a54d10227c92a6a16e5e821d2531d1f04d45b53d62c8b83d91f67c48d6329c3594359c57a362426794f03d88b860a22505674f4b989193f47c46d4352c1234f49f94e2468fab603694d29c54c0ee5396e4e4c10122228bd1b4a70b73053f13e14e4e8849350fa4484a98e2651f0a70bd26a8fa4633cada7615b1312f44a94e4fc212a5a6a2bc9384f44682f53546442488823a324c444498a2e2228f807a765494e8d89d98e106a189d93153d33059d3522e5389995e27c47d6b23c2c4d7)))))
(br 132
(br 141
(br 93
(k 8 20 0xf61823b8554cfa2e4a53f09509713f194cb2f224eb284ba520c126e4ed1726a4a4bf27c30427cb12f41825ea3e2a228e0a2a88590bf1ac9b8cb23e4f89aa22292588a4a620a317e468175674d41ed4307132c6ba2e1492624d4a711f286a88449961e4588d72f53308d26a2dc348d705f93e08d2548c9722dc2546322e276458690851dc5ea7e12a3882f49b17235cb106913314e2f4a1a3225451c711552e5230654918d32653312e54585058a2e4ec91a6214716722c6b937554af89516e28e9293123e23e12a9b931162ae8555330a74dc5ca6a26a2fc8f8d7594254539a660a4209513a1122f9964dc0be4495a26c4cc20c4b8329364445f57c26c2c49b94311a2889d0cb17c2c8448c20c24a8970f64f84489d95a0892c49f1364447904d8ad92a4487105b912989212228f82f8970f6234c907b2fcc7)
(br 143
(k 7 15 0x3685897a1364c42a64d8830b74c427cc129c6ba4227e4484ec948989526440832f4194a90a644aa2444908c926cc70c70889364cca90be25c28e4a4b1936908c124c4446083291930a4fcaa8609ae9085692a1332422b4974c414eb189d2f42b458c5694e2f46d09731c4bc4a84095a126538d7224a309b17a13e08329d47272324998aa9725484f92a2b4d3)
(br 148
(k 7 15 0x1250b91775545119215222445c648a2538a385545549f32c2244294e9a84517a2a4b10cb484554bf1ae44424c254b91321a63086b91248caa94d027c8956ca685ea460ca9f8ad0a93246b9622aa5dd2150c14eaa81624d877106234a915b26628c639124f85392a13e0bf93eab93314413e9aac61521e99613656845ca31a60a345d6712a31cc908d0b1325431172fd31)
(br 153
(k 8 18 0x18224c30427490a6e558b111229a6988b89d95f1a62aa13f2a4c919f27ca388eb389097e12a27c5e8fa22e2f46b0b389c95e518bf4c428caa8b78919462b4b1ace2ce64b161a622e4453f13e4845ea6e0cfa6aad9171114dc56d2f2aca712104997e5593f22e12651889162a18918aa95a18e1172b441b1a2a4b111703795234d55224242aa89a93e4982a48c9625384f8888aa162418224c72b42225549aade55ca693b0be262af92f2a5630c726a0a28ca72658d7)
(k 7 15 0x31c9da6215f2de25c831beb18b92e20714c4c91432b419298a9a15a23214432a620558cb4d48322e1d5551313243504c4cb12e4f94d1310a345cad1923585e8a314d224d71350b74842c426c2a29baaa54834d212a64a84eca90c127ca9a6a35ca70b12460a72c52122c04620ca70b387529c731120ea499532b61126ba7e2862dc6b8bf0f6224ad93a09ba42538d728625ca695611648c2420e64f93948cb1858861316418c129c6997a31d47)))))
(br 145
(br 105
(k 7 15 0x19619228e55c5195232ca709b19624c3a86b2baad813ea49520ea262568c929c94a661825d84641d46349daba9b853a9e50d4705b94e4f850c53a8e4cc5c97613e65a4213529c518af15a0ea5c99e47c26248426ccb0c247c3a8690f217cbb1392e45489a83f856c7f504a7949266184bb11e2668f8811824485788f0b923e9c84493e28c5d94f33cbd)
(br 101
(k 8 16 0x18c0b6cf93e634bd29e28c458c385f9465bd1716d0834d42625495a0a92425888f17e274b0a4e24e3a8888b0ada484204a793b4d45eb1a0fe2769a8710b113e4b49f8b92a44ec4faaa1642a49f8ea24e4d4ad58c262a4a7224227c485370bd53c9f96d2ce12a389761352eab19b735211c2c8bb0bb1521622a49f29e48415a9f8b92a6b0aaa4e498a32998b69310bd10617a998a30998bd27c7f13317f2f5171334fcb10b21414c49513f0b697ab08b126424e5049925a2dc9aa4216209527c9097623c5e963272554b90a99064fc25c9093e2c25682c55526a989392a529)
(br 81
(k 8 18 0x3da4e8b86b1122f42925e91709f1272656511267856ccf12a5385c96217e479211520af11e9b8bb1670954d44d5210b10834d4bd0c916108e9f8832b64e49795224a096549214dc2bc6491a5383046793f1262424088d27c2f48315a4e464845cc108133ca68bd4d40f6498bb2e4bf4cc04588356cb10aa8ad26a4455b27240921081224cf26c23c4dcad9720c945c0ea5893f155484889312a45d94e13522c6793f0a94849b0ccab622cbf0a713158c4f9392f411a5d8ad0a08f6648a09112e41046d0c2224954a44b49884653b2221841d464a2e37ca907510658941131282408ae8988b10a7304bb08d4e4bd0b709d2fc56cbb099976358a927d1f)
(k 8 14 0x9885384ca321065b82fd335ac5acb91624452107b03d97e1ac950ce266b5a2e15b45ca38830bdaba52c9f96f26a90a861064cc5385f93f1174a4988a1a424a8c607f26c53a3e24e0dc4cd3504156c5ac9b16e1720e64da862244449994e11756ca3845c9b4dc5ed4304a936464588c1484998b62621ec5b95b0ce50c7f17f0ce1ac5393f2866c45b89fb1a8f93e0ba83989b96e60ace2329883e8d653890a8614d24a8c86b264144418449310fe4a49907d4849b1411e427e1f40ac7f50c1175fd5b0fa338a1a425880ea419750f22647f47cbd))))
(br 139
(k 8 15 0x988ad97e2225d4358f60de64d671930fc2a2a697547c544a691169c3042f51f26e2242f48894e518d71750c9146998544bf23e5d5630b11753b04c456a3e2e46b1272322e44b4990bca626485193352cbf0a31324d8d75ac2545393f19e4446b87713632414eaf8b5a3260aa61514ec2a23d80a4953046397e0f6948970c1282554ae93f2428f8d750c12e26456cb10974a4a30bb252a989882b45449f2c4890b12746b8a592131e13726a44ad61465c9111325da862aa12a5d8992622522b45d82e9311524d5190aa4484d555132538464388a92244d4568be588d74cccb)
(br 147
(k 8 15 0xb582c4a311f18c9b06489b1725188f8c63b93304d97aa18ad4ec48498851890890ad699982182a1860a7e5f847c1449b12a0d66787b4ec648bf31c6b852c31d4322410c5f131050c63544890a1ab6b183a8952e44c97609f840a86a89121324b94614b152a892609950c5893a2622f4ad8498992969f8a5a6a2da889214a426ab486393556c5054d18d1ae5e853c8913923c2f8d754c15288a6212e90a6665814d4d5311315542f46b28694865a922923a89889f15a678568b957450c2655318252414d22569192305352ec1b51f06092623e50c4b9360cf23e52c9d87b28625d471765c8cb484d3)
(k 8 23 0xbb31a9d85ed3b31aa994b0d325c3684ec9914705b8bdab29d8bd2ecb585753b50c176c9a9617a34c4f91128235caa8d66089d88f14e2863183f8e635c970d317e29ccf484276909521726f818cad31c48463a7e02345327c29cbd08731c3f8d314150cbb4cc56c29c08d255470ba5d8254c127c408242698b927e3f8cf08929c5f8c72f42a46d4ec2ec6488113e2a44793f2224bc4853b4cc8305ac9d8b7484c106a10c0ba2dd3b2f46386391218e678b18b927252c14e9d86b484d328c04a9a65d881484638a924c19e90819e5ea4209f22436897a42a984c8812aa4e464a9629c569a637c2f6ada861322f53f0484b913e24c648a715a6993f2542f42f4d328c548ba85e9411443c8712426393609914e2543b84f97252cbb1621825e8a395231cab)))))
(br 136
(br 141
(br 111
(k 1 0 0x0)
(br 83
(br 84
(k 7 22 0xa10a14a42853d1330872853713d12927a58d6762c2de9e94927e07b67d2926e988d48970e63044a53f47c4fc56c5753f23e45c470ba99228a9e92b27247caea6223e8c9362562569e857c57d5b4cd310ea1332852928e0ea32a4394b1460e2988ad13e2744d8970ee2341d49107728425652d874a4a3ace13610e609312469b8af8608e62be4a441aee2be9989b47cd308d232658d7)
(k 8 17 0x1444fc289766482ecc925c3d8a102354923e4e4911723b816e64919254c1015726d65324398931422b66092a0b73245caea4e4c6a5648c25460a4212b3045889106baa29f88c99227e2c44cc5d992484324af4d40f62853518248cbf0a8a5226264894ada0bf244649368b9160648b74c49124646456817c4592126cb10c21ec508285193042444c491a52658399720525249a8464510e41ecc92461f446847c6313126c468c12fa48c9100a46d1924887b246465291192e4bb0468c95d426c4384fd5f4c55b0989929a86498210a8c88c8c92849192134c9f))
(br 139
(k 7 18 0x2524d8bf1562466584f9821920cb5fca18c92c6ad9370974ac25d511ae304b10b10cb4ac6ba661432e45e427c234bf2441adb9322ad8149172c2951136488bc8da0f2d2a8607b5f47d4fc0cb4a48d4c42fc31c4a93664827d4327a2869485f9929184b84b9365881546497e4acc114935cbb)
(k 8 18 0x9b2c42c4ab0a890e0f232475119304254ab15a2425897635c08b285391222a4a486484593e1163252b06327a2286f24231c5c97617635d5108f9921e4378b9182298458c91842ec48c649310bb3048b23e2e4548ea13e48445845992116378a90ca4983e89712148c1f53118258aba4a41371844dc9f1021f4908548c12745c9a61232e459c5c95231c2a53132c17c24ca315e21cbf1ae1261822e42e44e8be69a3e15231c4e88b2ac09f8e2464cb17248c578be15a4b8a114635c609621222e427c9b8d60d6458438b90954d43790613e20c2f8b947c1cc1ec6095f4d43897e11a1565c92316230521021d434fc23531192638d72ed33))))
(br 111
(k 4 8 0x8f92128e919171364ac25c4ad3112633cab)
(br 147
(br 105
(k 6 10 0x988cf4ac4ac5c8ad4cc9491f07d2a20bb1e49c99611f2b4a125225264823c9099e6093e12319699847a3e26ca9)
(k 8 21 0x14331c568bf1020bf48c4a9820a65c99e51c19e35cab0499563586097e9984b92327e2c61169599e0c74ac6b0971dc6b8c12c427c4a8c747c266122254c11334c4638792fc27e1fc4cc90982464950e21174fc9b18ea1845c4d48b9314cc9f13631c6b091a2e4e4ad23e1dc26c608b8898867a860f215e239824aa920f2568488d247c4c4a8a3208b245394ac4d41f52316e25c5792b09715b4c41d5231754a49b13347cc9045c45ccf27c3792526c5148b3164cc4acc723e58827d33146094a2e4a88ba660bfa462fd1724a4cc9f50c8f97209122cd72ec2b45589891606e4e89f84848b87f4a52312e2ac1f4b71520a2a9e948ab152988a189b8d093307b62d4f4a408b872988b251c3a9511234a44a58b2822461ac795244fcad9231a450ca0a725d88f2445b42ed1727e25202ca92958a91ad50d310a948c6b8be588568919622724e9020a193f2ed172e4cb))
(k 7 16 0x2b465822cad94e2926591f2be21c9a8ab2a447d2f0a111e14e54a5627e14325c1cccf13319e5c9531825d9631ae0608bb29c3ea561764b8304bb50c4fc304d352c4fca599e31c27ca30bb1722a4a584a98299831d2b0c134c549568f85189e84f92b26e50cd31d4588204d31166784f5390cf34c9b0b72721166989b4a450c5b85b9a66583e8b48aea86488690e21291f4b11725d85d8cb0bb50d1748d21))))
(k 8 25 0x11725625625658a4e093a56909564cc699231720a70a114e2dc142448ab1629585ba4624d1f0ee22c4f94918e2a4df1761a61a6a39331125bcad95125248c0c65e9769386fa2e4b51909184f8a91724bc45a6656d1922e2746795127a1a68f8b11562ec609462520be224b132c48446465881264484a118e4d448417c519252425884d92912634ca11252924893d26a9f88ca720b724250c4fc29d214644088c9624ac4f8464bb47cd71421765f93512a524c1129093a525e88112a31c9a91956c16213e9593512a2f463a324e54d15245c918b92628d8c9))))))
(br 111
(br 107
(k 6 15 0x2fa534a8a625b44c55522e44c9b88909f52448428c891924a43ea1217a59822ead9428889d89797a2dcb585053b2cd19)
(br 137
(br 89
(br 103
(k 8 17 0xa9a624bc0892f40d65e8f28c869a1223e37962057a2e4fc98a320f28496523e43ca909c931425490b12924d53d11915e4748488110634d211212542625882c8b123a27d194442464746b0f623c5884848d29c234b5067111474a913b26a8782c49093122a0f235a321ec4084c4bd43c2043f8612421e48c96a0af4848d27c1171341fcb10790af1622548a902474468894e4d313e4d9721625241343a8a4a7a20c950831c42628f93b29244822549474e1)
(br 138
(k 7 16 0xa69710d3276b48a1139504c49792c22e228424c6183c8d336d3b1676045789c97a27ea0a320f2a49211212822322f4508508d65895310291858a6a47416e116379814bc4ec87aa62722048f88c97a9182d53121e9a88c93b5240fe13e58a461628ea425c8e1)
(br 143
(k 7 15 0x4244bc9191728a5255526a444908a10508590f22043aa2229227e918b738448cc096122e4488ba429c820c6f06b2dc4444c44fc894e5232e401d51726c6f16e48c34c9f91223c49a725884bc5b844a465c8a9825579524449c217258a3a09d8bd186aea724d50f)
(br 153
(k 8 18 0x14227608caee6997527e1bca145c5b93721e16a1728c8a5a220469129d92f34c44427d3b25e14a1ecdb284a7053a56474408830ea0a7284408754e4af1371122564dc4a97125e5549d94257c2851916e43c7911917e111285272421429b8890448612d48794e2dc579261421e4a59371122d48795211d24c9f9c20429126989313922e10a0f6519a61a65c9424fc0ea2222c9a610a368bd0db4844989ca1e8c8a90a11191421644d9a6232448730db43c548378a12e43104f84291226cd311726a5844bcb92621b68c893926508aa0892842845c8a510a6989ca7a43c45c9d8931522f51909f2ba4749ba7e1a6408445172be2dd2b1e4b1)
(br 158
(k 8 21 0x5248893f2722242852f15d5042247108943c0d32425549c96e2629783d88891a9189da1e16a2349f2e44a8a513b29a1354c42964ac3f444449391114644e444a464f89f8af13b444db284a71391120fe46a2e1d411604fabe539350fe1f94218c3a9260909725c44851911213e36c308b22769a94225655c4853b22222e4d83f85b27c42845c8936c4c443cb957cd32c44d4af85093b21eae88c8aa3c808d444a748c4fd190a716a3589d942232879171865489f8831234e4e1)
(k 8 18 0x2562251714e1449d93105b07707b45ca10792c51908115e4ec3a8610ce4e4368b11572ba1443a88d1e53709b8504794ac4fd19284b084fccc95d2848957c0e6af8b188927e978670f22048e9060f2272294aa88311a254a28424812ca2829d9129793112f26e5082ee3ba762dd1943c4fc4e41029ca76594b891929a95895a1e5544fc2853914e9b8272a1a2e55c9ba422b6af856d2b0fe2c655cc19190fe65d17504615311310a14ac5391910623c2c48511a8881e495474d3))))))
(br 95
(k 8 21 0x2553556c5b93f08898e4d849a968f847495484254770af23e2dc9197a4ac45897824426e958950ae518990b918d231a626c7087712112a5ba7a27a14b24d2331c28cbd05c8951a65ba665380c33248b16e9e92f2c24c426c30c5ba560c922c95a42242a09494642bc9785197a5c8958bd47470a2a2424443a8448b68b824c8887910a25463a7a4c417a24c2888b4e429cc928413624e458931922f4a1264448e105e92b2250913102b8da15f3248e84697a20c7b29c29c458c949c4c49505388d1225e96e0b72f4892e429a22c5793f484244508611925c90945d0b)
(br 92
(br 105
(k 8 20 0xaf22203daee1b4a342c3395707b0ee136194cf4ec4e49f93129c4ec8a93d0cf204b7050a2a116858cf48c2c44ec1acab89093129c888991421450b24611242d3d22d2b07b025e269022344f4429224d8630da19c5bd1d33c2650b2462240f6858a49020c92048924651808a222428ee464b10d60912c48915e234b70518f62244d86d22d1709088f33c2bc33d310f614291a7a23a4ac390771792dd0b07f10b2dc679191844492a1060e64788b8b72461ec458fe06b4c44ac4d27e48c67a161460fe2aa5ba1633c458c20ee2dc67a2a2240f42590f0e21e4408a10772444488b2c4bd)
(k 8 22 0x4f88584fa2a6488922e0b122a2645088927d191151b427a8c9522224a82461124fd5f3245e8a90a72462f49112a26413f2c435917324af01f94e50893a6226d0b13e4dc48c16129c4c8b748d211361429ba2a22a8c91605127cb521e0f62aa5b848c9fa1623e4494909129c4f99216e9b8112429921ec4fa7a0f62253309e9628c8408488b13245e93145442cb3877089324276489622882dc8313e4ed0f04fd0b22a64885a4643c6f0c908b17a539151171524489f0de23e3f90f2323283f90b00fc8b2162f4a70b11bd2312b19212c4890b0fe43d3b12345ca110b0af45c4f8892d4a3))
(br 77
(k 6 22 0x15727611634c0f60aa4485d45c989421423b9622144188a91a244db12a31c1371926d962254a519e28c54847c792dc618b5)
(k 8 24 0x4f9312bc498499920c26392316a1fc518891522f4050a9a2544690b0ea57c9d9b64488597a2bc27699864a163d86d8c90852bc4bc858be2a45e88c96e9f8a692128624442883262192448da0a0a5e12623a4ec8b112648911066d87b16a56c3850b0db4cc2849f16e264a513f48ca7029a4448b14d17c4f8fa6489d8e20db0da9f9a61672562d80d29d9b6698a917a4495b0932424f4a506d93934c34c3d2329892321e2d40f629422c3d8b889ea42528908fa5795d07720422c17d1731c98831c2c9161ec890a71a63f86382124c4645783c8af4bc888d30a74fc3d93e6d94228cb106d8b495e2845e89329cb293d0409622d45e8c706da62484a523a4cc2186d0f69d858a224d429444a2e0db1269d91726aad9231172546191e1191c223a08b1ac534a0ace23cb111a2ca11a2388f282474af3244c8a129c5ea2a33c2542849f97a54d1f)))))
(br 140
(br 83
(k 7 22 0x59817a5c82aaea558974a46390906d04b1312ac358a148c90842850a922345883696e12312e9586b2ce4bc5093b29233c1490974ac4b1064288711a0e6509565e859a422465185b88d24221ca90ee5c85592618e4da3e2224ccb584ac445492ac2ccb728e1dc6789347c4592113e698db)
(br 109
(k 8 19 0x13f0f628c378890b11dc4388d0cc912878c715630c2762c84ec9b8da2148896706d13b1c58504fa762c82c9425884dc958a14ec8d0970448620e62c9212845591106b11a1845188f1561fc3a90a1563c84b81f4854443c92111e276484712722842c8372369414ec47912588af45c0b18be4446b15e0fd170ce1424b8b7254b30c3252166888c716e2ac831211121ecc904cc598f62ac2194221c2848d09a1fc638c316e1d45340b21b4a09661353b14128a88850ae22bc909622549b)
(br 89
(k 8 20 0x579232525c4308710ee34c5443ba3a678a5836a2250c9084f85589713ea897a16348ca1aae2221b49e98b4ec23c509210bd444b8a6624607927cbd2221e85e885474b1089266259721d429a918932922848b929222242266a4888845cab17a17a58a465ecb394924233825c2ce339565888d0b12960969789da22254918ab11a5b826cb10962ac888a145c0bd1e4970f40a25b9069597206f2845904b89596e4bcbd96735a2ac548cf12b2540a21c4890790e25897a06d2c5170fe5c844a9224d1d0ea8f856c0fa94a565891f17e1728a8cf12631d0f)
(k 8 21 0x12e0f22143397a5c4649211165c8a90bd13e5089b1062540ee678672662fc26cb108906111d07f444389312f4255211212c464972242025a762545b8a32e42e5632868b88b93624c771172851f0bd16e00ee36a9a2225e9624cd1712a5c81ac4297a5587522a9589f34c47d2703243c88b2c42525e91123c3f8ab9a62fcb919e2a44a85594211e0d345cbd055834c970ce2dc1e8d65ea563241422e43f97b2f434d172fc4189301cd2b2542c4b928c28e3f8cf2a40fe5598e8f858a429185f823e4448b9625c8954ac5489318e8781fd1f24245cc3))))
(br 143
(br 158
(k 6 17 0x21648422224ca512e48c448a39172b21369a8ab292444909724a89ca5212321e24ca10f24dc4495531c18b2525593908328cc7242524998c33247097e09312b385392aa43cb305084d8a158d110b34fca9)
(br 95
(k 8 19 0x12a17a5b4a6863a522224a84984a184a891504990b21e94895272b094226e4c898aaa0a59434e4b19424acaaa922241120d57d2da146329550fa1312424c96125423a44a928484485e52b26a4a84ad315b4b08958bd52426a4a8da1a63b87d10f0bd42ca112b0bd03c92a5b8931562d51d2cce11230ab252858630da30cc90890d325c8a835853ca592e12e578a103fa622964b9468593f03f8a31068586f48c12e8594e2468a898891224bd0164a309c8fe4848321e859332461cc34c488734ac4392a26c11714e1cc858af48c244908da5e9152acb9)
(k 7 27 0x959090f21d42acbd1524a817a8ea924fc468d31361525891212f4e408926c3b92735253c2c86d093155254a884a9022ac6517aa49390ea1522a2a48a89395ed310f2149212548794ac28abc8e22c45a81c5494d51d2da09f9525d45a9492b20e2bca628882251d584b30849663e80ce20ca89612cca3a224ac4884c44c4a942c489350a9524bd0b143ca1)))
(br 92
(k 1 0 0x0)
(br 95
(k 6 12 0x9894e2dc848215472462841d51125442cac94909590f16e4494911d4cd312125e89f82551111285a7a0bd0a52624a92329c9ea6a1551d4b3)
(br 89
(br 147
(k 1 0 0x0)
(br 88
(br 145
(k 1 0 0x0)
(br 149
(k 8 22 0x4f54143c12e43c7755c1a6b1a2211721e44557121215790850a095688ada21e19930a9c84e42c8eeb1a2e16d5752926a4549094253c43d6104a50f55c888854c44f44483e8f227aa085a47922a444a891d24230e8b8a90a0a5284b3a2d25349cafa0521171dc12e3b9375a44e51510a4fd6f0971ac43c3c8d356c43c8b89a1c59113d2d25f42243e95b2e2544790521c58509ca82b68205690b18ee879512521c49a9152425086650f0e22a48e921142b085050f2b6988a74ecaa8bd)
(k 8 24 0x13b45c4cd0f0102a093d4bc9d8d31566d887a664d49c8879176445349e90926ac292156c2724a490ab6bc8a08712122256d1171571dc498850d34749a9092422f5550aea52b089da8612927a8b8aea822047088ba221554e49e840a22544a19294bcb086713e4d48a921284a782aead8cf2a234d2f2662ce949150d3444a78c726a54ca193f2429882ba9484481dca158c61d3b45cac92123a6d96d09da1eb0887a6218522e58c5592114e6d88b212544a18d34bd37)))
(k 8 26 0x224504791994e433827ea49124e44e42148904b1a75242ee26c559a69c8baa960814e459284514b6af29989c93d43c28410a509121842247105a53d30a58cc49129da6e21e0ee0fe449422824ccc29bb3322662e669a729d8ad97d0894bc4cd115b47945c2249ca621a68e8aa9c2087a728894e2624fc9e89ca926784e51d48c2729e8524cf26a8e89c9425484a80b29c8791ac2725146b17c2b94b2844b87505a5374ec2043d88d2848915636606b1dc4b82192a9d84d0892621841dc59284504852f28784a82da35a2e2bc2b8972849889c8ea8885a4d347427a7094e48c54a5610203c94143c4da761a60da8791d1dc708b52249891117a48c50a2a03b86229209b1ac448628b88ba22164a123a9481fc9c9429080854ac9520427210aada1e5445e91224c2dd612aa44433d1d26a48425e4aa622a4539372464a509)))
(br 133
(k 8 25 0x244bd0af156262b084b80d32bd8536c518ee4d42c8990648ee408670db31c5e8871162acb10c2959550a10bb92e097324448c194a16232463942b48324b39621a65094318eaf8484c90b11644fd4310ea59b60971213244492f2ce534db5541b6889211562dc1dcaf4c49a85095211d0714ad312f4a70db15e05893134cdb04b992578c704bae231c3252121e554918731561b445a564d4a71f40de1624b81f4b156c5299209ea2e1b4b1224548b515614e989360db17a5552b08922263cc09672e62dc57a62418538e124225626c559234c495)
(k 8 26 0x11d25410e2b63d8112518ee25c1925052b12b52caa8a0939222b9840a6e12b22240a7608132432459252ad93611227a3b87b09ca764b83b85511126c3e902ae827a4da6650c6382c94647897a42588478a394a558529868b931126509152121b60732ea0a311e2a87958cdb1312acb10ce09b917126204a31dc4189f26a254478a51562f4d31864550f0db49c918978093194892f43b8cf1324cd1d08e92b2244c95150451c6793348c9c851d2b089524a9099a3a1f53527e1224c454a222561652a445a225081a52251d15256c9f9112565ea122464ac5587d11a2553d1b61624d86d88b34ca7)))))))))
(br 107
(k 1 0 0x0)
(br 92
(k 1 0 0x0)
(br 112
(br 132
(br 140
(br 89
(br 103
(k 8 18 0x23614e4953f08b11a274a98aa89f95716e51d252ea20c772964cc8ea760a21bc528b52362ecada6a1254ec9a8aa8aa95b4d44689a9531dc4ed730d2a38b60ce16e998750710ca4588905bc6d55d1b1760ea189260468c215b51c1d53f5c5a105288a589350450d24e897816c5922c4d4898fe2ec1653309d0744d53f2252d03791b0a38b62ecb11f45a88d0418ee2e60b6a391b2747115525a3a8468b205b2943691d13a2ec25a55d470da52c97a6a448a395514727e24c95a4a4d48da66a484d97714955c34cb50da4fc998a395346d1f)
(k 8 21 0x25e0b26582ee9796213529c5b17a1626589a93a5b89312730c28e474aa8875246597616a9f8274bb2aa48c1bcd318625e9fab642c51c15555c9730a8e85913b26619d2714934c25eab92709d927474569862928d812aa4a3a6996d26624e55c4e4d31494cd552dc5a8a697607f52428e4754929c5d9334b44b49992708f34d7b061aae2ae474274c6a924ccb71852ed6714705e4cb2dd1d1472ecbd09d8fe32c55da11574b45a8aaa669f811e5392f34c5da568f847c6104aa3e4cc8e9262f49a8969765244cc9684fc9547c474bd12b097475490592ec52535224bf))
(br 94
(k 8 24 0x9d2660971a6ab844a668f81945aa3e9685da4a24651d3514d4fc4cc0894d4a092f1694749289a953534c313525e47447569182bc8b12de27e5344191d24a54d0b2b62769994e2d44fc6592b28c27e2c4cb2ac12d18f2669a89a84656c891592564d45903ea6a3494e5d8d30b49965ba1e012aa394d30ca724aa492b1624cc69836a9797f12f614c697d25a28eaf93f2ce16ab792529c9991f2565d90f49c29c25c43c43c3989351c45887a6653912097a1ea692542cbf)
(k 8 20 0x4ec29c275490a991265842ab6978a392602669f94e16ccf15a458bb149044a5a1a69d8a492623ab091b08325a4d99e2b429c9501a62d99e48c348ab22c428bb1644d423a538cf5252f51c266968cf42d2b05f84d99e958cb1b40ad42c6595b28c6991b12e274029cd32aa4b4cf14a28d470b14fc5d84a92f42d2b2b632c8b1dc14708934ca712e2764bccb04489d29c2254d2dc24c1c48509754c25d9930d352de1863045fa1656d0f13302d97e4fc47533254588c31769385544e982564568ab14a48d1f)))
(br 146
(br 89
(k 8 21 0x25e32c34c51d370cb4bcb727e1121cc5488d0b625cc30a397a194438a526a5d90b05895502252f5bc11a61a76147224d32aa53a925cc4d8ad1611332243b9731862dc4784484986329c5d8b115a4b93f2361472dc5689b34d5347c2ec24c5d84485d8fe1472ec999571345e85d9269181ed332929da7e246ae85da6a176958998a4a3e93822c5d87f49c554289128e844411269a925d8ad26a1768e843a569789586d23a47d0b2fc55c2ae0fea48d0a56a39a62728f83fa6e0a527212d0acad11a3fa7e2aa5cc969112ec8d89d8aba3e10e3288d13b5c4694294bb5245549fa56059184568408a92924ac891629689fa6a9983884191a3681c80723681c8fa55d5106a0ce246a88ca4981c956124288a709314e095650b22944684989591d08b5444748f15a328368b221c4695214a38810ea383f2365289307f2a406924ca92b44d2d4cf)
(br 94
(k 7 15 0x11d25632c5a93310607942c9f83045e46529c958a330c30cab43c0652463e94e3042b617b51d2714d2b24fd0f26a5388b1261e4892ec2ec4cc4ccbb28e4496e16e4d85b9a611126a8790b23a1352168791d2240ce9f9334acbf)
(k 8 23 0x14d2245592f2ee4fc528528970f54710f32c28e594a8aaa5f94e1e40c134ccf27e4cc858931560aa99127e0fa51c5296a234cf2164597b0a54cca70e646c518679764dc6182eca51829383045d8b514642c4992722c810264b512a2b42d91628c16c1824585b14a5386d176a388111d4cc8588e93f2169397e0c142d0f4ac2924bc9b94e21c8798526a29416e4bc9189f893aae8f94e23e4b89a92b43c43d0b30c5588f15523a155524939372dc4fd0f2166584b8c99a64d84cc89021c930f61853f09f92647d791124b4ad12b4e45551d11d15a47c2b51143c11222ca70ca1fc558b71640931b4a88872ae29c4c95a5941861446044cc4d2b43f912295552229a84b45546555c4c88d07a2565aa9216a0da4bc3289725a4fcad0971fc4591e056aaa4b557088a7e4b4a492323a3f8a51321b49b33ca9)))
(br 86
(br 74
(k 6 15 0x50428299a6a42cae84744b9134d449d2b09f93b14d49c14e919962cd351a617e959534cc2a42a426a699269996e10f1352dd332741a6958aba7e0b24fc878974e51f0a527e1465994d42d55)
(br 89
(k 8 18 0x9989987e4ba3e46c5892f18651c23eaa9112364cca89352da69847a4e57434d2b044caa95b5848898d30a4e4a8a7e5e45c496ada16144ca8a9a4742aa8595157455499a6a5f80ee88a8e16f16d3727e47c438b50a907308147c9aa5a1a413a9691d4444985b4cc16c8f8b516d4446712f2aa42c899110a9474a69671610a94ad5d16d12d20444a6a0da529a613f26a2ed23054a9e44ca390b1134fd2d1551a68e83787526a614bc9592725446991d4447f13546ccf)
(k 7 18 0x23a9784485549599d1116448e9a61fc64429d3543c8d99e0cf4d5230c8aaa264698cb0da4b86793561413b2ae67aaa56d7908791d26667883584a90858268968ee25a4d4932f226e56c51d132bab0896a762fa8899e49c093584b688f11326ccf30a5e51f2a410f15b25c5a99e5448f92712d57412e274c88894b4cb2a4c297910f06547c9582646795296867a6a23e33c4f0cb16433c8792718c33c958ee0fe6189696a2ad55176538aa97e9f94d)))
(br 164
(br 68
(k 8 18 0x2aa08f8ea2dd5526a23e4194e24e16e49d1f47447d2b13623e48c47c266aa826a5a4dca893534c47c9391b474b727e14711f4b416d4d34cd193b23a9796609b29a16f51c9191316ca8848c9b4cc4783789325a56ca89964fc5351f2f40de91824e9687317a4d48e8de979665d84bc2f65e9612262aa59897a7e1664792b51c2a45eaa225465a4e028eaa9521246144a96e4b93f17a1cc6992b55c5d80961651d12a538fe8f98623a04a92e29d1d55c3f97b03796621c9a8c327e46c5188fa560ce45828c9794e2cd1d0a724d4726604b90247d230a521c22c932ecbf0a711f0a74cc1351d0ee2aa22c2aeaa94e13729ca587b2f68e8b60b623e698ce1b43f83691b4aca9123045a8e0feaaa6634c97820c732964fc6155547c4bd2b14746c1b48da3a5989b84d49d1dc4688b11e26a498870474cc4dc5b89710a4d848ca51fcbb014a6a19c9591d12e3044c8a72fccf)
(k 6 11 0x11e32cc28618ca2565f83392b0994749c88d4bc9f93729c4ac9d14124e534695650134bf2cc29493091a565386183496e32ca95551f))
(k 6 13 0x4ec9b8af8a743c9f823a93855d1d0ce5353527e5381128994323a5396b13a5dc9fa1ea3815cb313b4aca994d15314b32c5f90f2ae8ea3e2be1862fd2b2a643d0b)))))
(br 136
(br 135
(k 8 21 0xb495a9a92504d496aca2ac478cb5843d8970721864e853824d3525a4749895d096926ad825d3125a644c29351eccf09d1310ea25a539354fc5b99619e1b462d3f30c4fd5313109333d2b2b45943a8a131a614b68ca2621869f84d4ad32c9591d25411e50850829ccf1564cc11ec49a69f8664cf4ad6507f09a65898836a7e1c8678a712a30a4a5484c44cc558975e44cc9d16e23a61852d7903895aaf9570a115a4e99e09a27e4e85699e2dc988a505699e308bc8a512e5fa3e9a87546404f1865095b04e8a712a9aa7e5641c53113f1d460a3202849d5a49987923e9a89ab025d4aeaf20931423c95949425c3296d2a4bd0969454c44c4bb1312b6928bc843a8612529ca285085e92e17647834c7721c734b692ad0860abe62c2f46d51c12aa38c31fd1903982b9862eca71311761ecad27421415a4e56d16d2a47b1312844c45498615abc9250954642b4bb33d17)
(br 141
(br 103
(br 139
(k 7 17 0x28a152a894228a9895d0ca635492f228e1220ce618b3136508750a12ae2c85a9471940a1245491c422c598b54ac988bb0a11575244e4b50f22cc7d09b0a12cc989529e82da5fd7d1424dd391391b42a59913d5e4ad0568ae5d52d)
(k 8 20 0x12e548b72321d4958bb08ca6a19456c96991262664645a90be99127e9e86d6148986a49c9314d496ada5495a1f42562d48e93112b27410e6189a89fa924b82d8b519c99a7a12e4d86191312625c19d3f2b4a9156508a485083196e9585b92a458256475b9254c885b16a0a12554913d1a4c48ad12b4e451ca4ab226627e4aa3212a12aa492d28a4097e2b2544b295d0670870ea16aa38998b25453d2c655c34d2b1192ec22650a3aa48285452ba9885645654704952454a7a2ec0d34f48997613a3a92b4649889ba729f828a5c51913d2a4b2a7e4749c95a13d564b9a5a2560ab95f28a8c9132725d436a8e3396323a4dc9883385908134c475a326e5454909309d1f49c8590a3a325297627224c409512624f4ad09c86712ab69310d3524a94d4b3))
(k 7 16 0x464458a8a2e25e4640fa1368ca5e2b4bb13916e1bc14f2724b8fa1a45697614a2c85d8f229254a2e9e812a8ca5e13a464989969981669a92b2742548c97a2a51f09e8bd26a2551f2de23e23ea396f2466584f060a3eaf88f97649815a9f96603885a8fa28a49a8e126af8498de27e9884995a1364cc1c4b528a2b4518974bc24d232cc32c1663047d5243ca2e5d814a95a3e4a89591f2f4bf))
(br 74
(k 1 0 0x0)
(br 150
(br 103
(k 8 20 0x5093508b23211614e9f94f26e30c559192845da561611590d34f429cad93758492a7e9984fcc79594ccce99127a13ab69255749595a1422042ae19ca14fc32850937045942b086994f4c52b1760d202322b8610eeabab62729b9474fc418fe2d410e9f99d3224f4b685b1374aca90d319c13a44c47a7e20c7311926a15b4649e9392569f9765689b899a7e9296612b1944ac166204d327e27230c5ab4225c488ae5084d45089b09ea265b48c8a71669c8ae25cad04f53912250aea0d22ea8c88b0a14c40d25689a1956924a2a517)
(k 7 16 0xbb26a27434c5b84ea6a8c8464232389132729e8339420b20b2ad91316127a3485d9134e4ad0bb494b326a9f88c8b729c17692a6e03aa322feac9392fc2fc8f13a13922c8c94e9589986994e29e4995228e2145684e5a10d087717a2c63aa32a38ae2720d269b1615a5484c5392ba51c54aea0d25b4c89250e25d49883a8a504b95a2343c8a513d165710598e25e852a6a8c9760ee25c2a4ad16e1c43c81421054729c3c8610e22dd1927517))
(k 7 20 0x3a88f96e09713d4dc3a95a22c4392b2321c43e9491822dc5d88312b24a5145693529ccf13f2fc0fe13a568a510613a538569165b8bb27e24a4c49f8a121c3d90b09793f1529e89e95a2325c42997f4ac4dd1d14914e16e959472745245d8ad5144642fe438439025093b16e16e5687b4d4cf2cc47c2564997e4dcbd)))))
(br 142
(br 135
(br 139
(k 8 17 0x8928208916b05bad2ba94e05929d2d0ab94e9ca6249430412aba92d4c4aaa82a383c85ea5a2aa12d29c5e9315a44b4b1ab634c30c4a8bf09934cc10bd1b54705ad692b6a3af28c830d311a60ee609391962aa514bc809560c3baae53856a7259d694640bb224a710228c568a912aad8a127429c53c23caa92530c232608bb13a698a151d6f08f08914723ccb1a618c3685d96e2625496224a25a14e3b8891ec1ec951862fc5093503f95a29c428a112a25a284c30ab94e25c968e6a38bb33c0a39a62fd6b0c12c6a78b88a9132664bca862d24e496858a761625eaea9885753149417a4b56b0c61b41626145d1a62ec771912b614e608c8a62a384a8cb1bc1dccf4650b)
(k 8 21 0x284618bb14d0aa92f51c998b7464a7044a322ed2515205a50b16e5e48912a4cd3124a51d5d0a92c228447d1917e055c57c2755710e34d4547d191521254cd79034d795ccaf9632ae574ba99151c1c5552540b729c1a68c97e1572aa8f9852b4950bba8e58d2525aa08284890c78a65143f92f2b458ac267817533c6195718f32c2241bc5f8970bea387b19e34ca7464a092a4dc33c33c65912093aaa56a66b08b1176b48810538931768c812f2d62c55511932cbaa8e6442a657c5cd6b464bf9755e44656726eb488ca3e449252f40628c97908995515704d12a284a9132538bb162b488104dc895a42c8bf2f42fa4aa3234ed280512244994e2ac554bd0e21b44c88105e94e1126592a2fc224bb162b4b32a395d4c535))
(br 141
(k 8 15 0x12d2b426d2514625417ca116f06f24a1129e9412624e4569765984bcbb30c1530dea7976658548b30d3056a2e13c93a9e57c9793a14109b45c8926a11295844af21e49c89789ca2e659765b88b85a9661162cd311172725697e4cc28e2864c4a38b545c5e44f49994322657d734d42729a82453551d251174aca109326a6e4c499916a27a09528426450a4a8b892a6a1175d531504958d483b88b9121a5251252845e531095142c4aa2ab84a850a2e4289c82fa2e4dd2d0770a096e4a83b95251496822cb124651c4989511709a254958b530ca116f04a8509168b8ab6045a97e0a12551305f84d8e28b97605058155c282c093a5ec3703b87126e5089b9260b2448b60631946d06d44c224bb08b2d4b3524cf)
(br 147
(br 139
(k 8 18 0x389ab2cca49770fe28c6082788f0fe304c30a396628c12c1d42591e1745fd3530c2245f1354bc3789e87b16a17c4486f2dc28d770853042923053d14757cd329c58c58d692ee10a6087b2fc2cc4bca316e1660ee2cc4594e12e2b8870da1ec22c4b96e0e2609a65881a49cad20e2a484e85696925c29cbd30a1b519053a322fcc102f4306aba922c692855c6f4b49706f17e31831946598b70a897a07f1431bc5faaa0eea086552430c851512b69683b8bd0752ccb8a32538a892d232568319964497615b57c2aab78cb2724b829e65a7ab482649e9472d24e5512fd0b)
(k 8 26 0x4a91e539a6284448bb02650b2249e851d4d051d1929d69254bf051b324081125b851c3049187b1261bd992b6514274ab16e5bca708f4f4588d31730cc96951c5b84bd9948c092379825391f2ed492e212333253ace8c8a191f27a4cc2250b12e48cbf2f4162a484b87f2d61e4368bd09d34d1f2660b734c5a44789791f32c3189691f2b66193d0c30fe60a924cca70448de5d81d4664895249997e0c325ea393d12325e5d9335ec1765392b5c423e6192b0891765f93359c2fd0b2cc17a5faba1a654935))
(br 150
(br 139
(br 140
(k 8 16 0x112a4a3e2c4678b8a160ad55c958a70ea1e41bc588e2194bb0a706f33d6f04e8fe184439a61492e2296ad8a31bc33c2c96e1762b535034d5555ca28c49812d2a4a8e45816256c970b5a928f91316e32d5716928e2d2a49311821362cccf1496645243114911454d712ec5c50b0a70228de5d8b70b2b7817eb493114933d4727216e8f9752162165257109d4d4d31dc0e214e14e448b52ec5a432d5725c5197f0b2aa84b8ab91232834d572c45a52f065604bd)
(k 8 22 0x2d205895d5d531272568650e2262ce828c890b117e2a25d51f0c333d310609714c48994134c6b53955c6241025485182a49d2ba204d3162568590a926438828d892253158c47c508cf0a125e1120a90ee3199e5ac674b119d2fa30c508d347c1fc33c5551f224588ca0ea2c44e858a6238aae4b817e30ca716b34d4728d4904484499e26aaba925d4524c98712e2cc855c55ccf5259d02de1fda113a678a316aa4b525049ca9615a1492f40de58c9704d92eb58b596e33c204bf26aaa81dd49029c5faaa245491745e8990aa0e82d8a58608a355cbf16917e9a89a1220b65e8ca026cbf10a29cc10ee2cd49162ce898865931204ad1570e095d2e2ab8b7aa252cc0837932665550816752f19d5042b65e9355d4890f24e4bb069a625a40b733e44a9256cb88524bb1a6b4825c5ec1d1322f4bb14934d315ad91))
(k 7 18 0x998b79492162669a84cd352a44592b33c33c9597e51c35214e859526249c81225d97a26259a924ad1f1472ae26a332a4834cb126614925c698ad47cb392b1465b82851f2fc2fd71007734c3f8a12b49d0f29a82aa4e8ad4d4893321942d40ea588a122c449331640612b5350ca5d899ae2679661a129c1332aeaaa3e6d4890f228407151c312aaa3e1e4b71424e81123aaaa5f8b12f519))
(k 6 13 0x2e26794725e23e15347c6586d2cc5e96e8c8a90950ad08b0951e4cf17a1b5191191ec25e12e8f88f94e2fd190cb1422fd472cd350bd5749b89b89728e2f50b)))))
(br 89
(br 141
(k 8 18 0x4cc2d8cb25630c25ea484989714734c4ea6a26a9c869a568f89592f49c30430c4d4670a52565b89314d256978a3ac64e424cad47c0694bc8708d0b54bc770aba7e47c9309348c51d2d2ecbf1872920a48b6978b52be25436933181494a2a8e2f626651c9e92554d710abb1a19151c63557514a68a6ae21769ea7e13351c2dd494e423ea294925e494b793325a95818547044d812b421c79284a4850a560ce4ad2d067077292958870e68f8302ab8b51dc55c9d0775241dd2d2ec55c5a86d07125a5d9260338fa2544392d126a385896e9ca6a0a151c51d3f26a15c4d4b748ccf)
(br 147
(br 139
(k 8 17 0x2dc19ca70a716c5e8de14e5149c91e30c3f85e82d6aa92529ca48de32c2d6538b54b429c870771fcbb1252925f8ab85392f091aeaa48bf1494946bca78aa8d214529d6f25eab8919965dab61552962960d2378892ec1ec670cb2dc6194e0d094ea38928a70bb524b88951423792316e4b83e84a8bd55411e52ca4aae07d2ec6f51c3f86596e4e84497e07514e2198d037a925d8c14e41492ec6083497a2d4a712a2843f8c317e2c8b88bd0ea32c5b9621862965d8cb2b53d)
(k 8 24 0x16b09ca7e2ec4b45bc5ba920ce619554bd3d2824ec0474e4609254bca294f4cc4f452430c7f1264cc30c5b1822d445859146538b115507512f1bca734c09d235492ed4704a8658aa8d352450a5e53834d2f4cc8702c53912f2ed3d2824ec176348b70b7156658771260de2dc9d162a391e0820930cb4fd47524ba849ade27aad8b11a60890b648c6f2ec4f4b70da1763053325c13f2de292979761235245584b0ae21c498b7097a7e16cc351c25aa4ae2538b10754ccbd0515494f4a093b0bb4cd670c30cc853a725349ea761394ed475245da3e2b423e698c34ac0da5044a9264ac5e8a125a4ec4ec4e54909da92a392b1768f8348ad4bcbf))
(br 150
(br 103
(k 7 19 0xd204191e3495a2263c858882b888a10608a9f89e9a64cc958ad045256589422d244824c750ce2d4568ab93a1e45086229215a12f20cba83aa9245aae1e42b44d85253f10651ca11fc2ae19c439674bc9f92b22e5d89e8a10ea5a8a38692922ec95a662c84985d047d552b651cb89122c49c8191264e8106448732b44916a0419471749583f8aa44856c610d42496d29418441056912508147554bb224790c09122b45b4b1056912508b516535)
(k 8 17 0x34c1a65b8c317e448618bb27499830c4e8ad1470b609d1fccb26a5896e0614cc5b53928e2722754b1391391bc302bd94b51cb385b97a54cd347c28e5f86651f21c5e976978112978449261d46197e2745893d4fc2dd3b0bb0bb08715b0be9e851a8e0e21646111244cbf05e97e4ba7e0ea14e8f9334ad0b06f25e21c514a996b4fc5294f025cbb0bb5c4568b89a6378a54f42ec55c518cb0fe378524a721d470a384b84da8a28c6f10e5d8ad028cbb1bc32c4b15a2953d23c6d41d42b85297656d3f05d0960ae3792e8585bc51d4934cad96e28a26a5d8aa84e5490bd224970f212e468538bb1fc2245d90e23c32cb70bb26abaaae09a9765396a8f813f1d49aaaea384ba724ac569861391641492244d94a1a41a48d2ec42c2eca315a3a82f471075524294610714f51f2fd17))
(k 6 15 0x4e42a62a69796e21c5db3e041aee15a979692625b8bf4ec9593f13f42ca38b51360d242ca39350ad23e16ea3a7625e51c56945284cf))))
(br 94
(br 135
(br 95
(k 6 10 0x1964b89542c5b8ab146089216d086d04d03987d284890711b42f0710f428c7524c4cc21c24c428720d23a84cc430f64491f4fc16901a429121a450a5a2161121d45719ca7)
(k 8 18 0x9d0be21c2746913f3025149389790e4b451d1722449c8b98210e8f825a1608304189547c9d24a4b8af93f05f27e27e9a95312ea380ed4718245ca983d9414fc8901129aa7e30496a8e25cbb0c10c157d1f0a6b424eca08d0a3e4b4988832f23044c441a162089882da9892d51d171675344d4a692d0894953f25627e4d4bfa3e2b94e6182140de6093a13a5d83989a1862144684d0fa2545106512a4b87b09d2dca71262c4ab0c327611207b26a4e89f9265087709d2ac5184e8ea27eb892e2ec1dcbd96210b2749a86f1628b84cd3525e57c4ed5b29a2be02f2244bb0215f0ce4483992e2143a89213b4cd694fc5348b8f628a4fcb19710a0a7ecc80be2255f51d3526653496a625384993308912ea396e658224a11764ccd3))
(br 95
(k 6 19 0x49c4f49389682247512d0e24f41469f8ab19c89a4e24e2c9815241585713f57c5549fa56a394e145224369a61a64ac62c7542c28e14e9f92b1d53305093d24d1b)
(k 8 22 0x9b30c9389510b2841bc27a3792f29a504ac857d3d13d13d5154948cbb2562c427a5d93527630d2d045c4348c5191313d09e912c684e93d2d6a691730c9284fcc351427e5245188b0b6478338be2ec1d52f32c18261a5616313f28a618988c128d172761b529a61a5e96a8e0bb6850b15716a2aa17608aa48a38ae49d5716a96a3e1764194e12f24e5d85da8e20c9fa6646c1d49391b026d4d47c608b494d4b49185a52f56c53889a2e11e2b6304968b7a925394d1494bcb39412e24ac8fa4e5d818255c96a4e1b45a897146a495313625aa591b28a2ae52c8da3e25a95850c432965145191f45c47c8b92aa384b4bb09724629c48c5d996978958cb24a255274ccb709d0be49413a2a64cc2c87522e13325d1f22412e3a8bb24c1d49508920cb71462c4cb12d284d3)))
(br 139
(br 135
(k 8 17 0xb89a632c11228ca504488d143146528c11659912e5d84385f86097616a6994ec28b893a16e1826986597658832c4b4bf5c4a2828c3d8992fc3f88712d2ec928b28584e5470cb17e6996f13a28442cc109c9315148598614e28461885996928274cb56c2146595f2765b92a0a72ae3b9250a74b4508b70731ec1cc9717630ccf14319658c429532e62849d85c4bb4b4588224a52762aa4c41644aa8a3b8508cb1bc968162528a319e1bc596640ba2c4770cb1bd7142c1dc56cbb216b78c617634c32cb717e30c55c27658d572d650c2c91225c2dc5d94a0b126455c954c42ec17cc357ca70c5a764b45089718667a6a0ad14a2dd4526a19e23c4a8678a32fcb993b1621452fd0b1dc6d)
(br 54
(k 3 6 0x1960ee21c3197e5d895)
(br 150
(br 69
(k 7 14 0x2921761d53d0a542c15cad85dca98bb0e656c595240e99e1462d226d491491951422b4b49622753951c51c34c6585397e2ec5a94552433c525472dc3107128e28419e2dd892b642cc083a8cf19928e42cb15b44e53d1644e88a15b2265d8d31460bf51ca70a9a8e6782dcd32c644c6586797628c1622d4cf29c58d5b5bc19e4e8b117e8582b57b16a51c131164cf4e4525690bf28d3d5c42c633c5d867b06ab858a725d535)
(k 8 18 0x19e15329d7511e2ea4acb397e0de8f86796e1762b85d555352ad8c1a8e19626c938d362c30c19e30465aaa5d89b1420ced49390bf4ac588750a39a61825d8cb0d32c447829cc11365b863d5733c5952434c0f6538c12b6a48cf05a8ea4b8ad05a89d524bb05913151ca30c425c6092b14a0f42ec588ca33c508664cf09929c2d6c48c49476645258114f5d5a111f19e5b8d0b8213f525ad1644e88a0ad2241bc3f85d92e23c5acbf51c264265471130b115a28e9f8a1695a114922428e5693a12ead99e12e2ec5cd3905d54caa93b0a751c2625391228e5fa1615333c34d3f2ce56c1fc9707f49c2a6bd897079224bb15b1755256914714742ca34f5710b70bb07b2b46114205f94f55cb58ad99e568aaa3e1765d4671574ac9791217625c34ca716e146ad8cb2c535))
(k 7 14 0xcb069b1a4fc19634d575149c9250970cb22cb129c03e618fe0670b2255551160e2a291206f1626989f9864e829d4919631a0b20a756d492720b2c68a49475bd551dc164658292a19162462b55756d452ec28c2d85f86595a4e48b02d89727634c952742c8b11760be976b482c8bf1769c8c152429c33942089aae538ab9a650c2b57311e4ec2dc4fd8d2ee16e5889732c5085394730c2ae438ad913524bf1dd3d))))
(br 149
(k 8 17 0x1330a70ab93b24a50c5da8e26a99a5a0a70574ed2d4fccf02853312653c4d4bf33d1b096a6646c2669694e5b827e9d89d11e2ec5b94525a21d4749c97867851ca094e4d4979a628428e28e30d8d2f24e53b2fc186a398f2928d829c670cf26a26c5b88311e29c2b53b25e4e4d30a6b1a5147305392649c534b714a0a753493ab21832ce555390bf15a17e8da8aa0834c54cb3a36a285ccc8aaecc8aba6228ac397b13158c4ec36a722953543d1f0cf1571a63051f27e49c4d547050ccf2a655cd355492a6602847310a538931462ac514c143ca387710e0ce4ecbf42c95)
(k 8 18 0x21c4993947c97a3629c2b420c49aee16425c1b44995a5c4b193913a2fd1b2dc1ec2c847c671572ea1260621a63093947c6d1574cc4b95a2851b0935542dc50906678a38b715625c16330c4fca11a4528ad058c4b2846f09934c19c930a517e9d8619560f625d330ab9a65b94e2e62748d821d570399565f86048d91313a5684ea76498c302b4991cc4e94e0d61571cc4e87924c3151c51c6186704a13a269426785b8978ab1262dc3589701bc498710721448905725d6914a0c54713f4e4a732c0be618398c333c6989f82f8cf09312e5faf25084b9960d330c890499a62aca50ab07729c4b86789718c6596e14e32c698b70ce4c41e85399e20c9d1750971a43683482d912c080dc5292629c1dc479561265b8399861a422422579534610a50d29c80e6498570b26788f0a221c268970c4ad47d0f))))))))
(k 1 0 0x0))))))))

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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1.H1 := by
  intro c p hlo hhi w0 w1 w2 w3 w4 w5 hr hb hs h3 h16
  have h1 : 107 ≤ p := hlo
  have h2 : p ≤ 107 := hhi
  have hc : p = 106 + 1 := by omega
  subst hc
  exact one_case (by decide) closed106 (fact_or (redAt hr) (redAt w5)) (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt hb) (blueAt w0)) (blueAt w1)) (blueAt w2)) (blueAt w3)) (blueAt w4)) hs h3 h16

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1.H1 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1.result
