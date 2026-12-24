import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H1.R1.H4.R1.H4.R1.H3`: the innermost unequal reflection pair
is p = 108, the pairs inside p are folded, and 9 more cell(s) are fixed.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
The reflection step (`foldM`) reverses every lane.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1_H3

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
theorem closed107 : ClosedState 108 238 ((Nat.lor (Nat.shiftLeft 1 107) (Nat.shiftLeft 1 145)), (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 130) (Nat.shiftLeft 1 115)) (Nat.shiftLeft 1 117)) (Nat.shiftLeft 1 113)) (Nat.shiftLeft 1 109)) (Nat.shiftLeft 1 131)) (Nat.shiftLeft 1 135)) (Nat.shiftLeft 1 139)) (Nat.shiftLeft 1 103))) :=
(br 118
(br 114
(k 10 26 0x23611b2668c9452a25e9390a35245793b1394b4a69430354c319a2c4a92da2542b426e4b87f3548c8af2560af2acb125a12e8f8c74e4a086aa5250c8d9462ccb90554bd08f2e51b10a508a58ad92b29257c972b65c8c32865188f0a331c25c9b15e15125cad14246cd11c28a846430cd118e2cd490e12bc10a8c8e11625e92d13725a8d86888d9c2b694523e4ed2511b4c450c618ab1c22cc5a8c514246d210524a323628490a2a4c48ca3a18a2e499051890a9a688909c2474093384548ab17a56a520e12b4850ad1c247894a6215a4c91905e95209530c4c8a12c6708b119a3144a4d128a29698a4a11a1a225a48868906948991292bc2e54914229a5a8cd0af0a34c4b114d16a4f4ba8c3484d544c2ac90855824c339629c9431aa1628a9715249e93525a16a5082c5215444bd411524942b45589c85a95a12e2d4bd26490941137244186569520c71565e8cd49412e5e8c32142669293715e2d4a98b915a508428508bbae2504c08792c6166504971565ea368c8548930618a94948d06189b5248308d5945dc628b94b4354af0cd284d109c937494a29210c31722f4ad1394645152f3850b0ae861224549132aa194568a1216137514bb96324a46c46d19026497284264852521ecb307311e4a48c89b24c4646f14525223d130771424647909703e87315349d1915a2c42b4892444e4850a1089244589525584d8ab2d4bd04b9425189c8a91322628d8548a69121462d428c224b52a549151204328a4aaa2d61ec32a6e146929452621854745482891210496844a62514a108516a568548549374745695528a494989625598a0b30b328a12c2d8732b49d8c52161324d87910224c4491a1bc5e88c80e69fac64e4a293b2b45e8489264b424a569aa1aa4c4528932544dcc52ac25a628629464644989b15e418524ab1491aa4485595a1223c8534850852ac2ad152622629c897a365183d86a9561e50b08d08a912254ab262499621432644c4a189b604b531c464b4821cab29a1c4a31192d446426ca35542323f8d54941125193b26e1c4c510b2b422420d3109295226c6a9550ca558aa9250ca4a88c97a2f2464b51550891534a45489ba3250c5711a5684a4d51b42a4c52440ca168a308516a438a68aa94915a9d98e54c136a48891525585597a5898614d276264899621ac8d90b1361cc4f821c589862724944d8851624a4358890c65188f10618e498948a324e4a8589321125284393e4681ec8308d30cc50c31465485190b2bc4e4638b5a7e46d1904544295f2c45488728c49942056d5f10e534478992a646ca31264ecb11522bc9734511)
(br 105
(br 137
(k 6 17 0x1492d5412c657c9e85495556c6a489515270a914649cbd8bd4fd110a898a948c9434a58948adad28696507b2bc4454948413e52d4d2764aca925e284689192b4485150bd19a2c468a4a4b44c943)
(br 153
(k 8 23 0x8f18e32c4ec7494a569863a54909f2bc65a42074aca47ca9244524484e91c42bc4f8cb5445e84bcbd22a574579211862cc1a47496a32d19181276908b52a42a4911662f42965e8b5464a289d9495446590216ab8874854aca47c578b31611d28c88c9222f465a820bd30c598cb1ba315292623aa32c32c57c8715252c61a7615a16132d216a42c24face1212329f85aace53c27cad46c59ca482d4cb1d52f0c08c2748b8931494c943404b95d464214a93028d9250ae89baa28c98132c244ad0cb51432c5a95d0e22a4c90cb1451520872155131c1849b12e52ce9434669390a489b2962ce52421d1932c318af08746c35a65a7686939484464b391b1bf0aaacab39d224224890afa1969284644394d4354117a3349ca2a5888e9322846892d)
(k 10 27 0x1271452ac4ac13f4ad1555428a55a866393727a27a5145445498e8d849cb134449c454559452d44b99688846ca2a2224466a820a298e88a4a24e9893513b17a454659490a911515610a598d115e32d1b13a2d46b13b2222b8888fe24c539470b50a931d2713728e32d6919a8c828a5a93f3a4519912ea4bc4a8cd296464a08d147c9f8ad2d247cb095b2862845291b444688992622745a8cd2ba5448c92747423d2b1567487489e27647462aea1ac27e639452c2474b190e28e5189519a52cb395b17d0fa51448a7a28a92874823ce92d44a89d14a2f4669411a28a94f26246c8f9494b42f452d1528a4b4234e91a22448f8cd4a464813f2ac1cc9f14a13e8a84f91b114938a2a821a4b51811565b44b91528a28c5389115224cc70ad345110558ad4451d29e4c48ca42192162a486585e8b53252f0b546413a5244657915a624ba996a880d6a890a224568659924888c8b11564eca89524a430631ca916a0bd524595454bc1e42ce8c9832442ac19d5b14e5a87d01ac8518a28a519562f44d95258a220ad16d214a9a324fc9e8952aa3149a9252822c26c44f5850fa54545065a3211d32c348aea324c4c90cb49c3989d90a15a19caf09899623cbd2d42763e88c9750fa604b488928a288195316149d13b10a13b11e8c8ae28c1a12f5191ac21c4f94e56c2acaf2a421c3c82142d4428ce8c87d2c42c49795a1625e898b123144c5690aaa7e2329b8a332213f4649dace2b459c574a893f15abb91d1469e89b8aea7a978a88588e22b58112f14631456ad2548574b52d21372a49da822ba9887d2240b52fed493b2a69e84394615a2c5270d496527e549534bc10e3145fcb52a43eb12a2a222b61512b4544b116a6382345288f2d44da761112d4690571dc649d28d8524ae9610b26582d4cb15a0a5595190cb1e52f06315d32c4b9275e418a31c9303a8b518aa6a924ec559520c32a4136549494bc8912f0f22a43b8af11e488628629962a4b4829456a768c8518ad0c61ec8c8b507b19caf46c1f44ecb518a276a286913b292b285386a4b38f60ea9f93b1520a94fc8f2bc59cc193b4dc2545a8d28d82a8b292a4982f656cad24d2f0ad12a30a8d859b2a2c24ec5353f14b46d6515b4dc654b2a4e12a3152f0a6a764649496126e1369e8534954fca4aea14d64c9d9971660f256827b0656d4508712226c5596a6599207907d112524a683c952589693225283c8488c32241121dca90b126cbc8913323883c99625e25e4d92727e584a30c32b4b50b5169294650448558e227c3c8ad08923cb51263a9290c8823d4122429c4f96a13e0d6558a6252388a295a5489388d9522b6949220db96a49ca90516442a5930ab5a5493151108898e1f44f88110e2544e8349922924993b14952c5284993b09f2d4a90b532ce948416aa4824d492a414153c93a9a14a5353f1415849a8811610be99658843843afa59ccaaca23e408bd4bc2b48906b23c2f4578a71461662bc5a83f86732c1f4bd2c4c0a368c92512f0854fc5a91f12f0b14fc908a48e26580d2b096a9a9d20bd2a5294550d09d91117a1fc2f51523e24c66a323246892923a4b4908a728e49d39)))
(br 102
(k 9 21 0x6fc7b14730ea596623c398b90b94ad3f1262924b40595471fd4b2c6599aa2ce4f85093211a5284f9522b68f85097224ca312f0f22d42bc14e988af17215b2ce9891f26c52c2196717250c7b13d4bcc70d54cc4c46a9666482f4488b558c171234b198e2d9ab3264cccb0d519650ca104d9922cca904991a20c579a216123e4bc9a99618e64a821192626388c8284891324f48cac26597b29612639834499274a289984d8b116615e64ac22a46385cd4d4642a42ccc91734653d35415e324c750c15e4d89d049a32254d50af2cc15e4189932c68a7290831cb90d54cc58c2754f15e4dc29e999aa19c2666598e5ed1911952c31c7b1a28a88c8285192f4968c70a5484234850508114cb8c6a793725a1d571098a4a4bc1d43da325e9920652845e8e22326a825a5e9929c8091464bd19c639622a41ec464af17a0b314f23257ae20fa4644649890a5e9252f49089f11a18ca10b517a388579211d4484215314b4c904197a6889b84dcbd325390c93066a808cb1e418ce284bd02e8f65785b2c4284a926c1a2c0821c0c6b18ce5e85a86898e2a49995e8c91d0af48448419290a62b282a459cb517a494509922bc68a5a4c826453c4c96225d2106396214a9b8b19426049884386389715e634c39752c29baee5fc06116259b3616d4f2a68c858c1e5374644f8af29e5149697217a5c44dcb9163264a997f4e40bd4b4509a913d66531136099484b159ccb46d0b05ea961ed27)
(br 99
(br 138
(k 9 22 0x10a3544b408d4e4b125e254ad28616225e8c99650432d21018c5a9626051911a374489aa0558b15ed7715e604b694b266928156bb9525b45b4cb030a43a3250cb39965ca3609595f23a4baea51c6185c8a6aea2b5870af2ea559210b915a4b52f08eaf25a826c5a8ad18328a46a6e26e55a3688a1630647c999461529482a24fc2a575524d516924c448af1492b4514cb0b11214cc9f97714d49cb1354a08164a915ab0887059c938a3594b117a8d8a088596260424d214bc3543549791b2c44859530238854858a825c4348588fa48456995302448a591b11b2b4b90184a50832d4294691722acb11271723898132d1924a141051484d515132d2904bcb115a17a1625b4a592732c2acaf46c5852111b15654a322ca5a4d52d6494949228689f94916a1226a8a491a26608d2153f25e58823c4e8950ab1dcb116625c5b48d0b13545c9960a192b2c5510cb49c0ae2cc8d05720c2348712b2d4548a29569f86585714e3381fd3f46d1105a92a4752d00831b46554511172234ba92d1aa4cc2349d24ce91c205888922249459d1b15a55824cab2428c92f42cd1)
(br 141
(k 10 27 0xb62ba1525985494b2ea3a44d14b09a278a585394b0fe26aee29e28c5b15c8e96511a1ec12a4c8d216ca589c9aa23c5193359c9789724e9689d8ee10e8c9832b604193d2a43d8b34b42cd1912d6acc18ab2b61025384653d14e4e49aae61929d90a2662323f95b25212956c2547f1d221d7725e5045887b14e5e85493b2865dc9f95d24e24e538568a724e2b8538b62ee50c2b8a729e49dab09b94360c9d9632a663cc397729e65c2d8571bc2b45398318c2c42f0b512d234b30b9a6e15c60d670b3b0aa78a794e5749c92d1aa50c939562aa1521524b9394dca786317716a5986f0ae21c938a72ce3f92f136888988990429328c85cd191ba5e4b095b0bd5543a91d2a44bc90875324c39251510569192a51108896a1e4990994c428a5e9929b8d102a4a1a2256c9a9252ee1523249a94128a444bd262475372964843b956064a5e4453d26250d2d04ba62254b98a910e2c48c8604688a91aa21498a5a9080851bd792d2a194d04296a98842ac62a29b88715325c10e8e95229ab9a2226244496888952262648ad2f410e1564cc4c88913a4c4488c92f43ca32474545211a22621ba4c81b47b132242429562945a89089095621ca917a968554b6aa2344156548bc9191192a4468ab2645dca89225b42251d4f42ac4f4b512ea68ae8a6a5a98a224dace11904892e214558a89452d5112629b99125a52c9085b498a2212e5c8ae8851524a82ad1113c1ecc90548ad4444b88517252c648ba2c42a40894c4c91ba969114845dc1ed432aa5349993519228690ae6b388c846869d5d09760498ace15565446a6e888b2a9a979668580c9272464ae8a963c1989526d0b16628caf04d4c295d58c9e95b1190274852ba2ba4885ca72a89652c2bb94d2aa5049a84ba4a222a291d28656d3704789758ca1a621226045442244b4b929a5a45b53725c3085a8ad09b95109104a9e87914c971511844a9328888e93a16a5888559c0a516aae98112e10e98ace2c68ca428599608f2f42acad11a29420cb11411f42e42c428c5c8b132250415432a32a88e11923a49708923227a254978418ab3a593089604468e12141569d93d1674c4a288d1512e44653f25e50464a9648844407d2ad191964c4b1112488b91923852705e8b9145444911c2324544e95a4131067464558952c4c284b833a325688918a5a454488972488c91c2ae8a88554594aa8a55449aa322bcb12d25143a4bd0cb2e426428cb94c426c349193247093a17a20c6a820c43a2259c4442c53742c2b82988c8544b114c15c9b4445eb2e56cab0ab10e2d68586aa3210a568af2cc2d25e9922e410e49c9799729e8893328c7084956923a51412a3f8ab1632ce2b8a74445153b1190835041f86f25e5e8b3946749521622e41664382996219c4b8438c623c15a9e8fe4bd1101c4ab14e8890627621c2a4a5966282558973a415c59860c41a2255ae602a51115cab1d21663f95b16c4447704b85b0c6748c92625e84c425455a6e8892f42c2229e94b04c84c8721951125e5b4a5842c3fa225e94121c0d25492a2441e4c926c1363c8b12bc222111167574cd94b0ec872640be26e33a32514b111125452cae8888ad2b652d6712a2229787924e5c9965a88584fc529322a5511513a41525586f1063a56705045dd4f184b993d26e58cb30962942c453d3d2144f4324b50c2294428349524d8748b116c0b6588a90c255a762a21569d8a31dc0fe16660cad8c229c7b05713c3242649b96628c15cb118c26c558a352c5490b2bc58c29459c3e88f2648c8c0a7e588971c26582964c9969785a9810a8a6e584978c1ace53ca90d55744b81d2428c56146a8a929c0cb264b518a14a548e10b32c426cd51fc514a694142d114850d)
(br 143
(k 0 0 0x0)
(br 156
(k 7 23 0xb128a5946a8d10ab2bc0ccb5065b262d4991933242cc092498b1a926a85988f2bc2b54309d03324c5986715e4c8c98b98558af3025158714558cb107925c70996af832493262332a48cb4bd0b2ce4ec049a86af82bd5f32d0b2ce5249d92727e8e89e8184794f4dd88f166b18628d532c51abe4bc9d96726e0a71262bc515a957cb394750c09b2d55f1064ec9b96719c9393f445212a24a49292d)
(k 10 30 0x49c49c3a545074a4224e5a8d515575025d2727a594b513d214c0a4ea78ca5b4b09550b23143c93d13b2b5451272a42a49385767d510cb13727a32c95a42b186715e5751107b0315492c29e8baaca13d30c8f061a7a338a284ac855952f58c2c6b295a015a254790531565a97d64d3d0d3a7a4796158c3d92b25e888b382b479166afa86286302af83146a8930f6a18ad2ee2d511232222339632825782451106a98b2fa5856328611158d6725eae8d5b4a0b558c58cb111159d810889672c20b55259758cc08af8b550c2d455a8e4ad9305f1632c5451c265a160b192f42cb293b24e90a6a0a194507b51cb38629470991e47096112e6586898153459cb295f58c5a52f42c9d94924e909114c412a93a5206054713d1fc4b8bbb0653493a420da2d442947514538934440ab15d111664a4538c3126549352ba9f8548584ae95129e63c4d9472b65946581522be585794446496750c3383daca1431c2af9470895844b862a2265a161d2a4b0e908222af9692a259ca7a4251c498af3165ac6593b4fc8ca3a13b4457b04bc2be2652f2ce286568b3ac258d4929a858a395e3a45193b19690a964942748c8588a88a696a8c99609d534ad02ea8c96a589aa08c9964e8c31aa94827a5acab544146a896223c9795225e25e6a9923845241ec04a588d52ac4a88c986156b392214627e5881c4a351c9d86f05330c3143b0a316c4789b2a42542d6299565a85aa5e28e0fe4bcb512665a2209330aaf95d1492624f5472ce0b532419255a762bc858b313f29632e524b3a4e4f4cb0c910e54a9a38410b2d42ac499620b24644b8a21f4cb1c2324548732642b4628504cb534548dd1c25185989e842c672a419c9d94d3243242a4852ad93057879324428911ec30c488a923c15630ca91262bc2149128c1610f6a48af0a74ec499562cc24c6711e2b649c1955d296519620a5214938a69191315844a8910912624c96225ccb3541d4438991962962fa6596229a5142d819aca28cad94b0bea3265ac60d524c2754b32428e659930b324cd48498f61d4b3a7e9785999311d0f6126518518d28f6a3956169244cb0b696212e12ebe9932442240f2bc999244574992d415a0a25a93224c6a8a49623085585590b64c730b50a5264478a315a3543c8598599565890a1222ba224b52d2c08e1026c5596a5f5932d21262ad3728228a504a30b34ec42c8f0a0a1697952b18658a396a25c0ec24451126354ab09130c4fc4991230262c378c33364eca949c326bc8a310b1464fc990d225ccd84f55d13725ccb0ab52494855912384112558a0a8e1fc858ad11e54b0e8882d4851222544e86ad854442d53b099276648cb13b24c24458c4293b2644a81ed3b2b44fd1d35416624d3b12e56c27ed591d2b624cab2a4e94850d11912227a32c8c84656d14959cad94f4bca68a30a08e1232658dd19213630c534cb1a711e2bcc916328e859aa19212642c26d493564fca91632c4a582c51932d2f4341674eca914674a425142ca534384324d54352128a5ac74a6221a0870f25a58525e2a45696510d30c578a494d3362a4524ad2ca2bd0b484b58e911906186188313227820da72cd210f2868989962c4749aa5a8868a5a169a80c915290941354c4a1a1369796b0a93a4578a8a321aa85a3a0908599921e46589135456a1a196b58e928a949254cc03c8dd324628cb354688a31d29082d42ad2b3a44a8c52ce2ce27a65a1627ab094f1725549897b44429690a5e13d04c9452620c0abe6a8995dd0b2a259ca5b0e53c9788f484658a31ab3a415f1922be88a161fca7b0e52c51b3e4fcbda864952d)))))
(k 8 19 0x2161aa11942d2f2ce28cb91494845240fe8c96712a658a32c442d13030c9f82c94a5496d2fe51444a92127534438ab28a6589125e27ea496d2a22c4318a58a52acd51a92b48d8a68870e216324e3394a2accb0439964885aca323632c4fca0a96156b39728ca1a08d88d9aa2bca5a32374aa94118685816906a2b533484d526e5ad490cb2e442d131465085c49089f2a22c44d47f13304da6632d632a26aa1a2842264b8979964cd4b25a0899aa5a49ca3e2262e4a888690aa485c9424b4a314949c8d9d205c8ab4fca29d21969393715e0a6ace574b899604ba5e659435e4b0a361726a8c344444414230d194bc2143898128a58949058a326589508552c42d392265e8e1)))))
(br 116
(br 108
(k 10 22 0x14a9b9450b91a62d66093f0511fc0b927ca2ac65851f4a414f2943b464294a90ba8da6355909f172614568b72b28482625fd0955cb0863a9e294aa8b510909f2953723e2365fc8f9374649f890849d215fc9f94f1511214ec99a6e10629e5fd7d14f24e8d8be8be13e6388d8d13364cca0a6e8c8a094f56c49c469352e53d2f44ac1365b94d1cc4f46526a13d2dc3e91926a9489a94526427d1b1722325449a8a28c49651452c447d294f4650790792dc3e90226e13e5b8a89622d42d54553406d20cb707b126698a92e434c68a365285288d9114f4688498b12e46390a14647c564b713e26418534cb116e2e42c45a9a2528464a52521a66885b9029b82ca824e85a826c9f13232c639a65ec9a92a27e17209d26d7b18e4b8b526a13a5b8a28de26abf89a92b4dcb38be868a6e1bc5ad1f0f6af895888abe1cc3d91f1364f8b195f09f46d1915f04f94113a3c89b4654f2f52510908ca525a8929452f25ccb095b2aa51d7d0a49092342351924a3685a89a91aa788c9116741ec514b126a8f85b8c10ac9a627ea295f23e5a94f0c111a2945b90232c4ac4f92531d4d06d1472dc9a8cb0b53042dc588d32e4b081728894a5348d18e9e84cd3f12927caf84f8e61a6a785ba8a1214f4d69652522c4b908d93e4249992931c2e51f2b51509394a2b437846887136a085b14a1a446841a2a8f89485e13c4fc469091022747f08d1bcb7026d5124e4dd3f16e4846397a24c4554f0ad23e282294b31725083453f11a4244454f1252f58f0529660634fc3c85f2dc4951f08d0f6378a112624ea7afe24208d595111892429e8b0a6a47c625151592844557709b90626eb2a4aaf8a8837a224d45091508348411aad84d95120c5251509fa6a455654244fc2e4a113647d2509090920c4853d0b74942dca315a2849908489b15a53c948ea2943e93d132136a28a7a2a09b20d251e49f09915226e4fc4dca51fc49c5f0de0732654f17b47c2655f12914a4683289b2f446caf91f17226ccb929046a822828d9290baa52235611374853515f0febd846d2949c9f01945708d4a53f13e0feb18658f21364ac732125b96a6684d8a294e2d4514b126a2b4a0818d35304dd)
(br 132
(br 138
(br 134
(k 9 22 0x2d2a888115a0f65a83f8ab96e2e42963f8ab1721524ba9a34c4e8c705ad351572dc1eca589b2562495530452413e53dd11664bc409a1157645352a415a5953534c930b398242829ebc9493052d0b72ae5a91a15a2925343897110227426a31c9f03fa7e5b9821826991a1d4668ba07f1821829689a9264688512a027cc14d4969930ea544598b52345b95a32c165234c125a6984993a3346909f99625c08d5c55555c55ca310a17131d4904b93a17e4982f69fa9225e4ac9fb0246869155214659822926992d4ccb38930be1d49295108d08d24cb71721332b6a389728a28e24c2352b236ab98e27e31c4fcbf13f18e2d95f14627ea7a920ee2e4608b725411a5b89298e05192b51c4acc16249994b29e3b86392696846d4f34c274558d31a434ccb05f8b30b65488f12629c4b8aa8c1274518b9196152698952156506592f28ed582590a70432cabafe2349696a0af8928c751c644c0aaa53d6523252c51c9faa2468aba9a29a65afa588a884b84ac13cab1062fc5a95216aa8897a3263855c658febf84647746c53cd30691a61dc498b318e5185b9572b4b11022a266ab227e4bc0d2a492d08c90a15226d2d2c45989f9965a8ad07719628c499721625f85188c8d0a5a162a494d11a32ca916a6045256126a1264d42a4658418cb19444a7e1965aaa21625698e2042a249824d5132c96881334d5)
(k 10 21 0x658b30b91271fc475452364f84f88d29c2a48885192747453d452dc24e24e8e88888f2343f95216112d2b4a927c5f9260ad2ac478598b546c5c96216112d2d4a89520fe4cccb0b528c6682a4cd14f6048117e6a81628d9615242cc25d452c24a91306d16e2c48984445593e4696a0972c4a89aa05582b86b27d491aa20430a88943254658ea4cc4e813652c815844797d1fc2846aa266685a945236355250cb16a2b45f85599a22213a5594b2dc196aa94f4741563984f94625cb91110bf2c57d0a88fe2e46682ad510598feb09962044b4b13542221726a8609623354946ca94fc514698ad0753045144a96a33449c55c2b47514ea48548c120455d432e4be811955cc127c5f85aa5e334ad93f46c59ca89aa9a8408659aa474a48512225c94516232c57cb50fe2044a82a4b919a4f85497e162354524b504fafa668e61524d44754515b584c155c23a26aab99a1526a8b10aba6a2c4c114b162354b515b29629225ccfabebb856c3553512aabace11155d4728c59413a5c9111622cc2e4b515f15f584cd0b105b1ccc155d8704f95f0fe2fa2fcb09456fd5707f5ac47af615f2a45a89515a2ac30432d7d4742c4b90b94442922e5475841525a8cd3553f14514325a15aa4865a8a8e96718725e9a91111131e5f4a2a8e69a560a12b44091103d95a44811a398d32b4938831fc53c3fa361521fccb018475304668cb2221065c8609124a8a71610235672a52b0889524d4599961ec538474a9054a6a28d2b0655342a51104d52b4bc3f96626a4744397e256b58598598892fc7b0752226599a0a14acb888ea924d420d1330493055ca7a568e93f2742b45483348d266a688eae213f2a4b8ab211d334568a7524284568a7093335350958932544f84695a12a448a7444ab15114923450829c9593e888234b0a5a4488894914929c9781fc8d14e4d49f14232d4d13a5a85acd32921124189711a112bd95b05f2924bca795636e332286a790e272af8c3856d5f11a4759936add8afb1625e53cb328a958cb96712d2ce9291318556c5642a455afa2ca2aa54aa21522048d15f47424a96a869584952b2262ac6596d29a8c93a1250894fcb992a4651b1710f62ac8880bd49286c58a7a8a4644449694314f5244e9454ac9f89f8a123a8d95a2e629e32d4913f4b4b289386ad7332c4646912c5a49697d29a23693942173524b383d8da46c1fc548d34acbea2225653c8d91a5a962162196489512ae4b41626589f11a24cbd87b23612630aaba56196cc858a5a368ab84cccb14616a4f88d03f2ac8da7e12d4ad7b05b59c0974ac611222c4932a424c24d2b20410628627e55d5f17e49c9713e25a499622da46829c8d162408409693224b45aac229a32c915242a25484999a1965a9a10fe20535354c7))
(br 153
(k 10 25 0x9e23617cb517234c4349891e2dc6087f00fc60ab613d2f0fe23c305af09287ec5af64dc28c16abd93634c608b916317b2f4aba362dc26c6b2b62ac65afe2bedb84d87311d46c50a9e19646c5c8d31822dc32c8d94f0e65e846c9795b10e2647314634c3b0d50714942f53512f1324451b05a97a12e608cb0cb57c5ba1a4dace06a92f1bc3392732ccd97b06a4ab2a24952f56c2acbd8be1374648f0b51aa3f8658a924e18c5187353c2645e8a31568d98e05b56ca384d854825d0d24a658ad2f61aa09c9b4bc4d59f0be19630e67c868764781da961a625e4b84ba1a18251abe2fd6709b0468e625c69a5e25e19a4d91e0929a6979b72ce28d9f09b12c172346608bd1360a356d6716c4bdab57c25e6988f1ac26cbf1675ac63073052c971671bc399521963f97a2fc2a4d314629e1575ac6b0d326c5595a3b849d2f12f14e6a8c10fa12e5c87f12a12e66897855125334a108f0833545e86990203c97a3788e8fe4b8668d5254608334a912e5c89b84b97a50abe19a316a7810c9a99a26a5e97e24219ac48d307919a28a5e3164dc9712117e21a978d1224ab31c9327e08d8af98e928639aa50567068acebd94525a23a11d2845b8cb4dc32d411510bf4dcbd2c25142f4689651412a40fd573545952d0cb05ea4a8d91d25aa7a7e24a59c31cd54c418e8e8991aa8c896831c65865a7e8ea6e24ea09850bd534b28b50cb465210cb0930bf0ec9f88c83a9252a4c7474474850430a931c1962acc70c724c5ba3a152568d1146126608ee0ab1d45b8c15342dc5a8cd1a42dc5f8cd097304810d11724946385b9822d48d0399193442dc4d8d11044282099a11a3087f10207e1bc668b727e1fcc10a881084d8c223444a822156510216e60840a4a5497a1360c23444d9410a924a65c772f40bd2ac4d95b59456af6161504b70996252d4349d0bd2ca2d4518b717232c4945aa6e30453453446d2506a94f2d4469525e85584d9aa30469a5a25a3ba920bd2926a9551463048104f0495452d48d8d54fc3b92a2b4494aaa3a09d3544645f97a2b4a685f8d52ac13720d1b2f62ad1d1490bf2a4afa5a6389793f23a2e263823cbd23a5551b0bd5145681a5491492f4499aa16e28a9f94f26257d2d1492ce26c8d85f15a699a213616a0488892aca92fc5b89b09b66c65a7e0929491aa2f4a94fd1b057c6b16b2a46b37668ca885326ed599b05e95261cab96b26e6251b4fc1dc9b15156c4992e15626c8d87728ca58a592f0a39a920c4089b4fc5682a4bd46c2d47f17f0b546cbf17f57d7b1510a8a9e52424a5f8cb16e65caf87f4fc073495892be9795216abd8524b528db705ab2606b1fcb725e608474830bf59425d4b0548e62d8b705a90a524a30bd17e4d89316530465ace0a094529a32c5f09e52d2f0bf4dc59c96a9e2f63f82783597e5ec568ee698a784198b1dc46c8c8631725e8a3a5a09e46d5b12632cc7434b1)
(k 10 24 0x2323d8a1a5a16a09691a638d32ac8da9229a2f431c88a5a68890a8a2920f65ecc714b2f641885122272464a795607b2f6638ad10a2ac9d1212cc48446cc7152075121544ac889534a297a2429696a15231c2cd2128c24c5e972051af61564b4c752413cbd054a4259846cb518eb39a26a81aa4bca919321459a360b31565a91b2be59d4b0a916e2e459946282608c989795663a1a16a13f2f49f8a92325e89fa9256448a369293717249c1d4b699327e5e92d4944b55512a0bd1ec56ca1a5a13f30e5ed2d2ac15221c599434b52b236c080bf4947b1562ce8d892a925ea7227e15f52454a5aa692731c28456c31cb505f96a9f97a2cc2855513f0af98e96a5613f18e928ab10a534a924e4e89b91b28c4944b48c84d9a25e93951417a1fd250b512e16a938b6a36a485a4b559c4889516615f4b52b0d107f2a45991b24e4e85489f88f2a4af9270be1fcb54b4498771022cc5c94629e17a558a4a864fc9583fabe0fe9c85eb2632655cb191b2728c8a4a4e639aa07f4ac5f93f30407324e50d2d32663885296514ad15509597a59c9696a59456c2d457c4d92e53c7f0c74bc4b4519450973444acc716e478a58c72fca90bd0d525a2dc9286aa82a589b0bf29628d2b18e9f89296731e1452920ea429253120feab952e489b46c4ac16a478c74640bf2ac47952bd84ba7e29631cbdabe3120d14b4a491e4642f9460a34fcb19362322ca524a912e6243045f8972151b0a929e5bb268686389788889e2fc8d9372d4a2853c2d4bf4b52b34c31e5cca4846cd529a03f97a46c659aa2fd3f6ac46c9f949704888a6a4e34ca913f12e4683694611a0da6a8a911b07f4fc52ca293713f2ca29c8994b11b2ac8d11b19d355691675652522249cbd051cd528a5f53f5340cb1b4d5222235552d4152468cb14715b1492ac4b97e614a78b89452b25952b07b1654ad192625e80f64ac8d2325e93a24a32c4e42a49c97a958b2ace054a5649c9f93aaa846c5e965122be925524494514bd1f429c4e4cb2b6a69aa6383b83097a56823d4714124ac09190568e6d28274bd07f5244684687b2565f81955724c9719613e24a2362cc8d1491ccbf13617e558cb4fd650bf7341fc5585a01b8ca4943a89f0750ca3f97a3444992e17a093234970973542fc4b1475ecb188e0972f43f88f17e32c4948d12630832c24d471fc8da9613a1f46a825c7f17e3b84984b97a356ad85ea36524610990da5d48d08332cc703f9265195214928a9b9651966984689f89fa962ae9b8a5ae236a51d4104b88f12c1fc5348d4fc12e3d94b2fc4fb565e8a494617a2fc4f94f256504ab8d232cb54355123a588cd)))
(br 134
(br 105
(br 138
(k 9 23 0x5e42e4468ae2f2648a516246c5e46b65c17b4ec55987196196bfa9216eb28a4aee2ca648196bfb12595212be1623249eace4d44ec65a5299846c2c6a495f65c4857f4cca89590cb266c3b0630628a4f45254d26a4a53325a564a892b5ac65ca292925a2a2b68a4a769284a85fcad2b615a9985caa29d859449aa2204850d18589725687716524d8f040a762a814634a761f44d8ab10a2c4ad29c204430aa13413c5b0a8a762c47f0b491a3b827cb50a22dc529791025a4ac94d0e23242b4b11d419c2ee998fe49a9223216a16d49175042a9299945594ca842afa069524c9058a765949fab22923ba361820ee1d4539a30b52140a72046906f1dc214b12b5491264ac6b13f24a4cd9f021d592c49996913514e11ead969292568304b295a296b093316356cb6a522b20b55659f3242a829cd9ab25a4ca8c12a25f51b4b54f0cb0639a324c9f9970cb59d330b14b42342423694a205950b110242818e2d52d2c44b53353c4b5254bc6b45a81f5514fc2a4524c12a24d54d05bac25c45c89f8a4a9a609510a90ad53d6503d8d65a94a16a5442a25aa6aac8a68710b52942acb90999026094e1020c63043044f29c228998c11844cd192b219a304710952d4c914f0a55452508114529c4eca4a4a0b753d9f05392e1f440af606e1922ac25d654fc3195b34657c2b6a4af60ee2b631ae24653312b0c61b4b52c51f)
(k 10 23 0xd12745d5572920b5444a48cb4dc2c655cd124c52c3989729c4ec9485294e4fc2755f4f497856cb115b50458c292a09625654f1494fc4fccb15b14153ca709729632466abe2fe88824ac59492ae63cb12ca44429eb2abe4d5510245492d424c0e636ad64ec24d4b53c5b4d1049a92c58a58ba97955c4b8ab9a229ebbab61820c753c731572ee32cdaa9625ca74a428a4e88512a0ae62d412922a216a54925564494274d125c1772b6a785aaae5ed4123424aac94929eb18c78abb362ac2b53f19656d290949263444a4c114e32c558b50cd2dd350d124a0b71f49514e1a23086d06d2825a9928fa5a1750c1594564595414b54f14f59c2d253a6e1372144d8cd4ec162a29214443b8588b54fc5044ec2144eca753cad96713d27624ab2937524504a78d11dc2ca9b89f8da505570c5a82969620b54dc29c9fa82889355451b0d109d14e2425688d2d2648b90c930423e9f81a49d1269094a1222942452531a304b107762c0ea4ea3a15a11a488ab12a12225a469621e45285383191118e199222589412d4558658eea891d09b17232c638b513f18e2fc4fd3b2c431ca71512ad450b504fcad0d6204912aa474b15d42342a2b29112c4658954b48504ba3e2ca1f4b11a2294855445449304baa2658a2a765d428a58a5a09f962a2868aa21e82148e88d1a2b28812ea324b492512a308b52742b414ea28972ea2542746d14f14f4b4b393731c5f9622dc4b4c912f16218e5596a278474ad485a515f05945895ab39bb2da494ad86b53ce582b54f2a2db8abb3e15f29e3bafe196978ddaf6a5829423c8d27410edb84795632c8896e06f5341bd4116911a8e846a2203b1bca5102498498c727e2ac2dc8915c23412a4ec93474929352222d4448c20810ee47c9693a24c14f23e21c97ab6d18c63581bc2796e126638b916a2fc47c891d40ee4b54f33e5fcbd80d6d2afe2044ba7e6dc5dccfaa2189544a0ace29e9b843810a4451b16a4b53f1ac5b98b2f64ec1d89b2fc1dc318bf0bf2051f29658824c6308d16eb384998e539521634b44d8cb2fe1dc32d670ab23caf8afa6e1265f8162af8bf31cbda961562ce2586b102a784e864a5a2fc608cb47c26c6882d60f92f66c6b0b146c2e4559969f8688609512945a84694133252c1dc488d15946086389b91f4fc4fd2f29e57c4bd715144bd2d06b2d45c4a88b525aa496209328a5a4559850ad1d5412042945883b84998ea8855836aa25a85a965126ba96925a8882045897e3051d21431c8882345aaa2584a49550d12744a8316a891f25e2d49d18ea086d0b50daba8a0895304b10484b95548109d982494658a09628e82b55125a25a588c116a9480eeb292d0b10daaa896ad22347507d17b18ecd96704319c444d12d40aa3f92d2ea4a4b291f304c918423a232a088e86f0431d4928950fa5b89b27447c2148d23a528208910c10de31c928d14744080ecc11725292609316a5ed1f4441263194f18e5380771ad1b21c4b83b13628a10a4452d14a2784d92a13f1563596a58952c085b82a45b85a43c845594a525a9f89f9924e85b91f1922ada309b13a2dc26cab02d86d47cc95ec2dc5f86b18c13a96a5205b12f55cad1572a41a45f97f0be23c9b95f1574bcbbace2ce36e1b93723e2ceab84e04e4b84a8fe0374bc4a8635ec9333533))
(br 102
(k 9 26 0x17f2825b93f18e9484b8548a894b0a932c970978b2a3a4b8c926c24cb727425c630a90935444d9462ca32c51c932be18c7f05196e26c9fa520fe2a22745f84992e2f4a9252224c74cc4f4b50bd0de21ca787d0bd29e3447111e3245f9350bf1fc5a8ad31c5b89b0b609b296a38630bf31c7304aa8e3446394699815257cc717e26c3244f4cc55c7f13e4b8a782d89b4cc8904a992133594bd2b29f89a84d4950d52cc5589f2962ae5b853c691362747f0a4aae2649328c0b5224b709a09a3f8ab22232c4da7e0a396e4d43f94f2929fa6629e2a23f8ab27e274c74a41454d4b6ab612cbd89b026a2d56b1ac648649aa24c1ad5b58c2586aaf613e2d4688b65184e95632c1a2a384ca6a95828c1d4b709b2a41122646b36a9aad60951fc5a4bd112bd8519914ac3044b9962ad3f1612d209756ca293f16d1ac56a82654c48b582daf632c438931569a85b47f12f5ecc913f2b632c558933542d45f8a9156d1a668fa5a05f8452fe53c3489f9570a927ab2a5e5e98914a5c42c25ea3a24a64a668d852407528cb8aca5592f4d42e4549aa1fc3c91b14a3242946092108a1a44097114f2ee9484bc9b3242a53f0b90c22a4d50930572a4368a4a360d55ec7f09318c530ad1562a4c702047514412a94a5a1e41e4d51f53309305f8fe528b912a14617e2e4d5244b884da520a32943893a04526c114b70c264a4a276112648544694b40d22442d8fe484d51611928f827d1f11f224a593312e46c2d94a11b27c27c2947f16e1226a8d20e214427c690b72441a5290696045446a89a9689a8a89592929f93314a8f8598c73247503a83f9524d4d514a2dccb2d515)
(br 99
(k 10 26 0x20d512e21512ae99841a7e2b6a7a8256415654a3a2966482acbd1924f54704f4488a30fe18c55aa21c54f0852ae4ec5ea3216620ca918b2ce4f4a494508c956a785f0fe23d330214a94bca588f0fe4f5af13e538c084182225949f88f20ca5a8ea298113330451c55a5a2ea4cd5b09691a518439665482fc9994f514ac94b46413760c9287134e2185ac9f24a3f85714e4cccb81a264d8b20c68c7b166a3896a9615655d7701fd8f4dc51cbf32e52cad91e24a52ca48bf59c24a34a5f8fe28c4dc514ac9412746a9060d5504689971c42a4ab1450a91f4b512534a1822443e8cba4ac08972342fc2e6df8b0b46494689062ac999471772b2b383fb2ec9859a969f851c13c539661fc4791a514235190b608f2142d9461946a8ad83b9524fccb8aba6629c4f9560851ecb553d510a2a6e0bf1fc2eaa78b5234302428ab4dd511452b24b49792e5ed3d2c42f2af853a32604a588c88c86554b2ca51452d871a23262ce9da32af857cd52a4a092f29d4704ea5e25e2545b45e95f23a4e8b51aa5484bccb146d784994726e3f86aaa212e276418a31561c53f0548ab2324e94b2765f854824ca92a25587f27e4ec890a926e4bc8d84292f1aa8c88c9560963f94e9984e93f0fe2fc5685a9aa94a420b91d4559190a48a7a5a252244ad0515941a4612ac27ca917216a608928ab8b914e57d4f2662a21bca924c8d023646ada24caf99f0935cc5445b0ca1725fa9e07f1f4ad13a0fe0e24685652d08d4ec5b0852a41fc6918732cb508da7e17e2341225d48d1221f45390a24cafaca32ca498929aa88a8ae24a54708d949126468b28cb2525c44993b2b65eca283bab2525470a887d594c497d28a564a91c111aaf8fe13a97a4a2ca07d1dc4291a2daa48a7ae22aeafa6614f1464f485042a769985b08513b20cb516d1dc53c931968c96214e25a16aac848ad24855f053d4925246a66053a7617c9d058aaa5342d87727a4683496a8c8234b108d5c52532407b0b63f8552d21624892103d8fe56abe08d53c11a8d93f11b5dc5dd6b13f2924b5872ce57c32ca492d51c1fc3085f906ab96a1222d52554427a3024892157cc90b50ab0d59625a961564998a88aa6544cd2114d1692f2535510a764468521162489520b6a9e9d95f26611ea392f464d54542a44bc15aa885395614e6aa9e0931aab094f4cc25e28ae20ab92646982182234308c8971244c90cb08993b2924f8ac9aa296a7aa211ab88c90c9304b545535)
(k 10 22 0x2c46b0850b14b49b12a15247cab018d3b23e4186b19628e4d8468588b70d2658731aa0b14ecbf0f61964a83489526c2943548d19259a7e0ad2dc2353b27c7f16705ba7e13f51d3b13e12565d492be0f6a789f95926a969571fd4b03f12f6246242946b0cb1b44aa7e2cc6712f12d0a2a3e392a49475ecb3a664845245ec47d4919c5c4850a59aa2c464a5a29290aae2664bccb01858755cb592b24a4f45f8b9196a8855d512422c49d0528a39aa4cc851924d420c3693313d2c45354947c11a5893515296896a5208316c2f91312ab0842a420a91566044786d1d45449d32d3f25c019cb34b4690a947c2d9aa32447c0d0a6634a8e5aca79730b71ac6d0b727cb10308999526a8791362349a90a092184b48670f2162214a905496e1623487b13e23e5f8549252922e426c549575b4d55444a8a213e0b747ca4aa24b4648851c42a2ab858a665242c4c4ac62145fae213f4cc4ec59d9555c948998d515765442a92909460f636e0d29681a54f62c2b2a7b426a8b1a9215b2ceb5a6a5c425e3499215115116c4d89ea326a97119210a188544d51a4b12c28d85a894873129344428a927416e33ea893f4a4428a95040a552d4714728c4f92929c1fc2f4a907a4a4428a704e8930b293a3ba5e5445fc7f09b2fc23a65a7e4b80a0aceb6a5e4d97b2325445b94b0fe2fc2753f1cd3306909792e28e4749a9510978e61ac418318fe9994e14729cb30974fcbd14b16525c09e9793b2a252ca794e12e2d8a32942fc9f92d27c14f1fd3317d2ae969190595192825259351c6a42daa2b2659c4294b63411a2fc4da6656d8105146112e55541020c772fc51a660851f4a50bf27c1fc2fc9f2d41fca7544b146c2ae6494704e9468f89f05b0bf1fc498a7063234408549623e9550ca095234790d227ca307d46428c3f992a782dc538a905891a9f8fa1624b86e0bf2361ec498a70a494a2541fc8d28c7d07f3244511b14e298514c914f27424c8d1841621229693514e4f84f85193f1662c52929a19c5f87d14a3f827d3546c0972c48d07f2dc9509718911a2c4a314946cc92d446c16c4b8932946f193058a5e1265f89559c198409674ec2a41fc548bf2c49a8948cb17e484c94fc0fe0fa9d84a9362d53f2dc26c428a30951629686905f9365ec5b9263184647d0bf2c46588312e32428c930a35ec2365f8b91961f44909b0831fc5196e0832fd671194bc2a4274588cb4644a93518425c6f1dd33454c1))))
(br 96
(k 7 21 0x23e04fa5a1f5210c72be4bc90aae5e40f64fa4e26aaf83fa7e24eb583f96b2542e41fd292ccb50a718ec382dcb51f51503fa425245e91d26a4bc9fa8209f98e5aa8e09d27cab8a747c47cd1063c49d354b44e87f2569494727e454344939470fe9099a898d311946c47533)
(k 10 29 0xab0a1a525a93323a9689324a1515349e8a89625a8ab1260aa4699925a2fcba98e1dc4ac29c29ea48a495719c2d52b234a182d5434b45d52731c49c792c64a829cad00c4c716555d5133218e9696a27ab193e12d2a253c5196a1e45382e4a358c525272cc494256a78ce23a968a70ab8ab12d51cc7146292998abac65a89085a8cb5252707925a4ac638932b4a912b099ac6172939515249e94a09292d2c4649272542988904f8b10a32cc4a84da4e358588c931c0daa192b22431c9582acc705f4ad970d609f2e4588b33062244a9462b8a68a69624b45688927aa38b08c72be53c9e8954cc0b750c528b127a3292b1432a42fa5491e12a3989f0a4a86276b994f2d62b21225895f36a9593312520c2a493996638fe5aa7e8a89085f93d27e51458a66494bd067068a9a50494a4e4749280b30faa4a9e0d6b585528c1a42ac9393e4b86f0971565ac4f98e0b309f51454a4a25cb081424fa4a6395724e0f217f1940e64f8570a32cd2916513e4eca90a911a4782198e32d3f0c716e3396a05aa7e16aa48a915a4f88f1f44fcbd9571874ac5196327a49d211fc49cab96328628c95833e2054f17e27cc74949092602b9521522347517f24c2a4955249e85253f4853345402be49a8e9298e09f24a638ab4fc99a2a514948bd1a225290a5a66849c8e889262548a713d04fd3b1492ad332d627c5e499a4e56caa8a3a868a95a4b49585392911a2142b53d2642429694527ea089688e92715251c3e82a4b718e2fc93484429a222a2e4949371a29289b92d14317d4953f25213d29d2124e1622ac5688f058a7e27e6498e15f2a436a560572a43da421360ad65c7f1562c49f12911e19663a4e8a96a16a27c15a2ce9992d1566897b22a24e4b4909524992b13327a27c95a7e0b527c7f334d34444e82243341dc34c162a28529729985c96a28a55a2a474a912aa482a4171494b529e15a998b90e6a287712a1462f66995614a408a294f02d49f16e325450e62a29d8fe5ac16a4f91d2ac4ccb9335151a29fa220a318b1725aa2a958bd11d4d49ca3e13334d1908d0b309d3245892e1923980b0996479251fc5589da8a2e53f0de5485ccd51562e49f13b09d94525aaf850b3e5fd5726a0d63553f1491629294625a32d2f13f12e29aa58528a11aa9a97b06b27c9084f8f60a58fe0fe658a3354649661614b56b49c45445422a8c96d51c61cba9634e49ab1e22a286cfa5a4dc4549685ac9a91e1e429232ca732a2654b0d551c68b1e93824e58ca391e24e2592d2f65acad88a92716c454ab63daf0569250dfb0e4948d0971dc9384e8d515c52cabba60fe218bbb56061cb111a2b4acaa2354a696a0b6962544b562493a8e08d32c95b068a8992823453f02c44315b495151154b48e8a71569798e24216ea083f84fa82938c186b4544d455d155941434848aa52ad93f12d06a9522ac2969f86f2c659865a4e31d152225044a55b61c484408c71212749593217349c9594924c1614b5352ae524959155ac12d0b74fc23c5593f142af92f454b50c7274498a294d2724b459a82a8815228c3253f12a27e63a2a444a096a24c4c89d51c32413e57d150c94fd2b4940b724d2d13a4dcd133427e548b517a1fc5ac4495b1969a97b13f252ab8038a6a4eca327cab84d4bc9462d6ab9525a85194e8aa3e89822a16609f9669e947544b497d2ea15aaa869a8a254589330a72a5492d42a51d1331472da0972d44a8ab23a16a4f85a96223a13e324ad29d494540a72153d2f4c71a24b51124202b4648b90c929c5556d16224e4a98e2942d4b30faa4a224846a93124a46468a5205a87d1572b64f8a799213634d3d2668891d10a4b49b9311d4928bd1a2484cd13a4d51b)))))
(br 112
(br 114
(br 140
(k 9 21 0x8517628c998810bcaa650447aba15a2f22bc612baa2846885554514650af1724f42aa5c8ab93f15ea993d2b44c84e88f28c93823ca326acc8aaa521813049e8bd2ae57c55cafaba13a146be95d1cc274990519725680ea60aae4fc5697629293a8aa186188514a2bc2845b4ad15e15e388853325d86197e18a2749e8ad0fe15a618bf54c18a4c89d2e428a5f9491b22142b4c51ec2ec2ae2fc42a262e4ad0993448f0b90b90528b22157d0742fc24c5911e1985c8de15e4d98207706297e55881214a289b13f23c274629721861ec5fd4117f5153528d3908317a13215633aa4b262b4ae8a4b522f4579720cc2e4ae9423323a8b89471355b4aa95d1b94f49989995ea9a5e2fa2f4184ad16a09c8612fd571634fcc58be97a6281b45e9490fa6298b25e2d59913f2aec081342b4610b52fc3aaae0eea485197912e264568b509315a2645a8c21d49e823a95b024f41dd492bcc1057af22fe4fc5a89723c5f8ab15a57cd0811a7a5e85e8a31392bc4b9490bd1ccc50a317e2ae2fc9c91e2b411a2b42889a4f58107b2f4a151455c5089916a06d2fcc563c2f452430457cbd2d53f0bd24c9985aca19b71225fc4b8bb514b395e0d1a8ac095a94857862b3218459da10fa62c10a2843698a1d4578578a08ea3151d5f45148eada1452bc4b98f2b450499a5215a5e9729287124a1565d89e28c528d116a3045c85c8b518228c508c609b18c850ae97a49c5c95310628d7b0518c61ec3b1471dc0c11f42f4ab63c5db5e0ab2f45c8a3176cf82daaba92266ac8508ab973634468bd0bd5b5411492baa98524ab51c54c2ac51ae6604bb8a497a9ea5e59c186518b917f25c4d8bf9823f8294468f6292153285672ac54c214ab2f450c0a33456717a2acc7a925ac2b5530a3604c30a107b2ba07e618a98c34d5673562a651c9a94163d7f0a315d1dc23c3b9a514a1fc59ca3136428349532ed570b528a4f5272fd1b)
(k 10 23 0x50ca30559461469b95317255d3f25a1bc5ec9f97e1264e48f17a2522e45fc98ae61892d224b1e17e29a5653f2ce9685357d2a6ab8a19574ec5b45f5572764f5392b453424d7314d55c126aa95a4ec554bd14d5b45d49ca7a6089885155b29a9694327a5244d49ea6e2723522b69696d17c5e85255b1d4352a69454c454d9326e978968fe59c10a1f86f302292534ac9570c327a4e4a9ab667c6044e53d6fc2929e8de37ea1ace15b286969455fcbf46c5782ed570b692d2e499054d4d264d118a2a69e825ea2932a18978f60ee23ca992b0fe0b92561dd7d2bc29aab9275444aca2a5e59cad04d8af2eea48bd11e172ab98f1675fc5152f3050b0478bf4b40a32fc9eafa67d3926254418abe8428995249a855d7d2925ca7e0ab0ab28c4b4be94d5ecbf0ee1575ecc798523cb3b321520b9075162304489811a4bf15d4f54915a1572fc5eda527a58d590bb17e2b4508a917928c9ea726a83b85697a94863cad0ab9622b4244ab146c08a3afe3023d96d262c79b7027a924cc0fe948acb0265d63135286ab8a6ada29a6052d12d07f6053959cbf0c617617e2ae5585497a2e58f23c2fc568ab0de18c4383191e20c2ac3b8632ee21c16217eab8ee2b58f28d7b46c3062785e85256704f604988604ab272a397e21cbd85e8c61829bb1e1570da5ed8f1bc17e508fe15718d9f0bf0c351cab97710e5ec2f4bd91e09c2f25744f2525ecb58abac6292b393916309e13b1ebf85e8ee4d92f15e4ac05c8772d58f05258f26cc123c618bb01ec775245155707b68c1fc62b1e302b3abe2a255c548791724a4a297a1672ec3f8970a11dc958be0c6564a285ca565c49e8214ab5042ae95a922563981d8732b41566a855a8a2f4770c51824dc7b1492b21ccab8559622e46091e0772aec2854a7a27aa49060a14dc6a94512e2b45e856a5a3129e8bd92d6dc564548ee5da5e11e17a13728a5d91e2724a4ad1373152b0ad6dc25a62b1e28a4c8a48992d44bcab8932ee63c50d2930411e5dc9316a2ac9797231e5dc2ec7712f0ee20cab26ebd95e85a4a03197a13d492a60f609e16a2846326c4c41bc891425d8a363c2ae4497206363d9f0a48a92722925c82c5395c44e42e5495a4a10575492ecb69390892e41463b98a1529883188f1312ac3157f0c51eca10c1a924dd930891491dcc31246142ec28c30d6b1764485191ea483bada65c0632ed493461bca9ae61422f53d1d52f0a4862832972c288f14d5cc262a98892ec2a6a4a7a978be59c142519972e61bc9e87b13609e61831b3e1dc7f1bf1492ce3785736e0ab94625c3587317630c7715b14226c5d89ec78aba6614959d7f09b14107f5246044d30c302b3956a38a38428fe16a25c7b54c292b3a4e5f80afb0a2be4497335430d7f18f28d31173305570974849e95106518f23c37a7214718c1dc1126a8bb28c54aae57c278ab8772d2544ab0636dc5349c8618bb152abaa65fa264ac578478a895e57c9e8aea8a4cc1dca98c318a9c81d826d5709b4e58f05c9520b955c9c93324e57c54d3d24caf09b5fcc109b04d8ab9764f45a8a12722565c92563c8f1492ae1863f8a8af22a255d690c317c9c95357cd542d1d))
(br 108
(k 9 22 0x2365142b4618538f68882551157c54427a620ad0f688a5215a9a853967162584428ad2ae46d190be26a55c14f2b5354844853914f3044fd112d451ca79672be27259c8d95315757c9b89a94d0fea7a422664d53f18d07f46c17a8da424dc4fd390ad4d4b088da522a61a44686318665a7a0c78d66593712a27a1644a9460a34f55f0de2ea126a28b913d28c2047d2ce5654f01953d26e9f98f09ba7aa7aaa28a30caba422aa4857f444c503f8b384eabece8cea9e4fc2429ab1a26abe827545574c517a5350907f0a34fc112519920a33247b0952c435a5e8de0f613b18ca33142a426c951621923145d93209b21cad0cb9363d81fcbb09e1361522e47f17661a9e0a38791fcbb5fc1fc438b916226e6183247f30649cad8f607e12a278c50ae0ee58a9e518548519862ec5f05684491a5d83d98637a3609e29c9084e840a9e1e45e93d5542c46509f8aaca8ab89709e29a2a21f827a769f91b2540ee25424d3d4fc24c6f314c11530de14d26c428254a31721f85198a6087f0beaf821cad17a1762a45d8c30eeba95928c28c6b0f21763885684688518a5184d8f22783289ba8a3153d0791465ca7e17a176568de18605d4c118a538c30fc548b903e93656430c8528c2fa4d8c52aa9ea7e1bc9504a4b392a9fafe0f61bc41846982182518b957c132618908319466295f04292a194a906913f3243148d2b42a45688d2e47f14709511a04292a5184f49529cc30a32e45d83d97a9f82a53f63c37862abe2fa221861d42f84b8f64d4b3854d4755c18d370bb15310e5384b9463464684389609e10e5398616717228cc32a610e2485d8a31d421c4b0a32a6318fe2ee28e2547f06d21cb105c8a918c4e8be06515a21c1fc9929c4e84a972186588f69f858861946af8234bb10e29c6f32d0d)
(br 132
(br 84
(k 10 22 0x1210a11aa16a1429aa920ea2bc4495a978c7afa59c23a9cabe5157b18f53c1355049ba5e354b58cb28a8686a8d11495845252d14f435271ba15e2f2978b10ca2fd251672b22c49b92717e2724d4ae9814bc10a17abaa42244929452bd1b0af13553c18ca7a4e44d8711d0cb4346a88e90d2c2046946a49aa1211aa868a15d43551109faaa434ad224474b524a0a0a1a5e8f253caa90d30e21c5f83724e8e89f92f4940b6978913541d416cad17e518b510c196868869aa13a508284bd4945a8be17d04e92a9a84d2da194d515e2243e86a84a899524448be975316aaa3a0952d5250d525e694ae88d0d52ae2d5252f43442924793f4942f44fd255ac27e578a626e2fa9a94f2820fe6aa362ae46c990a09aa5182555713a5b84fcaf91b15e28d3513f504255491794dccb434b11baa882d52526e57424e26c4b9a246c3f9aa24e46c7d05552d3548906d2744944e92a0b717eab8625254fc24a9fb4a0b75252714924a8d89d0970ea23c42896a4a5ea1a2f2504504bd12f18316a4ba9211231e86946292b392b0d52ae68a3a0a312d0a3112a48a117a618518c614649a7e12f0898fe9f98620c4981828695a2d42b44acc3354a31494e5570ad27e21ab083250d0ec5a85e96118d2729c2a647468888a8a18713d2d17e26e3faf63028d92704ca4a9f8444d12aa5745845e92b17e92a922744b44191103f89a146aa8912daa484696a09a3445905b1552245a95a25ea286511125a929aa08d2c64fcbea92504aa94517528a968609494945144eac2049d7524acf8428fe2754946c63c2753f24d0d2ed470b713f2d416e519121022d49b1922bc25c418792222b4428af09b1bc5b8872f42dc259961ba0dd1cc4dc568fe0651fccb1a226e57815a5ba6ed292a12a12a4747f3242549f8b626e59c4d4c90aba1a9f8bd8b63441dc5f28c10d28c7f16e2f48724c1552b424c5b8ad1922f2608bd4355716a4d44352f236375210b716d26a5249688e8be96eaaa425142dcd52725841bc2f49b0370f255854cab32c2a2284ab4fc68a5e2aa434968d117a4393a2fc2ac25a689aa1672755511a12d3451d17a26a17e12a0ee57996ab8d117a234518ab8b70ca2fcc114f6945044d5751894b52f0a49731362a6a7aea46c9f8a49794bcd54341368686597a5240e65597e92962077274b08d514216e28c4b4d53445f8474d104e9aaa485e8b99612dc504b082da5e6aa1a21a568bf949554890658b714625a4683785b27e0b6979aa2fd0d272444274d111117a8e8a4939554274a106aa925a8a21610d5250811752f42f449a4a17e2c4908a2a5e868b713a0fe07e979aa608dd2ed3305e92b0931622d53f13f32d250604bd494c79735e44fd4512b26a2bc54d4f0929792f4b08b51429f89f94f5156d13a16a2da4fcad4b4444498a113a4a88913524eaa85d89696a2748d8af34451424eaa9266043443454f4b40fe4fcad32c4fc88a4a24e1e4bd35427e658b717a1614fcaf94f15b2c69393735457831e65a6e54c355475d432c4994f17e2bc96a660b3a7e6589f9462bc2c265a6692a1a146146a09ba94828e55cb19334943288913315a8e85d9422925a8aea8a5e826e9792d17b5144491d2ed2b24216324e4ccad5542bc8e9a20908d12b51d24e4a847585145554474d127457450cb10aa976474d126625c4cc32a5e5142ac55d492a65149992a0da5685691d2f44cd250b125e959aa3750b)
(br 93
(br 104
(k 9 21 0x1464841d428ca12345e8ad93724e16a17aa88af46c38858a664a40cc3488f16a17a508cea522c4b705fcb11f4a30a697a24c5786190a1c49d11b12f1425184297a62a6a3064849794725225e5ba22043236086a293729a5e80fc5792f1426289ca2653410ca297a23d7330212e8895a2a651485844a222dc5185a8899554449ca5209e0b54bc8591e4e853da115e4fca39332b42c25185654725e8889397b50c49c9796e62a5a1460ad4bc56ca30ad59d3312f24e266a396e23c2222dd5f15a59c4452115e1494dc9a82f9372d4cc8a8a8a2b699a5e2c228d275ec1213144f11e05a28c2f461145444515331372842d5994bc23c5b95e18a5fa368e82c456847a5e28a8e9290ad4cc2b65698a5e8568e20ad1bcaf05e95e4b4628a3a5e5b8a394627e2bc9343410c5b45f0999623884783b97e25c2fc9f8ab2b21465a89d66428c9313f09d24c428fa29ab695d23acc8cca1616ca89332c42448593309111a2f26293328c4fc9d11c0fa488b513a10a5884d0b6644acafea481c4bf1e42be4fd492164a44fd0d44c27e28e162b49796642150b266a68b6a6a16a8e8468b523a0fa16aa688d13a28b6697817c332dbace9784ba8e2ce5ed7f2fa6ac59cbd91331a1bc94b2661c59d630558be2dd271632b64a58f0a311a18a558999625f856497af616e9391e1264bc998ab32244d3f4b423a5a844a5e1262345a97e2b628cad2268888d8ab12623c09ea785fc7923d590b14fc2c58317f44c59c12e938be2d429220d6916aa39451451d45157932616725d3317915a4ccb711d03792ed993729249d5109b156858559334fd2f2f4d5)
(k 10 29 0xaaa3a4445a95a09b06f2bc8d0ca0af554a29252b45dc979963742b4309b33542c428ea4883304890620f4308588e25444b4791492042c45255124a56c1e89b2524889f92f32c469aa16e2a832cd515624c6528a048a925449f87f0c26a89f9963a84b451ca31565444696232c851552922aa659452741bcaf12104707118411c30b2244d2d07f32c1bcaf2b40913543c89d10e5192515a2b6b58519261466086cd2f2dc2acaf097959524b9897ab629299a361264bc5b92732cc51dd0d16d13f1262bc2bc5f8b98cb1b72e296a5e15e9f8ee09796e2b45251b29a13a214b11dc6aa6615e15e6592d2fe314ba865a4a94a1a4ac5a8a14d415e1aa514c10a21e410c6088307524a499490559aa1aa5ac4d89796e968ad0d524c25ccb05f2fcc50ad2bc7704495a28c2891a10a4ca1a2846e8b516410e4dc8f04553c604969354fc4fc54c47afe49c6098627e524a78a78af43496853c452dca18c15042444b88f3543541e51b1ba2849284895a3045a91a23a4fc868d50ad12e2844d8af0872dc608d52441962b48714109749486a7e2bd3306e90e5a83759c2ea5ad0d16d15e57c910d1852b484fca7a1a9986a91b1962a29a89693530a04790a1962490b144a092d35446d332241aa449851354908d93f4d4a10a1a8e4cd1908f2d45442324ac8f51c4353f15e4cd252c425c28609d1242745b35450a9256425d4d5a49289b89b96967c8d88e92eae8285492fe2d20ee6aaf69386a9252d4524938c54b433abda8a0c54349692528a46d3f11d26a08d19147435569524ae94d2240ab1615ec495a450c9b94f256a28b6a7e26a9395d314194bda4a2d418a28942375510428b3aea8d8a111b314274539aa2d217546c6a8ad10e9a8dd0dd10aa692d24a488a8830d8f10eb4886b6e49cae92567c2d810d05f2ac893546092524416ca709d13c5080e86b2b406e219270b489235492986478870929562b4af5ec2a29284f24e5aab6119222ae9410af51457571093922b385116a06a9564642084890e2d42249d15e2841566a962bda92858b3856aa644465854c5592e6a82445f5ec608a4825c630e6a986f2220bebd8770ce1125b85245d232494c10dc0c64b8dd4fc1364b88d05e2b42f89d14e2bc208418de0f255820c6f15658817463162118448c11ba3982e89d179244b706292e4390a0de29a3742f8929823186e8972ac0d518da559c18c378ab0bc4e85789d2dc2dc5b0cb1122dc871ac524a291b2c20b720c31aa60c65ecb388a16c2b65383093659c4ba1a0731bc9d12d42c21a524a69aa444658a115e2753f09110a232544d52162168889d2ac514cd2f044847a1a4652712f26a0a4a4ead9aa122494b1a1a36ea989798a4dc5249290d5457b086aa24d4122a898a9f8b089793f4948c89289d354b544c12e97814a3625e6094529a25aa484286509ba3610a978a8a4eba89b92f1d4949954344bd191ba11b5d40c6428af1569786184e9962e82ad2f2865044741442f84d8c69790a21a2e9292dc1569791b04309721448889184ad3140b71449698a888b5484bd))
(k 10 23 0x1552b46882dcad1a22fd214cc2fd0b4749492d11a2a649c27454d1d08523a4ccb709d4a53511a14357449893a7215a5b8ab84f28c25c7b07b2c55b15a2dc59c9321615a2dd33474d105b8ab284499691b4254999514fc1569a91116e2a61420f64e9561d44ccb71262669f9293454502b5572ba475514ac55c9f89c9564a493888a169685f92b494c5055d551a249454d0b2921a29a92b474469292043441ac4a49389388611b2444d8d63d842a662425b98a14d17e214ad14331446862a222568e85f933494931512664e82b4c52924644792529c1a29a82acb73144752522223424cad2542dc558ad15b0d111b13a4dc6b2f255c9f8f62ae3784309b2b42b44e94e156998c19332dcc54bc46c574524448d110a8daa22362e89aa524b40f6156688935448c91e24a9996212612b4941569283da8a9784295a25e4b52155c93a165e86586885f89f95312e628cb0ce999561fc694938f612760c65826e93b0655cc5093ab2ad8378fe0ce4e8628671a228c568cb4cd510998518ce5749d15915949c34533314b70951252f4a701bcad5345189396e2fc315254a425c24a9fa9a55c4d42dcb109ba4a2f46898a29a93aa212528cab82c49092554c5353f2143246112e49d3324d0d13308da4251c55d0b08d929266c989d2566949c98a49c951ba35455d250235252524a9472665346a8dd4fc968428998998998a2aae9c95114949cc529a03bab662851a664e8ad04e96e5786294e0c55ccc0a524a8aba569a8133215250fa4d92b13523608530264d5705f92e4a53f0bc8f6579334942a64b8ab354b1061457a4a5ec6aa9229299a1611d14e4aa4e10b23c6a93a043a661814bc9724e53ac20438ab1cc58a6616242c10a589aa1f4508c791e4b8b713346c9385b93a8c8539ba5e81569a93a27225c889274a4274bd12721625c8d8bf47424e859aa1372528d8972aa1354fcab95328e4dc49d1b4e446d430a39462666751b4bc46c6d4a31a525c99838a6a55451cb70a31cd1d14f0b74bc9f89f95609e4d8bf11e14353c5f93f041a669794725c18c28cab12e939aa5885192d11b12d4459316e3265682fc88a8a2dd7d1452862dc85ada05589d1c54915ed289f8bf15e9c89786152f4e44e52908727299a6a15a14555d1127e4cc4e4b755442d271670a492e2c28883ea369783d95e2dc2bc28c354e450d5f0af1cc25cbf474c5344b50485290dd0a29214a4c52922aea39462144b8568b72bc2dd1b0494af2ceaba1649c951490a746430c23c3184a92f07359c90a165fc5253f29eab8930de11e302574a7a8eb188c8a49aa9392e24229e2552719c49d290485492c24642c52525e8595e05748f51d2528a2245b8af46cbd08e89564c8c92d06f1212bcdb97a26e93825c4944ba5e3025797a55493a9212525e2c4bd4fc9ca661260771465886d03f9464998a23c24cc304b98a30cad09732c24e4997e0de04791b18cb15744988526c26cbd11b09518a9396e0ad3149d0a485ea4e0c62dd5714928c49d2d51ca715e0e63541570d531ac994d24c938e62dc0c89a1551aa14e18c3b8bf254732240af2a6c08bf27e49c3b8518c63996219615826c2c4568d524c2bc891cc06725e4a8e65387a04d8deb385196e4e8126398bf14ec98268de2dc3198a1491cc26e92b0232c2ce4fc58b0249c494af0932fd572360c69785789b09b18c3b8bf1bc61024ab388913ac09260951fc4e841a4e2bcb711b15e2fc2fc6f64c1bccb2140c513a3545892618c4903a25e5e84985897a31525063254974cc2fc4cc1b49fa5a29cd51335544cd4d0c52bc4fccb0cb49406549d552c64fc811271274dca38b39254fcb192a0ba8664a86a962494b09212f529434c1)))
(br 96
(br 144
(k 10 26 0xc351444c7512913313f1ec618b1a5246c14e94a8a49d3d0e228a5d56d15552498829c9715e49c4e92a2c417649c8f44c2eea99454645244cd3d25e8597a08c93f10242c972be2369b9272729e96a0858fa46c588bb11b4641e49516a0f45493924e9e94a01ec815251b2be49c9b8930850771ec53c5f92f2dc65815e5d8ea25c248cb24e85a8a4ec5b40ca4084096a42d3d2d28884dc9ca7a534515295542729fa2627a0f69f8a797746c9992725e2e51925a6285682e557292aa85455704095b4bc3864a8bb53d1b26e14555d55314554204c54cc2d531027462a9e2eca2a36222514aaaf626eafa7a05daa2aba260254af176a48ad55cc38a7a668580cd3949d1d1ba09b274ba89998a2e4bb12a56c254b11baa784ccaaa9e429450bb5fca89872be6943997b04d09526c26c4aa5216226d5114557c6e82d28996d28ab990a4ec28c2c4bb15e4ec4b8cb4cd3f099a9e59d5d0bf05eb46346c78de5143153b1a32bc3b93f05ba924ecc796727e4284291932c5545448504d294694c52c52703b96e31ea7864c931022b45b84295e23a9384a8549272ea215730954c41dca312e2b4b10b923aa284991d0792f44c481162264bb03bae663d5b54425a664ba98923a56c5349fad25e48c98a0e40bb544c51462685db061321755e4254a9544529192c5970ad91d1621ecbd18a3743149506e86e94135a6284297aa88a88bd32abc9264484ec25d5116e62862a4e0ee2f413c472625fcbb2742ec25c5685692a2eca2825c933155129c2be1a48e8fe09b18c2ed772fc17e528b112a26e62815a5fb6a4dc98aa2a981fc418bb1dc1389b17e1061dc4d8a329e3196e15d5d424c5d98a49caa95e1621625f85fa3a1dce58de0cfaaa5789da9e1552bd95179195504a50bf9692325d4930af4b4a798a2a60fc378379762c4bf59c12a498a914a314318aa90a5d45dc6283f2ed3f4cc2ea2a29990a1142a86524e53ca69411796542ce5243325415e9695b29e49d4514d4ac204b398a85aae0970dd1dcc502fd272da5d92d28210aa79b712d0c694a2745885f98a6854914f2beaa8ae96d5042fd534cc31442c10685a920eaf6176578e4a7eb3809d330a695742c5e8ab8de5d8ab8bb20c3d8c31492663143ba4e4fc51b2631e55d5b028d5d2a620d330529530ee2bd33133314d585cd7b67cc985793155ca29760bd2ecad94d13355ca2a4e5ba5e0972bc3154f06294629c2e417aa894e18a2552908a18c6192f25c534850949264bca94fc2be5389f98a56c9bb0e5ec27eb492f3224b5570a292d55d0b09514612a4b84a8628a316e2b5930fa2f5b510b23a548a99792524f4a694a31a4f55d10a05c8a764cab926129254b712e26425cbd5d5330c527e0a50a2c999108a249551931f44cc9797b2dc3129e8c5514a885b90a0851f49484d2f424caa8a506d4a4a295a17abe97688813a12a9e96e17a0f62f45b93aa8a8a2c40ec18c579622a226c289020a25b83ba5a25aad98a0b71411bc9797625c56c7b09fb4a5886283da7a5e55d05bb4a4294a0b70630b731418c6f654bb0212145e8ad11212e4e8b10c52553346d0d)
(k 9 18 0x5893d0d5254112a4a22374928a509b09eaba5a8224d5544ad93325a12f4744bd4527e59c8c88893f091232c788ea9a9e84bc6f294bb054847a324b457962324aca4a24a4a8d283589525a374890a92326a96708f2d4514aca4a94812ab4a7a02ed4f29a4488f524ae8b14649f92d274bd18a16e055524418951969e95b28e28c2dc5192d54425e52ace21417ac08a4a4a5c44cd612626d42fda517ad48aba92354b3927292358a4a8e4cc618574fca785f95ea886a94f56c5253d0a30da51c3c8990b72a451d254b48c8548be92d30217e12d1653d525a50a34cc5252509eb4a4957914717e8c94a588528528de0eead8b3a8e1371941bc9f94a30c53423c9d26e5ba7a11a1fc4e83ba8a518b390a0af2a48c9622a62929e8bfab6222a389ea7e54426e0ee0d624906378b3831a7a2049706f15c18c18cb11fd4f09ea5e6181f84d0ee5181796dca38ee28d2f3461fc24eccace5b9aa1792925885495e9286a94510a0ec3b97e5d8525271571e42d88316b26c8888512f2ec20c2d95e07e12e2784b8fe27a56c56d2d222518b70a52bc27a49c7f14f2ae4bdab12f60cbf1ec1245b85d89e1763f89790a0a32ed7f09e8fe13c9709704297615cd50fe32c289474fc633150d))
(br 134
(k 10 21 0x2822ea2a54f24e4d49bb6e5a4534a48cb941292908574772a4b76dc59c7537e5a52f059cc3a925a47714656431a5a1832ee49cb75143f88f12d0bd4c4ba8acafa32e2dd2f24a292b385595ea9859d2f1461fcb49452ae0eaa7afe24ed18a68b39491210b0a925052f5a5bf1414dca78b496725e968504af2ce5349b94f5f58f13f141584ac9752222fa1836955d36a17aba8b49633554924a17e1dc5e8cb16e4bc888cd8ba92f1bf56455aae4453f5142fc66d2f0bf09b4bcb199152414aa4ae20c26e4939635d415d1d56d2b62dd110abaa606d29e4bd5317a4385a4548bd28a43b4658c93ab29682dc9f8a98ea9785b9622feb393aa380671dd494bc658af07729e3024944bcae9255d5530be8320bd5248713a2fe9a91d59c59d372a44bc54c92aba25e53caeace4885494907f0568e65f8d48b68ea624cb96916e64caba5ea9831b4628c2c612f26d6d524be8bf9614d4a39770c9848aa62e6bea92292b4857972a7ace968438a39410ab10eae8b0a4a2c29a9529f85dc4bc18d4f2941fd370cab384f0b497a11110a32c3f0be1065782697e52aa60bd54c5f8ad897ace2bc2ce41b3e2322a6b695b53ca50a529a32c651dc2ce2dca0ada5dc8e85a4c4a5aa782595e10e5f93731417ca6851afa59c558a6852a92318a98c55d53f1b512f1dc2bc428bd0bf1dd750b765425c4b051b2a2dca516d4fc29457041a9e524a08de1752f453cc50a998a504baa5e2ea9f8c63aa420a7aa6292bf9612ee9783a94915625edf9934fc4fd4730627e525a326ea2a660891dc2b4af023a922b65793719618c32ca4a7ea288ca220ee0b72bca508313a658b4aea1963e81d5452341466595a15a4dd1109fad26a832857865b1e31e2888f27e2ce999455a4bd2a454cc78a3a9228e938579410772444ccbd1aaa782dd490996dcd797724e2bc9795956c5245e89159c15e4e88732d2d014a920a5524524c52ce2f483167134bb8a48b393a2b5b51674dc9f86299690a7a12d3541b4549211222226289d13459c59cad2bc09a20d4f0ce5e8cb1570af0af4b5672ee26a9393709c09a59d4f1fc1569a8c323c2dc106a78a49aa2b49289e32c53cb121463c4d14f2dcb38ad24a32c6f16751c10637a4e16e2f853cb711a15c7f18f1462b41484690e17cbf09a89a32c8f1dc162428264ac8de6a9450c323c3c8a30be2fc06f55d4f11e51c53d6721c04c8c33558f53c6583c86f0fe3b89a91e2781061b4289523b96e08759c9bb461d89080f8439aa2141f843a623989b55c1997e08f15a5f89e18a2f89a92112ebb87f0992bc2b83a8992dc21c5784196eb38c354c15a62842aea11d314baace2ce4dc5c8b39525d4ac9aa514630ad10e35410e27462aae12c1f80231b4870f22c5571461448d1aa15c8517d31251cc309b91a11a5c8549aa8886184d24a5e8518b132c01932ca91aa0ee1964092208d524658b90f2215110cb1525e8888cb292908c60851ccaf4fd51)
(k 10 23 0x11216a61423c32b2eab857aa6ad9450895249ba5e04395aad97e9a82e4b551c584bca6613308f065081144ad5a53509d54c5aa7a16a4689689e8a316259d491311941bcad3551d1ba06f0ca3a85ca8a4cc56d3502ac85224328b904d4328855b45fab62b6a885d52d4c4a295a2ea5153d4740855b45c95a0ab97f5b49895a969112921942b453d3d1f4b514a06516aad811298898ab6ab96718a0b55454327216914f1e49c98a5245a4b91a526a5a8ad89a95a98a5e8e88e92f18a53d451311570ca2d4544c54d4a29494dc5b4a994d097a6aad9372625253309b8cb31453cad16a31e9aa7a408dd48407129a274b38af196152568dd06598a3ba9e909354a42b42ae4f4b4865a6a2bc5c9492046ea429f828e438ab2fd250c50cb4f5191450585451ac53d5127e5753d25a1bd0c515213a9a9451444f16a18a429190b70b54b40c6c7977544525b7161514b8851d1d14956ca893d5745a463d5b2a2514998a8b6e9a8d61aa9fa5e0ad4f5290ba17f4bc524a8a6219623c3794f4a49690e28a3142bac78bb8a7b1ea98358de106578a2a7e4dd3d3061521493149eaa62a2c78a2a3a1374f4b50adaa627ad499930a5c42b29e95296838a7e97a2225e05089fa8aa4a7a474284b54443c9990a4aa6b48a6ab213d1573151126a5252d13f4a57513115a52423ca915e26a8c85692d2924289689ea9204f475533542d52927e588a4919030a926648c8a49524dc5255b4bc1491851d05a9e959252b385444bc32cad4c4a905d55163ca981529794f14a2255b2b4a6ad20a54c5330389514b54927e0e211d22496a924ccc5030d355b42b462a9e9482bc5294516a314314a295aa789b9494fc2d49f91e16e32c478a7ace94a7a3742bc53d4d01d4a9a5e9aa663151948451c2d53f494bd1470c328a28abc9aa0d22bc5e85f2da2b413aa49aa9e82d53313d574a2a6a0c20e227a9995b2f45b4a48588ab14f2dcb513a2646145653528a28aa195a6345245f94f4cc9ea5a0a4a5e5fd2d26e4d44bca48bd28aad815d514fc9e8bf04d96e5798a90816e2f5570b553c9ba422b6569792663549ea620833142dd2d0ca1d4c293f04b47727e90a8a49c2f5471194d428cd54a416aa985f897957484c50bd038a5e4845a9472ae2fd534b42425e89e25e4b417c62aa631862b4625a15e2fcc563c17a9ea7e0cca8aa793731e60c63d3d2922729f8bf3551107709b2dc4c88f27a0d50c64b54f63c4853724e51c53c9e8628bd13a5794754c2bd8312104ca42628d516ab384845ea6a04f59ca98da2d4b10d52ce4d4468c516a17ca3079153274172a995a2f4266a99aa0485832da3b97352454ca93122e49c96a0d21dcb08aba42189184c888d13a355491992f4508629212bd6714909b27aa9a8a17a2d42f83c95718612e5a9aa18617a908b53144848f12715c18651a8e2bc1aaa88de3029eb1e97854c629561dcbf474d1))))))
(br 134
(k 0 0 0x0)
(br 100
(k 0 0 0x0)
(br 91
(k 0 0 0x0)
(br 132
(k 0 0 0x0)
(br 114
(br 106
(br 136
(br 146
(k 9 21 0x9a2f48a90b28414cc712e30c26ccd1762d42fa4892a1225684a96209b2845746685a976244491863884a88d17a42c2fcaf13e25c588b50bf22a1d4859426088a842cab0a10a32c423c3348a93655b0a08a9223d86d0ea468378a311e4bc5db2e136284c11645f95156426c0e49102fd7909db528a92217e26c7d0cd2fa59cae902ac8950ad19a3882fd3b29217e559620a31362f2559372fc2fcb509b2b46694209b1562ecae96a1f44a82849b0fa608ad19a30c26e518c3162122144ab0bb304bf5a4690144711692344ec26cb10b42343f216348968c60c6ac85d85d8da3a9a206313e2d44685255f344a318d1c44184f8a10bf28c9313b30c31cab0b511f0d11d43b97613c3f88f0751ec11f3445b49995f18ca311f24d3b0de27c182bd98615a334334379622d4ab26c24c28cbf0a322a2c45a86118c2fc5a87e22a2889b8ea19a5e82691502d2c45e81bc5aad21f44a9592f23188107d08d344c12ec23e9d986a18c784697a03d31e4cd971560a112eafb0a378479593442f8c29492d2344524bb4bc26cc28fe858f20b50f22549b06395628c6183345eabe4d92218b0d24d88d176a885889b2a2574af8a31fc2b44895d11a30c7115d0b11763345eabe18e19a4895a0bb23d7f0ad0b52c47f0c2aba57a160fa07d234a317617e334378c32541950b18d6a4c102355f21655cb39952d2c684d8469452b25190b574d14a414642d8518513b20cc3023cbd0ee11a618b5194ab0932ec194284668c325c42c7117616a16a3883897a1465081e4ab3345d8860ca60936185136a892925442c27c4698625c578cd1765682c44dabe15a27c58c8d1869d9310ea11a2b49f95532a63529344a9)
(k 10 20 0x27617a1e45f9422a44a4c309b2d449c4a4b51462ec9c8a9162568488912b42686914a564a286d11a5a85592915a4a8618fa4e4895541429c9451862a4a9a66046a664f83e83783e9362e626d3328431ca295a224ab0bf0bf2ac6b0bf0491f47b0558fa136379060a94cca312705fd552248e9561c449c519425a812f224ab23a284b542c0f62b4b51825d8448858bf0bd50d552ca4a4468ad13f45406f0fc8911a1c49489495a4eca905e93e4fc9788327660986a483a83d89f15215512e4498d2345892928c564b6a1606f26cad09b1535b40de1ec752345b4468be80ccbf234978b68da2da57b063182fc57c8d18c54a764a41ecad2ec27c2352930cd107f26608925c5489d8a62545689b16aae8a188f4b4548ad0224bf18c9791a2ba949a2058a7668a825182a42a49ba3650d3b15d4a42764689716aaf93e04ed6d11e4bc9691a68827c2d4752528d83a8fe2bcaf93641857c3d9a24981d4bf1bc13e2fc9d8a60a114ccd0cd18e2c46115d2d42d4a90a115916454a8255817e4d8a1a5a25a9388d1372a4d11930be568ab04d83aaba1bcd11524749b96a16209b2a4568de2ba2a489276184948e20b61a21129d929234ce86d19a474c12ec16727c4693b09b2fc2b649c379970fec797f25eda9122ba26cbf896a86475790915945752930d310989620fa2869d8136a2963524aa9792aeaf89da7208d50d29344292608b502249b1f4a09422b45153115f4cc17e4d85f89b1f44ec2aa1f8a4aba2722891213457c2fd7d594175292341ac4ec9b126569a2518448a18a61f47f0aa8474a12d45753328ca0aa20a11f49883e9822b4638bb0c21bd6d08305a8d60bb234d128c55c6f0e21764d95211a1225683d82a494aaa4a84a92215256a760910bb5b4474a90e21763ea925e82baa194526658c5fa76688ae9534c4c347c28c18c5595249c5b407f57455946509271223e85a90642c2fc1c45487d2d4bb0a113e2bc558ad24c2d461010654a625a8951425ac498de23e4fca18a1af212a5248fa520a94a4ad056a765f84f8bf2ac15a23a54a925e98606397e4fcaf96313e468b115a2bc28457cbf15d089179304a298d4ec2948515a2d48d13b286949462765b4c30588ad0f6498e22a42346b24e2be8582889d9462bc378ae96211a4184aa1611a5484ecad2d4bb34513))
(k 10 26 0x182619790a91824b42a4b50b52ac508509629884d5790578a31324f4c15b4185a10a2afa4e85d962055344a90bb3125c89e85d87512628a11a4e81a4716354309d27251855049a864f46304188d1226258d27a2c44e95212630c9c8a34d4d15242a413e4684e97e2be5497f3445753509e9a230cc10feac8ab0b925a06110c4eca904d3057934227413b1dc4ecbf24c2eca32c428a5895a1b52a420c9d3442a413a68b6a5e4a291a2be69d35056962664a2956988c285a82d238b0231aa4a862ac3048d18ea592b054abeb181945696214b24c4f8a598628c5a98217a47c608a3292b1a6a2622ac51898828cbf3053557411a15249a9613b292a58b54d4518a6a866885d86354b0ab152ae8ce9492765a4d157cb392b55c12630c1fc24c8d1864f8668c62925dabe2ac95a8a94a4a1862b45f81822d9861ac3d8bf1fc9a82e4bb2d415ec3a4e29a18c16a2fcbb2be27c2be38a7656c2ec4f98628c9e815c7b18d4303c926939a29085d8c32822a256818c7d06b1254eca58a8a7a2928f986122898494630a94a4bb058c61146124a9302244ab2e412528c931252aca112904d8c31462fa11a6556d1f4234c717a9c97b29a172ae846939545250c3224494352c685d87d4948d37223a5c892b2211aaea92146508419254f423a5c8ab8bf14a5d85f45e9495eca89360ca2ec3ea7a04d91a928928fa1864953d0b95249a94611a1f4a1504c101366685595a2e42e4714a42e5410831fc54a4a0794955d0635b4504c12c41723e8a489b4f4308b10359272e4c32569082fc4ac358891222e42d86513e24a588c69486b2721a44087d11209cb7e5f896912528510b61944e8ad1623d83d8319623c82725f89b15e274588f6494830ad1065481343e8c6274589425188f9130b91432fd2b13b090a92bb92f12c2845b0d62924a47107b07b296a18812721ac83095a86a8847cb9106549271364982246f010c498b61ec5a46913748497112162478a48892da4e88f9363881d43697b25c448a315415d2a25c89b16223e4952d25c63026e8fa863184b8b11c47924e050c712747d1460fa408892da2da588578a315449c0750fa498c61b418c810de2c42bc7109323d432e40c6518b11ecbf09d27a4b4a92ec27c4b94112508947c9b0ca27613e4d89d2fc25c5f8f205346555c8993d20c06949483226b4879146548a4a4e619a28a855cb12a209b186545492a66085c8c34f48a85ca664d49592d15118f256578418a127a1365a49e93323c63c6f30455c770c10c63f84f4b91a326c5688157c2e423cab2be0ee5684b9365885098e9286182454909b1262b4b114927a5c8a49821821262ba55b1e478a489e1622445f0910fa2b46189311a2ac63ca908f2e43045889e5e84d824cbd1dcab8c71860f630d7f1fc2ae304489514acc593329650c52c5dd575fc0dc89abe09b256588b91dc2adb70c131c9b95e92a524bc186b6857cbb2f62443c8c71868992b11e17b20c5fcb50ac8a126c26c284c714368cbd95e15e1f8508bf95e31c9313915ed585a86f2a22928a9336742ec5f57c176af857936ab8498524632f62ceabafe4784195730c2bc2bc4889c94b60c2b59508f2644e494abe4d8c363d25020c564bb18ea484995e28525272978af8316afab207e24c20cac932099654635245a8a4afa1595ed4d494959294b4d11950af4ac508c98afaae0972652b1134e41bd432fe11512e4e4479434ac5095ebc84980bb4b5a914a1d4832bc3c89918e28450d2b01d87126c5d91e688418ab30c30c7f0d1156979334850b0949360a10854ec6181a2a09822b57917a2ac9f049c2849b0e2a49a25f8509722762fd6917b3121862526249f5fc4a58f1292fc142a093b344b6a4a1524dc948ac982129494d126a0d14dd490ab4f5394543452f13917242d1d2424c51b))
(br 97
(br 136
(br 143
(k 9 20 0x9f8124a891aa9854d511535b45452f06b2a4534b889f50d5b1530f62ec4b9192f45c4999151521622a4bb66c08329aa189909917a978a32ec20c870bb1ac05f54c4c8970ee5d8f60bba86494265515155b11927254d8b204544b99335442486b5b4c09772fca18a8a7e1bc124790a325cae8e60a94cd5b0732ed6b0d5a869d854d4d10220c9d8b523226c5716d13b1121669c825c9c9532c56d13b65c50c92b320974ecc50735448ca8a2325b41ed1d2aab58ca07b54c628810a31249283f92527c1ec5b12e50c15250c9934e1bc1944090e10e1d83297a16b4fd8f26c2fea993f0f625c628e60e64fcbb0a896d1366bcc393e286d18b6b1e0ed5b11509522ab494915158ca2a760aa8caad9432d61cc09b58c5556b19422a5ac911cca4ada2a65945e95128a8c9669b81a2a18ab93f494bb39652454dab32e2ba4e58b15d2aa2a258cae9574956b2622ca2c6a883455351413f524b995726cd59531495ad5d4645444653f272226a19312a413ea894924a4fc5555d4ec28c8c8ae8c10bb2ba248aea32122398489523448d08d1c42341ecbf2b5894a40ac474a196d2a210e3448d2ec2d4a195311a3d850c8d1135b53b09d93625e5d90623220c9d9430fed58568498830a358c3d936c58a18605250ad0774e44e5555b45b45b4ad12230a8ea92468d15acc7)
(br 95
(k 9 22 0x11b2da8d8812f6b38d7a4e51c56d451a95fc3147b24a26c5b4ab92711b314a28d928e4942ea8daaa1686c97a0bdace55d1b2e615746d5b0d60d24d98b2fa514b5a921672fe8d9792ba4945e9512fab882ceb5aa20ce9894935611a8d98b4a456cb385ec63c34458aceb684da928d8812ee51cb995b4c4a892727e9d84a8b393b2a4518449222765689488a9523142b4a328a929212ac09146cad1491532a22eea4ad62ee51a522aa5ac46c71252494bd0811335c49893f5ec4cc5acbb957262948572fa27e519362fe0d6364519495ac2f51b1a2a2824e248628e64944a4572445c4811ec28a2942f1492cc418a90852f45e489146314ab4641444d8be9493164b464cb3a9a5c51b1495ac1551c4be9225e8a6ab609b4a5250a4a365dcc59454ed4309107b14655929086102bd85583d97b0be409293562b621aa613928c3449715225a2616a2923142246882698ac68810fe31a6c8545671b24fc9b09b0f4a30972c42765ec4d98f2a64fc364549290b44f94604d0b4b108c9465591a18d22654851a763647d04c4592a493919474122928c52325e834455d254ec55c46ca187b0d92345112711a0e6162469a216815c3b1660ca3588d0f61f8928d10a33141ac910fe2cc5289d96207e448d91354d08d1620c52a53b14a4651d09f1f40492251b09b1b23288da325e82244a8269221224945d1574742484f9461223e88d2a41bcb105ad1d1665495124a2351914a5590a0b314ac68951122da6886c96208917427cc516221412e349a20971a43d8811250a95249114a27658868a520f64489a2a2234d9534224534b116a0a24ec5198a4651d11d2da3e854894a322046c84d962314bd1c41525182a4429660915ec8d93f28d4d07f2c41cc3f97a24e948dfa761bc04291a3d8a30de2668c8732442b8c52ac2149f2b537)
(br 151
(k 9 15 0x31c474ab2ba0c5236c98ae952439bf0bb11d0d146ca915a2aa5a84557b045593352b89415b48d059ada0855548728a2fa17c3995a2650b14904f98a149474a90c542c4915a55a6e26e2ca4ca860b50ad5545ed49654a0aa21852545b45250b2b408765c770ad2c4c518b6642b46094305595a398574ad42c25cc55142cc4fa6e14523455952264a8827d371342c54561460969234a18710f22a4268b52b4498ca132688264524ab05691a2925589342cb131d250792922645483882c454a4a3295561452431d95224315730314a489e2ba4cca4927564a991a4e45495a03898e2ad252d4bd11b11b17c0e6248a915a4389917a8d8872445193327e4758b64c20c8d9652dadf85ac7354415d22420cc546c17c812cabe8ab82faca32aa8a6e0a95445b4be85649124eaa95d23a3154911d2642a48e8a897d264831572a25f5372ac2162ed57151634a197f28e2aeb1818a63cab5444753f62cae89bafa24d2509b95a2ba609550bb474264a50aa95a4884c8912f42ed2517d171184d131d19)
(k 10 23 0x3526acbd817c5250b0ca949a90e68c8cd90b64c5aca29021432041b2a296d2163282d41952913d1916b28a3b8ae92908359c5708c8a95ac2350b1cd250b592752450d452b6be855d2928e56c40a2605493625c26c570e6598214214a485925224ec695a124b32348c8449069b8b58b589228a8c97b3262b62faa60b310e2f89b17156c1065ed9355417d49177147292948b6a862aa5e8b2932b384d842906be818241a3221c588b39662484385997a17c4ca6e8d8218454372a49c81308d2044385e84d9020fc7f0b60b55f43e85e92226e4c444952558628990ac17a264439521522f4969560185ec8515aa98568c12924e4aea8a2a621426e214a90ee254928ad226234ab06b5dca315715626cc714532e2ae8c96724e1562f6428bd93628d3705590a89811a44915254a889b31c2266384a8de098468ab0d127656c1cd7907359d37179464a88c205583a9b95328ab2ad60c28a922420cc51495cc54525099152568d11369b855c2987728e8586b2ca6651304d854af666ca3a6e4b493a6216b5ed5364c28a2a43151518d534a39650d156d3714762c2ca9b856a9224ebc8b6a8e2baad89db1242d67098ace8c8c284dd45464464309a2bea3611b3044c842c9908ea6e46c1d96a5dcad85b10b16a6089710c2441f4a92ac4643f850c2b46cad8e20a9132494a683889515a0ec52a525a85a8b6132408bd0ae8910992a4b51940da21c3e92d4a44c9061252641948d97a468928a92ac9b04d816c652343f8468c522a39a6e028952295372b6418688468a517a125190a509241a362364b8494992264c43c8810651121f4219522b4ab2157f06f2b62da858ab0234ad1568598e15617a112858a32362ac5aa920a3224c50548713144c889ae62f4608ca16a0aec08308c54e44288922a136548ab2b5370a3037a16ab86b0a611ab589b14d46c2654308d5542345051b524d113705f2a44dc4c83d1464688505b0d63983984d9b2a280f45aa523c8568851a26389492e92855c55c6f1992156b3164dc638358b61453364dd5726c16a15a9484d8ca2344a46f1560ca2ac8519b2c663aae51d0b0d2a662666344287e5653728e859ab3165eca282188d14ca98358b50b626d6b12e12221410e548922b4ab5fc2f49487350c4a4112428ad2ac6394617f31aaa8b1a6e18d2357506f11a1c456aca2aa2cab3945352b6a368cb3e4f83d8a884b98a54caa8c59522c4ab0a494368d4513b3442ec9d87f1a2638a48a4912314568286c5844af6a484d88328616cc508718a15c7b1fc314549560b195928a15625d2731463ad60ab17a3042d457524614c5062af2328559512b57b0fc26cd105717c15a2b9769b89d97b0548bbb2e2ec9b99b5444dca2af64d82ee949365ac9b81f976a18544684775ecc4832a8617a1514a4990a192e2ecb11b20bd4a4a926d8509b04d932559373140bb2642784dd8f2448d055976314b51373426089495256854894a8a1b26293701fa86639a2928ab9430670912ac2cc0fc31464c4f264ab07f08d23ac98c71564d8b597617aa1b9a04c90a2a4ae95617c4986cc2790e2ac499761fcbb8d9936ab85a2865181fc2791a2945a85693e23a56404f19c419575744b9cb2d694857441a52be955021a4a25cbea8a4d95304a54531a5a45a89e4dcbb0a910e1412ae5493e25c5284b96a1323384497a1322789109924a569560ae2fafe1292b42eca297102b824a9220d2926c399410bb54c194c7574264ae95610e10a55aaa0352645a84298a36460a3a3085a87314a20c4a4572a625c408a995d0bd2f66554515d24ab884698e11a2d656a523f82c97624a3564c96b2ac54c32a2f58d0ca65d45356151149514aead610d2918e2ea02b5ac992ac2ec5c55514931c5152526e0832645e8651568eaf61f817a5a9761f41e4a514624c468d917c7b4653f))))
(br 138
(k 9 20 0x15746405494a8da8254446d3905c8a59225e8b5a4a2ac4684690e1d5413025c51b1410bd2e4a51415446388d9353451917d1a231c5488d1561529b868a362869791f2c4850d14a49088c850d290811722ac575294648ea822240ca8cae215614a1025ca3231c494a4a52a8815292a522322253512a294469222324e8c50559725882ad1948426c21d190bf0974dc8c94a31c2765f89b1029485c91b2c4d128c12d2ac9d88729210a5e972534b889104897e549351512341bc3f84f18e4fc5c89f0494b32444e9132fc495190bd0a4aa22444ecbf24e4685f8de17a3c9529484dcbf25e17a8c94d2f2908d12b417a1f5292fa3429b85d17212957c90875294a085715f17a4086383f93f13e2265b4c74644a57d09b1290e644a6e2be4082daa8a720bd4643989baaa13e8988c9029489484da6e2268f98e27e4dc8fa765684e4c71134a44092a29a16604f4649da7e1751fc9f4a426c1751fd292b4c70ad0ee204954942b4a499708708927d192764751b2342ae4945880aa8228644c9da524689a863a822e51f1940bd2929e8894dc2044884f8e628d1903d14a504d119f2824d4ac8d12323282cabd93b2948e9720bd4dc9785ca329084a8650b313b4fc7d08d534244bd0bd4852925c2924d5191194f420446a4a47c5cc1d54904d90a6882a49f4ec5051f15f23e8ca6e23a162468b931c2922693f07d4942be26d252860fe8991a09a1941bc7d4652920cc1)
(k 10 23 0x4684f94623228c5e9292fc2824294517e9b87b46c4a4ada3e2724a44a855d192e455d372366089e93228aa685fcbd16208126c8e832a7618a5c94627e33829a961452c4948f615126a949820972143d84b8b9305190b11bc1ec3893217a8d8af8a09520ee5653503d8ee4089da6215f26cbd982314305190588fe3051b2d40d69d84f89d26c2e56b01c5352d63583f9365184da961351ac4b09a881162ab8bd0c54dc534711ab4ec94a365fa4a054c812da262639121f4b98c3a7a514c115716a07f23e2fd3907257ca317a5c85c8c51562a4990bb146172af85e49f09e92e4e49fa762ecc10de13e0b925cc12d45585a8c11a2568688558811ecbf48413f2ed4315f0bd1a323aaba7e182b586f13e2fd7b14357cbd3044286f35e5445b0d62ec3d8990be17a9f98f17ea58ab13f1465fc4fd351652b427e4c97a10e264c10ab1bc1ac7f0b92fd3946413d03fa7256982638cc88e8a88fe9c95f18a5c8ab0518569825895918a18a4c4b92a2a285c93115a548328428b127427ea484caa2a68a89491c454848a6a1711065894d08d1e44c95908d2ecc70b117e5c9a21722642e4aca9228a4757d02e557475710bea3a4684e83597210a5585c952304bd1590bd2ecc7149182665354644d4a1827d4b32628c2964faae52425c910771ec0f4548de0962b4558c12f417a3b9760961ec2d966af8b5b3e15217123411a38b0a3b85d8972965f4a681c48d6145455d1521bcd127a09c9622ec8d15f16a6255d2b49aa3e15f4ec7f07704327cbf4a52544c9789093705c93e5fc10a4fa6e3442786f30461cad0770294c715a9c8b308d11d2e20c71e44289312e5ea722f83fa52272b585a85e9292ccbd9673055f0419222f4408c110e8d81068d8792a45a8c113c1d4558b3a5218e8e8de17a0b6ab84c85589b932ab831d9f0fd391472be15aa19670ea2984e4ad5ac55c1256b63c1414dccc97d4e4850bd1292b25455f14365c272afb0e51c52d6715f0fcd798f1395fc1041049997a5d44191d08e9724a45e86508d31d5f143265573041325e85e8aca6a428548bd15916316a9e8ab97a4c8acafa1a256afe0a94d4ae8e22fe564be93d30462c2f56763c264a08b397a2945c8ca8bd3056d0c15151b27d190182a485284695f305652143053514118b4cc4885a84fab21a23b84297232663890b16604bb95152431ca5042a6eab8558a484bb52352ab9bf46c63a6a4c8408c711a2649303b8a51660ea8d89d5b424cbeaee2a4558a08992e4bd0b90792642f4b30b92142d86509f294378b50a52ac6a44dd7d1569a8932b51925a9782a4234c110a2e46c96610a4191908d2523b85e82ae2ae3fa3a608ad4645894d1a236467452454823b023f8d905995aaba520638b9214b123a2f45c45451d4646c846a522fabe23207e4186c91911a63c2cd7b15959c2cc3f1722045a8214b91571452c65ea523446c8ee1a23645c8811224e86ca6e05f234c757c2e45985e2ac9908d887464132b3a52278a482644dd5720ca912e314558b51260e25e826a688c51562f5570b61fc6389103ba922d45c49b98a13a1f46297a13a0ee4f4a9344994641a2ab8219525692d0430991a2544afa961c418e4caae272968a48de24cb90993641364691d2be166428ad0d111a1944a4ad15f2528c8b555c0ea4683a8ca25c5e49e8692525697a1726c9824f85249ba6a3040c70eea491a0ab93abe88120c565373445248c92617d55c9ba823325f42e4265515b4464c115217f465631625e863a5a5152f4950b)))
(br 94
(br 136
(k 10 21 0x28a18e5d84d9454dc558a28598a29369b8a91269981ecb50a12cc4b85da5221611e132638ca8e62e646cb31274cc6143e83787b2d4ab2244cc5a97e9b85992609e11a4a4615790e64c99515628a9989718313f2be0de27c7d47449d330b5afe4fd150bb1525a942266504bf0c747c18e4a4bb5749b05991b04d932b5a8a1664cc5f95d534266a2a1624c559152b5490912d646ca299518e28aae96d05da8a2b201351b2162ac9112e2ec60a6ea481224d8ab4dca950407b49d3715257446cbb2d41bc8f28456aaa12e23c0de23d330c2558ad0e211b1563087d1ec0a43793204486395a136bca6e5049908d1f4548ab2ecc50a28ab152a49852f254c564176a28c74e411e27eae8c72ec574b3057d451cc2cc4918eb5a924c8a28a4982aa8b984787b1565fc5791211e298949661945f96a23a62a2605ecaba3626a9229217c639532d494855af2282564b6ad61562ed130a10750d621649860966998509790a10eac68ab1f444c810a111b2ecb511b2a2133544ab0fa086c695214944c4fc42d4915624ca90a922640a52153129524268c7956102508a517e3e83d88991e5a85d8be11e3884bc388bb46c898de4482d57f3642d418e4e5132920e2979412525d84b926112292a88a4a5285889899a525982d42ec6b1131263daa662cbe8c717c995742ec5742925b55d30444c509763e89115d364bb2161c42ec5f0bb44c9b96d15d1362cdb50a12524984e54910b4dda105daba42d8d0bda26a885d98a2da09462a824c8608d9085abed388f13711e5791b13215d46c4dd632be54d7f4cc1332448f2ba0a15047b2ac10e5d85d8a11ec4f91b1491768588595e2920f657449137092389661422cd131272acb55145a4266224ab4dc498b52262ec0de558a095d2145aaa61c415d2ec7d09b2d42d48f18e1369984dd3322631c5d87d2aca10bfa8a59cd91370de0762ae268d92a22a6ae9331f45a83ea2621663982216204478a8a8a31c1125b4478c754c1123da8a5d85d98a08918a11cbb05a9762cc7b2824cc13657d392922d4998a928285a6e4ca3a8c88c81dc9f97b10a4b89f06b0971ed13194514515131cc11a5790213e4781dc5451942c9f91f11927c5798e0911ec6397e0afa52898c74ec0fe5a87309e1bc3164f80d832ada2ba63a8a09131d7d09e18e364549490a3a8a25c7363c4088a8d198f5148f13332e13eab9432ce9485aafe858a297e47c9b16d28a25c4a48d08d2bc31cb527e47c378bf4dc19a126a286695d33250aa21343c8751620ea2c4514991193055903599a0722c42687925c3a858afab484c85ab0a0fe8c89f9622fc50af227e57c5f9b208d4644649722a292097184990974643a8791492c5451492ba25c5691528418c1247b2fc514d91cc2342ee4691f03891a4d9435ac50c9b9572668585fd0b2863c84c84d8ca5a8464afac6143234af89113e1b25aad60568588c8e647c7b1332d61acbf4a4b30638a39624d8c515a0e22d88108f1323781c44c91a3c8569293041f4a90b12522649709b1490f6077565632162ccdda8a0de4ecad0771e4549420a391a4d8a911e136bd93f16a25d3703f28e3369488594557c3784c8c12bc2bc9b91e1474fca098e16631d2f464bb05918e05fa325684d8ea488ac9190e42ec285491241ec2ec48a324083087b1e442c4fa5209b2448f0af1421422c8b689f14913c5f95a15a378bd82ca92628378910f2478b52c40fa1649108d232a488c902194628792145f462862821aa2479370854541948ca5225ca92ad25)
(k 10 22 0x8d8fa50c97aba0b3136608a9135055d810fa9a8c74a51b08f2ac2acb925e0792ac2565590a10a5984b95a09ba7a4c92b2e24acab99550c4981264f828a7ab88bb2843e84da824d53909cada18e9e9a928a28e63c9a9574ac56aa20ab96624c95a723c85f5390d22442c4b8a8a2ed4930426c282558b126a26d391222d4a905dd4513225c264690bf93627d1b2c416a589ba3023e82ec9c8972c43487d2b46682a45595a4884ac9b95e5fc1f4579372fe4783893e13e9e823424c7f5f42264693e6e4ad04f9663c84d8911451943e96a0d48864d8c728a2865987d374c10b3b1e27c25c579561c4598dd2e52942c0b92b44dabe2d4bf8792826ca4a0a10bf89f4e5135e4a68aaa5e2ac1366096a374569332364dc8aa42145236374d909b5249b8bb15611b364a48711322ac24ca115218258a4aa0892aa222425c3289d18e4dc28a929422c455a723146ea160d949412e23c55a721569b92b42cb909948497807d30537505150388850929825142650b24c25d2104c9823d8929761122fd5d4e455cab44d1d05ac930508a2a5612b23cc724c2e46b0a11ed250ab9250da31caf9322a4bb0c72ac2a4b544c9794103f8c0afa4d4a110a46ca08d917215a2922363e9562364681fcad0ad24c558b32853303b92e2345984d89b8970be194468b357c2cc3d89727cbf84b9212bd390514c717254c428a915e4dc5989d4e5570669512422844844b8be14263a725d84988f2525fc2be31d392ec7904e85092118d5acbb5b4bb8933162e52f08f09126c59cb312e2845c87f46c9911b0548991764bc3da362cc7115650cb508f2e2144a091e1264f8a28692b427d1d2842b42aa4d91e2a49101a57119a5091d2523881524f833b1e0a9314ab23c2a4ad0ad1c423c54926236598a623a2b4388520f21944686e0450ca314ab21411e408930e22442ac851f41144889783690a10abf95f15f24423c9f08f2bcab0932841e4711665c809e358bb13a478b32d42b4d90388510ca3582593a03893a2887d1ec628978af2ec408c788125c13e3f9420c62825797f25e23c1fcc724c2ec5c55f1421fc2749f1e4994950b09289f1252ec59a2624a6384f8b3129129144a193e24c2796623c24c371524bc27cc7494284599320a125e4997f1f40c724c144810931cc0e8fa5783f81cc9f2cc408504929265791b25e23c97095b1e2862642646508d574235252bc4381f44dc995b52f2ed0b09789f2368596a0a10b523c0e22d44784312216c318730da224a11324f823c33b1e0a6af82f09e46ca187d23409e3e92e06324c5a92512e57a164d86f30519))
(br 133
(br 88
(k 9 25 0x1321212a65fcb695b264afaf2132b595d2669c8d91822722f2179225572d657d135251d1a24a4aa92f15a18e2cc574bb1851dc4a44f8af14217627c8106f234639a211e2acb50b51794b4c50ab2be23c3456b2b45fc5788318aaa8ac9811226746c4344b530e2b22b2c29812e6bc8ac91250455ca0a922ea2b29398aa685a84795689846ca38a3a9a68ada13618aa098729aa28a488513e15f234d128a4c857c4f9a22accd14115726c448b50ab0672ec548549363525a84da82a4a3a0b35545094515656a6e29a2fa8e8478af2fe2d4af8cd2ac11e5595a236418508c72cc17c4f88f16a68a668882746c425caf2ae59cc3a9a4752126a4b456a560a105314949cc0836ada888b92ba4bc9484a98229256a6e4ad1509598250c979ba2562b24e45489318e136c7895a922b4c10ee0a2a824dc8d93615a2ac6530a1dc95aae17212a1266e936194c292b15f13e2ae6e8305572344b8608ab8cd37455cbb1a4ad024d8f0b527cc11726142ec5a91e126638772bd2909f2be2becb89d11e50857c274832645688f0478ee5d8418b62ae2b220c31c8da925990a2fa52419a41a524982ed371395f4c78af93a0696054909f46ca1083126264af02ba47ab2604348f65a9a217d1665a4c71060c28d12beb88ad4e4344871321d49597226c093564d130a4ac4da922b20d15b53950431d4d1565152d0a109b1941ec4d8992ac59d2918e25e25e214cd35227cb31472541ec3683d9262cc578ee2d407b57d451564dc9788f0a131c44d7b0ab11e31d972ec29a949822fa25a12e5494565c6393731418aaf8cd1760992ac4398e252bf8b30970ab3345093e08d31cbf8c511e2ecad8be12e18e668fe1455245d89330258cb69594bcad0bb2525048a9331594dcd144425c3049f36525)
(k 10 25 0x22a335290af24a33463a724bc50499812b4a48110a4b45091e2b22a22bc4ad574a45052d2652512b294149485414bc12b4a45291e485152e4252132205212e4264a522a2349a95a17f1370899725795f26455d254e51d09f0b905107e578a099a0a51f55f04a15e314a92642646707d11a2ca2ae294629354dc990c58ea5445296a1472b29ba8297816d4bcbb18e25e628b515a16aa4913264488f62a20a955c508a5504314264af10a999790c52b42bcb523c0a0afe4dc5f4a112f2ed5718e428569722ae47431c62ca14bc3025093e4c84ac264b913e15926e5044687d214c50b963c488b555c8f05cafe0ae3785cb1e17f2e45d91518ea084c9354bc48a921592844882da5c98118eac85099a1721dc512640ba334991023e8378992a42ec184c516a0c64c91e57a4a13e28223c5d91a08d23ca92522940ee1486390a2844193213e334508de27a07727c990772b4429721321dc5c89115d27231c5694211e2e42e5494cc4d45286296d18e2e5412152f46d191bb18e2849784d9412844c925614299a94dc3b8508a905491d524a28c71152847765c2a4a48549425b57314a0928b6aba4e4992aa6395a16a26654955224264928b524415a2956d0630632643c9294940f292ab62da15a9b97f13e504ad9222a4cd0a92c65fc22423cb52da554c39252822bc54a6e5d8568478ee1321cc5084f12e2149298a31c132638851225745493e24a5789299a8981f4a50ae9132949793249415e514af285251374bc9c857a824cc5749295a1321d47933408c8f11319a4a45282343b132132898c219a2b44d1766385d84c95a408184a48835041ccac93349452427c97b2e25c478bb2264c83789915e25c26533204264ad0c2a3a5657931414a47557027c47a828e955141494c5051234314cd2a409ba3a5749931c5747d1521326291204b93231c5da3a1343686708e9121355d09f2b43e96a05731ca495503798e0de99abe13c4497928223c4f8af0fa2d44b8a924519444ab1a2094a4aa498209799a24a19a03c99a928c21f52f44494856a42558891523645d8b91293045a82969291d25a214909432725c8398928c615a18cc732e5ac888794bc4bc4f152364494c11764c80a113c8515a0c74bc992fe57cab294252608a91fc6885f15e5981221325da521328e8a10a14844852f12503290a2521dc991414bcb914a0a9264478505252e5394641528c8894442564c8949212e4ad0af1254bc56a665589493e226374c705c95627c5d9661691250994bc57a3209d2649e8814e45484bc99099494b911912515a5c8911529495627ccd055c89a5250cad112474a098234493))
(br 140
(k 0 0 0x0)
(br 144
(k 7 18 0x47496856cc50f62ecd1087252264ac92707326cd12d2b6849c62b0a8e8bf4dc25226e0c6bea8a17425ca3a9a332969793454315f10eaa85d8c52aa50c6894d05da5a534a31365a82ad1d0c52b46884a56526c26d1b4cc2fc2b24c98a1fc93a82889624f49892b)
(br 82
(k 8 20 0x2e8c22842ec38838a6623631c9983897e44c6f11209b29a2be8f9764b4478c108d2fcb50bf1131bc5d92a98827d1b27657c234c70a18f69485791e5989b2764a95511a8d84f89a2354d28c7b46c8d0ea26c28d3b5b426c598da1291eccd4dc5ec93097276276ae8cd47c2da2144b94624c234c7152899a20de05f1eca32349389f11e24c4d86f0da25cd12b5112565887d15611b2e410a0bb4451b1262363d96222247888a7228c898ab1724bd310fa2366c8549828e899)
(br 76
(k 9 24 0x11f3044d92f0345452921a23148e88f19a14334450cc515d31d1f1ec568344234c747cb30d127e31c1bd290ad0ad14218cc703114225cd10d14a454a3e13f5248f2ed11044a522b45096d1453446289f26cb123614605d85d88d4a46686518a4d89483b929234d105091a176a18770aa6384fcbb03a27c8f4441824da3658818e5b4c71662ec8d15d5f4478cd05198e2ec368cd515110369764d81ecc7474b12723645c91b6144440f65d86b2344d87f18a4e45491b172364ad49447406889b1423d84b0469a24753b28c31cb30d146c31cad16a09b236448653041c4cd0a315244c4b84289622641810aaca3a3d8cd15a6284d93b236346a38970a1112b985f48d145634a696d12e6882a89b28e928234d116d284534a293f2a249c7b23a46dd712529a18ea295a1a22349290a5da2258a6e23a9e892a561822362369491f15a1464f8a14953501663d86397623c1a23988f0d12ec638c50c74ed130cd4a5110bb26c6c8b90c2a228e92b29247c8d9629682923142a41422aa2646c44cad1370a44aad611a26e2266286d2a2b598e292ae823c4b98aa084685498a1dc1dcc74942bc09727d1311e6282bcc74943389313649d7904f2cc6146387712a4944d96a11a346564899125da225893d1724acab)
(br 138
(k 8 23 0x24a468598a34a49a82362b4b949407728c5fa4a0ee5989330408d4a53b0569662856b17e17e4d88f2b62da18a438b35b4948a919a689270579a29d8ad8c224e4ed4105f9a24ec43a369b86f4440c72920de94a4a14d12e0f6508bf4dc54866a52688b6aba46d111725d8a0857d1127626cb6a6e24c344c7068a6e5189d1728f80b4a306f1ec9fa264acb111118a4bc51811a197564c50cd26c2a537166136948bb15911a638549292fd112c49ca4a2525c93d2565585583a8c12e47d11102d288a925348d8a3504bc9394dc8992b27a2e51d)
(br 88
(br 137
(k 8 17 0x24cc12562ac1cc5593519a2869c95a0a18a69c9469285186388f0950f6a48a49561bc0deab87b12723d310971525f8a12ec12e5585195262830a3885196aa28234bb13e0e64b95a16d2ecc70ac98a5582341a4c52b4638a615624c638ca2f60714a4bb09331cad8629562fa348a92fd2500ad1ed2910ea28c231c234ab2cc2040be46a9a234bd8872ec2ed9b08562c6289bad63d8ab85f8f62a43288724c10228c5ec5ed1f50c25cc5292a28a94ec2ec4f89331c2be9d863846abe54cbb13b17623e469462a493a520655ec5f82343a8871c4bb24e2a4b312d0af9462bc4f8518a1abe3d89c98a2865d9275155b34511)
(k 10 24 0x59851850469276608a4a728d8931424b4558b90730389361a23d8f217e6c866a924ec25c23a234a112213625c650379365699a18a428acafa2a45743c8691525f8b52ac2b22fc9b16a344608710fe0f61a4c512650c549020af29a6893b1b2194558b50b5304428a928c2ac19a314ab5240b699a4d9565f4688710fe50c790d219a5491e0379360af91a3983193613647a921365fc26ca68b357d590599690de3995711e0f6ac94d276a1a8a2a4bb0468930e221c4a89f0a197e4d9662d4418328d128c55c4fc1c40521dd452347b13f55d43157574bb0650e254813c9b0468f659b1615a28a5f95611a30a5d8af9361a2548cd4ed29057d433165993b0568de23c05a46846a525f8870af8ab97e505430f63192f2ec1845f82c98a5598e8882ad2514609d97e2ac2d87710609b2fcb31714b45083b9469286096a2e45748e85496a4b4c546c176a986286124e18a2be315ab24ecbaa64ecbf9a715e23cada6655811e628c72ac5f80cd5057f17e4d8bb09f2ae4b4a08a92acd38a4a76308266c1afe2fc450558bb55cbb94309b59c6f06688d2ad2f46c266bd8a330e46c5d849d3318a5595b15b57c11e99aba50d4513b24e9485585d8ad89b15f65c2cd4318aa494d514348d91521972ceaf9431450c2574bb33694a4a10e57c06310e57d831565d8d951454caa89f5349d82fcbb11e3043365d8f6152d593b09f28c55a521768e8a983d97e27c608c509f17e10ebf84fab611ed182fd5d4cc9b09f28c314ab11d4bd1b0ab2866396a04088557c948ad13e176598468bb25e4a4a354c2d99b0a326c2ed7b055d292ecad91e17b25e5185f97b2cc15ec18a9abe1d5432520812344d8ad11e1364392929a5d92718aa283da7617625ea188f0bb0bc976a1846b46106629671ec0f65f9666383d89f24e29a1d41d5672764a493b1e5dc18c4f92d34e2fd7f0a34bd1b345114c428c0de8e8a481947b10a2fcab1466282fc3291aaa8548b29452845ecaba3a535310b3149334638c509b0c25f8a31c42364d83d89718e558b306323a2acbb25417e508508de3144506f05099a989452aa5345304393627c26cbf0e61bc14c112a688d2fc26c5f95a11a3684296631cab0a299a474254c109b2fc6102fc3088d15a2bc8f2acc506286f2ac2ac530b626c5990628d330948bf0ad14cb30b320c9d8548478ac9424d8850851525f8950a10792fcad2ac1665f93b11415a2fcab1bc2fc2341e4bf26c9d9820ab1ecc709b0532b4a31692b26285686f1360debd894a7e11a548452ed250bf1452622a4629121122ec6cafa0b6364950a94941363151b13128c2fd2504fa36aa8518f60ce2a4ab0372be2622d644aaa27692976a68988c517e18a938a124a3051d2d42b411e4d92f27e27c949461462bc4192717e9d84d89f09f28d1b14314d0bc2148d15728a18a9c8be2869f8af1363d8a19272be1464f8bf09f46cb30b3023d1b26c7b33429a4bc6327e3345685f813c630ea2147b0de2be9d898a524685f86f15a23c9f93625e11aaf90e0c628c23c872a41bc5788f49cbb345114dc0b317e928f62729d94b04da6613756c4a4ab9331425f45f82bea4ab6a2936928a289b1521ecd12a60c2344c7131056ad25f4549530f6328688ad31d7b05684ec9c91a31436a8a28aa688515214d0894ed4525cd10533044e421c9b13e4ed3309728a5a825cd116a2a4988914a42be68aa615f2866898e5189881b52907b1cc40937046a5225c950de10231ca108118e56a4a03189b20455d4d0ea21c55cc723423529094aee0c62be1dc7b515433444c4a18a196909891a9495110e4084a98e26cb50810771cca92ed1147c4952b))
(k 6 13 0x9c93b4f45b276408ee4741147b25a214a349450850c9a93925244d2516a1f4b30a326623a549292e496a4a1729c889122102508ad2ac30423e9494111a28426ca923a929261394ccd9)))))))))))
(k 0 0 0x0)))))))))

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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1.H3 := by
  intro c p hlo hhi w0 w1 w2 w3 w4 w5 w6 w7 w8 hr hb hs h3 h16
  have h1 : 108 ≤ p := hlo
  have h2 : p ≤ 108 := hhi
  have hc : p = 107 + 1 := by omega
  subst hc
  exact one_case (by decide) closed107 (fact_or (redAt hr) (redAt w8)) (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt hb) (blueAt w0)) (blueAt w1)) (blueAt w2)) (blueAt w3)) (blueAt w4)) (blueAt w5)) (blueAt w6)) (blueAt w7)) hs h3 h16

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1.H3 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1_H3.result
