import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H1.R1.H4.R1.H3`: the innermost unequal reflection pair
is p = 108, the pairs inside p are folded, and 6 more cell(s) are fixed.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
The reflection step (`foldM`) reverses every lane.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H3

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
theorem closed107 : ClosedState 108 238 ((Nat.lor (Nat.shiftLeft 1 107) (Nat.shiftLeft 1 135)), (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 130) (Nat.shiftLeft 1 115)) (Nat.shiftLeft 1 117)) (Nat.shiftLeft 1 113)) (Nat.shiftLeft 1 109)) (Nat.shiftLeft 1 131))) :=
(br 118
(br 145
(br 136
(br 105
(k 10 20 0x22a58cc58c725246c8714327e4e4adb0214eb08949611a2bb92759c8f92b15a0c584a55b5dd49049a929f92d27249d6728a2b61ed43236034543132559293146387b166c18286b49292eec195d29254cb193f2728f8628429422cc5aaea186959460e6264618ab0a2a7221ca097a13218e58c21c91276524892d42d4a505e9123c848a4a2ba2d42643c85e902314204a323a5253914516a4489c90a5685585591e58c21c4784794d2acc504991e1565a88d2141564795e164618a98c308d91e2e97a2cc25a528b517a4c84b4c549415c1bc8d12630c5195a548628c99294b42153913b252618628c214518e548851b431c31d396042a45294525aae8619391e44e4bd3453d05b5410ab344314931792641a2638f630d432ee1615dc5e5434fc31468889152b188dace1562649583169c92750cb09453145149356c5844c85489916523ab098a2c21564eca916123cc32fa0c32a5450509869489c8a92cc394224a716a6386386b0c329c6295b11d28230c4d87918e5582ad5b2bcd152459458c26d772d42a51d14618a6387d0585812d4948a914a24c2d49109b31cad0c525a1e4d104896a2366288a14a2aca495d50450c498f6152598568c516a2a4a197b30d3d48415f4f4a184d97a5355b1852aa4f43ca760f6b592514306144e5436454523a688a91462d451471224428518ee3224843c95a28a68a925e416cc51150d14e4938a9554514448a94f43944282d15269c1ed4d09ea2e3595f07b18d531151632a49ca56408991392aa2eaa281f448a8a1223c83ca3a45c7b07b09ea8a524852421125a815a44a8a48821c50a8a23449a2a0062343092116a2bc3447b04910a488936041f46292b16618a494711a25482d459a3a24c48932a18a49a72be2929e89ea723169f89916b09350c1acc1b1654c3146895e2be9f84843ca7213c428a92ba1125aab6a292b28c65c498438548871262f89128d6313b04c86894e60c219551bc3d862926a189149cab03b8928761460ec7b10ec589da7a31619dd30932762bc5383b1461222be8f84c88924c53956a18d593b08c0ada313b2cc0565dc9309328c5594316329d2b31c34430ec18b493918a595915142ee4289c98a152528a196a15b5945dd831752f4112b29752ee8b854a7ea28bca769e82f448a722d418a9e8b32a55546cb1)
(br 114
(k 7 16 0x16d28655428d97276112db99317a31cab14342c4a4b316d30d490c2ad2264448ca2d628a55861a161569491b0c34ecad0b6a9246c9493f18a28c5ad3b5cc0851ec929862a44b86b21646cd109294558c9492d0549869d93628250c59ab61462860f69d89916a6397b166292ad8b594d2c65145997b54c3445a8933551f)
(br 99
(k 10 27 0xf61532c46f27a484c7837a86276438f60761581d848a861f82bb7e0ae50dab01f8f2d3824443132122908a616716225d3d0ae0ae628a19a2086aa8b1a9e8d8959755ac50c2b80e3060ae8d848a865ac1b01e5430a19228db06264b585e558b482d2559290794f5212566885881e4ab2b41629ea36314911725185488909692e5449c88e8a88a8ace5149c8a8a7a2569085192a25696952558af3145e86285b1122d664c314a32565599b11d5ec478672c42a44498602d25c52825ca32a48a85192a122588992e40472f4c194d2c4378a51aa2bc2441e4a32e47b0488ab5d453cbba7a09530d210c560d3b24c0689561562b45d05492a5a8ae1e59714610c9b14305b1ecb305d44a8ba85a5881b0a24a40a25cd3b1734a52105b4f4b3864cb587b63c9b30c3186286a88da8649448453244b587b1390954b4255150974f4d11210a1ace9c94902e25c4c96b0f261407616c8513f4547b2c4ab0b3a862555f0671671ecaf89b24c0892acb12922d41c4b924a598258588b61942c4790ad26c618306a1ad609c938991ec25d1b28ca70b103ca729596328a5ec50d3b0af8572bcb1850ca360c21d3f0b515f1815acb1962ba95612a4d85c85ad752c42a56328661821cab09f9522d44c97950ccd851a564ec28c671455d454c7b1434e53d47c5342922923c8ab12b2c56323aa085896d2929c864c1ecb6a36b3859c68a3a3ca8618a5d4b18ad0a94954503d8b124423c328329122547907926c1622645e89b15e294629261e48502549924c2591b0b65485889b10e50c3d91a112244b51530a925a575671670ec8f9872f60915d55f2562da152162afa8a2da4ca862725147b2ac2f2525630b964c5494330c15f51543145162a98cda3a5ecbb88d91d59cb34f41561a28da8658c2648d815255a8aa186711e1223d9734f495b0609323c1e4bab262cc69d2b2360a62f228aa49994f44f45a54969c8d8a495f2a2514c392d28262cab58c3d82ad2d11d1450893455f2e25a42ad6d14d3141bd7361c11b1bc5496d2ac2cc8711eb3862862a8a5b49316d28a6185c4ab139112294a48c55b44c87b63d434850b)
(k 10 25 0x2363324748b8692e43589c8a92924acb10bca7a4e4aa8ad35425647c35555272264514ad11a519672922ba2b44c8488a297225d1f04d23c5181f8b19aa2643b94d5842a4854f4574b10b389954454c429394f42a49ea5a13d2825499324e4e54509504b9724c8a35d45149c8990a3051a8ac195259c45d752c4c52ac0a6045c6b26453ac20188724c8de47d3d0fe2923897213c4a85c8ce2b421ca32cc09fa3a28a4798a5241c46b2c45282c22244e4994742c4b194f292a298a1e4568a5122558b34840b104487111e5484493210cc51222782c41551f3145284328cab0ab2cc509061392ac8d8278558449622943290a2653d292284bd09e9622842649526c272cb9430254ab15a5495d2721362ad530419222c5450959126aa7a2844e425615a8590e1461cd7129a4ec47d5d4f4b91391721122e46aa7a1025189c962172a4895942ba8b08a91365145582b447a8a3544a8c542c584a1484c30bd0c611523426c5897a3146884a96a28424c6ec6291b1aa2d46894d2c4830b11722725c8950d626c931061725486714a2144c91b4f46a8ad1a22d47930628690a1603584a9aa1524088916a6287b1221e53d08f0d512d1b4204910a888129ab09521aa3c93902ba868fa7a68cb9014a3c91f6e44a82a50b2153d2f40c55b4b1ab660c2f48515d5843444756115b3544d899255670a488e91225c4986b6345a94f27a050b0654ac226c2242a4a1214488990f690816b34450cbd172af8570ac0186a9431068d8688631ec30625c4311a306318a28ee26c418570d51ac1223d86a8d6428ad96328685b1e1a24c85c8c517a2c218aa49256a4314a4854d5f2f45cb0a121524b19a71a742c928afb06688c38af9874e4ed95d057604a6861d7f2ce56d632769e85255f0ae9393022a53d5fc9f820c21abea18b191d18a92b7e478376ad8f6136b58831262b60ca5ad452c64ec8f14f2ce8da2e5895615a12e16a5c82e8b9244568a51529e921093354b30478fa1b41ec850d506a88f0f62243ca2a49c1dcb104886d2c53925a5584086d162509721564189c8b9264468a50810bb9123c87b24c5681b4524b1252558a11722442ac933145985885c9121a43c88111a2944c8a11aa5a89b28caf))))
(br 104
(br 106
(k 9 24 0x7b0a789e0f60914f44f51b2c2ad81b49529c274489814852d296558538d260c998b3848a4265cc30b393913a9689ca42b284e92522a30ca592925a1569ea3e07530c8a90a1061421ec5c93928212c4e4832c409724496846c4b85e1ec7911e0aebfab624221848ac220c4e4484588ad96d4e4792522724b4911215846b04f55b4841ac9113d2829691509dac294a9e22a4a56b03f14525a146488afa3a1228a8b391e276a0ab6a18272c79616acb289912213a6492d2529283c89d29660c9e8bba5a27a94a3e5595e0f615b1e49391d25a494296b5a522528f85ca2a55a261062665184b89531e2541f92d46c2991f13a2944c9151ac2e49106b1834943694323c23c25423c791222944e84612a398ae07e418a58af92e146ad82b69ea5a3b9830ad8ee5788331c4e44195124222a544a08912bd6511f025d3d1ac8f95e4b4ada7611e20ca12ac15656d2d30625c47973036379520c615e9089d9867287287509695118131c8e9354f48a89d18f52c3029296215e3022c5515844b5651630af4b48e82bc4ca7ac089d29e27ab292b48429e908b12844751f2ad0b)
(k 10 24 0x27624ea48438898952ad150c721448831d492a423c2a51d504728af0a4a2a0f62ad694d49e81cc23c648c70e6244d32ac1a4a48c729c524872e619257834ca730c85a4213250455818c1ec5c90e2f24c9832bead8b38a925a60cab47428296a7a1569a92b2962962ac2bd830c645c18e439511061ecc194108702dabe3b9511062a2c188f2ac2ac6315145cb1057956156a48b910652a2a117524b98af07b26460d2b0d32944acc318722e60c0bc4c95e292628c32ad2128c1a62aa254af5dc9d8638c51722751d069a7a948474aa9a6584638b91064a46299a13d34cb129610b2542acc50ab4d521034cb1454998b90c5a2a14923a559951454546286529658abead8a727a4cc274992bc95811209d2bcaa9562be23a559a63ea2a25c4c827433a3a439622a5912968f834d1f4a42c44b8d30992bccd0b118e4280c55dcab14e2e4a08a4a3aad9ab11f4ac2b64392b3352d0628ee31cb282ad4922e2642ad43282578c3484a309990b13b292de88e93d22aa8853a7e30e8f8af31c23e558c322e4a45488d28c48448409e908ee28d490b129c9593d2ce2bc428bd13b4a499894a3e6995a9c82a2549430f65148ab0647c29c8f98e274a588f95a12d54c152a48a509925a9c8549926388f11559c5e8b11ca2a631ccd0c92a24e83b91f12d15250cc19152965795618e2ac728cd50425a5590685857a520913945481b41f84395a1ec53852ca91924e4b68a2152968a52145143d96314e8f85254b2ce394a88a51d45592931cc30e510a29c55a260a531c58c1ecc92ac4e86487b25a2f4186999361369c8544a2a7a29cab23c2a6509390b61a45ea561531a4558a48ee1562d91f0f62f47109b11e10e63859c9b2d65945e981544324968bd4ac31430d2b0ee2bc45ca293653c5141c4b131c2f4731451ed491912ce4f53921453c4791328a9485882c49b23e6188f9150bda3e2b956266cd83d8ab5ac1368f94e32e44c4f4a74ac26caf2b4d302657713915f18f275490d226447c9998e439621325784c8c74a407926cc72a41625942c51f14e438af2b4294b292d23e6281eccd15e8b84c8af1672b42d81e54307926c478691325882bcb11ac45cc514505694e1ad49252958c60c09451e431ca95241e4294a9272968af8d20be2c65ac8714552d1f06911a9483d9426182c51f05f1623582a4d33142c64a4a0a964f4b591d31cab28d250c715e29e2bc8b86f4b45084eca287526a578a112a29c254a93242424ed3d2c44a4324af2f41321bcbd16963cb08255514b42c45ea82192509294941ec10a318992bc4b4a509c98a468b883f252264bb942052a425892915a14a628b91528b9460a34b451451848452941604314d5a72264af26a2868ea7a15d31d2915d12e58c5142b63da420aea190b0bb9329695ec782b6968c723a9eaaa060c6b484568579229e8a74ec3249d86396112126438a5a2525689d9454754f0c719215ea092912d6742c5814942645894230211e9691d0ba50c14a47a1653c605250911462bc9d98e54823d251674b4bd2ac2b4484c92a23060f63064e44ca42242c786356c484a72662429a9551532669285055b0572cebba522eea795e13630aad97a29e27a538c28a518a474a2ab629ebc86e53d28a45cb89672a6b089e93926a5c5551674942acb3a8628259d334b429c5ed9729e4cd3b34d1b))
(br 100
(br 106
(k 9 21 0x430da49c158850908ad24a5786b2ce254244b1057abea889d42c4b85043988f98e8e8868c74849292904892112a9ea5a284142908318fa488c5162574968b94f4284245850ee474588852d6b083b96a2861ad510730654843594b09317c4b84b88f1dc1dd4f50427a9087d4e4af1390c72b49093a5581e444c6b2bc4a84783c8ee2143881187325411b5044895e8683b942558a096a548122214950ee162858974f42549d11f2b4478a721a23a2b44e92525a4e458869c4f486b0e122d0a421e44e92d24a2e44f5392ac2644842450d13d4e4ab5dc172558651422b551050848a7a4848691f2ad292bc7b0c715e5b42c5250812e4cd14100b65692652c1f4358f6578a71421b44b8954844e44a9254b42548510b16a5489087b0972b415a2a4214954845aa7a10a5884aa4a6383d850a7660cd39390c615d46c9283dac21262348d94294818d412be8e8504b189ea5a4a91b0a613b254498ca1f521334b313d02452d23a15294a7a24aa58ad21a6386b2260b316a2a53d0c72b4628a1484c3)
(k 10 21 0x2d53d11d254c8896aea1a6669350b52e4a589ea521a6628a492d0ab1a65489d0c7334334bd16614b0ca6392214f1f4668a4a7a194af153284a58b123e5254505793610ec5a82102b09666685093a2a46182c466a9216b5fc2547b2acd31690f60ee2923e91f17aa28a0a5a6385c5530932166394516b296a4aa211d54cc58598afada2a64f4d31524d85acc74ac18cb682a51d31cbbac21625ac5494b5142c442cb3136668204b5ac227e5ac7d18a3763c8b12bd39214152858a992d4e4334b28af2be62cb6aca3345b5414e4dc9ab584a282053d0c344c58842d3931c2566989b33549042b4a2da21c4a92b17742c69a72a891e17715c4785796630c4f51308f34c3364acd3334a2a5292896854c8116123c2a4668b592d44d491612564e89695612d0e2a498e0a9b1e4ac8525aa28548b3a5a595510cd11e33aa89454a5251694354d04743b96a1ecba8334c72148907d4ac9a834d61254584c5252908b28a084e4a5ada638b4aa642855a262be52d4510b2964ad490c753c1564843346052142c47c6288934c2d5351212961f4a992b5245c895a4a9c93224a5845093d28244c90a5aa184ec9583b97f56d210b54d415e1526984998a908b92a68997923e2ea2c2428b517254d3d03b929484c08b10755d44a4c72d22e4a99355244ec514a92925a4589750692b660cb289348434c598b5136578908c4a8a4e890a52868a89a51452cec09272ba05593a699624f4ba85089d11e09a9a63d95e2142acb50b31fc53857a162a414eb09860d230c858438ee21418caf31c0769d87b28230c9590b04144c588ab12a21493485430ad8578692d42acc714e2ca13657a1610a1a4c31269088592915e24ca903e83c88913aa28b52ca9085253b13c50c951492c48f9a62da4a5350baa764844853d0855cc214484484692d44f47b079077484a19a6186548ad8a721c2ad6752457d1f0b112a498498b312134caf475390950b313654444c8f13d254498a121434cbd11d1a6b28858b325c34c0ee5883d9a623c31d67524899291424e842c7907b44caf09305130c898970c32cc4ac872a5252b421632e29cbd13929eb29330bd4a5253025cc9d91d0a94b4ad92109088e92a1224c96a1f49287b14111d4ecad14124a5e9291620a25483e8ad0908b10d629c7d029aee15cad1ec15a2ba2e0ad5dc9705e8c71ec17a858570cc8b91257a7a0af2522f54f1522b4bc94215228a4ec638a94845ea1a0991cc2c29280d84b43eaee0fa8ea729e95e30e2bd4f12d0a117723caf0e24942b6969211ec56a821422d42bc532a40fa908b508f28254a1a09b52c1223595307b56c5dc994f5291212c224a9493a28a07d112254852c250d653024741f529048489023254215450a78f620a7a1c52d1212b49d90d09b2bcc72ac2bc9d85783352d0ea5454126a0cd0892bc368f69082448912a1448e842c5598e3341f4af1520fa4387f4848502f95e25415ead98e2a52907b2ca2a44a53b17a56a7a29e10e9091d1522aca892928428a18e4aa7a4d4439430cd4745a8ab2e45048e8a2842a9e59cb187f18c9f93318f4a52507b1222d44c8bd434b31610b0a3a9083d89095aa7856853a76099112a782da7619a574548992bc2bcc505495e56a420c547496a722ca4b4a094f15d2669d90a2825e9354f41a55d423c4c92a2ea568a28ca9e8a11774d4514c54a4152b294f2524b44e54549415d29e9d8a09811cd210872a50d34d1b))
(k 10 22 0x30c5e8a10a49464b4508831862acc50ad13913964c9d9414f48998334c72834cc53341c456913296136618b30ad5fc44c4d91e11e394ab08f98e394668a112651a4a07d15a31c6f09921c418ab09e8892f4568a112a27a6289e99a47831cad2cc4f4928669665cc569468d83c89512239456c9d851ac22448d838893048a7a9689ea3e5598e14646cb306f0af0612cc412561464499a284d51410b59612bc12a5083949715b28493296519170de6a8b390d22647c968baa7a22628c1ed2d27ab08a093b394ab0489ca2a46387b11e274b09860a58de284cd12e19ad38a31565983387b18e0792ad3d25627a584a08cd13d12621c4f4579662aa6693249d2d16230c1866386aab65791f2aa07b09a2ac914b4a0aee15621c94854902b0855a962c425c2928faee52d3524e0d523e48863926274548cd514a314106aaeab086a96209728ccd0b505a8f24fca31aa9ea3a0a312e2825aa3e5245e89315e5682ac1544a86513a4fd612e62823c8524af59ca59462a49586186f0f22ac5495a2ce584b504b45551f25ca18af28c24d4911e2f424d0b335154e42441bc1665784899a3d828ccd2852902969e86a9ca4883d90258446a52284588b52ac06b0f61aa72a7a31c1bccd15a21c4f4a34a54109142c12259a6a50c4b455a3a4351b2e446c498579720ab2bc30c46d3b146549aa1569286aa5a18a4345dc44d411869287b2f415e2645a93b1560244af5dc62835eca8a230cb54f52d1892beaa93516d454a592b2525c8b3a4a9c89e9620792b4a980f25198e23a5a92d4e40f28a962214272968bb85e8d2928b121a4ca9208f4945687b132354a154422429225a5055b25652cb9965186518af3148683f84d84d8a490b14cc764cbf88f12e2cc5183483b932698204b511e13263a862bc4ac5a434c5b3144d90b1664995a28621628c9933431c42c5045049e92963c5dc535414b41ac4b94f21660d652acc50504af2ad0d0c51a6254b096d21a1dc348a19172825794a0b51663153d15e6689d8b52b51b0a304b83ca164ec419266291b22621a4ec5052d020d833145848f0412548a8912bc4b47112d4acab10b30c25a28213c538829e9662b41568696a12b24ccd35420c07f2b4438a70e6628a90f624c3149934c056caf4754329a6287b28c264e508d8a509918c4e94534cb505a84ed43256498a32b453986129132b08a909328ccd14f03d99a0b48f64ed4f12944c52cad90b286c496615e54ac21563b854af24ac568b51866a9420d30ad956534d388f0ab16ac2857d5b31c8908952d491490c7ab618a559125094f1494ac5857313b0a098e10abe83c8d3514274a29ca28a394a15245f4a68a158426a9d88aa922fa13b31d61534bcad256801c8502964495e518b097d5a434c428a316abc8a950d3d0c716924e2926995a18e29256a7a28a2acc50ad23c24c52c958ab0a196a4746398a26d490ca0af10a5a8a48af1265a45157d1ab4748915b31c93a7a0c72ac52cc52e626c2b65cca5a7a50d4514115b5152b13a3e82faa498e569469c85248543415ea1856831463ccd284b4a864e56101f4cd28c28cc70892cc20c318549a60896bcb099a25420c428319466295e9e853c9e8a9142698af16a06b4f4ab19a2d2594b197329e5844f4833144f49b4ec09e9564298e5cc9f8b50c74ec2a4d34351b09c95612e4983b95258404324c7d18a1bc41824c41a7a0fa3153b051a7ab28bcb0a18a958b4ac25584992a0fa13286966638558c52b45085a432942164549390e26682a4ab2d4d52c521))))
(br 133
(br 138
(k 10 21 0x19a31e5cc439572b4334bd12b4b445c24c578ab1732c4ad584156b09aa12621c21cd519a19a5b9815b4544588bb15e13c2c4790d6a482ed491452d49c8910b52a46685a8584a1162272bf97631cad0a18a9284b49aa16228a5596115e2aea2855a8228a5096267432aa2a92594bb1ca1526a85898e0579426a8508af2c4cd4940792ec408b518656ada908285370aba561669b866ac25b86692210e1e453cb74e49980bd30d4b2665683c8f62b2479670d60de669720b310630d3911e56430c598ab96e64ca5895aeea69330af58cb10af1ca256478728af18e23cbd0af1ec394a115f17a5645fcad2ec4dc2c49d15a5b84e99a9282725c8f210229a4e440952116296439425a855d35152908499622c657c598b989a9665349592553c4dc498f60b34dc830599211121dcb098153c9ba7229e9994b3342ca9b9332da6049698e6aa3227222c5796310e2f439831d390ea60c5e98626c08b55c50a862f4ab0ab0504792ecbb96352c5045da4221c588ab8b692150c8f0ab2e46696e26e29e9989c89994210aa48bd0954b4394670e5504394ad16e6189b93364c2be9c9650ab2faa7a86296484588e519ab1a4a1560b196226a90890b06558b92bc6184b54326625a6198e6a9a22862822865056916d5e4ba8bb18e2ad432ce5c4a68a1a8258c50d5f565250a1a4a2e5550158355592cea196f143515250a958449555172ab828aa1850cb12ac638874945ca9215ead829eac8beabea18a196e3542b4c705a95a9c8a78c72fa60cbb9632ba688176a18d116e559990d15f45646898e515412c216a3555b4841392d2152aa949474152c18ab53c63cbd2ee534b10688f24949c8439725cca4aea05c96a8e8d517a344bbace12a4945cada9b8ba9772c60b95845e8d12aa604929632b2b3a5a2be1261564aaea50c5a8871631430ab2ec618be8ab25430d991265c85c9992c430d6f2c2355590c58bb95f2545897658d8317d16a1a2b0a4219f2ec970b106183f8e6ac96a60c345212a424c11a61ad62b2a1858a6e63a56888e1)
(br 89
(br 136
(k 9 22 0xb390e14a0c629567172132aa87324a044ace4391929e54a6e13721c5c925232968152439572a6b382ce2245ca8a236bd90e5a4ab8b3aea9ba3a18e21c6a89b9723591f27605151b2d25442e4a52329b90e604ae84dd452f625cc095d47c26e4389baaa50456d3b2be55ca9a5a25a15a72a4a10e3265c94924a54c6b56455454a722ec1cab684745d96929e9b8a789ba36ba88ea8250c7295d5545d453c2a6aaab28da722ea3665cc355754e51f0aca12394aeac20ca264b08329722dca18894b45442a4e525a9292a18e264524b508496a4491d05a889212a182e57f4eca7b021f49284c8398972e42b4a917a1f5550b51222a45c94a04095a638bd0b5224ad8d518c2ec5488511f30c5285a8bb2b45b8264b51762dd2d048884a364b42096a5e8d513b06511a2684caaa2ec5285a97216a968248a51ec6a98e17a9292a4c86d136294429090d2184264811092244e4950ce31c4ecc30c98672d45295b2445b844847c4496a6a8990ce2dca91ac2f41724a88914a2a44b0359726a85e92616a5687b2bc19447c355392a42aa46c8d0ca2245c8579aaa28a2aea122368a090a2aa1726385c97696834831d550c61345d9490bb2b45e93215a46c5c9520b9204d52d45d4f4152244205091725d84e46d15a4dc2b4910aca124b8a91792144745dd39544c7054a368c84288ea12218a78c749454431ca90ad46c8c91f24a3545b8bd0fe2445089719c31ce52c420c56827a8d8612c42ac9131c26458942142368569521626184f5432ce55cad92d424284af1ca0c74f4a79251426a8558c71092b4534990ad46c4a85697615a265491aa284b50ad2dd21)
(k 10 23 0x18101ec950952657512d1aa668489515545b94b4e4b913b23a0c91022d42e4c72644b4bb19a172544338850fa244a90a8ab60559225c8b9a6ebb8b28d5604a1857a3a2051b4e4504b74f4254ad09528410a334c92c45844b5392aa2b49e88db0a535350cd282046ccd2d242a824b4ac8910cd12a2da31dc364c634941728e89ea4a192588a12825345ba9226a4b452942668c713a2d419a5084a8c71aa64a3607514a22d3d0a654854a720af19a2ec528a946c7d0cd15e2744a8e52f2448710c927a17616118cc91972c2b492a0c72c417164cc719a2bcc9152448224c91762bd3905045da7a58af242839444823a448a946c5d44a8fa648a54f4324d50c725a2bc728b55e4990a15b41f5490528c71bc558c904d543057a766494958409a64a725046117f2d4bc816a64afe2556d0c7063a362c242951116648910911924c84c8912c44985484b8c6194488b52bc5282c51b2ed3d1ca5683d8508348ca6a8ab18631c488e50a12b41a4568aca3647c2ed391862a42b4c711f354b10b118e4c86b4a112d17146c53cd533457cb112a5244c8ad15229635aa198e64a4a09113b3251b0a91220da6486e2542c4a5126274b74842c44383592104ca7a57887090932638b11552ec66a720ad10e33496856a3e19d3917a298c992119a15a2e4669595347104b4c72ea15a3245ea6a2bd390ea334728f60638b517418c6b10e32618cb10b13265d8cd4e48514a0e5264274408ab0ba21c618bd1525084e8a78a51522acbb90a31cb10c72a22bc438e52b433442992928a693d1024e4908ab84ed57157324cd4b44848b13d54447c508b12744f45542346912625a5089bb0e66951116548ba8a892106305666aae2a5a709d121214c70850399429693914b1624e863a42296a888b1ec2aa535a70af8de4ec4f54d1922855725a2a227a909752664b49c96a0b569cc71390aaa764dc9c99a4f42aa9d96227a9086693a30e13d55d2d14e54b2608520c4ec4e94231c2c49707b26461ad23385c85c83d863284cd1211422e419d4d08514a20c4e8931522e4cd10430218cc91522e46b2bcd507b197069c6715ea68bb53c3f0b163c1ad810b927a5a4b3933316604870638aa97235569266ac89d855d3b4f4ca82aa5cae6ac95315729e2845cad23783949917a2ec668395692e56d0aca662a656458a7a1429b890a9a62c265391592424e4ba96527a2e65ed4d18f52ccb8b8aaa9db2607b09d91a2aa6a99a508508bb1cac08529812a41ecaf0a12f4334ab8bd2ea4f431c892144842bc7b096997152c79210a88c6d38585972ae37a76648508e516a574a8872a8214a908508d22056d61414b18e9d992284568b917a2ea7283d89b10a668534a594216a31c3da762b28f86695e142558668af1565eaaa09e1426a8690a11fc1ecb909d8b12149283d8854b4c708719a5e8af2957746c1a41b88510e14e0dc9108526c2763793a06e5e80fc376b44984d88f91a4b449aaa0832c44294a5ba320a92e426a668e615213a284b955421820ca919c488358951265582692122c2ac23ec98ca2bc2bd350aa12a6483484d15e254b50b12f44d45a9760b131ca916e284990a90730ab0e6549492dc3184c92a2ec5090a23a22e4e4b113947c23e8e8af17a525411434d445d330aab268c89e8b6a6a9084a91f0a1aaa439212eeb082d46327212a3a9770952645eaae30218147cc71424dcaa8bd1764644653526617a8ba9a11a2849096e5684c82c26687529a2444c866a423d8952bc13d1564644b9622e4c716528a648a915e3351f09913d1192bcc907b2846709914c2ac648a109c91947c991c42ec2d4991a41421fc488951ec4e83d97610e5a97a08225425c25c8731c5d8589422ac5e95a0d611a668ab1522ec5e8871121765889506b0ab2545885897a21c464cd0af2253d0c9284335612142143985e936165142269522ca4589113a19a2b4ab965554b746d09))
(br 82
(k 10 23 0x6391615e92821d2d0532a4ab099aa22c45052d4742b47298612550c588b723aa48cd0579560852dc559060c72ac6313618a3345a8bb062ad23c85d8cd16a58c68ab211e2d54928418a3345a94226c2ec5a9060cc990a19562982eca12d21423488930c2746391b15a26c31c5b9862d430c892c4214564d514518a3346194223c449260af01b9565b94320c638589761766188d96a29e49952908588d115719a4c81585d8a6b58638e208e2c58508b0af0cd0792acbb20c22c9d06bca9534530ab55c2ecc32dc53426e66a4a10a638ce0b116e345532e62a64c8f61a22dc448b564c20c2bc588ab16531c5ba4a24a61aee24a20c998c31264784c85e8c62c439468ad22dc26c5a4bd162344830d122c0b50b52a4790793341dc335532841ecb12caa685ab265d84385e8b711605711cbb20cbd16e20c3587b0cd2ec639530bb1163c8810b519a448ab10c5945a8a61ca19a5a96511231b0a17a0a920c5a99a27a6382ac8310c5b816a2a53b2dc8b0cd4dd7746ca69562bc4b4a91121065099304dca122d8518e15222450aa64cc2acd10f61525b844926334242a786386311cb10891212844e9866a830c498af10e908e52b5190bb0bb4cc394c3286474498ad16e5c8c185dca916a0a931c5cb0a1a24d8914f4b48508b49222325a8c516205a9322f4c71ca16a6a8559a22c4484488af315630b12b25d8c60c52ac5e8b10ab0c524a2f4428559a22c56909164c2ad4d31c1329e8b92d431ce5042858c870ee2923c98e22cab16e54818a298488c69089514f5a429e3d9621522e53d2ed430990c50953545e87910eb485a4812c42049b1ca1421762c51911f2f4b5090a9e23c6a9672be17613d2a654a3615290890a929d857a3217a8f85a8bb4dc1025d91f2429285d93715954c57a5a0af2dd635dc12a628bb1122f4438791192d4728970bb1a24d85e8871ca2eca10bb2c58520c2a41621882c4a922496851490952628315772324898e10a5d8a10b498e4c85d95a0bb29e549720bb8f25353d156122578bb12a5e8e524c2ec2c65a9452b2a68a904297609e2eca92ac2e5770851212d42e49514448858837896a6e152a1a9a0d150cab14d47cc706a96a256464549621626388f92d2542a4428910b72ed3d0b51520ce2a4c74853b0d510a1433446295724a47ca7a422c56913b26e4648e9ca27a2b4478952f4c344425a126162a1a425d8c51a22e4055a4a2e4792ed110872d4e1)
(br 166
(k 10 23 0x3ca3204aa72b99432b44e89082b479286638af0a215a3289313a1bc41a1214b2f44292104295a8894213a5b8569ca11b2421765085dd2d2ae92a322041e450840a72848b73340cd2bd1935439463831c9d50c26a2924f521222a18a4a4a4ac8c84e49d11b2844a8a4a4a0ab2151120cbb1171062745b93624a1021e42ecc70fe19a3384f4ac8ca164af06f10c2ec5b464425431491455cd211390b6212bd8ad987485db0639aa424a18ad1214945b83ca2229250b26499620589762a94b09e8b124c27a49a12254790932740f28491933424ca105789318e21d7322c2ecab0930732ac6389a9762924e92b25aa19720e21ca2d418c4c87b334638bb0b120c3024987911e548b48508a920d8309313231c668e6908494638a158c8d92d2a64cd4104e98e1626a8a90d52d41525a85a8b127a50553126558831361362845c8579265e82a499242504508b90d54e42c46a90a1068d99a0c624c24c668a9abe4c88d9065da3216729e1732ed192924dc8f8af936a9856ac62322f48f9061422aa2b51926a4989ba6619a31d2125a8486385c8478850f22bc31aa627a2e49918e558568f62f42a49b02d4848ba9e8792ec0fa22c18d632657308b20c1065d89594558c154c518e2e4b102aaa98f657887242394638c998a0792c44297618e1628f92b232b58264bd12b2c4508ce49a224b821425c794944e9391252b49992b0c5484e102a44795626c5093912627a618cd0ad0c32d424ca919a5b8394b107d3146693290863816e30d5948454ca12d42a45a962272504589721522845ac99335190b92323346388c9411192869089527a5842bcb11721266696e0bd2420869e96128a2e45884999a156c096e8f85b8790b723c508f627a484b519a2749a93314245c484a08a115227458cbd4645896e50cb090a1561dd57102156909611629e8e528a2a69b89b9261428b93909096a9a93305096a8c95a071242254a196e3345c9614b40868f823c4f5412a62b4b513a5842d4712dc508b10ab0b117b5053d2f423e5a8c715e4cc5e9722824849c93526e2548c99a8da1209304796a152668e230c45a3219a50845ac2604409aa079302514b51212724b49b94314323c2d4634242dc638b918a498848f60559525e8c520c25c638ab12628416e84952242629160872ac24d590c72542325a96e109524b6a4210e2424992eb78428b715916a3582e4418f2399a3286106588c084991e9095e0952f44ac47d530a9a12515632324b4b526c4ec548a18b5a6e18e9da3e1094853d09b98e9c8b7a5a18e8c82e4c71652a52b30c1363c88492a59462854d8111e0f28c8c50952e4b50b12124dc8f8952325788615e27a3025c88f14e2bc5e96a2c44b8fe18a5249b9ca888889c24484f41125851b2c42dcc50a15242c44e8c31562bc7285498a928628629522648f16124a6aa421422426a8bb10624c638a882aa389565a83c9765485097a0b21062ed590b727249953093154b10355212c45646a93a2a25e8a91f4032936a98c72c609aaea2a4119990f6554328a78e26a92658854a422c2484a133419a398a12e5191173021192e45a8cd1625b85b8a147c2e56125a2924f5210892322422c4b72f21566385a9193344a89a94227aaa9610af2e408f2e49924245a3611613cc34242bc638a1212514254ba90916f524b38424894f42844ca32256c09452d41565a8af18e2ec256478328e26182d53d54c4ac96a8651430d672e47284384aaea4f4428a13141862546296a28472a4225626c5d81e8c724c2ec430509263947b0bd20c0f42306356c2ec4996e17621454831d1f24d4301e90a2e4c324a186194728194930552ac8498e0f25d8b92360b72ec3c9091ca21424cc710c514848e520c712c5110c32422d45e8c512508f485491724e4445191111ec4945085d9212d4993846d)
(br 75
(k 10 24 0x549323545ea3623c5d8a48bd0bd494728cd1aa26c7b00f2889320b50bd4251b1c223cab91b1092f456a7a5653914b1226a9561726688314c2ac5d93611918e559251aa26c709110662196b0444992ec6a84312c274558831392b4928a10b126c0ab4e4c732470863823cbd20d111aa3daa601ac4da36494b095746470911242424668a65ac45ac61570234751323c8258ba1924a8e10d506c0f24c86621d730af1723d9162360ac2995612b2ad9329e0bd1ec889361aa4184c8711512b4236a89aa0eeb08a789ea3ec085688c91d25a2443888f16a2a51b26c258e122220c37aa63982e4a79322141bcab03799a2a4d50d50195092c4a88712b29c84ad4928a4748f8b3a6e888a491926e42ad61620b12f56b10e64cad02e5390c50c525a8892131c9905ca22ab81950910e568548ab1762b5250bb06489126490a72424cd0af8ab276c98ad0812e4d514c1f41f4d50154cd0d64c8e12e45085e85e8ba568588652e635402285eba95e5c85c98e8883249901ea325e8750c744417695a42385251ec9307b11606296a2f557444b58578388af4443148513a2aa668669210b94b4889aa0f6354c70af1aa569260b51bc8f08b1412224258f10e4e48f93746c15319c3da22256474256445531eca794b23e19aaba7223c156bba3619a9088db062361365695f10e264324314648b907b444991c20a946c872be4583d91124c1ec958c711652c8d9aab9824d2123e4ac2229e9aa06f4f4a494123d631cd5b2662322320ab3252523c2ece1212484264494c917a23c670639920c54e47084dc932f431c729521c25c88c9395ac990c71250b94647092126433aea29829e4945c92628499099019a92aee172379328caa660c7b0851562c48c8478cd1722665d88c9255ac9908ca4a2e425a5c8c9212628a60651422aa5c932254c18f6b089288c89b94b1362965da72544a08e1212a99831535cc3356307d2a44dc8f55c27612a5e88d1725d873020d8f2c44d8c612a2ec330ce2ea4785d8961623783d91621c0534655310a1cc849561922a6298630bb20c998648a11723945d8de21c9946c0b12144a97619c2f48f1ca17a4c848858a324844a98e3842f4a91210c9a422a49311f58ca989d91e0632149516f0c724cb131511054a7a12126a4993713a2a43993325a2bd190cd2e41428c91618a648648549720c66289698e15331cab4e40b146493093485250a914223290aa218e464a7a222423148335569)
(k 10 24 0x2b28d81362bcd14e4508e6524ab8399aa15e45863972172334a494124c3245c93b28ac98a093950c7087082444a88f132564d115e29c39a862ca2544892d14215615e45856a82a19920d118e5596212226c1cca12dc29c588b724c2b43444998e2dc9d1ca126344cd484162688ad1323340cd354af1a25c8e103349928a579831212ac1cc431c2648324af18c08610e25439956264668438c6086588b91c2a184c89524cc71ca8e845d371564842f42c44c8b9073254c713a33539056855972142668bd1cc47cc70c704595e55c5088510e2c4ad17a3344a8c68d818e555392ca4c95710a2bcb887522e49a120558e64841ccb711626c1365e8c607923a9e9262861cc2dc8b60caf2e6888398668b905dcb7165565371931328f9494b53912d133335410cd063a6a335392ca395190969572b25b91e2c6525431c20c769cb197533262c10a4e4ab5f41632bcb728619a4e5352beb0a420e60ae1ac3b8a10ab1cc3d95e19a4d88309b2744888b4242e45e8a904ca424745e8a94f43d90923225a6898e2dc479561cc4185649a95605b9065584299227662a4217a0e66899326ca985053d2b210690a5a2e624241a3a26a8c826d7f26e53d332bc23c4d9ca8d82c26389d1068c88b0a22046492d122284689aa0990ab354524b131c488559ca284344bd0b115e2645088b1090950dc2c4991ca106549971a2354ab3143551919117a60cba8849561373446a91621c255592dd110908cd1c2444548d5184264c704ea8a2049b8952bc709162c4438cd02c4c92bc3c92612117224c8b15e2c47098e22216a5e8b14dc3d95e478478b602c3448885e09e05cc70ad17d4308d9a24e8e52ac43015e15e47a862747291b10cab0ad31c53a12139324458d519a31c6b08892629c6a91b1560985b85146119a354479261bc43909022c1796aa18ae8b715252c8d8990ee5795608b24c4b0430932ac5b0b91aa358498e513a3347b14e1989c857a224d81162d43d87750cc19630c713c22c31c6b0ee3095608b31c8f0c72c6728870c71532225a936132668524c724c538c617513d2d466a720c5334a096328a066a7264899152344a19631391853d4b42ac648d102d5390ea2648baa62e2b99634b5590aca5aa48b980c92bc8b156568c71caa18cd1a22a42ae64961045c85324b0a863442d4a919a5b8b292d057a7ab8819257a7ac188709e8f2604729568da423843020f29c8c0a3665cab13633415a5597a24d090c50992d424c6b06122c1363c9212444385a95206310c950b50a92f5090ac8b8a425aade26e72a2239ab61522c4a48d52322e4728b70d52748498644925))))))
(br 139
(br 89
(k 9 24 0x3791125a0f65c888a7215a8c85695e19346415a37a424b41ec5ca224c89c91137c444a70b71be50c4546489ba529c9651293544b49da3a16e19a6f86f8ba28c438518c93262bc459aa176b4a321194e4649620c621c499610bb2969c8534a92dd094cc558484b513d1764a42ec668d24940b54f45d8d290a5a1224ec5b0d559427a96854a424348509113d2c26486b146254a8848a4215a5a8891062a4af02ca4dd612b4548ab4846a8c910e33433494856976929550ab2e4a10c09925445097a1610bb2e4092baaaa4a83d8a317ab385aa8605cab24a8892ea358b68b5484172aa8bd21c1722544c97629c448a32346f8ab1ec5a8a904c8df2e44a8de1323188707b2f45b85c8893553d4440ad4841bd3d2ec5e95511223a5c92521a276648a92c4085234cd1760f6284669621765a8ab0af21a6485788719a2c4ce8ab27a604b90991be2bc488b50a72ac544b710e27a668a12f42b45484a8439325c85a9560852ecb10df2dc2c43d97a88a128d8459831625dcb7845ae658c9b94f13354c19a316588fe3d8bf884a864841ac2452113903f464909112c4668f619a2581fa6629cbb058aa61492b4968af19a264238f6318444a70be1eccb86b2ac17429458a4221454890a920bb444991114642c43266ecb146488a721024dcb790d1564389519a0631322ad973246fa760a70854b4c92ca4ec2b52105691d484a10ad1ec5e89089daca4f4aa90d17a5881ec4c8329552c53d1210574b116a208fe2a45595a888508b0a6e15ac7850aca07f2b51117a1122bc2444c97a146568568bd10e4851107f1769b82c4634cc1565e8588a91442d832ad2554648af11a4aa7a17a53c9b8af4350946cd3)
(br 138
(k 8 26 0x1754ac1569593717a2bc3d9a6a189516e888b925222c41828a2ac9497a5ecd324c15e88b0615690808514913a569a22dcb150c499590ba9595dc26e5d447926b595f30628a15a2a2959615649ba868884442a4d3565290b10952b5670b93342b42b4b10ad345212ec26e88ae60cd34494816268ad65d936095111534b9926ad8688a48688b5a6e888df16a2dc4aa56334908b958c08534c5b9590bb3345a8ba8ba97616aac9834442c4525990ca274544ab2e64b4668b52e52b2425180f6519652ecb9a9614617a47428a2e53916e49ca696229496976564292604bb17a3446aa52998e1)
(br 82
(k 9 24 0x5644a92144449d251522740ad23a9d8a4962274218934848c8832a630a9282b9623d9654ec5b8df13b50d5312127a29896972242e18a9b66242d189e8c693d4dc9292112d2e5930a293d17215290a76c189d9268883ca525d84946f9764d97308358c4b4a19462a60a9a8a929c24a4558a31a2a586f8a986684e9628c8230862845c9760b519a8c8c6146c18b28469522b29685d9be1462c45096a1764d88b444564a5ac624a709730445852ed430bb8389720f64a8a34442e4b119a1627094315a498d14ac3349482b2a18b28b4a8658a4229ea990d2ec2ac2f4bb21a298314a9252518a18ac8950794b45489498a1ac908a19692c4bb1be17615262946132176509992d51104e8a316a50cbb1425c89088516228a5785da5a274548579462d4e10418cd2bc3f8430a58d6234b78a910a10c3f94629c4d9a28d8464bb1722c468a66027a4ca6ea894529e345990d119344559081524b59292be58c4449baa62a62c51916b12d46d2b15325a2229594637c2c44849295224a8c9650a915927a26e5896a5148d92915610a5781449695262846c9596a50ca984acc515e549321ec484ad13d09593b15c872f5115342c44f42369d93d07b50c284812b45589d484868a90ad464669330852421622bc8da4a2ac8c92d344445291291654642ee21d594443346912a5ead20692b4176a196202c4bb1563c95a1f40f2568bd284628205492d5110a14a44a4215492b20d2889a21422c44f4910a29229489d19a28646d211114b42b466ad2434890470b113713719cb5444908cd1464cd19614d3)
(k 10 23 0x498531522e49e95919320c2c42c45d519252514bb1721193122e4bb5640baa22595772b29c9514f41e4cd4ac2224f4b392919a28c84aa64d92108ca56324949212122bc4196352cb98ae8a99272ec9b93524a32484a8616233416a888a10a12a4948b90a996e8489e925252669461bc2985e8b90b7284730b394e56d431920b12dc2c4a31aa314830d522c42426c4f55b24a2f495aa620cb189c8b1a224a59716329c4dc9a9250a61dca792b50cab18125a13d254508c544428ca197213953ca1a425da3610917a4d88b1262125192b2921765c8c94cc4444c85488a132284bd09099a236848ab13a222494a90a9a22434b5121314570571be64833499095324625590b5444495211a4554549090c55244e8a328a4f49a89505dac25152121a15d4ac2d53b21a8c8c92c4d31971112421062ea88921264508508668a32e4588272c9962564bda3295895a9614f485432ec4d97304c8b1334334a317a50c334b911664c4ac5c84ca860832229c92112528c959620b154c285092f4bb01e45690d26a4ac929622ce909291432e42e4a31092f4bb1be55a3613b1764948d8a193b484215112c422258888a4a19aa193b0b114f65c3fa3610a8695e13214224d2112a242444b11096eca995a2a23341e5110991768484ed19284082848a146c2a688a521492c5432f4d31430888888c62b54323a2748692d172143222909265d8731464242de2a69695d2a288858b8626ec18d14ac669731aa25628a4a55324210e29aa99214f44f57326e1622222c42e51d0d11629097617651a8626e11a26c5ea522525d94324266a361766fab63d846ca98772d46f94304446290d2d51b15a1ec2c4b91aa27a669461462dcaf0b3894a9e27a29e9082f53d445730cd2c2519a32c64cc4452b1114dc3250d46c9b0570f6484589531211754649e8c94ed6f24e58c4ec94aa64ac2f49d9531112c47f26c3148b02587b1fca32860b58b14acafb2e58ca98d629e222cb96b24e58c5183daa61024ecab286578a99651620c6519294cc3344451b13b2ac648ad29cd304644c9332865e8df1522925185595a1192c4558a12862b52b13b2864cc9598a15a37cc934c930b51365346a8df1160734ac05f63c68a5651ac660cb98a58445b34f45b88714e60c5144a4888538f29e8ab12968c8688489ea223452b28c1cc7092158c28ca68a68c94f4868e154c0b12129e8c92d4948c60f62ad3746c2422bc9e8bf9468d927292a18a294318a4984a4a32864f45e90d1162e4968c91a2998888a1a429dab62220c94e46f8cd09a99a234558c92bc88810a9b9194449a8810c9232484ad2c4d31721622929096e0b134c2ad4328ca584a84d89c9a21a28897a3845485b8d12965889089532427a27abb97a2a4568c9159296a988d0b71548e868962a28a28195452c6579732861565e93b2e4172518849a6434968b7a6e9a8424bd5951b11b04c9a65e86995a2e45b94319a998d55a489))))
(br 97
(br 138
(k 10 25 0x2ca354929194fc9482852121a2e4a5a925bc4a55728a26a9691f27253c9b89485d8f60354a44396e0d34e4a30b7594484a49290c74642dc8f0b11292ea31ca30b12e4ad5342ec89a4a1262d4d54ac292a68909a6b184a46897624c6991f2de53c9b963504284112a4a860a19425d95a31c0a150cad34c2d4bea56394434d512b24252c5e91325a3946aa52296484475434e417616a95a6a52c266508bc97a4b48691329694850d614744e4a5aa228652cbd90d16e58c89a82252a497212631c52c2c25694f50c5252b484584b49a34941494854326652d412c44d4ac8bb2c4535753025c45d4510bb2ea409510aca9a508a792216254828c6f942948398a32f62ed214ac584ac93331653cbba961514ac908b1296b182e49493f4ac4b55712952c355352668983545ea964ccc091f29e58c5ca828c828652450d3902c23c699124fc2fa6a1a699925149232286a0a2628a5b851973272354a492d4a42dc2ac908b711e25a5da863551d3455f058445a865696329635416f2b4baada12b16a50965152b0889a1aa681be9593f26e116999552965086a9521be5e9252ae948508548d5162a1a3a0a1a4a4dca7a424cc5c9612c652d4117330216a6a89fa6614d4ad3526e55c4fc99a8229ab1828c5aa9a55c5e92552c4d4a69a68c89292b16914f24ea0a86090a26a0aae24a5e88fa3a2ae949a2c18e109f8aaa9a63c9b94910e1a3534b11a629e252ab8d52c227e6396f564176acae617d534b88e114f4a46a9392de0792ed570b52c29ba429582e4b547c0f224e20d691122e4495592c224ab28ac8b2a4a368bc941242c581b45a9561051f08724234c2ad2726e8ea864a428654492ab2252534aa9252c22aa172a19252c2ac8da3522529f971684b78368b54dc4dc6889497222463aea95b060524872ae2f470aee9598f0b09834aca796f5349394528266ca1ac68880df284b98d50b96045ea522924dc8fa82254564489754e42ec8c9252c44e4524c73453312909c9723545aab22e6285830b515929a2ae2e53528c13f5654d1e44a49a8d55d51904e8a314f16e5d8b52b28c9621a62ea948d53452b069a5250437c5a933296508699a247c534b144c2c46883024696d3221a2328b54e5350872be2dc929422a4a881162bea4b962ec4dc7b1561ca8f88997a6885f504a6a860b7916ac89c858ab269893a6e54414aa4b0e0588aa16223c428d11e45097619c6388703d9722846f8d522c2c4d308d1c3524344d328d7514f0c75dc519bf10e2a4564b09a62d53f14f14f4fd830256a785ca4e36937036946c5893a3a20d832725245e8a292715647c2ad9113f47434c5590e27e9596224a2c410662d2531c11258a8a28ac686aa723068e96108b08b0f25aa3eaca86149162286699752a253c6f9834ac4ad3f1aa04e9394128a3225c4c1a6eb1a223856b)
(br 159
(br 91
(k 8 22 0x9b929113514a10a1234d112629484829a9b8f623cb103183c9a207923ca10a10f2848f6568418a98bb29c284932765489483c94295913286568f624c5386511a222418a90da222628898790861069d9a25d92207b2b48b04a4bb1293446d21a10e5c8650d11eca307308b2e4418a12244ec09e899160ec3994309611e4ec899762762768f88c9762b89b83254d5146aa562121168c8bb1091b5330ac95a254588a110e28ca98458da52c444bb10c22452428d2127a4e54d2a61922c53b089a9a4e49da1a2564dc8f9432a6888a25a8284b50ca494144464b108f1d47b1124a46a88f9922e4224a908928c5293a30652cb3)
(br 187
(k 9 24 0x690b918a4994b0d12145b5594ac9a84ed652be5acac8bd2a64dc34d1917347c284c72a4699465ecc9847ad252c9d8e5484a99370b12422d454cc929657c548a518e8c844d1f2e4394e15344ac2a49c9454855709c93a1e4488a929654c72827a4e45f4ac4f59b14a1ecc59a64ed291212261262d63ea322cc535570a5a7294a6a119534b994b2c65aca992926a8495a14d4ac384384a91492823852b1615a49c8899a25d8594bb1c20c5a5644c5f28a43459a82af85d9834a42ed5326a26a4a4569ca92847c64d834ec575192ce2ce9689da9e276a4869a7230647d371452760f6b08d311e4dd2127a4942e417a5a91e1831a64794212923ca50a608f2d484ad62122942c4b50a663814c588e224ccf8873064f4a90b28b55646853d14a0beab88712160cad0a125231cb99213063d8638cb9a30b95cc69a9a62c694525735c42d4848c760c42431521272495291c251a5688864cb52fe55cb582194665c548498ae0a12d6438572768f863a9654c23c5588b1068984448b1fc444b58a3394d5)
(k 10 22 0x11131d2b0ce64c9284ac4a44798e8892527216aba833a66b5899aa62d63162ed5334c495130519764844443d95326ac188914a176498a992b19c2ed1d0909762b28890912523a4256b0bb2d45286723e2cc4f50c4ac5aca9965534525250ad2f4968568a99469c8a18a194d14a56896a4a4782c44aca52ea484bb1ca20c60cb50ad12b294489a62cd111aa3f8959211195ac2d45643c85c9623f8b598e4851104991e6a8b585a890a22478d54e41622e4508958e516aaca222cc5692119d3b03304a5b723a4648fab22323948f9335d44ac4ad3b28a4748f96344415a1986b2229bad636e8cad688869a721ac338888888bb4859711e0662a49c88c9212b22795a9d93d0d544cd986a9112f6cd933286c985681acb5a2267d37226a98a99434941135fca794525a9289aa861263945489e9760bfa3abd9a68888885251f167445431592ca2b4a18d54ac355331792662ce4e4baa864ad25296b58564b5a224ac9091329653cd799b32e25a2569caf60450b1176389594444e94b226bf81d8532562543947b24212abf91335417634d112423548991e9dbae2b8338728f61ac5182aa51a86534c597b2ac14f28a6a888a52c39b70c750c28d094ac928a18ab34cb188f92509494d28d2b4cc354a192552c194222278a91a2368890d61fc6988886a96a22253c60d7f11654863a724ac6708905b3542acb310a2983385a8895fc7295a17f1a652ca794d36ec98bd9ca3d8284d51a62aa5251123d3b11107b16a2227294d4ec54963028cb1a322f8ac952514949094ac4ed4b13b34c16a6aa6616a34c9b8a4951474689351c20ad4742d87b2568494b50c1eca59450e12a5250ac94b2765fc4d58731c358931a66ac1a45e96a29d3904445a8c29d8a913b2b44ed4d1754e4b18a30c709d5d428cb54ac152889a60a9355330728c74ed4b14511f4240f6638a94746994b50c890d10d123e6a89d9294e428cb10b53244ace121229a292958a4aba4e42a52928a0a93451d0a9495111b56b21c242689391c23246385d82e49515234c708b52843589691224a1ac448a152417634a721435ac504949254ac284bb24ca309308f29c2a41a6a08a9a262a67089d28a4d434cc94945850908694d5b53917c1492ed4324a8e90a1a22ca435252324a4a512b02c4a32962854d212565212a632429a929c23445152912924a425390d3051b0248455a868e8da1ca5993b06984ea262f93309312117cb093350c2662f94354c256225394a44344cd251444cc898284588a9b02594998be34422d6b156a1a3a121494a512112b55c9490d093464286b59130cc9426545ca562865594b17c324449452664e56512522624a95929524484a50bb119424698e52f54d0ab2cc52c9592923a2d290a765684ec959264b4428b90c92d655d190c72869c8549434844ec2ad2d1ca6884ad8308b4cca13555f)))
(br 166
(k 10 22 0x14614b284d50792b4176568429694945485096e5884854f0bb13a5b8306419132d4d50d323c2c4a30c72b51905496a18a0f2588164d511e28cb50318d2408a4a4e3952117a1aa9686a9211be4b4a10d5162b4a82125081314a90f2276cc862a565d42844a8ad5642a49ea921528c82a4810389025a840a8a194478e511912a639628893306289325a44c699522f415a95a222422a486902274729194a44445cc465753423153b11116228d490b151439496a8225a2555316337c9d96f2a2888bd29e49c7285aa3e9e84ea960d6868a79511429483952921a2c4a894144c2d463a86149142b58b9a569997225a15a54c9d1be1132ec8888712a37d0914517622242a420be2eca305d8854845e8491be5281e5212a25144852512727486831c9d24209d2b48884ea729d84ea268c81e4c70ca44c5094615a0a149d4323247d091390c70f22262e68c90a23e5249093a568b591328cd32c449426d213945d4d50bb1752ce0bb4453916e3542a69694618ea586393a3c9132862d627a44ca59768484447913b09554c359562745d4a117552c4f5491190792051337cb90571622844644f469869a4e9086982ba42a882ba8a21a484484c08790d35253b2969c95a14231c8f17515a6a86988f90a2750916e0a4a26509be648728a33847b0a096e12a1e42ac4590a515430bd116121514ad12d254b28ab44c4f49c8a12661522840a3285211924595a2e450423c258a095626632a861ac4d9394242b50d25a17b4b49d90d10d2ba28454a264e44e496a321469589d90d484b723e5092d226324c095d28a4f49a9391022ea869aa2f44ecb194f2ae4dc1363f86b14693921058aea1832a4ab26e2ea4e4b94ac58c8c84aa56cb8a1a5a05eaea4f490a76b7a225a8baa222429e93521a464968589594e53b2962746a8a30b10a32420f25895a272338a491e4b42c49c8a916a60d110af9526a82ea9ca224d56b4ac2b5330af8b7aea5689d15d242a48b19724d4968d51c24cd4303d96b08894526a56956a186b1368498e2122324ad390a31431cc5a449a424ec1494ed21113425270b54e40a35044a8694248505b12122c498949462529c91905f424a90498ab424958515211e4b12b410a8483c88527227a849620b1215750ad51466ca996b11f4ac5fc4b4a908e9d96a18114a5ac94952252938731422b4478084a9214c5444d3039a3e484948569c24cce52242b48492d1534449289d22655c6f88492125a2ac9c9195ec2d4484852ae1254cca12e663cc1863caf90d26e495532b2464425832724851f1092424dc9a91317a4954352c4349292926c5244e5752262922e4204df113285191112c45d465d193242ac6a8ba98e2749c995142152888b74844442d5191624182d50d4cd3b2cc3241726f9391aa4f44e50d24a40829e949be4945a94225a2dc9c93d5445884782554328c085494a92524e4c50a30d350cbb9392247284945584d93a4349c9460a94ac8988927a5b96216231486a7613a648d548447c9e9372962962965196b50cbd93911f28654cb596e26c4e4a584296e5ed3342466cc185b0e51ec136a98a193d2de59cab9564dcd313d3065d88f9215cc1761ed431614949cad628649c96ac62ea60cab8a98645836643c8a1112484dc9592861bea4ac612a2c44dd83242938a89491512d49b85a8a92929cad69585742c454a72214b185a9a62f2968b0a4295aee09c8b51125c92a584a485c887179254449450955841423c96f52472ab215716a5c9514f42a5210c5142112a493d0a127a524850b52dc638b92c53b44410e9693b28a44c9393525225a929390b54844b49493a10a7290d3846d)
(br 89
(k 8 19 0xce4e424288af616522d4123e4d5830b654c0df47d832825ecaf86494e558af847cab1bc5b8872421522946fb06266c5b3610e2424449289d1aa37cab125306bdad223ac9a8613957c6f9362864948c828290a86c29533261be5252952c5ec444c19252aca5b1e5dc099916a09350d65dc5eb0647c9488fabe54c2b4484852662845e91f1431bea088fb1ea5813cd524a5583554b2f6c9a261451022ac1aca923e3265ca2206b242544a915722c5683394209e559aa0d3aea5dcc9854afe6a8b117210e2546a8ad11d2c416a3395234e90a220832fe08510e3388b06d1ec319926a8911622e4112464670f62e4544a292123e58a22b098e0ad16a9093925a2e447c90863a5a88853c5a8a14859350c4a450cad2745b8968899724f4a0848a2212d4448e94115a4cc951192842e52937d3b)
(k 10 23 0x25a3d8a9068ad6484851732b407e6aafe09d1aa3d84e87e4b5394ec1454ed111aa338530d508b4444d91e28c26c1acd54cc30e9094513558c4e9652ea23c5d49ea5a1a24ecd52662764452750c4e449c3d8bd4449a894a6644c9d80c54ed432b24a5210ba92a649652222223154521a46413aae9394d4ad01ed3b0b11494ed272ce4b5110951272c5392664f44451926a4348990a1464f489896a862863152123cd302424dc9a95654cad24e2224d4c750c2ac50cd328c4d869ad615a5ad13266274a5a1228615228c3d873444a59ca2dc5ac5ad1909094b0be44c99a82136a9abe65449450450cbb484a595317214268b06242112a18a1b065ac5c9530a9344ab17a1aa37c4b5334a41e458826e55b062eccd96b0892f63452725aa18b70791620c651b1e53c6f84d8a19372ac9092d116b1a2216d27a16eb09190b7314688d298e90890a5247496818a909765b44a8792325692d2aa5d4629221a6689451192c454458d2125a5d485444548484ad3941a2395110e511231ca92321ca5c8a13543449d1be9d832ea586aa52898949724dc6884a4bb4444948c82ba3c8852f51113a24a2ec889612ae9085b8688c52ba888d54a427a2e48ca225aa561290d1106728b50a596a8c92108b284d52922b41229e834d3d47c23e9e8d118a524b49291ac13d4a52d1ca2e45492a292122ba8d3252958a49692c40f6948e518e0f2a485d8a62d46a86a8532a42ec9496e1a64b49e92923d210a9035a5a5a9694651104da7a05ca7a88a5a6fa76bb86a80f2224ad27a495412c216a5b8d548450c464d52aa514868e527a4944ecad17aac892aa60928a35045b85a9aa908224ad2324349993d17aac95324417650a3a152204ae88f856a7655d2121a16e8e9620d318e2d44ec63a825dc51a4254c9282c5214745ea921560a331d2514123c244ad1253543553b1254645b9a20d5464b912b03f47c3487b2924b45e8a10d528c394b90729aa2e4ad16e172284df4a45ac50cbb27a4641ec5d82f8c18b92ec3d85daa64b5435c42ed290d12524d826d7158cbd83582b479162488588d516e5482a4b128a2e4bb0c54b42e44f5190a10b722d1f0b94b4b50c70bb4b42dca92544b46952923a7282e53d37c2ec688349420912b46884f1622f62486d17669834906394524b5044942394204b118e2d49e8d51e41a6388c51372dc6a95290a760bb1422e4538f21764a8071254448ad23220c79244688b91ec479631365e85185c92a4844f415a37a422547283d97f31c2ec5f11e37616a1c445a8665c53d370a623cbf8ae9d8565371ca54d6b0a30458189769da6e12d31c7123e49455c5454329290b1e0626f85a9190b54f44a89da863946f8a358c1464849e925244224490711465482b220912508a192111e1ad7b15326e28626d3b58c1423c8a35acd32ac2245692525a3144948c8a198a5488cb222923121aa549125653d0892b24645aaea0894f4a0855952464a48b528c2761e4b50b54b40a986237a7a6f85654925a4f4bb9465c84a85d85db069092d0428f2698df2842ec2ec5652116a2ea8c8b94ecb14ad11614a5)))))
(br 91
(br 157
(k 10 25 0x2d424266a32242564a10a98ae315111723242ca9095922670823d190932649c9211163248685093613a708b91a428a5782bd1946c958a90a10ca254aa84196a2429a8aca8a26ea4854d191269c9760a71268c8c928a2e4cd16f1432ec95a22588869191192a49c9511722c4d5049855a42345130561212bc83086232669632664ac2785b02b8b508624c4e956458a99832424ac998930d10d1584aa94944c8682f4ab8cd1223455311a19a9c90d2428c84180988348499841926232689112c4bb4fc1212842922848311b44cd1121083126a79625d85b0bd19a4e84a8ce22c162344bb0d1192898899261562ec8b2bc19544cbb4ac23e24caf2561c28991111624229213a8c945083334b12721623c92d1192f4bb0930af44c4599219a5ca9a226574318292588d144c515292722728889082aca0a420c68e93d226594d113d2f4524b150c444932ec4b4899211922e4cd136ad855849a266f8f60430d61ec4697b44c9c96328620ca681ad1308650c4651321a9091d1d34fc29a7093f2aca19291570d6d59262d22f622d13252c183254d47c60c948458ab3268996356c10a3c88e92a888a6936226999390428831ac179430ae26d1b2bc4644f09e93629a898888c927e459332b65a82d46311644c9f8934ac46458cab37c89019d1b16223606746d4b464830b12960864295e15e3088d8af18c4e8908a61192523451b10e2c4a926608c9290a5a3e68835b0656caf14e55867086898899194ac0132a513099444588a126627889889ab22642ca908bd1064b411a214b12d42d42d479113484a104c97a2b419486962aba3222699831569132a188c94352422c26c15cb118c54c9915314c162c189920d11121177445290830c606950c0ad565431e41e49914f4a441a2222254d191610ad4651303b95a5144e89521a5893324413a588a586b1834840e25aa262d2588a68bd14d190834cca188ca2211a4a834a525497609b04851928250d4d27e5548e9628d949226254628d1152668889be5286f824cdf4cc8d929222324589210538ce24ca48b90851bc4189d02824a89b1ec3789e21c5481ac6917a214a704a8a71366486b19c12a26c8e86d1526484894e2d82e4a709106d29cc9194119112539392521ac4a8ce41854d190890b6418c90892ca9e83385b2e51f46c0b60f61783885889116ca713947c6f88546c8d016ca91360b658a322524a94906f13a5c8df4cccd0b922cb3)
(br 187
(k 10 26 0x2824a4968c19295cc215372c60b124d53062a42142519532ec29a5792552c52c5195212a294b5048452956518968e12422c42ac38494946528a69532724e84a8461462ac47866424459762222955b0b517644435a7e0a112138413a929352c42997629a548c90e12ac8c88b212498444292a6962162568949a25d8344bb212198294bb14c4d8ab1163d84e4a695b26a4a48887b126334a32252b0d11112c2514495294fc9a851aa60da0da90a9a1615045d8464b513d3245ca9a424ab07b334730bb15924228c3da2214b48496a9a4181c255a5612112128ca482c537444298668e6126385291a21c29a8c9b66958445835ec3856b12b52cbb0a4956b18834545983882eccda9a8493d12252c5895121a4549284ad4d35615c4d4930b31be92a323442d4528891462a4e102c25d93a2ac2d4d526a43417695aae16a52cbe820cb116a29255c528ad25abe8ab18a5d84e99a16a6aa7ea6a4215658cbd96b0f655c2e55b2a68f80f29eab60d124a54d4925a5d8284bb534b58a9a6a19a22c4e84548b2a25489299f284cb8b352c38466866a56518a5a1227a56d1f4a40b12ec50a4254c649191c24a4b59350d12528f8a4ab68e822d1921217b52495a422922f48492d4a42ecb2a962b68f8c582ad1f2d4484bb19a56c56c90a96ab85185aa9a52d6b1291a24b4669530cd60c9f85d95222a498b323e9283b88c8c92d4968399266a8df505130c18e614220c20d110834a45897613a458be91d11d1b34a5112b254c1e44311d222359830b510e2ac450b91569a822c9915623e94b2e5188e8ab0d11625da26176284478254bb0e11945e9061561cc6fac612a2ac4307322c2842bcb1073444709361722d4194264b54642c4c525209e708384a10a12d46297616a2843495216a16a5894f424232579aa2c2484cd28c2d466c1429089654cbb1560ee4f5091161465c8849920bb4b4e115725a8ca26a68648b1106142242252518ab0a7942419a227456c1cd112f4668b12ec296484668e62c45588b1461ac8fa1208519a5d86694622c5d4735342a62ac8888d1762845c98356c458358384a10f212c244b956c2d8508771a260c39ae611a1394664c1a25d83b1561ac47a7e0a308d0bd5b0d62ec3311f20caf0948852ec4fca125a4d4b48588cd424284ba8a3116a691f44c6f8f613f03cab665cc99833465788712215e22c6292d1aa384508d10864189093a14b425132ac27847ca98428832bc20c54cb51724750914d15320c9082616a20c3307307c4fda30af64c42457ac615e158419162ca0d65a92d252474ada265584f2a46686894d0908e61923595e0f62788b12209e2189d0792d60e6a996a0aeb493637c05787a1c2428578c20c2848d6142398d11360d63b87e0509a28f847d4d2d43d88e0ee4385883d12d2725a85e13c3065888618a4a44e85c8d14b48e89eaba1a24b45ca722d458c1e52104d2d44a55d4455b18307720c3d8a68771ac6888f91a56ccd09b0b556d6f01fa825ac458b888e2e23592906d11113d2c46b5341796f03696aad82acb519a8e9520d126a15e5c8c512d58d1f29615e8c9130af53c2196f5a4a322410a1832ac968692225491f1ac4896f0ae07a2182b03b96216a25a1ec57444708968ca5d85d8b124258c9b19a15e4494f2ca1128f8d621c4d82304487e5a81f09d09c2325a8ee22c3d81f86615e47c3b8e111f22c4645496a0a9334870f623825ade0d12bc1ace108e1325aab616a3845c92910c278888b11c25d9460a125a5d9252a647417620c8e87b484b117234465d190774a42b44f1211a2464cd1be8994a01221b4951363d8a914610c2f0de1cc41854c851accd01f88c8a69464a41599a09c1787b54ccd85b47c25a5483622c47c9686606f0d23d84311619a8f8a317a4e8428a9a3e558df2cd1b)
(br 181
(k 9 18 0x52d4d2723695b14b1ec4953723a1292953323e2329f889139266a1828299809d33344ab93f29e5d899ab668c4cca48b950cb18ab4542c637c63099142504214df1594245394616aa19331262c46684d433454cb12b2a6a32514534e1212306334424952b294976958ad8a511222ca685a8af2546f80c94649b212a98a51a2668870b52722144893f1091ec4483255311256ccd2c42bd830254af2ac4585cc7b0508f6a6866aca14d1ec6697a5d89aac62124e45a8cd1be47c4591211f1422c470a9a29c5d9361532ec9489b12924a7091d1a25290623226c438cd11656c56c8913f25258ca290d24a5348e8b91a252a6623e4748692b1091354e4b294f21a2723451d13911f2123da529f8949522d42d48496a4e9630ca5885a9aa2122a451464948c507b2e45145a9c2a681ac8f96520c27e8c89523a5a894ab666847cb515e2ac8ea829f93911f30684884a5627e14b5e4af4a42325aa6a2c215223e9c9650b14d43352b464948c50848f25c8e15344e453d450b14246890d5a48914d1290cd1aa4495229a588c50cd49447d0d28a252708b91633448e94a51a3625247c2969a8a29433244652b21a4247081747b19a948a4a66a6854c70a9a0af146a094914b2929994309c156578a96bc28c464a695e2d5350669694a44a5532863d99311d0a917547d291c250d5b11926a9591224a0cd50499a324341a255a52384a50a19a215f17a4d54b2862e4ad8a4a66a092b1652ae5054d0ab474498524358a3266274af256948e145513)
(br 175
(k 10 26 0x4949c85d91d2b64d533046539121214af04e9c242429499a8a1cc47976a691f1392524645954b12937c459660855048e93527229a4495623a4b484921112a18494bb2869f81388f2f65d85d8d622c4d85db261765198b2c62ccadb0263c52d6525a4fc889492ae47ca18ab45404ea9a2647090908d28228d3f14a14e4596a04e534df06f94614f28cb52b2ad95624c6689b05185ea66949430a892d59453c53d111c2a995904993a58a9a29e9a84a533070926138c194618ca18344a328655a2a2522c460c84a2214ab6a7e286385412ed2b0514b110d28aa58e12829596509322ca589594615e15cab326448b30890958da28c55941584282a5851a66868b366c2aca09450b11b411699a1a15e94b1214524a588a90a584e5ec95a822828c8b31192e47088a0b54345d92b0bb23c504b916624a948d20a59128f92b1090a584e5a94e156418559662124a4932f623252ca194527a1c4bb1c2a982ad3d25a4aca28548b51be335413262c452ca31660a9172448499623844508b0274ac5885944b252a58d22425d85990928a2c29690d1094f4252a5a3e5ec92aa62882cd210934ac5c8a112d2242cd412526aa9a2122bc6f85d4894a42bc6d1760ae112509210ab504708929622cc494384c51661122cd651a42ac459aaa6ad20b315e2d492a822ec958424a326625a4256110954459884a522964a45992b5045d8166a0a965ec3692b069324585651aa0a352cb10b128a5da4217670a9ac28224509411664b54d2ea50c33419a2ed411aaa6a5212150c6f8b30da0cd1be0d64492b24c15e6a95612658a9a648a19a217670ab62c22f6ab8bb24a32e15611249a5622c32e55a960d52257b165162514bb166a68a58b32b6a9a7e1161192ec6a99b3164953f16664c15e448b3176ad8225430ab9125a88f8af5844fcd524a55a3a06a9468c86a919122264ab0a8a3227e5894112d2ca55846529244509452ec16a458a297628c434990bb2c46686aa522cd2117225624211656d412acd1129384a514304b569242a18a1ac2449251664ac484bb0b52960a354cab16622c296368b12bc13a58976a68df4d42a447c504b1434b6955159252584bc87149428a589295242a49492b24406925266d4d11a5d8ab284354999721424a5351411aa2c45c892a920ae2ec66a522c25f52112b4b4998a6a6a8c8355211728e80f23548c956578ada8a2e42ac6aa3a0892ad2919a688e145513)
(k 10 23 0x28c4ac11b1f575444c192953c26d091510b115e152849610572ac4256308f5451b0bd2ed3d0713342de56c6f8cd46c4985892d2ec3349a94947d8108d94628458a8a16f2ae2ed1b1095154b14f212a1894893212152161144a595e0a32d4712ac4244992b2c4464464a112d544545572ed130359292a28d9392923244989b4cc2fe55d132c653c5784e9624e444d4b28a7085a85a93523a514ac97656c949092724441923453d0f255c6a855cb55644883253d12a5489d11123a53cbb0d144c2b2c295b252096ab94616a46427a8883ca52252a29761062d4214cd42489b0e8d8849352724a4b1a9621226a27255d1123a2ec92a3624d434fc2b62b6398b114625a3062f51112d2848c89d11125aa6868a5213528509111179344848b115b2744a58f244bb23e0e6146c78c793d56c28c5da7e69c10aada9e06eab95e8d8a08a4ab652c8c93508e9a24d48497617656ca325223e24cad94b129109464969763854d0b9232254344bb14d2c44fca3335130588cd2b61629c985111344949762b64d84d8ce19a344a32129585d95b37c7b04184780cca316211e4da9a21ae196a2522c451826d2d56ccd0831622ae4448c9432145495d1191874f511296518c18ce324b5109199464cd0561ed3f46cb4893053451b3e55ca7a366ac21847c96a9a9984d92927228c9b93356c1ad3f0c1817a3e1464f45654f56c4789b15b50c0d6a69068d85308655858926578518968912ac588cd26a11e8c8932524252b13f042b0a2d25344882f25a0ae1dd1f2323564995e13cab12d11f2362a50914e4aca30a2b7e61d5b0c92323849d0a30a35341e52b12d0934a468ab66685584b5092561ac47c95a82a688c94d324256a0b0656cb544c44cad9692666f91215237c2a4589760b6a9a2ac948af0f68c8a10cd1324d8668a789d4a45894523a5d8b946c46c5d8578bb4f42ec418df25437c5d9362565883e854a36254929290ca314488bb12b065534b10ab2e4a34441525d84f51b24a4dd591725a4a4a8605d9524f45c8b146d330c195609f8e2a69411225d8548488992ec66a5204716a5d9622322d4578df2845ca260920ab2c68d9292bc9989b26e4acd111315231a44c4e854a963c8549622325a83592a7094a04486f1422544e94e3388d8e62ae259431132ac9989312908eaf63d8c792527e0e68f9ab0671ad4b0a94cc06e6493608d13a2c5332b62788ea860339520892a44e89b53492a3e09a5c8349925c4324929190da4244197a21258856d4113d14a4b54d23a17a9290a8d99a21a25a2c4225093344252912935432911172284a313337cb3)))))
(br 85
(br 157
(br 111
(k 4 8 0x2e45d93d2926999228434cb4a322545994b)
(br 106
(k 8 20 0x29a358324b52222c431c649112145096660c162638279831164c8a120c1ac419222324848f82695a958464b485290614c6b2bc29e4b49098e2ccb792b29a56c46c5996aa18a681e4b525a4e431d695643445a84318ebb83b8c795e20d4b12d2ee56d2b0830c64a84a888a7a5981f85989e2bc4b95f2c553020cc7464b692b1a2106578a1274a692114a4fc1f98e12c2d89716a15e298294af18e21a4645c84c92e5985b1ac1dd430b30bcb78b494315c4852b2a44985c9ca0570434c91ed5b13d5345288685d4a4325191722325a95e2245983b83ba4247c4f12939513)
(k 10 24 0x419762ea698a9126474554d1172314ac849a1a588958a69761626990d1064a83e8d12922a46282c4bb1924988348447496a8612a59817229a32a581621ec9e8990a618d212a62e42a649a72344bb2c604f0a504f05d3457528a4e47b0a54745c9764d5431663221121ed5b1e45253f1622cc5d8309322942ec176528c22cca79429083e862a428689f88e92103f4fc899922ec44cb327447c28a2724a8f2284628a516627a5da42a6804f1391e51d1211849eab65a47b0be1215d53f1214d4d10b31624889e83d96242816f4e48f9691763d9572c4ac9130589414e52114a8c9a60c90b334d1f17547423e1dd6f2b28c82ccc929aa18e12d41751e4488bb18a698318d131c4394b166948e52b415ec894f0a190a2a472829c6892e29459853a9a968ad504ac8a184a8969a2ba84aab2172aa91f2969c89ca6a27a2a49c89d079296b482bc5e8c91524b8569ca898b48862262a4a50d114a3185290605286118a515692249c8a934c21ca79754fc14e638bd2cd290b31390b0a722a4aea3e648e52a22950d034ca688e88b0da5989716a9e81a63da3e26447a1a0f6508a693f2ee579922ec1325d94a39450c728d323e1a66488992e6285050d12e10a58450c5729e4e45848f9a6628b31920831ac5da3a54831d1d0c734c34cb49920f62943889e98e2b5410972ecd111f1430c625c368c917623e898d35a450c418f605515a56436ad21ecd10b510653c69a7e13d25c699634341694f45510d564435a313d1a63e869a9ea6805e428ad31c31cb197b47cb796658a420ee1725783197a16a15e0c68fa9a5bc5393f3242188311310a484588a78568b116a16a5ca26a684b88612e2c4630530ad44ca500fa4e8a5132a68f64185a8a98ae9f9762cc534214b30910890912cc468fa564b10c91c43065889127413f1663e9625649925a27e614b506329418cbd0b1166568418a5344c70b110d2722242ecb54fc5dc2d46d10a10a44a9a0da0a64c92e03c96a234458af18e44c8523e0bb2d49929431c57ac61622d4b32a42a4968a701ed5921cbaade23e2a4c98a74845885987b2429c8528b30bd1e4c190a2425d8528c78b2adea68b317f4fc2f57744cd34651b09e9691622fead88c92d534bb063ca892d2ec63caf1ec292564bb15e2a49e8b510e5288950c2ec8c8b123a47d3f14f0b92d42ed210bb13916a2a553534638baab64fd2b00de23d8356c1e45352114c295432ec50cc70299764b8890bb18304698a639530fcab8908a60da4785d97a25d2b0388f2244b924c0534ad5312617a2d66396266c24c8d58c2940e25289911e474588464b11a23d85895f15915d3f2ecb188920c59818a4298e3942d45d816a2191d614c988d50c20d532945a45d8689063d82d454cbb294531632426b4a08ad10a0e5225690a547450c7296229e1ca14aa19123d8588bb1bc630b4ab22d214ac78b4b4e3188725c1ac54cb10a50a53145086d0f62b25bc6283c8fa589060c717653ca99550fa588860e51ad9b1530bb2645317207b484548a996a25a16a90a82a1a9a08760c908bf8ae9f812127a8f9222a41acb5086638a71422e4b346c0bd2322b421c915041e48d1ca0f268ab2096a82ad8ad1322cc5147b0a0ab63c94d4f414506f23c9e912548910a52b4598224a51663447b1ca2925aa4215a242688c51428e8a684dd3d11e50d5b2d22949f8ad94d1324fc514ad0a292223c5a8852f49c8e51a23caa61592243d8a1091514728c50a4912093224c51424f48514517c1944284486d31414ea49792c2474aa88ea321bcb50f6388908a292227a6148518a394ad1850a9292a29552ccb134d11)))
(br 181
(br 105
(k 9 25 0x12513924a358891672724dd4d11129424a44451a9a294c5a4e2222228e90d29263d5b0aca220a894ab49450a90d128a58a2a10ea7a4a222ad8891111120baa3a68a2a9c85941ed49474b499229ea68928638b68d110a2d4928f22aa2aa534328c51225144495d16ac28449a258a22325271492825a4a69254d456c2723d95a474a49354254305155b2ee0f64d8928d6ac94d00fcbd2b49292a18a51a520d1192a493758c24ea6a324e4a795f15154cbb8465154d4489452c484888ab6146a092927e29413a8c9252120b12b51508a95d2d43287d17a5b4aa89f94d4642f44894d494688a891521256a2225227e888a8a9a284995641929485353f464928a694a2528a8b6a1229a4e4ad8589095249285a98a2b29f8cea2a22a68a22192345355d52b0314a31a23246b27e12b28d5b11129c5d80d68495524a344424bb5d44e52925456d6f06b32e2eca90870a529a2ec27286ab65e8af14e1ac2b46492a17a4743c9a22da46412b2f479152508d144456ca35642ec112b48a0a9a35821c6b14e9f843895146adb0613f0be232888d65dc9584ad972120994dd830772ecb7a9a1324d8222b0a6e434aa89fa56ad84485ea1a4948e8a223a17a8685654d28226c9fa320d6928f658a362924a40bd42414644a524343da364948aa82474535350d123a56d43115064929212a0935534ad94349d13)
(k 10 25 0x2ecc1847458af63941dcbb24cb185d84b962394630a4a4a17668d392864342ec5aa220c55852928c34e54c4fc872c664cbb94d5642c44a85255b0ee5d4222534572c47b13f0b127e344baa2a4254316308b15cc7822d1150cb51ca2226f80bd50d59444428a688aa86588a10ee3d83bb064fc2785894d1acbb2c63943f06f8535631be8896a2125dabe318444478b90b915a4a9761ac438971aa1aa728444a48a62144a8548c90fc6298e08924a638e50be23c2844445f0a25148497603f09fb064dcbb4447091926a8a8972c4931091091194e4a18a68aca2a889620b14449a9221424c9770a14a42c45250913a2649298e23231ca90bb29427e92919222708929ca088abe8c96a1522c4c789315a55c2d51124a284d51571572129a85dc8aa6a8f84e553286424aca922724648496229a2728f9433061be3d88a96227eb0858a12888a693911f0f6524b089fa122c51126a4a4354a1942a097211515250cc385d4bb4fcb1a224d417ca13442a4728b51114249c977058c9c96a61463a222b684888a7e222928d15d45298a51a560bb4e49285a94d4444497720ca5863dd729e5642225047929452c5bd8f23ea68534a78f29f83c93f29adf84e5692ce295a7057a824d453c224928c294ad3815709cbb14e47cb792569c6aa9a15ead88fa7e01fab23c96703c1a23244492a29ab384e4a290953447d5b2c42558514129446464a7e14a5a41ad3f1beac8aea98cb83565bd4f35e59cada72434928b2a8a4ad5326ec984ada760c5148f84648fa6a4949c94509523e21258a9a162ad9671415644646894aa9845b064dd8f18c4ac53c554bb2bc428ac97a47d7710e14d4d42740f65d94b14e47c4a567534ac8a28a0a4a52aa62829b847c167315614448c8139763453725223e9ab060a792a2c4bb0af47c284b291f52c4658314e21d3f20c474848849252325d86895b12b0e12ecadaee3469489ab4eab83947718e2d84a4605771aca68ad8d595b5dda331e272d995e2322bd630b521c15915e5c89113a2a51914b0c54e50913f31c68925054959424bb8af4a42bc84ac68f84191f1093144a55b13f29a1a227e709192125db461a34fc8f89fab65c88490e212b194215b5d431eadb225b4b38ada82294c28a992b53421db328a10e4ad2917910e59d3f2c68889583141eca12229590d23a58ca59570e5494495695042a45a8c705b54147c8c88fa2243a7e29a5a53504452b535a760ca346c5040c512e5a50921a2945aa8228aa591946c4a46a94b5345149595a4743941ca2bcc0a9a1ca2bc3b8bba964b8395774ad1b1aa2ca345154d43954911b2ee1554a468915514a594911b2b48eaae15e4251f1450ad0af4554149c5348a9451154d543115252394a29691aa38425cc91153442f4a549513))
(br 175
(br 105
(k 9 20 0x13d1628f81ac28d8b4fc4fcb32ce92892afe1754948f08f93d24aab97f14656cbda9a146a78928a6a7a644b3a7237c614b288925a4545094912509c94256c8a95a49459b1690a822344955313f2644e45988f0ad93f4e43694f0b3484a09853245291547450412647ca30ae22a58925484a913509d08ea724a88b13523a60c9f9464b44d456a428a88a91e2645288ea4a24a369a224a16228251a42a6856862d414840b4c52721b44853523a8480baa295d15a25a848a34f4c89670f22c48a8588d11221a25488aaca4b46ad3d49427a8e9914e42d44f42d24a23a6282ec61344272588bb0b5264af0d11662257f05d8b52b456cc50bb3449ea82908688ac9214e4a68a501e4c7484aa8d12c2a093d47d1150c2c629c5da2212106b17ca35044a4224a9a221112c2448b118e5644e55325251ab62caa193515916d4f44e4ad26a4944f5290519432c4b2869ca9504398a4aba1625da42a68a18b1aa62342f52d1533442b417c6894616a47885504485292942f4849be1431a25896d29e5dc3229ca6a4a5154ac47cb792509a9a2588c9149149090b16a0a861623451f0a15342744fc73324ad0ad424948324948734952b0a0a7e0ad48468a864b4224a32124a495895a9aab88492514328c8508e828d61535210894246892926513)
(k 10 25 0x24a242889534fc53454d3f4a44854308f13d12d2a24b8a08929214e4b292d5d4970971b5a32b2125505830b558ca32ae50c2ec224484b525a2425da8625c3555708892a6f89c92d29249458d4116328218e1dd531535b4aca2216d2a22bab1aca2e460cb68b6aa658d992b28c85d9c251850c58c892d4444bb27225c355570a905db46588a11c217646496972518bea685d55318314f54c47cd50bb5dc2224ba12518929be948b284845954f5346a8da5dc54c2125b5a32ee494ac9762a6a6856ca7a2247d832c64b89092d04954125cb19430da25a57458d212da4e470a9a5198e2ea4f428d0937c25c29a524bb11f31ca312537d2968412d2423554128c4f4a495924a464968d514f504564a08d54842ece153418e928d55dc23c68cc194694b0a15b68ca1851b062b6222c196317a5a82d5110ae242444932a40ee5195b0d6306a0857021b0656c5e8be1f8a691123c50d570c18ccb0e519612c627aa18acaae4e509068cc728d291430a694168ca19461412b2c18b2a86889769fa562ee2a229a908d1a724a4a48a10a7976345250b2a828494629a6f89fa86a58ad94329e0d528c4451927a4841c22188c8990c52a4bb95b088952a68d11c25198e18c1461469097b2a44891917a498a18a78b51c225aa18ad504ab97637d2b14f060cc728c6fa5664d2906aa32282928df2ae0ee948bd1423454b10611f5048694527a0a8a7aa68b194f5044b51932656ca496914f4948f9454449f85189e9be47ca5a5225aa1aa65281763066384e577292588a6ab2519c3366058a22ac8bb2da385431834a46fa5620c11a5a8909aa345633265051505348a82ee51aea55c214a9a965d9594e44b4264589466a9250bb424454a68e121263a5624a9f97f1be24a2ec969412124fc9096950d351661761462c52121a5149e9352a65047091f192176848e5024c5ca5a4493f14a2cc1a25d88f152564a68b523e8a828d350578b547c478c922a2ccc18a7176a0857485430a094925a152b29760bb2b2a09a22f44f4a092d0ba4d5190ad0689768a86d12e3990d13529a708479922cc4fce54943444788a8a99ca4ac8f95a9489084a48f8e52b42b5210bb4ad4d25a1211211c2a68a925a4a4bb1a232459a4a24a4693224a18a4f427aa69352d4958a14842964fd2111254c1dc71282284588b346425a8c9352e4454d10c514a948949ca6aa261192522b69f83153f192928908c929205d86d344528ee24c2f8872de518b51c2a1855caf0af27a3554324a47856c7711914a25c2e5152ec6a95a1aa8fa2653c889391be5ed1d))
(br 141
(br 187
(k 9 22 0x54a722b23ca1a2847292b0329352bd09028c628d52825787756c5692b12b5e44f4c49612ba5354f1662f2899194a42c25786acc195b25d3d14a4fc4f55516644d1d09ea1253c8692b2323848500d2ab635b7e948948a62b6a0a7a4344aca2942272928a690a09484b97634c6b13620c518892bc5996f4d456ce163c42416f6bd3d08558468a6a212948699420ee9592509f9422d486885135384bb09489e8b560c6b1c24245fca30bb4348c85193d6ac6995eab8848d315e4349284309494556c899692a21ca8c889a6a12956d3921a4958f025d0963c588a504bb1e688949c25d84f525226c189f8d69453444d5512e22c5ab05da4a434684a0a320ba8af4a4912825c8549191ca5085a5192c456412a9ca52464d11353859d0b7a320a0a5653509272089424ac95d28a2e4478e523210254a529e89caaa3444d45055b15286b025e8ae84acc50c55845c88115a46509069a12155504b11092e412ea09922442a55d4f468825d0910957429a6a83b9465485793a212604549a69482bc4fd4d4244fc6a9528682a54116227e27e5496f4245054513d3245352b2d427e2c2ae96a5153524a37d1f0c90bd2ea17aad91f22452859504355910a95853d0e227a4c853c898648b30be37d3d0e294972122aa85e8245550c9585295642c29489b30a4acac9422c2a88192a7ac22c23553d4e492851462ab60518249a6ad8bb4f42951f2a2949670a54749a844ad20ee4e4578bd23e07131e4a4a32ec972266884f464a5212e6896114253ca893911f535190bb2b256c428993852d)
(br 55
(k 9 19 0x10a10914e2a4c79bb28610d3d445ab1131872d4699665e42ed4f1be8882b28891321ac389a32ac7806269a22b38a091d15a2c48990d21422263d3d21ab2ab60bb1bead9432324ac4494b24a4d45294212904a45ab42c78c94f41a6969a24355b26a5044197a47cab8a291d25a25a2a46f91d167515291111134b4c0a821be448c7252ba8c91522844e86d13d1424451d08544cb31290d10f69e8ae1aa222538a78d5acead98f2ae1668f85990a1dc970bd20c1724646aa5220c5649ea2217650863a3a18e6894ac289c94308521237c639132cc2144a4bd13944463d1f25c37c2e4b324a464a086886892a44c970ae4752d11323e23a9695b29e50c868d58a74e4890b91434448c94ab485e8d509d09d20c4249511e25cb10549062325890d15a448898b1284284589720b14d4959252824b44253912d4a42244f4a94444b48489d1aa2cc6f942119222448a12e42e41e4a922610a5894325a1626a8dad0834244c7b2f49683690a1be5099227a4a455c5d8b526a8489494213d2f4c90d31769c92d5d442450c12cb144410a58aae2228f85489a31e31c444bb29e2b83da5a2326a86f94216a31c772654d)
(k 10 22 0xc90a50c921447c5f6142cc53d3923e0e295828c714b5110df1191c22cc6490a14e638a0a3e17c1769ca22b48528972bc256ab8e1023444638118be1924244f51147c464b185c8463848fa5a2222ae5d95ea688f88c8e10ac8e2888df2940508f62f82f8da5d91f2c65ec3029a93d256c194f5343264b46a8a322658cbd82e4bb1c2b3a9a224295ab2bc222d59660d630e11e5d8430bd0af2244505e2446d1a22f45a8d31c41ac9d4fd4561cb910a2f4698bb2262c460caf5342442ca2569c976c392d1ca2bc7b0948f60c5224af5fc29a888a115e11e4285aa7e37c5d89b294d384f45dbae13ac994d2c60bd4f16610a4644649ea222f460caf09eab69f89b31c2b294a3edf87e1dc1755049c93d25c0ee4445792e17d290df2821dc709291a22525794a12d1348691f4d40831344b4775a4889930eba52ad89495e448ab9251921928f9390aba524e5951194b42ec729c205a17c2ecb14441454448f8be384252b69451c24b87090a5284f4b92b62b6b0841a321764d5831122947095ea686f8a30bb0d316a37c4b4bb2262fa9a26c09a2224491f1422f827136ad829856c6b2243246307b17c2f089868946969252561724446b2521ec4d94a176176a68a68890be3c83323e0d12ec6a8991ac534d305ca9a29a6982e54d2ec2eca514d2725a9463b85181eca308311128d4d2b61dc5f05e0dc5798e28a4f49a8ada821323854d0af59c2948695b1114f4df92528c3145d8a35a49703c2b450c1cc079ab4f458a2209a0c64287283589a11a2c48526403c398561b4971422f4b304a4a51be8f88496664c2128f85a972604418c55344a450b560a5284bb14d13d4a55b14d25ab282eca155c1764644253d5344a495ab65a41ccb30a6a7a8fa2216a31c5347b0444c728c28d4d03ca9a464b5111152399120b518aa69a616a2141c4610a32a44a9130565281ed4d1022942047107b2344247090a2f2535692ec7711310d07b1325d89b112494a1a9a1765284d46b6ac4a44a53d096a7a8894156caf0fd8f08884ca9ea68c78bd2221ac4294f5a43b8af094b1e25252b5616d5341ed292ec53859c2229ea5a53489943212434a092b63d5b23e4fc5d4b08325812bcd597b2ca272888bfa3e2ca358479510a144cc0884a22226709450e121223ca2884a2642a9a2265f44c8648f226c638d12b6b483e94d2746f84a83c8e20f26897113a72cb48df23216d464a28a78ad2262f50953470857896a9a254488ad98e37cc918f11f4fc648e14d47b08ca220e50e22d46297a15a1a662a524355b05798a31d1d1135a44e4948ac9a66485a93a1694a463d19212384bfa6a37c29e849292c2324869130e538444d1928a07928494adaa691216a254a59130a929e152898e11ca222a2a9a29a27a8c88a1524e894a3a152688df295d71191192a253c9c94123e495691351b4c98bc82f2c61c51107b1425949592525a07b6742f52d4647083247b17c2851110947c14a274509761764a85d8f626c284a70e10e626d6f11947c6d11f12d46444d0927223e1f8af2254d69c57)))
(br 105
(br 82
(k 6 11 0x5482084f1521ca1be2a48913614e5a8f2888729420f66882a52d3143d8851223941944496a8886294f1ca948d60a94a495)
(br 89
(k 6 11 0x8f8de0dea69112c48c9290fc159621349c89a18c9f90a2f450847c6f4447b04f51147c0a947dad0c6d5aae0a12b423e4447b0da2a4359622f83246f29c2f4df)
(br 68
(k 7 14 0x27223c51447d2d2da9ba22252a0856911192314ad28a445295355b34e1351ed7f08892756c29ac784f4ac63da728c34e88888894b26ad86b12922247ca31395849a864a9a2224dad213763c8f84452b2f6a688faeeab88893d0a4a2228c6893d282ad8889594e44dca6895062a12445415a49a92b50c324df0ac94523e4e4bb94d15cab88fa8628d3f)
(k 10 21 0x4442d4a32862322a2a1a3a28644456a3a4a41bc1e471444344a31bead86f91f63c50428d291651ca888df0c74fc0f12917f33e59c6f24e2529f89bb1ec98b093f1433441bcc91b47b34e0f601e648a928228456c1b52707b4642f9620b11bd2b15b256222949492f65049c88f8bb27a8483d8a34643f17b4fd4d0eb86d0728d121a3dab64ac7929a4943aebd82b47b31e1929692b56c4454d4f41095348c84755b4e46fd3f1ec368a1849ca28daa68ad0991192447b444b11be2b84fca0a861923d8bb424869192f64ac96896a4aa68ad94327e9c8564519452c69f95715b2862b82b50928a5b54d0ad0a9132a68de256d3a2237c17c212948f62121422c49f9924e54d036a7e6883d82ba7e8c8534ad86b1ec518a9096a7e688e516a27e628df4459309c12727263c94837a2237d5b1ec1bc4444c8f62842ec568e516a3142707b27a2c4c927ea6896856d7f1bf28c7b1bf31e1b49ea861624e5252ae37c4443e87b2320da5ed0917b4fd4d17b256d387e03d8d69e8ad34e50c1ec5d0be15b2b48c856a9a28a9285f0a294353446a22588df15c4a41ed3f31e1bb2fe37c5728a28c27a849452da1393f5340f688884a9a27e564a6a7231e2f836b4e37c3f6bc2b631c142949413247283797a31e688f606610928a889622b6494949190d626c1d8baa5a3d93f5341ec4fc849622a44648890912d5ec50c7b5344fcd111169c3f0a68851ca232564848991b42f96223c3023689fab69e8df15da108124a1ec324a11190ae9f829a5d884ab63947b0da5884e53f13f4a4d11bf1371ecc789ea9a24e24ea692b24a588df445930d418f06f47c47ab628456caf1ec1ec478a7af612d23ec7ab617c9f92b5341463d83da2215b1ecb129a17c2f6a6a1227e15e3d9421f81421a81a8b14447b0648f6a68aca4a28656c1c54d1b46f8ae28a4ac0f61f88897f1bc6fab61596fc6fcc08da9f89f8be256d3b9602ba7e3d8888df922369090568f6324a68a31111b46fab602fab63c8951be28ca109fa3a49c24e569115349586fd3f494b16f42123685ec3db7e9f8df0345112de3d86d127256a68df56c4ada76bc50c5e43da224e41425ea1225a565190be53427e8e935232146a692b13f494b108f93f29a568df16264b421622b425a3da124a448825458a9a4fcc913924a6883d8a106d0f656c9596213f2444d94d67468a22c988633e11d26aa194d25246450c929923d85a894a4a3246d0a329a4ac8f92708f4dcbf8564790a94f4b38ae63cd386f03cab227e9e8a31490e21bcc556c4fc549a23061ca15ca28f658cc78a2909534515a707b1bcb14441ecdf614146968ad31e2f4a491915b12d26451a9a316ab86d0c937c95aee0a69432b4515251a23d85683da72564a19574fc37ead92529a5182b45e8f2344628ad94d28c464a6866d4d49c8e8a2a4a58a2237d6903c96215b1463d8ad8be09c53b1e0a692d324889191a22b68f8f63793f07b0a32f62b6bf95731e9c8ada861b42f6a6a4a0f20f69e82d454a7a1bd4d07b29a51a2237c1eda70fc0888da9e8d617c4e41899d1e423a5692517f37e9f96237c571bb17f0a297f56c7b15c1395714d28c111232d29391769f8a290953456c5f0fc1e5a71bed783785694d0358de4a8a1146394264b106f69c688f60662c42727e14d0bd1ed1118b29a8c89f9a22724446fa120f6d387e27a4949c8ad34e50c6744c8d11e44fc6886d212588df15da11bf27e12956c5701ec9915211481109284604b1534465a707715a4a42f9251be3789e87b06d27e518568bd16a3ca22c98928949195348488c9091923683e8ad1251ec388d11421a22d4a34441ecdf6140f629e969190994dd3923e1b4324df256bb856d392524248c957119272a6856856a7e2f8a69291a292827e62946888df5a451))))
(k 9 21 0x25a12aa685da4a25ac78ac8b5444384ad8baa7212a294df12569cab84889ea5a1bd5963c9b8b52ec47ab616a574ad9523266385a98f58c1491c42b251af24dc6288f2ec5aa120e631c3d8b11492b65189722456c56ca337d1126a09486d60c889460c5444648e12724a8992920c54444b46f888b4e4649a9720f629e5c96d26a4a495192ba860ca36fc4446f8de0969295d49515c4442a48ca72494729452c43066f8368a517aa896d1ca4d49493924a9ea9a9582995724a232494a8939252a6a9624a2322ae424ad9490d128296a720931764b4974945349494a0934e43248ca824a4d54ac6053f1bebb86a4a327a0a8a2247468b0a528ae9452125888eab64fcb4a862cc0d156d4114a4fc9a88f82ec5083ba3e8492b0b52128c8e10bd2ae948648b11c242a9a394ad23a13f62c545ab1291194b49f96912d2d2384a9039aa268976085324958ad1a2435451669285a8b10c923e166968a350452c52a522b6688e535513))))))
(br 157
(br 61
(k 10 29 0x2ec05444f2c42c4992ec4385d91629c49a862cc4b849c2c5432ec3c8532742ecaf018976688c9484728588ad086962161484a590d2b45e80de5996224c1c45e8b92ca2b44d4b99651665d4b126416249a428c8b995b15a9388ca5a19a24d290232c7aa61c458863242153464a4a7e4c95b12150cd12ed390bd26c03590a9c9592524f42342947910624c308850b926414e6897a2840f2498528a79a510a9e8a154c2e4b35d52d0b31271660b9190792e413cad0d627a589832441512944f126286588830994f45d4589a22cd212ec4d8e54442cc23a59a2218c8c89337c6a8a68b114f284688ac89e96d0a50c656a425e45c8d1272a185345090d162c792e5dc6fd3f02f51919a2e64f49f85d28668aa603caa652c8d177334408a99325c8a608513a4f43c9622841f4529391392f49e8b493f48496a321622942c511244465290c8a3254ca19411534e42852d23a2549499a27e27e4f44dd692f453c8d0c1a7e58943344830a714d3346f8484b12d23445a4c720c2c48f8c75dc097324af14a2b45326c122578ad0428a9a7a564c91aa3584292a03f214b103089114a4c8329420a55ccd995e1326aa420b912121457976162529291192b44a8d517a4e82548f97208513a378b923e23e8885b119234b10b135451464c24248a3edf94f25a1bcc904e9622428f836162324a731c19c34eb9a3e43837821c5da32484a194206f52c9082729c2145c8d610e0675bc29d290bc5793f13d23214e1bd5326e35992668df2cc037a425681fcaf14e648b90df2540ec872cc21852b06344319168d81265c9212a21622e4129334ac8b1265534e45089c8a9a22484ad12116b44583121139464a99290c193924d1113913d731be0a49623452150cbb09326d2b046c429922e4b30ae34414a0f25889927a908b90b114d594465192fe1f46f4f4b130a5b43c850b221748684aaf29085893d574485411595149682397214a9489691a14d27e5dc9a90d544ae8a8a5a5ea360bd13517ac888d1624b8950ba514d1056962614a493d1a22e5432ec2b6214c9069d2125a63cc92965744e9666a825cd11122e42bd210af32414abb9691129488d86e409cd52aa07e3f89328429c3f962126648914642e46491b1229482bcc917723650a4259835446cb7a42598bb1723454309323c4a4908a51262322ed4d28622499292668e5059a3217a5d9be898464cd0a4912534aa8184b118d335194d41e4464b11942ea344b125a4289509d29e08552434495474aa82252119221416228a90ab6594ac9554e41e4688912943244e966a183095d0b14e4a88d126e554a493d2269a81852113a13528a2c449a422143c8952aa1a2aca728f82d64fc9d3250d0324350c91dc1dc9a9652929ca42a684842c456d21274498ad8c2214c91212842eca549c2a24e9550aa214126ba86449d1614842e8d14d4aaa72162488a546413abaa52394ad00c2508cd1122456110e0792b42eccd2642cd0d04331c2253d4845e85085d97a4b42648711e4e4284264bb3340de4c8bd2cc1328984c99a5788f98e17a2265945e5352ec2ec9110e19a4d866912272226429210873345551f2cc2cc5788694f2eca509c9662944398e58a3221a4649e8b113907f4b41b52107f22621c91087334b312910c60c4298e17a4f48f0485771fc428b119a44caf3242ec2bc4856960c2ec3317313c112b485d9512329f852b1e1bcbba2614f4fcb789914a4183f8bb23c224174af15a2c49b08f31cd146c0bb1e49109e21421cd11422cc122214870f24e4bd05689114209e5d86d0f25297510e908488215494e4908a48bd949484489192940ca9caaa588e5444464668c937cd3)
(k 10 21 0x5344b42d57564c4b57f2526a88e858a324a539129272464cd0c7841ae6444a0a9a0a5615330648ad31d690c75dc088972468692424c8850852961524b4ccab23245051107f1922852102a5b5336bf96f27e539aa232232999210861524cc908d627e27e4f533252648ac9330d6d58589722aa1931ad3d0b12e456a226384c863992192909111422c49b1112f42e49489ea421c40fc13ca1133302428418ce17a3684194e8c8529366696609901a4509aa5a89c89714e8897223a54854a4210a284c911f4a4b30c63148b46c9585984a8b12420fcc70ac84d99a2de2149997a8c8c50a74840b52651925259842992042a668c92131d1b0528b32654304d94a1122945bd1b2522045dcc711a2b68e9324fc2c4a70852cc2245885298e16a5088b27e236538b305bcb510a2ccb12728c85298a38a22052a36549331a22749c8ac82854123a2ee8ca224cc9c88d2d453853992132628889330894e4c723c1124d9be6982b46f92d5041662e42d86b46c13cd511e2743545695237d190b520c46d2903394310a26444897122598e51622b44788d8d51a625c4e88f32462a4208d84ca325a9292cc568df18a2e48b1a28985489c811e4a4c52b433519192449a6066484bb1210908a60ac43a724b85d8cd1b417256a861432eca501c453172244588f2252908ad10a5297612a01f9625da322842845498a29c2c49b1b4728628a50c54f4132629762929f84e4b105d4b5190bd2b42149c858a32639a60c52a4508b915a29c4d8468a71364b44a4790bb15c5086517223ca513d18a0ca15c6388f2944fc5f27269a56149232284514ad14525a52863aea1524f4c534c4a8056628b10ad162339a62145386923a9086993d1624d8b91ca448204bb0d621c588c70565ac974442bc0fca191d12a4640cc548850af2b45ca2212a2c5392ec2c46719a598274504b31929090d04ba9a54852a3a4a472a2603f9332cd191190cd0b3465332724344889d324628ad07f2665c841a423941b40b622c6681fa86598aba7e649290669132a44c859972132368b11229987906b19a2cca52bc1666489085885295e8c82da526684190a5385786725c2a52b2226a812e64a263146389b1192cc528bb044a7a5651137c93))
(k 9 23 0x1461e48485d52b15e2745686d12a12a3d93f4e453484967284314cd0a91765984d52b2c433427e998a515125a15abaa9a2ccbb1aa8c8568a6884aaa94aee5044a4a4a9a4652b028d732923b95a5a49727e2cc4689591e355390d65c8578132af8ce4d9921ca14e2bc8682bd5b1462845056b4a4589aa1caa89490c916b0b14accd1469284c8a32c213a5c9760f65ec1462c4669761769689689f896a9a5d97a166648668d619a1ed6b494096966668f66a8ae852a4a25a6aa568c84a4939761765eca11928483d9be8983545052526a8986497219a51849d4d27e37c9b9764749ca8610a2442ed3928a27444ca915a252729c204aa6e5e48c9671e4a68c500faaca5a56c3145e8ad25c2942921149711a1b4c515214a569461512944285f1421b49509710a254928a52c41252a4b127a17aba8a125a0f225c85534bb4ac59a222ae2ee2f95f05897627aafa2225a4957b14922211e4d8df224958256888da2568c82c4a925a464890ad3248488491112d4ac136668a32128c8c966c15a94851a220be9f84499242415c589091921bc0ac890962221385f27e2ed9b14422230258a56358358895ec24e4948c9622549f85248917625295836a32ba853ca7176b389289ca32292848bb3356b5342241ac4444452b224c508926c638cd02bc8889918e358b117a2224d888a9a2b4891be50d0908498a2f93f1110812c4669092ec2b46f992ad83592b12b09595237cc51372ec56a2217a4d8a11510b15144e8a125a50466a922b2394568b119a28c4946b464a501129e97a8886b1462224942d62ec8ea3231d3928a588e50244bd264cd08889b2f458942222394284cd4a422258856d2722221a9492d0cd464bd0af2b62b4728951462225891222226c5198e8484c8a893a28457826c57a4a668790852c4c91ecd3))))))))
(br 145
(br 108
(k 0 0 0x0)
(br 134
(k 0 0 0x0)
(br 100
(k 0 0 0x0)
(br 132
(k 0 0 0x0)
(br 114
(br 136
(k 10 20 0x5b4d50ad0c750c628a930c68c814ec2be68ab623c18ad38a09aa2a4ab033b1e29ab39361435ecb30428d10c22d4a90de574969631843795529a4ecb98ac9492baad8d126c50468a8619a1360e2255412aa2825497965cb98debd867a862d41824d98a2ba688438d1156534345432cc2a44b43d9a2644a32c419e689330a9504d50a9085534a4952598a4aba13c5945955d0a4b0ea6ac60d2a826057f2da5c5a31414bc5fd331575dc5ecbba7609b214c70a91715b4152ab98a4ccbbace1495e4b297f2ae03b5ec54a7629a678a6b2ea19868d8af95b0c3156a496d0976246282c549335451ab1525752914331a56c0f226425cc35ac25d5b6dc2c4162b594624c5e8a89860652c4398b497a33c9b60417aaea9214356c4996d19e66818b18b624a32c49b17a2920a362caa9bb2d6a89869489491e03a89f8c62f49488f0c69462843791ab58f62a2358619520f630d8b16720c2fc33cc324cd52f61662d66189b0c33545e8c531c4a44889910e1a21cc2b854a6663c5245a4a497a17adb8c35142f4a291e4d8514bd19a30c525672f649826c2f47724c6186195a344c71431674ccd58688c30c72b42b17a19a15a614bd0ad31c6195751457d7b2cc26c508b515e68c5683b0c609b52567166678515430c32b4689333550b0a912608f2a4c50b12164c87b146146508d50d5162638428308ac8ca30c4a9624a4252a69570d50ca9f8be96d2a2a093129254b0a0619522c42c5290d2328b50a91f46285e8c518e508992341e45e84688a8f2488c790b4a411a948668c31e4b10a4a165349f8d22ce5ec42d4925e5449f8b11264c834899314ad0c50d25ecac9290a15b42c4a92fc314548810ce31c5f8b511e1326186695a18e3c8618bf11e19a22a6195a33c910591524a4bd0bd0f628a8598918966419cc72824c4a103718a282aa9313ae3ae5554515f2d618abeb4603a132d195a12a23c1a4ad26294857c7b186504478c5624b126cab49431c50c7b16316b0ad5b4b983da86638a196d18a3989490261861929294bd95b02a43d899ada61ad65ed531432fe55c39857d5d2a231c629412666045a8990b6a7661946335451530c095d56d452f6294359292cc2d631cad142494628618965ecad86194526cbd15b0ad13b28c63d5b5e44199913f2a430c9304aa769497b3551f)
(k 10 26 0xa99861861522cd1b13b1aa9986196a23c30c25a6193b2a43f8c514a1dc478a32e42246a95b2b22e4c703b9772966aca93464ec97825cd50ec59956988dd12f0b946c478ab1425743054113242c9e8dd23ea484cc558999aa44c5989a84498a26c6091f17224cc311b1aa51824cc34bd311325884b42b42b4c515210e4b49b46c8f89330c46ca30564a695a2a51b11b28ccf0af8f2535450a323c46c4d4c28ad2d2559aa14930c8e855c578c32c48e8acb321944093624c478a6a8a0ea6385897e1466a89f858aae50c468a10fa5645199e1ec418b31351575ec2f4b330d1b1492fc95832a314a92865649b1815150b0a4a1647c5185e8b130cc705ea164784aca91866aa8260861846cc311d2a40ea5488f15e2fca18930ab28cd54c44c86a8c31fc6290b17a5c84984a89e25c09b2b43998625cc288f2f46389f8cd9668f87725611b30cbf1493340fe3b88318626c2fd1b0b318646cbd0ad1c45199e2bc65cac8aba560d88932754906f334ad0f617724466856a8a37438893067264bd0ab13625c8f15e8585248717e25c498af0be99e5449891a20454468d812f40e26189b1662d42b4930ee15e1563b8958712b24f4a09661568988992615a4f4c333c12e858c32f49910b1564785a84d8ab236618b30c32fc3b94609b2cd1f2a42f408d1dc6527a2fc5687d0f22442a4992ac2a49895d0ab2b42d46b0af1ec5faae1528d824d0b20c1529889a8bd24d1305a95251851a3e23e619aa12b156a88559511466a86a85b27a1fd5f0d512b06952423cbd12b354ab03b30c25623cab2bc2f4c71492ae4189e9668597202f45889e4d8b915231c17a55c9f91f52c6395a618152569862bccf2560ee136564bd46c2c4a30af9864d4668a92360a5a6a24cc32a225cad0ee4f45f92b2cc5e41364b8ad0f630c498a92f49e8b90b117a0d230cad06917a9e84ba560d254a922561265e95e0bd1522bc9b33d0b04b95e28c5f8c3354c14a42cc18ea48b9252bb83d8de142b184a4b3172438c091e2bc4b44b5510288468c7214b10b12644e89a8d22e442c4682b932aca920429622c68d8b913aa488d8d293aab88d92d0b1172ab8811a42748728aa082fc8d15a4f52902a5292a22e4a2a7e11a26cc71432cc504afa968f9860ad2c4252859822fc1292c42351b524a294609b2b22c51b60426446cb14b428caf141216418b682355725a2e258d4946c2c4aea8a11a4d5312a208d2645888708d159264578711dd292cc46c4a44b88d0348a32347311b5f49f8ac93aa492d102514c333c0ad13a9a8ac91a2e4948509525188f15b20c20d132166a9a29285349e986574504d525e1860ae97a5453f0ad2a20b31465685e9865887111e0c357cc10c32e4304618b315e25c4e8609222ac244609522a23b82acad2e426c5591e85a922a242d414a427e948ab9415443890b3542cca14944d4679131255045c94910613a1466a92918e1aa9a8c530c0ea6096624a11e30d291aa859a28a86084b9a21cc558524d18c71726196219e1868d96a1461cc604c33542c4564d10b15244086f11e27455862972186604c72142928d97b1a217b2c49b0d131455b2616612e15626460a8255c5057909926c5e4ad0b916a6a84d9a2858688d518a2ac588b528d2b1ba1861869d84f49908a93528cd116a6a92b1561822ad4d44d21))
(k 0 0 0x0))))))
(br 114
(br 112
(k 10 21 0x12d1814d4518be8619464d45bcc14ec30cb489926aa082b4b90ac90a4d44a4975541165c9454c44d4c529215a2568597723c52425cad2644ec4b8b795a4a4628c128c25256861a16314989491cd4d15929a304859351462160b93053b15350c42d8126a42aae2b230c1122e55909d6143b8d115a4b84b8de1862b2568c20af5645645597a2b2618c51cc30c4fc2e56d2625345e85c95aac8aa902428534629020daac8554c30e6568ac8c35b41bca495b4b5a105c9462ac578b50973045e94a1692f46284e9a24c5354bc504156b68aca92a981a22b4c363cad953083294564a31024d52f46c4d415eb185797a3d85e82f53f58cc191b25c8995b13557c9893308514d2f46dc628ba85494d55caf8991942f4af9365854105e53f286a091b52404daee44c8d963137534a4ace5e89330657c12c25c6097a9fa5223696986061850902b0b1e04b8821945e9860ba51ad60af0c32f4508a3116c2ab226617a4b8ab146102628ee2922f462a6a1721824c4c30f62864c9292665683d8518da3052b4bc2f42d423cb915e1725e8a4a523154d1770c34bc59d4d0a6972354aca8625a30d3725c14b30ca192e1ec5f08d12b2bc2147d19f5b44ccad0851022b45849330c4a4499212a2252549492f4c142d2505ca9a0892ac5c89312530c9912f23c2d6628bf12e24c4bcc328c186928bd1ec27645849463126618bf4c454c518428b58a3047aa6b49122f4b68951324d5532c228c9288998a1dc971351535252f2ac524928f6085149097504949255ad4d1352f4c3055c96b1e4d4a794930d3146c1024d5311260f216226a508b51569897e5b410a448970895f44ec4b497142b58b094d05d1024b9310890d425c43076498be8be10a584969311b4b907b12e92856d6913724ab58b48796144ec92a82036972a8ada4d45097a6a89785e88530cb991314654c1bc2e4a489b30da107b08529c5f88f15e1dc3189b27644c51ad605b1bc5789290226c20483266858c781bc44986204850d22bc3bafa17d0a34c47b08530c30c989720b95850b09b3145d0270a981d8a62c8a49525c8a492a18c3b8c78774c49292660a3a26a2828d85e92d29217226a4ba4a61830d352564cc98aca24a14b46cc3564af82ac4bad2294c998554c1252f46194946c5795f4a416d4d49895626a30d2507b57cad04b986498318aba7e5ac16924cab9652b55314aa18928850a9a524949330449423c59c1852b292a28b92a628a908a0ada126504a1aca19d495331330ad52d293050b0584a08992eea5a92514969351254cca795726228c55a3a0a997215a264a70bd2bd6916a12e4184b88f306bb93127e1531062649734425cc508e90660840842ab229431935135344578c128c2669f9690c51a44e877142172568af13f2d43d89f9532f4184a52625582654911b1469682f8b08b0a7e4b8bd2a6614568a98f62da8d90a1722b451929102608a18b94c4c34bd19)
(br 133
(br 140
(br 103
(k 9 22 0x418b332ca19250494bd196a19330912ba388cd444342494a12b42225e8ab15e52c4e895b5e1eca995713305ea6e54d690bd0bd5a4711294942fa36222418a1897039ad255cb5ade6585994b0cb5bc4448326654da126430c26cbd1732843587b1062bc25ccb25654cc1029262ca146cb33062044495304b953284b50a88a102e2bca186bd452ca88a6e027479344b30a930c448a10912d44a511524598ee1a23589b0fa2a42cc6930616aa18c31434442d4a119a9285252519a284888b520c990c303989d15e68848a6a1491dc578690430e6242348af6bc9914a444b312e54c0c25a89726654c4895650c444618af0b5142444444b08d14a41cc8d322294b312b0390ee599532ad93143454ad05698620c579533041732865a9412fa4f4618a8aba2793309913616a379611225f46112d444166a19a109130c9995a45431e4888113a398999730b99669b899a5625630cd99832e6ab82748d87f2cc5789b50ca90632f660996ac8508284d117a30c9985095a54d350ad0af2ac32c5713a5284d44f3162bcd10d1494529664cc2f4c30a5584284578cd2aca295311a4e9a2234a10a52d45595309b1a44b87319a1350e6494b326626cbd02797a6184d8968d85a89795e3344b8ab17a594a9873186568a98de097966b799315926a9b95f2d660c398599862ba999964c84d8568bd30cc1055cc32e69b8abb264cc55ccd133574b78b78b39332bab59575142e6598244ad30c9996f46d115b4284a9830cbd11b26c5585e8ab181494b091b2cc055ab245966524a98972844bc494b32bc564508b99334b4832644ac1744c89592f2bc1fca517a59859aa656825c55c9b2f4c10948a524a599550c625e9e91b28a2e6ab859a56658b58a88a8aba33533145204aa9571454d4b785984cd6d514aca3688aee1962922f465a4a196888494888a61663d8cb4dc4dc618658ab0889254dc5293226e9489d2cc60aae54d1d)
(br 94
(k 9 20 0x8885092f12e4788509314550c9983710a6588e83196a548658b930c53ca49512662665a8a484b986574a89330a54f52f0c325eab826a22ca52dea78b9aa62aa97839a928883886199654c5cc388cb18c5b4730972e51b093095926c784d98653c4598349414ab185294254c888f6bb807a5488b0f21ed11172088932658c489924c264a7099a22558c78fa08f31c538ab0f6459420a94445d0659720c30f45dc9791607a4bc931222362525bc930c654c4ac8b63c990659024844d89a94226a26caf937296c789b98f46ca186191607a47a4a07a22c2848f08b2a4618ab13632c30c65b1e12650c7b0c32451125c1e45c8e204c99622ca1186484488b91521322745c92e2364cc979561321565481d53529e2ba999370fa5084c8a125d112956924a0946589315a508850e20a71352b4a10e42b5650d215d444790974a413512e8d8a5156508851d426a498a52522668892f1934dc8d9321324a44d5550592949d12f0490a4194710992365389b91b32c445290a5274558888712448902ac4dc974949799652c21471037264529432365c9660b929e65849848afa10a5c82c62ac852e43d90292853ca5a4a1252ac5c922bb8a89652b4302408a519618e494ad2851500b6a588518e2047924a2645689b24c0fa5149293726ca984cc9291b286a584f31ca109a9422a46509319a2a44295e12654c9709722226606e14442a22328888922222589292f2864a429c4ba369a81e54914e4996619350c4d44d51b2cc4096a10e15f29c9715f2965989308708123624c5492e244388ad1361d894945124194568a91262048d0ad15c2b45398e12e224388a504f26cb530c24c29cc711e26c1e45b08d194136318a191e4cc31c9328409e948888ca5985491530c2cc8d94312623c97018ea192f2e625d6f13c959331352ccb532cc1)
(k 10 21 0x25a24c13c319960c216a4b8aa9512924cca944418e889a208b25c659720830e6194468c72644489d0631292368883193219621d5504c90622253852996288584388c622c4e94b224a9038a2252cd10279325248e8892e56903c8d2234538a509907126e548c5444294d199622252cb564c58c68c4a4a532c5257704f2e468b0a053ca5aee26c1324189b55d1b03aa36ca82e44f32c2651117764c2655f2945390a2be31c4695a1492b45297129657c428639262e412250468a5e5849692514946c23631c96929265110a91653443089b94a4284c972ac8265114740a08c2afab24a48891d32c4a4264574ad0ad1fc2d4894444e893111294274851332ae294cb09a95a12252d1b14a0ca46c97a222362b56107126a46ca494b10a3981f561274a90851292342349918e2364e8793440d12643a85d564528852e5770d112609307d1c4a94444489d0979265284b97211d2ca544474712c25482197265ad228223a2e64dd290ba15213a3394a658d107d16a1964689314a88b0a5984dc5c92d4945285ed371724a4cb12f141494d14542644f44f099294318438764d42b8b0aca1574748111a11a6345053d46c524438a731c4f420499a3a23a264c7099ace2044c8c74a431ca50b32349302346110a598a5157474d28b503eaca2668e92964c4949a9292ca46ca9444282d383282a4655f48d0995b42e4204634740ca4d4b34a44f44f32c1269481c8a928a15294a22294ad30409ba22339322ca266888ad31c284cd0b6ace5bd1b16d0ba26e88a4a24a524a91251110f69ba3a09123a4c9722ae57ccb1330c323631c4451b19aac91d186598c510214a5c88f111494851112ae16697861a6e4ac165630a15bc2848114123a5c9960a508546c46a665e4929292223682a4cb2f230c5a8c50a523a55c979724484685388b102528f6c28618c299631411d2659315e23c659724b81961085696612e3c88f26425c31c6684b9964c88f4a425d210cb20425c6d01ac3e9324b8852ae23cb908d2842cc2cccb4742cc658f604ac972652f2da5fc3d8b911e1668d8a12ae20c890c30a8a662f64ac2853553ccb12912146cb9181196bf8172b092b2be659215d4172a598b2561969a8a8a7a9785c9352ca0ce50859a36568508c0a362e44d08d9964ac97aae52aee17b30c444b30c3224224888c513a204369751223353305915d30c1bc89172528cc8cd0a925c578c513a285250ae94a5384752509729425cc307d13d144a90af08123a5c8ca1964489093a14a5085398e0c60a718c9731432c5099a4c8584cb2ae0ee32c31a3625e6292509709318a54a22478888598a532c7b5a42e426e27a4ac2ea9e29ca50cd4a446996282c4832c2b5d427aa089d11a3341644dc5ca52314cb081285250cd1ec4bcad454ab)))
(br 110
(k 6 16 0x6091d2669b84992f26e1824cc3988312e58d4911a1c4568992cc408598972c44787315229261c9309758cbd49422d3d02925496692963106678a5)
(br 146
(br 136
(k 9 18 0x141167292d18d1858ad256caea8a2c2bdac62c69a8a494128a60c5584a4bb8b1282608d187107160c9759c45858497182bd8a08851828a9863460e2949830dfa82658218c330622c39a8a15708b574558aea9a94a6a598a28c13542f4314304c3162b19150c35642c45e85ea9a1672c61665344c8e6589710bd1d462ad219aaca8a17a34eb786f23c2d64c99e2b20af182b4959162a788a8cf1623b88a98e28a16aa791616d2f46795a186689aaa182644d9a32522a42d48b33c614c989a99e5ec458344b11cc50cc71931acb30598f207e252569322a44097a2b22b46896129e5ecc99aa3062b6c989b2ae62c0fd7b0cb19a2a46b19e08e902102a7b06306d189b20cab04c9660b11e4b092e30abc8614971a2ac8614970ac1324b87a1620cf5fcc2af2254851592de9482cd4f09b474e188b059ab2c985f06933c474c12a41065a41f52953ca198b3025e51530d370c3031a8a588a914258ca1855a2a32c6a85499e574a894558c20c4b96922a6188a926b08618a18a9186c29162c2638af83c8589515644c8a92523296615b28ab18458d532ea188a9262be56cb69663b8a28af9664dc3995b2b250c499630992864d4c4ada5684dd610b131c9488f115354d14bc334588770569562c4911160588caa5254853ca92b2428acaba618cd0389622645098e14f4a4bd05e93230d45065a9e152949672acb305999a4a46188f0329622f4a915931cc10c33542fe2b2b3a521345754529a28aaf9371371aaa18b194326e515c3050936b586196d1664dcd133d33)
(k 10 25 0x18c334932b24740f24089aa861364997a0cac1812cbd0f25145c9592cc26c579062864dc4194533c14f4d431c5c8dea496d28a0faac84d90209a53c979452864984c88d85a8408f25c8a618f46c9b17b31e2ccaf9591945e54555c52c5e88d8fa17a3894512615c1e4c703b13d31d4914d0fa5cb0212a2ccc78288a79529b84a90a1325c9150655bc6054504dd3d0f43eac22ce0ec319366598615a2cc0ca4c88f2923544cc31cb32b4771860c2454478d52921944b9260731263284c8712cc24c3c8a2ac656856a6613231c599865e8524598d21342d8c309b1dc6392a039a56b186692631c9995e13509d15a49966282186a7935256525632ac28208d194912ac309661863e8ad32c1444b8be23c20c618931668a82895e26e07332c498c325cd5059922504408659262b44c99a0af334b10c091d0fa24c4892e2b43897a0c6186a488b13d1595243881dd2b32cb30b3474578244a894932c2ccaf23a9985786192e5e99e54818f2ad2b03094915e9594b14d53c9309314c418a485249332da30ab60c4592e04aace5249730c19a2b452ca4ac6558498b19965e89b9aa30d150bd4cc24c24c24cab17a4c85e829cab2645d1492c455c65a361c4b32e42fa56856a92194296b3859c930a912ea59150b317227a9218c639861021a49b91b12e31d8f02e54918e6186526424caf08315e6786181524d89127a2345689730c4784c94e12e5cace26a5984cd6724cc78c70634accb1332de10e29cc307d09710c408389224d87b16f29e5982f83c8fa11a389a10b65244b9265e82bc9588d24c5e8b5354c14a426ea1826d1b26e514bd1062cca109916356c8a817a4bb1e24c50515166314a7ad252463ccf07933a1d4a089925a5b5590378d231e2d255d3513553c990af6a44acb194f282a48534995144d495af218e18e50cad16a284498c30598932aa568a1275592c4132619351590b32b4b10b145410a1f4992922de3497a15e6a98210630c5340e624c972ac99036a9a4b42fa9e92d31e4b8a1845543604ababe157454a8a5e6a85051525a56c12e498c3534b106d1155f42f8a196309322c5588f0e630c9708aa8257d8f2f41e424cd515a6082fa5e9265648d8c11320a7b3e428690ea1c48d82f42126453458ab2c09665ca421722c61371892baa491b11b55c5684c872ac8aba6a0c64d4a12cc8a8af2c4608ac8298608c6081304568de15e3988326cc184a49b4cc304578f621c1620ad2a43da6a11b0e45088515e4b49909912d591495dc0832655917411a1945a85245d2b55908d4d5292cccf033d4928215a608810ad05493a4f43a8b92cc368c1242545590acafa5ac37a5a429292d20992cc3548d1774d4234c110219e5246f0b90b92cc791a433c5b1290b12151530cd1))
(k 10 23 0x2aa3045886329e5349e853c584cb18294a92172304b305c9aaa181ccb1053926126a092909754c24ca509b18cc114d22c554458b54bc29c589661a26782b4b11792f43784998225e40860b1e25e5293214e4bc4bcb91425585e859ab21569497525e1262cd410930499564c97314aa68d997d50c5145694f304294a099e658568cb05144c926bc94f14f29a6597229eaa86596a142172a785c9322d48b05849719e32d7922a9e88a9a26aa421631a2948b34d460c568d10354a51622b420d293446594d2869d98102cd2953ca1a922c25249486192f345411495b4030d49504cb1021c45895219627a618b305498655c1bc408a52762c42d8af2543669e90614cc1a8254c998948e2608a118a8e8ac929316252a78b5aaa4bc46d4511b5b45a42f4730a95ec5588f2ae5151d0854cc32c5b4c117a8a821cb29155ac4c955252618ab19ea4854c548ab98653c46885554b7896a2a9d8554ab050d3b554c31432926782c56b1568ea9a292292b794d514668a7861a92334b0ada4a811d2a4b3584668b50a19331552cd6118e5888d11b5b433cb6a921a122c6588a897ae6a48aa9664ccbd0b091620c999aa2a619629259a3667c584668cf4cc33c5e95355418e8e8bd22a40956508948cf32656c292999a50a4a52b79811735eca99515342c2a6a7614d61cd196b2f29684a54f0d4a5aacaaa2aa97853d493022aeb0a2a30e08b264b7ac22dea49335145ec96822d1b15356c6793225a33c8914d52415b2652d2925085251b29aac8b297919e6084c8b58ab5252f1354556d2b44cc1365097a0af136678ea0a92f48108b21c2d48311a08d12e5e883264136568a706f1121062ce6592e10625d152a425c538ad19e4c9861525a44c94918f2924d86089e23c63826d6718e399532c420c2c55302257b1166188f2a418c6194926423d332acc51150be9366789a8ad2c419e9688daaa598cd0d197b26654cb153c0af33c62a5a5049a9330b34bc668679494556d0349521062ae2f2b8ab2106a1a5a2aa5688da9e15a2cc638c11152956d09d94f1823196d15a14a254c709494a5a42b4a9136458de2ca4b44eca5135304a7854a524698668a220de15a53c34618532d4d5844c98f27a54cb8a3a94830d6b5242cd59061861a2a948bd286a086589498e4aca1953166344c12e537))))
(br 136
(br 141
(br 140
(k 8 20 0x4bca9ad225cab0c11222643f8892cc5cd7714126c15a15a598c51cc4285392e2ea5a84b4610bd214b494a08b2cc21c418a70e629e2b96912e3141848968c2ca4b8528c2288448b30dc314852641565692d4c4292948948cb08b2b46109108e4482655329c4b48319626cac8712ae53ca0aee4dc1fc389665284484bc9492d2a64494329eaa859acab483885dda32644192e16d2344ccad25a9884c52d15a6295215329e514988ad29294894b1a262bc85a499314d107d0b697931a3e90e0fa4c8ad0971529489a9450892a4bd304c30a49860a6bd8ab16618a1862daaea8a2fea08ac93528aa4aae0512f6bfa6615d4ccac9552ee4b498ae618655c558398c65eca494116b4cc22ca3054aca59a6e15d4c44dd4550ccf)
(br 143
(k 8 17 0x6302ba86354628ae952294a30a95b426c6a9062f61ec991492864ccbd11632c5b45542a6a6ada17950d212b4a09293265756d386554949b31755ac2a4a1b4a18f4ed97524305891291694ecbb97528a6886085694d2a5310972621521529886592e1f42fe389a25b5771312eedf85489903c1cd4902a54963c23468aee31e5f87e15a26e27698949534525691315dc2b47d1a22b82b4a914e20c3283b0a95846a87d21d3509707d0870871f4df97f25c5e8ad54c25c18d53282106138a6a6ec789a89e16a1524b91629a1124b8b51b42de9d98d1632ee60d4d4c4c530c1061ec2f4631164d822cad1552a4262549120634ec9513b26a534b58cab4a12e60a922760a54a53508b18c574a934413568c6365c344305496242f44c44495a294122a98a93056d30c6f)
(k 10 30 0xab0266bd96d26ab59562b4bd0e620c20d7331e0c54ed8311632c0c625cb398a2b4689460a115a4ccab3545983156b26a50468a5e17aa18a688b1351360da6290a12a6085249518418c22462aaa0c12dab592f2caa48c18be5485ed4d25e1461965489916b59cc509922c2245a43143b5ac3992f524136a49824b853453549112428991432ceb485e8c214d22ca92b42a444959294155342b68a4a6a634c11324b42a4524224a90e69a839a8a2d612e5656f25e1cd2d5a4d10a92ccc303c9120ab22ca118f28a689550448990d12aaa4986132c18c194258ca6a6a2b42e6b68cc8d9a92458a4876292d1845a4215658c4f0b785097e3448b0c1b1e39860c65ac2319634d4c51832de276d1a862ae16a97899ab666ca196627632c358870b68a9342214c696536669cc79864d8489560d516a2642a4cb136294c314210c559163340a925c5598a29ad0899604156618a65cc334bc8a92cc16650d350aaa763354962c4ecb79832b65cc50a3a0cd5ac5995b3169982f46319ab1af6678638508a90b691a2d4632ac3d8558aa9974ed352860ee29c4d44d4b5152184ab0b515a344518a726ca18538b19360aea18f614e599621634dcb98438ab4ec999431bc4bc12a4d96718e588b35dc0cba9a68d7b53c0a245af22d4608a714f2a44cc8916237816b2e06c29e4b87e2862782885715265c1fb460de25d630890ca162388388b69125484891610a2a45388b3446309a96d15d5ed8729e26cc714d2ba4d45556d15d5a5774ec2a4458c518e5582f6a6a9e58cbf9a36cc18e9d96726653d290b6ac60525974ed6368cd79b72fe53c9b96f0b68c394f2de5c54914f5dcc688916f096ade58c635a450cc72b29daf62cdd702c54f1521361522c54f18c45af658c2a45308371c53dbb2fe162638bd96629ad982a54f3665249a896a6e5b5a321c2c655c4dc534b49595e4ae8a91c912eb78bcb0e5dc535af26612e2da2acaa8c635aabb2e152152448ab1962fc5684ebd8488971524584b5432de278acb6e2f663a765fcb3b4e02f6a496d18a5489ab12cb9692b20a0b2ea49892d271ce9959376b789b94d2b25dcb795d346bc8cb4ecbf96763c304534c533228ac48aea6a2b2162a68234a686d224224d1058af22d47918c534c550c286588b394e09e3f8a18e6162224710448b132e4691d18c22450c973156916f2765352909da3a3525854d08323426e449296144744748908e9122e8e208b474bf08d3441125851d286554b698a252314ad0631165fcb3a6654b0626a0a91822448d5b4b08c50ba63465c5a5351292a4ad09bac2224aca3a979862b626e5a4ad9495ec56d890c312d68cb9a761832ca574b49593465dcb9af64bc15697a9258c5bc60d6d2ee2b8b882cc635ed5b0b6a821414bd4965c2246692d624474b78bdb064a4b9a765485eca69455dcbf9374cc57453549346a184d8524a905d14922c528269622d4890892fc688ad30c68c5348b28c5249b9632cca1a6a11230a30c30d550c318c58c61b462ee5ed8717b2b6998bd8c2a5a5a8a68ad14d2d5352a44d4bdaf21972b46693b52430c569a26299e98953)))
(br 101
(k 10 21 0x22a578de2d45684c9190b194e4fc4b89e5144dc31ada26e598b196d24cbd02245497aaa95d2c25281dcaf16a2b53112f0568e622a5ac1165e93127e399520a95ac9890253414a4b93215d3705ead62642ba8a0aa912b89aa2b21522f2628991692b259c5ed6f1949f8a6a6206f564814dc18ac08d39322d2b795d5142f42a4633544dc18c1062253709c2f9525145760c4dc4089b8ae26e24ab591f2424c5a7115102978bdade609861522249f91918d4955f0ae9021329286528231ab58ae94525a2cd190810ad18615a58c2bd2f1944b881262bd84f1151bf60d3f04b95a398a291526a594b78892d626ca0ace0f215a329669b89282c9372a42be54a620d1a4a5649792131a31a9b95a348568f20ad4c489354cf08309e08911a548bc95a2842f2448c31525a9aa04da9e3549118a29e5495626a18654a521262acc71820a6b0a584b99552a22c29a9862f413622a2a46730c3f8a10ab0b50468a79124189b2a40fe19ca9244c318c578cd03c8c530ca492e14a4caf612e1bc568518ae18c1bd430678991848a8a316a13614a1448913523a3294925218a4084558b262568988ad354a930c0a91bcad0a48de25cc51425e83184c9863d9160de26c5449a963286678ad1562785592f31d370554544b689bac225c9f952354950b68549aa449294c41024a4571aa5681944fc812a4c5057097314a493216d514c130c0810ca458c72b427e948c716a25d492f418c6a82f49f98e3045292620c519428fa7609113f314c3286284af8488c52322bc5e99e06b2d45e93b1421bc0ca50c9d932312464810e61124a4bd33c1328c85799e5b46394a16a1366795623a98aba0afaba988b599e1e450c9123e4dcd504688c925262948295a70ae4c82c69f94129250d610de9792526a4b44fc92b2a294c49314a48faee1434c4d50b594f4dcbba9a618528989aa4a4a4a76276af88f098b064fc9795f2765343b8b32ac2ac6a93708b27e2946098614a8f93b2f45ec9a8b6b46204a189b894b469883885cd7729262caca524dd1909ba5a2624dc228714745688115126e948a21314a4524ab286c48475611252b42b5311315cc50c9f9126a89fa766795227e0b32ac8c97a1562f4a50bd5dc3553b33533)
(br 97
(k 10 28 0x5a98e2a428cb591d153292b68949524a8bab1218e9a831cb59b513228aa4aa265c1a44c8ca2929a96d16d354ad06392929caa94128a65c4d549344514c50c70ae2d68e94d0a95b42c4ab04d8ab969544a99491295f55505a9368e868d552f6d286094912d23e524a95b49517b151524b6ac2152346b5a6a10a09b1e44d5491121fd7b08522a3040ec2446b4d44d98e26454ca909114909b5b42f4a49528a8b694a264429165689a89a8c625ebd88a86a845ad233c4c9521595b4a50a30a61ecab92926d2d0a90571bc15237899194ad17b1b45ec1945488111631d69234d10328e216922ccf0ce1b4a497915a2641462c456ad215ca48cf0812548912f18423a4a90a0518c62ac890a32aa23549034946116568329a254a2a62a6e0b533c22c8a82fc7b5342fc68a7eb58638a6916bd82d45712e454379362ca1690894bc8b0b364c8a89aa9a1495eccf5b45656b04c8f608b6dc972de13f6058b51427eb5ac62b24b48a93602615219c25a548b526c2a4ad0a954c2423caf2564485490ec26c3448a8f21065495907b2241ec9902b9366294918c60c0892c4975ecac8b607b0b63798e068a5a4d4bca2a264a68970d121425e8a83458d0ad54412aa8a2a33d2d132534664c52c2524a90611494544b8b54848b4ed3707b03b05b31c1528a8b886d146b486892e2e2a691635425dbf04198e65cdf8f69d81e4574fc5984eda737e1a2574d1b6e5fcab99f0e6276d599b09d916a793f28aa98b681d8a989318ed38970f634e458a9b7e9d80f609a7602e458dec1831c3f8a34ec2941a231d3b4542949922c9fb160b54ec9b86f28a72cdb9bf34e22c599368f806f31c9baf63d8730ae53ca29a733607b2822942b932304c289695d163514bd5ac5ad830c730a4dca29161662d6116ac9932f64bd3733d1950c0c1a5e3189799e69d7b03f91a4b4288ad22c5754d28a1362c4548acac20428a95ecab055b2ed191f286318b09161621062545684298a548548b21523492f10a28ca914a332568590409525b4790792448b169306306bd8812c25358f0339520a928c4287b22c5705a8ad14f5a57b5e45a4a18b499e53cbc9122daac8b694d2b25d54909504d95a488a518a5644482148b2a4ab0abada0a92da5a55716929262a3a038952bdac25642345ed8d5541a92a55753466ca6a862865a42d28e94d55c68a6a2863ae548588a92145185494d2aa15234b4a5b4aca5a31a6e2c250c4f05395a9f8a79370c9856b2e5748d37668c8f9775b45886884686d2245689b1b553d430969622d471149037a864489b06b70c4ddbb4d4c7052a5a2a42a51d11d16450ca78ab152348ad096aae50c2a55d454224224a915a468538569975b55935415a525350da14eaea529d8b88a197b0c114326c5b4910ad22428c630a51c45898e28640829ab08a72da5549f8ca6285ec534ac9169b9492a45b4152aca2a6aa766ac17b69c5c4bda6e9d96f66c39945252b9815626e569972babd8569aa4a4584cc8b691a5bc5e5372521350a9292bd98f23494894abac68c61352145256f0d1574c709aa529f85582c54926a63a9a9dac6988cd80fa5292508c92260c92afe122989561565186299e08d10663aee2c64952f214a18558a688ca5a5242552508931426a47c9291d4fcbb8a4a9a27e67b4a42828c55855a324292f286dbad615a2ac8b04c93617f26ca51252acb58389021662f822c68a322d4cf18b47c10a14e5586b1a24c88ca86448bda6215113655962ae851835531132428daad63165f4b08c526a54ca292952497a7626e14a4a45b4894644dc44a922ce92808d3729225e4dcae9612a6102a1b162ee8f8389592da5245b4cf1715356b0cf35462cbd8c54943549ba62458625290428ae294b1813ca54a44a48108947c60ad64d8528b313625433d250a519e19b0bd94aa987e62ca4afe26eb590a35462c989460b3494a49974bcab033a625253b2a533)
(k 6 17 0x5f4b08a309795658c349562c4b691d1366782c4ab23a5e9774941564d4afaba4bd450cf50c2c4948679569884d52531c8f8bda6e16247d53))))
(br 106
(k 10 19 0xb48e22a25495905695248455a62494c326630d312aa52c9595d2664f44854114b494968a18c66588d2360d133c558c316f1a227a3448f9534ec498cb1565351326432c4912f13b32c294ab1a43125a53d13a09925ca315a6188d8274d14ec142495132acb14844c410625c578a12964bc958b1344694542c4498ad2a222a4b4a098632c5095212d13a619129a8a89250a925e24c1214f47d08513d47cd130c44a6a13130ca0892a5e4ac90a2a608689410a092b32c5053b08946c4b40dea091b2143b8af2566885596226646cc12a490a1a186186658a119e52957276204156898a124c9e96932c9693b30c4fda101384f1574fcc310e56d8f02aca5366afaee24a27a61a5e19e5886185ca7633d1b2a41568988da769a82853b09d8bf284a993d29e9a90d13b2e422cc348430c26614a4fd3b0c32acb92b62768d8cf2a49a9215041ec5a44c5594d4998b495201d9529da8226a0852a43b9531422a667a824851b3042826193323e05a84bd4b32cc313f27623d3309d9865197256c678c116298829a659210aa98956a8a3a01fd1322a51a761c43794b2a64bc33c4684b996498ab15724a27a554a989303c926678831531bc1225c858a1a276989568984493b09316a988434998834ec92a8217233c2768688e861165410591729888e9125584c88324424c8a8a523a3899610d2829d8630a5a6258c44956262678434b5ac2555330ab53c8f8574998d12942ac294b3a96988c10cb1566784ed0d1825356b44c8a80cf4c4ab18f2622c644ccf10665865ab2a589fa6647c2ac8725e92abe1a223a224ab46ca9089a760fe1614ed0d27a54ca584691544ca50d111a3784484b972498af91f0a791621a44c1dabe58c5dcaf9594fccb0b0ad614a868af8c621aaca762d644c4fc89abe53cac96326eb38b58afa76a984b422493434a788e9894c49b8cea4a27eaca6624a8d9526185c85ea4a4840d123e24c4ecb95aca6824d6b6850d0961bcac82353b13b435311154dc929861312c25549b8a516a56455a7608b5ac5ccb08a6a625554b2ae4bc52d4f1614dc4ed1f2a4434529594cc2c633c2a53b4352b01bd8325647ca903b98f2ae3029891f2a42b233cbb9524cac64cd2512b18690996a882562f46188b4951322a054af247cb09864f4aa92b4ec998618b7a2618692a36122122568711061263798315157c9988912530ccb04893117a4b49e8ca26446cad0fa484ab4d529)
(br 142
(k 10 25 0x8cae625e4993d1292a2156509754cc8f95b11944ccb1515344a44c8b30ab2e497859a669297a0afa4a4dcad996a0931242046493166979132f4c10bd2c429c99aa6011aa4ad68993732ca69414ec26e1966097a4c42f4b90c526a5aca993b156484b12828d897828c4a4ab495132824844949e81ed3118a589410c52144d44d49916626d2107706912e519828d8284608ab0b32d54b14654c9b858450966305332ae26d19052ac21422ac94937494b89572eaa5854a261741d452c9994224a14a998c2175610559423482e8499420a94cd13225190899251444fc5844dcb0a4aa58548308a226e50a662baaba324c830a7612616a1bc9995216a508e21835fc465250b359c8697b26e4ed4108c94d24a998a109485996a4cca924aa5a6256c4951b0a5a321f4a493d1464ec64ca08974349b89b9332648991b1352362663789349444c868a32d4c10c09792844f541484cb33c0fe13760c63d3b44c225331594fc4fca893d0a90dca532c194850ab90a26ca496204485296a5486598aa58b127a978968528b325ec496729e65c065694a929e20427a899961ed7b0659526289b04490a9aa3616622c494495330b09024f4b59310e2181204988b091f30289840a7e4b40e53357c6241947127a26492ae2659520b3ac2659360712964c486833d3329247c57d3104f23e2cd1325e5499629e26c99a4a54c5a49f92f4ed511511362a2519622264c43896b25a8da5216157c27eafa760fa4358926604a54b57c9f98f14b5ac52d7b2da314a89962644b4a31290e29d9722c405892d5fd5726e52531062aae5c93329e0c5252988629625f53b1325ad1b2a6a08ab93f0934ccb585e8f60a09525755f2e64fc4dc5981bca918a2e4bd852b1e4dd611414949f84a49918124a134cb9452524593f09bb064499e05f2e42e4b33022142525c93358422c991691669293f57d4b0584a952c296c294a64c5a44f0c61372e25458f37e9fad60810655855f30629692899ad616116625d831695ad3718f2629fa26658584992a20ac9021c54b14b544b582741695649914a4b8b51561bd4b2e4cb08513f2a216610a346262ab9595848b094b3a29d3f052ac2ae83899510268c9902cc8b5853313f4954b32c0de5a44493f32d6b2a45647b4bc5949694923e26cab84c49fa666594617a2cabfaa68c83151b11b1365cd3112f2e49e89b99625e46c4da1a2361964555715f5349aa2626e46d534844a41325c89b26a31e8692913cbd89485cb16126b581f1295345397d1834dd3f04997205a2e9352cc1414f4b911a4d44d8a993f018c9b5053715c13d58537204448429494842944086329224c9a97b0408c69b92927e988c996b11a2e45192f31c26c48454d2914b5056104da82a685349ea82296545612a45348d08d4bd0d4ec57c52d7300dd692a4cb18b10e12659cb595310ea5a3229a9d85995326a5ad1f07901e54b0c654d611962a2b59251835d51921452c67494a4a5e89d89b17a5ec47d6b11f32d414cc26c5a4b6a7618113c4695215210a106234a918ca58b32ce658c796b14f1c4bd0bd10a9082148927a28292a6a4a51b09fa1a0792248d9350a95844b84b96a988a8a4a26a484549534f42c24b844a624d5491150892344c44cc9da1a11aa492513b1fd510999262f4234cb2a42a53d4a424c16d250408a552c4b9371ec0b65c90a12610aa98d62d6234cb46513304c3)
(br 144
(k 7 18 0x86a32494a69322865e89594a56c43456519504cb14116a559530c130c314b1119286688554505590bd5251908c986654465412a69aa362863153b33d2f226032d130c130ccf4ec95867a9a4bc2aa678d130259cab91f46d29)
(br 103
(br 148
(k 10 23 0x2ac5989a85293115a54996186898b10c1344186658af2564cc1322bccb26620d130469022bc930498af4aca302ae9a8a48cd46ccd93325e598ee30c5181c4b30b31ec4b97a2bcb109912664c5185699619a998589331666b45186098632d1b12b6249b1a32565ac32cc794918655d6314d28c5ad1303754924c5e9594cc5245884e95e226498c114608d0c14ad7732c09b27aa599644c999869a8a48ad2661225184894131e292c08a5a620d44c4bc89a18b0faa58b22828d9961225ac999414fc62c99a5e1022345882e95e24c28c710912a22044695a9585685447d32c498cd2f5892a41661368da6a2a24d4a318668a4a18209f8619821524988b2662cd4b18b2b2305670a09524bc9f981316b59962c468815e2cc61a9665824d4b16c518608f6152122659560f668a269293b2a6af8282b092b2c62be8995726e1415853332c0ab57cc31414cc1c52b4bc4cc2bd2b4942a49d9621525348905e53b16327614a4bc92a56b08b1097a7661865a265488d2644cc4cc4994114654c0b6b084f25e619574ec4cd2b30457c96957344182618ab1a20b34ac64c958c31662c2b989596158cac9965485653b44d9712b0a08b393f0bba66958558aec49522820ca60932658a498b0a088b57d3b26e619362760c32ea9d93708b226b582ca9dad65052b32c588618cb5344dc9fa4a023437996528ad189534a90a9494398b1352998ab9a2a8a1a02ea923489301bd332aa4b49e8aba565284897a17aa588d0d2071294488ba06525ab0ab20e219d52c8d8bac08a08ac97a13d62c8d8cea6627465494174205250c35851304b9862ac378b51574344693d4c4cb027a26226958618a311a18640a364c4256bb92f2c2544518b318b4cc9885196a30ccb2b42ccb98c3266196af95315714b19b63cb3a4a0c34ccab861a7eb589b9575cc2665754b4bc63c5cd4b2668d9530b30b9ade6595715d46c52cb396f2d6584519334952b5640cb46cd19612cc2cd732d624ca897355ca096b2c257c46d2f15768c4f54922c9f8112979162a2244d18a897a504cb09b4fd332ce0e21264fca5849b662bab98d2a6613a5199695852c5bcb532c83037b2652c8d873386146b588311b32e4bc4996727e61849b46122674a88ceae271cd5a66929535dc59c4cc4cccb25ab594527a63c5ad1b1250bb865ad259c61975494910e227ad08334915ac63c3889aad6b88929ad544196c7ac2a583b806e598f613d52ccb4955f18f4dc2f4a4aa68993212d04caa689a36594a592b13649428c8d85191b44c4c8979772264acb352426caf3444949982346195344d4b25e55c4d82a652cc32f51b1331931335cda115e18c15a9588d28c28d1b14b30c1dc9593d0931ec4ad7744c28c999130f630c4ccaf136dd84f17320ccb30519)
(k 9 19 0x12b28692a8252449814926559494d10911655846883988328654d3713f0f21222e82349d344499662361a44996b256494871372da2d6959312ba46c4dc4dd4368c27ab291b5dc2564dcab1025744e84c8b58c5a66658cd22a266aeab20a15951b182a594a1962fe1028d93768c2aca48cb1669585b4ab166c989291b1460d65795718252d5905b4cb52cbf93730c2c2ac93713132c32d8150c594585434cd410710a510212eac85bd591dccb0f6132438a115e0ba077274a52cc1864b9822da54c932f51909593334450515092ab29891b2c52f0608409964cca482752b28630c8a9a22ac8d92d0a909d17a508ab0d109ba562ad6935e4fc2057726462c618a34cc204c116104eb0668c1dcab2cc264730b31324184e94609360d6b0ab30c2b2408c59569982045bc9d4c543182659973166896b1a168c4b98326617a618c101c942518a08c32ae658b79952ba504bf96b1a154c99ab216614168c5058332c398c312b1965e845afe4b499aee0569665082cc4e96a6587318698a368ca5e9a82644cc4cabe0a093b46cd115e2ac4988d98215e25ccb2a614a24d332a45ac504c131423698a920d12c224c4494a3042ee8d838ad62b2b289e8aca82529322d661846d5954c5b4525414cd194bd0d))
(k 5 13 0x9592f0b316317a44cb59332ae94a4a24a51855cb12869a966284458a32d62e4a6a3615252915))))))))
(br 112
(br 108
(k 8 22 0xf62e49592110e33c484ad0bd53430abe9712aa242b2860856890a7657c4fc9b856a6623d532552b23d212b22543c9652aa428bb53427416244d3b12933cad10eb08a69612ea2b4254679622a4aa93212a52d3502b4954a4ab99637d0d0679772b49896a15502eaa6849ac2428cf2aa9d98219e9a85390e868a516a10e24d4327232d1905857508f274ac95329a2142c53b10e14d2c4448b926a2a4950d292a174bd13b2650d05953b1494a54d484c30a680ccad4d4930de14b2262ae909269d88692132cc504c4949be5ea8225228690a2e12918a14a33ca18a9a9a2525e4bd48535322276ac8958f259d11)
(br 133
(br 144
(k 10 25 0x20460d4d32c389776845345295a2aa07322ea19732c6658a191132429c33c7109356c6595a5784bd114240cb25da122e4c84084e4c68af1962b48146409a32d191e431a244938852725348114a2b46d0418ca88917191254a098202092f14d54cbb06b3044c4608a72b62e89d9430b91d4bf22c534ba856a862122ec658a1945304534589a64992f0751311c43e8792522244649495a2e4a52f42e4569312a42bc0b956caf29a5a4bd30a15a5d85698211617a5c94a15a54a2217d50c2b4a505d95a889313445a4172aaa222b402e958ad85d9852da8885c85d94a6095d50c3045312919c534608af2529791645c444d13152d14d19e1a6528a2a865f4514a18aa92b2b49da224c40a54648b1112e45698212d1825948b29e4ec9c860a9a5244a8d08ad0ab1b41dc9d2ba408a1b1e1166498a5a84584448b2045483191127255c254c325a272444a594125a0fe49aa62c4c115b0a59024995e15511e24caf1532ec73060418557222408204a986f5e4a912a67865a621762a49708122260850d095341bca98be9022b2498c90c14447514125a32465911545450c10c12a2a295b262698458a184992e33c4a95e1022546d0932a46984788b102608b12e42a625c8b1654c4679562a61260ad0ca459762a4408c223c6989694d3042ec428a91222924b424d6518d07d20424cad54cc10af0a9214658c91225589684095e2648b19e2fcb18cb1265588f2ca3244a8a9184182a29a626822d7d26234c34da12e41262ed8d1722545483292d102608329a618234cb691e11eb28ea0c1254549625280ad464af0ad3241b4792041b48888899e0af0e62e54325c2e49922c2e45688c94125aa2982182182a692a62865caf0af256bb8a2a9a2e21b5312de29a23255945056952989761192bc8887921210e15ebb98f25cc98534bb2946488bab62a5530930af4ac4d85697603c9025d911192328498a98c630ca71626081b4ad1432fc95883151534b90b916254c849a65e89583b8c9116a18a18c629a888a1aae09750c3d8e634630c8bb2612b6aca1ac620c33c55c8125a4245e8a52922866088f1435345257714319e8b86795b4e4a5aa612d5242ee958972b65455362c30c0ca12a5699e18aa68bd14d26c52a8629a8c815a3199e54c61852a722da5f54d4ac1592145eade4c4614c5a9297956296302568ac95104a90a4e4ad55ca68a90fa15a535112920c522c22d514b4b90a88c14b4ad8c3aba5345342f242902116268409531163b92d68425a3a951342e28081174af18634c96b42c0825619eacaf256ca692d55d7d12d294314c912d29a0c92b4c52a28884b4c48ea294889792fa684a8a921822fa3a951192444324952f5452d5250c918a13a498b2a6213952c64c11e5d9455349315b1b355553093272ab8a693130c25a988a90988ba578b5157262514629851122bcc91020af12636822caf55c438a2a12ad8176a99265154d50c5e4aa9770b94c4d32b453c614a28812244a8274949262d240840ab635a05d24cbb252a498a10253c18cc51361924a96a12a55cbd09c93b13b272a1894a5a2f56d2b45f4b28bd05da862ea2d4969855f4b293a17ada85694f286d3865543664a6a626085d8bd29a28a5f4951554a4bc96d05dace29ebd9171025c8a68beaaa2866784298256812a1dccaafaa194f4c453440897081304c532c50c50d6d13928a4b44b4bb0cf2d4c5069a7630aa19a20c605a92a9d94311234c8f0c131433cd1176a48b88ada12aaa228e8dd)
(br 104
(k 8 19 0xbf5bc564ab0bd354b097d0ab4ed3105d912848989331aa4dc11a98a5e2629c8af07b0d54acb515a131524bd4444ec98a5216a2668499e19e19e5da3217e528ac8379aa1aaac99e19e528af1a615a3557746419e8c8d315e1a6bb8f6232c283544ea622b267ad228256426c4b1311bc8916b2b2ad86aa5216a6144bc2fcd326ead9431762ca564428548df3556915927650d310ad97e4bcab8892f60d31765faa617a9baea05a916176549aa2945699e1be50d674441121aa6786795a9b8bf24e27297867a661bea488885d92f2ceb5a8684a5a0a54442126a976628a184c95e37c698c312d1a62d4579492b65dcb117317a132578c793630c8b95352c22450c2e46991698845a6630c1ec9caa616a56d4913b266bb9172fc2c44a82fd112d4354548de16a6487b15e0b14b4a49532724c99e0f6152274509aa2643545a88b212568df59d1d)
(br 139
(k 8 15 0x2d53908b4bc65a5a16a408ad12f1aa5e89caba2fc5093b3545e89114b274ac8d315e32d450cf25a6281025f98a354979820bb284658a195e4b42bc6784291610a4b4bb1aac28498cf5dc28a52c9c90232c968b10f26084285892f3049697a18269a4a24a2d42c4b54e45845c97e1622fca8a4a98834c4e92d4c5851315dcb482553115259ccb0a70bf1761bd3135419613a57a622f82b4af12a16a3545dafa324cf06594b2ec2a4ad22422c498a79672622b4628659652e252462a4a3549504d98309529ca487b52c6984a89e408a183d926254584d313226c2044c89b31423ca91aa5f84d88ca965e823c4992a0de2785909518c368a19252f4b13051d)
(br 94
(k 10 25 0x12504da4a848b11ba0c5142535854b44cd2912518f52c25449442962498b98c12041824b5930c130c3b94f14d25ab9ace2ce64a3a06ea9e5cd6723a16a98a2224a24a588c146428a294a68815a4988c91692e6888b49ba4a418c279334944444c46152550c698dd29a4cd9d08492d29a0b82ead28ca5e22215e08b2d48f1a62a498899a222952504490a25c5c8b515229423d6d37cbf06aa32504508c51ba42412e5051949430a84a6e4cc2d28e8554892229691908149426c7b0df53c10c37c731092ec4597323253cb192e2d24645a456a229985d89b041ad62129b93325c4585d8aa9be49856afaa582b42d51113a2a44a4df59ca51252226e90e084a8652c424ad29a6a45289b0c10a725c5aa22928c51123546e86f8b515e34cad84094b3042bc6089615e34c6f9261be28a889250ad305750c11a664a3a4a83a82926fa52448aa94314937d2d0a791d4a5331450af4b5191113144448c9aa08b56c56c52caf24c69837c934cc4b54d18a9297e0bb2929695b15e2a45a9691334244a42151914d354569823745341828e89b926a893314923296a4a58aa62d69793324e2044652512d2ad6f12d5f44b55326e1794654528256ca886f94b16d119494bf19616d4945d95528a2a44e8894bc5352d12f1e458a5223225e494ab3065d4a289491952c9b89d1624b5311252540ab2bd253142a4949aa0a919658852d311e4355690b556c2249505d8df52c4a845a6264432c569912c409d4c456a52494bcaea4985784794524c54849a522acbf0872f62aaa98a69192a25dcadace116988578df2ce644930df14359d8f1252d64c452d8f60c34cbf2041be5f9928e816269a4a12625e5784999635429cdf13a3d88c92d18a4484bc6f8d522432d195a44dc9692718a4643424989510e9292f19d05d49424c3108360c54d6914924a2585f8892048cad62926842bd25534494629195f4970ad325090b9a5229c448a484f2625cc44a8a1e4b4894897897a669294f21c50c51525252478568a284c5452e6949692b650d2f112474a694f276c1953054a4a4c4d50a512d28a3552f21225aad94d6444b45252911d5149284cd25184224811091be23c930892ac494d52fc55430a92a92ba85a43c9be3249492516a15e8492a88834c538792ea255092962c4dd5740ba988ab222176314bb94d136354870a54b42945b4bba5e9283d869a5e8c837d110df4c4949191362bc4448c8ea49424a579261126a8c52fc2f2a896912f534a483552f2a260d3128216a9494525415e4a8931aa4b4314314bf1aa5b48cad284830457525464b104dace12a608b13752b)
(k 9 21 0x2548b16a1f44c48d1990a5aa234cb396a8e859c8712a2fca50c289b2c292a5e1be1729785a8a52fc92a5a12a5882d48f0cf2ad0913314511d2254b32228ab392d08729458830d4b1be50c52d372824c4849332524bc952744b4dd0a513325a355111434641574b5115644cc6a95960c464464a6945292ac85f92a3685b52d25210ea28608538b50f69695d0b518256a322556708b262a19aa2d4608b5a8a534a082ecd528a9c869a5246461a5e23251421d2d31434c2326a8b52b211e0da6a89d0cf222b6a5a13a2945f12a458978c9524628ee2221aa8c9370b928a44434d2912a46461a5e29a514bf0a6916ac90205f8438b52b2a685f0409823d82fcb533d190a6a329789522c0bf085255513042fc9789517d2ba33d5902bd2926e67aee5a8b38cf4b416aa197726e6a89698a88816aaca324b4bb8cf11921d432c629a3c89326634d6715325a8885798225e3593912a2fca54945881569697e3543c856b2218a448a70ad5649785a4d52543546790209e16a4445792a3146a8cf0f20c15249c9332865f8469621dd254245844cc568b51864a4bf1615645645f846a5212a5693155418d45088a8634d2f05684296a2ba2e4a50f217e60a2219e4a8a88ae99e97a4a05795a0ad21c3299e1442fa4a27444867a5a0c32b4d54245895210a2d488893045a22608b13752b)))))
(br 148
(br 144
(k 10 22 0x14d594aa91b25e5cca485b92f29a58cb985b8a346caf051b42659090d0ada524c114d0cf2bcb50ad03446d2ed910ca2d5111111852da57857a561112bd49196648888b519232c519861a25442c6a9aaa4fcae893a721770b52f51116d4fd4f0c55d416e578618b1aa62e6aa8b131452ca78bb155314bd5342b417aa692633c5193b44c1766299617a8da6a05ba5e46c34d111552d4369850b55246085e844a92529720ea176304b91f45143288d9a6112528b105b8bb56caf054c7d2aa8891b0f62742c40e25889d4bd7505496e6796a674d10528b52ea2a6a2ab630a8d8978cea8abba3668c8482d4654dc9a88d85da5e5293f5b451424c45cbb16a888c32762dd4f0529762d5131732a626e978a78b1a6e25c97aee25e678adaeaaa81bc4bd1129e24d5514a0e28d8549726089f91b2ea1a69799613617645a9a568518278bb2dc4fc9313f33c6593b04f0a4aa62a6978c32ed1702b9762da20c2d46312612eb18a322c618734445bc4bcbb1462444e9351622dc5289aa3617625caf3442dc0e64889d12f1e4a48a4a9a32cbb2f4c54b4254678b52ca146628504c529654ca284dd6d2e45a9820f633cd118315505daaa3254f272a98afb0a1b70bb54caf89753c65a923469385cd5b226a5a9a30a15a2da609790af2d53908b2243154962416e1a34ed6d1653455b26e25aaaaea12e224419531461022d47b0ad0ad17aaa844a9214e5a8c530443813a4a9450af3143153b077176314b514d06189660a9240b4213b28c28c3d8bb0c164d5b26e2762986319e29a1934dccf2923262ed5b0bd305531860b11ec609a65b813a56ab616a2fd4919e22417a5249d1126885198a64a5e25e22e16aa49021492048712f2ac618cf0c119e30d7d089062979224b6aee52461856c8945c31461c57aa65dc5c9820b5524bba5e0c131454d495345242551333cb704d92a2a45a8ad191292689928da3a24e0c353c569272ec27454cb74ac2dc54c5b976a58a494b176518cb0cf2a630d3f09717616e9585e9655046589f99e16f53cb193f524c103983d8a322411251b06306588c198a15aa985194e15a6795e0ee1491dc20caf0a52b65ccbd19e5b85e91e25a2f433c732b4659760bd2ecc315b1415a42a49384e99616e968938ce16e3885491e28c2dcad2944ec448da17a294478cb1092b42b46d2545346044a95556c49c574892947b18110e2ec61a7e69851883127294448b104489d1dc348af0d49065e96e0ee6284b4b734c18a448b49a63785b94914a6785b98629230c679531a6649829785b89685b8d22f4194cb4bc23c4e8cb0cb3144bcb72bc29a554b49a654ca8857a7e4b49b8932b454c2553b15b29a9389798f314498a692e60826eaa85b98a5252f0cf32c3a8bba7e5daea868dd)
(br 134
(br 111
(k 7 14 0x9697e52c3c87754c1652a44e94d15a498a52625b85babe10e2ac958a5843926a9899ace24a2acbf2f40ca534a534c568a694b54c988970ad4cc5f97a28c2f42f4891364aca74bc57ca59530ab24a2dcbf09d11656ca997525a26d2f52428ccb)
(br 96
(br 151
(k 9 22 0xcb59460ca352c9596714b56c5855314b106324af1534dc12e578bb5342764dada1dc08634c588c35945d97a0bd276a596b2ce56c3b8a595ea0852c4b5244940f54d14d1545347732a634628a6ada584306a6ae617a634d2aca2be58428d5b27652c8c9962b6368929412323245ea92b7862862a9a30a528d52ca2ca9da4e1a627612c1dccb05d2f430c63d4b1764c5275aca68a58692a6554095224652621e4a589b2f43b8b9a920ee8c8a58a32bcb7007d3b554a6820cb72bda11534fc1652558b028c5b93a4a832912235a503b8ad2546d01f2f4578cf325750b0a262fc698c301dd1314e54c524d329444d4118614a9f8962760c2b1ab0a8254dd10a50c609a698c309d06794aa98b0a82292b695b36a614b29752aa1888a4dc1a615ea9825a2611625c358cf2b62b5b71534fca506988b226528c3114170c31a614a2e6ad93f1aa9d8459531aa59461ade27654d752ce2a69b85ad750d31bc528c6aa63125d96f55444d4119454c3b8a33152d01bc308679764e84e86f296dd81bcb3a5a19eaab1a18ca529a5e45348106d6644ec64c3b95b5949694908b274a696e167634369920ada763243085ccb752ca489722c17a5baa659c9faea9981863297a1442f41ed8f234594254c90c9494629961a66e8648b7b1e614b08d518aa08ad93f0b754d2d4244fc26e96aaa604408c91ba09d0b62bcad89115a9685788b2ec2bc4e98f14144c7714b6ac4b4a729463c5512d0de1064098a30220c950a9b1e2b6968c3192b28528c5061a7e96ae629a0bb56c959a629c34c631755cc6a82f2c291920c448631aaa984192a153594ba8c94cc6197a0bd081266328c3342aa8c91ba2321943505e8c32b4b992a102594254c933c1615349d1552ec9b88ba962969f94a26633cc532d69)
(k 10 21 0x15552c28c5d0f21065893f08a0c32c4538cf12628c31aea2e64fc25cad33e45c57d6726e27693857cad52c9508112a6284ed552a2504af94918a1dd1314b276528258a096e16b1ec5488d14e1464b8c78b720c25ccf09122c254c34ec59c6f12d29430c25c52d6b1c45cc4b9130e22ea468834ec1dcba8a70dac98518b1152c4836afe0b2aa64fc319129b8c794f0971c52d1751752248c8970892a4958b64982e85889524c5d8a90a745c5acc30a59525b97a6a8348a50b58b64987709dad69697e06f5d460c589415545442ec549260a32dc53897342ba92d3541955249da4e1264b8c1976204c51812942c45285047d32a59422975524449832aa0f6328ad17f354bf13f19e17e8b95324e4ac32d3359c14a0b6549814eca88b38a513b3553329249d1306f1510a88b6458c30c54fc3025b9a154c324226354692dd751130dd1a43f13f32d3b08345c294469172bc45cb28c3152634a8a920e222c06d05e16c6b15a1e85b9766286292e1762a8539520a9355550c192b2826293a1531b49d88b2944ec6290920464926a5ac2116a986714632c298a98aa1b4b59260d513a5d45a4a51131462a9264b82b0de0ca2965e84b92a524c30618a71125e8d518a32c4f04a8d50f424cc357c0d54ac4acaf0ca1e81592b2f4278772925b84cc9b92e2264a8bf33c045aa6a5877226298b106d17a5d4898770fc54c8f0bf18c5185289b0d65945aca31621265796e1bc2045e9862266784657552433ccb2ec162af8bd15e63c52d6b196524b3a4ea684d836aea59c8999912a2a61523497e1754fc77054d7512e2ce5d44b9534fc2a80da3483696ec095352c9359425c2d654da53422dc6ea922629b8a59530a48da2a49363d510ad117302a582a8ad4fc255750ee4cccb0c90a892aa49751aa2b452c4fd1726665857d8f4ad8d0a99262dc518971510a52dc544c0a2e2a62dc628bf2e41628b8dea582b44b9266045b8b114a3d8ba98133caf0cb0cb4fca9854d4b63c1869f95308d2eaa58cb595090a596244c1262b45246f2c46491316eba92b0771e4068898ad1a52540f24a94929c3d2f525))
(k 10 22 0x2b42b4cf1654bc52c12644895106b595b0a098697823cb1344344770cf25e15633c9732c4b4b715b0cb15630d6b3264cc53889b122dc29c99afe5e9aa1461b4658ad0b117a4b8b706d11a67a4a24a6e827553093254518b993b16128c2a45899e2be2a53332c1122b2ae8cf0f49392d1525b89681565486f32c2a65496e9988f0c916254c6288f266398a98a920c64c6757328c54c0da0da528771022540f4b728c2dc99aa6ae89f9532a42046488f1cc33c519064e86283d8ea24e1d4b70ad28c4cc3146b255094bc2a4848518c51965585386f4bc27ea8a2e0da294b708d0a508d25e5695267a4a5785b81dc16ca34bd4912612e534ad0650ad5cc33caf5442b5251aa00ee52aba8b86e96e2ba2c44599e4e86332c4cc9f96526a27e6a85b8b08a327e44c4fd730a5554569960dd584cea921aa5a5654bc5949a89f9aa498a484993a2dc9a8d50cb1e4c3ad60be5942dc6e99652457aa219e5945786a85791a11a659a533a5555d10e196a48dd494a90224793545689d08f09f9526a8710dd14a5b975091535690a532c5d5252f44fc9996b2b231e0a55045796e5ac2662f4b754c659730b082e99e625a532a0baaa867aea3754907318615a99a7e2b230c378378c325c5b8dd23d2f0a496e0ee5ac8726a24c8b8c31ba51867811c872a21c55322e043a7eb39270ad1629b8a78c5a7eac85c97eb5861845a265cc2f53316d19ea99592aa1129ba5e0934cc9392f2d619e2ba56c53ad65645ca7e0da1123449f9229baea6aa5a1562a62d6628acaca978930c517a5b862899a5ab0856a7e13a5185944d52d1dc6192f0b62b25ac25c899332ac44c9308930c1e4b72f424c618a725e9f9aa0710b66a84991e2dc4e94d1445d454c54cac97326a5e8b59266a87118a274518548b1102274c315e2f8588ad15208f5d4bd49425ccb0930a90f26582b52d12e152499aa3443546596215a57825e569aa4699e375092ec0f657857856952374b70951192748f071524037a825496e152479755a417e528a72b2162a9b1220ca92941c4bd0ae93a3d8dd2dc5049988927e2a4ad0ad59414a568588ad2dc6d0b49124fd754b4274348ae9692b62b4ce85ba822d2aca5a2aa2a5490a516727e9695e13a29c5792a5185bc4988725456a9a0618bb15b4fc56d3b28229d2d15552406323c3d82952d2dc5b0a90ad14e968d2ae84d8a515a5245497a9782745245a42959d16d2d0d225453a5e1dc49946b58127294a4852952ae9752ca0a5344618bb15b15222416cad2dc28c3f0a911e2dcaf1ba96a5e4d5610bd09d1940f4938ad255510ad13327e294524dd13f2bca903d2f44fd7549415e5b9730398bb2b5352ca28c2f426e4a9129783da4a3750904992212a2b45289317a5889697612a0f61dcb096756c0f6ae8bb4fc22c5e94a0e26e85b9270a54bd4d27449405e498ae91a29c3a85b93ab085b86f14c13a6e8ee0ee2a2b0a6225e634ad2a43750932cd3)))
(br 132
(k 9 20 0x2d5251254443045689d2da628a111225e9f82ac44855a6a2dcaf09d354a68d30972562229f96a474950951554441ccb537412f3742b6354ad112614a78ab4b4619354fc89852d7755411b5b4ad27ea98b28a79aab085898537a5696516e2344fcd533c4fc5f05f8b528424d111623684988895aad827e6797d11ac09650b595a8895b5742da9faa6196608499ba2a657a4a1822b4578498c144430c4d88d06a90e4988913a67827e32a61b0215a8889faca1d42888d4949a89513a224a10a29426ea56548898dd05d0adaea5683aa26978569421e45f8951620d318644c99a5e2669f81ec3046329c1ed6516530d530d34d40ca2845696f2c4ae86115237cab0dd2dc156a988326626c9a93f09730c60861a562dc6e97692844c5f92e1850af1ed5327e14244c5f8be0f6618b74940dc6f8da1f42dcc10b715e4a8dd1251ba1534947b1824acd324c4e8568a904f304890224ab05b9124e92514e6a825c49097244ad09732c368dd314bd0348bd2566a8a90bd4443542ed111a65b851569266544a5a5e0a32ad1d167097a5a578d326a2dc7b15906aaa65891314660c28d770bd0444871854e55b4b4a29130de97828cd54d464cb58a2a5e4d56925c3542aa25ebb9764b9132561ecc30b117e25a4cd2f2be2669a84acbb30d3f09993f26a594a29554b44b426cad44425e56a3a23a8d8979110af2b4c500eea99761768989baaa968a987715356c3892e27e444aa84d1332aa3491d2d4d533cd1)
(br 136
(k 9 20 0x24a8b8459ba0b545d5309696a9f8c3092a566a8969550c1494164bb97628a4483794e63424a558a13546e97a0ca45c989550b52848c93f1ba40856caaa5a1372949888915b30a57d4545c54d491aa0d52b42c29696a9f82d5254ac2d4dd0538539525a85a97a22e2f47b0ad25d670a917a6f90e17a2ce548a998a0ad17755498830cad2569299e26a5e84dab2314b509b85695227ec08974945452b29a60820cb396a234dd05ea8a6a92a17218a19e2d654c972ba4385d09519e3546b18317a5d96a34c5784c421ccf14aac935306224a9344116aa89529a2a2535250604c1254dd0bb84a96a9585588916e15a349521123d8549869a895a7e2aa4fc95b220a930c30c6992622c18a95956b385492b5241f5750c1a9e2d29a89ba4a4fc07d1dcbb15a4fcd51250aea4a3e8d5272554a284e53f234b69375d45acb18a7ab64dd2d05495a1514dd255651703146aa7e968af12a4d42c2ad83146ab324ad3f2d43d8a50a9224d128c1769293b25a22c30c891aa29a628930b5091314608608cf49422c6f8b53552b0529021822d4ad25a35424c8b15225430ccf0d52244e4514c10bb4b44a98a8b86786798a354699a20569260934d4969a6488a91aa1a624cdf18a2d4bd2fc1552a48baaa2ee9d93322c2c86d35440895060aaa2ecae9332f417e528a95249f88b93f03556b4c44d97659c5dc98a92a284882ecbd514c50aa9aa688a293333c1372b45c8c50c52244ed190c54fcbd19e0adaa6554bb0bb4fcb38af1450b554cc51520da448449a66889b8891452ce5dc176699375acb995d294b093f1734643029f8832e6ad8cf45d2d05e9821312f4958c22444b854d452a416a2f8a52622bd5d09b94a14a6052b0a51833044b95a12b5dc514a5262232608609365e83881c48c8da1465282a53f4ad5d09b2f4568972d4bb02f53f2ec2b4c112e6286194922e20ccf4944ac4e4c13752f)
(k 10 22 0x4bcc1897aa62dc4bd3b1490a54bcb48b71334c42844cd314aca908915a49895834d2b4bccb94f15a106538538f25642b430aa9a9649854d252d64c4295492fc4ac5f81f88112ea98ad2762e44c414a69a92292a99834bc15d1ec979410ca988f24497a0890ba0ea5c96729e0aa439131624e96124a17233cb50cf2842845a84da4a1265f8c504b8a949431e92a9a0654b4a897317e5c86a83daaa1f5690a92b40f29292f0ad2c4c118aa98a88a129232c568af1be2aa54835555304890b54c44b4a48d50d555425a0b9a5e4e9aa46c659762b4c524a0d52e42b55524a5482854d14f2dc648538f65a85482ed131624bc61b6e1760ea458af2746482c88b16226c5f8c92d416ab982ecb744c24c5db06c784489798f16a1dc4f03b97634c56a2611258b4698aba5e846cb5034cbd46c1c4ba96e17a6593a28c568d518b23616e2aa13aa48b114e1ed2f16b30c4bcb5ace2aa30c3912612e6a97a1b4c12724a85a825cbb0d50c928c1ec9727413a589a60b705096eae9492fa25e1a68d8a32923549d0b159c7b051ace52447896a363545b9565a86a952ad89d84ec9514246c5d89b15a5b85695e2262bc4585b8952724b5532ce236568971ec16e5d9aa6780c907b63d2f2746a85ccb2aea1929d85595a2766a89991b33cb5575313442a41bcaf1aa5142d66aa5a15b15e9796e13a0e628caf28a4b4cb1490e22e46598318615b0e62b8a91062dcaf46c1062c4468bd24a08128c588bf2fa2dca985e94e5aab630c498f634c5acae817651b0652428d5d0bf53d1b059461976a88a89a61e4146c79492d4b9a5e2d6575370a88a8ad69784e973126ad95f282baa624e42d42b420cb50f6355530de24a498c333c29e1962d6a79464e456d270aaad69b84997ec185256b13953c60d1b18629eb9ace282ba83d8a48bf24c2e84e4aa8e25244e90213a5b85ba6e325530a30a313aa48c3054a4a314930c516a3c8b112525408a24a4a95a2d6628b109d2a4cb056a4a28aa497aa582e85243d8af28c1ed530af12c8119e0c5204c18c617a3784b5533264c431853a925b8a49395cc2d44085b97a254d308130c52469992979828ba3a4fc24a5b89318218a18aa6867a4aa293b15d15e978a2ad21762d4d50a30c116e5289d12d3145682dcb513a304d50a32966588e9610a317617e678c08bf305251455a481033cb522c569312824fc52819e54cc1aba1a4b5196296baa4a17322c5751d3144b4d54bc28a92858d255246a8978a98a9a5e5d897ae658d2d12613a25a5a85aa4a16ab195e12628ccb09d34c4fc3148e92f524a28314bb0c22b5251aa608ee8b84bd331262b492821d6714a5246593a17c4b9595142dd2f08f44c588a295925e9f83888996e1544b8a693a16e2aa9791323c1c4a699627e16244d530aa45cd54b4355312ec25c2b415a2dd2d14a2969aa9a2de6a9764942fc52d6f5145c93b1b432c8d82dc2744794a1b52f0cb25e5bd6b1650bb2951b06d0bb294ad4b41125fa8a28a4c51d09b4942747934c2944b8712623128d8ac8514bb2561761f55d08729c5296e30c588ae8618b74b458a36a682dd5d0b714a5d8a49626ac1ed8f0bb16e5dd814942b24b54d13326a9f853b024c4d52d44b4aa96918d3465dc7913f514106514650fa2d42dc4f52c5a44942052f1e4a4a3a13a29c499aa25e22e938972962e829e8b8d55a4958bfa7e524564b524a588a492f16e49cc0853a4a899825e8978ad1332f44c51d0c51aa4bc2d6978ad1460961bc518b71b44fc914b4989761352b41629a8a52ee4c49f94b5d415a0ee28c5085d5d49393a2dcac8389622ed2f17a25e6282dccf3624c51d13162428d4517716b4fc4b53b12f46c5ac4d49d8ee0c2ac8b714aba851449284514bd354b5013a52a5a9794526a2dcd334519)))))
(br 153
(br 134
(br 151
(k 10 21 0xd984c9362245685485497a2ba9690e4ec2e4ab0b2ada318b68c133c5944b45eace4ed1316915a2242acd156c57460aaa2f65b4608db86cdb72b6cb8ee2d2dd8594bd8eec58ad8c15fc1652255b13c2caad96918c5ecad8cf5e418c4b47706090a1dc8b1961829d97944c304ae94555414a3056d3262de31857ab6d196e27e5a4a59554d42944fd3b09d22456c5799e314c90cb18123a624a9aaa50419eb388b60cd094d27e152314ab03b66c5f95e16e16e13a29caf05b9792a4bb60c274ab18a65a8a0cb106678a72de2fc62a760694af2248512e0cf6649904c95b6646e953057aa60dd26d77282b48b489d07913acc99e5d82ec6327614a438bb8bb16e32d77276594aab3254c54c5799e56c6dca29555a49d0b70b70cf32c9d0b72a643b1254a5a057a5a4c849d4529654d6913f325750c092d2243426252d15a32c32c9d2f2204294af2a421c33c9d13b224a68aaaf2374b70cb25a3156913b196604c9574189595a116e29a514c6ae616eba8628a560432cc91811922645498d23a1062fc568c90ee1ac2748908b29c628635153b026ca916e4e8b48e296982b0833c9510a14d30454d691ba5b8609921ba09d575652aa5a4a50a6982629350549822dc5d8c998a29c5bc5b01994a2ec3193f24abb8534c1192c085495e16f3053b0c13749b0af06d3141329a8658af2945dcb72743664e8b61bae885d90e37d2d06f9760671dc9d95305b1b44d8629024e84d4891925a4679522985a4b7065ad22344c854965214589763742a4c918a3225a4c08b12ea1126498216e19c628c9182578d285d96e274225452ea374604c50d5ace3753518296ac21321526082ec8b01b4fc2653b06f19ed3b361164fc578bb0b734c4b15b2d21a62587749c34d7b2ce14a25c4a84c8c11be2549b1461766285fcbb2dc2dcb118d7306296e4d410e54ca529a304bb0d315240825a8d88b05baf2608c55b4cf0cf324bf5242d24e81a24ea5a2c49d98133c27e5285b5691af04cada6798b54c6544d5534fd2d2ec274265492962457708725a1a12ee4fcc0a5ab49a61aa25a1554b46f071604a50d55e43197514914915ea9877035aa65dc5da5a2f2319412dc649828c86489a8dd26c5b8548c917a2244fcc515f2dcab0314b72bc8308b27e2ac2886d1dc4a86b1061564b9521bca68c532c26c648bd1062ac2b4cb232538658c51ba518b28af16e27ea494b29a1bcad9620ab087515351672c244c4d5491351569f9122d2ad85b8ad3663442b5351492c42148d0a91026a99e0a30bd282534d50cf5253509d17a33ca696e306658a21670bfa7ea994b04ead254c28a9a9a92e374bb0a705388b162a48a499e20da11460c61765cc31a9209aa595f08c906a996e10a29240b0209b14e5b8a492a2c4bd0670a92049f8bf146578594bd324324cb0a996e5cc3194127e59cad9d14b4c10bb1823242e64486d2dc6e8b134d09)
(k 9 24 0x3049684b5530499566f91b15f0df26e608898b082ad5b19689a36236254bf8cb28ac88df17e52d771615a42266f91b2de28c5894b3062beb0a625ba82182ba8518a995292821228c2b54b2dd411962aca4895a62494938bf09313a5741125b85b97717eb293f5046594944c5cd7553408b165162b098217e44cb718322617d0a5162b2aee2dca4ac225aa99762122fc898a48cb2554d0a93240668d9612bd4124a5d4cf02944249517e5788492e15ea4975494b485b85499e8d846caf51454d2d0899752ce8d9272744b4928b717eb088d9aa12d2a25257705baee3742bc46d4933c524a7a5a58810e499495dc2c4c199eb389f833cb744ccb04254d2dc4655352c03f54c2b54d24a19e8d99b16560d7f2fcbb0af282518a68bb8a98bb24ea696e374d31612a625c5dc5b94a29cdf4d42ca928b285fd4d17ac08a8a4a608549aa2961122ed0914634c1461b54d2745485d88532216c698c928246444d6124a49856d7312c5f9162e6d384e8af89d22c5d91366c0795945ea9634c2bcb117ea982a4b990a3198216f3045484f2962ca5d85495e2eacea625b82bd4d32c2a65d8a30bf0da264ce95f16e28caf1965582ec698bd2dc8708d90a1264e827493054a26c199628216124d130f229a5f8b11652dc6498205890a5d879126126548bf4242c4255672bccf47423a1622147728a23a4c4ba89708d2b69391634628c630c92965f93f2266089faba149179554d899916f14b544a9aea2965bd3114a302b29822ea2b65bc5fac252455a4e13a44d5d15b2965b545534112c49751415e4179555814646058d14d2f24c49faa26a811289ac20bd304b1146968305270c1474a58d50a8982575132a4042a9a5b85325a2fc8b0de33c55852ca68b7305531963224653f2bd3b))
(k 10 24 0x928d08b54744e82d4cf2260b5494b996d28253d1d5dc1322bc4e8d533c5f14f1622b4928a718a354aa8cf53406d524aa8d55350909d08512f4443255d2d49d8931a69f88e9552245284bd432aa44c528d55a46e83043053942414346454ca50b5584bba6a2aa608b395946c8b2620cf2ee9a8c14b41162144d92d1262eccf1824fd2529a0c12be24a5dc6e96e5195317633c25a33d772be24a2354d14610a2d4dd5643146a8b51761aa4b4cf2fc1592acb51465dc29c629ba244848428cf3046a8df2551108b1aa464a492d5052b05252525a29c5752528a1569697625c3f8be92d33cb51128893b09297624a67895126088a4a5d8cf294449694d44c49a93a05f99e27e34a2222209290e31a7e2752f097a7ea989fa76234ad16226aa0888828d1111117e34aca52cac85dcc994b4955311a2c4a0a5605585b5534ad592be60c9c92f28a2545b497a6a2ee15a5d95b0bb4fc60a4a25698a222229d9552826a8dd05aa5e04bd1133c588934fc5f5494944a89d00cf2b5612da5652f4fcd52aa24a1531aa929911624b4cf13a0d52a6928b55e4448afaaa525350449aa584a49455042c24e492ab252432492a5e52cdd4243425b4172142899762bc58ac2678354cf2a6928a195514b2a6928be0b944ca78952aa4482d4cf29e225af0658b0a5e46c9c91109d2845b46d2ec4a8b095eb4a3a54855424ca7aee9a824d5311229a25c225535442e46d16d3051d0b95646e85ec2e48b4746482c51d1dcb49592929893f25626a26217ea9a3a92856458aa626a5155f23a1829293b09aad22b46a93f24a02ec85294224a1a6a52432c975a4494658d34fc2b29f96a9682ed533052f4644b46e94d14b24a1365252f232a989791d29a29292af6292a0818c9685d90e97a7e25a2b29291d59c564a0a562862a68d9250ab16ea6810a2363546f2a62acbb0ab2d4658a925c5248c88d95e21c525771a62a489021cbb13a34c892265b4928b51525ba5e0d52329784e96a46c578cb12523257c968cb2a653c569569fa6a848a293108d15b54d2514524a6a8dd10914d0a4ab29291d3044b89108d2d46f92a0df16e29c5593f2be1be12e464bb35425c8d564870d504a89b8d5304548d324c24c872b6a9ace12a6289294314e24aad8c10a290e2f28ca7e176304890af2e426cdd0495092da54cad9192ecc517305bae69a8ab2a6495494bc5dc15e25ad989b24d530c622c5b8b515216e37ca193b0c26982d24fc9354cab25e5fa225e85a8d309706d10a2048e91117a6a89a8ae1623285452d2e4bb0408d525cc508492e1468c91d0b517a408c92b64e86a8bb92e222b495b2aa2b68e9120d5464a50990bb3542224252d1b44b44bcbca225dc9b88712d2c415217f444bb4bc2f5a70bd60c2f5774d49709a89790915b4743f0ee5d89515e4483b83b8bd4fc5793a222109112979410d54453f57c444b2a6212f272474b51be4453b0d529416a27e84a6a56ca093b1921764d425a97a7e88825e38a225784442f52f4249d89913a4486484bcbb25c4e4b5474464a5314ab06aa3a504979352122b42f48e88e95f2565244b559112292a09834c42a2ad91d4bc425352ec444424bd23a574c5057a3234ca52dc0952d446c8b13625c5485b97616a64a3a21426a1194bd2d2ec42897a762bcad0b529411b2d51d1194b4428993142a65d85d8d225a474a110a6a84b4ad15e1e44a88e85d0971764386a8f25d42b5590bb89a4bc30a5a2f24d45e4a49312562156525423a4594525a1ccbf2d45144d53917e5244298a88810a2dcb51522b53511126a2751d2aa0c54444ea5a2224742ad2d13a28a22255455a6a25a8e91b0912dcbb3544b48e8ad2bd0933cd1))
(br 103
(br 178
(br 96
(k 9 17 0x14a8c85492d126204a98568da9082a5250485631869b8932b4a4a224ec4e84bc9ba4aa6890a8a0cb95251430d1b16a2fc2747709d22d214744bc28aa996308b24d2127e2369289792514554c4993b2042fc97a5a6284a9410bf4ec549aa13a18a9082aaa18c327449a3a16a2b51b096a8a8882fc90a3612a88919494119485251254448109d2226aa2eb098312e2c44d89d92f1dc60c4f0d514a3c84d92a12ab183151926e90814aa9a4245c2fc9591760ca09752ce298b18b1a822a69694d1494843424648489bb660f6a48568d20ee55c968692dd534bc1525ba3a2c6658c61572d29794128a4b44bca9a4217e4949f917256504530c2906b189d95223a4ab26054a125149d897a3aa9ae613b48427690a9a15f505832e60972fca48d52c2a98c1a3a2a69b99f04ba760854ed215d425612e9095725ac98a0a6e5cca9ace24a8b92625606729c14e978d612e548bb2040812a45244094e2b52f5ac0de909755f4282378378972549d9620a92549330d0d)
(k 10 26 0x15b5045b9572a6564408c94bc10a54cac9574bc282b6a369a9552a21aa2da97a56282908b0a8a09a26a32a4a1924684ea3a868112979212564e9395242dcd106d44450824cd51964b48d9ba0d61534848e897ae61ec73039a3aa181dc4a8a18772a63248b8e614d1d0f2162849212c64e82da2aeaa92a27254c23a9b9212a4b0a4a5692d1164988302ad211262c49ba4a2044e8369065282742dca9963484830908f22988e92623a39890a4a1964844952b0833451912146c1ac6895a12d58ca18a1a5e888908d1424c509d15a5349691726a10a4a8475210358548f264856a6a0ca27e5594a978338992542b45496ea984bc652a61bcb101eca98e68d84aa6a32ca693b58c0d61e48511a1ecb18b10a532c4a90629a14d2b521121494b09268695e28a3544e89c95d28aa18568e630c4b42dc3d8c62bc5589c8a630d2b04ea5a51462825c7704e8ee6a8a115e9a85fa2e688254d115e1a21392ac9506546c44ca913a5b8568bf2e612a508928ee1435148d89d45c46ca582c899192a191965caa8254ab2924ec5446513a8992d0aa92a5781dcad0e24e4579a29aa3a12d4bc2a4bf0d126a4b44c95122e2bc17e4aa3625a26a4a95906eab21bac0a561323986ea2e4584c952a18284a917e1161ccd114c1baa18409a2c986b07923226450d1720c15225625e9a92a1e4a69312b2a195612d5646e95524a6a4cc86b12b21cbc9490d23245493558c132354a904c90e3988e8f62ce5649795620c20c3da2e25cc344421c22d2f0a70ab2a45087b12e5cc63018cd554cd10a9a4a524688e626a444830d144c61a1207317e54d2528a4646885589714e10a46c21455a6a2a63b8af1cc8b93b0a62a6a295a24a4648309508892a2049d8692b4a288312e464c30c915a4ec22cb7132444c50830b726aa98c32aa4e817ea98a9ade604b19314954d12f1a22b49a99318944458d170d12a461a5a15a18a4c51b25a0f62c52513a4ec3494d44c3448b8648a99a246c4c95622c2dcbf32e1324189c98618688a3a9096a10e12644c5486591b0ee5d454caf2a2568b10a90ad1b43888b1d5211195343e83981b4579529083293228446c8b1353444947d09b9174bc30d214452d0f20328b22652101044395a54a5a22c6890a0994b4484b70e21350e2888972b41324852d0e22b51929a15645c2a6558814842649b9529296a15a468969251523450916d2262dc4589923632c2d426aa999330612c408a510697939484a085ba125349d04c91934448448535126154a88af2a426c44c9312e3083b956135344a48691262843b89080063b8de6889309345cad1171c41063b9964e817e17e3289d2b4a9292428689160b7344464ad0b745c16e459520ad2a4992d424c8d4742242a4388a9a12958b69110b726a968a904ea5a4d509041a6a25c46899214a09a21524d4a0a4a25a52c5889924a54c54a2e6a8dd0848ee32c1dcb712f13a20c2fc97a8a5045049309d1325a5130bf10650489a425284b4a52340854bc90932688dd0b105b90e25c2945b1564dc12b4d48b9371b445932969aa15e242498770b48da4852d1512422c8a090a08726e96848495aa65cc89a5e10aa0849a2eac865a325685787709944c25e0985324a42855ca51ba31846ca995709a2046e90a4947303288d54cb995a0ab11a4285b29210a979861320825692603f8da0da43a5a0eec589faae25a5688b06d24c4c9aa16b4bc9291730646c9089fa261269b95732ca9434bb))
(br 168
(k 10 24 0x6891d00c8cb30a5686d0569969787d11a9294913511d32c468d52b28686a832c6aa3686a8226a5848d8d544454c484ad534952dcb18732c222e5d49aa3620d0d0b992a65939079424a194b25e44454c8b83c8992a424cc09432a6568a1a9222c1e4d115723686a3a12b14321a9087709311d50c4892a04bd574853f25aa995a9284344a88d1cc5b9630b750c235252c412110d432564d49688e8d120c47436a4a1cc4751b0934242425b8b1236868978b192a888908495212145306b2b445c4752121a584398ad2e623a485430a66598a5785b9253740f64ecab0d112a1ac46c458c612a55855a265b83e8b915a2848985b9a25488314b0631a2a982f25093b2551310645c494214ab2a5350ad0ab8c526492854a5a3446e8558972b47711d0ee0ee5584c9062a42648b2969d83685ba3a2aa9a850cad4944d45b8a94b42dc8e92d102a48dd2142149a8aea4a1a29683ba3a2b4af48424a0d124a5ba9212e29c6e90a16e5089b9252bc214a48af1cd530a4a56484a5ac60ad34490a2625e41a1209709a8ad55c5f49d9029090a604b988ea9210a8492d04aa3a509861061ba90841a2e52412a5f46e92d0a62a441a6e4eca4ac64fc3552b14d25a2ba2ba5f4a690a1168ea4225ab08a48a4a3a5482425590a1ec6a8e645c23a90906375430951490852547d1aa1569092d092b425351d1352361cc9f91d07f1322ba43a422a42656114256896a2e61a225a816242a6a5ac4098528a10a2985881d913474b71754e44d42dca91a29789792d28625e8999623623644c51553434989432725345d4ab95314129a54d4328a2aa9693921a8e88e9134bc1968e9532563442968ea261a29b82bcb922622665a1a9a8434cb42430c812b415e24d2110d15ea08a112132c434c0a3a28296824c9796b4b5174941869085f8a12a430d2d2e626a8ea222265245088326e514a69592d62924ac9f917444848810428a122e8e8ab8d148430d114d41528885688b12f2e450d114844b51705b91122d1d494b508da1a34424c86a2e0de8492f1022d48d09aa5a0b734454d3529624d1d27e18b4d52b10d25a928474cb1868b865a1211645caca226a8dd2ec45c214274a68a19130c61b52d314568bb296908889524e498852cad06485c893484ad2a646c9512f22c2de88a2e314a4822d214b42547d12f22e54cac95219615a9694d17222d4111a928113254b693a2964bd550b9524524b50ad5144ec2e48b315212c209518a515212268d8a485b98a58492aa62422742aa4eafa584a994525e0de8d8c945d1d11d15328630c8888145cd50c31264acaf93f13f2aea9895ad62822589b96e27e4dd13102102126ad9552925cc9b8b126230c6a9612d6126968535212d69582b4932fc584b5a269d80c65baa612a418b092630d17434c1)
(br 173
(k 9 19 0xa491d0c90de15a1aa92a22399832c623a4985faa62aaa093b11b1828984b5412261aa4952f292475091ba096a5e5a85a92a25a6085e52f2ec494968c12fc49852cb70c116a4a8c19520de0b55748da86c79731310de54c730733242863049524d1d45c262888284b51322945682ecad13a1625aa125052d15e0b5444c50a484b88b17e8897313754c116418a92dc2dd1307332411b18c4b8f620ca12d450c8d89696e0eebe83552d1a455d7329228420ca1a225d81cc7b15a2dcaf474d10c9045a862d48b9594b42b215231a5a50c89a364e43145a9554441625a8b9112214888a998a2752f02e8ae4a8b68ad0832bc548bb16a528324274a29122d44b4aa8ca2225f98a204568bb534574254444978da44cb52a650417e26a9a0ca2123b824c652a442a5a16a6283d8631175dc588a929a03b8ca4985d8e62ad4112d54c25a4442eca993239a5e44cad49422c2da2124b4a9aaa569312a445c4c45c883274c10ad3442a65692a0970ee4185c926628344830cb03309522e4995a31422c2e49520d4314b46c4e42b4930b720d532bc52454cbb1a2315130c90bb152568a4a2613a4188d8c90832dcd10ad106888bf2d51d1ba908658ba29c688a91320f252895046952b984a95a5788712d2dc24a45c3d90925a578ab8af484439260399592145488bac616e4995e4584849302b5534bc8e93b1265792e25e48432ca925a2942a42152f4245b8932744845342153712646d831251174b490aa628225e2bd532b4cb84b4d50e66881cca4a5e515732ec4bc524504a4896ab22052f12625a35497aa6534b991d2ec9da2625a0a6ac297828a42418ad12a18a294484ab95a5849309da42cb8a48935cc45c8d84aa76b184182423d92e2dc969534ec54c9303b92f2aa969760a55843d8a7525133050d)
(k 10 24 0x25e96986554a489791b25655cb986a8b754d0d06aa960de8d92f1922dd1d04ea424988d92b0c34bd1114944c52cdd08988e9132b29691b2b5210ad4bca92325344689791611311d4b4ad10a23a2152f344928a0a56042a928e896aaa23646896a4a1068ca2e0a1a5e2a4a688109345c214832269094a2ea10a979411020de2049d0b9534388a48ee132528a48a50ee0a554d570e29285052d2e625a30d2f2b42a64196e15a498232418a90ee2b44ba5e4dc295131261268b9968684750914318622c134d12e6969750f22fd1108b19624cb99571594444e406f2751d0b696896a22244429a225a92854cd124a534a0a1216212696a1a12d47422d11093434899172a4d51ba5d88e84191622e28a9788b92a2fd1112b2a44452502851d25a8b8952ae49454aa604597e4b4a911d1dc54d191192c64b52b5244bc28495861a2254a122222229c95d09ba222752d12d31420d0912d1cc292a989711112f2224e49d9532cebc888a6ea18a9888a8616e9b8c6111116a1b1e1431c49894b0954dd7d13a2220ba3b8e625e52cc94741928ea266882a52d0c512d2624289d22e5b897a36172524bea221a1344548c51532ec898c32b412f2752d5342b2959432be232a98408ad03a9169695d4bc4b54d49415a4b4aa94906313220cb72223b81644c8970d12c4a5a860753448314944c690ad21450c21431a2230cbf4746ea425a844858d2d282232505551529586a9452a65045a8c5254a68222979414ad250b98b3a928e88ea5e32cac91115311130c499634b4474b145c58c5491d4241dc2942949d2821630b754ca49169681992644c4b4a49772ae444498b1282aa98a5f430a45d2d057204ad04b5432265b4aa949272629312822554d02948889a2c54d14d2d44248c8b90b93145891726e968548978ea0ea40888a2e222628b12b5250459121164d8aa8a71724a84e96a2fc2aa4a8631761b48995a2262243193b08313449a6e28a2625c81dc9d1164a94909546c5f84a849224a947521058a564745f913029a2197f54c24c8b15360d210772c4b19730772fc1dca9a262c25249892130c55d2b4ec4b458d211965cc989372262926192b46c262292319625d51713b0c352454cc18a490a10265841a7650455d2d5ac4b4a493b12c32d7316b16b14ea4a2610929209b205556849892d6cc5245848c9062928994a1832143b8632924b4b996e3252f434c1))))
(br 98
(br 178
(br 96
(k 9 20 0xd522c54c9d854c9d4849301b5455b45b492897a8a28a4ea5637448492a9a09d4848da5a14e20d19145116a48a494f13a24c9ba3a12523a0574848b46ca189312b12a24c9d0ca12a6a8ee5b84652513b1534745b44e85aa3a5b9630b75542dd2509d1bd212044eca992f4fc5244855323a2fc5893712a49c9f8c18ee4ac544d08cb2de28ca583d1a149d2124c25c830ab95e10a53863106408484972953b14b12b065c855352125a9d88c979292938584aba765343194624a22c24acf96b52c9d87750425a5189e14128cbb0aba7648464d272d24dd1d2dc0a34eca58bb2924b41dd5304f18c54c20c4d8432e64c8b113a29c851532bcb74bc4ec535211620fc22c2049512f0cc60cb109e418908a63796343452449519119514465210be8815144a93a125484888d78da4e52d1ba13a0b54e48cb060bf2041c9216642042051929c196278a492a9b815ec19028da3a1494bc4fc9792b29614624d455846a895a362928e83c92d23ab885d49949428a46c9f9635e4a497d15a4b5411533125ccc19632ee6155143517)
(br 110
(k 1 0 0x109)
(br 93
(br 82
(k 6 11 0x4bd0d26a132958b496112b4652d1492328b84b5174e4928991e44983c9192f4195171130f2408b49191b428c61232979132ee24d0d0811162f5350a30b71464d48922e29a8c88ca72112204992752112f08948511)
(br 75
(k 7 13 0x21a1560932f51d54c44cd11935dc2646a820553434418a327e07713c8686317e9a8a68de4dd432a620c1bc6326a5e85682f8d12144b50d05f28c4190e978ba855836a5a2d44c8854bc418814444343289d475534d44388108a559412ee20c898299261bd210870810f2274d52262644642f50934446c4ca420764848d8ab28c26423a9095120428cd5444c3)
(br 173
(k 6 9 0x6d12d4bca09251834252f1092f44b5172824494d17746c8929a225532ee2d51116927236825aa98a32252f083126445174844ea368b8ab2242ea44ad61b48495308925a4249f9494bd0d)
(k 10 24 0x3688e90d17c4d44d48929a28248465a1216a112908538be425114fc444b709b9124aca18b5a7e3065b85b81c4bf10e4845ba6a4e4a683685f445531111212043550d17a50418d1d30d6909f8bd17c95917086912112435552924ac9b8d61124dd215a45aa6a5341420586585e8d121a2f9122429f84486f25645d6b0b48a4a1a0de8e9124e45a89b9190da90a6ac786188911617a8996e2ae1024491d2da45d114bc43428a44a225042242ac9927215c2ac3682d91243a6a25e484869090ad2f4c3143153444658a324c50451454d2d48417d1d0894354d11b08694621a899214d42654d0930be4b54115326a30cb71210be4b468a22083096912558a12869a8909025344b4a2a221125ba5eb4832242204485111111b45e83692611123a908c782fa3a5e96b5344ac9f92d29a29a232444894bc2aa9aa420be8ead22228bb7a12112122484b962da5244d5094fc11a524d14443451d02910912f20449a7e17ea691d434435170d443436844a424ac8881b4848891992123456b4d42251729a089604baa229f8909111354242f86aa1a2ae8e8aba7e26a44c90890a824755f0368d54345ead6146242448868da2425e986b48872245e8d1042a122f9170965ac37828c4c91221a9f8448991bd691210d5224a690208da124dd351aa2568c88ca9a29a2d290a3a16e5a44c8a314e86b1e12b225114bc1b48e8c303688921a9a94d0c34453f11d2d65b847457d352d65b94108916b28c27ea9a2655828c890da2f4c35a454c2a6b9a7e10e54c6d14d1bc3451309f9a22f45b88314e61a5e1128bb960868da57d6923a23a9089a9a217c2422f4368345095ad3529a9f821ab490929a4485f06d2048892b05f912534368a7146908438a316e68a5e2868b86a25e48417e8889aa42534424888814bd3f12b0da4649694d05e91211268a5e11290ad229a4851d22ede84e1374749386d0be21a48465a821214453f12d08e96e4354d12d21ab5886a7e2424ad114bc28c53c8945daf0d117a4d4474b48b4a42af8a1a2e28626a8d8a191b4fc4854d1694740d55a4a1890a5a4496e45d530351391134646d0bd0b74848b8d121229a8682dd21232425cb2245542928692b23a26a5e8a9983484890bd53444c16e0a8cb1272ac379132249fb1eb488d93928a2bca19510be2424d4a290d1aa50d6927e4089092b12b4fd114bc2f49089a82052f4853f08134434490848489135424a293f4bc345115a41965e91126a154428d14748bb7a222097a1a448932fa4744ad11272b489795322217c12d2dd2f222c7a9a45daf10c0a323684a6a25a888a085148929290a9a12b24225e1e4bd2824484b48944436890a9a17a32d1d5a44d430d3f14d0894845cd3f2264b52f16929a35449aa60ee8ea1a16a485171441a261886819a4213f54d090bd21449821d5330c8916a17a4849c8da2421aa44a2e112b588d96b474a689582248b1869091744412d23a449a22d286886a9a044a5a1322acbf54c2dca3068a5a61a422a68ba5e04b569226a987911148489090abe5cc898a5913286a9a7e25a5351d0893860c317c9586d14eb994d068986898484a69161022dd0d044a6a6891712b14e5b51154d2f10c4bc2748689097a1e4890da26a4fc4fcd523a2b4d108944444517145a10a0a5a4aca68a991129a4b44e5252125053f0368579024fd2f12f45c8ea1a10d14d464890979129092527e1128b844d2f474bd64c15a1169085251d26e50488a9a4492b1372a69f84fd1115a4745b9a22428b817a9f92b4248b95d272534889aa28213a25e898832248c846a9a1124084d5090da4645911d1215347943585193121256494968a09372562269aad228cb708957c2f93f22222611221a89ad220c4848ea9a27e2d2559469785191145c4244452d24a0934fd2129a2125e84e94115a112a684093245d0d30d77))))
(k 9 15 0xb117a254928458951252f4851114243c89d14608914a5698f2ee57c8e93543409732ca6a5e106928a51212b46f08692611124ca1a7e12625827e9c889484a50891964e46f1392222b51945c14629a8693a4442c62b697946192185832a6908658659250a360ca9830a22908e2049a42242649464747915d0c91264853f12e54c27e97835895444658e2848518572c650ca9a3624a5243c849889434494bd081222ad89f8a225c1125189305732c9284ba2212e9c92a2a628c4458319217a434931029090a558225110a0a9a869251625154d13a29a869a22944e8a68a5435a322e518888a509d21a44851a2ec982949d14d434534935cc1552148954c1b44ad2d22e12a4eac60a313a448a50389125350d14c10244815d4253525a465690bd534570a311d254430c1a22ada86090881254518b10375348914a1272942c54d4642a64987f1023c89694d23a18442a7206b2ad0920cb702190227450d3f0e628c4d8a72561210d154d11121444409a28992e9695d12f485351092429293b4fc4bc9a868b2e474c195b5dc4452b2ac4b44d45093b1024453f30c5b8274a310230c36a2e11614e0c9232a288ca4a3684291125d21534b5))))
(br 173
(k 10 20 0x5708b1464fca69254bc9d822ca790a4b43b88d80fc7115a4ec4092e6889d91123a4a86884fcd128c5f2ac6e89d91118b28a0522555319646c51a420734bca9a1a3441854bca305294617a485114b40892151111a2d6a0a8a17e4fcb0a4a21a4b4cb0850649a2204499530458714842549b90a8888d97a2368691211265a3a5589692f04ea3a12f4352d09694628aa18ab92605750c49aa6146158a2a9625e93a424489d92d272434a50ad2c2928428a297a14525a4dc928b927253581485112dcaf02424bc46d1d2dc5151115a0de659121452a69088e9412dc3691b24a445430934fcaf0c60198ba0f23444353f24a648c194a044a5e474b74ecb588692657825a9f90a2946a96f444a31ba8b863c0fc2b91d146889561020cb205431532864b5111772944dca9a4a3741ba4089920c51a5e08e87ea99412ae32c9312f12f1ba909490ab5044fc2aa44a5e8882b46a885224348b58f2969250445534844b4274449492e63785d1ba97a1225ea58bc90944cbd0c794126e4fc518b49492265289090297890a3a0a348493979332604ba9372a25154d042436956519735ac32c930a08a797a558969494bc57814926a9a1a0de11d28d6b0890d54fd11025a12050d6d4245a956888439022d68684844c92e23a6a84c90631e898968d52728897321a378888da2229fa5e6889694112d13a116274a2850d1b25e8e855a220498832ad1d1494b4bd09d205212241a2485111b425e141474a4a422449b92d2249c86d222a685294949444ca98a093716f4bc6a8b4a5a4483b83ba5aa48514892f25248ea9a25a1210c6448d15045114b2925346d4346e96e08e906146658d521a0c6a9837a5a4489302051d484b692725e3554315349426432ca4a42292b09a91212e4a505aa4249496a22375172ec23aaa92714558413c538dd524a08524bf4944752d022c831bc22c122459062bc22caa8bb28c274518da5b84e92d12d45c29296a5e5285fa262a644a3a5041d8458ae1b41049d17e2b49b9260852dc26452a2e25c4993718c1dc53ca096e45caa8514505552e49b89d2242252f1ba4945f92a2363749694d2c42761f8cb2aa26e23a9d96e2724ed110b75dc1dd2f11d0ad4bc6f0ad4941e4aaa2e3748148454c6e8908d51ba17296a2e9f858a1201db062765184f18318349c429531dc54c2648518c24e458bb5cc116ab949276112418a344cb709684aaa252446d4f20cb99630b10692244c86311a16e208a528d1715a11725e1dc832e62b46f11d0dd23a44c5e5274ec96855c950971dd411572b425a52d6145c93434c1)
(k 10 27 0x9706b1494fd092ba554a18b70a290aa693909f8974852525a242242a6859d4d242958c093945d110519112ac688c34742ac5b8214ab0d632c4ec4441b4c94fc5b8694ab5a45a45f28c27e979531cc5714e2720a696e2d29084e54c8b91214650c9ca7e0a3242254854441b49295a4985591706d06b22412b2242722e2e64885f28c27e978e62b8a711124a16e8684354d4d44451710916e1e51d24dbd0ab22e0da286449170270c92229f855ad2518978e62b8a713f22221a28a4353f28c445690a6909224b71252b4936844eca994b06d12d12b2253b2d6a68a68be26a9f82dd5311129a4993f2ac15d176bc44425a9793b2a64fd6911d0bf4354d0a345c4741b52514d4444456915a1125b926218889170ab4249688491d52c5a49092d24a4252714415c558a2a220bd22488ad2574968c08a1a42a689d8215412dc8ba1ac283385ba960b74354d1ab4fc24a51a2e1252b45b8a68a6a2227e92917214935dc54c494932d62b428655a5e4b95e2422f44744ad3528226a9f92d1024756925e32c5b897a3ab492d12d5042728a909172245a46d24a242a685089a92b25a1383692117e2422fa7e242a68a306d2fa8ba220a9a821aa8e85f09684e6191224a24a9aa7e45d0d04ad4d224a188ba7e1aa1564d53f16e26a8e89090d23aa6888a2ea982dc6d0888da2248115f45c1129090923a689862422129f91110926a4848e94d5a4284b74bc0b09794d2244bc58486a6a9f844897a7e88886a3a1a897840a7e53429a2be534bd09ca28445792925b4a6a7e9089f85ea8232c8e85f22e868a212623a434435415348b8a6afa09ba9a4bd8f17c4bc44ca9a3a282868a0afa4fd69044d2f22e9f91d0a695715746c518cb2be4493f0894244842f51d4bd694d44849789685ea5e2fd6922e28d1110c5148d94b28616e4fc658869aa17a15630c890cb4845f0b4a1a36886a9a9a88485a5092242fd1d1215352f22e0be2d24752112121c5f94d1461221b5174444844bc86844a2e9f84bca69124fd691172d288844d0d4743514d27e16e9089aa2e0772248b93f43451054cd117a9a890a9a26a86863c2be8494d2429a88e92f242a997d22425ea9a7eb491712125e2425345fad228d1110dbd09591248417a8e90d0932d6a0ad24fc435170a29124b4a689f8da2d2908a3445af1492125746a9252d6434a693925a0bd22e9f96d4444351d09a96122423a90a5e135424d11214b4a6830c8e9124fd0d0bd29a88ad2d08444524a69694bc48517514484484618b4aa65f48910927e8894d14f45d351214b414d16e44aa645c9f8cb4358513511310946cae95524a5e92d29a08925e428ad22228c5b81a29ba6a4bca096d292b4a422d2554b094f2928e854c8945c242448969574d42369aa7e2a68ba1a14b2f42d25b8ad1469089fa1219626c56a1a28aee04394b47415a5588123a9091154c3783c89a8892925e86b0630892f4870a6a42378a989923a688830bd44c51a5e0a9a3a498870ab44c5186f4343444990911b4345e81e48497a494869aa0bd4851108e9a2519864b97612d474888928909254b449d1d2720a9a5a2c492a42a496b2dc2da2da5b842a9a2de9684592e52d211aa9d888a7e17f14c17e428ad0c652c6cc4592e29a4a9494ec4ed6b1491b417624aaba824dc46d2d11d44ca485f9134ec0f24754d5ccb70498264934742dd274ec8102e64284592e49a7637a1a2aa26e189514bc9690b72745c8b150c8d83c96925652c928b6a9aa985d9469091327e9784690d0b10bf44452449a4296975272137444a0939554614d5141474264968b1a922e5250869024acc297513a5544bcb726e102a28d5029d494752513216a5253911d24c1a55250d5f424c6d0a4a3a908ad0a4a4258c9285fa1a96856a22d085158d2fa12686a7e8b9821674aca59132364bc5252d2124d4dd)))
(br 93
(br 173
(br 139
(k 9 20 0x14a19356492a7e50c27e92aa252424a344a490e63c9b9432a2554b505288927e6a95917e17e5652d51424a49856837aca2b4651625245f91b0ca2c95307224c771529294a14430a2d4294ad0a52fc2b4a904995a60a4a3689d0a334444a4224a14a4982959325e0b549452a425044bcd511b242c19460a2a2252452a4aa189d4c428aa188db0615a495530ad354bd08108d8bad1831e41aa2594aa94160c1b4730b52ca5d5430a329e18cb70bd242498438851aa0865e82306f1aa418330d554c142345532dc274a30c606316e658af25a2f418d532b42a42b52124c890b09312a45e87913210215a4789d2242254907510a5c925131354c147424aa5858ab20a5945584c28930ee53c8318205e9066082d2b290653c3084993a528d11e4264262304832a45c9592c435497912c1849959041a82658b0aa25146304197a4bc8712f06316c4b4c990a24c24d830a90a94b4770ad018d1b60c7732c14b68d61524a304482e8b12b2989464bc7305251b24a588a4a5e0c3a3624d2d24aacaa6868dd)
(k 10 23 0x10d23653c9b94324a2265acb38494a54849baa615321cc7ab221a0eba1a2fe9087e212a18df54c98926286378a9855a4a4c5830899210a79aa558899212128d849a4a4dd53262bb8484ab262af8908d12620af95a2ee3b953484b09314945249082251b12154d77296366564a9b06236b58a3051b1e484579534dc6142f55315a92820ca4a424dc4ca9a296484a78a32d665cb088da5a6082ad133225645a5834c50d2dd410aa97a4945496127252423c9d1aa43421c2ca4848750cd982724244e85e9062a46f21a2ce4996228c1a2b390e097112df93754d6b08f15c4dc4b49b94954d77051a4e4e45253157cab05ea8618290b1e2be2a48694b14614954ca68c12da2d486a4226e1532245254d48452d255dc2c56b045a422a4d109c9a2296548c79652fa4dd210b1292b583c8652d286a625ba3a1252364e5531ba5249886989c82ac5b95a2f52d54caf94918501f88f54cbb8b72b5251ba9082d5211ba242374bd1e43542ac4fd594b48e9a227e0c1a6210e5652d077474ab3442ad2128c22c294a90d5344bf444089474a0a92444474b2a620874452515a29247456a1224a2ac5c85584490e12e2ac37a4a15615237a3a29a10a5a8548a2224812b44742d531112304b704083795a2625b94908522412cb94749d12d12d164c887129225a5c8b50811dc4489ba6252a4215a494d513f060d21474888a527e11b4b454c89a3aa48889a935489054c59194ae8ae93f65cbc84ba929288d93f2aa5bc329535cc0eec2839a4a6a4b989f8ca5084c51d1310b714aaaa42564474969314442a49fa4a10e2ba9288995629aa993f1128495a5e83551110904e4ab425590428d54246f0ad4fc3682244baca2f45b45e9aa27e12e5a95516d17a2d5432ad114b42ac889650c64fc3545e8de9885685c96a2225589d4842246a8c18ad13228c17a4b4d518ca9b1e16a5583184246f10612c970834c4b988496731e518d35ac2ca849390972ee5a855cd524244a228e88e815220cb51b4aa88910a9892d0478da222449aa5b9a23742ac25a5b93f1dc1dc57014a158ee5582ac7765c2b8d1214a48c88b2884977614cb85dc8329541063d4120d3714114655d6114129a65d5504582bc5e857212458ca21cc783289e344830bd22425a96c185a58b13262c772ac4b8334b460a822f4685090bd25a17a68ab217a98862c304835046885741dc614a517ac7a824c4ab55c505550429092ac439551572caa085595d30a968559a29f85288d525131573060c2a5a3b85b8d12f44246890a8996b0c632c5795a2f60c627419a9203321c51a7e52cb5ae609628c4381dc4b1973425585586f4b5130870de2b5b32d627e5b4631cc16c2244b5612ae5248514d0ca29c4e9962824245889d2f429a378a765c5357309886f274548633445345e95a0832a4242a694118c534331615244dca4ad65b85347311e579a613f56456521055a7e07e909091a2568568ee25ab998507758410a4b53f4945951d1731092f4b0a9a0832acaf0871612dc55967525534352f))
(br 110
(k 0 0 0x0)
(br 96
(k 8 17 0x9292b09585ea4a4b50d2aa5b95927e12d2b42b50d484af82e49296154c54c98a1a8e8a9856a422fc51a22177504a491d1bc4749084f2a68e86527424c4095a4fc9584b51b434ac82f50d25a17a909494942044c4bd5342a45ea22256434d530c1124e8449aa24211d2254924a5e8909311942a4909720d325a2d234cbd484ad0bd262194888968bd2b49f92b11123a2a525111354c34bc2e52f4849f95a2349caaa6149b9792922921525c97514125a909391624e844840896a425685f8aa194a2a6215225a56965292475250bb95a0f24b545112888969652c24c4d502a9260929265196b52c618d317954c04d24c851122b420c6516e2a66a96210224cbf43517)
(br 152
(k 8 22 0x14645cd55ac89823654a6abb8ab089a3661879030d7722e2c4aba6a2eab593a868169354a911a1e50d564af84d4bd1aa11268a5e17aaa851865a2e2f46a8aba5e57d4527213a28497a9a1a25a8274a68a30892144ca6a57c1375dcab85ca5e32d352865344b95a1728ba421914ad2d017a2e46d2925a92d05a96525a3695a9096b1aa26e4d50d4942e432c5b5652de5242754f16524a29e5aa361492d456a868b8ba95516a0b54bd4918616a5b8653442a4b98a7897b0668c8997316ab088bafa18355c45863ca94bc8b97346d350bf2e62242ea8d95516a66446cb71134d4ad06516a688baafa908ab8cb28618f20d1725a6a85b892a9230c8b82b52132a3448b8aeaea3229a87924a24aa4a3611b5acaf94f2ac22e588328ad1a2979aa5e85acb729e112a58c34351d)
(br 75
(k 7 15 0x5e80d6a9a6a97a1229a8e8a4868a861164d4ad2269088994615a17a2b2568a310927e68a5e438909131bc157292a991d0a9a6a899561a2379115dc2f44442e5212b4930439560ad474b11093444fc8488e9a25dd2f5ac4d42b4acaae604c7a82354968a69254d45046a93546c24c428ad18c2f46a90ea986f4344849291d135282554688848689494d48f22224a6a842a3a5e8b58a4810e5ea6a524a690a8d9271414944d51d434c3)
(br 187
(k 9 26 0x49a5a474484a68b49214dd412244dca6a7e22e27e498ab0de564a08b749449415a909592369fa22121224434b12c2284a5912484689552922a692844ad6292af9572dca793f18329621a9f92545c2249f8be0bfa36a991d2420da9295511b28ca484b5532928994f2ac45c15a928891a2908929212928481128da7e15a5e9731534b4a4a1a61a6a1a6524345133862c2c189085548915a4dcbd18347430cd529ab4a5e24a2f43544486a9252f53f23a524354226b091726e1592b5111115246885ea120bd55521224a6ad22fa2b2448ac85648b97a2bcab8cb4d53f2424b426a8b93712d06b0890ee43a6a5051b242b4826a5b9128ea1a0c8448908a59132a692892a229f92d045d2d11b25aa091228a5346d5a45051d14d04dd1b22492844a2655cb727e2f660d1708917c24a4b490aa62a69b8a329214954d132ac4fc8885e8928da9085851b24a27e3697329217a96a1a61a6a11224ad99c30c344c2dc22535222c1a5e1384943550d45c4452d125534558a4a3a11122458452c4b4b0a6e449572dca793f10d10d22492a2e2422f82bcab92d24a869492122368e9569a8554a496123a20c6a91224a9f88e98328d2f0d424a4bd210b908996a17a2fa4a2242f4d54fc484d123a22e23644d3525a17a8e88e8d115a9094d5a416e55d351861e41b52522e4849689b855d3517a45c4d52d46c90ad214d1aa4494f4750d10c15222e484ad0a7a925e8889aa534890ad1aa9f82ce9693f11b4dc4b5132242f465a9a22e5346d13f4844d51d43451)
(br 194
(k 8 16 0xbe28217c46cc329a2369aa1a4484d50d2a657c4d48ba4a12557d094fc2246a93f13f24a4b51717a889250be8896d31e5644e8929550be6a86a89fa6ab4893a5a212a6824a9f96a4b5214bc1aa4248912f086a2e4244252f4d53f05a85a8be26a6aa7e1aab4a221a82a69a861a1210d4d54d25a4848910d45c54c928a08a2a2e86a7e1464fc5f94d09f96a225214444d415a2f51113a2a650cd54fc9694d0968b51b5214bc27090a22504ac90d1172224fc9691206d60d4d10d25a4e4928a0a9aa985ec49a7e2be558868ab27e57d6909090d224b70688b54fcb492d14d434424888b12f4c34d405f1112f5251433553f0aa95a1b4b689aa92b484d4892424b4d14bc430832122ae5353524257c26aa48b94bc4d486a7e08925a868b545c0f25e8d527e17d354b944451)
(br 40
(k 7 16 0x90890917554a29532b51d5a409eb488496244c3c97a12d5a4d52243696d12b0a926a4fc892e45b45ca9a08b8a95845ead22d45c96d27e5081415a495ad6449a10d545c32c68d372569f82b2b4a6a2429f844a2ea98a09354750d)
(br 33
(k 9 18 0x8d90d60c434d327e12c318932244fd4345c2f8ab12b53417c8895705ea2e0bd60d0d2be4484d4889023545e95f5342f49f957344c314127e4749289c8434895054d06b06d5345589294d2d2588899492fc49421246c895a42d286a9a1565a90e2ae1aa448bd10d534c34d45644489596d5351154c2429285f2c25542d54905e875224b095508b17a568b6a9a355690ce95d2424486d25a474d14bc086b0634c9f8631264489fa868b85f156256a688691714d2f457d3f084ad2689862424fc9691d24a0da10d225415342241b54d44429a4b459cbd4349f9250bd5253554c2229f8928da584aa9490969a22f4aa856a7e5b44d48ea92535694bdbd0d30889aa44845c8491224a8888892b5345049ca3aa985048b91249445d3f14d27e8898617a4fca689fa4a18f224d14bdaf0959022f449436abe11b43492a2e08e86aa1a8b861ab22ac890be57c2e686a9ab488684dca68df4349689aa3a4841be869a24496d24a1354953f54c2b444890a7e28d11089032a4a9086aa2e0da4fcd14bda1)
(br 19
(k 10 22 0x4941953529a2dc5a93925a57c22e929491a2435210b92b2888474908a695a2e5532aa2428b8d12924489093f17c28c3c92116244c890589125696e17c9f8a9896858a6a2f4891534444354114345c2745f27e4982fcd516222e242449532b42f8bd18c34ca18de044ab2354b691d45ca683682650d2226a83295aa988894957c875a426ad1892aa657c2e44444690210d1b454d2b22c4d56b06d1125ea9a25a11d21aa991244444c9ba8209d2245f0bd4fc112a993f212474a195f17a444d55a4ab0908da222a689a9410892f5831834741b51708d9120ad2a64489d1174fc2f90a0da15a448aa15929655c3c91154cd55a423a4348916d24a524b392b54c26a86a9a3065e89f88eaa668b661aa44454d1d25a5344b42424292d46c24c9694629a5ba1ac7846d350bd5348e92d1272564b4525095a42f5115acc3092a8a564899092ba5b49a89285692b22cbc96117aa69550b55242564842b4a911d2925e844d1d1543288e9aa448444d54fd69035489424568b50da474d14bc34c27454aa62dc5a9392be4b44d4a6a422b288821aa68a695a2e5532aa21a8b8d12924489f8be13518f5346d16d21a5b88eb061bc2428b91d08995aa985515311128cd508995a16e6a8a9a2e4991225626aa4abe0892da4751729a0da21a6a8a695aa989592157c875a41b492889036a4a9a84349faa613554d2111123a4096b0892f54d12d08e90d54c8922226e50d4104e91257c5f0bd4fc54c8e9112862f4d55a4ab12116d2f49f842490a7e27e8691725a4755302b4852a62748910d19454d3f0ac94b54cd55a42249684fc8954c2054d1172f454c8b91d345b31591174fc6a94d161042a7e8d94d43422e524894758f143086a4a4ad3f25a4742254d13f4456b30c1114946d1553544fc4949a92b1b4b0a9a17225a4745e8d5224b69490d54fd690b497a4b4b68ad16a474d14bdd90d510d242a68b70bd17cac8369210d528a274908a10ab4253f4d421a9a89688e8a98849aa869214d42a68e8aca1a8b9121562f8485355356905ea422b2b4a2215245cb694d2922f417a448a4a2e2a436852489584b694d5a41aa4492123a17cd14bc3509fa2229a908ac935434534434b715a1265c8d12aa5248912127e2f88e8df153153474a096e2a68886f12b26e15aac927242444a1a2e2561425b96d534434369092223553f14917c4ac2f54957d6911126a2229285e892a425842aeb5a1aa6826ea0858a6a444890891549f88491d2ca2f4889aab49561092429f849a1a1111b58325a3068e890a2e0ad11b434890892f49f843488aa66aad22863544345ea9a2929f89f921345b309091d2249f8969492aa86b1e21a24a4ad3f25a4742254d0bd4456b30c4248e91124a0618be849114fc23a4483e9094fd6111111323a44aaa27e4745f88d24a2d549054d114fc8e88b92b242b48d12e52f12127e5642744fcbd08ba7e6aa6a2d624245c4dd0d1564493f0be28a4742424486d4d5535a42fc2d5214445145b52526a1092422a4892da1125cad22dc2f54d06a91268a5e1ab7a2222f69f810d1b484a4a9f91d25ab5843449c4354b45c5056b2249fad20be27e9092b25a1374349f896a2eb4844a3aa988e8224d992d5a4ac9251595342251114660c8990e1611a6448a3306494b712d23a0da9285ea9a344c34bdaf1172d61431674751713557c8910d53446c3551728621a24a5ea9a2fe9f8a6ad66185251d135534514236274894d4a489aa5a47446a1aa98c192117e242a684497a8885b52103695a3553f0d52a41aa2268e84ea92448474891b4a6ad20d54fcd14bda1)
(k 10 21 0x5045244dc435251b49c9212868b82f89092b2244adaf222a686f06d21a5b84345048e92d2424491145c2f95f29a08927e07e8882254b4744fc5722e4985848e975224a296e0b723a4d48b91221a9f8c635e16e1d48922e4fc45c8891d0be6a90ea9ad2036a6a47488aa62dc4d45e9115ac49450c51a22112a0868d2b1114956b4fc4d444496a1a4d48e91135421c65153214379122865ad3f1112825b95f5a4ab0bd0bd1aa4488885c836a4a908d54fc11224a9f949444a0909089475af13f3441aa4944951716e5348eaca29a17cbd09f9aa494930d54b50d30c0bd26a1d42751d524328d513f2b5692da2daa6817c89a3a1aa8894d2e414526a848be5b4ae8ad16a4e49686d23a6886bc28a50c6aad64d489a7e4746d4952f0d51be1aa2861469b92145c2fa7e2564854d0de2dc1612dc95aa62b24851713f2562f88891d141256514ac91727e27e88aa6256b5ad2d785a8d51122223698f12b06d4956b0a9a1a1129083688e9125ea9a26a10d26e50d412222a68e9122d69f95f5a4ab10924a1522225e8a31aa2f85248e9121254453f6bc4fcd10bd06d22e9f8a685e9aab492d434c3090a4a16b242929492b22f2224a4a229f8474524bd1aa44ad224212b444b096d11a2225689d1129f91d0a9242b49721124d4aa9412724b49091d3452f6f445ca188916e44c3558323a5344745f10d1214fc9a94111117c4fd5f23a09a94160d2b27ea698613549426e51541286584a4886a6a2369fad224213524a49965434224bd53449424a9fa422424954d44423a4492545d5306a816ac08da2f52544422459d354244fc2565c8892725e4508da5854d017c4297a2b48927e0be2e48e9aab4a5e0582b445c68a3a4492511a4fc0da50848569524224ad05f1be45c5b8ad0da474d79a25e849465a7e0da27e5e92d30c17c54d3f0895342b49688d1b4ab15322e1b4b74344d49691723a4443699d0aca225684448e912d796d29a27e928594891532f49a92d1961969f97309693f21c51986869aa0c84348912121222409ba6abfa2e8d92b27216a524468d517a425252d69f89ca3a2dc1328681248927e5e89a95a044a1a8b91d1d428a8e9350c317c850a9a1a1b45149aa3a6aad224217aa697505f2fd110484ad2da5746d1122226a80ad2e46d1124ad21534354a90b09722b4d788ea925b4a6ad21aa4fcd14bc22410d46d351265248493929a4953f12d2728e8b70990492f44fcad09fa1a474750a2a3a4d43690a1594344d51d25a6aad214d2fc90a220892225249091d5a425645a9a978321612240d34d517045d211b4a695f4953f0bd21a8e81328692d1b445c5891d224af82250d23a3a88e9350be4284d4849121128e9aab486a856a7e242a68bd4441112d4c88a9142354b09491b46888923a0d5224224d1292474b694d5a52f02da1090aa621a24217d2529a22e1968695f24a3542f91312512524d534d53f16e10d2242a69aa7e27e2f8b114d2226aad224e4e42f45f14545c68a3a2420a9242b48d114634c8991217c50c9a9210bd1aa2225b46d4953f4bc35)))))))))))
(k 9 22 0x132a6a625e45c949049c772ba8b8568564b5574954944d4d1037a4a22e498d327624a15e8da6a32c568ac8ad12a5e4a6898912608ac96a5e85494d1492bc5a93a1493048badeb48c134c9c89924a5244492a25c9a8a307706d2dcaf11b0b913146cd31962a616546d4913a60857a6a494bd04d8148ee4e43292a262928972c2224a905781ecad95e2ac992745488b91e28c568b73441ac152328508d12dc9084c81fc6d2dc954c4274688a90994855b068ab6264548720e62dc0f6689491522f53104c96e9089616e6094d2d51d09c9a22a42a5350de2f4498953546e85e83d92609321461854d57254aa8468c312647561046a822d6bca4a04da6230d2545cc108524c6e8833043c92d12215e374a9226292619612dc126608c32740fe9d8c306f26a5345b95e6586594d2ae57c731792b405e8e63d8c10c160caf04694127e2598654c304186609535945691d2ea4d4b710e30655a36041841af23f92d2e61262d96e1ec2a64997e6a86a86a86091355c3054d4ec3051d0378ca3549914146c9a8b5861a3a5649a8ab4945692e054a4a474969171b424c8d15a274428752b24d4689462764c45d52726e61449c568b71591124fc8555c14e152498b7214262ab92a608488c113f2554d06e95227610a9892123a5042299906b254a49825645186595a53565016eb595945d312b65344dda52828d82a53127e1522dcc113f2a66e8a9a925344c51d15a17e5ca4a10a274584cb0f62b44882b24995246c448b94fc9385c95953496a6a69a1a23a2f41263444ea6a0c346c4c8a3474970bd5a44bc02b96a92a6a32ca497a9f8ba8a922456830c16a4b8d332e5e89b17e17a8da6a4745692153426a5a8892ba12e3451d12a2b44d55529a6a82bc498c28a3112618be9a62dd354345944fd5526a27e6a8a150509))))))))
(br 103
(k 0 0 0x0)
(br 111
(br 106
(br 133
(k 9 21 0x2221394452f17e5d4a894b1912d220448a1214266895095264142156b393d444ad89914507359ca8a122b69d94b0ab50cc717209da52508498950bd22c254c30bd274a92b22642545e8aaa22848b4a8618644422cbd0f61cc254831561ac4bcbb2e5350891224ecbf95b12f68c445670b92a42f49d0b3a5a444c712f08358c5cca797a4b49393b0bd1024ec508638de18eb595950c1442646327650c4554f4d4286558b70ba25a438e64587b12d12a10e2ce96a865cc4ed3d0833269789397e1064cd112ecd114d05c8d15f4425350cd2dc214c90988c74f49ca22398a69522122a42441c4b534463013a2ea62be853a6a2944c8a112d3244c48a89714a4e551068a6254898a12a1814aaf9112e4648b29a29984f4276438a698821844a6268852a7227a648368a71090ab3444e5552f49e8c513d3242ac2ac8892a21c21ca70d65ccb913117227a5596e3982e42949c85d4f4530e256c4a84f49716727a55894a9a2dc7354c3245493d1310bd3442122a5634bcab18c13a1422e8c910c5b8b92225f916157276534b90e60434b4399114c4a984eca88b4a5aa193922225a4453315154cd10b94a45cc22543424bb0294978bf4e4359721295a4c913d18a8885ca120b192a9e97512d13b12a9e89ea22116978459422f4b909d1524450902d4bb0d65c92f17a4a425a9ea22b388897e98812f2e4a509a25c4e85c942458c717e2f4444c9454c34ac4a40fe1dc952f65c94319206327a27495075644c33261ecb98a717698898b0a1dc25c814ac2555317556c22219a2fd094c42fd550bf26444452d31284112559725e898898a12126888444a92944247b15b3245d8989862b64254d31c1594c418d3558ca59933065cca19a28f82e48b1062a430cc711124cdd)
(br 137
(k 8 18 0x19227230c508126869166492d18e2665ea5e1424b45e8c923e5484f53126647ca98c918eac84c52b192564a9a7658445422ca74f53b25e598c313b2ec61c5da72166b18c92e49689d2669a831d1526615262a821721728fa3a2622cc9a95b27a57c1169888aa3a9d88eaa61664549da8222a10698846ab24b422422d310852625b92d28c504631152623785044f4969763793b0891728a84694e4cc3196613a18e2b2bb83ba7a5d93308931425a4394608b28c2cc9d455394bcd103456528217a0b72cc55cbb344618505153157105985e9768aace9793312647519021a5984c8409310d65489d24c314d117e2e45189892d2ae438a756d2f0f630d09)
(k 10 24 0xae888a118317a4456916d53444451a622222f59708b1424c484836a221422e4a921a55c58cbd56c445331190ae9122f51111715125e448a12ae17528d110afa229993534450c94856ca327a889332ae5ca2a22222231c1a22e4489469d9574546b25a18314527a2a298a52068aea5451127a2645e8954ec9991250c9aa3e11732446468a2a1b45e8950d14d423250a5247c4c4a91294cc8493a1a231c4d464a7a4b45e89523e17a13563cb58952842ca8aa864b44d51f13d232504a8a76b188484b9a231850d3b25247d830948d128a9aa661154bc16e45a7a087344a8a663344e48492a31d1129c2762a41163d852857d314d4ab13b2341563096e534294992e44b53929c2dd410a702ca224d5892ba2dc468970972222764444b91222237888a5e2228b8294558a722cb72e43a83c8888d60630bc6714e548379320de2a49d4a413157ca71311eca986f0b494e9a91734428c27a9d91219a1125b83c8de25e13cab2e44a4668a345c1e44f53b0af8de978bd26a45cd10518972e4224ab1ac142545111291e4751312724d49d03446f1729782849494e5ba328a82dd3b13a2642a4ab26a0891ed312724642244ec4ecb75d4379a14451f0cd17e52c9d94327205ba2e509114642849aa3e254a995252cbd9712ce4e44ed5d11514e9592f26a9e8c2aaa3744a50d0558932ee4ed114c42b28c8bf2640a89564b55f096539530a74544653b1194bc2a25ba2e252256888de0b72764493547c4ec7f2e460c57c889562b24c49a88aa329d89d04e956a988697726a156284b74bc28c4e93b45cd14cc10d1725b91126a157444a74a5092cc6284e97512247c27456c8911f4c4599a20988810da3144992926aba8bd14e664528aa254598a9444444444a9895544b90b326e4a4528dd3122525c88b8dd44459d3116b4652d0b32d21728f9410ca50c949310bd2224b42244e91a47c2cc2348e912a89391391335749aa620994c49a91511a1355451f272329a21721165589e9332529695214d1462cd174642a245cb909791d544155311315649c9a22a41729a97122e4bd2d08116622a2e2969a28c82cd192a645c9d2d46ea764242cc2a4629311ba12a2a6458dd152448b31314b51113210c4bc548bf4642a29d85d4519533069da6a25a8b828d174644ec97aae47c29454d2f1522ac4a8bf0b317e1564a8a928c25a558a912d45d334441cc45cb308722e519334a4b90978de0a62cca926a3744a89127428c28c4e53516e8a85c85ea5e988988e64cc13d4ec4b4ab25e9888b444a980aa5b93b0b727a9692f44437ab62624bc28d112cc2da56c56d513163d89a8b75143689695111116e24440895504a29392242229da2a22a93a2e6884b4222558b7224a313150c2ca51a2e25a56c67cad956a98378ab05195647c379734c45f01721dd5b4444c8811655a4a32525cc9a8f62222fc31966375094acbb1092624f4a089c854aa6152989430bd2e464a7659c5549e94329a08b4ec339792a227484a621928a82e53b52d351313748c86ea2e43445c8a8a59191724ed292722849e8c9222254a189c859a228f8dd0a921a445314cc46422225e4f53b15227a96972424bb0e217299822a2945190d2125c9762852904c8a90de424bb1421114c47117c2965ca3e176454998548b6a32948269920be2a53d2741315444091108f972529092ec951ba15212e848c909ea625a4a692a4544444b4a506b1769782b86b4ec25236a9a079294949110d621c64a2e0d629e434a345425e9d98f2e64b5692e42744bca914a38851895374c54acc3)))
(br 100
(br 110
(k 7 22 0xa582b4444c30ad2dc4492914e3648b1021b24a54b4ac97830c9b4bc958772a61ac3993b12f2b43d84f4a722ca5a1611522cb910e6380d69e8c654822d2b28c565370d94340ee494a188126e1cc61a924ac3650d222545331150a14ac998c50c336486a260f24ac22d3d19a21d17035952284399590a92940a715ca928c27a11236485a5625240ac245c5095a14b27a50ca791528cc30d944ccb)
(br 133
(k 10 19 0x2cab492d224314ac92e5dc79031c9752468a7a4d429ca181c45854913b444c71223c86f2ee18a5489c97a4d4a5025cc32864e8ad8638ad29449c94855a8a22c24cad22425cc51a2388215491693446289a0639422a49701746392e50a922ac3287127a3443b1725f824cad0a54f43e8b909b17a448d33342ac31ca71722b44d8cb18613534c31cc34bc29c712c227a22c94a5e1ac4bc4318e32c4d88b92f4449694917a45ca7ac65147315d28a26d532255b0ad94a6681f55b0ee3445cd2f0d6334318f609d18e9e82ad3d56c6686b25c26c514a49350ea3452f0a29652244285c92e14228a4291610a689351529e8548538c34bcc50505431a69e8558f25444bc6289e27aba84a49aa7ab39111755844f4cd295690284558860cc358a514918c5cad256c4bc529861ecbf045a2225203b29c2c6279561acd32e62725448898650d2f0ada2e31d4908b15b4f4544c31295b46594f286c184453d252b384e89c9722869e8bca5249ca788ba923c855826d6550c99822d4930c4449997256cbf0b9335154ac2d45c896850a7a424ad8912a45e82e5690a9ac2504a91532d2958549022442444997a3c8498292639265085e95a18a5489b17730c2a4958c65f864c558c724c998d61262a4cd15b1562b65a8b914229e14e53ccd0972fcbd12f27a18c4f55317e958d30d32b22fcd11ec292a887716950429ea48a913d0612f41943154430a30ab229297830d690d32b5410539610c259cc7151564958948ab2a45e8e214e194911e44cca1028aa1a7212eb280289731c1dd4f24c1266389d2ac0ee49a660c21c4a092b0f626c6309b2a4244c32fc4f4308912b22e45f830c3ba82388558d312225c458bd2845d0710ab2c65089aa8234c26cd9334a509e9a22a25e8cb1b24e424c8ba9219b5049c94922e53c4f09383ba5631d491493446c8284930e2286458a198e344a08850852445c87b2f4bf049a8a4e431d4133450c978a08e2544b895726653d5945525)
(k 10 21 0x2f417a8a91f5248c88f98e42417e5e81ecbd44c2ac4ecd922c2f51908f9866384b84b8cb2f4810d914a2f43112f15d47c89a9a19631c6111315a9d9352be1ecab8cb1a630c55967525155442f432d1524a4642265eb021514553512e388a6849ad229c44ac20970528c2a494d18e19644c8147c998d92a4544a69690d944c999151332769ba820c1847c9d44c6293325e574a983d9129d9461bc5b89b15668852d370a1137454b714d4644549b93629456c7b0b714a9289aa3e16e17a08a942398a32662944b93a16c35851a3e1cf142518b78e618c2a645a3e4341cc8f8632f454d332242d69994e55a560c547c998b929e18e9d93d23249427410e25e29ea4a9a4e9420534a92844893a13a8689a1023f8a49b29584346d125266549690be23e9d87b18ebb8364958c51e49e8b90ad08b3145c92547c508bf21a52831d3b0a30bf60c4952f4ac86850a668a9860bd52c54863d4b266498459462763d81e4a9052a9612e5185f4ac9a87b08b43428d1514b1acc332c4bc3b84484394a508cb1250ad2248c812a562e46287b2249287513a24c8ca5e12f4ad670a11566697a2ee25a9785e92d0ee53d5f1260ee4acb713330c3d82248104e8ee1564984497aad8ad8568ea3689b8448eab48aea4a0ee2f4c508b0ad9265692b13630ca554d0d052aa614d30c5ba5619a5e87b1774ed3504e97a4bc5085096e30c4993b13b1dc10e1445584daca30cb3a56434338932b245a2a69a520d30cb1292769593a9a894a8a21404b1a4cb31416a9e95128a1961965198a1964981464ccab18a95ab625656c17a4b4750ad32d7515b0bd4ac4d96a1964cc2f865ab6a2a5210a0bd51486a52b491218a584ac93d21213a4cca112b4a4a19862560d35250d10d06d28ccb0a90cb09b08b1f492986292545730c3065916a88772e422c3b9224e8699122853d030c79146544cb2864940cbae24594d30d2b2b624a4ec9583750413d4dc8b2de4cc9c92521a6998a1594cc518b6a5658ca982b4498cb2f41fc499166984accb30c0931e4126c98ee174cb2c62f4a987f0c534d254a4a50508a54dc619251192242b4cb36426c65850cd318e23c2929d9464cc4d95b0a332c68a6e0d34ec9e8504d325ea195b2ac136a198602dc5594634e61aea64456c61a7a3354913b4bc29a9d86193b25e3143f9421dd39046a929484a4ab11e31c9c94917e5e828c691862f4cb4ac32ca081dc26ca327a6995b07132d492563444aca497a5650d4551708a95b14ec18bd1260ab0ab146ad9690d353422c3b14d2d256c4b1361263daa645412622a25aad9a22f4d30689a63c8cd0d69d8368a917a998974dca786393330c27630d4d0c34cd190c31191152669ea2e2ac5e9960999720d247c4f4a725e54c3e9a231c5495631422a5594a00c4a522412e4497a4cc54956315851491424bc68ad217e4f4548549422dc8c8b913d54c2251718aa6817e252c1851836b068a8b184548528d5b224538972ac3587f18a26c8b05594d0ab56c5b8d14f499853a5225e628770c514a8b810a2948b4bcb288b91a8a80b74a52f2248f87f2f4d306288d45c45d412ca1eccb11f2d246425214a5c9690760fe658970e23068f91607f15360c8b45cc518e364c34ad11)))
(br 97
(k 10 28 0x65811694a165a49c90928208142c4a49d10b2e465943276252a5a6245c899522164c46589492f01424592d4e4a545c98852894a2e5488b92a5c8659315041294c48b96530a858954240865c90917e204978534a3102369170285af2e440897a1222ca90810a12545f845a522a4a51390a31751464a84594a5c84a8b9244285290294b94bc8145411e4a891037aa222c5197219c2952d0a52642e4a909e97254d090871529492e88a560a52a50d0628a885298a17e8aa565c895a8222aa1834d2922a928a785f8bea9a14a3f862a2a9592513552c4acba8b88f231e4ac8a88b29a5f8b5859d4f4d462410e9ab22958b5b5a0958ca554a484524a454bf05125575092a6aa5812ca69352fca527410a29825c3b11629243a6a2952f02ea4090e9594b3142f69a98e9888a85f94a2562565f89aa4a4e8b398a18a978a48488a549410eb389997e17e958cb25e2d5312a4043a565c97e13c318c747d29062a6217e928ad5050b09285c8628b923e4a4a596d24a508ab5a4c989286452b274558a92e217240b0a534568428b918a4b8bb1161fc47a5613c25e958f22ce2e46290e0ba2545749584198a978979733224ac93a6a3282a4ae89909d2e46552cba824c5f12a5684e8548ad1632e64ea6a1066289a8b9083172b585709d23c2b47f156a489489d24cbf4c50b0f62cd09025c5d02e52b4c44ad4d0da4548731422a95825654c2f8e61c44ac8b2844198a194950950b9a5e85926276ac822d4f2665ecab92f10b2525bc398c508723d2b02e454a564cc7f0f645c5707f18422d5317b24c5597e0a608107302885e3f95926a4ecb928a31c5590b2542984c8caba81fc85a52172a99450c224c699331565fa3e2a24541794c49521245494aea2a42555912b31429976889132f422218a5097a18a548ad0bd2d42f5311114bc514978274b345c628aca969488b8315112d24c4bd2e48aa32098a162529d9532862fc4c894a3e44c55d1910b445490a92548491508ca9a11147ca90b394b25e548bfa3231d310b32544c5430a52629284c8b34244cc2045755126a4551f1351845a48593330a92852896a8657c9d94b18e17e8a84e95d2769493314931497a621334c4a993b25e465112e41396651f0ad17e8a8b998a464c588ca8a5046395344cbd4740a52e4b5a625bc5bca798314f5ac9a91531c534aca523062765c85c89716611e5bd830954c461d9f26665cc797316f55d3d09559cb589497e959530a909d1322d25c9661526288994a1712cd8522a232a686297d16f4ec17a4e8a52e42d621d4b1362fcac9571969485f8e60962e58f0a523c4ecc74c51d1421422d22845dc4e9724549705ca4a2eea595918a5284aa9a2522b22fc9714d52c12e5fa5625652a3e0870b92f54b1421425486b16f1320ea2f49594d14b4d41b4992824e961018911644b392b4a4bf0a916eac84a54b29e1722e8cb2940f2638b91521424e9612553142c07914a2fd2527aa5849a66234a693b45cd902052b2a65649d0294954ac63863a5285826c934cc06b09926c659312164aa2262862a2a29a4a488a321350989163488d1222849d222256858c52e44c426a95a964348c80a25289b4ad3d13a14a2543c91528408b4aca526289959364dd)
(br 94
(br 133
(k 10 26 0x56cd10cb18e5c8a99412e256c5b9351a6848d904398a22a56cd11525149482ac3990e50c658d31a25c8d914511225d0959c424888102b48ad4245151529a6984394a10958c338c61dc222aa8f630a172558a91a2538c71292125d8970b1a222a434d091a218d73055a12a1a5e0a529aa193303f9110ea3144794a344849a62a64b8a68689163186885c9161a2559111b28a8222448b622252821cd310cc1884ae625cb185b91654c25ab61ecbf0a7212156949111b2504454d13345243c8a192b4244c8a097124e2129aa8a2741432ad692221657d1092c64d4a198e2e22e221cd31092ac639723641a6138ab0118d311618d2b18e68c4b84b9062ec872ee2c65158f0ab57c3649718e23c448b52de1cc8706890e5d857cbb0fc22c2596f1e46598f1350a490e5c8a92ad4305c942424b78bb10634c31ae612e0fcaf8cb0c690e214a297610e558318ab5dc25a660f62ac5d90910658d2759c024cb715631d63176548274a964d292e62528494304390625cd917d2125bc950bb1432acd152c1e41cc6892921c418631851ec25c17258c890c0a86689062c69586884d4d150c5288630a888504d116728a8894318c2fa5c8b79424a4888e6558514570a194e5cae62ba0f2b9855a565bcb71430408e6294888870c64598e1352ac688b514a106534be8d15cc2aca9073444949761222de398bea861dc6388492e2dc4457364c0892922e645b2ea2825c9d15a1451dd932c631eb98635bc65cb9a221432223c88719556cc70a4b2e94926222222a2845845a525b8448951424d4ad9672ac0c6b79a20871849d1352562acb78832e4d34bc2749484e92924c0a6b7a9e514424770935ec424c704e94942463a5e252938498c716cb38424ad16a2a4638c64ac53c1325c89d5cc444932564a44ac2e48310924c4a46358c4784998e17209d21c4994507c478c750c8b0478d924c5b97728a9984248b18e18c7b0a19124d44884484589d3445d049a12509392521065493308b2e456d112ac51413a29e3f972a485152f4241671fcb597b53c4ea6a17d274479a22ba53cb3ab616e5d4448c502d84b2e44791616a318b79a225223c5c8b74252b34cbf10910914e5597d08932c2fe9a96725626a65a5236429c4089134414e689061354a4958d134c50c1dd3516f2869589718e364448cb2e425669895ac625254a8a66a620ca2842046594f2e419c50b0219629d510e20ad4bc1e4126a5ac60a158cb925e09d2a5931a6948c723a29e28629c53cd31565c8934d53109713a14b2a24b9311a65c85c4b915624c9897e9c8528b90b71440ee2fd311b49c8972440fe528970a79a6988a71063d86649715a4c54112f15d24cbe97108125e0776849310632c55850c9356c50c50c9363cbe92e126594be9222dc5f4a90910a4a6a312a78aeabe4bd630a78ae9429a94550c4d4d34c414ca7898a5ebba120ab2042e427429d350ea5584eade2725d858d3534d3103d9565b9a21292cad184e8b92143457718e24d1509d12e254c19670bea9e116568d121c6684d49496f1432e5310c613a1745b906454bf04e92a3984b87919a3d8c289731cd94945e4a690917225c4249589d972344a191d25a44865d71256424315110631a66899317622249884ae69882e54929425cd90459262721569892942412e439b20ad4a484aa62a66882ba499094a49c9832e650c6c820d492e4688a4aa63ca9605345592556d0914522222263929574525531534d4930ab18c0a6459522624a4d9053344224b913921224a49a862122725c8d91630b929a29455b6a172b98634c422431a2209d2e4a494521244445849a524b9062a60a5444988ad2ba9492b12b14d4a5091092a22b64ac3197b126988a5142a7898889344d32fc286848b90ea2944d54d11228a12694892a122e44ec5c9a629e65869a560a74ac5f956988558d95544c4d13351f)
(k 10 20 0xcd4eca987b0184b722c9d18a23c19a30a89a76102999531132669789da525984e90e09d34c2265d82e55157444c999a64c899ace8c84d5332ac45450d3b29615144d6f15654c4b93308fab263c9a8bf16e2626687b11f04ca7622a47c9d1eca985dcbb4bc99a265988a88a821d312ac4c9532ec2ec8f84e85da76184a98f64ccb30792323a89896e04096e8a8fe314d334444c99843a52548334b91566583142de98a2617c38a762b4928b313b2e4398831992764585d46152552c8fa520a8a4abb9792e659caa96928653444cb729e47d533644a4a9a1204ca32a887b2b61a25353312f4545282325054b2769990d2b64542ecd10b94a4b32124942d256ccb8274a10894241e4b92cc2cd334a454458c1ecb30ab524d109d4a42cc8b4541424a8999432325345490e4545284a9665d82e8848de62a5622a3148c84cc49a962a466a5219a8488e87b11a504498bb254cb03d83fa764345252b4548c893044a9a2cc52897a2a11512a2fcd14aca9893266a884dc3452b4548c97218128a4543fa564945344acb32ee8c82448954c2cd414a44ac9d8cb1164a48c8930b9534c51452ca12f30a21c892ec4a4930895dc4a54d18a849a614a464504b304396e2b626ea597e4596b0bf54c99852c4e88d24c6388750c2e44482a24ea968c84e9a2258545192b256d3b13b2b62547b365170a08cb4cc8e865ad61ecab8c5255171664545389322c54c54cd32ac4cd6b0f62a65d85cd4932d370315372920d14dcbb34c539154bc4c469aaa0a4a6e5ba9e2f61a64ccb90b9364628bb0a72b64cc5d92a1a6328998bb22a4082e4b7ab6558b998e0f69485d9294bc112658b31561a26995108d5645652925e25e6285988b8c72f64c4a4a5e454949769ba7619a0b3176a9a6632c34c2b847531172668449561a232c4c8a717253c7b0cb2542dc1ec4f2ed3b1532b243814225222cb734c62aa65fa3e05596625c65a66334a28c51491334bc949913063342ed171b23153b13359c5fa320ab1151b258d3b14145cb392a0f621c5b83644a55f66c8496645c6999a15616634dad0b32dc8b89d8b585999a21d492aaba8af99b59c8d14162445c5997e0792520894a55b2cc2b87504c97eb785083394e34c2b8974dc6385bc2951534c53894b064244dc988d11574a49a94158c504aa9191d4ab129166112294872e62a24a9760b934cc54bc2942da978a556c14aa4a5210918d1f2ce11f24e5597e2ce3f82fc8917699834c8718e23c8b8b712e2fcc50bb12a1492764aa3e34499966335534ad11))
(k 10 22 0x2564944d5310c7131054a56b18932a627a638b192b2a68f92a13d18e2629a92a54c4d01e45492a958ca1523ea2218e2b529054c979262628491531c4c4a9284256999592124e45488311f34ca19532e424d1709593928288888aca2e42655912d0a4a565051112d56416a959a6ad89cb0a4d44e49a82fd3552458d5145445543045422a35ac654c99a225944c9694ac225412b29e91d15b5dc4552508f8419429a87532612f5248f95b27a6993304091d5d4a592f27a4cd3b0509695bc990954b42644cd2d0d34d4be9615644ec4d4a108aa925fc285272042652d5043343353303a92a4d49d94931c5d89589a8ac84d5f44087558c4bc8311e5a85a8952b6d18449a688a62688605150b482353d21a44896869a2a3d844966a08348a497652d35133474d10d324c4e88a90931452c56cb30c595b52c8b092a9609d0692a23c8a12941269d93212646a7a28224cb199a2b622c5997e9b82cd691375351911927a5649d9731ecd912b14a22c8481564a93b18a4cc969492e4528a116a9888f8928ad91212b4ec96a62a0898a2a2625c8144812720e614245420d612044ca62172106558f654d350b9276454939572962e2999252a68e9a213245c45ccd4a40f2929732c656cab81e52914a0328f2529556449c82049b10e1722749cab665cad86211c9c9160f249a4a0c88f2989352ca4e47b112a584484dab29d84a45ca624c4ad97129a3c881644bd86452956422d390315314a4ad94d2b22249c9064d51f0498f209494a3c9062e826694a4a0488da628ad4c4505531726682451f08e93a47cad852c93136645294c44c4892fc04ca624596d2fd2b3650b08105991922e4890910b2a4cd0a7216133254458378e628cc515207f11f1e48c922598a14ac0a72cc91262698408d322e42c4c8a114a256548a30a72ac449721421062844bc50a561ac224b90ea22cd30428ea5989792a13734c34d311151332ac2125593131e5845ca7a27ac18598b7897a2a69a769594e096946958832660ab26e20d5b12d4cc69a620e6b482a8d3454bb12b05d946558b30792569985246683b88b28d3b256034912518539565c9a68f8998732566285d811295976ad8d30bb044a924d52b0a4ab61461e4b327a334d31693151f54c4e44f48909dab61562e51508922a264438e6958264b91270e64ccab0995cc102429a698a166885989b9632769e8bba622ea8c89886509b3445d519083204a98b93344dc6889ba7aac89890e6ca2244cb714d0256b1952458194a92cd2913308b2642187b06914c4197246429c4c89316a22d110409422644590d12a6984ccb326c2761d44ca52564ae9110a74d44a488a7a4544ecd321a5aca994b28c274275351263151303a88592f31cad9374444a4b32a645ca59430b34cc86812d1ecb328621c3194e2444489d18a28c18c59996958204a312642c28d312664e44c4b32a42ccd302d98a8984b8c509598a9893322e21c5691319a2e4d9294dd)))))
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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1.H3 := by
  intro c p hlo hhi w0 w1 w2 w3 w4 w5 hr hb hs h3 h16
  have h1 : 108 ≤ p := hlo
  have h2 : p ≤ 108 := hhi
  have hc : p = 107 + 1 := by omega
  subst hc
  exact one_case (by decide) closed107 (fact_or (redAt hr) (redAt w5)) (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt hb) (blueAt w0)) (blueAt w1)) (blueAt w2)) (blueAt w3)) (blueAt w4)) hs h3 h16

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1.H3 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H3.result
