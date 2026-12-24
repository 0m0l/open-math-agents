import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H1_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R2.H4.R1.H4.R1.H1.R1.H4.R1.H3`: the innermost unequal reflection pair
is p = 106, the pairs inside p are folded, and 6 more cell(s) are fixed.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
The reflection step (`foldM`) reverses every lane.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H1_R1_H4_R1_H3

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
theorem closed105 : ClosedState 106 238 ((Nat.lor (Nat.shiftLeft 1 105) (Nat.shiftLeft 1 101)), (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 132) (Nat.shiftLeft 1 107)) (Nat.shiftLeft 1 117)) (Nat.shiftLeft 1 115)) (Nat.shiftLeft 1 113)) (Nat.shiftLeft 1 133))) :=
(br 118
(br 102
(k 7 26 0x9085291f2561668c84ed230ee1f48b9262ba6e51417a15e4f9171474a439848a762944e9534644692d04dc9f2c69188c91e11948d330e6274a294b2a68a821d192525dca98810c623449a5609197a8c96b306534af93b25254c8ba6249c9785e88d47c07b13e26d3751c8f92b2a6514b123a508991d23446091b)
(br 134
(br 142
(br 116
(k 1 1 0x139)
(br 108
(k 6 13 0x7b0ad2424f87312f3245a85990e15f4fc9896207b4bc9b15f09e87757ca9843ae62b53f12e26c9895627a11130e9eabe27a9a9492fe5dc2ee43821cb165c93a7e4c48f82fc8708760c989214bd23)
(br 100
(k 8 17 0x11b097a36ae9450b149c48d752d41625053f12a4cc46caca622664d8be84388b89b57c9b8ac93d25d1b23e0be25c4ccb31372ec45a5e162055ab6588f625d2724424c5988d1362b42c425c5f1566287b24a30a720af2d4939491b44e49f8999852ca4d52f24a11b574b49235d44e55928a2a64ec50989252252ba92f0b4b025153f0ad25c91a4e09ca3252456a4e46c9896a4e89885592e5ac49ca289390e9784392f2ae5f4a095f12f4fc314b304b9668d9314ec165184ad055a4ec496109125c5846d0975d5230ab15e272328208493141946287d2b45504d8874dc12e2e89eac21dc9109c962c388d88da76ab8a18b118a4cc4ecbb15a9392a15a15b4e53f2c24dc2369ca621b45996a908e5)
(k 8 18 0x9392113eb4856946348a988d8874bd590691272b45cc4ed490592b44a824c4b8ca4ea4213a8c86d10a4c409da6697975464908a99175646448b82ca422cc98a925a94215a242464a106914245c444a51565a9020d616a4389d15628cba8ad4e47284889cab22d45d8184a8a92654564ab07b4e52715f031d2f2b2af93d2828d923292988938294628b50e255d2713f4bd4926206d1832d5490b528246d791110c2af8d212f27629434a4e1c8bb093a764cc5a856d3b1564dd3f26226e2764bcc746d3948415f4e51b1274843684c4909274e53f0592949189c86bc3b92521d2710a4c48ba92248ba8b50da0bb2d654d3922e49c9fa6610a918a51490274614cd5328224e9f8a9a72ae88b8bb04389127a91821c932a62ec5fa7e0ca8888894a266ab82d45f2e245c9ea7293aa28c96224231529))))
(br 147
(br 72
(br 145
(k 7 14 0x16b129136514a5a222e29e92f0b898298843850cc11454448d13e59497a42262444b11512ea2aa5c4b511125e5292115a14a508bd4644c4608a189325e90860a52648514b127a4bcd90b394b1534a4978b515ab5856a322a25d4b1169232bf84bc4fad610eb492948533)
(br 139
(k 7 15 0x179060a9650ca88554714cc72a520d6a66608e51a45a44cc518bb3053916f0c515a5cd29136508aa9732a652c9dab20bd444728b546426c8c93d4c44e46089c8c14f454d590c117c25e4da6252c2a698a321b4c91550c94cc5294b30a2aaac856a324c4b1)
(k 8 18 0x11952c6b0589351ac6d11e10c2c54313e15a4f55b12611e14626647c64a962545893e1564d8b883ca523d888a322b40e51e51111128c2f4b12660f2649262b627218252c9b27c4983046c93e24d2915a9aaa62322421a4c92720873045091a23ea985155b0aaaae252bc9431926095924a2ee21d3913d544484a113f30a56d191ec4e42952124c0ba69c2706391a1f9770b791a52c8c90e8882724989cab64cc9e90e02fa22438c15e421ca51391826482ea8890e8c8ab09fa4225420c4a94a15518a9c98212a6484fc888968c8aa8854d47b2c53b06091e2ec4984e8a50528ca4644e55b2c49884e465069614c51213044646ca7a2325e90e10e1ec5e4a51b23a84d8c91192f45d8ad4a44c48c81e5112b4648889463644d88c87292621c4d9424b81049497517a1b29e90e1628c82764990e1ec728b5142304458bb20c2948f15a3183884e9822944389997a1b46c8b1052d2919498894b0a2f4c527d2f)))
(br 108
(k 6 13 0x182cb8aa8d62ec2c45f85a8ea0ee6484f95a1ad230919632e666c65d7721ca494323e558438e620c2ac6543a8ab27d53)
(br 100
(k 8 18 0x4b82a8508b121c4d4568a15d4b28a6a4a4c4c14cc3044913f16c2045895e1562721f422e4d86e48c1552923212a98a66262248ac95e26248c5b0ad13609b4bcc15a49d14d182368438a68f204dae64dcb125e4f4c108725c644af169058aa64eca185da5e6082e612a76ad93f09d8f657897a46a48a593d09b2a648da94c45cc4f4c11b5450b10b14bc24c4ec588931ec9b13b2b43049f1762765592908b10e27a13a4da8a2ca979432ea10e4aa4628a13b534abaca5782e6ac95e5ac9798a908e50a595323e24d4d08708b049a9a3687112a10e558512c4a989b4ec11e148c54bc2324c46d45c2bc5249b09b4c465c9e8aea3258826d5b2661b456caf4852311709d1331395bc9b09c88b26c2a8e211e9890e2de398ad304b5)
(br 96
(br 164
(k 8 21 0x3c92e3d8bb0ae5684f45f92e17c4d8348ab12e27622c3189484da226392f1e42484b93345cad11e528870870ad4cca582c48b93311e25cbe9531762d53915a484314588bd1212ec7b4ec21c5286b17e10e2fcb1176978908b10a28c716a23ca18ae10c8f9534e4359561362fc97a462c84593309745c43888a4633821d3329617e5d82f452a660f65da5e58c21c235330a28f65d89ea3e9d88b83d94d4cc1ec5548723e9d88baa6589060a52e2948b10b25345584bd3321c10e8896f1460829985fa628b821d2f2a69c85d80daca94aa98771561762524c53315610c5c54b13350d1702ba6691851454ca5194989352c47915325e50c52d170861391628b8ad2965fcb18a314a4853323e1912c4bbade2662c4bf1a49f)
(k 8 26 0x4c43d8948b88694cca286d27c58816a2b9620e22fc9088527d390592ac2345e42e68b91b4e48883b8ad4a49086d27c27c9c9563c84ed3302c9315a49982845fa6628d290b12529093e1211646b42e6d0a2e28c478b9a5e4dc2749788d5a498a6646c5a4aa96318e5dc8d9435bc05cc7d0ce2c8510f29d8852423144693f26e5893d16a28ca189f56c35828a286639252d22c8ae5349493d0d645cab4e4870ab10e10e418bb1cc27c2d24f8bb063af2568f22aa2e220ca30a32b45d8a10ad2e2ab85c45f9429982b98e94851462cbf25e3cafe2a256c5d8544795e56303c83ca2e4bc55ad22c80ad1e56948c9d83d8bb4a40f2bcac69085c4bb0998164bb5a4bf1294f49f4c4a5))
(k 8 22 0x51850c2ba9182525e2194a5d44ed2509724c5589189484ba46908af12f54c5189322e2ad152b41e4578870f415c8aa8a0ad043484a52622bc8889215e17a21c55a322ec989292422349d0da21423e24c7508308712625ea291f1361b441a2254d950ca9265d807a621262ed210522b4b504f82c95a9087910e4c45a98a3942a645c2f52316a9884d84fca697690a922420834ed4922ab195509f149294ad15324622ea4aa229609b976528874ec559312aaac825eb989da7e9093522e554a9a720932b448c9f049a765d8a297326e17e17e528bb554165630bf2e646c9093e2b49d09f15a34821d3f26248c0dc8ca3caaa5284186558cb5043a7e0f23da728883285d933544c68ad11b254246c494d0a52b5211a51e42ec5290a0a55755504a882ba89f94d1562664bc9fa462bd1505da2e14a2224388524c579231565a83d9550d22aa11b4c4b517d39464b1)))))
(br 152
(br 77
(k 8 26 0x22e2ba588998584b105348b9262ac438712d4c2a465955d0e66484290614a2d222e494b094d5c458cbd232998c927c4ec9ba5e17145d5709f0c924a2c6325212ee91a962d24644894b54454c4cd372a258cad93b2965d8a58b59171173245892529a99a8a15b2d42fc438a323233a5885a92a8b85e90a44492a721692f430450a9631c26660a2e2ad1509285288a8f2ac86945122a9c88a8d25896914544416927c5d8ab1e454427a8ba8a45455a7260829454cbb2c488a3212212645c1262c8ab10e4443685d8e22847914a588588d20d26096a272276908468469824942ec9107d285450a105d8b24e52527423c5d9252f427c4e87925431a2ecc12c24943c8954d42544e4792d4c946c7289b861c9f17e2d5230b11ec60c5889b9769784dcc91ca27cab99b2acd9)
(k 8 20 0x9e4396225c6080be455174cc2c660ac217e9091109d2428c93e18222e2328d96227e45cbf2ec728998888c146c908e515908b95929616297a3625e90820ad29c9290e544450857c9da360bc949332ae0e6338970b125e565171ca6486486486493e2725591146c5a4a8a2e2d24a49094b26a504c114c58c0c55743d22e0a64b97732494a461cd123684410a15a42c58b11a20c3b9b2b082de91b164e410e24cb50f6418a5a6645c10a5a891aa216a5945d8a548445c97a72444b11ca8c9220bb46cb481695842e9453251b11b192314c10b081d8bd48cc94cc912b22c62a248491464948e51191674bd39046539244c296518a1f4c089f182515110588da6ca7a14348416252c59d2132494ac24f49f8bf22a2669c88b8c92964fca69392428c91113916a2ae27a22a8c8835c44649ea720a096754c9f2ecb10c51611174e4b508bac2a2891a420411649d23264a36364af))
(br 157
(br 114
(k 1 0 0x0)
(br 144
(k 8 18 0x1675341ec4a4ab1626088715b0409824b85888319243a5e1dc2ac324871261b51b12525e46c5da6e2360888f62fcab88d2b4a10832d412917e9795a46c9b9570ce21c4a4913042449791f0874dcb10978de0f63043046f25c339762964dce929414a4a5110f225ea4848a3220c9c847c949492ac12e2ac15c7b16256963294419823a4c70a295a11a5a8951620f22822cea495f09309ebc95a4647494a17959d7f06112e9f82a93712e64a4611b192999370f609e8c6648ad26e31d230998f61192945727e8f8162919222b6649572acaf)
(k 8 22 0x21cc15e45048c9620c095d2a25bcc196727a568833044d8b11112ec16248a32284a503ea224646904e8b12321422c4b52955914128a6485587722e5bc0de21cc10572ac970c94653908d1192ac43821d453025d44e99222217d390ac8f24e5172bc2bc29463d232b64fd5107b4e40eea4856c9b2ae21c8d8b34e45a84da2e464c909ca5e9480c959ca28770c925c638bf5241732c4ab8c735aca859c92b4255d5311a56d392a24d84d86495527210e5fa5e9498209190e2fc2d46f14a4949f95759c2c4c73a533)))
(k 8 22 0x2720d64cd171624fc3d86493348c4e4649561252ce6484b89f2844fcb148454c57c99a3e748908a14544842acad10a5045fc2b523043a5e25e524bb8f254c48c6904ba46c485da7e88821d2f5e403158546c338bb2b4792c22fd413041e4558b55641066095126e48cb494945448c10e60923484929d212f3051716703a5373046396724a5456909b982a48748e22848ba6639446c9089782d46b05e8d62c8c28ad1e41c53d46c72a222464bc5a9d2282bc9222b204fabe4bc2b4844bcbb2662a2748a690a2b248ca08c70c7524a9a2a26e8b962528d9)))))
(br 136
(br 142
(k 8 24 0x12b3140fe588589227488d1320652444c89d3642ac498bf1cc508e50bb16228c5587522a6884847d09124a918ab13e568b509f1622ac9d8931423a4728ad9313444c4b50c728e49d2326c0ee454e918a364688ad2bc27e484525152c425cd105f47f1be5893712e26e688b54ac126748d117e56c519471562d491a4e4bc8d868850c650d1454a28a28fa5884f97e2cc554b53644847294243824e3292115a589892f2494408912824b49e849ce924ab48a394306d4942c92b2626c8928ad264728b50e93145086386c92e2bc518558da4dc514938d92aa4e86392f24e46c2c94513a4dd590d91a43649925a68874a92464a5)
(br 147
(br 81
(k 1 0 0x0)
(br 87
(k 6 21 0x2c4294aa828ea28ca12263962c28c284fa5a62852c8914c615bb15565c10e23c9494513aa38ee13a2445a93126c2044e941058912528c547c2d49284e94a8c8589192ec6c8bf1a22b4918ab)
(br 95
(k 4 11 0x274638632a64eca387322e1ec498a5)
(br 59
(k 6 26 0x23418e4dc4694524c464a192551c9d0fa19c458bb2c43c92d24211a488d93a4728c50629764f8c1043a8e3946287d2ac27cad0871225a8bd)
(br 82
(k 7 23 0x2a651ca294918a28eb785a8d610c2c451ca59435149b90e15c23c7b1760ca1b21b24096252cad8570571e44392128e4f89723613618a4f8ad12e23cada4616225c4848f4ec23cc708da8a54c5e92927697813a27624ac2a8a5e4a8915116588bd18a594870c527c2b88f25246c6395325e4984ea2e0f24843448c95b13646c919172764ac8723e52cab)
(k 8 26 0x1453449287121c3647323247ca589918a01ac9d194a08470522241b2369150b99064ac128b9a8628e4549d836ade4bc919a222a4993a6384098a439170418c531c448f62ac458672c42ac7d0629d219421d191a23049f00834544b489116234c494121c2f82b9470992249d0d66384c84ca2a5341ac9d24c4544fc6d29a17c730ce04c9264391e7496a09d2c413a4396f2a646c4087328a4c4b508f19c3e89713e314559422ec56824ca08692a6234e906d28423c672620d6aaab79450ce1e49b88b05246cb11222ec728498a295d2724848a962688c112322e54c5885f2ac3a45893e25c568a398e4d8bd))))))
(br 152
(k 8 32 0x2ac48c8a98317613e928a113a1ec49aa69b822cd951c5e8b52be4ec584b795f4ac37d1f18e3940aa6c9251422cc588bd18a2d42f42f5232561f44e8a10ab2d42acb137c968e52442725889f0c517e2852311a2644e8d116a364af011e6092918a2f45890e106598df1291bc518af1364645f96151ca984686d0ae394ab1761124f872a3e24caf8a5a7628e28a2acd916a0cea586f9222eeae92d48c0e6a38a3ade10e4e97715628e2b8972a69587287292351c9593f23e24c9d98e5283695d09f294294d11ca57c5e84f90e1369c93b4bc274728a31822d44896f2724b5170c717709159d2306d4bc48cd115e57c8b93b1423151b)
(k 8 22 0xa396705a9626f9452363941254dc91947364ad80ce6cace6892906c92f59cc8851c419b2328b50ab1e53d1424ec0bb2c4688ad4dc9eac2246628488c51321ca314bc959284928d115a27d1f13d26e2ec48cd91234948a95922e74827a568c55144f4e90559b29291f55445427cdf5241532ac9d89f51421d2f28e22a9191f22e46d431174ac8c94a16127a1428f9552b2588e929650c4dc4f52328a4a4a593927e4b49287498a05898a6f8b51568fa762648d8d91a22b4af))))
(br 139
(k 8 32 0xc91620e52924942b4ab1924bc64cb113a46cbc9454843246a4af1669c8914ec325290914642c43245782aa32244918b30b1294a4a76ca890826cb104d9626489c9222cc11f2849b9194849294a9db161452bc588648b14848cb020b11391769d95e2764e4958a516248c9493646d7713d1624d464423252957484578c52ca574aa858a7a2329282feb4a4215e6493d2a6a891b28a4d4244598aaa329c9790595212849c93d2a6a4a7627a94ada14a324a48a6a3228459890a8aac8464b32925a51d22a264748d118253c98927)
(br 140
(k 7 20 0x2f4147554359371668e84889593a2ac2fd1d4c407b2bd472ae15e5589347cb111f13315e8e92125652cc922a2762bd590439310a3a3a4e8b7893324475370ca4a52322a09110e284b10af23a4e9291929d8c7156a787313713b51c4f91d13b4cc4ecaf2464d9532364bc938a5)
(br 141
(k 8 20 0x438574bc2e2554d92fe5346493926a14a97a8a10e0ab21c9885d88727d5f15f31c3b93712e8e8af24e2524c49389381dc9c8c94c4ab12e4d85f0e61b23e89383385f1664f8a512e4b49109896249c528b318e1ac55d3d12e28d1d11d4bc57aa624e4840f24a4c90ce19224ab39225fc24a5dc979373655516749c99a62125242324a1a8a56898a72043a7a484d92864dcb696112a31461d2505dd4f3644ca620b121c9793d24e25cc90ab3451d15e9184384f94a12f3651d0d948c579274544993b)
(br 147
(k 7 21 0x14d2ce3a42923a43a53d48c3045592f5cc1d2a395b147304a68a28a3a52918a398e2565594a2ae2ed3748451c2ac4aa46246688ad1d21ccaaa721d24882fc948294508854a4c118e918919562465a89117698856c50a422c42b691a622b448a6a0ab4a44849f47c13e282558ad2868f92f49417e4384b95b11e4949f14731c0972649f9434bd531970b12864849e8d628414a50a8e54c5695612f1a2a7863a922f29c8a4ab691a3a4549d8af)
(br 87
(k 5 16 0x4ec61ca196718e5149ba4252468a4622a8f84744848a8c71f49d933112588c51424a44c8e91a232531)
(br 157
(k 4 11 0x12109093948cbb96923e588b312a2944ad31)
(br 142
(br 72
(k 6 18 0xb126227a31cac9392ee5ac166a390e2ec5885889d0b1495231231252c5530a127c1854f4ac95654c63859a3e50c31c3e9622ec6b0970d15649895325231c174ad09f2ed2f364315210b115a498e9)
(br 57
(k 5 13 0x2cc514870b331c3184396a2fd2f05090e5584d8ab47cd90bf14aa98e90a393121cd1)
(br 145
(k 7 16 0x19216121d210b113e0a121c92a8a28ea985998e15531c13d2c56515a2846510a15a2fc31cb10a120545047cb128226cc749451c438c72747d0c29250aa17c51087484ab36407b31c2046390e25c4f4ab3649b94a1413644d9612a24e4142589472a62fd4912a8a8e9)
(k 8 24 0x2c4d915613a688e90a792b1fcc798313e5fc2b860cab57c2625553f25631c5a8c517e1312ac7b2d214259a8e28ead90e0874ac6913f54c2949b13f2862aa4ac988950d94fd470b117e26ca99a23a51512b1661bc3d88715631c8a93f1f4498528ab13e26c28c4fa8e09f2955f47c27c8a85886e2044c49b2c213e94851408cabac626c7d1040dcaf89b1a23a4a504d9b20feb198e11e0faa289d2c24a4344a50479b26389715427c27c52a5219412e408fa584364598b11363a4a996331c4b00f625cc72644554509f57c31c3713a3e96125226d4f0b18fa0d14557325226c0ca6c84c8fab4825cad1a2af88a85f55531c4088f0d94a42b5692c2bb8d209f11aa28aba5224c588688e9294ad9432c254c5f13f2d22cc25cd127a14a2748122a23c9884ea860854c44e87522a3445a89515f494628e931c2e66c8bf4a4b095b25643a5e2869b933))))
(br 152
(br 143
(k 7 17 0x2524a882294628e904b84e962162528673647284dd2f156174274e90e92c4c118e28c2acb517a4d81564da8e1364b894aae1363e8c72c62452b0a994a256324ab246244498e90b322a28c498ab17a3e8b12245643683a4c12942ac9d0fa2842448d2421568a8c907f0fa19cb112627c518bd34425231cab16a1f53d)
(k 8 23 0x162255473645592f1d24f42652b1150a38ab36421d2f0f624d3712f1566886ca563a49b1922440bf5842c2558bf28a13aa68b394a918294958bf48d6b2ae1a2a1818252936979b24fc7284d9922f462a524b42724544885fade9b97b0b130609f614b89534dccd97b53c5bd6b091a6e34e18348c9b11a2956316f53c2446f2f65ac4989f59c48cc199b09b15c244b3ad630e3789f04da46a9a963064544dcbb1ca2452f0bb4fcab95f28e0d14544554f30a1dc5fa86928558a3a6e2fcb094f2ae29648d2f11550cb593f1234acac96925a0bb4bc55860d2f4dc959570c72c24d44ad152d24b40da62492ac656c3d92f2469b89597d524a286390662d472d64d95f12290933))
(k 7 18 0x11f2a25043a46894311f2b45da521762c4671852923e8256b58923a43e89195a4946254d08d504a18ca8bb28e6ac46a5e90852cba92949416694a3e23d6f14d28e30a234a4a423a559125129524a182ba5e534748638ab345153646092d))))))))))))
(br 114
(k 1 0 0x0)
(br 106
(k 8 21 0x2f80912dd5f2c4244bf2c6a8a1a12f15a4a50d1525153d23e24e21a13abb85684bd55335534645dc24d2724424e21d2f4942fc2f84b0834bc43a2217a2a4aa94d282b18a48a2a322c4274a8a5219a92893152a3a662aa1294bd490a9434334b10a94d457c2a52f1662fcae8b98bf4355114947d1d22e0a3897a3253d5315a28e498a9a1a99a7e22e504498a90b913528e56c94894a7a5b8972fe1625fa3a0cd13aa39714651b12f21a2664344a4a08ae9524652714712cb194f05ccb149c8f92f26651c51c3729e9a96e8788c92928e1fc2aa43a226c9c245496921)
(br 116
(br 134
(br 102
(br 73
(k 8 18 0x6886f25e2851d15262cb7826a9187b09e13a52a2e0d145c970ee5fa66094ab28ba2a22e4f82ec142bb88b86b14a1fc870ee9985db265f95b25e9b84cc305291562ec81222968908295374cc8a91e0574cc4cd3713e19c3f806e8e8d117e514379254cc22e5153367c0fa5fac61cc9705493e2524d4bf4b414a8ba2a17e4548f47c0fe25d330be27a25c6d29623e0d125c36a66a289aa722665f817d234b448c4753345c4a5152dc3044dc5a97e1d45288a86089d27c37a2e19c45477029491a52b391e2dd0f)
(k 8 21 0x4089525cb710a1b4578bf1422d4608444494af27c438bf24623e9b82ad2922e2bc2047709493e2ba1e2d24dc9f852a1e45cb705789488127cad8b743c45c754e4444282918b492e1ec27cc122240a5a0948ca495212721d55103a8ab08f2945b95d43c2dc8b0fa0eaa084a45b9029688ba229e814c0751222051d08709f90e32aca5f87b3445588b2942b877088a825a4968a11390710532ad691425051d21e8b8b91a10a9294a083b9174444a95e0a612e1e44887717e4384309712c5785f87723e25c5f0812ce22ca289548c29445a765ba664e812904d9822ba1e47c811164949a91114a0ae3a823ea293d06092f55c4aa524d447d3720488a5a4f825c6d10e2048785f8471bc5a88b4cc10f27d230da2665293904f94a9b89fa5a12d0d11168ea3e484972dcbb0bf0950a14945a88b22e5290f0a88ea5b82743ba1e4ac9791f26a117544751a515))
(br 142
(br 135
(k 8 17 0x119036a6647ca28730b126c2347b2a42a5391a21529082581625392a9c9652aa2a4254551766081022342f93e6086096242811a549621ecaf08d09b17e484931822ecb908fa8223e4cc26c9309ea8a3696218e0c72c47b2ae29c5bab648416e57ad20a91b4a109e8a92422346d07724cb914d25247cb4863ab629c5f0ac8f618ead86d3442a424cb90bb2c490a4618e1022c4851762fc2549f3049d1331523042fc1acb713e56cab87310a22e27c9da6e4e84ccb12ba4856509f13a23c578548458d12c4b747c19308b1cc8d10a4e98d3023042dd210ea9482a49f0732fc9313d15e2fc5c9760e630a2c5392d227208529a40a7a2c4b2929092608b59332ec0d618c45ad2344aa87311a4e868a4228a3455d29ca5)
(k 8 20 0x688a72949b8952b62dc2549798e09758cada4614eaf8689294fc1529793d17e5d818e5484d8a117e6085b8a9136214b924c9f8498fe2bc5d86084bcc115e2dc9f87b24622e4092a24a11f304a692a9c96218e1fc588c114e5581828b92e244478bb1720f626e608559a20b924a4988f0933452f16b2469f98e23e5ac8894e2a4444af05d11a0da25c9b97215d31cab93917c15e54a2e5b8a28499821455049b9551172222fc608da9f8574c71ec47d23075204b12742324589b90626eaf89b2ae1ec47c4592e17c3785d90e2d24ec2a4688c10434848f97e4a458a7e17e1f44591e26e4982d22ee8c98213722d3905f25d1f09d13c3785591e116ab94e1571162fc5884f242538874bc4fc2dca911f14e4e95e1162dc548b0868953464ae88fabe4dc22ca926a9c82aa9a4fc205691690971691ec4911912c6a4459261bc2fc870b4abe6b4a70872c425ca13051729533))
(br 157
(br 82
(k 8 20 0x24c5382585549297e43a660ca4f829caf4844ad5726e9782bd5f0b530e09191569d892ce28a2ee8c8851822a88cb0e9988c9025f42155f1154842423044f5742353929c36e60a6e8f89188ca2a1169988aace266af8afa7255cb70555674cc9789192f25610c5795b4548fa7e0279262ba3449f4dc9985f0de2bc478b2813d9557c4549495b4bc12c2712f1a259427a7a17e468469b722c2ba9e93e5393f08a8d22664f4458d114e2049c95d0a92ba23ea2834af64e4b9b2a5884e9722524545391a0d12c49f2dd0f)
(k 8 20 0x9d1026085aa4616a5888ca2a99864915484a747c4cd570a996243877022a4a99213a4083b91a22a204b129c2c48b2ee8788f01ed0f0b12526093511a49495142344548bf27c16a6389e82dcbb48499a9a29ab3897abe192ab84cc6d27243d1f14d07d0b38b78a731d2f5645b9332c44bc29cb50ee6488ca3e4d5152bc222b395b23e08108a8d25a96e15b4b44542fa6618e888810b75cc4b52b05f47cb10439572744d90f11f23445477324af4fc9b82349312f17e5893d24655c9b84984696287865c4d96224c48d3d2ae11a9783a90f2fd33058846a2a5b89b0912bc4293747c21cbb12f12625e5f92305f85f96e9f93d4cc64899a3e2469b80f61e4349266384596e116468c908b08b24c3e8bfa663ba1e4e82528792f31c454bf27e21e8f8af2d4b9))
(br 70
(k 1 0 0x0)
(br 162
(br 82
(k 8 19 0x979112569993d2fc16243873058a7e59c9597e17e59ca713e4d497a6e4e414e1252c45394b1722a4bf2d23044ba5e2dc4bc49a564d44bd234542ed570971670aeabe2bc9a96a29a6894e2ce328588b52dc59d210b5454ab84855f14e13e2bc3993f445870444d115f5849e94e13d29d2122a648538539652ee4ac459874cc5dc970a99634cd35272484aba3225e12e064af6978d497754c12eb888115322a9aace25ec394e9982296e4fc15e12a64a664acaca7209d12617c4783708e69d331ec4fad2054b1e12caf8b74cc9f9631651cc978a6a7227d3747c099b123494e5341a226c9ea462dc8c96214eb396513d08fa9a998d1232bb85baae2ee9b826d3304cca74f5670bf27a8a9232e617ebb9574bd0f)
(k 8 21 0x11508f8a716e3689ea1e2868a93a29a3b99227c54822a9784950f1414bc88a7e12f45499a5611557440a3e4e8a72c40ae9629f92514d43c9c9210aa2d48a93a2ac12143c43d4112b47c4f511274c926a204b909996243c97881077324538a912e08b0ee648812e49a92213a4f417e1dc9d0bf2ec40a662a49c864a2a2ac7502aca90c91dc29c6d2bc4389313e15e5f93614d0b524a2dd151721ec919624d4608879924a88a82b229caf25a4cc9ca5e5c4a08a0ab624c31d6b18218e918912c485))
(k 6 14 0x3241269592a22e5294209d284710bf0c725ea588b93f306aa8aaa4647cb111718e5a89481dd1508f15e2dc549425a42e23b9921265a93a13d0d65895d16a5a54111516226c9510217e22c408b10ce1bc274b72950f))))))
(br 136
(br 102
(br 135
(k 8 19 0x16e23a235150ea27c504c515e2fc1521fcb71250a50f65483ba8e5049d18a18a4084f88e1732dcbb0a518a27d374fc4fc2a43696e51c47c9324eae84e8a297649c494a90ee1322d492a2a09d2dc6b12322a3f92915d282614814841dc56428657b2e24c9193108d26c529732743186d10213a4f84d85b8ee3a8266578732744d8a51262624f84e9025f850caf2de4dc4cd672ee2624ccb7abe15e9398a8b81d49d02f93a5f84e84f8f627e3693213a4684f9562a45a84943a923264558a92dc4dc4f927294d1)
(br 139
(k 7 17 0xa92dc438bf0ee0871024dcbb93126a26e204bf4cc0bf5343b8b74cc98a521568a92d24e4982d255a2a4dc5f93e2bc1d44f45b56527e11a4c42353d116528b28ca25696a664945a49193f25a1952112549c09f2e22d893846ada908ee2d29989f8b722c17e27d87095a66b884c93327ebd84d92b23e27c9f95611a909528a93a08d07b2742351514a99847c5b24e4f8939222d4c5)
(br 143
(k 8 17 0x12e504454a928a28a6896e01b85712659cd127e06e95aee4ec24c1ac9d0a94ac2a42a49d14524c8b1154d44ac59093152368514d11562d44889d1fc25cbb2dc0d122c9f9530be2944e96e0ea958c52053309709593a9386109d4543695e09105346d504a1b1a9395b1561fc2824ed2751412b315271562fd870a522abc84d89d18549d2516934450468a6e4f82bc2ec9f1b43589d17e24c2ba534652d20aa4a49fa6a1a222c4e89f0a92bd25045a4a5d92e1a220c3688d034976234811161a24f85a88d24ca5055ad21692745b9525149394745521)
(k 7 17 0x4a428a5da4231425c14a4a52722a4f893a6613729410e49d3f22c3b8295270694549e92327d210a551cb704b12b03c94a0a615e90a2a5149d12116e308b98d64fd2709f92b4cc75141314a90a909f48427c50495a4240854a8e05c89d26e16e359524d4959294fc3f8934ccbf0bb1772522ecbf04b10e4fc24c0dd3f09d21c948791422d43f87704ca6e5d89fabe2dcbf4cc2fc948498a513a99a8e03a91e5d94516a2a45292949cd1))))
(br 98
(br 99
(k 7 16 0x8f13e13e3689d23a14e1161ed2709f13129c9910e12d4c4349264f41a48d087a6621e53a3a1324e82529393d232a2887a6245c2a533099a7e27c3f88d13111a515655a421ea689f2464fd512c42244996a488a3851d272245389393e13e8b91d09f28a49d3f0589522348b8d913a49453a6213e45d152bc45c122468b893a4c94d10f2a424cb115e5c8514256448614cc37899a2e2d4af0e64dcab)
(k 8 18 0x4cc2a4a727e0a91b2294af13e52c47c52caf4551726e23e0b094a539410fa4ac47c9b0949228b8949453649f12514e478b918d0418e62d2514a52a445c8114524a4f8d90b126a45c64a662d4af05d93e25a0eec696928a2045a95e4381525149f4d48a89d25a2d49981024893e8b877048a2e4388fa7e1029591693829d150a0a5a5c4b391529a4f43f88a92527c4b40c4ab13e3649ba2e0a54544a45593653a6212945498a9211524e5788b08f2a4b9094a924dc9ea7609916227c53952a289b89b9452824fca94750f))
(br 90
(br 87
(k 6 16 0x4a49293d1552d24cd1513d57c4b49ea1e9d82864cd1525a8787f08929d4512115d2744b44fd2b2324943d84fd4712d4544fc8aaba369492c4948a68aea2a9993514e9398e1251722c49a92d14e4f4c72ce8b91f)
(k 8 18 0x8f90f14e24a2fcd109b8a9aba9094b04e97e9f90f09d10f2c426e8784ea665f88f2a64d41a28794e0a92c4345531334d51f51423c2dc43c6713a4f5450879612dc8b08b29c43a2a13f2ba1b54526e274958a693734443c95a7aac94a17e22cb922e10e26651c2350f26e9d87308f17ebb96309d5649a8918a683a93a2351526a4998e2f64fd2d08f0a517214d11a47a4a5482425296e458534a3847a2a5052109b2a4a708fa2a17d2b05b92943d171174b41165b90e1b221c47829413a528ba4b4a3a4a4a49194e6884686d25a1f4a08a112614a28aa68a28fa4544894e0469a24549591e4382948f13651415d1f2822e43d95245d350969325144885b84ca2a4e8a7048a7e5889321e126494949230655344697211e2928a95f14e17d3531d27))
(br 82
(br 138
(k 8 17 0x9192711e9988bad243ca280b72c45551757446879274a493511e4f82dc878bb22c478ab15e2fc4988914e11e64a4216e22e1acb911f25ca288f02dd3f22e134498971949a88f27c16e3848b11e2bc498a7192908da21e1725b9b211e27e12c398ab2c626c97025d352422de9599b27e8f94709991d47d232aa5b82643e92528e25d1f296554af0b08892dc256b88068a6514af1729384842fc4d9495149592347c5c8ab11f23c194ae93e338194448b911a5b9670bf51c5786c91e27e2e6ae89b12717e32967274558a28bf093484558ce87811f5a49990f2745595e1bc0e22c5312dc24e9f92b21e47cb90469722c44c5612fc4f8e145ca9)
(k 8 18 0x8b85f89f03449f5145ca1e5449585452745c9d14516e2a28785b9374cc28e5889726e5f8a9a2e24c093574a68ca60448d7508793a3c88791a54416e16e879272744980f62bd45194b1127634b689b92715e4ec8d5a51f09fa1e2e48c97654815e938b914e4dd331165e4ad89f0d101ec9d514b4952112708a29721521352747c225650a90b91528f8a754429c5b8af17e27cbb4842ba53449c9d2dc13e9b93f24e9889393f514d9007347cbf296689271765a49d2924d49582bd270b4a669b823c578bb4fc3394924e8789304d5194cc2a693ad225c6153f04e96e49d4513f48c2dc9fa1e2324cd3747ca90959652745d90f14e90a3a0b909d34440a425743444951d43c485170d11c29a845aa23653d))
(br 142
(k 7 20 0x5792b12b19749c9898e4944ad651232fc53890a6e57c4545784ecb71162bd3f0a92045385c92531627ea185fa624649b822a3295e548e131c26e32a4226e17e4b8a713649cd14cc0b74853f0bf3448aa7a05c8e14548c9653265dcb492513b4c55d26e2ec918b197f05ba86999731774dd3f05ba7ead85ca7a0a914e385151154f52143c0ea958958b09312da54a2a28a26e879a229d1f)
(k 8 21 0xab0639170fe9f87d23e43c5f89f1552a4b10494a95140a92aa4ec9e87925287a8a9f91714313f43c4fd330892dc5c44ccab1472865893d0a92669f8ee1560ee11a9e87f2c43498e9888b8554b4a764cc625172c52b08bad28f806950c46a2e4fc958ee4944d826246b0e5c4a285d08a548548fa29c5c41956123e08d2a52b1124ca4e16d26446a420c247c3e8b490f12531cb112745c9f0b106949ca12bc0d22a650d31252286878b11712acc797f2de4fc25c1a8b11564d91f45cc912121e1314fc8792709724e43c266a193127a4acaf08d2fc0da57465266ac8ee8b82c28b93d28a368931311316644693228a4ed212f227a51461d314cc194aa8b111a9284c846a4222e348be83491ac081a88d5455d31c2bc3b89711e1f4499525c8e1))))))
(br 142
(br 135
(br 102
(k 8 16 0x8f0ea16e4984c9292820a927450cc51769b88a8b72823b85f9150ee9985d8de1411dc5baae0bb2dc9b88e9f8498c549c29213ea1932292b293126e55cae84f8b70ce4555b1151bc9e84aa8290808524cbf0ee948499722ac24cb715e25245405f2fc930ae49c5493e2ac13e2044a8865789ba661ac29e4fd151722049e93713e4a4b72740ae2949f15624c359333151713d04f53726249c9f2ec4d93323e0fe23c9909f1365281764e89514a5948f93e14a5084e91a6084f95213a5589386d0ee4dc9487f2dcd1)
(br 98
(k 8 16 0x28a2ec559371362bc528608515271562c23093e4dcb28772f20ee47d3f0774cc49c53a2a2c2294af2a427a528c104885f1369492615c548ab09b18213a5282ad3310a4b4810c14dc102454a509394a60a5213a1274b52900f57d4e4b094a17353d37244a709f08a9275ad290812945c8ab1614ccaf45c4fc2bc0fa2d9628a88103e90a2652d08a9625c83e8204ab17c9d0b1132548988378b8926288a689f2662a42e499126409220851162ad4922a12254a460a722c4686f10613d22e589222ac4e85893e29234855a7e2a445cb9304c7)
(br 78
(br 139
(k 7 16 0x2bc10257a520812c4608939264f8304bf15c4f46b0a52dd73060a7a53860d4f242464bd85f2aa4b4ae835a7e55c98ad629a4fc57425a6e4f533063a7a2fc6ac608b88ba982584d0a7a4fd3929a172ae89caf22a42669c9315941a29ca42a1825ac19972caa795d27e4cc9394d0b0ae69e82d65c962624bc8a11c224e53cc714d484988c785558f5ec24d8729eb08a783d8832bcc5ae62421212a4aa9594bc558c38954c42944f9823857d50d15)
(k 8 20 0x2bc27c5b81f45b8862ca7e22a0c227a8a98e22ab88731b44d81ec36aba48c9883595d4549e9ab2e417216e2e55d2460da4998e1fc478bb22c2ba2a88520427e45422a638fa27e459624a8308588932465c9420ab1f4c107d294538e10b715d0f629c20d4331c4981dc3d88f2bc499651724ec2645589895e9f9231c226d3308a8ee5d82fcb747c1742fc2c48d2e6194b72ae528639825484885da7e07f2c42049f4e447d2d063a7eae817e58a7e3689185592a2a4aaa6227e2acc107b1cc708574ab26c27c938ae89f1825388f294d10b704f8f69b8328a527e948552621a214e6c4a50ca5053d0b72521ec9513b0ae98e0b9264b714e38429cc1142a193d45521))
(k 8 18 0xa72c20534a48fa3b8652c49898e27c14e57a2e0ab2bd210651525082bca926c2bc30656c999622464998e23c4c4a9093484b91c2162384a289f1362e4c10911151766082524dcc11528b8bb09b9629f90215e2fc5393d25239826e268b122a45ca92523289e8b5a521cc2dd154845588f0b10bb2fcb904088ca8a5ec8b8229290912ac478734e4ae89e88d1169094e266549a2528b29170c11292ac3695d0e65388f1174fc22e0b663962384254c10af18e1562884794a126968a12a5150a723485))))
(k 4 10 0x1554f44c5211762a48f8d1274ad933))
(br 135
(br 138
(br 112
(k 1 0 0x0)
(br 82
(k 8 16 0x51c4f82acb78bf0a92e44f9455249792959c4a44e83c88e27a49c5956723c51cbf12722c4943393e908548a2825aca2349e8a6ac22ac27d2317290854ab228a589292dc11e5480f84fa7a2c222c8d0a92ac5c84fa525b8564a959d3f09515624e4ec8b29c156162162a3a621529995e15624ccd24e12a4cc2c49d13e5b84e933292b783189f1565389789793e29e18a2c4398ab12a16d3109f2dc8d09512c0e62194928e29c3195e94822ca79625c826c3da6253c5b8af13e334399292fd17)
(br 102
(k 6 15 0x45c2545cc554ada624f9611a11825c4be8a4ac21c54d12716a4c4549254848d08ba523a81dc27c9d45c9089092a292b08a12645240b9a2e5486d11e27d310b5524c08288715c445ca12645254d1171d559)
(br 92
(k 8 19 0x4e84a5210a23642c29091729229e2a8c106f4a40de639524984da62468525293144a445d3128a55892ab20a687d1b44984508b0bc514286ae8aaa7aac8a6a7e29a928a6b1202a0f57d274274850aa9252548d08d14f4952931c2bc194c715924a4c49d0b712a948c397e8b824cc7314b108f18e2fcac96a1512625745a961252097aa2ac9311628b93a5242748d0c73141841f4b111a4a92126422c13161cac94f33a29e458931364e92f16a1624aa2e23cc9)
(br 87
(k 8 20 0x31c5849d2645083898a22e524468524712541a53114294921058445d3114e1f44783d8710c26393a2eca4932314a903b93a1f42524696a56431c692dc5f4548ab06f4a4b283bab22849f1b2316274585170aca7e94894a4e2522746945ac564a3ac22ba9493a2865b8a745c2a4c54c49d816e4c4772ce2d4a393abe81523b8c54fc538b527aa282542664a8c24ec770f6030a664c4a293a4189f11209d4c44488529e8b83d83d8ca1523889f2d61644a8574951741dc731124c82e94e05525413d4c49d14e0aac0a8e46815d292a38611dc950c619c8b87313e224b704a84ea66ac8572fa29c1064e93d24ea388d0572dc7d14f2865149f9830a28f64fc514834cc514ac93f2524cc97ab62865253b1290834956b09909520cb72d42624685757107725a2354d0fa20c9513e6298e588988173275714c4a8871234588589561a4c9)
(k 5 12 0x31412a8b9292429884aa8a2529d87f12922e49c4fd4511e4f8939171525a8484a70ea24c588a927e4e8bf))))))
(br 102
(br 144
(k 7 14 0x4a93b2aa28ea692728a22e574688304d116a654ae84093a2e68ba5224aa0a7a1651322d4a51c21fc2f86d2525041fcc105a94a4a46889d9c2165254691475045048113e44a3e12a2641324aa52095264d127a1321a86516a24e9284f94a384bb)
(k 8 19 0xe69b9764c891a8a2ac2ec48c9f274274a514518a4cc9e96725e1dca38b94fc2829ba9a27e514314a95241725783164f8774f4a396f275171c211a4b41bd3d0bf4941dc4713d24a4b5370a511228415cbf0ee11227c9b26604485727d2526610230698a7a5784f4928c527c998b8a6e4984fca695e3049193325a4dc9513f09d08d24d3128225a62d232dd1702e4bf0de0c51772fc931562bc9f45c478b70fe47c5d86289316e264775244fc4dc4b47724649c9f09d0570650ee4e93e1ac274bb13d22e52427cbb1d41ec529365f84f89e9760b64c94214255ca38bf1fc0a4a8a4dcaa9762949f09f26c448a103ba92968968752342eca28fe6089b8832d41dcab04884893e4483994a48cb734529))
(br 98
(k 8 22 0x6d0c22d4c7534529415740995149f1724ec938ae94e05f29c275310919325c849d3d1722d496962172398ab0448de2d4538b12bcc74a4514a909894d464a49370af0c14a44c4c924449d6d0fa2622ba0c15cc2fa4f88931651ca549c9f89895e948539332ac9b849899252638918948af2de4cd275dc4c56d091093982575290a703693a4f94a48c4d93753c4c44a5272829687d4f448cb945c28213e2248b82ea7e58844a5222e528c92bc918478a90ab2bcb9024d5d22e5242bca515d14a4f8ae94914a46a9a264535411929385889b11729c0ab6a44e95e2e49b9521364a49b89d27c478c70b124615d2c48d08d15d31c6c94553431cb89321494b48b89fa8aa084ea523254f0a50a52345889392651c2724fae213ea68b28b12a45942bc5ca9a4a4c7077325734c525)
(k 8 17 0x4998e5c8b10b924248891a8a0bf2e449c56c99192224a68ab23c3f8f608931c90849cc728a4854d1925785885b8c1a2ea785791a172b189b4fc364938274a92dca2847a5e0bb23e5ad272ca13e338d94844853725226e4a47095f25e48d3f05ba7e0bb4c42a5454854714511923c55929064a42384589232524594e1561bc5488f09d2fc2c44a4a715623c23c5393a26e4fa8a2ba4a49e96e25e325273441654c4b494e5444f8a89621b212aae9ab4a49e84fa4e5bc708588d92e5172942924651711e344ae822ea694953caf13d4fc063ab65893f19245caf24692829d231262645793616249cb294d2823446488b5144fd3b04693f4ed210d10892b64fcb1093a4a468751f52d))))
(k 8 24 0x36ad24a44f52329c29d2747c29c970a723c4381689ba4654c1a28fa622469f9652dca517209724e29c4bd312941624dca553c4fa2e31d25014e93a4a12548c575694c51f0a792729517131252638b9314d9029429a5294e2d4225170488a50ea184a793e9384dca294a9a98a25c588c716e21cd902745889711e9389b18e6c94725e92a3216e5148b84d45153d26224c5d93f15313a5151f29422e5295b0fe24c8c8bb13a4a8c911a51d25276909330b905888711e27c21cb91564a4a54c42a62e43987d2328f88711a5b8e12762324d8af17e31c4e92745496816e254a993a4dd212de51ccd)))))
(br 108
(k 4 14 0x9f0a749c3d887384a9a1a45c88925246474558b7)
(br 112
(br 134
(br 93
(br 139
(br 148
(k 6 16 0x4dca993f2860388596346351916b5a44dc3d0b5a5e5a4898a69691d2446755112f052a5e488dd2a44bc4885792e4dd7b0c596b5a44909688894a20c912ca214294aa8b65ec9298213f4bcbd93724e3750f)
(k 8 16 0xea33419ab5836a968c88c89219a4654503cad6ac8464979615144645899a488a5a9228a2d2488284a50a136214a565112ea669891715a4468f20da2d2248b4aba4ea36145064ae85789f2742945b0bf63c09d1b49f14a1165f8a74fc9b85796654827c4985f94a9382588c94949c9708113e539820b35bc29c54caf2946089712f0a52a49f0a92aaac82bc911523045646d09f10ea2a7e19a1523a8cd94a5c5491a52fd2d0438438a594a9393e1d49a84f31e14a1d49aa5e1bc167262a28da2ccaf16e64813e60a7e08727c5c92e55c1265688d2fc50caf14344c5245c8438921375144dcad145274515691b4515b303aaeeb885b8862d22885e4bf3051b09393e162578a70ad2ce50c2bc2f2fd0f09386695e3c8a917259821c9895e12e4f825c872fc8782fcc15a42a4b34b551))
(br 151
(br 153
(k 7 14 0x4b4a51665794e07929c29d133062bc9f1061fc4b84e87d14e50c4698312e0a7294ab8b496630414e2a4ab95e9f89fb3e3789630613f2ae9697312c0cc7d0b394aa190e13e0de1b316f27ca515253445866538c190e25c9f97e2b617c27d6714e55c27cc395708725c21d450ae5f91d33ea986484384f86f15e44c44c5f10e198204549290cd6716712c2bc4f99f116a994a17a36ecf91d29a2040d97725cb7)
(br 148
(k 7 15 0x528a6ad25ec43c4dca52a42954b10e0b72a4911663744b87f049c5257526e8794b2ba4f86f3040a529c9f12e1bc43a7e14e27e9393709f1ba5b8c10bf18d2dc2944386f13e5792212e2347f05990ecd84f941116182374b98bf5249fa1e9684e86f16e17e5ccac84385495eb39370bf18d195272942dcbd0b73446e8294b72b521)
(k 8 18 0x12e167564871594b4549370b388caa65251b29a1165496e16e14a968bd05f25a2bc898872746093e13a2dc609373242bca716717366c968a914e23ab58438971495dc4582f88711629ca491918c27d3129a5ba4e18209121d1b25a0f2468ad1525f8968a73665dcb386f27e5bcab94b24e029c6f2bd2118325a4392704e92d21c15e5246524a2b5216cc4855306f2ae9f86604f94e4742086d10609c4ba4eb5829c22c9d106938c613e2a49080f24fa4e21cbd95712752c2a62f887484574968a95dca512114a5789b9272325bc4894b2ae4b88ca9a374b70a70661ba5b9370ae16e29a2dc33177505b30650dd2dc2f85248b2ce14a2fa4e55c5386f0e61fc9f8c616e2bcb38578ae29d8343c1b410e5284f32e27cb3890a9a5b90f2ae4dc6cc970a92ce2bd2746d5b)))
(k 7 18 0x6fa6e50c8d85fa7e59c8e92625c538af0de05f2364a4bf1be4f96b22643c9383357715e44c21c2583684ba422948d84b2bc2b47f21e27a21d6b4dc4a4a690f2de21e21e94ad62cecd8484bb93ec781e49f2524789a95e12e8ea4e374b7)))
(br 148
(br 88
(br 135
(k 8 21 0x5042dd3756c4cc9ba9a1066e93104fa4e6093f0a529c8b84985cc7b0a92949f17745c2542a4a52dc235311ba04b49c5f93709f1dc3f9822aa12a2945186f1261fc11c939af0ee4fab615f49d4d09514a9b896a2e17c9f93112d3740ee4dc9f22e6083e2ba3049885f29da50aa92d4ec9f96714e23293896aea4dcaf84e93f2ce4cc939375444dc4b43749d2ee4fd3b15b49c5f8a90a529d6b13745c0ae15a5393325a4f89fa2e0a71bc9285d5d4c105393e90b160bf13e5446ea5a13a5b8a73321e4a1)
(k 7 15 0x13a9393f13f18d26624e3053f0fe4fac618214a2be60933146938dd030561286938bf22e3743faa2aa893849c9f58c2b49d15227649cb58b726e4bc8b92215e3748309f2c6cd89782bca492215e5194a1fc2bc7b07f30414a4887f2fc274dd12f4cd554b416124a50d332dc6086097e16e9791747427e5f8b7093ad613725e9394329aaa93e2865349790609f17e93893a6e17e9f85fac65682a44bc9b8f617cb715e2fc49cc147521))
(br 177
(k 6 15 0x24e25c49c6e8972be21caf14e37c5f85841215ad3b29d0f2ce21c4b8af13b016d6b116af88729c2756112150d270a504b2be22cc12fc2bc878bf1d46f93e04d5332fcb38af27d53)
(br 83
(k 8 20 0x24e2320af5a499a5e96895056a4e255212942954d2a20ad45c970c28a493315a9689d1be4fcce827294988b36342929781549795f2441b8a349c2fcc5a6617e9085294912f12a5f897a4237d8d08b92f5549f8df66cc10939172b44989112a2625b88b91a54825c52845ca524e1330912bca54bc24c9711a1fc54a5aaa93f1d4508978c122e0999664e88d2422145688b84993e60a4e8e8126608528950f216c5993527c4c4254c11665488749c4ec6152f4844cc5996e37cc90b5902262468a5064a6208c92a259210f22fc459820792fc4a92129462c1548b2b42925296b1922928b93518c9f0af04f92a6089795a25e254aea32378d28bf2be2a45692612a17e44c4a87916b484a52dd0f)
(br 73
(k 7 18 0x12123a5bcc691717e122122534bf11e22e6348e89726e23ca688731e4eca315b0bf5ac9d8a531a90a4e24245d3f0ada421fc28d1732410e534c794349c27c5faee54c9fa662a66f86085e8b7694b38a113b2fc49c2fd3b28c4ec9f9374850f)
(br 135
(k 7 15 0x9893f1ec49d4d5d449c9f15e37460c27d6b1754eca322e14a11e3d823c3f88b854ac23d8204a114a4285dcc68851ecad57422c22c7b4b4b700b85b90a3d8ae94a4f93f0951a26e83749f09f4dcb39170fe60a5e2ba49c57c2fa662629d898899a9a3b8b0ace2ba30a9785b95a9b81fd3b25e54429aae8a526e5b8731492a4b785ba4eb5a260e637521)
(k 8 20 0x13b2265ba5e544af93515e29616e4ec2ceb69130b75dc5dd4b1ba968bb98545d2f12f304a895f5542a4c902dd2f14b1432969795e37445cc12a2aaa6e12f12f5a4b710e534a89431828e82dd8d11309ba3a2948895e16e9d9672bea58dd48445d3f0a6aaa1022dc9a84bd6116e5ac125752de0922d61252f18244c4a93e22e4bcb595a2b65949a98f06e5ac8b906aa85b95f4cd690438aa93e578632d645ca302bd4b2765ac4f95a90827c584a52ee5b84389f16e66caf1824885dccdab6242a693b07b4fc23ca50a545c6099225e324438998909a306527d5b0ad95211e27c48abe5996e3048ba3a938df))))))
(br 153
(br 88
(k 8 19 0x2cca6aa233427c27c59ac22fc2fcc11614fc988938b9292a684fc3d97eaba76504c189389d9272fe474a90b72e55f01ec58531161294ba96e2bd3b13b5046093f0a914d24ca70b72b624e6094d23a4f9670a729a9a8294a696e25a9a856cb715e152534ae93e6544a8ee0b0aba4b4b726ace8d2b1213b5849fafe2765357504f8ee30657a36bba1e2321524ec1bc4b16653853aae14a4648709f0de3d814a968a92ea4f85295a43c134928a0a764f44b466a32ad8cfa422328e94d2dc2e256cb721e2ae258c152447446d2d0d653456a6a9782bcab8ad82ca924645696e979411264d4a885ba3aa98282bb96e49d37)
(br 78
(br 111
(k 2 2 0x64913)
(br 169
(k 5 15 0x1190aaaba16e5a52d5842dd4b1615345353715b234988c12ee25a9a8568874fc1661522f96e53893)
(k 8 19 0x14a13ca68a70c114d0ad0a93247b26257814e2a56127ca507b13e4383da6a93858420c21d1d0a51193444a93e2b52f2bc97021c8ea5e166c78c90761dcaf55c498af94d2ee17f2bc4996f11327d610af50c14c59889a9a214524548c92aab082047b15e5348995a2b62a53d0c48f65949aa3210215acf8a18a94742592e13d232aa863456ab64d5811553025343715b276cb9136842442a48c93e2e4a518302785493e0193b70c4745709f5bc31a44ca689e2e4ad14d3257708b0528eaaa89e84b9524649f0812b42caae92128a6489083d8a72a51d08724e4746497ab4a5e4c4b702789513b28c3249a92f44c9f06094925a5449f282b387f04f08c85854d65cb48af24e116bfa5e10a898f61135d53107b15b1dccd05c9161e46694a5b83b8ad085304a743c1d42549f1922b4538b397743c49a7e04f15e28287aee49d37)))
(k 8 23 0x13c10f22ca527c6f93726218216710f27c4594a978df16655c9893760c27e27e8794d19230456a5e37c9b92712c23250caf12f2fc87127060c9f0cc2591129428a52a9a0965996e0ce10f2dc8b27e0793042f82b96e1fc4ba5e10c5846693d25e25819a464608964f41789f13f43d2f1bc51827d3112e294bf4ec0a519a2a456a7e5f8b30ae55c258c91192d25b93754c152878a588ea4228c9f08c9312d22e4bb89d95a28428abb96e9397e17e5287f05349f30498856d3b43ca710e2b60bf27d7725c36e14d1614f5272be4c49693e63c335254ec88ade2ee43c3891128221d670870beab805e5f9211926dcd39574ecbb8874fc9b84f93715a5c46493523aa985f94937c93)))
(br 158
(br 111
(k 3 4 0x484a757c9f)
(br 88
(k 7 15 0x49c2952d1653057123a14a3343342749f2c617e568569170ca48a5a12727cc118d46d190b28c4aaa4c52d5644b53704892d554a69352c69f84bc2bc55cb749c60aaa12228c9f0654743051b2a44d42445d4ae9895552715d46428ca913b58c7911d13b11d0f2b594949ca695327e50521)
(br 83
(k 8 16 0x609772d28b8274a5182122669570c14fd1902dd2f5846095248418214a8ca5a14ab89592b44bc54a6e58c8e8c908d0af1192c2978c111aaa96304bd49244b198d15a52c9f08c9822cd1d0b725e27ca912f16e4854d0b31822bc28d1d0a54bcc91491924748711d27e5445449f0cd4bd3504eaaa16b5543351d095305192a2169474a9060a32294ad1714c45c457ab225e0912948c9695c5491451824fc2f84a9352a42b91d15e26223ab58c14bcc945d27)
(k 8 16 0xb989710e5ed2f29624e3245693715ca98c2a364842445691907511d5dc574c916154c56a3657c5a42bc4b8549668e8932de0ad8f6b889323a4885bcaf2b42629791d26a6494d49c474d19410af26e23d4b484b719713525a9789389ba4246c9a82b9351221fc93a5e0a91928dac25b93e1a312e55c3f89113e26a43a5e9f84985a5610aaade549311269382bd1d52465c4996f4642961e51b26a2a48c93e0ad12657cb296b13e4d5272929f84189f83596f3062e6b4aaa5788985714624c9f0af14527d494b428cb789a8ae2bc0d65790e1dc4d4b732517))))
(k 8 20 0x13713552427d5917216e5552109d8b2525631371725691d0af16e4dd4b1310ad2dc60a3625a5f85f95522e9f843857aaa09d28c28ca91824f829ca367c2dc9d91712629c5faae24a16327c608f25c45485cd3555457c56c5391b4d49d961524910bf2b42aead9430b31829d8af29a8e82b64a9494ed2149c57c9f9430a909393a16e548a7242db86312163c29d3f2f29d82dc1b0dd24c57c44c90a76a489da7e1529b93e0a72a49d8939253753509f16ea094d08e931135534b717e5c84f8930934fc24a54a621529a89696e2e517012c930428ee1d46eaf24f86e95e29c374b70852fc5c8f22624fc244dd29a24e2a5350a91ba504ad94d15a5b83f95b4b4255175650f)))))
(br 142
(br 78
(br 139
(k 8 21 0x12f15e2dc2cc9f0bb024e5d84a6ad6914f46c4bca7aee4b809353c97094a196e2360ae598b4a4232e46c548c95dcaf4f405b966b497f2be9389f25a538498b31ec8781f41549f23214b27c950c92d697a7a6084649f16e5888c8979432ea4e45796b1194b54524217d2bcc794f2cc2055f0b31192ec4a87b1264f85994e12607329c9095a1dc07514ecf9372aa44c8c92f27c9512112a5248ca9e12629c8c92e24e2f8b930429c8c8b943c14b0ad125692422549714e27caf8af0f643cb74a45a424ecf9130b0a1e44c2594e15c5c98263c2aa939135fc2264f8b357c5b88719f25c11b2cc9f09525c43a9ea38a98a9ad244c2cd2f03d92e5f5770a73051f0850952ea9485552f08512f4a5511295d42a54719a8785d858454aa25941b4bb19a87a6a1621624aa7212a90846d4f0ee51c539352aa9e828c851629682dc8547d31)
(br 91
(k 8 19 0x5145b52129221e1260b94cc969270ee29e25297a32ae95327a29a8f97a12943d211ec4449ba6a2a62220508f69995729654d2f26e5153527252413e89a420a98d62a44f89a8969789346c27d2704b55312f2e43358f2f49c89f4649713315543c4cc8d92a21e47ca986d2a443c9ea422364f48c8a729e47c2ec1ed1f43ca3a6a9889e82f49aa3e25e99a324e44a84bd2d44c51489a922ba4d5370a8a924f425d530319132ee4d44fa5e1dd472668d82543e8a92aaa49352669384d53d16254494927484b3)
(k 8 20 0xa693134446d214bc4cca916657897a6e25e8f92709686891f444938f61dc6f8ae12f23c4ccaf23e878948df18c2624d4df10e25c162a995f47c5492124e49837c609492a621c931522cc97a8e29c4bc4bcd104a4444a2929236544d14bcaf2264b89793d2669b84d53129aa384a97a25ea48a492f2a609e2269a89306657c4a95316299a3e2229089a94e17a29c5c48d9a24d49095f49c1a29b8254d107b25e444bd14f51d3105daa21dc8fa6a03eaee1c53117c0a917aa3a6236894a42232484c112126e29c3e8a2aba2b54d43c9f)))
(br 102
(k 8 16 0x1352665b8a486896e5ec345710bda6e21e98a6a4844dd1724c45c2a48ca664e4908499bea985b84dd3324d3d0930ae23c2a4c114523223c4944788ba325b8508ae5985488fa2e4f45984a90e3994e2a611f4dc4ed0f15e8b89c9be16645cb72c437c3b85b96216e3193d1661be4395310f45c97a362aa45c9e88b1391662f4468af1621b4d10494c4166328490da4d45ea4a0b312e8b9422620930712b4418810d66888b11b23c9281c5172849713529a908c12640711622646088f1d52d27a28a93933464bb)
(br 83
(k 6 15 0x1bd293043053b26a1522549712f54c5b867c55c55d2109c4854b03aa5a28a8cb5e23ebb9821311314dc5143c22c9089925c5a42c4d793d071192bb89724a60a4e8b95a5242f8b3)
(br 94
(k 8 24 0x392fc2d2244bf544ba8a90a292a28c908bf4cc2a43d89a2369e81b5210429720e68ca5a2a427cdf2c40de3d8428234bf25c9e8a314248456ca91221c4162568a115456d25262254930ad8f626825c8512d2c49892115d290bc8968df25c388b910e2a446ca312a498ea13e59810a26e08551c45a52588ae15a2c4909492322488f27c6f8973044a46f846d17094a2e2b8731524bc938650a929213e4c44aa52878b92c49e89096e0df2c4870b924e45c9710f24e37d1f0a49173045c8b712e3a8c20bf09737c51c588da1ec2fc9baa612e17e9391b2422c51724c608d622e1252a49091f10445c27d2121e2784b54f1ac21e4f93d12e49c9091e37c4c45989721c1ac25d211212b44a52d1420664893108f1425496e1be4a45488c87d2361ccc12c4bb)
(k 8 20 0x24c49425c6f29a3049995b2a651c1215349a93229a8c89b91b25c9c8a92dc1be9995124e2fc8789085f92e8b9261a21ec26e4ba2e3a89b8249312325346097626e3fa7a15e22e25c6f26e51cb32b4135484485391820831a44e49314222c57060a3628459059a364c84886d194ad23252454846c9a87b2b48512d09b92a22c438a312690896a2e2ccb90df234151254305171a25693d15e2cc438e65881225b89f12a24e43c409314d43989a8bf27aa285154b45c254ad94d2e24b4608369a222e549725685491922e16215a5f8b9117214468a925e9686f92aa994947c0df54c4651f1262a42a4bb85f89f3044f427c4f4bf304176a78af5dd1b0bf17725d2d0a91768785fa3e12a5884b8f610a43d310a92cd172b416e45c554c106525c4f5450d616e25c6f8fe1262dc6097656a4252529)))))
(br 136
(br 110
(k 6 15 0x31207f1462dc574af2924e9511a22cc2b53917a13e524c14a425a9e89ea2e4d44f49312934445c8917a8d8334b728e2f51f)
(br 102
(k 8 23 0x25e45c24225e4653528a5b85789912e8b95a15ab1821d2f51c2662f490a5e45c9108720c9d0d12fc2dc548bf13f4d4578d10fe8788b899851a2e9c97f0b758c45ca493f17ea38458592b445c99a6a0652dc0ca8b91a24ca902f9528789290f13d2b52129c54c22c498a713a2924d45e9221a25349e9254848d868a7243cb70b713f2a459a8e1475946f0a38bf18229c5b8991024fc458a924c488750932b4b18a3849a1e4e815c931bd770bd2345dc3793d2364945a49ca4251d2f13926a4f492a2e8f82421d49726209715cad13a494204a52dc3186f1664fc20426a16ea292e47c4588f11a2844e93134421cb34bc1dca717e16e8781d4b724c47c2ee5ba5e4945989310e0712dca511a284bd02343c8a146ca891f2d2a289e8b327e9a9190b31194f52d0753049888d8aa0ae2fc2844b45711a4c53d0734649091f294264909374941cd0f45cbb)
(br 94
(br 93
(k 7 13 0x27a4391304e90e11b4f44b0874844a49ba264f844c9086094a5549f1355151f12f4cc1e42fa1e13e21e94a4a13e51c8f04eaa64849b8c59372ee8d88fa4a15c96844c9f45c2742759f05f08f26ebb843a364489699f25c89843a629790f2dc21cdf)
(br 78
(k 7 14 0x5548f82764b9474f44ed2123212d2243891f11b4d490a2e2ee4d48f91b266574d127c4788991f10e1c72ee9a9470a2a7a8fa664dcaa84a52f0914f4a3a5a23e5a51709e84ba3e4492f2929096e16e28cb385ba6a26e9091f43c28c8992d11347cdf)
(k 8 16 0x27a27a9797724a5b88d0971825a49a94506088d2664b9471945153f1222ee44d1b0631164784d4a943c9f01ba6e296242549352dc3989aa1e37c7b0c117525cc996945c4bcba94b17e44c3c82452d2aa2aa30879152528aa8a51521e46504b8ad244908a95141be9689f53425a46cb717514751427cc92422965bd5545c2426085b9175151f4f411b27d1f11b2fc969330a92421cd0f4d426e5488712e1525b9171824fd254a44fc649470bf43c43cb71531172a65b8909be15a0f64897e0df2fd770bf2351f03051f1922353327e45d3d0a303c9be28c4391751c47cad0912fc45d5508d22e2766f8b743d290a321e14624287a762ee8b84897e1772428ba7a14621e45d2117c4f41522f84949e9290a4688ad4ed2117e46d1f27c93)))
(br 86
(k 8 19 0x4f90f0732a445c9b824c2fc44a2e3982945986d15c5483f8c9195371370592a4a747c2349b97615e99a4209143c43ca94a415e9089306092e4587f2e413e28e879122764e84d53b4dc4ec1ec998448aa93925c53a525784845494e5fa5e12e51cbb0bf2423449313f17e5845488904694e15cb791b1bc2ec488892bc14e3792e18b11a1822b94e28c598d092e20c296908912bd290af1223d83784ca7e43c9312f15e296132514af4f49d05d8bf1d42965da6a49425c6088d29d5106f0c112e1c4bf13a28d470bf2ee0ae5782592613a9d89e8a30da898948af544a393e8ba5a09da6e90891022cbb16629d2f0bb0a8976a98a71354cc9e93b484485132de13d1ac8993145c2a29a8d143c1fd474b42944112d13b4844ed1f2fcb7)
(k 7 15 0x2264ec1131462bc9d27cd10bb324484b902ed1327ca503b89f4ec630a50fa1d45d8de2664385d89f24c2e45fa8e089059a6e0e65d8c20caa28b9484232484b313e43c5d8a2a6613e949220732cc6d094a2e27cc10bb11213e4cca388f0af0ce4dd0f12e4684cd7128e324948bb4f42ed2d2a525)))))
(br 110
(k 1 0 0x0)
(br 140
(br 102
(k 8 17 0x5ac9d91e24ca7a824fd3d05b8bb2ba4fc8f162344a7a8e043a7a5787b28e2ae28e2a628e2f5272745d8d15bc27496ac205993a2f412aa3aae9e84293514a5da36484b74bc2ecbf0428b11cca082ee2bc7b1711714b52f2824d49d05549d2e2938938ae51c9cafa1451ed211412ec244b10b1056962b88a19252ec5ed772ae51c2c439a72515534f517056cbb27e13a8ba824ec2ed2f2ee1ec58a1e1352dc2bc3d82924b49d56c13a26a6a09d56c650af5dc9296e1663790f4bc4fc93a8a12654cbf4cc23c2365f827e8d90f51c9089d116a0953162153484a724c5782c6c78abaa64bd2108904791620ca508908954c2c92e29a2a6978ca5e8318a38830c65ea360ea29aa28a693146c529a25b85246154d25a2a6292b7a5e13a4853514710625d1b2dc579662ae0ab8a71cc578b74b5531530af2ec2f54731a554349415142c417d534fc5153945d1f)
(br 94
(br 150
(k 8 17 0x12f28e10651c4f42754727c5689292f1454a427d472ecbf84992117613e278908d68f816d612c51711e25e08e588898b11264ed270ce13b2522525d85d51c7709da8e999570a30ae51d1724247d0f13f0a3856a2e49848a5e8f89a845c4991221c850f61ac5b427d5515a10e51c4992210eb194a21e45c3588715d2902364f90a13e25c4907124c555612da11256a524f42a82287147c47c6d1d42a6498a113e24a8d8104852e4b12fc26614d2250f25e2a621e29a5f93d52441922949210da12e122978488bf52c9080dc891b42452747c4bc4283694a2842951712f2444f9760850e25d8998f612c2243892210ea3822d2f2268785d8b909609e878ae05f13c9f06513d0ea2148f93362445274b7)
(k 7 19 0x22e14922e44823cc12ed0f13f4cc1764cd0f25eae8b111748431a4ec9fa8a27ea98b10a593e4bc304a283124e89fa964f87b5acab92504b8872752f45c4bc908aea8a47894962938274a296e3051f050cb74bd33094a8a4ccbf04faa65a4978b29455745f92146d3d1331a547c24c9108f85b91f24c8543c47cbb296042a1e5ac4b93e4ec9788713317727a9798113d5a4a596e4e8a3a2e17e47c47c9712f2ec47c9f0aba3e8b90f48535))
(br 154
(k 7 16 0x3691b25251c42818d5d4a3a2e44cad9330bb47d2d09d4e447d1b0a9a7e0af2dd1f48412e22e5d89114f51c16c59a669684b4af4842dc5f8972e52f0ae8515474fc9887a13a2791f12f1cc9c92143c23e4a413f2748908925c5293e13aad84e89714a688b28d16ec2fc4ec5ba1eb185651f21e4bcc9a9a96895214ad)
(k 8 16 0x8784f84f9332529d95d4fc2dcb309f2522e42144a48d8b62748f94712e6884f85b05994d16cb754cbd84b854cb32364f8ea9783444b844c6d2ee5b8a71229788fa4e2a6a3ae205b97629e52d1f4bca699328a9084f5930a993d0b15acb0b26528c993a1622fc9790a55428c28c87b269484ba8e06516e4e8488732942dc5f9020e6274408d12145b0609021cc5c8b3177342162b48b5a7e3049d0850a32043694a3a8594bb8c12fc29ca309f1992bc538bf1321466885d8dab58204bf5fc345750aaa7a909615151702e51714e53445c5b966a3859a4211e2ec54c7316246d3d1530498e65d80e69faa62dc978b313e9e91b2b424297a6610f3048ba520da25a8b88da9a11b10f4a446c6d4fcad21525))))
(br 141
(k 8 18 0x13e2dc9f89504b49f47c8797a12d19a2a6928669392ccb71be28a9b804b4953757c4b93ea084fc6faa613e4f52513d25237d4d63c54c4a45e96e1975050f1be2fe9bb0626e37c8789d09face3b89730e25211254c1763355f2b45ea3e2fc5c5372dc47c930e69a837c9496715e2dd530bd4dc870ad08925c5f89514f14914d3442ed853349896e19b2dca997a09699a23d4f26e318a288914a3449f16d141335350e626215b2249c93312a668b925243a5e024a329765e88d13a2bca7aa21492cc9b856a4a4d4b29314b44a84d49292626a4f8af16e5884b4ad1a2524a50b8a4a4c4494ad1452742c53512a668304a29712945d4b28a2a5a948528893342f42525e9712244985da5a3282184396930aa58cd0ad2bc9d0c10cd2949c9620cd2749492a27e9a82fd8527e2c460a4a9ea2e90947)
(br 102
(k 8 20 0x15f05da6a9b84e93947cb70a28d11944b4ad0b14d419419c58aa613f29d371022a628a296a99120ae4c9352ec4d41acaf14e4fc112579492ec5155706515a9c85f1224ea7a15e13916d504c4b0a1414e4c10afaf6bf8b2a624fd452a613d44c08112c318932ec2bc9894f4e4bfa8a1a25b466cbb54d5708994b2b24fd3925a4d53747d172b69084ecb74cc0892922dc3989315a2645043041ccad5541ccbb2721129b85695e2dc4e4aa8ae8f88f82bd1f4dcb10bb0448ca2a454d715149b8a9a729ea2e9088f2669289084993f2f659cbb92d24a8f91743c2c547)
(br 143
(k 8 28 0x4e9262765e9531664fc09f83295e4c454c9d85382f25959f5f49a95226a5fa7e0b89265542887b2964ec448bb2a5370a92bc598e604b0de3998244d172b411a24c5d8672fc3f815249a2e4b92f0a92bc5b8b32e447a4a43c0ad14e2bc5486b0a922412cbb15315329c4485d97e3985f93b4c41cc2964fc652bc29c4b8ae4ed3745d2510223c2dc15a9297e5c85ca1e5289d08b93b4f44ed3513b49408926a898df2b44197217655d45039a4a27eaaaa626a4ed2f027d4d1414955f43cbd48405fa7aa68df2f4b093924a9481850a296e16e228a9889aca328b494aaba2e90897898aa64f4b094556454d412b44f84bc6895a24c4f8b7292584a9a6a4e4a68555174a422609745cbb29a4bcaaa4227c949712c65e80e628aa495907326e08b1cc448af54c24c304652a4ad0a50ad4fc5997209f514bd45d210a54bc5b88f29a9297721e51d2d)
(k 8 24 0x9a81834d53b4dc2cc5244093e4dd332d629c4cc26a4fa769e86f1352ed1312617a59c27caca6e948948369311124f84fa923454713321ca989e85ac9f85c8b10a711329e534b74a45b53b43ca9825e5d8ca02ed2f29459a9e5a4c485db26326c597527e0a9555372269483046555c9886356b296594b8894aaa252304a54f5172b52d127091064a9e4bc9fa5225e16e9a89fa7a06525c529352620a55153d0e63797626a25213a60a7a043a7a328a526a1f49897606513f5145da7a4dd431354bc514968ae4f8ba82ba7a4b4b145c2c4df15108915524ca69634a4bf2b611256c45c9f94d27626e97a52065554b109d0ca2ca948569622fd3543cbd1374cd210c594505e85e9823285f8bd24e588a595f27217e2be4f8bc859b12568468ae2543da8a28a0b42b49f94ea98295372c40dea297a9e8578bd2e51712f56c89a42226999471474a525)))))))))
(br 91
(k 1 0 0x0)
(br 111
(br 100
(br 139
(br 137
(br 143
(k 7 13 0x5ca8a14c9d14618c588528314528674e52303e93a0aa21a194ad0892e4a518c18a9192e4580d64b8ae5781f4ad06893a28cb910d17a1a4c512c5d89b06d09b2242045692e1123282c86513b26c2b8a315e25ca50974346f)
(br 153
(k 7 13 0x314509460ee27c588589762854d09d1622ecaf16b13e6dc4ed3f0ee09c13627d4d12c194534811bc8903e8da2e45acaf16b2c45705d93e2c42248713a52840856a1a26a1420d1214b95dc5689b15e17a5293a17f21c62a7e1412ee4e8ea29a2826293f22497)
(br 158
(k 8 16 0x2ee14a15aa09160a54dc4893e2de15d450bf9165c815c5317725c438ad0689111f44382891132e5793e177142468d607712e5c83693e13e57846a8a13e56ae20af15c5686b504504568b94649d197045887275450de13a5789b09d5bc2fe1bc319160c51ac872de26c579720ae29457a6e14605728d230458d62bc9d137172a6831a7e3b814cb084489d5bc8c88715c15d4501f44287915e2b891136465372ae50c9fb064f96206b53406b2745083e88727d970c493e2281dc9f2bd23047294bb)
(k 7 15 0x5886f13e1941ad75081274a485788717c2145704093e10258832e3e88517a4f88617c0fa554509620be358ad2742b45089d2e523015cb148c5c840912474a48a212326e1bc9d86313a21c2864dc1f89d15d8322ca496f17315a5249f2944b88885e8c199715c9d09d2ec0fa2b84fa425245d8bd4dc1a40fa2b85d10e4f8b15bc26c27c4d91d15e4e945091a8a2f8c192e40815c918975dc4fcbba3a14a588632e4c5))))
(br 142
(k 7 25 0x8f88f828c5f26649a7e0a324c97048a4a5282f51905c92e12e9987d274a68a194a2969590e09d2768c8bba9649415352c8708f95117c9b9469f92b038a3e5298a14d2ee464872d25d84e51f139172c282862ac4e96b0b21029493b464a98be5cc3e88fa4a0c5a528f9412aa2ac8c95a4dd3f09b27c2e462a56062a3e1acb989f2aa4dd3f0faa688c8ee23e6882e45689993a8c92b2d24d4528da5885188f9628a921)
(br 157
(br 92
(k 7 19 0x10e1552c46291124228515147242a19511250bb1a243a7a0ee9b82b4439628c93305289591922a1643896213c67c9d08c962568610b11461e48922c688bb47c51c31454cbb1468f93d0a311a9582ec34a3e2a69284491ac4851aee1468c82f81b48b4fcb99672861169593d0861442d28f94a0af47c8911f4544cc7711914a928368af344b11bc2a62293d0d115a5888f8bd454ab)
(k 8 23 0xb393d28e5d9730bb0a1465371253142ed5113d2ce51c3c8a34ac454a3b7e09f59c9585da3209d4ac4092516262812e9ea5651c7d5bc4dc4f84f93ac1891a661691bc4b87147c10244808c96252c468b51462bc5f1bc55a7e8f89f0ee0ab47c99943344314970d14f427d37027d4d4f45884b8be9588f8558b14fc5d8c51161dd25073095962524518ab2424f42ac690974dcd123e10e4589593e8a93612b03e8c512e9593a4f84e9251242746d0e618a1534ad3d0bb25624d151475448b266146274908b147c49454d1f2aca5))
(br 162
(br 92
(k 8 20 0x888772a209e9164e8831762bc558558d2358a58a8862a529588aa662463594914b50c2045713f22a86892ab214949427e868892353d1590d28c90e13a31440852d770852745dc40912348a1b3633e95829a9592322a44468b3e1a29284d89d1a22051f0408ae5789591f2245fc40aeea98a98444891a44089b114a316715347c0c68f8be112689152c22a6aa96b12912947ca88d1156a18c5845a3e2ec438af1569182ce68845a4a22a7a27a36937050c8b48ca6a324cc3449ca562325349196920415e95823457674358bb0da4cc8c8ee14a15e9586d4d4b1)
(k 8 20 0x13a194c515a2220c513a43a825e84392b2c418a2c45f18c07d19f50c5d52b26a5894922c2f4871cc9b9770bd0a317a2c45f47c282958da27a1942581c5291422c52b13a4f828d6100fcc50975dd111769e95909e90ea4843a5616167d410712b50d1970cba329e85089e9a2504a3a4a4dc17468a3e23e3444e5150bd9bb246bb8564b09552a29995f28ec4891a8266c48d6b11f54c9d10d09f50ca998a518cb8545232d29e93323e2e28a89eb221461a4688812823a8c49769588a85a52914131454cbb27a9596b12550c998518889492822728a88a9461d5331412eca6a1a2663591f59c4a42e2615294949a86d12920424a4286d2862043e9a230a4ac96911031a5668a6e07d1464aca99a21bd1f15114d4ad331230958be0ea44b3a535192c4af03a8ca2c43989293a4dc22d0d23e24c5584ad3d2bc25c7707d3444fc810a528c9b))
(k 8 20 0x1160414b44b49b2aa2f5530cf9169184684584a52350c909625cc28e0e648ca49855c44e46922caaaa62a65ea4a11629815c3b8d214d37092a3e558485552a612e26cc520414a25c6f26e2f25849f9512924d4b99552862f89190e5dd4b0bb08d1365884d84492e28c2d4ab47cd10ab1232042acbd4cc13d28e2ec999ad50d850b109f96212d4304baba10ea6a466285bd2316a5ecb996b10f4cd8919d2ae50d250b15551912317625c5289e89e92954cc498a4550d)))))
(br 135
(k 7 20 0x29c45426e9492309b29ca52ce4f83155744d2b17226e8e895a921bc44c7b126256559470c511d494958732ce46428cb907726e8997a23e2ae2262aeb89432ba47d5125651c5394148c4482e5234444749b0b915744d69095972ad9a20d394e55d1325224d0d)
(br 143
(k 8 21 0xa39565193b0f61561514ecb10b152c126a494b27ea98a58d66889ba264ad1d2420a32ac4dca384dd3d0472c43184b8de28c53a7644cd10a993b474930b393d4ed2b14b16951c538c49534dc899554844741721535a49b94a9084b93a24c1371ec3c94a2744691d14644cbd14e9d92b13645a2228a868478bd226294558a30be26e274af0d12045383389722c2f4338ab0fc2bc4f0358a30a32f4970fe19c5389615c23a444d154c1130bd29a2ad371ecab8a74fc458cbaa64a50d13d1629582b8514af05157126aab9164acc79a254c52c24495a7a23aaca8e11623c670a74fc56489a1a177514ac9191a24749d9354dc4dc3397a31852c5ea3a4345893d24d23)
(br 145
(k 8 17 0x15f485371374ac14e95a8a62c13e9c9112b2b782954114b4ad0d15f08108121cd10814844f8538a513a28c18c4e93e56829c872424dc3d8d612113e17268b1213a0fa688a117240866c7b1acbb0872f412e2de438a74fc2782b93722c2042c88ca422de5e93e0b1465450b92421375bc21d5728a4f84397a9598aa884b86890e03447d274508a52b49f09d2ee2bc15c971ac2e452a4226e22c568871424fd0d04e9a213a458971d42749089722415f48495a6e1ac15c8716f0d6564a093710e8698a0754dc3457721a3963597614518c4dc5693e1ac312a29594349a8868c3a6e908488a790e6889729d3d0631a20b2a7e4ac90a6e23caf32e2723457714e08f27c9094a12e0972ca19453a7e3588f0b96248716328a5c4b795943515)
(k 7 12 0x4657704ea7e514d124229c3785d88b10e4ac9b8a754427e2f4274894cc5383455f2ec0a22568684b8a75bc2de1491e5155f1450d2464bba6e6293e14a0529355dc14c585454dd5f13b25c9f0a12764fcb8a9a9e8998b4862a1a1bf5349d96917a4653727c4ed672eeb58928c50c526e2b4a50ad25c26e5d84ac909764fcc514d1195dd3308b0c527c8a88aa6e344a74ed1d)))))
(br 94
(br 139
(br 92
(br 98
(k 8 17 0x139119444948950970f60ce21c8784b2569d83394b15ca111128a528454b1474494464974840f206f60d192441bca512e10e2c84b56402cae62e65086b25c44a72464908b112289825838a3a2449d0b29535643484b9424748306f11911d1ec9292b4ec13a3d8be048a323d90f2565889087e23a4ac528ae1594848e8960574743da2659850847c91594464949214744ec4cc8754c44c8e90f26e47d7706f0b20aa90f23a1e51917c958b30ee144912c40f4474948b233e418949194ac60d0f15ca3)
(br 88
(k 8 16 0x4943692b12551c092a3e0bea29512524592223a2be9188c9112663688110e099a468c88c95a3448528c4a8de09c9112524cc6f0ee4888511a4488f86722643c2c8f610f5344e8ae0458de21d2523a44428cd10458de4451f0339169b84591d1ed1506711924409c2148f88d1bd1d18b43c2554308b4dc9289991d4ac1ec7706715c0b237a2659842848d1f2445189d92b11f244508ce11f1cd3707311c28c4f09503787b19c448a163d1908e86d47c2308d15c1b83392b22a4388e8358e60ae4383395a92814c910f22045088708d24695895a2a0998aa488998f621c22a32224244a317cab)
(k 7 15 0xf64eca2913294aa86b12245415c8f847c95256339132cc20c12a41919564bb9132fc2343791101bd212b415d391062451f09095a9492e21c4545150d11d44c2cd190791514ccac8565332c2145454a14e412d191224384b90d22a3d84d513256554a9a220d14ac99a8e14246415d2b2ee2324ad1d21a9482588e88890644c1382c8d22b89147c9d03c94a0d61ec951594541cc4893b4944394525643cab)))
(br 104
(k 7 18 0x27e99a3249421c11d2564b90e27c9d44c3482cd3747c47c3983d88c87b23e8e85596648c9d1124881421d42849708d2248e92623a5a828a9c89125cb31468f89984b9568c9132560a11cc1e419c931461d45095627c1dc5589f4dcb1099aaa4e50d3341cc1ac1a54d1121663992323e899692ec2920ea2c4a488f9129d85f10e276c588796549428d77149474cd13a43515)
(k 8 24 0xbb0bb0bb1a44f94122652815cbb98a09f18a8689f945274910e605f8f650a3e18a44c44c3ca1a0a38f68f89f2562ec8984e5132f226e9d98a5094a8884453921e2448992b334445290c526609f24c9499a28c52d6904b93a9d82ec244c544d110bb8b34cc811135644a48f9250aa1d415cc517618a4cca392923e488508e226640a8a8c91d0ad0a32fe4ec1ed770ee102598732d210e1ccb294d2d251c6d4648a8398a6821e4754d24c9589f1462b93f16628ea19232668c844aa6112248518a1252558810428ab5149985729aaa99a0894948ca421024e42044fc598e648d1918a1028fa26089a8a22648a322a2aa8c5444b1)))
(br 136
(k 8 20 0x4748c4f95f04f89193b1ecc525c2842947916247468854c4dc9daee4889c99a27613b3348b27e0339426689b92255468aa6a389d8b126654d1d24c4dd130910794642c8d123a5c85285f11a23c4e85286724c6309112e12e29493226378468a526e4742b813b19c488da1ec9f88922a5c8a50a34754705711d2324ad470455471fc19c934ec0daa39190934ec3a8912c4cd09111509619c359724b95625608e574a992b474244228652aa26e8a84798a2ba34495a765c8508518ab2e4970912a21a23a89b96a2568a99a17222a668be07b4fc588cd2ba1bd1312b28e12e17ebb837176224338f60f69b862a3a52a468f813e4ea660b94ccb11dc0cd4cc448bb023ca11fc5d8890e6275153442ac19a544ad8c51769da6e9589d92605c8b115c6685288e9d82c53b19a338ae94956cb392b47c08b51d5d48d0f1231762c4b3857c4e8b127c5f8bb4cc87)
(k 8 16 0x2cc56a264a43590f11323251c21d3f2749595304649744c9883f83792e1662b43192b4642322393a2624653707b19d1f13f4542b43ba4226243a4615325613c464cd26a5651f2ac0b54e48981ecaea8e27c55a324844cc7721e0be9492209b8ce919570ae276a3819c9d90f2560ee89916378898272ae953256a3a3e484bf11f0de51815c47c6751c4a8a3a560fe46495a6e559720989564e45995325215628c9b9724951f22627ccd091aa24cc9d91521cb105c9154c42540c608e588672e5230d224c2c47304b8fe2744986b16255a3e0234348fe1ac9195613f2ac5192626e24cb147ccd04989103f8465585f0d21cc3353b0651625ca3e2ed1909a8fe2542486923248d2b10e0ee22a9189192e27c22a2ed2321c12e91a6e1724cd5f44cd1)))
(br 136
(br 98
(k 8 19 0x2528b91d08b44c8c8dd11747c3996212202b88b1229ba2e22e9482283f88b15c43a5622622e44d2b2e439962c280ee01f1851162ba2e4fa6e22e28e3787b10e1dcb908b28ab382e52b54c2764fa7e1ccb11b4b884fc9f5240f644c4f9231721ba47c47d3745cad9621623ba4210f09da1e14e9f88ca464f91f1261414ac488acac20d28995528a374284285130cc9221ec6e9362d44dcaf0915651909122651c5149b93e13e2452b14a232878931ba09b2451f11f2323341753b15548c6e92b1658545c1391a4a2a2e375530a5a2e44c9189f23a22626d370ee10e958dd484b120407b0ee2323387f08a4a43a83b88ca2e3192226e47c2f94a29c1fc2051311315c44ca727cb12cc2950d)
(br 102
(k 7 17 0x15f44c8a9292622769989da3a0ae4cd2b12951c4992300fe1a8339268a9a217c528a3a4223259a3e11516624c3188b47c3992913e53859d3127a4a43451f23216629a4fa5624c15d2aca748d0f10e2522d43981f41648d1268f91313e68829a8a8a55b4949134ac4882ac792760ae89855a32232a29294f44f410e95ada5645b56512227aa284ad3544c8c97243c51c9e93b23244cdd45cb1)
(br 90
(k 7 24 0x454204508a382051f0ce2b289a2e22647d2b1134c444c4b11713313a899761474ed0f3442bc6323a13b15e4751f27237553047cab1132bc8e8dd1d4259850c69f8a390f2262726e843a3a2623b953252ae80ea23e9ca7611f5a53112b44c8e9a24a53512b23e4a440a42588a51222e4868b3)
(k 8 21 0x22a4a4ab16609da3e4749993d08fa6e2a88f88a13923a2bd1f1d41564751f4c41d51905da7647c5152344c0a71232bc7523a13a5c89347c2284ed1f2629a9195541268f89d13b4e49191d08913a5c9334540ea19c8e92351c9ba561474ec9193714e59c95a1e6884dc1d47f11944cdd0de21e5586714e59822d4704ec2f93619c4e4998b909c93a26d3b2bd1f21e6884cc266a2a7223e9a9a25444895544c5742728f85153944c154793449a92905da265c89a92243d3d0112919a2579732d64cc47c4e96907d1ba9ba764a45c9594545943745149c8dd2bc51513126688b94644f44553b01ea2a22a5c8ab0d24d47d4ad1705916644cad93121e5296211313a9e91509a89da6227a1643fa5a5448c85793f4a4b11661191c41fc8c92d1129e8b30b154451cab2524e82725fc9482ca6e58a768a9ba13507d515134cc0fa8a859a269585147d2629180434dc464932de28cdd1569d89ea564744892343c9f))))
(br 140
(k 8 22 0x1473149e80ee504d8896b328b96931421d5108ba7a22e6285915a1c4a8a864549f13d10f2046b1454c408e1cc27a8b8ee488570fe5983a82449f8d61fca3843d591175c4a0a4a9e93113d51451c9893e56ca891522c1171d57115927e4c59514717422e4e57162427d7d09f0fea092a27224a27a8b8a8a6e4e445d4150c2868b8aea6ebd8ca9171644f435a7e116598a0a6215a11750d2527228e9884ed31454204b35c4d114312562cb88c58ad28e2053f13722e2ccc521e949625248694d)
(k 8 27 0x1132341a251c9da722cc26e04589f494ad136585431022bc4dc774a4b989ca96554a993b18d1435c4a384dcd12e25ac59423449479344aa8b548c27d5d0752553915f1654e54b1295049da7a8b81e52309fa72ac93726a89892ab615950c55c8793748ca39291394fca992d544b110f31428615d45c2cd354a44a4891696644ec4eca0a6ec484fa264f4b10449a21629aaa256422e13b34462d4313e1a2c28a349459857a7e0cd49491aa6254b113b44c282b3a6a0f29e88d4e4a4a2a0b39371e457850c931850595c4ae8ae458b89668b88b92313640845d2529648d3529409da6a2ce4ed475a45448aab24b4455251714e42b28aa7e26e5989aa4609a8a251d710a39a2afa1e10f4d52916728e4dd532c444c4394a9890d)))))
(k 1 0 0x0)))))))))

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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H1_R1_H4_R1.H3 := by
  intro c p hlo hhi w0 w1 w2 w3 w4 w5 hr hb hs h3 h16
  have h1 : 106 ≤ p := hlo
  have h2 : p ≤ 106 := hhi
  have hc : p = 105 + 1 := by omega
  subst hc
  exact one_case (by decide) closed105 (fact_or (redAt hr) (redAt w5)) (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt hb) (blueAt w0)) (blueAt w1)) (blueAt w2)) (blueAt w3)) (blueAt w4)) hs h3 h16

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H1_R1_H4_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H1_R1_H4_R1.H3 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H1_R1_H4_R1_H3.result
