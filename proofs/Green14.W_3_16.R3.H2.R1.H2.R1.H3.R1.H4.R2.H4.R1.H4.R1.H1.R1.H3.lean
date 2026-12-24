import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R2.H4.R1.H4.R1.H1.R1.H3`: the innermost unequal reflection pair
is p = 106, the pairs inside p are folded, and 3 more cell(s) are fixed.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
The reflection step (`foldM`) reverses every lane.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H1_R1_H3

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
theorem closed105 : ClosedState 106 238 ((Nat.lor (Nat.shiftLeft 1 105) (Nat.shiftLeft 1 115)), (Nat.lor (Nat.lor (Nat.shiftLeft 1 132) (Nat.shiftLeft 1 107)) (Nat.shiftLeft 1 117))) :=
(br 133
(br 141
(br 101
(br 102
(k 8 19 0x1021322ad190444c52aac395d1354cc4cd3116a16a468d514d1314449906116a4cd292a427c59d3309e93e4c42641d53546443a7e26a2224f8da2624d48124a6082c9721822a2305350fa152305312542666082655d464465251721f45a97a1910b086f244b393729d1117a2d45ca1a2aa27e5546f13d1512ae37a8e1221229fb3e252c786709a8de4457f0be07e27e37a722722782f84894eaf82249d8948ea5e851a4e24c5385f0912dc26460952276304ab27c48c358ab1770e64ed311114e49a898aaa2b65e92543cd1)
(br 158
(br 135
(k 6 12 0x2589a85295216a8892d3445e8c509da621a217a3c9525242a52d15b444c90a9276152689112644442a4d12e421417c5484b4c45d860464b16a485fd494ec0be4f8c71a2889821713449f89894652539)
(k 8 21 0x9eb998b12e49c7318b55c9995314759c919770c102185194ab39472ae54494a762761a25e89d9822a8548d12b661c4dd5728e9388727c33e21c07959d9f3249f17c324264344bd27c27cc11fc3449d95106332410c6fc28c93886688a3a7226e55cb3953276bb893a46478649532b649d310c107911e688a90de8881fcd10c71e45f15d09d92731c2d87f1462b6c59a24f813eb39311766091127226a648648bb13927d0d07303e5494ebf854831d110bd4c44c56926e5f45a98216a21a9c8830ea304b908ea229985aa520e612a3a82a47d5c45e9290a710d1bcb50b39522f8c59870732d45eb3e09517a3995d26422225a6613e939922a24748a8c927226605b8ea2a5112d2222ac8b88c954498b1654c2957f0b72f4e38c5a52258a3b3e0ea3245b87730620c13c3794e54c730750b52ee5ba4e23a56cb3853ae25345f3453f))
(br 172
(br 60
(k 8 20 0x878988e671ca989f0a69190d12323992922ac5a7e15f3250d27227243c4f9290dc5146090f4d41cc4cb6614627cc7016929ca922a9894d29248ca2b3e4942a53317c27e4d4a912a0b957d0d05107e6882d48d1aa0ce648c627e1b9190c91aa2940dc6f13126e3546360c164ab1194a44caee192098aceae89d35a534a928a58415a524a994559cb98a4a2a544b09821a29c8b90b3973454a29612a24e45ca1a2ce948bf8c51728c89ca4a18e1929a94d11a2744c86497d29a2ba544c12a4b09451494540b54c4c92be294b09452a2868b90d14945849aa521328cb16147344a2864a922ba9a9194dd3b02c98e27c87)
(k 8 21 0x17f043d8b2be3183190f34411a5487e152948c70a927c4b1562642ac6092908f2745c8b50558ad27c5cace17227c868c11526481bc224b526a6493915a5380fe324a49a231d832ba9ba7609b9352f6524869155bd3b2b618e879532ee63db302a49f06890a4546088a952648b7a1e9db3e23218e0c74dd392624645d9823545a82c972434870639724c4495192223545f0164c721c44821d3928e608c90b393f12cd114d43c31c4e4c117c6b0e625a29257ca89923545c8568b919227d2901ba6215264aee1353244790d08f305190732be0c22249a95b14a9888e89f5344c82e29890f12c4e9612b6bb84b48923a949a20ee1295bc4c8fe23c8789f156d9832423c949a21525385a8b220c5d88ca1a2ac7313e31d9f03048aa624dcb08850fa64864aa22644e826e53992548648a494e435192522e49285c8c92d44a431c9f89f4c4325670fa274d14ec17f4645a9823548689921c95))
(br 81
(k 8 19 0x9f863809420a7e68863a6e9d826663a7e438d517f0a991e1ac250751f45bcb913b3246a97a0750378c653a7e65c9b952276292649392324450d05c92915f13e648344c913c15a168de2468789f891a62318305490de43c5c8ea2fe43864825a662d46898f21e88b160948d1a6225a7e57cc784dd3f2fe3a8989222468788f10ebb89f88890ecf8608a50989332beae898aaa494b093512511ab4847a8a1229492d3245c88689f1822444c52d0c9574d14ed6724e1a217a9f83e98e05c8fe5e85c8bd3444a46f0c91a28785e98e27c27c379520b8a6eb795f76c57ca984a47f2a643cafa7e27dc712c27e8ab3e2aed98638bf8bf8bf9526487d1122953f151232ab8a6b2e57c17a6497f13327c56852972b3820464b06465374ec126548ad24a44424cc91722d406c8f49c13331cb921d75)
(br 60
(k 6 14 0x888b90176a49692f4c10d11565149da6a43459ca91723542ed2904ed352524554907d1612f42b4a90bd54c9aa6224a1694ecb2a620829a9832a6ae898853ac28685e97d344c912946495)
(k 8 20 0xa509f28a15d434688b517f2ba56d1d0892f46a8354a922a2d4ccafa9f8c7171535310bd06f344638454c92a4868d55242ee57d3124a5ec27eadae254d29098a7e8c8479291a25c8a688789f4d428a9a992192cf8a38b8945324639612ca8a8b0a1a1921a29a88a82448f192688e626ae390d5441924ed4913518e9289905527c548d111e94868aee0892f42f57117d594549351aa1769483983991a0e63f81fd3b13b1bc4f94554c2345fd535dc22a1b41b53b0c11f4398ad1fc4ec9705b8fe27c4eca72523780fe9fb16e38af9261334fcafaee2ee48d0f12cc94c413e29c4cae217a5d95521c2d44cc9f445671110b9554324292b0852aa256cd11710853248ea5215a0966484f28e27e6888f21e5dc2be234a99150e66496f21e23d3113f21e31d9f10eb3919254262262ae92a584a8848a224e48c8d14346b))))))
(br 143
(br 104
(br 47
(k 7 14 0x2ad0f29a4a43a8c913d4e45d5112e41d29a93914d444c10c12be4f83685392219a878609d2324304a515212211a558f26286084f8889563c83cb3e19227c950ab1723598e1394a4888a527a5c4368c90cd684324a6935254b7)
(br 53
(k 7 15 0x12aae85b99a17219ca30c10ea5385ed5f13229c64451a7e132a386096e9c8126ae94e3684e4668c929c5dc4e4c119a5b854c7f15319c378a7316252d993928c4b29611129c4893907710f29cb509314a264ac9290fe4e4b917a33e5b89f83a89129ca98bd16ed9829cb38890e24943387712a138992be1822795639816eb48c751c5e8b509917a294478ce252488639532ac244a595b28c19a3a8a30b9245550ba98328c9e8e94e527)
(k 8 19 0x26221e2624e43fa762ac790bd1824ec9513b3a4bb8a33b612a1224ec51a4a1fc628c714cd185c85d14a1e41d54d18227a9c851a2216a748494a31d24f53149c0ae4984aa7e1fc3a46313f28c4e49496926e52ca695f18328e29651d9f2be29843d9f5cc1e42955114d4c451ce925257c2444c50f3358b1cc0c1574668469d29a9250cd26414a9aa7211a264988a55345f43693d21a6482a551272335294ec4c4448448ea06d184549393240da48a9a1d21262594a0c54d488982bb94e07518c49ab6252434aa95d2a212d0c513ec58b72ee244a717a272dd84f52917a4a8369352729b83688609629c1bb4698827c9d8a362c7b0bd13928e93ab606d16aa383c9224c44f8b88a214649d395342dc68c24c4b5dc2a25653f29a57c3a496a8ec5851ab613e2ac518b709131d2709f316252298669320a762d350755353b22477)))
(br 146
(k 6 13 0x2b24f4668951aa19a4c4a58ad13559ca997a0394c49e8a6ab26384a56913113117cc714e1829a82f4b39592529888f14e2522faa219a30652d3b4e4c915118e2f49d9391825c8e9)
(br 90
(k 7 18 0x4e474814d1112a2e43046484f85e5294eca929c29c370a52768686b4fc4ec1ac9d9a333e9faa62520770dc478951d286aee05d89f2725d51119a3249ea1a4c4948c108f07728c669523a4152948e91924aa4e1292e46485ca221925345285d4ecc7131187284bd)
(br 99
(k 3 7 0x4646488f0be4e49d8c5)
(br 174
(k 8 18 0x1d4bb8e911114a534324c51aa3a50d13514654c3990f2a44d49894d28e4b4af89aa22c58988e9131304a68994eca708c9061825489d8a927a4a854a2205499a205770325195dc9513e264272dd8c50c162c731671313253b29c4c4e94fc0d65b866a320d6334489925e84fc4eccd2be9889aace52c2b44197a0a115a5e89ca6a6086489a8c92a55925a29a19a254730732f44fca30275352ca4a8668ee204518a9135564c19755dc1924a89f19a2fa3219210266a1a0991472be4b94d0a94c4205353344fcc144443426a54899314648c13a47d)
(k 8 22 0x4ecc91aa444528c38e91b44ec4a418227a76bd9374d44349d8bb18c14d305872e257ca395b27c4d44d53b54c4ec3a4869474d421a5a53b2b64f886aa6b389c8e9077444304434cd1354f47493e1825455365452c0dd770a951c9b95368c334182669711aa584b483057932454d3102b3a4305514d49529c334608a90c10772a4951d22e430462d311aa1dc4c9292722044e5111392e420c1461bc2e44f0c91e4832ce52c298954ec2f873183252cf825b462e2ad894b1654832459cc14ec9e8ad0be4f8464cd03999a1e42f9392522548c85a4c117659d3b15a1826493e2e428c398b913d15a64862c931924d4988399321469499a28a4a41cd69254a91111455346a95913b14a8ca1ac394e9f8bd))))))
(br 155
(br 71
(br 104
(k 8 17 0xac83249d8a714c2bc27c64aa214e9895923a4ed8b13b13e4194622a28e5644c5350c927c51cb90c925a4d460ae2a888aa3a26417a31c8ea2a24414e1691d4b44756129618d4b4325514d45448aa621821a49f5249511511d28d110868fe35e57820caf37e6a4929461cd390ae88ea2a56420cc5222a4888a6a4341cd6706096a4cc224c71464f84f9492444744a8c72ce52d310690c71fc4886295264848d7b0c713e2f829a4e1cc52cc14e4790b50b5324e9)
(k 8 18 0x9c85296b464254c90a609f67caf94e15e315110a72dc29c8e9721a32ac6489528a2dcb503e9922624c8aea324cc52cb3947494524a915d4e45c97a15e29c4655d17259c2d6a496a495710490a613b2e69288c8a652488ace11115e15e649392d5a305fd1121cc78c92ee49c57857a721f56b0648a922a17c4f85352443a6615a1120d624a519923153118b63c2b2438509929c89c8c92a43145ea32ae98e17a24a09f15a92a32544b59822e4262ae9513249e9492229a814e4ccc52a45a9d21491d215a9891914a31ca6aba3145e821c5c8124872451117a11118e5dd9524e4ec0d47912a2dc125390af68cc90528c717a9c942544ae8e92d50d))
(br 83
(br 159
(k 8 16 0x2b4534c10366c28935ac2583c8be8884c8a89924749c85a05f67d611592ba9a843a324f8b914b1611a32bc418298e6b598b1311392b2272a6ad64657711d05b13162c2984b17643895146354851312321593048519a192b0a6614622228c870e65a88893d2ba464a894d4d4a916b14b15209f2d42d44f862952b48cd17651456ad6888b595f0b55dc9a9922ee8c864aba8685182dc9519a28c4b33e12a1e4668d987519a4f8e60a31b41446489f454cf8c10fc13d2146689516b584a58e64c8428488b61cc2597709113e298be17115b264930e62545187f2bcd1)
(k 7 16 0x434214a58b0af63a4324bd8aeabe868608bb4d42d4af8648753443588717f1a22dc9559c7f1520930b91fcd102d434434850ee6dc4f02b24f4a8982335251d29a8b5266182464558991d2ae8b5864aba8688688557c4ec4282d4648f2ac89d8373169e8444c11326684b0499827483f8a529a27a8a9230e919a292b384a8cd22a9889e8e9314c119f2e6d98e66893e0169195750d0c922227218c993441193357b4d4af))
(br 87
(k 6 17 0x334514c90bd46419217a568faae8951722ba9289c827c4486d56c0dd572666682eab21922a29e8a11223c89892a14a2f4a308a9394fc3c8529460ec318fe68906264638b5)
(br 59
(k 7 18 0x3a42dc99172278c705b8cd02596e278a31323145e8c74fc14cab3441762e42ec5f17a31d3f15699824c24c990752f4568939769f8ab16e31c2f24a2d4222bb8558b73448c8730534ec748fe16e0b931c4cd191d213a1d4d118a9f85f1a32ac3f0334b7146688bb0590994649c868a624d4bd08d1325482846897527a5e8c515a2a4408c79514d43151d5743445591d176748688ad44415a8ca6622224e5188712a2b4444a110a146548992d49f)
(k 8 23 0x4c83e8a483f93d19a18a278fa17cc90bd1328c816e3e8464a368c4649893ec5a7e15b4d49f9d20965bcbf82f414a749822dc5b0891822f4a305197a0e65b8fe4f81f84b0c515228c5e95d3464f85717b3165b8608b749c28d5b0528b60ea5b84a8fe2fa7e06093edf89104ab7e1e4608991d23f92619cd102784993271c68a7e15d49c4c43a52716c368170d128c24e4c86e132344bdb8e0d113c5189628a2f84c90e4f81f8930bebbad64184640a962cbd9554fc5d95f21c3385e8fe3441114fca91a22f82f45d98d2321fd3f0608fe2e4d15dc832ce9981a24f8b713d1a22dca11762e41424f97a09f4d47d20c749674942e4574304649192f4398811fc1925ba1a19c2f88713f266498ab1ac5a8c7)))))
(br 99
(k 1 0 0x0)
(br 134
(br 185
(k 1 0 0x0)
(br 173
(k 7 18 0x8c85485c89d28a428a52723351109fa2251824444a225a8d51d21a215233535262262af8afa7e2d28e81d46283ba3a334851aa0b64f8e921c5f02d4cf8fea996b3465ec2789730e20cdb9575dc27e1b44a8cd13f1d57913f172438d12e2534cb8b88669951529c8bda5aaf857d79346bb8bcaae5794e1570632723548ea7e15ebb94e3a46898f2deae927)
(k 8 19 0x969923462140ec5dc9a8ea2aa4394d1874ed3f06485683353b3253f1a230a74b164f8cf91e25aaface0399534d4a484f9d219ad189f93b62c464bf89f99234462d491694d52307f4b462d5f59c9cb7606487f09e21d31088888a6a3a95f29a21d3f1491bc54c8f59cd982229a8c926257cb8ace55ccf8e962c6b04c48aa761d314d4ec9f26252cb583fb4664d9f13b5dc918aa862a324ec445311a29f8192a5a621313253b29aaface2983595e53816a276244515110568a22dc9da623464799216a324a104f9924ed1959ca71153a4688fa13129c83)))
(br 94
(k 2 2 0x4fc2a531)
(br 173
(k 8 22 0x9283345c5671d243cc093e2ce4d5530cd08c99a9aafe1fc4d49513157ca48b3a9613d1d4af92913a5144c49499a10f3446b0c69f85143693e8a874810260431979292ac9854fc11d13a335592143e8631394d51105309ca6a608ab1328c8cf9d24f8b921c1d20b66143e96126a8894927c5cb160be05f3457f5dc0b514a244851920f21929e93225424ccd06d192519a2578334c922a38e1d4c10c9464c58d502bc852c232531139464372439390de2d65794b4f452c5798b3351113916a272c39714a41195755709caf655c4f56909890e2e464b1651494a7e04f2bdaf4d414b3246295e28c52cb08c521c5a9351390c52bce9098b16262578c51d2bca92132334748a3344115474a89612329f85c428c5aa3a106648a2ac29f8b889ead223aa894529a87a6251c968968608b706f3253115e15a62a9219213ea8855caf27e275691574b53567c2f69a8970ee574b38872aebb95253927)
(br 83
(br 84
(br 65
(k 2 2 0x30487)
(br 87
(k 1 1 0x129)
(br 185
(k 5 13 0xc5a1e5dc19232a878d12ee1cc94869c874cca5827a761a2afacecf97f)
(br 191
(k 7 16 0x2e213f4c58b2ee19a4c8872762e4304e90b534433e43a3213126a52c231d20ec304cd27a55d1118b0cd4c49d9510a34b4544b492d2929a91974d670878e908ab168893d1a208c99a1d992b38cf89f90e4b487b464e5bb09195528e13d21c468992be4ed3125a1a2a8821d351328c8319920be2224384fa6a4ed4959c53)
(k 8 20 0x9f81bc8762c0c530628ca6864a5226443b46bb8733a6346e389f35e23c0f23a41cd3f0ec438998b293d26619521d3f28ed1a1ecf8a4abe27e27eb893d064a7eaa99f04889895a3045d9470730de12cc94fc23016d312aa4f4498751761311bc734fc61d9f0ec5546489111e6882148719a0f29a8e90913449f0a30de1452d45c8c12ba2229a92d0572648707606d1128893519239a1ec5ace27e1574d40e28788891a3044093b0cd26468856a5210e4c4568a14653f09923c4c4c906698a4d4478e91a24f89d947056a624a53f192222ae9bb57d6708788794b21c13262ac211a9a8a582fa1e64ace16a4f8e952453)))))
(br 87
(k 1 0 0x0)
(br 179
(br 104
(k 8 19 0x8a8318648a51cc19239abe51d9f0c94fc07f5546b0debb8acb465fc5cc9fa1e0378d64f57734624cbf89f21e1cc4b13107522a3244892d5544797f26615619221e9e8609223597f13e21e325730878d627d2567c57d3b17c5b466821e5aa7a296a695d11a252668a218227e9d8878be23466ab22b25fc334515dc16a6484c53b27c87a5a298a69290a4a2a3049892916a4989130a0deac85c4b526a2e460a1e27adf99f025a8e1321d53f5fc4b4ab91e0a61820164a53f1cc4d49f94d252ab852ae64cc9f0989154fd5f13525a454bf8cd4ed8b)
(k 7 14 0x14a09e13b4fd8b4c49983fa92262879820c14fc9888d2a26688ca523a425a605192ba514a88b993b4c4464cd1314a43051113d0c10c126431a6222294864a6a0b52542dc1cc99334464324950750f4529821d8262608e668c28498a763c848888982438608a6932554a48bb15d0a1132668669768c862a5219a5689e96a29a7e13d2a2cf8ad2ba7493e1191124a45d8245110ea224cd1462b4144668b72653f1d22e477))
(k 1 1 0x17f))))
(k 4 8 0x2a4c91352a21dc4c8af2be4fd29)))))))))
(br 138
(br 116
(k 8 16 0x10d19a4cc648b71562d4cb05298a11d53c1cc4ccab28aa49190ab4c4cb13f11e4188cab6434a90bea9e1bc4185c48f54c53d7f04f12eaf8479332bc9f84c83e8991b49287f15d2d49f05248f54c5252924a2a64fc831492ac8b0b708b2b422cb515e2a46094d5141454c4b7097324528a10992bc28a23c948ab4c4ad05b88f1961844e8891c4b511d16a294c125428a9f8cf0c92d45fcada9e57c2947d4352b054847a66a4947088a664943252959ca7)
(br 136
(br 101
(k 8 19 0x19acca562c82c69593d2aa4cae21b4ae89e8a992926e3141f49988d2621cc948994fccd0cd13f43cb50b5574194a32a421e0f24c5330b55ac28d5d15a5486b18a2529588752415a5b48e9835242a53d3244fc5485a8a943cb38a315a27e27c879821490a32a53d252649272cc27a0871a42c93a0d623a4394a2a42e9822b4c71ca0b31822ac5a90e10e4792728e1acc790f073052956b08872ee54c23d7f17f4dc54d3f02ad4958429454aee4e8358870b55249c98e9e85c4ab5bc274998c724665c5553731e4943047f2ce2ac59c8f12527c8786395b0a94dca6a4e5189585ba6e4a42724c92b2ac2ac9f10e0f24a49c8a927443cb5334d1)
(br 149
(br 102
(k 7 14 0x3144c8c10ee29c948408a60c10732a4a70af07e07e688533142d0d10af176168c11563382bc6b13f0b53443f8af0b43e89f2dc22c1e46485a568a109704e9763b8af10210613a5693e13e688b58af1ac5905a93e26e15e2b44dca95ac5dc9d0a64a4830a964c3584a4d119c43)
(k 8 18 0x264ab153304c589fa52274b583044e499942878ddb2e266bb8b5b262fe5ad3f1bb2d64c49f8998998c70acc116b262bf82688d11e304ae87d2624cc5359c15654cc113f5fc1750f0fc132878879423390e2dc2cc338af82cd870509a21f90e51cb3aa615f5ed370c11a24e8508b314e3c85ec59d334dc59860868926564598a931c59d535ac2d69f8c717f2cc628a60870fc2a5532fa1823c8b513f050a6e554c398e26410a53b6a5f4a9ad6dd8ab07315658c578879531374ccbb8af16721e6289b96a15e57d6b0c507a5f4688a99824dc29afe4389c8499a21f43c95913216a3f8ab17417c578b504995357ca39a23591e1771533450f1374fc2cc59cd15ecb74f41266388f0ba4dcc9))
(br 114
(k 1 0 0x0)
(br 89
(k 8 22 0x1330a7153524873268799b2fe5c4a58a99922963994713f13f10e408c928ead8a99672fa9191d05f14b0c121c6885f15ab38b3985325250c911d20454cd112327492891a52578a4821d3124654d0f15a324949550c11a2928b3859c585594c53f56c2654713f2ce0a757c5f16749459dbb15b68c4799728e5fc39a96e384384e9452c217f43c5b96148d3d1564a44fd4b10f28c494a597f21e4fc28a4f90f21c4fc5f1612a691839a52b3b6615f3449f8a48a48b51ac44887a624944e94621d2717f15951c5142b55923a9f8aa925063a7e3049992315f2b648ca38f6152344628c127a204a994723d0f0a932456ace49c27e16a16a4c4870873456715e26293a1e21e338949062b48e852967324a362c43c2a46498e57c5254704cd5f3669e9a218b495532b649c1e4bf83399e24ea395952d73)
(br 155
(k 8 13 0xc116e4186693d29c6649c8c92b451828ca70992b45d89e8514a74fcc9015e66b1a2ec8ea7e23d3309ead62666698a09e0ce6288f0b588e9029f99f2a627ca708713e49d332d4a906b2ce324568a30ad2ce1162ce35856a92a58509254f48f31c0f24789194b1534cc15440a7e2dd3d049aa614231498a7e10627d7116e614a704953d54c9f8a5ae2ba823c5098b20423c8307d05aa3a3ba620aa4e86494e5183383b93e1d405b27cc509f2bc5c54716e4199a14d27a1dc518cd27c4f4c959cd1)
(k 7 20 0x5842ac43857d5328a43c814c45154b1454e42b4a495315e27cbba5249434451a462621ccb299116e56c28d292c21d4584408988e64f9231455544f49d09896a3146489f15615294a9213343caf94d54c928478b093e13e608298ea52c14ccd16e28c28e47929324d159c34421d0f19e2c619e5c48113a54c2c6ada529f8438cd28e10eb3afe0b71d4344c913e58c7301d4a959d7722c2c221d6728e5fca995f14b18b51c5accd34573))))))
(br 96
(br 156
(k 8 18 0x4f57b11319a9b84e96f08113a23d1d09d2f4a31372d45045e93d43c4f44751331c1f49698910e4ccb188793729e2ca529461462f4c4aea0999429e91953432c4654f5042764c89ea9e50452ab219e26ebf96f2bea584c90f17a1964f8a92b2324cd54c043b0698a6e56c9d8b324629e8795f08e9a2324534b34f429a08e9716bc96946b798f0bd33c8f44c324474b352c5d4b994f29644d7914f0991028988ea7a16f19e8994a62a9213e27a53d530a334413129c2b9463143f8b50d69b84f8d132c1465849e8a5a9e4096626e4b450851a3229e32c9ea3a4e8a08cb15b1acc74fc19213d2f46b0b521c63ae227a51410cbd18ea68648a126eb28a992529e57ca68c7564684c489f94f13d28559294099a6ea6ad62044e8ab18e544b195b2464ecac98944d2b)
(br 146
(k 8 16 0xb89790ac8ae932534cc85455328a4a84e9669583ea828c843c7d2562ac1544395d27443ca5059a325e45593e515490a694719629a9b92a25651d130cb22643d4131c1469694d16a3482ba8988994d4ac5fca30b3a82584aeaa6335192e2059acab385197b27a2c209263aea2ea89a82a488c8b7a9231c95af22ba5e49589b92b594b894954451d4b2f45bc8780bd51d411243c8388bd2e23481d45e98d6949905ab4a59a922caa89a218e1965293714e132598264ae8fa2b559149345310b327a634a58cd0fe51444ca597a2a614f52c8997a28a2f82f93e294524a287927a44d2b14f2261121ccb35bc8f047a2606923cb315c574a58bea569b86502e24791317a4a9655242922b51327ab3889ab628415ab38a150443c2552d11317cb326208f254989412964f53731cc9)
(br 176
(k 8 19 0x2f45c44f8a725a4c840ab22a6598c704f9462924c84f4a490249d0f28a29214e2ce5984f92a14e6693252c4b55915d32d3f0cb29413e246569464dc5d9471135ec28d311895146242c6b3a9299830a51aa64cd792f412a5283a8a528e2f42945c51326e93a9221ebc98ea085e859ab2549510a514729a9b84c86585394aa0853a9a9f8534992a44cd6514d27e31c2ba9f9332da2ba6394a16b5352d5242664c54125a59859d3f226132598ea2ba2fe2b56717651c51c9996324628ea4a264fc59d31041a7e6697a8c82f662c62d3d14b3149ba92565412a28e84cc51d2716f43cd4a822665e92d08994f5049992d26e8e88e8cb08791e29a0eaa08bd23a65b1652c8988789f13d474a68bd0ca598998a09331524dc9f59c132534d794a3168e8b34b443c5997529e102b398aa4862c9397127e21e9192d505790a702ca7a5c4ae8bd1894743292d2641a4a94c4d1)
(k 8 19 0x2f40b231cbd09f21c1cc791235c54128a2a41d45e83a8e6514c909988f50428ea0a6e1662f44f9922a64f493a8a4c88989ba825f51d0a997a32495863a3aa88648b79412648eab20bd0bd5147326628c8789f043a5a1e4518bd23a4f48f0bd159474c74c42f45981324eab29f8598bd574594aca568c85fc246c48692826886293e0ab0a31a4d1089a824f4c74740d2688f2a488916711331c11244cc70d110cb3a922dea597a12a1372a6a096309f2aca39a22662aca28b794548ca39664ac990b3a5a0ca529521a222454aa256411e29c5b14628a878a115a1422a4569161471f4630ba14a1325152b2542a42a4991d4264314a28e604d2648f1564f88796631a0434ad772f4036898568671f4c70254ad1769b8bd16658d414654d))))
(br 104
(br 101
(br 156
(k 6 13 0x5195626ea68a68b099a5b91d264638b518910d28c89889aca4c44f51d2941e45b83e88913e21c9999a12c44ca509d28c9197a1520cd2dc9916a126b98bd2469481cd531525bc949370f22524dca310d44cc9)
(br 146
(k 7 13 0xa899216123cbd09f17c2654d08f1bc4ccc7a5229a594584a51922a294a9e0c751c324a3a9e395411470ab12631c9f4c42645e8c91fc09523c949133245d489931282a388704ca8e668e55bc132132a7a820b25e84a98e3250f)
(k 8 17 0x2ac9d17d2cc2dc3942190f1cc3c89d146126266a395625a3d93210d1d4a90a91134a4a48599468e82524f93a21cbe8a389d2ac4ccb304c8e65b8919465e85b82e6559264fc5b86b4a42f52314f2d444c5492947425211e418e52dc4f8791462a423cb314f2ac52493264156b781fc5aa929b8bd2fa584638cd51d4d054a922925597d027d7f1caae86b2e608f2ce4aa8ea684fca392726e1529682d52b6254d282525511611125e831d490d22a4a0a3a10a9894a3242ee47839a9a5942d464a6e2748e812aa691d3125298e27a16e4c91308921c6684792a1ca5189b94e1e48e8b517132541028d6f2c21d48f21a274bd0b3a7e5bc8789f1460a90f243c598691121ac9910e2f48f0bd434434cd08731d3103a83aade21d2729253c1cc28c8f2f49f93d1534ac4e8529262ca534a90a947421d2d5456b)))
(br 146
(k 8 19 0x448992625b424c264a596f2a2a390f091a1e51d2d167334264751caa08791410cd2653905596644ca38b519a348b4afa2d21462dc19c72879265491495845084fa82a686684c8b316e958e509d4e52908f09c91e28c5905944c5a45fd4913351c948a79314e56115308f2ce2c96f43c5fc4e4b352c11e2ca565e81661ac734f44a91314626e2cc4a98d1265b416a49a7a0d62552d09ba9616a4aafa12ab785e8a528c8f0a8ade3285982853d1ac4dca30b52542549ca5644cc70954a4c9)
(br 156
(k 8 16 0xb510f27c48cbd14a4ec29e4490e087204648a517a2ac324af4dc2bc55886b126d4710830af14a1545ea9e21c9d97f0fe14c5991e23a112648b329c1422f464ae25ec52859a92129204b58a5434e598944c1ac64843c5395e20d5b14a23c1bc4f85ac3529c8793331423c9b96114c3343c8a309f44c358af2f444c284af19a29c7f12b32623c5195604e9464a4878535c454c2de4e864a5221e9193128c28d8d1412522f49ead2ad840956156999664c853d290e621ab485f15621e6383ba6e11d4dd3d11d21a4f49b8a329c17a9b83fa626683593d23c0b53342d27e1bc428c71714f454d0f26e95828d2913e1bc5787f2ee5fc63852d4f434c494744cb7)
(k 7 17 0x72a461329381ac29c951245195513e2241bc991caa48728a50fa5485046d1415a42542aa91a82284990fe282638ea246504bd1492aa2d2429471ca2a5610c71494dcb79752c252c54a3a2ce23c9b89f2de2c6cf94f0baa565a4b1b6a9484a5130bf8a92949f8bd4ac1a52d08f47551))))
(br 100
(br 146
(k 8 16 0x29628d3114216732c0998948924aa62189751422fe13123d6752c5053d15d142519661464f4a5a6ea98658599652b25c489859aa6051a825756f1848f18d17a16639a5219429698a8aa485693d19a29c4a454c3093d23c59c9ea6e292a285e88f1c55113d08644c44d29059334a10a98715c4545291bc27a5446f6452b050a562260a513e898958be56ace4c462c50931146ad85053d2ea0af2854b4dc1ac2f82aa26116249510e62945e92a06791e4a9132d408533c47ace2941ac2825689728c2e88d2ba308174568ea07e0d65191a2dca12ccc7)
(br 156
(k 8 17 0x2b62624194b292a78478a915e5082696a145252598a7aee58c3b92b07f23c3147292b08ea92598e605189a504988a12ccaf12b3349908f2564dc639511423944dd0d44c4ac43cb327e3941316349e86a15286889821e2a8af2354f2cc0ae348a58692cc5496a152668e528c4c45193f1164ac7288f5dca70e51292261429593715e3349910d11a1d4262669522cc878e529c29c21a549021c4a08891bc26429c408ca1c4154429121126691626e2de2a472a9e2bc8f0891525a96e26215e21a28a3c92953c434a72a6a585385c4af23d37010aa7966408c6853a9637e9f8a143420c2bd0d10d29d3705995e2b8c701a54953c4dcaf23ca316d4ac296a79292e627c53c9f8af4dc1022d65150d5dd2b334514518c7086857a56a790229e5089baa2266a38a5a828995a06128c5e951062282ac8a896f44c9e823cbd113314a08e5037a82868e216a21ea890d0f2288518bd1534f4869374c4cb)
(k 6 13 0x23c4f4ac8e6434a88610ea0de0a91cc5e8ad21a1453106b2144c41cc994641cc612a2b88434bd1325149b86f06f1cd41)))
(k 8 16 0x8995aa68e50b093113f4cccb2562844099a0a12f4519711ca142668518e514ea8a7215a32c28c658712a20d20d2c888f2e256a722a2c49312d444c9c8053c992cc54a7215a9b946c1815240a7250413222c6395a4cca109b89953494933585132f444c5489d2dc2a4282a48c72568989890e2545199607117a504a8a9a039aa617a4e92912a2c24f8ab264cb0a99370cb2f5712a24a52b21a12b2645691314e5099a1612f411e28eae827d6159c68d2b2f4c688528444ca5129050aba54c1a4a32f428ca52b4a4816e958da43c9b89510e63a4a39519))))))
(br 114
(k 1 0 0x0)
(br 135
(br 101
(br 116
(k 5 13 0xab47429e9e93922255c9d85a5254cc9389c9826882722a4ab0ab27cd128a9884085ca3a9f919)
(br 102
(k 7 15 0x1562ba2625389fa6649ca924a15295a222240a713a4c53514f256408538ca4f98225613a8c839961444b78ab2644d48c92a23218a549112e42641f4ab0b5132204a91725e85b8b517a0c12749f14e26208d53d251554e458d1124e222959560c12ac1bca32562722c9552e4d1)
(br 158
(k 8 18 0x5485d84ad114e44aca925a0524b31accea728e9352e431c95a6227c4a81ad1125a4d49889f3144454103169392b176a093f2942943aa6a266548585412ea4085c96127e4c82cd494e4a2814a3c9520ba5d863a72889822721f4a28a91454c44c97a2620aea62b09114fc30418259a8a2949f8a29522c240a9225a4aca09111265c854a6a2625e99224e24a1565445495d4d4378ab90a1592e54106f5d58b13324e6393117518b5751106746b152554b90a949c1665c8f29c84b5272ba23a1d4a90a54442a49692523aa883c92d60449c5c51d4e56116124a4b4ac8b0a824c42a5115f4d1)
(br 81
(k 8 17 0x988998bd23a57d4923256cab89c8598ab0b33445ea4a4fc548565351350d11725987d49423aaca722722ad3103c4fc156608b95651953c2462041a240a5ab895d0814c418d5f09d28a34463ab2222998a787e064ae23446318e2e499aea1632e4a794511aa682752329e5e896152494ae9310c146453b061311554e4d123209d4643e8a29525649683049c90253d314fc4654914f4d53b0a084ea3a444d117a064966534771a323c3449f0a531c5ea9224d27)
(k 8 17 0xc70959561754c4c12c2274a28bba7229a9189593229a48cb94445349da6a28a648dc8dca5628aa489590a292b0860a6a0be63a4a0c72944e8609528c82249d0ab4b45a8b91321a25485acada5a5845843197d15a2f531048ad22e496898896929925340d153d251521495052d1414ac2053130411e2cca2972274569790429825bca4935504294a90b78c7304398ab4c4ae8a2898aa20a25c9613242e455cab06b31cb089d09f304274a9345590a4925324a88929610814fc958c74c44b4a515a5344e86497a18e8e8a08a08c90c22cd2d13a5c831c4e92b2e456a322322644b495966102988d109331c49d2512709331c9594a2ee5e8988bb474c15d495)))))
(br 143
(br 116
(k 5 13 0xa7898ac21592ac6091d098ab69c8b0a2213f4749d0b52fa929a20d6b7888a8a2e43449292727646553)
(br 136
(k 8 20 0x264504d108f30429c2d57f54c3447b0d107e9f817cad28a1664e83996add83d85591e13add9723322ec6888504e932ae8dda8a3329c82f9821395fc6705c8771a2bf89313e2244182f96629c5145495d2725dc3991e1822d49c94514c15367d7f19c7915d08f27edd9391ac2726889caee5ba7a49c152c58a08671a293823ca958c27c5c8d116649d350d11274945c8c2966639461562ec5184f95a1ac2a48301d4a91322ac2596e28ca713f25654cc517214629c4c4ab0ab14c4f81d46d1dc2ac5f344cd)
(br 156
(k 7 18 0x28a15d25a4f45758518a57d611715bc5757534409a4f48c97328eae98e5ec0555c4539a22e4a2ab22823064ecb909d902ac82e8e62c22f49d0ad94614c9e85f31d3f05b9614fcd395d2de2ee60c918ada7e08ca30a349ca286898e3589ea560b911a3c91d1a23253513f13a141584d11452f44d4ab0b71a25c82a54534e1425e8d14accd)
(k 8 18 0xafa4e132989350a50cd0b39729a93d2ea25a2ce60c751354f5690794c42a696932a094d1531414fc9a8cd3256109e84f9414b49aac2ac89888116a4b4ba8c917a504acaa214158468a3a608a08a79461465e85048f0ca29e5c89693f26a5182e4992142e4bb3045f55918a2ba17f2acb78731524c85c97a668a992d14d4fc2553505d53f2ce6049a98232496ab2574316314752ba1824c99ab0a3227a0939822dc32449cbd0c12e4a30c95642f53d19aa989685e9535bc29e9eb020bd28d2708f0c9214398b498549d710a314e2dccd345411270d10c153ca3aa23342a2c59929a95d14f2a251c608ae992514294648990a32f453cc159c15660a6a1562f4cd4c525))))
(br 149
(br 102
(k 7 12 0xc11429c89c95a272ac95704c8b717a68a4a0e66482f53913956405b90a4c8a126a2f541494b909d1595344983048550429cc9152182324a69252e224450a6a16e5ea3209916ea68c14c40c15f41694e2042f855c9d1ac4185595206d27c2f8538d62044d4a90eea9814e2bd8b1565e46b29a2842d4c52e511)
(br 158
(k 8 19 0xb4a6a61cbc9a209954d39068a925042a69c8a9a82428428ce25a574a29510d14e48f0558a0b02428bb2722825cc6493928a9398292819235a722461a2ada4a2a25e83055113a9a8ada825b8bfa621594c44c9532724d54d015e9cabe9998b0d12665cd531775741cd6716758ca88a682a58b2ac4e42d4a91a2152a997224a2a4bc8d10b91a2c0afaab8c581ac43963304a88a91572d48f19c54c6885a9522a6ae8af8aeaa69c8a691630e6385c819caca725340f48f2ae5455308117231c61d393042a4ae8639824e5b515311631c9d15b055534989560e211e5489c8a9304ba95d1592ba4c8478b924d9921c34454c6396a4d4428a9aba2bac5847aa22b22e45a93a16626a5c8c7085344c11745c45cd515f57f18b0ab2d431caf2dd11)
(k 8 20 0x13f1692665146292d2ba9a8bd46417a928a91025c49900d692982428bd08525ac08a89a22ec4095d504304548c99515342a47d0a7274544305352aa302a094d23c23c42aba8886094d0bd31d310851194d449c8c88d1672f41cc2a2a0889214a48a087749cc91511822149a8a1345250c92e22f4a096e1193042e42b4a92bab38b55342648ca624a9390c704291a2749a88125a5c823c9d08d05323c4e9512625744296a2be969a20a689d444b52ba4b49885c9a24c8558c729a2745c93525a549451114641565d88888f27431c4cd1149426488b0226a548c6863b3a5b498850b329c80c2359732e43e8ab28aa69821a22945488c9253045a9412624a86095a1820be53c2cc7349454863aca648295410ad0b3305390c12644951929a182988214c11a218e549390aeaf2225530d107e4e8428ad182274665392e5111e559)))
(br 89
(br 179
(k 8 18 0x1224d45e851a5a8c828c3992a04b28c4c90a1842447927a648ad15116f4c4438a128231cb508f17a50423c610ba1ec3587316f274266a890a2a248843891a829683c8a312221c993452506323224a2326497f1d45589290e13a2e8648d226a4089ea6219230240a4613d49499051a665049286489948ca39354b410e9692513553c4fd1955c28e2789d1312ecbd0a7a322f450525262a69820b5043abaa2a62262b089d17208f2da2d4872ee2e428c16aae90ea48654a334e23c544a990e92a662b6262999b32ee1cca997f4f4ab829a929315654702e4c1604ab9691522c23255d48d11)
(br 185
(k 7 15 0xa98304a8a7a4c54926a4644e4b49a20d153d830d121d250688cca724c53d2e260cb795d4744e452431ca4953345252c22669a94d0c72c298851525464272928c98f2255471354ed590928bd5241f42e51d04e549474ae8c73449a8aea629e8988aea724389eb06938ba89ea8e2eeae85153357cab95b24e54d11)
(br 167
(k 7 18 0x4c55d1714e4d128a4641f53f11d2a4684be828545494648a954c1463045ea4a574182a9a724fc2e42624a982274274a507d4fd1905c912274d10ae9a24e48c97b17d4fd1d5d49a8688a096a4c45489298226a524b495d16e2a51d13124a4749aac2182a684757115d54c9f821d250f29a868a629cab205dc0f53f4e4ba9725049aa3a282be9331395346495328a48c4d4ae82e4c13022d4aea92324a9860a72192a2a4a4c53d)
(k 8 20 0x13b13f46414125a9d9492ba8c89da3a4444ec534c7222989251492ba9194612d2329d91128e494918460dc2f8a482f53914915329219ca2a4a1d4c91534444ec4449d3441455d51123ac89469383441326882e553445271394fca315d17c1b8d617515307e5c84589c94e4086898e5185189386b2e4558c7494870a0a5a1729c92316e4944645bd2554ca681e4af51c304b89494ed590d10689530af324a3a5a2dc938b0aca9c8bd09c97131e604bdac25a4ba93f474a088e94112d3055729a1724b4a289c982324ac835aa2302a0857a8e9285fc51aba304a88b894d3022fe5c9454e48e8b72ae1312a4ae9394fc54d254453d))))
(br 99
(k 1 0 0x0)
(br 94
(k 5 10 0xfa3a82a4c12322e456ace1a21524e9314f41a2464750731462a56715a3c86086093a4a8c5)
(br 83
(br 104
(k 7 17 0x28d39584aa84e55b4f4ae85e4c14b44b4565392948888909eab6222518b711e91933060a3a9a874868d4f28eb093f26a102919114c4181474bd9535845cae609c953144a085a4a519a574c5ab209523c5b8a319ac28a98da10a4d4890b52b6324e953c06b5a58b48c5d455a6231696a4a26a0b5444a4a4653cae8c08c08a228296851d2d2aec995d49449427a91a22668575232a40614b4c1152324668b54c567)
(k 8 22 0x4c49694d033cc115ab093d1922dc9c9020535147309ca3248d4f12d54c4446096727427e4e474ac227e0cd0c105333447ace3a49ea8a988891724e459d234444454d0ad8ca204479922b61394fd1954c2469f9532761924e52d13d4c57f131272a789c93b2621729f8e9474a91312764649986851959d7308eab232410e25a1e48508f4f44b49509d09693d204872a4c101f4c59825494613a12a428a32ba928678952ba4445d95ab383022a44651121c2e8791922b567314444648950e6668b39112e535))
(k 7 11 0x32424651828d592d42649891d3045b9a210e274519521523145a8b905288d16f274aea4a68ace04e96a688628d12ea2e4b489d474e906092311d1395dcab3443455328a4c53d14926a2e4244c90ea2a61d48c89f1274d4c112327495))))))))
(br 147
(br 109
(k 1 0 0x0)
(br 116
(br 149
(k 8 17 0x26250492825cad16a09953c4797f2ae5b8a522c514cb05b92a3b8274cd09d2b42758b145194478b527c53c2748b316264508af09d255991a229a2049c8a523a444a90468c699a5f42955d2d29a97106588f2a4a08b50b51f4929455344c89299230a5a457466a9a5c45a4aea6288aa609f09d14a47ad22b45a45f08896a13e668549960da5b8668be18a0d24994a5154d07d15223a5ba7e169274408a89694d427d5f27e4e4c10568fa67a6e13330450453c67a669a84ba724f44c92516a444b9)
(k 8 21 0x17d474b19790ad0a219a3e8b59529b8549962d41452a5372825745a91f44494a7e196c5865ae60ee5342041029496b1294c53f27c35a9e18a2948f0445311375049c89ba529f97324aa988e89928a13a4c44dd2916a9f9252542a4a893919e15a224628770c133c15a3e89316e284a88bb19e2555d07d316544a6a9e1163584883e9524784584595231a444b4ad63082de4f88f19a458a28faa09254dc26ea98ae89f16132660939504bf8b7a7613e312585532725449dae651c294a917d58c5749fb0e0b962c2e4cd1825449c85c952a792547c19209f3145d9523047d24a65a6a0a34dc658519021460cd24c2a47508928d371312042245289f92923a3a8832444fc8f9825b8a093a10e132182419526284f88e9690da5b91e16e6486585fd4d4949e93902753c4953711f292948c12d4d1))
(br 136
(br 137
(br 134
(k 6 14 0x50a7217f3145295f19e32c59ad60a118a2bd39139534a5894a9231a14a535394dc2d69ba565a8288ad2e42d49484799e1d4c917f09c94d2446496a52c2925aaa219e6695d5e44dc166b88aea9a47d39296334d1)
(br 149
(k 7 17 0x29a664f9573045986096a2e4ab5f40ea598811320ec4593a34454819a55864ca390a524d18c9a6a6085b9662949f0de2bc2cc2ccaf2e42ac32655ac657cbb8b92d667b1608f2d22d23149f14734ecd8a21332d66797f6142c61db322fe548559712bc2c61dafa638224224c10c13149f2ee2da132a68b916d15f535b12ee14d144c2ad22743e8a682a9125491e15f224af0c5ada5dca69690d652857c66b0a1f4c984796b5cc2d57733d37)
(br 154
(k 8 21 0x55942184a29371164f8810fa09d4cc11e5acc11454e437860a822344e87d07d10e5493e628a08cf0c21d44687913a2443e8a919666809f2ac9b9423344e88b1021f4c118c1b4334a914915214d27d333044895a1523b8568a90a9314c91720ab304305452c22ba548a29924a42b637972598c296f09f31419229a21cc123c32414cb19822ac598a333c57a6618a11e2995205498a998de19251d250c924a2a24e4a295a5c82b585504c7028e42ad252d4d099982ae8598a31964e83047d16647c51952334d1)
(k 8 19 0x29a5a4b2a6e5ccad95f29651cb09250c11391332aeb48999a252c3054109d244c716655418ea094762cbe8a3ac2091196638b32d45046653915e5685589d3344e4244b5152a2aba1390c115a2bc4695233d330c15e42cd5d24a18a11e2b4b315e33c4f96a11e31a2d4b32fa2b4b903c95a5f412ebe8fa5b4c90792822d418215aa697d4ccae83a9694956f11a2721164e8c508d2d43b05cade648274b90792b45b8634ad19e5c49c8d613ebc84f99615e33cb3023c792b4c91445bc5bd3315e5498e16f4e427cb518206d3156d05ba8e4e55d34549))))
(br 102
(k 8 18 0xbe314688559b521a2846894d2664f84f84f9a2024a72688bb1922e4569954fc27d410a31a24c92509f4cc83041b221164343b89f1b41dc9f8b71562e45792e18a4fc9b87514c13a4f9821bb2b45c85693e16e688be0ad6445c90d33c2748689f98a2bc5c8d16b4cfa561420b505f14d7f0ce4f8a30a106d2d4a91722ba33d0d06d34421a3b89f06d0be6885310d20c5d89d2dd1f05f07916a2344c85a85f1464356b2665485c8b51562dcd112b2822562c83ea6a31a5c5611794946882529f8d1205311451a28693e6585589713f4340be68abe33c4dc7708b0d116a5b8868d1156338a347c2bcc5060923344b910d1162dc568a323e4185a8d132c6b)
(k 8 18 0x1311662d42cca48ce13a2249b90615e0d68e8b305b892419252c623a494c99961164949f344488488419a24345985a9525c84688507711e498cf324059134d118216a139344b36141f48f13f2e46482b447c752cca914d2a6b199b10d2c654c9fade13f23e2bc478b90c14745696633c2a4c920c34423c0bc6b0b54345bcd10d120c3447d094264688b52a53760c0bf8eac79472e2555b1262079172d899e71c5fca91491ac2742dc3ba7e514af84fc5b8ee2783455f0b74fc5f15d16a4fccf56c54413cb517f2924d499864a4a3448f19e9b8338a91262bc1dc3789338e0fc5786b33e65c67ab6518a99452522e44dca295d252172bca1a2a6434c90649662e4a3125172574c118a10d5a48e864aba1d4609a20d128ca28868b926e54c6885d9665a95228e27e66cae8a2a4a54c274d114434447926192518ae95263a3ea592b)))
(br 104
(br 101
(br 102
(k 6 13 0x9913a2ac418498a78d620c5c93f1122622acb713a2f8278499564384194612927432898a1a24c2f4a31292a45593e0b717c6093109f2ac3f)
(k 8 19 0x16e2621026086086710632493096aa64c49594a0931b479019c9325487166478c78a79261dc598534851335849486b25424c5a8c1272214958b31069f8c70f212a4389e2564944953921a052972518991528e9292742524e8c109d4944a88727c0862148f27e0c92149f08525423cc70c71ac2f4928f209531c872242f83388712b2ac4942f8c6a924d54f054a1abf82f8438da16c5aa7e29e5189f87e0be0ea5285295628c4998e0770d62783f0ba5fcb70369232624a9290afa6655894a9e13a9a8559311924a45b93b4340ea448b32464c5710b0a8e4e45851d03d31c959373048f0890ab31c4c45b08f3044285a4c14cc2746089328c1f44e8a52a49f4f42c2488c91250be2d294a9e2bebf89c94629e1f859ade25a0792742f8612522de614752cc1d44e8fa2724a50d27d13))
(br 96
(k 8 18 0x69427a2d51d55c4754d33216152d5d16144cba8534244cd2ae524312959634f4752960a14ac2a4b323e8e840ae214d52cba91319a348b085e59f2d208919d3d2969a97a0ca2e4b494aa881e44ac6b14713e226c5a925e8a5a3a25644c9b91f2942a28e97211e2cc3793292813e89a922c24088f94b2ea8ea5a26e063b169b9514744fd4f0b91754751f0a313a52c27d3d19a23e9b89e9a126a8ea4a30a04fad29aac255d1308988127c4191d28e968a48a7ad225a47866b26958b88ba9514748984746b4b414a9691315f4f492a5658c474449375754d5042f42057129217a2e86911f11e4dc991534ac2f5250cd4d42964792b27a4dca54c426a5349f1132629b85c9374ac2a6958d616f26e89a3e09f5848f93d17254cb311e09a8a618a8fa2660c9f95f2ea23cb28505135342851d31c18a9e96a29e06b16ec1a3e1724185289d23c23c931614f46688f835a9e899370990815048928d39)
(br 146
(k 8 15 0x23e284891694b41429593529428c4688e92b1925285194231216a5284b466a56b48c92dc19a5b8be0b92dc47ca6941224518daa888f86b58426e5789f13d2944ecad89eae24d51f4e428ca7a9228e29a448a5a924e4272a79371375a4a50b48ab2ba4b49ca7a9591e11232447454460d391390956f1834b4a586728c5447510e19208d224a317a1d4294b792d2741d4b715619c2e24e8ab265130b4a5a9e96628e28c4dc4e46494644896926272668bf8c72cc2ba6493752d31)
(br 71
(k 5 10 0x32422c9b94a4c4918b328c2ac79053156438a78358949312d496a7a09517429a8e8d6ba841952244b7)
(br 91
(k 8 19 0x41821a9c9291d420d2d44c4989504a9391ac1ac899462441f475147126548368a506744cc196aa684751f52c21a24d390a348c435310da05987526286a721465489caa2a6856d292ae96a7a1320be2c651c958daa695709f48ccd14d16a24c3a82e848a260be358a90772d5390a68be22636957246668ae14a0d651caea9a0b344c41835aea9c8252368d68e89e8a32262cd4908d0d64e53118423e2962653114944d4d312324b2852c4292d262a6a6a2ae4dccd13129229eaba7a15744c6694b2aa4c46492d43426251d4d131156968c95d4534988cd26aa089b8aba2613e2cd551312aa2d496a3e3252905c91329e54d4d14d50433298a6e06b5350d5ac30608a5190613c16a668d60be1ac5585d1468f831c852922a4b3022cc716620c3b89495727c5a54f56c9b85492d07531c488b499ab8857894ad2c38578910ea55a269c91212212a44ca907555c10644c56c992ea428914e429a2f92333561)
(k 7 19 0x12409489259ae25744fa2627e2bd3723e19a13e898af16c2525751324444d3301ac8faa264c9d85329429e578528de15118c9f0530af07d15e2946f44c56d5f1294fc48c1646f60c4d51f1ac234649290bd2046106b4f4b30b314a9889326e19a13e2464386727a5985988e2ac3245318e0ab13c648ee14a359350cd1412cc19c438831242ad4f09f22c2a455942898c784c94a30644cc926a8f9125185052d0ab54d2b))))))
(br 100
(br 156
(k 8 19 0x10d09f21a2a426e6386726a2a4a78a608c5d55b08f8aa3b95a054906129422be554a09233062e453c75060daf23ead88f17565c1d57f4b45249288919c1bca92cc17523c5984a1dc4351f063966ad8673362a59108f24c2249f9961514942ba929495942cd2d0c54741e50d10d12d28d3f0b54a42e5714f415a54856a562f428c2d53f12d4ad3711f0832b4958b74342f4b93341574ad2d17a16b31cad8b328e584b785acc74b45eae2292b285181d56f29e4786084795a6783a8ca11e398b983c95a5049698e19e2ccb91472b619ea78b4a66a285698a9a8a79772b69485e8750b5ab616eb4a9e1225a8cb43513)
(br 146
(k 8 21 0x13518227a27a44d2b2deb48b50cf09557cba9474b419e2cc95146146b4aa6145044a564892a1122566798e2d4c18a312d44da106392a0256678a34f4c1122126ba92a52c0ad35e6792a5151323c2555b03c844c44893254ae9752b652c51982244c728a54d790b511323cb909688944c23d3d32c28a5445d4bd0894b51304795316a4a84f0338ea3ca960fa2253d12d112518b7953172244544750a34b4611692ec1225191333cb35242e44dcbd3342f40d231c6308d25a31ccf14b2f4a317632c49823ca5aa614619ea597a2242966798e11e4992a19e9a81dc6533531)
(k 7 16 0x478a896644ca9844a1a4ac0cc2cca307511e4aa922ec2baba89fa962a26693d25a08f4c426a9888f0cd2f48305d13e968b32a28f84b4668bd5e49986127a8989a94f55c9585e52b1662be8994104aa7a9a8a794118b4b561262a4862d5713550449853ccf5749f92b1662ed1d304264a784a83e9334f54901d495585410851714f45ead62924d429e9aac24351316121a16a13e5d85ad7523c9510d1742b81e5613145dc9e951644518894c4cb)))
(br 96
(br 156
(k 8 22 0x3329e983063949256b29ad2ea32c568baad651c08f284658b3594a88a2a7a2ec44a622ca16a9e95365428d892f4c892d02e4c728c5983593d2f495a9a24aa09350958629020b96451f1429a93712b13e4c8408a126a47cbd33425a524da96f2c266429a638a1574a51022925e8458c78b30ad95613e3a94d1065248b19ea284594913e5184e89f1162e4611494945a4a5047d5b28e2b8b992d314315412926383a8cf03aa8a4798737e2e4b0859ade0cf23dc71512d2d784792b13e2cd4f4cc15aa28a2ae650431c610d094250467867b0e999232f53544c584638418ba96623e478508b32f44dd491963329e9464d51d)
(br 160
(k 8 20 0x5846693d16127a5e81735a4aea26b093736e2ae09244cabad254444ca35fc585910b352c204584bd3342e42cc7517a5ac8f93d5c41f42448f2ae27c18e47a7a65a6a11e4cc9893f2be9589f8bf9472e2b09892924ad751630ab4aca58cd12b2f4a989ba8a5754d0a9a562eca397f0b94d41729aa3e13e4c8a490209926a54d612cc1729594518e5856b0b1a92ab89e89e93213e66895a2627a44cc712b1324fca526a65a5a2ae09aa6e9e97562c62d6114929e2fe9589aac259831c59a7a4aca798a0f23069f92b26a2645853d47c2544ad3d161524629968e81d45d9474d40b52257128a16626e9a866aa6b48a494a23e4d4a4a8e5e82542549f1765b86f1472944993218b52447c29ec58cb524c1ad25d51d1692a2296226a497a54c44c9b9531965285ca3a6382e45d45c92a2842d651c3cb169e94a6741474f58b4744f46396617234844cb927a4dca9889a8a2449904892a4d457d132f4214cd4ad25)
(k 6 13 0x6693d26a1a41524084f5352665eac22644fca985153d26e644679835ac625755942c22d4bd5c4a4855811ea484ca56ba95318e4a84c8bd28c47d4b0b54f42e29e95d1373353553414a4d4a99472e228cba97a31d25)))
(k 8 20 0xa0a7e4940949693d12d494b314925a548a088ea4a63859aa64ac9a82d52d01d53329a5c496a6a2d44698e13a1694d4c727a4b52514926426a969020c723e4d5252f4534b28bd0874cca944c0de548990b54accd0a315a44c2b44d44f54d53c6f19a2f50d0cd1612dc47c0de5b9662a25ea82196514a4a661965144b54d15a27e66932166434b50a31410bd47d3f16a4f48982446f1265e45e82d4ad1962dc8143454cc70b34cc22637a6a9c806f2dc19a5bac2a6a9e16e4c8668a493f26421a5e8c26584f8644ad196a696a13d16e5a85a95a2f46284593718a32ccd0a31162bc628b508b2f46392344c53cb996126e2cc91a6627e2b4314cd265392a52903b96e3345c89910d02a49291f28c6390d2e5830b513f2e53d26a27a9580a624a3097222ca0a6a2d42a50d132575134e4a1056854cb5544a28cd53531)))))))
(br 153
(br 137
(br 109
(k 6 12 0x2b41ecc50950fe5ea9a14d0992f53925cb48b39370b32e4535692de31c5bcaf139172568890b309f2a4c913934511)
(br 149
(br 103
(k 6 17 0x35e0c14646394159c2d8835ac31c21d670de1fc418ab1665edbf04fad6c786ab3e58c59ca6aee222af814d27d8109f574db8bd26e0f859d1129a6388c9772224b89b96b2c663c3fa724782ad5f19c0c934a4793969d4f)
(k 8 19 0xb5444688c916626e2fa8881b48e92d55cb38a926a51cab28a608a086092d0b510a4b49f604a28558608ab4443a8bd1a21669495211e2f45f63c2ae608cb31e668c78ab8c79566083ea9a3f856468a52054a9a3452914a0892d4a88d119a9b8949668888894d5044442d47f1a25c8c913718105390a2ac669b708f0ce54a6e57427c27cab102be8c9444c11414b4614a6894afa92abe04f95228a5048563c3f95d29a3783548f0c509f5649e94117a51429442aae55494a6e12923cb34e45dc2b460aae1723054d14d16569dbb037aae4c8568b4a4a5dc4649c982252a691e2b251caf96526a4a46cc9c827972bb89a92961427237925324a68948671ab2ccd132d4f03f8ab088aae688b915d254a28aba72a684e45aa22316a885ca9a222a086494a18a2cd1961411955c61cc91a2252afa4a0b30fc479470d12acc796b4444e453cb519c444d55a4af))
(br 154
(k 8 21 0x9f1190c14445acb495117a64b1a1a12a269c5bd61304b4ac6222578b196915ec38b7aee192cd94d06aa52544a0aaa4749c8b48af32a584cf85c9111921112acc133e272ca8ca8cb27c8f19f272a693b052c8c98123d39161032ab097973c8f1726e45e87f4e4c102f4c13229c98152423d4d1251c7584a4ad61821524e4c90534642446f32c0a9089535cf06127c6491e18eb58a68ca93e2accb444156659a2b7a8e0d395d16f18e6092523c444b18ac99251860ac21854456b0cd6a46aace5548e93933c60432d77054947584d112533c614c90c152430a92a521a22e54d15535406323c5385f0de29a279520c112e5497b14e2ee64860a324585588f70c5c828c8b0b92a4a5033982c7828ca51826881e94d1dc15ec799e19e0ca8a6184c10cf28cc28c28a13256f2aa584948d127c08d3240f4d128c0e4ad11e19227cc10bb853ac261cc11252e4870871a1464cb0ad19214a5cb4a354b34e54f)
(br 164
(k 8 18 0x2ce6885689f4a40b352c59ccf4942c2305255bc57859cc726e4f9810612969484a9a264864aaa2ca9c8494be9372ae6496b2825544097a04fa526598f0893545794f1824f49c9522ea544ae864a72a385bcb312d1592822e4c11292a5570b78b7982c596758417a184c12ba9289297717a2cccf0c5151595392d28c8614c194b3044c8ab18514a2fab494d27c1924e58f33613e585472cc5745a9452bc3047f18f15e3324dd393442a40a6608a29526286094d2b42b4314a918218e4f96a3542a4629922ea0ea5f4c728a5c851d7916959c629a2b7812ea298e5744f84b8b332418a6395d29a1f4bca7266c23d6333d11)
(k 8 18 0x18f0c1b1e704b0a728e9252a22ae15a32cbe8abb1e608cf4440aca8a55ca5b1a2cab79412ba28233cb78c92ee55d6316f28a5654744496ace0992725351d05ccc52be8e9413049e96914159c5645ca4a13e32413e8e883272316a38af2beae864af6889a22ce2ae8e93b15d2aa4e4cf125222648678ab0a10a144414ccb15aae97b63c57a320ea2ac46459d115bc648af09ba724f4a88b1a5a272a79a25489289c8304b7ac2146ab87715a33c0cf585774e51927a051464b294d4942e64dd3934429460952ae97a2ee16d2c64799e16a928d10cf27c28a678b3296d495519a2f529)))))
(br 149
(br 116
(k 7 19 0xbe23c17c9557c3798b11621c13c29424a4796a304d108f22c22c6f0ad1dd4f12e11621d3f02949a91d29a478770891bc4388b53c60832c4f18267cab12e06ec7832d4f12c9f95219a172274950fe314648b52bc1353346a88b254648a09721723b85691e294a893918a304cf)
(br 109
(k 6 14 0x27d4d09711e5e82854d1391d44e5452ce4b49902bd392cc4b9311854fc2a5692ba325110a994528e598c712d534ae8bb1422b44b8a29922f525)
(br 102
(k 8 16 0x534c12be4dc428ad2822d22ba8c81829eab25043454d2be23257a6e2e427e9b95f19e2981faa688833d774e413e11a578b921413a568b94d42f47110e18d25c990971761029b8b93044a48c9115dc4e4649371a226a9489aa4a0d118a1680b9525e4b387d0cf4d463c9f44430a4d511232132948234651b44a4951562e48529c25c214388993445e89483f22c1fc5695635aae19215e5c88b1820cf29d113541724999f09720c1f4558bb12615a538be05f2f4870b90ab2f47f0a70a72ac278538ab1fc419a20c558cbbb1e0be46492854a622544d4244a73449fa9e09d4642b511182182408d10a94c410e1b45b07658c1823a8be10cab27ccb)
(br 158
(k 8 20 0x65830549324928494c11810c12a45793f5444fd5d0cb504d114514d305310cf1726a8ab8d529a26e2a698abe15733c5ad5f21c37e65aee9c82640f45aa72579b30afa724e857b1e4fccf857aba156a88558b562c12cc114d0609a2af8609563545f029aa89723245ab0e264678688c708f2e47f0b9167344ab1aa2ee302264ae9772becf85dd37102354aea7e13e679823c82e4a695326e15f344558c523d390ab574658c91513541a29c85790a2ecae8c71565a8af8af89f17c17cab04b94e678678462ce2eeaf89613e2ed8b3045d0c10b967c0fc0fd374fc30433e5dcc1054aee598bb1392e55f1aa2f854b922ba2d5b30608b917d870a8b0e5346f15f1163f82fa47982262af8c727c23c5485cb0e57857c5355337e6cd571965585288b0c13542d431c9c8673043f93e2cccf21d11)
(br 172
(br 60
(k 8 18 0x8c8d109a91d24aab9822a415a948c1262a685689b8b92a6204c78ab053112af84199e6086893a0b312c4f8af1765a8608a719e2ec3f44412e252598a955ca28ce25219e2baafae61f4c284456b4dc4d4c512953c98a722224fcd515f068885152ab85c92957c6390e19ec5831c875dc57d3916918257d8f12e097494a683e89ba3a6089894d27256a9e12e27c558b319e111272678a8956224c11aa2f88c8ab0d1254638b32bc8f0ab0893045043e8b30c74c48ca7e0be58c55b1e15f1395dd2913f5344b0468b224c418c91324785589d27e2cc648369822b49f04f9822e4478b313226e68d3f21c304495511294c49a91953ccb)
(k 8 18 0xaf94d4c41525c8d5192948548cb4642b455ca69821726a85c96a1963046a9925d84652513235498b4a50432c495a53442a6688928cb46432d31131354a0aba1812ba8895329e26e54d390428d14e41392e5110b30ce688688e22ec284992d48c92d0afa222be5c9522d22229c854afa46496967314302af93f15633cbb8ae89bae68894f1376cc33ca791962c33cafa7214ea9982ab812a29c5c8c533d1914d4fca093113f0a92e42ec5488f0bba7ec0a6e54d1105aa22578d7a7219f444a0931272afad622216a5982ee8893157c598599322acc109fa6e2e44c898951534559532520fa9c9a21662ac5289d18e2ec9f0beabe27e53cb91122649c98a6584e8a90a94a45ecaf35487))
(k 7 16 0x9a8abaa6594c10e2182428c51328c8aba5227ea093104d4a9827c9d184a8b026086889f98e55d5d049aba54cab88d09f1f4b51652ba4d4a9444444d50ab8aba6a608548d1544658aba5227e6a860a621a2a089485ca32172252344c94944c833d512b4a093112953415e23ca935434431d310aea9aa0925064aae4945da3260aea4a939))))))
(br 101
(br 159
(k 8 25 0x13b0334a79322e4334a9464204c918e2c2325451314dd5916f2625e8d52ca19a5acb0a6a04ed612d6ac82e53b3246ab16316a49374b4b394d0608cd26e325191552e462cc709d18ed188ca6a59c51d2d5042049b9a213517a2ccb9096ac22cc335312a42a49f0690fe5045f5310d50592e4950cd0cd31498a32b18a4937232db88cb522626884ec8512d2a4a88b528a6485d93718aa6a524f47484f8a29692a23054918e2469b863857c4b204325371aa98856a3218d28c574988519454a41f47526a31ca6ac6132a38bb08cac62eca389f33428c4a49f2ba19a5d8c928e19a3a89615d08127d234f58b16313e19a31c358b32b45d8be17627c874441d427cbbafa55408eab8ba9692ba2a4bb8ab8921d49ea6e0eaa693b0c95544dd3117d1112323a959068a7aa8821cc74c56b62c2a29e9692ba5b4aa93168c54455d292ba4c44ea9e3a51d)
(br 167
(k 8 19 0x5e93111928a534ba9665ec14948d8328a534a89595746682f4c159c9e9390112478ab13a51549172598a3a321aa9c8514324c1525670c1262564ae8cd1892b29c91954c192534c10c92325e93e928e90b30a91d2a4866838ad2604a8ace9482ecb18a8aaa548c924a304a38ac8c12aa9c8bba324f474a6a26a4c474a3a0ae94a2f466a4a2a2648a8a6a29ab193d1692a2325290a896f0715a5295542cc749292ee4c45e8c929a524495354e42c22ea4dc564ab4c428d392ae3a55d474d1)
(k 8 18 0x59c2f937119222156cf82aa9193d55c15288894aae4659f58c464a4a761454ec4644ed3158d4705f11127a494aaace51c9dae62d29b88e90e4f831d3113110e4ed6725a167344a985f49459cbd0bb96704b31c474bd13e3f8bb95d13e4799f4dd5f0d7a925cc6cc7f1661571fd672be1bc1fcbb16727c2ce31aa49593529294d2ae4e4a392d2329d8a08c10c12824b48c89a90e598a395211e638bd14734425c438c71fc30492894aae4dca391127d8b04c5492cc21ca39a22f59f1375dc08c0a308c88a6224696ace5cc8cac60814d45d85697a21c6884a4c72d44646485e99a0c94a55910e10e9b85556758c9f1291661664394d0ea2f46394618214c9b87f0cd3441f0aea6e1f83b8a393727c27c63aba54c2f0648fe2e49c8a90a4b165dc62d674dc4f0a6ab21975653b11159c27c438950b331c9aa523162923a93b10e1fc4f94613e2a4cd1bcaf8e912d6f)))
(br 155
(br 109
(k 6 15 0x2a20af23c1325c8d62f5390c917a2989184a9450a6a691106e12c9f89f2b429a17a9191e112b393149427c2f46b17c31c23cc917a1d8bb83da9e3b973)
(br 104
(k 7 15 0x4a49299f2be2bc9f8af93f13e8882bc43a2204662c62d31494299732f61924e5292ce1921d2988749314e42f9415748f0e92221729c89894a17aae892982262a493f20c26264a5a1822a4565391750d0a9aac8c211e74820d111d29f862a5a27ebda3a23a3a4224ae96749488874a7e4b41293a419d25306a78c709291eb7874a7e1fc2f45f4c453c9f86948c77)
(k 8 20 0x51d112523255912952c21d3d14f28c748518584c12740ee1825a51d11d17241851992131324cd4449685c83499a2d4628c94a4474e9064ac21064744a4c9445192a42ec4f9551d22aa518a610e27c1464742a4cd2b431487444aa8d51d2408518a7952324aa8e911d18218a3042f8438c127d8d192539c70a75dc2242f8ee4586b4fc0a9464c9282474475311d21aa3a52924a4a833c3d98b444558a306b2ba2943d89e84a91924a2d55d2aa438444af232a4823a608a919caa8ad15e2e45f2ce4798e2322722e4cd12a5d4aa89c8d54a44e54b27a59ca382ca50a7215e649292ce928574c125211ea5939474bd)))
(br 167
(br 109
(k 3 4 0x27248d25050a725154d)
(br 89
(k 7 17 0x488b0935305490ca54ca28d53244e91d4943229a96f0ae9a25245e8b08b94d4564c11354746aa4a9c814e8e94704b92a648a149418a47947304a289c902355310c901d5253048e9571523448f1021926a89d1729182b53906aaa65449fb0616a24a6489c93f2e4b4861d3915a4c553292ac8568d559c2ac349a2948608c9064982544b0ab25143048eaea07b1922045198211e5e9472aab3828ca9959304ba8a92b4292649354e519)
(k 8 21 0x48c05f59d6148eab24d46494d0f4112174408932d43a8c52ac2ba9c88e8ac9354e525304304a4a466891e2a21a29a94928a3352915946412923c74a6a147344948ad17611e64a4a16a3b8325311d28e83a93527c515192545453f060a32172304629a248c254628af1762d45c8c91a24c4a693d0ee3a54913916719a6aa5231a9f95213247423cc927a4c46a94d0d54a47493924a0cf304514c908c982ab94d1aa3348e95106a952948ab83552910e534a92329c86a97225274a6a19214a4c5391253a4bb892a9a0da8e817c8f11d55ca99873049f89292948cd129c29a355311720b9355290ee344a89390c1474060a926489e89d4d4324d11312728e91e2ec11ee7a8e928b785bc4b947305671524e5191531252724a45d51d1525193f26a11e9e8cd20cbd)))
(br 89
(k 8 22 0xf24a4649550354568bd4fc634cf2aa51cb795f12d670cf0c92bc2bc5d52c2ce32457a5218d59c57a4a0968c91d254316054a7e28ab799219c4189113e57d8d2aa66c8e8964e4579461824445f08f24a60c948bd1322b45195736c0f61824a53f1463542788f08f27c62d6f19eb386aaaa27ecd91d272438176444cf1294e4870354cf26251cb7b1619e8895f04453133d7712c57c9492517c1725d8c967c27251d352ba57859d9f15e1825dd590bb21c21d112728c852d3527a5dc5655f4740852e52509f4442bd2936d730b3ac228e969312be4f40648c15249ab1a5643452959c59d5f033d8d59c51a629294d1474e53b)
(k 8 23 0xa908715919a5c8c92aa3a5292da4942f4648a12623047492a16315527c23d3116313e1187f1250a8945254968a662cd193d2aa12963cd14d417c4f80583b33c98aa61ac21c4953b57c18d4d51914723288a7eb382c6445571922526893511e13e5758f59c4b94b09509125ccf272a4818889131053051b1621ca396b4444a5a30ad0ed3f11e1570be47b1eb3894abe20ca90a2a2228a628c936c0cf4d46898f2be0d14c52919f27692ace36d730439525794e222047b1e09723c5f18f6bc27c6f1b60beaface5396f15e31d97)))))))
(br 104
(br 101
(br 159
(k 7 16 0x14d29210e10d21c4693a1522e42c8c22644c45d0591ac648959370d644ab228243421d4959c52421c30824a725351d0874344c49ca7612327d671125184390d13b29259ca31674dd290989615642a52905f4e53d0a31792565b85b9524c4538959822d4cd)
(br 183
(k 6 13 0x14d4c45753926a554276899552ce4d5572925042950d2522aa192a09310994e52304f93b2aa58d6754c3342542644a84c91e3993b49547)
(k 8 19 0x226a091d25652444c9da6e1129489b9254c458c6355748c2ae9d95351c112488a509155c4dc2cd9f28c548226518b2608648aeaae12aa39772c60c94f4988954ac4ad6706489f67cbb92b1394ecb189e478434a9a5651c5ec399134dc67167060a562ce4ac9d23c9895309daae9b9470a92543598e10229a4c44491a3043041ecab26411a4294e2b627c539613247f00a54e4a699f2ea438c94ac4e53d5ec4ac9caae1572cc4fb2614ea989dace334358beaf84acc71262ce1824e8a327a4eca385d0932548f0de1462ce48c3250d55c2551d0960dca701cc9e91e9586488f26aab92322467c3f08513229c264cd15209d102ab8612624dca3a72063af695939246448c59262560aaab886899334af8afa26b193e0f62042e93111350456d0d046a9a3051d14912b4e44dd13264254c91fd7f)))
(br 146
(k 8 19 0x28e15123d2b0a35241ac2e4a394b2de27ca993909c8b364c9e88927648cb494d57412aa3a92ac94a028c8d535495f42e45bd4711f1ac66ae212b1af15d47d39564274b30da334489320a51591a44c93e52c26e4c9514e4664685595c53116716652c8983989147c44d3909f2f6958a50730c114aac97d2b62bca49392dea384483594a33469262a085994108f4c41ac468a712a1f84785c89327627c2cc4795e4285192a318598b51440af226358890fe1348526e2344a88f264c9)
(br 96
(k 8 15 0x9aa72272a48419392e444d7d13913127e58c919475055916314948c9c93f28e23c9aaae13f4e52b14d14d1374e52b0b3292898a6ac21135bd1f11f2ae16b5c51311358c4188fa5651c44d3911f5bd4112b2a614eb09371069893228248c2f289a720c99574dc98ab295827e4c95f4e44e53525651d1f09da264ad7d09f1491524a85484b13719c41ab228ea588f9460d63429b8bfac22ac5ca26a694a2b63160a90c247a5656c418b35645fc29c1fc2ad1f1644ca721325494944c4e46b0691320ba4eb2a2262cc8f88fa9651cb905c94a274408992545445c9610b08d620c53a72226a488f08108f62d37053a6e4fd3128d1d)
(br 156
(k 8 21 0x52c0b8a9636caf56c2995f13e2ac5753b55ca9894a7e1522265a46d93d2cc334b91568f8538af1fc2fe44c9886b56c2399724616608993a5984720444c6b0378d627d9711320c44c91abaab89f8ee09e0c927e54c9dab65987f0af48ca715917f4fc258c9a2631c55889ade116a585c4aea3a4c55104b57c204224a526248c56c7b58c16a4499a8f9460a51ac408abaa647c55a5651c21c4183b8c911a1924c8832242f93114a2524ad4d15d44c13a518c54753704885791f28ca992368c1d97f1062cc9d82e4874aca386b09936c8f09f92b0d65389590d2629b89b8db23c1b60d666a564749495e0db4ac9d96626e09926e44afe1ac534574bf9120d69195e2aebba261294dc918db5bca38298ba8992deb18b3066932bb8ad9751ac1ad1d05994e14a204890a31322ac6b44c234db47cb7)
(k 7 19 0x2a444c7319a4c8ab1714d49d81450d0a50af2651307f2ac4ec8f5040d6558559020fd510b32de2bc67c9f88159c23c6b14915e8982249fb622bc47a6e9480c229c388692342e88926a11244ca50b4a08224910ce55808328c4a912156a08610fe11e224692955d0db2565748994126a2882bca328e36c4c4cd2264c85a8668a32264693506d26429d230db2cc3f11d4a43349f8a71771774744a44b47c27e25ace2964ad131ad4d)))))
(br 100
(br 146
(k 7 15 0x17244c1cc8f92b0614f45444ac8f44c08d24430a92164b92cc44ca58850cb0a5922a48e6282248a984795727c23d7f08533cafa560414ac2897215329639a6247c9504292a9b8d51410b512a3885056727257417d5b17529267855d2b44c5054b2442ce5991f09552d310a318b296988af16744cad0564a092a52c8f0ad44c44d1f17514944c2255927a28d710ae91e5bc8f85ba2628cb3304c711f073172cf89595e4dcdb)
(br 106
(k 6 11 0x2bd2b0cd4342646f10d24406e4a97915e1828987f1221124f4898b716b27a3a889af253a922564d5510970a924529)
(br 156
(k 8 18 0xa70850ada964dc991ac54831c55ca74f4b193b11e6089b91f14e5682d4a084ed5b16a5c9491165987109f93d15e55cb320c2d56315911f08919e3053f26ab195311f5dc57852cc9951276ad96603b966ad8b512e2b4b929c4785489f4dca3028caf8af08b55ca714147d0d0b5146408730448af2b494a6e23e29c9f05393728c29cb72e4cd10d2462fe5994726e4ac4f996137063aae959615ac33295af205794eb8a1a47c2f652c62a3e21a63a8217b5e4b79634d513)
(k 8 18 0x1bc1bcb327a5bc1785313f1fc12a538cd27c5785385992a2f8398a71ac1b4598cd20c654b5a6e0952cc8f066a329585984cafe21a4f8af2568982ce4a863af28c88c92b334a888c96652c9e8a095f44c54c1cd3729656c9593d2265e44f467a8a2ce4f4a58a0a2612a5a8a931c2cc8993728d490b38b3a46a491f059ad644c9aa3213f18e8c91f5e41668f9492262924d5b51134f541584c102e53f26e518c693d4344ed352562a45249e919252282488a0982544464a89415e432aa49512825a8449292f223c9f2545044d443579086a825649e8609329f92a27aae8b78539414fc21a9faba13229d2328c9bac21222a49a92b16a5bc29d2326e8984fd4905853f29c751495bc8989f01f8754fca385f2a24ac89abe2268c84ac42abe0e69f89f5042541b812a37a562a48c8e627c5189591944c995accb))))
(br 96
(br 140
(k 8 18 0x2e8a296f0a2a564c4b094956422654ca72dd4d0a9aba4e5ad11f256d082b29ba9ad1816644abaca833c4faae2569b96f32a51c63410e95ab219e21d67146152114cd12b58d3f0bfab289ad60ac89f65c0e4454ac51cb3913524499954944ac54d4d12b5acbcb122f22ba18e9ba2647ca395327e0c747c544c58874ac5fd131522656716328c29a2aed0a562569f84792a14ea8854b2a5e42ae4a9794945185ec2549f5746594731d592941d413e9ba2633c29412a4e8c518e288b08cd1461630e51322c1f48112b29a22d595745e421d6b0dc99a19abc8a219a25589087204274668ba10e4ed59043ab258c9d9950875e4a508128c31e959632768994e9a8ae94d2de5848f8c719e4ec33c63462a9a29d5916b2b25189b8a723e4ed831572d6256a483f8cf31c9d93544c1744d4756551d)
(br 152
(k 7 13 0x272504a6a3e32ca493228e0a74e53f47416610e628954746598e2d64f45597d1415146388127e4e52b08929a928475490591250950e44e4ad092314c7292ac8958d226426e438b093718e474952a4a50b309919e292bc89faba13248a56494d5)
(br 160
(k 8 20 0x9d5f4a995b28a12a39814eb893914621d612c652cb59472ae32d351354749293d0a68c5aea5244097d0a6acea989d2544d4bc8b93345155902954713ac989719e21c6695f4942942554d2fa4582057b4f49ca56193584b38409450b25f4219354aca595744c55c2a623cb093b296cf8a4aae4c826475156a385c9494fc5256f12b57c2724c93d14644d1f02925156b32d3f11e2ac9d94b2be5bc8f8b3839a3e44d6128e55c8109f947146a48bea264ad1d2cc14d52d670bfab22e42c25bcafaf64fca5a728f88994752451ccb1134f444c5eca6ace5649e9394ac0e6a393b22652c56939494c7)
(k 7 20 0x15325615d4ad372c20132ae8b915208b4dcc521d2b2de58559052d4d27663823d374ad1311347ca509b98e2ae58c8f95f2765352b0c5525890b30a6a6e959495c451c598898a93141594dcb091f44d5d06598a2cc28d1f4fd1d05355b2da1469f93b28e55ca9aba524a592b4d45845251327a4ad79095932928d5))))
(br 152
(k 4 7 0x15a13f27266a32504928b5)
(br 106
(k 3 6 0x1ac2265495f2ae48c91)
(br 92
(k 8 19 0x8d1525042cc5354111315e2824753f06d8b32aab3847a26ab9374a45bd6b10d4645296e13f153504b596e12a166274b71466d9320949612569f96610d4fd412fe57ccb02540feaf93247d4d14d48c1889d36c638a394a0ba2c9490a55652502ec8d28211a568a34a48e8691412045296b2d414615f4eccb56c8981bd1347c44d2b08136c58c0a924c8e8b328c58cb728ead8bca2615a4f52b11f36c10d4d47523a1892dcb3152234529476549b83585791328c5682f9b628286ad6538468349515e46d854ad62f25189f91347432c8ea821662b45d147102504a52d42920b7245712cc959590c29b64acaca822462a60754fc899220ba5a9660eaa48a0a56408cd264524c297149539)
(k 7 19 0x32c2442964c95a1c465a9a2f2ac9351122566684ca52046436cad19a4c8a5534c50c54a45184d4335291464f8ab11a29433447929264cb053a6a2240be53a521c4564538895ac4096e548a6a824942fa12246866a9a5444a426e27c898cb11e948992b4a3b2a2a2205591572728e952294ae96b24a504b5)))))))))))))
(br 137
(br 140
(br 102
(br 94
(k 8 22 0xf63b51b276266659430b91964e43e8c916e28c0a26784aa2a38c94932a085c8a18a91124b87290f1322749b12a11e4f8ab1272663b4a309b13a9c8a689d9da8d8e3097246534cb1272dc91055499274289510ea1e44481d89d2a2224554b90f2c289535e11e2e455830d4746c5b8cb62c13a478a310f22a4c84d8a22dd670b8a4a3b42e45199215e28ade24446c478ab1c63e8a386f2463247184cc8f3b45b9521ca4cc5049d50c710a284e93e20cbb9324d4a19511220a350c5152526a6784e95238d2106796f1153b525186186a18a908f13a454448c346c3b43713322a4584ec495292464792f22a2987d08aa8a1129b8b923623676895a524c8679152de2a4458978221ac4dc3b48f1724c8ab09d46c710ed12e1b43f89a92121e1f4cf10f454a32844aca4825446ca69512857d32a5843258918550490a2a1324bd5d0a34d42564785355122a5087309526a4e84dc8f2de4499e38cc1)
(br 100
(k 7 17 0x16e9585495a15225a13320ca93042f84d92e12e94856c4fa664592312b0a491eb88c10b89524c877282285151951491dc4d4a3034a6a4792a5384a89aa5221e8a8264a71514a45ca664485684a92b09591ea28570ca4dcc115e6781ed1b12323c4f88d9422149285088f28248caf3b4718e5)
(br 118
(k 4 7 0x91af646caf25e2442bca9)
(br 114
(k 1 0 0x0)
(br 144
(k 6 18 0x1c62ee9c98228c6584e4578cf1725f4719572649b0cb1bc5b8c2957494275435042653b15216128632d3327243c9b825d1b07516e27c6198232d4724a9a951)
(br 74
(k 6 18 0xa4ac2549791124c8912a233d4d030c75132548514a45089f1153024949194525a4cca884b11b2a2455291152dd2b12b57443d4104e83582866195a1f4539370e62e43598267899a36266548a6a523a8e30c328535)
(br 84
(k 7 12 0x8924628e4a54d22a14e24613a8aa52b084e891104454b88c31223883e8c530415d2da4c83a9566553325218213e30462a362dca74454908a98f4a429a57460a362d6938e31292751109948d2b10f18a14e8888da520c11d44888f2522524b86094e9989491238d35)
(k 8 22 0x11129c7192506282ac752b429c9d3043e8690c1224578a392219e0a74443f95650a66272a78a3a6e4f8224a74b4062855a222764ea664f982284618b722c03d2821844491b29a5c41e5611d49f1221a450a1e9a8b913215a1854cc7184ca2a558b915e222618b719e18219c568690fa24419ca11271412226793727246c2bd3314e4ec5b923149454719324f862850a2a94848ca39322dc454538e35342c935033c9f1862dcc11723a829d1b27211b12e2849f4cc3158b17238d1104d51b6c499a521562525086098a1566588b15a2e45b8da13e4a43051519e2e4718ee2885ac46c514be91b535472e248c9d899a6a132a79290ad2f61566083e91e2bc9c87f59c4d50f27c51cb7186cd84cd354b52b))))))))
(br 114
(k 1 0 0x0)
(br 118
(k 8 20 0x2742c611e938548aa91eae92b0a92b44ca5e43c266266389522a25094d3022649aa365e854aea5a42842840f64192b15a0a35843c9325ea5e11e2b45ed3312f51ca48ab2a45451b45419e0a39365091b2c28a8ad0cf244bd13317a1c4992ea5a525026d2524e5691b1525784bd150a3a5e17b2d22f69495a4ad152844950f30c96826d1b11e29c448cf186085584b309149429c534ad12238c2ae49c9592e4bc9685493629a5785792229d1b12d4955132488921)
(br 100
(br 138
(k 8 19 0x5388d8c12f456d250304a895929a56860902505670b388b12a6097a2a42258531c0bd092ab64ecad59cbc8baa9e30cc72f6b88a084eca0ace2f69998e2826591b14e2646d0a9044aa2151272928c35c426ccf31c598810ad3056d0c12720710a21b43598e568a694123628253525099b129c8552f45356d02f46d1c5712a21392b481030ca08a0966448751321123895111b204ad14d1b4610752a217a60952a481126095125e5c5674b417a4c85ba4a12a5684c8da12a6193314f18118ed6856d2f29e4cc9daf638cb18568c151431d0f063971544998e35b4089304a79512f57d5644a49c94518b18aa48368a7ab25e846c6d5446b45eb7a08518e36ada0c75c4a28929b109530d512722e22a82d8c70c71b4a48c2a685e871a9a608a214e2522d83aa8a1325e90f18e4cc4cce32a427c578a90da544b8b0a4b52b0c3137504db)
(br 96
(k 7 13 0x2ce23c5e42729a91e998730755149b827ca946c2a430a5a14d5dd2b1475442724b5350d626e3d84ccc7151294408611321429ba560ea14a51a92041a66528c724a0c22f84b8fa5684f8732725399e11628a53850897a3a2a42a4bd4cce3)
(k 8 16 0xa70bd4cc2b4368bd29e11b29d331c654838ca95bc10f2de8da9a22ca08cf29e3988782a471a36a68c20bd33ca692915238c568db49c21ea69252da4283093310a38c54a3a23611e22262a4e16625ca714d0a6a3649c9998a21eb684c97a48c4cce32a426a56cc518e24e46d2b24616e7190a1462565252722267a8a0b92cc44443d4926a31c8e99e11d0bd2cc5399e19e3e85e9129988e899a6a548094bd19129a9a8535bd31a51443c99a6a10446c99a562669b9521915251d31423643d4d23a42a7212e1661324a4c5204388584b3149314529222524d48909a94e95862ae209598a59ca7252a889989da9e6382a29989114e2649285c93b252b88a4ac25983698e24a9599e06959c53c368c75345bd3736d2d)))
(br 98
(br 101
(k 8 17 0x25a14a4b52110a10a4d86393a09e559722444f84ea221272448b14e09f14d10e4ec4ec9d12b1354ec8f22c5346113318322c22d3b08714cc729431c4b84ac611164f95a12b13e3091528e5984449f0be55827ca509d25a408bb9411844cd1d12b4445a52129cc10919024846085109d14d1a44124e266888409111841bc4b53313b4744b4750755740b84884a0de1054d29422c4753314f4a44f0f2014c8125c4f88f4cc45451242534bd11115d2245e91d2ac1b46091529ca904888788b49cb88b95742cd152d2184888c125a15d2825a49d0a91431524897a5148a8be98214d2b5110c14b44b49ca3aa484d81a8de17417a4d93e05d5745925a90885022d411594453307f51c275210bd2e430a99afa04ba8e4fa364bc878909c628294827427d4d1849398117a4a4569714544cd2d4ac99)
(br 96
(br 76
(k 7 14 0x21e27c5989088b1421564f8a91a32cc5914928a168529211112a41ecb31f468ca4a3a23a1652d0e353427c0faa091b57446d5922222238c8da9a5f42ba535492cc96859a3a093a224e91b2725744e48aa9a2d228ea68a6aba2692d1334752b5dc0ab16c12a561fc5389109f2ccb7848a5e43c85)
(br 83
(k 6 14 0x10229a27246c25a9c852a361ca6a504ab93e32a2e4b313b2a4294c691b25a9080fa9991b1520c22e55b19e9a8c2a824847505c9662ac9b856d3527c2662ad5729a95a3a2561452669a8a6a564f92f13533d11)
(k 8 23 0x10f28653c9c9571354eca38c7a8208f13e408678752765295a27231c95a3a19e18e2a4ab11d1743688744433c4cc2de9990f29a14a8da6a2365093e2b60674cc4b0631334ac6b041a662953b04e94a8d89991b574c7020c2598e438638c61d43d89d8ca93b4d46551127ca918418e23d3313e444b305d0888aca3a5090e2443a8ad0a932a4b42de9ca7613e2b263a9a1355343b1210763a94a2cc1741751d1591520fe438e32043a81d43691e12c2c8ad18e43ca5099902448732ac8b03f84924221e4bc7188f2361ac4e843a761fc3989d89390e23c8b0a78964ec9731ca50874443184eca525610e9789d88343c21c8f0a218c488ad20423ca28ea1025144796629e4bc7b13321e5a443d7f16923c53da10813429389ca2210f56c38d156ec21c2b4878be4e8238b324e2ea8897f25608e71a5e11122c0d65298e3f95604ec870d65287f1566384b9022743d88311224431c8f33c7d)))
(br 86
(k 8 17 0x2ba17a8a88512222a2b29589122c22cc313a5092d2922cc1425e81426797a3c9490bd204888679271161849109114d2864cd452521841851522259895a5a1491225991b2224e813a278d20fe4d8550a12f49f26449cac92b029a8a23c46d2b4cc2286786d0d23085e8a525249d71052a668886f0fa638a28852360cf12e2947931c3089f0da17a4885093a4b5351712a20af204bd2564d42bab89510812725c49f26a1986388a88b0c24f8252845fc9111b12913d1111111114d0cc8a91d25a49d491275c42455d17a4c85ec959062644488b13629c9198614d4a44c8c723a1025e8f2548488a789997a9c92d1151222f54d16f444db)
(br 136
(k 6 11 0x46c28e244525391514ad331452645249c84ca569393a282122b591b186a6813c4d49f5349389591630cc398d04391e26442a665484bd510a95a4272a3a6a36d1d)
(k 8 19 0x147054a9aa289594d0bd09d48545504514b905ea8ade8a68a6ae228491ade2920cf2945e93316b4acad8b321ea0893a9a36c14a2f467a42918b89915bd5d25a08789b1525eaba8e8a392b133264142274bd14a2048e8750b326e083274810b32563089b9424caba1752e4408a154423c284c719c20c4c93523a3d821e5d55d1324792209908f26e48aba26650887aa25485e93305289d966b78b7a6647852463ade93863a2a4dc3da720b323c8a92b071a6a31d0f24e4285484d4b323ca888518e96a5e12927c5289a93914a15b2e4bd09f2441a4a90a55d43397d0a94b40ba60d5d1842045793a061604a889d2524285294e998a89351421724782f4a5484429860ad8a54e4684bd2ea5485d29a3e8488574912725e8ac8448592b2aea424b4a685288a97a534a12651b)))))
(br 96
(br 113
(k 7 22 0x2643e91e33c1f49d0cf0942f897899a8e2365547d24e0a31f4cf0478fac292116f0941d85c8a22a424e6792f66c51c4292217c7511b22a17a999591fc28eae94d24e3384bcc716b2b6c79a72f641892892921264495412a222c59d1515b49d7f088ad649423d5729a45433d270b746c6048aa5e95856c505150ab1322f5334bd630aea5e25c2ac9ab024dd1d)
(br 103
(k 8 19 0x4e899899a561ec9b9450ba276a397f16f43c575212545bc06123c4084b28a568ab1420be254508a69984094e4fa6a099a6a4842050f2544ac43d6f08f2749f09f56c274ab2942ee4a8bba425849909d95b4cc9b8a70ab2844b41ed332544cd2b4742b40ce99a561ec4aca144416f12e2944ed6123c398a614a4093713a15d0972ba50850a564e8878f24dc20c8113729423c8794661890835a2a22a9585b0f62749905291e3e89393711e43cb79121021154ec4557b2560894d53924e4795a5e824a258c32764bca194a1334ac3f814c9706b30cbd13e4744cd112841f4a305310628c4f81d86b2848f04e81aca521c8ea5618c574812e41069589d84b27c4ac8104ba56158478d60a623c23c6b1465295a0871ac4086326a5046193312b4ed5b09d0bda7243c1849ca76568b613a2043e827912186495112acc7)
(br 138
(k 8 15 0x26e0be93aac85d25a4ac5911b5dc5dc598955340eaa6ac20b61423f93321e49c85054a565243e8ad13b29c2a44fa9a2424a9412942fa9794124240827c9514232c07f564ad16640851ca694a358ae9126383b8d989c8ee99840a1e4ac9082b47712a6384789f0be18e87afe23643c4b12f2920e6a092349c05928c9507320c4483532a21e3b83b84b0ae4cc57595139484519422662b2106a3aba48c5bc3ba922fe9595a3f89784bd5d18e418878b20732764c93e4e42b2be93b2724bd2b2745bc0a22b4a08862540feae8ad1647d0a6b46342b09414940b23e9851522b457421a9a6188b1d4bd)
(br 83
(k 8 16 0x474505210548c343c43ca507d276908409569a82a92101d49d8a2b58ab2b632c4441d4a546d351215649f14f055a6a8796f2ba246a496614d46d2b0811522b44f87509ca829585985591e34e958c795d2151108f09d1664fa3a0a963d2112d081224272bc87d21c8e84089f0a944421ca518625e27cab12e4e813e1eb2a13e654850c613e4844aa762d627c204a319651c8894f25e548c30b305d1169c87f05127c9687d242558971d41523188796622c1d440a764445283289d05b23c9f13b30c614d533)
(k 7 14 0x1861664849911e13e2ac21c810ad30d3509960c0ab1d535132978144a78659021022d230ade9a8992425f53b13527616f2050f15a4ac4ad473061772049d9a12b625d4156413eac88105189f1844584f8b32ac4ecc34d469d2b0a92651d0276459961164c92b23c34e60ccb31c3e88329406330cc71660d65243a93516660caea5e27c2e49909f4ad1105191e25e938350a324e50812c479426183b966264bd)))))
(br 92
(br 113
(k 6 12 0x5c4574998ea28e46c4c92f282509511450ae95e4bd3309d5c46b09d0a121446c6f1524bd2701b5332a4a6aaa0b72bc928cf4845451d)
(br 103
(k 7 17 0x5449517a2720ee2691d0da4c8618cd895a664d44ad6b13b4e43d85e936928a712725e1669c8750ee4c85e92b25e8793a25e4d4244994b42cc6392b1e42662560c693922554bd12b1434ccc706b43c31c92863922968a181a4c70c74d48f274ad05ea8214a1324e87b09589b274b097a11e36a8e28e0e63aa6a09d2f451d2526a19d3925a90859caaa5651429c3c83d9271360fc9d2cd11)
(k 8 20 0x5e813514a9c852a4a90a8e4bc8891d0b35bca68ad09a9522951b2b653859a5a2364848e8bd25aa892704bc92836a2228c28d1d25a5396626a2728ead2254568bd0a1a220ae90a5994e10a5289ca3a1225eab618e15218e9d883294888479860a9444630ea1dc11e8e9831124a84b847a1e53c11e8d8975dc0712944192123c294a3122378cb2f45381844e53b294b312d0bd2d2ae888a56276908852649d4cc544c98a7829297aa2998638bd60449496a8aad823c50d4f4b43f8a7222bb8a892d2ee8d8538a7952224ba94112d5454d24612b4cc46ca925a31c6d8b712b30c4cad215653ca696925a25a4c94149d29)))
(br 113
(k 7 13 0x915740a2488a94cc12cca8e615d152a38258aeafeab813667a8e4ac9d97f26692a422d655c8d89b2c21c4a68aa952a88929332766042a5455bc58c95895a36167266574a8a364f897897ac25347512f32c92a2a02448f27457a8e2dc3a84852529a2a4a8a5628c5084895b4bc2645c52546d27)
(br 84
(k 6 14 0x1152dc4585ba521152844f88106d95b31c29e3eade11e8d93311b25e949125684bca1252484a301648f454cb1320b89212a28a9961329986f1864e81d429a97aba8a9471864a49b)
(br 80
(k 8 18 0x1221220fa0f656856d432de1f495a663424c8914e41f5250c707d5146d33c8d850d514a443c27250c8f2ee2ccada6646c918b72524e80cc494892b42b86b16e43c5189d99e2c21540991b48926e53d2f1375144bcb0a6606d4bc9ba823162052305bd7151c156b8a5e5852557418e928619061d49d13713b4949985684783c95a43d5d4bc26494a36bd93908f11b08dab2478da2b22649b9294bc514594bf8189320fe458358fa3695a4e4494604892722a26789b92f272b8892252544a28568b23c8165592741f4b74ac1f4cd847ab228c918b748515)
(k 7 16 0x13a19e2744a8cb48424228ea28ad33ca692325e9393209b97933cb781284d89aa28568f20b24e88926465a7246c49c1812cd2727430a166bb93a26e8e9350772b42cccf4e45dc9c8cb4853312b4a41b4106978116c0932369392043487907958420c8793a08315a5155d1b62dc27c879964949c8c750415a28c26c9599e2246d9322c26589d1c40da5ac4e9770cb1272756126e4c82cc99205214544e551)))))))))))
(br 96
(br 144
(br 163
(br 113
(k 5 13 0x508b594e678c70390ed16a274ac99e1f4658971521325391e0a733c4f14f2365fcb7)
(br 118
(k 7 12 0x12718724eae8a92c62eeab8a4a2a0b22762ad8d2ee4f449d252aebe80e6aca4aa28548ab92528a49ca09232eec5a2209d2a42753b1021934ec730a92ba558ae96a26608f4cd8b4545a45482394e204cd5845146789281cca755cab0912d2b08670ab2cd4b)
(br 103
(k 7 17 0x771592f47b0a616c12a16a12e4c8ee1ec3191e358204284bd1dd3b05e92a24a5ac3397f52c4e85b08f4ecc70a12d623c6386b20c14c03e4789a8e62044e8f616c4ecc527c5ac9d81ad4b23e4a88f0b6538504888a72fac98a08bd5ac2f54526e3226aa5604c87326e11e5a98a5849a92527c3584f94e08e27a1b48119a1384b831453112408a713c2921e5111aa9585388f0cd284770c331cab)
(br 98
(k 8 20 0x4c9964d4a1a6e55c4dc294cb27c0734dcca93e57d110c711e3a8dc94b09c9328893551449c9e89d94b11e9b8f6157222aa94504ca8a52c638a594ea0832c4cd114dca28791112644dd1d64426e4c96a4082e93d0cb16650c548c72662d58b26e5c8538b50fa10627c9913d23a20cd109915d23a6892e14a2a53505393e2643c8b52044ec3a98e8d8a084c8a098729688a8a2942968890f5ac32c575394d464dc30b4aba49c515116d4296bf8cb4744457511150cab8a293d09f1129a89ea5643c11e958538a111e2649f21e8ea3613d23a408cd0da4cc538b32e40fed997f09f14c3598e2fe0a727ccf94b24e13ebf92b27447823d7f61c3343f8a507e6884f94311e27849cb1a868f90f62cab06711e29cd5)
(br 138
(k 6 12 0x24ac597f2964dd410b5a820a2505454e418e5e93931aac85495931252453ac209917a5844949f19624a87ab2be8b58b599b0f22cc159704a1166a58cb07d33ac88acaaab08b095f11ec582b2b08d12aa284995f51d)
(br 83
(k 8 17 0x52d1119a5c457c63d3518b1fc7d04e95d27a3e97d1724dd4113519a08f1022249d52c0a2a593257431e9a87f1f45cc1458d2941451161413e53c4ac4f8991b42e87d575590a5a820f29a92a2aa29663c8f0952aa4f94f21e8e84f8cb12a264ac91d09f53c3344c89543c4794b2a4334334a91611415c44e47519a878a090f264a5811e4f98d32c3a94b08f4ad8f0b093527a2e56b26ea788d9712968f867c1711b47c23d4b0892729a87d2ac4709508f52cd5)
(k 8 17 0x9f1e43597a0ee2e8398da0b22443a8fa1932f48313d0f24a84a87527a4783a85758b236688b511b0b72ac284772f45741a2ae8b546d1109116a1d45591e20446c5e92a12a4f44095911b2f48898e4482a51126a0972255d2ce5c84e4a18fe2ac1fca0a6e5848d99a2cc0b70ee1583a8aca76cb83bb160ee8d81dd971063f89b98b137272a5ac68f8cb02ad1f1dc418b0855a1e5984b996af82f45b91d12eb092b2d632c6a93753c13326ea09690ca5f4d112a5545a82445a925132999664f862cba8bd0c320d1f0ab43c4f8cb31c1324951123a1324584a97a2669a81588b2dc2dc7d2460bd13e31d332946a85c89992a2f4c323c16a0faa093568431c8888d9615dc27d3511b2a5791772ae9c89a8a1932584584a95a44e52302d44caf2a19c93526c4a48619525e8585392825249189cad25f4a5a3a0fa264d54f49d)))))))
(br 118
(k 7 17 0x4452b09911113d55d2b26a55867050c55d2b5e44ac992ac2ae55a922a47515f19324e5593527c07f50c9594f2ae5dc8f9564d491ac62924cc8305ed4327c49cab27652c928912ae4ad4514b17155c29d2526a7189d89f292564565635841fcc18115352ae20c528992224f4acae22be95a3614f292939632ae264c995f2b25849d88f95224e8a91b26a38d0f)
(br 113
(k 7 14 0x27a24a18e3e92e2c28a8558b714e31c22cc553c1469c82ac7d25d6714f16e59d9f0538a79562f8a914f55cb3b1e1569384cc9aa3a4f40fa3a83aae2ab8a913314f4ac9d9060bc8faab92228228295a4e157246bf93527a25693a721454ac5055526a2fe2f49aa722a41f55959c8f16708b17a2ac584a707d2dc2dc9aa4aa787f13c2844a8a093b2724c82049953c6144e52b29c2652713912b23aac96a494cf)
(br 138
(k 8 21 0x10f13b1372ad1d1121ec29c870a723a2249f09591252c3e97a21e10c8e94b26447458c14aaaa829b8a08a794917a6bcaaa6e43d6b14123a9d8aa84099a2f4c693d2da62545033d4b23e5ac5e9552e659c9593331c16a5ea76ac8aa94548d3914514a10f1f457d9b2f44ac9c90f0a5a76be852ada1f5594940bd2657121e6240a72d633d4f16a295393064ccc489c9335dc6655f053ca135222d3331e5fc4cd770feac9512921422a457d912aa9e8aa94f48c166ac9732be5ad0f4742cc9e9375f561)
(br 143
(br 136
(k 7 13 0xa18991252ba4f9330ae93ea28ae9334f42ad412b20bbada2eeae8aea86ac8cd26a4f4342ae967515390b89694e54b0ae95f1a2a28cd98e1a29b84dcb495127c544a2b3660c4195962c4dd4b58c46ca294126a5dcb996313d57c50461a6e26e4589b95952d55)
(k 8 20 0x2b2b88b68bd4e48789e8cd040a7616c35840916272a589694a08969c4fa4a6389caf60ea2962643429daba3353917aa285ec274bd94a09d5ecb707f565392769b8ae85fd432b24f8a1a1e52d8b5046641d47d0f634431468a8a2769b83e8a796318aa285599a13a4ed994e41ac999710c71f461b1607d4e44dcd15ec0ea5654534e45855855b4e5ec5388b29421e27d8b2722ba4f4c74941e411ec5912274bb8a927226e6797a9a849c4cc0fa3a89c9a26149d09d62c478b317226662ca70a733cab05e87d1ed7b0a7a1e173275394ed352960879734ecc595f1794f430cb94d44b5595c45649e932b085085388316d3142950f112ac8810d114e554b88c3272173294ab09f4dc1029ca6618a3349e85293a2253b0a50a529c6689d1a45541dcaf98603d1dca70a727c30c9295559c2be61a6e2be5746693934419a4e5554cc750a91a15649c97a9a8ae8bd2651b))
(br 153
(br 103
(k 7 15 0x1024d424a3353516126e9c84e53531cab14a2f4272a0af61354e54b1374ac6a89389e8b3823a8257d5d4ac2d84f8f613a2daac95d4e42845389c97266825d2b1565a54b444274b0a7616118552d4f07b2765ec4fa722c252d5f1374451d)
(br 98
(k 7 15 0x4fa724ac9a91b0cb23650c26457ca55056911b2bed793b1352ee1594dc9f14b2d2afa3a67c54449d3733e1665c88e98e2b24d4af89baea2be8e89398eb4a222722b22e5991a732a60d372ea50caf896a6aa782b29b98b2ae2728d8321774dccd33e3f85c8aa88dabe4ac505392b267c5b51123c12d31cbba825644e535236236af93e18ea7863a762aa55c56488a6e1526389c8fe32a5a54f15f29e5ca3ac28d5)
(k 8 18 0x7529e444a08ac91b27227240a3a04357d3731e3542649b8afaae17b4746592b53c6a857d9f5042949ca7612b152c7848a968891e1724dcb091b31e1029c8fe1554d4ac8a92764445dd2b23a4e49f08e840911164a5ab22a42f48928217a0ea2be1c89397a9a8990b311630d111aa0b915225d1d22229ca50438359866387b19a3544c89517a57c4ba824786bc8f4ec155614bba6a4ac4e44d4bba968e8438a51ec2c29a88eab231c9588ea76478bb95f4dc6aa9e0592861d4418cd0cd58c488d0aaaaf9391fc2f2449270bd26a668b195f29e4b92b2761328e850c8e89729e4ac4caba55559029d554d44ad41286444445591662aa4ba7215729c4d4d109cace50d1127631ca927c9d)))
(br 158
(k 8 20 0x21e55863ca7841abe43c4fb425a583088abe43d970be937296a0ae221e4444fa460ae9d824627c5e54110c3a949272c18918d65e8c19aa2d62722f835a1e26e2468795f60c2a49191e2724fa3a21e9a820cbd0b09061ac6588f2640b2256359a25c89593b23a43d49027a1e5c5391fc57c9a85044c88357ca793521e4e47d055d6143ca788f123204a9157137342afa2212a524154a92ba6a8102444472a45294127c52d2d29c296a089d86859914aab98e0ab62d350a19022a46393514e5c8548a52969b9230aa88f2569b95f13eb58a496d2d29c9450539392961fd1d13543d1b1570c707d4dd771352acb884f93728a28a53abe2c691a220a752c5995d354c514302f55550cc312b21e929390a4a964e51d14e4b429cd510f12a2466a891a3a12a9d8b094b2f45849f2641aa9593913e1029b8c7444cf)
(k 7 12 0x28852a820b91528e9021494744748119ac4829d1d5c4172a79372564ed5903f91646c538ea2369a84ac9d08b474b6a2211d08b4d4a90d11fc4493e16313e55461a8613b2c2a789dabe8e8a70a74d44b43a8bd49429c4dd4b24e1124dcc709f4946191d444cf))))))))
(br 136
(br 141
(br 104
(k 7 15 0x25e4e41fd6f11d27216a4bd4707f5bc0fe35ab65385295b0472744493e13e4bc5a856d2f29d3d15f07f29c604a49a54ac1563f8835fc6382d54d0ba5f4c09450a14d46349c99a47416a95a7a4f82ac9d10a20c4b8990c76052f3145142657105516927c52ca2b1a1f46695951c1425a44f8a38eaae8cd2963062654518a26659cad93729665d4d4e41d4b994b29a27d3d47c5340faa68a14aced)
(k 8 19 0x1fc0bc2787f2de538439961dc4b8c903f94e5b818ca70a72942f23e877266ae91e25e2564b87719621c5183f94e13a1f48f26425c1dca70a72dc5f08f8448a652465a6615626a5bc8f967069184142185350ca0c2c89374e42de9aa921424ca66628324b4949272288ad8af96911f2cead93708eab699ade15f2de47c31ab61cc6488f61535133564a704310a4cc64ca72d418457c9988929c9384e53347c9e899292ae93e13a10e4f4b78b589e18c3b867c28a9aab6b593e53853a3e25625c256ab8a726a4f862943142b78c909598a13e5384394d4d4558e31124781d8634bc29a9ca3e9989e8a498a16429c752ba14927c314592747191f264a911f14e618628274871920c213959cc527c534558fe9980c24ea6697862b3e2cebf8314ab25e324a685589f2d4b8a3e0575831448f1565fc284448509568f9860c27198e0bca86265712ce08749cbba96296b58ad95157c55d5902a54d4ad3d1454bced))
(br 153
(br 149
(k 8 21 0x334ab1521965f4a70ab0649870fa2cc8b1525380a64295632c19c6584c91e6293e1025c8d563c2ac538c90fc2a4c793a156718a0838c09c718b32ac8f0ee08f534a713a69d8f73c2644e862912372564a6b1e31c71b7e26e0a632cbe81a49c95659cc384d4ab2fab491e1665cb1e354638970ab2743143f1c6d784e855ce309f4dc448d50d52758f17c05591619aa398123c429bb63cab8fe07d2ac2ac0a64b996174bd8a138c24e68a6e0c523ca915d081274b30ab0c52ce54450823c631849ea6e5744dccd1924f8274b30b331471972af8b38a70771670a6a4e4e4ae8970b6b59632961dc8f04f8b252d5f28e5584781d93e4e83389397d5ac810c0ad65c847a6e3542ce438b58831862ee439a712e1dc2b0532ac1d86731ccf)
(br 154
(k 8 18 0x2a227c8e89c856d2f21c5689f33e286b78c90b7ac63256714b316a3b2a18e8f85484ead22944497d16921c58ce308f2ce2245991f13e514c917b10e5cabe13e2e49391f0b493e21c27cc5186a286294731c284439c6a68b782dec786893a5ac5a4ccabe4f84f94e38d6304593e3f8448c78ad2f257d631728f85989f09729c910b315a978538688a72864f87f16731c5bcb493a3554713d2a22cc6389f0f218a54a3a2de0fe4bc8712f284a884f91231c18e9785cc9f5bc9d0ae8a1ab6534a09512f2508b918e8f8b7822cc547c3148f0cb29c5312f38c6aa725584f85149f1ec6181122987b14650ca487927c24e4086e2723e8c32ac2941dcc331c1c6508a5172204b584b18ebd830cc752ccf)
(br 164
(k 7 15 0xf218a4f821cc55a4648a684383a94ac78c908716f10e6293e6386489f67c2964e4aeb1e598bb8c734413a638a097d27c649120c955c3582193e25c29a45ade344a713909c98e336a389f296b78cd16f29ccf8fe13923c649c60b3aba2f6c695b28ec886396a306648590995f4a0a5e18e1ec15a1dcc712251c4f8cd2accf)
(k 8 25 0xa68ab8b7ace9c99b13d0faaf89e95d2fa1412ac634bc23c32c9719ea383d8ab19618a45ac60c533a5ed3917c2829c97729625c7f06314d614ae98f3160ba574a108f5ed1d0ac96312f19ea38c916b16d2b465a721815149c9435046b4b78a95d45057d169495671954f48e94d025cc5897ad61acad59ccd8b399647585097916139014d6b59cb79272b45a99e474a387f2ae4bc17c9785a99e4e95628e47d4b03a916478679c629a10ea597213a13a59c8729a2accb57410e5bd672ee52c9b98f23e33ca6af66386584385594e14e448459424f8c50ce17c9782f89f20c61409d31c9f3065358f09d12f59ca6ade9c827d6312f59ca6af6316282a1a3a1392741cb29a559834e460d7b3161568e95f296aea3e688628558c517247cd108f9561a431d2f0f62045c83e9322a46a88f2743144e8d55ecb3))))
(k 8 15 0x6895f56c4c8c716a1a22b64584586289a93a6895507d2b42242255f574ab15d52d1f0d125ea486389a93a0ea688b30a514511f344ab17262868ade063aeac595b25ea4a8e1512ac358432b69582d4ab1465143d8359471432566156b23e2e24dd6f08916a5598e28e4c87d33c18e4accf11609d0fa9588b14219cb78a91461ec52cab23c56d2f38c524524a387909f2a54505911f5156f0a51ac47c504913322aabe851c79514a4848a9611228c5a8a4a8a5695608f2aca384296a9584b8ab38ced)))
(br 156
(br 138
(br 149
(k 6 13 0x1992ce2ce48c18e87a9aa28c3a9e29e0fe9d9c646c23c67a6e0b71022144c9b9192a28c38fe68c29abca1e29a564b505099e6846287f31d2f)
(br 164
(k 6 14 0x4dc58547087a9a514b88e318e9d8b39512c256cb99552960c959d3b46c0ad2f53b33c21d4f0b39473243ea4a4b465427c4c87925a6287712d2cc3f8b08e343c4f462ade16a18f43cb328c6bccf1af16a16a324b37051d)
(br 104
(k 7 17 0x26630a3c8892f41f4cd29a4b452a8214a628334a68d3a5aa08c571425a51541236d680ee2892d0faa08a509d1d44b50f1416b4990b7877534204bd624534204a594d11d2642053b2465852d28a0c715628c3f90f19a18ecc902081475610418c54b43e94d294a28514a325a43c47561265410a9132328918a511b18a274918a318e2651d2841d42745bc878ea514a130a13a388810fa2641f42749950446c892f571)
(k 8 23 0x2f61ad565674ccbf847a3650453d3705eace9184f54507f6342f431845a7a535330d68b25aa5e14109294159cbd5d42ce5e8a095a2ac5b8aca8e2a424a5099230c5707d0cf23e4bc618ae1057b025eb58cf2f56705ea8217a978a93249e96d0a097a6549e8cf5ec03319e5acbd59c284719925b53b17b5342f5474cc61ca793b26e26ebd89724a46c830a397a1412f4ad0bd5342f52f15932d8f1673145045552f1424dc6282b559192051ab2998d6a5e192284572f496ace266a394d0e32a4a512f0e359c4bcad067533664ba8511336b471856af64b54120405d2b253c15cc90a319e9997a07d3325eb125681f42f8770bd0ab33c532765688720423c3e9c60b513a5b42ac7d15ab392d04e65b0a16d28e514a890f25a5844195b4949785d487a4a07d59d2f106a7843cba8519964ec5d54b18ab3867181196968832f6a08c35c4c7050a5e61c67829cb50679422d4c72e618e5ed3353d1d0810c95c4b3))))
(br 113
(k 8 22 0x8f5a5670a71dcbd8a32b64dc0ce18c18cc72f64ad4f1595345356b14f4ec3f82dec4aba5dcb584797ab394126e292574b389d14a2d29d87717aa3a6608f0c70fe4d4a797b4cd6f0fc9383f94714f49c4f0c728a19531cb516f28c31ab394e14e14f21c4e8a116a638aa831d5b5ccc38338a75ac8b1cb2de0bd5ac9d98e18e9e83db462e622c6323c17428c7d0a7275674cc31c6dcab49c95a5e0b595d46c45893a4a4788d92b11b2d61fc9b98716a63a5e504a7afe1560bd14d2ac66c9d94a998aa8cb0d654447a56196bda9e46c3f815223d332b620c8b07b32c5b91b256978be25603d9670eca110229c59c7716b4ac1024b98a14b28cc74cc2ac49d2b2f629c518c723ccf)
(br 150
(k 8 20 0xfe2a24d49f0ee22c5c8ad9524ac4d4ac91d05694a4d41ac22c4ad4f13ead84b8813445a98a19e19e9aa3ad388e93546c13e5a99263868a6e2cc23a15a9a856ae22e23e8c931c9289908b0572b65589f07f3444d449cbf98e29a21c4bcab3441fc7d07d1a2a794a2925a8ac93214a4d4cf3156f097819ea798d27c33d0f14658ca592f5bd352562cc264d129c22c2655b0d10ad0ea458459321ac5c4688f64e8b091e14e23a688a513259c43d4125e13ecd8ae8d12a4ab17f2c219214eb0a6a5982acb7899344b929628621e618315353443455919252d1b055a3a9b867971056d9546c6289f11633d3502b5a108b31468a6a46c978b72b252cba956183186ad8cf33652d1d05bd3516ead91b53415cba8c50c526a6883f85f47452c8f29a4bc358ad9725289a99263a3e2464ac6389786498e52853a929e8d5)
(br 142
(br 103
(k 5 12 0x15d18a9d93e63c574628ae95612cc715d2e49ba665c411e14f4d53b14e1865c94b26e9986b5ec49549)
(k 8 20 0x5bc27c2d44dcd12e6ae95131400e49d14ebbac263c31da72768f84e86756151cad84e9474eca194b5bc27451aa21692b2b798f10e6281e4a5b222de16f564b0b0e296b69421725b4a8ae611e64a9e1855ccd0a5e09b96a1e5af09b93a508b3068a361726553731456c9da3e2de18a7048f98e2cc53863a36b48c783aaee3143153728ea0aba9993d0ada5e54416a628538c55a5475244bd7105c8c988f2d4b498a1fcb08b58b527429c5c8750fa18a13e6391e1fc5bc9d15b585470b550c23e29c47ca1344d29692a236aa086894131c2d6294c73157126609d5b46a96b04ccbd0a121cb893aac9431411fc21d6928e524292a793331431a282bb98a4cc5bd7354409d21d3302853b2464e8918f61acda82fae26843fa3e09d2d29d8a885507a30ea09694cc2741853b51c274a083d0a7284549690fe1e4851d5614d50f))
(br 154
(br 153
(br 106
(k 1 0 0x0)
(br 41
(k 8 17 0xad0850c21749f0c92a415a3242864897a1f4a3a3621ca783a83aa361f40f4bd2ac13e2b47510e324574bd18eb78b922417412e5e8204ab31c5288b47c6b08f0a10529428d88510229c2366395a8f8b911217a3e8fe032c752d643c9f29ca89611a22041d455a361fc5e8b933402a504529590a2568c90a32042e81464789f2b4bd0754ac0fa508970a52ac5ac8f31c19cb906129ccf05493b2b446c2ad4533431ccf17224431c548fa3120ba55a9a1721023e90e19115a5b4a6ade69c8d8aeaa215ac69412941d4438458c715255846c3eaba504a51a4c5)
(br 67
(k 7 17 0xa114e25e0a2548a2b1a688ce9724e853c9d25eae8538fe224574508b91526282b6628538fa0f55d02f9521964f8c70c7152628a09a24e8792040fa658611522e44f83e94e1742746549d969574c51a4284348a908d8ba53a9a0d0ade504b08c71724e87f01c93a5382ea9a09f18eca83e9561fca68a7574a509d0c52046187d14e6781a231c5f05e1163b89591e4e87d08f1ac3f8449962ccbd11b28a31cc9)
(k 8 20 0x15513a1166584e9a213a5c86389f31456cc909d0aa852a3e3149f1862f464a760a53968f83b8cb12f29c598a32745553b0ad0a1956ae8ba11213a0ab5bca72363a99a15a6481664eaaa5cc2b4791925e83344789d2ac29c8108114a504ad315d911f18ea687215531423e1022b4448568d25585694aec8c929a1c8688b32f40502c91e27c07b23c638c22ac50cc308f29c668bd0e45c99e12708f2744b88331c03e4e8ee5343d92b0852cc3f8a90752a22b610f685512862a49d08f13a4bcb78662b646c5bc8d83335e8f9120c7545770332a2a681dc8f5acbd1790ea4f89d86314623c28c23d3b1d44f85e8f62e40e4ab33c0fe6389f11618e2acbd29419e569450cf1f46699216f34454847992538b781d4b795a18c5c8cf184538ae9a22a46689d314a1))))
(k 8 17 0x23c5a45cc2d23e98a19eaaab650466d4731c15623cc75841a2ad89d0b988b315471922f545050ad6518ad8156cd94719e2b8cd98a23cc706e1ec56d450a6b4e5188347c5bc14a6885383e8ca408bfaa26282a4b494e31c2e63a85298a0fa409693446486897a15b29c8347c34459ca75ac2f62b42845698e27c538568c75a46895147d250d116d2f25bcbb8c294514e34468450c330ad106c298ec385389d0fe40841ad28f88faa2524c346c31c2de46d476346a8b793b04f94ea386194f674ad16904e916a89411a233cc50ab16729e5846a87b192a3ada28e1866785388b2b4a7a9a186173534b09ad0c563467a8e3e80ea354a719ea389f3345bcbd08db0e22cb9845a9e48c0ea14a30c835344e853b361863e82b14f0fa628638bd0ee5ec5707d18a68a7629a0a6558bd19e48d6724e17f30cb7859a4a53c30d3b18a3454347d0f))
(k 6 16 0x4ec1334ec9d31c4ecad27a528b31a127a0c71a2a3ae2276b9867833d5d2a24f5734cc59c3ca1e52cbd13d524958958d148c4cca39493240bd51c91ae2ca82b66396124e51ccf23e11f17a879a2a08d5))))))
(br 160
(br 138
(br 151
(k 7 18 0x1662f6bc8b39890688431f4969850f25ed7911221425ab398914a584c743c1969996315629c14228d6b14a56c8316a0fa2f4991666248782045198e448419332c6264879711662257955430c558b31da568769632ba2aa5685292d2c6575670b397d31cbd92d27a2cd0f56407d5f48915b565470284448cf564c725a19cc9)
(br 146
(k 6 10 0x12743c4f94714f32459c59ca393b15c59c2b31c51c8313221e4b4a386790f2b657d8b063ac2938e3296a48558c7149264d1)
(k 8 24 0x1470c71a215a324a3a928794b27a0ce9b97f0b3a669688ea9e2f25147193748c43cae8c749c0afb7aa48ed62cce89f2e25fcb395526e05aa920eab1b162b45099d2aa19e20c43d494cc7d0b3a9219e938a126e6744f8b32aa155b11330b319a3b58b19c51c0a31d5492ea33c2f4ad1f43168794713e554678ce918aa9230f2bc818eb3a662b459cc29473b55923e2ba3165653d2668e849c43cb1902345491da2ba8e8a48a598e344190690a41c81d476856971306b391d524492f2968aa8b30a114920cbd05519c1550f0ac93d5243393e1662f5a514f4b41c83a88787f2f63385107f1cc4cd8528a0fe9b8a482a8fa4e8878529a528c8ea5a146539a24cac207d2eea48b5abe163585230b195562cd58cb296938768f247c62c9193b21e53d1d0558629a28e83eaaa28a8789f2642f4768d118e448b191d1da264be8894b4554998e328a1452f44c8e343d790e31a71665f52d3254d)))
(br 150
(br 118
(k 6 12 0xb223e27cb18c588f90a13ca4a1e11e9591221eac827c87a92b084790f1a45a49394b51423c14e4889f514c9)
(br 143
(k 6 13 0x878810569a72b2b08408a52ac97a6a179584c904eac28e825e5c893956688bca8ab885c8af9614d4ac8b35742b28ea9626a1271a4c7ad252c186358d12e456d5914332459d2517b4bcc7)
(k 8 18 0x2ae4f49a91d0b3a1e55c4f55b0b957c47b162ce4d487b4e23a2961324d43499a49ca313356492ac216e27c25cc094b4cc4d51d2cc2e29e97d54452d4516728a0fec5a561666a88785993e324a5863d632be344214a4a1e0c943ccd29626a8ea6626657c6aa562e2584a4a4a18b3449e88f2563244d545544a709798352443c40ab22e4e589994f5dcc28a790f56c5c487af2159204c29710ea5a45c9355448e98e09713e5988714a0d10539a24f902294ab11e10e28643ca792f24e559594d45352b01d443c5f0e6559121123491d12f2945f5590acaa2524938b4a66d398e15b5f49e8c726a4acd38a52e45645fc9f24e5a448c9951421e959aa628649352920994acb912f2962ac95a6606b50c5590212a2e5611aa2a217b56d4328a2a2928ada1e58443d330558d697862a4e6388792b4f4cf)))
(br 154
(k 8 18 0xd38cb1471965a56b3022c25155f0d08cf51cad9770a3b9eb495f332a18ad8c09512ba8ea3e2fa31c718a185b563624acaba1991c6e59bb2d62f46797b30ac08a8a8e17b335450e33252f1691c616d494b49452aa4cd850e32563387699924a4cd6b0ab0ad5ac5a49d5841169784598a6585a4c513d584978b596133c768b09c647c5a5251f52712519e316a39331455fcc4959286a58978cf3540cf31c6d1c60f62a897a562662e4ac97923e3b49e892aa20cf2be9997913a4746955927a27ab09930ab3b44ad5116b51d692145a43165ad6927a47c67ac26c4a88c28afad292831c7694f494be8c93125fca28e3172c08a88e328a9785acc519e38c6749c0ab4cc4f9471123a85598a172678b089d2045e8a29da38c5a51f3350f)
(k 7 20 0x95895abe256534a196115f3449f21e998a3b062766795b15947c6053d17d256a895718b2c25ed4b063c5196119e5dcb5aba11e33c8fa6e18aab90f4cc43cd1192639712920cf4ac14a4293a2f46382656717a8f86a8a896731c61161524224256a2949156478613b41452f46499e0b262c51c57d7917253d4b0f627a559c62cca18d10a694229633d691b9524648e33b41433458b0ab52d1f49d25))))
(br 104
(br 168
(br 118
(k 6 13 0x11b11b08d8d2b48670b221e21e2751b5653527a0f2a48a904284ac732a54d0a92ac43d3b0a9274488812924bd2d12f29a2f643ca90791ad15)
(br 142
(k 7 17 0x774b4b91b913313d62c56d6f5644b45ca3e4e85c8d22663c87506912d2e4b785ca1e284a706915d3169998a0959725dd332f65c59905584082e90625cc5172ac99904bc690c54d55904a18a9694e18a3c9432e28d83c88d8a53143f8c723e2e4b889aa1ec488786298b236b79432964b5490c528e4ac59a2a09d28e2dc75079314528524c54b4a9)
(k 8 21 0x12f26623e9689598a28e47cbd28aac89e90f2b20a92664f5792d25645c93a1141d43c8ba25e43d2d09d1fc1d469035887ace4ec3a87f4cc4b45d27a284a504921e49cbd11b0afa364bc87a661a44ccc28ea17a92866a8e4485292d13d1d46694517a07527c1d50f0a7294624bd46c22487a4e1529996311b51c4b52f47c2a41568d827d1b27652a5a0a546c879691742768d90f4f427ccd315351330a911b18e4f49f31420cb912725a4f51f11f12b0cd49c5483d28a14e99a6a3a81fd352f54d0a697d2f412f5bcb097a614225715e43392d04d2a515)))
(k 8 16 0xfa3153d24e4cca589992d1794f4a59272943a8a792f20418a96866850c814cc4b440ab63023153d1244b4b90f20ab31a3353327a4483355b2665a4690c509d29c6696329628e27c9594f25e99899a8a16d4cc6293d0f20f429ccd43c754d44cc9a97a2b657426a62a8e18aa58b303b93d18a31d811722750f47418e0f22647f51c29a4fa4626e12d62c51abe6bc598264c553c2a49f4741968e94728a4ecba92543d1506b0b8a5a26a4b50f274398969561569392b10f24a4cc95927514a5862a7a28a58428d67454ed))
(br 100
(br 164
(br 113
(k 5 9 0x9e89994a14653d150972dc0d25351523a5a89d91529c5bc8e8c58a314eaf92f46c3b446d1d5542f567)
(br 118
(k 5 11 0x2d454ac22ae4bca71322245686f496ac225ea293b256478b792d4f425cc98a725a2666694549423d27)
(br 103
(k 6 12 0x12c0592d47b09294b0eca31332945144b0d612e454a593b13e6382594e4a824e63925254a292f2aa2052b05392b23c3e94524a25a12e9294b24e63896a3a24a8a828a9aa6611e0d24ba4a5e8494c715cad)
(k 8 23 0x11e63a9a2de52c59cc74949b813e5e93d2251b2464744f45e42a5334bc8d89984f44491b25e999692a2478c08ca1cc4f4d526e10ea2a6a11e8e8b484089794d4f44d51b081474a91353350f1552ce25e474b356c28c28c8da765e4aa8b3a4611e59a2a53823c9789a89791e12d43d2318b4740ea969669e84bd335442a51529c22a479122f4638ae0cb4dc4ed1b013e87a36194a592b0ee22c599614d44d48111b45422c55cb34bc9ba6624a4555b09a94f29cb795f25e475510b7823c8d9791f423cb32a44d45993e11646d2b29d3d0b30a9534c718429a092a7647ade55443caf84cc8f5bd8b4544097d0b4a669a84cd3558422c8a8cb26e4ad1d1aa26629c63854a3a0caaa24f8a94d417927c5a92b112479612aab48878ea8d86591b29e93a8e28e27a638598cd2364ac9684390f1354ac59a6625646d1529c12523c9593d12a2645b8b351c8785f22425a354b325646c998a34bc6b))))
(k 8 21 0x14d4cc3689512e52c1b4a916e49c5182554d544bea6a2f44d56d0a924e52d3d13d0538fa22c76a6a53c06d294548a116a3e8a689a2dea78ed4cd690a514629cc09250a51a111662d6f0b5142c08aa98b52d334744f42f42b2684612d25451d0ccade9e8b0a4e2a5335d41270bc8fa9998d3625454d2da23676a6a2d42e85197a4f5450a6a6629a2544bc8b174538b51a149428451ae215923c5a991312604a29670b425e53ca107523c9289516e11e56422cc7294254b52f45345352f236a884b95114e268a78cf2de4aca58978a757ca884cc8f2d45458147515))
(br 138
(k 8 20 0x25e0834ec5bc15c535790b2afa6614a2d629ca28ed5e4146639890c71163b59120c294b5ade11e236418a709922ccd94f09907a658ab16ab084195b1962ad810bd5452f09d98e51457d7b15f46c46ced56429d2304594625e768b72ee25e3a93716a48c6755492857d3331a514aa9772ce09933c4a88b1962b22e8bd08729c558b50b52dc49c5b87f12d4d14b2664dcd794533e2d6c797f46c5ad3b14b48c4f45a85585a8fea88264264832142ca8a97a5629602f87f55467a6e62cad8a7ab2b0828d334f4a888da9229e6582662ad5f5645a91b29652453d375344dd2315f4ec53d2b14f05aa9e9d82fa6e4ac4ad335ac33e4cc624b195f2a266c8dac2aa8318596bc116559713142b25aa561462dca795b0815bc284c508f274c74bd1d)
(k 8 21 0x3b45294b057ca7af2116418ed2b25acb4aaa24a10ea6a569a97512b08358d510aba5629ab1a9225e24a478b5196a38ae89796f2beaa897aa252c4d52b2ea9e833d5d2445bc6785587b146156b584b99629a95abe2d69b8b799d196574a6a9e2be604b795d0a35347f14f2be704a598115929ece96149432c2b2ae8a718cc78aa916159554ad850ac2c0a5e8e859d2b09917aa395527aa285a4ab0b4a56508a316e0f6a39610b712a23c156b4a6a14d4ad7f16a0b70fa2946396f0ce4795b0a518e4b88b51d250ab4bc91a4e06043d5542beaa94a3a8b71da0ae98e9795112e52cbb8a8ade26e4cc17c771352664792f1512d261d2b57d1d0478528b731c124972de13c53a3aa38a6831a8ea9aac84d58118e5a463499a5eaa9272ae14e2be8e8ed54423ac8a8e26a29d4920c23caa87d2442d214b4d4a68ed26656c534b48a51f55f4ac9d97f07d2f2b88ae8ae86131a5ba8e92851d250992fe4bd2b5151b))))))))
(br 104
(br 101
(br 138
(br 134
(k 5 9 0x3a9512422f45d5393160b54a4c907f13a4e44fa821925bc6d)
(br 89
(k 7 17 0xbd12d4a45040ca4b83a8de94835956156cf84b93a23a5355d0b7a52a385243a8de13a8e98ea78948ab0ea0aa4745293a4f83a84f85d24652cc393a13e22d470fc28e6389d09d5bd7f05484e8ae98e52a9e5146485489d4a428aa78de18ebf8be099a723a9290c74742255d06532495a5e09f0ee4c94510a22c4482949d5bc28e3d84c8fa0b244956039a76528ab31d0f)
(k 8 19 0x14aa091d29a46c919272962f40992754124246c6391d16a0b72acbd0d217a3c88e95221e4742254110f1fc8d94d1215fc9bb162722728e88ea92242524bd6bc7d0a09320a096e4c8c71523a85589c83e949474c713946c938a793e5bca507f2661562b82893a5bc1568e9271acbd5e418e2ac4bd7d16ebca520650e63591b26e4acc909494104b4bc751412522f5470b51452f4c91294b43f8e507514a075534c70368be27c3f9562565a84f8a08ea5e8fa29a15613a4f97a13abf84f89d2941525a41e94125a4fa520c71334e4751329784f8c7132878e50a30b71b45a84d97a4b4c911c07d5045aa665c4db84e81297a948948824b42f46d0bd62c4a4a912d0ab504528a92642f4c916567)))
(br 83
(k 8 20 0x2ac6b09d23626443c5589959c6481d46b2dc9589f29409d43c6b2529184892e2465488912d22211d2443692d2ac5484913509916ab08a94f41e42ba5a8e5152b085a2662b24b44cd6f2ac918ca13e21e4b4548490deb0b1615c5bc4750f1cc51c4744f87a1352c28783f09f4cc8883990f4f4ab17d272222248a917c4749691127a43d2f274272a38a3aa228e908c293513a5a488a6610f4844d5332a44cc4ea5a2469ea8a2be0be2ad2d30a14454825aa78be1445482214f5145a88512e138a289f6bc25c3f01b8be25d7131e156b7852cab14d25aa289e12227c691710ab5352f12116a37a525984f84fa7a0be09f2cc90a524dc8dabe12e3f92f0b343d0d)
(br 78
(br 145
(k 5 12 0x16616627210d2927c3584f14f28e4b88714f13e2f85712d252b792f)
(br 201
(k 5 12 0x1352222be0fe2f49f29e4b8515472cc27c7b15f1660ea0fe88ad22785587f13e2245f4a4878a5)
(k 8 18 0x272949352de47431d2f2cc4f84fa8e43c3f853c4390d28627c26a9392d23a5983b94f61d3d12d1ec4b48905f18e4b8951111fc12d1caaf8fe53d295dc0af94f5dca292131655c974a43687b14ad78474ab27651ca095f14f11d27c53d3924e51cb784e53523a1e96612e27c2f8438958b1a5a2949c8aea3a4d4972ac29e2782e8be4e413e9a91d15f4443d2cd770e527251d4509c9592ac50c929392ca07a2760f6b0b0a49427c474d44e51d2cd0f06b2542ceaf89cade2e42f8fe04b1351ac9709713c2d85c8f62722f8a313921c3fa5e99822413eb786d08763d332ac1662520be5053324e5594f25c5c8ea1b32ac1ac3f82f9128884b9720948be889662662664f8af8fe166c784b8b35bc25c0a9729a94f0b09664e50f2342ba4b4a88b3172449290ea2e88884f92e2cc990b929e04ba662f94f2aca389f29569)))
(k 7 18 0x7f06f50c3955f02327c54413235a5a28666827d4349c146648b51523351b03face265392563954d08d17a3944cccd1643942145912d27a264230a916a3948d05b8b22644f99a0b7334af8d606b2e4558e51756912b097a5a5c44f11a25a3789f2cc5bc1949f48d290fa448a5))))
(br 91
(br 138
(br 83
(k 7 18 0xc913c13c408a791620c19a2793225eaf83787e17c2544c8831563f8d616a4f90f06d9324dc4089ca3a28a648a6a368f8948a8a3e10a47d1b0db1bc23864a1ec584e48910a2825294d4343242152d2cc0fecd8b5284142186869b74a427ca792f1a48e91f0a391d1068db3e43c22c41939324a9)
(br 58
(k 8 21 0xa68a68b894d31cc91455a4256649694ec4c8a3a9229a918a28b68368a15346382789a29a868952a43f886b0a27d290a8a564bc91ad61520da174c921a192a28995fc24ea48991422f4535295845244a4a147415b43c4f4c29929785114d18e3e8ccac2524b4a8248427a638a506d2ac5e8c2a5292827d9b0a3b366146b1292a4b082bc6b5243b8afa3a23a3e8c28cd9421f4869068d843c2a9322526684b8cd2f43349f14d294294611950cd644b490d08b3248f8db2a420c578610fe25c32467252224548990a914d28a2044c84166c8528539)
(k 8 20 0xda106978810d8a5629a8e89f1429489492b46c1cc5847d2f259d4911b15630a94895a92928a681ac994a45a82a2a3a9a52ad23f8184294a105e8c24b4a0877116248508ca0c2388810a5106428236a690a4c80ec5e88b1f4328810991accd0a14a41021f4868508d617c3910a1dcb51fd3915232426428c9d90f1294e45e8ae5ac192978cd2fa5243e95d194c582b85e94247c948419292644a57d096a5264a9a0bd4e414a87a82484948c94342cc2cc674942645283f9394dc25cc906b252494691cc4e44190f12927c5284a9293245049bad64082954d17a21ea08959395dc9494b25e55806d28c6b2924ac25c8b15e1445089f3245488f96713e4a87d1292041ac14414c9f534a51566389c82bc95a9a949772ba4dcb593d29606b4a4b887726eaf864a3e4ec31c9f0c907719c9c89f0a120d4703eace51d4946c89)))
(br 83
(k 8 15 0x252256af85a8d64b40fe5c51b12d5751f21a0fe9e94f10d27227c3255b13947c4d44ca1e21e57c948cf87f21e27d1f46c2ac5a8ad9590a21751b28451c544649410968f82a4a103f84b59d1f4a436e8da7236c4590d5348908b13e06d51c3984921a908112ac93b4ac8688ea722b68796a25e968910ab04e0e627c4584ca725648e8fe27287a3e5284293d09e94f21497848a520da8f84285192246a5a0a23a89a92d21a4a4a90611220b90ae4692d08d4343695223e52a425989d887a8e0d6ad897a5a17c1d46f13e13943d1f1b62969493712b21e4dc4592153d23)
(br 143
(br 147
(k 6 16 0x2b601f21a488b52ac5754328e0db9754e4a1ab617c5c42f90d16a55a52282908ad8af9352ac90a4a1568883594766c3249089924a4444854752c31c4f856d2926a57c888baa723ba3636c89)
(k 8 20 0x5286b0da15629414c971431b52d05d49694a9c8be27227c264a546c1ac52a1e3f87717f23a296b88c906b46cb184ec3b87b1fca59634e44e4755345ed2309183391653425a721223d8949560811329c9251644f81724b8c756cc91431694ec6acab0ab444928db4841933252d13e5d45d54724a4e46daa21294b488864a9acf819257cb8a9a264ba95d242564265394b44b525276444a3a9625251c2646385a46b15d3906d18e284888b527228cc90488f631c5188e1224849f07513e19c4a43791153463815c7f4e4af95b07f30c7746c0ab265410a0ab64d4a79474e42f5751471352ad251392b68d89a95b5dc31c31c6b2941dc8693948d0f224484172a097d2424344b450d212444b44c9214e42ac12e429391222ad2d4a454912514b3))
(k 8 22 0x948ab56c2b84b8d62461643587d484a2894ad20d6a684f9660ba96a2a2256a689757c548bb99a0be4f8a6857d2b2d4234a92e2b482ce57b1e5ccbb9874e454456d394bc46c2e228c0d6b395e4d44bcc72144685796a27cc929e15e53c4f94d6342143354f13e4bc2bcc70af2d53912f10a27c7f08b1561928d92205959c2652f2ea62c4bcb329a096a1ac696a5209565c25cb1b0624646d472be2523f851c65caf0af0af1ad570be19a9c86f19728e17d4f12b27251d111632723344687f60c3349f4a56906f13e5fcaf9662952122406381bd4f1664583189e52caf82f15e17d5b0630ee2841acc18be8d8a785f15e1acab1b644a529390f))))
(br 81
(br 118
(k 5 11 0x2b2246a1892a8255c9494d25e17ab18528a7a2a48d1d2220af4a48e9111124851b)
(br 78
(br 138
(k 7 15 0x92a522c69785ea722521429c859a928e88d92f294094942c785791b5f48124a1714e44e5652941dd230ec2045c491a72a088e90f048d410b32645d186654a48a523a05a2944c84c8af15630d1d5c53909f25e8d84c887b3e30d254b40d64c8830528a293215e66a8214a9d82cc5a90230c359c11561662a9a52428ea7246c7d)
(br 89
(k 8 17 0x13905d4744e44f9490a791a59c27d334a44a42d2be18c8111d4942729790f23a57c6b13b67c26611f4e4810d61f94a23a21e11f2052d5c447533040a5a49d291ca4842049092d24a6d54508f88509e9694506f43c56d274bc14a4752567c9909ca664942052909f1bc5a91d13317547c92a1e0af20420c6f13943ccf89c86f0fc4faa20d69097a14a10627c729328882c80fc8112511f4e447d2f2953b0c623e272998504aca669a9272425e8afa2214e2824b488ab65c4a294b1161bc07616c8888b24ead8378f652d1f0791414b53d2655d)
(k 8 25 0x21e27c4193215643c4f8832344a8186358b511a21c3b8994e488827a57a3a4cc3f8871321dc7b0359320b94744c8f61b50f1ca27c057a661ea3a26c1dc86a1e244bd02790f2f4378508ee0f64f88b18e4187289129c0ee2c883020d1d122c78488770febd9671ec2f49f24e09903b2f45784396a17a2e5591ed0f05e8911ec878da21ab623e31c43836831d3311a2665042591b2d61ec618b90de2650f13c31d352220fa2e463a3a22c6b17b18e4ec8e8358fe1d81ad0f12d2662651d11c224911ca0fe2e42e58f0fa0492e46f13b2661d8af20c1649f2942348e829c2728f8ee0ecb91ca4c85a9022944f822c4d89ca7a4bd0f2921ac27d292425e83784f15e4a4538e530d23)))
(br 83
(k 8 19 0xa08b32d20429325989118623a4a8e50c333457ade10248cb505bd0f21472822a12ade5a90e048d292444e4832649a8244b32044a89c91a08e5a8c31ca12a2d51d14149443c61a369686188696a16a878b905c90f12c870b326410a4b490932418e556443c9c87722239411616c4a52f2224696616643c6919a1ca5a8b92a42cc15d2d06310e26c222869161bc4a48d11f04b2cc1bd2f0d646c812d40830fd2f06b47c910870571331944351b2344a52322a548e507712911232881254c9)
(br 68
(k 8 16 0x13b0648c618e9d9662768d93710205a0d2318810fe5c81dcc92462942047f2d44ec25c3b84cd3918c9d99243c3f8e530c2e43348da1e4dc888369923944f932052a72204c712e1fc5c88796a27cab47c4380b24c8c33343685993e0f630ca90812ce5a84d446c4c87b4b44f90a2a24681dd670ca47c22d0d24e46cb532426ab48b30d244491a420b9324868cd24472a520c4a1ea088529a26443425aa08a0a7618eb294a48c2ac9907293294a7221e3484f93921e1a52509d93e8d83685798e4a40f64288759c31cb32923944bc9512f4342ce57887137524b532515)
(k 7 18 0x23a25d1f099986030a66484bd4d488a7243c2549f0975a423e9c85589e16a8e89f2942942e45a8b219cb183584d96a8e82788e3944589f1ec13e9c8b50f63948ea5220c7f0a085e8a09024749488ea36be9390870830960863588b0831b4bd03b2bc3d8879392ac1bc1dc8130d8f09c97a16a348c3139434578ab0c3264a51fcb58c9454918b3)))))
(br 76
(br 136
(k 8 18 0x5a4948ae93a2d23721574ad692ee4e85ca5e9981f5330a71663256917164c23e648ae93e58ca3ab61b62d693a9a28e91a8a12e27c5784e8fe47c4aca709f1ec9199a13e5bc9b97529a12ea28629455249595d16947c31447c50ade2a42148f98632459852d6910a4f4a687d1425785391f0972bccd094ab697a660b30fe4f4978b594ea292326e3ca7203323e4f44d8ed0c529ca90c92bc5c842aba1923c8ad85298631430d6927427c234971421b425ca73351b03e9691724e8550b31b4c288f9521fc1fc4faee07f2e4a50a90a75a428a4e9662845298a28a9184e8a72bc47cc311f15e1fc5399a908e5)
(br 141
(k 8 20 0x2b65348f859d3b23e8a88aabe0c524a4f55d19a324a28a2ae21715151551c768574959712669c8b92c249c5091f28a23a5353d2ce9784e49d86498a2454d2fa27476ad213a2ba3b4ba86d47442ab22fe23a8a9592664f48f8ed2769682bca51692eea388f97a18a76a4229a18a4752d1473344b4890c514d47c13ab49122d2998b3a569c8b38a498a5c54505394523aa687f13a2245d4cd1b49084f87317a2a42565c8de224bd94912b3344082da29a8e9c92d08f975296514c2a8e4acafa4211228a9c89ead25f57112b3b448476a3a0ed2443688528a6492e035314508b38c95a4578c317a0492f47745529)
(br 146
(k 8 17 0xbd4547309a29a3a8878454918d65e87711f27c418939212945945645e89122aa288a8a52b227aa0ae214522a25c95a8251d7d0a28a2a3e3988f8ada822a8a54ec57499a3a25a4552f2cc23a5044b44b5411ac9592112f21e27d592cca711f0af07f29448ca71acc327412225e5394b1360ba29d1f09d224b30274b3505150a7294242a394d2b20ce5291d21e618ed2ac0ad966a094313d1669192f15951c8e93a594b38a392f23a5353309191d282598b28a64e451d6734e28ec989ea5e53850cb889d5042464487f1661153925e29d1f2e43244554723a4ac50c958a791f1ed390cd19c97895aae39529)
(br 156
(br 148
(k 8 20 0x26c5ed570ab88114c14e2995e2ac598538561572bc558ce1b627848835a862cc3382b1bd8f22a0db24e31e49c59cdb55caf22a15e49c670b96fda712712d2bc35e938e555cbd94512348427d1512ec984f4af1fc2bc16c48896ad2b88adaf65143f8a19854cc2d2b3a2a36c72ade32e1924b56713d51c50814290b1e06ab38e527c36d371ec55c5dd711875a4a69151711ec4aca59155143255b28e0f66d83389704e9662449f15e29c6d956a7866851d2125c5995b29a48c6d92d1695c4a28e503f8b95c4a2af68f85c83242e4914b56727a514958ada6649d2f)
(k 8 20 0x648a690f2668f92112d4745945c86188aae22f49996d13325a6d89790f575410b902d90f2cc6453d2ae4e92115d4cc1ac4d8c32f2284a74744b4c912d09ea5abd896a3a4855958424409d474b598f1b614e2a4c293d564b32d213d2cd150b329413a3595e22a66848972b094d2ac5c48e84bc43cb496756d592961fc9d9470b58bfab652cb315e1fc47d2d12e2951d1715949d12f2ae4ccb49472ca4484e8509695c51529a10f2d24cd5909d22a5c51d0c55342ba8e9151e4474911672bc6695611f2144e811a8793a8e9331ca334b95bc47c51c918a10cd09d484b894d505151024f44684e93d141484bd14d36c2464e93d29aac8c95142825ad151b6121504a519214aac9711715349682f5212f61725283d9575c51d0314a915e2f49f0531ec8f8db25691828a9e8ab4544f54d4bd37))
(k 6 11 0x51411a14e5c9922522525c83fa7ab88b1afe09715294a3a9688eaba1925c52714314956cb78a0a663245751d43c28ea097121e123584bea7a199504878c95ec21e3aace4ad15)))))
(br 136
(br 56
(br 145
(k 5 16 0x2423b48f92e5489b10223427ca713a242528a492125e47cb51862e4668e5)
(br 82
(k 6 14 0x12a1a1f4c510a1b43587f14e16721a5396a2b61569985c5390ea495692740ab274c511a43457d1f0c54742d24ea8e18a4cc8f87529c1d53d484768e5)
(br 75
(k 7 19 0x6193a07531c7287d47c5108a57c4286902c88947c8d0e5534434a705494e3944289f3243341449d2bc0f636c458289065486b14d11b434728750fa6485491229c4e844828952152a69563b44081b4ab1923348d3142ce4348f9862ce30c5391f4cc428891b621c4f88d19249c4cc4e92709999218627d1b0ca5480a2b49524e4ab08d334c51caad8a689d11a106669212e430c4a427d1b2422744ccc309f31ca911f2e41d43f99a39577)
(k 8 19 0x1569c9122723c94524e0da6685ccc3a7229c0ab27442a7227c514a74cc938b089d07b26c5389f0ab13627ca09274e4a28cd2d55b1ca4842d42725385389f2d41124da4ead8e5242bb831c4e91a36c6285387b324224c30c5018c51274c310e5786287b16a1caa693e0f609d1448904e93e908690ea334ab5a422c4d89f2421b45a422c56da9144228ed2241b4144144a6a1a2742284fab64bc369121a4434369923b56709d33426c8f88b09d0514342728698a1147691213a3e86d17c13a8d92125e13a1569394d1ca484228b510e4486d11b1a4534ed64c0da27c48472894a72868cd23a2888e86d3243146914d3b58508710d16f30c30c4f8f61b4511da1a427cc95dca9))))
(br 61
(k 8 18 0x9e8971862bc9d14a17b27c30cbaa728f84f88d07515627ca3912152bb81b4ab1654349e94a14a2522ad6925cc50a513e918619293b44742ac16a4e8c957c10aaf89d0a54dcc506693910a628b51669484e8218a696a6292163c9f0ab13e3f857c8e98a2be2be3593a13ac1850cabab6948b094a15f274b30cd2725754d1672c262d4703f9125353705498a22494b0a578ae8618c9514c18ab0db2d4b392114d14360d3947c272ad9451454a52f4cc1868f8750ab1864e827447d292d49f09eab68e85289f3242bc2bc28aa692e648b394d2ac11f26cb50b610a3f93327c2a5770c31562745a91214727c27c26ca94e451c9c96a2bebd854a3a1122343685a93d2146182492e64ab62ea2a43689d294c51da8d8e5)
(k 8 20 0x9486d11a628a115e2d24e8b951427d0d09f2249584eaba15e768548b188f86da865992f514bb8b18c75a42e454992296a382bca94ad3309e94d4ac4ad0d0873065355d2d40c556cb30c922456d4d2ba2944a436c2e92b27a5782993753425cb78fe2ba97a66059a4e324618b937e5c55b2f652c97a3e09b4a5234e431418a2e4974cccd05d0d223430c5792e29a3a85790209b14e9c8b493a3b4a508f80ec750a21a43289d314892ba514668b514e2949f0a912e16a449928d8e5)))
(br 141
(br 61
(br 138
(k 6 11 0x5254709f1525e51d2d217f16aa391d4e44745c53911d5244b56729459ca383aae218a57d4923a6485ed510471454e5712ce978ed0bcabe0a951c9c85492d3245eace32a3252f14752529)
(k 8 18 0xa90b91528f80be2d48d1361224483597a1d443c7747cab0338911fca51060a509496a0fe908770f25ea3e1d4648cd1562a49f06b1922f4a695e1722444f92e18611f4e46689ea521dc474b509723425c378c32e55b09f2244744f85589e5284f95f0178d62843b86f13e59c4e50d0a1a6a4a51f56c4f4a52f40771d5391220ee8789f5a49d04b89b0c6978ab13959c17d8f05f5fc2fe4dc59d392be9a859d394a4af0ac95e4f451414a32569063244af4d418d2151c26c14c4e44f05e5ec0929c94709e1d92e8f82d53915e2745287512226c7f12f12225c55855d5126e51c9493318f4f4535a32bc56ca68a515b63c7f47428a8f94d27a4cc4d414a8fa722764f4c9544a385754d4744754902989113a528bd48427aad8974a44b448448a6a076648b50c94a45589d5a49f3140892bc4b859caf3141e5593246688d14a2ac564bd0c5484ed))
(k 8 15 0x6244f8c514d061a8eb4863a5a13a29d3514717547cd283d2e45345796a528618a520418a4489d89ea8e8a99209d29425ca723430c2a45a83698a56c8f83f93a4683348918a2742849f0d2234408ea45412e8f89f16a2bc275330891d40752e44f1222d44bd2b13e53861850a564e515294454b893925e5f456d3d1674b44f43144a8a94b4468754d40ea8aa7664aa225e5349d88114e294ed09d14b18612e6294e13a638a11522d45788f90206d5347699209b534968c315229c7686922418e448a919a1126287f14e2d49f075044a5a4f89d0c930c348ed14e1924084d8692561b4b545529))
(k 7 21 0x5bca504ea823120574549999218c4fa9a4ec890f2638691852b648c47d692761513254d2e43256128a05ca8ea691a2a22823358914121eb48691929a8958c296943ca292d2823942d4c95642bca39330af17220c2749da66335350c709d94a8f94719aa088f992515390aba563341444ad2f0ce1ec36a2a4d405d2748aa669c84eae23952909d1154a4ed)))))))
(br 100
(br 136
(br 114
(k 1 0 0x0)
(br 147
(k 7 17 0x718db14d08b06d315352561741357d2440b3514c51124686784898a36c7d0b91663c81a44d133166468959325042cc958e31f53905c99e09595b172999252a29a90a272b886d29236cad0a4a661334d54d30e0c54ccad23e234534e32a4534166534cf1454a4534c752410ea495247c6d96a0ae2de2728f821d292722d28f98a0f66788f8cf514b51c68682b4cf0b5434cd)
(br 102
(k 5 13 0x46c55c99a56a68da29aa493908dace22c3987725c918cf0d623e868e3)
(br 153
(k 8 20 0x971160971690fa599b618a4fb022ced294b14d19e638e31450a294b4d45c92b2cc2cc5393e0854a46798e48823ea692919e38c9f0ee26a5245784f99e958438b3a522ce2e549256354b308b047cad1d44394d25e33d3529238cc74e42525982ccaf15b5344b836c9727a534adabe15e3794e29a14e07d23d6725c52ade14e4f806d29c8f14a2cc5348d96114ad38c74d51f15f19129ab69432a24f461c51c4f52425c5789f29abd847823c975b44587d14ab38514a489e1d46911f2ce0cc6aab62924a46a96609e57c6a8e4a6e9584f86536c29a8d90e628a884f862a8aa68a6a7a1d4e306a95128aa495f1c631d2f2a4534514b38a4a5e27caf96647c2ccb399e1292cc53846d5b152a68a505691e67a5636cb5)
(k 7 18 0x15e25e4acb38b50fa548851220f64f84f93221a13226c4785f12e294a905a86648a9210a9a98a1ac3a8e31510a516e2b4a293e14518a8696a0ea09f5ac8694912f13e5255b1b430c970af8da4bc618974ac25d872a4a7059d1f1292d47196b224c7)))))
(br 160
(br 138
(br 109
(k 2 2 0x47d37)
(br 134
(k 8 27 0x34e60c5baf66945756ca59a10a2a9662a3e2ce4f847d5933c56ca5aee0a356d0f15e58c08b47cad025d8525a19d1f0cf61c3796320ca58968b50f225cc50c72bd4f17703098ead80671ac5395ea797752c59d3b4a44a5371969c85ecad8c711f43c478b513b28c6596b4e4b195f26ec482e228425c31e60c5716adb8acb4227661c830b533cad17b16a5ba3e0c556d0f1962bd392c618ea795f26ebf887a4619e362b38b30b357c59c38ab3ab25c5390b509b51433c33d3931cafad60cecf85fd45604514afa1e2b2514cb03085788328d8556c26c51431459d452f256c9e936ac9a30b257c3029c89c86116e29caf9a95651f362bd8cb8adabe32c332c081c59916a2059d17f5e4d49b15ecc4856871276ac828d5b18e9c831d392bea7a5a17b26c28d5b0de32d634bc4ec9b92f15b2d69c891af652d4d)
(k 7 19 0x6149297a2b235a56c3196b2b24ec11656c4d9755ec92a5a25e4b4b709d95a0ad1848913b33c2ea308950ea9297a638cd59c15a0b54b42dc5697a2658514e314598a103323097a4b5ad1c660c4c93b5656723a33539005d4254e4ad2fab38c5a5a63b0a4f466ae21732f45a99605eab25a4a5a4a3348e85c4c74b4409375240d662c8f9122cd4d0a3a4a18e598a11025149b97f0c715a2cd4d2724bc67)))
(br 135
(k 8 20 0xd527a25e5350d272022429c571469c96156cafa1a62ca18bd1394d42253b47c22459cc727a4ac939455441129aa8e26a26a2cccb047a5a8682e52b25e2944f8bd2644b42465a92d4e4ad12b354c5066a1a1429c94514931c8e93508108531c644969612865a826cb291f2c28699a16b20486a8a2ca2c22ca8690213663a5e568a293925a2d64882b56b64c4e4a312b49c51c634943985282b48e93d31c9a90a19c2147b14e5c84ad2d23a4c99e12523c23ccd102768e3)
(br 150
(k 8 22 0x14d25e8f88fb2eb394917b094a3e15c5c8c195e264aface29ea4ab6047c6d59c4a49116a6389f2faa88d514e4f409729c1846d0b531d2906d47c56d352cc2245b85185a94e0ea59a7216a3347b0a727247857c5c46122456d2f272584224b52b44e427215a2dd292fead84dabe2b63191227259cac9612bea5a3e0ada5e53a7a25e65a1a0975241aa4d49d9665389791f31c8ea662ce9589485ca564d42e450c8f8812d622cad03095a1cd2f3124e50d0ad13e25e2396a16628a9590a2564c8959aa6285c826aa19022e492860442b3e52c9492723cb31251669585989a95a495450208fa10a37891091494494b531c09786b1b49593b2d63095a5844ecbd84d87b4bccd0669469c84091f0971845ed3d23d0d33c12e3694d36c0c55142456128627c5791e2d4ed)
(k 8 17 0x2562525348e8479965a89726a13532d450a683d99ea295b36e08b31c9aaa24f52f16128a38c9499a0fa25e718ad1724dc2b44d4bd31c2247193733452c9da5225ea685ad670ad33d2b11f475391aa0ed1c6315452724bc659490cb0914e4669254d428a929491b65a9292a20e3494338928ed514a885c951193515352520fa38c8f8c54e44d4cb71c2926793328a3149c8628a287d19a6791f4d42d49c9c6145494ed0db4a5b1097a92494cc9712d64e46da869390d))))
(br 148
(br 80
(k 8 20 0xed18a29c6a833d3312f2a44d4bd2e21254cced09a8cf4cd6321a66829c628569da54aae0ed2665492552c3b419e28d4325622c668579da9995712229c4c859d334bc928b75140339223352515259c4d4a307b50d33067a664ec95a5e2dd51095856c8909133d3514e256668539529997121a9c8428204a715a18414e23d790ea61c99a56548669122565e846866927534bb8a70a68f621c4a8855a42b63d92229a449da1331869c98e8d8458a78af0af4bc9926615a4285346d10a478b705784497a2de2bc338ea9280ee5e88b13eb388f1672bd3315925e6198e06196e23c5e447a3623699a565483a85c435a3095a2dd6729a2f52513229cb30bb8caa9a9b85c4c713928c369a119ea782b2bd95527656cc34bc31c5bd2f0da29d8743515)
(br 72
(k 8 23 0x65a9211656c0b3a725390214e4baf21ac2b6a6897ac2355490b094e4c85ba3e16e5aa5a056d2f24625e6585996e538335395c456cb54b50d18e2a25d42d53905516a5c52d0b313e539121164bd8725612b04b84b9461815348e8da5494ebc8b518e2f51b05e89f18e254c394618e9799e3941dc6282a4a759c4585393e22427c534890895dcbd12f58427c4789a9962642d4bd2cc12f204b326a6784f9390bd1b41448904b32c678d54ac0d62f49d88b224958b331c72a660cd584b4846d6708923ca18b315f52d511515145351f0bd1d42664d45129c1332f44f8c72b6448a74e42245eae2928578bd0af14e1124792e4bc23cb30b3494ed)
(br 64
(br 176
(k 6 17 0x4d408f29cb308f13548c8d12a9685393925c166538f21ec4282b54f14e5c49a94914926a9989912f1e4cf0b526666825a2cca70be2dc569232a4a888519a3a84cca92967685787694925d1b02d4cf29ea497126a938e5)
(br 192
(k 8 19 0x224598b3a2a33c4783a9363149588a9351ca4cca74e433c8513312a514919961ca10d1ca518b514532d390b716a428578b730c76b261ca2725a89ca662462bcc32be3b5750a285ea669c8a324e24ea492d1ca4c814e9a95b15b1710a6a7a1a17116e2a229a2a33d2b13355c4b4b32469c8cb1da5684a899a8a2be314b785aa1aad8478ea1124b89393948c2d44ca3e2b62d41ec3783dab656899136678619da39543029c6117b234518b34542649b08a91263853d392865449e97118a2f28aab62f62f2ada920b51eccf1da2ce5243da6621a938af996978a484ad5b25c6385e8a714626663a2a1362b64b9da4d51b)
(k 8 20 0x2d405f2b42b69399e5a8cd152a489c91b4ac3a91f1390a3a562544bc4aacea79752368a85a92b11632c5245aa5e16a8d98a10e4e4368a32ea32cab89ca6646ca71ca26633a19e3145312a514369872b45b8a79961ca53a6a25631c4e48d84498e28d151ca618678ad01aab629d1b3b5512461790868af3423153953c6845798e2f64c94945453d2712d55c728bc8e532c395750a49323954304ac9926abca3618e18e092869454bc56ca791f26a515392ae5dca19230ad9123345492310d29c4bcc510d4552d1ca6185151b3b571)))
(br 56
(k 8 20 0xc7063a5a1dc4585aa2a25418e2b52d22a29c6d0c727c0952246798e5e825a4487531c5ea66a8ace0ad03d83992ea893d46c919da4e4939152a4c78678ed0cb056afa3b42552d56c494cf5444951552453c9988f98e354db05384f8c512a22c638428ea13e53a2a22a10aa7a8a29a25d330bd4e40c2a793316e55c9c8618a6a668d8ed2a418e97857a4a52c4cd3933d514ac29e96a1a0c6a9251c478a721a3088a91b13212a27c9588b132ca8da22aa888d92d2a424a8aa8a12b21a8aa72057a5a234c394513e22d670c7454628a91b64292705388b0f621a15e63a5e1122725396e14e6589912b495151155246da9e25a10aa29dab88e5)
(br 24
(k 6 17 0x10a5c43b4950c54d432ca70a698e5a84a9722a472949544511460978635334e461912146678b507919a455250e51744b46694e17a1869a8a91ca4cd4d1daa88c21046a899)
(br 32
(k 6 23 0x5344a8754b44c819a354568db4b4b490d17a1943a8c24e44a8cf5842a4668f2152a28308cd49c4e51b11214472915)
(br 48
(k 8 19 0x14d2929683525688a94f30c752662d43591f0469492ea1e492b5211e5694e14e5c82b463a5e1434cd4d27222a3349ca4a67aa20ada4a276978b7066a665188b1362a4494752ae292394a754587016a9c9492b4979251ca15a26c728cb23454aa217a234548b92f222a619331d430a8a94919a4d44ad3911546c868e529d9108a856a9ea88a894e1528d9391aa5e492ae22642a40d54d43294e196868bd18e468cd13521a9c833c5a89b2b4478a916e32cb888b49c36c679321390cf4b53521412d15a548cd29c5e8c710a49c7513546c72ac208f236286544ad2a44284799a236b8856a4e76853c9998715b30e2149785694f11e61d154acb8899a6a2e6272b394d63429a46d2b5f44945f4ad52415a23c9f335510b32729690d1ca3b489)
(br 76
(k 1 1 0x12d)
(br 184
(k 5 14 0x15122a494454a929622a8d93d21a23676844a7210a3b52d14472961)
(k 8 23 0x548704a4aa22d4c51440a6429722f425a3682490a2e4524256a88cf2145245453521a2a52d15119e5a93908545414945551272604d68ea3345445a8ba288368a48c31364d55119a174212b417296825650ccf05699ea49355442a86799a2a2538a91ca3b4512542a418ea88a913e08eaa2454ad29aa4831d512e445846c9caa232ca7095aa2524c30a7494334ed144bc8f225a2a209f5444a95a3342a8a927222a292549271aa3349c8f2194868e514449422a2a48d8a21546695a2f45c9391ca3ab42015a9a8a92142153908b1242b5150a91948e85d0a93343684296a2e433c76a92a88e51440b92563b4678450daa892718d23aa48cd0cf4e452515144868e517a3cb2204b85999e26663927544214ed21a12e8d8a23956111a061d3516a5344a8b6a5613516a63a5aa884282ca56535150aa1352544f99a0b35448a9252364b4a68ed524868a239489))))))))))
(br 164
(br 168
(k 7 16 0x5e89c82f5bd22a92a8e1254bcbb95f63424ab88c519a4cd2d14505ea2a8d93325e9d8668c514ebe85852f23655c4b5390cf4953d12d3b446c272678a7334a286292218d06f33d3924a5146697a19abe93d1da08719e9c8b711a33456a5a19a36856ca708f46c3d8a5272272629523953505c98a16625e62a1e31c2d44e54f33c31d151c616b38c5542d55f454978adaf20e261a363b44e467a4a3951d)
(br 176
(k 7 20 0x4cc4f49295b15b32a57cb195743ca79372761252cc5ca8e12351d6729614d4d44bd2d19a4e44b4b292f59c6da665384cccd0928c24d4434cd4e43349c9331c44742548f244a589a8b299a53c5a92527aa282d46112e59c9c90d0b348c8e93519a9699e08f4b41850f3b402da4aad856a1a678cb12562d270869522051b139061c9d89511ac691d24a534b296a8d9332d21c41858b28a718e5)
(br 184
(k 7 18 0x618c24ac4c92724609193236a5a53c4bc9a93915b27262891a2a51ca90478cf21a9c9572864bc9a99a4088aa9a35476925071a1a46c56c10d5ad2f4f52d24e53c11e2a51b09ba9a48d4f16f11b28a4ec9912b29ca58c714b53c96ad68a859c47a2a2f44545506133c71943494768e22362a424a938b7a8a6785bd3931416f264cf4b48688d9c6488e5)
(k 8 24 0x8a848c8a8e307933c45460c8aa3a22a9392d266ad89c91b23a4d4306b785f4cf4341e8552664d4314a918e1523aa5a21a6689c9c697b021a48101124083999e5a8190aa38c20515604302408d50e23c9690da3945492a067891a5e56c4e467a5a25e2fa9693332a51d750b538c4bc8e93226a6682b69ca3a48d15604810e2534348c209794719a4cc46d151151c68e84cccd4d481604b48e561c9289786682e52f2be2649191d13531423c31ca333c5ba5ac08a39aa26646c8e84cc8f23a6784bc6451b17256d350a92649b98a2b6969654e44e4c886591b3144b4cf13235499b4218a56c9ca1a26646d25086a722f23385a84a7192205e84d4998ea4f4cf2b6c091520433d9113d19a64438afa49418a33d3934260c4c9252fa12d33d2f1c6488c8aca26a26492abe1152048d897a5a4d492ab210d24ac889299e48c8a8e34ed4512f23a4b4ed))))
(br 156
(br 114
(k 1 0 0x0)
(br 113
(k 7 19 0x2aa2aaa683c82665499628c5b8a71c4314292aa29a17a99912a8830848a66c085b92b49c6844109b1462a2538b720410a24e54a9e494488a75c41474ccbd16eb08978a912f5342a4a7086a762f4a6829aa25a88e8bd5fc49d2546c25e33c2a48f18a998b729e29ca1)
(br 134
(k 7 17 0x102878a12ce8a91b0a14d4b08b50455714b433d35196b789111514f17145461d1b13b30c830a715c2766194f3145aa3e2d6244454a116a5e416f5c53b3465e51f302a693d06249e9152b640b0208a84696a408c733c22c5a97a4ed59028c56422c5e946409635ac61840a9e31c15a3897911aa2a2ab894d0618b70c304387530cc714e308539528a8cd19e50829ca7a3e48a5e21e5844882dd0f0f6ad8234b533d1d)
(br 149
(k 7 17 0x4293715b4ed4529e19e6391b45443d3d0629235c52d0bcae2314c0a6a12d33c66863a76a885c867a8a46c6aa661450711795c4448c4b226c4bd9025449b85555b31c264539428a81421ad15166a28cf2ca56ca898a55c488284aca2a244a894d27655cad8c543d2f)
(k 8 20 0x5a99e15a18c2b4bd0610b7a4ab88ea1164945ab1229626ccf0b88c22d4679512daac85485eae29d8b5a9a8a82bccf0cf5d52d056aca1522cc448448cd47c5e94203c8b9a9a6392d152284668639728f866ac204293b31c1e4bd15e448469528d82a4a751d5111f12d4ec9988717a2148104d9712245e8d61462842f8cb16e14e598cd0792f4638ea0b3a365490f040a6628c5b8b92cc5c52d13317a27c638a68a715c4cc53a362bc6a947224910970b319113e2a51b0b32e5512d2354a2843c815c4514410ad0998c32b43a88704a548a711a2665e9420b308f6353311b29ca7846d4d1813225ea8a2e46a9226284cc509460b34cc2447d23c398999722a228c9f0a329c18448a4a0854cc478ada4e12296812d331e4c733d35)))))
(br 172
(k 7 19 0x308a8af65a98f25633d3330a55d1d24a4d48689e91b0c543545133152495690a90a32364289d89da36c488d96e25e658544a7a5e30d7f11b1554ed7508113d544508cb0b8a5e2d4712ea27a5b897a9eb589915a2361429794723e1b6b8897ace48c38c5ba5614286a9a16e92a2a43c7292d)
(br 188
(k 7 20 0x25e2dc4294224a488810f2019c91474939455d49284eca3a3a59c9390d28a3b4a6ac25a93d0b0892a662a4b529e52c9390d2864f49a88d9420a146d455a464429d1b3023024093d12f5c44cd6916e2646592545446c4cc958cca5e5a8a906388b4bc6594b14f29695a2a25e5b897a8a47c25e4ad154f41528da6a0a94d5272864955121e3347292d)
(k 8 29 0x29a03692ec0a5a3541b46112d1c42f6369435c439847836a7651c639231c6644246185352e24bcab93d60476831a3a14486952494a59270a746c878388f215224696aea0b593323c5c8c74b42a51d24e52c8792521a4d48dad206595f2d251d6b1864b4518ad5c429c4b49d95b12a5149998626695967196264868a325ea685496e4948da2a11b45416946ca91863b487a9a4d4b084351b0a74544c8ad0a72dca1a8a494a1036d330a2534b392721a43c9e94525ab08712d4668e510d1725a40361049390d6445c96a4880ed474b51ca4d56125a514c090219646c518aa861d2f2368a94d4ec53cb728e22aa588d94f4dc8f8e521e49c32c8da6630ea288d94716e4bd612ae2de2dc53ca9172584ab8db24e43c7291b4f432c9791b1863b4879451ca335352864b45349994714d4749a95a49551))))))))
(br 136
(br 114
(k 1 0 0x0)
(br 144
(br 106
(k 5 12 0x2bc2e429caf2042bd330a74a43b84093a0b929cb30a922c2047f14127abf8184a111d26629cb924a2accf)
(br 102
(k 7 17 0xafaee0a1264b9146186538b71562bc9705090d09f2522526295223e488e325d6909905caca60c9e98a18a318628ea13e9484589f29c71a4604d972408ab1421430b919c5185906728e5090220c102a08ee4c92514e14e8689482bc9b264928a70d228c4e93e15e264518a730c2825c85114228c9109c8339421a430a9c9320848109924423cb091f27c518a72d4cf)
(br 98
(br 101
(k 6 11 0x4e467c279522cc51c970e35fc27c5c8fe28e2cd2705393e1fcc3848afe13aa38a38ce1c68e8918a54dc8f12917216614e2795226429c5ab261fd5f)
(br 61
(k 7 15 0x5284c93a06627cb50da2bc1025a8990af33c20cc30890f43b44749ca1a308ab1592722645594a16a4e9421864cc19cb52e418c4349f16608a474b50b322c264ed0af1f49109991e26625c5292316a4f85990e1394cc4316913a5784c8ae26671851c331c621ced09f16a8f82792330ca9)
(br 56
(k 8 17 0x23a27428a4f86d2beb5899912548284474a94cc274992ac0d64e84495e614284612ee245410a1156768264a930c264618ab15e5c82a49129c13214eb889f4ac5a46390d172298408d61b32a54b0970a61524f85392231d7709f0b91b47f0a93b42d221ca909231cab0911564e94a2d447c2c94b0ab1b451c5a91d1acbd81723692e28e57d9b24e0972e44c93919c3b54b30a9584aca116a29c4c8c218e4899e13927c2e4971525ac2d85a91629c6186b07512b0d62c89f2bc4a44a5673b523)
(k 8 16 0x26609d4cc539222d2768548ed0ba22c5596a30c10e4884493e33c1c8c3156a089991a06d16abc8891524082aca91332ae5145a93e5048e8830ea26646b220894cc5a8ed0892464f88d1860811accf14e0ed2a4ab033c671224494a1862949728429460c871452663b46344d956548528d628a67a9213d4cc598a093a2a2284b50b548c0daac94e14a548679865c88e822d1d1c63083588313e4e84f84e90619c3aa8a1565d4a291a11a48c449450b34f4b50a916a76864c45a3a12e8d9292ea51422c9d2441064e89b0b32441644887526e38c55b4a1412754505904fa46a49911122a8a15b499))))
(br 90
(k 8 15 0x9184ca7a21a0ce2bd2313e13e4e95f4a44a44f8f62be9989c89147c21a244a727a2a421aaf8b913a4f51f132528156538990ce4785392927c27c2e4ab09f264518528ce8f86b15e598a084f49948c50ca391214a959da0258e21da478a30811ec0f6ae83d8764f895a4e12708151c6725624430c4b1aca115627a5ac57450aaa2960ce558c728a4a54704c93e2456314613a1429ea721562451d0994acb30a31225380ce1223d9592722eaba08f1ac5587a0d22452b12b5f42ad0d09112c4e823c1e9392cd1d2e4cf)
(k 7 16 0x25c6738caf0af5fcaf83aa3e2941563c81c4812ba31c599332943d92503aaba4744b9326784c85546738c94867a3e0da3b8c7079434550398da08325c3a9392961294e0e309933c59871a3a3a90d14e4885385396b1c6468a51865489991f1521ec25c5294e2ee599230a18e21d42e95d06f23c50d3333c47450cc72462a4c311f1860710c61ec5d14b4cccf2becd8a1865a569285143a8832cc3f8912649d)))))
(br 141
(br 118
(k 5 9 0x53413e8f96a0a95349ea5627a57827c5aa4ea28aa9454a42a45a8a52b44f52f)
(br 102
(k 6 16 0xa12649f08d13a2b6998ab10d1442f8524a74a41f4752a48f8a381424fa662042ad0d11a29a618479323d847a566283148f850862892ad8ad8da28c4895213ac986b0a91d4c294d1771862aca70298991226293e4b8e3)
(br 98
(k 8 19 0x26c1384f5ac3185249ead64ac9f0c704d49f21431c48ace5244c8c7a569c8b48da0b91352ce2453910252453132a284884895e2845c8ab18e2649d09f2a202bc478ad5b54714c4ead20ad14d3913d09706915e0d21d46d27a4f8a613a5289e09d28487056a5615a9c93d26427a9c9691f414ab494d26a8e9529984d49f29212e869391021325294e23e0b2294af14515a4bc8504f10a9a89a92f1452728693a12f2a43f89911e959861bb15e1fc46a562e4488810812241a41a48908930c29a3493e2341ac449028689908918e0daa6823c978992a4638810cc2646b524b5)
(k 7 13 0x5748923e06d534a12b614a4a4a7055848abe272a689f47d0d13228a28a5384f551256868a290d27a4cc95aba1731bc8f98e0fe18e4e8ada561e4409861222849914d14d47c14a8f98e5a827a3b9120c35fc4cd1f25e2bcc711f29d392e41d427cb508f8da4bc4fab60f22f853423ea696a948ae88d16a27ca722426ca505392e0a725d3314a4e828ca709d4cc5449c9452d4ad053aba718534ae912294a49335a4a9))))
(br 153
(br 106
(k 4 5 0x4e92b05999625e2bd7b12f224a9)
(br 102
(k 7 17 0xad952a48510be5ec5693953438c0ad952a48b527c978ab1861fc5795f3147b0568a38a91162b4ab1023681e4a90298a925e2443f956508b911a38c7b0ab30d3500ca4f853a52152578750d61dc3f89491638c6d1291c62fa9a2752b04c93e244156524b498a0cb5a4525771424e85788f4aca91c61568f92e0204ad4d4252508ad16a5585b27ca489900f93e15616d6b0560a12522649f14d2b2962e4cf)
(br 98
(br 90
(k 6 12 0x33c2a44484386b2cc67a920861bc638a127c8e82058f0489022a4b305c91e2846d2b6156284af05327c31c31c530ab0ab23cb30da67859996958db)
(br 156
(k 7 21 0x638a297523a5b4a6a826444d48d0911942cc409410914ac9906391a5044097218e18e489420cf15e9584e9022e4550ad0ad1d43329e8ba18e4689e9661568e8c2a9a05315e5bc5582990e5089d0de10e3087d1861a4468a70c72445c85c9669a90a13a0fa13e4391d15a1483e86515a4f4af11e0ca2b48e89d27a27a4789e15e1bc1534a0f40ea5594d03a95a4f91d2845cc50a5e1351951f2a44dc8f8a096625cdb)
(k 8 18 0xa50ccaf9371c6368b78ab0ab256638e31440cc5689a1f426a2793a0da94823cad15630c4e94202927c478a121c31d1d14347c1a4db09f0c728e4289d0af20c5a4911475345695b06f2cccd8408a69470ea25e5599b10e5492914d2e44a4b4ac69a82de2a44f58d4909917229a604a90976949b96f36d4505c8b4952b192f15b2e622c558cb28e2d651c9393e2fa8fa6a34e0ab2a4b688551ca5833d4713a48ace0a959c488b32b426a4e8a115231d1d04a5472ce4dc9389bb4ed783083090a11e5486712914d5f053952658284a90509524f85493a13a67b3e95831ab493a67c9794b15a234bea920a129a5498136d51)))
(k 8 26 0xa196651d5d19613a14e59922122ba88111f14e224598948a751cba95213a568a08ae832d8d51d5115a5f4a6a9229a32c19ea8a962a4c70358c718713a598cb54413a47952958ad8a68539665ed5136c2cc215470a72a4638ad9472741ecad07b1672cc9b96f36d4516f1324a4a691f14e14e47d5b18f4ac27a2999e08d2bc6793d16728ea586394550433ca0a5e47cb309d0b363c2cd5b2de6da722520409426793e13d0b94ac0f652c428772b43e99923a4899e24e22481056a523086b05c814b2458d50cbea4ea493a10a508664b904e9329494514236856d2b5ec5f428a9ca92172c2ace5982ac51cb194b33c9c8478911969581329589123a679392e4508612cc2be958d61fd5d14d0a51664e85599e0b30ce678275af0d616b33cb923c3f8892521424fa566382b52b2a42be9585493e0a6b0a1f4b32de166549222b4a70ab14353467a3e36cb5))))
(br 118
(k 7 16 0x15626450c5590e5488314a4ac264958a09425a82a54525c5182649f1470a11d545106578948b89290ea2645592b28e549252ba488488868ab2d45295a0711551ec4285103dae24aca12a42d2a696a14a56aa210e4ac4c84c95625c5189b0b5294cf0910cf2b49d)
(br 102
(k 6 14 0x4342849b8948b913e52437a1a244cf0ee1324349d09493e9a821a629422448b04c96a534b88972564d43a91f2ba548e3)
(br 146
(k 5 11 0x12b12b2fa5a99e584a28ad2cc15a6789f0cf15a2e2959726382cccf4d4514e3)
(k 8 22 0x33a1a2344fa525a9470ea514252434509712565457932a22c9a96b2743e95d14a50425629a2c252c5f52b244508ada1a142258a32cc2842452b27cb526a1720ae922284b50a166c4ea5628c5598e26c0ce27c448248da5a875136284528810fa4c99e03d942020912868cf244b50de09d2444f916166c29411325c49a8db47c62c5749938c2646d92b13a2e4a095d28e14523c2bc52c1ac47966a48558b34ac31d0d0af2845196a0a12cc7d13e264cf0488cf1728689f1b62ccb89351328f95a0ca81791a204638db4a48908615d2d46da3e15c7189d1325aca905ca8205caa295834828eb584a23539252514599165246d9222de5049d1411f42924e8db26415a27c2cc8d2445342454931c368a113912227c4ac1a53928a5082856b2b50d0488ad2cc991b65a84359505fc59ab68686d18e16a51d2b5ac4e8b595a1c64d4a29872922747d02696a4c8db2a4c5))))))))
(br 144
(br 92
(br 106
(k 7 12 0x26424423ca9015942578a58de1668794e14e3f84784789b14a3784d8ae1021025489129c29c5e8db1fc2bc51d2b4cc18459932628b288785ac79296a3855922399331250de2cc1bc7314e1e82bd2b0f6278296a3aba1ec52cbd23a3099e12b51c28e4c93652c574ab14e25651ca192929e91851ccf0a75c49487f4d4cd)
(br 101
(k 7 18 0xc23945a8b48a293307a2d49e9663948f13d2569193a05291d1524e8bd4f4ac93543c2d47f0de0969450fe6148f264368a909926c55850413c9918ea787f2be4b85947287f26448d2923a1b4b51354cc4741ec4b9324e5690a78de332b88185390c5b0e4e5750a611e99a822ac16499294c50548bd29440846a524944c8971872724d4558992525983f90f0ce9189e9250964a49987f16a4e8e50a92448902651d1bcab94715213ce3)
(br 141
(k 8 16 0x132a38912560aa94b51c975dc30c2c22f4970da224c299d6a4c79254d418747c47cbd33ebb95f21e9d85dc4e4c32564b99f26663c578b54a411a9482244b98e2524a8a70dac6894a7a4b4ae84e4891d44f4ac932435690ab92b0bbabe3f86f18e4b99f31e1c65790f47426a9e95f17a5644c8448751321394d451d7113257cacaee07559d3b07531d1f13313257d1d02b261a8e1028eaee2d29a8b49520a66398a11e1025649a8a918e62b0a14723e4090f29ca5)
(br 91
(k 8 16 0xafa8e43ca729e2f425c528bd4f42bd230a75040db29c3796625651c9706f1b69186db3e1123f98f035a9e504af4a42cc282ba899156448a50c194715e308ae8a79b63784b9322524754b2745045744b8f652c4ec991860ee558db47d4309e94a11e29eab96625c91ad613211d48d3d04ac971bc4c86d98629e3d9234a4282265690832051f1231522048f94e0a096b2b24d54f27443c9e92929cbf89e8330ce8f85ac9d10f2823097a5983089e93a2b25392b15652a722b213a0ab4d51f13d4ed6917a928a58418339252829595e13cb08a71471bce3)
(br 146
(k 7 15 0x9ea8217d5044899e4cc2ba2353911f43d3509a895282c2831d352b226aa084696a0c75649a84ea82be89aac2514cf51c72846943057244598c303699eac97a0afa3e879590b4a7a958a09c64cc505391ca1662b24e84e94a1b438d9727a3345e84505eab207ebf96b08a25665c6709d61463d431412cc0b34ecb594b2f45a8a58b54ac234670ea2457d33d4726414a9a95128238c5a51f21e394a3)
(k 8 21 0x5ea8e0cd23cd3a520468ba5986797aac82c85aab28e8b488fab2878668ea2446849e95d2b2474448a50831362f64ecb399e2768e867a1e294a597a0912765e95d2964f41a51d2cc4f4154cd2ad4309193a2c24dd5d09998a2bc3f87b1126682449d235850b511f5749e8252aa99e2cc9995d23e25233d3d14a4088d19c728c98a12766d85749c912594272448bd23a4d53d2a21564e5330891c4ce844aea29429649c9e94a0ee918578a2932598575232664d448cbd186ce8598a52ca5459309b2462729d84da5264cc09275d49d09d2962ac9dafe0e5272948bd8992cc4e4a594a1772d2448ac93a3953b0528c34e53547c26a2765293a0d69188e93b2463f83f92eb084e84ea7650429e63c894a44b8a588948d570c315952c4c94e38ca309993a2cc4488eaba25c274538664270a614e34891ae2276a28cd26429e4793b5642643345eaca19ea394f5049a90f4e56b))))))
(br 114
(k 1 0 0x0)
(br 84
(br 106
(k 6 11 0x2cc9910f22c22c5708794f08b4a4b32360e652c918a5a9e5b89b03d06a6594e2522aa959474cc22ca78ab12329e14f22d1d2be4d53d14760c11653a520754f42751d2524c85a5294ccc5)
(br 118
(k 5 12 0xab47425d3b1694a43d8a315e51c6192316625248ccd)
(br 98
(k 7 13 0x2b21569b91d09f13d53c2cd1f195455290c89027190f05295e47c0f65a4aa8c34e55d11f15e0bd25c8f18511e528112c789694a5d47b5a5330812d453811eb392b0c613c9704527c4ed0f2642d54546c27c29c998599564091d2be21e14c29e99956266af9352e252838c3884f266aa835071a461c4650f25e82ac9488b53c2ac810912f4af871a1e29c490a291e11e8781ec9b12e22c4087127c43c6f264cb)
(k 8 21 0x2522465e83aa2a14f4e4a58af38c29c718755844a8a516625238c082ba84786f07186a4f90f224bd0a7a7226c8795f29c2468e8e322a2945eac21164e9960db1165e8950a397a47422ce332c0d25b94e09d2f533186388224cb26638c4d8c31240d24e8244bd05ea462dc9f15e204e323e2cc4a87514e4c82662bc2597a15507b4ccbd11a136b68711324f9c643caf91f14a29c3a89d0a125d1b04e51d17a2644f8a52d42b91b15d116264c792938c29d1f26a22a38cb728c252448508a384e9969182f26615c26d1f14a5e9850895a4224b350c2d430ca30e32f49a891915044a524544c94e5b84cd290712744a49912329c53d3530a0994a45a89a88d29d691c66588f88f13e264718bd46ccd))))
(br 102
(k 7 21 0x44855a4a0ed494156bca8e4c8578914a491819c4d95e2465040b52052933c4493e30c19c8b01c4810f61dccf2ac53803d99e5a8a2986c79024343b8a09565185391a24613ea397a15618a28667902112274bd5ac19e94a6a1472f5254e43151b04195e22c559aa508b7)
(br 118
(k 4 10 0x25c4c85a89729611e999355a45189d8f650925)
(br 106
(k 7 16 0x3081a44cd4b19eb49290998a72cc948db0fe2f429c8b184a1014e46c4c8cb4a4578c24b4a4b02574910da06295652c2f4cf1411324944587d27a274949660612f43e83093a2943f88b18a2785995e508cb1e41425b8af2921e4528990fe32c6785398a3984e83c942264398538c224481)
(br 80
(br 94
(k 8 19 0x1fccf14322a5645287d1e42488a92918448cb509f38c224348992b208f13a43d5933666423d390ea1f51506d4d459a4a13905138c9955c48c3f8ac90f08347c5994311d21e91a722645641d48e986186b582cc63a86a783aac2106998a193b14c30c12d1d246cd81ac4b2d415c9933c2726789ca2a9284547f1f4564e30e355ca307313223c6384f0fe16b09d4cc97099294574b50fa23e61aee06198a5292913a3883f9468d8a786108f13e53d570b546c1849711f13aa19250a394b2243a9452c211d13a4b85846151c1f455102102564b54e494a2a11226e47c474b51fc455932944549c8309125dc949660718764f8419614545286d2644a44dd1511d38c6d89948cb7)
(k 8 19 0x19e558ba1568d84f88f1321b4a505291e5784e4812c257c09c9c6564679151755d2c25f49e93227252836d392c24f419e9e9329484ec1c65651508f33c990991c633c7b0fa9c89547418f4a42764082590e23a9489956433c718ce11d19d3d0af23a868204b713d43c7d4e4a313b06d0c54749910e57c23e9d89dad221c4c94a33694a365a8224ab0b305d21e09d27a4089928e23d3933c8d96a25c2045a89f12a31c18e8dad233c5994a10d1024496e14713e314b509b9292d43b851cb54f459a7216a528db48d4306798e26525))
(br 82
(k 1 0 0x0)
(br 90
(br 161
(k 1 0 0x0)
(br 76
(k 6 18 0x9b11624a24a2ca562ba53c8a93e58c5e51d2aa0fe23ccb0cb2041652305d057aba8d8cb55ce323e1b66284f94611d2549283f99623c9e91523e5b8274448bd38cac8baa3a32c8f88d27a9c8b3)
(k 8 28 0x6a22ccb1290959c61c6baaae46cb713b28c2565b94b24e48c3daee08f13e53ce318a32d3922a33c5982352b0558b738c9e90d4e45f4cb2360da348bd2520ce16e9c88f24a28d7521e448a791b2464a45e823d4747428c5e9272824a48e92355c5b4ae8bd32c276ae9472da33c4091d0d24f4868bd236235391e41c647cb70aea762ac8f23a0fa0fa92a82524948bf94b46c23c3390d11a5043e91d4e42dc8d89191d4e44488daea07d51c2ca4ad7848c2accb13915d494af9275acba85e8f23e8692924a4128928ce14415648c7d55c4a423cbd21a448aea36d085b8658ba4943063ea36c992d1412762acaf8c193b23c94b0a07188f4e4ab96e1ed770c196e13e8d9232be21c948cb11a17444ad228e678b32c248871)))
(br 94
(br 64
(k 2 2 0x4c8c5)
(br 103
(k 3 3 0x488a211e56525)
(br 89
(k 2 3 0x2c24a4b7)
(br 75
(k 1 0 0x0)
(br 76
(k 6 14 0x470f20d623c830da244e30832744a84e98a47c3364f8399060c42489d2240dca783e8b993e9c925454ac943)
(k 8 25 0x16e4883c89132c22a4f89109c49427ccb07d12514f32c9a9121963cbb22f8aea361361064e8950f20fa488ab15e3d83d851d274948a95714127606a1a54707b4dc2449b32c11a4896ee582e8b72ea08f62d2507945432d610929411f579252524244aa94111a1e5390912668db7a021afe3c9460c71e4494ba87b1224485b9252be53c16ea39152661ec9e95f23a4d4a48795ad8124e2b2275570b7196244468658f2495390659334e4578952ae26c8d8c324a3883c831c9f4944891e0c71e49d946d781e4234914940c255c1e8691224f99624a8a83e9461475751b065a2a49cab8e207d11e55429e3cab2718c89224d48f86598a9cb422b20c2564cb2c20fa23c79025996558ac9572dc18aac88d0fa1e53912546c4dc93946c984f9391360f255c4d89523c11e99a361ed770b093932c578659222724d8c314691943))))))
(k 4 13 0x13eb582ac4e932184468894e48d8c3286244598af)))))))))))
(br 148
(br 114
(k 1 0 0x0)
(br 92
(br 141
(k 8 18 0x8e857a8e544564525670a4a8e5a91f31e54818654a5e21cc78ab10228e0b25495e1dc3f84488123c2044e84e922284954ac23425ea489995e564a90ee5bc3f88f12f15e9591f6841bc14211c47952538549862648f96e1421863089108d0af3144e8e32a42a51f0531862663790215a15a8f94e13a335254d40a93142a448912275331331352748f8c219a378a889d68c3144e8c32e2a28448c34e43344e93212212b56d5128a0c26684e9429297a26613338c4e8da25e49425e99aa24484796a16a8f823e5c55b2d2449861861865351f25cc7)
(br 147
(k 7 16 0x9a85693919e2863095b1962cc63c6f4cc524ad89c9334d42d89b1966384886795a4e4b515113909aa7255c55aa2a79910b55e450a1a0b9a72ad9435c46ac32cb327252d4102dcb325a66c9112a0915245e96958ca38ad2724c8db)
(br 153
(k 8 20 0x1964bca3819e568acb1a1d431c9118d63c2757d614274b318f4b412e638911664a8cd59c08d31d472b254811e9c8a3196638ac952334bd1810b32b6638cd17a33c4c8ad286408418aa8cb2449d8aa82f499244b0902296334548679025682b5615641812f4cd14d2a432d5133615255a8ea4823d251aa0cb6449c9220a12ce57ca3a4a2b432d57272132acb0219e15a0ad33c5999f69d4d05329e658a7a72a88a68d550432c32c2f4ad23c814ac32c538ad0d5284234508bd13ae885e8959aa144cd1911aa3089c8d57042b4811251aa29e514c583f8ab58cbd8928bd29aa59221965a4568611aaa384e52515a958668cb205810658d56052d056aaa51c6753919656d611770a594f4e5a7047a56af892a9a2be65947545350b314356c1d49c8a9534db)
(k 8 14 0x23a2742cc554c30c368c629522863465484a8b1ab6a7a6a1020b71aa538c34d57909d29e4c8a88cb15a5a85b91d106a08a885246f06f32d4f16e2aa5849c975151524c3139292b8853cc34d459c2d4912c2bc84ecb706f4e44e4c323aa098e0911572dd4f34614e24579057a7251817b2057130c48a860c6aa24e4ad2d45f4918c795f2722725396e1024e4a30be99eb1a82272244205715d4146408618de15abe85185d2144e45396e1462dcb308516a31c5c55933d2f14132d0d06f28228214eab93948c1ec8f0755345345354f2765046d09d2cc272bd9572e25345bc6d264db))))
(br 106
(k 5 11 0xbca56538578c54cc598bd0c6a5a314b8a9e1d7245492a492941)
(br 102
(k 8 19 0x4ac5b88da6a4347685b8a6a6a3b44343d8a790d48c5e891a6a38c4bc8d9dab08568a6a6a45476a563089a8b74e45a4246b088919613a3b41ec99164585430ed23c568c211a9cae21332f4718a311a2ac4c84c98a29c5688d9272dc084249da48828c5a89919623c4314f48ca388da3e236628448c53b41322b55b16a48c7696149c32c04656ab6998e309b2361da478e3151314584b7454811350c316a1026295a1da5e8a70a71da0ed46c9f15647851c56a56978569462728694254941)
(br 118
(k 7 19 0x2aa5448ea365c44bc3154d23649cad2a415b554a68aaa5e6940e627d552562251b081644a92f40a94543089128201e977554a90a927cb894329aa897a4b44e8af28c928549712c24c85349982b56908f22a55c939452f48ea3621403611d1b28c4cc938850892b42f51b28a9788d95e12f07521aa695a314c32a4a112f1226782344cd2f2ae544ad25a534b3)
(br 150
(k 6 13 0x4080b69ca6a09f4d49127a6296112322a1225988918aa481129c8c560448961434b88cc87b36ca901b6939524ccb398a50499)
(br 98
(k 8 14 0x8525e22a9c857aa20514544cccb0e25a897a4e50c4cc40a3619b4bc23cb51271b64c8490995a423a4c92f21a4d5392a250ca1059a725689c93a096488a68c317a2842f48109f09f53427c9a90229a29cc317a151654b48ab14f2f4cb16717a5246da869984348109651437899996978ca9322ae0f6998b510e62c50d4b15629e26a2053332c524b893236d270a29022853d0c318e2f4a492727a0114a15a4caa669a8a889129c244b5132356454ad857b2a16a939020c34543d84b9152048e8bd2922655946ca9)
(br 84
(k 7 17 0x28c5441e428e8a9423094508a5697916e2e26591f1d422c1e429a9991554429a185332844cc9aa365684596e2e222ccb136448990458cb132a384b30e28ebc83896e7182cd2f0a88568a329d2f45451ce30538479c699859902658a8a860a8a562f471a664744c90d4e42724789ca1a28ea49150812b44fa4e0bd2844ad511510332a25b88138c2dea394e2722da71b42122a4a3622a38c869390e346c9391f5846d96a1452642853318626c9d)
(k 8 24 0x1150764f996156978c303b4944e48a96e151244a307123422aa093951417a3091b0d22344785444d27a2889294d28624a9c8cb09513e8d88d91a4349114658427c4748da6649ca694310d4e48a8c58ab4944e49291b1663d8379463c8712d411d08f544a092738c4487130209f454b712f244296478b7246ba88d9460a3a4e71aae26665943093a1a9c8b32d4a29022e22f22445c4389790ec5c545614164504910ce1b4468b3b020b2504510a395527c9cac22ea6048a8b72728e8368912724096a36c9911b08ea36534670cf4bc102c78a248c4e4b71b64f42dc4fa1a01da72cd91b2f4b7959286494a89422746acad)))))))))
(br 92
(br 156
(br 114
(k 1 0 0x0)
(br 109
(k 5 9 0x5042652314553426aad95510a23c892d21414cca391f26a598d5)
(br 134
(k 7 17 0x61863a82568b512f29420c5c46f2960831d4679862ac5aa3e1412ae52c5795a4bc5193b29c4d44d4a72ea5745a96946c33c658528c316a8d98a0a52a43ba9a29a9e88f8c52f44f49ba3a11b23c56c53c204448bd18eada822ee5a5350b89122b652a7616e508528b714e59a3e06296a14a61a3a166538894f414e14a2988fa6a4091d11d6944e8a08af16a638bd33d0f067a6a47d27)
(br 99
(k 8 14 0xc225606125ccb0612f48d98a14423c3c862a664944cc3590a2d4a50c316e1965e899887a820de4cd3525a1c450525023c6b4cc4d93d30ca504f4998c28e92d0b894a9a83711a5983f8b32d49d13b05e8c31665a51f0bd314468814d42454d11f0c52d44e8914b49e9120914b42444682d46127a52a4a1a42769297a16a40814343c854951d0bd1c4514b084d94114a114a683c8c22828e90a10a4cc505250814b4aa8a608d1ac4184d11226c2045e8c24889a81f274474b52b4cf)
(k 8 20 0x1792865451d1aa4cc35448ca70c327612e538ab47c2b43554d0a527533052a6629c7508f04094e21e6193347c1449d09d314314911aa44a6a0af29e43d3527a4ec97a5624608e94e23a678811513150f11d152515712ca355492820a6a564740b55055b29a474978d533d991515bcb093d4b48f8a4a6614f1bcad8658d54cc2dc4cc6f47c354cf0ab1462dc6a94e09994e488a1067951574b88c20a743cb8a3a92a6a59818aa08a08adb225848fa66ae8cf17b03092e56c5985699e35414c510d524428a3d8d511e548488598c2354890a327446c51a3e3353312704799e2446589d1aa998ad89b1a546ca0a3e37a6a14223e23c2849d46c4cca319e11f23c25ca324633d1d03ca3e5698621e4ccb0862a822849912723e13d28e4e82855d47d0f15d2564741424e8cf4d53313d2a247c4e99a21e4ad41494bd)))))
(br 134
(k 1 0 0x0)
(k 8 28 0x2462465b8b34b44d4a91021c42ba969221aa50848d2d31a55d6114f02acad4b4c794f4d4535712aec0856aea1234b5690c323e1660b74b55d12330d6114f2662040f696922684c88a11435c57912d2e2ba8998ae94e16e619355a44ca3a0b72844bca946c1ad2513352c03fa364953329a4bc46cc728655c4cd4b1522cc4cd2b474c092d2d424a999912e22b4b085b88d4b4494991aa2f43888151425653c99a3a23a9d93728a16e2b42dd2d4d423a428b74bc236af95726e59ca29462666592554451c16a8d84cc8528e4ad511b650cab8284b552d1d0da1e45484cd1b15a30c92a6a236a292d5642a4a89454f45c42d44dd1d1ac9a95518a59c5454527aa4812d2441e8892b45184f1332746a92f1961cd5d16a2baa281661ecb74b44490a4944b981296a08cd0910912d465943048a4a978ad24613a9e94d0979222d49e9512922cc91a8a1252445a95d26a2b4428a31964bca1a822a46692d49c878e5)))
(br 106
(k 1 0 0x0)
(br 102
(k 1 0 0x0)
(br 114
(k 1 0 0x0)
(br 90
(br 150
(k 1 0 0x0)
(br 135
(k 1 0 0x0)
(br 156
(k 8 25 0x11e06a33c5189d4bc918b738c6589d85346c598ad10e2f424a46c47a565041732aaae90d19ea898128219e2f432c9d14a5b53327a2c86711a2b48909591e46c5e8cb15a1028688d0d24952708f13b46c23cbd27a234a6862a3a11e33c5394918e4ac468bd29a2946291b1669985e9962c24ec8e9812828688d855a5e32c5293d11a53427cbd4545052515a3c84285ad1b1561566791e204918db1962ce5289796e234868958979362cc23d4d0b746c628cb11a2952715a488710a088108f2828a8771367189109b49c23a7198a2de454cb0aaac26951b15a2cc990670bd4cc4551d0962440f61dd3327c0a54ec5eab247409d5a55d51c17a30863afe4ad2f29a8d8b599e09d23a2c88f1161dc4bc671592f45b94633656c338cf256938db28421a5344ccbd1750bd4cc8904fa1a2665e8a8a9a3089938c266264e31614bc86829a362a28a830aca26827d4d29c8f88698a474a9)
(br 158
(k 1 0 0x0)
(br 160
(k 5 16 0x15f25e24aba96949cae892aae28449d4d10a50c518cb15a47449515)
(br 164
(k 6 16 0x8e88eaba5d4c08979554344754b1121c414d495271274bca592314a474538cf18a48849d0d51420465961454256928ad102998a9)
(br 138
(k 7 20 0xd084c88546c3c9690e262446c2968d94f29a8eac226e4ad810a688eac28dab215525eb0850a9a514a30c88a211e13e8d847834a364347690a13e23c790a7a5eb590225eb08979121c45094d54408127c4d96146c8e8a32a426e4bc52ca14ac9188d850ad258c1f52f14d5642854b12f5451d12f2365493b2dc152a899651c56925)
(k 8 24 0x28eaea366044cc6453b1da48ca3ad22eaaa814746c6594f24a5341f47331a1a43c922c889984c84ca8e24aa794d2861a55d0e264c48ac22ba5358111b12f12f51ca794d16e2b55d30250c9294226ea595714709153451851d4d2dc65848a4a24a1e462a9616119699937296644628a1264abad28e82f4978712c2604568cb51ca794b29a50cab90d1124944cab225601458111a1f5472665a4a6af29296124655527023c57d1b1665a4958ac9961a456a6655c4cd4d16f11b1791e55d16f5ec57d0d2569d85751b29ea5871474a19370b749c50925544296869521272768692f28e5f4b295924628e998ed10226545))))))))
(br 150
(k 3 4 0x1ab0992829c969)
(br 118
(k 5 15 0xaa9634544ac9f2ae5e8a715624a998af0a2830a6654448aaa294a593b2e24ac538af23a4d51b)
(br 147
(k 7 18 0x1332822564ca72244a18cb21a1450f208349499246434448a2a92091515752741e44886da824344ad7111a554a6a7220421a4e91b132494a104887926628c6594d4e486925142a884bc50a72554a49524d4bd0264b75349292f1968a8ad)
(br 135
(k 1 0 0x0)
(br 94
(br 80
(k 7 25 0x11e25e23a479450f22749e96328e36c95a6653c618919324d408f20d15504ab89108f14d11e2a4555451b34f448a5e13e4c8aaa824d55d0790c72362de51a2a30cab89106791e0ba22aac94636c2d651a360c24e8a3a3a99846c8f2a4264564a32363d9354e41f44bc95a3656446d391525048f89d2dca1825c558b34e4ad048ab6a8925)
(k 8 20 0x2a8a683c8894f4565452aa5247100b2b09c64687921a31c4cc9792b2765651b15a292448c20c246c3caa22e29282b24bc3892338c2885187916e3a88f15ab095108d524a91028a8a891b28a48822a4bc4b95726a44a662045189928a2dc3c92529650d410929222049a85188911d1e440a2a1322454508aa5ea885651b2dc4954111b2a4a18cb2740ca4481221847d46c458f253c6181849105909d122478d28910c23e89798a3c83c8ca52d33038c4747923c1563c9962cd33079455b907902248f196314e316647d3324a2dc244ad0449c62cc308a31961e49d50418448aaa09d96f1514bca39c64749aa660e329e51c65ac25c51515a1bc6195213a2a48d11528e48c810a792f23ea08454510a38a538c8fa829991b08a9c627555071aaa1e4a90791944cc8d26539))
(k 7 17 0x22d2f28206d32ca50db166514b493228256897a9a2b21329794d2922b48e952132508285152d255ca489d11225e4c9410cb11a1b64c8a513e30c36ca111529a538af1669c891047a5e2a26591d2a42a44549923a356654b495f504ad4cc504265392d2a1811ec09425444e82687d2a40f2a884e5512a43888e88d284d08c22651b))))))))))))))))))
(br 134
(br 104
(br 143
(br 83
(k 8 20 0x908cd05d0931ac9d8892b63355f1211caba935064abe21eac8a5a524d42457528c6291d0c91caa6872aa612b26a334b08a7a965b9631152429d8a6aea4748f2460972cc2dd2d29a28c91852a2a4ac12b31452875454315290752dcc91ca4752f03355127a19a28c9714a4fd3513f54c26cc90519924d428d3f4ec2449d85193925e9aa9a09690a361261924fca687946c2428d8ba18a2a41b4549722cc750c52564289089599a5b8628c916611eb18b72b648c9f06328c8e8e54444b4448648a546c27656d232dc9085a95614a484969861864849692e534e9)
(br 92
(k 8 19 0xbea424e5931ca2b65042d256d0f23a514938e550c56d752422962c66942bedb91d2eab88668c952d5b05289789326a4a45eab65a55f10f4759327a9c89d894a869f92328c50c72a9a08d0bba42478851044f450c8f334448728529562e85288e19a3b83f94612e1566683f8da14a90866b125d4728d619239490a5e1ca28d4d03591228cb32dc34a62c488cd3429a89ea5626aa98c49a15a428c4d5395c4648ba93b15f5c52f2428d897828c9394b34a2cca6abe15c9ea7258c52c9c8aaaee0975dd1b1569082944f53946c46c3c96a272978cd1870ea4fc2349fa522ac59a429585185dd3946cc914b47511)
(br 155
(br 145
(k 1 1 0xc9)
(br 47
(k 7 22 0x16709094d1b4a89592721566285b92f4a4b391d52c5555f2ee16ec98b892f5ec3268d97b0cfb46c79772be1182be3c8428ba334a0a2211b60cc991e11152d2f26c3264bc8ea96b185354b1360ab68d111d2a98908a8a362dc74a7614d5fcb19711ca4745649495f2e2574a091d2c62dc97a72b984e51b2a2474949412a60c346d2f19a19a5b93b0b53a55b)
(k 8 18 0x2425e8790b517a272474a50a51926189d054912639461ca4289a93e14328c558a90c76fc1e4558a30ba1d82ac28cc71ec6689313e22ca98ce296394850cd0e530c648e20ab50d414444ec3692718639415d5a5430908da22262a9612127a889591114d426d2f46c9d91207b1364ed1b1565ed7713d03f07f46d211212dca68c98ab28c30c1746494d26c5493b4bc7494a478478618d99365153902dc97912c486253b14a19c4999262cad9695051518b1290f6a591b2a61863954d2ba29aa08274a315646c2747291b1ec2887919aad85488117a4d4bb97b1564ec28c61872a22ad8adb3e272c494d0bd13930c9da365742ad4122416ea691b45477)))
(br 173
(br 47
(k 7 16 0x2149781ec6492f10a1749b12e2b24f8c5085334394c312711b314ab0e52cd110959112a659cac893a3648c6b0911ca4545483596a978b29412464a44a52f2226688891b1154bc548a099a4a46d23a5b84489316e2744b4ab1422943250f08530ce9)
(br 38
(k 7 14 0xd629e4ed2f19a27c548930891523b8624891410f2bc88e95226ab48a58a5ae217a166afa7628ac494d26a29aba84e9274753928c0b32244887712d274499461463585b99a9483d8a6a5e30d1b11b1391393254b18a30c25c4e89f2466689c9664bc72a2206e53ce9)
(k 8 18 0x2944e8e506696a1ac5e8a50498d65b835a3a9383b8e506b23a16e94a4e1b8a5894a86b18618792c633493aee0c94e4224b729a25c618cd10a9d83a4c918e30c5e81847f22a4a44a45e93a2249189f992192a988b05731c549461394bd1b03f96a39454a224d815f4bc728d65b91d2ea1461ac9492f29a5d48e8c54e42dc9790a16e74a9e19a156455390408348aa5a85d10f334638c3072912648648692f4a3055a222f4668f209a99a93a361461152dca104296e25ca50fe1e4728cd13a0de0fe5185194f0a324c1ed772dc49cc72d42729390f141454bb8cd1865589c91b2f46b0668de324558a50ce27c3f807e3f9462141eca18f22e674874a36334b508d04e946528932962ac3c8b531c4bcc504547f21e5197a4d850ca6a825443c975037a72a5887ab21469784489f0ea2744da522a6395112cc3b)))
(br 56
(br 200
(k 8 21 0x1151152469784ea221714e46494a22a222a6a3629a74817324c912342687f0fa204668a507f2d49e87522a5b89794d2b25a4bd1150e5534ac85ccc516e03ea768a8c32eeaf8b995f4ac8ea720e54bc4eca35843951115954c4b5231d2a084a4bd0e522a6486d0972ac3a4a50e94742524798ad8845490a5e4a4a295207d14d52c9da724a4ac89ca3627c9186186296a2ad110a53a414a9d89727e48ca30c51924fc46d113164ac91847a2a26ca912b1154bc918559525648d8e9275870a30ab444a092f1410c94ac8e8a5a5e3a4a51275345345312f4544b48aa460c328c294974fc19c95852d110fe4548e96e11558d2f16954c4bd230b70b54bd4d1d214d4451b17da3)
(k 8 19 0x6194d28c74b76152888a58a6a7655888a4622aa989d96924622249d4b50c58c2adbb5ec1ec2ad112a68d828d431d24845a491a2246d8b0a508a8f622d7314614a4b8b7a9a4ac9184e83694a2f48e8e613ebb84f85510225d6305ba76324d195214a5580fe9ca76534bb96950c4e4878a094b5a49194d30c444444909514ac8d8a8a769391e2e628224ea68cfa5e4754b17366c4bc5cc97b465c51b0ab13e2dc5e888a9a18aa091d14c14d2315909d11e4545d11b1e474a760c30ae5289d15f18e5a8a68a0aee5583c8c92a43a4648c72222a466b4211a13e5aaea25e5e91d4ac5f))
(k 7 18 0x2821211248db125c43256123c4286496e5d4549692b20f2294559715445ec8d89591b276af89d88aabe30d2f15911b4bcb198a5d423d1d4e44f42769c8c333e97959156a684e472855a4ea597b16914a11e90a3616946c9094d4ac52c9596e16e669234442ee4b49f8c32369586195643ce9))))))
(br 98
(k 8 24 0x7513d24c4f89e91a9a84e49494f1364c4262bfa969389da8659c9585444749da864bc833225b48a96746c30c46d2f10e13d4d5672422a28e93b2824a45994f29c2362f53115253ca182369893b29e539925a44484ad2f2824d53943c14d324bea5e4b4b89592d254c9392123a50cb29351a3544a09294dc8f05353d2d227246d152ca23aa891e50453d291c427216d475512764bc545672f223a296a88b382356719a27d3523a2f49f94312f65c1e413d2f19a1fc4fa6e1dd392fead8a685b5394dcb496113e5451546ca78b31ec4f429a5394122a05e9415952f2b29094323cad92948c08527c4bcc923a93828290897a964fc3faca2d44297906b56d2b066ab69c847a7a3944dc7b16908f16a2145485a99a9c81755b27c2ad2102a5394f51d0b50853349088f5e44f4c946d11)
(br 138
(k 8 17 0x28c509922fa24609d94659d0f224a5a822b61365195329653454d2709b1462cca78bd0af52d23324b08478a09550e244a420c9294b08752a52f2a22aa1270b756cb32ce29d2f12f5844bd37256948312b2a425041a45ead2152174b49232ea1c43c87517a2825a9921522d49592f13a48d2932c19613ca78a99464c414aad828d5b276a994f196654c902dc659974bc669211929d8c19212cea7a828793729a4a5390205371962dc2bc638bd27628c57c9d8af2d4ca9929c895afa2e2051b0210abd8b53666a432d3b2da6552f4e4a50bd584b4854aa248d1b)
(br 148
(k 8 20 0x59c5ca8632c32d210af13a2c6908cb55c1a5371871123253f14f2c63a8aa88f10611e4f84f8b192e2cc63c5f27e65865a3a29623a9f84d8de2ac2a49f09b2bc68c8891e08f32ca329e498649692a2a684797108b27ca68c9097474b7024a861375544389d16a5d51111120c50c88946286488a8a9a16a16ea194d3248949c0d633a4986848f27e888e948d2b0fe08f27e2423694f15e27d2329a5d4a894e0448cd10a4f55b11e11255875044ab6484b7051a864e84f93f166658484b74ed270fe1ec53a72089106ad814b3254322428c4e51156c4b54f09132d2715b1fc4ec750939223344b4b91422745489389b29e4dc4796a4e4930b529c24d21256978e5)
(br 83
(k 8 18 0x12d2944c49d95932427e9c95747422452a6e15b4755116913e5152309d09d2e45494d1925a5350b496a48c619d28d82052f5047282a49ca3a27e4992d4844c4204891412b65996927e1022889c8e927e5a4919211394b42488d9724d4a5066a823a89c93b2468e85c52f15d0891cc5493916e9885aa8214a748751ca64a1e09f48c49957065d5b59c5acbba5614b59c55a620c61d52f0a3272a689789f2de918578a50b5534908cd2465153746c2364e4a29351d45192f196534959a54fcafa229e8668e52423a42464dc5592f4849fa2254565)
(k 8 24 0x15702d2969461e50f0ea4ac5e8e550c9ba8249c17a65a4246c48ce927202e5412c68792b56c8d88d821e5ed1b4e55b1caac887b4249c43d232ca3a52f15908dab24b4baab615b16697aa65a4a89210e94ec9191a07f4fcb792f15156c485371390cb14328c4ed6f2825d55b11e196bba1e4ac32c23c126b885cab62cc559961e454aa248497a4e172918e94740c4889152aa86593e8d8215694ac196c49594755124650c97a6a25661c3f8ab14a1462a4ad83a89707548c3192627c6182894a1392ba59d5b28a48c66ae216a30cab02e49cb2a294468a11d42ba4e4bc8ea284668c70a2c18b51869fa362cd114f49d))))))
(br 116
(br 138
(br 100
(k 8 16 0x8d8b70aca3e28a9798611a4581754525a4fca48acb2a4a4ad14f11619e5a44ed6b29e4a8578de14e1692721d96a46812f2d4a7256368af2941865384692928c0c4af01699a5685ec8d4e4815c40de08d1b48114a102668469692d45a4416049c819684292948074ad5646116b0952d4ae8c30d892a16a5294e2b4510a70c396a24647ca694525e4e4a72f2b88369865743c8568c2145910a70a725420c8b25619429c750832b466823c8f8aa98611695ab25a418629cca919382cc895ad2052ab245b02a68618a74a46d0369862765393964417c6189595e1c42bca7184a1)
(k 8 23 0x8911f5443f9611264bc29c2a23688f06d29c17c15b1fc5d8be11e1aca71b55907f05129c9f2846582849f1e42c88918925647c9785392f29e0da8f92b0cb13e29c358ab23c1991b455ae24d84f87f2565cca1112ac8368b23894a2c23092113f057a5632d2f14e48c5454f4a456c4695923e1862524bc8d91a25e8f95958427e4ec9694f235510458369865094914e27c4a8591121e44fd61294ad0a11514a430c611d44bc908b512b1369185d33447c2a2618b529256c144cb151584a529e29c2c2d08c210632c7102896e5095225227e525810c22343c820d2b12b56ccd23e2a481))
(br 135
(k 8 24 0xa293b09d0ea9c864a5a2722742946496a5746a8cd0a525a46c8e8d52ed3d0c91230a73253d13d474484d56340a2a465ca7a23a9f87b13d27579029cc91aa5d89ea364649792122446490aa214e27490890aa2b283349d88b13628c5092127209b3349c992a083daba5344691d1aa2942b4a91560c25c82dcc913e23a3787509f152484a5061354bb0a69392344085c94a102a08d505d93d2729694d2760daa299253829aa8ab24e422c02c8912a294b8891324558a69521464f89e97509f4e4a992325a4848d2d51f0ad91d242274a292d29c668204a72bc6385097614eb59430568c91468f8c715e2ec10259d6f2a219201d9025695327e4e42ce40a5e669190184cd2ba514812e55b1760b9214518518de2745087d1768f9361365ecb593b192538ae9214746aa8222ccf)
(br 141
(k 7 16 0x8896a0de11d26c5f2fe2bcc30d62ce0fe56c2d56f4f427a888a923a2ac5693e15d59caf0915944ec888529112ed5125e57ca705397626e56c5d95d44429d1d2745752b0bb11119a14a64aba30e5a4b90978da2243197d1521a42b29f9374444448d12a5a8648bb4d429c5283f9921424d468d512e248489036a6a4ecbb13513f5444fd4527a4dd1130d1f)
(br 150
(br 106
(k 5 11 0x2a20bb29ca0a522a43786495e1768f93d19e0ad22ccd)
(k 8 23 0x6908f90222cb595a23e23e668448c315e12b33c4ac9182fa3e20c1d46d56cad036a3e2bca7205411220cd47d510912ec9e8b505049196a349812c25444885d123135584c085a9224dc33d512b415e0aba5e47d410a2568ab0cf30ccd14e2ea2b48918114130c6d242244814a416e4082242241d42e95a25233caf205413345a93a0950950a719512a61b0294815a6697d56cab8a309199a30d1f11f29c65a824f48116a54559023c8f92f27e5a85a9869491a15e12329225c47d5b50415e23c51a8225c3e99e5688f8ad2dc5d8408ac8a49432ea9489581847547ca48a70539492c6c0a52a08a08622de4a4282c095d47c412b49e8bb01691226a308bb0823e8da15a4a8bd91a07d18447c309125a85109511f1b447ca70fa4bc57844863afa48c254452d426d2b028cb714e8f88d15e4a4811c42bc2b52909547c9e8bb16ab08a78ae8b547c5d92264853d1f0bb29ca9))
(k 8 21 0x11f2d423c32d3f18624c458cf12e2848d12329c4dc234b92d213d2d4bc8a599614e5b897176918cf4444a45d0cf1d424c810bb4741265389559423e9f92312e33c3684e47512e4085aa521f433c3a85ca224bc3e8812748ea8227e0bb4fcaea224ec30ccf25e252409230b55ac25c5fc9f93d112614a8a565a455c9fa461024ac5d99e19e2bc5a9654bd413340b511f24c538cf1763685911f27c2d5231028892f2ca528888bb11f2d4978a72465485d91f19e136458a915614e33caf0fa334d5)))))
(br 100
(br 138
(br 141
(k 8 24 0x1674c5593225f44c4564ad5249e898a7253429c27e2a653ace57cb98c74c4408e323ec3829c14e3c8952be1743d8b295a28c5fc8f59c63a6238c8f82b4a71857909f18d20cc58539365cc71ad615a5c55d05491e2dcae94226e284989869d861cc316b514ae82dca713631c9b95d4ec30c9ca322f227220d4515e09c94eaf97915eac9a933e5742044ec6d0a130d195c49385a826ca994e4dd3b0a296aaf857d2b15f56cc334615957ca2ad60fe2d583139053a725aae21862e25a81b4a718e5ac6189b1069d8de1125e86185d575314bc0a726ea4ae2292c89792ba292184c4991204618a4ab2142514518b89452b638d6b2f25751948c04a90e14e4dd7118e9887525a554ac869d3f4645e94d04dc3f9452049898661cbc94d17a9ca5e5242324dc1d4b8a925394d48d81)
(br 151
(br 160
(k 8 24 0x891453145e8a712653d7b1860812ce9d84d86a24c6782cebfa7668d7b2b45ec528c36c41662f57b15acf8308408ad0e29d96a13728a2d4598674ec22cc31ec12a2f666a762d4508bdb3e3946196e27627620c4595a2dc2545098626c16a25d3b15a12c4ec478c226d7b31c2cc2fe3089b31cbdab60b316f1715ec6d05626c18e4d853966af8ae8449662babd824a8a2fe57d390ad166539069d82fa10d6f2ce9d9830f62e2ae82e936564c097b56c498459864b4a347cb596319606d5fc4d8cb43c5ac5391f0b7a3e5644396356c31456c2cca32b22f4610e24d8cb14f0c55354b17f2b626c9f95e918e3)
(k 8 22 0x538624b5008f61ca754c6594d053a76314c0ab687823d0f30ca59635c4a7828c19cc396a5144ecad92b1c44d89d986b8a3e9c86288fb0e16ab58272c08ad5ac25d1f10f056ae28fb0e4084398648d592ba028d5b11f4ad712969c9552fa59493959246bc84ed1f04d8a74e56b05f0c730e8f9860c72f630c539454e54f2ba5087289518a2dc5e8a91590da07f1461b51f24e255712b414e2aa24eb595a0a75ed4f0e5295711c413b28c2b46136261cb58569815748b14f1c422c7b13b29c30c8f85f2da2549b8ae8432565391e14e5b94214e564564b29372059146427211632d6b27a18aaf8b1a8a1964ad8713b574254c317112b05c43b5e55b05d5753b19e276af84dace10ea294e8794f2a652c514a596513d29e3155b49d3112713153d29))
(br 166
(k 7 24 0xb7272d0847c2b54f2728c84e51f2849b94914949c2b4524a78e229265a46b8826d2360429661a52015460cb3b123151f32e2fea597b4ec1b41374eca7ace67c5a8c30572b62bc9b0af0b4bd946186219a310e1a92b54b48c47d3d09e9834ed0f15b2c653ca993f27620c9ba7227e52c48d0f0f24dccb09b2b694ade29612322ca58c4ab62ed1f2724a4878cb056ace43d1924d41)
(k 8 25 0x32a4d84b4ac8c214e284ad16e30c5aabe3154b0c55cc2b2a59734fcb1a8227ea99191964dc95826e28c5b9532be2b4a78e2b88438bd2961971d45a83890e6252319e57d411424ac93ad64c414605a8c305622ca329c5e49b09e1045688f2040ad57ccd09b16620c5bca715f30ab89462be2b2568bb1e54118a8f862a5a4aca485bd3716b29287891a3209ca1e388ad5c49599615a2546285d95221e14e51967296634bc9494e49ba62056c2de30906a08a088329c61a3e5ac98946509274ec1864ad3b0ad53cbc93710f29e3125694b26e54c0234a743c7126e9d92308d184cb186b588ca4eba929))))
(br 114
(k 1 0 0x0)
(br 135
(br 102
(k 7 16 0x276091a9226c95a360fa6aa7a4e48c89313125650c61a6a272a0822539060d431394ec89504b089d86d48d1f15b2762629589fa924e52f0bd09b03096514347c9b2aea096b1412729583ea5e09b254a72b42729592f2d40b295a2f55b27aa08f6678e3)
(br 90
(k 8 18 0x4bd3d1da388ba8d089525ead81c5754f476ac21021529ea8a27a4bc0c2518b89962dc3b54d0811da5e45ba4e16656aea0c54bc96ac20814bd45605490185495855d01965dab63154924415a09e96a5e29a25a678e328c4f47313d2dc2ba9e8c532c2de3b43918aa28968969960c215a33d5d4bc38c7316e47413b28d5d2ce4b4aca3e2389d92b27a4748fb220714f4bb504534b38aea5e564518b88958539962dc9daea0a22ed1b06217f14e9783198132c2ecb712451850d814b44b45d92f29a5495d4f45745d8c522418a5984aa7a2ec5352b33c71a6219e4f46587b2860c68d93b13b23a13d32c6288f4bc3b4bc8c52b479095a5e54c9d8bb19e56c8716e0a0a3e4487f0d626c4996b2a632c33ca711f4f48d8e328d39)
(k 8 18 0x14e18a65aca28c28ca0a3e38c76823e4493d2ea49c14e9e8ad584988f213d1da3c8aca8a6942a86b1744f44f4a71865059103ca3a38d8316112b50448919262b383124594d0d52445e8cf18e1f40f29da82ad8539614f4618e34bc2764f4a724e53ca181e453a761ac2592711626cb393d47c8d8e318651a7227a33cb086a8c48ad0ad3146a8daa084ed3d4c433d192722e25646a9532324e4b086749e8daa093519e5d89e8d52364e4aca3e38d2d11b1222849889c82369c94eb082364394d29c255952be2f49d95d4c44acc34f428d1f05194e2b25d88746426221ca723210e14e21d390a70d521d5d25a03099654ca70b32b5490ae8f22091912b08b58412ca2a622844f4bc3554f186628e31393b4a9)))
(br 141
(br 118
(k 6 15 0x478711450970ada7243ac21e4a912a5c4508c08da0bd4bc548b4854a5e9c82a53952c4a9221766589c94d2b21c42544f44f55d13931a5a55912211d26d2f12a49c8f4c4b50792b42a443848aba1b519)
(br 113
(k 6 13 0x2b2152978791962b22725180bd674bc2a4911451744bd1115923c244548a32dca704a9221394c41fca312a449a12c25e414b5a49c95d534ba8720f26281465a41e539634208628d6b094d1125e428da1184b5)
(br 143
(k 7 15 0x13b1715342729d80752a4914e45099a5a44652d1394bc5a94e25e16a9d85c427c914e44a9692b2bc8fa13b4e44e49f94e4f4a984ed395355d1391463344a828ca92042052d0da5c45a9860da1523349c8c397129abb89b29c29d951355e43342244f54d17c5189b2d418c5498613d0d6a592f1462a4c70cd27d11)
(br 98
(k 7 14 0x16510227c4788c84c55310ea29111452564748889e2cab49522b231a2a53522227c2052f4e41e42a42a48756d6f0438790ea4e4889529e86252326a9683585686b02ec8717ccb29c4d89f0f60438be989a917d5242a43688944421c5747934210e9784388944567097a629da7a5a80831eca921c21c4f0874b4c3)
(br 178
(k 6 16 0x15233412a54986186308618de0a6a224fc9885d95d56c4444f5315a4a904bc222caa7e25c509524ec448369454c53d13127c56c9d92a27aac99a464a7)
(k 8 22 0x20428952ba98d0b3aea27c29a54a563996a25c16a20451952368319715a4ae897a8a9886a9713345f448d3126a25ab891d145564a6b0216929ab88c223a306b48a512e604ae9452b216a96848c7126266ac21520c621d1d19a5c5390978a32b21b4a295d0ea5493b284246438971460ea0ea668da16e5743c8ca99a1d4c094504e56b4fcc395d13f1d4a960c334b3ae20fe5c49f032a61d6726eb796aa6a2215948c245492724ec1ed1107115b07f4ec4f51132c3d89f2d413f2d45489f32c448b913d12a4daf207d27aae833936b58a28254cb2d43351114219621c284952a44ed2d1454e421c4748c9592a632a9aa7e53427e2787f5bc67c439110cb26c9f15ead94e5d84383699a0a32d25391118e13f25e5487f1265c5450b48cd1c407121ca94442e94d1b53d0a297b15a5488f0fe22463a7204096148cbb96f272539312864ac9b95f26a4ed2d05f2d4c3))))))
(br 156
(k 8 21 0xc19669d833c66ab64ed291962225da4e3145c51f2ce5647693d08f80f66795328c1362ec65b2a9496a2529ea4e24ea7866986066a3ec1a823b4b395950c1364ec3a9467185ac336ae93d116718ae833d3b2d45b888845946534e356c38c94a9e1224c4ed04887d152ad89314623c5b93d25265a4e47d2f026cb18ae0a956c26c9116a29463853966afa3e55447d3711f3145d8e327a54c9a93b262a5815a6789385a98157c679111422f49da3e668c50f221c9e92f1c64a52b)
(br 162
(k 7 20 0xa30e348c5683152732c52ced14b4d413d2ca6287512653ca58ed098a962dc53c713561ece349d2f13d56419693a320911da93891a3264450a7612319e938ed27a4ec97893a92565370ad0e34652b07695a48c4c4cb29a56449d192569f897a8205c99a57c51ab638c334cf44403eaba1d5112765e476a4e59c53d2f27a5651f)
(br 150
(k 8 21 0xca853d3f2eea595d2d69393504bcae96a53d27094a4ea193517115752c9e8955044fca71434dd5b03d9026785dab20b52ae52d2925ea98a7a322322c26796b4ec2be464b4ab65652b15d29e4f4ab9c624e988538cb0753546284f90e28c2e2438a914110ec1a5e3061d41c4565610b51524094e14e3553106597628297ae22825849898a18a9da7a09785aac2ad8c24f450c2b44bccd56c26d3d2042d69791e1469899e0cb1aa4883686594f1aa538a5a864f541081334584a914f1812821c4b094f0a32cd4314113f1fccb2d429c27ccb05a9969f8cf29e4585bc8f30d2909f976504978489662dc124b538d230a31294bc32a23cb49860baa78af8af8e253c2dc518a592f1c463851af633d4316aa0b3a176335890a596950c15f1b43aa9633c52c5a8a7af626d2f0cf33495a822a4ad094a823149e8ad9414bcbfac20b1ac29497135e48d5912f19e4a4694a1ac24acb8a320fe2524897b3551f)
(k 8 19 0xfa53c56c5b93d29e38d5708fa9e4887194625e4456b11f0a3042262888bb15a19a8f93d574a90cd09191f26e38ca199a254518a1a7aae92914d0cd50d4f5a42922b569026d8d1129491f1c6668668cf13c5754d03145dab6b496f1265746790e1293349508888899a948ad92933c7194609494d1dc479492547196e15f4a40b956d694fccb0cb045ab6678e3252978ce9612764bc4085b99a524a6a7a29a27a32d2f0cb2ec56d3b0989462624792b33c8e82cc658bb21c9b8a319a8882249b01793b2244bc448a315cb3057ab69b84784a9364985b97614b0b32553f17323c51849a5e6584593b11e2eccf4a4524a684496e71aea5a86592f131574ed))))))))
(br 92
(br 136
(br 111
(k 7 16 0x1220961222889b9762dea98da37eac8b28912aa33c29c1d8b79222565d88f19636a460234891b42785597618d1f19e57c672720da5348309d16e2045295f11f3145d88719e18c5900d656cbb52c958a696e186ca895846a7a4857147c47d372be33c438ee11f48c47d2b03393d28a16eba9592728f862b3e524c5a9623ebb9572be5982b62cd711532ad1f0a5ab69489198a33d2f)
(br 147
(k 7 18 0x6686e48e95f47c19ca5089176558ad90e23a4eaba19a57cad98a23eb78958b323e484cf05998a23a5589d08d2b452829446a7e2acb797611e67b0e1122865d9391432b452c8f4a456c09318aa6a9606b11e4489d10e314908af5452b25227e4854927223e5181029f88a66856d392aa9786cd2b33d79)
(br 156
(k 7 17 0x958ac8d515226c5594e5ecb98aea860ce33c5d96a15252c5a9868f95305e4c52143340ea1024895f4fd8d14623e9094d28a102484518c31564b84294a5386188f9022ec6f0c513f1465389f97629a28c13cc347ca908917614e9f8c50bb11d1769f86289f976a681ac7b27e8f8ee2b64085d84fcbb224204c50f62de4fc33a3e31847cbb13a5296a16a47c30d4d0873142986f31d1b)
(br 141
(k 8 18 0x15b0a8a961e44395d5346727e9589f93a12327e9e896137544ad15b2a2488438a50f64845588d08d05f0fe4387b15636861ca9a7e29a8f8ab2463b9760a5a8a4bc668aea568f88ea42256b58b513f26abc866ade12b31429abc93f11f2d45192123a5ad4b0a94d4a494526ea8832a9bab62b69a8558464c388d2f2d397732a9fa5626e8f8468a92b4484a52ec2428e91f11d0da1e42893723e12155595156294a68ea11f2145595726e5d8a99672d64dcab95b1375fc9781c5b34fd2b4f4a709d10e087274558438ab484a6a562d4338908b298a5bc275512ba8e82ad211525141b4871465385a95a24221c1451b4870f6294a68b515a10e4e8438512a53f2ecc3)
(k 7 14 0x628ba8678da284488cd0a14bca494e4dca184889599e4fc19e18cac9b32a657d2b15619e5da8229627e2dd2b14b2a65749e94135452ca929c2ee33c97a562865d8ab30d1f16704b0a91d52b13627ab58bb19e0554f4668bb12e1654ac5d8dea089e8a75742740674f52b2aa9489e98a33c8e83d976574b50c5038a7a4dccf14e0e25d85b8a311e19d2930d23)))))
(br 144
(br 106
(k 7 18 0x33c2442cc47d2b14226c8798a2ac16726c5098a254558ea0de0da9599e0c525d290791222049306d03a8932bc9e91f097294951225da8227a1225d8a086d19e47c4b8bb08147425c31a7a25e21c3b92223a21ca94ac5049e833d4127a2a52b54c2be4b8958aa5ec5da5225266850a36129174628cf48ca706f0bb48cdf)
(br 156
(k 7 18 0x23e13b47c4bccf564a988791b47447c37804f2949d3428f8b4af26149b8a728c978bb18a3426791d196a0837ca582f54b28c958a08a717730ca196e2962dc6f8f60a31432dc812cc4f4a1ac68f8ac86196e9d84099e13b2826794b4bca986594f49d29)
(k 8 21 0xbb5f495aa253c969652be4f4a48a1a962dc9b9a72ae2aa9795909498a564aa8cf1764f523028d430caa7a5b8cb1bed891f2be54ca0862a5e362505850df24e9486f92924e46ca988da3abb85dad21a12aa5aca99634bc8e90f33c3144a44a46fa5647412f4756525237c6598a43db1048a524f4a70c52b243caa89160c23a6597613637ccf48c7113f0948df47c408e24bc2496312917430d0f05da1e8e828c4bcb71bd270a72b20b54fc5398a2248f95325e8d819ea1a1e2ecb59571961768e88150411a2ec6fa520c51c51d19e2865750f48d9d09ea3a2ac11e16a67a529788e8c3061a523496e12725e5b91a23e11f2dc6f09d184bd13717a47d1b13f1274a49199608f9762a22ae91a563952937d75)))
(br 140
(k 7 16 0x3944ad271274bc658a7ad63789d84a8ac99626a6694d1392761844e8890a651a8223a4eca696b2dc4e42766598a97a1e1ca11d13b4bcad040a3e5ba1e53848a460872ec61d1f2a28d84e82755129a878a89524e44e4878a94bc1128788d94a2a44b94626a4eca8a5a102949231ca61867833c438ab16619e4092b544aba5223e4a45d98148cdf)
(br 156
(br 160
(k 6 20 0x4d4354cf50c9f93b14619a27613b2b287ab65349f8a119a5eca31aa5ccb3a3e4dc43d2f02e85655b1aa3c82b52f1ac43a1e04095a3c8d554466a5625e94856c6aa3e0498c23351f256af8bb15e3144fcb52aea58e5)
(br 111
(k 5 10 0x14d4ac678ac8d09592045b94b4a46a8979594d51f05eab647d0f)
(k 8 19 0x9a8978d52769681a46792f1223552d7042522f4c491d544978d529ad8838927234d0849c87aa254cac94529a4bd552d21ca47446ae20cf50c43d71028ca543c8ea76284968b582353d47434a3627a14a8f8cf4bc19623693a3a33c8114b0a128c234939024ec658284a7a4e979592569496a2a214627a2768fab22a2a68912d46aaba13d2e24bc409512ce2ce8f8d50d509f8eab3850a3e5c4518ad91f2a45a4a29512ed3546c23e9a92f19e53cad91d4ec29412223e40a36545351aa4ed2b0ac8814d42d69a90e2dc5193d1354bc6a89e8cf23e8ea1e062a6a4751b19e35463087a5e3548e94b2cc102a78c7af24ed291ca53833c629022e25e94d11f19e9a8728b51811ca40a521025a51d08712d1ac47c94902394510bd05c467a5a9a92923a23a5a90230847c4753d14a2ec5aa3628ca10a3043c5a98a23c872764f51b05aa768f9371354ac39529544c3)))
(k 8 17 0x49c102c38428918e296ae21969f94d0bca5e354a70cd53c2868f98614e0a71aa9697130e2d49105a8a72442869695a55c8105188147cc36042b4408b30c1a4e16a9f9892ae4dcad93b53c61aa228429aa593f24619e2869194927e27eb185b8ab33447ca5a6e5682e2ba9229789781024dac6a990614b1ac21d232ecdf0cb2761021855bcaf8c0a3e56a861663552f09e9aa20d635044f411a534204a147c17a19d1f30a57d9127a4d41a56952c1be50a7e18653da1050a9e59caf92f09e55c6696d26a4f4b1ae20156bea962dc62c8137c50d4f47c438c312a56551282958e5)))))
(br 114
(k 1 0 0x0)
(br 84
(br 118
(k 8 17 0x1550585554bc5d91d2ae2452929254412324ea695a55c9da3212728c24ea991f23a534ad2769c852cb49554a4979a129215a27c578c517623c4a92f2849ca861364ec5d94b48448c56a1e18e11925eaa93921c08638c8f91e3c94b27a27223c4bc8e88ead29089da1e62895052ac21c42494d2d42d4850a2a5e1362d53927a2329390f24647413e91a425180ae9797a2bc4a95a242254bb46c2462d51d0b50b54749792729609b48c4751b2969090e242b18918b313e518bb11b044a365a91f0b548451a7224e28cad01093923a2b4b50ea4a45588303696a5d8af1e511)
(br 106
(k 6 17 0x2452353c27a22262862a464588e816ec399d1363a88792a0b71d42aa3a2ba3185990e9e82988707a48cc512310e1a4ac9535e4a725e25e53d1f15329e25691829c975e4b99434a521)
(br 102
(k 8 16 0xa32f43a88102d48f4bd211592428d8274bd32c5b8ad03148f8c22f5191424c44095127a9a893838c4f96a51856c4d91f2d44e48b22a5682d4ad23e5b824d9532c6545554314353d2312327253848d4305ba3e9092f30c4852b4a407b0ad0d26187531427225cad11e1354fcc1a7a538958ab16a5749ca6213f2be23c60da316a6295d5445fc4b95f47d1b01d56516a5bcad98a2429ea4615660c4387d0438ab314b549c0ada4650c4fd8d2d495939654c387513a29c8fa5238d11)
(br 98
(k 8 20 0x12721e15a12715a9496a25265a5e08f03ca3265a5e0f29491606516a8e852aca4a4ae88a824c8f594948754bd2110f13e1e4a7011e53a3a2952146c2426549e9391025a89194e13e8da2214e137474484bb1274ac5346908129c9c85384bca70a74ac9c83a8ad8522b65a8ab8b54f48515b19d6b0c215b1a47b03886d13f2ce2f8ada46538670f6184a1b0e38d1b0b5a5e4848b4442d48d8a888da4613d48cb508149d110a71bc8f09c94e2324786725222d7911b574a790e11b4bc47d2113f25e1762d20a29596f11d2a25d8af46c870874e44bc6914a0bb27290a3e2b51111f104c3)
(br 135
(k 6 18 0x16a5853b2eccb23624c539230b506596a53d1d2a69e827a3e09eb2a421190bd4851527a9785a90e0bb484950cb02cca7484b523e5188a8892ce4bcad)
(k 8 22 0x5ba520a322225627ca70954749796a16a8a87513a16a5d85daca90890a6225e8c84092d38c0cb17a5d965484ad851a3215b4448911124c17a4e4bb4f405f32c4788916d1264dca78cb4e44f84a976176599152d43aa52121136b58a12741765a85aa5e21c519c69382c291a2a034a9a5a92d26e50cab911013623c65a62544930ae20423c891151969789f2d40691962553711e49946275272569495a05391e2ba3c9654844a94d0ad09561cbc8c314e0f29ca520a69111563b88d27229c5296a2424487528c2cd2f09da728a82c2279394bc959430822864a9234b430c4788a95a8ca3e088aa227e438448144469768896108d21d590224e323aaca62026c9d889564e310e1648f8f2b382882349f15b2ec5290e32a3191f1569e84988222221d2f053a2251895951254b512b5e421cc304fc8117657c979590cb12a46844a3e1a41264d94a1965e96a5944ea4211f29c4992f2b426c518ad4651b))))))
(br 106
(k 6 19 0x5e8b35945b9510a084597f564791be47cc514e19e349422ec2ac5e8b34f4bc8504184a719a2dc6f9422ed2903c9424094948496889)
(br 80
(br 136
(br 118
(k 6 12 0xbb48494848529244c50f233c2ecc3046d2125e49cc52ba214a5166274294498a315921c52d2725e1691e521141224b5)
(br 98
(k 7 18 0x564948ad92f19a48411e94a6e5bc9c89085f0cf2ca9bad60692d48c8c212b2d5871069383898614b23cab94e08959541025c67825cbb256949862fea086711e11644a420810829096a14e6685a86194150c978ac94e56c2dab4a969ca3e2521d41d51f12313e9086b25e2725288737c0c6248438cd4641c4690b49565344398615653430c9d6c40da2acc348415f06721d5b23e348be91210ea696a37d1b)
(k 8 18 0xf22e976465272364f45948d92147c948af03ba3633c48455a3e6185581dd1b30ca70bb50413668cc188719e23d3709b8bb2242bebf89d26e9c82f93713a3480fe9fa6e2ccc3a528f850c15d52ca9ad23351f25e16627c6551f4a55b02dc5689093e94989654a28caa724aca8a6e09d4857f0ca99a1ac1ec499121e4bb49c1043588f86b53427c49937176318aeabe21c4f49d46c2564392919e24c46c9f17613e4784496e28ca72d40511028f96a1232d4a711a1d44e8af15630c598bb0bb294df)))
(br 140
(k 8 22 0xc504e5854bd1f2a224610603097f47c3d91629c618853142b4a34bc505394545b8978484bd15a4bd2337c15a0cf28c8b12a30cbd16504598aad830d2b454478b31c69789a94e2dc2f4df43c04ea7648c9a9861beb686c4c368c13a4acc35ac229372f422a6193514c408568fa184ae8a70910da1e4568852951b03e97a17a0892f462a466f9391151768d8ac8cf43c46d3533422a27222a9791625e46c5bb3e29e9097a5742986112f31527061a2a46c3c88a94d2f43685190a4842b44bd1b274ed)
(br 86
(k 1 0 0x0)
(br 148
(k 7 16 0x762dc5d9152d49594104e4cd8832f448c9b9391765a9be2b248c53893033a3e5a94616a48d2703d891a965a85aa762ac0af2ea9196a2443691516625d2b25e1769396e9081232049c88312324c9b9b337caca424bc4852710a628ed)
(k 8 23 0x12b0b50b553411561c950f24bc3d881112428830e28d84a93d25e9384792f24e7685e8554bd2367694606b2145b94a09389328c29c478f25a93d25e4ac8aa720b546cc50cd09208d88a91f4bc6f8ba50459523224b08950a323e46c7103c8b7564492f447c59067b12020d2f564a0a3e48c3c97a348918ea11237c1447108948c8d0c496a1126294a21e46c5da3a0a750417aa7a7616e9581f4bd0df236574a50978655154ecbd2ba29c46ca55645049316e05920426e2962dd414555f0af8cf454a513b5d46296a17a37c8d04184197aac89318a66a3e47446d3d4e44bc0714749d8bb56491a3676837c224ac97a919530d22d4a8939095a7a48cb2a3a33c2e26fa2a3340b74e4bd47c124ed5a521)))))
(br 102
(k 7 22 0x5a8ad09d15a1bc948499364acbb11946c47810ec2ab62ac4b86f9260a225d6f25e53845851252695650c1a7e2d44b94326e48494aa209c94e144b288c8ea8d88d9021bc0da539be22c9388d97616a5698a0595952dd3f1be2525a85395623c2529f9361be25cc52468f8e344448c9c90f232a09222545e889)
(br 136
(k 8 29 0x2722ca29ca0852a3e4a52112115b21c48d2b0ce6f819637c870f25bc37d3f4a45d94525e2fe1be58ca72861662089cab618b37c3141f4a74854b47c23e5988f8a5126358a490e10e5d84e91e08b24c52c9495b2ecb799613615e22c872420ee32c9313e62a4e5a813a24d2907147c5d96a174ad14648856c1d43b89796a2a252c13a126538be2ec5793112e295390b2438438664842098a092378a5aba232b2817c1e47b2420f69796a4651f14638c9111f1f43145381e4b52b43e91237c9e8c346c12116946c14426c908be2cc93a725a85d15124e236296988a5a4e28a9196a3c8468b508529c59a5e1231042248f0e22b424d2f27421c4bc4844b8b357cb891f24e9c8939394a4c50b48692d4a50890c746ca3244ed)
(k 8 18 0xf24bc5151b09102451b25e2aced1e4aa92b4e43b51513922c4bd4104a92f2c291814a448b22cc58440a3a0ab27652c9884d16125414a48939276585714bc8f1764ac2928e97107d584a693115b4e45d84ac552e64884e48128cb749c244cb11d25e26c5d94d25616e27e5352b0ce2f44f8bb2542be4a9395c423452a6209f2542dc5352b25a474918810d62346314d4ec23c5d4a892a5e85e47686f13e2049501b2149c8824884e414e23d1d0ee1f84a93e4097117a534a30a8a3a24c22a4e53b27c5d85288d17624d31256196318988612f417665897a72488f28d96a0b51274e4a09632464ad2f04996a09791a5a92b2721d45e8a51e43888746cc5)))))))))))
(br 135
(br 113
(k 1 0 0x0)
(br 104
(br 138
(br 149
(k 7 19 0x1212942244e8b8a8a18e515654bc2f497a7215b4bc0fa102d5a725a49088f23e4cca497aa992511f1212952304e442b36a985491e5244bccb18e4b4928265391532146588f48cc90cd27a15504bd892ad5b4f4ae8675f426c9e97d23c9c8c0815e30ca733e62d9b19b56c5b43f0ab3563388f4f429d1f13d5240d2478673369983022ad3d56c479330cd5248f8faa9847c6713d2724fd212662a44cc8725e63a220c7444a9890a72254ed)
(br 145
(br 78
(k 7 15 0xaf1825249930a2925e9891415947688e86086189e9822923e93226c3ca823b5610cd1494741aca51492f4cb0be93d1dab0a4216f5c4a493f0cd5842de8ea7a1daa99211611773b5674e422429c9928a28a9c91d16b4852f04f8af07529c66ab60fc30c5994623c56c9b16f0fa1ecad83d96a314264b359c49c584a51361664f99627a05d4f435af628c6689b47d11)
(k 8 19 0x19215b4f4b382981fab6888598ce13656c29c599611869c8bd28c29c668c1ac253d6b2761ec4e45f53d5143b4b08c313e27a28ca713d08928cb33040f62cca793b4f46696b2dc8101668894156c17aadaaa514814bc325250668a717a4c818a8f8b326c3d829ace8885253d19a484b71452ce9c96b276398cb18b0b515e51d252c20d6b585842a69296328ec5a3e4e4b59212924592f059c968d6b583b2fe4f48f8b88458991ad8b29c2cebd96b1ec0f62ce29d25292bd96611613d19aa0a4a4854f0a51112824e57111227253d1d28a32413d5bd27264c184e56f2f4cb1454ec8f))
(br 153
(k 8 20 0xa48cd2aa53d652fa474574a4a764f4cb15b0ae9692b6c58c916b2eaa493d32c27a2947695f1460a532c995856715b47d41059c76aaa1565aca32ee32d410cd4ec9e91d4e432c59c6582a44c9532ccbea7a3255b16f13b4f49c8c929cb9a5e2de142768a51924bcbea4a06b19a4f45492f14622ca72e66eca48a98495532ac9f8d2821c5194e22c9eb9660cbbacec599b1255ec099334ae91d27a274a70ce0ee29ca356c57c830a31ec2642c24e83e9321ac22527131164ab0ab23c648c69612d46399613f57ca095315313d57ca318359c55851b4e1568f89e99610e59c54c5589d56d2f2cd11)
(br 169
(k 8 19 0x13618b14692897866aca53ace24a4e43241a35c5814e44956d24e5852f56c2649c89ca7e484938b715b30541066a824b41755a45ac0852d0ab28e598c5a924c85597a2d664834ada8d614ea38bd22d4117d5849096549415622cbd95b16e28c599215053953c332a094f2f205b8d61e43242ac9928c62c4c92a17f26cc594f33ebd8b3ab6a085599a169295614940ce5e96515290a3e04a8c75042bcb599a928929827684c94718102d4ab4f492ab64fc66d630c95142048311e9794918325e938c284d9250a32ad3d16951caa84953d514116929635ec2653f2b62b693a3e13d29d3909b1692ac5387d1255ecb5a422b647c26c4e493ab61468f8ce23e4e8b989ea5e28a8f95259c174b6b0a24e0be97893a3e3e966888ad896a725253b)
(k 7 13 0x484a48b885d51d0c947ca325ab789893916b4b49091d0c5ad61d44c94114a2ccab1922d6a299612112113a13a51996254a50ea2049e8c931c31c2ac989732cc6488f02cc4db32ad9451ca5ed3d15109c98eaa89cab6272a28ab32d2f)))))
(br 118
(br 96
(k 8 17 0x10a1a450451a722a44e55913252456ca089f14666811eb094e27222c4794646d2313d272a389c89989ca56ac8a11462b2a199f0ab59c2f4bba360a34e56112325615648d6752456495aa22825453d4d464cb485a45192b50c5a56b055ad2a9a822729184e5416642f49a863a821d49e879127295490872644e42569a91b3344cab23165ad4749459c48d3d13946c4fd59055ade928ac82153d6052b055b0693a2228a584ab93d1271571454e4ab50c62cc99610f4b1853a5648c1869d8515472ca276b195623e8892314e23e9595227a2ee9c923132294a8a362c22744f853a3611e618a333521)
(k 8 18 0x1869180ab2943da3a1564498e48c66a862f41234e4af14a2ac5e9320358529565194550d210a992b23a17d3955c2863d8ab4d45f41ac514c196f48d6b14e2941472f52326c4582bd4131c272a0956059c8f26ca7a4650c559212b2c984e844866aa61ed690bd14352523192123334a890a24699b0a1869589995325615e4ca7e928a99591324fcad86294a2b64fc4c95e2429182fa4c95e6685c53d3242ac9d8a52a64d55102755927e4f451a6a5ea362861863d89c9251534fc9384398a2fa4fc7b5a452450d3f27ad089393f64c27e90b0a136bb8d396127e2424e893952286b194a27e4f51b0c314e2ad2b0c30c34842749095e28d230a956d11))
(br 98
(br 136
(br 149
(k 6 11 0x275394bc10a54d39139304548ad8a715243a7a19214e305392da2a5811435a432e29d6513d54c8d853a3e9082e2918609320a24eaa62049883588f15329c389561773049ca364fccd)
(k 8 17 0x25ecd98b2625ac2de368c114a4fd1b16d6142424f51b2a6236918a4ad628818ca990e2a648c9b0a716c5149f123194136324a70e909b3349f2ee8d84085393a458324852bc3049385399a558214a70919364c88e8e219c26c8324e3bab62ce2aea985d4428e556cbda5e0af56d3309e93354c672cc29c094558c116617c35898b0a26223648d3d2f65ac5bc6b1443eace26c8f12108d8e25fd6909f2929193127e236ad83a49b27e298c11661dc1322fe749361d25596d0669564786b0af46c2bc710ec214908979363344d09094a30c1422886d14a46ca90a51ac27cc116641a8605f5fc0e246d3913232454a7a15626c4f899334294559d219a3a44d0cd0c12ac594a29d22ce9c95523a22c59ab61324e46684e4cd46c648a90a53a44e52129d1f))
(br 142
(k 7 13 0x2ac2869d9332462acb30a9052a764cd3907927e9e8ada5a2729093227aa7899823cab50c538538b31391525582cd492742ccc756c27c59a421612a49389da72a798209193528e909492b6a192f46c4b44b52327e2a4528c0982136a19d21412ba4fce90f22d44c92d2a23051f)
(k 8 22 0x2862922642fa2953d1494bc2accd30423cc950425e2466693d11a31c4512f27a4eca54e48d85392327e2d44fcc911a748ae93d09904191e294b0982514398851d2a082ace90ca23c5115d14a2e8978e91a46381e44c89e8cd3042ac4791225a74a824091b11a11e4f4a383948f11a11e9ea5e2b64282ba4ca5e8d85392d3a4c94c44e425e489325e88f8a50a9a824f53911a28a5e8152959732aab289597a4c46396118250d2f2369089185a4988b324622c9d94e20c4d814e98a5e5049c89ca929583591b16625e55853afe1669c93b1362f91e0a948423c8927e3351f29e11b13d2948309aa1847c5f12b16647c1495610e418598ba13a334a48a929c1f427c204ab3342e8d213a5a43492d152484a530535)))
(br 143
(br 83
(k 8 15 0x3a84c8648f2ac895a7a4845a42dd232b65c84c92127a26c9982ad3d276121264cd0c32744f51d3056112d0cd4e5930cd08d19213a4584b1869c8b3936096c59462e218654cab2e629e91833490aa65b99314614f54c91ab61464da4a15615619a5b8b327e1ad5306b48cc985c84cd5366c12d5917d14c54a5616ead89b0e528d111252724c48e88e92130427259cae902a08399320b556d1113b324e912115325a4fcc90cd0c91569884496e28c3243aad21922dc4a94a2e24ec5589c93a0f2668a525a60a6a0a516e908c91d2075484c12b62b257c335354e5471590c32423053b26427a5a95b2d2192988cd04699a5b8ad8c914a0ea258ab2b25c82f982242334c34451b)
(br 78
(br 146
(k 8 17 0x4e4938770a395926c9a84fd111d22f447aa60da918608e94744c83a53910a3d84d893aa62143d89922c3353366c0d623ca528614a3d8618b508b574668b91a51ed2303b9123344d87b2ac295930888ea2653f0ab13260b162464fc5c89519a26423c54c9b2f40f4b31233043044a95f31c2946095627215688888b3e99af61325f4558be8e90f2214668de15d5f47f0be9664f84d98e23a2945e8cd17c25452a4ead8c58618b92949f87516a0f25e85e98256c5649aa8e2651b)
(k 8 17 0x7f29455a22304282aca5a26466cbd1714742a46187f1462ac4d430d1119a3a45189c8ab25a4742769c8ab2de49c8d2d41c4bd26c23c618ab1d2334519820b52346081c4c12f44c8eebf82947489919abf8a917a30462ca313e9182ac5ea363a49509e91e20460860a421e43d96602721d9665d46093f474a891b28c294e903ca4e0ab4e459ab22a4748c14446c42f99a0b34746098e2865eab606f0f6609231361364689a97a0d64c82949fa862642464e51d56c4ecc113946ca30ad94a2b24744ac90a824c88d2cc1212949b07b1714acad96624e4c8cd09928c4acc3444b9))
(br 68
(k 8 20 0x5e85584fc90b225f51b08d3a49512d4e4485110a507318e2628dabe2a61566382e861abe3351b05d5045e89ea761532ac968bd304918559d21d2444618c117aba8be222234648cd17a4b46d0ab2645644b4a1a821214f5110bd30454d2313d2229c8e2bf84ad3125a2cc608a88e954c5e83a51146c4b48d98ead807331c6099362c9f8b31410ab51d4f024b12b78c30ac98e16649cab26d4311613226c17c2d466cb326c8f0ca4fc5c43198e11e60839890a4e55aa6222156a9ab611a2d25e86d19a4b49e85e9824fc4c95b1391855654716f4c51b08b1392ac3051127e4c4ad89aa369982664584d8bd54c8f48d2502952b0c12acada8260c6493b17a1824b51b0c15641824c8bd2fa4ec305351355fd210d2a6a51c9194125a26ab79994e44848d896ab25c49caea04da862ac2a2a18cd5056927e2b28d8c114156c9985e8b893691a4a0368ea908b888db06264608ab4f44f4a3444b9)
(k 8 20 0xe228c2365a93627c22c2d42f47485e9923888126c3a46b0749772d4ab0d191e494b709e96a5a4748c917ca509b11623c5b92a1460da2f49b07b17a5584e4a52dd5b1390a546c215110a52dc2f81b4a5494294bd15661846c5596a3345284a89a12a2363b96e16e4785595b12a2f8ad97a2724444c98618626c8da4a98813523aa191b0be4da7e2ac5b87711e12150c5a84d52146c2d51101d53d2145aa72394a52e428c22c9584b27627823c5e8c21d84792b13e2b611e1195630ccd0a30f6c9823a38a7656c1b8959864953910a13b2dc2548f14c27c1ecc311c204618669562642849c86e35854c8899a2945a88e9421844289517cc11fc918b3))))
(br 83
(br 158
(br 173
(k 8 17 0x2a624a91a82234585392361322749c95328a2ac8d87489c9822724e83049d172428e52955905653111b5bcb51ca648a915d060972224a50729021a88d2aa2a49882369883b8872cd592fa25e28d7108120c358e5264574e91311965149289916e3a42bc36a36394549929682d4a4a721395c4c11526942c246cc1272c08a4aa20669fa3a0b916613257a7258c4e4c10ab1421accd09d0cd5645593903b2e59b0a2a723342504da7215e2ac6089d172284cd0cd236c58c3aa609b15e8d8c227eb08ac91b1d2428668b93021849cb36288438b389b1acaf8b8a623a42aca108d936c584392f67c2e499ac6b782bd1b16615e508b92a511)
(br 145
(k 8 16 0x2e2889452424b428a97ac66dccb89299528a4e4514b1a5e4c57f05c5112e4a2a7e0b91822b2959535fc4e8ae8b097d66cb7a5e1362e44e9462ba0c1192c59164789593913f19b4ad2f1ac30c4b4c915e4844e4674531862722d5711874842d4c144425e8886493e4d842a6a8dace2ba28a74a9e047a6a2364c92b59c4858313f5c57b0e94ec19a14a40ac2514bf85289608159c5f07546c4c8549361715bd3b25628a3a54f0ae9662ba4c939099214668a9274cb)
(k 8 18 0x668a49521442ce8d8a49554ad1114949474828a42302515651512044c8a528214aac83a9814749684953313b24a5052b09da6a51d1b27215290ad206b0d28994445289a992222acace8d8b312f22ca785c45657d19b3665ca2222246cc92ca5152b088a562e4b0ac629ea9a7e2725bc266b39712424d4bf93f5844d8658b089797119a2cd7323c304b092f2ad3b13351405ac593926a5152b0b393f5645c52b0c92b22e6b88ab93f4ad2f13f4741e44ad714d45cd3b46d31)))
(br 153
(k 8 24 0x4ec09fa4a438af5ac4456513157c495590ab1d2a9874a5a2b23352314122c4fd3b1614744b410e59a4a4e45091d2c64ec475554bc15eaf8991928dab618b524265112e64e427c4fd1b18b1cab09a316156ca289c95d2ad310ab14a3244c95b494cb048d5915f182a0a5a25aad98908f5945bc8d9832fa156b295f0bea62ac95b03aa369f89d034aba56c9f8c148ca985bc3955d4c54111b5b405489ac6a622cc2ca98ab6215454444b42bd614bc16f4c461a225b42a49d2829c8a8874a7257452421c8b06b56c618ae8cd2ac2accb444634acafa07530c9900791a648a8a5a9288d898a5aaaace2462fa9883a5490850cd5852556428e92945192b28a3a721251562e49caba56474a3aa7819a288a98afb1a52559282888c6a4a2a496a5615f11619a304ab0af22248ca48c346c65ace08f1522ad6704b32d8b0b34ec156a893925a48d4f0dd96b5a456466a3632c69cb34ad35)
(k 8 21 0xb89215849a92d123514b789689091d26ab09312dea4848d5525aa984d89691d5551b04c9422cc749731869281ad23091996988989d21d254c3a5234944b4a50ab15290847466a624948d9531493a4c112d2224d49089d982aa865890a765984853b5cd8b0a492f27e58caea6a564a08a0a46544a28aa8ae8aeaaa13266a5e2340cd5551b4fc2a53548448539013291ab26741acc146c46ccb1925d4a0846d495ac9ca5a246182658ab1391825f4a29cb26a8d832d236bc46c575236842d652847a4632c3a464a36c285c864a369f8659669285c84295e25e46d1112f09b4b5552c6ad896a62b38a98ae9d212a3a456d230a2ace658a999a928a08a9ab248d21131196335350b72468ea9ea392b)))
(br 153
(br 152
(k 1 0 0x0)
(br 78
(br 101
(k 7 19 0x13b156102a48b4866a9212f2aca192b23648c7507514a9d855ab29a89a91a27653c991354943124942c99a574938a0af226aac97a15212f2a4aea6a24a184bd143505511d223659c9292f2464f53915d2b22a431d391514bc9e93f1d28e8b18b493f57c3344bc3352b58cab15d05f27c1dccd2de23d9f2721b34ac2362fb06bb8598668ee4c8b0866ab650c9a92b49d11)
(k 8 17 0x7b10e3a4b38618478f649cc118505298eb591b15e358ab0a3845a6a4ec8e91e2ad4f13b2866844c8ee07f12a26a608a515925a0f68884d4c346c8f156a1ad225abb829422cbd0a517a4f4b3827cbd334c11569a8990305a72d2ac8bba7a33455a229588d9250b58a8a3a4ac5e9060f69792d26aa196729e9f8a4a4622207757c5e93b1162866390653d5b05245e8f61832be3d99d2e61e899316bd93b15612526448c928bd23a518ab2764b42bd2f56c62cad91d276146a88ab53c5dd2b0d295b05e8f6ae95e06ca79270964ac55a861272225188f0889469c8a9135146a192f304b3))
(k 1 0 0x0)))
(br 78
(br 158
(br 101
(k 8 18 0x2f851c7b28659d5b2ac276ae9392de50cb302f9661c4a505052525aa185653b26a5c896aee2d425e5289f46c9591e29e4d53f0a515c11226d5b23a4d49f823866844936a188f2f44445e96f1563357710a14623cb91fc50c4d56314353c8e88f25e56c4844b49a99a5bd3b08f2929389d91d5dc4ec5f0be8fe5152b04f91e28c9c8548be56c55a3609617d3f3040f63a43c89f132478a917205e5984f9460632de219351165e81e8bd1722a45995b17c4ac9b48c23a4d490ac24e49291127e1475049d87509b2f4485352224fc4089f9394742052d50c2ac11e60a761ccad89b13517d1b04285e1743d9352222042583d0bd1d410a5c8bd2342f49f152918ee2824944ed2f1024843a8ac91a14abb8b49252369a82e29cab68e8a3a2207d11e22ca526a26a4748122215629475304474889352be57456ca94fcc7)
(br 149
(k 6 12 0x12d334938a92924bcad8264cd04c97d5a4854943352115925e2f53912f46c1fc9c8478cb8c11123faee1322b846d7716648c33254d391ac54b5608e9f854d3923613e668c156c334548b32ad11)
(br 89
(k 7 19 0x9b1463044cb3612f1bc1f8468be27c3b85289f14613e2a65793215e5ea4649c8eab614748c3d91e37615d56ca328e49d8b2ae01fb2a444a0ab601ecaf264468888be1dd5b1392f4478265395bd2315b2057f15b246a78ab16115d4bc9aa762a627e9284da221ecb1897ab649c8eae611156c2bc2bc8511e528a313e2b65e8c11270f662cb192d2824c81ec5e95e1cca785e9363042723d89f17ab8af626a4b45b5214ec5a4268992ad43)
(k 8 19 0x1ed1d28203b2249f87b1168893b1d249c2952d56c25e51d5b0b54449d890aee4d573074a7646d6909292d56c9f8ee09dab65c8bd1862b6b490630426c524bd102136528cd1321361acb91522bc6089f1869184589c92d2820ee918e913f0ee22d1126d6713b19a20c3d8ac8bd24a2429a831c5ca7628e20d7b2956912f0af46c3fa7e19a1823e8771521465c8c713e3945eab616730c9d87b31623abd86b48c5582e45bcbd48ca982ac3b0519723b83d97a3955b0bd26a48d6715b31c24a3a49c92723a4455b2465289a861a2248c8e89c8548874455b0a53a53f26d43))))
(k 1 0 0x0))
(k 1 0 0x0))))))))
(br 116
(br 99
(k 7 16 0x1410934cc2344851d32c27c32c7d11a2d4458418ad15d2ad4131429e0c2a687111627c8d0b53144e8a68ea5644ccc14544742043148d054a3a4ed1511254d4f2e6282b391e09f96a2ac14924d3322a274ae8732a45c9968882dc5793b454c91410af15a8e89d982444cf)
(br 144
(k 7 21 0x2645caa62ac5a8a998202e54713e668c133c4e84f976a182ac814f4478a72a20458aea7625eb394a254b50ea33454aca13b454559471720c11562e5414f4cb11f14e4684fd4328e2ac2ec5493a23c27e5a8a49528a854ace13e3345142d4bb28e8a8771465a4558b711e2244fca51062a51f04da866789293d29c2864c8b519624c5389d2e5110ab28633c53a3a0b59412ec3787d51cbc8a70bb47ca893d10222cd5)
(k 8 19 0x23614e8898a9893b1314bc19665d110ee29447865ace262a194f2b2999790a291b0f68889894a3049d92f1594756512754429c9891b25ea382e51d03931440a72065a3a54ca68a994e204a388d56c53440a665452d0a51312ac49d5328a20415629c1d58b2a62ec40a6688820455ac28ea2a09d1768f88714613146c4e8b91020b51bc5ca3e4d93305c93a4183a85ba2a6584445293632c3b85d90e354c50a52724b48d8d52242866298307f32c3988909b0204470ed5b33c5d88e9412224e49289e91548c53d612741764daa60fe8d8888c50ddaa62dccd97b1cc5b4888a51223345483b93b3040ecb720417c4595b1764e82d88b0f61cc4d9061365dc9d93146d1f27d3f)))
(br 136
(br 141
(br 99
(k 7 16 0x498af314c58628a68c52d42e42acc54f456a5618a4182e4935ac2855d0a51bc14a2a4cb8a3534c301569c8612a25aa560d3a56286619725a45086118a2ba5aa664e84acc526c13d3045192107e18c559862742e55d0711262623049f893186bf96a1d42d4c547c2ee1822d493156999961824e4ae89085791e548529362b4ed)
(br 84
(br 118
(k 6 10 0x24c4e4b51562ec568568990f6295590bb15629cc59822bc4ac31456d670f69c8ada8a126a183884494e16c20cc10f69f84795e4384383696a26ca3)
(br 102
(k 8 16 0x18616a1322864e906998568b513a2651f0a11322748f12b09347ca38991d4266499720ada6248c3d947574b59360be2743989b0de26417cb532c1672622849a8cb4fcad85aa9a9e815d4bd3d27eb38a126256d2306f028d351b41c45f4fc4fd3129a0be6592b4cc23c9c9211192625ad3518b51c9595b30427a2569898609f1cc6d13a1d430aa689656c2622893608d67c998c313657c5f47ca7087032c931365ac3888117c43a7e23c24c23c8748c13f1c49189b1b42f9860cb4fca682b4bea7e465812722ac959494c435a654a6a7e48499067d3331621c9f12605f47ca7304c5)
(br 81
(k 5 8 0x27a32c18cb511210e3255b06f27a2b4c129c18b29c4b0a726d1f)
(br 60
(k 7 18 0x26c568418998c347cb91321d4658c918b0e607d21c5aab62bc6185a99613223c4d8cb25664864a3e0ea14d3253d08c0fa428b511a27d590618ae908468c3147324ad0c90850e62bc8712630c448991c4142ad8ad9821c4b929c2842925aa7a264af85ab060ae438a191f196908ab12b11f14e62c43a7a196908a12e4144468992b44ac6587302fab65149b324bb08714e30c9d)
(k 8 22 0x18a0c10714bd67176538b982649098b29c3bace5753d26656c5acae8c199529215b1bcb493129a0de10a284c111a27411cb916a9fa6613d59c47aba26230627a26d674fd7309b13d4fd530c127a27c10a4f53f05f246b0ace27aa998a2c248d2114d2620966093d4d4a709b2a24f4a99832ba5d8a8829cc90a99365dc5c96a284478890a73053d0932ba5343e93d13d2853305ca660ee538bb2744f49989925e24230c9eada2d44f47d0c15f40da4e5672d2a698a9590e12b04d98a6195d12b106525330c313d24d5902e53d26c998833061729089917f3246084d98a5d90ea1890899b3e5dcae9960a73051f)))))
(br 79
(k 8 19 0x15b18220c478cb14e2744486095a264a48ed0a70a71da6085a8a10a726648c0a21f4a74acb798a3b457ace16a5d90e14e648534c90c95c45582d51f1124c89d0538f214e4398208f304ed0c10cc90e4c94d35a332648890c9524c54f429c3025c4c14f46f8ad4d44f426d1f0994cc5742bd3314d2662ea9e957292538508732ed31028a626289d08715b10a539571b34e44f58b23e12613262aee37cc1029cbb0992d53d10227a4e82643055b29cc50af94e56c628cb0cb5dc29c872862bd330b3a46a385394d47d3f047cc12321e4408419422bd330af4fc988c92ba29d353342ac5a8ad15e5182acca85f0da6287d11f3342446087b11f6449196a0c54ad6b0a75741429591f3b4176609120f226c608c529521)
(k 7 17 0x438628369361ec50932544a28a293a16a488a51562ee2725388533e62c2f843956608438c52b22849e95e16a304489761465684fd2318a18a13d315230a1a466682e44894e5a88faee2467690216a3d8398c517616a5c9120c50ac9728f8892722443081f4a72d432c6293a3b4811765288fad22ee1c7314bb8cb1da4099f3162ee5d8628ed17c61982908c9))))
(br 145
(br 114
(k 1 0 0x0)
(br 144
(k 7 19 0x282659792ce284448b911e26cb69490a499e272659660b5a9262c54aca2c251cbcaaa538c58c523aa18a48cb2ec0b32747b13228a2ec5a8d51821761664c8c32e426c5d8f6a18a491631626cb194e15d5c4bc9491122e458c9932d3d0d513223cb89530bb17930e2a6aeae217d27458d996542ba5c99e19e6aa7a9585655515527e2e22653d142b089fa56053a562eda709594e5b57154c264a4a8a8a89382d53d0b550d6109b514ed)
(br 149
(k 8 20 0x5a8870c527c568a91da27e5d4b49821325045499a07e6786692227a1026291f08f09e94e2c662a5e13276860a3eb888f82bd2f5c4630b52b6304790a909923ccd035ae223c23ccd0c11e4750a723e3b5a713d1da2c68fa9a10231423c3349795531457447a7a50d7134e534871762b214e3153d0b6ae29791f0bb15213e8f8813341525d8cd09b4bcc90993b47312f0c50b1a5e538538d62b25d91f5c42e8ad0f23b429c5499a1663b4548ad1d49d54c274978a90a909919ecc97b1825d414e1ac3bae22646548129a33d39054aba5d46fb162eabea7a18a669721822a4d5)
(br 89
(k 8 17 0x172044972a483c9655141ac408ad1422a49d5646a85a88708759ca6aa615d13a4088f1aa1ac9389b2863b45d4769452b22a6608c9172ad82599631e8f9462b21164fca360c0ed13233c64aba16a20515272a497d0ae8cf5254528614e19e1ecb906b07a172608a9274a285757f28651cbb05c85c8bed29969f8146aeab647cbd81accf97730e29c8f90a274bb1be0b61da4d88b0b92e21f456c9b66c1ad7b1710d65d8b88bb1cc9903f1431ad4d54c6aa7a14759ca98304a48939324e887060a2a2e48113929262ab62ce9f84799613d32c43899aa65389f84eab62f65c94533d2f)
(k 8 16 0x10e02d4993b4668cb2044fc915846085186086293d32d3f1424e82866689f96a4f88b15b31627c5d8cb11e60a8a17126c60828cc11ac47d3f17622d5314323e59cc91aa2e40b928613caa8cb182aca7e4bc9882644fc5db0632ca68f22f64bc4790e10eada7a23e21c2795b2ce5c497aa617227e8f9431965acad9461da0a623c9894e132978bb2e250c16122ca70f61cc5c84e93623ca18ac9764384c94d04f4bccb0b394e28a65893ab614e5c94328d4909ea861ecc18572664541f4a70c505f1bc51816c9d1721cca709f12c32c2d4c52b64d93109b50c4cc538c531650c8f11513a4c4a18f6a491f334a9)))))
(br 149
(br 106
(k 6 12 0x2ba4f49d10e182d28609161664f4bb12214e1514ccc895526a11ab393d21c8f95208fa824f429cb95742ccbb0a72a52111f2662ac5d8cf0fa494cd)
(br 99
(k 8 17 0x24c2d4a10ad2921b4c111a15a5485c93a1821824e89b0852a22a29c84793a234b91152a403499e5c90a59433cc902bd432e42157f3142d5150b93042d4468c529a1822e45493a478272454cf1826ac5d14d6721c18a1725a8a8915304930c31923141ac5696a1928a85698267a5e11e2b4ed06f15215d21c8f96a10a67854d511425b4418cb29227e5498a2be27e4e824cb9152998ab0b547c448a998a9c819e389491562dc448cb2d51513f3b43b49991514933c4fd5f0b51b757c454549565342a6b8b02292678c5855986cdaa21122e4a4aea05d2d4a98679863b53930433c9c8578b51668a88a96e1426084995264a7a08b2745a83156d31a8a97d2ba093304cb88d1522865a8608ea16a628ab4f422c2acb518a1d51f1430a523c31461887304ed0c10be2cc4d8939722729e95d33d21)
(br 169
(br 102
(k 7 14 0x5693e8f858ca94f45755b029c9f23d331722ec6ac1f41548d0a22d24f4a115931e57c57d774e49f09b11e2d21b44f451314508628b247ca91928a84f892ae605390eb991e152368478ee08a83f2e624c8f27c8fb3e30c35847849c8f24a4f8ab2b42b4810a92e4c1)
(k 8 19 0x8a93323e284a88891251a75b4be9820ab304ed17237208d5ac5b4114be94e628594c522437c7f16d24c11e5a533275670d39332ee5c9761761715ad6756c524565394548715b5345dc6084791650c5b86083154d14e6bc204b32b237d5105daaebb95d0df4cc871412ba37cbb8b756c19c2cc4f8a939e478df16e8a85d89c85c9524795d08f324ad859a2a1322ac1fcc92d4454498bb14a0b323c5da9a3b4ad8561721f83b9572fe3b4670c116aa18df1e44e450cc915d22cad8ed0c9314608ac95d2e422a3055f1645742645cb724085d8df15b1648a95d2ac304c48b94d45d4f422c61429cb29822245293d3145b46f95d14ead85a8559594e449421c9c982598c913d30e5aca902846094e15255a7aa8a2a9788f89e8b313d13262aee13a2d411e508a916e9ea2a09d634a196d5a40a947cbc8935dcb9024ea09591862a4b4a3eb68b48d3adaa887d2fa4549c818a479396ac8f8a19762a53d30521))
(br 190
(k 8 20 0xcf12713d454c508b17c2b4890890be2b4a90a9286564b31da14e5645d48a9594bc10a5dc54a2a30c3aa7a13e2e8b88ed3265dc9e91548427ccd12f19a346909592f210a8a84c8874cc484ed69c27c5699e608112a687515b0afa7a5355121c3052f07548429ccd2a43665748716e0fca682353d1211d59b090b364c96613a2644092719a6797215925e4f42d49911f48426c9d2cc23c9f1161726289795a3b407727c5387133ccd0c32ba4849896919a5485d45aa7a48432cae9525ac575332a23b5151510a4aa25d49997b0c350c4f55b68c1649e967604335590b38cd6e425b1619ab182a487059204458b30b43340ea998931865481696615214e8a9552a237c5a9020b2768338c3163164359322622d6cf8cfb0230c43634938b88769022fe1724088c85a258c30872a466843a6249c8513313d0a94cccd0c527a62c93aa20a9334694d4c12ac50cc9)
(k 8 17 0xec9289296a14956421450a7a27a9a92129c4d83895208a932908a911521c10eb68bf9432ae5d4b8b1a4d5493143046195a282286ac852aba55cba95514354421c60a92768508c1067aca23c142b293627a4cd310a747c9f0c12a42a450a2a6684fd1f0ab0c121c1bc31487294a913d0a70c121c21d5d2a46d0b533c50c1e44eab22720965a8c109e29a398df1761565484095d0cc0cd774f45444e53d484b306d067a7a4d4ac95d28256c8118266852821c3ca7e112608ae99a5486199e2422b2998cb9331a129d3d0b527a5b493921085274cf176598258909862ad1f62cb90a719e4852f)))))
(br 153
(br 114
(k 1 0 0x0)
(br 99
(k 7 17 0x5cc54d8b04e8a515a28c578b398a49d4304c56750dab12766c13a61ae6286c58d6091182598c58cf324b58274b323c13a24d590b34bc518bd91e166b39723d8609562c62ac6185583047b564458f219251a3e24e09d16a2956313549cc107562c5dcc5a2a25e488ad058c6f29a499273165c89892f314cb)
(br 89
(k 8 17 0x1152ac4587b17b4fc0f64e4bb18223c2ed451152ac21caf8a499e2ac9c8265491762e4448a19425a837ca7176608f211e37d530bb13a568d55649a8608cdab622c5d8c19961bea98ae9391531e4478ab17c4fc6b0b91aa62ca990e262bb8608c919662c439512ba2ba92a6a2ba28a54d1508f66d4914307b292ad8928bb5ecaf4f456c56c628c127419e3d81b47b21c1ed630af12cb911e4d459c2755b22c6a94517b16110ea495611e524cb04e8cf5252702b24394e22c5585788e33e57c5f56cb19270af59d534bc5849f80f66796a2b460ace16a4e8a48b90872042bc9393a19221caf94d0b6a9ab64d46a85393532ca3)
(k 8 16 0x3140655144e94e1ed3f1761460cd274c1192264cb08b2b62ed1f16b23e28c59ccb2ac3345145f14321c9391e27a19a12f4f4afa8a27a4093132c28c5789890ead8334b39962bead87b2e41ec172499961dc564bb0cb1724749d50c60c4ca3e30621cd505c86698aa18bb27a262ad8ad94613a29c5c8c511e4185c87514506e23c99262262ac862862d592c219aadb1a19a314592ac28c0ea8a99a2656714d4f417d2f32c18a559670f62ec3b8458a317223c5d94e43a92062a5e23d95097a8655897b3e57cc891f15123e5753d29a2be32ca68c515649c8f8a7335352a429c2ac146549168f94905793257c55ab61ad53))))
(br 169
(br 85
(k 7 15 0x2ce3b5252aa4e431a335474843053d0cd464a697f12756c1da938a3a425641826295b4f48c8bb50c4849c93d24e56d1508f17f2b659856cb329c494629214542ccc71ca97845431569484455452b653430d4312159c1225a861876ab2264c11aa2e52509916a1da22abc94d13237cc114a354534b91155643427695d2a53d0a30c515a56c5a9169381364f8c3172908a93351f)
(br 93
(k 7 18 0x9913a16e09f3154314e1152643c8a111a294548731252d4b34840c115a2d49d2cc6b0629430c12cd211922484e850cc51362cd211211211e44495b2921662496a2ba9c860a6a0b3264908890a1305250a2a8664a7a0992cc3149d21c3045644c856c5aa7aa28c12ea928a92724649382824c9661c450d1f484b58df2e415d484a927a22c570489431cccd)
(br 77
(k 7 15 0xb382cc8a88aab6dc8a708b08927c598a92b68f8ed26456ca0967126574b7862a8629c19a1b8548b35145395b47c76abe24e08f47ca1939152315211da32421c8aa7a14e27456c56c9947c769460a52a4638ad9660b356d3d0a72b68aa5e27e66ae219b47c7694110e26a9393924a24a504b593959d4d)
(k 8 22 0x2925492f0a94fc0992bc5d24e1725185c8c91e428d712cc29c8712719a2864393e172a68e508a919204a185744ea5e2042bd39029c7695e21cb3464bbab6242c594d0b3242335270a347c4f45b88ca5e5ac9091f4fc4bc3b48123ebd93512125e5bc8a98e3946b056c938c55c456c872cc56819d5b1021cc990b31dc4548317323c4bc629190be394a734e59c27ab881cd7b11e514b1927264314568a718d1f14127261c6f8a724a30c4392f24ed5817cb323e29c93b3606297f14e3553d48447cc18908e29f887166524ad85cca72ce18631d1f15a3552511f46411f3052149c9ab1624ea684fca719f18631c8aa5e49cd394d5ac8b11524e30249c6fa5e24e4f91f1523955f))))
(br 114
(k 1 0 0x0)
(br 118
(k 6 14 0x3d8993048e8b310e30cac9390a28b32ac3056b176145304a12c29085d95b29a9e85d8c70c124e4e451d932d2534ab2b66282ad7b13f5ad670908909672ac4857b27a5642acbb30525)
(br 99
(k 7 17 0x17227a26c2d49fab22be2ad2147cb5826c488792423049c89d2f65c82744e4908671ecb90d647c578a330c5ac24460a5e28cad0611511515ac938873164f525324484ab0ad0911565996b1425a99e32c484a482892109b21c6794d27a2ce484ab2d4504534cb1bcc5)
(k 8 18 0xa94bc264cd0a927cbc8c32822ec5189799e5645445a89e8b30b31868f8cd23218a978992e430c30d1d2724e85949e92f166628cf17646462d1f5145843056b05dab65a93923a4f85a8c58b3a8a13619e2ecb2aa2b99312d22b46096633427d1f4946aa7e1512ce2ce2aca2ab624e4e96651c4f8a3ab233433c20c56d1f514658bb0cd1524e847cb52e42e424a5c82bd2f2ca5155b33c6582d53d2625d91f2cc6aa7eae86084f47d2ac4e94515213e4086696730c21c2a53d2cc30d2f4d450433c9296615d33c18b1eccf2cc574cd1825a46aa8e0ab2da514cf27c16a31413232caf83dae25ca8e2a2608d52cc618ab2ec30c0f2619471322acbb2a42044945a9662e62ccc182bcbb1ac2eca909b2042a4c34fc0bb264b313913f2049b1821364f99e9e83d826c4c966cd98b18609909b2d4b331663c3e8c30b35ecab09f96a5b4619521665d8608c507b2ac9f47d21)))))))))
(br 100
(br 140
(br 141
(k 7 18 0x31ca993b14e5d429c2669f8bd28647d472566686b0cb28c4385385c859ca72c25646192a15d1f19623e35853946276b288713f0cb4ec0a91d4c1196ca865aee276528bd4cd3501b41b5472a4a74bc10e2f49694d2769798a12a0a907b335c107b65425aa992aa689691256ced)
(br 169
(k 8 18 0x8a85b91f22a4a9391790baa728a8c314d2b28f9460c128d3312512b23e4cc5d98257415a928b39828a88f96e22a9c8a79592ce50c2051f0c726c5c88a86b2d64784794e18299946395411da2c2182a192527253425a51851a9a08f47ca1896a666092559d351250ad50c338b7042a4a5855915955c9ca8e2864fc9694f0b729c5348f09b1ac60860873266958a38c1194ad87688a91e2e6608608ca25656a7626647c5d89b1da33c9fa6a23e3944a9726684fc9b2766bc22ccf08f0d66284a8b981ac6788ead85f5742b667943494b305786b2053305e8a926c4584ca2abf815d20454ac2598408de26c4a9350991cc4797f1ca538998c726a2542cc8b07612c1bc539431862d829d2522a314619871155ac9b2c6b38628aeab62c6a68cd08118614223ca72d657492a2a1024546399e14e23cc14ad2f)
(k 8 19 0x4e431d2f0ad8b94b4a885c840946488c112f2a48a88a92f19e63a7e11e66819a8f95118a9f8bd30a31d4511f25a5149ca6a15b47c9d89b0b090e6282ccb909115a4d99e1261463044d99e4ecc719626a5d89a94f24a5454550c0c24e4a71672cc06b29cb332e59d2f15b50c1d4629963940bd5ad851854ec3057716132c988b5a2a47823c204c15858b025a598519524093913f19e9a8cd5845e8651ca2483b44798319a548cb17a394570bd26a928609670c12765197515a28e2ce9aa72176a19255145245e8c517515a36848a6a0ba1b46108721423ccd1ca5c819e59a4a2b6978454b34ec6089d8ed24aa789ca3e166a18928ad1463598e998998e51790cf1ca59c5d4c124a4e541095564629155147685148f92a9a8204c126a4948708f029c7523cc127e4c46795b14d4542b92514117a5c8733343952f0c124a2dc8f9151155c423c8fa9a4ec254cf1da1da33cad31d2b)))
(br 152
(br 106
(k 5 12 0x244574598488cd47d2b2d627ab18a885392f30658d3d29e5489aa4651c1f543060a5651d330a71514bcc5)
(br 141
(k 7 16 0x9e89b13b4d44f58b14d25e265671832bead94e5245e84f80de538ba9368e97f19a2f53f04d97ab385442cea893b304a717a33432d434d4bb15d15d2a29e92f4ac2f49d826ab393e132ad90e27a9586b09e89ea56548428962352f31428a5392527a3064f53f2560a527e9a9733062645455f2664ac92ab20b526cbd2b616719a9a9832de146af92526668cada9a8f89d864d1f24cc7)
(k 8 23 0x4cc4389b15925e13d314bd26a2fe8fa76196b389a8b3a92a182764d4c512f286304cf28e9f91f15123c23c2a55d48c32d3358418a9d8c584bc9eade27a629350fe9d91e09a99625ea498a33d431cc7292b067a563148f91527a57c1ca14e4d84d98a5441cc6b26a21456826c9933c454c14ac12cb30a88aea7a4552b2c64959b12b16725629c4ac991cccb4bc0cb3145393513d22c72853966978315655045051f23c5ac1325245384a91e11e9aa5e22a5ba5662c5d92519423c5352b4ccad872a8e1752cc5946291f0b333c47d4d2f4535851650c54f4a391f2d6b8826d5b18a4bc538334bd33c5351f34e9586591f4d472a46a284ac890c14eca29391365d4b592f0890c34ec8e9472824cd152c24944bc47c2896e1414ad5b24a26cb586324c23a9992b50c30428456a3e50c2764a96607b4cc4ec8b28c4d80d62548510e4d8930952d4609330ee47d2533cc7)))
(br 156
(br 142
(k 6 14 0xb08314bd19104d99e24d5931c8d96157416648ccc9329e85089b24a32c5c8a305199e6393b4fc56d2f11b0b0ab618a8d88f196978ad8d627a519435240f22f48f92f4cca191b11f28c4bccf2769a8d5)
(br 138
(k 6 14 0x13b050a5e0a94bc811825649e8b592f2769194928ea29410bb1334ec358979365cc2dc478598bd19e97a5618127a4ac5b94f2762f24f52f2045e551282adaa614f204b99254fc2764cca328e4f44f4504714bcc7)
(br 146
(k 8 17 0x2f41da959334d4264ae8871333b47930628a11e7699a27e47c6389f9da8d85e8bb05e90e1764fccd4d4ad8ac99ea993d067aa656c0e6a997632c5e4b3ad60c754c3c95118223d430c717a5651b51c2b62f54113547ca3145147292514cd09b28a2844485a8b92c211e608a14f451b8e60cba96704db8e4d423e4d97aac828a4c96f26cb093326a3556d0b388f23eb888f8bb1660bb26c8f90a4d4a10875044f4768cf08728473145305b309b11e4ac538b30a324426a5c91b2846a8ad8ed584af12b30d23)
(k 8 18 0x7690e524266448998c1322438c515d0cf21d510c13b52b13311b19e43a46286524a794617217a07929c891425842f4b90791ac3556d06095a76ab28f9270a68b317aa48cb079182302514c54ac93a5e15f47c08f304a71aa998398ee152408bd1760c123c468851022bced08133c5c99a0a9ab6a48c704f14318131456cbb18133c54db321c2e8adada1aa958a8a9eb38a1b060a8a562248729e3b55923e12f14325ead8bb54c6a91b256584186a98b92ce186a49792ba4fc54ca4ac208946c215532ba2a4b09da919514f40b518e678d511e4ec5c8cb2cc8f94611f1da4089d91e13223cad91f29c2052b091a86152538a6a562ec3051f46c6a8b93352d))))
(br 164
(br 138
(k 6 14 0x19c3945489b0612cc9591e0ad24e4cc610e2638a6821d3d1d421c51c99923276a791e4ac1165ad4d256538573045c5452a209391e4b492ade65881)
(br 142
(k 6 12 0x23d3b29eb084ecb90aea76b0a5e2baac812a3e8a6ab61aca70cb27a62a360b333cc70204a89252cc63a5e254a08a31822ed43)
(br 146
(k 7 17 0x26648c334a8a3623651ca68c12a24bca08b94fc4f52b13503b0e64ac9f0ee2f2a286596615c5c9762de4d4514bb22c25459865196514bd0a706099a9a87106088f2f25393e1825d82ed2b50c1cc8b24c4acc70990b92d4b495125a1841325e935256668c715a18e6099e0b095e5bc8f14e2cc5695128a31ced)
(k 8 18 0x4cd6151453c56941169236b0856a8a6698d0ad0a9146194358770fa22429a6691b25e5688d996998b31330a7a66335232561332d2b392b46ca38ed29c0ae32c5e94346c1952b24e5d83b8a733cc109ea3627ab08ad2cea88e50ab93326a24614632c97a66b094729c50c2b45852f256514b312b304cf1da15a4f46598a1475341ecc125e0be49cbe89b2de6584d9331331ed431414ac334ed23c19ea18b712f1364794f25628e658e625e19e56c998a71462ecb329e0da6592b15a27a5b8e52e412b24d330c125e6789b1da6385d85393562c6288f0a726a3157f09194e0c129c69d234d46554d0cb56c12a53936b386293550c958c746d2d))))
(br 106
(k 5 9 0xcb08518259821d2d0969765749524a958599021e447c91)
(br 146
(k 7 16 0x2a29586684da8e4f48a8a788f22c6782558b47c53423cbd15c2dcbb05391e958c58b328d5305d94715a3342ed3d1262f49a8479da47d530bd15d432b616a2a61769589e9424a84897a12a5453514e5c826ccf0ad3b412d26d430e611610aad8a88c28f92709b3b416e28d5b2ce2ceb59750a12ea2b4a68b797516e9e81596645a2aa982b46096533c3087332615333d3d4acc7)
(k 8 19 0x50c6693f2ae53cac8c526a19e256334ed09699e638bb30415b136544448cd4b45c89350ca30bb2dc50c2cc538bb304638e50c14ac4ad3529a9e82564a9763145193d32c50c23c6593f2a65142eeae8bb19a196a2a5611e63824d432c22cc638c52b52d13548d330cd1964d49e8b70e399e51a4e0cb276ae9671ca1654ac998a19332e43053d4d431c50d3514e3956109998eada5e2f62ba15330451a5a56d431355bc3b5452762ce62c64d431ca31649d350f626c4ad7b276478334aca863945e97204daf62b22dd5b4b449d3309ea5a9593b31d1f0575435645193515947c9e8e516128660a3a2de23ea98e527e204ad84cd5b11f27a5d467a765acc708f32d15)))))))
(br 96
(br 144
(br 138
(k 7 15 0x62a7648c1669193b2643aada63413128a95a5e2cc276ac996be832d7d5042aca08813349e895895886254a48a389d93a1fc5d9412c648ccb05fd5360c9192f28e598ac94128e8f97a09eac22cd2325e4e418a658cf25e639730a72ad1d1233b40a71661d42ecbd0bd5954f2fe14f5ad731792b28f8b3a5e16a95aa63b525)
(br 102
(k 8 23 0xc517208f93d28e4ed1b29c4ed792d650c4084789517215640a9e0fa65a6a047d1b11b15ca711f50c2048f1564ac7530c0ab1411024a8ea0a72a4c514232d351862880e4a71741d42769aa3e3488fab249451c2b9230d1a7a0bb2564aa3e1562864e93e27251cb593d5dd410cb2a49909505da3e2ad2511b06f2742368fa8a418514a117c47c448ab23c2364e9965e82e5250ab264539aa09d91e50c3dac24ac5d85489d146a289593e1424c84790213e29c2653b46ced)
(br 93
(k 8 18 0x12b2945e93514e2cc8d8d512517a55c5045ea865845ccb3a6a26a0cb4d4a52868d8d554427e286a79722cc558a89963548da3a13a0fa4c8cf2fa46c8ea4629e1728e9350a73542ac50c6b14335541055a821726aa562a68d846c9594114a5384d48e9725148d8ab17aa198615350430d4323692a7a2762824d4a181faa662c30c528a724a5644cac24e8a186b24a29cab02f8752e6a189a87f1ec548a70ee2ccb902f24eca732a3a83aa4a9a89d97a2651b0a90b9504d547c47c5f450c3d96653ca285b94e2869d93a15c50ca29962ce54ca2a4618b2d647c64465a760eea183a92a4eac201fd4330c950ee2cc1fc33d5923a29c992e450c5395628250cd505389914a2f48e9864ec3b8cb13e0a7196259432a61dc2f49f33e928538c3106b5a36a382ae9584ca865589da361434ec9d0992cced)
(br 147
(k 7 16 0xc52461260ab33c4e89790232c18e6598ab6827a8ea087d2fa28219963d4328e28291a7a2a60ab54d1f2469a8919430a7b061ad3d12318a27a9da8e0c550c5ad231d459448d3d24c67a3a09524a8f84a851a3e6784f49d2cc4d4cb2f447c31ca291f50c9a8a2a464aced)
(k 8 17 0x26a264c50b298a504a504f4c5594a72b22461569e862a3623665865aca8e807528627a6a14e0e45c94a18e508992749ea3e23e28295853aca4f48e99e3545140b54ec4ea3e12b23e638d524a6794232cbd13528e03c956478c718621d3b16148c14323c4389d4ed1b08f28c5641f491a8a539da13922c27447453d471d411b5cc9ca7a05746caface32c8116156415c991aa4aca709e94e14e15c4f51d20453cd514a2ca4c8204a7a6a35452aa214a4b44ec65a3a3554714f09346c8e8a794723c51c3c99650c9584c8a73556b3144e427a2b9192b25449893b29c9598607d27209d1264188130c5584e53b22d3513528eac827a9d8571164e47529c13aac92d2646a86197a8f8638572c623e28ea18a38ae58cab0b2a8eb592301d5614eca705591e29c5189f2ee21c15c5f46c48d2b3b4a9)))))
(br 140
(br 94
(k 8 16 0x12f14333423c4a9862cc2d6508cd4e44e4cb1322a46f84fc9a9461beac82548d93a6689c9668f84a823c6593a6692f51c5bc6683c89e19a2e8b313a24e3349512721c54d2f22422c3348914727628c2252f27e598a9a3e13a2682753f32c2a69789793a95823ccb17f2a6958fe2923344392f27e54c57054d67099aa69796632c5354913b4ac51d1f09513a668ea8a88d807947c772ac6583b8cb195590cb1590cb51c65076286b392a2cc17c3b93a14a2cc872ec33422a4e82852b4bc4c5910bb60c4accd0ae18640906102b384e86f94325463a3e09530c4089398e448518504a324a1dc9598e1fc4f8bb2b4cf)
(br 142
(k 6 12 0xa74bc678a304e92f2b2be91f15b19e47d43032d2f2a44ed39176564b94fc0cb4bc558cf33e25e598a1a3e644a7a664ed35)
(br 82
(k 7 15 0x14709689d15250c27ca1aa2455591475353f2ca19697854ace04e91e50d330ca96515633ca728e50c4cca959c0cf6056713a3149ca5e18a658534612da2ac3a92d18a274c893947d3508f94129aac812693a822ec8a92a46c534b492d08525a4cca6ab21164e8c54d44545489a99e97a560952662664d433ca14ac33cb913a358ad04cc934ac8f91e061274a699625e25e9591f314c7)
(br 76
(k 7 18 0x1be9d89d2cc4eccb2a650c8da9247c929310c311f0610669524eac233c4497f13319eb59154ecab9434fc2fe9f94911b1662e44797f286438c328e33d2f05395223c5994f59c13b4bd1519e47c99a5612a23e25e5d4aca561962e53f4ec28a2dd3b2de63cbd96713f54c6d15b19e31449a9228619a9da8ea68ac85247d10217414ea48da4fc54ca493a598ac8a99594cc0ded6ace266668c50952b28f92f4ad41)
(k 8 19 0x58c3354f14f11e59d4312f32c59a8e21c4ac50c95141644978a70b92762accb1162cc5cd9f03d53c21c16b21d1b1165388d9861662a4ab08f53c46cb5a862ee34246cbbb4e5a52b12b33d674cc2543152f19e0875149d9692756509d89f27232d331662a4a311b0955349c8a916128633e5387d0512a40f4a189f53c46c1c89d1566199a14e53d8909f286a08b31168f84784cc7d2a6274b304bcab2cc6795a23e54d6d0be9814cd3f0978b921c2549399e9589c8b318a51c21d430c34b424ccb021cc55940c214e33c62a5a2742e4b6a8a43843a721e4604954cc29e53a8eb386786790e2ac6594607546d1f042a8a0cf14e9994f19696842a3eaca6a17d22a5b423eba8a998e4a97b11552428c870b319697897a56a0842953099a5a635352924ad594ec81)))))
(br 156
(br 102
(k 8 20 0x9a8aa95a15a32c6f16759453ca722a14eb88ea13aac84c91b4ac0cb0a69a8c30b908fa5ac484ec3d5942886529c4d5711d4ac84d4a709a274ad89a89d3128f89aae25646914d454a924a09995a3a94727ea080ad47c548cb4cc3ea6a29ea993f03ea6a958c306585f4d54122a4081fc9289d28423d6f0bb54c20ccf12324a51c3d8bb2b615cb78a29962ad152f408521c5491e54ca78c30f620451c5387b24e4f86508f1b91029693a2361529593b2f429cad94613a5d9da2562b25e93f102988d5)
(br 81
(k 7 17 0x2cc0c72e51b19e4541aa549350965382a4a722c29cb32ee0ed6cd6b21c56d4f05091e01e568b92ac4f4474a0a6665899891a7a4d47691f49c2f41ad1f18e1da08f50d335ac5c863a362a45398605ea6a1f498a3e5d4b8823e9a9066795311f13354ca28cb4542b6a9a5e22a4cca19355253b)
(br 151
(k 6 15 0x23a354a726631c9a88f0a759ca917a29254c5645b9492829d8a4a664d42dcab2cc18aada4e1154eccb0b2a622f233cc38a718a9d8d51514d44ec5eb8e5052b031ca54ac31d3517a2e42f4811332a4c3)
(k 8 20 0xa71614d4a995b2864ac2b45bcada9a5d4a3a9e0a51912f4ad8d54cc5a899246505772da2568a85ea4a1422241425e88120c5c8638d6264478a730c4d422cad05fd3147c5984197626ac892528a4546597a3547d14313318629cb594329e9a9152b61868da3a09f2764788b17618653813e8f9452a253c47d8d4d48a9562d44c8a93b415b2045996f29e9683e89285d972236538cf274544a7a5a9a89f9322a68a82e54111b5b4a697748c6a85988f22a5e8998ada462ee8d94d3b452531052aa631c5349317a14e9a84acbd25a354a699e1022f48a89325a33c9d09aa36354bb04e94e2cc4ac9a97a22a5a9da09d4d496972ac818e998b32a2a19232b64551d0c72664ec8d8a097a2769f91d246c190e49c1232cc51d3f0612626392b564a484fd2325610ea9aca2a6a68d50658aca36a188dab64cd1d12d14e2a44f85d29e28a4394d3b53d))))
(br 160
(br 149
(k 8 23 0xafa7a565692c61764298125e23c6686690249c9f8a493d14a5a4ac92731c24eb295919a2ec9e86397a47c2ecd51492657501f49518e615790df2046a92f5153113a54c5c8a18b3861a8654cb586aa8a5d8b4b262a20b92b44cd671da4f4a9a86c08d38b4afa2fa6595328a668a2842aa2978df13349d350a6899334359890991bec58558a98ab4f48718e51431c2ea63af251447ca699a4a8668d698923e54c9959c2642649d27a132558c711f4d5690c7054d1f5d448cc7a7a5445a4c72cea1823ebc9330933349518e314a8a9a5c9591a5056d771acbb1714f46f9aa9684e830cbb29e49c9918e5445684a94a0a993a30ca29765e86388913225412d264952e431cbd33c2644d53d19e27a5c94e1661acd50ac976214938cd3b525)
(br 169
(k 8 16 0xab96b22c5a4ab28a5446fa6a14347c9e9762c29395b27619a2862ac810a49567693f05189550c9e96131c27c28ced149255690a71da1028fab21462929e82c92a52827aa198e47cb9030899ac237c811763b4b304e8df24e4cc2e4bb01690e4cc9d9473148f9664ca5a1611568f8b39591322ac1ac8b27647c8f0c756c4fca70ac88713d2ac3c8bb5841bcbd11227a2540d64e8fa23c23d3b10e4c8df2cd1518b0d292762d1f19e0b7ab231d4f56c22a45ad623e2586190e0a52b2638ed0d52cc2dc518d53064fd5b1ac13296845aa255cba8df4f41e428c76a9e2b69e85f31664c5e41da2654f565150cf49cbf8871be5585599a27e27a5c84f4b94d41e4ed08f95620cbd2ed25)
(br 145
(k 7 20 0x454ccac29f88916719656c9d8ad1da334929431764fc8ea922f447c2cab5893996478a1af62ed3508909f26a4755919926433450c5d93b2cc33499a6a23a4f5155241324f95b12aa28565452f49d0810c591e5ac5d94508f22414e3c88912a4083a9692b22f4cb4d44cade186284568ae10e4749394509910e2049da5a17632c5288719e5ad352e42f4d5)
(k 8 21 0xed12a30c6796359c2d2b38894f43c85596b196518cd24e5645e831c224a792710a5595919a7689319e15a5d8b393a2e44ca4a1275249ea5e15633c5d8b34c48e85e81d4cd33cb28559da4c4ac91d15947c23e62d5f1965ecab96326251c8ea7a38e32c33cc34bd3517516f25e31d15286544678bb0814b4768a4a7a1669391f0b0a7a50c8f97511531d1d4ec1aa21c5188f99a50c13e9f9812de2cd494b4978a4a7a2f42c250c97ace4fc5e94931c6f8a1a4e076ab2638598cb4fc1beb395b16729c6540ee5e94d28c938bb32d490c74f45849fa3e8a8b39491674bc1ecb58b1a5e1565acc30a362c5d95950c335551a14f46f8b5a4e0b099e2f58b1775eca1a3e9a8b098b26265ca195b47533))))
(k 8 21 0x5e85285597a29e6393f2b6a391b1152ee14e47c62951115524810a72ac47c314a946c314a498e9d84c92f27618a638bd236a68d50a48a199e638639025bc4ec8f2c22ac0aca6613e9e94e24c6385498a9f89f97a8da3a26627e514991332f430d4d1aa46d670408a54ecb38d529e05288129c668894ec1f830d1b2f42fe9d95624d1f02ad1f2942e84a8cb2f4254d528a2ccbb14f2f210e3351b3140bd2ec8eaa249ca78a325e3356b28627aa38b09431be4945399e27629d634d41614f419a9da3e33c8da6a51446c9911b11e5e8d548c0a722c659332944f8b314d0a518a9a98e18e4bc4bccf2f414e9a8c762c4bc33c8a97aa289e88148c13d4ed7d28a2045289507f2f430c4785e90e9193227a14a8f8bd13256c6293346c2a2538df0a74d4b59333552b)))))
(br 140
(br 92
(br 142
(k 6 13 0x10a4e49689998312f28e47c6297a1422cd591515d55d051899ab24ed3f2c254821c6194750c37813aa1aba6793b126314c704fd512b65852f33e18ac88bb146a4833d2f28e47cb49392769a8e5)
(br 94
(k 7 16 0x12f0e213a2de9793950424e504958b32757d302141274911414d4408a14cca68ad8574c346c5b88d9322b6a084c87f534504ad09a93a1e466a7237d1f0368af264274b311f30c6f99e242156978658de1321412cd2f12f5348f13346c484c312f37cc5)
(k 8 19 0x81242ac890a8e1669583085f58f0ba90859a9a4a8e514729a19d4ec9d18a2844086284aca49524853b12a25e314c70ab2424eca6a8ea88276b08c215918547142205ad04cca913aa88a124220456b420aea5a2b433c53a9aa88a8a724845b490b4215262b2a102c480992749d94d0954b4612c2215591331865489098e1495447112d2057d0a925a1b45084ec1bcbb51c4b44ed1b47c274cf565711ca52825e5992b30a5dc4bd6d4842a62869093b2cc4ed51052a425753f0a523e4cd2b15d1dc9d15a2ba4cc909470a550cb092519e6394d095996494a68408eaa284ac2cd2127e13a63862a9a1355d11f2b5390ba8c228e9099a395410a08a708d92a8f8892de1964089292f13a598ea5340ba5353925a2422769993a5285988929a27e40b1a24227e9794d19a628548b30a929c59c8f92a1252ad2113a0f66684a84ea423357114f2669da8e0b09412549ca8629c9589133d35)))
(br 114
(k 1 0 0x0)
(br 80
(k 8 19 0x12b4bc13a53a6a25e638408a5132635210c723e4ec6784788aab24ac790df0b75649ca8209d50426d151675342a51f11f2dc2755928c1e433c9d0fe29459cc1a2a3148708f1460be4955912a9a823c8dafe25433ca1946236b6820c7d1765b8166a3a2a33d2548418e2dc8d8a356c2b615a6288a9464d8b75fc33daf32e1321ec51ace18a265430be4cc4ac8f067aa627454d332cd2f2f44ec4944188f256ac854d3f0734ad410cf11f22a23697867946ac856c3919eb8847c5d504bd09d0df47c4b1262420965e92b08519e17c3d87224c9509d2369a8a933425e314acaba2eaad85ea7e5849da3a13a0f610a2764c9762d24788d95e2a6618a991b28ccd1662944ccae95a0912f44eaa20bd46ca911b484ed)
(br 84
(k 8 21 0xbb46c8a8b75646589d0ea26621d2f09588717a4d4638598a52ae23623c87262b08ad89891d1e441098ab6b884c847a3a32c3688e95a0f24e4bd6042052d0874544741e4bd5441964784789aa56418439512625983091d29c4f09923648a5e6289a85944da721ecbe9350e25e82363797a17a458a732c32c4acc528614a598a74bc17665ab228e5ba421025189506126206d29d4d11f08918a4889fa42236b895b0e23a8a69470989969d83dac24e5150999965e99a29a59c6685689c93b2f51b242474ed)
(k 8 21 0x2cc4548fab233c448c51365e88a8c511223c8f85e93616653ace22a568538b35d54103992b4549504cd7d2f418a598ad022a4dab650cbd25a408a754c2b662840a2a95931141256558a6ac21368d88a92a978a191f15611f505450cf092a864fcbb8c52e629c2f54f51c1765e92b4548faa65842f46593f14e4c51b48414a282be9472cc4848b0ee5c4a684592121c4f8255531530b3275590d8ae2978979224c416e9591f29e5ac3152f14532ca1861a369097a9d83154100ec92af2a08da2764484a92533c1c5151451472622444949c8cb5049f4fc254a08a0a3e147504cf04fa824ed1548451cad84ec9d28613a5d85da366585d92a13a23d1f09533cbd0cb1152f4ad8275154ad2f3341613154927e8e84e88f0912f4518810af46c558b314a2b4ed)))))
(br 144
(br 92
(br 143
(k 8 16 0x16919e574564b4a725e85e94a27eb0a762ba096ad26195116a574575772f2aca36146be8a395d1760d62dc5d85b85d892da82dc99605691ca33c4ac554b3b322b2a2a72a080baa09711971b43d92a282598184bb1412cca511a18651cbd19f0b351d7b2e646d250bd8a71762acb313946c28c61851aa62dc5384d84a8890da0f25ea4a24a378a746cb193b08d0ea0a925a528d2b0ad22724945d85e8c30931bc494b714e8d9414fc67a6a2ba132558959765cc929350bb29e2a47b0a38e62b24ca3658cd5)
(br 158
(k 7 16 0x9d83393246c92832cae84e855996b48c750c50cb715f494a9a82050d2725aa093a2ec5396124abe848d3914e55c53da12e628217a4ed2332d1d09911d2dca091b5dc24646d1d17351cbe83babe4aca9a7e286136928ab14e2ec174928bb14e8d89d9969a85a85ea4a6786283092b2ec5391b0aa13233c811233345e84386f2a4d5)
(k 8 21 0x19e0bbaba2045e89d24ea88cf1849ca821aa1969aa4a19e1962cd1d28223cb505d96a2cc678bd25e5046aaf230c4c86794e1aa02d4bb2c2658b7544679394ec5388e8a72ce8d9632a64bd830c309f8b314a658bb9aa60c9ca8227e3551d26a46c6789931491854859c53a92599572720bb46cd504caaa524c584ca46658538d553c525630b705854f0ae1fcbb26a314cb1495cd3b0d52a61aa67a4a0234b30da3345791d09548c990a546c32ca90b31dc504d52ec0de5993a2ac5e86a89785d8ab0cd26d5927212f504811251dc334969aa4ec66d1d09d9065e93231ccf02ccbd32c246a088919e5a49c93226aa991b061354c550d47)))
(br 84
(k 8 20 0x4542487104aa8e5452d05388722a408fa0929e85393a1961534e42ba6294f4f4a885988f2364eaca2c246c32ca7aca20c4aa8e45432d5908d98a4ed1f2941b4690ea1662645391a14e53c0cb16eb088729d2314f24c46d4304c453ca54ec5852309e6592f14704ca7a988c72a24fc3a83c951295430ceac229c918bb2ccc513914f5851547423c4c51f19611504f8da144a711f2749187b264408895640d424a7a1026299a32e08932ca1a8e26422c4c8458990cb53d471364acc503c86f26a65837a362844d8ab2ec46c264c547cbd1431662762766285aa4618a9fa36166a387b123236276a199a12350ca33b448cae8a714f60cab93f2e257c9a9430a746c2565398354c135176bc9594fcca9872c6574a192b29ea8853a5e0ab314144a70952ec658398a746c2654351c57ca395347cd5)
(k 8 24 0x1325284c812a4c8cf564b8852b125049caa619ea296118eae8ae9152042569c8aba829e89c8204b718e528fa2a622a5b93a0a74e49784c96646d1d0b707f24a8a88a94628e1fca789526428ea1851d4324a598c733c1c45b8ab1a316e929762d22ec4d9512565951b0bb1350892864548f28e0a7956a99452dd250cf4ec0cea38a2a862dc990a30b717f45498a8a494bda722b2b185ba5607f4943e84955d2244ec9296a26a5d8639868da3e5e8312ae95927e2ed1b25676827648d3914e2544e5432642a64d847889145494991762acbd1391ec7693514311f2869d867a6a2249194623e23e9a84c8bd51c48ced46c2fe5e9412a633cb091b28e4d4a1a5e6683093123a2d450d231da11a11b20cbd11b4747693214a2c89c89901e4992f4a09514ad2f05293227676912628e505952b23e23c5287f1264f4564a71560f2578995740f21a44e99e5e8598791323985e85f31413229caf334d5)))
(k 8 20 0x27a1e4978a347448ca726659ca98a78a514614a9985284494623e9f8cd142ac92f0b8a3e91a6a24625e52a5623e2349797128e2ec6287104392f4ad510752849e8a79494754d1aa29a3542561e44088948ca88872765049f8959974b55904f59950ca393b2b68e8659462e2a48b68d50504614cc0f2509a52822748e92d5455918a2ced686586a88754421d6f18a1ad9114603ca76514284ab56495a3e51d3509195526c5c45655356c4d53315624665821d494ec5052b4bcb30ac9860af142275590a130c4d89133c4d4c502cd35524aa8a9a5656c196a4a3a9781c4a516626a9194618a524a792551c27424a53d3f4753d1231aa0a1184389462041463c8d550450c9109d5c45453d47c23626d1f0cf27a2465046793a9299a5e89984cc7524c13a8f9861e44d48728e3143152f0b54b45c42d51b29a4aca99474f41712753d2664d4a0a4a095a6a4749ea4a1e44ad2f33cc7)))))))))
(br 136
(br 141
(br 104
(br 143
(br 100
(k 7 15 0x998992962a4628468a68ba618aea5e49d391332ba2a5450a90b717c6d05189f214548f20a91e4a705f13f0a74c4948c528a4d8aea5e15d17d3d0a294b57c62a721d29396a15b1b41b4791532ba2e89593727e4f46192753429c9e8ad89b14e30d4d28c5144dc4dc5f4f4be95f4bd15)
(br 79
(k 8 16 0x13d1820f229c1e4af96a4d84109e2dc3041e49713613652862ad29085a84c54527e2be5ab664844b8c798218aad9333342d45145293f48412c304a74f42d42d47926c4cc12cc1334b8b161364f45589d36616a669d228c334528a915d0f24f45181b99a60829c1d8965b80eca70e22943e87b2d40ea3b83b98a4e83c8a316a3345b90223c2524e8851520af9526099a1294841a4cd2d42be6696e2be484668f216a334e917c27a334749672d43c8629524daee1351871456ed5b1464dccd14513c448518ba1e4b48a29d231d27)
(br 149
(k 8 19 0x5f423c5c8a924c4b89914205f1acb711516a1b826553085172499360be2e45598e09e628c093906d29627452c9b1ac5483053d13c304790274608795dd3d11526c371692f61fc73051d775743053d0a75a451d3f0c75f52109b4bc7506b0c72d20f25a8a95341d55549c6185a44a53f2ba25c29a420e23385a499a724291515215619c1c4c71e44552f0a68c74e48a84e98619c26cc51740b92944e8c757c4985c95609a294a70ab14e4085c92f5c4c112c03325ca10a12ac17cc70791f41262f92723c4d8710388f256cc309b3145b8ae89f8bbaaa9095b15d13a609722c85a8a92421c4e9056d7b08d29c8a8da04b304628991562fa61a662a657521046ab62e45b8a72d4cd)
(br 156
(k 7 15 0x234508a694a136548991561464f4b71da1524bcc517718a6684d8b728a398ca824cc127a2e214e6093213f29ccd5dc5583c8b931c57cb714d1774f4b498a19a2e2d9890abe5a4731d46182f8c309d152508618618be55876890a7a4bcc50c328c2ac6299a132314669360f230c57ca51464ccc70cd2dc13ad297127e3349e8992e4590adaba3349a99118a534aa97508919d27)
(k 8 18 0x5a8389360c5284535932fa338aea4e1562945f08a89751ccd06b2dc174c71820fe224c30cd14a19aa69720212d4548ab18a538548a513a1d2628a399a0d6aa8b71723044b0938e914b4f4b522a4bc514a306712c5489d182b88638a38cd22a554c516e3045c8b205ba8a1e45c82795227e2949d0a91724dc5298e121574890b745413a908b88c394e4dd3d09d49c97982a3866c6b1910611521525ca42bb8908359823984493649c4a428a938359824f44d9326dd4b0d08d6638224c1132274948a6ad21828a8ba27a6284d9152b697aaa0970e65389b0c52ac4e8608932e45351533475)))))
(br 118
(k 7 15 0xc195228c28c830538a50969589590631c9c83c92127c27ca30af93718167c90a562b24f4b3a7227cab3042962629595527a49cab1432569092f17d28ccb12f24229d1d09d14a2acaf1431210a74e54b1521525553d0c11562e8aa8da27a428555274bcc5)
(br 138
(br 101
(k 7 16 0xcd08f16a3c826cbd91e2a6378c583b936b3ade19a938b88be0a35ec4d8c9094b4a5a8a90bda7a5b83a8f20ea93824ca91322d4cd4fc16a5343a94a146548939562b65b85599ac783a8948ae97b4ac5a9562949c83c9322728e88309b3245b8aa9532b693894899306d9a5e1333343c8ab36619a4d8a50cd5d4334a30cd49c9f)
(br 149
(k 8 19 0x65c27e3589a0c3abea691d2725549f8472fe3883593923c0af1acad92965d491674dc2d408516ebc89b1ac0d6a69392ba5083ca62af8ad829a35ba64c55f31eb393706496a9f97f0cb89357c9b9bf2a65fcc78a90fa478be1290a5126af85a9920e2cf8751ac5494e01e9822ac9f19230c27e4c83a8ae95b2a65b8c75c44fd4d15659c6b16b2a64dc1e4b6a9a16ab883ca8e578655670b6a724fd37139664644a9af251c29cc91740f25f5955fd3d09328e59c2dc288579260b70a216e4989618e6498f52c6b02ea7ad889b84c8c51ac6714b0892dc4f85f13623c619671f45482669e90a2ac3e8f2ba816e3f9860c94f426464aaa4a59f04daba152558aa97b67c319292d42945b8ab0478ba4f4b88ab24c106578d630cc74bc0c113ebb88f1329989b18618a3682c98131a5781686d2dc14923cbf92656c388a72d4cd)
(k 8 16 0x31a5345197d28a574999924bc1929ea7216a2e29ea6214551ccd0b519a57c3c93e19f17c1d44bc5199257864a6208932441aaa19217d1d09e8be4f81e53f30c16a9e82ac8e96a1dc4c8d629a2644bc17c6b05d26417433554c513d30c19c418af0a1324a30c918a4f5490b51923c8a48af0512d45199a15f27e9c89fa3a59c1742d53d2526482d4cd27d3126d5b0b389cb121563c83a9920f2664994f459d4d2be0af31d2f03256717460d552be534a28558a913d2d4618f2bd985064acea48638835c42844e8b70ee59c4483f89d0af26c9912612659c4189d13e4786494d29c19220449ae259c578a709611e3b86713e318ab28c2924087903ca724e8b894213e59c6289d05a2aca484d8ea548508831395c41485109f352604988512e2d297d2640792d49f28a4cd3f33537)))
(br 98
(br 149
(k 7 13 0x29453813c8316918647894a7e2ac4ca421064f429a9e8ba6086396d1822d490a5e2d24e4479360ab12e468af04c8a24842a46d2842843989f14ebe81cc8f2fa2b6539822625a99a16a74824e60a7e1362be5384d91e90839927136668a495b63c296399562421d4558498da334af0ad95e97823c7118213412ca72d46b)
(k 8 17 0x2525349c89193927e294a68c14f45149792119a2d49c83aa7a14a4fa8e1d233494a620fe6484f4668be30a3f8c32de2729782f89f1062653f0c162c294428c92bc0fe5a8cd05aa7a27aaa89e99a4281d8ce2642d44e4b48ba4f8548cd3a49b13d01b85a9366693e0be278418fe136358eead827e9e89eafe419970cd1c417f4fccd15649caf86b0fe3b8418a98c14f48f2ce13426447a9609f28e66a9215f11d27227c8f5b4b393f292155525470831452bd7f1450fe1ac2693690a8607330430455b1a48cd694505dc5aa7260860949484304ab139156a2a7a24208f5cc41857a86514a69494e464a661824c491a5e053a724fc9a8baad8a693d25e266608a294d15606e60a8e2662d4a389c8ee19c4193556ccd0a919a2d43f93f3a537))
(br 148
(br 83
(k 7 14 0x2b65a49c8af06b08d4845196e2ce668b50cd15b2dc5484109e2742d5211d22ac4493e0c222438836873106548753244c4a49550891526499614d0388c235a961042789e9391cc4b80be3596a27c12d692142e4484c316a4e89795205ba7e2bc4c8d62844784185d31a2642ac9f4c4144753352b)
(k 8 17 0x5781721b8be2a4619365cc57c4d8b565c9086693f0ab19a2bc4fcb51ac2d21792151c2b29fa5e0854fc9b1694c52b1230f616a2f88e27e136ad87f13e2d47709599a4f4518b7a464c49791e1691b4be85d27205ba561844aca94848d29a56c2562aa5355b4e43690a2ea0e95d41b4af2be2ea978a94ac235692860d69087715b28cb52245a412e958a918626d3928a14912e46a422860c94e4b4a562569096d0ea2b64ac8504f2a48912b0be286ad8a133456c4789f1dd67025c919722dccd05b99a3a87f1310933249596a65820c578579364b88f09732c225a10af2b6c98a28da2d432c2bd4b1462d4adad209ea72514b909e91a11a4f5914acbe8a32d22844f89589f2d432ca909b30d3f15b0c315e4192f13e23c7b0750594e46189f48c9d))
(br 153
(k 8 20 0xaf1562d2478770af17c11e9b83582bc5d57d2b08f27d7709930c2be4785c83391d4dc6489bb161674f4908cd0cd17d2b12b19acf96f15b4fcaf0ab12c3b89b847a5626e3b89f847a565c81bab61210cd2f29c94d28a5849895b23a3a55f12b4fc5f5dc242478cd2b617c9f9864bc9307f13e28c25649937093294478c913e28c638498c92b654aee28613a3f84cb1e4bcc307529a2722b64e99a27a448a325e5790615b06ebb8258cf8be5bd3704b62c4bc9f9860b959c2d4c923a578609390c369c2bd4d0bb8af26266abe15e908ab4ac484ae857c3719f0ea2f8994ac1753919226ac58ab5cca70cd09899a2b2b38be0be9e83f94623ac586691d67c24c5286e05f192bbb0619229c990cd2accb)
(br 83
(k 8 19 0x5242bcb388d0d657465a4219656d2f04e854a7e909452b623a9b856c830af1d45a8c94bd5516d13a7484786b16a56c508a493e668af8a58f217f1d4afa4213a52448457d59474b885a95d152a6a7e24210660a5e06b16d5346d26a27c9099a9584f8c12462bc4e46495529a9f8e90b7aba142b89490d636628a3aa7e3a55b04f8d195b0965353f284988e90d63b89f85f1472bd530c133e28c5a9454bc1322243f995634654575772a69089f8af31265cbf9372d41d466aae06b2d52f098ab65589fa9a958a687513132418b694ada7e35839ade19a4849f11e658514144c10fe6242259f2da23c9785149314a578ea2fe67c608cf9564f89c9a55641d4ca8ad9565c4a6a560eacb826cab94d62c6093915e12c334609391d45199f186b784685aa7211a369453121d41cc5484ca721d4793243045c8c92923353559d3d)
(k 8 17 0x4d8af05aa5e0b526c26cc31fc26c6685aafa5789f56c3b857852ae24784b8890a14e4a28b51572ceada860fe1dc19ab893528a2948311e9b81d495aee16ad08605a12720a91d57715526455a6e60817ccf92f3044d8bf89f05f60cb78995dccb032c9b8638cb2fa1e457926ca8ea272a1867ccb2b64dc638a315ec18b51860528ea272578d63346189f26e3a451ae20e630c5785c8ee4c82a4528791d22847506f2345a8c326d3f0af13715e5c95b0a90be3b86596a30c5c4ad9370af334658c326d23))))))))
(br 99
(br 118
(k 7 16 0x2522b44d8ab09b156294b50a5156499220318ab2d44992228cac93a18a029aaac181649323c1c42f0a515c0f69f90618a60c3d912438439362b42b51f12728c21ce32a4224aa8558a94ac2443a8792942acac95a1c641821ca94e4c1)
(br 97
(k 7 14 0x5781369f8ad28ec19710438ba2041448f3045a8ab274142274648ad1432d4518e94fccf84991e4bd290a108f0a14dc87146146568449d28a8448a68a51125c85c95a126909150b914d1e47f14d15a224c10c11290f22f8a314a26c4796922a4e8509560ba2522ac792d51f)
(br 90
(k 8 18 0x4384794927424247824c9d27e9e8ad1361362aa9e85ac9b59c2e92f0288671acad455371431491224cc3389f09b59c8709f4f4304b3a5e1822e45d1d22ca4f5530910c1475213143249c9494a41c4568568508e229274a2a292284a193a13a07745487156bf83f89d4dc0a10ba2749b4dc930534894a4499720ae89357cb91d22b421cae8a51522ac2bc932244f474a2a99810e6088d1d2a483f86925e30455a6e11e26c1acc12e4234438b91dcc54ac0d65c8ab0558e2bf83c85c9362acbf855a7a13a9089f17c1c43145f0dc2e45697f49c26c59d7124e4bc90a6e8f89981a53915a1e4c10514a410e9f86f11e2b44094d14a14a499720c11332e45693aae84fc9798a9382ac6945414a4e83c95a21c339122a4cb)
(k 8 19 0x718e388eabe1fc9583b83b8de9f88aa6e18a4f90e02e4418ee959730b3887304cb38e9f83babe38c27c71a6e14357c388a1ace32c9593723d7725e0ee21db323e19257c10662a863a47193708f27e5c95e04393a5c8cb11d38c4849e94927e59cc515a3a48f8be1521064e89323e38c9794912113925607a90a6e1524dd3d25e152c88548438275372a55906b59c21ca525e6084ac87524c508723a23a10e4848a8c1314a398b29412ca932c38c9e92f23e15e3894932415eb395925e5686448326e524c59673a461))))
(br 84
(br 116
(k 7 15 0x1335242ce9894713e47406d2bd5b28a575352464dca706f1dc4544c4a726c4549b9470bb4cc5aa7e14e9089988a99a11e5a889155274ae8b90c515e61a560bb14625c6289b30c4c4a726e49c4fc990909862e52b13f2d42e42b46298626a5388f4cd1f)
(br 102
(br 113
(k 1 0 0x0)
(br 98
(k 8 16 0x24c9495f0ea27c30e4cc9311e2b46189129c5ac998c34645584fc651f412453499a32484990911372b64f91f0a74fcb50911025248c94513f29c1a5350c11d41d45aa6614229c61a4229213e32c8f89b2d4994e45acad87510632c5aca702b13209f2d64c96a9f824c4394e27e4f8a391e296a191f61c286ad8cb23ea982889904fa7e5aa4215a47c9c9862be69c3e855a329aafe0ca29c10e2ac40a6650853a3211929c7508130c4cc1264187704b0ea328e21063392915a26a8c899996288608811f416b1864cd75464991650da32a8a94d09f47c1844086d23c1c57d2d52b)
(br 83
(br 149
(k 7 14 0x27e61c3e8608caaceab85a8c128453456d712be08694899186575311471754c4910b50e626ce18c333e8f821c4307115a3043045d48f0e24395b02d13e2b43a8be11a12d1f5dc47d35043aee4d58b1292b62b44393511f304cf986029232bb94727257a660e247c3e89f16e23c3489918223521)
(k 8 17 0x9cad6514ca897864a6e1469ca7a0b52baad856abe28a9b9574c4488b8a5251c28eb3a3208e4c4cb0c3a8e244cd83aafe15acf939145083192c399f30c534b509c94667da347c07d262232bbb52352379921868f861b3632d3304da6e1924544d9294c4a38235311366588f13d25e0de6085aa4628e324219614cc1f41f4c917c2449714d4a45c44699b2fe5749ca62246252988af12e3048f057c8f3464cc4d99238e9c8af28e27d1559d490910149922a2509191b4605312722fe2baa3894ae22669cab62663525c5650ad5fca382b5a93365c4a388304713f4cc18982c8855d471cc65860a722b88f8ad9673245ac9b0e6192618cb25d3513912e07551d3f09720cb883a98227d21))
(k 8 15 0x6591f0651f44d812b2b49f28e9984d9561364dc30ad62342729f92b08347c20c8f85694240869139234c30cb2d630c469324e8b508a8b90f63b8a48b923c9b88a99626c14d47c4384ad1f50d8726e26c579860cb22a5a91f1bc23c8f9210e220c1bc9b26405a9364c8959421bc0be5094913261a2ab585085a82646f26c264c347ca48b9196ae8958959821ec4881845f12b30c5795a0ad4ad3704189947d390309424784ac3b11f284479922725c82ce4fd7717ccb4cc93))))
(br 81
(k 7 19 0x99897a4e65a2a30c4d84d89313332d2903b9723046488f0ea1729389b47c16a2344c8b71b40962144087d15a2643a8b74fd150b72e422a1b4389922444187513f2e48706d1230a11b4c930c2e4479120a115a6489b25c12c47c7515a15a619825385389f29a264479c615625e439270a70ea0ce5a9194e44d850a3a2b4ed)
(br 60
(k 8 22 0x28429c6d1c6294298304a709619c418538a62aebf81d4a70dea385397607529d1d2e42e4539960ea30811f1449d2ce4aca691d0ca4843697223e5283d91a4c450986176294718fa23a1f499047c511361a52245d91a204b90fa264ad0930ea26c12e4cc4f53f5142684782683a0fa2f85516c5255109f19427a59c8f9152a24a45f09a19427a545490746d11f1d425c4781b54b2bc4d95a538a895d38cc904d84997d23c3e8a10be11e97849a3e3393f13d27c2b64d99222a8e8ad0ab84bd2b2a24796f07d11a9f99213d4fc3e90a11e27c14485474094aaecf91a27c0ec9b2b4a709ea5247c5385393e9083d91508509a1f4658ad17c26d3d04da62198939572de0d256c8f9454fd511425d96a05ec6d2ae9582ad211d45d8afa8a0894853915a6084f8b64746249c89c93e112568a10a14745d96a2bced)
(br 67
(br 118
(k 7 19 0x5313d18208f2d446875554a70b21f429c8328613e474418912843d88e89115f284ab11d13249852d5525c52ce303896a16a9584ad2128a4dca12c21422d51d0b5144c881489f23a59d690b514514211e5a8e35dc694a28b228a545611592ee60cba8a15a44ad4b0830f659c1f8530ce2044c88f245553144e44984e46715c5592f2ce49c9b08523a1ecaf)
(br 98
(k 8 20 0x12200e2d8b39530a2ace9f92b09a93f0eab38958c1151555575ac2aaa8b2a2e64fc9c95909d56cb5ad21328e848c8ea9a23a06d59d4d132b59225384184645acc9514959150ea2d6b494e3e8ce853ace14e958aa8991429e9292a250c71a4213e18cb395b17d29a9589589ea7e3b89f93d0711f44794e01e8d2a592f2728e89ea4214b27a4bd3f2a64841f4a6a5629a4848f19f13d4fc4c88f59d6b15b13f25e5381f43694eb389092b50d872d428a15b17c9b2421c41c4a71324bd3f0c6192b38324418a705f1c49c91d1329f856d3f5ec4fc42ade27eb393524219d37053a5e958264830974ac4f07108529caf30c2d29b88f2ea54ca489e8608b52d28ea424bc2628e94e27ab385597626e6485dc9e93523c27ca712e11513d5448f67c2145dc8f2bc16abba4207113529c9f59c14e6088529a2e53f1190a12745c8ab11e3ba5612b2744c94d38d33)
(k 8 25 0x4fd312ec0a2b389a03529c408ee14a09217c4f48e82494a5da620da238e232a27e42a860a72147d07d18409a2f9260690e61a8a619c27e5d91d13e59c990f60fa6082053d2fa4185547d1d409a976aa82a0ea8c93a0ea2343e89b0f64484f85344686d1125383d0ce454224932d45594315e47814c9713e2d4274454b50c11f4a715613a6192915e234a109c93d30e29c4896a1761ec8d0b547430429cbb5742149d09183baaa142b388f29d6b06f10a4bc49828483274539862562844744889fa565384e8b550c20c2d48f2242d4bb4ccb9023ca73045d89f15e12f3053338c25e4f44fc8e93d2ecae81243389a474a526c3688d0fa1d44793303505f1f43989191e15411e0e256cb52a2218911b43a84548312b16c8d08f14c2463e93214b15c249450ea6094e15d266b394b38cc9)))
(k 7 17 0x15d23e1922ce9f8e351429cb90a767c0c923a5794e47c258e30a715b20cc34cc49c5399f1866084e8448a592647c4f982234528398de1841dc538a530c1d47d11f2642ee0eaaa9471b45589d07b14a0c69f86730c29c4d0b39864c89e8fa26630c538cb26e8e98a07d1326088f986ae829446a662743086f2ba2dc4c87d07130caf4843141bc478a70a72ec7311d5dc474af15a49ced))))))
(br 79
(br 116
(k 6 15 0x22a4fc9392128a274b526e0c54fc9a93747c4546289f96a5684acb52bc06d5fcaf8be3144c96d0b556c5589d26e2243b97614a314a7)
(br 102
(br 111
(k 1 0 0x0)
(br 153
(k 8 21 0x5d89594e32c7193705d87513a24c264c14ac2b643815643b1a5249f82f90a08e9aa565385d99638d9f0a71c625895b3626a38d3928e1c66488c92b2ae2565095a14e0a712c8fa561424c43d8e32ec4dc5aa8e0c10ec4095ac5824c4089d2b45d93524238c4fc418f60a129c8719228c29a5695d0ca06e9a92103b28447828cad20c464a708104e8814ac508ad0dc47caf8a74e464ab66084796a13a1ec418e311e32c26a4795a2046444ac438d21e4274bb09d464c117c4fc6145d88119208f29cb54ac2ec375d42043d88314632c204ad18f3040ccbb0539824e85399238c4b5dc38caf)
(k 8 20 0x1c61765082144d8e32ceab92323e4f49b9492de4e4464508488da9f813abb85f3042344399215626c29acf8ca48c1953f1c648ab612b0513149b92316e488c905d91f244464c50f29f842942ba818aad9222d6508b715a324608cfb6213526247c50ab619656d3f0c51cc4fcc961d450a1484a70c133e25c1764882463e922538628769f8ae84e9220985084a14e2d8488568b621c57af6176262304a711eab85381a88f2dc4d8af0ab94e5582ea3994e50cad93709a32cbb102368a309b18a908e32642529f8850da5243c84a43d9224d88f0792b44084fca72842b453836942205150851921ec5581d9425d8348959026284e53f2529088f86283dab62ac9b07b2b44ac8f264b5)))
(br 144
(k 8 17 0x8f89491f26c7684991e27448c6142892253821c289425285085097624c3b4b51122746f82ce52b2a13523e5295509d4e4a4abe13a448274a55c4a70ed10628c5a93208714eae8278be4e48f30429c5283997726e5a8a31be5b83b4478ac94e6084399626cab15e0c12461c85d8611793045d4a72645dc57ca70bba723085585596917cbb043ada38c659491324b8bb85d90ec587195e9985d8a71f426448c674285295dd392d42522e95701556d10543094882a28af0a721c9e9da37cc5)
(br 158
(k 8 18 0x16a2843249494e2242784c84c94e2bc5294d112132a48a131465826c7319232c4483b2ec2fa4c8df0ea224538a110232c4e8f22dc51a7e1710f2438294a71965c4085654a7196438a14fc5c4998be2eea98ac85f2865584384c8c91b54d0a7524c114d2e22d4389290c13b44d83698a22a11e14e438932d4609922e218a4c9022b21e4498991924483c82c98a37c5b8bb2ba0b2608c90bb1b4a108a85a942544c515d324574a5112192368a69822e84c8c106f98232c5d90e17c1d47915e2dc5283e99227a56021cc929ca48df11f20c4e8ae9126088f136182629290df28535)
(br 100
(k 5 11 0x12911a1f4628e30e64394905186094e4385f1260ec8f8830e69f8538af0a330535)
(k 8 25 0xea659351c62943b42727691e1424492913a18212b30a608a25bc4ad292922569a8b79da5387d0a726c1cc2561cc2c88a2ad851292724ac4e90227e14e958da1822042c8608da288b7a9208c93956c5088f29ca1a6a1f4c516f13526637c4c98250c1be62879294768ab0fa6586295e2667190e04b4cc7695a2dd6708f0a70c629a769421441752915610a3043e8ab0da5d8768b2524468609020fe5788905d9363b4418a72647184099627429c1da2055b142164c10fa20c4cc8929215b304389512521f4448949429f82de7696a1ec9491e0b52847694a1da4d82c99611e50c4ccad8a10fe25c44a5632c4d9292ac264bb1c62bc142228468711643e89d09d2241cc2c8851761944e93205a93a4cd3f2725b43e860a3a2a2508e3204224768731be2146d11513f3054931487010e3155b3045094e38c658628e32ec38caf0a10a710e6094a2dc4f0a11da1563b4528810a26095a15127e4ccc128d59))))))
(br 100
(k 4 7 0x14e08729d6714608728c97a6614e3194b)
(br 102
(k 6 18 0x2745c85a89b0c32853f09793237c578c31562445a98a0ca6086284d99615e4ea463225f4751c640a422b45d8a7)
(br 116
(k 1 1 0x93)
(br 118
(br 96
(k 8 19 0x15a3c8a215aa685d84e885112398cf92207f4ac4b15a0be9c8a32ac2ec538510b23482ee3caf223c5593913927a515b30732247503c8ea0e6a68de0acb3e5588304b25c518f60b21e58b079073272559020834f42c83a88a93914b245b301fd9f52c9c86f2ec0f2c095d4f452d8b1063989f89c92b1cc2ed371774f4a1839b169084087728c990979321e45d8244770992d24b94552c47a4e1592ce52d5527a1d420c5549128c5a8ab048aaa1d49e94e0591f41f4ab18a2144c89b93a1565a9274e41443f83f94e12e2ac4e4a74844882844b2d44fc4dc9fab2c29434ac87)
(k 7 16 0x132204978a31422620ad2622f8b480e5714e5230ad0924c9221368a8488ad22421c10224d152463c84912122418c909325083384c84c8d25083d096132448da5a806d2643c88910e5096a2742d4910911142c84f294090902488ad1125a8bb14255852cbb156204438a50aa1842851d2aa2b44c85a4854e454494899129514485390959392429488915a2944c882488229212722424c86d2d4c5))
(br 86
(k 1 0 0x0)
(br 144
(k 8 21 0x97146256554a71372dcc10892bc24424c3e89d29c9e88909d0df2925384ac3c94e2be59c65a9214e4488f51c4cca5a6e50c4fc1472569f8ea4744194e23d3d3045f44ca5214e096294448674aca1012c1e491156bc9822ee54c830b52243048f08330c083304a72dd1f13609d1392341b4a129c6f8538990ce61889053922284a50afa3a264b5156156264328a511d2d46f98262808ca731e2bce32040e6234990369862ac4fcb51821424cc750752942aa3a9c637c810750930da2d4ac86081ac94aaa28447b0a084498794ac1b44e47520c24c469224094e041891296368732720912353306d154811320da6091d08ea464fcb51be6289593a5c8538b90de4cc5194716e0aa97d29c328e30b93141f462a3a0fa1e98214e468610f214e27e6593a2844fc30491048982398610f622447c3d04e8a7245230ce5a8df2047705ca665746089d2c250cbb)
(k 7 14 0x12f266232244378a3a8a5555d09d29c57c978a7286122aaaa214e5743596b0de1e421c4e49b92b29c5747959c0fe4388f09610e2f8994cc0da18ca713959c3793324e9784bcb911e5ad4b3043041152bc4e89912e4382bc9d59d330995acc50294564830ea244a714d24ca58a30b392f12f4e55524e16732d4357429cb7039a5e21c21d67264c10872bc7d)))))))))))
(br 147
(br 109
(k 1 0 0x0)
(br 102
(br 113
(k 1 0 0x0)
(br 114
(k 1 0 0x0)
(br 104
(k 8 20 0x6093e4bc478479721969189595e051c7532d492622a69b8274548ea958292bc93a4c45093e2d51505493a30825c5789ba464549d16e2d498a520ada722e44689f2742754b09d4ac17c9b0c22d51f13f09491a98851c672562624f96a2b691847ca94544ac9714616a4e411e5a8974acab13115648c4091516a6583a89f1469983b823d1f25e5b93227217c9595b2841d49d09916a2d69b8a392b56c2653309b50caf04daa647c95894a7e5c82e495895a424e51f14620c2de4792f23e9984793e609260832bc438990a127c56c0fd3713913e25c3891e266238530a9a3e2f86b0468c112e47a56558369362561a4749392d42bc0a23b95615650855a521364e89584523c27c3a883194144b52a4c5)
(br 84
(k 8 18 0x1f56b23e23e2564dc8f95a23c4ac9f9323a45c891899a86266c58e932c4d8b09392a25148c95b27e4d56b2745a89591f0814fc4fc9891f08f956958b9137524b50b51bc1d23b8cb22c47c9d15b19647ca98caa7e9487486592f524ad94302d8a123c7489895332c5ca562b64ad354cc9319f065937286a28409221b53f0be2bc4784ca4213f50c6f06591e11e5589f15f4dc2ca47a565ac07b1dc9313e9f84989925627c479491561943e93926c4551f1231954dca191f484b515b2629a8a1829a4f87508f2646359f32ccd94b19f56c37865a5e2bd4908f47c1568f87b4d420c264488831163b89304e93e2785590e25c5c8348931562648f0752bd2b4ccc5)
(br 79
(k 8 20 0x9b12950c4946516a2529a86786594d26448ca9a824945d929067a4a328b52669b8a98a32b64d4a193347c102a28b50ca4d43b07710650c7482849920426c650648ca5aae227e15a26d1f1761955d0cf1825ac3d8cb23c31428e6593a204ad8a0a6a2829b88f5241f447d332ac0c123ccf0ea2744dc4589a95662862936116316608b71060fa4d99b47c274bb0971152dc264bb0bb304cb484266a489981dc8a956268a15f49284d8be1d2136284134c523e4545a97f2ac9291e1324181824e9221764c8e932c304508b716a3283044546d2ae264ad0ca2d45b8af0cf9210ca32cc11322bc488ea0a6a2a4c9562ec19b22c308ad2666096515e4eaa60a133c1b4990cf54433d5b0990992044898a2ec26462a2a11e6482886791e2ec4e899899aa61d86706124c24c4ea4a608e94dd2b)
(k 7 14 0x8a8314ab4cc9888a92e4782d44b89d63c4f2b624c5d85d8be1692b45d85082f92255860a660ad2ac4796a25d1f0a12722d414247a6e3a44d99e0fa28462895819ccf16528e4e51f5042854319616e15e508a212625667aba4c88f857a562565585046797219ebe98248c48ccb4cc09695867a3e0ee488cb2d42846584b8cb31432cbb0c109d2ec558be1bc2ac142c286b1269b99e2564d8b9a5e16a15623c691993149c9291d22dd1f22d21))))))
(br 116
(k 8 17 0x2664584598a33c23c628cf52c2426784da8e28a9487b26652d4322a0a94542a4c527e27c6788a8b51722a42d4c50ee15e24c17c478b933d330af84899e2744991e65c9f97f15f1dd4731c22acb89319e2e57d04998a24267a6e958908772ec18a4585d89f27e5a8ad1721373445a8b92a411627cb509f1a2bf8c92da20c9a8c515a2e45493610616ea98a9b221525ca568f8274c702344996a514a90ee0c523c9924a22d152be2de4f85489f2ec27c628be1322f2344b54a431e2de4644094a2e45144eabe478bb4cccb)
(br 144
(br 114
(k 1 0 0x0)
(br 118
(k 8 18 0xa1a6e5094b13a13728abb91f136132a596a38c38c9294928a519291690cf10e4ac4f89902c95150c51d6323c52ce3304c689b2ac1425589ba562745a8a91365283045a5372849c9452924ac948a91c65d8a595e0a54ac468930f62ac518a929638cc70b514b51cb192b32e28c4f8cb947294498bb252658a59491c61372ec948cb16d2ac5454509952d432ea29652491aca2968f82a450aca2ca52ca891d504595391391325242a88d14a2a56d4acc50c19472aca292927e52c4589b0c118a282454ab4ac50c6092b32c305230c52bcd1)
(br 104
(k 8 18 0x11a16627e156a189796632c8d16a9487d12326603d4a45589f28a4bc9f97f50c9280fd334dc9d12516950d5d04e8c3ad25dcd7abe63c1564e95e1692ac8f4ac2dc548b90f2304574608ea24a5a8498b317f172ae8da1f423c55860afe2ca958bf9255745193a8f8af86093a32c59860a5648cb0a3a2aa51c8e89982f2afa96ae8c795f5242be2dc6391e4986e55351c9fa562c2292959455fc15f5b52b15f27ea497f1961524aca493a055a56aea4a598292c5a3a1429598d13e5553715d2568fa2a1372ac4dd53246292a59470d62964dd5512913e20c2ad4750c4dc9b057d6d4cccb8c72fe29257d15047a669b8418ab953525474ac2fe3893747cc5)
(br 98
(k 8 16 0x17230425c8b196a09151522860de47ca4ac606d2acafa564e53313209914115645926106bc84992b4cc2ec6109912b21caa9522aaa18678719322341bc95a662844bc659160de15519446932cd895939286b58a084f932234c88a12d628813c8b2d2284a95b49d1411964dc9a9432c20cac88d4aaa3e8116488718c22ac549321b42ac50c958b289e2f22348b19e38c8f9321164393a0611322be4391a13221c9d045b0e3584c9560d609e38c8d10e298b488d1f497a66c68488890772ec2649f1725a84fd4b04c98b554cb043afe9182e4b093f5442829998e136679390cb1611d455a8e2a25059950c2441665c89f9824542e4cf62c2e49d0b91413044cca931d2b0aa9395ac585330b927252455a822d6b886399e9b8a192b38d1d)
(br 96
(k 8 15 0x4ac2851f1512f22e4a51151f41028f9152cc50c3681d4830831b4a10b923c5f5151331064944ccb912e8f83688f1344547d17f13e13e5d92f2860ba0ea3e83e91231d1f16a59aba2722ba8a89f13f2eccb0a5a8651c2ad251414acbe8bb38c2e42ba5ca5647c49441937292156449160d622c8f0679c6172419320e350c958a189f0be57c9297623e5588b2cc2ac998e31762a68f85fcb323ece84c9124dc24a4dc692847d08b15250c5747d0bb22a204aaafa25651c0faaaa2a31c9aaf222a256998c759422c2ec7d4942ed5132c32c9588f0ce97d244a117227cb527425624cb905052b2e45a89913e679490b92ec544b295f09d2eccb1410ea594504cf1769b8a4831ccb5551504e84ea66be85d97231cb312b38d1d)
(k 8 18 0x27e3a867867823ccf1b42ecbb91a998679c62984ac751c62a51d05d8a65289d1772462ec2cd1f1c60f64ac9987191f1023899e4a46f02bd6d14228c468ea4742ccbb0e208f99e2dc478bb2cc33c810ee1664692210249825233c5749117623e46966082aaa864e8c2824a38ca391a4ea8619cae8810c41c62fa8f94731aa18598719472748d362284cd89323a248a992b1022a83694a4c81b55d093274234be9850ce13abf84e89584893a928891452525d9322925496605b9222ec9d0da26e2f28a8cf132ce84e85a45d14a34899494a109599e2cc4d937055a568f9390494b31022e9224a42345993a04e9669f8ae99e5d97222a27e9485485f2ec48d2f32c2a44484489312528465aba1764684f91f08122452838a2a4e8fa13e4cc2a46589945412657d1514b26c5c9230a94fc27cbb4dc274b30d8a7ea184ac5586d50c23d370a196627c45937524cf474b5))))))
(br 151
(br 113
(k 7 25 0x598a31ad4b11220c454518891263d80f62cc418de5c93a31c478a596e172dd860b5615b2e59b15b2bc20c8b0c128411d2e54b116528508b9112644ab27228e4e44e4ab314574a09362ba5489291d07d1451525248ea965042cc8e87d1524586d57452c3da66648ed)
(br 161
(k 7 18 0x15100a648aa22c202f56ccf28e4a4b52cc29659b1e33260a922a2a98628679663053f09f9664a4252325d5386a893360416b2962ac659225c4a993f5446bc998a599e5a97f0893b454428e58ccd94b35eaea6614a768b599e2acc131c4fc3c8b6a665744e8990c530424ced2a411d4cca38c916a2dd5d252314d11511324a4ae8b595d33c684c2a66252768aa9a2a28e5)
(br 101
(k 7 13 0x1664881f5735143b4a30ed18a2525a8ab094ab6598e521c63451ac6147252494d12923949a91e26a22a59854a8e4a420c17ab639476aa61952f2948ada2a5b8948c51da2e6252d798f2be5bc8f2c622abf98e15f2c62f8a498514956c515351ca455730a48e533aad8d165d33)
(k 8 20 0x9d2520c52a49b05298a3584d94548c1724dafe097252a585c8c526c5b86b5cc5582d46293655c5597f28a689351ca0ad52ccd98e136418172a393117f4954b35e33c16a378ab11519e1792906796a2e49489d11cabab60b9156274a889aad657492ab61568a97f28a4a4151524729532626294509d4a456c3ea2aa581ed4933c5f14511516a5e4c52a24a4688aaa965fc6785cc5683455b5548e898abaa59412fe51c91a92395970cf36216a33c132628cf22a4e8bf8cf2ac5c92956c56d6b6ecb315314722a262a982da2e553126b58e55548c8bca926ecb19ab5cc48d9b23c614192a49292322d69c91d1ca58d5b14b23d33))))
(br 165
(br 60
(br 114
(k 1 0 0x0)
(br 118
(k 6 11 0xc885196a1322ac3e8cf26c264cb04095a5782a4ad196638488a91425281f48b08b284294cb12e0a15744b949152448639461224c887304156638871462bcd1)
(br 104
(k 6 11 0x18eafa5613a5781d4c10b51824984c93a8f85c9491332d51d04d926648a286d19624c23e959820da574c923a1323e85993a19247424c648a11025848eaba1362589d2d515)
(br 100
(k 6 14 0xea16a678929262ec3e8568c719e458252af9526585a894a8a5c8679c623e2865d8cf14519c5740ca67a861763685691254c1b4672d4514e30e330454c71a2a2520da5d9521c633c5d8cb1f4b3)
(k 8 21 0xbb07528a9286f0a497223c29228a51ca92ec525532cc6396a08f1725a8991962ba429150558671311768f84d8965a8468fa1d4719529585d41492cc91574b522a28c15211212b61ca9234b52da29aae8548fac68678ab15263ac602d4932a4b9023ccf2d4b322a26471a3a16619612231c5755b28aa189f9261662596a1843e8a927424a2e49a9662a46394213f23e5a85493f26e33c57a564d45086798e38c18b544a997616a448750611324e8e30a94543e9665284e8a9004d05f56c7b2448f86d2cc6c53706b4fc31c8933c514b911a2ba524990772ec0ae5d9525a854a2a22cad09f976256126638378b52e51f08f98e47823d4313747c4599e0da284528770fa454a89c617611e2ace30bb47c47c892ccc1)))))
(br 114
(k 1 0 0x0)
(br 53
(br 96
(k 8 20 0x56d1f55423e5585c96e958cb9962b45d8e308b0b73445b45c98e52462ccb28a16e57ce32b62d251423d373120c523c568ed52423a629720de3b4e36c4510a31161ec5b8871561463b4d111f57c8e82ad2b23e2a67191e2b41768f96633876856ced176344a298f554378b325638c9985c859922256cd9551768f86395a09d47d1d0c712538c8f50c32c719351a20ea5592b14525c438b71161a24ad1f0cb57c2748f88f956132a28e32cc7d08f89995b13a45447a5631447ca9a8e514aa93f3444ac28a6892547c9f86f122638ad24c2567184898a28a4587187d5242e48108b4fc38d3513747c22c890ab1722d48f15a12b494719372d61bc505430a53b4172508891562b4b531ccf)
(k 8 16 0xa295e99850a2a22c1225993216611f2cc9a8a98cf23e4d4910a38ea63a8a12627e4c99b274b908b0912cc5c8998999495444592531c47d5d10a5284e8c519623e8a84e88fa2a3145793f55422a4c8329728e82925b8992660ce5983398a275154acd11491722cc9287d13226a2e54522a22cad0638ea314958a89227684dca98ab4ac22c256458a250c2b4478ce4c8114891022f257499284948b914923a494a286791d09d1724a53f50c2b4670a899e28617d3f28e57d5d13f32c0f6a1a3e0b911f2ac31afa95953055889244349531f4b303b4892522e427e9490212b66ca1a92488368812842c24dc910b950d1d0ad0ec2442454924c244498966383380f45b98e5851d06728e44929344b5))
(br 81
(k 7 19 0x23e2244e8204ed1422ccad22a2a419e568991c64dc5c85599623c2e2a195531c31c9303e9c6338498cf27e1268fa3a0e333d3511f10e598aa8ed15a549820a895a548569665a89f84693a2e43093515f524d10af2860569269ba7e16608b4a48f2242242e5530933451f08933624cc711f14925256c9f9664d4cf15f38cc9)
(k 8 16 0x18e22c23c7193f3045ac6099e4a4294718ab07b2bd1505799256c2357f5142cc474cf15b156958891a25a80b93f0ee0fc3d88b2ec18a4a42e52b0c138cb30e318c1ec958508be6784d85ca566888b19c55431d2b3b423c22a8e92918a04f4fd5532c488bb0b915f0cb4cca891e2ec9f8af19e9585ac7722c23ce324c31408d514b327e4ac33c9f98e4886393a3b4274d1133256474648cf0cf18a574959662ba6884d9765a8bf8c71a238c678ad9da60a8627e182314b3014982718ed05913a3b4259a20be3441b8af18a1da248ea15ea28304e30b322c689921165d8fa2861725989718e1227692b064b0607e5d93615631c5989e24c998166959572c21ec4a53117cc5895afeaf8258408b926c998de1da4c4e30b91c65784cc5595d63c4ac6498f45426c99abe4a42ace323ca9)))))
(k 8 19 0x27e1a28aaa6ad8529290fa2e64e84eab6658c589989d54c9fa6e13a25254a4626631c9f89f09f9962ac3591d344930a1055aa6609da0b32d44d9371824fccf0ad95554c5c8b508b1564749c9a226d1f0af0c111e2cc8b1362ace308f95234454ced03b2a64984599e1a29989f96623a48c6b0f60d14dc5c9611664cd6b0c7ad61492cccf25218e1aced50c0c750ca48615433458b2c6286a99560ad23a22c9f9da45499b360c962c3249b38c2d405e2fa2b4a993a598ae9268f94922a05913a474b1a3e20caf91534427e9495e143304ed0a29da918458ab292678769c6adb065192b)))))))
(br 114
(k 1 0 0x0)
(br 111
(k 8 19 0x27e95862a9627e669371374e452d3309d1022248e8a70ce139106272ada7e19c2425daa60ab6c433a565c82e8a5899484c508516a234a10c51532e4a52cc33659a6a0538b34842652f19a629350c52a62ac5b95d2c656c9a92b2448b0a98bb252959973165fcac8a32ee2566584fcb917611a11a5ca56294174c547c4ad5708f14e2565c8b317632c0761443ea564dcc5159081172628cb1b44ac4dd551dc9ea420f612128e629570f2958cb27c32c4789f2b616a5391f3340c54849108f23e14e2952b18628ca116e13259916918db)
(br 138
(br 143
(br 97
(k 8 19 0x28c102a991d296164419da264264cd18a2ec4bc116be91e2dc11e27854b3e1fc99aa69588e8bb0810ae20c5492f2b447933056916959822b64ace912f16316e41895a6611ea5818a3054b16495a720f65d8459d21474949b96a908146574652a4c909b15a4ac5a860892ab25bc768449922e23249b0608c924a5092615a54a9613f2b42b5251064ad3331c1743695b0c90c92651d14b2ac18c558991924cd390991922ad2b0c907918c4484e51d2ac3d0324a314b1457112c4f4358a319aa69a213a26454854cb894e31c519922ec5b8a6864ae2274ac8a69524e4448992b4db)
(br 77
(br 165
(k 7 22 0x992cc2cca299236c16aae94113d164368648ba36c5598e1769088106719236c4b8c715a5481b4db2426285d8ad1924accd019c5587357c4486d0c9474b514e2a43a899019cab1e4308330d6598549b614d36c5592f2426286d9461323145390215616a9c8c51462a49d0b51662ac8e88e9920c94946b1462a4c70b5141264cd3441325a8a915631ced)
(k 8 23 0x5d27a6396327e16a2a297afa2fa908568f22fa6683c8c50a919c18e648ed0c95e464d2b1529797516f0c75e5670990d61e476ab20b525e204418ab14e5b4bf9322a462a421a248413e2049587e3457f1524bccd02d4d116631c4bd8318a5d4458558995649085699abd92b31616f1165e5db58c4bc6f23c324598a09da3445a85a932534a354c1462de978c917631466851a7ea9ab61a212f2d49913f5343a83449901f06ea9851ae21929f94d2cc324cf0732ec514978cf3142d45d8ad1526684c93f29a95a460a28ab27c5389faa648cad9472d4988ad0b54ac648c50b514e548b0b2a7482cd3f2624e49b92311a274648629522ac5689298e4acdb))
(br 57
(br 177
(k 7 16 0xbb0142a2937116909792dea58458aea42a98979213b4c115329616c1c45989926e5d8ab0bb29c2cd1d2d42cc61d212a66283120cec9a8e2425153952cbd91d13e11616a3ca460f219cab3443445a85ba7e13233429cb51da0ba688c554c5754d05b94e62cab4ac2d4e9)
(k 8 21 0x4fc3148e8ce1325547511d18a3049b976a58bd97d02d8ea6896f48c2dc2acc536c0689323a8bb52c29692b361662ec1665d86ebd82dcd136d5305a94d69c768aa92f05ab2a5e5592ba534a8afa09952ca696d1daa994727e958132272609892f26886395214e768b68ed0c112cb309914e6284743d88f19cb51532ed4b04fd3d25e3d86b05b9a223a5a8bb1521fd4b48c2465d86b1022a4cd11d0ea2ec11a0be5b8a752cb796719a60c67b4e1ecab028e609325c42d5552ea2da62a9627e8e88313e2a65d99b5cc2ac3149d0ab3344f41c453a966881fd4b18e326d395f54d2b059a8a1b4314a90fe2a65b8bb18e6d89f9d2d9819351d2127e20c6391628e3585b0f62ac3a452cd147401ad930eea98cf0de29c8b04c916a587b484bb08336c182638831322a4284b71761da23d530b729c2dcab4ad8b))
(br 47
(k 8 21 0xa0af63443d8688b516e13e5d8bdaa69f8409b65cc54c8f30e1395ed5b0bb1b6998a6899874a7ebea5613f5ec2cc334d152c5d8ab12f4844bc9b9214cc9582d49092b16e2aca11211522045594e14d2a42cc793444486898a27e748c95f42e268890aba56c5d8a6a7e3b54501a24088f4ac4593f28a5ed7f17f2ec558710c912b1a2c68aca425a429668840a422cd7904f5142dd3f29c156478bb25e99815668b469b89590616676aa6b18c70a5aaa0b625e558c72b42ac31460a9631d1d068a3a2a64fca595a33474ab60d11949b83598e6486385a8c723c4746395629a2965c4a6aba3b4baaa62fa99a5612e5d82b4c90c929c558469520ea6888936d9f)
(br 37
(k 8 19 0x2dc10658468b225b4d186b2562dd7b2e609d16e95aa666c1d2909760b7514db05684089a344b31562743b8628c92663889984e47527e182908b318a47464a96156156a9881266958344cd66c2f2909332eca709d08b0f654d7b20d630db17748c5d8a99560ee19253a969b8c709309d2dc468811120c131cad15236c3048b18a0b7284468c50ed16e548668e92b4770771525d8748c515a3b46886896e5582dc9d04f065334a909d36c29a9b95f13a13a1a29b8ea4ac570c5152408ab1d2538538a91262dc358c51331ec2dcdb20d8b)
(k 8 18 0x14b54cb317b3242cca9a460c952c91a7e13254d3305aa46ad9160b713254c48d7122ca695f3440f228cca851a4253467916c584f4d11521c4b683054b4842b5390ed4dc3455b2ac156be8b715a24259883041aba4cc768d154d2b05594e4cc958832ec0a922c22c8e9a24858b0712da272ad883054b22304b68609069989188b54d7b0a98aeaaa4cc9c93a95822d211521acbb0a315a2ec5b9b62b618a99859aa6166a581c4b516e2b24c9334ac0ea608aa0ee2cc7b0ac8a522c1eca90b766c22d4b1611f44fc9993d5f427ebe95114aad820d3d1665d8484c51763045505ba5e9593a2424fc76868a661662661dc41af657c7d1531534cc768d10a31a254c908e91946916d15d22c76a962ed4558c116324d124207b1dc102688ce0a128c835ec29c2a41dcd128c979211dab18324d152c29c6b1761766da6e1b8c7))))))
(br 175
(k 7 23 0x13652d2f0e925e4f4668c50bb9d216a57857a661cc4389b14a2a462835982638748c716362cab076a9649461cc71814cd53030af64fc998c727c94a5636c56cb31c62c61634bc484c12ea31c9fa569b8638ab26e2bca99a225631ca29612b64a49b89b16658d47)
(br 145
(br 155
(br 109
(k 5 11 0x6199216f34423d331866285f0c91324946195a14e9f8bb0a72dc2746ccc915a4ccaf)
(br 102
(k 8 18 0x4781325a963654a08fe2929f8cf163304999160812bca38cb18a22c284b514e2dc3a85097614223c539829089788f19e2bc9f867324b789084d94709b4ac568531024c85f065324484c116f182658e30672564793e196126478b58e322c5aca72de16e15a53a7e15a5783a8c90c92d2569610b2314314b526418a4d98611e5bc32d3f1c62bcada665483a84794e0fa15e4793f4ac23ca10b20b26282649b10227422c5396b23cad93e0ea27c9f8b732cd1)
(br 144
(k 7 16 0x23dcf0ce26c1ac2045498a4c84585088f314718a30a532c4bc9b50414632c9f19e998af12b1962bc5d94e2dc2ec608a915e23c5398614a7684e571051ad61daca9523040ce5848769c11eb089b05e13623c9f26411e4c92f0bb18c5793327ed198319e4a4b50bd96e2fe2c69789b18a1364f8af2645ac4990e15e538dca7e08b69d33057a8e1d5830ed4a4d1)
(k 8 16 0xee9f84395226c5789c82a99205218a142608a31543b4810c92bc4acb521c136438438e35ec5a4bda562dc28ccb27ca38ad59c4fc648a325613a28cc11daba84393f14e27e578c316e13e32c479822d451811e3c8a35245796f1862f61025a8c519210e61a7e5481b4c519218658c5553f2d42645a8fe4952b09b15b09f30465a665c4368548c49922e29c94928e5a94518b13e23c2989f99626c5788e94e5184785bc8f304a28f268a7a08b4ac33c9f8af4f4518ad1ac2d4548bd98232ca98c51530c15ec2d593163554a3a5623ab789286d2826489e8ad96a58429ca32a6272a08b7aaa2e232d453452f))))
(br 179
(br 113
(k 5 8 0x4e4959711410a94ccc90c11522969593212f3243048713232c578ea19256d83)
(br 148
(k 7 15 0x16d0a924219e9989f06d13a28cd114926ca71870a9344629661665e49f84e9a2659611da29214e6685395a14e388cb13a534be97b2d41daa498f2665a43f9392965bc1596cc54a9257ab61464ac4f87912b21c748568b30b3234c914b17b4fc6899a9285b8e91922b45a96d2b258d55)
(k 8 19 0x2da52cb199f28e2aa0d6a999f0a70d12cc9b056899ac25396d27a0ad266b0966a5856af613d2664f9396642bcdb204ad8272564b69974bcb499f296b894d2b651d2b04f4a39331332b5610e95542c25687550481256c58538a095b2aa4bc959210e952c8129a4cd7d09e94e54c6d97b24a56d6f19630e0fe15d58d8710e6589715e12e4d829c92ae269d2b1752bab583e8cb8a954c499bf19ea58cbb3e2a66d8a595324a36d3305497154caa92533e4bc99afa19e4bc4daf608b1b6494a715321c3989b06893621ccb2f6b791e15e1fc0a34f4a72aa52cb4ae229661ccb90e24ccf95b1a351c9984383a8aeb2a3449905696ab88e90ad33476ac217b4fc554d10a74f4344a91b6b785bccb15a36cadb062c22cc7499e15d4fcaa9530cb1211a22a46297b16a959554f4b482ccdb50458c9f89f9412d24944b95d6542cccf27c27e95a5e0cb58d335f49d)))
(k 8 21 0x3a8ad52c27d7502eca71665bca2afe0fe52cb79361acc988f0d11522920ba4d92523c6295518b2cc359963a455413d26ccb2aabfa4230e18d2d26695d5c45c54b0c3ae214eaea420768cd2a6c9ae256cb698108f19e5b56906199aba89099619a5b8e94a52b51c23c52c14b12cb52425ed2b0aeb4ec49612824cca393915a4e85748eafa50464b321a72424957f2e213d14b0a758cb55c46e461c4ca969085b458d8729ccfb4e28e56429c8b1923fa5613aadaa614e5fc9288f5bc2cc574b89bb32e64cb7aaa48492a8a978b08ad14952c9296b0a91322d46483b42a468a7a4e4748c5a92d28aab5e4949d1494a4cb1610a3306aaaf61523449292926c6649c85558b252a4890afed9809b27490b4a524cb2f6d1830d5905f4b56949d129594a69552ba14958cbb93d2fe574aa9470b762db30748c52c62cd292aabd96b4ad3f02aa95860ab632c8716e1455ac730c926c57a5e5dce3)))
(br 183
(k 4 11 0x2662ce5495527a4c44f8d11b638c9b93f)
(br 159
(k 7 18 0x14b1265ccc586b28e33c3046286796a19263afa9585e5772b256cb392f2c6948b5a6e15ab09451a54cc0999d23445484d96a9496b1294bc3a45b93328e26c3592f31d2b2c262ca28b326ebd8db04ca5e5549e89b3164dd53)
(br 179
(k 6 20 0x2a52b23c9c9bb05669c3d8b714664caf0de18e4aca095b28e25657939326c78a9afe18e6787f13d28251c9f16326297937)
(br 163
(k 7 17 0x2964dc132a99364f44cd212e257430d5b29218e4dc4dc62cc752cb4863b0e11e4bd290a967c12923cc7152578494419492bac5a6615e0af31c9096961c9993d0fe27c5fd4b25ea989b8a593764c978c715e67cb49369583052b16a5a4a299f2c64dc9994e2fe4bc26e95897a523344b96118e4d89baee67cb19453164cccb14b24a304b3)
(k 8 28 0x33d554dcbd8871d2334b495d2b25346393127a61d2b2922522c69b9692e65044a587176a98a8b1636c25e959c62a60ce6dcd59692f6514a688715e9b8db12b38d6b02d52f4ac4bd7b0b51bc4b8af1465a4a287f13e61d5b061a5e132c38aa92b21c4bcc70ad25c4bc6893606d4bc4bc4396a16a378a32d2515cf0baa5e2f85384a49bae666cc387718e36c7196365ca9856b0656c7f31615a0ad4bd2b30e38cc5897aa6132b584cb06cf84acb1a5e31c33e97af666cb58979c65ccc398b06d60ca9b6e095b0e56d2f0c3a56574bd8c32c6cb80cc3da5ecf8adb3615ac18c18a75acc5b7e139252978979791d22cc629872c24f4929496548e945316c784dd2b0ee574638b31925247198b31e678af34e23d4b0639511314e4a094515319eaa9254bc668db1631967185a96156d7f08f10ebb933))))))))
(br 153
(br 143
(br 97
(k 8 18 0x274a986b07e16a478a74ac9787b04193222c50ccf1371534ad632721ed2105ca720972a445a561528e8ad2ac0c923c54a56a58a198b1469f8648ab1122d4574b902ac893045a8b915211e6795a13152d391062da69c34eb98cdb0e58c6791e4841f9531569598e0c514e7492f146ad89583fa6e52c4ad5b12b17c264b90590770be4dd5b4e4335250710c123c2f87715d4e51d12b29c59c2b65192b214528a9324d1020c538f252c90952274bb05ca9a50c34499192314db)
(br 47
(k 8 22 0x4ac1a23052b15a242549262ce6789715b27c5989594d19e3a4c1a8614e2865c850c812cc29c5995a6d89f93524256c688f6306458748549723546d97629606722c0ab54c8b23c19ca91aa9589b8a92ec2e44883d9765982ba3aa9a60ca586085c9370ea4794512e5587b34452c5457d0548a5972b991e2bab08e926e8e811e5595218a489b6cf8c7048426eafa7a166c1b7613ed599b1063d88b29a56c6552b19a2ac09a9562be95b9e4dc4e5213343d86792b0f653455a7a09e2be4ac7f02792b2aca719e25c1ecc71cf66c790a7067a5648cb926e66dbb23c29839e9583c9564787b17656c670c7063a42b69452c24dc3345ed210a92acb90ab56c2d45d85c956242b6855a5656c2accd1e54308b0ab344e958c4842e42ccc114315622c2bebdaa29089cab6b194b0ad54c485b311d3452f)
(br 37
(k 7 19 0x13e3b8ab0bb0ab176269660c14bc9f94e20c172af9534ac2cca302acc11922864accd1723b85c8d6102418559522426387494e15229c359760fe29c918748ce5cc118d38a611c41916152484638b928d8b03e9451a2bd9372da2e418e2cc83172678908a91a2c594d16322c7b07b1a21729092352c6d819da71a315936c10a5987b3165ecb926ea18a18a19b64f83b88322c538568c90cf2cc6d82ccdb2e43594607b13ca186b1b65d813ccf35577)
(k 8 28 0x908279063549313e31c598632a66ec45a566449b8a72ea59c668594b909318e3443b0a61722d8309062fa54d9107116d5349b891b2a33c8b23c67d9b2b609f50c599763a41326548b4bc14e54c8b28c30419cc519a25c4e8bb0d11b633c4b8b32e422c65024d2b3346d8ac89d2cc332302bea569e8549d260c172204b4a5690a8606b25c4e4db26a59cae85ca423d8a709c96623a26e9c982166344b90b31a22a4c909c8f62cc649b6518679aa0ee146418a704f151090b221069b95226ed295d0a95b4344b95ec7b12f0c2cd82a4d136e6043a451a7ead807c608cf19231c7b14e1a25c8b325c08331ca89162465c93713556c6aa721821d25c8d526e54cbb08303b1aa53419aee63cc59534ad630dca58ab))))
(br 145
(br 113
(k 5 9 0x4dca48ab92f0ea62a7218a5d89797251c2724bc8723a4f4c9)
(br 155
(k 7 18 0xad32c4283d8ee0c5045a7e5387e54cb398f00dccb14e9f8a6aa62785f18b13d1461634fccd29a6597b27c579520af1d2549761ac2ae11e45b1e0c127ccb1a52f69f89f9760a6578b58668a762ccf4843163d84f94e0c127c4e99617c06963db318255c5ed6f23c29c4f88f514579a214e182658af56c23c4f4a6a722724f95b0ee4fcdb)
(br 101
(k 7 16 0xb793f11d21c1290964f83712917c9f96f25e5488709c8c92e43249796a13e609a212f58c3049f16b4fcb359c12927c97ace4fc43a420a38c918a3340dd77524b793e1925987f05934415a8c80a9465636bc5399a1634642591d28cb39252421723348ea7a534474b390e9f82cec78466bc59d6f23d8b)
(k 8 19 0x1b60af29c28cd125ead856ca707667c23cd10d127c2ce53a4236c9fb4609f59ca493f28e0cf2deb388f52c3455b0f6c5856c4f8948db11e62cb58688db52d6716735e62d2118b4fca70f629851c59c9790227ab78ab8cda5ead88b0d14fca717636c6b0ad856aa658c689834bc16a4bd490beab82ed5b33c4789f18936c10e97b2e19ea398b0cf4849f89c9832d652c214a396b0a956c2bd4b1534e49d10e31e4e49fa520af2529c96328e23c4f93f29c52ccf06f06e27e258cf0cf17c438c922c55cbb89c95e30ab485cb3e4fcdb59cb30b084e8f64a44fcb91b654c3f96f0871b656c4949f28d6708723c77))))
(br 79
(k 1 0 0x0)
(br 109
(k 1 0 0x0)
(br 149
(k 8 32 0x2d42cc69c59086214949aa438458ee10e4845494e31c0d52b22d433a9f8d2594a09493664645589e534a1827aa656c339870a955ca584baee59c8763c2b65f4d189fb1e5cca59972a655c8c89fb0e5dccf90e3784b84b1fc06ca393f26e0c7172748bb19ab2874b7a2a22e854b221662ac174530fe908639124e45a95e1c61ac418b32ca17453855b5e6f4c88892720d512632c59859b164384baee11663813c8729c2cc5495e9f87f0dc2244e85385c8ac9822d4870ee3446389baee2cca6a7e2ba46444b5e1aa3046f13f1fc24c6a8b529a578be1164fc334ae89fa7aca8948812bd630ab14e2b45c8af30225c5d8770ad15e638b30c11722b4578a7334172274669aa14e6096330225c558bb15e31c62a424e45a99e15613a2d4c708f27e5482f9a2af8448c519a2a4c3)
(k 8 24 0x1373449a9532ce18e378b195230c2a411634a464cb1764b8d994e2863793558c314548b31926a48e90e1521764f4b308b15ac58cb12c2a5770a31dc2cc4386b19656c8c92923a408629a215213a4b8a311666c32d7b31c18a419869f89c865b3e2445482986b0b61ec9c8770559a26589b98e52c871662b4cd9570cb3248e947011b1e2ac688b358c4dcc323c1a74a48e9192a461c2ecb34849b88c92926e1ac55921204638d11c657851c30822c62d4b354beaba2ac29c4099a25c3b91d2722ed2107731c4dd3f2e656c7199e1370b532cd10cb31c9a89b890996a185aab614623ca90c72bd5f0ab1472cc45833cb30cb4856310e3252f))))))
(br 145
(br 118
(k 7 15 0x2ce4f451cc12fa244508a28a58c12754314338c13a6096328e9584d85a9521f4584a11969b8a28a126e578488a11524dc1522856123ca50a3ac213d4e54504cac2a485aca9316152458979431cc65a6e1414dd2b31459cb69614a40ce21c3c88f2a45184398229628e9495e23ac184e93232cd1)
(br 113
(k 6 13 0x2cc5b80b94e17c29c6f14b0b589b2647316527a5743a83d28e1325dafe5c85d93e25e5486091e14e13a4c8a10fa2a4af)
(br 148
(k 7 18 0xab89597227a12b6bc9f96662c6594302656714232c9d315790a7176458629523a452ccd26e354554525572722fa9f8b328e2aab39450af12b26e4f8cf1374fc61cb913f68c59a7a13f584ac9572d259cd195526ea185953f32c2869e89e99661c51d772ae13eb3af25a85c84accd1642d45c8ce27e5d89589b0b717c5395261832e2ae5394761d2b09f12b2bc59d3f3160a74f54714c14cb30b0a7a256b6a8627e6584ad3f4dc5b469157514d1)
(br 158
(br 159
(k 7 14 0xa92e414960d7b1769b89b94e62c2f25ad2b5fc5f4b30d197f29214e9b86b6cc66cb5b0616ea38cd99eb384d8d12fe4ac5b92632c5146792b17624c2a45d8c31a22d6a2a6e10229c2ce1d9662dc6897254da50b897d2d6166b097217660cb39965145f4b8aaa54d43)
(k 8 24 0x991864e4b91aa2d445a961722962963f9b72d615ec4953286bf82cccf65c9d0af0961fc2c2b394533c19e2bd676fc4f94e15d59c5398b32ed79ab05c99e08f2aa57465a564985c8a9354a289f2a6cf8cb81022a43aa96554ae93938627c9d09f584a98d559c60db73562cecfb1e1725c454ca2a724744f82c60ea95afe2bd6735e1528e94e19959c4f99e32abbb0e16109915ea985cb3e355672862ce03f8cf1aab38a92e447a562ceaa865aa65848ea96514c517f2ec61c50c47961146354598b39166785c8b315ecf8a18c3166cb97713e63c1aa50c55112bf9452a6bd850cc58b8aa624c584c523c2a6c78931163f817219cc3b161725791e0a998a61cda9022747f14b5857f04ca5658ccf97b27c50ccf0cf079504d50d12fea2a8e07e51c59cbf8cf066916a0af605c98a54ccd0c24e4810cf68c548479862825385ecaf0d517b1164999e6ac33ad62f62bc2bc9f34537))
(br 163
(k 7 16 0x136514608cb27c5984c9722863f93f05fd2b1aa2ecb903f92f4ac19aaeae25255315332c555610cb51419abf8af25e9b94e1162043448d0c6ac225e0fe27c97a6e8e85d9722caa985daea26ea28688ac9164693226e152b8825ec988f474ba94526432ab2ace288354550d526ec69650da5c4a28ea0a28f64bc288754dc6552b2866698a0a707f22d3704dca7274811672cc292a09aa0a75855d12b1aa4dcb90cd514cf)
(k 8 16 0xa482344e86895733422c9160c60d8b1832ec4f8ab96309b0cd5b4c69555ec27cbb09f09f2445d93a19ac5b2a9b827d671765c4b3066b320b899a19abf96b08f4bd951829b88d04bc996544798b2744dd531aa9582d69c845b2a284304439522aeb8a6e2cd1d09793f524aa81724d99a22c5a84d93a30c3a4bb23a9b8ae9391aa514b309b98213a5a88f1d215e2d45399a26e664be93917d574b904d972598a088b19a6a84089fb1a4fa56678c38caace4dc172439414fc334a584385959c5d84393e19a4753f264cb))))))
(br 113
(k 4 9 0x9589593d28651cc12ce5844ad370c510e28ca9)
(br 118
(k 8 21 0x145304479630559861d4514a5862916b19774e431c5a49b8c51460f6c9a9624c5488b2444d85488f2d41ec64c8b12966c2d2a58c12c6bd8ce20c0ce398acaee4f83991f26e0ce6193f2fe0c321c488cb50ccf89b0ae94564c24d4358d2f17618a0a893a504a109d50c08702e52d432d6558a70275472ac418a70fc15b160ab64cbb93f2be688a597d204c10ce185152558e2156658548c30c12aebe97723c18a27c2994a2ec4fcb50c533c1f4670cf14219e61850976608ac8c527e2d4cb17715247a6e0ab1d4528b58931864788d13a26c2945499327e24c5589b2d4152628cf0872d4344ab1c44fc609966380da2ec559515d4b6899314314a94a52b)
(br 143
(br 149
(k 8 19 0x1532844c9823145043441a2a98d395616a345993046689b11e3a45f5fc1a21a25b89108f2a4c88e917c4cafa18ac58bf8204b519e30c2acd15f413a33c62afe30c2d46191a63852aa619e2a623cc55b4710cf2ee046ad2388b56449f8b32f2948264574639426084bd6330e504c51533a4830711066a85fd6930a18ac98cf17f2ec0e652c8f2d414a3f96e17633ccd02659305bad2a5aa661c4b9822522a4d50948d11292d4b70a935460a7e538468d516e14a33c1e4549aa06d244508c1037274990bbab22dc3c8d5152469661d2618338c127e5a8564a727a0794f4c30c32ba2e89e9aa05a2f2318ab2342441cc4b8da5f4990bba7a326ae96a2ee26c6793f16a6690219e11e5a98e13d2aad089d15d2720a561d5f5dc50d3f0b714aca89f89325c19c6314327e94847869182598ab344b9)
(br 165
(k 8 17 0x2d233e49418a339635a4258668c52d24da8e14ed98538a962c2e49b9252da2d2aa89bae2488c30608335370c5a82bf8b722c94ad22a45c97618e13a4d9b32c60c14dccd1375b4a293d4e44dc5e55d1551c4265250b1aaa2e62756514e2f2b6a720961ac1b42aa36b2a5b5b70538e62e43d89b264344b189b4e4282b692557c334468609a2628ea2824a4275252bac580d65996a18e2ccc10b526c12cc51aa136668599520993166089b06799a62916488948b919e61836953189272a287d26e07e272598b72742cc7708b4a41823989716e668d51525db2619a29c29d8d0b28b930c264d128e5fc27a9b97128e354b0953554a08b22fe2e57d05a97f244688629861e8a08b89222585b979316264548d51720be599412ec17233cbb30692826462936272264d10c5136153314265471551b4d1139504730d50d52eca996949427ab09412e65c4b4b162ca555631d53f)
(br 161
(k 8 17 0x12e689725745044a4b912c13a9c8a94dc5dc54ada05989958c479721c49b8e60fa18a5a8be172928c98b919e1692d4c71250aa85c8d6cd9a29f8ae9520732725c8a916a354b305298e306598cf6ac172c58b53145749296d12e1a22ccb90b51a27488319e3542d4cd0cd16a628628b52a57b26c18e2a4628d124a3359b3766ac5a98614734412c9f15231c25c9b073136db8bd89b6ac2f82f8d19554dc4f46788d2e4614b0aba2f2b6ac61391dca994735662cc32ac2e42644f83e8ee2782e64d9c72ee4f95d2c630cd18d197225dbb0b505c8e63d9252a6598a087b1acbb)
(k 8 19 0x57c4d4a508b33ca08a89475a409f5ecb19615cc2e6a2b769f8398b89474fc638c50c112c2dc2a4398ee3157b03bb162dc53b3e2fa598bdb3613e2f8c31772d2184b882cc6113f1cc748d518abd8749521723a492b360da669362f20b32e45a8c51522d2688cd26d63051da113e608a733e26c4d49b95d24a28ea0ad230cab1712be62c1a2b48638d11724d8e61822793f0bd9a235461060a8e668ab1ac2847497d2ba2a227c4c93a1dc6684c8a73042b219cc12cc5e459a520a7304ab0668ce4fcc50a71825c8574e92a4bb54c58d87))))
(br 149
(k 7 22 0xfe5dc498af1372945c8ab061972678a905999e24c156334cf1224fc8b0b929c2746788d07d12e1e4a112224c6686242454929c8b11d3154714719e18a459760b3524204b919a22c2cca14f40734f4a72a4d501b44b89b12224c46a8e3349e879051c6929ca0891274d50732a42cc5498a17229c5497613a4f86798e03ca7a6a8284c10ba27c4489726e678c70a919e5d8c522c618b55440a15e4a709b16a4597d0cf2646189f9a25b529)
(k 8 23 0x8ea5e628b58a1845a9257cc596d091594a293524a4e4b49772ae59d4b27a679531761410a74bc4f8ab9875fc4bccb176a985395908b4f44f47132627a659550aca5e2ed252d2a5858d2f5cc2922e4d550d4709e94e3145a4508aaa9213d2cca097231422ca395228e48892a5e24a4f429c9e85da4a564a09671413145aaa2bfa9611d0c1b16a894912f5954b1364f5730a925e1726293d32ca18cf4fc22c5492f0a751ca09511322d42ed25186344a1a6e3164bd29))))))))))))
(br 138
(br 145
(br 104
(br 156
(br 155
(k 8 18 0x9f4857f0cd12128a22d6b09b5edaf1b61422dc5389f2922bd2b06732c26c28c5eccd6bc728db5bc2bd5b0a11461428e82fb6e2bd2f058c5791e46c23ca48a62ca9595b6bdd31534fc604524c2b5a17ade85ea4a182c68325714f44a464ada58c2c6579da1365a54d59c2746481797a3022d4bda8225ea692912f1b62bd5b13f2ee8d830ca90992bced0ed282a2aaa1711ecad8ad99a3b415c9b29a29a6d8a6a3a8f86d89b17f29c2f860a7e2bc13eb88c907a2bc8f0c946c1ca47a5e514c5)
(br 143
(k 7 16 0x5c42c652d6128e1cca689b2762149296a09223a5a91e0992e2b08bd13d474ca86d89b2ee4e9632761dab4af627636d33030c992e2a584b0ee4f45346b266a282b6b193a30c4d88f09d28a9d84c9b6276514570618db1364c859a761b6474bd0bd23c26545204a3)
(k 8 18 0x346aa8a335e2d6979792421630994f4306aa9b317a5dc872766583b55527a23c9b142314554b3047996a4afe1969285e8b193b23cb685dd610512f45544f87523ccb29a149274ed05993a328579921460be5993b2041dad397129a5382d8b8ac2534324a7242398768b1aaa2dec082d4bd4f4a69251b6a9828c57a9a196648ed1715dd1b1550af5dc166b7a7658d2959c28c554ed12f12f5bc5a91d2742bc25e57aa651c4cd632cc0e525e4e8c928c9b0b293a32465097a9a2ce4bcc90bd3b45c57723a8d87694123a46ca392f16a658b896f282494a497711b51d610cd5145b458c9d9535544ec9290e52cc397728e94ab605e94d23d671532bc2d57f2f6514514514c914a3b43149d3324852f1214fd2b)))
(br 144
(k 6 13 0x4e91e2ca5e84585258b296a7a3a1821493051d11d2d423cbd28a658a38cb3b427c5e89d5040994756117a504b71790264cb474a0967554a38e51953729583b4a96a432c5148ea56c4a5e1da27529)
(br 148
(k 8 15 0x15b59c668b30998b523c5199639432e5eca296e958554cb1462bd4b08f06151c28447a560b213b5c45a93e4cd6712b28e3a82d5692ce17b5f5472dea585a9462da0ba5a82497a648e54945bcad93705b8e5196a689f13ab38ed0750b71964f8e533427ca362451c555672d20cd4cc29cb528a5a49f0cd4942b6a28a3ad2a581966696f554671671966486496728d1b1331710b52f63093312a236b496327c3394b0b70bd28e0ea668b513e6588755561)
(br 160
(k 8 16 0x1022dc2c22ce5a94b3045ed9f266a49450bd5a411e9e94b1371cca299227e161474c128c4749d08528a13e0f62c247a66266b59453043683988f1cab48609460ea27c5193a4c82cc528b097a1328e8b52744fd471925342d6aa85549753c29eb787559c49d490ae9921364fa6e26615d2649f584554324a31644f4534c919a338b0a3a1322f4a4a8e479961320a723c448c48551462f49d27c5a475042a6e2f402e90ab79462f49b91e64811e599921864e9491242646d0648d65a85e899292a382649f296325451ca928a38c911f29e196b385748fa8a5ec750325451d4590495f4325790bd932b091e13216a47cbd94532462858d895553715b17b4dcbc84088f91eb88ce28a51cbd93a3952f)
(k 8 23 0x28cc90cb1320da26eb88e2859c52caf1b44d8cb6244f84aa5a4fc224bd46cc90cb3045156505a879324368cd13a28a5ea4a1455ac519da2b615d46cd78b332d1d5243246049b8a9af61969382ce9faf68d91d0a33b432c24e8db1a1652bac69674dc46cc510c4dc4dc4a84a93e56d1b26c4b4334b511b28c6f524be8d4ade5154d0a90c1a9e18a9b96727e19c3a88e8a314a4f96511d51c3140f24e96a5e8c19672962bc9fa66a48969da17aa2ac20a695b23a8d828d1b69c46c9fad6a48a689ea363b48e97166427ea494f62c59c8113a312a297d2de58579042a4a27411b2bc4f98f16e236264cb29eb8865ad62ce4dc8d8b88c510c5796d11b26c59c8d8dea6a9219676858c62a92196a39952aa624beac2b492f)))))
(br 116
(k 6 15 0xca8a529a474a90102ac91d4ac5a4a9274a6afa09e99253454ae25845f4a78a72054509f98b1364ec9c94727a4e8811554aca2a4209b2a56f2361022dc26d3f19658426666a4229d29)
(br 96
(br 144
(k 8 16 0x1371be4e44e567029c59a9e5d93716116132c9f0cb19a5b49e8674e44e429d371d44e419c22ccb4bd2b2642924e42ecaa8be97916d584cb0cd525590ce4c8a48ea3483589caca12aac8478a627ab089d13731452c37cbb13d4e414c9f097aa69594e0a706b13c8b11e19c21c9f13d2549d822c95895276b28a94dccb29409f25427c3aa6e478bb1791425642854513a4e52b08f52425452437cbb53c4bc9d1611764e5672cc0890de4793e12c1fd3709204f22cbb32cbd0a115929c9984089f0bb276538530df4ac5245492a25e28e9c9429b89796b24e598a48b362c2aa51d613322ccacafa09b8d255449d915847057d0b093aac89793f4e45849b95265a3a1674e4a09371471374e52b12b53c4acb599b27ced09fa5617a16d4bcaea3a59c9e95552cbd82684bd4f47495ad62aaba93b0a916a6589f8cb0fe5d8bf8a99592aa9f89311e2f49783f8a5a5e4393b4e4e3)
(br 140
(k 8 19 0x1f415a4097d2ca564b3029cb315d27c4a8cd504b194715a32c5da7e2a4a685186693e4bcac9410314cb27c9c9410cb19a5d84a8b21964dc770d613e2ed1f1c69f8518aaa5e29a9c8672b20e62b24e93e2ec439664c8a4821a9a0f44285d047c955346693e0cb4fc4f88f2b438ca68ad2ccc91550952b232c9f1332a42a4a329415d2757d0ba932294b3a6e324a984a8a5093324534cf2b213ea98e31fc07d53412a4c8ba4955935a64417947d4d324b28815152b11f01da6e1c48f0c90770e623c9911f15d23c412544dd4915313a07f1cc771592045146785b09524a3f91e0fe515494ac1ac62cb392b23c28d1b25e5685691b14f13759c8d93b23c1ac47a3e0eeada6604a8e6a295b0f20f24084e9460954cc4ea5e2764ac8f91e59847827c8f3341163a94613f146ac8710d651c3a93912a0995f4cd1be4e8aca563069b84c92b4bccb1252c25545052f38cbd)
(br 156
(br 153
(k 6 16 0x38c5995329258cc38b698f04797a5ec8d94b5bcc1ace0dc54c4dcc7aaa5e4509860c34dd4705333c59c54c871c65ed2f0a4a6e59d770ad9668f93b)
(br 90
(k 7 18 0xb31262dc4f85d17a17a408296598a5a4a4c91d0b313e628b8a92292c1858d2f59c6cc8f92b29a9e8e625638c6594a0bd4f413e4c8f2bb85e8a118910227c538ad26e2f45088f58ca30bd2924ac598fa0b3946a491f2569d827c811552cc2652b08b2cea4835a4a2840ce4c95923a5e82048b0c527c5e88f142bb8a2a764384589591d2f4c3)
(k 8 18 0x11f05494e4ac478e321c568538e32564955916608914e23c67b6647c46cac91f2ceb78e62562585b8a74bc29c958e314131465847d7b13e4ac0dced0bf94e4388d8c55e57711d18a1f45088f0d624a5e8979c6398fe37626e4fc4dc7916c16d2b2a6b189289f91b13e33ca391f166bd892ade9d8358bd91e152538a130c4f42c2b3a9209d32c4797a2f68f856d5316b5253705dc43ace23c2588923ee18ad2764f8a991b1861dc358a119647c655370768ca4f8bd1532924789fa76c681b8bd11f2de23e2590223c9d966518958990ed0992de4394126e132b584c9372c2b1a5e25e6182e98a4ecbb82b4c917a8f8c1a9251d45)))
(br 160
(k 8 17 0x14e0a354ca2856a6e7691d19208e93a4f8ee13b1cc9509f12a37c9790228e09d09d1d4994fc23c8f83985aa9e13aa29270c923c5193219243aa62928e84f9da04a91d14e56c990d20c63c84f90eb093b1be409660cb5243c8991552243e88ea3e2b25085195a05bd1d5649d10e1f4b31494dc6484bc9d16113aa787f28a23a5144ca3e1429b8e61610fa2965acb39632aaacaa64742964dc59ac2a483e9451ec524a39791922a6ac87f32c22c324cb2ce62c8eade4ec154ac9495748f2f44f49797524a6c425e999920bb5857b0bd2d4e3)
(k 8 15 0xbb46c4ac5b8674bc4f44fd2b09317a29653cb6a5649d2f14f24a4fcbb12f5654512b0bb26eb091b5ec49c4bcc09492b20cb2363a90e4ed554cc56431425a5e5a814229cb52564dd2f1614cc5551b13f2b253d4927a166266b0aea13f2d453d2f26e4f56b2f68e88d8a79374941fc2f53317129d2f0b314e294b5065a3624a7186585ea3627e2d4e316411e7188611e24a71a962361264795213f49411e9294754cb309f94749575019d4f23c4f8655dd490a2a4a2925a88ea5e0b538c4bd455645257b4ac1522f58d093886478b3534c9)))))
(br 100
(br 160
(k 7 20 0x53459c2ce3091e1cc5b95b14732c5c53917b47d530a68ad4a42b91f2b29f89fa8a5993725e2de4dc1254dc9794529e1dc990949452cd4b1ccad8cb09284daa6388432ba16754d4b09b2848f0196a995d5ac8f5dc1363893b25e8f97a04d97a4b45394b166a9829c969290bd4dd3927ab389508fa8aae9492044dc8f82b51f2de59c39a9a13647ca32b624a2b88136c7284948f25e12e5b85aaba4e4e3)
(br 80
(k 8 19 0x5494b0bd05e87f3348f0f628c9f8154a32cd2514d2965ba526c426d812fe5ac4dd1b0539324dc2f419a5e8fe2cc4f94549427aa2ad60bd5acbc95b1663948f94615261871a669c85ad3911f29cae94f186494998ac94d15911649c6195d29eb889524a6454504e4bc89532229cac96d24aa2a561fc5193f1cad0a5e12b23c428ad16e1b44acbd8ad4bc184a312f16e54853a360a354ca2a7206d26e1165e8e34bc26e4595a4a44fc4ca3617a9c8c30cd1462f5255c45b4929394cc2cc728e3256266a793f26e2669c8aca8a0dab684ad5928a6692960519)
(k 8 19 0x56c5388fab2a997928a4dc8d829c995242f48d92b2b44dc8f8e51372a6958b329238c23428cb516653a72c085395b26e394a48b729e2cd2920408f28d371374cd4d1991670492669bad25e423d5917a92829c5a8c095a2a4810952dc56d1b29a11e928c51c465813f54d590b32b614eb792b4e4a798b02d5951ca2f42ce51ad69c94f2ba555370bca725ad450c32ba56c08e5494e8d85389ba7253c61a524082484b56f28e0929b91ea685ecb491e27e9ba4a32c2aa4bca49695ac29c21cc516b1ac31a238c53461fd6733a47d390a30e308f46494996a783996f11953c5a4292a7b1a1fc53da323e9b853a8aa681aca714923d1b09b91e11e4fc8d86586791e5ea9247c28a9c93718b68c65866b2a5652b29e27232d291b65a8254718d629c3b85b91e11e4f826c6b15a2928d89591e38cbd0e311c2b4db0db47d251c571)))
(br 114
(k 1 0 0x0)
(br 118
(k 7 16 0x15514212958421ca12a4408952f44e4b503aaaa4ac2d5394bc49465a8209c952185291865345a94925e494658712826682cc99019cbd146978c304a4a32b4578b32a44a90213e6689591b14e2a44297514617a2a52f16628e578a69252365694212b1522922643f86d26c264cb0a327cbd14e388494598a30bd2b4a127232d414644645484c93729228e4bc8f2d46189c966136274518a532d21)
(br 102
(k 8 18 0xa68cb25e4e44092b2a4054a3615265ac2314aa9254a5493021c40934a4df1362ce1422f53729237d391462dc1325082b24c8c316e95850a6e338a70ea978cb09ba721374a4264629961c65e8a127c4a45909f12c264751460c526438cbd4bca9484053447a525f44a47524230ac22f4a9023ca932c5b8bb15a38981022c9f5645d93912515a55424254ab2308aca562b22b227c6198f16722d216042a4b4a9a12a4845104d8e6196478e32f452438d2129a1444112b09d04ea5638caf1461e4bd0cb2dc0ce959521be1652114d4e42bc75015d4d2a4c08952b4712640951cc9093213923c2724daa65e95b05ea7e8f84d89f14e254548b88cda524e49789d1be5e9770bd47c4a45d4a2a4aac84ca42959428c82ec65865a422426289094e11e2ec951c617a51d29264408a7837c26d394dd2127e47c5388c9765082ec32c7188f27c991862045e8ea2b541)
(br 98
(k 8 21 0x1321c42bc811642649f14f2ed61096843a365349e8cb5849795205d17a4c84f93d2728d94d1be17c539420e304e5148e95233c1528e96107a5d4a382a5612ec5b5390a917a2745282a4652644693e17a3f9960378b223a71996978027952b0a9e59ca399f24e25c3c87f32c9791e08d17a4c85ea6e5082f52b37d210bb09f2844853923aa08ac95a15217a2822f43d8274bd5849b921264a68a94e4db0a107f2aa15aa6a5e09c93e56c6590eb0897b5a0a14bd9f3221022b44fb062524bd750ad09f09595a9790215b2b4a156429c266ac88125eb09392566447904dcad4bca48ac9760a48f2568872725986f93ea085e92f09f5840b26588115223c5093a13e2f53913737d210bd17b15aa695936d19)
(br 86
(k 7 19 0x256948498a71a48d89925e5491d282252204a0836c4d90246c508c2174978950d61e45d8cf0fe2244c85494123c2042042045099e2ec28489236ac8a913307f264264890e22bc1b41ad8115e2549c8938af1e4811712a52f04784949b1fc5fccf284a305491e154db464bd)
(br 94
(k 8 18 0xb32ce5193326e22461a7249426d2908f937166929611524784fc579665348f84e93923c5b9372522844f9321022749517132c4bc4d8951121472a48f027ccb0fa4bca90fe224990d61754e427c4e47d1529b8a592b53c23c951372c26c4df2840df2549489b284b34842040e61663583993612a9486f91e08f26c7f2362a8890711b64845d8a329a2cc8d8811b428c073254cf27c5d8f21024e9320478fe56413667a5e2249913a2b212a4952f4cc256acb1625e25e9291b0994dc6d15b099ace4bd3928c53cb094513317616e3ea6e2cd2128428c26d1f16e4ac5d88909b23c4c9520e204c8be93e56561484978448b226c9d0448e29491b32d1909b93224251426454cac8ce359412aa26e9c83d0ea9782ceb08a78d6475b5272658264671421c43a83f84f8bb484cb67c4dc658d993e1125b8bb5741c44ac6b2829284647109b5742ec4dd552841857114926e5a92546ce3)
(k 8 19 0x1834bc475392ce2aa338bb13e5642c22652f2b2d084c93919649453d596042ba508184991ac4949592ab893b1b61c41524c805d564990992352b26e5852f1374e438c2645092b26e28c9c8a94bc26cae8b095265a3a37d2114713f4e46f91b0bb242a486fa5649529009323c1fa4265887236548549021391324dcb6a4216e8e92527a508b8a7613f4bccf1215242424fc9c92523a4f4a10cf2cca4b02528a492b53413737c599425846592f19d02649d27632d9d485391b65348e8274a14a541)))))))))))
(br 143
(br 116
(k 7 15 0x11b266c0899a6218b51c978ac89554ca5097953295710815143a88d0830b516e528529861d446afa2665444cd5d27212aa3a4230e20c18abe8be9066444aab25cc564b089693e484994fc2a22662b6a991a3052b2de5154d0c527e16e55a3a14520c529910710c49594c4ad23615a6089b153294508b5254c9)
(br 104
(br 156
(k 8 21 0x1541b626e36cb49324cc958b7abe5eaca4f42cea5861d892a29d84c9b639495a9a039a964949d97a28e57c629920bd2649ea9a4ad7109686491b18e3955b27ab88b8851ab60e28d9451caa68394b1ab6d189daca13616f26d6509b5c423d4d0c71461b84b09b58c0ecb3186bf86494d14b13d514bd17c2768d96513a1335346689d69c32599156192a296129c324b28b8a9a9ba5e18e4fc28cbd0bd97518a1fd2d15f05c55b4b492b2a1d46298e6a43253b1692f6584bd52c06b5c4908930bd2b64c8a752d450a788f2fe32a2f47509b4b47293b52c9d0b2859cb71d54b13b56c9f89f1ca669370c785194abb8c91865353319d28a29c558c30f24b4a68c510a2dc1549f8c32f64c9b6a083c89d94d28c9e85b81c49b94a051b662c261ab616e264a71ac2c25a8c714f28c9b96363c5bc5bd8f26e09a63a5ea5ae24cd1d17125609952cbd156256a685dd4d46c30d33282474ed)
(br 141
(k 7 15 0x3c97a13717d2f56951c554812f22a5510a897a2a52f18917a10a2a29eae22ce544aa8c4aba189544bd1511b4624388a899b4f4928995c53b25a27a26e56d2f27e4acaf96753459cae9831314f56909b0a505d25a2f4a993630d4b25ea399229ab08ed)
(br 146
(k 7 22 0x2cc338ab12a2dc66a82604609612624841895ec51a82147264672f47685994a302224a89991d41663054117a3b47901b48f22569023cbd2a2af94d1210b72f62acada824c82e2a09a12429d98d3362ac5d55b5a4534db1da4f8bf82a24d95d16ebda7a59c59d5b15f1325140ac5a55f31c9ba964bc1695052d07f2f4ad86515f31d310bd36c23c9e8bd13d31c2f5314ecc909d992998e5)
(k 8 24 0x9b94715328e5c49f099a824f51d1da126294266c7a3a3b4a38a905a89f99217952cb195d14a5d4668db27e3948ea76a882ac951463348913213d62c09f5fc325715bd3b0994744755b0b299116a6486391256c398ab52c728db5040c931d1d4ac3944f8db58431c27ea59752762ac9526e3346d9632c256d472dd4d0afa9651d3114523a5545046145345fc2559ca899266c3256323a9d9810325512aa5fd3b5e411e2743aaa258c448a283156f4eccd82653b5ecb984f53b58c4ec4d983302574b19a32e69b89dab664ae2282654b1a8e15f17b574a58ae89b8da9d992296d199554c27651a6639431ca283a91d1124784781c48f31ca50c92f4224c14ac54c8e9795842560d2304a91328e84ac992f4a08959da25652d470769654ac5e4b528228c89054c952044ec4eca5aa612aa291e56c2f44291d4dc57cc732472a629785942f419c991529581e44caca3a83aa823952f0c13b521))))
(br 100
(br 141
(k 7 18 0x9293f0c75c4144574bd09e9695745749f03c97aa98ae95335e4a85189b4fc5480a4469525384f97615d2f4c54ed3117918e15a9c8bd2e25741862f5314bc92aa253427c668c751c0ea262af8bd4bc18698932262ac82f4b89394bc29698ab2262c88c12d4b4817a5e4378a74c43aa5ea88aca9a4cd2b09b14e28a618254bd17d17a4cca94ec27e9da9a0c3254549334bc2fe9d93305d51cb386b31d19)
(br 151
(k 8 19 0x1714ec26c33d3b23cad856ca3059aba25aa7af630256d3308115c2b6518ad97924a5e82764944c91e5996a11e1665a92a9884799b5143145e85991e54aa613b2ba9888d24a5346507f33e53ce1829d7329617911eb194b4c45ecbea9e2723889e89ea722e2258478932358716311e10610233ca74c4571652fa5344e5711945c4678b89326841746529a60a8a29616acf97b5645142a62f47f33e53cc396a5ed510954652b1411415bcd19252962a2b1a6e0b54ac2d44dc4d8b30308ea1fc9e8c899e4189509b2d54105aa7295a76326a989c95d1552b6166b38b508b54c9ca76999250bd1162d456c6b12633c51d4b4c40835753b13b4c41758713b5c45054b27213b57533020d6d61cbf99f12a95986638e5)
(br 142
(k 5 13 0x4cc504b79692f218ea89590caae81ac9b8a352d391ca4ac31c7288f2664097d)
(br 146
(k 8 20 0x5655d4eca3a6217d56cb894d10609dabe59457d5b0aea097129a14152d4759cac95d31c31a63a661663163c851844a966393f13d18208526c24c5507730ca30952dc5ec15d4b2b264c6b0bf92d31c5c4ad29a116294950ad0ad2cca6b5218e4f8cd0bdb0a2e2b79592fe5e91e4fd411931712ce1669891ea38458c716950449898a8e4fd3715d195530b394731c04aa9656413651a7aa098e19408b2f431c33c9b62d4109b5ec4f8a096647aa657551051d67266639454e4504166468569360952b45f07f30c8f0c312a24c4f98e11251c9d88d1322ccbd0c3194db)
(k 7 21 0xa986682f2ae9412ce57cdb2e6464b19330ad06d13b17cdb0b7a7636c4d97aa98ac8db4ac5749596e4e54d1ca47812b5e4cd2725c46da8a5749888c9392625748f19419a9590206194614a99a724dc59c952fe5745a93d13d096927254c8a9626c6d86d8a8a9653d5b15f4e44e46da66028d832ce52d4d0fe0ea4aade17ac295927a9da8263822c6d937272a68810668c8aba52c27c479b62d54d16e53ca0a8a54d47)))))
(br 142
(k 6 15 0xc32f42a402fa964f430d3731c538a58c71634dd6f0f29c8df4fc2652b30437c97a6601acc726e5644a9334fcb09824c541)
(br 96
(br 118
(k 6 14 0xa08a2a5e14e908a10afa8249cc595a54c2f55502e2a396633a62a584f8a0a72ad858c47a72998a28a2a725d4b89211569585bc5597726e9c971063a724dd4b2a6574b0a9a0a74e51b)
(br 94
(br 160
(k 7 13 0x564ae85d945146a581ccbb14d2b44f451aaa16ea29590792b22ec4ca4a2c2a3aa609954cb50950811ad564ad16125ea38b0aaa28eb88b38979429c98e2760a151539156254296a28a528e928a3b164dc265534842429c89515d4bd33)
(k 8 24 0x2a63222b25a8a29312852b07511b20cc4aaa0e220c9b95b2361a35652b4e44ac0df5655515918e50a62568a79552364ac58c95aa262458d372728c827e9c892aa65754b0956244e5511530b9ab252cb189ca6e296b29421764a8aca560951e5894844bcbf92b1be8c8232618c89675745a925564b886faa28da8e13757412c6188f2722ac5aa5652c99851aa6a68928b3342131664598793425549928e1420a313a23c690f2254e6a424bcd29552b624ac88df08346d591212a428e4ac90ab2684b88a954456c25e484c728e294a10c75bc31d1b4e46441e4956244fc95a9a2362b6aa89c9252849b95112a56820d2f1be32237d4d0a38a6ab24acc31bebf9374653b))
(k 8 20 0x16726625e9d859a7e166a98a99192724f8a595d2a64f52108c9265844ac2564fd192e29d96e08348420c4844848354c9f89f13f4e53b29a0b220c46d312ea4e49691929a95ab225e0ce2a68c93113e5d454c8327e62c6f96112b1528d890a4aac8ac92526e9ca8e27e27613e484bb0b0966aa94754c2d490a962969784652126e4b53913b1532b252c96966ad89c92f4cd412642ca9794715909514b2aa2555913e2b252cafa76a996126e908ac85952b4c5891212a41328d81425855d26e97a428c846d592562a413e8da329f8a384a84ea4212a8cab218a5485f31c25454890827521256a996f09d25e9d91b1612429fab2624a8ae22760c531d2b28e29c2a53f2429c827d191520a931d2f534484a696115528e5c44643487523c4fc9da72314c7504a5)))
(br 118
(k 5 12 0x2551b0bd28c669332722049093124a26615a46c99a322249c9310bd0bd26c1fcad0672d4994bc49541)
(br 140
(br 114
(k 1 0 0x0)
(br 102
(k 7 16 0x23ca98df0df0a9a422b295a5e4e44f86fa7e4c89591b0ac932a98ad65454d8911b17a4ac6f82ec264832f44f84c8f21594bd2b2a2bea7612b0a126e654bd264485892244c4978bd2a42841363988f2b646c9b9912c25e8b0aa6a6856947272a084854111254475)
(k 8 19 0x2762766f91b02552b37c9991b5f4c889c8df2ba276be96160c28ca2b1209d2646f961146b2851aa60b70959beb387914a50a9a0a128ca92f4314999b614711b152a6989146584bd2ea37d5904c8b0a42ac8b092109d84acb313ab8a421e42945316e26c830b217f314a91332569c97a0ae91b1be4ccbd19c28e28e5845756354c9c97a4185e8df14e1212f499152958a985e8834ac598a9096a69421332842425195319e224830a11b4754bc0952425ea761472852f2ba16e6d953504167204db25e31c31ca11392a42e23694d2b2584a88ac8aa2545489889d9532baac94d2a22a626eae92b2ce508f207f5645494614d4ecdb1331b64e5412f4ad)))
(br 94
(k 8 21 0x3f813a47a4a9d83f89d26415a13a31c9b0f625455a4a4cc26c56932a089296e0feb08a31020728552b22ac4e8bb56d4126630c9593b4e415327451a4a08f272448992cc62892ac20b72ec72852a721395c41c5412fa3952f1395641734bd7b1760da4dc938494bb26424e3391e6a54b2d237d47175083564515391be9584e4b706710626e9c9322a251d6113928d631612b2494505394cc17d274a98a29392643da4a2044acc70b72545585f4ac85654551c4ea4a4ac5b8565250ce4cc8309d2548f0515394944a89928c0725d492af2664d483aa723952f04f91e4bcb48a31bb1062ccb71471e4264956d4112928b897532a665396442d25589937c106b48928fa9ba7650a4226e2ac518315212645fc518994ec5b8ad0ab0a7a42a593316e56c56ac213618e56a9a46ca9)
(k 7 23 0x13f2ce5685925ace84550417f139504498ab11e204992c237c5192f019aaca724c8df314638b316e508751412942aa19a5a4be88d12a28c995645b95290828a594a0812a669610da294b6ab2272a08ce2724f8514992729582649c8e619a5044996116ea289d1be5d942234126529529096a152a68e5)))))))))
(br 141
(br 104
(br 148
(br 149
(k 7 15 0xb8818c5b8c210a2595357c57d8f04e84c9925795f2fa2f567098abe0a8b164c55f52c5b57718b14b5dd6907513a15e2f61748f13ea68bd59c9505b8b3b2a126ada969f829a4d8a8adaa988eb56136184a9b2a3822745b55315b0b526cb396d6545d19f1045483089e2da4c4950c51522bc648ab0891425b89632a32a3095330d2f06110206d15230e9991ea98bd8a992a2245e96e2aa1b49906d654112348812d4cd)
(k 8 20 0x14524e62cc29672c25e8aa9262aab88998a327c548ab13931c8e8192b38d662cb9861099aa62d4cd2d219a928b39465386492a09f2dc534c952427c8e8b716a324b984f97a988558af1262f44c85790a2dc0bd0bc9b077474a313e13628c4f827c9b31e51c7716a2dccd0a320c25a6482d53147426c9f14220c9509f93651c9997b27297827cb70cd1d4a587123a16e358850691065186289892a648648aaa3a9794ead863d4b2de17a6494725a19a4e427c51ace4cc9d94712752c56c68d7115359c59d3b4bd551392664fc5554b25e56d610378d60a24792a12a27c9c84a91e14b62c5185f1ac62ccd49417a418b512a27c428c94c4cb))
(br 118
(k 5 12 0x2aa52c9785195e31252c4094535aa99254e449d312e22a21369789899a9591d)
(br 142
(k 8 18 0x52c9e807526d3d4fcbc95f4e427ed794729631416b554a316b52c6295f524ae81e54958457c5d13f5d537049a7e296afaa215b146146aaa7e5845254726e28e9c85d32c32c4f429c9d94730e4b4af86f23c3589ba960d64f55b0a35e5491424a8a58478f208f324ba97927a1ac9501ad7131ec58628a6ad656d3d5244b4338930ea2ac5d4ac2a414664ab612abf8254a932c3253d05ea563c9391320beb98e0a6e272b0a5e27e27e32c4784fcb54dd4b1371565184a85596a32c1dc57d3f4dc4f94e09f9265a85a85aa96958a34bc2be27c28d6f26cbb8648790a34e457d494dc2725c55b14e18d2f09908f132bfa5612a4fccb1fc4ac2e29c9794fd3d0649794fc9c96109926cc293712f57456d4931531)
(br 100
(k 8 17 0xc72f64789e8bd0bd28c11e9b8bd2554917b12a5745bc538c55d4830b895d2921e53717a4f5310c50aeaa29b831d375244c4a326c4f45bc2548f053ade9893313eb39271274fc55427d3727aa899631649c214a117115b1d4c493b1960d65ba7a0f2276302544a683e2a2b49532fa4aace06d5d45d04795d4dc17d62cb8863a4ea692d17a958959965554b51c26e0d1aee9e8c4b024ed6707932d470a728d3905197a34631c5381d45d4e42f4a326657826d9f18e214a506d09b2f4aea8a33e0bd4acaf2b6be84d8a71965144b07f06d5145f0be92b1743692d13d5142565c45fd7b5453730c17aaa8b8a6e9d8aaa4e1960b55c4511b15740af67d3d2644dd5f09b2564dca28b5079314bd4c52f)
(k 8 19 0x1391494dc12ab4945296334b0866865a725a8a12aa19a5255151c26e30d394bc0b74f5493363342d435a7254d2b031d714dc659511674e423c62d3d09dad22d43c92d59c629550a15440d6b4a960ada7a59c629555244c89e8f226e5a54b28a5e85253712559cadac20358791d5674e45141dc9e9272aa4c8b52c2544cd51c14ac48a905aa5630ca289919526ca385e9954dc9da72554b0a5ea68978890894ad310a5851c54c979692b64c4bd224aab122a4bcaa2264b08a894705a571545374ed7d)))))
(br 116
(k 7 22 0x17b0a554c14a9f92527c948c90a51474cc5a88d019a622d49911d27c2d52919213a30c564ad056986648948c92d41fc16c9994a60849d3f4749506184491e5688712e1862bca113a24c6289998227c5489f9494744fca48fa2ac4cc978d611a9282a2479925a8af97f1dcc74ac474a7)
(br 100
(br 149
(br 151
(k 7 16 0x2fe8c8a70cb26e05693652c5712a1363894e2f54516b68c1522f54525246410e132a589b5145ec9529d8709515a2dcd19b115e5ec5e8fe31c0bc49947094a8e4786388f1fc62863936126548a294e6182a64c8c34c49e8bd9315655d011e6188714e4a96b2baac8b388f1362dc618c50b2288af0479362bc6595d2f426c9488724c56c4c49526e63829d312a22a20be988cb4fc638e32a4b5)
(br 158
(k 5 13 0xbd0574bdad656cac96951cbca922eaa98a1043a62a8939)
(k 8 19 0x6589b10a1b5291264b44a54d02152928410a50949102478a995127ebc84785e942b88b88a724a38854c9f92d604b888ca8e252a8ace2a66084755f2fe2529f94924e9892a2fa2bca99511252d6a695d25a4e45445dd331494a42f2a895d4c4494b5a726555f0afa9a2bca99291195149c94963c11d524ba969272afafe10e17d57cd697117a59ca685694d1962fa99899b222f2d1a524689497129aca95d15d5fc8c846aaa9f82a639a4a62c3c9951294cc15313c950de4fc5495518a6189495ea3ab215f5342a44a835a2e92a5686395f5344fcbd4a431c928bd2bc2bcafaa65fc65414957cbf92765551142304555870c316561ca71312d25fd5d47417a358c392aa3a961192b659d470bcaaa59d711495ac51d6514757c5fd531532d41495ed471472d5512724c4061464afa8e28457a9a11e1863685084d977514992be1022d8568579025a81022859114ebb89fb46998408611774c4b74a4cd)))
(br 113
(k 6 14 0x12d14254420d4d0234a329c978539a315f5e4b597f3055517719629d5d29614e26c93ab614e26627e5e982a48254a72d69b828c97aa20572055506b12a6096a11e35e0a323c9fb16196bc8a730525)
(br 99
(k 6 14 0x9d8518952626189f91928412a618be12a24cb509524a358548262da94d56c6d44f53712a2b5490870714bc4a82256b4dd672d42b55d1422ba2e84fc7511e518a48b8a524c52526c4fd33)
(br 94
(k 7 14 0xc2b3912136478811822ba4fc0aeb598707f2046282d4948664ed3113f0fe50936146608988608fe47932033aa9ae2ad88f26c56d4d27620d2512f24a05b93b4c4a8a5eae92916713b14b4948e982604495711255454912712517b28a39aa24dc60a7e11e61c4a497aa60fe9f8e2658b396f03b4c49793f1494dd33)
(k 8 18 0x6094e47456d730711826589882356711d1645fd471424a85383c96a668a3a7a182518760af26c2f8a316a4cc9d90218a304730cb14e16429cc520c55498a6e13d5444bc8ea6228c2d66549988e12f59d7923a4a4c58a10cd17110c08651a764cc4cd2923a175474a99332b259d954c46288ea7a5384c89892a14e51898a660de1c45b85f2d429c9e93915a534ae93318256c7932c1464d93128a1466584c4cb4cc831314dc4743a8bb0a88a89362394e0e2545370949475549b90615a628554a73042d447457d67296538b288d4ec475374c429c1022621c52915e5aca694729c3095159c608b392924c3149b23c28a989511822ba474a313b4cccb524a9)))))
(br 96
(br 140
(k 7 18 0x4bd4d14d1473343c9912ca12ab388134e21c55953030c832552f4ac2ed3b12b0964e45687509925651d3313f53425e23d4d28c2ec28ccb1334aca5095a8e5fc4fc6f15a205452a45346354912b04aa5659cadab21d5471025949f05689f2565298e25e19f12559ca107f23c564c306f942979274ac24e92897a6665810609635a56a388f24e28c494cb2b44cc6f86f2ee54c9fa760ea4ac4fcbb38cbd)
(br 152
(k 7 13 0x5e8c716727e2929b8a91592663144098e9d859cbd56c2a4a70593b40bd564830993b4528ab18a958b382848f1064fc25c519da1da538ac95a97abe2fe2a452c9ea5e5bc9b857d2b1461ac628cb4fc57c24d370a5a6e628528a4aba6598e1521529f8cb26e5389f8ac8a8abe5252b1964dc9f04a8fe2846597a8e82844a87685097a418c54bc538768bd12c568bb13e16a27e9d85a92f2f47692d32d53)
(k 8 20 0x13313f09f9461064387309628a585b34bc4bd6713313320d4d12f12f3b428d3f2eeac89da9610e5daaa27e928b383c887077096af93770429aafb560966cd2f13f19f4bc5ed5f5fc545274ac2c29789bad6544ac8254b55242d44bc99654958a49591595758713f2764dca715525e99a3a26e4ac4ac4749b95f71c872ce25a0a7132d99373b4b291d2e24f41323b4872665482d5b31b35ac9997a9789f8ed17aa994d13751c2d4718719472be99897ad614959ca59530a94fc4f91d29c0de38c5097a92a7625e4ec4ed492b62767192b1da2aa4ac9b89593729676b662569e92531c5e428ca59da4cc4cd1d2a61ad2b276a562d69e89ba8ebb84c85ea6e4ac4acc730d39)))
(br 140
(br 118
(k 6 13 0x9484c9762b49b9390bb534408ab14a137534959391024cc1429f92b11e5552926229a4c5532f415a5549c9362949989c8ad28c2aa5195224c53a5e0ad264528cd1122ec2f5312a22accb12b15a4e4c7)
(k 8 17 0x2a52914a534a88106b08bb2725490e102c093108714e30c6f9420a159c5486048756427d3126459c2952f1be51c558a71ac2644c494899102ac92f2723c81c41c49dace4c8892a220459c9495211ea385184f9c64ac6f9420a32a59104a868c99a8e4fc9294213243a56146548cb2762c24ac9d92538d5909b1864ac284418938ce4e41fcc31464c8aa9c637c998cb4bcbd05502f499564792ea18e0e20622dc9d8711fc6f9332f52f1460f20f2010c7f564479251e4bd4ac9b8b59465095a1490ea1c4a90bd14758451c9f12a0af2664986f16e5486f92f2f69582b4a917a54c9597913e314511470951c58126414e4f93708914e0ba564bd2720daa697109f12c97a5624c4ac950bd2a4a11290bd30c6f85094e1d45e4a95444fc2ec9997a15325424ca917a132448564992852912917a4bc5d4c4cd))
(br 102
(k 6 14 0x2b4a396a30c629792624cc1da2a66193617a4789894e38c184cb554284284c316e5c426c9909916a9882846d5d42849894e11e768645770b299a569482525a86194226429d334acb093d26e524389314e4a9)
(br 148
(k 8 19 0xaf04a849ae295830e40a92b08a489f544b512f0a14ccbd1da2565385ea4a09f5249f92f0b22565257912b1e427eca88d4c429c29c876c428c95b462c22ec5092a09b17c978a330c5e817c4f83789f2ce4d84a91e10a23ca70a712a9796a16a71b0e0d229c28cbd0bd4ac71a66196146126658a113e23c5d87913106928ca72d4ad0991312f2256a48f20f2538538979514ac7190e14e11e4385a932a589584f0be25657856d2b4bcc33144bc2a62849794514b54418571554285691021e4bd3b4a9)
(k 8 19 0x1550e22d6584a49a13025745c58b05d5549909f1da26e4bd5d2b225e9c8a5a5650813e28ca121cbb8af2764dca4a660f21852504088ea6e2720412b230a3aaa8bb58426e4cc93a9a58410a4a8992be4dc8e85d2c24e54b16f5549d84e53724e09695a5e3223c89d84a93223a5e9465096a13904787e12a3192b204254a493714427ca92d43885ac42a565249d8a71e55109915956c5a899a6e1422644bd67584284511331c41334bc5aabe1263189990e26481079126a882d5612a24e45d92b52cc5))))))))
(br 147
(br 116
(k 7 17 0x52c548a688e98e264cb14728a9f8a599223ab98549360fa2a6a88a114d14d16a4ccc71711450b525456926a384a90229a33c8b0af88d24d7d13354c31c568b54b4c91494745289d4ac2ec1d432cc71026094913d5852103352116e658a7a7e62d29)
(br 146
(br 157
(k 7 14 0x26e4841bd732b64643452b0449a2182344990954643454d13717632d4115a52823c9b12109b2652b09f1474ac519a22562de479821a265865a9613ead8a0919067a5647a6e25618252465a426397a23452428246454cc123c1411d573176a289e92b124329661462d4999451762ea8c9962e6524a098e1822ea63ab61429b99204796a2ca224a31360c12d4613245d8712421f4e3)
(br 160
(k 6 15 0x5a8c929e2323249510e6dc32ca7a424dc32ca30cd0930bc982284528fa908c594619a51cd10a319a6484858b1761464db06b88514bc98224c638a999234454ccb0b312132d4752c04a92ed499220c2ed7138c728db)
(k 8 23 0x9f3441821454ad2154cc19612fe5bce31b6179484599752ba6c4c88b28b2a425fcae8ad2ea60961292674a88a11a2a5864ab6192b993112b11e3b4508d11921ec65a6629a09d3349e97a3b4624ae9532e25f52105e8ed25a68a6204c847a562dd2126632cbd15a394334ed4644641732a69099f2fa2d5653065d4b897a5347693d3041495d49892a256669922a63355b1b60c7aca6894d192304508b0a62a5a8e0598a591e4ccd1066aa652d312c217a908a11533040b994f54c5f4c1484c18cd2f4768c92b629ac6867cb34cc6da32a39692f2b5899859a960d1242192a4a8e1f4255532d229abc8a14ad5f05982cce3304c915351c19aa3ac217aa5831c5985999e64a62147465510a89926880b319d192f476a423952f)))
(br 151
(br 113
(k 7 16 0x15d28216a3242843d85a9334742424a89d1525998223c56c99052982324474a166c56c751212ad4f0a78c556cb1864a7641818218a16a2dcc1166a5a9e2965e9cb37608b18e57d4f6ac4d8a58b52acb9a3ab081166489956c504a6a762ad19)
(br 101
(k 7 16 0x12915514f12611e24ca91ca9896118e5455327613263476a320a34654102f55316a2faa5952395210668a098a3245194516a2b499156132948890a7a424a4a918e99823d5308931cb093d2b64eca88638c9464504a7a6614a4645e8a3a9e3b5213042b658c5aa5228a2521d48ea9623a5347698e5acb1aaa1294744cac219253d3305e82c9328e8ab11d31ca2894aa6395211734ec242998e550417a3b4558b554c574c94c40c75c53b4f4d1)
(k 8 21 0x14105548e91e2b423c0b74848f25472a52a58b899266d4f0e54c49e9191332ac252a58ab58c41898ab6011e98982514968d11654856b53c3445546b56c28c35b3652d53276064a620ed5552956c3453b2c25049e83b55331a8c92111e4d84f4b6ad60a3906a99292c664455a6227a54c90a762a62a46493b464394255210514bd5f4908d115528e3257123a50472ad64cd4f13129e4f57f16105a8a315698aa62626384c55315353d290534c95553b09d29e192638c51ca635190bd2526c4529612d63453356cb3)))
(br 166
(br 96
(k 7 19 0x9506592a55471a822924ac475370de5e4504ab13d38c5048514928263838c950955058114929ec18aaac2998a09472d41332d4b0af25049b9551a2a584a89ea8227a18ea59a2335511414641774653b26e5c4a796128e5447685fd1950453cd151454c3342ac32c9b8658c7192cfaa61a2c8aaa2a6c193d2fe266b1a82474ad810c6391e1bc9f89f9969d94b0509922547682e8b311e254750fa166b18b538ca3)
(k 8 18 0x9b94254447828e63a5628ea49610ee58c22d53035aa6a785bd3713e4fd3b2b629628a95966688668bd1462cd190a30d62cc23d4b1ca948a58a787d2542f4a315206b5449b8a32d4e30a88a3464324cd2961424c819295a32c889bb021daa48334519634a4ad94b58428c4dc4dc9998e2cca59924a466a8256823c9da824fc50473296514133585534a42824ec998a9a52ba8a08fa584aa851cab06d2dc23d450a94a45a99a126224a30c72664ad3d07d52c4aca29613165bc9b93f2b6a8823d3b2a64a44a4a312952cb33442d228cd68c75c46296128264454cc9464cb))
(br 86
(k 6 23 0x11930430409332c9b8b317651c8c96b2f21e4b194530432d33584668db50476824cc795228e4fa5219a2969496e232508c9)
(br 101
(k 8 20 0x133464990728d58bb2dc24c9f0b517d532fa948499821a258ca50a4a9e574bb815d5c52153ca084cd8b5d44a4cd54cb797f1535cc9e8c5ac608f4cdcb0b54fd471630b551d5b0bb0b296a575470bb50463c252aa8ea53cd11caa58d38908a0a92126266479a204f11e28d8f2a44a54752c4849f068a9eada3a0992769084f890a7e5bcaa84487286094f27c9fa42023c9f484274cd1314fc99465472f4264274ae851c892a25e875594d108c93123c52d453241472662f44f8bb14b0826295226ea7854a7e155264d148464a3a0a3956688c12f27689e8e51210990c924d534643253b05f553484c896127627654d7510a13b5753d0bd31cc113119253c908c752c474648908992de2422154f2c228ec593714516a28d3154c23c5549eb1e2e62f82f53727d33044ae2638b793329e2664f9563164dc67d554ecd15056b)
(k 7 14 0x1412beb598b2960a4b329094153cad8a5a8e137176296b9a82326b28a52b6a98a4854cbf95553d410a091953ca59452fea385594f2d654d3315304ca965251d4dc8f0d595b2a6a79192be544a493f28a3229e97f0bb504e3)))))))
(br 155
(k 8 21 0x6085a8a538c3b5513025c43053128214294851d4b484304949212ce38c6293115632ca90e50d14c4d799d2ce4a46294156c2c65087d26256cb38c51828ca5e18248427258ced0a90ed4bd2123a17a53460854a5e8c91e1253b48e8df182c5830c608bd23a2d48f16e6884c84852f4648e9812e2232929690994a4464ad16e37c9c9420ab2a22b432c2a48f1a2609da51c8e854a52252509713025a4272689511022dc6f94b5249e921554629674ac6493b)
(br 157
(k 8 26 0x262484a89410a5304bf98b1923440648a11023048e98e999d24846888353c4d897ab605b9492425a450a3a4e45a84491d2a48c8d131c3049d1320b554c63ab2102a2854c33d992b4bd98b2fa31431cb509519ea28679820831a2638c10c354ca10cf26c4b89f152648bb05b9211824e88f2325249c931142344648ac8d154ca517a0a898622c5a91d18b5f44fcb73a429e74a6208d2d52105aa42284629312642b5191762f4688a94a52b09d2664ac9494e2ac598e3)
(br 149
(br 113
(k 5 8 0x12f12f2d4484cb079159174358872be142a58a5899484c1)
(br 118
(k 7 19 0xa89772be5249c88c92513a4c97a30c428ab28a31c5a84a55114d25e52c5a942568cb12f252988548994842f44f89294232c524a51521526381a9532ac29c853442a410657cbd8a708317aa28b513297896aea15331d4b0a713a66a7251c28a51d7d0ab62c32cc7484514638872965654915f28a51c558c74c4c1)
(br 94
(k 1 0 0x0)
(br 148
(k 7 22 0x4195a52453c57897132334658468692fa2646492a26d3113a11a3882b4c9126334a10af19226c4c8c30ad284be89d0a126622c9c99a40861822cad13f3354f0ad18e5796e13229e5693e18e27ca7845a92544658510e26285695115b2041264a9513344e8710ad284ab14d03391a534c68e218e5084e92a5a86185949529254cb5266285213a4548d1)
(br 142
(k 6 18 0x628c31963042545acac84096e568c997d116628af2420855643497115a5a4a108f0c3266418cb2a4c713d0b88a79424bd4b2f25ac33d3f27a2644fca7a6612ac5ab215f4cc9ea424e9d22d4648d1)
(k 8 26 0x748204c91894c43a8c12a24854511a2742a24e874a424c4608d1192528192568cd1522d4609252a22ac4689d14a484e91bec580751426193308f2bc184a8a4a07123cb53a4c919663853c6385b8a11dc4189b09b18e4784c89b33c53d2d15e748cb27204489d0a39529095b0d629e458cf5944f8813a4a502b651d69102324c0a9e5b4539890a39924c4a2aba5e460b264cc284a38c10cb46490aea19292833ce929e5e4929a72fe58d6715b2665c4a8ad625a9c88d56468aa606184cc95304a78710c311621ca11511d4498af08f2d42552d31c54c30c9288b11e51c9faa228e53d710a7ae2558284a94e4a491a16e2b5450a91535446094a748d1132a685f4a5919564a885a94a4e498874a4214d16a204ac931234c717151454cc10564568508af20c23cb531c4083fa620952b4988af514e917128a9c8638ad2f65b466a322cc549923452f))))))
(br 173
(k 7 22 0x608a318e29c2726881f555142608a9a3229cb89862ac67c4c4d132c59dc708113a4a56315e3952f032c755545393938c2f2568e915314b5e450963344649711561293a464a6651c718e553c15a46428d530c732c748c91391963a4648b717c3048c8c929c57a5e25e949451c662ca7a7e1dc4cc8306395329618271854d1929638c50a7218e3953114f4a4648d115e9796625231c6894b15623a718c924a4f49b)
(br 159
(k 7 22 0x4399625c5b8c315e196458304cb0d6484749290e95cc3a464a4aa5867cb18b732c830a107d142b9a660a3982324730be6bc52c8cac64cc57966196b3a5e092a962bcb19452ce4cd2f29c17a3a91d38c0814c499a5e59c719495ac5d89b1bb53c6d98b)
(br 151
(br 181
(k 7 19 0x5153918667cb697d2a6aa899ac654458c2849b23a2d4e31391472a6998a0afa38d190c153c728c98a133e58c4d8c74c41454e4b197929e768a2a625c4a891d3444cd2113113928a27298982284b98728b0a72a785e9212a422ce324aa58c9)
(br 85
(k 5 14 0x5aa9e748729524cc6088f0be26c254a717a344598e3)
(k 8 22 0xa785695513906b1caa79a229e39529179484628c91d227229d310ad1823a5250e523d4b106012d3928e2b4459822a4bf860ae64a464a96344b303049c966aa9c61862d8b1ace17a2641daa99671122a64c9714e4728294e9484a0929072a9658ca90a694129e4c97318e2a460a323242f4518e523a324d10a50832f45a9c61660bd14a306a088b1662644998222494aaa324549210a097a6885e8c5152324609414643052527a99996155262284a38ad1d21529488f2e248472a96196b38a78b0a325048e9391821a2305552ba15a2f4cb11d2aa5f52105f27251ca093d0bd15a658c959c57a660bd15a11930c28494a9e17c9eaf666c5795f4cc8304a54f5ec10e608c91a2a58af2cc395631c63d8a58184509c6504988a58e34a4648d13765c490aaa1c6b397b063859af65c54d19217b3b53917351cb79672828c87194b1a22a456996153344748c716632471a4a4f49b)))
(k 5 12 0x196294a68b3847422d29196a794d23c32d4714b57cc7106484484a7)))))))))))
(br 147
(k 8 26 0x7d24419248a4a26449456cc12768e8ed17258c26622ca312d1729291b145264274a109d29424a15e519724380d64a99e4fcce97910611c2546794212a598458b2a562ac8f304256a88f2146548ed5d41754cc76ab60992f45b9510ba1232cca8883304264d7b2222456c54936136324ed5742cc69c92982968132132a1aba5443248ea66ad99d356284359412e44b44c933133544768bd4ec1828e8bd2ac3b451cc1276524a88bc9328da5e12b23c5593f031e5e91e4fc3e93a24c4acaf15630a2ccb9494256928ae88924648a86132b182e57128c2ae958b92dc05c9364cd5d2a23059b276978a19252ec76a422562ec2b655c908c913218e4daba97854a9a28e8d98a36c728ad1d233519)
(br 140
(br 141
(br 143
(k 1 0 0x0)
(br 113
(br 100
(k 7 17 0x9284aa5a3b4ae82547f12d182ac8a91671522449f16712ac88a6a7e0956557512c59c4cd6f13c27c544ed2fe1a82dc9517f3045d0b790e358968b798209129c1c4a91dab385393b54429d751844945397225a0ba9289297a29ca314907d6cc1f49b33e29a76863a664c41527696f4ed2f)
(k 8 18 0xa517613213321c9f8952ec5085194e4e899a560eaaa825ea3aba2e8518a28aea424cada0a12144ca9a2562445d947085146539434b4244b089fa429284f87111e2425d8a32de1122445d8de2564e85496f2ba22859d330f213a398484735745942b12a5bc21ca9146152979321121524cd6531a0892a44f1f42444bc4ac48aa2549da0af2ca2ed2114757451a4a5e81e4bd17211e1f4484ae932124ba94d2a44cc8512154424220c97932214a88a12564e8ae85d13a256ba88515d264a68c26285189790625e67c51849a8e4ec5b83b90e538418b210e5dc20d3b4cc5dc908a384fd5d4bc4eca31d4439320fa2643c89f94612e5752114910e0e6cf93b4bc1f4574a75fc9115949427e14eb392a17a2dd2107f21cbb0991252f44fc92a9a29a2652f4acc1))
(k 1 0 0x0)))
(br 145
(k 8 24 0x1472f25ac5b86299604d92b4bce309b32c2dc9d12e2ae5d84c98a33cbd0bd4e453ca30cb051a722a4b59571962423c89d2f44e44e45e91d15e53ca32d6484ab8cb2e451d451214bd330a9294054a8a4d451d572f43e871a8628d210cb5749ca7e13b1322822ccbd4e4ad09093211e2849084dd2125e6297a2cc9485093a1592f45195a1322f494a562b22b417b47d2f15d5649089099112a9597a25e4ac6289f85baba59a3a4a4b937c028c8f081152598449860ea3c83a90a9c8a136c4a96b24232d3325e274ed04a95909d17612e2f2398bb4fc4793716151d2108715b4ecb3ade7182564384b28e474e34bc6791f1464e4c113b28a182ae8ad1464e4c91d209ba5623c5c9be17a9989d0b885e89f2845c9be58c9996712a9495329226e2f471a424d4768c9152668e5)
(k 8 29 0x2a52f2f53319a32c56921272768c51d22e46082cd3f0db2d24bc59a661b4a884893a5144d817c4e5330da5c4b289ca8e286949b62044ccb313327e0850754cc539b65452d1752749ca3a286a086fab212a978c702fa97943316a895937c4bd331325042864744bd2b2c26f95312b51c9a93f282ae89d92951436d392f4b90db14d14636c22c95a5e564bd1391be569421472649c83d09a1b49792d04c8894ec3f8751065544ecbb1b604fcb925e6fafa9596326a26a999532f43e89d2829088e8bd13b2e25692909ca5a5b861a9a264a912905c9432765bcbd26e979352820bd15b4e44c95336cb2a660b337d5901365c8a72566fa8e4e49a92f2a65052131426425521151099224224a11475642246b0a14a4678752f4cd1ca2727685482f660d43193286ad95a28659a5a648e91828f8a5)))
(br 141
(br 104
(k 1 0 0x0)
(br 156
(k 1 0 0x0)
(br 116
(k 1 0 0x0)
(br 79
(k 1 0 0x0)
(br 99
(k 1 0 0x0)
(br 144
(k 8 24 0x12a4a402084f314730732dca708e48c0b71cca70932bc6111f1bca90629524c86299618a2a42849d1322dc5797a0813144f44c8399525389fa660f22b24a82f95228e62a3e1be919826a827447cb59524a4bc891a661dc265251be23e1529886b0fa1524c94e2f44cccb354718ed0a90a9264a48548f2234c5112284bb16a2522660a1204558692e24a42c86d0ee3a8950cd26447d250c52f46f93b186a3835424d5f0c62ac4a85595230d470cd1be30d2925e2f52b0c78df023849897164af0fe28e9f95f23e4ed3309fa8e928c30d64a9530951dc4cc91952284bb0a38bd314948df1765949e8e31864cd1d16a554b9)
(br 81
(k 1 0 0x0)
(br 151
(k 1 0 0x0)
(br 148
(k 8 29 0x256495352545146f8c315a544bd2e4aa84d525132648509512a43344aa6213319a2dca909b2b4928c31da3145a8669922642a44a942192284870ba1ac2a44a8f22f4142544b89525caea1521524b4950df1422a4d099a18428a4a854cc93343ca62d685489889559c0a74c4a933432a324cd12a174359220872a4a10c93024c4792a6142254a8823e4aaa2284d08bd152b38712e59f05492a262152488549921525c8bd2a2668548f2c884cca883369f94e5c4cd131264b39521525c8bd0a91e5830669332a428854aa22643b8509721510cd2a254877354648b5184262544a91422d4710a12f5590284a90ee1843699a2e4968710a92545aa7a5844094b)
(k 7 19 0x21c5d88911d3148f9232665485d0d61e5310474c14c4772c213d23a4ec3ca625848108e9924f4628790d6a48bd05393d2a648c3544d53d2762645498256c24460a3e1825e9331da989611311924f41aa9883f9921929f89f9525845797627549254324b9))))))))))
(br 114
(k 1 0 0x0)
(br 111
(k 8 26 0x4a412a26a31a4a97615c4085d8c2153156a38fe1765389118a28e3152b0b34a5212e444816951c59a426a845a522425e94529a2528f93b264052d472e4aa94325628ea985c9224a5211126a8bd29a4ed5113325253ca99552964ad4925e4941510cf2560f24897a584b910222c4f9494a499923053c2cccf26e32ca1a464bc48d2b133122594a714754426c9d92a28e2f2919764a4b94851d1295040a325e4d4668474a325e2ec9e9668f88e88f8c52f49788fa7e3349e98148cb389b8d5484a49532565c803d52c9189b24256d3f26a4ad1f25e9488b13e9c9310b905785794e2525c8cd0b92f451c62a3e102499aa23e29c5d9234d444a424e49d92f24a508e9)
(br 156
(br 142
(k 1 0 0x0)
(br 151
(k 1 0 0x0)
(br 143
(k 8 29 0xad0998995740489022eaba266cc95a1644e82e8af9231665693f314d6a822a43154d0ea51c24653429d2d24a284289729a9650ad0b9051a7ea78f62b6a6830cb9282918629669484e92d16e13a4a49929a1d4b295926a314d10c325a13356c9f8b7133534a295924a5c8c528e29a26668947264b291a18a29a5693b15615a599da0ad28c1564884e84e96651a760ab13a488b912c4ec5f26e31c11e3598611e5489aa9e5e8d536c9e8cd1d21b611a4fcb493118a9d86a8d116a9487d27a3341692244ecb32626d86aa564ccbd028cbd4ec4ecd12ba4d41b6949350faa18b526c17a35499ac2664b89591324dc94aee286574949311aa31c5754514b4dd4713130c528ed28290963)
(k 7 26 0x4d4948d507f1aa6284eaca26e1fc6197a18aae89a91e14323d470d52529e93306548f4dca296d32e1fc28e47a860febf8cb2cec78264bd26a354628b513a1b63f97128a578e305318a4fa423b46796f48c3e92519a2b4a692d))))
(br 144
(br 79
(k 4 7 0x1250a72862cd23344768a1)
(br 153
(br 142
(k 1 0 0x0)
(br 149
(k 7 24 0x5999e4fc32a2ba2965c85099a678e918b3045e84991ea385f10e58c2ba67a8228e4c4505594fd6515209d25c5e8a91553352905e8bab2a3a5470f20791d25a5472842f4498bb5041e5890e9093564408910bb9662f4a12c617c3a46f11e4fc2e541594d38aa8e94a46f4d39533045d1ad03705d90629caf0a74fd4718723c2f8d690e35ab1af60238a712c59a8217ccf829cb9174b197b47c58ccb354a795f)
(k 8 27 0x2aa4bca785c8bd126314598f61820a92922cdc70c13169baaa2f48b04a8b2a82b19351634a416667aaa1fc304a71264184bc22d4f29c578c51ac122aa8bd0a72cc4a8b90c52a4ab019cab53cb593f2c60cf2cc6287525233406e508912f4654478bd25e4fca90c12ac8b01e1560cd22cc107f19e5e92913731474859972258bba960cf0d6a58bd1d22ac2aca92bd47135126122628a732c6d93b13127e2ba9a8d5336634528ed1225949794110658caaa3e06912a03611ca92820a526a2caa09252543e8a70b29322995e04a95e23816433897254b963c918549550a915e12e172164af2aac596107e2f4cda8e15e918ab27e1522f84a4559729aa9e1524fc2a4af24458462d3529e48c5c9820a095e5c8fe05c8820a63a9312545588d12227430436923264458bd33c12c2bc3f8971845c8cf05f22c3e86b14e749aa09a92a2ac5e8a93544e89926e8f95327657cbb)))
(br 142
(br 113
(k 1 0 0x0)
(br 157
(k 2 3 0x176a193f)
(br 145
(k 7 22 0xc30753454314e4ac55d3714b06085284a96626ccf15e32c1426797aa3860b4228ebc8a08a72e432c608cf60d5d0a715e32c5b9491d2c08a7830547132538791d22e4970598ea54864c2e4af51c6797629e5fcce8a786087f65cc6ac6282ba97918b5ec52d8718758453c29caf176b5a7a6a829c4f54f0af5ac679410b9574ac85487914f26453ca0ad26a42a579172a39aa1526598a26eb28ed)
(br 165
(k 8 22 0x14719e574c394f0b91410cb2a45ca8e59853943131286d1aa227ae581ed9f14e28267b6e18c2d25cd475ec5048b0c528e60c2e4548aca8e5247494e1f44ca5e36cd518e13127a0b4976a88b8a7a2f54f0ac8a7b7e37826cb929cc513d1f429c990a718a2d69eb462a218a4f4409992e66356b6545ccb58c561c2e5413542e54719e31d3f05ca8e33c4bc990cf294c78af0a153c60855b062aa9e8978c4959196a79475ac5a8c31a29b86742bc978cf29c19e979162a237818a539915458d0fa26418a37a5ed8b574b4a8e14e5244c94161c504504af27e33d3d354a78578e91a253c528c119e9b8c74acb2929)
(k 8 22 0x1ccc785542658f1b65044d8a78db132344608ba2d5431162ad6306d89b50c4594761ccf82645485995636c2649b16aa1b260c22862ac7334e6441dc59a9e29e6d8a725ec18a395d2a24d451d2f0fa29c6d96928257d7b0bb25251c538db18e9f8544bb857a8e5fc58d5f34e2d45ed4f50c7699f32655c3553f14eb58a397b1b629e264a098f62c1b6a19562865ec6d8ab58c478a711626c50d6b0265433553f5cc6585ec94a8632ca78db0e69b824c4584fd3d0c526422d292a432cb5b260872641d4af2be17cbb04bad63e8cf0a909b32c10cbb04189b2a4218bb1cc15e5d8ba538948304c525c9e8a70c12ec67a822fa5accd97726e2bc2ee304cf09e336258730bdabe478bd95ea39a719614729d2f574d518e6052b)))))
(br 143
(br 157
(k 5 11 0x9b27e5e8ed132929772c216e3b429692946264b313711e988c5)
(br 177
(k 7 18 0xbd89b27e4ad7929c14b122334969472e45494e66c1d24aca70c2bda5e14527e95a5219e26c54854a523046f159027ab294325aa38732e4ac8bb2565fc4189589310694af21265658715d0b91663149b0b90bd26d790599362da5e4c81d54b2a65ed4f)
(br 165
(k 8 26 0xb7504ac9aa05c89b0c11c54103a8e60c625cb9152564a704882e8732e54112cd54ac13653aaa17227ad98bd2ec4bc04d9415f4c4aba6a96d2ce5a41a3574d997914e6aab266cc7a5614eaa8bb12b1762f58b141494b095367c2b25e824cb91562ec2e4c107d24a3c83a86d8b349436ca70a66243e85c942176244369410f24c85e4992a49b0610669725387d1226242e4990b930419c710bdab227a285412542e45d9892b21dc30467122928929b6132254a91ccd551c26d290be0912aa6a92b53c618ed)
(k 8 24 0x17228e26a1ccd52526d8aeb4a16636d3f01666d8a72aaae85ca822dca79aac081cc528c12d23f8672ac5ecbc95217a4945b94f33464c8b176a985fc316bca8e28e0b88e65c9552a62844ea8212f29d5d0fa62428e5047309b5749912f2a45cca0a52c98a3855936097a8e539676ccbbaf66a8e918653d2b0990db53c0d50dc978975741aa4c9552d2a78d11da5057b34e26a448b50409412561bcb91cc4d4bd8cd16a53c4b85da82bb8be97330a2f45a93728230436c4985c95f29e0ee5da822242eca50f6c996919e31d8b0549a20db5ccac9552d24ad4f05ba524c8ed16a9f8c350c04fcb95045485494e55459c59d5d2f64c85757b564554a0a526a8e94ac9a8bda5e30cc193729e17aa9b3e15d2526d96713553c1b69a93d2ce594af9595ec2ad4125e13f5f4b898d19a5a4b693d2ba50c5049f94a5dc2ee654d515d25c669812da31cbe93157c504bd06d9aa545292aa3b4a7a5651d87))))
(br 157
(k 3 6 0x2865fd2317a27e518c5)
(br 113
(k 1 0 0x0)
(br 118
(k 1 0 0x0)
(br 145
(k 8 23 0xba9722ed4f26e5ecc794b0b704e91e26e53a9e63c28c7f55c0a38ea6355d654c19872f21725e85d8a70c116e2e45da8261d3d0a70498ea05e92aa59931965d89e13a36c50cbb196a3a9e0ea28a5d89117236d290bb0bd25232c5d8a91721729ea9e2f85394f06093a13aa783a94e9e85989316e94836d4f1524ac458be1162749b23c2c626ca78ea4ad2f00e64792a14b1244a88b29c294bb3044d84d8992f41e4b304a976334538b34a42c612251c9926c4982649b0c29584c9762565985da9e166244a72e4cf3540a793233c948a1a821ac950679364085c94e1f4176a089d14e5981fccf14e509aa1765285391e02ccb91bc3e9aa2649797a1aa518264b91425b8b514326e53cd12bc0a526460860b0615e244cf03994e2bc508ea17a2cd290c12ec2ba3a88d1224a425c4897a14e6d84b932166968bb2e429e3a857976244a9354c514f1a229c14e5bac23153f)
(br 148
(k 7 19 0x2c64fc5557304f4aa8338cf22d4f27ea986f17929c2ad411412f64d845ac619a274cb51c5d8c09b60de284548e90b90a136c668810952a4564b3264618d116a32d4309515212236c5541cca72a413f6dca917a2853d5e414e548b712a6682ec5252f19ebc9160b925d411d230c5a8d129e9582f43345b9161842a4a754c5d8db25650c5a8c31a29b94b)
(br 151
(k 8 17 0x14b5f45585485983a9524b5790aaaa6a4b2a56425a2ac73073264b28cb29e565710813a429e548a097228e2e45652b0205412e4aa8911471e454ca91b41d42e4790b25542e4a11755d0a71f428e5e91a28e9698a1371642f2284a49832b2152958ab51ca71d24e85994750c166b18bd8be9725043ca56524aa8e915912d13a598ac8538aa2cd5d15925458ca5a822b2a78bd97a07352d250c12b25248b51c20c1163354713a2d6419420da14e6688b0612752b06113222c910a09420ba458f21162ac538bd3042e464d47524504e9594cf)
(br 149
(k 8 18 0x678378af0b31b62e22ccaf29caf85789b23c5c48b0418470364c83484c972a599e0629529f95f0b92bc3e8cd19e27e2bc3e95f2ec2bca28c69454fc4fcaa8e962c55d310af2fe1bd770ab97b5f59f1964c82798b19f14e678a4aee23d935ac09929c5e95e15e0de5ec811662f4cf0bd8628a764ca9aee1bc4b873152458cb05095e3e839839932afaba0ac95e624a11765242847902e8792cc368479b62f4b912215962caf88f3052551c5949e8bd1373145384f54907933c28e6795f564c109d27aa88910afaca6445083055f4f42845d86133c578cb2642ba3985d0a393d2cc2046d31434e6285d4b4498bb13f254014cf067836174bd1965c8e9504d5)
(br 163
(br 165
(k 7 17 0x14e494a08748b90a11724d82047494e2ec6d8e63f83a89f81d4a91d22e42594e1725b85b966398bd13c366b59412bab18ae9415dc29c12cb917a0992a45589117a4fc4fce92ec2a4c50fa0bb2e5252bc1d42a62bcac9721c4c5048a7e538de18a4b49b859a4a1f4a08314991364e86f1162be5391e0cd2644e84d88112a5a426c691665c81bcb91323c84cb12172ac8d184b06b0a722c73156608528279725d82bd8b3a4cf)
(k 8 22 0xcf05799eb58142458fe6dc279ab0de07f29c45aae58c4998f0ab13624c8f0bc8369564c49299a13c539410c21362cc748810d63047305397f17a669812f6b584d86686e0ce39916678cb02cc6b33c33c930cf2bc73ca706758c65a9ea985e8a75cc1d4548a989b1964184d8ab29c6295f07b1561166099e4e85585045599e315bd05598f33d7b05c8f6a789e8faa184c8b38b39d215d50ca789d0f21ac9287d5ec5992a24414a2744b8b7254c107d1d23b8136a18b32bca90b32f44597606154c3997733e58c58d8f15353c599b60b5ad2a995929214e22c628cb2e658c6daf22ed3f))
(k 7 15 0x7327a1512e4544953265d9552922a26283a55129e9b8cb0bb122a593f0bd27ab2a820db29c53c3144ea7e0b898aa8922a582b25053f13f594578cdaf23a54b14f0b889e3a53f0beb589f9b65d83f89e976a1854448a6e594a997933d35)))))))))))))
(br 142
(k 8 25 0x28423d1f2f29195b1665c8d1286ae92b03d94d2c24c44b8b32f65496b2ae0b95752315b494ad0324912d255ca1a824bc9885d92b1521768f9d24a42b652c9593f0ab0ea17230c7b01d42faba4ad4d1294fc5595a17259a8607b27e5bd4314e5ecb71da28662a3e5acab9b605186d15615d28d4d47c99a866893b0274ad0a92dcdb2ea304ac8a59324c40ad36ca5935122304408b727e3456f10e52428c6a8811a24c5610e6564c9065ca7a3e146146618a0a9e4fd4311f4cc538a78aba8212a0de29c850752a54d11f30cb736c688c12b2524b925e116748e348d2d05dd3314d0a6ab64cd2d2ea0db4b54b1432f4afaba33e344b1959282b883da4a4c49aa3e304a382ba6496b0c95046d8d118e968e34ac9d863a7e60c9e92f252a88b5)
(br 145
(br 90
(k 1 0 0x0)
(br 159
(k 4 10 0x16e2cc5da86494648534b924a568ed1433152d)
(br 165
(k 8 25 0x494a29352522824d4958e913d5842ccb795d27a9880a326c618bb29ea182e4c92f65f4a08ed494db0a19b6548628b917632491166514989591821aa95a3e1435ec9999f3452d0b89332b21aa49494a822849ea3e5245495728a25a60896a6a3a49d0e913d4c4cd0524c128e3a53324a36ca982f6146a68ed36c4959f14d4cd2d2b24f44b531282304a2a3e19266899a6ac080e2304c919a4d54917a33ca69252ba5144b4e9054d4d14d4a4b186daaa4ac50d712625b4aca5a4f4608cd28a8fb1a0b325696824a2b4a78c336ca985ca662a4ac9311da9698d47c4c4cd0b95144c4c15d4304a48e91a21d29a8e325227569)
(br 174
(k 7 25 0x549432b429a568d11924ca5a554ac8ed17a0ad4b45e83689d2e49b879494264b71aa6d92f27a8f81922e499a9a4946a8bd47c5088112d2444b4d12e24f4b49592824bd3512d4c44c4c12ae097a5a608608a93245e9250f236d490a925666945)
(k 8 23 0xa288fa6228a94860b3219a3a4458c11b6488524c16c4324748d16944e8a28cd0cd4a4a906694912a4bca91664f49291f1823a498b1a15217a6693d24aba81529a8bd4a42ccc924a4f433d3114f5244d4e923eb487489a9524ac1364ac5da924d4628e9324182a09660cd5249a9721522cc9ea6229e2925844d533254bc8b328294815a3a85bc6d0ad2a42342b4c92e439a9a08d534b71715ec504a685c95a06ebd8ed26423d3318111a3244cd6105c8bb215530bb2752536c13230ca08c9899152a684caf62de5a418653ca32f6a19923b4629b60922cc5b9a294864a623349e92f141304ac8549d28fa5a13d5043249891f098a923048f8969926692f0f23a4a904a8a49925ec94a5a1e4979662525e82f4cb166a98db1a24d563)))))
(br 148
(k 8 30 0x6db3e3445989729631d6f143053d4d36d5b14352c5bca5b3ea286d8e95ed2d015a6d8b8a86a2a5a4dcbd9872de2a5b1050d2d56ca994b26e2f47493d6942b654d2d2de166a58519524dd99053c29e6495a5c4b698516e5843d9b65ec74a5a51c9bb1a06d54ca585e49a8ed282969672b24f5431d24dd8102b4db15b2a6bda5aba8076a862dd4d2f62cd2d36c9e94b5a43c82b66da5a4e9632ae04c89b1a23142f8ed50c6a8344db56cb18e947d3f0c0a66284989431d23025e8a93340cd192999454d49f95b28258ca1953116a885ca564ec978b5)
(br 152
(k 6 20 0x574a29aa30c64a825849294d1a257ca88cd1da2a51f147092a821522cc504c1354768959d21774cd592c629aa9a3e3452d0a94ec9a92f)
(br 149
(k 7 25 0x8f9452e25a4ac95127a2d43c8cd51c7681332b256844b3ea68d532625cb195736c4393d2d2334a5a6a4fc608bb83254b033c4c982296649432f25a4950569b6a684cc955651f4b43c86090e0d54b53d0b38bd156999872d236c5b8cb2fe50cb594b4d45a8cd504505491a23a49d92f)
(k 8 33 0x2fa56d1f2a251c0768c752d4d2ea57cbd8a6a8628c5b96136cb19332d654cac93b4b4172142999710e22444ecac971344a88bd494768c15147481332e429ea69713249d8bd12d15328633e2f22a41b52d53d33091174ac84792d1564fa9a0a99435344fa5a9f899966224ad1432dc6a92547c067cb097d1523254d2a657cd993b14d2cc9f94f2ced395a999932fe2dc6a937544db19a25a544e918252d351514bc33496a920a6818d4d1661a44e8912b40b328c28d4d50c990812dc29a5c84c9662b4b483d992929b61771432a21329695a6d8d12aa9981722052d0c257415a968da2f4db0f2274a893b4fc1aa649252b29a8e947c2cc9998213547d2f16a3354113514b28a4fc3086d0f2214668b514227d251d23453d)))))))))))))))))))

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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H1_R1.H3 := by
  intro c p hlo hhi w0 w1 w2 hr hb hs h3 h16
  have h1 : 106 ≤ p := hlo
  have h2 : p ≤ 106 := hhi
  have hc : p = 105 + 1 := by omega
  subst hc
  exact one_case (by decide) closed105 (fact_or (redAt hr) (redAt w2)) (fact_or (fact_or (blueAt hb) (blueAt w0)) (blueAt w1)) hs h3 h16

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H1_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H1_R1.H3 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H1_R1_H3.result
