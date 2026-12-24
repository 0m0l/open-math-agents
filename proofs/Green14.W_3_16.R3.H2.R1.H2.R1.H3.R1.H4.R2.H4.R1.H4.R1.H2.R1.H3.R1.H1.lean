import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R2.H4.R1.H4.R1.H2.R1.H3.R1.H1`: the innermost unequal reflection pair
is p = 107, the pairs inside p are folded, and 3 more cell(s) are fixed.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
The reflection step (`foldM`) reverses every lane.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H2_R1_H3_R1_H1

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
theorem closed106 : ClosedState 107 238 ((Nat.lor (Nat.shiftLeft 1 106) (Nat.shiftLeft 1 114)), (Nat.lor (Nat.lor (Nat.shiftLeft 1 131) (Nat.shiftLeft 1 116)) (Nat.shiftLeft 1 118))) :=
(br 104
(br 134
(br 133
(br 100
(br 136
(k 5 9 0x1cc9f889ab608d32c2864589324e5386392944ca794a0fa09e1061fca72da528459291462ec890555c4c3)
(br 144
(k 7 13 0x898398538538e66184896f093184cb0c31969c865a4e528b4853a9e56c5c92755418e4ac5786191644ca511e37c5b8bb5dc1d49482e41bcc332c29d5b226af89d8cb11e1869692719b2be898b4b122d85d8c320c0fd554fc0c34a431c508af44d692fa49c9d85d5a32d649ca7a7a59515)
(k 8 19 0x4ac0fab7a262a4a78df1962dc46c4dca19134b465853a7a61814eb48932ec24c8b14a27632ca31625c89f8a549c44c3e8c716e46c7b13b2264ac2946f8cb26e53c61ab64bc8b9272bc604ca82beadaf29d8b489d96e30cb912b27614e63ada2d252d63063ada55db90c36b42b665896986b882a69695e4fca7a2615ec4a2a12f146528b493f12713f4dca1852a269689b9434ecc311e1860ee31c30c8b50cab8a311e5789689313f1dc3e8af2ec52cb717715d0a530d3f048ab22956926e658528f616967455ca78a18a9112244bd92727e618fe08b2bc50cc3276c38a78b92be684cc8a794a352b199124e978528c357450c32cb96140bb61d570a60c755c7f5e452caf969186ba8594a793b2457103fb2a0af44d2d2e25d53945529)))
(br 90
(k 8 19 0x29a33c938a72bc24cb90c12de8995f0cf15e9b8579ae16e33c55ca527e9d83787b13725e529961964dc938b48cf44c33cd70cfa26a1a5a2520df27eac97225a2529d9365349e91726614e19e9da56176929630bb276a78a68c10b932c5285299e9389d89d95d4a4308df12949c5c95e1374a454d2d35d510cb049a4e5289399e1ec8993b0aca76544b48bb1be226948d74b44bc36836a5a5c8c14840cf564b49134942b6bc89f95b19e19e52a265c49382953713b26c37c658a508733d135642c4af4b429449cb714326e6394f14f44c4ecbb1272266785289799633caf4a511)
(br 150
(k 8 22 0x276b6981342594b885f539584295510678fe5ed270a96a44885b8d216233c489a91be49c891512649082bc93ab60832264bc9c9572bc5199e1529f8519122b65381329f85734215a67a262ee5798e1461465796eac89e8cb09a31c44ad20519522f86d063294194cf0cf26c27856856c9caf218e948892941392525b8cb2944489933c4aca90a715a5cc57ca908520ca586793614e4c93730c33cbb4ec48426427e9b94b13694ab254432c7b244272528cf11626c4ac931121865da4e0890a32a5391421862769f95f1be285110c32b2908538ac93621cb89762ca19e574b88678f69495a8991a2722a4588569392b622426cb11768982c5134842729f85099e93891091196418f22e42a24489b99e6b8ad831d390af5c4b2a7649c4c9610af5a515)
(k 6 17 0x9d9822423054d0c12769391b25e33c4489da520cf10694a7a27204189b4e4a12d244c9d99e12718e508899274e45cab224e2b4cb17630ca6860a529b8939132762aa6596544427a132579825649395b29a2854b))))
(br 101
(br 139
(br 137
(k 5 10 0xdf97e52a5217225ab48a94c44c85a8f22625085f8a127a49ca1a7214a4c417c9492214a49c870a74fcc9)
(br 147
(k 6 12 0xbf09116a17e99a524c4508791324e433a2954b22a296889313242d64a49f92f2445ed612222a2368b52624e52d)
(k 8 19 0x14a136172a696b2eaa88678f22345e4a089ea9a548c910f16a284488c30af3244d81b4971365c8792dc4b4505792e22d64c88a91b24a53414c3497e21eb5972332a38c95b4324a697550c5044fcc915211527ea090f1322866497215443c690b95c5890a08ad94a5483a9432a226c990811e56114109fa5a11a2845b97e1385092d0f4504a90a311a648a58c92aa4b4531154bca1a7219214abc8a9a7224a3aa222521412864ad290b72e49c97e2842441228aa865844ec30a5849113320c478ea0ea4084b91a2e44cc6b0972d45d96e6484e457d332364ecbf1691151764cd412e49b14d12f63c0ea5789711e2f24681bc6b13329c91091584584bb986649521420a5324a900e4c922221d79186468548b216e5c8439362769c9514b42a44ec4ecb72aeb985494630c192b088d4cc14a54a360e65848dabe2ca10a998c7a76a88a388a86f0b216eb099211a23ca92a25954343d31)))
(br 136
(k 8 22 0x31a25d5b0bf0ea67825c5f936bc89789b99e234aca5226652d3f0b8892164508bf26e504ac8a199225a4e59312933cc38269290273257927e2f2ad8c69521555746929433ca38a32be09b28426d3714a4b42bc5b97e0f664a660af4dc3a96319254c9da861364985a8a53422a426c6f0fe1526786146c16452c69192438578a5ada5ec9f91b28697a620af0930d2324b50b52a4a50594a53243c9391b41524987f2a614a29c874fc14e5a9210da4dc57c4385b16e1cd4b0a546c0ea57a864b85a9432362769b93333d270548d22764a44a4a90a518c4399220456896899a5212e2944eca91466491a0612344d8a71022bcbf30c09b1ed3b0fe24e4386913b0a93242d4930874dc4ed2d05a8f65fa62152618638af07b05f8c924d5f26e348648bf30c2bc61b0e11a5c4872940c2578a91262fc21cb533d13)
(br 148
(br 137
(k 6 14 0xbe6494b26e0af51c3f8bf1ec9688f82fc8d5c4a5087454878b882be468649524dc7b31250c43a624b41fd154ec1222765297e15f0f6264911462bc244a932408d4c4a922a8798611a28c4989b0a510a5f8a38bf43ccf)
(br 157
(k 8 19 0x8d19e27a12e4bc9f8e26ec9097908d25e9b9334b49880ae9b92ea0867830c5787f4b49094125c6512f08d1614b49752c12f25c5b9594b4830a39865cc5b861aaa28c25c4bca50a533c2a5312ae4685652d1595541dd5f0c36242954120c33c1164b9862c29f9151950f02e252af22e2b1aee12223e4ac928512345ca7e16e2e2528f6282295311474541a4cf2fc16e21d31133146a396b0b90bf4c49089b24c288a089896e256a395917c24e4b92f10e0fe3489896e1ed3f0c28b715d4c443a5e2ee09a9e9855c41a5931854fca503888711a52850d5525a4dd270fe6796a0518a94fcc315e15e3e823e9f86196e50c21d2725c91097af62bc59caf9375d42a5b12869882d44c92e28c4c53f04992e5b9721261c43b9850549270e24989994e28657a5e24e2bc870b51eca514308315e488489862e44c8a52e22ce4dd27454c9)
(k 8 18 0x979370b743c9684992f16ea5822c8792d25c2f8a594a534678a59654dc04bd7b59492a6ea18b88a525e33d3307f12e5450f052a1e8fac616509b296b192d23e9b90f16e6259514121e25ca595905b9333252f2a647c96aee618286388ac92f324999860a556467a1e4b45f8b52bc504455372e2544ce9571731861060a08b6324b730cb1a1e25e21e6194727eaf9670579632a5371361ab26e9799d50d4b04fd9550cc997f2be55c2bea59574bd53052a1e296af95307b50443ccf08d30c2d53703f84a498534a517252c2d55d15f08a33aa69261722d45b8fe14a6797e11a2a45299299824c43c5f96e54c6908d33c2dc2965b96a97897851d7b5a48785b8a66485745fd0f4bd414ad3109b9860af30c9ba862fc1929786908d13f4b44bcc904125a2bd1552c52d372442dc6495516b4dc7f12f2e690829425c910be4983287f18cb512f0a516e5a84994d2aa5fa6625a04f6bcb533d27)))
(k 8 17 0x2861d4b280eea1937504b89690a1a1e2be8dab221e5eca1aee3425948aada4b4c315914343d610a190f23661a420aca1e4b4c314d2dc4cd212bc21e2c2afaca4dca693915250c9e82bc2a4b72be1525c85c9320972e47f594161594b699247c9b90f12d50cc305287f16ebb83fab612ea685499e9e850c4198612e324b91421065b8324b72bc9ca2aa0a762be554a5857d21585270879155cc1412d4a911a2e65fcc946c58d6909fa82106878a34aca993708796522a9d96914146ca983a8a927651c649534dd6d0ab95b324a089b93b08b324879651d4a993d57c25c5c891126152618419a12c62a8578c61691525c50f26e2da294c94541444891a152694234b522a4e45c8c2a58548549921922a4b71a3276075325411696545a4cf45443cb916932aac8a0810d0f2e26488a9425353d06f2c65a860d0f32a9f9210c952d4315b052c755c4a693d2ca50cc949d31))))
(br 97
(br 136
(k 8 23 0xa909b8b48a95b4539412949c92e14a4483f8710922bc998ca0a23e81a45486525c2a47116e224c487d17e4180730fe27c135411c54324e0fe1063692e22ca502a92950c1768993b0da06493a5a4484b88225a2244b8af12d28c690a9052dc92ba448a950d3103f95e21c1fc9317e27ca08bb1f4294309313425e41c8895b44a4b732420c8103484485b94b4a40d24d9392da2dca1a5a5f8a92943294102244a47f0a21bc978832b6969212964c4a52821944d21418e2dc4596d4b44b8590bf1a4a082624b92116d31c1694e5ec29d270be12e12e9d85f22620ca512722c4ccbf1290e25b9922520a722489ada059294bf0fa1a4a312d26c4dc438bb8a50d23f8359464a4b180f69494e648972a48d04a4528948d24b94127227e46ca59332a425d2709728646a6e6089d8a18832f211a4a57b4b4ad)
(br 139
(k 8 14 0x9d85ca8254494939063cb92042722351b2944a4b729c99846d4f04b90a2c64ec830b74c4a3a8623696a1e2728985042dd290d22348517d224b482353b1dc1a429ab29391390f48514146cb912914146c25d3911b0b651a5a14a2149495e5f84cd430a72729d85fac24a405ba662bd3b0fe5f8bb2b6a085fa268f8a593b13112f2b64cc505314eca713b44c4ec98ae61274ec8989da9e4bd2d0a5ac22762c296a825f85c89ca8616e998aaac644cafa3e2822ee18e634a5abe969270c74e51b031d1f52c9992d4a4c9)
(br 141
(k 6 16 0x57c2c664a425c4a094324e43c29e4c4b6a5e1411929b967226bd9890a74849c8b713649ca1a762fc1152b25055f0e22a46ba5e2be5b88aaf626c938bd8c91324f5212864c52d)
(br 148
(br 157
(k 8 17 0x2aa4b4494c484e17e9391307d28e44c5385c91322a33d2d2624981724ba5a28e5fb8a2c24b49795524a0ca9b8bf0dc91a98ab20acabe5443943c25e4dc390ad33c1ed512864185e49ba5a2e450c17b1fcb597150c538ca88d152978dc92d262ac84da8e9b92e21e898b18a884e60c1845c84492726e1b52d12250405eb58a2072468fe2864dc692fca513f0a743c5044b87b2624fc8a92d11a2f22f8b093320cbf24a5b85b85ba3e1312a4262d187b16e1225f87f2ce2e447c47d8b16d5f15f25ecb94e0a6235131a30aaa5a5d49caee2828a88aa264c54314309725e5387122a2e69fa4e2f61162a47f11a22aa19274dcc9)
(k 8 17 0x35c595370b72144d8538a08932e402b5ac9faca2dc5187b2945797e1362bca384294e0755ad1f0ac9410a20524896959426c3d8910b752d1f0632bcbf057a6e15e4b99d16e4fc5ed2f1264188f92512711f116b5a6e09129c4192626eac820c912dca391a0e224ebd8a707b47c63409abf93723e57a9617229cbb09795929c98899ae61dc5f853a4e17eb5831c9fa968f84197622c933254316114f27e33c59c4d8a8a3e2dc9711506b5dc9999225e3245d9062a69b88a8cf26e24ebb97ea18d72b2968458468a524c26d691a91162664e41ecbba86468b399e9689395e07b2fd1f143048a2a22424d4d14c1e849d2d0b5926a184d16524e57ae21431595dd4b27a51c9894d2d226253452abece852d271274b4468a303d29aafae618d52c5da3e6489289994a2beb594716b62457d1f43d13))
(k 8 24 0x8b2b6192908649214dd4323e4e52f012150d5b2f6578d74bc25c9323ea089786495e47ca0aa6143115324989372b247c9ca5ea588aa8e0a195f53cb6915112979272b251d2d1360974844b4cc86496d13705c94e878488528fe1225495f3251503b854a6e27e5392d57c8796d1ae192bd843c8519216429cc70ee2ba8fa860209922954305b57cb588d2da4cacaa08a084fca72da534c958425c664c91524cc6650f0976e53d12127a4dc9390f13d50d591122b612756cda94d16e2a4c914123e2dd154e52f05653702d8fe43c29cb732414b16c5494e4683248329e52c6b03f9923b8d74bc9984dcc9286909251364b53108f926a8a761725f913)))))
(br 93
(br 137
(k 7 14 0x9f866968b48c15f4d0a2e53445d47059d2d23e2bd1713124ca395b32414c45d312425a8a3a6e11a4a45f99e25a2f64dca912d5b4324968bf50d3b05493b13e2c52d09d89f4b4b50a913f2d43eaa651c5c53709f0f62e227c5f87d4c411a98a760732a53f0871261b43e95e648a589330421c5789b33d11)
(k 8 20 0x2724c426d4114316e494418538b74bc4d8791372343247d1372fc3982a52f21c5a8485370b54bc25c871375445497216b16e4dc6092f4a4b698131225e2e5712c25649c92149c15b2c25952d544b38c923e50c146aa9574e454cb3a961720579725f8b12044c8a916a1432bcc90b52dd4145d3b1290b949c8d84993633cd712918217e0af2b63e96d26c3053712921d3b19d5644a45949b28252d310564b725c22a548814c52f018cc145c2fd2d16a3664982249312e9789d893324b913109315933c9b1724a4d712118d545274ac26e51c9b16e47c9792127215235c9ca4e32447c50cad91f0a34dc4f8b699e3049b192127324498a713612e9689695a2a4af0e614326e4d860ada2d464890a4e5f84d84da6e2bc6356d1f45b4d74ed11))
(br 137
(br 139
(k 6 14 0x3049891114b5a49b0a597e2645c850a7249c28d5f15237d2d09b4a43045e44c494abe4d9390bf52c6f84d8bf29c548ad19e4684fd2d296624ba8a5a524c4b512d13b2fcc9)
(k 8 21 0x27c15e4d829e60a72484ac92d1372c428c9c95e6794b14e5082353b0469434ec892ca33c2345082783193f284bd99e1bc10a5093e2bc13133c8909a48433d39304589360f619e5186f08914a4f8b120c5643fa4e5f8508bf22c2f24844eca19692a62d8564b494a1e45083c982af97e1c44e5270bf2345492609f2fc438af14b14309d8d22355f2fc12d1a47f33c939262862fc8b15219e5196a18e18e4685f95e49c548468f621cc909689308d05291a4c48aa7613e146488b122d5f13b2566784692d49cbf15212728e4ec25a3f85f91a276a5845a4eaf92625a5496a0b5063cb52e6bd81ed5d2deaf9154ecc892b1161124f85aad2276678678aea2a5a52d2fc9b0a3a8616a968cf31c1fd0f0a585bc8d57ca38a5a4e498c73252909f15e56c4589b19233cdf))
(k 8 21 0x9c92d2ce4d85389c8a0946b697b08350c4e4b6b123244897e2ae09b2fc5b44d96e9687d29a43ca08c905496e4885194316e3244189131d3117109b16d09b4dcbf57c26c7d1435dca989c88909c96d5e4c10b55dc2d44f826d391125f88b8d232467c734c430426ca51f53b1520b54c42629689d96a325791312c4b71be058a6e0be5f8565730a94dd3b1792664c54f3220eaad87126c5a99e8882a5110bf4e5270b70b72942942fc63a6225c5a99e0e2938df0f64584d97105093613b16c2ce9daf237cbf12eb69912fe498538cf23e9784ec9690a1a43b811545d3b0d24b48f89312b12d45cc92dc29d5928c53d211be5c8a08bd85899e4d92725e22cd7))))))
(br 146
(br 133
(br 135
(k 6 11 0x2645c85c8a111a27451ad213244828e4f51553cb719e31c2b42a4af11129c2ce41a6e2861172bca753c968b39171432c68a8a18a33164dc4cc8b93759ccf32cc3)
(k 8 22 0x9b49c485132aa2dc2ce619130d6369430f64ec31c28ca917649c8911e1691512deac89133c2bd1118e06788128c28d591521463d8a711614933ccb12614333d1115f225134b409b0af5a453a5a22a54a2218e9c9490b122460a7609d936679330f65b9422e40458bb122554bd82452b24c50d4925a5c8ab8ee2deb384899e4183a8c356c1431dd5715e9b8a192b2223c8578c30af2dc4684699e1ac30c7911e4dab2284037906b397f15e5d8579422de1622964b4bb59c4b49c94b27a2beac8a5a225099e0ababe274518de1ac1224193933c50caf0f261a269184384b43489d2bc4a53715223c49c8b17628ccf0cf14b21d1307f18e0fe8993613b26c12933ca4a7652cad95e2ec7b09385bc9ba4e4ed4d0f614667859d2d44d591b426c939133044b40d228c32c751b54d0a256c578931825c833d13047972444bb48cb5))
(br 117
(k 1 0 0x0)
(br 137
(br 145
(br 97
(k 7 21 0x2b42ae0d62ec3b84f5244ec94a22a18bf1c408327445895132578a317223838a3e4c41dc1dccf17e1ac8f85f93e0d2518ad26c01dcc11322d93e20c3d85249f132339761bc252569161b44888f98e17631ca30bb23e4e85b4bb35e2b41c49133c2725197e4685786914d1dc4c42f81ec4ea9657aae0ee46832895244678248de28c0dc792a41294d4af11a47d0f)
(br 84
(k 5 16 0x15a274988924b42e4b513e1e48f89919e2342ec5c94628487891)
(br 154
(k 6 15 0x4e49b15e43c8f89d89c9315245791f2fc31c2c427444893284a4a723042748d17e2d430e4992243ccf15d4fc5b4ac8692624fcbb)
(br 70
(k 7 19 0x98aae4d96d099252a193e2743d86f2ec1824d84d93a11f1823993e13627c4b2fc31cad05f9291768f96a05d9122c65f85a969176c688f86f4a49b1162a84e4bf2da09692918c498e6af8444734fc8781e49497e3788f93e51811cbf13157cbd8b517c28428c60d1f0be1bc50936264568d213a18413627c93146284bf24413e26cbb09b2745f8c10471364a4a316a0ea18451873244cf)
(k 8 22 0x2d4630678c6578b907b0518962745792614d0b113a3889f28e498a122c624912fc2a89683a96a2b40c2a52ae9731026244b44eafa8f9592d216a4b51104993a13a5a84ea9a22e96a6225a5086552d454285392fc2fc34850a7214288ada09d1694b4bf0da0c4a3e0b147c4e9115744b4a12fc35a9228c50d391e4182508af0b21ec3795f20c0af18f4b4830b395e1e88e16d25a23a6225a15e4e83d132304590d60a6296a18a307a454146b689d4e4a133c9b1490cf17e1065789f0de2e56905893a5345240a44e4591492220aa1e888b1220456a86b489ca5a2c62741643d4c483013d4333ab486a1ac8f9362ba3284f85f8a4a3e4d9391e407724c1a4378ce2244c4831464d8552d4bb)))))
(br 135
(k 6 11 0x1590a927a6791f0a592912933ccb30247d350cb0cb26a67a8e0c323e9490e0b488d4a4c32862846793e19630d21)
(br 150
(k 7 19 0xb545c14610e5da2231cb118622224e4ec4e517172588afa3e5f8224bb1112fc6108890e63c388992725248d030ca916a2c4224b38a926d110acabe308aca4eda888b42019ea1b2a0af8cf50c359611558115f22ecba2224463d6d29eb48b9292c6893a7a4542c54d)
(k 8 20 0x27647c09e9d865a7e43831c872bc24c4d86d27e4446f04e93f1769d84d90e3d826cc12be4f828a57c2354d13a489261c45d86590e12612232c4189f176138c12b69a8438a91768899e0f617632c892b64fc608cf45c5246184489d29a525311724e450c13e4e8af30cc784e9354eca3a5213a1226794215750c88a2e2222f630d2947c56c618c114d02e4c11861ec9f47c8aa52069524cf12928a604aeab204f88d24c3f81449d30c27d8f15d4d5292da9888a813a469695744f8cea6a5b531098a52118498e21691694c5292c21e4be86a1352ee94a3e9d88a82359d26a988b914b5649fa8e3122629491f18f5a51713113d2b29aa4219e4f445c8d121624a10c109da621a4a38cf1262522daba112be846a865b44c445c4d9124e84d88d0f21a4a109d2bd1157cbf))))
(br 135
(br 97
(k 8 18 0x14e604ab92d2e622cb69595acbd848ca09452be8f9352da564aba9620c2749991f2f64d4ac9632fc22c8fa9e1114c4aa91f4dc5ec11752c609232b2098b0645c5693abd8a5a2a33cc690688896ad603c93a888692fc1a4548a89410a9444aca9625e18248c9885920d7b0755ac4c8bf2bc5ad1f50c1434b4bf11f182539371068d82da468b7444ac87513257ca8833d1112f22a15225d5128e378d186f27aa082d31a47d4311128254458da909d4c44dc99ab29a8568398459372a48d17e9484a56313d53c5b53110263c58c2dcb6a62a397d046a624a4aaab22daa08578ad0952dc25ccf4441ec678890a62642b229a521a53552c274444a8a8a26a908a0a628b8b384d49d15a4b4408b74c4c780beaba5213aa789aa3ebb855d3545c3684ba4251c4c5410c5aaa50ccf46ccb)
(k 7 17 0x2a45c8cf0679172da454ad2826742b52f08927496850ccf0690954a4b7052ca933c9485494315a47cb70a945c96a621311425b84599e99827a3496e5752b14309d16e4851726a22e9885ba8e4cd4f2bc0972968b92b13150cb1915163122175292665b88909e95e3a8992e4cb0a92362e42e407a5baba4d48a95e91887))
(br 139
(br 97
(k 8 19 0x9d91111125c19e4ec8885b93b28a1dcaf1692ce5ccb692967c2bd5f1114fd432c641811a11aaab1aa28ad26a145234a0a9a4f4be981056ac6a882354527a9c89c8f2141624a19354ec50d1115f3124d42aa469855449ca628f8b48aa88aa628d86b09896f2e6a8a3e1392622622a48d106449151414f491a761065549191b11f32c7914114f54488a969684694522a4c42d24a493a62244890b694d4c48a94b1224a44ec292741114a49d1241364493511a0f411a4896e49c3f8d204689d5045052d5a4aa8b4a2247c79051d432966592309193a9d8468ee27a96a72092254a888124e252489352bc4b40d2369152043a87913b2863f8910810d24c448c49d4b5449487553405528c3d4f44c45d2e4bf)
(br 101
(k 7 15 0x13125a1412845b52d4ec2dc37a3616a5c89897e1724b4509310b70a94b53b04e4b74ec16e9d8a92d42dd1b0b52e44c4bf20c5352b09125a1722fd8d49d730a129631c4b49890624e5fb262562a410e4a4b514d06d4ecbf0a6a7656d2d1414ac4ecaf26c11f21c4c9362fcb928c2fc5541b48a97e1649d9391322a4af09115ea08244a697e9882748928226454a4e29a29a2a24097e07a9e8ad2e4272282578a92744885aa42112468ad28543)
(k 8 19 0xa1858a621629588d1522525688f8ada622c4c716a06926c4ed392525b88f97236e0894c5813262c69c9152fc4440bf5b53b4e44e52913d16e454b905cab69889ca6a5782dcb919e14f2465352d12d2245489ca4e16eab85b9720da2721062d889172284bf4ec17e9694e1dc62cd093b1313425f8990732869392133c949361362762fc9e9234e49498e8d82bca185a8aaa5a2aac49695444ac5ca522d2888b496e23451447c555574a454855d1f2245b53908f8da50cb914d4b53148c25a57a9e2721368f84d93219e4188f8d22729588f8b92d4908274b511a988a7a961361312da15c9b0d2369352fc2da4d8b74b409c97ea18b726c908b6a5a398ab8aa836a825f89d28a264888b684d93a9c9210bf4b4af4ec136918a29314b429e4d98b09f50d3b46c4442fd4349c2bc5196321cbb)))
(br 136
(br 97
(k 7 17 0x13b2522da5041e84d25c5b4bf08d0f228a49d550bf48c2fd4119612e49ca714517e2343f8a72664182ec678bf48c9b1314d40ac97e4a5950ba51d432625ec93a6e2d248c04a288792fd6d27411f2344d30427c4cc9491a25ca90418f22d2948a199e568468988972465488ab323424a891ab22fd2d)
(br 81
(k 7 18 0xbf26e13b2aec785f99e2b494859c50a6222cb115206e0975ec9fa765d88f8bf31c09a1149b97e2c43b89d1ec55c588de14211f58c96a76254b70b70a133c5f95e4da460449024d99602393623416a5da3e16499a7628487)
(k 8 18 0x24649c1ec20c2c44e86f5a42752948ca08ae97e1232c52d50c4b4a913e5787911a2d416ea189304b89494920c46a861ac2351f27e91855c9d26e5b456c9b91a2ae4dd5522a4fc8f9414c42dd2713b26e96818c0b82b26e2468fa7613e48d2d24e5f83485912e2ae22d2925a2ae5489f2bc19e9893b0de58c3c828a578c727ea19062522a43c93b47c4ec16d432d4b98a729e2624ecbf26ea59360972d42853102b2d79121e4329432822a4b549c4ec4c47b08733d3704853b2b24d8276b4912685314b42045089d0de13a678b72fc2d45049989726c2749397e2f85a82eccf16a24c9992726c574bf1a42742fca109b4b4730ad1292d45085a897274152b6a82152968bf2bccb)))
(k 7 20 0xa497e20cb49512529193728216457405ba825c8a498e518cf14104fa825c9762925782754130c29aa182bc912f62fc27ab3972a08c35a40c307926c8317eb6a721952b4aea5291a760911865fa9e1224dd3102b6534a359c9fa8262d2d02749894f50c4a53b04b53b50c98a824ac9192e9782b4a092d32c0a095e9189195a51a762828d9422a228527)))))))
(br 137
(br 136
(br 100
(br 150
(k 8 21 0x33a04d31c5f88b1461126585492a52842c4910a2ec3c8b48c308512a5289a4e429535095074294351a91862bdb505284f27eb493567430c5283c92a0289f82544d2942d09527206a9a882053ad20d2da89a27e0e8aa02c9121eca189a2d2ce93f05a2d2348a192ac0af22d22254504d09f286548594bb15e224bc8bf57c2a81a4548892548d0a91692359d0b5095515274c44c426a6390b0da1ec42caf0a137c2a42c8712865d962234254468a510413ead8549862f2988c1a46b28588b28690495e49515e1c82ecb11842c4134468a75a4358c31424e41462a90e1625286122415230cb3a461b427c4686d12a448871e56d)
(br 178
(k 7 13 0xc682358d48c1f53f0a904d484a294a4c437c2ed5b061ab6528adb021529885d9311524a856d8d1292624d451c91a4e18646b3a2be18c955149d0a4abe55c2353909ca6293830cafa62b9898b26272c2898aee26a56d4b06d28a55c6f83a98e28c61a46b6821c4855f4fd7d)
(k 8 17 0xa496927e48c126918369465a4284d0923063a865cc6191f274ad8c64fc56c37c5da46938ad92307d49cb48b514a2a893836a863887253f17d292674b6832c5287b52d335a447d5b09d0c75b43aa4613a31c1f4bb6348d514235290b113919d112469272753115b03c8bb5b45a81124c56910ab699d27e2dabeaf23023023285087b5b41462d56915252b1a14556c611694a48d0b68bf2945085d8cb57c29461a7e09a28ab6a6227ebe8262468a2889152528795b49f87b03a0d5692742769884f84e95e5f4c308593a5d8a118d2fa5a8df09d93a2ec4581eca52bc508468bb15e13aadafa5f8fa11b262b48a59275b45142a4b68a35a4a54dd35)))
(br 95
(br 150
(k 8 17 0x1be449a131a1123284aaca64450c46846942b683296d6741cc162398bb186595431be26819ea192711a2da52a6215e23858b2236e33cb294222ec5a7214229414a4484d8a19394ecb10a145cb2ad233c590b11b75b4d08b68f216d2c44284d0f2162509914e450c6119127658499b1acc8448b089a2346bc5281124d9424288d5b43289896d2a648457d8d24e2359d01b62d590b694a30c8b8cf10216d0a511c18e588b22693111a448b48ca2d21a8a184715d0a5184348175315a4890610d2b88392544c5591691125a84f93b14632c27633c8bad25649b15e5082344da764fc26c9893f45c0b26053b4d450c5298610667a7205f1712249b12308926c7b04f9429f81fca145c164214a133c618f2bc811b22c6914a4ecce96150d29)
(br 145
(k 8 17 0x2969c86158d0afa3e2845242358d1f47b04631a29222c4f9850a125494826c7d2d4528c32344f15f4c424e52d492fa2c4b49395b4296a49312b654c1435b49881a2622799d332b489caae33aac92914908d55c79275450b4a8a5e451426cbe8791f41f56d524988ad89b0a130a29428ada9c820d1734256418d491490a51a4bcabe4686a58d18d16a1ec5889522d2959426c55c274634a48b7af2468715b53b27e3267444e93934a336bca8604ea86a285e5432b69c84ea621475156d031a8a4fc116a1a7613155d7b26d830a2ada1c4a584da7e5eccf09d18b52438a4e08b2765d89d946294a393f1432769881f4295435140bc4ea624685da4e28a5fc225311570795a42e89213a5e4b504ea8a518a48e24dabe00c97b26d7918b276179891691c4275274a55d)
(br 155
(k 7 15 0xbc85093e274b293f0a313a6184d8bb10667b1a11b2664ec50d85514619790cf5940faa49794d48fafa4c41f413650c7d24e29227c5887924e9a99e54c28c6913511b2753b15e142274a513b2344ecb885189f33c52d6930d6d)
(br 165
(k 8 21 0x13557413e4ec9a85114a5d45a8ba194a2a622be8f845a8623e4e4a2afa134b68a109f22e1c427c14a2841924c305172ca22d791be4684688b30c2766182044196d1862d44f0e208c30c3916d1cccf0a74fc1244ec89294144af2744ec117514c693a16a468a3aca2f25247b6bc1365a93f027cb557ca389d9860f62864f99e3162f25a87231e27c3d82789f284c88b546daf15f2763caba13113c49c252af850a4e6795b0a129460aba2b23db322661791ec9b26a2357d09f27650ca39392fa2ba4c49b15b5142956555c2624d4a113e30c608ca0cf274458c31790e24f81265086933c7911a1421449509f1ec5784e94a19e37c4193b1762bcc15b47d)
(k 8 21 0xfe1166f89d1450c146cbba6a4844c5270aea626a52927e0b613f14366cc6aba1147d0a3234a28711762fa9089084689b04fc9b05e989495e42d89f8e2ae8675313525845756d10a52535058a6a2d298959242c08388a4a6ac983888d2ec7b17319b09355d3123e5249a92107d23e24249851ab6a28225316045259318c4c4b68a10592949d4ec18c3e857463524a184e8ee07b3064d5312429f82047d1342da4e933242b28276aead249cba9350ca236be8b51742845184ec3c959112278232524e9215141262789b2da28ca533c2ba9f8ce88d19e3b88b14327e3d8678771462d249890a7e22d8d0a112611a4583b88b1ed6d51c23ea28b6864d4317651d694d411249d6d4c41d52945c51403526c46a620c12351f57447d7d14203aa92ae92911a2247d08f849112ae94a07d50c9393107d2856d0892da0bb1c47d2749f)))))
(br 90
(k 8 17 0xa910619e09f1ec872162ca4d9272ec2528598e09b19ed7a6a10e28a448a929c1ec4ec498498d226d3137c57433d290fa2a4a50c119e26caf04489d2f22a5350cf16749d4923e31a2f252a524fc19e13627aba29ca99470bcaba9aa626589f95b09f92715256c871be5086f8cf1ac33caf0948cf152268af29427c27e1622b44081a912af9272ec6590e136638349be33a528af4c52d0a327e2942249d98528a51c274a532c6f85d93e15e37d3118204e8fa2b4348a92ec4f8274cb2bc5299e9b824c47cc70de4d82521f49b0f65d93e13e518a506324e42c5499e1172ec67a5a09b22c6786124e578ac92d37d23)
(br 145
(k 8 19 0x13f11707730c3e8a527c568a90a91765182384f9362b8a487717c30caf98319c8d0c31bc588af0b691a1422ae13d1f0da4d83a8632bc18c3aa16638548af15a27c528124af1f40ea578d61824999e0b14e49f87d2b21e4678a915e6f80ee5489d5bc09e4f94a4ecc7850c969454a4af17f1452bd1713b4fc06d26c6f028a862a44a8a1936578a1a7e5d85d8a927e6084d94606191a4f84f8be1bc50d3f31c0fa30c608a113f294578cc946859451451460735a52d09628a33a51425a86176968a292d28c39143146b286082b0e614c14d9313c9b02893a1e4588ad1495b47108598624c5086308c2bc588ca6784e8a937c83)
(k 8 22 0x28a13b1622493a9884eb4264c26a4ead2224538a914a30431c4d5b42361f4cf07abe86091a27e0cb21d3101649d0fa1fc9b0f649c5484e95e42c4189c9466795a1464e40af1549b0ee27cb114a24c4a42844da1611a5182bd0b1bc26c50a2e15e26ccf08594a1b49331c548c58ad15e184284234ad272ac9290a12242bca932c1422f86d04a9692bccf1124a4538a920c08518e6794222c498459962a4794b4224238428c793e988278574c710a3486f13e1265494a17917c152318871bcad89f5bc50d3f30c21625a4d8932c45494b1066f8be88b17913f4c53b14f2b4bb)))))
(br 138
(br 112
(k 1 0 0x0)
(br 133
(k 8 19 0x11650c4a4c31462f225aa18a1851acea499e19e30c9f8532b69c81a4bb0592e463caf2b62fa16461d3930c771d69190613618b13211633d492b49e8b594727224d7131cbc89f85299e608a914e14625a638a52f22a4cb1395a410e122969462a6146a49431491dccf09b246358a38e62be3d828d3920c4acae92725a5c4cb096a7248c3e8692e2244b491609922d4b2bc5e4a489a9490a5594b88914b4af94b58413633c4595e2c5211d65084e45d9211969f97f06f5bca7814e9fa866182869689d1bc638a11430de292b89214fc484508be3b89c8b8aae0f4a394f096ad64e4909421424a4b893a0c356c6d1291422c86554909a292b698517d2524e93d0692be27436949485432bcc9)
(br 77
(k 8 19 0x8f87d12d4e40d794351c6d53b31a9b8c895aa48b6852ccf15452856a929685f91b15a2bd5f28427a2c4adad26a4a6989272908a481f4569422a41ea6e6953109d95f186d996703e84d3225f94a25a9a96b15f51c2fca69312ce9b8ad4a41d630c4eccf3122869a97f14955c9e83c8fa2864f433acaa9a908b484d0fa2b4c294915d4b529029ace304304578fa56d3913913928667867a523ac19c6798615d33c5798e2c9061ac8f84e427c6783ea7263851abe49c33c592bc548a504c99e4f4c10812c45249e89d162908eb284053525b9162292c497f15d2f2a68524b15a44d5391352042e4574534a44e44e5792924a4c12fd23)
(br 145
(k 8 18 0x276524a309da72618a999e186b584e4834a447c4f81bd431461ac1ac9f23e6184189d0832449c95e43c508cf1d654830c5fa923ad2714d29213d0a530cb2a6a26a568eb155210bf1722bc9585a49ca762869492b12b2bc50d2128c358958932926782fd4320c28c0aba92a1929674ad97e45822d430bf4855f0bf49c758679523180fa2e45297e1a59d0c961c608a90ab95249c1dc4a4ad93a2a43489903ea924f85f982a184982e87a1b4b693d324bb0274bb50cb584f8b114a5f99e3ac71)
(br 154
(br 135
(k 7 14 0xcb59c5d49d92d62cbc86581429d88350caf81e86530ca584ed4716d52d755a4675a5054a860c69e9929881bd6715362cbcad61460af32c2b52933c27c830a322c2d66790e0690f40d6bc85e53b5a45f8f24a44f4c930d21)
(k 8 20 0xa68488578578ad33c28cc74dc5f89f1265084ec6794227c498bb1861a569028c55284528c30a127630d6d4e41942eafa18e2762fd4952c0d2658b10c317124496848a962c4bf1e450c1969b8bb186194890cb1a454a6203d8cf284cb0ad2645d8c34844b4b493b4a40af28d491791295a41f49891614e0a11e49316226294a922ec07f4c47d1862bc4884f5491422a8a507f4a4a32fc2fd2157c0fe3042c896a722d24e47d1294844f5312fc1ec6194d15a2c45785fa624844389919e2a49488b0c34b5370bf31c154bb20c60430c26207ab494a31871152524c08914f42a8548ca2ea14d2a4c394b5249cada18624c15e6584c4590bf05b20d431691ac262afa3e6182f926318a92742d2b6816a926741546186914a269294b4c9))
(k 7 15 0x25a0ae97e9886b1fcb385f8fa12d324164bf1c45689695f13754ca7854a7651d0f02c2644512a50f17ec486482e4528578a487a4e9924b59d0c31946787f05285dcc92759d0ce9164ed2d02248b0eaa68ca5f82fc1e992c284ecbf1f456a860cb186ce98d2c2286a68cf0a529a5f87d15a57527))))))
(br 144
(br 133
(k 8 17 0x790612447b116144368a52d432d9f0b514ab981ccc715e2de6785790a0f66f8eb2840de5d8ad23426c518a727e2b4c34b43e857c284954fc275870579272953d05394a9a850d3f14222c578c756c4f457ae614e2bc30d3f4b4294116579be3d8eb3242f25d86b0418348de5d84195e3b8419461763c8358be27e2bc50d3d32412a5d91a28426427a648a12bc4983b9760ee234a30a314c13c2f87911a4d98e3ac29a50caf0a32c42b48d16a1466183989b15e2744a88d2eccf0358952bc1ac8316a28628435946176b98358bb24c2c4cf37d23)
(br 139
(k 8 18 0x32c94849c47c632860be46996648831be1ec32c04894a31a86234c92de37d690cb24e5a8368389350c92355f16a49cbb17d3022ec989361462625a427a989466486b10626c568b52842523243253d1beaf8b55cc27e6585fad656c6785daf616a2e45d0a1136528c914f28a0996d4358c35e464a6a2be535314b42864d8a295729a4e426caba865f8298a32721692729da862629699e13528667826d392fcaf0af49c136578d62762f2ad9430fa6f84683d9430e2428bdaae2ca55c4f1434e4939860adaaea29311912aea684c53b4d44c44c53b5944ed2d0a18f621496a7a0ee29a6792d15eb3976918eb)
(br 145
(br 161
(k 8 19 0x5a8b4916274be89ea1e564534b12f259c2ec2ecca8af21e13e26ccf57c19e43c7731c6356727251c67457d455642deb5a9a27a6f827d6f1793022ecc999513d2f2d1abe5349c97e9d8c6833cb5af62fcc095f28e4fd4d17d68cc38b1145674bca922be26a33c5e5592be4d8678af28ca485e57d1622745249b0b5a769e97e37c759422b6139276bc95f0c21d45e49d2d2564c88afa92be92915aab8cc8af99f5e4c0861b2a11a2eccf8b11beb4859d293526045885db1aa48b38eb2ae514ad96972c2d219ea2af219e9493d1ac31a2c569302568515794d42cea4a9a0c75a4a48b14c52d)
(k 8 19 0x18b165142bc95f3224a4989490469654c4ce96b0c62de35a9a2f259c3593b08d4c4ce9914b42b62924c4c8af6a68535855f44a44fd492d2ce85ed49262968bd8fa284524b299d5e40c357cab94d3229692b26eb593926c62c262306bc9761ec278731424d857c9b5ac9ca8a29a4b4a286b1570abace5d87d14d57c9b1c4594be9290eb2f2704c5abe1329c83ba9a136389314f42344f42bd791f427a3ea765349685d8df18b4f46b05ad6f56c9e89d9be50856cc0a7a564a6b3a2ca5e4a6ace1be565314d429230c9b0e62bc1422fd6b15e6782fe5f8c32622bc33936498618c5a9a458eb098a9a5d8594bb37d27))
(br 154
(k 8 23 0x15b13b27a5293f14d59c5f4288b495956ca691f06329a15446818c47c2aade618cb0cb49c5948d294c903d97e37c5d96a2862b6bc9674fd5f13d1929881ec3c88513e47d3d2b2276949821260b48f63253b13e29cacabe274588ad0bf2bcc189910e1926f89c98e0df5a4b52845f44a53d11a678618ac929030942bc99e0b133c6f8cb17630d3f02f2ac92621c518bb33c9f846a525a8b09590b10721a4619295e4bf06916f2b4a51b53252d0648619762be4d8cb4fc9496b28e23e6084f4c14ec2d45f8a12f2514142568508ad252daab24f415a9e932679314dc33c604a314e21c4f85187a1461466789f64c0d2519772d23056f08508560c5789f94e2b42945789d15a4885f461694184988ad604c308d97927cb58308fe32c27c6b0ee13b46c8310e1863d86191627814e518af13a20cbf16231c3782fca310631c588af33c4388b1cd0f)
(k 7 17 0xa1850d1f5343fabe09305bd492fcc888315aa6a869682ec3692623e1b49698627c16b50d2d33c8d12d4dc4b423e469790c915f1693253b11a11a32c8b26ea1830af6b7846b264e4a509ea8623ea69821962ec13c9b0c90bb4b46093750cb516527a5150f13d0bf534b986494a938eb)))))
(br 148
(k 1 0 0x0)
(br 163
(k 1 0 0x0)
(br 150
(k 7 19 0xee0bce11722ec5782569c93f37c4e4bf13631c70a4624638475ad61be5c448d4d2ee5ac9a8bb14e31c5f93e52415937d230df26aa693b196a985d96926a26c6593b57c4ec87098a4667828cb38a11362b42a85b5792343f83589b2a49e92726a295391c24c5171860c916a1922c49c9121724d83d95e292102a69760b16d53f0c90af0be518bb48cdf18e32c618578b533d0b)
(k 8 26 0x27e2caac829aab8b7a7626c93a465d44ed350ca2345085742d5592862b4a689b11a49d230a14d4678d213b3840af37c4f9762b4608b49629184899e32ca90a593b136384a185aab2919892e25d49a94d11a4485a972324b2a6205fa6256d3514b33c5695d5240a337c5d87595e26c6395948c67a8a30c858262a5a6a33c618634959592d53b15f262648bf26e02a5592caae98928a26c16a6fa4e384a194d1723253127e525234f48b85a4df10a284578a71360f69a8989c231c658519352fc12b5a4c91762bd0b18633c9b8142398e127626428cc39622e42845148f8833245f90b2bc2c44985acaf1061265197e15e5485f9721e86494517e1262fcaf11a12a419760b1316518831522bc5c8a61762bc8582c415e3d8ae3b88b25651ab61262e45d93e6f89b15b12a52c9d8a91621e4cf18e30c60a469c90f)))))))
(br 107
(br 143
(br 97
(k 7 16 0x1232b612629c3d851ab65f43787f5442341c428d5f17e9d8a75ac09728d232ec09748ca31232b412c1bd5f2ec538af851a46ad9362a21365d89718211a53a9646c4ec4c860a529384986549727e2fc488570aea22319461122fa4894e1462ec539321463b89f8ad0ae1fc5f8a709e18c9b14513d3044892915a2649f50c46c366498a0ad6a193114b48cb9)
(k 8 22 0x4454311102d88a962a49112620ae96231aa20ae4684d8d691857c4493f234d187704fd512f62b85faee4d8a8aa61fc0775149b929076918aea7e06322453aa61fc4456350c2461f54327c7b28c14d234588af172a49312a24994b05247444a99129aa1a4663ca30e249d2b0de21c2624ad234bc04c8624631d5492520c68883306312c1593606355c5154d25ea88af48c2c40a3235232542f8b924c57c3a8f628a0921995155148c55d111232a2b582bd771ec18d5f316252b1a8649c03d949126a886f0ea2be5aa4629c8d0444a8a4624c538c662c46a8649d53057936154ad93714e15a0891ec952b62641ec3ba464dc5391a24617748c4855f115445431235ac2358f18f05f57c9318c5252f24e06328248425a865ca760524a35ed3b081544a9851abe1bca58930e64384454346cbb))
(br 155
(br 97
(k 8 18 0x6f1c52863c82f91a1722e8b59292424a8b588d9210b22b5590e12821822e9721314ed2914d27e4c450d155245b04fabe9189909b02592e454a30de292918908910c249cbf12309b15c2f891a5e0be9d84d8de5d8d229211b29c4c89f1460b64b896896ac820c6948c4b44d0a194e3787e11a146ac82fd232545382e88d0f2608990a312148cb90891722d69695913d07a4c88d12c172538de4280bb5e4a298d13e454790c2215430792345381e54322450d5912d4a45652708d30511)
(br 93
(k 7 12 0x50d210a1a36679290608c650d150b94bc938870a1a9254c56529094aae5ecc142c11a9d89da8621c97a2227a2a25642c5492145b442a2a51412e0c64da925642a2a2932578428af24e9084d96d24e2862b54944450c888aca924f52904f08d2148884b1432bc9385f4ed23)
(k 8 24 0x46c5648328e0b514e2b4a484b9628d96b2bea193621c9789da5654c04897e2c4608a4b028d8992422bc9895126d230b699e27c06313e588b518e8d846a7622a2352b27e4c490a9257ca992f19112b5640c65354950c7084291a0f62242b05892e1e80f64da7aae83d8b1455231232364c88728c13622a91a92584455512a68585249b2164ac8b04ec3d863c6333d1b22a4b498867a564d813e4286792e4ed1b1413045252b21e2928a84da425449894657ca982fc639591824c490936544af85a91e2f60b125c9b09b1ec4f84daba18226d15097234709460c657a4621c16aa48cf1822c4539532c25450b1430a326c5250b2624ac8b5e433c28ca192748c968a18b511a2244c8c714e2b48b2564452907f11542c958919c249cb9)))
(br 141
(k 6 18 0x14925e0a4a860b6a8ea4856ab24d99e3852b2162924bcc309b45459c97a4649c142919270e11862e4dd90b2f2968854f40cf25aa48678c12852b13e30caba824a49d911)
(br 152
(k 8 23 0x9088a80d290a8e4f4a093b147224ac9365342252711a959292220f613b136c9826d5f25e4b8c632617e4b91a2d21cd8112f29a01b9575b4bf11e28a678b68de0de5a93617424c4d8a489b2c418cb52b2968a98aa2ee2d4224478cf1021b5224c128a4d8518b2469291572e42565349b4f41263489b25256976162162a69690b14b49e88d136284568a68e62924b4970632d42e5453842bc1265ca9a2ca978aca224a52748c50d0f046a1e49c252524448c144443d5950ca68a4a4210a22425c639532522243b9463849382c95b12a5242ec938379363495a1464f8b948cc3)
(br 136
(k 1 0 0x0)
(br 135
(k 2 2 0x85943)
(br 138
(k 7 20 0x28ea487124253c136a492113ea185da7a2929695f0bb49c978b08172579775cc5dc5091e2866794f524a5890a762429392f1632d29e88342c09b16d50c50c6d56d55c55d3f5245b44d8e23852b06654914962d2b2fa5e54d14956c28c85a7a9195128214329e378bb146948c3)
(k 8 21 0x29a4285792119e96839a7a504a29291295749f85cccf14e2fd6f12e52c29aac80c64b97950c33d0b0cf29a5fa4219e9e85508b23450d4112127a2244b93f4a419e96ada1127097613b27a85a4e17e26c4392f28d2b1430aea86a292b08f27e2aed29932f228a0bb55c64c5b4bb63cd29363852b12b17b2d6c7b1215736e4b4a59512ce57d7950c16d2ae4da56b1896afe16238812e2ed8f172708930e297870a9aa48d282b4cf0ab9672b2bc97e4fcc6a8630ea692f48415724233c979635242ee969575a45dd5d4ac5b54d057a4250cafab249ca595142c13b2b4bb2ba9482b25a8bb384418b901ed2d16b4fc9b13f3844fd512ce2d6afa921c29794b2fe25aa192924e9ea460a30775152313d2b448d2d0a34bc4b4b913e504c3))))))))
(br 143
(br 117
(k 1 0 0x0)
(br 138
(br 112
(k 1 0 0x0)
(br 97
(k 8 17 0x14e9da6a13b0a8a6abe9412224ba6e26abb82721174ec9b0932dc549462824889d21e4ba4627a9889aa9e13525c8b9234b422424445c8893521e5181496e3c84dc7d4e4988ad88893b224a504ed5b48ca092d2625c97e0892fc5253b0bf444a5a4e0a1976292358a6ab6176a9ac61354c4a194d29216327a9a9122ba5c8bf2228d8a199614150c4e53529256ca991153c27aa096325e4c54b091a9221e4dc5389b9222e457c9ba424c4a4a7a0a8a5e9e93512f4c4a494d222ae829d4307f24450c9e94a26e9885382f8c6af8359524e816ebc951534988da9d8a4888a3627a9086d11b244a194b49cc9)
(k 8 18 0x27c26a13e63864a5e8d94652ca185fa4e03aa225f83198e14a02992e17c5054948c5396e5cc18d370294c913d2e44e57d48c3f8be9371369a97e13629226cb710e3c88d818caf31c0fa9196e29ca121e51a7603197e2a4438b912329a694c897d10e5b8ada2e4b4a325e53c93a5625a25aa791b0a1831a6e484499721432e42e5171261ecbf05f21c9884d42e4bf484548b72bc2742465749ca86484979722a4c94ec1115ed3b2429397625e52c31a15e295372842854b028d39132a0843a6ebe8a08f29d84ecbf2e452c575414c42865044bd3553d2d0bf1534d44d53749c0c69d89315352c4eca30a9a829888ba5a58c4452703795e2e493a6e648a8815e9da6a4c4b743ccb)))
(br 136
(br 97
(br 86
(k 4 9 0xb713114a5549189da9246887a8610e9b927)
(br 174
(k 8 20 0x2349f82dcc905297e3e88913a17e9389da6a16b525435540a3224bf1e424e6496769452c31b220392964d4c90bf2257d05b93f26a5f9433225f4438de12709426c4f89d1fc24e4e8790b41e89d8772342349494652c97068d432aeaa9932fa0a4a7652d5b1275dc9897d3244c4a961c25264ae602dd3b65c1f5454a4998c2a620cb2ee9d84fd3358c4ed5317746d3518550d0f0ada721492fd651430b749c98992a08c094129225250d4516f16eca9b334a4c523)
(k 8 17 0x4a4a494b0a593b1a951429d275543f8a93242fea1ae61294fc4c4a943c45d23181129342aa8a28555951454fd2709ba8a28a52d27282ad90f035a8a9193a2863258513314524e235435941126649d5d42342952726c5049d95228a2525145286510c525a5286192938528525b82353b19213a5f893a8213a87a6ac6825c950b29929f84ecc90974d4c289b1790a4939224b2992a191a26a18c655451436049d044a2e19243c275414ed7704a937514b1a462a57d)))
(br 101
(k 8 16 0x26225c9b2dc8b92f1310bf1312c65aabe17e4cd3f0439464b9370282a9a7e56c8749d3b09d07d13a2b4a121e398515170a926a2b4439170de9881922a58d1ec4084b90e26a98ab626297825d5d19231a508a915a5b95e2762a43245397e43c2a42343244694b1523da7619243839a2ec68af84a47b1420f65f83d9929d86f1291924e45090e2762765a94115215e64853a1e2eaba13a3252f0a92dc24e648da0b715e0d25aaba0c61c4c903249d4ec938b76344681649d5047d1372b4a5)
(k 8 23 0x2961311d49f12e1bc2042b64e94a03d86f0760c69891748c9b13e468528a181ed3b22e4d91a638ada6a29c18d135231f45494653c50d2705253b2345884d827246a6211a52aba8d8aea4e17948d7d15a5b808d2d49b0469365f85b8fa17e938c95744e9232fa2b49310e15d2dc274bf2bc4e4df03a9390ceabe988ae8bf15a2d446a52136136a2ac62628ba4613e9388713153c0a948c5686d1450c9634970a91546095e1e4468b50a284f48c2354102da464b8918aeb325a8224b512e53860a6e4d85a84494e5049b85197e325314ecbb)))
(k 8 21 0x2825ba9e0afb0a56c5c92ea294d46c14a27a4d43c8ad2fa618cb1930619969aa7e56d0f29a9d8931362ec97a42058cc930c508b50b551405fa765b943534a2a8218609ca765f8a12ee2ed410a2943504b1992be84f4ba94326626d415cd210325452b6a18a116a286286a69a132660cbd96b2a656ccb14358d5f2964ac56c31228a594b5a72519729182ec469215152d45c7092704e4534c92762d45da2e2ca969374844f50f25e52c709412464a531))))
(br 149
(br 117
(k 1 0 0x0)
(br 138
(br 112
(k 1 0 0x0)
(br 147
(k 4 9 0x17b048a929693b2e642c42d3715326a98921)
(br 152
(k 6 13 0x6482e4c916e319731525d8a121e26a1352a46249483693d15a34ad215a4885693d2e50f0a509ead2a18b496e4bca595d15d4a427a5783d4d4c932c4a49b1511832dc4d9391395952d)
(br 157
(k 8 16 0x9794317e2e415726e418b497e4d8bea7e0da18d20d212ae12e3589097e578678a18b92fc9a8a916e3ca460f61732bcb694f25e17e49a864d4548b732425c8b84dc1429ba9267817c9b8d21375456d2bc53426cc12fc0d60faa896e2a40fd431765c81af2dcaf292ada729192925e51827a878ad0fa5b92d2924dc07d43ca319e26a25a5b9424dc43cc714e172498a1976578ab94326d0b090a161462466793614664826c9694643cb70af2fc9485f9724886389e96e2164e4ce84b53926ebc8b68548b906b1a460a463249baa25182bd0b24c067aa29192128c509364a4a514d1470a126a1421061e94a8789a92e08943cbf08503d284c9544324654a1aa20a656d6d03d4f52d0b92ce5e52110f4a45e464943524cb)
(k 7 18 0x1350948751512dc5c92143c3c92f32c8d89317616d097aa26585948b848a5eb695e524948da174ae84893a648544cb1350c199685a6e324a10a126c2d25789326e29611e5c8859172424a50f10621e9b99607d32ca123652856c60a2e16e5c97e30619e9a88ba7246d2d)))))
(k 7 22 0x224246534a29461322e4468a310e26c449768b92f123504b194f24e5241922865846493d29a37d3b2c62760e69e8af43ca78534b921eaaa162de2f2534aaab24f52316f0b71725198915ea28b98cf30e93a422462ece112713648457959064a9a25d1714a14670850828c4795e2851748c428931969c843d3b0a55145c93d1555352904e5452829194f24e25d3509d95a15727a909652a6534a394110f4bca315249c498bb1363849a9294c44a51b)))
(br 133
(k 3 6 0x25ab99652ae28c48d39)
(br 117
(k 1 0 0x0)
(br 152
(br 136
(br 97
(br 150
(k 7 16 0x1961962f602153b20c64947236bda1e9b95248c43c4a8a985790f4ec54d650af11cc90c92dc56826e0ba64a2a29d8312a4cc4ec892a421ebc8449692f2648649522b571041a1e67a860ca0c1a6ea18c9254bf0428fe14a8789f06b2fc6489d84494a2b4b289d992a189b856a8613eb69522da5e5a113913b2a4349432dc8d05f97b06d5b4892b22b234825489234454ad1524d8a29591122a527)
(br 182
(k 8 21 0xa18cb05289a952da9712669b84a97e3048d1393025a40e9a1286649792241682a464912269450c114106332443c97a6e469532aa48d65087820c9995d43ccc9524e49184597e468c20a525c649791b412e2d22245b99226c6d17e8a80a2418449960e4a084906588d10e1652344d20c4d4a59334dc4a8ca94e5484548916d0f1362f633cb886b10e26c6f06727210a0b222a215432244e5271440a89382c91a0e49c8c22725a4492825f846814e9b8cb144469230852fc890a94e4a092e26a286d6808ae21164bc87897a9648c29d3b1711354ecbf0cc4bc29d7524e4cc8789a296234289391172e2a19271526589b93915245cdc92725427643c9aa8649c1fc8d10448c5383197e339924e8288b291a11a554650831bcad)
(k 8 18 0x2a4325652ea51419c67aaa11a20cb09554d455411ab4a864ccbf24e26a1556950f3324ccb485f88b21ea28879520a95a51552c5ec5196926c1eccca4608788793ac18c618343d3b07d25c18ccf050464a86878174c92a42a49703da1e4682888d1925b9961963b86481948d4d41745e4b299225d43155274a70a72f69385ba4608933c9493627650c4ec60c658a72b69a8cf46c99832d4318c9185292926a2245249caaa4d865a4e0a7324252528fa5b82354324e0632762e92916c5a49d049324952fd5d04fa861ec0a9234bc95905291a5b99612927665a9e50d0f15721e1640692a48332c53ad211a32823453a5248c438de568468d092922a5495927249d37)))
(br 101
(br 87
(k 8 17 0x3e83095a324b760c10618c5b48f29e5ba5e34e4e86795226a33d371362a69384d85055d1fc9395305095a1b4b714145d3309a9272662b2978fa45c5486d067a9645c9d09722e2d4ad15d54d5b0ac8a94cc8a9274b457ca30cf10f0cf2845a95a19e319530319928b81f4a09690de2b4cf0a913a5650f17945c5f84e99222e36ada19229643cbc99e4cc939535743245a845cad1928786d2525b8649154b5430a910f067a1e508b5192ae9550c628622a43d6d4dc1fd2f1552828b88701d2da45452c6bc5aa1e5696e2524dc43c9d10f12e2fc648ae8ba8a9171029a8ac8c94b53b)
(k 8 23 0x4cc45452d335749b92d1372b425a5d81a49305909d284750de4b45045d0f623407a6789d1264a97e25a5b8a909db5a5549692912625a41840937234ad07504f08d1a49ba762a4a39172d49b02342756d08d4b42e97e2a45693611715a508fa43c648e611a12613a45c630ae8810d21e889052284a093622e6385511a25cbf13519250c9389b0309121a45049d91b19243c6314114e9384486933c2a89b574b5024cbf574508c90bf2349bb5a11a274a905a83991a0bd2904a21ca09152dc3246d019e4493a22a5197e1a4458b712e11718e44867ab22d25ba1e50454818c7d14e13444992b68134c70134895e4b516e2724cd650452a422436a2a9684ec5942dc4692e1ed0f14211a639551a443c46a524e422d2d2b4a5))
(br 67
(k 3 5 0x13716a29c978c9)
(br 93
(k 8 15 0x15b04aa462b54329e29c505370a226eaa85f9434b408429c553242fc5b4aaa6e37813c26e2f89b99eaa84ea862da2a5410752522745691a16d4dcae8a0a8a378dd80cf5748356d7931e1bc54a5a918518932862ba148054b493a4dcb6a4613b3048d0951495b5411172769697e27616e9c83692d1a48d81bd2322e26e9494623611226e34a460694ec94946b492e09d25a4ec54a46152418918ea4a45393709d45c18c5b89f22e29ca0a365a9361432fc17f2fcb98b748c2fd4b24e29ca7827d2328a2fc16cc727e45d431231170de24c4f97e8d93632473)
(br 73
(k 6 16 0x22c9d819e5dc6f87615f2fcc702d97e4f87726c5fcab8be0a126c6f8e60bf26c7d16d0bc84285a2342552d13a5f84e8ea4dace0cf2fc6fa4e2be5fca092d12aa785284d97e2b4648df29d1b)
(k 8 21 0x12d4ec9485b85e44e8cf20d6d50c3b88f15217e638af8ad93b04a8c6c796709528a595172525f87711723c2ae1e82694213aa099d04d044ada528a912a9684095a6786754903197e5cd6d31c9b0a50ad33c9d89c93b31c54a6e37c57ca191725231c678418b51621020e64b46f33c9b020c6d2baa196e5782462290f29e4a4b7022ead86f48ca796e1461392145a4972dc44a5a1469b84b8fe0a10e44e45927454826e5099e6089696a16e4b4548b527c9b09b86784a96e968a596a26e919366382dca529c22e13c3a8a726c16a2545082558f234ad89d89d85b63c215791744e8aa94114207f5ec3a93a67936ae81c86124e0de294654bd89512e6787713e4e828c9d29233c938d61463d84e90613b4dc234831f411a4d8d209d28c735b428cb491508b936448c924e9697e0255292342e84b99e1b40de5f89189716a28cb114e2a49d15a12318c097154b112a294638b733c54a5a4d91637d1b))))))
(br 138
(br 150
(k 6 18 0x1466585e4b2a9e32c2d25fab6618649765cd572be2ce1969c9a5342a997f0b49920a919626d4f0c950453d39654708db85ecc920cafae227a4e56d183186c7857cc929ed0a368b832aab96526e9da8e584a5943)
(br 141
(k 7 17 0xd4a4813a5fa523e9b907d5a41354dd691691c23129a97eb689496d6f45b4509411944a5ad07d1340a23e8651744bc6d024c7097e13aa5ad21c250b3a09d0498852b617c9d16932c5f9862e59d3241524bd410504b704293b6254345cd097324e0a72a4244b75c414a658bb13b06932cc34d4a59923853d0509494d4ad)
(br 101
(k 8 16 0x12f09d43c448932721120ea33c691955c4a786544d4692e263d2f4dcc4ad249c5f89793732a5dc1834d4c316e6554b0ae89d4bc9393d54cc90b499e1c932433c2a54b5a52f51c51c43c53d7725e2ee4bad216d057aae53cc943d3515a594152879871362749e9422d25dc325352ca5f8bb90f5cd170a19172a44f48b84d0da649495046140a92749386497ea5b3a35a0a28795a24ea0a5215e4dca482dc9705095e1421065b85b92e30d0f10f33d3509aa1ea593910f29624d2f5a4142979375044a4285372fc2a42a45b8c5a6ab48b92828b8a19892da31221ea192f4f455c978c2a86a094b26e2a22f6b8941574274a1a520774dc2bc224549862dd0f03d1a448a6a1755b46d3253b)
(k 7 19 0x9a9761765f89b8b932497a7643c13a0ee17657a2e1923287d06498145d3d0c2992a08c1aba52c9388b86493528e5055b172574bf2920c94d5370c914b2bd0f50c5684b92f2826749e84d4a70a21f43585298f1692dc8343c2745c9490515b49c97e15716eb4939063a7a9785ccaf25e2caaf92926aa194b0b2a86ae80b6b485295e9e885059674bf0b989aa865392f1728782e82153532ab6a6e648b495d26a2da3e8ca26a56a76618a1))))
(k 8 24 0x5b84f4a350c15a324a72fe4dc0d22be9ead26744e82bea1a7a60cc919e658bfa469a8a193d2e50f2a602b4cb43c64b3a9793329a24c4d8bb14d27648c5094316505546d53430c9d91b4b43e97e05d97e6654d0ca9190f052aca5a9392e446c5bc9d85ca46a6943143675950bf6a42ca276594691622b4b911a6857926a28a2fd8906589184d9960a12b49123655d3d17923446d5509d8e62eca9923594ca8d227409b46c918a7196caa5a0514f5395a42bc5d829d4d14355cc31422465353b0a693a0bab3a4ea6a6582e84e54323620c632a64cc918bb10f0914d45b986246d09271730c3272518fe15757c91a9a9e86555127a969928ba42384a0929)))
(k 1 0 0x0))))))))))
(br 113
(br 137
(br 145
(br 95
(k 8 17 0x6f29698855ca2a624545d49d87317b64c7f1295fc4dc9493d5ad5f27205591113e3eaf21e43291f2622b44485ac8b08a52c4e85da3e0e64543040a63e9224c44491abcabe9282684a93115a1e4608890912848d2f615664c452423258908d030aae9883c8520f4288653723242b569046a62445910aea622928a9422be609211c45ac3684ed4b2d4a28aaa42242618a5a629a83e8488b92d44c4c30e79391ecd3a2e16545d930285174f45c8c35fd27)
(k 8 20 0x2e4d426a3e93d292608ad1221114949898f07d2aa1c41f5250ad2d53528e1252341429a9562b8908de578193284a59825587305095e4586f57c15a578a10ab13c9f0af2a42b455c5155b276142b58a91263f97226a648ae85796a2ba5c91149c304488508bbada122568fe0fe284608d22e42b4b68c12bc908458e215abd8928b915e5497a052cc116a4849885b2ac4586f22e1585e8b68bd494378378af2d65a9171165ec8f0af2e44f87b26c08b2349089927c494b51561212acaf04091123c6f046a2e20c478ad13211a5a9251ecbb05693e0955b415a214ab0fa30498abe152bd91f1fc2224c4a92965143b9211c42ac909314d420c1c535055aae5aca92bc2ac6f0830831fc4f96b26c2a44d83d8a928a9893507f3049096a2ea2bc888a4ace9389a927324c3))
(br 100
(k 7 14 0x179145224aa8b50fa3042251124211227a3885529a234302bca629a89d89f13145c22c4e93110e558b69820c64cd3d28413d29c4796d5d429c4cd3d14647c2a891284469520a7222b692a2e4156af8524ab0ab1dc5498623c30d330c32d41f422d9318654ca713145d27)
(br 95
(br 170
(br 189
(k 6 15 0x3c9291b21e88957c5c8c3574b6811a4493b2421129ab0247c5b5792524f44ec9b93d1314a49aaba13e30d6f1841164ec8d186a58bb)
(br 210
(k 6 14 0x11214231a444891829a91708d09126abc86655d1fc18d2957c57d650b1af224a1fc9b898aba2f488abe5345752927214d1fd35242308d9)
(br 196
(k 8 19 0xa6846846a62364b291f2362ba9493d57c534632964e42948888d262304c78a129a9a85b55d31a2be889455e44d4af89a93118645caf8fe5341863f9121862ac6048d2442acd90742624a49dabe0c69a8450b62ba4a42ba6058f1849887307d2346054d2723f8c68b68ab8c2ae8d928abc81e02f44445c1823e8a114a4686f57c0fe4991b28e9a85a9862224a49a931142558562624d458d813322ba0734fcb1b022baab8fe1426c9690a10fa9c8721821124944a4b91262d68b8fe26a508af82f23447)
(br 224
(k 7 18 0x2349a8a3a8a4c49e929242308449761223025b4908c251c15624c8d5bc5d89e09493157c4991a51c9a86318145c908e608d60418d6f0a52ec5c80219323446c908c34d416a36450b02b6844976078c989a8d914248498888912c086c8635bc5d83a2422d655839a7645c61857d57142484610892ec2b1351b25d422e185811fc4a56907d4843906c86126a4c49488907f16c9e8fa26a5094d172484471290c653539)
(br 231
(k 7 13 0x24a4c41654c58f08d1769489291723e46d1157c30c948c61111822055d3262285595d22e30c5b09d926116618608a12ac4fa6a11a15a9aa9a030a6a468235170830af4d45855f4ec95a4a24aa49450a54f494af215630d21)
(k 8 21 0x13f1312224a49b9212344c450a6a51c2369a8518910a71cc8d8bb1ec8ba7624a2be24a4fca5931182225351f40feb692213157c5d94b27a4e44c5352945c9560934d4c3009a92abe4d4449212524693e03091aaf82d48d1160c29a94b2722ec890318e62d4528ae95e5083e8af8950ca9289a942608399b22e40f01f5171160f63986f1424d44ec9315e4848d13518c294284a392611a4c5175b427226aae94b1f48b89894a558b9049a6a618560bd2249a8c8824cc108a2046caf22242f45b0454c49e9211f457c24c55a6a484a11722389a91716a0c24885a98611a578b90040614947d12a07f4d4469421761312d47f2242ac6184c581234b79212964f4911b20e81fc6c9694d466458575272988ab93524a4e56d07f0488c1495790894c4b29391b2c088b8989351123648d27218d1114d48439))))))
(k 8 17 0xaf2d6524a6a6a23e1565245785a8f69aa7613527d4707f0e2224c308b156938888ab25654c2842b4b54c48a8948ab1254442d5314d423eb6af626a0911f53b28e4f851d5d24a53c8fa4e262262938710aa61a9645c304488b51251111429a82847f4c4ab09893a0fa47c454612ba3f986276a38508b51460aa8f93e1221311fcc31691424f8e205d4943d9310a52848891f45c1f416a4455d11b29c3d840a2e0a55755729a28a48a624544a84f894956a4812a55863102182222178f6224388fa2768f83e89113a0491f4711124fa4a468c68a7afe1223d95d098a224949494d45c07b5848b51c2623d97f30c8d91f49d5f))
(br 90
(k 8 22 0x4f927245814944956109315630c8f93b2be98898a6a3043044c47d04529a0de449862ba4944fac252457c939723b81f40c260a6a49c4d91f49455d3115f2e4af0ac9120616857925218114a0ee24d631860fe126ae8fa2a4890d20fa488b903f8932245484d15e1a44d8549225699d09ab92a68c094d595310af8b9494988ad136b0827c5d09a9525687d125112469020468309474d47d17245c61857d3b26a51c6191726d25305550ad2960c652c3da6a508284b7a6a908245292923064fc46c22c5599647d5f28e2bc2ba3b8a730258457a7623e184a58a91351dc9f047cb0902af84496d295574c460814e9a93e508535312aa2e46093b51428a9386148537)
(k 8 16 0xa703f9462a45384cd112bc29cbd15f2e4870af27c2629d91513b12924a5e93109894f4ec50ada0a1564478a55dca905ac8888f4956d2622ecbb91a252a98c084cb4224a8888915a29e304a29862ec98a6a2a69382f2a79965acab83f31618222a508379725786186526a9893f13127d5f13504ca6a3f8a995e2424d8a913e2e42445353112745432d5926a4455f0b5a6a564af92727244429d315b412132d931355accb855d315b4a989492122c938cda6652cc307d0a12da5649a94a14a1c91130427ca78b6b5e2bc4c55712913e4c55f0f64453b4dcab)))))
(br 136
(br 97
(k 8 18 0x4ed3124a2768f85492d0a92462244a87d0af15250ca784f8fe9ba7629e495171252464c44aa3e4b8a18a526e02ba5a525432546312d0fa438bd13b23e5684dc8f93109d1f49712d1e4568bd1bc09124ece9792b448c93a92304578a9022454aaa9b854a66152515171352b2bc92749413e5689559c224968a90ca5043ea62558578970b09492b44ec3ca4a5049d13b22e988ab13115a52824a9d92d2b44dcab2aa13a9885594a059144aa87d09d494968ab254274928ad0ad45493a2e48849c928f2079494710fa5e855427c5125aa18a49512f45588f8c60910a22ad492621949688b49c2753509d25c892fc1764e8b695626e5381430e47d03928a5b8251122462685d554938938b72744dc3f86b4b45492a1231b471036a922756101fd6d13949c9d16e272968650e24cc4284e94b0454b4bc9652aa1949107109d13922432866064b29855744b4a94c4c9)
(br 147
(k 8 18 0x438a904091a4d82869695a25a0ca54a625b84884b94950c8f8f236c4c42352529c24a4b847c812ecaf15b29e524a58449410ad4b53124655937011e9694b2be4dcce8af494ab0ad59c9194323e5e84c48b8bf8a294f46c5789894552ca189b50453d2d2dc6d811e988a729e5b92d2ac28ab083c8df5253728429c2346fa6e23c8f87d12e13729655a4a6085785084b48903092e37ca129414e8d95b29614a37ca794b12629c710579569b9229884b8af2b2514908ad0a54c56111750c0f223c4584d14f2f42acdf28453c951122b4ae8a752415e4795f23e4c4a1a4a5f825c91142091275310a72a44483d8b72fc2dc539391f41412964d56d15f122cea624b44a9562ec45c09a3f97b2ac2ac911522ec9994a24226698949584c9)
(br 87
(k 8 18 0x13b25a0950fa55a5e928a284e892a76524952ce23c2f29d906276ac8ad48c254244ab09da460db1563e86b0da928418b26084395a1552b4bd4dc25411691855abe9297e2460ab4b4a38c116145428aaa9614bc1543597e36c4f860a469b8b72842961969d8ad2842f53713349424cbf2c68f85f84893929627413a6da5e29615d6e55b0a2a82b68c22fc969421425693b04954b13691a3e12d2dc2ca36d5f1369193b0ea4085588d26a9b85744dca591a5099d1022fc56899a5a6582accb15a54820c9d1522ac568bf2ed31)
(br 152
(k 8 23 0x45c4b41341fd2d1171be29e2b68b8e20df46ca714136c4b4cb2444b53928448c37c5294128483123142408274509224696e1229b82749d922574c29910520f42895509d122469250fa1942dc919770af9228f91726e25a9d95d2725085289d20427428848a2e4e4ad2fc0874b4a58bf26e48c2453b2840724889d2b41422b49126a25ccb08d0bf284438ad224ab05b842a5a489521172fc91840a5a092145124bf10e20c7112e504bb09d15525a4885689c81c92215645c9d0394b46f96e5088915212e246469412ec25c54a6e4d84b4891452743e84915228a11713a2c627a8a2a4a5ada34259444a5a4885145093a4b43e90e031224508a95743282452d17e2ecae9c91c4c9)
(k 7 19 0x12316d05f2fd3731a45caeaaa61403e946568a111f2444e97e2ac2da4a8b09429b8998a726c5485097a196a483f89d12a2348f8791462a41b25e87923e5688f92e9285688b9365d85585597a24a968bb21c23e4a845cab49426d23149284284bf3041961844489b94e2a5551431428b9333253b)))))
(br 138
(br 107
(k 6 13 0xbda6e09f30d2326c47c4a440a760bf15a2e4309869192f57c47c978af93e1495053b1b656427c5c8ad1422ed2350c1862acad12e28c5788511a17a4487117e2ed51)
(br 147
(br 144
(k 5 10 0x4d46d93d0b9504504a11750ad972a89652a65649793748c47d25)
(br 189
(k 8 18 0x4789e94924a5b8db18629c4b8459170a124a23cab1865f8af92522e30c6927627a14f1bc61a92428d38618db1bc5b86724c1412464997e29c478db1922f8b289b85ba46a48918ab2f429e494912fc50c930bd1424f492850b1e6054116d24a59cb88a12be24a9b93d4b446cb39434ec7f0afa822763f85249124a2647b1362ed1f0a08535255c52d0a711a9b92313725a11c559862822c25c894949244bf0b93246d08b94d1435046dafe2ac378a9a964dc4948b9412ce2853f16707d4f44f4a124a17d5f0ab16e2444ec7d13b2a62945256150457cb0a2e11e50d251431af504524a0a6e286929865f82442dd3d17226c5da82282c392547c5b)
(k 7 14 0xc317e25c2be5fa76324a19912fa07f57c2046da6e2ac6486489ba7a50b1a1492862b69e9251fd2d1710969563f8c912418625e3991b31a3f89ea2e9189e85093d47c9288f50414ec691724a17264830d4d2864946da6e26e45ca108ba7a4ac9293711e5585c56d2a2362a489294b4f4534c32869692309ea3e08d47d2509d2844dc6dace50d4109b94330cb98990a199230ca724a1532ac979252762864ecc34b44951713722e4f52367c91)))
(br 157
(br 92
(k 7 16 0xfa2f2a086515d0bf48c5045f8c60c69b88525aa18a483184fa7aa1992182192192a187d14238ada0630db29d4357c518918c920c5589b8b493748c4285f8ab1b748d5f0a72ce9688b8a72ce1868f99214123e9e8bd2465081928f92e48c45cbf0b213d504af93724627ca11232145052d50c7f052a6e156505230c30da2b4970a194e9688b9424d848c1d4ab102294328a192ea08c112d27a0cb25c50a822688324a2b4a9)
(k 8 14 0x29c1325d94a15a2952d12d2444dca10a12465e829c9297a0fe65850a7e19697956117544c08610fa504bf12514a0a726d372922fc5089195905384997e508a187a1423c8a32942825290e9e8468bd244c10a70a330426a3e9420a92accb0aba465d8509232fc1652d02f53725a53454af22849794923ea095e14e1c49a91732414a0791f4974dc288548ca12ea5826c7d0a22b44486507f0f25f89295291844891b16182bc95627a47c5442fd4323e3ea821432241ac5595a968a1951324c3))
(k 8 17 0x96aa657c9b82a49ea6e57cab030537256274a131652c8f88d15a9784b4b74940c62f4a6a862924bc48d434f41f53f0a9156538978874b450d2114346c25c53a5625e256694b494348c96a4a14e0a750ca59372be13d57d172842a69694b2be1b49b87f25c21c4b9762bc256388af8fe4dcbf0afab64fc45d630a12964fc9592526e54956032ca10dadaa820de45d2d0a146c46c2a66591b25614d2d2964849709109ea5a4299225212e92abe2565245052f141494b393f2acb753cb90558bc96729e2849f943242ac972156528a1a2e2be9b89bac64d89e93f07517ea188fa9e22e47c46c7f26a48d4102b41fcb947d4f0d648d2d09689fb169195611b2f25c85c91b47cc904daf254ca582be9e8fa9a8a94dc4949e85ea864fca78a499219246d1f5dc4a4a193507d1292fc25d351369b82e51f089524c90bf23e8b84842449b5e455d3515262cab58cc3))))
(br 139
(br 152
(br 150
(k 8 20 0xa32da32c05b2446595a2a21465542685692e5b8752e44482d46f51c2dcc30af912256a8992a69a30228712a42b62f8228c320c55850922234850852e40e227a5b8a11a357c852da2da46b622b42a42a4c92460a1644b71535c44687f47c16e4ad793225942dd890b91fc9c8b2ab82a25954d2b4594b52661465c8a512e2849193619628e618919472765c85a8b91792464d91f0de44844848c8928ebdb6a2b65b8ad856912d080de5a91224449da11d5251651122ba3664d8648b72ba2a44b8a31863f8bf2ae05f26d41272af85a8b992ea7853c7f05c8c22f8919124282d40d24d92e10a648be2856f07f07f5ecb6b4616a284648b710a1ac9f0a0abe2fc5341fd6553c918a28b2a9e959331bd1b)
(br 145
(k 6 11 0xd2b689d89d1dc4ed5d15f13a59485099a769e89d8ab16a27a5b9971972744689f28410613438942276528c31762e4ad1911425b45dd57186186388ab9332445b49b1724951f)
(k 8 21 0x191186409270cb2dc4e88d13d23e5dc2e8604a11bc910a1294a38644850b90b95142695b12f4f4a109716e2844585ca860fa48848ada28c5486d15d234cb0619964f42689d53454c5196d27232d1f32432432453c2f8fa65865a3e2b4244a11365a8448a501926592e29c4f88514a5b85b95715b2fd512e447cad06105b8fa3f9421423248d1362ba192b684d84d95a2dd5108918c224a886106116e1924bada18c2dcad1f40539925d9472de25c8915a484288612522044891a11a4a54d2d42dc0fea893d2ba534269922b42445c8772d44d85f91a55868447cad16e324b510a2849e952aa85a89715614aae82c65a8b295d2dc294bf27a3e9421565481f55d17b26650cb69274f4c90da11b5e4ae91a0c0abe2d4ba9332843255d0fa0ee2855708347c9d0c95345348fa4a050aae49d3d15747c2a44d9961422683eada1b44f54d2e541)))
(k 8 19 0x1c45b859136234c08892c23044f54328212d4f5291392823e8494504b514a50c8f847d2548c9b1410a886b2942c87f17e9e9612424946092a9d850c58cb705c53d0fea28b529e2152d11a47ca524250813e4da5a2f45f9232b41365d85da86252c096f2ba0bf12e6586b2460d63b87d12150c28cae97a9282accb04ad1f0fe18cbf25c1225f97a1965a8850a0a7a5089e8b73245acad8a08a095295868d5b4f45ac9b035a56a8a5aa789289291f48c4845fa7a32425e2fc508a74f495a5a14e284559231252d4999529d97212328e948b18c092950c9d945554b68276918c9156aaa7217e29e47cc92be5b49993b12148c515294f429e9e88928a96826c274974ec608a1894aaa1fcbe8a291f48cb511b0cb50ca393b2fc48c2d4cb2dc3029d94516e27635a5a276304ab494c309695b1514cd3d12d4ac23c4086c84ad4f23d4149412f4f52d3244b55f0909512769e92917211ead92d48d27))
(k 8 25 0x1ae305370ad50c5e4b9a762fc2fc9da625a44ecb905ea6e51c468bf286aa8564c32762e53f1555045a8c905c8a48a495a2e4992622fc4a49c95107f1216445755150c28acea622622ed6d30cd748c4841ae90a6e5249592914a978040aa2b594b2726b8a8a8a22c6f94127691891a6a53c98890a5632497a7a1314849e929286584a4890a6e4bc9595f296325331230d750c988505432e4a7891a522a29b9554b409d4ec24c971320f64f83e94617aaf88715e4bc2fcad037a5e5d82ec9948c2465d84d87f2b42fc9f30c0c69594b0d62ecb935d1f09e8ad47d2711f10e244618b9262485250494b549c2dc5a8a91769885085a88d4c42d4cb1523045d8ad2942d4a09252e4504970b530c14a1165c9b61725d94917a24c276418b510a24c5e98649ca289b48c4ecbf25a3251b)))))
(br 107
(br 134
(k 8 22 0x24e5046093d2922649c92114908faa25ed3f2b62b6ac93109c94e17620c9916a24c4c49c828d114a44c97d16a619821822ec09554529312174bc97d2b24e44c98657d2115b26255a7627246c9492752c292292bc8992424e51b1262522224d9560bb46d530a31fc46d4b11f544af9620990ab49d2114f4c4b49590ab4e43888d2529582e830c9094d14d5653b1754c44ed3949ca591b1465c849c98972658a6847c991729093d2824e49889ca221369491b09913b3045cada6d85585a8bb9224b84e454d3b29c26cbb099139136378309292ecaf093272618b530424e31d3916aa8860863849a526843058529a56c9912b0cd4a46395b29a4b4a706f2d414e9c9725882765557929e5c8a7a9a33c29e9d9820958de6087d11629e4b9262762aa56cb930d211472722049e94d1694a5590909725342f290a72242678908b156c485695250b)
(br 152
(br 111
(k 2 2 0x708bb)
(br 97
(k 7 18 0x24e02d8fe5c94b1761ec13e5c8e22ac4da460c665807f27d2315f564319729d88a92323e2462144991f55ca485da5a32c47c8784f8a197291a7617227e568ac9234ec912242b4304939260fe4891d34227aac86d11a2752902ce9389b2b45149d953286b69220ad2524885191246a2217225a0d2568fe18c9389b2a24744ea4209d23421e448fe23e4d87109493a538b936c4bc1353b1972aa5ecb98af9764ec2754948c2b52d24e4fce1)
(k 8 23 0xa4851c930a34bc51cab55c255392a228e9685da6e30404d57c9328e9d85586f1372b415a479721fc2344aca316d0b90955451d2f60e29688d136284850b15a45449c8e60932ed4509c9261ec4d8fe0c651c972fc1d4274569762852f0932f62ec1c49b12e60a462f693851c55c931827095f0ab2a6379430b915e28614724c3f972379111566589091f36c26e6599e3ad4f12728632c7082be3f92732c4ece113e2acb91d621e1721bd1f36d4112b1963ac4ecab13e14624c65a5e1464ada10ab4442845c88905099a889b6538285211c236c888a1825d211b62446093611c4fc7f11a38488ab20e21a4ac836c7148c9e9115a40ab48c136319272ecb104b89693647d231963789111d2849e88113a234ac8c11b614332d112241a4709212b41741fc8724e10e3a8538cb1bc4f8ab1b65c89e9434a4b5)))
(br 143
(k 8 20 0x1262faa18378ad12113b1863669396b50cb92ec1512244aa922e52316b46c4a44fc9d84a84749fa825cad661846a5612a13e94a3628626d231295445552130421c8a92932c28c24ccb2845b4ae89194206f30cad01f55313e48c61aa23057902b450912c489da82484790ad16415aa88d266425450c2b4b6aa259411a56a2a6189d95b22a24ccb0a795d4ec4f92f46c588bb5241552b4c317746c65a528882546694313252ca6aa25542c93713f5046252128a15e27e48c990af2841cc5e8468a32ec8913f0af2456129ea48a8861a921bc4c9371a4146a48c11e41423c94122a1eca4921246bc82ba8a937182a193f2465c8a793f4a4db)
(br 155
(br 92
(k 7 15 0xc12524e45548d8cb1234e44ed211b693893ada272186564609471769090f1b61b68d80fa5d94d18c56a4624624248c9493f182618fea1830cafa4213e948e203faa6455390379594e4a69060bb4e52308aa72618538c33050b1391235245249692b584a088e9824fce1)
(br 164
(k 7 18 0x46c6f484b121629e22c9c9211868a8588af9869184fd4329654c8e93b25622a9c890a4642ca1090a2a2860c628ca194225426c679432251b17606f33c539622429f8db2a60a189b2be4b8a8ada15a8a9223265093917633458a46888276545292429191d23632c484a12164c8afa9a09b16a285230892ec26c44a9a708eb)
(k 8 20 0x32c9b11a1343f896a8609b46ca695f0a128a9092b55485836c3eab63ac919321822645892d23a2464ac9691d284950a99434846194d246444ad0958f22c4691c21550a150479246544708bf5b40a1504c113b3853d13d13f09926d21216286aa96d0a89612444c95a1360f257ca7aaa196196afac223a9e8a791118246ca093d1b63ad270cb2364ac8e92d0eb57da511a13d265511111115056d216508285232aa1863e8853855902b559142585112ba304aa828667ab242c9792b2465b458a8a1428a94d23a384246708ac98232c5ea7a1c24c91215e2f42544ec93857a161125ea7a6092d1961b68888a9232b42b4959232c5290af94212a2fa5e96119a5145fa861421a84d0fa61430cb0aa224256875a4e28649c958eb1431b68d861a46aa860a1638426409b42c9910b29ca89270a2912254ab986608e14f539)))
(br 149
(br 112
(k 7 19 0x6743e8ab5244c93d12a274a6817e2e5495a5792245a85c885304508a38224bb15a5545c9452729f86f028c50aae2454909fa92a2885050a925352d13f4e4bf0b1272292ab88514297a4629aa083682e4978b597ea491221c60a3627e9382e4979590aaad24791253c25e5da4625e5a87b13d3050b)
(br 182
(k 4 8 0x28250c8588d0fa22456949)
(k 8 19 0x33ca08b51491d648d4306594926d55484a12520a1942264538a192a2249b0954a4389624f414ea18265431424a9820bb2ba919410bb282979471160a7a424e4a085524ccb2365c82a690947276574608bb2d6b089d8eb4e4485411870b92ac484cf0b918f4e5412d64ed5549c46829c4e443c4889b0932e4a74f4a78b5304388ad2aa15517929e9c9721234a4ad16a304b109e8370de5c8b105c92f29c5b0da31c24c6588a853d152442d90f11525c32c87aee13253c8e9825ca52b084e453cbcac25c95515a27a48ab212313914e4bcb928e2a6a78b52c44a5a152452453823c23c5793243c9725e53450cb18478a1ac25344eccb2ca554a492ea78878bc8bca2a538be15a9185e49723a534b52e423a2b49919e25ca49551221f445858a9e4a88e98290849822c5e8cb25c28653a2a29e49a421729188904b96a678455492b433c4492311624d55090ac2608304bc9872e53d2850b)))
(br 158
(k 7 23 0x11b47497044a3a52c2968ea76b484bd1b53414270a821c29c856a5a17625d0b0e111d54c8592d28e3d8cf1d62ce46c53d0b2a64bc509821c2b183f8e150c9f857ca693250c46c7d0bf12e4ecae897b022da5a83989d0bf2442fc9707b2d54912d17e9c8c104ca921e4408c113a08cad8890ca5d9c29184e47f2e43842b48917a264348792720bf384a1095304cc8b949c1c2122384c348c8e92d24e42c978ad1428a830d234a44a50f)
(br 161
(k 7 23 0xbb19a2f45f985149555390a78bb36d412421692f52919e8d85d83791203797a4e8c11fc5882f57f13624c668b12aa5085097e1862ec5892a1864f8708708fa2f4b915d2bc67a4613948cb695a28a5253f11b29a9696115549c5150b1492169790f)
(k 8 27 0x878aea725ec4594b28a504276504e12e44e51b27e4b49792715a15717217909555c5c93f2a6708894e4545110c34a5231424848daaa08e92d2720c349c972e4a088e9422b49f91521ead8952aa4442752158430aad9451553849d91d222484a092d25249cb090f216b382ae8e92d19e2b650ac25e47593f23643c8a91115f4844749515a55494a9e1c202c52d25e8e9452b27097248c48cad1235542aa9194f282889275b45040695a4588ae8922c2a891213a2e4c316a04494709948c2256f11ace95116a0e85f8a79722696d4b446c16254444a5a919421694bc91a8a2464a85a9232c62462465f8c3544a58b125e28a5c94d4ec25e8da820bf51d3f14730a5145cc6a52f2be615232c253d0b38457c2e42fcb11424fc2e44fca30bf2c418c7d13a918a71232ec2e52f0b942c48c4e93f30ce112322496a722724fd150448a148d111574a418691a422b549))))))))
(br 101
(br 134
(br 136
(br 100
(br 95
(k 6 10 0x9530c558a21420ab1423e8954c4b701bd312847b07b1312845b8c313128c8d02dd412448b85b9861224683e95e4b8938b6af263430d650bb1462452913f2aca5)
(br 59
(k 8 19 0x3887d17622c478a302d244438ad94ac686f085ac645d690a544c44d310a50d91265486f09da5eb6898a8616a55a963722269493b23a554a082d50b484235396144b4989211552824ed8524ed48c689694923a504af8ab22e1b4a588713b2be3dab60be3789794b5a452d13043893922276529430d2c68c68d94745ec5252723aa588e8de1b25946193944d3f65c30c30ca905492a1ec3892214e438ad8972bc0630fe618af2be538ab1f458c57c24c1ec871229fa4e226b491d0548ea9896a24231a9686123a4c4d08268adb1a93979091061a7e9389fa1650d2929561)
(k 8 16 0x2769394b2c6ad852a5251ca491d0b72c6a08674970fe1ed5f14161416a938529865dc45d5f2c610e899414fc26630d2934a5749696d28250cb29794c425c25d1d1860f63f8a093347c52c1223d85f5846d03f8c6578c69616144bc25d1d1632bd6922626e296938b0abe17524451c4cd4b2924dd29175282d4b422e64a58514b134da8b0af22c246d654c423a23ab0ad24ec8992765c530b5152142b08b68af0a909a3651d11d49c7b3521464757307b14e8986c88b15e28c1f4b51b465)))
(br 108
(k 5 10 0x2882ee9392eaa84ba9615549d3f19e1861865b8ab2da5f84fd4b4740f6a58928cf2d513)
(br 80
(br 84
(k 6 15 0x17c2a23346516a244988f613b1ec8b95a07f14d730298b7244244ad0ad3353f054ca493749ca0917106489310b5474518af25c1fcb093333c33c11e6795615e4c5171512b44dc8b07f21624cb51651349b)
(k 8 22 0x2625f9364dcb989115e3a98d15a48445c99aca5442b4cd1512cab19551651e44dc23aaf93126e3a898aca19a1352d44c0ea56c1e53f15a33db507212424e26c3e9410e6334a589a2b6b48938cd14e9f95d0a714b2d43e89123a3a84592ec68aea620e65284588da8229d652a21272fc0cd545254dc9f8a518d2d6494a896a27e2fd5d1a55900d25f8244bf1eca08ea2b5312421245040b65f9374c5650cd5444fcaa89fa822f8595691e41363a8a095e2aa5043c96a6785749b2aa4ec6685f2e623aa083aa7e282678ad56c4dc4988f2aa16ac38a30755745792504f2dc50c459372a628c4997e29ca092ea4819e19e5f8ea14433d730f617e4bb6a19426c9f8a5a3a3349391309ba4e3090b684184ad12729431c45d3f2b619f2bccf12e12d124a354539))
(br 84
(k 8 17 0x1730912165685b89d89b9554a4c323a2820a2194c32d60ea4a52522e4889485693b4dd4b25c14930cb689128245c5291d25ca30a52621b83783792226c27e20c579221ec678a60ee26c4a883296136489860f64b45249142c46c98a2e5589889206505726c136b19610fe24c9b99e13f26e3da16294ab0e22b53307518612e07a4d8e205446525c309860e218624c99b2e22c7b23a4c4690750c34c513029c42c61a921c46502d20c0b49b02d4749726216e3d92218505f4fd290c0a7ea884989b1294c4972b426e23aa89160e24b99e1751065049898612e939130be33c4d024c4588f13c9888d28226891294b5)
(k 8 22 0xb289292123a2fc899612824c4b28388eab483aa5a18444c0f225ccd15e0f256af26a49887211a248a58791312fc590498a52d244c79262cc804694a5f8c24fc5904a1561c85e4a71794c46189ba4a25cad2a21d42485685e4ad494695642a21943a8711a45643c8c323a1c84924e5a82889f8be11326e24c3a94b4fc4fd2701c92a2b5312ac4689889885f0d29396a0290ab1e4390772d42865a8ea29c9752423449cbf08d09695a19a24e968fe1564aa7e2bc7b2aa12718527e3887d1ecb50b52625545f07912629c2540e97e1dc4184c42c97e1048d0771c45a94a2ee114335790938aa554a895a1c41849507d0531543884989396a568ab0752dc5a4bf11a1482dc4f0e236c1908d0952d69383889530c6682bd635a4235310e445cb48a51e4974a491)))))
(br 108
(k 7 21 0x2724dd2726646c9586183e8650ee29aaa971324b495115d4dd29129055a16939362aa2d4040a4aaa96a22c4889513227e534b71461925593d30c325691594dd2f0a315a2ac4d97e26e2b2af92f2f62fc5b96d0daa5849d3728624e9494b1294fc2f94712727e4dd2f2e452c2925c4b51564b85f0b710e3d94d2b60652442a4712720f65083ea526484299e8e8558cf1924a513)
(br 100
(br 133
(k 8 20 0x29c970f62260f6454af1172e4999420f62bc5a45192eb082a56127a13d25a4dca191d2364b84baf25ac4b43b8da4cc1134f4b52663d92225a26e9ea2a0974f49994223624e48848a2a28499ae6a485a4ab9612bc11a50897184518772941332942d8c315e1fc5184747125d6108b8771753329e9630714b4105712aa27ab98532564b84b9590f664cb789bae244d692ae4cc0e29794a4885c4b492229515161049c974f4b083babe194b189eae6186b49572441731dc91454244a5605290a527649c2945a51d16e44c93ad625213f1bc610af25c9396a24e14eb089396327ed1853a76ad8898a745425c2ca2ca528724e43089ca5209716b29c4f30628c48a7e3b8252488991569f9870a712252a7a25e5bd15094abe4545330c2aa4b4b996964c2bd394cd21)
(br 139
(br 152
(br 187
(k 7 14 0x4ccaf27e23c898ab823c9faae54d6950c5844113f09e8de5841bd2d12d1549f95243d7b175286534bc8a72342824cca194d2a695846b0a22ab9ada0c325c5385588221c46abe2be4f5270a1095186458bb12225c4ec8a91a2acbf)
(k 8 19 0xaf05195e478970b715e23d5b14e1860425b8ab0bc15e5192b6a42dc2dd5715230c9395f5cc4bcaf94128e2989e89eaaec28a19271766e4c08a697e256088d184a1736e43907324e2685baf22da284939414545cca916423493894a2a3b89e93f21e4bc9989e8c32a64ccb7047b12d985bb4a226af9392da13f2829e9572ba4cc9ca862f64ccb695f226d081222f88112e549895e4226afa4eb0825c2ba2f8c60c68a8575b92354304558512e5d4ae93d2be4bcb89410e6a188773c454dd95317e44c2ae4bc4891a4e4a6a56b68ae8bb272b084885783d0914bc2048d8a61a45f08f27e4b8898a227a0d6578b08ee2eca52a42bc3181052f0d2398578a615e418578d62ec1d5332dc6f))
(k 7 16 0x9711d141184c08912945044b9865485d8a71411b4b70a550c5e41062b6284af0612866194a11b2a43a92e14a5588703592e1d4b709f8a563438826af21846d13f14a2e6b6943235414ec5dd2705b84894349cb88a325c89826448a4e1223188d17117149c978e25284b8a55052904e42fcb704c94a1b57b50456db10a95e4c497124e9d96d2d24a515))
(br 142
(k 8 17 0x970c09294c42c290ab62829f84aaba27e4a4610974f53b1291212c2a6848a7e9989983d92a1543284c48f176528288ae18c245130a08ee2443f8528c225cab07106f294268b695f19420c5f1314bc4b95e0712944887f0a525c930c293d50430294ac22948d812250529276a591b25c2455914b5241dc1954127a9f840a7202092abc8810b22d2388a590f2661345aa52122d285a43b8e2c496d4c4c32a425253460561142a59331492c22857715f56c4a55909da529b82d6b094956cac94d256908b0a72938a98948579760bb1f42a9260932e6a08724b84b93d4fc24c4313f05aa9aa59692b646cc304e4b905d2a541153126508a713412e9c94925251cae8912ae43c2fd3f1694ad7905a8c325ca992f236988a08a0ae65745389395d2525a55314130c4c51b17c07d1c4488815e46d032e94a9a3d8b5b1a2529f9791294c41ec4d4ccb7)
(br 148
(br 147
(k 7 20 0x548b530c122b087112f5248f848a864dc4b4af86116a1c577342122c8825e5856b32a9f95d52c9705ec915ac6042fd951eccf9b12baa684b55d17c16c30c4a88b16a2ac9129415ec8a2a12e2d4ae87b2c216a1864894a5ad7115308fabe2be52ad668c68d7326e455210529215353304bda330cd89950fe0a69984895d2fc5dd431534dd31)
(k 8 20 0x4fc4ec276254a096b25d0f266619690c35348a84fd3b26645458425d7727e2dc8a84fc9ba76276879770654ccc3091564a909109114e4984889595e43c9d96e1fc1225b91a16152cb98770a3a1e2fcb730c5189593758c5cc9baa621e4ac5b861ae64dca58bf4cd315ec17c9b90f0a596343cb792f31611a5f97326e9882ea4883b8bf4fc9704bd3f266b09c10e25c45109717cd4843ca4a7ec08b98a095d4bc999374c41312a4972665783089791a52a762c24c45e462d312ce9d93756413d1755dc7f4ecb494d14a12ea5972af817ea5a6212626617957c99a9a618ab11e5480ee4a95252848a2a8985ac2a45f86312a52a762dc16e48871163159585a31374844e59512f5042ee979212722fd3b1532ee8f98608f94a6194d1721fcac9152bc1412d2a5a5e2962dd954c408b4c4c32729981c49094a06a9891544d43))
(k 8 19 0x1412dc484a0a860a92be50d4129a0995651515f4e45648aa4214b5648aada618244c30e24ac9094a0b708b5ec2ee22d3d25c2788a8da152c7830d7b1dc22d5b0b72865b54d25615b58495a7ea0856d6516a2e4b786196e2bca68bb2861724dd154841320e230c7714e1325788d504584ab055a82ac887294455394ec09125cc3a924cc52899a9a2e64cca1a424552708b077256a081bc1d55d4acb09275941a350d0f23649d3d10f16d176ae8a61b930a4592745422a3b821caf4ac2bd3d24e538b08505812ba9e8498a729450c9da7e15d52c7730c282959713425844ac4ad4123649d3d13d2562696a2860ee8a85b9772a657c93a7a2e6a58295435842ca2a4a54ac50ca08a722a0ee3992723c0ea4556d28649cbb61d31)))))
(br 92
(br 152
(br 139
(k 7 16 0x5b84093618426cbc84396e10e5c45f94a1c52d0b8a5a26cb508d89114d2a57b09b5b446d5f25a21c0511d4ab2dc2a49704db1e21cb509b0b525ca38b71c42fc455a525ea1a820813125c52d25e63c1d44b8a907526c26c5b8e22368a84d84db4aa1a8250861825ca5186a181d45f941214298ad2561bcb709596e14c1acbf2be2c8a6aee15e2560bc9991b1bc298958b71642948505290a3b8ad2a50f)
(br 150
(k 1 0 0x0)
(br 109
(k 5 10 0x16e0b7164bb8478de8795111518c4f54313326c4ed4b)
(br 80
(k 6 13 0x2660bf4cc4d88b3466555f08b12ea5830aba12e16e87a4a0acaba9e8ab0b752c43d2b4bc4bd3714b054a5e5952b0958a90299596856d14a4552f5cc4f54312f12f4f53b17e26d41)
(k 8 16 0x13704896e4dc1a4998950f43889e89284587110e9996e2baa984f4b730c4cc5595727aa38a2b48bf8ae94d4cca1855a561869ba8212709154c3e9261d4c787110e144524b887f2661a4a19531b34ac43d5751c1bc4ac972ac574a1825c5f8d2a694a5a85486691b2a60e60934acb718657c56a961fcab24e186a18a184f543156288aea360fa3b88d85c5432b62acaf9774f5411691435752b12928292a1e24e2b48d9532b624e1528dae61fc52c9b90f09a1854310f0ea9584ac6f23649d3d2d52f137055a5e0b74bc5317e26c9992b50416a97a9607f2d42e64dc57af650c5cc9eabe978bf16e87a760b71830ee1869e8bf43c55d5114b5b44d81fcab1252668789b57c1564bd294dd690ab07726e5484f54b2364ec388c343c958559361565b8288a693d244bf1a55b5410529362be9e8498a513d2042989b12227a26c752a40a23aada2764ccab9531334f55107125e28e4da5612e2ecbf2d51d)))))
(br 148
(k 8 20 0x24221e5a887ad24bc49d2d0b1b42a08378a924e2864bc549270e21764d96a09324e59c49d212ad3f04f10e26c348be47c2d4a0893a5a4bc2f88b23c2a48584bc711765a85120c0ee4ec899331514aca943c20c2a4ab1165b850c6306926c26cab16e5f94a096a8661887926286288b5861a86388a89210fe4b4878b5aee9d851d3b029ad65e458ca90e21e4930b509949ca1a962dc24c1c4b50a217e4b47f0ac8c29d8a1ad2618a5a4a45c1261dd271252a46b24450dc513b14d0a34ed3d03fa762dca891d26eb98b197e26ca989b96350d4113b03492645c24cab2a44d85aa8623a5ba561364dc5a52d0991561555645584cb1e1745b8fe10a2d49312d14316abb8c2489c51374ad0b25c43c9b8122288245632269b98645d9101dc419222fcc314a5745649922e968b490f1c445c790571375a521055a6e43cbb8bf50515)
(k 8 19 0x56ca1abe0725b9270a51510ab07f17e9fa8227e8790a2d44fc9715f159236a08b521e5255b1512ec524aca4e8e825d1d0975445b94330225e50ca8ab244d6908da824bca893b2ca25e87a9a25e4ec528a196b2669f89fa26063156ac8a10b549499852a2649d55019936a682955b27e4cc5f42c1d4408a0aa20bf134508c322649c3088ea7a5292d12b2865e4a8a7e0a515111f534bf474aa92d4ec46c9b9513424f49712d1252849989b95685a7214356455814285a5a5353929252c1c45ba822fd1502950f08315650d154ec5094b36c5040a0a9a1846d28649cbf09d97e4bc6191324e5285fa2a27644c4550b24e9683784ac8519a49c2a90b2d236836aae45442ca32ac42c5f96925d3916a43d17)))
(br 84
(br 135
(k 8 18 0x12e558e629d6322e2dc1cc51cafac647c9309e9562dc8b95e12658d7309709765ca3825d3124c4c4a52f24541c4a695a2e6bb8cd09fa9aac8565314dc4fcb3ac6618aa816e388932c628d3f0b75cc1043b94a09e67ac22ba564b095131298830c9314aa08bcaae0a531ebd9474dd3b0cd0911943169d86504112252ca6a3a33424cb4a62b08b48aea9a262b0830d3133c9d898aa256a6612e0954c4b0831a5e26645c9d95109926645c592aca502d52f0a545d312442656b0a52665b82d53132eac8bc9633352b0d08bbb12594ac91a5a41dc478ad2d44c43c8b504c865184ab08b1444a91f58416a294c311d1943c8e21374c5810c30289862ae9da622948a8ab24513)
(br 90
(k 8 22 0x2820b7145311332c22820d2a5a620fe9d834a3a0fe24456a7e29a4c4710ca3d80de296d98ee14d26c7f11e2ac7b44c0931942dc1dcc28aaa9a4991749cbc92212650d410499221a84da6206f244418e228c2692e33c16458c5184d2263b93d1060b71343185f1c41311347727a20c488591a44d94a0292c093f244970ac97724e4898509153489b2212255496ac25a40d23b85f0c46508e8caa093103b93f1311fc590910d4308f60308fe4885f16e5a49793f2b4262308aa95a678308692944c43a86513428c1dcab0b087f2764b8a309122c65065134568b71441ec1fc50c6f12d4bc9883325c2585f12f0974c43d8128be1ad470a0a8e678a51c4c3)
(k 8 21 0x5185692742c9102983a92a19c308412f2488565915a42b2328fe1349898613b28e6192b5045444ac624288654cc4cc7f1312dca8a826445045446504754d194b1af629a9383f882141144328b242c9109508533c33c6512b14452d9112e04c5331fd415cc5187a14a282988910ee468b092b04bd61474aca9605e282b1a6244c85ad21612ce998524912c6a587f0b1a822949b57c04b936488512a2618a8a66186a08b594106b4cc5309993b5041ac910fe4c8c88bd88d52c614dc644334488c350489959091266a5aaa55814a9d89b16ea08f213b2c62bc4d84bc5846b105330932663087f07728cab030b1e1fcac8b7126489060c31bc859272761ec5288e9471fc710af85287f42c388c25a45184fc8aa164dc52824c9789bae64b95311a9389ba864cc5e424ca54ec30d690ab44c910610c30e211a9b8b5af2186378831561263d96914a24e8b88b24467b022165845853b1271c5510715052d)))
(k 8 20 0x13d5a46195119a878d25044c54910f1e44bc99021e4f49913d46d1d22a4c4898899415246d94212b4742fd3324a5546d94d1a43ca42087847d0f18caf052a82509324c40a0a1e52d2f2445689910f46c46ca114149416e87a56ac88aa9218625e14a36d6b24a4dc9994917e2ca45541312508528db31226c792f29082f225c992344d94310f624aa8b745c52464ca4a82604939374753b16f10a25cc089d951564b184da4e4548ea160a52ac4b8c326223a5a4979554844753725a42d390b707f43d29))))))
(br 137
(br 136
(br 117
(k 1 0 0x0)
(br 152
(br 100
(k 7 13 0xa185089149c17cbf15213b5a445cbda4e584b18b4a965e4998d08d0a2e30ca18b0acaa2ada18645c4dd272c6186a583e8af9551422a561674d48b54d4296af8af8a1aa645caa94b2fc5b5731332a40ee548952f2b0817d172a693a5a11b2969a8b526630d1d)
(br 80
(k 8 16 0x3da6651cbc95318e24a23a494b2abe1734cd6d26a2e65389a96d5e458499927574ab0b789aa963491d0cf09b4ed5d11d2a4b522e09b16913b26c69152224b522e234b68ab55424c548c709b2b25780e92709b2a4b29792d450c2255f13949c4d8710cf27619e9b95256a5a2f20228ea9d8ac8c21222d48915a3d9a12ca0be5e49d11711757c571471bc54c3342f91d25a2944e49d1129d84e8ea13b57c2348906a10c528c628e389260fa5e424a2893a0fe5246394e0f69b863a8e18e4fd3309d27e938bca2e5584e8b794b0fe47457d5d2729f849c3b5ec5189a9272d44949f8a32f61843783e96a3191733cbf)
(k 7 22 0x1364b492844986474b50b22542344954b2ba11d4dd3322e2d49695619e4a44e95a2da14b5b555056aca4a4bcb3a13334a144ad2922244a856ad22d4bf006961d49266494bc87d2b25ab3a164448510515b422e495550a21fc45d272ac1cc8d274266a583080e9525aa3a0710a42a4513342245696515215a5aa5a4884dcad12211246846a5a274bc85a8d24e481)))
(br 103
(br 95
(k 7 22 0x1fc0910c21fd892245e452aba34a938693526642be4cd272baac8aa94b5a42753907d14f27449c5a94323a4ed5d15f51c378911274cd4928406f0ea1a4a10ee488670e61fc5a8a309b04d8d249c9a83e88918ca127494a4a04f24e5742692d2842d4bd1945243e8b5176388275270911463f81bcab26c9501f49d1465084d8f213a9c8952042664881cc4b4928c212d1cd43142488fe0890c222e939224e4552b4554a581a49d2d45548906f2b4d9)
(k 8 20 0x4f52d4906189e2aa9695a1292b51707d026ca5a9ea4a6e2de0631e54b58424e3eaaa0fa5e89aaba2aa12230a5a2724b493a2e50814225413a4a49126d4b1461fcab4941e4b48e206112d49c910fa2942840ae4e9361548587f0379229b95628c619122ec1f4518af2046c84082549d0c31494dd1d2ac53cbd1392b4aa80a62b437a66509171860de92a5a15a1569b8f25482aa4e92247424c15e3583504f152a4922568152aa9229684d0a49221c4650af1563e979050cad09d2ac9692221c4b4af0ab07f4a47d1029283f9270ad24cb083c89226a448569520872252d0ad4dc17a28a4e912478a32842245688f364b5))
(br 159
(br 146
(k 7 14 0x2453516aa581054b2fc51c9da922866c88b8930890f614e112499490338734ec7b2841128b8de5f85088921c2241fc52caa912488a31552d42b46d2ac2fcaa9b2af814611224c912fc4683d0b2af8afa4e364619434b42aa47c8913b4b458c751b2274a9)
(k 8 19 0x674a191f0d1ab21fc999564e4554d90624b55545591726607b4dd2127252c8e8555790a50b513c28c48aaa4480c266ac2548af95523a57499ab24e52d28457c568c329e5d4368b5234112364ab25a156548c71762aa5692a2be26657c8b95a0650fa4847928a093a8a44aaa1123489994324e575590af933564ad12d2aa45d692849c8d92fc1122345090b554bc93502ec951b2aa8894b412a4e9796740cab0b1a474c90a394231257c8e959272ae8afaf22a6a785540a8412851712d2a4618d964454c554b52ba0912b4bf192475850cd0ab53c1568e92728657cc928e08718c216559221fc518bd11a24e474bf30c9988f91d2d4ae852cb52a45549b91f32a5149995d2b43242d452d5d24eaf8938ae97e324bca8e1272d49ba16216a793328549))
(k 8 21 0x31c5385f9222ec618509592724a4ad1b22a411e2fc5087d2ea274c6aaa648aa96a2da0912b5551522d58502697e254134ad2c24a46c8ae95205698e50842c548c70fe4dc4f1861f445c8f10b09126c548ad0fe3795626e22eaa82b88d09d50c45d8b0a12fe24c57d1714a255791cc18c1ec9b09113a558710fe0a145d4304524c4f14714b2ac2b17615a6c97e4483644884ecbf18621c5598b2ce6441f4509431bc234a49435e44948f143152b0a962662de508ad4dc2a46189289a47446a5a448449490f6aa96a16f04d47d4749985d11b50d4925a1c489089292aa8a491a2a405712d5b4a5292aa8a11524a9921864d46c88d16a192b092d023c9532453aaa2049280de4d9350fa23cab15e26a568cd11a4887b1b569)))))
(br 142
(br 133
(k 6 15 0x488c0855d49454525212c222a0af29e8aa92584484bb2b2176948a95a4c90810524b94dc324c5a7a33cb09424a4284c5a429c85acc90cf584a68584c92929c814a324b922ab08cf4a42856d4b452450890a525a925)
(br 154
(k 7 17 0x2ea14e52d871752be54d790a95fc2d26053d2d48ba626482b254ca5a624cca79925fc679425ac92822a364a124ab4857d8133c2fd315242d2a4ae2262b082fc3252d284a59254e46049f94f34a13d5a4214585155e45a8bf25a5642d53113f0a9b0e51d31324a11764e521)
(k 8 20 0x276bd850898a2e5c8bf1563641174c4a12922549288925214a0b507a4ec4988ba5a5f83890e2bd310a516a36864d3148448424d29091224ab0908ae5097216a6c82e53f030c512e4448b5252988991b23ac2c25092924a4c4cf1fd5f19214204994e2e68b8b518664847877295310c9194325592e222492843d251a5184408710b54f45c8a119225203a31e28917276b48618ab43c9685a8558a214a968af22e5c85c9420f61dc24c1862e94e1347113a1172bca132415e2d4224ab5a4cf4c55f0c93642842553124a224b8a7202565aa8e15e9d8449150ee619174c44c571117284b92920618b943d6913124a4f4ab0a69569694914b18f494b54a4284d90a100bab4a2e9e87b27630cc28ab0b21262683b92a12ada88bb424553132589094aa61425c8538af11e64833a495312d4538af07712a2bcc930c4f49899e05352d3249f88f2d22e53119e8b8d95eca9)))
(br 148
(k 8 26 0x2aa19ab49910ab12b15619133c534ab63c1ec8b2440d2568c35a50f02454733d710289122d209112a878895546f4c40678d28798523e9891a1563c848898848863ccf07a3491723ea690b2b407f2f4b4933262489121122b4c32d475a4a294a926e4b43880654946f0f212543c8d2922625592d2a42a471038a1e4b49b8892922ac990fa8a8bf24217351c5a4968858a28a8430351431442449b2be5f8ae96a0af8bd0fa9290b24e559370ab4b412230c2886115a2ad250c31fcbf0a92d4890612942fc710ad17a2d42d52d0c99675554d21e9097204a85c8c60955a50b26a234a529217c75a421c44484689d4549899217e2d4d9)
(br 108
(k 4 10 0x2fc0bf2b436922678812c204399eac96a4fd35)
(br 133
(k 7 26 0x2bc1f46185095f2d53f05f2642d4b90af61c57cab09f9931bd0f62bc42851584649421c40d5490cf4f44a84995a2e41c4594c91b4d0a5a35e15a30c284b50af92d4f4c90c92553f294b985f44eaaa2be9e97303094a4f4b924a33c56b0a13d2925652d16114217664cc08691229e99249416a28ca52e467ad212d2ad4d484549370ab1724e429213ab48b932414e64a5a26eb095d24a564a10a748515)
(br 144
(k 8 22 0x28a5089394529e13d2855329418cc324a15302bd5318d3d11a649254c42f2a994326243c61a2a31e15f0af8be31a7a154468953245c85a493aaa4d4156c28c957c1991a53d1222d44689d1729894a1724c4b48da09b4c44c95329e9682652d1692fc7b05f85f972af8584a1abe2aa0fa26a2855f176254a70ca938bdad2154469921729683c82aca1127254c68b93249692205094357c4e9925a4994fd171552d210a5549e93124a9a93721e57c27a43c469254d496932524cf04e49388533c33cb094a272b494245419ecea620cf2752518330d5905a55f04ea7e33c0d25fad2455352849c959292117234c90509365c8988953122e42e599272564a4a4ea382949885f4bf1924f4b909b2b42e4b2a5a13d2e49945c8792553450c22a33c192afad29e95929a03caf22d24e9312845e94d03e9929e8bb5842d4999592b49c82f21c93d272509152644c5254d53b)
(k 6 20 0x26e262b689893a4b426898a7a17e468990234914ec5582fc8d4c44c94212627a988e24e5150fa648ad12a2e42868b818cb490230c4394b25a43c46a621ec49826d312ac678989434ec4c95914252525)))))))
(br 143
(br 139
(br 150
(k 5 14 0x4acb08a95042dc998c9a42234548548544714ac5b88d325312d652c9c8988989412e461a2a494948d9)
(br 160
(k 8 18 0x50c710970b94a4989362b64fc26c9094a1728a91d262508909314d44845c94d13d4548e88ea62172474912525b84f4b73644e46c89b0bd4848d04b8b515d4c4a69721ec52935139454468a1a525484944e49092e1c4b913d2942dc4d95b30a5b41d4952c24f51d26a27214a909421ec3328ea6215b2e498a2a172295292fc1422a49c8a54ec668c328a2d42853144428c4f4a6a3a25e5095d115614b68950b74e49a84bac2514aa899a62142155284a526288898a5214353c53555484c9)
(k 8 21 0x9c89f89da22112489335542729da6229a14d53c888adabea193b48430aafa524ac6c89e8294a6a425dc95aaa1435156d0891861b53b15f1334853132444422422418e88a7254c254c92565f93155444464a520c913d0bd97e5c95b554888a8b0e4ec4ca860ad50c6484d97a509311b690b3602dd555152124a1212bc4f5453245545549e992618cd2624ad911111925b413f2225f864aee535432b64ac998888c94ed5519abe828a5caaa4ac998991521222a5111b21726496d0a94ec36c95a625a9151610c94c45489e9b24a51d0bf0bf534c295b14527e24a9da222a24a4d90a8ab6534295293242fc9c91d4554b)))
(br 109
(k 6 10 0x12b2942e53117a2623d86184c95e2525b8294b715e5444988f2e50f15152c08930d0f10f2dc4ecbd10f44443d4b25e2b48d)
(br 136
(br 97
(k 8 20 0xbd15a29498856aaa5a89509223a5185a91a4cc2c29881e8a50e29f89504ed332d6544a59434fcad0388aaa62c49991a960c5e91b63d0f08792a2d432a8211227e548988c393115349c4b89fa6ea48adb3215a4c5792d44dca5a5216a2dc568f215a4c48d09892ea08bc8a59371e42aa5688d2623352908912a4a4bb8468a5906144449151154dd3b5242244fcad22a5e84e97917aa097e0bd4fc1444fcbd2242c29da5224a2546313b27e5c45e9292a50f24427e112989370c48a227e9292e548294ad1e49c90213a16e294298da28a07f11a5b4895542091530a14e4fca99671529b89fa9e23aa0a9213413a2255516413714b5549d254b691d5845b4aa85f9615747114b2da504aa8ca09715116e49d3f0895dd4915e2947d18929611221e5548da6a2359d13b2c2ae8879412aa52d6d16d29e575274c4c9)
(br 91
(k 8 16 0x2725791d2844a8cd1490a123a4c5412da1520f25a9294942bc528a95554f15511b0c752ca1850c509525e4639332da1e53b53d0f1310af574b686523a65c11d4ec8d849abe58c15553266a7955524c915b050a3a23a8789f99a352529520a99435052719a554878f25e44ec244b54a42844b9670a983dabaa593315259c8ea6224e9f992b080f2aa80c6ada9250d412725093627613f2a5552ce1272a54b18e5682b4266a48934c49108e8fa3069283b17a4b83a89726c49464a2a20412250c4755325c998430c60ad24454d1d1271e49c8f615352464a2a5083c929294bf)
(br 151
(k 6 12 0x474758a509111264864a820a133465050aaa11d2d4759375242d5291310a5a62a9827942254c921c2b63ad491524e4495372b44c4574a7857a824cc3b15a63c3249994328227814b575534c4b5054a2a2d4528c63ac6f)
(br 157
(br 73
(k 8 16 0x57c972fc52852a622621d657d290f2294b51024e416a4a4ad22a2949889d2a40a92b53f14e18c63a1e1d64a8194a91d6294318671361c42a48794e14e294c7053922439120a526226cb515a1fc639872fa2923ac988a914a1312d4ad18e29d5507596a2945e89f95a8782a6af98b24a4cc8eaf2524bf0bf29e29d39284524538972722c24942fd4916a3f820c5da924e58711d19a5b4928a52622eca928a2554105d9121fc548950a52fc24248887284c9)
(k 8 18 0x25c5486318e1fc398a705085a922a98bf0fc5789b0a504b87e17e2a49163c7589b18e2bc8318717e13163d4b18f43d3305f9331363ad8f03c106318bf06497e17e41aa617e43d335dc1452fc514b5192bb93721e31c75a8633a2c6192505535dc52c87a622c69282a5314cc51431aa0aa65ac928a9a66ad8eb57c4dc031ac644953244998449352a21a5791021e45196a05926620c3ca821a45688907511214b2249b0fe2f61a57914b1e49a898b325a84c48a8a55e4a08a70b21463ca6e508a094f136225890a496a2b44a95d29e1f492a522829c83e853caf4c42448913115e5385094624e2c298976254c921c12e548af2861523196714604189e438a30972bc2965a8578bd1ec630972b420d6728450cbf0a5262454a18a331c57))
(k 6 9 0x14f1312d449c5fa864cc26648a965044a8aa94b08962417a54a8226233429d15524a10a10914c449c8714b474c9)))))
(k 8 23 0x652563d89728425cb914a4f54115f52ca6a3a324aa8af8b91924aca1a1e0a4a3a294a29424f49495527229a5f92d15f32498a6a48413a13f52cb5474bb94d2aa2346493713f0c94c44c4448b904953129a548b74a460c5448ea529fa968782fd251255249c87d15a4b4989294d4a192130c0a1324c1a963ac95a2a05c85c96e0f6509b224c9893716b11555cb09928e92154c14254461a2a2245496d053992285492be55494890a624e415b1512c64ccae89a94a98ac24fc505151412a2a49921634c4a4a9a5d49c80c95753116354463ac2624b5a528e84c418f4c53f2d68789fae22ea4c5290a8992a4898ac21929ca3a5c9254ec1523244a4649868793b10e54c26e9d89b9862dc3e8ad2728aa360a126246c958b5504097454b94dc968a894b17257c4c5412724b4aa961292484c90974a52f))))
(br 149
(br 138
(br 100
(k 8 18 0x2a4a307715ea1844aa6122146438af087164a70895cc2848ea5a14e49c1d44894222855a9608b95e3192914c085224a50a9a2e578449223785791612f5a49485386d4b6ad2a18b69062528e8b692f54d1712952c2f6b4a9e1172522e96d30a30a4691d5742ae4755328e50d2d1c53110b4841312ac910a908d1225789488929c9e8e248414e5ad3505585787a538b591646c46c9d474a10af265491d614326428e2d2655434c4d0896a9e49cbea2e574a68a6a5e0a5aa25a47124e42d1d1314a427a2dd1d484b9)
(k 8 20 0x5c81443345c9225585c9121c45847d15a25d29053c2e56918e3795605b97255c639563e88b4c42a25591a03ea6249cb922e4d454942a582ac5c8558830a52e48f13b59c568b392e13b42c558fa9485c8ab48449ca48a92164d4a10a1252485394dca189285288f01569299ab086695a54a525442393b08b87126a288575292a41e8a711a988585291462442ba45cb90c69888911a4d47d0b094f4a45e53b2644ed4314f2524bc0556e450da52d25c88d56498a422b24ec5753119a4d48b9423ad0f09489115d4c4ab27656c9084c52943c9a97e05283894d14517132564a3972524a189da164d52d))
(br 133
(k 8 22 0x161224644342969510ab983276a493d065529545615a4c947404c94ab08c928415e2b60af33c9f93b2d464ade508bb5142bcaa93d24a878878bd192a785a85aa764949996329e4d8a6857a8a0a1a8a9f9953262bc5154d4b4554c915b2b24949994d58c1f49e8bd26653428aa69934b57313f4ec4cc2ed3b5a45354f0b79322d44f415e30a4a58c9d83796a4b94f06f2150f2e44fc4794f142694c985a8c91932ae50a5a8e8534b549d210668b927647420c352863245aa5220415923d29544968a12a412e12e9693f14a5c8a92864a44f4c94e44dcd9)
(br 144
(k 5 14 0x15eac9691921421326da765340e25bd2f2e4a0819358c499725b8994a50f1d626c9391d)
(br 100
(k 7 22 0xa6a822247100e2158bda5e25ea9863544c495d5a405617c5caa22542a57b02b2252d4c44a45d86d1734c49996e29a2a44b80e2b0ad25745a5334c44c4aba5a52d6d0a31615053545c5b4b0a4e8e9432aa16ea484c45fa3a5e4b792729e2e4a19552928d90f)
(k 8 25 0x2852f50404ca6a528a695e2764c54107d3345644ca5e6d829447922624448eb12a2b44d4998eb19a5ed312ce55446a521225c94343c505391362a429e33453c58d412dc53d5128a19a4c88d1d633c5085b9b650d0f0eb19a33c50a6a51c9c93b4949692723a15e0914ec14ac195151541133334448a916a49c14692a3a4c41b4a18a1a622d44a4970ab0af0b74a541474b90a2a5209b5b49384ba4aa097e0a94a5550a32e6296998448b715e5749a848a529885b99a2625c85ca4a2a4a1a1e2d21795cd310b754c29455a6696a2e0a0a4a0a0942558bf02ad2517e5087d33d77048a4ac18284ab29eb5852ca10b72e5470b54bd1d2aa4dcd9)))))
(br 146
(br 108
(k 8 23 0x17e14216e67819e4fc652fa53cd091132227433ca12442444e97e5588705089b1021a45492952cb50bf1f4296a89728e8679110612ac5351749c22e0a116b1f491286678b99512c659d3f0914f4a6a4e16e2a21425e55f5cc678558b3abe2e65ba4e2beab94d0b7136ad833cab53c2ee5b94f19ea58ad8b9927284a7a3616e67cbb8a924e53d174754102e49711133cb49332864fca09352525a8889365344894b17e46d5511115f29a2be5c8bead285a6e2225043f8a587b2aa23a4448929a5a84c8aa8fa1644489506b2825e4b388896aa599e24e216aa826c7d10b27e4bd552d49707d1122644a89f9462e45b8971e42b22050b1614bc5a9292824fc275114dc2de54440b3a2525c89b8d602d49c52c9f94d2dc4a49b0d6b39552fcc3)
(br 136
(br 117
(k 1 0 0x0)
(br 84
(br 133
(k 7 12 0x938448cf24e9b84ccaf97b15e9d84d8f633493a5a15654414762cb3ab249d2d2928a84d8aa8668afa4e9688f2522928a92228624c4194923a30c7f09528c970970af0cd4554f0595642bc5f11515e4887b0a892e8e8ad91212a0ec278970c650cc314333d0f)
(br 157
(k 7 12 0x27459caf1331241242f09d6ec4884bcab0cf2742ad671334c58f048aceb184bca11430634a158c6549c45d3107f2545aa8212716352c8915e1144e9295542248a9594b45ec2ac2bcc352c52ccf0c328ca189aac631a57d27050a624b45f54145537)
(br 153
(k 7 14 0x30d3709baf62d651d670514fcab1371372ac6693f1942d4790ab20c1944491a262568988a7a6eaf84c48e8cd4dc4c4af2842dc61830d312b44c491061a628e85bab62d64a4af04fcad30c8e99e0ab4c45e8c48468b54c433d4314e2d23598644a1e1865b44c4af19a6352d)
(k 8 18 0x1861164dc2f4572c65444889d0ad09d53caf43c4d88a9370a1274a499a262262574a49774fca7abe11729e8793f5544dc5e89d03ba1e4dd155044dd2714718935226da513733493a5a1511124a4c32d412430c50ccf4dc4c412563030c7712e4fc4791a2f42451d4dc30c9d2ac6352d0268b70ca33cc3061a5e8e96a1861144e95f14f2bd170bba6253c2747316715eb193f23a1432bc156498b722e6692e1222bc4b93104ea624a9862e65745e8988a10a11e43b841ae66686a19a24c45d431152c261832a3a15e3b8f60af23a399590c62c22b4c333c474b68bd11d0a762c4198644a1e18623ac6869016447a3a57c2acaf58c9b922454bd89d49d4b))))
(br 80
(br 164
(k 6 16 0x2bc51c58c18d2446695d4fd4b09d50452d1514150d3b14122a2e62d44997b52c52cb194716e454a8a86bb89f817eb9b1a59c555474ec9895b57c24d0b49c24e6796b4cc5cc16ea590628c2b5432164cd2f)
(br 172
(k 8 15 0x22a24e4b8a392f26636c858c704f2accd0a183994b4cca284ea164d84cc9114b2664d8db49c28c8d03fa4e5689b94b13324e4dc9b15d4c46d8fa0b5136a58bf16b57c52d5b1334dc31825d0f42d1d2245782b68592f4b4449430244894cca18cf52c52c4da2a2864b4a593349c15a3d88592f4545e91d0bd224474cf43c27649cb4ace33490a6e2c8978a590b14b0c69396a08f22467a6611659d3702f0a619e328ab1122b453c59d5b65c25ccd43c47433c33d27262998af12714b4cd3b2fc69)
(k 8 18 0x8bad29f89da2a0bea785f92e1334fd4526c2964cc4393726a1cc43d0b09989e33c5684b8ca16e3d898a2a57ad202665b87f2753123a25c85ad20b44692226a29628a6789d92e242a793f22ab48c8a6226e8e93649c690499330c69383c814cab274624b511a2f44b43a9225449b07f17e12293825d271e45e4aaa621848a9511f41264cd2712225a988989560be4c57913b4dc8710f10f1516b433c9893f21ea599109742d8926e8e88e95d11a5bc2d44dc2fc7907945d3b2624d84da2a25c13552c97a3ac88255a4890ad27633c4ec99a9e11e4cc56a6249d9907907f15a0b49434ec7f0c649c858f23d83d8a221e13625e3f8a197a09e85ad229c5792e07942c469272a20f2a1a2a4c4cd)))
(br 90
(k 7 21 0x632749fa964dc8912e57c96a4e2bc1685d11a0d623c26a49d4b2251d0938c32865e48912e208618af03f99e15e4ba521e44483c8459129395a0fe1128e8c315e33c5ecc287524254414b2be13c3aa8abe89d8cf2bec6941524092a4879151554998b1abe5058949c24c9709727e13a25cc34a47d01547d13a448350722c2148491336a42f4410892b4cc8652f22bc948c24881f413c9d24e1a44692d15a524912ba4a531)
(br 135
(k 7 14 0x9a88d17a04989d1612b28a8f212a349333345654505ea9628a9f8cf216948a0a3a13a4492215e1551f49a8490b72544d43f9121cd2b466a5248a620790792748a84ba16544216a785ba6258d290970ad50c18d4b5640e64a8632864c48b853a9615489244c3)
(k 8 22 0x10629c5785398615a9486691509b91a26a318618cf26c5ccb70b6ae630d3b13515e1e466889252514c9a2ea589314611a22a252a5a6eb184188a98685825ec693129e0870cea498624c5256352c85a4e55859cbc8938cf56498865d3b1314bd492ad4107f16e2bc07f2245ba76296939560ab2ce449270b28588d0c311549c579310ad2624b82c99a15ea5ab296815e2b45b87956c9394125ca4a8613102788952c3093f1313358f14b49c968b5866a7e49d5b2ad330a1a6e09da6e3c93123abc83cb1213715e26e46a965152903e95aac84c49b23a27430c7f224a4824ca191d4ec2254b05554769418650c5111a4e8b9abe27690a92938af84d86789e30d4b27e0f64a4cd0c219a4a53117d2b22345dd4949d332fc91))))))
(br 92
(br 138
(k 7 22 0x4c4cb95112f26251ca69672828786322e26c9c85b89094d4bd4324e14b45cbf052d694c49c92756c13145d4146c2acdb098a8236c5b52f4ec4ec5ac6f09db4aa397d24e9b850d4d29e51ca896d2c24f4585372725250b1432622629791b07d27a9d90b28446ca48509314ed2d)
(br 133
(k 7 18 0xc23795143c2b4b54a489102524968a890f4842a290ab62842422c21e85aaa2878a11514b49b84840ae909ab2e62254f43ca293b1794b49bad213d43c9bb1e2a24b54924e31e9c814543c4310f5841fc9b484aa84d96a16aa493756c97)
(k 8 21 0x14113b1520ea5b8a6849d214ec106d08bda7616e949272a251d315cc4ec419472a2c984b93b0949365453128c5356b12d11b504262a097320c9e8a32a2ad8988b725213b4c47530c4e4db13106192e53425cada821d41224ba5229a9897e12e4fc5f86d2d5431291221b4ad8c30914fd4b45c9b8a882f92f1b69889492e29623c28e9484a4978e645c24cc352c972b611e9984cd3117ca915f1b445d43143484020d8b52c618584a8a961ad734a4a095b25ca193314b045a3a5f8b1a5e29e8b8a79b629e9994312d12d08b4a44a49994315c488a256a625ba1e0a88c22549b93b29645c52c2540ae47a9646d0f2a429a8ba869484cc4bc5a9552a41bd430ab1546da1e18c9389b2761368b88793b16a5fa624b4a483349b25a2a4939332524743f9374e489)))
(br 84
(k 8 21 0x2e61120ae1414ec97143544c7a6e45d1511546c4c4b51d60418ab52c65474146b992a4cc244266c78c78cd5453742c122668892a24c43060e620c914c41a4aa99a5684c45119a56426228b025e422561089164328668ad244c314f5040a29889319a1562dcb195e1554c439ac2504116618cd282174910972d6a792a12216462c5a4895849894108328224c5b92a8e828ea78cf4c41865cd3113f19a4bd8f2b41ec650612e615698ac208b30c538a31262ac4789899e44a6629e0ad1169896e51c4c5170999220f4458255312ce28986186564a38be1866789e9474744c54146c25c266a68119225c4b489733419e2aec79228e88f11530c2442b4af2aa23d5142c75a1e948a1)
(k 7 19 0x1561324ba8222499866a1e16e619b608945d310690ac95f43ccd13216e619430c3504759274bc5042650f26e49c9993b10246d3529210f36d1512242c1395042bcbf25a4dc998a0a3624e4b4a79690cf4ed0b0a1a2e9f93114f0730d298a1e2624ec9c9272b224ea0949454a1053d0f284968a090b4ec939371224c8c31d6908224c31363ac8a90b1229491d)))))
(k 8 16 0x1551364d429e2664ecab2942e4318da1ec2849709d942286668c328a97a8228626d3105f13315d505310bd1ec26c891172824ba222628a84cd174a40fe29e1223f9561c42f82094a50c8a85092e07f2ac8d5051b24219a2bc4c444951284518bd1860a154414a9d932224668c30f22f471066956112508bd0a511230cad1320650ad24469029a625083489225e4c95e468668af4a42bc9989d98629e30d312fe276b19670a0a6213a5793308930d4b4d4224a89310894bc4c56d13b1b44fd152e41e453d2927608b25c2523994ab98530ad0ad3341aca520c294575310b24a4334794cc58c09120c5115e22c47a62116528508a527e999720f614a274999222aa3c8529725fcc32dd0f))))))
(br 95
(br 134
(br 136
(br 137
(br 147
(k 7 15 0xb112612a4f8bb1561925d4a495f04895637d8b2f62b25da7e27e2ad930a48d94fc6498626e4cc575531be2be648bb0c19224b4c319b0c952c3fa8e2be8ba622522da57451d551554dcab15f5dc57c3b096296a981fcab1368d858889252296498f62be5551717660826c2dabe554114c109b2d69b8609262d46185a976364cf)
(br 77
(k 8 21 0x1be0f65591224a3a83c99a2342552907b1be11709c3f8ae9692ac348df2242d20d23a83f912af97b26e37d3f131242b2942024c3d1d4690f2224489292d44c40ba1949115e3989f8be2629c81d4b51161e8449765880f414c8b9652143792515d5bca104d334398bb12a6785881fca1224225711564a4538952942661f4ab09b93f5249c85387d3465ec5aa969d853d3333c2ac1f4cf14e19ea197b1be2d48909caaa8b8988cf22e2ac555474a4242bc8b4839aaa2052526645c19e2ac7d0318ca538b514b45c8909283dababc91d1691695e5313422aa4858d0e457416aae9710895d48b98d52cc294f26e262a49552e651c262a594f28651c5a9374cc90a522de52c9888b87b14e55d5d16a0cab6962af9821862acd9)
(br 161
(k 7 18 0x53c8d93126614a3049992d2d24fc3f94716c67845847c4c47f16d3b23632422c8d09d8c62349fa5ad28678a4a7622d2105b236a59264dc5dc25a52c914c4b486327e204679860b630467857c6331646c2847f1923d8aa92d12d2524e464a6233d3b08b91a1fc4b0d91224594614a304bb)
(k 8 18 0x7f0b48fe234ac9392ca508c91623d8bb1860129114b124c1d45594245c7f0a20fe31834946af8c91330ad26e4897907b18664881235310690c716a468458fe254618d916215927e4a47f2ee5a44f8a31264891217624c2253b2ca2ac2ac9109c956509290448912ac5e44a43c9564688108d32437c3f946af830cc92be2043f8c62c4a50ab12124c6c99e0b68fa0fa54c5197712624a4e56b28ebc9a11b24692922e33c11a494931252acb4894a9211224d3109311c1be4cc9f92924c3d8b114e33c4f83095616d234631cc262112a491a2a88f9461262361ec318cf4ec22418c4c4591f4309251625584ccab45c7f57cc1))))
(br 141
(k 8 20 0x891392841424d8b70559922044749730c6cad22725e53b19a1374752703245b464ad2234a0859244668ad272c08811421220ea18644956122518618be1124d86110208926c559421b8308af94311a4489b94212e5189b29412e2449b2a6604b11172ed3108e9461ec2ec51066a722949388eaba5549088e8b72424e54104189b224b286116e2c5312ac2ec4d8cd28e4cc4c54129655493a2e16d5e4525311416141f48b8b51623c86117932426c8b94324e448b38c2936c688b976141262c291d122518d94ecc10a5173050a6e28d6d22e1172857b060ada528bd92a17b2854f26c2841824dada5b89b81349b17b0fe2953728449921176a1850a4e276276a185b49b1cc93899a3a2acb11b230ccf)
(br 93
(k 5 9 0xaf18204fa3e6092d09893e9b9361061f45799215e23e252ab9213048d1172422d527)
(k 8 21 0x49c4a48b81ec5b9372942f89b8488f64b82445b94a17c1a449cc925c5b01c96e98a762d645c0592949116e9d8d6276408cf00d63f9222a296a76234890b7364c30908c925a2ee16459424529324a507b4c42b248a7e0aaaa29d8c913b4b48917b22eb48ac90233cc304882c8692946788930c6b50c0235292449b98656416ccd2be64c45d6950c8e93104a44a922122529170288c94c45b1122046c98699852464814c3d9222d53f1b2619371334c53b182a5817c50ca598253c9ba7622412e948d9112618af8ea1272dc6193129e47c57d4318c225171422946793614f0b72869d82dd2911a488811b233cc305b8c13649b28c25c2962244d85f0ad0be2d43248950d3109384899245c31a623d88112e364c319e4584684ed27065ca5614a4893a969b9172d20ca186b488d0c34fc4b4a52be505332443c86199233c508b1091304ab))))
(br 139
(br 100
(k 8 14 0x24e11b57ca107315655c8a9461dc5788da7616e1b94ec590af5dc969861692ad2b031aae4b4bb12d1422764749892d06d276998a794346cc308d9434ec8f87715e23637d3320c2be8d8b72ac16e5588d4ac22a9d89d8af234bb5040fe2669395655ca187723e2bc9d84693b1163045894b28689850c9d8ab4ac969131312823048d23649cbb11b02d902116309314ec348af30d3908991a4cc13150d2b26631847d4330c3f8ab13357c938b71274b529)
(br 96
(k 7 17 0x2e4a110a0b728c2dc5294249d390ee2762aa684c696927a5e4b9857abe4da26099a724c49b09b262899060bea86aa8832beb085049b4aca885093109b09b50426c9596e49cb911216e2344185093649c958af2ae9c898a2655826244d570a72dca395609b44caf14615d26d1f286948a788d2724ec20ca78a0a7613651846aa6a8927139028d395f4a394d4ec3352950c51c93a262728d84a5434c4bb)
(k 8 20 0x51c7f1310a392d4a44c53944c4a54126c2ec44c55a629384d93946c5b8282559362dc4ad3b2be49c3f86fa8614344d3309b15608b534b48b12dc9692746c0a69d9132d20b126d6d09593b5f4b58b128ea18ab24e5d828ca0a3e22a04b90a1a47f67c554a528e2829994b07f4b53b30c1dcb286184892d0a25a45096e2c455c55d2d1975049b46c1dc6316554430d2709b0a55346196350c14a26c53cb996e1dd1b2a249ca39560a98914b4ab21e28d2b02bc9b504bb052aae50c4b57b24e89a621362c4244989152aca09511132945b8594c316ea182622949b2ac4c4b723e9584c52b13126cbb4a4b9)))
(br 148
(br 108
(k 6 17 0x2864fc49c8e93b27c22c16c9b17249caa96e0929229fad224a55816a2d92b05a8b69d8c92dc9b96309b50c4685ba4e0c255850d3b44cc111d16a4954d1510911924b94d08d184c30958fa30ccf)
(br 137
(k 8 18 0x13b0c34c42ba4998233c1444851503f92d454911472624484d96b18c5281dc5395d2663d8a30c65ac6785a826c8324c30a4d933146a38cf0cf126b5a760a70a61265a83c8b62149b1464f85753b08d15726c9309f0eea383e933294ab3041865ac7b1221865ac3b89514e28c8b18264abe2d615c678558aca762948a94719e1821823292d15e0565a94726c2b28a89b1924c48b57c5d9620823040a33247b4844488a87b24a488648c325a52c4b0fe1265ec2b86f08b28cb91310a311624caf94b3246084851526e4b430d772629d8c61925d8214c314a4c45ac5553b3049b052c4d9472a6af81fc90abe4e53b1154b4931472ecb112133d431152620a509129cc315f31a4ccab09127cc90488b91b430d1514a9085a8b5abe2acc10a99561ec2964ccab2d64585c93e2ec528ac8ab26cb116b0cd116aa94b51c26c24cc133d27)
(br 88
(k 5 16 0xde29c26c28252d4328e33c5592516a9585dd3b1368f97616a93849a6657c3f8b7)
(br 97
(k 8 19 0x165371ec458a0a3e0822940a646949504ba9390fa9d8ab13b52c4b49d8a72922ad33050c971848aae22762889387f07f1f56103f83d94e2ac51a4252c9992a27624c5249da86143164208a312e22c8d4c424e9d9432244fc5580ea4b96e27e694a194b49c950d62864188fa1e0fa9b819a5b9274ec57a661064689d893898a662548f93f156368430fe0ee288ca1561fc8924410a938931274b416b4fc910c94553b0aaa4e2aa4dd431274fca682d53b26e289695444fc4d85545aaee28d3b47c115244b743c2d62725aca1a3e9d8a9ac61434ecbf92529a4fd7b15652c2dd0f5042769b84dd4352cb490f4c4484a18499165246f89c94629c16c9f8df244244a8858d412ee4ec48a424c41e90a1124ed2d4ccb9)
(k 7 19 0x484a093113624cab92b09d82448a90a5b8488b724c3b88a95e9595f0fe49cab09b13723429e559430a511a5b89113b286578448cf1be18c9b8a70de2e458cb99564da5623e0ab14e4d8a896e9587f3340b92dd4f4cc2825b8999265244d895a7657ca19374c42dc5d8b547493982024c454852dc8e8af4ac31c8d0fe5595f0a550c4d9460c64eca985740fa528af04f8c62bca724e53d434ec52cab2ec4eca326657cc9)))))
(br 91
(k 7 15 0x4ec648608988c12e429e30d4114f1862c54b14126d970ab14f505890b91921673058d16229e19e4e498ae64d8498b930d5f46c2153f08d992938534c947c0c1504b9173484ab91b0559266491f4ac52ca88929825c46053b0be0ca3043c8a116a13b5dda511b5a45a49da922726495957c2c448a9a33cd911b06197323e285972da648c11625450f)
(k 8 22 0x1b24cc24c558528ab17931a8d8908a144cb91310de284810ab2242e44c4c324429ab98ab31654c2ac61a366484c4ab19222c9c89719e5885c9490ab4f43244087b226448b114116a47c5193d24ca89822a21929f93b12e6cabe0b147ca3853cab0b133c0b15049b9829d89da628d833c5c89a27698a5605a96298a262826189889d92b505511b20c10b913959cab0b133c3a8d946c4cc51a7e47c32610298898a722e42e5851b28da7609fb1227ca48559721d4bc85a96222d31382292c886cd311824f57114b5842ac6782d5312c5592d68984c4a89722624885a4b94e432986af822c53d4114e14127e4987b26e33d6f0a72145a442a6625c2c4608a14e4214c357c5d92b4849b0378648ce1f45853b236292c68b557c57ca8a661924dd211532ec5cd2b09152d27)))))
(br 137
(br 136
(br 146
(br 108
(k 5 9 0x2aa4ed5f33c23c30c3899e1f4afa960b133d430472862be3e8ab11e112a5a7e136474c1)
(br 96
(k 8 20 0x15e2c44f8ab08128c28c1352241912a5b4269361544d45a49b335790a31fc245a524e15e2ec124ab1220fa518c70a593f1f4a3a661125a807e3e8af09a2963283b18e5583396a2544f80f6bca762ac9183d28c0928b9761782ac5d85e0191a1362be3e93547419a4a49b12914e3e826c328e65eca194613f048912a58fa3353524e24e5d88a22e07d12a9482ad5f2f6204891622922683eada4d813620455a962fa9f8bc8c23ea6a1122be4c5690ea6a4cc95947426c498fe09314652535053881574b69361fd5516c0fabe9792aa13521)
(br 88
(k 7 13 0x1272251713b22e5d936136348af09d95713b2253105f4fc930458e61125d85783988e976142578922741165d96a4d8398fe918484bb16a1422f4458479765785d95a3d8639271762741d4af2ac136514909761fc5a99e0399362acbd12a19412a4d8c4a4e9689d07f2b491)
(br 72
(k 8 16 0x14b1ec2fa920ea284aa84a87519a2b4692da4d4732b219a1d4790930679262921fc349362acb68a18ea0f69a850ab21c89e2be296334690f20d41fc518a24e847c98abe4b43c82f83495f33c9d49c5ec1a8c216f48ca48cd05dcafa9291830af65854b15f4c419aa2ad20c24c44c4cd55c33d3504699a2969aa669485e89d1562b44cc26d5f09b2ee51d4915f1c5271492be1f45504e8a397a5cc4753111749c13ea189533c9b15a1540d23d92714b55c49ca2a864989e19e08a3d8c31fc17a2ac9a9262741ec7f18489)
(k 8 18 0x24c9084ecb786724217c9b0cd1ec1ecaf0e6b48a49212d2458918c228a07b11a4d4c6aba1344e8570de24c67ad2484a313b0bc861334518f622c292c683987b136bc87509b275231e40f6b483347f04d8f64989d5e493804f5a4cc93a1ec938c787b5649b0e62bc1ec8b033c9b11a1e84d28c690cf0ce14428651c9313a15f274cf5e433c4d03917a1cc26946a48bc8c224819ebc98d57c2682969893a0d44d97904aabe26ccf0c219eac867a42348908f2558a183387315d27413c678b60caa593626a0ab18c9a8e61364fc3989e1fc790730559170e62aea58672749b16a1ec1ec4f91623a2b4ae88d24c29c2beaeada5184989a95604f274bc8730ea2ac9b5bd6904d9165642744949c26a18e2743f8e65586918489)))))
(br 152
(br 100
(k 7 14 0x63063252c38a1a66498a314551c1769689d17924c999554ec918ab046d5361ca38bb13e48cbda4e0ab0bb27449d3519f28d6d14515648ccd0bb4b4c2a2e1175542748d0a59550894d44693a318174894b42142256d1c449c24c5391a194968b28e24d4cd30c236b489d0c34fd1d)
(br 96
(k 7 23 0x2f244abe48c5884cc8d08517b4ec7d0bc8fa0ba816db108d715792243a85188d0630ee5aa5250c7d05d5c458a7636a1159304483488912a26c5b08a3e942af82847d1564ec2e826c948610ea3eb1e6944e51724e91aba0baabe49c9a832816d3b3262847d24e234890892c55d5542922662d23e85191a49d29574234a11432c59d1794dc13f26a1fc7d12a5b4539121d51d1be08d12a948a70b21d4328a10c24e4cd)
(br 148
(k 6 15 0x12a26ca19350b4aba4e8b512204d48b2762e927574574bb16916a1449d186388b484893a1555745d6745541c49b95a468674c3266254bc8b522e3e83e88d1174d4328ad33457489)
(br 88
(k 7 16 0x2aa12d5b49b0ca13f4b5434e424c8e89d19e2940a55b43aa722d43291d26ca111d1c44e407a8b85b5174e45a8a709f4749b09315d2da9c9160cf254ab15f37c24c8b89526a37cbb07107f15d11629c9b4749989993a08b574379762ac67a92b482d417c9d26c538af89b24c4dc99a4eac82d46f9170741369691d0fe37c45cbb1741222e95626a37c7322418e388a513a2441cc4988b1fcad)
(br 72
(k 7 15 0x13b11b54cab28628c5a493a2e11214ca584d4892ac4d8a322ebc852449c8961c5189309aade4b4a58cd5e48b16924649c4ec8d09d2d2aa856ab245c49d2d30c14949d8722e5a84d88e8278d294b4744e8b526ca2912234a48a299a29293a662ca18627430c6f61c4cc8b08d5e42d2b6a2e15a2246191716f5a493a5a09d2b49697922e1943a8892d40cf26d3326a8e8d22f2224df)
(k 8 16 0x1350e63185a857a760923e8df1ec4e46f11b33c1640e4af8a995f4dc1cc9d2342ba3e88d05b0c7234458e64481160647322e29427461225351330aaa725255d05b45c9ba4e55813e474492ca51d4905b1d430846817ca1aba4ea720e60fa51927224124b5044abe6f92619e1cc31c5a48ba6a5589aa9613a31c5592613a2ac398c72a68d8308f606324c289170f628e19cab22c1f45196a1266f8d215e27414c06757496a7634a6607f6dc3a95513a28e99a920a318c8b15545c11645c8daba4dc28d4525a2661170fa4e89f18e22d5d0a35bd6922417c18c4f8fa56ca5837a8665cc4896a4e08d2748b26e2e245cb4a669c84747504f22e4496a37c9b))))))
(br 86
(k 8 21 0x2c8c2ac81a5211650b69390e61ed3b1a424c5909cada2721a4cf061294ab1fca10a59164ed2904ec4a559342624b4aaa2cb0a07224e2760f6559423f83f89a24694a920ab2ba1f4948b2b083341163d89114a508fe3c8508690afaca4690204889a9864a46112d14226e2789d49ca483d8e628c7f07f14a158508724481cc48856c8b0be284ae93949c469120aeabea48cf59452c50d59242308c195731a292b2861272c884dd27614224458a305b2b2524b49a5244142b4a6eb68aa1294ec22c6119a2aa5b43e93f142524122b595d48c931022245d8e20a1ada23ccf1564dc0fa53ccf554ad8aaa7e6c8ad93f0931fc2accf07f48c1fc5f09319e48c6915f0fec281cc9352449c308720ab1cc3d88b0beaa8508a723e388968bb294b1)
(br 80
(br 164
(k 8 15 0x930a595f1551334d5692ac33857d4b1924f899aee4fc0fa09e4f822d472ad690a35dc5a93f4ec8906482aad21fc4693727e5586f2ee28827c55ab60a72ac5144753f4ec4ec9357c9b84484495608d1362d53b28c2349315d4fd691ec136c6826aafaa64ec93018c7d224ae9560a59262ac7d1d42249f0ab0c628e2689f19abc98213628e3789384da362ac998938ce1362d8428911ec18ca31f4122938712d4cf089157574908448cf044ad64585f1824d83b0f609d26c3e8aea3a24e4849b9165a82d43eaba1cca304d927574ab09ca3a0fa1164691d064d6d4ecad97b26d5d5e523)
(br 170
(k 8 18 0x62464afa4842424585625a0e64e8449690d21e43386f1f47f09695d1fc1fc2b29407e2beaea4e0fe33eaf9693129a8c6116244ba81f91b4dc4e893a4257c8d1471232f49d8cf0892b22d646d2712d6246fabe11209d49d215d446c458df28e648318cf5a41cc3e9754e49307d045d35246ae91b1220c657d4f0608fa4695637c5714f1235744d5691623044e95e2da2725745a8f63041bc4e5170c14d47312126a13b50c62d3515e9c8fa2464fcad9be1be489460f222c624969352242868b9352da9c88b96a0c4abe1791f4572ea2f20e96911a4487117923e48c48c67ad24e857a5a2721a44d5793121271f57d0e55d14f10222d5904fd3526e2de90ad22f49389daf2242aca8e15e6f8558cf46c9b)
(k 8 15 0x1849389d057d454cc5752704d1be9693712756457d1f048a5a122ac9752babc9121794d45e4a5ad28e8af91d4840feaf8af9122b29383187d0630ea4f823c892ac45c57453286679361222940fc4d88f2247306693645cae88512d2d46f8f61561ec2ac268df0911ed5b0be4589a89f99e62ca291f24e48419e9685647422c4fccd19e286a595724e37d5f11d296ac92628a16d5a4a2a6a474ae833a5a518f20932669d94b09322c8b95b096b2e4fc155692acc9)))
(br 164
(k 8 17 0xde4fc3d88b2da2861563c95509b17c33c6524449c5111d067986334910a29188d0938cd1ec30c66a46474c9046aba15529d291454cc5757909a2c48e8df3041f4518245690fa49c47829c9155449d3f2ac2d452cb124c26c3e93e17a5740faa596a91855491a4e14556c91885276a18aaa6a5b48e96930c2ac56cc32d223e0fa9a827c99ab69383c91abe923050d335a56d1390c5a6a1c5692464fd1d324156378b116a554ae89f87730ccf09994e19e5a847c9b03189b09e4fd5f2f63e92757417b26c5e49b8c950c7d6345f53507d1341272ac9984f2f654c7d0a71792ad4f07d1356d0c595d1f4478b51368e8df30489)
(k 7 20 0x528348a526c938ab2be1691cc618853241a49d052962272325790918ab2c4410a52ba2344e912b6845c61992388618a52be49cbe89d1e45b47d19e11a2ba112325692c43c8610c94e5450a52462c42c52d4842ec4e95f12629c8114517d2346f8bc8fa484c112d05a0e6b489d0ab1f45f4c9244574d908b0bb8c3127324a50c31273252305f33d2d0bc9923044591a1823e8918cf27529))))))
(br 142
(br 112
(br 152
(k 7 20 0x2c436a2ea2496a1f4428b68652c42e4396649e97907d1729482e52d1460a4c88512244a5b11b127a1893919a254124126ab8195572c42c47f1461463aa72224a1029c931d48b89f1024f43898227a1425254704fa8e2acb125a16f2c45c88da924e43e8751c925a2c4891be4987248920428427c0a4b113d2848909d9622846916a28e5d436972bc8524ae93b5e4284285794e44ed2d27a91823c9992646d290894d569)
(k 8 21 0x13b1495e4928491021a425a4cc588da24a9493d12aa68968409429c812a1ed4927aa68b0935285691250a1096a9a3c896b324d448ac22545e53d0b5a5a04fa5a3292527a30caf9475345357732225abe8be8a22849da9209eb221949da9ac284d4a3942142968329626145257909f25456ca48a492228c4aa7625a1f44ec6512a644c29792e45753315325a4ed295a48915d1290f2b083ea72276b485c92952413e92a665b42fa929292545c431a8f86928e2d64991b17628c5a5572662920bd3963c292b4a9a2ac55d634f4c100ca448b94b455d4d2be51cb195d0b914214258a724ec9ea920a486d2e45d8a31692920f2d289a142b6a724f49a8895e428c142bc94955cb68890a34f4a693549523))
(br 154
(k 8 23 0x508c5ad29d8b1b021763897917a29654cae846d7907130ca58b50d245caea765fc52caf1174848f8df4c448456c9b9152669eac203918108b5bd3d31246c8a94222a5e92d1923c814f4b4c0ac25096d27a15e224678faac83e8968508508508fa4c48946c126122b5a76112619451c4246c08c127a319922d46f96152429c45422e0cd5e455324b6ad252c9187f136509214e414252426cb52c245c6fa622620e6266559421c44c4bb32426210a26939585212c40288ab0ca45d69182588910fa3485089f831c4896251c6a53b52d3121e2f4890f29281125591719e17c4d94229247892a7247cd9)
(br 100
(k 1 1 0x149)
(br 77
(k 8 23 0x6093e5dc5dd170a499a4949d9715e44f45a89d9150c10a625a33839946318ab05790230e454911d45a59116a2d2644bca7a5c85392504889dad24f8ab14a5c8c332213e5a861916948cd95b45d311b20f624c6c827e55d3113116a48d2529245cc108960415e988b5584bcad21b2c897d19d1b222cbc8f21947d05c96a1f4a79172924948d81562d4894c48b915304b58b8ac2274a109f0b2294a391b19e06922c8b88b97647c46c9309d2843d86514e11645caf08b1471c45d8591120acb51172453115d4541122762d5294c447d492fa1643c9593046c962af93911e276131224929425f43c84996a684c684ec56449a5a1223284e53b15645caf0932d45a44586f22e37c5a8d213a0c64591716a50a625884cd310a14dd3d15f3656d00a34fc529722c91b3022662d6b785290a454a105c8b24a8bb57c073284454b91161f4214c31693042ecb50b945d5f0a148c9ca6223d21)
(k 8 22 0x6185848a885284948948b08cd0e21374549f92d24690af2246508949826243263ea7a5c8d90d94944f56d23e23c7f022a364ab27617422c7b12630c9488d8388da224b90509295e4b114725260abe16a918fe5b44a51f11ea48af9230ea08b057956b485348d9262a62a6b49330b14fc929561468b97215610a589120ae962b4a522d2144c311b15645c310ab0e6c084991519330c5a8a11be4885185ca2e2d4458c31be9085193d1060ea499151624a4c157c7f4c44c53901795849e8c148444925060ab62929d88925222c2acb14c4618fe47c2c4d957c2f22762ae5589da469884c4ab5642b698a9213114a55a525ac6cabe2469594b2e40409425e55f11e47c4485595b16a36a50a623f9391b2c4815622d5f1b23f9250d952461ada1c463)))))
(br 138
(k 8 24 0x15f162ac83e89e9120a312612646ccd13a9d82a95664850aba192164b129c9c94f0912e224c8f9869a8b6a4a0a12720de0631375e53b2961125592d0a109313e2ad812e23045b53127a5355f19f53ca732453c989622625c4c315a9a95d24aa48b9017a5093753c790c14f42b22f4b2975272bc94915a9189e94e14e989254840e29888911e24a50c1162bc4eaba989620ae8772b246a4a3345384955d33a29d311f4619210cd0c1262674a692d524c908f18627c588ab18215d51cbc83e98646c7f16114f23d2712d29e27c366565794eca38ce8bd0914b4c324a29430ca58bb48c60a8609b2ca668bd96949461a625c82e5690f22944f8891224b41941c4588f24b47f07f0e44695a948e1)
(br 144
(br 139
(k 8 20 0x25a16255c2c49b11a5d89109128457cab94d25a2c492b2637c2ae2f250a8e09b28ebc8aa1be49d73042942408c30731be488bc9251a92d2604a28bd4f58915a0bd5e4509623c8568a39434f41450811a4529421f44a97326c4198b12708d2b4ab0a122c534c116515a5d8c3555390bb07314a13c2ae529762f46f93926c558c9815c8510c9c8df06a22c9d8fe2fa2f22943a93b0a54f52314d4c447d7150c294618ab49c5f458447da91255e55f0bb2d45ac2b8be9761364f819a4a23e31845986aa85d89b5a41165e8960bd214ab8af2ac9d85d8b110232637c7f4b46d0bb13e24e55815ebea7a918a6a76609720b58b2aae1862aa49c9c8daa683fa5a5c9161443d8cf14a3042f857c369272e4750b92b52908b08b2845c83e8a34ec1f45f4528c12845a53b2ae5349695611a5d84293911623455927254c9)
(br 145
(k 7 15 0x4f44309eabeb981ec29624624256218aa4e5492aa05ca4e4d49311a2aca48a49625682853d2040aa559491442aaaf94305c962bc93524e36812649c7d4f42445293b2560bd49c9b284518b906f2ec5896a17b2621fc0da4da865c88d13d16517a524b9262938b5a6a6185285c9922f45883d893284df)
(k 8 21 0xb796a4cc0da488af8619162ac5546189349c87972149324554b11ec2553d53430c5d8c115f14550cb924e5282d29d92721e6089d031927294c917a3e8458a507f14a43cb911a244ad0569626786482be4c4b48fa33a4e90f16906513f1355914a3252d07d2f5610d24e4a1019ea393f14e2668d95628e4d84e8bd2044f852867a3649931284948349310cf2941a465122588c35544c4c103c8938ab09d95622c633247d07d19411c988cf2f21643c9220f214f2956f26213a4c4c90c91842949889b2145bdb730213e51d2719e37ca1064a7622c61a522f53d09f94209e8f6508f24c4678bc9821869ca4a0590912ad5914a2ec9c85293316a5a42ac1cd6927228c692842442a8f21c4585292b535)))
(br 139
(k 8 22 0x5eab606d0be5887083895e3d870aee11eb484d8bb55cb89610e12452908f94d24e0e6384bd2c49d92d2e21469f8a117956ccc9692241435341fd230c0a461e4b49363852925a56c9393f2e46782965555f1c215f2ae52d2347c9a9434a49d8a130455c304182bd99b57c55d434a49d93f0ab962b481a4479369684494249c2ba0d265d2d1424d84da8e2ac51d270cd4ec2ae91a865c8ae92d2864ec949c22ba1693049391248c709294d5314946c8c905796225450836a5e4d0afa3426693d304c49712c213d304ab8bd4a43529a9624c455496ada49c0a634a5c5572d628c55c6d296d09630c16dce10792752506336539)
(br 146
(br 112
(k 8 18 0xa48ab0ab0ad2e64994931a47cab92d14913e17127cbd11b2662ec605352acab92d2254d15f29247c9aa621129f84985251b28e5745193357cbd8631472acc113505a8a15642ad4914b266948948c147cababe4e47b09892627251827c4f1124893f149334c3019abc97d2dab094b0bcae2ab95d0c15655f0ae9829492d1294e4a685a869d7d4fc634a33321469ca921161311ec8102ba9faf2c993914d19d352522ae4e460ab227ea38ab93919a66c9315f2ee4fca684a4beaee51cc395f1cc4fc4d47313ec994699a762be4b43022ec668950a30771ec5f493304489c30cd176d3a7e2b655d2d0668bb55d995242f2ab8ab8665572aaaea9217b06922d572e4db9634c429a968f202f55c2daabaf227a51a724a523)
(br 148
(k 8 20 0x17a4e48f85748c4f936065534448bd13a2b4131515430bb13a2f49b1c49312b33c1fcab03f92630c4f92b0ab146288574ab18609f50c5e8c316a389120fe3689885345346d1943c8b52442ad6904584893e98a4617a2ba2e9624d9720e213612324d43272588458ab2861124da623188d0bb14623e4f8b509309316a468630cd28e918a350c13ea595627619b1765cc47c9f0468b527caaa3623655abe23c9309d92663d7705ed4d4c416aa58498695ed5d2729184999e07d0d0abeaa99709347d5d02d49f2aa11c559268dad62f6a18988a193e04f262af96a31c95a8e4d809e2c255b1e1dc13d1b0cd5ed5f2864e47f3041f4ae83199a47c3f824c558fa27c8d09f14e3885595e25604f4ec5791f26c538a319e27cb50510f22d41b45784d194b113a2b21a4bd08d1475348f93319a2bc5890f0c24884895a9a81c4cf1862ac4f49b0b11fcd9)
(k 8 24 0x6786457d5b4c12b26244e84b4750389262ac4d91217657c6103187313a498ab0459762749b143136579621124e56d0308732e49112d19a0935ecae962654a111a2f25eca48bc88d53418e136bdab23e8b119a60a6204695d2f65a55f272334890ac8448faaf93328407d4c40fa988b55b4a197d106534368cd22438b9211257db50af9128f83e95e19a0fa9ca9207d6045786123ed082247d19a27ca48f26349e82b45a4244ad21e48c69032b4a1446d0a12bd310f258815628c589226789e98230c33d6127e2da19e3044d8c35553936535)))
(k 5 14 0x2c42245e4e10b15a5310b15643c8910508a317a709721c29a8a692d2be594578912b29ea4630ca48c9)))))))
(br 138
(k 8 23 0xa093527252c11126d4924aaf85399238414629ca0a36a992b1725dc8e917049456a221bc2922e456c9ca4a9da8258ca319291828d3b13b4d44ed170a34444c44448ba7624cc903351114a2b53b1920c65c89ba4ea18494ab982157304b9192918608529922e51b1c25d845c1fc0fe8ba7225aa1af20dab69721f4b889113b4f4b08a089126a50c92a9209faea4f4b94c456824a2929d8f24c4649222049ca221222224d49888d56c4c45187b1fc28d710b909a9224442352352444531324890a488d2fa8894125a57c9c8889928d85c89284197257d3b484709868f8ab)
(br 142
(br 143
(br 97
(k 7 17 0x14918918511214427cc95245289fa629d8494892829993d17229a2e4b591105b8fe1ec9a858418cb714f4d53b30655cc94c50f091a924f45ca722662a22b6276a0a666487b13326ca5826c9d9729c92545c2e2989853125ad2904da962722b6a083e84d96b2e54b25ca684d94b2245445c87516e2b6afa466c852c989532da5850f2b612e45c3c89f2e425cb513648ce1)
(k 8 21 0x730b129a4896e15b25658c2dd33306bb93729622e29a31889262af8a52d64d83e8b92561fc3589b28c2a228c162a88c629aa48831722b6af817a9287516a142a083aa924d8af8bd2725c94d2dcd91c24c523099b16324a9816e3688911e4da965ac1c5171c249c9893e4ec16e51a1e092a1e262a98a5a2e1311023991221e99923384494c113b1829c88ba565244184e5172923049b1923d850426c1b47338517276136518b1abe5cc2c470a465d88784ecb91674a49e9252be48ce127226c9594924c06319a2bc3fa9237d232c24cc28c4fd3b2964cd2502a292a7e224b693106518c1ecc71769183aa962f29993926d11))
(br 164
(k 8 20 0x31e0c31bc4fad656ca9856c7315b30c98a6a12a2c44b8b5061ad6518ba08530c54d4d2623044596e2c627a1623483fa722a656c58d3d2fe4b48960424a5e5353565740f69ab0656c28c4da725155f09ab0233e9c8604894b45abb219a25a4e455d8f19ac089770c28c4b8349365d822c711832fe57d6349d2346c29a16e8dad695825427cad8ab2244582848928c30c519395a41cd531290c327c6cc7316254c970ab0d2608518214c325cb7059c4d2ac54c912ae2ec24e5584d96e45826b1e15628c5a8ee17a61a468d9310a323695a8e0bca46134a08a10a9ade1344fad21121b8a09821462d45348933e25ca2813c8909f27a608975a455d2303d19a2144b8e2b59311790b5534ae94525a948125691570da28c8928a33413e389822d43e97637d1b06351b2e248cb3a9a5dc60a4e4993b)
(br 135
(k 7 14 0x710b4aa65049d96116945cb914d5b4534951533044b49d85dc890abb8e2dcb6a7631863ca74a42765b83714255cb90b4a76a38b991e9885e92d2c2b385e9570b9182224558bc92a1ec18d314ec2c25c9314b55b04a567050ae6c29ab26a5744a58f16128217a94b0218d534c351c262b98c31452825ea9628e9986196355d25)
(k 8 22 0x5a838a5a0b6aa22dd2d17a5c9270519530d29e85cada4b406958c449530b930d574c5171752f2172b6931153146ab9420a15444c4b9494050840a763194715723c5d8b4a5a8b94b4c49393312d48c4f4c129a56d391171e4494608609724e5410b497a948498988771251235e49892656c5353d5044481765b42ecb924d3127ab48bc95760453c25c65c8b8bb15348d312e4668b51221352d0932624f492a722b62e43a93d024d3d2463c95d256b4858cc7a4652c998918b5ab654d3d29e2465c92d4e4988892842d44c4959726049e9254a448c4b94d0714a41d425cb12525c824ac896925aa69125ea3614b12d25c6084f569073284a9856ca12aebc8bd186448928304a724a98a728b84493b169284559254ac56c9ea4e27a94855c9684292d16a98898aee03925d6909a2d2276ad97a8b845d314ac25d2713b30449ca3a9a5c8931314cd61))))
(br 149
(k 6 18 0xa12c25440da2f2d092916353451cb095922460836a7e9293331652424aa68929571250932dd4d28eb58929592725b53514a5a48ba3654c9d91f38498921)
(br 143
(br 136
(k 8 19 0x1d42d59319a06e64a6213f19d5143d8a718e4849516a07b255494ec5e44853b1620f2388811129289195a0c129413a4e494a622624896b1760a4a825744e9172841069fa4a2b44e5314ec1228b89d8fa448448ad294294c948ca79462da1350ad2341f4a34eca524e33431cb38b38f663c9b09b1671f4570de56c2446089889b1422b4a507d28c9f09b09b2624f9a313b60cc784d85ab06b38ad2a65ba3613662c19c488989822153b14a2925785249b46c2bcc94cc20c4ec9aa6214528628ca592a6845789da665ac6316b2b6b08a58c194b18cb584ea360a32622a2a28795542554126e9d84a88948d4909884487b5253b1495ac6151b4a416e9894b45c22456825425d2516f2b430af21445284aaa20e22929385d13e1448908914a4ea761255e46684495a3244d53145c13a928a589da465689392a13b494cd0aaa769885553119a43d1b4a44941125689d52448caaa521124b97a4881ed25204c3)
(k 8 24 0x16e05e9369193f29a5c8c12529293127643c3d8a2817216d25a2753126d232861ec9c94f2d61829da4a4cd1721e3248d94623649856cb915b28214156d17091a5206d2465b96d29e6ca96246b589195b09b195351392ba9889ca760fe8787b0d946d2530c28c12a4ec2864d89989693652852a7609b4c4c58862be554968c909654c972e5170f617287898a6a61a420b10989720478da379362344a54314333525026c50caf4943c9410a513e5c866a724ed233044f492a428b89d99224cbb01ec26c2b6dba46368bd8bb6841ec4dabe31a23c5ac7b3262eca283d96b272515631cd1709709f1b42249109f21e26c5c8ae57c26a8796a61a4a54c998b59412ae4994904a44c4c32724f9412e60f22e49c94518609f57d292ae498c182d49f30cb74949995346ce1))
(br 157
(k 2 3 0x2c4c6889)
(br 146
(br 153
(k 5 13 0x2465097911251d1b17252c59d3924e5dca482921365aaba2ba6093146d29)
(br 135
(k 6 14 0x4fc22529177030d4b25c8b8a59294fcad9432f4572c6252b98d0a5a1454a4248890d22e4ac93522e186051b3a949712b61165caee5b44a55912958cbd1b453557)
(br 139
(k 7 14 0x5f2c69c8588f21121314e456d8157c4e46687d68463c490b10cd5e4792842721460a23d89b57c1e4572846919f0b628d2d0a31b724656cb88a8abec09410795cc284afa72c483e823c6d1a4b925212230ca192317928a55c369721862f2518f230e3022f29f8d267436891a8a9486dd450bdada1b55b504bd)
(k 8 17 0x1ecd9a86126939570a5b6649d5b0ab1462b64489c85ca824a46d5ac4b84e53507922452cb3a52618524c316e5645581b52916a2524b82244ba522523283cb121c4b88b9129524bd25a55d4d51c15628e28ea1926948b71292d6b99573044a4b98c315f505310b3abe5bcab9c709a97a2dc969496cc1d851868567167525793762ce388b98a18dedbb3e17917c4b94d366bd828cbd0bd0ecdb95730c12906960450a92b3ac60f61791cc4d8a4b4a458c368c11658cae94d31a245812f655cb6941262c786c4911594b45e82ed492625055707322c5254513c12a0da4588d2ac1cc4b0a31762b8258f624c3885f09107328c2549730c26a3986f0f64e59f1dd23))))
(k 1 0 0x0)))))))))
(br 92
(br 109
(br 135
(k 6 15 0x5089f1861864186b11e28d1f0349062ba508bd1562bc9987314625624a4ec56d4120c4c48f115584514be95a8f85696111c1069d852a3e14a8b85086f10c20c8b8c314660a9e11e256418a65b937)
(k 8 19 0x13713147c0b93f0a62ae26c518991861f47f11f4ac07722eaf93627c9f92f13b47d4311e136318ac82b42f93d12228c4d96f50c9588527e9d8534cd12b1f4694ad47c6c96e0c14942424f44e53126c8f8959211f44dccd026d5f2c6ad8cd2ce2dc7f48c48c8ba9606693623e9da46246ac85baa6246a584952351d5125e14a29c17a9185289da468b93614a48c5104c47747ca789b27eaf84d92b03991f1f49290d4c49f89593d48c48cbd2dd4102f5372469d81fc5f14a30415e3ba4607d2bc4993f13e29c535cc48cb71214f448c8d9214ac27652a9e18223e918a526c58c2baa0a624e448d2528a4f4aa92145c30491a96a194208b982b28578d64ec22e95829a8b91e494b993f48c4f8448de32614545c9893f256224a891e5ad4b2fe4d891ace14a2822968b9364854f06f16e26645c90a9e538919152769b821a99917057a6e919364bc2dc830ee59d5f12f08d9064cca722a22ead9231fcab))
(br 134
(br 111
(k 6 15 0x99a424e4448968c92d24cd2912e2849b8ab2264ac192aa9290ac93d4852d1125342bc968ab1029c8aaaa225aa58368ac92925c4494d5250b0bb1212964dc9c93629e95a8e23e4a49689745c4bd31)
(br 97
(br 100
(k 8 21 0x48449c5250b0a3164292c692d13e218408de10b22a489391024c54b1dc2da3b8d604ed21292bb8771214b42c94b42c379332625044f83f8968454774eca485a0fe2c896a9616a3789693e0fe27cb74bc024452a2a25d3b1fc389271294b45249794d52c7709142d3722ea1825c4fc4f912488449460948b5a4285a921c44549094b4dc4bc7f0a1a9656d2723a45c77048abe10c2624853d11b504878b652c6349094b4dc10e3b89f13459c9b898a9644843c971464984b9430fe14b1dc2d2eea7a7613f50427a4b9152444c893885a7a5281fd2909142c389124c52d29c1763792d27e29225a4f94f27e43d4327647448427822c528ee1c4448811bcb8a168982dc25d4322a48857ca1a5e1434ed1713f4754113b14328caf8bb4e44ec1631dd2f1fc53cb74842922454314b236a0825d4f2dc7114117329ea18b75b41214a4a749d1f)
(br 90
(k 8 17 0x8d92f52c2945914b14cd183b8de17c0de2d2858ee484910970e44c48eada0eea089894103b87f10222d7315927e3050b2fa294831294b48b8be82d0831653b07f1410772453712635a861215248584dd1d4ec1c4d928614b24e4b499a8608760c2b0ce18212e488a50911821ca6e28c57c9ba82948858a4a82ad84c4a545c9b09da2e4743262d6a19821416cd77342282a6a522049991b1b216b1364ed2924e4cc8da428f84c5291291270772a489182488938910e46c8308bb48409152c1dca521e4b52913c484485831260de48a162164c59913145d13)
(br 85
(k 7 15 0x11b2260de978b39130a74850b14b09144c9d9391b256c64531242938489312a42144cd211b24e464cc12622628d81052d0853048d87a4d84bca788e9361360fe52a2e5384d92f0afa925fd1d46d411312424543592d1222765386ca16089a8e4ec5114a13f5ad2d16924228e6081ca5eaaa522661491dc9e81647f2da9da5ea089d86f27e4cc2892707a5a4dc99d2e642d1d4dc2b49789da262a415120ca94dd0f)
(k 8 20 0x23a8f96b11611b504b589892150caa9732522528f9134ec2528f8de23e5b4a1931047d6b26c17ca18a923e978a48a4a5e47cbb16556c2ecadaa618d4a4b495328e36498a9607a11b1dc25e3b897abe43c8d8fe5b4a78a92a22be4da822a2524acaaa51d3b04ec7f10654cad837936a097d2d25cc8fa3a2d22449d8d92da4541ea164ba6e0a5a7216b29d292422728d95328e5b40a74e55b4eca093109b2ce8b83664da362dca89532964a54f04ca4e42c9093150c252a7a3e4b82b23b8b294322a524948d953c53c8915b2363649da7a4b9274bd2d))))
(br 93
(br 100
(k 7 14 0x13124e5a4a5a86051a6e4f48993e2424ec988a749c1c498a2e948298949572628ba5646c2864acb4895a82524ab8e246d2f049a6249cac93928223e4ec635b447d1d0810c19712ae4494922ab486114a4fc2bc2ae9ca2e24c969491390af55c8b2c453cb58102518ab14eb485296a3b8b495e4ec2d52d4850b)
(k 8 16 0x408589568591f092a165185cd0b4bc28649cc11472b244d691271c458858951644156146589692ae3b85b1e5290538a8a524bc9748442ca1889aae2522d24fd0b4e44089f84950b25d2114f15250d2f4b44ec5eca1a6e1e441853a5a04b8f21852909ba5208f42cab544408c12d2368490b10c15c55752c0372a4ab11b2769ba6223a50c18d2f22e276548832962564bd2d08e92e8da82216282276a88b6053a769f8529260968b68591b28649c974842868582da7612d485130fc14311e26d4b12d5049326e45d31090aaa1264a4a8a5a26e98824c97a6242d4b12f5055713112648444d2d52425e524969514c425e959174744c4a892722e9d89da8644c1843aa161374c4524288aba76a88ab93b4acaa842cabaaa4fd2113725645ca389b5044fd2d13144d291dc42c9885112f5c4a894122e2688e84bd2927e56d3b47cb5))
(br 133
(k 7 12 0x22a4942854b4e453cc11512b29084891514e2b29692b2429494313911d0378be2725586d53d691694f4b994b3245a49684d9560f223ca79294941fc96a2e4b82864789590624a4d8ada2e4b8a703e92e508998324ab53c8ba7e53555)
(k 8 21 0x1424bd3113163cb289789791e29a4bcaf272a08d914129c1d4538933244ccb594f26c9683a81446b4b42bc50a8229d1714f25e49ca89211b2aa84e5172422a28e88ea7e27eaa8979929d89884ed972a697897aae879569591f2860832be4b4096a9e419334ac4e44145cac897a7614e32487a3a5189315a1774bc064a5ea990624c99a9e29e8e82309311c12653ace5cc0fe43c256439425384756c4ac2caa78a72762b493a5e4746b2ac2ac1ac4c47525a2ad1714e22c9b0a112b3251f46c01aa2a50414e072149225544c4510a73246d14d1044ec429394841e48b8478fa2824eca70a743c24ca9304014982428d622c214a7294ab0358e6364304931463244192e9591f2864b529)))))
(br 137
(br 111
(k 7 18 0x13105b2053b13b54c5286f05893e484c917930c30c83070a765a8a109c82c4c929c4d896a9a4484e4c928a26c8e93d4fc90896921294294b51428580aa5284493e214488a114d28c5785352130c4853f3245aa2e05d88b30c3188f27627c57a622c43c8a1050a622f49d84f96a5185cc509162b64099213120c48ab211e28c324a51621464f8ad95e15e294b50ab94a61822c7709c3244186a0c2324588da06f27a4c4a32852108938523)
(br 97
(br 142
(k 8 20 0x2ac13455a5a5248f8a590f1e4294b51b24e41c4bc898a9291854852a1e14b2a49682d4a92769193f13b43d31049a1e2d4c11b216a215215ec2d42c87d23e15210ac896143c2a424652c9d8ee0ee969561c42463b94b23e4b4304932d42a44288743c0ee46c7f29c2ac2a52309e9524ec4996a2982d83795614e528c614a4b4918969563224283a92324c9d91f26d310418fe0fe2ad2325a2d487a423655f1920912ac6093f16748406d2ac5aa423052301dd6922a3782ca7e64a1613b27c23e5d88710a2d54d051c6d534548fe23e2764b48f902276a38519269881025f55722428d6b0ce53853c6d07f14d47c8910c25a4f8a307e47c5e8a756c14e9d818a722ae9885aa92214c115348ce1)
(k 8 16 0x12916f14a25222e279365a87f12914a558c1055a5214a524989922f52708543c25a3252921e9d8a193d14d10a57c10a3f8af8ad2de4e49b13927c7755c938938852442acbd48c0aa8ee5a810a3faae9194a0d45388713f25a4e44282aa4296755c488bd48c48c4b4aa96ab794f1b425a3b93d32460a160bd2245185189f0fe3683e9820e215a54854902146708bd12215227cc148c1529883e93d304968afa4217a7095625226237894a3e3843050b13123e918938ce2629f8575291c24f4448c124e364908fe0da29a15294a623043053d2424f96a0ad2a47089497a4b422d4324287a4a0de51c8593909e8bc90690848b022041063f9820794849f48c1dc24460956a582aca78d69681353d25a6489ca3e04ec7d4a55f18b1aca18c943c2b49ba6238515))
(k 8 19 0x409360ad4a41f85742c54a4a15e0fcc123a182047a3a48c4b5252aa4fcb117929e45c92982859272ac0b11522ac4d9061942a4af13e9181bd250fa23c55917474938a722a988262205231bc1bc7102ad0b48c4daf229c9394f24a9085483b92602a8499829282aa9e858a92ac790568a38188a54a427c4f46f48c9b1a127e0da0dabca4604f51ca542c525274842884786b13d42c5484786d0fa2a54910247d1d061224126528311122be9284ed694a424a919290511a44989e94a45ca915f22e27c94a8624293a625a82c467c51ca5484578b49214a4918ab921454624811611c50b0aa4c429a5f49b9234852732427e28e9890e098a2e21c5595312613c36a96912478968a39123054f06f57c2a643a3e8e89f94913f4b52311d11e28d2913f22e538236a995f2928e8932b22949494727ce1)))
(br 111
(k 8 17 0x1291652e62729da565544a54917a0519695b49f94d2aa1462ad3b292959294b413628d3b29629e9782acbd051a9e2a628d492724b96310655c0ca29226883322448bd4b42f2545492da34ad247c224224bd23e694112264654b45a84a8a226654c5f10212a2d2328bc8f2204c892d1b54d0851474b49b834a5e28e9d842b4247c47c1949725a17c5196e98831695a5a2da9d8bd0bb47c4ada9151644514b4af26149b93948d1d051c449564b54d27e29458c8e976554a192326247d27)
(br 146
(br 97
(k 7 14 0x47426d4115a4b454517013e36a2e4b97a0ea45d270bd4dc97844a7607f22e8d93f2762f48e92f48c25c0fc4bafa4bc2a4b712d252188bd23617d174a88c1236c689196a8f89788e9262828f8978d214b4744fd1f4a418f224ac8c7aee24c2b844b0a5049715a2e65197a8784a54d05392e5352f09717c12eb38631bc0d224c971fc4744b8498fa60825c2748d0b)
(k 8 21 0x3192b0ad06d15a5b88945c5188b13604196e56820cb74b49484194912d48caf8c142c16f2ec3a93f29222498a5a1fca312f4ec6909726247d0f09692e5084ac8f1822dc9d95f0fe4fc8f9261461ac23c9b23e24cbd04e4a31060a32848788b17ab09331265b85d9364ac5bd0b11248d1d0458931945692b1120b71bc44a460de1fc9b23e2de47c6305092b21e51c498de51843cb723e4382dd2d12d28c3fa2e8d824c5da3616e9685e88da824751f25e28c9d858cb733a4ec449731364b4398a345c24ca127c2dc5090b1265388589591b11d225490fe4fc878a110f2f442c931364ecab))
(br 97
(k 7 15 0x854c44c44b89b9124a549037893224b596d26231ada9294b425ca697a23e1029885b92e0970daad8a30f261451c44aae4284f97a8b85843f90a24c2d96d12910aa498208925a3fa4617f0894b4498fe1bcb78448c153c9185254f17a4ba162a22d45a4890585375ac14f2f5792763068fa521292f58525c53c9b9615b42da53d3b2e66083784991f25a4f8979475ec4b5174c50f)
(k 8 17 0x2da12d4ac2849b0b11941463192615294a621362f4285311314b4971412a256c8f92908312e1365189c8a62522524b8ca98a2e2a6614a089b48c2725ac6d16b25c3a92912f48d4915b11603f20c6d12d17a4aca3584146b0842a3624cc114f2c21291534ed4f2c62a2b683294f5cc9705189f4ec25d2d2ae28531054d4f4ecb998217124c30423c3052925d5347d0f14d0a308704b90a37a9ea496f02f88321d2f05f16c9185b52316d21c859312c29681cc8b25249c9b8a48a6a5a9584f23c23ca792318246c1468d92325caf8afa624984184187308713123ca34b51702049754cab8a913623d1f05f18f24e51d2d26e56c8f85b27cbb12d0449469889d98243ca68ab12625ca7)))))))
(br 137
(br 117
(k 1 0 0x0)
(br 100
(k 1 0 0x0)
(br 99
(k 6 19 0x5bd1129618450d3119a2148e9152449c921102021d1142ca189f0ab33c2253b2b48a93123a45c918a72844c81214b4a5a161568895a2164785692a15abd96d2c49a8c1)
(br 134
(k 7 24 0x2bc6f24d0f16a2924a427633cb51272964c426648857a6216524cb58e24ec8fa1e19e8882d4a68d247c579154dc1c49ba5a94833d2d1064c51713f16a8595224e29e5395616a40898a72618b08b52644a52111116a508948a3038847c4786f2246786105a8888889490e45d312a44d87d2d4908ab2ec1468884cd2928e4445195643c388bb2c41f4d9)
(br 80
(k 5 9 0x25a4c41465a89da929a898aa60f69189896217a85939)
(br 74
(k 6 11 0x19414e4989c851a363bad22d2288b48f214e1a4136518a91dc4a429ca90f22451f13e2ad2514d1220da9895a618b1)
(br 148
(k 6 16 0x448a3a6213e5ecc115a294919690c109b29247c3045a86f152a58a714b43c9ca4a0bd14e6086915a47c87aee29627413cb521e276569274c44f49dad248cc302256b2b24d4919862b4ab12514b51ca98ab15a48c8f)
(br 111
(k 4 6 0x5287b0bb2240fa1a4b54c4a9923)
(br 97
(k 8 18 0x14b5a45a89894b19114b5a4895849a95d23613b13b5a49a8b4a3657489014ad229d3114b2d54916943c0f29e89f4e42f66081dd4913b19c378a310e9f8548fe0a94fd5d13f4c422e6087f3321a4988cc9322a42ec8955c2be2a47713eac85e898a6a8d814422465244988812b22865e8a30931712b24d46514b4749e95218224e32afa1521e84ed492624684f46511a26aac932538c08c48a911f4fc892462aa988aa841952c695a13627a608499522b5394940ad4fc4e52331a5242469e9592164d84d0991c4a6a4a1364753102a56145ca695909f4ec858a5a3a364b4826d6b2b229aa98a7ad24c4bb90b2464fd492252d)
(k 7 14 0x24623c8f89f25a45c9b12314e292988fa0b65a4136988ab08bad29eaae4d429c91a5a16927c96a3644860a7215612d2251700b6918ca2f827e32aae608ab8711b442c918fa04927ea48a9634149216608e20c11c5612b222c8926c51851c9f8be48c4189f8fa23cb50a30990da4e48f15b10c1bd9f08957c1b53f098a2e5351f2b525))))))))))
(br 134
(br 142
(k 1 0 0x0)
(br 147
(k 7 19 0xbb05b89da6e29ca908a986968af19e18642c3697626655a5228412214a53a1647ca193313109f96a2243589693f2ac91099a52594408ab26c27e48a3e6181dc8f9865d85ecbb2c41268594223630c998b533d1113b13d2d52101c47b26cd91b6568c9)
(br 86
(k 8 20 0x2ec8d8a911f117048ab68f9521524d95f30c959310a785ccaf93318d4fca950cc31b62bd2912948417cd90af111111088a964195261ad205b9222364d87913f42c508992562c46ca96558928af16a2ac1365897615e6384a420cab1114ccb1102224488af1252842165598e2a4cd09b28633ca693b1764a5310668bb50c3349b0cd2ac469b609993b19e5489b444af8ab1324e413e26ca68cf27e4cca914e2345791f05589892f2a49d8cf444529061524ca522229089f844952859869b8585590c72c44bd4f23e4cc26c6191f15e5d92110b2848b88da6216e4c431ccd05b94e4dcab14f09b4ec53d3301c9369899e19e5781fc890ee09e418cd0612d42349989b8a596a4194313633ca930c15e548668f220430c8911e29cbb4446ca5a095a5e5b85baa250c2625b9431868b847cdb4a413b24ca72a50f)
(k 7 19 0x1c428c55976262638b7097a9e25e1253049786093357c4bd394c4a99474dc8b8579395044c49792b564286989620e222e4c54107f25c4482863fa72528c109b22e5595328e26e9799a04294a1e54129222414cc11314dd3b0a89592bcaf8b119a8785455927227a5650f15926c4e5550a4a622821be9c94a3054f2dca112f2224ec578a5102264c3))))
(br 86
(br 150
(k 7 21 0xc0a16a687b1d69289927e49c4bd232625a49c85844ca4a2c2549352d24e517085b325649193d2d24e56b30c14d1dc4d87324e5dc5393109706d48c448eb23c5bc4f1234fd2531e4d40ee26454a4a9794f2ec0a948c9d92f2b29294d0e25a4b70544c3091976bba2e22eb5892a5e594a994d26a8f84e5231d68d929)
(br 143
(k 8 23 0x87951123027d3b43c919329a9110a55144559926214212330c8d22415e30c4448d26a919450b114298a92133106262ae8449862f44c85ba769194529e9c8e11523641b687a522d4aa83d8244b748c4d81ec7f1222ecc334a1b48d84d89925211a618cd36c27291961044a2e548d92924457d0e126250c8d8b115e2dc919111464a50f18e12330c668f211b384938b11462bc6689198e364889420a943c9192f2224a46ca6e026cb748d1708624ca693b25e1cc5391b25c047a468b89712627c5388b96e29abc89aa1e7094f2762bc938bca625246c9112d5251291425dca788791a16e5789b262908eb)
(br 83
(k 6 21 0xc31d62ec63a6e2d41c22dc63a4a2ec8a91145c8592b09a1173840872a4758cd4945894b15642c7725245488aae26e8d8930eb43c2ac948c35241868b8eb13649c859392364548897a12e908af)
(br 146
(br 167
(k 4 6 0x5584453726c26494935106878c3)
(br 117
(k 1 0 0x0)
(br 135
(k 5 17 0x2ae618970b72f44f84494608912e5e95650cad870a6e0f6958aa99a1dc0f6708bd16231ca12424444acaf)
(br 90
(k 5 17 0xda48c8b89716e4ece10d228498885a5213e1bc679272768d8af29236490911)
(k 8 28 0x7707748d570f625c1dc2f4890448ee5d89745c55c3f92627c0b69f9314ec2e632a3612346c27c932dc15720c5d88712e27c5b9c21c25e8af2924e41dd1b22a3649091156c2f427d3b14418645d5512f08baaa70a461b64b842c4fd393857d0619062bc44b4aa184a49b27eb4819a9d8889864bd431e41232365d9c217a94899129244236619522464c55b15e0bd2a4948af45c26d152224848d054a2e36c578772aa28c668c719e5085e8b713e4fc2628b8cf22a42ca289115e9191e18e094a2246cdb33451448caf2f42f50b048ce10fe27c2550b2764fc772e64a4384bd13b4548892115e618cf4dc15748c9f93b2725d8b726e31c678af25246c508970af454a48d924295842ce10329c242c384831bc4f87f1221122365e93b13e61885921222ad8c716e33c49c8f29619a30c678b718e4d89791722a26c9f8b71b231c679214acab)))))
(k 8 25 0x26c22211e8a8d9133484a2ab69196721e4a42da4a499a1e11e8894922aa7813b4444fd1515249c8d9364a4a49211590c34549089322e44409d30cae93e2ec27d1122e31c67a762bc831d61115b4a491e51485a4643d4311111143c8a92158445430c9091748c8d90b29e26a878a91b224243d294f410f294334a78e225248c9b05f15e5e8ae93314a15ea791a06f2c64186b21e21c5e8af08d112264234791361c47730cdb19e3acb6a6e55408babe574978e120c9091122a43d4308d93b0fe2c48326a186889272422bc53c9a8469862ac709270db43c30d211dc2c92922a9b82ac9ba2212415e9ca2e2229492722a46c2c936034a2e16e878aea6e18e4d9b62ba8a8eb0b2478a94c40812465794901c45b94287850aae524c70af4ec14223c3b89343cab0c726c48c998c72c448cbd01c4c743d4b0af2ec15e9199a1324bc9a9334dcdb19e3ad2b)))))
(br 143
(br 117
(k 1 0 0x0)
(br 99
(k 5 18 0x15e0f2524cd1822243353709d09c95e6684e97a2652336c4dd2111146c5049322a474a125a2d4468c9)
(br 87
(k 5 16 0x22e1d43493513a09d4e4b748d3126e286505451b22640fa918a08c119a9c8ae9329d94f2845b50f)
(br 80
(k 8 27 0x9f8668a348c3d89311e11733427ca185b1464dc49a7621c879822aa45ca08a32442f54f09b99aa284c94a087a3abc93f2624b458ca913322e50d250db1529187305493926a8e92d29e2469e92b1b64188e9362624cd490e146c4c49313930430498a2213651915242364b704d917334428a508ba3a5b819a4d9b61dc5289725a47449a4646c518991b2588384878912dc524832222626687312646c8a92118228ca70e110f4748d8c11b2484888a32d46f8c9)
(k 8 20 0x5149322e0ce9192f1411172ae1fd3909b29a949491525b93307b43c26c4a4b71822668d84d93e0ca8789c8cd2548309f2464bcab91227e1520ee4089da6a5393118248c14e4497615255d1b13504a49aa365d9362549f11b0e61e43684f9225e84a88d93e29c1fca92dc46c4f45ea525a84fd29132282b082f4894d50f30c1062ed1712616e1c52323d250b707d37ca692312909343c43c4c43184aab65496b1314a4c30c34f44c861a7225a6f94e16ea489884c49c94545c4496b58cc997327a54c4794912648cbb4746d8a3)))))
(br 83
(k 8 22 0x2645e82241d8bd09e4a52f094a5e55c7730c3d84098225a4c420cc126a07a1522e84489a1129a9862c25e89a8a34a5170548ee2b65e8b116a1ec60a921525b89782a52f1394fd1719a16e608b10c32f45aa760ee2f4ab1290e22042c832952182ac94125a20c9889913f5845b8a6a561dd0f03ba164d49f94124e4ac9993b1564983293d2561f4a10c30930652dd3106192949496a2e24a9c8ad9321828580529d8854c44c46504d4b48906f0be0febfa922622624492d089524bb051a2e22e4ecb785ea5e618b516e24d3d0104a92564f47b126524a103b98655a3a12d08917a8ea922dc1ec951620e25a82f45b931525272aa1761ec4b4894f4294a137c07716d335114c44c92b063a72528890ac949272a08cd46c4fcbd0c748417622a0be4485a51122a9798622a578b112f33430ca89434e44446189113294a6e4b81fccd1422242453713209da36a094b13b2eca5058a6e2649d92b22e4d9566d8eb)
(br 155
(k 8 24 0x5e8859761b64cc9290e27625c859460a655896846cbd276929864d89e8fe19a06f3048d1325749e84d1b22743a8b12bc24248c5e94222c2765094608e4c4bb05d88d0a13049b1b22444e85d9521364a4909112f487857cbb18642c9090f222364b49292d52504b51b26cab0ad8a5262a195d27a2623189ea1e28c9189d162578ee09a9212a64cc91982508b7897935285254ac1b64945184f98618636c5a8de176859361363345a8c90ca30cab11b1fc5790610b30c42c2629697927a42c3c9252c2619294746d89aa1e4544c51122429e2a2668bd2849891525a11a8792924e15e9091d2161f449443ca124e9591e054a3a4ec52492a162ac4f92927e619111112bc878c92422c4958bb25426a4942bd111162ac2f49b25a17a90866a4646ca12524546193b23a42cc70a137c678eb)
(br 80
(br 117
(k 1 0 0x0)
(br 103
(k 1 0 0x0)
(br 99
(k 6 22 0x274ae8aea1e12b4e44497125e4d4ac9552969e9414c450413a8795ea78bd0a089b10e24657a2e43ccd36c9d8358a092326c6687f1c24b4889561c24ac4da3642c8e915)
(br 109
(k 8 19 0x13324a53c9b22e43c4e4a8941292958276a0a7a13f24a1394453148c438b493113d4e452a2e4d84f52359ca285292f53c2450f04c5231730af4ed3945cac94924213a1591a4af43d2b2dc48c48d1708f43d4b048c9b2dc2445112311729490857a1e33421a56224ab09e892a862868b865cab81fc9914aa189f09f2864684f5215cc9f9369d89d88f59c11e45c9789f56ccd48c23445c9b53c2ba22e9da465146691b4ac2622669ea5622e0fa2352b2bc4accd43cc1058d2313914328a16498899505172424d87710659c15ea0a5616e07b48c1e4a287526225c34a2e2aa9093620c3b93a06693620c51a2ea78ab0b743cb108b93607f57c9f86f2c648495a4608926c8f23643cbd)
(k 8 21 0x4bc1068b81fc651ec1ed3d56d2511b22e989691632a64ec93933028c56dad1344995215318d3904289a4ec7b13b65c1ec8f2929881944e952878104418c62a62441e44ec5328c47a2e1465847b13b26c1fc9305482085320d610d215292a1e4ba3a5b82f28b9591265b8771362ac5894904d96f25e23a9e96e28c5882f55f27a9287746c85a461469f88914a1172a224cac854a1e1e4a496924626208717c929521528d8792f216b18d4909743c91a3a5b93f14a5a8cd)))))
(br 111
(k 4 8 0x9d84aa9222485824c4ad4929a8589f16e4c4bb)
(br 117
(k 1 0 0x0)
(br 85
(k 5 8 0x7f42ca793f2664ac988b383e88949427d3d04d106a78b708524a09e5b8b12551b)
(br 142
(k 8 19 0x3385314f51caf93103b8a4a622246f48c1bd1714f24a4c48b97f04f22eaf96e025c7d0be24638a160968de8583892524c4391253cbb2624787f1250fa0fa2254726245c9993b27c0690ee3787f1123e85928c13ea48932e60ca3793b2542f444925025d492465b46f1491dc3f8af9570712f44482f93e9297f1572921f40792ec9f2249308953c2c65489d13e2dc9514121418c4fa5a8d81dc42aae5cc91844a5a51d310b693e9d863c8b82f9570da3babe0febf89704aad23054f42cc3)
(k 8 19 0x2e645c2f457c13c24cbb5249a89a8b72f48b898a5a8d93b27c1262f4b748c4b89685b97a13e4992b2660a496e8d8771262a52331e3784a5234fc1dc4b97f42c3045bc6092645c2588b84c917282a28771bc17a919434fc438b70bd27c8f04389711e3793f0af97a8b92d12a4eca30fe12328c1c55716e28a292db828c5f5ec448b757c12a518b763cbf86094d1291122a4bd27c2a47f07f13e1c52d12d12d2a41dcbb16e27e4f82f82f84f2c25053f1525ea2e16a27c4fca316e9d817a918a957cbf88910e5dc6089742cc3))))))))))))))))))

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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H2_R1_H3_R1.H1 := by
  intro c p hlo hhi w0 w1 w2 hr hb hs h3 h16
  have h1 : 107 ≤ p := hlo
  have h2 : p ≤ 107 := hhi
  have hc : p = 106 + 1 := by omega
  subst hc
  exact one_case (by decide) closed106 (fact_or (redAt hr) (redAt w2)) (fact_or (fact_or (blueAt hb) (blueAt w0)) (blueAt w1)) hs h3 h16

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H2_R1_H3_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H2_R1_H3_R1.H1 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H2_R1_H3_R1_H1.result
