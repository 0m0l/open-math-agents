import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R2.H4.R1.H4.R1.H2.R1.H1`: the innermost unequal reflection pair
is p = 107, the pairs inside p are folded, and 1 more cell(s) are fixed.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
The reflection step (`foldM`) reverses every lane.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H2_R1_H1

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
theorem closed106 : ClosedState 107 238 ((Nat.lor (Nat.shiftLeft 1 106) (Nat.shiftLeft 1 116)), (Nat.shiftLeft 1 131)) :=
(br 114
(br 133
(br 101
(br 135
(k 7 20 0x4cd4f04cd692fa55d1d15e4dc2bc8ea9e9e95128e14f4a4a693f4ec25d2111d56c26e94aaa2c6a184fd2928a97827e909432a29e96129e29e949472664bd1709eaba4844fca693b2b28e8b8a9e4a51503b8fa2c62e4489290da24c44a9e1590fe5099a0af2454513329e8e824c8e95903b95e53c44a8a155690fa24460450972408d116f48525)
(br 100
(k 7 17 0x5282565291a24e9e8b1ab690893a6e27a4ed6913d24e4a4242898a11a24cca793b5549d2da14aae81764aca548493889061abe9f9772da4dcb495d5144dc13a1b5852b6909692da9c824212e9f95b30c99ac612e4eca526e5b426e949495642ec9f92944d0d1552529a84bd2112154412261a6a4e48b890a560a722653caf28515)
(k 8 19 0x5d8b910e49c67a4a2941fd2925c24e4b8b91e427e30c972da4ec830c32342aa9f85644f1552a49712129a5144dca8a4a3689b95122454490a6a13722429a9b92e614bba5225e434a28aaaa228a2aaa889127e94890a6a5282bd5b1252a2a68a561c2269094512f4dc29a9ba4abe85152921a12227a52a9a0c329493a4212925e2848baaa49c9e84846d4945e8a9159434975cc1a24dd2528a44c8b935242b484854d2b64dc868a512704f484a28af22e4babe5a830c9393f10e24e328a125c41a3a24a2a24a489899a3a28a4949717d0a6ab2948a7a6a545610a7a3a44ca513f14a5084b93314a30d0d4dc1844ba4255915)))
(k 8 25 0x17a2ac9d85c91e9b89ba9e252a18a5915157185130a51712a28a93f0a757c2bc89ad22524548f052ad659d211274dcc911311e5a8348c79262f49b04289e1dc4fc0e2244ab8a51dc2f93b1028e85a49f8ee8688d0448ee077204bd11a56c6893b4944946b097085474834dc2f45791544c5b54311525227608324227eab94a2ec7750cad845a9e2425589715e2ba27a22ea1a2a2a21222bca8a2aa584895f0fc11a579491344559314b5dc45d5b0af55443406a3b9511212e5151151344d54913d56c45cb392e25e44ad253834620d292ae49d3f2b69b99212e2264496a2422942f49726cc3142122116528ad19a2ec254c311a67899851a6e878eb))
(br 134
(br 161
(br 137
(k 6 17 0x15ea99212352d1522c46694d14a2e4658bb15b2964fc56d4d05da529096a08d2bc25aaf94f1dc14e5798e0de29d1f27e2ec4b49491f2e2554a48e26489b99e1624b46348aa4247d0f)
(k 8 19 0x17e5d86589b97e32425d0f09588b14231a9e5c82591a1723887f11514f05da9eaa94115e4544b97232c9b12b33c0732fc3f8a71525284854d2be4d88785454d32c929412be4b4af0a512244853aee27c294bb096a1e15143cbf0a748429d5f1768a85388321e26d5b0d2a5a2faa093715a26c5f8bb33d3b0ad8f612d4eca5851d3b43d1519e276b1831ab26385f88b10a0fe29c33c9f92f2b6595371214cc4ccb51361412ca9b9252fc0bf52cad95e8bac625e96827e9bac64b51f0538bb2aa2e44c8a53249b8679374b4294b528e9d825265a6e2bcae93b2724555930c25a0fe8795a50418420ccf0831268a8a52bc5c8b18cf25c4dcc31372ec5a44a4a088a07f16c2f0a0a5230292892a1e47d631154ecac89da6e5f85f8a512e2765048b89513222c7f09530c1c4bb324cd))
(br 84
(k 8 21 0x4b42ad3714e26c9d91f09710a169564a797722a56c538a9a26968a0a762a226e4b9412668f88f96a6184d9260ad30caf1421420c21fc999560c25a8a695915956d5111f0b54fc750cd2a226c3083f91f137474aa89ba5a25a9791730c24cb91372565a8af25c25c5a94a25a534509632761c51532c4ac65823a658fe26c9592e0c34dd550f22348989d89b8af2844b9134b4cf0604a097225e504b0933334968b52265442e53b32c2e455a6e47c5689f14629c588998cf25a14a97867a7612e418a72262e45695e53d0f)
(br 77
(k 8 23 0xcb12112122e4942953b28e14a8d81d885236335330b133c4ecb1a7eaf8c3a565f8bb013d055552944890a22e8a91323a102668af0a730c19a5299e0a52148d176bd82c68f97e4b85a85a96204e48ada1122c4619560f627e29a4ecac96a2985a8fe102c38950bb56c30c8f8cd25c0cb26441162558cf50425c33446d5f23e2be58d171a511758d4f12b56433cbba3a11758c0e5a512ea08af89722a9097e116588ad09717e1bc6795e0ac87aae8a52d4a1066a662ce53c5652b50453466aaa17232c32caf16d1968e87716a30d1713f44d690234cf11545c5ad3f2666192b05799e32c29cbf2662ec5a93f2b69d89704c99e17e658830f222427c9112a276568c317622a53c5653f2ac3885646f1164b99a1861422c45da762d45592944d2d)
(br 70
(k 8 16 0x57c9f832ab62246896715a4ac1951f077256504518c733c9b8b50b51a21f49f8cf2f6282147294a091525aa88cf1fc2425293757c0a7544998949a2529390c2088c087a22a2997e14e1dca892b0ab0da5f8b519e0b54ec538ab2954f03028a992292908b525a9d8b8ad264453cd1067a76a08a6853a6e62c4ec9f9552824dcc597e0eea783bae62f24ec4dc611654bc3a91f32d63094a8e1961a4ad94b11226e4ccada761125594a1414ecb1ad623e37aa214e1bc6585297e276454c90b526667c2946f47c25e2591b22a29c544a519247d635b4c30639426445b44552d5a44fc5253b28e53457a4226eb88508af1869c85799e4a513)
(k 8 17 0x5296a12b14d4dcb51261944194b4eca0847d3725c25d2d09714a4b4cd0a51728785f8b109144c2fcc722a1466784eccb09913b44c3799e22a5f95e12617e3d89f9961965585591619e4f99a16d4ec4193713b0f207b214a116325c87a3a1172accd2b621e8988b2942d452825ca71472d45293b4dc2d51f13724227e9d93318f46c8a9170632b668cdb84f25e5046694f22e8f9922f629e8d88db165ac8f93b13727e3d8cb2fc4b4184b544cc30ab0cf196051294b58a147d3b15b26e32c5051f14745c5545a92d28e9d98627656cb192556427e9485fa762528f8618ab45c2ac9d91f0e227c678af504cd04ecaf0d65ec3d96b2fc9b95b1960cb2bd5912e21d0f5447f)))))
(br 135
(br 84
(k 7 21 0x244ab13753c578a702ad2d159274cb0ca9888997a2628f8b11130604810892e2ac861334488bc9722b2899b1159226c883b9734c4cb08993aa78d116292808d4c4cb17257aa20b911f584334772622c29699653c6888750415644ca68988b92269293b09da262b22e6298a54c4ad9610ca53caf1592c22445089915d29aa892d50ccb13b47c568b1454758e3)
(br 161
(br 56
(k 7 17 0xaf15b22e19a9194716953cbf0b95452519e1428985c8b115e29c64a6232c9d8eb14a0c22942bcb90771a28985291313c4f4852621724c44c4cb2c64b8eb484262578cd25a14e3ad4d2f22e4162a692d32225aa89c5262b482625f94a1474c44c45f91f4ec4ec98a5a57865a2614a668988cd2ba5cb2a1d64c52108514714e9891f24a4840bf2bc8113129cc897914d5442fd211623ac2b62515)
(k 8 21 0xbd1422bc6895109115e98898a264ec5285a513057a261f4a08a5122c08a8a629089d8908ee4c46cd4f15a38c44c30a9d92115a4c4af11253cc711727653cbf12526266a2a0658ee1068b8572fc4589fa260ae8ca1323b842af66595b14a0f68b95e27c3029089f2c64ccac9130a149432d3112e2c42bcbd0b12fc2c4a513b334cf1c63f82d2578cf0af2a22d4cb0cd53c488488af4c45acbe9231815648fa269293b14a09895b1ccb18611794ecaf06110a2745ea2615e4c497484334b0853a6226445c37899116648c3a2618e58857ca70a74bc14e15d3b0994bccb0cb3342b24587b54c678a99a72fc4c5172bd1518c5c8eb))
(br 70
(k 8 23 0x2153113f04ea4a535311a225a9d88919a53c4954132c53456a2a276196988c715a6789093147c71825e3882bc6588b18e6b529242454438c91a43254d0c222469432499a9a48890856a2a9682fd293453104dc65a522628a92d2fc4b48aa9e2f471a3e1632bd2554405f95e096658a306f29c558894c4bca4a5445354f14a4ec19344d2d25e5348f97113b5442ba2baada7614a9f95f296494196578ad4bc378c48c93422b4b297151d3145402b94715e5f942264438668ee4c5251923449da82b68eb)
(k 8 22 0x2d55d1291b4a787d07d47cc696d17a2629e92d0a6a7652c29d3122e8a97e0af4ec5095528e5048b93325e4dc14a9496d29a988b528a14d5bcaa93134a674c69154845e88f853a6296996058a62578a117a5145a88b4947188a8a787b28a10a9895e2626588726e638eb02bd1d10624c538970af334489310853242bc4c54f2ac534b532c5289f858a7619e9282c5254c429a5a8ab15a9086590a8989da2a13b0969220fa56a62122a297e15e22a4c4c90912fc4489308aa76508971562f4cb02ad311172b24cd5b13b53c4ec5351547c56d3728a5f94a21d511d638c7f))))
(br 137
(br 100
(k 8 19 0xa69314a4535150af11513f15ea18ac86a2552d04d13a15e63826986a685344d67413f50c2ea42be84e97d13513545cbd8d132a0de4dd4f5346d17d1f46313509a12a52450969262968969354543e8e21422ec8b8b913530c5599a0daa2a9688aa4225a455350fa0af50ccd62415e31890a6a26a38c50a2a1423383891529d5f0ba863a964e4b4a6a2743e95526e48c8b9451434b44d48b9951152862543e9864b468a62b6847853ca11691695b45b52d32c32d212bc4846596a57c29ce31d618e2be0ee8f8a309a2366394e05329c4543d8ee578b530c8d11514928aa78b51c614e908af94f1c68f85a88f8ee11a5798628429c57853976968eb14d14d584989592925149a8751125b4968b58c329e8a8578234af09aa687d08d2752932d27)
(br 145
(k 7 19 0x8f19e56a6a19e2b44884596a4f8a32be1320148e6b69434949b14a49c33ccd15209aa720e6908cf13606933ca3284bd0398b295a4ac2b4488954a4bd96d31c4d8cd05b4c728451a4a1328a8a51524681446f13e1fc484772ac5c850c9b04b49b4857930e0be928ad0ee20457d311a25d8eb0af97a2d4e3)
(br 90
(k 7 22 0x6128a52d351430613440f6a6922614bb9872e61a229ab083e912a58b10d129a574a50b155475a525a456cac86f02e6ac8c35ec18644b029694315f524ae9631595145f53f53415296a2e51c9a85488d24e1c49a9490eb34458a96296948524948af0d258aaa19613ab49429284d93503693f26cbb0711721e852a6e09f91a1556f26a4dcc987f18417b5553f25a2c250c5d84f1363db020c30af28a4eaaa29a5287549d21)
(br 150
(k 8 24 0x16b45491094a9e6795a2545e8256678bd2bc56a424c4244a71d6135053244af32c1221ccc71d6688454af3344c48a95229a0d2379651a24e433434891204455310ad2769082983785f1a1204ad17d3444494f2d6a98224989028b8245214d413524466b2215a8a98116b19e90a526191a5645884c98d021d352865686049909a87f22c4e4b7a56638611352b22a68e99611a31ca70814ecaf03f84c99e5783799666a2a19e29d5b09115a4493f03799e5488a96219627e3989b2f43026793f2962b29c94949424a67867996908eb2840fe488a108957c454454a14d4909310a711223a22a9a95f0852a4469220615fc538771ec4748aa6210a9098622a284499212b61969895e2c430c474892f41120fe0138aa378a7454a111a4a5353022c49093131c759560a32a4bb)
(k 7 25 0x2d232c5e8a69221844d431ca1234c09611623aca282355d4c44d44d53116251475a4a2be27e2628e8924949598912b24427e92b1a14f245351d654831c8d4a4ab52cbd8630e21fc9394306ed5f07f26a8e8988c22c24c56d1625588e8f211d18e559064e48f8186af8fe908484ab2343187113f055a3a46d3511d2a4469550854849c8eb2844c52909094293850a869b89b)))))
(br 139
(br 117
(k 1 0 0x0)
(br 97
(br 100
(k 7 14 0x15e2524b4578e353c4d449d431434e449d2d1712345a496a2a22a9099614312d545152665549aada22a4a4cd05395eb184b8295210a5454389961964289507710a518659721c629cab08a94e578659574a53109899616a968cd0d658d1f)
(k 8 19 0x9a97a15638c51c9e99620c5394326247d41093a825a453d7719a45450426cab22ab193123a2e824a9a9961965aa9616a52881058d3552c9c91b0b1a8694933139484296a1ad226a17aa1a820af4949994f14124a9499a28e4fc8a93326ab685a54f0cd5053d14f47c4844a48d1a22e4a0890902172a18aaa6a2b4489694c417aa0a3a24222a4843909a8729282e4494bd26c568af19a266ad898a3652c4554f12132c8113f2ee4d49994323e4c447d151744fc9a89110a1744497d0539025ca3a272554a788a9214c44c53d19a22a4d56d15723e484a789ea628e94aaf97e0b626c4c48d09b25c234a90974742352709294153ca88ad8428af19a5f8579962a5310d792e9385f9c6a3848828220a4ac08cd2424757d05f8cb23a282ad9025b51f11d4d52d))
(br 113
(k 5 11 0xb924619628c559922fc09155cbf0bf32c47d2328215a968a924e26d31)
(br 101
(k 8 21 0x5cc294579515549fa525043692d0b594b2e60e2b49432bcbd8ab0ab95e9a82bcab2e2548a594a26c50cb9454af85f84f52d286668638684cd29aa881b54f504335690d5ad29aa4a2d264850d4b2956d2421020484af57c5585d2746697e2aa5c9350a8a9a528969431354f4c91520a5091286214af32450c9d18e2e44d8a91568a82249b2a231c66a520c92fd414c44cc13f4f52903025293f4f5295dc4f49f94f32430294a9a296a884b93f504b515157c4fd35272143504b99250bd0be93a9f834a4aaa82943caaac2a421414fca1092a7e5352d057a42504928a94c41423252d4552713926217e2fa9e93131e2d25289e942af82757b1565b54102fc8914eaf81348f27ea08a54d4584509152622942451f12e494a90929564b4505350b4ae29ea9649d1d)
(br 147
(k 1 0 0x0)
(br 142
(k 7 16 0x2824b49585e51f0509352ae5587b2362e69891f57c958a0a9626a4ad2d11f15d13955c9f94f16949447d311314b55f25613d4d54126cbf03d89a96b26ca989ea9614d47d2d12d4acbf050a6aa085cc7f2560f6a089893625ca5956578a9)
(k 8 22 0x979430af29cb1822d3124a50c6684b4af284958b515619a35a9e15d4c4604ae8ae94d23e504a5aa2262a1a5257c5340ad5552923e64d314d42e56d013651c91962224a6a622d45088d2fa929354b411a50ca695e11a9a84d81949b1560be326ad95124a578558ee9881b49b2e453cab8a146d5f09b051c9b2c4a88ad4c42bc6304d96227c508e215a46895a6a969230ab1222e54b45426a508af2ca24a8f8b68b646c2952b28623698811f236b1abe236d086d4941025eaee2da9a85ea9e4c44289895e2949b0a1163604428b695e246a192b2625947b0ad9422c69192b29e4c45c8a52ac17c1029291248c4b9314b42b657c4d49b2562d2a595e2e25092d12d2a22ac2849b11b24aaf84887f1dd4f0325312bc2ad2d15f5c41dc9113524a56cb8942192a1ada15126c98a3e8a99a5f85f825d4d23e17e9e84d956af84b89b26a5455524615f1815553d2140fe488b291a21c4d8954b521)))))))
(br 145
(k 7 26 0x2be5097e61ca89211c62a4568bb05444b49d92215918eaf9a12842851f2fd2530e32456826c992ec5499a15a2ec719162b6528518bb14abc85f8a1050ab2a889930e12eb58ab1162a47197223e8e8eb0cf49d151a2504998b5)
(br 155
(k 2 3 0x47c65929)
(br 170
(k 1 0 0x0)
(br 160
(k 2 3 0x24a30ccb)
(br 90
(k 1 0 0x0)
(br 138
(br 150
(br 141
(k 6 13 0x4d8649254c4439271522ac244c71c624e5d86789297e2ec2fcc73347584b86487727a494a718115a19ac897e1315251f0ad38cc3)
(k 8 28 0x569250c70a126a5b46688112628c29c9a92b14624cc712b33caf0f22ec32cc316227a1969595625630c30d81324494bf53c9f831e3258125215a17332c41a56a895e192618bf4ec2c2a7861a76574578bda7a0bf53d2b5dc32c33457a9e17e6793606519e2fd2b28e494b695f1920ad24a22d2b09b51ccd1864f4186ad9351c63f8649351522fd3b12b4fd590558c74ac25657853d2b32c5d8bf18629c9fa6a2c2c495f2da4ed1d1d62ae2a6a78b4a8e9886344793b13f32c718fe0af26a6584bccb26a538a799e19e3252b1c648829c648ad30c958549962c4718d88658b65daf63ad270a98ad5ac09b2bcbf1c60af1bcae996a78a882355153c18561102618c68a6b3e524bd825d9d2c2a9a4e14e2642a4c30a79425f8b10b12ed1d08e98653cb2a620cd5345fa4a3ad1f))
(br 143
(k 7 17 0x2ec25ca513128c4989d0770b61ec910a720c66841828c9714e5d9722363f8b10c317253c08e618930fe59d3b0b620caf16129e4845c854d5d29e4753128616726ccd14f4e44c423426ca31512f6be94e0cd5ec5317b1845f5214ec29c8d88d8a30fe4684687f1ec5c89a93156c0ec9f1b12760b94ed2118c2e49b30c2e49c96d29e4c466a4a5f84ecbf13b30ce31d6af84ec1469d89323a5386f2fc5888e9725ac2052524e29e668991d632ca1)
(br 147
(k 5 12 0x5286594e2f65d8eb13a2c41b4af324324a12421fc292494a71c62855f)
(k 8 23 0x12b2ac98aa25242ac19a574ab15a9896508d524524a128e4f49fa6a1561569589715a12b2aca127e08e9562bc5c8cf2448f1c629ca90c61c45742ae2289a8e226aad84d531172bd89a8c24944ea9e5fa9626c29d5f0a797ea193b1310a18ad956a78c307f61c286b4afa26250d5f0af4ad2f0a7a863185a5432da524a695f2341163fa721d69092902253132cad8e31314aca795f4d457c5a4a686191a5643187f2424e45f95f50ca89295cc2864ac9aa9e0af4ac32d43172524990712fcafa8e12b286a7838aba5ac1c4a709796d2bc758c723450c9a95d30d4b0c329e9f866cb99a309891a4a4ac87f61d4314f1c6a8829cc31c6af8a78994ac5454b26a9d99214b26a558cf17618c388c9027698a9652495a6a1fc9294f0c30fe064a76538bf98611aa78539769889aa721863352557cbf0c338c29e51c4b95b156284b295726a0a12fc9a89d9351e4cb96b52431877116af9362a51b))))
(k 1 0 0x0))))))))))))
(br 108
(br 115
(k 1 0 0x0)
(br 99
(br 102
(k 8 19 0x2ec4dc049ac62d2339121eca90f22ed0f156928559270284339524a52509d1c4a393b0831529b93d43c76966050a4a59a361660a79565988f11a8ba6a28e2de17c4f84f90627617ca4abe2be2a42accb53c53c51a2e929270a93b4044952a092927a92a1e2352308311b2ac166514aaa469b8a103587711e54c95942938c38b343c1565984e8fe27c1a891886196468284b311a27c5f0ab11a8788f0ab1ec2855b58d21059a4626a29e43c4d52328409a54902ba8558449664ec5d90f19d150b30544834d41fca488d15f4aca78cb555230ab46c4d51724e166ae855a4a45509)
(br 132
(k 8 21 0x3f8c30b31692aa24a3f9170520eea092b1351962ec3f87149c3192e17a2883e8ad2aa224650ad15613a598470aa18c5452718a3c8a689715f56c5990615f56c4bd2b1b53722a0891220bbabe4195a13a65a6e26aa78a8a562565985698a0d2938388c51963e87348c15f4ac8306d106598b49151664789595f25c514438af8a691e4b94f0ad10e3c8568c513a2c47d0870bd534ab14d49421d350bd30d3714d10e48c559351864f84b8cb16616625c65a9a5b5271350ab4dc534b302f94d4dc8f2f61432cccb0b3595174644844e95d08715a13261812cab2fe27c439062b635a6e256a188f22a0ad4dc5589b89ba429a95514f26a1025ea564551923405f4acad04c9129b89b8ada564b89303b956244c510e256588569060ad4dc9392f29e2ac9f1152465345599630cd3)
(k 8 21 0x49cb31211429591712b08951459a3224e23259ada1661732cd2112159c4dd2913d17a8cac613d2cca689b897151464196508970bb43cb30cb274464619a646d270a690f49c43ca096624ea2b0a046d6d1a69293928a93935061a6e50c65a32b490e087196939771cc1864649089592e232a28438f6a68fa26e2ccb191b0b345d5b0d318621e5995b12eac9230cb2863b495832c5d86991227495a4e2ac8d95b28a48d252444ad15011e534658b321c3e93749c1f51b494a288d22a1665580d69585e91e4481ed7b1762ac8d95b2ee4386190f15645c9a9452cc23d154640a6a1e2348dad29391524491a9e1660f647848444a4e2cc9282cd372848708734c4891524620d3b)))
(br 135
(br 79
(k 7 17 0x5989e838a4a4a49093b15a5c8479a62760fa26447c9b8a88891e52516a5d859a7215210c294790b314a9093911a658ed0a50b92cc8f848d3d32d2906588616a16a4f4bb15a1cc5e8f28c862845c929965c93b17a3383d93a0bb53447c5d94a4ecd349c2961ec55a4a49c9d849cb322a2ac4953d32c49c912e258424e59859ac62ad2103b93d2cd290c3a4a4a4909766688f8949212322a4cb1510874644655527a564b31192aceb)
(br 105
(k 5 13 0x22a5c9190a0a4a4dc8b923232a786f15529a4a4a089914d4945d847ad2052ad6a7937286499772469387f)
(k 8 19 0x315250b199a2ee4ed290cd1374ec484294b527e7689da4e2aa4f4eb23c3b48b92324e4b89393d1273ad3913b19a49d4329e14a0c20fe1e48124249c5088590e6689717a31457c4b893a7a20c3284590b1dc25c8714f314b905291e18a9494119a75a4a0b53ac348aa927294a09471374ec4b8bd464b309ba4e23e4b8939990a91622e475aa21721722e86f2465dd3f14f22c2e4a519a9287588f15d54451cc52869e89384784b972a888b19a5d49da4215149c0a39669393b2b64394f23c45a325d83c88b066a7a58423d5929e464495432cc2cc9e91f25d1505754f494a6824e0fa8597229444a4a2743888d29a4b85a8b308f2ec4695d125554589393ac25e929410c2a825487133445c4a44a44683a18d5d08f20422a7a26e0329722d4970972cc4c85ca469384b9d61bd21051cb549c49c970a553c37a3227a152ac8a399a46515048a4e3ac4b8598974848a9191fccb)))
(br 139
(br 79
(k 8 20 0x4a46108213a908810558f6508268b60b64a99a20c7f0be314388225370ad91f4645591553c1e44d4ab12e598b69490bea6e2d44789ba6a9282a5255042b6615354645254d09aa6e8f892a2ab18b089ba328498629e25c8a8b32463348497212929e5acb349c2129b9411522345c81425446294a1ec9185f0de21d4f16627458a321721231aca10a9212234294c34642e49749c1749e88d13a1bcab040a8249c918a093725255850a42424cd32c14a658c51860fea183ba3e49cd30cd03f877494388669122b49c8412425982d4b34644189aa3e2f4eb)
(k 8 22 0x26a849652ba58c9c9294dc23d1924a598a08650a394d23c58d611354253712508488b2165849ca6e3ac8f22a4489ab0a2be1d611e84899afe9ba320b6a6a3ac8ca6e4544dd252ce3b9864f446475a4e27e418db0c334c1092d5271661662fe212af9862a4488ab1152e48f07d1bc45449d4d4bc42c93a7e14d24e9793f24abb99616626e9f8938fe57c528858d312549c8c85cabe658db50c020a3257cae9250ab4dcc322a2e65c86b58c9e8ad16232d1f))
(br 132
(k 1 0 0x0)
(br 143
(k 8 22 0x504ab1622a4568a0ab21a65a85a99a28c46c255372320892842243e8f21b417c3ca2a0f25a8a292750408949c6f2b24d4909290daa889b87746c4942ac8da6e53c505451414d4ac9154fcc30a11564885a817c46d3728425617c4892557c9516a23c4d9862b4588c52944f44fd252ee09fa6e928ab27a5d9152e41724ba4616a2945585a9764849191533408929e5084d956928a0a6a2945048d16357c26e92a461727684ba2a4841832a56d0a95145889d1272951932c2acdb1151155141dc55ac60cb11e20d450cb25ca50bb16a2b6564ab88d28a0a656c970ee618ad17c3981dcbb15632c589220a2b06ab9362aea782c4a50e624a07abe8a6a822e6908a6a32132bb8db2ec0da4d8912a4568468ca94a28438832a4d94f2c2a692b23c5693f2d40e22a49b1bb2ec9598612230c6592e939a609b0975dc9e89eaae484479762f44849299626a8c9273ac9f)
(k 7 18 0x51409fa924a4a19572cccd0a2a4653c599728a9552824dc5452721646c26e21c4786f3342a42ca4394a24c4dc9591e0da9389712312e49c9b0cd27cb50b528c1e4ab15a90810e4dccd11e27c518772849387912e2ad2504dca51374ec49d231274d48d96a5643e94f252494488929622b4d3)))))))
(br 117
(br 132
(br 107
(k 5 7 0x544cb4549f89f9372264acc7048ca731c58a8e09b2c4cf)
(br 103
(br 149
(k 8 19 0x55c4f8810d32aa9d89711517d2c4488930ee6394905444dc6d2a43e91e26c65aba04985490e3687d10622c4daba2244298a2764685548e8971265492513e4e84ec3b87d14926e3443e92623459c8b3142149f2942764580fc970ee5241dd5d2a42a4990979964f98629251c4189b16253ca304596251c9f89b14f27d2d058a5e25e4d8872ce5dc468a515753c4740a64b88a8ee24c43a5e13aa788d2a41dc4749729e4594708331caf028c1f98a344c4a8a0ee4d8a7854a6e56c999471a29a851d3546cbd)
(br 101
(k 7 13 0x12f15e9a94916229a4dc4dc8c9491b48e89aa6624a4753f077274a90aba6216f4d5372f65c42a2a49612b64c4a2ace54cae891a7e5e897831e54a4a4dd3f43c2442449726e133474a90bd2044285487d22424a4652f30c11e8c9511371c43f89f05b2a49d14f29cd1)
(k 8 26 0x11526612359d2521e55c0a75255b12f494b992326c8c89791e0c71dc9988508aa92b38ab85e8bb162919360d20ee9d89d26628c9689b15e9288a95742c8d9470a926a29263851cb12a65752d2162bc8d859d2305188b48d492165e94ea78538bd11627c2de9198e4fc2f50f11e41829d672e257459c458b3a76604ab95212f2ba54a9218ea98a386288f1b43f87908925c8e92d0fa14e46885132244528a8af214e4088b0a89492a4c30c542c524bb13a3b8488a94fc1675341dd3548c8590f2364b4bd05d91d4ecab94903c9266285492e1a44ec57493292534a50bb106298a898e2142e66294918613a5d91e4b44b4bd0bd17c59c4794617a4749189198e31455d1924a4b4a734537)))
(br 135
(k 7 20 0x1a21132c4bd19626214750c549a217a2a553025459a8e5494311e9f8979471a22f4a9868a46a885789d9a28c9760aaa62574a0a8e2d48ca2e0934c45791b2764644c497a8a25e9285794507711629ca7a4aa98538851766885797a62829c850b323a45d57007729c812b62c451a725ad1d15653c2ad312365e93f25e23c4dd3b0a893916a4fc8ea2e15329ca394d262a192f2bd0b)
(br 139
(br 79
(k 4 10 0x2cc3b96729e2c45a8c7454578bd)
(br 99
(k 7 17 0x8a94d1a628e22c4c8750950a731412a688812344489a0fe618629532c4226629562fa314ad05249a89a538c51564ad3308995628e588b629e1349585b4552d2a20478f656ca713114f314b31354645881ec8f1629589c895a5a53440a2657822612e268fe5389511a4749a85589514e4d4c50c54acbd)
(k 8 20 0x4296a2c40429665a8c52a2378c30a48b50fa474851562f9730c31fc2cc4e91322a525650d109d122628ad16222c59859862a8e4554f4b4a70ab12d2cc0a330ca4abe1494b4998689661862fe96a6e3f813a0fe469a222cc0966a784c5472be8994e14e1bd1d2f41ab22646c0fd4b1fc1312754f12e5589b986538598de4bc9f8ee0ab314588ad0b60fa5a8534b292d25c629861dc8f0850c51fc558599864bc9f88f0ee43809a4b453d5514a62862840a5a9b94e4acd3004d2f456a624b4a713155429d4f2264ad4709a97a1869883781dcc34d42cd3929c898b142c29d150a734c29cb50bd13142c9d0310a49669a9532960ab262234aea6a22aa391b296a78122469369f898a8209b4d52f2720ada62454418a71bc29259a8e4d52d0ad29e4e496aaa06f4b452c538a92aa255354642f41bcb30b3254a388a8ee05e418a4a729585ed5b27211a2f4a494125e575650ba51d13314af)))
(br 99
(k 8 17 0x27e27e1712ce9b8b126a6593b1268e88e8c52a224c9a85a8de4fd2b13327ea78a794d24a08d315352561495444489b98a234b28a88c549420c594c550c95a7e918246246c7854d2d5642b45d4fc4b5792de6289314e5351322a2de14953ca18a99354b44994e2bcad93f2762cc15e628ad1124cc1bd4f2be4fc5e8b1246958525232569b8b394f28229ea69452e254cae8225314fc5353926e0ab0ee578a9ae65252515714f6252b44d470bd1370a99232a45a8bd32c15a478ee11e9997626e514ad96251c958535472325ec46a261132541e4a395e15e9284a91e22449491036a4a548928ab2ec51c969622325698a0b109a9762244fab665a3a25a2ae4b453519286899350af17b2b68993b23c15f5742d4548b1386bea762f689a561322a4379350a924a464931132324f84f84991d2a4919761529885492e1521c4448bb25a6285887f2bc1f4959192d4cb4552f)
(k 6 9 0x8f1432a42d49f29e0bb4d44a8c532c24a54a922ce51c629571962d51309d0b132c2a4438953142554723a30d2b0a3a8a3149a92d256474bd))))))
(br 133
(br 103
(k 8 20 0x8d93a49c8e8488a304d8fa136538832bc8e84685794e54817c952646688e853c4d254bb26614e2a48b4d40fa09131457a524a94d1332ba8a93d52413d15f47ca70a726caf0a756c9396719a4cd2115d09aa9e49ca715e2849f9210c8a5e419862c40a5a6a53a4e1dcad84095b13d1365849a830d7d4bd4348449d3714f1354dd1b1311215ac2bc4c4a714f265350ba8f8268b08c28e97a26e26e14d1a459c525371dcc310e55c428419465284792a0314914a4aa92121454549116474a70a747c1160d2468830d630c3ba6250c4c51f0a34743f97a28628c2f4aa9530ee214a726417a294c514917a4593613629a4649095529c4a4a523a4e823a9b9432943c87f10a4f45189494e26c8f83ba3227429d2128423629c4298623c4d91f2425485649d87f11e14c2f895146525371432924d89917a13a23a9b8ab8be5244a89903ba7a4d854a6a1365184d88e19d1f2ecd1)
(br 87
(br 139
(k 8 19 0x65c478909290be8b309b17cc50c317a3fa625ec5aab61470612b49a91d56c5a929272538a590f1dc27252c909295cc8e81254b4d497a3214d4a4a891b14b574568bd28e4fc97939040ab65744594908125422c7f33a12a2747713529c0cc28cd315661862a9a05129c9a8ab2f53104693529a324254c54c4b795711551c9f9392964a44e9662fa2724692f25243ca88ad2620628d329d395351953c55429a9c88ea62584a497d2ca55427298a8e5e94f25e08d4e4b2a3214d22d291292d42b4c944c03bafa51ca49572e662840a324742f47f4d450853aa228e9089d1622d51f)
(k 8 21 0x8712150c1314f4bd29c28a2a4a893b5ec4384ed2123a3b84ca7e2d51f0a70bb4f49f97754c11d50cad91f43c4f44fd1f2f55711f0b354d4f017f2f57b322255211524fc5aa3e54c29c8f95356c5e49c91f2aaa182f50f46ca789fa262a68aa8e1212f44d88b0bc85d4849fa8644c6194f4bc14e1029e8a947c4593f2ae2cca791323645494a920a701dcbb14625ca38655744686f09b29c951921323145397a2d454a3e04aa3e8c91511e4fc94a9e2cd35))
(br 105
(k 6 16 0x1524a417c55c2542f86f2aea498a2843f91f45c53c30ca90a48952aa2854f45c9ea4e18a17c3f86f23e254ab11f2b4252a4962484a7)
(br 135
(k 8 20 0x989210d104f5771dc2b97625c9391723c15959cae91e63ca993f4dc3588309bae251ca1868aca1a2b39572a62845e8484a992e4ecab94711d11e9baba61c10a2f4972d45754f13b2422f47f09b96a26e4790e10a9f80bd4c55517d5349722a464aba2e5985a84f41dc9d0b5544909a213a5489caa65d8a11260b5a3a22d5d2a61a22ec4596b1029093724e5e8b10d110e13727a9491d272455570a16041474f4d122a268688a3942348465530d14a48e90a29a5744f52959498850a4224228a4c4c392751ca7937236474c797a15d26e5e92659804b956a3a625e85e9421428c95745ca7)
(k 8 21 0x37846d3716f5540be348852ce325312325987711e11e1669b9190ee2844498626a8f854c27a9092915f474d116a599350d159c2ce988554bd27a4e42f5350de598a114509130d2953c2a224ca79664782329e96a524989450ee13d344bb23a20458826a28ea2862902989570aea3a4d53913a5d97a26a5485149a97661c5685d9432748da428f83f88b12225c378408970a691d05a154bd1fc9a84b14a2ca31428d5712e1fca48de10a479662b45884588a9662f4b5093a9e4cc9c84894a14aaf853531232454810a789763c8d8bd1462a53530c4d45ea3e8b94e0ab5248f89b91e9793f)))))
(br 135
(br 104
(br 103
(k 7 15 0x12708b4c40974f4af92712a9893a0c614e3887f4745649093e23217419647d192be12e0f66587307a21c47c6f50c9d0fe5d82351f23229ca311f091a7a514a70a3494a191931427a4b8a713d49cb6893abe54446942147125151574b285328a8f9762145084e91d32c468a72a429ca5)
(br 101
(k 7 20 0x1372ce5a8671222cc04f48d2754719211a4c8bb2cc1d48c89e13a4592e1122e25a8de25425c5988b0b3324488991dc464599422b62ec9f0971763f84dcbb13e5480774c49d23a9e84f9765e81bd25035a929510fea391a27cb318f4648e9230939230de51caea7a5e8131234b3494a916716a13d2f57b47c58c4e893893966a389125247c54a42143154549192eca7)
(k 8 24 0x9091d12e14e53c7f0bd1321e45088109911a0ab2842349891923aab93a24246c33851d21274a897a14a12c4091653829c468a5284429124ecb307f15125d1f1222ae548037a7a538811124684b8812761044e8fe294b30c613d29d19152518234a72b42ac2349494e1668c96a10a64848c8b97a14a2ac91aae2ae9492509547cc5029d1f1521fcab04593d16a4744e94e2b48f94223e6289e85391a17485276324870b5056cb290a4ec929664e85997a47c9f13b02753b12e684b34a44ed3d13b3242a51f16a09d2145094e4784f51d26e4bc2752112925e50c555190772cc4f429c94895464ada3aab84c45651955c92aca09d2f51311e09d13d545251514c48c81547f1712b28c8539528e84e84789f47447575574514a0a428f82523baee54cab85cc8f0774dc8728e9d82a24389289298a4f48e95b23ca3a3e57c5e9434fcbb)))
(br 139
(k 8 20 0x604bd5cd5514724ea697f0af59c2cc08d272225732cd4715a5742f55b0b34a4a70dd29a9ba622c48e815e629668a8628b32ac0ad95e09d1465e9571552bca73145752913e0a95344a877306374948cd2a2478578ae98a5951506297a9ba622aaa08a3a72a782ce56caf14c2524542353124e27c9cae63b88904a4408fe0fe479663245a88913e2d651cb2a2aa7862906181314ab0a78629315cc14c3b91a2a4af1122aca726e92814eaba6218a5892f26e28519)
(br 144
(k 8 23 0x15511f5cc5311f1942f2a385e9410fa4688b09d8feaea7a0fe505130970cb9550810e2c097a2445094e47c14e9eab60cb2bc2e65984c49d0fa2541f4bd1310d2604508822442cd6132c5594e4ec32c5ea3ea380cb2bd4728222c7711f15e4ec2e2a39429e96133c3125f4b319219e408ab45432c194b08a38ee5c49509d1325049e96616632c3c87d0fe1c85788e0fe4f43b97a5da8613d50c5984b9432ec4585d87d4541fca72b44f42bc4ca8611550c2cd5b23e4b86790e4dc630538a29150a7092ae6454cb8ee584af0f24fd47050d471dc65d2533c33c6532c558584cb47c0ee538374af1312752509d26408f5346ea4a21c7909d27eb09761971dc5ccbb142194594cf23e5e82bcbb13e29c4595a5482824f4a717a4ecb30cb61c8a96b097324948ad23e33d270594c08a19765794e2b49793b26e25e4eca2857a9a658a69152cc54c92a7a47d19)
(br 159
(k 7 18 0x9f4a4554614aaa262524f84a5455742a51f5049c8dd29a0b328e9494326e9e81dc5489932c4186794223c5a88919219662819d1f14251cab0274891ba3144c85791e27ca910e5d8948c522c2ec33c6297329e4a4af2541966286290e59c2ee57a7a56c535370a993d11a2643787f2bc2ed8551c5cc6589f29e18a439374a4448a12cd2504a89f19a32d1f05da3e6792927a57d1d)
(k 8 24 0x8529c9388b16a53c8a84649baae9485da3a49453c9e8c922616527a9295b3144e51b2ae2caa39411411528e846892a7a8a84f42948d314ac8a2a32325292bc50cad85d95e9d8574b51522044e9420a72b66291d18523a46c4bd3733ca385654326251ca095147c5cc67aa61962cc54d4126e11f24649d4129cbca7a2d446d4f2f45cc09c98a2da079594a528aa1a4a44c8d9152820793148ca522328e95e4dc938949272725045a8af55c24a5789baaece83153d23250c9b927129595810af4ec2246689d2845e8cf54d71)))))
(br 137
(br 107
(k 4 8 0x2da18e938a2a2a2be9587f29224ea193f)
(br 99
(br 138
(k 7 16 0x142286262252b68b5a862ba628a196aa385aa3257857859a8e5cca5a9e1312bca7aea12f29e6291919c12f2bd5d2f22d48c94313e53d571430af574bd96514315ea28bf8629430ba5b45695e2da50d4f25ea3815caf59c28e29cc52da338578a72fe53d5711923d870cca9e286aea5a1325b4166a9837a929685cd4f0ad162919162465a85252d49527)
(br 148
(k 7 19 0x12514126e968bf832c4594e2ec598ab2b2a796f15e628928c551c29e55a5e2a64dca3a862e229e11a96937314bda960954b447496a6e50c9892f46428e1265888931496857ada50d4512d48424c16aa689f19a29aa2aea13ecc80de2354f1a20dea494e08f29c29d492845cca9912968498f214f1669687d0935343c98a064a9e6fccb97b141224508a7a924652d2c527)
(k 8 25 0x17a9f8a784693107f4845b53f2a406f2bc3fa4255d4351c4bd2d12d464938ae9451261251f429e57ada2b4514bd29250d4715955c27e9893752c22c15e9fa4ad08baa4e149494b99572aa685391410ad344ae88b60c52c9f824d47514a0939306a689284e49f917494569592ae5798365c24c58d4f22e4bd8d1735e45344e48d0652f456aca0ab54c5388f037a82468bda5e24c14e688ad2ba53ca08a9ab217a1c8935942826048d5e423c9785051715a524ac97f53c4b04895a9b9274b44bc2964dd652468b8b2a7251493a3223257424e9296d29a9c857a7e22eadade6288b854c22c4b3144c9434b4939472c44fd1d)))
(br 87
(k 8 20 0x1251412a4ac8bd1874b42f453a3a8f89598a28253425a1dc5493926221d1f2de25eb28b35741764d8a911a31450a7e54c8c92b55c27e9292f28624a9095f51c30e9589f14e48445a5204684c4bd5f56d4b43242f54957c92846a8e2cc5884849b4a45491913f0a9a7e2e20364d8b9a62468b98409369c92b4944fcada9a059534a585754f17322c4d96d29a92a5229aab826c6f29e5249c84c4695949489c97b11664a5a29a10296a326285391f2d517065a5e29ca989f15f48515)
(k 8 25 0x16d1222520e42b86b0ea1fc8b8ad1dcaf93611d1dc2ad252a417a4d8a932c2f48d47c8c92716b1625991504845f4a0a5a5d84e51d15d4b43b88e9565e896a9212d13e5d8a12ce4e4428b52ca25a314b394311a688a923a2752347ca98b307714f2e2574274ac97668837aa623c2ec9f2429482ec5a8a92524fab6037aa627c32cb524619629a5aa929395d1768a8ba8214d12748d85e8ee15d2a4494d124232d1f0d118753d5351c474a485d4b3a3e3143b94f16668953129484a3a6e13e5bc24622d2d08f14f17a2548c8428d2378a0902294b3314129284a48c510a2f4b351c4b51f12228e548ad1292325a8969472c51729c0bb26c439a245c5491524e4652f))))
(k 8 26 0x24a30c6284e8971262566b88da522242751d1622ecb312533c15e598c34d433c949251764a88d8d72a46885891d2665e826caf9ae236939350cf4744ad290d75445d93e1311524d49c91d46ca3820cc54944d48e92d29e57ca389f4f4a58939ae50c9b9331a233ca7095a4a6384a52b0b124e4944693d2524fc9598e474998c51760fe6788b1521ae8d8bd1a24d52304493d32c5182c4cb29e4cc8e897146958a793323a5e8b547c2a42364b49c94e12d46d2524e152a89662644589f2562b44acb596715e5889e96a1968f89e9868c8929310c309129c4d95725a14e2b614a9f9664b49594b2bc2bd1931429c8908caca55c4d8a725a4e86296214e9991f16a8b92103b93d31c989432ba07d26c22cb50b50af22d434ac2cd1b0a72562cc4acb549d15)))))
(br 105
(br 132
(br 103
(br 149
(br 151
(k 7 16 0x1571062a2a48812e65f8b91621022b426e2da1a9d840a4213608311e2c4850b10b6529723148b1370b90ce14c4f84726e428b10d630c4b9522b26381624d88f22c5689da1a15a638d221a1451e46859723a136668a5112548bf0ad27c2a4bb89b10e62865ca922c6392612113e15a1223c98e4185494765ca784d8be294af)
(br 147
(k 7 14 0x12525a27c9b8a909f091294524ae92d2a4545253142922d98e24a1a4b119112527caf04dd3b16c5252d12642c5c4a986926cad0af0af2a426cc318e152628e20528d220454a922de2a42a5474b44b4618a9494214710a515a498d61262e25492113955c5c53b1362bcb904794931c498af11612d0d24d9622e45f)
(br 87
(k 6 20 0xa382d60933355551c968a3b2e474a913e29eab85726c3e8c704898e21c8321a05ec830ee90a8e0b6485492165680ee2d95256c498832425c84b89b18e20c530b115a1f4bb8c72162e45f)
(k 8 19 0x4393e5f89b1160ce5181a4bf18a528ab95a0bf19c438d0aae5c8cd8318ee1724383b93b2aeb38aba5a136588ad2a41141acb115207709323ca90be1a44f8a321c2a47131c2924ec2e9865145c8bc8ad95a1c44b48712e04f15d54c7710a1369d9720ba2344481e99a2b4968a30ad134c32a42f2aa856a5a5f84387718a25c44962026896a4a439522b42b5210e22de4183b8972c4c751c2a45c84397e10e42c7708553c23a0eea7aae11d53cbf15762c55cc724c10a4653528a474c32ee10e17c9c8c315d42c27d2129e15aa292308526a294908a918e48c498694754916f0570458b93341915ac45aae308b66dc4988520c334588c311c55c370588bf1464188b13c2ba568a38b791e3489f126638a906190b55c64db7054b26638ee9d84584498e27c2f88e95a30c0d256a420d623ca90bc95a1025f8893345ac25c8f061484914b537))))
(br 95
(k 8 16 0x15b46c918ab8ab9269b88da764b44ec21e4985e53b4dc9f09326e2f240a9213b13e29428e5544d52498902bd826e31a878a390f2764dcab87640ab64ccb2a5a2662669d90b2a25944cd3713c1022952f26e3345c8c690815a59d4726e246a89654845897329e3b8b393725a5ec4d84d8a693703b4ec814cc26d5713b27c13e1dd372765949984faae0eebda3610a24c9684089f4ec14921c56ace29cabaf613b204b992d17f5ecbb16718d2f09dade4944dd1b2462769793909f4b4b98bfaca246b393343d0d)
(br 155
(k 8 19 0x1261024341ac2754c2042a421a56a42294cd0ec434630a522c24448c909273349f12127649c51d4930c474c502baad8c249c4b95a2644989f18b1ec16d6b12f0d6524b592326662c1d95222cc72162765745542fa51d3b31cc595a22c554a50b1027d0f2b44b88756ca885898e4cd0d04715a4cc639861734342948121e5c90b20c5445d98d13b187176a88b5ae2938a0ada2d2a59791734bc4b409f16d872de0ed3b10aad94712f1cea98618c720c85a6a18639c474c5a9211656c40a6a10f56c5891907612c448c343421c9f0932b64b46198e2de06922c1d96226a628c312708324c4584d31c14c24d0f56c43d474ec18c2a4930488764fa3642ca7163054a1a242a38a8a469d8ab81d88b2c61ad2362c15a90ad652c4ec4eca70aaa92a385497619712c9710f21443c5458f0a931c9318121aab89a96d27d1b1492aa3348e93b13b4649290f42c77)
(br 65
(k 6 17 0xa5821c4ba1a1622bc14a2490210d1252bc42ace11e0762698e9d86310d07331c6b29c14e4d93e0d24594b4bc2f222cad94931d7309b39c18e0e62bd0d0ec0ed7310e12c35a1e1352bd0b)
(br 83
(br 179
(k 7 18 0x9988b27626c3b8918b127c49c2449d8a32664554928e46424c8ca4656c2bc93a421194ed2f07722ca921e04dad2978499231b45182bd2f14f1169d89db569985952362c2bc4cd3b56c25e2e43b936484c5aae13b2e4e721e8682c5490a38e623c2587703b24c4541b1270ac1dd7306918a45a7656c8798e1524d42b4c512730d0b)
(k 8 20 0x46892863a32548359021364650d1490c74b457a4215225a6387601d8e6c08855ec31d3b09b27d2f2962320ad12686a5e2aa5489790a15a224c713e1594346946c51c2424357b26c9d88548c24c43421d1948412686a762429689684998e3588543c4bca494524a4e49d93542c434e701dd250ad25a216268a306e4ec4684b4bd8c60c6ab8a365c2465c97b534998468a325ac0818c6d10a08121c9189a5884291ea4891aaa2828c95212612355c8d885036a5ebd8a30a6902999622aa10a579690a2528429120e24685886106d1469d95a0da0da8d8a4ad22a214422d711629997286834612c7114614d1b0360a95e4588760a88b1435790e212c19048ae60ed7b09317946c17c8f0a618ccbab60e2358594a384b2e69d96f2f64cc93a9a25ab183493324e48cc589311a2448b31d4f))
(k 8 17 0x12125c54c242525532a44656751c0751b4974349d84843b48c4f817c6193e292b393b246ab81649092324a235672f69984b48113e2bc8c92528e7384883d90b2e45181ec24cbb2a47390b2b44f829285952628578488998de0dea984b0a60e6429521ec07649c26648d4924ac79525e44721a1722668689888154c348b121c9b0bb09989128aa49772ae21ca9157434738b122c54c9392d2ee51cab90d1ac46c1c48f1411574ec9ca1a574a9854a6a42c7753c3261529387b1acc589926628c4f9232f61232b4499330549152b47b2e631451a7622cc7))))))
(br 115
(k 7 15 0x2e4043d3348ca72e429d0b1125488b1211722241729aa164a85492125a29c368810a942c4599627c8685381a4a70d62823b8612a215a54a6a1234d4a892726c53c1bca913e43c4d9162ba3346592d05d545210cb053a1e27659d2356ca18a89362429b877434bb0a916732cc7)
(br 135
(br 134
(k 8 17 0x4284492d23c4996707b21c358cb0ae2bc104548a703da7656c573162bc02ba829195d29c53483091a9a2e4489962bc5cd3912345c8d89b96512332d252c4b4aa217614e6586f0fe04e4389b9062a220c5188d27c16c4f97e23ca50cb0b099623c438f61625285884391718ea69692fc2a44a8ad29e28c4586b0c723d2313711e21c7f05f98e4dc890bf0cb4dcbb13b24630210242ab65a4276919412b69685d95e23256c3696132c3129d88115e2b54d29d33)
(k 8 16 0x32c59c4c4cb0a755d4d0cb5148d9530a74ec2e5470b950c4f8bc898a1628ec69652a25f898a6e15b27624e659474c44c52509895129d430b9ab6634bc8cb14e1964ed514dc29c5448b12621c4649f0d65282958d2f21dc859652a25f97614315132caba62286998b10b90858b9196988b529c332988ad139574b155429d1d0a74b42ae53cae8a5057a365f8ae8b2a5a659434c48e98a054996588272538bf53497a164cc2951d25a25a32cc54642fc15562ca09672de50ca693329c4599627d3745c5b44b4b49310af276a68988891214ed4713b24a50d2329c504a28b51ec25aae9812aa2ba1453104d147554318f62d249c659121969182fd4745c30a50c8c92345c8e8ad27624d330998a794326e574adad29695115ea99621121965754111b51c24d3b23a0eea98378be2629185493713132cae91928647517314c7))
(br 139
(br 101
(k 8 20 0x5cd4d10d29c4e5550f626ec18aaa6215c5bd231312462942642bd5514a15f2949196212305f2949b0de0bd8508216a2685bc2bd436a49b951464a7057a324ac610a5139296588b90c216466826c811b4bf4cc48c28617ea693726a53a664485f96b05294e2ac3d8c726248c4ba66266b78544b157cb986f29e0ee448d624610248cb5a6625ca789193e3a8aa83e89a95757460c53a5a989792de0fa91891a662aa8e98a29a2865484486d26a18e62aa20c25385381d4a91850d302256b88aea921435745bd2b1435349992d17152471050c6d2665285296a23aa782d2b794a9584bca763c2956b0c8aba2e8b5a5a588268358be88b18e439a55cc668bea5a4cd314540beae89a8da334be85788e97e5445e57d19a3145494a14a162488950eaa682944c95e3d85f9120538da4c8b1152295150a72ac2a698935266464b79370a74bc449670a72fc9587525d0b)
(br 87
(k 8 16 0x2cea691551c28e6289992f06d5a49882f18a4d8cd50c30850c6693126c50d4d14a3f90b0a513946c4348a8c514726a8dace5345f49a9214c44c57b08a87325e5c8a518a28d0b1670c542d190979723145aa8603697228ea6aaa2d49b1151320c69889710a254db29c05d12aa388a94720cc512e2ce51ca896212e4553308317c2fa6296514a5a42c51d22a8588a9369584389b05890d26c2592b0b10e66d92e1674cc7b0a709b2c4488fe26a53495a163142e68585342e4db5cca191b0db28e9a94e2ba534b1051aaa62899a5a12211a4c8ad31d310c726a4b49793308d06e9884093611b53d0b14726aa184c4b936c26458a568a82c429d1511551c4e53311528e4cc2d8b10e2194668fe408c5294bf)
(br 150
(k 6 12 0xb28de2fc4ad23314b785888114e9b85f825c538661d5932fa3345a84ac5589b1dc4398a0ea29cc751c4c4136988b553c52c9597e1932fc959622be53c4f89b0feb58538bf60515)
(br 66
(k 8 16 0x5f25e4d83f8ee5389596214aa7828d511694748693311516216242c97146b3885afa21a4897e3341465f98a2aa2fc52885afa334b508a87519ab48c50fe26a5a88a9464f82fd5528e5442d4548ab0a72fc544529232c50d0a715151c8d0bf06d554c50a394ebe8cd0a557417e4ba3a2565a4a7a1618a4faae0ee2c44c48a8b127c464be92e0a25048c89aafa65c22ca529c27c2e5350f62944549714eae8458a48e2aa8998b10b925c2c49f1868682e4bf33565)
(k 8 17 0x20c9710e59ca784582d58b0ab5cc4d93153c208288a6151234ad0aa91a11a8a95d23a2b4c50b290d2343f98653816299ace29e8587f2ca314a888d98e36c6697e15d15a6388aa3a22c3a8cd4ac18aa7947097262a192b06d94e12b2a24b89110e588ae98a5f8574c527c53d0b0b9093a8e45455c4898a18a3383792e0da28c9089e1552e4b111d2aa3f83f986538628aba9a2ac6d90e2461fc58862a2a4f848d4712b272858b39232c44d4c51550da575310db5341621cd690fe28d1503f94f46cab8be2ae48c5c4ce96513542c42d5125c48cc522a1621624b8a361d932fc1fccd52477)))))
(br 99
(br 147
(k 8 21 0x28e588c5010e58a5636d472ce50d3126e2765385f0f66144b92329a60c658568971354c43e96d09aa6e53cab9431965b5230d992f33a52458a62ae8b495d4942bc574cb2a651c468ad11ea6aa21230a9474bb858a9a658b092b14d53d4914d4ec4ecaf12b14f32d3108f2561acad4cc23c5682c54f1524ec2a46f13e24a579490fa2925686282da9213e2a47115a47a5612d22ca784ec4786f62c969435244984995e36c2ba9d94746ca712d1512d4709310f627c628399192a4438af08713e30227c9314f5ac2b24c95e48cb132d15)
(br 151
(k 8 18 0x314658535612a248430c9729c98832d6726a43432d3145422ab7a5625614e8aa8e2a21714ec868a89534c51513b16c2a46b035a2a4584347118a8d856a6e053cbf454d59514ec35813253a2a2d453ca8965102589230c54e427c499526585790d23a8d858a6ee1849890a3668c46d4f1161ad332b63183489198a32c578a2a6211a4cc9309aa622629294d5444b8234398872a44b8629121711c4b50aeaa24941c5712644ecad03f8b640824c9914e11a548ad4c51505a88d15a958a70af0d24b4c5266a391e0de2044989685387d24c458549964b892a6207356cb394326e2fc1f4cb48c2ca4b44353b19699899aa644857d25246465510893141434b57b12d2fc4345f8bbace25a5cca1a9e56d3b13b05fa325790d46c24cab099a5a3584c85b0d622c5a89d95a47850d2d0b5434a886126225a8c9968ab020cb24c368bf13e2b4578628a948c79)
(k 8 22 0x56cb49310c0a1a2a434a46246a295309da46a6891a4a12e14f48d4918111929c5f8a691216b2c49113126413cab04c94e4b89c98929e5a99623a48423d534b423ca94cc4d456981152246998b7ad257415a549392ba4b55b31411a15e2d45590e25a548950b790e25c929152c41528aaba2b40872342bcb14545695d12d464c54ac112ad8975e4c7963095a4a9b8a729a48445422a5347b2bc9d85a8d222a9592115a0fa22a56a3222a2569294d0e1256a493b26a4852d4cc5dc5a5150a4a9e5dc930ab94f24c890ae8ad4553b0bf0c51b45a8a915a29caf05a8ad2bc5555b26e0dc2fc791ed1b13b2b64643b82362a29d88f524a72b636c96a9e50c2764794f4dc0e6a791511e4b4aba5611e36d6f06907309cb165f5672b69d8a4a3655c6d8519794ac26456a42126488959214b4bf48d47)))
(br 109
(k 1 0 0x0)
(br 95
(k 8 20 0x669492ec968cb4d4595152ae2c42f659c18c4b8a6ace5d8308bda62292bca1627d211122c48a90210a12e498810d642c454b14ac5a429ec7a6626a1391349ab1a2768a88a8c226644848962b384385786714eb39575ec4f82bca48cb2e65fcab902b7835a5619655c5244cd3b11508a9621393612e29ccb59c55c2d967049a7621cb08970d68a8cb31a3189d93e24a4d52b0a70cb455831b4b2a1a19615d2de52c48d3b17663c53a6a4b45a4cb12b5245fcb113b23a4b52127c32d33065865a8222533125232a6832c32cb12369992b13329c4f8bb09f4ed2343485a6e0214184bb435232ba42d5110d4d49589198a3b85388c8760a50ecbb1554dc9582394942d47)
(br 87
(br 151
(k 8 17 0x244196528234a529c4da4212129c6589b16236852a3218d5c42b48c8cb053a66a189b0a52ec1968ca16908b12042954f11905356568455c2ec85aca9a92a196368b10ae90e629514c409131451c3e962184952a226a98a5645425c4a8c52562568a8b10c520c9f13b23651c4d8cb06d31423c464568c69511963146d29d0b0514ac29c6288f1364ac3348ca62498998c512e5884d97612b3145f45d8c532ca512b03cae652d452668a95212112e538a916727c2049b11e14325c368ad29e20c4d852849ac253c484ad24a26ca70631fc53cb10b50931b54d4cc1362a5330da2c45a87f0b91621723885896a2a4a74550d)
(k 7 14 0x53c5350b1151151224649895753c55d4311516c26aa79434cca913527c454454bb0c6957524b4933314408610a51024ccb132c21c5484cc9892d2a44d83b88f1368a98a1524082768e99617c969471361255743b89b25a628612544b85491508f4c44b92695832c53b1a26c958b507d1722b4478a7126a883b89b51c5445258d42d21))
(k 7 15 0x918b910b32c48caa885a9a2b4b510b55c5453109f0ea5449101445a822b892328c48c5054d2aa9984c448cc51331344492a12a4596f28e08d245511724545a853d0b1962625d92313128e6289726625e14d152a53505291623a2d42a265a9a6353307524a2a298a162a23b85293e51d21)))))))))
(br 135
(br 134
(br 102
(k 8 21 0xbf0de4945042ad230ad056a824f8c92242ad5d14a4951f0892d415350423ea0af25944889bad60de2fc1dcb0a3ea78a7a7a9f89fa4a0952bc5583e89527c4dd2556c27cb508729453d232ec53c2d4890a093e1565a84495a5d8ea2ae59c59c439571ce13723ca1830a3e122658a327d5b0ee5a417620d5b4f44f49489ba4a529262b21122fd2513d204b092112527e4ec409611841462bc49a3e1061592b48da3e15a5d8af035ab6a18c210211f27c258871422e4578c22985d91b6840c24f8932fc2761dd372862a56b1571ce918448bf495411410ee3799e45c4dc21c4991e32c284568a32fc5785053729eb3850894a6e2b9174cc10e29e3b93328410ea787720421c5f91f08f56c658775842fd170b548515)
(br 142
(k 8 18 0x1612d20ee9f82d2a09612ec7b048a66918a51332825842bd8133c27e579da14e33c1dd412c428c2ac578408af2fca518e14a348610539425c850a8229e4a88b9371ce31c14cbf1da3d829ca50a223e29c588ed6445dc7693d5f423e3b57d0f424c5394206953f2c45f194910408bb294550950f6144488a51723c83d863ac20bb185410ea14422cb11da284539520d61421e44dd411dc10a578429724185491b29c2c4564a12fccf4e429c0a71726795a2ec6587d0ca5cd5b0cf22c29c5da7a15e2a44fcbf3b521)
(br 92
(br 144
(k 6 11 0xc3a2a0f29497319627aada7619e454a689d9268f8ab8e71712fcb39372ec2761f51f26e22d77035a25a86539932b60e61848a9261ac29a538ea2a563)
(k 8 17 0x4e44bc4543694e14e2464290222a1b5252aa0f6a0ab21e439c579431171152723b97e0ee0ee2ce57a2a29a56c479228f88a89e1621dc205151644541768a8912824094e0af1dc3a8f216222aa88daa785188f94e2bca096a2ae14e5a84990e07729d151965cc8b12a15922a5389f91553c5648a9964dc0ee24c8f15e29c4fd2322a8f9332a426e3b92f04a48529c579434e42bd1501dc8a94eacac609513921436ab24551f08122a5f87933c454564a72e20a78cb4549ea464bc9491616410e154a7a9a409410bf08f94e5cc1a47d1dc4a48b1734bc1dd1b4e408761cbba2a1431968aad64cc192ac9295743c84690a5c4aa9411b414a15c9e94e2fc4f48706d4dc4996a0ee4a847ca6933544545391020ad4545ab2222a4cc205395e40ee15a53a3e4bd412a53b))
(br 87
(k 8 17 0xa0a862ec4785f81265f98e5a89f8b532c298978aea421625a91b1f4504cf05f2828f81ec8709e89095aad895093534c72ae2728c91b12147c529da15b31c6791523e294bb8cb4cc64c56cdb84b0ee65c24c25a8647d150abaa614cbb0c732c1b456c485194549c93323ea688fa362ae11ac391b14a23e2599e53a7629a09646cbf0ed1423d87691b1dc24d150ad56c4a80f65b44a98e504929a30ce21cb39264784a95612a1563ba3e14a39c4547d07b0ee4548f15a5d83242a6d3a2a9d9690a51225d9172820a92ed4d29d4f)
(k 8 21 0x12d14e4eca8a3e4e4548cb2ec45816a2fd3709e8bf4545689eaba2b21b42a8892d42ec5aa425382d4a73b41b422d154cc73a7645ca5016a9b8cf1372fca51da9d8612b215aa087322e4cd770c915204796a14d2365a94e32473a761168a8739762a4a518ea7853814e4a44796a20c3685aa4216a22d150bf33c548c90a72eca54ec12917e23ca522a3169c92d4ecd097553c8700fe0f65f8892d4428e74ec9c85aa2a33ca51213244a88f15a31c558871a415a10e0b555c851a7193564af9391125381b48719617321c855dc484485514dc2d41b4bf0cf19c791ce9d94a3e85d822c769331ce04e102998908da20caf94e13d2d45493964c2665a8bb0daa694a15214ea8a469d8ada5a5a42fc769590569ce5da7e1962fc5a9592ea5a49694f58c91)))))
(br 99
(br 112
(k 1 0 0x0)
(br 87
(br 103
(k 5 12 0x1069084753d1454651b2e6538908f64fc2b2538ee12cb385b)
(br 138
(k 8 20 0x2b4588479320b52fc9891d2a64fc2a24c55d27ea789485d102588f618150c21d4f11e768a11253145385383492623c53428ead94d32208f24c4f4632525387607641aba54c4cd3f0b61471264853123250c15d594409322d8b514e5fa7614318aad8999251da2d4bf22e29dab0a716d53c8c97f12c13b0f69e87683b3468c81355b50c45d8b2fc2985f15a3143b8a194ecd84ec8324a1dca78a711eb589f83e84e8691b4288ad820c4793a038f6a38041b3e3d89294f1dc9d51c53c51d6b2b2c189f10c1ec23c1142c90617c9d0ce9980e54708d09d11a3d8a10ce2587313e2b8a381dd472343187d11e538258b13141dc478c508f13b28a4193a12523c7b13e2e82648d10a50c628b50f620c4f8de65810a5884647b0fa4e86f32ca983da6624cab)
(br 152
(k 7 14 0x9989981dd2527a588a3a322ba9086f32c4945644093a51cbf09293328e464cb11b2fcc514503d839342544cb2d61b49d192948948c915d2d64a55b129242a38c517e0fa4091e25a4e44e83896724a4792114f1f4a18c508e254419262d61470da4bc4b08d1bc9eace2042e61456723a8d8a394f31658c6496b17e50d1704c9969084e5214eca7)
(k 8 17 0x1192c4b39210a617c5689e890847a3251c9c89697e0aa8ea76152a79da0992fc428910993b45889095a94876a86126418489960a9a9e4f4908ae87a4794313320c2ce9e94f2326588527418a658928f61dc32c9c9252669e83697e0cb16153c7b2d63152904ec9d1ec1881ed3b2041f430af65aced0ed1961ec510c50cb4a44eced0408ed1ed3317c07732c3d85f49432c93a3227a56d1d0ed4ecb1156a6856c2f86d2744945887728e14513a8e8a3a5218490a7a6584f4949252d65888128e4843697e12906d494cb17e46c9d98a11d25a5ed3d24a53c5593b3b53f03b196494a7))))
(br 142
(k 8 18 0x7693d1dc2c45090622e29e4c8ed2fc4c46798a06d1ac3d91e17e1164093e08f314a31372ac276a1824d4358425aa195a2fc4782155b133534498cf4dc4cc0a26286290a33d2d2529882fc628cf1334c52d2d2614568796044ec679431dc9282b4ed4f41dc548ad15b48c2ad3f2849114339c14ead82d2488a14f4948be24c4a424cb11ec368ae83689894e17e58865142488694cc4cd2322a6589d832cbda664c44eccf2464e89989d96248c1dccf4e44fced050a7e534988cf4f4274769310ed56d2115b0c793b2465ac559424fcbe86550c142a195b4f45ad4f14313a3145581bd4329c4c54f0614f4cb4547d)
(k 8 20 0x49c2325489d32c399430a920c9b8419374945f8a716b3b413121d271f449d210b14a42861172d6908a125a9193712933d2727e56c32c9491b2e259c8b9432463b49d93d27ea780f629c9e84b32c1dab5947225273161626797b15646cad93f2469285488d11e274518ab27a2b42352903b8aea9e6149488932c9e8c909c91a4f4932765389292329a196ae93f27a2b54317d077574948852762b49fa6e1375742c49f93d32c9193b4b44b456896aa224c4f824ccf2a433c5693a2ac9ea422d62ba5cc9f96515d4b490a4a4ec9e8aea52214bf046a4a5a451d390a74b41f93327a27a9086945d3124453d15))))
(br 139
(br 87
(br 101
(k 8 20 0x1022958303b92727e4b4928f6a3860c8117c1c4b98a7997046a621312356b1315b45ad2d27e1e44b52751c28e3d93f17410a989923b82b93e8a812151c8aa624749f8ee042a628a85f0fa2848ea9e11a5f89097320428e555311475349295725e2728ea322550b02f8ee11a3d864a162944aa520fa3160dc834cc04ea62504772143e891098a2a5482fa288ee1bc02a86d51d711dc3792f0a9175152344543692d1226480ee368950a2468735341b4254369334648100f429869274274812861cc2446f4c44546d2662be8e8be11d204379150da5294e27a5349493f2ee28e2949ea621315ad2d03b8348590fa1b45a93aa38a714227c52a2a14a106a6a320854c45399212d274810b993d2864096b25a272999290a5454266a1b1e8e96229e0c91254e49693317c4a95105592a54a620830de9292d1b42745494a028871234588831523b8a5454454086204774c49394f27cc5)
(k 7 20 0xa52545494e5b4bb9690a74749f8b50a92e41524e53123a51c5c8ee26241813f494bea62484770814749994714a5f85f99a1312fc0bf3344193323a2b57b3b410a9c9723d85885cc3697e2a466a3658ca192716c8a851c988b61ec28e989022e20814c4bf0611ec5ac5c4a717120494b026cc60519053a2ace82fd31252b29571310812fc6d53c2345349e9024184e4632a42949542c254ab))
(k 8 19 0x4b43b815ca796249c2956f1562a4cb27c568b51c232427c274cb3341373149f1423246694623a3347f17223211642c204919722ac6494208555d1d1294c41294554f18a21631642d5749c55d1d1dc4c4a89390b984a94a605310c92c525232272294244b14743140aa58885295152420ee2fa021604914c45295623a548448a52d4cb0951521f41dcc559422a534588ed112324254595312454f0c54dc254cb1564752d05f14a224e129c07313e4e832c9090b1dc5289f2524889690e4544544e9391024b48c90a2ae5ca6210250850cb99571daae8ae90b604131204cb1423b455c27a4f996528658f69c8b98529968a86587b1da4548da5a8e88d8968ee0f60f646c8109ba3a58ca795504b4a49092542ca10da1da4b42b93e0d6ab814ac193a22497996668989471294fc52881384bf))
(br 144
(br 84
(k 8 20 0xa3a7656caf0ea46c358b52aa4c4cd21633c0ee27c738a33343348f0ed29446cb195324e28a678679474ec33d0b0f657a3e09313b47ccd23a21c76a6e092a362169893b03b50caf10b126a686b1160af2b43b9222168a812c3590e1dc459311222b5271434749194e19a55857423d252822d51f2b61ac8e88704aad6204204ad0910be8a390b5ad31282475a10876344c49d0ea3680da4395e8a848a465386783b85b24e48a6e294bb0a726208d1422d54326222c439254544547726e4fc918a50f61615348e91532e554b380969d94ea185391d4dc26e3b916494454ad967614cf1ce26e47c2828f88fa4a22c7b16b42c8f2e42c21bc910bb2765051f047a4e4c48ea2a42c558b90b91dc4e8ad9252f259449d510ee04d03b882285252743091945437836a821192751f09293a55c9f86f42caf07726e17647c9bb6e4646b1ce12a11a45411a28830902455312bc22a578e6286918b529ccb)
(br 79
(k 8 16 0x19e1da8d8504ed19e50849c2043ea6e27a56c8a932668ed2b414233c9d86f0fa5794a142478a2841a762bc1ed272d420c8b0b52ac4542749386f2bc5289332c21c528ad2364c4a713112533413706e4c99e4c48e88f94e45481019d5d4dc43840891142538298b61eca513b0cf46ca891d196b585393148c1eced2fc594122ad91e2943341dc5043e8a64a8939322d452a3e2622948a89894d22a1312958b47cad94e14e09193a5393f19e4547750c23a3e89685b26424cb514a10e9284547729cbf189048ca7244134cd24a2460eea08fa4e87908115122a939320de264af13b0ca4643b927254276534a286f1e4574810a74f4a532cbb)
(br 64
(br 118
(k 5 12 0xa50a12c65149e99a0f650c8f85f91507b17e66ab646c8c95e17e5189508a97e5382fcaf2b42bd27)
(br 69
(k 5 11 0x658c910e4b4498a11ce20c1421269e94e32cb90a733c24d0b)
(br 83
(k 8 15 0x2aa3093723e56c8e83f86792d23a48a7a19e2449ea9a24615b48c9115e2889d88e96b2aa17d5ad670adad6d18bab2a19e96856d4d09142c8e871072ae8556853108d2942d6ad90b0bb07324e5782783984e6594a05f2ed2313d23242c8f95a0a523e51427a37a6224ea99762189d92709c8de3996712d2fccf0858be6493a14d4c45145ad276343424c46156c3424646142c23a4c54d5742e44c872064a620e6678a509eae91d0cb49c1bc23214c6f276ad90b23e15eae9764e8569231d46d0bb1532169396323a1472725da6218f56ca696b2ba172272578279762942955350d3b03b0c3a768c9422ba17b5753b4f4324614bca764f4ad93926261d1f11f1ad15)
(k 8 16 0xbb049a2a8f93714a15a9886b17942c56c858a322a28457c934f4294438c927473819e5c82395e2f2c88bb47c19e23a6e0b915e2389d9452aa22a9e88326eae8b393b4c48e97e0ad172678831cc50d231270ad976578771262ba8591f32c27613a24c678625f88311e17ebd87305732c4fd0b2464556b26454c55ca39674fca19372d214504ea8a5ecbf47cb191d56c59cad91f4f44f52309da3e0c2578a317659c2995b066a76514bf11f15a3783224c99a2e53733d41))))
(br 74
(k 7 18 0x2b49914221c529253344599e1324781bc264933344e8379252166795e0992b53704ea1639c4589332c39c8595604eccf11e5346113a27632c6d02b49d9261c43b99e2847308f49c4a4a52bc9194e11f2b44c4a713a1fcc904c99a294ed0cb0b915e14c3588e17c47c57847a4a48c7707750c1dc7f1162ba504cf08b0cf1dc529274dc2324790e23e33ce705d28e324324a5098a8e4a4ad89494a368988c92744c52329cbb)
(k 8 17 0x14228a5782945083b93927a5783da6e464bf0932453b07b0b54ec9b91e043a762845794a45448d1b2725381dc7b2365685f84dcbf56c2fd3d474294ab0308f627e274488da27e508ad15648cc90cd04eca529ca691514623c5696a9380ee6592d14228c8e896956479430a52d4438b904391914504b4ec9b8cb294b52621dc4ec5289e9964b4bb15a27a0d24884c48aa4e3b8a28529374ecb51562b45099225a32d1d12905f4f42989e9421b455c1553b24a5cc7726e5c94e0bb4f4e709305294224c55d6729c4e8a333c8b)))))
(br 159
(br 84
(k 7 18 0x23c172295771412bd1f0de56c9994315f07313914d5146695ea393713753d2511d14128e578e10af1bd2d07755c2c69b847c91a4a3347727c2ca51c9b8a12165cc9d92f23c4952d112584870a315e14723e5785cd47246928e11dc2ec9f28615b2764790e23e0ee578ae8a82bca523a1471eccd3b43140da989761068f9ce23a2b257967286454cf)
(br 69
(k 4 12 0x5d95126e33c4793e13e2b8e117225443877)
(br 163
(k 3 5 0xb48b099a4ecb58ab)
(k 8 23 0x2ad1d07727a50c8d83253b23631455a3e69c9988fb2e11c3343da3a4549295e25a65c9997e2ca17e96a6e29e4744bd432520bf4f44749c89da822dab08cb11d4f48d9292d6272918ee55423e3e89510623a4c9590bf4bca08cb0a54a5315dc32c948b50ada3a8f8e10aea3a5289ea369b8a092912221c53c5d16a19a475372461bd2d11d0bf3342d61b99627abe8bb0a547c968af066a6e3b86f24692818454c8d9251dd1f3065443f82fab62629e8cf2e613153cb1a862845182eccb294418af39c9f0514668831723848e8ee204989551292624f48597e27a4c52d5dca192508e93e13e9684c45cab2325294dc2fc0ee4faee3845ca2a39c5709f0a693e6049c92f19a928a51723844bd3104f8378cb0723b99a38423e4f94a2e44cc678bb19657a5223648ce708f93e40ace23e13e3b9430a7a7a13e8fa3a23e4a853c3352927d3713d05d4a4871411324f4948a50fa98848ccb39d57))))
(k 8 18 0x5449d1529692928a5ac8f9251564548d84385097e4541ed672ae29c6282746d156276548a7a2aa6ab6145314ac8b11472a48c8a2a2a5289d8a12aa53ca192327a4dc5792d2d44b427a4e4c54ec358ba857a9a5a896a462328a8578f6938514948852822462a5693149c853a5a1b44ec3b8f62a68aa3a094a9a5092322a13e0a14dca38f64ec35ab60965184e93b08a8a151c284bf11f59cab87d56c5344b12a5784dc9d97b1ec3587112252811e3da5a4944a8a52a42fcb593b2d44a51b02c8f64b444925324cd))))))
(br 134
(br 138
(br 102
(k 8 16 0x97136498478bb21c5087f19624254450859c25d3f4cc810c31dc284498b90da4fca883f8eea797e26627cb38a9a4a1922769284f96a3389db220bb2e430b0e12e4845aafa27625c9a88e2b257c4b8c32662b83e83f98625c59d2526a3b85fa5a08125d2347c61c42d4f1774cc5cc9708717e96923256256af82fc57a5ecb88d92b1dc4b4918a1b2e2c6b98aca56266a7a7e2ee48458d330ce4eca7a3e0a9246928bb16924a5c85c91629eb58ad1694cd6733c1363b92b0a48b1a7253ca11721b4a891f08912e3b97e0fe5c41fca127c65808a4089f284a895e0772da1aca119685832c5f897544a48711d517)
(br 97
(br 167
(k 8 17 0x1850b1774fc29d1f2560af23e30ac225226a1a46145c0d2568b96046488fae20fe1dc4f8851521b4339871176045c82947f1691b496845c553245c8a929c2e28b96113b47c8592b28c25a2a6b8a765ecb0a66112439021121a41512e634877184ad1926389789f0f619c9589b02a8a945c6794622c46c9592d13f23e5185184a3b8519432764fc8b92f15e4384bc6487310a53847a564fc29646ca745c3b98e14e1022a65390a0a7684a914622c23c6789794e63a6613531c8f87b13622c4f8af2d4a1)
(k 8 27 0xfe6783698f2d65f427257c81146b88af8a22a446461081644284cf0bb95f13e61d1f1522d6a1a4226aa894b25a5381cc5496f0fe5ec5186d13e5394b11c07f5f49a8a31dc5711919c28419e508b9204b593519243829d431214aca896b31c2d42bca902a4af4bc95829d7d0ee8f90215e47d7109799e16c5a8a30874fc28d1f2842564bc46ca192b2e24489599e5098e12b18428c184a747c4acc75455922e12111903987f484368893364ccad8bb31abb9590caa764cc5d8a3534a715325c29cafa6a2eeb992d47c4385384cd3b2fc4ed1f064a5a284af91f11f4cc2ec5595e1362843188b25d771872e633a5e2864ec52c909772a25242fd4329c50c9999e15a544a497357c3bb4e09f25c5f8cf2964a453b2e12f5dc9994b4fc2b64eca72e661c9fa160b4b0250852aca2bc4ccc6a3e33662d2d10b5fc26c15e8587f2924fc8f9252fd7345d63))
(br 139
(k 6 14 0xa8b3a2bc09253b0221c558528408a32843c92514b3b41dcb91712c2224568611b4bf06d1725880aa3f8792bc3688911614e438a53244f8438bf1725c45889b0af2942c51f1711c447c4d8a9284b50324a746cc7)
(br 157
(br 143
(k 8 14 0x1721212d46587714614a27c518730ba146bd87712126cbf046cb526657c57d216542e8772bc4cc928770ae1841dcaf13667ace13628c32452a662a25a826cc91720aa508850a995e2e4b503b167242578649b61fc630b515e4cc9089a27a47890864af61fc9989090252abe2a217b1461d921167242578db0b514a324408a310a2a49b57d7d026d513025b4bca3614a1f8ad14d2724085881b5672bc294b519626c3b8d20c9604294bb0a5484568a915420426c528da1dc7d464a7)
(k 8 20 0x17321cbb9232660a521c5384d95e1fc2f6b9a7e0bea9eb397212d15e2e4b9a9e485770a714f2e4579211dccf14b2566381fcc71332ee29eb38b924231ccf57c1025f92112133c2fcaea661020da5f84fdbf29e0830a52bca78dac3ae60dabe8a911614a4f820c57ae667857a5a438285391922c49296d2ba594a692915229a3685797b1fc57cb513928657d210dd8831965f92152c2fc2a44095e2852d29c04329c9f92b17e5884787f284908ad0b114e648568bf0d45f4cf31d2f))
(k 8 18 0x26cbb316524a587715a50c4790b25608f4bc871332169f84d99e1765cc3b9250fe56d1f11b2ce2c4c39512c62840634650b031a666788c88547da312f23ead8368a6266c59430b106d2d4549360634bd4b04094a5d94e11b14256c5696128623d2f0cf4ac3d8ab31c2ce2845895e48454c2669c8b5684b99510af18d1465385a8a35cc3bab22ce12f5645a94e91a3e02bc23c4cc490ea5497b285a10a1097902053204372b2b4b025443ba9e23e2d8b49592a23692133c28c2bd2f1164b828c7718710eac92f0775dc1f4974fcb9)))))
(br 141
(br 142
(k 8 22 0x15e2ee14ead97312653ca10ed17e9f8bb15b0855c414e42942504b90b918e2543499e22e10a638af15b29c4d83f8c72fc0faac99e14233c25ca7184b10149021024f58d2f2604284b112a1942a94a12e2c425d0b1763b430c504a71794ac3b8ed1592c4cf0ed294a918148c504504b499e4cc768da0c7176a086788590231c768bb0b9254176c095229539139142ba8911e407f1da4ba6e4ec3692313e2944dd3f0ed4bc4d85499e19e6197309998e958bb0cf0a74bcaf1ce2be13d29c529335a49f89999e4bc8597e90899824d332fc1429f93729e0da484bf0ee67867a1645ccd)
(br 157
(k 8 16 0x29cb38ad2d44fd2f0b99674fc4fd5703929cbf09f64c2942952f0ee27d770544872fc7b0a519a27c8902e69c92117f544a561415f29d390a75449eaee2fa53caea828f813e90aba5548ca6e05a94e4d8bb13e2e4245371523349695748c0da7698e19248c9f9ce26e17e26e0a6549862e5bb0a708130c47d3914a1254dc47cc327a90b1635e5dd2d2e60a75dcab9732bc11f484928ee5cc5193329e55c494ab8a310e9b99a1722c425a3694e57cb985727e06d53c772420cd61c9097e0c314ebba3e1da1f55726ccf)
(br 167
(k 8 22 0x1723d88f91211231ca918124a1425945c89317655d4118e2821864cc518c70fe50a7227a5c4c0aba2c42da56499952a88618da6782665499e3c8428a91391421fc3691f30ca894a0a497e2ec4d8c70ee2848f9861ec42d3f2442e45389f18e4fc4496a11f15b31cb39574fc8591725e2726045889509f16a3b4a10538bf4e49115214ea894a049272214a89250a931c9993d29c2f8544a94ac544429362723c99e5784cd1f26e31c5785642bc1b95721ca7141186958bf26e0a130c9b04509b21c9b8da679174b42bc508932ae4b4a491f11f17726e0faab86f33d410bf0bf25656c8705f464a82aba3e979173342fc668cf0db19a5a81dc53972548668cf16229ca525a31d23)
(k 8 19 0x16723e2944489c99248ca709789784fd9726ccf1ce45c9b87392617e358678ee20c504ad8a0a7e54cab8298695451f17126a2a2288b542d6d2566685c457d534e49692327e13639c4bc5f54116a32452a3e45ccd256bb89c89c8b3aa29a89aabe30c4dd410e748c25a4649093927a55d1f5dc8bb160a72162825a98d302494a493d0a95745748f86492225e5383a9522d473a7213733c47ca712224a574ab94123e5f847cbf2d473aa25c92d02fc968a52ca509494dc0c74b4cf2169789782849797e859222161391394dca899e524a713626e958832ce5489c8af2ec57c9b8af89caee4fc9109baa2574a90890c6aee4b99f0a333d2d47c47cb530c2844bccf1571771374fcad85d92e0c257a3e2f69583e9232fc47c4517b14c23eab8dea089ea1617628c5f8a48a333c4ad7b15e618bd8bf4942fc5448f89327cb533559))))
(br 144
(br 142
(k 7 20 0x61abe55c4f8cd17226c6589f95e4a432c9317627e5f8a725615e12e29c57a66246ab99e19e12b0bf2beab9811864b8aa94a14ebb93f049aae67a662ae3b8504cf4eca4832c294bf1224b8b90a52a456cbb0cf335232e69b831d5b05d95e31c9494e2523787d0a522c31c26ca705395e658a199e18e50cbf4cc26e9d89198e32ced4bc4a45d9ce0cf4ad0b)
(br 157
(k 8 22 0x2bc4bc0bb534668b913f504adaee57c27c768cd252b3a3e21cab8da18613e9f8a21734fcad81193b447a66ad93f59c4f87f2be61c858f60f61dc958a710b1b424c53a3e5f93704f573256338a68a71da978bba961da15e47c5f94e4e4ad8a919aaf87681b4b29294bca72e62385f8999daab8bb96723255c8709f17621c5388f97e4ad3727e5288c93f31c294e715f0cd14e2a5372ae61c9f85d9ce31d230af0810a315a15a5c92a27c4684994215e638bf18422c9b0bf15d0bb1d4b91b41b4172309026181cc6d186176459252942e42e49b0b96744cd950ca5445295211f09fa3e40854a5e6184b17d24c4dca512f1761dc8b08b42c61d2508b48c55d333341166183994a2a44bcc73b4cf)
(k 8 18 0x2548f8a919a2826792b25e0a748ca99512be4bc0de1b54114a1851f2e46386684f847c6690267aa623e5acbe8c913330c63a7e13e33c1b4a718e3b54d0bf0c347d290a9a3e31c684285330ad9862e51f20429cc90bf24c76a5e12e12e928930ce32aa98b511623e25c47ca713752467867067a6e5244dd2925e14233a666194a1964bc1f4970ce918948cf0a747ce717f19604097e6195327e8f95b09ea3e4cca594e55d0b58c14e42c8f9861862ec76a7e25e15a2046d97657c5f95727e3b44992e03694e4b82ecc319cab84790e528c7061a3e678e70bf0fa47c3792516a29cb91414acaf)))
(br 150
(br 102
(k 7 13 0x15a27e5f8be1442b68f8958ee266439121ec4cc1864fa3e24c4592e0bb25c9f92b17e1fcaf021c5f85f92b2853323ebb85f88b08b1bd57095aa255c99a6e0bf087205330812669b95123e0fe28d97246c08a184097e1dcab94f24626695853d5747d4133c23c2563091f5044588f9762ac549ce13e2ac47c17c929332fc8915e5a517)
(k 8 28 0x9f8116bd8da5d957146a09612a22b61768f9222ac5493b1967392b2662c45f92f029e538771ce4ad3b17e4d8550ad184508a933c9b86798e1422fc738c721c5a9170a704947709b29ccf16a2fc33cc7122a78979ce45c4cc5f92b22e47c2ec15658a2e4cd4f4fc504972bc2fc2fc568a923e6788f93f29e324b58874a433c12a4ba3e5d8ad89799e4ec25c26ccf192bb9b714f2de2b62ec2ec4cca9ac64baee8f94e2b616f4ac5496b33c9989f9332d61dd4f2762663245aa521922b45a97623e48847c9719e53a6e0359521b49799e26633c4bd3b29cc70bf16329c4fd1f45cc3))
(br 102
(k 8 16 0x28433d1f1922249705f14622e4d81f4892842c82f8c630cbf09499e0911b4509252fc8704097e57c8f89491f19248d3723c47c8b8a510b1264b95e28647d6113f0810bb4dcbf08732c2fd2512909748d2f12927e5789b8b29352724bc6192e19eafa3e0971568f8bf2824dc94a2eb185d91f04b88fa6e40891aae5f8959571362fc8f88f9612821363788b25ccf0bf15e47d1747432c5045790e9d8544bb1521364dcb915a2ca958204872465f85f95e47d4f)
(br 90
(k 6 12 0x15d4bc48c252ae9512953b17212b21d3f13b24614d2944ed231b653891aae8f836a6e0bf21c9b84395e619170c327e224c7)
(br 156
(k 8 19 0x29ccf0bf15e19e8f94930c2242a4cf26c14e42ca125c284142b89612a2a78511625289e85f84288123e678ae8c21ed4f0a745cb908915b29e2be8f9492961424ad6930c910af11f29231ccf1e410a2a55b1672941026795d16d2ba978aab0aa792515b2be14a53867a828f829d5b244a6a7608f0a12fc2d24642853d06f154811191643194e254a50c231c2e4528f250422e529522d20852fc5881e4bf6045353d4dc57943143614978a694126e8f89b829d1732c45d1f15f4bd7725c4bc5384b8589424946194f15e17cc727615e29d1f04294e4dca556c15231a9a9425042a4ed0a963c528b133d1d)
(k 8 16 0x9b97e26e618da0f6508289b622c4dc9198e29eb49170ed16b13b3b4d08769428e9651555e445d4924a14e276af96726e55c5c93f22ea88bc88e91f30c30c9114a23a57829c49aba2b45797248c8cb1a2aa24619e21d3554448ca6b022aa5445098126a48cc71654654f13b0b94d4544c329258c8eaea0551814749594930c14e5089310e23aa095131c1026192b244154ab89323a4d8a50a723a5d84d9960a794e4749599e5c88e8ed0af32d175a4a9))))))))
(br 150
(k 6 22 0x958588988ad0f628c4497e21c458b510223e4f89d08529c08151ca72a2b482eaee8b91509726256c8f9152924d4918cf46c29c1628e91547c7688f15e33c8c95231c4a921)
(br 133
(br 84
(br 115
(k 5 9 0x11b27e4ac8f8378c5116938579353344d4bb12b04c91e9393f32c4ad19)
(br 103
(k 8 14 0x14522a18a24e428439421dc8f11d08f2843b8a31acc383b92e14527649cbfa42ab808f2452549c4ac1ac47a420d611e4ba4aaf84ed214651f0b994f49429e93a564fc619192661862328fa42b381ad1f56c11e11e47d2549c49c531274c4a4892a7224a3b93f266465371a324e1cc8a89395527222a4e49a88aa622354953c9789aa3e1120915248fa9e46c29ea48ee9284554f26a9988aa32068caf18cb388b4bc2e48c873122232568232a2afa2b69a98623d1f484a7)
(br 87
(k 8 20 0x2320b2a62544a497924a3188c9963349d84b8cb63c29c4f28a9089894953c484a794509923d2b03b8454c5494589314ac538478ae88d23a544508a2a2aa7a9205149d4ac29d4945428e4d54f12e29c29c77256928988c265809729c771324cc494650574accb4852714f1864cc8aa7e26203685e53a9e0de568988b993129ccb93f0a722a4fc4c448a3aa78b11dc13a90a3209d23a5249a93924a464774ac4c49c93f2324cc8a98a1215cc959068b814549d4922e4e5251191192f2176ae94e14a8b84a8b984ba8a29a8c94e4ac5298626230a32a4a90852a3a4fd1f)
(k 7 18 0x27e4bc9b866a3e28447cc31622620cb1b52112e13b1428a8a2a3e07347c36a9a4dc23425c77494b9112098a6a14527056a3e06308d1349da62534a4ae62beada421312be4bd2145c44852527454c308b95a285190285155248c8a4a6256c23d3723e8e88e9c253845449823aa6a925544495709385a57116a8aa9255d17232a794e56c53d371060c64796f2564fc87))))
(br 139
(br 95
(k 8 25 0x23a9e84dca14cc2424e51d26a5b429c18417c4b83494a4e92f484448b14c44853f29e6584744bd315cc9ba3609b94f46caa94d2669c935262a48b38bf84753d25eb985187f53ca11494ac70931050a7a27aa78bea62142958b195f17c4accd10657a2a15e27265a3229a09d196a68b9a7a5253127e8f82968e92523e4b861a362fa0658274cb51d7b2bcc991b32e5fcb196715152454c3024094757d1f0cd4d52104ea428e8854c4262475211ec448a792113a544ae89099a9f8a793f11d5dca6a522628c84747f0408fea48b392b25c6047090a07a1863f8e15941c23f84f0c352443ae607a6586689294f5a44c521131242368a31964acaf1350af4c49087f27e52d8714f09ea8e9292925619a988958a7b1e8e8a3a6a19a2da57857a4a19698afa4fc4fc94a963857145477)
(br 75
(k 7 19 0x494292af83254949d2b05ca563785945f05c9422452f12f30ca70fe4fc5dc4093325e1b445a6e15a57829d310c31722e630c5693d57cab98519a15f4f57727e3b829cc34651f0cd048a421b4a891502be9092954c8a893ae62bea395727e3b91923e4ac9d2bc5c853a666582bc5697719230cb184a43f87530c658ad1728fa424dc958e1095a729388c90a15649c8f8e11924e847d7311f32c9b92b0af4cccd13746c95)
(k 8 20 0x49c7718a8a8a512a2929984c89e8af88ab161470be9091529e988908a388d1ecab88aa9ab98ee26217d2b1212941dc4c52529e474262b4a2a22a9f92f1b48c82f92b4cc9d0588da3345292a27e1b440933314cb0fe19a0fe9891947c4d428e5246d49c5353310a4e48d85ccaf1922e41dc48449ca78c6659292444581b45304e573244c294f1dc569335240c21b4633028f82890a23e1b4b48852665940be908ab2726593a11f4849491927246c99aa223644a622d422c484618cb15e488550a79425a88c90a24e4845091911d214810cb2742744292146ca50af8368670490dab48c586d0be938618fe2d5491490da1863f89396ab98b88528c91fc5446d0e62d4af53c5241af53c5a9715240bd2f49c988e159c09e3b8af5940af5a46d1c2484cb454a7)))
(br 144
(br 64
(k 8 20 0x5349786184c4c31dcbd95313126468d1947c07730c30a3e24d790995ac998979310a693d14409130d3d30a0914f45154d2f627498ae613a8c92e8f85349aa3e55447d492323684c52709713d12f465310971dcaf0bb27ab499608d4f42bc8f93a5e4a50b9454a70c323e14d0c323e5249da5e5385399631eab8c654cb3ab623e9f84b89d22a4cc5c93f0cd26461a5604ed7b22a554a71154ad3123252426253853abe1d429c3aa8a2e69e91947c4ec2ce53a5e4e44548faba6181d49ea3e12b2ba8fa8a4ed4714909a98629457c3c8b98a2a287b2328f91d68c026a8a4b8bba7a14a8c95f47c3d91d22abc96b0618fe59c5d898afe28a95895b0e47c4ea7e2624ec8e9394ccbf04ed3f04ca924ecbf13b57d7713f61c2fa4fc9e9354ec4aca159c28458caf29c4c42bc9da569389d9272324fd5714514530c8c8be89ca9a4fd8727a4d45157947ccf)
(k 8 20 0x50830c1423485097252a562eccf12619ebf8478695cc06d0de5fcafa9224c98a4e08d29c2b4294a68a111a2757314c178928ca1ec2b43089d1762bc9747c49c8f99614e14e5e51f31a515190cb4fc12247cc32322ec5c8af12520c9f99e0cd24c5548f88f97214a508ad0832bccf0af19c24d474ac9500c439a3e2e49525611905da3e5389d2544187f10e132478369964ad3105d851caf92730c8e94e23c3588325632c9525c3d91527e01bd1f5f49a8bea4a2be5392a262b599e3b8bf))
(k 8 21 0x1b4972e47393b1651ce27e8a91e27423ca30d60a1262478478a7a2a618a48be9383589d05d454b10ee6784795a2ac5a83351d24a0a123e6784b830d1d19a2b45799e4d444a8a39d2b0c69355153f1254c40c94c4a694e32c28a379ce5549ba522e623a9b832253a524654546c26e39d2b2364749792729e256358cb12b24a2c47093113139c8ca8a29d33095a4a25624e47d2533c49ca72924c453d1d23223e8d93f4e429a33caf25e47c9f9392624a48c8ab1ce4e92a23a49c22a1422bc4891e23a4b93d49c9c93123251c9793713f47d2b057a6246c9e91d2322749c9ce408bf))))
(br 138
(k 8 27 0x959725946289d89d86051751c9995e1dc4997e12b2fc459332464ed1d05185391e4ccb90e61f40ad11a4e53b26246ca72660bf4ec99ace0ee0c62349c98129c29c5f464aee234af932b985387705d94eb99334d4484648928a68a74857306d2425cd7d51caf1872ee8e84284cc8f4ec1dd1d48c23a1fd7314e50c9992345d1f36c1363851f27e25c528cd18621c578bf22e4f94f24e4bc67817e57a564cc9188ea2e3849792729e30c9d98e32c508a9)
(br 147
(k 5 14 0x1769f84b935129294658af45c45d3123a5a44ad1929a33c91921)
(br 140
(k 3 3 0x16a13e5f8a7)
(br 141
(k 7 26 0x17e23a6d92111f0909451e44289f0515331326d9221b64b97e17e3ba7e17253848c9897e5249a848cbf4742451f0a891f36c854dc4749f89f8e115ea28a2aa21c29c93b1866385fa5e39c2ba9e83b8a115e908485314e42c4e11392151705f97315a578c703997e9f93712623a2fc971422828f843898a3e9d8469450f2488e10c918a2847b13617c4495b0ab922918a527436c9a9210e145cb519a23e548cf)
(k 8 28 0x4d8998af4fc8b87b12e9094f26e31c738cf09d873057a8a3d85cd214fc26d2311253cdb1ce33c4b8368ee27c9ea3e4bc025d212fcaf29217e9c8909da32d1729653c22e99a7e33c73890a6e0a393945c5c9654849f9491ce53c9ba4a4ec45c9fa562e6a281dd1748c97824a5d8172368bb29c9b957575211372421369293a2429f81775f49ba424fca0967575450e625c1da4848d0ca5f464a728f88519a9889591f24a48c9b9392c65b4ac94f26245d2905f87b24612245cad0c72bc1446d14b2e4aa8bb4845548505fa2e13718ea294d4cc1427691f1262ac5d8c31724b92319e29479045c568ed14f4ccdb13e5f84b88b2b6242999310a148c9d86d31c738cf25eb48a195727622e9982fc9729a9b94f1ce4bc8f8604a4a425bcaf94f23e4ecad8e71ec4dd3f14a33d5d1170c712e4dc2ed1f22e284175214cc2fd230bb1ec2f8a519e4e8cd2728e8a9))))))))))
(br 102
(br 135
(br 147
(br 99
(k 8 21 0xb987b2cc9325a1129da52166055071424a916a12a5992124c4f8af32c059ae2254a792627c51913262948ad1524246b08926e166988988409612625988913e1665089897a2822e25052559c0d22845e8e70b325ccb26e908aea769e8918949665181ed6f0551aca395a2a423c918630fa224a18a12761520a923c0f48d1ec1ecaf32c5186b15a9993a0999964ed1d19949432d090b4a124e54711354c5742c24c55d1775c57512a54c155994a425c9e9691020e2a38e12464c52d032d3d1ce4a46493a9097613250412689a124941ad471254f44ecb5a864cccf02cc932bc0bb5849e99645c44892923226598ad29e14732c2cd170c91ec2cca315a12e5d8494b324c59ca2a26b9857aa64e8a1a7619d53ca9a5a8a89d8a0a5a2bced)
(br 89
(k 8 23 0x51c30a4a4b4564a116a5e9411410c284aba4748a9292c219e0771152125748e9395cd7131e2d4ab92d2524dcbb29624a4b494b2224a252a38e35044553b0454af16ab99612768582e685a4a4b48a94f0892d49d942a984959d147147169324d685a4af6848a88a8af93a4f5714944fae60530de9e8e30a14a54109e93a0c2948cf1c645485aae252424c29732c29d88a89f0cb13d4ecaf0aa1252bd0b2122ec7196a90819650865a8242c25d211211c43f97f1729e825c8594714a4e92d22a9283592953c0d64b8a6a169889e8f604b9965bc9687f1c69e91e21c04ea16b992d0a692967286216173494a593a9e89ea5227a42ccb2bd17)
(k 8 26 0x2854b276126478951210918e24e85eaa62e655c8f9722824485795a21223c5784b93e4a97612a3585751f24224c359430ee44ce709914104c8691211c4a08ee099234548b61f499a2e2aa5149294f07d4f49991f204204790408f65082048d1fc4a95e1d44484f4972524544a8e724c13a4552114a4f8514988ee2249994711e1fc5753d15d2627389f1311412ba45c5ca7a4244fa4214d4851f2f445c9687f1212f45795d2d412e2129092922a4b43c8ee18c3f8908ae8762e44091e2bc12e9093e5d9961ce2bc508890bb2424789f1525185d88586b0bd14652c5da2690890a6e678e3)))
(br 112
(k 6 15 0x8e8448a3093284153424bb262479172f404749d42c99aba284bd0fe2945f99614f11242c4e97a9f88b92a04e92e4249997a548e3)
(br 133
(br 144
(br 95
(k 8 17 0x58d1723a2e6a283b51d4e4a381dd6308716c5da7614757454c4fd475e415e4093945c768a38b92b616a768cb5145e451d5d1da9da7a2c62ca9f89d30e574948ed22e09758d2f1433228e8a6a12b388a8b89650eaaa93d05e8a31fc25e4fccb1723b8e30d64542047545c59428c4396b0cb2bd171842f432c812d63e825d652cc32c16638aca6845ca12988bc8a68712b6102a2aba17a5aa3e0af0af274274aaa8a46c262658be604302b88a39963b4a6ac6408274b49532364b94d0da14d5941dc9d16359d3116b33cbd09c8a12048709d0a28c257965142598b88bd04093aa68b5aca13a0d2b28c9a6259a121322744c45993d15650caf19646ca997745d25)
(k 8 28 0x3b93d2e64fc36a2e12517cbb16a13a5496332c970972141564b92a0535cc9e8651721f4bd0928ee32cb1a3e17a4193b09d2841721ac2e48f8ee4b87d142212558671062549304f41323ba8e6591f25c32c951063f88715a28c1314945a86f1da19c4c44bd8b4243b53f25c3f82309fa2e0ea98898aba51432d09145262928be11b2ca2b45092e1dcab90e4ecb30cb03e84b93b284811262ed3d17a212020ced5144396a1c4648811421bc4c465a2e16a92a7a5982ed3d2e44a82767696621298859861c934c43eab61da2f8a38ed12e17c3e8a10870b658c558730fa3fa8612e276769062768f88485f2ec2844b9963289e8a1a1245c5c8a38ab1061948487d007284aaa1c4be92e1324687d274274570b09561bc6132c27665afe13a32c65c4ea4a254bb09547c284ed1dc16a4189523e56c549310ee5695e1251cc25c47d2515a418bb0a52cc2ce98a12678e3))
(br 152
(k 8 22 0xb28812d69297e08eaba2ccbf11a6782752513d2649716517d535091ce51cbd04755529e6849925e4ec8f96511d4f43789528a2a432d152521f4848b294f2cc73a7e0f61020862a428c3f8388de4e966578298991522e417caf1464b82f94f0f69b85e8b60af2525991d17225c2ccbd21412e08a1694943893a578274b695e2f5650ea1842f4892cc770e617a294598c91222a4568b912a5586b0531660772643e89510213214c3887d06e1cc2058508917c51d3d25c0e62bc8490228e55821122b481691dc992bc5e8911121f45597e4e84084497e3086f0ab1661bc3994f1d40be5d4972ee53c398d6658aa85f95e438559ce38d17)
(br 176
(k 6 16 0x284598a90aba76578b911f25c519da8e89c94f4543e93f0a516514d50c4ba2a4e49b93d12a99859a5e27284929)
(br 184
(k 8 22 0x14f04094232c5589e8451120dcbf0cb2bd170932f4554a78932ba27e9e93214f2a5590a10449424e42e53d5a45187112276a3a4bc1651969995753c4f4ad92f45c9da2a022a2a22569196093474a796633c24c33d6b2f45a42cc51a2e1392a65989e9b93b4264284ed604af1722725d85092633c5a4cb1ce14f15e58c268895a4739472ce2a63e97a4085082cca1192ae82851505099259a2e0a12a4790c42bc2725095d2cd590a9a2a208599171172bcb284e92639c54cbd1c432c914940cb4dc9d89309ba7e4cc811372f49ca3a4bc2d24e473aa632c5f9654950908b97e26e12e27a57a2e16653c41a7e32c6794224d29)
(k 8 19 0x53c4dc65a7e2bc9e876a768e9424bca2829a8b9532c653c22ea194f52c53c57a7a0af53ca915d4cc9794292ad222e22e5987393f2f45a89285acbd0890ea8ba3a3b59119124a8a82cca910403f97a8e9424cc26e5985e9731461f4bf15e5b5171da40a7222a1523b499a3a4bc2a659819ea99421c5a122a204a295d495590474684a996549497942b485e850a2e0bc872bb9472be554468554a12ba51d911523b4b2a4a9c94501669b9394949d93323e4bc54d15285596c48482847685e8b315e8ba3a0b32853d23e5149782d65e94217aae8528931c426650ab2928285250369228ba2a42453c599390a91661374e44e4cb45cae9551762b4aca3a29a14f7049ca2e554d69992ce564ae8a94942a407f284598754744953917624c531252642fc610fa5e8b484dd1d554978b4a4a84902c084f4bf12a47c0612bc4994d10612ed08c0a4a29ec896607b1668b99119e3b91f28529)))))
(br 84
(br 113
(k 1 0 0x0)
(br 118
(k 8 21 0x2f02ba9e8a88708e16c4a8830af0308fe1c43583d8ce1122bc872844b42348910e419660f63c81fc2d94255c6f02d92d23eb08791421ac8f0378409120fe21ca111a5985724c47cb38830f24dc4b51714c15e28420a3a5c85089d92646cb502d846844a9e498af15b23c418a78891411c490966968a595b236b98598a788da4a5ac8a92611e57aca2c22c229ea08914b490a766389d8bda5a46c9f88a86106115c4187f0e6254af14a276478b91dc4746392109315e11259a4a47c970b927c2362b646ca10b65984792647ca3)
(br 103
(k 8 16 0x57a261321e44ed1f1421bc358c726e1324243792e3b85c86f24a1210de3ba2606f21a284ad4dc0ee4dd1306f47c5315e11f1dc448494772844c97a28e0f214c9290911b1bd1311306b0ee8e9426392606f31c9289928c1841dc6f17346c10eb9ab625a2e657ca122410e46c9b92623a51c7911d52c4682bd2d0ad0ee90896ab225a919372622b64b4aba3a21c6f0c291292a822465653b18910d24c96886a7611a434650af22665d650ad9264c41ed1311359d7b113056a8e56c59c9310e578bda5a37a1259933)
(k 8 22 0x2349729e9f9171614340cb2248f1562bc1c45786f14221c55a9e1974dc9709715ea184188ea6e51453d5d11d50c968194449964dc1b55d4949300bd6132c47923434c70b3a4a0ca578b6a9e1210de578972ae1265aa9612625cab8875ec9d83886b0af09795e08344c578b356c5b29e15e3d86b1914b5250932d450d3b31c2d425c8f2644ed3305084952123a4996655c5c8af2ac494235310b0a6225e4e5254fc25a98a6615e13a2b69f98ea184493f2cc4c451c2cab18ca515252c29088984ba7e2424fcc72d42bc16a49a5a4e458d33121126928998ea8689f89f89f5ed4f32c0894e49091d21a1122e657a622623a99627214f312a5a4a5c4235311562da6252d0af14225c4499659a2e8a84684fcb52f6264a091d5842bc5313121ab392517a26e4745a91221aae82353f17224c4794753c264929414851f12113324ce7))))
(br 161
(br 56
(br 132
(k 6 14 0xa784e97e09896657859a1a264af82bcb3172ad93712132c4bc4383b8af51cb293f2fc31d332ec32c598bf1795744e8770bb4fc8b8fe1661022cc9d12629489)
(br 171
(k 7 16 0x4542ec55a7e38c7389f99e0bd2641f54129e0fe25c294ab45c3782647712e678a09ce4e861d411e432c648bd142081484bf166166a78b54b42946793f2261328f89d9661f4988a095b23e8e91505da8247d0d13f21aa78b509e82f275172bc52ced)
(br 36
(k 8 22 0x12223a508769151124c4738950ed2425990d1c617e65a5a12d242508aa0ab4b44b4a12f447c71b3222a664bb1412e45a86794a25a38c7688919e22e3b4b30932e45a84394a266266639170fa3b45a8f21662ac1e47d16a4b8bd8c71661c68b8928ee156738638b31964b86396a21ac617e31c2246f24a24a598b493329e508638fa1c68b8ac9da28a5aa7e04956525a3788d23eaf84126620c4845099e1fc528e31172f4658e70cb166454718430c72ec3f95608917c418a114a0cb1762f9664b81b8558ee29e4989992e12c1053b1065f93a0cb0cb51c2cc4a917594ac99111753c4cd310bd4749d21a17a8f84090d0b32941849510d53c2e47d0e72f4999760f624a24a9e931125484b312544c8f93b33caf)
(br 21
(k 7 18 0x2ac4548692e38c4eccf0ab17e3b8b2a2e17a7384849322a224868950bf32c5e8b31c60b325c4897624a9884a8e311531c5d95639d2d0e719631c5e81d4311c655855942097284528ab17a39c264c710c33c8b9661c62ec5e8ed1669684b8ab0cb294508aa9f85087391d2a645c4755d24a1ce2fd2d5048a8738ed19e5e4911e42ec1022ccbb21a4b8930fe09532c0ee5d87b2cc24d1f12533d4703b0cf1763bb0e2f22eca290e39c2fc6798e45caf)
(k 8 24 0x10e4b5412d226612615e67867ac64b5414344fc7d0bd4c427633c3e82e5ab12d2ccbb5045051f4842f48f96a2aa50498a2e38c294a089d1422d4ed01daae9421228a8d08913321429fa1a20433292ae216a22ab193f23e47476b02ac87925a21a1a12669294245c71832cc29428a84f52d19e32c9d90251445433d2527e4b421a92976c0892892a7a4cd715a458c99838d2f18e4cc9195322eb488b93347415e9e8bf22e61c718ed5744748b93a16a16a5d87195621a578a397a96a8209d09d2bcc711d4fc2ca8aa2e38d310196328772bc2a94d25a1d54727e0bb1963b93a0af0af25c378830c21ac3f9962f49288712615e6785d9722cc5aa7a11d2a648c992d650431c3e8cf2ec48c6124a2d48b97e14a176678a3ab64fd1f09e9455f41a4928815344c51709ea2e8ea2a1631fc4385998e768e3485cf)))))
(br 49
(br 115
(k 5 12 0x434ad8adac24ec5853f24220c4ecc704eca79764f9961065089e95e13e2bd13)
(br 99
(k 7 19 0x17e1664942cd1d07b2bc20cbd06b05f32c9d97e4cc4f4ae8595949d059a4a32c2425984b97e5a84846f27c1020de4e8931322452d0cf8bf2764f87332c4f44487b13a5eab609a2cc9d95a24a32c568ee0908be6594f2e6c68989411222da86aca102505332ec8984e88b94224c13a59a4a2644f88993b29e56865a7e4cc32c25c8109927c488275252ccbb0a12d42743d9332bd1508312d24a3587d2666784c811d16c934ec3d94b2cced)
(k 8 19 0x55c3d82652124a12515eb3865a3a5d865a1a9e9870bb13a1329f94f2a62ce86a2a23a8f8ed1c61c60cf0d60e6768931c6bc91f56c1da3d84e12cab89897908faf238d5b18769c5e4489214942cc9284c8931228692109c23aadaae2ae2ae908e323e2f8952ec2bc5989323e1fcb29570e31662ae2f85aada2ce928952ed4509091f12a5d979106b58454b323e1764550d1da2aed3a761760204bb4950d0bb484484a989f112ad88aa76262455572fc718b6438c285648e96d26224a2d4532ec2da7a2962625da2a1412ec6b013a4245f2cc8aab6037a122d4b32bc3b9250e6cb87b0bb0fe176434495152641022f49f932ad82251517a5a9092fc17eb3a6602da1a484bb47c20c3793333c7192e03f8b6296359660b699845435a4a0e607316d3d56c1aced0af4ccbf2d605093a1ad4b0af2fc768771ec2bc5f99638d17)))
(br 63
(k 8 21 0xbf21a29a3b4b31214ec2fd1f1c62c632c5582fd6319638d3f09562c4842fc71ac6bd87193e0be5992e0bb1c647cac923262475410aaa824348a91f25a2ba4844c54110e8e8869214ec9193210e474a0a9e10e3788a92d2465a8ed212ab8968929662d45e89707b45498856cbf19e32c3b4a68cb2b624c5d8cf22a5789d91f13b3b52d0678ee8983b8cf1664e8558b325c061535254c52112117e8481e4b314f0492ccbf15632c33c1bcb325c1ec2d95e02395e32cb30ec2ec32cbf2d233c32d8f0612cc848ee86a8e17e19e5685f931574559711792ec33cb311d0cf4841dcbf2f44850905049699e59833cb35a4658b48ee47c2ccbf43433c4751f1da9f8e34dc4942045997347428452cb29662e62725fa421422bc7705796698a2a0f62f436a662549b85985352523a579da38d170bd04a93e2b4bb1421066784195e45ce7)
(k 8 23 0x508218a51322e421d3301dc9c8f6a391f4ec4a95e24c1425793e28e2789d8218932bcb30b317e2b64f89107b0872bc4194223a5c85f8998af2844f8e626e498b60af4ed6b13722aa580da3990e1bc8b8770438e64f8d604a902274b328217e4c88a96a244c705845ad3159ca981b448b0220450a2e8a89319e2548f95d17a5c4a0806f5053d2740de3584c8f66787d07d45422a31c932d456c8aa2e9084c51508745d3314713153429e5a41e5414f49889fa424e856d2115e52c56cbd18e4fccf09997e2cc2f4cf2245c4999412424c45b0bca4248ca994147c09d4854d25a4e49896522e8aa4a38c4fc2bcbf14a17e5a8b90d629626e2d96624c2262d93e2aa2544484c97e2d4c73b42fc49a12468bb))))
(br 175
(br 113
(k 1 0 0x0)
(br 70
(k 7 19 0x3d8a5849853c7f2bd5b1562d4368a5a4258c9d8b984955b4f45ed632ba4ec1024ed1553cb088ba824e9664cc738ae863850490a4a2e28b817c534c44841c9329e93a6583ba2609f15e909150ee54d1f03ba4a1ce15e3d91b166115165494448f64ec8da8e8982bc6f2c64ecc7051a263585e8b947ccf09718e16653c8991f12a23c3b89f1424946b22a294578b9096857a765991316ced)
(k 8 18 0x13a574bd28e12e5a85ea66658a322a1ce678408ad91f484504790aa5d844ccb1132ad3f22e3f820c5b08f098a3e6593f13a39c7f07f45412e5c8832761fc479261066795e15e6385848ea7645c1fd3f25e4e4504899474b45043f8c2a4227e50a4a4c45744ed2126211729e3fa3a32c5d81fc51c9d204188510c227e5084ea8292a7a24a484ad99e28286808f51c4b96a16914b2bd5b2fe12e4c4b18be8b8831fc4845a9812ca22498898a5a25a4f49c9592425082d94b2f62ec63495152cc17c9d8b514a2e4898658e712127e5d85d93f2ba4344ea264cc1ec44cbb33c25c898cf19628e869771cead817d152e68b8fe1662ba22a8b8fe39c5da9e0771fc868af47c71)))
(br 182
(br 134
(k 1 0 0x0)
(br 70
(br 152
(k 7 17 0x45422a5fa66639411665349e92d1022f42ac949a53325a46791514d6142f423c2fc4151c3b9412aa52c104cf4fd25044a5215e2042d92d0cb1dd1508d97e3689517a8b817e33d3f0bf47c9989327252d250594f49d94117a4b55d0bf17a2542f4494aa9414fccf2ba848e3)
(br 160
(k 6 19 0x1851812f42fd654949d8cb1534b4b095d0c097aaa94f063a522745ea262a645cc09294f46145c52925a2529e9264cc4944b4bd47c7182249514f1662fd2512531ced11325a53d09)
(k 8 30 0x1791da265a115d4948a816b6a464851c5083a19e6393f6843e863812ae98d3322242ac6356125432459889165290da2f40757929a0b28a8c22c23b4929021c412d14d4f4ae94238c769476845849ea2a4ed690ae8b0a5ad093b26e5e45853d6c425440a720cf156b093916a6c49288a8bf1426391724413e33c3ba5245c638211662f476955089a5a0844c94d26e554ae9251dab489293d2ba0af2052d0fa1c6948c21250c72ac8d9221225c8b515e2cc5e88218e14f5349993d1844f5151023b561040a9a3b4c289517a594928cca529c88a8911c43b46842cc499174a47692a29a3b48111745424a6797a50b020b09025349299e8489282752528408b9421653d574d28512266349c9650b315e16436a4a454aaa5222ab089988a93f29e0deada4a3b4aa90229a28e13a99a4a45d090cf1c571)))
(k 6 13 0x2724cc9284aa522d41692bc9b8bf2e29293b0a78b314f302294af5744f83b92a948b886055d2e247d2926eb0942252494c714f26e26e4a91f0971662fd2518117e324449020c25c93d0af4e45a89298ea0891)))
(br 95
(k 8 18 0x684b0a9e484c2aba276a282d890a8a564a782bd214ec389374f4076adaaa28a58c4f54f5044ed3304ed634f450a461554a51709e95b2042bd2128213b266b49421260f62c6d9a764fd371212822825098f266604b995562c1ac24d375ad1d05ca3a485391210c7a42b085087b4ec0c23ae329422bac8846b025044cc276448b32825357b2b640a9e02ca76a78bd9021c4adaaa0b2169604505612042652113b12e224b54f52d06115b15b4b4810e22664a5712968a852c908f62344489d14f1024ccb191d14b16ca117366c50450ad624c242508931ad25)
(br 89
(k 8 18 0x3fa8e2c61132c2a391729e5786b121121194aa93712558c5054f2854b1262c6302a78a0808e4095e295214f41265ec833162844a95517553c27a49890a8e57a5a1262c2a3a262522ea9e94f48c51d391370a121c63a3a9d84f41a56334262d212b255451d1311327619cc593f22a554ac8ca4e44494f057a9e29e9d9452aa44c9b8898b995ec385793a2c2baa522428b8204575375d4254a10e250453c53c2b62c909132aa0855d53d05aa7a28411a3d89d2822554f2bd2d1172ae0c71bc224974dcaa8b0a264ec2bd3d4755b121090a7656ca98ab95b2b2a0a7a4e42e49ea3a2b24e55512d139302a097153c282564a2ab65c423452a7a9484993b44c2bcb1a4a0a517c498871120ce9d8a112d2429b9130bbae256d4f1ac45cbb8474810892849f29e29e4393b5bd1b)
(k 7 21 0x8d8c9ae616c6508211d494770975842851308d91547cb9099a7ea784182594a9d852d59056c650ee3422041dd81252c994112904d4b57912d25220942a789491528a4ecad8fa22a4a496ac214c252a3a260ee418b093b16156cbb91d4847b11d4f44ec25c650ee0811ec11a3d8b0a5245c52ab607b4ed214f44755505b28451c9da2623a9291e57889))))))))))
(br 132
(br 103
(br 115
(k 6 15 0x4dc5184795a1dc4ec9b8479161ac2f4832b66385685698e8982049887121649489ab627c9092726c25cb907b039113274a893652c4593329e1368585f2bc26cbb0af9352a24bc52d0b135484bd1721dc5690d13e2ecbf)
(br 95
(k 8 18 0x23a4293b4ac5d8b39491494bc8583989f49409b24aafa8e5452b09f1b52109f4dc0bb26e4ac9f4bc1cd472163b85192b53c27c4851b0b92925548e8711064288589a242188959371a411a348da9f84ac349460fe858ab8b61463385292313a26c4dd0b2ec4d416c9b2168d83481a485a6e15ca310e24c3b91a5984d8989251cc3b81861cd350934dc9f09a4cc2a88d93a063274a888926c9708d0e618c4e8ce12513a4dc9742c2744dd211fc2822da494b297913a25c8d56c1f42715f1a44fc6308d5444fc9986b1fc51c2748126c26a9ba165197a11d5044ec2f63f86b2d691aa22d61ed5f1410bb1fd2f0974ac8d805b11c429022cd472ae1572141f8ae23651cb397a1022949726d0d)
(br 145
(k 8 26 0xb315126e07927c5b0961ac458fe0fe31cbd0c62e4294711362362420a3ab65cc56d3723c5b2361c4c701fd3b31c968bd0639269a88513a484a593f03fa7646ca7a4e0fe4f86b2cc17b44cab94f24d2b12b1524587d04f8459666390628e4d828e28e5e93756c4291e0c756cb29152a22765496628e4d9460a20b64094a1164dc3391b2b65c85988a92d2aa24c9fac2144388aaa424ac4c8a515524a525511a48d0ad9364fc2ce23455c3f26cb1a5e256096b1a6e49c97)
(k 8 18 0x5c8a897a28c52830c4087f24251ca91762942e48584487b05130ca913a5e8b1a923b88312714d2f42352523a2c221a95a421523891e07755c485492b44fca393726209d98e89897a6e14f2f53317b0d29591a0a38409364686b15aad84ba6e62426d130a92cd2104695e25e5985848d262484bd15a1fc8326a11326e4082354729a98a4e9680891dc3d952524358a495a55d370e21350e295ab60c715f48493a5a2ca9a9550fa1c48d03baa24acb914f2264d8998899354b43884493641a8215a5cc2ec5e8ee24c43851d3326e4d4a092112e14f0815248d16f44c9ba4e26e56a5a20c6f08105c88d90b1764744e8ee2b41c49591e23a4192d4dc4d823d372049712718479))))
(br 133
(k 8 16 0x1660a333e5acbda4a1252cc2f42ccada369b88daaa9a8a59554fc27253c4485d1c2408712c28e82bd3f4544cc15eaaa7e9582052f1314d42ceb28cb5545552b0554af2765353f51c0e22054b49426a929472622869f92b2f5212fc2aa2bc8996a2964fc5692b4dc12e28c59aca2d238628c7f2f64cc2644ea96296a795e2624d4bd09897a1469a8a8a965cc8da6e4acbf45c0c3196579371c25aa4e13615626cbd17b20c2f51b11b0fe5f89b9162622aca90af17e17e3b9370bf32d170ab44ce7)
(br 138
(k 8 18 0x5588121a12e14b4c55725a5dc2be95ace1694d44d98108150d0d052c8112d2cd2f0af46c2cd230b34ac2349f09f32d3f09a84c54b2a24ad2f28659849a4657c70a8e5f8969161574b4a901c55f2922be4e8ad81357314b56c7f2d25797e1a4544cb032ca9057afa409494c52d0a592d0ea3896a01c49732c4e87f5452345c4b425c524989712a225a4995e48cb314b246658bb49c09308127416c8907709d2bc4993207a194ad0710f68b97e0ee4b8708930712bcb557c938a3811aa4861584235511324982048d1562b469083156658b5034aa22245102d853d2b13f434cb11a132235490b324c4eaa2388e148c1891760de4e84535a4c8892ca24c1043884b9324ec1fc8d0cb144a94c417e2354312f57c54846a4e1135855312729e9884fd614ac2fca78ad2568b9020a222438b224349a8e14b4c7)
(br 93
(br 115
(k 5 10 0x2ce91936ad84da865441dc4841129b9432f45caa228ea7a4e09b27cbf09d17e2f533)
(br 147
(k 6 16 0x16a5989d95a28c4e98e16a968264b54cc2922f44c85e8659121e44caa22540c6b093a1dc568b312f24c9680e2a488912a59a8e6392e16a48c9f)
(k 8 17 0x1732c21fd3726646c5192e12d4bc8d95a13a166448a315a53d230708712760e2659320e23287d08f224385131262421c44994f2cc18c44d2d2b4b50a3a263844987f2ac26a17a4da5a26aa59510fe57803e3f92e2d49f09713609e0734cd3f13f51c21d7b48470826d4126e072184c6a429a8a492d15a1844344352d22451c3f90215b28e428691262bca509b1234849d09313a25e48ca5594b308712e13a5990d0a0a5e2b691b1a0ce2cd7909757c2f299a9e27648d6508712ea88c60a389d4845992523a97828cb346c7709089a89b56c5aa5e4dc8d93e09696a9796727648c4bc1c52d12f48d351c20be27e5dd3357c4849d91d2464e89793553c242659490ee1234fd5f1352ba4354f27646d510810ad2f215aa88930ee126598ab1fc4e821d4309924a2755103d96a9a8e29b82663484992d48c3b8fe0fe9284ec969322764b49d1c413a38a363854731cbf)))
(k 8 23 0x2f432c2ad3714714d4dc8f2a44bca796a2bc12d4bc9595f32c971722b44d84b855d5b2ce26c631670ec4358f26e13c4357b2560e225e468991472ac4484ca6e0bd132109466397e24612e6589b49c2ac578549212462425599606131cbf11673832c17c8d95e12e5ec2940f99648d210c25f94f11224256953098a2e518234a508b97e57851a6e2b492a5610215612b56d171175449781a8891fc12d24a2f83192e07c519024d97e1460fe65a6e5e825d1725445827e55a2e5482249792529e4ac17cbf31e0e2ac88132c25c4d11a28c0892fd2509ba9adc840b4a24a3c8b4a3a12f5344a985504bd0bf26225c9315a0989565f92b11e32c3d95e26217e18c810fe2ca48c65a42254234a18891c404b25ccb15a234479232a470a5a6383f84791724a1fcbd2aa2b44993b14a26c518af11a9385485489731c518bd15e18e448ad11e2fc919ce4e8c3)))))
(br 138
(br 133
(br 103
(k 3 5 0x2ecb385b1812e64b887)
(k 8 22 0x186049d5f29630d573245a8599568b8931c62ec9d82649b056a4214f090926b992b49c204bb1271363385c88d1dc9f9920909265a85a4c926aa78c327e3b55705699226d1713a05f24c4e8bb25cb3032aa595723a4bc3b864a8e4fc938fe25cb31da508ab1c6578cb05d8a323651c9984849590d27a9f88b8b0a424f49590d4cc4951b2855f0772ce4c49e92515b0772ce38c41a1a0fea18595954b0c0840a2e19c58ca31665082cd170eeb28bb5a45a43f94703b8b32854b5cc09d132b186145c4c49f94f0b31211dd2f09faee49497aca09d21aa88b92b66445b5710b348453ced45c49427ea394f4bc67090aee9da9629645c5d8e325c3b44fc768ee15b28c999210c0ab63f8b4931242a192b0773b423a408ed26c13a0fe92ac63b57345c4c4ad94f2e646c9d95327a4ac8692f19c1363b4810f64343b8769661b4971c624a5dabe5784cc2ec99abe46c25c86a960b352d474bc931965f887))
(br 137
(br 99
(k 8 19 0x6485994227c3f8a915e25e4682352559c4bc57aae25e2354f050b3224c6588d15e9384d4c92ac5a8cf5a4112a385093b15e618648c4a8e9284d47f065a7e46ca489f2a4585432d42a5571c20932bc2849f0a123cba89d11a2fe648a4a7e9382ed3524e5ac7092528a594b49612524754f19ea58458b9ad62d42ce679490b0a6aba9471c2a78a489f55c2d449486ada384bd93519c16ab093914f16a508459969789285b54953c9c9211c29fa4627e286488a926a18111248a9e55c2d52709a96a2a493823d4f122468ab5845a4bc9290b6a4ea48a6894aa697893a56434524a9aae1491fca996d2ca2753f14318753cab95313511a2a53f0b58fe93897ab62565245a9261ac53c9d03592b30ccf58430e49d352b614949c15aa7a6ad084592526a56c53d4908130c5aa7e0c34fc959391441162d53f08930c6909a92753d2914927e4ed5721ac8824ca78cf292a1b0250830d3f292474b2a623852d)
(k 8 22 0x24e0890a92849f1061123f851a3e23e3ba5a46c64828c8da5a5988f91e2ac718cb17613e49c658e31762ccc3a7e12647d6711b13147d2f0ab84d8ad29e9394b142598c30811849f89d0484cba9638d270e24bcb50a48ae0a32565095716a0812d23f8ed1769a876aa60c2585290e2938b485a94f55d2f2626052d14f13230c30826a768bb26293a5a38c7712d2ac32c5d8b093f28a4e4c0864a62485572ce8f95e26a0b355ca49731869391b12548c49c91a7e4bc558cb08121a5d857a3ea382be4d45489b28d230b30349660b31bcb08684a6ad20ce28d6130c4accaa4a2640de59a5250859a62968b949c3b8919062eccf))
(br 134
(br 145
(k 8 20 0x17e29e17628c3fa3eab89985f85d8cb58c6487147c5992e16325c2242f6408892a227ca12fc2ccab08f97e1a4751c61c62fccb45c45ca592b19638c45cb307f2ec18125d171762b9870bf176b3838d1719c6555927653c2fc5d93e4784488b8a894f0a12968b8fe50c5597e2a54703f855d8124a4d8a7ac22c29a97e4852f0b1a6649447c5b49b2864ac9709792e2cca3ab22d69d8c082cc8b2854f08d9422fc5d9872ce25c6733c19617eb694f276a1848a6a2a41c49a85856d2e623c1854f13f4ec658fe0fe258a30a79666788b94f1665482d9611664494209fab238845d770e662c7f0b307f23d4f08317e16c891874ec53cbb12616620ccf544524998b5484c7)
(br 150
(br 168
(k 7 16 0x2e65951704f8af5cd632ee32c7188b96d2fc28c2cd1b17622e4d4af06324a5f9872ee24ca3a9e5642bc3b8c316a1c68b83b97e0a92b62ac4d87f55c9f0770a25da3e0ab16a2fd4f1965646798e176a189a8a7a8e62c56ca78c330e45d1f4ac4ac388b519622d3b)
(k 8 20 0x8f93f05a49ca5e1dc4d49995f27e25ea798e1841fc6b0c746c95b422241dd1f2840c74bc8f9424f832c4bcc7684a791f2765786386381226396a0612d4af61c26c9aaf208109731d6d4cd2f0638ab09f2fd2f292a7865828c9f30c204bf0bf1dd1f11f4ad610bb897264418a9050d61524272408610d226d6d02713b4bcce8695fc5b4aca4a14f0bf585331fca10a194247d9133c14f292d094203f8ba488508e226417e509021910e23f8991026c44d8d60e23a8895b5170c70a795b31cb185095e17e40a5e54c2bd3b12f1c42849999e17b53c99829e4ec9c9426389722e97abe46c292a79592da8f82840be8b9024b88ba3e1dc4f84095e102678998b317645c4f8ac99e584568b521c2bc7126d81))
(k 8 15 0x13f16325c24caf06331c31c4bd7b02da5e644a89494ec7f0a129e5242acaf2568b81f84f85b1262bc9b46c2da4949b15757c2bca7a6a1424d4a4a7e1422c6b488d89b2fc4d45f96d0eaa48b4a9e05f902b485595b284af45c142b489784f52f169494a4abe2be8b8fe11729e4bc9fabe9a83fa42639920cb27e9a95125614f1715b45e5594d4929292c216690a5e2c2142ac9631a12c23b84bcc753c4d52b29259caba8607f2cc06127cb30a18fe64877256508599561391952ca929570815247f1725f8cb0911d5170b319615e4852f0910ab54425c449424ec9098e54a9615e12615e3f855c7f07f26ca31632b22bc9709b125604ab9911255451b2fd1f)))
(k 1 0 0x0))))
(br 141
(br 133
(k 8 23 0x8f92f2da49c2bc08d4c49d11251c8f83b94722e5e97e2d42cd274944944b9da22e8e89c92f1514fc4951f43404fcb32d49745c4344bcb51562ec8b95e38c4744fc999212a2172a7a1a25225e90a6213d15e5e84853f25e4d499aca4e49485ea3a5b4a78a11394351712151c2625e94f2729297e1292625984ba2e93aaa1861da3244e95e2ec3b8ab16d0c356cbf97315e30a23a9fa9e4ec186b38914c45649ca8e2b65fd2f2fc15e92a4e38d4b05151f186af8aaa7e27e53c5990e52ccf1392b22ce9284fcbf474bb84d4a29172fd3104d4a12fc4348b92e2a2519451711424ed1d0bd23a989572cc7182cd0d2ec27286a5e49c2a2868c30bf4951f0928a12ae2ec3c90d1dc5184ba7e38c0864596624a0da4fd0d10d21cbf09aa4a4699e9b88f8a8a1a23e5e88315226e5591711f1572bd5b07704ca625e90d2fce7)
(br 118
(k 5 13 0xa783385986724d571572d456d872ee26293857854c5c9663392726c2d4969461574b45a93e1423b8cf)
(br 134
(k 8 18 0x12f08917e8f89f92326c59825e27e8f97e3249b26e31c73856c89a7e54417eb69511222951f2e20aa9b82cd412662825f93923e978e74d4bb09318e548618892ae4f42da58c47557504504958c321c55d5509b4cd352ee2e628e4bd1312f4ac9993d31c5cc4cd4f14147ccdaa207e22c55c544c71c4998a34dc0e2458870711343c826e28aa21bcac8a0b42133684ad9263088114126a24cc09892925649515704f89314ca38a0a5e6393300b28c892a44b464c0e29a851d210992ca639523ba6e1424d8484142a3a824d843a6ead8c597315126c1724d937564142ac8d62724dcacaee13625e2f6a0ae625a55ca8b2e6156d47c970c399155c26c54a8e0de53cc712e9184382428f94f10e2ed4712d55c3985726c338ab8ee2822562e49b25c9b97e678e3)
(k 7 22 0x25a26a53c708a931c4848ea7e18e4f82bd2949c9b844816cc309aaca4754125a4bc2a54f24e0b35b430c5ad4149c4b52f28e949421f459454c19c3e98113f1dca785192b29e5ccc750451d2712250a4a04a9425c4a293549c4d51d27e57ca39371e4cf1c68988712e23a5f804d99e9aa424c46489ba5a2ac136909761760ee67854d274b52544c4d52910e25c494bf47c73917))))
(br 144
(br 133
(br 100
(k 8 18 0x2964cc3b85aaae45c9d8a315624c7191f17625e12f2be5993314aa385a4b325c135284a29da4cc4ea7e2628b84ba3e25eaa87698617226cbb2bc0b49da58caf2ce0da97840942262b992e12f13115c4b8b58ed4fc868769665782569795eb989f942a3851c9f8ce9d84bc4b8b952cb38928b32ec51825ced2aa58c508c32769f8ee2c62c65293147c2aa52c2396963c555812e68b97e02ee2852516a5a5732ae5985f27e5789522659c7184da3e30d27)
(br 95
(br 175
(k 7 17 0x15b4fc6792f2c652c9d97723e19c3b8c093f0989774cc9b31613f26d6309f8b34c4b791d0dc2045298630230cb18a152cb991f25c2cc45c9f97a474508ad8ada8e9d8508bd276b184b92624a2945dc4d47ca30ab1872f25ac999972569f82b69893a62cb197345c45ca395b47c102a387714720ced0204ed0fa4e84309a2f45a87694a264a38c30f64b858d1f2f62cc9d94b26616697926578978cb12f2cc2651f1334fcbb)
(k 8 21 0x59825c9958c2ccbb18634659d334bc51832c32d6330c5e5770c361c3785e8cb4742ceb1a6626a3089989997a30e579cd4c42f4a396a9f82e427eb19730b6ad89f8e2988a119647458c9894725c1024d4bd4cc17f4c53f4f44bd2545c08d2a657b0e18f2fe5789e97929a4344ba7e25e508c78c31dab9897aca4741dd455dc4bd3b1312c64fcb095b030d3f1dc2b89d4f45d8972aa15b494b1a5e2e686a8e098ae64352f27625e2ed9715b2f29f8ce0b34949f9772aa56c605435bc27e2583724a4ccb2851a760834fcc359c4fc56cc324a4cccf05e8c314617ab285ca7eb181ed6312e2cc5c8ed2bc9ea2ea591f))
(k 6 15 0x1671c628e0b90b949c4c9264fc19644d2727e2aa44d471fc7695e59c1269392e19620c871551962bd172d48f8cf)))
(br 137
(k 8 22 0x2d42bc4dc3699624c1725a8c92ec52a3e17659849c9189397616150c525233269b891a6a94857ab64c449ca1a7e2a4c70c707718e2bcc304d4c727e58c9587f4dc4e8af13526ea09421428f89f9552965342caa0a6aa38a391f49c0578c7146a38a3a56a09272852509f8bb14949c9b92b5052333c15e8f8b345c14b4fca114b0ca5984fc59881504af09d94b27e30cb992b55c9887b09b1dd2d1470ca4b49589f1361dc51caf20c16626c8b89324e45820d3107724e3d85844d86151c8b9662962ccb9a7e579920a3284cf0a313f19e0a10ca5992d28c670a345c6492748ced0b184d8810a2194468711421bc419250f65783ba962de49ca59726788b0af31c8f8a9156738e3)
(br 78
(k 1 0 0x0)
(br 118
(k 1 0 0x0)
(br 147
(k 1 0 0x0)
(br 154
(k 1 0 0x0)
(br 70
(k 1 0 0x0)
(br 134
(br 103
(k 8 18 0x579ce2862fc4fd4117b39c958bda4612d47c2bce757c9b01728f87126c73ac656c9f88fa6e0e2918aba56a882664d95b286102a0ac648c958284738bf58c528b1a461ce389a532e1362949195b57d2f18c11613699a8618ea885fa461365455b1fc25c4b49b16607b2b537246548a18619412b68f899a6e13358d290ada8239c0c325d63116a19a532e092936b1abe2952f13311691b0226625a9793d23e2569b84d94707f4dd230a3176544085432fc26c3f9ce2564dc4cd2323e54c409392a53b09f9424bc4cd2313f2fd1d)
(k 7 16 0xfe6392e09b8952b6b198e26d2314a22c5789185fa6e27c57a522c64a42662665f98558c91a86978919ce27607f266b193f2941963f92e39d1f057863a6e9986713722c26e63ab64f51d0bf13f26c26ce70bf4bc25e19c9197e47c26622c7f23e2bc5caa223e73ac626e17e4d84d9ce2384f825d3f2fc638bd9ce3187389b8b327ea892f0e74ec7123a0bb8b30b31fc3885a94a97843936b1859a762669f92304bc9730ab193f47c48ce750cbb))
(k 1 0 0x0)))))))))
(br 153
(k 8 23 0xe726285812e5d84185d82fd6927a6592e16951d2331c9585b4c74dc32e2a6bb92e8f82252f2c25455b0b481c4bb58c9727653ca38c70fe5785f88904bac26040cb4d448ac226ca097e5da7e16d2b62bc7f45c11e0792a49b26e4ac4acbf2842ec5793d26e4ac584bf0bbb426049e937292509022862be47c2ecbf18eb684bab64ad4113f29e51ca8a7612e31c5797704095e2f4a115a4199e869311c62752d1da030ccf26e50c4fccb1c627e2449197e16a2ec5f8af26d0d4b48593124a9491d)
(br 137
(br 150
(k 8 28 0x2745090d2b6948a182ba93886a861449a9662444d4a08a496a91a520e29f931143494c70618fe28c32caf09393e5da3e04ca6a63817caf47c08931ca12cd1709d11273826a93893a822444ac671275dc8d2624fcaf82f659a6a5244a8811522f4c192b02922554b1bc2d8994a49d92b1634349289593a63844852c6b4a57f1295e45bd650c716f204be93523a9f84d52927607f2da35ab62de14f4d4a996660c9f8bd49d871430c32a493aee57ca105b02345b56d3528649c2053b4bc28494a3e25224421a6392f037a9e9494257c5d91f1dc28c135474c0ade5949381fcb312660431ca34a4a11764c53714124e52c4c92b18e244929ce67852d1712f22e5042bc28d5715722c9f94259845c7f13ebb8ab8ee142938a585f1363c8518509124c423caf1666184a54b48c1362ae2d95e5144899220c30c146338af27e5997724e5a828ca595f34e61c2345b0ae1e45bc6716620cc333ced)
(k 7 20 0x2e409931c338719352bc612925a89a8a48ed27251541324324585232442cc18e4d44899ea4831cbaa6a4589a88b08931c9f0d0a6ae0857b322aa9c8585352545d5170af3b44dc29a59a82ae942052aba3c9b131a5b4cc93912219e9a9455c418e648514492bcaea629483b49d0c931c4689f19e47c15e27c639a5166534b4a8215e7696f0ed324ae94223e5a85791742d250b0892a7217a8599e1d433c8908919e9489aa4647ce7))
(br 150
(br 118
(k 1 0 0x0)
(br 113
(k 1 0 0x0)
(br 147
(k 1 0 0x0)
(br 78
(k 1 0 0x0)
(br 142
(k 1 0 0x0)
(br 145
(k 7 14 0x5f8fe5d8638b69352ec54a7e57c2ec9e8a124c2ec9f06589b2ec13e4b8449025fa3e23e4f52f16d09758c2fcbb0bfac6ab89598e2d65053b0ab9662fc3025989b256458bb28ea799e14628e47cbb11e4aca78459961765f8a939c1025f8a58a897f12a505352be27a4d8711525a48945d0d)
(k 8 19 0xfe15b15b12e3f99b09b16d55c5b09faf624caba760b316c2845991663828249a862d431c684cf28448a520388b64b84b8409665f84b95b4d425c3b8bf1414d4c7092936679769795104d94f09b56ccf04b9662a263a2e1369d82ccc724c2446797639c0812ed2f19e2be9d9512fc252c08a94dc083276a184c976978388e726c9b9514f48904b9361acbb8e706b09513f1872f4d89572bead86b17e5eca333c658ab064aae12e12a39ccf17b091102b68b52a2449361ce29e6784f8cf504488b505a94155cbda7e9a8712ec2c60cb204bf25c0d6448c31962849f0a317c4fce71fc25c2841a86155c9f8a316a1fcaf47c1ce5845f8b094116f27e4dd5926a26ea7863284cf4ad0d)))))))
(k 7 22 0x7f26c192928e72624d49492e01345a5350be1c409b495735fc9f8fe2ecb332465873a56578738af21c1171962f4488fe1849589311215e458b395222e618bb494555292d412a26ce747c32c5ea6e06b39cb589a9362cc61857c5e94225c39c57a569289b8b34a42cc73aaa52ccf12b27e45c8fa3a85923)))))))))
(br 99
(br 132
(br 138
(br 150
(br 112
(k 1 0 0x0)
(br 88
(k 8 19 0x2fe256b9855a9e328ae8fe256ad96d095916a1b22204ce81764ba4e50c54a9225650c9388129a4bc9f9530ab17eae95f494152286b989717e2b45656d644b28c8b12868328451492fcae8a93145745a44947750c8b85252512e938df93b2b44fc5252744c25ea1a1a126524c56042b69d94f28e50c958812a68c8be90d33a31249c751bf5b4434beabe2b42faa9a3250c2b4939161062a4c51430a496a2cd270ee2ac1fcbf2562a68c80e98a92b4210625635c0d2a98a72ba9392e1474acab2261028b8a197e13351c930bf4ed31)
(br 152
(k 7 21 0x5fd5b4ac50d952cab49810815d44acbe9524e4b68a1a92a38d71652a69f95d07057d2beb694f0a70ea548cb0ab0a756c57d2b1964b82d88d2fc574549ad292684c545c1d4af943352494b288b2ba498ba9953122a44ad650449651024e52b20ca995d4ec19ea997d102524b593b44c45ca4856aa653c8c95f0a3af62da8c88c9532fa958d723527)
(k 8 21 0xb31252fd430bf57c2ba4fd432564e84c90628656812f7048304189ad6aa62fd1926a2da2245f83489d2760b692b0215e3685523450c8992b17654902044952ac9a506d3142feac8d711e0da5a54f2562fc448578971dc0caac8770934add11c4d0820cc51a45683b8a915e1ae49818cad11e50c690bf2266290e08d2864ad5d27449c958be95210e8693313f0814bd4308b2b2a4ac22be13a2b48b3521d4548568a928cbea9a4882696112201ec8d29c464b32042bc9996122e5f84092e1024893a08d204869433524ecad26a314464a90869222a4b51042563a88d089077584112658771ae20c8724434817c812641129a96111a465b10e231451))))
(br 140
(br 107
(k 4 8 0x12b04093a13a9587f1565784e88b24c4e4cb)
(br 101
(k 5 9 0x58a768694d4bc4cca6aa616d5642d53b1c25349193a099a5ea9a9e29a4c535)
(br 103
(k 7 15 0x958b9a361390814d57117328e989510569025459b4ec2642a45d59417c53aae1521521cc3e8b64984ecaf0ee23c534ad57c59c9a92b2c291859ca985795128e598d18c34ad3b0af18a49895aae1871464cc1595f14d55d6729c51c348931ac11e958f614e274959164185489591b55c09a44d2b12b49c4595e37897)
(br 151
(br 87
(k 7 19 0x5cc9582a49316c29d1b04785b23649abe1131672cd1b2e64349a9430b318a9582193323c11e95943049a76204b316c83043a3616c2352b14411e5889909311a1fc6291b2a46512516646c538de23611ab995716f2aecdab618a23c288650b62cc3789915a4585942042052b24c5993a3142764e93211e5897e1622ce0c68dae20da4992b14d4349a9612d4314ab)
(k 8 18 0x22c5585389a3b84c8b893b30a6349aaae3481dd5923c29a106bea763e827c458a71cc598468d225c55b1e17e434bb151276534869356741a44081cc469025f53b0ab2763e90d60455c4089d8811f444c20d3b2c4b0ae62fa1571a4588ee2d45489d89d9522d47326ab286b420d7d29a13a2586511a2d53b0d21bc2fd4721a4d4870235134ac2492509d07310d4ad6f34627d6708d29a0832c50d4ec2c4368aca76494a89311022b62ec86a9a1744ac9d24e438b29572629a85a818a2596229c4f8b559c9383b90d4ac468448a71849a8fa4988993b0af8a69069d9022d4c3))
(k 8 18 0xa69330a1abe2fc61c2fc89a360e244c4c8812ca2c52b0a731e1b8958f62265595e0b6a722ce9993128644c5595ec0831461c9d4ac898e7ade49cc798123c5da8e2460c5a464785a85bdaf2e62caaf91e95841aae2f6c08ab05fb028d89997649c59c594b8a4a55c3fa26a392612b02cc6d6548326a0bf8a75456526a8688695221a1c4b50b8a1a102ca91a1671515c59d11a4ea8e226a68a88469671872bc14eb39312f65c4bf0b897e2cc24a468bf97e2a4ad91e44d2b12b4342bc5c4bf06e60489861c5b23c4acb9ade17e11e5bd2b24c8351d7d4ec5345944acad91e2be12523cbf0ca65ca68e11511a409a3496a9d81dd3b2ec5589d8e12c289831a5451b1345988f2b608f2fc5453b4ac939732262acaf0b3ae24c44953b2cac0a8e55d4f)))))
(br 145
(br 112
(k 1 0 0x0)
(br 101
(k 7 15 0x24418ab78489134fc6ad8b07d53c7053b5cc27eb98b4a9e8b8558be13a2645a89f86117e2745a9221223b9952d2c4829a5487f07117c9125c244524b549c2ac26a525272d4ca8610ee12ec88629063484b8a90b1122558b497e2a8d7)
(k 8 19 0x18a4d49589faa250c5992711a3220a65a88d0cf0a885e468938a6a792b0b118a3282448d2b415a15a8691a19429c91362106c88a68b52c53b1a4097524c892b1322c28988f0de096558d205a8d231495a922897d2d235c5f8620692341a4b5051086aa2388a915a205490348892d47d17e35c4d08e828b222353f2be12232246a8e08d91ad1a4e28e11a93ad227e27e50c1e97e16c544588ca07aa784894d234235810b31522c4cf24e9d8c885499107ab28b28ca25e33c93ad22fa2fc4ad6910624e07a9fb121069d8538bf29a288c227e53c958a1a2649c4755c2c4d71dc51c24451c47a1a32848989234244cf08d1472c47d08d18a2c46908d2929384e8b107b49cb512b35c93)))
(k 8 20 0x49cd7112314568991941dc578de20c24c57abe1262bc8d15725c126af90d26a265651562a2a485788da924d4b51732922565245cc1f54724c2d846c929331342628d86e2b61ed170372ac274db1514ac11a3d87f0b524c6d8a323c56c63091102122589430ad8fe3147b14966c1ec62a561323142349d2ac274a31b69f95e3844acd757cbf01349f8a31222ec16c28caf4ac6049305b1512d22d44093124c4c51b0931ac2a89f92224a5da5e262998e12fd5f19e49d3b12b27e2fccb))))
(br 103
(br 135
(br 137
(k 8 18 0x5ac4943992d0aa8b6a0830a9a2369c86b56cb78a99370ad8e6469970ca16721c3b8f22da488ad84e95a29caf16517a0ee57a8e16646c9d88706f1cc5947712215e538d1624a909689356cb78adaa64dca392f13b48c2a62d8bd15e9282e89328a8d98a24224253492ab6554a0856d45165534b691b2aa50492a8e4e4485372b24bcbd81584098526e2d91b0a68bdafa2a41ac732041ac6f073174a396d16d46d5b08713e1dcb29472765daa617a24a0892cc39a8e2ec978c09060de2598714eadace8c85184dd2d2ed27)
(br 89
(k 8 19 0x11916218a10d1c4629262c417f1bc135374b421a9b92124cb39522364690e12d3143898b21a03b51c9d9531972ce418a394e46d192fe2fe29c268589061c44b4c55cc29d2708308324c4689c902232ac8968de9b8d20de2760e756c9da8e21c8da322b2c58a8afe1c4574b898a48c9396717c1412a64bc9d9595445542b446b028c83898aad806f465470a71ec2351b27e65c2350d30a14e4bd6111b1264bc6524aad93b2a4458979471474b4a889d92d4644bd0d13f23692ae649caf)
(k 8 19 0x13b464830c0897464a989a0dc2883995209a123434a995d2624958123423624c3d8736046f0af0f63189d8236549392bd190ad57411a568725472768ca1a25d5504b9191a4d104497a5cc488872c617a468a90773149384685bca895a2c4184c520c549274ec1dc6292609758c18a3484856f1528ca7649c22c5f09724456d2d15b1bca716b0a756c06120c448c51a45d92715210e3ba76152498d69b850456c9c88ca42a39631471a29289092554cb998b26e5393f13349c29c418a995e4588c8a397b2e6aa8d10ee14e458c598a2585b2d62ed67)))
(br 115
(k 7 15 0x569472a22d69ba4e59c8f0a792527449c8d1192b45cd492fe59c49d3b2cc24d650b7a6e62c8302d906ad827449b0e4bcb7828cad15b2f48c8d62de1cc9a8a34ec1669c87324eb688c8b78b649d7b44c4ec23c8b17656d33)
(br 140
(br 147
(k 6 13 0x53c29eb7aa648411abd93b14e2ed6713b24a5c459d1d25a54d3711d24a9584694d23a2f58308d892a5646892853aaa5b5732465354714d25a25a95a2628225a4787114e51c970c591e4ed33)
(br 151
(k 8 17 0x25615e4986315b2562b4368d60d24ec6049d95e21cb30d113729c8b0af29e3985389d09318410d564610616042645e9269d8564b7ace2de9b89e326604ad8e62824ec9a89c89626e3594712d61d1313509f15a6889c91e26a89a564182c4568b305b2bd6f07315e548ca2822ae9aa360930832bc2a2578bea762d89587a1663588b5bc968344409669c8c30ad2f423c55c47a561269d8630870714ecb313546c4ec6b2a42b4731e456c6181ba5655c258ab8e621c9692e0a88ee2be4cc8991e02d24cb31e4bb)
(br 75
(k 6 14 0x2cebb8bb18626a4ad5b2460a930c3b8b797714e61c5d85383d8c31464788b2462ed330690ab98653a365e83e84b24d37095a6e43873)
(br 155
(k 7 16 0x11a548bb08316f11621c44cbb2362cc5b4ec1f8278479764c44088d2f421c51d1b1dc1764cc4191b1e4628154790791b4b31464c43e8bd14e2349313309d18a1762343795a29c5885d97ab7846b020ad132234b6ade4742c50d0ee4182f48d13a2c5391a42764d4ad8bd46c5d92d15761c2f43ca6620cc3)
(k 8 19 0x2de13925621c6f11e5bdaf11b44c9d854c5498144c3d96f09aa7646cc592d21a5ccb32f6c3847a6626660446d390ee15247abe0930de17cb30ee2f44eca31529182d9212de48c730b39735bc1a5230af4ac0b624cbd8aa82da2657ade2764ad3304acaf5bc91895a262cd931842669d98b12544c96b021134e55b1c317f2de48c4ecaf61cb392d2ae5ec998e6418bb0af08302b53b4d4a09532c2276aa851892c3a2659c96841a5622656c2a441af64b49c8bb276b98c88a957c4e444d210b34ac39a464cc7915b236272139234a2a364c4969571bc6248da762b614e4685315e05354c9a8de9981bc8d0bb08d1ad131131dc47854d1b29ca3889866b9856c9c9352344e51b1522ec3587757c2ca4e46f03895e57ca94ac44c276468d22ce176869132ae29c7348d4f)))))
(br 145
(k 7 15 0xad1f41f4a708b2ce9383b9224ac0612b48f1522444581dc6891644c4ed5b11b18c56c3492612722c8d913244a7022c6908f49c959461dc318be4682397617a1462a46881d95a1dd3b1622ec2585311629c7309d89d90d5bc9f9354dc9591305e8d218a58a7222617a9c826ab7a7644d3707115a958fa0bd0ee9b92f226278970b108f22c51d3b1cc8313924e15a13ca290d54421a468c224e11ab798a2ecb3)
(k 8 20 0x5240ba9d89291303d4acc3ade46844c9591ac181fc1fca6ade1a48d2da57cabaf200e6bea264953f0471ac4b94d2344d53b13f57cabab624a1dc2fa1a52b30e2d63f91a166ad8bb12b4ed4717b1254ec1ac2da262ed2f09295225d3301a4b995f4eca392723449c6f29c06b26a898a70f622c4d53b2ae57c8d28e4cc2de4cc8d26a959061574bca69890f649c4acad8a94d4458af92715b2a53b10d51c29d3308b18624449c690e214746c8e9a20bd2ec5188b1622a4544550bd16c488771864785eaae048a564492612723c6187710e3452d0871864181125246898655cad9730d61f45185492610d2346946c0d23da66292938499164b4a725d37)))))
(br 153
(br 75
(br 115
(k 4 12 0x4d44e9962544791b2a45d84e9562b4518b1)
(br 101
(k 8 15 0x9d0892f45d8514bd17610f274950e635d1907d13a5449a9270da2f4990932442ecbf0449264d48c89d086a4234851049a4e688938a49430754dc9293f1fc878bb92d11c225192ec29a5d89093a1b44650d1354b4712d47088c80e2b38e68784889e1263f97f2be1bc4793f1ae5489789bac624221a97ac21674bc4bd572be5dcbf0be0a92245f8e143c4d41c48912223cb08388be8b857c9b8aaa1e44870ad224a2f4b51611052710f0a9a5e2b663d17286398a29534dc45c5f15524a48d271c28c82d54d21a0694349114d13424434a3a4b44e9a235ca7)
(br 94
(k 8 22 0x3e8dd8a356c4d44680f6b18b19468c88d1562255b07f12f2c643c3fab60d2224b0b163e8c5a4e5380632a63491e8c8a90fe2981fc4348f0fa9b92f1123584b4464b123d2b08c83f9565388791e12b23c3f8a63980423991911a1763e85d8878e622c4d11924a9394ea1825862c4b0e6538930734ac4e90607b14e2247323262c5188d0978db1cc6b0fa5ac9591b0b114e2746d86e5f82d41acbf11e26e959272c44689d1762323e806e465371625582a9192ec2ed9b0e636c2325d9350e655c8bab62fca717c0bb04d1ed190892ac9694e20c3292b30c708d7)
(k 8 18 0x2eca709795b29c7317e0812fc4490e23250d2b1ae03a8fa5a9551221b45683f92f0979a25a8bf29c28c56a1a21a0fe5694d24e384b112f0de23c5f91a14e21aad8d72864d49585fb7e26e50c958d717e146af84910f754df9621d47087085588d1aedf8fe968d20b112b2b634a322341a41a52b50c6b8d11523849d06045485e3452f12207c0dc2587e57c1b69789e4dc50c5554916510ead84955b4b458d5f023286ab83582746b21c5d87b4dc36c732fc62d270ab2362ce5f9270d64dd0f0464bf21e5889ba3612c3f8a90f629c46c5f87f0f6c59061af2fca893515249cafa5635c93))))
(br 145
(k 8 19 0x7088311623c568bf14921a29d4f053ca71492fc87a7617ebd8ab05d92551c8d94926a28e2ca4ed4f59c87b760bf53c29d2f62c2448312f27620429e97a362cec493156c2fcb787d24e23d3724c59c595a324e6d41195556726253c9f9351a3434435b54ec232b38a7a1ab689793b56c20d3713f2b2534a7847a4e2369a89a97629a4d4ad13751451d0d5241cc45d5b4b469027a6e2ec4d5271270b52ed4f13956c504610a60612ac5684094e2641ec4f1625f893858853a9e5a8938ca2ac4687909309a912538a311a5f8e60555bc518468790a32c4610bf1cc830bb0c54dc5889d16a2ac4dc5309096a16a2883096f24e4d48d1494b4a713913959ca78468e611a274dc9452623097e348e12f412d244a89352326acc08969523562446162443d3107f1524084d4b549c4645248c9762aa2ac2887f14d1e4611954e49a8aa93549c691c2658d7)
(br 68
(br 180
(k 7 17 0xa385f96711653c43487acab79a50a094d21aab8b56044d4911761352ec498959350bb2c28c8c511a3985885f9762f89118638424c9f9172a630c70b029689a93124a5c49f9674ec1b41764e8b11ac4b5310bf13a408e132c16a65a4e0a7046a82308990da262204ad16a0c6588e64dc43c2d4ab2ec0de39a4e2747097a08313c3988f1262ece7)
(br 159
(k 6 15 0x4e88d1462d45892d1c2c0846ade25a092a8e398ad2f46598a146234738cb1c230ca904e97e4bc4bc692620fc43c8f12532c4b51d18624a9d90d23639cbb)
(k 8 21 0x39d5328a24c9688c9251ce35aaaa8e1269d846496a8e54c8b92711739d9509b97a39c5f89692636d4110f22e23414445c87902244a88e163c45d71081196d996b0b515639ca78e12ec5885f9a208d45c96a8e0b5162584a097a868518928c224a4692d24e49893ab224a2fc344e722e4b5351412be6da9a08f19646cb392b16b1e5371262d453c9b92b2fc21a9b92b196a0843aaa5949d8c78b2a5e23a6592b21a4ec24a9792611a9aa320ab1c2a98a310224c9d89795224a3992b26a9684756718f2d68692b1b64d5570ab1525545f81bcbd17e554731551a42a52d45c1345e896898b1e3783d8bb0bb2f4b89672042f44b46917425e379550d6b28c79594ec1bcb3830ad61c2ac996167184969ab1311a44888727621a519268785482a55322e6586139d5b)))
(br 61
(k 8 23 0x9692527620428a495672922a69685fa4225aa1890a6e28a958c78d143d47054a5a8b8a39b611d2729b8968b38968e154c4ea1e4acce870aca16743ca7996525590810709969ba8211910f2fd1d1252869685f9962b2b28a985695e2fc65abe1bb4754f292c78aca7625a2fc5048694f43c9d9261960e60a95549892d2de52439b1e538b118a8b8b7a6a36d5b0c790f555270cb11e274e705388f1530ca878468faa782d4651494dc8b9961524182ac6511eb089a834a8e24cd10bd0d225a878a3a7610d2628795e5685d9ce06597618439a4a16a545210bb4747390f0b108329d1708d4e4bf5340bf544b10604bf264488ac95639c518c24d47088d0c097e1252fc730735049b892a5a6282ad811c24e8578e704093a4d4cb18a5482b46297e10e5894112a2a49b83f0b11344e82b4bf23c26a348ac9965a82a4b52f4558e72ed3f)
(br 54
(k 8 15 0x10f24c26a3994e1ce488c095a14e5a8399432c44e82783f8b11cc2be3f90f32c9d8db26a3856f0538fe14e9a83f9623843d1174e429c344cb15a196878e71ae938256235551cc2be4dcbf21e928b6a7224a43d450732725454d08d21e938e71174b5311472d64ac4e49d09d32c20c879260a732c958de194738204488af32c5453b0fe16a5889d0a7234738d75344646252d24a629520b5122589930cb2a4478a31c24d44689282b555604968a395211ab798a17e106738a90a932c708b52753f)
(k 8 19 0xbf04b1462ec2646b89518a5e858871122ce96d0cb21e50c6ba9a2fc3e88d5ac534a70991521f49d94d11a314958558bb27696a8e0af0752f4a49472764b4a72046d838828c5e8c309d2ac6115a2d428e5447f2864b4b1604256468b1286b79351c20e606f6246d896a8e9291723662843c8f0ad484558928a32fc4b5491860bf4953b12d4341025fa3a46c2fce72ec45c65846caf15a7148104e86f2049381bd8f25a46c8d1565389c8bb07320c3296222e6282585f8e721e4dc958d71bcd385d9961ce9385d9271cc2745ea72b582325d86b24aa19932762fe1764fd811815ec2c4732ce5f89292d292a785da6e29e938559194e46b92b51c6da622f893))))))
(br 98
(br 173
(br 93
(k 7 17 0x919351e42d89789790e17c8995f29e61c6f08925a4ec91a8e8c84dd231ec9893f01cc5047097a55434a7e8987b246262979370bd29c4995607d24c4bd1d2362624bd4925a11d26a4c8ad1341a53f0b65f821c8928e24451c4793729e2fd3f141039a62544538de384bd0bd12c4c4b311d1191c24c48ea5a3488ca7623a2e8be9311664eccb08f1124ec25a9f84d30a5c4b397e26265ad623a9182256724d0f)
(br 84
(k 7 13 0x51c8784183c92652424c9aa5a4384b487106564550ca07608f43c658e61ec6f0a38930d60fc24c872243d8b32ac43c10f21d3120c558879192cc4b08b9061262cc568498f24fc378cb43c4e48b8f612a5595e0da2249110f095a5e3984ac7328d23)
(br 48
(k 7 15 0x12b16c4641a495a4643d6f19969443c9fb0226a9c887aba0b62b4ae97e2625145592f2564944945751b22e4bcbf04fa1e4a887a3a08d24a45cbf1222553507b1668c95e04d53727e51cce8b69d82c53b1a44c85991915e4a89a0735149189ca4a22e26a17d3724a1454c50f5744fd1d09fa4a0fe91835a5e44c1ec91a2e24687ade24a5449c879159505812f44dc9295326224a9792b10f45c45d2311d464cc84ad5d554cb)
(k 8 18 0xaf15a2c44ac8b93125e4dc1a42d9354b445c632fc17437a1e05f1a46b03da5a11e5f89d12a2624c8b107921c709660c9ad651c692fa4949a83484ea622c4af2ac6d8588af0228f224a4a83f9325599612d1a4588e12f40469851e4ae8ae8da208bd5044c4690a3344708369192c409d17a3c91a4c4588469a21e81ecaf2446342cd0f10f2f644c5046f26a4ac5192f4b446cac98f0d68e8a3a9212d4d53b19332c4c4464b12f55304b4411a41a4952820bf1b4b11c20b11463691d1a213a3e8492241a424ca314e2bc910ad390ab15a4d4495132562aa07f44d2d147092a8e44a1e2269aa7e2828c88990f10c4d51d05591249422449a1e1628ca5e0ab15e8994117d1128789693f2264ed470e14645f03692d048aba878894fc36c550d60912fc8988914ea38a215e50463c5754128e524a9a5a4ac4b4a2a322329a89f91349497a6223a2ac5545951951ca18f615a51c51d4948c73))))
(br 163
(br 89
(k 7 15 0x2595e0f221c688b14b40f22f646a5a378468b617b21c469060de12a2a45693125a578439260ee2fa3210f1dc43c931540612b41c49d2bc2d92d1261629c8969765f82a4932ba2b4ab24613943c9b85fa6a1452b49a89d46449ca294948c4c4ae9491a249c9aa5a348e1)
(k 8 18 0x1dc3852d12d6042c52709b8ee5d8969260e117cbd00f6959132ad4122e49c9289293b43c4952d10f23c1a21cc95a4a15f4acaaaba2aab78bb0bb4d4a093912b4b44ad2f16743c525172fd3f089a324ecaa8898bd2822752b22e49c17a4645f9764e45795527627656a1e11a9282a4a2a322ec51449a1e232c093924e1132ad255f41564e51717611a9392b4b53109f8a8ade3494110f49c2fd391c22a43e8b792d0710e163c2d9655241a4969612729f8db2ce58c730278a915628d2b02d82f0e2959191cc9c8bb5142de468a312d4e44b56d13a13a5d8368bea922544e96d1f41cc2c46d0f22745d97a28a1629696d13a548e149523))
(br 178
(k 8 17 0x1132242249297e1252251909aa3259821c44ad296803d2345da6a3e89d0aa17a928a902a97a398468d207e968b348c4d446d3b2860b3aba9aa6254c46c59a5e1452fd2b0a492529e8d89aa62282979532ac28a53d4125620c5988d2aa54c9d92544c13523468a261531c236a625591411c29aa262a6989564ac5f96b4b453c9d84e48d0fc2a8598ee18315ca30732a4156519760bd1cd690bf46d234fc2e69f84e429c2794129e2ba1e8de2a52d1b69889f8988bf2725bd3557c544a09312926544b53948c32c0d29ca5a2925faaa2624b51945c226262a18a1aa653c0cb2252f24a4c4226be94f60d3f15357cb589894f25ea085ad2d45c6f27625e574928ba22653cb384892a122b9850d3f34450d8f30a0aa4eca0af646c9891748c11a2cd6724d0f)
(br 150
(k 1 0 0x0)
(br 146
(k 6 16 0x4fcab4dc1354fcbbb22564bf1490732f5230b3a468784e89191a148aea620aea6a4bc91b223125e897ae2288c6891b3a5b5690af5545c4a9a32a893b)
(k 8 23 0xaf504930de45c55ca48658de4ed311274fc2364ac8bafa464b58ba053a625242ea2e4e49bb1e36d512a65642362a22a5312ac0af16345d5d0614bc399395442628d8bb166c183c93f5e49597e44cb49272329a89c89c85daea1b446aa22b2385550bb0f409f2ec9d8cb1a226aab96d54461057c690b315a9a8cb07f2f41385325ea89192da43d271190ad5245e93912f4c4730958e654a4602e69fa7624c658bd12329255891a5e11248d0f2ec156919520a943cb309795326a288bf2aa9884fd234ac4dd195449c95d51448c2a29f9595cc358ad0bd03482eca7ae620cbd12626e9595519649d23544b698d2329a89a93f5745456902f47d13f0614d47928255cb0955286382a790f30a15abb81cd2315ab496d056a4697832d2326a59aa20ad4ad192ba44d455bc13a5f92b22e5051d))))))
(br 93
(br 173
(br 115
(k 4 8 0xb315d15257c86a5a4948d937)
(br 135
(k 8 18 0x1261265f85f8be29c1e4484bf4ec1265f843a5a2d84483c97e17e4e81a96a65834889a5a2864989d8aa99617e6552d14f434990cb276c488697329ebd851d5d24a1f4268aea761668689db120d2bdb162a232c6552d5b47113b1431c55f07b1532245984c4389230f629d2d0ca32c550658f621c3584996657c79024da11324383d9965a82244747b32c9112d2aca903c8479130908de53857132548e61f4bd1612424ec4b48e96563c61559040a5a689712ce16921cb394f2262749309691e2fc2b2968688de25c498d22681a52111310ea996721a2d816c31a5a1a260490854ca3a5a634b6aca59c6917c4349d8bf05a97e23d65040912898e623a1124989714e3e82689d0f22c444c3e89d0f24dcb488f224204908d20a313a3797b2e29880722044494e18d9f25cbd097937484869968c8e1)
(k 8 21 0xbf05992629d1b286286a493b0349325ec53cbd2924d48f11b5fc9f8a7a5a2322a65a893024c6f21c4645a8d25981b6298694fc499561354b4709192762f89fa622ce4852344c2365388f28653c9693b57c0fe5e89309a9b735e434b38b30b653d2317ab195f32607d0c2654b48e148c8e91907d5cd6f05dcb194f2f44d53b2aa9199309aa46c38d24fc1fc29d4f0d617cc793f16629e5fa364b537048c9716a57c8c8b197e21c9fa6e6585f81252fca892616c430d22f42d22d56329e65a464fc232658a71561652d5530794ec2fc9311321a24caf9190b516c918a99562fc9aa5a093464658539563091227623a4344ea3221a5a94129207524a5a93b26e2fd2d246598494cb292244968b79491194b424d9f21c1848d97f5dc13e5f84dd350e20a74d48ea460d28c9960c20c23497a26a28692a5ab181a44491925a5398617e57d3f25d2f)))
(br 168
(br 145
(k 8 17 0x654ad2fa2868680791f48f0fe0715dcbf5cc398b990d53c4944356550c26e86b0210d1f4b6a92498a282d87707f2fc26a569491a57329a292a1a761551223494d13a5945490d29c232478ad28611e0695cc971560c22a44e9122d470a6e04b0c649c2d5190aa3e89d08916a3984b932262548e129cbd13b1492b49a92529a434b314d11917a5a8b984892e4943c9310aa14949cb51f41c4464692ca554938bd0913445493a2c627e2593b2ce43c2fa1a384cb)
(k 8 20 0x28626e2a68c93132c14d2c5192f4a08b38a25242c62c665943292594974841a4b34bc4654f27e29a9d9551ce04d4972f492a6e2cc5cca09532d626ea196129e6595504e97a2b265a3215325d4927626e14d4dcb495f4d450d410cb1668c84fd3b554b50cb0af8ee9f89705f292599ce29a2b4aa9432d651ca992f0aa4644ea629390d0932924343e856849a622929f9692fc5384d4ad1251f4b291914927e8685f89114e9d89d93a3b82d23b84b94e0774d5310ad4fd372f451c4fc5f9474dc4b9ce8d88681c54726e54c2cd3b484276b4a321c29c8599532ee93849c971665a5251670b9a8a9095d4c4514bb93f2625752f0a72760bd29d752be2ce478bf1660de23212e2bab26580aea19965cc5992524c4c5375350f))
(br 147
(k 7 17 0x16a43c8c89321c2a6878d2385730be5995d0599312da1744e8bd5cd2529a1692d48c90f14d48c534e7262a785343d94e4c454c8927605f29d7714948c48c2923790f4b49095d1490fe2a44c95a0d25749d2cd4313f16648caa94944d47)
(br 183
(k 7 15 0xb484942fd2d50c5351925c13521d2d2822d28c9669785f0f64fc9d8979191552325993f44c264a6864c9906962ca18570e2535192be29a54821cbd966bb8e143d4702644b0c22be2fc930a711923c53cbf1452cd3b0bd12654a8e32a9689d9432beb48e11964d523)
(br 141
(k 5 11 0x15d27e5dc1a4b30349668c81265fa3291a8e18b1232fc9f89751c2d2a38a674c4dc6b2e6af8e1)
(br 188
(k 6 15 0x14e2fcaa85352f10d2f65984b57b2c623286a463169093b0a696631e91a263423853f13b2424fc9babe02ba4610e5982b29a5496b0e24ec4ed5f19362cba8e143d47)
(k 8 21 0x7114e558bf05cd2117a8c821cb310d2242cd7b4b40faa490d1a313b29d6716610d242539670be4ecaf82097ea1a462322f4a49254d45cc4c44ca861325e94916721a50d234dc4c42d5230b52cc5395217e9f85e93b0f216a5994d086ac6485231352769fa2625a5741d5690ee54c113276448349662429893253519034838a6215496a32c58a68b36846849f84ca4605b4876844109644c9d96614e4883b8b30d65ac9d8a70ac15448b160a22b9521672465754f276af97543c70a8e06a5432329796b07f58cb385f135232c982894f5ec4bd9f052496973286c38752ce64d2f31629ebdb1e5fc29d5f1134fc48c8c97e059952968bba6e44c44d0d08ca5a44c538a907d2f4991ab2262b8a298131a57438b165d44655f43d471c259583)))))))
(br 88
(br 163
(br 112
(k 1 0 0x0)
(br 84
(k 7 14 0xee2761dc4988789715644849c932d48708723c24c9583f27e23c7392210627e9586b24646c518ab0f6688b793b0d14ac8794f09683b92e2f52b21e39c8f0738b52a649c892622f424c6d44c730938259312fe57c3f9069d87b07325c8d94e0e70da2887b156578d709588688f12b25c9304b1dc3d849956438650b639cb3)
(br 63
(k 7 14 0x10d2f627250d4948c184b496f4bc17a4b457abe29a9ca2e03d6051b092a864ec8d97729a4fd5d1491564ec8b8a492546c989b71255742463b9174e452492a5ea8848caaa1a2de56cc597b45c8da3223246ca191312d5ac9d8e749c2464793f25e44cdb)
(br 56
(k 8 16 0x731125345584347323c1b49303692619c578ab0931545a8a70ac1b42eaba16a4e8498959a22641b49d21a27e434a6aba3082e90d12b1b4970610af2ac7390f12b57421c3492e14e24c43c971ce2d47303d89d5b42d54d2ba2ba86848d0d16a1b44e92e12e54cae9694b44914d08721e4b8b50a992e398a095d18454c43c9715d5a52d1232d2534a492d12f54d6f0ac434a8aaea183682fa5658c8d836836a1a0c225c9da9a1559309715e5a81b8d72741ec1cd2315654c4481a44f2cc25a9592eb7a3229a047a5a9597314e50c8d92e24c25cb317b48c878479ce36d27)
(k 7 14 0x34892895a626b84bae222673892a1e4bc13c9c85d0f61021ec97065d3909e418a992e2fc6d06b9262763489d8ee0d21e9a217e25d0d03484c8e61f4bd09e4e493824e498fa6896a17a12e5344b4a690212b1ec968dab78d6aa62de4ad710ad92b1cc256a294d06d494972a6c984b9a225a4ad2703ea9a2b634a2e2a854c534b68e60da868e70e459841841a9a2cc3442a9551a4558af1ceb7832a4e2ae1549718519)))))
(br 64
(k 1 1 0x143)
(br 173
(k 7 18 0x9d9531ce4fc9c8a693749559073ace2b2a991b27e5049c9492ba9793105a873a325f4a09395349d9690738b549459d192d25252f14625e8d92629a46ca0ad604389da6e86a825149285f53b464a988ca5e9591707f03e90d0dab78bd184244a48bd2a41844bd57276398a29251aeb48504505372be45dab6044ec879462929ca46a88e1)
(br 73
(k 7 14 0x1564dc9721e4ec4bc34a92a861434dc73a4e0f6116b3a3212e4950d5345a51b25621e2369793b12752495a622321544648686525e24e43d4d065134871552746b96616f434434910a6a1a349851435ec46d2f07d5244bd2b10f2563982f56749c524d748d51)
(br 37
(k 7 18 0x13111b4ec9b92f09ba365bc9d95324e49497a7e0975644fc4ba4eb48368bb96925c4ad532762e8a081cc975641fd3b2623d89b836a5e4c493a9a25629a9793107114e928478972324bc87a4e5985e85dd6f24e218911522321634dcbf0a4a6e1f48695763c5a54f24e3169787317735c7f0cb2924ac270a49962ac5dd1b27621ebd8a49a226e63ca78cb434a7056a924948c90d2562ba46a88e1)
(br 181
(k 6 12 0x1172fc2724ec8ba7e0ba938b79454ac4ac939255a449cb31695349885a56f10f22ec18d71c20d293853c770d72f49d8cb24e45c7f48d51)
(br 190
(k 6 14 0xa089f8a9a8a2769c94946c46d2f11b5a427e2e89749c5a519119534599310cb13f02b8eea4b062325e93b030a8a2456f29a0e22a50d14514935c1dd0d14f1cc4bd7b1fc2fc4347710d2f4a748d51)
(k 8 20 0x14f15e5f80e44fd3925e49c4fd450b349551097887a4a49c9b8e12f4869551ce52423249cbd1cea092d23a4b816a39ca494f2761ca4a4e48692707a2ce8c91323a55496a9aac8119434a6834a7e5253b0308d2b28b48e10611fc5192729226e8b84ba562f65258307d1745a4318a914e28d450548c28697a1192929389386a604b784e87d0da0fa20cbd1843856916f152c18938fe0528693932d5104190f0ca2725f83f82e8e11ae4182e94e4ac458708d70555f0bf05f24e538f605f29e9f8d721e5584793f2569788d99f1574bc6593b18153c6b89fa1e49c575447725a9185f829d0f1534645752723621a0d591b1dc9d8cb4fc2cab49271c2a48868032764bd7b0cb09c5ed171fc45c32d490511565e97b27612e8694e9185350d2ba3584649727e09d5948693b48c5d5458f))))))))
(br 73
(k 7 22 0x504102254184184bd0ab2248d03491a5a82763691a68825a4ec6d3449109d8da4c84345e9324d43a88c912276b484ba4e0a44692d1ae0d223cb51132445507724e1cc558bf11223468836892097246689312262bc878892447109da3209c8da1750f11b4ec938f64b4399231121545a86b08d2464883d92e35ca929c3fa8e12f2fc9d)
(br 58
(k 8 19 0x558712da28c4784e41564b95b272348610988d20d23f96f15b2f69695709c96f48d3b57c1312344babe11a3083faf61ecbd0e617a1863b952a3843c1ec918c32343789692e2de58c58cbd1221ccab1b6a3897916a18cb29c0a75543b89d21e494a6a8e4b4b78aaa7628e5358319639d27015aa482a877264434bd1b610d2353b29d4702924b8d21cc1a5270e2538990b65a83b9521212765bcc093951c5e87908a3445493aa8817a0d22d49685124e20d3b09117a558db29c73a8e448e1)
(br 53
(k 7 15 0xbf12217a16630c8d8ad83ba624688d8f62ac4e436c9da6213aae8a6a4e0b50f47b13b2623087303315f25a45cab0ab43c5243f8f64b8d2106234549270d24ec274ab1271ec4951b14d25a0be2699711e2a4971c25e94ea3889)
(br 163
(br 147
(k 6 17 0x1194c57324630c8d027437a9e262a18f622439a1e1125aaf6232494a689188950d3b12e46c6d94e2366b92b)
(br 68
(k 7 20 0x30243caa92e184ab3264e43856f1520d23d83d8b50da13c308971522682721d8c32340ecbf16a0d22d47b25a4d53b09713b6051b11304e47f44cc09561861b5190764ec186468f6236548e12f4554db29c2ac272538d25bc5e834a5a3845493a17a2d8e7)
(br 43
(k 7 22 0xe209629a0aa95e274ae87d17a4e50f56c688f610f1349716607b29e57d3b04187b4ec968769191325e09a9132f4604af56c53c8c96625e91859a762463ba360e611a4b40ee278e234896a3212e5e9561566d94e3842fc7f)
(br 38
(k 7 20 0xbd0aa29a484929552ae13a2d45e82747b0af1845a8d1235390919175ed6f09e0f639820c6917a0d120c59a7207b4e4bf070a724b581186166278b508f1cd3b0af15b12ca9081059b020d2918c2092a32555810f42cc4f14f2a461a365380e60c097e5390f1aeb198727e3d84b4a72755b1524bc0bd56c2f87115b58cb4977302538871ae2cc4e9571ce8d85b2565ac97)
(br 63
(k 8 19 0x1a45590d2f691ade2cc4e4af0332765488d8ee1524ec2347725aaa83d9a253846c548d11b65382a5214ec9f93a0349661eca727eae81b44ec7b091aaaa889d8db15611e3da9a08d2a4b329c438950bd1240832a4a70a92cc29d6f0a74e413c9c8e1124344aeaa24eb0205454934455d551a94b44788d97a5384e8b61b61992e1552762768d85ea7229e898af95e5381b6919212c613a5445ea2e44c5551b11b0e65794ec093f08b8bd1b65393b16627423caaa5a4fc5785b5bc5f02a2a4b0223644c6d8ab0f65e8af057a36aa92d16323c46cd129c25c91ade4fd25)
(k 8 21 0x4e8ab0b513a0e68c95126a23454843c1528788311e468348992fc4b023c831a47b08d2d423d131869d89693b16a1880fa2043d8711a44b8a948c8b92f0fc24225854a6224a2ca2babdaaa152968732720e2234288b50989395ec869211843991e2429d8f613153c57490ab650d1725e44caf08786e06e8c8258468f62048f03d88d43c979372461bc5a8971ae30ca9046a462a5970b544cbd0990e22261544a87310626448949131077484688910c217e4191a0972d44c8910afaaa4e8b7a2612ea88e23495613b2ccbb969020c1bd0f2cc8d17e4d45749d9351c4af0a4a729184e497b0215e43d6526e4eca49772460c45a83f2a45444d4771524644e92e24a1216043d9350dc8997a8d8559b6538e1))))))
(k 6 12 0x32c3b89a87f2f43994f13e1e41dc14f32d2328646c5243994f282898fe14e32d172ac27451aaa12a5781e93506d17a538579022445589f1512742bc4e8911c4bf)))))))))))
(br 135
(br 112
(k 1 0 0x0)
(br 87
(br 103
(br 137
(k 7 17 0x4c94114624c598a38be0ee28226456d210a3a4250a3223256824c4c877077494b32a41c43088ca4a4fcc512949c2722049892725227296a82bd8454c51f41841475e5192653b08110e14c3984986f24a628548c523493aba152282494c524eb58b60569412a43297912661454c48541464465252cc29851d1928c234c546c28ca7)
(br 89
(k 8 17 0x5044c51952c6f0988a95042653d2f22a22824eca691d6445056525a8c85d06f4e44ec4c91b2ba28248442a3a86ab62ca4e4bd91614114b274504ad28a17f57ca2aba2ce1c4a91ec50449d5d11a24c6289522d43020c9d1323d84b11d2764c4a1a9618a45812d3b2848d83885953d0eea591b21a1275048e8b3af28c8de538a88a8a325e4bf88ca52454b28c2854a32434204988534e55b23628a49c8aa7a09552c8b49409494ea9a3249c9e95d15d4c44652d13d1322624eca74541553124e95d14545416d5352c4548b2369282849943573)
(k 8 20 0x60c328ac92a458ad2b62665048c8f60ba1162624690d5ec262b380ce4091d59c4995920d4b2d6093234428a923aad84708b0722045107b2aa56c5a44182eab624c5191a2bab9a7616924e4591d2b650852c244b093d30662ca888b266a291d25e41843471098a428c87b56c0b3a8aa59064ed7315249c4b09346c28c48428ead9412b250d551274a4a981412a4c0ace8caf63d96b23623659c56c49d292363d9430772360e246c7b5545856b514868a289395b1ec185432364b51d1bca7)))
(br 118
(k 8 21 0x8d09a021a8e9d81cd3b5dc2756d13b5648f0ad4741654f0a291e118234611921cc9c88517c1544f54529e298a29211f413a6494e2424b4651561262424c8b115a5f82424ea762c44a92d16d2a415a3d8f207b4ec4a8be2d448492a8a23217e3da9e2ad4d056c7b1069d82fa360f6b297315550c47545047545163485812ca9e83d8a20a9474a28da4b45152506d13b2b60a6cb8f63465dc439bf08655843b06a7a7e0a91eca082a5812043494b12110a2a4484484418c225436881604132908a90b44f486890a320f4690a6955085544408d223254a7216a2724e8a95b437653c439268d89e869069654a082aa424fd2d4ec1064e8b51523254515116a5055908315210690a3a5984c82b459a9e514204a888c9625f8b556cb585591629ea584b48d49d15)
(br 98
(br 138
(k 8 20 0x3789891aa58b159ca730603329d4317e05346d2862cd4b25eb392651c53c5988f22615d4c48b88b2d651452d4f12c29c3229885152c4f906b989294f27a1bc5cc8b6742342be4691962c49b022624755b1290a5a9a2ba56d472a69283eb020534956b09f45c10c499162d853c4cd6b22c53d3f22e9689886f14d2441c85d22627c234988e22a451cb132c2b49e91913e4cc4982b4a78b89514f48987d57408b63c8154c8d08b16c22c22c612663284a440aba1f4a193f2665fa761960e24e8850352a432c7708d2fcab)
(k 8 18 0x9482da8e2054d14f12c8d8a799613a4b447465d134fc4652917c4b45141dd3f065a9a53d512525746d11d16b53d390938a2a7ea892d1452505597e2364ec6d14715b1b4cb5dc22646c9781c46f15b2052512523a53d3328e9f8a8a32b484684188991632c810720cb4cc2b91308d29cad85b1563789ca8e28e12520c968632045586f24e4e828aada4a27eb49a114d282cb91712554451c939514b4c1933065a8e25a998a697d5451917d125534c19332765055d0914a46d1450911bc1672154551c408ae8488de2ba409474b42045ad3304b0772544f8871bc0e6a28ab25aa3841a2e548a29888d88b0710f24981452d0e21848d15a11a1e4234712740791c4932a44f41964f51952c9684b42ba308955154723610c32ca74944e51d1194ec52c29ca909d1412a48b8b62326580da360ac29c4391d12632c8556c2148b204b3))
(br 88
(k 8 16 0x1960a718c868f625a368a6a8e14f49414f27e9296a4345752d10d2147107b06d4fc429291555114b03088510629aa596a3d92d14714f14f18c8e8f644d390851172756907b1441ec20451c6d4e4428be8c846429c9d8f60ca8e91320c7395216a1923da4e24a10a27471028a4a5493d06347432d290851521028b854aa231ea5899a722729682aaa388ead28b89ca5a27264af626622c2a5175c5190e728e29d274c432cad8178ba0ba538398a13243245f9264cc24a0c2988820c24eca9a8a0cb5148b8bf5a45a45b15d2863529d82fc6d0fa9882e95d4f4574c91250dab88a7a1aa88538410be1dc22c8f57c7108b22627ab380e850882658388459428b8770f62262d81a86919423c2755d1424ecc90a111ea9a4e14e252ad93129e62c558538ad8ada9ea38adae68682fd5b08f29c17e4cc7b14e22c6315b20c56d4354c16c5381894289861d5932d19027c832326584c8ee53c8988f2a515)
(br 78
(br 138
(k 8 19 0xb59962beb2865a2e4f44fa6227a4ec65a9e0de24ca396b2b64b456c3681d2344c55909891a5c54f5442841dc558cb29e469454944e42ad612e28983d96525e26209352d8f56c5357331610c9696b05b05b2353b15605b51c2646332c1ed3306593b10c368810854cc2d8e2a18151234235ab10c4f8b532c9999d31e2cc498a30a391a1172524bca73060cb2354712524c54d135cc28c4a47b19651c8985b13e24d8f1731c54b25a12132d3b49c5e4276d591314652d210b6145485251654cca7849c9d94e2fca1899a9e2c22ee1ed3b56c2d84fa2651d530bf25254cab1968c852c484a722e9c83b8ba27c20d6525a53c2cc3d8de106b5820ca74ec09651c830ee174cb12f0a10b30f61b5310c2208988320b425e3b84992f1045502ea7632c98a324684fc7b2aca9)
(br 158
(k 8 22 0x6588b9432821026591d1ec9495d14322e9088b849d172ba658c92762ac43031a725f8ae8a994122e5741349c87d2ba2ba388c22965682769091d2522828c94e244484cb20c1251848d2324786595125a20c9c83108a0c8204908830a68c95d08c9021a43c8c903a2f8630fa428f624218c184713262b4575311534644356c252ae95324e0bd8b549ca79311455948e94ea584083628e178308b611a25a25eb9a328d8a095d4ec2d4538770b628a3c8389061020d29091a1064655932c484948a5a8e0cb29d7b60c53c2622048d32c378860835fc242a595d2729289092504b49c7117f4ec930a12624744ed211315444e51914f2865448c89891d45c85071071282308a10642e2929412621c48b94b2ba1eab65982cc204cb49c1e94f26264c262b984654f1ecb2a72a684c43254f2344cc56d3950d3f)
(k 8 17 0xcb2724648b93b0830cb1eca1859c478ad2961028b8f653c5f8cb4655b131494262a78ad15d50c9c9535345344956725a0504b325a54d4514149c5153b4641eca89430b323493a4a0de4651308ba324e44954527628a2a493a4244d4d0b31432ce56c908f62729d88c8bf1524b455447a2e13945c5f87a65a6253a8e11e2fc1ec4c45f4953f050485514bd8b50928c2ae9210b308a4844940cb29eaaa62ae83108a4649094d28a30aa20f4535390ae853d7346489a964b44c48c996196b593b49d29)))
(br 83
(br 138
(br 101
(k 6 15 0x63c12712d470de54825ad60de9891a1f4ac88b044d210a24a4968de0de11a908ee11a5095906d0bc2149387b14c28a90a324c828e259325f82d6388368de46891116284b5)
(k 8 20 0x2d4244388b51262145089907607326427a3187b0c92b48b0a78e61da7617e24c488a156c28aa691d25ea5a861313243d89615a11c4a54b0ad8511eca194b53c26245ad60ee29e9e89092f29ea889e97e35629e1a48b25ea18154c94c53b0ad0ee8991a0534ad0995f49ea7630e494978aa0612b53122690864b0a242b899b11329e4ed4b024d3b28e44c51c714845096a26253c51d811b429e6495b01c459a764c8ad16a584a284955b484a58f629e56ca114b2b263c8b0a125e2145a88d44d530ad2c22b6908ada8627651ca114f4cc53d4b435190c907b1cc4ed91050d913245091607b2349d8a11220fa284488a5ace2b48b2d42968b94753c52c46a2603ba4a4594327644d6b49c04118c8d03da962664948c90d20c204399422581ec2628c9062844b23c89892ad606320c2883d86323424d6b1321d823aa590d04118c4b38e1190f625b72322d599d14b594969131bca9))
(br 89
(k 7 15 0x2d40b29e8284b54e44a842a8a8c9310a14749285080b54f48d2625148529aa390d23a2b61bc13d5353b0cb44d4728a12a9891d18521046a32046932284851021c53d13d1541e92712a26236a5a12716a25485069234285391922324352d13d4852904186f50ca79592725140ee3788d49446d1306129609aa88b1a5a4ed3106f102508378a1434a9)
(k 8 16 0x1452ba4e441893152928a193d4b4464a89712b243459d414cc4cc96a762f25442a45a9432a2a2a422428e854815a54a66244908c223249c51d455444cc8caf213b464928a0a9eb2823253c9296a1547d10224249c714f54d0a384696a3d85aa724b45356908d214488a68914cc0b556c7b14d484489472d2a88be2a20f6b393d2724b41ec254548aa8469523d93d51c6489e9220aa0f6a2832c8d2324ed3d18521096aa2368b28658c929623551494167464a91224b4aea660a924230a3a9886483d9311c42a2369312424683494525a2844a9270544b51b54d46529)))
(k 7 15 0xa182329497e3d91315d2821c4b307b12a0da2fd5d09912a949131669883889c9661665a8912d250c2d54d0b34c53d0948a8a322a4610b31c44cd3d1228682d88b0a7ab6434c906f2a42cc4c836a9e2144691e1f404d1549915b1b432485151434bf0992442cc1a48324e44c3e88f2d5150a381584c8b616a5148993b52c8e9662763e84c93b16a5f89d9162acb5a2a25521)))))))
(br 137
(br 98
(k 8 21 0x56cb491924a39c4949483456516217440b1e5f4bb81bc2e8ab0872ec8902f4bb0e62142e912be89282f9a2c7ab6232a388e8594be90e50439da14641bd2525251cb30871462cc5ac9491d24a3582d840afa9d91b33d5314f040a5a4e4b99892e24bc20454891474b286910a1029d98f56c2452302da4a67865a8e9f820420458a5aa997119624c98a2a13729a54c9f92f24e2da2da42a52a289492228a8e8464bd1ce236b28b2a5253cb98a089d2ea4fca6a8e2ca98a7228e1395cc8c926594464bd2d2928c38ba88b32c32c9d27e8aace09684b45f17a9f89c99e19e49ab65ad1d0da2d29282751d15a2f4428934c44b44bd3159453425a67ad64c425a68a7632c4994f4a44a547169097ae64982b531382624c08a72f25c4a7a761562623799625a14d294555d)
(br 140
(k 8 17 0x4e432a0b6b0296885204565b11ab3325d5710815841cc1f48114d2c45a8ab15250a2a27217aa2853c929769685a86d1525884b4649765d4a09395342b2a79252e26ac4b5750d882db0296b0e8aab622a2ac5d94b0f258c8da8e13b0a90d62c52d3444b42a45b17a9281dcd12ec49ca59295041f4a72366785d91511533c534b123a22a11553cbb11622a588d106d4a45aa5a29c33c9d2cd530bd0b12620891f44393a13927454976a39752d217a15325e2ec5493a2823cab619c29d4b33c2c45349c9765d4b5026249ae6a2a521161265d498aca062204558a9147604a118716522c73455670a70ad4544b5250733444545f16a07d0a75f51527456c43a8225a2744ec7d2ec1654951553414ea394d17698821ccf2cd21)
(br 147
(k 7 16 0x24a09d29c588b18d617a5d97514d1666593917317a98a8e1769688b00eebaa9a6595d1212845cd5505646d5342ba2c464a9a1c4b9976344154cf15d19e3456b24632d2d4a427406d53c14cb0a869693128a52ca3aba2ba12f57496942614bdb321470ca65ae219550c348a109153cac947296514b8aa629a275210448cb514a992d050a52a58b495351d730cb0cb57428ea5ae62a69694f5d515)
(br 84
(k 8 17 0x49833c8d926a381b49356c47815a8d99e19e358b1a86236bd85197b05658c4b2cc418ab02146f06f24c12cb52cc1b4448b62863587711b2da495472ec16a2ad2d12d4ec1bc5aa9e0a653c508ab1542649d0b293a4b5254548714e14d176a38931471b458c9fa462c446c224428d11ac5d87733c2140c4a10a315633893055a7e27ebd9960bb4fc4353b1252da9c89fa6228d2d0538bda9e9692524227628e6594b15653c9f89919c55043569043856b09314b4a5a868a92206206f0751b444a5a4ec498494552d4a3ab614e338a782844094e2c44c8913222c298a5a196928ac96a30a2dab094f12d65cbd8288894fc6745411253ac60d64eccf068895484a392f16b474928a1a4611233d7b1e473)
(br 189
(k 7 16 0xbb4b49c833c21cb317a1225393124a08b1262cd292748d15b2ed6d05b16632c4982594e09125e25ac3a8613f4bd3112f4a450c5f091286349711c422ca18ad1f45e49f88d05a4a71c4589614b41d4ad1cd1509692f15a25e224569532749fa2a14e2b48b0a652c33c4582248b29c692e21592d49484b4ba8a788d15a5a43b9221163ea2a12c8d94e0d2cb8a599eb684388691514f4a48d56c63)
(k 8 17 0x4b53910a10a29a488688932d52909c8cf4342d525262a382ba538cf2444c48727425a21a9c8812d24c44356129c17855912142598b08892d4204ae95a8a81549114f09f2d4418484a72644b411ab094e1163b9421231dcab1661164b4ad12d1969fa2a0a9a5a2342b49132211a4e496881322508b3a628a91213e1ac2344296614b244308850e6538bd33c12232c3483e88b29c2d8658412342b4874546788a8724e84e8509964ec96845aa61164e50d1974fc679792c45d829c5984e97645445a4258c53d3f0c2a2a9793704e87d4545ea6213151c2751508922c67a4a2d22ba65c9f8cba1a8a868a824852d1c543))))))
(br 142
(br 62
(k 8 21 0x13913b28a2862844f93109d34450c910cb276588a317a9c8c60be2821e4bb0f60f27689748428641876839d3d1469c8cf2663195d57c09d13d1bcb196b126908cf2663b42749fabaa1b1214b28a3195d15406306f32d3950d7b013a12650932196188c61329894f13b1966dcc1b222762846550d150214489422b45e89d18d6d05093b2742753724a53c5e8e709d6644546508a8a72847391612e48c768651622f4678e758c246478bd1e5270cf13d19e5f40ca7214127432a62196a2859d3926258523023c8508527c3089d1371e451a724485f86f13b19515145144c50ba87393a9c97d1da56519)
(br 67
(k 8 16 0x22c58d5b2363185d91504e97e2444285f89624cc509e937314790b349c49c588909667684dd272853b0830f2284cea3209d2b2508ed0a10893b4574cf22a1daa79261dc429521062fead81aa6633c3b850cad94133c135150bdab6478830832869995226e938564564949a22525888154c49a32041a6e53c810bd91e378a79371023b81763787956c94837a2a5986884b22a4cc8b97e1664998a2422cc8c856cd10d153ca928629e9f86297e4543145994676a5a2b62b6314b327a15299862a9e286b387713323ce7)
(k 8 17 0x13d0aeac61cd430c553c3b856cae98a13a999962e29089e8cb49c4e51909308318a2a8b30ee54824ca91664848f0b113b29c518970a18652c45d8a113e4dc1bc25ca79425a44ec8329c4ec8f1463189b93b1ce12e5383593b08f22ca109ba5a39cbb02a84f942539962c52715606f1ce5d85d867a5a28489162067093224969961125384499e094112538658ab0f62986b1d432c449629984b49fa628a84dd2d3b4a917e0ee1d44b43c902214918ed04c4518d25d85d8ee22c6f0cf0834544496724c0a215d53c2a93301d22cbb12a2646f12d29c4e8b132c32ce731491)))
(br 147
(br 72
(k 8 23 0x1ce24a4b4b112659c48d3b12115d4b53713e28422aa79312ce24c48537276548768b115aa188a96a0688d20a6a529694527a5a4772625c4499214dcb397611229a27a3b53b29627622c5749325a265151152ed43028a8a91649ace27a51476939176a78b38cf29e9484b54d0772ecb98cf2769b896929176988978454a88a68d63b93919e4c48ba5a29a2e64b4a186b454344cf11250a4a53822c930f63444a8810a72642648a85d2524dca687527425c4e87a1321ec630715a425c538a2116328e70630892d47913d25224c7391527c25c38824c9722a27c4494e50826e534972d44f52326213208924ca116a53850a2a2a833a9092d24a0964b85ac20a424e42055d036a8e9292d4c427c1dd71454a70ea2465085389724c8d02594e24c4a899112274919670ca1e4c50a89630554cd2518a4844b5152a41ec1ed6724616a8b9292c4cb)
(k 8 19 0x2742a4cb0b10a95c4a08bd8469962f8692cca684796d0a932cc50a914d2cc15259a8e5ecb884aaa65d8a099e29a32d3302ed734dc1154b573266534115262b9a5a58cb3af614f5cd6b098ae62d91e2524543b4999154653b05352d1429b8a68774ed4309d91e59ca184483b9835349893319e2853717c4c4530bb0bb11ea782d54f15a2ec7313750c2345a8f63585882c49885d4dc7714233c8a8b522c2c40e2589160861269d98a51c4484dd3b13b25aa089d945152ae92533c224678f62762c41b5290f653c628d612d0ea4594712d1ac498aea768a81bd4f0a18a912e9693b454262a79320e25a88ca821522545a8e71265ed250790772522d28ca5a5c4d109915a2a5212ce5d966438a7))
(br 152
(br 62
(k 6 14 0x2a2454a193924213a4fc45892915314a8afa15432814e658e72445f8c6053aa223c91324a08ae91506122a908bd2348c887)
(k 8 23 0x5745742acc5214b8855ace1842769686f2a48d8968c50c9225170a9036aba45d2d08923c9489495a0b44e8ae8c52342353d053aba0da57450c3d147126468558de144cb09d07a32453c9f8a9574ce8655945688b82a5bb2ca694cb046a2e1c4b297e50caca5a07711e11a65aba144a78b88610932525389f91a5f88b03897e32829c8d28664a768a922012e289520c62a43d32c329651921171623444e99628c5d8ab17e1c44981954d0eeaea5a0cb2a457428eb194d04b274cb15d6749694e28c274498a72ac8d08d39c9117a9288ba321760930574a391529d8b32e24c32d7f2e628c548ad019668b469e94d0ca4944997756d5f12d33c51d372345f84c92d1252ba33c4989d0a74544549e97e468968cb2ec2ec2d0a72a44ecad5443442729d91a1c44f89505393214e9d8732c66583288d2fc29c8a86593a5584684694e5484ec7706122a4695aa192246521))
(k 7 17 0xc58870871563587b0872429d82a857d454648b93f27a4ec868a786885d8dea1a5a04e99e8ca720bb4652112513d050d3d17d250d24649d12653c8b91a116102968ad126628378d12a4b31510a92722cca587b53c24a5985f0f62f44b94d4f44653323c16696891162162388344b12a42753905f434505210b14642baa788b24a50453c71121464bb14d11945c9d92f27a1229c967314cb)))))))
(br 138
(br 112
(k 1 0 0x0)
(br 134
(br 137
(k 8 16 0x24aa392125255ca7864892a861fc54ad23225e428ec3ad25aca79614d42b2584448468ada6a50d2f0b5604948a19924880cf196b0a6a9f89da5226a5482442aac2236a7837a7e1269d9392b23220ab565a11a16542895218753d354bc5b44a561286ab94204b15628464a5e33c94962968245431791352d448a7e176678c38489254fc67ada25e154a492115a54828543090b0e48a8e25e6d453829e9fa865685a87e2424fc2a46751c4fc2c4a96245842853f4d420ccf1cd23)
(br 145
(k 1 0 0x0)
(br 97
(k 8 22 0x12d0c94ec1734ecb316156ca1831916508af94b4842845bca5a7657a5e54425a184a8ab26789584888c942a595f2924ec0cf2852b4b49083f992a389789593b52c56459a5a9f84fc4655b0b325697ab28d93322e15615e3244688f08f2d4910a706494e969716048c829d2d09a4642d45591925657ac212b22ea889113b2d4648a20949129788b12d12d15e979390c61acb594b2525349a8a38c911246d3312f1929d94e2362325ac9a86f2cccf15f29625a59951116a193f0a715e17c35a2e09a17c3b8b8a4a95810a8cabe15f184c9011a563797305152c8f2854f)
(k 8 18 0xb389ca5e29a544cf9594644cd9312f12f32ccb9432ceb78aeafa15961d730350b398b5c490a662da5995152c464999432de6044cd5f0154c94bcc8935152509514b4484a88910a6a3250c54962958269513028d899859a5e32ca192b55c2665f8cb08d4b4958a94fc50c9599e0b146cc393b16117e17e588ca8e22a42fc9152c296599422e214946c97abe4aca1895ad225e9a9921322841fcc90e255845c7f28e2b49a8a90b1284a185096613d1fd510b30a123454a360710e6978a926a52c3d9512c22a2588a5864a362c51729c23d2b1810ab2c49311b14e4accf4b4162a38710b30a746ca38ad3022fc2365394717e23c5887328455a5e116b08a3aa2037a365399e19e56d2b4654f))))
(br 139
(k 4 11 0xc927a274418971561f55f18a50d31)
(br 137
(br 147
(br 145
(k 6 13 0x4844586589aa5a4fc1029693f2ec27e4893a15952c8b09166d4f096a6a5ccac9612f655cc096913a5145145cccb4856b)
(br 165
(k 7 21 0x584a1b1e5fcb5292d599918615416a4fa365d41bd4845896a2dad785a94230caf16d2865849892b2929684c52d0b995e15a6f496851dab5858f04ea4228eb0afe1228d96a04e8ad1fc5b49f4b41625785793e5a8b691e50aba0fe0ba2346933c16a5788b19916a96a3229216a126b595e648b69352924c53f032d472bc564a10b55349f8a9a5a2426493129226246a4a0679422c419e508fe585592e24654f)
(k 8 19 0x14d2a64d4a193f0b116a1324aca1186968a99670cb515190890c911226a5097d2ba8d9ab3162d42d86b17b15746d1908cad29584785093f4ac8d82bd590915248c8d229e2f629a95895a92509196842364ac54c4ea325090223650c9fb0211954d314b412f4b4c915a2ae8c97636c11b5a44492b1766488d92b09d2a49a85242352b245910af1c456423591204292a794329a4fd810c91122b4bb4b59b1bc26a524508a729eb493f14914916b4d41429a8c92d2488978c960458a9e4fd2d06a52d29e5248d065a9e4fcb5957292509672425155d0a4ad29285ac1a5534b45251b0a79294b52f13a4fca29470b13249096a242654b392b16949496860c5897154c9498d28e9793146573)))
(br 107
(k 4 6 0xc355cca9870b551c2b45a8409222748d)
(br 151
(br 140
(k 8 18 0x4082353946ca39692de56c4e44e53b55ca18bc8b529e0da0fa44a3651ca1ab21164ec07a40af22f6a7a9a0fa16d2b65956f2e6ac8b8a9a5ed251392ae988928c930e1062b4b68ac96d4b4a69020fa594a691a2d4559610a2181272534811842040de3e88d95e2da2894e184264c591211e29cd08d60ba204cf00e6acada495652e25342bd952a4a10af092afa27496b0e2b25a8c90a92ac61d4f2c408930c3e86191ac3a62a98b085796d5bca78c30a79425c407a50996c38b697146c32d314d435a24a1563eafaac92916f5845653516932aa68bea7231a2b4a68d24c52b)
(k 8 21 0x584911924a4989672349fa865cc53c584b493123454ada0c38cb2b6a18205435a4ac8236bd8bdaa6a79432762b2c89252a494861a720c32a4a1a7e9692b2e250829e494a91430351dc53aba9695630e1b4a6861c0c49914e30c8d8852840aaac8e20a15845b4491695e49c88522c16929e2a95b27250b6206347591011457942234a694e0bd8de50a9e23622cc311b15656853932324914b53503189a8fe5ec448ad0ac8994d41329ab420ba349420579694d49164446850935252224468e26041426056127e4a54314f13f286494a92c52d2d428a3189a8e255c9c82deb9a6a2b44e9430b98aa51c408ad0c614e5485496a33d8724a488c393f2ae5ecc28558b52446d8fe1874d45b49aaf21222d5392342a49f93516d55c0aa9a88115a2ed2d1cd230bc9220a72c5231232acc5))
(br 159
(k 8 18 0x989652e2534aea8e4744c5591025ecbe8224b511a4c4224cb4d4234908b50b50ab30ca92845648e94f24a5e44d539242524a696150c11a28457a6a64811a5f49950c2c2524a2a9e54865832d4f2849da6a0e62345684692226a2a4398468fe30856a9e5a8a59494952301fd4b0512bcab0a48852ac9d906628bb8a18c55345fc644b68a7853c7f6853507f55ca118aac8619256242a4929432c429aa1b0216d5ccc08bc88e8b6922c898111a324244c553c588b524a9c82a45b45f6fc15aa7855a6a29ebc89590226aae9422862da2ed355f42b253c5da6a54c48c9a94d50c8b08d16a0c0ab6448cf284c35842924695d1520deb285d9565641bd1d4c52d)
(k 8 19 0x8e9420a9286234a1296236c3b421662447f14918a348990548de4d4398a22b213a489020fe50c62b0211d52c95ac22c41ac12c2bc9699b30e9d942146a98468de18730d1b14b14b2352b4644ac5bc61c91285231762da11a5382bd3530c9294f16f15d3120cb2bd3552ca79562da11a15e908a69423242b55d4d4a796a0671524858748c5bca796706155b234389920af3255750c0de53c8d9566289582a4b13025c45f5214943480da2969096a32cc9b2a2ac53da30590da2045945087d4845f4b3b26256b88e18ab196c0a4a0de52c558b50b52b49906f2965395e0b66185b4b519353c484b98ad89d9862425a8b607616d2b0de2c25c40b646a42a583798d16a11ab69965782d8cb0c513a958b0a962ed5316d2e22965099d0bb54c908928a7aa64e85bd7d29e958509210af4ad8d19d870c993b1862acaf55c15eb68b52fa54c9d857a8a15e948a7a56142679352ae1fd1b46547)))))
(br 147
(k 7 22 0x2e29586d08d29c2bcaf84989e95f2765ccb094e4ad675ac58459d714640a746ca693d2d64c4918b98f64aca5ace5fc968b892b32d4f0710be4c53f1b60b66b44782d4a7aa267494882037ab2142c796909d2cd3d13d32429cb10b12d41d0b513a126508b315f2c45308d16b2c46509d1623b89eac20715a41c5594ad5d0a730cd709eace57ca596113d53ca194925a8e887)
(k 8 26 0x1794bca389493927652d4f12f11b53c9d1268cace574205491191fc51c51c6f13a324bb94b25e5f4a688ca7a5649c8a49570bf51caca5a2921735241f4bf30ea795912655d3b5444655f35c26a46c7f04ed192ae4bd1b2ba6b8c35142a206f54464a924bcd724a48827651c9cada514ac83fa9e315492b64f49a95f25e494494c925a9f94309d91911913b56d4f2b22b2659ae30ca2a5625630e8c87d12b52c264538ed276574bf15d3249689590e30c54d1b4c42ac5095f25a8e853c4689d85691a4fc4b44693f2361c4b519515a1f4589451221c41f4468469470fe654b504687128e59c2f12914ca75b42349f8914f5515249582aebc8d6a9eb38538cb61c16ab3af68c9ae22c4c8ed24a9186b82bcbf57c35cc90d7474475232322849694f27630d33))))))
(br 141
(br 134
(br 84
(k 8 19 0x2d42d4bb082484a084b44c2760de50850ab20894bc551222b23449729c51d3f30c2cc8723a09a44caf00de9b96715f25d4712248cad94e4ad510688553026188725644c5044ecb295121c4dc9695b2ba2b69c89baa2618ad89792d09ca5aad89530c2ba6195516d64d6556456c9d86184b0c3095226a78af1bc56c93505812842a2a78a09420ee21c1bc9a91a6187946410e9ba3a012d8b1dc8c92b30c9724667851d1323a33cb111d068ada53c4893f3025ac5d89ba3a618872764ac9186b4cc2345a897246768d7)
(br 90
(k 6 20 0x12301fc4f8912c42c46b15a6b835cb11c55116623456c56cd715125c25c7d14f48c25c9129caf93511228e498568832b629c489353b45d8292a3a6a898c3)
(k 8 20 0x13f11224c7684b94e0ed4fcaf176176618508bd0972922bc739220f25cc7393b22428c538b115e3683f8b111d3b53f11333c4fc1fc12e3f8ee4f451aa26145455b0ed23429c5f8a14d456c61a3214244ccf2141e4a8844c618a095e6788ca7a1a4498b1284b34e415e21c3688d17a324688539229c857c4895e1c48ca9e053aa248941192464c30cf11a898a89aeb485d858c9e9510689aebb8bf0b30b32854f0344a15b49e8a895f6055b0934ec0de5095e44ca70b31ae5883443b98644cbb21408d53c850a12562ccc309a94e4b84ed6d44c8c99e0649a235ca70d12ec464cf097226588da13d09e9864b84ba66538a89132ec5892216251d234b415e9d848ced1768e8cf10e1c44ecc30c327633c8d05995e16651c679868c89d8cf1bd50491aa244d21)))
(br 139
(k 5 17 0xdb03dae63f8a32fcc194709117e539232665fc3588326e4acad8b3)
(br 144
(k 5 21 0x4645d8b29890928a90f24d42aa8e654a2a3228a9692933c2ec33ca94fc73a262269895f0f625c91951)
(br 137
(k 8 18 0x2b53124aad9792ca51c0da548e12325892d1252ca46423aad8be1b47394725a628739472ca26a2b68c8a395221d450e72442da5a52f15b4c4a7862a7e1ce8ea7210e5149a89da4a5a8a989798a9691225e25e25e96ab65745aa5212746431455c9da32296578b551c054986a3a3253c988b129c4652d23a1314645b44e91d4e4ba8428af574274709355fc6345055d1a2384b5061a5e2bc6ba5a94862a7e25a0de6487096a5d9660a7a5a9492f05d1224d56515551c4a55d27e16d4e45044ad252a461ca3a5e5249f892a4e2324b53509d57448885096a9e52ca382152d0c324527232949422ca4b4a094f4dca28465390a14b49a8969352a44889691a26a28e8ca4e4fc4b53713557479061d2d2aaad93f474cf)
(br 103
(k 1 0 0x0)
(br 84
(k 1 0 0x0)
(br 140
(k 7 17 0x2d26b85a9675446182fcd75140a75dc5f9ae9c829cbf8bf35cafb260a135d8515128a15e5a42855117621449842a764e82744dd3d35cb68ed4e4438c32cc05397a4e4d712655c9d8b28bd0d75a429d272763b4498bb2725aace4d52311256c9892d)
(br 150
(k 7 19 0xa7aa26b81371fcad9ae2929796954435d272be4b81d429c948b1544d72761ae938af0a89ae17c578c50fe57c93aee3b48e88718659835c4bc35c5392f53d510d72445d8c524ea495f0ad9ae27499893176c793b23a91859a564d444931)
(k 8 22 0x1ae384127214469ae3b53f0648bf12725c7093521456a8a0a71c23153956c4489c8292a290a6ba462d2384af8ed25224e3846287d0389ae3155115a2347691d4fc1490ee3447d11a6b9271c29181c470aa22ecaf8c51da4755b1124d49109f82f92315d25d3d1da4a5272b65b4af8c501429e83d8712c53f2d22ae2849724607f48c4b89e8aa234bd35c948d1544448e127424e2c4468ad2526b85a42bd512b26b9791255944986bab627a15d5449ca4aa38bb0d724a9484acd7514628ed2749a835c9d474309661224a44695526a494768c323a9884a527029c58891494ab85895b12e5ad451475242752935c61931544af8c51c23b43851d26a36813a55d3d25207f2745982fa529384709493a388632da0e21ec49c5096624e9194e07d0e22964e5232e63449e92754424e4f5510c6b5893992588a889194725228e5e8af29c8d35caf935186384b5)))))))))
(br 144
(br 147
(k 7 19 0x11e918db29c3c850459a8e5d88b067cb7a9a23cba945069555234a413a73afe0ad4a4af12b0e705d28491a8e0a339c9d14915e39d2917667a265440cb2ec4e9371922851312b33ca891727a4a476a7e14711a4dd1319e4f4a8a621ec4b91d)
(br 134
(k 8 17 0x25225215b2d652d471da25e5d98619e2ed3f0f6b18af0ed27e2ec14e5799e0ed0d2978cf13f5aca39860f648a762323b4ad8a195b33c3e85da662449f87b4dc0c332a4699e28e8c8a92661514ed290fa24419e9d89724d2b2460a34cc0baaf8fe27e52412eaf98b2b63f83e8e6918574948ed4bc57891a7633cab897a665044cc2cd5b27e0fa9187719e30d3750c33c9994b2462eca91ce1ce95a3a068a6ea184989b9432849199e0678d25054305548c488b08fa4fd470cf39d13)
(k 8 22 0x13a5792309ba6a2ac91a3a016f2cd774a4b494b27e9b95b50c0d6142618bb4dc2de9692509b952508bb1061769495b624cf09492350d571612528b8a19ce1660695549b9690cf39d430b35349885d54319e65c5bd5548c5353f51c25256d4311d0a14fc4dc1ad6f50ccf13f59c2524fd4355c50d171ced28469310a15a4c992313b1865e49294114156c648ab16a9f82b62f8b34fc6797614b4c42bcb319ea384dc6114e4743593145c45c4dc919bd30a56ca68b7a2e488b328a94857851ccf0d6599ce9a8b78c39862ec19c1423f84c976b18a2823cc32725045d96f2f43394d33c1526796f14548c5993a0ee18614b284a2852d81276598b60a6b78a733c2f87d2622acaf51c184e7465131172461229887324a2bd2f0cf18656c4e93f1ce4bc2465485e892ade64c91a32a39432525449e91d1da958a19232564dca883089157d33)))
(br 137
(br 148
(k 8 18 0x67c579532744e4910459623843247388d2441b49d091124508369a2968658e72968b82c4708da55c4b4d10d12846596a12d22c3245a976a486488d2721c21ccb515e39c17622c70a5a22ec094519639c8917c186468ad162144a08792ce11e344b557429a448ad0e716b10a39d411a21e47083f86f15e50a5a162a28a686d1ce9c85793a15e52cce98127227413aae93932c4e44e9cec282f65096335632daf1494dc578e70b513aa5b26598b996319d18a2b432d3507f1cc15a48848a2e4584892a1222d423c8b1a4244bb1c235d2d16f17308f4b4ab8cb1668b850a922ae4b49ab3e1762d45693eba82d54d25a4e86485aa92a2a4604bc57b02244c92465754511a988b5814630c9110a21d2d15e274a10a148c8c8bb28a39ccf)
(k 7 18 0x12b494acad667867a8a2144e8a924628a8c8bb16ab7822e8c88bac619e152a696b1b6578b6b325d49fad2244a49310659530cc2ec5f2e21d44ace71b64fc91a8a282ae873a6a2b22a4634a69812d45b5192924c525181092a32b992329218a738db4e547))
(k 8 19 0xae93a2d22769f88930a5dca6a8a4b47389104b4a794ea385a94f07b25aa88a88d62d6b785a9964ecb12561621ec17a32d6925c32d4d276142344969391025b4b30b31e53d23a5152519e27217b4f46893927e5a8a894f13d2d4a38db274a292d26a52470a462a4162a88af1da2241624a4d724a4ac768d110e4e87085d9292a659870857a9a214658f629a385692ee0e11421892b25c545231532f414ea89a2224b50948b559ca886b28e54c9587f2662ec628ed19e3c8a925a8c917)))))))
(br 132
(br 93
(br 115
(br 89
(k 8 17 0x13f09551d7b2da53c2086104aa8e8c8a92624d45a4484a08a1a9aa88908890be16d470af19ebd867946146a7a4e28a5a44e8a326228e30ab6242242a394312149ca781369199ea08a3a62292ada7631e48c2a6a894716f485270968c651c550cc8c22a6a0896941276545212628c825ab08a9a325bcb28c249cb888caa213a435212a50f12517a2642b49390f4c449c410a28589394714a2ba9894527642c4c51909f8ea224bd087896968930cf48c23221d0f4341d428d27125154968a9524b1)
(br 101
(k 7 16 0x4fc1fc2f42e89d544bd8a892293813ea8a4e24e5e967484274a912a4344344d54956c4ec9f88ca1a143544988a8a7e2a293a4228691a1e26a13b07f544275712624649f49c4a94510d56ca59834dc25a484a929225a9a89aada127264464b11525ea661520f24d4b597a4650b)
(k 8 22 0xad08946c8689f1272e5512469b8aface43c1524fc2a4274bd49d3713f59c8791942c679792ca3b9332e615f2a64f8529522b44e8a397a0b493e25d671355bc3fa462ce9dab61211af1235fc9b12a939792b617548d6f2ca43c26c26d1942c99a8624e27c458af91b29e5e46790f2ca3b9331ac17a46551112504a994d13553c54c4654f51c53d230a8a6eb990f11926a1168da162422421369197a29e858a79232164588ca1e1212369897710f48ca911b27d6716921e48c544a794d4dd0d08d8a926e53c9da6a27c8c84fa4643c43c9a89a84892a8d854a6e21e96a1a0c2224465511310c2a097aad94e14a1229186793504daa28d94327c56c632164ccbf)))
(br 135
(br 134
(br 140
(k 8 18 0x61059a5a585690ea2c42bd4d0e625a4482bc974cc3e89994a16914ab99a12da2fca698b29e4cc659675940bf4ec658af5345293354459c388cb13314a53b0a2ca2644489f25a2b41cca905f0892a2302908d11bcbd10e10e558b294a17a5a844a7612114725ca092f29e61c439512bc21ca50578bd1bc9d8a516a5382c52d1262f5372cc27c2944b9666581bc871210410872bcb3099225470ae2a69b85992e65c2f44cd6559c21c9f23d5b079043a761bc968bd0a3ab61dc5296d0be5796625c4ecbf09d97ebf89b99659ccf)
(br 84
(k 7 17 0x224871e4b306e15c35833d131dc51d4f0b350c4f808244a8e2cc4cc59d4714744c7914716c1cc650ee478a899602bb2e27c4384491e50c7912219537096a6627c438658ae2f4a711d0d614c21c773161cc5c824d6502bab61264c9232669691e11e5e811cb310e578478af32c4f82243b84389a968c797a32c5794e3784f853cada5a44c5e91e294ab)
(k 8 20 0x9d8b98ad82947f19e27a76344b58a3a7e684b289b8dd8e24ed412a69089084c8e291856c7f246a685787107f51d2513b4e41dc25c614a795e59825d5b32c1dc6894e03b16a538a50d613c9f8cb06f0f259851cb30b31044c8591025f85712d14e3b8538a8a769b8ad8538c25949f0b30ee4b8fe10e544b38ada6e1514dccb0bd08917e2449d84e1223a8ad92e5384b96738e4ec969a7594631510bd1960c6968ab2de2b6b2848d511c4a714125aa381042b8991fcbf155430bd0a70b0a829689314d2f4b285eace2f6a385ea6e25a35a861c43443164b8fe658578bd23d33)))
(br 104
(br 150
(k 8 20 0x5993b1772b633d4716b13b554a79594742dad093904ea32384599271755bd5917519e23238438575286d08d093a0a8890cf03496617a538e156c2b0a90710872cc7096951cd3aca286af85985cca753c3983853762c9d8cf34e49cbba3aa9931010a53aa622c4e89f17e59847912629230c528e10e3142fc5725e44c9dab6226af8a1a3a9f85653f1164c40bebb8872be50c970875ec6787097e26e539234cc1cc439471431a428e29d6526e5f5190cf0b351c9b94314521)
(k 8 20 0x1234c448c4fa2650c2d5370538d253d1d13123c2263983496a2263ca4a0814742d292aba0b31a4b52424e498b0228a7083c94511d1dc6795d2263e8ad83c8ad89712ca188c94e18a89a8a49cae85394f24e23c89a4a38467ae62b619e2cca39592a24653714e224224598bf2bea293f24611d2465fa8621650ca39592a24e4475191942f48c96a2ea57ca18c544c98a76166274628a3a161332d28c88ca625c49f95d0a72ee59c98a4207d44c9d8e1266584a895f16750d2f246a28858ba1c21cc9d925242aaaca0bf16a4fc5d16b2f4a289ba7617f5647d0730734ccba95f0d2aa84f86f06129c5993324e2b64fcbb92e8e8b391d48ccb))
(br 144
(br 133
(k 7 14 0x17355432d670a697d555650ad1945e8ab13b14d2bcbaa861965949d8b3a86ae8c594317a1914c4658b52aab98ad51451c5cc27657966a68a69962ce166a3a8a8c8bf8aa84bc9d93a6584ea8a4087d2fc4fd1d0538b383ba4e4b9961968c83b99e12f32c8f0bd09717a09d1dc3295e21c2755d29ab99852cc16a32c9d2fd25)
(br 103
(k 6 14 0x9d81fc7724e5bd130529522b61e42b44ea26a381e4694dc1848c90e1131e5271371371e5512cc1e48e8e213b1e4b90379511dc8c89ba4e658658a8a4e2f45692e0ae32e51cb38b315a8c87f1195ecbf)
(br 163
(k 8 17 0xc794e23c1329682692a1743e8008b32b41dc9d13b0e6174810972f5430438a695e1fc5543b95a254254bd50c47af62aa2d629aaaa8628692856ae69385388f0b9a4a24aa68bd2cc5552754454c2551301c8d22bc0723494d0972d4bd29c52813a4aa62294b48ee2fc27624c4a872079534a283c92a494af0250ea9685a8fe21c5285781a4af11ca68a52b4b304e89312e1d44396615caf814ab293a4c84d14d1f45a8e20624b45352512a56c0de1eca715a2543c8a50fe0391bd131cc4b9028c84981bc470fe23c175132bc2bc910e60309664790e12a1a86b0b311323c7709891e4dc5115f48c4c42f4274af1ec1a84292d2cca705d294a9)
(k 8 18 0x28217eb2818d970a54644a8bd0fe18f2ca32c50d2d464274bd2e6232568de0e20de4c496a3248c9d84f8feaf81bcb302e8de3d9232a45594e25a0be5e8514b54ec5f82e53b32d37059b1616659caf26e2a615ea68beace8c89b8b31fc4dc8725c4c49b8bf12ebb8286b48b5274ce9312464ec2b4bd28228a295190a75f429698865945282ad9532e648c9f85e8b39965cd430b54ec5ac342b395e14ed98874941dc5384b8ad4645999d1434ec9293149c27659aeea6853531065a9aa1aba15b5f45152f2ea574d09534dc5cc62ccb15e1749b95d55551))))
(br 159
(k 8 17 0xcb16642c214870cb1663848592e4dc495470a384d2cc25c3b825c9f5c499996166429650c42cc659370af21c590872b651c9193310a15c11d371140be4b85995e51cb990219618a598cf0af42c9993722c2cc2cc970ee4a85aa7623a0be91e3789f26e6295f097384458cf2669682949d0569662b2a794322665d2d059a5a6783ca7623a27ccb0ab08723a2b4a78988de598ad8988b9a4a5054744c474cb2bc0f22a251c678ee9285710a0f2659310b2a8e898214872d57704c48f2263852d2ce06f2cc0ba89a8e23caf1474ec544cb11c08f0b64394d1965dc70a5a15c21ccf2161dc899514dca91430771131bcc521651c25a27c8938426e3e8730ab1dc7f03848f17c5714f1432ccaf07f0af2a4cf09b8fe0fe28e858be286578e125cbd)
(k 8 21 0x4649724e33c62818c810309023c95918a43813254869204288711435046f04e4a3a4a46cad9512c2286a6ae644c49ca69254645452f28225ec08c09274740dec38439520ad5054714733c56cc54b4af09710a1612a4ae9430e296857a9ab284296a08108121c478f229caca7629a040ab6378ab14d544a705488e0a25c46ad4129c61cadb0a26e7089baee14eb48a691349c8913e2bc6783783494e0792bd470b60de9b8238ca2d4b306f15e1e46786504095e598449472ac7705990b2bc539371370b326e938a6a863495b139096b1623c93896a6e588a70af6043e8534b1544a0a3209612d6a43e8be5345347711e614b98ad3849714d21659465c988cb0be12e538929315445447b1512cc65cc50a1a5a495472263b95b09b92742c70951097137262859512140d232ade4ed731510812cc204790be95698a9e0fa28e5999e13714150c938c23149d96f21619e588e1141544ad574bd)))))
(br 103
(br 95
(k 8 15 0xc205d4bc3e91d04f48c4e8e24b44bc9b2321191c428e32d191372b42b5352044dc51d191dc274b39360851c5514842b44ba1611d4fc96828c4ca164b54913715421c5f09d26e8c93514926a21c216a4923214a889a9261264751929421c9b2cc15aa085289313259d51065a468c82c44c8fe1268ca3627c46463096a3232d3308716225c5993686828e8c8870aa4e8850712244642e86f1028587f09d25c2164894928c59843823a8e0812752f0ae4d88c93307326c59c4bc9726e2d83e91d42c2147f2c4d1)
(br 75
(k 8 17 0x17a97813e8da922a25e9232160aa17a3f9252464341271549289d2f4d10e247849c1a42a97a4348f0bd30cad88711d370275940ee30d3724e5941fa322bc27e9293726649d2d04788c97a9b9271ac59c5149691d22aa480aa2043fa4656d3f242928969150fe8c8c8868ae629abf94127e24a969611234c42ee4fab624ab384d92d5252f0918a52a2b49192428682f44e8af14a22cbb87e49c63cb797f4653321607f1024d4908d117a939831450e226a3fac610d292b1a462a2bc89386895528a435515dc644bbab61a29990b4dccb)
(k 8 18 0x8982c90e5fc2f8b3844d6753c8f0d611316c3493616659c548d115a2f44704090e2b8216a285b59c7714f15e13c2f6898ceaf8bd84d9232dea783285f51b0b64ecc38a2a46ad9664cc4d42b4bd0ad2044d4b30a6a760ee5e9a215ea9a26a384e99613354c29aa991544cc8851d1348444d6749c322a288994b16c16f514498d22749a90d31630c3ba4211e5184f85296632c2a4528ee3f8c891b05925a898248ee13a6590e2a2939330a292126a24cbd1522745290d09537)))
(br 95
(br 151
(br 109
(k 4 7 0x498a494b4d4a695f13b27427551)
(br 104
(k 7 15 0x384a88e226c438770870659024b88908727c485230de12e2444d9264e89684093a0a24386929c27e27ea389d1264dc910fa524ab04e89192626c5f04922427c51099a5a09ab489d25cb107f0b65148e9212cc11209d114b14fc2c84389b18c25c25c6324c4b4b30871bc5381c4970be26c9d86b27cb514924a09f4fd2d12d1229a892aba474c5)
(k 8 19 0x14527e26a92824c7d1355748c94d59432c09932caeaa24949d16506c4d91d48432c32d252a21dd8109b13529648d6524a46515098a7e9d83585aa6a968a893501b2da388b48b926c3b8e1524594594910922749d92d3145e43089d1791361c414e25d4317116726d2526e4e85e44d1323f8bca6a05156c610cba9a4b5191252622944b8988974654704e8cb09a2f9352961965289f92e85a422c4449152042661432829989159cb794736e25a29c132538cb4657b119296246a08914d450d3f0588a504c5c93627c812ca2d20478972c5470912947f11922a2a8578c6286908ee8689d8af0b288c9615ed211c22c462a5a26e54462a8a25a8a8c593b2b6224588a51212bc9ba9a15e4b4a6ada0e10994852d0992bc52a6a14d1341352118a46ca2a9225a165275211434d4629495740694852d27e1dc9d834a923841dca50312bcad03f92e5dc9b92128a8e84b85289916a2c54717b46421d37434b3)))
(br 155
(k 8 17 0x11d2ceb181fd634340ee3f8c546c4389a89a9662428e94d13529a688d1b2604f5bc42a1a13e246688b9a1a0fe65c4d5232cc4853146d3b27e10d58c21a27621a9aa8eb48a890d2fe9193f46c27d4b05f5355453100ee86aa2be941484a691d5244644d48caa263c56d670910d26894921a1fc18c8127e6592d09192d1255348e9a21964b50d2ce998568a688da76689492664fc2449d84e44396652c2ccc55242ccb4a6a8e89f92532c534274b34650b)
(k 8 19 0x43425a929a25044b46892e286a882bc26d1d2b24d46889f25c13e36d875951b097242858544691b69188d8d11b642d3b1232163b84554328231413a0fe868ad48ca68af54425d0b0215491965bd232724c4a691d24a4b48aafa2e625c6710b24a4383152312354485a76bb8908535492765947724a36c4f90d22a23a2669d8275555945254b0b9a76af84ec771a41dcaf46c33a4543d48c4ec474a696636cb985b0b32bc36d651961623b84e9a209d0ba10a62a364f84da1a33834868a6642c16a265492cc4f886a3621a578999b64bace29a24252456966574b69732724b49289282b4b30c54b54948c9a95b09d9668d85989b25a4d50d14115e4b4709354cc4ec928a68850faa489292104da4a9993121a56d2d34547)))
(br 159
(k 5 14 0x13a5e88b26c3b88f1962b69a92e9696714744c93955)
(br 85
(k 3 4 0x22a44c4b8a5)
(br 140
(k 8 16 0x4843d8a50bd2ccb522a9385352721a121092ae697966a384d4b359c296214b310e46cb3ab624e51d151e42cc248b985a5932faada1a2d22668698d59c0ee455714d4274c6865a9a2b456cb2a5a10a86a4224209d4844095e12116a28c3f92d23a5397a15e9991549c26c65973026a97aa65e827496a5e90824299a5e42c8e9965788d96f344a3abe4b859c57d5b15b12d05ea5e5991b4843e82992a454a292e578b527c4d45992721a344344b553c474a686896a4b537)
(k 8 21 0x2f4998568bd2865542cd471474942f44492f0de2950b0a917a48c9d8a54cc4d4851534b44d5152d46d83b93507d0919a25e88514a5a9552ba4748a8ad0428752d52d5245794e16d270ca04a8b312f1375f4bd0afa6ea085348b23a4d414125e9a97a5555148c16657d3742c3445e92551c10a2cc568ea294344292688e12424d4692f4b515e538978af4546da4e07724e978ad845a664d89394312256c99a8e2925748e90d2ca24ea195b2424544d46896f2ba3f94e15b26657abe48c9ba5a27c9709128e2cc79))))))))
(br 87
(br 103
(br 115
(k 7 16 0x868a388c9210bd22d672e643c12e97a1a5390b13e49c1ec8585c8b10bd2de4e96526ca5a2605696f2baad8b621a13e8993642c9f88b266418296929192f4978469162b49f92713ea7849cbd2166b84280b6a394f27e12697ab626aa59022969384e84ea4e4d88b09aa5e2a2868a4a4e23213693a26226465211e452cad89b264102928a888149c9893f42cb3)
(br 135
(br 137
(k 7 17 0x2b54114151d2121a2c296896a7215298811d472ce9f92f56c0ee0ee3d8b6966172238c551c2cd9713911a53a9611a24a465472e68d85988692151c21a2db2e9d85e813aa3a421524b58914d5ec2a56d10e314b31532962328d8c52765385e81bd212cc2cd971266a40ec29c7b584629732356514d14e65927)
(br 101
(k 6 10 0x5996b12e20420c4b90b4c4ad86515707720c24a5491925c4fc8e9411bd210830a58ee9282ea324f8b08ada321322c5732a22fa2941dc834ec56c630771fd0d)
(k 8 20 0x5489989ca368c96156c46c712760a956ca390b01848d56cad14b13b17d25a5355529614b18d9714aada3211b0de1523188356c59c7b4352111922c59c18c4b462ab69884e921065d4b18c46c9da1aada325e8a588c8a3a624bcbda42434770b38c613573119037a32928928629671530b395223a8e55ca5a325855b0ad867464c28be1534649282960de54aaa132868a54655b29c52c0a95544358129629519106ad9276bc1471842ce08e46a3261453952ad88524ed180f21bc52a322b6a995d1194345546519c53b162324947700a916ca994b56c8d95d51c8588e55c4344090e49cc595a2b646c4590b046d412624b5214649d853b1649c3bb2e0810a5544535610f24b414a8cab6276c0892879302aaaa60ee9f851c4732e1dc4fca38de8681bd3f4c44e40deb089314a8c88681c92713a8c90221a495510634c42fa9283ba1a9f91ab9826243ab64943b8ae90d1514fcd3852b0e55d735fcb3)))
(br 140
(br 147
(k 7 16 0x8d2045895109d06f29616c8a8c519910230851aa2469572cc4b8cb08113e1626b852ca091a8988b16f11a5e82f49b25c274cb4ac0974cd2b2ae53454c6b91316c4397b16613a544929151254ac6b91a1fca909d91525a6452b15525659c166a392f29ab7a262f47915531a4cc929471254ac13a959312ce5d4a592544d21)
(br 107
(k 4 7 0x5988b1621152745889f2ae408959571534bcbd)
(br 75
(k 6 12 0x8301f88d17a958ada1a20c9b13329c0afaa653ab630229d6712b1dca58a5841a56568c682056f14a90895aae2ae868388a522a9a83b80e8e25449917f4cccb4bc4ad0b)
(br 151
(k 7 15 0x242528b10b113622a2cc909792b424cbd20421a2a2599211b47104ec958772b48990b19622c8118425a2dea69152264092b13e2c49d051d910b7ae6ad8ada360eea59662b6a787d2fe18721c30c4085755ccb05f0ae1663b95a1321dc568c513a0dc9b0a6aa64d5131e44842e621a41a7642ca58a5a365381dc2894a0ee4083b88e21a49879053a6a2b88714b25629c8da8e5989698a10d6044e87926c2cc4c53544c8d)
(k 8 18 0x10e136136a9ace61c474b2959276ab846c6f17a53829c8983c89a4094114b4c53501021c4a70de9991a1dcb98b315b4ad0d09d0a588e409130731063b89a83da56544438a58e24e4ab92d0be272256b784720c6bcb38b2a964e4a790d2f655d3b14b14b11c43a365981e4770e64e4b789088344c9b07b29c10d29c5e85398a2a56712b26ca7a6615508a92152d3524a4e5130a3236a997b02f5134d4a0ade4b4166275134ec242afa1a55c13ca989b14b4853305a4b331ab792d23652c5449892d2963b83094b4844b4bd10e1212cc8995219d2b23547)))))
(k 8 18 0x419412621bc9d10b15a13aa3895aba1848a84ea7e524811220469161221852715a9597208327449d1515a11609d57ca0a5646c8d0b95b41029591b5e4b289b2a24f84d96212508593a98945292409791795bc44d8d10b13149c8e94958428e93a822621e56508309742cb584d8ca58893925544bd0bd16214b51cc38be88b09b4ed3f14b29c56d5704594e26c26d6b09b454a593b16f4ad271491226b91a27635ca385f2b611a2960be4096651d271963c826d132b611a2f4a9a4a2c490a5e01a5212b4538b31ae1028991a25e3f840a6a2c4629060831534946b8b693556c9b0ee29c12f4fca909b49ccb25c21c2a44955b0cb4ac9729e29e4d4a71ae99a5a12b4fc3b8a709b09b5cd2f026d5b27622d2f16153c2a44d8ad4ac585150a72428991a2c50d))))
(br 98
(br 95
(k 8 13 0x4fc9694312d2365ac9aa62286b382929fae6236ab94b286aa855d4914e50c51a9e0aeaaa9891d0a1a9646d1515543ca508346455ca5a5625e2763c84e48da2e2f8438b791e4fc24c9d14b06d2744551d2947113f43c0d2428a50c421413c3f86d1510e21b43d10a46842a3a2884e88d03913a368a888c946117234968d29a89a8e23096607d11a1948caa24b428c144234ad1412741a48f126598288da22e22e308f63c84289d11a28e9691919109d56c53a2e9884988f2c4bd)
(k 8 20 0x9588ba8e26245414a8b93128e419130bea2ea088b895a829f8988ad93122aa58a09574fccb0cb2622c4a3a5a5588b8a08e204b4c4692cc4545994149c54451d4117a294988988bd1a44c492823515184a092d4bc2a6234b32164ccb491514a9a89693512d4c45442d6aba62474a089ca8e2ae52d352cc52a2e2c51909f0ab13f27c5f1172a40ba4743c91945ca504f8a545c6d15b08629c65898a1612512c22e989252ba4e4a092d2349d91b51c51c2703891a31851c98a1663c9d91b21c2343917d27c2344c47122e11e27416c8d5445691d294504932cd0f))
(br 133
(br 115
(k 6 15 0x1524c49992745c3f88b12a1494cc899190b14949c9350b11ae26cda86d4c4b289aaa21324c4879572662b62f96915b25c2969a9330faa694e5e8929312cc2a2548b324c0814945894509746cbd23245c9d)
(br 107
(k 6 15 0x12726216926251c5258b2864b87b11924a4c48daa653c12ea9a4e12725eb494f16a5ec22d574acbd09d04d1253024e89392b24aa99022e2a496507124ea88a5a625981494ac8b30a5c8b50cb27458a2a1395254d)
(br 147
(k 5 12 0x45ca6a622d49585444848993aaa8aa92605a8ca2baa789d4946591743c8a9662c432cc3)
(br 135
(k 8 20 0x34298828ea784183d902a6a621028e84095b46453ca314f2ad1709d12e9283c82e94e20c3d853c175255747714f51c18151c17c3d94e21531232bd84e43da624745594f1462868ca2e2869f97a0b09554c4548975348b96d1550bf4856515515228697a8a29a9c89da36262a7953030a2e4c445cbd025cb553454a4217e2625ea8a8c8274d0a6254cb08988bd514a7845d315555d05ea324fd1d1390274812f55d153262a88a384983297a308b992e12e4e849b0e2a453a4292966040a5e276ab9315341212aeb9a9a56c50d3329e29e2be979431555b53114329eaea2e0734ec97a8a2e650c99a3a0ab91d1dc2399705e19425cbf50c0a5475172c4bf94f4fc29c1dd2f494cb)
(br 139
(k 8 18 0x2962cc2944b8a6a965385395a26a8e89084e94d26a296909664c4bd1314cc13a48423451038a3253966244b50aa9a950c4d51b2e6236a7855450d1526aa8881090933554a689207f5248ea9e29a3089093aa58aa8b5ae651c4d55b2860beaaa4e9434fca6a624ac2aa9994d464bf02ae3692e12e8ea32244bd88e93f151133272534a887b10e4bc9702fa3a4c4a516f1515547917e8c84e41e56f4649593127e2aeaaafa4e8b532c1434fc1dd1b03ba92a597e2e45a8cb15215222c618b517a8c8952ac05f4cc53ca392f2665355f2a24fc5454b1312f4bf04099664d1916a22cb1)
(k 8 19 0x599470ee29c51c658772ae2d430c52d310b515a908cb29c2dea68772745449a9260214a712627440966909312f45882b29296624a65a568c826aa893b2c2514b282b6a396607f2cd350b326a4ba4a177495491350d09431845289d12e908b12048a82f2595212f49d85eb3a5b51952c9585994b09a8b14644094d2e6574a492151c43ade22a4c4a4a361154c452c2f551276908598aaa42a481c4c795b2cd2b1629f88e8a5a4a17b18c3b93f31e5ac378bd926102a3a4227e2f499a56af82f54b2364fc9588753cbf))))))
(br 138
(br 107
(k 4 11 0x2cd3f0ae972172c894915a184658b54ac538b1)
(br 140
(k 7 17 0x5c4b50b354c2d4a710230c3f8b12ce16a17e33a4e89f15215265a5616a538b12661fc4ec6596525a4e4498ab8a72c4b08538409620da4c84106d1f45987711a162428590f25f859c4ccb12fc599811850d01fd712cc658a905996a53a6a0b31fc9989f1160fe8696116a5449595330d2f)
(k 8 21 0x2e6a18a72668b9350fe49c22c55b122aeae93109d0ee4b9962b45c88d07125650c04d274868e229e5394d544498ad2c2598575510fe24c2c297a1a12f544db0988fe1b6a89672769a93314d14f03194eb3a6a26ac48ae94d23a3884d5491674356d0072a2a18434a794e274234868febea2e5f85451711627c898cb0812cc9388b94e2a44b88b96a61889852c2753f25c4cc86ace1dc4c557292136a788693f26a8d947040947292a794b086a9656cb9a6a4744c52f16761ca18b083f8a315b6c53116a434a1a7e1515cca591b326ab89c8db21a99a2e1360c26d8930db2752b2fc93abe0fe0588fe136a18a743450c549964d41c4b50cb26a24c5a93e11617e409669792b2620ad2fc57d4f1162cc958b51312741fcb1196196196be9520fe9aa2e1660a944c234b329e26c7f13532c498b149d2d)))
(br 153
(br 88
(k 7 23 0x4e49b2964b43f87b2042724da8e2865297e2ac0e632c811c41842725048123a5f9510bd4351906d0970a592e868a684d92e136e08ab08146c5ea2e5fa5e09b5fcad8564bd2aea191708690265886a9e17a95a7e0969022328697e54c2768c8c657c2fc5c8634868bd2fc969021022f53f50d0f0a525493852841a7e7388c89721a4ac4d91635c17c2ae398852fca194b0bf25cdb052a3249c32cab12e35ca9)
(br 83
(k 8 20 0x43c7b22e5f84b09b04c8bd45c31e8b9ce17a5488f21a3d85fa5e2d55b02355b0c0a325256728e1bc7b2764bc8d98622c6b8a68b509112a37996149286494a588ba1a5f89521e49c7388b1ae13223221e4a82693a408389166581ed190bd23273845c7b46c5a8bf09d2b24d818f2748112a2a51732c25a8ba1e0c0a5e5545a996a9ab624e32ca391b11b43431e65a2e12d524a38f61ae458935dc14345c659252fc8789698639c6ba9a4b81432fca48cb45c9a90249c2344e50d28a4949a90f24e5942895146432c9511d29a544a48289194bc93a4211a738b51165285297f2ce6d84ecb38a917a2b4a787b2a649c810e71962a629a4b517205a105f594a4873aa21ae498a694a1862fc9da8e36d31)
(k 8 23 0x4ea3652ca08a7a9a2aa4d93502d49d4fc25d4b2825e840a5a09b36d1d23223a36ca1a560e60e614a4fc4b9494bc8108e12e5a84e97b36c0be9f9355952109329a8688685289d0e2b3a1e08d29a2f49d2321fca182824755b05f23ab683992e2ee9c84da9a1369693a434812928b97e12f24cb924e11e13f274bf39c18f14a49c98a4238211928253496826c974ac3e90210252b1a4c42fc3b45c0be988b210f2040ccbf4fc43c0bf4fd212a64ac8c83ca4e43c15296895a3a2824751929a8b9022d46d0929670fa40843c8145c4392a256ac85547136c9d32c6b8c3)))
(br 97
(k 6 16 0x2343d8bc92e1669794546425a8b9552fc1ec5996117e8693152c1d84bd691532ce8ca3650c8982cd4b2369393b)
(br 88
(k 8 23 0xb5aa213b22e4bc4bd59544939960a8a4a988a6a2e4649590d05e86d22ea888d90d22e4d9434fc2564d9025f821cbf14e1b68b8d724e3d85e9ce11921e2a25a4caa2e5f88bade10d5455b1ce2325492729414a21a8799611929aa897e1175447394d152464bd25a29a494549132562aa8b9192824b46b8e74c4adaca04d90d5448c8a898345cbf24e39c6b92e08b893852a890f25e08b5448787e6591b1ae10f22e86835d5121e45c9691929a5e97e045d191365e97e23c969271ae4b96a1550ee25e45c8da1a21aa184d90d46429e968e20e220486a565f92703e97e03d9362ac4289328623c45d312fc29c9705fa6222b1e1361362da4e17ebc826c6ba4a50c8990f22e49c3d93a28643d4d11b2564c443cb397e435192f44ac4d92a1364348c92725a2fc988a539c1365f8b925e6d87390f2a547)
(br 95
(k 8 21 0x13507f4fd551575345ec0995447f14e24d1b06d4d45e8c5a9a9881729a89d45d4b0a5898aaa2b69fa2e9094521a26a8e92513924a08d5ec4991d05eb4a14e368a893a9089a95f55ca2a962beb782cd7f2b62fa5bc5993f5cc7f0408ab93157ca88a892ea59735a425cc99362be8d82f51714d23438899037274a2a82978a692527e26c4395729e4d48ea762be2829a8aba2e9589889ca9a4340ada32544a752d350a0ab68d8d71314fc4e41515548c96555d312744c4c0a5a2aa29d2515550c4d49fa562424988da7626a4944956d0931362f425d1b14b43452cdb29c4352b28697a8e0f62f411912d4b4849d82454d4344951b1311c45e44c450d211ec1ed0d0774ec4951b2050f)
(k 7 22 0x12e14b0710a8a1e468832c20834640ee53d0f2c20f613a4095146443d3b2821848d2f421e5e93524e1268d9430564b847a5a5989b05cab65049c89c9354642e2408711224852525a1669794d39c24e5982f659a4e43c8b8971ec9d89b1ce988db51c52804b1042da4354b25a11a1ec9d23621c9d8e28c8b904387b2763888da4e276a7859027a4235c545271a45313b11352d612cc4d8db1225a94e09d45ccb)))))))))
(br 84
(br 107
(k 1 0 0x0)
(br 115
(k 8 21 0x4c448ca715a2243f8969a20a588f51c25c91a1e26425c8d29c9388b27e23643c26cb1224bd12727c172a392617a12ea38b927e27d5b1462624b4ab0484bd51c6593a0972f43d84d4bd1cc29c1cc4596225ccb13124452887025a2e5249a94f11e112a99560af97a43caa94e518909352ce498ad09188d29cb94cc17229429c5c8ab25c33a8e49c434cb1465984cc9893f16b43ca397a22e2344e93b2725988b9621312c412e274cb2cc51a4e1368d8258a693745c4c5351668c8ad051a4e26a8b91b2e50b)
(br 103
(br 75
(br 101
(k 8 18 0x14b0372c6bb92315d2464ad572be25e2c6545371129f80ca309152e43f84b49c54d1925a10b0a88ee0a68697249d97262172574aa85ea1ac288693f0e2b988914b24e8c8d143c1a51e4409721b41e50f25a0ea8c8aa123036a469f886a662669291926242c2469fa561734b43f90b2a29397a4d85446d2ba4740ee86a1e454a506123a17491089026a5e45485a9a25e8e90d28a12b14b0fc0fd271554cc89052a9abb84721a05b0ea1f95108622c07e99a1a2dac881fa9a3882252714c17ac894b1dc18432aba26654ca74dc3442de44a6e4fc9585312b49c4cc9393612f454774b4c3)
(k 8 21 0x2c4a49362b455c57d3f055d8111e9794e5e8930cb97a2e50f13e087919172296ad831a4a1466188c936232c0826a1a5e8a5831ab64994e0a72f4b5877296a4848c18d5b2f49f91eb3849c9b058aae46c478ee2e449896a922b42a29f8afa5a62c2752f0aa25aa094b23249c5248c94b2166197a9581c455c5396308b4ac42d4b1492a28d8869a2618544b91ec3454725a3b83d91e2c45685383d81dcb38961eca70b614e2e5731571942363b8a6618a287b4ac4ac6191609a478ad2f4438236224c329c528ad28c2f49390f12222c528871ac2360ee2444b13321e2c6ab86e14e939720ee528870ea2746888924d37))
(br 135
(k 8 18 0x791962a29b86524e1634dc3393124eab88b14609d21a4e4a88f24984e836a1a44c4688918a9d96627c588a884cc9332cad88d09384844f21a0dd4724cad86590d19c24c7b44c294614b092659833856a4253849ccb11a0ee539165c83c81dc792f44348b2fe56c3f8a313e29c7304485ccb31342368688b1124981dcb3344568f216c0f2598b99265c86b16229c8707524404dc9c93115a3baae2e6499664b48704dd571574349290e5c88d97a0868eeab83997ac580ca2254b27e29c73166658518438cb2cc32cb908d8cb112538770fe5ea2617a1264b4b349c6f)
(k 8 18 0x1a22cc1c411c9b0d61545188b24c188ad07e1343b88689d23a3144094a2263982644589a26c8d827cad25a44c8e8ee4cc44d2730c3142ce898e61dcbd052a6629a9388f08b11e3986193625a2f47732c11607746d1912d28c5d45b2cc1ac2cc0fe59a5a2d8bd10a4ac46c4b4b31dc46420456d2d28ca730c06f53c8f1cc488b915708b4845353308b49cad89381dd3711249c4fa365283b94724e3f81094627624e8987723622c688e625e48a460ab91517a8d859a4e4cc5188ca5625a5398624c44c732462441ccb92b48d)))
(br 79
(k 5 13 0x2953f0244b93144b89b05aa2a6188a8971165ac879232ac51a2e274498878e12c42349188b1622d4a7)
(br 135
(k 8 19 0x42c2162164283ba765385b2e4b292d11211a42c368ad23a4349308588510b12ca712e6889d08312e58812c37828c6f29c871161fc2d923126628858216689069d8932942ee56c9187f26e294558b9434b893f0b545c15b45d1d11d4fca89212324c4b294505c92e384bd05e92e56c4491d1a22cc52a4a17a0f65c96316629c65c594988e655c9393b4841cd3f0fea6a1614a0fe2f48e8b30bd5344744994a8580dcab102294499123844949997247802f32e558a19191dc7312d2422a92725c49c9792d14a708b314e4e88b84485a92209f9069b9172949385b0ee23a7091e26e224708b32acb112322e0b620c174ab294398930732f45387f314cb)
(k 8 21 0x2e425c11625cb929e938a30fe538c514a1190535270de46c9989717aa384b9274647f07f13151c1fa6e12e46c2f51727659423293aa221423240ab64c52f14d16154c2cd172328a94e2969f825d3704b97a26e12e2f53522a9789ba7e2d51710a4ed0b18a61816a0de8d91d214a72761151621dc62a4e96893045c7f29cc31564fc8711517242c4e8b11a23148f127012293a5a434b52328a95b18a42c0fe48d274cc49d370cf96a1fc919194bc0ea22a53ade0f231ec08d12a22943022d48a859b2e538d10f22944e89349d2f05e88ca4e294558b94cc8f061a661ec7f02a2be91d0de8ca2e8588588692313a4c5151a29f8708618b914a52c4e92f45d3725ccb))))))
(br 107
(k 7 21 0x2a25e8464d112728242cb3868a365e92d51c2f46891612f3443444dc389432720de978ad2cc4895742ca68a3a264b455d2352442c9d27e12d49c8c89b0851f414625c8524ea890b16517b17b5a52321654c15c9f88d8fe23c5389faae12e42d4b15327e9389f956a397a58893809a588589124b85ea3628c4e8b351d2b16927c5b44ad491614b426cb10b332d15)
(br 109
(k 1 0 0x0)
(br 97
(k 6 14 0x12e598fe28c2425ea7e4550b25608542c9b91243429442d3510b02cd0b2423f92e4b547115224a08910d617a17a5fa668b89f)
(br 95
(br 89
(k 6 11 0x5347125a08d5b45e90f1122922965686d14b5344488506b1461fcbd1a42f44d93a8589288d90f4bcab8a7a6e38493)
(br 104
(k 8 18 0x9c2789b0e61350f6214a492e4b44b50f45c4bc8d84b87f22e9f85e94927632d3711b13f2141a44289b0624b822e4493612e4e97aa388c8bd147232868a3a4a4b50f2c41120d24dc8d45ca30ab91b29e236a38732c4930bd94b276a389102254712d174bd1964e8448518969361ec398349124ec8d07908d136538e12f52307f0a58d21cc4489145d3513521c23443ccb1692144ec4b98d2745194a14d09748d372361cc930c985390a5bd7f25e4dca589b8a5a2eb48398b627e1a93908525a25a8c81aa2e4340d24297a4b85292b2463385554927624a5e90d46c5fc52a1e58a6611b45c52d4d1172364cd3711b4fc10a8b94b13910a9faaa0a532c9da1e0cb43c5191b4950b)
(k 8 19 0xb69f86b26e45c4984fc969371265892e22a5390f1460da0348a25393f07f45448aa222425c12e4b5192364546549b07d1fc4b119246998ca93f2662324b97f0d44f9628690b0448a212e1cc52c8d9171470fa26c91a7ebf8a391b6540e68d84fc9591b5449712c28e1061ed3f12c25c7322e6550f2c4545610730216043da4216270824a3489194e5ac379350621452112f3842c94112600fa32bf87f09d0d4b484fc3493a24c539390f645c9b03d91726c7d2c424c7908d0a1937256a093f09b2744110d24a588268b10beb4912998a292b13f22e4ac12c9b2c425c4bc9f949256a389948417712d2125626d25025a8a2e89f9c21c24989f89fa425a53542cbd)))
(br 79
(k 3 6 0xda428e25244993b)
(br 89
(k 8 21 0x1272f455cbb81a55521e93a2e0e24d92e3441b43f94a38410a1b4971962b49d90e12725c5c92614a24e2948789390e3888ca4221e26a3489d29a0d225e2356d17a5344ea4e688524968932769389390e0858da2463f8908429a2518d22740fe6891209e38a1e11349c389652762de52d0f1268d82789390a3385589324e42c970891264844e88791912f3449392e0ce3888711e0908471972350f1a4a312c13c17a5243789396f12e46893a9e25a979a211a2889d0831c46914124c550a304f26a50c3452711b24e43d510971c46909390f0fe1c421e9d8da34a322f853d0b29611924e4289d29a24d0f10f46ca551c1d44993b24a534a782152143c869172e41a4e129c48c4d8524b8a4e538e125a58515)
(k 8 21 0x246112aa8b5a5a4d486824e8b8d15344b412345cd1136a499f0aa9a223245afe55c5fc7f12757c54d4f06f50c23ca795f17a24490a4a1364640d15354914b4952728a4b52f1270550e26891928a48496a6e9983443f87312e93a16119544544d10ea2c50d29c12c12cb10529174cd271262e41a22780968c94d0fe999235fc0a5465336544cc8ba4e484a71250ad92f2764dcd123ca2849a9a4fd0b0919a225a5551717214e86834a424ba1e15113a292434a722d15))))))))))
(br 135
(br 93
(br 134
(br 140
(k 8 19 0x14e344a093329e22cac86e92130246d3b1595442a9390990a39ce538a791625ab58d12824cca90fa45428e4dc10e9ca9e1325388aa669d94a09694e309510991c45882728a843a5a51c812ca14e3253b08f0c2a88a8a525342763893d272255710bf2c54f0950649022a4a728e54433c6107d2c44ba660f21664eca9192565410992829095e2c2141184504af2e22f417a428870af2a48113d29415654962162ba85496b16268a728e80f25f94f0e25283894e5d49685711e25cb5)
(br 84
(br 115
(k 5 8 0x1ec4489da465393f2860af4b42894d1434848e96614e4b51f)
(br 142
(k 6 13 0x1394fc4e47913f0890aa535390224774e47947c11f19e9c9811bcc4af208715e5cc48b0215eb08655a46e81ec449612463b9561a250cc4a421874dc10e67aae2f48f8a75bc2728f8af19629d33)
(k 8 21 0xa39570ee47c56895156a78e32bc38c9119605695e46c448de1445a94e0816046e8b52b22453b26e14d24a10e28e3d92329a8f91553c6584e4a8a9eb9853037ad213927e8f92f11f48c65a820ab0af1b5514941bd5522a19629cb51baac8184ae8811e4ac88da7229c8a85454f151454b54ec2b5212e422c1229f98713f1546f09310219e2a68aada31e2885aa460ded9a5a25e24c678b29228d825a48a4621c244936942365383b93727e2249f65c2445b08b194224479562e41dc6588f06f0cf1dc184ad1620de8aa8628e1dc488ca1225395e374172a092112360421c9f1e423c968dd03c8aa0dd0931bc8712210e3b8794b4244b91b42b645439a5a33d8b11616a10e3795724233c9907715b29c7195ebd89293b11f50423e23c8714e96815a29d1f504a394d141494b48b12bc14e96a2a0c2584b2a422d223e5a5412e58944c494a7844d152c253ca88891bc9984c8870ee9d8dd1562d4a5)))
(br 161
(k 8 17 0x4e453d2d2664dc9284c8af24aa085b24248c5292f0e706b48c9692f08761c104af12a29c2b65a92d71c2bc5b26e9d8429330391e4345212ba10a58890a7a8e87387910a33c5f93712e29c8a8b51223a8c59c714d14f1662094104e4849795e23e2d8b50a89150da529750a72bc4852f26e14e1052d12d48d3b1871610de34451d39242d687902b88e21c5b03790e2ca9b9471562082096a898898a70871542f87d12222c75065116072294792822825ad210794cc4e4a090a0822c55d1214f51d1fc5c82769089ea3a39c5b0aa30e4288a8752ba24aac9712443168a93b26625c8b07315e29ca793b4b45642e44c8ea48427c73a764cd511510af242a08d12da22a4b54f13f4745048aa26226474c38555c445468885564410898a527c4b4a72d471)
(k 7 17 0x821b42d413433c5f0a529d8b1969d844aea15c4ed33056852962a787927610a5e95e1960ea368bd13e4c8d104955929e196919722cc448dd0b91e427e919470be972ac92d45468853caf2f4374a50a72524cc3f89f25a2f4478a7a3e5a85397748414a658d111223c5a84f8a529e45427cb52e414c5294e116738dd4ec71))))
(br 104
(br 112
(k 7 14 0xad51415a9f88906f24e4b85689d2ad2d09d32d2906d12e4c43ea72204252ae817c9710e2255b04dc97574ba9455dd1d056c59d4517c5a896a7232c9746415626440a5a1f425d1d2625f88e937226262a787313149c554a990256424e37887112204a993f4b49f)
(br 137
(k 8 20 0x16a94847496aae2b849c910be464948ee1129b81cc9d02f4448e62149d0732328d8de1962f51d0d22520a98f65ecabab6484575311bc918b34b418a428a914456c4b42255b1ccb512307f18a988891225594e2321dc938fa10204095d0ee504909314b492896afa47c6f11617d56cb529c47455856ca74b559026a5a6494704e84e8de474568b515624e8f94e037ab6a98c915a64c98a5a4fc3ca8a4385a42b42f8695146f1214b44b52903793a8c88c9470de494730791223287d01ac8717a37810e5485f0d22cc3e8de3b923474cf)
(br 142
(k 8 16 0x1660ee2f642c8f4fca9116204ba89894527e272272315410988968c8992ba42c4e49895d19e54a3e2b62625fa764e842c774841dc690b592e2a4314bf06d174174790794fc56c538770ba0ba3caf62861843c91924e4084a4ad91f71c1ac972ba53c2252704d29c6f059ab65ed214b457413f32c4b8ae8ee1e827eae8ab2ea4e93112e2a51f5f44a5390b694356c678479563164b8a7abe27433d2725211f4fcae98a0c54fcbf4b40d2908c52723c92218a0f216c91098a6e0de9484dc3d0c5504938a7a3215b4643c8b7a6e9ca3e10248d3b274348ad844a6e63c4f97a141274cb127043ab6a190b4847d)
(k 8 22 0x5c4c942c5487f065971274a18a92424bc274a8afa4ed5d0ca1f456832cac93f28627c7f0aa2749d9231529684e92d3142743e8ad053a1650c3d03fa42968c54f41f41326293a6e43153d15a94813a262b494e1e45a9374f4568909455744f96d032cc929c4f93b15147c9b8654a426e4c92310250cb49314b44f46599e25216d4a5311294f433d5509f11f54c4787714e38ca796926250d2d0f20ee47c5980a8ae6b48ad2cca194f25247c4a93712ea9a5a0d267853d2d26259d5546426e988cf1669089b9212d233d3b21c33a5749d2d21e427c9709732a4c52d09d25a0d64b90e09125ccf17707916ab997b282598bd49527))))
(br 144
(br 146
(br 147
(k 8 17 0x4f4ae88a8b390b2d251caa8616642cea6aa2332545731895746e9962265e8a99ce17a4f45ac5e8a5544d58811522551f1190a50b9aa23193d12e6e4ce9962f411e498e2232504e70a293716aa983ea8251c6588f47c47c47c59ae61c45ea1614a5493a0b494d50ca714d4f46e8cf2161ce2cec085e846547274274528c92baa88a895d4f46eae65982cc4e93d09d0a72e2528911744f8b90fab98ae95359ca6a2a28e32451d4d1672be5ed2f0b58f25350b0470475cc971ba65854c5997151d13014ab5a8e5044b8ee09518ca6abe2ee4f89eaf63165ec9eace12e4555347caf)
(br 137
(k 6 11 0x14a54847823abe32a8e21ca183796705787951ca90a92ac51d410af1563f8c92a63b8658af282147514a1a9a064a8a5357354c6e8a08691475143e97a4b519)
(k 8 17 0x232244a387f2a21ba5295f11909550caf1431c4bb8b925e534858a91192862861556345dc9d126528610ea1968a8da0cb5343e93d2e42e4a89190cf996528bf264654d584e93d544459992362fa5c85ca824b58b01b8e75dc4f45c92d23e39c2e473aee2fabe2a60b3053312548d58771fd730bd4f4614a68b32aa85a8e2b615f04756d472ccbfa322fe4bd4308c8e22e228218519102598a689d17a56c558dd2a4282a8a3e0ee6586583ba9a6054359c42c1fc8f12a10b192b995b31212eaf9660771e46e952bb8a38b323e4fcad8264630e2b3859aee544bf1ce57a8a17b2b63254d0a692d1ba38aa20a395ea18cb2ca9783749123e0915dd4d0dd122a38b98bf0bda5a4c8c22ba8a8fe12f17151c2748a9022646f0b31946e95211f14765c7725e52ca185499601495e1925293a28659d5d0bbafaa6ae616615e4e97e07725cbd42d31)))
(br 160
(br 147
(k 7 17 0x5f08713e2f439aea32c4a85ea264745444a8fa3c827c3b8a190a0360ba1c49f16a28c7915a19e5489baa6a897237644c4f58123a1888ca7215150c2b5372323429e8d09374a4898e322c5fc9b8a71c632c22c710711cc1c51d11f2aa4dc391520ee46471a264e88c8b30b3a96464cb14d056aa623a4e9664e54314b4a45549496944c7182e25c85c9262b54d28e3243254547caf)
(k 8 19 0x8f85787d01f49d2b62b45a8995f4918c94f44ecb92aaa893707744c8e8578790ad1fc56c9b8ad95a48c5e89513d15e4c89e89926e3f84dc5f8f267a3a2d41f48ea263245c854c2aead93a8e88733e62c8f857a762d2474538bd4b415e8e8b9276c088e8cf1c62748b16a09d1dd132a238a860cf09d51d1326e2ac2ce8995511f56c4b54326e2d4bb82bea3a2610e5994326e3c95a03ca8a56a7607765c9b84ea2661455a3a07744c9b8ada3a23c651c65485980952f4274cf0da1f57d33a28ec68598cf0fa3258515b192a6a8a578578cf166534870a295e9d8aa91b1162b44e8134bd0af1b45a8ad0e328e4e8a38e60f63e84e992a2a264f519))
(br 181
(br 83
(k 8 19 0x14a2d4514ad95e24ea89810c922a2d53b0972f42bcb913b15b17e57a3a151324658bd23a2ac8b13b23a96a8609d1a32bcab9675342b44f93b4548d92d47c24e4b91d22a858534578fe22c49c6844c93e0e25eaa20bf2bc4b5510ab22c71a8617a22d0b09d85ea8ea897b5945446e8752ca0871222c21dc204ad2bc6f144718a89ce22ca90578ad2d2378859162ac64a2a23e1c4658528722f4b48a38658af0e68591d10e56d550af1691c4488870a41c52d09115e648ab1523749d4c41925d4a89372b6438649162b48d82a64ec8128e42c9d2ca2b44a88b08b544a517a3749683f9432362a242c8f94522a594ab83b8a683893a5146f077455474c411f0cc43a629689694d22a50cd3aa6286454a894749c2169887d14a50c635392fc7384099222a9d8dd2bd19)
(k 8 19 0xa180c227494a9a5448a87109513a1c48f5740e28f972464575371ba3e88a95117a1451e49b8dd18c3f871127119454739672aa0a646473a6212750d6f1315949b92922c50c9b8e72a41524dd430a94c48c8de6581ceb2929254b895124e5748a84553124e5548e91e28e14c2c298a4e0bccb851d27194ab894a6e47c27c858bd46425c4f8a92ca739961370af4648f2b49908593a09d19627c6791f0fe48c811315ec4c48fa164c84b899544216408ee5f88f8a294a09f544aa91912e50c6e8ad49c4fccb25a1964648b17a5a8e3))
(br 174
(br 133
(k 7 15 0xb315a2fca695e17eb2857996988ab931053a625fa760c94c4baac20b9a6251caf13132c399295542fc658989151315a45a94e9e85dc6f531514a18a68b54ec4c53d19e8f8578bf1962e69d95728e29a13a2d29ea7628ea8a865dc4bc22a324a74f498a8a0b994e5989e8b532d2708d9028f85792a5281c44e4a7276a18329965a4aa87917346d1d)
(br 147
(k 8 18 0x7108711e254be8f209f2949b91f2265a843ad20a51c48eaaa10e294a913b3246e84ed3d1554dcbf93129a4bc2f48f8a6a7615a4555313b4bd4354450ca98a193b2a6a88b89b31e42766749f17a5ed1f13d4e42cc2e69daa2226bd8771a45dcb992929a5c45348ea862e2a98dd18c29c5c85552932ace8dd0e411c478dd25432c4dc6583794e374693760bd5451f08fa9a51d130612769c8feba82b45e88e38c4789508aa8647c9e894931554b494e1963c88a8a744c44c4a8fe39c2ccc91ba39e3226f4a70a7544718dd1c45cc29d4322613e8a93127a3246e8fa05d0a714c6f0a72b421c771c6194738dd2a42e6979532766340f21923fa2a094c68711152a4584cf072185432aa1969e8528c92aa948e322caf)
(br 84
(k 6 15 0x21c4c84c42cca7184a3a5a15ea88de2627393b1ba2265a80c239c9bb024752d22a5445c8f20ae21c9b8772a21475446e94e38d1b03994e1ba438a50f239c5593a15e286a896f1514dc54555131276b289da2638c8b)
(k 8 20 0x3689d84c8f24e8b4a7ade8b98bd0de5357516a28a4582bd5b09d4bd3104eca70915359734e25cb38e754454cca97931a0e4308cf4742bc535310a74745aa5a0a395e29c5285988b5442bcbd4ec4f55b2ce27abb9372aa09d2a246c6ea5e33cad91f0295a15454d2e238c9e9651514ed3104927a55d4507744c1e43295b2de8e8e21924a42043e8bd12a4283ea2a10a9681a44097a3088f83ea2646c27d5124415f4c48e91315f17a5794e37825c8a8cb27aaf89f1ba3c8a391314e32ca889f2644dc948949734f4898e322c2be2cca525a2768996a29a06129d312e24bc25a29c212e62f53b28a0c28e88eb1a2fe29c988b5116514a8a7a2761164ec6494e2ea3c89728e2d51550c7f))))
(br 188
(k 8 23 0xf22ae5aa7a4750b0af22c0992e4bfa16aa95b2264dc2bc5848e85a8ad1baa2952c484ed1f14744ca592f27222c4ed3d57c2647d0b915247c22d0b25a5d423e5792305a9729d932a885490b26e2168e8c61372642648ea2623a0ae8987716656c2651f57c23e4caa215e858fe172056d4525e57afa4dccf9b32be24c24d3b1450bf56cb098f27a8e89d8b52e4d081ce9daae918578b951c10e54a264c8388cb16a4dc3b8e32264585f8af23a85a860bd2bc16657a5a040a76a295a4dc978bfa7a22a514b50af12a22c6e93d1f51907f26e47c2fd3b09793b1c4c092309d0de31a8627a12e48c3f8ad8e227a598274ccafa8aa864a51d056d2d1fd130598b521c0a2578e62445c93b1ce374a911d0ad1694f4a391f2bc9da1604095b2bc2bcada8ea288aa261029d8dd464a7)
(k 6 14 0x9d8cb0fa2a42cc8b0458e216650c8fa165c82fcb90b34f4790b30a707d32c48916137196478f29381c4b313e0a99235442cd0b4f4a50da8d85284b8e242c4893a3745e8439271520cb5345e9163743751b13a8992d))))))
(br 159
(br 115
(k 7 20 0x4b4544a994523a9293150c5456d2be1f4568b92162a238827d3911f4c42ba4fa5a6289892d22c2c456cb32da2443890b2544c41c51d1164cca909d09d4745497a1521392664f51d2825cd4f10b2b64f59f17f29e9d8549431cc4f523143494cb)
(br 75
(k 7 21 0x21c25245438c949375dc3b92554427ca09250c6204af11f474968871c438c8b08715e4a871abe1543f88a88a89893d1c48d93925a4dd5d252286928a2a821fcb3047d291165549baee55c4092519612c494873844c43f82f9c25e84544755d2cd0b)
(br 59
(k 8 21 0x46ce11162cc192a7a7a4ec898645294c4aa8385294b44a81c24fa3e2044a88b2aa2cc9b887226a08bd1521312cc05f314478b317a50c858de04fa62379291841bc4c51f09f4a41bd0b2bc5a4948911e458a9e1970f254821d4f15e3146f0fe4a44583799ea08bf4740a98de0de559972ae0af47d450fe14c91a9e11d25a4c4af22c679522fc15e4588f2cc2ce5cc9191d2524c54f25a21c9f015e5595233c8b5dca3a2a26e2f42a2252ae8574911128a93e1e46498a172a08550bd1fc858e10709222748111623a4a8fa11e1660871e48f2a232ca923e13a2a43f87d2f44a8cf023c912265487d172294b288b08e91e65821ca90fa2e44891f1965785797a0da708de08910e549562d21fc2955115238412259cc513750c2bca90af65c2a51314f61c7092d1bc2bc5c9131c25593e15e648528c523a384658af2fd25)
(br 43
(k 6 16 0x4741baa790e2b4398b91154ec6795704897e2e44b461c2fd5720444d3b21c4b416d294dc9f0d207923c4551325257821ca92544954708f23a5e8e3)
(br 94
(k 4 10 0x2bc898a3a62554a78a39c29295713e1431f51d)
(k 8 23 0x5c9130fa1527088526e4786311617c4a4b994f09a4f85c99e1a40e12a45c87196144c9e91e33c458a513e17ccb1314ec4cca08ad0b92644787d2bc51c9517e24a2525793113d2142bd151134ec2822c49da8e9691d2cc2264f93b0e62bc2cd1555c1731023855b18a584bb898a2a51c2e63093724a23a488e106d44d1f2ca4ec38422a26a9e15306f30e2ad1f216a7a3a1c2b288eb0a0de5cc5b08a8a24288fac228e9d89295e2088a9251152762da8e8dd53c3d84095e11d47c9db0a15eb090b0bc8f01bd1d037a3a1ec6ea5a2d48f2ca55c9d8af2b416c6e8c512d1ba42823d4f28616cb39375cc286475570611c24097e25a455650bf4ec14a3855324a4eca08928ba0612ad1d0c51c294a3e2bc9f11322c2a4950d39670ab8de8e93710b46c30a9e1164b5290a909da5e8a88aa5a14f61d3112d4a44b4692642fc9492d5042a28a8a92825a83147905fa5a36965115544374449522d5252cc87))))))
(br 94
(k 8 20 0x1020e205793129c9718c6293a0da315130811e5250791621cc1a44087916244c1dd411315649d1415151d0b10f214e44c4f4972044b4954e43e827ca78a74749287d15a708534af0a74740ee0e2539372168ea6239c1a837857a4a0fe738da24a204539c233c6e95218a5942268ea620ee4dca7b020eea087d16229e1dce12a24f485089a4a384b55748c82bca881c4858c5514ae825caf11e3144b5275440f238a264e8a092d2264086e9412e29c85787d0be23cb114d1ba33c29caf26e1dca90a724e5a8c29731522b24f8a714d1dce149415b44c730ee25c0ad4b54127a27aa28b89414e4af1592723e86e96219d2bc85ad214e5ace14740e2a883c83748505110a4c829d5b19e54aa25793916a474898a385485495e2144e8de15e15e49527276a88a396aa081dd1304ea722a49685382692ec095e1f48115b0af24e39d4f07d4dc5451f08b2045996204bab69694d13e5a4e146553)
(br 169
(br 89
(br 88
(k 5 9 0x8e88ea5a097214739161164e8439131ce9283248b45415d2149717e4c8a9)
(br 64
(k 7 13 0x13d2ae4dca091b03b90e49c4eca54642149d885aba53c4f5414744f44544f9874bc4f53914553c23aa1a4e2168d94111514f5140da2e24e94e9c89ca828c95e03028ca26c3861d151c6938ada3a438b091d5742b6628a964422a2323158153c718a795b44c9e88aaba579414b427203a8a89f18d5a4649412bc2bdc104e9150a5314af07922a54b620b98aa1a45c91323a6acaf6845a44f92d64525)
(k 8 18 0x2b28cac249c9b92f2364549491d22618a08f1bc73a9e25a4c81b52d1ce5388c8a922a5a90e2362ae8e97249447453d392ba13a948a7894aba4f52d0a193a29e8a84ea3215d2745cc991922552512506f4542b24e837a2a8c93b2a4712bc17249c5a8e24e44b53715d4f421404c95e9689d16a538ad1bac3a320af1574552f2724dd790b52ba26410a2a4a716a9693d1395e45105ed2d1923149c95e1524e8b51122b20ca5790e2e428e968890b93242e6578b9564514938ee389650b939d255442144e4448ad51c4c82649eaba9695913a28e4b45795225a648b504390a4b42ae4b4874742142552d06f24a548c92bc7114715e1ceac8b90de2d450c6292723a4a55d09287925a57821c791dc55cb916a4eca909910a648c228e4b45c9372724a41751d145410ae9292322a429e8ca2a28aa88b9a4a14e1524393215d1b42e89d09a5a8e2584a5)))
(k 1 0 0x0))
(k 1 0 0x0)))))))
(br 87
(br 101
(br 134
(br 113
(k 1 0 0x0)
(br 103
(k 7 14 0x14a9c83b8575734b42353d2144e4588da0852845511d25a318970792828c87108991a6149e82855d5444ed1912e90846919266276a18b68468ee89a2a0ce2da5393304109091a2a8ee0eec083b94a1431dd591130ee494c2852a764cc650309511624c939116b989d8a51395b4a098113b565190772825c83b92e09a2b61fc3b8c22728f8b1474a9)
(k 8 21 0x11f4fc9294116d0a94549495f44cbda8e28e1746488b24a3b91d2660a38f61dc648fe0fe408a503b8a19611522587b04b0ee47c534ec0ee9d97e1611664553b282204454775b49291a0ee3889e89d8d25449992905556c1929d8816041669d94a13b1022a8a1282b691f4641664f42daae94345463c97b0e9d8349022a48f8c627a2769689713b27aa388ca522049291f564378998999521429e95d25228690a3a28e2862722948a91a3b83b8b316a1792923e8994e2261594ec29d470a71bc64a2a4cc8f8b907b47459c8bab61426e88c92e2b8969252664e49497b0a6947032aba29ac4a2a5ccbda264a55908fa26af8a3aa22fc9e8184bf88fa7aa88ab87725aa18999529d85a85a86eaf2ac8a52665048ba322e40bc488a9474b1)))
(br 144
(br 113
(k 1 0 0x0)
(br 103
(k 8 18 0x23aa089d8276a191a13a988971ba5388984689d4c56b07f286a08ee216474992b60a722a1fc52ca391565ca890b1dc9395b49415f29c459516149782264e854b2e3ba4a4ec9395b14c8f82945048126416611c46aba14a2a9151225393f13b28a2648eaf210231849c814944ec9f15d01dca51553b14d494a09169e8468a3a7a11a3289e90211550c5753d12949c8b04caba308a3882151574af845a4e29844c9893251c6f02e8a1a8e3b84ca4e2624b8a391314c9cad612e11d2623b896882549271872ba4e493894a2614a8a91f2aa468bca7a3741844b84b95225445891284a758417b4ec8592f14a4c49934e1325e55714729a938a296b24ec384b4991bc254379551315342651508d29a22c2353b5ac51c8aa4e4f425a9daf229aa28dd1472624b94e2be50c8592f11361c49c374a587351d8b2b692830a4086f5141bc8d50519)
(br 78
(br 158
(k 8 19 0x504167294a6849d5f14713f3254336208ab989394333e60caf9671564fc48afa9885289752c770a547517050c97474474a50464a72943e94149c5042ce93a2e22edb9395341f4a2a7e22e15545ca70a70a195b45c5f0e24688bb2a2fc17e3888d16c4fc2689729a648229061f5310a68f6294bca76408dd02d21a5471dc1dca50c693855ca195b45c319194c48e93b4540b51a91a4a294e28a92a8e25ca091706e963296264a69152d232a4557351ca0a4e15d1452d492917282a38b4932d9811a18b49da951c408991a5a113e0f65e492afa17d14e40856c8f51c6ea6208120d1d07108322e11e349194544081a5171021e4850792640c525294b3)
(k 8 23 0x9884b8b98ce92e4b53128a374648ee2541ec1341254c4a2b16aa8ee5987304b8ee4ed970c915525ca1945584234598731425cc5aa2614b28e5149d99749cbf8a385387f0a907f17d49ccc8eea3a624e4a681523b9514945aa8a1929dae622ead81348d5848e8c287d0c582952f5f48d12f1e44c4c91dc5f545064b0a9d864a9a4754312713e5acb293b192474132b09525cd134545142a53115128a554a684e55f125046afa2a5552d222a64a8e57458d4d4c453597127192bf95727e08ba2abe95d28a29c45c7314758ccb95750c614b08950c21f4648834ec5551d1dd0b0a914e2049689547c42c4b82e6a695b42d452d23742d6a685cc4b88f12a50d1714d22e858b315561d470a75146e864a5a9884f97b47c49429a4b94e3748f94a0b351467464a622942952513e8aa3224a216a191911f04ba62a1825c41a6216c9da164748129610b4c515115544bf12716654529))
(br 83
(br 140
(k 7 19 0x49c5cc98a7a5045e53b2266348524a5142e64f53114756d2d08d53417d2153128a8589ea3e0a191f5348d04a91a2649ea6211a9d85d14d49447c9da5a11a8985fa8a308294b31852348b846a9a5a8598a526228e9e8a904d535150458929668a84c46925a514554c692542c6114d282494a2ab614a24aa692d116a8831a3e368dd)
(k 8 19 0x9394515d08a91a4b46e89151c294954c4455131131472624ec9ca4e5ecaf8a385354457d552b6b082694d2ba5149687d50c4c43e94542c29a51c96a6251414d1349763425461025ab2a62a38de28abc850c8d09391a1ec2e91d2a4378be8469852c21eca906f4741224694a98a2a2d60532354711622a5289544c0fa4c8a50911252aa5482094a468574a68911529894b2824b46f5441b40826148d454c91ba3b8a69154a413222e0824c91a28e5090a08b94a388a107f0de4696a026458450b518c1162d451c4b0e21bc2657d2cc338450c63081172344b88b2cd810611a4988a51321f4c90712442944c499093a2e4746e922124244611dc21415b23485294a287f08d154969410ae86925a1753132456c4c8c2036509029e80c69e90214a4c4368535ec4aa3e2162164ec8e9020a510226531276468408c6544bf))
(k 6 17 0xca1523397b17e57c9e8954fd4713e0a94545a94749c494b30c922c27c19245a2a51c5f8ae08d51c648ee4a425448859a4e24a9893b23a27aab84796a1f50b)))))
(br 139
(br 98
(k 8 22 0x2a245410d3f16292895102214549612820854a492a5a0a8a4a5ed732ae4b49f90b29a9c89c89ea2a27a969162721932cd3d1395351911550d4f25e4cc4e4bb8dd09d064aa24948d07729422cb14542cd411254b494813aa68d24b4998a54643749f49c0954b46d147464ba93327a08112a49441a724e8a78272a6afa55519266548b99652b6ae8aa92d1ba2a48505f1525b4be83130a4cc9e95d544664ae836b422c4c48b68a7aba64812cc18c49471a4558ee11a51cb329e27d850c90c95753d042842c430a529c911dc9995b0712cc2349f162b88d59930b98ee2d81dca7922b8933144548ada5a8a832412246a2a01d1dc9d5744a84888a94a6204f87a144911022542cc1bca52a445494813e2457d1bd39214214144a92ac204204a52742b698a5a3751d)
(br 88
(k 7 19 0x4e4ab93f296554ad95d11927e4545442168a8c61028c93f1152a4a6a4a0e296a9e22a10a116495511020c6529925544952d2c24e4a084fa520a54f4b50b514a8c89c9ba93894894a4e5c88a8a914f192494a896526650440955574a686749d4640becc8452ba25454927093a4a8aa5a2ba1152744899254496a7a09d15620d5d0c9545291ba9884e51913153c42d251274f414a9c852aba17e2a48150d1d)
(br 83
(k 8 20 0x27a534a08911194a4a1853c910a7a7ac48c4a324a42a5410d0ad2152859191154a4a08a229eaaa4a09eafa49448a9e584b29412a23668a88594d4a44f52d4e4979331890a5a7a59ca88b894715d5857313d53d152d622aa69330a88a94544aa860a1144a88dd4e442d5513d504614b485289d2a22d53d1475344f53346430a5991929a9484656b0814f4bda5a93828e13a3bb122fc11a4c90a0e664c510770aa649334542948b1150da96881040a5a04d12f274ad88f2053d2a28c84e92a03248589d10418d93454458ee204ad88f25a2549107b0de2e20deb696125a53418c9d2344081448d2da8c88c9ba5482fc9d2322a2a385fa5a1732b640a7a4cd55064a2a545294c44a4548464972824e95b1395a4968288974544653305292e2848aa7a3744b4a190b2fd1d)
(k 8 19 0x2a2584a6aba282a19191734e42f69ca8e252284b0a2a27a96a9e4bc9984f5611732ceb8885a4a2e2122929431152a4598b9a5a27d512821475c4a08a94e42baa590b4a4998998a8a7a8ca4e1520ae88d50ca38ee56c5745599953d2527e5d4272bea9a4f4494152929731b55103708304c8963b89f10c1dc730528730735a47702fd0b5ccb395729e56d9313e1e81041044b27a4689f0a91740d24694a2a25f8b60a3a7a3b86d03ba8ece8b334a132216b883916611a54afa148a3818a160d2489928a82349ea4e57cbd88a8c956cc1a5a22a51c5285f1926149e8bf0612053303250b1dca39150770b24cca391a11a42cb32824644aa529884b91917d18453c85885a862724b5194c42869897e5045089f9432324cc9e84287d13e9c92d2051d))))
(k 8 23 0x11a4f81b44690b33d1525c4091d24a12e24a4746512d28a47c89ac238ca795216125c51c92a7a50433c3f8ca53cb3139028eb993253c3788b18a42c55ca39668aa6250427c2a485a2a5051d11d5541324749c99e12e858b31154b5430b29152a4a08811ab2968985988617733c4b915102cb818a33d312825488ab2e2fd470c911519e5488104c9522ad4717e2265dd970898ba20464b0e50c7f0b989929e54881116254a19629282cc2352923a4c84f89728e376ae8a390292847492afa51c648fa04c966679169e8ee18a0dea081fc59cc51bd1d0731c68a84e83b83b99e56c2983295165c8f94f2a429e195670cf1dc950c50612343f93e15233c97494262549471674749492527a9981c4468318dd1566294127c4083c89d254af90b1f413a5996a33a7e15c53927))))
(br 113
(k 1 0 0x0)
(br 115
(k 8 18 0x4f88b856c832a429c8f3142c50d24208c8b3a62434a70972e4a918a27e5885f01c4a094ead8c52742a451d3112a5dc9f87f4844c4ada9e152262a790d2a60da9091e5e88b81168b9225399211d2725e96725a22c22d210a7434cf08d24e08d49452d2708d16ccf1272728c8a904faba24c4754b31459c6289322c152a58c525a22c6783da320de2a44988f0be18c438833365ecad8a38f6a88a584e9212353d29c53c9284c97a45d0b2cc46427456d5321a0f69099e2c45585e98a22d13)
(br 103
(br 89
(br 146
(k 7 14 0x15b1512ca2ee858ee1e8a289fa6230897a3249c46c5445cd912822e2b2aa60a88f6a98b2a96575672a457493a7a145544c59653024c4b88a5aba8a8548b9a3656d0d04ea7a24e8ca5a0348c2899772865144e91514749c5288aa7a13a2868a86d61521)
(br 160
(k 7 17 0x2269792d2ce50c9e93b24e4c44f51d0a3a8a4e5190438af8de8994324e4f52109e91951c23a2b49eb02a993b1394343910d11b2f652c86a8e498465471194349e88b2624088c94314349c988af824d6559c9488723649d130aa98144c9892d51da108cab65549c893913272594b689ca9a208a197224e9e95d27e172868209134b44355926225a4ecbc9274757d)
(k 8 18 0x1292e621a44c25a4ed191434c49490d10aad893ace5cc7b090846aa224e50a862045453118b59c8b045a865cc3792742c27a5548a92d27e564a191359459c7712d226c888e8a39434844857722a59c4707927c4ec54c8eaaa4a49e9973165fc13b4847b2c642ca5a8610a184bd09c94354c9692f03db2e9d88e94d25a2057b051c7b4ed7144c1291ed4b59ca70408d0a42539290a905d4843c853ae62f5192fe4fc5ed6722c2c2899390a91025455b22a1c428eada4222d0d5e42a24f45157f2ca152ad8a18994c5211214e4968949434742629089093b31651c85a865cc2864594754d1508b12155c8e8472b603b8c25493d21c2c29da8e868a99610a2a7a24e14a9d851c9c8ee4182953b24e508298de28e96a8627ab38dd4844549091d13d56c8da1a2ca56c9e850a52b994e0472ca328a391b02356d2be316a18f6539670a916c7744d5d)))
(br 137
(k 8 18 0x9fab620c4f81dd4722a4649485488c97aad9270a75ec7b12a1474fca9a7607751c2641523194e11a2968c83b85d2721cca9286a3853a761021dcb39295ec0de5384c8ee20c5c97a14e4389f1ec52d27077056a324ed4713b65caf850492a322325e83d8772a56724e2da421320ee4942856d0b197b4848aabe3d8968b614351c7f0284a72421fc7b24a24c25421cad14e24a508a654a1a24209d54d191532b49482f411d4754c4ab4e0ad51c870afa42ae89f1854fc51d0d0272548ee2b40f629ca948494919146a389365d1b)
(br 143
(k 7 14 0x27420c3d9394949691d2ce0c21f41724c94124a3b84192a42c474bd1469f8ae941141464b896b2ce538a284b4991dc12a3b8aeab65683ba4a0ee0ee4683b8f212c1ec5b1265c84a846c9517cad85b0c6494498a628415aa293120c46c54d0b24e05142c7715b58cb58535a34c451c46a76276bd8adace53a4215203d8ee4c93903baeea0852a6630e32661d7b29d3b0568772a4285194750d)
(br 83
(br 185
(k 5 10 0x22d434944ec4647b23628c9e8ada4a22d53153116b3885)
(br 134
(k 5 11 0x1213062764c9631720c625a8613950c9d87b5644651d00c22c4a94749d8f64f44292d56c4751b)
(k 8 21 0x1524742b52d2b64f413b20c0ed4306f2763d88b08b59c545274649e837a3aa989e90a07712c2a6ad89e8a0a8656cab89ea62a584180ed4323493a7628a025b1ea28a2aae54d4b2760a111a9d83dace0f69387622a0ee9d93d4c5192040ee4b89510a03b5ec5942321dab6aa850c5d102318f606f0ec319260e6b58a1a7654861c1dc8314b2ae604b192f2623997b14368c8124e14b14b0c6a1902cb80e6c798150c9d9272f6c5865d3115350cb191d5fc1ec18c8e93b50c1cc7711a284a9146858cb93d1652ae5ec98a328d88e82354317d46c858378da594ad1410eeb383195d06e9e89383d88d2160c53d2360ad56cb5a62aa852c7725e54c8d95b24e9285489d28660428c1b44ea962868591b51427454a761431ed27464bd08aa8611a1455351508112a3089da165e51905091508d5ad4310b22a2346ea623b96525224e0ba2f42942a87121446a864653d22d21)))
(k 6 14 0x858388630a64648b12150418d330bd1f4464969570cbaba5ac9893b4844ed4113e3b8a0899ace8682f48694155c3db0e17a25c8698711c59c4f90e0ee4ed47)))))
(br 95
(br 94
(k 8 16 0x24c9d08550ca28a1a3e1022725156942c0e699a5a0a215129ca089fa3e2041c4b10f204991a23c6d3152d21622e4fc18c5b0469562f81ea1627ea583690b296a682d91b2164b81e8a38c25445450b06325cac96608d25c932752509714e10a8b8930810e222e589312744c445c855ec29c5881b8a745c4ca5a10a2c4282a28b12624e49d126b384289d5c51915121623642c3da321662c449859aba2baa693f53c55d3b2d447c374a70dd2c50d1192765144c4a195322e0f6514989020aaa322d698a964ed4713b28e3751b29c28a3d95d1a32a64fcd2a7625d1f04b10a13a3082588512508325c9d4c409627a274811471ed3102748314698a9a5a4a708114551d631452e420c29c7b0aea7a40a7610a2724ea3a0610bbb4e4b8c61ec59859a8e2d49342d21)
(br 134
(k 7 18 0x2d48f85a94e24d4f12211a968b92422820f69494727a50c4a5631295649992f14f1668c8469152b25c92152c2d89ea3a16210e1fc2a29fa8e3684196603b1b44a4b315715c9307f28e1068f8ee27214214224cb30852946053f484ed09101da32232368c78ee0eea894345464c5a8428b51eca51ba53a7607716229d5112625c59859a328d82c453c9c9da3b921126244ab)
(br 89
(k 8 14 0x1252624751714f2d44f53b23203719214f0da2294a14a9c92145c28ea78870834ecb542c1534654711b234a185a8fe10a54411a9e92e50c45c5b1190b68a82585b19d5b1210fe1dc9fa762422ca031ababb8ee25c59490a4a4c829e33a8e5a8455311652525556d23248405251d312869284c98f24250c9ca3a8ba164e896856c811172349d11d2144951509d12c22e25a964ec0a7a72274370c21394c4a5ac208f0dd1d45ca2a166283f93911d11d4e421d4542c4fc9714f14f42d4b09d1322d81ec418874b41852123a65c9c9574eced094a7612e4f42164b96a0ad96a8592921c8e843a6213aa089d9193b52104b97b14521cb1a4221651d4b0f646d2529e11b11a50c2592e21ca787b59c93)
(br 139
(k 8 21 0x2d902a1a7210290a1625aad80fead91916c73474a784f4929212724b446a2a2c44544cd2d2f652c9c9da1021622e4388a1454155474812664284c8c24a4215512422d4a71ec574a78c546c0c21ec3f92246423241a5a34290873039a421069c88da5a2149d0b897d2da234968a71ec6284e8e68aa620452049083188c902a582054f42c1029291958c3b4b90ed16c53c53d0b4c442d1b28c5848e95610b1561ec30692a7e1294942ad3d27266cc595745424a4ea3613a8c83b47b2364552d53c4189688c9624a410ca7a2a25a2985710b12c4b45b18a1fc10a3d8c6274518730851622ce50c9d25a5584e4ab25ab58ae92529e8da6208594329c3085b2ce0dd51c7b156989291392861068a967156374a593a3b52112912f27a4c5150a193145454ca195d214314790a755d3908318a28c9110b22aa7841841a961cc8d8419564e92d47477)
(k 8 19 0x5149490a0ab4a4a193a25c085475394f42964e94f4943244e89723a295190545251431ec4953927ea299b3162ac9495b2322864cc61d8b27e66c9c9732ae272ad855a5214ea5a9e29e1629ca3a8a84b885a2a5a88e8544208da9d8ac91d0a10a129c4bab65147b13b29e4558b08aaba55a5a1454fc9694d28214e1653d2ae14aa5853a8e0b20b252ca50be55c9fa7621627e9d8ee2722951904282596aa18a299247450c991b427285a4a0994f44f439828eada2a92a86276bd94114b2f2504a997b2d64bc4f4a3a7627a54c399470d38d3a5e2349c9472a68a81cd452724c53d0914744b50c5151b29c5acad8ad89914a4ecb59634644ecb9262262bd92547c2a63d82747d0a51720ee8d8a28f631e5189329c28caea3a9c89914b1462393f13f2622d6aa84ea4abda1628a4744ed4d22a25c9f84ec732964e53d09d494ed2044fc1e5452ad21)))))
(br 89
(br 98
(br 139
(k 8 20 0x28214a8e92708cac21e49d28e1153225955b0f21029c8b3a4e2d8948604ab92f24eaf9711314f4a99291915845854b1311c5150711e48b0a3a7215b1e51510e5484e9391191162d8af831a9649d15045a2a4e59b544192a788cab666c8e89f4b454424aa7a5a2149793910227e2b6a7a62272948505394751b0b884953953c2c250d7329a53cae9570a5152c0a3a5d4812521161524189291a15d4e4a390a119275750aa94d24a9cb023253116524a3884e57108105d15a274311524e45cd4f4c44e4234a7a62308a7971322534714550b)
(k 8 17 0x494a3a7229c47456c61c859471029293a13142c851daae84c4854a48c8ae82753f0f23084093f2a24284c4a0aba5ea5a1254fca39570ee29c8c95207749411e45a9e8a88e8a7a165049da4e08e93a5e9391522b69face0de147544b8a4a28e76983063063504544454a8a32a586056756cb094e03789627a42a962184a48a82043b29e32452a3234e8e896a362529394e16d3b11510217a2141a48d14a53916272474272a295731e4fc28a8ca7614f465810ed46c5a5272042a4938a224a3892942d53))
(br 118
(k 7 17 0x11b11a11a4c8c25c412644c8d96322e34814c690694649f8650a24e4264ab8c29da425040d24b53b14a508b92d4284a911309d91a2b45a9391a426442a9e13b4841ec36882242348ad10a285812da2e41b55912d514c904c92d1844294515220c4e91512e47481)
(br 83
(br 94
(k 8 19 0x1fc5313124a0a6a791a10a869270391551392963d83d86e44c9d1412428d838927296a888694f4ed1904692d1ec1c50d26208d1ed211191ba9d8ee22e574a88a893a51454d2d0c20630fe3089906e8c24691b2b659422ca18dd21456ca0a320baa892711d262bda4217224223c9d4942150d1190851c41a48d2d53d117030ae62622ba9d842a2e22e93a7a10626246a329084e4614744f5251191b411aad83ba4a28e8c91d15d0824644645f5554845748bab6408bea864e8a892553c54456d212d50b)
(br 100
(k 8 19 0x5517242c610e20552364f45349696521a44d81172908a09214a498818493931484b294f2724a551216468308155474848593d26412d21a2aa764949e852c4353b2162aa9e44c154450811342768684653b0c2494810e214f5c46d1435448b88691927a908a7a4e1025c44652144c48531234242204434a11549e8a78da5c853c868da2a6276968a7aba45c2848ca1a2a9328a834e3691711643422c8594206d1342850d4842843d4542493d2942341511c48d4644549daba276a7893a2e25aa08969435840d20fe1ed3b14a2e4a791a0c4288a89411c53d0b682918423471434b5)
(br 92
(k 8 17 0x1392a22a8b52621532346d1431312268a84c4810614753d2142a69e9472624e55d11524e1b48990b4a454ca79132a41512a45aae62a622e8aa9e11545d3d4944f422c9ea8623650c9293953c544a795286828aa1a4e5e4898b3a52454ad889abe2a452d5714329622c899150964a4116bdaae3b844d5f46c2ae9ea161431dc2353d4ec2a257d2504b5ec9d91b2b62764750b11523a23a268c283aa1826882262b08468af89daba428a296a2aaa889d94550c495274f449d295cd21)
(k 8 17 0x4e84945154414a3753d13a2164681653d4ec2740b1451ba8c9134840a1a8e42c4f46e8a35753b14d2ba4f54b14546c89a422085445f06d1342c8a590b2b690a2e0851850d04844854729eb995928222a868a642c9481ec51c8d08513b45421d2707b57ca514b24e46c6f484a789392145c8689390b4a4545590555053d14525a21a8a8435516041b5671252a249d710535732b65053b28a44d211512428ba3238886824e42c4d2940e45f0c210b1842d1ec208550a51442163d8410aa2e85648b14a14a418971a42946307f0c62141547121604e8a851c550551c431a7a10428642d1523211909d0d564214a521c0f6464434532144b88312721c21c411bca1))))
(br 78
(k 7 12 0x9ca322b651445c514994853d05cd471dc1e54f12624e5441a5212825653d4942ba909274b44f40ee85a62484a0a3a06f19c51d170a38a791956d1712719c19d7b1ec20c9714525223233a362324f4a789eaba50ca9a7608f29e03a494a1ae2388a8a3224e28ea2a4224e568a142cb5)
(k 8 18 0x49c1c51733651c21d5b2762760ce1921ec11d210ed4714755c938a38938f6a58242df90e458348a514f22d172d4234458b60b51734c51723247424aae91715a5848c945028e9ea4a50cbf8a394324e9dae62b4b512a4c428a19c4396a4c48bab64752112902694a8b8989290b54948c9925144a8a953c24e4eca794520451cb5098a2e8c91d2f50b02348c8a39251168a8c2046ae28a8e217240a1a2a44b92713142c24a478a5afe172ad89e8ae898a4a2969397a08d494c942c2fe858928c39430ad5150b12e58c4f45ca4e375730be025a7646c8712e14b42c4694351d5b2d41729385153d56d2918710e4a44a52744ca0a420b517327a9292723a22c4f52911566d210bba4ebd91b59c93)))))
(br 100
(k 7 21 0x274538da52c49c972162ee14ea28a2a9a2e41b53b06d44c8b03e8b91b44bab60b615a458a0a3642c9310d13f53c9095b042a8e8984e43d09f88727a14d3b31661c6114756c8987323c484a888f59c27447a4e11e484a2ad20a65149709fa522764f4a294f24e9c9722ba1271e43e893a8a0ee4e89f95b25d2113b434ad12112d14254425c899694849493a538f627e22ca795b12e5142c886972314ab)
(k 8 20 0xf21020f2b98532aa4b86d28228453c0c23d846a7e574911429482ac875440c23c8a115b25ca929a08f8f625ca923a12e9493d11d5a42ac1e47b0da29e4684745325d394344a4a28a5ad20f2a895b27e58452c9f8c095642ca1a9e24e8e856ca1b0299899a722b22aca596311644d0d14527249c5ccb0ab28fa2a24e08b1192842c88327e1942445091e528a292e12e49cad10b14e36a424cc48541047927485390459470991b443a7e29c08529d3b13323ca512e8684cd0b1162728c845a4e2424cd5b23e11e55a2a13f1b48a8a14b4b514f2521275142d2a8a4a204b08b11254f4a527214f4e45f10a29e968328968be29449ab6156214528419524b51d03b94f4945152d534c5))))))))
(br 113
(k 1 0 0x0)
(br 101
(br 92
(k 5 14 0x4a49b91f49c49d0b08d2a43791324d2122e1d4868bf)
(br 137
(k 6 14 0x28e24e2c4928ca4dcb989d0a38a38ca5497b14549d1512553c4948914d4648f10d4a4129294d12322322cd210d14344344592948c51c5990d454a7)
(k 8 22 0x8691908f2a48b8b3054a3253814e4a4484d129e4b523045a2e8a8932445989297a938488de27a2349714708a93329c9f90d244378971a22f47d10d22e5f84ec9096623417b13ab89190ae93a90923344498499669381cd272164844584c92645567068966a389e87b018d5f4f49b89e50c9283392623415528a909291121cc4f11a2525749184f48528a2743d88d2fa9094f19c19c39a4a68815f1552113b574978909234953d1194a43688c9294cc8a9165381126895d5146f068a4213a48c14e4589d21690a4e4b88c89490b13cbf1212763453f08582349319c3c88b4845889da7e5489e822d190b9a325394f08c91e9491515f2424548584594e2652508aa4a36845a860e61ac4592e1625485389d11659a4e2fd1713b17e2320ce22d5f0da2662584591a53897434a5)))
(br 89
(br 94
(k 1 1 0x11b)
(br 150
(k 6 18 0x58429a54cb284494229ea095b2ae112464a71a221a4652908d4dd1328a5449e947045853a76a993d0448da3444ca521fc4991749c87)
(br 80
(k 7 24 0xa388713b22a46c9192f24a4e49b92713a116538551274a513010a9d92510e13b2c618c498ce46c4d03dabe458554f4898dd0af833a3242c850c61545d07f13d2150d0d113b4348913d1c4a713d05d0d65383d92627a8d93e0fe5f89f81ea767694a08a90e4344491910d44ca717e51822c4e86b3169395b29646c9708a8a69410a522a9d913484ae8418ba2ea94824d4f434a706b1264b84f4868ce4f89193b3b4b9)
(br 73
(k 7 17 0x8684a487054a1a5c8c2029ca511e19c4fa761fc42d2707694a8984225ca28185271321da4a513079294871452760422862361857357c4c810a162989e85e24e515570dd194b90ed14e19c85849c9d21608d1a4a70671371a4ed0b294e27676a26528971730794ec4b91b13b10c434672e441484544a0844c3493d15a1e48710b264af8104a713e21c4788b0ca08508e3487b13e23c328b22fc29cc91271fc3c94a0ba49cb948431)
(k 8 20 0xda5284f0c24e45c9da45493844929153464288234a50870ce29827a4694a1b44ea3227a5c88ca263752102987122c418611461fc4388943424e9e81fc4594a116ae8612364699d08ca4eb690d14544cd129c3b49489d07b19c4397e0a1a7a5645491911a53c4f50d29c09722c359472ba5387f49c2e42524553d49d0b12110d3451310d2244f4ed01169390e4544690d29c038a1a298469274f4a72e43f868a2612102791914719d21116145730aaa321345c409e2ca429e9a228a5d49c9152baac81c55f00e8694e28c9f94a0fe119236a99710a88c0afa9ea4227a9394e4fc0e23446b2fd0b10d17e4482329e848c716049f88928a5289fae24e4a09da9d8898d127a2420c4a425c4a71da4fc3c9394f4a79591210713b40827689a544b68d11baa28890d12ba5152922a44ca559485)))))
(k 8 18 0x43451c214498498498d636849836a1a398a329451c3897a0338da8690e0e64f82588314668a760a513710e6885293e50c29c8d4ec8b8bd1ec2348688f8fe45c5ea3608f88fa864649f09e93b23e27519129484929a21214ec8f93909ea32949251a4a50b124c9688c97aa283683891f0932349f22e5c84a4a2aa2274a189f0932e4910bb8d129a4fd3b14227e28c7b13b24c4a54f24a45428690a8a2448b8bd42c16268842cd11ec2f41a258a529f84b8d61472c43d92945c5185457724ce1))))))
(br 138
(br 90
(br 107
(k 7 21 0x13e0fe5087509e13a48c9108918c46c54404d4b47515a5096609748c91056966898aca3e1424a50b05095146c2354b2c2538a88d6a48a489116410b2849f85ca4e5984eac21661084d9224583f8a219609d245912922923a8a4ac20fa11657c9d0ea27c579492852b02cd2b1715242348b1c46d06d2563084287f0b6588db)
(br 139
(k 8 22 0xd206314e598bf2bd2d0af04c8c32cc398820cbada29d350b15ac3786b1a465a960b12bc87057a5a4d896b0217e3e85f922061a9638c4da1609b0be4b8096a6aa78fe5995e38c2c41f42253530cbf14b3b4b5a1a36d630bf23e38c236578524209392cc1c45885993d2850d196a5a9e5282ae5384297e0ed544af14b64432c912c2a78a7b021862fc6daee25cb914b1164342164356330c2bcb93241bc1a46192d324a58af053cc90508d206914f242a5a7a5788729c9585cd4b13621c25e5395e4ac9742c9696650c658db13e93871838d4911e3b4a714627c9e8cb05196646c719270fe2ac65a9e2c21c69394a918e1)
(br 143
(k 8 21 0x4f88c94f11a578a315c4d8a50af2e42bc30cbf25c4653b1c211b2bc958579861b44d8cb17627d2704b9c648c8c8cb2a4a388714e1a72be30c8d8a90da186558bb0564b99532ed2715e2844183095a14229a93aee4f81a4bb1c25385d9969685385d93e918c944c2768ca422362261765389712b2fc1129a8910de51c549869686194a14e9185d85f91b564898c315e5c815f2c418458a8e3697e21c2eca912327d3b06d32409f21c20c1b45790e5f8588a11965385f91b51d3b12e09f25c54825ca146ca393317661a32868db)
(br 95
(k 8 22 0xafa765792d3029f96d2c648c4d8a710e4cca38c30a38b3abe25cab9773029f96914f4b44fc9dac61868c92b07f48d0d09d84ecb6abe86a8e25c5396910e26a8c857d3b2322a2284c358c48a16076a1a3389faae25c53825636aa224450a8e27621d0b1b65c80c65795127e2c44893d272859292ae4ec9292d0a7a1a8d8ad8ed4ac25ca3a46ac82164babe2162b97d2e621c539472d24aca591929ea2861857aae51c4b88708715e51c2bc9709355cb312227e2bc9b15f2e44f8db0730af88da3252896a7e2e53b0a127661814f46457ca72c46d0f2136b08a116d1065989117230c6d95e0874ec8c9212ec03a942599862bc6d86d1224ba1a978e1)
(br 145
(k 6 21 0xc7891242274429c62a2968a129c50ca916628c65a4e23c4f94721a4fc0cb0e322c3989097636d2733210c4e85da5a29210cb392f21a1cc6da8e538a327e898e1)
(br 147
(br 109
(k 1 0 0x0)
(br 79
(k 5 12 0x2c22922c4850b61664982094228c4c833893050966604b592b122969192bd130ed0d66193b)
(br 87
(k 8 24 0x1720a12b424cc0a5a28a28a922da8c88c9812c230895a42276464d096d2924b4529593025c52516d14b1532454902ca5a929215a446431e4d48c8a12922d98b08da96959c626cc087b09aa424bc2b46f10e242be8710e36bc5891629638c95ad214b3b42ae1fd4b2d246ce330c52ccb15d17d14b55d21121604b48438528872923f94259827e378a7284488b14b41212e4569c629c3d89b16260465813a5acd80fe51494b1e69c5889a9264ad4b0934b4a392f5cd1301eca12cc4ac24450a9226a4c8a5136136929c61c6538ac8a52268c8930c0966908b157c08c926a689d484589920a70c22b457c9ea420a71421842856d1725153d1510ca074a794d1c427a90a4aa596626c2cca49712e653c2b4a138c15a23c2b4b30a1242238a752cc08b144c22d2b0a732d0b)
(k 7 19 0x11308589d10a3491911244cb3152121324e30b32924cc4841bce33243854b0b36acb1871a36292398a324c0a54f44e92f52c708e3284a7059a32438c3022c4d837848aa234861142464e31665396116238461a5a14b44c166968599922a68c93f61c2d9960b3119276428709c614a508708338e64994e16c52c1668c94b2561e4a893f11c2d99630c8f0b313538c5485b0e3216274518bb24c29ca10e11369692b18632c97))))
(br 75
(k 4 7 0x17210b2bd2f2324b4618e1)
(br 79
(k 5 16 0x2bd131570e312b0b30e22b4418b943489aae36c6195e9788c92f21c5d844d2d1369f8a7)
(br 43
(k 6 20 0x29e4cc8d868ca89812c2a78a111958c908e30a721a12671a762766582cd4f3246da5e0ab9c697a5a57825ea58db2565789b10e4ec8ca8a15e3253f04795e29e52443a6650c9f92b25a618e1)
(k 8 26 0x24213f23657a961369992b14b2262bc9f98632c2962961325846744d351191622445ca7250c9588c94f28a99a8e29615e9a94e0a9aae33a5a0909862e533042d6316d44d4718750caf1354fc9591b21c050a1a5992b0e2166a29132bc4487d1222ac5c864936136618db0af25a0909262345091313a5793f25a598db51c0b90da578ce36c370c312645829e859864fc498b90b31924ac8c90b0c321624c58a265789b09d9134649f92d32c5590e09590e26ca395e15e618db5dc1c64ec998ab4646d8cb1332364fd4759c1365749e8166968c95750d16f296b994715a36caf08695e4b4284e346c1b65797215ea285991b2be142585192c62ad1329c10d28e584c39672425988b28a2be898e31865791e2ed2f))))))))))
(br 103
(k 7 16 0xa1844c585351134843e8f20cb47ca786f2da56461a1a8c86190b29e57449d532ae47d5f2924fc12729e1f5191723c94927ea58408974b421c11913658a765844648124229eb48494b14b50d28a13a9884d91908742cb3122474bf)
(br 95
(br 143
(k 7 17 0x25a06a8c848c8ca9e28abc92559c3844faae24a2649713b13e3b89daba1f49994714e13b2b25c9430fe1028c92d0408999222a2928b953cb9899a765783c85385ec814ecb08b14645c8c91225cca543414eaf8629310afaf6928910e61bc7723a2e448c57a6a21cdb0afa764c4ab93f2c643521)
(k 8 22 0x574a72321b6bc818a6da7692933062a7648ca191920429c9f1252cc9a9210b342c42d4f056a3250c488552365cd0d1250a716350ca59251194ed0d10d2969a8a59576dc13b4650d26a584588712e6244aface086902a78992cc4cd210a70a5919204b08b12428689dab22329aa16216485450a8a764d4db2bc26a434632a20c62445152142c27c9e8e25c8302968b92e246432c5c92512225cb12465850d2425149b0af859a964e85dd4b574ca91b30e53cab89f4c452d1d092a7629e578cb14f4742450d13b10a734c38af0772163855f10d32c29e3b8970de4947094752c7907090d23a3c8850791f442d4f14f10d494656442b2868b2a164944c491a7625e2968595ebe852c6d9324849784c90d49453c4c89b28a9182ce6dabe32d333242bc978e14b53f))
(br 143
(k 7 17 0x4e4c92a23849885ecab146186ab8cb13626a538558de49c9f16313e384974b4908618e124e4842944ba1a8c84d8b91322945892106f119434464471e4434494c95cc6051310d2321f489956226af853886a32324972bc324b19511524d42ae558a727c29c8f08eaae67ca292e0c94349d94523a091325135ec435330a295653d3f48c29c1121dd5f324db)
(k 8 18 0x14b38c8995629c4844cc9287d16ca795f14f52c618478e32ac4846f14e25d1910b036a169a9530ba1668992d12227452c2264886e4ec3c9430a19365c91908cae25a4d08b926458a1a14b49499919119435213241210ad204af2f659c494a78cb54c29e5791e1951912d29212d11c6d06d25a8993b09127444d211960815b4c389124a2749695e2ce4f41b41043f8a485a5315746d13d484af2cc59c9d27e0da14b2ccaf4d50b3242266494f25e63cc284086f5ec325672324d42892148c29229296abe2cc57d9f0968e24cc2448f0fec7896a6a32c908af0af42c2cd2f12d4fc9709095e548db49c1534bca79350b34351925a24e4b897a7e48c9f)))))
(br 115
(k 7 20 0x54429c9b2443c8711621f50d0a8a1a969310a891226ca390d0ee26a8f85ad5129c4d5332a4a282a2ae8a92fa2d25693d4d48687d24a4cd3f135152434628a722c0da26c869525e89692a2742a25292327e9088695b10d26eb48bd26a2424b923262275190ae85393f1fcaf82f0de21a2fa6e5cc4d89a853aba1528685e9324951f0912fd0b)
(br 103
(k 6 19 0x4640b94849689d1dc439272329b95b13621609a8a2acaa395525e4b451cd144c8f94f181226b882f54754c1f4578b312e868b792949d191e425d23042a6e0852c4a8a1a2744883690b0ee2cd2110b3444655713e5f8dd)
(br 95
(k 8 20 0x13d21a18a8e88e90d2445c93509321a0f64c51d17285890a329b813542d454dc4dd391a226e4e8b5242348af0b4a76077216a48db21a131276594774e49109a10b0ee5149ba929084750b27427aa49212d44ec4347755c294859311c212142d1d09b1724d44dc90a162ba8ea1a4281fc86aae51c9a8a3a1657a7e4b4252a487712d2ca4f95526215e4b44ea320ee27d5327e4840ee4e8970dd1c44895f1674e4909b6242475371312524dc4851942c47485957276484d113b13f0b34ed0b2422d24ec96a324d48ea1a97815b2d4e125a2daa288526210e488a74d425c9987728e54c6e95d28a4b427d3f14e27525242272858225252b6689370af27630a2d4ac8b11225cc9f8b92950d0dd09d2429887136d1f)
(br 143
(k 8 22 0x558a51a28c8910de8581ed0b17325c448489a24d49e890a32648a92824b424225a928db4c454a2625a504649351521bc8ca1a21a36cb51410c954c2ad1312d5cc1ed5f14a4dc1d890a324c423286acead84d83b92d12e488968970c3ada9a9272ba2529eb1a0bd4d55f16325a252b395b1295dc4b5272bea285a92d0db5dcc3a8229c51957242282514908a096d14e9a8a087d2ac3849d2ba26a96a260bba5a29cc316a16a5c89b2762950d052a1a0973844d9872aead8a726249d1915727e1212acd127a1e49695b14a15b4d4970a721a2e4b51714ec17d194dc9f09e87910d27e344b509b9c25588c90d4b42ac90a624f89b99213d0fa4f93f17a4844dca08c916a464a3a1a26c9713d232858db1fc090ab686a324fc98817d0d1725594503fa828989093117a4350b057d0b2046d992578dd)
(k 7 21 0x21653c86a32226232869211b66482cd0d296375471560908852ccc929e1dc55a7e2767195e4dc14f2be5dcb496a4c4514af12e59c9b87742c29d1d09ca163c8a59292e6324325570ee2bc3c93744c969231250b5192a28969452bc51d5527a8c84b93e37527))))))))))))))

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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H2_R1.H1 := by
  intro c p hlo hhi w0 hr hb hs h3 h16
  have h1 : 107 ≤ p := hlo
  have h2 : p ≤ 107 := hhi
  have hc : p = 106 + 1 := by omega
  subst hc
  exact one_case (by decide) closed106 (fact_or (redAt hr) (redAt w0)) (blueAt hb) hs h3 h16

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H2_R1.H1 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H2_R1_H1.result
