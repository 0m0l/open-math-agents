import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R2.H4.R1.H2.R1.H1`: the innermost unequal reflection pair
is p = 104, the pairs inside p are folded, and 1 more cell(s) are fixed.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
The reflection step (`foldM`) reverses every lane.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H2_R1_H1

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
theorem closed103 : ClosedState 104 238 ((Nat.lor (Nat.shiftLeft 1 103) (Nat.shiftLeft 1 113)), (Nat.shiftLeft 1 134)) :=
(br 117
(br 94
(br 138
(br 104
(k 4 7 0x1928da6e20c4bd3d13d252be89f)
(br 98
(k 6 10 0x5192722e29e9589792b07d2829387722e05c99297a6e8d826d172dc4ac619412924f49994f03e93b28c13a3e49c83)
(br 92
(k 7 19 0x15547c9b85544dda706226e658732fe2f264a5e11626c53a862782bd5561449d610aa89e9e80fa22d1f19646c4f27c49d2b29223e2ae3384ca5646c4ac371331da3b8bd95145c938a196e1962dc26d1b22e27cc925427c4bcb393b2424dc2d86f55441830d572869583788345c4bc24d3746c938b708b3246b0a713a13a22c990c611665848888aaa3b4a91272dcbf)
(k 8 21 0x2222229782bc4da2229c5494529aa8828d1f50c9385b9171372640feaf81fc995452b08e9322d51f0a316ea1851818d432d4c913b0a315e9b83fa562dc2dd4311f2862dc76b224888f89391756449c45d2b1acd4835b0251445d370df24e4ac99a86106236649431272869585224eb9a9223e4cc359732569e92a02fc5d11615491136274249850c95d4525112c24f43c8a7254474991372a43889a2aa28c9b8990a932c4689b12b4cc5b8a1897a6e4751b08b1463b43891d08b2564cd110552651f1111552dd170548c72f626e658ba94622299a3e2dd3d13705189352465d112f2958cb9064bc4c8b723a9389e93724e2360fa549450aa18628c9786b15f27c8f86722c1a49d4ac23e889270de46c9b89792623e65a3a28646cb7584a1))))
(k 8 27 0x1470b121c950ca2dc5389788d831d1d12220c3f93916225e2c45193926d5506553c26ebd898a3a3a9610b72d4a109790a388aa92f4ac35a26c5893f0fe47450a6e55c5549c89b2a2b092a16e2149886524ea48254359212dc958a6a625c84ad2d1515845c9390a14c54515125a5b51f45c7693d12114f0579be4849c96b116574a79472be50c3e8a92828f850d2d4ac8b8ed5541da22c538a8a864a8ae895286152509475541bd212764749684d89f4cc2aa4a90a12a30c539471425d52b4f44f54509e9552554902dabaa4e4ecca9550aaa868d93325e45d2d2c25242d65793b47c47c61d2111f5d49d92f1216549693330a9e9451da5ca222fa0952aa5ad1f4b43053708d8df286968aa8ba9885f45d5342144c56b24e23ebea7a6889b81060fa0de58d2b0ce96528eb1a6e9c83396e262a88bdb0e518a945c9e9435148f8ed19646cc5))
(br 118
(k 1 0 0x0)
(br 98
(br 158
(k 6 17 0x4bc28d1f2420c908b28c95a5e35d1504789da5658d154941a25186f52b23e9288fa7251c85041a9a8c81424289510249c558b14e4999252aa4aca3899a326081e495a3e15947cc908b4649c94732c49cb7)
(br 138
(k 8 20 0x8f8b18a308547d250a123c1f4b195d32c938478b914614f2bc5188d32c2fc1e4970e20af53ccb0a791725ea688d91a5082bc852742fc8f0b528c670a691e17e29a548b91268d832cb51724a84395e17e2d46d02e91e53c3d93a0fa27411e9d9522bc65a4a14209322e2e8876f43784711b1b465946258284af10e1f44a8790952e425ea68bf46c5352513a24a29a5a9462ca562dc16a28c5b91a11a428b681a0b5234ce83a11a2dd8105191a16846aba16a23626ae616e1e8a69550775b4ae8ba0ac96a2e54d52450c4dd1b0a34ac50d2f14d2ba5b4978b94949d11b29e14d4ad2f32c2b21a42a8b92362149d0b92346242e9968f8a18514b54bc8d8bf17225e55832d6d47c24e4e91b2dc6d3244acd7)
(k 8 19 0xbe9652ae2b2234c15144e89ca9a0772dc28c3e88d2aea2a628b803eaf2a68588a345c99a565ccae9828c89394d50c1575155d2fa14545d8117d4ac4e84ad57292a684ea422bc9d927232978369332fa6591f2361462869582668c9825b451a3e29a4282de9ba5647c286958ce26e9f8bba7226eb1897a8e3251b08da725b89593723e16a4699627293a6a0ab91b28d4712a4fca689d2664842bcd729e49c12a28cbe94b1962bc5355725254c9aa56574634a6a6e8c82d4658a31812925f464947242a5a564cca29272ba9791f15711a534234a493b1dc2a423c771829780dd3b29a2a49c88d28c12aba9450d616e12a60a5e46c13a2c89c8fa104b693128a2ac4b94611e3046f15531c930b61575344bc9528e1b4358558fa29a274a30a32349c90a2ea4fd1f0b908f2a42a45593a0ea4e51b0c915247ca309d2dd2145d25)))
(br 90
(br 138
(k 8 18 0x11d11d24e6f8469964ac47c26e9592749449cb752c4591b02451b14924e54ca894f2866f86f91a324aa8b09174749529aac88f94912926e8c92515149c2bc4dd254ac49c8b12746c5651704652716e4e8cb0a1a4e4949a941276474ab89f09745d1b119544458af60ca311b13b22e9b813aac89926a8c8b94ac554d10ab24ea18958af22e92815e2dc45a6e8d94324a658ac91d2822faaa8498498d65c88ca6a32446c9a89aa322a46492a49440a3e9785488ca5647c0ba3d89f102be86f0caa329a854a6e38412a6588124a318a79372dc23e4ed2b08f28c8e8b749cbf)
(br 142
(k 8 23 0x29611f2252f0b8aaa59cac9392962aa998aaa5e4dcdf84bb164a91b13128c9581c249c9511eba87d0c94bc59cac8b12a21f4a692f5548f8df870b4a5653145c5f89b8709552568b92726247ca10a2a560a70cb4dc495271bc6f860a2ec7812ac78de2ce9986f8cb4fc9394b47c28c4bc519421a4468418df24426e509960ba1a49505b14232c5396d12a12e959172c425c28465a5e2a2518ca25e25e9b95eac84958f26e29659c4957504ea4a4792a2965448f94626e18251a9a23e658ac8a337c30e5c4b79672c216cb48ab06b2ce93a762bca994b2b24dc9a8daa3e57465a5e49823c54c6b1420d6a1a4e4cc285170954bc284a59331dc658af2dd19)
(k 8 23 0x4885545554b2664fcb282453f2969da325444cd3547c648255712a29396328e11f5643696d25e4c49b95d4e449c68a9a26aa084bc9126a2fc9ca5226e95812b524b092a2243a931192555351a22c4a08a125213f13a4dd351554bc26aaaa9a66cbf9711228c8979272c651ca32728d917013546c6cd2b2fc4aa7e28caa83b897aae4ec638b752c4bd334646f85fa8e53c18f4eca6a563249c94717e4bc42a4e1260fa9388504ea7e252418a31722252f0aea5e278c18d62ea13a9393f25428d3945c0fa5f93328649ca597547d2504952b13e8c93925e1571c24655d2ea2551711724e4aca1afa0aba568c8b116e4bc24c19247a768b8ab8d222e42852c4fa4ac097315e32c8d13722e093465272622c4688a153545)))
(br 138
(k 8 22 0x13a6048ea3e8884fa5e4ac49d172548d8cb05592a518c707713716d2869284e94349c4953d254b7032c218ba1e45649d254bc9172ba534aa89e8da125254750950da534852a40aca8610a9a94912b4954f2549e9211352364cc90a6e03eafa2dc6492d2552f11b1d4484358418548f6122558930a79422bd2b06d264950631366484c93e15e1969e8ea8f84a825c4dcbf14ea7a5616e2fc910951be4f810a8f92a2dcc92744449084ea4a5348d84ea5e256aca2e35c0d4a861562ca9e2844986484e8b20d84e8e61f4950851040632149d52c324910b74f42752f05b93a5f8968d69397226a12f4f49526e28c0df2bd3d26e4e8aaa8629c204ab18e30c28cc934423e5c8cb14646450812e658b71921749289a15e3192911e2ac6f8791464a8a718e045892a7a648d7254a913a468e1)
(br 104
(k 4 9 0x2ae21caf0ab1f44689d1468f89e92726a4b4b9)
(br 96
(k 6 19 0xc307e5747546412a8caca12a2287d1195844f45508caca4ac8b88bac246cb694216528485097a2223e8c91b24e9a8644932ca13b23c9e94b2c65749992f4448fa4a8e93a524aa8b9)
(k 8 27 0xcb4447d47d3d08889e92e8f815657a3e9d8a399613d47c85058d1147c8b2524a84451f274a281f51f14e32cad96d2864653526e09147c4e9614cc47c9b9614bc47d2d25646c8b9491421551f42ac4d89711612e32c5ba322aa4c8b195e29c950ca11f2224a93718751c3e93516e2348927a4ac8b8a123612a2569e91709992a45d1f06506547c44495065091255750954ac4bd1711f4d5192751d00824aaaa19419c51c971562c64d8ba8af0952961f4b1aaa22cb292288a3e35c47d2d11a1d411f51cb19be4c44c8b711f4bc969190ea4849d13e12a0595349d45c9591b2e409896e42a2e4843e95728623e45c474b72749391b11a6484886493a5b43249aa564ec9991109d4741924ac9d49c17e88a3e4643251b1329288b850a367088893f0ca49c2593513a23e09147d192623a89f24a46c8b92b1c2324a9))))))))
(br 111
(br 116
(k 1 0 0x0)
(br 110
(k 8 21 0x24a0254b28ea589334445c84ed1119c618a916aa38831432961624fcb513b494a896512a28a222a589ba5a49413c1d9872a29d860d254fc2dad29451164f53151c4c4834644dc92ac62221a2445491114dc928262ad99714b62c9da3254ca1a8e0c5a3250d472a6cda4e262162939254e42762b252c3388b2ea3a8339322151112a2229a88884dc1d53d4453b1a152ca9a5a20ca193f2663445aaaa27a494aa93528656820ca288526aa38a32722b529)
(br 105
(k 3 4 0x9113290955)
(br 106
(k 6 14 0x2bcaca5a5148d262504aa855a3e0bd27c378ab0a38814ccaf2aa143172ac8ac93e47cc3079186b685784dcaf09995e4d8f213e558469729d8aa94724298a322824881754c5472fe555212da58c9d8792d45c527)
(br 94
(k 8 17 0x2d69892d27650c438b92220672444942c4a8971554b08a39868e865a622aa6886525a032c871592e52d24a485552764544891a1550b94b51d1a2b4816e48895644389610914c449d1515a2e53722206f2d45545a8ea09549c15e5aa8e2a2aa8cb06596a4dd312442d452c2446f162264950e2194c31722aa2bc8d12726629632c4598622a5c8af20c1642549116e0f209124cb516eca8650911866cc52c8b2ee2bc52c49a7612a5c85a996aa83a85789d12628c3296a2e438b4a09122255479196c281e4910e2b2852ca313a2bc5a8cb20d1d4651f)
(br 104
(k 7 14 0x12212515947d2715610657a5a554a182381368f95a50c494834b4b91251272ad410b91115545792d0ca1d53129e23e16f23e544b387d4c44bcb9057a7650d2d55415a8f89ca62938ab8cd95949c96a8205ca4a4b4ab13e28d4b125454b5)
(k 8 18 0x850b55545789b13a1024b837850c99ab24b9572965c4912d20de0e4ad28e0c78fab387713f2661855928e0b72ac2b2a9a4e1dcc78c728e2744ec5594f1164b858b0612246a964bc43a3a15650c4ec5a813c8344458ac64c4177245112b250d5528e12e12ac883e87a0da2664bace15666d590ca27622c4ea961564185a4951564684a96a2c62752f4753704f0a38379621849532c60d4b10a26a184650588de2dcc195631e5a858a62968988950a881345b87a4b89d95e2749507d5951d057aaa2a8ab09623a2aa474475752ca2345949d06531d4b20c2a22a83d81353b156338a18aa22c3b88315e4a8ac8a8a86a384a8b10551744697134a474174651f456565095274910971021ec28e274c320c28ea583788128e2cc4e8af4ec4dc4b846a8e2ac4ecb356493922091276c794725e2ad1d2d42664849145519)))))))
(br 105
(br 106
(k 8 17 0x895244b5310fa2525b496830ab2928dd0b91252429887d0d61e4608dd5744b40b2444439362625384da265c84596a1362d4359132a425a5496e2cd6305c8ab0acae25385594b2361ac6e95e11b5c453afe488ce14e1562bc4487d24459815e3e9225c85a9ba3a8c50ac91b2ba9b91728210a99892a5a1122bc830af4c45741748915e2623e8792440754b4418ca9085a9baaa84985c95d1822368995929c1225c87d2261ac8d95e29606d44c9089089110e134592e49b11b06b2bcb71660e244c5b4b90712bc6e9523142661814b5672e44ccc5065282555210a2aba11a908a6a6614b1363281b9729682aa96859aba90b060a73055912d24225a5c9591741dd1349452cdd1d4214222368dd25a5488d0873044888d824d2d4842e9722422cc4c96a44c2cc5c859a360b22a4598770fa6295e05b4841751b2f64c4a719d47)
(br 118
(br 110
(k 1 1 0xb5)
(br 90
(k 6 13 0x22c419821424aca310a23c2f8910991cc988584690731824288f1132364c98a13244826e6098a4ac8d8810bf22e4487312252d39)
(br 100
(k 6 18 0x2a44b89129a26c44c2aa4d5132da2662aa8d88522eb092725a6084398a55c315212842b254a7213645d3d0314a12725493e4c42146288f2cc484ab)
(k 8 19 0x15913927652d3746c4451313d4ac2848519d13b46c8f0aa87a1e4909610a24c846d111325984441551f434a2224c50a564cca9095abe49cab93146ca31551525049d845c550fe12722e474aa8aa5185f0920aa3e8b30e624e132959528897e12b22649c8ea221323c9560aa906234a30a931442820ca32646381dc8898a4b4bf13d2441063e85198a2149708118a45c55c8d0bea484acb090e2562c81ec871d422643ac60d610e2aec892e10e4183d016c8728ca793b19c4ac8b11e2565f83a8b2aa8a38a308d20c3a81d5912424b828c8307a1645d12153c25d630a288d4acbf1a424e4ccaba961ec28d6b27646c222438850ea1f52b29e258aa88992114658c97244a10c514949c89844c91284ab0a68a3ac2508a926c0258fa4389115610e2c2898a0a362369a93b156484752849393908522e59c478870e24d49092922649d3d29cc1))))
(br 110
(k 7 14 0x13d4744dc15b4f4a149c54d2d0c0a6e2d51d1272a53927613b04797e489524cc4f46295e2ac2a4599462dc2dc4297227628cb54941065b95945c45c2cc2dc9e81d5552cc2e9429b88905546290a25a44a6e264af0851664882e96518a988bf0c526e4744c54b27a45c999721722fc5189149511)
(br 98
(br 141
(br 142
(k 8 20 0x908afa2238838af255452c9089a2225c84844d15e215810ac8855954f05f4aa95e2be9d85a93b3054749451c63d3b61c51c17b565474ad49060b226380f22fc5910eb48b114911e4eca313b31d2709d966b982c4990554444285f9821ac1ac5242496217e3f83196aa58264b11e410a888c10fe5bc5f8ad9626343d85b2f631c9990e0aaa9627c9328e57c5884d8f611552d3b28c1722bc770a12fc5189caf615e03d604b127c15e5555f2c2302ad98e09f2c4304a118d83042a922bc524710f23244983cac213631c498148712bc5f94212615e588aaa2206e508b528c302518970852c44d8b5305590ac94213e5f8c116a126574b91792223983c8710e62d44b95e90a6e00b234946508b309b14258a6e2765f9211372e517)
(br 174
(k 7 19 0x32255547046a8e9d9452c4304610c11c455561046a764d4b29592d29089a9555fc0af33a56c60a6a594429250c74eca4a8e898899472be52539057d474952722e15530451d4513515728a428990e2584a08a2a423426ed3b27ca48a38214af27caf8235214ec60a4a4e53705885890a92890a6a1724e4a13241554dd351175149ca621422a44dcc924e45d15)
(k 8 16 0x4dc4ed1313755493839a8a26a4f89b99226a9889a95524e276136484771262bc4853751c64a4a04b04b27c9890a10ab9818234a56505570af24c27ca589ba6288809906cc693e9b95712515e24a0da8e24e9ca6a222504348610e21e44ac429822c81a457a8e26a2849f0851263041465895e4c525042a6a5044c8711648d1251252ca26e888fa222aa86d058aca09e9b9571469a89314264afa13e18113e13eaaa6e49445d2b0af53c1f5275f41424457d1b464a2a0a7a56499271171744d42bd2b26e27d4709f14715eab973494135444514c689aa8e4f9392e69b94f0478ee564889132ca9584c49f0771d525051d131728887126253c9291719c18e27c9b8930ea5194f2bc7d139054a224f8468ce8a89a84dd354ac0772c4a5856d1328ca285c9829aa8e0ce8c144d3508893e28c60a6e296a79175541625792b0d223c608959264852509493e45d151b56d)))
(br 147
(k 6 16 0x2a2888af11a3045243e9651b57d0594e513059c2ca36a5645c63a268893911ab6892aba0c1494639171264ed3d22a474b0957)
(br 171
(k 4 6 0x5542e4c14f4959730bfaaa5cd39)
(br 139
(k 7 13 0xa908b2844749d850a7a519490692fc9085cd37226554a487d1130b10fa10a4c85f5cca4a7a23a34a7211327c4ccc928e226226b68b6a8e0bf20d7d0b59594f53351450499aca2722722d64ed3d5144f52116b16b5157d13b51d550aa9511415bc7d1592a299a5688811159d372765248e88d0aeace4ad6128ca789993909b304a48aa977276518b90c61e53d12b2fd15)
(k 8 22 0xa389e95e52461c0852bc228692da31c46aaa15d5553b0af276a584695d52547042a8e4ec57abe1a32564292e928a4a6e1472624ec5d1924ac8a935284484a89790909452b23129987b2e6b58bbb064ed3d0115552c652ca28a310a4e53d15514b514c393b26a544b193926e5cc5d09a15b2c69e98718e988909352ca5b46d266a383684f8c94f525135312264aa95128e52cb993114728a31d6d14b4956f0a313151d670959371f432427d470b1a6e958a28a623cc39774f55f0a30f631a4cc25ca30f69e82aa4f98f0fca587318232436a8a2564f56d5f511)))))
(br 138
(k 6 16 0x8d8bf16e4e4b527a0fa46c5f83ea56236428870c94f4c1028cc1285170b50832765ac9c81063e94223c2844d2921ccb53048d84ca4a2a4534b944c30444d2b1460e2928a919245c9e8b7142468e1)
(br 70
(k 6 16 0x4846843e96d4d45b92d2d444cc102fc8d96a988610b316a648bc85c9ce90889952242958710b9304304b10b94752511d45c1d4e1)
(k 8 23 0x64832513113156428b34444789092526416f16b4f4aea265c9212aa4c4a11464e42e4908ab14612e23c5543695613456ca7146898518318c706728c36893116508a71742e52d3044dc31c8988b07725c4994223c4f52d24a29c4d89f0751274e4ab1662bc7d13308f1828981622fc89a4a4a444d21194564305131f41269294926e5b93124e2241226097228c9ca9a2264dc93ada192242534428c92e4384649270a397e44c518c5a762bc938fa1b42c889057ada5ca4a0ca2e429cb1112a7827d251520b14949b8c12da3e83e87a0c1534449351354512b2aa4e41224c8c916223c70864afa928ba8d84dc5fa4a304272608a59372e439852cb949c2442e4c116292a368e84e5132422ca484c139c162116538b311e49c5f92b1722252524227251a5a5a86091d11b2e517)))))))
(br 99
(br 138
(br 90
(br 109
(k 1 0 0x0)
(br 137
(br 141
(k 7 15 0x139284142aa91d304928a72445682448eaaa27c104ad24e5c85785c9266281fcc112614c2d85f0d215a628ba38613718a4985b15a1193042d87a2088eb1e17aa08fa15a464104b923e49cc31270a097f2aa5c92e27c49c305352bc8c8bd16e1524784747d11e2a44f8569022e4c51ac10a478b91552b4c9)
(k 8 18 0xa695a2453724e2dc9284dc2aa2f4c11494e57b5ac20c67048ad6578e713947c9292727e358608a11a223c5cc7391f0cc47cb589e1a25b89b8bca525045051f1ce49c6b28a16e8c8554c11725448c92713eb08524ad149314688629ce1828fa7218a27e368a787262c2a4bd13f5244e51f1ce15a93a4aa585ac6b4bc0fe18a534688a690630d7f17f6ec29a57ad6106c395a0d626a4e57f17f5045fd1f1ce4dc648aa9390961fc64ad61928c9820d627e55461d6d2d25bd7f2b227edd89f9925ac314a0a9e39d250b6906119282324c48b6474428ad61c14116d876ac16d9f05b5bc61c418a8919504b789608c27e1e9411ac465334bd3b))
(br 144
(k 7 20 0x1423242851d13e5549c8ad025c2095a04116cc152c9a9332865ac4cc7b049d2513c2e4c92864e53b0ed22c2b48f0bd1da4c82d96e8f8a882b4b928aa5933286244b58568f647445892a4e9785ac7b041127494384c14ec9f89b88112e30c8b45c0c322c9a94f27615a93a3e23e9791d13b2d68b88f91925e49447c8516e2b4af1c22e84b8af0b918a2f52523a11e978ab89f91e8b812260ae223a42a4e1823d820464a3e304ad0af2dc6b)
(k 8 17 0x2764dc28a5c85c8d24e42f87d13e26a578578ba3851b08d9229387092547c53c3144dcb928656446d2723a30c7f2e239c2e51f2b42343a88f9422362365088d8a153c8fa3a23e9c8e112730c284b8845aaa4e418a8d87d232498830e147caf19213726a564a1a362348e88f11d47c1bcb89252ae4d52718620c6495a6089c8314c14742bd450e63247096e15a2bc258608b313e2b4564af0ce9d85989f1ec5b82681828d95e2445ea6e20c928598af11b2844f823e9d9172364f95a5c84ec9f1ec5b84891e15a465271ac1552e54b13f4ec12d6353746d1d04dcad2445388e9420d26285388d9161347d14349c689190938d1244b0a4a0fa4644dca1016c45982419372328f89917a4949389d9a239caf1752f))))
(br 115
(k 8 24 0x7b12706d4bc8986706717d07b3b52f2442446112f12f5ac479612ae22c7109127421c9f16b49412222ca8ad61bcaca725e82d87b2044bc8509144453ce90bd30c44c445272bc3a44896611a1c4a084989c9025789f0811365051309d96b1bc9786113622ca108b2f424e409661162cd1f0a145cc50998ad234154998b310a22c4989114126c4dca149c28c1469d95a1a74bd5327a8b88f84da5e2b42a24dd2f24a8b8508519224784da725e83395144cc91271221168c824e44ca13243795913b24e8c841aa25acbd0ca3b449c14b155270b622c3893928c750bd1da3d8aa9392a20f67690208727623d272141c42f47f028491276b8a4e14627650a3a2668c93a07523aa596b1061ec4295124c4641164ed270fe5092e08e9169395e04e48b2849d90e1ec4086f22e1f4c50ed22e24e0b6768c352ca991315106f49d3b03e941276938d60f65456b0a093a25c299171426295a608e1)
(br 112
(k 1 0 0x0)
(br 100
(br 94
(k 8 14 0x26c7114115545c4bc26ca32428e88ea7a23627a8f89e91726d270459228c94223612712724446c6b1c44e54526d2509b1cc10a1fd172b44641174f49b25e2224f8a11ac50d331171174445b89e23e11645c6b24a8d81cc4f49cb91270a108509b2dcb915a23d4b12714f2e55925e1362e424e8885c96e3184d09b554494305554ec2988f15a8f8a493d14227a2e5334748714111b2dc2454f27a5ac9c808a3591b1c5250284b71bcb908517b0b746c46c504b728c9392f2842e47105b8e2928c214249cad05491946c5309b09b2b426c7329d13)
(k 8 18 0x612dc5483294e043a92939130459135249b04744746f21d4913645cb713d5b444c18243869276a089b1168c84395224e539420a30ba0c25b93620c26ca709396e1543f9430ee2a44d90e928438b73a46888d821418c8b2328d8998c22440d54121c9082dd1349423a49d1f444214c88898d159444d7b11b14c2dc6713e278116979212224951f1ec2865449092522657ca591b18c5b9d25c88d821c508cea6a4fd1313b0e91468da4e378564898b323e93a4a0e2538a18971064d80c44ea7629c608850aa1fc4dc691064751709ba5e4f41549d2266884e89711b45c9d814c3490a2741ac7f0ea2043987b1063784293627a44cd109d29c2151f2e4ad021c6092f2848ca3617492889850a9e7485c96e27c3048f044c87304a31521164ec8e849ca128c4785b0f653853c938b904290e898de1cc8f9172b411d1942c8c22e429e4e8b9494274a726c8d))
(br 140
(k 8 24 0x2764cc25eae86b24a30c9d95707d159534af933113584a1957039a761ec4594b4bd5512549c564aa8b746c3382a8911324f97a05192230c538672f4a904bc8faaa5e9722e2328d112f04bd550814ed1313a27c3a4204c12bc5551f09fa261ac939725c4833144fc8f92717224a4bcbd1521824e8b600f68dae22649104189f14e8991f554bd1520dea5e8989f24e6289389d09313a609d209144c8d89f13a5c91a0a73040a146c28527244af9430ce5e8d104990627e8998a0a11a2304914dc6f11b09f47c13e62a2630c6889125c554ed)
(br 118
(k 3 4 0x60846cad12147497)
(br 150
(k 8 19 0x11a1ac2b23e91d0aaa3a508c303596e5c97a15a4b85644b88326a6185b4ad2e42b52709d17212f564ad2668e98205d2844696d24e12e4744ed2728c2b4b90b911d2f4509334bd17029249463304ac92f152438928469720871bc928af93b053c6f23525304b58c352c52c2bc8d60c50424a4391aba8378872840f65c85314e47493a5e568db04dd272b247cad24a51810e3795a23c5383597206f2b4c111f14b4dc554b914e5089b91d4bcbd46c0833052715e23a149236a783e9820dc29821c4d236618a749c4ed33053a4e41853a5e24e4b95a74814624e5789b4dc6193d2b4d1)
(br 80
(br 160
(k 8 21 0x52d3544c9d91b15913744c4d48330c3791724e2aa26e09b16ebd8aaa9216ed2a36236ba860ace0832dd3f16116146d2744c49d3d25e088a76654c58a4a9e4d849af6122898b8a4e2264e4aa96e8f85b8a2af649d172f444c44c26c5baaa15224e3795a5e89f15e4680d51b27230c49c33a9c93b2f25fc5643a8fa8993d04d88998653d7f22e1bc939392b4c127444c2729b92706952427289b0250cad14e6882644ed1f22611346ca186711347c8baaa49cbd1825c822c51a3e13e0af534ad0ad46c2faaaa728985ac655112b29d84f8ad2723451326c1324f93951431a2388da9e9388f88986d5548b91b2e4c5)
(k 8 22 0x2dc6192125e574af82dd4d05ba265b4298e09828d92111b182a182aa5e0b946d114741168e91328c244ab8530e228c8316f34421c8d94324e30c2441e837b1e23610e5b91149cd109aa368e8438c32228f88993553c46d3308726453d172b43041e88116e44cc7aaa13a1864d8d111d53c8f8af09b44d3908527c15f1f43493322e24e8895a5485b82aa898fa226a792713347c21c8b13215a8b98227c8d09fa2614f1ac0ad23ab09392226093327e4daf60c14ed4325e2862dc35a2e136474a791613b45c4e95215a4e431e3e93b0b724d1315214d44c9d9462965754325e8d8c18a4a3e16e23648a262e49ea4e05d2ba5ac99a3649d5f2f41ac2344cc644bd84ca9628d1b15a4386f474484308d127644c4c93e45c2e223a4ca4e5544448b08b27c9b09911113e9796727a18290845a3e49c1bd132e444c4d93324e45c8314f13315e1e88e91f22c2bc714e4c5))
(k 7 13 0x17f09f47c8997217446cb709f2a41823783f88e8bfa2660a6a36c5241a51f2dc0de2e453a3626d112b41742e4222b58b94ecad1861ad1706b10e49c2651b09b28c23a8f96e18289811147446aaa274c1136b881c4b74e4444a911323e276b589915224e8895a628d1)))))))))
(br 141
(br 118
(k 6 12 0x2b421c8c97518a4d4b925c2e4978a924e1ac2754b2426489396a514192488c5048ae25c82454b10a53c672c61d49ca621723151d)
(br 98
(br 142
(k 8 16 0x21c7f0e10b28990c2909721e8770990992e43089b4444ec28d2116221c525130b94445698208513a5c8e108510e1dc899621d460a8a9b826513182a592e08b8792dc569271162641369093507f5649790a14617a99a2209b60cc107f09b264498630d608d134dc133444bc95d4dd5f0b2a261844e88b52ca109d93116228e57850a9e09f92627c653065c92f0608ad5b412eb296d272272a498f60c1f4654dd130f6165031a6e499434843e8e145cb5)
(k 8 21 0xa595e51c4b95f1c249c272898e12621f451c44d392d54104d8872b24c45c8af142aa95124207516a89951234be94d03aa262d4ada8e275370578b919c988e14641f4444b910a06d574a1097234a893902147d44c5c96a3849f009951d130c11d4184bd5049894928650824c23c750930fa9ca2650c8b8e12d444c9385741f4af16a0c22d4549724cd4708e5cc708ce8c828c508ab8b2a724d498aba2da384b50b511151c438a3ad2194a08975342a47d12126a2d48d1112f47515d465370a10bd0da2224e97217c3485e9361f47082e95e17a2e48d05889b2842889d0fa28c328bd12e2a4850af07b2e47096a4fa8a16a16a07f2d4af13614c4ca2628243899a22568609270484ad25c9b1192e427c5347515e5a8e102149309310a3047d2d42d4b90c112e4389b44d25))
(br 94
(k 8 21 0x989470a9192c48a386496566c2d5af16556cb9a4e0319222dc890fab682dc6196a16e152648c61fc5c49b5541929385a816237aba4886d15d2ca608a90b516c5959918b16a2bd21302a381bd474cc51d294642dc574548ae93e8c88c88e0a951c48aae53c51d2708f15e5a91a06613e3244747c2aa6487d2e62c461864a828b86485c927186a185caaa4c48f8e94dc24e30c999752847481361d8b103b48414a623429d8a70891361f52512524e61a2e24e30c8715e25e5249084c4c90ca889252e415519451d4530ca4874a66494578b92ba2aa988549312d44941e4978af28e5a86549d194b434a898a4aba2264c5811131450a4aaa56d5d18361444d654dca11431252dd390a2a9e2ca9b8c352c26eaa9450b7214a8a5a08d16e448478fa29c2445254b0615546194211a9696a49c2425b9490a15b4a89275a451c30ec1a6e14293842b1a10a998aaaa28886493757d1d)
(br 90
(k 8 20 0x143485175543049d81f4978b91628ba6e8e9272822bca58494938568b1a4ea59820aa97211846aea525511892a4494aa96e16e9ba2657c12f2e498a2e52c93a5a04b4913055524e122048a4e9686d9212e449c5093b164c12260f633a8e24224e96ae225a4fa320ea07a13a2825c835a4a23c328ea6085394119c14e5788f1421823e95a12e0fa474929824e4569864642423d93e9a82a51316e1fca287b091524b991f05952744ca491f24cab8bd8b94ec9689d84795124e2a52d058858ab62e49149497a2e0a74b4498b30b625a5ca321214b49794b0a744c6902d8b914e23c2723e8b70d649a262262f8794d4c907907949c2bc6b2720c947c2b426a9c89d064428f22769782bc6b13e5ca5a13e58858a4a688e1)
(k 8 24 0x26a1614d48896d2849287b0a4a6e29258453a266142e47d15f4c44e5253240a3324b292f0b72c4b69254dd171210a890a4d49719226e2c5172929687049a8a4a8626ab6a6e22e9688ba4a608e91c208b90a494aaa3a47c898e91a224a2425c96509c9364853b11d44c24237a222ca4942744b8c106513c9c9251bc8f90e2ae24e8f8899254ec7d3243a41652ae4291f0fe92899a2264a6a2bc1112424e46f53c61933132165305172ea4d43251328406da4e5656527632832aaa234a491f0a145c0b11642c53122e50c3eaca5241a83789b8b145d5523e5c857c9722e1111ed3315e26c618aa5d40d6ba89d2722a2518b1151554d111117245c75026cd14dc8f85c91a9a85387d1864cce906d172172554888ac9a225eba9272145384cd751d4444aa87d5942425ca6a2222629990e648648589a221c618af4952d12705ca221430de5248f97232868a4a30d2d2aa4dc578b294225a9aa8256919)))))
(br 147
(br 115
(k 8 25 0xc591e136928ad09b01711e304a1b3651851af614623c324ad16c2742744d8ad2ea928a5aa20b92452908f3044942d96a13623d3944c51cb898b15a296a88b522e4b4bd9392864746b0518ad17458c810598a311e9797b24cc793d1ec1462b6968b516264a760e918228d4b09120c3d9431364749c93b4843b409118264aa618299874b1a4589693b5c4182648761621823148b0e904cc63096479165e93f25a2e45989707624c5797b51c324a38b62e21662bcbda8e3589d8e947413a748b312e17a608b91ec17a518304474bc7694724a44d5b0648af28a4b4909464da322660a68983254b494a1a3e16362c519250648c562c288af16624cc191608b182c59335cc0c6458931722bc5685608b1663a4094b108b3258b15a2583b09b16c358458e95ec898a084599b08b24d4f08f116998608761622b49089d494142608911d20a2628b11842e49b92550c0ec289daa58748b19362666088b1ed11)
(br 118
(k 4 10 0x12507b0f223c978a31194b4a1a2224a6495b)
(br 90
(k 8 22 0x26e4e48f92d0b115aab9611b61ec1b652d354bc2968993931452d210c11062729a92f242584ab92d514a18179286a38b9304baa5a8c82452f0f230c909432268b809151d1f2e24bc57a325e817a17a60a2611e499431724bcaba9617a9087b1164ec2c52d096858d2d4bc8985ea82488429728b86481063244b292a5a261924ec458b6172b892d46404b2f54b16345c9d9862262dcaf01ad4b44d1f1b6928b4824c2da5e05b9822454b04891e58a3e16252c9d92f50c2e4990b14951924236d1d)
(br 98
(k 7 17 0x1350854e4a18b9284a89452429b89b8a98d113d1332829c93528447854a5e4d98b0ad0a3a22514a152cada2628e4e456a2e0a394245d3d26a46811317a2e49d22ea28508af23e6090628eb88a9464113484ba96928214744c5751729e5c54520c3a8399822145496309b2b49ca4a08f8b15748b83d93244460ca14644dd2529e06114214260899a3e23e88a3215d4656908f961574ca94524a53d4b27425c852724851d)
(br 94
(k 8 17 0x24a4e4ae94d28acd84949888f13927a50a5a12d4f41169e88988525a4daea12225e1135ccc113b4b49b116242ada4a64a2e05149115258d250fa0c26095132494a9657c284a2a6e05c51f2264e88ba5a0ca60851916928a14441395a492a2e47caf94b26e8e8448c303049090650d2545c5089288f1422228ba5a0b745d8d03ca2e2e4438ca2ae534508488f2584a1aca13a13d4943c96119b50c97a2e8e84eae20910a34942d8418aeae64da2e21c28d1d0aa594c9026c4845d112a3971060a964fcc949428a1e54b1ac19292ab65ec24292aca8986491d47d19)
(k 8 20 0x27a12516e6492f0973051914324a8888ca9657c9684e5114dc24a8c9d20d123a4b81221953727a6885ca4a20c979430ea4744dc929821b64ece909ca6e8fa5a1a229a3a868aca02e8409468b91323e4d81f43d8db26c8505b89b0f64e97222e60a4a08544c2e51f4d410a47d2521c45d1d324ad04f51d45cb995f2965048f9350911722bc24a344344379220624394f15e474ad0ad29c850c91d42146087947c3e9351165152d048a8a4b460a3244c8d))))))
(br 137
(br 109
(k 1 0 0x0)
(br 77
(k 6 14 0xbd272554a111a2e49a817a2e2aa88a9285ba3a27aa88928c20bd5aca71254d4c913331418a5e93926a29a25cad09d49541064a4a16e62a32186494e7)
(br 157
(k 8 18 0x9a8245254649b84dca128262864a3a08f2f44f8b9232314e70a8ad619c24cc10a918a3248c8e723cb503f03f47420cad16a314106304a891f29ea589299223ea08e712518a18a2b4a888325c24a5a95e6ad875ac1ccbfa6614246420cb51ce12c4f8ce08346447ce7192132314a10992241cc4649145c45cad28c3b0e730c4645ac3a4578c14dc478bfb3625c4ddc316928d6f28216a3a4928305252b48e8a89192f42d42a241ad64786089f947494285113144745788e0e718a2bd250c251a963584b84e9ce18a51828c28d1929e398a797264828464864a7ac39195042a251851ac23a45aa6e05c9261fc1725a90621d7f12e2f4518e71353241fc62a321d24e4470c91ce53c4386096a1fc8f52c5b)
(br 165
(k 8 19 0x23cb51321ce928a798608f284738fe0fe2653719226e8c816a33906234dd861b4e16abf83f0671bc5484c8b517a0fc2347395e0ce2645c8c917ad38c324c2a47317f25c1cc8f0c926e2647394615811a748de0e22849306f2b42a4890ee1ce3f8498b520c23a748a918421487050a6a2f41f87f2a22a4c30c10aa274970c115a0e62b45513a1ce438610d2478c60c52f429e5e85b941146628de1353049f87f2a25045e88330c928928c30c13151916b07f494a28498a11ce47cc10af23e1426296e5a8d60929920b727ec78a10f24dd192a25e93509cb026285e96a26e3148c89ca8e3a42d5251253244f54f594264999252820c55044742b525324b5a9e88830ca147c0a13047491e26a588509722d423cc539c4b)
(k 7 16 0x13514739c6488d1525d439d510e754c1823142aa5e8b915e9291d2de59c8bb0e10a1cc2826252523ac3892a329f8b629a16a9a93d1253242d5411252f40cea794756cdd85549b9175ace1b561412d43255b0b6ad6aa89ea6e4759b13f62c73ac64cc29e4dc4689709aad64dcb506f26e6491937662c9fade1512d42a4c9064a4a3a51961c1824958712c998561ce4d46282d449462a3245ca7b0e2d8738964cc3b)))))
(br 139
(br 112
(k 1 0 0x0)
(br 157
(k 7 17 0x8c85089284b5252b49b945324192569455042143c92e24a4b4a898212e142a098a18a11264a324d89296a17a464c30a1a6e324a88a398a4f4b4a3a0ad16b3042b49d27a9b8bd23a5444953f0853242b52d0c51828c9721061822f48e92227ce7)
(k 8 18 0x1191192f4172b198a23299816a37972475430648ad1828e8b72de67c28ac38c3a3a5c8c317f53c31425e9ba3a494618e7146b18b19431ce25e50c39873ac6c3839d7f5bd8b04b48ea6e30d9b1ce286324494e761c9fb560bd50c3253d18a464c5a664d85c89691d17a3364693618b58c999ce3d8498b68a106f50d551364f418150ca29425942dd254dc26e568c127a4944c49e8b92f4304a14b42e451496847a4a5ea3217a2e428416e9894304f61c2e88313d28cbd26c244b53241ec584a191926c304b53155b0451251574b4bd0a12d427c5698a2864442da554ab96a928b6a7a15a6489e92504d90aaa97a062d1f13260543495691310ad20c5b9334b4b90a308b554418888888f610660ac60e24b4469222aa27c6b39d6b)))
(k 7 18 0x8f93b15756447d3525e49447c62d2f39c2dced28a8c811613b2f4429550d24d9921829a85c84f54f284c547ca282c46189d1362cc30cb947c47d7d09d5b42e499aba738739da4b417a39c4cada574769550c51729a94525a2bd2f4447091d))))))
(br 96
(br 138
(br 141
(br 90
(br 112
(k 1 0 0x0)
(br 97
(k 7 13 0x15522e4b49b823d2d26e9384dc5455504e92eac86f15712c950ea2263c8ab9272b47f07715708f49c24e2b82745925c50d5718c1fc7725452463ca48fe89a9612744c8b88e0f213744c9a85e85249549d5923e1e52b0aa8cb44c3e8b91d519)
(br 92
(k 8 16 0x498ad09311911a18c4c93513b1bc7692ea582647712e0de4ad1d15a5784ac2c8810e622c3a91d52d2715904eab24888126a12c13a4743d92e45c5912b4bc25697895837a2eac92606f0971fc9a95712649d591024dc1fc4287352cad25408c8ee2bc2d92609c2381c9029b82b5350aaa7e2b49311f1dc768812564b829a9592693a260c65384c88d11f57c968504a592d24c4088b9275656311711c1f49688d5545643a95f0722644689b8de26e93a3a2264aca191f11a4fd350750ca1ac3d89711a20425c730b60b2238a72b41d495a325f8db)
(br 87
(k 8 16 0x53c53cb709f8aca56a7a9625a4647914636c4652f14b25e284a4897a8a3b825463d4b14636c3b92f4ad1d04b94b65c18c49a9e898555131132329a94e11a3148993b47c47c4fcb18318a592aa687922636c18d354ac15a3454b14b47d710a5a4a28462afa16d5e46291f14e285192e62968e94149c18a2551d0b8a3a1e8aa8a124a4645b8932444bc8e8a2b069c84bd4d2c652c9a8508b5922315451834752b04a8d118a978590a6a56938a32722da584af9352928e88eb0618a9db220b212a8e85b94246423a508ea8985344d51d52c9d89a85d2be0c6b588127663d130731269795a36d37)
(br 137
(k 8 19 0x7724c17ea4a4e23224e4654d23e3b44684988d2b4970a68c925c8f07f04987727e57d4908e3196e07f25c25d1926e234234ad16c18c9394e0b223e12e5e53f3148c88d13b204c78c7a562845e895a4e36c1fc6313511a14b4fc95a3257c9786323e3b83194e0a78965e96e3e85385f89515a0cb2548d11929c6d8538c62924948c8ee0bdaee4bcb5a721262929ba3a6285e23e5b847c9524a3148c92f14607f5ec254c519263c8ca6e126318a70912dc6db3611e0c653829d1918a238a496e258164c917a9383b8db58c73)
(k 8 17 0x23221407323c9506b13f4acc392ea5824d4b1164647914b1264a429c7958c093142ac8b75244088b24a464bf04592a25c2be4a91f2f229d59324978db04a94f22e29d4316e4dcb896d24e06f18717a45d8b0771ec951595c42384a96ea483f89b8c62b2938b183797e2aaa5a865088d01747f0c64992f0635641ec951b656829625942093584c516d16e074d58cb19d18c26e659425cc468499733149d8db55455494a5a25625e31831a6e36cad1f51d))))))
(br 100
(k 8 21 0x122a598712545c29d5901bd1f27e45c8cab2bd92f0873a42fc5e847c14e31a5a2741bc7b11607122cbd2442f8ac8bd1cc9503d9222dc5e8730ea2a44688209d2445e8aa1a408b2846514118f53c9524a08b17a29d4906349447aae12a748db21c24a26c748fe45c5395a0b719d21c3c92f2f4ae82551924a28629e5090e4bc9d1d2a284793f2b217a2b4a712526c2f48b04385e8a12442b46952423d25116a085388b24a514494bd12236d5d0730915251728d27025c2545954b2f6564a1136a79435242f55d17b2b42dcac94e4cc29e568245871464a91713726c185335551d13b0af90e47c938a627e4d8399270569361372f4954fc4fc9d09305b2f4658c62842aa9b8a127628c9390e4aca70e914b2f43a45e8b64742854f0bd23442925039abe25cc4935232998c209d17a228a124513)
(br 95
(k 8 22 0x4dc4884ac4989a11609358c9128ac0895a7e0a22343a8e65c8e92322f211724ca123e1f4b09252323064948ba56938524a123a5180451cc7714e4892b0b2474508a32328981cc911262564e45b89128c2440fa22c9128449a4e1421425189905baaa3ea3a149285570548ea1648e8910e65c88b89582c8cb04b22d4f0f61424749389d0a945c752e4284658812441f45d27223a3989d8489420b9264cb44c7f0a103f9420e4474948e22a48891605d13a2dc7f0b955c539261cc244770a125c872540aa9262969392d14f4dcb91962847f11e1525385c8fa0db49c8714f1170fa9385c95236c9705492e21c538b605325c2e5270a71cc3e89b8b621c6da762b2444929460b20aaa2e21d9f1fc49ca30915746d8a747411f25c165351262047d24a49c438bd8519254fc438a71b62989144cad045ca34740b20b6204ad1f44392b1428988b88724e445452ae628e1)
(br 140
(k 8 20 0x5381ac5d2ca1cc1b95e2563b8959960c34ac5c8b72aa8f92e14d44d3717a4a92f0b60e60ea2aa47c912f416e48ada4b42f4b6a761864ad270ba574708f205d4fc5e81bd3f19653455cbd24409729661a7e2be44d792669580dc30c9117a2dc5793b1464aa3e29614b53499a269b80af68cc34aca095d08e595272840b95649b9270b94d52b0e90958ea89821d2b1649725e4e825c4e8ea1164885b89526c0e64a87512244c6595e256938e123415e32d2b2fa15e508792ba234c5)
(br 80
(br 155
(k 8 15 0x11728a49c8e89316e0ad12b53caf0b2136938ae8a78ad1fd1d0952e416cc352c186a5845861a96a49792da214768b685e9465689392a1272545b972276689221864ec5349daaa2761b86194f18c5545193914e18c244c32668e8bcb0214f2aa57461a965ecc0933644554a792a4382bc3a8590b626d4f0954e455cad18d28a8e88e94629e9da5e0a74acae84da7e12a2f416c5ea3a0c524c505351641265184398656af626a2a49c9555141f4575350bd2641c8fe12629c6192215f53462a661462aa2f4912dd13)
(k 8 18 0x15f15abc96b4454f2725247485ca3e1491495b54f0a5891524b1a4e4e453c8baaa26c09149d490c090e49c4ac955e49c85caaa8f85245ba564e42dd552bc29c18d273a5590a795f22e3a49aa564cd1d11723e5193b14b2c62aea793b50c29e8fa5e0af4e447c76aaa23e4e54b13b14949ca303fa9e9789a95f16e0a35dc5e8a712a0ed5dc4b27224c2f4b755493893a923151311f07d02d9da25c49aaa898af14f30cab88994949c8b8a19271da30c912b541))
(k 8 21 0x2664aa3a155254a492512645c328ea3a44783a4af49c26e28d1d0948fa10eaa843a3e579172b41f4318db06f2f449d2522e3a4328450ee22c5b8ed2444e84bcad10e24e4582aa4395e24c9385322eab8439222dc7689d2e44942e23e95a21c4a8e926c70a5a46812b0c8a3a504b5a265c8af2722c852caf1d40b924a4a8b752c538d111a4884ac7d127226222a792523a3454b15f23a29caa8c5292bd9332b409a8fa568812568989104d98ac18568cb494689451131964a86289912a52d1d28d3718f1a24ac55c1a29b9224a85ba3e23a2d84d8c1a3a344a31da1864e9334b430224a55415e28c548a7972bc95523e9593925446a5a24a2e453c4395523e959172765691d13917258caaa82172768c556429ce90929434dc4589936c97))))))
(br 147
(br 57
(br 109
(k 1 0 0x0)
(br 142
(k 6 17 0x29a50c9993d15f2fc50c5f97529a444478a313b4dc5ba968f88f84a96a2f43191a5f411a22ce9276968ae89b94d2d45f85a93a4445e84595e4ece71921ce4f517)
(k 8 20 0xfa7496122255c7b1112be39d332860f6489d3106bd8738b524a5cc8f8d48e72442bc204e70af59c8f93f464af9374ec16a488b915e4589d8d60255435048999257c62829cbd25a4ec5791f4649b9360e90fa21c3251323e30c951222fc39c8f08b1ac688b90af20c4da962860a0933106d4a2e44cc916a52caf9372b424429d2d1252d4688c512d2961269b88f9132fc26ced096a964cd112b42f452ca31322bc3a88309344c9d9ce27659c4784795a08f4ec4ec9b45c74992b881725a8971da2545e9221e42d48d09323e5245f9172ae4cc3d8a1af623e2fd3b2b42d4242cd8c352cbd93b20c44c5fafa26c27a50c8faf64eca58234a3342e188f97e17e17ea587b1363f84187b276aba5a29655c968bda3e2fd5f0af95a2ae4193b2269b889892a865b49e8e932412c45ca30bf1ec5e8b539d63)))
(br 81
(br 90
(k 7 17 0x8314b4ac17a4ac7d494979572e20a5a3e44c9b94158c464b0889a662269292d4ac47d5725e13b47c9592f282b88e72bc29c508652e23a85249592558c2964ac688fa25657a2615eab92f0c795eb885f1b656943039d37584a49891b64aca192f22e8e8c9)
(br 46
(k 7 16 0x226057a6e3e89d17a1424caba12e99899899a268c84e88ca666485087d29a968969da116116648991da2b44cd1d0d61329d9ce0a117e32497a261534ac97a3222c9d92d29c4f4738c52c250c26cc945c22c2545e89d4b4d1)
(br 35
(k 8 20 0x5097a274558d1152b885e91a3b46282591f24a5ec9b80ca2c8de20c4687d1da55847c688a95c46b0539175ec7b15e2964449b2865683e91f29a50c9b94907d07d13c9292114e24a8b8509a2125244ed6442ac768ad1363448b94969c39d3305092229c7685f11f1ce24c2f88d2b43447d0ad1ac898a917a14d504378a91411ce279171ec4385753714e5048b936bdac614924a29c8f8d11da9688fa32142898899172fc132499252229b85e95e9582c9331ce45d1d02b49290e958bd13322629c928a4a2e62c9b156648db)
(k 7 15 0x2b4388bd0ad39c7687491a2324a84457323e534b08951d24649b18a1111924d94d1d23148987e08ea3e969110d207e9b9192262fc738fa1ce2824884893229c8b92617a25c29cc912622c688c52324381a4ad12a24c5e8af1412c64ec2a9ce1225f9190e71361ce4899223e8e8968494ad17a2551f04aa3e2f44ea6e474494bf0550ca5c4e709292d15a8f8950e74cc5399225a4ad1901411e928d12c2284a18e745d65))))
(br 51
(br 115
(k 7 20 0x8f22c284bf1262bc558c513315656a9613d484ab93358c0c6568c91061d8458f60792ac4588f1921565f86496a2f444cad5ec4fc2845a91614c16aa592620c5588f8f65251d04bd1d24c259111da2048988e956358c785b54b3225d49993d2f653cb182eaaebe9490b18a152d11076ada52454dbb14b6b454d2117d645651332ca8c8baa5a2964b45aa3a27a8ba561563253b)
(k 8 20 0x488b895a08f5c4b517205e4a7b065851f2d42d55314914d2d51326a0f288a560a1a3e3b4a7a7e4a43c863cb544d630306a196a172b091147d1d10e1132acbc9862263b42e450813c9d2ac2ad250999570f2559212f61a29e9064eca5ac631e8f85e8ed06f2d48f94b1d40a489e558bda264cd631634ec47d4b2b54104ac8996328448a964749d81422dd4b2224888724a13b52cab9776448988e972276c38a5ae658d1f2fc1168f88fa761223d91714b44c558db3240465f88f81897217421d4f55c8e8559862bc53c0fa7493a4942551709547c22e5086f23e5e88f850a2e344618b914e2ac8509d23e468979da23e06eac89e92545c4a49322236cad24447c08d2451f2862c6474b9186a496d24a4ec8b92f12b3446d96a9688f8244950c91332551f28426629c9544c44cb90a130c2542451f2263e82e95e12d11f5349d9254ac6496a0914ac3e97a09344c4acaf31519))
(br 87
(k 8 19 0x244ad04ca324cd1f26e2762b25f4888b7232488358fe23e9088f91a514a10832f44ac5098a14f2424a93328a2b447d572324b8ab09b8aba32232b08b0895aaea584a95764c9da3e11f52d251b64bcb509eac6a089593717a484488ad2e258ca094b06896a06b4aca10d12ac2565aa3211920ca09373144ac2d46b0f2234b889b2f4b70b3ac64652f44c07d27a4b45eaae64c928b54ac266a58de11155c3187d03eafa6843f34e64d8b0830ac2eac98b52ae12a888a62564984095612211641845a3a4fc358ad4bce7)
(br 75
(br 90
(k 7 18 0x318ab2c25c4358c923a1ce12547c23e95a9a32473b762a657c7392512b58499a260a1244b71ec1021ac4588d26a484a59722565f8752e215a524689250b729624d2b0f60d6b19330e726e4652107b2fc910913255703584d1923b4568268c90de2b25687d102a69222928e91e0fe2ae23d2114b44cc308f91924412aa59374743a824d1f2b458cc3192a18db)
(br 189
(k 8 22 0x11e11e46423c3f4ac64864b364744993b2c629e23ce70524b98f68988ea3e24c1ece7584020c95535132848e8c90d224c96896a2e2668f88d0c9274b70e709996e8f85f8a626a504a48f62829094511d2824b54f05051f2dd374441229689698652c605331ce7482964b4912428f88f92b1328c8a728230c5851750c2740c5164769722543aa5606893a05a4a97229c8311a14e344ad1b61a245c412e2324069274b912a14b2e4ad2321d4b88c95941545d0948ad1d2344b92e20f62e8db1f445cc30c906c324ae89925653c319290a139c618d121c4ac2646b0ad16e39c4c8f622e3445b91f1025588d0b93b4648db24557)
(br 178
(k 6 14 0x710951729984a90a059244ad08f2329089987b0d62ac2548b55d1f0fe5140fe958bf45c142a589d0fa2b4e715707b2b4479da04189f8f61ac951528f91d09545cb7)
(br 200
(k 8 22 0x2dca1911276a58c923211e7381947394206c5c8ab11e2dc9288d07b28623c7395a25a39d4f1da14102b096a9e8f93b282d58a7a9639c95063d4b2dc558a706c46845d2b1a236cad04331e5f4408c91b62dc468623b5b1244b188b0a78c52e4468750d12b4b88c911f1ce34487056a9e0d84b49530c2dc538ba172256a789290e344254c31fc3b41ac3d8c50c45581b07553c3b49a8932b439da30ab45c1729594f0ea29c5591608b21cc90dc2fa29c9516e2ac5688d1da488db55c22e488ed11c3a49b86489b52c9d889a821924ad19095911284a593b39c2568995622e32447d2b2322ac474cc2442b450a8213664876afa2fc47d1926e4d48e8a19174ec2ac9593b39d21)
(k 8 19 0x1fc266464969361fc2a83f0a60e74cc7690edd84a8379365b82dc56a663a4888fa1324cc8ba861372dd450872964ac6d8ed55c47c20d1925a618a586186190eab811cc91134dc559191ce52d331571ce90b4e2ae17d254568f6234478ed1b6264558b72440bc10c3b54b55c6189b1162ae2aea581fd572ce20caf82b4b52b0e731644c4acab14c45c968e758c26c5588732409ab4e59c3fa5a57c9b9214ac47cc92e64cc8988b8ab9ceb18f61020a125a47c9112126c504be92d1924192a2342849d2dc52c9982451f2dd1d0b69922a69696350d4f)))))
(br 69
(br 90
(k 6 15 0x4946884dc73a422fc2994b0f6b196111750c22e5f85fa324dc3c84a986484738478e752d2b0b92861f473a5e11a2fa7384aa5e45d1d04692a648db)
(k 8 21 0x12f26639c7493a29c2fced0ed6c455cc50d491d2745c8509ce3b52104891d1d24e84752d26e5c8a70b93b45e8538234914b41b0a118a2f49babe172345410f218623c538bf20c1d2188bd1026484dca117230c4c80d95229d19121036344348c30b93b42e4c52ac2f40c4bf39d7b0c912b45c768e702b1ce2fc4aca91924642747691d0a721c5487697238864936028b08b91a24948c8e71712862e41c51f23a3b4bf09d3246d862b28ab85cd2d58cb8848a824dc55847d5d0a13a4c90833142fc8ba3a17223e8e87e22e12a8f97a0912fc444ab39c47c314e711a2fc4d8a91ac21c738c920420473a5609d2849b8bd30d4f0a712b13326c26c6f0fa514ab8a18870f615c910570fc47c4d88313c21ca728404b28462a8a2441225091d18a4e8490fe5f82fd2b19254853ccb9422329b8ed30c5d))
(br 90
(k 7 17 0x28656847992296958831b613b39cbf04897a1a4738932c689897a3a04ed171ec2995f26e52c41ac62848e849a561acb909792223cac873a421250d6b19212e41ec73a2609148497ae2474648db2ac25423d1330c45c24a3e96144cb7)
(br 46
(k 4 10 0x22e39c7689d2fc5b85b9322f46189b)
(br 24
(k 7 20 0x25aa789687489697e2acb094322662d4f64c53d5f15758c44d33133090ac6a7a82089a5658c8ea9ea588b99246423ce70a12c61da5f8e70b9484222738b725ab891d2323246daca15a3b46298b2265048c8e7023cd10873b4739194aca18db64c1f4898a19da30c68a9622e34455ced18a39d630a11562dc9d88b936204548e94cd91090895a269b8bf0bd5f42ac7488b97e96889abe0bf44c8b91a126286b1868922a085ea3232423c648ed39d7b)
(k 8 21 0xc98569561563260b92fcab69d9f12b4842ad4b0bd5141ce958ab4cc2f45698617e0e7484ab386b18d3841a2e4d8a18b38d896770d2b141186b183da6628644c4e9361ce3b54b1a2c88db07b12669c45d9309318726e3d8c3156c785591750c1ec5f88f39d7b0ab965222a58a0af65f4c99330558bf10621c45c7b18652d411360bf5052117b61cbe93358c55c5b96318a9b91d089889a965588f1372fc4dd7d4ac22e1bc9ba5617e2588312b58c618958d612b2dd9b14326c5584752b2c6a5a5a05b942c78ab57c15a4d8ab3254f))))))))))
(br 87
(br 115
(k 5 9 0x30c4ca561131fc53aa22ac4584cca693f4ad1905a9262ac37881116628e1)
(br 143
(br 153
(k 6 13 0x26a14b2554f14f2b46191d0a48af9722b46291a2dcb51132b24b44fcad5042358915f2d69b85049b94b3144dd892ac1724ed552568c8e1)
(br 177
(k 7 19 0x1212ac5087d122a5812a1d49a92e5544291d4f43e88d1565745184a8c32853715704986731455d5f534ae8234810a7a565b88b5b44bc9daa210213f44c8e96e2a6b384bb0e5ad4b0c525eb989d8b913b31424d1d4dc20d351c25a8ae8ac86292e55c2553726a5a8a11525683597a2b254459cb538621c54826c959224742d96e2b25e4a9aae2ba519371863852d)
(k 8 20 0x29a6186e494909391560b6a794126e384314a78709590e129e95859d4d4e4ae85095a9091d52c2ae5541b87d23a4a8ad1560b696b3e0b7254a89190388b72555715638446922137244ab97a17253c59cb594f23a306172a791d25e628346c1a9aac8b3a3215f564b6aaea58a7a6a38444c25ea5a9e2be8e96e5a89582454f18644d4b046a3a296a79352d47091964c4ec8e88989e16a95889b264b44591928c16d0963848e94f2beb395708756459c65b6e2ae565a30ab2ae88a96c38254832721c29e84a96b4ac4f4850e12a6ab89d9464742849695a05ba5a4a9511564647088d24420cbd0c504711d2dcb593b2cea59b314116e3155104acb727611d4d0b7494b08a791d2264ac16d3b3144e5512aeaa851a5a4d432c8ea6e2d68c8e12d53f)))
(br 94
(k 6 14 0x29e0a58d64a89912226e688498318912542c8fe256b387714e16a13f4aca72962662d649a6e1334acb746416e8c91a8992d)
(br 137
(k 8 17 0x16e2723389f89da821022fe2feaa8629969f92e26a3b8568b6aaa9785053f57c538468a7855a7e36d552dc59c5b85ba82998468b398a5b56f2d425c5b8a30628b71975e4aa8bfb0e53d3f01f4b74fd5f0b0a9e534b5ace5a85a8ee21d4b09596e09aa9eb598724232c1969fab24ec4d5335042dc5d2de32e16ab38c505ab1e5b8a0abe21d4b14114b2dcab284126569790d62dc2a4a28b71223e828c584b71746589b1451062de8e85b8ad1f5350b723a20c5684aac24cc8516b16e9c94205d4d41c93b16e978535a513514c1fd1d0911b6344b708ea6a0a21f4b72840c69a8812aa1fcad2d42e42dc9512228c2a851ae62042d49704b8fa2d4ad23426a5c8d12ac1463e818da51020722c8a12d42d4ad15f4cc6898a9b8658336b3ade4dc5b8aab0e9794b0831331414bcb518a4dc31e57c9796a9585389596e4f5254fd19)
(k 7 15 0x25a16e27605492a9fa561d52d2843851907d2ac2b44b54f1324945594123452c5195924236c3b96727e5a8a78e12562a63849789d8ad4aca295555cc98a58e125eb78958e14fc4691d2c69b89685395a2aca08b526e4bd33)))))
(br 112
(k 1 0 0x0)
(br 81
(br 137
(br 159
(k 8 18 0x2d84986497a3982396a0e66594e284164bf0aa2aca58234730494734ec2e953156658811da0752d4409261368f8a125c52c2049b0731da4b8a1156348204ad26a1263a963192474958b7afe2829ca6e1a22b24d85649b2324745a9371525e8ab2565b8928d11252f4568ed24452c2fc65b2e29c498164b512552cc7aaa2f44942ac5095a314688538ed5554111d093106be868a6a2049ca6e0a15045f91f17755467065933504a58ae8b51a23b49c876a824cc9717a1da4cc344cb17a47c470b529d6713728247c47cab17e1bf47d4b12b24caf96e17a52c2f53b4647d)
(br 151
(k 6 14 0x5a8b9a8257c66d3715646433ace11959c64876156464a89ce0b547c59ccb08339d530b19cecf8a0815633ace21c53a6639d9315f2ce4dd2b)
(k 8 21 0x1f56b23a244cb292a9ac616b58d3931e08eaa65e5610ad6249998f1635fc4d41743a935192658bd0910ea58464b3a1362454931eb5af65353705a8c95349c92124a5649a8bf2a6b791905583fa9a9b953292af82a63e83ead69b8508b54cc0a1534a8a6eaf84d5375bc649194ac4dc57c55a664e49291939c59d3b05a8cb26e32473833956999b72a626a4dc9293904c2d62d53713c4d53b13b67c5059347c11c4ec1844a8b532ccb97f0752841a29b8d20ed1f44da3e23eaf92e06892e5092523213a6493321c32e4b97f34e57cc78bd1354dcb716711f1949a9a72be2ce5bb3e14914218f2d62c9962325e9394dc524b72be3f87685b8690b72849d8cb1f459c7311f21c6713731e32c438b3a7654c26e4b98f25659c439a365c339a72beb7826e2449710ea982d44b84b91d2653713707c3b1374ac0d8b5a666dccf89bade19cafaee0ed1fc9993739d4b)))
(k 8 23 0x52c23e52c4399f554ab93f4bc52c20421c8b47cb3a664940dd530cb056aaaa587b1565ec7f16311f52c6349ca661fcb68e2524514a487345c9e9372762aa52c8f891016d414fc538ed2425bcab9612c63894907f4dd5109d9a936e66cc693f25e5553346447c111102234972ce50d172a64bc50c8f89925e50a6e36c4b5331254fc2be8f93314326e5ecb793d24a2f699a2e64821c9f89947d1919f26e23e2b447d3725c9997725ea59364ac3062c65f93d0cb013a2cafa50936163164932769b84dd6327a959490a127a1c44a9493244dc2849993d50c9145c4dd2d2be21ca588b8524b0a2e4f44fc994dc444a18b709b1964acbda2eaa89b828517554b509baba12ebb92b57c264458b712aa584d95f09b1644dcc52222dc16e4fd3725a3245084b1324a826d1722c9aa668f85555139d1d))
(br 75
(br 159
(br 137
(k 8 18 0x26add9332761cf26a192929591b661d3b23c49493016d870d65a89b2823242965ed3b266aa8322a6a768c8a0ace0a12c23da6ebf9a716e1394ec508c30730a16ac8c92213716c7f0a12beb1859d3b0b52764643f942c689593b51415a3b41da95a9a324a13124ec4dd392824647491d5ec15f4ad4d2fe4ed336042aaa695f2764749994126e4944d84dcaa967534a093b2721da928ddac6122464474349252d44d87369c998f629a4dc649192965048e95f2dc4ec6d9591da47416cbd9330e61a44ed67534b091e16a24cc35244cc2fe5a8b658c398bf0b528258474af61535ed3709b32468cc388f13959c9b8b752d1f0d11412545055523212a4688511d4dc24a4a992095099464a8a9a23a9a9391a2494b50a911d1612322c96a4984d84aaa22723a53507b46468afa23a2b49c8b90932a49298a36ccb)
(k 8 20 0x2b22b43392110630c4887313629e9991d09bac62ac2a8418ab46425a1cca58bf232ac9721b54b44acbf192a780d62348cab220c5f8732e4a796a0b916e0e42a8a10e2464951322344644696a3b49107d0b918a1593149526a2dcbf9392d42549b13216c50c48aba30c3a5334751f1335143145a862a5657c2b5512327381562849105351d3141c96a49424a4d8ad17f2e52147c555330c539c282aa89d1ce4cd190a7a3e958db2ae9d89b88e896a7650c9b8f20e74f4c311f2864f4286aaa3a39c30d372544dc23e5a93b5542b5412e451456461aaa2f6a08c927647473a420f632c2351d11f23ac593b2fd17))
(br 165
(k 8 19 0x17216e4396324a29e9b8c34ac4d91d27616e23a3241d4b19350b52665691d256324cb09a96b4ec2b16b05a8ba65ac20c324c50a720592d64cccb1924d5491392dd370658264cb0ec319735ac2b41f5552c24f4285490398c662a724945252b53c53d5f0c51332561fd672be2d6768c939d13092b2e4ac245b70b729a244a98ed132898c795336e4dc5b1370ab336c38b74742545ad6725622c99a9e0cb6643b88f0548914448c94d59c465970b9226b58254914dd3b12b2321364898611e266509ce13b314134b90629328985498612a3a95d02da722a4958b70693245acb927444c6291a11e2e4ad1da908244c329e21d571131592e4a094f1415449d8b0a3a22623d5f09950c44c316898fa2e495837a3a6289da32072618b72d51f)
(br 153
(k 8 19 0x7381928e8b715250c331112ae9da7a17b2869e9862e413a9692b2860fe4b4b511d32433a8e9774dc7392a04daf6968b72920795658918a50c55826d5532473b3e14309baf64d92a08c4744d8ba4ac4f45fd7b4ed670aaa3a50cac89da7a39d2145c4384ac59d2d26e5c896a3a2ce738739861360ad25aac8aca765c8a69431928e86191d6b42b25c84b5594d56b0a98c34b48eaea1862448f1ce4a89b8a123209b5653b1522dc558549863c84acb9122464464c306288b2844749511a4d86291911a26c4e9391dc22e6493725a53cad09520426e4a96e15a558648b92a53d0c31ce17230c4daaa464649374851f02dd7b4dc9a8a6996324559490ab17b1ec6582ad411323242b53529ab5a3e09b8c92855f53c30ea795f4ec8c82e94d0fe4641412847b3b4558c919673a261ce324e9)
(k 7 15 0xac82569692a0ad53ca297e8b8872be01babe5ad592aa2b2a0a3e4649b82a51916a5044285a8a945c4648b92127447d3730c47c5a9191865149b88895525a2866184a8c31562b563155515171da4885649ea2e3143988729e4848c9ce17e4ac2aa495174b4648a89ce21c6d856a424a49a95f2324dd3b))))
(br 153
(k 8 16 0x22e26e9691926c54808f2545e8aa95a5384653f494c90a9235130b387b2964795726e47c8b96a18a2968c92d2dc4645b97214e618538bd39c2849684d45a8a9564c30bd1728c8c908309b30c5a84da6e1964685aa8a3256315614e45c5a850dbb10e52d3709532455a3a11f2e4a2831986a78628619422ac4ad1939c8b1170959ce478a90b52ac438cb043a562acb71371924d82ac7394b10e53ca4af64d4af92523230d3b12b16a5c85b89b0b726a5585b95f1551dc53d4b26e32c6196a0ed5048713f25e8c823d612765349c8831424bc658409392ace744c7f)
(br 159
(k 8 18 0x9587730c2ac4da2e0ce2563b85084da424bc5ecbf45c9d9720b522e5f93718620c959ce27650c6598b1b652c95a3a17a0ad4d426ab197b24ccb10212a2ac658bd0a5a322564e49b92f276aa82ac932be9296a0b52f4a10bd25657cc593b604770a895f2323b47752412b23c5592f0776057709594b1dca7b6e156cb862c770f64bd8709b8ab2d44d8bf18a6584e8ce2385e8bb9422b8a789112b16315f5ed8128446452c4896a5e85f8e65b85fc2ac4da5e156a6a762be5b93713b19d4dca597a0ce29ac192f27652ccb05aa3aa4ace8981772fc5585712b29c39972ac89b0555595dd1f0b54dc14147ca597229d4f121097aaa5251d17323a4bd631415642d48112d5ad1705aa2e504af8245174dc6489b232a28959371371528f84193716a8b83c956464c30a118a18a8f91717a2565391939c8b)
(k 6 13 0x2ae97aee30c2325549c8ab95261a3eac82b8ab10e16a61a9e23e9b8488ab93725e53d2b51425e5a8bd1562a28f85b4a692b47cc539c4dc4393610e39c4dcb51864acaf96f0fe5dd1d)))))))))
(br 144
(br 141
(br 118
(k 4 7 0x3242851f44c9b89da8a0e65a92d)
(br 106
(k 5 8 0xa18a75e4508a2830d2d5e4928ea3142bc30d1918a26c89aaa1554b459)
(br 142
(k 7 19 0x25c50857b0a2fc2545ca5a3247496105aa968980c65388b186a393317a0c3b3a8996aaa888a5e2da0cb44d552863a53f04baaa8b84a88ba8615d5ec468b71724d98513a056a2eb29431962bc5e85ba26b0816545d6116e50b122c29a89a955286b684b56538422e332aaaca1cc9d8af10e44c8888b84baaace888ada2d22ca29e889425b48b11723422cbf1132da5a82849b15ab098a3a537)
(k 8 22 0x14222e25a2f5192d42a85f0d2096a325449c8c916e2f4b51cc1e45a92a1420fe25a8c823299a5a5c96a1c45b92225a1d48d10e22e18645d2510e9d811a8c8a912ea393723e11914752c5b84692e5a8bfa3e9694f2225786493616a2325c825a5c8a12d49110e0c94949b2224e85a96d0af2761622b2d098d51c12a5e93a5e51944c25c444bf16a14d26c5aa7625a6189695e23e8989697a5685c812e5685baaa13a9ba262721d4c325e26eb1945018c4b97289a8e324b52229a84952b12925e12b5644dd4b2862da9f8578bca82aba4a27e4bca7a9a56892a8a2748c9c224a1c228a44d4d4acae8a2ada2561e88d00af595474645952b5149c96327653c8b89b8319452d44ed2510e8985795525612e92ada11a708ea0ab92e2da4d89b95e2fca394f494aa88709bab2495132b4c5))))
(br 137
(br 147
(k 8 23 0x14702d519494569351aa0ca2568c8e915a4f4bd1192846db1e14b2d56905aa965584d8830af095a4a5a91916351d8f5042ac5e8c7906e383a4733244b8bf0bd2729b85a87304ad4b2d463d191aa4dcaf6ac4d416a324bd15a2e5251aa3b5b9014655a4aa095d12512551c61a963165ed350ab3b49ba3e0ab17e628b92f20ed58c29e95a969281cd253249ba221472829e91716a27a2d47f1530b54ac8893522e4e845c7b2e251ca5aba162398929da2f42ac3595e1562c64183b0d65ec9c87b28ce7)
(br 87
(k 7 18 0x9a98a16e92816e51d25314296628a72ce53c949690c55054d2a229e296a38971474ec1acb714147c53a6a0cb4d53716129631eaa8a79512da4fd4d474b514d019ccb314314315252fac7a8e18ab385aa6e4f51911d2f463c2a45e8b62ac175113541c46282714b0ec4d48e95618a4d46314b1fc3152b16f464e7)
(br 153
(k 8 17 0x9c830c8b9ce558bd15a2dc39c63c7395b52c9c8b72d41ce15a821965485a84da7a26aaa8aaa3a26a27245d3d0508aa3155d1352724444892b47432c7f39c7684d4e74949709b16e0c525c2f4b75ec1fd511aa9b8538ed26e504aa89116a6484b88d18a3549e8bd0974aca58c94643b42042c82c95a3b49715511912e4884899623a4daba11e1fc154628ad1da4b8d513b2d612c3d87f5bc2de4886292eae8561362f83b54b24a3484b94b3364ec7390e14128445caa91d4dc558e72569c8ac91932a4dc494c9156548b528c1da474b513547c5b8a72822144d851d252f4276a591923e45cc39960bd12a478478ca1644ec4b99613b4d5673245eca89194dc495110bd17228e488cb0fe21c5388305eac28e84194658c4d53939c73)
(k 8 20 0x464b526e276b389b89b96a6585711945c1ccb706593b1725a8a398626c2ac5f91925618a6581cd3b2fa2e4b512b1924ea4a18a16a504c3a764dd4527a2761725aa3a0ae62c1065c96d2b26294523a17923e92935122474b513523a618c589d08a1428e88e98a0ea4c92539d4b0730b71ce05d4b3b4970a0a764645b8a90cb062996a095325636c28a628234c513a928ad1da4753b02e4c56746d92b186aa83d81225a9962fc50b3a1acbe91925618c558c31b6c981c9350bf1422ac2acb90732d4c5043a4a2849e9112b48e8c31251324aca89ce10e39ced52c97025d4132cc78c911f1ce1ce5a8ed52d6319c3242f54b0a58e6628ad1171ce8e8264c55042aa8e94e14c4fc4fc4895a2f419d51cbd464558e74946a852cad28e7688f82fcc52222f464a4a27e4dc5314e2ba3151d1aa2227684c9ce0c92a25e91f1ce8bac614b13b23432c9da6a2da928b709f9964ec47d4b31445ca3a32398a12d4a3))))
(br 139
(br 147
(k 6 13 0x3242b42b5431725e417a4896a9284897e0aca8e5ea3215715b16a92a322e5450b913b464a193d314494ed23a11d05c92255a8620c50d331410ab50d630ed4ece7)
(k 8 22 0x5fc0c6bd86e2ac5192e29e2d85f0961cc25c7b0ad28e20cb914f32c2d4c309c9c245861aa618a12e0bda9e4b98a7089b25a32c558bd89710651c969722722d4618bd22c38430cab19324a4b8a79962ee2ac5b17b12e24a5c9361862a44b4b91c226c4893919245aa606592ea189ba7a8e86ccbba3a2aca34fc29e4fc9494d25e4e46494755c4947f09727251c6489b514a184b462a7e55422d432e451ad614f1c22e26185eab22868ea7e1862aa8e8a91c24595d56c25c7688c957186a382ca709434947693d10a5743849692e4dcad12d3243149f8a11929c91d4ec314968a1a4a0a08de9285698a708a1a7217247c928bda7e3929d84b98625a554569253845353955c5ed1d13b04b49b18a9ba3a23e5e49d93915a4892528d631193265bc9d8ad1572c24e4a198617a172aaab253415a488b7232554a19394f458cc5155354768a38b0aaa4bc2f6738ae996a1862a7226e50d3d09515a6492d47533))
(br 142
(k 5 16 0x1bce709b942458ad11a11655845aba2ba4c8bf14e30c64a4e2f45a93f)
(br 159
(k 5 13 0x2b2aaa3e23e739371594bca28c946423e5a8c524a4f52b0e749c568ed)
(br 136
(k 8 21 0x13d05c9aa4ac9a9274dc0a33b49e8af284c517a24e9283153d1414d4768494ad1422e49a8b5850997504c511e4b87947c056922939da2669e9451724d42b4c515e354ab0284d525657853cc52e45eaaa05ec61a7a5e4ac8136ac94f5e4b9354519424949d8bd15a25c95a5a043a4a5149aa4e5bc21d57146244bf05089729ea59632de59ca393728629e2c614153d2b272b68126959395b4ae9370f62ac1623154f26e4593a1561564e9714942745889a26e2daa58ba06f12b4944dc8b2757d14718a23c5f8a594676a4e4f4aa82c42ac4192e628731694d44d4a302759353ca89370e6574518256a79635b462c55abaa188b12b4cc22c284ed24aa5a4e8f9ce1252f4c9)
(k 8 24 0x15614f1bc5389b9860d64a89aa820ea6292f23e508bd0c32d4af15909a9425789d1da2d49292f18a47c8b03f80c69688b5e48d27a15e122458a913350c52d35284559aa0b747c4a9554946289d15a5c92b137062d8f1569e945505271464ec738e112e14726eb291f28a4ac51ca297549c28e4e87517b28e9397f5744ac5851f31455c93ada26647d5511a534147244bd17229c6185e93a3853d13326e4ac8f8bd0952bd2d05e8c347c5c94516549c70a9608f9ce99a6a02f49d15e2ac11d6d49c4b96f25a5740bd51d272ba4b533051d6549c4ad572de5759b39c5198d2fe324aa94b26e9282b270a5e172a38a5a5623ea68bd24e4d49296a26618605a98d0bd4b54b08b56c54a8a4cc61a8e5792735519)))))))
(br 118
(k 7 16 0x28a5ca2236c51897855491194628194429229d875032a5a958ad26a50826d2d18a4952709b09b1728b9352344b42e43a8ad25650a8222e5a82b53b0ad129554b0811c7d2c22e44da6a2aa514cda56222a59424951302d9425844894525a01cd7729e9d91f44c96939494c9)
(br 106
(k 6 13 0x13b0b54954551cae8ea5c42d450aaa04e83b8ea4394203a87f564a1286164950438ea4647916a96892a2628294935)
(br 98
(br 142
(k 8 21 0x14725e04ba7e60c958508cb4cc27a260a144c631a51dc92a6e12e4582b850a6e28a44c958a125c44c7f146a580b2518b71629b8499422e497a2e14f18f2da4ec2d22c94560d3716e89808f1721e95b5246594b44cac8bda9e12e5945087f15ebb8c61424dd2f04ad5512b524a598f44c3da8e15e458978ee49c25c9b8589591422c6285371ec1c89ba568b96a097384139164e12960595249294f256899260594fc9b8774ec438a12fc2d29597b1134cc2aa9b87728511)
(br 146
(k 7 13 0xad26c256898e11134e45685189f86316e898b1040a9a4a8ad2bcb50b508ca4e28c8b8a6a263847502547d4649c844c588812bc5c96a2c82b513274970e115a4ac15a16e25c934fc4392b0754ed132fc25c5f8514579170c0a7e89a8e17e465351d45fc515130ad3845caba15a45d6301269fa2645c75136aa856ad2172464578e14ac8d)
(k 8 18 0x47c9f8b289a722e4232aea8a234b6889a9a19d5e45c82584ca4ea291729e1422fc5c8af12e1322725a83ea6616a5c8b28989c9c214214288ada2352b04c94d0bc96a1265f86357416aae9592924e4b59331742d46d06d2851307d2e444c7082fc5aa262841f45d1729a89c941535450650a29425554d0a91425fa2214744c2fc09ea39871a2aea8a4ec575271c28c817213c2751c52c931475549385c895a8a0138da18d8d44c93a6a24e2845f8b95b451c99824c5f87d44caca6a58c70aba468ea17e30a4ac644aea6e26eb688d1d25ac5b41f49717349c5b54903e92e5796a2845053344cad)))
(br 94
(k 8 16 0x2549d1392d407d16aa2a4e3a85ba52898b10de22649c11e274751865a84a927192664aa922604b4830cb515e1f4439132de2a4c0a568c88c8a19929b8588a345c45c688e924a12549cb509292b244538438939221222842855925429645a563a41f43c96261843925325190a110a2324a94f22e192aa9251861949b093945464aa95e968aa8aaa262a221cb2992013d372dd1305526c146aca86272b69272842525b8648b724e8b8710b616237a4a14e4dcb29252b44dd2d0938551551d44e89692a508ad44474a3a1922aa3248b88509b4b474a3a50493857cc916249d2525211d254b5012a1f4751228982749124e4da4a8c81d5192bc8d)
(br 90
(br 146
(k 8 22 0x22c51c3846194f25c2b87724ea584889d09597212215e1b52d2d24a89da6e28a5755552c64a322765753f12702758b28abba86385170b192d38446470b660e62c6709175141dd3b29e28e2b42549149c45caaa3a5f8514b4a8625a1f5190910d082ba2ed79794b48fa4e16c0e6968972727088c895024ea688d2551914e9591d272579620ee25408e8c85b23c196a389f9471924746e5394d40931d4488ee254648ad234971351fc11ca714707d12247d3f2dc06957f2824baee69c465874fcaf89f96e1d81648e91e08e408ad12a1fc16ea391d1dd8f0b7276a78d484e47351d2706584d47f49d690b6196a794727295812616cbb8975cd3f2d624eaf94f08c8935754704705b29ccb18c23e2048d1262b2505270594d4235551472568c84d4972b4464a70932dcaf44c55416e8e94b2723e85b48e88e8fa0da1d54515e9fa26518db)
(br 142
(k 7 18 0x23972524384b699d286a795f0ee29c18cad07932e9b92f14723c9393f1425542b29b8695550aaaba254565394dd430ad28c214554730ee5892f04baaa284a18594a49615649796e25a93a568b84a89f83b91a36c2bc631424d49715b4bc15a52c8d1420c62ba13f2e4568b63248d29aaaa8e08d2beaa857caa8a15a59d2729b82e55529c0f6a48930d22aa2da5095e0fa518732dd13)
(k 8 21 0xaf04b92714b51d3f18d5244dd7b14b1dcb182dd372da2bca2a5632a524c944c03b47d2728a1d46494725653c2e4959c24ec2e470a2e16261a5a03e9424aca485756d2b428456ab29a89107f15e4a4458a71a125cb92861925b94f13745ca2aaa05a44e95a524bc81d47d2845a5592a28988992b5153522e2562baaa847d130a8a26594a48d62fc5395a5b49694d22e5c929122a0812e0fa2e42e48b1b696857a760fa6189f9490af63d131d41f43d097385470a3a5a2c85bc2dc7316f0ac9993b1b6a38578e163455c970975fc9113503aaf244cc32ba29656545172694a6aaa2ca2442be9388f2aaac893b3e5b4b584b9570bc92a9396b30c9a83ea263845b44b85f8594ab9131d54b16e9a92727ea2851d271c244d6f4ac0fa489928c816d2b2bb8c309529d3f1162aa3b84fd552dc2b54728a524a192b4d41135053f11656ca495f2564b5270d21864891717b38539)))
(br 140
(k 1 0 0x0)
(br 86
(k 8 18 0xa23a5651d444ca111a2265745b4bdad22c5551b69b8658af2a22744992a0f22d2444951462ba5a5550a731e9a82845513a29c912fc2d24b89394235e9a88baaa67c36d7b2a242816228628461a2232aca0a7ada1429391f594468ea3a46894914945c2864ad7904794325d6d2922347491f17945c9512b12b25c9782764b93630c5ca2e25645cbf137234a491f0b1296a1aaa1a2554a094923e1729591d26630caca6a29e1f4db4b4095aaa5251107d136898a4aba10a5442864d9628b8aa94e2269aa3a6485891723e24c25c1228b9629b9692aa0e125c498af4b425a5891a27e51c1bc4986325c1ac5891a4acb492752c3062c4a592e5188722622e172a191f31e1554d429d6d2f250c1b5274fc4384789312e708aa88b95514446a3a5f8588a305f46598d5a53f29e24eaf89fa3e8999217e4744dcaf36d25)
(k 6 16 0x14b26e4b42fc25c45cbf1133249692a4d549088a8614b325131720a345c5855926a09aa5991197614d792f1c144d3725a0c32ba524899a54456d28432449c9ba2e928e9))))))))))
(br 141
(br 112
(k 1 0 0x0)
(br 92
(br 109
(k 1 0 0x0)
(br 137
(k 8 19 0x2649323e19b534489630c94748c8a48cb4ac11a1fcad0c211f2b5511a1244408a69421da082b59351024c8855dc1645691919212a3d93a09108258cad23a23a4a856992c3847440b0e24cbf25c2824ca5e07f0dc358850428d60f4d484fa824b84988212a126a691d020926619960a65ac9a95e0922aaa697e2aa5349591d2642be4ed5523e0fa9a8a92b53714d024497634ad0fe28418f524934ac4acc30ad2fc2563195e256292b094158c584ae94123e284769329385685b15e0f63388502144111a04991a488851643e95a1263d919554a7)
(br 95
(k 7 14 0x11a4c81348cab20f64993503f9329492d4ac244544994741ec9f91927c2b2b0951282132d083da32aa847d41081050c912f60ec7f07f4ac5909b8b23989f24c2aa3f8b609116ca92b426e4d47f03f9323b84715245c504488488932b4618469324b83f8de464cb)
(k 8 16 0x26e2d62cc9908b1324989b93e09d9229b864a9e4ac1425046d11a53c769322a25dc245912c28ea9629e09f4dc95a5e2823449723a5689b86dc9f91924c9a8ed192a59961255dc978a107728a23e9790aac85681ba562cc458768a8a564c8286ae93552d1d49c49c7b0c6a6e8b8a88ad08114424d8924a0f62cc4090a051644cb15f18423a30ac22f209711f2154d554b08b0b625085e4aa8af13a3251f10245cb082b5ad4954111d09349cb085689f0de338338ed26a4c83b49913e3b84281fc852444092e08d25c1525689719ca29630972454114f2a2504474a792b27e4b93b03792e6189b9260971bcaf0ed1dccb52c2449585689585693eb089104f86e32c5693b644a8a6e08faaea08ce2a24aca0a2e49d2f14b34495))))
(br 97
(k 8 16 0x4785b51f0f22542545f89d5648115932c2fca90a491f2fc9906903d24e8983b0810f23084f91d2545b49d88ea920fa8f97e296465595440f425c9b84fa3a899190bf514204690971161641851d13a4a8ac82c8498ced08690cb4ac5799115a3c9420fa49ca2824cad2fc508991371a415a2659528a3c84c92aa082381595047f554348a213230845d5908f01dd4d564951962651918912a2647908f1f40a88b2be9591fc2389b8c6aa84792744c911520bf46432ca90c617e32d59063254899420b891908cae29391726e0511fcbf254910d2584898a9494bd)
(br 87
(k 8 20 0x4ad2705991a5686113e628296938d112f226ac97712a5686f2042b41a43e88b3441414bcc506944c8123a9b87712e0568f21615649b9026292d21453862830a562b453c18c9522617c3b902474b70b31a24bcac91323e28a3449d91d2b247c89aaa2828c9252f40fa2146307f1ac598979a229c4dcad24418a4f83f84098a1bcad232102898568ea11d14930652d2b3141acad1225b94209b92a6288d0ee28c5385092e22c4886f32c5548f8b323a24499)
(k 8 20 0x5b83d1926285fa8a1a458d275442b44f83146927224e5694914d1844e9920d22882c90230e5244d4469196349395d3625f492ab2a084b8c94743b96108faaa7684c851099184505252f45549c85d0a1149050b1689a9a6242cc99464b6823ca08bd0d625c3ba262ccb88bf4948e8db018d4b2dc4bca687b143474c90a4a4e5f8db07f2862865e83488f10a474494a097a29250a4e23222ca888c8fe32c3956424a5e89388c9433247f4ec29250cbd0d62848c864a3aa282925b93724e5e89744c214899524a8564565191749c8853b424e9795a4881965080ce50891254b711a5e8ad05b8a08284912dc1cca7534244928b60912325bb1e5e91f04747904896e508a0a325e8519520da4085e8b69b8670499024ba2612b171244c29512f42f479102049571244bd46424c8f95a9382724098a272a0971095244535191132842e292a4e10256a763e8d1)))))
(br 81
(br 139
(k 6 15 0x468979431f4324568a113918a3e949286b183f89d8fa5246592b12c50c62a664944eca8aae095554a49331522dca192515a398a4a4e15a2f8d1)
(k 8 20 0x7907d0a12a24bca083fac69b8658b79a24ec1421e53704196e689251f53f0c90732723447929c11a538d110c0990dc8c8811a29b8a102e26e4bc4724a0e65b93a09d8a099254c1f2c29f861132204508d125c5dc6285048ca9a58567090ace8f89d8834bc5047d14227e688ce898284430f24e44e925032c55a26b193f2964dc92a5e0a89024693f0e6494908a10694e51f07f1f4e709f09b89b97a898fa29c5f13955c27447c2963992f1562c63e868a5689a9a2263c8a6a5a226b095711618a3241929f9ce344458a0a5a9283e8be1ce8e862a869385354b083097ace3389f9a25bcaf8284c527224c314794dc2829f850a6e4089f94e8989c8899a258444d4d24a5e84094b55c1375344dcb7296688792ae4bcb091d49c4ec8992724a28424e2b47911a204672ae2dd1f0ab24e7382c8e7264af))
(br 87
(br 101
(k 7 16 0x10a2965044ad6b2c24641bc468a14dc9297210a5b8a711926a1352554103392a50823422c9b8de574b94844646b12117420cb747c2ac44c8d4bc15a4684692a22c79044c6d91a144abaa24649113523e36c991192c64bcb79552ae4ecd1)
(k 8 19 0x81126284b91194dc938959ce2cc4651f062c4c85639ca593727eb5825d1f2260854ad271b414e89842a3e49d2f02e9a247c908e15c42142651324e1f8db49405c95d4bc50a2623a9393247c53053d2f2149389326a1e4b39592420994bc628e12568f8db09393273aae1a238539023425a93a561ac9aa3e5c8205213143c816d1f0ce29c93a5e36c11aaa91f26e52c9393512f34459ca0819d6752c49d1f1425554d0a092712ea69370a624e9798a8989585726e2d66886892e29d3912b24e234ab92525e7395a1634bc2c6a5a4e0a10ad1064098a14f14f16c55877315591221ad1f0c54746d94501d8d65ac20c938508ad1ac8112b4bc62d251392ac4e47917a264488db0ad18a2443984194b2564649b94268a26384b7))
(br 147
(br 146
(k 8 18 0x4ac2962aca08c544c648db2769f84e9ce4cc18a3e8274958d12b4b91860621eca19221929992e22e2b47391314b13a36c9761c20c8989f9132b455d1f17a2dc57c8558c244b1897a7e13a648b70d61923d91308f1a2a5897b1a36c730c916625e73897956322a585054b47c254d11b6968a5839d2b11f1a25e9222e42f56315906b20485091097484c91b64582422964a87b2445c99222e9588f848a5a30d63062a56296649410f6898489a211727e9582e45ea82b193218f52c52d210c3054b1a5c855992a0890a561132e463d4b2446895a36c1228987d2dc67)
(k 8 22 0x1cc958428bd1a24891d0628b91a2a7a5e02ea921a439a9a3449708996e3445cb1205e8fa5bac204b9221cc508bd2dd43073a9e12639d130970a88ed0feac92925ea5941121324292325411428ba862e639c9d8b627639d8914914147c47d612263989789593714147cb90f226e61aae2869689785ca2622617e4bc505132965b452d6118a30c810c3284738ce0fa5041f08107d44ca08c923a2e49d11301f2e424c8985c8cea483105fa924e8a5ada48852d6d14b44c4894148468a9a1424bc4dd5723e584a1852513314b72b4464b89160e74749a93b0504b90672045095a27411f2e4ad2fa4888b5346d839d63039ac625e1cc488cea688f44c44cc3056a2e47c95a862dc99))
(br 153
(br 63
(k 6 13 0x2b432cb911739c5b9250e729e11e65a5e4ec1964949ba7e1324e8ad06594d4fcb589d07d4e49712f1e42ac670671392745047939c1963e96e898e1)
(k 8 18 0x5c8658c311e2b45548c85c986908b709559c30d1d05353b1865c88f16e4754b0aca422ea3e1967388f92527211f32c4dcaf8e71ec39cab58c19d610e70b0a6e57c55ac6a086593b16e464535254fc2b44d53916e4ea261862b45ba5a15a0c3484cb16e8b8738990e74bc30c1d4cb1214943e8ac9222820c332caea425c832d634bc32c97a3a8f8564c325e2a44854311d4e51722c16b4bc5b8ad19623a4aa3e51432c5b8a92925151727608b0f6204428b32549294b2761252548e88b13e23a59a3e5c89d856a3e3c8a0865ab24749d91711d26e39d4b0672b4c30a915a2345b91903d0928f6c785b9221022d846996c08c78f210232c6109c99657c5752f13925e56865a9a09b95f535554fd4113911d3145c9190bd2dc9293f13f53521056a8226a4642dd7b2423d881296b0a26398e1))
(br 159
(br 112
(k 1 0 0x0)
(br 75
(k 8 20 0x8f8ba4744d4bf13944c8c87f30c6d8ed264348a19221f417e4c864a2647cb9029a8f8ce14d47c7b2e447d1d11f256b088f8911a21f4494909352a2344b91772be1f450ac289831468a269c824490a9a4e4a5ad614f09aa9eb193b2e46d93955c1228f8a12424dc4752b12117e1f5171b6a195a11322e6287d1253246891e18646461d4126e0830c33147688c9922aa3591d25a8f89da82ac8e712d14f2760da61a4217254a2e11d26eb185ca7650c4b52b59c163186ac865cb92729d85d0a91ac30c5496b53c4ec61b6e152b3a3e5dc9b862a3a39d4b1210c92fe6287d0852425c85108e9722a49105cab2508324324c5535410a9075324348a10fa2453915358468a260b94ac4651f14328444d1d07f30c5487d08d45cbf1b66586588f9223b4959170fa344b7)
(k 8 16 0x42a5e1966191d1324942766284ed252e4978908bf50c4dd1d45c4bc5084c8910b0a6e26ea69264bc12230c772fccb0bd2724789a94d2b40fab38524ad30e5c8c317e3385ca4a8984accb24a52c9d89f39c296244284488d10d25e9490e6898c51925b847cb908b9722b2649631b652ccb0c5a2e22e244cb2966182648f99695831458c8b93530c9919611726465a9e36cac8658fa19648a722aa5848c94336629cbb91724a9785ed170bba5e524b193732c6d82fccb47c32d4b12f4ad1d12f24a08ea86aa92d0e62a51723c8b)))
(br 63
(k 6 17 0x244c3062a261395ac4795a0b925639d5132c32d2d28605c99623c4c87d2769585ca2e2749c8c31c2ab92e05c92113a4b8e71b64dd5709d44c70a4a1c25b92f)
(br 165
(k 8 22 0x1c230c8983f0992bea6ad612b2e470a8623e384b708f93b2e48999639c23e4ec9c8564749b88991f0fc9581b9551864d49c96f2ee59c2e5372522aa8e82354d2d62d6a79391520da62a2612273996122192658e723c2e49588f2864e4708628ed44c9903454d2c24e5131c25baa217327632cbba262562c6658568cb4745b8a894144c70a3e23e7389d91325630d252ae11e2645684c92544c5b8db09d97253cb083ea7255ca28c31ce50ccb61c670504b947c708c311d18639c9d9962dc6da5a23218a344ad11e50c20c478a10d21a2568e14e41f44f0c3254384b727453c2e4a19392144891d076a5e2e4bb8a928a474991c211e18a4749930c08325c4ac3149730c48a3e1729b895a8a12e8e8c59ce25625d7732c8b)
(k 7 15 0x47c5f8618bf32c4894311f1210469924655912145c47c9089688322eaca561262524697e658769325c88f86192522e908d10d62543987d1229c85c80dd1f25aac8731554849b87d0289723445084a9221529087d45c5649a8c526e9d95a2dc708db))))))))))))))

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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H2_R1.H1 := by
  intro c p hlo hhi w0 hr hb hs h3 h16
  have h1 : 104 ≤ p := hlo
  have h2 : p ≤ 104 := hhi
  have hc : p = 103 + 1 := by omega
  subst hc
  exact one_case (by decide) closed103 (fact_or (redAt hr) (redAt w0)) (blueAt hb) hs h3 h16

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H2_R1.H1 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H2_R1_H1.result
