import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H1_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R2.H4.R1.H4.R1.H1.R1.H4.R1.H1`: the innermost unequal reflection pair
is p = 106, the pairs inside p are folded, and 4 more cell(s) are fixed.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
The reflection step (`foldM`) reverses every lane.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H1_R1_H4_R1_H1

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
theorem closed105 : ClosedState 106 238 ((Nat.lor (Nat.shiftLeft 1 105) (Nat.shiftLeft 1 113)), (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 132) (Nat.shiftLeft 1 107)) (Nat.shiftLeft 1 117)) (Nat.shiftLeft 1 115))) :=
(br 87
(br 142
(br 108
(k 1 0 0x0)
(br 112
(k 7 17 0x2561722f4cf975242434cd89389b876afa365b93b23254c5f80b70ed1b0a223643850a5a08510e2044f49c5382152d4649d09d234242554a992d2dc2dd1930e04ec6f13d8f24a23d2726e5ea5e0b70b72e44ca364e49284ea5e678968b58cf09ba924c44d84f9a29788f1668d8588ee29c908bf04b336938b9068a6e2e49d95324cb5)
(br 137
(br 138
(k 7 16 0xa106798e27d1b0a14e431ccb12f0379734bd612422ac264ac99e26e20c32ca688527e1c43d0658674dc9f942050b1e4aa5e5b84e91a19e629720cf0de484b90a52ac4f87716e27233ca114e5a848c4e828afa1e44a85b8672d4b9a5e16e0c2528a592a2742d426a3e96e1642365193a14632c5b94abc89a89198e16e9cb5e9b89b8a5314d11da18e0fa5b8c889b98a388584b71465c85112348425e5b899344bd)
(br 141
(k 8 20 0x3ea6e6290d1421bc688b90a12f21ac479692aa2d25c8494644b52422749f15b28c478a53142e46f51cc712e29cb7828e9b97a5f95f0b494d0c500d98a5a94f4dc9f17265c2e44e8a50c50c52d49f51c155544b905ca6e31d5d2720c71e4c50cd98e9990e0b48de4e94e05e8c51469b8b51764f8672be65c2545294e31cd14bc57c5e8418af9a22e59728e5a451caa9651455e44e80c25093a0fab49729b84182756b2e4868b114a2846886896a6396e060d352964ecc50de6387117a1722842155516a10a10a555330b11f4215252421c4c551c0bd1393142c4b50e43145a8ba4289994f1422e4714dc2744d94e26e4bc274b917a8882d44a8a3aaa444b90fa26a1bcbea622849901483d11a5c8a10d628c868b52dccf)
(k 8 22 0x1962629c85ea220b132c18e9c91128cc51ba3b419e232ae863a4a5ac5593a1732742f426c9d31c275874bc056d792c45288f21aae8ae9253149d5a49b8558478979724e96e32c2842ac494479221225b89b85e9228887a5a4a883445089292f244244b70f58104f1244bc2784896e09e315111541462789916e21aa59111b42645b89b2224b89b89292209e978971e45345089109f26cad93b0762d625e1d89b49431497a224ac25c6e888a6e5590a28e25e5b97601a98e62996a2827cc70ce23c66c63a5e18a658a71564dc0c25e84a89f8d6688509961961ac672dcb509ba96574375810a398a658bb48414226262a8e2b630eb9a5e19e28e5ba6e26e61ccb9470ee26cad89f0972acdd4e533)))
(br 141
(br 134
(k 7 18 0x16a18e32c4b92710e1e4519624443884b8794cc53c5885a54f07949488a720f230893820d271e46388f16e5a97a13316228a928928e21625a84796e5e93a13e408588978c72be48c9fa665084f89c8cb13e24cb109323cac8a33b42c49184cc8d12707f2dcb52f44bca50b71255242f59108f2d42f5310e23c8a124418a3c8126418a7a5e9385343196e27c5f24649424d3b0ee29c23cc70b732cb50518c714e18c4fa5e48c388a1274d1)
(k 8 22 0x688c50bc99e2fc528c54ac4e44b4b913931416e9686389c98a2849d34431521027d2f16e688912d22657909d29d3709b8b73445e95d18a938df0d1145314aa9da8889516a53c2aa56416e5554f2229796b2664fc5185b9a2146528bf1be0369a2294caabe27e344a2af2938978a724e33cb515527c27e14668aaa11e938b32f419ea793f32e4bcc54ac33c6882dcd114f1a227c6395d0d12d45294233c598888d13154b08114a21c4cabe48c059b1e5cd613025c495099274538df17119e2dcb513e29428ac085846119f5bc96849a22aa814aaeaaa5bc27c5ba9a0c22d54f28abc8574b528a16ab08622e29c84c8a112a6047906716a18c638a703b1fcb33442843c8b51be2959d068af253cb485a8711a2b08cb1421428898a9785c83897a5fa6e8a925))
(br 138
(k 7 19 0x5d2d45082f4b755409563c5390e2f45b9723152f4ac889391550bf2425c97737c63832c544c79a2294888c711a17231c5993a19f5dc638ce96e5ea5e12e26631ca8a2262a7a5244f527065a5e2e4444444388d111112a33e68a8a4e52f2ba5e86f9660292aa5c85ea7a9085e8639a237c9d0b707a1c49c89e8d12f4a50cb1722744e4a50a5444909422aa37c658991020c612a559725245096a1be13237cbd1964ecbf1da26632cc54dd23)
(br 145
(br 111
(k 8 18 0x5946b048895855a6e5892a12a3baaa26e26e4f9660d6162a38b74941c5311252324782f5791471622645989a92b12a32c9da6e3182fd471bc2765892d17a2749aa621320ee4a83797a21d190b112e29c978b08de1625543e90e30eb89314945dc12225c1ac632c5372ac2545952b1352629696e5c89294a2621194dc5915606b4ac1dd372545b8cb14e1f4b513f29e053a8e95a5e1564bd370969474ac2555907d1964ac9da6e2f2c184aa4a5885a8a8a5e4d492a626885f85f8af89f10e658ab2c42d49d14a484ed)
(k 8 23 0x12f0d797918aae93a5d451d612761a2a28688852dd192720ed272888a72ba9b89ca7a53c26e888c709ba224c44e4b72d2464628f21b4444588a11273146e8b5972428272bfa7a5e4ad95529e9782f25988897a2dc5c93a314aa9392624dd5d14704b31c30e4dc850c531c2dd191a2a289ba72928cb12f05b8b5a8a8c93d2aa4c4bd1422325289512f344659391da1324bcdd24418a18a8888890a6bc51ccb4649894f1114e5514cc3b45e8ad9a211e087445331764ac53a5e23223c428c55744446896e12f296a2a4a18a6585eaa28684bcb72aa53c639472624dcac89908f05bafe29d2f4642b298a7229e5842c44e96e52423c4d8ab4649d93749c4dccb2d427a276ba95917f4bd332729f8097445874dc9387111e2dc9f92f16a53c9892b4844ad2d))
(k 8 24 0x15628e589ba4e45c996574538d10e25344bc4656b0ee21cae8d118e29ca314b1565b91129e56c9d8a98d59532ac28e2652f2a22d24dcaf92f4e44989d12f1530ce4c89326c4bcab0ab5342aca305b24a8892d56c26492a76016d2f2d4b094d146444a895d25aad8b19564ed191112ec0b55cc4c95125a5252f222a5a4e4846f82d5310ed17a1a3214528acb2e56c5354b4c46797318a9c8c727e2960a31662dcce8598b74f4dd1a24c462a7208a28aa5a9a0a14e45a95d2424ca6e16aaa8cb1be2de16a4e4b101ac795ad590a32ac4e53d15b49c4389513a52c88a4a27251c93a5e0b12dc262bba960f24bc588a361c28ccf10e29c638b99252969393d13a8694f2329992b)))))))
(br 93
(br 91
(br 110
(k 1 0 0x0)
(br 108
(k 1 0 0x0)
(br 88
(k 5 17 0x97806d54c38a5a274a89c2869471be48c4a88d27e48488913)
(br 106
(k 6 14 0x9d4641655512202caaa4d4b696107f48c939192542545548ca42575131841134cc614c4484548910831c41c449c1c493a424a8634a94b44b55d1842f63186e12a28a1dc9393f23c185551152509692714d0d)
(k 8 20 0x37c13d4bd4f2f44e8a52b252453d2523251c2f53127e09f9672f4a293514a9793926293849cbd12f37d110892a449c5ac96955127464a48979424cc54a2a28e928a51be8d84284c4a0a5e3446f24a2546f82243588f27a5e82243588a91e5e9494bc4685046b2942625ea4a32c4aa4628454a1a29a25a2f51b01e56715223c94a1a54430208513a2a42e94ab3a1a11e59cbd10d13c4fa5a4ac2f5274bc21c54cab8bca3624e9997725686a9e4e49088685b5532d613c90a5a5151938457c27aaf97a05109534515044ace3442f5334344342f51527c48d2b0254d52f0a888a84bd151224c4b2921144564256c4bd14a4d44bd0d0769f8c1a8e0e24343095204f8ab2f52f13f60c9186749513)))))
(br 85
(k 8 19 0x19c14f48c969a217a869212320bd48d2714144c298991ba478854bc46425e93a26232969150939da22ac38898d94d44bd2323c4bc2469791e14a938e216244c8a8428e219d970a52652504acab85323d2f0ee25ccb83b85c9231ba388928dd50411a478dd19c2744548f1ba688a990a25629a4e08549ced0ed2651106312d2422f699a4614c9f84d49511e48c9903f25e49c90a4a09926631859c8f09c3b9255acd5055c4793108e4393d2425dcafa462562b9670ce4bcdf)
(br 79
(k 7 26 0x57c2654714522621444d570be46c34462ace0b3136888a11742f41744690d0da4b4378a916255c7082e8b32f49282fa22125315472146e8ce0be51c3704e1660d15fd1117f46cb390e18a4849691514a2a4588d91ba6589289d846cbd21d151523846c93297822aa7a464ec1a291a8e12b21d2f1ba6f837c3b53157c9d8e122659c9f9471dc226af8992564ec9194727e32c97)
(br 67
(br 112
(k 4 13 0x16654c6e91e17a909672324ad2f2be4e452899)
(br 106
(k 8 21 0x29c12d3363cad89916300dd6366ca899330653c20c4f18449d132b636699ace2660c2ad8c652c2a453c990a94b42644512d26653853d2166c6c96697812152ca91b2244ada5e0dc4c97b14e1dd2523637c4b456c12c991551328d819a5ad995d04b29c12c12c4f4cc09c484b30d925a22626aa785ea8a375210eea084c8dd5745382cc8c9a704f5ec6112f2653366c366598910a71dd250928a794e2449897b4844c511121114b9825e92a42a595b0d944c44c5392546c4c49960c23c4644f37d47)
(k 8 20 0x2468a9324cc68a4e0712944cc48c899a20ce3797a29c4ca2201dd1b5fc3395311e93a4a236444bf11553c4b48d8a726a3744c8628bd2462652517ea38cb08884554f4948c93122659c48c47a560a991e918b349cbd19609d05161433a462cc166464928ce4c48994724217f48d112f4454a52640de5982452d2422749a9671842652b14e8d85e842a4a23c4c8a72a42f4254991962948996222a4448988aa36494969723646ea5e12f0b92824c497a324ec2e4450994542f54f1312945646892f102868dd48cdf)))
(k 8 22 0x9f82ba362cc14a388a744419b44d1524a0a25385ea8e4c84886e0bd26c4c8ce9786e97e18a374cb1be3798305289797a378cb1be3b4588d518ca9851c538085434bd46c9091325e4e49e93502352f2648d90d4552717217a6f8a39152fc49cc50a7a4e59c6585712e29c898bf1624bca51ba378d5068aae13a2222544c97a4e52711151c49c8d1422a4232ab88ca8e5c85ea7e16719c29e3396617c688a114e167264b94bc264bf0472946e84b98a02e4950952a42a4410952643c86b6fc3f0b929e5543589924e17259b4e1dcb380fc9909c60ca09210ea0829e86f84511a2e86b0991e57718314e24e39859932978548912f40fc53c9e92718abb9314a4d518d23)))))
(br 149
(br 111
(br 145
(k 7 18 0xa2aeaa386b2769282aea296d67c4a99111e4851904bd4522238a622ae53c5153143428eaa8538b712f164988b88588a72fc5ba8e4d417a5fa32a28a3a224dc464ab8954ec2552115f17e4bd1515715726429d871312f48a9370858d65ba9e5c89b88a97e434a50bf1372e49791506313ea785ba1a5a84385ba9e10e4c49f15608753cbd13927a4b49291126a5888a92a172b68888a8a7a9d84552f514d1)
(k 8 17 0x5542544854753c49587098844a4aa384a96ea285b945434515570baa8e4c53b05f93d5141220a74bd312145589ea762344aaaa0ab26a2624c945242aa85125a3e85b86313217e468850872f4afa9e12d27a4849a8810a2a8e4d5791645158b0831020b24689d27625ad25c84e89496e0b22c4870b7096204990fa2d24a89115620ca10791474c4a092d0952dca50448952f49d9570ee29cb512f26a2a65b8554b74c4a395715f67c968254b714e51cabaea2622d29792d2e421c588a709551d3b05a8a0a5e4d53114e644a30a713f51c4d5574f4d1))
(br 103
(k 8 19 0x408a596a14b28a4a9328a8928215250994542ad7d2d5130b54b49e81f95742c2648d93a22a1812268a93f24a4c92127a97843a2222238829a29a1695346725a8d88353c46d3314f42c485252544845091a266c88312dc27a266929152be4bcb71214449c8991460561374549897b28e4cc9796eb588a9254ec23257c6b22a22a9385245c87d1ad4f04b10a44848547181455550949151624ab3a24e599111194b49885b8b12822262148925e4445183196686a3609796e2eea795f09916e9ba2a55c98851a5a4444944f4a085aaea44cb708353caba4e8597a16222a26a2b28aa664c4454a896a14f4cd0d0b14951b15742c4cc8d91521622693a2210d1268d9112161275049297725e55c9b9114e44bc55d252369089c8b5216b5849c794544dc93a665198a10d13f2544dd352968d93d10d4948c897a4242ce1)
(br 151
(br 108
(k 1 0 0x0)
(br 145
(k 7 19 0x19353d370cf97a48424a5ea8a2d46291e5b45c89b8cf86b2f468d8131a29c32661cb38815f54f0bb9721723e88d18127454ada28a17a3596d27e61cb38a7102ce81ad4f2d49914505e9211544346b1424fc40b025b8a58508c50872345b8a90b72e5450d14342ee1fada2d4cb0b9196ac80b25ea6e2e42a253cd132c5a5670bd2d427cc524a23c3445e96e89911454a3931)
(br 141
(k 8 21 0x4c4b514714731429e3444798a31846ad62e44e4bd44c44d1101f4554bd11a284b909494d17ac795515132c9919f2745385e9522942e4b506708517a23cb50948da0dea697116d2d45c4bd2dc5459f0cb29cd10851962d4c553c5180b72844e9322d45e9552e45384dc5ba9a52c5359d19d5542d62d47d17abe84a58f302b685e93a0de539a213e0d15353710e62a8a2ce29c0832dcb9196302628a298d2f4538b518c0e2274b75ac53c0d159c628875a59b63d134546345249f384146d895532a22a29e2f42f54505ea2a2454d34222a449a25bcb70b55e45a4c5026a988932d44eaea53ca2aae17aa08126a78de1f4ab8b12de5e4870a29625385e44b3850d)
(k 8 21 0x2941352ac359a2628bf019c6f26446843996314b90a54941722546714a27c2acd104e0d6318a10de5a81c4a7a6e14a2d4d12f453c5a4c09a22a434464c53c9f9a236eb18d617a2a881169302554509724186893e5b86888729d1326251c88810e19c5188f3142dc5493b2f52508f0a2ac667d7738e0992f4628cb0688aa5b840b3e2d2a28409722d45558961c17aa696b28a08153ca29592b64397714f4ed970a7aaa584a68b914f44c31450a8a1ab53d812be56d370a529d150b489916aa2ade0b79452769b94f15558c2dc2645c94d11a274548b52058714e8a9312ae51d511151a229caba7e05ba9e1a29b8c518932c889590a151453d3b0a529d15262505391573850b))))
(br 147
(br 91
(k 8 23 0x4b421a96a164dca52a25dca2842c30a9a07d0a31749546c52d1121a8a835a8e10b4b48a90d14708f05a8a94f13544c10d2c41ad1311e169752625050b53444c244968c625a2c85114d12d5f06709144cab2d44f4c49472b252c2ae9ea5a0fa90892a222ea4849e8888fa8a86fd2d22acd85a496aca52c1ad4122a564a691163c515192ce29a86885a621114349291557c5a468aee22a5249c9310b546412a5a9510cd8c6a79654344351111951ca0855caf96f62c18d0d4951b2f40a94d4a6a1a13a5a846c93514565192724849692538426a0955a4bd21aba8534ab9a2969370b556490aa604854d20c929331322ac7092a54c49446d152421643450b11544c594b4a7a28e3397a5c8d9)
(br 141
(k 5 18 0x1612ca23c9352d2533a2ccbd2f214b4b4d14641269298a644ba892a261a288935)
(br 73
(k 7 19 0x10d22a16a3149e93513b17a4f50d0471b558c345890d156c14a628b915435e5bda314e4794f13b1492b2b1843ab653c23ca494f1322e4c48aa29d7f16d08f2f4868e10a7989104348913442a8ce0592f5471b225d250bb95b26ed79870ce51c13928c4943f58c479372ee51d7f29e2fe9fa9a16a4349288f28eaba163128c81a25e9152b222a629911254850b12d43511)
(k 8 23 0x444bd1110771b22265495725a0b22446c8b925a889152ad5f2765dc9c95305888706f1626893d0b521a5285d4b54b42d46897a16a3449eb0e264538e128c51c12e628ab19c51cbd14a38a12d294d128e0fc4882c90d2c45388d0b507d174688a52f40de558bd2e4a30a32be7088a890a8e2946c89726414a03594aba91311ad18ab2420fc28ed184e5e810ebf97aa795926a17a1065298a29c6c8e123d250d11c23145394f24a17a57d4755c4945890d0c5344a88baa5a14a8a8559722646c84b4d118a146929152ae484bd4450b))))
(k 8 25 0x46c44d2505b92525248c9f9392425a8908495232ce4843456b514a995f13d42cb1892a76053453c68868a6a1f92a5541f48d2522a56b2dc52810231e8dad65b88d14a2645596a0d116a65a460a134452a164ed1345413a5a9c216e16a70a5a9b8d90464858e12265b89992125a8889993227a9ca6e11946c4dce124644d250514b726646c0b5a263e88995f59caa96ea6885a4a9b963276444709594544dc0d616e8d9214dc46d9f11e3651553cbd11b43442c4789c915444c5)))))
(br 156
(br 58
(br 112
(k 2 2 0x5a91b)
(br 106
(k 1 0 0x0)
(br 108
(k 1 0 0x0)
(br 110
(k 6 18 0x28c6f89295f2a6938605b52ba2c55b1960bf136938974eca585085184b0912ac4d8b39965eca9aba2a63585592e52d2d434a3896a6e25a9e85e85e8ae96a5589b0b689923)
(br 118
(k 4 6 0x46cd112345417a8da1a2a413e8d923152484c5)
(br 104
(k 8 23 0x1131262268a94f13b28a42c16959c851962651304358329e1268a90b11e8d899222638294cb222439574bc4bd490c551c2222745a94d2ba2365ea5e9b8295134f42644bd1b1224f52904e8bd27a1968688f1322362ac9ea229788da6e9988990b49444c13a4f489a2a9793f2769182362d25cd0b4349293d10b3145a43c97a09142c8724621628a2d4c8879434932145585284f52518a16a10e1ad690f286a1626c55923222478859329389e888a464bcdf)
(k 8 18 0x33c378f209e8f2322868cf0d22250b08544c3e87149424c1068589328c3e88d850946898cb11e5a8a90a693d13e59c0a544cc7434ab9294bca392526e25e93a660a349428c67a2690892893a269189b82ce54a5e4dd3327a88814a1c50b136928c5085848448a1626d4727e9289ea5e4789385899e4bc9988591e86896897a26918308a92428a862889a1a51421aa095d0fa21644c3eb2248889a4224a0de3e893a1a5889ba2a518276a08a0a261f496a1a5acab94726e4f4aea2214721a8594f37cbd)))))))
(br 44
(br 106
(k 1 0 0x0)
(br 110
(k 7 19 0xdf22252ca391326e4c41595d5110b74bca39372520772d635855c9f25e61c278b594b4dc319352ac2da26222a98b34cc6c84a42955d1be8694924a09d31a3b4a89292cab395924a16a9894955c5b94727a4dd2d051a1a4cc929531252929d886888a5e2fc4a8b156c15d4345a92556cb715b4c44c93727a93923)
(br 108
(k 1 0 0x0)
(br 112
(k 3 7 0x13149c5ba5a4944a921)
(br 118
(k 5 15 0x2c45e88913a98848d1b10a4eca4a8a888bb8b143455886a4e31413a8d96a13b46d3324214b48d15)
(br 104
(br 111
(k 4 12 0x9d848c88ab24fc9996728a21697a624dc86915)
(br 147
(k 8 22 0x21a16a2ea4c45c5594344b5911696142d57f2ca10ab094616a2dc55a6e16e898214bd18e16e27e5293716651a7a2b26281029694653c53886a269aa1613f16e2f462a164d4a284e8b727e26a8595610d4fc146588bd18ead863ae62cd2d13618e9da5e26405aa62276599462642ac8f0872141625285196a868afa7a0b32944f4912265ea1618113a1550b14a62a4a1292dc4347909d10d2e2858b71594c457d3726a514a304e8bd1622dd0d18a5149a8994bc4351346c0b74b499a7a315230bd12d2ce0a356428d530b74b4ab93328aad91343511)
(k 8 19 0x294a704f86714e2364456716e868628b54d421a21c4e8bd14ab38a7455130cb11546c5995526aa7899a7a1154f5230555155149e8b508d913454515675f4a995d4dc2dd3114f4b52f08a8b553c4dc5ad2d2a64d49e96e13e8993b2ae262a3a162760a74bd2d26a314929154fc1734ec5b831897a768d957434a382d50b4944953712f53c999451334444340e29794f1454dca54549e82a2be8b52d69780de52a5e2dc4390b4349b947099a8e92a2614608546c8893d2164f80f49d294c514527a25a9891348cc7)))
(br 145
(k 6 12 0x4951b27e4b4444859be5e8a10bd10b37cb10c525a37c909152d42f53b0968fa314a091126a2d52706598a49513)
(br 94
(k 8 22 0x12a04795626d2f08706f4cc4ccb70b75642244898e18e25e5ba821126784896a25e58a36869470cf0b5a9e13646c16c8711b33d4714760cab8ab44c31d154944bd37055889a2a2364cd0d28c4dd2531429244d0d44422a5ad2f3362666792927e60ca3a7a28216ea7a5a37c1224945895118a12f2dc92a9e2eea296525251c4945ba825751b13621a5583c8ab4f449424489162968519254ec46c9910d445270112185750fa18e5051349c9b94b16292828d2717e16249c5fa6e4fca294f25e44d31222162514c52aa0a99575f5251532dc2dcc712733c2dca7a5e444a0a1a21a05b922868a30a25a863a8216a9b84a9472964dcc1a4a146588a290d3151b0a0a4e262244b5264294b993729e0f25b97d25a2c44c9292225ac2be939473225845c4610a32c5254f4132308309122ee4dc712228a84c52f37d0b)
(k 7 16 0x19e4fc9795515d2d64a45589f03884f47d2c4309460f24e867a2a2158504fd67276276ae95728c65aaa89813a99a26a4821c898ab12656493821d4542ca311532d371470588174792941e58119e5188949c2765196f29e4fc5585899e16238a261128a88599692826e8993d4ccaaa2224e46c2c4a993f49431ccb2222e646c2accb22255d41046cc7135222338899962229d9274bd3312553d0d)))))))))
(br 79
(br 111
(k 5 12 0x12515524a68a1625ea493d1454349b8a2a662468a8ed09b9564ecdd)
(br 91
(k 7 21 0x1551152f496844cd10bd1250b397a2d4d12da0892f44713a8a84aa5a9b844cd129e868869252c44954703452f44d3f46c1450a788e8aa369b852a1a2581428d9452460c68993f454869960bd1474945a85a8bd45490a3619691812cb528a8589d31c6c8979c21114ccb595b27e48cdd)
(br 101
(k 6 16 0x9e810ea78fa57444d330de1420671f4a68a689e5498e6283e821d330f4b10c74b4455250c508718a22646c378c531d2f43411b444628991f49693310a454ed091a5e10e8992121649486821d2f3149507d24a6e8d9)
(br 76
(k 6 15 0x12334442d3d11b44c9d9491ba2169897a1425a86898e4d421613642c7d2f459a4a13d1254542cc9511542cbd10b2c4494b51122849a99e266444ed)
(k 8 20 0x1132948a8a91424c52f16233c6c86388a9411334352f3144f49892d51c6e88894727e2264c49da5e25e868688c72ae4fc5aa1624a4bc5a8bd25a6789685354f12a16643863b4617d4cd6727e8688982d44d4b3a66899774bc4553f28e131222285454dc4d44bc63a668698a21618e628a389b44c868974943149292d29e45486844cc52aa53c302a7945454968a685c54f28a318bd43442d3b1114c44dd474bc44c9892526e2f44b8774fc4b453513254d146c2468893327a51ced04ea262ba275113744bce121412d24a1ba8984b5674bc3b10d0ad3b27e0c525e1da424dc43437433c68ace2543b93744cab099a1a258868b512a4843452f42c43444c66c9d8d5a8a4b494886a62b385f4bc92810e8998aa3851d132624342f89516a6797712f2164948992d4dc434ed1c28d89783453727e4950b2ee18e42d3b0cf0a5a6e5b52f2b20d131c9ba268d8e1454a3)))))
(br 72
(k 8 26 0x14a25a06f16a9389912a2625b8df4941421274bc49d591469687f29646ca509494a9f88d9261f44e86595637d0d42c4952308584396e2ad0d29a21a9e89d13289851c29eb599e28e5b8ab0b71569e898a5e16e4a8aaa528982dc7d48c44cd10b724e29e16e49d7706f0892dc2dc9d32210a58a5e8d897a5237d0d25a24e25a16218c4847d06737d2525eae82252525e53d9119125452cd119124a49d0d04c4b54bc6f9492aa53c909235dc37c93a522364b42659125e9b8a392744c0fa24a3890d1a24a52718b2524c4b59254b4aaa7a8597a08746ced008913aa08df4bc85a1a49c7692d26e5741f53d17d1da4f496a625e8a71428888d9253846c844c1dd3725e99830a5e8ab2264281d8bd16652a222ba09d55d254b423c558bd14144457486946265272466e8d5)
(br 112
(k 4 8 0x25e8d8a10ce5a851a164f425525)
(br 65
(br 106
(k 1 0 0x0)
(br 108
(k 1 0 0x0)
(br 110
(k 5 14 0x15d266b49411be19e2f49b2c6136a58888d6162b592510d32c2828892511e2a6445331969d913)
(br 118
(k 3 6 0x22210a21c90a3649947)
(br 133
(k 7 17 0x5742429e842a9e5e84f05485e8c217a588aba6ea9a4a24e314678ee25e3782c4868fa4553f1371251022f4c527e44c1e428cc514a2a4951422ae8686f5041e4df14e07911e434bd0b124c2f4890612dc208a114a204b50cb146222678b71bebd89a92d09f93a5a428cbd0a517a5b8528bd31454c5b94d09e2f44347727e31446c4789f96e2952d0ad8b116e86a6a5a84395355d270a792f2dd1505ba7e6f8968df5ecd1)
(k 8 15 0x68849812a3e8a3344b7454969254dc2dc5e89d95f2d4b482f493aee16eaf98e2fc0cb18c9d96a1263785893a14e8a85aa66126126638a78de49c2a4b70b12d44ec5dc933443453f2f52f058830a662d52f3150d09351c43410e5886388aa7651cbd2d6518630854942aa9793d26e51d1106b04d1e48f04797a4544a8a52f60bd434438aaa2a5ac9293728e8d84854f1a228e8da965b82764398e4dcbd93f09e2542c4a089d90e0fc3797a1021f4688b110e2a5110a319e42816c7923c21ca531513))))))
(br 98
(k 7 18 0x22212549cab009ab387d0c6558a30ab21c85a5e8989793331c21c9284383c94663a3621a24e588c70ba498bf04283e888a6624c8727a9794724e2ac25e9893d07928c162938b7a6e9288a8c22828888542cbd08da22768d50b51734349285aa1609aa3624e868f25182ea42354224a087d27a21511089a364944b911454cf)
(k 8 23 0x25e48c518871569b95927a12309353cb69632b29b93d2424ecbd1624c409533d4f17e31c24237c968d116653c9e97aa389ea5e071514b68928d128a8d92d4dc2625a94211e24c4495213725417a92833c979129896a1c417e928fa16a509628584283e9210ba2248588515217a8a8a1514112a2a364ed110cf18e59ca593315654c53ca28639311a213c2f46314e2dc4a8b319e8d8ab1594ed2f2ae86817a2dc5196a8685a92a1a29b8518954f453d21047823c588d154cb297a1a22146327a8580e6a397a2a4b3494345232229384c48d94712a2d4a2a4645421d0d03ea22939da0de0a34bc4a93712e5b92327a4942d4ab10e2642dc2dc9545513068a262d4868b717b4c4978989be25e21a9da5a13b4352512512528a2d55b266939233746c8d5))))))))
(br 163
(br 58
(br 108
(k 1 0 0x0)
(br 141
(k 8 16 0x28a28a8c8264b944c5285ca4e25454a6a53c5e88986588f0e2345450689195148511942c4dc266a2a268884f8cf28a9098a0a34842da27d192d413e908b50de245130a32545488593a29449c13a47852d4149c9ba1624e4280d88744c484cf2f40b149d0b226514d11be92814b162859214945c823d0b1722cd3b2ce5648881f5270a32d4998df464495492f4a7a5a2822cc2cc5b4b90e21f4255490b3284485290aaa42628c688596692a9e2ba3b8d1a964fc07933d211523143e8679721c4315290951672e49109927e48c8c94212d4848ca9a25a554564aa941495715140cc24a679211dc9f96744cd5)
(br 111
(k 6 14 0x3549295b28a54c27a9d92525a1ad2326a4a49989b858a462fc7689d97a8884449b2b6979210a2a4a4849ea160cf26c24a9094126a4f50b13d3454f)
(br 144
(k 7 16 0x33c9b89398a12544c2169298a12542d2712a274a316a048a4a2250b12626c8c91e0910f2444b185a9465e9590b53144f94f4bc42c9913d48c314ed1ba05c8b23744fc9b0b952c930ee2cc11c2e83ba961cc44c6106b13ccf24622658c5a45ec599132463993f26c3583589e1232544c89d25c6f05b04e1cc278b321c1cc56413c24d250e6a2a962582e54d0a929c2ca9e92f53c52cb50b3264d38a78b52f44f51342cd5)
(k 8 21 0x2a648911494a092926a4ec4d416d250cf0ed27cc586a8d618c9da8a18a5346a9960de24a4f85b19e32cb544c1aa31c9ba8a2d4aa94f1da4a523043a8a28a898a5aba48c76a32028c8986891e31467a4a53575125264b5246374949191da4f48885e92f14b37410b3446292f19e2e48ca4a26456cdd1da4a4b5246132548375252763b45c90b1192f5115742266293d2163b452c1f4528115850ce52c346478a32d4bd132858858b30d624cad98b0244a797a8591e33c2d89b27628d7323292a8a9381728581152f11149c638b524604b4448508923c2cd834948c94f2f41669d80969287d4ed11058a224d8b50359464f4508b52145ac26c8524e9788ca9624a479ba0dd2c45299629618127eac97248c2790b2da2cc2856305c4b319e5394b0874cc1646f14b2d545092a8a2844086f1ac2e491a9e6a8929113b52d)))))
(br 72
(br 106
(k 8 16 0xb610b2dc42c870b395321c5b126b881ba4b4998df16c8769c21c1f4928952dc42d135341262dc2dd1346c98a521264d86b0510218898c21682e94f0ee44c512dc2844a8a5306258544a2aa60d63b8d90a8aa65390e6582e46f09d44c29c8704b1c46e8791264c83b85c93224c2285c9025a8908bc95511e9283590b11e44c37a62106438358a4a3653c37d0b25448448c988de4d89088dace2622191312a1f4b912d374bd09d07606f26c4184849b5ac7711b2f666c3063b8df2f6ad8b619b2d64185b2521ac12a908ee2583752124c52c485450a94f44852f0f24c4948df54ccf)
(br 108
(k 1 0 0x0)
(br 110
(k 7 20 0x4da32232a885ac9d84785a90ac88b14944cc2140e2598a128d3b11e2ba3e94113613697a2227693a5a24a444b4ab624e44499a9624ea286789da326f826c9da4a8988c81dd114944649f28a52c46899226658a289d9be2d29694b1251be2344c9964cd3f)
(br 118
(k 4 8 0x484df11949c16422449d2327a4dc8997a28511)
(br 94
(k 8 20 0xd108ca6e4456b2ba5052d0555194b44b5452825c94946c4652302152d1528c8b52ea57417e16b46d4b10a4b51927e4cd450b34bc5149683e8a2912638bc8a34bc274588612425ca1625ab1828a2ba96933242638cf46497ab212f42c909be92897921236a784785f55d052d4542ca49590b15cc515411641661625a92f42cb286f4b42d5210b2a962c459a3223525052cb542c8c89296530a42cbc8954b54d12153c91a4e12712751442d2d14b4dc9fa4a5acab891a2223251496a5e9e86f92109d9be4444d94b24e9193310b16a9682ea16aa58a32429393712125a638df42c0ac96b224a5254c408746cb590b1362362145499e18e5a85188f0fa90808f18c5198e8d93313e4fc1d96e2425f8bfa5e92890885a4a08309523c46a1646c678b72223192349d13)
(k 7 24 0xcb0ba9595149d92f27e524a09210b2a464853d13b27d0b0cb4dc2e533252294df24e262898a912512f24627c5b92144c494294d126e4fc8c94542cb509396a464a289925210b2d4b9226484548b146c0b749c9d821c21c51a7624c295374944a94d25e2dd0b3445485aa4648458a5a2aa48421632d5527628435a4646511))))))
(br 51
(br 108
(k 1 0 0x0)
(br 144
(k 8 22 0x2e49b95948c9a8c516a49431c918cf2ee2dc07719e2e51b1525e8a319614662a8a37c46d2f464b186fa6253c5fc978bf02fc16a63912a2a4a24a628a2a7a5e847a9e0610992352f12f2fc65a622626fa160584254bc8bc912a58b14946044798a53cbd1428584c8b527a28cb294d4c49a8b923293833c27c11a3099e4dca309f27a658bf24e6288f1252645ba2605aa468c85aa267680c542c815340fa859324a4c183797a09e1322582584f42cad85b0d621629e5992954c296a99964381e46f06f265230711724c45a85498a49866c46c4f21d130598de29c2647710221c2589304a89624c89a9620ca98928951323583bab62b62d99e6a8dd)
(br 150
(k 7 16 0x33a58a1623613742d713064a449c5c90b4649d86f99e5a8a915d0c746442c2cd27232928d110b5242cd371252e4554688b911156437c4dc63a8a1be9d86891e2cd1911949c2149393711ea4a3653c166858df30653c28d274c4bd13715d2329d93306321c32c9f0368b1444bd3742a44a8dd16a2844089f3b41362a48d90b13c408948bd1742045c92a1025085c84984b13c4786b16656c858cb21cd5)
(k 8 20 0xac82d49916e28c6a8cb44ca8813e899369784ed131ba3b4a88b74c42762766596b0c61324da2642831454a26375110d52524ed23026e31d4524a5ea9626c2d4cb2763b51910b023c08a92952858950b33143797a2e46891951489821d453b46e842d2f01664c4bd5d43e94d18a85885aba929290ed4644d93b2465a885854a22a8a4e1514649488d1422325c89987d314314d10979a28888c8c5162345350891aa10a58838a5223488935172284284950cf28a4649285e88899e3542528993e9986a8c2629520c54dc514a097a52497827cd10a12dc9d89911a33d130c52e42ba6296d04107d2c4bd0c512451468a6a1842c551172226344a296d2b22f493ad28c8a0913354b546c28a1626594f48c9996b11926c9a92505e8b948d3b16b4bc1a25149da4a5a4a88d542c4bc9193b4a4df))))
(br 79
(k 8 21 0x3152322622648d250bd1b224226d332641214452556c49491a7612144c4bc990ec4cc4c52f0a2a668c84da2642896808e4dc834ec9692f1261d9462dc48c5e8a52d64bc374688bd464df09d9192466f831d234843141bd211ba898969da364cb0c725a5746f83441a232c344588fa639214645a98a0b5464978a94b46fa8a524554628b335e1dc1f4628b308e1dc2f4cf51468a4a53c5542149280610ec5d102444850e26398a0de4c8a29960cb314a507d4dc5b88889d4bc18a929210e61dc9b8a316e0ee5e92f2d45142ba428d116a4441061f43b196224214871366398a18e21c9493b28c2d5251320fa5b86394a0c667a6a898d946c15b1f4a491927a2385d52d3444b559068a621787712112537d4f1314ec2f53f22612f4b5370294d12fe9698e0929962d52111328c4293d090a5e2d44293f0eea28514c729e9b98a3650b)
(br 133
(k 8 20 0x16e68c5084f5342d53f07703089ea68930954fcb92a616a659aa2c453c9391327a274929a225e3182794a1a2af8d902425894d495270888852c52f3144940da25a308df2e40865b9526a86a96a12d24aa688f3444e81f9622be242978bf314314631b2b885a93d25a27a9393112127aa78096a293116a16a908ce8fa9389395330e5ecaaa9e12118c5ba5e4b48d83ea6e9285492f113574355370dc224224b526e3149e88d92727e3ea8225e262909be25a1114844289096a0c69691b26e928549aa3089292d16a25a9893f2365446c898a6e24a6f9192266897a061cbd494ad94936e4fd271964dd3b)
(br 141
(k 7 20 0x5c83551924a49c5f8c71622941f4711b23441a25e93b2b249cb512525e4782c45a8a5464c506898a888df24c898554d511e1643547d11a224184a106d1524a89298a1aa11e628f21aa0a64793a0cb314b109298a4b4a51be3648705c85a98e4d4978df4649394f04652d2f45893529288806d8f16b495130185131729f8cda9e16a3b9aa364b7)
(br 137
(k 7 16 0x1622dcc584395225e0366788f10e3549d0c71365a84d8760c718d270b64fc16d5b1b20dd33c1ba4941f8bf5aca311121c24a5e96e07326ca583b0b66aa420631369088516e1acb5b0609299e18e998a528c1f8632ae24a574870484874948f0c72153b)
(k 8 22 0x584b39412e4b695526e5249e86b26a0a12962f45c45e88912abc85eaaa1529293d1ba31476a424cd4505349b2b60d921ccb4849992f53c0a116b1c4d513618c498cf25e374aa97517e9095b4c40438bd5e4b92965143588f35452ca28a716a37c76a621b22d499aaa37455498a4a968164448a111e1ac9f8dd18a908b1a5e4c4a59334a454c484cb0b9262978df0df2d6cd8a9b165ec05aa821f49e95524aa2896a626a8312d24bd4b0d525a29a9a83125ead8a989892f52cada6e14b33c4b52f0cb2dc31a668c892a4e0cb1da33c9b9334653b0679aa3b43545c8c729a3b40f2a299e2c49b04992f26d27059d2d0de63c76a9631c6b0cf2b62d82589b62c4957b08732c2e49293125e9b83892714e23c658ed4ec1ba3145892733c65893a5e21c5b93b4cd11))))))))
(br 170
(br 72
(br 108
(k 1 0 0x0)
(br 111
(k 7 19 0x2b69794504282f69ba8a13d0f5310b34bcb90ea28476a224fd2329e17228a1562f497a629195728227a4bd1113d3444f4d5292858978dd43448c4995117a42cac86ea5e58c9fa760bd3553313b29250498827d0b4bc9f9332423b49ba4a26256c2f54526633cb1899a7659d19)
(br 144
(k 7 18 0x27a44469407744d5d28429e1683089910cbb952142a28ad93329e4fd4b03796e52cc09632b24b82f47d4c4d50d52260d512f1845e4a90de3e8cf42c8c84d0b217a4a8979371aa5a89749424a4c9621254bca79371252a48985ba7a17a16a928c225cb905ea32708dd)
(k 8 24 0x11319e3444fc2ae302c3a261accb9694bc9897a2ae6e9374949e8cb2463b42f4518b994511e55c0f4a34942f4a912f2465b897996544a6a1a25e5ac918950954946e90d2a26a84a54516a4fc10b1f442cb12ca19e44c89494978a2a525e9192220b3514a68978b55d46a95d4344dc2d52f3442a45a8a7a26464b90c71aaa88588b515216a4c8d114676a361c24442663446395f434b2aae4c4b5855d0d12a29c5f8c72964bd2519e24a3853f29e2ae4bccb0b12dc43429c53c8f2b6978b70d132d230c0897375372525344944794d15225c428cb2228c825e5751926e5e8a7843a7686a361450ab9454bd252324f4689632f42844dd452324f4c712f5644eccf0589123445fa622762d4538494b54bc6597209f294468cf08f2d4e109796a9f84bcd113b4942f4e122286a1614e236998772622ca9293f0b74344cc4d8cb3744bcb53552d))))
(br 58
(br 108
(k 1 0 0x0)
(br 111
(k 6 19 0x1250a29191a2484ac8b12f42f53b0fa2044685e92a9189b9320b1514a1053a165a8909372466a8ed054c9ea2296897a46494dd)
(br 138
(k 7 19 0x264678bd1964456708d87d0c2254659114bc408a1152438a712e09da1646cad93d4bc53cb904c9728998e2ce0a32e4548cb14a5044c8811426388d94e25d3f09189317a2048888d2c651490840a265c8a905f8cf1b4518791524a85194a9b86588709b89b9235749294a4f414a91a1a0c70fa58c2159b2de32ca542c5c86593d2544dc4dd230fa28ab397a9785a85298e2f44a87926e9f9a214f24a46c888bf15244d2316a768e1)
(k 8 25 0x428a30a932c9ba2623c918ae945464232494869522b2309aa12f48c53d6f0b11ba2045094129a51486a2632c494d51690aeace434a5a5e4a4919574d44bc918d51da8c96a054a264648898a344868678a922228cbd050a8a6a8ed0599a228a858929615343554909ba4a276aea822d29a92913b25e5151909b93e28469c9b99e8996a8d82ce6ea1a4642f50b11e2b26a85a95915960428a5395218448cdd1561f44f8a51622e47694210b2f45c85ca4646c29cd50fa3b51108516a3744bd0d3852d0928a716627c9f8a912e52d0b2824a452d3314b4b49a9230859aa9e93705ea5e2fe49456c948b527a3c9aa2c54511b1aa518444c515d10e33ca693d2161f4284b50952f4d544c2d4184b31524c8a791310b314b90858994bc679c237521))))
(br 65
(br 111
(k 6 16 0x355212e6216c586aaf658c999252324553f2d619e4d82e468a162164384394e59c9995310b5ac4da5e13e65937)
(br 108
(k 1 0 0x0)
(br 138
(k 8 20 0x5cd2f09f1112f53b2c627e23297ab208516e8693d53c032c6ad4f3452f27c5c8514889a228a60d4111152cb686894a5b83145484f96a5352f10e2e41466897a9d8bf46c2dd5b2c654c99a6e33c06a9788d818428c6b2f45a86a5b837a7613b2f45d08d96e3388d91e09727c2f4b72a22948512f136314cf1b703596ea0a4a898a79130cf4945151b14a57c2f5111a223c658c505e8c616a2765191b2260bd24246d4f28a5b86899630e4393e14e36e89a7e9785e97e858e1)
(k 8 19 0x28a9285b89b042b0e4dd4512516d1319609296e548cb3544bc0ce518b71aa898898a58fa5749b90d1aa9296a10b226ae9112ea2baa894d13f1110a94953751425e5e8a9434142549aa18a76831c6a96e27e9d83450d29a544309b726e4c48c842a6a9789f93742c08a9d8534454bc9b84f8a896e2fd0b252a588c827cc717e62897a1a3b46aaba5aa360fa2224284694226e42ca79a2236494a78859a21243096221633c28d2f27e5c8978bd26e42ce11251c2444dd02f50b4bc9b826e9d93142c4a90d27e46452a4a4cc0b74dc4dd3b2f51b29e1526a8da2367684dd0b0e125e25e9da324a48d8c98d543424a9788da1a4646aaba14d46c8585ba6e3554b2d52d02f4b727e898cb25e44409296e9797a25e55c4b98a44c9e8cf42c2d425a574658c20ee5a945284254bd0b70da2f4a92626a88c9c237521))))
(br 111
(k 6 12 0x894948c90d085a4a688a79572164fccb0439a2558688ac921445371374cc454ed13613b2c49f92312a2d4999250b52acdd)
(br 101
(k 6 16 0x2662364852f12f2665498a4b418a5185283e98e0871423098a9b828a1fcd14dcac831cd14f45bd2508714229e6896748c29aa09250de89a5e10a54a2a0fa0faa2881434454ed0928da6e8d9)
(br 91
(k 6 15 0x9082ba6890d27e49a9e4c42f52d42c9984493109682547d1260c2a7a2a9b9a28d846c9544c6c83b9c2096444dd)
(k 8 22 0x11b22a4dc6c92d2424fc31457442cd12423653525a1a286842a226384649a896a164293324217a1452f4ad96d1524c8276529450f25848894d4dc4a81d86892a564ad97a8da2a12a26e9e9112ae898a78d14346c8e10993741a2ae9350de0d11f4b511a2ce53ca2a662664c48c97a5346e93d3152f1371151a24846c8b519325a22a22aa28c516a4c4ab8e142c89889a664fc854bc4b842c890d10f234e8992126cc7026d3b31cac96b306484af90b46d250869312b21126395746c0564c84b5ac07659c5d44c184930899372ae8d8b506116a2050b3144846291b444494e133c25e3746287721489844c2cd0b4bcb50aba164cc9b91348412f2154512f2d490844cc525a67897aee4dc3450b46c1a212614a2f4d1089315371028d8ab13742cac876a2610244c768d153431c89a4a3843ba2a08da5e598ed226484588dd1120d1454c5444a3)))))))
(br 177
(br 72
(br 106
(k 8 21 0x12154cb704c5530f24a4b725a6586b2262a60b22545085f14e19c4b02e82c8fe658bd20c03b1326587d1bc6b4bc1ac33097a424341ad27266cd81588326c26c3c8b912f0bd52c5d03b1ac5b9260252cd89624c27266b38a58a0a6649d530ee4383584f54b196a993316e44d8b0b488754cb992d066bd84d87d07d14f26c4390d24c508b729632cbbab62422422dd3726216e9692918b06b5e44bd3109b29649a4a16e89ad612152ccd94f25e4cc939a312662cc79672f656c1dc2704105d2265c86b0f22543e8a126c1dc4b33c1e4a582d437a5a25a4294b4fcb984353f32c4fd7b0d60ba4989292754d0b)
(k 8 24 0x27a1469789782629396e96a165e810268a5a44d0d10b32c4b424e2b6b394b26e8c94527e979132666e8ed1270a30bd1a24c44a8a34b46780ee42a4e55ca596a53ca282e52f4850b26e25e9f84fcab4cc374859962cc2142156905f8b128d5d10b2d41c25185ea1625e68a5a2262a6938c71da3389f9968682d4296988dfa5a514b795712d18e9797a8583ea7e4dc9996e05fa7631ca59334b497899a262dc1f50b0a310a2dca593f28a4cd370598bc90e9d8930ce2ac52d5325e2dc89a4e8c8d949426e25c3a8852266e886913232ae8a909d12d26e6e8a92629794b12f51457444d2525a1ba86a4e1ba9085e806749c6397a969694946794512f4850b04497a768d94444bcb99371ba25e1964ed3710e3b44fc3bad62f49493116e8c885a1a4ccdf))
(br 65
(br 111
(k 4 10 0x21a4c4969252329f85ba664dc4d8cb)
(br 106
(k 7 17 0x26288929142464ab94b2a653c85823250a5a1e492a7e44c2541963754119e26c8594203ab0aa28dd2d442c678872969882c826d5d2965c8d91bc1722345eaf216e54a4a9085489494d0ea0fc4394209e494cf2b6998a586f19614b2a46ca4a0cf164b51ac3748c93122232652c3c8854f40f290911142a282d59d0e24c44ea4a3647d1330b553d0d)
(k 8 22 0x43444c19e0bd2d4474fd0b1134652728a13f42c4fccf13e29cb3a2a2269993713303853b28c67a4e4dc978d922a1155ad130850a922a4b50d05b44c6c88712638835e0dec785e8ee518cf1261461f88a86725a388a90775fc6ca4e5ac49d2f2ae2fd0b4944bca98cf12f1c227caba164dc89a4216b44c97893827c93a2a4b4d12622622e5251b204c52d4949e92f49cab84fa8a27a22a97a9e5e853cbd25e67a1612d49452d27374b70bd14a27cb58c719e1674eca289f22a518ada6613a979570ba25a4289785b13324e6798344c18a2be5fcab97a1466792f49d0b0ab97a24a898dd2665b8315134dd1110d2764bca791526e1154bd0b1da4cccb)))
(k 7 18 0x22615643417a9e9572324350b08713718a0ed150e62dd1311526d2f09b9462ae978cf18e18e55d1316e18722a4b463a5e44c9da16928504a293d26e52c9d93114a978dd1334b47689789da66688d910b45511012a5ba2a688969622a49088a98a09653c8691542c768d932c0ce21c1668c8a896a9d93f12532cdd17a4c4a78988d142c8691526626cdf)))
(br 184
(br 79
(br 111
(k 6 15 0x4a8b22cc259331561c41774f53b29e59ca495721a49455c9d9454bc27a91a62688ed1362ba276988972e627e4d9330b7444dd)
(br 151
(br 91
(k 6 19 0x10d24a14f43451415d514c0a2a9b8a790d5b4ac9493448c8869c28d868a460912948c90d32c5149688aa1a6745095942c2f446c2f4d1454454cb24a2c5130bd4c44448c9232d644c9f95b1966e8d9)
(br 99
(k 7 17 0x26451a320a31f42a23e94113d284a5345152424c496826c9197a4b49089d49446cb1125025a529a229e56d1546c9290a28c2f28d996222236428cb44d0d10d17a85821416f44c8599628468aba0fd1514522620c9894622a8885cd3b13629e919214ccc514d216514a4850a6e264968c524a5a8d9)
(k 8 20 0x628889ba46c338d116aab817c9690b29eab829e28a68aae86a36054513196aba6642d9711145419d8721446c2365a8ce30213b46d574b4c38ab9254841a28da2a51899888aae085434aba3615265aee17a2ce338dd264484968c3885a5a196908574b9a168a84651517a4cb2e2622642ba8aa4aa789694646c48c898a791113232d1b262b388a88a8d12e64cc70b0e3743852d5fc10a8693d0cb48c7086598abb90e05aa4a23611b19cb53021fc4393d0a8a36859a22d618aa28a528c1f451a268a8d924210a16b14668a7623670a5a14f28a46c56d232268a8d932c4b4688688a2a3631515444112344344b3454548a12622c4908b51b2384258455451964ec70a4a4c89692537537)))
(k 8 21 0x12e9992111125a48c49465a7651490aae42c8d82648892d196ababe236a7825d3b1464549095b0ab092a5a4653b28a485572be53c85b2e11b48ca7891a2a5349d9335dc32c4449194d46d6718e028d2526289853d1548cc1863d13534bb96b089925344509311312f51b2be22a8598e1963b8974fc2224a44b24a48cad91302f52546c85a7e5b88c91311149422648cc525a42cc70d10584284c548ca692531c3690b0f22a46c9962163649906c8d131d111c28a831c9290a16731d1511548c4550b0d132d1b04ed1b18a24cc721622a42ccb0d10c73151116a5188a892a8a28a59cac93d25a27a859a211b23268921266444bb95f2469888d8254cb14d46cd126248458a263642f4a09c2374b74dc03e8c753c3b886aae28d1b1265e91102f45195942d2508514644450a3644d37115314cf)))
(br 108
(k 1 0 0x0)
(br 106
(k 8 22 0x2d64cc9b98305ba6660cab94f2b659c8d85345593d2229093368c2dc5595726660c8da263185b91b1dc938b392629e46c4992763c4388d93127a55ca5859c4b4cc0c2565332ac10d270b72363baee1a362c3b85748d8b21ac3743ea26bc83b87d14946ca12ce2b24f4a6850a225944f5294c4cf0a79452625349e89091b2542ac9893d5656b2269f89389384b53724eacb460d6c793113744c49c27090b1eab88d86f5ec262b5849a6ea78a789389ea622d48692d68d4b12d26e4c4868318952f6a587626e16a96a7e8588684352714b21a96aba21649d3111363cb386b1270d627e4355d4cd2f0a2a4228252ca2a7a294ac92f2da2da939491ba2522d50d0dd21a8889789b898a669093f11113f25e56c6149c62d4506ea42505791275949493d49553)
(br 118
(k 6 15 0x2364289894527e49d231462649e92925a48449c499230ab55c214498b393f2b6574b6a4610e949312b28da3237c1f4b488925a2968c93d44446d13)
(br 110
(k 6 16 0x48d190df4c44cc5aa4a2664bd0d13b02f531292ab892a662ba97a1a2a455d1911125d2d01295d2ae929234dc44497a962f64dd1309726637d450989be1be928aba461969b9771254cd3f)
(br 112
(k 5 14 0x66c8711e24c46c24e24e4a87625c99953434929372dc6785e89d27e858990b70b7494b5)
(br 137
(k 6 12 0x50a1a4dc9f94a2741414fc28abca5e92850442d7d5145491927a93892927484a884fc5752f14149d2526e59c98a9a0858ab0d6a292349c98941434bd)
(br 133
(k 8 16 0x1451232542ae5ca4a1d41a29689091925417e96863a762ba2c455cae92169c33c9b98e26eb496549c48458a9e92814f62cbca4e0454b48514f19e8da4a02517d242524451274b44ca4a4fd311232424b53d5142769295737cbd0519111a2284aea4e0d125e929112ba25c538b34b4658689532dc5f89398e37d0d02645ba4e2d246c850891a2ae8ab9be92894a7e17a9b84c42f48516618e47a4ea282fc588b911b2152553446d190b709397a17a5ba4a4fc4bd1902cc852f45f85ea5e9b84697232d2d0c703790a12f2f4b749c6f89dab22fc494b1434b5)
(k 8 20 0x10d13d0ab4344a9be25e2625ea322629b89ea7e035a1a5ea4e2a44bc2f50d27e9684c454a324b46585152f04652f49cd112e868df2942e44c4df2c417a8685e9be2e49b96a27a4b52104dd254ec4653112d5242f432a5d44e93b1464952d1325dc91a4e4c4d129e51414f1a2a292d2762ca60d252f44b42d4bd11a17a4e8a796e10a2665ea8a1952955d4bc214b11be868cf0bd08c9592f4b48a111a4287516a17a49491a4e53c989452e42329690d4451b)))))))))
(br 112
(k 6 15 0x5d4d12329685a96e24292843a163740a54b492842aba5b85710e25aa28b3236868338dd2652f27e083434cf)
(br 137
(k 7 16 0x4c831c21ab388727a978dd44416a48455b4e21c2ad57495332160874bca30314c74cc6e99618e0a331416a859a20bd2649b4bc18c43810e4485294214cc70de6289712a65a2a0bd1529f855d3f344a795f10d057d353444388a83195f10e20d3531427663a1a4280a641ad651a5e1372144b92500d98a5199e0c52140be20c8531c3b86726c2f43447d1423b499063a5e07f2ce9789da6e6295f32d1b14d266294548b10832d4af9211372f4b7)
(br 162
(k 8 24 0x1252662669782be658a595b4444bc5595d2f656d250a5a5ebb92125a4389727e1962c4df0dd2dcab83446fa2a2ccbda6e10a27a6fa761154dc9b48c1a24ecdf4641a24cc5a8a327e6283145185326626416969428cb51425e463c88afa30a3c848c9d16ab6a5e689491b29b8cf27e8a818a196688bd4bd371625d490a9e56c3266392d2964ec18e21c444bd2da3452f5dc5187712e48c584cf1232ce9f81966886e48c76b8e25e33d4f43431c51a4a19e4fd5713319e08933cc516a34491a3237d1b)
(k 8 22 0x6592f24a26c9e897a2224a52d3713746443448cd105ba1624a4bc4d97a2466f89a92332d15242097a6e8a85dcbd27e37d0d12e8d88d8ab2ae768d953c4b497ace125132858a796a29eac8a322237c7688d94b34446c9b1b2598a790b1961232364848688aa4aa79674bc545111466285184b90a3444c92129e31c678cb27e45431c0c73458717a19ccb8a34546c8b50a6a5e54461d3d26a9b81962d4c73446ca5a1dc1024852f25a6795712f4fd0b0974cc31453d412be594315492ce5645096d11515112f4ccc54349a9210b34b418a6789949417a929350bd434b11570a31154bd370ee17a6388a9325a8d910d22a088a5a2f5372924352f24a55c3b8973451b0b307d464df0929be1a28a90d48d3b))))))))))))
(br 112
(br 134
(br 141
(k 8 25 0xcd92aa89432969594549c5159f0fe53c5f828aafa4e4cca092211d10653ca594949d8f16f2ec9689f2dc49c933065ac5bcbc8bb91d0be31e2788e8bd2cc4f8ad8951495e54f1794acb705e8529452f256c4185e49118d711765b82446323c2b63d86317659a4e9793f017a96afe25e5993e25c6086a927091294b706084894ab88bd1525f855c5b96216e97853cb713e20c871822fcbb12702d9266089d0ce1c45e48510e2864c4a284aace4bcb74ac16eba8bca5e13e588970a49825fa3a8b85945889325a9582dca29420e29593a27c5f85891d304cf)
(br 150
(k 8 19 0x1fc1fcb70a516e4ac3a97e375170a72142fca321652c9988f12b4fc276518b750c50c5d81b4bf4ac50d6349c1626089f17e678608358b705b09a1755d2941ad852ea08545c5382948513a10a5e96e4f82fc8d17a33823c28cbf244428ea1669a85744886b31233d7109f2f4830b703a97a16e5295209a1065e88d3046e84f8302d295917c438dd2dc6790aaa86084cc870be63cd98418538c69385e89e45c4f8388529423042748508521caa85b1ba11e27c439332f54f2dc14e6097e5da5e0932c44ac4188f2942fca308f1d41225f8fa22e4f8488890ea174ac8871461845494e09f16228d1721424ccf0a51626e825ec68b992252849c6ea924c4ac9172c416621c5f89a4ac34893224294958fa162224b2931214b709f17e1125b85f89f16e488c12f525)
(k 8 21 0xa794502451d15517a2ccc10c11a4305692ba2eeab88e93a28a508555292a4b74bc9f93b09784196e608aaa8a2cc5487513f4ac4f99e0a5047844a5e50895aca10aa48691261dc6e96e16e68a8a3542dc12f22e528a32be5c48e96ea297a0a297a5b88112e494b30a4a8a16ece94d24a5f85b96214629e14245d1d0a12ba2ed2f0bb5444781554514a488ab94d4acb727420c8b8bf2be42c9d9252c64bc5895d12b2cc17a5152f14e2fc3b9250b745cbb2a42ba0bd57d2b0ce29a41895aee524b725216e9790b27611e1222955f27e4bcae94e10629cbb0488695c4970a70ee1ed6301dc9529e2045888c93a25cb70bd23c2744b90a22e4993b0b716224ca70b32351d145049a5619c24d1d2543488594a2ecbf30527)))
(br 106
(k 6 17 0x1331550bd494a893d26a4c49b90612f4cc750a3a4a9493f0bd2448591709293529621c5154f14525c9f8b751d1b12558c16eb890b12637527)
(br 110
(k 6 19 0x1624f5254b408721455d630874b44b4b10f21fc5a89d2dc678b34e49fa2e1474f42652723c4b44f8992624a49f8854bc2d44887454716221cab9271720772443a96625c3fa5a5a4a8892a8a52c49d2927e51933)
(br 94
(br 95
(k 7 15 0x49c4952f16a28e4b44f52f06f0379222e54516a27c5488b93b4852528c4b45a896a2e0de90a3a16a16a8c84bc4bd1724a4892b1529688b93e11729aa292d1172d51d08ea5e50cbb92b29649d212dc11d24a464913064acb712612706c2d49307715225a8e12d21c9f2d628e2c29584884896e16e5a8732d62c2a3a3a12234aa39468b893a7e8d8968a52d62560ea4ec2589390e58d4730e45c3da4a4850b)
(br 91
(k 8 21 0xb5847a4e59caf9412b255ca988d84f85d16a21d2d02fa32428688b9252ba86092a29e475452629788c95912d0632d42545aa3215249ca54bc52d650c150413e97a8a12f11e8e9912be27ca79652b259d2b11d4dc98a8e55423c2a68ea5e5544654512f57c4f89394553c2928d94f254544a592d4ac53d3753425e2eca509d254a289f2969e80aeaaa8e92d464a288c90e9788ea9e4dcafa66095474aaa4210e2cc6096d12a1229382552f484b5824c2948d8c628c5984f0ee9384b51c4f497a3a2965155f18727c9b9634942925542854f12f5844bd454744bd6f2be55c12b25e518b528a48527126928a193e14728624e5bd4f2428e892a562ec12c9293e8d81768d9212b24f54f06f31a24e2748506f2ed2f13d3044bd2508908328c9f4b517)
(k 6 16 0x1622243e89492a2846893146c142494aca36b08a7a4224a97890a7e5542143452f02f963344a323212f12f2c4850b1232519214952d04289546c9793f146484aaa8625a4bd3d)))
(br 90
(br 142
(k 8 18 0x126938a794b1492de4b52f28e494c597708f0a14bc92a4e1261dc9297e5b816e63ca125ea79470ee62c3987d0baaca9283197216e25e50aee67850c08f5352b34663c50d752dc24c47a4a11e2f8c7a762b69785b8f69389f0b74cc4cc4cc9da5e67a3217e1a25b834a9c96e0bf2fe5ba861732dd6f2c614e9d85ba8e24c2e468a9e9385b8fe28e6789793e14913e978a39425944998309f1dc2dc93893306284bb89b28c5944f868a5aba85c925037252a48bb2fc1e45892f33d1b16b16e2624995548517)
(br 150
(k 8 16 0x29c29649d3b08f2dcbf2a62aa24e5ba5e1462dc9f05f89f9822c53b08f28e9787b0be2dccf4649b89b89b84a4b75244bcd1172a79471b31cc1662a4608a117212c5ba8e1669797e2ce2fd2731626d1b04bca733c4992114928c2c4678a3126928770fe28e0a511c2b98219c3b89394605a164a709159cbf12f2ce4fa1613608c93e5184289f176978bf4942fc214a71a29c827c9b8f6172284a346c4944299e12f0cf1554bd2510253848a422e429c93166126518c6830927464468518752e4bf3041f458849c834bc4bd1913a11920d21058c592444f97e085524a12dd17)
(k 8 16 0x67a664ed1905f91949c4ecab94945cc682dcb2a2e4bc4bc0faa397e2dc2fd1917693aba12b49c49cb713e4bc9ba960bf0ea9392f26e0ea8b92951449cae85b52145d3f08f09592627e4bd1716e5388d2140b749c17357d1727e5f8cf1f4a4a722ca49d334940ce0e69f8a351c215772ce2dc1cd2f15717c4d85085b85ba8e2ed4d0a393956d5d13a9393704fa2e12a5b862cb757ca688f0acaca55c33cb751c67d3703eabe9388b823d4767c5b81f47713f24c3d91749cbf4951b)))
(br 154
(k 5 16 0x1fca113719f4bc4b2dc13c9b14628e4b88f13e28e5994f24e1425d89794e152528bf)
(br 158
(k 6 18 0x25e46449cb72722849b8cf266106126a28a9272060a3222e32820c439192dc5b2444589b12e22e4f8244bf24c1222d89b106164a309f17e47a5a18214e2565fa4e4e50b0a74cca50bf0bf13e2651724233c8d)
(k 8 18 0x24cb90499491940f48511e5b852c514cf2dc4794212b2dc1424b4b75152f04f1721f5271a2051a4e5b8c2a5e8c88c8ea27c10a9794e0fe28c5888daca2624b4938d15d43444b52f0c1465450b297290a2e2ba0bf4ac59a5a0bf4ad0b2be23216627c2dc58859a4e16e44a32106c6a5a9785f8b34e409111e5f8a34b53f26e14717e2cd2713e4fd1b093058a4e4bc851271272fc53982093a5e5b84f8b721c4bcb90850b92c47b0b146c20c4487516226c4994616228cb3055ca727e5887f12e6082444998228e16c4b96e1265197e9683e85d8c11622ea5fa5a0fe0b2214244b14b45555f60d3945ca50978a480f5491225b8a494223c5249713e8d8608b72eab68d11454649988da428e89397e55495))))))))
(br 92
(br 137
(br 114
(k 1 0 0x0)
(br 138
(br 103
(k 8 19 0x4284b89d17a2fd2b09b1ec28ab094f0e2544d08b0ab28e84ba4e0ea26a2564093226a8e8bd4bc0bd4ac6f2b22152512f1252145eac60612844cc8518e4945a8a732401b52b23a3254d2854f15206c0614744742564843089512c5fa9a4c84ad4f20c7f1271cc5497a0832f4959654940670daa688ea66508711023249288d21410a14e8e81fca7a9a959424e88d84e85099219c29c8537ac087323a9796e15f3222745a97d4ac4ac752325042d5730a74f420412d2b26a09a3382d52b1d420cb75245142dd491495651d0a78b511a12e6293728440aaa16a18a4684d92a2749a91d4ecc1)
(br 99
(k 7 18 0x5756148ccb2364945b8bb863d3f13f46cad8cb2dc48c873060509212f47f5ac46d3b4749385a453c8747413652821c5f94a2a26285294626d1d32cc08304a55cc21ca10a1050865a466448eb66464a8865a82aa97a19c2aa28cbd20c2f432cceaaa274339812dd2f09f96e10e10e518bd0a32852f12548cc90bd12512f28ca689793229a9f8b75550b)
(k 8 22 0x2789596b0908fa2f41ac284528a691b2f47d0cb17a28896095042a9a5ea561dc830b5a9e60c918cb19c7f09d3245542f205e8d62ca4a8cb12c7d2ce13c5490b5352b23a3253f12b19228c14eaf89e9396e0770bd292958c92dc8d8bb2463782564a8ce895b1e5e80a32f49fb1e418235540de4e88532426aa78ce15563d1d07f11a2363684a83f89625252a3a0bc648a932cb70c95cd2f06496e14616e2f6b589e1063f87b07f21d3713748c4fd0b25c9d89589929a46cbd848c3d93225c16418c458fa4399626e46865a921dc1dc8593b2364bd3f043a5e03990e1fd2f2941828ea362eea682953723423a4c94d2d44e9420c61420fa284cb12c1964bc3053f2851d1065b84bca149c53450841a364941852f0ee1d42380965b9374ac978fa041a7e5b897a6eb184accb1644ad2709b9425551d2f4bf)))
(br 144
(br 110
(k 1 0 0x0)
(br 106
(k 6 13 0x3bac649c5484f2dc58ca72460bd24414248aca2c6285110a12accf06709b13c4586f085a9e1649894e55d470a107f2dc2dcab9069f84894f32421cbb)
(k 8 19 0x4ca4a5f8c70cf46d3b0a696e2d46086385a97e30498a768e89d8ab55c22e5f87f21617e9a8ab32c2853d1371792fd1111b0b096ea7846c4e9325f8a309daba8888da7e3268b8aa81bc7351c1222a45589d0fe5b92b192ab8514711d44a8106548ab296aa89d117444938a792aa68594245112fca30474731452444196e254939329e80f428cbf47428a28a52c9ba7a5f92206f2443f83f8aa638c932c10e6393f0fe2ac0994c4bf0a097e53c9145c28c20cbf1d44c4cf0d289b2162c43e8a91843682a4bf09f8c24c92222e518174a31d455aaa17e1f52b192132282488a913a0d69580c751c8367c45d6b09107b2a49599eaa8c92dd252f444417a3f93b2166394724e1bc45d3f11b09d1064b93d0c131c266a389ba2e0834f46493a4751104ba364d44391113421c608b614d4ac6491d11a5582754113b16d250928f6264bd33c2ac648558c719218ea393753c4dc7f32cc5)))
(br 141
(br 106
(k 4 9 0xa49312444c4a38832a433cc12fe3245a8bb)
(k 8 19 0x2565b8c70428c704f2a4b72f4b5853cc74ec0bf5144a8c72445889d0489524d89fa6267a4a19631c5093b0cf29c3045fa4a18c24a5f8bb25e3d96a0cf0a30a53043f88d1322d4750cf26c318609066387b12e29e4944d99210a958bb31414626649453c5fcaaaba97897a762fc5754b21c9f98e25e3d80912fd450c998e97863982438b54dc2fc970a518e2c4a714513721418ebc832a6e4bc6951112f4c4544c909a8fa25ea2818d5d29ca12742444dc979311424e91a0b14dc9502ba29c854bd450bc93a9b85e97e184a513709baaaa484ea226096e05e90aa283e98206124a5e82c9333049b12a0a11326092e10e5f8b714e27e14227626a3e8a10ba1c41843e8f6161184c890aae897a2226a192889732ea515515e452c25cc9af20fa92b8229e4bc9b99107d615af0c12221ec4949b3142445ec61296276524b2aa2495312740ee508bf11a25429c9d1321ecb533d1d))
(br 147
(k 8 17 0x4bc9914ea48c915633c0cf2749e95d15d28a988348d6a487d14912f31c594b70b529c29252a621f428e324a50f62ac5daae2ca6789521414e978bf0bf305114941ec679421460cf62c9886388317e2dc9d15692828c85a5e12f1926386496e2fc548750b7244a7a4a089244548a595b316a3a2216e95a8a2ae4bd512f40ea37828a8893a2a4608a125cab8282859451d44da5e0c126c5586708895624a304674ac21ca3a5e0ab444c933cc51450cf574459630c92d433cc10872ecd5)
(br 96
(k 6 13 0x8323a3f821c18c9931425e8e8fe6383f96e11d06b3152f49429cb50b08b55cc4d53b2223169e88d13b254a485aa4a0f62220f64b94b20c53d2b0ea28e21c6706930e5598a67824421cbb1fc574b199e51cd5)
(k 8 20 0x18a44418ccf03a8979066289105295121c25cb14744bcc905333cc714e0279964451d27a4d4a596e4284292a142087244a792f06333c850458de575470b752c29c4f04390a5d9aaa282ba5b94f13d4bc852962225349899e1960c71bc9b95f0852769790e2ac13453432d2f18e3548515f52cb70445192aa15521d6f25e57c8545c31c284b733d4504bd1d214612f4444dd0c51764d42ca5ba3a4bc4444bc678b749425ebc9373162dc98a3a25e628bb11d45d5d0c518f2ca4951d15d45d690af99e53c5749293b4749e93518a18e22e3f88e8c533d110b70bb4442ed1d4bd450444ab92f574831226e93a01364397a638671562ed2f0911064acb712e4fc538aa84446a93629c3e8971560ee5b9221224686726a25426c4b98a2749599e16e6e9521ba13128e67a4a15633cd50a71dc1bcc712f32cb5)))))))
(br 139
(br 114
(k 1 0 0x0)
(br 144
(br 110
(k 1 0 0x0)
(br 106
(k 7 14 0x27e2dc8310e2862f29292226e54c2cca92866785085e88a55c4dc64d4558c114cb13d3242d62c6a398d5e49e8c9246968b18c917d4f1791791fc9f84b99650c1fc772225d86485dac6bb85e8a7a5a5752f09f86f29c20c2f45cd4f13c43a8e2442447f173048a5a9fae22c697892827a7e32cbb0a118a6482789133d31)
(br 98
(k 8 14 0xea4c92753c6f030a4a49c549154bc0994dd5d24e8e88d84ca9e22a10b555254bc11525eaa8c28e97a11b09d1554952f23a5e89e1820831624743f156126648304931bd3f05da7620c26cc901b4c90bb2646f2464dc0da5589ea7996444970519921925589f9252f48892f17c1848a9111820f6132888930c92ac9706122a9782f51d192438fe060ac64194304f0c1141494831114bca1892a369b8a38ce04f132152608ea16a3048308a97a4f51155410649c3a9822f4b892f4641424eca1a6e2365ea3a324cf)
(br 94
(br 103
(k 7 14 0x4dca3a224f42d64ec911551812ba2344c5272445546722a4c8a3836aaa4b4754941362cc96867554a189d9324c51b15d11b264aa9154741cc4188aac615258c5989513a3d83d854a4a2549124e1064f50b098a368e96e2362ccc9)
(k 8 19 0x2f91d048aba1cc9e8aea3a49c555151bc4744a8488aa4558d02554f1154bd1d58406f264b18e606b2647f126137454950b1aba5192718d03725e1f430ac224a444988be5490609885ba7aa68a312a584ac9115549384a8488a31322c49396151d450cfaf2594132588152aa95d46c9d90649c5853f1551bca1a8e928bc9192ca46c58961067cb0a3628cc58f6aa8aa8a39469e8ea10b20c519432465651503080dd25574939151bc24a8a84e932b09771621d56305ba62554a28aa9654dc9e85ba2a49d1d2fc25a0dcb58a1931041a5ab590b14f62d6314724e5953f4944953d02fd4720cd08a094724e48c51d191424882dc734b451c518b713250c9d5140c23162f241952928550a996b2c692aba2ee574a7a7aaa8aa96547426e2baaaa3a44492875454c705d14d2aa2ba8a96e5842752505596e4f51112532cc9))
(k 8 24 0x2ba2646092f286654c9a6e5142645185b825c3592a234ae88125e9b9690cb5cc3053b4741968e8ce4449289287d19e234aa86d1252dc33c5ba3a41802ca224ec3f86d50cbf12e554659325d85b8928a1254c945446d310a2a6e2ed2d2322ba4eca19650a89550f51d12549c4754511d1961965d88324a8a8418aa82e91b1824984c9669289b9422ca4c51d33c19649d1d28c49460a5a0930ea2244690b22a284991430994dd1d0931ec9698e27655c969560aa95655c96855a4a464c10ba4c45751b11a5384b4929461fc8d8c7324b513b0b08a32544ec658ab3045ba2a494b29572224b53d)))))
(br 138
(br 149
(br 95
(k 7 17 0x13d23a4988d18127446cbe9651dc9193249420c2049909193216aaa92628cc125a1c44b450c3792a284b704c8b4836a8a2dcac86e4a84f12e6583f8b744428c8d8b70a132c5245093b05512e6591b30426481060942264304cb0ca38832cc149428492a5a1274b5112944bc185b908319608b1844e9322a5611815141844c8cb086164a10bb9965181547f444bd)
(br 103
(k 6 16 0xa11ac5ec142544852ca5855907f2ce60824d1b0ce5a8a69611552d28db3e2c29285b9321424dc2d53b4bc950508498b7304368ac96a1829792a2f4214978c124e2f51b0e2c89110609115ed3d)
(k 8 16 0x2223045090e564514b484cc36a224946090e14525e1fc5d90e2651b2945a8338408c10a78de6592a24c4c8132b3a362b246d11143236264c10ce0c15649508517f304339114f41671254f32c8725c21c2cc4ecbb9962d459d551bc2d55f0be4f4979461434cc2ce2b22c23692a27a9e2fe59428ac78c790aa792d2225b423a528810a510a2046114907d2149192a0c62549d16368c4746482eac829491991112438b088112a166a484ab22a785a3f82f48514f06897a322236a7ac2c7ad214521c53b5605c53ccb14f0b417ab48a7ac6514388c163488a5e04a89d22493ab24bca3088a5e62c214a29231494747f24e9e80fe5281484444b294850da3044b88d21c0e65842156721c5993a041ab252b221590b32f47f07f59c3b81f8c13223452d1960fa3692a2de0fa6587324e9e8a31bcb7)))
(br 146
(k 8 18 0x2f410e4bca5604c18bf1528888d16a25417eb08a0ab23083e84a91a0fa529820da688554571452dc1fc4eccf29eac8c714e2b24383e8498b514a26e5e8b095950488aaa2aace97e1791f4e089b0a0a762765cc5fac6276cd849a9e2e6658366a0a769faaa2762e6a799f28a49d0b0b527e0a517aaa8b558c2d47d5fc09e6798a979064f413a9e8b514e13a2fc6590e12e3041525fa2210e3f86086929c5a94a1822149509d94e08929d114bc12e429565d82f462a5e21c4e8308b713aa09a10a28a32da88a7a25428c9e8b71042889e8a50a098e5e8e212a12e4e84287a29c5b8bd344c9)
(br 155
(br 142
(k 7 16 0x2c21964ed3d16e0fea182dca105293b2a62dc96a924fc949633044e94d2fc25c040b3e3694264417c9d9825f8304bf35a2dc5099119243a361770be1fcb193b10e4f4a316e688a68d117332c10abc8508b56445a54546c53481132196c48d08d14a4608a282dcbd5ac5cccb5852f)
(k 8 22 0x5189689d97a9782948718228446c951162d44089daee2224697e08897aa49260bf4f43b94d11a2764a8731364c813252a7634443ada2ac17e5a83992a678608d097eb184ecc129c2c2678a7053a762768d82553b16e67a5e17a28a5289796e518c882353b59caf89d94d5dc5ed9f27e54cb197e065a5e9d91116e0cf4ed6b2664fd3d20c15f46c2fcb090629a2fca8b5a2765845ed1b24658d9f306276236968bd0bd20c65a5eaaa9e16e1450519062d53b31d2f14e25c670889461468d8a719e0a331c09e9da3658c558870b529d2f04297a5b84b89796e4a82f69d86b266888888e619ea69234f408716e33c850c51c52f53c15625d4f32cc9))
(br 161
(k 8 19 0x9799e12f31c4c8951ac3b89d8b0a3622c5e91104c9826597e17e11b31d3b28c2362946598e14a428a312a3045590e14a5383d85290e0cb1ac6f08102648db1e32d611ec438608de1dc23511087274bf0bf0999824bca50c113c5a94e09e25cab2ec25e12a67863a7aaa8a314e25c6716e04390aac84ba7a12a2acb70850de4453307f2365182dc9510e9383589b1564ec65a5e087274528b729c254cf32425c58c9d933102978b0a7a5645f858d6127a33abd94216e5855f1911c413d25e6584b92a24cb29495542dc554a51844e8aa97a6884bd632d64f4948ceac257c5b86598f5642f64fd55594c1013663a5e6744b93332c3045fa7631eaf84ecc12bea4b0e043996a88c11592c25e4a10a157d7d04a84a8cb2d416a529825f95913b4f40e2528c91564b89fabe17ea789f853946978870a74cc27e4a4979823243593d0da264cf13d17f4fd7b5cd1d)
(k 7 19 0x17a0c717e9794d0ce2ecbb9962aac887313f42cb6814161c85a5e5ac889512f6aaa7653c5fc28a1ed1126659c9f9761766585da7653c3056b0ce2dd2303a8bb0bb2fc5b8cf0752f4b6a222664ed2f4b41fc48d5f19e5b45ed2d27e564a78518731914452f09fa461a29688725e444cb3243245b96129e48d270d10b98a8ad665aa629a9d85a4cb1025646457337a57c3994f2a69786592f5851d)))))
(br 150
(br 106
(k 7 23 0x14704f1965ec4a9765cc1b4c908719c5ba9e5ac488b52164cc12a648ab2d6136a390b1634cc6f24655c262438b18184872ecbea9e2ac515332d642c918fe33c2fa17c5d2161226485d89e21c2dd4f4f414f13155c872be5ccb58cf59c918b192a46d8306ad4f14f28485ac633ec18c92e64cd2f)
(br 110
(k 5 11 0x13d04b8f610e2c49d1671b42449eaaa13d4eca39332c642a2224aa68aa96e16e5f91d)
(br 94
(br 103
(k 6 12 0x12f09510a5b842a565042442cca0a5e92850ace4c4564a89412629e80dc5d1262cc5ba2216e46c5097e1362fc1224da3622cb1)
(br 99
(k 7 16 0x56460451a5e24a5b94f5e4a68ab8aca4a988a5092946294a78a11d4c584dc8c90662c98a22075214548378589572a2c49961465b848a360752a4a10c093b4dd4d1890b15353115326e2d6b189e8914c49d8aea328885249109da5e5157921659498a4aaa82a6bf8de1965f8a6a9e5248d82fd454dc1592fd4527a928605250bf444ab86746434a8e0b79314f49da22534a793f1252dc28d1b042a2228c284b74bcc916f0911624292712f4651d)
(k 8 20 0x5081b83a922285110de2744948d89793b1842ca92a4e0865482f883444a30928f6184b10162aaaba5149115528cc9838a3a041962488e6043554a90399521bc30a566582187f1562224e89509292b2745584e94a2546f1551b92549292213d2744744e889294488612aa0592444f5272824ab1a27e1555649f8c21291bc910a514d1bcacaa22b2c8848b060de4a837a7a27a192474610612a2aaa5e07f18429095b621bc28c872d62444488d19624c28d4d25e4944f497887294d100ba3fa620d66894622428c910a324c714418d10b2528fa2a214a9e92f112275112140d64284288897e494430ab2325152b2a4b7)))
(br 90
(k 7 17 0xcf06f15513c464b384694a2baaa97e256508b31552acc10bf1ac02caaa498a1304950c125e2ac6708111227424cbf1521dc5594614a0ea5193607f46cb3867833c5590b13c5989524a6091b176978771463248513b26e1262e99614a1528d9190a5494648979964c4c7)
(k 8 18 0xa286d1bc1254f1591fc5e43888c8aa9062ec854bc4f41b44ea2246c5d0428da5882149d01ec6b24e1757107d4453d0274490b2a29690c20bb214378da5889b8b146c2ecc125c4a83253d32c27a2c87d26213d4fc3f88720c5894621610a22454ac646c56488a5625e348106588da6596e1410958fa608aa8634441acbb10c44418cc11bc56436a621062742a86112e2225d8932c4bf1110a90c9274b28c156409e60b5a29e464a387d0c9274b104e8ea554608b21b45c4648429a22dca08c10c9444658648b11f53d16327610a6493d0852aa85a5e63833aaa9194bca884289b9454bc6d13730446cbc9192c6a4860a56306155564854c44c42628d9832fc2f28d9652da14a989195642c41cd711a24652f2740da0da9b92b2fc999590c22b2182c1a3629e16253d592144dc6091931c4fd2f32d1d)))))
(br 141
(br 106
(k 3 4 0x14528e28e37931)
(br 142
(k 8 16 0x33c43826e509825545d860a4a5f85a89728c26e60a5e2c45e82dd2f09d0a14bc611590da5f85a90a2ca0cf2fcb517a488a48b52ca2b2b8abe0cf2fd910615545845f8b7a5eb485292f16e26e5f95908d16a2fd2530418e9299519e2fc5c56525e58aba15955457431c612d45888d15931414a9790a2ca488bd6645541913055550c14aa18c52744bc64c9589d2d257c5d97e5a8b28c52aa0bb29a5f8cf2d53154450c58493b06085594306a49a50c12bab28cb564574bc84e92e5fa6e06794f2c466537214688294a33044882d4bb26e5f858abaaa89281623995f196928bd2ca2d583165565690a78cb28e61cb29432fc2feaca6e95809d5e5492feb49871961935e5374bd45)
(k 7 17 0xa0857d5921617e1fc67b06a28518bf5745645f9552c414727457545564146ce9552ba6080852755d17e554b6ab232cb1020c852c4554a30c12fc2a4b48ea14664b06528555590c18490fe28cb38c12da0bea692e25697817cb114621c978da19e2b24393a19e5484e8aa931286c198ea298a026252a8a264bf0cf60c648254cf5a4214a74946396712b4bcb5)))
(br 153
(k 8 20 0xc9332a284eaa2184b48ac95d27e324938cf26215d04ea222226090e2549716209917b32452a2232c57cc12569e92f51451cc73143449f96512a184910ac8a1a7a4c49492f5155508511128a62a9a0464af9716945dacaa192f09397a4ed5109d1514bd690b710e1516949732c5942e6b592f1324e93b0da2aa65aba2a24bc6106dc970a55644a99629c5b8cf13a2c22d210e50a7a544ae84fccb28d650cb4bc25e2d2b78cf4f53b30427a5149790a49c4e84e8c890aae85098248a3a18e0bd31cc50bd274468ab12a25c538aa96e12e2565b94a5485188e98e5a85484387f19e1769ea8a534978b53544f4dd)
(k 8 22 0x28a4ac5149584bc5fa8a1b8a2a7e3442fa2fc4a8a7a7a60860946634638a385d91117a4e85da7617e53d2b0bb2a42ec890a1a222147509d08d4f4c151413157c8514e6494a9285b8648419690a290a18e519364e89d95228e6084db561734ec910d619e4585e8b0a7ac58ab11917e5a41b97692aba28a5749e88892b2fd4d0c954425e6385193d19e4ac5d98209e99e2ec9fa3221ca7864abe2229192f18ea2850c6092e31d513144ac2ac2de19e8590a2ed2f0ee2865f86388592b2fc990a728d252d428c122a985152f1462fcac8ae8b32b258cc5ad24e818e30ac2244b5494a893d2560b549426c9d92b28ca2a8614a5cc2b2a2a565b8ae8a314a306564494bf2d429450cb55f428d9915131c2fd2b12b1495755f0929432fcac94f1434f45957d2564bd45052a7617ec589ea5616e2e6b094230a978b35a4c147459413a2fd5d4949e91d16e2d4dd)))))))
(br 133
(br 100
(k 7 16 0x5e9450d124a9385eaa225a5384952d25c0c69e8751254b45ea4224a4e86a94a3141aa25e9294f49c399212d428c1a2494bd0928e628d2f0a25b8a78ab13a3f89392e8a84852f09e8a7044a765149394697a2a0d10d14dd1514e4c51b12713a037a5a25a13d2f0fe4286106b4542151b05924e5194a13a90a4a13a5b85287b2d4c70bd09549446cc50bd12e888a7050a2a2226293a10a5a8888bd1c4cf)
(br 149
(br 111
(br 44
(k 7 15 0x29e62c4389792355ca491112f12f26ab49212cec084c8bd16eb188aabe0e2968a789093d2224c8a297a62d55091a5a17e5e85199606d2854f096a8ab18c092d222c595f2c42c427aa285293d59d2d26a2d4a792f048962aa9630cb1552145a94905fa8e96aa24841625ea7e9883b8a70a721c2c42e92e12e46843859c8757c2f843a5a1424b86f0a115ca505190e658a38772f53b)
(k 8 14 0x1c45083890e55415c43842a5a17c61cb74c41469d89493b11a428439560765e82d5310b44ec02a98851264be9624884c52f13120c9d89dabe55d6305e80d4b121c42aaa17aaf82aa4d4a110a5b8bf19616e5e8a513122aaf906a784f58913f1accf84f5552ce1ad5705090e06b2f46597e1cc29a3686329d4709094226a978bf0bd21ca48a484c96e3585b8d21494bccf90a32d4f0a10732c428e3e8a128c6584397a1dd3b0b7a5e2ce9f80aecf8b3b2629d2d0735ac4b56f29ea389f9632a2af828ccb27e2dcb192128ac382c4af94e32d234c44b))
(k 8 17 0x8892d182bc84557924e9286592553c49d472d624e092abe9394a5389291148414f2fc3ba2a9f812a65a2a2ae9389125c49c4f5210bd09153cac955242928c48a7896a7e0a759c9ea6e2b2aa84c94f2848313a8a96e0c096e21c5185907d31267ccb2b22cc67ca1053c9924a43a7609d2fca70a5445154bc09945424e529824fc90892a5a5f8ab2d46282dc4952d2f430493a424d426421cc13144b490a2224a9789b89083f2d66091114f14e97849d650554bd13ada89753cb7454cf))
(br 72
(br 184
(k 8 26 0x24a12f06308d67c4bccf51428a4a24a94894ac62ae32894a9625248d3d2a212f51c9d81f49d2ea14725e3e95913a5d4b1a7a98a2207d1152102c8655143e892a7a24a978a1254df07315233ca598e4649b83d89289298e3444aa5e28c344b749c24c538950992fc6f9372320d65596a1961964c4a49be49c9b91916a9f8938df09097aa79490cf2d42d5372524448ca3617e2dc17a17a5498e9282fd252c45585886896e4a81bc8518224a5b99e24a1845a8d12744b86794e96814606c4ea5a2d454a4a232a8898a964fcdd12127a29e5380ba90a5a27a4b48d16a988538df1164fc21c7f1ba50821d311169784853d14d46c968df59c2849516d27a12a929111f4d5)
(k 8 20 0x92a622dcb392d2ae27a4b46ea5e24aa786fa7e17a24a2dc428a71a2969511829385153d2320bd0dcb597312e16498a4a2e64aa420bf14e31d252325a8b58cf05154f52c908b3a5e4ec28a97a226f857d2325e9e8ac8a2a429f84f4df2ae1d4929ba4a449422c688dd4bd2d067a5a37cb50bd1be4fc96a3625a495190164dd16f4c4ac94f28a16ea5a4a5444a89296a4a49e93f4dd551212624949493f09f94e4952d14f29a0fa9292d49cd509907509298e16e9694f27e1dc2f2f48d8a705e9274f44e81d4bd4b418e968dd24e3052512a24a8d97e1bc28a1454c5552ca8893b24210a32d25131284a489284a8472fcbd37c48453821d4d12a378df3544946f8c716629c358952d547))
(br 65
(br 177
(k 8 19 0x9e8dd2a49884f5270a912e2fca58b725e9285e99e10a6a89792712e33c5f8a929c49cd14b412f17e52a4a608c51251271325f8d528a5a86e93112d49c9a95518a1aa5a8d2a8a9f83926a8e497a5493b06e97a5f85f86a96e25cb29732224ec4386ab2e4a54b0539aa25c7304ba7a4c4cf0cf24a3744b498827a9a4a4d560433c5b8dd14e2529ea4e9089685f89f96e25a2d49f94e9789fa9627a9d867a9214f26411697a4a28c4f4358a52dd270bf4651512f14b4a4ab9532b6584a493f29e4d4aa8a793f2aa4b5311574944c421cbd16ea389e94f454df)
(k 8 20 0xbd1372fc90a4a24a6e86ea7e3142fcb51250bf2f51b13f097aee9b89793f12f4dc4dd1b53c1ec5188519653c8d93f4ec294a745416c9e91124a08753d4b37c2742a44b88b2d63452d29e4fc609450874848d83796e4dc4fd2f093897897a4eba8b71461b4bd2d65544b8c117b0de17a9384e9325293f12746cbf1270ee5a84bca993f49c4fca79aa14a5f94e0dd484a884ea8a4b44b5b127e28a55c4c496b629e888a6a1ba2dd7d2921462745384394a2d5250a716e4fd2f37d47))
(k 8 18 0x5644b45b54532e61c6789690e29d2527a13b4946e8b51025253729e4fc26ea292d24225a494b52328d84f4bf24226e44426e444a524a63814a4098e5cd8f4ecb784dd3b57c4f53f16b222679630c75642fc65a9e0a52141b4bf14653a2a1411661aabc87d4b4c38d11960c14b411d2f30e5f82941f53b0a91262cc4c8c514aa2a4a6385fa9e24a0b517a5f94931ca78d546c0c7295250a546c2652112f4646a8de18e9f84bca509fa5a1526052135425a5297e53a8e0bf0c110a25446af262c6e8b30c711a628264931465aa4a15f16a9289297e4fca70a753d27)))))
(br 141
(br 140
(br 157
(k 7 15 0x18e26e17e6391524e4b4b516229c0a38f69f89f8de21cbf26e31ca504c8a92aa504bf1924fc555152f414e9682d51531c488b385e98eaaa5e0c71ec265471472cc5395512d28a24a1324b499922a397a444264711253243249f9370e28a8a389122a6099e0b5a9a4cd472aa2744185f14714627464a7e19e938bb25e628df)
(k 8 19 0x5a8aaa4aa39672fcb589b2ee12b5ac6382d4418e6355471361152dca3aee9f8a38c112a2746a84998a4541522589fa2a9583d8b516217a5b99215228e6285743992d17ea396a4546714125206d1329293351c24292941302ab9771834dc4b9226784dc9f96e0de31d470bb12551cbf17713f17e9bad60c93146089125a07351c5f896aaa5a83147b4fc24c670e214e8a85ea2217a5b8549aa67ab2062a6e678bf0c54fc5ba6237c4d43982d52d26a2945b8b394d4555915925a4389a91514a2dd7712d1331928a89b2da5e84ac9316631c5e98a9784c9411252d42fc678c285b8cf62c2fd4316619e50c5996a92a8e0f64ad1516519ebb8ba86494a16a8a89930e192a0a5e1922c44997f10621c9592f1766285fa4635527))
(br 136
(k 7 16 0x5f94a18e1912dd5f14b2fd370998c665c4b55d33c50c2ba638b326e4e9a313761c68a4e17e0b719eafa4e484a595512d14a9b96b4ac4dc5f96b266574938cf14b31d2f04e97e33c4cc4bcc905552f31c2f82651d2fca50bf49c52ccf4dc5d827499a3a14a93a568a8cc8679752753111d25e51ca494126e13231ca0ad64cc1315747d12f5052d0a3344bd07f14b0c12648a8515371369991d33c0a898e9b8a2a8e2ec9924e1f495a5e628df)
(br 138
(br 149
(k 8 22 0x26ebb932658bd0c797a2b265850824c258fe6dd8f0508fe2f5810a113cb70b6b0233a9e2d52f0ee1375dd3f0d149c4dc9712f24e5392d01b58d10610618d6917e12c2fd370a6ab29796eaf89397716505bab21292b2cdb1e29c498aa9815dd4f21c9f80d825c850852cc49cc116506357c604a8aea2cc5dc6055904d27ebab1e5ba9e2d49517729e9b83229ba9e29c938a7982514bf0a11329799e17a04a9592dc598a753c9f99e12f2dc8ea6eb58df)
(k 8 19 0x24cbf12514e2552314f14e679671d497813d2f1065dc24c6b13b33c6845290e0a094a9789553c4bc6724625c538a780bd21c75246639674ec59c91abe53405e9263a84190e63a5e126678918ce5fa6e26e59c4bcc727e524ac96e37c4bc4cc2dc5352f344378b531cac82dd4349c50421d3326e2d4388a0a9612726e4aa922b2358a0a5e6782948712a4dc564a34944bc5b94e6485f82555912916a4d54b0932fccf30618e545231295849d80d6a58bf2f2638678c72d4538a296e5dc518aea76246c3a4e37c29ab48a716a4cc12f674851844c8678bd26a294b582f56b2ee57cb70c68bd31c598cf14e979730bf14a51ac216e4ec55491863a762dcbf0bf28c31d2f3053704ed3728c5e8950a4a6e5b8df3451d1271432fcbb))
(k 7 23 0xfe2546f93724e1bc484b7095634638bf0989213248709524c1224a4d525a1215ad2524e129354969250eaaf8bb5c40d51654c414e5ba5a1aaaf8a2a8217a24d4f0b749c9fae21aa949224d4cf0ada42494b389089092e024d2d13d210968deb390e2426792553c33d4b14524a0bb0b30dea4b022dc498a7179091524372da9684294aac85ba7e37c638bf24ea39552564749d92f))))
(br 138
(br 103
(k 1 0 0x0)
(br 145
(br 114
(k 1 0 0x0)
(br 111
(k 6 9 0x1dc2ea9d95f16e95850a5e2561964ec8716e0b367cbd0f6a78af92f5641acae89b9964acc78a890a2aa9d89092f4451d)
(k 8 20 0x9094f2be2221431bcb749c0950d61fd434753f049c196a1aba2041f52d0cb4f495a3a1ea5e12c1fc4a9430b7182938a7a5603588890a2a4514552f49696e978ce10e3a843843a865d833828aa19114752725c59c43853ccb2b64ed3702749350c9e93b25a4942052f22225e2d4929969582d52b19c2ce95895a6e2ba8897a36a254b712f0cb25e53d6112b52c0ee6587b25e2dc9ba7e2f288a3a097264659112ec24c2d4a525e1dc9693b17a022c9d50d1d4445ba4e5f84449284cc61111494688a74bc14b2f44aa5e21492a9e09550d272dcc905e9454bc4fc978608a932c4088d2fc50c9296a04da5ea19590529825f84389ba9e4fccb0cd9372fd491110a517a97a7a8e85745b2dc17e2ba1525faaa5e8ce025e4ca862ba5a9965d44e85854330432d3d12f4442f4b74752104292721c274b7324c7)))
(k 1 0 0x0)))
(br 149
(k 8 22 0x137444a794b28a4fc729330a58215552c4be89d2f25d413a96ae24ecb08a596d4f44f5512ca0ab67ca38cfa8a09d5145997a2ae5b80965f843a96a29b771c2c42f48707313a19f21cbd10aa28a3a224c8508a3a624fd8b1372ea9da321610de9d92f27e9094f0a7143262c38b726e65c5549d94b24258498a8e17ebc8529790a790e5893f26e2ac9d99604ba965b89d1511714c4a52422be4ec65d711ca5145e96227e57cab4b4294ba897aaa4849ba2206b53c2f492835a9e17aa2b164ec51caf8ab27632e438bf0bf6dc9baaa24a2f4379662965149fa86b2a3a9196337c67927)
(br 140
(br 114
(k 1 0 0x0)
(br 145
(k 8 16 0x23a24e2668ea5e17a9b89991d4fc9a89394a3546e96e2d417a2864fd1d1bc338c91371fc614275331333144884daaa4d4548b50874949ba5e6384f42c4274872ce37ade11d4cc929574bc9f8b529c3546392f1ba9083a8a51220a5474bd12f4f45d8b526a374aa97e12a1622546a92e4ec22ccb14e2dc5544b8bf09707b2fc9909732c2f4438aa8ee08b2549f9964ec5b4ab10a2e24b9620b11563188516a10a4394e051555296ab93f1dcb7244674554a3a2232c9b8770bd4fc4fd3b058a7e3084c4bd2745545b892962b2a3a2b24bc4bcbd0b112a2ac978bd0ce2964f4b75c4284cf95728a4ec33aaa5984293b13155c1324284c92a2624e90e2845984395625e538d52ecdf)
(br 170
(k 1 0 0x0)
(br 93
(k 5 14 0x21d272421ac50a5e50c99851c989aa254df0ab12a37d6b16254c9d8bf)
(br 147
(k 7 20 0xa38495470a38ea24a418c726c2a68eae663463d7f1262dd8b18b6ac51cae8d124aa584954716a29c68ab62ac9d93304b9062fc638a71262dc3a89da8e16c4584b8b32de4fc498c717e2dd8b12d4742cc5f8b714ead89b00d52d494a08771a22645b8b52ad632e212f484c9)
(k 8 28 0x27e4f4b29813549b83587d26296850a6631c5f85b92f37c9d8c50cf16b24a20c378d116a63c998a7054a66266a595b33c5b8c71112fc29656d5919697a5a09b354588cf17e29c9b85e9062dca192f37c4446f8d130e2cd3b05090624a6f93318a9f82822d4d530e5741266aa4a2646099e25c5058f14e4cc4c4419be58c638b728607524c5b8cf2669f8bf06a97a262419571421d46595d4bc9da42a389992f02d6498ce6792f14520c4b9372ba12f1f52d0a137c33d3313750d470a3ab29f8358a12864fc9992f5c451d3b5fc51c1664c87719e2c5850ea1be5a89baca1430fa2cd250ab21428c8b16a969220a729a4949eab21b45a99212e2d51d))))))
(br 136
(br 145
(k 8 16 0xbf1d416650caa93131d2f26e0a504ea4a99a5e09d51c6093712f4b4c712f266538a1863a5a0de4ea4e0a29229397e25e50d214742dc51c4946b2ce2a5330b750c9889782fd2525e28a08e97a9659c4bd334b4c705b9554bd5708ea5e908979254dc2868e9310a1a3a4cd4549cbd09994e28a4bd2135415f25e8e98e23a938bb31451caa85546708d03e8b72b2588995549114a2292f13d2a20b10d6488a117e4bd4508b16e54d4706b11632ca393b5dc564a54dc0ab181554bb16e4282153d17e2dcbc82aabe87a589221222dc9d01370f49113258aaa284bc89d2e25e85549b9622751d11d13d0c4a54c4df)
(br 144
(k 7 23 0x28e3749296b2da54d2d29aac94517924a374b696752c28eac9455c42b26a94518a28aa3a6e2ec24a29c2a5b32eea384b4a958c52d5126a37418a92976978c92aa04ba6e3245d94b2666aa7a28aa186a8c928651c5fa4e4749d89d)
(k 8 19 0x13d2860b329c9284bcbb22c2ec4f19227a22c97898a4a1bc4c46d51cd514b27433c978bb19225a1566a92228a4c4488da11627a6795219e4e82c52d14a3144e8a928a21c9709790e4f421c2e99e54c21d311565381124893d3546496e31d3314512f1672862b29e90e96896891494296a289e0418bb4f4a58599792ce4cd4728696843a4ab198213310a96a3a24a0751222986a89719e4584893d1aa998b594e3452d0cf20c64899a3a2fc4945ad454bd3709d1372aa4f43023a8588ab24412ebd8de20c215a749455d414b53b0155554c44c54712f4f420d352664b4df0b1850d5114351d5d374628a926a09b1d43681ba6c463b02135630fa488a71a29685b9255c449458d2d2a24182a49689918a9786f13a2c45f97609121cc1097976a289799247527)))
(br 144
(br 147
(k 6 14 0x1731421424893d092aa663cbf93f2ee48d651ca4745d824cd51dc2ca48898ae2494918c717e394418c928e5e93b)
(br 157
(k 2 2 0x39531)
(br 142
(k 5 17 0xab50ca38c716e9196929615537d2d0ee06f50c55996058aaa4c46594b26a2d4969be9b9732ca2844993d)
(br 114
(k 1 0 0x0)
(br 100
(k 5 9 0x4fc978c24b49893d0408911264b8a709fa7a508658daa78b5)
(br 93
(k 5 10 0x14e59c1a4ab08750c4bc538972d6598a3a62968a3aca0df14ec19472522ac4c96548c51ccb)
(br 163
(k 8 17 0x9707b07b24c5389f84f1be25c9b4b4164910a71341263dae60f6ab837c8312e2dc2443993f1d45382796656ca10a986e2cc0de53a7e13c6f9570a713f4b491af61663d8b60a708724d570a19262844f0de4fc6f89722c264948a584d14b0752a4278730dc9499e3b84d86f0ab926678b316e4fc1663089e136368df2f429c1ec1ed732b612a5cc33d2922c2cc5507526c375592842b6499332f6c784389b16c262a68752d65c4538df14b2b61664c48b14e6782c64d8bcaf656d4f4a52d09316b2844d8a712e37d6504599e19e3d9232b626c538ee14b33c3981bab24c44baae1360a921c21c9322c3b8df2f46704887716a378b712f4fccb)
(k 7 15 0x16e0f6548a713114237c9b1961424c4ad96714f5cca592f0b72b2a190e0da21c9712512d4f46e882254196ae8375530ee5096709912a59d3f0fa18121d3113707333c5b8a986596e2ba6794259c21c67a62418498ce13724c750a9b2e4fca6a9619e63d4312d04399614e4db6652ca895d4bd63))))))))
(br 145
(k 8 24 0x17cb723a2a22f22dca889d89d842a5a988a5a862b2aa8545432aa4a90e1612a2204a52622f45ba9e10a4ec928cb12a2e8a195504a92514551c3190e2accb1474ec574770a5276988599472f451cb88af9474c52d2c51d37c29c6495123a1bea388ea6621c58a7a0b28cb2766f96916a304c193d0cb5151d2ae544b38871929b84b93b25a1fc5394716e5253f025a438ab50c254559960de4c85997a0b127ea3a4a17a5b9be08512a6f89716e284c78559969b94927a3582625749ba3a274549812f4659492ae4b4538c94bc4742d4c949c638058a864594b2f4928254b10fe4fc3b99625c538b71771969b9be25a5a927126284a493b1825f8e5)
(k 8 18 0xb716a244b0826ea5a86584b48991ca2d5331be4f4099a865ba5a2ec9893d292978c11961524f4a28bb23a2d44e8c11ca29247442875106324b19471269a85d97323a4ccc695329604a8c1244a89aa2d49aac620ca38e54a414f2aca1850cbb14f56c5994b0ab1ca5ba5e2ce56ca799e6a87d0539aa5a9791a254d2d49c25e5e8cb0bb19252c2d4488b2122c5833d474c52d12d4fc3144887d0933053d04890e1224b52f1929383e92a3948e9552869293b)))))))))))
(br 137
(br 82
(br 114
(k 1 0 0x0)
(br 108
(br 91
(k 7 20 0x13f2be3544548908713a25c278cb14122409590693abe23a8b8fa2beaa93149427e8e8b522a494d103fa2a3548e94204f4a2ae63e92b2521a2af89eaaa2ad1d1762f4a49351123542ac66c329764ac6591d11d1f468a4a08a22e28a4f49f9352aa2d47f5fcb388aa6e22e5389b8e621c6a9429785648e81cc2b1063e9555e41648708ea4a3d8aca921969885a8d52844749c9562241250cc2b2748f)
(k 8 24 0xd10c926230421579494468609252629e8b1a225387f0a094e5d89b08e94e4c84942be6287d3041bc18a8e9566586293f14c495111ba8b8318ab29c9709723c13d2ed2f28e3145ea4e2d608db66a78630428de14126c874ec17922e8e93932c4e93b0d61fc258c95ad2f14f2d645d6311559cad94b12f55c1154ec874dc4bd270a78a11a28e93518aa398e05454f32d6b24a4fc3f829e65a3a5548a95b2ce55c9493524a3049fa7213525d110be17f27e4b9970be2b91b25e49c2d48f1ec1ac4bccb1061bc1762593651cd5))
(br 138
(br 95
(k 7 16 0x4b84bd0b0f6142439821425a8b709d88e90e42cc113e63828c65a5607d304518a74744189f16e25e25e659232ca9c84ec870a11ec5389f46c464b54dc0fe30830b0e16e07b674418c74bc27c95a4a4e4b98afa369f86384749c96e9f95f24a2b84c92f19625e4e452c7d2dd3712b13e1426384f8c71841846f09f494872f42ec42d2b49c2f4ed)
(br 99
(k 8 19 0xc515221c6880be628fa8d93e1fc48cc105b9a229e46cc1474284688c52925bc1fd234e4284bb9592e22ee5e8bfb062e2b082753b4e44ec92aaa1822f42721f4548c63a8928d127c18cb711a918608bd14919691a1615546c27d3b2de8ea7e13f2b228cb58c124a21d3b246648438435392aa9d8a904593e6285385cc9b11629cc11526483a93d10a3044c81c46083e9c810e2ca722144486f07a1fc458b713e3084c94611e28423c7118228cc92f40c1694c49515542856d2c22140d63e8a14f468a3a142224182508631d43784e4a127c5b88689f31423c4289911a12c609520ea5a83e89f344142628284873045a8d1474cb4bc4bc5e91b2ca48d27)
(k 8 20 0x2d4284918b7304214cb012c4f86590a689192aa20c7d4dc628c91250a0abe29c146afab2146bba9248c9782aca712e25e85ae693823a9baee2c227e858be13c3785b8504b74949b91b57c2dd6b0a08a5a3a1d47d2b24947f0b724a918438b18bb08359c2ec3b18f13c2ce5db8e06f20dab0c64e41591fca30c2958ac87d474b718f27a658b1ae69780fe16a549065b91e0cb05187b0a30ec508bb4bd5d2720fc0fa5652f46c0cb1f52f1124948d8552a4b710e4f843ade5e93b)))
(br 141
(br 91
(k 7 17 0x13f08514713f2fc23cc72f46596b4941324a4a14bc24a49cbd2f25a85e94712a274305492f29b8a28949513045a9252f24e55502d5471475746096b2525e8c72a4494b10508b52528e88e982444428185372f4938713441f468813a3e9822d4658af8d12c52f27e1a21f8938518999274e460a5e544bd43409d2a28694726e264688a1304304b50bf10d0ed4925259465860a4a9a8509652ba26242850a7e32cd5)
(br 151
(k 7 15 0x27e17a0a9314434c10c555c9b8f62de4748c9491321426283e8992f4870de5f81d48e83e9822a4c51922441524d4a791d15d4ccc527c538d116a23a37821d8314f29299899b0e0f2be8851115542f429e9ca66192aaa8a11e5a82145a93e21d5d0998a095b1f539139114489453041333063085321c538b50de32569434c705e94f1623145090e27c29c7310a4ac8e82149f55c29cbb06f49ced)
(k 8 22 0x2ec9d05f8d12224a55714e3884ea9e32443865a6e24a49c17a4c8a1314588929822d43782a43e8c5494c183685ea4a25c9f0c512c21c5705090e15c304c51a28e847a7e24a24a09f1223248e90e4788ea22bf85244f8b51a22859d2ca13e8ea9e18a32d3f09f25c6300d8752524786302f4c12223148f0299110c65e93e438d113c32c948874d40fa18a1f51d08898a9a848a4a26a17a2599624a1990e0a65189716a5f82241f4bf196928b52222c49a82c9a23798e1a249ca71aaa3827d471ec434474bd24a2c412e9f9393142f49b93e21c4946f16a17a4d49c84799219213a628515252f4494b51354dc9f0c907d18a27c0fa439423454714f062a9eaea6e8e8348428fa3445aa1a11e13e5f96714753c588d108f2d46f31c0f234eab8ae0fcc789d0de26c26c5e90e2d4ed0c916a304244ed29d3b)))
(br 147
(br 136
(k 8 19 0x51cb68ca0caa287d0bf24a11a6398a2c43043e86094e314c906398a688a485f8c712245d471125c45daba25631cb786392b1453248f0c745c4acbf18a54431d392f409717e4e5173146495d59450417e95a4a2ec9c9311120ca648a10c91422dcc70c5345350a70a7216ab8324a727213c870f62aebf89198e2461524ccc723c45c135304bb98f4cc8b8a74ac4cd391622ec688a12dc584af92310b5cc4e5310b7494ad85bab22be9a85d85da2ea4864885a7263a5e1824ac8b88b98a5fa1a25e51c0f65db3656c28a3a89121c55d2b1452aca5848a46768ae821cbb514d5)
(br 106
(k 4 8 0x30429c4787d214b195d13d284304c9)
(br 94
(k 7 14 0x49416c4e46342c42d2b2fc4584bd4726c28cc10ae2ec558264b9a72272928c145c22c46425eb9ab64389785752f2aead90d48c48d8b06090ea5837a2e11e1654c4a0a4a24a4f49904390d1422448f3050b31c4fc262859224e44fd5b14b2725585589f82fd1742d3913920c1ed5b2969e89f8a112a59c45c892ec28e11e358a0af2ba8a134a6349895113d4e52b0524ad98b4e431d0b176b982ac85ae6a285da4657c57d2b434b7)
(k 8 21 0x13d21a53ca29611da0638b74f48b92f07d1190831f46d11abc84793a3b4b392930498857c8594f1452be978b891e48c949828688918b08b05f42c57ca59454ad0d1da68aae14f45cc90b54d431c117434c111e538d110d31423445d0d13a24a5a97e1824bced0479824d45f96e025e9c8afae258d173044bd6f14623caca1a4d49882e286838a5e4d4a395911e11e8c9824c525112117262929a20b531cc9215490128c74e45b84b88b8a74341734f45248598a17eab87d4e4514c931c31d3508f4cc4fc478bf18e314b98b71b4c10a297e48829cc1132182638bf2d44a458d2f2324c44c8b53b4a112f0c916a928bf0c72842844948529c5b))))
(br 156
(br 139
(k 8 17 0xc90c925c558c70c72fa1e4c5434574222c685543451982276162868851822f85ccc51bc1fcb7062947514b08d121a1acb997a16e5a89e96127612eb99514745cc509371452aa5ccd998a29c5a85e973474524bb93b2ae5550d11123a29c5cd0d65d6f09e95209d3150d1490a91732c50d31c314d117f304344b71a50c517c55caaa1a504a297a1412ba5250d65c3045a55d2aa5384f8b714e5a8b9a3a27aa8a5e17a59458c34aabad65b93b13e6e8d5)
(k 8 19 0x2f42f49f1562d4474b994b28e0b5ae63752f196344a393e14b18c6596b4dc1ecb5af6048a1a3045e9492aa58d2f59c9596e0ad97a18d2f2564380fa6e96e2a4a39491964ec9706291e18a4745fd252224f89d818c8b2f4658164c114915932cc51922765e90e54421a43a6a2d46751d4bc1aca387f2ce53cb714f07d11111632cc507d214488b71622d423cc94bc6f05ac65a1a1ac31a5e29e9d8b72feab853c5b93d5fd3731c1354bcad92527a2b632c17a9789d4eccb97b5cc6bcbf89f2c2a584bd3521ab385a50d55c5ac65aaa4dc4ed4f31c3d8ab5bc1a22d52f26e538d5))
(br 162
(br 84
(k 7 17 0xa311e04b22e5e98e4dc6a86919622e07b45ccb1da1960a351d252f49f027cc528e6592525c1512629e929112464bd28e17a929371624d46e8d52dc17a97886a2e2c49b827d1726e648d509f3151114722e444ba92911158565)
(k 8 19 0x24a5e89916e2c4508489960a1244d50d50892f5110cb1424447905b88f2f46a8790bd15629d3b19617a31c5588f14e2dc6aa22196354a10c73244f0b7a22354658278cb1113149f1622d45582b1472be5ba9616e6089a9250c504c9a23051744432445cc132c31c768dd18a2c4478b70c1444a125c12e6089924a29c4f86096e16e21c4f4bd13213d2dccb4bc25e5b9312de57c1324e98a22e53947444234888489966a9760c110d2f46492926a18e8e8bb2de9789711125ea389794e0fe21a9795f2524444445550d2f44749fa320b7434d110d2c44c45851d324182b09312d51707d09f1474fc51c6f1894bc52cb729e63a4a22223a65a6e17625c10e5ea4a7684bcb73740c65b8d2a2e32c4c8870438b25d8b59172ac4a4b535485))
(br 174
(k 8 23 0x548978639120831225b9412224c422423cc727ca926e13e2dcdd04dafe16eaa8911ba22463a2e1368e97a1112ecd502dc9f18e9e8d50b723c4b93521a6582225e8a718e32c2224f8fa27e989374f45551d26a435511422c42c4428bd14e2b25b9a21467689294101a92f27ccb13a16c6a8a13141a24349a949176374b711d45c9b8509aa4ec25e6895726a434244d532c1426a99529c2f42fe5e931494c72d41429784889f9aa4dcb723a12e29d4708e96e268508b627a1769297a0b74bd1112f16e638979960a319623cc713615c4b8831764fc538868f69d8083176475b34bcaf8a143417d1108509b2ec8e85b11d2d4245111fc8c88e8b72f431cc50970fe768d545cc1)
(k 8 23 0x27e53c53c9795f0a14656f08529e2f4a914717a0a14746a8bd45c3d8b717423a8b8c75ec17463a9622e6585b8bf8a916e928469aa24a11cdd16513b2cab794945c474ed2d425e5485a9471113146898e4dc4b8a70548d14bd1713d18e658428929a25244e9112dc09790a25d6f15253cc726e29c27e18e54949434b78b502f9968ea2e0889496dd0d16a2149796f2ac57c9f8889525b855c97a1a17c628ed24a5d851cc752cc15a4474768648a94f4a48bb26a0c918a549964dc5386751d18a4d447454996638628c925c10632c95a7a4a44896512b4345a8b10d24d48e84a9a252409e9525e8b545c9b9471ba4749a85ea5e428868dd0bd2d49a8b12ecb710d03f93f152868c514e10d1fcbb1293b45851d25e8b93511d31cc113752c02f8c931427c6f4f4c29751820bb3147f0c531d1709f4bc478a716e13e23c9794b2f4b294712f4749a8dd44551)))))))))
(br 62
(br 114
(k 1 0 0x0)
(br 108
(k 7 20 0x57ca096e9f94f28e24a2fc2dcbd4bc12b264b749c1625ea2e25405ba4eafa4a2f44593728e4ec8b96a24a6589b12e23a06496a2c52545c2b88110e2349e89929c05b93223d3f2fc4385ba6e304658a108e96e5a93b13625c53a2a0a927a2848722a2dcc70bd31411d32cb112f2f4889ba13a26cd5)
(br 138
(br 94
(br 79
(k 8 22 0x508e20712644284e44b6dcb7ad612a2858f0a10e53715d096b3851ab207f4bced0de48c46c4797e2c24bc869964942724283452f16126e8595f05aa5e48caa95b24a4749995f0891ec855743445ed5d5dc4bcad90b53c4bc56c850961634645092124a8583f67c25e688aa1a2378534534d14dcaa9411428d89f9210de196bb97e21606444f48cae22596163ca886317ea68b599642c9c89e9792725848ca7e9b84aabe48d4b2dc5748d93701532c468289324840b5185592464dca9055152464468054a95c47113f25e4e449497a3625e91a9e12f13d33e9185d32c2651b2844dc2e9230658823187303f9194dc4b0299424bcc192313c17c284730964e50b1465b8508508b58964c83933cc7)
(br 65
(k 8 21 0x284cf058d271da679462769291b031ca333d6b0ed0ae5ac9b91b57c5f82e82a4519da15928c5498e2fc871591da2b8b5a6e49d2f0991bc146494b58991750b051a5e10a9b88f0468fe1bc9509925ec389b83444ca5656c4bd0b0c11ed8f0cf07e37a7e02d0ae9f95228414d23a4958f4fc8d95f2f671cd594f3365ad4b0c7a164e4236146c788d11e264d5a5e12f0b50b00b33c344a7a7e2a450a5609826e4bc8d8fe28d2b0ec0a14ac46d2f30ec783727eb389f89599e46c479ab15257c978c62560c666caf98353433d2519b46c3d94114d42c97a4e08d94623d5511d2649c83586d0fe4e4a131cb7)
(k 8 23 0x3448e94119523aa596e1ec5450b0858fe4fd390de0af85f564b703789eabe1ccb729ea6a4e4ec9185912c4589b0534b714d4dc9190b2769593921c26432ca90f622c07f2dd2b28c2dd1d0b7284bf25e23c28c14f10e608711422fc9d8962341bc1429396e21c9c92f2d64ec1649da6e51a5623c4d82dd3f18a21c9b88f1362c25086f25e8e99e146043a6e508cf03689e99e4fca12dc978c5474c708599633c9386f0f62d410e6597e0cf46c9b11e25412c3b4870f606798eaca7642c379462ac75)))
(br 118
(k 4 12 0x8746ca688625e4daaa344b29424744f925)
(br 178
(k 5 11 0xcb1330854acaf8c489732c950cb4742d56b1854e44e48e98e5b89d)
(k 8 24 0xbf5cc2fc4281ec23628cbf2d69b93218e979829d92701ec3f89620c9d14606714e49ca310621c19cbf13325c19c438a712b23a9a88313525d4505d14e9d8438fe52c95012f29c519829a8609021bc5593a2565486091a2d89f82ac813044a8a70de3485153f2663b82d6419591020ea18a9d8814e44ed1d304c70508538a1156259824299e132102504a917e4f807f20c4dd395844dd1d1615b41fd5503d2349509aa565550d08d31cb705f8a130419c9f92f0f64ac3a88d2a4558b732c0630a231c5388f17e1ed812e61d44088d30420414e28c75092a724ac2052f26e31c8ea766089a8512dc2dc8533c33c9f1965a89780aa4f83ba360fe3191d0f61ac3392a25c1424bc6710614d4e4b515f4744dc46c26e3f99613523a5049c9421f87b2549f05aa6a0fc4dca09969f89c8bc9962d47760427c51a1a13e6396e16a55827a4e314d1))))
(br 144
(br 110
(k 1 0 0x0)
(br 118
(k 6 20 0x5e525052d4727653c3da4a22eab93515648cc11124644a93108f05591a27c588a9444c51250c11dcc904c8c9494988d218a8d8a1)
(br 106
(k 7 14 0x1a4ab13a2dc3f96309532c244a10c6a9e5c4604c929c29d471470e619220c42d4b0a11063096e49c1cd5717a23d3f05eaba2dc6494b0ce2ac2f86f0fe49c87052c7f10632ca113a26451c9b1560ab5745f0cb17a378a5a7e49d7f)
(br 98
(k 8 19 0x9f89188da6e5e80b427cb110e1bc4091d11a3045a99628e2fc25c9f0cb48c32c9fa164c84c84dca913d51c9293e47428c792f4c71232821524ca222ac07e4f84d054a224c84698e27217e14528c8c93e28a4c95226244492895184bd05f9110fe9d9822fe2fc97031a9f8be4b89513222c4d8bd1622d45183f0de1251844b8c709713317c2aa638c955c88853c32a7aa682fa4a26c325972a45cd1d27c03d12a4f8c228c378791822ac2ac9721ccb45c2160a32f54722e5f8c915631d27)
(br 154
(k 4 7 0x6384e84f4a12dcc11192fc92927)
(br 158
(k 8 18 0xc922e23c4f93b18e2fc4dc12c4fc9f32c3797713728c32d5729a2828884ec990de0a3a22a28f613928c4447b12a2724c93e0770de0ca2f89513f5f49f10e2728e8c932d1718205493e4e4a3a2e52d25137073152a289c9572225dc9fa9622e379252dc1254fca786f2dc2dc8749c17749c279572aa132a387f2dc4d8a30ea27ca791e19604b26491812225a8a6594d11409435054a8ab28489395541461526588f27c8e8c9062534248ca0a3494495451d44946108f08f21c919820ba48c6585494727c5509f0cb1fc858610cb494234508d623cb731cbd)
(k 8 23 0x15705f88c8912b263abaa388c94124e8b88ba9e09f1628b88f17f1272fc912e217e958da22e22e5f89d8e627651da54fd250aa089147232ae84449f1b44c4b70dea3250464891595250b2a2ecaa9a11b2228e93929e59cab90b0b75344941250de5ad5d29a9993f2164c49198d31c4741c9512dc28537222a3827c3995d1063252531a1d48893914d1551755417927c2a53f05549f17e589392fa324a0a2e16253d2706518e13e5b8bf1324484192711e146638ea92846c5b9112725e4bf18e50a8a5e8244bf0c221c16e5556147428d2712e29c5492a0872162dcbd17e464c107b09f9969289f13b23c9384191d21606f2dc20c8e9468b8584b74dc28c5594f49c1125b98e16e2ac9f91e16e04691e928a12326382c4a307e1749187b2828b89ca6e4f97a13b2162ad2524e23c3f89197e2dc5e8a1304b5)))))))
(br 141
(br 103
(br 106
(k 2 2 0x49491)
(br 118
(k 5 9 0x10d24a44416d2452730e5e89d2d210d2842f5250a9314c1060992444a7)
(br 94
(k 8 21 0x27c5b86289c9624c48890a0b14954d0b118a368588a095f1624e46acc51ab4ac5084d992234494518ea256b2a8a54898b1a27255415527c48952a393124e23218a4dc9f1421252a48c8eaa285957432479058a8a65c639990b1262ae96a0c216a92945142085515551393151d0c50c52625ad4516a5048c8915440e2a298d2ba544b09411554e48883a942464c10b996e27227c6491d31c25e9caee29ea096f03996e3049ca7e29e5142b93f57c29a5b85913e3b84ad5f49d0d)
(k 8 21 0x28e92821418e539471022249b8b627c9891912528c5f84d4c12a49d05499246815229cc917e2d87f0f628c9b83b13e18e4296a9d825e86886abe9a96526e51d110639392c45454509e27429a989392a460831d3b1362fc0b251a3a18e26e53c3d8bf4ec4d9622d898851d1d4ec6916b0c10a2ada54a822d6505551454cc4e4a3a9a2f28e8a0a4e888c0831d4710e0ecc78c913e9d86926225c4ad27494c508e812ca72d53b26e3b813a1ed1d2dc488434585352da26a10e868971366493a16e5a831cb51d4bc9192aa244c111a053b2e13a9789b18e6499d2da574a90852c4a1))))
(br 91
(k 8 19 0x24a2ca495390aea8e57ca913960418b2444c9124dc979315142d4b0b1a544bd063a4a58832d4d1372f4d10509a224a5e9510b54bc8c8a925417aaa857d5717e929510bd3448c9113043249f83ba4a4e88c84c51d28465826e3f99627cd112749535095a7e18315555cc12221124685499629a5a82154d3442d48e9331462145497a97860d2f2fc2d4514979272f429c5a94124ab495d09d2ae49c4d51117a6085096553c4bc474b53455f0a78a696a508770a14fc49cbd2ca32c29e5096517a39629ac186489c96a31a7ebb98e8688c8af94f1225955513a324d5)
(br 151
(k 7 17 0x27662888aae2d46590d27c264c102665ea8a8685e952274192869450ea608d11310b12762751d2ae0ba4c4bd1026284e84f8319522fc3a8c132d3509d9191422f48521a4d4b531c162688998b52f4439470c71a28e8de21a4d42d4c51ec31c9a863a1a9385f89929c142214399821464aca908e1fc378438ab9524f828ca919c5385e95749ced)
(k 8 23 0xb12fc3796714625c2f41410e228a5f95519218e9c97aa395f4944a89ca6e4d44ec28a5884655524a548409411450bd2a4b151c4e98e17aaf98a0c72725e87743455c4e9a20a625c5183717a274b38518ee7683b86709f9a208520cc916909b4ec509a7306a387510d147494bd31cb514e4f80bfa8e4e4bd4949a8a3a3a2743393712a43404b1045a4549392c4c713a628174c5282434348bd2d43b93e13eaf8a718c5142aa0b12f49c8850bd30464ccb4949a98e04298e548c12ae444c514e355471391824344eaee18e0ed2a45899210d5549291d3044646289d51c554a710d05b314bf0c54e53b21c28c18e548a331527))))
(br 147
(br 106
(k 4 7 0x12ca7a8a5a45a8c91112324d4c1)
(br 118
(k 6 13 0x2fc6289d0bd0c5a8e888c51064ad450bd2b697855d253245148689790d5cc628a68a3a825142963388312e2acc5051a96614689574ac86a221714349794224a9e8345814d4c1)
(br 94
(k 8 18 0x1471652469e831d731a205ba5e2ac858c290b2ca62d4708509916e4aa2e22e0f26398ab9a7a0c11a29e8489329185492b156a086253d5353915d1822b69796146445c5fa222d42d45b98f1160ae96a5b92221c2ba5ba2e1363a851c488752a4c70a796e958c906315b2dc55847a1628e45ccf4e45748594b15d2442dcb511908f2d49cb024acbf05592b24452cad89b33c8b8c705fb7a17ea785b9121625a89b0a91461125b98e16e28c4ac4b0c64bc56c7b33d470478c52a45b84495613663992216216a098316e33c5592b22e9ca8a928444b9aa22b216eaf97f15f5c54510b4e416aa894519e2b29ca2e25e4445b97e0c91825b8b5165544bba9615b4bc8b82b98b42cc717148d0d)
(k 8 23 0x962ae648c719e9295d2623443040b29c85485e4928896052b2ce5449c917444978549391822c423d6527e4ad4533c0f6519451165f84acbf55c19e4198e62813a5b9825089295708f22e464918ab304688ee07124a678c14f417e28a8b9233043a8ca85c4ad9612fe13a44a8a634a58534a2a4ab499205e4c0abe998bf534ac98d4ac9c8478ea615111510ab0a28c1274b725e9982d24e963535250c128a5449c9522fc4ccb14d448c45cc925433c4ac9d05ba9e1826391704cc953043052f604ab897a22648910a29825748d0b72c4a104b94268857cc91420b7284408c92466096a1821220b12d4c113a5b84e90e444558cf2141452dd1124a2fc5886792a544518855950d))))
(br 156
(br 106
(k 1 0 0x0)
(br 110
(k 6 12 0x1312d4888d10b62ae348494ad95533a5b8ab21425ca119e1462c41ecad97b0d62acb70a122255517594296988388ab1169b9470ab45c4945b8ae444bd0b5262554cb98709945c15caa97a25d3b)
(br 139
(k 8 16 0xc71551115cd7f27c1e4638a90fe3048702449b10a1ec7105315ccf1732dc2e65bd5928a978609110cb0cf2aaa29650712b251c888c92c425cc121431c4587919e504bd064aaa13667844467a7a4c5372825485553d06493e25e548c71821fc8b282a698a10a18e33cb797a1962f5731733043057d2d28e85089e8d129a2845888e9821e8b71921462a4638a71623045ba8a5a43048b2824e89886285b9a232d1d0b72f4b49412aa5a84bcab0ab16e2d4609921824ec5a99e16a5885bc5bae62ce5cc8893e222978285730c43f97d0b71ac5cd412625e82ae60ad24ecb991113e2c49d04ea8a14d2dcb53450d)
(k 8 18 0x2444383f0ae3243197a2761921929e97a2049f0b1274305350c5474324b54bc0ab17ab3a5e26a15d4bcbd27c2fe4fa3a53cd384fb3625e638c285e8954bcb2897a3a25e2f4b55dc9296e1422f45accb27653d6f0bd24a52c0a597a4f94f4946081e8a90d21bc608bd3145a8b70a298a4752f31d4713729c2c2e099133a5549884c81ed6b44417a5041ead6554a3314d383151d2ba2854726a17a3252514718a5a8c293533a5dcc88a12c2555670bb97a5554f05aa6a1922d5251252f631c98a3a504aaa762d227660a1a18a2f40f627863a762ac2ac634348e85ea7a042a22629611114f44a89d16a4349f4bccf))))
(br 162
(br 66
(br 174
(k 7 17 0x28e5ea4a4d420cdd13a16e8689298a2626a86a8891552a4268b11820d46885ea7a05eb029296a4344c4dd24404197a32c5ba8e9292f26e45c8c8a68cb4d44ec9d1ba16a8691127c4bc19e628c12c26393714e0e28b8b71254648889d1424351d)
(k 8 19 0xcf0bd2dc4d48c86ea62129110c519c5c53f0b09314dc4c4b0a8e59ca795f27617a2a45a8ab16e3049894f494b289a9aa2762dccb0a393533cafa22a5825eaaa3a14b2aa5ea1a088a2e32c5919e628ed0488b244467a4a1226a86494216a314768bd0bd4949b867a2210d4bc88a2e3543f08ba3a1422550d08f2d4658bd10d3b4c160402c97a4fa2e25c6e8d50d112e628a109f2d45888b94725e638cf09702c264628ab17a0bd45c638b51564f92b0fc13a3b43d9422f45a8b115632cc15bc6046590d16216e354b526227ae48971525385e86e96e1ba32c47537276d585350d13b1a232c250b54d450a5e05e93d5ac9db5616e6eac227632d25016e8697a97851c914949889d071314768d11642ac489aa25e2c49d8648dd2842f458a4a5949b80e4833543f09129da5))
(k 8 20 0x2ac2dc7711e31c344354a10cb0cb52ca88491aa5a86a93a1961226a8c559431c3152f24a9d84354b1aa8887a0a316231c9d8cb0f4538bd5bc354888358cb13e4ec33d6f089574928659aa544b513c608538628c9274638a324a22e6584449d2dc274d10d1244768dd25c0504c94ecb989d98e58c959822d45ba1a5941928b9960cf434a394f49430511051c9b494b3892a5e2328b865a6e24a9881964f8cf494a594f22e4dca08518b7464c708894145c194c714b2dc9f94f434bd063a4a3042ba6399613e8898a24a2f452cb73742e25a5253b4a9))
(br 168
(k 7 18 0x25e0c519218a639474746e8ed21a21a9a8609355343b5574ec45c6e96e0c155c5551d26a374768ee0914bc10a979316144a8a68dd26252ca39372aa464a085351d4bcb50aa8c22142dca5a1a3b49e95d10d2a4c118a5e8274374a916aa69412324d565021491182344648b3a628b94f28e1949783442dc6387f11e58d0d5346496a18e9a8474c716a6293732c09f11725cc52969e8a72ba2dcb2851cc54d44d4dd16543511)
(br 174
(k 8 22 0x8894b2dc588c714204f96e32cbd2825348882dc9f12f31c679554949a84bc9f0c732cc50978833145b88d19c2f433d251d40cf604bd196534509112824d462a8e0853149d2a427d0d0214c50429625e9314942f5191025044ed350b7434508cb2d42ca5e95529a0ae33c6e8cb18e25c53a4a1bb0892dc478a74946589d0bd684509312825a90d24414d2dcb526e2f46286598e6886586596e3142d85097a16a4293d2226a84789b1564dc989170f628c4c4c516e16e508cb06589f1564ecb511a2f44b8c5132689114744444fd251624d48689d12e08696a8b94e23a9b8588bd06b2dcc70b131414616a4e88d2845e8638bd4942153d13b23a86831d253144951133c49450511354c1)
(br 180
(k 8 17 0x11d28c3741acaba4a162b08d121a428ab9251dc16a6e8ed1351953029298a1ba5b95223218e9283890a1922148c93d26a474b72741a25a8654c93022d50d23a3b44c9422326a8588b512521a4f46896e354cb0a391713b1dc638ed13b156a58c22dc24a678d513f4d45b8ed21a4286290d25c3b420c76a76548b087533a5e48c89e84bc8e99e4ea6a2e6aa93b13d2341ec5b96a156ab89a9aa26a7694221a31ccb30412b304a092f13e628d52ca534b0897a4a3445b90d22e37511)
(k 7 17 0x5845885ba4a03a4282dd2514d284bd18d5c433c31c9796ebc89d850a3a4e8d109daaa16e92a3229a2151128232a57c2dc534cf55488897aae52c19e9785a98ea085b9114942dc5345099ea782f4328951844e8aa90a2d42751d45d0d09711e494464c73144ec868bd142504429da0855f43a925354276438b58bb94f28e28ea696b4eca092b0a152ccf14d2c23d8324cf256474ab08e9562f2b58754bc35497a2232d35))))))))))))
(br 72
(br 114
(k 1 0 0x0)
(br 108
(k 6 20 0x14523a3541942246589b3543a93b1561aa4c51704488f089164358831bc0963788f2ac2dc990bf2a4a58b113622e6397a0892dc854941966a94227a68821cd525432c988bf2222f42f4588954bcdd)
(br 144
(br 110
(k 1 0 0x0)
(br 118
(k 5 9 0x55c55cc113b2622762d51913e8d82c52530a1d45d9752ca2a511)
(k 8 22 0xca254bc8b111706391e1653b1964745096a06b16e4e42fc8f4f48d8aa8aa9790d41d4c127244407508a5187710e8b8cb12a22e4f81fd172dc12a5b8c223c4580fe6588f1543a9451412ba55c15d17444bf4f42742521d467a9aaa9371825a9420a122223c45c5091909c97e27e5499630445d110eaa28184bf14745c3592a9e8e222433c2fc638cf0cf1154729e11e9f8a922e19e2e68b8d60bf23c7504793f14b574cf2ae06a2fc5a8b10f62dc4d816ca90de2d43098b0b11eccf0cf4c54713117e11e548c708f26c588ab49c222a384f8b996e9887145c31c858ab11145c6b2241ac478478bf49c23d5727e0d68b92a9297a0b707714b0f40e4792c60372dc5588b0ac4d83b9525e93f0888fe469421b455448ca782a93f1fcb188b99e508509969e84794f27e5543b8888b227e328cb494594284aa97a16e2c9730ca55c659254c4d5)))
(br 141
(br 118
(k 6 12 0x4bc25eab9272f4514c901622b8f625c539769d88689da5e284b505ea5e4ec8715712e28c9389d8a121cc109714e57c264b5192b5828427c3ba8a5e84796a14253888925304cf)
(br 106
(k 5 10 0x538b71362f5250bda52aa827e36aaa2f44e92a59c33ca1057ca59670deb896e4fd31)
(k 8 20 0x27611e5554d09d24e6485d13e2344fc4a8aa8b70870d629a5b9122aa2c99e18e93871018c3d8af87b56d272dc4f8a307b18e5f842b065ac10e63a7608a13a4e52b14608a6389b06f1dc4f85b8c72642ea4a8c89125a85742cb6228e5494d0ea594aa8ce97e9f99e478af864a7e31c9da625e892823d49075284589af2740cf16e608c909bb8254495524b507124abc82285f8c12d43052518e0bd304a15540b733cb525e4443789919249458a628e814d0c65b8bd2d42be5aaea614928751292549d89d474939a205a92b57c9283785e95f2d4ae93315229c588144bf3053f127344a796e5ac0a4982224b510e0509822888d2b20e66586729c275111522142745a97a222304b12dc6882d4a09332f4538a90cb2c42dcd10a297ab685b9826381bcbd1625fa5e18e0a897a52c8895531c1bcc927c608ab8f60c72f4874ed0d)))
(br 147
(br 118
(k 6 12 0xa15d49890a25419e88a8a047a325e90d2d429e608ac94b515252ca11945c5383d9164aca5aae142444ab098a2259523)
(br 106
(k 6 11 0x9d15d0de262a28cf2249e89b0ae8894c42be5d888b1a3252523c2929292a17151428a44a62b385153116a444a1)
(br 134
(k 8 19 0x2f85384bc9f95f0a71a4b717c48c1dcb72fc2744bca29622151110b2841445a91e10214e4795660853814e4e44a846a8a5ba92077524c117c194224534772725b8670ab1c43d8de0ee2748f1575942d809b112a287b27454a621d42dc5512e23d11075266509921770c11750b555d2b0a1444a793f24a5cc5cd7157cb70b742c2ac05f1ec3795b1765bae6978518af8548aa2f96f11718e978a121c57c57c5aa620f6564564ab2de2a57311616e8591e095a62af90b2fa5cc9c92f2225f855d311314bd2310b1acbd)
(k 8 22 0xb223c4e427e16e958bb1462c8af8ee11d790830d66386793616e04aa8a264a596e1591644289b304baa8e16a3583b8d8a7e22d5d0891455045a95204526c8598e47851460af22c4518c70cf26d1712b1161ecbf2f40c151c4497a644a689714e6481dc9d055afa27423c23cc70de12c0b25a9450b55745596e4485a8a296e112639925e88d0ca988979450574a7ae2595252ae53423cc11c4a882dc8ca8a9889882a48f3253911924a29e4948ba72304954f4232514590c717e2f22c82ec4daba60c4586f23c35912282d3a2217e45c679420a12ce10a4953112a5b89708529cd1))))
(br 110
(k 6 15 0x4946792f2ae2846a96a24a558a32220bea72bb85bd2523a4440dd3927ea38a3b0e13627c3fa6e15513228ca5a722d55713114216c4187f0d655c45a2e2acbd05e90a68897)
(br 118
(k 5 13 0x4f48688b8871622ed3b28e55d2f15728c988a3969098a8e5e957494b28518a29822d4a1)
(br 106
(k 6 12 0x25211a2749e853c2f4cf2f6aa94d13a4f55d2842d6b79470bd0b72a4cf05599e4fc4696a9885d92a08f0a2a2265d730d69789fa8e33d25)
(br 134
(k 8 22 0x49418eda85b99711e28a16ece94f2f45155f5cc2dc5d9821964085594e0bd5ac6b0b49556ccb78671162acafaba11a1965b8a117a16e3396f2be274d14bc0fe5b85ba8a09f15f16e4453118e428792825542a82a95f5141c46b2f45149d11105e8fe44442a8a574a10afa8a214a909f25409f255750b492e4bc9c81292aa2828d4527451427c53a5e549920951bcb108507f18e1bc4f92f2f434465a7206f2dc9c9925a85a8a70b70a74bd390b731c2d42acb718eae82347f2ec1622ac5f1924fc9730517)
(k 8 18 0x5d91e14212a8c864a4a6086b2f22c498833d6918208f494564b71822aa5089b9968e827260a4a4e88c8655744696a0c1142aa991272614bc93d2628b81375e4508c913927cb512e16e63863a768e93d34453c11e4384796e0b2aa85185a9391649513926d4704f94911e2f232d3f0a9554b711621d2f04d8bcaba19626d472722c84d8711961362c91e6381c41c4cf51c68a6214f2d6a38d602c84d98e928951a20ea50a5e0b7575370a103f9425555d45c26e0a9284755744c9250b22144a99e1a208ba8a4f8cf284551191ac55c514688a132c679111554e447a629e89782a8a68c1554679421422089c9731c45559115519e31c8f155614358ae82d5554bd791510cf2d53112f0aaa5e2155d2de18e88888a962ec67a3215d0e29787706b32c4d88c8c116a5149899e4e4a78304a293933c954944c44e4a58508b222e9896e1acd1474bd))))))))))
(br 57
(br 152
(br 114
(k 1 0 0x0)
(br 108
(k 5 12 0x16a23a32cb71365552f12e4dc26cc711d282554a593b0b52c44ad2726e5f84191d37431cc5)
(k 8 24 0x9d27c5aabe4fc9c87b0c528a16e5aa5e13e2ae3069f8872f45397e08e97a5bad627214e97a7617a2a25ba6e17a27e14e5a89ca5e4dcc90c919c1325a85aa728e89b8a727c2fc8e8fe678125192af92f2dc458a911a26c29c8f0f65a8bf08d33c4c89282be5b94e45ca58b51a258c175391062ec5f8b1434388851324e817e4fd250de2846889593f16a4c96e17e8b8418549926389b0478872a25045a9922fc42c8333c1712a5251764e54d0648bf2c6214b512f4e44388b09f992929170b9a7e5d85b08b94220cc713616a45ccf0959392465a8d15450d2f433c6495725631cc508f11151448c9d0cf46c929da1925c4d549c4fc4685e89f45c53823cbd0bd10b45d3f26e4d417a9fa3a5b89298a08ba4a314a290b2f52706285ad4b4948e97a23a3151b33c04793e5ea4a16e8b8cf2361965897e19616e2d4a111e6a85a9da37521)))
(br 142
(k 8 24 0x9d12a0714945a8e505e92a31cc11b247819e9088519629c40829cb524260917254768d9554192768bd1ca06b4bcad93b11e554d95e445c639a211706e5948a86112f1594546c8bf2d4274652dc5887511b27c22e5b992053d6145c4796e24245c4f890a7222a9f98e4442dd2f05a96e4548897e3362fc478871328d97a13733a194b51762c4648c721416b11727e908aa2fc4e8650c722c3a97a17e588c92363446c91a17e4544f92a236768e52848c85a8e537428425e438574909392649f31c4446097e494688ed19213267829e6389f48446c5e99e4bc3c8bf10a394b108da6e33c4ec908cf31c31c4704bd152364ec9f0f61bca39365a80cf21c9f1251165f89b2f45a8c12740b51da5fa8e5d98a05aa7e6786088729c4fc4389f53c5b89f8b72fc6dc56d7706094e678ed4bd0d)
(br 114
(k 1 0 0x0)
(br 162
(br 108
(k 5 18 0x2dd2f2ce53c8a93711626c4b8a718e17a4393b28e17a8b8d507b3144e4dd)
(br 138
(k 8 21 0x2720ee5a8850264a9314314a131c539271762fc688174a688d2d42d49d2dc2dd6509932c2841a41bc5aa762762d99e2362dcc489729a3145a85ba4a33d270d12142345088531c4bccb3244bc689da19b15f5849290b06f12c24a5da5e2c64195512f4acb72721529b89511625e4f49288727c6589b0b70b74dc9397e0aeaaa978aaade59c4bc9299253c16e4fa6e1922587706b4e49398e12f24a3b49b93e16a648254c90e28d8419821065b87533cbd)
(br 144
(k 7 20 0x2680ea47af218e3587114b2460c90ea5089b45c45d3715746422e2a49f13632c9286491e6382849f2fd3d032827c6529e1d48f494cf2f416e2a817a6791e2fc8b8c94941dc592740b719e4c88b93a106548bf3165e91224a182679172543253513f0bf09c9326397a13e2fd1b18219e18e4ca221321325ea6e2222fc63a4e19e5a819cc12846598a0c129c5b88f13f2ec2ec7722233cd5065192314304a127a768dd)
(k 8 27 0x1472f40852dc17ec196a2f42986f4344ca5e09f2d4c509ca9e0a709664a7e27c18a10e3a97a27e29c3b8b113e9d862a6a4454733c1765b9aa0a496e4ac4ca6a16a679552724445ea6e17661c60c3daae4aced03586091e928a103d809906cb71764bc3da8e57c4ad0b0ea478a7854a7e31c589069285b94211221c5da2e2544d8929112fc13a2a49e8831324e48f33cbd0cf59c45c494bd34429c8b860863936284284950c11b42365648b923274a70b714e2545e8f23364445e952648324c119c2ec750678a715f45c27453ae26490602a93a254c96344281823b8bd3244296a1926885d8a71175bc60d4f2b655c53cab8bd42c68a7221695a1a15219e2f48f17e0a131c649161924d820cc725c5d92b3142fc26ca591b33c55ca39694bc9591711148ced07b35527))))
(br 52
(br 182
(k 7 18 0xcf13f19e8693526e10d0e25b87510e3149b8bd19e608d10c516a19e609da16e21a68833c5b8d14343a982314314990468c1444b2a4a2ae1392dc33cc1434629512f42845a9573b52707698209fa2e09f2f45fa9eaa86791e11e938549da92a423742a4d50a9067a76608b70c50c92dc29c4d9821ecb50b712f24e60825ca73249d8c708d314a10b71a2b282d4b732d150bd22e354d9)
(br 192
(k 8 22 0x18e14d274548d11425b8bf13e33c0f213223c8912a9084488e1642246109d19e2143c8951362a46b0cf304554d91a25e85f833cbf4945e98a06498e27c928468d12dcb502dd1911e4944f932344ac8c508f1960d60a2cf96e0fe8d9372841749b07933cbd12e16a4a85a85b9923149d0950a1274a74545a432521111192484495630ea4e89a89518a4657d050a42aa85d3540de12a5385ea4a6786796a05e9422d44ea2a29c5485a89f9825ba5e1825f8d10bf55c222678b496e16a0b5304a7222344c90c95c43454b0cf192102538bf58c3445a86f10e29c5ea5616e91a4e12e33c324b72568ba1a07f46c10e33d1b26a124c10c125e8a85085498a1a28a8da1422ec46ca90a924e6285097e1924ead21825a864a42768dd)
(br 172
(k 7 16 0x3445085911204699e45c9a9924a85f89299e628a69aa182284a48c512726a6a83f8a499e8a8d92741c413a9097b0bf2d42969095219e4d8d94942fc9508b16a508d1115314bd04f95213949c46ccf13e19e8a86598e5e8b48aba4e2d4658c732442d171273450d00f4c113a9098d09f3145e89089d5444851516a768dd)
(br 212
(k 8 19 0x6289281b442952769352722ec284bf0c12dd690c55d46889297a35449462892a9a3547689c8b712b2fd0d2d41a29286398a1a24e4bd0608bd4ac4fc5a93529213a6099216a2c25ea72868929aa06d304648b53b5270554c90b717e27cbd0a923c29c4f9da08f2f4888b52742dc59494509350a7a6a6a8dd4842842d52525e21613a11a5aa926086090a2a4304868b54ec29c9509f96e6885d9da16e16e68aca2721526798a24611a6ad2f24e18e24e3259f27227c8d827ca94dc4952f0511521c4c288f292434552dc132979395bc4bd3b1190833041bcc512a48449d2516e6797a18e324cb45424a5e8c51ba29cd9)
(k 8 21 0x1392f49785aad2678bf04f99e6293713717e9a8d50c11922d4ed0b70cf4945e8648524c92d42246d0ce20c3a8b191a254628d10a1222958959392f50d0c935432433c833b5270768cb16e9a89f9a2554b291917aa88304ed11108f06b33cbd2aa928a69aa9085e8a48c73242645385e96a1372f48905aa9a8c849cbd3444852513f434b702d49914e2a4b486d2dc4e8c72e64ec2dc9f4bc4bced09911a6285e8850a711e4e8ed16a102236648b53143251933d150d51552f4d9)))))
(br 42
(br 182
(k 7 14 0x444c51113b43b4bd1aa16e16e5088697a16e6585b8c64ec2f47b19e5a84e8cf0b715233d0d05b3b46a8bd0bd1aa9c823c20ca12dc2d86f0f633c16e868a11a2464bd2d5271390cb3145b8c10c54942dd2b19222eaa860a6a192768dd4843245b8cf1da8a82a44796e2f4639151ba354d9)
(br 192
(k 7 20 0x26468937284bd1b21944496e0d92dc4fa4a3142c413e324bd0612dd1516a63827227cc515d2c43ba4a2345e8b51152544485ea3217a6499e09d0b73644c94d192574b51a227c638cf4d43243791b0b7494458d116a152284648cf0c118e184459112f42f4d149d0d05b91104acb713633d0d0f65a885132938d945c23c284b71252ecd51270c91762f44f8da12e45c4faae2aea585da7e1522487f0d14543152116a768dd)
(k 8 17 0x9d99e51c4352f26e2baab8ae9da24a4344eced5a418217a5b8609425a85f8b61aa2d476ad293826a8d9492325a84d5655a44f4c11274e451d574fc20c6498e18e17a9785099218e4fcc10bd49c76a2a182196444a698a1929a8509aa0ee444ed1ba9085f8b70d52744d8c71ba6c8868d10831922ec354b708527c2dd2b5a418a768aaa1aae88694f17e21a979374e40bd4346a8ed13a16c3555d55c9582565ba1a21a248d51dab4821a4e8869425b89918a33c6a8ed2d42f460c8331d271550c70992dcbd13d27c19e2fd3d16e32d630ed4ac3b488a4a3249a8aa96a11e6a8dd48432c184a490d2ca32c549252dc314cf0bd3b44dcd10b724e6485e98e8a85e8c713549c8b8dd36595)))
(br 172
(br 32
(k 7 16 0xed10d1da355571356341da608cf5ec3b47f0a72143143fa7221a14e9794726e2ae7696a21a08f3545e8ed55c5448693931c2f48685396e4d46285e4bd30423ced2d5270c509f15209b1526792b0cf136939172f42ea4a0ea544508c530455c23c9f22e33ced0a091a494d54844bc324a10c946c19e5a9821825b8534b70cf4941ad2f0b70cf49d1b2f433ced0c932d150bd0bd2dc648d53644e4dd)
(br 12
(k 8 18 0x869252d4b285b90d1a25e91102f5252d42c4c527a3b5570c516a6383a82d56320d5d05f8cf16e9281dd253b43b4a112532c19e76a229089a93d1daa889390d17a4ec49ced2c211a659574fc18e5e85e96a17a16eaba1a18a8885ea429c84e8c135413a2f4b709c97a314cf12729c27c6789396a29c2f43f96e2be68a1a1966a84f9110bd33c9d9da8d89d8c710e49465867a1648c4f86785097a5b8324c71962f52f0c917a17a6785e98e24a90a4e25e76a2a16e45c5889522a24a5e8d118a6c8dd)
(k 8 17 0x1aa9c86a9523042f45b85898a3b46aaae17a1528698e29221a928a10bd4bca09191654d4628929823b4b50304cf16e9288b99628433d110cb16e33cd50c13b46ea4213e1212f46585b14e55c5f95551c34433cc50c532492a6a27217a5a8c90a129c57cd1434284a39aa2ae11e4f8cf276444ed46c276628429923b411e9784798e11eb085308f5ac3d83890a4e449d1b2f417a8d8ee1812925e96e1da17a92aca19265a2a22a3545e8c90d521c9d94722e374d9)))
(br 182
(br 22
(k 7 17 0x324b507530431cc50a13b4928d5023cb74946281fa1a0bf2d4cf05a992638ab9da5e8638628c9434494bd1aa3b511017e47a4a1964a96709296e3597a08f494c11275343253505b19e49c2fcbd09f2846598a182494ed1ba9085b8d10d12f427e5fa4a0a13149f0b529c19c6099e10e1ec2849f19e768aa9aa8d81369d96a2ec5f8ed13e2dc13e5b8bb17e2a4658ee8a86a9151ba3143548a8c5142648b10c92f4d9)
(k 8 19 0x1da1573b48c94924a32c5e96a3442dc2d4bf19e6089794754418a5f8cf4e44949785497a152324b70ed0c72f44949a96a24a55c2dcb51dcc110d14231455ced0b518a4945b5a42d551125142315390c524a24a5e9511da88a4e1da304ab91113b16a9286384f97e0b6678cb3142a433d272f5211ba0bf2542645b8ee0b71dc4c96a344284524c13b41324f8bb24e33c6498a17e65a2a1212d405d8d64ec5f89f12a90a4a5448697a21a9c8d10993b46ea2e0a949c659aa1522542dc539172d426cd518a374d9))
(k 8 23 0xc12845e4534bf3144851912a18a49c8d0c516e16c54826cc108f16e5a8c52f4315110a918a08f19e134a912e29c4a9120c226c4a86b1dc888cb0610ca17a62875265211a20cf2f4428d124e3051b0832566c93949425e29cb51270bd5bcc719e0c91449c8bb3144a86285b9424e48d8cb1822046c97e18a1a217462862a42a68ce8a85b8a913625c2844d8970ea648c512a17e3449f2362221529d99e14212e5b91145c1ac4a85a83598e2fd150c12a455d1b2f50d0629411424455d26a324485550a9134d50bb8a74545a4a911b4fc192b4a4e18223694aae13e2a52508a9194bc4c96a16a90890a22768dd)))))))))
(br 67
(br 152
(k 8 22 0xa90cf4e49786d2ae23c444bf18e628538bf19e2dc33caf917296314ac8a92a26493a17e22c57d4505f1572fd1714163451822e9296e978852de31617e4bc5915252c52c8331c24a9c92b0a9504cf2f4514ed15735416e5e8d1276057d631ec558bb1968b88696e18ea38a3a4aa2893849547514cf08b996275510bd3b433cd5033c62a8e8e89b8cb45caa813eb98b9aae2746894b5bc8ea7a0cf2f5250bea2e868d54e53308ea6e23a2ae62abe19e09997a2a4cf14e9b9575dc9d8ae8bb2822dc548ae962324538a0a1a9786492f26a29ca29da16e6aa3614727c8e91b02049d9374e49928e629350bd49428a5e8c509946c5385e955494cf1aa3b52108b9471394bc4951d1a25e897a6a6c82c4d913a28c5494b0589b225c428a919e28c628bf51caa8b713e6e8e5)
(br 142
(br 98
(k 8 18 0x9da6645c13345ca3a425dcaf93732c305250c70cf51c9b8ab17345c17a28e65a4227645c8527c9186793729e5fa720854946084dd474e432cafa2e13a45caaa42a28e5031d3953d1504c97e4ec6786786793a2c455a660bf4547911513b2c44ed511172769c90a2b62fc9593b156609491330e5a6663996978144c112f17aa38508b797a030982264bc9429999e04299e1329c8c10be6384294527cb10304b113aa3a4a2ec05098e494af93233c9d8f211e4e8639825f8ed46c0c2908e5828c3da8e1461ed8f0bd1623199e4ec3055f13b2b6978bb15699863a4a2f25f8ed1a239511)
(k 8 24 0x4b99e4a867867818ccf29c2fca49252e65b92a51c2ad170cf1b43a9822769080c6ac9250ee5b8a313e29c4b8512de2ac2662724a850a320a15254f12b4bc4c99e60808a96f304a733ca113e2fc458994dc12f4cd0d0ca4942dd1917e264c705095631c5d8bf0f6182484b71328b93a21a1392324349d09d1bc4f9690852553313354422e22e4aa1a60864a425884c863a4a2964e44e5372be1734e51713918e9784a89c98e308508a584f0a14e43093a6786d1452721563c83596242845c9514546551027aaa8638eaac9422144bd2504298e2dd1908f1c4272ac8bb2de4a9829980fe8b923296508c719e09553c45c9f2ba23c9e8cf55412a422de4bc18e9989796e48c9b8992851514f046c3d0458aa46c97a2a5089d12a4c83ca2e1b49297e5e8bc862d3913a5e8b99174341425ba2a6888d8bf3b423c3588b94231caa9b20b14e44f8a316e6e8e5))
(br 114
(k 1 0 0x0)
(br 162
(br 110
(k 2 2 0x4bcd9)
(br 118
(k 7 20 0x4346896112112730442a4a0a93149090d2c25245596f22e57c9d93d0b0a429288bac6555110478c1494534a396133c55492a762c28ba662aa344938aa92b16359d6129a27d1513b4bc3044340ce97967192aa9421c44485ea4a19e6292b12f27d1b)
(br 106
(k 6 13 0x14f23609e418142b79365e8cb18a2422a4671562dc4bc6cd3333607f4cc9492545c3d83f947484af8b715646cbb0ab25e59d27)
(br 98
(br 103
(k 7 18 0x3694644417a4d4c70bea5eb385ea4e0a218e25c9f0c119c27299acea38548bd4ac2f46f0639828893210a09658831d1b13a53493a660a3a362c44c94d24e99915284908435692429c8908ac9624ed2513929a4949d98212f28e999651252f44ca821396ac4f9192aa57c129474442fc518de29897831c4b46c51d390c144537)
(k 8 19 0xde4c8afa4a4842720f293851cbd2a46094902c982509325f8a307f0549325f95f12509745d2744410a5599609d22e4ca5e1291192824bcaf8b117688842a9a192658215371964bca39414e42746d065b1a2c52115919204a889528b93e24a142609274541069584fa6e17a93a362ae49c8f0a906f28c2fca100ca8e25e99893a2e1463788b2f419628cbd2164bd6306894626c4e91a05f906214bd14217e304b109c813a9ea3952106b19320c110a4c84bcb12842a49b11a05d2851504c982518ce12f4cc4bd0d17a15b51c8884188f2644d92309b45c859522225f8418bd1524e86d0a90992f51527cc7))
(br 108
(k 3 6 0x2aa9289ba2a29c8b8a1)
(br 104
(k 5 11 0x1ac9296f26e16e5084bc9596e2744f8c909f4e50d01fc938d64aa2a0c9274a7013a9396248c8aa1a2dcc7)
(br 94
(k 8 17 0x22e2725b829e55c5d8a927d1748445c12a97a7222267a662428c84e44e4b723ca789f08f33c49c23ccf25eb78938c15e428e60aaa19e90813a4496e31c18e2291e19e23847aaa548bc95506b31d1749414726491a720ea8889502a48f19ea3a4a25625650a4e2722c97e12733c31c18e6792723c2a4bf05bab22ca8e8d857d27296554919412ae1592dc32cc71414e45f837a36978919162be1924f835a822fc91a2e8685b84c82652b2dccf13948c6482dccf4cc459590de08b055264a10c7494a883f84c8c3a4a638cf50431c418b73052f0678de26442d2b49d15)
(k 8 17 0x18233c304324851124ec9d0894bc6584b80ce469825b84597e0512dc574cf17e1924aca7274a1091a76097a766799253c938b72ca5489189184a8ab4bc6794e19e468c70b712b49c530b122c141444b7a6648d170b701749d1969991b02794232c6396e97829c9d2e648c4589718e09d26d1709793a1986749c3043b85395f1625cca09250de4e9110a74eccf05392a22c25433a2e3684e85188f33c8b8cb1d428c6586f13e19e49c6596e31c182639162362c432d1529c8d3250d))))))))
(br 52
(br 110
(k 1 1 0xd9)
(br 118
(k 7 17 0x11b2961469385452f4cc5ed252f42aa1465e8aaae648d152764441b50d0bd494a38c93043045081fd5909b3041eca32463451514e10a648a96041426089f1a24556908513e0f65186098d2845e98a1820a3305254842f4bf)
(br 106
(k 5 11 0xab911031a666085d0f21b45e84a90a18229a494c927413551c8f0a68bd2854f0b733c23c9aa4a908d9)
(br 108
(k 3 4 0x16e4549a89d)
(br 138
(k 8 23 0x608d49232f42b2302236ac88112a23662a662643799e494858cb246a78bb15614f2f44e8bb2dc33ca702568d89718ea788507b2dc51829c63a9e609670628a48c6bb88da764953933c559233242b213746c6097a20425c494548a797a8d9922dc2a427cbd1466289ba9a67abe18e3244486393a2542f48516e20455805131d413141844ca3222c9283896e254a906797a2361526388f1845582f5332dc2f499116508a709593b33cc78a7116064a66314610a1264c73042f42f4a116e4ac5d89519229ccb4bc688638ab24a25430446c564b75246393a26427485042aca5486398a18a6884ac5187b0d66790b15648c46c6896e16eb1857d2b1a259cbb2f527)
(k 8 18 0x4e431449cb74cc28d6924218a5f85f84ccc12f423d212743052f05b93955462a2e0c131c4ea6a222284a88a09252fc468bb17a1529089a8bd3045b82f493921494c914e8d84184197a0609814bca91111253045ea4e6484e9352aa49416e54871102184953521771734bc8b9925f5270bd1e44284944d569274be9412aa184c14e41925ba9612a12a99aa225645c18e2a57329e49c409690889252a4cf0c71066086b4cc5f98a12b2724cc6099e1929d9570c917a1421464cd391845f8c114e2dc2dc6f4bd1b0bd3450d))))))
(br 172
(br 110
(k 2 3 0x2aa4d4d9)
(br 32
(k 8 21 0x33c33cc110a2aa33c388852a49b95121a4e422c07b10a678cb53cc1067992938998184a113631d4f0cf4949d89f11619e142638638a628c3788b4bc1e4bf2a25e85e85e8a94bc93a1a8a85e96215201e8a927c851964949a88d4cc31d270c73042f4bf05e5172f44694729a4dd210bd1928a816c8d27a4344bca897a21a11a4e53310d2f42f460a4a308a0a221bccf3144e4d108f0d62849a9b20c505d91a30a424d4b689aaba242a68534bb49c494d90d94f4d508a85055521a5349391946c9e9252f45844cc4cd2f4543b8c524a4f4c10c114e23d3b0a1236908bd8b39154cc3c858a4aa4830521444ed)
(br 42
(k 8 22 0x4ccb29552ea509192f42dcc926a46c90850826ca119e4349c97a1824e54f29209b284284284bd49c558cb2760a69789713e25e6382f52f24e5244a9929985e89d1bc45a2a0b713e33d154942aa1ad332c4434d11b213e0b61391629e90a8b90d22a0a92145886f33c2c4bf1150cf08da9e2ba97a2a1153317e434458d113345ca1196027d171a29ea720a35051511531c9097a628548649472dc20cbd1560fe04f4bd331b25d9aa2d205b31464a4213e8d9490774cc574bd0c1454ed)
(br 12
(k 8 22 0x54888853c23d4724e24eae98292892850a6659caaa7205927454a3627249c8ba1a12a1c5212f49a828c710ca13a08d97a1ac428bf2ba97895a4e3088b0b729ca102dca117a2149288b2426492a19e1c45395216e17a266a48cb53c524c70a318e9389392f0bea822aa4d44da668d88b12f19e3595d284c1454142434549512ba5e92126a324b112521a6884cc4598e45c868b10bd17e44447a4e24a8d88892e196558c90139445172ba5a53d117275332424349f0bf45425e9a93917746c14c958a945446cbd222182324588308b692897939046a2a4345e8c244492a826798a17a6c84f5472aa324658ab0c91b21fca396e2ce20c6c97a11613c2f5210cb5a46c9766a8889270f22f49795109d46c4ec648772222c43149297a54828ca14545ecaa895a66142a38315412e69084d4a13245ecd1304ed)
(k 8 18 0x24a4844e81648923c24a4798259c1125b89f18231c67a2a2824550d2f427a254bd2840c245cbd2a49a8448928e22843049521a4d421410a254cf18e5e8a714d1dc65a2a6484f48697a304d1045c31c972153909f2365496917e24a45c4e9374842fd1505d9274f4929153042f4494494bd05197aa08c21355446090a03d97a23c610dc1851110d0c14cc9e9421363799e628d90648c52346086097a2ba9e8908314c14949e89eaba1929393a24a6c9aa2d2161284aea661dc8891b2a209549c99952161284889250ee908518c1454ed)))))
(br 182
(br 42
(k 8 22 0xde868d524a9c8ab90d24a3b428c8694d18a3549a8b989248ca09254e42f4c71251aa2d83b8da9388d9491da26a254aa89398a508194648d14343047698a3546ea224ec65ad2155252524658aba4a284c516e2f4304d5062876925304688c92c24e4b29354442a4a110d2d20c1445251693b49d0bf2f46aa4ec08355251da1da147284c526a355270549da2f5550bd0d51572f5270b65d85e93eae827a55c8b88b9994951114232c29a888ed27cc514d4e41d42ae8898a46422c952f433cc91175549a8dd4840c11742690d0ea2344e8a32845d8ab13b2a4379251962dc3b86599216e688ed4541126a8979ba454d9)
(k 8 23 0x1272f4a0a4a1028a951097a4a2f414d4950d29e9389914e60864a721521522fcbd26a22a60a4217a6889b8454990994ac558c9063a2a4f88a84a9826784595250890aae2425e8494c14446588890d28e554ae95108892e18e4fa7a8b98a0a32845e860a365ec9086091b2aa8884bc679422a5153b4304d505e8ea1526a9b225e4e4dd15d167484254ed2aa2a43a93505d9964dc3b51111146c28d551172745a4908ed29e9a8ab8b4a369298a0c14bc76a1a1824349e89d1523443a93514129a46c6895514722e9290d3153910d05f8c74e454854a42106ae90d2f42466288697a60862921182a680ea5098218a4ea920cf314ae8bf4d4534b491b3b42c6182a398a2ec6886d0312344e8c92ba24a574bd21a4e4494868ca0a133c5b862a4a29caea6a8884e88d1252f4908ee938dd093952304d5063a9e2dc60897a4a574b28d112f18a658ed4543743a8929aa2849a9153642d))
(br 192
(br 110
(k 1 0 0x0)
(br 32
(k 8 18 0x2dcc911a11a5f8ae921152534635111330da4845bc8d24e4442fd4d4d49c8534bf2ba2ec65a2a2721425f84e4649428a9175f4c506d0c945422cbf1211e44284540f30448c484c52a4bd11b17e0de22a9299e25e5495722e12f30431c67139144304b7064853d3b3143b99e55c5b88b17a54817ca90c70fe6088893e8b80612845b98267a2a9985b826ccf16e29e8b95d28421464a9212a3b86484298a888628b734418e608c524a454bd49d0d06d2ba1762425497a2144ccc10bb49cd51151a22ac64867864a369d83056f0ce45c454bf1a2324558b10c52a4a10c1232494b7891a2a2fcbd1474444945fa4276868895095354d9)
(k 8 24 0x5b91117a5486384bccf3245d8ab12e12e3244aa2e22e5b8d13050d062982928b493518a067a6a192298954ccae9492522f4629191a25044c9822560b726a8694f10d524c14952704e92f4345e85e818e978bf434c128e192a78b71844c833cc149437a361420c530525125534d504298a324464bd15517a2c4958c946c444344494c551c95a4e7683b42fc2fced18e23511494648771962dc9a8a10c93545ea4206118e608890c90de22c6703f8c90c119cb717627c951a23b419cc517a09931c2845e99eb781849097a494768c11765fa2a17a6c845c344b706316f12a3045b87f1494bc315410bd5551717349ca78b39770de49ccf0979922ae889354ed330cf14f4ccb392746d0d10d2fc434274cf49433c304950a12f45345f93a2ec5589193e1823443249d17a5ba2a35539)))
(k 8 24 0xc10c13b46aad21295549aaba15222e33c6a98221a0bb5a495a221bcc51621aa434c9060aea5e8548c5146182589da9984f82740ab5ccc54345cc6497a304434b745c9a94f10d33c92a662fc315371aa9c8508494b7088952648d12ba16e32467a728684b8c72141629c9611a246c8894105096e43464982534bd0832224aced0bb24a6aa4e1110a32f51718e2724c88d12a2722fc9599618a6088f29e22e31c4a93a2dc2a46299e16e938ed11124e33c768b74943b4c9067ac66a9351ba90849446cbf31418a1dccf304b294910a32c14f3249799e17e9b97a19224e2649b97a32c9796e3440c133d4f0c94dc9798e18276a2a1ba454d9)))))))))
(br 77
(br 103
(br 94
(br 144
(k 7 14 0x5189ca2a354830da1d44e827c7b1125495904e8f62344a93f0fe0d50e2279062821ed2704c9524fa2e1822651d04e9171522299203d9924544793a4744c8418da1d43f8de2b61fc6e89522a1714949909ba228e84a93746c61)
(k 8 21 0x3244955b0a288695d0b21c52528c478d503d946608a28ea1464286488f2a59b0c90c23048e89f2a21524c8a38de24e76a3608524a1325498e0c24f9672f621a4f4a2a2e22e37a720832364c86c428c63a4e288639452a5252b214746ca78de45d3f04ca8a0490aa13c928450552647b0b621a4288f0ed324a91451fc27c2a447a8a1644191d1b423a3d89c90623c3b87f152214769821bc4343487b0e2524ae8ed0ca2a42a52509f21a428608da308448950ca25ea284683b92a2a4c108910a10a6398aa880baa389521a284770c259c3252726e23211913c4b05e4fc7686f0853249383d86e0b21d47f11121a5947745c1068b87508524a3098e4ea6610d24e254610c70c7565330ee1429b8094515411529b9590ac94f13230a5eb5841820cc716b1069b8368b249c990a1564284751810ee6484c88a2e8b586399218e6087749449c6f1273b515))
(k 8 19 0xf213e4284447f264478509460ea1324fc6113e5486f02423a9525185494524a435110a349c2664c90a8b816f2c4ae917444548f6214478a32742ac8d0772541d4274833740c2114c521a23c4c89f31c12e8d92f3b403493a6491128c3b87110a538549aa0a131429a4445d264408d512a1424e9470a32aa7686a94e12a5882c81b8868c20a10ae2e93262862a4a10a4a8d54e41844441fc4794928e444c72642783693a222558b111a29c4aa3a05b28c3b88a9422145391906911e2345588e8ed24a3d8810774642847690a4e83b90d25445d11324c1))
(br 85
(k 7 19 0x23a9982d499182081132434a9062a668887f16a4949f07f14e4448512e8b8d924e27e49c49c608d9131484a711727c3b49992f13e2f48f3241ba9092f1aa2422c45389f2d42428b99226e0cb27c9a9254cca90a730425cd95544cc1212f49f18262862a3a49c928a716a14e4e8278548b527c938770a71fc9fa1a3541a20965e8fe27c589ba17a47a7224e8a8e5)
(br 79
(br 101
(k 7 21 0xea1fd15061224a38449521e422c8508523422d1d0bd4341423d88102257b2a48c97a24a0895ec4098a3683d82e84d0d228a3698a1523089097627a58a6617a3a8629921e41162f4c50e242890a3a1452f464a1a0bd5148d45c2ec950bd344538dd)
(k 8 22 0x3ba2e2d45e85a98e3744ec338a706727e63872a2e9289984b24631c6e8e528423c4fd3316217a0b53149d831cc551c4794f4cd390bd17f4e45382f5391021e4648a731d210fc10a2d52509c96a01986f26491a7213cbd1ca8b8c912523c7b01fca286d0c76ac4686f264bd0ce04188531ca11a25a92516b4ec5d8a706491e0066629611164291e344b531c58823cc72f43d8a722e23a2f431ca91762c42e623ab598a3b5170b518e2a45d8bd51c5393299a5e01e45090a1b45485d0be0ba26e6892119cb51921062641524ca5e5e98e2ec5883494e0a1192638e20b531c8f0ee33eaf87b46c13214525e54a2e628549623448e89789c87f2420710f6434b397f2145492f51492a2e1328d97a29c484ed1ba39511))
(k 8 25 0x22e4dc7289902f49296a15c7f12c45c810772345886092e49c5acc714e22e0aeb59113b45acc907692e0a32f4339171fc15c3f11e31c5380614e0d82668b899063afe4544787e2b84b11732c8d8660ae1624b87291e31c8d99b14ea3825c2a4c715ca788f14e182768c94ec4dc17f4cc4cd0d0fe8b8d922a22e768ae2c447a5e0dd1ca2b92f48c13f29d1735416a9391b08f08f0518d501b1925ea4e5a93919636449d154bc3f8445271aa2587766c4b80d83b86629c8d823c3bb3646d4712ed9897888a4e35472a461aa2c497ad613229c9f8ed0a74bc64a7606124e1fc4c96a25c4ec4b8c54e426658a2213227651a420928892d4c91ba314cb0a735428c5a87f2f472a2e378688ed0165473b44c85f25e608cb08318246c8a8590be5e87f11e0fe5a8d51ca08f4bc4b8b11462d4af9233247b))))
(k 8 20 0x23a4c88f17e0ea4e8971422c4d915223a4e46702ad110ab32cd916e28c4b8aa1113648328e27c14b20c2745acab8830a145c6b0f61065495b4e4b727622c2f42a47b1164f82245086123a2f4369552dc549560f62ac1ec548a687b27c0f698a722acb70b624a9d88b2d42d425e4f9526285b8354a92849d85b9563441025b81e4b7116418d118a4ecb5222b489c8344b71520f65a90a16c25c8b1560f622c558a31dc9d81ac45812c9f2f41ac458d21163bad60a31dc106988692d46288f1ec2dcab1551314e53b55c23c6282153126e2ac688b29629ca2206b2146288f12e2ac4085e9628e8be998e5)))))))
(br 142
(br 82
(br 139
(br 101
(br 141
(br 151
(k 6 18 0xc18b698e04f4dc524c71da65cbc9292a24c413d2b57c27c1f92633631e2797718ea79a30bcaaa53c5150d292306b4a7613b26ea494f5cc4ed330aa95f2e65b58316a4e4998a895f4c53f)
(k 8 20 0xbd0a12761f44688105ead2234931cc0de21cc117628c951734349883996203982d98ea18a1ac25f8968c918a3649f07d17e304508c54dc2be5f8d617a12e5fa8e18213e5fa7e17e10e9b85fa7651caf85fa7e25cbb89b13e4a816a2444294e1cc4d8a34fc1843689ba5a3649f05f0c6af81cc952fcb160c554254254912f47692505b92a688928d12c46149290a17e29c6496a2866caea05929c6386292e15caf85891527c5b827cc912530453cc51b243812e9b93e5ec2f89ba7e5f4b492d0d95cc4dc9289751c31c5385d17620c12c9f1361cca393f57c2fea18bba6e13e2f94713651b06126126638d61621264f8b718e25cc1b660c924413e488a727ec18c11264a89b8608bd90ea7853c8731cc3821d37256a385d88a94e2dc951371554c53f18c1cc3049c8bb2c23a8970911821c8b111a2868a8a32fd59))
(br 114
(k 1 0 0x0)
(br 108
(k 6 18 0x12f028a2094223421c5389a18e32a9e29ebf84f90617c13ea785f13929c29cc11f435a7a16913d29e9c9421654908b13e6283254f12218e3589f98231468a4a28618a2c55d2a21624bd394c427cdd)
(br 138
(k 7 15 0x18a1c40de978b093f17e4a87113f18e29cac814aaa584254bf0e23253d14318aa49822d42144386115613e368a70a794e52426d3f3045b82797a1824fc36a574c10d61166294f2669789f31c14c3046388d1ccb48bb0da3b4bf1872da4fc2764997e4acb5284266a18bc8bcad65c4b084bae69e860b0618e1b52f1732d4968978a9a7e9b89f13f0552f4558b528cd1)
(k 8 16 0x2fc524c10c1060962c195512e67c27eb5ab21825546e97ea985546e9390a34c56b5d44ac9b9392fe2d667d754ec4ed2f0bd0d116236851a624ac1bc25421c9f2f45452f1623b429c4b85918e6885e9324896102144dabe6482f9a227a97a7231427e3789798e25e5b8a32d41364e45da7a10d17c9b94604a92e324559375ad3f16205f21cc716911927a4e49d98e2ed2f305330bc9375ac9d8c9aea4fc25e6484ba7a10a7689c9a23144dcae8aea5e25e5d897a726089c89c89732451c4b98227268aea2329685852f26e28cb54cd45)))))
(br 141
(br 151
(k 8 18 0x4a8a4ad29584ad6929e508a48e22922846cabe2762847d25a5cc554c509d16a3044282d4a117a142b097325a8a8c09a22e69c8a48a498a1f4b883989f2724a8508c098a28a63cb9a2ab089d949345830a117a13e688a498a4ec5bade9b84e45fa924fc2d460d396acaa83456d5d44e5c115d23413a628bd5446ca622ba2d427c5f8a114e4cd390a4a8a3885e96e0792f48500612be53ade13a5fb4a31a2c4b89a3514628c752429cb78c74e49992b29e608695494ec58460424cb129e2929d89da66608bd5550d)
(br 172
(k 8 17 0x5e8a109717e27c27d770b526c214871331bca309b97a2142c54f2dc494988951a231c2f48a8910914b426cb510204193e454bd0b64b4c928c2dc5d0b71924283023c88516a5b93317e508960e22f4274d10a32d4538bf0ba28418a519624984948536449452496962594348930f224a6c8951da314631610a7165614a4a865a453c5255f2864ccbf93f5544b44b8c716918e0fe5383f90e508519a22dc126629552865fa6e0a395f0fe31c7929c518b29065545f8a292a146688a28c73152530413e5084dc6392606e509821264e85092217e284489622d47682c493145524304953442cc3049c93124e2c4bf0b73445b0950a12c4554c14b418b4e5810b0b024c4bf0fa3042741f5a32dc2fc4926626c244c72f4079284c12142fe9285f3647b)
(br 186
(k 6 12 0x9c827c254bf2f4518855542f45a4714942853116a0b9a76518b712616e5092d09d0b74b4b10a31664c9a209297a26c5994610a438a114e31c494b13242dcd9)
(k 8 19 0x344c70974ec25c3145914931c9310e1153449f0832d424d2d0928968e257457c5153b4e49f24e26cbd0968be2d8408a10da1143e84ed3724e494a88812649884093a4b41ec3892207b284b507110217ab08b528c5244fcc58c728e4992d0a4a6e574a394221a51d5515f26e6285cd3b24ea18afa4a608628913020e212613250ac22045aa2a4b424c66c8a8b0b025092d096a2a30250aaa10e2847d05954f1615ccafa4e2e69da1a12724c3f98a0d206f1cc93494c10c12ed9f2fc2d485094942125244bd0c097a8a85250d24a5a92d2d64c4b706884f83096a57c508ed18a3d8870b618a638a717ec18508a727e1f45a90a24a6c89290d03883e92a2928692610d1f46309392a434bf04294eafb0631418ac198e0bf8b65f90e18a4b9822dcb1))))
(br 146
(k 7 18 0x50cb73643452f26207d365590d91765882c4d9214388978a73044a8bf14617350c3e8b319237404b982464b11564f58b17e4bc5192607116924d494ac2145b0b49454bc4b849ab2292518bf0c14ac6902ccab1a21cc418958d61ec0bcbb2dc66cc70912fcbd0b32f25742ba344a304b946608ae8b32f2b48588a32d57308514518a2e6a18bd305194ec2c46893b36527)
(br 96
(br 151
(k 8 23 0x2c93304fca710a2ec3da7622c2fd6b1562c22789b0bf1fca113d3442842e65fd551029685aa4e8c8aa8bf1362ac4ec9993d24e8c853a6e13f5549bb5e3447d060d7309faaa255152661fca713357c9b81cd2716a8ca8613b13b24ec094e15f49c6f17a306b987f4341428c9370a108e464ab11626c50cbf0a1ac62fc50d335542aa9da1a17e5d90e17612a176b0a861768c896a6e1a214253d4925a17caa8a1a6e464ab05da4e8696e18327a544a78bb0c61fc9c98d4ec4096b3144b4284a71430a125a8c94f4ec2853731c2852b)
(k 8 17 0x3ea5657c5d93b2a64346f1420b60fe27ab290a0de1fc2ec952f467cbf94299828cb4886ae6bf8958d21ec508bb2fc4dc0e65ea7a26e5fa2a2d24dd4f15d1766045cc4a83f9428a89f92953c1c44ac9526e5e86293f26ea48285492fc4f43f8d0ac61a2c38b18a35253b05389e6c8a3849a761af2fc33e5f8f62dcbf89b156b998f0b99512c69d8bb2b2c38b9afa3165cc55a7e93a864b40a78d913d3d14f1fca106ca7a5bc998a316e3442664546ca7aaf8fa0a14cd6916528627a50a6e145285490c70f22865cca10972669b98a1732c49ea1a22a2d4b585dafa5a49b97e4b539))
(br 91
(k 7 24 0x4545589ca5e50855a5a13e50c4b44b5312320f6a1ac627217f4cc7b62ca787309e8a1a723593736a5751502cc0c2b99315843ea7204313ca11e4368a19391fc2629c9224b44e83890a5597a2d62622d64b4d14bc538bf2d443426e4aa86139564b09a20b993128e5aca1a721ccbd4f45aaf61b5266244bd2ca214b48aca922d49392d4ac4b43696205f5aca48979312acd90cb89893d53c53d432f4238a71625d82153325a6e8e5)
(k 8 21 0x1430870a198a4645e93116a638d90a11ac4a831cd129c72a5e22a374768599b22d631cbd1763943649c98a9e8378d90a14dc538e51a23749713902052f3144ecbd454988911ba5f85e93b04897a2ea0f25e8bf4543442304093e308971155742fc5ea7217e18834427cbd4544b8bf2622045887e08c8e22052715621c5b0bd2f69fa8603c8be1064ec4592b27cbd0b625d3305ea664548502ee6893e9d834a660712629d92b0c90f60e23456b2564c49f10e26cbd14931c55a5e0d12f45a85f4d131493818a8a939262464711da5ac5a8912fc931ca1621c4674d111605f2c6575192aa31c4d8bf5ac559492721ca27625cd117e9892b4b4a3))))))
(br 145
(br 136
(k 8 22 0x21a494688c54cc2f49c89714e3242c48518a3454509984d91b2d25452f27226e628689626393a13e21423c509220f24e8b12dc4dc4cc4dcc74bcc113725e5f82d6b78b70a12fc76a6e344a59752b2060a6e32c5f98e4cc4f82e91b17e5392b0e21f4304b71da2ba31c6885097e5e85399210e0cb264c71373449998a97a2a0d131c588710fa56c4bcb717e4ad2d0d104391e0c73452f0fa2f2628bf0c53b448a8625e31c244b486098e438608752c43047917e04d304388c915d1626887d18a4e84785397ea283247d30a42a321822bec18a48b0a8a13663a5e2baac860aa226618e68a9606f29c7697e86a4e17a6f8e5)
(br 134
(k 7 17 0x254a48ab17a27a2fca70bb17e15b54ca58bb50c5996e11e2fd3b0c714b2dd930b3116bfa4e32cb59250a59331a20d62f2a496e495450b7574244cb0bd0a7a922f49e85e92663d2717e32cc14bc2f43a8bb0a4a961d4ce98f17a4cc95a5e4ec658bca4a9f82853f16221c304a712a16a292608609422d25ea5e13f31cbf15925c2842f4c12e221c468b11a25b8304304a70932fd5d18a2f45a4a28bf30a3154f1da2766885e8609622fcb549d1b)
(br 141
(k 6 16 0xa112a1bc3147d49c538df1da4bc50cb50508c567cb08811220c109f604bc96d12a8a8508c532ca4a5e565371922c46046593b25a524a198334492931)
(k 8 23 0x12f24a2d428a17ece97a24c5098f08f17e2de2fcc726e608ce85fa4e9784bc93b3a2fd3f4642742f52f0a5aca608dd0609422f468ac21829b82545452f46450892aca2c29b9314cd8105752f1710514c15f4645655754312f16ec38628c168c76a32a484c56524e26ec08932929c89f9434ec16aac86d10a304cb0988b31e41e8928ca1f4468b537c04f96e53d43272244dd19230468a5a39416e4a82dc791c4ae86383896e0438aa638b096e4c85ba725085089789b84f57d0f40611d53712e4f5612842844b0bf524c705394227aa4a4e0870e612cc70bd4f4938a2a921494f497887312204a716414e508e20a4a8a5f92a0bb18ea1897a6e2929e8712dc6f9820c725e5099225e768e512f087142204a48bf2649384f44bc3d0962fcc715d29ea498227cc506393b4f44f49513f16e6586082d4a5b065c45593f32c9385a96e18e9685a97a4cd2f34515))))
(br 141
(br 111
(k 1 0 0x0)
(br 134
(k 7 14 0xae88894914f2f4b7126a582ca95abe60cbf49cb5857cbd162ac85e4bf05e9392dc1514ecc195f274c7192a5868ab212e3da7e0b51a22f53f16e1624393e10e06349ca717e2f444456c53a725142448f16a16a658852aa16956cc18c195b57c5393b09d0b621c60c4b18cc102d55d5fc4395b15b19668849a9ea598e13a13a2d4bd1625e42c4872dd2f)
(k 8 21 0x5b84f98e09f09f4dcc734417aafa6253c9f8a38a593727668a4e2a21772dc9889b27653c9b9425841224a4b734409d25a688bd2764c51110e1f4ad94f31c2847124e97831c7517a2745897e0988d94bc1eca310e2c4c70f22fcc515f18e928950bd18229e1fc5548717e29c479271612dc1614bcba92d2b25e452d6d27e5b89709316e5f9274ac49d4328426e9795516a3649f028c4fa6e6394325625c9386c84c8954dc9f8979465d428a95a4e0f6a196e68824eac866ca12fcb752409f10e2f52f4dc9994924e50cc50c51824fc0c128c5089798a12f2848716a0f6304bf4dc9f98e0d14dca74ed15)))
(br 134
(k 6 14 0x27217aa285e92f085296a28a292229c63a6624e36893aba14252423c5b97a32cb51114ec49c8888f2746092b)
(br 147
(k 8 24 0xdd1564ecc18c512a56419b374458bb276a194b2b69784c8bc98e1b2a18bf26625e5b8ed4f49b8524628dd61c4f44d8dd25a6893b16a4cc2fd374e431cc5855a86a792b13d15907d4f4c11220dd0fa314638a757ca38930c54ed911593442ac6e95f1693045ccd14bc4a94b17e1c4b8a4a14e2fc5b8c51ca1a2a18728b7276bf85d0dd286614629652ba3949918228a92a321ba2f4978d11824e49e9490d24dc499252b64ac9d94623212f2845e95d50c9c94f2562f24652509ea5e50c9312d4ec60aea12d26e688bf16e2666e82ac645692be6c94b494314a115d2a24ec2e94525a395191451824e5490d94ad11099a8626e50c6897a28c2d49caca17e9294918244495893276b0915)
(br 149
(k 6 22 0x23c3e83ea4a39423cd129e5b89307d27c2dd4708e9789710e0aa9b22c464a5e394be93325a3049295f28e5396101a2bb96e4ec55a5e24c4b94713e4953f17e4dc22a52c43a5e4b49b8bf0d929c99a2224a6f919)
(br 151
(k 8 26 0xbd1632cc1963994217a52c0963996332c7d16313223cd107d1a2bb96e6c84702cc5581b87328633e279962ecb713e53cd9053997364609515a44e8a30a19b24ecc39775140b352c4d8cb3645d95b2768890e052c5d8cb17cb71430bebb89b364ad93b4fc16e5e91113a3045d95d27a4e42f54f30232c9d8a724a9982dc37442aaa305432da29c8895b1a25252d11116e9b8e50589da6f86f9112fc08f0a291e3289f06526c5f4c54944e42e9a21393444eca593d4956d14b2aa4954f0992622964a44fa8611e52c9883696e10e4d9a20ca5e4aaa4a65826c7929c5ac27ca7a4ab49b24b49b95b27e3949998e0638fa055b0e6c94e3449997317e9e94b2b658410a16e689b23245e8689821a23e865a7a544b08df17ea18728d14dc3884c98a255150ba96a063b4a96aa25bc2155d0da1e4a58c113a39519)
(k 7 25 0x26e2d4658439b21962386c92e26e5b8e513922256caa94f27a2645589c92928626c2644f5111fd370a326e9289702861ec3e89f4e4790b516c5584454b0f62ca9e90a3942145aa5a6e8d12dc608cb10e4653314e2fc50ca793f2666388894324a2fc8c9334ec8a8df))))))))
(br 77
(br 139
(br 101
(k 8 18 0x1430b994e8a8a1853d431769088527c454454c925c21c1a24b9591464f4bfa2a0954549894e545532be10e2325389f0ed25d2d13d31c24c2329694e50c0c9254a72768a8628bb05e9168a8a190a4b49f0325212549690d25d3f01425ea2a28c4544f31c5d87709088512228451a7e304972be242242458aa976192558b10612449f61c7286884f42d50d1bc6299221c2d45f13224228ced16106f2d413c3394e5881ecb50868991622046f4fc5cc3718a978bd0810912f49f98e14232417a3098a08b10a5ea2a1764849114e0bb25e909621923150d1471b46885d9da4fa6619224a192869221b40ce58921132284429da28c25a5e8731626887692e454454c10afa1a5384b98a025a7e4bca706e1dc1bd872d42444c4629152846890d14e1325a88131d1b)
(br 96
(k 8 23 0xa485a90d25a4853b0d221a3e80f2324950e22051523212a869261b44285729c1435cca725a4e87b09d24a4f48688d2ac19253853a1a4b4518ab0d125a2ec4b93a438a10813145e82f490a7e1e4274872be2d65242f41ec4f01fad65a89ba364945392614246d591029784389913a314408790bd4847f02a89ba2a4f44f48d10a5089096a13a6349ea1a6485e8be63825c4649d1dc08d92f49c93494a48afa1a27e8c96a2329688691a102524c50a721c5e9620c8946928bea1a2e69788c828cc92328681548d97343411ca32f5270a4a360c928cc89750c92c52527a9c85e86497d43442a664849688d8254b29464cc9088521a5eaaa09094e5945192a2ac9694945409e0c928d15155484bd0ba21411427e9e9494542ac852424e8792845c49d85f49987727a2e851a8e26eac921284164909560ee484b1314cf)
(k 8 22 0x4885852f3247284e833cc513a428499da13e32486931033c95126234979223d92108521c6397a07518a4544387910a3d8971a22cc638c91da5084f8bd12e5d817a4a8d114515f10a4a92f5343c9371922762b93e1922f4c7131484b514e8d82324892f33c428950cf45443812c8d83792f4844397a5f42e88127c4540691422ead61e4c78934bc438598790792d4c70b593e4ec184bd12625463ccf2e6908308792c4c514e13324e524b50b54e44bd151314845383b9561ec678284b529259858a4a768a1933374729320c911a25e4c8348ae19c3146f13a2d4b325a1fc4384a92e284688771da39413a4348d12a3b43b8e510221c4c94e2420c51e4cf0fa21c538b51224b44e85a9a23b472962159125324c70de4dca38aa8244391492844185093712d5905f1212625444e4a11141a457034942308371a51bc2353d3244e44948d94326e5544f12531d4706f4a4cf0aa992438772f4a3)))
(br 111
(k 3 4 0x76897a325a8d1)
(br 103
(k 7 17 0x514142262598ab12a9989997a9c89990a146968ed13a32450cc522a3042f44cc4a9820972c4538790da21427e575833050d09f94f1843e899314264c1a6e2621662c4c51824343055d44418262a8e3b51b08a88a97a2c45e50d0c74cca486494e4c476a364652f)
(br 99
(k 8 23 0x652f4628d11272422348d897a1a5a825e4dcc792729e4fc5e98a908792642344c84c97a5181649909946c868044499154188979968a8e548c304978c928e0cb48d111849389d12f29e8d88f28423d252f42844c8c91a251809a479372642f9664382447b3b453844429e2652f1f4a394221a13d454969271191f41952127e5ea46364688e5048cc12365098a22a4bc9892511546c8c96a21a538585192364448a9da4984bd2305aa2a44444414297a2a4948711108aa6e438b52624951b08d87d4544294724a24a6c89e4649f97a1e42d50d14e3949f)
(br 147
(k 8 20 0xbd1922c4688688b30b13b4344bd4444944b89327648ca994f58434492a9a156a18588b312127a2ec8f08f57c3644787e11e0ce9cac211ea684894b50ca78a5a7e4c810d2d4488811924a4438d123ced17a13a588ab4bc1a27693b19216a5e94616a8d81625d8a496a7691b22a156868d90d937428cbd0b125c628c91663782f53d26e11e26686937444244768c91621564c867126928768688b149419d1164c2144e49958410d4448f5342d4768bd1ec494a30bb46ca18ee30424650c48c9795624a8d9823b4234a313212a3b450caf9191465a8e52c4a7)
(k 8 24 0x2d44e42669c9432764dc9f12a2ee918e52424c87285e9530e52c53925a21c2f54b04ba6e51d4328c48c5193128625c17a9994b4949d91e10a3942f472932b082669c9312644b8244a312e47925276a684fc5ea8e4dc5a87b13721c4dcab30e5dc498972764cc919960d921c5a9252661b23364794b26e06e6595b24aa38a393728c91a5e16b12e9b897a66494bb8e546413e19ca98bb0f65bc5589710e9989328e1ca0fe5e8934dc3746c8c9176274558c51335dd2f2761ca91a220915dc4e8974346089b8d11922d459a3612f444a711b12f4dd15))))))
(br 62
(br 139
(br 101
(br 170
(k 7 19 0x34a608b51222fc9683049786092f0c943416cb560c4dd2d46d5d02d460b225886112a10d18aaea5e4f43046292e9986089793f3146e9a54844bc9f93708510e5e41ab50c60b3e21a30a5e62c2145aab20bd5e5214cc21d2b12b2664c52d24a17a4b44a85e8b1304688b08c1314244a6a423b51b60417728cc110a2d42844f561092184ac85f8862142c8ab0d22543795104f3042d4d12f412e6098a3b515)
(k 8 22 0xd193913362ca784f49f29e2fd2b2365b4bd24a36462cb50b13b4728a891b2c24aca9a1a1221225e84b98218262829c631a25a8434c12fc284648ed087304488b505b8d12d4609390c121c5f4cc6c8e557c13905e8c290915182628a716e22a5f8ed0b72d45644f897345430c505fa725e84e4c125c314254c10a118221cbd4541a28a9ad64c6ca7a09094e4bcc92ca2f46c9850d9315311ca1821925a8d91ca928488b11a22d416a5eaa216a60a1ab9825d2b0a6aca4845f8450aa46cc28e51da9892f4b4364969ba0c716e5a828c4f0a122a2541353d24a3449f0ee13e51c8709f2dc24c24c4b0f62ac3987713d2dd3f2f446c9893d0c1494bf18524a2544c4a73242c4928d13b42c46489990a1568a8a792f3045a98a37537))
(br 141
(br 144
(k 6 15 0x7909ca763d81e5372642d54f17a12eaa98a4b46c8c91551463b4a10bd2dc1065b41ccbf0e25e8c091a274538970b53647683083c9462745a95531531024cc517a9b92d2d2554c1)
(br 151
(k 7 18 0x2ba53d55051a7253c29cb52aab98a79b29889525a5a416e4a849824d612849c8b5ab25e8c92f22c2b68ed13b28a4e4c5062a9a2deacae61594e45b94f1454ecd11552762baa7a5a1834e4c0a629b84fca68c12c2b99550c1574a2857c58a8a182aab022aa5742feaa94513a53cc14ed0d0b48b5aa25e89bade53d2b)
(br 172
(k 8 19 0x678688b10ae43476843992284388d927c2d4968d91a26385fc7912a1065884f92212221c3f89528c0955dca31222c4cf1a224e31ca12f44ac17c518730ee1fd6b0c65986292e10a53817a67a4e5f8324b12f22aa5452d28a214c096504a9654e4a2951125131594a896a5e8989b2454254b690d2624e96e2aa1622843aa6e0b792a07ac089717eaaa5626e4e8b08bd0ea2741e4aa8b55946ca4a2e61dc05928c9333cc50bd26e6898225a364508bf02f53350c2fc5a8bd0bd2caa285a8d14b53767c1a2cf8ed17a365310b2a8655450850a664c496b161a24fd0d0b292a12a454bd1154b416e499621a2304c70c72aa438589b2a7857d2516150c3646349c7b)
(k 8 19 0x12517a07c27ccf1263044e46088524e51860851d252f4939311a21822d4c50be16a8698e09f2f4628ee1261bc870aa90d304b99812ca4b46c94e1734e4b49da14d2d657c999472d4b28379b25b84b93b1622c24e417ab0a8e5e5250b9ac22725e850c544c76449ba766282e6c89262864dd3b6ec9682d5693640c15859f043454bc8d92845845a8c531a2764b4c114312aa8b5a2723146c89d2f29882d293b3e4c4ae86082d4c164440aa20c116aa89392c4bca1a5f819e2621644c97e2585f9265dc42849898ad66397a274544309311a21464e8b5102628ed14e24a6c8c909d98a155314968a10a3254cf0518a71646397710aa184ecbf43431cbd19260815521a6094e1ed3f28e192af83d8c70570610763d8730ee29c930b51741ec6290212d2d45f1da276648769324f82f87687b27c8705d19263ccf0a296a314368a10c51e43892d1b22741c88109305b554a3849a8620455537304bf2c583))))
(br 96
(br 149
(k 7 14 0x1460bf58458b0224eb288a8aa97e9685652d5ac2c22329696a554565156441425f94513b454afa860b16044ed694941552d44e850a323446296b286302afab2998585692a24553d13b18133d2f0a30aa11a5642be938c8a2ac496e126cf85bcb74bca3842a5a2c4bd)
(br 157
(k 7 18 0x2429e9270c54545ab223445956905198129c9993f27a5151912f4b4aa86440d2ca2542094543428a544939154f40c54f57322ac893917353cc28a28a11154cd5516a2aa6889e84baaa5150d25a05897e9389394e6dc3f9a50a75bc678971332d65153f25a8cafe25e12e9093d2de0d2ae29796b2868aa6e2ca5742d53918e0eab48c927a2c227ab4a8a36525)
(k 8 18 0x12d24220c67828d3d23216ea18c724acf8730a7b3e4b8455830c54848c92521ab180be3154f21a5888a92d09516224c5754517c3990d2dc26e4649296e60c9086389518a58ac61664dc9909d09e4bad649c12e27abd92a60c638b592d2c49092562c2745e8b11324384992d2fc13a538494bf1660d929ca88c712d464b52c41194b4a75ec5ec4952733c50c9ea2a1622046493d12f4cd0d09c8aab165f97b26628c594cf1b225cc50c92d65e91625a1375148a8a110a2745a96e0bd1c424cb518a5189b8a133c2b2b2a4a18a908b101495d1025a90d29cab)))
(br 91
(k 7 21 0x4acb50b313e0b5a7a388ab1e45650d027a9c8f25747113916a938958ab2aa8aac20da4c85590d27a4bc5f9220d69882c255a7a0e2988c7484bd12d2742acb58c08852aa2f56116a454a117325a5882845f922484559151ec24e5a83222e9624e52d0b2a7250c3097a1334e53d1610de8a8454bd1265cc9c88aa5a2c293a5e688b592510e6c8e507907b17e5a858a5a394dd)
(k 8 24 0x5e9b20d922c3593f2c43649789527a9d92b1560c712a4985893a2444b8a70ed0b13245e9562fe6c92b49c7286292710e2545f8e50b115613e2c46383c89d2fc5384f8a12ad6b1ca1a2768729ba9c82f49f09f364364bf14e2ac728ed4bc1b22cc4f84b2e64e4bd13a204508e518a3444555528e13925eb9a622424549c8d928ea18978811a29b8928c53b48ca7618a25e5e8e54ac99090962162162a186924abd88a95649c9581b850ccf1e42fd6b0cf2ac4f89b96224a9f9550a2a4e8ca762720b193eb586722c358ab1154ac6a47712b1fc4549c90d31e4fd3b24e0de5644990e06f58c9d88aa862aa9599e27a43425449c5f50c49d2b2fc07611db301e48322a2564a86e25a5f8378ceb598f10e2d663a5e17e33d252f41564ec4e850c9ba768a82f5154ac262a6a5a4f9270b10be639a210a28a629da394a3)))))
(br 141
(br 134
(k 8 15 0xc709d2cc3254f17e2d4688c114652c2e618eaf8609396445b96225c5945e8b531eac8950bd13a3b43c8ac946324cf0cf85e8e65b89c98e25cbf0b70c1155544b2892abe56cc7246a5a7e0950c929e4e96e2d4254bd0bd4ec5745a85098e2225389aa4610a4445e93b27ea596210e48d830b116a2725e88756416e5e85389d16a284b12fc52c60ca712e23c51852d772dc2d4a6ab20c724629cae97910e9d97e498c18b4ab20b12f49d8a32d476831d832a223ca79820bd4fc24d3b1665f99e9385984ccbd31c11e5e8cb2d45745e94f2fc4ac2d4b129c2b66396927c2845e91111a1454449d09d2d4659792dc5541a4b52965cc5b8a29391352aa254c12846591117a648589452aa7686386596a3045e89f3452f)
(br 146
(k 5 17 0x49c2fc27e6c88d10a32c5e96e25c53abe27cb592319e51c4a8a3)
(k 8 24 0x5a86593b3142d4bf16e099296b886cca587924e60ca11232fc4bc5f8b7555612f476a6e56515162364648196a78aaabaa58a31da07933c33cc131458849c48cc512726e6793b0cf26eaaa2a37ca397e4854305853718e62833cc555476af213e1822f4b713a3b457cc50455552fc678ed1be29d2f0b08ed1b28a85e99e25e628c9614bc8978cf26a3145eada51d2b0b092f4cc4dcbf2aa5ac33d5d09999e554b5a5637c5b8a71553b51109f04dcb8a2a5443597aa5897306564588454bd11a4d44b8c513a8882f4a789791125a57c46a6e5b9470bd49c4b959162958628b50f260cac8b131c6f9a2032e554b724ea594254417e2569796e29e2f64fc3b9a314f4dd550bdaaac399e146938df304bc833c790cf5441266798262a2a3b4588c90a5a5637c22aa5a6e50cc19591626892a18a364688998c52f46393529e3b49f85f96a37d31)))
(br 145
(br 136
(k 7 18 0x5589b91528e1192f52721a29cbc9252fc2fc970aea424f81b8870a597a9389391a4849685ea2a12f2aa5e49b97a508929625b85152f3442642c4aa93e24c4bc439564c4658b737c13a1569793713324e5e96e648194b110a494aa92d22a7680992752117a2c4bf10a4e427515266628e5)
(k 8 27 0x988e512a5844b49b9ba1a20b12dcb51da32450a860b504f9be589a22645b92f18e29c5f95b1da3245e8a132c2866894b14e25472a761314ecb284a9963754f098962484978bf0ee21472a560df1652b29b86584996a4f93310e1969689713b2cc4b4b725e31cd11421be768c917aaa8c51824f409ea5e2849389f2dc27c5099617e2424bc9931c264c50b74e4bd1021be4f4968cb13a27a5e8ab0bd0b71fc143554b727a32c95a5e27a9f84dcb727e9389714e1325f942132629823b47282d52f0b52863029b8c72dc16e979372769380d6ce97a9e8df3451504ed45272254ed16e3945a89d1323246087297a9282f443a5e4dc132284244bd2dc1952fd6510a314978b29612f4c149c0b72f4870c762d2509293f4cc5fa760d126e9d9be3951902144e8b549cb70c702acb7296b285e98e938bf3043058f0bd49431c5b99616e4cc2ee99a5e9f829d2717e18eb59254ed0d))
(br 138
(k 4 9 0x979b23945a85f8b515633c9b92731468961)
(br 147
(k 8 21 0x2f4a329a53c9e9390b724a1626794f19b4cc9795f2a65586886895625a494dd2c22be54d374444444993d0a326654c5892f27a55a1a24a5842d4888951425ccb0ad24dc8c90d1469d86e83d84e962928b29434443143d87629c508950ac96e21c418a71269b824d3734411e8894319e5853b12522c5189294530a394609712ba8c8afa7a126a785e83d96e8688c888a7657ca692f27a53c9290d14e3045b85199e55ab60a75a48890d2329581ba5b92f2d49593d1454344c85b9a24446095d29e4954b)
(br 134
(k 4 11 0x12f5144885b96a2746088727a29c958c7)
(br 158
(k 5 16 0x147272634b79510c75152f19e29e9f82dd3f52c1452aa5ba5e959372324cc908e5)
(br 149
(k 6 19 0x2f29296e5f89313118a23d6f2a651ca78ab10e060aaa57ca28bca4a3444685b9252f4629b221d2f25a4dc8c9331ca1da6f8cf)
(br 140
(k 4 11 0xb50b74bc9d94d11e44499a5a37c608e5)
(br 136
(k 6 23 0x1566e86e97a51449ad62dc648c113a3144ca6e61c6795d1da37c6892527609d4947285b8cf26e5e8c11425846886c9ba978598bd1a2324588c118a4bc928a713a37d33)
(k 8 22 0x27e2961b26e95f1ca989452aa4845ac4a82dc519ba60c9088714e31d431823452d26a05897e6845953128e1311626c8ab2f6bc8589314e4609714fd2507b18e2a2a585ac4c8e51ba6ca620c72866c93f09889651d4b4945385b0bf18a2d4608bd0dd1ca2f4a396e31ccb14b196458a1956979610374b714e33c639472429f9352c25349685b8b9a7228d3125ead8494c714218e9882c4aa95f0ba12d252fc558cf4ec54c0b14b4c89210ae605630be1eca7977126b58b5a860dd4b4b99432de97832c97ac654cab0b11ca37c5b8cf32254d7b05a8e5166555a11311cac68508e54bc4c4b113a324608c524a344b7a9656c9da6e28a1375645f5434e4b799109ca86a585aa9a37c9292109b92521414225d452dea19315ccdc84e4b115b142156b58214a11ec2148b56490b3a17a4dc2e2544852dea1b1e604374a18bd16230468a5a0ab29656c62a864952f27632d33)))))))))))
(br 67
(br 110
(k 6 12 0x508c51174b44444c88b8992b65e8d118b2fc911450a117e2c45ba723c845d3728648ccb2961272ac50cb117e22c32d4f1650ea2145ea2e6c8e5)
(br 114
(k 1 0 0x0)
(br 108
(k 6 18 0xbf05597a06b1161ec9d1562cc5ba5e13a8b8ca9282752516457ca188f29e4bc5397d296554639a222e23ca10bd0a145c751170a129c4785b8c72f4850a49a24c49a9550e246915)
(br 139
(br 98
(k 8 18 0x12f4cc6444f533306564978ab13b1164a41e4ab28d3905193712a25c5da664945f93a2322769987f0b628c4992f09388326e4c98e6083044f96212f2c460a8a2aa9e9961472c4ac92f04f86397e25451a8e0f27685188513e2ec65ab21a55646105d93e25cac8a332426457c855f53906497a25e264611022ec9d0ac92f4cc3b4a35cc0a658aaa0b11765f85f87f25cc146c51c13a5081e49c8951765f89f1da4c8308e28d89b8aa89d27ca304b8994dc559820ed28e4c81dc7928c4f8558971663085885592e6083c86494649cbd5cc4e431c2f49f22c4eca31822ec4b996908428a113a1428d8d11022645f86f1261925cc49b421552658f0a35f41329e84f9961344984f9424b850ca489f554284bd31c14518e50a3631e5985097a2acd08a30a33242f4cb0bf1022acc14dd15)
(br 118
(k 5 14 0x9914246c13c9988d93e484518971a24545092d32c538244b2a362ac8a92d2cc484bf)
(br 94
(br 91
(k 8 22 0x4b57511b04696646c498a113a4555915921a4aade27206f4cc95ade51d3d0ab4842429b85a52b2da514a892926e28646d21554b99491494c4928214951828688312d3444849292b23618e509962ca54d3d53c4349c92729e54c6583fa563562729989cb3621abd849cc14ac65aea2c213d1ad394542552d12709153d1b055a7246c4ad7b0e6434244cb11b53d5957c4341969e90d2369999319113332cc994f14f48493a8622a236a7a5604a9a2558b314f66c8c9252724c43988358c15613c3f92a264bb05b1062f25cc118cb2ba2cc41b360d5a6e5ccab0a15745ccb3106e29310ab1661424e8991acac84189912d3449c9311965d92b54d2f01e42693a4882d932242242a292d27203746d152844546b11554c2847b09132cbf)
(k 8 20 0x2586585184853332c4b04b46c5552527c64c930fe0cb11b304a11461ad8f11b0a10cd2f0be2764ac12a9091532c32c7b24a07b2844a87f25a13224c910910e48a89d46cbf04889524265861ccb12546c2fc9d176305470fe5bc9783046591b24a25e4185097e6386589617e4e8bb63c46cb315628c2f84e13e284588bb1662fc2361422592234446cb129e1eca98ab0b12fccb08504b27d2525e04b1560968d92122a4f85889e1fc5092f28c20c6598207212c270cb29e494418bf24d590a31822143288d93a2fc599190e2254688ab1bc1962aa9692127c1e51512a2421943c89522a338908a12622cd1b1151c4137154a1304928598cb214c9))
(k 8 19 0x2aa4683690d09c8cb4348a9212dc4549f0e24a82c54528c49d1926211b27465a4a04e4812dc5d85113e22c9292a2c4518cb1224c44690a13a494aa82dc712143a9150b106f09d24c3b846d0d524b70a196e5f8b28a496248555149264968cb11b17618c1fc4f50d3240ba6492d10a0c2498bb554324999272c446c2c4648424b48a846d0d2de484968855545902907a4c94e21a2365b9664a982018cb994e14e658b33249511a0fe4bcc717e0a718253c428538c61e42693a2365f8cb07f2363241fc6489e4842c20d62152f1226488d81b8d63f93a0f65f92a5b85f87f2644bc4a9552c432c9f0ea5086384bcb71552ec518c71668a8539220a12dc5598209f28465a660a327497a5a266868435451822548d0c11d4d1))))
(br 141
(k 8 21 0x13249ca1025653933284cf30417a95aaa17a29d2f0154bd5847155514b17a2fc952f24cd370a899e50c2749794231c29d373244bc2862f4c716628c4dc9f1370ba18e4999e0bd2fca5a564c98a16e284274299310e2184678a31422fcbd05f99e13a9794e27c2721352dc9d29c99853860a66574bc89a8c29799206086157c9d1262be6486099e9282fc6099e49cc54346f8649da0b714f17e31c49cb713e48d25123184998608c70de978514c12a2574a7042a8a4bcaf89d3b45d42dd2714f31c53d2f0cb3b4304a72969ca1a4dcb128e17a19e1210c1565372b628e95a6626e9792717e6285faaa5245555d05ea669886f21a18325e5d48519628c478790852642c4a113a76812b3054926208a1d50d2743287110a2c47694e37d11)
(br 138
(k 7 21 0x13a4ca2232c938ab12118e2220554dc4dd2f0732dc50c31d2f32c3c9324e44e89ea665085082a8c52645b9331c4bd00fe5b93910a4c97a2044f53312e27c9504c99607f2644589718a9b87114f25e4a826e509321c42dc952fcc10950a12dca709b92f4f429d5513e27a5e8c508b31cc91da03592a27a5d96e25c3a89d13e31c7685998a688254bd37d23)
(br 153
(k 7 21 0xcb0a2996869621969585898a3442dc49c63812aa897a9789713e37d19053c9537c9b8a12c413a2ac658639425e85e96225c4dc9f11937d1109d29c4bc4bc5598232c5089714e16e5889f43414e929591252f45b88ca5e2848893d2624dc2ed0d13a0c14352725a13a639a209505589d2f52f29e4b4b712e27c2745e8a1116639921624345088f25a344ed0288b12a25641663d88f196a298e2749093931523)
(k 8 30 0x13aa8a4e5ccaa95f1274e444497955514b11920499622dc0e2a18792aa1a2162345511474949c8592d24a8a384fa4a478b71252fc0d15554b2868c97a24a02d8d150cb12544b8689562fe8c85894e65832cd110a29d3137c32c8c8b328a7682ba989652726f95128a49511142304648c521a31c0b71a25ea8613a9789798a3b4514558215451a25b84eaa20b712aa7871093142538389a260a1a14e10a4c8ed058a8a628539a221a60a221da5253949d23025e5889118225c5b8c719291825c2c54737c938c71da68842a62a194923296848c48d110ad8a719e888b72c49e8a349c6594b4dc15525a4a851cbd29e4c451ccb52c538ed12d17a3b59114613254c5b97e02aaa893124aa38a3a8a2dcbd1da29d232c64ed2f37c6793718a43493a560bf065ca79626fa862dcae8c75549b8c514e16618a4dcb115149c4e94f12a7683b4c54f4608ae9924c521))))))))
(br 72
(br 114
(k 1 0 0x0)
(br 110
(k 7 17 0x9ba222c425c5e8b12cd3317e17e9785ea4a26e2848b99612d26e45cbd1624953f0cb08f2cc5f828d3719645cbd51451c194b15442f49908f3442c45f9313644bc32c3b9174b49296a1392222729291616a2a22d4b310a2844aab62964443d8a313233c5a8b12ad27)
(br 108
(k 6 19 0xa65f86329a2acb70bf2be8b8a709931c1e4328b23252508f2841662ac4e88f13e9297a13a3a88d04ea2e1d44686b18e52c979a208eaa885)
(br 118
(k 7 20 0xdf1554ec32855242214a293902552325e6f91b11945c9096a44446c23c0b658996236888ca10a26832cb12550d0428ca5542a85886510a60c9692110d4bcb54c443490a7a1192d44ec952741965a89d8b119449c7913328c9e84d26448425e9d8934343d885065a1a23c42a364c432c96a3264832808264a724a88bad22642549d10d51488a4a11b32ca292d23238865897a1a28c8885aa325088b82ac9532c23d2f14631cd1)
(br 139
(br 94
(br 103
(k 6 13 0x12508555445892969125236aab164b49b835842aaa5b5bf254368938b325a16e4aa3210a49c959254f42cd3109324e0f217f20ca331c31c4a87b2dc53c93b4613323649ca35dca1)
(br 99
(k 5 12 0x991bc0fe608cb079104a113e10d46c8c92124e28c4c97e2141bc4e8a31ac2149c8b717c43525)
(k 8 22 0x8d92509311b30e3d8a31329c84aa422364942542390d24a24aac946938378589263985989925a0b2518ae0b2434a69312864f4ae81dd330851c4a30f213132d2f0a32fc4ccb31311669c8389324945541c50d09f89d0e28693709d164a392d1375541ccc92543453104a87259a3606f555210b50cb164a127c086a722a82a90a4c4ae81e97e5192124e494608be1421dc2545097e4bc1e4670d62362549092d0ea3884bd1b214608fe21a1bc6896d13d27213343446d492de4649eb724845d92a09d49c39846d0d12a465b917657490a8a16f099574592422ed550bb2625ac65898a722b24aca48bf25e256aa9310614dc51a3612a2852168c2d651ca68cb1a24645d91b2541648d95d51416a514a8a3624eaf9531734cc8ca1a0b298b1a2620b2ab24a92911b2fcbc92f27ad1a4a0bc9292a22ed550c24a84aa920b2a364aa4a4649888d8a320c2552f27a12a1fcb3214b7)))
(k 8 18 0x24aa2893853c951628d88d99624c25cab3043040e66596228c3089da7a13932c254c113918250a666486087107146c121154c1143464928468551c54509d93224c5585193e594d106f1020c94e43096e2ec2dcbf0b34b4348ab13e13e6892a0a12621dcb71562ec598bf0e22646513b0774b44993109524a4cd190ca5893a0539822fc6393a2c4464991963a84ac595332dc2851b18e24c5590a26229232c5092a1e43585382c49315632d0d1390b749c6592a0b2968b30950bf2dc434932842acd130462c5bd0d1a2928999320a79492625085093e978524aa96e0852dd431661424f92a1ac2dcbf1432c42925c4bf14219c428a496e8689946c2c4524162a49826444cccb2a24a829ccb25a2cc358679828c813e4a9629293109519668992484b5))
(k 8 20 0x19613b37c9792114349cb50da1624bc928df2741961a45b96a4b49e8a12fc4288d127324494508750e28882849889524a4e8b546c16e4dd1125a14707901baf2645372a21dd5516e4a95d13b15d5dc0e288a8e4bd191554c451c9794b1594dc5b9a26f82fc97a32938444659426391b19e5e85586384a8c727e5b9821562dc49c9516a64816e255271625459f2625e85e93e0de2c449c24e544b509d4949997a2c4304a70508478a12f49513f48c2d4bca5e12a2d4b118cb71234ec0de5e93e17a4bcd102c97a17a274831422cc53828c9d3242745b9a207b274b50a31ac1942d4c12c4c746c2dc8885e813a938cb18e5e8752d4bc95d0b729e928a70a716a17a6384a87b49c4f8b72c51b2fd0d))))))
(k 8 20 0x17e4bc509b222e6286c9622cc5b82b252d391e49791115631452c610da9995112f0b72545994b15612a5e8d911e494364cb2d44bc4bc9c8b31165a8ab0b32146c9250d9444364cb12c0950ea4bca14e423cd904fa9616c558d924a5a8aa0690b50e64c91116212f2d439942ad89705a96e4449995152c214ab1b293823c52cb112e3983f8478479261a420c952d4388972dc8883b4a12146ca5a28c17a4dc5589750ca692f2221c458805592aa196a40858a6e45d2d0558bd2d527111095162624bd0bd2d4a58a1a5a2ac65a7216a32cc509396a6884b9b22f8e5))))))
(br 82
(br 147
(br 114
(k 1 0 0x0)
(br 100
(br 99
(k 8 20 0x11e11e2c28ba5e28c8d911022e2796d30445a5e344518892924dc50d111431a229d1b4542f4454539494bc8b88b93f4b5191171234f53102ea5a236589312d44453508f0de09a09323c4587b42c5a84787126d2f12f50c16a4f55d1a29c897a2e27e0a72768b89b0f69788b8be2163784391e6085e81bcb31128b89b28c1bc59c07929c934bca59821822f81e4b529e3d85394907d21c8f04f15f17c3446f2b623ca346d0d02cd3b10e0978de9d90a31645a2e1ecad94b07d0e21cc1663da5e0f624c6f12e25a53a1612f0de8b897a166084483a88b0f621cb317a25e50c9b28c1828ba9e17f26eac94722e344a5897136304538a3a9e1362cc5e88928d1b11b1464bcad94b27a1ed3f02f4344a0abe2e89e9260baa584994685919030a2a2be8694f21c4bd1123d25)
(br 83
(k 8 19 0x4d10e22a2d88595621a11b23c3c8d91434552f4444bcb10124931b23e97513a0931f44e8691b24cc5912f23c1f436897ad23220afa2ecf91b1232364da5e1171bc1bc93216b3a222921b4951574f44bc4bc931340fc6943414367d3d26a4cca113904d494478495174bca1826a461a421ca112b464494bc9194442c4928a2a5e2848c92b2b28d8d94b44949989992f4351530404ed17434a1843517464c126246d2f1192624945d15d1174640834344bc6d24c48a5a2469a9625a812ac6a7e2a2a98b509e2ccd5)
(k 7 18 0xb31561361a20ec364951173146f08e28421a8d90602998226d171171bc1aa4a9561ed4f08b8d11363787506648c4994f1461ec2f00c4b127a12a26ca311131442a2e2f84943782fa1a28c0e22fa221624282152553d170f62ac3f0ab23c9714129e24c54d5d1b24cc06c06d9b3164ac3193b1172ec2548b0f611722ab79832ee22e2155f13655857d1754c12a37a8e0be9192e4384d854c872ac2549108757c1f8d916a42d2f)))
(br 93
(br 95
(k 6 15 0x50844460a8a5742653d26a06d48d153140a70b1a5a2689545c1eca104d494c10b686837860837a1a4ad110d218250a36117314234a125a4648a8a93b444445ced0b621a3d8a12c45a8dd)
(k 8 25 0x1e421a608731164ec8892d16a978dd18a2ac5888710a224598de50cab810a589da0a2a7e8b84d8b11bc3589510e17cc11b23749709900de2e84b5452562853d45c258332522461e463156868412b201f8b21950d21c4349e9da0e22863283ca1a9286c83653f0fc953045a94e1560be9181342cc8521caf92913210e1f8ab08890e2f8b51b248d2f35422e37420cc118a3546c92e57c4ed3f1664bc0d90da1b24aa7e1b25888725c3592f0fc1623649c8c145c9182c442906978790ba3746f11206f4bc5f1ec29e1228b81e4711234cc488a7897a2e1cc832246f08328420c950830bd09a0d23285e8e214e2c5251bc3589507128a509820f21bcb5097a4a4f4d90bd2460f221c428418f602594e8b86b0c66085e94210654a5e2c420cb51b21788c90d11521a5e8be29e59c9f9aa374b7))
(br 149
(br 91
(k 8 20 0x21a2be8b82ae8694545ca796d28e50417e215170d62ad254b445c4289922a8c84345fa2e45447a220bc8b28ba920a32fc55c871321569e89542c2d4869170870b22794209895628e2d525059a4aa091945c2fd4f06f232a282440d29c97f24a5f83f13117c55a2e9688ba222324793f08d9110b549450a2e5dd150830a1156ac93315713956445d4f27eaf88ba2216a59d532965dd0d1252822225f94f1312aeb38a0a7e8597a09e98b43416d2516a8b89ea2a2368c8a48ab9592222f89502f89a2241b46b16a0d621a0d69e8be0fca305f2541b417cb52c417ca705b16622ab4ace8b8106988be59c5988715325c2f086a2e4ccb18b50b52362844b13d5f03055922a1224a859d0d24a5885a90d13d1710d52d4f14f14f4541bd0d27a2f50b10d25a9f84184348a87d57d4b2ee2d24f42ac43a5a2545aa16479a215f494d9)
(br 141
(k 7 16 0x4b0a2a4a49843a6a5f8b38b488683eab2608991255049314657c59849499092a5a59c8a8b384b2be8698236624cc51431265197e169304768c525c59c4a89914616945410e5ea4a1828697ecda2e22219814559cc11da8b89915223c2b25396a52c5e8b318c57c8a93527e23d77)
(br 139
(k 8 18 0x5394510d24a598b53445e8969463142226289514e3b42f88525c222378378c506292e298a112a1594445152513d4349c96716a284a75fc07eaf8af92e2f9a704ecab25c4994608102cabe4b8be28cb389355cc12860ed18a928bd0628954945e9151594b44b4b121a28655d673054f0b0a4a4c48a84e5572326289891915228a6291516a4b45852528c4b4a896521a4544348a92518a51a2225a768b106910d28a076ab8c628439843496aae18aa080fd0d5a49316a2440ac0e61592655c5089750c25a5a433e49a8a1f90e1111223788306f06f1b4548951020be0b24e9574444b01625c1d94621a4950b304bf)
(k 7 15 0x4541465e8a74449c8c10a311152c5a8a727a2548c9562224388caee11121d472be43428c28d250e22141265f824ca31bc559821792825fa22132d38a08a70a74957f0c121c2055711104f55f434628bd22a608ab81266097eb48bd49411129d7932a2f45a82ca2d54730468a4a3652d05a982be86294516a3645ea821825191e04794e156ab8d9304518c525d0b))))
(br 156
(br 44
(br 110
(k 6 14 0x2b624a24a4293d2ac6c87913a1251564383450d4bc4a96e2765a8889621565189713b21a5f82ac4a9662c48b)
(br 106
(k 1 0 0x0)
(br 139
(k 8 22 0x2220c29264cc4d8d94f4364a298e504c10508b08609421f42acd119b20c53dc73465b8bf98e26d3d2f45382ac9e8489a257c9f91b2dc4d8b113f286608d918a13f0deba81350b2869e8cda9e276ac98e0c131c24d4316e254628b10d23649749416e5e93d17e2c53106c9622f45452d1464bc5f96a08d89891b28c3488d91228420c5d12a5f9251365e85e90a2ac388971620dc8f2644be8bf28c8898a04dae622d2f0be18e518639622544bc5888312a9688703c8be27a4babe306a796705892e21c6288312a3785088596a514ab8858a493a55d690afa1634aa4a5a3062849da225f98227a13a07eb49331451424f4b48c72a64cd5f2ae0de8893b304a70929512f428420cd113a8585eaa650c9984e87910a55855c6394542cb895f14546cc11620a8982858ab0a33442f54312f4ccb52dd0d)
(k 8 18 0x4d430660a76222306a493b2de28417e5bc5bb2a27ec397a9785389f96e1c4d14351b068a76a188d98a4dc16716f14f2b2ada5e86a366449b88da629693d10d49421a5a8ba89f937344ac85ea7a2b217a478a31314bc379352ccb7162058a1a5a8a9aae15f4345ba8a12f22ca990e28c5e98217a0a4a5e5a8a78508932d4b08a33050d0bd4f4bf055a1a4b8d9050a7a434c50c10af868a5e60a1a1824c8276af982538d90c52f42f53105ea7a9b857c10e60a7a2f50d13d524589311b24dd2d0308b11492f4948d108f2fcaca1a4dcb5185504146af85fcc117a2cc62a7a182588af88f5bd2531d0b05953d0c552498a165048d862cd14b4998b514e4d523))))
(br 58
(k 8 20 0x42a1a079434688b30428c53052525a8b8d90d125e5a8bd0c2a4a24a6085e8929824b50b0c117a50c91a7a07d3151126a0a13150d0c52225886096a5f84bd0d0b50a74950b1b23148f062a2e15931a498bd42c5a9410af8608c55d44b59111626cb7a2e1365193d2b60bf2b2bf9bf15927aaf85e8ac97eb786749318a12696b2285a4a0afa4a8593d4dc4f422e2f53d3152310b07d274afa6a444142645170a14b425e4f4d142c17a4796a2222d4b10793150d31c2f45046888f21ab397525e2c45a93d08b9414448697e25cdd)
(br 72
(k 8 24 0x4bc688a712d27a16e63829d0d27e12523c4c89e95f344b78a32b25049b98e6084792f2cd0b04d0930608c727a2f8954b43c885942868274949821ac98860a7a37a2e08b9422550d132204bf15209a194b12461628882fc3ca1a2249b93124a2c4b51252164bc42c45cd1a4a5f8d102ccb745c2628597e3442148f0c70de9288ba469e8478b503086f46cbf037a2e0f628cbf1e46548b85a97e2545cda51594952d4341ac2851b26256ca194926e8897a08f57cbf93f12a4f4d902648f22e599251622d42546f14622e2828883b0d65f85f92e6e8d5)
(k 8 19 0xd1a5e4c49289f8d12dc5145e8609492d49b896a625f8d942c4942d418c23d672dc4b8b397e868d946c23c9f84f2ce444c50871692dc4b9490a34945f9ba01a22d97a9f88b2ae858c5063494b38d926626d3d0d906c8fa27e5b85b8d69286c8a32926292f07112d4c41821e525314bf1ba055d0b2d42c54530455cc6a2212e1bc85085ad20c155ca988596ab9855cb162cb704fd0b2e24a4b195311626c5cc976942995710b4ec439462be99a1a0a31a225c928bf07117e4c4608a12f462a1626c62d334f517))))
(br 72
(br 184
(k 8 22 0x2dd190539563440bf12e60ae64653b0538b3a7625c4bcd13045f8524bc84e8ca0be268538e23444a8a13051716612f524508519a24445896e06911724c5097e16c3058f1665aa36868608a788b27610d3046f06f4fc30463a5e25e598d197e8b826a222a445cb50af8bf2368686b2c4479194940d386f574c115645c1e4b72222540de6092e4c42dcb317e14b13b0a712a8b97e4bcc11666151b11b0d61e49895925e5a84296286a4610a13f2fd251322a22369682fd3b49446d31434ba892aba0d146c928bf5142ba5b8c74f48897a3642ac21c46ca712d254b71421730872acb729622c3591e14e5a9aa12327645cc104288b9426084d126438438f22548c8a90518de254478bf94321c10e88a8e15624c8c89548c11e2544190e8d97a2965a8429252c4ed)
(k 8 21 0x890c70b31b250c988bd06f2dd2517e24a5a83448ca7625e2ad110c72f50d09562c316539168b820c38a4a02fd254b4b39572f45191229c164951311314b46095734450853829d2d24a14e0a74bc5faf228d5d2ca146a495130425d570a74445ea1a8586396505fa5e12e53a1a316929432329e80994bcb317e43859cbf166518973740969786085ea5ea9893088aa6c58d598b45c18245ab61822148c821487444588954eced0a112929c42c7b12e22c29c931522d44c9aa27a27a8b825e969112f4a294f42c10e4786b12a50c13b23ca7a165049f89325e216349a214e888b109691e31c5a97a11e2f4548b10ca4445a8892fc62d194942a65f88891e25e2924b445a4a4ec4b51122e5985f8de2864b9ba08f2f4688a92862c45a8c113b45ced51c2326894922e53c1bc5f94113f0bf2b26398217e8b84a96212a28cd14951b))
(br 163
(br 58
(k 8 24 0x1da5144452d2c253c3052926a52c4ec4f433e17a3e8b5152968b316234462a7616a3c85ab0e8b88ba8214145c9b2be0c521d4b12d16a62cdd4943b4a1a462224955b031c2825f97a92897142345170a28bf12a284c129c6288f2524d488a361da28c315250853741466e8ed4443b42ccdd16225c53a5a22e3154501ed3b4945e94b304494598d118a8da320a910e2d428cc10ae2220e21165e91110a11e269822c44f4d11661826298e04998e444a78a32ae608b10d22146e92e0fa16a478bf25e2cca74950b)
(k 7 19 0x514859172a23146c86e96a989611172dca78c12360a30ac8fa3442fcc50bf5e51b0a35cc314314a2957304c38dd1a29da2e34ea988b0a99464ecab945444ad93309b52c28a538b512e093304bf18f4ec45cbd06097e5ba1692860842d5711728c60858a8a22e39a4a53c97a7a0bd494494c513b06b27623d110f65f85f88f4bc494b514556c2fd1b0d12dc45c9784fc45d2d27a9d94b2b654cbf30519))
(k 8 18 0x5cd6126a4f45b886a324542d25f8b742cba98213b4644ed151174341bc4394622c10e26460a32a58b72b60bf2ae17e5ea7a29c5a8948a343404e5b90e85a5e0972a4428990bf57442cb512f0b52fcc10bd21626660a2a29653c989372325b886a7e05fa765189b04b8bf16ebc8bca1617e8686b5a428cc50868c529253c9755c4348596a14655c2dd2d4c44582c4ab9822dd8b45c6ca4a14e1829791515212d45c21a60a5e768dd09309b45c8a98a10e5e88b96e36511))))))))
(br 152
(br 114
(k 1 0 0x0)
(br 141
(br 136
(k 7 18 0x14612d123514bd2562eced0892fc5152f2722a4648b105ea722764e4cf89c899ace595450b3a8a5e52f0b12ce28a9789d5751717e1712f4ed4341064e452c9f17e3252d2ca2c5371170cf95f25e5484f992a298a3649a8df)
(br 81
(k 7 19 0x1392760d21fd2d136515172324bc7683095143416a868ed6344bd712f4214b104b49f28a2d408d2cc0fcb11964f89117c4da2e13e26e5998e25c04957145c86b3e2f9772dcd11aa10d4e4a289d0bd12642c4389d27c4e58d3140a9314968975149a8cfa1a2d63b55f27e25e5b8bf4ac42c12d4ec8693e0ae4d85488512e0dc8709f15213e2a44f67c27c9698e8b88b854a1a2d52f12f23cc9)
(br 70
(k 6 13 0x45c22e4393f3542ec830ed2d42443b52f3444f8c51b22b2314588c70cb18a3c847a9621a979920b14b4978c526a958bf)
(br 202
(k 8 20 0x10e4bc688d906392625c3649c8d521c910d925a278868f216e37c3b5174ac12510a5e90e1e46f8ed1a23649f05b9a21da25a5a93e244628d92c44349685a9da4645b821487354588a71b237cbb13718e18a3c93925609d1e44799204f9252f559296464a2935167434628ed0cb1266a8a2aea37c871412324d45d83096a2ae2f4ed06b344aa8d94bc3b49a87693a08b9964f89c98e868488d929c5b8df2c43508692503507c3897a21a4b434a8692d184a2a725c45d8b12fc55c2ec3b4791aa8b8ac92f2dc2b25e8bb1a2324628cb12626c6b0910f20f22f49f192638a7045c9ca6e5e803ea2e5ea5a4f89696e4d5670c7314a58a715125a7685b9aa3643152f21c06293e4b4d1192638a7086a5e4dcb72c46f89c84891913e28a42d250614344c9672e210d5952b12b1969f8df2f45d8b12fc4b)
(k 8 18 0xbb0bd2563245492f1764382728689c89b10e628b50e23b43ca2e1a23b48527c27d4b06b15521c34450992264c70d529c2e26386c90e0c931d372525886384b4cb1522743893718a264928bb45c9797e37c15d2f4688ae9da5a85e95224aba86aaa20bf2446f8ed1a22c52d12d1da37d2b0599da4b4538b110e2fc6a8df2ec6c84f8bd11721a5f89918a23c539251b23553902aa215174b46150d24a5e8b12e221a22e969a225a3b46f97617a1832fc2fd2514959d1727e4bd39139314544d509da4a45cd970461)))))
(br 111
(k 7 23 0x19617617a4889f0f225d4b15f565231464f497821c0bf4ac22ccb2724383b47925e4fa464ccbd0bd28e4ec559634dc2ae958ae25c5381ecbd1564acb705e96e4dcb18a713e5983b52f2ed110791ba5885f96a1852f5290bf1764e52509189c89cabec393f052d112ea4944b4a316439a8e29607618c911164bc9f963252bb843896a8eb382fd8728e5042ac5fa4617e9684394695822492a8e16e97857c9c97e4bd2b25a4fc572f45889714e858d5)
(br 108
(k 7 17 0x23c4bc1f46399216eaa89711e25e5d88327211208f31d0b1631922c6ac8b12728b8c527c0cb3245d96345c5cd2f282554a5a9e2e64dd3f49409f32c4c8bd45d3d0a3a229a88889118a25c5881648732c1626593e0bd55465a166e92b)
(br 150
(br 139
(br 106
(k 4 6 0xa884f47f05392237ade0aaa462ed3d57c4cd3f)
(br 136
(k 7 15 0x8729c65828c9f4944dc65ade054a7a29c4f46f13a31cc1a1a6481ed63276514564648b189f5150d07a2b28c9621662ce648b71763f80a64fb664645584f8de13e3f8122c2abe4944f49f26e26c870a283eade4649f0911bc3f89b28c0be9e89d31cbd05b966276438cb0b72c4dd04ecbd1c45b8b88a29192f47b0bd32c4e465a4617a4e83fa56272588bb2fc2f49d9592562ec2565ea7a2fced)
(k 8 19 0x1225997a20c4d93f1522ac4b8bf1392da0b6aea16d2a4bf6346388518d0b610e2ac9f92231c20caf9491fd391594dcbd13909c97a688a928cb70b72c43444e450885051a726896e5a84349f16a648ed0593743443442d8851925883255f1062d43784dd5f08d1069f9591366886892e1fc20c3e81ed6311a688688598d22f50b27c344ed28c17a5197e9285e427c3445084649f1c463a7ab582f90e0c9a56184712fc5597a0bb1754f45493e29cc909f2c42766c5570ab214dd1811a20e2548851ba644ac8bf2eace8ed0c916e192378c717e5a81225b89f18e4fcbd0b397a1e8c917e2c46657133a3662ac57c4f55730a59c9f8bf244694854342c4b54e41a2438689452c42c4519921a228d751530b71ba588d616212e51a1617a374bf494cb)))
(k 8 24 0x14148c458d62be439aa2a4688b51ba28e5e8a58a49aa99843a7610e9b8a39230af9aa5ac5e9530ed51c9b93b13e3454b2ea9284dc5328a344539624fc0b748c6b0c921c9989f2762c4174a727e868658889664dc244bd058a762cc5e94b27e4dc99a4a21a5b8c928c28a1da3245890e4f49ca2263812e274a0a7648c549ba29c5c4b517653c7693f2fc2444dc9f1474ec51da913b66c5d9552c632499a3211632c1554dc912be2ac5b8a94945ac52d2509f14b17e92a8e5e85fac62de13e2dd473442d69b9631a24193f0af8929372f4c70c74fd390ab35428e4dc6327628c538ab3250b05ea2225c9c90d2162dd2b))
(k 8 20 0xd528e29c4f93916e2b2928a58dd0ab9ba05957cb7192314539452e651d3926e48d11052d4729ea298e2965a8554d554494863a324ac6ac9c8911526dcce919119644142514cb68c5141e43fa728886889c88732c32d672dc1c4c70c70cb0324cb27c5151106525d3d13254820ca4a8a4e98a0c91912923f8a7162b386285751119f32c588b759c9f06497125665991071106488a713a176a880f22f96757c53a729e93f43409f28d672d416417a9ca22264dd05a943214ac821c852444c89d3b428a5453d35517))))))
(br 162
(br 114
(k 1 0 0x0)
(br 139
(br 108
(k 6 12 0x689374f45e86884fb021a25a491169444444c94944954905b89f494b504ca6e26e4f98a2526a82ed2f2ea3446a967142a08dd)
(br 141
(br 151
(k 8 26 0x1834dcbd0c9444a7859cc79962c2555811832d66045f44eaf21815f45ad5d17d2f45dc9da82aa82f4c50bd5844ea222c25f4bc9a217e0c52849f15229c5b8b55b53745422230539524554888b506ad1529257c2689d3045551116619f4444296206a5a88d1ad0852c4d129c28c689112f4162aa8af8fe5f8196444c90e64ec5a93e2f417a4f90e155454c161c21c1394ec5e85890ebf9af554304c90a726c4554f31c1422ec2754914660860a2232c5e96e1920f23249d1521345a8c1b420b5285150cb14e688b08c942c2e226ca7a9242c95982342bcad211127c5485497e6284fc60d615dcb495917719d5855f0bd18ab68bfb462aaab8235152f255d4f256a0a1a169455291110c108317927ca790a1825c4913260fe304bb0259825fc888a318e64a1a3264dcb50638bd554b69529682f258421d11434ba8b35541111fc99a1a61c9d97d2bebf92d0a14dc554d11154aced)
(br 172
(k 8 20 0x2542552d0c10c131c3048a92d57c5b8a917a25a1412f47127c21468c6397a304910bd18228c4896a0ceabe32696992588324a3abec784b44993b1623e88a97a584bf4941ad4544697d5549b896a9250828c27497494889393440f22844eac24544e468aaa17f4dcaf88d50450d490aab3e26c2f5371412c22c460abe32d2515511a8898a2663253f03ea4a4544dd1112526e38892912182628d13b4142cf85188a97a272629651e4a892d1412a25483c8c52742f4d88a92a24886485e9225a8324cb2c44e42f4a92ca2c51113b3b4444850a89624e44e5933450d)
(br 179
(k 8 20 0x608bd4dc2f52b16a2c417f4548890e234648b15846a81464fa6e1761964f90e2fc17e67d3751cab8c09154ec61413e4e5112c25e537276a194f04e93e9585f9472569498a02765e8b327c5ba2a518588d653cd10791690aaafa235372865843456d454555291aa4a8518951422ec95a5a27214e0a3224508d127c6343156d2551513b1824e42729b98a62c9497e12e9686f29e29e254a1933355490bb8bb99f17a32c53abe26cb296b4cc5b8d595f33e66c9f15f5545f87691506f12a28c3249f5fc4549709516c114438b0a225f90b4ec1ec08a93e2ddc757d3917e67c9da861922f54f16917a55cb596517e9585aca8a9e2dac796922228cbf86090e60c27d710a30c927cc7a762e25255f0aaa76524ab85da56292ce8a916a57cbf4b50d)
(br 186
(k 7 19 0x969431da3546043b4968b512225c9c9621e45d8a905894f4b44e8790fe29cc90c92542c45190e286344bd14116213a9c98a92811cbd25a3b44b4a4939345290488504712a21044b1424b450c730a9286b48a19465e8b111a5f911)
(br 193
(k 8 17 0x18a24a5b47686a1824949c8aa85f10e2ec9c82f9390c54ec9f12557d7f16e869291254b41a23253f1da314968bb2342ba9d8ae9963b45a9291422be4dd2d5a43142eced44410e4b93704a4c517cc709faaa21c3f96e51c3441a22585f2ca21c1c5494547689ba5a4a421c67cc51a22f5250ab93f67d0d27c0064b87b13f31c9b03149f1374948699767cc780e24fa2a13ea092d11525c2ee4f88718e584a90972829cafe9d9462721612854327e286bf8c115213b4e48897f09f08344457c50a729b98a0a14dcb50c74a4968a485da86176b095f27e31c244bd13e0fa5484896a246304c502225e8c162cb898750cb5a7215f3052d4341e41f4c102ed613046d13e182548b50712f448a4a11a0b5906165552721965da1a06a234c514218a4b454a225a4434b52c4bf)
(k 7 16 0x15f304b88892ca51c948a104f942106608b8a568a895895ae251d9310d16b4ac8889f28e554305a54b44ecc509297a2441f43a92b304a90950419822dc65952588494c104f96d285152d4434234cb10d2c4b688893a2d4bb))))))
(br 138
(br 96
(br 75
(k 7 13 0x2a616159c5f8751f421ced07d24a4ecae9495640ea9ba223242fc9d111192468b595f2822fc9292343453c2ecaaa8633ab0865a5649448d7d27229e574a89614dcaf89c85ed235544e9a511a3251113f192234869335253d)
(k 8 21 0x19641858c9d9065f8378468cb2224ecbf0ba3149f8950711e49e97604197e50450b6a544b787521c5ac9793713d292564554ac4a49792329c176419372c64acb71920bb2fc1da2a9064f42c250ca49631465fa561761489287e10eaf85fcb895f2ca60c9990b584a192f4dc648b084bca981f19d4f4a487e4455513d27432d7d165142af94329c2225f85f8bb50cb58c948c10658c552225bb3e17e08d2fcbb1061232ed0d050d3f2ec174750e253816488943074548fa25e4349bac617e234276a988d222419ad15560cac8a327a9284185388317e2a5552dc0b28682c8e26485d98aae8978aa89d9963a8648508978ea2e84d90e21a51892ab23145faba17e344628710ca26c5531c17e9e8a48cb43539))
(br 104
(k 7 19 0xc716f4ac0aa508b721c27cc914e05e93e50c9492b2722cc551322dc2865b9111ac53ace0a15ac5b827a561424393b09e8ed4446385e96e2a85e90d1b42dc4f8a718e658388851324e84ed2527227c5b96a9785089f14e4a81b48713a4f40da6599231c18a359322140da4a96e16ec192e2aa09b8cb324a086507a3b4550fa4f44ec9d16a2560aa9d89d96a32c3f27c3584f98e0aa0d69596e12610e5b8ab25ca3)
(k 8 21 0x1769f9964444444485855d50410e6588b2849f13212e1e40b23c8e2378155111fc2a427a2a82651125c978b8aba9d888a92272444a12fc0e211a25e5488932c224a327cc70992c21328892b15210631c1612dca1154b192b02a9251122a4cb0fa0791f44445512a2140fcb724a28c710de4fb3e2c2a083a8520832824e44ad5118e0a4710791068886390e2c24bc20d552c64ac1323fa7221ca11ac15407e0faaa93e4a45552567c4ec92ac60a167c92a564e4bf09ea222160790ba1c4cb16e4f888888aaa3a8a1ac616e5d9421634bd41038a2292aba5e825e2a84bd255751115d504a881969c9431c432d250d206f14655465a7a8892e08b12e6594207909f5c4b4a2260426e4baa214659d4127209626c9583c99622d2f07f284870bb2220e2504558b321a3c89d29c27c13e38a4a42815f2a471494a889290a434508a731cc90b095d0d62645d92b292434ac9392842ed25192544b5088961284ed)))
(br 153
(br 150
(k 6 12 0xd64285e8bf9714f4a3a2221a445b11115d451cc10913544fc88865992192589751ba12a6a95925c1223246b2760bd4f4549632de2aa5250d67d2f13d1ba30451c6e9aa2c4ac84490d4bcbb)
(br 110
(k 4 8 0x4a8b28974f53913e4eccf929)
(br 118
(k 4 8 0x2c22841e4c1252142589592ea0c15552f)
(br 90
(k 4 12 0x5384e4a71a21fc5b8bd0a327d2f2324a4ba959)
(br 106
(k 3 5 0x2aa9785da7a17688891)
(k 8 15 0xb706b544608574c923266c508bf9768892b0b08658b72855d12a345390d0aba584359511391528898e18e2c4548c113e13d27c4dc9583e8978f29e84d4e431cbd11a658549190bfa323245088d4f5110b108306525d111823684bc3f8830a30a34f49f4442d88c8991465e93a628aea5229c21c2f4688e220c1425b92a29c1921344e92e2ec5888515f31462cbd1bc13a214970bd2dc4f0871a2152628348bd28c1466289d32428cb1065992ae8b727c2862145e8a4ade6085e8c91221a24282f85d8de6083149f15d5c4c732c27c3459d2922f5390a196732c57c4f81ec8731d7f29209b1823455f13e538608c917b57c7f05daca614a8a32888b282f8873042f5390bd10a658af8d127288838891182254a90cb13e67cb12dd3d09f04f8a91426482aab5985324cb574244bd10a10a688429553362aa5198767c2ec58407253aaa50cb4863abeae855152608cf843aba5b8b185f10e3446b4bd0d))))))
(br 106
(k 4 7 0x598a39220972eca396b59c2eca3a7a2d62ed2f)
(br 136
(k 7 17 0x10e2fc2b2a38a393e9e85fa1a0895bc0d6304751222f883554bd041a324f5371571224f4b18a3b26182b78a38b71644184893e2ed2501f5714f4b389ea1a2c64352f0a9a5e359920c767c608bf1062444f8bb18151cb10658b793620cbd1120bd1968698e51c5f9251622a89e8c90bf13b0c154c58a7a8692e15549454860a7a7684b84b99227aaa94710d0fa2cc9f0871460bd5bc978a72ae31d3b16958c2cc589921ac85097304d1)
(br 146
(k 8 23 0xa91764340e629c37a8e434910164952322f5a1181039a32d09711f413632c2dc952326047d04f44f2326342698113a3e8b20fac197562c4ec1649527a2aa58c6f03e8ea2755904b99367c5d8fe06f1f4bf25ebc82689d434c10aa0e22244e8bb1962f45f8d601956f5541f44d8bb1c4c10aa8fa5498b166224ed04bcc1152cf85528e28cb51ba0e21f429e9585f98120c6485389da7e0fa5f94f51c51cc70bf0a40b2aa92e6084bcc18b50fd0d04f90a598659ba0de21c658dd16e3596217a152304a30b512eac86e9592fc97a820aaab25ad7b2562b22c6aa864aa61223593b051ab22542446b27a95ade12e4344fb260518b127626c95ade64c852ccd1)
(k 7 16 0x3593d4bc05f28c2a4bf0bb21c358ba98e28e6097a28e5389ea5e6589709e865946ab9da12f0fc32c730958cb16a2f43f25e5486b17615227e64cb7817ea993d6348593f55cc10c13441a2ce817c5f9962c4c128c9715707f25c6585516a28c5e8638d642a1a0e65acdd085141244ba8a10658aa8d64aca390a1ccd119f37460817e6096d1ba2b237485196ab97525cb7))))))))
(br 141
(br 111
(k 1 0 0x0)
(br 99
(k 8 21 0x92a6e17e508c52ae2be8594f1a22c417e3149a8a142d4721a085434589371323043884557f26a434a1146314a4a5e18a50c86a2222a16a8582ced095f2e610e2143c8b55fd0d1b222a5e84d8bf942136688ea07d13a5fd373145fc2f499a1a4a54f021d8326686a9297821d5949449488a8e50d390b124642cca886afe25eb8a7e25e296bb88714253ca191906588f17e86858a2225ea794323225cc10498d6688aaa5a0a3047afe8ca4a4fc9794f51c1a292a6e364246429251a2769220a34545092d1a217e868a715f53c5a8448f22aa4e4a796203e86f32cbd29e5b4a48a726e1425886896a978888274bd16242d2551c1414dca194f21a1d4439522742a471222284274d10588fa368504bd28e9298a159494d927c2c4428a326e454a592d10e0539821c45cd1515286886a6a21a688a7a5a1a25aa5e11528413c8a94b4344fd192f4a38209472ea26eaf88595923c9f94f494c9)
(br 95
(k 7 16 0x9284dd2316e8a90d21604eca7435674bc2e29792521a9589b82d4a11551425fc5193e10e9ca2a2449592d0b74344348a8ab83e9789ba225e82fe929354642f53f216a384c895895a2a10e9c84ca1627c27c4ca229b84f85725e232a392b1769f860d2514cc5)
(k 8 26 0x554182111554bd1228692925a4ad2f3b42ce0cb1522cc6293e245873b40f84f10d53ce787f57c4c90e29e13eaf91125c28c5892f11e21d57086a5e4ac4f897ab25d44344face254a708aa5e29c930508f217122a4aced21c222978fe25c518a74dc48c4fa7e1761bc9fa8e095827443896096588304b14444ad690c12d452465af2318c683e9122d4a78a32f50d2a2264949374bca180be688fa1a2182888cb09f2565ea5e0cb17a3052f065a5e4a44b53c444bb0d14fca494308697a594a496a8a92517746422250d1524a6c8a792551c18c59cbb25212a9f9aa5b897813e9b97a3545889718aaa88f2be25e9f86a94e25ea387519285814e6084b92255c3aa1a4b4182aaa6e4a44fd250972ed3b))))
(br 133
(k 8 19 0x24a32c28428c2652b2225e892a729b80dca887f4bd4f0a784ca569b98224a5a89c92b29c1ec6092e1829f86489792557c27cc50659254bcc589918a5248c98209625e29cc90593046285e95d27d3731c2c644492939137272a797a17a5542aa4ac832841e85ea724445745093e9796e2c605f92286848a325a85f8fa25c2f47512f27c9b89b8b53242142fc9729c5ac88a8e0a332451c51c9baf252464982276aa811e5e89b9122c4276a59666389714e2fc608d54442aa6e8d509d3043a83045b92f19d2c46aa8e88888b1ac0a4a13b3244bcb9a1a2dc6e83aa8e56d410bf4ad2d0aa89296e9b85ea564d4a48951113146e9b22ce0a12d22e6969232f453a1a5744b9470914944c93d162354df)
(br 145
(br 111
(k 3 4 0x13d19f4346e8d5)
(k 8 21 0x852224a46393709f26ea3852cc74644955509798a3045dae22223a89292f32432c538b70d198e2c2a5863a7ab885bcb72ec152978b314eaa892992868354970974346885385a98931e2cc458a72ae978bf0d525cbb12f1822dc88ae219f434c718d27a3b4508b12b63544a8d129ea38cf8ed19f18e25d0d0891a23b54727c196182978a38c13b4aba4a434a78b527e3a834697a4a33e8694f27e27e589929692b0a59495dc4bc8881d52f27aaa817a979961414bd250c54449f31c324970af8608c513d3245d31c3584f92e1e40c54f4599830ea6a4305552866390e5fd3713706489f31d2f10e538950b89554bc439495642f42d44f49788caba3b4304a9088a6e5eaaa3a89798a5f81265f9821969792513f26e4bcb5942344cb897b0e9585397615d04c86d2f4998a922232c539769783ea6e0ba638b5099a5e6896e8a89797d13a34a0c498e88949454928d517e9e8bd159574a393b2ae37539))
(k 8 29 0x9da5a119122a495f10a232658ac8318ab2be23c59a5e464688b112f296a09534b49da4a1712b25d44994b4949f86337260c5e93b17e31c9b92f51c2c535051d2d46529092a764f8a09b237c3a93915f09f060aaa638689062fc4a831cd1083304b8a4a2dc6293d4bc2653b1432ec27a97a7217627d3f18718e2ed331be8a8af8969412e24cd252ee20ca9821d2d51c9d8c70ea4d40bb21c1fc608ea968d118a176998598c11625388f0449b24cc5d8d12dc1125d8c51743b4264769226389295511e29c5b93320d2f0658bb18e2dc10e9b9063149ea5e4ec9993545417a4b45b97113d2ae524508d114e4b443abe4ec628a098e979352664f8a59152fc25e63a724646fa2222264814e979291be4ec52d534552b1570b72ae494609872ee9785ba7e25c8a8a723231c8893925637d0d))))))
(br 157
(br 139
(br 101
(br 114
(k 1 0 0x0)
(br 138
(k 8 19 0x3244aca314224a9f821c4a83e86d1062ee5cc710de5198a0648de5193d11b6345555d0aa5e8a109518a5d93e08da82574bd22225c12a6490e0f250ad217b1b49f94e08e25c3246d04a8832924f94629c399a22de4ac869671064dcc109f27a5ccbb9530a48b9a7a4449f67c59c9709f6bcc788d93d09f4bca9afe18a10e21a4f9924e56f27e9989b83c9924acb502f93e304b88688ae0bf94f554a19371752f0a714614e4f89e12f3046890e13e5d4a7821d7f4bc92a720d14bc5193304398a2f49f4f4c70dc98207a304c70c72ba17a2a8a961c46c4e4c12d40ea608978b52a23058726e0c131d1b5cc0b26392e12a2aa25abd841a36608bb67c272868bb4fcbf)
(br 141
(k 8 17 0x17e1821325f8b51f42b2608b23446296d494a88a7a9231e1465fa862ba4b4a4a7209f10a1bd2515531c508c52f427e9c88d2e217c2c42a4c90c91e41229c92a4f8648b51622aa60860a461822554129c18a4f95909f504b38830de4b431c9ca5e518a88bd17f2ce5cc9c89f4bc6290e2b23149709112e1575e4bb2722c28589c92d104244bd0b12a44e4b52fd0d025e63a722ec59ca715225c29d6f12f27c29caa9613241b4d14346293744425e25462aa2494ed)
(br 159
(k 6 17 0x3052f0bf0b695512e6488518e2e65e8bf0bf23260a1a091324a08464a714665c638bf30468a4a24a464b54b43054918a1626e94f)
(br 134
(k 7 21 0x8121cc155c5a8dd2fcb983689e31c1b597021c812fcb9afe3165384192e0bf13cce93918e29c4b8de2ba3745e93e17e978cb8c7087544acb4219f27c378a712e5cdb70b11395645a89e848ab2594ab84891927c5ab160b127a378a8ad655c6d15d0416852f5bc25c182b786094e4e4a89551bc638154bd1920a6ae9390c92c49f03255518a4f96129254c1925cc9f5745a89c8b529c1bc8c9821555ccc74bd33)
(k 8 16 0x9f315511823b4ae8b51551da2d46e8574594944f464860a4a3e8d28bf2fe9586e8972ba5084a85e86e9429e9af0c7182588a325e0c713e5b4688fa1425a8dd2eace813e6384fa225e8c107d29c4b8439da0566eaf2b782dea09711629e8d11ba2ae9593759c17e5e8ed05949431c4f8bf11c28c34447027aaa2aa575251ba344595d44445e94234219255d8b2ce34a5088c9252a28889e925216ba85446f05f4f4588d129e24a648ed5e44104f87567c4948714e1460da5d92b0bd27c4f12e24a638aa92b24a6dd5715c17a548b11223045d85d8b12fc2f5570d125c508b520d7b0a398d2f44b876aaa31c538b54cd2d0c5ade5fcb38a12564bc5f8dd2c224a3755529231539))))))
(br 96
(br 95
(k 8 23 0x15d013ac696b4e4b28975fc67d251552ed0d07d1c44e49509d4dc1060f62d8bb2c462cc70a8821c5b1264e4b120c3a8c71f41f45ecc683696224463a1a268106588931221bd0d037ac663c8583a8fa2692a0c712ace86d1523889c98333e06f64467d2b2e6179322ab99f59da50630041062d8722562ec6d16431a41a6e968216bfa1a4dc2443a92b0a8a1a9ca5a5a857413a21c5918e9c85a95d244a09232ca2a2b88bb434434950e2a48869612842ca8699f26e284a391124a31d190830c755c575251572ec50a7a2f631c5d9650830da31d250ea628509da10224a1468689f98a1bc4fd7716c1d42ec951060de9689306285a1bccf8c63f8bb92b2d45080b69c91b25e8693715d21a6284d22228446c979431024ac5093713a5a8434a352422251a7a2c8d08a127a1395545931d15)
(br 99
(k 7 16 0x15525e53c589434e4b1851a5a4645928e4dc0ea388651620ea4bca7136928979334f41bc4bc7114652421a53a4a2d42c4a18871462f8494a721a25c4387f1941fca107f2f4910a704994e9784896221a3c83f82f21c5184388a83c92697933053d0d21c7f14617c9f9361364bc26d2d09b4f4998a11f4c9)
(br 83
(k 8 17 0x9290e0fa54499a7a4649f84fc1fc21d1927e0e2588fa928565250b11f55511b59c4952f4b44f543022abc8aca360e92d11b5541f49786f0fea182c92f0594b4a18e292aba07d0b22755d25a16221440a32344b50b125e05a4a96728625a9e8969a21a84547f2ba27a5844f27e5089991527222a5742448112a3f8b3a9e4fc67c204ae82849fabaa0a6631a10a4089b3822decb89513f4cca7a5a27a205194bc53c959512720b23244f55d5bc2d65952d4fc4ad1924658826688a7a55c4cca79622fe9f94325c4e41495ad7f12d53caba5e12f2925bcabafeb383f89148d1b4341a225e9293d4b4ed)
(k 8 16 0x18a378f209b1bcb10d913c46c1945d1fc2ae968bda4a4553f0b3a1a4fc0fa2853f18d1fc4646f4b46c92a4b88da5e2d21da21a1423f8868591ec950318fe4fc5d1360f23785704f0de3b4b125c46d2f2ec2a426c1d4489421bc2443fa222361ec8886f4cc45488a863642555725c9789321c0fe4b8344971bc2793f1424bcab09b0fe1a288886a7e5183c84888328ca183c8499466288d92d1261ec5187d2c43241bc8318a4d84d8499062666290e0fe978318d92545f))))
(br 136
(br 114
(k 1 0 0x0)
(br 108
(k 4 8 0x27cbd2ba59c4956d1474f4628dd)
(br 110
(k 4 7 0x5585f8f62649127a2664e879)
(k 8 21 0x14943420c49429d2f10d5fc42992125344538910da24a6046490a14626ca910d2ec9f0574c72ae51c2b297859946cf93e25e31c37ade25e2de504a38aa89ba5e9e83d27c4f0a093e1bc871472fe298ab0a119733e4f8fe5e8c697e96827c6495d1522ec5f86896d2f52d2928d8464648970c72fc53a5a21a998b154425625a488968fe55cbd1762fc4c8d13b428c5f96d04f9195fc6492f1da5549b9526281574bc51a1a0c546cbf60ca38b692d5bc306aaa9207f574a99572a29992b4e44f45184289d27a689331551430a3266599924e4c704fa7a5d86495610654838838897aba4f84949f2923f8978524ac9b8508c71461a2978aa15528468a3607b4f41c5251a21f49c92b5bcbd0bb25c2a219f28d5513752425e5bd252a2ba83d8a325e6355927c11a5189d25c25c2a43893e2a25185049f2a254c54cc95bd3d314494a48aaa7a4ac0f628c9f1874ac16cbb1494e4c52fd15))))
(br 76
(k 6 17 0xd92722c25f93309b89298a4f483125102958751252ec5a83152527a638d907512e2f4d115527220c5d8bf29d151ba3b48c8e5)
(br 81
(k 8 21 0x12d3448a8ab11913d1224a86506910a46410c953241e4830612d41847d1022240834b48508508307d1bf67c852f45453f4541669289691512d236494b326623ade137286494408391262092b2d41265aa7225cd105dc71102418b52a408312f2d52d2924ccb693d085274d12c49f00d26889ba822f51527cab82f4ce93e5855105493e4ad3909f09f24a8d9194fc3446f11512e9998a10a434929390f63248583486d3144544e897af21e40ec9299225e9597a0ca1a23e96a25c7f1390b32144082f4b34b416697a660bd4351b07e2a4494b112e23624c1f85b314870bd067d153142452d634455b913725ebb830862a4ab08810792d4bf0c90454928de649660854349f09b2a44940d24f8a909f345150b61bc9998a2725f817c5498a2444d97a638e5)
(k 8 22 0x25cb110e648ed17a2d4c08ac8bd16f0a74fd2f16650c9e9a215d2c4d906d12f21c4b4411061669e896aba25a9f8a916a2c49112d0d12c46ca725840b318a5b41522eaaa4f8832e22ed1516d4e45a8b11b2286689611370ac9a29690a22a18a2f65f8a098e9c8a92464b4b89551222ec5889790a2725a8ce915292161554d092d10e504aca722924282444d8a1524ac98e5e84b4a888527c5252f09f142628971625c425a589a23884e52f29c64a1a10e12a141564b097a2d46c8d11ec0f62d46c93e5883d92e25a364a70bd0bd5044897e9284952d3b51b))))))
(br 111
(k 4 12 0x599253745a9392664ac949231492f48a8e5)
(br 99
(br 114
(k 1 0 0x0)
(br 133
(br 155
(k 7 15 0x1152ba16a6892d1b20a119d0aeaaa444c5504688a74542f453a5a1a25a8d927c0b54b4548c15fc9e8d92440f624a428ba09e8d8388f209690a52d252365885398217a519920c52fc5a95f17a13e2845a8d14b44953d12558547)
(k 8 19 0x8d82f5150504a897a296608d10a73251b2524b41829c92912e58a1a9f93d2220d14b4c385f84e40ca889392fe5191e2c45383a97e9694b18a6080fa5f982b98b2827c5fab22cd2d0a3554b08bfade58d192b69288689688c95b4949f27a1252964f49cb7e4348f0feab80fa29d2d46407d2f51918a0bd1668c88caaa28c5099215f324ba8ea8a9491151590b352d7f2c257cb18a5b0a5245555d2ae06f5bc8a82aaae3155b159365252720d113e0b5504c91552851512217a609630ae95f59c608ae9924942a82ab3e2b255464a36167555bb03aaba2ba64ab69686286097746cae9612929c8d291b27a2364544397f1854e5bf177272a583789358c46ccf94b17e30452c8f0dc6846293961d734352f))
(br 141
(k 8 22 0x4dc4bc519824fd151a23155526a1423652d1691191a29695d0b54d4888aa819d4bcc52929ba824cc5051913f4944cc92ae21bc538b51b20af9514bc9f94f24a50ca58ba68a2a4f827ebaa4a9c85e8a3817ea3a326093f166928d12ba4e4889222222c4ed15114b14b17a9696129210a6086892d1d42924889f57425a8a93359c584ae9592ce554504689962daaf86094e52434aa08b9aaa59d334e52f12f2a2ab84b41c4539333829c94912d5e52f0c12825849c9255554f05b04e850a2a2f57f16a16ac693e244ae8c10538f22fc2da3894924a518a109118ae08a09612b23164e8452aabf85245dc97afe4945916d394fd0d051ca5a4a152978bd4645094927e4e488849468946564a78555374bc46a2a24a9a89f92f25a2f58d0a12864e49696124aae84b460d394bcb2826c791554bc99a921494e5b505b17cab83c82d81f92627d2f29e53925434c9)
(k 7 21 0x13727a928c51a26c9350913b511092891a220a190e9194b3253709f5fc13721c688992fe29d2f0ba4f465aaa182174304c9068a4a4393513224a91a9e13e5f8a345405f86097a3b458a461123b450aaa4dd111a296a8e24a4b5191154fc17e96a1a21a246aa96319227ca3865d25444519154cc48d39))))
(br 138
(k 7 19 0x15d24a5e8624bd13d30427d1124aaa9631254ac72a6e09f46ca1939216a797e1bc47809a2044f56912b5dc9297e314648d121c5199f16a01b97eaa91927a4ac2d21ba162163f9251252d4608d11929b8d92669786092b2325ac3152525e9f842c59d1b22204ca1621c7f1262842ca5e32cbf0da5a4998d1192364a7)
(br 133
(k 6 19 0x5a5251822ba9a84953702b96a5d42ba166a3922505250852324f5670ab981495110b5181495373745549725628e25cb386f2822d4c11923452d12d4fc25a9f94e0a494e9f92b18a9c8d9)
(br 95
(k 7 16 0x18a494ae95515d4bc24a8c83b05aa326581cc4b8928c252c914442c51b17615515c4448715746c3f8c114e97855d113b52d12d12251c51d191769180ae608b546c2aa2da928c546d1917a4bc76a7e10e4444b9250a790e8d94727e48d3905a9da958e5)
(k 8 27 0x11105712e1eca7a5a12e5593f2524ac25c1464793f4b45593726630495a322369186285049293712e3045d8c909148d1113d4ac68a5a4d49484882cc9146c6092b4641f53929e364998e521c2ce4cc8711b1233046492e2d41224396312e968a59832ce9c92b4341551061a27690e52c8d9492728890d27e4cc958e525214b4dd2505d10d1324393d29e4ac9291b55c4cc8d93f2e23245d92b4652f1190658c1465470495474b460951296464999391ca1ca9192b444a7896a1a2aa8d93f0b11824e46c8c918a394971191da4349f91b11e61cbb9250ae978de0958e5444929392f4648c51660b32445aa363045d83050d25a3946491925c478a31fc4cc8c8548b116a4cd250a312e9c89b99618a4cc9a85544e90d12e6e93d13d4dc64a5a13a8c8611a28892325646c9f03449e8b144446c852567689909523c465231964e49a896a4a4dca7)))))))
(br 114
(k 1 0 0x0)
(br 79
(k 7 15 0x22211951c4711925c5b82d10e0bd52c5891625e94856d2f1691469488717e26645a1a32a22c5ea46067d2d27259d6b1b23d83b07b25abd85b9114949fa2e14723c4b5111b237c9b058a1a4448b8791b21224282f52d2a424455d172fc628b732c116123245250de17a5a85a92512a319414b421422c3ea2217a518cb1a2438b1a5225a2dd3f0b537d0b)
(br 72
(k 7 22 0x768ab9169691704453325e0bd51c4bc8742c4bd374b48b96613313910e42d112cc2cc8b13220c4488f2962547f1331bc21c4f4a58890e222e4944590e8886f0a0a924789513228cab11924a6884394f2ae50454c9ea2e12345ca584a916cf8438be3649f8a932c2ccdf0b30f2464b5029a5a17c6f88312610e518570872ccb112e12517a24a868c225e52d1109710b54c5a5670dc5bc6f29e12e26e464cb24a58d171172d4bf)
(k 8 20 0x11e4b421a96897a6e14210e4289d45cb70df32c2148b97a16e5a858844a2e9285a97e13d2926258b48c6c84443f8a30e2284928bd162142658bf4b423c4b84ba5a9c896a961969f8aa91927245c5896a1114e45a8f216a2ccdf13926a6c8ea24a25e9c93d28e4cc2669c93d24a555110a916a09e96e9ca6632c9286593d51c6ca2e0df0b725a999174344693d28e9484e8b517e8c8a38d924a37d0b12f14b12d42d4729e2329f9350d94446f9390b51be9485ba661be25d0d09696e2fc3788712659d1758c83))))))))
(br 147
(br 114
(k 1 0 0x0)
(br 72
(br 118
(br 136
(k 7 14 0x9d09d08f2ac468a3434104650bd12528a2750d1f409b6a50d2564dca19792c42f44e45d8ab5144c83293a9881cc3e982434a708f0a32c41d4ab14e4483a8929752145396546448c246b88229822150d2824848c94224a25a5048911a28424a5ea322eca9)
(k 8 19 0x20c8f31628d2d2ba5e84a9ba0a9494b114709b5644b52f0ca12d495572a257423c85162648174c92d42f42d45e92a1e4a58429622ea978a325625e324bb46c2ba42827697aa25a8a8aca4941265aa424ca323049c85d8990bd1923e8484991644e56701dcbc93629c7d29e3444f42c443a4a4b4592566085a9254c42ca4e4b397a2c4a312b284192bc93925259cb68a112d4c495a368b810a9281466889da7a2d4a75a43244f56916a4a89289548430529125224485231422ca988dd45c47a8617a1732b2a2a4a24ab495d2a21391bc3196a17a4e4588464479922d4a5a764942323d8e22b2bb84392f21418f214b110e5a49315108511ea2a4610a5cd1746c54c948a298e284b89460ee27a5e85ccbd4bc949170bd27ab285894b10e428b284ea5eb484d93d25291855aae276538514518b55c4a13050d))
(br 110
(k 7 19 0x464b30870b29621d4cf1b228442a222546884c825a43a4a5197a2d42f42164c917494bf09910e44468a5e16210a28ca689699e8c917022d192b652d5d2ea42c6c9512825149e88ca624c817a5182c52d495192b6a18275251122142b66794b14b2fc42aca88a8e10e1a215692851962868b512e2fc2c45ea2e11721c45c9297e23c9908524a5144a8ab16a56ccf2469c8d5)
(br 106
(k 8 19 0x23c5589e89783196e5091b29c21a9e92117c27a22c909532625096d33c1bd2511215629c9b15903ba1a4b44b52527a5b92a24a4c829d3d24a4cc5cd4f1125489889b0b74f426d2519e141224a91322b62a69b89ea9250860933434bd0948f213124d2108f1acb506092f42c6786b0f6142a584bca722c4c84c92e19e4d81dca111626cbd09299e26c8693f2a412a26cc117a2a45f035a4a14e5094921a1e4b558c07723c9884785b8f29f96757c21c52c330ae2d43189910d25427e9691129c2dc4395626d2f12f07711647a465d823d5925e0a124a4a8472861e54912d44425e9686f12f494094c129a2d50d07d48414e4392d1254853104790b68c3c843b1e2ec5583885d92ab3853c9296e9f92f4f4c9)
(br 134
(br 94
(k 8 16 0x1549891112546ca7812a3d8555f449a161265a89884c45f4e44c437a561ec21c3b97612a5f898898a4a27e28c8512a0bf5ccb5045d3d3422e64e9294e4a59111922a8518b529a594929a28582752f01ba2e5f8d10a2aa212aad8a31061f4688de112428af91759412a5455f0bf45c858410b892a2ed2f04793a3040ee18ca8ae24a8f25a8ac85fa2e60c3250b4951b2dc16a5d851459c5f8631665aae232468a360b32145f8714c48885da2e1ad2319525e24ab89a30aca4a5b823d7529617e5a85a9928585191616a2ca5b8c953c2fd7901c450a9e1f4bcae226c45a464cc4c43a8c1a363164ec8591b17e276a2a728b8a288da5e42c4bc8da4a3584d98b2161ec358bf58c16a418a117e17c47885154c7)
(br 100
(k 8 18 0x304b10de4442543792d1264bc50842c9506f05b24a284870ae8d91e0a12547d12d04d25e254c12625a83049506f2c48d8ce12e30471060a5e2ac98a2209d2044393112e24c8d9461462c48d29c10614c952ba114a98b314e49403612a9194e49412a92a16478d10d12342365388d88d2168b82364a94e25a12a858ab1492343ba2e13a8888613a255772963445f06511725422e858ee28a4946084aa5a444688d224a4b48d1bc13f4942688d4b423cb2a2224c508fa0ee0771548d84082ed1b5c52d2542089688d8c61061dd1729a58817c449624996a5b82cc538a127a608650ea0de1ecb512d2161bc17c9d2dc2d43489d0de21c5081bd1b2dc388750f69783c829c6f2743aa2227e2846883b8a714226c6893a51859446c2ea8a4e8871114943a87d23cc7)
(br 90
(k 7 15 0xa745c591143e94d24c5758f10b08592653afa10b29d230495732ba8588112f14b05f171134b125ed68c78f24fd1b04fca693a8d84b49f962859294e4b70538de16ea592f27e1e41bc1dcb70bf0de4a43c9262855d07758c02d2fa41962b98550bf1acc71a20588de6095609d3045f8ab10212a858c70d61d48f)
(k 8 21 0x1768bb0a4a45592b4b44f4969291294bcb9aea27a4bc9f8bb11b1bd452dc8d11e14e1170a292b17619d172dc5392a574b110b09745d250950a746c0812fc9548c29a2742752d09548d1b0a70be55cbb2dc771712c61624e4b8a8a16e92a220c749452429226a4a8885f88d93f1a22ecb718e16e918ee468328538928b21c419549274bf8551254e46904ac2462994e3792a4bc5d88b83d853c5151746c4090b0971ecb11764a83e96634419c8d94e5b8c71364284947d0e228c02506a929621c49d1a226c5392605b91a29d172acc10538b28952fc47891a6617e3e89790a28a4696e13a498429a2508a9))))
(br 139
(k 8 21 0x5983c83e896a62588952325b81623e9191662bab394e28408250d250a1464b73044640428fa1758b644ba9592622cc4d86b0f228697a4a2245098e2861623e85b9314b42cca191914333cb38a130545092a325241f5430d2284bf0b70b392a968793446145fc59d2f222182a4a321822dc97af208944497ada53c5244296514533c9f89f96a9883051911b2dc9513134425e4387b05f2562fd4505f5943448509596e37850c2fd3925ea29321395148c83592a678608b731c3a89c8790951a29589ca7e2ac9d9469e84bd792864c42248b2161792648d8cf9462369897e1464a83d9363445d8ab0bf12a438a78274559762f29587d1bc4c4428be2fc6396e04c9625f92f2cc58c0fa2cd3b09b50d8114328e268a3a7e4c4458254a3a422dc9eb1628e24cac8bf46c1745f93942c254519213241161b84d4accf494bd)
(br 136
(k 6 15 0xc707505488a448ab23c178638de928929211f409d16e2c4518b325692a16614cf15d52410b28e1ac58a4a2163e88b26644816e33d25116448990a325e3e9334c491a8a10b16231ca5844a8e928552fc50919)
(br 94
(k 8 19 0x16e1472762fc678978b719e2fcb509fb061929d8bf0b28aeab2c08aca5a16ec18b88a1b025fa8e16e565694951b01824c4a089933cbfa3617d4b0a4a4aac8a32ce24a5fa8a8c92106148517f27e2fd434643a92129e5d4ab94d27249467a7a05f2dc16e9e8479a24a82dd3d1a22648daca16e12a6896a0851412553d1312d4cf0b527a6382544c9472462bab68ae80791c58b574508fa29e988954e4bc84aaea19e192a78c755d3d0992baa494111b2d5450a909d2dc1c4991460990e25f82acb718247a9610e4284c96209091e46c438932242de4793a264588a30988a3af2ae9ab11a5f98e0be2562148f0890fa638b11640f25b85b91e4a88d8b32620c91c45d0954e44e44d0b205f8f6116324a58b316a47afa44810ab88b318e296a98c91322e98f1f416ac081ccc71662548f2dc22c63ac64accf16f12a4bcd14950b)
(k 7 18 0xbf02558b304324b30790cf1562dc950d64784997e06318231c16c8f1f45f83d11abca4a4a457423d2d0a74ec254cf0992765f8ac96d2ce654baa5e8c8494c711933c27e8c87711e5b91228e216a494209296e12642a1623c97a6208f4b429d2f18e1d49d8978b7095252a6a165144b435956688378bf13216c478774842fd23))))))))
(br 67
(br 100
(br 118
(k 6 15 0x28a1524c51b14529a4f497850a6a13a2a4553042c45e8a71569c850a9611e31d1910a51c434609694941d52116923617a49413aa288b1421d44b86e086ad24b5456043198231517)
(br 106
(k 6 10 0x548b72965fc5bc7b2be0da3651b15f2ec54c478a1899aa6c78565532ceb78b7966242274af83f0bea79561562a45b84b166121494292b99534cc96a9614e59cbb0909561b45d85b56d2f)
(br 98
(k 5 10 0x10a0711bd111424b87b29e23c24a518928fa45c1f54f0b305b096518a68d92f)
(br 94
(k 7 20 0x419150950c2454ad87d2dd6724a05c31c2dc4d8ab45d7f17f0fc2399702a47b46c22e2781f42251713d1b2dc27a2368692513cc10a110a4bc1f07ea781342a47d45c9d88ba5e16e918be22c28c28cab3441768b88b15616e518418a31761c43e8b346c4d8de0ac93a4c46f09284aa2a8d93d06f434b723c232ac87d07d09591e65cc14944946107d4dccf)
(k 8 18 0x9e897a320ba5349791e22e9286091b31c338712221ec23c5594614e368608a72342a485071133304518c725c11e8d86f08da924949d27a34459850a2e11e88829d2322ea183789d0c24296e0de49457ca71666784a93322a3046888b0950952dc6094e4444d428460a2a0a929c284c12542be9d85489518267893494494c711524aaea36179154284236608509522ec5596e4a8254b70ba19436a2a05b2ae4bc5596e31d250a94442a4969468b8549151d42362c4c11162462466094e2ac4444d47d1562eca583e82594e11e12a3794f18cc78a7a5629e63a36142524638774cc4cc5583b94e52c5324a5b816cb71623049799e24a162494c711625e445331ec31c5392b28c514254a496e4ec8c91111a16e92868892919534a30c712e2dd150c71d429c29cb70ea1824a84b4c145428d25175172750d)))))
(br 93
(k 8 23 0x2864c4275111661660fd2d2ce224d516e4548d8868ab45c0bcd116224a6c84c82a68b923264ac90d0b7274a38ab25412a2a42f1563888b1122cc4d97a0ee05e96e8a85ea1a9186a9664ac264b38b30bd2a51b0b73648f0a195128a22259cbd4bcc5051460a2e8a91b11b0188611ac2464e92b23cbd106242538214bd22a29cd12dc6c8b118a37811a68a2e2ac4c8d90993149705b91b57c2668698f0d53641e4c5166978d12a64ec0c65e8a918a918b117c06909d48d4504ea328898a1dc9a83ba5a0692224849a98a92818a4ea224649e86d11a255151b25f8dd)
(br 156
(br 106
(k 1 0 0x0)
(br 110
(k 6 11 0x2ccd121a2842c42baab96e4e8445690d12dc2f492a1a3c89288b96e2654511709b20ca90b313b2225e8b728c4f455cb748c2c4d9)
(br 118
(k 7 15 0x46c314608b193123641a2e15228a4b5254ec2761365e9690b146c49897afa33c83434458588a325e61c9b92324246d5b15609d2f4428d10b12fc6282ac9d0c521a31cb1145444c10c10992c44794e156445210538c743429d3146c5917722e95860805254a2246c4a885314444bd08143475)
(br 108
(k 3 5 0x1325f93d18327aaf92f)
(br 94
(k 8 20 0x13124292851d0b4f427628e8584bd0b12a9e91b0989064ac0c6338a942d45264bf15f17e50c988ab2563455912f27a305230bf24a968a08a1a2e57468a2207b1461bc608a28fa22c565252666389795f1564ac2fd1b30e56c858d14450d0c707d17e859231420ce4c9112663448f14f0d113d2625144b15f2628692506f0b612a514bf46c6248d8a306c0d160450a563587b0954bc57c4945912a2a44282f8ce0851642f89e55a2e27a91892ab64840fa45c68a7a12a2150d04191e92886ade12a0aa4c97e858224a89732864ad0d266264a08d1444b705ba1610b2dcaca4a18e4c892a8224ca383c8de22c88892a424cccf)
(k 8 19 0x588a121a3c88512a1621d4909462742565f94f14225ca90b124c47a1614613d28a164bf26442863a1a1622844e8a927624c5f92e8b81525f85498e56ca4a8a10a86a220de2649293b2660b6a0892892a1a51c4e8d21429089310d444cf0a324a5598a2dc18a1a26388693a2150b0564a11262ac4dc9942c688a710b2dd45266126908a28c51a28882ca524792fa4a53d256534a08164b70ca9452dc951452ad0d45c17e21a6798a4cc90a6a26a3452d086a1615714631cc507727517023d0d274998752423486393321496a4a26e45c5253d48cc1))))))
(br 106
(k 1 0 0x0)
(br 149
(br 118
(k 6 15 0x29c50a424ec2d862aa24b41823144b16269cc788b28c484ab444999450bd4544b4888a79822c5171772323151b)
(k 8 20 0x26626622e9685a517494254ac8be4849e97a5b8af94f146628a796205ea2a8d88a88f494264264a2860a321b48aa2e23cc51690a493d1614946352d2f42ca2e17a8c8b12dc908b488aa2e8897e11b254a70418a784aa2e2586b11a0b209624d1b2ee54cb105f2acc12761560c50f24b51706e2363193b3046f15f23c55c0890b42c88509a0f22246f2dccba2e23c459772765ea1a0434c1494bd1462cc5097914e0f2304bb8a715228cbca2a24aa085e49914656430454a4a26a5154131429c929626785b85e8c111a28c4e90d0ab314274a71bc1464b83048d0832545896e2f9a226e28a4841252a51110a2226099e19e508609461164989292127a444b11562ae17e3383f1464b98a4b414e1824b52533c55a1a09314551c60885146445252f455c5190d17a8b859c5d4bf26214123ca29314f4505212f430447860a4a53d0d1625b85b89513d2f46289d3450b))
(br 163
(br 58
(k 7 22 0x8c8919521212c51103ea4a8585891a11a29e8b90b304498678b337446429e1b8bf09a1e407b2a4bf1161bc4989d1822144d8a325ecb88591e3452510b17e9e8cf1ba5e8a70548d118a285112ba1825156d0c15249e94f2b6464ed)
(k 8 25 0x284889252fd210509da608d910a45c1252228597a2548c85f8c53b4a90444632fc688d9182478548bf0892c4dd0ed14b2f4cd8c12764648594624c0992f50b2225984f492a1637497023d11276142909da6782cd2525a4648b96e19e18a8c8bf46c02d9625f854a22234478931211524b8a114624a45c2368c92f2c4c73146c816522e4f43994f314a925e3044786308ca36638931b2344589324e92d07b13222e22e548514c52528d88d1261b4968732fc4a88591b27446c8c98228446c9786f26c5183468597e3646091b13a24a638d112a2848f2f4678a712505b5252f2a5852d594ec62d7514217a8c9492ca315113362763169289518a2fc99a2e768549172360c245d2d0cf28c508952dc83))
(k 7 16 0x1da4d9834bcbd04d952274990c527a09916d2522a26d3b0d656c33c538969ba25e5ea1614619e6e8bd1ec42c3448b9154948c8952b65b84f52536412d435810cf17a3b4790b70d668885a9656c4345f8f60a14349b23227612526ced0f616e2f50b09b62d17085a1a2f49b91918a949821174bc0969d8a31262423045196522a4d9da1ac3d8b709718a8598b11714e31c5b93126eaf8608ed18e2dc5e8dd33c29c4d87756d11)))))))
(br 149
(k 1 0 0x0)
(br 93
(k 6 21 0x4bc5a84b87694e9084ca461ac25cb126c570be23c08d0712c4444c10714b49b18a29ced0c13243047724608d9626084d9da2649709d16a5e8850242609362649e84d96a768c912e48c5391e378630f62ac5f8b7)
(br 77
(br 100
(br 103
(k 7 15 0xb49452322821424dc5044fcc14951529e1f450ca71da07b4bc4a8769820a71a45e8a10de518b14351b0c14cc4292111b25e0752f45086910a3060a749465d0d4ed3f04288314e50c988950d2b98f25185891512125a4a88d10a266768a304d0375149e93f13f454c5826a4a5e88692f1628d98222a1825e88a8bd28c768e28b81ed2f12f18a46c4d14617a0f64e88b0dc28d2111e1e511)
(k 8 21 0x4ec929152d409e1dc7927a19c9d86aa42558951211da4b91b28e0ce918b114616a0de348a12220de314a306f12e28c770c12ac42a2e1562582a48f18a0f211e908511a25a8c117a2545891724c0de1171a54647d0f248c9a8308ae89da36194a49621a44aa1a0ee5588b2d44cc174b51022ad1504351b01f44d4bc90a2e3793a21a7698213a2a44bcb53540cd8d20b566d2d45c49445d0d4ec888d51bca329c1624b8a281753323c598b10dc35488a421246c8a316a3d891891a7a4548882d48689e0ed2f4508a916a8d85a85e1262383d8868869264648a9332f4af87548c16c2363d8a10868f64552323c2387e0f625848cb51e453a5e30209a4985d1a217c9f8ae11e2d4464c11da9089e92113b3362152f45c2f44347b28cc7))
(br 156
(k 8 21 0x3548f10d24c1ac3c9561aa4b8869234ec2c51b0264b53b453cc517a8b84c8bd12623c7710d04b5173044291b1da5a8d529c09e17c40817c4944f2225e8d918a2d43c8811ecc71620c10f28d8a705a89e3d83f0ce17c9305e8d11821f4ed132378162869da24c770c11113149708ba1a284494428c12425e8589ba28a2c4c52b66790611114207945cc533c3b82ac8898a4b8d11da35433c90845c3145f2a43710a10a9f84d252344338678de13a4797a3641164786a946344908b122e5a86a94e17a1e418a8b93d07d434a913a25e5a9231b2344444ed31c750990b333c2f49288113222e9091b30458898a2212526631ca29823450d15611718a609211bc338770558514c52c42c490a4a8b9231b231c970bd1322ac5991e17a5a813a8b84ea1a608cf29c274588a724224a0b14cd0d1a2608c708f2625a9da35459)
(k 8 18 0x8519e1bc1528c915264444498cf12e16a8a91930417a679461ec4341a29787689a1a41a4990bd182888c51bc3049313f1dc4b89d8f602857f4ecbd31c29c25a494a3304a78a692529e29d2f12d4c409a5e9da678494908f64458b45c52c34454852d1130423cb53b48d86292e24c48466c9e82d462c3f17f1ed3b0cf66ca985ab4e92a2e1211ec5389718e314af82c43c94667a220f61bc5a94b14e24c4b8ce17a66c5389314231c13ccf18a56d2f0c711929d1b20c22e5e83b88f31c6c8dd0dd0c533c9716a29c31c5a890a32768eaa38ab)))
(k 8 18 0xa925a5b93b464a488c8b51462dcada4a1252fc5ba1612e2fc97a1a16e8882a44b420cb512e3489d2fc678b1097a32518b308c8fa3a83aa8617e8b8598b118a2145e8d94454714b30616e22d0b1114ec7315627627626a889621465a88691e135444bf1da17e16650488a7648c991aa1112fc918969172469d8348d65e8b7097a1a19caf8b30b127a4dccf0979595a49ba222fc91ab627a10a0fa2a4b516e56c4cd2f4344bc691321460fa5889910a1a4ada4a0cf2c46ca221312dd232ad39)))))))
(br 152
(br 114
(k 1 0 0x0)
(br 72
(br 106
(k 8 16 0x1426786309d0e226cbd0a15c419e9b9251ac174678678e226c5e84a16a2f44d8660ba284cb0388c22d4328969452842d551105210bb8592822347110a26c868892ec4845b92f0508b74848899e0d64846595214f48433c6f912236b883e8678d63092f1210d64e97a11e2dc4b976a586786784196e29c5d0b75b42f4cb25e19e3583595610d2dcaa8ab28e6c48b96325e5da7a13a16a358ba88595f27eae9510538e21bd2d4f417c9fa364bcc904492623442c4e96e22c0b74dc9788f18452c8b1be5089912e11b25e5094e10a29c4b8990be4bccb05313a29cc915f2161be09353d2154c9789093345c6488b2ac23c459170b717c978df2ec87)
(br 108
(k 6 16 0x7109f0612229782dd4b16231cb197e216a793f4941124f89296e5142dcbf45c6e97a22e3748d00565b91223c3897a4e88b8aa9ba2a865)
(br 110
(k 7 21 0x16502982e8aa2ad550bf27a2c42ac4f4444b11545552532c554a32f41962a9421464e82ccb11952d0652a408b5551124646432a960b59629696a4bca885588ba2204c90a8894b4cc28d0d05889d4ec8ba4a1325a852d114dc9789988748d391551332149784e8bd0ed2149c8969524bd25097464464b52a2a381629290d10d2aa51a5a4644c92f272a282d51924a4bd3f08c85d2d419691947276859390b125e51cab93313227459865444df)
(br 118
(k 8 24 0x4ad3d1464dcaa8449be0979be48cb509da5e13295a4227e4296525a8c8ab9231f4928b58aa9be9982d4968871468c921284264514aa91925648448c9796a6f8651234cc92962266648b5a1a0499368c81323b89ca761964d9262aa1bc832c43d84290e23c4b810a464cb1125892927c4bcbb15528c4846f88729c4ec48d111461629782c48527c9696613b25a4e4b518e2ec9293a06352f5144293b0856151112f4644e50d11959413e1623ba32434b5139494bd04996a25e8888510e5081154510a2d49c8a733c1391ed0d12f2144788d3251b133236688162888a11a28d9652ae2ac16725e9c89caaa5e8ab2ba2aa4444689d132588aa1551a2274554b40774e4551566485e864a6617a9685ea5e2645085d91b34419229c7d2c48509c966444648ca08d2b28d8969464bd2514524a908448a11212644292d2d517)
(br 94
(br 133
(k 8 18 0xbf45c49453d552325f46486394b51c2f85f96e23c4e4a38710a5a8e9293e14f224cf48436a27452d791472c5212a2154429394bc2724ecbf302276c199f29629664a6e272324a281469c96727d1709da5e594a897e8689e857d392d53f05bc90a4a4f85f28210e47847abe12512c15252d252722961aa6e154a097e2762dc5f8a310e678b5a7e3442fc3664f8c717e33ca32321fc2145b8bf27ea285f91929a10aa293f16f27e2f9391566589da368b89c92516227e1fc6399623c4eccf2360cb2fd372d52d1412aa17d5544e8185551345b50d2ea2de688aa14752d251251252dca39672ee0ba5086a10e1e4b10891250f4aa90a0a12dc19c830ae2a6a389099616e868a3a4a2464ec772d4df)
(br 139
(k 8 17 0x54c4e4850555394841e96f1762425749c88a5249b88551410e28ccb08720c5d4c70b30a295508517c27c6f18e2588cb6e65817cb720d3d19e5249ba660a317e2c460d554e4594250b12bab79291763242c43085cd6511b5546491211abc86587d51c32c3e8c928e2683c8b991a38a4214642810a12658a3648ca996360ca3979252a2a4a16e2aaa382dcbf12117e2c52525e21a6589792151443490a9a8d85d10d214998992d42fca68a68bf09f09f21c8514731ccb0a90b12151b0688c716e1569c84fa36428cf17e5185148517610a2a8bf4442c4164611760f43f8d109f0fa2248511106f2dc4445f2ac215190bb059112428d1175115455541521426597e17e2322ac5d9752dc4dd1b1ec2fd3910a5a834463ab218e0e22245590e4f86b0891561dc4396209f5bcbc84f95631ca307f18e1043897e0fa28c27d210fe31c28ec997e5e5450ab912514cf4952d)
(k 7 20 0x554428a103baaa8c9912b2ab84493957cdf13326e5a854c5b85f8aa2221a95910a6f96516aa3822555484a78a098e06795f5c4b28689924e53727e514a7a364f408528a464df18e2d49091b48d2f055d1132a5d49795f37c464852ca514a791b27e4f467a560b8abe05f2d499aae6f94f2924b416a21d2f05aa7e5fa3625e42965016a9ca5e324b2a3622cb193331d0d0969374446f92f19e48525)))
(k 8 19 0x5445f93f19e9591928a1a21393245a98e37c9b8bf19e8d9210bf19e9680f225e9096a2344c86f8cf27437d0d42c5fa4a2ae1be494a2a1a51c8591b2723249b842c9991b28a6881e4df2668696a4b45fa464441e419614f4acb893f2365b92f21408a9e9922ac92829c4ccb732428a28c639925951b2740f29796a868bf12d16e90a2e28a07d1ac3296a54809689a194b72224fd251468b92f1210a703e995434448852dd1b13e22e6784488c87d2165b822c7d1ec45c9ca1a0de434cb4b4b509b274b1))))))
(br 149
(k 1 0 0x0)
(br 93
(k 7 21 0x6711946d6712f29c9f87712e48c4385e87690d1ba29d3327e4942152d05893218a9091146c11b2649f11b3b492a5e0b50aa588991523245e8c510a1192d47727e1675145485ea5a4bc588790b13b43149797d2324b5211ba4f86492e0f24844289910e1b45494e65a2e12d4f4ac88f1434841753f14f46ca5854a5e2d4919aa1da354df26c5b8bf)
(br 77
(br 100
(k 8 18 0x12f04290d4ec51a3625c284518a71622a4870b512f2f44b8b115229d2304653727e1da2352f46c5198e08f48c9b93b2324bc9f8a721a5586393f28e18e9793d14e32c9f0d51562f453a220bd21a494538ed46c4dd1110a6784951b0ab3b49693d0548bd05098a4b4315251624e99e0d2274b50c5214494870bd09297a4e98e10a4b9461da16a5192525a1672149790d11a1e511242338139484790e64b4b11562144f4979212f425e19c349521bcc51460de464b50ab25c09e4482e8792c45495111a4f4a732c2cc4448d851a5a5e8550921e4868e20872a45392f35517)
(br 79
(k 8 20 0x88824a88a5a6e86ea420da8d876a5e1626c88c9522365a89089092d48c8d87926a344c70d90aa88d31d210c721c23663a321745898a25e2d496a1a16a5384655524a0992a48897a29c468ed0f2678444599ba4b49489d96a4849293321a6f84444cccb2a41844446584e4aa8a1a8a65a425498a1968688d0f214d10e29d3d0f24285e90d3444cced1113740731b4bd0a288c9965e9522148693913934476a5a2425a92f015662996306aa8ed25a375210a944442a4a1552a42f45883e8872a410a30254a8a53488861554c50bd23428a484a090d1022c4c56343c8978aaa8a5a8978793440e2484bd10a968a292d2422d4ed1251da2c57146d17)
(k 8 23 0x12110e4cd170a91b28889692e16a53823d2322e53cc7093092a422786f14e2d4d519d1b231d2f0b137c019ccb45c888f228c4989d04481bc8919c3b8851468b96a768a905a9da274a71b237c32c5a9ba1326381f52f12662818e8d8ce4dca385a8428ce18e5489d45c0a931d0d23c4f42d4638ce9188da4213a214338a9444bd0969da23c48d3712522e23c6727e1ba978971be5587699e35539054a2e22e16324a8b99e5e8b514f27e3b46798e37c09a9da8c8a958c88a5e12114f2a4bd25e32c539aa28e21c4b89299e44445d333148d8224ed21a1ba3b41dcb52c4538a918e36446c4f458a2e4844cc8d98e3441fd3f05a8ed46d2f12f061484cf2f46a81529093f2be8b85ea362d4c54e413f29e5e952021d4524262a369788d1a23644bcb512f3b42d4b11111a24b87694e0a145c6299e16a6e8df13d19e4bcd555483)))
(k 8 21 0x1250b79522868b8df2664bc94a8e0972c451c4c8b113a418a59b28890d2461330bd554508992ea1332dc364bd21459483444a28a916a16e214132be9113642155509d22222c2f48513299a2e1be9785a8850ce918435590a315f4ccb111719c275231322fd254e450c658df46425a1b2aaa2213b45ccb28a4cc2ccdf2864fc2a52521a1b22645b9110b117e2dc65aca56c9d82dd17554a5842a5a10a8684c92d2d428d254e44e44d4df24a2a45a95128a4fd2f06faaa28e9283caba2aa6c94521a5449fa164a44e455c5ba5a4bc6f88d21a918888df0d28c8688bf088965274518bf1564b4650770ca5888897a2842dc28e85a4a4bc9c8cb132548d90690df13d1469993a0fa5092d15621c2accb1392f42f4d910b16e5490a10a4b46caaa0f613b37d0b1561be21637cb10df1a44b0d92fc3652f0b714b1dc5f054a320f2869465a827aa59b24fc548cb16221c928a316a574c55c49f))))))
(br 149
(k 1 0 0x0)
(br 157
(br 77
(br 139
(br 114
(k 1 0 0x0)
(br 141
(br 118
(k 7 17 0x928a916a1622d45744b891305550ea1622f429aaaa9e2143885ea4a1625645996121a2d4979670a88b519e86aaa608969129c88694209d2c4d1025d25554444a11a29b84bcb98b5304645390ce2249b92d2421622a45e8b32ea9285a92a25a388851a264819626488aaa37837a4a4b4bb)
(br 134
(k 7 19 0x1221124a83d90e0951848527c5184299e304bd2e225c53820c1bc912543c8670ea2ec5548d13e58819e524bd4e45d92312e29c9d1550c225e638a309f33c4a8bb12e29ca905893e29cb50b694514e2d49f0f231c518b112e68825ea08b999e2c433ca08f212e328589a22d53924662828c2742e83792a6094e25e1461c5730c155428c951625649699e32e5bca78a321c28c670608de444970aa9732ce3785aa5e658659150b1254628b527cc9)
(k 8 20 0x5fd8317f25e2c46596d0972a49c9492462ed1127e61ca0811127cac96f0de438a309533cbd16a2aa19e518a18b3a924a95932455429e5349f09f254aea865bc9f8c715933c3c8a193928cc5169222544444515413142baaaaf25c52f0872866a4519395b453c29a2f52f1469b89d18e25cd14542da25c3fa6e9084f8d112a27415cb54b4304599750950910bb2549f10a45460ca90b13043041bc911925185490e2aa19e5198e5e8608679832f4bc87d274454d108a93e28a3044684f8a91763b96219227c4e8f20fa5187f18e5a85384fd830ae93e50d471762ccbd2f290851cc70be2c42c40eaaaa7210a6499e2ec504308d116212a8a84696a2149f31525)))
(br 144
(k 8 24 0x4ea4a0514c12549fa4a6488a9650f628c448992d458859ac22841f52d2321435143f8c929e2f228a1762ba3eb3e166888ab0c1ac69793e192166ae8fe63c51c4ca9e2f251c8a87118e1fc608a34fd25165166192638b52ce50d61143125264950a38c915d5a5252824b4b096733c0bda8a658c91821fc3d89914630ea3a7a53c9793f2840cb27c9785512f21c50ccf2a451cbb464bd032c535190cb2464449f8a6a3251d4527c4e95213e3f8a3aba18e9c850ccb2ec24a9f88d17650c9b8659924b8b9a9e0b695d29a4944a8ab32c4088d16a29a2f4468b52649f0f24fc5ed4f1432ec6485592e8a82a21968c8e1ae62f69b9332a467d1135e53c9f1151fc4b8b69761e53d12f2825344b94713749449428d4144428eb5a7a09f2a5192722726099e6286589297916653c5d83e8b259cb09822d458c65a322c250897a66768dd)
(br 138
(br 100
(k 7 19 0xd10154712f44e8794440574a11fc2549d10a5e99e21c3c8a90cf5bc5a8aa87f29c4ccb788513a17cc71a219e4353f28c09e10d27432946234cf10a19e9e8790434cf28c5d8a91664a84a90e2aa1c419e51a1a4f4c716a1674349e92514510e4e87109d1a4a73042f413e21d0d0a156497a660a927c214bd12aa282ac6092a2a4a715928659cb50868d10ea21ca728ccb)
(k 8 20 0x4a8c710e58c8689714e3441115345044f511174a91111fc444ab11a1e44a93e2744bc146ac8ba444152508d11590851544dd5d22218ab184295d4942c6555112652f0978d127a5542147b444ac8cb21c4a93e12513225e5093e12a6084bc88aaa4dc929466797a18e07f11112f32c929524f87914616427e519822ac4b98a2544eae21522f43787f009eb197a8882f49f1264ca5e13213e13e5e8ab2de0fe59a2209f31ccb21c21a979330fe608791462545389719c1824b52514234427c444cf3125e96725e12a18a5195915202a982b99411425e8539a286a720928d1444494638a121c1424f8891a21dc284870de6597a2541112ca67aaa4e4a314e17a2a4428952ac4c8ea02151108532c9297a2820fe4298a24a314508da1e4132629524f8c112e5d850c2649f21a1a253a5e28cb5))
(br 159
(k 7 18 0x2aa2eab08a30539969786889f18e17515519231ca3316505252f428d390cf10a27c5d8951333250d0b115525431d19146091324a708d25c29c868a12d4cb4b44c810d1475fd2514267a5a2ec2c42aab9a5a4b824c67933254a715517a595390605254b49c96a60810d3044b96292a9e23232cc512d37412e1960c15cd4d5d427d2f434575411ba56549)
(br 153
(k 8 23 0x12f44451a5a3046397a0a2a22bf9492ba02a923444b492d5fcbd0a10fa6348883d8e231c2f84f98a32425e9690e25c378a732c33cc10bd2753d1515349c82746f09d0e22922ba97982648469a2192628339562f4638418a48c904a906c89821622aa5cd2f4e430459cc50832f43049514911c59daf14e5199e1491c4428a727c5bc21c10a5ea5e2c43249527c0fcc10c93145bd8f18e25ccb43418296807e64a5e48c2c58b0c159c2a9734344c89f2d42aa28a1625ad673042cec098529a2c2d79734bc1422a5550ea3d8950cb4f4918b990a86969232030a32aa93d2644652d3b4444dd)
(br 189
(k 7 14 0x4342549e8c1015d550c15e5595fc25cb14940fe929462ba1911da92971554b38a121aba85182f47d304304ed1ba4e54d0608588c74f44386f0d10ce10e8c93e5e86788caaa304689462fe4dc9d15927a3044b89d14692813d1b487122bf8a1176768589ba8882d4b12ce5d42de254bd14153c4ba4a10e2d4ed0ed1762846384649f5ac4a9254f4344a321a374cb)
(k 8 17 0x951f4869451252143dab21624645d9822d63448ca9a13e8884aace04fad65e8c11114353d0548c716a3050d1674f432c3050d2c43749792521abc85fc9e8b112f255252cc4f45e9461ba46492832cac99214e5886589ca4a4458d15d5c50d16b28c2b142ba84f85accf02127cbd0a317a46812a5e89714e1fc853444e4dd1193b428cb510d53c3b53702f49121a658dd0e23445a84bc7d1a24283e90d10d2c4c1146928821473b45889525e5c45a8659ba17a17a5888d12a2d49793e1ba868da0c912f29c1395545556730420c7b33c4fa1a5fc0a7304b546430433cb797f5e45990d1114bc06e222aaa4a1c444ae61824a8a12ce1736042224293e8c97a18216651d2518e2ce4b9a209527cb78b52ce24a6782ba678ae1c4688954bc4ea6e08c8bb21409e92982978953b563))))))))
(br 141
(br 111
(k 1 0 0x0)
(br 99
(k 8 21 0x25a06116a495153242b292828c5c4b2a4292a8e13f4951529e1554552f12f137464998b52424e4a389ba9e08725e8a93328ea296d2c25082ce5651521ca3a925e8264a497a888d91153443244c8cf4d42d4439550f228c9f8aa80ba8a93e5353729e5252f05e8494bd1a22d49f464a7a8e0752643e9250b225e4dd1533c4953931429a52d670b555433d772be24a9b94f272344ed00a9304ed1666490e2444f85487914e2d4292494cf1a229c5a94b53d5909d12616a688c50649522d4ed0c916a5e899a7217a182768554ed3243b4609663146884f96ab989987b2da27c9694915d25abc8b6a2aa7a5e0f21265a86299e2f53f04382e8fa5e8c5192494538d128d0d)
(k 8 22 0x5541772f41dabb88688f53cc921c13d970bd15c29ec38a78a79924f8bdb2e15c5dc548ea4fd5533c0a12824645ac992f49a8574a093e53c1f4c93142f5251da678b54dc2ee4387720c0aa4d4a69190a9086a2260aaa2cc1847510a43ace1672d40a916a8c88559ca786f32e648ce18a4fc3149f99220c3144348892d22a4845189f98a648676a433d8d0649524b4324ed5fc3b5711a20833b4c10872cc97011a9fa1a2be7699219c3048326e2d44f94e11959c264494aa9da9b90d11e1924b86794e21a5a89b93e488a7829a27c8690e2c460977242a78570ee678670ed29c2be8694f10d33c51983242cb861d0d1422e64f9492fe29d2f1970fe1dc8a97717a9f88892f12a345a70bd22209624c53992224688b316ab3a722ee5d81322441dcc1494998438e26bc9ba3250c5095d2920c1464465452ea574c529e29d47)))
(k 8 28 0xc70c71b25fd411a2244608b1494b094d28626e304b5923484998324908c131c999394bc18748ca6a6e3045d8a7156324bf93325e658a31be05aa6625458a5a266a894319628c4f8a888737c4b497a962cec38c109f5144b97709f09f264768bd2c6304418c918e9b8588dd1923045e89f28e908c51211252866393748c4b42b97726631c97a7e2464cca71254551904392128e6392312e0ab13d2963049b843ac61b8bb3b4b589710a27d2d26a0874b44b837966544a59ba2864d539024a6397a59c908b126aa392f4cc4bc91a2a1411254ccc731431ca71ca2661da3452f1ca6fa2216237c5e83a8a39223b4aa89f464608c92524844953318a454cf0a318e08f4f4888cb12f1ec4bd4b27228c9f8cb8c91464f49715633d3313e1960870b532d3329e2ec4f94348c9c83053313e58d2f19e28c31d3f59cc397714e4550d)))
(br 114
(k 1 0 0x0)
(br 156
(k 6 17 0xb68284b5282b3a5a2ba4389692e61c2fd17434a79612b616208732d1718328d252922aa2145e94307d4d4ad94925e88923)
(br 163
(k 7 16 0x143027cdf2c52518a2f45f8b3152544888d9266058aaa5ac7d2164cc7693d29e0b1464df0a30889464f84895225c4e8588a92cc244b504f9222cc27ca916a1065897e92a5a04b8f610e428589962d44a8ab84ea225fa5a1252154527e50c4c93345c37d29)
(br 170
(k 7 21 0x4288589b962928a14b44354529a2aea59492a250ca093d055d2512e9688517a2844c9872a25046894b44427a56ca8a6e09121d2537c4353f1372169a82d5254cc42d2912548c1cc4448502acbd4444b4b127e4887916a26517)
(k 8 21 0xb137c24a96aae8c85592e156918a1a1a2aec384948545c4346f98726aa892f13724653ca490d25ea585f842a4a2f4a88c54446c88890d1114953305aa1a59ca595b29e5249e98726e42c137575573125ccc389692e92923009a5a55c344974644353311115d32c4b89945c6c86f92514b1beb984dcad94f55d5d07948c5450d12e091495111114cc196ae91116a265171b24fae20df30e8c86faae53c8b862a4a9f832c12ecb937494b3a5a26e9788ca5226413a12258a6e4bc5089296a4d41b52d2526f93312d1812de5752509d1423446788321446492a6a25a658c544455c2fc1a4b689155c5d5671671964944b90696a1a0969252c43ca222ba9989517e5149f94345d63))))))
(br 114
(k 1 0 0x0)
(br 156
(k 8 23 0x12e99935196c893f28221d0d2ea5645f82a6b78670ee21c4bb6e69c4355718359c2be5ad8350c2b260cc69712d68692f2a6cb8ed2ca5452d27a51c9b821c4dcbd15626e0ea6f96f4b44c8b592f4f4a49435542966faca4ccba8d502750d16297a6a16b4dcbf4440d260448a663546585d54312d434c194f1965882557521c92838a6e2c20a2ad65ba86554968a9a1a53c5c52519613a43ab20915ac2a424488966222588c58bd56412e27458ad65ba6632cb6a7a18d32cbd93d2d655c55ace16e06e6583daae5f8b38ab2c62cec197b3651718125e25c9991718152c2555b16d5545b48ba865949b93d24a5152908916216e1fc5087711e9989686590e2fc4792210e2845888f17e3a85bcb395728621d172ba3385753327c2ca4b4b71622fc65b6a37d23)
(br 163
(k 8 23 0x22237ca2a4a0bd05993a2a42e218454922604448b12f4a0a164cd2504885197a858a90b154ca085ac929623544289b45c54c951426594b28605e9836cc5994b0b598b6cd3d14ca18508a9883244658d51b2275711370b14959d12513a1229b9172fc2cc69444122589170d250ca58952d52d27e10b0b1a16b897a26c99824a5e8d927c13eb5a6637c58c87444444c509f2d45bcb19572fc42c12296a222fca293f32c37d5b2969789984e9665b48593f18a3645a8a928a9a80b124cb2a6e162928cf2926f86f9963145f8bd1662a49a8308349222d217e23c5e4cb286604a289f244a8848a225e85199e354244244bf2d42745a9811964084449f03d2f4b31110b54942d49a854a4a5185a9be1229f85651145c37d452c52d46428c2d4df24a4cd29)
(br 170
(k 8 20 0x1a213624a4f91710d4a4b50a18b4a4a125222229065897112a162c084a8c221416642842a2e22e8890b2846a84098110b27c4282150d284b54b44942d50d15345c284851aa04496905532cb10d2368d51428884945896a4dc949232b245d331d42c48b82f69b923494604c89232f45093d058a4a2f4ba8a7ace868b5842a4a25d1710b14b097495372ce24aae9171172851106b27a6aa5a48816296a1a17a8893f54455c5994529228c6594b15615626e27ca59622552d1062dc9f891a1650c9984b4b71968682a24085b9422c52d1224dcb50b116a1065ba4a6f85f8d10d150cd9)
(br 177
(k 8 20 0x10d4a44e8a5a322a4928d90b51462a412a8584a887464b709296e588bf05096e27a4643eace15d09e858ce21ca5a5e21aa7a5a0b144533111149162514a7835a7e4a56b0b74cd171750b725e8894519642c8c83e83da5e4cc928a5a1622c558b112f444438439960e61dcb337c8b855d250511021062042047d1291a45496a1c42c4bf0b115216aa897a8c83496650450837c7725e2cc5f8a495719c4ba1a0b74944593745c28c2f4b10812cc5091704297a43a2210a26e368d92ae2a45b9969693e09722233c59a660589be6584c96626e9788712e2a45ea3242c2d51717e0fe28c58827ca955c2cc970cf45c32cbf08b9330a14dc4dd6716650c2c4970843fb022660b14453721a42c8b8549aa1b8588284b312e8884e99e26e5f945152222428b51344dc679171aa25d3f4b491)
(k 8 21 0x87123514599be524a793516e544a6886a8226e9e9252b624a2dcb39512324dd0b2221be4953325e45c65c6f96b28242c9785e9111be5b8a1a4a26e4455729e2ae65ca592f16e998998ab10e0df52d0b4342169285ea9e5b4a193d48c4bc8585350b2dc434cb137444a48278de10e6face2465ac55d3345d2d1231114945492928a0ca0cb494b10b12542c4bd10a12a214a1058a1650c8696a16a28a929292464cca90a105faca4ea229684349281dc7355c3496a246658928a5a321a28696e25e8885892e07b48cb337c25aab89929a50c88a2e36416216688a6621a918ae96a4dc5151727e1be2c48b92f1662a45e9374645f81dc1d4bf0d225c9f12a166254cf10a2ac6c84b9422ca5d4a289b91915d26e88a4a254b397a137494b109791e5a8a98588a9a4a3595d0aba4a435a10a4a464fd170bd216418d932c22c928b53552d24571))))))))))))))))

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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H1_R1_H4_R1.H1 := by
  intro c p hlo hhi w0 w1 w2 w3 hr hb hs h3 h16
  have h1 : 106 ≤ p := hlo
  have h2 : p ≤ 106 := hhi
  have hc : p = 105 + 1 := by omega
  subst hc
  exact one_case (by decide) closed105 (fact_or (redAt hr) (redAt w3)) (fact_or (fact_or (fact_or (blueAt hb) (blueAt w0)) (blueAt w1)) (blueAt w2)) hs h3 h16

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H1_R1_H4_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H1_R1_H4_R1.H1 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H1_R1_H4_R1_H1.result
