import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R2.H4.R1.H4.R1.H1.R1.H1`: the innermost unequal reflection pair
is p = 106, the pairs inside p are folded, and 1 more cell(s) are fixed.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
The reflection step (`foldM`) reverses every lane.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H1_R1_H1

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
theorem closed105 : ClosedState 106 238 ((Nat.lor (Nat.shiftLeft 1 105) (Nat.shiftLeft 1 107)), (Nat.shiftLeft 1 132)) :=
(br 117
(br 118
(k 1 0 0x0)
(br 98
(br 115
(k 5 13 0x2b415a40a56304a70b218c3b92f24e1bc3e8558a718232c8b)
(br 100
(k 7 14 0x9289283d89349c4391644c8d8a784e85192618c1f49691b2ac4bd2b136928a512125644c44ccb22c53cb125446c5688b20426c589470f62bc558b2a4e378a892f25625e262a495a262718a88ad15e4ec4b5474941c697a2646d17)
(br 85
(k 7 14 0x2d67192913d21a3c93517212a1b52724292815c25c5391e2bd0d2428d84348f44c8b84a892a5e55c4594f27a24a9388b93546c38d1312323653d0d07d12725e92897b4622c8f28c2d68695727a50c1e52509c87713c5252528655c9da9e1164948f10d1251dd1b13f44c44c24d174bcad)
(k 8 18 0x7e3e8af94e9584ec6f53c26d4313918e9e99612431c530cb0de8684aa2e196338498a703355124ca3a2e44cc109b1210a7434930f622e8995a10d14e49c90abe4ac2787f15e53ca094609da2a4848ba5e22e868919c61260c62e41fc4588f24ca304795128e21c96a4649c104718a724c7114f2a22bc4da2e928918379171a44385b04bc8f28e29d2322e57a2611715e518a392922e9282a2478634944a92110245c86a463d891837a5644d4308ba561ec89809b45c7b11ea882bc7b48c53a1a8d812621d2d4ac08d4ac2e52d13622c8b9261a52512b5cc4084e46f12548ca088122e50d3b09d8931a44a88110e276272a88f248cb48b9434c107d0c71ec1244b45b14e0634acaf45c4bc930c713629c498790252bd0d2b4a5))))
(br 113
(k 8 23 0x51a564d4ab92328a4542ca07e1ec9793a929551175349a94526213a4bd211464c88b8a32c49e829c5e49f94545c8a90a10a3e88d27a24a4c95614627e2aca48a54951301dc8548d432e49c81474948aa5a5c892aca5cc868a78a70b12343689f046a4a29c952ba2f659c3b93a14f2e51705c93a4ca4624a5284a829c852e44c85c87722a5449d05c95e4684294a8996e23c2262e52f2ba50c2de53c24d2313627c5193918e4285c9232941569192d27631c3da5e1561569fa26928b10a32cc4c425a4e84285ad9b2752313f59489a4a24a13e9692f2b652ca19651bcb713912f14692a5605b89f8b72552318e26c48c9f494518891165745292b23cc9)
(br 138
(k 7 20 0x45c4448b12b18e9784f12b222318951661668d87b2860a731c53c0f23e8214a725e574469120de5c99614e8885989f28c2924f824d2329cad02b49da925991106731c97a2e958a4a82588ab1174c44848996e0af2742b4a49112362242b4b91110a689f23a569461895251b12d2544452f45c1468ba6295845a861169e865ad644cc914f0a518e4a853d2b22c2e4a78ab1bc53c22cb94d453c6391115a4f8468c75ac27a5891b29ce9)
(br 148
(k 7 21 0x1231324bd5d13d5e4a786d2c52b2924c429c264b13a4950959622265985398e468748b12742dc58a8225644c8b1491d252814b24c9ca562fca7935222194a549419b494658ca12d2641bc9d1252dc9512f1d4908c71662264ac3f8b322c2bca512b13231c5789294a22c9092724c589921432365b81965388b5d488a9211298814aae86d126329712924d44ac8b494cd)
(br 88
(br 158
(k 7 16 0xa790a29e448a08b70ea5c8a793a11b1d217286a821b4610b911124637aba13946c9501652b1d24f9231922e448cc70ab93f4355d10d10a31d130852564a84ad4724e2225349c93e53cb31f413e9f8198ab92729a4e4a991d14746c57c7927c499234ac4b4a28cb0b74442ad3926a55c55d132562d69391d0b71534ac558aba3653c5143ea465257943408d2dc9a87d11b444b325648c498a32e414f48cc73a4a7)
(br 161
(k 4 12 0x2561234ac608439322b45b87b1564a895902a38e9)
(br 116
(k 4 9 0x91831c7d524a0891a8e49c9584a93223a4355b)
(br 168
(k 8 19 0xb711728c659112e62fd491610c713e0da3244b4b32728b88144448c968a75244bccb2b429e52453d792d656c5b95314e59d1b03da929f95f1494d48e8a78af88da9e15a304a7a7e2bca70b722237a462a616b4444f9572f253c8927666434a4e1492dc2bca31612b45252d12616112d5e4893045b4334569672c657ca99652ea26d49127292c482b5275145fd4126a31296a228b8086a991b2d62aca7a4e0fa9d837aba29ea0893a6a0a496ea7a5a16e89844ca50c127c3e83f95315a0be9d9662a627c4091124e14e4993b33416644ca5234444c70af0d21f49545c2dc4ed5d27e29c659412ae44d1d4e50d)
(k 8 16 0xa48a4a7e91845c952e4a091b2aa0a693927c4aa2e93849c6ccb931d2f1171174448e8524b0a724751b2cc0854b440a364fc909572ba44427c978a722e2042499a09946c608a294955c3042bccb2be196939452924d49796d11ab092a28228a4b45254f45c1f4504968b219a0c24eca78f2b689309222253c5391211146d17141112b483e85b4cd22e889324f81fd170b692123a44dc11170749f324ad090a5e12a2de4999629c1bc53a2245c45d1b146292444b32e52b)))))
(k 8 24 0x528428b2ad61fc4997254c0ab4943e85ba2624e528449174b4b92cc2cc6d10214a90829e5c87d294c704e94f4949f09ca4a4748992a24a27e5c8b34ac0b727e2794323648c898888fe5c92b12627cad01e46514a2e5250fa224494ad0b95242ccab0b716144c3f89312527c448cb22c4854304b4a4a2e5b92104490a3049f12632c918994c42b52b33457846c8e92515e22ca4a562d25245ba6a2cc909ce26a7488691b10e4d409ca1a22485304ae94926a5b8869222349589a89aa4a1e416e92a9205c47d494c92b4868609d201f48e8c14949f1461bcc911a29c5fa560b25993a065a4e55c4494127244449d2d27646c14e3785388b2624e54f02f91a0fe8d82d92d2ee4ea7e08a4ed492cc0ad1156525491829c88966255351264bcb725611b1164ac3792a6489398e5c82551b24a49ce708d86495a2344aa7e24a9a8b31130854949a91b24644456972172498c72ad3d)))))))
(br 115
(br 116
(k 8 20 0x13f04a4868da8f85690a9689393a10a558af14a32c4bc1a24488688b08b54c49d2b07b0da224275474fc1cd4d4b4224a747c2250b09d294b5054d1f27409d47d2b056a8a274a9a162d4102859a293808127c52a3e4e92f4fc5398209396a95a720a513525a204c117b30c4f52f344568224a51025dd0d07f0b529ca282d4d108d4b4a2a1a25c55877102264344950294a71122045a8a3344c10a72b429c4182e8a52d4568ab27d1f09f93e3043b88128e4e827e6886d292274b513e2b44b9354a413e49c439392944a87b08313b15d4d49c94e4744489d10e254c111e1a2558ad12e8588689f2bd1b)
(br 104
(br 135
(k 7 16 0xc084490a2debc8f2182b4846d51256d28409452642d55d11b4b429c14ea99451561d51107113d13d1e4a727656c1e429c5ba7e4ec3a9795451b0332b62b6519a350c28c4ecac93546c98890a2204928cc1088aea46c8113b2b68691216e2d44c87306929d2547c2654909791e2ac95860aa62a23051b0cd1822649ea2262859844892ade5844c96e132254539822d25455313d0b73049da360b546c1c44c88d892584b75250b14511228ced)
(br 141
(br 98
(k 7 12 0x11e51c529355442d2a393f13547c524a548413e29c9109e8f65aa5211216a3d8a6a4e2944b9814442164a47b15629c3384791a1c4cd053a4230c4d8669561ec529322d25645349a97514aa481c489484224ada5214a4845aac212e244994b4264444a70a894e348791122d4c1)
(br 133
(k 6 12 0x16f14e1ecb513e26423cab12d24452caf17a0a716a4485b9820d214e224c10893349f04496a1ec7909a9125e85a91f122334ab12d29a5789a85aa5aa4aa205a912524b396e33529)
(k 8 16 0x245750bd4853f0b517a2dccd0bd5542d42d44894625c558c356c9e8668af16a9682bcbd2da6742d57d27a4b5690bd16a4a427c5b8bd14aad84c9821511b45f52912915b1b49085aa223882dc711862f408e3895625e528ae2a21594b4715fc484992242dc2dcab13e2f8214990b75444a4a88fe0ac2092a25a2f41a55127a4a52547c13e2944da3e16e558af27a3a8868b791f4d44d5110a24ac51c990c12f22945a98902554496a7a28ab081d51f0a9a3e44a4215125a4d49294547c25647c89484112429454f559066aa22144f92109e91d28e4f98211e5584f4c130c578f20a8a422429683aa5623e5452523a6095b14726a888ab054c9d86347c9f92f544519112d46902984484499a5b8af12ea38c352448496945039a7e16e23d4b13e5a82b29f96e668ab08930c4b8af4a4a7)))
(k 8 24 0xd25a8b310b29c6284792b1125b8a3a3a4849490d4b48893f061946146444948b51662f486a42214252449112dc16e9089491266828d2512d2dd51025aa592b2b6a1a52252888a9a1a2053f08916e1564ca9a8f828e2d5592c22248f23e2ae959431024fcc1023d0b23a43494a5a0b72ac86a3e25a4acc127e9d830a9089690d2251f02dd5b4b45aa5223e3c894a562429f9494bc2f24c8ac8a193255c5ba425249491121aa28ba850cb7484b095723a16a8888682255b2fea18852c216a5fc9494519a888518b31a46092547c2da2e9112c2214388c12ca1844bc88ab6252a88948d611a3a9251642241694448947c92a8e08f2f4598b505b9120b52422148950d1f0ea305791294f423c54cc11352de2045450d282304a991216a94a16216444498f22524ac6689b15625c478a515e1822caae92542c33425466a42214888a998244898a7a4c89895b27e29a294b68cd13288852982628a28cd3b527)))
(br 96
(br 141
(k 8 18 0x13a0e26296a42c4acad85655d2e24aca3a725385749d9430de5e5472a228a14e51ca192718a20d5d2f21bd1f2168c84e53f13f2c21bca886d2b247ca74945448589393f112514a8959256ae92f0bb1972741764fc832561ac43d0b0ee4c8894e41351f07112f20c8c91f15a61813a478c34f44f96a5e80a7575192729f86f09f8a74e4b509d2325e90208916728e9c94e15a5e862ab21121028f8c517618724a6149f23e57440a165ad191869a8950232a3ab20ec4655124a2322892d29c1fc1121a49d14a14c3795d14ea88c50ee5d86141a5252324aca189951c9f15d0a70a9aba8c93e2ec4b8770c594e4a851851aba2dc25ca713e2d4990b52f41a4274990f214654c6b0951d42dcbb09f29d250bd0832745b8a304a97628c6d0b71c4224a70a31dcc347d21)
(br 135
(k 7 18 0x2244e422ca74ac20433553484132a989c94e598889412721272721dcb4932564a0a5623c4e53511f485450b316a244568a511f204bd1391352624089a91e4456f08915350414119aac88954d1f11f5ccb59630b0a3e9d84593b26454d3d15356c54c9a89e97a9c88f98a0d22244c8daa728585153d2b207e2dcab92f56c6298b12a5f49091f4ac9d)
(br 147
(k 8 16 0xb5093204a289c84c89f126a98b5966272225351255f42ae5e89c8cb54c4989f1571d4a89355150b08f1254d42de9caba282958a9a3e5f54705e81257954cb29512628591927e485610a2a169e823c568b52c24f84c8a51269098a13247c4a87927e4e42f84196e244b58264b31ccbb12b1962c224aa9823d0b13e4f4cb18a4c892a6a23ea283b947125176314659329084ac5fd1f27a2549a921504adb120b548551090aa647c8912b13d55c2f52528616a27a92ade17aa28a316f474315214e4256658b797627650d1f4649d)
(k 8 25 0x4c92b1534d44485181069d932564a584ecac93a51d250b18a51a53558495831ec9aa6a1879025caea7652cc9ac24085d9129094d0529434843c896ab2224a6aa20fe4946692d4c4342053a7651ca0af254c9914b565212b65a4a69315145eca996304cafea192b0e68c839945256888112a1a6ab7806f265532cc2bea08afa7295a1614348450d9905fc1ec690a7265212864e8ac8ca204a887958456531112534888a2a329f82bea9a82584b79572964e48f0c513a0c9a9619cae8cd4855309d15327653a8a5bd2f))))
(k 8 23 0x13a9098a3348f8b72522cd2724a0a53149594d252242668e34bc2f450d1f0af4953f09d05d92151c2451f2f432c5b93e12114e3153f33413e66a528d84588118a2ccad12711b06f2362c29f88d98a4bcbd13e2cd4713f236668a711b4ad3916942c4ac3355315a76a324c90f16a0cd49c9c8a725251457443cbb2cc47c53a421024e49092925e2ba48494a4e7684088946c4e43349c96949c878558b5484c5029d1f05aa724642d436a36629294340a492946d3f11b4ac3e96a4f830ea991b4352111b0948c546d3f09f4d49794303153f12e4c4498ab27d2b06d0f64345d91614116a4953f484cd05da4e5988f89098a8784acab0a1a4e4acc512715610c9589914a4bc4496a2cc1665aa42769228892d))))
(br 141
(br 111
(k 1 0 0x0)
(br 135
(k 1 0 0x0)
(br 102
(k 1 0 0x0)
(br 98
(k 1 0 0x0)
(br 110
(k 2 3 0xb745ce1)
(br 94
(k 1 0 0x0)
(br 112
(br 108
(k 6 14 0x13622e28e45d4908f2941b4cb01b3045bc1643687151d1927c0da1ec27e478591364643da7a304b530c4490d09d2e42d45888b94a5bcbb)
(br 93
(k 7 15 0x3b889041a7a6089e94a8b95b13d2921f49091910a0a5484b94bc5bcc317716b56c47859c23d5b1bc1211bd8f10a4092b4bc2755127e54c4b48892f2922e44b890962274c309693d222978850ee2fc4795127e438588a50cb3051743428e5448515e2dc0da4b89b2c426c5792209712d2646d2f24645c95a0b712eada422d4d1)
(k 8 17 0x2ae44c772dc5788993e45c5754912d22e5a8a499205726a56c9394b29e51c9f04f95e4344a8ad16e8b88732c2dc23d0d30c5aca481bc5245246f2145aa5a26a4f93f3449284b4d12925f49f9254845250d0ada6aa9832cc145c0419692149912a6893924a112a4868a422f28691710d304b714915d06d0b71f4448a55249f15a2e4688a48534ada922dca09a24942dcb91824e52d0b5149544525392545445e4d113f4ad5703f9172924f996a385b857843a2e4fc9f0b54d44ac28d3f22e2b4608ee1121dc3e89c95a2924a8b6256ab84e94d09f304cb14925a182bc919434232524b51322b4d14f4b1)))
(br 139
(k 1 0 0x0)
(br 137
(k 1 0 0x0)
(br 116
(br 104
(br 108
(k 5 8 0xe65889194e14a608379062b64fc1bc26c7f0be5296a16a478c7)
(br 133
(k 7 17 0x56c4ec5f84fa3e29cbb8c91562eeae92729456856427c8547c21453ca3a9213e4ec34aae5d41a44ecab90aae8c289a93b2151f1562d229d272942ac3f88f17e4488f8ab5dcb50ad12a09a11f1cc4eca887511a464910fe428830ad16c8e89a90d2b23493e0ea5f8ae854c9a8368ea1063f8762048508316c1fcbf11d1a43594a60877)
(br 88
(k 8 15 0x12c3d8ad9922244351108d0fa2552309792e14a5aca09570a551d6913d4fc51c9f9490a4a5a14e52ad2a88a29751495c4b996f0bf25a3256947c524524a79922a6528811494455b05f8a493e5ec93a5a2a22a2ada5e4fc2b696a8e9185057724a4ec59d3f13b23e2356918f51c25d515748507b0a312725c850ca1c44442b4852348e8428fa10a4a8c229608513664ab64ec2591101fca313d27c5390a5288881e8852943254908d5a49696d10d2929daba0be93819c8907329c3f87b17e31c4a89b1b411f5149ea2214626cc914551c51d6d03883893e2fc8524e52a7e13e2929f9111494bcab8a5a5251c5c52748cb5)
(k 8 18 0x1352d17b0951461465aa7e34a1c49f05a89924e244a30c3254890449864b8388951126082244c94911a4948516a5f82d44f40ed49132234648ad186204851820e2368fe52815cb52ad1f0b510a52447c5449116a0d29185a8a53042d547147182638e218e9e82543c8ab0d2434468892d48f84294a2642fe55c9492f1469195a25a61830c8525c0ac8824293e2242144d8972b49488112a27a5294730579047c892d44b85a94a0d25685aa8a23e29511324a7))))
(br 134
(br 133
(k 7 16 0xa78579622aeae8b51772d655d512942d44ed4f2244b81849c8853265dd3b3042324e4a09492b614a92a9e1223046d26ab789d89daaeb384ecb09822d4ab93928a10abb841ad2162578b392e56c56d494bc3b81794f4a7186bb897ad2292b78a295956c4f4be96f2a2a79250538a293527c6198214ac28894ed1f)
(k 8 18 0x918489234fc122b2a4a54c5795b2ee246b389daae276a289fa7229e14f1f4bb8a737e67d2315e5fcb79534b453d410a4a7e48d110a528a1924e96b05f574296304a494126a5649f0a51b44496a2fe16c29c5252313b3044e8892141342d4408a51822248519213e2149d56c214b90a52bd4f0a72ae1625795b59c53ca2858a9219250458a5a2fa65cd59832de2d860a3a119214a4a7614e2c4af4bc2e49c94914915e5a891a2229261a7e29248c4e8589723ba7a0514c324a9f9772c413664a5a2342fca505249125a61896a8229c4b83f97e5687915d1564ec929412a22344f8a50a52c49d04e8c35145397206d192b495d13e08d13e07d1b4b11568889d07225464a7e0588763885b0da5296a2a21862145a94f0b51ccaea8a14a1bc27cb510216f5fd5d29e9e8a293b4d42c5413051f))
(br 99
(br 108
(k 4 6 0x9e26461a9e056454318409624f88f)
(br 138
(k 7 19 0x27615e64858972162b88a39821863b8bfa5a44413e254b519730c2b4a70b119205387d744b288717e5897151c29c8104a8ad172a386f1863242c48107f14eb8b2ea7a9214716d4fc8714f27ec78a7058a8e9e927182b08252544428a8a5aa7a9210a9fab629230ca7aaa29e27c608b907f07f27cb507d0a48faa396229e2c4c34ac15e0c2538c12b69e93b2ca9784bd650b524e53c9d05695e15eb394e1dc59c5394f4ed19)
(k 8 15 0x5e44e9290a72d424a4c9832b69f89e92e04e93b4f4a49250ea2d41ec579112b6949324e4b906909d27628e579114f4214750a727e29ea4a4613a2bd2932427a03d2453f27415e3d9234a47f0ad92927c1594f49f28e32430d2d29cc105fa8e27e9195b14f4b40b4a5a52d4f48c53cb691d28a9f853da30914fd2908128e13f2142fc52d234b54f56d4915d09751cb495b2724b52b1232ca2469495d4641b4958a73041ec5754729e28eb588122210a0a64bd4914e4452313f12365c5392717c62d2d01c8c91ec5f84b4a296725ea4a462055b14512f0da49c4f9234b49c8569224b82fc6d282192ae9710ee204c114f0fe1ec674f4b1)))
(br 79
(k 8 18 0xad1f4a0a7e4b425a4288f8d222aa49862464e861888a2a2c492a560de3c88a8792462048d1232441849508526418642892962274a515e0ea17452458925294a088aa2229228a0fa8f88a8e63f9271490da5893d0588760e23a88711e5283d9150ea2e857848a3e23e14ca792b24a244a52753f12548c1a4d2856d1f2565b44ed4945492834a824f448a6a11f1ec52a1623e294a72d413a4fc4d56d24627a2c42e9111f4b510216a5b48d1122442d45892a27a4c8888910b12d4a536412a25e36896a3a95883056a3e4ec9696d2829a830c5f2e24bc4d42d55725e204832b6504a792b4f413b2d49395147ca092f29e1c44e92b46421642ace0b111f2752b2324f4a891508342d5d08597713a9e89aa3e0874f49aade272b888faba4bc42c4ea4e27ab394e2ba2323692b29e4744ac5e51f29e9e89a91915d530c316d0b505f2b4a095d0b5275590589360b65746c986528419028f8529414ac4ad1d4fcc1)
(k 8 19 0x8347cb52d627410e4d89d4f447ca705aa3e4a89e88f936608b9060ada2762c2276608aea7e2fab8a3e504d492a14e9e88aace9a82b4955542d45049507f14e30cb10ad8da608b953c2d4528194b1254648bf49416a58a320a712a2b48a89730c254a511f2c4608c918c0a09125a85aa2a22a5c8a5192364950c91b22749108f4441364fc4b4ab0ce12d2fa495472bc30c6492e4a824495294889620970d930c950822e4d091d3040970fe1d41348947c4e46910a4746c92a4f41921626191d254254c12228a828c6d274594ac1724a89926a12a2b417d47c954ac4acb130c5f8ee0b12549a95d0c129c4c8959922fc81)))))
(k 1 0 0x0)))))))))))
(br 91
(br 135
(k 6 27 0x8fa2244d491661562622922925589514e9d844aae8f898a260da9289da5e262a7810256cc598f524ab97126a60d1f25a1029793d29ea284d53b226584888ca14f58473344df22e4849f90d24650c958d9)
(br 116
(br 147
(k 8 21 0x528ab93e4944a96729e454aa88aa624f44f423d1923e0b547c9284f2ce4649f4ec4f4a7919262b594312d1ac27c2944093a2d44a923262454cb11513e24c2d4609150952951f22c2ae9891527aa584eca50a542c4087712a52c4586c8cb2962d45893e2322c2c294329ea689ea2aae82fe4953b16f66c9f4fc3648a98b2fa2242748b0b11024e4204c10c34545a8368c916223e4545f06f0ba5a8a088b1261bcc12749504ed151924a8d927a478294b10a53642164788b2d422d3109f454cb0588da1625289f9b29283024c4954549c8a098223a42ca5022cc147c8a93a2c46c82c48aaba2f9729585844754529c365471451454ec9893f024c955152b24a8f8398812c42445a8d942c4fca582d94a4c48585184aa1616a538a5304294d94a4d1)
(br 108
(k 7 14 0x27e53423c4f89fa6a29d152722764ac11a95943445290a714a2d523095a8e4e8b7a160a71fc9e9350a523cbf94146427c514514a54640669591942c26aa194767c9197f12b13aaf80cd2b4fd571291412745ca4a1a228a2747d09593a3b89297233e4184e89629c5841cc2047f274948b932c5144e84722d1f)
(k 8 22 0x2d55b47c514ad9312529d827d3b15d08927c29c608b95845a8409568f8a493b42d3516151c2b64e82c4b91461fc950790b127452af64445684a4262568c92f68f8b90952bc6587753c6f08d13e58415e4f9623048896a11f2be6081568f86d2764a8c90b0a3e24cb909342c4fa9e081584648a52ba15ab8931524888cb11f29223e8896a27e196b78d392615c85ad645861c9fa9230428a5dcb7a7e8f89fa2261a5626a246095058ac211660a9e262a393a22255a2a514ab84fa7a9589aa5212316a588a723a68824d4f0e64ac2ba9ea7e8684a46d09d14e608ad88b09d3041b4b101dc3693a17e86a564f84f90d4d42b65694d0ee1c43e83692229c4496f09215416c5588b07e5a95d089304d11cc1945590d2542b62553f0a78c092a35aa085653f5749d2929584d49f4a43049f8b79564c4245813446104e8c106313eb0a564d51547d2d)))
(br 108
(k 7 25 0x2b5ac8aa565043d830a2e12227e214b102149ca7e5896124250412d4b1f45ac2c22447d4fc590afa560f613aafa7e3882fc9f98f2829594b44c52cb5b0614a2ed170a5ab256cb1a169285e51d1225054704985a491214ac8a5494a285ea5250c8a94716b07f5dcaf94d47427e92a2e689c614938c8992327a448b92324349391f)
(br 113
(br 137
(k 5 11 0x1b42949f94627450427cd1145604bd4bc9c8a72ca29aa48c9)
(br 112
(k 6 17 0x8525e8684bcb127a5441a865242488518979172942950d1c42c49d02952f434891173452d13212f2141fd1728a5c88e91713a4849c8fa17227495)
(br 133
(k 8 27 0x254af12625e0b21dc4a885494495314b44841cca7957604585251575bc28251d212de242ab9612d209e1254849f2ea5a52f52c4c4850bb94b29e90aba157464aa94f2924f498aa20fa2654507d24253ca28a7a622424c4a4b02224484a48929c8a384aa4a6f97a0912f42965e8448b951c28a86a5e9694a11252ca2897aa25043889786052b292a797217a8ca2a1172f452d2512557427a8b93108f494544952d6968a71751314b44855724a4e84ad17454c90645572b65b41ad4933e5bcbf90d4b48c92926248cb089e96f08509f1666949151d2509eaaeb381224fa8e8b85649aa5a58cb394d5744ad4f0af1811b458d2d29255d2f0a492d2ae9e91928e4c5511411e42ae4886d0af1fcb3961147534a892f2d253d4b15717a13ea596713d4bc2552d262264df3442ae9689d22e0af0b95bc4f8b7992a392b14d2928ba4a574a889089093a54442a5e121324ab8b952c25a8ba8a25e5bd390af53cb1)
(br 88
(k 6 13 0x1324e8a597b07114526215e9594b21453d5d55c53c6955706d5b5251769682d6a192f14f4952d121286a58bb4fc9c853c5349c86713928eb7a5624a10a689391ec9789294f48d2d17650d17)
(br 145
(k 8 18 0x2741dc14e95b2645d2d05390a45c5fb4a12f2629684eaaec08488a5a422153f092a5a2e24294b14a4fca2aba2f622ea48af3024b51505512f1bc1c455d3107112a4945ed81176488379129685c892957286544449192455d0a38beaae959432ba2ec9904ac9907353d215144b44854f4fc57cb594f27e8b8bf8aca4a5248e9211329c8c98a58fa1455843e8b295553c5752150c584a8a728a97a22e22e2acbd07d2145fc9793f29e9283e9211314944086127412a4ad2d29c45ca1a2a6485e8a529214b2440ca488c22f64fd3d4946359d0379252445d99d50c52c92a5e28e5945e45e5312b2515570aba1a4c58d2a22563248913f4f427d2f14527e55ca7a864289692f13f10aa4825452a86b08b493d0a2aee45c5555f15f5a44fd8b15f53c5ed1d50cbd454d1)
(k 7 16 0x5ca4a32610a8a8910855bc2441fd6b262634bd13d102295611395152b048a4a2ec5293951c4f496a5e2624653f0b95cc4f428a9797218f4ad4950c176172464ab0bb1632ad252f42f493484204085095245714ac978a6a629697309550c909921652625a4a2919176584a1ac612627c528a797a286af96f042ade1492158109f64c5d8428c24552d0528b229a146b590a48a5625650d2f06055f494a6945232584a1a7e544d1))))))
(br 111
(br 112
(k 1 1 0x145)
(br 104
(k 8 23 0x5448a8ad8891154c4810e60ada5a5d94e8994727a464b789aa164940a6a889d845d516249692f2ae53cad95d644b09352e217a276a8ad25e42a29d9924c4a589f9314644fc5d826422c89514514c9151564235350894453b14552c8583c9454c45951920408129c49ac239a3e04991212f4c47911a45d0b27a3244c95727e4644bc22a299735eca692508b52c22d3108b56c22cbd92f0895dcb493117b455630a892a1d34ed4924a8b84c4791632d20fa459123244c8a6ade62c1b43e87b0ed0b13b13b2ca4991516528e6255b2ee11d6dc4694b0255dc3587329d3f0a491229cb347cab)
(k 7 21 0x13f5153d0ad454c905a885912a4a3e4944a9291660a891244c48a924e4059a5225e5592212446a3e45c8a939102888a484a5111228f89d2643284ea4a254bd1294c421615a559292242247d24a44498a4227a13b4c49084ec908a71869f89f92f45c2f5153244a44c99a27659a3e28a8982ad490fa2d4408648cd45c539134451909f166444dd)))
(k 8 24 0x306b493a4c46084e9269e8b909d049982182b48ad8448fa254acaba09d224659595453d4342c4658b951c0a545c9893a434a28b94d43224e8b94ac256429170851172945b0c143422e4f5452ae434cb0952c4a71a21161b44bd5719624c434af0af4d4478a89a21a25a892a565d851d1123a51444c5394943455d5126a14a32c5250d16a3042264e8ca51d171263441324790d08695a4483294a11e608b502251728651d692565249d2ec1f42642c8d1524304892c4474b94b40c110251547027531204a28c14f45c8dd45c28e8ba9212d51c4a9514d5391271a213128aaf97603ca1a444969652ec9d8af4bc262a2a2e4ac5ca42709152464a48f90b))))))
(br 116
(br 108
(br 90
(k 8 17 0x27e0fe5282951913d1f44a9612b248c9f282264264cb0c129c2541454fd111251ec8c93e27630d1511224a4c9471532946891e18126c4184d91622427c9508b29c4388f91a0a748cb108d14b27c8f04f9622b26093a136a384492326473047c3893225426ca508f63cb785894e36823c6d1342e82c49e8da29c4787112a0574fd5d060ada5752727c2463492b13f4f41a56d11e0d25b42d0ad8d2ae88894a4689e96104193e608952824ea5211f30c478a70c21c4a096108f254b9)
(k 8 21 0xca3444885445344fd635bcbca4a4648a84ad6f49c0bd29068a4e5fd0b23ca509391e29c8908894a4a46389f234c309524c6586395325214b22c9d11f14e14e37850c8f94e408658a689d29d4f2944a4d108514a27493085504234328c730cc10a29292943e80ca7a2143988d13e196639321320c718c9f0a712327c4946d25409a4fade13e528a991a2222955f0814fc49407e688529869fa5218e132574a091927c9482949f4949f93a18e11a9494513f214344a5063a464fc528fa18e4e8fe12a234344a2826d7d29c810ca1a22352913e07d2949d08d13a294c11868f96203d8871862f861a3e53c5394a18629c8f12211620c4388f2924943e92a0a747c25d3f2c42949d08f24a184588a724cb9))
(br 138
(br 99
(br 149
(k 8 20 0x12a2344297230c204ed0e229a2d614f5244f8932329d89dace2923a85f1f4aa851c51ca48931840c8fa5c4889192d25555d098a225946a44999652425424ccb0fac982144e8ee2543eafa769292c42b427c9d2ba5ac618ab1da3784f8ab0b92748b012a9890a2e45691130c4986f15e1724e99218622c06f0710eeb2a9e49849ae625cb909489f25a4997e186518cb162608888ed11113a4f8c319207d21c428bf0872d62ac9513e4a4b11722b632c2c495304b5)
(k 8 19 0xcb4f48e9553262f628e535812aa56c4f56d0b8af656d4f5cc24cad9934c411e6593525a56c98a9629e2969687b0a8a9e4585cd4b4c412f5cc93464888464ed14e0a72c47688b5cc2625393e12a5a8b932d27049d5119257c5caba56488860a321829a849d3d554a395b29e4c53b0b996b4f43b4a7a621fcada7e52453c30e324a696113b316204b0b26a78bf2f6a48a4a6a4bc14eb3a4e1a32d53f0a78b132c2995f27e56d6b13b26a8c85a84e5492c432d193b523))
(br 149
(br 64
(k 6 16 0x1560932b44783a94a26c4487113a4582948b304578bf04ed5b126a79490be254518ab15e4f8ed1621721464a8ed14a2747d)
(k 8 23 0x11eac9812d44985a94a51410a8880b614aaeaf625cc10c128c24c8d06930cb48711560b68897214a14a5c82b9561c4b51491961c4c922c2d41465c8a51824a43048896a25c1c54522c578c60c908f9495ec358a7ad223c4b8a32e4294cb14530c76916988558b513a5886182d48b15a888bf15e2c422c56ac22c24c4578bf15a3249d1b410b0b61b4ad0fe2244e85c9921c42745198232c8b05f1862acb11dc2161865aac224c24c4749a9490a30a298a9e146ae88d08f946618b52e4528189921c432456ae228a2e42b49687f30c4e86484b89315e32c4ea8a3685c8c20fa2745596a1267696202d8ea8e816ca50a792625cad0fe4588e9292ba51808d28c9322c30b162c428c4ecb92526185c95f2d4c1254186a783a9563b4ae8710ed32c4783b4b114a4e88b06d2220e2b895b0b1222515491110b12755f0af0ad07d274690821444a51111eb096a14a05aabe4749d0fe3794519622c514c33049f))
(k 8 24 0x15e14f232918bda5e4e8c315628a9f9492c42ac6581b93a524514ad1272bc39a3e052a46a194911f514a784ea5a4642952725e2924796a204274919392625bc969290b11452752711f24e9f85595e1625f8a1847d7b29656c96a7e13f48d4f27a4649c9672ba0c214458a5e23c48d291514ec4fc9da4e5a83884e9272d46192f24625a9498209f96a2554513f2ac52829e9f96a919291964ed4927c5c85a88f8499721445293b1962d453c8fa4e0da648978528529728f982262a485a84698291857c948a730571254a89110951824081028f89325a29cc10e61829488f1492ac4ec6187d2fc578cb094ac23048f92f24e23ca296a4fa6a2322daa48af19651c9d856a4e4f50b)))
(br 147
(br 104
(k 8 18 0x2462b44490b14a12311123e23e9593b2c447d3f0b1295452164281454ed1f24447cb121614e3c83b5455743b51130c25412e92923214498a3a3e4a44ec5884c495123214c711653812a5889310a3693618e4fc9193e16204ad252c4c72464291f12329c4792928c14648c853242c448d2918429a3249491f29c9115110a2448f8932b52d09f96229448d2d13f25a94848d2944414e9da160538e65888b14632452a3e5a81224293e08129c216245291515c49592616723a4d495926a295a216618468948811368f9462160ea9496a14e29a13e85a3e09327a949530931a4490ca5280bca6a7a4749492b31cc1)
(br 99
(k 8 18 0x23213f4e4a295d0910ad4c49daa22e25749ca3224a9589192b2d4c1891af227e29ea6ade25e27c9191d2566096205449899629ea59629288b2764ac2765888b15132c95a324749d0a0a4a1964eca295d25a5a4b114e29632c970a709d574518b515a609310658b113a31649ace91891a6a2d25352b049a568ea7a0a748c8e973065a464b457a9e0cb16a4e971246575194a414653d230b125c5789195a2a29689196a09d2bcab9110f24b427493186a68498cb29628cc28614cb544ac92d4c4ed)
(br 149
(k 8 23 0x608a525a27c649160932e4528c90da2bc5a84689f1c49d0ad20432c890cb1325889884d04d2c43c81349d1454c4930930da4c42c4211cc25c6309f1629f8a504c89d5a430461a8a0e6658a52241265889d1940c2609024aa3e04e56f29e47ca09451313244c83a98623cb913e458af162162658588ad20427cb509f49430455c988912e45681f54f2824c4474c3132a289c89d6342742c4c157429a448c12d49542c54c54cb513f5bca29313b42e41229293a2c42044e83ea4a30c478ad27c5845a9570ab94516a5c91647c57a160609722c5694753d)
(k 8 21 0x6495e0c93b44989914e136578cb5144a92d0af4e447d5d14a0da30a9180e94a09293e8fa7e0264cb4644d89d2fa514ed2c253c9288b23c4b49c94524a4a9292d411f2d49d2aa53c9893d1366090b03d86d15713914ab4996232ae8971464e82451f2624e4a588509d32d4511130c5a81266593a5bc32d451362449f93e1393b4952c214f2d4a5a521363990b2c45c85a85a9da42c4988593e1292544c50b12e28a2d49f30c2148108596a2544094a0952d4cb048a8a4e4b90cb0810c2a5a30a568b9aba9493f1728f8b4a7a5544f52330535))))
(br 143
(br 104
(k 8 18 0x932c4514c117e18253848cb12d422ccfaae1822c4c096116ae48e62c66045705a94edb8a88b10b112629c29cc115b30c54cbf1cc10a3b5532562b8448ed1841da24c488c11cd6164c29c30c56891962428c90b108548cb50448a727c619821614fc9e93513f564614341ec4d89309330445a5212314e5a9561562d45883f8b514e2c44f0379351925a9120da2ac29c5a8b11cc9f85615a09e2244a93e09e29cc330429c558ad1922c46087a09f0f62c427d0d12629d5b0c122c4352b04496a558c22a621a5ec648588e6b483b4649461625f84faa629d5b04f8e62828698242ade04fa524347b14d141434c107f2529f82c47b2ad5d0bf14726224cb108683284b2562489b07b15a399622441cca70712fd4511632414e2b50d30424624cb11922fc6088b4a412a6488d2ac97)
(k 8 19 0x27e5a82d4988a72757b09f85053f18254caeaf62bc9d1624f812a48d3f1624fa8a0b5244a0b1616a6594905a89a13e1dc4aa7e09a658ad1625586096f0488c15144c861912234498265232c47319209f17e5a89b12e264498cb095324254af09530a5685a8952825893a0ed4fc1348915e32c4b8ae98132429264a6237e27c4496255a5627e2a2574b513f2ac608c94d417d2465053f27c4b9532ba5242c22d42d453982b786092e9a8ad97e32c6044a9922c5290ad0891629f9691262746584fcb129e9195d0891290a78da2aca8b0218c58c3f95f14e2c44ad9327d23282186ac856c6f5bc13eada6a574b50ad12a2242c4ac8a495d2de11261ac29f9233242c45744acc3116494569924b85396926a2da5d54f0a722c22c690c329ea28378932da53ca29b1584514a7af2246246a2aa226a0b5413050d))
(br 142
(k 2 2 0xa493f)
(br 136
(k 5 11 0x4489584ec92a56515472a24a44a50d2c416a478c714548c558af3b4434a7)
(br 118
(k 5 14 0x1842ac5aaa216a38864cb50b5604255392624a44c9220850da4bc9f98e688544b532c51a46256618af)
(k 8 27 0x914f4c114f2c214f4a5812a65b4bd979272ad8324915a431cb4a8229e918a7a8a9782fa64d5b4a54b16d27a514ac9392825a44bc41ab6aba1a4d42fc13ec982d59318e58d810b5b2632c58c24c4f962a5a7a1921d43f85890abc84a57d2c6ada9e2461412469eab622d2f29aa49310d114f1a258a4a0499626386890d09f25ead93d17b57cc5a464d40a5a1a538d68868368cbac6639571a364d490ad98e2b613c1ad4b4344f8c993613e4e8ab63c16d4354b614b10638c4ac63246896d0d164caba9232aa289d4a52317d4d4bd95d53d5112f14f4d543034a94a462ac1624952352cbdb2e5bc3242c56d282ada7e04bcb6941305973165fcaf84bd2953c9f8588a72fe4fd6f05884a4c92d4538894bcaf93f28aada1a14b16221491941434d1056d5748d5126a50c988aea4a9d825ccb27e4952b0928a5895a4a2469f8af31c4acab2de14f31d2f12b514ae89faa65881569198e538a7a524d547))))))))
(br 136
(br 114
(k 1 0 0x0)
(br 108
(k 5 17 0x5148b93f4643685aa7a27a4653b0a527a9a8b791a256869c24543852125249c91925)
(br 145
(br 100
(k 1 0 0x0)
(br 102
(k 1 0 0x0)
(br 96
(k 1 0 0x0)
(br 92
(k 1 0 0x0)
(br 118
(br 104
(k 8 19 0xa48479272522529085e8e636818e4c8731b4c491960449d450494c711a30d2d15a2c4850628ab49c4c9811622f42c4af18e1e42629692e694a2850d6d226644b093f2924b4855a42f4294c72da5144b48516918e54c55962ae815612e62a5a2bc3c8da2c4a289394925a4284c8852f4551291290c558463894858aba1f549484429190f23085e9612fa0c31e54525231c4a45ac3d8bba56638bd2941e4519122d65782140519563688550d452245a469149056d4950d451e41a4c72c515)
(br 88
(k 7 20 0xb48c082c64889fa1a32c97a32a88651434c4112b48464915448113131d2702bcbd49c50c2b44649897a3152727a574215492ac2329398e9c831c970ad5244355d1494e4225270b69564e5434842c22b42248793f1f45b4c75241e5553325f51505ad151630b316a87a7247c9f8972baa4855ada44c1e55502c95d2c258cab4f42b48a88920443cc70ad0894e52116949c5353112743545)
(k 8 17 0xad0c516a1560d25a95d5243ea421b4224629312522b4aaa4e21e292909252621f47906d2ba9684f831c6d13e969290f216a8781f52d24e3d97a13954c4f8b51562045290a21a24e464c72722042d2989512725849e96a2644381ccad27259844a5a1452ee5749388ca723d82098b0da6188c93927a5dcb50930f6cd8988ab23251c9f13d08f22498a5a2322652f2f4161544b294531226449d6d27226cad25690808293a522b4b08518a515a21c50c9cad63d8989391ac4e5930c75ec4349ca760894e464d2d4ac4e456c9ca5a2ee48444a764b98a48915)))
(k 1 0 0x0))))))
(br 118
(br 104
(br 138
(k 7 13 0x850fa4bd4528224218e0f23ea56a48aa895a922561452ac97b124497a05256f1e4b08c74aca092725e5689388b893ad651cab25e25e4584597628abe8a093125a25e5e949585690bd4a40f61944289089f23cc310225658822cc32ac4a4af19131ca5)
(br 48
(k 5 13 0x558399862bc9485184491e0e662a4208e638bb0712f4408b105916d4a4b2969129524ad06395a3c885)
(k 8 22 0x13b12112925c13b22e4c88f484628bd11a204a99292ec6d2de14a25615e5e932032348491120f615e2565e92ed884ba421320fa5588f252062469452ec54c4490a9684494513f25644c8b92f126204a988d1325d96f17a3c82b2968da14d2b2b79852e65c4bc921664c491914d1e44c4a6955332a28aca52938ac81569689e8bb24e2c4b2b321e49908983eaa64c9272ca30c46ab23681b5211a4c486390a5148cb020fa1211622424ca561328f91712114a8788b93b49c4a5131215142c4791b4a989392d2157508f0892421a49789da1e2042c91f3145885890f1ec23c469312422c4494c726425262a2613242813b49cb09492249892d14a2345690a4a545056a42264898f2b4831c5e896869264aa8791b4588851912da484ac92927aa2aba0ab00c95663932132908618a5162448b0a9246432a4f52d24e204988994a430c94921292a28515211e455)))
(br 88
(k 8 20 0x519174c4ab5a48913231c5450d056a3256c4c931112488244b487d29a56ca18b48b25e5511e44342a248a324949890a0b54655d13f13b1952d4224b49228c95b15b314a18b1aaa08696a265532b69884893f2629580f69d96b2aa2d56f25617cc712b0e22b43e85e90d22420486a6250c794e46a4988ad9314e45cd9110d5b43e9991392b4b4838aaaa28448ab0c74bc2720da1123caf22450d18e2643285e5492b42ae5585698e9584c89706143429286aba8f8638a4a1a53425d1f49412663852a1a2249ca4e9d847d4951428aa4a2e15d0892b4928b327e5589ca8a24e62a86908575490a495a31463a422868b85286d0ab12244a5649c4ad550892729e895a4a878524a287b1962ed43095a9212b1f4b6895a625f4a2961224ab1495546384285554312b5b58b09596d5256f145204b08c72b515)
(br 72
(br 98
(k 7 22 0x10f5a414a9d8b793e0d21129c9864bc8f12706b04f8e6ac8b52642d48919912b5c4448bd4e42c6398815a430ca354c1ec4ad3910e47c879471314bc484b1ad26389c89c8528528822d53b2ca4bc4e56913e4c52722e44d0d009414a44aea2eab6887484b4a76494aa93d1275444f8a9a724b42bc9c8409390e647c7b50c21aa89615ac49d0f05d89792e295214ac51c4ba264c529)
(k 8 22 0x2cc07b15c59a7651ca995645caf846855aba48411a93a1a5a88b8ab2040892ac458812d49484a4ad31c49c7b15d464a50ad02b46f31ca50c72052f13127c134868559124388b8b52bc4982cc908ab0868b20e43c86912f24e54c898f658c59a7e568970949451656109090d25649559252529310ad464bb04789b10e2ac9e91922409c8f622494a76554c794128693913139684a288f98362c2944eca1a421150f2b4242529065d4369862b2252b096524a49c5853f1252868785858d2264956927a4e45a87d2aa46436931264252a292527a27e1194fc4da1a0b658c4ed195a415a3889f56c174869124c52704353f2d2938ad9312c6a9856919554a193d1669c8449194ac1c42569e912ae821a4489f10a09a4347149c4c8b32d44ec07b4ed3147c23d132aa6f81ec9c89787f1892cc8912b4c41cc994f438855839932928c713f2b6295294b4bd))
(k 8 20 0x12e2cd2f21e45c558792ba23414a1122bc4f97a14a9e8ab1366f89ca1ea98ad22650c9583ea4e15b2865b44b894a56196448c212e928b30fa1292b215a5dd430ad5246124a4ac252628a300d640ac2309761545992511e28e63a5e5283d85593b12e4ac6392f32c4a4bb1e521093a7231c850908ab2526293d089214988c72ba96854d2509a4f42a21c52d0fa32896912554a4894a321e4224851b410a47d1711e08f2624b489232b08988c531c4f81e4a52ca4f44b44c495a92654529c10a56b45655d1024848913e558565212b4b5))))
(br 147
(k 1 0 0x0)
(br 88
(k 1 0 0x0)
(br 111
(k 8 25 0x3992f26262894844a621fc5d8c50661852aa4495118a20825e2bc7b1261854bc6312e292249124c89497e1574c4651961964d49f89715e2acc92f4314cd47c70aa61128782ad171669e8145324891321fc6289f93528a1fc6297a0c92ac5d8a297a49a3e43c479a23748c894915192544a393d25e18a264314389312325842241125d8524892cc658f625c3f8c54a42bcd1056c894a46587724cbd0bd324192628498c52f429c489663285d8bd30c22c9088d14a4f49a93116a0e20b52249b12622c4b88114e2ec4c8cd02b96a17c8d34414e689152cc19b25e54d490491bc2bcd112e2b24691213f24449a3232cbd2ad1f1ba3853b08123e192097a92c98d127e4c4bd5146293d13e0bd4c48f09f29d13)
(k 6 20 0x13d02d54723c4b5452a24f8b90894344083745695116a21d2112f44c4992b05a9a2a38928892aa5bcb08a9a8e4345c8dd14a8b84ac2651721aac8b525e9e89093d2569c976709152523148f90f))))))))
(br 96
(br 111
(k 1 0 0x0)
(br 135
(k 1 0 0x0)
(br 94
(k 1 0 0x0)
(br 112
(br 108
(k 6 16 0x13e14d4e54f12b4fcb7a32564a8895a822344348912a4f44641994654d0a72b69ea7613ea384f5612aeaf88ca2e564a08b915d1725349e8954e527061a4e8984acc30aba1a23c595194ec464aa93e0bea32bc95f45d21)
(br 144
(k 7 13 0x6590d0bea5a32c4c95919213a40aa2037a76574a1aa249c9c92b22e3b855d3b28618693892a2e4ac9310d1765383689f04f16cb39271275341a5251271312322629da7259443453c8c8fe08163c8f2beab84a90d1572e52524c4ec2e54f13b4c49286d14f4741ec9d45c27d2d034896b1e2950d13b5152f0b90932b44b84aa4e29459ca994f27421a9393e09c93a4fa2e21a2ec5c8ad12f29e8b8435a349c8132d0b)
(k 8 19 0x9f055cad5842552542c588bb04aa164953d11924a2ec9ea7e13b514658196a288523a1289110b2d4a70a71965d8b10ad16a30c5181294e1344a8a3a961a45d8b10de1191c42c49524c46485275170ab81bc8b24d0b04288112a858b545c2d55d0954fcad9722ae2ae448c914615a0a73248984e9965753d1571a4428a291227a588a2853912244bb58455c09d32d3d1262ae53ac21865dad20a2926bc9650b4926ab84299614e2b44e87207911a27437624276448920ab912bc8b216234aa21965c8538cb4650d01864e9128b92b0e2494172172958a722c2249f2b22c89c9252b222813a989250b28b84ea5613f27c8f05149f165591316240da34ad213a5a42748b22442c9792b2e57108f13e10b5945893d2a213e47a4aae816942c1c4ad13ab088d16955c890932e442ca54352d)))
(k 1 0 0x0)))))
(br 101
(br 114
(k 1 0 0x0)
(br 108
(k 4 12 0x9391738445cb913629c628b516642c918c9)
(br 111
(k 7 25 0x13b2a243d2529622c4094313b25205eb162bd5307b1265142f45e5512ad49145204c89125543e817a389262042525ea766282a2308a52f52547c9e85ea321154ed130aba264f822ca5047c89524611565144b47129a2044e51922a8b8408ad14a5348a9290829a8e1324a09311662161562763142d24088b0ae4b4ad2aa49432a3e1cc42c8f051c2954947c890ca28e2a61ed3b216454c54a4c912a37442d3111f46521)
(br 135
(k 1 0 0x0)
(br 110
(k 1 0 0x0)
(br 112
(k 8 18 0x4b452939010b32496a7a2ec43912b493a29e07b09d42caf1262d65d8568bb2145892d49c5c9474c51710b10228e4c414a21698a2e22eb388baba29d272744793e1450da8b93d24aa9822517172a489382c88ba922b64c54512d5a4a685d8f20b14b55d42c1693254516224eae94d4f407f4b4ad0f2a8a1a05695321aada5e4eca782c5312fa8b85685685f5a32bc430ad16445c6f09f2c42c48c93b1272b449cc943415a2c8b154c24c1123092a31a528568c62c424855097274b942d21)
(br 92
(k 1 0 0x0)
(br 137
(k 1 0 0x0)
(br 133
(k 1 0 0x0)
(br 118
(br 100
(k 8 17 0x2d22b613a5a4adaae224a692312b16d390da0ae262262a38b145c868a398b48c18c4d85e246ad92f23e5a8525510c51c42f42d448c604b51c41889d2ad3104f58116a2de2bc928c650c495270f64bd5313a3981321fc3696948d310fa5642d4ab92f5248f2529681234e53d0e2554554ad09887954ca59230da26238a1a939612b25444bd291815254508fa961129d823d614bc4bd2521a112938a191f056a3e9d8a395625e5a89d84e50d4bd2756c25c2c4ab28e12e97a5628a28a978b08568b52c2b285aa5e2ac574b14ec06d5f13b28a1e51707924e53c5696150c6249396525e5852b5342c4156b08da063224b51614642ac8b98a28e2d48f08927657945183435310b4a9650c2645aa5e4a4b303e9395242b423cb55141a46549d16525e5a8650dab084e92a1ad2ac3c8a491e4a4c506048111e06e4eac28c8b08ad92a46462a6225e15a939491272c29d897a8a4a50d48d21)
(br 150
(k 1 0 0x0)
(br 148
(k 3 4 0xbd19a4e95d)
(br 88
(br 144
(k 8 20 0x12614721c4987b0a527d6116128ea190226293846427d634bc4992b09357c50d4f31626293856a8a4e825e5289321cc709ca5e86849498a4e2cc1f498a3e514ab02b54524ca396117615651ccb8a517615aa2a9614552d831431495149d16128a28a98af62c2b9a2e07b49c2cc4e459b264c450cc994a225ad093b26319c70638a521a93af218e0335352705759c3f97b2ae53c9314d2862046f11f272a295f01ec575e43785e49331c26d5f4bc56c870c70ee32a528ab28a53493a560bb05709e1dc9d1792bc55ac249c2b54545d3b03f8af5842bcb50da0943c8528ad0ad2643e85292a6382555d5342b46293912a328529270fa4e44a852a624e8a392b22e12645d611d9534ab127434464b18892960a527424c7916a29649cc7094514938c70932040b0931451e43e8bea962ca5e04494a408c52722644a8ad1560ca2b4408c51e44e49d50d23)
(k 8 19 0x4ac13529a55a564bd1912b50c2acbe92f48c1191c52b14b4bc9a8ad0fa2542468c95b5a4c7095a6219a919434e42254512b16b524cc945143225170ab0ab27a5a85a844a8a0d5a725351707924ca184d844a8a3695610a314cd169455310ab19427214a389152462aa988ab4644e495095494a28928b21f45693a2764c42469895b27a514a5947276a88830430be9c8b68a99234c4ab024d394648a8b51443e89c95e63a4e14d10a8c9751314e4a2a1a14725e8a92527243541))
(k 7 15 0x62c5725e9081352154432875053434a4e0d2a58872d422e5aa5e1eca50f20e24842d4165210d20b549ca5074aa92509f1949d0b52ba428638b51024853912f2a62424e99a06905594724a528c22752109da424aca9ab22d4ad)))))
(k 1 0 0x0)))))))))))
(br 111
(br 112
(k 5 12 0x11ea68ad12e8ea164d43242b54b1761cca193f484978b0a2627e4e945)
(br 104
(br 100
(k 7 16 0x21643c15e2b55313b0812f4a588b12e26c538978652b5451455648592108b0890f614e4d816c89454b505b1f429c6b0ad08b15a4540d8315243292124c1123da1616a2a24489095a4547506d0f2244225210d64942247108942c8a97a5585344753f0b54545147b4ec9e89fa964bd1947c4545396123242d13)
(br 94
(k 8 20 0x106988e656c4ba8e4ed532960954c4449572ac9f8a4885a4a3152f2860bb54c176a9840a165788b131126454ad0891944bc970930732b464c8926417d45c97aa659804aa4891224468b287b216474469251e442c6b1492b24c4a98989494bc42c988d64d5790930340f2498820934c4ac83d8d21ac468ad22a5d9568f84541124aa621c4ab17e2cc5689943c040a764bc890a19125c49a85592f292a9aa208122517147454358598fe08927ea884b95656c264ad0894542c9260ab225611510931cc55ab215b54c5592f4c51f51447c4fc47d1751462a3217617615945d1f2324c48125e1cc4f90b18a8980d22654721e2f2a9862a9615a3f82f91228e43cbb2864fd31232478559312d6264e3)
(k 8 22 0x16612f5242cd3b50ca9a1e2bc4989ea3238c045ab20ae15356c972622caa585f24c59840a2a14e2a64fc97166a199a5685991a2244a81a44084a8de1348913b13b5ecb995b29c2254b06954c8c96a0e227e4b81bca3881224b524a0de4a86b2bc15e448ab95b0a685f25456aa652d4903d8b552436ad21492551504a91211248854c911ec2d51515a9083d83d92a2244eca72642651908105f2d4448990b9aa656ca589da8e4aa625da3e25a2a60fa0da4a8b55345785a43e95b4844b49da9216a9e9128f9151c61a35244c8a983b1743988f8448479764a84494e5aa6222a6681a4bb22a2649e92516a56a1655913)))
(br 100
(br 144
(k 8 25 0x2acad0b39562f4a542d251124fc2ad2f1020ab3b5430ad4a425e568c308942c0a61b5a90890da19c5189912e05f22c930d25686b16d05f524498912f44d95617a1222b4ab29e268458b20ec4a4bd8920a722c58493132328668bd13f5855511510b1532b4890f611228cb505684d07533625d6d224ab115149225551151948113b2a62b45385281ec8119b102ad9262762054b1612d2a1840a8e1124bc570a35dc0f69d8c630225c6f15330c54ca594f08b4bc2054942d290ad04cada08e56a5214aa9892628578b50f625c22c22c16d612fe5684c84995a4095627e3295513b3142d455aa63e8498a516a244a985248b5844d8bd4951f07b13f45c03da769f8c347c2f51524a4e427e8fa865587311e4bd19)
(br 139
(k 7 16 0x18a126204224ab17327a58cac9452c251c5fd1f0da4ea3208b22420c6d1da1132753d272122204c55340a598a4ec52d13274a38ab4fc08b2753f08ea7e52ca99028f90b52413a8f82f44f95305127418496953584409395248929a23e92ad212527a1133142bd3d5449d23e1c415a1f5490e25594a2a250d15)
(k 8 20 0x4a42d44a4ad181275610ad2051f0af2440895dd1f3225c5192722a64655113e12525e9f827c27c9d25a1162b87328a4d44091523aaf96b06291f26a4ea5ea48a4822c9d93e47c9d30c5843149e9454ed1944c2265291542c29a448912a24a50f01953153f26a29276a764bd1328a276b089315654ca39290244388f61dd3b0d618a2bc4c840a920a7aa69494a0965691924c252494a495a4584489d8893145692e05f24c6442454916118456848aa2448650d60892a628ac89155248c86b1da388594935c4525252ad1f04b420cada5244a9216d544972aa0478c5a524989d0c25289149414a2045dc914a4a392f11f4b456d393148a84789c93a514ada268582a655c9d97147d4929e4bc5c54327223c89856d510a55c52543cbd)))
(k 7 22 0x38838891274bc84bd6b2b658ca29530a50ab24457a4a24a9da5213a4a95525a454174a38ab12a90a165e8bb1664fca193d027e5ea3e12f3165e89f05ea3ea58e54a4274c313114b4bc418ed2d651c4fade0f630ca595d1caa28a385ea5e4c4908b313ea188f076a7650cab052d1f28e314bd15a4f40e22a25997a644b6a761765a8cd1da1da55a2e09d3145a8cd12f3b5130c31666e8e326519))))
(br 146
(br 110
(k 1 0 0x0)
(br 108
(k 8 21 0x17eaf93e1eca98d110e31c4d80da9d95f14a3e89513627442c4daa65e8a717604a9620fa5296126a9d81fa9626a4f9430c50cea162d2a6a5612a9a87b10e4f421c2549326a29c1266894a27d3b1532765954353c4e51d2261622942c4bf18a29c5da7e0532fca08bb14e2de2fc4384a8f60fd3b09ca9e5055f07717e9f8538fe1a25294313e8b93223a58c5295917f4e4a18388c88325972d6b49890b35245756106389a2a8a52c41e44ed610c25ea9e05da761928b89714e588a54fc09c8fa0a23893527c4b96229c5daae13b1c40b589e50caba9e5fc9fa7657c0fa9d91d26a4f96213f13f574af96250d172b2d0853895162194389222a62ba50cab9612b21753b05d4fc2c5173448538c61923)
(br 135
(k 6 18 0x11e529170a890a9189f842a464889f8f25640f248a82286909a227454ccd0cd4a49c8a78215532cc8992b12d2729194d143484c93b4988b9)
(br 118
(br 144
(k 8 17 0x26411f2cc388771465885791e19225e27e93a7645c2763491713b56430c91584ad0569624e54309318616264a5629447c9599a4e8c196334451c6283ca3e13b13b49c7b16664864864a4e6182ccb145c4ec2ca4b8a52c6939430a545cd10b10973242951714623d6105196225c648c314a959560c229c28e3da3e0579a21dc4e8b12b42ca8f8b30ee1444b98f14a57c378872654b1470b10b12ac4ecb4931162648f64bc4ecc349c27e274649262952b31c0a54ec4ec64a4e568518a58b33251f11e2450d)
(k 8 18 0xbcaca3b9ab13650c1e431c990990a51531532aca5a6262c4c4c73449f92208554d3954425c4fc9116b15309926d510ab50ca5a6211e6894d3242b26888f50412f0712943d922a885593b2c45445293a162a68c915133a9fa3204e9328c84e8af14e2c4c928217a1265d8af344cd05245d90aa981a56913b48c1a52f23c14aa498e09d94e4ac05c3f97a1248f12f2cc23c1ecb312e31c628c314e2bc730bd0254851c498922104689561222a8478c211e6699218e0da15e4d92b18a0da5d848ca594e2f65793b31c4ac29cc7194d10850e69c82ec9792b13e6893923c03d94d54c9d8a6976368c93449c86118a5593212a5249893a96929))
(br 102
(k 1 0 0x0)
(br 112
(k 7 14 0x42c9f26a43407713e4fd171cc4fc52a5611725e2c86927e86a5a11e11630a95a162c41fcbb2e414a19225a5295a53422c9912215a36a162d4588abaa60731625688f316a8a4207f1654fc4f92f0a51b4908910a52fd2d18d0c647896a72264e3)
(br 137
(k 1 0 0x0)
(br 150
(br 92
(k 7 17 0x1162c4598a72762ec5589114626214f62cb12be16228d490b1344072989590eaa993d1312b2b8ad616367c17c14c6f5bc5e47f4ac53c5249110633859468b62604a389eab222eb8851d5f15e988a5857d574c4a392f5e52306f1572764c45ad4757c5ac9194b28ebf868b722ae2f4af0734bd0b2142620c21c49f8c948c9592f0a494f4c45d829431605171171171262bc45d2f27e6384ecc748c57d3112316c53c98aae12651962428912824e921)
(k 8 19 0x429632da4c49083084f45da461362460e47d0de09fa2e9e98125423c7107f29e4f4389b52623090a489212f404ed232444f54f242123245310ca4797a4e81c49d27a09145c09a38a62254c929424427c45ce097a14e13e234b31762685bca71665290a2de17aac85285296619c0b6528f652c294c915e254558bb14f1235642ecda91e18cbd24427c5e8a202694a4296d0da24a7a0a513629c5790a2ac15e2ec2f485922428a71566d52331a09329448992309a20599924286d2721844e8bf28c24c648b485b1464f4bc89d09d9932c6528a7a626945d9a22d2292b8b020b63e89113f28e3441097a2623225a4b89a24341c4bd09f1944a85c4d1604272638af0da5c47d0bd0fa48a461b104d4eca48e25e418b5756915d524d117a1713458112217a56c54cc94c50b214b1))
(k 7 18 0xa989faca09d24d3b15317e27c9f89b2fe1cd471762541564989897a2ecc502ac7d13a5e8a71220bf93e31cbd12e23c578a717e2c42f4478970fe1644a8af14e17e17a97962498558b11bc9a9328585894601b9265e89729a25625e1b993274aa80ba6941e97a5942a87518a5343e80858127e4e9322ed172e407d594bd14e17a24c9d09f28cc9)))))))))
(br 151
(br 114
(k 1 0 0x0)
(br 110
(k 2 2 0x3b515)
(br 135
(k 1 0 0x0)
(br 118
(br 104
(k 8 19 0x26523296bb96316323c9d8bb0c9ab64ed1322e04992d17a23c9129a21414e4ec9131d5149c2a6264bd0bb204588a30a34b4cd09f12911e618b1176a288b919246568939194fc0c234899056d3b49c9595d03b52d2908f334584c909725653823cad15c62426493112534538ad33232827e349324a4bb1620a54ec958294a313625c9d8c22c42443495a0b111c2654f07b2b47906286125aa48ad48cc70a30912b452cc319a0365d8b15f44ac638c31760f256a8a9085882c4895144a9291614b46688f8518a59628c92d252638bb023c692a2515690854649495a161252569192f515)
(br 100
(k 7 19 0xa292921a1512751915b13e5a8c50a48c713a4ca5a30c24c3152d29c16a8c95a12d4f4a49172564a415ab5a321814ec56a1a9c84896616a1a49589b01a54f28aa48478b092630830ae60d2ab84903e8c25b46391728a9d85153b1e42764b94b47c5148f89b13e48cb52b43152d06f07d2b46292d16a4c8948ad0d25980c29d84e9261a41a52329656847cad27c628f69083492718e25c484790c75b449d45139214b1)
(k 8 20 0x31c31c15c4c95a3340c713a2144f89b26436aa216231d390bb0e26697a1362b4b5464a281264acc569c5a89d3325f44d8951120b32d4be84ec6912652c5292b27427ccd464409290498d231c26c18e1e84d87b27469127244a284d02865da7e2f87102ba76264a28f648c4489718a4996214a0c98c258a9618a4b87347cad48447c18e4848f8ae8ca2a09d0584894c51f15a17d464c70ad94b13619a40a9219424c4f93a0ca435450a4ab60fa092a4a566384089d16156c4d85143b52c594c71194351f4841acada4e2ae5242a6a885f464852c49494606393a5e8a52420d22f4ad16a4792d)))
(br 143
(k 1 0 0x0)
(br 112
(k 8 19 0x57813e5393a2ec5c84c93142c2628590a8b8514bb3445cd3505693a42d0d10d10d16a319712ba4d5570bb0d1514ad8b928e27a274e305c9328585c88ba7a10b214d144c5a45d8a2a165242fce34352d0c90c7a4e24ea288692d27c57a16544a3886976176a9842c9f5242ed3f12d0c942ca894e14e9c893a6a4ac294e323c4b46890d09d25a4345a89689f16c22c5d0ce1c425c7b12d5150b18f1325785c8c792d05b2942e4af081514434c942ca995a2164345295326a58842c81192a88a309d38d21)
(k 8 19 0x28225a4596b29e29c434a5048a1a6885e94f26210d2f52d09134462a461a29f8a0a7247848c53c4a90d2f4ca9812764791d214588b916f1534f43252110a3151705e85798a478b117222ca0a5644c4ec8989313b32444c64a7a53ca1868a564b40932c669cb916616345cc90933145384287d17345c44cc514e5056f2969d8314ab2bc969460b62ac96a4604acd11164a883514326858cf8af2166888cadeb494114144c63885a425ea2a11924612b2e49d24c1262ed170a8af28588b8a590b575191475042c68b95d2965e55512a56c2ae2daa5a462ed2b1470b690b16656c4d8e6256c0a4657424d3912b2b63791753c26c0b948d8f19c9fa865e851c4c52312a53c2545c9392829597a1d44649d2bc99)))))))
(br 86
(br 114
(k 1 0 0x0)
(br 110
(k 1 1 0x115)
(br 102
(k 1 0 0x0)
(br 112
(k 8 16 0x1622d44e861857a725d8868a3a2e9688b89f2ce56c2e5271395844e49386d4ac5944b54d2f65c4c99672ee56ca9a8a08951498a1a8584748591310b43442c96a564fd4d55c22e515272b617258a860a98a515e2a6a7a6255c24c2d53b53453d7725a8588593928a2aa534ab9720c2bc8a6aca9393f05153924ca992d0aba7259cc99274ec42d5127ead85da869084e8ada722722752d1392d4a689a90d22e9d850c3d89f49cb695e29a4d49693955d3d)
(br 92
(k 1 0 0x0)
(br 133
(k 1 0 0x0)
(br 150
(k 1 0 0x0)
(br 118
(br 156
(k 8 20 0x4985f47d3025143b8349451e54921a29231c9590d0350c721a3087743c8b9270913153b0690c598e3e89f9230a8a7e54ca38a386748c2c4b4ade48827b02132a683d8bd15330c5d8971531329f8fa9383ea961622d459a2e27e53491a568c8638a3831d49256c5a460fabe89d9475848694f28605ea323e8b52b64aca193d2ae10424c6185aaa6868a398124690a4e15f1654ed210f2644aa93d0e2ac89192145c16548c499351a4a79270692d42c49d05a256ac831ab08d2434a1a422b28b84ac20458a46a495930249c24624d5b4841e4c527a3ea1e16918156d0d22e2cc1622145e87127a8788f0c0a1e3c95548c23c3ca422b62765952329a2cc5796aa29921560fa9181e43ba92909554540f22750f32a27e4852724651529)
(br 166
(k 8 19 0x1491764544f85dc5f48683ca923ea4210444da927427e2f90a11948d510908544908fa4ea3210462a4e2922428c913504a2855d210c095622a3e88147c162908c349c3488fade54ca28af09189f93518e13f5852b2dea494545449d41063a32a8879214d10792240770f431d750ab49c47d0d31a3020ca68a8a0a183e9187727647c9589d91933e9393a9084e9232c244c9a93d28aa88a290a64811f49cc310259448c6922e2464fa422143896a0ab17d0772d2256938fa1042c5812744ac3dac2041324b514a9093d0ab344990448bf89d1230795b52732449c9922a28a5da42192a8886a822150f)
(k 8 19 0x4e852d230ab49c5999222e5d89591f4544ac4ac58a9649c8a912176584910410fa2c4994844286492704e992a48911324f42ecb793d5448a94143c07b1869392b15952d212de94825612b5bc7d0515b549454ac93d282079454428f654c30d291494fc4544552949c4eca488791714948c7b11f1e41a4948af4552101245d92b21e4292108a8f2ad93f52448959064a4e0f28a9212b2a89295141564a51521e062a4e9090f15e2f41162ad270d2a887b1275bc910b111e4294a688b094b27e242a28b326a4f4b5)))
(k 1 0 0x0)))))))))
(br 81
(br 100
(k 5 15 0x9f9212625249595f0890894c49e89692a2766289da429ca2e55ce329e48c8f90f0af14e24d27)
(br 161
(k 8 29 0x13e4ac22cc300f23e9626888d25a04588722ea59472ba9098a186528850a492127e49c878ee5a95654c2ac30c1572e65948f90f624a88ca09311255a2a0dabc9626882491e1125aa8a08a2b6514b0a429c82d22ae98912083124454b6ac25f42c26694722a909412de4c4a9a921215253907110a194ab0891f43c93d2c44a90208f1564484398a09330c628f22629c9221855249d3b41563149c8b525a274ed2640bb8124c352ca79274b4a2852cc328e29c95a4223e186908932ac244af12715e21ccd3b409692a619da8a897162688b54a45c8475151214ec5889da7223a4fd492ca719191ba3940772720eea48990d20e28c96a2bc4493a374688b917e38ce1)
(k 7 25 0x5a9da0932462ba2329197349c2055712745c9e8af92328e51457d175246288ca1a24657d5b0a3a32a5830c55a560af4c42ee3e8ab18ea4a462469389198a435213b414548c8b9da8792d276588769ba44c2c44b53d15e24c5f9c24a413b45cc538c5c8e5)))
(k 8 26 0x2f4d90a893a504589232621e4c50c50ab1a32f51714f42c57885a562aa6ca421b28985344e9b21c444931246a485441623151d644b09b22ac9490b2464c44aa7a7192716a4645c81ed210771724e88d10a24e4b85c8af294254959b27085c82c94a9690f04e8f6364c919a3740af3252122e1229e895090a466289ea4e55417a389170bd1232552d0b131413a49cb10672862bd2322e90822e5e891a9227624d21324894c4334638959920cd18e91855a2e3e84286053f26218e9188913e5e95d13133431d210c70c72f444962938989212d5191214a412252490871324324890c927ab092918a5550f1ba768e5))))))))))))))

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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H1_R1.H1 := by
  intro c p hlo hhi w0 hr hb hs h3 h16
  have h1 : 106 ≤ p := hlo
  have h2 : p ≤ 106 := hhi
  have hc : p = 105 + 1 := by omega
  subst hc
  exact one_case (by decide) closed105 (fact_or (redAt hr) (redAt w0)) (blueAt hb) hs h3 h16

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H1_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H1_R1.H1 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H1_R1_H1.result
