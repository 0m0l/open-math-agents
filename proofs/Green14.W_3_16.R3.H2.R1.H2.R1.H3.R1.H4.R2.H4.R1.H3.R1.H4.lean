import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R2.H4.R1.H3.R1.H4`: the innermost unequal reflection pair
is p = 105, the pairs inside p are folded, and 3 more cell(s) are fixed.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
The reflection step (`foldM`) reverses every lane.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H3_R1_H4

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
theorem closed104 : ClosedState 105 238 ((Nat.shiftLeft 1 104), (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 133) (Nat.shiftLeft 1 118)) (Nat.shiftLeft 1 112)) (Nat.shiftLeft 1 114))) :=
(br 116
(br 100
(br 117
(k 8 21 0x15715124d2913a484274c51352925d93b0ab47cd517e33c5e94527a18e9282fc274cb0bf514bd1322ac438b304d97e2cc55a52059a522ed3d156478658bb25c2ac9508b29429211f5745d2da628262558a517633cc79732a64bcc527433c8d1969286789d16612e5d92912a9086295a0bb13a14a8fa4a5146296a3550f02444a44e92e314ab10a2526384e89d92a2244c9132ec224c309992e569aa494678bf17a9685f85f8a511a49d2527624a5a89315a5545e93525a45d1b)
(br 99
(br 135
(k 7 20 0x8d11e224998ad0da2721b448919252a887d2422742cc718a72765a82c4b30a88ad9292ecb524604d4a48914e274678679291191cca495a2822344289d15a28a214cf4849fa2615144c274898e314e33cad088aee5da4e16212344cad4c423444c5d96a254a39212621e46793314e49c4ea4a17616e49ca497d2522351327a4cc678e313a4c4914b42c46782d4488cf14e46ada5141d44e8b52ca494a2a861134b47113957c8ca1a10d244d5)
(k 8 21 0x9491ab7812e94ade96826a10e54d3733c538b54b4ab91728e56a2630c38c5a8929194b44ec8c8b61e424c911190ec29c719162742525a8125294b49285a9ae15a678e34440d719e9694551ca886793a95828e8896629cbb12b45c495210c58538969769794b27e5ac16ccf5442ed8312d2962749faf22465bc9784d54d2ec2b4a299e485290ad38c4d54709d05699e96a5689a4e0a718635d2916216c8c94b09d5bc9589384e927545212b624e899aa020d27444b50938c34849d9192aa4b4d51ae9981ce4bca787d1294b4234a78be5a893a7e33d131aa30d3902449d91a2b4a70a399e4fc2356d44ca285696e8680fa9693519e4fd1313a4849282349f919096a264fd8d2d49a89392a1b44b49d244ae8c6a2e4c42d51127a0bb4d48ca1a21a57c8c927242544c312d0b110a10a719862d49a95a10a14f2149293d5449489111113d1a449cb12d42d459a3216a1fd3535d1b))
(br 78
(k 8 24 0x26d231250fa9395b1132449f87f32c2444d93f4ec5188704451926c03b23cc50ea02b83b05f51444867aa60bed0a4a464bd12f17a32c4a9250c504498a4cc3a8495149e95d50419e21c5f91b17c4b8b49022b8b14c44949196a4d81369898a3e847cc513f4b49143c244d521a0a744486867833c91a7a4645b4514cb14e86936222465311aa87a760410412f42d233d2549d0f26235521007333d452f49b0fa10e2a649d2d0550cf04088533c1d422c5725c1653106f2252526cbd43ca685d41d45d54516a4b88705729c19e20af68791f4346a891887a8a4b49f94d0de62a265d814eae95113917aa292125211e29d2508d49ccb0fe21c12e92a2228ca5)
(br 93
(k 8 21 0x4b4852f45a93623227a15d24451494a7a9885a87d0ba88806615d7d2ca1f49b08a9698a08723c538b696a16a252a4848cb508a42a5a0bb8cf54d2d2542ee5a9432624644a53d0fa4892105dd2d02d25cb528aaea4e09a25a12e5a85d49c26c9392125525098a7a24e46cb52ca5449c8515312364ec2aa3214312d23d4512754c8d815d3d2d5211192b66284b83aade1cc3b87f19e2d49f822c2b847ad21fc3984b8694c41cc3b99e42a8a46c30a4a5e82522cd5d49cd543c0870892dc5996a878438f210f2d52117e33d0d086a3e0b704486956c29d230f62cd2d053a1a6582552d24e3687d2d42825f5253143b885026c4bccb4341f42f8a98a629c4a43685a968851c65a92e878cf043d2525a1dc8511b1c6538b703c90d1252d50f0891dc9f8cf077214730cf08696a5b94d26a3e84fc9b04b8fa0fa26c5aa1a2822dca3a4a25a8ca1e49d212f46aa26113314c3)
(k 8 19 0x21ca709f89744c8b0f60d529c4788528c44c4346912729c5e8e621a3e89c89e90d23e254890892f453d270c52cc2445f0f624a4b80e6314692dc8f92910a46d1326c29c9680d25b8c54b425cbd22458956023c5588b2f426a7a4ec51d0d11a28e348d5252538852941629686b0ea1fc26e45cb116e25d0d10d1191194344349b11253c4694a2469694e12f2949112d09b4a5270174b112e93827a1cc949112ba2c5452942e92d21a234a716e9284a4a72425d4b293f2a20da2c43ea8a2242c52d04d8a529d1f44ccb08b03e8870fe2249b11e254b110d29421a8f94612d57cb68b706d1cc5148f07f2942a62955f47c2a6ad945544a70a72a247c93943146445330b731411e62966738e3)))))
(br 144
(br 106
(k 8 23 0x4992344c8e98e096a3a878c25a4b18638938f2a8818c93893132488c32b647497089a6a232a890f5944c4bf08c8c311a284284550c358c30c692a218698861a4e1161cd1d31c43830c3d95a43c1169190f2b64b4a71762fc9133c048a46ad85d2ca544499764e8085245512869891926a123534aa89d49d3310f2fa4d44988714d4cc24d512d452844cbb0bb22653a8e16a14228a4b45bc831564dc87a2612d2451d14330c29a8992723426e48d131371869384b5231cc3e9554d44d461945544c74a44c51f057cc30fe1865588b12d274a71262a449cc715a26a18e9788f27e29456a6604b55f062a394e27c1549d24e5e8b5859a8e1472f54311924c319330772a40911844c8774b4595754d40be96a525d85392d1470610ee9a9192864fc54854ac6274bb47ceb)
(br 136
(br 102
(br 108
(k 5 10 0x2949b81fc439565995b24624e18e5590621e4782c65ba7a4684d88f29a49cb5)
(br 93
(k 8 20 0x49c1568f91d27650c2ad130b51bca5836a4e5b92d1452fc69a7e27e1329992713713f4cc11e124558992d29f86313e57c1a4559168f8d325a5b92e0d34fc7b0cb0ab50cad91302ac8f2dcad8a292a50c69a6e12642a4626e5982851317f27e5587b0970751424789995612e51ca2a269b89189493e25a5b89d32c24c1fc9fa2623cb51470fe4d4bf12717e5998e13e4fca49372362743f8d324e07326d4308f16e13a4b87b12527ccb14311b2644b8ab2fc2744953f47c26ca19272cd0f)
(k 8 24 0x9b945052a7613713e5b8b532d6305953713732c4fac644cab29a57c4dcab95b1655144388f1365dc9d9271421564f90f5041432b65b8ab0ee4ec4fa6e61827c9729ac384fcab13627c670a2a7e25cbf05296e458559ce15615605597eb298e43d5f32a254a2892a8626c4fce723e27612525c9f94d0be48c0ee5352527e48c388a18ca469561ce2549b1426589184697e5189290f27a214a297a0e216d23457c652fc4c94a49c26421e5599614a2ca9997e23e73952132568d30a088514222e929454f42e8bd0298ab0fe9e94a14a93811a9e925594c72cc9d0c70bb8b331c9186391e16e9385985ba6e4f88d97e948a2abe1a629629a96896a7a26e5fa5257c92a2e2522465b8ab17e51caf9852d273832c69a6e0834dcc713626e11b5b4a518e1d45951d27651cbf11749c10c8b89198e49c3685f0d32948f15f17e73a6600bead96e1dcbba6e46c9717e39c2fca547c93)))
(br 108
(k 4 11 0x5e91710a4ec4a89d16a9290f04eade938c7)
(k 8 22 0x4d82152d1411d44a83c8ad2be14213615250d452b450c9d0bd1f47509b0ad1e4508ba8fa4aa3a4950f0a19364944c97e28e93913051d3b1770658528b329d5f51428a5296e2ec25a51c4f8a526cab9370bb21c0ea5e8a5196614438b329d3b4f50f0cb49c499132d443d2913b4cc4fc0b525c4f8a1146468bf2745598505f5a44a4b30b324c18ccf10d08ba9a5b42257728a4fc9d927132948bb07f1765691d26615a15a9190f33c9e8e613a4fc44c968b716b4349593b24e948a390d24e5d859a7a21a6786792b28e2ac5a9270ab2ec9993d2b433c4ccb28bb2744cc48c7521e16e2ec87aca5689a8b74f427e5591a8e90e12733c33c5690a2643f8ab14e25c2de5391a15a4a98663813c5496a2b414d51cb527a16a29a9291d29451d2329c13e0732950f2464cca756c48c24a5aa1e25c939766985a82343695b24e5f4b50fa5b8bf09396a5e8a915a4ec4d444cbd27a294bda364351f)))
(br 135
(br 142
(br 103
(k 8 21 0xc120c4d9131522aa0eab283a927514bb09b1522347594e32c0832544eca08e71d4b6826c3a8721fc174a92cad083a91a4e854a1a0ea568598bb1524345683ba8ac4846a520ba10d1dc75196288254871d60de254bb2657d09e85b2b43594b0a12ec6588b10d26c2eca9146304b705d0be97629c49cc71662fc750d22dc0ea4ea1a2583989b9431962ec598c10b713d1763ad4314359c8d936136898de5e83a8ad863a86b78650608b715ab7949226116639312364a8275312ce2b6b09552964e4a4aca2be182ad8bf19650c13a6091b18eaaa7a17631c4e856c752a46583989b2f41764f45395a5b84d8b725427ab095f2ae93a8a91813a5e9373ac50c8b22610d3ac4594e1d6548a327a32c598ad16e236165284a29a54a42264b86c53d0f4939910a18a96c4938a19a3236d09875549d304a5)
(k 8 20 0x12a2ac26cbd18e16d2a4ba94512a0de5ad432f634d530c748c1a44ec3493e15325c3789186f29cbd0a112a2e8c217a5b4a30c709b2ec2f4738d329c2cc3ac9394e2fc6594315f2f628c5843a9412f6669275542f4bb48c27c196aa87948d450551ce0aa1ce3a8bb48c5d03783784f9762fc1bca70963b83ba46524750c139d7d4f42f42f426c669372263a8478ab25444c0ea9e8da48cad15335628c658ca5d96e01cb6239c5f89114e0b65993a45c34850c50c938e72745b9821ac1509d1fc234a315522417d32c9d1662dc3348d0b31fc4487a1ce288559420e66994a15613a3a8950a717e2cc9b16b49c27c5f9491373ac19a4d92716628a539965284b458c9e92d32ccd0c20ca12d25cba88b234b30771b4508669462765283490d24e25ca087d11a334969822b4b709f12d15a5b82dcad13a27c9b2ed29))
(br 148
(k 8 19 0x5a86096e16a47c1329b97b0d9524b70a51b214a14ab192d2dc68485058ccb13b47c6c96e5a827c8d10a264224658b71b2274a526d3d334a88598c719e3041565a9363343340d254c6592e5741b4bb1825a84eccd11ab296e1ad2d4b28cf06388246aa205da76b289d2a25d49944c2eeca9a528230527056c9b1274dc0cbab620c890993653d2dccd2925455504fc9b5b45d8418b507508f96e32c5996a2649b07f16d33c2d4b70a76d4b284191216a4e84e99a5282d4b7132baa760b512d2ea4496518725a6685288d1465396e16a2ac4d85296eb6851ca533c2d46784eccf2942945395d2ea2b42e88d19e5b8990b71d4b2aa216e13a33c5a8a7234c70b68ea0ea5b97689a1a3ac182b289916307514a16a5b8898d2b686589b2ec274504c149caa85b92d09f49d490224898d2982c48bb25a5ba3e66859448cad30a2751354545)
(br 160
(br 94
(k 8 21 0xc10b544c16a4b92713e0b512e8988f1270e64d8cb2dc268305132ac1825b8ea182538bf47c0ea64ca71273053d07392716651c8994e5182f849d4718256c9b2261ce8f87317e4e81369d93a4b48d8b2a1a2dc2ea4d92344ccf06f096a8a0e65b9433421362085b90d1f4494538b71741f54710d28e515230b715331646d2d1a5130b54f451c3993d49cbb09b04505ba7e5a460a3e6584d8ea23e2dcab14608f9563f9ce2aa47cbf1552cc21a4d88f16528a5549283ea8e4f4b724e274305432ba10d65c25d570ee4f4a3a5a2ae51d1b2eccd0b29455ac594a288d24ea382eaa1a8e5b53d246758938b199a3acd9)
(k 7 21 0x17d0fe5b96a2b4494cd44c5f848c5b99a9e88994e09f3352709f3ac1654344345b8e62544ea266785b9b215a1760c710ab291f43428a214bb1664ea264946c85687d3ac93827e3785b11a2fc2fca32368f8a118e2a4558ad05b8509369f91b2ec51c7b11f15a2ec938adac64fc4943f8552dc9711f28e7589e94322617650d5b48c3acd933499))
(br 94
(br 108
(k 4 7 0x3344f4b71374ec2dc66afa2ec938eb)
(br 178
(k 8 19 0x52a7627604e94a9d9190ad94e4d8ab4f49696a21a13b26c0421563a96a5289909b224294a34f5450fa14e1a5310a55444ecbb89d89da1a54c9698226e988a297e8f829451c9b32c4ed5b23e4dc14aa2b4a27aa588692e4c49c99e2a60514954744c21a2754516a1455449285b8afa4634ea985b87d4dd2d44c274508919164c49f8c112e9e97608d11e5989f1320fe738bf14a2763049183eabe5bc4fd7b02113132c928a9a264dc62d554b42549d2ec08f13a5d88d57c2d4b722426c6589714a2fc2f62a65f93639d470ab28a4ecbd95f18205114ac48c12f6a996e8f89684b4b703e10c4dcc113a5d896aaa24646ada668a295f09b09714e5fcb39532460cb51c918ab2355f4f4eb)
(k 8 19 0x24aa293113b1ce2b69294a2b63984d9461444c84d95b08228c98856d5318217e9d931294312738bf26205f91a4b5a133428a1cc9d96a1ce45cc129419a388796e49d04d2653d0970fe2fceb0b734228a1127399a16a294738fe28c2946685ba8a4c4bf14732c294a715f136274eb47c28a4d8b508933408a29c5a8972ce4d8598609364f9510ad96e4644fc6f1455451354ca38ad87328e11326e51d5333451c60a762b8538cd1ec0f6a3a6204b93e8983d8b733523131276514a8a5e27a75976136294a29310a50a5515890a54344bc59c6f2ec4c84d8e60852da2753d3accf)))
(k 7 18 0x15d51ca7166304c696d022e5991a16d234bf3345a89917f13b4dc65a3e182539191a69e8598cb3645688f95b2a21464f41522fc9d334538d31d6a385393145c4dc989533644c4668eb1a62fd2f4942d42be3f96ea287599e1d634c23e5f8eb1a639c29cb715a2cd3b0a717ea89251371962dc2dccd13b29c598eb51c2a4668b71663a8758d32249183593b11a26c10aa289d95260860a462765684299628a5b8b3226678514cf4bd0d)))))
(br 134
(br 115
(k 6 22 0x2dc6385dc9189b3349789f1862842dcb315612e2cc9323e16627e2cd4713226c9193a18e24c469469489f89d2465e822c8d1466791b14a2a4538d3)
(br 143
(k 7 16 0x4b0d08b50daa0a7e0a3186b19132942d65b8519296cc16a5b92651c19ea294a26e5faae136056d452f42d52914a5b9630cb2fd5714326e19616a4ec9686598110e5596e274514bf5044ed2914a9f99a2761531194eca52825d45a982535330c313612e2849d8a18d096e4ccbd0754a44a4bf3348c97609722613666a823045a88d14a1825fa361322fc0cf57d652f4c785e9262cabe859547294eb)
(br 103
(k 8 19 0x5551428426646c9b4ec48d13214a6814217a46d57196aa8aa8e825d451942845948d32a51c94846d1d1965f8b28ca17ebe85e8cb30c89846cbf4ec2c24edcd3726545948eb223220ca4753f236a29292fa1468984b942918b1ad21572ca26e6584ea5e8e86514230d55099a8e25c978c32368c94a23209b46ca117e21cbb09d850ca113a09d1d4aa91a4395f0a130d1d2324b411a51d1318210e5151d11d2754125211a16d28e94a26604a28469324298e14a28259446553126998639334eca6826cbd48c2d629537137594be94d18e19691abe14a07f4dcbd3125f51b14d14a5f44cd6551ceb)
(br 99
(k 8 16 0x5b97609592ebb84e98256d290b70cd50475a6619aaf82d529141595231332260ea614ba9554a44ecc30bb3ad4704694e2aa2d420c2dc5a8633342848d24c5b4a70b730d2906194eaf8d22261331fc8988d2ea94899abe26e44c9495f5943342d466a524faae19a13a0ee2dc508a9252669321a42748d27a9f8998a38934a451d9528a1764a461b1248c4a4614c324abe894947176b2a5e2464dc9e82ed4308d0d0a664e8b70752ec0ea669269baaa142123275554fc2342dc32d4355529137137594aa95f0ad9570b74fc60a6e34d335d428613a549764bd4547423a468a725251c5d4750948999264ec7524a51c4fd13274a2844c8d2d54d)
(k 8 23 0x11a0fe668698554328d316a27646854aa69984691d276b794a2462586f123276a8860a821333043a8994a49d1232ec474b708ea665f4a8a3627e2769984d92914b0974cd430a52a42964b92916ccd13319c5d8b3a3634d2f08e9825146186f1a648ca7099a760c14ed232562525952f1865142a4eb14ea397e14a28228e7588d1869984cceb29cbe8b69411a65740cb29449a662d6a188d0a734d5528a16d0fe998a71d6b2a3a23a5d84cc9193f29428e9999a94844cb52aa5945388983b88992666aae0c14741d45a9269993f1130bd334948a90ab264569251422d4bb1a65b8948bb4bd37)))))
(br 148
(br 150
(k 7 16 0x4d45a8618bf9351492d4c71d69b84e8b51353342d45992616a538eb1764f84f8c70cd16609f5dc934dc568a71765b85246694b2da8b81065a96d0cd2251714e16a45c4d9451372dcc11764faae04b8b3334558a709d2b40b64696a3ad171bc55c2d46912a27419626a5d89b27c25cb2935149132518b52dccd1d68f8638b50fe73831c31c8d2b48f8e733d130668bb1d6898cf16631c5f92f28e45d1b)
(k 8 26 0x3f8e705354b31c14d2d416a32c528a1292a693e1232dd3549c4d413e93a46b799a15653827cc70cb48ce744c39c8f23a23a49ccf0e74bc9f813ea094b0b30b31655345b8991564f87f1655045051d09caca4e99a2b4182b98cb19a274b544c44c8e9235242cce745c05b98229c528b31765449393e1820ad19a6394b17654493aee574528fe2d42dd2312309198e2464f99a166d08a50fe12645c528b718627cc14d430425ca533c5b4eb44d3717e12331c73aaa09508996e5a9172caa08a517e39c9b849cd0a6e9aa3e22618e7391746c234348e71232941ce6696a47d3d))
(br 137
(br 103
(k 7 20 0x9694528246c26e4b89b8498ea8d89ba4e2a2254a30468e64c420c4b8e72945b94125a32a6a5e816f14a24c7518626c98a6a134bd13a5685b8a2896a6a13a52851a4629673ade8e826c4652d0e65e89d0c1474bb13713513f2345d4a182644b49113430a6a03b4dcb712b60cad94113a8e9192a2568a19412a2234e724e51cc708e825c4ed2d0b348d1d29a464a095b2a249ca398e568bb0a518e4e95212e31d25)
(k 8 20 0x5047f24ea389f02d4509192f44c83992d07d1d44a828e4ed450994d551335372ecb715f45cad815c2f45146532c398ab3345686093a3ac1dc9389a91b26c549760972f4b509fa6a07313a4b92526a4dc2753f33475a2e0c309a97a24cc104ba363341bcab2ec4e8ad0972d45293e196758fe15a2d48705ea5a1411861565d8b52f4c11414942f4eb29c4b42ec50807325c890972d5452ba9683eac25e89514a1351325585d89954c0735145d92e27e534265452a624cab1455ec93a8213528a28aa9a82294b512d0bb2ae5592757ccd04b5652ae49cbd2765044fc58c4c99a2849d825c55aea264bb13f2d4528ad4d5372dc5049a83421d4bd24e9a92d13a609ce8f91d0b50a592d4740be282285510a1196a39325342dd1d3344649d03f8565a976234c7))
(k 8 27 0x6f48c2466c93d534928b50c1474c70a699a2d4870c723c1472665a91d31d35065a6a3ac5994a1865e88e89a8a697a33429d1d49c9714109292310e504468ad262b282d4d914a2ee2be919315942ac9e9321b2928b2a666692d0ad14a8e9354dc23a9b89914a51427a6589aa6e4aca38d923c5e85aade1fca0a4e5b89e826e528b512a9392f29c9f0535332944dccd1765f93f12f1354cce716524e06c96f2be2ed4d0c32f52728e5952525a31c4f92f26a2fd190a529a16a2952519a8f824e3ac988a699a5294108ca62131494a18831664b9271d65e84698e39cd923a17d4743695529a5bcad95114d494428b515a6249694711a2648f9410ab2625e94e1431774dd1d18e3648f8992ca5045ea6617d0ab2b44b53729d351412622b4504cd0b32f48e93a8b88b93504f5172b68e8469ce5389d17626a4ccc70bb08ba6a2b4668e74f42d48d1b2be8990cd5048f88f97a8d8cf)))))))
(br 136
(br 108
(br 107
(k 7 16 0x49c5149491e55ccf95b1272ae8d94325648c928b694d2ee48c4592b2b69b813d4eca3a329b861d1949c4f4ada5611e2ccc71374955f09e96928a4481b5275344a4a38468b14dc2dd5f11b0b54dc8f2956f1272ba2564651b28a50c9e8aea4a24e4dd6311b24e91a9e11e12b4a44196e34c918a0a4e53c4a49ea862be49c699434944ec49c8f54ca289288d2462c210cb724e50d3712746d3f)
(k 8 21 0x418ab2864fc13f15a5a93b08b5143c96326213351451443a7e558afaea252b6a6e669552dcae90f12e14a2621162c64c5192dc1fcd32aa628629311a69f82464fcb71a632c59a6e53cb50cd0c516a8b97a25c2944ecc503155b1632d49b10e2ac22ca513f2769b89da865b81ccb716a6582cca517a2d44394e25d0f4f42be53450cac899a9e58c2369b931514ab11e6695d23243c31448c8d0aa2b4428874f4aa8c331c2461452ad3f16608a0cd1231949e93b09e89a334b54dc4ec6d2aa348b129419a1e5372469896e05b92e2f462a6e6182acc353c4d858cb518614d14a5a96e25d271370a52dcd305993733411e1324189f96621c20c9b16d1bc5a84189b1e4cd2dc4b8a71592625d85993116254c5da9e11e4dc5d95349d0f04183d929246878559662464999a2c46189731d25))
(br 105
(br 98
(k 8 21 0x1372be2960572141f4b10e65bc4389894e1125484694a2568e8a292d4cc21c3993514e2b652a7a08d20c224a30a52c4438a730d372fc4c48b92316f57cc711728a37807f146528850f62ed371522d4bf15a26c558a723c4c408927a9a87b262564afab64749d9490892364f4288b54ac8b92301f53556c9696f514bf2ca2ca6393e11e2862fca2ad227c224558c716515b59c4b53727d3113d25a5385f8ab93e4cc494a494556c8b96748c4c4a18891b413e668ad09ba4a4788b839aaa9e84f93705123d1d01a51d27ab7839ad2234a711d2a4a543c2665389f14731d27)
(k 8 19 0x5aa868793b1532ee9b8c71250b548c9a93114b2dc2a4c318e4b5471232b446cd709694b236a38a545c0c74ed4349c2d414b4dca497e5149e8919aea389ea362d28b92703d88d25a46d5b43c43ca694927a56c9195a0e627a9b94d24e5285ec8d92b2946394d474b105f99a142294a282b91b2d4478ab0a5475371522b416a2b53711767c5f96e08f15a5b93549c32ce70a931c6b8a684dc5b96a9692705496a49cc712e2942951d1ae5884b44dcb523c4945aa4e11e638d722e26e25a8b85a99656c6b8fe25a48c2d42aca52469296d23a4c456a1e26e5f94e998514aa92526a2144f89a96a9b89ba8613e25ccb05aa4e2628794e12619a48c9f2fcbb))
(br 135
(br 102
(br 113
(k 1 0 0x0)
(br 98
(br 89
(k 8 19 0xa304f234514558bb23c302529414f42052d05b17e4fc3584695622ea08fe0969525593b0fe2ec8708709291e4f49192924e46cbb32e08b93a1b819c8510223416c8b86e20c9d88628aab86b06b21c21cbb56c4940ceab94314f21d450bb27a494c0a6e0ab26e92a2e49c7f033ab62ec1dc66d3710e9f898b0a2b62ed7b24e24a0372341fc810ab21ca0ab68ba5a4f854c20c8d274348a931c07f2349f0ce2ec11a2049f2745f8a90312b62a4a50c091a9e84698e8e840969026ca51ac9d8469569f811a3f8a31024ec32846a3a219470ce515630ab4b41b4559632b4b7)
(br 145
(k 6 12 0x9383798e1b48f0ca12d2ecab14a23445c2ac478a2a9e9f84953f4b44fd432dc59c9f906106738a78c713124a5045aca0a7ec6818ebb95728e9f8b751418eb48aa27a504b3846a3a8d8349452b617b56c5f4b4bf)
(br 82
(k 7 16 0x1b1332694c08478ab5a498929032a7e0ca4fd630ab2c6b4a8a05b56c5a410ea486b5149d89b4fc5a41a49fa8a695750b28ca4e89b92946cbf01cd532de4dc1e88f1371b40c8b493a0e2c0a4a1643492923446c398ab0ce2753d)
(k 8 18 0x4dc5f85192a5b8a90bd95628c28c8d29e1ac5f98e214568bb85d09b96e2fcb3ad2474568428621061dca926413756cbf0bf15621c8318e4f85f93b2ce2551f13f28a2e25b91b12a4d8ad9ce0954fc4fcbf2ec4a44742b65fa9e2d53d0bb11d0bf53cab16a9285d85f8c71a367c23d4f2c656cab4dc0ab4f48e97e4949b23e11e26c2049e96525251428a9291d252c484d9171acbf13747c17e5d91f5dc4dcb398e58c9f13718e2643288d2ce25a4193d2b60a227c428929470995942152d5a40ab1764cafa1949686209f2744905145110252c3593d27c468c20620ae13a4f8452648e84291a5197e13a8f81569f9761945188d23d3111f39c5f09b05128c0624d8e724a9f82a9762a46d))))
(br 93
(k 8 20 0x27c5148f0ac91d09f8ea54d5f25c2849f15b23eab8bf26c53c23c9b26417e2cc54c971230ee4f936b68c726e13e5ec2647921c1dc136274bd1324b8871960555b4bf18e3185e8e229e55827c5990e4dc3b84f89925c2ac4f98e12526e4e97aa1831c8f0bd11f4749692910e4b83c93e25a918949669383c8b88a215316a47815455aea2044fa3e50c49c2e66394b2b65ec4faee6592e1bb199524968f2918a28368a313e5a8a292e0ea4c91d0968de25c3ca4a24a2f48107516a4dcad0a28ab47c9b9310da4a4954fcb7)
(br 78
(k 8 21 0xa19452de26c3a8a2a7a1361c49504da8a4941d4059374f44f4712ac2342f41fd4525c990972842c6a29252a44941d42a89284dc972a421d430e20ae2be3ba9e999562865088f31c09b9252acb7854a8a4f53325ca509298e948a30a92b44942be10a25c3aaea3b2a297a2866385d47559452a7a598928a184281b8c24689b8594b3234cb12515b1d42ccbd18c1fcad14a9e8a793711e63859a4e2a49f09708d26c24a4b94530e12e3385489b59c4fd3709b92e3f95612e2debd91e2951f0a989baca05f4dcbbb1a6942acc71875bc54d2d49427e92aba1310614956d5d45954104da624dc52943514286234ae96124a6444d94a8e84cd4323a1142a825c5997a4d84cb2a136b285b4a0aea1e47501c491a86be92d51452a7a0a18ca5293d11a1432949b0a54c412e92af610e2ac4309da8a91a3e0852ca25c5291a9497e27a31ce7)
(k 7 15 0x1cc4781a4a512e558cd98b2863b85b81ad3f56ca197e12e50d6b09f13d1545153f0f29d85057b26c13f12a3689eaf65b8a11361564f8bf05b85b91a09c2b94758c5092713f1e458c9393e13d2529f8bd0ae4745525c23c5f32c2dce7)))))
(br 142
(k 8 19 0x27e13f2ac9da8a19eb784b4b78504ab0d6465332a45988b3142c45f8cf166ae90e4f471826c1361a8a109b4652515209403125c5490e2045e92a4e85583c89d27ead8cf1c62de04092e21c9d0e646c951654cc54c451c64da5a1d429c112549231664398a19e10227e62a5a2f4569853022a4368751f40c212e1e49392a494254928b792512a3087926c9d0eaba80ea678289561141d46286d264a91621524a84c821c614644647115757c25d2718a0da2cc448b12a421c1f4630992a47912324e33c5f8a70de4d93a26e044aaa3093a5ea8a5d8a5)
(k 8 18 0x1b45498a25cae8950f22aa0b753c4285953125412e9897a15351c7192949c2b69f8988a72fcc54b43149d821428e9389754cbd0972b52d1520a94b44e97e1e545093825c9d0de4fd5d1472629697a2a43ca4a4d811a55a3e29c09e5599623c32d7709b14e8b84e96609d2c52312346c1122ec4eaa652417a27496a8a9189eaba2cc10ea4a7e9d848c17748c8d8b8a3ea297a2c53d1520b31c40ba2749b0fe4645b88d6c45153309e9750bd61c2c53f5158109e89d515990cb2a52515d4a4a50bd2ce4dc0b71ce58aba274a51760ca598c525216626d2d12d48d272d42a422c5d8e32665d492a4e0552c4678872ca4b54525228a9e821c264bb11652c21ca949cc51271272ccb50b34ecc7)))
(br 102
(br 141
(br 113
(k 1 0 0x0)
(br 115
(k 5 10 0x4d856c3593e6289706397e2d4930bf28c8f85f82645a88d1ecc513a558c3)
(br 99
(k 6 15 0x24e4b491a52234af93711d26a9983083a945274a909fa6a2d4a2a7a08d27aa385eca7a7a5ccaf9414fc53d332ee30a9686d04dcbf4cc45cab4c44c49fa5213327ea296d0a2afa0ea5a83091a9e92d48cc5)
(k 8 24 0x2744b4c516a57c8682d4c54d48f828a5d98a27ad995f26a9b89188b88d314419362a49f08d09f2743b9471174dc478931525584684cd31292574a790d0a126e1375d49d2a65f4969414f4a2ada1464d55f27e27657d1f09e9410b64349a9262ea9f84ba3e4d83a82d94a548388af9365d8604958262baa6e4ac8ea6a5255b2f62d4a789aa5a1dc23a4fd374cc4dd4715b056d8d17c3991d29e11ac093b4dca392d2829e803ca30a09461b81d93626e13a17525aa789b14a51851a822d53d17c28c4fc614d51702d53d2664ed3f02b93d126ad8f66141cd232a629414a9ba9226ec38ad9674c42b64d53727648c52987292af856d37282a780b34d55b27c4c98329250460cad9412be9f8a530a48d57252282a3a8a1454dc52a3e6297e0b526a5d96d28e5748e92d49c18c23e26e2cd312ac5288308d02b29e8be9b91d26a9f94125a11a1454dc851174b4a0a620a25486048d2942148b9665f927314c3))))
(br 147
(k 8 26 0x28412e509760be5a8a50514bb0b48cb14613e3fa3e1764596d14a14332d4523a52c929232569b92e06d06d4dc0fe9b92e8f94b14d09352d290a6a52918a52d42522d4bb4b4b70cb45c11626e1162d4534792ec9714a4c423d232dd33056a2e4e84b4b312d045a8a9188f26e26e8f9332dc6198a0b72925a92509748ca194d1860bb1631d4bca6e53c25cb50a6ac69185d9231424ea664b420c968b513f2464b45996e27cc513f28a2ea2d4a2897534515232ba11a0929f9234b52931c2541dc8f88f24c9588311f26c658a90b718a47d4714212652ca3266262314948b512e4fcc713a738e3)
(br 113
(k 1 0 0x0)
(br 139
(k 8 14 0x18e5a8ad19617a0852fd651962620b259492abe0a32149b4f49d08f065274a916315f4c4b716d4d426aa78b293544cac93d1363324cd6d4a42fc1325f94623c338b5011a8989b4fcab1291022d40991eca34dc2aea79312ac4c45b2fc4c48f17c2563e85589d2fc4388f48c0bf17c3591305f2dc9583b8a25187b27c14b2349f04e88d1363f8bf1860fe5b8558ce9f96617e4fc2ac4988515259859859956918264bf13e156358599812345f0bf166478262235652acb792344c254468ad3022a4b531cc5)
(br 99
(k 8 20 0x15229e6588526e2b454c5f94312529e10e26e41ade2de5f8328d617e4caca5144a956998b308696e26a26e2d4558bf10a4f432d354fc4d4a18bf1352ac618478cb2dd6513a998b32ec1244fd994a426210a9fa6613e9b8954ac17e23c5b89f4ac50c14f11a1ad651eca3a56246246a7a4a29e48c3512b29e28895a7629e9b83d85597e2dd334fc12b20cab13f4dc478bf2469882fc4c421cc583b4dcab30a27ebda6623c9a8be0b2a6e51d2b2ccc512b16627a4cc213524c49a92901fc1ecbf11e62a564a41ec0fea192e0f6a792b18b4c533062a562cd3751c4cd1d24c5dc86853c08b17c419562142ec9f0954c417655a4619f0d61f94b2e61a48d4fd6531513)
(k 7 20 0x898bc85bc5f4cd3f21a4d4ab13b2cc204a3a561765a8970a992b042aa662a664c49a8b30a30b51460468992ac26ead9466293517c948314315690f24d4992be50c9b8772ec2dca3a4613a1565b886998548ab15f23a4e8b728648d2b04e8fe5982348e97a2ec974fcbf016e91a7e2ec4b97e44c9f065d2b0ee4753318a2ec25d130f64c493))))))
(k 8 20 0x1cd2544c2c5331473141252926a5a82349986d0ba4947319e548948cf2742d4ad09a95a2524b8a111a96823454885314ae8cf1761e43149d04dd3b0a398a2c44aa562769484b97622d2d26a568274e72469984dd2d26692873825ab99412c6a389d2244cc5d92e27c25d290a7a5a598a2a46155058a5696892a8aa393513e39d3f2d42b4e321c4b409d2b4458b733c25cbb18a2a453ade04ea8a39c9190e315330d218a38c734742d495809516a92a8e5e424aa3ade16cb113e22d2d35c4d4a388d1124a4a28e32664948e9861130a10a1434ad12d2f48e99e1428f88e886a5a21a8992713727c18657c4d89d2f51f25c5584d89384d94e8f88f2d41264e92d04ea8a4b51d10a2d4bf0a90aa93516d232428ab2b4548434b11524d44f4a7234c312a26649c9493a2be5a8b498a28a4f51d0b509196a49cb113524649d2d27e6b98e2951b)))))
(br 135
(br 142
(br 113
(k 1 0 0x0)
(br 143
(br 117
(k 8 17 0x2acbd03f9564f8890950951fc4c84591a24426ca19372741829c94a14a56856a322a4a708f28c12c5cc9d8a71dc1fc9d89d4642949db2e1f44d8cd17a07b0d62ac5e8ee18c4fd3d50cbf03b95626c5681fc972be55cae96713a26c59c7127e5e8af93e0ea25456a321465497617b2f49d8a949c1bc1744fcbb1d49185da4a1f46082e92a51430468c630a18e63b89f08d22cbd9670a19372fd3f29463c9183a89192a4d848d952f6af8b289ca46504ba91a12c26cb894a08b565272f4cf)
(br 102
(br 91
(k 8 19 0xd64f825c6b1590430aa4b8d599b2d6bb97b29e65894a7628d3f09713f10c5943097b1555b03697b4fc2043089915496a62196338558468aa19c28c469914fc1c451832956be94a0d63c83b85289e8ee4b4ab3040bf54c6b17b06325c9b0ee17b54c731962b60650deac93d11a4e4a092932c3c81f8cb26c26658ccb65c2a64daf632e9d84d9469f9122a618f1569693715326ead85dd2d27c9892e2823683ca460890895f4494a28da378a2a5a2544f45195325c50c794fc0c24a8892ca4a49690d304bb13f055aa6156338710a0902254bb1491dc3f84aa7e05846108d1bc9b28219c8126e1fc9f1466080774dc94a9260a620bb4fc4d912055ac6329812721466089b0c0a7ebe94a27e1564fc8d574c5)
(k 8 16 0xc15ec9b95b26248c9f09f57c4c82649b21c255270a18fe558264710c628644d5f14921c1d4929363322f4495752922d69684a9821bd2725c16c5581bc124812ce3b84790e0be9193e26e1dc7924e628a1856ca927450c6b0632ec274549560874ec50c6b0a9262558bb1fc10ea19572a659c9b04f88d312a4861c9f85b182a489293652892a621a52ae2d9872ee10e34ab616b304258b194a2622d93b0ab0a22ec5489f1cc4ec890a528d370bb2ae9198a5f81022ae988fe2249f09d59c5d860a4e17a27c5584e8e21422ac9b0bd49c5144a98208d2ac9395211e5292e06327ea18a188d0c611acb99512c9e89b2fccb))
(br 96
(br 150
(k 6 14 0xb709f2ec568a293a191254bd0c52fc0b70ab27c8117e33c2ad313145e9592526554906285daa64086594513a176524b2b1e37854c5598a5d4a28951494a4b28bd0d65bb0a102274559371812ca514c514950d3f)
(br 192
(k 7 24 0x14e6287d12e28c2326281391544490e6289b0c51f541142282348524b72349195908d594ab0da5d408d1fc9c86b0ea29cb7956644b08a12942ec6592a17634a5bc358972ea234ab12a33d530ab282295450bf06916e558e719e32c570972460f66795a2ca5150d)
(k 8 19 0x31537137191584c28584c517aa090204d2945eab259449c136658bf2341462948d5c4c88629955043153f2324e8b08c552450455ccc95b27a50c2f6b585a1ec2dc9e97b2d698ae214ab2827c5f98a91850ab21615ac919591d44dc62a7e08d294644c5524ab16108d69450a1a28227c5686444a8a218a3c8a948c26ccb12333c1e58f04d87d1e41022f4a98f25590d34a5b8a508119129461539332634a083b84594ac48b290d2dc322a9985565195144a42525d8a50295194a4a099ea98cb1532525b8a99190fe2dd370bf27e614bd8529531765b95609508d1a5204a54e439c5b8509361e44692e1ce32c52852a52938a0a8a12a2dc50976b8828456d191565282fd195ac4a42949b232bd8a9abe17e33c8d14563d6718f43575)))
(br 150
(k 7 15 0x48c9495a4fc2f49f88caa61194a42e89189a48aca0555249f865184514a90ad0651f46d119087286174a295f2f648c9f8ca49c4d93a12224e1364b93a2a413a4089f0fa3c848c7d16e5e92a03790e9f8a7029c548de2884093a2253116e2de514b0a4662849c282aea8643850d5d5ecd5)
(k 8 17 0x11904e952ac95f0de2dc2ac4d8cf1520fa5093f0f20d2488b72545e82049d16e1529f98a14112e4e84e8f26a854d332864fc9894918a92816c9913f24410e4c93f13e62856862a7e25c67916102ba854a1a1224a8d517a04b56419e3788c8ee2321f83a8f22c565062aca918918db9291848116532c1c4588c50c548c678451522326a8d99650f64c8464bf2444d1192f49d06f19e1e46283a91225c868bd2dd450450a924e33c4d8b117a10d26c949372842c45e8da9282e8ab2263284644649b08756c398b0a6248c50d3f0ca4e9491d417a33c4f93a16c478b70ca2845588725415249c5884b90233c9d2924fc28a4ea1a13a3682dc950ca5949e8891422a44e8f23e85584d96e2ba20423cbd2744a53f1526282749f12a25c5083c8ba2ac8692235539)))))
(br 148
(br 101
(k 7 17 0x1555b48d0993ac1d6ae84b10231ca292d1822ba8691746445c9e84aa6e555272743784d85b49723252c2352713963411a9c87131abe9552743a84b93931a52ca7155514a516e09f1825d85142442ee9f98f25c8b8b365c4c9122ee9396e24e4d85d88b86725a5b8c15ec244a515614a0c10c14cc9730610c3f8a116627d7b17631c5f899274cd)
(br 80
(k 6 11 0x9386aa5a092936ae9192ec49c594c74e45284688c8cf294eb0912dc2345d47512a09226c27a4dc89aea5394a0ab294b725a608938938992eccd)
(br 59
(k 8 20 0x19414a759452724346a89515a2c46285594524e3546286d15a2c4409762723ac24e7594a488b755c09b2ec9d19e5149c8759222b45f8c516e15aa49655cc17e33c5b87f0fa49c4485f8eb0eb272559270752cc9d12a2b449c67852d374e41e98a02a0eb27c5b8ea33c568690ba5daae6086098e1762dc23c574b717631c2fe9f8a48a5574cb827e59a924c4608835cc14aaeaca5f89ba726289b93d49ccd09d086a325ec598c50b721a9c9821cc295270a2922ae8a28ad0812745f8b112a354bb1371532fceb0c50c55244a93722626cbd9270a566c7599a9d8668bb06285d99aa49662540bb3142ecb308d29c5885592aa4a9e16b18e1665d98a64cca97512e166aa89f92a1613426285d93e6084899e9b831c950952ec668b30bb1951316b3552d)
(br 52
(k 8 19 0x23656c0feb18672cc5253f28208d3340b733cc71120ab1165b966628d54b43146687a2764fc3344b4b7136464915d42dcaa80de6798a1fc58a5a248a48122629191626386696e968aa19a3098d00b69688f2546a87531c3546692528c528da1492dc09f96e59ca51126297e5049392d0cd14927e9698e26c15648a32a282326949151449c628970c516625c9399a1195144a8da3552d05b99a248488cd1aa30823cb71661664c43e8953140de488ab2b4494611aaae9763ac2ca0bb16e9689107aa488d14549c9d94b19a664c51452922a8ac8ea434554628cf294c1)
(k 7 14 0x14616e13e16e608cf314329221543086d0c127e5ec18262ada4e8628ab12a5ec449130b31125b99a15b1821624baa68c8d51190a528a609270c116e49cc711a18213a49cc74e4155314939762355d12713e14a5f9d62a65ec938b717e6682745da6e33c274bf1660831669b98228a3148b93613a18a608ad8b32ec314cf44c0894dc6098a5eccd0bb3552d13705f4c1334a289524e25d2d18e19a12d4fc2e8752444b44a9825d8b15245b)))))
(br 103
(br 96
(br 153
(k 6 17 0x5d050ab24fcb893708a4b42b29c8ba234a993a28a8685bd59286464a985d26e4c424b1e46c0ea4b919139434468a12365282f4572dc4dcc7)
(br 183
(k 7 17 0x13a1422862dcbd0d24b49b09b32e8684188e14a0aa8685e92a3140aa1ec504eb2f420ce7274434ad29c2f454d3b25a2f8868a709da1a248571aca48488b711a21cc706954955c86a360a507f1d6c79065f45b8418b70aa8694925a46d370a513a16e4342949f4ec295670c552454d2d2fc1d44b45d14523652863a4643513)
(k 8 20 0x4dd4323248c9d9712c252cba8b8a624e49684dcbd0fa3145b95915a54c9fa8a18a2b4528921315c4aa92d28a54cbe9a109fb1255496ab22b28c93a0fea486046454531a5d5612c64fc9b89d84ea6e8ca1a14e26e2729d9066387394925a0872765389d92d26c4dccb1bc274628bd12c2a69b84fca29372552d5644dc8696e4e422626c43a9259c86a461231d41f448c9b2f446891afa21a5b83498aa089185398e12a26e5e8c08ba5d571145614a9891ace26e5b851455434174514755f5950a70923145d4989452745150d272528b38a1ab2306306a9a6e13a528a9b0a2a6bd91b1590c75d4a284ea5a4e49ba7e26e5b8c797d2c24e50d10d48c4e4a18b714a14254a92c3ab624e18f59c8694928a0e5891360725e84e4555c4288a28d22925c49893948c0d25693917423652cc6a465d5411452324dcb687f2be26c939490bd13a63541272ac88696e26e2745b9453142e254c9c9452324e91b2953d)))
(br 117
(k 7 15 0x26e09d5c4a52824c44c4a1937564505230d893a1fc3c88d2ea28d3d2f426c918ee04d8de29c2752313e5e8911464ec0ce8c89b04ba86274bd11a52aca13604d97a2a8650bf1d559097294564a713d48ca115b15b24612e2597a24446826cbd594be85d0de6582765f49d2c61d43c93159455c65ab22cabc87d2de5484d89704b89910e2f5592745147d1872543c832d590debe821c9d48cbb)
(k 8 21 0x1cc3e81cca914e3782e9224cc1cea19192deac80de3495563cbe89d09e8de3ba8a15a13b13b1dd45244b70538a31bc0f2438378be5989dafa2c45ba722b6286143515134ec244a11396342b58148c50c1ac16c20d3f1bc1522ccad12250c4a96e12c584378f6ad8b28a722c9982dcc50aa2b418a3989f2beae8adb2e12c1bc5b8ba286bd8cba7e0beabaadaf2232584314a91424e44eaca4cd3b0595531192755b24eac8ada3648c166ad8c50628d6898568f646c9ba929680ee46491514508132a2a7632c5093a4e41a55506f4942723b8cb29228486855c8993a548b70d23a8b282465949d0f23a8b71321a5452ba0a14e4439454949b1650b2ab20774ec49ccb5149d1f41dc508cb16e4a8d503b93628a4b8a2a461943c88996e5e827553282564a4826416e9b8244b72464c5132b56507d2f426ea19792829f8ada923284384c55b2745e85e996aa81dcad13a1942dc792546aa5a5d8a5)))
(br 153
(br 93
(k 7 15 0x26c6984ca7611e0ca1749197e968a70bf12e6593a2dc49c4b8b71a62fccd13b08f12e29d2d16748c2844b96e5689682d96e1943b8bf3142544e8c713f0cd1771dc2dd3f4dd2d19f50c3581dd2d2a65f83b94e2cace9561370f26095b19a136136136c79022624fc3fab22f6b384da3249c1dc93a8648c5b92e24e0fa2dd370cd1b43349b09b2748f0a29821364649d0d2136508730fa4b4285370ca65805f2044b2364b49d29cbd)
(br 105
(k 5 16 0x276539422fc49ccb2958511a17ebb8658c111e31d5b15a1423d82b4a724a5ed2325a3345c4c5)
(br 115
(k 4 8 0x5d4cb07f29c519392ba18e5488f)
(br 99
(k 7 16 0x24614609d4dc488ee077274a190617e358a19120ee66850c9f8c15ac9198a26e47a5a0ab182968b11a424e286464ab2743989119a264a10988b12a44a8690e63046689196d0469592746084e98948ca905d50c8c8732ac4499619611a9693b29c08b2252d27632cb7)
(k 8 23 0x3ea5a628cd304508970cb0258584a292e08125d551553349d02594e2484b88b93a234bf32c4387f18a608ad0409825b89e9425289c825d45049145274a50ea1c42747f19a2342349388b25a9b9823621e4bf04b8bf27489046996478b718a1f4bd05b896a766293213a13a184232529630ea2449b84d8e21f497012e2aaaa4e5ab09b5045099a03894a554c12460ec9f8672ba1825f91a0a189b25c398910fa4e85d17e3f84e91223ccb0612dc12e3048c93a96816e66a5a48c4593916b2743356514a6295617a137314cd28c14a07d514a0804b2ac970f63a9273342287f0ba137139194cd2825544591a4ec514a093214a47996132968609424e8b714e548b1)))))
(br 158
(br 88
(k 6 17 0x1172a646c2845b28a4eca51cc93834c558a1274bb15b2345e89702b63a9364646988d274464459450491fca517a9c8a3093834c751f49d292638c5)
(br 93
(k 8 21 0x9d01195142d975262aa9021f43498228a7597a04787925c9b97a668ab90e1745d456545264081554c115a264508912721f4b70bd0b70ad4ec4c8cb07915927c5b97a19a34a8a228658bd08117a5646999a13ebe8b74943ac6988113614909b1a66593b27c4e84b3343488c9421423e89b8a72b413e4e92748c15a3b90e0972b44d87d1420f24896e09b2743c93911e1a46087313e0cb25ca493724e668a28eb236304448a10f25389b96e16e3e97a0bf1a42ea189961f4509323a85585585396e60827c3425390e2dc4d84f8912fcc11394c4204b314948c770c129234c55848c2f93e4949d8ee081304b71234e45b09d0693349909d2f4c5)
(br 105
(k 4 12 0x13924e6593704f56ca50c1134568c52ee14e3b87b)
(br 117
(k 5 12 0x5f942558cb1d4a287d15a234594102305452ea53824e53b62504cc98128aaa97a22448d25)
(br 98
(k 7 15 0x772442dc302a58a595614e26c488a511a5b8ee24e05ba8251452b02a48c71552829d8d234a5f48ca726080c15057160448c3b8282408d251491b4a13f0a346c6091a5f43c9662c6694be9411410775f49c945304b7524525650c116e0a206b2fcc11dc4d84085b8ee2745246f2cc06b2ac5b8ee5293b55c2cc15b48c5f0a32cd4931ccd17a11231c9f91b0e61824589b11e274e7)
(k 8 25 0x5b9365e85e8aaa761612049c88b26e6594913914527240a1a1191366590d5f42dc49c98886a32659491242dce70ab2848d94a6084d9462b4468469552ca1390a5584a08812cc27cab15a0bd1d44482694a5faea2e213b08d2e24fc5384184f8d61f450cbf0c629c4dafa658312945e84f8a5554134b30bd1bc50aea14a04687a5287d0fe29c4d9962f459b1a60818f234b34e46595914a17e50a4a025d89464ac9713044c832d192f45543d0f2a28294771273345092510e23c53946132464464cb15649c5d46691a2725098e1272860e4528632b21c4c139c9d))))))
(br 98
(br 178
(k 8 23 0x16631c5f0bb44c4d85d89896131c3b834a924c8d317a39c5242ec0734b45b0625142cca919a5243b891112638a72640912ec7718e0b3334488b634c9f04f99a166ae8335310c7132599391823b8ba1a6588e75f452c52ccd0be95516c4e4c14ec1949888d2323484c49c93f4ec348ab05511a19caa8ab524b313b34c5e8e72944b41542344d87d4b4c112d5144e55d0e626e4fc4a83c8c14ec2681acc11dc4c52d0792b44c84ec77224cd0cd0a30c71a4b313b27226ca59822649109fa6e4e4b093113656caa93b1393048c94a1822441a4792ecb7066a2e18e4dcd8943574c094909d8d30bf524cd29434d450c73024dc4b4ae8c68a298837af29f826eb09194b41dca4a6239c4dd3b30427e286969130693053130a5ecb38a1aa65e4a29121a69cad602eae29c89c8ca0ee0d25f45b98705b8992eca58a5982c8a922f54513913a46863858cc74ec1a5871454fcbb9672ae668a4aaa4b523)
(br 94
(k 3 4 0x29c2dc7d0a713623c9d)
(br 115
(k 5 11 0x3029889d31a58450496afe65412c2759514a2a5390b7234ae89b)
(br 52
(k 8 20 0x66945155166694c88650be6344ed3f1a6504264790295915149106993f3352f0a299a52c8da464c5490cd0b0a964fc25ec0a3654c5858d2de14a555455249b98211b2c2a494508d94127ea499a24450498b1a34d5713b13b4fc6989793b24498aba1361763788d037976204308b3244224b70a348c2fcbf9371760bb27c2ecc096d2dc610bf1662ed41027d1b5242dd552da585313041664884f9462dd5d0c714654c918e62463045153f22e06f27c2cc44caea9e2fcb7059b0a918950b723c1bc5f1324fd490bf966166a7ac24dccd12334d2d)
(k 8 19 0x8d0832644c49d31c3f8910c727c588a703899a5985889f11a5b8bf88d48c2dc66853ad62c4918bf28c2ac4fca32ba0c2408b71aa54cbb037932354a908105d8831564093e0e4288558fa608c389882948d58d5d098aba2ba6693a0b318e27d636044c44c4bb4fc2cc5d8b727e9c816e9c9022cc2dc9c97e2e29b84f98e60823c4189b1124c88b93e2cc5f8598bb139246224598bf87310e20c478893343349f31c1064f8c222e22ea998218231c8d20426c2cc9b99a244398a78b30861fc4885996327654c4d99a1cc811532ec4c96e35458a5a2d8378a4a46294d3)))))
(br 81
(k 6 14 0x1a450a265b8a285b99a4943e88702d97a4a93617a868b10bc8b118eaf95a2745480b34b49908f2c49d1654943489507d26e5acbd09917a8686096e8c8d5)
(br 48
(k 8 17 0x3796e12a5592516219a868a10a1a722dc9693124a5e8204952761f45b85b95a2c42dc0de4b84b96e4d97aa989b83796e31c508ad14e21c2b4ab0874345882d646c951d64dc26c7d24a4b89c8eb1562843c9252ea4b4a71131365b826cb7334bd6ac15c4b8b114231c5385890e14e1c4548d32ac098902514970ea1c43985b0de4d9392f49d12d35428a5b8752ce21c1a62d93e09516e9696205b1024e8b14342743e99611e4dc6389696e284cd02749b29c54cb726e29244c7592e5e88c9aaca89183696e12a5e89f10e1f42dccd0c109b254154ad0cd5141b4455542dc334bd1d42dd2516235469)
(k 8 18 0x3184d94b334284568fe2464a8539021c4594ab0870e22ac4d93a34c8c82049d2c4524569312dc2742c4cb15a868a189184a88da62409360c11fc9f16e464bd0cd0cd1774b43c9372f426cc109917e25caf89b2ce4e88c89d152558274a931c4dc6089ba625b8194b709743426c25d3f23632c9b87b06d29cbd0cb9361425392d27413cbf04bace55825cbd19a5984649d25a63b561ab2864e85f95213a868b72c44b0aa8638a1a6e408a71371bc5ba764942b44e9421362dc2557707b4649b97a31e16e9f8aea5e0972f42f5374e44e53b0bd51434d495941eca19492ee136264588c393e12e5b84b9190f66385f0d323c23d372542c41555649912a4e8549560952742a4b16844dcbd09b2eeb585696e1a62dccd15412e8c8a928653c9b8b28cd2cc5f8ca96aa60bd12cd5))))))))))
(br 106
(k 7 17 0x49c5d89d91909daa6949d6aa82cceb0872eca909d16a4cc5d875a82234a1850a4e2a48f9135744885a96d08513147c9d9d62444ec14e428429761dc2ec599d6b691f4a44a44a4eb5741768c8630fe2762d5271522949d0bb1d65ea8a02d529574899762fc988a92329684647d1225440e696a4e554c704a5512950d)
(br 134
(br 148
(k 8 18 0x4b415d1a48f8a72dc3f88f97627e658b32d4b28850850b519e469821822145387527410e11e6581897ea891f0bf29c608538b507732d3908528c29cb306d02d4e4cf1371372fc5883b996574538a31664e94a31c0ce1665a94a16a3a9252ca1223041223a8855b433c2a94a0891c6b686594a5a91a14a38c598cb26c2765282accb13e5a8e31fc18e5b48d0fe6244d8a516a518b68750710ca0fe42aa21365a97623e05617947c418a719646819629c50b16159620563a82843e9121126082a1965296a08b18228459b2e16abe8c9a5a2446d01596227cbb07514a5681acb51761dcb28751966396e89860828441a7e56c518ad264224a512e2ac1769d86713713f5ecc48d29828f859996112112aa96d16a9696e38c2845b4a5274cd)
(br 160
(br 117
(k 7 18 0x6794316a694a89951472ac50c10a5e87532d6528a27aa7a461568989ea6e4e43345aa4a16d2f45a9250fe2a49d93926e5d81d57b10a57c1d426eac90a1c4d284299a1f4ca8a88a38fea297a13a28c5d8ad156408a91952343343349d494234234a707d2ecb547c55d17)
(br 102
(k 7 16 0x13f0cb57c4fcb70da61c4085e9820bd2dc4c8e72245482dc569322f4750ac93324a6589693356c8985f8bd1232046847f26618e246658b351d43057c7f32d1f05f8feb682040be409961c4448a315630425cb32f47393616525a494972a49d14318d13625a26c4e96d5a49916a0972647516d28618b26c1bc5725cbd1431c41c447c992ac20425a4b8b4a464c93d0972245684b96a2aa6096e5d8e3)
(k 8 20 0x9d26c1549e8b78bb2743284190a1e4bd0b71d44c8b10552353b026d3f0f60964b94704d96e91853a725889192f0bb2369d815857266398c125a5e87389d97a3e84b8bd2ac32c598a7234b505b8b50b72c4408730b12ec4ca7625c8709b0b505b92e18b25c4b55f2d442a3e1476149c8b733ca58208831cc15c15c7d0c13425b85a88526c4b4992ecbd032c2dd372be11cb524a594538cf47c8d0c10850712ec9d11a40823e25c25d2517f48c47c9693956cb715629c1cccb1512ba7396a09f2ec4693a156b2851421c691ce32cb512439c5d88113a1fc3188d214b11c689823e5a9621962c45984c8ad0fa2d45b97626d131825485a811a8984690a9693d0b14ec5949926e45c999252323989d013aa88e22dc2c4a9165235130cb176a393d26638c7d013b56c2cc4b9234b42dcbb2c49baa210aa3a2616e15a4c848c852341ad2526e1eccf27a464998e321cc7)))
(br 94
(br 117
(k 5 12 0x4d94508d50c5d84d89e88d50d1f1651234ecc495328ea889fa262a28d9550a3a3e9c8a893927a9b917)
(br 102
(k 7 18 0x2fc57ca19960a1932286b89952f26242849b05092d20c0a45552d142afab24e847ccb15c13a5f8e718413647c9bad24e4754f450c2ccaf8e74f4890cb0b1a8626ca7aca13a44865a7299865819c9b12e4496e12e0ae12f5b4a992e50c4f936047aa64b8c12264ec9196e5d8e3)
(br 96
(k 6 15 0x428551555141062466594b156a287f0cb4e45b8e32957115125e2322a2085625191372dc52c7f5147194a4b56517114a38d4f1472765149792325a8985285a94e0a533cc09750828987d1c62ed7d)
(k 8 22 0x32ccf27428e4f44f42cc92aa627297a8a1515156309294aa782dd5148c8c84e4a502194a9e852ada554589811762b615b6153926cba8a8a8a9dae21392f612f2748da7a2dc8cae2276b689daf22e2c082753b5d4aa9236542664dca79175448c8a8a76c492d11f12f4f425e2dc9692329ca191916f47d450a51f448cb113953c47c9e853a4656c23e5296e14729c3094b27226cb34ec718918b32ed590968a88bb564d28972aa634c089daea4d88da7213b23e6048b92f4f4a524abe96a0de2b217e29c10ce71c62ed510ab1c6af85296e0e3295192d41ce2ecafa76309460fe1cc4d851c738b75649689c83e89b564bb0b7ab228aba815a72123515790aca5ad089cb2a8f8e32d42a24e52d14213607b32c9713e25e7396a1c651c7f2e22349d44c2a22749c8b544c79))))
(br 88
(br 105
(k 6 15 0x17f48c9c8a8959236494978a2a46142ad8215332b6b2810abfa666594a4b416e99892ae2468ad1232ec20429c4642d537236ac8492953d)
(k 8 21 0x2a207131c4693a8981812b26387f2a6a895f16e8993909218436a5a29414a15f4b47f26e4e4918658a522e2768f96e4942a25282296ea289692516e14abd88321c27a919371814ec9c91724aa18738a507132c48d4314347c1b44b87f2ec39d5f0a2a4a32c9d84ed5b23e968a2a465b8e344d5911a0a55149991726e4e4ad80c6a88b7514be88d48c15148d590f62249c9372664bc8d891ab69d9255c41965653b464b51250a38e70cb47cad94f15125e4e496a7611f2dc738cb44cb513a33d590b52eca9025e46d4527a45c8c95b24a5293f0a2aa29189da9e5a97d0c22a48992d0730aa9752a2574ca96a1d456ca51514642ec32c53a3e9ca7649413f4ec4f523091996529252d42d51951438c5b8bb2ba4e49287194a898ad0a284187106a1b4afa265a86115a4b810e1420e6349121c4b712e112538a50a539c7196a2748c8ad28c16a9d91307d6549286594a20c4c86d13b1d42e89d2a5590a15949b))
(br 113
(k 1 0 0x0)
(br 103
(k 6 16 0x13b09b9d60fe928929524bc4593d18114323e12e8c828952a29551193acc10a29d64fc9c93d0eb47c9192525eac89d96e2cca5021475aca1529d82796e32ca51662ec9b0ac85d9524c85da4a4e46088d44c3ac81)
(k 8 22 0x2dc8c862447cbf25ea28194cb334758e71a62cc9d1231d69283ad1f22645c97912196012e4bd4532c7388fa724e89f2d53d1d613b19654d1f24a4bc4197e34c5681fcb52dc18e2cc5b8ad44c52839c890b72ac488cb15a27e24a21c9b12d1965149f96e46cbb0bb17e0ad18d55050ccb4f4568fe4b49d0750fe294a933426e8f85289d4ec8991723648ceb26414a758cb16a2b4264b71a5590b704f4929760bf5a45693a669321849c847d193ac69902085050d4524a45ccd32c9d951042a8a8c93a2dc69a6613a34c1c46986990a0c15c48f922034d715a45f9824e82fd1f25eaca8a30234d2507391f22e27c978832d4aa9694e40bf16a979a63048f9472e248c5c45a8afa3e18216a9191932d4515b11964c69839a462a648860aca52d3b1230cb3049709c89b22e304cb1ce34c305692753d1593ac13aac8ac9d64c830210a699691474e48c96515f47c4bab228e758c12957d29c47c4cd470d34f48d)))))))
(br 146
(br 94
(br 108
(k 5 9 0x2ac1fccd2a60cd26c136668ab1165296e12f26d2712725c2aca7)
(br 102
(k 7 15 0x1672242dc9726c4f8a31ce13e5582464d93a13aac8b732c1ce32c89184524ac9411fc46c58c7f1a113925a25a2c943142ac857c509661663c8559ce1425f9595c424e97959624124b8a824e84d96e9e84e44c565171624979961232fd690bf56451c52a4e0ae5191f0cb39c54cb74cc26c15c3f825a40936318cb8b64b87113e4dc1e49889e96625a1661dc9d25c2749f49c1531664b8c65bc398ab26e1c42384b8fea189893f1474b4515232dcbb)
(k 8 20 0x1130e211b2264b85b0e2194851564dc3142044c48928e2725c43a89ca320ae98898aca2a24e5411624b81d43bada5089786f28e4793619427cab27408b20422c6f1420de166478570ee29c988979451664c41bc8f92d1622f92e4e936938a389893a3c8598a715b0be95316673896a8a1053d17e2dc5593326c2ac918d224e39849c919362ac5f93f47c39c514cb09f2fc2cd2715324e30a5152f13d28a2ba2fc59aa653c54d2756427ac2b421364642cd2764c12f5157128e5fd2329c4e40c450d3916e624c09752929eafa03f94ea3aca0b7aa2a28a9a921969396503da8e9ca3e528ad89724e48cb11492822a632cad93f51c29ca314127c23e4496e12e5883f96689829c5b84b9272751311313e599372ecb5)))
(br 148
(k 8 22 0x4e8c72da8998a35a1962948d08d5cc6286d13a5244f427ac79ab16e524cb51412eae8a527a8f96a364047c978da2d448aba4644494a23e4e97e2ac0a7574a08da08a4e9661369e89509d16a468cb1512ec5945f8ab28a1a40a71a42e92f1461371a4a99650ba5f94aae93d0bf0aea3e5299e1d447c47ca7234c53ac2ec6c833d5d3ac5b852951176254328b70ba489450d912e514468bf1d631c5d8da988294bf13a1dc4c85f84e8b309d294cb09b09f14a5f8972841424796ab680e411ab692e1fc4f9965594905f9532242fc9d47c1ac5f8b51462cc5098e36410216ab19b21b2489391750c41326c8ce1b22b8468c22b63584b9334fc26211a5957106911a27ca0ac62c64dd3f32c892dc1545bcb7236274bb05faea5144c55d0a39567585a97614a1dc1465f89b17627d5516a31c2ccb72821631223491aa489188121416e529b211a24458cd917650499314cd)
(br 160
(k 8 20 0x12305da5a0b72347308d31c8da2651410e46a4e1629e96d2d46c89e9021475442a25896a2ec6c8a914716a2ec3795949c4093a0919ce2dca28bb11a588851523649388126c2253108b0b709d0870b110a274598b69698e47d1315213e10e5597622634846936628428214558b51665b44798a32c8d3ac0ba09d05b18e43a5a8998a26c548d90d94f43684391a3ac99055a3e2545988f8a485091f25a4e9564684e89f2ec2042fd1f15212a6542e82d877234ab02547751c8fa920515ac9e92311242855879594c503147923427cbb1a44b48f86283b8a9a3e224314692045946514932c8d28a2ecb70b7364738968558b486045f2465598a1376048f9465f8eb14239c2fc2ac8f91a49c4d9962ca25a16cbf0851534b54314218a8f88fabe17e9b84e93723c1fccb05b26c5a498a4e5d85d9273641eca90d927a224368c517623e18a918d90832244b902514b7264cd)
(br 82
(br 178
(k 8 21 0x18a47c3acd92b216334c73aa61533accf1530ab1a63ad471374cc1335b4be91f2ba23e8996a4dc4b8eb29c44c758739a6448cf0eb3148d0989b21b2658a711a33c5f91305756f2e254ce727253c8c8bf2d469833cc512f0cf54cbf3ac9d0d32325bcb484914613a53cb78a9aea604ae8d92d409d2d4e712e28c5f9561a65a44894b0e64e4428d923c9ba7a11a0c50d62a65b95627cbd84695362c26ea9ab616354c9b2de15691a3e23e758d30712cc083524aa91711a1d64789f1a611a5b98a4dcac8d22d213a5f8b51d634c850eb2844dc9188f2de4f48f99609b54c4dcab06925e4785b9962742dd31364cd)
(k 8 20 0x8b19649cae8bf0cb2341b51b1ce1ce4e8d30a384f4a98e65893334c4b8549462cc48c11e9e827cd356c2329ea360b439c269561274f4a282d5440735bc9ca7abe825ea8abad0834c65a7a2ac99b2628a9194e28a28a6145153d2ea34c7315b46c58c8f2c40da49c9eaa2b6824e97923166a29131a654c4f85589b2fa574ba88b88b13e28c7f1a67393a5a82a68f97e2cc5a855aaa284a499a0b324e4c52f12e2465b8a195d2da5444593d54c739b233d59))
(k 8 23 0xc085d0a8a264689faba4dd6528a15b56417754d592928988d27e9684fc4b92329e4dc2eb1a4e4b195928a0b4aeae225a44d272d456409744d5926e515772464fc6d01ac12754c91931292969762a416eb19b21121566c8ce46ccd5643357111a4c82b22ba899232d42349528a15d28a4e4a496a2352d1232b636846ae24c4b15f42265a9192724c4b582d42ec91a26091ad26693112244c8c932115650de1622fc548ab0da2265a87b1662e8cf56424e5aae2123334938a916245d950adaa212e5a91a048d131b234cb50da1ec448b319e24498ab2be93a0c744c34898a5a26c3691f28a4f45252731409ca265a9590da58851c5a9232fa5899528a45c938eb1224c49d12a18e34cc52da3a86283642289d0bb09d4c45d334364951620d9334309396b4be87556481)))))
(br 150
(br 94
(k 6 16 0x899364ec38c19e938b712e5d8514ad867b0a5d9770cf2cc62a26a9813a2b293aa619e8998d2f24f49b2ca4c4c10e32628ba3236466941)
(br 148
(br 102
(br 91
(k 7 15 0x254266658aaa7a3048d13d1371371dc8d09a6282482345b2441ca921128984484b93f0cb2248d0c10b6628a4a468f8d9048d952fa27c9b8ca1542acc52ec2ecad85f84ba6e44d6501f4312ec488bf10610d9504dc6559489949091654c106294647c3988f0c52465589f1221564b8d92341222045688d0c6628d92cc690468ca4cca48ad06a1544d95517422417e44844a7e1889112e36499)
(k 8 21 0xb313708a5d85992349c5f8e31a4115592fa04386f1125da4e0a348cbf264122a4844c8956c2ca5f9374fc608b309749d6d05986b23e2fc718d212327e6293232d970cc93f2ec6c8aa0de226638bb92349c5f83796638c65af612e0d249c6593e3f84f8ba17e3143141fcbf2ec5a8c112e2cc9b0f613e12a2149b0ca15435a0671242d27c438599060228bd85a2493e2ecbf3148102fc850773145f41a444c81314315232cc4a86296a17e6393e38c8d16d06093e23c2cc8d0fa25428e608d207753c23460a6e26e2886f08f11a349654fc364990bb1492fd23314718bd84098232c4b8e311a8f8628c744cab))
(k 8 17 0x990a72b4bb2723644684090a19e4a86793a2a62ccb50b797ebd8b68d95746593f14f05d8c111c9199e1772c49196a0653048109526427c11f2eccf1625682cccf26c4c8cb11425c2c4b71122444fb5a09f137304918e31a46589b84da465889186f1142d09b1821063649504896e2ec658b311e2c4b509190e428ba0b5246438810ba1964d93a16a3046783598e1225984f93a38c26ccb23413e2dc589662245b53723e0de18e2293710619326c5991a608575371161024d99e62a4e2ea3666289516e32c314678b754c28ab792709d8b713b1bc2b45b23667837848906598ab3149184e45248d314429826389192e1222ccae86d0690cf514368b3246314608852b4588a112e254bb0c718217633c59923182628b127431c26e5896e32c27cb3029d2712e5b84b98e18f13eab92f2b65d87b0b718e6084f84894e59a9212e0da2ca4b9760971365b96217424e5b8853041a48d1592cd532d513))
(k 8 25 0x14327611262869a6244c5b8cf089a325689159415f0d356c5f8e30a947c4fc9196e16e439372d434c9d0b522ea88ad2324c421c718cb49c13715aa885a97649c54aa65249f91f44c27e38c8f8b72d44a94529253c899310da464938ad0bf34c6c93658ab2123262b29131222b43491a0639131a6588c12b4d688d18a408cd0122328a286524e4c4bb06528a549172b44a8a310aac84499a364629321823143144a8d22144cd3b0c507d274b11763645482c9131522dc9d96a22601e90a5898e364548e616218e62a6219633c2e85a93e1825b8c515d4ec5da4e06289d2ac810fe2c45a9511761469d8738b149c548b721c2c45b8810fa1545189519e314548d91762149b1322a62041ec45cc112e254ab08128c5a8e30811c6348bb1b26696515a23541)))
(br 158
(br 102
(br 113
(k 1 0 0x0)
(br 148
(k 8 19 0xbf1b20bd844a7e274a511a5f8c11d62b44fcb697613a5993617e16d2749b2ac5942740825299628c508ad16a3ac599362244c8bb25c2acc70bb05283090a4682748d5956d09b14a3f8918a55145a85da3e4f820c398a4841a7626c5251f294a08b52fc5685f97d0bf51c3792313623c5295628e106114aa94a21c1f4ab2821bc5a81a49197e4694613e54c2764f8ea11434855820d3b2fca494a08e45ca387710e23c638ab23427cb509f504b309d3ac13a27c638de0a293e3a89948c27d370552363044b09f04293e28899204bb3144dc09f5bcb34ec4c96729e3ac4d84c9762628f8598a517626413e5987523458cc716a65a4e196276a484fc13e8b9891174fcbbaea659530528aa9d91f224a085151f3044ec3485a97527e0c89f9222fa1129d82aaca0ee525570a5514c10c14e4524292469824fd1f3142c64fc8f94a4c4a08b1a460d2599b20ab26e6088f96a10e4dd3f2ecb7)
(k 6 20 0x2ce5949d16649c5b9331766244497a17a9f9174c42044f8c7156234ae8b713245d411b222e5745b98a5c49c8a5)))
(br 86
(k 6 15 0x12710a10a294c10f20464c126d4105145d88d3042dcd913b2d49b0d9295291622f411a6c836519294428c716a2756502ec6ca3218246a5234cb487916a4898a0bd11a25d312b227ceb)
(br 98
(k 8 19 0x13b0a08bd1c62f8b123e0bd17c3acad8c716ea08a52dabf8a082fc9d2f4b88e320c1232ca7595d22e4bc5297a1a4c48b1067a4e46c8ba825c44c94e988b894116e5f4ad96517a08d5042dc5390256c364bd1322c49b09c931594518d3294274911d68c8488bb034877044a4e2fd3b2fa14716e938310b62ad632ca2fa5d81dca5aae56c8fa6209b27c3e90a60aea16624449c4291f29e4d96a23e2d49186085996a9d9652fa29249ca50609654653114931d4509b96e5b447d631312cc6392736423e938d94e408f2ac468b30a999e4e4a794e4092324e4dc2ad473ad29)
(k 8 25 0x2626094a0679820734ec6092726233ca54642326794612708126d672ba1f4eb13b1d63044651729233c7f0aa85b06a22c9f9751312143e9362ac5087916a4dcbb060854c46d712d4a517618298a323ad1f0b722416652931364bd00beaceb18b33acae951232988c12aa224bd1423645a89114a468991c6010a1275d54159c505552ca28e9f95d3ac529454c432c4e4504bb042982b294514a988368e62b25a86086594a5152712726e54c988cf2d22ed3b1b28c97a2649d0515192f45a8b724621c5286ca6258929))))
(br 162
(br 102
(k 8 23 0x3142ec99504a4847cc894156c4195316a2ba2ba15d1a4a32fe1dc6449547c4fc8513f4ec69553314aa8638c496e898bb95d49c4c56715b028ebeace2dccb2ae9895d0b753ca993b5b42aa2d4939760644912fc5594a13e3223aca51a42940ea1bc9f55c558aa98ed285295325e27c639020c75549924e628c48c11960910911d427c8115a49c650690f41b4b53141f4bb2dd494a41822624485d9362740b76b4558a52faa485b86728e31d1331413e598b517631c4393b0cb2dc19c5da9293a5216e49c548c5264af9435c408992327d2716e2daae9534a4a1a722864ccbd0a9a3eac8e3)
(k 8 24 0xfa31a40a622c45489900ce349d622c3a8bb18e214294c14a4c697d2821825b86996239c276a08a501a4a512294879282ae8aeb1a0b2a52ae94114a635310511d45c444c75a524bc245310990b647ca98b15241444a4b121473afa3e847c9da8252419e608a58910b3214830992ec558a54a451c6996256848c5994725e2fceb06f464b88a52f4c502624293f2a64cc97923594b88ab90247c0b614e63865264598bf0bf30455867936295291ce628450ea0a7464bd16234c9d2b209d9021d45282051f2765b43aa52236524699622325e98a9c81512dc4ec2463e83e96e0ea368eb5256d0ad2acbe8bea3e2c5293141d61b45698a5645baba2ba8c89d14a2f4b5))
(k 5 15 0x224cd08f23e2249914e2c5312da5445948d14a0c116e26ca18c52ba5597a33c4e939))))))))
(br 134
(br 117
(br 103
(br 94
(k 8 21 0xc5aa2294bb851a8a0a54ac5da660dc28447041a569fa8e26c2fc4989f2fe4cc4daae2823b895a3a29c4ad4f0295332824d47f08e142468a394126a418418e226a4cd1d14e1dcb685c51d50d3705c49baa24b52b1376dc4e59730e5dcb393f13755c8e8774ec1dca385da86136a784f846a8e538528b2a9e9a84692e28a50c595511512353748c0ec5f87727e56c26a3b8ab94e10a46a6e14e358a093511a1c52b16d0ee14e3895726a4da361320a726c7508a19429c13aa09364282aaa228e1368e94a1632664d8505594b49f84daa213623aca0fa4741d5952340f6a080aab187931e53aca1163883e91a2728e83895b14e3044b93e23a1543894a13e26cbb4d51f)
(k 8 16 0x2848d0cb0752ec4f8a314e31c61a3a5149a8508c314632c4649d08f0e25d94526447423a4e8ea0755955126632a2468ea4a23aaa8475334d48d9452a42a44e90a051a6a1545091a1a4428810da554a29820544c719624c9685493e4f43089b4d48d17e2ec428fa24a13e274494475372a4730a911d47c6b09288a2ae8e90626e9589b8970ce5185e5451331712ba4653728e13a8faca13a5853f2362f29c93502fd3714e5c4a3a9a06559535544c113327e256a38464609429b89b92b2144d51b30ca5))
(br 143
(br 95
(k 7 19 0x49499189151594b491d07f09a93b5449faca0f68e851ac69b83f8871ac4ec8e83ba6e3059103ba3a2a225d3529ca50ab5042947d03aa6e1515049d8a913615d251022ca8e88eb321849d09291d146528cd27c14e51ca52d429c274a189b8f61ac5584dd5f26a518fe26a4d97a1321324749d012c9d1fc5387b28a27c1fc972f41fc5da6a2d4cb)
(k 8 19 0x2e8751026697628c4295f11a28a07f595511360972ec3ba6a214bd2322a41845e96a2945693e2a24e4234b516526a1c4a284ea4a2325a93e15a27c8988b97a4d8532ac3345a8ad1564780e252852a3a274ab0da1563a89911a0ea18f4dc25cab1fc14322d352a227c5187913a3883a8711652740c86926c2283888b13a5289a91a5e92510a026cab2f5592325c427c0a24689f66c66dbf26e9a81d40be1c9451a45e86f2ac49937504b5141056539474595350854b42824d9352cea284d45528a2355118927cbd0278aa27c228751222a49286d10a2349932ca7))
(k 8 22 0xea24616f23405e8aab2aa226a9c860a5a2a452cc78fe55d1728613718eb795f44c4b4a7a3653a8e0b294e0acabea0a5a20c659132864e49d88ba6ea392b2de54447ab614731c558bb13a0594608be30d5f0c118125c57c1d4ab0c12847f11e2d45449698ead830d5b5bd172861326594e55c2046985291e4b45a82d45491a4b45685f0931822145692d1fc14ea09326389d11d2ed3714753d3308d2669e854c1dcbd1a62d45494103f97a23a46495925125214a525a4e85e89d2045da6607f2f53d18e5f89f0bd11325a2045e93d11e5d95b04b4a39415944094d2fc8e84da6a9985d93e45d3f)))
(br 105
(br 115
(k 3 5 0x5292f16a8d8b7)
(k 8 18 0x8daae9782952f2b69d8cb25a9e896aca48ca72a22dc6141b51d29a5442d5230ad23616a9798e246294b72ca03988d24d3d246ad82148d95b4f54f0bf2ecb114d24654c48c2851d0928b7474b12a6c08589962ae23a589535c49689183195709731c1d86b0c71fcbf10297852855d2f25a594b122453c53cc74d42dc9a97611a0509864698e12f59ca50b291a4d4751372140ec9b85898ea789795a0a5a4aa68439964b4b729d33036897aae29627ccb294ba86590a2d44748d12f05f89b2844dc931375442d49b99650c2d4aba5ea6885024d3d5344283684ba3a29a32c9796a29aa894abb8afa465885e54b4d49689c82d5372862944da9a0a910a589960971222aa4999614d5557505894a50a3a0cb2fc9792b1670a532ca704991a44a6a2d296a660b389794d2a65294e5bc234bf0bf62c2957f0934ac66823a5394a2c4a6996998538b102153368c1364294e3340d65389f12e658552953d59517))
(br 141
(br 102
(k 6 12 0x13a0e25d9321264bca931c13b31cbb1526185a9362cc26c24a4d9762a45048e93a26a1769b8474f44bc932fc15226c558c34cd170bd26a738e3)
(br 99
(k 7 19 0x5884fd515644c94126a514a784893d2a29d8564912a41414cc6089ca6a8e93d1c65447d01dc678ea19e27ea89621474d44191a4747d07d1a453839d472444d4e344c4d427251d411821824d4cf1221355b43e8a0b2a10abe93d1822c448a5a2822c4448915c42c51d2342cc8992e2ac2a4e730c27655c265470aba4612353c9b87f16b24627d7716696962a88a3a6a6b85a9450850851626b9390b12d53b2e626a2352d12627519)
(k 8 21 0x26a91a3a14511f1514dd3523a4b94744c24c2f49b0d2474a10284bd4dc4dd1d29411a2943ca768c99e0971fc13525ca2a6e26eaa93b0a10b6a6a5548d4b44d44b91f464cf1c61192f425c5e92d2828f87f0da2b4a71066185e80ec4b90a2f4a711a11605b5bcab91d27c55ca70528768f81d93628ccf08c9b15145145151933c468a20bd33c15c418a30da538a284112256a5a25a30c5e8b792d2824d51f19e4747f35c2342f54514a55822cbd2cc0c304d48530ccf13a2ccbd15a17c53844ccf26c48d1d1224b826d1d15a17a2745389724a0ee4da260cf2f45488512e6189113e508619565d825c22ca70fe27c29c28a7a076529ae234998e313a24c5584b89b2ecb50b123a4dc15f554a505396a33c8e847d3b234c696925a9a85291d51413a8ea82608294a28813042be99a3a5645492214a14a8f89b1066b8c32fc738302618bf16a4b4a713a38d17)))
(br 113
(k 1 0 0x0)
(br 94
(k 7 19 0xe28b8b702f24b94726ebb855c9708619d5b18248c518998812acb717926e9f96306b0ab16a07d5953f1454ccb71422247f1251562ae6597e0ab4fca88a12661965f9868f84088b93715f1369f92329609905724d6524618c40a665f89f11628c2664d87112e55826d592825993a01589a9631362749762c4782dca193eba8991534cd1f0974bcbb)
(br 76
(k 8 16 0x9716e2fc4bc31c56c18e44ad2564bca5e9a825e594bf09104d226b498e9aa7e5d85493a0bf5bc4dd5729e44c12e4f8cb1372fd631571452ec2fc618bb09baae5b827d5713aaf8abaf62aebb92e2ae13e5d85d96e91ab217e9985485f8b70bb0b725c4f88917e26a6a2753f47c2ac1fc0b70f47f07f2fc618ad25c2dd332468f84e84298e15409a2a96e29e47c48d5127e084bf2ec0c71544ead245c738b70b706a21450cbf1ce8f9120b2a6616e39d1f13a4f52311213313a1a92525c2ec8524c1352ae594972668f8932a54104292350c4d8ac94f2ba59426c914fc2a24489192e9a8918351354fc0a96e24645c7393f15413e8f89791f2a22844bd991b12aa32c4da2e2a8cc9ce11f4d44989d2ca4885d88a0a12ec8556d29)
(k 7 15 0xa312f12f2fc9323e0ca618e702448925c2fc4791f48c2acb327e12e2263298226a5696e1ce16525c618b713d31d170c717e978baa7e08f24c5fa660572dc5fa3e3f82251f18e214568aa0154612fd3506089f1669a8ad112bc850cbf1662ec3889711726c9d0892dc9e8be85d82ad1f12e2fc4188927d351a122eaa86509b1542ec4996e9482ac9d39c81)))))))
(br 137
(br 117
(k 8 22 0xb789692914509c8a54744f027956928a48ab4b42724b44f2a24944e88d32c5949493117a0c52ad2d0a1a725151d22c1fc50cab1dd1f0494ab17a8f8cb51ca994e02ed1d2ce3151f0ee54ca729e0bd47ca329a9b81b5291294b4a59472cc5353f13f4bc2ec57ca095115629c1848515a0ab2ce66a8a1569285d8b896757d1d1528f80ee2a51f2ecaf8ab2a24bd3f1664f824c2d4a4a4a4b52915a2f4334608bd14e57d1f11f2921562be274bd4b4c503152d27e559aa0cd2cd1d45c5348b94524a51c25a629251aa538a292547d2712d14e2ec4f8628b325a53c50a5229a12f12f2343f89f24c9684f9762052933456825a334810ea18aa6a5214f25e6293f0c551c3349514e46807316cc54b4ad08d0d24fcb504bc9325a27ca7a52a29561292ec568a7151564990a68a4a5a5752927e09517f24c568a74b44b5190a9214c53542325d8a7474c7)
(br 141
(br 102
(k 6 13 0x16a94851c2cd2953c4a4970599774a4a28994bc27d3526208d4a51d05aa4a9f98e38c3044d44a5410ea2acc305a8974a4bb26e38d1f)
(br 96
(k 8 19 0x23248817f20c7f1a47183f98a53cb508d1413149a95618a568949374749f8234c523a4f8c312d03a8e32d4628811862f5270c54648e94e26a09526a949370f22526284b9372f52d28a062a6e1dd732760c524d45056a524d52d4644b4939472f2224a892914a5099e061a5a9482844ba525a4af8a528a67a3e17a1549495b0f60a727c710c64fc47c538ad30c8c83991a1d4529470a517a2b4a284f8f615a3982094e15c11ca30939462348c8da474cf11f0b50a11664689695a13e5eb4251c6848908129c8e8831fcd708e88ea725155b2a247c2f61422be2ac2b8fe224bd15d30c5147d1854e4b48aca5a8f83e98a14e8e8c74d4e7)
(k 8 18 0xa38ab1e4a714212729cb511f16a1f45692e4dc146514bd0f26785e92d4742ec8c93115a4d4464c50e74743152d14b23251ca093a12d28e488d729c3142b51926e678599692e25ecad9350bb1594b49aa5e27c628628b51221f44e9712824488ca6253c9f86299ea880c24ec28a979269a8990b52c47d11a2449289d15a474e30314cf166968166bf8fe5a825c5996a2e6232418ab31454d454bc4bc25d2d2ae33d41055d7f2d54709f30c25c589ae2b627c25d2f24e7381f4c5059a5a5a8a124a4754f4a4c7)))
(br 159
(k 7 16 0x10225e18ea08d248c50cbd84b8a29565ba3e09aa6e8f85ba8a2cc6391218e4e850c4d93e4bcaf8358a98c725cb702f98e28cc52ed2d33454c0b70c316e4085b97a8f8a0aca31ccd1625f52d1ae92810e5891f0b718e49c31cc54b44e8e3494284d72d4314cf04d4a28ab2924dd1f0c55bd2d04dd1f4b5391ae33cc1)
(br 102
(br 150
(br 115
(k 5 13 0x9394108d11f2dc4989b19631c24c4493e0b724cb505192655a522524e86394b15b204c5093a5248c99)
(br 148
(k 8 15 0xab15a28c1fc122938a32cc2ccc515a1125a84d4972ac304558b532d1704fa6e156a78b509b8a35e4a292629e918a294925c5cc2a84d4918d651822cc11362d65ed7749ca98c547c51448828c5949754c182a995b31eb1891af68f8a592723e3f893899122514379570fe22d4f22415b22449ac661cbd856ca491f25c918c1166ab8468ab3141463054f52d172dc05145a9168f8ca2642b92e06954c3b956292918a285146092e3140952dc9a92e314918d28f8b513218a5593e5d8be82b6b292e315174bc0bc2d4544971754d42acc553425e498598fe2dc24cc545c4dc5d92f27c3145b8bb17c2b64dc9f15b1fc5bcb30b54bc8912f11a25e6289516f4d5a108518a254a285b96a13a55859a6ea784a9172920d25a82d49511a2b420d514d424cc549c1425d84696e2ac20c24d492d45985598abb827cb69275bca48b991716a2e655a9e1271124f94f2ca5155748cc7)
(k 7 17 0xa31231124c4c727218e4e42dc4ca2e5e491aca628a112e03f96e4dca313a5142ec2dcc12ac2544d454cb72ec57ca19352244e92e0d612e45b3e0972dc1765ba6e2759330e2ca5e4398a113a2357b07f136b7825ca285d8a99124f85598aab93530c23425c254892dc2551726a65a3e15d28a062a4e5b8a0965156684b7976a9a3e4bc2dd170959510a995145ca7a826292731d25)))
(k 8 20 0x2a20c753c5ba924e52323e0671825b84f916182508a496b31c12a2d4ce93e53d2306593e19663b3614931c5449f06948d915342dd8705ba6e15114291b1a16d2c29196a4e4ba87f23eb9848cb709f5345cca685994d13a3f98ea5818e23e65a6e0c14dcb73365254d30eae83294f045a462465b98714a47cb551412e8f852cb722e4f855d5112a674c729212e48cc116725e53cb991f13a23e9c8c1515414a42d48f8c549429a52c5a8514b71469185b8fe948a917a3044d4c524a27413e628a592e4944e98e73814923e469414dca2a5249531))
(br 113
(k 3 4 0x4ea8a5a925)
(br 148
(k 8 22 0x17b24626ea69491ce45829ca796f0fe4594926e39d3504fae653c25c6fccc98f4dc27d5329e13e9182d46084698a2399f09f6646bc6bd492c654cb99992de29d2f1aa13e9a830cd51cea789aafebd8a996f14d16620d7b18239dbb22c5cccf4b45142354f12d5cc2a696a8250d9b0c114e48c15d25cb8afe22c30cb326218a608fe2ee0fe1ac7389e16c4583f0de4985a89d0a6a8a6280d23598a28a3146b92622491a5a2461060d25a982224a70e99821d8918b64f94711908302d98a46a5a2744b8a104289a92e2a246a5a29e5095a67a961421aa1bc05f53c692dc48c9693e14d06d21d2d0e65896a5d826ab789aa9e4bc58825d491824bc91a5a5a89f132274cb)
(k 7 19 0x4645b8e72824697124656416673a6a1d44dc15a16a35d2d25c4e80e49717c25d692624f92309689d2e65249f52c504a585a91628245d6b09d27ca78fe5885bd2523253ca70a696a6583148b4bc08c98abf8e70b163c7f14e07f4ad6f16f29e2deb58de4bc52ccb51c0b35452d18225a3152512527498896a322b46a99e021c8c96aa88b32464c4b126a2642d4c519e354bb)))))))
(br 139
(br 146
(k 7 23 0x4640952aca091930c3994e32c4e88714b17d0ab5648c9634dc4386f10618a464b3246284a51632622f49191918a504b716a0ab04c8692ad654dca09672a650c8f89fa6215691847cb7956b595b07932ccd08c85e98a6188c93129a1bc5a9232954f14149c2942742946d16a539d60ab16e4a44c99a49cc71ce6c92d)
(br 106
(k 7 21 0x157292a885489d2529f8949495348f828551464a581021bcbe93529cca82ac8d224c728e47c4a49d12921c4f81bc9aa522522588113151c4389492e27cb309d17d31c5090a23e0ab274a713e5e8538c510251c9115118a26a24450a5261a5a7591d)
(br 94
(k 4 13 0x5392714625c9f94b2664b43051b1d65549a91d)
(br 142
(k 7 27 0x26e029d571225bc810b628c29e658e61563f89314b4dc5f450a3652826e658b109125c3f94a1dc498a98569561569b91b0fe608ea1f4534534a72346684b89b8b71fc9789b97e17f4bc5f91b05087f294c7a6e4b4a74cc13e26e4988d94a9e92d314d304b9532926984cc6694b1ce2fcab11e4dc5392627414e69a722c49f92d18ab2858952162314b28e319a638b29d656c9491f)
(br 148
(k 6 23 0xe7234cd1422c44a91f062294568b50a19562948f96b18649c65a7e1564ea9a6c8c127246c2324dd990e74fcc689393718e5bc5095713a504ba99a4e48d94b4f40ab9825b49e9c693a5a3acaa935)
(k 8 26 0xab34c4894a62a7a2645694d16a0cb29a528d923e38ccd04685f94d2da23c5b94a47ccd4e431c364b10919ad0ca9a62dc629852c25442d342054b10ba18e4886391a26cb509e9a63ad651371b20ab5244da8e5e4b293113a09b92a2d5472665688125656c8f9511c63154d08d5f438ccd1329686c8eb50434c6c8910b125a534274d91d66288112d2b412718e628939862d53d1d6468992828c81a60a734d3324e3acada5a1c6668c55344e80be6994716e29a5689b26218e6195124e9691918a4e418a69a7a46c5489d2c44f4a51325055516f16e0c14f45251b073294a716f334968538ab863a92468a504dc7591a5387710e1fc9311b26e31cb785a98226229442aca55c9f0a4aa255c9996518e5f8c9a5a6286690216a12611a6398a16a156b28c50eb624a712d30c4cccd51d35))))))
(br 140
(br 147
(br 106
(k 4 10 0x5a829d530a8a9a628aba667591f17a4745d92d)
(br 103
(k 5 16 0x8d0e21ae5e8a52564dcaa9822744a92518a11d1424e98e4e4548eb)
(k 8 28 0xa55bcd91c62660b134cb51462a423c5a9b230c5d8b31023ac4c94e2345149e84ac5aa9a28c458bb272304a786ca8a5b98a0d32949d0910b73141624a4468b71764acc521ca28991d630cc70b747c284294d925c28a38c5996a2342dd2910247c4b89d0bb0ae871a5e4f4948b3244af94f11e4997b2ee54c9588718a2c475881186638994b44b44b53d2b41065652d1661b2304b706c9662945188d1066189e92e5e826e5295525623d331763147188d09314a4b46593a2f49491f4742644986091a2c4182428912de182a392946c0a53051b2d430d1f1450550f29d97b1361364b8b4a5616f2cca988d1868d89b94f25230ca98166b795f5b411ab7a7a282c28de11a8f8b589b574c113b25626ca28c308f2954d09b91a17d2336436424cb134cd706390a11b2e29e8d31d6539290fa126468951291625ccb515d47c4f4bd0c725647c7f17625247c5e8bb4744e89e98a4b49f)))
(br 107
(k 8 19 0x12e2cc5142940acbd2aec589b88209f2148f8544bd0dc4887514a1225694e3422aec58834a413c678bf166116528da60810a2f47312922c488750f6608ab12e234528672d40a74d43692b3047f0cf08d47c5a93b10a5189193b1665889489d8b51665344b9731fcaf9432564949189d95d2560c114a4f53b256af84f07f14aa681669d91b2ba60846a9a379234dc26e5296923c46c1f4a52fe2363895328a0e224c3ea6e14aa684dc528de50c2698228a4dd230b789327a5342ba7624a685232865388d93723d4f1292564f425d3713d26e538c8a9e8f9b20972c49789318224455c2f92b2b448c24d2f12346c46cad29cd3)
(br 103
(k 2 2 0x5e8eb)
(br 106
(k 6 14 0xc513159c594a68544bb4ec62aaa18abd8214c554c2e2b694d4a44ed4523e0c5514a693313323535031469594a696d04f98e30c598bb4a4aca5a7591d)
(br 143
(k 5 19 0xb75144a94a0a730c8d04f491afa0ab5154d2825394f0792ecbd0c325cd917e4b45a8eb27627c9a91d)
(br 167
(k 7 20 0x23a2fc9588ea46246a681f51d3045983154726a988911d630cc71712a61bc988b71d630c4393514a27c23a6293d266284968bb2fc5a86393523a65827a4d4bf31c494a54bc18a31c5d9a62dc4749f2d2534988c31d6478b30bf23a25e4755312f5749a94e9b8bd)
(k 8 27 0xbf0e64e5252562b4af898aae3ac6193531c5281ecbf11e29c608244c74c47589b1862945b95f3145e852812529449545534b89471452f4469292825b8c33649c93323614a46c99a6202194a6c8294698952dc5a88d13a928bd0348d32725bade02953d2dcd904ecd91562a45d8952dc628a6929246c791b11a2752517a0ad9b2314b75bca725a4d48f0d9045afe528a2ade2d4608bb18e4e48d8de12508b067514bd0a530ca09b24d4969591764c46391b14eaf89191b17a4f89d846d3d2ba5294d1964b44097e12518e07b31cc50ea2042fd3534c98a5e14a75a6e12f314054d3b56c9e9a66292b252638b70ab8fe0d329d2f05b95a55d2d1d6998bd2ce57d1d)))))))
(br 141
(br 107
(br 108
(k 8 19 0x136a485a5474f4a089ea7e292a7820d3d49452537016a37936136418e72469eaf624a17f27e29c8f8c118653ca54f57d09b17b1329e8a7166494bd047ca526c609232ee59c7395726e2d23f8c62da4947108d28a4949184682497b294294b113748d3d08d31c2342949b3042c44c8a794abe89191f26e5eaa21510a747ca397a2822e86d0c10892144696b28e1460de59ad219b28e58d7f2d653c9b97132618666d592945fd3f17f48d3d0b113230c48c6091a94820c4d8c71869e8fa16f13d30c6f1462c4186598fe23c28e5653d26e54caa94525253ca5041b1e39c61a7eb6a4e1232c4d3)
(br 105
(k 5 8 0xa38c72460a7a9259d2327a2b648c928a48e21a5472c439cc1)
(br 88
(k 5 9 0xfa2b49392b27a06d5443e96a2340b55454708d28e918a3a4e96881)
(br 83
(k 7 18 0x48d3d056aa2488950972349483088512e2849393b2d40feae9531490995749ea8e11a9486192f49c5253513e96814a06327c408a50d233c8ea6e2cd270e24584b93609149c2144a8e21061bc6d09e91f27cb50aa1061a49b1cc5ec24e2e93e1ce4a4a088f9a15749a8762044f51d1fc1271272d55924626e9a89d8a130c59a7a51cc730423e618b31ce264a3)
(k 8 20 0x248b50492f45688d0bf24e1a11fc491b41b5b504f8aecd846836b42c08968bd0544b827c4b97a0da508bf11a142618d095a158224bd14a358d0871096ab24d5371040fe9a88b2b649c4a8711812347547c56c31a28d3d23a5144749eaae9b8adb0a2a224e9ea7e54c56d7b05091a5143889b83597a27aaba4eb68a289b97a9a81042b93e28d7306853715c2546d23a9682d93626e26e2558b04a93636826d6113d56494a3a958368951422945f8398950e24d840839a4e4f89703892e4d45e5271045142f535137056ae86d24e2b44dd3d62d1f33cc1)))))
(k 8 30 0x11d11d19c5649982955b26648c23a49ab22a44287716715227c4692b2c44f55d3145d8958a52d4545714dc24c246ab9334743b947334042946294a482ba769b94708e0a5524671511dc55d1d31499a6a5f84dcb125c598e325249c27a102608b52ba2b45d8bf12705e62a6a0978ac9822d49b92715a314d34f4718b313d2fca529e27a0ea12323497a6e56c73a6aa489916226aa28574469ce26a6294f4e415b2fd351ce989411274a42ee56cc297b2a64bd3d47449c1a69394929653c9195328e2fc49d354f42942952734a25473aba1b239c9d09327651cc094903b39c8d2525042fd1d4945e94e08d2d44ec0d21824c4a70fa6989c97e494931026280d29a93d314ad2824a418a8e941252558a099a39c24e8e95d2aa4c49c9412524f4929621424c87392530cc714147c968cf))
(br 142
(k 7 26 0x9d8d717e39ca5831c1264598232d271222dd37066a5a97863a8a4ac2c53f19e4f4b295b1c63144e8a91764e499852852860a560cb2949697e11ea9a6626629a48cb131c0a529d3d12a3352f054a5e27c4d84bc4bcbf29e4f89b1564cc3b98218e53827c8f1560668d2ada6e9184989e8e6194a53142544dccd2ec11e52829ca51824ad370608cb524638792569e85291a0a74dc958c10b131c951761764dccd0c731432d2349c4acd734c8f8eb)
(br 143
(k 8 28 0x4c4c527e5249a9d6968910b98a72522e64a54513a28e26a1224f8c22bea482789618c5f44fa7e0feca8a882f98a3ba5a7584ea7630c918bf2ec458a309a9d62ecb50a09d64d53319a49ca693d24a4e46089e853462a6e2d49185e8a12462d4b70a50c530c5d8528a9852a46558918b12d45096eac819aa697a16c262668974dc4389d1d6a0a4a16a4c46182b95331230c4699a2b406928a26cab2dc4c48d24e14a618469d66289b8b51d64b8929275052914517b4ac618b711a1364ad2715309b514234b713d304810971461b4286ad8fa234651451164f5371371022a626cbd07330c5ba4a15b2dcc695d0b191aa886093f49d2935cd9)
(br 145
(k 8 26 0x151096564a74f44f545292504988a925a274b794749c62813e63a5a1aea8835cc7514bf96f296274608bf4a427cbb18f17667cbf96f2be2fc60a664fc9293909b8a894b49440a9a214ac94514d2942de929370ee59c638da2b45352d03b8b7b1e29e4586baf631c8d2b259c5c45952515a39c5b94a9985f42ac254d713e1ae9789695a6381dcd751493a92151535370a39ae1aea296f0d725e5a8638d74cc9389da6eb8962035c8d2fcc713e1ae979374ac31c938d74d455c2c53b092afa1574dc8d0b14ec29d651594b4c70c709698e58a5e13b4d47517d26a19a3494a09b98d19aa89310d626d3549cc504dcb12fc26a5a96e5d9a609f82f9415149d85b85ea8a4ec6f29e9289714e9b9390afa7a0b14f4c727e26e2dc4d8d35142f52535c988bf93719a5049c949262938938d70d74f4928c509396e159276514b724e6292512e35c6f4a44952f1ce6c8539d60de3accf)
(br 147
(br 103
(k 5 14 0x15a3ac2769692513a5049e9392843c8831ce25c5d8c1)
(br 113
(k 1 0 0x0)
(br 115
(k 1 1 0x125)
(br 107
(k 7 19 0xa091e4ac518b35bca189fa6e584a29b21510498d91ac9d9370b62056b2c44592b31c14a4fcd912625c06556f34e25ad65889f0b124cc70d94dcb09454f43657905acb10b35049d92f31c4c4598ad17a295532c25154711228e27622d6f262584a2896852d4714b4f44b0969514945ad311ac5acd91166394e1b260929)
(k 8 24 0x22c04792e1265a96627c0935256d15153427c599434b4a73ac5687593a948b104b9660eb25c96891545311522ec15a32cbb16a26e4ac8d06089326230d351354b4ac94e31429c16a4f46195d0fa2b5350b70b54cc9e88d28e24c548c318a9289719a478651025285c5370ca4bc4096204889296a4c460a7a2b427a529313149694e29a4f4b127cd306902244b4a72644a8b512d535291526a85a8fa57498811a69a6a514a69290eb2529687d10626a5a98a18a9e8534b125225a6295a27417614929c508b696a5bc958814b4549aa51c0a88bb5cd290a711a2d4958a94b4d50ea204999474d45b84d4a71524c85da8a0cb4d53d29612d354ad244314254469629282ec1d61d6968bb4a49d94e2a4d50fe51c588d92664f49298612616a27c4954d2c44090e334c7)))))
(k 8 30 0xc3146b7a7e564a891e2049594315353c2944acadabe25ca193f0b287352d514dc2a29b94313d2ba5953f4a4d915131ca392f029a25d712925749688d2c45388f0589526385da7a4d43a85290a2546c82148f16210e638ab31451c31cb135c294cd4bc1cc24cc508f0a516213e36652ca556d370a918a6397e25c6c8a39ae95802f847986a6953294d912a334b89354dc638bb30a4c4a396e0b551ce734c9c8539d625e15631c5a8bb18a3345fa6a17e589710e751c5b858a6e0934bc54cb718e0c316a5288d39c4dc7399a2ec31c9b962a68d727e2745ea66928cf))))))))))))))
(br 117
(br 106
(br 151
(br 93
(br 97
(k 8 19 0x8a84197a4e87111e438690bd0b6488479261061222b64a56918c4788784ea6a3884898a26a4985dc7910213a9aaa222a8c95e04698224c8f14f2447702248321c278438ce2ac43c558578d2479322b210e20d7711e5681dd3b10f1ac4685790615e524932a46e83b89911e24ca48559526382243b88f1351352f4af0932747907931c4d49694313c20c871ba4b887844959165324a49314d44ec9287d0ee4682bc5d13a54831c711ba1dd1907723c9f)
(br 137
(k 6 11 0x25a13e359314643e88c91557c4545491921cbb8b896321e51c60cbd50c0930d62adb921cc508792d22adc8c50592ac2ac2747750caf)
(br 153
(k 6 17 0x49414960525092afea294117f14951517055a8a4687d2b2a8846a6a2a29484fd351354b4cc9634848a830a8613e2caac98122a8c89f847a4a45c60865aa245452cc52865244d5191194ed69)
(br 161
(k 7 15 0x4b9350ae5ac14c8f0fe20c79047ac22e82998e1121744550f18c10612e3b8f20ee2e8430af4fc20c2998e2aa2b23c890a1e31b221522f4950c890210c38959191324484584b48b4a6e8a8468ab47d5d04f31e0b210c3184d17ac88c882e0bc0832bd7b31e2349687647d6b1212324a4242aeb224a8b89215048714d1212524ec989196ad49)
(br 41
(k 5 14 0x5d0c213c1e44e8672342584189718c9315f4fc0f24b8ee0ee5597b0a9156638258af45c2bc7f)
(br 177
(k 7 13 0x9ed9827457864a2e4655115131eb590e10e54832c3883ba3e1f55105488f91a1528aaa2484370aeaa24fd6b0c713e5c4c7841ace4fd1924c1322348c90e10e54af60952b23221528ab2a23e308be94d5a46088d464535290970971dc2e24ba3212eb48a90771524c48c89352c565370af152196375190ee4189684f0cb27c1ac97235511592d223427481126af8c630e4acaf826e3b86b2be4383b92e24c6313723cc5)
(k 8 24 0x9a88d05e25c2f8a918a1fc6391908318eb589f0871062f47716b57c20d3b0b4a2a4a4544545814948c84647725631c4fa420ee23c7956c52c1dc13f52cb294918e989810faa8864a5251c51d3520c52c4ed7b09d8fa60452d31196a8841a6a10e1d886314dd81b8cb62c37e5583b8c70951f43c82ac5498e208af922498bc8a3af6a78b493b45c4fab615632c234234a38c72aa9884c448ad26048f0fa11e2342c87d6542357f0649192524b5511848307108f26a308a918a0c2bf83e8bd234c58cb13e21835096b58234ada2e1846b0878bd22a9a8a90a94ec4989f2be3152b60c18e4987f15e12c1d85795617c35896a2e15111a26a2a84c4b52a424d1920c8b90e0be4f86615520c20d7113e05f1743c82e90627d5b0b88ee2a24d45a55516946422e2e88165466c8d20d8313543c044ad225d8311a4191f4ac63)))))))
(br 101
(k 8 17 0x24e10e25a4e8972b463824c9f12e29a63a521212a44392912915a21c9d30c49cbf97109092609724cb890f49d2915a5e89989491308d4949a894952464932d42a4a895e0ad252928a09352a49590f2f644d4709312913a549120934644b44391a1fc9a85ab0613e25ca909331c24c5309491a5e81225e93e318af47c13eb589309732415e1c4830af284958578508a6a9894894932b185698e2d493aa209895aa9896ae243c5a94d46409d29a57a3261854caf13a30c4f8932329a831cb18ba20c458639ba13124c3f89118e5683c88b5f4a68a686d25c0c31ac898771929882a8ba1e43f93a07f0632b5511512741fd352265791f2a409d4d4990b21e4cc9292f515)
(br 99
(k 8 20 0x2951724e2a2928969921f42ac464b1a4a1290a530d1915e4f84a5252a44a4751224d4908a4abe055aa224498a4a64899a2619d19294a4e4ac930b50a904baa2949211ba1829691926a49843048a66558948611562d45fca914c156234930932442353318c0ee3fa868f83583589a2bc2d8772b426614a498b54643a8690832642b4a90c3224264142295190ea2644486e8ad2a49f0ad24e224bd8a944d7113524e15e549432441ac1ac8f8da112968ab22615630cad048a4a2e9922a22762b4a926a95a2a14f03e95e3788917115e234b19264884895211e568ac849a769581dcad2acc5)
(br 115
(k 5 13 0x751210ea12d27e949222429595e25c8b89aa1e628609534cc4cd1f15129a574c9)
(br 97
(br 98
(k 7 14 0x458164a125a24c6490e568b093529424c4dca12740ce2aa1e4c94b4278a127621c9710a08728407d19c971e405c9110a0f24c44893a2b4bd05f0710ab4949b95b4ec3795222a1c48792b0b5ade2d6a38a3aa60ec9593b2869b890b06064b22584bc9694549480ee94882192559690411645482ac1b1223ca424655b15d1523243c8910c92742752915a1229691949443c388378710ec268a389d2529295b1acaf)
(k 8 19 0x96a528c894a4e4ac9a85489592613524aaa9631ba5fd3327457c24d332f608eb7af226625649813d2921e4d5191844d41064a49f11e4ac378af2755b09312710e1265484f4a44cd191d410e968af2de13e5345684a57710e23c9886f26e9296126a49c95926a88284870a94dc2845688f27424caf10c4ccc386f13515327693896abe4ac930ee14a4cc8f0a91272755b11911e12d73d2915aa88485872bc878d610e09321c2ad2d4a4494558ba24a3c9122861354cd2521ea3811cad1065c44ec369525744ed2b11e276294276548dd50c5fc5fcc095a0ad54d7b4649d05493a3248ca6a21e56d27024c5910a15a57864a9a549812ca0fa2ac2a6d695a15ab894d4642b52709937449cbd1d449c49cab26a077174a922515))
(br 85
(k 8 17 0x1fd2d15d0998b64b49d12e9486903e93a23c93050d2921c494948ba5a84f8aea5221cc104e952464af12715f13a4889f26a43c56894a8e4c4bd03b8711522d45315a27c3f8c1044a66282608af10c50cbd13360c5546308c8ee49a3e24e46414c56c5d05d20c3886d3243e8b09435343251305d4b42745a8992b424e948a1869174bd0a39221543e8f28a8a08a68a094d5547512d4540f2a091f07260c1e4972b44a414c47a421268a850c871c454c5f0989264cd2512a15e8999208993b12eae89d93a2b5152ca09523d8343c12a2f8458790b24388793a12a274338790b2578ad2f4c5)
(k 8 19 0xad0831fc106c795245c1fc9f12d08750d3513514320cbd09922c5a89095101ad431c5150a693a54a522968f894810e528e2648a914b54c454a6a6a2f45a9260a693a8a8dd15a5548f8c10fe8c8959251225945e8568a385e89122a14c9704719456aa628e1d45689626e242a994b27e6492b1151470ca2b5530962e92609e15324c9588e66c35835a1e8981746b06b44d431830bdb0666c9fa2608eb584b04b14c49890848a2a46421c9d03b11350c25b1e0932756512b22c36625d292f64d4a18430d2564454908a65eaa63785e91345cc50b1a2a1295541224d4a915d4a48ca4a1222f495037a52da8969152a22b49590f26a52d5b0952b6a185146f14543d133144ac484b291515a27ca8aa62562b44f8961844551924c24a17a9588a9224b461cad0239269b837a1e6289f0bd25a43cc122c1692528a97b2f4830c547c63)))))))
(br 115
(k 8 19 0x5e820d2d17a57c9489a91a5384693e2144889a8908a109929cbd13350c29d1f1675444793a24c0ee3192e26a548234a591329c2425395214eb29431292742da51c8d11322420c89952242a1a662523184cd3522649851d4b54425c4a5251528f96623e64889887894a424e84489d2cc20ca92a2152649960954a45482865ea522a4a8879274af0a2a524ac8b8ab0ee25cb388f10e0bf9132bcbd0a39564e8a509d2a4478a38af24c5753717f25d2112112122657a9612b44d2d0a390f44c44d2d26a59824c535471354acaca5243ca70a7252484359374c4c5)
(br 139
(br 137
(k 7 14 0x27e04e91a5256d4b44b45bc9f94e8c83054551c578a3a422da92831c548c115e465451451fc2a521046ac624464855abe9682bd2d274525254a451c9f9572564dca28112634a951d250c94b44b44b55f204192469471522f53307f2be94831d5b15b52d192ec1fc55853966166438bd0f637c37c638a70a71a4ab8ab2ec504969211251925e5472625942945d85d0de8c9292bcc5)
(br 144
(br 98
(k 7 17 0x35213530c318b30672959133a0645358518925254c428a129a1d4a90488bd05eb52aa8754a44906148d13a948b21e42cc605650a3986488aa8ea04e13a0fe5e8965d8a95e40af2ed6b0af6244c5350ba295190b5a3251c494b315230c4645d2b42b661947030aa7ab6644929862b6504532bc8f8d3a662ccc9)
(k 8 16 0x2cc568568b31224cc4f98e152578c90a9054a9a4b52926a1922ad330c34649d15f07f2942cc2a496986a38a9aca0d62a4989554d427457c9a98e2bc5e88d2b658d1f08fa6a998968a3a6a2f454af61662aa31d331868c94e15357c57ca389914a5989d2f630c5783f99258c10c6e89d10a13e374af0c747cbd95205793a648ba97a14d17ac8b1a9aa2a16b4d48c92908f93a296c69790b5a6a2a5151352329685689d232b28c9a52598c094f56c4b42345e86b4d4a491930c23e454a69452be65ca389f2a457cc312d5ec41896a32b18595352c64c49489f95252460498a325a41c4bd4ccbb))
(br 165
(br 60
(k 6 14 0x5997616655c13e514b31569691a11ab9892a6a282418b6a6654c24a244891252826497917914715646a5a4ccc515116f3144895f1710e60b24183f2a63ba2a1352a25acbb26618aa985996b47d19)
(br 53
(k 7 15 0x2ccbb23e2821668f8a1292a891914127615e6491929e62a4a18951d4505d95a2bc5e94714e28e324448c711927411a4084ca8e324bb2cc4644690611a324c54b4554a384b55109f2be5bd4729259862ae69a85b48d0a5464a9a6614d16d2a49694f544a291f2824ec5b44e8a6864ac6a88a8af69285052519f29e969692be3f93305a59f2de53cb314f1cc99a6a26a3244499131515)
(k 8 19 0x47c62814a44859992968a90b31768c89d09691f2325991a232628628b6aa22a515029d2525a08d544bb18a2922a5152cc46437c8d20d8321c13e156418bb0a892d51c75d1515147c8c9662322b4b298a438ee0a882b5512cc9599913a166baa2a1cc5452523243ad20088952321fc63b0629c830a61763191f18a278418608569690fa2f44688fa5a464b315511e284a38b32325cc8321c5d03882a51518947c14e8aaa228ea096657c3d8afa5a1068c8df21c23e5242545d65428a254569716552d0630eea08418774640874b5510875c4a08b5a322f48d125256b4820ca90b3315152ed6304a86f8b5a3e9691a455330871150c55056f0628a721c39a562e69f8c1a7627e9b856a324cd53)))
(k 8 20 0x5d825a3e1cc3f85683b95e2844f8ab2e6418578df1564e86394e0bb1dcc50a38a295631d2954c47c6f84b8831190bd2353308f1a43997613e6081dc832bc0fe5d8649572ac2b98a2c6106386b195f5442a259ad628e4d4559495bcb28968ab1669d85a811a6f86120cb79761064f8750ab14223c890df18614c2f8891665bc970955cd3305da663f816c5091246425aa3b222c6bd82f8a8a4a255653142243f8598c526a465330b327c2d8998b31cc35899a764ac6f81ac4aa66266b597612e57809a4b976314c18470b62746f89f15e3182f4b325a2a2b993358d1f014c6356f1baa983326a578578a920c5cc730834cc23ea884b98a2d424a648ad2a44196615e2da559be0ee25ccd8418c65ac3f84f91f2cc5fd3312b26aaf8ab2ed1521d67))))
(br 74
(br 154
(br 169
(k 6 10 0x4aca71290af4ac559260bd4854709497a32c9d09497a29c910af1224acc50c506917a5593b13e3050f09095613a22463a5232cc9)
(br 153
(k 6 17 0x2ac31a66c8d2d25d8cb1675dc03317a558732ec608c710a24c6593e2d26485584898e13a6588c821d19234b4929087494bb11b17647cc94ec9585e8ab1823146f8bb51c5a48ca9618e13a648df1964ad27)
(br 161
(k 6 11 0x2fa8789d91f2b61bc0832f521176a395e37c6384ad471ec2ec43c9da3e22443c2fa5d92d464c512d4a423c53922176638242578df2ec8790607731446d69324ab)
(k 8 21 0x9d90e5d84ea8e176234ab0bb2244649f0fe23e0bb23e9d8c649c52c6f8ee32c458a70bb31c10657c3089214b2ec290a52249f05daae31c55893ada648a593b4ac5445ac5653b4a45a425a8e35615e2ac53ad26286592123629c8c91a13e2ac64a3e11924a5d86b14a31c51d1f14e2525e8c214e2ad2760c9309d10e1554a51911a2242749f0fe15b1214a4bb17a0772ad1f0af24aa385488f324174df05da762945598e32c1254ecbb2a213b2b25d8c70bb2f4484af4a49f24c24aa394e1475a49387705ea7e49c45a7611aaf8a72561766398a01c53b2964841b04ea76168871511194a4a909f51c4c97625c27ca501224e8810f65d8a524e25c46a76628af8dd29c0be5d88307127c3e89709f31cab0ab0fe3145485d98e6485d9be14e4a4cb1cd73))))
(k 8 20 0x35224821eb6aea47c8c93112b28e2ed912342a6b68bb0bb51c5b4ab44c44c4c4bb1961f45785d98a43d5d08d0f64aca499d15e90862862a2618544ca48e21762ac8d0ab50c938a3b222ba9097a055a92574b19275acaf861d4326e58cae85ea8a43d5312b23624e5588f96b51c9b92629206f2f4628c754c49d5f0bd51c1565eb5a1960525eada09d2ac5d8c71744cc8790e17a1929392612623e558daac814ec68578fe5e89998a2ba176af9260ab49dcd0da31a2a49d09385098a2a65e95627d9d4841f42eaa492b27447cbb0c51765e827c57945564cb18e2a623e3b8c75753b5542d6aa94727e57c8c8b8aca5b447d5d29204f8e653c9b91f28eb985db2618c5244dc9dae61968d926292b19332ba4fd590555430c521cae89f51c5555f484292afa2696854c4fa8a16d6354749529))
(br 154
(br 144
(br 163
(k 7 19 0x4893a2f561322614989656aca293f15d7142758d2361222f42440691c459b568ab020fe4e829c994c56905d0c6b525149889a2d2c091f1691a94c49d2a427e8f89291f24c1f42ad652625d89894d454969922ba0fe57cad8ab29a6492d17a514c515f0a5534b7821e52b1a53412235238b1a96aaa514c48215550a7a8aa69ad61432d5d1555a529)
(k 8 17 0x250a914e13e598ac97a4e8ac91918412221cc315626e2dea98c393e2a68d84fa66498388bd29d29093abe13a27cab47c13a1dd592ca2be4c830ad24642a62749f05e92255a5211b4a4831fc2b24a4af14e31c5498a1ab30c9994b1bd1436ac4f93f5ac2d2c6abe13a6343c8559322aa5eb822aa3b80395f0ab2661991a11a017c9f11e61ab647c419294fc5986e861a4a13f24ab595699855a961861dd3766cbb0bb0998aaa524991554c3143c820820b82309272d20f2a988716b494af9562ca077314358629264cc5852d56c658c996525a32d2909d454c332422a578a70579374545e8aa85e84395eb591b4a4c319122a4f85395f32c5ac0c2a194e494659772e615f2ad1b47d0f))
(br 67
(br 179
(k 8 17 0x2eaaab49412e25244cc5daa29282ca9298a9885da1e2629592d011ec797699860d6d554b795321e8c82ed2503152523443dc1266256a9b12524d496925aa38a39492e617c9d89f9271925252525637449c25c8d32c2cc9d8c60d5956a492b19699a3e27637c8785789315d33e15d5b58f4ec8304592713430ad607f5b55f10f14121e578df232a98478b31492eca98df0a41bea9855a6618c418bb17c5245d8a585ead25757531237c4ecaf12d5045ad512c26142ed191c4324ae90f24e64c2f4969665dc05a4b36cdb14ed4705e89d5a4a89714aca189d9be18152493ad6c88578b78fe0af63d3b23e6585497137515)
(k 7 16 0x9d49460446893276a88244c55a4b89490d4a4a9892d13149c5a4b59532921af4eca192b12b2d68795e16693857d316f45254116b544504989515745252d4541755a4a992d454469552de4951909f24a5bd33046565256628b78a710f4fc6344fcbd6c4a694508d4b4a8854c5ad3b32429c9f0a743d27064a6262cb892b12731447b461866c55d28694829c9f08d2ec649512569985988d131276b99332863228785f47d59))
(k 7 17 0x2a6182a3a4a2668c85395349c1bc4f8d389f4ec54d5f17609954d4710f2761662bc1f50f5d4999512bab4a2a28e4949391929e43c3798a19217a22a49a4e22a4e84ea5a43c49c87aa251c4682bd153142aca893b2925352509591a5d89d88791a4cca9a3225a13e24e324ab0c94ed1f12b314644bb09f019699b1a3142a9769d88b0ce17d1913f1193142ed1f2ee3b899aa643d591e41dc629532365bc95855a4e2aa5c46492b4ccc3)))
(br 144
(br 148
(br 97
(k 8 19 0x9124e1c4468930b2126564245472843e9bd1bd1245cc5f0c51422f4a48628c613e2752715324e878b2abe14254aaa152348a694a0488c9314498ee6ac3248d4b42a4535271733151504e952256629272860d250c62862857a861394551c5540dea1a8e5581f54925a32cc921c28aa182f56f1963783792d57c478af91a28e4f856d4753c27d3321e17329c5ccaf2ca4b41bc7131457d271ac21e4b45e94e49c6446754f23428a6cca704b2ec7105494e4544990632c4f)
(k 8 15 0xbb0a92cc2bc968a297a2ecc50b31523485d9960ca0a954d5f11f1550daa985d13a6282bc4712e5945d8a10612a6af97a15f1fd2d24c23e1522f4cb18a0ea43c96976a391a29255527083025ccb49c63aa623454d8925a12625aad91314e51463844c7f2ec1426591314e0fe5d96616629d8757c9f07f16629a4b48a8a714d4309f18e14eaf94328e09d57ca48c527e29251d5312747c64432411cbd17649d49346a18939434cc19243c4d0b33144f87d44c8714713a31c1841847318523446c46926147234c557c57c59af628e0561146111aa181cd5b1492b2a18ee13a534a915b04993a5356b49c12718d5ac9d2ba31d5511a535531042f60c2af863a8628657d4903f49c41aaa0fa31515174ab))
(k 1 0 0x0))
(br 172
(k 7 24 0x988bfa5aaf93e4dca18afa8a13e57495aa62a657854c931766389594518a50d4716f0bd18219c54c9d1431bc186a9943635272c61332751912747ca6893aae5444653f05909724e348990bb50ca68a551428e5e89729a21e619532345545545b51954c554c52a22349faca10f26689aba27e09f524a693f57c9b9330bb27e9d8a491930ca3a5a43a521e4a094b)
(k 8 21 0x4542a431d190aea3e658a727e49d4b2aa46c959470af494999292624b42da25655cb298a464af0af51493843854a1e13a2f4a29250a9534a495d2bc2bc7f087aae4694351c21ca399621e2bcbb06f1223249398e53c51428e438de53c8787f0f62ed5f25a1760b312632caf8c9236a992d2340d65754525a388a2a564cca482be599252342cd53292a3864863846a6211a2cada65c2943d142142c484955d17432d5f2a42cc538cb49c51422ca692522a2bc2e94958c8798d2e2274968bb2668c93e1162cc8785e93e28e27ca7045845ae224e4e898aba28ea492d21c43c64862a8e5781f45d1662245393e37849cbd0c5286634315472bc17aa386f25a2eca709117610450caf5c41fc488bb11519224c9994d2745d5710c522c9690e2c84f8488ba25a648aeafe2ecc72ad13))))))))
(br 103
(br 134
(br 109
(k 8 21 0x9a8672e43c88510e4c89312e26c48ca714621e11f11f625352ca43c8d84f94d25a51d232e44d4ab1466091a2ae8e8bf15e20424a8f847a461234b45452528a4e4a690f0674ac11a4992b21e11a918725a41fc4d91f2644dc9693b1a4c112e0d25184c87f14e2145195e14e2ac4689b9828d823e9292d4d49591b2825f844a3a528454710851322351b0c61fc4549b1554e414610e8f94725a9c9372469a89c90f1ec2369c89ca565e4349232d260828d59474bd)
(br 115
(k 8 19 0x21c3c8274b913223a514a883ca56ac97a23a5a84ed0f24e0c632c43d2325a49c2b24d455ab68f8564cb19c2248f26ea1849d430bd13c5588b20c49c9f28c2ce1361e4558892824d51f17549c9694611d2f53d09a97a9588f9411964782f4a32b251c3a9329c88f92b1392f49188785e9468e85196f2f2ac88f0a189b2465e84d89d2e48e92732c0f24687f24e2465caca9082244ca3a0590f2264cb1722bc538c529e919370cb4f42ea4c93549c59c9394f11e4f4659374e40b91e45a9969591755c272474a309193e1265a8a30bd49c25cb932c8ba9a08127203f90650c9951c32d3549cbf)
(br 139
(br 81
(br 186
(k 8 19 0x3984e8891061c4b50ba1126184989b204968a29252845346908108f8930d2a89250695948d112274c10b291a42829c9d18627caf0a8889234b695915229c558b29862bc8a829d31274990b511e26c4283048c93a126468b54d4cd89daa630c10627d511a47d13905d51c49420d4d2344e53503491a958348ab12c8798a0994d45d86511f2741a42347192647cb5099093274508b51529289291f16a578469512f22bd394742849c8e337e53c38c7126e1c618a509a529a56c6094e2d658c7193b0c5284830a10e28f89b054d2b46ca288d93518a328df0454e418a8d90a2624d46fa2a2988f82c90626cbb15113211a8d84d145634bc96505626c8a8c555cbd)
(br 193
(k 7 15 0x28a2c22649d0a54e44ac31420d3929c2a260afe5b420c01ab62741069c89ab1815e5389a8bd4ad390a755c8f95b17338c45050471a8e6088109c86929c4d91f1c6ab8418d61262146d1861825d8e206f13658ca3a5643c2ae8794e2b64798704738c91a360b523e388a125a30c0e25295e23e1c4938da08d94a9a89b24e30c4690a1122a49a93914a62815e4194a30c508c10c323c8f8a71762285089594a1428e85908214e4c93a928df)
(k 8 23 0x7b4acaf26c9d4d44786d0592d4348a894226a4c8a90c313b0e25a91a09aac65a86d0f24dcaa8994e4bc96528a1392568d84dd2b2720f24d91a20cc505e88d28e4e4a68c20e3164c50c55e4b289893a2b64f8832142bca88bb16a4e46286b11e47cdf03588f46c5494a0b5186468850b529430d2d0992bc6288f8508af2aa4d44c8bd061295510714ec28424c3c91a294c50a091a54c4d04698a2645a88f818ade5293722426e28a538e358c9da8e30a2c6a28a089b31440af29c823a2e88d136204891692949d0544bd26a38d391350e25a98713ab5858d390af2e631429c5a9354e44d4bd5447195b16968425642af22a2b28528c54544ea9a1322c24d44d49ba3e38c4d91a0e24dc8f89b29451c4c4b091d26aa889da4e5a8938528e22345ac9b05f08e5a9352f426ab492749429c9b847c8d4942d4bd119514bc84d94a9c8958348a520c2c90f26a62982106106ad89f0d623c5951f37d67)))
(k 6 14 0x4d07b2a256c4f84e90210a4684e8e24741cc3587b2f4634428750a727499062926478e346c2c656c8311a19c5354727227cdf))
(br 142
(br 90
(br 81
(k 8 17 0x4e4932f43688f10e29447c8908913924c0c84105f09ba7229c93164164bd18327233a449911845e4310610614e49193d32c8d0b39123883884687149c9b93d1a416450812834a9a584ba89d26a1961a4591264e48d56422cd904e9431c46089309391aa689aa7208e0563894a8c85641cc46a722c889142112528508921166c86591924a23232c250891846c8d23184dd3d14d19609646c65a7a3489eaf2364448a505341290f23e1c55107a34851494a9)
(k 8 18 0xf61a49a8a517a1523596d0bf17c2fc6704a27a198412b611e3882ea8f8a3a9a5846c53913aac89a89206f234d904595204baa2504a90871bc258ea2744dc938a92c21bc8f8554750a2109395642a44bafa4d4bf0caa7214e38847d390834ac9190e4d414e388a10711ac48d4d2728c8564715e412e469b22ea5340ea4b8e22ec479521591d43e8d92fa152284692324d4bf4f4cb08908f1d4225990e23645486913513922406922ccb1125489d1b25fa4a00e44e8551425288c8c24f42887d18912444ace1263497509f1964f44491a4383489d2fcc1))
(br 94
(k 8 22 0xbc8bf2420d95d4578c6a6a26a132938d924616326a594655649c8ac8d926e4e54550ca31791543a84d44dca32aaac89aa720aa13928c2aa6a4ca36006a11a4383f8ca4e8b2ba86128a58438ab222c21c5f9450a292e509354e45d82746528a519210bc8fa17e3a8590ca59449147035564690ac8a289a2a83f93a09d12e2a86f2fc1541ec3b93a13a5f85d89e4e40aa4f8d69a85849d09a0d449a4209c86a1c53528c1341fc9d1149932c28e1464c8469264e491a8a0d409c87121d510c2274354d41553d3041329c87513a132348188490c227471099304a5)
(br 78
(br 101
(k 8 20 0x1550bc94123e3a97e548d9050d1f04c8aaa38ba4f42ec47c21e28e8d8d91748f82c86aba8ba84c86ac28a8947534bf15e0e29e8ea235591431272ae54d371574c4b093d13b27a4c49b921266054ac247cad8ca50cab8a7182938d951d650a92420b25192631209921c6c8a919490a46046cc32a4b085493e5f85f86a24e438c10e20b097e2a8af0fe1c42fd591572a443c548af25648c99a860e2518098a92628d93228615e9fa320e246460a7a9a83687f0c49355942388da62262c795226a1fc871730bf4ac50d0f23ecc89aa461644985f94636525)
(k 8 16 0x11f0af29410611e3b8934d40ee4ad3523e0aa47c992fc4645381cd3b23e5f94a0b3aae4ecbf142a1855d354f42644d44caae50c509466089d89315ea68c489a8a526e38d3b2b2484518c30294a34d42943dab2484228552bc2944d92615250a360a30fe5f82a51b23c5d8418772bc65055a7624c3c81ec792bc7505448795e284ab89324e518c10469825481bc52875142478a32fc28c5904d04ecbf294ba9230bf4d45b11f1dc518931672bc9911f36525))
(br 82
(k 8 18 0x2849c92711e4ac3497923e03baa2134c1464448a91371262b68f860a9a4e451caf28c0ee2842697e22c448a715224c638af21c08615e9c89b28c4e4bf020c871192fd651334e4a08388a196320c5f869152a898209a0bf264c12f223c3488915223e50cd1946b08578c3843a464ac9b9825e49ca9ab3820caf18e30411f23ca92fcc8820caf12721e6085446d0ea5fa720d626c2bc4486d182438390ccaca4e44497e0bf1742245f94623ec8aa20fe3a9329284dca911229c4b8a31262bd1b0a317e17e8dab209914e5789da7259521)
(k 8 18 0x2a42649b8930f228423c3885f26a43c9b9865185194e1590fe1cc4b88b2640b22ed510ce1846c8a8867116094a2aca0ce2293528c4d43aa7a1761552132c0379468f9212ec28ca114e9c83c8619465583a93b3025ccab8a10c34951b12323e49c4d89c8229322a42a52328c49424d7506a232b2814612aca224870a312524c658bb0aa2a43caa29a8b09574f44e432c56c5d45f26e134c18b29962289ca4a20ca31396444e45527aa2982054a4a1ec8727a484c7)))))
(br 95
(k 1 0 0x0)
(br 145
(br 144
(k 7 18 0x4293a0cb14d595451631864ac4accb0cc8a6ab2a390f2e48509d16514eac8ca46819646b0e2b237d651565154109b9be29a49c5b42e44c8426344d92712743d6517665829cdf1d4959432365e82e42d2a994d28a132a0a865e451ca1a4e5e8a945446c5e98a0959192bc9683aa365654311e594a5)
(br 158
(k 8 20 0x6a2d4564959691692e413c538a38ce2a24fd2b21e27624c9f2a65a91a2322e232c9591a2a81a46096129a50c2a24091f5a44eca89521029a8b92d4234bf8cb26e1a88f935155411192b243d6504d97213c51c338835044d437cb90df20c4f94e07932d2b11b06932c609791b24090a454a288d8ac8c1234a298a0a886096528e34ad21e45659950c9b84d853a1e8d8b92f202e972514348a6af224eb0ae20429162d4518d21083cb32286c6851428a02935714715852145a828a429632a2349616355932c6c97a1be15937cb894d21e4ac4491917250d351022f44d41acbb1862bc2084f10e28426aa696b2e42e8548538f22d43e8b297226aa093a23240853469095a9a4dcbf89b2e41a54314d5e4bd32c51c4785e8b532c9b85d14327e4dd3546c75)
(br 81
(br 193
(k 8 15 0x1354acbf94324a1822f4cb11e26c53853c8f90249c5389aa1e2c662aca18a26c95b3625624e0e24f8d616550c9290626ca516517627c6593207d264318690ac8c647c538349152fe5e4428e25a8a79362a46289292b18d18a264830c523c4d94a0792a2bc89b0d213243c8f96d5a45a44c8ce0711366597f19d5b5592f541085059c6913263cbda864644490610a0ce21c8311e4d487a560875fc92a3e1764d86c810a43a1e37c9591b2f45489590f24a6286729c24a1f4538a288a0ce21cb510aa383e9be0d25944292526a8789b32c8d)
(k 8 21 0x42826d5919620c214794d43e8d908a4648a8acb2226aa681c5592649d02c8c124a214249894d4a68d923227cb505655122a5a8d231426e4ad5913626e59c5154f24e2ce31460a1eb78d90585590d25a8c51b204d214b08c5505470852868f832832ace26c30c8559462454569494564968cb10f594565a931206432c791251968f865885163594a908967c8ca6a25a51c32a9584d462a9a47c655659116505d4c4275350fa0cb4d4418d906513a284418d92ed592648d0b894126a274628a1a2ab487916522a2d4629315e42348f8938a19572368786593e1969590a29aa89950388d20e22a23491a0a44f96a13a2149902d041943136428711a49a89907913eb29515140cb91a32e3894ea183c90611a1c42749924e658ca11a4acc55646c97a1251324b52b095aa226c93912071112a191f12b28292a1e5e44aca92320d23048c93e0711063484d9325344f8a9564a5))
(br 67
(k 8 23 0x47cdf11e0bb2642d54109b2944d4670991c42948f01d4a52624285d91a0a64c8478d25482345048f14c891b22ae08326c282ab84c4c4aae9a854afe2aeb596129d0f11e19c23c9f10f2ec3129aa562fe0e25a54351c4ac63ca70591c4ab97153450d270348a529d1f05452b176ab94328e5ad3714116d087aae5fcb8ade2bc4d58115147c99ad292982b381821b4a288b12e4d82a24c97622c4193e1d48d10a00aa5c5351655907d2648c97627c9d0106c38b28990cc2716514c2644289b515591652a2284ca8429321e42651566413a428329321e48a9450a2ab2304bb5e427cb38d25e84c42749893e5e8564bd6441ac7502741a48b564bd1b22644fa8e03326251c3497ac194e08b5645384aca727459459559284c300a6ac87d0c64e8491821e48ca6a578ac812ea391a54d4d09220429c95a822ec9a8d92d4cb)
(k 7 22 0x3494513a09f2749594128e1352749732a26ab286928a5c88109d2ec0aa5e93226a0ea5c85510228a4289910627c9b14d13a508468690be25ca70175350aa5844c885234a908c8534d4af32c6285047530a5445c53514d314df)))))
(k 8 18 0xc528e09b1514acbd32c5154d09c82d2a29414ac96a8e5198249428c2a2aca3e59c3aa862720bd4b432d5951c26a8f92d22ab3a7610e6f94f0df4fc6344c49d18a08e07151c2ba3e18a4b89694e51a360a36546f94f28e05527428cbd18aac9192625153d08327a2d48d8ab4cc2762ea57cc8b1e4e430424cb54d49e9461be2e657c968690a72f25e8a9b0e4942c2a29252f25d4208c38d21f4c116d644182a2a7a51a8e0933044d53959c32a4952b27228e11c958ab60c1f59114d4f44e5675c418a11b4ac9c97a2aca30ea20c2d4df56527)))))))
(br 135
(br 101
(br 94
(br 142
(k 8 18 0xa89152b65185a82285f8aa06f4d4251352349904c8de5ecb38a1a8e22a9a89a9a34bc25e28d5926a2caea2b24d4c14c44c49ca7a28e9485f826c9aa62518713240d21929f95d246084116398518de4c8154631461cc57c994d40e64ca72988ac8e22a22492a0e22641a44887d28c564a596712a64851a522862f22d4a326a564a5865c95644255854e459cb894326a9e89a822c9fa86265591921161f4a32fd1f1551431424e42856313a136454a384c8910d24546f1594d5754c49e91b252908e3)
(br 138
(k 7 22 0x16b39c5ac938e726c55d231311fc59c1462fc4caea9893d09f47d350bd936bf847c38a464d43f92124e4dc98a8601fc272640fe4c8590f25549093d2ba51c5d3325e41c8265352865e42649b5f450c264832fa5ca624a40f2265352f24a52b03f9164ac49ca389750c9b851ac66489aa4638d2f)
(br 154
(k 8 20 0x2c6324a393d1860ee1462f932978791a3524108a18a4a8e49c62d571434f49b82349d0b2079274a588b27a648939462b2538274790ee3a9690552652321427464b122a250c91983342634a391f0f24f4b90c31632ce49c49cd184c8ee24ece8572864ac9d1634dd2f1742a24c859093a464dc4d8a7564a498208dae62549d9231574ac62429cc328c17e325572c6a5a621574ac2559155426246d2b1775d4b298b4f4146255314dc12a918571650fa5144f4571456442344fab25187b0e68fa5225e31648d652360954bd43342286c69372724a49ea421210591724ea8625ea39510fa2425455524e12a25c4d8a74c455461a5629208e5c8c94f4e7)
(k 7 16 0x9189087f272a095514351c485272b65445444e84d89d10c9c8594bc5452b047d5928a4dc2856d4a4939430a3a86739511c625e2be2d2beaea49ca093b05d24e948ba9ce48c39c2109793649cb68939472be5049592114e4ed430a194161d232144bd1b15932a51c6757d2ca9c8348e70f20f22ca34a460d2a093b16d4a4c14c53d))))
(br 90
(br 142
(k 8 19 0x2fc388a18c9873abeac8ba08b1222e95205d2a44b09fa8638d190911522ec5f8a712e9a859c9b947073174489161350e247c6b25c4e84dc388af4bc4649d20c25ca889d2ec1425787b52c22ca7143073122ac8ac9065f44489a92525c5084d47329c29c50ca90e249d472fc7505d12e18ca584b9270fa0a922c398ae0f63384707b1dc9503d92e18ca58d626a2a4bb092a6a4e89195e6483889512e2a4a313714325c116a18a1a7a48c7192a12a4183889ea6a1434f5192bc4dc18c3892a1ad4b0971525d81548c8712543a94e0c61ce4594637855c4589e809d571c66489a8b23592e5041ac458f60462e82a9762442540ba2b8390ea458bb2a41dc9d296089254830388448831a417c6b59c37819c5f08260c1ac3922c12717c8b0ec59c7311f11b19c938649ced18318670de3e94609c9892c2918330561223899b1ac4d47b0a638c11f48c8b26a1bca329c8d)
(k 8 19 0x549924ec3794705199249ce7034a2a91851a722a294894a3213d48c2baa884c42e4b68bb146b399247c5389d48c8d0811920950d628a518bb15e0ee54851c5191a1dc973252326ea18c488d93d322554a88bf5b52908149c50448c9724e274539ce31e8ca4a1433255909d04094148c5d8c626252c10a3053124a1cca30e24dc1649d1594f48c91a2fc3d88f891a7a24627a8f91a0c611a5151f28c2c85d51f1f42d651495aea564c4a621312564693d2ee5944c47b52c1ecbf2aa948578a70f620c5d89713a2fc750810591924e8545312ca131575252320268ba9893a469551250275312862eb3a2242757d12e13c268a911a11a358ea262152ac8a31311466488122a5248ca7a0a90329894908d3249c87126e38c7d4bd35))
(br 70
(k 6 16 0x32405d274b92563243ea6a4c4b28a7022494976464458c30ca1164d430c6313e0ae5d9461425483b9924e8a704ea622ed210d62551d)
(br 78
(k 8 25 0xa701749b143254618ea5649097212323e4f94708c8c92469787d0cea5e2ea4a9723a89887d30c2c24c4618a324e4dd3513548c990750c30c628c2a4994c4918b5a6e47d410c92469d85f89f1190e21f44d9464844a8630f6948e74544d4ac84c9351061320735d441863063304b089556418c450a2988a18730c64ecb0a3e28618c39a8e23251c4ca4a15226229c8c93228e5098607d26430d1923e4f97e0ac8d95d4609472fc0feac9191644124611f24a27c1a8bf254978af2466481dc9948422c9889f23211c4d86328c28c1d43f8731062ce518c92fc143464919251b22647523e3245195e1325d81dc9b0fe20c2861b88328e06a3b91f0ae578649163d82fca307748c24e5f9061321c41dc7f152464af27c286928470bf08e989191371c4464831252321d4a130c5d47428c81)
(k 7 16 0x4f43691d1861f42543c860932214538911925180ea23252454a7a48d350d2057a8649c4d93526422c18caf2a51d0ab96b24aaea5215d15d4bc47d1d09a1e4a9324152648da26e15e13150c91aa28e8958da1e423a4d5512e22462194712f1e457a7a09b1cc51a525d8369232e426e2ec948a324e4c8bf15217d4a4690bf1d42464c4991352ec94a3a0e34bc548692e47d25515)))))
(br 96
(br 142
(br 113
(k 1 0 0x0)
(br 143
(k 7 12 0x4694608b50c9b09f2a424a52ace312a385cd670ee29829d610e24e429d43054ace92a4605594eab85656128c2fcaca860c88eea1a324e450d254d407e11a3593128c2c6518de51c1d458c9d1432f53561410c918aca6a2a2504b0ace2869caf6053a865fcb28a1ab255d232c61ed3f)
(k 8 20 0x28617e20c2a54322e9883187124e4dcbd0beac64d82f426e50cbd1324ec9d0f29889893714e2fc892729a850889132368949391122a45f8918a32747d0bd15226e3a91a5140830274dcbd052124448a91362fc2849d0bd4a53125413126a2555918c468a70e249c29c9e9372249496a272528918a58268508725282692a1425f85927a9c8528d21369481c91a22439c9d1390871d4468bf0d25a82bca5142234a949422c07521d591165082fd590bf01c97e2848314e0ee4daae1441ec991572624bc618a14ec5193a0d6174af1291323e83b8b51424685644d8ba114288751324a83b86b0a713e438c307e1422682849b4bc284618b628c4dc53951252578a98538d620cbf06b0bf50d3b29519)))
(br 146
(k 7 14 0x35a4f5410aa8db26e5d4988995b52916716a5a4549294d40ab14e9e9022948b87526a6284d84f90a4dc14a9aa3e31a2ae62852a3eb28919295b49e85292a23e50c518852d41464bd292848d0b499148c39c25146246209750a145c4d4519192da948b68a31ce1d53d09b27a97858ca525247c284b50ea5f8314812549d)
(k 8 20 0x9e850c8f89f098898a865783ea922629d91f2d45385a90a26c14e5a8ab1764bc518bf274810ab87a2743e83b89f23e2145396a2a47508f95638c4291a9a89912913a1295b5190da5280fa1c4ce9374d4af9272321b64a56d0da5a84d27aa2846caba7a27a55d511295d49384f55728e5acb395526eb6897aca262a0898a8a25e26c4c93714e4aca4a862f24a4ca9172829c86d86d93928c27a9891f59c0c35ad292824ec9393d2a69b81641f49b2ce45c2f89f14e31230c73a622724c4350a347d57282958439371370a3525311311dd2f1592624dd1b09587920c9c8a726e47d434d47197a04693914e5b52923ea294326e63411aa2897aca988bea3227428638c8f95e17e4e8a90792ac5199d13911923e9494a2520832949d0ba4c43d0bf1d447c5591a9a847d572c246ca18e314716748c224235294d5311794e42521522bd2f4d5194f4c5)))
(br 81
(br 146
(k 8 20 0x5249e850c46afa2a42ce26c5f94a4dd6527a97826ce754c2bc628b384493a11a29d6d27aa092b48c6d85b49390229495a2e15e30c5f9321235248f81069593723e579392922a44289b17e529310b518a4685789b39c274994d424428a5aa3e25623e5f94a2640853148d13226a214a5232545570c50c5234575512324f42c64295155c690ae9312349e9192da2642d45f8ba204a10a506347c0d221c5d574538204bf296274428da34a4649aa7aa485f83155d2da50a2a13710e29cc506928a4c4b51321024e83589d294af4a41a47384d16a0d24f43121a4a1aba8f8e722e2e8428e75b41232d42f92747c528c515246828646d57214ae8939435252b052a3e3149d11f0854bcbf3244e447c6491224e3488fa6e624949190471511168f8632bc0d24a4b52325385085085d2b650c97aa2294a90579924d88f95613623e5a9762ce144c30690388ce49c4d86b16a1324e84e9221ed1f2fd1d)
(br 141
(k 7 17 0x31413d4c471a5e2f48fa6a51c538a524213e2625b414e17d5732e2d4bba6a9585e89a82eaee3155713529d1f13d51c23462a3238d291b648c0c54dd310d68b89884a826a9892aa18712f412a5ea6e17a38c650e32d425d3d2762951d)
(br 151
(k 8 25 0x4285aaae15eb385793b2928b81355949188116a1749c9272f42d25e9392526284dc3397a45a6229418a34a320ce34e4395e36c4f82622c8710f226a9c97a4849485f5292942864d4bd132276346a8a528a89aa3295819c8b2ac4d42a25e9354ac64d3713a5d9062863148c8aca5616a8eab608e4dc6283da3a0c512b3245705e13d5724e0572bd1712e21c22a9893508708718137a9b8ba0474559113d4e458ca9a2e48d2b23a27aad92700ae45a2a4f4938348c64ac91a6247457a8624256cbf8a1a627384a93925cbd042992474a904e8872f48b8970f228456d1d2ec9b0b293a2a2264a09492725649a858c5f13220c4d88b27216aad83193e52c95a62256544a29274a4bd1432629d89b82d44ecc54c53d14a484690631168e84c89896b2f4a1034a3a4d48aa325f8e3)
(k 8 24 0xad85f89591912a264a88fa23471a6a05096a1352d48d12a8f84a8452942951910616a5393717e38d1d04d9ce46442a7a2620b3a3a9894e12915b2a28eae660c5ac91a6a0af23a2f8a764c29d2747c4c48311d4dc4a4524aa9674d498a562a24d4989532565f8e32f42825946197a29406729d5d13a5c4939870389276449a91631ebf95b17168c4d42fc6315d22d3109a97a90826c630bf18f4c48b4dc26e458a14642842545a868d6516a4d44d97a988a559d1d0af54c48c2f56732e5fc238531671ac59c1307626a2795323e7389a8548bd2f23253124654c8ca2a38c2469a80d2c4a4630c9da2a49d2b50c27a3124ad3524e246b09754c4908a52aa464046afa378b6992294a0a562569d894a6a2a6909192621e44843253148c234718a59311c65ea2e1c64f5514e4504a993526e51c9d8a5454c5))))
(br 76
(br 146
(k 7 16 0xa115e47c7391710a5049a894941047c739372bc418b909b2ac618bf5742bca1174a505f85f8d63248f94a06b29c9b89b2bc2fc8f8da2ed1d05d16717e22a3652f2321562bc7705f8ee2e86a10e29c591670532fd1f0a51ce9093a0bb2748d)
(k 8 20 0x909472b6a184acc30ee26c4f8465371294ac8318948c51c10cc915d5044c58925648d4304e9062a48c84acc32823e9530bf0d4918a39a3232a185f8a1a5635afa8a80ba9b95e15ebe8b384297e4dd5702742e8d193e26c834c459c4ba4604da6e2e53128e555432f53508313112a14a4197e26258d5b2460e720c8c84a919112364bf50c30ca99350ee2bc6492311a2f84d4649234c45789f14a5e85f8d60ba4d48c85e992294a99368e8e301b68fa6a2fca19311c656c9b97a46414e8f85eab223e59cada964848c92f1452325f88fa6e2864648d26238d1d0b923a28a528da15b4746488c87d11f4d4a294a3a8675352ca5b4850af13728629c958e314251426a578851b61ec3988d1768f97a36495094894a3e38c9897a26c5756d06f5148c86d555390bf1352865e8e30e32545292b23247d1b))
(br 161
(k 7 15 0xaf2d52547415e8e8f22ae2f45c95917e4f4a491f2545bd2127610209f96a9191a1744a82d52332411a5a96d15236864a2a11a528538282b2a5e49cc694a5b42a697a2a4e85c85282e992578c339c24a628bf2765551b1352f485)
(k 8 19 0x19ca50910b52d22c92912b14a648a10a11865483a972468af09595e2c65f85f98614a2fc4a9721649889092302394a978a126233a3245c8bf2629ab121523125f89563422e48c9799262826d171154bd2711525211a628e7246b693a05c8910ba144b512a205350af0e75b45f992284548b68a14a428e06929c8d04b205290915942d4c905387a9a8a4b0225216a46ada62864a4e02a902628c905d2e49d0c92da8aa7a2ea2ae29c6d8aa8f69e87717e08d314555491429291909791726c32e4b9370af17a4d83d89e97a0f626d252428f84bd3d56d6318c4dd1d11904f52526a464314928bd47d291374746dae623ac18e604a4c54f4bf22e12b215350bd474c32468d8e3))))))
(br 138
(br 141
(k 7 23 0x2545c9272fe32c38c7722e0c09921d4488578c52045c9c60d1a3e6048b9c655c96ad62c29a91d14a30d372462ac4b93109391f38ca094924a4c4a189392f13e51897a6a2be49d2b09d25e4b8a712f4744bd290a345c9baea11f0cc4bd270648a338c970afa4e554cd96f2c64bd2b143474254772461c628d1760ca38bf27a0499529b8af14e2865e835a5605354cbf0479922fc5e8a547450c50cc947cdb)
(br 111
(k 7 19 0xab8bb28e9a8484693245d59b45c4856509a9765542f4b903b8a19369b8b914516a315510c5484c90995c52f04aa76544545791925851d47c26a48c4e89132a5dca99929e83251f49ca694104e89110a09b16a97ae250450d5324e11f28a51a2e18a909925244a8db4948c81f42ac499222768e98f12f5f40ee13d3b1bc4093547c4189f38c0b3a3a1469aac68f95326650531)
(br 101
(k 7 21 0x555270b515113e5e8751762bc5c85193247c4a48e84da5e1ac8f92a274c907f1361368f93b266be89593712e2e4618a750c4dc5355113611f4dd1d2824a4ab8de08faa21dc539572f45d89d16a4cc2752724c09f2665e84192e1165a89349cb38c314ea384e84e83ea7a4849b97a30c5396748c4ec95a322a42964dc458a314e2d52b09532535)
(br 146
(k 7 16 0xe703a9ce2949789d0e72d52712f4ac5145b4a536c544a18bf4a42a2a5854b1226490823ce349d1718a13d49c284e712747c948a698a1ceb6857a2e2745490a09912aa1847aa2464545171523147b02bca55441924d9515b40da529524646289d252918325512322149684d93225a488a90c93120d2be864aca4644c95d1521343692a0da9488b85fa4e2a4a194a15e254c5129274a3)
(k 8 19 0x54448c9b8af0ce2fc4b45e94e0db55c5390e1ac4ba3e2422bd6f12b57c2f453ace1232f54713b23a2da36c8e99268ca095514a5aca392349c9494f1810bf1522845794f13a2d55708712e5ec9a89b2f4644419ce12a2d4529720e212650c990b505592a4c9c60e3264b947c2f623a478c3326959430bd38d370649c69382f45ca5615e2e48e8a10aa9b84a89a97a8f8a924e2742d45d89924e31cb48c32862ac5c8a923c2bd190c553d2305a8c923c4d92708f38c5493545c2f48f84e8418fe0fe5e8b538c3185e8e326c2749a94d2ca4a45a8c314a8c8a916706b55cc8895a6e574c511f04198a18a9b87138c988629364d51708723e51d4307110617a4d8a918a4642f86b48c50d2712753c49cbf28d2f)))))
(br 98
(k 8 25 0xc908ba7e12b24a142c196745c4952f1922f54538ca18ac91714b27e254c94dc46533025e6494b4944a88d2b28b8a52824a51f01ed6324a26c558c138ca68a729e192514538ab296504928a347c468a525246539045c5e9465947394125251c9288712a2fd452964cc8fa6225e9e8448bd29a5049d8a74b42969594527e9a8a288d013a51a4a4ac608a12327189b29e29d1717a4e4aa93d25a4a47391f26a93847caf17a90845c45c649462445294d4944ad3512b4a49793917e4849693d46c50523)
(br 139
(br 82
(k 3 4 0x479634944951d)
(br 94
(k 8 26 0x25c9506f2464d448c970aa27c6b11d26a1dc399c12662f8095474df1ac3b88e0d628c4989f282475cf12f0aa1c473825d590b513ab0a3a27ca4b66085146266978be92a6f855182d284984bc932bc5189f65c4d41aca30fa1352747708e2843889f282c484d4950954e428c918561234d45e49aa7227c7113525e27c26a388d61c83588e1263b89a8aa50496af626616a2749708e93a3043394125a254a31352ec5089f23425c5094513928c57817d3524c4e5490c9296594aca5a27ca0858d7f07713b1264d46b644ada3aa8a3e4a4a78a71364ac2549694125255c4ad1b11d5b428d3912d29a4e4a0a4e256979c60a31351ac3b89d0a324c4fa3e1fc5096d24e53c418a713690825a8d9464bd31)
(br 144
(k 6 18 0xbb1928f8830bb26ca09312324696d0c9137132578c71864284882686cab24c4b6932594928c92549494d23a29c4e94f)
(br 90
(k 7 21 0x14662c47413b5451d252504a28a8a6a2844e4c18c10ce55ca091e5185451d13a204488692ca27c948c92551f14920c5442a26494928a4e41ad3509356c4e9192828f94d1064a49888f4bca78a712706853b26e97a322768d93909d098946535272da3165544292a47d2538c47c8d84e847946929391514bd2b)
(br 142
(k 7 19 0x2444c8c115e15e15ec88bb29631c6492a1392c64a8a8a964bc4fca94942a57f47c9882ec718ba0e3494a30f24e838ca98ba17651c9889723623c4e87b2541f45d94623e28c718f21c654cc7142146608c34dc3055b09529c2552b)
(k 8 30 0x4d84bc9c84c92a51c468c918e0951e49795625e548979722b2b08489469a832226e5d91a6253513a26ab289aa9252d8d0b2a720954d5511394bca589aa921924e89aaea27d9d059d3527e5d4df2a226a9794b1355244d5650fabe858c4bc932662e4564c91469a89ca92aa828d352961e428e5544f971264648a9182594950c91b4c6a8a1232ed1947c4dd4d2820c91351f4ac84d90a1122e4af1354e43244694b2b2a88558a114631c1329a976324b289f1224a8c12f65051f14d4641922f82ec60a3e3b88308326c4a93a9694f14e4a47193125625e2e4a58a912a5944dd4105d8a917d17435a5e2a2518951510ce5041891b182c69311424685048d1b41b446ada11f25ebe96d28e544a09191b25952d0af19211f324a30c95044a8a12624e89925253525))))))
(br 140
(br 154
(k 4 9 0x4945a89ba364cc9793d11f4b44744751f27447523)
(br 142
(k 8 26 0x14b2865396726e8f93b25e638a313e1234fca912214348cab1750aaa765740a7615791791d4a8a464a9672bc2a44aa4e037caf13e284ada3e28c5393725607e93aea12637c5192f59424d2518548c1be579521940a121cc130c564cb11f2ec24abe97e2b263c2544c9264bc958bf5549d0718df13763c9e9591594fc65926071a4a4e5271be21c1553727a32c5f8de1c65652f2661be52c9b93d28a59c9795d2be55c9c95b2662860de6fb1e0a712a49b061c62ea49b8a1c626e329730df60c3886099d4ccadab28f82ce29c6b63cac89292a4dcab8bf1464bd2b093a962968f94325e4dc959672b29196a36c2d4a195f0e22bc9b92f17e1435dc49443a56608c72ae27e9c860a4e264a5)
(k 7 18 0x15525e2344f8bb254919252ca246a68a505da464e49596551414d13b3045794a4bcbe971494db1374a42aa8f96d2ba57ca992b1374a44952f0755146d92308d2462ec9293928a2fc95a9a294b505aa4a47c4c92b0b527c52897aaa2ec09f2d49591a4a452a464e82e4578b52445d89f24a4e4be8810244979371024e4b5535231b69e84aca52525652d)))
(br 141
(k 6 22 0xee5cc5b55715e5441b52909d91e29c5fa3a0d63e89b91d4b48f94a4f419448879057a7a3a8aab0a26c4f8a3051a3a524969391554ec919211434a44d8e30db47c3e92a2524f436d552144748f94a2849897a2d44e935)
(br 142
(br 143
(br 82
(k 5 15 0x17114750cbd9350a8a46152a1b120872a4930d1aa2ac982244448a30a3946648519b224a9c899)
(br 96
(k 1 1 0x129)
(br 74
(k 8 23 0x5745383c8b509180e9163a8cb1362c67181c64b8651d46307924caf0bd28c15e25c918ea1944489911a04c108cb16a5382f86931c69c0f6ac84d5e4c292536a24a5658d07532c48c2513f274448a59231464cd312c22d4a90af28e29c5a86906224cab0751260931d4791360de4888d0af2643088f0f61b41d47303c94e2348b0c714e5583089c9125a84dcaf14e5184c81bc470ba3a81357948c448b52a40752a4af08d4e4cb09328e4d4919311350518f23095128aac82909211628c990518c29c81e4918492bc7516a5e87a0a3926b188712e50c5652315d52c21c4691e0d64c88b1561126382ac9192600c24d4b2ce538ce1562ba0629c8ba5c452cb88c4aea1dc930991734e4a1a6a126bc86394b1124e451a4611a5dc6582885f4dc684692a22d419cab272645592ecdf)
(k 8 20 0x1272fc5d2743e9390870a915f55c1754332c518a1a7249c9295126a5a96102743884509258c3c94528d430f60518e2a8943126978a2a725844d9352f408b1d4bd1562a4aa848ca70f226c5d8bd156a587d0752742f41361399616a388578b529c61ca28a2a66b38468bd14728648cb51635d4530cb30a194988d21452a214e34a962bd2521c2a4494648bb27450c928a91562a24996a12625c3c82d559274274ac9529b82d44e8a91c45749183496a989711f41e4274712f52f0c786495e1b44f1521e45e863d4724e4dc8d13a2c65ec4eae212550c4959126e24ed18aca9617ab88c612f14721c558c610e9d92712e29d6705e8ca274548ab22ca337c0ea15e4e464a6e2a4bf8fa2341369b98e29c38c3b88f14e2ec9d029c71514128352b24bcc8817cb2aa257ca18ca14e1f45081eca71c61f45090e2a9270a74d415432a6e26cbd2b62fc49ccb0bf49499))))
(br 153
(k 5 14 0x32c5ccdf27a5542464a53f1ce51c4aa4a26c59d270a594732c52a560bf4945292313656d2f1234dc718c1)
(k 8 25 0x7385920c5495f1761ac539270a31961ac539272a65849aae6196b18658ee23ca5821ccb1be5553f1314ec2966597718e4d4b0a5e04e8ba2949386f26a3247389f90651d4309a8c92525a9832a251c9e89532d251311252ae31c23d6714249c1dd3f1ce14ea3a860d92aea597f2b2484b392f2f214b25e234b3a8e989960b532d3d48c494938cb26c49caf8710fa2844bc9d15e32c5485499231c5d86591a25432c23c518951069796108f49432d272a24d4b503e855453a8ea185f0d632c4d9465e8494a53052b0cb08d29caf93b26a16a2f5430cb49c7392f0a53044dab60cb2d4262ac93d0e249c9d27206912927473afa544379271924d52506f1f4264bd12a29413a978a70fa25e5a865a4e4d44a8a524a958c128e5f8498a72b27182720eeb79634c44787927e6446d9652ce4f52314338c528478579469587193a28537)))
(k 7 22 0x9797708d04686f4e4a325e4dc4b4c927e9a8a493910e4b42a86511a60a3e5349e9b6514738e32625e84b44b4a31354f45f95b2ce4dc5089693727226a519271ce5149ea3e5e88f1be32c28c97a5627498a4217a5a827e91860847a5e264739295443887f15211ac495d2949583244ad4d36ca08951ce9085293a23e5a86dada0918d629c4b91a51c9f93725e254a695d27a5b495a6a49d25)))))))))
(br 115
(br 138
(br 101
(k 8 21 0x32428cbd12608915124cb50891bc918a321e1d44f9362642922555110f3247f04a8b523aa894e126b68c71862fa11b51c64aa24ccbf16611351c4192b11d30cb584b07513249886a46132878898c713a4f82d43aa3a30c8689d54425e2528e9260bf5344d34a65c1b4428fe2ea9e99212b4a44ac10a3f8da6496b2ca29a8983e9672aa2cc30d1b11b23c4fa3a19287af624629c9488913a17e43d1d5b4a910d0fe03690a548959551d49892d3244489493a17e8e8870969121f4224991521b42b68e93a5982249f31c4742a69786724c4e96a13a10d2aa4e85faa621a89a8e26c5183e89d2f2918519922c25acb316a5ea4e1311469792916648cd3)
(br 141
(k 8 18 0x1d4bf0a397ea48692560beafe3a97322628c4992b4a427c6190214e2acb5129061a5226cbf2bc1c42ac579521461d4bf0bf1e414e1c4ba8954ad294742565347f0aa146578631360b0ace5c4bf0ee49d1d1292e244c2fd1d2ce1e42952f15e48c498a312a5493222614e51893a921e44c82c8a723e54429aafa5210628d270f25247f1291322045288ba9248c9b07534cbd09b91312f23c3ca9a4a444c5e82bd134a52b10a6280ea57936136448550c615f2941222e8892bc7f0136b38c789e22cbf1fc4c8972f41c44296a0a32949e85197abd806ca311626c5ea4e15d15b5349e95e2f45298a08511e0b47308f20c8e8af1160af1349b12e24c5195225e0832a53d1022242a4990852942fca330c13d44caf1124f84f88f09f28c4988518629a5495334cc9)
(k 8 22 0x429121a426d2906924e26cbd18613723e255511511b65ec9b17e262938c332414626228e8994f49c8f97e1652fc9595e165066a986317e2ca5eca32d624c449272462946d86d9564d82752b30c9904594a03aa3a5f94f2460fe2bcc914a4c8b5051cbf2647d27a0618b24c9262244a49d03f8935344489d27a4284c8c91c4a904d992698c508ea6e27a9190f05498e3144b862ac62e2918b54ac1fca31b62a24dc4185789b8be628a330c698ab24e05d132578a31b634c5593619236c6989947c27a3151f2e2574bd96307f28c6197e478518a09291c414a5789717e27c5983f95d28c5a99216929a4ac2245a9925255114d2144c81124b42e95e64a462569486385196a25a36cc9096a3e43ca69532cd7b26c2622cc624274274319664cb3a1d4d6a8231c5c4529922d4c685289d5b416a649474f42cc9e92f29228c558bf0fea6a4e0af48c3251334d25)))
(br 137
(br 101
(k 8 18 0x4740b22cc534a92728e8498a912724a4f93213e3aa6624207f485412e2594a892325e0be264a8a3a5e89e88784c8aca7aaf8bf4742348795329e5989c90d29a2a24747f13221a5482649c886aa25e91a15f48430439a3a59a8e0bd51c4d8d348ca709d1474744c88e94e4489399219254c4984f25628a5984d8be11251859a9e1121264693e166548750fe2fc5e81748e92328e1acbd0ce1d44f92b08eaea5a83a8fa28e548b327408d53c4f8a695259827cb362c3f8bf29d29)
(br 96
(k 7 18 0x15d2d643ca0ace23a535252f2284548b32be34c4b49282fc2ce3ba5ea885fa8657c30a3a256474a1a829982828e8b94cc9c92724a4c8968b892725e9c84fa4a51c8787516117b50c48c295612a42beac8a92641475455d1125ec539674e40a74e4bd8bf544a18a91c51d47c5e4a199923a0ab12a2a51d56427240a3e23a4994d11d1d53d099a5628214a9c9026281330fe28ca093d2561a4a75441fd5f1320710fe0e55914e4ea3a49cbd)
(br 76
(k 8 24 0x15e4e45fa5ebd96d29e25ea194726e4ac5492124617e998978ea17e4e8890a3ada53821a5855f28649d4725e8d8a30bf14e26d2504295e12f2864e8711361f4bf0a129c12f24a4e9271365f97714229c4995612d0fa2348924a2864e94d14e24c54966948458db14614659818c3d8ce274358bd21e22443c4752512251c9c85511a5984e43c91d2ac7519217a6da860ab50d1b13924a272968cd09ca42a390d2369384e91b2a40fe46ca397e4bc26cdb12e2a44bccd19229c43cb357d1f)
(br 81
(k 8 19 0x14113924228686a3a53423455912324918ad8468894742ac670b191d5bc9192227c205390b30b3474a708d3252911b13d23a3244489f5ec2525749d50c4a5271a630825e5e89f0ba16644a5213e3485989797a468c90a748ca691714acb84f51d041891234a713e11a448a51923584e4bd21e27c27ccd1722947f12d25227c4a53908793a474a6afa1295d48912923ad0820d411714756b0b332452aa21723249310d0bf09713aa18611121ac4b4949668e8558bf244498a713e1a62241368e94a5ac474a70d32a2ac853a4616a49a72018d935c44396645c538cd1562fc252474bf1a62348b8825145ca4a08911a2a57117a48c978bf22e6489c8c946d1f)
(k 7 18 0x9485a9261664f8a114a1265c8751292743f850d292bc5f94d14129c324d3051c930a393926e2c98a5790f057a52979331592e22e45ea3e09113d4ac3f94d2722f6a1a52156a887723e4d84e8ab27c2525e8a91928e855d9f026c6b4ad5f13d43c5485494209f5651f129314a70bd04597a628c914e4743b89f2fc2523f9a60c5129152468a529c534b91922f257c314af854cc551cc914a57812b315290fe2944494713a5788d4bc2e4d32151b)))))
(br 139
(k 5 16 0x57982434ad92929a2143d98a0f249843ca698a538991464949991f)
(br 134
(k 8 18 0x5842364195516143c5651d26e518a191e01443c97ace88d1024745d1526586588d2c26c44fc4d50f28e28e9593728215e0f52325aac854854ac28e8e223aba82a4468bf2426592713b2c22a45fa36428958b0a1e2424ac5b52351c21ca6aa22569b887ab629a26a4dcbf05c96917a9a8d34f42c6af89b4845844d96d2be264cd0b094d4d452aa207b564658b50832fc2a4449868ea3612323a8d88728ca710f08d91a236a8a8e0f69a92b146505390890bd11d2fc5649d2d6048ab64dd3922450c2e48f11d2fc5989d2d61664da821660fe5fa6a1664e561246518750b30b928c9305f8a52e428c5f97a2724c8b50bf51c69a3602591b2f4499461464794724615228c9929d1f030cbf19a9a8bd0a11022a4a693910a28e4848d564484a50528bd2fc4ba760bf15629454a6a5348f14748cc5)
(br 147
(k 6 19 0x2f45a8b305194b224234b916a3352512508950cc107f15c4944f45d18424a8e8d61d42829286595725e9a89ea3a4e84d4ab3150f2664a44991b)
(br 135
(br 98
(k 5 13 0x11e29ca485584bcab304274a708f9568d88511a09ca5e479862cd3513513546cc909ea36908bd)
(k 8 20 0x11b2429a8618fe6588d90a14b4d52515623a10a989321864745992512a48cc1131095495510791825480a3972504cb10ebe8591122a45587550c8d89185c99611a8d92f0851d41865c887146564558b33041b150c711665e83c88d14307146c46d212e25c8891523059d090b725a5614d42cc0ba28c9ab6268c90941059585430c31663c8cb2ea224bca3a0870cb1d4b48ab4d4b291d49411b1563349198209d1c4aa8b31725e82e5596745a48d11b215352ea584485390a3935182b38658b393946d59152272598ac80356d1d14923a1862cc8e88d5c455a4a060a929a961504a71929e89a827e9c89b48ca70408bd304b311d26a26a5c898ab614c276a19351825981d8d627422495057d1d4e49193529ca314316a4d450cb90995cc64844850ca323447541044a3a4d8a70874d4b30b948d2505ea761461465e9930b950c286559829a8c946d1f))
(br 98
(k 1 0 0x0)
(br 141
(k 5 9 0x252147147574c947ca6894a6a0ea1e44a94e28e3049497a0a329c89)
(br 101
(k 2 2 0x948a7)
(br 151
(k 7 24 0x5152124660c51890ade242b29512b651c4ad3d17e4cc0991225e88d0968ee2341dcc92941dc5328c458870349464785e92e0a58a892126aa19465e88f13948ca28930bd1166986da4a4d8a10d32a42f4ab19a13a5f85446496726a2a4969462fd1d16a126284ac92931d1f04d851a5a2fc5489e9a6334638b547ca69292564280ce5288f47cc1)
(k 8 23 0x59c9089ca6e1ac4989f0d326a14a505431722a4558cd16a2fc57426c36d391fc4889093a5ac244a0921262b08a1a6a27c358a72f425a624ae9b624c4496b17e64a3e16648cb393b24258ca8a3a2724755711d126a6809d5044893929422c699513245453547c26d4d02e4529a64d51f2de2753b27a0db26a8fa5225259d570619a6a384d51f4fc5049a92329a9b85ca420c928c3d94726e55c9fa3a92824451936624a393b24649415611a599251922725ea3ea19572da2a4a69320b332423c55a6a4b4a896d252484af8a9286475330a715947c9e85197a6085458919215d5053924624a9095729a2a52b)))))))))))
(br 109
(br 111
(k 7 20 0x9b8a9474b288eab21134bd4111301d52f44c9695527424ca90bb2340968a9592aa5249e92d21492895a426482254328e25c2aea19765cca9a7615e2ec4394610e5388e92f29604da269788e8fa13257d4304da264954111e51c2c635a766495a04e95e2a4c914e4e49690d2929a8ab05789d47418c475134bcbf04d5532829581222d87712646a3a2a6474ac941204b3)
(br 135
(br 146
(k 8 23 0xa2941027a2ab2a2ad4128a5690d038a82152648be8bf4bca50a517e28291853c9589715e91953166649361412bc325650eeb691911f2aa6c428e4685c4ba8850ea5caae25d0d0cb94ade8097aa25049d2eace919294264b930217521a5290a5789cb5a5942ae578a3a3e604b290d5f42340ae10a3594a65c5daae02a5832743f939294af05452315728c5994a4dd1f6342945785c4c908523443446932abada5749e89c92a9a8b68b894a66866811e2cc5493a1826694a1a457aae152574a2a3e46529)
(k 8 25 0x6248f953052aa29184ed89604265611ba2a4a48754d42cd291295fcba8abad6252ac91927a132434a082bc60a1a47caea6a2425189527a9c8a09210c14f426c0e23046195e4853903ba724c847d3921d351635ac1363f9552fc4e4dd2f42f43050d2b423494941146464ab99a4542bc29426a4793b2742753717a8a89f15f22a0fe9a89f09d23c9b05e93a294b2a265143245e97d08f2ceb2826d150c95d47d141514ad13d09b23caa99a0bd58c619ba0264af30c419492c62153501fc549322ce9a9131364e84c9ba8a9450dd4f46097e9789483046e92315aa895925250442a7a09b8bd2943a88511f57d3b2ea868cd2322a51b))
(br 95
(br 94
(k 6 17 0x9d0aa11523629c599324a48991d01dd2f2651f2da1323d8e211c2ce0b922a1dd6712e4ca5e4f49491d046d512654713d4fcb688fa6a3f84595326e4d8d3)
(k 8 22 0x23609da7e15726a2e8ab2d68f982182a6830c8f1564d52f12f32447c30d1b4544093a4e425e0d326a4f49d91e4cc9b9471354bc1d464a5627e8da3a4e8691029288d8f627602aa269782aa362454112a594a69352641321328f88f11332410297a364e90a2ae26a8f8d329a26cac91b044a6a34ca691b4750d13729a08e46c59a5615208508da6ec4921266544a925ea68b2a3226c9a855ca0a36b6a4a25626a9b82a2b0a3697a3a25624a4bc8e89b26a8aa5a11e0c1b0229d3528e4ec94827c4d5412e265c9d1024a58d0aba6a4a4bd87f0f6be8a88da13a57a4a22a8d8949823820ee60a3a4e51f14723a305130928fe4e447c6082e53315e58c60b124e4aca6a44c8da1a5288c8c32a6119132274c328a55c9d88516315e8a95326647d2f02951927620455d415344a9550994549e852a524744a4d346c47c8d8991294642a51d304dd))
(br 143
(br 87
(br 94
(k 8 17 0x2b47722a28d2f07d3043a8126afa5e4ec7f21a3748e83240d226cc92568a84d8711bd2f1234ec48d0d0c915a8e8609baa889794726e1dc26c21c97a464dcc10a8a5e14e2e53928c4744c9669a84b4a31210130824845055d28c9fa6a3744ec48c9aaee8a84d8324a318c5584a4a31fd65096852a829190d2ea374ad087015992454568a712d4a4a31b28e8a592109b4b49a83b8fa136474ad2260ee4c8238d69786e90d25a22a5c4ac92d5dd1b04d4a32d23e9a92b20fa2551d305430648b328cd3)
(k 8 21 0x4b52f2e45992514327621497935055264c91252045051b1251254d50d0a35649d25216109290e4784512514428d2f0871ec5d93a1d486a3a4e46084d4a092325a5442a93a2823889a9292cc2650d09aa1a608a1829651a8659864aa2252978949823651d0c157c44c4784293a5484bcc14640ee608611462148d89911d2cc7d12d03f871324a315219250d250c94748d87d21a4651529423a6488e8990918918a511652c9b8c22fa4e8c62e23a83d9326480a561d23296c1892ae2a0a860c91c55f04954114114a8a9450318f28ea869d8b289d9920e28a9590714752f02599204b474a4921132454751815a45c9520fa22a2644f9723049c86492d1712428aa5e434ac852cc9474539360ea18252896a5e2648d93922a8c95a1321a4528ad92614a1d5390aaa528d849a5e34cdd))
(br 151
(k 7 20 0x488d626c0e2358992d24541c435aae26ca58569230c5ad656c1993557ca5b2612955cbb156338558860ea08d57c1d44991e0b623c992b615a2f8ab19c4da6623655ca306091523a338cd1368982a46e8cd17c5183055119a91a8e26a4546e8cd15a24c22a5c8c90c12b45d8cd5443351911913b1c4669b33265181d48aaa2898ee4f937)
(br 161
(k 7 15 0x478928a50852522645193a254435391ba14a6682546683490a1545c8922349997a0b894a91891a822f414a5585591a2f51d2b4a702ccdd25a28c92a828d83346e89997a19a928ac8cd2b41d42cd250ee11a518468f62f51d29c6490e26e1acc1)
(br 83
(k 6 13 0x2e413228c1549d435351231662aca52523740b323c9d12a2a51d02cd2514aa895f2326680ce9a92d2ec4d4a32f4594ac82e55119a24a4da822a48e9192b411a598b92b22f51b)
(k 8 21 0x21a13a2951d059a3a17c54452d1d13634c7708d25247467129192ae92d052aa25048e88513634d0d0b91564a85285493a8a8cd49424626d251252a48c95a4f8998d30992cc2ec57ca51560ee6e8cd15a2ce4d4aca4613559d3b0a515a264a08919721a659a8e4f86ea520c127c48ca30ab2b45c83b91e2b8bd4e451ca092946c13523a294548a311d335252264f8559660cd166a89192b45e8b0833561234af8992b22945e9291592522523f8528dd4d44da72464c121c282152294c1075252bd82e25c93a23a0d25288d091a1a5c98221423ca91929a8868332a8a1a929320cd304a30990c92a4ad10d1292945c8cd15a9c8304949391329a887296598648288872a2264c126c1b91329aa1a4555f27c374d30d346d5704292618537)))))
(br 87
(k 8 20 0x3a8a50c10ad47414a52ca288527e568c113b4d54d4642652917a14e30c214b30d31dc5049491e8d85ea2a2ce1922f49718626aa380fa2f4235bca38bb1dc2a2958649524d43f89598228c471191574ac4ac8e8ad07746d6714c30c12eb3a56ad84acbd119152568be5540ee4552311265c30e1dc51a2a4741dd190970ee18ace1820b97b11d5941d848c7718265c4702f4772b49289194629a862562f54f11523209548c23a214c58952ee4dd155bc474a532e1fd4311546cad8654654a91154d49d171017654ad12a2464749111d11d32429515115265614ac15c358930c14743f9153748f0a588ea6e9188e88e93719362d57286958dd14324665cad92525c9b02185295a6092913215a214c904c95a4e8528378a892a4b4528e215ab283190a06b50cbc9362de2ed5f12d28e3f97a0fe0ee2e49910a5c4238bc936192264a923210a0c421496a461641a43fac2224b484750d1544d2f)
(k 7 16 0x4646092b10a052427d3b334a55341364992b474a19412b411a568498a5474a08ab94913a9a9332cc2b4bd03a8a93042ccbd27225c539194a44bc6193217a8a82824c9772860d21fc8511a294b309d966478a19560ab91e59ace17a61823c9753c2f44ba560b315aa48bd29d1b))))))
(br 100
(br 135
(br 142
(br 113
(k 1 0 0x0)
(br 93
(k 7 14 0xa18ee2ccb5098a5e09b12e3b96a2340625a96747ca315e26e47c979432762bc9d11f11e1564bcbf22a1f49d93214624a9fa7213103891aab95327c4d42728f83ba263c84313a5182595e5e81dc3193a0954945191327c18c4f8fa22648cb50551bc0e226cba9352765ac9f25e50c3f84b859c951543f889a7e989372f4cb)
(br 78
(k 8 13 0x49430cad9962625f85785fa861862ce319968a855cc399626a32cbf22e9d85f857d432bc4949193628e286af89a9862829282ba5e4a4cb1354ed3d0bf04f8bf0d44d9965e861850d4713b32c5f8a39292de234c32b615e8ba6210e9ea6e132236043a868a95a4942ac9b2bc27ccb0991365e82bd534a446a2615b26a2545e99607b09527ccb1872645ea462969d859d2301fccb15a5788d27c48c8f28c37859c532264385194327644cbf0928a197e518ad0aa2a44d9132ad1f)
(k 7 22 0x2bc0a197e528b315e49c4b89b0da59d1f0ab0aea3e5796a16a9888d252518479294bc47c1ec5aa2a6585aa3609b2fe5685284dca528c468950ab2b429650c8711a584479660a32cc9f47c4ec8fa7a1469485984f95a30ccb0a8a2a15ea184f92a30c46a5e46c7f11314a11a3b85282a8518fe558650ad27c2ad2312a23459c4796a0fe27c6b47c65a4a24a0e25a8918ad05596a14a5789b0b5234276578ab24a3f9461124eccb47c16aa892945461))))
(br 138
(br 161
(k 6 21 0x899250b395d55c44d4917a5592b1c630c2f41ed8332c0afa8e5689909d60c5da2615ab695d0a3226658b297a26c524a0a3e24a9e8b3a5657a462569d97d0af0af274b19751329a8bf)
(k 8 20 0x5f89b11e1560fe5986190a8b8ababa13644c42a461a418662895a2e4c423ca92fa34aa38bab5a0a92b4628b3151174ceb1218ac689485fa6e52ca2ada2d25449596d042a82524a393a26d230a38a312e5b425cc54a4c4967574af02b4c531aa08bb47c1222a2a2ae210abd96d4f4146578ab85f89190a9282fc9b0ee21c9389f0fe5193a136282898e318656857b0215e9e889894a6e2fc44d2b12b54c9e8a0a4638cbd13715713548caf27a38c8f1792522fc9b93159413a23d2b12b11e948bf27a9da5e0578bf25e4944b9271312a4c309d2543785d0318bd2ba989790974ac4bd1327c598b54a43693d15a17a0af2b49e8bd1c49285d8af07b15c1ec4f91e23e4b9360632741545693e23c8f84e8c495a3a95216f59d2748ccb))
(br 146
(br 139
(k 6 12 0x30c0ab1dcad25e5cc618693142944bc624871232a6294294a3504618a889b10a28256c4891e4dca393a0a326e31a526295e04790a59cb32a21d44e91a18a234bb)
(k 8 19 0x9909a8a3294478b915a0c69e8550a326caf14913127a11415cad2822751f22609ea26b8847b0608e15a5949e88f1ac8712f1dc544545834ac2cac195626c28c55851aba30656819844d4127a2b90e12e2282e8d28f95e62823459c46a3e479471322144a8b512e18a9e8628ab10a4e9120988c60ad18c2448f4f49d32c0af12a4ea3e2349f0438578d66298611e27e27e62855174b689711f23428c7905d2bc09c10e479831dca38ab12e2bc9d09732c4c9760a88af224b68a925e5284781ac898c625c978891565283197e11e618a392f4c49d0a52340ba3b9762921769a87453547c5156d4f428aab8619225ccb283b92318614721c1acc325e578ab2745f4a393d47c21c1dcab2e60d6a387316627a91818caf54c274c357421c978c3234c50a58af25e3d86f32d29))
(k 8 24 0x15e22697851a8691921276090a7247d2308527215a4bcbf9752c250cc52ae46c9da629e81462b45791b0c52748f8e31969189f4c4b508d17649c28a51a5e12f2625e86b1664ec3b91f2921b45f88f0b9895a5e256ab9950ee25ca32362563e851a3e23610a51a629e85152b5b42629791f5942365188da3e4c55d31446cba875131274cb11323e52813928c2ad1b3153d2d44ca52056a5e958e345c46c2ac9d17613e0a31fd1f32c11f2753125621c9e93948c2ed2f28604bcbb48c8d86b112b08918920bb5d447d394a4b505fa3652853c28c8b94b27a95a5216550ca791f48c48d2f3143149e92328632c52a4238d35))))
(br 137
(br 148
(k 4 10 0x25e5193722e4ac22e1469798a1ec9718e46c6589f)
(br 111
(br 139
(k 8 17 0x1672725249282a89d4b4ad85712609354411c24c894b44b4970a34e44b424aa8aa61674949bb2a0de1ac41b06578a592d27e908524bb272125544af242b798a176c58968c52b62743a885272bc83598e1455c448d2527e5644e431459d25524d095926e97855c5ea8a24a5d8c52d6564be9496241254bcbb18e2a4578d22a24dc1469c9374b49faee24a908979250bb08d5f545022a8aac89d4751f14512610e62a6613a5e413652d671322044e8ad0fa0fa274b55444289988524c9f)
(k 8 17 0x11f07d22a13e4542586359ca585152f4acbb96b12d22aaf89327e47d5113f0bb57c5f92b4cc0f64284ea4a5140cabc89d0fa286274b5544494a28ea04393a9e84f49d50d6513d0bb4ac8913d0d610a3e96524c65cab92712710e4dc53c9717c2bc470af20c15c594ab92e3589b8872ec2a2968bd2ae9584f4854fcc50ab84389d4fc21c931892ca3195e13a458658c525c4e4a318f2ec28c28c428ee4fd7713d4dc224c747c16561cc50a690816425d5304e8d6b8af212613a5d98a0ae24cb783ba5e2be43824d7914f4bd570c54dcaf18e051a8a97a3e282a186294d4842e22c8b528a2149f45523))
(k 7 29 0x5a84382152f4548e93f2b49684e425e25e2acad3025249685b31430a8a1d4a68891262ec4e92116a4b88f8a349449463a3a8b82ac43897a2e4f4c52bc2b4628f632c8d8698a891f26652c9f8cb2368e846a7a4b48a84548da3e5b4ba8a510a534a29251a623e448e2043996718932364d8a898e2bc5492727c4c8bf)))
(br 138
(br 95
(k 2 2 0x51d2b)
(br 152
(k 4 7 0x4282e828c970a327cbd0932ea54456a368b8c7)
(br 148
(k 3 6 0x12b2bd2f17a25446d17)
(br 113
(k 7 24 0x15a518a893b0a30a305c95a1564a89d16a2965da3ea885d91e14b21ccb10a4d44d4550cb26d2f0ad534928d327c9b828d2549ca184d84b896a7a1814bc5c92547c18c2da9623e0864089a0aa4295a097a3e524ab8214714b44b88b12f5d4ad12f59c4bc8f2941172e52f29a4946b31c27c1a647c47c928fe4f94326e49c3d94630d1b)
(br 146
(k 7 24 0xdf48ca48515170f646c9693327a0914f4ab95b2924b49996b28e8f97512ab88b4afa594618a1a8212145d3714131c5c437c4dd172aa18e37d5d47c515571964f4968b8aca5f4909414bc1d463a9a11712f1dc4384991e256b38ab0b8a2e554b294947c658489452829e9be2829089198e9d86f89795a2d4598a527c4ad27)
(k 8 27 0x29260ca39be32cb38b38b3a9248459cbd2aa574968d25943d94113e4745548e84185e8d626c8f860d174745d4691174d426c1469aaa254cb886959c3d9be31c2f5210b891726e518c72ce91a560a347c9511f52c5c49591d28249d3d17909f47c31e15a9da8a12e0b1a8a4b9468f8c8a9e10647d3726a4b4a6a2e0970bd20d510ab0ad8b95546b0ee2b64995304face2a2aa90616314528d2b5e43025aca99672761dca34dc28c95893153126579368b88f883242a194f37c1375148e95724260cb88d32d64d4a789528252c37d3311e8b88b93e5fc6594361424d3d08e85ea6a2acdf2e24b4a096727a08313e51c9b91f15721cdf13615e478cb4ac6248e82d5514d44f9672825c4bf8cb12ac2a4649c12a6151f10653447d9127a4b434c10e568a54ac488a913248c5d88916a4851d24e0d34ad1731d2f))))))
(br 152
(k 6 18 0x1c62bc5d8952524f49a847d4526a564908428ad4bca688f14549448c4a52f11b25a8b8479522fa5695e27a3d98a23e10a2551726a4f892a3a12f5442a86328a314b512549c38c5a88524a638bf)
(br 113
(k 6 14 0x12b09f47425cb528c6284e4a309f4742d54d18a5694506291f13e274a34941512aa51a3a504a494d28a4952f09784d47ca697524a474c745c9a93d)
(br 141
(k 4 7 0x32223e9e91d1be48c5f925)
(br 144
(k 6 20 0x2da3062725dc9d9350851a4a32e614646a3e24a5da2e0acae611a358c545c5f95325ea396512d4cca79272864f495923)
(br 147
(k 5 15 0x1671fc998c89562b249a3e57ca989f12523e11f585472824e91725e48c9e8c5)
(br 95
(k 4 6 0xfe1a4a291f0bd24a978ab)
(br 111
(br 158
(k 1 0 0x0)
(br 139
(k 8 18 0x1fc5544b53712d0a593e2a42d8a31ac1f49b04392559c6911e17aa48b3a762bc2923065eaa255c2995327697a565d893151163054583504488968d2518a98a34bca5a564cc65c2969282fa5e5646f26624c4953756cc504bc4e92d28a23ca591d2ac35a661262bd9303592604d31c9b60c2d22ac469362ec3b8570de0de35824a5fcab29215c9311a4396758c60c21c5582ec9152d630bb4cc630c512e15e14b25e38aa226eac8a2a728e88502a21fac28e92f12e928474890ba4e52d0971365cc9c96b06f4ec4ec3289130647aee1252ec5683498a2bc6d44b97a0f24289293ac484ac61c58d3715625d2f2e6565513064b4235394d4a308d24a07e25a494a591a5dca30aca6a4945748d1f)
(k 7 16 0xcb1430472ce0b6a8e4955116733a61d610af514871254bc15d5708331d2b2ec4985da6e5642f4449393025e464545047aa25a851d8758415e22ca3296c18a89554fc2d4aaab225e16a1564eab225ea8a6a24651c9a93b052caa94332d4726ab0a5626651c2244789d0be558a384d94715623c8703fa9625ccb0ee4dca359d1f)))
(k 7 25 0x9688f97f3225d4b69552a662a72049a8a8f88326e05158558cc514a5cc3587f2765549594726a5453911f474a329a1173149689795a28a25a919172aa4f48e83d94a12d48c8e95a12931495a868f95e252438cb12f0a54749a895a5247817f4e45289511e32d1d0b30952b44a48e9965ea3e4f81370f68ea5e8f98e28e23a2ba6285ed2f13b4745595a2ba94a3e2529581ac9331d25)))))))))))
(br 97
(br 139
(br 113
(k 5 12 0x4f88f13a2b227ca88bd13a15a2f4c121c5551b23245462925)
(br 149
(k 8 22 0xa94d45ea1e4b4a68ad0a499a0cd0b1afea4a4a2bc5e84d48713511a284628bd33452d3955c14e60ab287818a4ba6a24d1b00a719ccd55c2954943c494c10c52f48d82f4609250fa12e668468d687a6a474a694614928a5295917a24ca691d4bd290a2a52bc84749a91b24a55c9694e314438a351c24ebf91b56c2645646698218a8d88f10e9984e54504a46e94e23cc118a4bd3506e9574a4ad94726a9294d23a4b4bb04e82da9293a5243ea520fe5ea1e474a68ad2368a8544a3151176a59270a325a2764b4bb2d29285482f4af24a23cad3142f5331350bd5144b45daea2949282f4a71674cc870ba608438c508714614627c5646293129cbd0a31372e64789f24c5fd335453901a4a38974b42458129c4fa3617a3149989a98256c25a62a3609aa363052d18a1fcb993b51ccd17517a2b4a685cd8f17a4d54b4550d)
(br 155
(k 8 18 0x9c89895a4d4629151391662b4cd24221c5190f06c8cd4e48e935464334518bb2a251c8a8b289494e2528e89a89a8a994b2eab9a52454851150c52858111d63c2ec8a8314a32d2538b31290a5595532bc594a09b287a4a24a8d823cc52524546395b08e91e92a5e09a9253145e897a3a8782b50f45421e8e8bd1324547920c2bc1ecbb11e1471fc1f90f07f1dc2f84691e5cca30a324a2091b05e8ad29c8dab63762cebf80a85791e2364b8b289c97a53846a4a5198a2a24d44e4c50a746c2649d096a4a5d99a0b9a726694d4cc4d4a58a50a5494a0a2a0c523ca38bb11511e11e9290e31c23ccd1750d)
(br 89
(k 7 17 0xcd4cc46cc5434434870f24848a9672ae5244c50f1ba21e8c856ca88c5334a394b10e0cd13919a468991ba294852a20cd29cd9027e5298a2349aaca5448f09d13528e26aa78b985290ab188caa6668b98e246c4c862afe94a1e2ca5689489396d2525454f2fe56c43a2a0850a72646711e18a66a1a92894894866a4a5448ca1e4cc2e90d1331e4c1)
(br 83
(k 8 19 0x18214a19a27e4d4a509d0c526a9086cada1b26688d50410a469460a39352aeb1850b4a6688c8c528c29655c852924e8af0cd6452943d2525a5344a4a59ba09a8bd2ec31452a725648daa25342ca3341ad2d58ca992314d56441a8e11b28d154342668684c8a7b262aa2ec8f1930fc3ca4a3041b224ea38c5252235253345348cab255c28e3152d17a4c4418af2ae5248aa36147494608bd23a4d4ab825d4746c949490a918a5cc534ad2ae46d3114b4548c9464855b0a523a334aa8bd13953c49549125464568c126a2724d4a396108d0988a511a8e95729223a56aa22a2474d91233342fa408a5314292a38c51492ca42a6a92a1e28e8d8a39ba14625a9289aa72564564cd10e21e2be5b49a8ce25a15a15e9c8d625a3884695256ca31395641fc594a3106438968a33354713546c17aa6828257a962f53930217a8d8a6aca62841833a7246d3343567)
(k 6 16 0x12726a9292f2b246414a4d44c95711a3750f17618a8c92f594a695b1650c509d294a32b21322bcbb1393350d08794a3346e9b200d65788d52c294a143c335914949894d2424bd29))))))
(br 142
(br 135
(br 113
(k 1 0 0x0)
(br 108
(k 5 10 0x12519a65825ccb14a598988a5a4a54c5e927276374bf0a524a9c852c9397e3752f)
(br 138
(k 6 12 0xdd2fe05d0909524c9292746e92732c1965183f8a95746e84eaf22babd828c99484a9a8600d55d26a3f8ad4c49397a2629e8a5)
(br 93
(k 6 14 0x4b91e0872b49b8948ad23c6e95e08d264408750f2274264af1463046e821c751325686089195a2d89a8a30dd286568989824f4ab9292f4a7)
(br 148
(k 6 13 0xbf95f23651c9b94e6593b24e11932c2fc7118217f4bc65aaa46c4dc6502858b20416d4fccb51c2057f0cb2329b8a38a91bd2527417e2cc4b85f8af29d252765284697a1194fcdd)
(k 8 21 0xcb1854e4751325b4518a92aa13428c6501ac1fcbf19a4e8b328649c991273042fca901529fb324c989272c194549427e928bd2b40b3aca1ec658fe9285197a07f275371252864dcad2bc28c9294215e4e4a50a314212e2a4508cc89a2ad252f246c2bd590a54e415a2c8c293f4e4b591b2f40964e4cd2b24845492711a0fe5e81fc9a89649cbf13524a2a4a332d0d07914252c669ba0ac93a464a1075025d3524a4bc9d13f14ec1892ae28c88ca1a4e4cb0fa15f29c9d8ac91e584ad04896726a284cb3744e414451c6332c2445489d0f2304568ea12e9d91a0350591d48d8792c22364bc658ba1535c455a4a4e82e84ea36304a92721f46e95e0548d090292832d194d49d27615e234a989f08c90251c379350c15649d1d47f1391ba5e4658a313a5149b81c49c9752f2538c1434bd4f415e549550a318208719a49c991422ad250ea4f42645088d434a712529432cdd0554ec89))))))
(br 99
(k 6 12 0x1323c9ba2b46694e2245d88f1c624e19a4c8494a12b49c8718a730426e9d8c14ac48caf4344f49092b25e37515)
(br 95
(k 7 23 0x464cb266294478991461fc9f813e46454a4e1529293532c9f82742562a2bfa4ea399631e2a4a3092a569f94e06a139152658991462bca746c11e2f51b03a9526588927213a66a7a8692f0a74a429c9785fcb2a4a5ccaa9592324acad8a749c049d671744b94b14e4cc1bd5717f4bd6b2fa0de40a4a5549d04e8b5a4e928acaaa514cb065892a4e4bca11523a82a4751f44acbd2722326e9b215326a6e84ca6229515)
(br 87
(k 6 17 0x22a12f4a42725388f1e4278d90cb4f425e9b92b29a26ea19672ae2949c9251822e9ba11514e6ea3614345426e979a65448c8a92b44e90d)
(k 8 23 0x29409aa7a9f9452a22649499611e26424451c7f2a211a8c8234448ea9e99613459c8c8b62323b8a526a6689729cab8790792f42b44d49292b26e998aba520449960f2928c1234cd08f25246c7f1a6092a7a3044b94e4ac52a3226e9792612e15a978d345432cd90d913e09e99a4a46c88712e2f4cb0f22a45284cd2b2526089d06599a4f4548c12964cca3a4a28c12225c508a9132658a313a8c81accb2b47184687524a11a4c8b0ab20aa196464ac93d2746c8711524386ca7207f10e244cb11e5684c85495a278568970cb275210810cb274c106712526a4e89e8a22b44c9460b22be518ad1822be1d5392f4304a50bc8c12646c81d4990ce1c43687709923c498c109d2449f865142658a309305b1fcad189272365253350d0ac93d32c9687946ca70dd45527)))))
(br 134
(k 8 25 0x38d231230bb234a3a9a5689094a01969e91529e4f94324218a5185298253846ca720d230c14ac16529a2f4a71969193f09914a28c638bd5fc9595a55454d390e30cd1231461ad4f07752c9f92129c31c870fea38a18a6a469d833851d2346c659212564949d93910e1fc4f92e938a18918cd49460939504294af0a18a393d152428a1a8a4542f4658e322a568a50a930451c1965397a23c608a51c69387180cb4f4a894e294bd1c6a196b0e3304710518a529ca88e346c46c538bd31428e578a5053a824c8b299a92a464e50f0165196b488dab25853d24a25610a9298a45471a1e0879969e9331762c26092b29a4947193e918236538871514950f2aa4e53f26e125334c728e9a8bf)
(br 145
(k 8 23 0x1272ce24c46c9281e49aa7a8c84f08ca4e53c6b24228ca71190c123628c9294e9b89e9252ae17ca78a32864dc770539274648d93e51c97829a8c89c9194a46c9ba2b49794717a6588712e04ea7a6e8a528e4b45e92918a53caf09ea4e0bb4652f24a21c519214541254bcaf11e4849e89f22a4a4418a71294652b05ea6a51413e6582f4cb11b08550c9c94e9e829ccb116a291a08e568a78539410a34d5432526289a9521292829e814662a7aae84693d17a31535043a6a8a8468c51354545046b0ce4852f4ac5240af20451a822c614e2154123c9598a28e4c84185694e54827a31485132b291a15e0754f48513211e52a6a19a6583584ac9714b55c8f28e08f31426429e4291a2566299a18a4389594653826a13a4fc9a94e4699a544cb4a52505e86693d234a724e36449d150e26ea1e1264a45d895a2a638e3)
(br 144
(k 1 0 0x0)
(br 148
(k 8 21 0x32ca188788793a50c8c84c48c93724a4e9961324d4a19490c222440a2a2f45397e065a324544b87b14a5f88208127450a7a304296ab94714b29c52c9792b43c24a8c81492543c5e93925e9e851d2527a4488c92b24c22c4652f24a8a8d629e23229c8a8890e234cbf09d4f51b3746289f820c8f17e8d88c93232c60865857d2b29246d1908d24c5096517e314a715549c9c85fa6e13a46c509552ca9784d44d43989d29ccb14a28a42895abe24a508e312518c98846c525252a6539772ea25caba324bc6292743c494c7334438a3)
(k 8 25 0x14e9e9431634948d2565c44c9ba31c518bf15a4bc968c5464ac94728214307f14e25c9994732cbd18e2fc928938ad0cb0fe49c991523145ea824aca68a314a8a81e49982353d494dd25e46427aa0a2a3149688c9413349b8a32b28d8564dd09e8a318233531131454a991b0cb4bcbd18a494a0a1e08c8a3a8658443c51c752e217e4f8bd1561325ca5e8a94d2723042c650cb8a2a8d92b03d8cd46d250890911722344091e21e0c68c8af0358cd0f2524ac9220a74649d1263a88932c0d61630d48f2445c881454454bd4f41574f49c92f17a8da666e82fd1b23238c608a325e454a518a9a93b)))))))
(br 94
(br 139
(br 111
(br 143
(k 7 18 0x1264dc2b2b495e0c51261bcb394b2561147928a47452cac88e87124c6b2cc12a5d857926918598e61661ec3a85987b10e1e47f0872544e82c8911454e42cd1d0f2524930a892d4e48e92e1722ca3b95e8988e83c91528a04c1088a8962440f8ac9393149706210c5789d097226b380a976518908bc89d072514564752d224c514bc8568971d44aa721225c8be1a4ab)
(k 8 21 0x544bc818ad295859ab64dc06b2e459d694ac598518872649d14d5243a921020c9d0d61d49c93e564a48ab4cc00b9232ce418b48e24c82f0359321d8470a61465983491d2541a5490b6aa24bd394ac1464bd2b4dcbb0b322a498ac87909c94627257a5621a4e4b32926284dc5187b0d26289f22a2ec2e46b10e59c7714515105504082a932d1aa25249ca8a5d88e8a8a725a859c8eaa21bc5092a1664283c85453912a514a49764856f1490a28aaa885d92a10c4bd7510a1e47f05daa23a8ac9491721662ed65274534b281e4254af16c5183f9224ac3aa7225aa28b29395043129caf21390f22b21e4ad142a88694344e44e4794849998a16521a5d89d1651592562ed0d3143152156d13))
(br 96
(k 8 18 0x4f89d96648d3127202499b29d352b647426a9593e948ada8e87857a6e10e1562ccad94f4a459c4aa6224e3c9ba1262745da660fe1ba6993547c1592b498a3e968c88b3079132ad85f1060f208752c3c96659c204bb1360f20ab2a6b3b1a23a295510bb28d39054d671465d95f24e4c89c8850d209a4c83089d5a4cd29c0e228ca713224c24c4384c853a725185da9a46c7f13657a1a0a714a16a264af10a2750d029d7911d47d0d0eaa28cd07f1365d85150d4b494a261370b3a6e5e52d57c2b2438a3136255512920de93850a2624e1ec438898f216a194a3434e3)
(br 141
(k 7 20 0x13529a1669584b428c57a5653c9087f12a59cc094e5249b8dd51c024ca987b1e428c692bd59434a49293149984ac4d931292ba85c94959c9b8c50992cc97a2a12b15928e9b94d2664a4454b325c51c5248ea2a4a45354f16657820d2b1661064993e6982aa868a32b44347b1ba5584344aca48fe234a311d2544d8284950c09491294b46f14951c4991528ca712b4bce3)
(br 86
(br 156
(k 8 22 0x12f3125e4a980c2a6e4acc8ab2a298a5e4972a25345dc1ec5448d09334c9707f5045641fcab28e10e0be14d131468f851c3f14554c44c592ee1411651f1060b351d912bcc54344348994527cb28434af43c0d344c12b3144a97934c59941262a296d29a594aa92e9980a647c4d95e09b2bc6742bd1f5449388544c315334344a81e440a1a254a32425380aa628acaa212d25647c56589266628fe8683f88714e3a826653a1a558baa9a21e44d3125e254b2815e8689897529cc52bea29212ec47cdd1372a22a22fe869452ca14653a3e23e988544bb43c1d45da268e88996529a53c9b93118a6c81652d07127c5450d136314e3)
(k 7 16 0x47c4752b26e52443899ab223a4f869a26504b28bb2aa22a8784ed1d38c2c25e4d32aa2eca48e34b4028c7f51ca716603c95e2c228a328751fd512ed0d2424b4594aa87538c6c88692b14b0a321a3faa213e938538af25a53c4f94926c9092f45415e29c4884b8a70b312b5dc28aa3951624795650d145504a492f2424549698a34d4d))
(br 81
(k 8 18 0x8e931544698bb4ac1c64b44b93e13e8e95526a8f87707112e26caa90e1c625d1309f2ac26d0f12b04d81752b1fd1543c2b68798a1ac4991323e364af012c8d31418a86846a3e53820c314a2a6e8694912a2de28a258968791fc668629365395f25e5d8544a725221a6281fca2a1a26c5a8952ec97a260bb1fc9f07f24e4dc28457c9f23e4bd2d28a0fe29d0d136314e311d25628e0de4b8a88a898a5d89f43429c6725238d0f062a1a38c1dc4fa2655815612e3fa5a8f8a2a1a4d41640b257d1f5649590d1060954b49789324423e2589312251d8926a6281fc9721cd300be499a621a4d895a6a1594345a92d262a883915144c4dc8698a8f854429c30a6a31262a1aa38598a298a4d565093137314cda5218a51c9896523a878d92bd39)
(k 6 15 0x15e53813547caf10a166c694e8681fc29d5124244caf1362549389724c4353305b44d17f0ac94e469372a6a8a1a2624a8baa5244cb297614e718599b216938c5788d19a4b44992726a25d2f))))))
(br 142
(br 111
(br 143
(k 8 15 0x3c97f14e071b064a9354e4348a59270995dc4b93709baea9889bac2132c184cace2969ca761962965e49503792621c9b94b28c32d831312f29c82654b1c6b38bc8a72aa50cab0872fd470e316158cb397326e0752b4598a317e2ce5d49a859c7968c951350ea3885dda31a429d472ac24d455645ec2ca59ca34dc4b8499652bc28cbf1562f22264dc4bab21ec5588e1592bc454a31435c455823831255910770b21a4b505ec935e4c8a729781265784a94e25e5a8ab12f156254bb4e45e450c57a263c869057a262ec2bd913064c8a293526e51c10ca888b0d2ae84ba565184e8ab272514518a752c14e3a9452a22ba165791356940aa4c8592b44e85e5450691c612638c61079274956142f23a8a328a27e56aca33a694b556523)
(k 7 18 0x95844c296a393529d89544b28a992f1514aca19554542752711348c03c9611551654729c10cbb0a3976379334acb589312b4dc48c998af837ad629a2643a8bb48c544599770920f23584c8b249a2a89af20a39354c5152ca34825e898bf16650ca39532aa4dd330126d1a8a2d4baa26a89275644cc989474e42ac989672aa14b1462c2a28a592a4ec2547b25ea384aa4649d2b14b4dc50c358b32ce554979315644c56b06b24ce3))
(br 135
(br 101
(k 8 22 0xa891f1a48d9892ea2b41bc1c84b4e44e4348a351c2b94e38c8a89d048d4729c2b8e323e4dc939324a49d92f12f07b44c544a3a462744c51518f0f61fc4ea3e14744d2925c1fc5397e0fe3183f89e8a2a3e14e3289126a9c828d39069544aa89ca624344bd3d2ec2a289828c7f47c1429194e4d44d50d12416644c4e4a32364bc7f16429c9d05714e246151515131465d93226a4bc1469a89b4c493a2a1551515751f316644c29731475b4bd95b2424bc9e8dd1574c49fa5238c9f)
(br 96
(k 7 18 0xaf12355ca193b026a9ca4650c564b329c4e4af2ac15e4383f8b586256b1fc9b9411669c851a6a1664c92729d4715913128e2865fc918aba3e46c9cab25392f4f447c9f850aa69482ae21cab286ac92f3121669493a28a10221c3188d13627aa2a722bec4820c899374e4751375543485389b26416747d3927a4dd3504fa269789185385393d21c9da72a18598a289544caa843a864dc6e8b592347c47ca18b3a6254c8993d26a9cab25d8e3)
(br 141
(k 5 11 0x7109e8f6069564518e2538490a71e45689b9292649c8e3)
(k 8 19 0xaf2860b2a2627c418fe989230971065d8dd1b209895ea389f1662264a429c4d8a1166b2897a6e514868a3a6a5d81ed130e648c0f6919432ec1dd3b1668f8b29b29c83d856c8992a4d49b9450831132464da5e50cbb1662fc6c89d55c7183c8545470b32ed1f24626a11327c9d9662ac5289503126a15f0dacc93504b95b47c5151326eba8f226cbb17e9c84c8bb4542461ec7103ba464c84c90e4e857d1f4a45bc4e87903790d23e38840a725789c95d1022f20ca0f2a28af4e450c9951c872525383c8ac8e209f1364dd1517e4c8afa721132fd294bc7194610e0a1916438830f610e9194e14727648c9727e1dc28e2344d9434e428a4389548ca712308f8f225c4ca8657c18c9b2bcbb0791768a89f11f2761152763f89950cab86107127cb30ad97615e8989f4bc0bb21d4725e2943d9233642468f8ac9470a388652c26c22d1312539123164a722a14e6c88f93e22a9795638cad))))
(br 95
(k 6 19 0x5551d330f28688689519644c1964c90e04382587f26433873102658baa6e1e50d27438a3e12f28d2904fa1a8d84e8ea0e64cc4f84daa61323d9130fe0cb05327247c8743489a8e2ac388a329c1542aca336428d15)
(br 143
(br 87
(k 8 26 0x1e453827aa28fe25c9b8a514e868954e55f09b1374552f2ae0dd28a194b58a32643b83b8a344cb086e8a34546543b88a9460fe538672c21585187f0e44544701aa5e2a86e8978e228c6312e26c0fe9c98255c3d8b09394344542ea9ca1a56aa228a36414eaf93729618c388bb4e4978772761bc5587b146304146c897f26e29c9d8aca468685689ca8e304b592f44c2be869364554304ec5646115b276a88754e50d22a18297a6a05f26e9c8bc93d05f4bc51c77166454ad12b50cd3)
(br 81
(k 6 17 0x89851c9f2ce21caf93709525d392ae3044d92726a50c087264498a085da8a4d49f1274ec2649732c608538af8a3a7a4d5454e41764f8ab12e2049189c99650c4396a27252a1a19644c3ba5e25e44c4395728625d15)
(k 8 24 0x10d16b12607115f2962453914b10e334752468689d2524f91532c1fce309c86b57c7191526c4552f087226434ab021c9a99655c3ba1a4547b15f15f4e43c91322a4344d951115226272454870ee2cc97916364ad08990d26a57c8a93e4dc3b8ad2ec12a3046592f27c1e55726e6986587f12626c7189784d50d21c435132ec9b86589349c27c7726412b1fccb166a181ac499234e45651312a2749491506589ca264f915176364ad09f06132d2f04687f27c978544cb13a19c2f8632ec529152642cd4325c2cc304ab0de1962d6438609563f89c93e24c9185691a1829a89b0f61c42549907955c51d132c213515aa389a84981fd39163124870b227266a8e073147274871264c9960794e45d8d92ac5e426c5684c8338d2388a1ac2ac8ab0f2365230ab0a18b31264ca8e1025a8a524660a1a454a7)))
(k 8 19 0x11510615f4e4624949354ac8d84d47f15a9b89b09b9364bc59453a6234c9a8792a24989f94750c2cd33137166137264cb4540f2578b30b525234c48996454979354f421cd937409945427a3890e1dcaa95b2365dd510994dca393138c8684e41fc2649f32ca725e50cac84349c84995916d4e4919965cc4354329c2b4ab51c9b816432d0d065a1a348568f253a7a0869564aca7364948146afa1a48c9f91b12a718718cb1468aa4e0c38fe584ab8972b64f41c43b9232ae25d9d5444d9312f650d13)))))
(br 135
(k 6 19 0x4a412a949963649a9572366e8ab2764bc668c50b309f14e292a39272d62fc9d89728265897a521964c871a462ac3d8a34549090d)
(br 145
(k 8 23 0x28aa3a1a4b49c89538c37ca38a319a4853129e26cb394927a22a959130434c12bc454df1468f88f92b28614519ce3065a2a3b83048744c6f854459d3d28a5249c9c650c6592b226bb889a8e9788a855c5c87724d1f25625e1dce3071a3e4386593927e514aba2646ca388aa1a1961969896d0e253c5c92b12a28a979be4f849809b5449e9472ca5149095a9793929a50caf23634c868a317637d37065a3e4549a89ea361c48689694537c668a32423148994e11529c8d8df22612621c5591b122868a313e93897)
(br 148
(k 7 23 0x1fc598d33749a8cd25a4f43d94305989f2ea296a28cd25a3f93532d1f09f08b32d150c12960ac8fe4d51f32cba93d19a5389717e16d23e2d4dd14a5544b8c526a4b4ba95919a2565f9150f62ac4fa36137454a324214713e9e9152ee4dc53a2615629c4f51b25e28c32d1524244d27)
(br 154
(k 5 12 0x27d151569784bc59a2a26c608b52566584ad3146c13e6594d29c99939)
(br 144
(k 1 0 0x0)
(br 151
(k 8 25 0x9c93728e9e8dd055d13136554af8c52865793128e1a665818a49a6e2ac9e8cb28e4c51b45434c15122a22a5689944caa862a62718d32865790e13646c9711b4b41266982627188aabe3f8d32bc66869a8a22a9694315f26c44c7708d8870ab59caf8a8aae51c13b38d510fe59ca3913625152f634c9f02f9152f64c4ad25c15a8a98a8f85c9be14503d14a314a78378c528c5f55f09f2651528e374af11a50c4d8d319606f5f4df282043aa28a8a588a90e4f4a189b2bcae9471be564a494528234d1f1134c413e4dd510ea27437d1f18a4f51b06325d2b11b49c454bf)
(k 8 25 0x15a2653924c34c659931fca19ba272b592d28244c18aa3a1a13e434b081565947f2ee2bcdd18a3349694109f1362ad0d062a1a51a7215ea184a8b515e262a295527a4b48694122627cc157c2b29892e2be1964694e8f815aa3953282a191325653515155011ca316d151514870871ec5aa8e959151262ac9b9be0c547c4e54730e27abb93726623e989570df0bb9c643450d3d26e4396729651ca69572664c51512e4b53b0cb2fc454454a6a6227a4c51f14627cac8cd22650427d3b25a09f51c8987f2768688fa7e37c1c4bf0f62ac9ba3616529a98851ca190e54d0d0ab0de2948da26056aa665a2a1569694113d2364b48a92621a28e5692b23e4e4df08aa622b29c93e12e27d3b1152fd27)))))))))
(br 85
(br 135
(k 1 0 0x0)
(br 139
(k 7 23 0xb38c521a09f38c38cb30971ba8f925125254ad11f52c31c99053a4a08c93558c4d8c527e54496a728f93121a668568c50bb4947904b825d0d0fe21cb291d4e44f95a18aa6a2613547c0b32e66e96b2a28f93359c2728fa9644c968c514524a86824a46838d391fc4d95118a8f92d053aae4e492a324c48990d3346384795e1e4c105298a2444f89c9252ec494b9182518df0cd46c9085088e9152d52f)
(br 111
(k 7 27 0x11f15908718e9d9332724f4af95328e4c4952ca534a088fa6a4b4254a0a4a10e4bd1d16622a3c85c4aaa2a23e4bc8ca3a21c63a4e1662245d09728c90847c7943408c9c6ab90d23a5dcb988e94e51cbb0719592542e8871464f4b518e918bf)
(br 81
(k 6 20 0x11918a13527c15e3152f19c3147747c378898fe0c52bc8715756c47d4b09f10eaf848aa623a27d3b0b518a4b486b0e0b527ca994b08d44d770ab94b2768f98729a5dc4391e25ca1927)
(br 134
(k 4 6 0x21c568b30790a53043048715a50d1f)
(br 96
(k 7 20 0xbf2ce8ea4a19a5380fe2a4d19263b9331a650c2f84957308152c5985cd6708b24cba8731664a51d07312629c3fab2296475431431269790e14949c13a3985ca869a8991522ccbf1450994d41024f894a3a18456a4a0fe4cc7509909f4a4aa93a0994d49492666a3e38c27426a3aa3e24c55c9a93f4744e4ad1c60b3a3a8f8e313e2fcaa88315a978bb18a4cc8da321e49e8b392511f4744689d15a49d13)
(br 137
(k 2 3 0x24a568af)
(br 86
(k 7 18 0x2620cd47440a7a4949984753d25e50d5b07f53c4f4b313a132475151c622a29c9691b18e4f8b28a728a4849e8494dd2764bc9f9232a21e490a822728c8c525a14e31c5d86e99a56c2cc49c8f0fe31cad8a70b51c64a86e92e9c96108712a928b88c74bc3ca3a25e8d86391d45413a938e314e23a8c91b27d1f)
(br 156
(k 7 18 0x7f232498891dc5c8979190a64744f99a2fc9947c5984a48e87b07f4949e8b310e2fd1f2925381323f89aa5e1844753d0ea21c57a3e11f2e4a71122545f91e12a6c9ba04a52f47c6c8e311f4648d88f94e478c72d41f4c5)
(br 161
(k 7 17 0x2641ba4c89e89aa322351b18eb19a90dd5fc93898b1a097a326e8c524e4b441ae25542643745f8c724249c8a91955446c9ea8e2452912f48c5d823e4484c9b21fcdd05a9ba3d88313d46c598bb14e31d1d0a70b5aaa58c2bc8317e4782fc8f4eca9845a8e12214e3a87929620c908952641fc4e8e31060dd2655528e97841841a3631c9f91f09951c48a521195c5230284dd0f2478c70892fc4a8cd2363644ea3a2ed25)
(br 166
(k 6 18 0xb312915e25c468cd14a9789f23c4c8a724e31429cbf02d53d0a13349d91e51c4c94b2422bc38d2f17e9288c98e23691915)
(k 8 21 0x19c2d51d075334ac94b12321c4a84493e2fc2b8970cd1761265a89f18a1c62fc8706704f8bf19c23a3ebb847c6c8bf4743f8e317227c628bb1dc2b86c92e9786682445099a3142084f0f225490a4a236b094b2be1c4ab94e071a3226c4b95b4bc4386c97e16a06c8932d49491b1744b823ab389729655c698ea46c3489e254364bf37423a8a9768f95e0b3474b88e32c62ec4f84992f0ba23a2cd570f22549094b10e59c29c9f4948f8bf4fc23a5551f25246c224bf18a4849191911b454b8a4e01c446ac648c59a3e4fc25415e8fa4a4a45994f4d447c4544da5e4a446c9499aa0822a9788d55c5392509316694a322aa4d55904f97e12623ea3a5e989ba4b41125f88d04488f88f9261fc418bf31c6c9ba2ed2f066a5e8c89d2368e93217e0992fd2f24a27a18e8f9120a612f2242251d0d346d1f12220c2189723c224610fe3644e88a89d26c10e8f94e38c7b))))))))))))
(br 82
(br 135
(k 5 13 0x14323616625e1124191b2722cc5397e948d91c62b4608a3)
(br 139
(k 7 19 0x8f84945694e6698e59c47815e9ca3e4a49996618e4a91b0ad11312d2b44749522a12a9284da365385396a4bc1468d92512a21c9c8ad27c16c9b91d12644c5a89ba2a15f2b46b11f43449c25c6b2329289789795aab88e84da260fe869274e409f2b52d23a44c8c90d0ad4948709ca264b42b55711e1ac8c8122568854b52f564c70c10f623cac8a32aa494a292b10662846ca3119494b39667182265398228cd3)
(br 142
(k 7 23 0x4c81e98251c999372561528f98e09947c6c89501514acc14645aa5e5849c9c6484af0c716620c7187711e4cc2bc932b48d86083fa3e89847cc726c2b497023e56a5e44cc745438c5784e4e331c6091527c4bcd30b384999a51d2512a484898670a39322549091331c3883351f2965345791524244c498872b48d8939825386386089196d2b663a9646c89a1a04b96a8f9461271328f8af2a646cbf)
(br 81
(k 5 12 0x4198a4d4af80fa5c92e2449782d49f1dca3a3e1062b53713218a27ca189718243927)
(br 145
(k 6 13 0x62a5e44caf25a1422d45ca2a4344b89b13e1c624a868495714542b4c114925e29c8f2566384bd2510d10d31c0de62a4a25ca184da7213e8c9c627253a3e18e47cd3)
(br 148
(k 6 19 0x17e049a329786399a9288914e4e4dd18213911e34c5783d92505788f5452f1a63a8b30a8a4a34c9f2566e8c52323051f06398a8992d2424540c7b3e3389d1271d44ad2f2fc4989f2ea5649092d22a44d1b)
(br 151
(k 7 21 0x31463a2a534a294924a49ca189b0af10e89939011eae95e26ce34644b87193e2fc04389f2b44897d1428a88d16a6388c98a0a094754456a4a6e9592720892fca189f23207b374c72362144ad151829a892a265151f2420ad2aa8a8af10646c60a5a14547cd3)
(k 8 23 0x47c1666e94118a44cad2424b420c11321d1f2764ac25a43a4e5688f93e868638dd25a2b46093245421a20c47c939221c624d391824ac08d31ce31a656a762823348c92722a59c869135c423e5fb062e221d7705fa7629c9f8f611f1c6b292b13b5049090d2264549f0a09671663347189b0f68f91921a454a589524244c49ad604c8730f62cc5397e2862643f92721d1f1c6314a58952425ac86a6a15a2645f93514917e504b8967132166335350a71ec6089529624e2643d89f44d1f24224e10e27d133061ec5392b4348aa8e22616544c6295b2a24549b93326a59c4a8cd2424acc717ea9a4a53414109b29cbf26617e3d8950cd24d2515317e8c95925a4348a91313e4851b))))))))
(br 148
(br 98
(k 1 0 0x0)
(br 102
(k 7 31 0xb2a6a276276659550fa2451927254caf9472cc5089911f4ac5d8b5092a322d44793931c464bf0e34bc4d93311f49c32c958b518e47c5f9272be26d1d06593931ca389b29a284938b51829192108f1272147192f16a2ec4ca2e0332ae49c4d8672cc2ccbf2725d42fd6b13d4ecaf9532461c68e92f23e2848b8b5176878a32364f913)
(k 8 26 0x32c09d1365f8d311a2a409d20d192564745451f115106928d315718e9189e9266584484e84284ea3e4556313649c3397e284119544832bcc98549a609531c930bf4cd2f06b09798e4983a97ea68284af089265390264bf4944e8919965389787f1a604d89e2852f0ba2bc2bc9524c4e85ac43996494a711d1a65f98227a32c5f9666e913049857a5e29c9c9ba08d4bc438a917e92846a26276232929461174951b1254f413a5f8a32369a8374a6a5e275152d424a4bc15e9782bccb55c9287f20c508733740d65f9630ba224a914e2ec59844a7223423cb50431126089c9252ae9186585fa4a8e860a2e28c8da1e4f92d)))
(br 79
(br 135
(k 5 17 0x1151574645492332c0fe659322249c8c108947432c32d1d29c27a4d4a725eac8e317645c8f941)
(br 139
(k 7 17 0x12b1391392cc4e4d324a8f84d51f24a66824660a624644651f1474945691529c25e494ab88528c3892d0931fc8685191f1512d45095a16a4d8534979252762d51d1654b457d1521a6384752546469828c9d16a1265685aa722329296671838d25146454bd89b2da292a8939226434548df1824d4bb)
(br 142
(k 8 23 0x1610af102978b092f2ec4b92a57ca6a2a2cc5394727e31c4682354716b57c5453f22a534958898c74bc5395a24a8c84984ac9331c5f82a49310e48c4f49517e6581e4b31a6ab8af18d2ea27a15748d671322ce3f8b3912c18a29570934bc29c8f15a16648cb59852f665b2a16659da70c19269583043f8ee14e1fc998b315a2582b5ab2a4bf93d0a7464698978489960ea60926b8a3e27a0d347caa86593d5442a49916a9784f4cb5ac0ba65ac20992a697a628a9ba0659668f92718e2244e42466388fa321fc998b332c6094e28c26a8f97e2ec8999a1352be4948c8b347c9d046a4602a95ab592547c9c94d16a2750d23626227612a28e5693f32c5984a8a32bc91a56256928579234bcdf)
(br 166
(k 7 24 0x235192a24ac40a4a4e4dd16a9e8bb25a45489947016a8a8871764f44b9472bd2b226334468c74bc9090d025e71a3228cbc93d28e19686a56484899be22a44c9d92d2429984e8cb48c0df2ce578ee53caf98728e55c5689716629d1b17e16529d27)
(br 70
(k 7 19 0x12324a5450d32c9598e3049c92f2364d425e2b24c8599966e8a30dd2b426a654569ba9185fd512964cc9ca824b45a85d9254342d4928ad12a2e51b12544d1f09d13d32c9188918e29d2707193d0e35149594148ca98a2a8e2469693909194523228ce32a24f4999532e2928b39594ec38d2f2ca25a9a92724244cdf)
(br 145
(k 7 23 0x978c728e5040712bc8c8851469a81729aa4a1c48c9452ca26c9947c4d47196a4b49084a9352820e32ce57857a9e26aab8a8a3210e5ecb89192be0dd4d4992ca2fea08a91a68f8974bc518b3a4a0a737424a7191912a5698d256639474548d80bb2652f4546589295a51431d3d44c2a265a1a08aaae494a793112f0a8a324a96a15e454cb28e31c15e45442a7a31c4c95913a29c5d8b54342549785d2e4e31154d49091337c32d27)
(br 151
(k 7 24 0x4caa25249894527221c47d192a620c938a896129e4f41328fa8e8a815e1c55708e2362747715737d150df19647c8728e0b94549e98e232929c61c61574d437d2b454455251151330fe154a293909d2a4992be4b44d8b50bf1724cc5aa322d65688a9462328d8d347c32c8124eb88b892527a19618d1f59423e8a89293217f10e15a63a2a32cad883292494e32624ac93921504135464dd1354ac9691b24e485590a8a2a57d13)
(k 8 26 0x13257c9e92d24a2fcb592124e131374a293d16a12d1754e4a89572b45aa1a494a3a3e25a51d1b2261324949e9132360a3a1a4f4a2ab28f927102b891504f4438fe2548c8b547c2744a8ad46c929471392a2ac8d315215728e959be5f493a761274544ec276938a92b68f8a307f334a596d136928df27e4e49692b13b1be8688aabe1468d92115f44d4109389393323e8a93d27e4e496a824644549921a4848988cabeb286f88a92724a4c92b27a59553032d3f46424e929631714cc1721cc498c7049ac6b38af10e9295924e3a898aea0752fca88cd4e40ea9ca325845196b47c9082329daae4cc9596b4548d95f11b4342ce2ce9d8a329651c92a5649cdf11554d35))))))))
(k 8 19 0x4bc8988f8978b948c29a97a6e1ec5448711d23c4bc2bc872ec59a2a13a4288d24e45c22606332c126a88a890e97a2a5787b11e5348b92524e56856889a3e4b84548c90e48c22c3b88310e1725189b24e978931666f853814d1515124e2343a94d0fe8984554b4ec23c928790899252a2919392625f4a390e5552f11d24a8b8928f65688531c31c6f8658a32464951f0918df2ec2ec9b0a1304598a312624657a9611f28d170a390e0ea2ed170a891a5389195e3044989d44d0d))))))))))))
(br 115
(br 105
(br 143
(br 83
(br 136
(k 8 18 0xa984c48d1824553d11511a6745d30a0ba9082153d5745744294a0853045c8558964a46b99a15643cce93d13d2ba32487b060b91d4cd25227a6b8da14728ac6ae219246c3251311327c27c64ab65549c9332a60a319a4851b0d62723a91327abb864ac62c62c64f93922655858cab2b68781c4b916a2149b16f35d5f0a997d46c28c9b2961822ee8d854c8d4c454c9b09b484a58afa2a9e8ab08d8c115626ca58a9a2a9e921174c285594b236b888d8608ba54cb192311652c55aba13e484ae90f03c8ea4c44c48d4f45a54b1ae66b4a11a262c69332721b41e490a1e35c52cae9921464543254b23622646cc12ee2ee90a7a15d1d4878adace52c908d7335b3)
(br 100
(k 7 17 0x2a4236548f2174458811422441c4950d605f22a8d88b05f52cb504591b12f4ecb52940b34ed3d13b4bcb91d313968c9492f04354c4998b07625e359861666d84682a8b525a9c89da36057266599234bc11a2a4b31942e84989b4540b184b534408493521c44f4bc6d0970278da0ec459334bc9528c4f48a85195204591e1c41fc491b4408a6a462460ee9d96511623640a2a4a82547f10d2445486b1d4244b30358458e2174598da15298939234b7)
(k 8 21 0x3051b15623627a46cb908d30c24406b06d5bd892e42251b1392ac8691a11aaf8368890a2454b18fe5b8a9982a682e48d08d0ea36cb71c446c6b90d28c2e4618c113129a58ca9836a764549196e086a9a5baca11248c4a9150ea304710d728c5d06db3e27c4ec8daa24cc9184faa657c8691e04883c8cd1d46ba9a1462dcaca4a4685b86d16a434ae8cd2b28d8c11a42340fea58459222ac6d90d5342344e46d8ea35cc29532e29285349107523c2455b27297815c8d1ae5184997d1222ac1a4b513e28c11a9885bcaa89f1471b567534b71ae8da520bea5e4342452d4a4ac8988c316e8d89e982408af90f0b793e9d89ea724bc4bc4dc5305a9220ea6089f23c4cc2e4c124a27c3051321408951c9c8b559c4fa36037174a593d0fe27c4a84a8da2a6af86b2dd4d14b13d2663a84884793e4cc5ca4a28e4cd7510d27a48c99ac224a8789ea722722452f594a5)))
(br 68
(br 109
(k 4 9 0x2dcbd2ba1f4999390b7234408a3)
(br 43
(k 7 16 0xb3851d592f425aada524444455d09694644d710a988f1368d96316613624646d2914757c51d715ec51c26d532265c59b1130bd0a24d8b356c671290445472346714a4eca6aaa15d2f25c4b4a2211a5c54d0468a531d391115545549e96548416e508ab152948a699a19a1e4909331825e8ea2521ac0f41f5212f425a528a197a8982aca528c3c92213b5a4a388d17a2e45a52526217a14688ab60ea4ecc1246878468c317a2dc559910a31c4d7)
(br 54
(k 8 16 0x88a1e21e35cb717124c3343a98629a4682b69da1e35cbd17109535c8892121ae283a83895d29a6b9116a4246878d72b23348692d0d753494b361ae21e56d111754ec9486b8755342349e93b29a92b1a21e1825e8b71714ec43d2305d1ae88afe2864bc9193b252156a687506f2444288899126e478558559ae48ca990f0914ec8883b2dd6309ba2269cce9932ea5fc4449493750c4a45c96e0ea2346ba9a13d444a68712464ecc15541d44989110f14307553496959126928c107511b234bf85915288827a6e478878e235c08d18e9293726c548c112646c388ce186428469371162ce1ac6b83b25e22cb893b4a4638458b354c12e535293164dc2f50f0fe5583b83b0ce12e1d46b21e35d1b2dd47)
(br 175
(k 8 16 0x12f2364ec408a591b14750ca984884896e1d42dd0f1251ed3b1474e45646ba5e13751d4d2f45188505e88d2aa334a992146c1131244fa8622658d4d14749452d392dc2448d8b4b22494296a6a724784894d4bc11a25ca6a7226c2585d0d2244a30b735d2908f0e20535251aca109a5b95b0d715343cb50ba2b643ca69728885e8d2a4a4e435d2f29a24c1d46840ea5587a5d53d29a2d51130416428c4793b43ca687511b27a1229789508f28cc708521e5c8594a69722222364798e28c670a327c2364795329617c9d84fa265b84ecb70928d6479392a653454d2f2f4a5)
(k 7 15 0x29a46c2e25b97a11a27d111111c418e4f9462fa444b28a50bd17d2dc88a8e2ca564a319a878234b719a31c598bd4a40771662a5292dc5195d12d2943e9652442449d9822a64a4d713911b4ec4e52f0ab2728888da9a222908d74cc24499888856d114ccab2e2266ac81444449f05b93e46aeaa68751020d29822e25b9331335357511e48cbd0cd0b7245290a9a1e46d8b15b35da1)))))
(br 63
(br 136
(k 8 18 0x510752625dd3d057c7544c52cc953416a508b918c534a599a2b22b29e94b4cc2944dc9295b0e627c6ba9a06b1cc3cb1a156534a598227a16a3c8a30d61469285a8fa56d1512913e24a878d733429414a64a9a5caa629a1ae534334a154c52b0a0be16a3d83d97216ac297b15616a8aafa14a14a3e91313727228689a9a4bd710a50a55dc4f4c14841d41563a89713643c6d09a28c6185d08f14230ccd0a312e204b90509823e85c99207d30443c6d1860a25c8c92955d)
(br 148
(k 7 17 0xea16a6494704e55b1ac36c8d94d1714949b14b23c6b846d4b1cc7b0a98b796e11a9ca9a288272ad8f6bb8aa8a688f24a3d84a8558f65b8be028a9a4b451a96272898afa766845945eae22ce2ea9caee0ee26c3a88dae227c50ab60da56cab08d0a34bc5a4b743412a5b8649462146392d09530c55b0a2262e43888f16e4bd2125c2d42dc26c8554c25563064a5e9d95b14613b4957109116f5349e95546d31)
(br 151
(k 7 14 0x28e5f48682f85085aa8e5285085091a4882848d1365f4488eaa68359471a4434489022b62724f54d1026155915f0b712e4888a95b262a383a83aabe3d84898228c57c44cafa722c826d4719c565331531651d44b9451b4bd09d96357c54c54d5f2760a357c7b2f42e46d08f31c26c28c8d89d91647831d5f2e4c3063a7615f2a62e89514622c9b2d42765188212e24c4582f94228c23c532dc07eaf8c317a0a2368d622a54c5c86b4ccc9)
(br 157
(k 8 17 0x17cb70f61b64784e54b46c1f4aca1a28c594ae97b2e25544890f27227c0b727c5321e29a2fa260b51828989b11e29a56c3d564a508f0145250b247959286a3845a1e1162988d93e2a243c528ac93e518db11509f12292afa09511522c7705723c43c6d0be36cb710f13e1449c943056d5933650c3c9420bc238b944c2be4f93628c7b2f429417a2e8490e221457d3d28612ea692a4e40630ed5f30a534989150861eca311b2729982546185c9468d8a105f2dc458771b40f6518970b526c4f8f236cc9)
(k 8 18 0x98846c9f4941dc4f875054ca526c8503aa9a2f426c4f99207b3245e89f0ec1922865e9362e83a8ab16713e2ac2797a238770359392f4a69828d86091b35c0c65e93711627c6384f857c9f294619822e210a4f921116304b514c26c6485c90a30427cbd19c324a182d54d17230c4086d27a3251b07d2ac711590398ea30c5a8675342e429aa59154946084b92a5e826d4b286648db0989362ca61aa612ab191ea3829a2ca9292d26e4c54b14b2ac33539045a962ac3ba261824e50f51c4957b07b1aea182542f63389630c89889a723463b8a69ae48468d3751c98a3636cb708112546ca3)))))
(br 73
(br 136
(k 7 14 0x234272484b897216e31c7109b2e213690a6e17c670ab0358bba42a395b14633aaa17218e528604a6a6e6084ccb956c17ca91372dc25c908c8982668ea27a48422c54d5b334304c70e24f857426d2f0c129a4bca1a7a16a3c92713e16a6692151d250528b72b63593715227a26c3c92f12e5c85088205f1869784ccb91423589e14a23447946648d7)
(k 8 18 0xda0ee2d47b12e948630c34bc30c8d156156528d705f43496a1d42e43d91a28c4b81ac3a9925645194a928c31ae2a485056c638c35f45586d12a2e4c68cd4a426c2e4294b551c5583b98628e27c7114604fa8e28c56d39186b3a52a682f8428d628431c4f8a11463d82549b2a42ce9489b2a64349785f2e4c946c5c4a597b2a614a8a830cc9054d5f3246397b26c55a5e4cc25eaf8db26650d3914613d324434168b919f28e0b4672aa14a4fa9a18c534ab061a8e2e4752628d8810b3a3649416a9297118e2a455a625dc53492ad24e436d434a42e461811a92a9664852cc94bc9ca464784946b89f2725eca18468cd46d2922a08f13e4a9532461472552917124e9284b97235d4d09703596a28e8d89e9235ec4592a13e519925b859407d1aca191b1449681f5652ad4717148c2843a9671221671acc711617c4f84faa6a694a121146528d2204c1))
(k 7 19 0x308b7146204214a6a521432725192511e2acbd0b713d057d4b51c3c822cc10f28993d5149c9330da09da9a4e5131474f429aa3933254a509c98e4cd2f097afa4089789b9912fa9e83e83e9662dca11521e42a4cd4451514d08517a9291a0534952dc186458c70e2528408a52cc1865290a0f62dca908516e29511454c90b74a475)))))
(br 135
(k 8 17 0x1350cd25eb883a93660d670c157c4e4ab1614ec4bd730598c14d45288544c19a8888556c56411a8d8cb5bc182a9b02192444a90cb63c5b5850a9a5abd8564c92229c8658a55242269694f24a4e48da6a09f2228d8ab33533056c5493523498a66a890d0b3ab622215625e40982a98558c314a3251b08d8d721aad9121562a610288ab6484b311b4c48996905292f57432d5b182214668a94ec22c2d2898d746c6599d2ae14a225251532cc889314d53d)
(br 137
(br 138
(k 8 15 0x8695294a7204f96e9494951c2948dafa19a2524a92d5c460811218e16eb48ea20c998b52942cd4951c0fa4b42929d98e4a5672f22cc8693e29259cb88a11374b53953405796a94a725c446d7d20446c2ce574c15f41fc5a86d05229a2896e0515470614bd711449197d252c885f413c4f95159d472724a44e50d2845f4790791425184f9232522d44e45932cbd05b85ba1a17a9285092516f1528d85ba1aa68a78bda5e4cccb1d45182057109515225a5b88d84f92a514cb59c5093d0439392d48d8a143453ca529cc9)
(br 100
(k 6 23 0x43416a2793d08d1b44a4a68de57c579464942891b0a32542f859d0d25c28c5d28e12e16a658510be3882a4b31d432d2313d1960d638a220458834a54f1294bc4bd3d13e5b82cccb294a7)
(br 83
(k 8 15 0x3a9471222224f830c48cb71d45186094b1560ea27c4ba368894212d25e9185aa223044b9020ca2ac8d13909093ea384ec1b51b13628446a8e11a4face4b4a502253551c174a526616a9489ca5a3340ea5b8c115622c51846a725086a0c12362dc7531a20c658a31220ea11652846d4d2b2b3891a529c80de2bc750751c46584b5bcc295944451c9793925a24423448a52b88d62520de12e2dd2f13e0fc8d16a1225285b89209291aab92f0af28c8512925a4f4cb0a315e27265a22222609660234a34e425a5b92232d2913513ea8851ac62950d)
(k 8 24 0x9c94d14d17a9182e8bd03f85789f14f58d5b122174a316e11a2d4710a34942d48515f32c2b6468b54442449c89f196445230b50854b42d4bd6144449e9352ee25c48cb710aa3857c8894311a5b8afa3618e4f8cb0cd49457ad244811a11a3f851c8d25a4a8af10a4488d8a196e28cbd4d4c285ba1a0be9222e44f97a234518cb222b3a9a01ed1b085444b913e0f66691231c5e815e1b523097a8ea682bd4d28e2b91209524a4488d21a285692dc57ccb0fe3a82dd2f042a9e9291107e17c4f88895e5bc02aba99659a52011a9c9465bd29224928cb2220cb58d5f1394bc0ab4a45188117a449252364f829a444429574a49791252547182998a5))))
(br 141
(br 138
(br 101
(k 6 13 0xb3854c254a70a35ecc915620c3249f04fade52a7613e2ce6698f4a4554518cd27a1fd1116f0b71564788893e1d41469d94a075325230c911e5ea6e09b0ea1061fd3b1672dc5e9921362ad1124e4a52f)
(k 8 21 0x14d07e2942d42a44a992294948a22ac2948902e986254668ea07e518aa816959d475344f5552946685183595d12a0e69e92f09b29426ca307107516a47824d4d1e45495eb399211e2223aafe19a24a11e9e992b9851897a8e4184a92f167325290608b727a0e688ace4f94e1471fc28d2f2f45bc48c3f8a55c41f4ae81d48f03a91e684bd152136498890b491e1e55d07f1dc0fa5ea9213e538c594920d4d08f3160f4328b519a4bd7151c09f2d54d2622853917d2464bc810a355418e2dc6191e1061fca106198e11e5794a2a44f859d3b28c2cea392f24c30c5b8af24627c5f068d471475ec8f2be0a923d3b0af16a978478e227c27a28c952dca713d25e27c4bcc712a28cb88a726cc90b38da4bc5347d0bda9a60d3d0b51e41f49ea921424e424d6718b1d4cd44537))
(br 83
(k 8 19 0x5345280e5550d22542e88114a14646a6a2762bc9a97d32456d2f1ae0ea4d46089992f44413b13e478ac88331652ca55341346845d11a9a8978c589b33427c8344537060942ad8908908b399a9a95b5540daa68a52aa56c4b9920a4a9a56c8912e304d704d54d0b748d6714d14a0ea369231929b85298235d2551c171334851464bc0ea6689f4d425c4485b892992a683aada16e668554752b64c49c84799204b06d1d54d2fa5b4668d6b7864a5e1520565b93eb38b39310cd554cb15535d2921a10a55c9890d0c311e17b51c88ade0af2945bc9a93b4c4ad8a892e44451992b382d4c92b6658998579929c85795320c4e4534ad93b13932cc913920d2f05295b1963a8ab27256428c32d3b3257f09d92926a2944489d86691e6089da1a26d6710d56c9f0510b52241449a8448c34bcc112e6b8648db8952944193908f224ad83a8c90c6578b4afe0b52949f16f2225fc5fca3a6a608b384da724352f4dd3d)
(k 8 18 0x62c2aa6694d0af0c323cbb983156a3a864bc52c6692f1460fe2d254c8f09e5ec59ca995e2ea114519060fe18649c8f1dc1149f1211234e44889f63c2349098ea1892866a72174aa866a9a4bccb06b09f334978368a58c953453451c3a9715b4929312723248f02d44da4a2465c864a624791a2e22f66695924241a8604fa726696f15f3240dd2725e6592694818e4f8b3885146578b492709aaaab7847b1ea192f0adace9c82e45aaaa65832d3107b56c32c970da64a529e8af9472aa19aa692314748464a6e16d50cd7)))
(br 63
(k 1 0 0x0)
(br 147
(k 8 20 0x5c8ba36ca30a328ea68918db26e9c81d4b912a20c918a3a964ec5bc2e26691e9b8989ae36cb718f0bd4d427c2d4cd2dc9e8aa8ba09f335232426583492f13e36c2dca32144bc2aca195b2344294b33a1464d54d18d2d5114a492912304035a7227c6491e25e19a9a82beaa94a14a9c8a91d423c97a221024f85a99265a6625ea388893729a25e6593d1925c4a992350c4d850d8b25e11e4dc488972ac2865592f12e48c41885272a788b1b61364bc4f87756c23ca30b713909b1d4b90752ac4a8888a68d25a84a847a466484a93e65a5216e6b92606491e4cd2f14f28c53c19a2cd5327652ca6a8e92892ab6142294499820755b4a6a2212f14627c868c756c56d2526c13e668c495d136a688897f2e22d45198229a4489da4a9b89484191e14624c998cd0ea4f8a78a5926648a490d4f421a4a4c908728cbf86b11231d2f32d15)
(br 138
(k 8 15 0x5e99a49464a9e60c6d851ca6a9e9789b01d48f5341661d48f1025e851ab611e5389ca22096a4a4bc9c95514754c8f1392044d99229a1469c851ab62f44a8a393327292a5214f4bd0d59c192948528a48b3a9e4f8a79922e29291e28a9789686492f59c4fa1a12959d3932c2bc24c948670a91d42d4cb3345286684da8e5e84384797a3c85799215e17a66b0611e29c9c8ae91251832c8f024a53a8eb78a694927c2f8af59c9514d10d16f535a117158c534a517a6dc9c8af4bd37)
(br 148
(k 8 16 0x1d4b714608f32cc785f12219a2d49f1430a332c9c8d62bc4dd4709b91e3166584795e4d92613614b23c0baa7996498658be26e32c9f1dc2145e96607514b49426d3913e4cc2f4db23cad8928a69b62548508f16e5982bd3928e27d1113913e1025794612227ccb22413b3356f09288b23c4e43684788b49452d1104b2723789b12d36d6f0db0b34ec4db5eb381046da9a2da326a68cd4954f0a38c94955b15b14f324a313319a2d42b99608549456d112bca7)
(k 7 16 0xa708f4d459c4fa8626a50c40ade0751922f4578a32965248f08d4b44094353c4e411e4dd4d08f12552c6d9924e4ab8a5a5e3161d5110a528a204ab83aa5e4448504594a4bc2954b304a70bd50d4719624a1664f8af25e27627659a9e2766584b96f62c9b8659264442343255925e192b297d28a445830a9a6e25e4d4b784f99aa7a9a1465ea662720b6538538d61dc29c5c95532c2e5430a326c53d3728a18213e8894512650c9ba8e4355b)))))))))
(br 102
(br 101
(br 138
(br 147
(br 136
(k 7 15 0x17314943c8d83e85884794f2ac5b85ba468791b62c62c4cc24c3053362c0da2d58b48c4cd0f525470b1a9e514a692570424a4cd0f12324aa3b3a03483e8f224daf0b12a44c91e95823d231322a49592527c13e43c9581c8fa1ad4906b2d4b0831a9ebc85492b12a1d40ea20d3327e45c45c55a1e31a958f2156266b492b1445bcb1899aa65fc9f9175041b51b12b2d531)
(br 94
(k 7 19 0xb1a760a594118ca68ba5242193b23613121a3194f2a65248dac625c23641896a382ac7d21a8984590f2f24c41dc53c9f2a62ca9590f16b2560fea9916a3a6629628e8988daaa2522d4bca661c82749928c1ac23cb0ad22a64dc52d6152462c524b4aaa90837ab093a106bf94d11213a3a93f4a42c448423d2951c1d93726656c358fa16a534949610f28d85a8b48694850d48c18c9485a89722448c6b06310c4ac558fe1322248310d44cb7)
(br 88
(k 8 20 0x9590f0cc90f26495aaa095b5e47961236a484ec918752825a5490491b11c43084fd1b1d4b29c525e584cc9752d2aa8b1955545711411472c26c5553124eccaa421165c451d2b0a9a96a091b4c455456d232a25a41f8bf88daaaa38591551ace09415341d44783588913345d0f13f11e418bab3628ec6841afe0ea2ad6315116443ca39211f4296a09174c42a6585891525248daaa31222e48d490b25445443a9120d641961262049504515c42ac224a08ea1e4cc85908920cb49612a2a6b1619959458551434136338a30aa91b1744797127c11b1649781a5555845d02e93e1a8499232fe292a3a9a3e82494d2ea2aa0c6109060655349f2a420c4fc4489f1745185526408322627d9551c91858449aaab2815420d0d27ea39231749d05b14b54c18d1b08d96e418c5a260669984789f11b2c25355527e435231d529)
(k 8 20 0xab1520149222a4755841d45f8b70fa2244a8a212215346c0fe5b854a5ec493f11b31c126549232742444993f12a48c5b97e21c7507511424c51c5484a96e22475144115751242964dc919692a431a0ec998572a44789998e21c4d8499563a8236a496e1fc438a322423c0692aa685585b8489561562c8ea0723e8a31122e854cab1064fc878c585faaa0a9b16554ab2442ac8325628e5549d21ea484dcb727e908aa8a0a92484504b721a4f8554525472424acab21e22cc1027eb58bf1754114124ca30ab2365849688f1611fca90750ab13a4ec4189f09f0ae91858c9330422449946a0ae20a328ea58b74c409b93e28e499562e62fc4593f2444cc499063f91b0b61264b835a4614b11616c8daa60b625d2322609a4c49093758c5046e93e5b81dc9328d2926413324493133224b5))))
(br 91
(br 141
(k 8 17 0x2b6aa84f82649b33eaaace2f62aad199551c5c5250a9aaa9893f17b2aa95a522ce4ac1b1555710c3af6b189f256eb848d532ae51c9bb1229a9e858848d296244a57b0b15344cb2aa48051534d9855554bd92d2653904787d2a42a4952f22469483aa721ac4c8478672d498a220ea27ca396104aa5253420c4a4752e227cb0b3252c8f02492a2a51111109925a2d48f4e4292548912722aa1dc88a5212a3588e4356d0be9951c45a92529a1712faca931167554e095325a49529272a889483093d2a6312c697b36261d5509f8ce4acb5139144bd)
(k 8 16 0x52c4a41a424cb112e3e9391320ea0fe4e41d4bf25653d2952c09927c96aae4e46b0891165e823852d2925d6344c27694a7e1621325d51313108f262a0ac614558cbd13116b2625849fa424e492a961632964c8a912a618869451624b52b43c27251ca58d609698eab819d7f52c7d53425687848495a1e2a4979392524dd6311654d110ab9210d5b2e244309534a4a091608f22c5886758c8883392d2564fd0f08b0ce61c22c9916254d89030ca392912e3a92b21a21a338c49111948b25a1629f90f52d23))
(br 84
(br 136
(k 7 16 0x1d428c99a36236cb91709943c31a8b83f88789ba365894f2564e4651325a44ccb523c23c23ca3a5656c1954f67412e27c4cace01cc43194a691e5887f16459c8b9492a613322e3ca362d531043d652fa4f4b117d1d47d04ba961864ad0f14922e4e5332a616a24c3684f8b11944e8a68fa2642880e43cace144750b3a6e4a49c87d16420d8b46d7b)
(br 148
(k 8 17 0x1062463a8a386f14e23c4485f5552c420c9346c2d45592207527424448c7546c46c4bca9ac6a6834aea1a89197514d46c9f11b1621d44f8b191b1446e8422ce0d2108588478b525aa686aa8824d1315548d39028a4658cca92f0970a28d8288ee28c8980aad2374991172562aa59c2c87d0ea8d9570cea362deaa90d2722364ca8e21a89af61065342fa8d8109675344714d5d44ccaaa720de0ea12e3289107214434b124e4590328d2b084b8c727e4e491a1a0d209a4e94d08a254488752656d)
(k 8 21 0x156aa8ea2aa624930a25843f89cad24b416ac4945047a9a1170caa364185523c3a8e262caa90d14d585511892e25d41ad13216ae25d42296123c4ed9504190f266c496162c48c4ec4c93e43d670b2a8ebd8a3923535490992e246d312c42c43a83aaaa08b89f195492a22543693904c92b5244887f21e4e44523c544a687516405254d23c71112264b10b21442c4750b1584bc9395c45450d5b4095b32b8aa22649092329abe83f8c897101e43f8670d54d0e20546ea920e25a8550151245b44513229ab484bd4d584b1055499524752fa48469)))
(br 196
(k 7 17 0x750932c5131472f4524978418bd21a9b939282162908e21228b82c54b2a22222c4a30935ec2451713e1491492f5552f25849882ae2e8a3af60baa8aaa948bd8a20a889319d472d42d5390b5444444445492a23c81757b27224c288290f24ca360910a228d2916a224c70ba96352c9793109eaf69d92343c9b)
(k 8 18 0x2de28245caa90f1795ac43d491741628d926116282878931464c82f51b25225223658d8b26e54cb2a924bc4a52b242504a596951c2d45888da5651c519632a643c30c8ba968881441651112255843cab264264a31120921e4a711b0b6164515112d24843f89187f14946d4b1465883a81fd292650d1472525aada0751fc28eb38910ab8fe8697927289838a561624d858a2e2c20ba27ebe9992c43c8bea9a5e49c86946c2728684892f256be85f44a55551ccc8690f24e51b31e12eb5851a2e5eaa20a59572aa59d290b117a9092d26e4bc958fe28c8b85894d46c18e46d2909d4444a48894e224554969462d455459c554bea365e894a2e5ad511175045b45188b92f17d5bc88a3627c879624d88b92f29a5049c846c58a2211143d4b0994ec15743d2b2a6b5861c5d44c25e58c88a3612ec18c72e654c4f94b51c9b26613651c52d112da54c544c71464cc7f5ed97)))))
(br 148
(br 137
(k 8 18 0x52c968fe4ac8d8969112924e424cb795746c2345b93267c9f05c49595717c910a31262ea4446b13a4fabe2fea783594e09f2349a89aa4e1ac1224e56312f224359261264e51b149044afa2d4a2a36a38448594ac49ca394b236588a75345347b11b2a20fab18af96f29e535772724ad332421120bc86b224929722225581ac93112638558be4f8539270934b4358968fe2244e85d2442a2a38911d455d2b12712112e50c9389f6dc2dc4f89113a24c9912744425c752669c89c8b7a4e4cc3a85c93e4aca3a9a25a52c4cc8902ea66ab8f6b489c92b28e0a79162d5ab09d664224911532c296939040926116a397e9384e96f16d22c2f45888949c50cbf0a791251aae1712de9394b29e0f69083e92a5149cac691831d471674acdd)
(k 8 19 0x11e918b4b3a5e43f9311232624fcb127217304e48d48c9d16a4c46eb5a5349fa8652d111120b70dc5c4a3a8a4ac11220c53aaa14e958b614516d3908d09520c24ca931c19c408b12d44cc5a81ac931712749713f53425c5105891a1449382349f514144b54c445d230afaeaa382d45f1620be188a389213e2d53f1430be5f429d5f1844cc58ca316a91b1a13a266a18a384ba56c889196a29d3914715f4e4539ba8889146c09749ca594714514e8d862d6328627e5bc5fd2726628ab189527c2369e93f51d231234ac6ea222252125a048a9628e9f95748c4b53b091a7e58863a6e1d43f80418aa4f81787728e28c7f11ea192e2222754b2a613f33251cb1ad21063284589d5545a85e8ca8d29086c5614b52302f89093e28c9fa465884c8511472d53149c24e4b87b14320c98a5e054926a19534e416e4ba5629d0d))
(br 88
(br 110
(k 5 9 0x51c4d42daa22d44d50f13d564898a58265431862bea3a1e88941)
(br 145
(k 8 19 0x4cd110b6a225a45a94b24e24e24e8885151146c5aa8e24e444a58755942d488ab64b45b417d274cc8b093a9a24e5e8ce21a1274345e93e29c3393328c6248d927144448312539434f4938218de24e24e445330c60b62f53503c8d660d4327c4cc9394311aad8418b51125b84e93604326a4b57127e2f4c185ea6604326a4cc9f4ec4f55b28c20c5e94919c1524d45ba7a1594f4ad9410a94345b1722e2338a22922f4c48b7152a3a1e05145c91b10c53a7a26654847a4e87850d0f2da3383c92d2824450d2568b851860c5ba8214e9a89ea428789085f29221aa392f49d13)
(k 8 22 0x49c9685585489950c26a3193f52c2a43c92d1cc1fc264a91351e41063ca1a9e88b92715951ca0a6630627cc743c25a4844c5114ac4d49389f95f51c4c4889354ad0f01e5354c4aa92128e5c427ca389fa5656d1109aa6256ca3a1e8d843ca901f52712622c8d81d49f2d221ec49272a443a2211b28a88a2e98843d11494a8887a6a2be969214cc5f14712b28e59cada364f4bfa9a44c29a4ac99ad229a9689d94713117510cbb94b226524ac825a988a1aea24eb192f23ca5977226a3ade26a2e53304920451d3f06b56c4c490899a8228c1069ea76282ba8418b74bcc743c0d69a8a6a5a4bc95aa228256c98843d6944c11e1fd312ee6d4a595b226a392b2a64dd2504d56b296296ad86393150d0f1334ac27c99aa28b82faad93b0a91894d4a495f17a988989355650f131484a695146c89)))
(br 153
(br 136
(k 8 18 0xafa5611a4f89e8752a51b0c124615227251c194a3304ad85f0bf48d270831ec9593f22e26a1829e8a3a7e62c2da46a468d93a06194e07925cb924e11a548938c70c72a49f1028b8b50938a911a4e93116a2055f01cdb12e4548a70ea152609322d229cad84b8c11f42c8608d66149895687820d4926e2d292887a5e1ec56ca704e9329f82745cafa4fc639534ac98855a2614124e4d4c130a4fd2110e5347f09a831c8d26a274608991722a49f84b93e3a830c9720d1b0fe12e1823b827906282a98558b18f2274c714622c22c3f8a31524f84b9430c123d6d49c8b89b831d2726213e25d1b57c49c4fb3e26257d3f4ac93)
(k 8 26 0x40ac6a082141563fa86a08a90a956448d3943c5049292608d92e5589d9390c58bd256174c118b5a421825a40a920f8390a217d0f02e4c143c44c9797aa093a56c25d4d0bd12d17aa492f10a12d17aa48a9304ad9252725347b27e0a0ad2234bd10f28cac8a901ca1e54d392242f22c8a38d65355108f11a12e3a94148d3515909c91b0b4923524ac8a91234e48f13b11c9fa1e54407543d132aa2f46b4d4504a894d4b4a7013a4482544e8b90bd22454927304469770b396b275235250f0a1a1e57d2b29a54449a6a8b82a455ab22f53102445ea824d4c109123521))
(br 158
(br 150
(k 5 10 0x26513654a393aa091b033e4e931234a084e810aee4849f891a72ca9322240a1902558b914ea09315f50f)
(br 73
(k 5 11 0x44c869312725349083747312125c14e1b51b22c45c8da7e2d43f89c94631d11095a6a43527)
(br 63
(k 7 16 0x10c2a9321e50f07a2823a84ad0f4e426223c6e8a918287a2254c8981d93e22c4ad3f11312b5042652127e02f5694849f87551c18b494468755a49f8c11ba9a85ea1a28240a1e2264bd3912f139495590c112556c9093926e4bcbb8dd4449d)
(br 68
(k 6 16 0x24e0fa9093e4ac3aa264c450c48ca197a1232d24ea6a5543e846823626c9d24a5eb421692f4638dd624349654841324d51b4c450c05151c9d246908690ea204ba92f01ac632b6b7a4a4c45b8c75050f)
(k 8 18 0x2ae868c146cbe8512ca48c469252264849c8478c1a7e44c4ad5b0f60a2608a301d56d14750d1b1214fd231ba8881d51321a4454113f2720e244d2124a45cbd1591691d415b50cab0a930c6e8358a2888ac81ac48c3a91e46a2211b2464fcad92b4448995913249c9f2e4272264a4ab65dc8107928630c4c8a1ab648c4fa8218626a609460993045a50d2420869f84e5432925555b11b24a139485431364d5232f50f0a686347514d2624fa225445e895a6a8d83aaae0ea4453f0608b8a8a484af8b527e8890d17a13e89a7228c11a1e5390d21d42f44e92111a5253519f08dab24fc3996e1c4a08368a30e64d84d8ea4c86249a8b511e235312a42d44c4609592b616e91ac625c2ac730d628c0bc23d1b30d1143ca7)))))
(k 7 16 0x44c4d50d2623989f16321a01eb161111fc632e61d4c303aa2226297ac6a595b19546c0d660a2687887a5a48c07507524d0d24644d1b2620734fc928772b64bc2aa9fa36182899110a948d0f10f4b497086a360ea8894117a4b48b))))))
(br 97
(br 135
(br 143
(k 7 15 0x5949d89d8a997727e4cab2272182b488d13b09c9825589c87146cbd037a36bb88d8bd2729f8224a70c12f5af060a769885b89c9822552b4d42b29c8bd48c27e0be98a362ca4c52522a48cb1139055a6a899232764ac24a4489292e17f4acc150c50c26a9c9461d49b091a723043a92526462826495a5a4ec3a8c127e5ba821560b150c4da4a2a45b84c98a05e27ebf8a31561354ad6914349421c5ba463885b92a29d11)
(br 138
(k 6 14 0x95895a4a4bc18ab8a2613b55cb08c124a0990ca2961329289b25a4096e28e1f49790d0a713d5f0992845249798a899335042dc2a64d89e9533145b8b6afa31d2b0478be94f264c529d1115f24a0fe25ebea5653cbd)
(br 98
(k 7 13 0x2249714e08925e5890d095a5e9891e16e5a485046a624f4b49571232864b4aba8225e27e4bd41484004978978968ab50c86962b893215611257cb08692765b9334d448c9f88528e8d85942dd6925c2ca9a92d48c46d3f2629c85c4a489892e05e9193f12326235a862625a49193f4cc50c558a927eb3859d4b15625cbf8c289b46c59d3f2e65385a4bb92e4c4918145312ac29d534ad11)
(br 153
(k 7 18 0x26525083444b394f25e28c49428ea48889255a543246478889ba0991568882651146c12e65d430fe6089c891a22304518d617a5049c850cbd16292825d2b4448f13514324a4d5111462ce91835a5aa793a17a26a9c85e8a1146a08b144c152060a92c59612d23168893f4d45252d272b384d5675cc2e69aa4a4c44c459d3957c1ac4d53927e5044d5112629583053544ca7)
(br 158
(k 8 18 0x60c27e9a85e8cfa6a4452b088a6a26826826a6a9183996e4eca716908348d4304d02367c5583d891a365a419c8f1baa1826a762dd470570bd26a444a713b50d7304d5112bc50cab146234234a716e35850d1111e28ca093511129c1e42c91a14e2f4891020b64c8538ea4d850c4189b0834fcbb8dd2744441564c8a926a2348694e2f42f45391e26a4d8814ac7f04193b15652c9fa8626a29c41a46a785244c88d2749c84849d272524bd1ba8982dc92ad25848d92f22215913292826d412dc9791b22229e4853f11129c97092ad2a48888958ab14346c830d626cb38958b729ca7a622221ac29d2b09b4942048988f2569793b0a71063324da369184bd11374b1)
(k 7 20 0x6b14114918b222118a91ba44c22254a46b38ab29e0ec48c6b1135cc9893b29ca18a18ab0a72269d8485432b24e51b13b14eb9906149276a1825a3620c2f8dd2962f6088b168dace54ca587f2e65391e06748c9884b8c61328987f27e05e92525d671325cc5b94e31c9b))))))
(br 138
(br 149
(k 8 17 0x16924a0b706396ea696208f5351b524978b4a6224655d2108f26e47c5591b2769c848d391ec1fc5b9821215a498afa0ba1fca3847a465e86089927216ea49020670af18a5454d0994e41952f2dc998538628f626c2a42c48912a5b85ed551d41ecbd0a12aa4c85b89b2a211c810a9aaa2845ea728d85091b49413223d1b055892684a890212692a2e0af0ce29aa796e1329f92548d2909b16e11e0fa5b96210623ca70fe13618e2a49994f5ec35a2e47c2f24a429d390988a2549420a72843f8ca694a482c8830ceb48b731511)
(br 156
(k 7 19 0x1d4898f60fa12e26c539125ba521745188f98216e3048faca18a2c8a9a9a2362463a8898971462265793f23e12e9d91b2dc4fc4d90616e3f8a0abe2462c846d5533a47ca914d23629a46c5355344c8f98a1362a49f82a633a2646d790548b72e653c7555450857a1a1362c8a084596e374aa8fe0b26289193f20d2926426c9b9310a1314b9817e629422a45ba4653c8fa220525231322043f8a326ca786331e5ad7b11f57cbd)
(k 8 17 0xaa83042fc5cd1f1fd554cc4d8ea28c5b92522219c4dc5b8a70a756c5f825c4184795e5b85b8834bd5511112c2a4888b210617e5b8ce27e2b64b93628d2316129a092545291821624782a4991022749888f2c24dca897e11e5e89184fc14eaa96ead88f24a94854d292a2a68548994dc5e8525374448323e8d91309b8638f65485793f2dca988d91e27eb985797e1fc46c458bf1321fc9b1374ec18a9ba6615ea782a4c70b721a8d93317a2364cc990bd1ed13047cb10fe4d82acc124646c991290a6aaa47d1b162548979230d64c49d8bf0c74dca782924a47d55c1f51b44c504a6a3e5b8ea09946c5c4a4897a461ac98ab60b74a455d2f0b712946caf24216263a260a144d2508da6e888a092330418e8d91e226a783a84c8a492913a2483a8da2f51b04ca962751315e1fcbf19d47)))
(br 141
(br 136
(k 8 17 0x9909b96223c94848c57a8e4dd4309d25e1626ea2614514655d3d1354fcbf19c48d3314b47c6449b856c4dc468b23d8a5a7e2262849713f13f1646513727ec89314e42fc51c9f8ce29a8f80b25fa723b96311ec385fa465f4c514e18a5342bc978a758c58c5353727ead97f2e209d0ab315371622fc4e54322602f2344dd632aebf84e5530ee4fca74f4126a19232265f52915313a56c4f49990d2fc11ea18dd2c456ca705ed234f4998b14dc14d48d432b626c5385254d4dcc50c712e26a6ea26a390625e2bc4a44cc9d0549269f84e95e26a4bd3720c2a45309d26c2748f0af27e26c4bd3529c2729a94347c51c998a48971244cc510a91b4565810ab2669c8ab91f52c1ec20d5b4dc4f4b6949484c506724256c0be56c4d9335ed3f0c74c46e9372c52b)
(k 8 18 0xa8ab24c48313b1454bcbe9230a74849908913250c20cb123e5ea1a13f56498a561315c47511a05392b43551131147624a4a7a4e41d44352b2622f451a3e0a1514c515f4cd351890a7524235395340f646899093106106538772dc59c8f08f94e1564e97e07a2fc558b150d291330c72922cea2aa206229a448238891ba9a8a69771bab39534a4346949532ba5146e8c14f431c5d15118f57d2521a0af10a57d351322f4978449451ba0dd2241884bab62b6978be26a1265b84498a578be8dd05157c471355dd290af4b486a56129544bc85d07d52561057c8faee4b88330a0a94d4c148447c47cb88a391f4d55b25e132274b885d1291d4dd1350a747cc125a28e4b49a8c5534535374e51305e93554517))
(k 8 24 0x14725209928618a16229c27e4198a4c93309588314321c2fca94f5a706b11629c22c4ad3f20c26e459630974ad7b0a752c51c9588b26d294444bcbd48c50c9eaaa4ed2124a1290fe9086b2ca544ad8a792d31c538222a5a425fcaf857c90a963f92f4ac19c4192f2beb88a792d28c16e458c7286a3825c6e895a46305212fe50c2421d495a522f53914e534b88a68b131caf09d112374608a704ca5296894aa2242628a596526a3a833a8eb78594a38a3a2258888a7253448c25a4acb729a50c979251466a4892b6272a3828a919472a29c8751114ac9d4a42bc3a94e29a2225784ad1129a50c53c9694515e9c95f25e4b98a6344a45f47f5fc4a44a4830833157155c5044a451c9493718e2ac8307f12c282608ea09d304948afaee958dd4844a4a325e99a2614313918344cb18dd1649893f12f0b28689d9430c1286898ea25e3041d5435552147c4ad17))))
(br 137
(br 85
(br 110
(k 5 12 0x4c859d2b1111329c93d22a5b8c124c46c8893a2523f88a9620c14d49c89f0a14ad33)
(br 96
(br 136
(k 7 13 0x52c514b698a13a4e49296d1394d44d4c525647d3303aa965384cc3194731a2dc931431474d48f93a2662849a85149086d1944ca72524d297d3151b13329a1693144cca11792d2a38790b92f2a0a6a24227ca38a39392744d4c52a62725349aac68f88f957256a5a4e23e322a695b0990d2508538f25053d)
(k 8 18 0x22a2842c222a9295d5249c88aa3e272998b90228498ea23e2e85388f93d5e4b7484b082449395f58c4f8a5a8e12771d0f17731443d1f07708328d39454995042725b969266584a189593923e27227423ec59322e847c990994556128a1614e45cb8a2ee3168fb2a10613e2bc6b0e22e453879067256498650d20c62e85a0721f54d5052d09784f46284896ed382753328d2d28e1d452d215044b5515f45444f90f2723162822724892b24d331270c6a664992551c13e2e2348792040f23a916079204a092e628a109318a29221ea09022853d04f57d28e47ca8902504288591425a42d2289524e84891b06b274a74d40998fe9ca6a0fe4e45ba2a0794554909a9425384e935484bd))
(br 138
(k 8 22 0x12f1392d2a3824539127092a8e4e44b50f2bc43c999273145849391f2e207f0ea47c4887712e315392e2a582453958c1fc8303fa5a2a64bc7d12e1dd0f2dc9909c96e16e2d4508bf1063f95128c13255cb892f29a1d4265632dca88d2a08a3a36048a4e2bc5492b0a94e44e4c52641326284cb2a1dc938499468d831c2fc7543426c8688324c4a84a83a9222d42885d0d215e19c9902fa962d4488bf1fc7d0831321063f84c8ea3588d94e08b264c52dd2914103a9412dd390d20692dd290f25e83624ca526643c8a92d22d29095104d8d6a48519710ea4ac3895146cb1)
(br 75
(k 8 21 0x4ac2bc2c52b0fe8884ca2e2524889a8991292452d08fa224f84e4994cc15e5242bd3928a2d44cc9f444969252a20aa2dc88895ae69485ba6a2f51b0af13e0774449d0fe29c7b01dc811524f8b193947c47c9128c4e4162408c528e2dd4143c12712b19c7111f4e41fc9f4442dc1365b93516a8da5216e2824ca4a1a724a5ba5a11b3144c9111ec27c4a49128d4d2420aa29c2522752521a4e4a38751293148129a2721225192612121ea38f612c2f458862a365349ca6a12747c0c64c98a18e4ac5313622cb75dc28619c93047c7531c8b8b5857b4e0992c231d6b26aa38c1b369083e8c527c4341c4264c54852b444445251220ce968358a5a3e13222c3a88d25a6296e0a7444579250152747b14743c1544d4b116e1221f49328d69)
(k 8 20 0x2645185a84698a1292bc3b8a70bf5344f4750a388d53451d353147b02552947c978af24c0f6264c561458a3609794d08d3147b46c1eca34cc29c4d49998a1b41ecb75dc27427429a3d899a6a6285396e24a264931628d8be1474a49593923e9385e89914e8792106513363465c55d5b1354cc5a820446a72c698a0a222ca714631a18a2d44a4234c549c314998be126a789c92747d4d14d29c6d2428880992725447106728d4d23e29c6d25a16525293848a3e4b45396e43d69)))))
(br 81
(br 135
(k 7 14 0xb108d1352c497abe292594bd08a97a9c85a5652764c8588a722ab8834856d5322425c2dcb48c64ecb10b12740c69694e24a0b12dc2047f24e8a88a93a27a5385796913aa19320992bd330c1089264588449364ec53a3e29250c56c9d30a5e84082b631962b893331d41)
(br 156
(k 8 19 0x49849835859224c9857a2a23e9189193e2464196e16e488a10af0f64ea5208a96e4d4894ec29e1fcb391f14e5b89d26618c204b50a713a5f91a03392617e3da5230453a2213e23e1675cc8fa3629c4d53323496915534112a092311a2fc0fe2821fd4b2c646cb71525b450a2a4444e84194e09f4453301bcb70b28a95e09d4442ca7a2da50c9384553b08d90618c5c44711a448a711f48c46c932dc154a905911227c8a8b72bc0b2579152852926448c1aca704f96e8a8b514247c2bc59123244bd)
(br 79
(k 7 15 0x14d2fe30446c2c42a48931c152234c720c3fab615e2fe3048322c2353b1291ec1623f91f08907f20c8b1291ec4991b2dc2364987f1dc35854549049551224b728a16e8d9230b71430ab96e4b9614b425c63cc70ee8d893a469484491b1ec6082641f4b1236069584928994a4b71413048683997a8a89d0358f616e264891821324a48da2a0f6454608fe1024544c8bd23648c888ad9154a460a4e57ae224e132608408f6454bf)
(k 8 15 0x16e49a8231c2a446cb70da25d290d622416e2fd1529c1c4bd03d92312e07d0ee9496e49817e409268a847cb712e2e46094e0b713c891152f42fc8a8af16e0bf434284bd11a5383f83f912091a524095e18e3789792e58906b185b88a85352949c8d88aa4207b4a5512fc4485346087b22ab18b191216e3f90608b1125ba3ebf80b79069489922420d150832742b85b8feb1822c7724c358224b722a3045fa3e338448bf0d64842742245eac60865886b1291fc8307f44459))))
(br 73
(br 91
(br 141
(k 8 19 0x5101cd7d29c6e93911a069234c54d424a1696224a24224535272318a290214d3145884e46d47c2a49c982375111451224c84bc579452c4b08992721828886d122b882d5490a94bc3a9394545348f8bf0da06395e358338be06b31c2225a8da47cb3a9a14d655a117e29a45bb608b4ac59d393743749707713ebb82791f25e53876cca8b106c6283b8a717e45a2a23e29c5794312e31c5cc8b494484b3827c5792f5348aa5635656c96ae207d4bc5d4c691557c4545aace47c5f456d4b51d7912d12b59ca194b24e51c8fb2a0d650c8fa4a18e1128faee13e47c1ac5f25c4ac419ba1b854cb08af97e8a85f12f25c358b39ba2bebb94361d29)
(br 75
(k 7 20 0x8b12b1166385f00d65797f6ad2b12212c1d9a32d627ce18a787509629e4f83149f5fc978af22c4acb192920c1a4430be9381ac4598e0d60be2568698a0d68a92911647d275ec3147b0578ea49c2591f0314631d424294a562f83292224257c6392d09149c2443d8431162bd6714d4b)
(k 8 20 0x28261c3a8086a889c916bd89595e51d290810812e244858aba9688aa423741ec574b9a42136a384a49b1024ad1511609b2524449594d5a4a286d08b56cc758c5842bc91892845a9a8aa8e182b884a4af09925290a5608fa9a8a8dd31c2bd2d09194518e53cbb8bf0fe9488d08b2646e83a8288bf265150af4b53952c2bc6389489c84493e299470571dc8b04591211631cc508b2728fac625225a05e3389495e4d8775ec2e46392306c15813c8908927c3b0be1360fa48ca698b4a486858d4d47c6d02b8ce2521d48b12c26a629114ac22cc112f29a0a451cc521a8a84a85a8a6a2a3041793e17c5ed1f2be0c54ac4c9510830ce94915060af64f9472bc2042bc4f0454512bc750ee20caf91f0ac6b08922a11f5348aa8e3049189589121a2f8bf52d27)))
(br 99
(k 6 17 0x9792e0974b42d44a49583289498aa69622043a85111a4e51b242112b485889f16a8884a48da9a3690a1112bc5a8a11526e915)
(br 95
(k 7 13 0x8313518a50c1ea72578a188324a4bd330af4b408b1d52322a3052709611626491060a4e26ca193e0f62c6a68a6ae21712b694a8e0b69a8dd01cd353144089d172284c10dd106305110c5136234408628754444552927d1b)
(k 8 23 0x1330ac23e3983a8991064ac9722a0a9444388631326086087327d1b05489f304a78608e24581524f8730ee22d1b11a12911b4449f0dcc38830de25c7b0434830c14e413c4ba5611a5a8608992451b4bc4a411c9589691b434990a93143143146b20421a4c8c145410a8d91725e24229a8da2250cb10c108118c5454d12f0ba9482893306312b57d1b1455c4a393905124690849c8d8a2374588814a51120c4841692649995118aa090d30a56c6e9354e4a6890849d290a1a4e9993d1ba9c860ae224e1ed4717f062afe58c99b1a9589093d28e22c6f4445ed2f1110970c51ec15f4cc44a6a2a4a18c52726086d1e44444453318a288bea1a2724c85497d132948a68ca30a9083897b2721b4dd46c5a4948a8a828a8ea286144a092125a45446c3c92144421a5487f1110ea628f605f1363d92719c3143a8811824289a9112363140f64851b4a45d115252928224c50fe48cb127caf))))
(br 91
(br 83
(k 5 7 0x890ae1692249183a8b110f26446d294541064c8914b473)
(br 98
(k 8 15 0x1cc9091b1212364584890f14d31c25aa6a3610f25a4ad4123686829a424489a84c9355244909a890962448b2132485110451532829a82a64c9375045d11b234234638b50da514a084b48d1142e9155340b243c249214d49b91b132534751215942646391b10288a7228e56c5e49098e0af4b54b0991628a8454af25a12d56d2f0de2828f92e1692b62448918325c265150af13e918a3a969388a94d1322441125896a2b64ac4f91a1d95cc8a9874e44f52d197057086ad9a31bf60c2fd872ee47d6346d29)
(k 8 17 0x3d0390470ce58c879322965f84c8fa25431c495041f4bd04925228825c4bc8b03b0fa1445a95e5e822c4342895ea09320968ce12e37a5e12e4587329607e50c8698e25a2f8a19412d22d2bc92112716a48539121434485230814b425a4c83e8ea8a95e9481451b25a4844e52713e13e2987305c8ea638ada1e07549c8d8c71022828785a97a4aa3e4484bc4b94b0e647cb4855c6749c4fa524844ac8f87331c8791a444276a08670af2648894915725a9491f08b14143c61d2109913d43c90890a4a5791221e8d81069690d2bca2857a4247c8d8be04908b55c890e65154d08b03e9322ae484892bc2ae86a1e21e46d1f09f52515096a5608912d4a4595e42e495a1a28ea189586343c51d1f25cb1)))
(k 8 21 0x4ac90a8e5793910227c1292bc1125a8a12f48889d0733147b07b2344acb115319d1b13912521a22aa685154110d48ca49620b6a2a9ca6e28240858a2257888a4e15e45458a36096840a724487b24224e2c6909452569189c921454538938ea25a49c8aad2444af0af2f52910f47c25a9489cad24442254d10d1b421eaf94e25229d2323e5c88d98a4c83d897046c90a8e0b219d234a48784e5292363a89d26a20449d112bc0b65c91a14e5a90a11148c53527057a5e0812bd3913e8a87b08694e06d5342651526a6289d46cbf08890a224c7)))))
(br 141
(br 85
(br 138
(br 136
(k 8 15 0x4f85a8a39312a6644b995f19116aa492f56c9b11e0adabe59d3925e4a4938ada8e2725f5312fc0e62ce998499369c823c9351c51824d7120c93826c6b4c5524315a316b4c45084face0a95ad330c545d634dc4e4b98a324e58c1d45916327d1f07105a962304524791b92645097d63416a15e4c8a130e314beb1abc82844ea721085f58d4a40a1704212a42fa9e8a5a72524550ab8e220c989812da10626c4798a14e56c49862a6629a8f8508b51b5630c1abe5ac8f93714b5c5275cd2b)
(k 8 16 0x9f0499328ba924bc31a4cd4951c31a644b9a923a8a397a2924bca396e1360b126d4724e1621d454926137136a49020752f4b75c423eb58a35e44e45c4b125eb082d45189d0f21745e9621d44083ca72a88664b15f45c44ca620992fc5484d82d8a912e47a5656c1325f84795315e959470ee6285fa4e0e614e4984d90618e23c264af0bd4bc54a56073244ad8a92fcb704795b26c3b81262f95718a4bd2b2dc272b997e2a65ccadac6338b381a85f8e6ca8f628d29))
(br 110
(k 7 14 0xa39751394aca6a3e15f50d330b729d1112b16a588a4afa222b895114914928a9991f0751332753908d1332043049d162a8a6a1061522652b0ee0f62dc4194e2c41d48f07347c0b90d22052b0ea5b85312b0b747c6707511f19c9924d29)
(br 135
(k 7 19 0x16e47c6326627c8692d24a4e429ab623e29c6b9322c64784d4c5614398a30a926613216299abe2924acad983314292b196e162a18a34c414e50d5b2622862f453a7a28c7b1490754e49884e48131434828c8311e18a8f8a74444d57109d1524d5590a72f4c1)
(br 136
(k 8 20 0x2992e13e2865791f04917c631455cc18a2490607118cb52a6050906578bf14e23e29ca195f25c6ba660751c49309992e1743a8990712bc264931b43144189323e5b86b89328c4ac26e3385f0992bc6d04783996310635c71132468a916a2842345d097144c504791a12e264c52fa35c7503591e47c4d8a5a8e35cb108f85f1d45f84b13e35ca70830ce14319d4705f4ac1e47513509b8ca0fa5a98a50c5193e286358579ae3da9a10613623c20caf06717c56cbf26e62857a6615b4ac4aa3e0a90f24cc2e93924c4b08329c2c85b85b94e4a42660c4993147514610625c3a8418ce28cb107b01cc512644e4a10992a4c507911e588c716a28c9f4c43462929a84fa864e8be8a114e50d3d07947c5785782be2852b25e29c5fa6628d3507547c9313913e4ad270a72dc06560420d45097144a92f20baa48514652044c81b54d28a4c4909350ba5082b299832a9a4f42a9450da508810391d539314c1)
(k 7 21 0x18a3d8a35255b23e48458850c5baa20638914d47b2a651c4e49d12628c8fab615e5dc99075054aee2e4712c44e5210b126a5444d4c54c50d0a72b616a628ad8be94809f2c5311461ec4d4c5434b79212924cc94a2e0c51ed4d0a718a2f499862a52368c1)))))
(br 77
(br 138
(br 136
(k 6 14 0x950534954acb713a2c4a482c45aa9229c790b20514ac2c88311e5480f25a83a9522dc409269c85a8c70d623c628751022c44e4b727c5142f2be83a8da578be97e13ebd8c516e28c990b117e264a1)
(br 148
(k 7 19 0x7513120c4f93f2dc1225bb665f42980bcc724c5bd231390751cc9f89f1061321cc5d1161ec4b94e2b69281262f96e1bc918ce15b16a53ae6112106538c728c2aa292d88a98591424c8d8a626542651724aad95e23c28c5f4629322fa3a93917a18a2a424c418c52645189d0990f65384e8832f5550a1494bf0978ab8978ceaa849a7e5b8a902eaaa57830b2215e0ea5b8a201516c2893214e2c4b51472842fa5b84eaaa284548b531d2b)
(k 8 23 0x19c48883058c9196e27c554478722c4bd0b1174891520919714b45c4530b761c36895534990aa971265a10a305896ab88a6932ca8588a697a48c2e84f8912d5890c69323c8b197338a54c2e8a30bd15e146b6a462aa6244c92d2dc17a5389314413d2d49596e31c5f8c894e24c96ae29c84182498913217107226448c97a725b8af162246aba9a31d550b11e47512f5e448c2f43a8931522c5715841252dcbd22e988a48bf13225a578c726240858afa2920578b70f42563894d2d489146284bd14727629c3a89d102285391521e551)))
(br 134
(k 8 15 0x31c7b17e2244444d487a7a27a5e820d4726a15f4449313522c51a7e5385392e14354422295a7e35c9b8a893f0974453d0b711228c4449756cb1111145057a22555832762f4bea8e5c49693548c2dc26448c5b8a926a87853ac60a72645ea564e53d26e9888889e9391114d47b0b085f51d211392241ec9f989058a6aacaa20a14446d0b125c28e888a2932918ad8448498f29a84ca7243d3131438e10a2dc4cab62729b91226a14e5892e13225c264a74451f)
(br 136
(br 98
(k 7 14 0xb71ae0be286256219062c83994e0b2264390b514527e9e8d74dc26449041a4627ca393929aa48a384b8a3a6e97ade16e0752dd3913a1ec5a9490b112416c538510924fc3d8428ce4cab61328f8ad8a283d8468a117d992426749f19d29a5154712f14516aa38922b62bc144b50b529d2b15b02f9425f91f25629c578b54e42ea9f95b35d2905107527c9c89d162264a9)
(k 8 18 0x6349b8a148c6b92b09f14506b15253a464ad3d28615e1d43d8a310231c5149796e35c97097af617b2c49aa8e49ca49372869f827a57a464ac538a386322e2049704ba7a4e4750a705a96e9e8bf10c48c510d71b43d85145a95e2c49356c02895e4987b2ae28c4690f48c15e2c451a7a9f8c70bf29c48c5392e4e85885396e9882dc4984fd9116a9c81490627c5894e27413e16e87a7a14e9085f8b52869c8ab83a94e9b8cb9894c5235bc2bc4184093e2e4548a11622642564684c45f24c5c591123126ad8234611625a96e15b2bc4693a28c2a631c8b94908b8724f9265349897e1321d44b85b89608b0b71d53d18d15f2d490a56288a310653828cb135d290710b70b51b454a562644f8a31ae2fc118b10750b54c49f93529c4fc18e2d54d4ac29c5ba62274a18a21464b84fc368ea272988d760d1f))
(k 8 19 0x2b69786b12947c2b68f86f102a897713e23c1cd470992bc2b29f89fa3e5385192e05196ead89f0e61e44c85ba7e144b1014eada5a2f43a94348c9d82dd571392645ea8e2b250cbb92b48425614e9196e9889289e89f16228c5b92b29c9ca6a14657c495310b98e628d3b28e26aa189d93554d1f43c2624ac638a32869e9832de0bd4c55b2a28b85b88785bb062b23d89090f50ca293d26a45c9c8854fc27c878970f62149cab64c49198a28e28ea88a3ab22b28fa9a09c9214f45891f2f44f4a318e4e893))))
(k 8 17 0x5ba524c86911a4dc8922e4449984e5112fc2bd0f06b9121129a94d2524445ea3e25217e5e9391372dc54a2a2b60b72651526613d23e9a8a943c94911056cbd16e8791f2a24a42ee88a720dc8d011c98a525cc9b91f2dc9a90f2444a418c9496e6b94e1334dc22a5b85388908aae25b9334dc56d1108696ea188d20c2dd1f13d1312864b93b13147c58c44ab65dc2bc479612664ed230a1a7a21a1e13211a26a4a44687113244ab604faae29c5444f21eada922a2a69ae588888af03d97e4544551f15e4dc4550d27c1254a463a2a4884549929c93)))
(br 145
(k 8 18 0x1212221552bc142235274449283511215e2252d08327e5b84449c97e49a52252444a709f844a5208b4851120cb102197e1224bc88a4e189434a70830fa2525f8b195529c20c6b09127e8696e10d2dc274bf27c2722446084b29c5f9528a8ad8bf14e2b613a5f8a72728a89391a4d5330a0a2a50c4553f26627288a3e1111274549f1122c4338a745c4545488fa6a49ca18c48a193665c4691f12f4d456d272765884d8a70a74549d89d8b147c47c9f2dc4f4939351321394d44c94e4e8a58af2b62768f9274cd0f)
(br 135
(k 8 16 0x4cd3113356c23c549390a9264163265112ae2d2a184c96e4e4973140be56c5a497444a985ca868f855cada224e8419830974cc2a55b09393224e4084cc831421321a49c8d68881fc835fc504205114f413d2822851120c96ab66289a88898a0ea9989916e5384e97a27209a2054314e8f9821324449989992e54c17288a862ee56d252c4304418c71361333042dd5b29c52cb4a8626abb81e563266988f627217a9789917d057d315f4632ca64c2a623c630d6a48cb8a716b47c358e617b56c539062c65a4a9b06292908cc94949469d39444292b295f272175524b296b272a9854c8f2c49297d4cd15)
(br 147
(k 8 23 0x26217a0b1132a48c116e6649d8264b159490a4a2a23064cd47535150b12660fe5344b9321629885c84cc5f2c49b91e0dd1c49d16e26610625c8f867274c111729e2ae1d5330af14cb1831d490d6418284c591e47cb103f8d6665250992d22c5210b1b1a5d41d53307f20c638b8ab6988305570ce4ea2a1520da1448f93528256c218d225c5248f890952608608609531fc5053711625c993145242d42a4c51b438937061d5319c9b999051242b184313a14c4591f0a9132578a7b268a8988c50b5454455371165b88f85f07523c4198216e638a792e29a25c9997249a220adb3211e06d23cc50bea99371ba1821326e93a8895127a9c85b8b49390bf92e62a224550d)
(k 7 19 0xafa9a9993127654515153222978a5a728f815f3051125e2dca88bd8999154440dd22ab1abe4bcb717f31444460b4a5449747c4556b10d50d2105a457d4d0b23151126a50c868e21ec9688331c9295715e1510af4a4314ab826c35abe55c998c52bc57c7308f5ec13158c4995e54829c49a524cc4792e88854c544932bd250628d663a2a50d17))))))))
(br 99
(br 141
(br 101
(br 138
(br 136
(k 6 12 0x16d14ca909d1522c483065d7354d270a928c20c4a96e0952d41442c88f0ba4e8c104c49b254279522c417e4d8b509f17e23d272941b4548b51625b9262564e533)
(k 8 24 0xdd09685a2e2c486f2ba4f4528948fa4345544a49f49c4b49496e2fe4a497a562aa2dd7d2c41749b07d5e41295f42fa2fa5a25a5b90d2c4498a48a9295510610a99622d493a520d2a8809a389125285b8b15c408996e16ac48fa1bc8696224c4881f547276244a50a3a1a2564b4a5544a95342264e89514b49ca689496e304554a495204993aaa94d5440a960c4a5535542a4b88ca2aaa884a5715f4999623a8a484ac5f4ae93d5c4b122e5257f048a522a4524aa9512fa294499625f83a82dd2917d2a4b114a45c294224b71332a42a4bf5344b494aa24fad20aa8db9331d54713e133554834a452824ea391713e4789489ba8eb3a92b081f52721a0fa94a6215209b27652889a8ea687f0a52dd3909b0899524f86b0fe2723065452f13e2fcab24e0754e452d292925b84495103488926c5296a18c254258949492725e5132aa5481dc911132d45496e2aa939262aa4c53307712649c2749b28d1d))
(br 88
(k 7 15 0x9da660a94cc2d45493d44423496aa24484f4a90c25144e9274a444494843c5f26a50c93a7a0894f47d1355453108928e4bd5b13314427a2f8b55344bc4b49f21e21e99a2626a31249c9a8276c1952a894720c8985117286897897ab21d45653110f10f52498a6a14d26a4ed5143421e9da4209f54487a2e1264349e88796a27490917444a5)
(k 8 17 0x4d426a5589317217452aa24b44d51310f26a5a49f9575842d44ad3543443c60d3b0c147444d3556414343c3a8c127e44d1d4e426ad08dd27e90846850d3f4ac9a8c187f16a608632da3744e4ab4442a451c12ab4a2217944d1d2ee5589789fa1e6253b0a390f25e25d132ae4fc88a6a2c612b12cb18ab444ab93b57c172534518ab14a27d6315112f51c11a528c12fc50d3712f59d13056427abe2bea6a222be4f94731e2ad7724c12b5dd0f2768ba661755fc1262e49f0de4bc9709686dd2f296b391217ca1a9a2fc1521521d5392742a48504992a44c2e96a6e8474954fc8b84fc9709d484b682884e91a112b69522d44845d08913f25d3d1692725154d03a88d274408b712a6ea2211111225c8b926222474a94c529)))
(br 97
(br 143
(k 8 17 0x444a50a522a16e888a22225585293a0b74452910d0a21523040a94e485294409120a92951508d057c892229c94a308548ab1363f8478a1a224e89c844a26948b214d24c4bd0d4d454447915054a9a4a5112c44d426a9ca260a12149aa1a1514d56912f2268a89aac221a23c8a96226a9892106d4a47505f08f04492a3369ea569a84b8988a523cb113544c1d4530254ab2a45c8b72865c51101d48926213a1d4574d41b42ac9d444cc9368781365485b912888930ea1525895125a27e1620854b49e93625a478968fe11e49aa24c4535110b714654a2a05d1390c625cc1a5a4448943c1745885f4341125b93513922a294530a924c2389b44cc9)
(br 138
(k 8 19 0x29232420c9502e84a96e9f95f13a02e85e4a4b74bc559361922944109e09d16ead933126518af82dd1d252978c61921dcb102dcc923a444a48ba2bcaf89513a16e0c2589260c65193323c294162a480c247859174c90fa0c95244d92a43422531155162889394dc7f0a51624c48697d13a22225423d2f12f12923aa8946222b69360a8992474a49394dca5929146afafe088a6e4c49502255523a9b8ee4e42c44d94654811e9794a57c9f82e8528a4929125324b127a4bc4d91e2ac7f04f3042c42525891e1744091d0b13248887b1822ac2ac4707f154509062924a48891d0894f44dc3fa5e1620fa4e52f25235e22495129094b06a391d57c8312f26c0fa4a90d27217497a7e5b83e82ad311424a84f0ce07d2547b27225e60952958324498b114a1f4a90af0a151c9b8958c3a724dd2f2dc2bc64a1a15e4bc2c47f0a39424bc2387f2dd5103e97d4bc9b946272294c10b752513)
(k 8 17 0x26a10f3048682851321a8e88690a41841902294434878a307544c9b10f23a45c8f063135152608dd0dd2ad1102a54302ea7a5d43051d0af4dc9d11122e90849ab64192f14623a1352748304995e4bd110ce0af444a690a25e3b8a344c2748792f2be59c3193b29a1d49b87f23d330950950af28a4849ca86256b3841a5e888a30af04e90a6e81391c5112745b92e15e3744e8a192a066324428af1c48904ea5e51a2623d29111025d0d0b74443e9521e49989d09ba1a0bea8832a1e4290621a544444a6a8e1e43253308921a2940da1e47847a521175455b03c91e43d67098a6626a29a10a5489d11ea8a1a28e9092912114d575114ac4ac4442a45a48325a4495e32425aa6a5e12e878a344cb1)))
(br 85
(br 96
(br 136
(k 7 18 0x14a5481e8a92742a4bf12e99817c9d22415e418a59330bf2bd3714b4ac20c2d2b394d31a2053913914a4e97d0534a14e51d12e26e4ad4b44c0a6a724d54744c908bf1392744baf20af2fca19130cc8a1684a92629e8899432569398a10617c2e6a48a10832a4bf0d20a6b38b38d61712bc8909790695a2a2aa534b18a693d03aa262fa722c644c3f93e04f44c9d028a726e82fa5643d1f)
(k 8 17 0x1592924f49092b0ea0c5485470a92568793107914a2563588312b12b4f4a58931d41d4bf26e152027d8d14c8107a4842049694d13a0e5393142053d00e4509211755d31a0a10f44089d4f4488d5850ad221e9e8974cc6e8ea27211227c25d330b4a669c83e98a3a84cc48a7252a3e89a6a45c1d424438a722a51510f14312115b12b5444b1390d49985dd212569e98a11227c349521593144cca927a4e82566cd472ae27a52c9584b21ead98a1dc51a928991700ee9cace1a4b095d44c25a89a9227244c5197e146988449130d254844ca495e57d2b4551d))
(br 91
(k 7 16 0x11f09c87a2262c84084992a1262e84bd1d0ce35a5243cb51061d41060cc5191223e499520419121f5130ea2044691d126242869220d611249897a5624e8e93727a28c59c146b3a721a414649caf23a2b64e496a5e25aa988ea569488ea928985a84ac9325451a2212b11d44c9ba5e44457c7f12d1422d4488a92bd4d15347c2243a94a8a85a815e89a524ad150ea234272a6a1a16a16a5790d4749a85b46b28647c89a2223a9085b51d43cc5)
(br 81
(k 7 16 0x27412a8888794a3b8911372b686a3e4a408893a44a862a4830832c44ec2768fa4e2bd15044a3e4a44bc9104884894a9c8d62528e84bc9324e8a88f89123a4549d02945347d7f11520c27452893a2a474af056c9d224488a911514c9f0832c414a56c56d1d27458a1e898244a504712923a4ea4e1541b41ac9d2349a9311521ecbf)
(k 8 19 0x750da8986b0f2868951624a44848d0a5052952ab863444ada67486a8e226b884a91310d0151f0891132946d2756927a06d3144a83ca8a28a58a9a13e096368a52d41361b49caa61268f81d4bf07549c5793a1263183692717e26c8312b4cd1501d539112124b493a27a8a9ba22215b11160c46a1a2229598a27aae82222224da3eb187f0315634f44d51f56c358c60a944420d834a415b2748317e06b4d494886ac66287f0d1a224d422c4711114d1f5cc18a4a48303715e869370fe2221e48689510d2743f89f26c2a4888792fc3b84886b11126c9da3e2b62b68fa1ea184d89b83a97ec19292b65a43ba2a25e254a48a92520630a68f8be0dcbb93b15e13b2b68fa1e22213d3744f93a4bc8787720c2bc2f98a45c8a83148322a1fc8fa6e1222548b93d11a444bf4cc7b))))
(br 81
(br 88
(k 6 14 0x44844c8943c44c8d0ce27c1ac7d13a10a274389171525285b88f11f27d1509f14a47c50c8f08912e2948b8ca11eaa8548ce1f453089a763b85787d11e454830850fa276528419331268a84992f44c45d5b23e1dd37)
(k 8 21 0x5789114b04fa269c95f27e54444d212dc5488f06303f43c5e45ca764bca692905ca7288856ca6af22344f8a50651222b85b44c53444d3b11a14a8884793e2dc319290da548889828f91709b14d15e18c10a649392924a49da262ae49c9f27e1928f88fabe5b91111e08647c319172229b83e98211f11c899110b654a2a2761528991522e4a4608af4cc2145484ccb915e23e4287d4e4aa89f23a08944c56c5789f2dc2dd1f08d2a43d8bf4a40fa0fa44a264c43b88d1823181c4bf095042a9a648c10b406c1ac6485a5b8c4864aa25281692723eaf847454a26324634544540e49b9112fca195b45c2345289c8634448e917434931151130c64087b1291022a84f8bf182388102a1a6647c949154444d88888a93b26c23a4da7a22a3884d9272b62225fa2e22e9994a0aca1a529112349d))
(br 77
(br 98
(k 8 20 0x4448329a4d48505d10a5a8ad9150f610a5a89127c1441128895e2224f93512e8984289f204174878899264681d45d2844bc4bc09a49a2a3588a88aa3a444b488881a5150ea1b52f5342528a93e29a4b81ca3e898409222269084ad1326a29a13e35a222268ea1a2da4acad89143cb70a18f613e4bc3a92d44ca514d13e454a9049915174b991f0a654ca1843d4925e17c3b23c44c2bc2e88f0d25642a493a3a44c9310243c7902f93e29220c0a4418a623eb18811ec4fd5322a23c1e45151116a07f1ed150b50f22889891e1b45292644cbf)
(br 138
(br 137
(k 7 16 0xba254c90fa12a4088e8bc92d1420ec3ba5e23a1922e95e15e4fa5209f15e1ba4aa522ce6490d0508811b46b1d48f8b38a104485b8932bc6b16a2a41d4948b217e508a3a3e64819cc927c24c59d291a42bc649024289491d5242243245b54712f5445d53b13e42961292474a5)
(k 8 18 0x5a8af16e12d08345c549922948ea7a0ba0a68f88115e2dd4b09505baa62d42d44192a648a513a1ac31a5e10a27c3391d0ba2444080dd3242e90a14a47aa61924087b0a927c5313a5f89482bd2910a4a89294212a5a93d0a481b47506926e2896e4a45792a2851114b25a23c12a96a5e1fc2d49f09516a9e84292d0634f4af23a4341ac75142648428b708515e2dd6723e0fa44405e11e88a561dc5088e96e3591f52c15e2745aa564349b84a8a12224491f4bc2d48ea7a2e84f92f29421413a888c4a8e8f9520b228e4445a8a112254d4d1110e44082e8b513e2852918327e4451d0af16a294535390511228ea9214a22e4e43a92915e4291d10d244c92fc93))
(br 143
(k 7 24 0x5e45293527a2be968c924a1221b45281794bc25e3a8b52d2564468f21749315950c5fabe44c1262fc89a9a36a1a049a1aa6aea9c852a424c41b42143a92294807124d5f2764d44f9754e4908b92262049488b1fc2144d48f2524e82149503a94d1ec294bf16e2622942dd4d0ea27495121152389262fe2fc2d43689b95229a86126274358b718c5acaf8632e489a2214a26256c9d89aae24489513544d0f)
(k 8 19 0x4280fa2442bcdd2153912a6486d2424b44f4b51112345c4a91020c91723745a84a9521ec8517e1920f6548bf14229a5a8dd44413d0da2fd4d0af25e5e5112149885a8f61b85cb0e49850c890da2a42e91e1522d2a18a5a8a2fd170c481ec934d4ac81ca7211a31a1a2044ec528810c68789aa2622624c54a5213f1d431929012ab395e4dd3f17e498528932526e83dad28893a2722ce8987b24e23c6e84985d48512f24450a260d25a844c4990a02f4bcb51ac16a8989125e4b5510ab8b51ac9892a4840da4bc930c620c2d25792f44d11224b7))))
(br 96
(k 7 22 0x14d1e4af0721f4c50922e45496113a272999492423a8a68d229a654292318b3a728a81d4a68693153d075274314511512422a5334744e416e524a8a2a8e822515204ac88ea9ab882254d16a27c8e82726295e2fc4a89716a27c54834a5e9985a88212c4d4b934e1122d5950c54f44cc9d09f0b951d1f09d5c5110a3897aa25649ea9a4941395c47513328e4f41d51f53448a6a29a8e88ea4213e254314a116d29a998b5444a5)
(k 8 21 0xa50da254909450f22746e85482f1152c422452841a22324af0c510625c9f04706b2946f01a4c90712945347c5345885ca220968d22e4b12242c5151113746309a89a8d69991f0714544d4c50c92221e4a902b64498a5791512e2745c9063a8244a51ba454bf14d14531450d392b60d28f8b114d454511110579123a8a51ba9081c45a88d18a106548da27c27c3e8c90d788e25e6295e15e2a4b52245343e862a2a18a368a91443141a4b125c1ad1f062a2a5f809d544755c4dd4a485054425d290ea18c338910b38d62e4488b11529689cb0e4dd2f07625e2385e67c2145c89e05a46d2b2b3821436af22ce948b38ea448d60ec9380c60dad213922ab48b4a9a11d1923683a88e8da8aace3582257111c5a5270c54ddaf12f09caf1bf1294544b8fe13e1928a86d47c4a42a68a8d66e88f894a2a1161228fa9a1166e9771dcb7)))))))
(br 135
(br 101
(br 138
(k 8 16 0x49c54897823cb32a42a5172744bc5187122424e9084b56b2965d492820c9d4bc44aa25241125256b0a54acc48a88de4cd172c425ab592725e4c4998224a54e413a1d4a95442a4634742ac21a898a3a3a528831464d84bca396611d1629782256b20d3b0295872cc8682945a91225e588d612a316434a794a2b8b2b068996e29628c5483044e9564bc4f4978b12a53316f18c52c9b14b2dd110a38c614a2ac4e419c9694a2c5131065b8c1ab6093a9252939222388474890892c55111313a4d89e95d4cd41)
(br 88
(br 158
(k 7 15 0x4b54156c5497722212a2a52102dd415a40c4a9292149222bb92112150c97b3230695810c9988b29296ab613e23c458ea5289995b0c620c559111615a45f12d152282c194525650c16ea09615a4152ada1a30e2ad211432660d64cd694942a5112cc3064cd170ea9f82485a92b14a225111891894440f4b52425458309696113c8506350531)
(k 8 17 0x8d25a25a23c9d12d4c5432ee282b48a0ab62c65d54b1214ec17c60c9d8889524c4a08852cc504b516922450c9d9414b5330b31434c57104c53357cbd92b2822dc60d4b2869f84a85491a4d49f8adaba2744ac5641549d50cb28c2a6a09d194aeac22820ba9695d0ca224458a34942ca9096112b494185710654d48d032a6a504752cc5f4b2a62152172564584a92cd0d5444943a9512be4ac9992f1412561d4b88a8a2625844c752be06716e5443a999256af88b05aa824ad711cc4cca35ac4c41125a8a326627541131445830b508692750c5992b266a892d45c25e1a55125a5c44b54726a9d821495ae2494a093312d24a8b94756ca5))
(k 8 16 0xc108b9352cc444a91432d45191a2d2112468c12725589aab256c2724854709611a9a83aa228e85ca8204b04350c898e22724848d0490a41c4559122de07ec195b04151c390a326c48411a5589b13e1d5132b65494a172444ac8b51662a227e8891a56c4851d093846a765c88529624e5985653b52410d2b1431724bd132945d08d12711d292ad92d26a444585772725584d4710892344d94a1663c9021021510755a41451d2acac8b91544eca509e88b9111ac4d52f0c144ca50974b44b4888f611228696897a7244481025cc127a9a8591d47108b8b92cc444a509c9564f44e4b94d427227a9a9562e4c193b22ea8855849d5f444b509a92e968ac8b90a7b329ca3a4684689794a0f23a84f83a87d07b294ab0792353509789e8e8952a533)))
(br 137
(br 96
(k 8 18 0xa912f4945b88a8a31862dc2a22dc8aa4a292a18a1a7224abe9021125f47d02e4972724e86316e14a49d150d224e67a5a0fa27a06b2245288b292969021e434875315410939432745483899e315210558e22dc5489c82393913e20c4b4c32b2678428f22e450c9c867a5a27a8f86193b2546e9124089991f2cc032a5a9c8248a52744e4a927a1022752f0f2558510ba6286292f1a419e4ec33d2b0895b44ad3330c4e4c50448551220e45247933c2a49d1413144f55105493a9c956374754d42242660e42664493d0729a89c8b22922893a1a42ac174891162cc7518c33c4723e45425c50c3e851d391744f4b894920421ca50d22a2979566282acc523e11f18ab893d2c251c455214e447c6909798a50d49172564b704e9151d4518a38a50f2628692a51d)
(br 91
(k 8 19 0x192314ac854486ae247495935292564890958599163a8a893608b18a18cb30dd18a4dae219251a7225a1121d51f16a4854309c84131447d430a0949149614909168a83b8869352425a4bb8dd25e30a8a93611d1922951518a59aa202e8a34e48928696a761514543b88e82a4a515b4748911a22a2d4c52b21229aa7223a2cc314a50c51d5432ac3122b66491d4548f8a0ad226a9095929218a0ea47455a2a565394f422418a325392142766495325a31432486a821121364ec289923152f2922e22e29ca3a8a84483a90a5243094550c2ac8a84b98a4bc4596a1432948e8ab0ea2d4475154846b0a513913ca48950d2b0856c3aa5e30c166358432b64bc504a322a9d94b1634ac166238518ee4596222a14a5588aae20da50446844a5a1129a91d47c2ac518b10504752cc5891f4555b0c911213925a144a4ae2504588ab454308b51ad25)
(br 98
(k 1 0 0x0)
(br 81
(br 146
(k 7 14 0xa084e813a31ab62944696213a4f51f08b5ac2749b5c49a84680d64491a1390a547c9a8d6a093a2c4ab0b30b5a728f89caba13a99a3a11226c2255908aa5a1024e84e96214a36a821225148a9922341cc3594b0892ad3512d08aa5a4294b1564f42ac5293a2da46a7214a29626c9d474cf)
(k 8 17 0x2a224211d504505211928f8a94ec9394505d489504a48584cf192a893b4b45742244e86794a90844ab2594a4a6a28228228267a5a2a45b4215414845451d4f423a4d4274cf15255a6628206356c9da5a0aea76a09452d623e4f535484274ab2c427412e59d1d11d604a093d28a0ada3a4ec9d574938b590a6784ea1a2a4234868ad8ada82588429752243245b5591514d4585491af49ccf4b52f0c48c915633c2c44e8e211254aa28a827646a3a23aa084e9023244ed3509d04ec9b275511512a51502cc9d4d48a8a94cc2753d04e96625c8a8c608aa824d43b814a449271223591a4e84091518c4b8a92ac2665984d84692d16b1064e848a769a91520426c9a8b68912351d0579271ac12cb30912ac4b44686193a4d94a0c62349d8529361c4c933d39))
(k 6 14 0x1922822d69692b26c4684f4af4d450459a5e6788b09e92d3242bc8945414a5793a256286a093513a5882c44fa6a26a469060c6145544909391d49985990e14a8a85789a97212f26c59897294468b133cc3)))))
(br 97
(br 149
(k 8 20 0x445212721729f84d57f4c430411750d3511a998a0a4227a9c8a09111334d40f49c9369289c9335e44e426a60a6626c22241952b284e46b10c504888ae2222a44f48d60c4d49c93f11e8f82948f9822d29aaa22725752f27414a9289e95d02b8558d64d93a8881f52f2dd150428a8a4a35835a5e2a42864ecb715c2dd151154444448aa6616615623d1122a8f96209787d25a27428483305350c1294588a5869d3912a388b344420c4701e4b912f2948526c3041564a8b488f88726c5993a11d11055a222e47109b1a45245c8791d47b05d234cf)
(br 161
(k 8 16 0x10a12d1acb706b44425c3687904d56910e9693f28c5489fa224d83a9820791749691e0b8a960a34945289c95610e5ca3e3583584fd1147ca8815c3587a4bca51ba4d85a54b052c4f4951f25e60cb306b2724448305594a14a51852a7613d5049ca6a27a4855111f4749785ad1f13688ade0b19825a53d326a382d64794a3749f89290623a0c6479822ba5ac272419568884792f08f30455a960632be45c234ab1523d9669993a13b2962749f8a51ac0b92146b28a0e24e88f92e4782dc288d62d820ca49470f22743b0d6444929662acb10c107b055a6a1562e5111549d8888c11c48311a0ae5181ecc111c24a20cab14c13918ca310621c08e4e92d0c24a88504692e11cb90852841ac5194a4d84d87b04189b1561bc9d162295112cccf)
(k 6 12 0x5ed2f23c53d1123457d1f1111252924bc2cc5ad1f25e9c91127452cb122e083444b58a333d351110448f2214608b12cca9023a8f9412741c4cf22a6085189f8a51213049693a1825b85b8834546792f4e53b)))
(br 149
(k 8 21 0x4f55333c588a88a8ab68b9352ca1629984e89b2b633847a2a01d45d12c2188b23c3389b1493142be10a3a8be8f88fae204b10e4d93324e3146b09b33c19e47c9b26a2a4628dd14d112760a893656d251625e4b29150ce13a9a8a918a60c2144f4cf4452f1150429624bd3b04553b2c55b14925e272ad98a28a2769c91147c47c512dc6ac1112e44e9362d44589111a67983044936ad89a9114cc445151520d65b8288b711a2a49a9432768f84bc9d16e478f614925c5484bab61348f91513a608ad85a8d64bc9288312f454242388b116a2a48f8732a60d6998ae9212729e833c71152528358388c52946704f46b4cc9389b0c560d1508d2fe988418c1a2a5b83d84ea6633c8f966888628530cf12752433ca7adaa184f51126a2225490605520c5f0c50c55044496618a2722e8b724e8a82cd3547c14950c979390725646b16e2a4a5304ab)
(k 8 18 0xb9893939067a5e52d3528c4bcd385891d49c338518f6296215350978f649c4391e92812c9da5e548ab03d25e11a11aa28530d221c22eb685895233c7915e4bd4b058952c582a4a291a1466791f1629a88b11711647c3597b49c13ac99568882965248f444c518309d21410a4e84ea2224a15e62c239466784e95b2a47b0a32c46288f91ea183184e98a0a93142048921c21c5108723a564690558ea2083151d1e422a274ab0ab3145d07904198a438559162743da2228cc1)))))
(br 138
(br 137
(br 101
(k 8 16 0x15104e96954499a8e2a24ed2125e14949c9993d0b32a2a685ba4a2a229e95a7624eb083aa5e2769094a13e136224a494aa08958a392727415715c92ad25b4a69411baa88a48a3a664f84aaea4b5291490824cc1c4a483a9520ea5b94a4882b84b54d0b2aea4b52f0b750451d49266528998fe9c827c9b12d2a42749689b08e5280fea88969522caf2112118b38b39361a824d7b0ea3e84b41d425c8965c2d4930aa3e96e0d21ba3089113a304518a796a358528a92cd1d)
(br 96
(k 8 16 0x55ca486e97d292a389107d1533153914902ac5aaae09f624753324496e0504ab0ab2055708a18489314b080f45a85d1ba5b816c93081326558b8872628654a8a8216e508ea9c851075051a922823f96d242448abaa2664b08d28e81f4690930953125b94716a448a10a2272164348a12923aa9a1212722724e8ea5246e95225e49c285510b20af0498d3a5a2c98a1fc5ba7212293a822823483f9861861f49695216e2721acc50d219e1a449a928e84f82f83b8729c8a0a4e458a089d23a122938b728ca5)
(br 91
(br 171
(k 8 20 0x7d0de24249c959372c21471f49ba524f92f15b15665c1bc8b28e0ab1ac4a5474bc3fb0e0c52948e8978c54a4475851853242ac7f5d4156339520510a31f41f4ab0ea25e0912ad41272c281f48116294912048a522544d9491123a8949020fa14694a3a2c43904358526cc90832a4af12f10d2a41d4628b54a41421ad874746e81ac6727664864b0a0fe9b9415442942448e84d8c923a0b50bc4b89509b3246b15622d2f0c907c1f8418a91bc20c5f06f5fc2b6948a515624428d1d256579120d64acb101546b26c9f06b1fd2d)
(br 189
(k 8 20 0x752fa97a3a2c425eb8a824944bc29a24c7525a5048eaa25d45c49e94d2ea4b52507e1445346306b18353c9b99723e2a2535410a29d9920771669795214d0648dd4949b8b15c4d4a824ad69059ca98d62823069dae22440bc56d7125a4d8ba95108924d2b116978d5896ab64ec4583f32ebf85f13b2a659c488fe23a4f83694d495290a693e2a25051d5840d64acb08a696617c6289293ea79370fea4854436873224375871222a45a824c3e89f116db84191f1261512846d324548ea52411233aea31425ea69412941fc9e9021521222d48b2ea29422c750750d6142408ce1169d84fa928e84b824cb51ac30ca517147c2d48106b1fc4a4c54b539)
(br 151
(k 6 13 0xc54acb588b08b3569d89d8b30d6558ae9712d659c6eb26a884893921a324aea82075544bc939252116b38b3b26c4862c8b2ce5ac60d935b45ac96a4e2e22aca3)
(br 146
(k 6 13 0xa114b504284a529216d2852914b62c29a3745aa5229461c224af25a6483254b62c4f8d61872a2a79662728f8534958ba30ea396213e171504c924252527)
(k 8 20 0x53c4352904588e92d5454f08b51c2acc54ec3f822d5b15b54caf14f1922bd2b05fd0d0ba53cba92d3123152914f1222d4a38b6b8207d1d4508b559c24cb304d922628a94740ea8e93b294544b888e8ce2e25288ea5a8f85188f8ca374a096d5940855c4509122cc9d8868ea0da4b51f3254b11f11d06495122cba8a093919c324b1024464b1245a3a2f24e454a5a064a82458a92ea12296a4e8f86f12d26e4ac18695a8e49caf52c4f94f2920b11471531515fccbace28e9395ea589f4a4045a3e9c92728e2824ed51256a58578a5b1e1fca79494a5935341920c547c9b96d534b094912d2054b2424ac0cb8d6a5a7256ca39371522e24dca3b12574958a5a9227c9085c54b32662434ac2151312324a492d52d3b47413ea08c92c2938545272c56b)))))
(k 8 20 0x15149c2fc13d2bc5bc97a9a4b4baaa247c419360cca5aa0a4e25ab699214a2ce12d26c9e945544b69924ec95ad258426c26c59c59a5a375413125b5391514840c92a6274af2ea4d83a8da37529067a7219e64852a3a55c5f844821c8915e2442bc8532424464a3a10210a64a529784e4811412944b4912740295414e56706b18b5bc4a93b2964e4c90979620b655a3e435510429924345faf63889486493d040a5a192a0a5e10a588c5a92b889f49ca3052a5a27225e55926548c5))))
(br 101
(k 8 19 0xab16227c3988314654c29258a7651c9c84ed73023c1345c9312f4ac519364cc25e126a783a89352c296a69221264f88684f92b2424c4a54ec13aa4931252444c4a661664cc988932526242885a8d28ea2e5488e8fe1562a4a493b14b21c4f8a48a68a4a8251c910b30a92453b02cc5195b2a54b4744f94a28e0b351c2e64b490a8e41a76166528a315527c51c5556b56c4ed5312658849824d1d1d4348b127628cb989f2a69489895529a47428e58a8216251c51c9d4a42aa3898d23a2a4a517929260a6615609d5246e8458da29a998ea12628ca79492825ac9ba3a23a4fa2214a4cc498a990d27aa38a99654c49085289d11729a588b508f1492749544464c99a3a95a4e24e0d20ea528909221ac24cb12cc0b349c97a96298588932b619c4593718c28e9d8670b14fc9b92b1cc16224d27122254830528b127653c4fa4e28e9589da524e55313b60cb7)
(br 81
(k 5 12 0x93856d554a4989492224948f93904749b04fcb715257cc92624851f12523a9ca76618ab)
(k 8 21 0x2922a4444c100a63884d926c8a2256d1f13929a09547d112dc4844e9060b5a4e55c5316e19c97a3a23e5892903f85a98a26c54d5509d47c25e4198288a2e1330e688839a3e3d8938a10f64a4a893916e92812723ca3ae64185f1ba52453c53c6ea8e45d112ce282ad91f27212f3252509e8a918a888908a8a9a1628888717f16ea593d02fa3a60a4e13f2c42c42c517444b3888a42148609171271529e9292ce4844d0ab99320d2f11113a0af2240e64d94b11e2c4c945c26d2d0aa19c3d8479754a4608b74949c85b8338439522225b8549822fa3e9596605289684a887474a93043189b13b28e92860a220a1175254528a92d24c45893f1824956f2aa51c9093925602549f937534c9095a9a474752d65d551182192a0921131494b08a6a224e54b2dd1f064a560a10a50a51623f91e95a4a256608630c14cc5481fc8f85285557b0872a49d26c294c14ad1145cc3))))
(br 147
(br 137
(br 101
(k 7 14 0x2d2a39390a8a6a2d639697a720932fd472ac4bda714f25e4488722e26621a2a246922147274a68ea2de5c4a3896a7259a52133274c5824cb91564cc9713928e608a092953458c9c94a4f8a3a561724a45049a9291412525457706b3049f29a4e44e53309f26a95a7a0b893e13e1ad5125e58ca529a2569992916613a2d22944e93e2cc2cd2b51cb1)
(br 96
(k 8 21 0x24d171394bc4e44e452a5a12d47c998c522c14d5e42444fb16514225ab4b4ab17f1474e521125292a589e94d16b33c599334ad4106296e0b91d45ec9682bc7522d2f0af5fc4f867a5652c0d627c578ba14d1d47d25a5245c8a90d22982a497ad6244a485ac6b0a65fc4cc8b4e4a507523e534b724c05d13d1f4a6ad65fc1f4a698a18a968a627428e9e856cbc9712fe4f5731525455d29a2924e862a5a9788f8c51a42441949f0fc13a9c94d12b0ec5492529214224454a5e52807a629121a45496e5584889511f1725286928d3507519e126b592b16b22ca5844a8e08b524b885ed492a64995d05e55d2841ac93146678b6a9618a4cd2b1b452c4f93947c58c5a53325606b5a48f98a05d27c9599e4dca5895845ad2a3a9a041956b185fcab51c359391335ec28c598b68cf3265599d5aca592b27511)
(br 91
(k 8 15 0x28c0b22789f24c2585785789797f0bead9122cc4b9360b314d56c5a4af22413d2f2ac51c13c930d6a584b82554d05d2cc1f13e16a2cc1d412d1a49115c9b09f5d489036815c752448925a558598968da35a3e04891224c419564ac7f04b4972141064ac852cc2bcb511f2a4b10558559221b51f0fe4ac2cc5586d0fe2bc7529429e3582725aa9e20c4f9122441225a8a615e2524454d11f56c9b06b13620c9714a10a4e44e47508b244515212cc2d42d52b2acc5)
(br 81
(k 8 16 0x1514a4379350948b89026788916323e52896a6a55c91028694ac64d4915342349e93514abf8a0855a524f82a24891f5c52504faba2a458d2923e5151113508914d5051f2a64bc9e92910214a19b2942ac5291aa8848a4a11a1e4a133c2042824ccab1365293d16625a29426d410ba234cf14154c07d2aca099e2cd292742d22cc9d0174cf2744d8a910e41899a3e106468505932944fa229c835822c9f0cf274469060d6929620528b625a2bc8f90d14a4d99e11a10a44a5214d2fc9308922c54852810aad8b622d2d21a25e4b48d2c4c9)
(k 8 18 0x4e89eae2514a3845c45cb33244f99514d51c32424d2b0c945d410cf0c94b451c9d0b91928fae212f2cd3554447c47d4113d282a3a7226a19ea391716290886826d3913e2244185295e2fc5889c9210ab5accf2ee4e94d0a529a09b1d405c5912b0da294588a60a64fad232418a4494d20c9795211245848454a8614c09b2754329a14da91161e450d250cf4bc93014ccf27c458c92d45aca098b0b59660a13148b16b1365782a45912c33d9b4e409b51ccf2664a45888b20c33c5293e116a584d99214b14a25c6785b23e1e4530892cc4194305789d5ac6b0908ea18aa09364989983f9713152b21511)))))
(br 157
(k 6 19 0x11f27e4e4b327a8691d12a17709a8a925a484b894d25e5982a551294b104ba8e4fc5ba521432745b8fe12151d394344499649460933)
(br 139
(k 5 8 0x12b04eaa29e894a96252989964bc32ca582965b45aabe99a5633d11)
(br 153
(k 7 21 0x30401e846a8a2586923c978ab2cc2ac4e8cf0ab08f4ac9313e027c50c9d2ac62a562152112a2fc83304089484831c409d5ac17cab30408f95653d4307e14c5aa961c49c89508f9562da388dd4852b0c129e4f89c8b9474478d6062ae62fc4692b2cc3891f26e4584586b28c1932d22d29c93a4c420ca39262f69595613a17e2f82752b2e63a89cb265845a459a4a4dc98abe08d484548b54a412a3c85f9822d54d14b14b1524e9412564dd1d32d11)
(k 8 17 0x23e5cca98831362cc242a181d4af94d2e4484711ba0d60c113ab2a426284e92a23e58810647d212962cc5895626c4299e10a2c45b8589521213144e9822a612654d7518a31658956a38cb4ac484a5a5211a51a2229616e90841aa24c42a45893525a23e2da28e42a428893d0b122233d312cc17288a722ae4e408b24d2f0870754bc9729a2fc10e4ba7e17c545314a41a31575fc359732b69492e5342f9311fc624b89394ac544bc9612424442e42949695217c2be958b891e59a8e0a24b52907552cb132c27420cb128d0d)))))
(br 137
(br 101
(k 7 19 0x25605882b8ce24420afe3f8bf29e27d2914a524c5ad20448a92ac4a93a24c17c959620a92c42949d1264f851c888b494aa792e12e3fa6613e2ac4389322223a3f98228e16216254858a522dc378891260694a44f53cb31ba09f4a427cb109f2945982749f16216f4a46751c4a53923a3753d)
(br 96
(br 136
(k 7 14 0x1431524cc28c6199ea584ea5647c6548b16e0b513a4982e8498ea2851d3148b833c23a3a8aa5086791f1124e8a518923e27420c4e852ccf224630751fc3284f96a2954304e93513e1e432a6613a8f8a5112474a91392dc26a2249d04e96f1743aada3422853d314ab)
(k 8 23 0x9eb2a4cc8b8cf5acbf8bfa7658c51c5fc4f56317447c7d2c249418aae8894e46e83b88327450c3296d2a4ab0b6a72374a893d24aa582d55916d05049daba628b25e42758d27a9c97d09d14151c45a6a04e8721f45ca7211f4e5411d4194a304ea724885bc459262a49f2944ec67a5613e025956bf98a0e4518c31430c51fc5b8315331d44cc6eaa24984e4c51140b25594a15218953ca385c96f55d771775249c9614f40ee998a20930eaa58a593530c62824ca101544b8af0e6a1b125243f8671d4224912ea2b24e8a196a312b0845075144529564accf4744d4548b723e04999e8e93523e17e13e8f8a087f33cab0b619e9da8655c69))
(br 110
(k 1 0 0x0)
(br 136
(k 8 19 0x4aca588b09591a52c4e84484ea96618b68b718a45ad21292bc4b91f26c266b683c88d1252754305618a5b84b87e09755c490c514c4e4a5875174ae8672ac21a0868752ac7116e4499b2ba62d696140af1164d45884698a3895d04495621c9d08930c2e8628ce1361124ad0d16247cb75a45f04e82248d4e421ad2474a303a9264f46182bca913a5589993d21427aca98311630d7716e156519172942141bc5f89d1d4418348ba4742752b13d04cd4f2152917e21c8b8ce162518c395e2acb30a384da7aa198b1bf59c3585587916a8685ac9b26612c2d98b26a266a590a07329627c9e85b1c450c7f0711ac6725609b4345984e956628274830a54e4a309b474cf)
(k 7 15 0xb689ca82234274a3ab226a4889f1672ae4cca3a5608309b33c2545286793a4f44b9290a519ebb833c692cd1d0a50d61261292345299e2751d13648a8603c9664f44b8a92522742ac679124682753323a23e9d84d99e5049e94a9c8c484ed4327cb128c29423411a1a4b30c525d2908b13b25652c45a523a83094a01ad3b55d2b2c650c519620629662346724d4f09b1264f8214528ea4745895e0a192260d6347cb7)))))
(k 7 21 0x12b25261812b4a54325e2c50d2dc0b74352b2cc9a95324a4cc5ac33c5c8c509d1910f6126bf94316eb48b49665585cb2627a608a1a7e9585485f48719e26e9c8b24d4c31ba88a3e14330ca300cf4ad2f27e8689f18228d1f4ec8e8cb13304ea666189f2965fd17))))))
(br 96
(br 135
(br 101
(br 103
(br 92
(k 6 13 0x2642944e87b0d24444c92d25c1ac164418752647f06111c25c11c9d14a1d4c083d09d0f2295390c24f84d4918d608e41a4e1411d42243fa3a294ab)
(br 85
(k 7 17 0x2825647f07f4440ea4e4554d42442b0720fa3182643c8ea2e88e825d3d1ad6d1274b418c650a723a564888991b40ba8e87d2425643286d1c4106a4889081122a087700aa279029a91524217459051a724b4ac915242aa844a3a11214e6185f4440b23f877264102518fa4e8b697d25a0ba8e850c9d12e888712d4035ace3e92e1dc28c8311d244a5)
(k 8 18 0x28c154990b509c9465652d049ca325a3c85a86d27a4b5491554e5450b54442f49920426a5e93e26a25a1c44d4bd204a713d0e2528a48518519861dc28c8905527d431211640d4186278a3226226a18a19062c8898bd224555454e409f294618b790609e2f89aa8a1dd3905962408150c888570fe294a312418c3d94e2384bca503187152419d3928c3f87b0ea3e85182d8b508929c630fe0c606a449390b25e850c9cade88af217a0fa29228d431249c82942956f2229c87f0c65f42e8bd165690bd28617c0b2242278a32943d85d139204a481a9123882c82e9122a84b8c312f1869c85f0fa2147f56417c938a32649d)))
(br 138
(k 8 22 0x16f12318c90845855a3a28208e28e3193a4c851aea4941256514b27a1f4898b32ea5ea921642f44c8d21e42ac7f1410b897ab791217a50531023811d414849d1121322f48ea921fd990a2a9627c9992b14a5245c51d44425627ab8b1251c8b844aca0755f4a48a58ce4b51d090afaa089888f1e5511891111614749da92b68318358b087518c4b9322ac544378fe17abd8cea225b5790a523a585390132be891a3a278952264e83a8a52ce27c4c85bd552c2255210f228d650990ea2944494707d1e48995612a07b48c3182f14e2787914623a3f8ab1124783a87d514a9)
(br 83
(k 8 18 0x1fc4fcaa88f2f61ac219861dc4e43093e08993a9a92d0d65985291612e9184e44493a2944c83fa224c44c4a913513154454a3a14a1fc3c89915296848c2aa92146aa9252625ea6613a17c25e45c4c93923a445332624ec55097a66266a58e209d4cd2313313327e6193b1fc5152b5944445e81ba98a964ec4e83591e5545551b1fc918c6052a5a0fe8e9114cc28ca9166ad811e44a3a1d49c92d01bd3124a5e831aacaa28e8fe4440988aa52d1b1515bcbd0a58aa2e84a83a8712243d0a4aa25a49d05d112274854d44742142f9132049901ea6a1341351109d12a8e9522465444d4692953d)
(k 8 20 0x10a12f4e4710715449385044492d23a38817adba6aa8844a4e13b2943a97226a0aa295491720e9251324458b09ca6a1468b88e10212e4458b093b164c875111174428fe0a31c44c9110a22722e43d0c224a2265e53549c0ba264a31fc391271b429245c9d9454d4ad94f24a44496a463161d44c86d23a254a90889524d410a2e91228229624e25c8122413c390a21d4b495903d2a49c89ca22558504752e41d430822e8e972938851524e45dc9aa224f8172a0a4e23a204a48851fc9c8b09435641f4a903fa86634bb854abe8893217248c0a22b8a1a264b413d2f03691e1795b266548a48ba13e358c48b7a82594544baa925a4ac8850b54e415923c289392e454955286968a88524672a20a5694d4711551a123ca0823accaaa11e9ca4e4d4282388909525649aa861c94a0e225c0aa21a86286a5852a4e2d2225352f53d))))
(br 97
(br 103
(k 8 16 0x47c9d811c9c91f50420c2e4a51fc88a5635c9182187105e4b3abe3f959584b584ac470fe9285287123a9ca261562a6142558711ac44d4506b2e44e84e87f07f1564e57f038a564b8a9945156319060d68f8d750c048d711248892d5154912b0631461fc7920411ca28720a5524ab01743a892a493d17a5656916f10a0fa2748116450c2f42f6418a7275132560a0a2650c9d14e4b42f47954c1568ea3e0a117a1e4395153903a9562f454d3903094e0ba0ceb790647c9d029cbd2749710a4484b4a502390644c4b8aa94e4e8ab2e535)
(br 138
(k 7 16 0x29647cbd2263fabe5b4097afa3fa562cca788fa26a889c8aa0bd47c5b8552da4c8958c611327a0fab09025142964093b0a75ec4b4b72663f88f97aa08524989391664ec8f90229247857cb8a2655452d492c60fabd9732665b4478fe08f8fe89aa28e88f8a52561612845292d2fa4e8652a6514a904a94e5ec2b86116e2464488f8b71fd11)
(br 143
(k 8 19 0xbd0d2224274ac8a30fa14e5e85bd1d44d391593029e8224750ba4444e4bd5a4274b905c92e224428611690d246c274538a323a448254bd23a25c7914b07546cb91695855111d0898be4849d0fa4f41161c87911257cbd4e4275431c426417c5392d4d4918a523a0a71d4968a511628d390a7444a1813346c9ca6a3a9125484c88511223c254970fa474b71412422648884a86d56f13c2946134a0b91742890a031134a894325c2dca8b02222548269131f53d09d0811748909d26a1522751163417c288991024f4275114e44944f51b0c4a7a8888893f1aea184e8fa368a084d4a52825583f10e05f504990a535d2d0999432a2a58b8a764fd1d0990a5a3627889a862244fc2251b11b57ca192e14e308b791b2be50d392f47f)
(br 91
(k 5 10 0x4311b23c918b94f4214b313d53c2643fa261722d8a3)
(br 83
(br 158
(k 7 17 0x204852c227ea596f02346c9d9131ae0cfa42525172b220411253da52c211c31aa22a22ce8d8ab23a20418d315bc4842965bc3f91253cb0aa22e49704281e9125e43f8ea1312044787f0ba4a82907911b634bd0950e4528b9605351411691692e49187923c22e5454b11c5a4af93b226b78a596f0751a46b1c42a23fa721392a22840955c51b22655c9d8ae3a95909d26428d5304ca36a283d91b2c21d82651b4442ccb90b91a4a9)
(k 8 19 0x8894f2624b48989893211d28244d671c42f4a98ab06305315511e259130f64b452cab59d1b2762cc4b54f4d40bd11d57c0f63aa6a25a52a361ad672e64c45593b1fc44c9c88d91d12a174b09110810b64e8a287f0aa4742b1ba4b535161064254184af08997a5192d0f44e49a9112142629c89c90a3744c46ea9614b2f42f53935e6844293f23a25e6ea6aa883f80c6508892f4428a50952742f4dd25a14635c28d1d1c53525c1945c92d09aaa24e496911274264a32a5330b398b0dd4ac2be2f492ace2d69594f4d41844ad3912e38a6607b0874cc9d2a565))
(k 8 14 0x8714610e9584e46b14621c7f05ea924b85bd430bd25e9a843aea418b484189718c9596708e106388308be12e28c428fe89820ca497d2465944c8ea444968a50872269595206b055a6a898bd19c479662764d41fc4b55114124646c90a964449ca562a25bc1c43f8f64ec5588ea962961563583f906958b4a72a18294908b7a6aa192d1392568895226a50c0f6a185a5432aca588b246a389aa660c6359661495045453525a2b2b782947f26a908a1a721694d49095213948d1d44d3d))))))
(br 89
(br 137
(k 8 18 0x2f4b8828654d3d5046a95923a286ad8565435446303191d27495a661aa0c61aa2762aaf62ac1724e82613a23a661812044e8b94f44589ca4e9a84888b2dc4f449c1748e8909394d4538aa3545e93a04f51cb72240d0b565593b14e9a8b747c0a12ac3294925a5b81f48f9565142e23a9394741f4bd0990ab1164e8bd153225270bd0972dd7b11d28a2962c25b91d2ac51c9d57c5f48eaa214e96a828a896915092194438b926a04f22a3a9561564483a8d2354a90b725a48c12f26a5257d504a18a98a49564d4b789aaa29684d5534e4810991444e42649c9022e849d1525e4d4691411d45f407525d4313d2645bd491525584ca5e1352ad394742fa1d54114920545121354c5)
(br 145
(k 8 17 0x15227a3541ec9e8c693d10a5154b4d44592b0a91322f51f07556ca394e28628c9084854325e494409112962f42f5352729e91f2742751511509d1524582928e9414545c93d2862f4a3a962c245499a769389d9150a70d612e5c9274f422a4f54f11f4ed4b0b191508d2f1451aa5196e12b20c21c8114e13422e9e96117420c650871b44456d040a7a2b6979212729681329c8c684f5c423d675844552f13b4b422cb0a428e83a8b3a5a10e8e85396e9a8458939571ac50c5d08b4bc889351024e8484a7354c5)
(k 8 19 0x4f42a61729a8ab25a4e53d1523546e94e49c1ac1553524e47c47ca92742dc5c91f0c6ad85398323e56c4e856d490a920c5384ea6a47cab13525a4849e875514544d53141523153d06b24e4e8bd28a16e9da2a03ea8627249ca314924ea888718c0d61e43d08512e12e31e9c94e1842e5c302c8795ec5187a2a84f417a9c8f612e558a329c4753b75452c9c814e2d8af15429c975ec2745193b7544e4392244bd271514fc45a6a2224bcb091d2828a89a849c9d52c27ca711623813a538a313d2e53547c2ac478dd0fa3541d4a392f0c22251513a28ca908e93227ca496905d4d4438652a65144788e85d2822647515b23a25a545430834c450d4914b22aba8bc98926ab088ea72408a1a8e0772ac25e9e833a9e1dc1b84489629c6b04c8ce348af06927c26422cab1044785a84c8971523e8a72da1563685591e4748744429cd531533)))
(br 85
(br 137
(br 144
(k 7 17 0x1252869e96d25a2865657d16716e4e428267a8627a938be896ab23f89ea2a2a6628a929450c2ded0a3e1f407f55d41454bd03146787d14e3a8a59271753d1725649c8284750874e49d0c54b429c5494b1a4564bc9393265ea6a2966a827454942346c5825ccf139454770cf0cf1dd4308a9425384c8b693e2dc5296b2fe628a38bbaa24b433d3915245567167099282628a722d1d)
(br 156
(k 7 17 0x15318a14516447ca8a5a154288790ca1753522a24a0a72664e8b6813d71274c51429a84b5612daa091529415247c6783907f1745c879112266538c54d47527a1475c40a14cc9d11f29ca9a6a16e8a97a1252745848a91b2de9693d264286544810c529451c56d592d63365ad4359c2ce2595223e5b86791f16f544584c89412753516166451c5451527a315490b398a524654a727a5c51b13d141544158a896a2dc549728e8d5)
(br 160
(k 7 16 0x4f42749e8a113ca7a4a2b2a386aa661250f41918a0ac8f8a184c8449675f4a492b0c54d52d0d226a2652503d8772742d47f18a22c5b94a07d4f4b4844a4a29ca28ea25e494bd25c294339432ae5844f45d56752c50d2d14b52428652c6ab023145c89d25a9aa3a0bd61452d430fa1725e52d1614cc4f4c52924ad2709787d2641f41643e97a44849d8b2a65ac9d92552455cb89512ce8e854d7731629259d614b515)
(k 8 20 0x16a629794f49789d2d25145492b24e4cc9d8be8a72f24ccc88c52d231a3e94513d2942a44493a9a8628cf2b25c4ad91d27a968ce84e94a0c525633c538225a14bc928ea274ac8ac94a2d407a4947514a5d4a992f286b8a7a2921493157d02043493ebe92e04e12eaf96a26a508a4862aeea58629520a12a4ac92512e2865a88f95b5bc5bc4ba5eb3a3a171474d09770a54ecd19692926149595324e13a314a79614d52d54459c0b55843cb162a4b58c525aa4a2a2964cca18cf18a454991aa11f04f8fe2de25c2f93a23e4d4a7564a492754447d151355e4bd))))
(br 81
(k 4 6 0x9a97a4b48884451f1064e8af)
(br 149
(k 8 17 0x27aa595911725a4b92129c52c9e965066d4b29d150c511518d5b0a71153263599e47c4b52711f2a55311515227a4ed771395649789e89093d25e67862a2a22a5482f89e0f231a888fe2f64e46b16429d3520c22a4187f0bd18c6a827a889572364bcb2aa652c13c8aac6354c51532729a8538c525c27a41a4e2189685c82f1391524196d2fe59d3d12714c4789e935314274678bd093a4a34641a7a222386678bd2c62989e91eb282243f9728fa860f20bd5a49390e0b910e1f4a4a5a1749c84383d10633c5493a49c07a5389d2f53516d11501910e4545485f2754b04e92eac84e87a12e2682745385352c5d0a91b41f47944450c88a2e0a5a825dcac95369c9c83fa4a2f444517236292624a0969152444a5825d4150d354f533)
(k 6 13 0x2b64b458ca715b0a725c25d1f1434e53d15228e20c29257c20d473144951f50c20c9caa69084d42d29e89ea62b186b29c57847a864ec14d1f52c0d1ab69e97f58ca59472661aca993906367d2f))))
(k 8 18 0x12311e2262b60a112c692f4888992728d8369722a41134ec4ed411aa1728e96e1022768d84d49ca365392723a5e9110d513b2dd2347c54c2953d35c0c28d9352be5785441428d89ca3e4c448c8f2f4888991aa538a928649c6ba6603f96b09917a53a2607f47c53889ade24ea2a9623e29d3b2664088f4542f42965e8a1a6a45496a2644427a9a92d14b13517a9296122a4b513047d6b0c61f44594b1134f46b17a35c9da4e1fc811aa678ac91b0a7454998a52224e44ec15448c89a722261ec8d9122263f8b929d350cf1c427241a8649c9d)))))
(br 141
(br 101
(br 138
(k 7 16 0x1550aaa9222e5a92d2728e8474498e2be88e939534146aa81ca725297912d0fa1ba2551d1491d413aa494a11d5256104e52f194a69491553165f93327a09a0b252c9d1441945294609513e269491e5110932220ea4757d1ba2653111d11d1d5512a425a2aaa48951ba2e62924992313f31e5184893255d4b1634bd1d0a9534525790a5a9217e2ac518a516aaa89f25688817aa489ea3ac599d2aa5e5611114c527)
(k 8 20 0xa489e8a18b3a729a84cc27aa18fe26654a3a2865e9790b3a669a96f48459c548474428fe2a4b694529a9985e82a4a7525350b493a1841aca74e45b44854329a9ea8e899312b62562d21fc750992a422c9f0d62562a426a5ec9d0ba1f40a829554be96d0a90f45f49ca860731d47916a9e8af83e8a71121944a8af89bad25f49d16a3f8498bea7a1263689c9132748e95299a2226a938458528750afa6a05494e4bc6ea6a2944ba8e25a2a46ea3ab38a695f2f226a2beac96f2f226649a8e358a3a8627250d3d44d510538aa8b52749a9214f517))
(br 97
(br 138
(k 7 13 0x9517d4bc164a316144c2622922aa889334ac832961491d44e89892a53852a3e28c475132a44c452498a7a4bc1fc448a74445351f07f29a8981e9465b8449390a911e44d1d11d16c2aa5e4549131fd7b29a11f2a4a514d2265b85394651551)
(k 8 23 0x548bc8892649a82544f49f90628d430ab4d49d13d26a12a27a9aab62dca744429225620c5ba22538b3a860538a52a42e94344412150d1123c9d51c29c750a754417c4f44747f2a40be97a6a31ea182fabe0fe50c28ebc8af8fa2844ad6707122c2a43a8a19322ce388ee9992628e26625e508af47413551c9788e1428e8ea25e41857a7a53a261514d4d703745ea261743989525e9a86d1215146853d2c25345289924a27a2663a8810755342744d47f2f45343093d13a8893f2be9c817c2584a95229a53a222f45a47525a9582749e85494d2869589928e8892d58c44428c9093526657d3917a22250c5b951175550a314e14e388518a50b72647f35d1f1810a74aca282bd2b14e998d72be54517))
(br 85
(br 138
(br 136
(k 7 14 0xb25f8a31062963991f1ba08f17c2e69b8e63464183ca5617e17d1f2a44dc548a318c2243741ad4b1fcaf05b17e274278a30a5b220fa3c85d57c6e8aa039aa64ac8e8d628c1d56302d20cb702693717e8e83494e17e4183993e0ba12f4ac8304c8be20cbf1642fc97a3e628292359732625148fa960bf24d5b1494dc5188325e37527)
(k 8 18 0x272a38b70912922645244c8a13142c94a292af8978995c42646452d2925484f4431a49388992f15314944c2789c8ba28cb724e45cbd09784e48997a28cb72dab892718a12f2f4a515217a8bac21ba5540942943aa9a9c8dc8f2314a48aa94d1a4d08aa9025e454aa227a98822e5e8795457d068d2f4f414cab95b2fc24caf824d492fcad8628c62a57314949c24c1fcbf24e358298932b62fc7709ea629983881fc711f4a30752be03b98aa49392fc8309c97e0c628d4913310628d3123c4e459c6445aa929e95f0b728c548518832b614c770a30a31dc0d43c8fe14a54a6249d3713d2a22649c816e3b8a34e44cca92c255c28c1acaf5246289b85ba5a584549a93324bd9559c59c54b3a2a22a4a144c151152d794b132c4949151152296a4b3e262e095f4ad1d))
(br 137
(br 98
(k 8 18 0x17f2d40f6bf959142b38b38b512cab9851574ac2a2a5a924cc4acc6a7a8e8d509c9021d44f5330922722d8890d51fc4b499a929a84ac4b53928e2845440f53928a3a8d54d44cad20b208951c1743ea729a8b3a764ac4f89581fc4b25a4d49c96f1595b57f2668e82e88f94aa98a99322664d4d50b48ea58c6851d4f52118d05656959ca496b25e274a68528458ba274a116a9c81f53509d4845b4a6aa64197d052c5358d2bc538da1f44e8a4afa5fc9a92f4ac5346445117d4ac5aa7a0390a24e88f89a4f4508b513d0f49f0adada6349e9a130a534c097d47511)
(br 143
(k 7 16 0xa381e9334f41d49d05d2446e8448fa27a1f46917a4b42242a49d16aac89694a264484a283f89d27c4d44f89d09f4f45505513e9384496e88888827a4e5dc4092f2a250c9d9212b229a12e29cbd10256451436a221423bb6e09d2a21423f8ea564549434cc16e3a92726449c2649704c9163f8888c3aba4b44454d0654d43d89297a3b8968534994445e93513c5912729a4d4968bd27d39)
(k 8 17 0x3a9422f2978bf13e25e2de55ca1008e2894b4d56711114b14b09911c511355bcacace3f8bf0564bd0da2fc2fd5f1fca151c2444bca117e5b94e0398fe508b52d22c82dca10444a10a3af2b692727457a7a25eb392612b4d47d15927249d4304b83e8710ea39a6a11d1063187750c2a824c7307313d24d35093174a184996a27c7f04723a5488e8dd17a494a69b518d23a2f46a94d36ab68126508578a914c751aa9a897a7a5453916715e2a44f89a9421f4a187f22425e3181cc475bc50d5f135544ab8284b4a6a3744acb086313e374733663f85196f0398ee1064f8c62723887a26a4b84f53507f444104a5023a725f850a3a354a927533)))
(br 136
(k 8 16 0x9a81593d0830324ac9d12e0832bc2f89f14323c2a87a14326a3749d0c639a660652fc2661e45f256cf84b2960f2b18af2a44d426a20c9d4cc478a92241532663a84b106296b18bc89d2922953d4d4a716327a0ea5f8b1ab65b92712b0a72ae0da55d5b16a5152f2864cc2d4a58398d612b1acaf28a09e9784e98d4d53d0538a39061069593a2bc3e810650985564aa94947450d3d4841265545907d1394f4af09627c0f422c7d13d274418e60830e6aa83f8af13a50a3a0fa5348e89aa729397e6285283e8b207d1654d16a0ae8a91b42e8b758c58c7d33e17e938ea0ba4f83998a26a514ad82fd5b5749d15503aaaa5c84f9422d45e59107f3421e57f09f2aa9b8c89395353d0932864cc4ccbf3751f)
(k 6 18 0x20cbf0732724c4a19672b22242fc9d12e2a5331431aa0bf4e44492b4d44f95947c17ea898a12b3144f91f1e41aa8f847cd52a6126629432c6a389594a2f424cb999328658d1d009f60d5951cd54cd2113345c5193d))))
(br 83
(k 8 15 0x22a524bd2b25342f5390da45c489111aa2662be5085089505a95f2dc8113a8a8b5a2e264888d54744fc4c9ae07a3545a84f89788154415ea392d4d42043a851d3d0792728e8afa5a28e27a6a0be5b84d45b27c6b1590af90223a3aa920e41d5390888922045a8851441d4244811e41cc3a9326288e83a97e12e3152f05d0d61e4355391124f8628da5089c839b3e0ba444c50e24b427c6294a2444ca3e8992605c8368d218a47c50a2249a262644f8dd13a354a9)
(br 107
(k 4 5 0x14511212d1fd210a54f41129b86b0a556d11)
(br 81
(k 7 16 0x9ca222a427d1f27a2244444445925e4ec5e96e20c445171225440991fc9f02643fa3e26a9e963164bf1352bc4d4911060630e259c9aa662a45ba3a0912dc8944c29a5f8791324c49c85f8b744454807622d372dc3b88f11d0bd9068b8791022648897e47c2645911323e4f8fe1312bc4884dcb71f42bcb523e23c8904985d4749c8489324e84dcb70831dc4791f2f515)
(k 8 24 0x1cc9398a13e3f89713211d1cc1cc9f13229a8a86289716a4ac4f8831fd5f0971324d48aa5e0fa1b45a921028a6aae97d18301f5fc88a3a14318c6a8dd29a4949689c95929a3751d25e23a5489ca6a135535a711d04fa861fc5485298a88abe9989a86291d4b49296109a98a6553902898a4743154d1ba88ab60091d44748114a26a2a45349a972294b4a66a881211d59514d44421583183294c54f447452d49454475710a391d50c3f8891164ac2255f153454939325789d06ea425c4409590994e44e43587707f27c45a228f89c87d05908b1d47f09aa724b48e95d0f202487a3aa92564574b48a209f14521314b88294c511d2dc990248793146eaa213257ca885c9394d42844c98a49c9d0afa3a544bca2a31a24e4449f09a8a5534b8a720fe22c9906e8791d49147cbf)))))))
(br 138
(br 137
(br 142
(k 8 15 0x14152cae8fe5b56125e5346282249da825342244f42ad7d23e08148d611574dd412dc504b08f2112b6813d55d412ac9798ac4852d61059d2d28e4f4504969560ea59ac214b1f5372dc52d6f05598b4f43094d315490dd2961662deb38c552452c4b8f21ba52cb095ea889992104b3145b8a50a22c29b8a10992746e95216e2641865b90216e5182d43faa2614a4828cb7584909560ea1f4a905d14b2644098a09692e55c908a152c524b50931fc59ca30a95849d05596758c28e9086296a1163f82d48b142346b3956a589096755cbd8c30a1152518cb4dc26e4f4c52c2534409414cd39)
(br 144
(k 5 15 0x715040be8fa4cb12132b18dd35208951cbd14713ea4aae4941f52b2c218a9c8a9)
(k 8 19 0x55a7216755c9693324e2d450a6e156349791332a6a489d8a4a8e2458b04b5714e4289a13121a4a489396ab78a4862d4951d611790dd4e416e9ca9a28e3c93324e29a48c4ea920a6a8ea48a312f5e55f2f42257d0bc8b35f49394920429231493862a5a0f2b084ac7d2841f545534be93225a49c0ab49c2f4a31964c84c95e2ce05549c1f58913731424e5596e4c8574be932624811ba0b7264bd09317a09a20462a5a374692442044b55707d52c895c4998b38348b0966048a4e248cf2be5343f8791f41a4c55242c84f9120931464584590652caf87b0a6a660faab8b70c524e968bc8b3b12979560fa6593224e24e3f95f2f56318905511259c9b9490ab58cb70b99d35848f8a98ab0cf82d2beb0a9205a4eb162e6a2a4e1122745e8dd6a42fa5149bb126285eaa2a389681c8a98529464c8a692d2bd4b04c8a35341f4bd1baab84e8bd26ea884084b4a55445e91f1c412d294af12e629334e541)))
(br 101
(br 147
(k 8 21 0x2648e8aa8ea28a22215524a4bcbb94f27a1c9a310a52d411ba4cb3226e4445e89f0c5a7a5d49794b2e66bc991522ccb695b09b97325e5149d89b95328a91a822a428a54a96aa89e8a594527a4799d1412cca3a422aa95b1204ea6624c8e87f0290ca1e52128e2444cc752b6282a593205352f5045553d2b6374991411e5895842aa4749595326e1e4a08a56255101fc892f48895d1ba4b5310b283f93107517aaaa822aaa69322aa8882229093d264ba87f07f4cc9f1114ac5542e6aaa822aa9592d262528a6952bc8218a396516128e535412aa9991d0ab4445dcaa92d54c27abba562c216131ec58934741268e9552568b92527628a2aa4c499a6e54d1152c514ab93d29a0b8a964758b0754f4295af0c8a3a9094558433d3748c27ca393b37549)
(k 6 15 0x4b8a34742428b97927252495813e88a2e1468e88884eca54ccab8a2a9a28c5551d48d890690eaa895204848893a2fc9e8791ba4b44fcbe8dd475230e628ca95b42a47f))
(br 97
(k 8 17 0x25c9952c51a3e15b26e2828fa6615b5059912b4845b93929214b1fd3b57c13225c53a9611e23e4ad4b12e4f490b124fc51a460a748c9593312145d7b08891f28a23e0a28891d4cd891115ec48452cad89ba568babe0de23e52a7614a0e6134978af0fa9b888a8a09ba661bc8323e13f474a7275232a40ba09993a54a221391ba5b8aa8b32751d090a6e2429594a9195f0feb6867c9fa3e28c47ca295727e95aa2023aad8fe4ad33292af96d2a20afa562a47f146978b72764e463)
(br 81
(k 7 22 0xb591149c8e93902a97e08b524bda3a5544f8832d64ecad845a6e2240d64c8892cc14e8e93b28a27c4c88309113e1ac419125b853a72022c8f2aa2fc9da4e1225385b912a4879272388539529189d94b1522f49cabe5443f8ab)
(br 89
(k 8 23 0xfa2bc4e852533222264c512b2223984cc974ec5ea2e22c0584a3a82a496b24ab994f256998a3a224bc5253114114f47495899a229085553312530e5cc6ea4250553095863d2b292a9945444488ad97a1568e94152c5e4b89494ed2727228a1674e46e8bd0a94444448e8a929c92a668f855d1d544242a991f28a5b84c8438e624c12e1cc3b0d488e35a4e0591cc5b04989d122374990a921c5e91609da825b4991022765e9391542441d48111e5146e8548811f429cbd8912f41ac9092e1261114bc9e92117e4c8a9276225272dc5b4204484992225545fd4914952cad85515228444a4e578174a284891e4c8458b88e64e89c82c89122c22c9da4e1162d85848725c810a2845a664c89753410e4097d2bc1612bc8108f22c2824c93a5f51d31523)
(k 6 17 0x1572668b820caf54c2caaba62132524cf0a918a4bc1fc8f14e47c4589716e8884cd490475490f256c475374448b888a4a51c1ad5115b4c54b11d20c1c51f49c55c8e85e45492511d5249ba968897d25e90939))))))
(br 137
(br 153
(br 142
(k 8 24 0x50c1fc634c894b30a9a8b52829c98b05d5f4a882e87f0a417e509521392fa2cb321242f48914125a4c93a126628388b794b1fc1dc4493d2a457859ca929c0fe6594b2566788898a9b81d4a586914318a4c8e6584132399616642f43147514b13a4b49925c505b91516a433c6e82222c83f8ee28c9a9a131a544348e61e44483982a83da8ea192b33d931355bc1dc538cf2223149756453cb595709919e0ee2bea589f2de3f844a6aa1852ccf314b0aba18a4f44489d2a43144444dcc519e26ea187936ab68a5b3a2e69a850a7a61450d5d0af69cba9990a15842a5cd09918a2a5b913d2865a8314595046ea72558b3859ccf141342498e65bc32d731862869c85292e09304c8b255a86318a71430a71fc3a8d614328ea58398d613a52d6f0b513a4b89ea721d4710950ea5485789f2ccb9)
(br 149
(k 6 16 0x16d2ac9ea2255ca795f28e628b90cf25a6a86a9391c4564295371aa292a39522b2a885751124a6b4a399d27a2f5270af9251fd7d)
(k 8 18 0x1322941d511574314931172225488882a89f49cb598904f98924e2a851ae6398910830b7b4262c2953730aa196157429c2945327a44427d5725cab025da71595aca09562b2ab91615614a6783f8551524c8d097a658634bd0bd0ac97a3f87513250464c7d5f488832cb58bd1529b95724a24a0ab1fd435f45656f052ab25c9611692ae62ca5a22ae8448ab0aa2762242e4a92d24e8b59611f4224bd4d46ea8e0a58722f4508529435649d11213a4c83324c82baa1a6e2f49a94a4ea825e42daa08b32764d4c50daa822ba2f56f3324ed8916d0cf1b9143584ab1729a8dd0dc8725e85055d62419d5845c8dd17a9a989296a381ed612de2e53b16d2ba5a46ea4a18a6d4d39ad33a4c8ea4f42965a56f014a5598a5dd370cf3224e9351595056d1721f430633c4715e2ad5d1ba4f5114e409f1ccab09f1fc2f48b2f652cd5)))
(br 143
(k 6 13 0x11113224427250d411474454b0bd1324f89a8a513909c93227d410d2272528a393535666cb1a7a2ee5e95608b24c599391aca584e82fec594b574a2a8e16f5753944527)
(br 103
(k 8 19 0x151055b264e44756f50c48c5442da96951282a1937474bc8bba724ac50c9c8a32569e83f86b51d4b0274a358cb4851ab22e41aa51a729a8a28a73142de628b682f29a93950ca99611354f55d18d1592224d44889a89e1355d027a229e92d19b18950c9ca3ab789691d25cab09109330a8e9792ba2f49e86a85ac5f2ad4752c2aca89394ac4f4474354a352c4192b5ec1aca59865788886d11127445d5127a1ac2954b0ab141574275351414f54714727a32d2b0cb2f527)
(k 8 16 0xfe2ae2fc4ad5f166a584e9451390142bb92313c97474a3a9e14e5445b97e27c29c2fca1895ad229d4b1fd3d06b08e952354b31225789b93507f4ac5a8a12722865ea4e14a156a3911091091264a788e85f25c0bf1114f48b2be1ac9596f2ac538fea585585494a0b54f5111535644d4d525a1372bea385a93d2ad1d1471aa5995e09e9564e49928a5b4889372de4d52714311d2bc52d4124e4d551314156b182944c8a113c398971528e86917a4e4a3))))
(k 8 23 0xb18d70d729c275431123149c91d054a8e50c5b96506295e18a3991d14e18a29c972ac3fa561261aa599432a616635d3313316e22d3f0fe8f92719e28c9e8548928559251524e8d7173524a1a4e24e6288ea9626a5387b0d747c2cc52c0d6374ab11e4ea4e09d49c3f8dd47c23e2e52708ea66067a4eb4a96274d198d17f47c6e9564986e96e15f47ca715305787f19e51c47a4e20cc68a72ac8f98a0a92ad3d4ac354a34442cc2a54718a4f42bc5394316e2744749f8474a91aa9985493a0c6a183696e27a2741b91cc9954c6a98a59a2224e52c9a99e91816688a662446b91d45c1ae9984cd112a29582ca7a29c6791d14323a8b82564e9172868887517a4d467a466193b04d4cf14b25616952c8e89f27299867a8e12519e5d49d23adc8495334d46ea4e15213e8b9354f51114e544cb)))))
(br 135
(br 87
(br 97
(br 137
(k 7 15 0x28a1fc9792b12b1621323d92f2149d09c87b2864e8ae22c26645499194264a29511254548107f0528991234ad151ac3d8628a65b8978af862a725b8a5a8622aa8a1a1434e4ab07b0c60a718d4b0a71568a88b28c29c162315351354cc4e49aa7ab491d09d3751b)
(br 149
(k 8 21 0x2c4851651322864bd412464452113126a5052d1214e423c46c485113143d89927413ab28b2a726785388888891e11126aaea864e8c51355442744e5352628d862931514236538b32a44945744aa224c88d8b4a6250c67a5a99824a4bc891021e46490a2a4999390429624d4408bd46c46c7b050d39274978b726450c19ca893a514919212724781acb711b2464bc8f31410a359332cc1fc4e48533c26a4849d1391fc5b89c98a2ac20c589522fa67a2225a16945c7f07f4bc46ca90853024c4aea6a08f4bcc5121444a74f42ac6286491e5443068896e57c19c2647d2f214e54888a7211e314a897a15264a5e26221a628a917d444a4a2e2be2a2478b749515)
(k 8 26 0x4d454c14acb82acb10ab45c4b8588c62363149c9511832757b23c0ed6b099a2ea5849447a663d822e9092d18a448d6b4858847a2e988178928f646d3f08f0d66e8888a492565ccf50c8a8a388a88b2f62dca391e91823d530c522c4705ec7b11146c5ec3f91e11ca5a864557f01ec04e588fe4cc4b07b2668b88d8850ac1c4a28d60dd27463156a18968aca4213d1c4918dd274a8a6a11b2462944b0d622cc559c2424196b2ce4bc438cf2961ac53091a6a156628be22e5ec1523d89c8a92d61524954b4cc17a3f854ba657c3a654a6a21a388633760bd4d44449a92d4f4bd8a4abe0c62c45eaa214b2a497a2ec58214954cc4b4346319175444fd5f16227a5184ea6612a548468d84cd252a64e4888631ac07923c4d48546c999730d616cc559ca7067497a6648c9093a26a6781e4a924a57ca89391324bc14519e4ea4aa1a961524582149994928622d11314b3)))
(br 89
(br 149
(k 7 17 0x19e10a54ca29432ca9c9271524c845c99454a88324a929c9982b6a08bd2662949d03193a9a89b02b054c9aaa2286a090205f26cb91355f48509b1ec2649d33c042a2e6488f26d1549425e5c4ad9271364e8a58d589d0fa4da2a29c5484f49c99e60c938a72665ca222a622215245c8893925a5391e44cc50565354cc888a924218a4d45b52f544d5)
(br 137
(k 8 16 0x2461528ea7a1432664e850c998c6ad9462b6a388b0a18a306309924e2946b4f49d0a593a9aa4a26c28c1924cc968bd4e42751d24e484a095f265150631362966493509b0359021020064e87d26c52ca197a49d4109c92152c869614d45284ea3a518a084549b2969c87b28e15926d251154749933c2a26784cc9d09d49c5485199ead85457f62c5388b09b067a82454538a956c0a32b61f49b33cc921449c29c9aa7a26c26ccf5ed2f0a5a4250cbd9aa0a9354c5)
(br 153
(k 7 19 0x529522f44c8cf0a919d08f0cf18d2f12f2a423c875ec518f612f62d2700f64e9523c83191d28c4383183dace0ec4392711212d43116ad84c8d509793d14aada4e1169a8d61674bcad8d531433c14323c17a4e89128c6aa6a2a8b9a2a0f63544c80855143c8d550d670764bc2f99e1aa2646784e8ea2d84d56721c56c97a2a04d1aa4e8c910e17ca89351ac4bca294e3180b64e8f22e4528a190e0da6a8892a42b6888d53154b)
(k 8 17 0xb68a911253c1ec4d93a1522862645493a22a9388aa8ead85481eca58a927493a7ad59350b891e354c50a7a4e56c286a58316a19272755b0a922d3d08f09a62b061322969288e9150fa2e4494bd21a27a2b24456d2fe0be8a859d4b4942e42e89d56c172888f2429362b6338272445675b42424449b04eab6a598315b136bc81ac6308128a4449b4f54310651809ab69493564e4419469a8c5165354cf022c4291e628d513228c1452644e88522e3c8d507521c7b07b1aa9a81891d49925e21ca90a9214358a356ca7))))
(br 85
(br 137
(k 7 16 0xd551c9e9512b625cc50b52dc518990bd1ec314891271460a32ce4ac9393a5a8b94cc1cc4489d1522d44b96224207d4e44e8a525ea091d0a526a2648e8358388a6398b587f02f0a631aba272978cba9649ca306309d2643a8f60e64b44b43d18a6a99e1412725b8b0a3a59c2f8b1099050a822d45b8d62f5250939622dc1c4a34bd15)
(k 8 23 0x2d47b10608351c5493111e5749e8a31361364484792e588418448e217c2989b3144b44e84798a9981acc535c1fcad8c516e27467867867ac607a62862952152588c1b2627a58d2720c274678c510c564888478cf58c5303f93618a418e62a213116ab293d2da628a53262822c49e87f0c54d488ad21515a49e93a18b17d4f5111aa67a8613914916b26c2a48f58d110832f44bca4a2e8a85e8478444431aa4d5392921e4c50b518c27a448e622a56c7515208f1366284c91222a9e8361831832dc5e88f4542f0ad91206356ca498a1cc9aba6083132c189b1aa4e8ad84bd5b2a28a9620a94545b8c50b156c5708316e0c6479430e63f8a18d533d530970988d52c46b04323c6b8531111aa1aa4445c8874e43f89111e41824a6a87b1124e8e616235c6a9392a4292389312b62364e483131354c502655311e57c9ea225acbe9312722f5154cd2b))
(br 81
(br 137
(k 8 18 0x5e849d3d136ad89e810c5aa7a515412c42642645a962448af93529c2c5211331124d45282d4429122f4b1544294544bd0a996e14216b5445b94f4b52519749c99856c631615acb3a5ea0831864ada49d2305bac28ea2a24e52c098a714159c1ac204538d54e4284590978d60d65885d23a2f46a8f2296648428a60a61d8c60b0a962c2ad92f14325ea28c612d4bc8a93915b48c9094b26aa98a283b0fe2ce03a4eab69293612f13629c631ec12d22a10216d2504087697936a987124e63d6b07129613859d5b2464d49385b27ccf)
(k 7 18 0x15f08945c318bd09a91729c358324544649351ec4c94e2dc1ed4346c23ca50a723644853a9e2861362194f14a236478a894e588589ae9e82dd6d45412d10a0794e456d2d2048ba860635b404d4e43c87122e318a49214fd43274286ada1a4d91518b24a2b64549293922e444509735b46a94e6785394906a85897a264a710623c17a2c48311723d4346c8a92729e35d33))
(k 8 19 0x31a8e27251c54d2f23a504b09212be8a93250c5041cc2e4850850c61324a93d17a408908ba28a3d8a1494868508a087d25a4548e9321323d85716713d2645e8792e49781cd4723a4550d4e42640f24ca86272868630f63899e2740f292962314434ad91d0da2f4a28a2a4628a43415f54c8908930a5e8735042051d15112f54c9292b1530d643495a722a6a49928a85a844a2a2bead8992c4b70319232ce2f5470994c49082d50d2aa132588950b14c46b88529c4f45a4548c628e918648b129c570b109916206329cb6ab64d444a463584c4c908896a132549212c429d5b0991ec42af21060f63988516227aa18fe162162358750fe51c23c8910aa885444d0fe28e4185f0ab9922dd5b17a076478a731416e9a85b8a38bd29d5b162375131231230972f48f0ac8ba45c7b15529c428c52751b)))))
(br 101
(br 103
(br 147
(k 7 16 0x518950be2244884891612a0792cc5f1124e8b90732ac1cc2592e0c623415c3e8888d628648ca08ce13a5990d28c2f82cc5f02fa929189d9464589e9131cc28c5289112a2245c85e09e4ac518731164b818ca29462acbd92b09d22c7165c44c868fe13a1395142e68b863584868b328c3f8529724ac47)
(br 161
(k 8 16 0x1d99222213b514c91451fc2c8e60e62b8868921944bc898494732348111225e12e8893f12f25a484898a2a22475611412a223a9ca1a13d1c517276224a30632720c68993b055112524488fe1e418c2e8b10518e22247f28a254204791cc1cc770f64e80d63d91a0cc32473151154205412220821ac712e40ee4683e88d1130e63b890a5652846872154282ac8fe2564c49292d2040e63f8a5839256469621211cc1dc4e8fe4e51116314144c4c4968e60dc4b4224b151c2c51723a1221e45d11a073275112723195621a17a4684f09ca822728884e4632f42a93a294b3)
(k 8 14 0x14ab294927a3242e51d28a4b48688503911248c648398ae05e325750792f4998868b94753905585888d4cc73059c472763f97f28c9583312b18c28e59c8ea4224251cba8a391d12d505611fd130a5992244a70ab0f2324528a306b4bcb357c2264b8a297a1728e85d0bd274588a290d05d254a315909d2c4ab092889a66a389da5a3125f45ea424ac25c2154512d58425cb90a32ad2f0a58732929d9a32ce5cc4c5332568b84e8b08d23242cc4b9724e44e50d4748d11d2824348b9672ae2769c8455674bc485551134ac555331c551)))
(br 138
(k 8 15 0x4ac710bd4e42f54916115618d1d11d1a45045d1492c44eca299229611d52c52d6313f45cb68a595639810a9093d27239a7623a2f4a4a2614a28a11e6482b94a56c8991d0c95e5512225188b8c948c9b0a290d3243744cc2ac674449f95125a434b10369923d83e90d12d22445d612942951d2a42ac998919335bc48cb28bd24aa48a08d225a548c4a3a13a4ccb892b22e888b79311122cc23cbd21a6484485848f0711124e93b524544c921a5285e8444ab2c24e8c95e5270318c92261ac5893f52c312a4853a724fd3b0899524fc3593918b52d8306b04f23c9d912156ad888a561450512764791628adb92b25a4fc5050d047912c18bd48cb7)
(br 88
(k 8 22 0xa512b24e08d5d5174c457452898abe8885e93149428c538a94fca29231231430156c4b024488b992ba95f0c2112cc88ba8a10a324a916f564324ac975575310a0a2e5c54913328629291a4a1122ba225311ba29417d231452be8ba220352ea1c4c914a2a44c55927e86a7a15208948cb28a50d25d5891ba5043c94948418c59455c59d631575cd750bd4ec282a1a5a1435d533167515310538ee2764589093b14159d312b65284ed3114abb829d5f15f4cd3f14144c6e828898898ae2262c189ea8244411eaba4e458a197a91a8e25a28a4cc86a7e2ce2de8b8b0a764fc5dcada362b2525210a393b5650d2940e62f846c895f455c5587321a225590892f4ca82f48959425a2a4aca7645c8694a9888994337551)
(br 83
(k 8 19 0xb30c61215cd3b2d614b4849696721ab191b11d53c46d5b08507a2924b85b936918528918c91ac238b323a8988b8ada5a1610e219292892a3a4b89da7217a45885234564b68b7a96192b08851fc58d114cc1464691107918c23c3191b21a64888a2e5482629993f564224730890e64fd732720d22f444946374224b32261669189c8449132465e91105d29458c8996e2722244ccab222bc8519132724685e14a23c23d672b60ab12cb352447466d490894e44c56f0f42b25e98d1e40829c85ba220f23d95222e2e62be16128a8baa22f4a316e9884c5174cc27662c2f89b45c28a9897aad82a47321a2882a29d92b0a362531181684632260a323444d0d2cc2a45b886a9626d233253d)
(k 8 19 0x9d8166ad9020e28895626c3189182aa221cc4d83b94a44c8d0a50ab4441cc8d12a504510b3044939226434968e211ca50ab4442045d1241cc5285208925e9c892889524bd08911a2ac6eaf224a29446891ade2369c84da22375590449390dd23c9d959294888631022b65589f8fe0a319c3989f8fe5e87208628cbb91304b91a5993b0b3146ad845c8d48c0a24b8b31363d9720c21469c83f97a2ac939411e454451c28c8b8735642cc25cae927272ad902272a085d2464fd1d0ab24e11a598afaee4fc91a220ab1594748885d2349695d0389562ce4ac3894157c5851725aa8892a4e1854bc472941fcbe844a3a23a9c9412f533)))))
(br 89
(k 8 17 0x1364ac2969592529c8f8558a5a4e1564544ea5e4ad33029c95a4a48c8f91a26c5484bd27152448c521411a1364792b494558c550c4cc2751f04f4bc8a86b19e29c548f614e2342348b08b56c3585395609d19e19d333123d82660ee4693a3d85588d2a64e4890cf2154313308722c358ab3142b68b93611e0f62acad847a664e82ac7b4546788515349c54857c8d29c62a56888538c52669d84e4ac99e18c44a2606948c998939021ec54c54844c9b47ca511a23e868a0846a7627a919170afab68e91112345445c27d3b4cc1e44f8c60614e42c891859494514792f49d14b13302744488748d4b26628a3d8358c94354318c4cc8b1234ec21a9c94b1164bc1bc8124a2748d33c0e623cc903485449c89711e2152f4cc919112045450d11d2748d29ca3)
(br 103
(k 7 18 0x6b03927628427c25cab1c41fc4848e8b38ab1fd43050c8e8fe23a7648c09c27a5e10225a97939246474648c63588694e1560c95b46b0f629c544a4a5e02f2ac2ac6b08e27453a3a46850c6b49c50c97810c810338e227ca50aa28211ab58e6358b3a3a2752544c6b94614e458524c50fe50d2b)
(br 85
(k 8 18 0x9c82f4634bc2dc454448a622a09b454730988e68f8a5172292a988ab26312adac6888455112a2928548454978a90a9565631112dc9293918c455932ee2948f0b1222a185b85ba860318e2b192e0c62862728fab63d8b391f1cc524628a724a478a18a1a7a5282dd5b54c1521622a49727231aee8d850cad8b10a61ad1f08935ca308f9461272a60f68dab635d110d723cbb89d91f2922c4a192718a23628628a8dabe49c62a22495311251115244f5312722f5154cc1e49c95914a14a53822ca547c0ba3f89512e234454a503887f2048a84d0d625e2248d8d21165e8270ba3b84082a843855474454bd1dc0d63f94a14a4693a06b224525152c445450d1d14ca30ac88ea8ead85393914124214a9c9128f84592e06b25a448a717a23a8fa2a11a25cc52dd13)
(br 81
(k 8 19 0xb14ec5043d86314123a4481ac55d3b294978972c51308fa1a2222768fa364d8a493b23e91857c4347f10d2251313b53c4ed1f45444cbd10d026d17544b680c664ada91a7a2365b95f026d2f22e48d3d2f45b42a4c921c08954426c25ab654c8893f08b95291a3612f544bd0a94544396227aa789ea7618f2462c4af8ab92527244a7a2465e859d5b25cc998512f2722dc1ac4e50d28a648649521392751d455130afa26058a424c48aa762b2a087a44491a3e5385644fcb154447c5896e292494ac94a6b862c1ecb6a4668ccb846d675cca727601fcb694e1ac3b89d2ee8ba362a25e93b56c2a54f0d747c11a9da2616746c8b92f2824455f24e50d33)
(k 7 18 0x398c911a2948e99508f8e6a985048e98a47c5284594e2c4294ab92f57d0d08923e5e96e21c0ad94e0a24495128eb88a98512763251f11f28e05e4babe0a7254bd2dc2be888958a70ba234b72144447f13a2464c4959112b623a539173151b018c7312e538b19232261fc5288d13a0a71741a4952f413f1cc9184a8c61aca727c2f45b9432261e4359128d8f6053224224630e61623f8a7089314d71231ba314458d723e2748f)))))))
(br 101
(br 147
(br 100
(k 7 17 0x4a454c588db0b133c9e93f5541b42ca8a25298828d2f13f2c44c44c52f1fc1fc3888e44d1b0678e628a328892cc13b1fca995b2660ca4c4cf27ea593d2269b84a8a30b9ade2cc4953324636a0baa8a364c4a2a7a4b46ac4dc9493b2f645ca495362c4b59707f0f245c1b52d0e2678494a992962d471630a346c9494147461d3352c544a997b2ba0dab88aaa8223a8896d1414f4929314bc8f0b10d22943c86d33a6250d)
(br 88
(k 7 18 0x11e2a63168d89d06aa484484794a358690b213f64491815a9648489a52292362948948c23e8678ab1e423c6d8410ae4cd691490ab06922c2f8fa374a919c02b4a45f93f62cd08794354726212155423d172622ba5349ba224352b)
(br 94
(k 7 13 0x18919c19c6351cb894d0791a451c5a54d4acbc86784107f4cc6d9220c61c40fec494d1cc918b347444c4949b089936a687931a236a5846c6b14b23c7104919e2e29285a33e0a50a591e67892c583c96631634ac2a4844d4908948c8e89d133031b16a592316144c18cb351d29)
(k 8 23 0xb094f2b64cc8b91b4a49882cc52c4387294a922e96933a2a444971131117179094a964ed8b2aa14a2ac9f8b746d490b211e448a94742949488a0b0a3a4f5492d24c5710896744902ad4919e2251d1474a45b90d1c43745242528d84a54958459a960b74a52f18913351c51c6726e2ae9d93f2d690a3a4ac6914b13d1a46f42948e93f09faba48ac2a48529121e42248ead614a2259d0a54bd41141122428a08b8947525250998d21044a42ea3a0d24a547094a264f41a51d5245542451d3022e2b48795045242ad134ad4d11b1232660a21a49998b292a58908875546d8a317e3381f4438891492ac52ccf1441ac9092f11221c691492dc2248daf28e85b92111d23626e2a69594752c6712112c6252f29511))))
(br 91
(k 7 15 0x6723a12219c1f513624a78898d64bc51d2b088a4626e8eaba0d623cc92620d648c2ac86a5e23c970a49472761cc3f92f06d3254b5bc23a91a7e0a52fc07123cc92c4324959121121224792a122162259394bc2443392b25e17e1ac958e612219aa60da24458c670358d28e84f4b13242c43392b54c0fe5888b12ec18488952ac93012c458fa9786b1924343388697e5251306b067444648b10674a42fd4948d1b)
(br 168
(br 141
(k 8 16 0xa914d0e223c448a53244e842847a3a4bc45c89847a3aa687924c0d24992d13a948398a5174174338a48694a41c5171494acb10952de1a48e8479492c49785d18c0a31c458a5e12247956112294588ab09d2fc2fd1314e45c324a32f432428c4a9121922e815c3f05a348b78c61469484a97a2fa18c9c9710f20a52f51d27414a39864a5212a2fd1d25e49847956067292a38968a48ba4fcc92c49b06906312b174348a486324419c5fa3a5e84a86924c18c3783886b12e2f46912617c1b0731921a417a8e93b28c245530fc0ba8e849a925589d85d02e99244caa90d51c958412c47f)
(k 7 16 0x9352c5e95b1661611554a49b90d11d5254b0a4a96b79468b83254b12251d530fe36c4bc678db86793929a19ea3835992a5848854a3a2c47f59c2a4a5af22ae5350d14b15659a2604592952c26c978c928c4a50d44c44c318cf19225c518fe2c228d372b626e28d531b64ed63039a2e24c518db0931fca9a7e08f19e1fc971624fd2b))
(br 84
(k 8 19 0x932a65143f99229496a92084b084933a2142245385192f10d3249323a9c8b109ca3a90828c2789524c9c87b15610d24d611122c5290970538339262c5230434ac3f84b8671565342fa26b183386213928c7901bd952fa648348c947460c7f1394ec4f41a51d2ac0931b4268693245f961156a6828c694a428ca50a312a4a48914925e063156a38ce374869628d81fc1a46e93121a588ce1129c82c9334ac2951d1714444e48e99214a48916c4824c89a525249c8db02fa2622ca787f2924fcc90972ac4bca493929423d110ae92f44c3f88f27e4452b11113306751cb10b1324b889495511e4349311325abc84991327a25658ad20a322649a7211e2fc5894a222b0828e588ce44cb385885e24423a4d9922fd4946d7b)
(k 7 18 0x25e17e5185882b8330f218d4917e276474a325e14625e18cc94448985291d222324a387f0f29c88e9632ad1b06492946d1703f92b22c8b8b78bf28d4b0b9a3660c6d9532c64ad3f08e92f1111fc4e5711115a4b0849547156534a984aa222fd4901b8e61fd2912917e8ba360a2a59261b60fe4989795609fa52a69712ca12916434a3a2383392b2c42522c9390fe648a48a4a560932951d27224422cc912e47862d294356d)))))
(br 109
(k 1 0 0x0)
(br 137
(br 91
(br 81
(k 7 16 0x26c2ce8d8d229446d3711b2ac2362e86923e25d63046c9359c19d492041f433aae8e84089d94a2363493e03fa368e97a21a5884d83995753c3785893e136b185054b47cc914b15708123a33859cbc92f316949923589b09c9291ac9ba3613929e3593e58caf1291921ad27)
(k 8 17 0x4e44e51b1c14a41f4358c95e4ce84b84743e9123984bab60d622497916b388da3e11230e9386495e46c9c9a10da868068c48921744889790a4e41242bc4f8e6434489926285f84586b13e47c7325e53821aa394119c1252c41851b1a49f2722444f42bca39492a2a688d94557c9684488b24a49d2f1275045045351b434c911b0c925e0d2a488da725842e9415351d04354d2bc9383487d1924b89386495e27c6b02fc57a9aa5834a4ec48588868d2b088696d204224225274bc1f4a4895b1615e1fd670950ba368a69472fa47449d6d0af59ca498a069534a146c2840daa6a365b5254a49302f8910498911f46286b1fc9c8b0a5e47d1b11b1272443b86b0c42444f11f12212c97853a364581c47f07d07d23e2f4928d21444091223a458c525c07229644922314af06909798a18a9c90224410d24c92a523f8a519cab))
(k 8 24 0x938c925217e4d81563d95214b524c524e14e294325492fa5845fca48bf4744e4bd1624d8174ab0558fe5288b17e21451c8e8ab24c2ac0ce5598a4081696212d24c3d84d94e648bd54414d2f42560eeb39568e88f9923d8bf054956458e2057af24d9af3160fa1262bc7b3145484d857864936958630fe1dc5e8b105094e4f8a959c5a45bca7136458549692ac09327c7b5ec184136b49563392709325a15e3687d14251d530ab28ea48b482a4b49562bc5e8c9162b388b35e62c710c51425fa528d852852936204b308d97d4744753b0ce284b4921282494b18b183f83f96746ca6a3a11d22425ab396b23e388930c64a53954410e8e85f94a2c49b0ab0931a4598a71625485888919e1672bc9793609205390233d671c46b09b47c5988da1a23e21c398b311b434a93245fc33d2f49ca3))
(br 141
(br 85
(k 8 21 0xb114e2544d895812c539294acb689118c4a8bd13649553094a560a754494a9a24e29d1112526c49c4d87f4749309b0888d626c1744da3a4983589529c0af4ac6b1ccb7017d2b0fa588954cc4bcb891d08f2543c89591d2a22dc929390b1444528478ba4987303ca56255334dc29c1624d88914e0ba5bac622229d5306b13647867c9f08f4cc5443595e15e5b8478a5ac62229983f96eaf8a98a995e26d2f4ac710bd0a71e429d3305d26622448a5e11213e5392a1ac7b05308f68c2c89f162518528a702bea4a5629cb09312c45285eafa4782052b12b1621c45d4a45184cc8f14611e4e44f451a924a45d0930e628c6b4740e23f83da6e0d64cc498be11d22c22e57d630ce49c2552f23a9585887927c5291e05d314a712728d1113303d8c65395312628d5b5cc0955a4588ce29ca38988588d22049f1220d62c4518815441b4959332f42f44eca3067444998c54e51f)
(br 81
(k 8 19 0x9782c44122213b1a46b2464a4a493e1272749c87f2fc17a2243f93b2949b01649497a48c8896d16e9c95e29c13b1fcafa6e11c3786b0690691122592f16f22e2249b15224c12c2f29c4f88f09b24e5445b95e03eabe5e92724624c14e2496e4442dc5d1610f624caf1360ce4e45b87f29445ca92fd1d060d315dc9c9452224bc9186b18b5fc57d7308f59c0ec53152254ad89b83d91221425e07615d1f2242244585d2bc3796e4d82b94925e06f0f62e69f9362f22f245d6728a3f93707123d5115111e56c1b55526243425c3f87316721ab788691ec4952044a2e4a41ad5b28a3884787b1623f95e13b5451f08f9361623f84d82d10d2c52f16752c4bc4d87f11e2c4a957c1fcb184ed5147c9b84b0448810fc9d88e8fe276978a923ed183f8e648cb729cc9)
(br 91
(k 7 16 0xe611f06323ea98ce0d24f82e844873256a990d324b104ed5125e4451f08b29c58c470fa4a84587323e3586489f09f2c4398661921ac4dc3195b2c49788608f0f62441bc8932413758cc91cc23c56d291291cc9c93ec183481ac58a56948892722448e818c6b32412c8e847c490988d21448919c54c2d9924a9261920d64a89ca5e27c56c15c18caf1ac324a707d2553d0cf93e4a4224c907d444b148c122538b10b124cbf)
(k 8 17 0xfa058a4a1922f9260f20765881f49309c730e20713242e8bea5e3191e1bc1440f2498631747b03c82c9622466491e0c92c43c8c61bc1263c8f60f20f249a3a2553704748b91124c7b162ad89e8a39622549197a054c5319c19c730f62921fc2b92224c8f12344422e4986727e129117144931ec5e88b474bf0730c603592f3242895e19c14492a52244930592943490a08f071524b10a90e2444a517a31403d1cc930b21ac548674740bc1e488926254358b12bc2f44a8b11fc9f05d25618c48c2beb38a91ccc905d0792bc93064c7b57c62a222bea984990a10a17e1c44a8e64345893e244a7))))
(k 8 21 0x2bca9814e5798a598959162664983f91f26c17d2711d0af09eabe2cc671520671669492e08f534296478ce4849b89d1662152703f8c51360e293956274bc88947c11e22c5397d15e664ab0ab1ec9ba3a9585988b15212b10a90a4e24e4d93e23e45c9499288847854462a5e59a7208f0d613c2e92127a5ad2714b55cb71272562dd3b05991e1568884e94518b14a2f44f4b32222229091e4dc50a4e4fc29a9594906b1c44f4c92525b53316e4e48fa4a1113244f92528c24c478890c611e27a6493f0fa5f44f89d23a62812e6289595e47847a4e978478578b9a4e2144bafe134ad96d1ba4d84b894ada9281662bc9d26c678630c48b3444bc89b2f61370cea496e10e1024ecb74e51d02751d26c5905991229c5895215e24a47c97af61361368f94f09b1cc948af2dc16e94ada1122dc478a510262438a7227223ca789b23e2cc4e5292222c4869526489383b8bf2dc9f28d23))))))))))
(br 111
(br 143
(br 106
(br 113
(k 5 7 0x4a85d8b335c1565d9720b335c5d8754c42ad270a4a9648c91)
(k 8 22 0x588aa94b15545c4d4a58910a5a622568e97e91aa219111d52d2322e0bf26291896a3a21d452e2d18ba8aa92313112d17e8e8912e551296b98d724e1552564c49a9730b91cd5127e5d4b39714ec2a29a89aa3a28e86ab260c47417e9aa464542ae8eab24349f8d72760b92fe2852327e4ed3154c4ed1924229654c9393b524232ac898a8a5345753b10e45c6b9274cc23a2964b51724e9593b025cb10970f28797213a5f85894e918d72cc055aa21565f8b128e5785f9224652324e21c6b92621e14326a49c90a5633cb1ad60b3474909191ae58d171432aaa385252b28a49c9895912633ca3a962a21ae4554913a2bc649711720d6286438b908c9564aa3a0b34756711d1512acb10951124ac588a2967525610b51269895914916a9aa7612b0c911d2bcbf05c96223535644a785e42e47d4d44d49530aac90d0cfaba2ac5e52b4c44c45753b256a585788b97e4751948cbb))
(br 103
(br 142
(br 137
(br 135
(k 8 22 0x2925dc266cd9370a893a9d8568325434ecc716309d5455326c31c288b7312318a98588b90ee2b24b41d8772dc638cd89e29c9b246398a88c762c2764d8b70c631cb196709b4dc5c85b0e62585155309c98e14e4eb1e4ed4b02a64b93b2e49b86d0fa4b43987912228c2e4b71524d85314e3d82f663a761ecac9832ce58ca59231ac4dca8811a4e8de31d9b17516c234650b8a76d58468c7b2e4dd4b05dc9d18e19d715ec5152d1711614ec5c5530d92749b8f22d4b312d27217754c26aa9ace16e9d94b2860876a4b398ea882eeb88ee28a3784aa6e14c638b388729254cc9274bb17726e12eb38a31762cc2344b87b0ae1a43993729ccb)
(br 100
(k 7 19 0x2b49712215a4d8bb2e4b98571670a28975244d92f4b4b993a13b5145c95348c2ec10e5d8a3136a898e17228a1592caa299d17248ca693f52c52d2d63c31c5325e09b2e4a287a16a48c7112315d3916529626cbe9792925ec4fd6726a888c884b9872c62c624cad2965354905c86518ea494b03e98e2749b1892ed671830a2a6a59434a922965aac227eb984d94d26a584b984fd6513b585452662e6b194b444a989a8c556537)
(k 8 18 0x6d45c8b70e60d663891896859d2d61cae9755e461d6124aa881765ba463785c92318e275590a997648c2e53b5cc2e49289d28aa58398b915a54c2ecc713a28acfa922c259ca4875276624aea6e3641e424c3b8f618e9183b8488af4dc3b0af26e2d8498d618e4dc4ea9605164412a9b83295abe8444652a25e89b8ad2344fc9ba966580e62e4bd32cba832d515940f4568b725462a5a2a609d1723d83d8da4b4538628969b83992213a31c5c88d5d4a59364b8a485d865b32222c58b32e421c2ba919722bc598599155843d84a92628d7d0a5972a985cae614654c598930bb172c78490696a4baa5a27622a3b89714e1aca598e1120f29684e89152c5485986905d0d2659723284b81a4bb48c2ec4b85da464a8e60fa1bc24cbb0bb16c292254651763d81b92231c1964a9591764e4730b352c3520f5494ec12a3d8b311a29cb94dcb5)))
(br 113
(br 140
(k 6 12 0x750c794712e4b56552c52ca892a04eaca1f46561421c9789fa86aa82e42ea9399f17d4b0e62ac3d8af2d455425ea892631ea593728e59c555110b549d3b05bb1e32c5592f2964ed33)
(k 8 15 0x12512a1d449c672ce25c1b44442586f15c0da5196e08d15c5309107b28c4713f143564b39391594cca5857a764ba6e162356558658c195613652cad0971563392a296b2a5a15628e4b82ce369562ce12e519962f632cb11634bd3704d8a99969697b0ab58c4891566c4453b14718e1e42ad3718329e4b8558cb2454b17aaa860c7d12a2765895908d12625c4a9962c63d89103dac6978118912f60dca194f0b88fa14657a761831f497858956244ac8be13b2547303789328c28c5d0971ac3a89104892e51c9532d55025d7532c4e8b31565c84889519660c0282446b196c58b88951462ac4f025d492446909d2e424cc184989732c2d83592f12a2dc9107d194390772f54b14b13a0fa568cc9560ce5787b0658fa1cc9786b0d22bc594b4b5))
(br 101
(br 88
(k 8 22 0xaca961a43996a2a2a297d1591522bca2aaa1332d4a193b4dc14723c519371f44586914e91814726a5a93115a9c9552a64e9451121a4398468de3648705526c26c26c8d09216a4ea1e12a26a2ee1162752325a9c8d9234579721371cc2aa514518b51161cc8d0de438690269165c89ba1e2bd1908a91e0c390ea386d0fa11654c51c9b0a62a93a1465680f48f2d4274a395d13f56456a6e464c90b51520e60e645c950f65788f0af2742b49b03e95e22e3d88e22a3064a88d1121923d8a1aaea388c91149c1923e84f19c2244d97229cab)
(br 81
(k 7 16 0x14b0e62c252ca28974b491846a1e097119155452a611e6490f1164886494e2c60ca9683b0d21cc0e6488652ce9f88b4dc2b829c3287d2449d0b52bc0be4889b90f03106f154911a42592722211a1f45d0911cc1f44495e07a2b8c92ac0de5d8a715e3244e93613a2b413aaa94b2b24b44791a25c398594ae95951425c730bd23d191192d487)
(br 74
(k 8 19 0x4e84b97226a60c469634dc2c29297d2aa5a812e45a465f52d08b056afa4b8b504ba8a3a9514642342bc69133246aa8b50696149a854c574941d5272ac0cc918ab30609e99a1e3165249f9272a62a69b82465c89f956ae9372a6be9171835ecab8a98a9a4e22c54c49b1e306a18a8a660e28b8c4898aa691ac213616a1164b90e0ea2744d94e15656488a4e232555510a7246d384da2eb8a960ab4cc888558c61cc2d4a9888a669b84e4a5ac63785a9512342229b95525c26299a5a1272ac5d89711687ace10f564a78c5aa23629993b1550aea322e8aa82e86928a4b4a795d2b28ca86be94726a286b085492614b179465334444fcb393b4c41994c4a9091152c48888732e496898ab2235630b954d75)
(k 8 19 0xb52664e4888c90a2a8615a12e4e8b946427424a4e86a1f4364550ea0ae5685c85caa65a8a715323d235642b4234ab05f1d45383a86512e22d6106328624e598a71265a8bd91709714ec58d2166d382ecba8bd24448c7d14758c1f52d5141222ac4b97255c5389d8ea0b92343a8655157d0a70972e42ec8889315a2ce292a299228a194b91454649d0138c60d25c96a438494b926c0f6438358971160f64e8650eac18a70930d62d4a98b311625cbd0b52322a83a81949d21c910871a43e89b23c05b2d4ab1161563e84d81389b5f4498a721c2d5531742e4584a28a71361bc8707b1125589ea5937))))
(br 145
(br 93
(k 8 18 0x10e3b91a17c494b50ab8ad13a244871322bcb90b93241ac2444718e558a99632e61ad910af4dc5c469ca2b462ac4882757111658c1dc912e451cab89d1c461d9124a10ea9a9616a49455c63846a4a4a84397a22c23424445aba58ca9a9610ec893723c5982dc7708d21c1dc8a9920ee5a85c95617a07316308d5717aac91523c0e64948d0952e4378b5156358ab8439392324a8b92c6a589b8b92cc2ac358870ee5796205f64454c711660b35653728c1ac11a2a456953286438af2e44e83596a2dc2bd3718e26e31cb306b2ad2f)
(br 85
(k 8 18 0x1661f43586c98b0fa16e16e324599229783eb6616e55d9f0b51660d65b8c752c31c5b92a18e07a5b8c928c4dc1ad572c4244d1824c91162c5888b0625a3584884594e4952f1a45f0b18914dca38c714e1224e99f12c52c2cc519222c417cc74ec254c89150d60790950b52dc9131628e55cb117c16a488d6ac9250c716e14ca30b529c7303b2f624422cb19621832558b0b517458c5658335a67cc88d617b26e554a38a72d4229150ca254790b194e51c4b95752c02355c5694714e2dccf8be28e338974bc25e3e8ac8f215a5889628e29d3b2e412a1f46b15754c4e42ba55c5b8d613d590b76449baf60a31b52ae35af613c459534bc54c230b986b55c27e35a8e173574a9a6ed18bd82192ea18548a312e24c0b715c6b0b717b1ac3d12e09e3392a08909e24c6b2d44e8a613960ca18974ecaf)
(k 7 18 0x13a2c25146382a26494e4dc4e88f18e458bf82f9163e86495e0af5146b28c25c8a88d2e421d9b1311cc0beab86b32e2dc638ab83c8b123253c8b2e49b87315e59831cb332e594a29872fe584a98a30544a351421cc726e22a5cb16166cd808f18e51b16a58b35ec25caf0e62d8a59370929912aa4448ca8a28ab08b718e2ba9b9461221f43592a0732325454513a31c4a93724d3b)))
(br 93
(k 8 17 0x1734b49893905baa62ee4ea1e152328275510468692963b96a5c8a9a6e15317c979172ac4bd1109b89b92a468b91371942350f1568c81dcb906624c298ab14624a478478e24bc9b9923224448c831c4657317ca192a22a17cb11471ac24c99a960c713aa584eb225cc2ccb91995d4588a90c71728c85c855111275372d41722ad552e64dc445190ab2dd2f0378952928c8d789152c1bc2454b2e45f49ca4a143594b98b52ba9b83985d16e24c29956468524a19552e69796106b544296a486b286438a89624e48c8a4ace04d93a2788f2a631ca33242644c49523254c2324e473172322998c89660faa996228ea594943d3b)
(k 7 22 0x54d4b0b92c411752ca28b914b5ec9d85384e9362e50f1191622d8a5a5a194564b52cc648970b711526a09b24ea584ea224d41d49aab23c8489352222e44f2cc579569982962322e44d956be94518e54c969664dd2f02aca5898aaa5cc8c8a9a1e2c42964e88c8f23145645c8a92224e4b514b43c234629622bd7d0c50ca0f24e88d1592d457a6e59a6622c5d1191ac2dc8712a28a09b2968c90f16a3244ba662aca3))))))
(br 136
(br 137
(k 7 18 0x18b1761d4348c713b0aa30e2e44a8a692e16a979454e42d47914512c2ca6e5c416a4bc2d4b11729c8590b513932c6748c3285a4a68b4b028697d2922c2a585953d13b165434588578f612e4d97d09b5cc5e82bd6919413a3da96c883f0c513a53a8a13610e4e98e09709752cbe9962149a83b87b2ecb907b025caf1f4cb0af24c5345797652c32cb914d2960de0fc322868f6a286294e2ec9b4dcc9)
(k 8 22 0x13639813a9993649c58caf3242d82665896543c465370ca2bcb303b89390e9989d90f2cc498a31372bcb512e08b8e618c3382f95e23cbb1365584d843812a5c93728a318ab27e1924dac6a585302ac9b58c4389716a46473064946578b292622e2bc9397716259825414e279368791702ba5647b28a53cb2876bd8c91464fcb392e2ec25c1d44a95e21e5c8b517612e64a6e21c2c4b28588b95d54b4cccb01162f89d624ab03258b05f2fa25d7b0534ecab0732ae9f89d26e22c3b96229c2745a83a92a2c69e9960b293d51429cb1324a316621a196b28b3176a784dd7b06b22c3b8b32b69782f8cb16628c5da621472ac2ac8b08aa7a13a589921643244a89d16a52c9e97616a2ad2f09ca5e2c4429452cc1962ac59aba879729184ec9994b1d4438b911919ce3))
(br 139
(br 137
(k 8 19 0x48c732cc488630ce17c48c0652452328c5c8d60992445d8ee0a348c48cb32e6244b7035a4649848c4b4772ecc597b2d69b848856946658408c7172a582963583e90227466c732ec7b06389e2ec9b183021a39996515371465e8991621dc4ec518514bd32d3905c8af0d21d4cb0f608132c5797a264b986b2441629c93609a87d2ca568af32c16d5b1369685e832922a592e1962722765ea6e25a1025e89c8b94d4cf83d8d65d84dc488bb2343a95a17a2e54b05daa2235230bb2c4b50b7061d2f16caf09795e358a9922122a58a494b1512b46285cd2f2bc2bc234ad4e44bca91530d24dc408af2449b0ad9729081623795e0332449b0af136358194af16c2bc6708d0279361dc8124c2e5212ec52c4d8bd0d64b827454926072096234b915e244970932ec10a279362c4cb02b9220812bc2e88d16a3142bc2b93aa884881a08c24439091194244358489360d2638a58caa482b8c7484244bd28cc9)
(br 92
(k 8 16 0x4654d1671675349508d3242465d8b3a321672bcab12e3641925559112e1ec4d85599651c56aa258891848c65992196b29629e92f08d1920af50c1a45453d48ca99560ab1cd330ad0a4aa23583995e0d62193313d12c23cbb0690912345895665865848a663d8558c90ee1cc9b9732c60e60de5da864da760c9135234348b148c1929989da9661c5786f058aa2465231532d423c579565d8bd1370de1e44b8f60bb2c45a847a6a2441cc970d211a23c589021025782443594b50c478ab92e13699858a46648279571572b454c912ac2c48c8aaa6a3d8568379371cc5887b2f4cb5641225a91922a4d49086582ac1ad2324a468792444bc81564244bd162514264671450ab93a58858a6a20423c992ecb3)
(k 7 16 0xb30ee5d83985581cd451ac1acc92c44999b07916228c4946b5942c4bb2a61dc59a460274c91330de31ca589e5d8791352ad3b12e4d8274ab0c9204246648ad28c0fa22448858902558650d24a854c2b583266648325392c49a89b8270be15c3d87313325caf0b4992554b51651629184d88d0af32448a329d8bd32c0a28ccab20755645f12228d23136579564b4a58a98454a306b244999232ecc90ab2d563)))
(br 145
(br 92
(k 8 20 0x2c43241ad0f1594349d8d91831222b22b24a84895e52d4513f4ec97a3210f21aa89652aa4dc9a82f8d95149d88f1154e56309921e989561dc5ec2ac2c42b24caa243a1e2bc5650d058a2a9d89d8a6a7a0b1575594644549dac608d08f0ee45a322d457a9e21e2ad312ec1452349d8730d215ab28b525e5588729c51417146491534408670914d4234bd099a6a2045e94526252d0f05b8b1aae0da53a1e1e48c8ab2c42c48797659829c2a2538a9244338b72345681ac8d1761a4a9a1e2a264857a6225d13064aa61533245704e8ab18c9f90d2a6063274458ad32422c598ad2f444c2ba6a46819246a321255649e94b5445e9311a406722d3914743c2d937045ae24fcc917126a5d8791662bc568ab2c4cb)
(k 8 20 0x1530ab26e97801958b3362ed4513aa89922ccb08a89568a8d916a15b43465832cc90ca1bc2645ecb10b11acab515191450a315628a9f8b30b160d1513f5653b05897d26e8c98926a54d312bc4682f49a8639464b831cb10732cd0f1450488bd132ac8349262fac68b50cb31a455692b42b69a93f12526ab0865aa64dc15cc732415a469372cc2cca59a705690e2cd872a632d0f0126bd8b329d871452dc6393718732d6354421e54c2dc770c94dc324c75443689896a5d825e1925188d5142baf610e08d5149d63c3993f1662763324545394616a0b69d9660faa584c97663825c9f93a658be8ac9626b432c5e8970f224425c658bb66c514c5992b893513f2bc61ccb93f595610af08d2ed374e513))
(br 135
(k 1 0 0x0)
(br 154
(k 6 17 0x50c2f624d514dc2d89b92e2a24e56b2b66482d8a4a6e2724b95b4b44b42ecc75cc54d3144c5585a9c616a65955)
(br 163
(k 5 14 0x2dc244b512726c1d4af12719d190914dc929392c653c52d311194b4e3)
(br 169
(k 7 16 0x3361274dcab26226e8981154dd13266978cb0de1a14bc5b8c92265dc939594ec8696a22a11526e8988b1569792e2c6564868b1a762424eca2aaa1134ed690de0c94bc975f425eaa9375cca5844cad94b15626d2f21a32d2d)
(br 172
(k 7 20 0x2ec4b828aa4a5a5c4c91492d4b986453718912ec2a728994317b0bb4b419262a724dc5a95b286485690b52d6264a4a622ce4949b9334ec71a5e52caa8ab17d02e44aa6650cc58a5a7649ce30ab1c6be9372445685c8c726e2d4bb19251519026d3725a56c598ab1c6494a1a725542d26492d2eca692723232d0d)
(k 8 22 0x19238c2ba524515631165ac5254305aa26535312b697a6e49c05b87d0af29a146b1a8a19b26cb92b69c8a49266480a4ae2bda8a2e49b9925345a97d545132622f471ad20bd89309ca92434525673244e4a49672d459d7344ca78b32aa97927594558558b527209b3245c85796a9784dce32cc2d53313732c1250bda8a9c93713ab481f569544c92e64c5134eca58244e303c9371c629c4b8ab26c63cbe8b717a324999721226587190e0e32449f9391924cc6595e9d86394b1332e54f15d49ca2a3214d15e2d64344e57129216721a6482e49b5245e8b31392b59b1370bd3249c89c96a5da262ac71a5e1511495c43254d66d4526249d2d))))))))))
(br 100
(br 145
(br 137
(br 105
(k 6 11 0x18c28a494b11765c8458772dc1d4589021623143db1e29a2ec52c628c68685c4a70b92dc9baf608130a5888d12231517)
(br 136
(k 8 17 0x2bd3d0b8a7a29aa5aca16a132a590a3965ccad9533124bc9bac629ac29692ae0b52b6bc89f8b54f4c2a7213724c51869314594a6a3a05d8af24c2645514e2f462a1a07e0f65d93a0a9a2e3e99608d15229c62a1a3480ae578670be284549731962fc539263283a85511a05515e6593a2b62b84746b1940ce45c5895323ada9760c543445842926c490e12e6383281958521cb185088b91ac489d0d65cccf82aa6e518438439762640d64e9461125b8a72e545)
(br 168
(br 101
(k 6 14 0xab8408bca3a0f65c90e102a985c92e0c39168e93a26a1f85bcb191d21c5a5531712bc5bca762c9b857b7e27ebb85c98b2ee26e5341a4871635155316b2a629d3515c2244b8910972ee2349d17624d17)
(k 8 19 0x16ab082b89918a2154518e0964e85e92e0972dc2f86b0f63e81ec972fc22c358a18b602dd8b5a4ab98722c2a645b2a66c9d9170b484394e54c815ed45035af645c9d0bda6a1168aa6e13a9e95e16e25c54caf17e2749104997e2dc5e8a685b8931945685393a16e2b4bd0254ecaf0af45c4b85b8a70930f6489170b72244b902065102145214ad22c4484754521e9d85b0c513a3d8468c56244b90e115274468850ca2dc4c98e0ee0f64dc4393a0d68b89703d90a5884391d2d45684397a0f65f8a683c8c61351ec9d11225c2f5710b88c65689796a5397251821c7d14e2a6244b717226e1c4278f61421f45e89d09915716ec88a71532747b1265785e89922ad089d8bb9532f622a61cbb9575e4a190e2a628a5396e10249a3a0a321c2045f93a4dc22ca73141323587745cbb))
(k 8 17 0x2dc5384ec8b0e263c870af5842fcbd8c531eb782742b62bc5953b61d4521c2c6a296e9a88e98e16e2ec9785fcb493d514af0a295eb085cc5d8af2b2a2857ade3e81f88118910ea2840a5e1575145712e4888e89d1320a758c10e53b0ea286445eb0e2f6b096f2bd3507513a2dd3f02987d5c45d8bf16a0971dc29a6a29cc724c1025b9432761022f630ead9432c665d4521c2b64e85eac225c9104e89d9855158b145264564c512f2ca5dcb089724420461c9d2bd7109d4fc1625698e518bda6e11a13521c9d16a31c102a281ec4393a28a5ea6a13a2f50f16a5193f16e5c89d83b8b72ec3585894615d1718f13b22c0f443a7e2de63c15cc7ac2b8858dcb31e046a3ab182bd873465fc4b9575c49d96f29643a8a1262ec5182fd8b21c494b90872bd171174dccb))))
(br 105
(k 7 15 0x12e1372ec13c9317c5c8470a609728e45c6b18a2e424c7952c1ec318ad9371251dc6588f24c5c94612212f2bcc516e23c558bb0ab15e3e8b964423c2bc5708b8d60c5214a311a1e42bcbd24c5b855976ac81f84981a4633145c9461d42e84889311a2e4790ad4bc2343a96e1165594e08b1f4578142458931f4428429552bc8111a1025ec9595322e2ac570a295523a1ec5f0a32bc28a518da10a928ab0fa29c5c48e831a4a56972314b1)
(br 92
(br 101
(k 8 19 0x5722e11e2fc4b91a43c2fc5189d0acac29a94b474159224b527a2140d244a2e2f410e42a2a23456822a438650fa2664fc6b5142353d0f61743c8a311756ca589e88729662d712755104346b0ba45c15c4788b1654541751d21c316438ca4e8ad15613a256b29771561a4a346425c0f29e88e86521c0ca4397e4dc1f49da2e4e84b95622e5bc5a86917a25ca344411e518568358ad0d4b09590fa2341e4348811122b52505f2141b4275154641e51121c0be4284287d11a19c1ac8b0aa1e49d0da0da454a89372b444810a8c91123a958890792749b925045a8a21434919454a318c1252e2215470fa0c62a86b2747b0a32acb1)
(br 93
(k 8 20 0x5128c1ac5c43f274534bf1622bc19c4584298e09690a639464c84695100ec6b54419477095835544b086d0fc1954715b54c1b5711255649d13522a34e5790a09d1468e88e856104b521a0856642154514533232828c855bc474b50b543519019c854543e88d2724ec5a85aa3a8890e06516a2448714719c5193714e5584f46b1530ce1ac46a8a1623b822ac894b24a43ac612521c8c93b5651702a6a5ac22b2929791516442a24e97e8e84749d0fa214b11514f4b890d15109d2c4544588691565fa2e11a11a2a82a8fa13a5888715d0d22e228d652562c48506b2663284f4854541ecb517b475191192aa4ec2242fc6b10e28c1d89dae60892723da7aa28c88bf454474b544463)
(br 81
(br 83
(k 7 14 0xc489a8308791454d4bd12228a3684d52f2745752509592f5449d83d2d51d0a892b2869793b14529e9ea2a4342aab785bd650652f46313d45417cb512e2e22b25e8b52563d84e97e1025ba322aa27e5a8552762dc4bd1509d51511)
(k 8 23 0x2bc9f88111628a312aa9711455949d16e1625c4b294322e9d808aa293a13545cb88ab29a26a10a50c2eb222b53b2665888ca964b44ad2f09d07b2bcbf0b289e94b2c56f2862fd4f544056a5ea8ade13aa192d17e2251d08b93a22e50c8509d0f62868a8851dc478bf1b41dc5dca390e4dc8b97a09d5c49a815cb145c5e85bd2f12b0b145c8504ca8a5f8a195a2f5155a409f8be5447b10a23221cbd24a45c9d08c90a588ad56426a8b94b2aa5949292d29e4745eac20b126a5c49280f62fb062bca188f0ee2c53b26e232319172744ad2f0b15644d45e8892ba8e84ac5b0792744087717a1acad4e4224274a692f5448b83b95126e45d3b09faa2ac9192d41375144391523a5343c8be0f60874ac9d95b14543c9d12e2dd6f02dc9d876b785b1163b817c9d88b2746b11d09e8be4e497937276b796a22a5948e9452c44ec5891545c2745797e1371ec439172f511))
(k 7 18 0x5a82d5511e41a48709a0f22a91127a0f223a564b51591340f53d04496a2444514b154a722a0f229c358994bc444408911322245d05f1942248a8da10e116ac91911d10497818c971acad03d8a710e4cc890d60d64897e02594e15cab86710e2d83c8d2204479621160f20f215e2a8d62c44384b96a16a4781ecaf09621cbf091116319124d47d))))
(br 87
(br 101
(k 8 19 0x15954422e9c82e254d15544b2a7a22e2c64f55156445ca68651022e2535591171629c8ab28d4507d13d22e0d24744e946a885891d60c2c5594ec45c4fc690b10aca7a4ac8509d28c564ad5145651d4644640c647825d51097654518a88ce5a49d08a1ec1ec650da584275591631f5450998a3515392fc23c9e8810438634549d93a1a7515192d2564b095353c27e22443a8a2ec51c2722a93f5149d0439372ee3ea7613a3265fa3a10e5189d8ab13a26e8e8972d511)
(br 93
(k 7 15 0x2566444784297ea28a8953274559372760ee2ba5f92b25e24aa985fa6e26e58a3a2a217e4ea7a054cbf0892c5452b2a8a2e4344acac91721a4744353d06322e4ac5f8a75bc2fd3711d4bd1913703e9621622ab2229e978112d1a8a9e8c893747511)
(k 8 20 0x8c88ca8a0e221c5fcb29114ec515254f42ca88b0601c475126114a89355141d5191f49282996a276ac9620d6978489110911f424c5e88b4dc4e92b2fc272bf84b32254ca8809716e51d3927e2fafe4dc47892aa6ac89290e26e978929372fd1d0ab15b0cfa76b4a8a3228e88b95329a2fc8e93f4dc1cb11d5ed452de4fc9586296e45d8309293a5f8a695d22e9ba7208b26e8e8b71452568895b24a97823c95917514444ab2a6434b4a7a32232225ebd96b1568e95b09d4ec54d3d26e15656c9da2e12f5149d95b26e4f49685fa2eb1aa223a13522c27229d7b3164ad4560c2849c97e1355148eaa22ba5153d21ab088b8628bd27617a4ed65137535450a727a5889ba3a2ba97a32062a3a4596b16e15d5ed252a645cad8b2a7607b64451cab0bb92545d5b26e1629d8b2b16a8848a1aac94618a3222568c92f0c893d5448ca8a538888a2a32ad88c88cab68689fa4a54d4f)))
(br 67
(k 8 16 0xb08b12b2494638258538234fcaeb560b527e5395d04e94e1b43e97eca8a1aa616252d7f05884d13abfa3213a2563288f112156514296b78ab5442c5434942ba58d452964fc23c644811434bc3daa211623d1905701dade1dd2f2b24645148c9164e94e5182de9f8ab30a2fc4594e888204b515a162558bd88128a23c3d8a929c2ac5891628a2b4c503e9564b8bf1c41c452c8f08f1472745b8be0a290223d5d27e538c70bf08b1c45383e8a1a964d428d5d54429638afe1454d5590a5af6b089f8b5464638c8aa614e889564981514acac93a5380be95a96565610575615ec29d2b2ac18a518c88a1946232a58d1ab253925222a28c70b0aa250d532ec08d22d350c3ac2a88468d22ba888a88a8956a98aca322862ba0ca459254e422c5f8a32742fc2fc9d4ac968c89355442b28c95729e32ebb96506558d3f1632eea985953f0bd57511514cb)
(k 7 14 0xbf84e9961749b95631432c5dd372ec5fc9a95104e58315c3384ea764dccb18a5884e8711394dc790ae9532229b9514bc1ac498a984489d0462724ad4b1352a6978be26e258258a28d68c89fa765584e8a72ba28a4dcc50b70478ee5eaa21b45445b91a11a2dc558bd17f26e62a325182f44e94654ccb04e9464945b8cb0a706b12cab2fc91))))))
(br 136
(br 105
(k 5 7 0x2e41dc9789356c0da328ad8aea689e84dc935348f07d1722c4ab)
(br 137
(k 8 14 0x498c711d0cdae2a69650b093aa2a9606594b54c6cc5327622ea2a9a9b89b8b09572ca58d4b0d75ad931531534fc9db0a05ba6ea695324e53cab9631532769faee4bc29aa595356c2764393513b15326cc39630971369784d86545d4509d03d93a29c24c5725c3295e04ec9721c4ecaf13b5cc19517515a914535c22e9f93b08722ea28a296326a9789784da8a9b8d20571a40823d93a16e5950d6540f222c9306b2ec162498498579374ec7b22e4e8a6961292ab8498b715c24c28a498bf2a64dc4e8c52bc651f569)
(k 8 18 0x16245453452569093b7aad8b954c9f85bc5bc25d1721e9d8a92d436854c589152d5270b92f4a310f4cc24c5b91725e0a75a44dca2857a5e52413a58b2249c2aa8b97227a34a2a13a2e45193d1ec24c57a429d814e55c9b22493a962aa8e82c4b9146574998bf242276a58a3a4e4754d11724e15327629d4d22a29ab98c617252c29a4f53b58c9394624e9985fa3a9597613715d54c2a65a52b15318c9f8b192693956514a797711d28a2c624ea68c625610e9394f28a2a4a30a9a3a49a8e14d27e4549a9452aca79774cc4dc5794b45c2c4a9824c234589464f55512e155474b4a962aa156455272d2a99331852aa8c90e4dc1561548726e0aa45cb124224c5188f08611a274791161561465a9334fc9b11509d23a5184b89d146a9814c4baa63e91926657822a4eac60872741bcb528c4b8430874cc25c518bd2acb94eccb)))
(br 139
(br 105
(k 4 8 0x28c498ab21a27a1263a8469621542048525c5d8c5)
(br 137
(k 8 20 0x5ccb1926102a58d716e4349b87718e08117e29663897a1a102579260872fc3b8c50d62a45a4ad16a18c6386595e23a234b92744e4b125c1795154d0cb4fc4bc751622146295b0934846d05f08ea9609d514628daa68a6ab60869224986b25c534b128c1245ed5704393a4dc434c525c25d4d09313c9b03b86b4e45792d26e524bb14526e434a58d717e0fa2d42998e1222144b091096264968a68b513cbb840892ae64344b9891225655b08512f2ae579a103ca4aa4ad24d82d89b09e2443292515e54c09cb909b65462a4214d4ec4b88ea6e2fc12d4b04f10e2dc9b0929729086290d18e2d8235451453145aa725185f4812960de16a5154b534238bf14d6240931141ac6516254d4532a55c5a81754915e92ad209b204628554dcbb03496a1d44f496a8a49427e32a960d616a1ac6510225c5f43498955d6932c89)
(k 8 18 0xa4aa66442bca6a5e15e5885c9220252749b04e44489d28d2f0c895b5a4b12a65248ca7614905aca35452f2ce585552964651d0b9139514172a285c95b4ac5444e569149134389372b62d29285ca429d912256544a4a3a1635444bc519915a454ca1a7a1431729793d5542e4b11511675a42866455151458a5628a9982e53b4e4145525671624bc4ecb926e4cc9ca3a042aa25ca428a9761621495a55326e162998aa9715dc5dcc4ac2286ac8b48449629c858a3215623412e1772346b1362ec3315628a44a662c4514bb89727e1628a8bb145274a314b22a2b228aa6a862d25355318cb912608925c4ccb109713709d28c892bc5bca8854d495a42bd210af554275394542248d02796254c28caf4fc28c4555313a10a2864e84e95e54cb112e2342ac43097156999729d8a68a894d272464870a8a864ccbf1392a2a58b10bbab254412e8ca662a25ad9127652ca9a7e1675549c8aaad68aa3a658d7)))
(br 85
(k 7 20 0x15115153459d191515844bc3195316252c9f8aa8a5915524bf8aa9156445557d28c54c9dae615352d611474b40ca1c44fcb528c2d4630a325d194ac256a897722a9995916722a51ca59774e40ec4acb3809d52c6526e4489728c499335342969d80bea38b19672b2bd92d14749c872d64dc2394616a25c9aa8614528ca3967296958a8a669f8a684b97d27ea8aa62562a29d95305194360c9b8bf5251532d1d01954d474929690ea2b4d3)
(k 8 19 0x29c26e54d651125ac5152f24c2dc6289b94927e56c9315c2044909d89daa64bd9107b584c29710498f64553524a328a29a626c6385c8a318a4dcb095d26654c8a84bd512a64e5431155dc4e48a92f296a484982ed3526e8a85c9154bc2dc524b39732b297a9a1ae2dd3f0931490c7946b797343c2deb296b4dc274a9853a8a5cd3f1372a2bb82d6a49674558114926ea68a89769d86b82664ba762a2534b7176bbac23065dc454a2a76116a689313728a2ce8a98f26a4ecb70b71672ed2d03d4fc5154b08aa5eb5a728984b851a6e52c615392322b213b2e49b9450b52aaa5a9aa3852ca28934ec9693705aa768ca7e0a89675549ba7644c9993945413b21d4929625a2a2a6926126ac93f54ccb1530c74bc59c9796326654c9d88c94b2a64b4a499618751d3f13325c54451ccb4548714d2dd2b14f093196a689b15a2ec6282f54d574bd92b34d1d)))))
(br 94
(br 136
(br 107
(k 6 12 0x18c4c439a261422b20f627e55d534c454c979990b2264aca8a8992608920444d371135148a96612f58ca99560892acd3)
(br 102
(k 8 17 0xda438b310f2dc5e4a30611a12f28e84ab122f2979560752ac4388ea46c684ac475312ac1d48b0da04d10c11a23cab14e4844293b1d4459660b7475131a63f81844dd790f49182488c92311a3c8ca9454e47503a88e8f2919491325e49c8ce34c9303c9234740a28e9962ea58443d6925e95a2a10f2462840ab1e4756748c89a0144643c96a2148a8878a28af1164644c88548c6988aa3a0b528a9c86b166474878a991532c676142d25a93528a2cc8a82f8b306a3a81e53516a16a8ca3ada88a8388850d42683a588e3)
(br 92
(k 8 18 0x9193a0af1ccab16e10c52c2743385588b0b258979112918a28aa84e8b15148a8a348c48d471564eccb26a9c82754722e13a598a302c4a325eaa825c672cc4aa4609893512c2c52722aaa8952ad2b13706548d131c60a32541e4598658a28a8e3040aaa4dc338890aa97e1a83c89a03c8b711e1ad230f4658e32541161e43d52cab0954649a81e45f97512a44c8919628c7198d07929c4642fc5186725e2cd4507b5d49d1374d465474514d30ab1532762a699a562765197728e0a32745f8ab22a2ba4c48a92b2c42c45591291829cab1152ccb70468972aca385754748ccb1a638d0f)
(br 87
(k 8 19 0xb584bc8b16a8e9630b31d51327651cad91925623aaa85a856c8c94958c5183997eaa9332ac2c655ad2119554999761392543882751d464a79312d27184a8b505f05f1164a8225311555149ba5e159225531461ec4548f0491392763a92b0bcaaa28a8c8a9a6e4ad1d2c4ab05ed47254ad89722e5dc2ac8ea6e23a4989ba620865394f2fc5744e45551d564a28a307b2fc28d3b256598458992b20f61e4574358ca12e4083a93a9ca260b72ae454ab2627183889309da8e21c5b9172541623a85892a47897a2a5da460a992b25c8917628c28e475370d6498498792c4d3)
(k 8 21 0x5d89b8ea0a11174e5370468cda722c5452a69189b96a0ea34cbf44c515470a11374e469a6204148c670bb5a45d52b028d1316a1769b8a748c4dca48d34eca3828a89a462d4b70a9a2611322c5a8a348c9597e8e83da1e2ac939552320ea4ec51519044996559331534ac224bf0bb43c1cca98bf2960322722c4490b52243c8a303c919112558b525653a4615624653a6609592a469551312465844acab2a65a9491491bcbb1232aa5249d844959296a989f92304b224ab1390368975159916a1251905e467292249990b2b09968e82b65d88ea725a8a107514508b1d4314468968e85a97691a260979552b24acca93952c8a9312ac5551938c87)))))
(br 139
(br 142
(br 138
(k 5 9 0x1552aea19532a216a172558a3176959331b22662cd39)
(br 89
(k 8 18 0x26e07f4b49da262fc5588c99a276564c79a6286aa8a489ba325cca59910be1a6bf84899625a2bc5f8bb27652d1309cb22464cd2aaa68578bf2761768c89d9a62aca584dc6998a488a4aaa4d452d25145232594554551494949a99ac284c94515624cd7033896a8a1b28c94b099a9aaa8ca0354b53524a5c84649b9731a640863c9b96b464026a592d29a6341e589524ba8b5af23782e469937524b98d75844b416a968971bc5cc35c5c8de8c89597e0de6994b54409d2045184b132b588cb4234c7b0468971fc62825d2d224b71511964b46b8bb24c9ab2602fc71645331a644c9b89b9752766584cd375ac5148c832aaa4d49297254d3f)
(k 8 17 0x9a93b26e2de5649b9a61432a669ae61a69684b4cb2c24dc9a9734cc4e496a261191722ea4a95624cac9392aa5249b828a58ca352d1312d23227446496a725d44b44e42d4891955132c12a558b50e616aaa889a6e464579760d619632895176698b2832a5a4644e53729225a1968c87f254514b193b34c34d752aa17e6283f8aa92221c5796a2264c8f6a681464b85c8b12fc554b525a659530cb52c2a2a589ba921969c8bcaf6898a9a7609ba9215532d1926aa194b2de5cca99631194ec081464499371124b4ba9969995634d3f)))
(br 107
(k 6 15 0xa285990215b51428aad854d5b194292cc902a8859aee09929249a7e89854d492ac20424cab5a42ed591b22b29085da320954bcd3)
(br 137
(k 8 16 0xbe4683592e15b48cb594b244494a5b364ed510ad5244dd2102cd512422d46b26ebf852cb31d42b4d30b31266584488d0ad246244244b554425a399421422465b9a61223682443784b5444c8a58d3524498af2cc4dd212ec0e6bb8b929651453496b0a17e4b49d8b94fcb985c8334930de65825a7e0aa146488b309132c5c93f1ec5645a9769b85254515925425cc534c6dc2ca498ce97e34d8b1760f65789504095e0f6c5b361915149906d5dc1cc4c843b1614657857a6e3342b4b92c4204c548d39)
(br 102
(k 8 18 0x19cb132c4a8991190de06f06715c51c69224cb12b2c4970b50ea28a5997e256b184795e2720e69596e14251c9c89534c4e44dc4ecb516252ccb15e19654d230a109196aac8b715e338a98b151c06b19d2358c1d4d324c24634c15c6b1962c8a987f51c4983589c996488d928c4642b28c8399962865647551c9a92129234c0f2a8a66232bb816265a8e4549a9213229d83a8cb1a6246aa9772761e891824d190ae1a47522a2846c89614903aaaa8c82f92358c931631fc5348a9b24882ccb102cc2b0da589330962452314509106d2345a4af48c9d8645231023a848c3925c598a8a664983a8fe0ea69a721554e4bc94921a22a22a2c53914d5256317d4644e448d15232a289c9492764bd354acab)
(k 8 17 0x54c919390a9956b184e5592ca58ca6a7651c2cc359232ec292b2a561961462fc44a8a5941142b4852cac282a8868ea5982247b25448cbb98a4881dc489761222ecab14612e5682f94912a958d207928a9192b04ad3b4bc2469d8ad5649082b86f2fcb30464a348c931760954642c4c8a464dc07b2eeac89282486d1c4b10b159d6912b4bc364a4aa625651a8a2560b10f63a8910d95dca9a461225197e558595391391769d891b3651c2d2b2a566995e2322665592d28e051c731665894b2ac65a4616629a56cbfab251c4e4a9a462b2c58519551552cd7703d83c912ac8a332c910b315948d3b1150999225992d0d91620f259a460f65f8aca8e17e51859a76b184e81fc4b91512325a44a8a558434aa92f5143c96628a51a5603c8ce4b8b11465342249134c2cc4b49194b2c695959058a46276514970571626592d4e4698b20658f223523021c975649d89a8f21fc4dd152ac698d92b4b9)))))
(br 142
(br 145
(br 67
(br 113
(k 5 12 0x15a588b70ca2644989d15e05748b262a592b11550d870b14ec998aeaa62dcab)
(br 108
(k 5 11 0x24a0ab8d6aa95330a30ac597908d1c4ab08b29c14ca3)
(br 140
(k 6 14 0x2c46584a92611a5385bc715fc6548b2ac05f2748d15a1bc4b95d32a1162fe4e95d17f24c234b12ad4514b06b16f29c6591a5d8a28ee1760e25887714529c2ac8b16f3145a89d28c274514b895d32cb9)
(k 8 20 0x17b5544945dcb92fcc79a91591cc14f644b90a714d56465a864c42e2bdaaaa885c855a623d8aa825a5597213a32aa20be5647922c1e4bf8cb28a498ac81c453a5e2fc545592ac15a558a712212a4e9152e5791530259120ad544b12e41125c89d13122c2758f2566582c9265e56115904eaa22a25c9961e445a262642c25a8a88a9ab24ac8913211254c1ac47953264b091a5d8a28bc96518b5c4b58448929651e53b2c213f11a588538e208c5fade0b54fc4692d1ac0c21192d11219468c7327e5c9561712749a96126251cae89314e2045682748d194378274b925c5e4ab1612d4cb0bc96a2de3284e8a18b78b15e54523413a2248d58425e249565da7217108f2344b92d4e49895516a08b5e4ac8f211e5582ec62ab2348514a709d4e49909296213a8a8a72e4a3))))
(br 102
(br 91
(k 6 12 0x9314634c0e6458459725982f88b2040caa28730592e46b0599264646981e9469d8234a712a1bc5189710224412a3c84924c234498d6454ab)
(br 49
(k 7 14 0x8f03caee598750b324c4492e69c5446c93912634c23c4a8bf28c1b85a8ce12e4ac6b151272658e351c2e4338951c63651903caba2a21d412d592ac365450b52aa4c45ca6a1563644ca561561914ad451728c80f29c9622242c53125627210869584a7)
(k 8 20 0x15915554545051ca2a72aeac206525d531c602649706519c8b1a6bb88ca769b8698e34bc31617224c4645c8d9234a1aee2323494e11c4089112514e16a29c670c212b29c408d624429c752a6454498a89732729f82f873365470cf9731022b22fd5d2aa4c57716b11ca3a6e09b8ce2f858c8b12a4c4bb94e08b17c9315e28d2f012c6929c4082cc3caee24a5c9622728a85dcb314e9792e55832cbd8bdaba5857709954c7192f0cc08b2049714e0a762c06929c8d12220451d5717c24c8a8e31469b84992e5585186e28aa7824cab06e2cc4b8e61f8494498892269f81e4ab196464b317f22c162458b35842c4b905c94b196a8aa6177156bd96b0e2254698af17e2c66594b19c1964ec4992e1b88c8ac8308f21a45c9152ac898e314608b19ccb06e2329da6e12e11e0dc298712965994717e34c2cc5589316258ccb55c2e4479150d6364448e311c6f)))
(br 92
(k 8 22 0xda1e43089128c358af0564b8b306b0f223c3391a2542745899614e5f8e31a607707743cb304e86b2cc06a519624b85888d32c5784497e0ca8c8a29a638c6f06b01ac6c8f226447891086518258ce2745792e0f25f81649717e3d89285f9464589509d0bf0bf274568b31223399638c494d318c24408f2544946722c254af1465884508b1949a8a38a3962ab89c83593f2ca244aaab211a5dc1844588f254b11591623c84582b45f01e8b117d9f2ee1ec23166978a325c0be0e63592e6c8ae9c60d958c4bc650964ec398b10652fc195450794d412e3988a53812ac896515a054b11914e44acc1947585152ac12e3c8ad0ab17e5388d12226424a5fa8a0ca25c3c9120bf22c2ac892f235803d5642317c5f92a1162256526a1123651509138cb7)
(br 87
(k 8 17 0xb515636446412c11c11223d7f25d9114655ca395612a698338a70f65a9622dc16b26e5988f1e45a88c9c62546982f8298e305354c5b92a0be2a65b91201f254388d623c224aa91925a12e3c89655829c7b0b5156b588f1b222ca31470e32864955314e464bb5642544c4c88d3126a984b96629c0e2558931021ec1b8a728c254a99c612e2dc718a70ab5146b0598f63b85583baa65da5e1321ac1ec1024592e29c930b54ec518bb44c11c2ad6b12e0e62ac8b155232a386b1574acbf)
(br 47
(k 7 17 0x1020b14dc730b32ec4980f2a3b0a60cbb85183992e2ec6982548c88e0ea3c9562d559051897176ac86e07a498a3835ab24bc6708b0a312a1e4ab12e34c4bc699764ed37244116978d316652c6581b24892f2ac4584896632c97162ab84ec458e61391cd3744c1ec274898992cc288650f21bc204ac9a60764b81e491226176399463b8254b529c0912ac7904e4a891229cab0ca1e8a33521ac2d44ba26364b7)
(k 8 18 0x2ec0ee8995704b28a5388f17e0fc34c8b0d62ec1461f8a70b889529c22cbf1132ec7184aa8a4657724c13b0f68992e2fc5d8671bca392b1cc0d639956025c5e48d5142a2a2ab24c42ed5344c44cbf16129cb79371cc4a8e31565b89282ac69a4a32d4709d0a3996479460a312e2ad5916352c950ab4bc2ac4ac9d1265f85d85985d94661c69ab224a5f94b1dc16a2cc0dc775644952f1252fc25ccb55c2cc408bb12e5145f84b8791cd1313f05d91e1dc7184b96628d590acaa61662ad5d26a5f8205634bc9d84ec7944d3713b069a6e2ec7308d0891e5130921764a82cc732ac1cce32dc91))))))
(br 91
(br 105
(k 4 10 0x559662547f12e5ec35859a964ac25493)
(br 113
(k 6 12 0x9112a35c3f95628c578524870e6254578a34b41224a94b2d45fc4a8ab1668c8a589525a4644c88d0e628c6ba6e12a194b9)
(k 8 20 0x10f27655855a324b418d4b3264dc2762e4ab1324dc4aae63164ec29c6b95652c8b07724c08d2fcab54c112a89190408ab31e5da6211a5f93f4cc2ac51d4b26e4eca309291624a5592e21e1190929532aa24a87ab24bc7925a1723595628c19a8792f5ec5bc8ca769989793324e53c9da960559229997e35cb301e52d296598b52a60e65f8978515514645780caa69722bc569a1166968c499128a5bd551312324ed3f149454ab0558be524539769588792d0b51461164b8bb1374b428cbf11543ca5a9225a5354515917e4b42a29da1e2a2a59662a66c89b89b8b5916102a593b0d63c8328a99021acb54c417b2d6458732962bd371762d49686b2769c83781e4489462644488aa1e5f86b11a22a5999b2f628aa593b2e41025a945024d6b176a483aaa62d45253b4dc22c4d4b312663c204bb2a65152d58513)))
(br 85
(br 163
(k 7 20 0x2562565553131243c2d519173664b189f86c946614a997722a58d452c24dc28c6c91952c4aca496150c4653b1265649c88792d0a352c27e4394526e8c8b0a5625a448a189fa9659c959531462041d46911a488204a317750c1fc631622329f89fa2a5c9962ce5d45252b1372bc6b97611625cd3)
(br 181
(k 8 20 0x24e8c93762cb095532c4ed7b0d722c4bd4b07554c5987912d4d41126587917b2de8c8aaa6a2a65da660b30599722093712a29cd6a661b23a82f8af2ec6b834889232334254b916149ccb2046946b89138c204968d29552ca8c8bf4ac04e471334105bf0a7545332cc9d98b10e10e26e2c2aaaf22869a95327617220996166d6829699966119334cb15e21c7506b16729cbb05719135c658b938c27e5f89690e46493a56258a18659371d424c4113712ebc854ccb17c4b46c9492e6464a693f4ac454669661121165c8952e2244e324e09317c7197627654c5989735c6f)
(k 8 18 0x26e34c524988ce49c4384784b1221d44dd3f13f2244fc870da1762aa7192d4c412c244671265989b8f6ac8544cb0f250c6c94912534c9592e26e059a62aca6608e1d4d30d34ac6c9022664ad350579c66b89a89589986f1a64ada125c4d44714e14e27293b4e35c32c5443ca324cc4c4a69764e47190e04fd4b21c93858d832968c8a76849b8d31ae4984acb39371bc1bd271394d453b660e31ae4dc659264ac6990f15d3b06f14b38c33829a6e29c4b8b30e33345c8599020be699351ae4ed2f)))
(br 151
(k 7 13 0x5c9660f29b89713712e234a304396a5d90238c072718bb256a38969374d42ec4c46ba9625c9b84c49704b95e116668d74dd1306510e2d4579c6066a6e275132965f9261471ec5c89734c22a9b85d93a5142cc6b83d9462ec25d450d74b4274bf44c29259a5612d44c5f9721ae4ac9d89daee6986b91915e0ce5a93904996a488b938c6f)
(k 8 15 0xe311a5182fc8ca961724554314b28654c650bf1bc116969c665838c8d0c3a92274a29392624652d2ec13154c8a99628cb50aa96a28ca59190a314c146658be09593a3997e1ac9721e1c629c578234e32865188111e15e4e838c8b584a28bb1370594c42fc5a8aca5a0bf4dca289a9454b45aa921794c4a893f28a6ba261162bc469c61132d44c9760bb15532d592a21664ca66a9854d4d34c9310f0a21662ec3b8de29c0aa5d8770578f22265a94e25c25c539964082ecb32a638cd70aa9761465a9192562921635151932c464e321c14c25c4548717632c98a1e286aaa6a14618538c2897625c2aa514b2a3265a8e232644d314522a2ec988e314519913a2bd3725c4dd55057a6e1e4b8871aa25a93904c4cb3343c8d715e19a5189713f4cc5da320cd5dcd324d3b)))))
(br 92
(k 4 10 0x2544286524e24e8a92525a51c56931)
(br 102
(k 5 17 0xa8849a9240a26049a7654c2cc98a5e89a6e12e2cc730931ac438e315334c558cb0ea4e495923)
(br 107
(k 8 21 0x16e0c22a65586d06f1530d25588d22c1ec46863126244b30ab0691124589116a248449190c40a11562d446902a4840a322a8448811660cc238512bc56c1323da621a48c8ca9d8c4953044926988b71b211a292126a9837ab25ac7b10e11a514b71b24083d8097514935455316e2484c5450d2574b8898849a924084dd49089194bb4bd1314708a93f29215ea988124c24c22a5447b0961491248b4dc2644897e59a262ac5702a60a125d311ec25c3d8660af54c5711a2a6d38a9b36498a9b1e60c12e18d535651315359413744d591375944395328abb837a8651c730449454bc12e55aa62a62a655a6212e0ab25d532b44bcb30b32dcd316329219b52c6acab09d9661bc5ec4495651c5ba6e988ac8e2185544aa9652d21dd1909908d2459113b055a32ac896a92bf83994f2542ec5b8ab137156a484ed7f1561dd554540b715e2cca5877244328a48da1a56510a2344a8d9494e3)
(k 6 11 0x4dc494a589126e4ed2703592659ca383a895176438a396e4dc27651c978f22769b8aca4624e5595e8c89193b53c5542c69ba3249d31)))))))
(br 91
(br 113
(k 8 21 0x911232bc8c8b511a1552d49514b29268cc888a92a2969293704da325a45694717654d7749c12a0952b45189b21d2d29249409b4b54d12b136524a5ae22464c92e1320be254652ca8c8a48588aa85d8a6aaac88a6a3252ca39772464a857a923183f09b4dc2c5252d41ec8a8408969230924dc4095e1ec4d8691764a86505a92a4dc9184a91252c0ca204956445986d04512a3e95d24416a4884d0ca4940f49523425e4a94b2ee48c871150af25448d2b0a32449904d0915946c891a2a11a4dc3592d26c3e95a55a3a26e296ac8acb064bc4dd3101eca14dc4d48d322194bf89f85f15a558a58de51c4f52f13f3224a8a3a4ab1826e60d6324a2c6cd9361634dc5589bb5abd84b0b662c5daee6b84a84394d1322e23292324a0ca2ca5d4149252aa3383f86b0f4ab4744744a84a93124e5597546419c4890a04925c4895a2b2055b321ec954749388526a4948d04ba3a4ac9194f454b9)
(br 136
(br 105
(k 6 17 0xaf20408d1d42464c4852ec2269d8da1a42a92b2844589312e39808224c751024ac4ac852842848d2923e81f4752ac16225d55085234224ab08529cb908d1262ac538b28752c4cd)
(br 137
(k 8 16 0x54c8b85a8f629c54c4bd3909c9571eca9af612629255d7b07554cc69165fc27245d7b58c29aa9a96098aa629a3d94229c458a6a2e5d85851d1429da6e2b662cbd863a7e6ac3c89f9460ce5782e41263292e458bf0f22d44ec6b03a966ab82cd7b15d4ec7b2968e83a8670874745a83d8af285630c721a0952bc770af1ec22eab8b51ac2543d88e1532849b85787a31c868a20ee4346f077234458a72ed2309fa6e55c1ec4fd3b0b34bd450bba6e39845d372ecd7)
(br 145
(k 8 18 0x8b0852c45f825cc5334474668f2116137474ad8fa11a5383c8bf16313b0970f4b143c538592e4a30b9162116668ce17e0732c48a99a11a538a11d44748703585396613728c7d474339260b25780d215e498be2fd1d2764c44383e8af0970570d6578349120469888b10e2fc952b63a83384bd3917e474598ea32205f0fa22c3c87a19c5f9264a99a08a91619c8699a1cc334b508b18c5993129c334448b786729c29d3103aa3a57a5619a12b1d4a70a722d0f0570d60790d22343d0ce5951d2e4ab09595e06322e5790d1ac458578ee29cbb)
(k 8 15 0x2145c82b69bac62843350f17e21826c9a91543c5d4b28bf156b98670ea4e454c8b90f4dc791ae0ab4dc8b86b8558aa1362aa2a9372d53b0a9a6e2b65588b8ab4ccaf15315645c3588725e33835cab0de54c8b09394553498a3205388b4eca982ad53454b4aea8797609897651c45aea23a668b90ce136b1a9626e9f8b98302a993611a2c4b90b34c42a44699a87856d0f1665082d48e976334868b952c9f8668589728c8af06705991d19c4493127ea58328a74645782a64a95b52c2555506329c998aa8e63a8338ba95e0e6438a71165d84b89b17216f54d152628795613111d27e254890ea21c454cd13629cab2fd2b))))
(br 105
(k 6 16 0x2ad4b04b8a10a12ac246c58bf0d652c9314b44c48c95172a692b01723588552c2e52b1663383e8958e63a84ac73172474ad2c411a2854d2ec51c6b8359622442045c84a8b92c42b08d5242e44095e44a2e0ab52d31)
(br 139
(br 137
(k 8 18 0x2c28ead60d6ad896a961d45a85f92225a096a8aa5896ad64ed1d52452d731495a42924884fc969668e94d2d29b8468ad1629180e69ba9226e2a25f94b514d707b3645acbd821aa697ea589b96a1ac9d82fd4b2761024347b4fc28a2553716a5c49a9422d655cc58a912529a2e41523da7ea5a5a28a26a0b524c5185195e588c51321e96507b0934ec230a32fd234e452c26cad48414d66d2d15b13955d4b09935e35ea5ad202bd9320459d8b2a6a6a6e08d534ac9351221ec9c8b548cbb)
(k 8 19 0xa3194a593f16628a5648108aa768e89d98e4344549b83181186b28cd72e6558448449666681cc498b335d5b0ab1461acaf14b0864d85f84549b4ed5311d2e44744642c537058d394dca5a3a524b31761564a8232559669d8a28ab27e5cc3c8b512e578d701569b92d4749d9192cc9a84b4b32c4b94cc0b92c51914b2325248aa3a2fc5089d9152725a44494b23219a4542a25249994b1fc5c89547457825a8eaa25549c91216a9da9a55814d2551d29635858cab2bcbb4ac2e412a2f86b1721ed5909cab22e446a6a09710a5983b86b2bc5d9622c62bc498ac935093594ab14514522a554ab17e4d41d56509323425cb10a34ec2343149996259aa212612251824c8d2ad1933523))
(k 7 19 0x519194ec988ab856d4927e9da26058c514895253b1594c46c902b0828a8785b27e5cca598329e408b1a5e2c2b789dad65989a94527e51c7305712f15128d3b29614924c3d8bb2a228c22ca693113518c22c7368c364544892f22ae98af68982b845a269f864c08b27aa48ae4fc15c7b5ec4ed312b222a4b49e95924eb581ec9ead639a26226a585753b2d64848c8ca26cad9669b828c8c88d58c12831ab21732c63188d24cab)))))
(br 88
(br 86
(k 6 16 0x4986f0918c711e26c928aa1965d8a312e438918f212b12f13cd18be92a12a968cb21c4ac7d06d2e4ab08d0a32ad3747450957)
(br 135
(k 8 18 0x1a631c56d5326a4cc9585a84e4b52744488d1660f6458a11a65d8974ec718628b904748757410e9eaa632c21d2b0871d5a719a0bb97231c2e58716a3355d2f627469a7607d0551722d4a31660f2668e30a734d5d0e31a6bd93313b29e95b06918b192714e27627629cc18c7574b399621c12e9d893aa6958958b513b2a68a94612b4cc28c9989d21cbb05196732d471531531d4d31c617225ca395310e153155452ca1d44e80f29e92b2764c475334c28a99632d454c66a2a16a554b291528a4cca9a3a9195688971)
(br 136
(br 93
(k 8 22 0x5223a21c918fa26d5514512a1d51905cab6055a765c88748c4d91323426485031c17c71956ac85ca324a87510a2a44982ac44847972238930ee156438fa1bc1ed1315926c196132535231ec9385c9122cc4d9132fc8b11507d136459271565084ed1d1315d49196a16a14d48c21c5c93516a4dd1d0ab38c658a6a2628eca85ca2e3d82552324232c8b8919c62792711726c21ca38a692726212a234b92ac1635549c90e5952313645d2b0aa97e2846596916a23a2fd234546708b83ea568c8a581ca325a85a94222e5f84549b4dc46422a4a89921d231231422d49aa2608500ca2ea28bf1174e49a91a5c93a04c8fa1d46f06f26e428950a38508d60ce8b88726e0464789d48c719562462d23d848ca2ad24cc899125f8b4895898a6605f5144793748c71956214214bf46454c8b84b1422760e6918de18c28e55c4ed1748c51c48d534ac299562322fc931c6aa95e1262140e6429422acd3)
(br 142
(br 145
(k 8 23 0x4c8890da25d550ab1c605ecd193b614a984f2565782764c5c93225649b8312bd5518e5587a4a8d31531a614eb98bea6e53c1f40fa338872558503392ab084caf21591321a62244cb4e2a94d17219610e2c94d18454aaa4684687d08d55432d390b90872ac5792b0de25c7192a1965fa320960f47934a03d0791163e9a919a559391328a80ab4fc31d2b555830892325eca99615145554d59419a4b8af2262766998a05f1f43382f94d0ab27218c8987a26e5195e272464cd15313a2ac3982b9263343e90e2c29d96a0de2343e89d04e9571f46396315311a9b83eb221325395606a1372347d32c22c730ab02a5552ac5a87a1392ac4b8659528c8658a9a6e3d8bf0ab17e458448f2578458ae94e6986595711645432c7b0bf0cc29c6585f0f623c6683318eae829cab0f2118aa8231962d4458c522a9584486b1cc8709f96654d1315538c75)
(k 7 15 0x9d832c8d12e21c2543c9c68c8c1854a76276aa9192664acb513b1592aa4acb554c24c4dd130ea4ac8c97e12e24cd308c96638c25c59a6e2d42ccd310e9782e53702783a8f629c2e46752c4dd3332cb98a393b16659c97a322f22ba26651c598a34fd192c2594464a39535349a9154ac254255191834dcb289784f256aa89b8f64d4e314d34cab))
(br 149
(k 8 18 0x2ac5985595324e156a38c552c5789799a24e25e98ac60ab1554c5532c638c5190e196a793b13f0658b594d25412a978aa55a6229a6694f09707d5541569892a9d831d5551c554850ab59462a322760448af5ac9d94b58c2bc4544b8cea99564cc5196a0ab1d4d305595e12c51d4f1554ec8a8a684654f06710a98aaa0fa9d89d8b21662ad152e434c5a8c3a62594a78578872a623ccb18e38c628b31d40ea3228a83553459446a7a1394f4b523215e25d310d3314cd48c554ad9531664644ec8c99a0ce5c8cb13934d17)
(br 156
(k 8 20 0xaa0aa9185152326227e9da2a11a11748ccb296aa85998a0a113f5f4c50fa27445cae91a1e51326a055cc3956a28c70f22d4aa8ac8b318a62cbb93b4fc29a594cd157254624871371ed1748c4dc9b24e26e1152ca6693f48c4ed551332aa9388c9366585988b996a585752322e1969b92f1452ae4bc9d9368982bd4518a2b648cab34c750752467188b84d8c70b524d1317e464aa8a69a6049a6e89a5e0578752ad4518e13732d1309334c10e658ab16331c234d35745142ee1b55d58c9795b116126898d329666816a5599a0892d559172454aaa7e9182bc454cd02f95d15e1ec7306599a3195615e574931594fc98a4649c4d8ae9a6a385949391322e3a8b908b99a8a93518a34cb312738c67)
(k 8 22 0x668454730b533422a6699616522a4f4cd45c0bea28a12f61451cccd126578c1a9e4c52315d38c9385c8e326c5549e93118a698438458558f634c2e51548c4d8e354c46452c1569dace4d48c8c621c26e26e52c9b24eaaaa6053a8a55c5156113b2d48a95616a27617b2554713f4dd450a293f1f5a906b33451d7f1450b64eccb0ad93b09daaa8b9561e432ccd58c4fd4f1372aa4595e2ba98a462cc5a4918a693d039a9a5753b039a76a283e902136a585ed3714e91aaa698a595724e718ea15e0cd28423466a3217552cbf32c518b316499913)))))
(k 8 19 0x43a56564af0af51c5649897625693849c67085127254bb2e51927211a32c5c82eeaa9350ee9184b90e26c97861cbba465d89325426a468ea30225d250971e425c60d234dc1d49181e8f60be338a9a4e18322c518af12e2e41ec9b4dc2bc438bb07b1d5af02e5231ec13648c7b5559906715e26e5c89689521c9389e09724625a534672543a9270874d52b2ac254918468952465595d05599609719c658db9764a85d4611d5551551e41d5654644bc4dc4ed232bc638971761371ec9b05f09d89e13b1ac592bc6382b9960ee4d84d8ce4983e82f9751372bc67057a6e2b97704f256939562460fa32c578bb4ec732d51d))))
(br 139
(k 6 18 0x2544984c86910c2a84c95e26e8ca7605792a1261ec2986309e2684707d1bd3b07d4844ed3d25a09e25451a6e449252ec9f8b3)
(br 136
(k 7 26 0x28e0970cb0492e44d96752d1d0b949cab057932224438cb12a3c89194209952c5989d26a1568c9271352e48d12304a88d2e4598791362744744a8b919c0de578ea5592728e9b89382bc8e9664c8cb12a499c614246432c1729ba3a2740eac1a9612a9c8b528e5588ea460a1057a2a1ec6388f2624a94711a21c9391d17212a5a91913a558a729648cbb0b543c4652b4ec69913)
(br 73
(k 7 19 0x3697b1124c4ad84ed4304aa763491652c4697607d05154d664b48ad2620fa48a76234bb54c4b93f18e2fc59814b4ed272ae25c2b82b88e95e1d4952ac474bd90e4f49784fccb28c6b8568234310ce594449224c42329da4e2ee52c1f52f4744f43e82b4ab13a0fa3c88e92e4893225e4f46ba4a0b509c4e92f0d719c1b87726c11546437a7a579660f235cc738c99913)
(br 85
(br 163
(k 5 11 0x24229aa49594ec2869d8a4ac6b4890ab61a6a59312ec9f953)
(br 142
(br 46
(k 2 2 0x254bb)
(br 172
(k 6 17 0x1220be54c9724e35c790ad2ec24495125155244b9091922578254910fe59c4d4a312321ccb13706f2440f61364892a4b896a4e0f65196a2c61729b8af30621c918d724e279c655c538d3)
(br 151
(k 6 17 0x16a718b325661c454a994d2d608e5c8b32724082e4598814dc50cd71a64ac2d5875f42d423a6a10e2eca985716a2cd2308759c21c9188caee4dc4dcb313709526cb51ae3395712e31c34ca7)
(k 8 23 0x2d6718b51a60338deb5ace025ad621d6718e5181724084096a2a5a10a305549525cab9271bc2593710eb5819d6b59d752462c212a172b28b50f2c39711234ece589187e24625631c9f84b21ce583f75ca6861c872e212c1221bc3c9c629c698692465f53b13b0fca6b422fadf837b366cc1aed78718b91361ec972ce0bb35c4b90212c918c724e29cab8875ad4b04b5552a2b3a6a3344d435c638a70658962b9575ac14649ce325655c9993f0ae4d5a711921c30e43a4608c9232ce7184b26a4e469a762cc669572c64ccd9aee1bd8309a89615121c4bace1e454495012ab396a718bb1664ec59ccb1b226a28d491374c4699831bc0a490e24e5aa6ab387935a67cc184aaea1381d46f1963654b0990bb1ae31c6592a1ae1bca30b51e4254b909a8aa92a244e313a224989992d6438d920460c19d671374d438cb38d91522343a89d16a4389b9971ae5ac32d852622cc6395752c52cb38f2be8cd246a98bf))))
(br 151
(k 7 22 0xd70e330e15c5996712e5f53b1a62c62ec9dab226235c9dae2276b2823212cb938c998ac8ea34c564bb5340725c91a0bb35c9909d8891911bc5a89bab2434e32cab582922d4d72ca434bb2b22a24c4ac84725a434b2ac6176b8838cd721aaa82ecd72b24c46997116c35c990a59a6a29022d62045997d1744c53513148c9c92b)
(br 70
(k 7 17 0xd70438d335c908b954ca286b8464e321c35c3f4ec49c096719ae2b85c82a2b21c66b94505a8d70b52e4929c634c878cb4ec2707193724a4b4d728a49c35d3b5dc2b69d89727e2cd6505d9ae4ec5c8cb2569a89d8ba5f44f523)
(br 64
(k 8 24 0x6baa608a0de518cd11925408a378b96b43489584b8d71bcd3931272b582ecd71ec23237b3654d3b08c96516a5ada121c49c9d85a9ae1aeb287b63c2a28c95325a4c4a29396cc54c5a9651315d43a96719a2757d13b6240bb4649293938c6590f1a629c4ec8693154c2766b87e07196a255192a64b49c90d5ac176719312b64fc5396b21d592e22761461766bad6276d086b90e1ae3345546b9452729d88756432c21cb90d21964a96516a334c487b63d4d0e31394ecb884a8cd0de2754d0b91ec1ed592642a663cb59372ec6592b0bb21e6248689d2caaa92d4d435c04e938d70cb11c638a728ad385c89da4e35c3db1e21c37b0623224e5a86b96626e5d96519628a4549b8b9232334598cb4ec38d0f25a34c2e4991152aa2e45987f13a29c38d3725a32d351530552d48c9592d63daee11956523)
(br 46
(k 4 9 0x5941432ec9554c18d6b17e3345a8b3)
(br 169
(k 7 16 0x1666b84b12d4346987193125632c548b94d44c44d4d707e1ae4385689112c6903914435c99015917c31135262238bb95e5d9650e3224564b335d3b15968435c5653b13abe84b52726e1226b86bafa34c1766ba761c64c87192b22a9a82d4e31722cc6592b1a61ae9d88a10d38c6c8991a46f09a8a49666b94326632c958b924eb5923)
(br 187
(k 7 14 0xb7ac622cb9834a865d93f1660b525c455372722ec4dd3524e137594c793f35ce30a35c435c1ae244e31a69d83785a8e32ce435352ec9ca9a0a1a766b87b28a594a68cd13abe8aa93709135c2593524e664278a70f62655908aa7656523)
(k 8 24 0x6b84b10e1ec939230aa82097215a1f4d738c258870aa972919ad0ad145590988988bb35c91ad62d63d94524ec789892326426e1372451916535c4dc8c8a22ce4dc7b1bc1652444395504a8726b9c6144659ad13229c6990f096ac97d09ba2a91a762b21c612c4542ecd71bc91a760914ec38cd726249d6b04a8de564259323482ce9d9c643535071a6a2aa15a1c64a84a99656c72d3309614491ad6274a292526aac86b959264d394d063d1526e1c66b8de2a409135c9c8af13a13a5d9c6264658d321eac851afa0b938d352469d821d3b2c62246962411921a4b49c89d16a71ab24d49392312305d51913a719235649a848ce32b49c92b21e9d89d90e1bd8304b1350966b86f10e49c1ecb2825cb39c629c69ab224e1c66b85163c38c992fa43d3b14b1aec185766c2b24c4d71590af0d72ec6694d25622a658d3132378690988d71bc5489384556421c691321c86b8f69d89dafa0b538d3513148c75)))))))))
(k 6 11 0xb30638794642e4b31ec11a1bc4e97627a4d44d95a438970b325e5085986b87b4bc4ba6e11d07925cb326252c4384b84690e2bcb914225411d554b92ed23)))))))))))
(br 135
(br 142
(br 113
(k 1 0 0x0)
(br 106
(k 5 12 0x232a38598968648b94ed232c650cb89672a6a884c4bb44c1532f44c53b44d15)
(br 137
(br 103
(br 101
(k 7 16 0x2c6a49314dc29c2b49712d2ea9b93b1cc0b319c19c7326ea292226e4d84b95908d1cc2587d0ba1614e4b382cab22248c96a1b24646524609993e25c5253714ea29193249d09d94926aa88ac97d52c26aa899b2964c415a9cb1e5244cd5f59c6c83793b45416760cc7a86cb85453b61c918275154dcb9)
(br 93
(k 7 13 0x14103eaa60ee97818a863160772345a8c5992086348fa1920c931c7750d3b544504a983b8652ee2dd512f450c54d7326e4c41bc1553713105891a3b8e65e8988ae0bd4c48719b31c5687d05a89ca6a2cc2d45d11a0fa648ee9d93a04f83d1f4bbaa2153545672f226aa18a981dcb32b4525430a895ab389da6e2ceb9ade2ce998918b54c52d)
(k 8 18 0x18ea484393a03598e3493713e4d45e85e93a17a043992628be50c63aa69d812cbd11a22a0f22354b16a5c8c714b1f41ec6b0e60f26c92d03c8b50be2241d98e0d9264518e61325c83f93e2de31c5187306f1ec3f88d2742dc9114e2ea2749a92d4dd3b2cc1ec979531230911ec10e4e9465e8730fa5cc194690d614e2dc639b24b483018a2f8a74ec31c398fa18e52c6b0f60c54ecbd28c5d44ec2a4792e413b5d47d31c4dc5ca5a1371bc4ec96a6a5649186b1ccb316c54c2344a97231c4e9a91775041fc5947908d2758f061ca8b520f21e8ee9786281eaa22d84682d88d1744e88a9652a2378378d20731f4518972dc61c2a47d18a274c94ec14e6485196e17459c3b93a2a254cc70c56ac07ab7a923365c9354b49b)))
(k 8 20 0x1dc2245989717213b27c5da662ae2cc13e599625ac73054c9f25e4ecb313b1646b9231ec504a89060918e62dcb331425ca28b922c2cc12ebb85896650c62aa226e5d94613e25e2a29d9235bc4589793724622cc51332e5311452a64dc8c94909128a2a2918c996e16ea9862a6e59aca17228a1729da666582888b14e0a71ecb31311665b85c8379352e24c4b30b32d44e5414ec0f627c5c86f2cc8309d15350c35c511432d4bb0b932d152f44d427654c4b4a329222c9717b2a662aee29c04e8fa9a843a86a89412ec2729988b246c282dd4918513b29c770a322445859d4525e4e8a484bc9d4ecbb1493142fc5189b0913144d0a4821d533153b16c4d4459672a630a14421c4fa865d85d8f65e8cb454c90454b90de5e897aa631cd9))
(br 140
(k 8 20 0x4f8589562dc628b595128e5d92f0bb4ed310ac8b70ab4ec2f4b14cc1ec559b20ab16e999112864dd2f2cc0b736410212d5916e999662ed171833241624bcab09992f24e1ad67156bd89510e50c518589761764d8998514b326e50ca88c928eb389b976a581bd4328e29c99a76296bf80b52744d8650e65985994b2b251c792865144a8a34cc4cc5b9472ce5d826d332ba9bae628e2a426c2349d0b922c5a962156514910564730de52d4313628ebc84c4a38e69d8a38bbab24442ac9b4cc950c904689b1b43887f2742b8691172ac22e4d8e651996678d3)
(br 105
(k 2 3 0x1765e8d7)
(br 107
(k 3 5 0x8a9312a29d8c9)
(br 152
(k 8 17 0xb88659620b512a9996f176454ab25e25a2cc272ae9629d8454b13642dca3855855a8e2ce3d9775bc2d699b1627c2e55f0329729784ccb91569d8a59460a8adea197308353c599762664bd3714913e2ac4e851cb10970f624a55a665c9965e85e8ab0ab0a79662fcd95bc17b2cd730d952c5f8bb1569985e99625ea194748c4ec2cc8b0f6286418a594625a5584ec588ab2e5330b793b50cc58ab28e4ccbb09996613313a5999b2be5846394752c5dca395628c4b4bb59c4cc9b0588a325e2ac4d8832ed370a709d0a91125584eace1542ac691351cc950ab28c0de28e8892a1745d9360de26e4d4b39565889a8ac94b13551c8a96707f4cc12e4f97a4a84a8ab2c4b932ccf)
(k 7 18 0x53c5f83c8244a2966a88544b3172324a31852ac172538cf28652c0a390e514a98b32c5512acbf94f02ae43aa2a1864a9e5d8b8a8218a5fa465e949062cbd28e918bb15f2cc8b82e450d39282a384e8b3a825254b0aca9606f2e4a596350c4cd7754428c4eaca2822e49aa460252344a8ab2c4156378324a8a864ccb11511742c84e9464d99e6585383348109633c3796648c2ccbf29e0d66589b0bf2dcd9))))))))
(br 136
(br 113
(k 1 0 0x0)
(br 107
(k 4 9 0x449312d225c599151929d8d3)
(br 110
(k 7 28 0x8b16623cb1051ca7aea254399552be589391122044693724e4d409d33cb31369d85994231c33c5996a1b29599621c2cc9593e1364c89e9922dc0a7966174a3aea4544aa624d4a481368b8f219c2cc4f93a53cb194b11713e95a7a11730659a6e998d3)
(br 140
(k 8 18 0x4ac0b15bc5088d16a31464a7627a55cae8b1aaa5942dc9992a12b4c4b38831665a836d3b564ab13b53c12e4c45997d4ec6d91e0cf13d2cc2ccb512a07d2ccc52629da6e25633cc704dcb34eca489d99636cb3a8a0aea8a5d88f1560cf2ac589664ac33cc71b6939361622ec4c4588989061f4b38a7156678b18b50ca214b30b511e2cc1665aa7a3245b88b8b3a8a5882ccb128c32cab15b17d33cbb4cc5d4aa89716a9585b4952722ea33d3d131554d92e45e4a38c50989b2ad898a7a0a09566d4750ca23c5c89528a3145d43149d8bd28a2ac53966b1a661310550f2999623644a99616e0e62ac46833a8a599b60b15d42543c885152234db25ccd)
(br 103
(k 7 19 0x26a18a5192f0792cc6581764e8992cc5588302e8f62f41e49f15251c5b89912e2ac4aa6612a25c4cc5d16609527cab0952041e46913512a5884cc9f07925c5893a12a4cc5897a12a58c59859b365a99613316a4ecb329c27a2c53312a133274288c752c2d85388aa662664a93b2ac52c6f1064bc4eca313b2665d9362ce2e20a95053316a296ad996938ae827c4b9962ac5dae208a2b69796691a621674c487)
(br 109
(k 7 17 0x4ba5622a8b899aee22a2aa2c63ca2e0b345c958a91563149d0b355c1e4b71161622dcaba5aad85899614556c2792b09d1921e445a2a9b82cc3a85988f5146289558c1e5150b311a25451b0e0378b2b48955d4cd026c58a764b88953c25a4ac9b22a2fc87)
(br 152
(br 91
(k 7 18 0x2c68a85c9150a0937454cd4ec57c1625989f12a2acb917e53c4da7a1563344d9460b32be4acb9053abe559374cc1552b22a45e8974dc5c84d9166caee2ae156664638b14f46285989b3644e54b16356d2f03e8cd4dc4dc8351c2664f4a71553646287d19a2ac6645597e27a3152b48c4cc4dc63a7648cc384da5a5d85894717a514d3)
(k 8 18 0x871232569380f29984e8a314e21d1527c45459a5e5c8439b213305595513a2fd2b0bf32d151a616623ccc9b2065a2a48d33166364511452aa32853a5a5c8bb1ec48d4104a94713e6592f1462cc2cc2cd3b0598a3a663c9452722e44ed2b32c524674544bd230a592a264419b234ccd0ab28e09dac632cab18a0b52ac59a5e2ec4ecb394526e9989b92f266bb814e659564d45da8e13332c598b518a4f93625651cad9a624e9185851513e48cba9350bb0a332c4ad231a6aa89d8990cb2465e87a17a07a03b454790fa2a88a86a2aa9a899963254ab0952aad282ec9192a5d427a9593b554a2a5a5c82acd908a97526e558cb16a2a8b301eccb4ec97823ca393b32c4cc9e99b1529588ab6a558269152cc3649e9336141ec850b32569a8f22b65146292b48c26a4549e88aabe558958b327c2ad2f2e616a51d2319c4dcd3334b1))
(br 100
(k 6 12 0x24e5c97658c9e8ce8ce96a9d8c556c4b89e8a995624e13a4d94617e2acb295d272b6963050a766582fcbb53d151a613d45523)
(k 8 20 0x9504b91e668d314624e4eccb05596324e53d1556c24e1729d89f4544ed2f2cc19a23caa95622c5190e48c49cbb127314334d90079454b32e46c8bb18a25a2ac1e4d917605aaea5d9464da7609726c952962fc11c6990e1761728aa9e24612e8a82e5152cc1d45993628c6c8c51a6668524668a99565544fa2a14629c5daca16662822e55983276b088d0b30872ed53172ada4e5b85398328254c3f85c97627a14625a2e4bb15534c5aa7616eb18c51170f62dcb356c6c933026d5b4ed4f09e99113d2de574b926a4e53b2c28a82ac2e4b34ec4392e1414ec1e49aa2a5846c8692f25956905c8c7554b09532965045a96518a53d2313d2b631407518a9e96158cdaa464549c89e9a622a2d4b497d2ba4d49ca766681121129c976ad82ac9daaa2d657ccc9535a4b295d0aaa6eb09334541bcc549cb1)))))))))
(br 109
(br 106
(k 2 2 0x4d45152b)
(br 102
(k 7 16 0x495652662ca5153b13b4dcbe8598469622ac2cc1554ed372c4558f22264b8588ce5d54105586f12e2829ba768a84e52b24a0ce0854ac928d958c9c84b89592545c6c9391e54103cac6999022962824ed37137464a7856d3b4cd590588974ad531371634cc92a8e11a3142150d15610a09b1e4518ee19cba8572c52f)
(br 139
(k 6 17 0x1560c51552c464a66ad862a6e62c1e52b1375cc2343b85892e4e8d326c1024d8751325cc2b212b1e4468891522654126c3e90a16f26c9b9622ac2d8cb2cc55411a4289ba6a16cb31333145d8cb2453b)
(br 137
(k 8 16 0x5b9661663e8a098a0cf314b88bb07315b5144a8cf0c51a42ca598fa58825cc50c528a59a8296861cb14542a4a0895a8a2b658a3213a282a28c54cc177274b30b399e2ce12e869792662cc5c49993abb83ea7629e5245adaf3429ba5a12e064ace678b34b43250d61459d2b0c90a28d62cc3ea921d45889c8c932c9da2a9a84d414525d350bb59c9d16e4dd33102434a9ab21321764f84f87933c4584e95a2a41ac6792e314132868651625b89a84ca1a077274b12cc2344e8679922fc5483b91526a58825cb31624086284ca1a5b8364c513a2822650d4dc9b09aaca194be82b8c528a56c4e8b2a1a28aafa8226a56c678c51522fc752452f)
(k 7 15 0x5986494128a282a48504325155dc6594f28e998ab8ada6e0d25b8cb4ac2ee8a92b28eb8959013aad90210295a8211a0f24e92b2c42dcab0a33252f0ab0b34ac4ac7d29e5553515726a33c4a9550cf3143689c9662dc2b66489c96653c95a8216656c9915528a5cc9b9351a609a958cb2c52d26d3b)))))
(br 106
(k 7 16 0x12d2ce55c938b328652cbb08526649d2b4d44ac4ed1528e4cd3113528208aa824cc9d9614d420d591925d95344c4cc5d855a8e02c5352869d90d13521a968564ab2fcb95444c43c8cf2cc22ca3a822ca2625da262622ed2748c8c8e3)
(br 139
(br 107
(k 4 10 0x8a828c8916645464aa22769e89d98a52c494d9)
(br 100
(k 7 18 0x2f52b21a5c8928a18524692765c89d11527a93858a46958cf2ac26e8c80434f454ca18554544e8dd4ec969369589da662fc918a1886a661334653b12322a11225e8aaa295822aa8a5648c5453b1a4b90c48478dd2749aa5648ca0867a32939761ba1566787d12e19e19e19e51a7629233c33d2722a4d4a0a862569993612291810c67951292a194b0a621a9984085f92e8c825c9f1625dc8c94614b62c9393b25691972658d3)
(k 8 21 0x12b0a14ccad80cd1e44e49d123276ac9354f4ba835a8e58996196a488a9b234c12d26c93a8209d936a08dd2ec0bb524515514ac919411352fd151335640a089a2769ba565995917e49c4ac66a4a1514ac2cccd10e49c5fa4613b22a4949b2ec26e599a62726e9625b83744ed3d2a29a8aca1a0998ea59a3219614304dd434eccb1664d8518bb2b293a324d49282cd5912a1764d92504948d2742cc379232ec429964d46e97258859943065966232a1a4e4dc9190d504cf02ea8a90e48ca0893941244ada560c519e2ec6c9221ec438974641371450b32c40964eb0a99895564958d3464918919552669a94711243468c145351964dc4bd3b24e525151b20cb0cb5551926a48ccf2e451491833c33d231b20d92c465956156a3972ac8519761275249a9192825452b494165166a4a56272658b1a822c432c32c9ca2a9285251527299899a32141276214449666c8d3334bd)))
(br 103
(br 113
(k 1 0 0x0)
(br 145
(br 137
(k 8 17 0x16213c5390ec392756d2d36e2ba4d44285386495a4d44d47d0a098a3c85055b32e49c979535944c4a08c38a74ec8516cc713e25a1623b89f11a2dc1712b2504c713e9d8670bfa8227658a5a2d8595874d4b305fd3b053a5a5896526a25a1469db0e25a939665cc25d6b1ac61c56c1e4b305990a418b65e893849c4b1665e93b52c21a6394113e21c1dc5ec6394335ea88a0a62099544b313e9d83b82be20c875442753961c349970e65e85056549c1322e48305f2f243828263906868b316f0a317c730d627c5445689513e2345e9350ad504770349061dc399792be5b8b293549c2f4a89732de1412c5714c52d2ec58c13a5994e15c1ac4f15168c5d86f12e17224e2e55f27c16661ca71766dc25c9f1dccb)
(k 7 15 0x5395606f132156468b556421479058a6210a3c97a2a29a9665c8a1856c365592641e4ad841a865e8a1a6a9892226a56c2c42ac598b517620d311925c9274f413b2cd3d28652c929ba1561724bcb31465050d046a7a1a458c2824894e9885ea8e19211c15d572e44c49713128e55d3b027cb14c4a38fa0bd4c49a94149c2a25e8c9434cb))
(br 93
(k 8 21 0x41a4a49c50c26c774ec2cd451410c70c72ce4289d89d8c931c4186526a1925c8ee06b08750cc952551043aa25e826c5c87d14921c524ad1dc1f5730772869d83b86e0b22b84688516a5cc4198e1669393a09d1dc59c282b39430fa4e86b21c21c8d16e0c18d620c1f84f59c5b44ed411dc504648d26385b8b79513249a9411065954515318e2f4a09352fa5a8b3843a6a2f4651390b5173274c910610e3249907b4d44d5272e52d44c2324e4a094913d286648bd25a17a504591434d41435247717a165670b12820ee2f48126a59a2652c92a6e0bd0b389b5049b9732de4f4a19352a62ce4e5594b5132ea22c8ca1a0bd0bd2d42753b44cb585e93b56c2924ed132cca589da862e44da62978cb)
(br 85
(k 3 4 0x1452cc9d931)
(br 137
(br 65
(k 6 13 0x1ec2742e4790b713a524628b92143142dc274b90992b46acc55ad2d26c214ad9660912cc4385cab65e8598d69794b)
(br 89
(k 7 17 0x5889e84ec40a5ea2919086a5e3a8a2a824948d0bd1940b92148d17a6ac96a6a25e14126a4292d26c26cb11372f466c6b12f62cd58978b90b718ea08504855645385c97a4d53b1e40a48f6978bd5ec9696a1412765248d17a19c1725244f5854bc628f217a328b556c2146f09aa6e6594b)
(k 8 22 0x36962659512662149b18e10a5c8b50b12dc10c990ad16e28cc18650b723426c5b0960aa0ec4683c8254a28751dcc7172ac85b03e9362586512e4c87b16a05f4ec21c2a93712e204258b904f14e13a548b711c2721d4ad1f42ce9983aaea2c82149d3143150d26c08d0ea1f49b59c8693b1ecc90b2ad21ec3288d09616c3a8b518c063aea648ac96559c31d5d0b916d282314c70c71e549062a5a86817264ade4c9363583d8870b707d31c11a274c71522641f44e9922ca5b83baa213aba85448516d49149145504a8a5a4da6a0a19530594b4770d227c9b04da761ec7904e936318518b61723584d8fa2d4b14bc4ec2ce2f8f65e8588b710a32c73)))
(k 7 19 0x9d8b32324944d823245ab226c8a8b3a4e14e0b3495315c5432c42b28c93524e27a9daca024a538e61f43f96226d431526489a919192a59962644c4599254bca9941049c2c52528a1729da5e5994728216686892a6a4c49b8cb4cc2dca3))))))
(br 100
(br 93
(k 8 25 0x4b4ab97207d4b48a843a4a244a593d514bb823cb95642be5c8c52569c9410752be1f45149e87d272b28b9ab225aa083d88712d2645455f22a9a82e69a85cabe55c9794b132a889aa7a0bd2ae31d51564b289a94511554d4109d0da2f5395e410e57c368991161ac8114ea18594968b2b122f48706b2dcc50c2896af259465aa22f2ad8bd0488f625a5b810d511f4a1050aa21ad150a914b29c4f81f48533627c9d314544ada86b8a261722825141895048717aad96f26a1424b53d19b4541dc5e9730fa32d5944d0d0a88a29152844acc544c5453d15631c5c831caba26a189e91e9d843420432c9f2745ba262264d52d172938dd48c8c949)
(k 8 22 0x9d1250a71d4b128e1624f8a191e11929c24a9ea922c4a913b454cb10e2dca9862a5e34ca088aa6a14524e23cae98a4ac5c84ac29d1359421c4e51356c479a62264953d26a0275716649a94335689a2a27244d611475649982e42869ea26b89351ba13961caf9574ac27d3328e434cb14f0bd256264a328616210e3149284b84396295832eb2a8a62465843a7250d151532444b422a4e9429a8b928d130b7a262566288f34c32c2742ee3e9960b110e1f462ae296a262453d03b88914e0e635827d432e44794611334cc50afb16659334ec6eaa22260a70ad9621712eeada2a4389115317a4ecc50bd65c5dc5b8d689946a0a4616e2ea4e8a314e1fc448549964cc2e2658872a6588b8a8e4ac6294126a4d822a4ec44972564a090d48c4d8919a61512e49da66274ab))
(br 85
(k 5 18 0x1374bca595313b4b44dd3d24e2cc928e32664ac658d913a51c58923)
(br 145
(k 7 26 0x494752762a25baca24a554a28988e324aaf93b16e54d590b344c226ab8e31a62fc5d8a303aa7638c3e871aae44c5f18e51c4b88993e0a225c639471cc364690512e49385496e335710c658822c718bf14625c172a88e322aaf86accb2a238c8ab421165b8632c427a5891a0b88ea57c572762dc9f0599964b4518bb11a4189da669a87190e053a6a26a3b8a12cc418544b116e20c16658ab2b88e325a5945d8a3264a08bd)
(br 94
(k 6 17 0x4b4454235371c697838d2f60c5149d89b9151c633451a5ebb89d8b756412d2de9d88f2865d8d34d42264554528649471abe13122aa29251c64396b1721511c626a3d8b94bc9986b90e4ac6991511e2fc518b754ca389f)
(br 88
(br 160
(k 1 0 0x0)
(br 67
(k 3 6 0x13b2dcb787f26d13)
(br 49
(k 1 0 0x0)
(br 151
(k 4 9 0x2764f81423a8369334ec4ec9944c4ed2b2cc7195f)
(br 163
(k 5 20 0x1964642b21252628cae24ecaf91532d4324e54c998e30e34d4398a317634c4c8b7)
(br 154
(k 5 11 0x4c82cd392f22e44ac995444955909f050a5659957089a5652ccb13b22aa1a6216e1324ecb34cc7192d)
(k 8 28 0x4c4959251250b7102988af9191450cb4544292518a9885a4e5951572be2dc2b88a0b316e3344ec5b8cd1ed311152769989d89710259cab93916e31c8aa56272928a193322638c570c3a7632c718851b2259451d44681669592529c8989b05755c2569d8a12dc718c7038d3122aafaee6845d09d9964cc718598cb1514ecb38b72ae5152b13345419d1315760c0ee658e315cbbb1e2764cc4ed2b24a2057d0cb1451969d94b1bc19629d3b16e4f92725ab881f85aa760a2c789d96e2322d44cc9592525a49d5f3062057109e9512fa2052b22a44c9b9252325147513b24e44c9f09c8e313eafaee265651392622e28a9131332dc9b92725ab584f82cea8a869294526e4ccb5865a4e4ec4c84c4cb26e2869289daca22638d572662151915b2665b92d564256a88e32862729b85993e0ea8a9591392a226c5c91524a99892a4e4b553)))))))
(k 7 22 0x26a26e59856c891ba4b42244089929254c34a2a26e37497ab20ea2a25d92d4d41ba5da7a3644c4c51368984c89da6a44c518bb2a24b4a0a66276958d32dc12719a5989b16a28496a664ac898a328e34c658bb2ca3148a8b704aca72cc9d89b25a22c38c929271222cc5c93332c89822c0ea599428994919638c1969d94e8a8598489964ac8988725a2149d14634c5da6a5049f))))))))))))
(br 113
(br 145
(br 88
(br 136
(k 7 13 0xa5a562aa17a96931050a5a4291934a57927051c952764dc979614ac98857a328e8aa8aa92e34c53c8d2e44c49e91905793b27c34cbb214155390aeaaa8eb0a23a2e4aa8af0b30d35553718752c2ad311314bca7857931142554285394f545)
(br 140
(k 7 16 0x26e8e88518e55c7d07d4c44752b24e51c5d861c6e97627ca89552560f225c5649d12632ca8863d5f24e5649547487157043a7622d4725e5443744eca2b1624aaa9372f2284555311314bc9f17f0ee49cbd8cb2768e85597623a27c23d256449595e196594578a292e12e4f84694712c2bc658bd11a8e89d8851964c457976374b9)
(k 8 21 0x5147d02b89f28a9b95f554a88aaae22862544dc578791d53907d4b44dc9c8ce51c21ca79760a115657c469392fa5b4b2b222ae51d2d0a18a1644555512e251cbc96d2545c5454ac2bc1a8952be23451c4b8470aa0d45ca860ea2caa3857aae3582589f62c59a4a18e16e6984f8932d44c8b695624e0e20b653c9514e9683106a1d451ca588f0254ad235430de2ac6399624e3b81a926438255911263982f24ec2da8632c952e405c4cb21d8727e469392ca2765587312634c21c7916a92832caf8499562642d53b1911dc7d1724bd3712d11610e04aa8eaa845b0a1b45508b4942f91a12b2ec730f24dc4e8b52f460c5645ac6593b55434d9115511c4ec592729b8b0899ab2928bf8a9a561dc9391e2561569b8bb4bcaf47447423a3e88725e374adaa615e57c978978b5184d688ea96d585792f1dc474b924e9893d)))
(br 151
(br 142
(k 7 16 0x2d42d44d4ab08724d2d08b2442e64996e25a3b8990a781e96e51c63d4b244538ce98125a29c870cb90e1565c87726e172538830a717c599160bca86438b326232e8c86f06e17c21c379565d84fc3d31e5a8558b31729397a166464959314442dc18c4ac6b2d4438931452d64189591624a04ab02aaa6e2a29888724e558378ab2ecaf)
(k 8 17 0x5b8d64184f82dd2b284498b306b2f4514b90aab2611c2ec9a93717cab2bc15b2bcb68c720c5590e17a3c8958bd2d416e5794349c2ac2448a93d49c55c9f2a215631656caba4e5449b95e05793e2ac214bd564939722b617227d5951c12251cae96a09e21cbb4c431e2dec08b8ae6504a385ad5155ca585e8ea9893f5542625795722a4952b4649682e455a6e4e45d887133172554b785596b5142ed394f45a52b14505790aaa89c94210a3ca620a5a8aa391527293a220468992ec2dcc70bb2ac871471f44f84c88716e1662ad2717127c494ad09897a5d9223022f52b0ab03ea9e0de2fa5629ecd84192b2b4a385591614217c5597613224c4594e0832ec772bc0be5788709595ea794b35622c515591734fc29d2d5550d))
(br 172
(br 106
(k 4 6 0x2449528e554598464bd25a4d479)
(br 91
(k 7 15 0x611122324447d1372322324dc98956444791652d6868a58bd1744c49a91d2fe594bc96107955447486a4abd8a58a3a324b488ab6232254969114f44448c97608529c2e55b0352542ecad0830ec2ed4b12d25c3d89e857a1a1f44c5532ac4343d98e4382bd192aa2e428e92a3a21ca596105ca3a9888ea9e4444453d0ad4346b)
(br 94
(k 7 16 0x13b21c16a9896524a52c4292234e28e3c88749cbe849c875142d2579433064a821c4a91a12a419552e40911dd7707911c5785985c8bb50c4996129e2bd2714e15650c458aa92a9b83d8bb1163982bea29332a24686f2ca20c3c88c88d49c5553125a43a3a2620772444f8ad2ca2ca3a8f2262438ab8af494aa851c4888c95e43a8a868c688513a04ea1a43a8a25511)
(k 8 17 0x1ac4949a888888a963588557c2329ea762aeca84686b13c4749682b44188d172af9964f432c57a32232ca89ea222864653b25425a25a32d1d27a4ec2e5112544ed4b5c4234578ad23a1964a8b518e3a8a585a88c8764453b0f622c6581acaf2542745a94e23a22cad18e3c850c699192ae4c4bb1ba20c254928a8a325c82351d2b49d8790ad1721e4c721c20c2765a89f2722b47925a1311e4cb0b50b55c49c95e13e4649514b2ec254a89720912d4658b904aaaa274359252625792d47429c5c84891949c969374f4137254af172888ab8444bb2761e55f05d93e5792715723aa98539162b4464b921cab))))
(br 158
(k 8 19 0x4a9724f87514e142598598d88b89664f8a59451d4374cb4642e47b15a095464bb18e1323743c8a115a32c5d90e2224b4958bb0f228427c5d92b2bc568912dc2aa8882aa8c97253c5393e4b4444c70b91764385c8cb244508ad1112dc8d171106254638ad96e16e21cbb49c2cc9b9470b3444658c715a4985c5191951274ec950af5545752526a13e26e88a8a4c432c889711764ac56972558af9470ab0b30912ed450ad4d5270c712d15e5ba9e1964f8614910ab2b6578a399698a1a0a786b2564b9a72be14f27d3713226e2aa61cb31569d88714e49caf0990af2acbb18e13527c9b92b0995549397224e4981e4af2dd15)
(br 53
(k 7 14 0x25424e8e96e32c254d313a09f2568e92d0b734c4e95622c1a4bb17a0831168e82ad0d49c508b712e34c2f4568ab10a1dccb02ad271264949d4648716d11d1c4ab966232027d3f32c9717a17aa381e8ee8e88caae1ab07755d3112e594a3a1a2864c486a4e354910bb9472628e8bb95613e9289924e55c254988bea8a8884389f92e51c27d510992ec27ccb13f2ad1915122212e699652dcb9)
(k 8 21 0x1572e5552c20cb4748ca56342245250b923a0cea792715aa185551925abc812e6595649c5d82a97a2b48f0bb256464a107d44415a5e8c712e34c1568e84897a4c4274832664f8991420309962443b93b17a13e469271a68e898977286554939572ac6385e9325c8286af85eaaa4ec9993e264bc823cbd20c6e88e9564c4bb0a12625b8aa84e9552565c8a392a49d1107d04e9065d94716e2224c813a5d8ab514928852aa32c4f88d2f44b49895a31d0d09113227c6389709709931cb919732c2ed5114224c4c4a89560ce5ba324388e8509a612c4589d27613a598498b721c938498b324a1424a8d51311663544a8971d42f49d2442ac4c49732c1328e98e09f21c2dcc712232c3e95a122232939471274742ca8c96e31c65832c9113155d0d2d479))))))
(br 142
(k 5 15 0x4945695f2ce524a183293a1564189f92e1f44692b29ea5947)
(br 138
(k 1 1 0xd7)
(br 149
(k 8 25 0x65858a8a504a6965292215192aa24459c57a1a2cc568bb1721474bc588952725a8868bb1962d44f8b92342c49917a21a28a464850b12d44a92d28e5b8b28874d42ac16d375650275694d5912fa5e4b083aa7a5349891925a588b71761634d4b905889d4d4550989622ec598a58ab1962cd3533619421d271352e496aea10e1a4208938fa32c5c8bb11e4a8bd0871724282644394752cb18a314e27c658bb1621871a64dcb7176b782c4254588cb14e2cd87375390b11cc5e8c097255c96aaa0cb172558810dd2624d41f52715634c8c92d2c427a9a96e12a4f859c2dc58ade654989690b1ace2dc7d1726e95725aaa88517a57a2223243525)
(br 150
(k 6 19 0xbb17250c1764a8874eca59271ae6a827d192d633c409352ac4eca3a6e04f90e2ed192722b43e8d715e4cd5f1624f4868b72a64948892f)
(br 151
(k 7 22 0x834645a84993e1222ad3b11916727cb59372b622caf29e0b3214b92625149a85a89d93e4c52513609109da4a1624a93e1225c9ba28416219c538539562dd192d4a29275c452c92927116a384faaa2b45d93901323a95e13e26e26eaa83a9394c48c95e5888309d1fc554b908313e4289e89e8894e42bc9f2dcdd176888d7)
(k 8 22 0x16e6b824cd74ed5927e52ca294128e4cc4a85645993b1421962c65a8b725441a6e24a5c859caf09f15e275594cc6ba3209d9722845e8cb21cad86e8cb52c5d4790a596a2844c8c716e2f45c9334fc9b9254c415e10e172418b7126b1a325c421cbb15a4c52711902bd473752743451827c9f99528a0b395e4f8b34dc51d31464aa94d24e2ec569332c404fa4a5144a94b0a5a3241ac61254654713f5c4569ba24ea08489471194942cc928ea2543e8a124e20c56a6e24e989331ae55486a7a087434928d31624f4a5a720869ba2b44194726e9393b4d40ab9391d4a7963296ad8d31065e44298528a98886a6a24e8c856459d313744a893a6a514aa94910653c69941272435471312824e44f9632924653304f83aaaa5643e86730a28e9a9634c44194512a4e53d13115515551c4296220cb294527a25458c9f26649c51a6e2ed11)))))))
(br 137
(br 106
(br 109
(k 4 9 0x9f27613b2425d90e1f4599190b14dc29c91)
(br 69
(k 5 14 0xc51765ac5c8c717e54c4e8a71622cc27d351534740bf48441ab61411ec4fa5658c5991923a4c523)
(br 93
(k 8 25 0x1ae8bab660cb88934b42bc4aca58bd2ba55c5790e52449923266246678915045b4266969232be4ac48a82514ae96119e4dd7901cd231ae124b4891292a0aca56413a8b945246282998af24e266b08a495b4b4ae858ae22924ec91ad25645240950cc8d4b4918dd33d3508b97e4ccc501cc6b0af25ab294105e99e918c50ada46bca2e2ca08bb0240a8224ca794514b524aca668c91d0599191ba4cccf17d192474959351194cc2668c892585172b21d491ade0dd33c12a18aad95e9182552d1322442b6a095728657a2e1328ea4202cd2326a4ac439061222744396ab78c517e27c9da621374ec4d44d4afa92484c909d33c418bf1ba46515)
(k 7 14 0x53857a2e2e4648bf11d1532b6499ab09f23acd98b2f60f22cc6486b8b3142a496909ba929a86ba329d8b58af95b24c834545c427c932f62924c56305987552d1d0b89665948ea762e2ad99e23a4649994b0ea22a6495b11d33cb10a0a669589193112b4841268aa3a45cc5))))
(br 109
(br 105
(k 4 6 0xab8a68c92428b81cc8692e9a961)
(br 140
(br 155
(k 8 17 0x11a2545392210a0e45046d04bc1f26c790911411e46902d62cc5192166588bb09c96657859822c1f314471bf3162ec58875035234578b20b325c244588952bc458bb29e3e84a8cf1665942a8968cf3143a86795e0cf12e3e85903e95e5451509b09b25cc503ca9a2ecd39892cd3b09727e27659842af219e15ea696927ea28b392a8b8c18578951f42543e9620fa2c4c90b116412a4b98a0952c4468af2fc4b46797626631425cb10c22ec67966888e628658ca888515d5342c4595690c950c678ac91d4fd451456142223a8ad5d41bc5e4851624a8648b145420c548931762cc1a4ad0b32c420c4887929c33c5d9920932c4bf3145708e94e18a29cad0cf12e8888d18305725c5dd3314e1328a82199e5b8679920c91f4418912ec254264590de324152a281dc4326615c4998b25c7d1150ee25d432bc65)
(k 7 17 0x9d97d0de2be23541106324b294d28613366cd6965059a76a08e61022b825a9fa22594649432823285b5414ac9c84d8cf12d5349da3a2760b325c25c4ecb1222324730ae1953310616727e4b98747425cb496b2c612ead94d3362d2534834ac234bf45c326b393323a4fc4b43365949f91d44567256a6825cb15e42c54315b5054f))
(br 100
(br 155
(k 8 20 0x22a9793b27a09d4bdbf26c2b4398a662cb384d84e8b131426c628a71761362f92617e1a858b16162bc8a90732142c56709b0a94444708897e2ec588a91654508d10d26c4588917e2ec434a71523482984e8b131454a8608b13a224bea1a1164293b03b93a17c0ee2249990a4bc4715a4342b45d94eb38bc88b04bd450d22391d2b2435671a32b46d0b48a2a2a2248b8cf22228a9aa1a4fc4284288e3a859c6915ad784552f13e1d4a08b105909d2248510d2fc4bcad62c14ca288695a59424ccf26a12f2b4751350ca2d24fcad215432bc04d9122756926a12f13a11c3f1021dc4c84590d26d4d0aa57821422c7b266a68cf1a11549f0cf2a40ee578444af26aa685510a1522744d89f5a4970cf5dc2a4c509dad20725443299e568594af11a22c348a913a2c44f8ab9369f83d8cf14d20427c5514d2240cf4bc9d91704d692ec7d)
(br 175
(k 8 25 0x21c850872ec0450ea1dc268632b427ca917e29c1f44125c10e25d4553432c978b117e2883e8a612e2a82eab61414cc9d92f15b0a64bd2d1b45148909f4549d04b92f2b462a1a10e434690c50fa0fa5d8b1204504194ab845c65014c6719453a5e14e96ace0ee4559d08562d450978b499f2b6535110974b54522a14e4553506b0a627d6f08714e29e32c971ec2fea2827c438d622a9986f1761ec62c6359cbc9435049d13515712f59c58a8a1671625649d1023a84eade28ac589aaf25857d06b14d0a71ec515692744bc9a95a12f2b4cf1652241bc605354550d2bc025c8d5148a9172b495ace2764cc409171f44cc282578d61f49d2a609f15e0d64b92b59cab89335e62c2bd172c410e20d6709d89f2a6b38ee316ab9172ec28257953162bc88b92d2424542b48aa6a8685d8359626286290d2fc73)
(br 180
(k 7 15 0x43a8a594a9957157444514534ab93f274594102a989d31421c4b90a9da5a2a68a90d0c513b09b0643a8be853a8a16850c9b18a2093a2ce2f8628d20bca9a56488a8a5947d1572ce0fa55d2d54c55c9694d17614d1d4568a6b7215a6795e3150d07d0578dea28ca978504225675143e8a2a1a10243439e25c4da8a2144095e978a290d654c2a2e14f4ed21)
(k 8 14 0x4282045690a10a32ace5e5452a622e4743c839a564bcc50ad2a403995aa2aa250c5491a0c55149a8b093b4ccab97714518a4ad1713545427e3144fd155151d15909b5152f27425615acca8a22499897a2a2566288d4342b44687d17128a628578ad29ea8857a920af25d6123a0f617125c7d13632a0fa62825d452154d02a45f8ad25d4521c4fc1f52f5dc154bb8871b40973154f0f618a979352cead93a29e55c8e84fd6717623aab888a9a2b410a5056733d450c51735153b09d0fa19e2a62741853f25d674d473025e504ad2bca98bb33cab853d4556c2b4c54352d))))
(br 95
(k 8 18 0x264a990a4557904d966166588544592bc2cc7309721c9d12a23a2229992f314594a29110c545c5153326a25e8aa1a0f2244194598a923458825d0d1664e815cb316262c2444e8b22086c8962541224c98a135274244599322546291d2222c45506ca1a132538bb15210a5988698a474265111622545f0c50974346908898a29a4685893a2547309d04bc77274889324744a8b12bd370b31410a09325dca98b12cc4689110e4e895059a2245cc504ca824d42bd1128a328888598912649592109108d5352f091454274aca6a22245cc54355f026a42af22345927e2722bc26d0d0e659895073314434434c521d2d)
(br 150
(k 8 20 0x17d05502c4695a4bc8a921a2cc56a8a5d5412ca14115a578a08e64c84bd4553414351499152274264851392553501ad3512f2cc5255315a2dc992761a44a8fa0952dc588b30b71f46c89d1028e84d8b106b264604b688128239821c811b28e8408fa6285e4cf0132c98731ac1acb12bc2f88359c59ca70364359612d2b38851f4bc8b102bc6b1944089b254b707d13507d214b70da3644e8812725a453a1a32c1f45480fa4ca8a4d49d2cc1661664f9320e6588a72d22a44391d1b262a220348a92544c82d088952328d91f40ca0ca6782d1f4408b11323654510a1768689a8ad14e292365451524384b8b32744e46041664c8aa15a8684b8fa0a432c394d4515411954ec4d51d0ad1a4b48d91cc8d)
(k 8 17 0x13610a2f23e9670734cc4d96e5bc4e89315a1332dd0d07529c2bd4304c8b20f20e62dc4db225a47d3160631dd430811325388d04d8fa504ad03985b8fa4c88d222868a933c33415c4d89d50c19ac28a70771344a94313a2b5672c42a40f2409222b429cb10a91f43983c8a089d4445489f9624d8328792b25251d31429c2b8b112627440813eac8b1144b2855c9950455d791174e454949183256b485b885235450a182648562c9d97b5bc8885145055f74c205510b2af6ab9266fc11a26458af64ec2d8bd93a334a74bcb3))))))
(br 103
(br 145
(br 101
(br 138
(k 6 14 0x1394d4348b907516a272484b196d2e25053f474b49272320f25885893937425c1ac164b910e29d790a7b2e48454c9fa6e15e9aa8615350527097434c9)
(br 178
(k 8 16 0x4e856a1a21a1a45455f36650c2e5710cea7eb788e95353c970c923a504c5886a223749ca8a2e28c8c795311a434434ad1221925181c4a08a0a1a9f8434a9a7e5ac9dafe1512723eade2f2a792e13f434a715362c2d4b361c2723e88d0d62cc2e49f96a54c4450d0b9465270970af2224849c9514fcd798b10d54c1724e5450f22bcb328615e50c4b89d46537046a8205b2bca585792e3162244988d2cd390a0b0e2bc505351625683b89a92e2b84b8930771ba1bcb31b42b4a30dd09125c5ab420f225c9f0b528615c4686d2ed17)
(br 158
(k 7 15 0x274274b116a13116a2345993a9a8c3a6e1f42749a9630fa26a9b8ae14ea282cc9d9714d492939162664b908d1352e50d13708d2e46904493a67c11a4b89f282359270b92723e8a718b4dc8699213925c5a83263e87529629d4532511)
(br 147
(k 1 0 0x0)
(br 183
(k 8 17 0x2722f2434a18d22a2c584b84bb161b42a4472fe13a5391a9f828c53a7e5885713e0d690e2b4b118f6245995318929a4b46b50d24244458d350812cc21cb12a6cb8b093127658db70c3aa6296468b169d5f05d8ae1351dc9f95e50c5989f2a6a781f55d2221391f53f28a192a18bca6a1620f24fa6213e2350d11926a4e44f9452cd3701dcb11f4324a28571623584886b09b8ae3e93e1625981f4c954c1394958b2f24d49085c8ae1f49684baa2468a293743517)
(k 8 18 0xb313a28a4355f15f4fc0a2ae65b51d2a628c2445c85cc971dc3eb1630654c874fc26adb96315c2c25cd3f26a4b44fd792c6af8b18b9434514b365c62c13528aa79531dc9c83ba6237686b6e0ee025c8d6dc775149893b272e589893b08ea86a789d21ad19410c695a17154cc49924e416a5c8af26a54c498a314e32628c9da8a8e8388a72c462d411694353f166c389890d15f13e176869191634c5b72864841922f29a96361cb9aa60b561c9a9452cc50c86a7e0622d5391934ed371730d5aa65ac324b12e66dc24a434af17624c6911ac3815da165c28657a7e52d17))))))
(br 93
(br 89
(k 7 20 0x222a785e92d0fa93831c3e893946418932fe5bc978a917c31d8707d24e3383e8ee25a2048886f24e2a43b89f2765c82b9220e605520c908b50da57c9784e9260e65eaca11a9d9114dc2741bd3715a19c4995e18e2d4302a889d4dd190398ae1dc1dc1cc5720c1dc6504c9224f8670830832646f05b10a4e43b9111f41224196a1221cc5a86716f2b62443e8935451915108d4ec2752d1625c83b95e8b8dd)
(br 53
(k 7 14 0x978b08a28eedb90d03e85483291a11a2a54521a438ee20c518af92f13d8715f0989431325bd510ce435870c92bda315b1462224b4514a36748694317a5fc11d3b15e1dd1712d17258c5788d49c2768b84ed172fe4c92f29e57c4387715e2d49f)
(br 47
(k 8 17 0x3283ba621311312f4832225944c4888771f49da6e2623789889898e18e54c5949c5141f4c714154d4f0a88b9906a986f07612d20cc76bc25e9887d4646e89a820d3724e4ec96a6210e1589886a0d20d44109d164b50ad9062a420d532de18756d650a0a8abd86f090992938dd04e9065a854d3510a97a1a04348ea5a638bd25e418771262bc54cb797f0590fa474b28952760fa4358753c6a52721c10a4c8a30de2546e8830ee11c4ec8887731c244ad95116a2c96e16e31c9e8b12fe5bc6e91d4c59d)
(br 65
(k 8 17 0x1729b8df9932a219c25aa996e4dc7d04609ea5a3e9410462a22723e85154315e8c86959517023a2e25ac38ee2a22145744089695aa182747d24c8898e0c726a4092722e4dc2f55d12d19d4d48c9151263e9111642144992d09e0aa639191714442bd8f04e83b54c4b4c70c713c274b516427421c551dc234a994145c5ccb291162422e5c87e24e15e9b86f56545c6392d50d79056c5c58754c5451d57c2794113510a97854d510ae9b89798e2a631d274c428c0e625a5c932428890ea3242646497a14f54454c63a5a5b853c872d43b8a892d24e3262687715121c21c4c95126e5e93a09890e4e9260994b45e95a0891724e8c92bd0d)
(k 7 20 0x21c15a43a9e2041ea86059235370a223a9882745c9372d42d45957c1cc4708d2da4541e8470a24447d0872622d85493713e8684b4b91523283e94315d2d44ea3213a0b6468de16a8b8af13716e0a4ce80861cc9d21c5a88d0ba2dc214b113727c551260fc57c16c4895e4084095f15f21c67d1750cc9)))))
(br 89
(k 8 19 0x27c5889915217a20c910be1bc2e47905f1f45152709331c073564a09892322a457ab624c56c9109108124c49caf25a31c9b9114e42bc4b45793727e9cb3611724ead8ad94e2964fc374af1a92f4b5922b897f0b918e8e85c93e2d82d4b911716e2a44c85948520c3b93956c2b57b14125e4884894521a4982d44890d56c264539725e84e55b0852e5110a089145c9793914521a2e5272bc5945784892d16222e4f8ad2ca22ec682f4b94e5510a2a2e52c579410ae19ca792f21a2f846856a1a5152712f09959449d410b52f4588922ca2e48c8b527a88816a4089f11ab08578bd222a2858c73434750a315224c5696eb58d6045c9ca8a2e417248b0e468d61024e81ad172d42d4c715130e9b89c8ad08d5ecdd02c29c91a8b94f0b531caf8a8a6e14f31c9ba321226e89b93f4745b0638e624c4f85726e18ec38b70ed3b)
(br 73
(k 8 19 0x2c8a298a31c50c7721c046315652449898904393a31d1d13e122348324450d227c519111f4244a714304d49897a4e88d08e97a4f8988a909715231c4b2d44dc4d49d09d45c9f95a2a25b8ee2bc1dc5a88e96e234578fa2f616a1d88e9922bc468be09d45caf94f18e4dcc513f29d3b05f08e96a16a4183993710222e4195e3e85689f04325c3392718e98816a3e9062f54b0ad98e4dca70568a2a962bc8118e4ec21ca70e64dcc516c49cbe9514340c60ecb722e4fc3b94b15209f0bd2343245eada13962c96ab211a3e86488aa82348c5a2224e98ac24084889c92e464265350b58e610a2bd171790b71f5350b28e69f99215b2c65784c4af4d48316513b13b5c49aaa224a2f6a0ab615e22ead96f152475110974c48c8ca15e2f46f0af3744b54b51445cb18a90ea0b74b4c9097992cc8af91754422e6497b1e449cbf8a729e5793f0324734b49f4346b)
(k 8 18 0xc54fc870e617c5444f93513a9b86854309f1f51707d31c53814c4b87656c5b8c727a29d31027e4394529c9384e8be1a45b47d0c910663896a58af0730af87d56c810ae15a8b9270968fa639371171374c53b07329615c20cc726e6282f88b9511cc5454526e18ebeaf22764dc214c729c14f5455915232493a1a2d802d85e07cb9aa24f85f1cc9d8a296e2bc538538398af96e4354524e278544a716e4085b8a712e318bc81b44c9023e8a09514342f49102ba1a57a2e0655145785b8e622eb09274fc6b)))))
(br 110
(k 8 18 0x58c52c1e45c9312822a4914d43485994b0b315e2dc2bc9b5c49914d28246899a222c4594929612664d454c26cb10b11a53105985893a9d89d93613f4549e9962ca3586c8aa16522a4d4999263383a95ea08a089f9351ac9b933296b195a115264b28494c708d13b494b315e2d5410b31364cc5ec9d932266a5a6a1122bc6c9061261f420c438975945b89b1126142a8b91322544cd3544444422a494af1114cc0922bc751dc4444b26c0ea4d87a19c2c9622a6564a693728216a2b426c599628c84e89b12613657a4a04ec8761c8b95e9a9969c82b4cb14310d10d26c32d43494af29615e99821a9993688815e282ba97313252d6726ca887d3164cd3b09d88526c4cd174dcc9)
(br 136
(br 100
(br 101
(k 7 19 0x43427e11c7b13e1e497086b6a4386509b24c9d075152614590872c44486b07b07b07b114b90f21943784b90e26c0f64b89b2a44d4550d222443459429857274751352c42e421c11d1247b2bc318611524e80cc438972e45493b0c23269e93e172398579121124d84d814d670aa62c9d10e58a8a24c27416f5149d29629e4d8aa24cbb1f40fa5c849c7d2740d299a1a464b5)
(br 93
(k 6 15 0x1370752745917916e5ec2145e53513521c20d171120ee4f8399362a864cb91ac7d035af26380af5ec8b93224c4f8fa5044e456cb79632c25a49c93d29a2e53511724e0aa9ba8a25ecf93a25a22ea09372d50d)
(br 81
(k 7 14 0x4e8f612f13a4d84e8f60e64ec4196a52cadace1364d46390d1640f2274a72f429e2142153b24e28a9b8e60a2a7629c731523485709b27426c4288687328ac482a8b61c4cf95e6280b23d84ea7625ca58aa26c514850ca16ac484290d1520b792d2745bc65155b512e13a3998a31c8707304d95e868a906525e4296117a1066388b8972d46b)
(k 8 18 0x4c85787918e2dc548ea1642e44b87507712e578b107926e1dc8e8750a9514428af04fc3b95e4b8fa1371f4b12742e4b71ec1a40d49e97210a578a908a154ce90d0851352bc7d09d1521652242bc7d0c213a5486b16556d6707d4f42a59d5144f0b10af13ab386b0894354104f26e089434398a0a4e12e9b95e21c4f899085282434a909b95e5898a01853f0ee224868f61649d0ba18e13a548ea5383d8af021a4195e1cc7b06929c3b843a964b85a87716e29c2c8c70c525d3b0af26c07b4349b8852bc1ec4387325c2bc9b29612eb98c76244d40a287b25d974fc4f8a709753c4849faee45c54a1a16b2d44291d5841cd3b29610a26cc71ac93))))
(br 140
(k 8 17 0x598b885c9364f4328a317125c950b359425c6389b3144c4b3a8a2965a852c4d93a16e4c8bd0a593a26c274af314364b917b16552cc704e83a98a2c4638b926c31d3b0750af51463926102514a31964b826c4e92a31c790a30498f628d371962966396a9c82749303daca0fa27ea5862936504315494dcbea722766385997226e3285649f051152628ba9021f45e8b95c58d0b90554dca286f07518e102a29661641d4a28af2923584eaf22cab885ca620b519c57aba5d857c5143153752c97861c97ace9caca4ec9f839859cc50e610e24cb51620f65793a15e4ec28d4b4dc2764398e2e415e4a87d18f3141d56d26c29e63976b785055f29e2faac8b38971675c4c530a0a58ca4e939594ae8364832e459c4ec9b936a28a58cb2de2ecb54cd1d)
(br 90
(k 8 17 0x20c21c0714e2dc7b034906a584e48b83a2725bab60d22f93b04dc3595e1f44dc9f03590696843896b194b0b61529d86394b21a1cc2b6c0a8214b1f42f8c695e9ba724989f93d09e9314342bd612760fe4fa8231c5949ea6e52c26e4f8b289c8f62c6ada965c9662962c44dc588ea594a09961964ec32c9d8e6312a589d83999652c4189212610ea589c88932c9785bd672be5853b27425425c872e44ecc703d26e4bc538c72cd1d035ac64342549d04bc8909d4e5370d219c7d1520638d6a0897a1a43845c4391221a549210d2968af94b12d61c9784ea2e49c254988b309d13b1f44093e2a5372e4bb)
(k 8 20 0x79274b4a6a4e49e9650fa1715bc9c9332549f15229c27c4a8812bc31c5792613e32c730c513b27ca30b126c124ad82893613e2dd4b20c5144e8c72620639454ed6f3142766394636431d790935942ca3285492a514cb47414e578730bda7223ab388e84a8588ea15e418f629d6f0696345b4bdafe0fa43462aca0ea2ce5792d2cab59360f653c14e4d93f17a9c86952c53cb3a761391d4b28b90b20eab79960650792f43a9961965785cb1a0fa2665c92f2768e8830e64f83e83e93b4744749b28c2f69c93b03e93e1e4754f537))))
(br 139
(br 100
(br 101
(k 8 22 0xae9b830ed4ae652d352324e4a28bf89a8bb272514af29626ea491d59c1659d2d612d11ca58ba8fa4849b97954c2eaa9896a8ab886fc7d4fc4b53b07503e33e5d85da4a5148c8a99455c5431412321f4a58a5ae64dc26a4b9450350fcc4af29e84849292e4dd8b08ea864f425a5a49709752cb914b59c4d4a2af23589b89a8b204da9223a5a52c59c0e52d0ca26e52c9ca6a3e8b48baa6a13b2f52d1ac1ac5a43ea72c584b5671672e5211794656f0a894550cb38d7a5a29a30aa18a1a32162a2a6e26e4e47d119167146a284b94575c13623a5c92e205430b3ab250ca6b861722ec4f89b0ced788e16c2e2a0937232b983383b8ca16d4b4cc4f44e5371414cd0d)
(br 93
(k 7 14 0x59c5bd3b15e1352669684d55128215e5e8b22cec5823a762a81069987e4ecb491927aa18266a08aa868a59b511d4b47d06517a15e4ec2e52d1354cc5915116a16a8c82794b4d47d09a83a1a4469410a24183e86517a2456f14126e5bd0d2044ec4e4a897933a63c7d1192f40fa57a1a0732f43e88e0af59d496241bc2d2504968ceaa24f54517f31c2444f9729d819ca8a921022e4d7a5a2f54b1062a256c33059d3b16c20c334bc6b)
(br 81
(k 7 15 0xaf28acd93b1675c42b41c89117a19411c9d5bc59d6b0a284b0ca16c9bace9989d97f4f454c5e82d825d4351567035a861bc969730b25fd970bead815e4d8638d64283597a1624eaf22824649b98a2b615e1335049b66c498bd2d68684d8c70d22f426c810b71954b)
(k 8 18 0x9789eaa20c754415e86a8212d4fcbb92f1ac314912424655b06b25a2593704e856c731024b9731dcd78258be16c9b81dc972e6c58c58775bc5ec5b8428d66293303289d1f425859145314358a69d8274c502f044a3a27c4b0ad16c7d0d6a58a084e85ca32ad85045c90d4cd2d1195cc2a6a084e8c713d491495bc494a28c50c0a6e278a88a2ada9682792526a214629334ec1f46286389e4355b08110a2bc314a188908e4e8a918e28a3150d504530b92442a6a19350b993517b2bd8d25abc8aca8a49415ea2a72282628a0a1a9e8274a2a5a10d2b4588a915310a4e83498e25a494bda8aa08a695b58428a96ab22822bc5052d4e42b6629674ec1849e95304f31c59cb924a50c628a093aa48a08a0a8a0ba6287d14129a4956d14128a494b48ea0b2282869430ea1f5350340d2408af13a2e49109117231d195c49b))))
(br 140
(br 142
(k 7 18 0x594468106166b7ace5cd4b14550c6396d16f0c2ace65c6597b5157d01a57d595832f2172514b296f2f25cd5109daa29f85bcbdaca9b8de0fa12e314638ad1b24e84b8e60ba8ea4eafa2ca5e49997d4dc31e12ed0873136b28c7514930a594d2765454527e5ccb68a59494dc35eb297931cb716f0b925aa589318b1ec57825c9d26c6ac7313328a28aa194127ebd83d8ae2964fc0ad50d331665cd3732c2ec4dc9694552cbd94131d59)
(k 8 15 0x159274544a5a9a0d65c45782e4bd32c4086288d26c274b308118e5149327c20cbf94b15917f0c5544bd1732ce2a2b2a822762f5492969b84945a9965c8ba8c52fab885fc991626382344b93232c314b117aa295a09305bb3e276358b48650b52448112d25e3d91aa689b8ac84d98e2869b89dace4689d932296b88a49062bd4114b2de49c2ca2b25aa6ea882a8d21654dd2d14b514164af2f410216554496ab22dc8d15e5882ce9689d16e9d89302652d234908de20c50c59c342a196a5e55125a1264b47d4dc2a29ba66bf97602e12e2dcb117f24c5358f095654534b514520c12a9b8b928a28a594514b72c48d0990a2b1e594a5962c4820937167266a2a8229a524a285148d5957d0c2972494264c5125505710b789baca6146148124a489950910911cca097d5b42ec4e85a04e5c824c9d0af29260c235651bd452f539))
(br 90
(k 8 21 0xa98928c6a1a1969c840aa62c48e95e1949e89d8951061ac5fcb1ab62b2584cb0fe39844939152524c38672ec54c4949e8a8a1aac89fa922a46912526aa58b0ade272224276584915042345e8a5902a48972e61263e8af0470fa6593a0bb6bc2f8b2a822965997331c16626a5d91a0d22ed1d2e40bb17ac6a9217230e2d8c74e4908690a593949413a40a664845253508326613a4890d29246892863a4234a8202e93a488cb15e1cd1d5f4081494a8921272a08a09622bc1cd350b30ca5cad20bb4ccb196127e5bc1221fd650935cc29640a9231c2547317230e5788e94d2824ccb29969c82923fa962925bcacace5049f9434d45bc32d5143416632d1d0b94e4a19510b92ec62a420aa5fc4d4ad0b14e462a7a9b89c8cb06b21a0824cc591351021a41ad1d2e4bb0418349725d8cb21a24c3915b1394ec0b2518725781c98a2a2276059204bb15121a1ca6a1a4292c7a3a13a5449b8c72c47d0b14f52d)
(k 8 19 0x15ccb1065ac4d4a187d27a19626a5057f1328695a26aa485e85049532c5045ea8a1064c8b11461462f4c54e4126a5829a7624211a2dd4926c2bca48208ca484cb0a2996a084998a8e82b41acbb4342b4810c72cc3d8b118315115160c13cb72762ccc709ab5e2c4810bb1ec4d49ca1a3e85d8b30f2224a293a2f426a548ca13b47459c868a08992ccad1260f24f82a8bd0d65d84c8bb0e44f49a84d43924ab796510d27a4ca721062545e89da72102434358932ec891b23984d85698e2a46bc5694627c1544ec6b15a5d83590d2f4690329961ec159102d7835b8ae5840b06276545b50348810812c5511541dc1f4832b4bb24a2dc4d45d9c507b21447413c9b8cb4d44ed4501ac192526cb905b0d62a209621a3596e132628fa0fa3d88687d56c1f45e996013ab217a4d43987b0e45644b11d1bc4d45e8a226a409965c8474869395044347b10612c2e48126c970408cda3a4d8a099627c4dc932bd2d))))
(br 151
(br 100
(br 93
(k 7 14 0x662be0d6578ce1365b81d90e31c3b8bd89b16705954d3510a09a24cc70b393a3b82f84e8eec582c84998e1184d8c4a8231d0d12d0aa1028c94150c31c6b20c2e4c484d8fa2a61f49a83eae24e48c84da92408638590ce27293ae618e1a830666cb921c3b85c84d8ee9d8438cd93e20c5198e3582a45aa82868b62721364d5490770775445bace0fa4d4b194150c3129a8b39354b4b993d1432828a8b22821368a92d43537)
(br 81
(k 7 14 0x3b03d93510a59cb1a6e2f8a704b90e4181653b16c3149d9222722044e82998ead84d45884196e5789f12e31c6b02d89d16421c4e88e08e3583b0b996e16c1aca18832b44e98e18e18e2dc8d15ebc85789295a8681d89d3149b)
(k 8 20 0x21abd820c7d31c13abd887266314358a74ec15b4346390e2d83e85b17c1dc4f8f605f01daf60b229a6e3d89ba760f656ca70a2a6a29c9f8591acaf0851372869a92202da8a10a6295e11a104970f20764891904ed59505bf26e162298a990e33625c17cad0771642b52d0a715a628a18c524c0b23a82e8ee4dc268510fa13c2a85307717c4dc7b1265782ce10d3b1dc3d95325a1f4939372c49d09e9491ac5bcad93302d8474b441aa20a69b8968b2b38a48af10a245430ad4e40ee4ea325c8a082d88e12d59c590548968f2568d609d4d57922a1532824e53b1d4106a081a5415248514510a4643a8fa6389b8cd89ea6e578ada5a4cc5cc2a462a5a15a29c9d15b115266cd89f13d4b45ed652bd414349b)))
(br 140
(k 8 15 0x2822ba3d85a84a91a5d89ca922fa2dc12a418504692d4bb0bb2c4c70638974e43b02c97a0bb12e4c98e2484e4be9654dc588639495649f95a1492ec5703e98e3280c72059b2ec9f825a9cacebe8a0a9214166c9f95a4e82b258976264b28bd2e413e638be89b09912d0c524c9b31c830bb2e418726c9d09b20c1dcc711c5dc5182c97620d5f063a4a4543a96b16c5f44f84d95a2445b8b925d711591260af26c9684d9261261dc539674ec5bc96a6e1065d93a2b225c07a629362763e98e175266575652a218e5d96e16a2ec418b29591312dc9b2e51d)
(k 8 19 0x4e88e95e15e9d851ad62b415e9c93b26a4d8136cd93e0b912516e2e49b20c4357326eb184fa762ca2f45359b081504c290d14126e9a859d5116cb984f8408ba43454ae25d8d915b2de5142dca892566c66c7b2d6a486ad350831792e69aab64dc2b23eb3616e59cc289aaa2b58265855949da7221a0c526c3d84d8ada6a518d58b69c89b96b27c9714326e59c27450cb3aa2364545492340f49b4752d0ae9155ec5242ed1d1b25aca082925c99b28a4693b2d611c0bb234a9aa24ec9f16d50410ea0a1ab885981dd512ec498d921ab1a5aaf8b985956317a5d9490524bb2d6cd93b26a9689b95a15b10e8684b05b2ec4884d4a49224e8578bb2b416c4b98ea08a0856d0d1411765249d1229a85d97217a21aa0aee1065041f45c9021d4c71411729b89b9629c85754913927470d2d13b2a2524c70bb2924b55f474b5)))
(br 155
(br 138
(k 7 13 0x13f13a1e464824c4c84b9871e54914913a28ca09922e53b0530b54ec5b1671430ad13a6487525c2e5310fa0d20e6648649725a99603e16e14ca4935053324971431b49b13b2cc3242e43249b17abd9060fa324a18b309d4c4418b38aa4ec50caf1875d4bb)
(br 153
(k 7 16 0x27e25a3026493662c4844b412a2396315aac839a86b387d16616a2e89332c59c9684195e24cbb16116727e659211312824857b17b242b285f53f09266c5b9674b55f2962ea2962ec1ec1cc7732c5c96a232968b28b52ce25459c9fab226c970658e615c5c92d1651941f4952345943e99217a52c24c9b31577)
(k 8 18 0x4bb064ecae94b5143f963057624a698717d0b561c32c750c75141c49316e9c8c3939296ac8c38a2a724b5611a31451c42b2bb92d52c08d870ae5751918729662c3f8598e20ae62a420b3af64b4c3a3254c9f9352f217b464b32c2ba80f462898afa498244790c524c5789d1214b416c8d0a30e664857897514515194ec1dc13b274932445ca9614ec184e89d8951795143a96d14c25da509711a3689d893262a58bc9591263243e93166c03e3998a4d85f55f0b3b364d9060521549a9210930be5ec24c9f09f2f44c44ec9d1431721f5771dcb515f20c0aa4b53b0fa469761192ec4d8a4a9625a52c7f05aa5a2928ca761764b5352cd6f)))
(br 159
(k 8 16 0x7b17a20c5189316f16f2a612a5a93a2762345b84b9362ccb94b459423453852d6f24c599794b4bd8469366394501391cd9d2b2a994b30e5a8d926611512a5a8912744d86593b515410a4b3a1cc2be6589b30ea996f09b31c4e8c586586b5044d8c718b1f4675592865254504da7232cce9450c5484a4a5a07a12526cc72a63144ea9619631c5049b049a8254c4d89da5a3984da9615c4e9466484cc7524a6144ccc530609750c2d5311363145dca30b52cc56426cc929d6f0a32fab38b78b38c3aa29d97b1b213b59c4ecb74cc65a8a1460f6598ae276166a58b78b30b7ace9d93115e4b49b159266494cb0ac9965a97219626632cc5a8a28abdaf219b30e9d825cc3a760de52cb310608d10625c6486d13a53936b797931d19)
(br 167
(k 8 18 0xc72662fa50cb7aa22de90aee1435f593159584584a489aaa22925bd5917d07f1962cd3503911a1a45996a16a53815cbaa6a2d49716e5c816d870469491ac56a961e46c83e8930e64b88319b0d7976c3846906c184693663a5a2b24e4a48d92c2a9866d5151458c665510c72a2be857963584a28d95045142ed2d0968cd976b397b2764948a82be5ed450d48aa6a2ee0eeb3ae6a881ea7216526a3e8b097d2de4cd6718a292a2a9625a17652c9a99115161c8aace0b91a55f18a9088a86512d31ca989d2c2a0992064abea28328b92dcac8598bb16766cbdafa09b59cbd8975bc2e41729994b59d3b0c935e4b4ac98f24a6381dc9b09724c5983247d09352c5b4539362965998e2963d8cd87b09319263c5b9734ec730b524a5c85757d32d7712d2de504659712f657424d3953519)
(k 8 16 0x17632c6c80fa9aaa22eeb78cea4a58c32d2d16d484c9011567324a98a9a4a2ce4b4598648734d4b081b53b0e6a1a92364325591672c24954113b06f25a39a322de4646c93352d4509da92494b09212f24c42e6a89495045d4544cb59cb51511671490d9234cb4b42353b0a496a3654b1513665ccac9490a896124a564a4ace2a23e943514a58a193b07d52cad3240cb4ed2d0a290e24cc91061b23254b25c276b78b88a752cc58bbaf62964ed49029d6f2a2a4a8a1335143254b2a2b3a324e82dc4646f2b24d49684942d52d1ac4655d234b319207d1dc9889989d2b2544988c89512668c91559c324a18968fa4c459aee03ba962a264a9212a27c4e97315a9696a5d89715126606709d2cd4b2d45784e8525352345a8a48a212a4d559162968544c58fa26a2c86b0b2ace9d81f55115126aa5b3a26a4854306b5e4c932cb9)))))))))
(br 100
(br 138
(br 142
(k 8 17 0xbcabe97937024d5f27c97ae62be54d8f2ca2a62fca892b55c2d4cb12b2824dd3b30a5b45bc2ee9da865cc4ed67051abe629571454fc2a65da5615754c2dc2caa1a76a2a6e18a6ba9217924cab85189fa86126bcaa212b544bb09d09d28662cb6aa22b4cb05c89d2562eebd96d5449a8d69189794115151416757d4552457d5308b27606a30e514c55242745e5535445146b14935c930a1aa626e4ed492ce62c315450d65d8a885e52326e2dcb392f29c999722865e41cd5132cbd16704718761462aa6020926514c54bc9d824c2f543172458af0935ac4bcbb15132c9d93548c55c50caba4635824d535253905913b61c12e448791232b5431491b431c5255f1ac28239856972ce8c399d0e6524bd13731521)
(br 93
(k 8 23 0xa887e14121c550a8aa6c496905fa822a62ae2a643aa2a293b14e29a9b98a2c628aa89374d421457a5618a55c58d352563580eaa094d27628a9a93727a26eb68411355a4544691cc2742a88b1264882047511627c4c93b0a25792b28418554d5726e4ac55c6b1721429aa7212610228a49b7a27cc486b0dd16a3385e8671550d1531652da282b490251455d3950c2fc14263ae22e4a1a320c49225a46395156c4e4a1ada4dc3151917217234a4291949)
(br 144
(k 6 13 0xf61165692618a5b49a9650bd0bd5949a9429b8a19961ac18d6044fca35046e54d1ba5b50d08513221a4998e09fa9ac59350a329aa19729189b)
(br 164
(k 4 7 0x27c4eca309305195a2f55f16a9a8c7)
(br 81
(k 8 17 0x1532da17a4344e9531729789f98e10d26a50c9da82126a9a6e2c621a302a2a6a534a993f1964ed4f0428a793a5084b8d627e63c9d98a2c686897adeb88a184592693a4657c29cb796324a4e448cb194f16e5f4ada7e0a6a464953f27a2f4c096557c14d48d3f4bcc2831c9d5c4a09674644fc6049d95b4bca180bf5e458972538b2835a8a5b84baa618154d7705e4b92a6bb8a127410e5089d31c32c9d94f50c1cc9d89d1625dcc548cb3815c958b7a7691858a6a27622c6589f24c3789196e5dc4d491abe32ea982bc5089918a50c49a46286a989b276979674dd5109d84385449d2154508b1a43149d8f21371a44aca9a8a49caf48c48d6d0bf2865c82ca2e4b12ee97a722822bc9b96724e4ecaf975123544544b94d569)
(br 145
(br 140
(k 6 10 0xb228a2f24ea7e6142debc897142b88b797214d5144896d16d6545e5890c093ab892613714d312a2a7e62943)
(k 8 18 0x578b517a154514b95441ec21c5784115c15c550d2244539422822b54308712286815ebca9e50c86829ea090e5dc538a08f627d3f2d22deab8d61771ac17e144a11222e4c294355c515374e40b40b422c9115b196bc94354c0b4c70d60cab52399b717958c116428b989faae4ec73142b884e86590a2dc8709d31c2bc91514122508a98a15153513713f4342f46288513a2fc6592e10d29c5b8cb17c5144f95a09b98a2c44ea8a2b6869431225784289b95a348458a716e12c4f8910c51223d89fa7624a3490213551429c5a92227421aad93d2d65784fcaf664c582450d4bc6b03585e54f514c491621a65853d452740a722d0d2a62141accb312488ab8b72f62c44289d30e54c4357725ead8b8a764384e93b31d411452a64fc5fca995b15b5bc9f98a4d422c3da5e50c21cc714518a9b8a28a2aae4fc6b4e493))
(k 6 17 0x15709baa2978cb0ad93319c4c8cb09b65445943504af94d12649c21416b1ad712bc6594d12657d19167119494a1899a9e54c59d452be5a49b93d29a2864dd5118314265850c9b5053b25615a2f535)))))))
(br 153
(br 110
(k 3 5 0x8ac182bca12f25889f)
(br 159
(k 8 18 0x28a12e4ed5f15b2763d89db068884eaee13a222a2a5e2042dc3b8065224831625cc4b95ead8d717e8b82bc5b87714e35d3b474222a28694dc2ae4444752f08ea76a08f6106102314972dc12d4ed112242dc2dc9708527c8ca2e0cda8a1424ba2e9b9364ac07b2dcc5a3a24218a59d191ae1512828e94f1264b9352c29d8464a0a769795b0b10b14ec16c9d98a1ae2fc9313b25c25c4b45c4652b1450b8a8ab38d71451374742dd0d0ad8b3a764f5452de0d2869373146babe0d2bb824d7b27656d2f0b106b274b90b927626d1709da8a50a22518a88588a744428a4ec9d0fa50c13a4f827c9d5145a8751128889d84ed67474a196260d5f0afa76498a28a28514ad30a4b935054497514bd1352fc62cb524c514614b687d2751d04293a2769a93e2860e62d4930da2188e89f144282a29121264ecb145ccb)
(br 61
(k 7 14 0xee4352f062b2e0975344acdb96e8685caaeaf80e65babeb38b5a6e2562565ba3a25e59c5b8c50bb172534518bd92612e2e49f03496e9b825cadabe4ea22bb85c8464972e257c978a795b29632c3e8bb316544b95dc13a88a9a222a28b38c52053b)
(br 142
(k 6 12 0x5a89d0a08d22c253445d192564e84eb0a13a3992e16a22e4d414ccb25cb911717516e57c6592e2ed370b09390a2615175141171949da8a5946d)
(k 8 20 0x2ec296868b914514522410d2255f1ad4d04489695895b0626cb72d627424c86a5e0a2abe0f94d4ec5dc434b717227424ca592b27c2e46289d4ec1729785b93e41826e6296e4d89d9964ba2209d21a438631421763983e8338d7284930751dc4bcaf1b720c1d4db9961612ea5dc42a8210e28c5b8b92342765e5413125dccb1942744aca593b2a24b44ea8a1d461428d452142745845654b162a283590a5d80bb274a098a298d193b5157503595e5a88692d4bc2d45b8a29376dc4344e8b92de9789926c6b8b589d2962345a8b704b28a628358772ec5f82bd0d35e5cc20453106352106bfa8a35c624bf24c16e868b913a19b0ec4990e5ac2dcbf26c5853b56c52c4293b2ea2d4cb2240b519ca28a921a21a1cd2d0f22dc1ad5b17e21a579262e427c50460c5449c94130ad98a610a8c84696a08512d4532c9788315e56c9d0a092f2749b12d21a2b6628b928c2b4a098318a4dcb125d17)))))
(br 158
(br 110
(k 5 11 0x284a185c46b1421a52514314313a9289926cbc85c4cb6142223a8a19962e57504551426c85)
(br 145
(br 93
(k 8 21 0x22c733146385091a2e45a86702449d28a508b517213a86886888a8a6285c8c721a2a297a5615e315390fc3e83e8428c50ce22c5395e0be26e1488c94513754cb71cc4b41493a2e469c514b743453c4ecb72be4e4b1aee0ce22cc705452b276435375bc4dc4dcb70b75152f13721a9381444c8a704c6293e1712dc53c93a1a31c2d4b90fc49c9c85b90d514b78c724d7310d50c4ac28215c9d45c4f87b07b29c56d770e58a75c49097753c111515711224d52f09597126abc88b88a50cb908889f53c52ca2a2e868ac94508752c9593b2c62e2af92f2dc6b)
(k 8 19 0x2d418c3985f08521c4884295e24a4ec2f8911ec9d1114dc0351ec9d15a5085398e0d633ea18a12241144688b835a8228a508358f64289b96a588564b51162849aa1a0b72de24ea28e60af0f62b8959191cd3709d14e43888a1a628398a195a2ee15e9b91710e2dc0c60fc732fc418533144fc2c4c51ac27c1f4770ce0b11ac4192e2445484b97e07d22c9d86b21c2828b93f07d4dc5f9272bc9d08b0a292e1515c49095a3993511a2d4a707507d2d42e2a298a32a52d4112256490a1a0458fa4e99f2e616c348439626392610a2345680ae57d35135565510b54e412eaf90e1ac869270b1b324e4959515141522bc9705faa22a22990e0a14949aa2e06b45cb2a7249d710ac90d14c9ba821425145146b4641accf9224e82354521a10e49c6910d4dc2744f9225382c4359351144885196a0fa2c43590a16a494892e4cb))
(br 136
(k 8 18 0x272214c283e96a4345c5351ae26e16a4e90d3144ec3194e12e25e25e4b59d2ae45c3688927414f4b49caa655c272b7a5e62839b1635c2741a48b95f314296c09121763e9354342be868b293a4d5611530d745d4507d19d2ec53822a1a5cab62ae63457d2b057a568b94f27212b1a5371ae5c418a9ca3226e45d355341b43e8c4a8a0e63a89b96a1424b8c70979751f4515170d34d45a9950cb1165c8b789316a4f93a16a11a5b8b929c28a57c8b93a13e28a15cb74dc1cca293754c4bd0d3153f)
(k 8 22 0x5198a09f24ca98a74dc15e628359262144342ee5051924a20c2869298316a658acb0a4ac2da2149597514d6928a34c9d04e96a28d5b25c1266594b09b13aa98690cb27cc4a7e0be494698518af1a616c4e49b25c4fc6992b21413a3596a16aa68c52c40d6628852ec1ac314a293a09b2755b1590d227cc4b0613639826c73172588284928a18a11cc9b96252c5150d24c0d6ac8b4b1225c2c54d126658a586b25a2b62bec496f18955ca193760c0d8a0b3e0d6a688692654cbb2251717702742b8d30d631d5113752456c751468b8a59264949092e54c5d87b4d414513a0d652cbb224ce8398b918b2821965089b1a64e92e09d4944848950c6b8a68a0ab662a2e286485350f69d826c55c26c5da72a69351492be55c5653908953436ad20895455b1ae149282b489da9a29aadae209693a3149b1a69fa2e1ed2f))))
(br 110
(k 4 9 0x2746b3129289f07d13e5793b07526c26d65)
(br 98
(br 178
(br 145
(k 8 18 0x2220a8a8a5bc4b8a765c9d8e610cc683980e6428a115c7b11614229caf4dc4857716352c2dea58850d61cc2153708b49c488b8aee4e812ea08daa22a5a1a1210912b28c8694dc4dd7b2b652c358812e209d9515b57116d52c4e58f33a5e48c89faf6a285f841ad617e588c6ab6102428408b6322a5aa609d1040dc35a82296488af05312290a1a498a092f1712ae272544afb46a298510d5bc624346514870ae21a5625612d4acaca8a4288c8afa8a49cc697721abd84f98d2ee9b8ac93748449cd193719152c29a49d1126e4292154cbb12f25a12e55c2850d514d3)
(k 7 17 0x1370ca24228c2de8c95308ca5a4d8615534e44e4932924854d0af93b28aa485bab25fc57d531374e490a7e23225a545672924e4909768e8a8ad2434a095b0448358892742ec538e62be8693e17c3684e8498e64acc19771364349712156c0fab492d08c8e629a6ba6e26e32813639a4e4749ca8a0ea14556caf8aa12628c6d434b704b92656d6b0b4a925045253712d2e286805aa62d2292b598b176a28a99491714355b4bd11))
(br 173
(k 8 16 0x5045144b490a9e49d532ae918c489caa6524a08ca4fcbe93b1190a315f4ec2829094927251496896a4ea98e607310ea98bb48c16249c35c9faa63992688891a5e222058a8a968a2a920f24b44b825c58a4a49a822462ed191ae408939468b8272534a090e2a64b95714e28295a465f43785f4b6a2249ca684289b54d2f13f1671a622c9716f4ac25ca724612ea9a7629626c28c5f8de22228c3e95327626cbf8bf24c0cc2b21144888550421c0ba5e2fc8906f1b4498918ae5da2e4e83483594b2f653424aa5849aae4fc2ec51a5a312bfa2e2960d64d96b2be958c69594854106352148d531234bc9c857c282b693f484b722e16d2dc45c2297d17a275814b4514a6a4e28a1215054b48c4b426c6bc874e52f4450d)
(k 8 16 0x53415328a4b4895342fc518d31262725d9252751712112ec984989d0e615f25e1a49684eae6a98d72320ca25d455351d1530a994559cb89212762f29596d5349b8f623222e9b89791251429a8b88b1462ed2d242c28a493928a09b54ca288b4949092b0f610261caf97911927455c499672b22ceafa8a8e8515174dd3f0735a42f64ac5707b1021cc21c57256a993b0a308113a9285e52d5ac24c8ba762de2c52b0970ca41a8a09fb2a12f14d530972fca79262f65a5831a329c8b04ad1928c90a6e2a60f65b94f12d23a0d61224390aa28a28438e65f85f9214dc2d2a2890a6e538a99411454b4a593b16f4bc9b92117cbb13b34d23)))
(br 93
(br 173
(br 145
(br 134
(k 7 18 0x29ea291731249cbb9712a650c9794d05b8d60d6a79730b54b4514732ee0d6ab895aca28a578a2b1216a97a8229e4bca69655644b585057865504a192748407b0eade92f50493a6a083044a2e2a4515691172446b312a08cdab24bd25)
(k 8 16 0x28a28a3d82aea893b274c490e2344881449d24c2425449918e584b716a0f624c359172c455ca289c9732a222e0b116487514164b70a72e455135065312a28b50fc13a2a84e8b22a221cb907d45d6f03f0a890e5145519f2e43512b14e1dc29c256a88a29164e8b295f25e9a90e25a22d7702b06d15d1708b90e3985054f07345cb71ac25e2a8445274e4a091754c6142e62aa5a4d4b293912663af212f024c431dc35ae22a64651714e4d48150c4aca9857c538f69a85389351429e9a95f13513524e39aa62441029599d2f657c53d35514b70514852ca0aa3e92f2dcc71410a315e03baa2398ce9025ba8a25a638c497e12c2449345c5b4a283aaa6057a82a285793a8b8248b158445cc7494a1))
(k 8 20 0xde2be3b8a996e276ab81555349c5dd0d0b724c24e3a88524261450454c9d82d8b717e2585a9021bc0de4088a1b52dc8512696842a4e12b4458906b4842864e89b15e16e508908a995f292a08afab2292c4ace24c2bc9d9621831ac49891435252244ec90835a5a50c22486a8a28a2e10d54c4e8a2a762f89d88716e9a8a489c9724d45085aa1a0f6a989c9351d4256a49591255042751105aa5a5650d45c1720f64ea22288a090d2925d4c293517c4b4c71855344b49c9651b52f))
(br 145
(k 8 18 0x21c50d1709d17c09909d21c571162f83388310ea1815e1a82b8fa28c418864d47714e408d585c94545c27d2f2425843f09313227d8909313eb9813aa78911322a8abae63d84849f0c88ae2dc4f8438f63e8d626e5149782bd2545c909121720b72be9a8fa16e1f48513e15f22e1a96d05e8af10e9a9571b54b5851872ae5c4bb85913e45c4d4991f43a88e9122a82a96a2d2312438691172e46395f1122d43f015cb92e69a86252b12b4bc4acb8a9e12b58d1751425a42b320d2162a2ac2332584b51aca1af209d1731f45706b1b145caf11209127d2504c88625854c3288631c5b4b288926a2f42252506a398910fa5b84c88324c5b415e398831f4264671264945e8be1731d44dd350d60fcca92509b8fa12440a8a0ae0fa3a93a0e65e84c8af0fa244851eca1)
(k 7 15 0x4aca69252724493729e2562568b92526eaf8292b38929428b9772dc4aca69252721ec9b88601accb2ae645ab040ace5b52d2f28b87b15f23abba821432ee52cc3a2e9d85354516a5242d4a1919474475772ca6152f06b2962f935)))
(k 8 18 0x2f21532cebb87d25e4d4b50b529a2b43eaca1269294503ea7624cb989d99631621d251532beb284b8870fa9a8b6a9a9f857c5908b2bc0ae4d4ad90e4945395f2840d421c5903528422caf24c2149a95f4ec0c65184b840926428b50932746b1350d6214568fa05186362c6b14528428c8b0fa3d87500f63593a27e4090e08115c5687512508d2f2a29430574649d0554745aaae14222440abe14229a155792862253714e6583e8a10a12865e54512162cd348c0a296d48c34942518c2842a8a4d49327e14610a13e518b496a448274a317c1ac2d85a9122fc932bc514b3abe15e17cd308916a4d8a588947418e3582bc6b1cc2bd3b2960ae4752b0568b524c3a92b0ac16a5797114225a4393615a214d325d17)))))))
(br 94
(br 136
(br 108
(k 5 8 0x2e5194e44e5331194749592f098af25bc8b94b25e4ed37)
(br 153
(k 8 21 0x16a5d88e8bb4dc46498a5610ea584649d26e6586689319686814532c9d14e20d2d1454645197211d5bc5d94509d1454756716f55c2d56104f92e23a8c97228a9c8d74ec2e459c4c40e65654526e434b31120f629a4b8b31124988699a15428a4dcb32e49f09f21c2ea11a968a127c27cb390e2ea9599635cadabeb585045f93f0935dc7b11d4ec4d55b1194e46b8439769783d847498abe35cad8af8c52ccb19393060f697a8a15e958a295b2ec1125e55f0a12ec4dd775842ec3152b272868b92dc3144f85896303b8f65d8bf0ea10649ab609ba724e92d0f22bcdc9792922f2ac8514cb1065c8b199aa681649d09d4ac6283b8af2ec58c9316e28a4f84e89712c26e3989317c4e4cd04e92e5c96604e8f64183d94632c9da7e35d17)
(k 8 20 0xf634c4c416e198451592f24392f1592d4830614735648d1990925094913108d515191a65d86992310d6142964e86352d54c699192826286294b5153912312d54c21c9d12310eb788b1a62046242dd531492824b48c8d321cbb11725ab0a5608754c48c4389d0be4641ccb51a65d89a8b50be959620499761172ec3d8972742eca70bb5fc2925d9355c45155320c25a34cc512a2d4a08b78c2aa6c69354e42f2968d3232254b097526a2d486a560a2a7262962578cd153089204978c50ca6b8b9)))
(br 139
(br 108
(k 5 10 0x1265985c96e25c2cd7709756c23a5195b12e4ea3212e4fd370258b952cbf)
(br 153
(k 8 17 0xee4b88d14212e5689f89f9451948c93731421a2847b0a21b49d93a08d4fcb588708ea8a9d84f89d52c4dc2451d0d621c4b53b09d0b712c96a9658c1cca593e26e66a9a15a28c4e89156c28caf1ae4981ec86ab60b5274a291216a11a204a49122846ba5a25a9b8af081464bb027d7705caee8e92e09f1225657712a2b4a28a2919474930bf2c42749f8f616a13a4fc9722412a26ea2a7228a1945a84f8972551d5342824e9494ac12a5a9766582b82e8fe5d49689906b2321749f1ae2bc1745f8a2a6e4b49d89693e2bc594244a28af15c15d8516a8c85145726a5c82f8a105f0ba2051916a3d93a07215c2744b2241741d44289730a408b912d4d45f9620972442444e96a0832042b8ad12e11a66a3213a12e3c94515a4fd3717e4b4464af1ae4983d86b2dc20c1ecaf16e1224b92d314b3)
(br 98
(k 8 17 0x5245f424c598a33221ec58a8a8c8504872929685088912e868d72422a615e16e438a11ae9d86b88752c16d2b01655352c30945256418598af1ac153204a589da6e35c930af274308f613720ca294d15327459919091284bb17734c56448c1bcb31420554647b0bf2649d12b25c4383c8418568be1e4871941fc5d8431a4a314d25a51421c9c879504265a110210ec485dd2d26e2c6918d356453434d2327e22469435510af1395349f8c8895a3224ea1843a3a4e428d371ae3288c85988325c54cbb14235c8111d01b5192ec1bca10fe2cc9113e34c244bf12e04b90613e3d95b0fc9d89ca861065d95e1391391ec3f17c9d0d317d035a825085083d97e9b8d312e488690972046baee0a1664c495907b2fc698971671325681f81fa822452b43565)
(br 93
(k 8 17 0x16d19f59c07b1cca115e4083d92d5e459c10e968d30812847b1ac485430d34342244c94310d132cc84aa722be1a8da8f63068c84349933e15923467c7b11254c831a6bc820c732722445e4890aa13e4c9422b5231ae0b10d65f4a113a057464a31321740ca5157d2b2081464b51394d4684b11a61746f04693207e4195f48c1ac6989191a4f83d81547b11927c9d1492322b85a8571421884f9a6488379532bc1bc208850fe1dc498890e6296359ae5982323d96a0834b43b8a88b51ec2751921c434b301548308d1ac8711916640a4623206d21c3b8439430891dc830de9187b0468de11a8c87f2cc2043d949312464b51cc62c21d452a60b21235146b1cc6902192d21a448990599322a8a8a322920de24519274a1040a920e65855135c5641dd192bd5b)
(k 7 15 0xad02d4e4668a1a3a4987b0164a10d615a4e5371372e4970871423d8469430ad2852328c0fe12e3594615aad88915eb384f94534c0ea06f5148cad625aac85696548c56d851232b29285698524a9a89cac2398684ac8ae2653709f25a4748c97224cb3)))))
(br 153
(k 7 18 0x8755c2325ca7e5144f85a8cb1660d629629a4c4c285998a4556b12c2b28cb1e125564cb1192ec9f0b516b4648157c4ec6e4bca5a9a82457716a29c2444b94513b55c5393719a4f825cab9412745a9612046b92610612e2e4418bf2a24e8bb12d5149a9394bc0b58f62bd371764985aca69312969ba5a1614b48c9855141664fd4516b1262625da6e4bd590afa565f8599311b2454b92dd1d)
(br 142
(br 108
(k 5 11 0x55c5b9661514ed3f464ac93128228a5f8504931ae52c9d8a354c5452f)
(br 138
(k 7 18 0x8750c0eece88124d53504b796a1262926597e09116a498079644a092e2753b049aaea984f8932d54909f1790b15ac418812922d49322416a4986f03c87324c5a8a325c3484bb0a5b84993b1464c8a9859822c6592627cc2aa64b8bb4e40f24997e3224d52f4dc5144fc2ecc2aa69c8690972644dc4ed6f2c23c8544544790af145791b50b24e56130a4e816aabac2544c290291891848c4c52b0d6254459a525c624bf1e4b9)
(k 8 16 0xb289da8a2fc24d7313b52ca08a0aa60a28e6468ac953286a084b93a0f25c8928750872746589312a8c8254932fd231450932552d08709332c408a709710e29ca32d4122598a314552448d5917729a514296a68d58a30b71ccb30b329a3d97f46457d3f0a348d3706512316e3c92d2765153914b04fc7922c9d94b4e5530734842fe51425a9daa6498830791663584ea56032926275530c23d825c6b926458ac82ae6b84597e499672bea98a289304992ea98a748c29c8309317e5b8e60b112654c2dcbf1cc21c9d28d5131413a8c8978499662a65b9353420d72cd770770bcaae2dc59aa609d2864648d1661663b8a75152301266b87a15d534c413abc94510262455d39585511234dcbb)))
(k 7 15 0x26e04495e27c9f93b25e50492aa6a897709756c2be276a28a9a4e4bd5b26e15914e26e4bc5f4ec0c49313725a26a979611352b2a99660f65b85152f26e504969120892055b15f2ae2dc73544bb098abe0fe27c4fc571192ecbb93b26a13e185494dc9784bd370932dca48892c240a2a0b3494d9)))))
(br 91
(br 136
(br 108
(k 6 15 0x15f28252c4ec5c86b83e9721e411ccd0a91d46513619a398329020ea5889590a276638c546450462862a725146b91d1452e4bf)
(br 153
(k 8 17 0x1ba0b1232a28afa6e12a5ca3a21ab885dc2c44488d25e4f936b185dd370a2ae6b18dd2969c85a89b9611725195b09b2c652c9da72538d70b51190d662843ac22e4102519352c410e518731022e45f8c563c594628a6a1a3751730695895857d1933428a4d52d15f46457cdd12b4dcb113508a4d85c8b152c0fa968811365d4c509b9622724d97e59852c9593757c26e2e4464508d729659abe0ccc194e05c94eaf8f62562cc8688145c08145d3f29a374988b926c8303d9ba57c5a91925a12c4644da8a0f61025148323257d630a72763985dc4dac69b82ee9baf626e6e95b27652d390a6a7e27ea292f47422e5a8c509b27d0d1ae4984688929208bab6a094b1172e2969191992e298a8a0815348ba6e2824dc96a1a374bb)
(br 158
(k 8 20 0x9903f92d16a4fc3584ca1a56d2b06b31ca310d26c136958ea14622ca589516a1424dc9b15e9c824639a561666149a97213652c9da8a25e48c11a2d55f29e4bcb89468694e11a69825e0e64c98a15c2888d0c5435392764982a4629191a625c7509b26425c5709b31c5c8dd07d0a31a48913705754c2d44912b112868a21724693e16626ca59630d34ac18a4ac8b89b2969b8b54e4a28958698ce2629a89a93e254b90598ae0ae34ca2a723a85ec4dd5313748c8ba7225a4d869a7615356c4289b98a4d52b1cc0c54acb32c624c9d8339162d42e49f31cb1086a9e45cba9632be2c6ab9391310e622461ca995f27258d234b42aeac891a1a4bc285313125249ca8a2f253d4b0284a093b53c97a465344d98e0c748cb894d2921423da320b1a46b98a98aa434bba6e34c6e976176314d7)
(br 98
(k 8 17 0xa58c2a724092f0890b89492eca112322c224b317e25a4ba8a4fc1412043f1531ccbb94b5ec0e65244ba8a2d48c9361024b52b09309f22e09e4488ba465d8498bb22c5dc9709328a9f85ec8b2cc24c5a4bb14e2d48c89726c5344748c9023348ba961661463f8bb1361664fc9194e25eb6a569b8b9828d2b48cac8bb0a30892eca104ca564ba1a08713624c970499125a845a4613210e5a9192ec10628c338930be398970d64fca58349452720d254d692da25c9b284c71230b51422d29688b0b5051a7ea094d13130296a5616aaca1a52445d1909b25c5dc9691927648d3917e2824ac2849da425c45f893a725d49f85342053b2ca9c8692da5142d55904092720c4e4a12ed2d54c22e968752924c49cac635d5b)
(k 7 15 0xfa9184c52315e3984489b1620fa48c814b462d19048c81514c59351354b48c858c45d2d1cc4d4a0aa64281f4b18e64689528448c48c8d169284a4854ca4942142a092d1cc54ac21424c41ae1a58719c4b599089262ba81f5872f2504204a12eaa99632d410a2a49c8968fa5089a8429122462bc7526419c2252d26a282988490834e4a696a868dd)))))
(br 139
(br 108
(k 5 9 0x9b93952c5043563f9334ecb305a5454647b13364c4641ed4b2664dd3f1250a135d5b)
(br 98
(k 8 15 0x4389126448d5b11d0e42882c8d201ec4117ca28791ae4982855324628a164ad9264184ba6624e2a24b44e5452325088c92e4d8969192cc8104fd9107e6156511d2cc52c9693901f544810812ec2044749ca9a4fd3305d902918b283d97e2493d4dc1023588304092e5983697614210a25c2ec991661028ca822d49b1191652244b497474c702cacc932106284bb1531762658950417f2ae5cc992b2a8a9a2564b57902ed232645fae225a093535414e50d)
(br 93
(k 8 19 0x15121a2bd59242092a48a92321a721a5441d8731aca98c726e1422c44646d0af4cc21446a5a2a221856ca11444a90207d1dc358d72d4284d31190e635c488ad95e1fa9a10d5353d12d24e4bc9e84091a54c1d84908d1cc1cc6b96a16a6384e48118e16a20456d53504c989c82a442a829693d292a29421392345e52d43425a3e88d16a9b8468b114d2842c49b8c721a5a80e650a8a28a6b93d15ea081d49291a254204b50a12c4695a40e6589a644886839856c854342548720c498af135135164238b10d63b93b0a89322c45689567405a5252f2b1a824ec8c8448219060d43d8208eea884855b4d473151010c77112a89392044c8ad2bc489420734841641ec8d0552c41dc732a626463937089435511f41424b47315143457a7a918dd)
(k 8 22 0x2be3ae1063d896a9603eaf8bf5142849b0a2ac20ad8d6a2abe3985688d1415fc535394344e49a9ba1390f62054d27e15a4d8d714d4346ea6e09b2b42cc9c89ca8a15a5c8d61ec1422b47318e498a294606f2bc2d4a315f24c9f06b2721664e45f8fe958358282218e62fc3e94b2f20971cc5fa8a15a2493611d1cd6112d2ce5c840a461361264f835a564747b0932be9b85ac4994b1455855f1724e42342b0bf4749b8399325983f86b12b13623a3590209316537172172ad9460d61325998ea889c840ac21ba2854509b4dc1cd8b0b593e4e4a694b2b64ad790552e425d67052c6b14b57d4517e4dc1ac750b92140aa9695717e1582849726cb314508d26a408a1056d61204b50972e4a34ccb10105511fc28a4b43d1acd3))))
(br 93
(k 7 18 0x11945498822515594b493d2b65840ec5454b27615a1024554522c2057d16713d1494548b4dc514a893d2763babe13724c4dd9b08b1ec514772ae56c7308a9162329db0612d1512f298a6e262a595b0ee55d7701953713706712698902a88b389b9128a93d2b6978dd18e434a9923)
(br 153
(k 7 27 0x9b09b27252c3d95f0b35c4b11065341772726e8a12322fc9689f11ab89652965342be55cc19771ac35d4b24ea08588f65ac25c9c8d715152c39a7616252ca89631061d4a68b8a72b08a296124e25c810d71369b89ca1a4980b1564b193e2b424ca5a721663f9ba2828a8bf25a29d3513917115b4e4a2a823364d89ca1a2e48c92d17e57d2f0af4ac5191d)
(br 145
(k 5 10 0x4c89a8890f65953901dd3b0ce2349309309f4ec45a7a0b315a498af0ea285152c44192b)
(br 154
(k 6 16 0x545310a895e9583c89ca76272b286913b2721369b96515b1e4959275a45c8a32928a8ad857a2a5cca4a5e29c9691d)
(k 8 28 0x14905723a11923a1fd3729e3d8a4b3611d454a789f5ac3592b296af89b91d54431431475564ad8544a492124a4e44da2a52c9595b2b24f56513d149262475152b69d84ec5723a224509b218a26e262a49692c226e8e88e94955c3584dd1d4fca792516549c4d92b454969391151191b252d371361b26297124a4e49592d5444c55b0c5564810d21b24748d09f98a4c953013e49a62b8816a4992e4dca5a7213b4655112527656c27d311314e5590af4acb117f0932324ed150a322aa892b2b64f43486293234c4d88d162a682a23585693924c54495966588a306b9422649d8a3058b364d81e5371222844c5610b13744b89893220c4ec6b11926c931372fd151373644dd1d0933154102c4935c44549b0238972c4ad89baca2349e8b2ab220d3929a0574dcd711928c45824cbc96916b4651529c2bd2b15147424cc51a63652f)))))))
(br 70
(k 8 22 0x6b4f49d0b6284458891722b44d85649316627657d3305989b94d27e48c5aaf22a4dca7a12d4ccb48b20b28b345c978ea4ac2c88b8aa22e255850932d41d4a29634cc9d84ea6a9ca220574e41329a9650974acb3126a897105aa7e2751d13907932ca095a5881121ac1268b8991f4bc9650990e61982647d10a274246c98c2916bc83eaca18e2763b87f2ccb909913a3a8de895132694d4885073044a2eada8a5088b8dd1264d82b8a68f64b455d3b1ba99a220dd12310a31c44517276ad9331ac3e9672864391d2c4a8976232374d9)
(br 88
(br 93
(k 7 21 0xb09371172fc0a14b491a2e2729e82b69195f664b1aba2b625a50ade117246ad8cd97e8ca8a07d5e4598a991731a9eb0a0b356c56d17169285350508424e4284142a295325e24c4390a2e55b0d490a24c6d03e9423a85089ea324eaca07b2844f92f0b29424c49aa5a28ab188c8bf275330870a9abe9696305f1049989da6e2b626a9993a5a89b9a63751113b474a8915)
(br 136
(br 108
(k 4 7 0x9510a4b9452c62566e91d)
(br 153
(k 7 14 0x12e3741729696652c3744ba6e46425cb505a93613e4e8a70ada82132375372325784e94526a59a7204dcb31364bca116a3749f2b6b1816a8c92d26e52c5993e25ca309504ea2e9c99628a2e4988cb16612e28c908cb1664d52d1264dc5a84dc3a92e25425cb525e2242d49a8cb1669693e2fd1d05955f2d632c9f16a60c4a89b050a6a2545a98b2de3329b8cb139375170a33152b)
(k 8 19 0xb302ca9a246959852ce399450eaa984385984998e33863a3a0a71423390215b48c8c8e612e2841ec6b08126c598d327c26e4b87313e54c508b518e48c698eab282bc9718a26c3d84a99628c2e45096628a698dd09d0cd31413e4d8b31d46980b49d1e49684f9ba13718e3a84f98a5a824ca11190f23a8398972542849d1a62e46e85084492626c274638ea314b508ca46a28ce9c85781cd1928a9c831c3998a6344e94218ab18791ba2c8af86eac634d3504daf207313a5784db6a28c20844abe2a4b513718e6284d91625a0ea374c48791520ea9caca598b916517e1664b8b52142846546e8ea4a8bc9374d44ecd34ad3d)))
(br 101
(k 7 15 0x918d610d5115715c15d3709a93d08760c9ba464c49da7212521c9b84f89ca463069b8eab189b81656f11226c4ed37544b3a561895448c93157c464358b328655c1bd391394dcad0752823165dc5794f05959c30e2caaeb89371710142abae24ed390871a4449192bcd093e091a722ae8c9371d4465951375949a95a8a8989372a610eb29593643644f81d4b2ae224657891ab29c94126a4ad17)
(k 8 19 0x9d95122e0672bc8b9362663d819c3d0f24c84da7a2ae4cc2aea88b526c3d899b1622e13b4546cb364ccab899a6e25c45c9d9260ea4dc7b17b2b62c95e9c84984cc10c99a6e2a49b13b1aca589d27c2644b5fc0ba4d81f44392626c4a84d8ea1dcaf0ce4581ac338470ea1dcaf58c05c46cace4cc6726c9b95e15c438b3a2e958508572b44dcaf81b89722e56c1321d57122e57c4f48a95a26c2b55b1dd5707505d0791d49a88b4e4af8459325089c91713295824c22ab89165694508a95a5157f1714fc55d5108b0ea0bea2a1d4a2ae2564b2aae59c8ba722ba26ea8a5609755d334ecb3))))
(k 7 15 0x1dc9e885264659661354f43f88519631c5a8ea20c45829626c9da662a5350d249816932c63a6a4e426cb51d48c84d89ca6a59889172048aae59c4cd372cc9945452c0fa5a8550791a44e4cd12b28257a661fc4d85799631c464b911222d11)))))))))
(br 105
(k 8 25 0x9a8852349582454d474b309b17e139544b32a665c3680ab5cca2a5652cb326e0b35451913760d932c42cc558b79372c4a9aee06d9662fcb128635ca990d6142cca292d26a4dc6b9530b12a627a36c9a9112cc16e4f46b16612e6d9115bd2b15153486ad21962cc4653d1ae54c868f602dd6908536c88aca5f52b2241434dc5596254c6b926112464289531ae2a22552b0b108926ea6a7a1360bd26e26c3aaa24889f1421629e9665d88c83249b1122ca5c4b08d62f4be8589764449aa561ec26d4d0bb17a5f8d751c15e9b9552ca51c0b68d6514b115e28ca38cd5445fa5617e86a4612b02f891a6ea88834341768692b15cbd22251c9e8c91b6628dd45cad8a7)
(br 139
(br 109
(br 102
(k 8 15 0x222085444b11514ec5644295128a469662768e85885891e578a893f276518548811590794449d9622344cd1d26c23a0f2514cb2445352b065444588928478b31963a8ad0cab688a84696e1a44788112a2bc568a28a2a2a0f2664c48af4ec13d592c411e2cc9315e8ea6e12e0932c4b31961ad5f08d01e49b9665148d0b3045166338352c52508f03c86d32ca9194514409221621392c45d13b5dca291d0ca8a8b984b9965249d9150ca4746c8588f25688888d0af23c95504ab0c510a2542c4750b61bc2c48d0b34740d6588578430af2c43392ea28a288d19411e8e89d82bd45444b105992e4745709719423c214a29661945489523537046a3a196474652ea1748884ac48a3a5641964aca891a4454d1d45dcad01e44b91e234aa8ea5884b8958ea2349517111a6249b95914527e2cc9b89c96251c32d5b505252ad19)
(br 142
(k 8 20 0x5995e2763b8599262e69982d8930b98a911e59c3492b624aca960895644e83e9526584795e16632d790930932b22ec9107d2bd3707919626e498658d211e1969a94512a3554b0cb2bd490cb364ab06593525e4dcab176166b182ac9b0b32442ac4b14b21d4316e1cc45465a56418a592b2aa079234548692924ac911492669b86589326c1669b9552bc6a97e3061562b5332c62fc2c25549b0ab15521ccb0ad1542ac691aaa192b09b0ab13a6596717e4ac6aa9606758455ae631613a49a6e09d23c4989b0b3aaa354ab18a2b42a5370cf2ec7d0cb0ee2a458c0d42ec7750c6ad3308926e5193a2862864795a0fa9595e6484ecb30d929252c3d96516626665865a764ac4ac57a9aa282bd7729a2c6126a6a962e6998b1a7e9b83c8af27e544398a29661226599e1962bc1acb38bf2562f89f8fa06519ea287924a1223a8950cf2bc6d09b0ad32c5792b25c32c498a28fa5995635519)
(br 157
(k 8 20 0x28a44a8225c4fc4b91923c25c7705893a65851d670970ad5045591e2c65cc770bea4a1dc9a8a0a6ea18b48a2a829584dd4104132c3eb120ad32c2b48f1771f4be847a6a3483ba5e64808113a2189325d372cc2864a88f25632c598ad0ab0b792ed58a32f615ea28a2ac6484a8a6e2aa9a85783e8f25442bd4115a4c823937316a585983a8a092a2b4ab0a0a6e0fa5591e0ab1e45453728a4082bcb122218b50458a8a2969b95125d1909b92e2ac32cad0ab0b10e6444204931568c96618b4dcb723416314652c4b933256479432b44dc8905792e4e87d18a06925c624cf2a406b2743e88a624ab0cf12e4684b88d08f0d650c9d09e9123e8ad937314b105587f2b6a183b9464cd2f3249b)
(k 8 18 0x16633c2754109ea664acc79572e2594499412c42644dcb108c962478cb2ac464464b12822d8be9414d432c6504d94916228cb59634dc65919137162a1860c974ac6f0a908915b1dcb10d92642c4b2a7a5a4bf0b3074d33162255672fc378ab2aa62c2040922a5370b1464aa9690a94d4971463655b1375ac4cccb11958d11028c8896299888a325a42b61545696b2fa28d770b150cb19494dc157564b8aee9281dd434bc3025f4ce9495a52b18f0ad4ac99859d3344425d57504c9))))
(br 101
(br 103
(br 110
(k 7 16 0x28e2822543c8338578ea588a08af3253d04a93d2c51526a3644eca59435242969ba220b523c9b8568b11025c464a460af5042744d8af2c5430ad2cd1921a0e614709d4e55927e5144486915248c5796216226c498820b150c4f0ba52525)
(br 134
(k 5 11 0x24613659c4d4918a68bd2ca8c9112e448ca3282ac89ea660ad2bc4f45c9411ad45)
(br 62
(k 1 0 0x0)
(br 140
(k 8 19 0x13f28a1568e8a584ea4e5444740baee2a2379460ab1d43985d11d2f49517528a9e9210f214612a4940278e624c11b169daaa5e4ab0b223c28c60ca1a764cc2668e92a9b851828d252756f04784791d17d5512a938324a30bfa76474c58930ac962192c4851a3a99aaa27e23aa889e9921624ea86a293623a5140ca559370c90a3474548b11572049b14507926d2750c2c823a5197a2348f1a40f232e4a9621660d6a2a220b26486495a1564dc51a3a1561669b96a09d28a2cc5f32e9395e2464ec24e9fa965dc5885f11127a274649211452c40734948d1743644e94524a3684b89d1540f24eaca13e2c4bd0469922968e96a4784f4d584ed8b52d2323a1cc9089d94b13627a39b060bd23c5cc5585f15e58858a3a2a53355447451427e545832d24aab217a908810b5a42648468469762bc558792c41561e4b112224a664c94f54305893a194378791062445a8474b50caa68810b1444274bd2ccb9)
(k 8 17 0x6493d23a56c4b8b50a09561352aca8a3a25c1ac55992a584e84799211e9f8a3a3a9d849cc92a223aa0a8a4dc08113c9d0a191d274c90c90a19622b44aa3a1648d26e2e6968972b6192524c5813aa4992aa82352d037992b9a822429b83982388f152a995609d325434ec9b067145136a5969047a7e9d89da6e348164518aa9922ce35a7619206f4ecbea822429b8b3a4e2aa4dd4550c474b32bc1aca182acb14ec5993548c23aac84a85eafa49c2a28eab2a592310214b545351433242761749c9929e8649230c9544578d90812acb113b26a096352a88af25a4ed59484b9)))))
(br 100
(br 138
(k 8 18 0x4e98b514ba8478f2145504af0aa15e2ecaa9222aa5ca7613b4e4a8ada1565045ccb493b54c5255b1415c45ca4e172056a0857aa2918a68a48b894d49d532de5f42aa4e8438b94ec4ecb54442ceb895529a62460d7d5140e20bf54c13aa289f2c4af106a889148c4ec27c5895e9ca560b10a30af2c53b2729594114913b4944947927a484690959535449c9210b9936a09220935a4a284dafac58ad9455dc2a6c494d222b6a6e02f54c1629ea861454f523374544589672ea2a25fa3a0a18a30af5049d17a2b5452ea4f4274b912649d0d)
(br 73
(k 6 14 0x26644417613a4393f49c0da91a660da288438be25d191624dc23a224b14944e47d04689d13b464b111d2ec9993729a4349b)
(br 93
(k 7 19 0x2ce438a995e2e452c9385c8b4a4e56c2bc6f4ac890a88a192756c8914346499ab202aaa6448a324a52c4b5192669d828ea193e20c46451a9a2182e44ec9c9129590d1440bf04323c418a1112a289f27a1629d9212bc2e49a90e13acb857861d372b69287d10ebb8579220671622bd4516a10e27c508a327a86a4e918a385aaa28e8dd)
(k 8 19 0x46821c5793b464c195911913e5c93548c1d4919415342fc438af21a4dc3c92e14d07549c6d4ac56c888b522415c1461849f0ea1cd45139139514a48ab0fa545530dd2442bc9b16a4d40ae27d2526e4349588688a5c85c825c9197227c518a95648d1252222468c84f9ba9d83a8ac94b49426cb526aa084cc890b6a325049a89f48c9284fa7e10e6e8468c486eaee50c558ad4655b49d3d060cbf0ca4ec5189f4fc5454d4742242252b09d84cd274ac8913a13521464ca3a4a24a9b8a28854f45a93324e9186d2bc1452142dece91e28a43856956919370e602ac870c5271b51905a527224515231f44ec0d64789f15628a464af14615e2765545f4ac60d3309d145230a89464484e92b156224468da5c89283e8a326627caf27e4649b0a8a8a5340be9fa8e2a292a3a06b5d42e2aca4a24aa2850caf51c4f579092a7a2a56f13d2824455b374b1))))
(br 134
(k 5 12 0xaaa326684893a28a5c89ca2a28aa897a12714d27e4e893a2a5ea8e5640bd27cb392d17e938af1725d93d)
(br 110
(k 7 24 0x11a11a9b84453d12a4e846ab6111282244348754f48912655935055a228a88114127209a93952c399269e92509364c066a824d5472e24fca295f29655452ca395f4e456a7a1254e4a093524c9b89292726eada8612551d530752cc089272a0a86445151450c48ad1269e94b1ab1ad392aa4d4455410a593f4f44f45694b4e5650ad56d231372466c8a3888a7248c5995b4acb1)
(br 158
(k 5 9 0x28a19d4713b5549c8579762cc2bc3c8691524cca59394ac1769d8cd1664acb9)
(k 8 21 0x27252c4fd3319148c2ecc58a2a6631d271661154ec276ad893a2a4cc890f62de918b34ac2241e42bc894549095929615ea28b34dc2ac9185542f91a2cd1909f4544546f12b2fcb90a6a564e413f5151922aa399a27219a8885c82e49a99a2b417e5c9252aaa295923a588ad92619a24c91a86a88bc856d5905cada564b38592b62229599a0894ad2709ca4a9d85ca3a58848d2550c48a8e52417e4e8a8899a56668914dc1725552b09712b2aa48ccd4ec524a3a820cd4ecbeaee125126445552469382e4a4aaa8ea2a049aa610e8e96a2849197619a10c3c88e855aaa0862ee10ccd5153f2ca19c9689f8910772fc518b326e0be51c8e85f88eab2445452e42cc8ea764e810edea4613acca4e06d24e2e487099a4e1468e8be1a41d4730929723c85f8b921462cb5049a7e2da5656f2861cc9b8d095f2b2474929555440b53311d2e42844fc4510aa299a58893848d2721cbb464bd))))))
(br 93
(br 145
(k 8 19 0x4f49296260c4385445e91e2e25953d2824652b1ba20c598154c919f4ac8689524a25a6a97e0bb956324418b34dc324bf564494959192722ca2c4bd1aaa1a8a484af0588648a150c00b956284432c435e3242f11e35a56162142a18ee137325591434846e95e024a64a562649095e2565e91e08c4897f21c238b34ec04393a2bcc8a862acbf85797e58c20c4f8b317e86a322dc6ea4e0dd2c4435351322421595442151923c55c9b8a320cc909e99e0ee588992cc9684ed1944413d02aaa24d4af296a299259411ea8a761922bd19183047a7a58a2222259a563262fe4dc464490890692bc96aa22e208955d590ca235253249397e0a8a32a296314b1669d89dac243496921354b9)
(br 153
(k 8 19 0xbf27a2f45582745788917a2dd4d1661928aa4e16252c598bf1521064b4c922a8ea560c92bd3708a93d5244f5371621374ad3919e4848891d2e4ac849c9682546a9725799e0b10bf162578f61625994b0bd49c15e5899e0b2972678af1422fc9b5142441364a92f1622cccf17e4ad1d46404d99e2e423b3652d1902e4b3464bb91533258cad89b15eb393d4ec24e2f49d26e584968a08bf0c949c9b95e12756c959374442dc4d8cf4642dd514346b8dd)
(br 157
(br 110
(k 1 0 0x0)
(br 107
(k 6 17 0x2920a3021ab6ac8318932dcbb9470a31268a91206d2ac3d9322ea156b19212965bca8a922cc5441b4990d2314a3889089454bd07b17a58d194dc15115e9b9432ad3d0b7494464d5)
(br 140
(k 7 19 0xb71f451c5ba6e8e8598cf24411126e5997f13e468a32ce11aa192b1aa5c802a92560c1cd431bc50c8115b2dc60c4792614113a378932cccf234b182b65991a889362bc11e36851892857a861d44dc7d12124c9b33c4dd6315b4acc906d1632dc6492517a50833c589721725189590e166488931422bc7b0b39752de4bca8a560f61466791e24cab)
(br 146
(k 7 19 0x4ac10e50c4f4cd8de4d8a093d4aca38773248e82bd432f4a5824c90ab69b89b81bc4297d08f1026293610e28a5897d2bc5c8bea725c42d2a497d4ac4dd2132417a479560b910cb545426e136a0ab64742ac5ea2a3685c8f628211e2b62145787526e27256c9d26ca59921432e4b512d2accf0369364d48e8af14b26e504968bd2d4b3)
(k 8 21 0x151055935544c92c44a85582acb10732dd530c616e136a091d1725194309c8da4dca88545372fa5a4a089e8d64449c91213a15118c3f8734dc26e3791e2a23585b058a864f44dcb3ac6c382bd5127a2e4ab2e22a62ad391830a34dc3597515661d49454c916695813a544b92729594123a1dc4d8b309b2842ac552341491bc13a474471721aa2daaa1874749395b15aa08aa93d22a56cb48b92ad2b05891d454569214dc5549b8cf154b50578b9136a896f2ce09b545370354b90439124d8518d695ab60d69e82a251b064f4b39592724854719e24c4ac4d8a115e598ad4b42cd4b)))))
(k 8 21 0xb72ad690ca5248c86f58c2244792f1691acc90a8949325430558979920f8d5232418dd0b485255332a4dd1515b0d4c92865fa8a02a664b06c4a8a264169455455c4a69352829e8b32bc02a25a49d6049b95718f214af23222a4d4b4a92a2844a5a648a19aa5c84f45ea8227aad82c56329227c465652c254c9c9410a34f54d1992ea4f45fa2a296598dd49c08914d3252d0832f4a19492aaa8857ade1b450ca6a8e0ce9372ea644b6abe5f4c9149555150c507b2dd19028d4d2a6a8a8225a59a3a0a986b49c3245b89525e418938c6438a31661122a6588dd1554544556326c1125f8dd25e454af1724f511))))
(br 89
(br 153
(k 8 21 0xa58a989ca6e668b1a8a2729d8429724f40931b232a321cc4748ca4e05cc932ad1926e48856c58a3218a4ac5cd5923a9b949102134cd15b18a2c43b9674ec2c42ac96a565c96e22226446927434578514aaac614d4e45c8bf2c419a58a4e4b449c5593a16e5e51d0b73142fc3143a94b0e60b7ada4dca89224ea3a15e9d85f8fe14b2746295915e938d91621595545892b23a2960aa58a8a214474d92e42c43a89fa8a2bca888516a364cd4641265785e48909f46458c8a8af4e49599a0a35044e8e6046a8a4e9728697a0930498f2558389361563422e63882dab63a83e8ca2b6628b54ec8684da6e0b38f25245a89d21a444ab17a9386c92109f4444e4bd16226cb90910b71264ed1d514474a293b2bd1933c2c4a29aa09d4f4ac9391021264eca184ad39284b113d2b227a9ca2227a454668b709f24c67881286a4854a1a13d2ac9c9411360f24ac19ab19561622ac9d15ecf888b06514ada6e6e8d7)
(br 108
(k 6 15 0x3349d80f25c93b24456856a829283f9251260a5a8a2cac58b3ade8c8bf14b564096928a3504bd0ab126a48274ab33d1d27a08a99a5e8991624e53709b93b5042829b97a15c2dc7b23a4f4d7)
(k 8 19 0x15f5446b27c1564f8ae13e938590ce24cad815cb94e4569620f63541bc8122224c4f9210ada329393d1626285444984098a234b72222ac2be8c97a668a082bd410504ab335251414ecbd24e27256cdd2424451509b8734f4b696315b0ab1ba3c85c8398b9464928d64855916215e5181e4b895526eac9250a8a329e8b111927290a760b949d4b05ca962c42b641946a299e2220dd49c1352f53b1424943a8ad10a1f41e4508a6975464cd12d0b92f51d54429a6694526a4ed3909cada8896204192f2bc06f51460d1d2bc3f97e5e89b19a1372b64951910621a5f96e2d42bd233142c4d501568889116a5253b4dc918bf0b103ca762d4a28b6284a899a49c5791d14903caa2578a481c97e6681597226e2c42fd612ac2c666a22292244888cd2d42c426e2fd6316e4d48899a4ed390559720ab2c4cd0cd445232f44dcd54552b)))
(br 107
(k 4 10 0xc51422244a8b61469da6e23c6391d)
(br 145
(br 85
(k 8 19 0x649451452fc8893b04dcaf514668a585f99a27a49cd18cd2bd191372249d8b91ba9985094527695819a4eca28d658c8ca564dc27650c2e4668970c917d9111a3552b2b2a892701d49292b4ecaf32252c32228caf296a28578c897a25a51d59135484889722560752bcaf88c8958cea389f2f46e8ad334938648cd1ba22295a7a47826e4788715a555192763346e86b4cc0cf93d24e26e888ea23299893286a295e2e4bf2c4594645392c22dc5153d09db224f5111450bd15b0b128a5eb223252b21a0c950c9f9514f48f12720c1262221626495e222668a32a213b2c4445451225e91e9b85dc114bd544589610c9504889272fc90a2a25a04b9724444991e52d3b08302554520d372bc23d2733c20cd9)
(k 8 23 0x67823c23c17247b064f4908914ed432d61eca599f1060a28d623cb113b11e20d1506a93a14517c0ae6491e5895e17a4f491145314a5a5628a3557704ea7608f60cb585b25617a3246a8cf20c3b95e15e1ecb11434853702253b2ca2f42a257811e57aaa9d96211e62a5608884991e57b060ed37296b184783253b4dc2f41ed3716e5cab215b03198a17a8aa56445452961ec3249311a1b25b8d52fc28e5794b05e9722c45b8408574ed2b0ee438434bd1b23144f8a296227e256244bd23c5699a14b15e2caa197319e4ed1949ca3))
(br 153
(k 7 26 0x33c9b83597e1ec137514938d526a4842dd110cd57c6491d1ba5051502f46aa7237428257a7a0f249d610cd4542b6b1844a4e3748aa220dd24e5044aa222f4409711aa1aa9a96122a5157525a29a15e6aaa29585ca3a5885895b4643349ea1a0b108922a1453253d1491375448caea2865346a97e578324dd2b6192a48bd22a4652708a8dd27a59c734444b48891a0bc97aa6a3a959592743349319e5593b)
(br 98
(k 1 1 0xbd)
(br 138
(k 8 20 0x24a14916213647464415b4eca9ac65ec5d4b1ae64d89d10688a6e1112dc398af2fc4eca2839aaa4742aaa395b28a4dc4d4cd52420c5f93b4e43229d9270e6888398af24e2928e96a5e85f851cbf525431aa13a2fc5885441555b2865786aa929d89e857aa2348162a295e524870a993a9383484d8aa8884f5270aaa865792203fa8a5256327a2223c85ea7627650c6905f8de25e5a95e2c4b915732254cb99491514ec4d45bc5f9731bcbd26e8e992959410b1374ab)
(k 8 24 0x5e88e9252fc4942f45f92f27a5c91d01ba47a6e6c95127a26c2995b09385cd1d19aa893927a27a88a5615e334a11cc0cd5452b1473248893d0ad992564aaa4a2b29baa65889b90623a24a25c9597a1192564d4b127e6e8282959ba9e8a09aa56d4308f23a0bd334bf24cab04ac136b498532637462c6ea864fcb192551cd58a8ade1752ce3996356c499561369b96217a07f11951d2b2b65889f18e47877050c2d54117225a8891912b374b116e24cab0ee9ea7611923a2fcbd025a56956474938cd1ac9e92526e2563343e9630e621c938af27e17c2c89f23c3b96208f3246a91226ca30bf12547406b2a62fca19632b255aa22e4b10bf24c4d8043a568e88e95e26cab14658c15295a8a24cb11222e4aca8e49c050d2b2bc6b0a8a568e8b91ba5887711e24d3b051451826d512ae4e49394513b54c7314b13b324a889750c468a98a34452b2ac5ca7a4e85e8255192e4cf))))))))))
(br 93
(br 151
(k 1 0 0x0)
(br 136
(k 1 0 0x0)
(br 101
(k 1 0 0x0)
(br 145
(k 8 24 0x1529a8bf1225a49385f972c8853c9d8589729a927122c182565f86484acaf2ae5f972a8a3a2aa2fd850c88b923a9a84749da6a58d830eebd82e5515740fa5049596f17a8e9792d22e496a961915042b6255510fa50c6e9552669a89a91d6b44d4ad9432dad189bb0a664bdab217252d0d0498085691121945c8b9afaa88a3ab25f817255aa2a585a4af25a6285bc9533c15ea68ab13a4b458a6605c95e4b4bf16352c2bca599e4185896a988264bf0632e45ea3215147418c4ac7b19e564262a882f845aeea395b0b153c12aa7898947166bba3a968a88ee2a24b4a78ab594b908e8b915166462862488bd0cf0092109734c448a8e564ab04b2d25f8c51192e64dc969592aa475512ca10612d3302105fa8eac836a3a11d544652e417255992116ad8232678c656ca384189e1dc5989f53c6e95e0a08bf172464648dd4cca195e0a195e3748b08b1d422c430ce1dd5b49d213549e915)
(k 8 27 0x6115295949055947544b929e25aa58bd0ee33c49855d311724b436cc9306504171664a49562e4286589922d40fa649b6162256648db1cd511669d8ca84852d032a5aa89722f4499630ee33ca7af214317aa38588af062d474b4b912d52cd58bd2ac3b89319eb7a3a3741494ecac9211062445f8b92562bd1d19e594a88dd11d4c46ba6e56c0dd2c459d4112a28d3b0d54dc4ad2116e2425e89a99e2926b82c45a9371729d8dd2ce254908a32c62fcada622826da2a4f4162524a29152ca56cb39aa4b49b8a324236c95a321aa869250d5115276b988314658c2c4908bf47411d4ed152caa194b18a2dcbc93d28e36d272a60cf1ba52d2714f4b48a86ea922969d94326e35c9e9310d5434929191b647533)))))
(br 81
(k 8 21 0x2652313104b05f97a2765b97227655a561392b253c2e53162c8309f99a43a2214e2fc17e5c828ea594e8c88f07b040a325b9662acbd16232c0ca18e59a320a290e8c89729c234cb22a2accf067a8a55462915162a184e8ad28aa482dcb918a27429c17c9d972172cf8a389d96e4885d5471ccbd14553c63a5619e2ee2cc378cf12632c95a462fc638464bd14e3145f96e2562fcab0ab2c5254742146289513a10a4689926c49423499a3a25c4d92f0ab4dcdb0428c51428c845a7a444b08730669661ed2535c6a927)
(br 145
(br 106
(k 8 21 0x4649085ca6652c15ea893b4745f92b05799209f153474af05ed1d2bc9d8f2038a7655d1d52c4d4aa89f2a64ecad88b057ab2a894b18e4a99e12d47489057aaa5f83c807933d592bc64a6a4ac9d022cac8bcb1a5796116a24ccf27619e22c96a9613a5fa8e08d2ee1cc9da8e2d42e8990931424892712a33ca72ac11217a47844a625c8a10751614acb69192d204b485312765643229582e47360cc2898a421792e49b96f0954d57b1216ad5112b1354ed6513b56c4853309f33c5449896f2660865649995b28a192c897e0fa67aa65780af27d212a69991d49c085544b92665982b22425459f12127c1f4cf13105caf24e52cab0cfa6214317a2bc4f92b0fa49c53956374cba424d44842ac3ea562548e9630ee2155112b56cb922c1511474851d26a52cb293b2ac474c92b64cc9389f24cb111d23229cc5)
(br 101
(k 8 29 0xea8e80a72a46b3245042b2578b533c874643787b12627216a5bc9b92b2aa4c4648a8ab212a10e568855142bc19e98ae217c9595927463a321f44e4cd172474b113d0cf08f2aa2744392b0a93242547b08f3345087906724c5c962475192ac2e24ec4ecaf0af5444eca88565892b1064f9472660c912215e52ca1a8227e9d8b915d49c5753725a4e49899e0b13246c8af2622e55128e4cc6691d2040ae8ea162a093f4644a85e4c9286a28a2a7255446537058ab2505252a66e87d13d272668668b14ac4ad3b0874745c91a09fa724dc6c9691922a6a185053f2ba19ac18668a719e6444e94718eb8a32322938b92c41195c4aa9530691e4448d91510b118762ca98c5aeeb895516f504a19926ea7a2fc9594d23a8a9352420b14749892b444172504cf25651c4f911192868bd)
(br 89
(k 7 23 0x1568c8cf0678559261710b72b44f93728a8ca76116509ba2329888ca4e2825743c97155495962282a689ea6a00ba4bc9128aa083a89d2c51513d534ac9ba4c4a58bf2564c92109d099454554cf15a4ad0d05899e4cc6693d23410629d4f4742e419c2fc9596e29c274334ac95624a589728e9372f42e41625c96e2ac126558850a920ccd11d33d11)
(k 8 21 0x25623223419a5392f1622752b12e05c9069585ca9e106989530aaa569297e0b59064ad4f16e54c7b1252fe4997a1269b8c704993b141141574324aa94e13f23d190994d5371066e853a62484284578d94343589f81725796220d512621192bc9d8a14f49a90d50c8e8bd04d5154dc5e91d0d65b817ab78588c729a4745bcb91225385e8a22625b8a9364479154ac1125c89d12211c4c4b992b2dc4397e5589887d08315b12e5b8ab11d2b210e4593111d28acc89d2fc29d4f0b72624ed370592625897229e0bd26e4187558c8e89895618a4c43589511a9586298e2565885b97e66a22052cad8d660c56d3d25e48416c8718a4193b1191ba156928464b95cc6291613d56c9092f24e869430ad9560d64a94f10e27c8e92125e49c9315e5393713b23ccf))))
(br 109
(k 7 23 0x25c46a8a8e88e89da6e5b8d546421c6a92126a51c9b8732fc2fd2f0cd04da8228a49459d41099996aa86f2962c4598734fc32c4d9334ed1d09b4dc3352f2424d45247d2ac2ac1f4970a72745f99213613f4cc568cf1193142acb70a7ace33ca1a5e17e9b8b34745046aa2a2649a90d2424882453b4ac968af)
(br 106
(k 7 20 0x9a89397211505c8b697950ca996129620d4714729c455490b7aa6162a18751062f48a9494851d2ac4556511556c27c0588af51c2c4b94b4599532928e8a122a060d2d5b4ad9472c2554989629d95643551093956998c54ac4d493)
(br 147
(k 7 18 0x11922219e29614352c2d2a1a7a444a6aba0c950cafa7e2b24455b066a922c49fa8e296286a393d4ed190c9043a7a2ea51c649992325893f292a1864ab613e889354542cea0911296a98a38ac99e8688693d4accb09ba2250c4450d066a2227228e33962504a49254ad33)
(br 149
(br 138
(k 4 5 0x558cd0b117e5b826ca7a228e87b)
(br 144
(k 1 0 0x0)
(br 98
(k 2 3 0x3348e8a1)
(br 101
(k 7 22 0x50c5989895126e59c539453644f94d192589530af0870ea5345989f2aa54cb116a3345c93b4f40dd2c49c95516b4c4d915e3245995b0a10ea5549884496a9e8b92a64ec28658851d431712c4889b256d192ac28ea1a4a2ea99864a1a4d45e91d)
(k 8 22 0xb9aa2579631060fa59a322844294906695699819c1495d56f16a22c1ac58cb98e61423384ca6206b58c634f44e4b13365389e8588ce1443e93a2ccab2a60a709d52c6b10a1e44a8b799a2823249c8b926a5885996a16a44a668885885b97e52c18e0ea1145c9252c4ab08513b2f4cd14b2dc2ac9897e0568668d62c4ab0fa4692a8c851d4b4bc4c8978464b712f2fc750ca2f41baa08b32764c4448ba8538668d619a9898e2ea5e8bf11e4ec9503c88d2c4b184aa7603a962ba8aa23c254c71663345b93619a5051d1725589e94716e29a5e8b969416225c7523a162374cd172b285b90a12a25e4dc6e9190b72fc4a9722642e4730b91f42745b936aaa220bd4444c4b7434d9)))))
(br 101
(br 94
(k 1 0 0x0)
(br 153
(k 4 10 0xb12324e53121a4dc4684392e2fd11)
(br 142
(k 3 4 0xcf17e23423543)
(br 144
(k 1 0 0x0)
(br 150
(k 1 0 0x0)
(br 138
(k 8 20 0x2322765683c93b51ca996250c504a395529e50c9e9532225953913b324dd21a0631811675a4334c08774e44e5312c4286649692329ea769294d00d21622b4794c5694ec9ca6a22232413551d69306554289892324e44ed1113b324319620892c4669350ea4984ec4491911959450cc90fa4d4b11354f4488b90f21312325899a232b595317e5594d4dc0591922452529251ca89114ec9b8324a2a4a1e46c951292a190d1721430b99629d9ba54c2c5370b14d5310a19625d42c53b464cf)
(k 7 18 0xb513b444a29431020ab12a2c4a494544452d5915933c51c5889f19e50ca7a9a15619a53cb128a33d411722a29da6e0ab28a6c82a6a58a5956a383da729f833c7527a9d86c90627a4f8a08a0857cb151cac9434fc4094d1474dc51d3b2a214b5d45054329a2ae51d3b09f962624a69412a24ed3d17527eac9372aa6785889fa7a4fa3229650d0d4c45949f855cb128a4fd3b21a54d2512512527a59d3b0cf28e4ed37106106a58a1a1a54cc9)))))))
(br 89
(k 8 27 0x2622dc2e427216e245252f44d9568e89c8d715b4c48a9254dc4e42fd1d2822852f05c42c53127ca095b0b9a7a53d63374af8bf26e2222221324c54125e1995055516a9e8bf13f2924c4c49832d69b89caca5349a8a0a1a8a94b1ae26a928bd25a4848c88c82be464a0aee5e89b2aca792f47533058d114cc4451504fd4b2e68c9594749792133c4dc4f460c678994dc66a2a495530dd0ab2f44753126e4b44f8a0a2a4349095326a4bd430244bd156928b99112aa57c2e6888cd4c4929671ae52d330ab26233d1d1592624bc50a6e4b44cc4451d09b97a6b82226cace5448a9732b635c9b9562344c81e54b26e4f48899e27c97a324853b)
(k 8 23 0x1d44e51514f0ad29ca1ae25889894d2862fd2f053a624c851d3113111951cb895658caa84599e20c2c53919a19a9984e43a9ba13d26227a669ba58a5e2445fa825646b84ec8aa322824d8991625649c8b92625b813f35cb7142408bf232564558b14941266b8971062e429d372724545f8ab2625e8a082624394e17229628a4990e679750cf2dc1d4b10b728a66a3216546416e97893266aa94f11950cbf087029cb7099a622057712e5584892614b2fc9d8a719ea197a23233d4f49404997a5244ca76539ae26d1d21a2d21620bd08f12a4bca999a5589327616e1062549d9552ac9b4dc5545e85ba3a16e17a8e92f2ac5897e9885594708317e5c89329e27e9b80da9ba8e4cc53d1d33429d3b0234cd0852e46296e0ea4ecaa8832ac9b46431c5881724ea325399e12620c162539561362664bcb29192c5390ab1d42c4cd09b31cdd0bd35d11))))))))))))))))
(br 144
(k 1 0 0x0)
(br 84
(k 1 0 0x0)
(br 135
(k 1 0 0x0)
(br 113
(br 108
(br 110
(k 8 24 0x12a2951100aa8e91721c21c8b226444378a196229cad0f610e1fc8f2a2274ab08713d1c4a288f0e64b82943aa3a0b12acaaa224d88b90a2222c42f4ad12625c388589364c84d856a7623c3d80fe4393f14e49cbd2a207f24e444bd23c3d8992ad2f08f9274bcb501c453a8620c3795f1364887311621429c3785527e45c5594a1dc4fc8f11123a4ac418ab04c5130ee4fc9b9164d87108b23cb111f2d428a16a8f9560ad21ca28b547413256a2229c7f32c444d3)
(br 107
(k 8 17 0x22a0a52cc2cc9318e2ae5d8458a31766284994311d1c469962928162469462862c4a518e2865984c9252ec4fcbd45c49447c929622cc638c553447c49a8e23e14b18a8ea7e5045153703f91a47c428674ac34c454cd80dc8ea2aaf89ba2e3f82f14b2be19b5dd3707b45d1f095ad64dc4f28e2be2be94853a2a45c8f50c27e8f88f9765ecad94b01e49fa260cd5f23e51466d4b1a695851a6eab818c3d8930d35ac91020c478822149912224c4d97a1324085e98a2c44ac9b8b7a7e52857c791a629462b0614d1632ed3f0c51e4378b1a3e4dd17494b7)
(br 99
(k 6 17 0x25e47c4bc9d85294312f46ca78970ad3151529a16e9393108998aa2a6e2c42365b91a34c15a12e9d9172b23153725e9284f48b94a4951d)
(br 91
(br 105
(k 4 6 0x4944dc5a8fe14a4942851d11aaf88f)
(br 90
(k 8 20 0x2f43e82f42f5372a64ac2b51f25252d1522e0ad52d2544c44d590b18b14942c68fa2645c58ca54c44954d0a599d26c3043787b02d82d982d298f1335e45e94a25226d1b0468b629229c2f8ad24a318f226208d26c5b07963cbc94d23634824a3c8b12524dac6978730db11f52c1d86d99620c7d03ea5e0fa50d2912f136a68792be1cd470928b19792ac3ea5e36c12eb18afb1e24c47c7d52c005a279362ad435552f5353f1a344c8ba3a29a504595130fa31527)
(k 8 21 0x23e14a1222b48a92b47c9f898847ca515a0ad2728fa269282f51f15a4f4a191745446a8204890e4f47f22625c5188faa2142608528a32f4149154a51828a8454911e41431fc498794bcad0b68489969791a2c64f44bca312e25e3c98a14a25e5685198a44d3f47429451449428c544bd22a1e489196196568b198a8ea960cb1e44394147d550b785bcbd23e44889aca4e5250bd14446a4e5582ac29698895962569152b29293d0fa22aa283e83e95a8982884bc9491758ca1897a36304a529a50828a528419368a819b1365097b25625eb4a72445134f49394d12f4945153131444ca291a11544c28cc524e0f2928554914c42449b2f537)))
(k 6 17 0x2947f17a5448a87111a2764c4a78b331444cb511534c5cd1d1170ab0db16a2644bcc126e2cca706f34cafa4a47462a4e15624e2f4a723a3145a91e554a591f)))))
(br 105
(br 107
(k 7 17 0xab84c48514b14b4ad5711a5b815eaba5a23c55c8d0b29434ac4b42c44a89114e16c3d90a2340569593eab96e176628ab84a95eb384282f6bf99308555d2d4944948d1575842dc5da8608527c7b0bb15e478c551d2309595e1ec4f8ab28c29e2caa18852dd17)
(br 110
(k 7 17 0xab0b94942ea7a1566595913e091047a7a5296610a0fa1968894a2442452524e57852972438928b31e45bc4dc4dca525257893254494b503da2e2669e93121a2ae5949494912950c4f531167434a5a7214b284164a54441734cd3d0f2524439632222664453120c4f5250b314a2542349f09f59d2324e12a284529560aa294286998baa724a82a92743452c2a8ab31a286a28529969e81e495564928b909392a284b5474b7)
(br 139
(br 79
(k 8 18 0x2560f62865892b05aa922ea9d87946d1d0952144391327a0b12d42c4534b52dc55d1307922646c8d10e86846c46c5da864dc9e8c91564a88716a8a84282cd0d1394b48e8932941f49510d3245583d98e10a4b4b1057d394344dc2f9494544e52d07d0ee4996a51813d214490ee1840ca1250d28c2a8792c44b89696e2ac2ac3c8a711221c2548514631d151432eccb10d0fa2345fc4551b2ca52457c9eaae519233142cc508bb043a7a5b43d8ab142154448a30faa29150ba0fa588389150f6214658b316e2c4a529a4b511)
(br 63
(k 7 20 0x2220868f64b84ba262fe2585d13646c25cab304454b91462cca516a14a46851926069142214af8932ae4b4a304b8a329446a2253cc911d1921ec5a91b31c1392543e9372b228ca10ee24c2d45d93d4b412a24ca4ace2728e8508951334b53d02593d2947d0b392a9b8528ba1e4294a30a32d515012c4a85f12e2cd2b2361ec5d8b54548512d27a4691314309727225620c6491aab8b511308759446b0214f4e44393316d2352d434b7)
(br 55
(k 7 17 0x49c4b88713d2dd73050d3d23629295996af89593b5bc16a958989462724a88727a25d2d0b992d30ea98304254b753c474c7146a189dade52424e9e90a18232c8d89509728c4f41b4b494a5145196e95828d2b2d5150244b793932c8d94a4ec968a316f162324c711a12d29d4f0608692862de244cb23a46ca511a5b825665865ade2c4a52865343b89310a4ec5bd1b0a553c28cc125d0d0368c112b28c9710a0a31764b90e53cc5)
(k 8 21 0xa7254638a289b97b28a4f49518e5b86594310d2dc4ac51465a7a56458a3a12e9684548686096e638a4a8a9c818e8e8852c51b29419c3c91509bac611523a4a88d0732c4939260d232ca708d2ac5296e3048996a18e0f68d88531425c4e4608c916a31c24e62d570f244cb70538c732cb10a723455c898c911a25c770ab96a12e2c48518eb98b0aca8689c8558b704690a2acc10ee534695394353d06b5248884284ac9ca7a12b4f59d2fe474305832ea444a5051851a4e5b96a9683e85aa3a4a827a868b53040954e49888729a9684b8a514d5650d2262a69e96e23a65a9e0a32dc2943244e52d111304a4abe2cd3d07d03dabe5ad3d166c189ea1a2d5150a52222221125193b0ee214973145f))))
(br 147
(k 8 19 0xc12dd351564941465b94d2a64f49293b1564a89191518e43451828ca1a3614b2851521a21c968ab2dc9e85b96918e4ed2505889528e8d8a327a494af29407728e0fc3245125216757ca38c609622a434634ad1b25a11e5d96e31c9d84a88d92b28e4eca695331e578a724a3042bca30b731c4a4a38752a64e49298329aa792612a0eea58af1625596a22a43428c6084d488a563244ac4d4a543421a9592211a5d96eaf8c582d41f51b1765ba6a5749e92351d130931112ac47857a7623a51c5d8c948cc5)
(k 8 19 0xc60af0fe8d8c9534949231564ac60807d5549f0a14e46492a1e491813ec793546ca49812d446d2b2ba21c14214d2843cb1a3e8c90cb07d604b529229a3689a94a15eaea268a848d8d14d04e51b2d5592c48a85298d14d52c2725a9624a82c24a8cb5648887910e28ca59154ac94a3a1395353d0b114d1312c51b12a164a18b322a4f52525a0af474b38b718a04488d3149f29a24c5ba362760f64941f4cb48c4955d26a2761111ed23314969621e409f2365b9624546096a4f427c4e46485a96e8a8c544c2dc51852a2213722628aae88f314a6a364f42c42342baaca46528b511114a8994d27a92843a5a07b13724a5194a1ac3c8b505785194a8d88d96e2d4b127a8ea8e434c7)))))
(br 138
(br 99
(br 137
(br 90
(k 8 18 0x52c5248fa3613b4fd3914b5444e44e84b8812b4c50ad09d10629d352a226a4989150425d272322fe2a267818d2f27627213a46d411166284e9375440fe678258cf4d54b05453b5ac9b2b44e5230a298a9291927c2766091b11b1531369c92f12249c8c92524c5749f29418c26d2311d4bc37891232658bb04ba4e24633cad06d464c902b4cb16b46d8d1397044497923219652493a5226e5fd8f13711452c1744fd4b2a69c84dd3f2d654c9795a11f52ca992f5a464425c9c89110232d7f048b263265793f2b4a2a824654d05294b07d32c8da6e1ac1ad1f2468e8b591b16b29623e9ba7226e46ca991f25e8e99e153534bb13725e4fc0d24da3e33cc90bb0978faa089fa6e48c1f44bc9ba9a9c81cd4d3246783e85d90225cad144b7)
(br 100
(k 7 17 0x11f05513613e5d96b0a893a4d45da7633ca300de33cb9122978a50a69352e42ea764e91d21a8d93917d29a494c30a51c4538b7086936075274154650da0aa3888147c4d483054d8123a55ca48aa0c6408b70b71b4a10a89412922a87329a2046911b1850d24949393d0672e51f09f2dc4bc6b09735c5084d422d395bca5214ad)
(br 80
(br 98
(k 7 16 0x8c82a95a10226e428730411691a48e89b8c248caf0aa4a4b70af15a4384dd1d3042dc9301d8ad11b2dd9b2944e42724398224c51ade0550c119d3709b98246d9b1394ecb785b90a0ba4982ea321829193215e4ec4d94113e0a25349c91d0af19cb795a464cf)
(k 8 17 0x33c7d4d40fc2f66093533d372462148c8bb2746589f1322dc26c1329a847c870754dcc113752c0749196e8e8438b2065a6a0c60fa8d96e9b93e5045049192211b2446089791b1269b88d8fa4fc4ca3235ca5054c618850fa33cc116e28c4c8835c52706786092f07d2966789f4d44894d0cf07347c979352dd4109f29e23e65843a5e55c5ba4626a26d6d059c60a6a28c46c30497a6a4eccf644a4830535060a6ad9848b4a8f8a092f4f410c8d8cf27610e4c89b12f27c304a509b1351f4cd95719b2dc4fb5e26ab7ada26a0c64d5af23e0852dccb09916e30c33d7113e4daf635d3702044fa829a83692f2dc1f432c9f19e4bc9d88d93b10a9a8d706591b25e22daf1364ec3b4dc4d497ade19e2dc4f89dad22ce97ada3f88d92f11b33c9189189ba361ac5d96e1824d45b91b52c5fd6f49cad))
(k 7 17 0x15e24c9d46409f46c92a322e2629391222645b90a304831352b44fc5694a1322945b04f89909f126978c10a498a5b8568c316e9290632c52a460b704f2b45acc50ad18a3789d0b711643852a7615a3149d93e0664e45b88730c6ba6e13b16e4f8c51ae8c83051f09f23a23e544ad32c938d70ab93516e5451f4e455c54c5ba721261f4cb2de9f82dd1f052a3e2dc418bb3152548c0b72b4584b58913049ca6e13a2b54108f95a4d86b33c97))))
(br 139
(br 151
(k 7 16 0x5144ec19614a6288529a8da8a274b7a6e28621a504a1a7653c66d452d22aeaf88ea6e09b5446296d16e2868e94f13cb511d16a1425b84dd1d57c13a9bb4a26ea8a5a1761765a82b628ca10a521c4088324a33d2d222264ad23a9385183884e92d29e49c852945384d9760e28684dca546c1665291e1662e42765190e1514ecaf8d60a320c4e86710a53c9b0a526e8d95a0ad28a4d84d91e15a435272d425a9391d2dcc91511374ecd7)
(k 8 20 0x7125c51446d1d10656c56c9b3146b946274938286284ad28cbe9275048692d60c37923050cad09b14a8db062368888f93a4945b9920524c928628527143604a31435b4aa864a1a2862864e9871061924b8c512728433a64951143274c696d52486a7630ca789da3a12e2851f5d429e35c5b9061065c91d24e29412256855d3b222276b593929427ca30a8a762cc294a34dc4eca296f27e62830d374cca185b94324e53d2325c1ab23e5251d0c118a9da6e1415ecc304d8529969bb4a28a23e8eabe50c53c30465a769184d888a76968d715b246534a1a4e5085b4888b914e1365193a4343889389b1111724e8a30928d69f8a1aa252810a9d92715126c3112524e4ec9ca5a14f26c6703a9724749d2b45b9929e8b5))
(br 141
(br 81
(k 7 22 0x4d92f0fa26e5b82b460c3145b94b27ca54dc5092e1264e89b8a11324183148f89927c4892f0af274678a124e2dcb88bb46429429413a5289711e2045086931a5342e90d464498288e29d849a4e09349d1d09d2440a22b42e9434ec8e9361361a48e99e2dcc9)
(k 8 21 0x1410a509b2d51f0de49427c2e4c9464aba76192444b896e474a28134a115f2ec2c8579061d48c89123a9389d850c7f2e2968c101ba8624a938b72d423aa19421426284fa3267813ea79272bc24c678b705ba3a14b22233d1d29ab688516d2742226051d314136b6a769b9350b6a5a939420914ec4e8834642149389123a13a1b49395a2dcc909328a09b57c5682dca52bc2cd3b4dc93860a3233c2ba5294f2324342952728a4744899223211e2b4869922bc5293a0e2324938579352a22e44dcc92b48c9061372842dc2464187127c4995e1948c8a53144f06f173356474bf8a794a578bf86f23a232232aa94a53d3b03196e3b85cd3733c32452a4e5a809f294579272d56d28a5542442d51932c2322d49695e418c90b514a324b923a35816e359720cb2d45694d0b546462a7615f4eca147d2f))
(br 145
(br 67
(k 8 23 0x126a4a7623a444cb1111534e465a6e2225c9772da4649390d09ba3a4e44749f2be2ed4305da4e2bd5706598223eab911286a7852413a304c885f4749b16e286628af0e21825c865a768f8a197128a56cc90a11bc17693893a86869252320bb55c88906a585ec13a8e8a29969b9432842b48f943324514830cb11d50c4f92d2320f6444a19921bc41a76092992a18aa9421bc50d11106a78474c149d3d096a4e24e32c4e857a9e508b903394b02922c2b4cb13a50a3a14a2bc2b5271722ec20cb716c1428e8c118a2e427c9d144137474a119647c5d90d24a14aa28b919452c27a9389388318a8eab61c45b84194523a658629763791905692728a2ec21456972172929360aa9a88f23212d2947111d2dcc94bc52cd7)
(k 8 19 0x2448e8569861964445bc9f9390754444e9434744dc9cabe5089c93726a32ca1a3e46413a8e92516e648608cb0cb4dc47d251069d85256149c6b8ba25d3d09d09f2b41f4a51321bc4f42dc5b49906093611e5b94a182153604ad2729a94211620c5d95b3144ea3a06329437852a9e2144985098a27423a5689d1220ea5287b1764f89e4641371365b82945d11f5c51d18c4dc5114f1d41bc174af27cb50a194a1221362dd3d232b888b11d2642dc489769380fc9b24e6489e849a7e6b8b903049b09f2bc2d89e63c295112ae6aca588b17629e0c6578932a226c5d89f106658995152f))
(br 107
(k 4 8 0x294544c91869d8932c255c2b51d)
(br 142
(k 8 17 0x17228837a9996b4f453443a764e4a194213a3292d2ea2d45349c85284384d82e98a6086293a16e659421163292d043911284969392b433c4f4dc2b45b85094a358a485b98233c17cad1965aa960c552c5a8ad2a64ec27cb905b96a6249a98704cb0e569969789d810e4c942224284b713e1945289d8fa6286d09f2b41b49d28c2be50c7b2aa52c5189f830c9d8fea583589d2e427d6714315422243a6e2965195a0b928c4d45c95a23d2f0970aa5b8479492d4c9)
(k 8 18 0xb73243254b08899214b21c544a584454b21cc90a505526d2f09709f4bc4f087194ad1760d693d17924aa195a2964f5113249d02b4c94bcb52e432c2e52f26a57828257d4b2f64cd492864bca1065936274a693908880fc4ea224943dafe43852ad69b84d96a50c4dc2aa5296a624a8a5e06596a97a3218a2ec4e8ad026a569824ba6e51821461c8c851a5e27a9295d2e42e88f1224e848a1a24a5a85bc9d09d5ec9996715152c518528a326a26cb38b510cad0aea5e4945513924a9f9929d85084384b45293b21c9b11614b2865b8d60fa17f12c1fc9b116438a58d62e25194256850852cb717226462aa64ecbb14346424a1865694352c4ed670ad24a17261a7a0d22e4cf0872dcc90b72d527)))))))
(br 93
(br 107
(k 7 18 0xc50c304da7e08118610222c2909125451a922e51f50c2045ec4d8de48d172b4898514aba4617444862946978db0bb867d432448e8a59632551f3025b4a29670a092d25e489811511352bd230bd514b6aae246314246ab95b2960922ae5256750c5b16b63cb1a7e1491412549123aa682ae2452f28a4acaf12f2465586f0fe61cbd94b12b57c1dc58d2f47c28428a50a9a28c48a7e8984b5630c89228f895a925049e9451634fc5ed1d45cb7)
(br 139
(br 91
(k 8 16 0x14308505526c2844bd1b2448699212a4352d13d2b40914b43185099221c9521a1926292e05a2f44b49118a17a64836891254ab13f06f4bc4784ac952443996a13625e8f89e827c9526c6292b04e49558ca48b1ace8f88f8912d42f20afa3e2e8795549518abe99209547c9c8b891f266b3865a5e23e5a9494b51d189051ad22ae9e8a1a3a5f421ab497d0d697955324a0a8a16150c4b53d48c28a0b4a8a4291f122648aba4e9e89ea9a27a8e84db0623e18a9ea8243429e9195a048a7a534c92c617547c971422b40555d4952148e90d4b4c3)
(k 8 16 0xc92222549183f04aa7a10e4e81fcb528cb902692a4f43186f18a2749b0871672ac28c9b2441922545694621d1d0c509e22227a8f89198246c9530c4f4918b390e3149911b19626c08f92d2444eabe0aa6289b474c90815042365a92d0aa274b9048a7a4b44f49930c5444ccc313f28a1bc3c8b52364da464f8428b513a12e12e3892a18a18a0d24a84a93e9e86b0fe618494c923a28c148a11962d49b13f12d4752f09b1cc48c8723c2ce12e658a321a12259c9d32418ca104e8c12221ec872ac14349c9d84f21c4da4613e0c921c48848a4628248cad49c18c4449b0fe324c3087123274b91491968ea7a0ad26c4f8b92d42e44388512a2f42f49b1320b510e19436a764444a8bd19623cc908110e264630ad25a388a14bca7))
(br 143
(br 92
(k 5 14 0x1464441dc4b93a1d450ca791d24a5a8711964f84f90e49c13a4f932214568c3)
(br 91
(br 142
(k 7 16 0x25e9684fcc915e192968792e221c4c92a0c92544c8da1bc24448c3684792221c52cc90af57c0f4bdaaa28c95050d7b2542b4911469695604f8a3644a692d244a488703c89eb224882863d92225a5782a8ce4a84a946558a49421426583242544cbd0349564b4aa8cb0ab123444a680ecab18258d5f14628493850d5f07f5348899229a49d2d254971331330fe648439460c90f248c872ac4bd130509566098a12a53452c9b22631e9786a49b19cb5)
(k 8 19 0x4f4439810f22844c92a12a27a5584a885284244604af4b4314c953c86825a52c534a12bc97a9e5684a97a2d44b4a991b24a0baaa61ba8250c25a5a5492322d43254b0b0a9224a08766d410b55fd4b14d6442f57557c5344891b286c7b2a29604b90ea58a318a4645a8a58c92324d8af286a48a5b46d48a684aa822ae46d6724a67c5759116ac0814d6052d1924a95d21a2b4c301ba820635ed952564ccb0a7a2ce30a4f432543236a08b55dd2711b19552c2a646cc925e13d0ec97abe0761425e97b12227a4b84892a2a26493303b2d42acad5059b02a86925e3045148c2a6a092f15648c104b504da9a48c9519c3141a44897a57456813891076314578438ee558978912462acb561513))
(k 8 17 0x990992a23152309513a8c89aa5a2465e82649517a23a4e89104cd1d2324a8bd122478154c523a6095610e2546c44b88710d27a2744a8a30bd1a58507f2441dd434ec2ae5587f09e8a3154970c512ec08b508507f28c7715712e1fc9144c44423cc913d13a46c2551125c61c9b16aa78348558aa2462f44e95e15eb196b19c25c4784bc4b90e2744799228c12e519135dc4e5670ab19c324a10444c526a196d8a6650d230a3196968b54749f14d0814b468432aa591d4444895646527)))
(br 147
(br 87
(k 7 17 0x2f47912a8c830d190a685d21a2b448942232a58851652f4b704a90229657c2554d17a4bc8c8912dcab44c20425c5096e25e5ea5a1564b5351834446d89e8db1331821d455cbd0943042842521a4c88f0c51b44e84f46da66568568bd16c6143052d2442142b453c8986f14421a5e86b11e338244b7232319062664c88c89e96e5088689e97a9684a899a7a44cab1b69784c91903ca325e85e92a30c6da3644523)
(k 8 19 0x59c27ea19112362ae4445088516a26c16a4d97a3252f01fa864a84388513a47853d3d11d2312d192ba85e94625e2f426c60a46236618c944c6d8a1812212a3bafe2feb0ace478b0abe17a0b550c2b45ea1a4642b4bc9532e22f4649424d89ea3a0ee30ea991921c336b3aae36d2f04da5e129136bf87309b475434fc28623c874444bc4bc911674643494924a50c4bd8f0b1a324b448abe23217aa1a7e14695863d4347453c2449f8f2398db46c4444742e9232548684fd232b41dc871b64f4c303b24628446cc90ab1fc3b94b2320c12361d8a4a4a584ab81adb11421566087909aa36cd8a218a2365a9236155f06490e192868a107726d2f0465b116552c9194125e288508ce0afa9ad8a922453f44cb7))
(k 8 21 0x58d816ac9b19648c1ac86aae10eb68c29220872229194b25a50d1d13f09b19655c91a262d413689aba28257491296a2828465a2655d4f0914ac10d1bd1329648c96a3614216e10a2be5b9422b44e88c93216c438bd11920c6d80d63ba82304ab44c156b4957236a785eaaa232a591d0c51361d4409352da2644f89590d1422f4106b3841a5627d4f2dc31452d4f1bc514142b088555d130830a21354cc672268e8478628e22f40ce2f52b14f3145dcabab659cb709544c4cca59570ea9a84c93a558aba3291826a91a9e4f4b19190bd4ed2d2bc2acb9)))))
(br 107
(k 1 0 0x0)
(br 90
(br 109
(k 1 0 0x0)
(br 137
(br 103
(br 140
(k 6 18 0x18f169182594a88bd13a28d2709326e8d87b0c12be9f85b8c53254d1a32ee4d52f12f0a4942959961723243b8c52ba2752512f1920c153465857a5e9b89f93716e489415fc14e26e6497746c9f)
(br 100
(k 5 12 0x1270ad46c398c615a4e4c50628e69292f19612e5b8938be16e24e1454fd49276629460812dc91)
(br 155
(k 8 16 0x2369586315a060ad62b55f097abe46da112f27646ca492612693811d1b23a1dc658ad63c7f09323623a0a163ca6a3623a658a496109732c8d95a15a978fe167236568a49812ca958a5a3a31a6a08d95a32c608a327e58d3547c2bc15a174912725085f0d21cc6244746591b11d28459cad63c2f2c4aca12b68c65b02165624bc9395b47d11d1bd2b51f08307d244569490ad47c8508309cb123eb0a0af0a125c5589525e568a25b84acc117d4e49d8938d22725785689327247cb704f88e25d6b05595e9788e8ad09518f10a4f83e23a5049c8ad0e42b46d2568d84f883284c5)
(k 8 18 0x2744b93b16b32c57d6124a27631e5dcb59392dd1b09da6a2f28d94908110a6297d17719c4949a8ee0ab0f4a495f2ca5b89591d18a4d58f4fc3260c115ea694626a14f24cb195f2bc94a36c79a114d12503ea562b450a9ac783e9222928d96e93863d4d2d2544af96b2764e44e4a69253151f01ac4896e5ac6592523627e97852c931d432248abe24e4bd5106b0fa9a89298a1464fac62360d25445ad6724a4bc7f18d07f46c9792549c534b189791b196578348e62540e4912dc2dc5089f1271f44b83e8af276c098a29cad18108f8fa5b8579331811053507f14d2dd45173020902c0945276628914e541))))
(br 91
(br 143
(k 7 18 0x8e86593f24e2ae4fc7b15615ab18a517a156074b0a3a1364f85e9350a4922a6a369b8a9811d18a9c9615ad7f2f2a697b24e4945e53f04fa9a998bca4657d4b11b2721022925846906715a3ea9a0d218a3eabe294604296a693714d32c3d95a26652cca93f27c52afe1255fc1dd392444e4ab05757f27cbd50449c09a48a9a1743683c8852b4434a317a474c9)
(br 147
(k 7 18 0x23655c2bc1f55f15f2854d06b2a6284bd07d14146c9114d292514315250b684198215e9f8c49222ee33a9a514a88c7a92a58af94b2928d8a9a6a9583154914255c46caf0b692b534a78a995f12ac793552cad14b18d336558ab8214810a215e56856b12a68bd4ac26a63d5f28229256a369b81aca08489362328d89f95ab1a5e48c3144d96517a46cc9)
(br 155
(k 8 21 0x28a5631a8d90a2363b8ae97a17a8e8ae91d10a09e5e8958b18c7a364f8b2a7e11b2565eabe18f46d2f1f56703f9a10bc8fa8e856a6654d3f29e4bccb051aee54cafa922361c14cc2b48323a29218c9f53428c8e8950c12ba2728d9191f4bd09f2661fc51a520ad2c64753f0f21462fa5dcbd46c5049b57ca10a6828d1b0afa7ea6a923994b18d07d07e0e6514510c64a48515352ca0aae2ac4bc8d936628284658a594f1f4498a9b3626c9f9412662ae8d82d6958ad1f45089363c46c5099f32655d8308902d46d2f53404d46c568631f41f43f136af89985688d93e2252b1574bc051a9a2552b15a4fabe0e60208e68d85353446c6306732d831441c11f55717963c999490ad31e5748e9392ca52499ace0ce574b191d15a4cccb12b12a196b5a969485684fd4d0b4319290de4d407e2b44d4a28a2c786346ca089f93631ea598a11b23a23818d1b4acbd14d1060fa6083e8c54749c8512acaf)
(k 6 15 0x1630bd0ce8da9a2ae63c23657c559872bc604a119655d635040fab185589b0ab5046595e10c8da7e16317a57c2f57f2d2a091d4cc33a5e84198127213e5ea8210a4ad5723a51855c4548c28cc9))))
(k 8 21 0x1fc5393b12e5589792317a6091b04ec4ec569634dd1b13b4945353927ca9857c46cc50ee4f8c94bc0fe979252721dcab0934644d94604d4ababe608518a692552c9aa569391b23a4e44e4a0ad627c9d85fc9f0de18c55857d2b1269393b2729b828d5f2b44e492a461564643184f93925626c1fc6289b1468d855ca30fc1dc631260c614c498bd0dc4ac9c9612ad3704d946538534a090693895a4a0832724ac8e9572ac26d3710d1468d8ce26e1354649c97d14d4dcab2ba4342ac9b849a824e4bd0c5474c104da6e4743395724e27d2314101b81b9368da6e56a5e57823e474959561fc245192bc648bd0f624ccb)))
(br 151
(br 141
(br 143
(k 5 15 0x17165caf8751022f46789353c5297f0ee2be126a8941232535372bc4dcb9)
(br 140
(k 6 15 0x930831461461462e93e23c658c108510654460852aaa5ea765783b96e276678c925612712729430458d2724c2549f0ce48c4795e1ec4b4cb1920a51744a96d2c65b8cf24433cb9)
(k 8 22 0x15e5e8a55443154b0cf05b4af515570a5a9e65857b1e1965b40af6accb146aaa3a0de5145ead25b85351d57c294c90538fe5c84ec2e94a2be042afe3e855c7f18a678b36f42dc6089ca5a5cc2dccb5b42dd95026abe93e3e86f18263c6594d13a2ae32cb75140ad1749f29a63c658c14ec33ca78b309b4ec2dcaface5e842830a9e5282dc512764d422cc517a33c2dc9b28caf16117706f13e4d85198a24caf09b06f136578c52e663d6d19629658424d7d33c585351170ad22e9688b82595e24c50b1e2c25e896a725ba3a04e95e1ec5693e26a6783e8cb18c528a72e53724e093a764d89a82f45b27232cbc94d2dc2445ba4e13a28c9f12719e9d95e15e2dca50938ab96e2f449c18cb75b44ed912bc49d1716d33c2bccb1ad0d)))
(k 8 23 0xb7156494528b90ad02d94f4349c8ad16d28a57c544bd4ac13ea7a6e5b855d2b1564e5350a2a1a4d84f9720b72c25152b19653c9994b04dd6f4ad351368e89585b8ae2942f22c6a79912dc17a5b9822c6a58a893555c4d4a7aee504950ab4dc57d2501bcad2dccb13513e5ca3e4644642d62955d29a2048e8ad4dd3b2bc07d2dc4f803d1f4b758ca592a8e82924a32c26e2be9da3a23a998494ab16e4f92b0ce18a4654b2bc16e8e89f2945c95728c05685ba32b89222acaf2863248ea4e15e32c9593f0634642bc8e93326c5c94e13625a5b855a8224e09f9221924d91f2b4ab0a71ec29c8508ea4e498b310d4cc4cc2ad2728a5b8fe266192475270a72944d91e2664ec9f00fe4f83596e29d6327e8e95709da1a2044789319e2aca1a4e27626e8e94a13b1fcab86d24e5c9468b88e85149a94b4dc3f8472c624652d1d0a52463b8a7232578ab91f28a4752b031982624568c923a9383b95733c8b))
(br 165
(br 143
(k 7 16 0xad11e18267825c4f88f24a4e44d87715a9d848d4f12ea883c98a57811c5c85c85d16623c4a95ac7811631972648af06f2952709b864a3226e629274ec4d94605d29a6542449b0d628c2447315f6f428c67b521223e82b5d72bc52a4e48cb716706f3044b92709715e5689c8a49826846499e19e146938c7a6ea18cb127163286608b18c94e414a9c98f17c2bc644c79272aa2fa9a2d6254c7a6e09b25c529331392bc1cc5d0af33ccb2dd1d)
(k 8 23 0xad232ab847a8616b47463d6f0af95e0632dc2dd23166488489231d42dd1d0632b464a4e1272be63cb753c534bb95726a58c5294f27c5042e663cb693529e5dd1d4dca895f017127d791421d48e95503f93e21449966578914dd3b15d2924d4af8b750c1fc63d430ce11cb911d03f91618a92b1e23a9a8b70633252709f24e3245c8c12aa8c99e8d88e9651922bc8c8568b704794349cb59550c14ec244af11d2dc63d4f13929e3152533c2722dcae9552d65251d0cf4d5370575714652309711d2929b9232764fa369f886a6602dc2925851d63d4f29a4d4c18a68911714753733c5284894925a2c28e8a51692f45c44dcbd09526a5b48e82f93714d60ca796e17163d9b2bc06b126a6b1e48818c6b2e4474c933d2708e98f1729b94f27c0a31372ae56d8f2da58caf5340644b8926a6a4ec796f2da15e659392aa58ccf14a4fc9494f065ae28e89aabebba3654d2b))
(br 179
(br 103
(k 6 13 0x1922869382ad270b71ac3986093958c2acb90f60c665a3e4a8a193919624e51a76172a28958254b72728f9330a323e2bd6102dd1f5352713350d1d)
(br 81
(k 8 22 0x5349da5a8e94921a25a4cc9d91b14a32d1f14e46415657c9526646c6595e55c474a48cb4fc2b44d84da2e0fa1121f4b726a4ec6282dd1726c9f89c81729a8f8cb07b1925382d6a684dabe16cb79632b612c9496e24ca989a9564ec6595e2662aa8da568ea6e0a88a892d2be1c86d2ae8b8fe2369a846cc926c1825591b2bc5397210647c55822e4194a23a45c9b12b47c47c2ee8da6e504ab95e5b8a18c92e445c378ab23c26a4d88ba7653a4e14a046c9f1563f95f0732dc4da6e18a95846d375ec4dd6f04b91b4dc47a668b88e8bd2bc45c9daae49c2728e8b915f49cc928209f16e8b88b94e8689ba7e46545)
(k 8 18 0x1562f424cc149c3e8b9048a763025691d18223e26e91a4e2acaf19612312346c9a9292bc5848dabe23e4b56312b2469f8bb92350c23a4ac9fabe324919890afa9a58d192fe26e474ce965302505610a991d2821f54d47c2364acaf55c5bca98c1a7e5dd4349c27255c8d923096a9a504bc95e5a4c0a3e2ee9f88da86a7824eb8a6e61cc197d2d25548c81265793f1369b95753494a8a5b8324bd89b49c4f8a295512d49c65a3a2d22aa4dd1d13726d1b0972e517)))
(k 8 19 0x5b82f82be95a4e554062ad62f5452be4e4aa96e2562dc2f5452aa67a6e57867a3e8d803b0fa3f93f33caf02ad352bd1f1063244b92b4ec19225c559532be8f92b09b8bd2dd452945c893893a3e050d6107d4d49333c5e96b1023243d81f4d196113e678e62e4528a182953958c9393b1968f8bb8c524e95a6e26d1d0a509c85d2c25290d23e14a9288d89d972a193e23c67850c9f17d1632365b45c9269b88107f57c5e8afa5a13e6484b94a8e82da5291d25c2955f49c112429272dc2b449c9f92d2c64dc8f96e1fc4782948e8ad25c7b26d17))))))
(br 75
(br 139
(k 8 18 0x13b19650ca2852aae49c16e1754ad271362ea8f82857b30d2d03f96e32c6791f4dc95062a7649d230cb05baf6534b593929232d1d25627e9182552353c9d92d28203caa29d8c516e57ca2aae1235c42952b23a93a7a31e0e24983ea2224e2e41fc7d1225581068e8590522443298d5541e8b1837a4e23a9f846d2757c32d1f0498fa3f83f96e96896afa1514b49f9275044ecb19272aca503291d4dd4502e65283ea3e8e8a117b2724389b2769b855a4e6283f860d1d4dca08b915a26e9d81451d33c4ad27254a3)
(br 83
(k 5 13 0x26a89a6e50caf95525a2748c84091149c46c9511b29425523)
(br 103
(k 8 23 0x47c26c2b4a589b2a2244af88116e8994550407d4e45689b2aca298a2144f4951415542dd2d12d4ac272898898b747c8e8db46cab826a56a260f25595510a26a47c9523604a93655d1f4b446cc505b91147c89a660b92dc3f88995695a9e0d64b45194112d25415752d2d1b68d88689544c1545598a9384891b14627423e2dc9a8a78f228d4b27a8e85910612a99852c954acb388e84aa369384a91b0f2428a195112611d0e22bd6327e9a824ca346c9994f09b26a0ea8da4e1469595a24e07128c16c7d26646d1d03d4e4a292b15e20cc511d36c0cb29a9aace36c276508cb15a4a84aa920754d45ba3e1350f465af214d6449e9791424284e47d0509264d51d0b720c144ad28a62816c24d4129a4e432816d352842857d12a20499af65ac24d45275134dc09d4fc4198d2fe4dc11cc51968989104a93349c518c547c23e9d8c555519)
(k 8 20 0x918319020b26290d08ea4636c55d131234cc36c9591d25a0994a11e254464910b1a322569a933029a669391d087314a547c2544cc2d69689924614655a3e1392953f474b682a650491896a3a8f92a20d4f28a0a547c3287d2660ab47c91a9e26e9f8930a123ec082191f2961ac52aae8982724aa262268f82e51f09e87d4dd1353c8509198623a30d1129e23e8989b095a6e9f88e94624448cb925205192d57cae86309b1b652c89a3a9b89125252a360a794aa5810e4a92212a8ea3e36c2448ea7a16d5c49e8db48c12b53c9508529e48c55aae47d1349c1f415e3e8a3232284831374f46248d95547412a2851d29e4649392b47c24eab95d23a9184182940f65192b23644c7d4dc93a3a15647c9395e1e98a055a569383d09ca3e33a1a5b80a12948d8968db24ca6a4e4885b09192d18a52a665689d))))
(br 85
(br 87
(k 8 17 0x830d60252dc2dc9b44c8f8a30a3123093a261f8a8aba4989b16421c6707103383ca3a3887d0be4949ba3e18c1ac7f04f23e4d89191d2564bd2709323214693a261462463c88707923e5541e8aa5b9222ce0f44cc9195711307d284b711326a388b08fe978b79450fa3365092b146475271572562564ed2f46416eb7aaa15723a93a5a23a1164888c85091d2329eade09a0f4930fa0d653c9c91d14f4bc51a5a26e2dd5513513b464245271d427a47855d2d1c465a568f94a11f02d44d1d07a102246204358a32261e438a3a0f45508109b08328513246268999132723e80f53d2da574266aa92347424c3e90614624d0d294c5)
(k 8 20 0x1e43599e4bc4b43ca2e1dc478db10e2dc44c4d91711e628438910d64bc4797a09e23a2d6898752963c821a8b85689a2753d29c528505270c509394113ca723a4dd172969786b1b609123a93899a5e43848893a26226438c5113434328b90aba2636c9794a5b808157cb70ce50c96a4e24e3122946296e9b85b87933c33c6b1b64bd2b0628f247821d1d0c8a964dc4ad2725e5e88e93f44c44d0d11d3151f1fc4e4034ac61024992b2b46da4e1f48c9221372744d5131271a51d21a26e0ce8998a14a0e22449b84894a4942f51347c44cb928a14a475170ca12b44c8ba1a0a547c4988328a23a8b8a124e434c52dc2448f28c2b4488b70fa45c4ea461230bd21c21cad0ad1e52711e52c8f8c51b628c8b))
(br 80
(br 103
(k 8 19 0x6310e12a0a349d1b21a5b8a18fe1494742dd1f53c46c9387f26620c5793630c9d8a6888a4e2dc8d8c345c27e26a2965b8ad1f42dd9b17b24c236bda4e89943033a262445b86295e4ec2552747c4cc6194524e8ba820a316b26d6327e55c9989316e2c225e2bcc50c624428c9b0af1464e47f26609128c3f96e898146899369389a9860c624c6287f4ac14326c5b93328a51a2e08e90e26cc51224589a85e8fe2dc47413cad0fe0faa58af22622ca3030d272f42dd131e43285e8ea0f60ea3224985d44c9d10a1612ba5349b2da5143492b13a2b4c507709344c244a325428a2bd3509523a5b93b1363152f46d370a59352a68988727659cab92f11349c122a4a3e23eaa8c51bd20d19)
(br 91
(k 8 20 0xd649c8b8a290d23e12222249c831374752f46c2465790e12212b1f48e8912323fa2610604b47d4b02a92f16d5b0f60831ac1fc4b12213c2da5629a0fe49c7d13725e8e8c30a28938fe4cc48a6e47caf11d09ba4e4647f44d1b25421c8f92725646c47c6b11f23a48d131cc45c1ec4892b44c45c45d3712d2444ca3a5189191f22e49c3d88f91324e35891a5608a488ce0fa07f46c2be3f8a30965fd272721ec2d92255449d2b0ce1224ac9189ba260939229b80ea2625296a368e89192b0a788da4e9b93d22e8e83f8930fa898938e6a2828d1d24e4ac8711b08358c2365192d0d68e88da720e620d1326c12222e418fe2263983f88ca562364884f1361848ea4e5297a15e4cc0ba4753712653c9f897a821264652709348c4dd1720c20c4b0899361ec20d4113d45c3591919c46d0d049c8ea264bd1b09ba9a1443395e21c2a90d27a45c8f9234acc5)
(k 7 15 0x8d84ec8d9131cc158498bd22c51a4e13712d49ca094a2649a9131fc236b1a32091a6a4652f24e2468e82669a88691f25644ca091926a3f9274bc23a514630a2a6ab7855c9115a1f5271274b52329455c8c8911571371548c8b792d2942554549c3198606348c0ec87314af)))
(k 8 26 0x11b0de15512616e16ea78a555c0ee8d9220bd5154b0a794a46d6d06b2e4554b3a3a44d2f0a78a7a3a5b9354cc2265144896e24c96a7e30caf0268751f48b027ad893b12a6245b8c3136b88a70e617a29d1b13a67c9100f28692221c6daae5691d2f623aa28c8897a7a4dd3349c2bc28a5b816cb752c2bd2723a46d2f0e619c13c4bc8729c4ac8e9274fc658db18647821d1321a2365289785395325e898db49caa857a4624e4782ae0e69b84718a95a2625e9f82928d83daae1ac15e5eb222be39a2607d4bc49a7eb18c30db2963229582e8afa568d88f49c8696512b48caa96e17a15e44c46cb72469395511e24e09595e5ea26978aa94543455c20caf314794641374ec2dd272f462a3e16e0e69ea2e15546c24e3ca560174af20c4e85b2762da2bc9da7e29a978cb4ac4ac6544ccf))))))))
(br 141
(br 99
(br 134
(br 90
(k 8 20 0x1ec4184484d18a5b82bd472ae234b58911472942dc9329e31e9f892a3e12621460a76106057a9a4196e47d2f52c2948e91711a1f424c9132c122419253246786489f18a33c0ea578cf2144e4579312963084f97613931e2ec6496e33d270c90fa16e5799d2b28e84f8c92447909385f092a46554af18c53824c62aae1945390a26a6582bc850af32d1911a093aae5784b0be12755d5908329aa782306d0f2234390af4c43296e0af4ec32c328658fa1889db7219cce8494a563d1d13b25a47c23e5292d234629191ecb103d08f96e6a4b596323aa6855c8fa9a295470ea0a591d2944292627c56a761261f46099e27252c2dd6932513)
(br 100
(k 7 15 0x11a28c0712c44b858a961ac5194a44c448751b40890989129d91d26c3e91a44c588f211a3081f424a6191911124a5291e5887914e16229d2f226176294a3092aba5693a15f24e5293504b4b10f6528a30fa24e5693a12d2264e8910fe6182b4308911ec6187d13e24c529362dd39)
(k 8 21 0x2ca5a28c2266793a113304c50528a895a2ed2d0fa4742940569689b16e21493a5e264929130ea4891a25a2744ec32d2f0b22245b8bb1424742951309b27c6791a358544b715a2bc6289d186264830a50632dc2264e92d2ea59c44d5928414a45c67a5a314a325c25c25c25cad04292e4c49f29412718c9d20c274af093ab6469620514c1aa25288325e276508af09c94a44a5aaa8568af11227c48833c4f9312352d16209b0b12bc2f91d33c4689f1222649d1e41ec14a4682b44894a2788318c5b8314b7144106a28ea26425a4bc9b09d49c5449104988952c6296e16e5785689d122ac8f213a52c3051d25c2aa274a515e0ad214468a393a9684b47127e2bc2b4a130c09d51c8e9552bc792c5230588c502ca8a4e93e1a427c7d0c5025e41a764e93e5545295e13a33857a4e2765d8182a589f1ac2749908d1e41852f2442445d89f27e9885d819442a8e4191f30d19)))
(br 98
(k 8 21 0x2322f297ae60cf16249841a324ed4514709f2c65357316355c56a6e16a8ea2622655d2716328e8f89ba2e48c5b412e2d4a592747449d394dc948b69374943045aa6a13e26a27ad2272af82845aa3aaa8284494b544c2644d4cf1e541093a8a282514c10da888a589f48c60c515412761ec2d42790a27e13c3f9828c85093a4d892836827c0d21625b906ab90a8c91d5142dc42a7250415d2c51923a9185b09f04293ea292515a4e48e8afa4616c4093a08527c51c9a96e04fa9a14d514939292dd5713a226a0a3226a2264e4b71625552f03096e8e92302d87f0ce2b51313e2c44e88b10a6796a05b88128426d3533c5151924a22633c3a92628e918f257812689813b24cc144d1d0a145c2b48d24a27d37246464a5)
(br 142
(k 8 18 0x972d555097176968a493b3022752f0528c22b24b85295a12e5aa6e12f29416250ca799528a5d46d31a2252d2621623c8968a52ce48cac8968a54dc3a9951370af525451672f250d2729e14a98852d372b2514a7947266979752751115f4940a3514184184b72d55d2720c796e524b50b55b54b03053522226c658a316e9b92e12627627d3713530c5c4b71474bca513b544274c91392965444b8a893e296648a896e4bcad16704eb4a16e5a8294b751537192c3833cb5057460a6a6789127206333cb52e29b8c5a4a3064a4a55f513)
(br 137
(k 7 17 0x2c628aa696aa394162c648d614b534ac9472766244e5412f68f814733c7513b13b15e679292b433c5694d4bc4e44d94110627c5d1761763381a4652142ec4fa3212665819c4fa9a33c134ad1764a4b72d427c9b8991420ad0fa5a919136678c327410a08527c528ca26c46839282282194b714e5a89d32535)
(k 8 21 0x4193b0d6325271761e4174b94b40d66093517525a12260a760c92da4ec10693982969894bd4b04ed754b41742153b1955c52f08513e2747918215e2e46499eac83054b0c14d4a8aaa0ba1272bc988cf4b4b11310528690fa245311822e55945c13a04ea622349d8bb08549d172864a4a304dca524e31829460d2718642a2e272ba8458f2274b10aaa6ea58518939629a85c8afa769781763cab25aa5a47cad13b05c93b29e5252f1969689a8b72c427649c10a16e93a5a9789d9628c93929e2e80c35548b97521430d3516a968a8a5e56a9a2621622960f25890a176ba84f94d0a52c52d06b0d433cc14649c92f51425c49c294235474b4a686d0c311a4e84e9725884d8f22b2c885aa52122133514c900cf276a292d1acaa8bba52a39692b6a582154d28633c9f8a5a7664433d272c451493aea5a84a4649274ec5b9468c825aad9b5196ac89c896986589292b525)))))
(br 93
(br 139
(k 8 19 0x434c906489727c418a115511d2f4568de23ca318d25412e4a84fa622ee2155f2d429216a4344a89d32496a3a979690b48570c66484a886a5e21a5196e265270b515a2ee25a51a4a4bc5650d1aa2554110d09886f2dc4bc928b12f43f88f12a12a4fa5a037946254c38830fe14e4288f2f4588b194d131494a185b52d2aa8682c52d15558d1d2dcb50b70a316e2b42c4b50fe2552d2824b84ec0de5192f1629896a1d442895032c6f2d42dca31629285e93a08e0f24198a13f1465a8790de2c44e92e1221965a8bd13a3150d3249b0952aa4944944b427d25132434790b516e4944a89f17a5893691828c3da3a0de27d2d11a13e4e8990b12b46a97218a5041369685690d2669180dcc525d590fe12a13a6299215a085434972c4c3)
(br 143
(k 7 16 0x15e1bca587f24a2b486a5a284898274d504cc9715e6a9314b43551910d1472a250c4da5a5e89c98a1314b48d12d28429650513113434b527c2842d44650d27c47a5e0a31aa5c91302e4c918a5549691927d4710d4bc618f609132435486a5a1224354f086a5a21a8c95e0af92a4896a24a15d5048694b2d460a2612a57c568c530cb7)
(br 147
(k 8 18 0x8e92a48c5a84b4c311325479146132474474bd4bca702c4434835149a8811322b44a8c548c254a11aa14224a35496a3217a5890d0a11742844648344cc311906196244d0d0c3354972bc10628e25a7e26a11e00611e2597a1474954914529291a7e25e9684b50d15a2145e8c64449b05885e95f2524d5230bd18c4a89198a162259363b92b051a1a2d42f51306328648c9515a354535292444442468697a5249292d25657d1d13114254448cc106aa1a9684a8a698a355192bc2848c911077354869865b8db)
(k 8 17 0xfe544a293e0248bd1e5450fe2dc25c12eb594f2dd2d03c92e23212ea289aa5a4f8a796e14b12a514630912f43a9069195e1ec31427c3149509125d5930610aba825427ace9685d09513a6498636c36cb901724fabe36c244b715a5a89d13157427ca2a960e62d45b8b94646086195e89816a509391828694129210a6492d0b709d1422f44342b89f315232bc4c46911d15e2f4910baa1a8c84b4bd18a9d84644890d2dc4d457abe15e244af84d98aa0a262e52f))))
(br 90
(br 109
(k 1 0 0x0)
(br 103
(k 8 24 0x634a2a2e4b4a314525e25e5149ba724743a8408a15644b95e2325c81bc5691d0faac92f25425e8e9290d649404aa4e654bf98d2765555912e9695d28a1e51924451412e254910e65c4b1a4e53c9d8790ea28c256554204912ba2f51918a4d41b45e8c525a47c51a4a578ad2724754b04e80dc1cc4dc8d25c2f98a51c5388f93a23e5c95a12ca280fa5691f25c9b825d4551c5389389fa8e514b184ba5621453877145284af1d4584a594913f5cc95a729a89117a2564dc4ed6d28a26a26e62a72142b099d1515251d09126a948d516d23a2743f85045b14b5353f13f57c2d29fb1e0b631815ea5b1624e48a569285685b8fa4aca2a1a17228428e3a8fa0fa398958b231e4895146513)
(k 8 22 0x1372944a80ba2545293620462a2e5191922625e4984d91e09526ccb16647c091094a4e5ea5a4ad1926a2b43a93923a2321292725a44b8ac8a54b54726e24a9da4e47428c113545272f4bca1a10d24a5e93b47c6292624e465232bc46825a4d84aca509ca6e8e8528fe5189145c5791f051a4ea585153723e2bd2f1550c54dc5d12523a18a14b29aa88c5246939252bc8f8d625649c9b8aca4a4a82a2afa4e28c9792904b9220928bcada3589152c2541ca8a2562e87926e5796714a29a978528af28d4731a08fa5624e3ba5a4949aac65551914d139057a9a419494d4948bd0979065450d09c98a9284fc39a920fe5e89629a8f89495124428e52caf475132dc13b20c3b8a514222c3a95e2be4a49293544c4b85b8de28e598a394e45cd5)))
(br 140
(k 7 18 0x750898a2a4e28a9596e629551a14b40c34b4bd857a8e48c51c75256939552f44e844d2529c15e4ac948594b41025789b314aa99e0ba4ecaa89d28e978618a547c16e0af106a3867a568993b23e62a6a28e10624658d672541352bc8324e3c8a2a263162cd250c315e4a4bc84a8a111a29c7555430cdb35447c978cf146041a76578a71770a594a1e5472dc918488a54bc67a4e30d0d)
(br 145
(k 6 20 0x24e4d424414a314568952922f4af49c4d8cb186a58a79270bca4e8696e29c4b49a9110bd2225b88f5649f82668ea229b85b8a2814a418b313231a1a2f4af4bc4bcdb12d12556517)
(br 150
(k 7 22 0x1174ec9392e07f1ec4749391a2f24b99e26a4984d94e47c5784782b4a323a49c598a713a1ac618cf08f2549706aa4e5084995e2f22751123eac828c28d1d21a2846584b9868b8509aa14e5e8578ba1ac12e578f20a523a47c9719646ace1863545e95f11a1112561dca112e6791f52c19e8691710647c5c8a515e978469b604ac4aca34742e98345c8686b1b64bc634a125247ca5095117474528af2525e8578b90a111a48859354b7)
(k 8 22 0x21a33c8b98d28627421a9790621a6a841aaa0a53148992725227461a5618a3a89105798a5686797a0aba2216e9a8fa2742951701b4a690645cb719e508508af15507b14a28e899425b85094e28616e1263065292e62a2e0c287526a314a133c4c8a51b6122978a2a4e20c9d0b70b745c45c971b63788b8b71022642642bca10f445c831e51d05b92e08e96e12b1cc7f07525d1314545cc523e46844c44c51a3a36c9c86912a1352aa1b51d0aa1a4a11222e4cf18629423a36c4a92e30caf14e56818a5189d3228ba4a0b74d4929aa04686164c978cf11715533c5294b6042dd27474b4899aba50409530aa2a3a555392f537)))))))
(br 137
(k 8 15 0x8f88c89c84da4a27e2bd4d2dc4e824d3519e2dcc1117182ab96a1764bc4e85aa6a2ba29ea297130451422c5a8fa2842d49d26e9c82749c8bb514c6a2228e52c9a84e9764dd4d1990ea2ecb693914b2ca2ec8fa829298a16a1252dcab89110e30ca8a9630433c4c8c324a3244594b29aa08274c548c535372b413924c9b82dd392ae5148b92f14f48ca10b704f48c5d90a62851cc5125514a897113a2ed191929e82ecb70bb2ae0428a12ed454bd2315712552c494bb244b184bd231231426095a146648608a2a5e136888a392314a5a8888b52ecb185a9921453244c8c314548c915a428c388b74e50d)
(br 139
(br 93
(k 6 15 0x915149191a22222291888a324e95f2822b625e58821c978b1214234234b149423c9b2b44f49799210625e6493a24a5c848cad30d2d0a125a57d1d04284352f2469683c94211e398972dc588b92d412f514870874e4c5)
(br 157
(k 7 16 0xb12d48f2e651c23d3921a2eaa193d2a26489282db165e4674494c93165e57314216a41816a2d8b34955b04f4a51864792e17156cbc9572ca5444945151117328d6d041ab655cc29792a2595c30ba96224aac92e2ae9ea1a9684794348c434c523a12f13d25e60a1a25a2d4a893d10a6483689116a50ca50b505b18b5ccc90a525c41a4a3143142a2478a325a16a92b3606f2844998218228c9747519)
(k 8 22 0x17927e24aa094d0b9b06a993328617554ca311d24a24a3148eaa64cca789291d50c10e28d2d1434650d66c54c8c8648a150caf9335645cc192a1a325253d017d3d4e48692d08f50c88a460a506348d2940a516a478529462152512f55cc9026c8d04f214235572b42b46d0ad2d4b71315342e692ac696825e9e90d2b55114d0b757d4518a4743a8b613608526cb509785a96e2d89924a3051d28e2451904384e9361364bc4c447a4a56a5a46449496a3a1312329796a10a6290613d2dc3049b48d5b)))
(br 146
(k 5 11 0xa592d136af864a7644412d52c6793b4357505dae25886651d4dc9e941)
(k 8 18 0x43a2213a9c8438438c118a888478514c14bca516e2869c8a889d2451d0c52b44bc5151110a3c8c28a5931594a2a5a12f052a5e56931232888c52c430418a97a3a9e93503245da9e57c5790e10e1e45b9822da12216f4b4ad296296608de0c92dc8f27ea182d85d94314e4fcad326624a2961132588126438a288f0b11c4acada4e88eb220ca14b5b54516d2952d0b129c474c1444294215450b114a4e8234ad3042b44d83789928a4592214b116a2a3a10a2c4a28a71325d89a8a516e2b4c94bd0d00b76052f18c9da3a4a4429570b108311d122478ad94e9783c9828685b95a4e4b511104e8a56443c8ac8b29430a5222608b7574c6a321824889e94d5d42f64da7214b4449a8b7324305510a32ca96a3a2ea14a2ed192221d49c8304244b714b14b2dd2d51c3053b09d30d7f09d25a648a143450c50cb70b755c9d85da1a2ae569392d51f))))))))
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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H3_R1.H4 := by
  intro c p hlo hhi w0 w1 w2 hr hb hs h3 h16
  have h1 : 105 ≤ p := hlo
  have h2 : p ≤ 105 := hhi
  have hc : p = 104 + 1 := by omega
  subst hc
  exact one_case (by decide) closed104 (redAt hr) (fact_or (fact_or (fact_or (blueAt hb) (blueAt w0)) (blueAt w1)) (blueAt w2)) hs h3 h16

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H3_R1_H4

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H3_R1.H4 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H3_R1_H4.result
