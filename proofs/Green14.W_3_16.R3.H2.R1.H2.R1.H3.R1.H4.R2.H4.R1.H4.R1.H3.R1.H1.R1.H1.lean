import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R2.H4.R1.H4.R1.H3.R1.H1.R1.H1`: the innermost unequal reflection pair
is p = 108, the pairs inside p are folded, and 1 more cell(s) are fixed.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
The reflection step (`foldM`) reverses every lane.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H1_R1_H1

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
theorem closed107 : ClosedState 108 238 ((Nat.lor (Nat.shiftLeft 1 107) (Nat.shiftLeft 1 115)), (Nat.shiftLeft 1 130)) :=
(br 117
(br 135
(br 138
(k 8 20 0x2cc27a8894d1925a89192f2c44c42c52b12b4ec91a9206792a464254c94ad5d0648439662ed2b1b404d96a88a563b84b8b319e2dc8109da564bc2ccb522c628ac8a7856a222d41122b457a6215e49a5e648a715619e58888ac2222598448979925245898a2225d824e544ba94624c52c9195e648b317692a2e2624ac589270a748c8b8ad05698a2c54d0ac96a65a1a2620c9444a7a5629c4e87d21a12b2224ec988950ad256979922ac40a2e2224bca505aa5629c5d8b721a4691d05791128a918b523247c97829c4454f16a659074ac2ed1713a5895211125e58888a9e22c8b93b12f29444541058a9e8392523a9082252f1661665292510713d28c5996d32433c28cb5474d1)
(br 143
(k 8 20 0x11b2324c42c5210a52423045aaca14a688408a50c13444e47d2d66a8ae99219a3143150d11616650cd115a42460893a6215150cada4aa082a49892118a4643f88b37633c33a761ecb591b2869f8b8868a12435230d10aca86324548bb0448a7344b328c2d4344b31769283253f2b4324538a319e2b45d9aa08b2a4464b313f14e24c3daf660a3a27a16a2552b11616613d564a93044acc90959664f4256c892a5883d8d50a930467b0616627e4a8c15d45185399a0bda7e5da42888ae94f246146254304539663446446799228658ab229e17629e6492a5b446ca708b50429cd14f41f45754f68c2c450cc50d54ec8d8d14842ec9ca4a1252ec588c933535)
(br 103
(br 104
(k 7 16 0x20c8513d0fa5644a9aaa184a8894d4594550e20811925193624a4743d892a7a435512bc324504388318714742864a99226245c1c5430a89929290d212469465a84949b1921652bd4314e2349396f26414a25e54c470d222e3d89928c918550409aa318318710fe4385187f0fa18c830a326a18c8b04d4634f418d1d13527e54c9594122e1f47f11d24a3895e6084e43c94b139484d51392421a44487110a6252f292324c5)
(k 8 20 0x458a70c114a2bc4ea4a19a448335252d6648b184bc9524c2ec919961263d95714b196093255631355cd5105aa5e27a4a89954c25e4eccd9774f424d7314c15e5a9351494944ca86958408538952c45d84a99a1aa6281325d92a368658ee1413148b484116b1957092a5e32c9356c28c8883e8a10ee25e578a708b564a59820889166094a334928444cd2ec2d41f4af3244d4c5162182494264b51512ba244b6893136648b115b2229592a1822542544c946232224a50952ac668c51622565d88c8ab176368459231dcd513519229209a9464e9822d4468c50a33242625199a9789290a1ec4946091926449454519162314d5092ab6514ac93f232232b29512da889028b82d428c2049b1765891d0b5264cb14a3350d))
(br 158
(br 98
(k 7 18 0x12b11b053aa624c9893b0d158d872861612a55d4d4a7845a8208312654ca49521aa68a5e26a9386885484d94e53c574812829aa461612a44ecd50f2344a099916e10214e58af2525210d14e4204a68a68b511253c5b9412925889a91a4e50d)
(k 8 21 0x3a93b1124acc11662828e87915e28454887156344468a7941127344bc87904d49522ca90d14741e52535404a8871a22a94d4d4204ab9611354449188d94b474a904a83aa462cd3529a5b9822342dc4745b91124654821cb334421c8909096e3447515e0b32a4a69964e4d50b721a6685b9565385b5232be304518a910e1561a49d276444434b7111504b519222214e32c9a8c15246483053505ba4650c398c92d49394f2424a821c5ed5f254c18ab29a84849849ab62e6212a194b2a6236c8a6a25ea4860a5612b444b527626a144ae9792769194f24e0a746c6594f24e4ec3e90943419653a4212620c9396128637952066a2290a8225625632d4106f12e4d54f0b729c505272125996224a4c49d92111124a9a8349621828488896a29e29e5e4c111d256484d512b27e5a9092a42a448cc12724c49285aa3a4846d0b118225654858a424942351d1361965a96624248c5b8cd434bb))
(br 98
(k 7 16 0x9aa9626a8d84ec874e459c8ba625d48c8959532ae256c19431a25052f0a5a62234528979924e55b1413340a74d50d28248c8b8434a9464b124208d94e3448723249c8b8525350d14c445c4995256c324b514950465a5e0a72a45696224e9c829d353341634646887319624ca994926a97916107106528ae8792726a9410a96742756d0a51d4668b14842b45b8cb11b294334a5a6a04595a438b1152a690743565)
(br 69
(k 1 0 0x0)
(br 104
(k 1 0 0x0)
(br 178
(k 7 15 0x28616a8e93515223a98859a323349182aa525095448c8992825884c44652526a444a98b12465d826a4695d2ec368ad3540f6608339662d49d1253351704a8a909513528d6b051a2ead97648c4094e10917648cb114e86921)
(k 8 20 0x11729246445c811171bc9a856a8222e2d49514109396a65a1a112254a48ad28245c868b34242d49584d8b7494504a99254442a48ba3a16610e0f24a982424a0852c6086aa761aa5694610e5992b2a614a3557f12b1ed170565114ac255250659668e96aa888b855d5b26a255112124649196212b254cd0b71462645885b95a4d48c91719a48d0d2425d85984a85b982a8821d35256444919522465690d2421664446094115a2dcb10c120427e28c47531272505511025a8cd29c2b660c9daa2276c99731172b6a994304aa6a4bc9d919282204b1058aa2564a08c9524117143495511254d45897626aa49660b9a9655ca9845d3156ca09762a29c94e2364d48c917282474989391272b466a1a4856f)))))))))
(br 131
(br 98
(br 101
(k 5 12 0x5885aa361f43794f2664bc2dd3509d0632be548bb48422d2d08b0932a5290b108d43515)
(br 56
(k 8 17 0x22c22c6d027a9a5486491746c9c83688d45454c2ac52a6a2528b8b3a2a6886252d4844d48b9210ab334810d12521569794b0d14b4294648959528a8174af0931e45d86b2a68b89a8813355b11711f1e447c8b16a1a61a6a5ab633490a1a095a9a345591524844e417e8d9a22a4205214d45a8998529522a646a2e1332be908cd22421a4e4569021e41171e4a51dd412d20a7aa69087929a0af5349cab29488b88bab22fc9c93523e64868843a6a4a4d55b4252688a9a3656c698484d12d62d439a3e24222d150b193f504a993b29a8684849345d7f)
(k 8 16 0x135252256a094f12b4cc22cb506b17e14a8688d0a915e4b8ab34416221cd59265fc4a495aa615699a2e19a05d19a8f8790d62bc5f9a210a548204529a25645fa2a1262c431a1a26a4ac116698339562fcd10a09a686869aa60cd345430ec1341f84994b26a1265895e2ac998669768bab62824d49493914a908458a59632a6116118b124c2c451cab12e2ec344931cc1d847d2f34c8b847c47d174cca184cd2924c4d4d3117129162498d34549e894a7215612668a5a1264d44d4d34355b05f9331a29a8c91334e4a086aa5a1a29491501e5732aca9a2e2661021ec42a2e2dd215b45f)))
(br 88
(br 84
(k 8 22 0x14927e94851a3647cb088b8d519144444549064a3659ca588ba663e894a8a22e4fd091174bc9da9a2364248b93a0cb46c9583ea3e1464bd09042a3651ca8929256a685d89d45c4444242ec9d45d8d09993a4a48f911146b688d8a9a121f41f44ea2e0fa8fad613a0fa4f88baf6212658b0ada1964487a09d4a49791f53d3509487d2648b91f088a66bea4214f13a5acaf8fa2d4849174542dc2dd3513f266888888b723647c948a316a2f28487d32447c5b9572564d5450a7a52658418cb4548d14508926a544b3975182534a4a12212bc94b2d615109e9f8652864d52f27613f4bc4fd292d444407d27c4490a1242986491e24c4b8c117632d351669983e86f16a5c45197b2128f867c8fa66959150cb26690a7a2764d4a68bea4245432d2b03f45d0d)
(br 89
(k 7 20 0x2244c90e244398791173241029aa9e26a5f8318de30417e176438c624c10e224bb11c19c5f93627c378850bf2744cc9713d0fa648319824a84a851a52484b70af9430612dd412d64d418d331354243045da2ea484d8950c945c9085f8b75249dafe0992ec998398b742413c950de10a28c9f9924684b8174bb12e0894d442a9e2344f0de27c264bf13a28c6090602a90e22246a7e0fa4cc2a93e1bccb)
(br 74
(k 7 21 0x4845cd3516e2424c89325608d9822ec5592912227535256236b684d53d25a5151f22a0c626a3f8894842569e85f87f46c4ad1f5442ec9908f91b4d48d4cc1325d96b43419c154444ad1264689b182182bd88f8c12e654d5f0bb35425a5b446a669a8569928b84a56d2ea59ca59151170faa283f8b74b445d5327a25aa49472864bc5b43a8b72a22363053d09d45c4692f1334b44f5114d42c6969354350911f28e4449e94326627c2350d0262dcb5)
(k 8 19 0x1211f4484418c11964e89e8ba13ab68a887d28e4ec9e828c7f4a418c4d9432a69a96b0cb4cc5a8b73341fcad0cd10610a2f8ad2340de2d56d2b64cc608cb4ac48428d1f1092dc5a8cb0b54ad0d0ad13f07d24c519964cc3986a8cb26c5b44b48f92b11e60cb1aa215a9983f8cb57c3b0968cd12d435512424185f0608861fc06b1f4d50ea23c428c62a63985f85f8c61fd6d023c7317e2253368c2743790932c4cc8b9260aa0be3e8cb5cc08b8fe6089d12e999061171f4608cb28c3349b4d451c54c632c6196a78a9a362361fca79471cc9d8a32dc9f))))
(br 93
(k 8 18 0x294295172b21334ac4945252b45c4f535444494b712b1524c888a821321325496604a8b35f45d13d0b317e50c9e90e0e63d8469462664ca2213d2ce4694b17ea3859a8223e558b706722e2a48694a5a92107f08d08d14718d2b11112c23488a6a4a80ee99a2e55888887434434b71332564349902653f16e1329689d25486a426684184ad251334d4292889292be47c7d0a52644a5090a8a662bc234830e68b92a2b22648b88baea26aa592127a54813c5282787d2353f2be06313c9911704c90e2a44d92a14a2a48305690e264671171063b84ed4b4951f09724c24c548a5182264af2ccd5)
(br 138
(k 7 19 0x224438ab0949a215a648831a62ac5f8e209f324550c918c45c5a936059aa259c9e8af26632c544a52246990d2345b8889520e225609e11a13ca910e23c57a2e05d2bcd10d12fcc914932c558b71d451c10a0da424a928c14b4b4929312522768d94624452caf45c398624a94cc1cd2b324698cb16e3f83443452b04745c10a6895e5942945793e14721454966648cb1562dc93)
(br 143
(k 8 24 0xa89464f4096a2e5188326650db311614629492a762a4cd85194360cc106b0a5282304468a92225187b0cd18ca195a14610628ca926c18cd30c914615228d35028da32661f49f9923188b0d13342be668a548456856a1a5f828c689924b84a8911a203c93e6495215945c9e82963f93545ca31322ccc109515a26c51921142344144a90c64a4d304f9822f92614b19a2fc4449912b504848fe4a452c22e5047f29e518bd97e0c11fd3f07f4acc904aa6a0be548cd21a698498cd3541fc24cc1344751562d427c1d4c114a05f902264529464a47f0aa25c4d4ab1422cc544b51362341466090d0c14d4949a627a234a904d4bf242ac92933411a599aa1024943c8a90ea354ad2742cc19a2a52922226c5296a1464444d4870a913d4449f04a9666a8699326084aca59661c428c5993127a2662d52b2543349f0851829a8d132489)
(k 8 24 0x51c9d92f5249592d0c15049088d1421e4494524d5334125164d50f2bc8609525644d50921a2d42fc598c114a19ab482aa7a4bc96859a124ac2355913545c4c8234b33543f892859a6a0ab4d51b0b523452aa20304731aa32d1b2562ac59a6a549410bf48413e598889824d4264a90c11668b921156498978ad11653c508cd1562cc24c6892b166609a6156a1a6615e344698a309989716d4d4a18871262cc4c9a226c3f85a91a34c658cd02652133422d352dc1cc4192b22e27c59822cb713e658d13549d04c97e196499520af2cc4249f8d122e548424a934c4bc9912225e5b8549466482d4a30ba96a11a5199211a1fcaf27a13628ccb1a64d44d4b713d1a25486892f1926a8264b533426412a4c99a2052122529))))))
(br 132
(br 139
(k 8 22 0x75174469462742a6978af024d5f4543f8a688d54453c13d2f2a49a84bcad2c44b5290810da6794664828d1f19eb08234cf2d44bc9916616a5d85d8bea5e50429eb3a6a48c5685454f25e5a9331330b1192266aca8a29e9782d4c95045b4cf47c33c5aa928885c41c54d2aa5651527e4d4948a8a628d81129796a4d41d54d0b5093324af1666881469789f1665344bc3196225429d1b1769a8524a6a662665891125e5489889f95544496a3e1652c49a933464c111f2a2098a3e5d85f4bb4b4a08519535457512360c545670538b359ca6a6611f2665441bcb309d2a49a94d2ed4b11f2ce544d117522252d290c14bc52c52c9d116232608ab09a81caa2408609161dc478ab4bc26a1e56713e17cc98408ea2d68c8518811fc4d5512c45d99e1460da548ad18222c5985994d54457933324d5)
(br 143
(k 7 18 0xb314e2ac3d8b517e46cbea5221428d230c95746082a44954311a24a568b193e5f5110a90a927d6d08888150d29058a522862cd115442a4a1a4624617e949a22b28ca7e2da27ca8a821822ba64a5e1921925485b54313a2fcb136c46d0d)
(br 89
(k 1 0 0x0)
(br 145
(k 8 23 0x5889aa5259c4d43c82356d26e5897b2e22b25d4a5aa64bcb39611354649895216216232d191466795d02c535119274a688d1922d4cf25226a534b093113f50ca95944d44fc5d852d35286588589922d5292ba4a860ca08d5162152a68d319e2d53352417b2a45fc1f46a8b893a5496250c144bb19ea48d3296a3858a2a145282588cb0b74b42e6ab827cb75354726a2324d4cf4342bc2da4d49890d26d6528651c69833d4d25e224a191a2a46084d4c14cc2144a4b515264826c549928a9a212f12e5742dd570b75343e96227c1f52508f2a44bc16ec19625184a93a29c508bb1a24e4db)
(k 8 23 0xb70c10a727a28c9f2522bc0c64a96e2fd3516a3244cc1fc1fc1fc730c11d49507f4a41c8ab04a9964d91909f18c6654d09e92a6488d0a9943102318a32dd352c42921670814f49b94e56c519714d45b92f28e608ad13223428cd519227a13f1569ea5e50c29297a9a182aa899a6e46432c5194d08d21c292a689a32a4e8ae8a32b651c7d0a3286b88ab4d4b113509f9792c4c3a863542c5551929495208d2a64d43f8af4a43a8d512f27a608c93440ea4a4d145427a5344d5472c44689915a2d50d)))))
(br 134
(br 104
(k 6 16 0x8f94126a244668bf11f02463c94e244578bf534548a6935294c519a03591aa696a2b229d1d46c23e6793214a2be49c9593b264b3)
(br 102
(k 8 19 0x958918cb1764c840a6a18a938564ca932102518448ba1329d86926a8f91706291f4d42b4244c529c5a96546c5041744088b90a8d82151b146b583c9195841fc9909912324e659192b448c9684ca365444096e07d13245d1b04193265935164b10a895a13e29d450ad4e45193509196e2d54702f29c95a8f9562fc24ea38a88f248c8f82563ca82514a3935147246a490224e4c823eb99532469fa325882d64f9510ce23cb130656cb18931191621cc499561272c49c88b28c53848d272d458d2b33c48c9591f2f223648c792722553d0772562568b92312a2d405116a3694126c5b9321322a28b891a323c8b12ed11)
(br 98
(k 8 21 0x24609893d12351ca72724dd4d09ea469a9962dc9d89ea4e47c1565f91f11e29a14d4f53514d2fe2bc54a4648429a26c659522acb129c9da3614e10a2bc5f8b14d46109196e17e2c54d53c232588a91165849c858a9a16e9daba1531374ac9c94e49c8f94f1bc224468469021965356327229a4e456aa62b2a3832cb15c4b50771162a42942bca68a95645649182053727eb29620852c53546c5e54b45c2b69c97f2d65842c5570ab9024dc989350d24549688b272484cb23e45d41)
(br 88
(k 8 21 0xa08a6a7e918a6a9e2469b8a68a64ecb724e1f414d48c1ac48c7346caf89eaa65b891a6e28c28d3b2825a8a285ba5a2b2a69412642a44c9660a92651f0b72b455cbb25645c678a389f837aa20ad9329f94f0f2a3a4e1468b96313f22ea08939474d44fc9193546c4fc2dcb526a9e828d232ec2eca293d26a49c5a95113d26a5184c9412ba544bf09946c2ecad47c33d2b4442229582a43fa562568a94951c909190a916a1522d523048d59222a39212de4c9192ca9f8afa5a2329a8232bfa469d84f56b16a9b89e9212c24b49d94926e5ecb89351f40de9d89d93516e9e93f0a98b713a3f88351c2549909927c4f49685aabaa8a3613548c4d4b726e2cd410a305985f0e62dc2447f126a39320a695227c27932b593549ccb)
(k 7 13 0x29d5928e8f893867a566582ed1d2b410e6593d2ae2b44ca822fc23a918992725b84e88e94e8d818328d2733c5b89184aa3e2dcbb09593f22ea891b246132bcab222eb38468cb11b2dc67a7a2fd110870b790e48c519762a2678bf0bf4f54d)))))
(br 136
(br 139
(br 102
(k 8 19 0x12a53923304099464a711a1fd3309a9825189b07f09b14ea884f8ae94547ca6925464215272b49482b45ac5586b2364bd3309b28c65c635240469987f2824849194e13e95895a9e14653c99ab60be10210226c3f91ea4840ab613e95a522d62ac9a8a313602b5aca7093146ada3e5889488d133136214469625a827c1cc8f093a464d84f95128cb10da22c3884d8913243b85193213549c951250fe182ad8950e21825389b2845d428c3889f5449f8a72d426c5a899a4e46449956678285291512b6929351352c64fc53d532544d52b09b48c1dd2112b4ccbb)
(k 8 22 0x26c2d4a492a6789314e2643f95f0d52ec9a9191521351191f4464a49465888b04a949354ac8a12325d8292518d52c4af87a0fa268c99525445aaba1761766aada1422943d8a326a12a548d523448428cb51b40ea28449d752c4ac84d0da1dc2c4358a32ecb3a9a27e242142544b12b28f8af06f2d4429660a90952b25885515e5d8793061625192f2b413327e9a89f8a4a6628d192362e8a90a7a3e266b795b1760fe47d3f1335344fc9999e2de8d8fa29a4cd270795441e42ba4ac3c94e33d331892ec5151f146146978b392f1f46d11f11f1464988903f926b392f09f1462ccb10a90fe28cbb13349cad30424619e9391b60c9593527e10629e514a30a533ca9a5e16633ca8aea2ce152978549352549317d1462fa9793507d2bd290cf4cc175134b3a9a13e3e853cb3234174b692a146569620a916325ea29462c49585455b246a08a8a6a25e9993f47cc9))
(br 149
(br 74
(br 57
(k 6 13 0x1826a94e32c4d86a9662da948234bb2d42a4c906a8bb1823a96d10e5883a88111a3244f8a116a66833447cbb4cc2a42a55d0f2266649291f44cc9e88523a4a48f9152d424c8b0bb4946313324247499)
(k 8 19 0x4a410e4f929057c6b2529989b55c07f4cc9294f16a5d8ce07f27c9fa364bc3d8660710589965487f0f626c331d424e1169a87f0ccb186b1364bc4787b33c494578b13762ec2a24f46769c4585d8b124a658608fa12562c5688b1ec304548af24a478548b111e5392629e27e494a78cb0b52ecaba46a1855cbb11f1574fc870b150c27c6aa52136339662f223e90899a52494939321522cc1f459a9e2ba578ae8a90f25d89f94f30426aae8c22b4574649163342c42b4d50ee2ccab83090e33c4f8158d616637869cbb24c1266091e46c2a48b4cc2bca88a1196334568b3079304649154940ad47c3d9763243589f11f33c50c6f10a12e1acb10b11764d858a4e196324a92d45b42ed2515d4749392126463))
(br 89
(k 7 13 0x2a4bb14213f27a999470931e48f8439766084a449a7a648538bb2d41842ec7d08709124c5499626425c6f16d21457c5494f119264c116d19269cc8a3e1960faab9152a2234a705d0c12b45387d1361924893e5885889114e4744486d14a2846983695221521)
(br 84
(k 7 17 0x27a47c9799253c448a708729e5d84993d23e1510865395923e2665d89921c55c9fb4613e29d5d0a713c9794f3042924396a16a19626d4d0732143041fc8a98f0bb5d45d53f24e65832c6356c428fa31a13627e29a999963555d10a1965a857a9e1e826ac482c83a65885234b109f8d532d21)
(k 8 20 0x10a9e8ac83a9422bc21ca508723e494ad0a75d4c10a732c29c33caf3545a82ce0c6658fa4896d0930c25693d12e2365789396a5883a86592333214e5746111b24e26c8c8fa264b10f611a5a83d99e11e2b43b9251421a62b4508991260c24787b07b1fca73042a246c11d332c4928990b13243da521a64cd1f3341a69789f2b229c47c34e498ce46c27ccb1924bc479293340d347cad22a29ca112733c9e89a95316a578978b529419e579aa12f27a6989f8a39a65388fa3214e1422947f26a58ccf0cf49c0cf17c9309a32c4c8c66091608f334449250912666584d94e1c49382ba4887f32c8d8af27c29ca114a34c36877116908bb))))
(br 141
(k 8 21 0x6081a47d2520fa47c3792725223232ca986689fa32a494d0c110a1fc55a7a0c6b6a662aa4c8ad27cb11160b127c9491225219a26a2c4831562b4658b716a27e116608950fa2ac334b116a1c47306d04c982668ad1566993e5391515d0af04fa6614c2644d9294fcbf11a28cb111234c1194fc8716247ca70a31165b81472055d1f44589913329c468b732c524ad05894e14e459aa16245427cb387f4ccc912927e2b659d3313357553058a3e5342c42d64197e34c4584295632d330b14a410e28d6725251c4691f13e2bc10628c7d2c4a74d42922fc5b83e94d27e6588d2c48f8a72d4a914727a5745287d1322bc998bf23e2520fa668a1a661964c8998992fc29cb72c521)
(br 143
(k 8 17 0x2b45482b4b10b52a43542d4a94f421caa9761f89e8f60f649c9512914c3385da860f61432d499858b06549252fc34c58c9985f0e607e4d88d5ac2322b56b05c9499a27a5648c8bf14165469810eb8ad62985888eaea2fc6993d32adc869b0618c5649ea86286949662a21769f89f8d38a3644b1060952978608519522a25897e14e0bf2a4b12043245449f96227a608bf2cc29c6499a16328c0c42e6c8933304599632a24f56b27d3513512f2a4598ab17e19e5a85f8979522d45686693e2ccc922c2ec4f4d50b114609958c5392a6689f1161aa1624d9662ba5282fd3d2a521)
(k 8 18 0x13258858a66316b587b08d2dc224ad464b2865a8e16e9e867af60b160c1d458a7e29a4fd65286162524b69472ae5c45b5332a694829d3f16a27e9994713353d3d0b54541629fa5e27a519520cf2529f8999764547708a850d3f1432d53d16d4cca9254266ae828eb196e4fccd1a62844fd430504b12dc53cbb19e4fc69a7a1761f4af14a27e16e12a9e83a952c184a93d4a41bccf2666aa4214f25e19aa493517e949210cd066529266635492da234a905fd4f16a948ad26a5053f0cd08d2a55105aa7e5049986693f4d4810a194d51c51d4f1415442fd331914d4b31752a254c56860a6a26ab692a2524cd212c45ac3d86482d65197e17e6499a2941f4a696219297a6a50c2665f8b14845a99e0a68588fa548ad524bd94124a554324524b12ccb896b45527)))))
(br 147
(k 8 24 0x5342c208f5245ba9e2d4b599646cb124a15a2a45f8b11460b553445859a4a6596b0b52dc4951b3249780f26592f2365498a0a58b5282534559469282aa25a3a946649931562a4628629264cd2f16615a58826d51096992a494d0a348c55a368b862a4236c14a51d1b09f05189f46c478752a4c90a312322e9794d2665a85188b1562545089d0692d440a4a08f46cb8941314274b33451509283252528c628b1152474b087b15ab88db2568f852490a2a4ac8ba324fca9935)
(br 142
(k 7 26 0xa18ae99222c538ab25e2142a52307f12f05497b28c544952b213129a29a9b9464ccad0891524cc57a5e8b95712f0a3254d117e648689a61466d9211668a89907f32c678bb16e01c48f91b28d512da11726d5f29a19e46c8d152192568478cf32d1516e50c9f96a35460919)
(br 154
(k 3 5 0x8f8c924a29e5b919)
(br 138
(br 100
(k 8 19 0x9993d46ca916a4942141ec4795716256892a464a423c2bd2516a9789992f46c1265689f11e3144d8b107914f4cc4a8b52a453cb30b533ccb4aca0897a3e0ad2246789310657424c9b1512c4234af05316722c5a92f05685928c58af6a684f95109685294b2d6a881fd8326ca315e48cad14b2a25a8b34944bc15e40826c38a5e5686313e1fca357c24c4187326626c1261163f8af0751e4ad162a695212326c4bcaf314106a68ad17b26c58c418574ca95a5649489ba9a5f456c3fa5a51aa215e22cc546d170d324602ea5e45caf12e2544f8b51522fc8f0b52461fc5494618a11e548bf1b40a94f4969468f83152355c26c3f83d93d31413e59caf34c254479522762fc5a8a6aa22ba48c9892f624699468d9a20a347cdb)
(k 8 22 0x5a83893a0e2528948f20c54bc5d91b0af96d2d416a45a9a2745d83c94a9586793e2cc6d91a23632c4f8b716648489055897916628bb06291e958a324a254598b72425089785352f13a528bf1462145b88d196549650ea1334a408f4a4c546c23525046a4a46ca30b52dcb288520408b9024798a4946d8b3196a088d8a68d22a415262a5e2825e48d9020812d462897a361d45f8b34a4d10b708126629214a48c791128b8a917e628752b413b2523e83e83154d48c999962465191711a1244295205a91a26c8c81f56303ea9e2d4aea4624c99952658ad4ac17e54a4211b15a4f4ab8a9314484cf12928c810a79965984bd232825b8234b736cb1))
(k 5 19 0x14124a4a4a38912cc548a715d4e43d84c97e8f92f16223c484469372ec13a4c96e2429985b8a72662fd19))))))))))
(br 102
(br 141
(br 93
(br 96
(k 8 20 0x1cc4e84889589d0a14649390b1554249911105ba12909331d49d885a2e0e623242d1107318c4c90e10b2645b8264734454d22c1c42444c89d13316e8490b22cd5091850a2249c859092643a93b29a0528b88590e09b877144490b20e4148a11ba4b41cc892b29a84489aa5a10ea48a4a22424288793549506f13a5889a88a82751948c93899a3e50ca89352629f89fa4223eb780ea9aa7e48c48c9aa665bd0912145c13c4655321285822c7d1122544c49913145c0fa9989992a0a24ca1257899816e908d342412e57a3263cbf91f51c54d4d12148c9d899a2e514ab86d122378a984d5592ca5149c88caa650ca6a6623e98884a7a0d34cd2313156c1c51715313329a848a996527a52cc7a722a6b891742c4252143cbd)
(br 88
(k 8 18 0x10921a22a4351929221a28c9995728a5253510d4ac4544d422a9f9074243790f08d224772462bd170b705aa1a4548f88ba1e3b8989322c89d898a1a21e8b9071ba48d2113f4a448c25d09112246838711094346a45d10927a5243894519c9a9152a20731444688703b25c4348911f0af42d07122988a381bc4ba8e45c991094d4a8a420572644240ed3122a15c8393627443d210848ee1470fc9b4fc0992253f21ccb13308d42448d1711f1592468483395ea188ba6a5449391906745432c4b8de13285a5213242c22492a6245c485491174a40610f231906106998838fa12e26c89424d52f425d11)
(br 132
(k 8 17 0x1170bd4fc5453326a4343545689e12a0ee9894617c42c94a3e2bc14345c4f53521a98a1e02f52928ece85e96e2e8b512a4d442a4226622e3885b8ed11910c2e83b45e96a1ec8b0b527e4a8ab4c42d50d15d25211a4a94628e16a8393105ba8e4cd2304f4b55b5170951da51c928ab50c136b6aaa28e07d2f45195323e5b53f4652113f09545d11264354224bd0ed17a544b505ea46878490bd584888f224213224642d0f31a1325a8a9a660f648c37b5a27e8397a17a45c2f87b2541ec7711717a5582548a9532ad1105d2522f53509714617a2d451a621ecbc9153b41464cc9533222419cbd234a1)
(br 68
(k 5 14 0x1321332650f2f4a88bca4221a4594d2524d44352b0ee24519)
(br 80
(k 7 17 0x730ab093932061235171221e4952324d511095932465310255171328890715a949390ed01b4af0ab4544b85f0994fc488b51330a24a44649947c58c7b4ac564558992a68b8834448b02c29fa221744a4ac98a34c879324d4378ed2329089192b09e1bc9083da1e45c0963d95323e48c9aa1622a3b48b86f4a4bd)
(k 8 24 0x29a15e43ca191723212a1271b4a1af221ecc8350862862f93923212aa4a6222e3d8b98b718a34c32ac0a8645c9ca7e15e4b9234442668ca1641c0578b55bc5fa624fc4b88306d27e1bc5f85148c42c318731064583cafa24e518458a3a468ca2213d254878a32cab08d543422e22c1d4918ab0da26a4a8b70ab2344fc4aa56a4821c7915647c5aa1a09fa1a4593207347c544268c54349190f4e46e88f84fc8f8da2ac26498916868868f623ea68971ba48d1944454ced2445745a82653f12e5646e92a1326a8a391122c3b8ed26a9089989d1313b442d232f42e615e998a704cae64a8a18a2a425a84cb0e2329a8468ee2920b21324d9352542557d0ee8ba222f529))))))
(br 105
(br 133
(br 104
(k 8 26 0xab11116e564428a91425a86f06d29c9684caba16c8693507724426a9caf6132448c147c3d8830444c1264246889350e65b8770f62625584c97a8781ecab0991bc3048317abf8bd89118243c3d88317c2249984f48fa124a4751223142226095203d222608992524cca71561220831d4a89591324a44247b55c55c892dc4a45e8538a25a93e07b27c1ac3d93216e2668389f0f69484f09297abd84f46b18a2d450a224341124f85b29a4c42ad072669a84a488932214408bd18caf)
(k 8 19 0x9128a54c5a97b0530fa274988999191d49f1562a607354c891524a48c95e24a08d16e418cb11f29c5588754c12a648a715621c630424a92323a4888838c21acaf24a21c53af612eb385483ea3e3b84b8c128a2448c8e918a07513956c439826a49194e15b4246091227a32d331331193049d1094c414e94a4a4f82846093142432d3324a0fa8f89d2f53504887d0b393e47c4b94e88888ab222425c47ca70892bcc90b53a45ea1a1192dc11921c5b8af2a4bb87710253498a6a2ac2e29a9312550f))
(br 118
(k 7 20 0x8a9554e4b095926a119454c49422a4bd2620612f5291321426484694610f2bca71962d42652105096a102448455290895344a8852bc26ccb05097a4b82042f5312246592116a3249f06d02ba625085108f1c43a8534af4a4ac8a68a15dc53420ab648426223cb54bc99089131534408a68990d65a93528c29a57857a7a5649c93525e53829cb091e25c5ad1524256c51952848c5)
(br 98
(k 8 20 0x1420cb4d42662646593509956d071061a43a8a74a4264c12a48c81d52143c04793f0a64cc2847129c3390e1f426c0a75158709fa66ba96b4644652b2424c82ac5087d4cc329025484c8454a691e0911449b07129ca9081284b54444682744a48d1324c49d92f2ac23423cab04694e4b89b0fa0c225ca108d214234348852d411e5a897204106509820d25481eca12bd1101dc5f11e2743d9564453508125214e5089d454d108d15a1ec23c5585494e2b4428539422522041b46908f2a4b51950cb2a46108116a3e80b51ec3b12e2a4694a74fc29c5aa564849902901c8f62acb510a164548548a7264d144403d8d2508750369522885390e07b0dc51d2111e244a4932888549024ecc105384fd755443e853a8e47c5d49593f4cd1126a484aea324f814e4385a9522ad111113450d)
(br 83
(br 134
(k 5 13 0x97444a921227a23e23c4b9312a49d8950634541b41b471222b889e91127cc9156156454d1)
(br 104
(k 8 22 0x9e94713d12f0a68da0da268554f409b26e9e8f2578998a69372bc512641374f49901358d26523152a381821b4991e4328ea47c1b43296e1231b48d44409b48c20c136ca97d4f5112649d8be9531bc3482653d1d48f88891a8782461e90f27e4ec8f92d2dc3049f2b20e42283a8a21742125b8d213e888af4d426248c4496e28433e4689f4442dc9925a948979312ac11e8880a94c5290d22ac9f8794444287108891e17c9592313e47c9fa9a11e4491a5a8608888752dd15)
(br 84
(br 136
(k 8 19 0x2ce9e864a32144464750af23443cb707129a0fa19260a7a1953244d12321230859d451d42de27a9c99f2ae2cebaa66318ba860a12a383a85a9392eab2b46182a885356f4a5491472b65349c8a4aa24c40994cc43a922dca6951232b385b961079304509314f421d5357454d1f04c46d5244d4c127c30421ca116a25d211570988ad0be4d49f18226ac3b3e25c1822794730e8f89895e13626698a1e958b791f25e18c5bc5249f25e47d3328a28d151b330651cae94d15b4a48a8c18aeb668f8a38aea3e5bd19091b7227cb28cb04cac25152929a99824529065a66b2851a2a0761f4488876cca6b4616e21c4f87354414d12c872d40a4a3851ac215c39ad613e086398b085f25c584831610b45848704caea1f4388875dd950a3196264244b515a4d85b8c913e21c0fa2dcc94f42b5294d53f)
(k 7 21 0x4c48c84f49f86f4ccc943ca883ca8e484958305091962bc99810ea48952aa20cc112e4fc4c53d075464c905127c28c3aab60ea27c6903aa9a2b551050992a3a6a1320c92462dd352628492b23426490895ab227c4684c5353251f03089998227e51c710c148c4e4a114b4bc2769fa6208d5352b325150b0a924d4425312562125089113248529))
(k 7 17 0x4a407a849592c2544508712625d4c91325249f8478488488648e69f89f8d22b63c81cc6d2645d5230ad4551111228407611e3529f8128892314d0f49d9821229a8568ab15b304d4a124f83048493f23e27a98a6a8783a89913e44521))))
(k 8 20 0x4dc2ac408af4cc868b897a0a9292998bd12a608949452925343c87d1521822dd113442348489b3240c94fc86952518424b70a916a5e89aa1e20e1325e93616e8688390d3243249a93e16a1462a4b713612a28c478a9266234af0b72442bca115a09c8ce2626585d1395c43d97a28c65c13e418a1ace1024a9a25b8be8578be9a827ca912a5692142415a5a99208f9a24fc4789b41c658c9084a424c4b51422b44f932465290b50e92922848d04f8b515e999291425e860ad60a493e9984789713e14d2b3244cc7d0bd13916a40a120c911f4ec7496a5450d04d83891e16a5b8972665e8a313e68a2a4481154e445549252264bd12d564469a24d443c5c4879a2608e911f26a90868899a6a4541332bc559a223e4c8cb2a22b45b88d122284b2a8e039932548910970f62ac5488f34461d254a42424e4658b72f44b49930507094a668c89c9354349d)))))
(br 101
(br 96
(br 88
(k 8 21 0x6f09650ca905e8224a929c88a420f223c4906e2144e8911cc23c2f227a8491723c23c7310950c1bc21e1984b29a5ec9591e999521ac5689d1222145b0a8a2e0888fa42430ade2640f95249c1cc4f1dc05718ca92a61bc8306317a2165390e27a0a91f4848850f222e2286116c8108baa211720441a6a1029391909a91214c3083283d29c3e83e857117114418610a6a7a8491e0ae4c9525184d45494d24654c85a122f4cf92b2925440f22da2214d46416d550f24b409045d9f135119444a88c50c6b78a728e4544d50b16c3c87a1069f841a4e63c9f)
(k 7 15 0xa314e2aa4b48391927c29c1d42324894e12e5693e254518548750fa254488a324e8a90b4442a4194c5216ac856c314a91162164e93e23c5190224e0c50c24c48c90f564538a312d13a4853d0ea27a315112a48593224a2129982aa6a50c5b40e69f92f4549aa320ca1528aa2e54422e4d5912fa194aaa7a1515254714713a48c9aa0e1191324b8219232b618ca743c12326a2d93e45ca987342cbd))
(br 88
(br 81
(k 7 18 0x8a9350998834fca99491194d49f091a6612f2524d48909fa464a515424a905544bd3d2244dd154244f5a111526aa885a854a2a9889908a9512de4fc97aaa4b4468c78774a49aa928b84d49884cd092a48c91287899822e38a7e0e29191243d21048d170a94bc9d9314550d034847a465484549f95211e4f92724250c652324343b90f4442a448d0915b45c0ca54a7e2662ac1ea6a2d44d88d41c29cdd)
(br 45
(k 8 18 0x58d191434f4c192b29245c2129aa1e64c4d48c92b5dc9688ba524844244f456d0b0144636849a949424869110a717c43cab89111e41ac626a3b42d5170b5445434c44d42162249f1b323c42d0f4c427d5b1562ba21e8ba2225e2b69a8ed28e4ac8c921145330868834bc4949f088854a8ea485e86a4988bba6e4b4b29292aab78a72a5171112324a52b1114bd3307690929251c88ac631a2a21623c22e479675fc3584d88b9528784090e21e418ab86253318a42c31a1e0f22a52f29c51cb396e11942c848bfa2a44428a29d7f26e60d1724a3129982a48ca6645c858ed67c9f48c4a4dd)
(k 8 23 0x22211e259521dc4186b020c7717cab16e25e22445c5f11e45422e8488f26a4644884bc990752444685a91225e2885aa164cd3117f2aa11711218c6f2ae13d6f06315697898a1a4ad1506294321698845c95a621bc9a89894e1448ca668795210609994e448224a72662f82f0f21212222f93111218a8782f24410c3f13a1dc0fc9b11a548874fc11910cbe841a8e8a837915224332455092964a48b9315348585342591242d0f0a994e26a278834fcbd11727e1dc87a0e16a6e8e625e13c5585f011a2f9569889b43c4388f02dc7310d3f2b6222918dd2042868792922a65c1172a56f0178b9886b7a2a1ac45c358ed48c2f8dd23c43d0b08356c42c1bc23c379212244ecab8834556f0a948c48d5b0a941c9f88589a90b4249091118a878858ee4d83b83987d216234379092a48686b15a2744d96e3389f)))
(br 84
(br 98
(k 6 17 0x1074cc9f88b16a23c539154a48784b89f0970218ca25c1444bade4f8b54cc53a2213e11245a3201224b88111618d3f25e5a8a70a4a668c91744485894a0e0531c52304ba221cc8c90743c99)
(k 8 19 0x8788493e26427c4da2e09aa624a48b97b42c095a7240a522164696a102a384c50709f17a8593f25e43d330e21172f4912240bd354858408b721656961132948c217d4251101c498a6a07527cbd42c888990c28c85ba421514242f498a5244427c68d172122f4ab0752dc4a49896a2524cc8c91118445d0b45451425c8a93f08b16f16c9f11e9990f043484a9816e4589b4fc16d151cc4cc3088795620e2ac16c9722a849062161f44646108f2dc4ca464e827c27c8b21e25cad13254c3984a43a9112e648c6313211e8784c5291125346e947129454858e65b89191126643c4449723246837855c9f48c48c9727e2464850f13b22c12c4c53325251c8a90b1cc13f1cc1444f2528490b54c0c248491a1242c8c92918cbd0ad28ca7))
(k 8 22 0x8885a862a7a869171171114fc9790f12a998b093a21a858ed08b822cb53145682dc628ab4349984593e45c4ac24a2a0f24a94e21a85a223547689d24413209129d17053916958791731168a8288dd25485a229489890f2f42d46e85b9071461165a93213a5e8ed4842d41234349925645c5689b15627c3689891713e2445111a628751464088590f2240e6538bd26617a27caaa164642ae5b9213b4534a992f2165a84b94613620e5b91529a25c5184c8b50b54c4ed26a0e64e83a94e2b44ccd50aa90229c4c85124225c9893e12e26c3c9190a20a24f83793526642ca70b5102464b7087a3255c5445396a4cc4cd7d08b2644a84092e1e41044b8610a21b4c693e9884c933484bd2244c45390d2ad09))))
(br 81
(br 118
(k 7 13 0x555292dcac8b113213222a4d4b146429a4cd152865149e8a6a524e4a90991529088aa2e2464bca69512725a816ab88e20b52640a42e91a9889f8d2584a88389152a4194aa8991842249c92926a5544c90214313f29caf1151848f84313a2a4a10a90874bc409210874d425d7114d2644f4908a6a62265172c509)
(br 88
(br 104
(k 8 21 0x28609920c9f2fe31e4a48f13d4bc86829d3543c2ea54c2bc27d29266a68ac897a9ac1810694a9a91a12094a12adae224227a98a76264234ce92d2424c4ba8993125342e9231092424b498ab229a9e92945c4c494a3e2620a745c989714d4bb93f14356c8fa1e4489a898ab24cc4c5492a24a431ebb89aa5e2529193f13e215090a4a6247ca5a9a13623c508a70ca2144a51f0a920c3880c854a6299899444970a905d05aa9a91a924bc5248113708145c9992527a544ca85d25e84841812ca9224b70b5ae212f534b70ba155535232c2be88ba6209752410ca914d1064c4651428880a5490b727e418a90a929c2dd254a51509188d24a50c4b409c455455916e0aca665b4ab08d1428ba6a21e2bc990a8a6a4b49297f4ec4b4928aba6ab8892a3e16e8a80782a29291a11a5bca923c306278a94fc0ca4f8832dc2244792518c56d7f03b24a20caf0b71124d51f4a507)
(br 84
(br 143
(k 6 17 0xad84894e20d1121e2f626d6b4fc9793b10f4d44d49f9752664bc9d9120894c4ad9090d44fc9da1a1924249aa0e10f4d48893f304222b590925e8a8dd)
(br 153
(k 8 22 0x22e18945c9488ba9a8a9552da50ca981c51741c4a5352ba4791908391e45c9b9314856f0b3811568c632d6b7a9254c8f55c1f89a86252311ea492d09d9828c8dd22a5552f11708317b5d51514957459d53149106849070832de9a92127c29c3b89891113c8c95504f4244248887e1110ca3b88701b0655ec8311215c388a708301b25c32439a0e3744489e17524288829d1130444955276182225090fd7d0830839064f8dd0ae0732da18c9f07e1c43b14e2283743b1065ccad93d2aa9782eabda9207666d112c24c494820cc94651512911145411a88a9a25e15c1f5a90e28488ca7625a7e0b56249889aa224fc29229d354245251928632e41807ab63750f)
(k 8 19 0x27e43c106878c4ab6988c90b8a428389a90756448424253a1aa488785b93529cac9491926088b89f11714e6089711a2651108102929a21e46a6a0c16252f12f5d44c8ba89911a2422ba22848dd12713213f4455b07707d10cb504f15cb78b690923c097444b6a7e5392f07314e2d4dd08391e5bc4244f04f444ad8b793e4bd174a40278b52babea7e23c30a760d50b55249493d29a1128c9372426252f13f1922353542426a8488145c4d411e38a2e14d23c5b96a83823ca729a28684a222226085a9baa8813b4fcb18b8a5e48d6b29c8885a8648aa3049885aa221d5491494a41128c9832b610c869291f456c0862224d81b4fc178a4ab6c189794e14e4bd710b9a7e444cb856ccea7e4458359c5583893f43429c8f2528483b80fa539315bc14e3287d0451315bcb51c48f17556c29c3f09b14e9f89f45d15)))
(k 8 18 0x8a81c42682704d0611c45d15922a49ca1a4a4783f0aa89e9f82254343d1705d4644651113f20e56c8895322a5b82245ba9220c222998e25744d897898aa211e4bc9ba6a48c20d2942427a84a1e37437525026c5d4544552306b22499808647a2a21244a5e18248d1116d09aade50d491354cd070d0a5e4543f03589e0e2448c125e22a4da7e004626d0916c4788a8d62b87d0359434253322488835a0e578449430e20ceada1e8b83245ba624848887d0a8821a4e8b89725e4d418c42a7a47d094348111712715b67cc791f42445d1124a26a3253f2422220992468891724e2683e84d4d424ea486503e94915614ab68484c891a121928387624e928c626a2d48487d1125b84d4baa6648519020c3296e2d49983924e45d3f0b718d150a8a6a0ee888b712148c8c9154349f)))
(br 78
(k 7 21 0x21a8c830417e6888918237443a669a8e9142408212225332322dd35234b8821245c87a6a3748111a43474aca2123a89994e04f8872929a884a4e374811351a45b86891a1d53d22a015555204af1320244344812fc5589b09d0706a1ec4491514229c8d1552b4908aa96e3a48ca520c1246255092a22429e87b22e4a4d5)
(br 83
(br 104
(k 5 14 0x4bc9182e86b4a50921e22247c0d25491f2de4b52921a27e4c84f49943cb712f07e3d88898211a9a8af)
(k 8 21 0x4584884bc8f9112dc1b4ad27a8688696a234c924213545cc11091823545a8c92844849e9321312229a92104490d1ba1c48a99210f4d4c12dc2dc4d4c1136184448b5424244a89210b7444691421824544d4879923d82dcc9264112578b513122e444c92349508692f10d4d51f03188f43c8498211713260a2212f23e6a88f1165649aa660d547c3550927a0fa88888aa24388f8d512e12e8895a45416e8a911212948949092224682469490e04321d112d44f4312a4a2214d43c479650aea229ea6a21e2fe9aa1225e1354246250f4f55b09aaaa4c4a49392320e687a7e25e4d49989b8b9a7a88aa214d22225d3513226a9da3e0da27a4ba1a37426e4c4555231494ec9985ed3b2dc48da54fc2461f9175fc5456f32e62455cb791e27e97853426d3b2669f897ae223d1917b2328f848a1a8a84384d5110ca1d48b91f22a2329fade2924d5550754ed29324a9))
(k 8 20 0x30445c49c848a92ca97a6222ebd8a6a7e2ca535511094647482bd2321a0bf45ca95245248488494945c6132424e648e90bf13e2de9f95219224e459095251105688d0a932457a2e9484682f65f8972122229f99227cb69191560913248d16122245d292a5330990992dc5684dc7d10d22c748d14d44d42bc8485e499134d109f2124844b4992544881f89695e8b8e914220e2d4a91272b46e9194a44fca491711f2b4869aa0c141c578b721e2d48c88b21a64824e3044389e23c4d8b532449caf13f5ecb686493e15e8c8b709513e0af45cc92342b44a4b71825484089f3446544c56b12745d0d45489)))))
(br 85
(br 88
(br 110
(k 2 2 0x1cc99)
(br 131
(k 8 18 0x266494354a38a192e42c9f0c507c484a496f05a80e3988310c1dca4b3e10628ea9afe0dc1522f43989f4cc45c7110a24227c869325ac9285e96a26a16a3883e840a425490d09a9065ea1213a20c1c43199523c54c1c93208f4d46290b1745cd7f34445ca492912920c20d0b24a4f4bfa62578a98908e22424d5432b64cc9288347c3448493143c2a61ac4349aa3e3988f04788b8d10ee2688f8e209b23c26d1f1ac2faa62a68592b14c2bc1c51f24a3182bd3507e17cad90b27624a8f87720c54c8f92b29256c628d143c67)
(k 8 18 0xba48427c8556421535042a6a848ad01a2478c6578770632d44389108791e3545b04f08c3549787115e298478d113227c830868d12424186b19c21a216689191112a49907927c6a9351022447317c25e42d5910908527d3509f16a1c443a2217a8788110f23c09f4cc5f16c4310b14912b5349aa2243426438ab60e2484a4a1222268844439935344a705384c51114e2f48492121a2224255b0d12056318d73068ade5fc908bfa1e47c928ab92129284821ab642d430aba121321021c50924a04e538c6bb84443455b0af152a6a92152ae91f0a928687868a6a21e95898a4211e5e84947727c445192169992e1450b61a20b625e8889895e5146323e3889158c2842a42bd4917a0c52bc488a945c2bd2b1592568c91e47d330256b1a2247c7119c22e9995a04915e2448f20d15)))
(br 98
(k 8 19 0x2422425244195323217c9f21e16a1ed1720e08126a04fb62256bc9160d2998812622664c5171b5110888714ad1520e43c0bfa6a2fa0e4a48c88321e20e8b8a7484a111916a868958f2056d1f26a1f48122a484a6826c454b528e4096126a5348f06516a288458ea8882d5110909490b28890b25c99099a6a1d50708f1320ca8888b933117264a48be11123c17047a6641a52111265192a41292dc4c49926a8588f12e2160674a5532661324cd6d16d5344a55b0abaa64cc234714d44d490a8610f2644b89d10226a0e28a4d50d0731064cd1504c4814e4102508921d44c451052164348710a106923c5a84588d1c42887553412497029c7b28625c8787118c4188d266ad8a682892e23ca90510f6063234972422a499444d1)
(k 8 19 0x8b09116e2aa1e4bd344999190689172928888121246446929063256234488732dca90a93a42e647c8788b95e688264d121e3184c92926a2f42f49120c45c5f8b513e4d4428ad12e2f448a6610f2344c8878f625d090994642668b91f3a416e8484d4a94444649922e26a12a2dd2903da524684f89524421e5ba221e421e419330a6548488e207944444529264d109f1332625f9d23aa1616e0be922374630dd14c3988310a4251111a0d22dc16e8884a936488348e208f18c8d2d421e47818c7b0a24a97a1a2908869172420e66893213522c868bd464a709a8f61e48a88a91e5085484ba160662b53304650c2884b8860ad25c5f095a528a95308495e17a8a90f1aa264830e90af344730b71aa2124c89a88fa52508548948d526a27c45a121523e9170b71064ca422441332523988109610b25239a6a2f4af11a27c8f83989910b19cbf345071293749d)))
(br 77
(br 57
(br 172
(br 138
(k 7 16 0xb11d211e8c8ed2221422c422e368c9162c18e963424abd91714ecf85fc8c94b48c29c95ac66acc196f0d642c928ed55c216ab8715cc45c889251d23b54508f0a21da848a914221a192389620892525e89f1422547b0a14444241c4c908f2c48fae63a4b5)
(br 131
(k 5 17 0x1210c19232520a21950922e2252109223e9883589f55c8796228e648aba1610f2c45b93a2525f8c5)
(k 8 23 0xde4c85b98a242444b10372748b89f89743c2650d0a721e4fc46884a8e1844e8f62121dc9e9da08c8da23cbd16215e2d8979534344fc768e92524b4b50a390654d210630de23497023d3d4247492113a324535291da8b8868c561429a1ed3d43c8906d21216e448a10992a4628449621528c836a228588884c91113f3144450d1112c42c4c91d29e8628a71212862fd092329488c9531a24dc15eb3806ab396d29c8ca7e4949c9372862fc2bcbd98713e55c6895524a2a6a19391552f65b45f9394fd7f4244693d0a723250d1115d1392426898731432a8693a05fa864fd092323152951c27c2dc5782dc3d27cd115205ab3e4fa1a85a4614e10f2bc43ca742c42d652ae21aa8885a5213f43d1f0d114e204508e90a74442a5290ee3682bd0b10b25a8785488646442d5123e4a48914d1112925a8132b2a22ab929314464ed15148531)))
(br 202
(br 131
(k 6 16 0x1122dc4c8bf12232445c27c21892ae21ac8f96548409f2657922e2d4b6925102225290a9192035a9220d2925a4248f93ea68225092869a9621624249c8418893251518a1174a50b)
(br 135
(k 6 16 0x88829cbd10b22e88a465e422291aca64c4458510b25c264c50a70e2a686893a2c4424a99632ae76862ade1351b51f)
(br 138
(k 7 14 0x2ce0dab193f2e617a91af60da4fc68a8e5842fe67d472564dc9f92922ea494b0891a22c658851d2323c224648f613f425730b144474aae0890891172c5630a71ecd111a3b4948688b144411e29d631521ac58992216424345111113241ed295cc7496a16e3a48c8548bf10227cc911a3b42d445cc9152464bd1620d11ec1ed29071444468b15cc91)
(k 8 20 0x2f5092244e417ebea1216c23e8494910b51cb51da12523c970b545c2c57b3444249909f0d147c9109711e54825ced3245ec48a3218a0e2314b706d2644b8c916288851c892a6112979352222e662888a8610917a6a92e15351c8891f18a8c8445831ec27444a2e9f8a38c50b542c4b84c8a6a3e8489d07b3b416a8591245d850891aa4bc2249912e4448b87b434212344a69352321226494e45c3553d0af1213142a53d0b514e4653f062a8e68917444314849174a414729c9fa124648b93d2242528493a2ae13e4e49484fa22cf83524f88d2ce68afe15e2f58f1351a237a163b523))))
(br 232
(br 145
(k 8 17 0x2fe20ecb9110b6890b06086889624a53d04497a1ac649110b70d6444b14542a45ac8a89fa5243cd130e574c509f24217a689192124442dd291111922dd1529c57488888a32274949151152d48389f9211aa4a45246129a2868890d11a8492514d09707b27d1116e14440899109234869a2a384e50f3b455ca39732d652c9b9110761472bd532ce21a0b8a6e51d7f0ba234345116c4be88520e35e5f4b727c4243c85bafa4450f16765c27cb390d4550b)
(br 185
(k 7 14 0x8c85ba522aa50ca491f1af4f446897b1664c23c9712f1ed090b72162c5110c5286464a88b8a6a0894f4b111145c514b69172324d5290bd16e25e3da1e26a25d1f4fc192538219621621b5110ba26e8f84d51f43c0f68898a2a28682d53713e5fca994313732e3690f42d31)
(k 8 23 0x9f827e55c949471975345357b424830f626e8591708323e86b0627ed9820ca69111da45c4fd290ed4bd8311159c2c46490b2222f4d99175ad1512904194d51cab98525e2229892109490617a3445aa2a9f88aa2e10686b06d1827e1b48f90b05ba6e4bc8f957454534971114848360c3d9b362c4d52b29622228e10c5390d11544423e19a9a22a1b56b20cb394b21e11945488a5242d931291571128494716f1454c44495742c4e84ea2e21607b4c53527e45c6291f43d431430ab943424b110912120d2922e1ac6290b41c1442a4c68c692f27e55ca391226abd897889485090a967c4884fd572f6485812da1214c4b699f1228c94509090b0a5a62ab88f17ecb8452924bca3853a7e3146d04ca8a1b4488c69212f68493f45c2c49f8ed14d47d0f0858831124ad310da47d0d131216888468c923e24a28e909171170b761d291490b54c4892c44a50b0bca52b68c541d53)))
(br 217
(br 152
(k 7 17 0x4894e10f2a4c90b7454908a112f25247c9e92121e132224a72f414e4884897a43d0b0a72ae2f429c5b2ba6348489ea422ae6886a92145c4444893227a87962252464848c90b648c909da0994445088111a13e224b716b4dc344539624d4c509498a5f84a4bd13742c4dd1f0bd29c42d1110f50c1bc838710a93245b88aa222869182249942cb10a4a22152b29373141b4424993b4b5)
(k 8 21 0x8ca5e8489aae62a6888c50c79534252912f23e51cb8965252c189e844a528b88888918aa185e8b70f647d0f11110d4fc8b884848509306588969a22244449ba1a23414e88a7a1626a84850924a212b888d2724f4bd51c17a588d127a4e845ca70862750f0b693d444c5029d5342416d5fd092869f8a1a2e4652904c9a204a93e5eaa643c2153509f4350b1632a676a4616e264355211472124d4485171355442d4ab9211491dd29123494b1094a124d51f2722a24a4c918a19285a0e11e4a411eb99922c42c56b16e0f6768b9a1611f5cca493722e8894716505aac29f84253f5548b92f1654dc65caaae627ea58604aa97a324525290bd23488aae918a48bfa6e52c22ea492b234ab94709ba2e4e4948bea5647d111111075c53d58d15))
(br 152
(k 8 18 0xd12ae5b8a11b4548b10bf124086c687709426e2551120e10a53837912434858ed2d442c29a444a49a25a9870b543431488aae49476885a2e0da4443b5574542c4aba0ecf858a4214e31458c58cd122e858a6a3e878625151153144a55127a47c8c84c8da1324f4a8a1a3b444517050a523148f86d41c2a46487b2221bd0b11f48429c4482dca748c344c510b47d0f6a426429cbd1152a410249507083144ae8d122a25c354a72c42dca882c49f42c42d232865a8bf085ad661c2684c906292bc82649f29cc510b3b545)
(k 8 16 0x4f906222b99430970a22d82a511089454748a11b42329b8b993555c8aa161514546890d05498a29c58a22112a18e92d431488a420c552c978a4a7e46485a1e22210c16e888da2324d4a192d2722865aa160b5434858f6216534890770a4a464ac8fa22434970388ab96e2d810c8f2d43d8448da3a5150c513a4a47691748412e888d12324850f58c29225216a648860de2b90b23eb18950b120c92a0e14e23e2a251d6b0a95751114d2c44e8ed0a7151445171230b165ca68c543c2045894d2524450b0c51292c5070b1252252a49191922d645d110b7306444830ed222b98e945545))))))
(br 87
(br 145
(k 8 18 0x16224a949072221622c627c9fa8a17a369574540a29490709f0b121a3182b5af45d150aba524542d8a922445c9d56c3065882f1422a44dc268ae6288310714516a3244fa2a24a12e888144408c611e1391513e20d0910941cae9621622420b658a1220c6891516a448888b5162574c551c04e4c50910954c8c804690a1221a2a53f099344468689194454706a9520f63250d0993446310921a224b122e051264648a90d15ed3d0630f64442648543c628568688f68a94e2b62429c9312327689e90f04e4a45891112a4244d4a91091312523b42ae6aa125e8b512a31843c88887a624a4ab93216c5a8b116e6885e83d9022d49f1311192e22655d4350b)
(k 8 18 0x6f1b44286b0b141c524538ed224a3aa60b1274324a386d112112688b129c17d51d094a458c5398a3b48308685e86f29c252a3a1216c830d61061991721e41d5b0c550c1532c48918a3b43d95b28e2745385e0212a4912494c18448850894a4a718a262768a6a995b0f62b828431422c538ed5153110929a4489394707555c7b0259164b9062aea1894a0e29a8791716a858c18e901294920c8696725629c76a8a08328ac196729668cc992b0dc1a2858a70d6ab842c74906b986890d2ce0cc958b62c62991716a8a8254750da0ea26857075184a9820c388ea0d62f50f4c445c688ad29a2881921c4d525c5e8388f60da0da8892127e12a2f4512640ae1b49912a22c41897344a707541c60c1d44457922eb18b50d68a811ea386894e1ac971322dc1e55308692e9f89290b15345c43c6b41c2226890924a45cb985116e41d152c4464548839622044698a10b1b44c50916325c8a87b3b463))
(br 45
(br 145
(k 8 20 0x2d4568c91020bd524848938d19251a2a48c65882c45745c344c50588d160c57462a8e88afe4795b05a96222a22e10e1d54910622e6a8ad2c4430b51a2628ed27c0dabf8de0bc27cab94720e59c27c8f13a3145b8ad22e35894894a224f49b9b722a4348b89729c4f488811a2f46892e538849112c5670d145444410912ea3a9220cb106f10955c2f51529c631da9782b620c56848ace51d9f0c614c9f05e1bc2b57f42c4948b82251756c3586294e10a8588b87511210a858c63b50f)
(br 161
(k 6 11 0xea444344144568a9315310c525c44425d0908592e8791713e5883788898a16e588bf18443c9d0b111e448ae887a1232507)
(k 8 19 0x8956c4b95542ca4827c0dac1ad613e47d6f086b06ada6229a1624f91229a4b9065dc42c3304496a274628a717a2c4344b718318c1125a8ce2225688f45427c430a941c4544546d08fa623068a9061623144791230642c9720ec990f0890ad4c4a48444838762f6878858ee22c5f8434512161522f48920e4f90613e1984185f9a24349591711e0cc568b54544341921d25e8b11063148922e12e3a46d56c5dd1117743c29d190c50b117a4b8c90a23b4444d11092922146a912a6815c5a8c92245881f9061064b82dcd122e29cc50b11124a54915518a2d4344b71b415ced4c45bc42555047ade18abea2e1622dc748a74b44441f49697d2125b9a20c94251923e22e76a2a19211284a0e31ac614e1068a8b515a2c42223548329a62ca4ac63141bc3a49f1b413e4196322420c9708b41c53)))
(br 51
(br 145
(k 6 15 0xad1628788f09d036a1e22483a162169488f10724e13a97887a162baa61620b13446491115d7b12f12f21a31a2a12a3585a890a1e464ed09e8ae3b42c476a1e8b93f)
(br 65
(k 6 19 0x49144b7022c9922a2448496e448224991743b48d0f64446a88703b48a96e489573244e84b844a621dc25cd122a2c62a5072c450825c83a3e4543683789912215c8916b4fc2189aa1e0b743d0b1313b4bd04c96e1b4bf)
(br 49
(k 8 17 0x16a1bb1bb1250b09924a524b115b31417a588c511123c8750ccf85aa5e15c21e0b712486a3e23c58912132308424ad90f2254908b96223e87a0e11241c5b84490920e22c225591928f884a5221e8591115c0792c5072221b45b8449923a836846a922248398a21e212a685aa162c4ed54c22acf86f042cbd07c5b92922a0bc42c178de44852483b3e45c42c6f2c41328798a23e1f88690922e45462b760588218e20b8bd5bc19238b764781d51513d15b47c8b9290b70b715c8fa2a43c890ada3e62a5e16e454479bb24214d424859152d4484b11211094652f3b563)
(k 7 16 0x1c4b5044a3e2529f8bf0a9194224610993142dc3b11e218858d60751a22187b11a354628ad16e4e8ed0a92224fc23cd121645cad9620d150c85892841c510d50e24486d1073151f143524768b684c8e22fc6292542c314588bd216494688ed10d5305a8448a88b541cb11074a44c4ed17e2b4524c554c10ca69072e6858ae0912c40ae4684797a20e588989da5a85890e358a60892d515))))
(br 75
(k 8 21 0x54809a8484494e14e589790b134422cc91dab1884a0e3182245089115242c3f0649aa3444894e0ed09fa4242c8fa126a9251a224229c68a2258843a1e41821c4792518c588318711224a95a1066284483188d14721e5887b18a3b5632d42245a84a44323e51d092321624ed0f10f3140e2162479522b44a90f2328889a8a942d43037eb38588a4a2a2f45250924a2423da8ebf8530d64786f05e1471922b4043524388c61bcb104d3147691e1ad8f2b629c1628885393a314444d122a3b429c45436ace84a5e2ce2ca318ed43c14e64929065274524b518a15a314448a71621783194707c3590f4fc1bc2f46342d23)
(k 8 18 0x2b45a88a81a8ed18a0d142c8682dcd14542d453a223a4264538a14646d0b72623b52718c3152105a9da4544f87517e2745158c9f862a0e05e8991150b5424b70b72444c44893e2846308f14c18d7b2ae06f2d4a90634856314e3148902f4a710e2992f18a27429c89044862a6214ea48a656c8393e2163780de8f92f16e4fc6d0378ad96e8f85ea1627ca486894e449071493143148f18c314bf54c3a46a8484489123b43691109922a22aab89142c1128aa7e5b89d17d41c224a103797a5486a8d11222a43892f10a5383691513a5f84f89931483))))))
(br 161
(k 1 0 0x0)
(br 133
(br 95
(k 7 18 0x1d44d45e90d20e15212954c13d7317a4944c81ba1a41892a2e26a2da8a0c513e298b715a2844e92213e2645b8a115e368b505cd170cc358b5083a6a4f88b8278d65bc508a620c324bd0dd17a5488893731428e252b393727c199a29991622e3d923)
(br 69
(br 87
(k 8 18 0x9474a8a2c62045b4d44d55d03754c0ba4f8da1025e83049f3441b4a295715309e2f62d860a8a5e8ca09a9823a4bd354324b88a717a869061322b68b8a98b7ae620c8385ed7328a939191b42f6b194516c232368538b6a38548ca9252f451cd10d143557036aa62a6358ed088aaea2835a8e106538c50dc630ad0e21f45096318a29c4496a2e61151954dc6289bade41c8bae62aeb19471b426a4955728a0daa390706d4dc8309e8b9b2a54c4f8da4446b0ab8b9a6e45c54d471b44b9075ec26ea691522e51c54c6b20e5a8e60c11734c49ea2e0c2304ca8d60c922e35aa668c41911083aa668851d553224b48c8609075cd350c12623a49e91157533)
(br 79
(k 8 22 0x732ae51dbb0a720e2dc568d64dc0be4c8218244a71acc11672b53310758c15a5b53329a17c53826698835a9a17d371375bc8b8971cc4cd1513158c1929a9192521a28a90d55c55d070730be8f89ba7609a9383989a94d26247ca7112a9ae60be29c464888489a20be9a982434568328d64946306082f8f62a4209071955b0a710d2b48a856a662441b43d9920d629c4497a41c2240a29a8c90652f413d1723e5382f49a94e2b444ada2644d4648be0892f44d1352043144d4b7a6641c3b0bd22e9298208529c5e86b29a41c7696a29858c60d7b16c1574d4b71d2265450891b441d330c12844c48a855c9b89d4d4c10d14cca70b9a8a60cb183056316c2242d9a228a41d0d01b9311421f54554c1943e8da26a575332f483)
(k 7 15 0x10220e9a88318a11f254a71731065b81632f68f8b69a85bd3524406e8de9a8c525d330b72d4a90a910747c4e8c504b8de5a8b195a67cbf85f14e8684c85490605ad3547d9f30e2d4ab94e4cd5305cc41932398a98278e6538418de17c999a213a0dc5a8a704f54c5ccb71225e917)))
(k 6 12 0x2244f4988ad93a578870c61d42bc9889b9823984dc731ac10d5758f25c454ad8c15bc21a4193110e2b4688b526a54d1f)))
(k 5 10 0x27e5495b0998d5132848a924e4e91125215227c5a8af2b222424e8b8b54a515)))))))))
(br 132
(br 113
(k 1 0 0x0)
(br 133
(br 104
(br 136
(k 7 16 0x508af16e03f96e408534b72a44c43589b06d29cb505f2c42840e6698a207327c65305530a79024cd7d1311029a80fd532625d430830a4a03f2623a86108d4945aae25646553914708b2bc939572668a88a9334f424c5796229a182939574d53705113709e96aa68da0b74c56907556c49d7b04a96e4e45aa2a5749a8538f62c4ab1570c996e5785b0e616e3f85cd2722c2bd8f0af4d448c548b51424d4d32ce4cd29)
(k 8 23 0x5585597a24c538bf0ea5644089a90a2bc9485484a555534057a9a2488b4a56910a1a615605a8a21c44496934c3faa624ebd891acea6815d274d42ad5712314d2ad4b21e4681a649c4987f0ae59c8d4a4308710fa214448af21e1245d0548e6152468548ae2a62349a95643c6904a5312348101dcd312a2bcab0c243c4588791221e2fa22caf0ee59c9b0fe0fe5386993e5e96e0ae49c8b82249f12a26e538af2f40a722cbd2742a45e8d2204ac9821231cc878850ca0e616e4992726620d3704f8932bd2913a2acb1))
(br 139
(k 7 16 0x6f2ed6b21e2accb0cb0c119699a6e14f1cc878998b59261532ec9997f1cc4dccb3041268795658c4dd430b13165f4a095316b264ad53454c2052726a4dce90ad1271762bc4c9690951969987b535290b11820a7196998998da2a63f94321e988be8ba12d4cca894f2865a5a11690e64b48794b63c4c45ad3329e2a69b837a868c92914d2621362ec89266204588a793333c2ec539829a84d8a7324d5)
(br 154
(br 94
(k 7 15 0xa993709b902354e90cb2ac092558e94f433e418b72741433544b9621d2508998c88a154c4f5371a6204c10a98d3304c94941825789b1423223048309f2dc304d309d0d543c59d3132c26c6590291826e60a9a43c99825cc12e234c4e8ab55c11660a8250c1aa5bcc14e4305250b104493a6093132c224a14640d52c5690cb0f43d93916e3243546110228529)
(k 8 22 0x14ea79a60d35bc919271062de319530c7a4e1bc3992313d570c90cb1bca68a74cc4ccb39370a754c3f16f0dabf855af609b55c278e914e464918fe17c15328636b1a3a42785b1a34cc458a706a9162245585592e56c26d2355c5c45586aa9a48c88af65784e97e54850ad212349ca1849c6d0af55c39aa629a2621029191925a9b89ba8e2e2939a625c4c42729190216e9289c91124a50cad2d232d2905398225240a6624a3044a4b888712e658cf2741b42d9331523a4ab27c1562c69898f1a314e34c63093156bd898933246398812ce1aa44455aa6548304568ea21c5592527467a1e09baae918d52de29a3a4608a69511026a8c94945c45c525246878b89252822849d0970a14c4ab0d50d54444089d156225330444574dc1264e8e91d4318b892320418cd514226255844a9a938a09672962ac54d374b419288852cc94c4448649024b455ca14a495))
(br 74
(k 7 22 0x19609714224a4f49d13d13116c24e5bd411fc4f52512555d370a1a4a5a4d50d543d5d2521821333049b9431021336f531312929750648feae82c64e982a09510c10d51da98a9a0f216a988a0a9a0735359721e544891af10f4953d0bb0fe1cc19c8b13348c3550f1a62f80a43b9123252954c8a97a1d2558a9)
(br 64
(k 6 19 0x48c631431dc9b9632965ec8f85b9a62824584586308b20c20d7b16356c32d2310f34c5ec7749d5d1251a6b39152f49992905483b89990632d3113a48c50832d2326c50c338cb56c2bc2bce91826797aa989f)
(br 84
(k 7 15 0x11502c5290d323e19693a62a98a6af6246b385855326250d1906a8730d321e8caa62ac4eb0a08c9aa3a460aa64a57d0c11624c42c5235d4182a9a7a454bd0918d31272462ac6aa6243c30469a32127305570b74f4bd2224b55d)
(br 69
(k 7 19 0x464264b70c116b534b294114d16a8f9270399254dc98839a3e2ca93aba2324cc8f9275f416a4c8a115329c54c9d15c0dc1cd330ae16d6104ea4e24a4dd195c42668c8a9a4a2343c899354bd0509470af5ac4dce92f43785e8f621c498298e927c2f48d15332442911119354650894a428e24a998a39aa52c325292f48a91125ab38ab)
(br 54
(k 5 13 0x29c6a9511922b42f4a1222ae92909390f09b2bc6581d49f34cbd15aa985b92613e25c5f8ad2523b8ab)
(br 34
(k 6 13 0x4d8ab932ae89717d3548793316a1825088d2f49484c44948f94d1cc265230cf4a42eca10a13040f2918c116e6a97a2ad53)
(br 24
(k 7 21 0x1422c9330ab90f13c6a89b2662d42d45885396e0fa29caf087976508cb8b526d531372521382642087510e2d42648d0ae3544cc6594ea98418870ae508878d51362ae50aba25c55d290ecbd12908934c4b93e1d25580e6a997616c3550f12e17643c4f84c9a6aeace1aa03e97a578871962b4418a71574a45aaa61331cc9f15631877)
(k 8 22 0x4c88914225c99943164574cb1371962862c69c93d2461235ec13c7f14e55c658509a607f2ec13cd363c4da6e2de3b83c8448ca4e4d51432722745094143d5d03b43ea6e09250aba23423248d5d24a2ba3b89b8cb5ec9d266b0843d2517650448d3113724658cab8d54646993322ab39291270fe19726c9393324620caf1430872d45ad33044a6248ccb0af1621dc4e89b35420ca10578834ccc10449362844c8b728657c7f2ec48c6a86709d304304b743c20c2845b8fe2bc439a6a9851cb11d25597a2ba49c8786aafa34cb78aeac22ba2c9852e21dc9997b0590a110f26c1ccaf0cb29c1369184d9326a97a0879365e8ee24d5305d2ac048c604d8cb4dcb19331330a250c246419272664b8af0e64e92916f03f96ea992934c284ab2f49f)))))))))))
(br 105
(br 145
(k 8 14 0xc911e15e29ea584992f08f584cb4cc2655b09b06b4cc9aa6e2f42f4a091108f17a6889b8ca2c2344812fa8a85b8bd1028f82f45790f09947c7326a17a328632ec1d4192408a9454a48a49752f498935176868908ada6a1761422ed3529609732c254bb48432c23d532a44d49f53c2b6a79a229e86883824ca10ad2253510715e688cb0cb11e13e4c9252f417a2789a95e5d89ba1ac7841d210fe16e689350b724c54c9097620e8685d8b3957222ad9530c62ae4f809d2526caf67c2ec8689f47d29)
(br 153
(k 7 15 0x52c25c8b11517a4848f8989dab0876ab621e23c28290a3e2f476aa629c2a410f4bd492822425a93513e4787697a2b4cb04c8af11a2b49328e564648bd0cb3b4111484a32968fa6e12f15b2d29a85e93532c68865a42455272ce0bd22428cd10cb485074a432c9494926a15a8397610f2a622c9314d4c48391f13e4541325da422f42f4d110f29cab)
(k 8 21 0x93844a3e26a2b48f893292ad84daf60f67696b12725265841c9a8994a44d4732ed4308143c47c68849a525242b86b22a29cab21a1161964344d5712422be5d8264cb3b5272f61a224e8687f2928a8a711509797a9b9412de0bd22d0d2be17a264ab05ea1a344908c12863b855a9a29a4352947c524869351472ed0711559d4b14d25209b23c5345e9961444bc8109ba62434bb0ab17c17c26428d2f1da56c3086b0ea55c4c5111b416ea690d26250c978a6ab621a2a4ad1414e4890b52ec90a52938c114e0a309f11a5a9a226c34415cb729c4bc990389a2548c90890a59125b97a2b45d9210730a72ec242504a68e645865093204ad822d11344c10a70a74c4908bd2ac86a3e045a5e494bd2225342f42345e91223c5ba52136578cb1568388f95b1393b45590743d53)))
(br 101
(br 145
(br 138
(k 5 10 0x9397a0ab97a4e8954fc2ea5e8ad1d21c50d093982b085890d2c29489b93f4444349489ba222f517)
(k 8 21 0x2f445d0f07f05247f2a6b692526e14e25d194fc47853a9e1952752f0ca93e29ca31170d54d50f08c97a5d8182b295526a2b45d93a45d274cc1aa2f44dc4e9522053360c11110256a6626a9f9172ca4842645d8409524444798229c5b9261170bd0bd29a4b55327c1fc8f1532a42a43f95307f2f44f8938a928c45c2f49f4645d9aa9982da9fa662f44d8b72864d41fc9f9272a5372c443d0d0504bd21a5d89d14625c2f4810bb45c12a2dd211430fe2664785389753cbd08145c8905397a45c7909a844a7e3f844a4224e998bd07f16c498a71464f8225170824c418c908409211fc3089d2620411fd350a333e2d87927c4fc908ce016c9f1fd572422d4a58a320e868bb10d17653c1fd3f14319c9980a4d524a9a97a5889081952125c5a85893126a4842da9f8654b084f27ca995b12663d2758c33e938260ac49c24eab93e2d850d3f06f25d4b2663f81549f88125a4c4b10892d4a32a529))
(br 153
(br 139
(k 8 18 0x5489f22221c26a539aa2044c8b51da20e2249d09d24c444568bd14e4fc8c84ea6a6084a43b4b5224224ad153274112588861628a86d047102194c111915223d3702d9622a49f847354a31072ac304aa89f9aa27e948d7aa629255827b4e36e378518a74dc54c8f1b765cb38a98ab61c17c9f8a991e2aca192926eaf84c8479521b44649a82a93a204c10bd2624441c4c10da25e8c89529c29c23ca90de4585488f2d4454ab5bc7302d4514c428cb109f8771c450d1917a67c939124546095f2ec3542640cca923c2c84792a1b4408770d50da518bb1412de4983048f1022ed8b1312ad0f)
(k 8 17 0x9882c54d15f09d22c5d97a129224a909897a4b8554891515a4c88aaa9a444a08ab4d42246d49c2749b91115659c94a2a12926ab48e914e1d25e8811622a497a4208b09f15225e5e93a1521fc5e8bb54c505611114dc2a4518ab94325e588588994445da42939821622a53f13113f13a156b08950bd14660a5e5040293045387d0e614e478b99625e8a090224c2746a92a12e55a6a8789489682c5292753509f4945d91504d52f30621c9d1321522c5290a90e2448bb48469c4d55313527cc199f21e3f8908b493e2545da222a626a4a5211354942c51154507))
(k 8 18 0x12909e92927e6ac5d88692113f4d44a48f07753c2c52f24d4b1da9389fa0e27a8782f441c9d0d61d42ac9312929d4b09d5ec28d6b03b881224609072c45d90f093146ad8519da8b827a1da9b91227e978978ed4c43b46d18216283a96a982425849892d50488a7a4d4a9951098aa656ca590f24e4d455a2e16929a2ac9fa1e2eca982ed3d45c24ca0911544b104a9769b8112484b128c4b8b7a1e9784fc8914615a2a42ecbd02e91225d2122217519c4c8bb45d274a40fe28c4a92913a27c5aa4e2eced50c2c49484a416247946a58bd1768b894ac612929a5654b0b145d5b12f41ca085b9da44515)))
(br 145
(br 93
(k 8 21 0xa20a745cd51291aa16d49d210d5129485431292da9f8b69312825ac83a1a17f29e9491f2dc9901ed5b11750cd510e2dccc9610b74dc60c9d304444b891a18229a6a9294d44dc4449a91720e9489d28416a5b8a711953422422423e448e6a98650f616322a50c999129b84da1a288878b71432d49984cc512ba9ca6214e0a73549a96e3085b935135435070610fe082a0ac20e6139504991a41328383549950d210990995047904c9071066a847c6720e54c39833a524dc9b02b4641322b64d91f35494a862343549d2c40a9b46a19624a41f88f8ce162838bdae21ec5b93f2c29289289aa0e29c4187f1292a63989d2844dc2a64847326e58c8a933464318a99374d42744ba4e15e0e68f9152dc1f44a91926a25c20c9d10713a448b714714f2dca703a8fe8f8419074ccd5304bd)
(br 61
(k 6 15 0x204a58242a192526253cb0a964a89f03aa1a45c94a2a08145c8689f10d454a4ab60b54a4539a25182052912a3444c8c117a4e947)
(br 81
(br 77
(k 7 16 0x27e68887132284648b515a2a42bc9f94e10724a4087f28229c5496232e2748f17e2f6306444a690d25262cb58954fc1fc5a8b115a41c4a86d06d2fd1708914e31854a1e0ae222369a28f82848117b1a25343453f13f4a4524a92c421a9b99227e32458a2e26e46a2a1171071494bc41d1716b43cb11572bc9c94b14b2fc2228ba4e06aacaa093924e4a4929352229f84e8a49552c41c4a126e2fd21204cf)
(br 53
(k 8 21 0x24e0d55ad1724243426a4e89a9622a632e8ba4e24e2d64e492a6abd8a994e9984fcb693e45c86a2a0ea52c4f94d2dc04c93e5bad633c3894d1a218c3f93322e8f8254b724a9485f8292448831026a89d1352348a93e47c5794b067a6a8b90f0948209aa4f89484f9aa8b93749c24e4d51726e47c7111513a47c538ad18213e2353525419e2544e92731e5ed5714e52c8791f16a0e2b6a1a06d13a204468a722e9a91112a5b47f56c4348b8a990d47d19)
(k 8 16 0x18913f47c9495225e4fd270a91bb5b51708fadaad89f82711f45c49c688a71622a48f8cf0ed7b1491331aa408929574a44a4539652544a4d121a9a8b08a0832a2e94a8622a16e2a48688f59c4cd1718b47c6794319f24a5fc8fa5213724e8b9851175ec43d6708b96721e27c4e9a2324204af2343555d0d1152a48bd96d0a94a50d12916219f4a4af12953c97827d2909f1066a87114e678679572f64bd370e90568a733c83aae2bc5486aa4e52d0d4d443d4356c5b)))
(k 4 6 0xbd13e12ead94b1331ac44515))))
(br 93
(k 7 16 0x888ee8b90702ad112921d4771c43c8c11aa264284524608a649c8388ba6a20e9091607325216d41c991aa8b9150be25c22ea0a6a11213283a420ab41c6a92515a3c84c84ca0e20e2889710a5088b94326a49c4e8a194126a6a9824a81cc5bcab24a50c1265589d146c58ee5f46a9372525889494122e26226a45c9396b2c445c9928e6a8a39422861fc9aa0e2a64d48b89a9174642847f32641c35463304bd)
(k 8 19 0x9091545c4fc9e97111a2648b9531aa2f4a6a4e1274f55126a2b24554726e0b64552f09b88ba820b728e909311a24fd274f445c8d29a3549a845c568a921a4e92129a4d4a3aa224c890b384856724c355172a6a5814322e204af24c3587726ea58b61261acbf05b06897e3594620c4d435517112ad85e87f0d51170ecaf2224589088b92655812657cab445154cc2844e8d513324a25c9f9310a124a4ccb99412962352f26e0895b4a989ca4a27e4e94f040936a489aa6e9397a2423b85e97e14260811699902518ad13f16b3544e853d2754c9b95b27c4b44bd21434cf)))))))
(br 135
(br 113
(k 1 0 0x0)
(br 105
(br 104
(k 8 22 0x15b1410de2241744f4af2743981ec9d42c4084ea3e4c8a90c13145a853840a3e454b709918a41cab0908a709c8892bc98a1647c2245596e314409322882dc9924a34829cb71d423c8d08696e47c9985390e20e23c5192514e55a6a26615b29c4da3e132246a98a742c1829591e2164ac4da2a07b42c454a72ac284514991522342844d8b511a1b4235312ac2d4a49021454e4548751365798a8884e4af24a7684d85789d4542643a96e1327690b10b2acbd)
(br 100
(k 7 18 0x2bc992825f4b7823d2b0a71335048fa6a42c585310e64543292a0730934cc9d89ca16a984c9020858e6a98ea3b4a904d91f54c42caf2f40b72f44393311e42c578a31fc2b8750a124c47d3507329c1d439848c9b27642c9594e1264088a91e5485e9daa2898816a28d394ec53923454b089caae22a4985ba3e41d0d)
(k 8 19 0x4d453851898a768f9410a931424a5ea2a3b411223e4e9252f42652118a262998750a14d44951505ea4a76a321211564e4858992a42f531142234408950a33b4910629320ad4cc2463994e28a8a832ca723c2a63986591e204204990cb2d4c505248f0e2264518989269991f2ba5583689193114e9591542ca94440bb2324549d266378610fa4949889514211913d4c4a92424fc2325d90b24a4c4bd2645245484e93324a1843e90b1425e83592617447c694d4454135274b7484438ad0932164c4a9047c95a829087b2164c82249d2a65e9020498992a4811535bd1103793a2dc4394d0ea28c538810b72a4653044850d)))
(br 133
(br 136
(k 7 13 0xcb1764c97d2d2132574cc83e922558d505b902354c122a4d426cc90ab8a794eb183e8ce2329982ad532b65f44b8539aa958a19391aa91849a2a256609520a0ac6a997d2de14e31e5b92b2fa5585f0b71ec5a49ca2a304d1)
(k 8 19 0x8b88b854c2f5392dc45cad2c24d99220c5148a8b49aa45cb08752b25d89c91732c1824a9390c92f4b093215e2f42f4c1284256324930934b4659520b70813044ca4a4b44e9622ac027aa087517a3996354cbea461ec2dcb189d162408ab09d56c9b0ab454609a20730184b10ee204930b1264d51369580a1304a735492a6a133264ab0651aa1522c6354ab0930658e6b58549aa50450d8f26aa29628b89c9253442e2559352962e224e9ab4659d611350264d527249a561268b961325311530cb24a35467a2e2dc09949444a2e55c658b7077354b10b18ee64845c77142368c104ac98a9a2d6a296112b4d499853d2b4e4a192645c2649b055a5629a4e4a788d12b18c9d93329c4c46a8c11128b858aba09124c1dc970de2dc9932c4ac3b4b7136126538dd156a989a8cb16e264832a4106608990a6a8a4d4be86522e658398b726c5589585387d4d4274ab142264d509a9821765b89919e26d532f519))
(br 101
(br 96
(k 8 20 0x8f12e0810a2a664895b10a264b10a322428d1515a1461274f48123248c9d0519024987b003e499624e9768b8a70408a296f10262a6256c11723ca6a629989e96f0b14d44c9594848c85149318309886624c51a66286b195b2464acb144422e29a2d8388c64ac19c931331fc3e96220c4c4890a22424e87512e8a95214e3145d8da2562824e84c94e4545d92a13a13a998972b626211e25d1904b1fc1bccfa7a56ca70a29622742a4a74542744c8a72ec4cc4e95b204bd)
(br 136
(k 7 16 0x5842ac4a9592721e53d2de2ecad9150d54cc9a824d270be2649f87b0794ac9183b9220ee5bc6d091a66314b79021766aa2e12322a22a24cab29e29c57c48c39a92b395b2bac384b8918790bdb4655a9256c90ac605f2c48aa7e16216d4cc90ac6a184c81f05589fa62b192109348c8b8aa6289e8498b150c3f8ce1623544546aac60eacc93f0fe29c61cc54aca9)
(k 8 21 0xd50714545a8ab12658462809317d1752420c5909e8be2469982d58945445c868a2354a90ab04322a478bb07920c2a4a72f452426d5916122e0ce2d49f9174541456525a22e4e95217a5d83891721a26c2c98a215212c40ab1262f86912141c2a47913327a07f31499a46a48dd2c48101c4bd1e41dca49231468688507920490849d151a5410152909352822f43e93323c9f92b1333542623548f3168b9621024e91216f4543483155b0d54cc5e89995222e2625e890952535152c4910bd12b22e52c2254326610627a56473107314ad89989b1fc13c99a92262519520de0be86a820ba4344cc448de27a9185dab6274bd2c49905ea760ab12f11e4d4559522625e8be13a27e6a86aa624489892e13f4ed151311b533020cb14ed0d4644f448c99a2a50539)))
(br 93
(k 8 15 0x464a10b71aa41d3b2960d52653304889920e5e883a920ee2b4928bd45c17a9d9174840ee45d312425250d2c42c43553148c2663b4990da4c46a90d26a1dc91a720a104c8f2132579352ac6a855922958a9a464fc1cc2b4790f60af2ac9515348c29cd545c2642a64aa7e908b144404b9121e4d5159264952324e4a48a093307516e0e42892a4e88b8ca1652b25049a889254588650952752111122e174348990ca368a18959531235048c93a5bc2464642322a9064e9314ec2d6a18a092351429907092998465350a1a329994527a2669288ca421414d5230b123214e44a621322743b87d09d2442a93113525c3c89195e9c9aa07b27422e999aa52c572f4c1)
(br 85
(k 7 15 0x2c40994c4549491024bcb158c4bc45ca189516e35453a624988f8bd1528c82c48c99e53553117232495330a9119265390a192258c498a70cf18a47c538a92641266793312e18a2d4a91dc22a41ca914e588588998a1132678338af0a6a18a920ec58588a935418a09e53a9a29aad8b10b12055344409758ca998a23e83862888a0e4b42753909d22292a662d209558ca1a629e8979112a6ad8988f6163524ab93b25e41c92939454d1)
(k 8 21 0x26a23e05b45ca190d56d3127262c11a28250cb156c2593515b3b4d113d2623b47b08b8d556cc795327e4d4095595351ac26a4a9275049c9920d6312354678a29020675146b11e50ca987b45cc593f4449086241f5212624e4484951952a4c1122284768b711a2642a6355171390a74c4a921a6489091721a3042c29095206a989620c112c2c4ac8a945c5a8af16e264d10c908112a3453d1da3d85b857a6a29a6086d0b727e909390c116e689311ad4b14329215727aa49a21629088b8950da67868a721a28f8ed068a8a29245d0d0b12755b10d0c624a8b88f23e9885393f13f47c56ccf13f4551126c4342dd411525844354911f4e445d211173453b)))))))
(br 138
(br 113
(k 1 0 0x0)
(br 133
(br 134
(k 6 17 0x9c89882b53134c53d2b04d96a839271394a4c91395845445c4c955c1312b4548bd4e5190b720e48845d3115624cb104f8fe6584592922e52ce9010440a7225458992244b08cb50434c20c69a0e106938ab962504d1)
(br 139
(k 5 9 0x34453d312bc2b48b14b4946589494b13a748928cb1293a5271372824a4bb)
(br 149
(k 8 24 0x6896216a058c712bd8b29e32cafa6627c345253321a629e99a625442bd474444c4bd2ac4cc9d8659568c8c90d113316e988e91924093908c9a61825d8a6a6627268834445af633e9986995b2bc6795129e0591623253355c0e6b48459565da220578c69a629e49a9a324a8a2293a6e0814e44e44d93324a6497d2a2342325192b25342a4a688c97a204b88c92c4254e91daa28a685ba6e1d24cc1a69c9253561ec65869b3e25c4f0d358c32d1153c838c785654f1969989b55c33e69865a662f81cd572e62aead845aee04daae9c97558c9893309515b3449893324a8385ba6e578568731361ec55caf266af82bd6326648ccf133067a22508b12ed29)
(k 7 20 0x12924a0690f269a2241c22d570458932dcb9923266a5ace19c5e4c12721374a43483064590624e498b1a9613649d232dc49d2504ea72608a5a0e12916e29cb512a4944e81c9822724490734d71344ac8338b7464748c904f49c9571da5345896e304bd84444996e2c4ab13a252839a24cc2662dcd112952c5889759c468811922f4a9))))
(br 105
(br 145
(k 8 18 0xbd4bc7491907b0752226888d0812a4a69210d12f42f4908a09a24647493ab08a392f16128c659da32458423c509922926094108f1d446854a2211a24a888ca0ea505210bd1526880ecd12742f4ed08d1332a4609411da32474902a282dcbd051a72609692321822b4a11712a42a4750b711e304439252822d4508438b52044849593f10e1473449fa7228a2216e1524384785a8e64f8bd3121528c8950cf97aa0a9a1252f45a8cb3b44ac8d0b58b54ac9284fa7e2044a89297a27ea09333253709594f1024845353f2dc2a4ad12b2845845b85648f0ce28ca149411e05a5b8a3142539252662044acd10d615a3d8408a956c5da2227e4848899616a74a520bd4bc204a91213a50d)
(br 149
(k 7 22 0x11e5e8932b21944083a826693847a924f51124a242345072324ed8b25e2342b45086b1022d4e92ac0a11b44693b25e55b3208895255849a9a4c444865a3223e688c10ab3a57d03aa4e47c5a93314e64849468a8e4ec9d13920e32c1c4e9434444102338688c9144b18cd9160ea2d4a941c3a464a4a27eac8a2a9e28e4987493f19f23c4994f1a227cafa6629d291332d60aa34456a9a4944484694211e608811113248c8bd4dc284ed)
(k 8 21 0x4849495b49c5044946097a5ac49cd114e12949d5b11a97841d2914e504c9049cd152d4d1da0b893d15527a90a4e1024a53f2f64954b2ce0d12420714847495127a4b5952b2a592924a53c64a0e525470ed4dc2421071766086096e5e8a952c64856a1a1212f42f44585e9a258d7b09e18c46a5e53476a3e0c921a4845249f92f24a4846597a3145da4e1a23043049c90d2f47485b8ad27e4945e937324a6a3e19246822c9093f4bd294ec24c3aa2210715624ca9232304a08c91492f408b41c9c9192a45e8ab4bc156479292820ab2d51114e10e518c11266889f05846088f2a49da924c48c8892821025e8c92d64bc748a10ed25216a889a29383a4a09192b2146b089d17a2ed3f20e8f89f89397d51c32a49cbd4bc9d829240a224ec41c9d62c445411613b417632d070a949c748aaa9214668a5211f4453748533)))
(br 101
(br 116
(k 4 8 0x24e256458a912e45c998888510d25a8c1)
(br 96
(k 7 14 0x28c4580fe9096245c9593311e2749f1272541d445c2aab8a4213f28c1e533444b104e94d2c434926222288a291708b9624785113aac95213e3d88887f0a34648708f1274ec9b94b25624249d1713f25613a93a4614c3187314b544bd)
(br 88
(k 8 16 0x16148d212a23b48383b83383fa4245d23092a429d92b49c25293a6212948c48c7f16c27c24645ca7a4e20ca94444947303f9212a422e4fca92468883988f156278478b215293843849923256525292224f83f89d15627cbd11709349d314cc25624a55c67d331da9182a53f5347f25e2ae0928ca3f90d4fd3b0938fe2664aca6ac64bc868b61cd191211274ec34e999992a2a492d1274fc24eb591145c26227d3341c11927c13e8ca925653f0c659c4ec31a42129154a909f9528885d44ea4e4cc4fd3745d2312322e41d0d0a90a948c8381dd291210fd1728228286a965188689fa2e4cc27e86a7613f4346309b0e6274bd22248cbb)
(k 7 21 0x11a4ac568ab1462664f84f92b49c14e4fa46093a4641c97ac24ac9d91713305aa4e29c18a24693a9e1082f5234ccbcac20928392b0b50d453c998308d2244ad0272465445e9275d452c9992745d2906f16e48c71083a524ac4cd232ca4c539117056a2e2668392324429648ac2a684b883834a2e94890a46ac816a3f89748c0fe1cc934cc3a81cc9396a4684cc972a219cab0ab28d112a415a9984b97a26693891a762624692b12753519))))
(br 93
(k 7 17 0x569314ac1254ad074845b83c8b12422bc50841ca1292ac9391462b42553f1171420b222e245632ac1cd370c54cc1cc27245845845ab250956388234ab0cf284948f229258a568882f4b12241514c4b116e15141d294ec1292849516e1e49c889162435230bd46449c2740f619c284538e69193b464af95120e49c48d1709d4ac49c572f44848ba221374ec2f53322cc1)
(br 145
(br 149
(k 2 2 0x2d53f)
(br 65
(k 7 17 0x11a5ac5487f19e2bc3b52723e276998869410b8a6e68ab64f89793622230430476a422c64ecd10a95d4968588ed2745ac2dd414357b0c115e58d8f0c1092ada344908d612c2347f13b49c43421cd126c4ec6893329e5485492916223486a321922bc5f8f60d676a7e51893)
(br 81
(br 77
(k 7 16 0x2a49092f21a55c56c630da21a344b5ac619c3b57503b5611022c23f886a3eb1897a8a0769b886a5a2822c49d07f10d33c9786d55d7b02c52959c9093922218c8c8a1192578908979a29385689b91f44474a2e17b24ec185891129c5edbf10d22eca84e90d272a0925057962688868d10da2fcb713906b44474a3e4653f)
(k 8 18 0x9996b2a44a4a0a7e434204d122e252768978e92340c90ec948ed2a48b8af0e92344bc74a4e03b3b49090d24ee98939371274a48680f9290c913c2249f2a43a445cc92355b12914f5244f8bda1a4842996e2d9192e62b61d286917292484b9846892a324a53f13327e56d8b0b10b1434a08a08e94846891709f2da28a434a90812dcbd9274fc3b4ec12745d112423a416e8898225264876b161d28685b8254b716a949733447b10d0a5a52689392423a42423448130456d111290b144448491040ac26085a9d29385b8c11fc344ed10d3244a422e4b56d3245891a13f27c4486d21a4844fcc14646b))
(k 4 7 0x5b93e4cc93827e4d94b4a5171112a425d0d))))
(k 8 26 0x14f2d607361cb5514478ab4449995925e2da0692d5214a444426c24c4a96d2bc4f84f97e2daada5204095e2d48d13a26cab45c09322c9089995645d11112274a90b711726d0d05a90d11a21a4d87745c4a89388b93652c45d3f2a22dd2928a648568b8a1a5f4ac88113a08b2ae24aadaa294856d514441d41624447322e46453ae618c4a4932ac0a6931102889452bc56a2e4e45bac61212323445b9564dc51c15f0b423c9b29e0be588cf23e5597d4445354513a3b46492643527002d2bea69596348382191e0a12bc9e8b218a8fa224842bd250d112e45c20e8b83c91e25c928e2588bd10714923d471114c49c8578b68cf41d29232142568e92ad334ac5ac908889524348308696a0c922c4d8a115a2fc92a5213e484a3145534558949064cca08bd16225d3b)))))))
(br 144
(br 113
(k 1 0 0x0)
(br 140
(k 6 22 0x4fd234343989751ca98a32a26591f25e21a14155d232ec24686a5628460823e4ac994349a8ed2469c92528634c99917)
(br 131
(br 105
(k 8 17 0x3042bc50902998b704592b2dc55a3e23e3a8114cb11e26c9a96515e2d40cb2a5351a251cab3145149a97612e28c54c2652b2dc3d85b9d228426c6287b2bc32c8708b11e2544891f16a18a688a12ac1ecbb4a41965489b14608b0fe4c8690de10e3d8a31025a8af0264c54cc979430bb4ac359561162ecb744443403792e23c459522bc4c9121d44da5223e508ab1331024f49c9252520ba4e4890de1024c88f8a911e1964c89a2442aca108b26c9d0a9161196196be95319f2dc9d3045144e935252147274c12ecbd)
(k 8 23 0xcf09d4cc22cab1332c42f4678152a39432ac2c52f0549432ad1116e1fd2b26a20c2544196322caf0cf2242d43549922e25655897a964d8b2a7e26a51851c4ad332ac3587f2de26a458b70f658c2649591726c4cca312b4fd2905a855ca5aca67826cb14f4a328e14614667a664ad230a18a9a665593511220cb79630fe2fc5b8a312926a1fd3f1632564949b47c4bcc50a19321422721a44fc6a922998a31332642649987b0ee45c678d558c14257a46091a523540c4911564aa8688850d332f420c8904e88735422c990ee14348cbd0bd4d432299a2e6084a49992326a2ac4e8b19365e95121a2dcb12ec2f417a9c93f07307315613ea9a6648c9d038a6613f5640e2caa664c98a28ca912b15648c4fc4d96a2dc60a220b74449197615951c4d8ab29e4d42a52f17a45c55d2309491728c43851a6a17c3785493e07a4fc4088726a5bc7f0328fe628bd4cc4fc6709289b4fd2b0a32464ccbb2c4cb))
(br 134
(k 8 20 0x958a989d14111f444a89a614b1d269a5223ea38c54fc4ac6292e1ec2fc2bd4133c0bfafa448cf2ae52c519d29d825d2b0f64dcab1621a62c49fa4e06789724e26e254910f695a225d8938938b14fc9b8958b12d4ae94132c08b13267936344588a918a4ec6594b1461469385e9a6978a5a6214b28c9f9270a916e1d29f92712624ea592b4a42ae538931124f4749a613f5044fc6989d222c395d32c162444938d332c32c58a524bcc513f14e14e2f49712725a5b86589716e4d87315e5ed47051a226784a815eb4932a393d0954a4628d31292d4588892ed23)
(br 157
(k 1 0 0x0)
(br 165
(k 1 0 0x0)
(br 136
(br 110
(k 1 0 0x0)
(br 145
(k 8 23 0x2f626e26e26e1835ecb093626e659710ca96a959a6282a294f22e6289b97629ea98d5594be85daba28e58859428d1726ca792b286314cf0cb081051282152409a61d4c50a72bc1eca30cb09f946a49892c428ccf04ca92624509431aa5da7a0912ec2c6a79322c45388115268c1462bc5d9368b8d30a329e27e5a85a92e27e5d8d332c22e34c9b62c13d2d4a197d6545d96d4ac34d8705b9a60da628750fa254418698b616e2bc938d61a63d8b114668a520b193e16a314a9a9e34c4dc698a31aa5f53f176658d1b365ed33)
(k 8 18 0x558b11aa04ca86658a99a60da1a65da6e24a9793d4fc032d272de5f4ab1aa4b8938b14ac538bb5a5332ee03f96e3145485f34c2ca9fa561a629c62936256558b106a88b4fcbb47c2c416265a662ed170bb1aa04593227caf92b1025151f34c4ac2c4cb17635533049d5310e4593d1372c45d94616223e5da8624e2a61969b943095355331375cc5756345cc114313f4a44ad372ee2ca60862a5e4f45385da2e3d82049495e2524cd8b23e4dc13628449cc512224e5889388b1262649492e55a564bc8b84a89aa6609c8932929595620c518b0a865144cd37252938958fe26c312a18a345c4ac772eccf)))
(k 1 0 0x0))))))))
(br 147
(br 133
(br 104
(k 8 19 0x25657a721d49b8c5a8e13713762499aa6685292a22149e85790d14d03f90602f9a64f539136b88abaa623e27c934a417c49a1a5b8a690a4484a45aa9a748b486b3124f474a4a1392aca39891d25e4a888913a16e8689a902c2834c54c22c5f26e3f85b29e2d6998b50a995e21aa38c516a368a9937505110b72244dc4dd1107f15624463463537554969412dc254b51374cc2dc4c90aa684cc0ce58956664992721264286516527240a4a0992a45e89b10274a622221a65b89b01ad4f31e52c4f92613e4d84c8c657a4626a13ea985e93a1265782dc8134c444650264b724c4f89995e0811065b86513a4585483aa22222509a616e2bcbd4dcc1)
(br 116
(k 7 18 0x15e40828295856aa640a622629b8679310812625e9aa17a4f85e8a6aba548568bd13e2dc15a36902262578a692e2a2448a6b421aa0fe57ad20a11526a945614142354bd28a2f625c3a88929e4a89f26e2b4cf0988c2a8a409829a831a33c814d4b494d12e1951105e99e4e84ccad15e948948af0af54c3552513a30517)
(br 136
(k 8 18 0x14f08b2b6304812f25a46789c991191266549561912a4d505595d2a5ad0b9ae233e6a99532467c9996926209553c4089995245979376262d6a520a91b4678c11a615226457460a7230a9b84989889b116a9ab61ec4b8cf204b4860849a6e4a84093129a33c4904a83c93913e1263145895232d3154c2445492e27210c54c8b0cb14ca09256644cccf04e54d1323689b1624d4408951529b87b2ac2a4bc8c92d21371226645a4a95346d06333d8b0998c693316a2b645a62a997d06995a9b8cf0f62b8608578ad28458857992116549aa958a79310488ad0c6989160fa408459520fa2ec57824d4f2d65492e0fa26294a4633c53cb11472ba51498898a460c6be9532d457cb5861d3115e64cb5a8e58c332ae8af55c2c65ad3154c2cab494515b2d6a39570af116bf96d53c2b6a7a5628a22c31a988f29b84c456c395e42ec9719e315390b1a725a8bc96d18353d292650d)
(br 100
(k 7 16 0xa98c11261ec4b935494b49230c12dc968458459830af2644d8b5a5645c999aa26a4182f55326635458849a2e92a6222e948989a6136136a087b06091641822d2934c95aae29e13647c22c7f0933552b131057ab69a93e1121a65b89b2f4182102959166785a8224810bf2443553124c2244a49354c2dc8306a912574224b512e4d84c99e1262d4d343539)
(k 8 18 0x112132499333541dcbb08b9aabf8b710608b0894e45a89926645ca90a693953c3e92d1163268b8992b41329c8cf26245d0d0a9116122499333543da520d51fc408af8b519c4f83e85a85a9625e89912a26248d0d14d45d2932c2b49c86a9625084a48b996a084ca4a1124e4584a28408bd2829593722c1a624c65a724f89589992b2e224ca0899a6a9ca4a2821352ec5b8cb2f44d424c6589f13aa08459aa95aa626a26a4092a1aa5481aa9ca562552d04cc8b03297122d4515d2642a4811964acbd08b067916959aa19e2045a4d54d5310810bb3544989d45cc1)))))
(br 113
(k 1 0 0x0)
(br 136
(br 105
(k 7 17 0x22cb713226a11ecf8a30de5bc25622c9f5245252f15b2bc22cab08f25668a661a29f8548ab2862dc22c4d92b3445189f47c15c54c959560a11324f9822bc2049596a0b527c910990b4a923045254d08f12e958a4a6248d33135116264a19235ac22c4ca7e548468b508f1565485592b136284990b527e918850a1304d131425c4e4d112b47c9185aa528685b8c1098956264608af31423c770d147c15a8f8b716a458d608b434bb)
(br 101
(k 7 14 0x27c2c49a830474a9212e959520a24a84f9161468ba6603f9269f9761354cd2903f95a3044bc8b8672c4748bb50c29e9f85d85daba27ca794151c23c518b51768b8589170fe99a4612e13e95867116256608999914d42052312b12911654ca94fc24c4a52343422c608bb45c4cc9596214f1329f849a2e2ec9587f50cc5)
(k 8 23 0x2d6498cf11f26c2b41169a95322ec5a5219e3d84fc8684ccaf0ce1320d68b99e0b51a235867a2e5889782d99e258c156c434589365187b28e918c51560a6a6626610a4ba6256c3382dcada3e57c14caf1630b717c6706d23c1acb124c5242d2a495b25c2147109326654d311311449b98a1ec4cc26caf0c5284568b503918c10a5a92226645cb109f12e19ca8a86679561fd2b14f0ada464e4268b2a921ec2983f8be2a6358a78e22b648c7d07d4a45193220c3b84c42ac0be559269593f28a4dc991aa1325a52906328424d3311f1aa52543254588c109f99135a4a8c14d40fa4c93f29254c5a8a307b0b49324289b1232844cd352542ac77162305171350a99320da2a61265793217c2dc912ad2b28a0579260ae9990d4ac9aa6e26a4acd51333044192922cbb)))
(k 7 14 0x51c51cd526a9592f0bb1969d84645a8bb027a6227c3e91732c97962918d311709316a48ca88d522e5488b9570498a248c9d9965885a9a616a34c8b8b129e4652f4a42529da7203aa5e0b54a49c96e698274d32f44c4b11324acd102d52f05aa52a99232761843a93d34c25cb119e4acc9))))
(br 150
(br 133
(br 104
(k 7 16 0x47c55caf28612955d230931fc4c4224769312864ac55d2316a5788d4e427255c3f9322ae9184ea86428214af0a192352c994942c5070bf12329a92a6613a26e579821522241311cc494608b7505532de16e4c4548989829b8989564c84c8d2132838cf9b506b20e434b396e948498a715627c578c14d4d3)
(br 140
(k 7 14 0x5390d1da2561472a4768a3916b18a8a6e24c0e66aa2e578434b72aeb786a8832b2060aae45876af620c22424531182b18c2a8a4c87708921a33cb12ec25c54a8609f32c116ab8549969a89aa864948b85dca19610c14d4a90b245c5f53119e6aa661312a426a2749f1352a4ac9824a4304c90cb434d3)
(k 8 15 0x2d25e48b89593a5844ac8b2642244c8af06a9320e6aca5613eb789ea820e62b6578839331968b85492e1965d96234ca5a620ab8ea44a6a09f1fccc94b17625c22e6a845d51122568b528612e34c5a9962dc4c9525052902bca967ca28538bc8b755c4ed070d545d2909f1a66594143412248d292d62d4ae8991da1c4a093102248b2644f93528295a721335048b90d09b22e9493909f12b22e5bc8694326c22e26d6307155ca909f4ccaf03ba1a21a4a4af22e25499a961632bc7b094a6a2ae8693320c5bc262499531824954b057aa64d495aae18c54c8304ad5758c9711724a999162ae14e4353926e4c49485a92941c4dd2534cc9)))
(br 113
(k 1 0 0x0)
(br 131
(k 8 22 0x4c933133027ccb09f4ec8696245c5b946919430f6948949160a948c5794326c558949761331d44689934c9584cc8b89d94650c2a48ba46588d34c433c8f93b2a222e34d290d322e4fd332566483f8c91aa1aa4e853c911512d4998a8a2e9494912916e2d4648c109d1c4a495911f266b09312542bc9199e10d1fc4e8d52a4e90a68d326a8f8c5846834c6b1165b8af1520b728d3b2244ea522ac2762dca197b23e58ca594651c98899aa25889593322e2c49196d314d1)
(k 8 26 0x2a613616e26c5052f3252322e0a3a46a085104bcd35045b8b54a42dc9126e45ca8816abd88b09b2b4548b74fc2b6a08a916a69833c755451f05b8c9504549511c4e9064d413a4a8a560930e27495611715294996056d4b0a74acc91568f8cb13225254a7223e14b196224a325e948ab2c432c698ab4c447c47ce92624e4a892b2e24d4558d30749231a42c5572721469789b0919464c8ab07f45d293450d18249432c4f89b15647c8b92b46445c658d328622c4a9231325d933))))
(k 8 23 0x54a7e2bc6888f13f1ad231162acb795f022cc1344548608d62aca1a3e38c5da22055a3e2eca68c14446588f2a6495350ab4ac4e815a9f99656c4a8d124a22c9d94b1564ad2917a0a6aae1354648898226a6593e1bc46413a8ca6a0cb1bc2f49f262949112a42f417a6593e3f827d353465ecb595e252af82148caae0ab1d2ab9412622ee9484ead6af825d2924a504888e902ca2228a98898a524d48c93e65832d3114d2ae4f8a9982a78a383f29e4a49b89f05595227c358bd102ab95e95819492a9a5045e8b5a6216a40840a462564949d1112ac22491a5268a160994446885b2f649456d1f1564eca589517a9785584088f95652446865a461068589d2a426a7493d24a1232a52925423cc910b2523244a4af1452ec4bd1f1565e82464b8a914625e4c93a5349882bc894a46284ca2228a18a8f951252254a493124a5584c85795620c4687710e22d0b34507))))))))
(br 105
(br 132
(br 104
(br 133
(br 148
(k 6 18 0x2bc8f0c4ace2464dc9394b5344f5752c212a23cb38af29e5bc5488fa362ccacaa6262b896e25a1129b8b38a94f55702dd4b1ad3911526a29a4d54b04f8a594e24c95166b3859a7a928871672de4f43a8af1922dd11)
(k 8 19 0x12314922417449ce9046ca71b43d88f91203f91f2364a8da2241560a29e96a3585bc6d1564d4989d25ba9a16e46d232343a4810449313a42ca1348d0e92b2a68a693323e56c29d314f4b54441d4102538ba21c5487d25a16727a5382a65aa7a4f8a9444142144748ea52cac8691352049696e6084a85b879444af17b26263c5088b11a3040891445d2a64f8328b705a1244087309f59c27c8f11611b2dcb509e91e5792a27a438a681d43f91e2248d9532bc4888d116304438a152c51c9a84944f51f53498850a2a5b88713113546c9289393514d22446d151334c54b08d9124957523cab2f430454c6083d90e888bd16e5985e84785b85797aa5a4a16eab85b8812541cc578b31262dc4f4752142f45089f0bd13e2a49517129d1b0510a918c3a8b3444c9))
(br 138
(k 8 19 0x97a364b418252d7126212a8f93907d4f4838368894bc2dc51d0724eaf883aca0ea225292f404aa0ea392f59c618ab1269985e8c10a497a5149ba364e41d52f48c48c8d81a42496e4a81e497a3611616a4a96e14b41d5b2460a22845bc7916a2e62b91e16a60815c3987b11e5cc949072c656d471fcbd266a684a44dc94a365e92712f252b2894a460b52f5711824084dca28b54bc1b42dd370bd16e868a2a4a9183fa0e4cc0ea0ea5eb1229c25d6b17b1671694f54753415e3aa4643429a5487b1022145187f16a2f57146c12a28d1b1392369190d4a4c916712f2ba2ba3e8949455352303e88914e29a3692f28c27c5d0a31e41d4a3aba8d8324a688113eb39632ba2ce9795f4f511)
(br 83
(br 100
(k 7 15 0x2be16e36a960a316a368510f225d1b11b4cc12e518e211a4bc9291b48c46c28d1f11b25e5ba2205191a4bd832be26643a1e26215229622cb71b44092503fa362f87312e4a80ba8f96e4cc879231d413d4c56f06d13ea8892a8e31646c2da465ec9b89e85cd3129694a5e29a48d3311643c8f)
(k 8 20 0x47c4c44f91f098a365a8b32343a9370b709784dc97a96a996e2cc3890d1d45189282ad4b47c1d4948519124c44a41b54723e27c9896e8d85492e1565991aa688d897a524844991f4cc4341569e85f05082d9529e84889f1562e90d11a54430c971d42346903f9869985ba528d8af1669a81954b21a16e28d2911f16cbd89b0b71829a899a362bd2308d8b74c44d49713330459894a462369b84a48d0c14f4368b34bc4e45ba3e1234a50d2044f44f51b43c27a4282dd8b1021024f4a6ab65a84695611a5084689494d2722e28796a0b554c9e897ace5b8a693e272408ab048d2f234a115e8d82a51b1162cc7508d02ac51a629e8a6a466149096a2e82143a89f09a8d8a994d47c9992309ea1e46d5b30511))
(br 143
(k 8 21 0x26241d2905490730c32429a29a4a94320e36a5248cb724c598c102ac5a91a3249509e11a17d4a4919922ac8d84990251ae20a109b1165a8ab54c5485592f0f24f48d4442841acb72f40ba204930952f41522154d25e88b0a17a41c59923156bd83f82f51b2545583f90248c24d1125e1ad5d02a48d53406b2dd534a424cc91822cc2dcbd1d415630c930ad926838bd2368689b850a225644dc9325e2ac94a4211116e2144d89313e1e42ea6e2445487510d22254c296a996e46888986222598a698213e26c3c8608be13e2697a2b648c608a30bd41c4f511088aa64689697d1c5910268ba13e2f8608b5444468710ab28d7f02f5531243888509f3044a54d0a697ab885e8ea1462dc33a948e21748d25489)
(k 8 22 0x478af9862bc5585b8ab0752bc02954c919312dc4ba4e15b41cc3093a2230c5e8a5855a8648c12aa59672b2a69112dc9c827d6f26228d1b11126224e5b85196697856c579332ac23d1b0832b65e82bc51ab62d8978f62cc4cc4791683912948648488b50ab0838da3884924a1122692a2a6a58ad90e48409349d4d2fa9784389391a2b85792f2428d8610810b529646c488b3186468c91ac2dc9c8a1a364dcbd10706d224908bd1d414652d274352954423652c2364aade13e999374a47f13302f44bcb39692dc54c8f2428da525249b91243d3d)))))
(br 116
(k 7 18 0x5741268889991b2b25395211b2624849188b29c5085485249b9863a98227c5b846c9f1312225b89504087d29a6088d95a494ad8ea1120da9891a2ac2a48899613e57a1608527c9992f24e9ea6a14e5a90d12f08891a2223a9592ba224a914230515)
(br 118
(br 100
(k 7 15 0x2d452cad14d47c3588715b0a995a21cb30ad2664b86d15323c32d314bc4e447c9e93713d09b4a55324e9789e894a4e6583d92750c1532cd2f29a8c93243c1365a82ba4f56725e52d315344b9350971511e4ad12f29a4c4a106d29c09e91ea695b1b44295212e27a9882844ca62a69352bd1b)
(br 94
(k 8 16 0x14b12712a568871192524dc5050d28a30d2f21e0a11ec26444a622a40ea5087b4bc52c610972044c49105a4bbb0a989390994f4569714a41ac9e81ac7b0ac2852f4d51b02851b5340ae4d819c9b1ad2f08925e56aa615629a0f64c4790994f44f53546c46d3309f21c46d0f11b0ad52c2b49f13d2625da4e4bd4304c53d26a144488a114d5d422a509295651b15a06b2364da5e1124cd0f23c4f45054b09a866244b09510c256440a3643446d2f12f4645051508d8815d4b38ba95f52c52d332b213697a521672329792714d64c2cc49264cb)
(k 8 23 0x4bc10d47d4b1564485192f2cc8c93503fa3e9b897aa611516697a6623e879272361212ac5094b0892420389112ac890d21bd4d11a0be4f89e9024bd1b03b95623446c4290e27c0ce438a1204224b328c222504ab25e1bc5088891a27c2368a9432045995a09ea36558c32662044452f11b5dc9692111a03c8ae8d98b2be53ca494724e47c96933454156448be11145446c4fa9a27a224909563684bd112cca92d44bc2251b1564885a855a4e0812ad1b122284af04d96a28c4f8225272b248449d4b0a696a4a85aa6e15a409562cc2b5330ad1462cd2f32c49c8d855a22234498cb2ec4bc32c8d91108559c878a12424bc59c5353d2962624a95912d51c908458a315b46d2f224236988812924b408f4c54d49c87921036a3648493a2214d26d2f1444445583590f54cb32d415659952054a3625c9ea9a444bb0794a499)))
(br 100
(br 134
(k 7 20 0x49cad29ea6a462465b92f2729490702f46189741c59a820930a092651a0e4dd2314b10724cbd96e4e422c2c2a6aa625d2f02b5534bc4bc2ba464e4a747c3069e93546c0c9849a82388a95348da462e240826e38a46204c891b5149395925a4f49c90714d2825145ec9316a29c29a56ca595d16ab892d1665142545a8b35045ea46059ca71c57146d2f0bd4c448d2945448ce3)
(br 113
(k 5 11 0x1bcb32666085492e26c4f8a705ad7148cb712344426ca3)
(k 8 22 0x9e9464444bc3698225e47c59539132408b70b711f28d2912932c3985391f094aee56c988a94f4b88358ea25229c32c7313d1d49512515e1028fa96858236a596e2ea1cc938358304952465b85b966a58a58b31d4548608c207d24a5b89f1669ea1620eac88725e1652ea85941085aea91927091a4a4dca895b2ca50c9394d28226e41cafa8ea581f48112e46d1f12526eac89190e2f65152f0a107f2160fe5b86b10b2ccc11150fe3c8a925e9e89e83c8ea11b4f44dd591fc4392f1855d2f449815e4cd2359ca8937050a525446144a5232b616f4a4368af46c9bace5384a48f236a58a5a8e24646c50d4d28e2f52f012f5cd4d0a126228c929110a13055346c4084791657ca725227c598bd4f42544cc8f41c54c52d2949c11b254a393327a53899a1e41c458bd1fc25c5789496622c1fc2969b8ad1672f4a785e8b34f47512509bace5e93169c62c9bae224a9492a2962555942d35)))
(br 96
(br 94
(br 93
(k 7 18 0x51c9a90f028a42574a151495106166a98918fa22448c9913d2422e844952328329231ac12a2b2508a0a428f91527a1662852714f0fe2dd0b1523985091f15a25c47cb70c795d22a4a94915a28e4cd211fc2a46f0d68d8398a908796646d0b2824dc87)
(k 8 15 0x12f14b12f54c8d88fa4621cb391206b47c1cd532ce43c8d8fe2825bcaf90726e49d4915314126e594b094552c8da420fe1422242547d11b2963a8a95741ad1529229622c8daa61532364488f0c249d2f51c1fc0e63faa62a68d92f22a59c5354907f28290a7a13e4bc2554904fa4651d6710e4853326a0b793e28a598a959c2925b93508f25c6b05b8971aca2aea10e2e843c439422d411e5ba9227c54a7a08709a5a88331a184598a113e2b45485486706b47d3d54c5144956f29613d49c8d83f8c20c29189e9274541fc46cb71022688d88107a3aa921020a4308150e623e1e91b09f2de328478912855d07322450444887ace0ea3987f1415749e8478b352d532550b))
(br 154
(k 8 17 0x2ce38d950930751c6ca8b726e9384990e2a627d5f0bd92632d0f0951528391b08b13d185088912194a91d41d49515a02a59f13e9e8eaa6856b4e8d821c8148caf8e329c30d7108b12e10e428911452cc3e87b1421525b853c21d0f1d48d87d16e4a8ad09524cbb012524d4b2543588b1d4598a683aa6e2a49f11b2224cca58a9a1e5bca790e1a452c810b301b52515b46c9509527c4dd2d15a3a82a47d2042545d08d8ea296a6a7a11b254438811ac254b68ad25ab8ace5650b)
(k 8 18 0x9516e11e9388714611e09307d12a42d4d176a49325482a54920e47c97916146232549021492a4368b527a28c97a2207d10723248c978e6a98bb1570fa4f429c43c93a7a27a16d5d22a408ad50424685a9a04bc1d5230a72dd4d54c1cd4127a4ca8a21e04f48143ca70992168f8bb54d1104cd4f28a379c65984447509192d21c9391f2cc204504752549f01f51f57428625e54c2ed435051f14746c46c5da464c82a49391b0da4ca6612d53c53c7513323ce310723e23e4c97d2365953d025e32c7d54c47aba2ba8d97d0a1a3e504af90f11e5f48396326e08b47c8d90754d3d14948c25c5d91b4cc5a8e344521)))
(br 94
(br 93
(k 8 15 0x568a495326e26c52c2552343439a8215a1ec1e4ab4c4086aea33a0e2ac4d8b54842a24844915326c3999614121a08b254ab11a484492dc1442b28d92318424652c9ea622c2948a288622553044a5215332c9c8e6515411411411fca2aba083a8a12e1845b8b546d4710711f46d291471662b8a392920e4941453d1244a4659455052126448c4844c91613122cad11a0ce2b48913620e4395207f0ba43c791072364a52111b24291848d1b25228e48c2489ea52265072542642642b51f23617c6754c2b4a790f15f21e4e4568f69a89189093505d2422344d47b4a44912115c1ecab0891ccb728416e4948da420734845d04112910e4d42ea865bc2889216715e47d1b26e1cc6b0a3a3624294894a461cc79065907236a59210a92dd0d07b29655851c2acb75d446d2311b4d45d494a1a0f615e838ad1961fd4b0b715632d210ab2464dc8783b8cb0ba21c3589746c8685595a0f87325491)
(br 133
(k 8 15 0x2ba09952443c5ba824a44a42dc9153412e658b8a362891207516e4784887f11218487a361025685b9320a90ea8d88121c13c4389709127c10e448b726454996b385a8ba8599020a216a409122825c4b39291842b46592215e5745256711b48d8308d96e2cc5444089111e16e47cb35d553254255351ac2bc46c265252922bca98f2152204ab1661665b83f84a4792b41fcb72245253909911e4384888d96726424447cb315e264ad04a91e1125ecaf29e0be0c24aa3e5b8244b31561323484c8c22dd251ad4b1152ba2ce8d9530992823e93506726a534a994205d26a50915196928a69310989415d41295d0da12a2049896a4488a889284b71352a53d)
(br 138
(k 6 13 0x4085aa821fc8924e4a45a44c49b9691b4a594502b4792847f0a38eaa68a2a82ae84654d1964a49c8a90308da1fca148c9985053309546c2824489548d49)
(k 8 17 0x1574d4908ad8cb48c54d751351962dd431234e44c44c49aace262ad816eb78cb1bc4787f15ea18a1a428d852d2726e2ae5ba1a2fa2dca191b242978ba8a99414f44d48d90e2ce91850ab2272978a9854a36908a092f2de4e4458ab435070951432ba284909321428386714b116246359392dc204ad21a0e62542e8249212dc3c89f24454c20e50d5323627c2b85646d1020be488972acad1534f42a64d89713e2524584589f4dc4193226e46c3f8f6092106358458ab25454c5aa5e5b82dc4ca0e14b2651b1531669784cb6220e54c49c5485d2dc25eb693225eb1aea908838a5a5e296296569595044bca6a462b68da1a44a3e0ad8a199648c4c92f4a49b890a3612a569852f627214741d7513517523e8395a26aa696b11f4bc59c9ea36a991252533))))
(k 8 20 0x2b49525e28cac839132604b087127aa69151020f221cad95f26641c9390b05346346c4088b018c8f21d0b16e5384f50f2ed11053a2210b2228795658425409e2689510213643a522ac1312249c83289a2b499095204468aca2215d0b13d28e4a48f843a162225594ea99150438929111cc15ccb099195532ecb30fe29609a1b420420e368e209e4f405a39a5a4ca524487d046c6d25e4f52929c166a0824641c994b48da525d84a50713714e5448d9295f43f83e97648d1148423412108f21ca91425392723e889291662649f1510b714b10e4084694e28234822a5ec938a70fab891a9191226e5d8919521022ae5352322a1fc52c5b81a51f534479571d54e48908d08926211217698aa6244b72c62faad85ba4627c4e51f05348952c40a2a9385d8a9a3e4bd074a50d)))))))
(br 138
(br 104
(br 151
(br 100
(k 7 15 0xa34ec4792327a2669381d51b0bda369d92720e4ac87aa206d214624d8ae25349286297aa2828a28d8118a2245aa3609e9d81da464ad3702250727686895a1e2469b93310d51447499a3628a28a8d90731446c5b88f0f24cca28b7a7a5ea72051a362365396a126a290711b49c23c95a1e988554ae91b1b428a9b83aa3657d3d23a88849ca7a9658c9d93321a4ac12d070a944529)
(br 148
(k 6 14 0x2666544acb1a425150710728c4d92705e94749c254b72b64c49b87b24a4ad4b27617a08912a5a96e16e518c31674cd1b15528a3b511)
(br 94
(k 7 15 0x23c1ec8393a27a6087d09d27646d7f1da04591ebf99517b16a8d8ad97f41c8912308d91e11260a7a41d9902884d96ab89552ca3b4388c21422742a29e887a82484891e44852717d0ed107275390c11e45584ad3d23c2de4ec8f1362ad275e416a304890c23481ac891161a40c24494a254b7)
(br 156
(k 7 15 0x23e2c29190243c52c9ba424cc11d52d0710f16121d23276434a509da1a21a21aa5887a5a48c9994a27641c879232662e9375049589d8ab2f68d88e851c51a6e554a28ab1672565551b2be4cc9fa7a8882fe4f4af8919461468d8d892316c891265294118a4cca2a9a0a3274ed)
(k 8 20 0x11b2ce5f4aa9632be4cc5555d05ec6348c9e92700f0811f493a761562bab7a6614a3a91150448c9d93353428c41c8d96a43c36aa2282988a6aca222908584bea7a5549589896d46c4f44f4558b38f2408bda5a5143a89d8528ba0f24296143488a822822256514153579096aa24c49086109b97d225110c1060a82254b68a55e4811a454446d312425351d0c513d28e14e5444ccc54748694562429d991125944e8498ab1861425b8951d416a349452ba4f4b2a6216f236889990824b40ca8e8b510aa889513128ca508ea62bc8348512b64c44751b07d48d611890dc869584c4a3a44452d3728a4352117127a21c498a718a1d44746d28aa69521122a4ed)))))
(br 144
(k 7 16 0x52d6514b47447c47c4dcb72f42f52313721e8ea7221a146558a48a09392929997a31695895a3a8385e93949476851d3312b4e4c989c93362431295ac62561bca396316eba8a3ac226c9b94b2464ec93a520bba5660c49d5f4dc1d49590751c4dca3a6657450491afa11d4ccaf891a7a4fd610b55142c651d2327e5f4998b54a511)
(br 158
(br 136
(k 7 17 0x16e9c95d5ecb18525374cc23c2e2b1826d492aa9f8b191e4cd3704796aa397d1711834fca3a8a9183a8629025150f2de21e5589b95f1365c455a3e10b13327eb5a6e2dc8f90f4ac29a5b8448ba2f6144c902e95e3a8618b5089324c18f207927c4083a99260c5b97118c1ac1f43a8f247cab0c9182548478af13e47c0ba3196d152a68a50a50b4294ab28d1b)
(k 8 22 0x10e51c1828593f2468e8a314723a23a8f96727e2b68793311d0a0a9614b5049fa464cc4cc8597a10247424d0b1e496939524474590bd5e4c10512a56108f1231274dd490358a9524b71511521123585d2ac2dc8f8792de4753913905d5050d0890ba0ba60946a68a485a4952dc508528b70832244a8918ba284b085e8ea28c548a48f2a68224b50b54e4810a597a9d8bf9490f2a88448792722944097f42c272a89610bd2a214a2493916e27e51a9213f1e4a1139164549554744ed7d13b23a98a3608f07b2823c8591822dcbd2725f52509d83a951495892fa0b746c9992b23e5e4428b791e48d4d1490850ea2765246d28e13b5442d17a1ad1b1514957108d925534ba83528a13b46d512fab489b8b397151c998870b7474af88da9a26e8f92b21e152859454e48685bd255042964ac9f9512ba4751b2b6272869454c4c9))
(br 165
(br 81
(k 7 16 0x94a7e8e88da4e57cb293312948c27291a824941fc4dd1d5344e42ac2ea3a8f821c8141c2762cc3f29a2ac9389c91b224438d989d2fa838b090d48c4994a25226e435390bf91f0f64b53b13f4a51b14512946d2511b11623c92a4e21c21d0732448ced)
(br 53
(k 8 16 0x12b12d256236839231455c4998a6a1a64841d411414949591b5a4504c108689fa0e4cd411da28285af214e28224a5b91b5a561107107324a397118246c7691d4c44cc075304b0a7e2ad1b2160e26481e5654947689196924e4cd410a0ad2216caa0ea4891848d4516e3b8ed23a29426c4945291d6ac6496a21616a584a4a3a434768c211d21a2f4611da5044394d1fc17a8d96121a11f21ab891b05bae28e8b8a165344392b2465ab2a1412dc27423cc941c51d1b16748c46ced5a53909197a14d42cb70934fc999271670f60712248f13a15e5a85ba7e27e23d6f46d29)
(k 8 18 0x2248396a13a26c46c948aa184bd1261265788514925248c9992b12b23cc3052b1e5ac918a728a2d4448a9304204608a795f1da2f49d29a2164790d1414fc9d94526e4ac94853d4912523d2321c192182474bd46c4754111d11d2f5390bd1921eca0a9a29a428b285e93f15b27ea3a82544a489ca3a5ac2849316f13929a86992838b49411924c4275390c229c49a4a3b4790a3a3e474a795b10242ca0824a9225a83883a6224695864a4a29a49d2907b0c34fc5592b46cb7)))
(br 81
(k 8 21 0x29213723e8d88f29253c9388d94925a4e4648c63b4a890d534a096305ba364dca785291b47c47c810a543d3b12520e5848894d23eaf869c4353b43c8708891224c999562363b48389d4a429a8885fd3b26e6486b16b156ad89d08f27653c5249f1890c657a462369984e5410ab2de1f51143c08729ed3a66838ed01a42d2dc29a4b48915229cb51024347685a93a94ace06347443447d3911b2924342de1d992a681644da368ea762665ecb183eab622d1107b1168792910e2368382ac6913707d4345594a21a0faa09020d24452905d111204948956145343688da1a649120252241b48e844a528d81dab60e291814a8d8fe3e8d625210f41c9c81da364089c8fa01d9023049f48c4ec4747d246292cd94a4e8328712a409f3055b0f613e4588720e2ac9308b3b583)
(k 8 18 0x18d1254906d3244cd3105ea365f4989651829d88d96142c54429d1b5346245d09d94e42c690c92c22369893b204236448458d22a41b4c9294768544a918223664a3a24a04b3056120e127305335045dc28e37ad226cb087f1494cd290b097a2924a432432825a9a2a442a16204b70bd43c4a42f423cc908f1242e89b0091ed6902897a3b88513b4c42a25b49693114ab897d1dabfa362520ee156b488f12e5e88592b27e20442cbd2825b8a509591b2dcc90b75fd070bd14a1e42f4891526085b85b8c12f4768c226e27e53d2b1371394aca2ad656c5ed3b1234cc16d4dc95862a665ad111662f42f4529113050b0648c5166215112b653c23ca78bd42c445231234e460a1e21e11e8596b25656cbf94d2be2529f84a53353d0712322256c53d0b26e43c7b21d67))))))
(br 116
(k 8 20 0x3041d42dc4e88d986468c113118230cb091115e4096711d0754fc4e94a13a2955d2a49488881fc9191127ca294d07f4a53f2d46482624aa8a544888cb0a5304508af10b2d446c9f0c316a558a28529124444445aa365485b822c3eaf6514c116a4e824cc908b2dc4b89f1362bc558649422741c44e8ad222544b54a52b1610a912b2c2ae8a5a6625e6193f4745785b9562c22a4b507f15288854a8a0ce94a4206d09491ac09450c31fc234890f26484a4ad1d43e8851292544e84685a4a693922422ca70fe5a8514ac949252b892a27471047c6495d1862b53b29a4bc9eae2594a50ca96ab08308bd87f12b4a44ac8da161041c41c52b13e4a54d0c25a8755444bd2104ad4d544dc9953125f4ac8564b51c4908812a50d)
(br 100
(br 134
(k 8 21 0x15f27a9591b11b42c94897a4613b2522544a5592b44bc23e5a8552cea58872564dc2bc51a1e25e56d1b21621694a722aa0ad1d4a310e4e51908712a272518459230de2d52f056a5e2f6518c241c296276ac9292d483b2a0aa2466590725e1464ac4ad1b4e441ca698d1b421c51a32b589392927219643b0e38ae20a2a9a62c5b82b62095928c3a89518a272a5a764f51f1960b528a0a6166b89462f51f27a0b547cb711e32c43ca5ab69796312f5ac71821e9781023aa5e518c2624618950a71544bcb50b52dc16a33a9a918a5a160ee33e9f90b25e30c23e2f54b25e5a92941d410a713911b29c65829d0f4bc10253aba29226c4491627a564ad98a15927a27e53a363fa7616a9b85388d27225e24d6b0b546d2b09da560da8d98653c256978a757c5c4aca9625ea084fd2f0cb4ad0724e1674ecb295d0bd5acaf94f2820c657c5ea0e15a45a164a531)
(br 149
(k 8 18 0x999454f4a584689b95a2f4988a2a7a9784392a2ee13730483a7a4c4a5a92266524a695d182ac89e94513d5c44dd6713b4bc2d6a6ab25a59915962c25ea293954421d191690fe30c9986b10e8884453720e2045152f2965657d10717a266494494712542984790e0de5b8999962b29c85aa9a0a14952322217aa592f4a41112a4989a71023c86189f4a4b88a4883a5211e2ce9fa2243861a9617129c438754bc3589484f47f2ce49c5393e4c42525a97124a30c9ea7e16a5ed2f23e4a84f49493e52c4cc545252bc6544393d4fc2555d2d6252a689995d2d61bd1d23e4bcbd46c2d292892a8a22c5386d0fe4cce3)
(br 159
(k 8 18 0x3292f26e1664dc4dd6b1520872a4444731662f49b1450f62f58b054a6e4088c91132d2312f26ebe88fade56c9d94b0a329a1468888b12732cb993b1254e4ad865a664bc5b459a0e948a686d09b2b41b497888a7a2b41755dc5dc972225191a28e4a94e10632c4298a11a27a2b44689b29d4508108703b1e42dc1d92a2043994e1825193e0ad27a3f83fa5253443a4a0f225414e438e22b418c8d10a2dc48ca883fa7a136438a48c12624a88898a15a5193e13e33659c7f14e4086b1125a8254928491023f89892528a4655d0af5ac25d3309e8c23a8a918a5ea363164bcad93b2460b748d2513b29ce3)
(br 164
(k 8 17 0x5398213b52cac8b5829c8f534950c12044f4a58ae2223085390e1071cc2b94b1d417f15928e4ed6f29d6731e5ed1b0ad0ad10e53488a36629521ac14e2968d92907e1d4a90a923641c9394f0d61d44489e1fc5794608d88729ca912942c938a312a4f8948c7a4627ca78608b7196399470c14ec5ad3314543c2b48120e5981848d10215a4488327a2665484b94a11e5a8928b514a658859161c659871846c8f2249f12526632c46cb520e43c4590e0b714a4f50b1662bcaf94710b4dc4d88d8478af16657d4b41c2b4408b71362bd2303ca0e5047195f29e52c53d2356425c871ac0fe2a21c4a696a4cc3aa3616a4788109b90b23c3985ed3d46c4f5273041cc8d912154304e3254bd)
(k 7 18 0x13113123c5494d2b22622844c53b21656d6f2a218423d1914b1462ce5152f12506f56d4d18d58c4bd6b12f24e5ac4f8a34cc4bc93a222ce9c8146495272cca794d11e29c9c89f2f659d3b38c24622c12a4797a2cd2f20e408a690b08597a92911272296ba89190b27c548a30b54bc4651f4dc494ac93d10b1125a9510c28d929)))))
(br 96
(br 94
(br 144
(k 7 16 0x1865144952b08fa96a084ea765d48e9230be8a59235fc9d4bc1524e923092ab23f87d4e432c5248e93f28ea597b2e614f48d630bb56449c8ea6647c474aca0e1250e22554b17f32d2f58432c5ed6124a4bca591f2764ad3712725e1dc9f87f10622c508bb11e2a4e3)
(br 149
(k 5 12 0x9d9231dc97a8a296a48b8a6e18423c599c623e4bd1b13d49c1fd31)
(br 159
(k 7 15 0x25c3d88b25e27a276b793a27a41c97a8a2469b8e307f0a4b0e5ac549254f4a29332328d83f8be85aade4e85282053325c4f89d46c4744f5234dc878e365408315c3988126e3c8ac9231764389188ea364a81fa5e2628390f13915920e48c8711f07148c951232a49d09538d7f09ea8a52d27)
(k 8 22 0x246a293329a14a0b516ea5a6224623abf927085adea59371c6a082de4e933504504b787d2945489f1231231fc9989f2be26e4cd0b2de4a8b0a4e43ca291b4f423d5552432c4952329a41c8d91f56428aa494f1490fa3b91f4645843f8ba16f1234942fe9196f31a47442d1958428285a9a13e5bd1b2be216505075244950f21c282b095121614148cb78a0a4e514aaa9227a8392523e46c276be88ea924f4b889995223eac9414c446c24638d332824c5594655d14b1594cc24e99a3223ea88e32621c6a290f4bc52454851491a9207d2663c8b312ec683caf62cab382cc918f259ca38d65345094116aa58a486589709a2cc4f8f2224b39551429e81acb5142b885d25e56539))))
(br 136
(k 7 16 0x4f8792ba9e8e34acc19750b8a5657422c7d2922b56708b1ac5182928d88e90e10e57c5d27c0b546cb895f27c3e8ad204164a30ee2bea2a7e0fa1d430c0f23e95f4cc2844921e0f2a290e13e534af87d134568528194754cc4986553f29c4fcc311638ca32a40c346c989552464aca92be23c9b8e34bc48c718cb03eabe9584f88b196a2a420e314e10e548719422d54513e2b4b3)
(br 142
(k 7 18 0x939412a26245485642464ec9f5ec54a7e52c4fc9190728c2365a8a9634879334e44fcb313f57424646ca321e27c5a89507d0ea2ccc8a7a554ac8b090b296a0a921461330692d51b2be9f8b32c2988bd8b54ac2745c453d233160eaa39772f65cc53d332b2296afac24e429e4e49e8b55850727620e9589793f24e4e4e30e343d21)
(k 8 21 0xa58bb03b9272822896e0b6978a094657c9d93304e49da824f4275072c29090208390251c4bd3b4848591610e2b4b796127c0764bd2304a8a72724bd2300b4ad25a9d92727a4dca095f27c13b2b49e93e4bc359020f22882052321c4ec8b4fc594c6848ca3ab2be93b2822822548fa6e4f52129457c978918aca4208748498aba07d4843f0a25285b84589c9191f49b8939c652852a7a9f84e8968faa484fc9094a3a81860ea5194a18c7d04647d0e25290e1e4810484464a32943caca268ad2a412525e43a462660878b7a66a48b899d4fd6114941c2dd3915a40a82598438e30be9371c6528c218c2cabe9454ec1841f1a70d44bc52a7a26e38c8d8ba2363484647194a3a82fa528c212127246dab12a4e85d15a07c1a93d2042365296b49c3ba5608f27e1521529ca365289f91618c3b871a8214a4a84f48d8952952b0952cd4d))))
(br 84
(br 81
(k 6 16 0xa59862c215611e2ac458b32342351b0ab5744cd2116116e34a224342344089fa364bc83840a4e27d2908894d5248693f29452c24e4bd1b444ed2d446d19)
(br 118
(k 6 14 0x8b0e220c888b30999862f4a58f22d24a89791e2ce4bc872420ab28a13f2728d90f59c46d594444284fcafa22214a6a5e0f256933296254b5)
(br 74
(k 5 8 0x4214924229cb715621c4fc584a725e5344485b8b0a9e61d5123529)
(br 98
(k 8 22 0x14f0c3444bf84780de5e89e6593921e47d6105e99624c1961165593f2d656c91a4e46c3785e8c212c4cd1114e30c4f4bc04123a5e92925690895a2283865823c6318613323cab065a425e94d13d3d11906930c8690a1024acad081065a661964586116125e56898a361f4bd12f24c29cc310a2362b51d0bd2941dc475211025fc308a527a838f216746c988a521e13725e4fc87ac25351924214a2f48e90b2529c83884dc51053ace2d4715349783e871142be89f92f47448d2113f4f446c908ce0a71492d46d12f4743e9551424848f44427e4ac7112917c988a5a422564297f41c87)
(br 90
(k 8 22 0x20e1c5111210814a44f08389e4685590713b2dc48ccb2f41564789089e47d59065a4241c4388d52c444444874f411626d110572943288f10d111234ab0949965e8f22220ac91aa688109f4a49d9311e419827a08ea7a42b2a53494a7e2361c437ace57c5150f11e8894b09e92b444869234bc13d2be9f95d2928890d4c487043a464ec94a4221e2469796e538868a71041bc5285590e2222364a48729c1e54b42c29427e4dc1cd1b11d0faaca221a43390e10424219cab28a4344fd1b1111a4658ad1e41a52913f21e47c1e44f0824685b894a0e46c4689b2f4bb)
(k 7 14 0x2421f425647a5e2c21234852f2dc1e4ad20e161084c486f041c7d0d456919236278790795355d1210908fa4790e0834bc48448c8d90b27a0e23c8bb584cb1611592522ec408f25683c85d89499623c1c4ab4844a53112128e525392165350713712f484874cc10e21e659394645b9750c897f464659310f29794b27a41d6b0978ad1064dd2913a464c3))))))
(k 8 24 0xb392b1270de5349c8892f449cb714604384398a9f83f8f22ac5d8c316e50891a5e0f2ae81fc2d4a70a1294284ab0c52bc658b727c3592f1371c61e4949162252b14628a59843a928881462dcb4937041d1d2053903f96e52883a525a975038956294254c30c541c5b91e5082824a4a114a1c44a8b34bc518b72249281394ec7192b2525b9610928c329eac8d8a824e451c51d395148e84e525584b1855a6626694a0e0f2939232842245fc1cc5a96e16e2d4998e22c248c8f09dab29294207928444a4e9797a32c27a38cc50628bb08726ca12924a52308e86d2842847d2ba9585093d2243a8144b52951148427c6295a12f2ce1129096a2f446c9892517a4bca092926652d593b424a9389591b1da5d4598314584478568a3a4a4c4b0a365eab22cc7904cc8f2f48d8850c54ac5988d89b3b52f0959372f5211252dca108128d19))))))
(br 135
(br 144
(br 113
(k 1 0 0x0)
(br 118
(k 5 12 0x2645d89f96a1369193546c5982365298a11b4fcb516658c524a1a462364fd2b4443d84751b24651925)
(br 143
(k 8 18 0x5042ba8d9072f4b0829d0d20e5845054324a2864ed7d0bd46cd10838e618492927092ab216e5e942a984c98a05d9392f53b14e28d1909c8b31464c8b72a44ec29450c9297aa98b6ac217a8d89e95260830446c5b4c11a2ac8c51392f23444a9512ba5e9414ec2f55f29e58c2fe8daa62be8392559402b46ca105d9532742f51b0bd20417a9d849a861468d9522a6939820a52745e84a912272304a734417c24cc1315350a50ea05d29c1d48314549455a7a16a142ae8c10c52a417cd11f449414e9e9a2304628da2562a6688aea36c689e83a9a207d2d4a95f4314314a95b511)
(br 158
(k 8 23 0x1829189da4e27249ccb95d2ca59cb195f25632e0c165ca94eca98ae2763447f15324ea093506594f2ba2d52326a3581611794d44aa3622c9598223c4c8cb0d1444a91234e4184a50439525a94113f1112c20815e5353042a5692823e89aaba4b4a70b095249ca29260b08b52a59529e2ac11b4ed9529e5284189d99609193abc94f3044d8419422368e97a11b18647452969304aea6a4942a62649d1662ac868bd5041cc2d51b1661d5112ec18f13b2949917a8d93528211b48c2ea221532942f8ce1321068da8611d2a49a89592614a5d94130422d071110c15840a55851d26a24ca91162225594528243453cbd32cc5)
(k 8 16 0x46d1d1d4a081864ea3a9d85496a4aca9826aa991b304448a112a2cc868ab2945049a861a760c12766195d46c574cb0c1494bd11d4441128d8498a732c57454ca941c23a548a09766081b43e83e9a25289a8c113240850853cc11073442a48caba528574a528a9785d274256a29832f658c91a82236132aa9492be2e61529fa761028394f16162c4589d9568e8528cb1073450d59412b41c8d860cc30fe4c8bb0bb2a5650a92466597a0a130c688524a8a362ad1d444c5)))))
(br 158
(br 104
(br 156
(k 8 16 0x91ac223e57c8582f9252ac4948710b23632e4e8539862161f47915213a6089689d4bc995642a456448d530fa2a4b8a162241325c50b23e9683ca5e2466299225e5dc3153f2be14264456ca1a362365a8c50c116e85ae2236478ac8a52625585dd715bd1d04749d09d4bd1b125514a988915342cbd08515228c8e9da12306b06b23c4ac875c4af93f26660c5752f04da4639aa62a6559450b70ac90a234a70b72d4e584bd832eeca828c8d0512d48e87d5c429d1f1da099174c515b18a55a36888b88c50518b756c9888d94e978c92be54d0d)
(br 136
(k 6 14 0x2363a8ed0730c548c988439362ccaf95b514408ab2ea3122a62ba8d992216336538f2112ac853a8a5244ac8d90b156224a92d425e664b89434c4a492523e2a4bb9455bc2ea60456d6f0c25245494e14e2dd0b099314c1)
(k 8 23 0x161274b79531560ad93a3252f15742c11224e574b79432649d09d25648d252a62dc2d4629770993044491e13a3982d48f32541099ac25d48592523476a5a123495450b895d2deac8ab1812de54d252762f51b11b0bd16f2748d881304ae93f4d40aba924fcb7b0260a3a14625e5ba1a051966ad8c08f623cb489790a2362b297864a76092a08ed4b407917ac094f2f25a4611775bc4292d0752a4c111b14a448a0a1a08312a52453ca30a929cc11661429282a53325649c5ed255a5350548b0a3e9a9832b64cc9592528621a8ea7ea88418b085d0c95d42a4a08f226446c8512f51448d2d29c2a45b91b10a4b4a2ab62465749da6611b29c9a853a764ac5e9453042568da3e14a15b29d1b16e8589f88350d31)))
(br 100
(k 8 23 0x254a91862953524a8d9825d49395d04a9829681333043d4d47697525a5749286558154d6113525aa08544a90da1e4428a111b0a704a94e5484aa169a92b17a6084ad4104cca92e2a4ac29691e24a11e46cc151425aa085d28a5d42ea5a9025c4a6a1a16f27e53c5a933256574a91690b794e574b543418a86a5a03c94e3995d1ac14e5a8fe25632c8505a87943489096a1a5bc930b7a6a2cc9598213f46d1f06595d2be2f44fd1b4bd452169885a81cc4cca75444cca4a8a11b545950992464c44987557446d1f14942ca9057465514b34441494ac8b27e03794e3996628a5e896859a8a5483986091e32d6f07311eb082868e90b584a290212f1da28c4295250c9f876a5614e3f93314a284534888a1306264c50c52f44491f0a997a85a3615b29c4bd1d2e23b4a6a1a9c8e3)
(k 8 25 0x629325349897d085a9210a2944caa6598599121324ad3f2d4294ca84cd4511e438990a715521d390a704088d29c2695b0ce264a490e10e30853a1610e42c8902348529c790a75748f80be29c871568d83309e5241cccb16e5d96a10e47ca32a42941361523c86b48c1361e499186204538871569582ac8928c46d1d17b2861328d84c9568f96a76a222f44e92d0852de2a62869a8acaa20994ad2d2742aea990212554d390af93b23a54c991024fc5489526ab082a29aac298898a8a38c29c14e2d51d26653491853a6a9f861a924b4a989aa564951b0a934a4949c81acb326a16648c810aca72116479254ad5304292b26a53a3608729cbb13532ab78e3444c1)))
(br 151
(br 113
(k 1 0 0x0)
(br 153
(k 7 20 0x64a362049c8a50969925682a5112d4a08ab5248e855a4a2745344e87511b324888ab4d44e4889122725e8528afa6a3245e846d35246a28ac9a310a4d4524c91491d5251072929c82755124a8e89695b2725ec9da8227221511344116438c92a62ac52821c6494e54cb31852f5190910838870da8891d25a1044fc43a322323c9520ab2369a9111352228395b08f50c8e9a20a9272464a7304c50cb13a2924a8609162ac274558cb31493)
(k 8 15 0x52447456c8715b15627ad627e6181269f92732579088aa2b7824d3f232ae8968ada92a984c44f4d423c9891104ca461525290712323660a3a26248d410c2a9246d3534454c60535060ab68d82ad5b4c42354508b13a8ca56186324ad8a89a2514bd13119213930422d194ac8e91111915d4c4a28d6a2227e48c52a720874d42b44e91d28a4d56b304a90548791311529c891a3a23a8888920e4795b17d13f474710a93045bcbe95328a30499345650a9a0e4c414e488968a9aba15a15a5aa721968d90756c618d1139504c90c94650d)))
(br 172
(br 60
(k 8 23 0x1c88d8a8a2205396a5e435a224c4394cc29cad23211b15c2040fa4c8c3594a88a529cc111b0c111d3444c8bb166998c208d344378bb1fc2a4688c1224868609391195145590d2f44985bca0885344196999524e85e82f53f2565484ad4d11924a5e8b323a6085a853952ae898846d114e45e888a4a2ba8e9a220e86a3e13129c48d1f13321aa0899a3a648c982ac4eaba166a2854982a48888ab272534a29192623052b05991a2724c88d99213257819cb311e5585398268a1638c08944454d2b0a5284a49412d48693b2663448c9250a5274ed)
(k 8 21 0xa93248c811e649526087f04c9432724e84ea3613246c891610da318ab3441569a92614e13254c648b51125489d15613b4e48ca1a2364ec3245b8762223040d28896a5384749927456d2507716a559a28f89c941222768e304e88892b18134421415966539822ac1a2538a311a30c4986093a16f1466094a0a888129c4e46114527424ca5112608b32a455a660a9256304445450ab3024e4a28a9344a70d12748696a09d1324445a8ab2a45990d2ec05da824e98116a2664c83895223c5998213a9c8a10c14c46897a0a723c8d84e4255149299227216a889193b42162844c9252d442c429312cc618858a73445e84c9762748c8931cc7190e11221612b4cd1b2c22ad3113a25a10a4744ea661665a823cc149498a8228a1352049891b30454a3e434574325312925e85a88911f0b542c29c854b442cc109926a474a90a517a224608a91842249d3444c4329512925d8e31513b495))
(br 81
(k 8 16 0x989192721965a91d13112646c9c99211927418c8f94e5982d48d8812469f89d12a232a0ace0b54449191b156a486091b0c921c32d5f13a2ad3500ed391262a4c90a947491a1a08ea3e6093122232411d2229989d0c95143040b4c9194869662b4a7126ba8ad8504215111ac459320a722c8709d1829d84395f2242d48e95612d5042649ca3a514868a0aa615656d1114546d1f14508d4c4a195327643423698a3a12309d4cd1d2a62d688a720b52764348e8c31828f89d1fc4742742753b1852763fa3e23e23e55a861f5410a7192a885050d11f0fa20cb6a225448960cd112509d4e42a42868d96723e5a84caea8885595e2b454cb3232768e3)
(br 179
(k 8 20 0x10b26a2de049a16b7a82214c114d2a44aca9923125246b2847873126a094d093216216a4a6a2161955b0a915b29e4949895d42c5e94d544c905e93a26a8d97638c504ed21a0994e4768b5047a1624a4c8999da6884c847a6656ca18e30f664823d5126604794e26c3a9529190b12a2ec3248597a1367687696a8d848cc509b3242a4931768389c84948d1534e4d10989a2a29510c524451411b17ca713928a5aa9a24cb689896d2d21f44c90b1b429cd110b5742acb308f1324695211b48ced1451454ccae8b52a21529a84cca716a958ed30c3141365f51b11a548771162ccc91c6888968345412945d8a916611634413a28296a9209d2a445925464b6854abe9984e53305f315514d446c46d2d32411b24a254bb2a648cad93a2ccbd0bb26aa684cc2a47d0a9534a71668884789507d204204a917a11e4e859ade1ec274bb09a8bb2a45ea36858e330487)
(k 6 16 0x528a09a22621828f97a1a296860a3a15a0c1494b514a2cc574a711b474968574a724e998a991221649992262524bb1c615a7690d)))))))
(br 131
(br 144
(br 98
(k 8 22 0x54c0ab5654b08b2a46085d8f62ba9a9112c68f8a98ab46c91813235a4ccbd09924c4cc8114ac89591596348691d2a4a085289f896932bf85d055afe50c5fd1b2ca8e855a521323a86454b17f4e4bd3441164a4a1a3a2b24e4339432f424c3a9332a4a11432a64ad111c42a6528b508705a902478c12a447422d292642a42684ca523c8268a92444a4609120c30b511d264870f22b2528265292f41e51f2a4a08e21392665282ac9d25a4c854a5207912d1d0ab05f25c488449391331e4af099294bd052a3a4a4b0aa26889c8a193511620447d331b42e94123a10e488991824f5115b425c488bb14514a13304f086328770ae144bd0f2409290c62ec4d89312f2ac8889493d28a474a38ab2a64fc126444974bc990b557ca90811fc0ee21c3f93211654ca50a924c22cbb304cb)
(br 116
(k 5 11 0x688c316a2942d49d47c57847c9d30447c9309d16a1568fa7a095b26274b5039932c08af12625d29)
(br 104
(k 7 15 0x6bc22c55a9e50488849afa0c1897294ac93a5045e91111e9785ea7e27e8d848c65d9309d51d2b1932ac15e4ba360990ea1449a92e4b45ab4a0e64982ac57d2b30c1d48915e1065991b16a5484ac8d93a1111c4b512620d394a42963053f11e57c578b71fc1fc4985596e1e459430d4116a5644351115f304644bd1c44a42dc891861324a52d0a31824e85e96a4a81e41ec99274398ab09d4cc132aca3623652d394951f)
(br 96
(k 8 21 0x8f0a9a6619f4cc5fcafa8ea58978a9a8e6584f49aaa6474ac8a9acac58998a52825648eaa20ac89797a5043a8be1961fa6614b3265453f51c378458fe33e47845b1e0febf892abebe89e95f4ac11e9185e9352fea39590a94751b274a2839839a560951fc3e8752042551b09726a5e8ac8a517a0832644e4bd22c5657b1534ac9a82f53546c9d0c30971165e89311b26413d412222a61f473025aa657c9d2251f11b0a3a365e94116903f236a38beb061864d44c9515644d51d12b50488a7e13a46d451410770832dd4734e48c7314709ea7e8d85eaf222ca08a291b4ac91b1e092a7e8d9632225049189d5fc0be4ac9d296af82794528252c998a3a46a780ae5089594a4d48ea361cc459411fcbb)
(br 73
(k 1 0 0x0)
(br 68
(k 7 17 0x2295247d3d2aa574bea2227a2748894b1962948f9021a41a4912ca5041535fc5f055a660de3882aa3b9534cc236aa9865a45089b1471365aa5228e2bc919761065fc4b89b26a5b433a3e12928e388bb23e4f44785d8ce3c9525e84f5111964c895)
(k 8 20 0x4e9320e2618b312a06d0de5484e8f22542648104e9325c4b2935184a0a7a08b2ce0cabe93a4f49a9412ca09d0ca4c88f2362044d09d1562b84ac4591b2824c88f185332a204193a4c830c9d01c0884e8361324cc2505e149274658710e42644304c8c32a41bc970e62682a49c9326945709d1060f2658c22552907f2443587513932228625438a3e2b29284b89b1fc2dc9909d1324a53d09ca5212a13a2f47147c265252d423e5e85e9862bc59a66102528389691d42dca928424444448c9513a504690ab29423a5b8a528415c0e69489e2528f854a362ac4e93209e106658750fa2ac1c49d07121c16e458871dc4d84a899a3611b1949594f282928389251362dc9d0a929e50d2909d2ac4a430d1b28a4948f94129e4189f9330951c44b88324a5fc918be12e2522751f24a23e50c5f13620d5f2842662a43c9425044c88f8a14a4912f444425412c7912915cbd0a12444389594a4347f0832bcbb)))))))
(br 141
(k 8 19 0x998474c11122045084e861a5242c3f860a924384484cd294fcb592511d574305491e4274a2a965e8a312a23a2462ce47c479532545853d1469496a0b54a44a89491e1fc57a5611204797a8592b092a3a9f89aa3e60828c37a5247c5286b23a1fc2f50b2d53100e42b69485f204918a52a42a5311e49a86b04d1824394b314868a482dc47c971312d50b2b213d42d392f42f42f4b54a410b4e49896a1d461a1a1672f44892d3142661334fc4d90e2bcc50c552c1363c8cb11e20d3d09747c5194912a549921392624344192d24a524315230c52255926a12e4e45bc9d15294813a389350fe5194747c2ad0b01ac3f92d5bc0ecaf42c5bc8593f56c5bc4e43c98a5fd471512164e8969392628f8a352c48c8e85d44e85a8feb785792e112549454a4224648224910892d454a522748eaa204ea52b38ea0a995e5a8c91822621525788f0ab5445447523e2624b5292dd0b254d1)
(br 153
(k 8 19 0x254564c908f12d1672a52913157415e649414d52314916a2f56f1534bc11ea48b30de2744d52d0fe4e4c127e0890d228c498a54d4409392a232498a3e1921453051f4ac24c5bc5844e89cade8591f1765e93f25617a598aca8a2ac42d294940d6608c32b622c8f88105a9125582ac514aea5e635490971562d6272224c12f454a6a26a8f821d35544372545594b44fc97a824e848c932d69889a89ca464c4c512528e9582749cade48d290af0af14b2f45982f4af2ad250954b42552b25216f23c8742cd10a99125144993113a4a4859d22a63a421c3153d0b54bc1264088f3042d4ad13d324304a31d254826a4e55b24a8f88f1925143f8af0ea126608aca1617d4bcc50c515953430c8d4a4d109f92f4a4558c128a2ec2251f2cd11)
(k 8 18 0xb50b304c90b27413a28cb48ea2953516927a69cafa56a08438a32a4c112343424c282868a5a728f95103e82896a4e494a1a4944ca1621612aa594f25e50c9592523c2a49786b314c910d2462ac6292b17647cb093f28a988ad90d0c508f1ac47cab0fea58558b316a2e829655ab26646492a08f85795635a962549d11d2462d48712b05795f1560ec6b1161563b886966a5824c3f91e5849508f15e4d44a86093221c9d42c42cb392f12350d29035a5204f2649d052d1f50d6f055a96a88948fe15b0bc3f8af2963049328cd104d5292244e88b15928209d4fc56ca78b747c458ab13f1fcc59234a4274754344d4a90b721a4ac6492613a4a4559352de525470c12522bc61a3a4f4e9))))
(br 134
(br 141
(br 116
(k 6 15 0xc922427c246649a29e95113d15927ca512a5a8a90b52b4204af0ea0d116a1522225a89a9a2448c947cc30c909f2945589715e8589d)
(br 104
(k 8 18 0x69276529350ad8a9a5e5349d96a5fc21454986448548ea1860d24e44084695211a619461ac2721846b29427a5b8ba22211d2353d1563c94e2e2488af1110b50b50b52243e8c603c96a539695353d13d4ec3a99216a2dcbd06b042842a6e2d2888f24ecb50b52a42952d14b079276aca720af1e4528660f21d44105e8f22784289ca962ea1611e096ab63591f4bca885a8911525443a84b10201fa7220c488f6648244af2f412c648e23c89a90a06b4f5110792762e8ac92f24614a8ea426289192f0ab1123d87506b5c41ac5647915123e388545594842e97a23a5188512f4d49d)
(br 100
(k 8 21 0x161272224ca93b2e25384f815229a658a228c48c8128a5a88ea720a29694e2b2aea6207512e2e24093b29c448c20438a32d22dc4aa621f4a90fe2256509f0a592325e658968ea538b585aca7123654b50a75753d0b71bc2047d112ad84a82eafe08f0955bc4fa620e63596a0ba0c656aba2969ca160da3145a98629a244ac86112a32c3682a698838ab25844884da5e2548f2d42725e8f614e548ad3b4048a8a6293f2de4e4a706d3b51916109129a9c89cb022d4244368a35c51f09795227c27c5342a45196a2ce5f4a68631e4528b729c2dc750b52253d09c8ad85a952b38a521c8f8a2a7a1acc50a942d11)
(k 8 21 0x4fcb53b4474ab15e32c5d8c316e0bb2d48f94a1a43aa422b4a688d26a08909f90e7681c48711229a0a23b44487121c5b89e9375445fd0b29c1127695614a27e17c9090e2dc559765485485d95b2ce4393d25e1fc1fd0b0cc53449cab47c1e45d8890ee2083c8630ed4bc6b0a710e0da09b21c893b43b4a51565196a13912e5145d92121ca6833082023d1913f2a251490871144a71693b4872a4214439560690b091e26e9884c54d2462049f0714fca921c654c189b0d223455a5e1ec358492d42a42ac4088d2d44293d1864498a8886187690e1e4bd))))
(br 144
(k 7 16 0x49c76895a46029d2b2a52323e0e2a98a98478ab88f13654a4647cc50a71da5185a8f68882544495227212288a3e5b91904a4b714aab8c512913d0b50a93152948d112a2051aa62a6528790a32a5112964ec26e8889113a94a3e053a225fc9ba3e52c9495323a9c9a22220a72a4c51da464cb0b511f4444989d0ea2048e84b9522ca5285aa7a74844891a5e1fc5d93919647cbd)
(k 8 18 0x137029664a162a48c8e313a5b8bb048cd12dc48ca92d443aae0ba5042b6af8ab28c9a8ad47c3260c957d41152a585b95314b19259a5248c8c93d1c69784a82d49d97f42cb794b13d4fc9b92f324cb0648c315a25253ab612956c9fa464aca886484e91a2a60c2a08618b713e1ec458ab4a423464a465a85b8ea8f8a90890a930c9488f99248ca0a6a74848ca592f3245492b23247c9c98a196129075126658f2244969924e48c8b70853442165a868a721e4489191963591105a86896e16a648bd1756048929e0d14ed390ea2520f224424ccb08f2d4c90b54444a42d511344c50a90b5444ed1291da4e8948c92724c53d0a5a9e13a5b9c6978ad9352761069c93d296020c893449d88b2345689116f22225e968911261129c8a932416e448d6948751392742d4ed07538ca3042d49324569512620de15a16a64a9a14f3245ea5e948cb2d65742a4ed25527)))
(br 150
(br 144
(k 1 0 0x0)
(br 151
(k 1 0 0x0)
(br 81
(k 1 0 0x0)
(br 116
(k 1 0 0x0)
(br 133
(br 140
(k 5 7 0x13512b29c9f1562ec122628294c12649c8bb2a4514b3)
(br 104
(k 8 16 0x4942ad6126e4c46551b2fa2369482dc9911f23410a4c9922a69484cabe1291292749908f31423cb5099252a68528992922ac5246d0ab56cb711f15363c3ba36a58af9712fa14a11e498b72b614e8da966089284955f2ae9e94d08d4a457d590a746d671ac13a0d6248591122a4a50d22342a45fca718a0fe4f96f26414e6086923a5a929156132304b321c2a49487b14a27c5fcb78a514d1253245116f4ec2a4429322245bd2914b03b2f627d1b47c47448d290a52a4ab8ab932494652dc2a44f44f549282474990ba6089d05386b2dc5489313a5582645245a8912a2a696e474549292bc95)
(k 7 21 0x2561fcb789f32c5689596e46c9c8a984492a5984a4b312a2724791b1ac4a5350929292cc54a96648870a69490ea1929e91d1cc4e8b886485057114ac793b13a4dc1bd570995349509b992af812acf93e9891f4ac5346491d52c54c145265672ae9590e1322a69582366492a112ac864a962e257d3d13ea495210e03aa9646cb088729aa492a5649b91f4d421c4f859a7a2a5393040af90e4c52b1392a4c1296324c5)))
(k 1 0 0x0))))))
(br 136
(br 141
(br 104
(k 8 18 0xab089234308af28a2647685598614e2bc23e618f215e4ccc516e10a2943994d15610a2e8628b38ba2ee2dc4294e0f250a721122ad5d2d41e414e3c93216a3021d44f8a51422d4a717456c29d551422d46550b5742d57130416a1ac9f94e132628ed0b52ac94a8a9e8234534b5142538514c11563a8ed2a42d408f4e4b516e25c4c8a290a538a28558f20cca905b94e3a85382653d2a4ab8b50b5174c509e83c85d15b5755713d4cc5a94e1471ad710a747cc109c96a174bea523b52f0b705496e3248928a16e28a25c8d29c2345b805e4489f27e1fcb708912450a3e5a853846912292a68a912e94853899112608ed28c47c294ae94e2ba858ab302192b4864a8a10a619d22ba4dc14a8e84f96a1348f87d51cb68538b50a73040da539122ad3d0c115614e3a8af4cc2469ea5209960c4489b1862bc4f84cb2a1321d4a92521b45a8b4956628368a93b521)
(br 100
(k 7 18 0x47d3d18218216a8f82d53d314518894fc21c9ea6a1491f44fca328e4ac27a4c9331314a495a5e2ce4bd350be9326284fc4fc5f33e2a24fa9a2a2b795b08f5f42d416a47899314315454f42d55d0a713d4fc29d67053b3e4f8974cc2deb393f0b38da1c44c93f3149788d4a410ca321c21c21c25ca32fe17c5144d53f4bc4bcaf29c75026cc187d08d20d3f13e5392f0794ad1f0a742ca9)
(br 116
(k 5 15 0x29cb69450a91b51f30c3b86195a4f4948750fe0a726e3f92327c858af)
(br 118
(k 7 17 0xa71222344288914a4e4164990a502ad451c44889f18323c1b4a70ce43890932548284a703c9421b4b888127a4e49f03889b11e0ae3389f21ca90978b3a7a2465492126c991310f20daac887044ade2b259c79242549565a8242d48a11b41b4ab2721048e8369671424c823ca5544a30368a10be1324496a4844849115257855805ab795d32649c4dc9b2d44857d0ea4c9960a54844fc4b8368f24c8a927a5d8264b52a2514428a912228cad)
(br 86
(k 5 11 0xc105384093e5a8992a43a8f24d411a5494612e6286b)
(br 98
(k 8 18 0x528ab47444859c994f44e4a112208f0dab38a51564d44cd210872044a53d0852245345651d32a1d45345a861266b3844a7a6087d05389096a8e88d0fa29a9f80ecb52ea2b65388d0fa9e8ab2649f0ab0ab0a52653d16d1234bcc31455f41322ad2107d5a42d885474a6854ca725614e1332649b8ab0908c14cc40aae03e4c4b50e609aa9a3687d29d9f13516a858ac85aa7ab793e0a227c4c8c363c0ae0d8a697d2ec27ac396b0fa30c850573041f4990b520499a7e0fa0fa5a85aa3a16a9088eada244136538c31b52f21ca911d1933046b)
(k 8 18 0x27c4c912040a423a87d13f56c4fc570348ba1f44f46d25e5283e89f18c2943687d0ae9a94e27a8582649f1dc5d81321323e89f1e40ae3a9a94842663083ea7a1d48729c2429f84289e9211f4870ee2842423ca3e5d82a68fab60fa9e9460a329c2ec1e44088f29c870a327c428c3224a90612424f4618b71462ba04790ea49210ab32c8f89f82f28ca92242246b05f02d90e13d21c1348d4c4519521529089f89f90e28ca389ea5e26e4fca148c1e423a4394d25247c21d3d11a2dca91b452823c51146574908b710211a26c7922427c2a52111a4884f890a7a47c9594d304a706f14e0da1f44fca882b8be4283ea92484124990ce43853a3e5d8378bb42cb5)))))))
(br 144
(k 8 19 0xeaae94547c1522cc919371ccbb0a732c9989b8cb4bc4dc1023aa3e9589281f4a288147c47951574be91d0bb0fa99a4e26e15222c9315347c5d94a25e14e479c60618f6bd8609962ec29ca915347c4748f8c35b41969ea6609747454a5e14e2a43e89ba3a9586094111d2a5271222a62d248c8fa665e423e549862aa3e8da6285985ba460c115e2a523116182a98b292927a2ad2b3143f89584da7a5748e94e1824ad331530731532ad5d1430e23e855a6628662894a568f9a227e5a4504252959454fc3d8890a95a44b98a12b2a5230bb2bc48ccb1667685492b2a24cc948af1962523a9d22462729f89b8af8e62acbb17b054af626d3d2ba26e5592b12516e1ecbb0811c51f057d1f2b22a55326612b15e4cc9fa7a27a4d8a392b5745da465382a45d8cb48c608ab13262809c94264cc54dd231471765393347448c548bb15d5848f9430cb5144acab3b4b5)
(br 153
(br 96
(k 7 17 0x14e48c13f264afa3e2a64fd6b20427e16c35a3e9b82053f32c2b64bc2f87f2be6893f26a08b29cb31962b8bb1670af90e408b39494dc54c9ba7a8581524f82a62f86593e5ad5f34e40a164fd2b027d2b16f02a5570a6cf89aade4f90e16a0c6474870fa68a162be358a325e4789788f49c21ce3)
(k 8 18 0x5788f93219226e264c3145314558bb25625e93868a164285142a69e8a9a8a858ab2145d94210b324718bb1563148f94a11f2cc49848c94ab6648499964ac5d8c5016c933449a92b1c63152704795e8584f50b1a2246b38a31862cc6493f25e4395212315223e9785993549c9590b3241669190e18a42c51ace4881525199221c15262a5e4ac85aa225e23c22cc52b42bc344344af87f21c2a44293e15e3584f96685823d230ab13e5795f4f450d1f0539371568f88f15f1fc4f9463162a4b589f04c91660d1f1a29f84f44f4ab23c59834455a7a57829c7910e4f867c8f2bab391f27e95854d1f11f29c9f9294bc11297a4e5a82525356f24e29a5489fa7a5449596a13f2d55d0c95144fcad10215229c4792930c14e549962bce9))
(k 7 15 0x890a48f630455a8611a1128f9a216630494aea1663586595b48c3a85a819d53264578a11a2768e303055d24aad8d109b196768a98ed4a44fc1d4ed26a2cd6b4bc0449a2264a89452d6859522bc3c88519208942cb50b54a4e9))))
(br 156
(k 8 22 0x26607747cd111653c4953529211b2dc4c9610c911b3446704ba4a3e8515272cc499531254ad3d2322be53c8d8988d10a3a361a293a9254c4952b2529e8f207d1825e8c495325268894a562be5fd4b2324d45d1310a50a9204c114e2ac5789496a13e2d51b0d1324e906f0b50d152d4f16f6bc4f95f092abe47494a7a5fc8705a81e52b325331333a49889998257447c64c92a6e1f44684e91b5bc4dc4397f11a4f51d2c24a4959a226a3a57112b13a5bc53cad28e5143f8af2ae4f4262c68ad10e4f5af31e5fd535650b2ce4bc51921)
(br 144
(k 5 10 0x2dc5045b84889908f2752512f50c2dd3f49cbd14604794e9193728649499893a564bcc1)
(br 159
(k 1 1 0x127)
(br 133
(br 141
(br 104
(k 8 16 0x5c4a68a88c14d44d5591592928e9330338a913aa889196a09d4d44d4bd13e6089ea3a192264b391d57426aa892513aac81ed255d4950ba01529e9825751d14d5f4baa9259c4745aab2112648f209947c156ae853a963c827c7959c59c5b8acade11d3049f1562bcba82f57508d5348e96a4a859c9f0c12b2bf8af24e9e829d4d23a14e9e8892a53104084aa3a274929311124f88f11a264648ab3a45d41ad4b05bade11e9387b1532ce16e5583598f23c5ccaf52cb51232742244e9523a529)
(k 8 17 0x2ba28a574a593d524a912928a0daa586b12264847ca92541d4534a52622a43793d0d652c29c8e92a1f49980eab3a6a2644394d23a15d29a54a32119574a28c95644cc4f87f4f5493042a24749ea522944396a0950954d5670c10bb28a4cc4b84b8b7a9621c8f0b518221c9f59d310c94742625aaea2e20478fac79824c53d07907f264448c92841929895213d4945bd334a44cc27ca88a92bab7a325e81452144084faba25ca58871925392526623c558af4d4e9))
(br 147
(k 8 17 0x9594517a2ac265611962c234498891132141304a5494304a90a94745145445e4c15345442cc264d154d2514d2a428a4aae21828e892813a249822445a8ab2a6a09315244dc29eaba824c53552c29292898860a4a1823a92a24a9a89289e174c916109a89a8baac24cd493045852312b534aea825141d4a905a996988608524c126ab093115668816a26aab9825754126226a2a2548b524a4c4d12dd3d09506492a6585483593d3443240ba5a9a2ba96e9483689a952574a282564e92623a274244d127cc108d4c41d4608a913a528a292e32c304c90c2a6a26a5b95a13e23c304a68a52dc64a9213a578a69292d4e9)
(k 8 18 0x574a8846a622d24e8a91512944b88923c6285749513114a08b2d54b14b25c59a4a25254992064aa29290a16a2f4a1059a4a284a282d42bc4589f28a98a4a252b0892aae6488ea825349904e945282535590b52549295a0c92a6514a6a922d6192584b594d23d3114f09296129aa7a929a8344a6a4a262ac93d57c5849a89d4744ac9e85352b57c9a94b504064ad2a4a4a2d24c4d126a26ea0ade6085a4a988f304b0860ad60ca98254d61054d8326a60aae10e9285995a3255915e8c825cc12be344478959960ea5584495f2565bc5496a2bce9)))
(k 4 12 0x22c9b66d2f574b494516e49527097a4e6092b))))))))))))
(br 132
(br 93
(br 118
(k 8 24 0xa12424b4998254652be444a9a622ac5189b12e2cca39320952649c8cb1668588895236c2225991a11716628499222678c3011a3617c8a96e19613f4851b28e42c6d92212615214648a3630c28ccb216097244950a68f25248c8a1264ad09119625ca688d8d614b2665d51b0b30e60ad49c7b16e4892a0fe1ec4c4358b3142a59320a1a36509415641fc5aa7a36c5497a1272b426652c9d13709990b4dca0ad68a94327a4fc4cd3124226e9390d32c5b842cab44415ea68509322662669a91125c05f4d53f24e244445213262ca25c65ad227ebb93720c10aa184192a19c5349a91125c5e9174c427a8b99d21a5542a648a6a28a2d499a9a29a2653f09990a27e4194525c5113129a25c430ab0c651818c8594d4dc5353f296262519591174cd1546cb1)
(br 106
(br 109
(k 8 18 0x48c492862342dc50523216234951412742d69990729a20e5e90b4d435a3f91f4e418429cbd4c4282ba94d2da1552902546414145c2dd2912342c9d07218c3f82751721648d5d0ab53427e8b9232341062793f23e2ac3187f21625c4cca195e5e848cb7286909221551232529a93323e2aa90844afa4949d29a3882449d2ba5347912324a26604e10490a462f519046a664955f20e24631e47c5f2622ba8b891ace2828392550c1fd290999392cc9892316b13a4885797a15511a538fe8593213a252a18a1a6a0915b4ae85195d26aa688383fa865e8519329184fd2957c4a4afa6628603f8ee9a8a359c16c711432c620d5f3268b8a689709fa4645c558bd1f449a322864d4998a691213a948a192e4c4286919312fa2e850c7f1321cc4e88316625cbd42cb1)
(br 133
(br 139
(k 7 11 0x3791b0a58cb1bc87286254584488448999824a8624c11742cc9988321d6b05d0af13a1dc4d8ad0f2378b586f0ee50cc79225f826cb313a18c1669689d2a45142f444b2a1dc3783b89d0c66792917462420cbd2e2534318a916660962286286398831452cc67d3305726612ab18b319e1825face64535)
(br 94
(k 8 18 0x9a184544609710ca574892521662240a260925312051305712521a4b088d2542555109509d1444b97d11a48ace1752525752326416ca904aace29259c911e42344c4468d1b2291892a8e21c5c57d16e2924cc578439829a8246b49352524c4950650a2c897d17454848d531520ba488254915247952c0e6262419271664cc495675ac2fa5148c86e4cc9b9430a6a6e0cea594f26632ca1b4615e5d45148c50d71125292af84956711b48c4197b166a392911f0ba0ba939291291455f45d4a687a0ee3c85148c0f51915d24a246ba92751c5d45157d1455ad8f54c6444dd691331944cd0f14905148c99ace0fa225194d4b1)
(k 8 19 0x4e94d09556413c8714e4c44881941456925a4a8cf050d7117b53467a1e28a9bab29a82bc4f2a62f699877014527254afa92a585344d11a2b444487182ba848d831e43044c4969626a4a882fa461ecbf12d16221c9996f16f46c54cbb92312e1dc3d848a9e0a9524568be10e37a6a0571224a9530ee62d0f2be2522e8cf0c11225f8918f2b38a489a8c113143c26694a9e14d2a4af2543049997e1e48b0a191f030926235592545d51126252c0dc464949255bc9385f19e06ebd8490955a42a4651251435fc4aa1e588a78a78922fa8f84b54343c5ec87a2243859c5f8ac99e48c579110cb53d3313349c4cc28a8aa485894f13343c5346792956429a60889162b389483e88d514bf4d4b3)))
(br 145
(br 84
(k 8 19 0x988a3931266969290a3a5a32a98961252c88c8b061121445148d2c2ba8ba95d28a4d4968c118446430426a5a5748692915a23452430445d0f56c2cd1f08d4a53128c2544a441c9926a2f4615640ea328998c4a3e0ea989474b4710a312907a266b3a5a2b45e88d244166469752ba56511107086234289110be1d40cc2f8752ce4a8bd18928c7909909d4fc4994f1222545182748316e1dc3f891136254498b295512a3aa8e083274498916b42f4c88654a458c2eaa7a660954a4a78b751d2d05e95e4b55d05b94b51c838bfa364fd0d21e908279190a38b32644651726a4e88b9351941e55d09d12a1e89114d1224844c8c48aa4c42a698a6651d2d18d0894b5290ae8de2969891b03626a1486114d60c4c4969322ea53483a8e28e4c43a85d55553496a528684d90f15e2743c8448fe087af64fc832645f4912f4b1)
(br 94
(br 88
(k 8 19 0x6317d69292242a091f28e13f5a4be9430d494707f58c4e94926c3193f50426c65266b683f8cf28643c9093365c02350c7f1430564cc3f8c65ac83af611f26c1f47f14928abd89d1541cc0fe41c9bab610756c4b96b2ca679212b2b484a8ca20e20eadb222d6a085242f97d56c9990f514262535694a535145252504909470aa2744c8292923c8578124a3afe2fa6793f16cc183c8496b42f84888214719ea48a5a6667c7513343c50d2149c4cc8d94313f51c578a393647d19)
(k 8 19 0x28213624a0995b56124e4a4658358cb5049126214f274c114950c26c8916ea58694468c2274505751750f61123181d03aa825d56126a04eada0754109d4d5671412ea9881749a9275043d8ad8c61a4948a0aead28bd8ada6a5d59107b2ca26eb38b3a5252cb707d24e3c9225640fe308492641352bc8793327e29c6317549c4fcb723e6092a28605f26493a8e4d425cbc8990773047f1272524d53f13553c2fe939972324d56504ca329990f0bf9072644d8c133d21))
(br 89
(k 8 18 0x3789392a24c49c8ca6223449c8c828c29c99a322096d2d250d411332344d89393312728c8ca6226214693a1e2824c5450a396528a8c8b2a4e5742690d2fe4b410575252252a1a424c856a2222e5ec9f9490bd89947c519361466792116d10d58d292662b643c9294312d53426d291655ed3528e0bf45c2fd4d0890ca2644e99e1464cd410a360c4d82f8cb4a4a3a4e266274a6899a6a2b48f92128619686947464b10be8a32425944e8908ea22e87a4e16245d3514310f49d2d14d266a384fd3315e0fa5fa3247cc1)
(br 44
(k 6 14 0x4aa1a2864c93509a92a2fc265174c4349612221c43c82dca30de24c4682dc9552c254bf19e274292518c626491021e8bab62645b92d27e47ca392a608968c113a1ec3c89121a69c1074b48692a948cf0c145d21)
(k 8 22 0x4894623e608bf0a32b43c88d0a326c1845fa1a30612728c8c8219368b8a6a8e14d20e86a5223e28e574a19495353f041d6745c87a6a1360fa8388516d244448970ce1222749286712e9a99e5889a896a5224e86867a8e9085781d5830c69397b17b47c1e48d14729a5b85882fa4e2dca5a5226e49ca58589670f22243494f13143d5b26647c4c8578bf23e1384491a08d162b6a0e12949c7b45c4340b14349b9454a45103a2142651f26628ebda7e2d22d23d83f9122b6288ae8ca1123c88d03eac24c83a90f5941d51f50c2c4248448510ca4b483a521696053315b534a088d4d42b6286ae92d26a8b8b727e51c4d5333042742742c64e96e948b2b0618c4a50d22e09114327529129434b10af5744a479147127434990b73044d53348495)))))
(br 141
(br 94
(k 7 16 0xb122448899aa64c447c11258899a420913055311f58c5305898239839a9611a1ec9505b53f0fc5596b04e27ea98b195347c4fcaf14317422c6f20d471470b4a0e3052107f22451d4d2dc0fa5888c82784e50ca9a7e0e6b786f1210b1514465332a65783d84f1a456c5bd333044cc890c111210e83890a66548ac8988895450f4d450c2a49b88711a49d6b12a266be899a6a0e6a58145514842425a5434a517)
(k 8 18 0x5592717e47c9f93926228ea6820c910a58bf2453526226a60828c559121129482450d144609628b88ba422422644b88511716e21c2dd35304a684e91a1e4244ad11228e54c4493115354454d354348b0c8a6a2744d4544a38a316b45d914344343d26626a27521060a222223041ec0ac13cad4fc3050f0a43054d4d44a45e5352ba9085b894a6a182a68be21e5748909107a8688b83189d4d428e48a1a28841932b488890d10d4847915122e4449a91a4a81fc87a1a47c9488d2224cc09120d9f21e5149988d16d21d071461752342c451a6628e8691f03ba6a87891224ae8464488a311a1463c9121124a95a48406f21c4a95a57448856ace23e58820e48a8e86886a1e4845f0af26a1bc2864d5211129f90f2742c445c51d211472669a93a5743f8a3304a9))
(k 8 19 0x9395b2b22dc5490710721ea882bea8a4e4b49093712715c2cd170cf41d3507f0512dc679590de9482653f17a56c4c42b4544b144443d3510f1bd1704f4dd43038ad6091255432aa4448c89aaa65042eaa48bf28260d270a917d22254d272ce53421c5357b4d42fd4725a306949660b5a1e2d2a1a6a584ba94d26252426a93aa651c9497a24e2a68c8a997a534a18a947c49c58d7d28e4d48892d48447c545292821525e84a5112822f48f94750c1414b4a3a8622c5e8a1af6152a89114842522c460ad24b4184b314b17e67814831af21c52111a2a42fd114d50707913f21c33ca30cf07324e2bc418a5916b58bf137196908a48a917a6b458a9a10e10e1522f4b15ac5f896a42ba84b45f8bd5ac32d67242d0857a863782fa939162e8468c49522b49392a19e32eb58839a73122d667ace2d65248cb3e0c152d4d0aface29687a862ce50d214d4146548448b12b51145d33)))))
(br 96
(br 113
(k 7 16 0x5490e1652b651d4330c4c82465489716c286b894b48420ca31220a921c5088308757c7f1328f8588c608a95250d1f11f30c50cb14cc4f4266889452a44cd4311f4fc50c56a46286908438b14b51709513a05114d1749513a10a4ca3e5b84394f4d4534a184b4395a414c91123065122bf82e8ea2742cd432641d4a303f93d2542152105d28c4e96e0ba2747b0912b527)
(br 141
(br 94
(br 154
(k 8 16 0xb783292a2844e89b890ad256c2ba4a8a11fc274589222922848c8b39171bc4ea660fe2449089563c750a71312321443f8955bc0d09d14e13858826ea3a422c499ade548a695b07f24224414931232158159332425a4c306c5210aca104f0b72743f89112e0d250afa04a27a4cd212a4284ad4fc2b20feb394b56c1fd330871bc85a8a0ca116194751375744b85896928ea28ad1492442923a8911674cc3d09707abe853a321125495e17754cb282a54904354c5a53d59c42d230b39532e65ad331532caa2899a4658899a9a1195245a53d15aac854d3d15941d3f085acea189e8a112a0f691a962a6634a189d4850f)
(k 8 15 0x2c44f5211bca901447320c508b1a4e27247c9eaa60b14f49f9391455b49395227a2c4c32662ca2fe3f89095e47c9393917d1454853f29a8ca8e1471474dca991f16f2dc8793f30ab4826ea39275a45bb722b28c84a942a18b394314327e49cb110752c43857a420fe286a392707f0cc1f8a38ba023106a395e2864a8875fc50c50caf56c2bd330a48a956c90a1e9189e828962296b78a38aea7a5bc9389ea2e2445a54b2bc284b7ace133286b394b2fa13a9e89e96e8785fd231651741758921c5745c4b147d0b))
(k 8 18 0xb10e20912c4630f642c43a2e16f2248b850a16444990538ea1f42757103883296222c770ad962488af1421462b44e98629d174d449c1d41d427487144618bf4d45a4290871945ac145432221220a25b44bad2664d2a6a29a13a5c48b94d4d4268ca1694d44d49d04d50d21041813c8345c388b7242b489a92e32a4387a5881d418c5d4444e9422861f42b29e82ea864444f52745c992545f451d212ba0a29e94d1460a24a8518ea065694565552fa1d41f51959413a8b84e94551c0984fd4727a9088b8892fa2750f1462fa0ee9988c8fe5741fca313f43c57499a4223217e4eada919622da664438a306525421c20c53873274579990fe28c13c7d09d2e26186507d061274519623a8518871a5350448a11320a47d03a9162243e87a0ea2843e92a8884d4752b4a9))
(br 78
(br 94
(k 7 16 0x13f41c9ba668b8a48a9282485432724549291f1350418aa4d4a59214cd2702c51728e504198b590e998a3a3e1ad1915b19e1254fc25ccf2d64e432cb14642c527067ac24e46f0838aa8794313f16213c4850f2a48fa460c4ac29e92512a4e410e3984595328a418a7966b582791f51c14952c9548c0ba10e3a8a1925194830d210e24a418ce25cb142c12a3b9532960f61993d11610cb7)
(k 8 19 0x2ba8b82fc2fc8b1260be438cb0fa1065381fa1e54ab210f23249c83838a4a20e9088b19e9a8a18a312a20ea0a2e26645c41ca9246d08242879270cb2a4839254d45bd172c2ca8a18439521162a50712a5858905accf32ca0899a4242cb09255f409542c8fa86494b0ae20a1867a0e8b9254d42548b9161a73125fd352322a4b0a42b28ea024d2720ea08a90930de8b84cd1921e56c8f9431212a5230a0a925150b264b309a92a1354cc5c44d47512745c4392aa182fa16051a6a48c9b9532320eea1a2e42ccb12311f50c3064556b45c22e6653541c48d5313351c50d0b2a409a8c24189a8ee91820cac89eaca54854a6aa189716e28641c50c8316e4a843c5484aa2ea1a162784dc4b8834d42169aad29284d52723e0ea85851490a864d52312514548d7107507e42c8799621e32c85a2e1174d5072ccb1))
(br 57
(br 162
(k 8 20 0x16201044f2648b9622849a891126504289110264632c44887b2165988b1f41168b8ba1962163f82451725aa18859660652c4b28a1222548918b3a5a9a92a14e50c0928b96212a548488a32cc4d1431674d459d0b2920fe9f89f87d1625484a9162162a4a3a7a15226816254a4647d2104a96228e46499216598ea26a26a1628c8a94cca385387d1522dc3a89112a91820cb10fa244246a093528e4a8510994f421d1942c1fc8585505d4f490915284bd)
(k 8 18 0x9511922249caf93f24614d48c4fca328ea7a6612d2a42852317a57c4b51947c1fcb6899a324d4c30a32924d49096e05ea3e2bd7b11f30cc39832ce45c9396f27aa18b39432be12a93893a966582e8588a4952998a112622c57ca796f0cb1fca192a17a0ce2d65e89332650c50c371964a84a8feb485885896633c9116f23e2a46787f21d0b1171122a4308a693d2168888b8a6a8607f26626696a9a4f4be8a324232c8895211f00c338cb174b108b91104d524b110e142504589112542ba91a423a815e3a917222858cf28e9a81d48b8c34d44cc2e8cb2648b08ba661624cd4319624632d2716e4d42dd470b115330664ca18b122ac489e8b14cc4382bc956f44cc588a228e4d449d495bd0b2f537))
(k 8 19 0x2f628632d1729633c909472de4f413250c952da4653312149c22e44465a6624ea183e8588ea0ea5688c9324d5232a44cc17437a2e2dca594726a5e854826450a7a50c4897a1234d48b84197a0bcaf85e95e2be2f92a2fc4d51142c2c44a859c750548ea1662468b92a58a5a28e9e84c84ca160992c4a91163e84c858a162e858a4212a21c1f40ee4aa2e2a4b105d0741864a8a90b41d4cf4d42964cc8b9314d4154578918c6a18991592420ce25cb146426a4381ec879662bca092a10e5383d9420992c4cf17d4f50b1472425497a1215c42fd4d26a0874d450c3a92717448d210832a4508a71461ec2c4c311705d48ca390b264950549212b24c8cb22c06f2c5172424d4a087b19e21c7d08324630c3186b16b0ac4c84a9961bc42c9a90e1ec3e88593312148ca713322c1ec2553d0fa22c37889242508224379622845388b2a4bd4dc65)))))
(br 90
(br 88
(br 109
(k 1 0 0x0)
(br 94
(k 6 14 0x10709b06707226d0712e12916d435070e60a84947f24e1dd1b48c4942712324a378a390714c4844b03c9322e846c630359321947f0892a43b83f92a27456443c919124549284320e4d88b90f24e494999235accb)
(br 84
(k 8 17 0x13d0b74dc48d1b0bf41ca289a0741fc1e50f0de2fc2b88d8ee46848c9992718c838fa28e50c26628691a9a2647327a04f549224999070be39a2208d1cd290b72862868390f0a389a1c450c7d27a8d8ae9f82147d28e3281e95611a10f48c48d932a2a693d0cb1bc2344553d0fa43d1145c5944448d93d5f4b693148414d146a19151cc32891996246838a6a522ad2d09ba8e22a265591464a427e5ec938b1a62a6859cb9979534bf8bf21e4849895b46c4b50748d0d)
(k 8 19 0x9b1225ba9a86887826c93a7e47c49d3d2628692946c2754308692948d070910fa2351106f04e99630d0d2922a288b0a10d26c4889d1312525245ba3612346ca308d30c48c51a8642c146918869366593f5c445c19e83a462da8d911484928af89196e29a03fab2a391f25243d1b26642c655431964448908945410d11b26448d0721c428888fe2ac8909b175170852424a42e8cb10d2dc049c7f21e5ba9a26443a1a21e8d94348c48c46c9190a265170b710d30d071444b4b693d03b91b2b6918732d621c83a1a20e558be10d2224287125c95))))
(br 76
(k 8 21 0x20eb58cf01c49519e1c88956411a4f42e92a2b51104489e8894445092a318938de16e4cc24e949165648888d93a9082522ea9a674bd92d0594845682347124ec685f1212252302548927a1bc9b095236938458a32520a323e5048948cb74341746591b42c06501342449b46cb087348d6514415c5f5345652d20e2465692121a05ba7e0ae8895a0cb10e485230a341d0d05b92a46a5216e1bc17c4da229e9520721bc2b413a5210b5049d0a92166582744109b2924844e8635142448d09124254a46216112398a4a7a48456a2228249d0d2cc2462889189389196e51d312b21cc950938de2dd3d0938d61fc4e8358e62e89185d28443450c3f94227232d412b2123254255411447910d21c52c4384210e5045048b1272cc4102114313a0be5b9122cc4a4cb2660a20842244101450a4213a252908791232cc439225e8db)
(br 94
(k 7 13 0x2a62469093308b07b27e1fc9520e1051b1b60a2484125070824e4508db14d04148c48d3914142c508db2dc89045ca120e4847b1e42528385ba365485343592325221ca08650734841e53913a4499612732c0e66589896e0e69193348432c870cb1e423651c858c61cc99853ccb13a13f1251b0e64852309707f1ec3985f1749509d1562865ba0e36c91)
(k 8 22 0x12e48838898a462b248c28891a0e8b92a22c434b30298894c4338599220b34c4ad16e54845cad1662dd0b06f09d0fa9089f891087484468ab107144234b72a432c9291708d1c42468b85f91a488ee0e208d8baa46469128b9211224949501690e23409521c67a465696620e86a5212a0f6568b728422e1165b88d4a4a49650c62845d0ab0389560ad1a44cca888d90f124ce93d2349513d48449c349168b8a98468925989f88d0871444dc8589491a114a2810c2f90e28d1b08d0e2288ae03b8e229c4a88921c9e82b238a9a41c468a21f4731491bc1341447315a0854f4568a315c1cc8d30c116a485188d08d4f4570e65b8c19152ac20e48c69484a90ad1212dc6794208b30c859531741345242344a8e60e65997e17e248cf16e484559228884a8be84aa468b8a196e4fc21cb308b13d05fa9a4f53309548d1715a2cd1121aa08db))))
(br 101
(br 88
(k 7 15 0x20e0fa2e841a461522463f9120f42a84489207d1fc45c6f07f46c9190d24418c2995a0fa143124911dc19446c868a24a818c891324648588399e1221a90e10b2460ba93814a6a41c17ca920c3581392a4e82164e90d0e64887d1062242589f848c6313c950955640e4990de5983791507309244859c891fc4fd0724627e5348b92733c1fc9aa1615b48c274cf20e22446c6f0ae5cc3990d43c9b)
(k 8 21 0x9b08717526c610a21045b8b309125c2a852c8b9225682449b0ca2dc2a83195a2e84a4891660c6438511f43a85685d1a403d2b48c9212445b8a71ac2425382488726d3d121272023a42939670871548589aa321125b92221eac82ea7a4e824e18c912b44e8a723242c790249121220921489a889504092b48fe9f82c2248894fca68a214e2dc2a84ba160e63f89e0ee25c5b82489d2250f04885215c39824a823489185d19409248943096286ac8f24a8328b5885a462dd412320de1232164390f59c791230f249c3f8b72546a450c6f0938a25ba7a25250450499a46ac8143465336341bd3d05f58d58420a5219e0ca5152908450d410a1912246b0931232b8a420a58f2948949664644d84193a2dc9126448c2c2918a2a0e5d52111245445d51123242988911315344853d2164d4a9))
(br 91
(k 7 16 0x18c89254858868a08922741ac5348926211a1d94352d2304489542d3d08301e92946ca194118c5a40ee2493121628ace52c9110f28a28aa984d43d92346ca9841a164a84aa96508a90bda8609fa5258c8917d2528389faa628a9a93114748d1b135252c48a18b793f13f67c9895124ea3ac224614e524a085f1cd4b07b4952109d0e64fc27ea984e87f2862bd872fa484275292c6918a784ea86838571292acdb)
(br 131
(k 8 22 0x9aa522acbd89aa4243c184a189092551c121282ac87f0a651d4312c2529094928a45c4e8552d62e84a84959b0a7ab62549295a59c2cc9d0ab45c8796224a28454a7a0aaa09214d5330ad9423d8b6833a6a5fc4d45d28615aa387b0b118626613a24292afa1912c4ad07f22448a6a16d242618ad28a2449b0391214d4a90c1b3663c0922855961d434fc2645bd430f6224be828ea1ad2298831522664a5732bc51c4a53f2668f8999492ba20cb294343d1b0dba660334cc59a6a51ca096313510d4b1212ce1e4a0891132234b884aa2e50c1454d4989712ba484308ce1e45089932e21ea18ca132548a596d22e06322e2c449152578248a913c11a589652420769aa1e8d8a596d252b080a2962a5ab65a42b4914d43c8a926247c949471328685883392119143443490ac224a508915157b0264b12c22848d2420ee548588ba1422c49b275230a111a5bcb083f9622a4274991432acdb)
(br 86
(k 8 14 0x50cab47c43c4542aca18a62cd3345c50d2706314764c3387b25229a9a8b312926ea19392d68590d0b11522d24cc9390d26e4e40c2245291422c41d0d623247d6b1252312316f0892de508aca461428a84b83a2463d8a58d63c88793f2525449a8570f652c871431860352a44888921c55a6209111a1fc4913615c1d8ab14310e21e2789fa660894d4a390d246378a49450771d47f25c076494a28fe5a44881bac64cd1510d47cb103f89989a827a7e1fc631590ce5443325cb1055912488991311e42447b2551b)
(k 8 17 0x2421231062353f24459cac88327a4842749543c0fc9094e24e3788b831a923f89708fa4243ca892717510443c8fb160828b93502892162d3f13f0fe12a318c315c4d49e92120ca115e0399362a607543232232b28ad93a91891a5236c594ba89d0b35145bd711b64a50b1531311668593749c10e07950c5091a2524d83c9524652307926285885a7a1452529193347c2869489892354cdb10f49d3921a08ca4204e588a151c42d4d089121175291222423d84ea2e21614493a620912628b89723224e50c50c8923e286c78832a6a38a91bc162448722ea28e2494512218f514618fe07f5c4b3831a9a858a2856c9b02185d2c44d1495654315b5b45492143c46487a66026a32285470d620c9397324a4dca1a7e15e45c9f9314a52346c99)))))))))
(br 96
(br 113
(br 139
(k 6 11 0x13d56d2717b4fc998b489384b4a928d7b12711f4cd8908f0f64858b054a668891627e2b69393357c0499465089397e21c598f612c99a861164fd6b)
(br 145
(k 6 14 0x9715e24cb58a19372c29095b05492e2965b9570752bc292a5a4e5ac2d2a585b56c07f1ed7b18d7104e93f1fc4b8af296c18870a72640a21d44a89f8b0a4eb692510ea59351271ec6b)
(k 8 21 0x2b4a928c4cd3f16e50c26626e15ab689528c4e57b0a354ca39212a4928a6828a7e264b70b708756463c99a9a264afa86a585b89fa863d81dc598534a093d28c534b711e1ac68c3f9631634f4bf07f14622a56aea29e5845ba4211160ca794727a23c1fc5197e2824f4a3a42a1af629a0cf4d43245b89326e50d4d13d24229a5b8cf63c26ab1b66bd858d7b66c6712e3d8598964cca98a9899a9a12615f4959326a359471250a315ea997b29253c8f34e1691d42884b34e57c5f4cf1533245b547584484a681b43f8a2484518d6141144992dcbf8d182fc3b09e51c6b17b1cc4b8c1966ab8c7a86a582883e8a30ea029142388518560e49e93924a4e99e10a1d4470470472744a93217e484a90269322a6498c615a4f44a84a9660de144bf05f95a284630bf33cc922d27)))
(br 133
(br 89
(br 106
(k 8 17 0x1452c414f2c435843116ab8de21c5c424a53c8b1bd4b09524e2c57f14f0530cea993522e9984b87e16d1254b44e896a9aac84d54f262c88beb061625e8a192552c0ac9a9312f6266458a192eb38439a210e52d1743c5142c4472865944b9392b22f843c33aa65748b887a9625d1f04a89d09d09e4c91645cbf16925a24c2661b52702b1792552522e2a687a9612a22e4c97e0730fa1d4991170752645e8a952d911490f62464943f28645d8308b12e24c5394b564af)
(br 78
(k 7 14 0x2962fc990934d48b14f2c42c42c4b78e61028f89f17e23e458504b117e4ca4e0de27c8f82654923e2887525c2c44b84b852d851d29391913c2f8459272de8f97a0aa1620832c42c553264689350d11623a84197a3383589710c54c5e8b70f62962c4b08bd1d452c58932278b0a2e14126a24c6b22d0f)
(k 8 17 0x48849d150ea55c51d331a722e87a82464505590bd3241ac498a583589314e0be2990e4588fa4e27c52caf09307d15a5785797a4a89a9413a421e4982f92a244b10af081040b265e91112d5643a93d16f59c4ccc925447c5384c8ab90247c950991bc99a96092a661256f0baad24cd4f0be5fc5351f2965888f84f94f4cc871cd530630e92f497091033a1e47c5f87b0bf2dc548e922c1334f44a8d62a45f8e92bc524154bd25c2de9983f16255c4b85f0a196b4cc9f09913e0da3a9590998d69e8a72bc45ca9a3e3985c4bd0da4b46453513515e43c4b4588c21168bb561252f4aca7a44447c1228790e5f42f8a594e20c3986f10f4cc43d4f13e55c24a4444089f22e4a9432bd5319545)))
(br 101
(k 8 19 0x4d41f52d23c8c85108f1944e8751323244d49310f03f858ade8d94f04e91b2c49ea1e9a8810f62642de8d90e26a0fe8792625a24a2b53549c9504aace21c970b7a6a23212a2c49b83d15226e9ea6a8d84d4b149c2a49e858a36a981fc49d352c45389e15a4b93e027a58a4e274ac9672548f0da0751bc4784f2a45685b0b78932c43d8ad1021269ea1e1624388794e16f0b143c8f10e2642a649c5491e5fc2f8811cd1b1832864fa2e24a4cc4948b82d47313e2ba5bc438fe8dace1330b795f29e4a8e648d6724e13c9713527231e928cf26e57ca789aa664541cd1708f1630d64fa4e9e849c8d92a878408a905b14907f5f57f26a13c4d56f0b563d1b11b11b4d47312308f4f52716b2464d46708f2d648c9aa1e58825d273a4bd)
(br 69
(br 104
(k 7 18 0x8d85a51b2fa9e8a9a4a21c29ce91d4508254538e6284b186305796b255331060b09532745794d1444e44a96a2853d1d221c21c4f4989d21d22893e5e82e84992a27c408cf1672a643a2209f33c4989d2fc2224f51b2964cc4e84f5114955925a12529c1cc52d332549683990e14eba88303595e498a593a10e678a909312a5b84394d236ac8579332fcd5)
(br 139
(k 7 17 0x15a03a89d1125353d1374cc9f29624c5d11e13321c43c4dc4f96717d54c2144f88f22a22a57a669e94b46ca710f3542e6578630871ccad83a9062366489325449ca593304fa6e4cca594f1269a829c812bce909f33c33c5049329a2741fd1b26a2fe1fcb5992354bf)
(k 8 21 0x2365348884a8ad08712e43c21ca929c3247b07b2fc4083a96e075254af05792a2fc2547324c6785a4e905690e56c7488314d58c9ba3625c5783a85399e534a392729e23d330679024cd5913313a24cbf27d3509692a0a921c2254d0871ac67a6a1745f9aa2c64cc13e5044788ca9e51c87a660c2b1ace0e62b6494a093721eb391923ea9845433137236086a994f02b33c236b9b260955cd8309747c2d6a4a2a29e998e611ed186790e56c2a6438358e62a65b8a612eb1a9616e4184e94916b4dc13a5852728a43c988c4825549144c7a3647d730c9282b38a69412664944f819c3eae69a83b23e398282358faae88f8938a4a3643c8314918c5053305ba92b3b060fa1cc2988312a09f12a8d91f28a28ac60a594e21c3594f1f49988d90f2bc6789f26247d531529e80a24d49f102939331272bc08927c3e8970a4aae57a6a1a4b885789614e40a3612a274b73a4bd)))
(k 8 15 0x408af2969a89d04b8ea2364a906162548418d62366883285792a33c5489d1421062bca708325c46c6b09f15e1064ba322dcbd0c9ab21274d45b8ea16240828527344144a90cf14312e5794f0419521065f49a9431745793e15e27cb72f47315329a14d54c6a95e0fe5f8870af21e318731330c653967023d0f15e25ca708794e4389a9d225a8a95213d24e5c44ba6a1025793e2ca49c4f8730575412542542f9625f44f8504bf106144589192045f5351921434f4752bc3244f54313a53443a1e8b8508a70fa4b44e8bf0ce08f18c5bd592a61d4ba8a6a7a52c8b95e22252c5f8690af1526aa4e11157c8134493))))
(br 101
(br 103
(k 8 17 0x9090709d04b93a16a478a99625e8ad08b45c49815345c815042b4c90c65348886d28d270999170e907f275230a323d2727c09d45c2740b651a9625c274a715abe899a8a4dc28d5310f04baca9095348c810329462469396f27a09d15a3f9174cc4789727c29c2752113e18c8b09709d30c4789193327c568a70a715348c8b93724e2b44f8aa1623197a9a85e85ea7e4bc4595324245cb78408b112322e22e9393910e1d24b88b94e5e85893e0e624245ca71b448c1ccc0a2e5192d4cc1fcac89f91728c978972b4274a28bd43d19)
(br 138
(k 7 16 0x5687d25e23c4f95d46c2220fe0fe4e93e2cc479622364f4c949c49d9731208d846c755ec4794649ca911b5bca285196f13349c91891a3613aa29625041f4a68ad09f07508f2c4a914e8d923445171450832ae939231231fc19297af627e9997a17a236a696528224e29a1944bc5893a9fa460752c42c54d282a48919668c85881d49d15a5488b1664456d)
(br 153
(br 88
(k 8 19 0x14b13708f29e30a4f8371174bd5349ca2838ade22e4281b815438a2e24e4a91e0fa408b31191bc9f86189396629cbe88f1194fc5f1cc17c17c17c132424d48884980991e9389f85f41c41c3a8de398096478fa4bc1d52d28c4f95226e23c11eb793f26a398a1a424942a52308b96f1cd190ce2d816f2f48f2a4464910a9274618a294e16f152a284e98613a1022a42a4bd5bc8f0834fc6700ee3a9524654528d0f0a6a8608106f5bc734d435213e2f89912a1f45e84f87e9f96f0ae1bc16d2f11743c5bc8795717a2648f14d0fa0f45e94e28a519528d814e23c7d135274a915a242514a49530c223ca59272de57c30c498874d49512326a13a5493e11e27e5483b98621c5046113e1cc48d272f47f)
(k 8 17 0x3f8134308752b449d3d0b31f48109f4dc3068b8119024dc215211d25484288b8812543e88ba6e484598ae0995b48f04f94612a22e49ca316727c12e3f91921d350a313eac851027ca32046911748422cb505523259821e93917246238b286509f1fc3028c88ba4e2829088e5185503fa4e5a9320c31d4be84caca1a4a904b9020fe8c96b2b254c11630c918fe9a839a5e0e64d51703383330a9a95f11b50c40893ad60ce49d2312745c48449d651d28c8aa26a5497a4e82721fd1b117272978930660aa9188b0551922f50f0a792a57c908aaa2e388e94d40ea87856a360fc4787d11b24611b324968ea24c9510f1535bc4ea2e48448c32451932208be97a3a4a90acaa622e246a98e94d453d6513f1353a4750be97a5656912325e0ae5e93213a3085683f93aa084bd533241d4368548972b4a3464a7))
(k 8 15 0x8b9411415f43f97a24d272b254c21c8d81a4bd0fe6195313e0fea184dc7f10251a6a05ea5e278992aa4b42f5212a411743c90a8a4d429a45c5ea1e4790715b49c0934d45193143c9393f52c55c52d2729a4444d50725ebe88ba6e22ea983f8478478fe27c204a34d44d52f08b95320c2189fab61064f83b88f28c5347f2a41115ec9385185b45ca90a95b43989b8fe10215223cc307d28c4fa6a12a1922696916a2f54318d1b2c45341465f45f5894bd1b26217a9089094b43c45ca4a224b4af9410a98525531d454cbd08145ca68a9ac60734bc9f90f1770815cd6f155292a984086497a5484a946318d0887a2e2f422440b16524a69868d8e94d4a7))))
(br 97
(br 141
(br 138
(k 6 16 0x19213f33a5f49e856a9a5489eaba28ea488f5ec4bc4cc514b129a11ea4a3221ca593d12a5e8458a14440ea4a89d2aa4658908c8652c56d0751625b8d1)
(br 143
(k 5 11 0x1532321534444454314763c4585896e296979194841fc59490a862f48ca7e0b750cd1)
(br 88
(k 7 15 0x9512326e1069088f1954d49d13f5345242d54326e286928478ae8fe2a420d2f464bd0275452224c4a188ca92484a90714d42e8a992f0a92323782b91e2328784d56f1fca197a9989a86495226a5e92f45c43c45c7f1465685a499a2e12a2741544e97a3242244dc630f535016c954d45e9114842245745e8ea112428a693325451c511351650e63297d27429c27e3a9120ea4b8bd92a1e85ec95324a904e9522042543a94760c2a54d2dd3d)
(k 8 18 0x2422fa548aa855ca921c3283f07b0ca8b8b6b72266a3a6a27a08726427952255652e22d228e5492f2460fe25412a2253d1941fc470212844e43d05090e54a6a21e4bd192f42665541d44e85d29a5c4d10a111208e1948113d18c2146d45c56899881254205474d48c82b42463a93a10225450a7a9a97101d5334d48c85159409e9a8e90a21a440a8e5489e82b6549321a49d12a152a68ad56426a9e84dd3d4bc12e2544f51c65c5bc51c9e8c61522a99f12f5fd671bc25c8f1210cfa7a9aa1e0652fa9e9691fc4bd192f4a704084fc951b42a44d4f42e8ad23212a12a22e5149caf62aa9a9524653332421421c4f44fd37254408da13525440a660892a44d1352b511))))
(k 8 17 0x28c5e9191662dc13550c4fca48302a1a2e59c7f16f4d53312f20eab8a18549175145153528c48c19c8f8afa7e5bd171434d53716d5b08f92f2469f88fad627a23e45d4328c7b14316f1a24645e8a9286b5a1e13f24233c9e92523e45c8789657c28a4bccf21e45c9ea6a28228245c388f613a4fca695b24a9e8b111f5bc9ba8621e47c598bd26e4bcaf88f9463583f8a28c92a448c50d174d450c45d0f23c21e3f8a9166b085e93521ea9845c51ab6af89a82aa461c48f8d69988b88a899923274bd29a286588a18bd4dc20422e5893a584710919625b88b99208b93a4fcafafa22e8794709d24ab7a6a13548c47d4309a8aa8c950d1711f2cc3ba6616628e9a87f25d4516d4b045c5493724ca6842a2223c5e82b49694d24d350a590f1c45aca0a321022f4a90b321e4c93a20e1468ba2a1112a49f8a5a2e8fa662dc8b))
(br 89
(br 69
(k 6 25 0x5250f06b22e4e84e817e1bc146a992109c2093a45c9909d4f4568a08ad1d447192444a68bd49c12f49c8b94d11d3504745483841a3e23e5389786a8931bc2745f0992bc274411462fca94cc4f4b7)
(k 8 23 0x23205189784eab623aa62a6318bd15334408eb5a6a485270b147c47c92893a5e8c9074cc56c275151151542744fca2b062f45144ea2a22a1ca321623185e9274d4a38a713f47d2311524e5b8605191252928a96f28e41c9e91f0810d528a17a53418d1750d330a95b48f88b9450b150cb6a461629a82924d5232a49d56c13a8a91f2dc5b0b111f0358a4a1ea086aa9a04cafa51c9d22a1f45694d17a56ca7a5e2a5270c925e49d170c950d3309ea2e41c8f90f16c04e1d43583550f03aa5e4e84e8d656ca7a4e126354a68b622ea281d49d28a54ca94cd3516e15e12a9383a86b0b10d51ac15a3588e22e17e3593a02aa9253c5e93a2fc3b49c43c52487a5e54a6621e2851f19950c47cb70b08408d6938a945422e0ea45ca295226aa784a95e58533053a42a388ba3e12aa188a9451aa5348796e2da46a582745385ad1f4652328e2325795b26a27ea189aa7a43c7b))
(br 81
(br 143
(k 6 16 0x5887b23246c9f11656c93a7e0a195b2f64dc6aa229f9524bc27e4bc93a3650d5316b2862a5170711432a49096d2be2dc9388b52c46c48cd53442965488da7e34427d432be49d33)
(br 161
(k 5 16 0x7522e4cc21e262bf89f2c64953d2a62b4a488b854a6a9f85494b484b12465ac3d893)
(br 141
(k 8 18 0x7522e2b214b12f5ed172924849f95210212a649630752dc74a6a5b4a712113e45c990a71522648924e06d43c0c24389f0320da5489713d325350a91aa27c4bada0d50ad4d44e94e3244fa329989e98915527e3e94924e0eab685493e2dc8c8a691705d29a2668ba7a2b53509ea6a25c4f4a92322d5212c42b49394d0445552a450a7e152cb858ace162c4895075020ca92623aa2e2442e89f16a11714e548950a927cac95a6496d0a6a462aa0fe3e9525b84c49b870cc949ca6a2e5b458aba16a1628b8a6952a489789fa92325190b734515)
(k 7 20 0x1f41d40c6ae93916c43d2756c8b8689210b6a4256c2746a9a20febc9530da9aa9646523121095152102688aaa2e1534bcab96715e22e2a4a6a1e1aaa78962f62f62a43556716ca991756c45ca9a4e1022a47f48c56d5f12f1a218c12aa68754d449c9f2be359194cc093858a9a4f91125e4cd6b4fc325170a2a464dd5b1a28a84dd3522c1929196b11652c688992b6354909351ec1fc9384dc754d53d))))
(k 8 14 0x58858a4614e2c55304cd192b64f4aaa6a409610cf0b74fc45d334dc22e5887b1942c49089b8b74d4a28204cf27d410548b724e9f858845a7a10299a824e84f47309715e29c8c96226a4549f13d22c3da3614b14513a25d3313e33c73067a4e46499854d332425389aa2e458a493d26a2de2de8c93707f4f49794e27d1b04dd3d4d4a19271ec27a8d85492e2bd5b09784495e1fc2d86b0f68d84d54b13546c1fd190832b65488d88d95250c6325c52cb751cbd)))))))
(br 87
(br 113
(k 1 0 0x0)
(br 109
(br 133
(k 7 16 0xab9452524642cd1712524c47817a6aaae51d2315f123354bf08b8ce37622ed191e292aba660469192525e8731666a8244bd2de5149e93228454a9a117246b49251490c928a92aae4ccb7a8608f13a4c8a696f04ca4a464bd1572ccd528a2a49692910a3b450a722c20a689148cb4aae2929995f0914a4d510a45c2cd6f25a2ae53caf9291025bc96a726881ec2186b2862524493d25a28692aae17332650d5728aa38b9af64c4b7)
(k 8 21 0x9488d0a923250c9c80ca548c9a864642748d58448529264bd08f2144a4a312513a588bd851a862529a8a910a6889c97d3162342865e89d0fe356bd9835845085e9522c4b706106d04e4815ec9b14150cb48612f425479079286588b6b1203697a9994d4649a84d85ea9618c949a50ea296a18991434fc1ed890a597ab685ea662d250cb124417a488254bd2743889494d2c4b70409190c25e9352865982d2ab8731575ec2921e5694fc519360fa2865e96e2fa14ea6a6a10a999a206d534266a6b4e6549484cd85264ae9926aa4609123408d244bf05113612c408ad943266ca8458c24d42448d2325e85e873264d5142266548535332462d2a196213d13d11e3693122a9989fa860b13554b3240399664c48d2461348a99227450cb128d17))
(br 133
(br 104
(br 89
(k 6 17 0x17e12607b2742f52529a4b4792ea0f2ac88519222c538a93542a69e8bf4442fc4f024c4584e9361f54b10a5d464959354888b51122446b)
(br 85
(k 7 12 0x2963a827a5b9591753503aaa64d525035a7a1ec2dc8909ca7aba8a58b725446cbf13a5e8448a9a4a2668a8932c41f48a854c9891e588408da33c454bf06d2b212a9e96e1ed1104c488aea4a94b17a27415726cb133c1b5590f61264c44589d2fcd5)
(k 8 21 0x4f4ac844923286088aa6a694313e4a53316e588919110da5f85ba9607544448d255ec5349184a8b154c57c938be1d4d522e2524f41e410a47a7a284498da12552c5ba2a0751aa98828a2a1cc4992a222ac84793505e8631fc831265f86146a97a27c4289317e2f84182392623c4f85b97a4481599e4583c89317e50c418f60fa53448c0cf55cb1152246ac89112aa984a8634c4369aa19227a6789321448c21e91b462a69888922a4787b08912a1d45e85d15748c5353d0d65b819c930cf13d4946a87b17e21818cc1a464f43686b12a224678e62625bb1e0ea08912a9e8a38d65b94b11e18c8b07b0812142ae9e8399625b93e0b149c5f839a968b85a4bd0b10b154c9e90f08345d3106d56c2f44f8f60811621ccb70f627c23cbd2244f4a68358b14c463027c4587313ac194722e41a2a17a0d52c46331e127645532962fd2346c9b)))
(br 94
(k 8 19 0x1e49291e11e9e8358449321022e8e611225c952b615323c6a8ad18c1251cc6aaa626a22543039a361624c44c4991122e88a9312dd3d08b8e60d52c55315aa5845c7311212e0fc928cf52c5684596e0e646d3d039aa645c431ac0489aa0e69289f21e318992965883197554d23089097112ba8b727a52c8a831a862b4264732549b05491e2541232a49b0da18435879354830479060a68721988d8fe4d5332865f8458990d620c4892317e3d82884892e2343e89d0f22861533b4458814c48f0831b42c5150d50ea204a916e06b2dc2dc5d2240d6448f65586a8a1894a4a246204d50359252649552c4481ac1ad2952c20479175354ad07b09926c4892913a4d41ecad2fc4e53d2cc28ea995d2b6514524a9a722ba27ca9a7a30ea18a59534c410292a661024c444a6a28a4e433d331255c49a9314644949c89aad2112939851475dc98a36262112308510895ac588989332044d4b345ce9)
(k 7 20 0x9caa652452525286444b312a2c45591723613d1ccb72d49a8a9127056c812651712a4d445cb116e54c4c4919520b29312cc4889d0ba4d54b162679aa2a622c50cae8a91431065744998724e4e4abae64ccbd84c92516ea9a7a23645c91a96087a7a296b5888835a4a4655713d50d5314345c3d9661669a84f917222354b106b11b22a8b8a18fe2a4204b12fcc913114217e24e6a8a793a45cb31352a43549396222c4f89506d1124c4a996e2d4e9)))
(br 141
(br 81
(k 7 20 0x13e16a869921ac4a8869222744c83248b86a5888691213d05aa5e2a24f5174542688a8fa22e4e845c5aaa28396213a2dc224b14a422a2ea2216210d16e8a9292d4c9344534428c916a4e44488d22a4653304f48121a5743c93923236845c6d454688b112a224a71590a745c9a93320e27cad05446d3244e8992fc7484cca71a22dc1a8b13542c4ed)
(br 85
(k 7 18 0x17a106045aa6244b74a48908397a4e84e811268a52a9894a8614cb508f16a998999d22666a8399152fc3545489f1510a941ca382048f13e4b87491211e8a97a09718c274a922a00f53512e3995b21a52c8a8e21332749493529aa88b694d21a43ca941c18d2711526c4c48a8d5444d12c41cc0a954c3987b15cbd13916e17c6b2b620ced)
(br 69
(k 5 10 0x418d50f65385cc749365e8949121125b84d4bd4cc768bf)
(br 94
(k 8 20 0x1064c420420d270fe5653d26a28e20c449310e65386883d8688c22a44c97108317d3a4399232e23448126213f51c3e89905d22454931484a715327a20c9193112241c9513d5441321cc1ecd12a2538d613a0652245d05d484978448d60d626a9e94e9489e97e1224d44f4749312244d444ab62e61d24194308f4d49708f1832a64495b28e35441a9a10611e44a5211208f0b6138248a918c378379212645655313e11e44a8e918524918fe0ce4186313d1ad072c41ec47848c8b88349d7324a59c4bd192a241c1acb7454584358b112a20ced26c12c5a4b116927533)
(k 7 21 0x3e84a93a4f4246a392e0e448c8922258838a2a0a24f885344121254b10a39624d43180e6a39624d5230da0e648c59d154a4d10b120c568d50d5274b70869aa538e90434569028a80ea91a2a1449487d3441aa24e455231444b84ba1a5889f06b22a22a3fa0e6482a6648b11522895b22a1b44b864ae6769364cc27420c4c4918a241c354950be5897e21a192688990892dc6a89d17e3b47b)))))
(br 145
(br 81
(k 8 20 0xb313e93888a2e1d43549b8b50b62cc6314b1fc3542c54b23445d19135024c6d3254b06b0b6688a596a28659cb72da0b734416e498c91b4598599129386886896227253936948688488ad14b24e11a949921661c4319a22d87f0811074a49f96526e1026a8b12420d52045689d10a8686d0810fa5348888bab6244368204733542452908118c428c93449b1171928c83c8d104d4d41d4c911209b35456d270328fa6886890a58816cc90f25684d4ad0993552909b4646b04a45889913e3594b49cb533c2fc26cd10a73247b0cf0b696627cc4888a2e6482da589363244f87b3442d414d4fd4b0c615cb59a227cb710d46515)
(k 7 15 0x13302d83c8678d693a5e25449cbf56c4bc319352f63d85fa860bd454998a70bd51d190c92a41926a8354648b646812a499aa3382a4d511c1926a85612a33c8505b494235071320f23245f8f617a35a960812b41ac990993541e44545e93513a3554b494132678d10993554903ca4a948265494844a88a8992fc9b))
(br 161
(k 6 14 0x8b89d2fc9e88388ba661369e84cd1756c1f54b09d2663f97a1363d8a98ab2242acb704f8998d52348c9470f64e89b2cc05fab63245b05626cb30f64984649d28c28ced)
(k 8 21 0x14b1252425e87b1422b4cf0bd2c40bd5bccf0f652d7314704c91624a274448911324d94b0bd5442a6a495a28454cb133c5a8b749c0b3434cf17aad822cb592f2f456ca59622dd3d14d10d2c51505897e2de484988b31424d45a9274f46aa2e25a33c4084d93245c6a8bd2724c49a9110bd13a90a0e1aa1565484b116296165494b10ab46452c7f11918c2ac92ab65e82325389922c3888511a5ac2d889122274588a115a56ccf12f08d1aa19254a4e2640a59326a92949c319191ac1526a92f22218d1711725e19c888851323544bd35088ac20d64d52913a355271520d54bc4289906f126338a30d6a5ab602d9aa4697b0c68382349484c9aa2a48a86a8991522549349c24c978892b44bc8c8b29aa4442fca945c0be6789904728c7686a84724c29c7343c24293953099355570d541c8b2cd33)))))))
(br 84
(br 104
(br 100
(k 8 22 0x4ccb30b31cc3a8999261fc194399862dc29c26659cad94615c28d0f0a318459c6310f1cd230ea1fc52c29cc324c4185885382fd1756d331332b624d2921a30cb316c29a518c31aa4349b0a30fe4548b0d521a214be886aba09a8a83aa7a1f45346a8950da16246818c4d1170695345b95d2523692329c11729d3d1628681a46d12911708a368fe18458a2a5180428fe2f91a25c51871136588610b11d45355d09b0f41d46d1910e24e51f0b74341b45b83787f24620c8d29cc313114e4548b46c1cc5989b0fe1668786a89692a45899a2a16a1b48a9232fa8da1612e23c5145852928cdb)
(br 88
(br 141
(k 8 20 0x998be82a81e47d48c9883d23c4b8e91473544a9360fa1687484d9aa4e84451507a5dc8786aab60fa25507043d0720c3e85b1d24e89aa6220e434972ac4dc43d2305aa6e4a499a2a4c50b0ab1151f43a89d10a9e85448f8b609726cb527a07126c98a164849990f16e268478889313a4418a710a2dc8d04c5512ce52d4d26a554534aa93521e46899a466b4ce84cc7d17b2a24d4aa96d06509a2522a8e9234895f421443c4791a29a16e948fa2ac8fa0e0f21111354d1aa4b88faba08d4d44ba1a04d2243e83c87d1062148d4f45f45f54d16743416cb72a24f51528c0f42a83c89a29a4b820c5388916c0be428fe14e878ab2340e64694616d0c6428469d21c4234a30850fe4444b84689a28c3aa9a14d4355d1944d804e8b9152144b89b06a4e864485254c3)
(k 8 19 0x8889712699849aa2266938274a292912629a21e5194713aa58968892ac275074ccb305b0b747c83896a1e21e22e52c8f90f16c2b83b08791a3a4ab27a9990d13a6181e90d0fa52c9b1432923a411e0e256c5b89e27ca30c6146498b620c4cc56c2f91f0de2d96612f29657453d572c64fc5b5ac2cc519361362522d85b94693883896a66878a58b722226cc348c2ac4b43888509b23d2716a14e3544da1e12d43d4309b1fc4c4e910f10f55c1d9370b64a43f88f1265ba160fe2ae07450c3328c2ce5191e0e62525192f2ae42cb711f4ccdb))
(br 106
(k 6 17 0x9491f21e23e28ca488331629cbd96b2a22d821e4489d2344981388b90f23e2589352d3310f2524583c88710f4cc93a1615742c9b2cc155535290ea8d89992721e47c49c99859a1e858a310b46cab)
(br 136
(k 7 17 0x2ac8d8524b292a6184a8438e91232363483496e2acb506d1563a83698616a5fa9a0b72d4748bf10abe842c755744542dcb509f16e858931662365f829c3f8871161cc499432141445311519c518ab30d3d1230255272dd0b05353d0c245ca31061d4a392908b42d1b12912742cab0a72522525990b1561d449a6609e94e4a51b1162acc305f1865f91a11b2242250b0e91d428d1510b2cc7d)
(k 8 19 0x1d44b4db14d09d0908954a46da0e25236cb71d25c47530c2521b65b8ea5582dc6d8791d47496610b4a4aa8e959424d5907f2fc41cb505b816eba94641c3511e06a48c4596a42c4aa5208941c4a48f92f2462525b88b28c3c88f0b52ac858db4e446c518db21474836c478e910a4e8a323e42c9897e2724348791f16e5d44292f12941c7496605b96b26a8d89a897912948b5a6622ca314b2364cd230b51d220d0b11f16e5589483290d29c859662660b73a50b1d407f42c999d249848cb736c46c9793725a1fc4491f22e0e69484487520e3a46d8ca07f28c4287324c1fc4494512648c94a1a2acc30a318636cbf5348d)))))
(br 116
(k 8 23 0x17a39a3615b46cc316e12e46ca1825d1b1234fca59314bc5153712341c2f52710d2dc599620b325c2f4b11aa2dc93912045d4d07f2f5270bd2628d90d2c5510a6a4e5185389092e2469f92727445861829cbd46c20c5388d85b30c970bd22e5583f94612e6a89791626222e04f25d6729c48d271161fc9f99617a45c9093a2ce564889351861fc9885b1422ac5197e9984fd1b10e1443186f13e204518ab11130c444444c345c4b45596a17d2c42c4b38a322e5f91a17e5450d0ea17e2a286a9a162444b3058a46444b7099a5a4e41fd2305b91e9390d25e65a2a0cb49c2753324c4c426a9b9610bc836953111225352dd4d1322925889d1aa2d42249887f2f42f49709d2cd271331968c8a494b4540da5fc4494712e5e97722a8d8535332fd0b)
(br 100
(br 109
(k 6 13 0x1292661329794311e2a623c1965546d286a2896a52454a314b1464585b5290e64bc9708a8948da4b42053328d1f09992e85840858c7f0da2c2519750a34b425d6f1531cd290a323d07)
(br 113
(k 6 17 0x518146399455344c4a194f23e262869152662d95705b4e44cd2352c28d1714f1468896b07f22221c478bd84721a4e44388f28c9b07d042a3e46849c9991f534444752b4ab8888ad4e48b)
(br 133
(k 7 15 0xb323e4dcad93122a4a811b29c418da2ea5994b2551712e2f42225686d0fa2e2ae8a1a5a9a84a9230952cc8bab21962c217a132214939964e4aea62196598f21514d5110b32dc21488a2a9e84cc948999962626a96617c4cc93a6a1fc8d854c5993d32cbb8a1ab61fc8da2e0d54d52313d25c8a9621164cc9a86d2462ccbf)
(br 101
(br 88
(k 8 16 0x4cc0fe9988791b266252838b30829e87a20e28a598244b3236948478be3e8838b3262a884cc41c99a7e574a99195344cd2d08525e4442fa7a0850a726625e48a9a8b94b2fa574918aa93d4b53118d0a305120e63531286a688d8d52522543e89f4cc9196d2ba4b5350398ce28c408519294444284a92710a24cd513343cb3134091a4e388b320e9485aa3616a1089489496a1a81451b5bc1f565093a524fc87ab62466aa1a12a051254068354340e2a689127a444b510a4cd15)
(k 8 17 0x28d2305ba461442f8fe4bc8b90713f07345c43c45c731aa23c40ada12e0a24aa5e27a20843d6d0fe23ca30a309544459b3203aa22b6a6a09ea22a683787314627c45a2e32a660ea4cc9103789f4cc51823c9f89fa6651a4614d4cc91a5e1310da8b93509e92e2a23685f4bc4fd2313f26a94a3612e0da4fc9aa662a24dd1b04c51b1444b94b4f425c3986f2cc9512f1612221864cc5194525a9fa7a22e25e8da6226623697ac622e6cc28d1b56c4cd4b2468794e1174449883a81d5110e24e44295d4fc444ad08f0ea368888911851b0792f426628c4cc690c22e25447545c988bd52c24415c328ea24d230444a32665649e9632b69f88da0e52c28c8887948c7f0b2a6229a8b92343515))
(br 141
(br 118
(k 1 0 0x0)
(br 69
(k 5 12 0x26c0a728cad0750a721a27853a2e23c5f86a1445ea2a22a2f897)
(br 97
(k 7 19 0xa34fc2b4a88a70c58fe51c98919098aa28b89ba469f88ca5e25e28c838b714b2b4a39231d515051a7eb3828d1728ea984a8c59469a85085bcad097264554a329d3309a8fe14e9f9072864f52909906d28c5687122a8684690708510f41d351072dc2dc2548513628d3f0975742143d051a9a26a83a1a2662145a8e2588a684a5511834448c90d4fd1f)
(k 8 23 0x4f4aa8a6b123694e13f535230a74a44bd0d0869068383a8368fe27c2543a8a706c1d45b07f2b423460d3d00d8972463f83f85e10c838838ae134290b72d41d46109bb465546f52329c4a42587526225e5395a2b2998214aa8ea1fd194fc2ca2b5314342324343f84120c45ca691129c23c20c751c44f95d2c51513313f04b1fc538da2c4454352524c44a4c19712ba4bc9720e8f84787124643425e58c6d1554cca70569395fca698f17e27d294d44fc9e828ca747c4f4568288fe24609a15a2ba9a1469ea7e0432b55d195122868bd45411f51d1541c45441d3f23e10e5e9354a444441c12a8388f12e4fc4d106a68c48534a31d44dc8f0712546aa1a22a23d5d0671071c47d2c49b))))
(k 8 16 0x12f29e59c4f90f0a70da3164351f04b10c8388b88f896998869294554b0a713945483886aca26aad886a5e2fc87815a9f8d50994bc752a641c21a21a2e43d1f26c45493849a5222a56c9488b94b47c5b14b43c4a44d45b1aa03f34e518ada1e20e39a2e2529f86a90f06728d530979261bc9491f07323e2791517e3b48b4cc11f5b42c55b28ca392714224c24d0f26cb30ad893899a2e47cb316c3f82d8b104a5172ce5745996548c47d3f26e51a963b54315711752c27e8f90715c5850f0761161162863289907f2b49784c9028b897098902879074cc1fc4b8ad26c16c16d431cc86845ca309b08b946a5a3e51c5f97b2ae2ce2dc1368a92928cb58974fc4bd3308fac24350f48cc3))))))
(br 118
(k 6 16 0x2c28a92929a56851a8643c8898626c2f4ab11b02d4a32724dd1b25a4bc49a9a5b85e9b625c2f44b95b2662c50b0879862d4b3)
(br 106
(br 101
(br 133
(k 6 13 0xde1332542549724ea4837a2e4d45e8a685aca6a2e8795713156c265230bd2663f8a495d17d2f52715309b2f51b12910f4b4939661352468791b274b1)
(k 8 20 0x27e1122ac2f9350895cc63d1746c498a316606346c518b349c11217d1b14b4bd5312f0b343ca691b50c4d50722226a0552c4a5851879089554288254ad17a4bace31e1d48685e92ec983c8be2dd2311619148c25a64498a465889183f96ea5a4e049a5a93a5e1215545e8ad2628d89194f14554c55d212c64fc4992f41d290544bd1664e8912621072aa48c9393a126558278bd15c275291234b52122209e1263c88f12a3083c95a2960a8a8a0e2205492749694d122979112523a85e85e91b11690827a2e2461991106f2b487859899254a70651264a4a692d1565183c8ad1464a4888fe2520a720438a5e2a25183c92a4c49685e9224448912d05f12d2cd0f24e46c65496a0e1492cc4b50709d48cafafa0372756d11222e98821e919592fa24c5553512f4fc4d292a6843ca7262464558a990627cbd2c533))
(k 7 22 0xab49c4187f24221c4f81292c47f0da43c489121629f92104887f5449a88ca164a4468baafa9888f92941c1bc85a460530831fc399362749f46c42c42c21a9f90613642d4303b89a3982694352cb108348c9701fc25c449065886d0c60832c4258b612114c7346ca710b2b2175224b14cc4cc559162165b8459260ce51487820c93a164a4b125e4849f9662520ea25e8f846a528d8ab16622ca3))
(br 94
(br 109
(k 7 17 0x11926423c4e885a724b891a7e25ea191f12301949925d5704c8ca4d4a6a7e2ac22c5314225252c8f41c48c2ad4d24245c1392865352326a4b83aa5e1cc4591713929a9984ba163280d4811561489990b464cb153246464b7)
(br 101
(k 8 19 0xb7454a19231154cc5f4610894f49089e2c226411b4cd2f13d4d4a591513348c4bd2913c0e69993122a48c3312f2725349992343ca71192c2264464b0a424e81b49884c8bea5e2b2a6a7a4542052929c4547f0961214a4a1927262918be95929a5ac919120811043f88f07309a4c9511292c29c93a3c84089f42c31aac842c8f48c13e91a4e05b2244188f0fa11e464650a29a854c671bc0910810d49191e2ac4d85f19d750a691b0d58913202651b2663791509642c9393553429c99a7e27e2f8a684239891840823d7f21e52c9993f13f26c61a461a840b3a1bcc489f08f0844a418d0b2644a49995927a195351fcb1)
(k 8 21 0x11727458a6654c8789087f13629c9914752c12d230a66182689b0a70a214e1949709d20c1d0289061985391f2468784e9161061628789928e454378a123e2fc3b83a8a106623e878bf0b64d84d93525c4f826a4e88930c8b41c2c4524292ad1b043c4087348c45936858a9845986564040936949150ea1b51b040a96284c3048c5393627c4ba361055905b2248704c4c3454bf0a72661dc4d81d4c322c9390f12e9795a09912114d05a86a5f41125a87a21e8ca9214319d3704d26e398992c44541f4b12523fa364d8830418418a2224458972c28d885a7241cab13a12e5391e17e4bcb7)))
(br 83
(k 7 23 0x890ae8d89490222ca3026e4fd4d4549095325a43c9e93314d44446c87a16296af815946c99a9a43c969120de8a92345cb101122690d564434b72461fcb1102288918a6a661175bd1b12e29a9f95f2169499627c43848ca32346d8b3)
(br 88
(k 8 18 0x9695611a4c84684695651825a960b691843c4d1564d883a1a12a5b9860fe5f8224a311708618c2f8891f418d0d11a0ee26c3e8e625c5585189720e4c49792911145c41c5b8851320ce5f8952343885156d2ae2ae468230854542aa9faa61360ca88a2e1374fc4a9a92929ea9a27a234838b70f4444b2a421590b76c5471594544fd9117d484988a6aa22468ba1a61a3629222213f4cc46d1552494899a0e3e85b89a266968a693f09a4b523038a5213327ebe88533a3e846d1124e9ea4229a27e4c52925e41c8793d15914634291a365450d10f0734440e64c48aa664780de2053323c5b08f21e4fca18c648c6182b83789ea22a884326c4449e96d22a41c96853d6721e9188104793f48d0d28d1732c2924d81f42b247812c8891e1987f2a22dc55a9a4484cd1745429a3ea466588d12e858db)
(k 7 22 0x2fc23e5ba2221c12927a8a9472da5242a28885ba92a696712954c8692146c1510be8a89b0e219d1145c8788d89f8be25d4330c28c4545698627c0c5a228da2a5ba46167444cb1b60b70fa409230839111965349687913f0da4f4a330c2045596e435290c310e0b746c658ab14486a2a11b4a41442ad11102618b32346d91209fa364444354d30c1028da0e25c2fd231964c85244c9290e63f83f99636d0b)))))))))
(br 141
(br 118
(k 8 14 0x15c6711622214d1ac9b1cc13236819c9ca9a44946153132318284991ccbd09b45c18c4f4988e68585b89ca2242d432662b627a25c265530865cc9b32428c4e82664497521c97136266458a189e9311cc224970892044849c9465589894d10b29a4bd33097a620e636aa650c08f1fd310e6318204972625189093d2962049c8aba622144c497224991632864f4399210d61571ac992dc1432653112a4cc5349716542c8b84bc4da62a9829aab8bd13325d311b4c905b0ab11e26ca993f0ab1362dc8a912264631154cc22ab888128c2ac5f2c4cb)
(br 88
(br 104
(k 8 19 0x2345c52701cd152621588903889507309c1cd1726204e3191256c4bc398530ba2743fa2a0ce60cad9470e6918918862b82342b25c0e65b9230cc917535152620ce4b88a8e903d4f56d2b629aa1874aa2a493608908aa6e22a29a918e60e6a39251274f423d315249b05610499a1628623c1cd4d06a12e2184b8a20e62f84448f23e1756908692e1e84cc8f45425d31143073235071072a6a5888a4e5584490a088a8645c3ea4e222a484089fa5224e8890d25c564468b72861f48b90a14325c4314b41c4cd230b707f1f44a49b05724e8b8a493a2fa4a551454a3)
(br 94
(k 7 17 0x4d8de42c6580272647309619c9b21629c5581c84b0fe2de3190b32c26c658658ce4fc3d1d244823c5ec5f50b07a2f6b2b2656c42d270434a49b14730c99885996918cc81cd493a423c93a1a50c27474a16136908908998ee5580ecc32649712309b52c154c319683845ca89630ba4d84d91a19693893a464cc1cc65a1641d15)
(k 8 16 0x5b8a48255294853d07313e1dc8a89727448c288950be4cc4ba9a0cb10a9094913d52d5309512125c9391512152444851a9a1f46306189494b32d210c318c9390b07d2ac8111a14b49c3784eada4f4d0822495246ac83e8950be4851112713a408bf11a09e92a8884555917445499a460fe4e84287322a2748130c23c2553d08f30c41c9b13d28cc909b1924fa2e0b728c27e919311862144382656d25c2465b95128c770ac902558bf08a9230fe49c772a26584549b0e61365f8a715649c144cb0214c31443187f2dc2dc918ce2465449725448c4c4b727c32c4552309530c398970b727c25ca33250d)))
(br 83
(k 8 14 0xf64fc1ec245513443684b87b22cc90c920445c324ac84587b12e144919366891a14d097917564a32356d08b0b61cc889561d212e25e48c459d24c46493616c224748fe1564797a034887156205170891fc8683f97aa884daf66588a84a8c61164d8358e60c911a2f49b17411118cd12521f49094622a21e399565b8a58a5a1e4544289e8a5a2e3985b05e9122544089f122a48a69151371634546321e48c51c949112b248ca68e6688254a993927a68a3e25d0b)
(br 78
(k 8 19 0x5b8a1a2e15645c30c8b040942264bf04593226c558ee10e0e2284c32542ce25e658e65ba520bf4a48593e13e6882ce1271b4a312e41c9990b3452915614645c8b05fa524f9652922dc6191a16e86827e41c48a7225c9b156272a989e8d649c4848b22a22a9982243689709bac68a88aa924d894a3e2649988a82e93620444a1625e254ab1cc4a4bd88712e20eb689f2860d65b850a1648499a4628625239891a2a4cc5c50b0890e6a899607b20e4849b2e25444a8410f220448c7f30cbd)
(br 68
(k 8 18 0xe623c4b9a20a347c4dcb70d16144f54910e23e4aa221469f893855a1640826c27a5b927344858ad34a2345255144444565111565150c312f47ca992326228d0d1434842dc23c2dcac8a68d11249510e4849b11f30c484a10b711e32cab1473a4bd02dd4728642d1f12f534a496527a4c48b89897a2848885e89732c9993213648445c13f654b7ada2968b8ad27261a86102326ac911242a886587912a12e1324a8c612a468ab2f432ca9a1617a26c558a349c2540ab254102ca946a884a8be4688397a12a859a22a632c50c9503d48c6184a84d22a1f4a32dd29)
(k 8 21 0x11f26627ca980e62897a4cc0da3993d24e8ba62262ad82fc64a2e1166889b02f49b5cc7345423c3990f17e9187b1471323a49711505b050936a29292f4222214648b1a2a15c9b102234d109197a4382e91e13f19221c9b0d10ec3189f25c1225e8a12524444091f10e264bf0a5a3e18c8b16e1a145c4f894a3e524908bf1d229a29a319532a211a4543e93d2da27d2909f45cd110d264a30a34cc14b325312921928a88a8888f60e26488111a1b4479a228622cbf14948c4b8b742c27a859531164fc869960954545e8e92424cc2dd2930c7f))))))
(br 109
(k 1 0 0x0)
(br 133
(br 135
(k 7 20 0xac94d54c5589d0f25980ca1cd532cc4b88b3245881ac76889156274b32542666581344e88d15a598a71e44d88b10e52c2ac950cb24458a9223c4b4b702749ca4ea491f09911e534a9865a462cc2c4ab17d1ed250952dcbd011eb7a6656c5154324e65a2e1622cc3d8398a98b12ac4aa2216f2ac9191e274d1)
(k 8 19 0x59a4a17a9191f25214908a97a5b85b823c6d112a987b12e214530448478e633c5f8972f499033d53264a494d2cc2ccad22e0b74dce952c8b03245395f4948888899e3448b88b8e223c748e60cf2ac5b17e1313443451525a167454a68cf08f4445986490a29a54c994942ccad22e3a42526888f13222a4a4a697a45cbf22c29c55c991220d614e3c867912244b31d20b791e55c2799e53c378812c422a4a4bd24a3a44a8fe13106d2f4538cf153252244b31cc870bd222559960a49963a4bd2464b4889290bd2525992e9980e65b9231365f46789297e2cc2dc4cc8f2acbd22219e06752c11e6588b296ba83996e4e4bd04797a74aa61662dc7488b17e4f8b18bda6648c48c6785b9563984d8fe1d22fc9895b22a4dc679162cc3a49d04b4892623984d87f22c4e84c48f2ac4f95b24633c59aa61622962c55327a2cd293443a43a56f2a62a6648812522ad170bd1d21666591125d27))
(br 145
(br 147
(k 7 18 0x990d1242594b72665194709496e3f8c917a08d27428c4c9114a4b3052d3328cad82dd0d2922549ba2a51cb112f171099162be8d121e2844f86f0fe2fc4bab648420428cb3252a599e1295f45b85e852c998972e2cb9214a48691e13a979ab21e4fc17a948bfa1a54c9f8fe25225c86ab613f2c43f8b31d28a85694b12e4bc368409112529083f8632f418cb333ccb)
(k 8 19 0xb111730c124929071666494609d19d0f28e0811625190d0a594629a688b59022745e828ca29a22f4b11ac112274a30b122ab594712c9488a8a28b34345e80749482da4a43ca30966895356c244688454a32cc7b12924a24a41cb106b1c43247b2c261830c9708fa7e59859a9618645c5f8a1092a526888a966484a30398a32cd0f26d6d05889b0a9a664344cc9d25225e8a9a2518518fe09b28cc3026d1519e0d6998a294152c6190f5b5172420cf2524544c94625c4e966c489489097a2c4cb02ba7e1868f8242a58b115c1a24e8b147c2847f07f55ca316109d2cd0f08b88917a5fcb39490fe4bd4b21e54d5b28ea1850c16268a2a22a434631022742c4990a5a3e1fc3453f4a41ec9f0bf484a302244fcb12f2624bda9a4bd0d2ca1468a98610d30d4710f32cb7))
(br 101
(br 153
(k 8 23 0x4552f29225e1127689091653488848481116534485532864c8c949c50c40a7e2424bc8a9112524a833a0e43c54c2642ac67902938264ed22211c24e40962324a30de11e4a81546791e25e2048393f192518ee30c11e3990e1122d628ced1222b43b4950cf454484a088727433d5127e458224ed27ea18a709d15633c1111b41b53122a4789112a12a61813c9d204730cf0cf2244c87690e11247858a2a164153224ed1312c48382ea7e3b83b4892546494617d264066204cf2aa244379da25456867af62d6b695127e1da6484798621c8b14b0811cca71c424e888c9132156224c58c314e28ca296250d0f45c45c0ed23c7319208f1cd6b1390e625c330cf22d270b12ac53907047a2e2aca29672824fd0f2f42a68b86712e28c4394525a25e9394d10f5048884ea521da8a85184f17d2d617a6491129222255a4e21c8799e29cb3)
(k 8 22 0x2dca182c490a7a27a0b325e2dc2cc574a42f4b15bcad8519da0b4a429494129a324888ed1fd430d633c8aa4e41c1124086d044a5e768a89921029b8b312950c26c45c4bcaba424dc8a9da19e4548ba7e102949160b1022c476ac811ac65ca69da17a3b4a4a2a081162519290f622eb58768c98ed28c3b49ba425584486623c4a458894949102488ba2f415311cbd1464a4b333c264388ad1da2c44d9922fa43459851992ada4e0e20cf4bc519da121154868b34a4a189b14e4b858858992838839151534a4768a72dc0bea522dcbd10216e86a4e27a4c49691521a50d412b23b47f52c50c54441d2150450d4d027a5eaa245d431661171c4cf4bc4f419e9093127e4bcaca9653563067a4e09d50c67a5e14686ab64450f))
(br 97
(k 8 19 0x12a58826ca5a3e12e5e890a1e1562f4a395b41c2ac4e9292cc27a1115451f4fc948ab0204a12745ec892222146484496251a2e0892aced50c252204a30fe07717e8b88711e25cb39491434854b12122e1596b09711e43c4397a2965988f8a494b1510e64aa2e25eb583f8872f4908b30b343c6b04e86b56c2c4730ec4b4318a18a196233c28c50d112345350f45c1cc4b97a11a59956998224585170ad2849891104294b45ca488d1d2a88508892cc544bd03892f544748bd0fe4444ca429982b68b8c911a9997b1571fd5316e26c8b)
(k 8 22 0x14245c25c56c7f2c44f52109b22426ca72f48888b8a393329c9389f82ac4b24e4b90d12d45c2e9072c429c51d27444d11370a0a4e4453d14e5b91508d09915a1329c83448b26222e3b4812224684bc5e9da29c6b1074a409d2652f1922144e56b09d2b48f91124a454192234909165242d92933d274cc12717a4a54b12722d3308b91120e52456a6646810246a661cc86915242bdaa218c07911a4ca66344ab08d1ec0814bc568852a21924a49c94622a274a29da2a6a09570ab1174a54d12914e275250a499e88a66ad82b5331da0269a2265332243da8626cb3)))))))))))
(br 135
(br 96
(br 113
(k 1 0 0x0)
(br 101
(br 141
(br 94
(k 7 19 0x30e4d4a72a220c20d1724a2945aa7a50c50d5b0a9286998a1861aa220c50c6108b91e5495b26622e4ccbb2c42a44f45398648c9d1513242869089d89197650c794e4162998972722665da320b526645d312321769e93913d25d0b)
(k 8 23 0x3f92a8892f058829c4f324888a513a42c2153325535272464204538a8881296132429622ec4f48b045932294c5484077544bb06306325a0c69e91e2a25395b09aa7a52c3b9461464d44a97658812a5d8851c4b79114cc29c4c820ca522c23cb131411e4a95b19229d0b45c23c5190b0630b1037a4228ca6aca4b49c9324643a9590c52a21d53f2561469a88c8992043148b13d13d28c42d2325650cc95e45289d92325e1169a8518a6a6a88939053a7e246265670ee22c4e53b5244d52b4cc09091d12a5d93242c4482ec99274194751024184e89e931266c186322c29431946047a8a664ac9a54449a9491692a24ad4d08f4b40570dec1a7a9083e8518854f44c52d2ec1f49d2c448c16c51a7a0988de918a3264a7050c630964784a94622cc945c32a07559c6f0fe5389090645c1bc4ea6627e15c8b86328c29c8902b9060fa3f860c830ca2041064a8815444f121274544a32c44f48b30ca9))
(br 162
(br 50
(k 7 17 0x50c25cc52169182c462a2e999274444f4a19922f450c3fa4a24e958648bd256a8861959312968959672b29a845c4e92b10aac86b18b1332f4bf94f2e658c45d4313317a33d350a742c5645da5658851aea8c83c89aa5e4f451a720991892f49c94f123594af9250b145c48d114f414658cb103797a1fc4e8c550ca091126aa88c98630a350c95829d3d48ccf1172564ec5046f45521)
(br 78
(k 7 16 0x14111926490848428d1927a4089533c1664c89695237415c5b05d90b45c5488106157c67899464484af93b05da321543e9325c549117121204b52c459448495a829c89093d2165448a9352921322e9391621431c5190418770fe5893916448441141254bd04ecb122e8c9352924b475)
(k 8 23 0x1223186f2f485911042c7517a2a48f08591e3f83a82f48f18d153245d8c502d84f19229618c4c5231bc2f4430d612a0c6548960ce3a91e08f29c7f10611e20cc317616a518b32c467842cc926a2f45d8cf1ec4d425a1346745c3b83e8921628886319e1d45988b24c1171312325483a89529a268dd23cb108b91e9a98f1160b39494cc9e9152160a745ca916a4798f1166482548f2f45710b1741625e8832b61629989319e3144584794e11e20c458972a45d8a31664fc990a914e0fe4c93b0b59112861d57d45c24c4447f2429e89e97a2622629e88ba220921e5210c91ba9a8518dd12654854885464b10589264e49a94123227a4c98a266192254185494c4ac9392820c28c8258dd2829a84ca228585e84d10a20c488930972824e4359111f43684cc8b94e22c9918d1174f4a304a94606745c932b4244b133c81)))
(br 78
(br 144
(k 8 20 0x9a844820551524c333c4986194e2ec1464d47f4f45251508b92664cb193524a4bd2709716130c475152a42fa24a8b9414f4ac9152cc504c50b12c660c539732725b4ab8bb139159292146b7a32678594b79792b2679355844644c88126a584b30b11594554f05d314166ab88126a9ea762821329e95125e47424cb12b24d417d5a53d14b03893513c4995f25e4ed6f33c4d53f1666189e9515844d47d0970fa5d81c45d8b49512e6939935f458a2e28262a860a519e10214e549712725253d1551874f51d2b222e8aac22f4564a482824754352cdb96307f724cc8a1b12296505271615fcba94920e9e854a2abea46052ccf30c50c54a7a162498b30934542a5235f52b)
(k 8 18 0x9785eafa17a348aca5a9a834ac22644f41c410285ac2ac8a1a4e5e428c42d2525a4c81c543224264c545c2f5390998cf04cd6913345d351c44cd150b4a6a8588127e2161c4bd0c312324e9a8474bd25c9f9151fc62a821352ee56d7d022d4124c24e9c93230d61135272b7966a489e95225e2fa2eaa08b78855642ec42a3a0cf28d4345c9f88ba6a2a40cf4ec4f2f43590b0b2ac24b445cc68dd25a5f5490c316f45d590bea7650d3f13f2f430d352c51905a4950bb1665899931a16224a4aaea2b2465515f442d15041c7f4954b0a89355f48aa5e4e52b))
(br 149
(k 2 2 0x2cc42ca7)
(br 71
(k 8 18 0x4d4b114f11527a4cd670a0962126548bd885ace4e4a70b387a3743e9392053508e85390a988a317309316229d31115216a092a1923e8494a899223a989021624cd1945c2a44c4a518a2d41923e9624547758422a07529c325354cc4cac22241e4c522c0a516a8a8990991f46e94313b0c30a94d5230a324c2d49909896945ca54f5614845248597a15909aae65896753c5545053d27253c2828ba9a2642a430d8b09122e36899524504505150b1464989392f53314f1674d5631350c54bc0e2a0a2ea585486292e64c42cbd50c2f426ab4a7a4548ba4213122a42c9996118a4f4938b9a6a8b97b27250c17a8a9612864e445d3525ea482f4b126a1ac4b52f11728d19061aa22b28a93d0ee186db86293d45d214ed6f)
(k 7 22 0x15245412a549622161414948e8325272de1f4a59491412a248d250c96044742b57d4651704998a5445054959c45ca8862b029f853a7227a09e8e952b090214b1fc4597a0fa4fcb792d17a32827a6493318a5e4429592322669cac2634b48a4aa227ab7833c99ac22ec6298d2d2a189ea7610232824c52ac225c266a892a8594b25a9a83144c8a5091a7a58ca596223a3755111d50d6113d17ab78cf17645521))))))
(br 97
(br 141
(br 143
(k 7 15 0xd182a56f54c5453f484a189fa720a95642f521464648a18a905eaa627e9d84aac617a4ed6f08950d211923465acb19454c42f490a729a84fcbd14a264968a8aa626ab89a22725b42f5914ac4fc5649c95112a9a9315346bc1745388b4acb68a98b1a564fd2106054d4f4b69214d4264d11352b511)
(br 153
(k 7 14 0x44428c4a93d4d4928308379524ad4926217a4fc4184ba562149caa21524ed1908b0a721c5bcbb90716f65c272ddace10e959521740eca3023aa24d4952ec2224a91717aa184c41353d1451f45ed2d2a45e94324a1115a4b09512b2292408649529a86445e95229c92a32588a19671394bc9e8d10d128c4d49508317a50c959624749d)
(br 158
(k 8 21 0x25aa48284418992a4285350832f415c3d0c4949654bc92525c10654935155212b20ae2863fa722925b844868ad204843792f13d970b641890ace12e2993f05312e16148c4488727e2d88309190e08513c835ec246438812f68bb1607614ca32a41a29a84fd3507ac58b3ade4e4a98c63165b85494b26a9582794a1a22dc9a8a91023f94e117246b29250c59929682a2539529a820ca92862dc50d3f0a922e9a92b4c4254255351af0835eca9292544958a4a42888a88d289d2a49286326a5e96202796d2548b8bd272a19bb0951f49294911617f18f54d4313f6bc4599f15361c838bfb2e26ab793b20c2fe4194e286152a593f62c08729c20d3f25a549431212845b8a312e14e2644b8a124a318548790ea28c2f89705d18c5b92a12a4d52b22e23a2a65b854a6a458760a72a49c92525645c4ac9aa922542a93a17a2b24a8a705444d0fe9886f14629ca92da22e96925194bb)
(k 7 18 0x16c1fca912e2f45184304a8892fa548dd04b2f4464435941625487908e564a5832912146348528b703611c20e54a6a26a4485e8892c45a42a595474294a34841495953b2ce4ac23a3225622423a225d84953525e4eca98dd1355242f5193024457b04b92a5a821c2197a4453905e8963742b45b20e408d1))))
(br 78
(br 140
(k 7 14 0xac8564bd33c64c9c8bb01bcbd2825daa29086b1462fa2f49ca5e2fa24233c92aca2cc2a52b2c419e90953054976a18a32568f89789d97a0a9176c89252c42f52b0ba1768b8589660a94bc8b0b31ac51a6628202f52f2e653d7d4fc51a761465252117d4ad15)
(br 144
(k 8 17 0x1521125eaa25d87f13d2da2ecac92f11d4d43894952c4e43d812ca312623a4f47b52ccf0bb9a14f4ba92f13533c9c8a893d1662a48ba86149585a30a932e544ba858a5e4e56509aaa2b98a889e8aaa7a7614b5bcaf9590b71662de519434ec5654514154c8392547c2dc9d89ea961ec1342f49550d2305d98b2a4112be854a729d854ae62964ed630a95451508509296e57cc495728a9e85b97625e4eca92722a68f8bea2a0a4a82be85d9434ec9194533d2b)
(k 8 21 0x95a7a0a49612ae9ead29a85ba8a0fe6796f06b454af8beaa213548d531690fe5d48a92d2a29982dd1525a9d89784c91d1ac5e85ea6a07f07f0e4919592f44c90e28d390474b35042dc9c95913352445a6a0bd4e47f11c2a65e85241fc154bd4d4524b75a4408a4aea2ea8e93925aa0a8608128a8b847499a92b492d14909523a4ad3322c5bc92858976474a297a1334bd391c42242f417a38912a884bc9d887099a5e5e89da3a9a84b5352953903d9391c49ea860892f49c88a9461d4528fe0d64c84ed6f11212e99899a721549e8a0a2a2664ca926884f4a708b09da5e47c95a722649689ca2a438a492a2c4a9)))
(br 64
(k 8 17 0x3440a51d49a8991623591f19ea58a906b1524642b4548239172cc54c891062968f8b6a2a23c8b4cc4542cc54854a2a4587605494e47c67a961fc33c22aa5a2e2725e854abe152b583f8d6998518b128a8c89622a3d85e84789991724c448a0a3e2c267a962c21ecb7af61510b15848fa962245b07654d4312103fa7aba899aa24e41611fd3f2de2cc2b48b47c28c4b91f2961ac458ea09eac2989530a4a7a9091909513d25c4797a588890a50fe4d4b0856a622728c99e17b4845e8b6a8a2925491922e8aa761a114b33c3023596247c2b44c8930ec548c0ac610747c8b54c2c48383395252c9294308623c4ba664542c69e8a5a86464549510b6a3e458465af4544d4a092511e35e83a660974cc2b4d2aa247c8a93d10d451195ed2b)
(k 8 16 0x4cc45841c2a48c92f22c4e445c598ac97a8c91527a9d868935083aca53d3f5ac2a49aa9617a4e45992d1a2445431954509709729c429390f622c4984d44d53323e24aa0854c5d25e9c89793509994e588c9544655148a845d314f52b05492d12b4f49994122a28a3453913954c888ca9184f44c4bd0bd4ec319172c42545893b4cc4ccd109d8d14f4998d61354b4bd854d4b0998bd515812c454cd14ac2c23f8f61624488b0a489da423f9192664ac8ba2a0a352cbd92b24c8f))))
(br 133
(br 93
(k 8 23 0x474b32745e82c9aa4d48d8a294112654ca1a2e25625699855c2251b18c918931062369c88d9432929e89989352c4f5112a44d41f93132603490a6a8f624aa189913905550d5322e0992a26a8ca504a496605296b4cca183296648d670a54f4166a59231061953908913514a32a824ecbd21c4ac194bd22e44407e25c2a659ace8c9110bd4f4a59173541b45489c97a4448ca3623a4f40da8d96728620c9183b2f4a29112825d446d5922e124958b352479046c8313a2cc529251268b8a997a17a2868b8b34d4166928dd4ac106988598418932a44c93a22424a9222e13512e2a62f9664ac3887d16e45c4993aa0854a22588b4825a9580653c939152d259c2566a9430eca585714b4d5310b71314d4a192522ea88989432ceb78286b99aaa988bac20652649a9530f256545117041a2ea195729622eb392317a54d1b0459592d64cc4cd1122e8da9227416e2242248e8aa4e82f49d25c2653150495)
(br 89
(br 106
(k 7 18 0x256ac8b788513a09e5884092e25a14e959528c97113329e49c458a74c450c9889d2765344454524a4b48e92a12d13a95a720408d60a2b8a4a2a4968959254445e53111160493a7a24e0f29c9192f4a5853c25ca724a958a79162869989597a52d6704ea4a1bc5389503690e458bd82b59c5453d12513924aa7a962b2445334d42862ea4a9674c44e87929625658a2e0d611229c8713a2962742781446b0a165d3d4e4264791430894f43c86b444d1)
(br 78
(k 7 16 0xd604716e4ac6b2641544482a8459264a84f13212d017154992ce4ac9a84c8f63584c83a0e44f4968b7a2a4948e8254751323e96e12e22aa4883067132238b72c49ca8204b5570f6359324d4d1041ab22648b8bd16f5045b83393524d19)
(k 8 22 0xc91e44387517a60ca993515913c25cb108b59c0872c4a0a8a111111325451524b42c519272a985894112a4b97b0b110e9a89aa9605d54c9ca7a14e25c9a8430f622d670988674ac8c97a3442c51719425a0ce2dd2519425d932fe28a2ce60ca59412c54302c51954cac9311594d4a4a9a4e56f0b1064a4aa4845c96a62329532824e468ac21321ec2647517a57843824a2391f0ba24a4ac93aae2ae549160fc4f4b71512ea55c938aca6a10a17a93a4a2b29c8bfa963394307d0b722c19c5b8d627a5793515a24458886a982992e0b703c21c9112a2c424497057c31a2233824caf4e45b8a706e8c6444a592e0d652d5713d1492dca59162e80ba5892e0ce498910d612e4583596e21a8a2324d41268b87d1411d44d49509549d1d022d155046481ac7d179504991522924b82a629afe55c45c7b29d3d0d111d4d4a9ada10e05f19c4a9262bcad04b86f0611743e8a74f48c8ad2c4524dd58481)))
(br 69
(br 74
(k 6 15 0x4c49586705659c8d85284b91e2a44489d0ae1bc4c8d520c0391d48f29c54c3d99e0a946c4387b0b523c17a4b8b0a2a5386a99e318ac89e8d53445e9752dc10e16e989aa27493)
(k 8 20 0x26612b0a545c5e8a61ec6789592e296578f20f227859d2b11b27655ca792b22a16a152b291529eb388ba961ec4b8a643823d3310c54c15253d530810a995243ab24543d94e2ce4b88f18c21c1024aca714c3387b16e45c930a6b0200a548d1296b185290604442953314ca71e43188306913918c5aca990a454a587b12e10c870a694e49852c8d92b17a3c95e2dc5d05289926652d1b0f615245c534a517a17a4189d03cace9987b1aa5385385e8a720c4ac6308358c18c431530f22991e0d62f43d83a814c8f2944187b0c92f4a70892644e8820b08c614a418f227853c315331e45143c87b2ae2752b25c0831aca2aae19c9989d1aa5fccf13b0ea2245a8af1322729596e0d794d25aa98a61ac9897313a22e8d87b12b25c2190e1522b65b8408f24989588311125aa985386a9491024184c8d518c4e9a213146ca694145c26a30268a364ac5ccaf4cc204931753d))
(k 7 17 0x9892b2222224a8988791611525ec959532224a854c951b4af08615a3f91e08f0a64e43da561ac29c4a95e6a89d053c4485d2a68b86b16b4ac0cc4a94b50c2c4539520ba3d95e21c8114d15249429c8129613d296b894d1629a81d8359024c96e06f27a1852b13229c97))))
(br 93
(br 141
(br 94
(k 7 15 0x14545d332a58924627eb695324a266494a293912527654d3d50c8f8918b39491ba275392969a8928b58a4a662c44f4471129893516b5cca9aa22a60894d4b108213c3c94d1514ec4ed8314926aac89a89aab250d1f46454c4954309288354cc592b08950c24a4d4d1aa645814d1726a4eca7544b98b2a4647d21)
(br 84
(k 8 18 0x1234c48c89ea4214c28c8fad64ac2a616b11c830962b69190e14c4fc17d350ea6a83f96e0feb392b29c18927a4c943256a49350918d54f4a89354846f0ee01353d48ca994d2323149903d0ea9a8c6159264908b593d10ea986a94e4584fcb2ab222427e2151121c9c81e53d4ac5249ea6a34e26a9191d59c444968aca6a27e4c89f9aa518524428b7ab28896725413ab2889246276969629981bd3d26a0a560d5113d50c4842553d06f2c44f5352b2246528ad0752ca8ea6226a14e8e8cc94aa489e9431432469094918956c48cc526429c588588368a2284490439432563eafa28a6a8ad44517)
(k 8 21 0x9e8c189291154c628889329093115126a998628475211493148b0a12924742948324a31543058aca3886a8a88b294a28477132315310a307f0e25283888b21c4c8da2862929189ea669aa2e0418a30f621c4f4988c6c19491228b91f11d4cc2c4529112669a8b494915424a29cd511708b594448a724a3f8555442668b92326a388485115b427e8891d11248c11253a6a29ab596e22227a4cc631114852b2545649e9210d5544388b71069c8ac83553b48519)))
(br 106
(br 145
(k 7 14 0xf213b4d4b30970cf4d445c2253524e2dd310f24a84c8891b44d44b8551351122d2938b74c44d51d0f25e89f92b16e3149aa720968772c45e89306f4ad31037a7a2756106f5643c91d2a41172a4a0a7a1b48ea2207d12a15213153c9524e4c8b718950453c5b8de9e85498a27a538678e237521)
(k 8 16 0x28c0954d45394654823a8c94610e9a9272cc2324fd6b2f447447496925232445351114c54305d14a4d40f29ea2214e2982ca9888956d6b1a346517096a82445070ac95225a4d5311192f43b898916266bd89e9655c42f428ca94e44d4312ac9352cc5eaa627e4b4951311532cd4105d14a4b4629270b15449a89aa3252d1704b27a16616653a9e1571571aca754c27aa98b35042a44a94623ea1852862a9e4c8a19750ba8b8dd4853b02c54350429c8b132286a784aa4a45c0cc4c4a922e20e4594303317a4b88395e17a53a660bd50c4306296b22c50c7716e2c4448988989164943e8990f24a888941484930b717a1e4499170792a445d4314c29c6e8ad9a72ae938a883daae9a88c87e14e2993312564c444a91412da3069989927645c4d488a4aa18b692516d2a5072cd2b))
(k 8 18 0x59d1727652c50c5b84c96529a1f4a91211e4a8899921464b1099232ac8aca720969164c858a2e23259a820ba152588dd4d409ca7a9189ca769091726626aa0825c774942a5510a192b1749a877152988149591628c81743c9321164d4a1067a424b83b9622197a32911514149474870a94ec9581845394f2a43e9254d4458b30d628c24e24a519621ec8e8a50a1892a4e588ab8d628cb30871621c8588e2266458c516e041a4e5887110e5ea8210608ea289d9250bd50c958a193345cb10b15d445899899a86b3852492a86598598d62662cca34640d61622f4710591545b892aea27a968b4a3aa482e8872a64492a24614a2f49a91d5cc48d4111603f50429e264a948c45b122c28b92508b1ac2dc29e5045b85248c458b3146c48a1a2e0a914f55c5b87b0b126a4745b8ee504bab121529c8a30fc53d734ec1c4974849d)))
(br 89
(br 145
(k 8 16 0x3db022f654d4b24224216240841c484855f4b093a11d2753909d16252d530a5926272ad93b14b1acd506a8a71ac3d92b604b7016c932dc31a860d614f1ac418972743553b2b693820ea0897a722a8a59412224c52711d56d331310588b6ad84e4a4a66a585188b88bab62d8205212729d94e14e9589093a54814116cb713295943131272a288e925222bd896ae224ab086a9a227613a95a6a2564b44e93554d1f1451a2146408a28d10c922254b1217a5049d09d14956d270be92b1a25baf629209552493945504ac94d15209d56cb10f6b084395b2561949d94d13a28a444c95b515)
(br 153
(k 8 16 0x4a82725194d52cb08aa0c69d88b0470810ad1aa1aa45d3d24c9d82241718c2c46519c45412cb128c5049a9150814949c93a938292a595512c9e86b15308e88e2755b22a2c454c6314152d2709d16c9da5e2a60b09020c94e4d528d3b1531394ac494d513b514671611aabd8b08539aa978162d0a764bc1540aa2ea5ebe897ab22763589308e4949d1833162f42644bc3927454c4bd8b22e6a92b0419464553b0a625e159168c8518bd0b118c4589d276838a088894910a2246893922e0650ad2b18cc192706310e57c9a8928a4a6a4c54b11724e47c4e93f56c4b1172828ca8626a0652c48887527221c4ca8a13d2c42729d92b08722ca713909644416ca596222c8f88e9112728a94640812ca316244414c8b54c2bc2085b16225415a43916498890a79461e444828c5b56c8f81b0930b61584980bcad9460ac2994e25829d3552c19c24c9514620e3c8dd22c0b68894b26a3748c9626a862cb1274a9)
(k 7 17 0x24ec194f2a626a0b1504a691126a928952929e84a9123582fa2a692a7a4e49d0a09622329294f1ba6a92625e24e60407c5b32655c4b9624e429e58952ad85e92d0932dc54c2a4d514b34a605354f4a7093049aa2c885d29e2d49c8a885892a5b5650b72a25389eab6a28458d51212222685483d85b2dc9505ba8241ca1890ada4649aa8a28a1025b83d8b7354a747c23220497a8a44515)))
(br 141
(k 8 19 0xc211d30e54c8f94e4b4a4952053a62624a92de4e4a49192869981b4969524941312048e898af25a44c4a893f2ce52d1729c12ac095152492a7a2220ea1921b41b49188b21c9694e548a492a15252a669a8368a516a4444b87d0408b709190e2d51d09a9526a861ca94449c89729c2f28889c94e4c8a54f5210612a22464b41841a454c4b0c2968ea2222247d0750c46549984cd3d1f56515b11910656c15511292264750a7354a2a9a1171f4a51ba5481234849d87f262c491707d50c0ea15431afe6442e92514945d352a22d53d2322b46e9025881aa9994e23a13b2dc9c89923e6a86d16a1f452a7a6888f84591712a56c8f89952c1512865bc52ca4a2e495214f4ad890a3e2785254b1324e4d12661a230829d1f4649d)
(k 7 17 0x13a1172a45b3162b62dcd10d654c9f849c588d64cd3524218b12c0aa2d9a21fc5b8525330871211d49894e47c688992a4135505bb45c24ea48d116ead826a8b88f2045885b2422a54314f0a73446798f0751c4b387f26a5346b0494cf27a5353516e47c8b8a69520d645c908b60d6ad890a862a68392a27a34450d172b61a28a8f6a589a84b53122a565170a1a2e455490a5a7a5cca79432ae25c8a93948423e9a9154fd3b))))))))
(br 93
(br 136
(br 110
(k 1 0 0x0)
(br 113
(k 1 0 0x0)
(br 72
(k 6 13 0x2a21e4b11210a95351b0588fa2422e84c966ba83e9aa12a3696d11a12a56858895a427681275441b4569528b9752726a8b304a8a93552128c3b4c5)
(br 106
(k 8 19 0x6d0d4a724740854ada95442cc95acaac93513145c15a51aba0a32b5910529464a8ae85389989a6452b27e099a3eb0aa2352255174f4134aa9625497503121ea7a548950ba0b31e47d18a2c28ea420b32462b412a9890711757441d3f4f448d591172c4a913d4e49a85888518a254ac87d484146564a926a8ca8a0872b48e88d2ea3880aa9e82a88d1e42aa9ea3a5a421cad0da05a1b55d09f85214e10e14a2e2ac3b94627e4ac5193d254589525d489)
(br 88
(k 6 13 0x8d92b0a90890a91dc25d2b13242cab05f0312ac9508913f2a44a85f28a15c52aa61212929e95b23e27e9891726609916eae85492a0955648baa227e908a54ac2a4448a692a1ca365a8b3)
(k 8 16 0x2562640ed22c992864ac91a42628872b228c4a87901868daaa25627e0e25288546c1c44c9562bc65a42628952b228ca90a105084b9169083684c91621d2b29224228d170a51dd1b079132a28569561424488d8b71170f230e5d52b24222c4853f08912146d532641172655922a544cca8a4a85095327e0d6468cf112544b31152566645844ac8523e5584ccab28c55c8a92b05f15c5148b16e12a21c5b8a32ac30dab041d9f214438cb146a8a7a2662c29e8cb13d2aea19912569f818d3d1461074f4438a29322dc2cca9946256558e6c189f839aa64ad2112326222429d3d0874e4284468ed132294a313d55c3b48f95715d15b21d3d4ac4ac60d431122567692a23e2e656d2b04486d21465a7a1121a4a30c194652aa227a22e177544ac9656547691f4fc528ab4851b2a4b5))))))
(br 140
(k 8 20 0x912c46f0914d452865ab22425093911b2dc6281bcb121c05f2c42748d8de2ce5297a1412f5391262dc13a4fc5b850cb793aa08af2365e89da2e38d2104897a564ad0874b49911b11b18a14a8b9354844848510d236568659210ad46d59071112588b72a421a0e6ac89d21ca2859852a764b48d9174841e445d212f442c47c1e48baa29094d0a507114aa882b5594fc24cac9914c447d2116d2cc872a44ec26206f59c8daa2548ac93a24c8727221aba9412241061844b842c6f2649d126224346908fa1665694d09d2141265994f24a166318994b42363b86596686832e98a2e13a99859932549626a8998c51962dc5691b13b18a46c8f8e326a90832cb322e588d6020d3f46c4c957166454b129a1ec2b42b49294d2c454ab2242454a699f3225d4569590d65b9393b413214a658264c19214eca904353b264cf3541592a48b94127259ca9935354a28ab0ee9985344493514a548b146c488a11c6518dd)
(br 144
(br 110
(k 1 0 0x0)
(br 88
(k 8 16 0x11709f92312e4a89d97f2a48ba365242465b89d15146d5708ba865e828d3b08309d27ea191b2f42ca46c5e9414f5231452361362ccbd45c48c4f561454cb09524659427a9197a57d070bd2a604c97aa0a8646c498a516e9288f9514d445c49865c3ca2e0f2378149171f4b284a87133c45c1e4b31656909287d254a8ab209a2ccae88f8fa1fc9389d26454493a1a22e1320febca821272821e53d48c275352f445ca1865a3626495862459a2e9182653d5942c241d2309d25a2cd175e44ec529175748f9526a89d95711b50c2945f22a2cced)
(br 84
(k 8 21 0x43427a52a36071294b70d227620e4f430ca546c29565044aa25591547423a8d859a7676852aa60a5a3a8d94525a9189f88b08f9068d89d14e26c53c711c6454a8820d3b11b50c9584ca462369c9352dc0f23988d89b26aa196f2462464e93922a2f25450d32cbd052a462460a548c4f45745f14a8e96f23e8d88d9164b499151236a182c28e8a548c2988d8e2071a462ca8d932284bd4e4258658de23a838474cb0cb50c9595324c30c48ccb4d411b1d420a461bc1d5352142369f9da6285e5232ba21a5551b22e2360a345c9f86f2ce2e6ab94b4c4498b3045ca54ec68d3558422d5320e0dea192b5444ec0be0ca4b4279064c89548c9a89d89922c1065294311b2869183796614a1949f9962465ea2e22e23652c5789d1969193f1314d45b8aba9e53822eb49352eedc93133eae80dd2328657c9a94f41d3d13f13f4d4a792b47cd5)
(k 7 18 0x2dc6288eab218a529230c52b250451a2e28a1ccb31174d43a89c8ae95116a45c9aa3616e2b23c95126a46d45030c41aa28d8f62368381ccb710623649c7b27450c29d1b16e5580691ed3546c5ba4a5e85b925132768e3284658d5))))
(k 8 27 0x17a246a68a694128c5690712352c48c659352a224d2b0999525748681124895255c2dc48ca94341752b0990ba1126597a5aa3602f50b2a21d54921a4fc9593546c28c4184189332c92a2e3984349b0a8a1a504a188dab23b886a7e1523992558452448c869172a4a08488399964d48691515226a838ad2f5450bd20e17a25c9f8a90b54ac2b49125a1525b85eaa24d441a365842465b89310649d0d15e4a88388382dd3b2a48b82650d04aa2e2ba919522869590b46c0f24c97a27e9296a328264b510a28c499562cc718c484b51706f2244d4bd2442c84a93221aac842a8a12224c4193f26a43432e8b88b89a42cac9351bc45c26a9a12d45c370cba2e4d49989995e4fd4f08589da4696891896b2e8b93f10d57457932132224bd2a4d52c40732d4bd16e28c55891152508dd18a98939))))
(br 113
(k 1 0 0x0)
(br 87
(br 133
(br 140
(k 4 10 0xa9256498cf13624a5e9172c45988b)
(br 136
(k 7 18 0x4d8cf0d50ab1a26792a0d53445a8c92cc2dc769524d44ac4ac648679aa9c89c8999161cc214832462a61565a93668895aa24d432434410a4accf2e2234649aa9c98b2fa584b30b72542641ac3c992a289594945414e6488f1da314454b72a53d0a926a4ac648cf12a2d42d4d11610918c668945454b1)
(br 104
(k 8 20 0x2cd2516e272244d52a646c54cab0bd054c76ab29c93210625a13a33c548bd4e4b33544c4296988e64cc4192346c7909684c93a325251561928d8b509994a48c8f08326248cb704c88123a23c45a7207a989aa2728a8559390399662244945ea46a997d08917a474a99312468d84e91d0994b4479aa3c81922a623d5917a5948e9329c94126210a5b85b96a2d2106ad85ea462144d53146c2564b48517a6a849499a7216a8e9411364d49d17d4545d4f42ac2a45596e2144b4990911526a92a15654c418d50d550c5482ac8f46c4c49910a2dcb1)
(k 8 15 0x13116a0854c54525a4544e43552b26a1ec07352d2513d354b3059aa6514478b7256a089291b45c4f5311ac16a989410cf22a2cc9a87b25a358911522089c89881acb349445892a7aa281ccb0a7228a9291e14a4c4a19232ba22e1cca90f62f51b125125075204b319152d530b3354790d509e90a23c168634e42152d22a12228a585390a923c584d51e4931251170631522551b4c4428831593545b89889528245c4c9265881660854e52b2a25049aa7a104488a9324a1))))
(br 141
(k 8 21 0x214a524618c9a9a21a2839624e42869890712e1312c654d3d05718aa88e60c61ac532b62742d4a32ac0daa894e06a4445184c8629111112c42c4988b50da5dc6295b14a8b831a5e558a73442f5190d1325330b714e3d805898a2451712a999250731126886b2ac2247f0ad9192ac9d14e4181749098a464175110c52d45b86b0fe2964d4c922c2c42242c4ab0f66883598a4cc2ac830ab22c2dc2c4a32d45e9191927685a8a90a90b50a21d4908a9344b104c444a7a25c839625e82f4ad8a33449d05889a0ae1563587f07632e47a9220c2f4a7314324888d112e13d3245a8bd48c48d213b49b)
(br 145
(k 8 22 0x2448688551450cb53249c867a4210d3246d22216a4a8649152dc33c9a89f8ad86b45d4b06b12733c5b00fd1749c389322dc204588b718c141274ad88884f56d4fc991626784a84fd6d4f4ad94e08133c6316d454768b726c2dc7b3444d44d41229289aa721223453115a2f45a9021a2908468649362f47309a9a28685092711a2424c9aa678a91430812724d88944444446888888b12648a90cf585150cf05b26c6a9273061ac26d5b1274544c88d1524e86483d8d628c909da27241cac86a88a8b61acc9132284325411524c416d114ccb308a88aad645cad94623c3d8b71da19e2dcd517a314bd8a920c22a17b26c1346a9252863c9666489d12f21a568a191145c4a8b72422a4588c50c93b493)
(br 81
(k 5 8 0x1394d4459310c62340aa408d50a718c358678e664919)
(k 8 24 0x3c9a719c1454546a82323caf649ccf22c4e8174d516c4646b4bc4d435a0e2545043269392f1922a89a8c60794bc8d0a72a43543ca3225449c5493d4841192f4628b52c4a993907319e09a89ca0e678a93061cc9e8c6a99150218e226a6a88391523c4c9174ccd10b71aa2f4294a498a2a4530630e612f18ccf484ab0434928a8a0e194509192425989d17a1925689533c2f44bcc945453873153314589360548b15f4539a2324162a99213142a633cd119231453b160c560c8f0c519e4e43984a9666a807d2c48a939344ab27a1a22d49516b22c3442c4c527222c53aa699a2295819225a9603c820b165247b2a6678950d116525c478588861cc24a67a7a0864488385899e4e9560494853446499e4d833d493143f8588399a22224e5251172222a4628888ba3256d117514a4a6695a8610a56c54906054d2f20e29c3d9151aa1aa19c2d92b1191ac83a6624aa19921744a9212cc768b718a2c493)))))
(br 104
(br 133
(k 7 15 0x18c46c318e621cb7852aa608f49445c3188b0bd1cca985894a15d18cac93948d1b07311e57c3c8874441cc88858d3123c1cd155bc21c4ec5ea364549d26c67899899856458a6647853286889530a72229c82a53146c50c730c591b2a24b56309e4549c9251ec14c3996e5580ce22d111ec2ad3d2964e4b784447354cb3)
(k 8 24 0x33c5488f11f54c4548e93a13611f56c9d149224102a599ea189d89d14345c96a4e2628689d9532dc2946491112329c588730a71572c4631431628b88f95114315954421aa89315c48ea762a2ad82461528891d2764c4a718cc78a50ee47c4e84e87e4fd3d0a91514f45445492d1490a950ca52c43d96d14b2751728c0c6b885385248ea622a4ac9074ec4e8a5222519160f647c479512f4324c546c25c18ca1a2245c62a562224ec5dd711312b21ec9d9774f44451f0a72942dc29d3b2f42c51707b0a528c9d0a3474444589532ee41cc512f06707127a998ada3688888aa6262a187314311a33c9988a952315070539154f4678f616329c254890d65ba56558888891562749d821c8d08118c5489b0a583588b2348a88920424e5293a50c54a662664e4a19110f6398a0a1a518678538cf4452b12b0cf4cc8a91f41cb3))
(br 100
(br 141
(k 8 20 0x17aa88ed0975848f89110721a589361365385390b1ec5cc31492a4650ca89330950ba4cd1d0b114d22e50d612a29699614e4e44f40d4b12865491f28c5242a52d1124948691730c54415226ccb0e23992315128c25429a4f5a11514ccd290711751496899a9254854a56434b113d25e48cb704087345c9c89121a2f48913b09b45c1962c4a95244086d15717f194a498627a186c484d92d2ba91a1a13630d2b314146ae97147c0912542e97a2c42b229ccb1368ba169883e89ea3e29c6584b98a0a70be4a8c545c22e628da01ccb132d3d2661362c4538cb3144f48b061a7e8f952071294318430f61b44a8b723e224a309542d11)
(br 134
(k 8 16 0x1410b584589fa829da3e41c978b11393b42729da2a6188aa920bfa2a524c324e98841c8a9460a341d412ae2b426d2f14d28247c5050730c28c5b8c34c5230afa9229662848cc52c422e9792323a2eab88a5a9a2ae14e98ac229aaca7a27a2a4aeb0616223a27a4ec96b122baaf891a4e98af224628c9e84d8538c54f458abaa08458c52560f228d3d4e429227a98a761464f5270733156f096a9222cab93d20e312a693f1234bc48d4b13d49c4bd390518b34ed3113b2464bc4a89892f3152b454cb)
(br 162
(k 8 20 0x25a45485931272286548bd061a563b4298a70c654c8b10b1ec1623b8319232a445458853a2e4a845a720631fc9e97a6588b843a2a30ca30c994132c9191f13d2460a72e24fd3d15a2965e95d123256b299625650ca5afa0c5575414c429c5988f16e1ac3d892916858a4862a2e5045991f30c2345e93118a26245a7214928c569571334c452c978bd14659ccca721865ba2a40845c30d2f16e24651a62584455590851322dc9c9315040fa4f4a8a4a658ca05194307d11e91a2e58c9f99622c2a44598614e598598b142d1109992a1168884cc1844a91142ca19664ac3d87f2642645992e29c18a29c8b23c4c46196e1862a4a305891712a858a6a2a1ec5e95906b2cc9b13110b25a57c9993d2b22c44cd2f296a494d2822a22c44cccf14142c10a67a868b8629334fc45452ca71412c52b32c73)
(k 8 19 0x1310938a35244ec4c5732168b996216b18a68bd27a3b483a860198a31dc45ca90c522c2c495111272c2896af659c5344451714aae81997a18a4c48893924a50c3f88665a661111628b88b98a50cc303389ea5a15254428ca512331453a2e6587b1163b44742de54448cc545ca499605d4cb08b31433cb145c839394c53313f22e929021621168b8ed26c09898a408a545c4a8b323e3b4c358430c13b23a494a199648d170c34c44c50b272478b30b34fc5e8ca4ac30c2cd2b2d614e4589b076a4626c4591e16e2469284c9662b416639a2285822e51a4614e59823d1130c650538ad0c25983988b2a26786794647c588c320553))))
(br 136
(br 84
(k 8 19 0x1491494ac9091d15b13cc50f225476818cb114a14a3b51f28c918a89392424ac918a726c2ac314292254ab16e58a563b43f96f07f58422d450398ac96727aa68a314a559310b119c9fa860672ac9b09b48c1123223f92a27abf860c9c92f22ebf98a22e4cccb96f1452bacca928d98613911b22c5149b314ac89542c47cb315f0b718c8b89195102a25291eb0831852a2e2651b4f45bcb091a12317d452c42045344d962628488458a7a2e478732568a825d45236236514b11668584d8a89071074c41e419d2b454b10279628583384f12e628988c5584455212accb)
(k 8 19 0x3d8952565b88b862a566190b166090902a299e0a49965588114d1ba3b5751492dc1962a2b099e1432ad7911a26c5451516e09e62a5e4e442c870a719e50ca891f236314448dd0b73b52124430c2569089098610a4a8908ab19e534cb03153d594768c291a26d172242059907904513630d170929860e6658dd2042a61a4c316e1ba46ccb09099654c918871362248d88f16e3392aac8224468632e61331cc8f24619e224a313654d170c546c22a5751712e26c8d89530c85830cab14d1863890b0c326c5b82551b32ca9a560959231463b8c345c8d8910c32047913d25626c33cab23690a92588ba81da5b956216458970338cf22cc517d32c1624a8c519e61a56047a56458cb15650c978a30ed46cb7a7209b1868d9612a628d3f05599e59842ccf5142ea938469272c44d95f1491162dea298131476a2e23e139314598952e22dc44892a3e9e86784d8fe368a192319e2cd1d15d2c42dced48499))
(br 144
(br 89
(k 3 3 0x1963b4564cf)
(br 88
(k 8 17 0x2f44ec25e45d3127e3184d8e614e9186b23e3b4594c546c2362b88da922649290728657ca30ab33c25e25aa194114a41c6eaa22820b75c452a869e813d504aca865593b0fe6784bc73163564a093b45445c1c43190227a2b2374b0aa25944c9520a54ed271312a2a18869410894eccf28c14a9e9790a95944f52728227a16e1fd653140fea197a16eac8a199e9199616511e3b40b2174cb1baac85248f5e423c790fa314374a107d1da449022641da4285507f112236478b241c1fc2e93228634833c591322a2bc89e1151fca18cf2a2a484792e4a826d1520e264678a0a3e0dd23d512f446c204868731566595720e22a9791f2a4c3)
(k 7 19 0x4f48a89da8247ca31da2944f4bd18a17a4585291517a24622a5e8c4ac628ca189908b3145299647c474629563b4a905e8a723e548549323b4a0a5609198a4086122e254549490d65643f85491223e13a8a97a0fe2843589d2942a44f4918b728254c8f98a4c82047133c454919da6184546595226c91)))
(k 8 18 0xa18991510dd292a195b23e11e62a3622e9992513d48c1362a43c97a17a11b2f54912a25c99256858851432368389599e12a5b827e8d9521ac15146cb74344d8ab2665189983388b8c60ce9192a11e21810b175592d68b89b14e2dc7311b1fc294a312b2369f8468292c391a8b93f0858c545cab93d5746e9021590a3544812e62644a81dc992b233d234341451349e88d1ba398258b718c45d2314314a48c2dca68a72354908aa2e544ae8dd117534a31452b22b28da7e22a29aa8a1a0dd4ac565172464cc9e949594a9067183216398430731fc2449ea660ab2244694e0de29d230ab12b1ccb884090b18c54485a861122a41e4994f442ca2a464797a6584ed5f18a54403e46c950b26252b12d2362ac869321e4286468cb2ba4f4b092512a1022e8a1a462644da2e08145c4348ba9a454204ab28a28a918869234b446d2f2a429aa88978398e2448690c2286838791520ba0f2a188d2ba2a4992f4c3)))))))))
(br 138
(br 90
(br 116
(br 100
(k 7 13 0x7f10d11f46c359220ae5249eaa23048882ba7e0ae2bc56a56071434891691492be9f91b1462344cc9f91b08f49c51a2e1292365888d9222d293a5625616e94a221274acc12544ac234458a514e21a4a93f046a5246d175c424e2551744429c4449521a288611b44a44348891221a42ca7129514b3)
(k 8 20 0x9143442c478d61160fe0714349d2346183f828c6d12a4e8910c22842da9f93e49c9096e9485b89d27e2a42447f594254558269522cc0af4344596e45c598999969497d1515948909b2a214622cb756416e27c2445b91a285292fa5645d12b12b0a946c1c461a1a4844f8fe2cc0be618cb22422c549560cb1823893a16e11e4f92b09f46c46ca90712ac274b3594a506911a304908b315227c4a4b729c52c30d3f24e4cc30d1711746c5789598221a45c1968687d4fc9681969992712e4793f16546ca290d52445c558a48c346c1f53f0428874fccaa1a2922dca312eac95206b2dc8b88da5615e4d84d97e2ac9f2c44cc545292ba4f4cc84cc7f12745d6f1274fc4f493afa22eb088f8bf1494ad1b1335142a48d88942c45ca70af0fa12b23c8d9452a427e5b93e1742dd3d2c511))
(br 153
(br 101
(k 8 19 0x6484e91b1290618c95b5171465ec8d17a36cb12223041b64882343388f2ac3f92914a2ec519621b62cc8b9293240cc5587f0a62cc310db2ae674569252d64bcbc9292742cc2948f12b1fcc10c101c99e1fcc91b645a4e16b2c49d94f22e41c92895a522364a5490b1244182b78cf22ea08b32722b21662925051708f5649592a64859cb344433c305412564e445d312229ea1612b3243484a4a745c908ab045c8dade4bca793f2561fc772c4c50b08958ce4849db0e2fa124b294d58c5ec36c7922e9785292f11a23c539161494a52d0fe22214d4b50b25e61c6d9211310468bd23c378f211e17a37916116c3a2e11e45c3fa4e14942c5988b14929a838db58d6f0518b1252276244235111862ac5285b43e91e58a921625e88ba5eb792b46c2f45ec8d07f146588b68972941a4c54fca9)
(br 81
(k 7 22 0x18244422eaf8c92925888b8b30b3304246a588b484558589769385249796215f325112724682744eccf0fe2c52715646cd10b108b01e41d2ec1fc8b5ec45d5f24e59d11082236308449021865088d8bb2be4fd312722222945089f1025f8b795b23e4bcd186127e4e43128d93929c23688a9215a618b3324192112086a49312951b11b29c4fc870ad9491f4b108f912558949666885ec4e56320e5d92f3564eca58b18ed22d212a46d8e1)
(br 109
(k 1 0 0x0)
(br 97
(k 7 18 0x8d0c51924bc9c91e15a4e48508f4845b46492141c3251113713946cb695f25e494838ad2842364087f0c222e4bc1fc62a368893911b4c46488892f17e2b42c4c9262255071290e62ac9b91b0fc4bc568bf12a4c464892056cb49612ba8daf60bf5ed1731288858992222ab89fa5e0814450727242897833a0e9095216145cc1)
(br 96
(k 6 15 0x2248b3449c84dc22d4b2f433d6f0b5a6e51c4dd1114a274c59a217e8d8b152411d4dd3d2622c4ac8ac96729a2c5454ac14aa48529592d698a2e858e1)
(br 93
(k 7 16 0x8da620958e245d292822cc528c527221490a0e12b1ccab82a467484c391b0732f29f8458a6156256858c541c0a22948e8af956548dd19e234908379420958ce2a4952c4710912cd11088815d2911146c871da54889282274508cf156568e1)
(k 8 21 0x52494811e648b3a524f4d11294ac4a4a12b29286891b4e4a08e1023d5926e958a7a7a12a5f8dd06891e5dc37891152a4a2217a15e2524444097e688e122e4ac9ea0e8592125e20e12a8891725e05911127a56ca946c4c415258a229595d08d058a9a88a9262888a4215d444469223841624a8858858c505b10b2bcb146c9391e484a582924a50b25647a4a22247ca5a722524452f14701ccb15f50b12f19c29258b42162b58a914a07d1c5111c2839a2054962c497b2824e4908d124a57c12a8391b2724f424a0e28d91e58a163849797a559230444cf25e4943b5212144e929052c9d252859832ce4849e95f25e18c8889724e6896612b3245094b08919e2fc5096646c324629522acad)))))))
(br 145
(br 141
(br 112
(k 1 0 0x0)
(br 136
(k 8 18 0x1521a24f49face65c2b6548b3a2ebd88d2fa2fa938a10539492a4358358b114e6896e0bd8a51625489559cbe8648922840c65345796229c2c49f34410ab3847a2e4bc9f85489f2b4c503387d11e6895917e0691123e9621a2ae96e4d83189516e11e8b92732c27a2fcac95d26c43929059c6895d5fcc98b726cc78af17ea4a1609b1fc53889102254858398970ce28c3c90b12a1365f92f3447b09e88b97e0fea395255cae85eca94fc979861271dc31e5747f15927a4dd3f2a4bb)
(k 8 21 0x23a13d28c8918aa685ec9b312474c90892042f6358bf2f4859a231249c2a49f97115e2f44a8ad26c27c4d96e15248858a1615e033a7e448912dc2f86f0a327c858518912fc29a588928bf0de2f4528b393e0e24e48e89f192bf9360a698a0bd10c9296213e3593607927d0b14e3991e688388a3027d3f26c5f82e98a11e27e5b8c5216649a222e408f6a485b90b0952c4cb05e8955244f8d10d12dc6298209b0a905894d23c1a4b717f52c9b0bd1ec408c18bf13a8ea92688cb58405fd2d22e4ec9f8e21625187b10216265a9230497992285590a9102304c305897f13e688689921492c4a905489f3444686896e324a3149058a92b3a160d128c7b05fa2e61842c5b962928938d114942cbd16117a49445cb132c16549c60cb0ada24e64a929fa521622ce15a28c58afe2fd49142494bb)))
(br 147
(k 7 21 0x3244a43b82c468a9a484a31921ecb70d11764d84a4b742c59819ea595b17a4eca69375244488b99242cc10bd14a23430e0335849d27e28c62a4258859b5a242a085154930452d9f11d1212c53d19221a4f54d2d6658db060af22a46d8c94bc7089b860d3f09f484324af26ca786894517e23c851211bc60c4dc90ac64fd611172ba306be84a54926ea68ae9963b4b125e36d11)
(br 93
(k 7 18 0x2f5291424745282569493f524ae8a4996684b1129504b59390f62142fe254a78529965487913a17a5085494616e4d82a5492c46dc58c5b5290f62ca51a9213a8eac23152108d1425685ba4a31231445c4fc17c508b729e548db25262485a6e2f642c7915c4fd8708e8571374fca91661b46d8c50a91361dc43189216948e6888e1)
(br 87
(k 6 11 0x24a4bc2ccad2223042dab39212962528696e31413e5b868a4a2ae888c142c2342daa692919e518c54fc708db)
(k 8 19 0x2cc9b15a23c5b81fc8f1524944441acb72522b42b4c50b7252b6a7e19225c67182384c30c11368585286702c5211221b56d0a9314a09394fc25217a4792e2c4c918212e8899618618623c8687125c5b90b166398db022e4e90d664d109d22e4ec67a426ac5488d16e1a24352d05ba5a1e52912928a648689390b115b3449297b0f221a6493952488850a4236d5709da426089c8504c91622fc548cf058a1a2a4b714127226ea491d06b2dc409a21a227cc107b0548fe2544493633d115ec9482dc1c4cb524689252c216132ccea424bc484c112118213e3d8cb2964ec949614e56d1b69f84a4a904457b124198a12962729d88d1962b85349c8aeb6825ec48813444a52113e5b85289ca5253430c9b89b9361cc479294446d0b71214ec6588d1212a4410a909259c5885496d32c5353b1614e4584889a20f616cc589b2dc484c15246dac6384a3)))))
(br 97
(br 109
(k 1 0 0x0)
(br 112
(k 1 0 0x0)
(br 96
(k 5 13 0x8d86849589d45c294bd16e1492225b9412549088d9963f89591b5b42f48b89ca429d95f)
(br 141
(k 8 18 0x27e12a2c45b4b08ad24a2f53f4a4bd858895931564be8a545c5655d11705bcb11bc204588fe23c2a4a6a7e29a5e8aca2e94a920b12546282dd1f23a3143f8a89a914d1516644ad874f4dc92f08eafa47cc3ab2137196c197169494a7e5488f8bea7e5a4bdaba051a6e4f45f89e98a4c49582b4c54bca90548c55eca10c5162a8a2e1960d22c45bcb72a29b854a521629882a4b14ad4944458442a1a10e0448caaa2315372aa4bca5a7e02f8fe68d112fc988a592f26e4c48fa562f4a921a9c8cb81524d8ac9292b4c51462dc4a8629129897b08108b23e548970408f20f2548fe28c2dc9514912f2dc9c912a882b48118416e4a92902d2a45250d2c41fc2b4a916227a45c27a2f8971465492f25422cc5444c9)
(k 7 18 0x45c5492f13f13724a2a445cb1484a695713f41c04db0654a7e2cd294ec2c422c08947ca343459858c4494621a9f8c545c4348b8fe55d3b32488823e41d212ae152949161da41c4dd110b7296949761112ec8389b29614d222274339251369f94b2ae47cb725e32c4796223e4fcc903248891a838838cb314318589521fc5d94b25d2b)))))
(br 109
(k 1 0 0x0)
(br 89
(k 7 14 0x988a904da1a4a52b1271524089390d0cb4a48396152ca09211212ec22e9485d9228889592928441cd1057886a0e6492712521425ccb14214909d4954b27a49cd11274444a45097685812e35857916224b792742c13e8593a32cc1)
(br 81
(br 201
(k 6 15 0x2a5072ed3b0e145c888c918249c25245ca096216b15249c94893a9a8b894a0e648528ed48414a45982444cb1a229a8f92f)
(br 141
(br 112
(k 1 0 0x0)
(br 185
(k 8 22 0x2ecb588fa2222c55858a2e2fc2922ed11294769522041114a4b1272204459124344f82348f03f83882b94e52445c8f10c0fe5385247d5114d0a711e8bb1222e0fea4af65484793923e11e47c4d94e2bc8b17b15e3584792722226cbd9122a22a49513113b49d0d045ca9117525892f622ea8929222174b107f27cc9142159544254a889f3240c693a224e423a889495ecb69822922de2fc192a6a2e14e0d23247147426e8b9020e226cb101c4815f4a6a52a888ba222a21ec5585890227c978c6071162478bf25e4fc948479020d64f8630a51fc295ad28ab689789dae2022d3b1fcad8a49625288b97e27c8f92f5342c56b08913e5ac4aa3a4a41a445c7125218c588953241a4a72a423a8b89f8c1a3a9d82e91d2d66493125e1511c464a521424dd1149cd1)
(br 209
(br 104
(k 8 17 0x588b491d08fa9a4753b16111227645c5fa9a0c21049d07d13a58a922f2979310ab13f4ed392942c218c55a3a4e48107f23a2e80715f55124a4e42e87d3424089b1529485253b027ca924ea4a3a4bcb4893a6215e45c5347f1171124eca6a3a276574a686329c18cb154453453551272495293242c42c4a90d625e938a744423e52d4d23a0fe4ed670548fe52d2917e0fa524b101b4895348e844a529783591f05e5bc52cb38fe1529794e11f2243691d1394bc948a7444b7)
(k 8 19 0x26216e5242dc58a62548951310e28b85884fca94c4cb0812fc11a4084c47f0e223c1c41fc810c24fc1fa2e27e9791f2a42bc3f89b1ac2bc4789b22445c4a52d2c415a9f92911e45c9f32445c5244c49f94d25e47d3b32476951434252306a494d2d6434448bb1da2aca912d26eb89614e44a4a111723a13e1fc8f95d11653427d27324b686496e4e4c100da548bf15e4753f4dc1529baaa29ab88ab25e4a4555310545372a53905b9522fd490c127d11))
(br 193
(k 8 20 0x13f10e0c65b952204a4a2207f294bf08d32c4f90d1310ed434292528b72a45788107727c524578a49528896213f2a4b5a7216e4e48892730454445c8892912a938b11291110a622c870c62c44c50d08e95b27e21a2e2dc0651fd3f0fc4fd1f25e0ad0cb1b426ca516e3f91f25e22e868ae0e24e45691721a309521274341a49523e2765b91207145c6587f16226c4a8d60aaa7e45c7f0a623c6550d27cc90810fe047a764449c8fe4bc869920fa9482244a9252b6624a4951324978ab13f4a54d06493e2241fc811568e89f91f15111d09b5249ca763f844a6215e9784491d2b60fc49d1725e3585347f4442bcab2941fca893925223a4f93a252444a696d16e2520764d8ba1128682dd491f45a43e8b495b45c4ba4e21a444a92c4d1)
(k 7 16 0x98858a2e4344c4ed03896215b34a8ba6259459ca893b5c426e8ba2247c45d2f13b534c91114e41625484a9922dc4f9794a44a4a10aaaf252426e5f59518c5288892953425a648a4a9a5f4888ad93e2944447b45c14a8bad616e47c52858a22558648a48b72c45b5bb1894a53b3440b122224e31ab68b96d0a72dcc1)))))
(k 7 28 0x16327e5492115a4e4a68c91824944088b13e3453b2d667cbd95b26e5bca5890a3e090aae204b58d11923053b49c1769da2e117116204ae89f2924353b222344ab25e23a0528ed4851715922e5494d2c452c8395b0c6a093925221a24a8b893ae62769b844b0629a55d63093a2e97854a0e6481923ba2e14a45982444cb)))
(br 177
(br 57
(k 8 25 0x5accb149282649290659761ec50a4224e558d105e9966091f22ea584f4c5849d5f29e9b8c914e2dc3f89f07f26c4093f11e25d1119630483865846a2294852458a2223c60a2e2ae97a560e116e4bcab2bc2542f4a90658f20cb5bc4789f0fe06c9518a648ab05e82ac5d1522dd114f40f64d893a224a92934418cc10209525d8e10948fe07115e45c6491e2222e847ad62d68385bc8b92b13e3891f20e1988889f0894a4b726c444850851a24c4ab18217a4a44a92f256434cb1c25884d8bd045cb12724d8661ec7097e8d89c92d083a9653c46d6711b25a9e896a2e2ec790444af2ae9e8974ac22c41c2bd112363c8dd1962088da5225223655cc912b3047082152b44495052c8b2bc558b70fe12a5d84acaf2969e8cb13c2523251b13d3047091149c0a5a2e3893d07159cb68c546c1c50712a29c20e3f9762362ecb710a12b444a495604f49c9696715d46c53d2b32c49cc12c50b)
(k 8 21 0x10d5352723e45cb091125e1371022dc4d88f137484b388fa7a262aca222b46085593b32c535452724342fa8b8ad1969482225795697a56094a56888889391fc2529596722c2548f0af12a5689494d25a4ec9c92e0d1444b792921a2b52717e22e55cc142c26c68888a160d213e3252b17a2768681bc4451f2dc648af13e68868a1614e2bc3fa2e07f3447b1da4a86086088b2f426c9c88108b3044a84f96f4f43391f10b2bcc9086996978f20a94448b88885d1112245789498a688ed2ac16e889763843b44682d8a38a4a220fa629361364b8688812bc3f91e2140ae42976069344248892ba20426c951523b4b71492225bcae8ed32c1e4548a6a1a4ac4343c88d45c429923842f4c12c51b))
(br 133
(k 7 14 0x4dc4452b55cb78304b149c16255c95a4e658a385da7a9c8ab8655494a48b90d2624e4b58544d108892a5ac2c5175245ac58a6229a9ca6e16b4dc8890e252aca3616f0a746c3054d0c14e4708a912e458288bd29a4a49c8688f64d8ab176a585fd4b12946c2ed2b08b4e507)
(k 8 20 0xc3a565d8afa4e45c9f8cb23e0aba2295ad60bb15611f2acb113e1564ba5645cb78bf41c4fd2f055a56578234588c924e6581b10a72c32483ad62bc162199072ec25849ccb1c23d82c52712b242839565349ca960fe3145f8bb09e8bf2ec2a4b122e27c4084a8a9324152629568884448d10e27e4ac49c95a921529490d2c44a4bd1114e426c8689792a0be45992658388b11566881c56722e32c458c927e2ed0709b19249c46897a2207926cc510e2fc4448b1422ec7b1c28d82d61a22e88d0b127c378175831123193612a3d88898a1165f8a746c17a8d818a9896249ca394b23a28e469392a418c46d2b093a368b8672d6236a583d91625cc92420b12a4958951161ecb5a226590723c12132ca48c552c8d88d8a713a4dc57a5614d32c938af0fe8b8811a227cc1))))))))))
(br 96
(br 141
(br 104
(k 6 17 0x5ba7a1330a25488913a4e43e8a116e1751d0b712a51828cb72042224a93e07f20c5b96729658c99a162924bc13445ca6a924c4535110d65185191d22269450a7242ca50790a49332968593909f59c8b25e2dcbd)
(br 139
(k 8 21 0x13315e2c4ad8998fe5149b84f8e652c05fa963a9461bc5888128a42ca904a8a528c9e94517a60c8e8474a95ac85aa21551714eca696f16251851a8a58c85a4e0ea0732a49f91d544c307f1495bca2820cbd2b23248e9735441d4a281928e8b221c27e2bc419921d5770168fe1c43a83a9965288eac231258aa212d5459728c176588beaca58c5e8a49969381fc4f54520c5d8a494533e0c25f8b79969984592717ab1a1614628a1462c53f2665484191e4bcc34c4bd85189b95a18928c2f63121f4a315ebb8b396214a5f4854f4266518895341f4a68268ea294cb0b12ec4dc28ac195920cae92b292a881862baa25244795a5485187d29a1515244595a29a65a4e8885890b27e5ec56d3d17b27a14a3faa20a31fd2710b15149cc93a432c27c4cc8b05490e5da2210b27d1d102628e1)
(br 149
(k 7 15 0x4a95e4fc478810bb1cc27e5d91623e1cd7313e0e663c4f9968885aca72ba6bc2bc9fa6663d1d13319619644470a7e63c8fa8e0cb222aea5e14e1524b89e91612ead8d197627a2c4294648e11314745551117a9f89e9114dc7f18b47c23d451570a91d28e9194bc13f4448e95223eb688f4ccc3)
(br 94
(k 8 18 0xc927a8595114d04c48b5ac4f5332bac484f4a5a1664822d6b24aa885d96e1924f52752408e94d624ac8fea498638457431e658c78772ec538d198f30c5fc93b3e292ac96231e43824aa49964f851d4922c28aa3b0a15d2e65d96326617645858a16b38aba5e8c8254cb27a26e4cc4cc9299622c30d3b17d42c4cd2f24e59d191674e470af616313920d0b1492ec1c2ae9960c95252313930c97ae209c9862ae1fca295d2a438aa24cc30c2fa575230c34ec99ab20eea68659161869796746410e1451913313348c47d3b262ac8952962b29c93d2ec2ed2716e3853f)
(br 84
(k 8 20 0x2ae21651422d572461372ae59ca728d6b17625a14d16f4ec7f246374464750fa2245891128c2e6464831ba4b49187342c29c889760a314e648519622ed455740ea106538a53249194d0fa2ed790c91462544e91d0568f22944aaba1f461c3e88313a589961921674eca314a2ec3250b0ae95a2169693d5643254d08729a2945896d27a15a64a22998ab88b18f1a322c20c4dccb0835fcadaf60c651c8894d0e62755713704c56c9d987296278bf8ee3f90730c46455c24e5194a45851af613e48ca728a2a222c116555510fa5197b44429c889311ba5888e8ada2252428d191964c5330b9aba3742eeb991f1ba539930568fec19230375492224757b4cc5899214927a5dcc90bfaca564ae94d2fa4dd5112f4643e89d03a57b4744c53d13a2323e8bb2945f4aa83faf628c27a9b9315dc12a4296e27a8fa2209a4756d14d2fe27a554b29612e24eca488ca9abd8e934a544b68c9262589863853f)
(k 6 16 0x5f493ad612729a2748b2225b55d24613913a459231925b8ac89d46415a9da665182e822ca32461d88313a658a387f24a2c48c8b3a6626614a92ada266628a618a538e1))))))
(br 113
(br 147
(br 81
(k 7 16 0x968308ba4745691711615a3481c44583f1745856513b4941fd1707d2a4a504e80a4083123d86b316528bb296534470409161163d91712505945d3b11711ccf03e8f612c5d8e63845047083ea9a5b82549b96333c928770bda9622c5045d1d47091711d25e444a694b56c93)
(br 144
(k 7 17 0x1bc9595e22c478cf09189d25e5eafa0de33cb689702e99ebe9372845f8c58c3a962843b97b11d25c4e9170af24a5f897a4615e9592615d33d110932a424c4289112a1f44b93b13a33c8105e92a18c24c459110f62047522e4ecb306b1661bc418732c61ec5d859a4a4acb7)
(k 8 22 0x49456c9d8a097d52c0de2dc6493b15a4a8a5b062fa5fa9a29aea8a593b70c910f222eb08b993b16528257c6497d52c24a5054b17a17ecfa9aa2856ca297e4ad11085048d4122e3f91f2fc9d856cbf4944dd1116116ea281fd6109316ea695f23a66c9d92352d7b12324a0c89492fe5d5415ec428ad86f45c5049da4a2c2a28fe9e83e92b23a4ec8b9d2022d792454b0458a29251ad4b08b56d4f2324f4166a2a4658c2453b4bc2a24f4a4856a9a584a583ea465954f0a592d53c8c93b13b4dc4ed3d292ae852d371162549e9492564447f0a48a48d62ed830966cc3d82dc97ac2b182f54925e9193b0ae93b2fd191a315e9ba822825d452d3b14b4bc192a69414f45ecbf0815852555c4ac18c3f1922cc2cc5d8970b3324678ce2941522bc59a7a2982bc950a59426791e12b2bc5986364c2cc6794b276978528c93a533)))
(br 139
(k 7 15 0x1462c69b94f1764ac56c0e695899946af96f11615f1d2494bfab658d3f2464ec7f13f13b15f2ec458931fc478a11663183a53f25e53c919331891335bc519a50931462fcc4ac665c26e9faa245828c45ab625853a560a35353b04e97a1d44391114a5d9522764ccb192f2de23c6788112608b2fc67a7e628e1)
(br 151
(k 6 13 0x29e16e9193314b544af8c523228a4cd6b0f64ec17a9194b4ac5182b48b0870834cc9594f126484a90a09468c84598a2dd1f)
(br 143
(k 8 16 0x17f1263f87316e276494a30619511163f89f9222cc1fc670a0a9a4e40feafa4a2a4a352c4849d92514b22c3584954128c970929462cc62c8b18a4fd33090a763d88c82a56327623aa583e96e07e929463144fc59a66b58b594b0770a92d64aa66958545410a95ac5b867496a820a322c548c516e1856b4fc5ad5d12b116b1843852c3f10e5185199e10e5983c98a4dd330a596e92af611613b30c30d3320c6449d96b0c54cc6f13309ead6418be11610e61921146bf85493b2be16ea693325422c1fc1fca916e618a32f6b684cd5f494bb)
(k 7 20 0x7089e8fe31412e618a4916152385332ce29ca7a5646428c9e94918a1468c89729e2ed3b13b4840e14cd5f29259ca796d27654462a3a444a092526e18a15e2965dace2aa4b45994f33e4aca493927618a2bc7092e10e4ec59c3392112a5d8b71862bc1384b96723ca78b35fc30c5b8c552c2ecbf55c53c70a662664845fa6e12b29616e618831214647f0952320a7464bd0c32dc2dd252ec16c9d91925c1f4bf15e2e2628e14fd23)))))
(br 155
(br 133
(k 8 21 0x49c345572d6a491711907324e0732ba5d96b2a422c9f5242fc9e9a22d6959175cc0fe514ae92b22e2448b17e2c45d95e12a2c457b261922ed4b16f0d149c4f849cd112252caf19314952d171734ac22c8b92b2ec9305ea4e17a4649c84aa565d8d148c58455c504cb29a162b08b0a62192548e15749c8548bf15e324678b12825343248f0d60bb33c4f4af2f422c19e4594e2bc730c997629cb5af617b116a696710e4985ad3d08f5ecd19062ce65822c8f0d155c2bd6b17a32c9f5244e44584f46892622d111961a22be9e8bb111624951c24644645dace95827aa68cb5041853145d33)
(br 101
(k 7 17 0x1270c94fc48ca31164f82668c93e33c3497123a38488a422469c80ca91a7e4ac4792715a22c5d8c625624e4ed21246a482eca598a38517049d215244fc919923849509993f28c4fd3d16249c18d212b614649d3b12752c9789395d2669588c9863844846245694d444988c534a4ac9d8e12a21163854b04f2ed172a430c3f96313b49c524a09470fe9992b1c24642663f92748cbd)
(k 8 28 0xc23d8a71c22546883dab6918b5a922ae9d8bd859c7091d352aba7627c928d14844ed1713f2924853328ca588b25614e4ec9989381f48e8c4a669094f2a2524a38a7ac64fc52565584b594d0792aa284b184a8a10e63e8ad4442c68893f56c59d4b1214ec709521521172a48f890a4e9991624e142255110ca3852b0458a916e888c49492225894122e3841941d4a953489029453a4653ca924a504958e14e40a4a9a2749d9332c4a92565051909993a464ad892a7613a13a8ca460ae9c94b256057a42338938de0af19c6312360c48d632965ac2992b149174a38578f61224ac9e8832dc732f4bb08ca7e524116999512921eca5a2e22e9d88ba5613b1c22924a8a91fd2308ba7638447c4cd3f0fe548294a934423e5488ba76459462922f62fe47d172965493b1114ac318549162424ad3906325648cbd2a23844842c49595222d192ecc3)))
(br 162
(br 112
(k 1 0 0x0)
(br 100
(k 7 17 0x1864a83a8951cc059222614574814fc75216122a489392b2da57c22d0b254b309527c4ac6588b0e214949ca318642d170b312510b32c27a859272b2598e60e657c4909390b2cc254cb23e2b97a08b42cb188325e48c42d1723c09f5250b25622e618678af2764bc9184a96630cc589189da4e16685a922a2525172041d4b294124629c0be549869f88b89f17430d4d0b32f4ad1231234fc28d3321630cdd)
(br 136
(k 6 13 0x22e5496b24e315231160fa2cc4a83e8ea5d83e8459022dca89860195232a4628fa658575272be2e83d8409160a945ca48512aaad8bb1965681f4598f257d0b)
(br 94
(k 8 24 0x2722549e82ae8588ca564b8af16e246524be9552322dc4ea4e59822c811492724e8f609f93a919832e658c938598de1f44188b29a45ca08530c615c46533119272859762822969c91908713322c29c9d1332464a9760cf42c3b91915d565631271234f448d630952c49789fa66418999270a4a4e495232be1254c50b1194e411d590bca1658c8caa22725b966398274bb24e1762c4b3a3213a5488f11942d3b1392321fcad897a5625e1062eca48b2a668ca461522ecab92b6244c4a4a9607f45d5f12f2aea88838c661848c9593b48485941091952534bd88392b624ac854a163c8aca9221624690a7224227e9992713f2564cd59464cb)
(k 7 21 0x232242ac82769f96146462a462429c90b0b311f06593a2322fa93966375412569f98909d2a42cd6705f9592668c95f1594ac9793b5744a89d9230599762469da324ad21032caba46494c4927464aa95f276375491591ad505170730c3059a323e9334fc4795115a45d4d0a099656ca590b1529882a46512a2cca49193a4b102ba3748bb523e9492a4585592162b4a084e9d25349cae21231ad504165274a94647496234451)))))
(br 78
(br 112
(k 1 0 0x0)
(br 183
(k 7 15 0x1210a945c4fc266aa92d2a45b88bab68e8b108ea662dcb30755042329080de90962474459172cd3b053a325e822d072965448f8b730c2325884cd271272c44ed4114e90862893a9212757458a428b88b89e899a4256c59a4e5e88b8a917a3a47532c20e4951723217a282bf8cf52409f2c42c517504ad896a4a2fc54a4e17e2cc2fd273450b)
(br 190
(k 8 17 0x2952102a45da2e52840a162cd591594ac3a8d49551212beac96212f2424f559152a889082c4a94cc9588b98619630d23033a4e5990b2f402c4b3485272ce57541037a665e8b2a5630cac89d84ecb14fc10290851966574d3a820612c52b06593e6789985495925c30cbb0bb1bc1dcb324e5ea460cf28e9593b42d19091ab22aa2beac93b2824f4cc865a0e09d912ab895a0e58454b1290a3a14e12b52c8b9162765196303a9162dc3e81e9029f84f52129e938b13a418642d512e258452852a425e4d1)
(k 8 22 0x30ca92f4a4a463a42c45b521149097b7a99890a8e292a597a24652422ce94fd650e91628b8b29491d216d4851927a4b58908ca7e2f49088c96245c48c8ba5aac8b28b297a8589e9331590b73a4174a10a148cc89390e90f5211552f4266aa9a203eab2909891214e4510d124ea489ca5a8eac22a20125230b30e208e2c996122166999761665ba4e30c83ac20923f95f117315490bd0bd49cb3830c51ac22cc2f58315d10267a464851901a2998830e624c2fc25d5f2cc4f852c910494cd17585492328584653f4ec232575610e41874f40cf4cd172be1668585b90b1330ea5993e2468ea920b3196a48c32f5611615e4908d20b748c85a7222541))))
(br 149
(k 1 0 0x0)
(br 176
(br 71
(k 7 17 0x8b96d1ba25a424644fa461aca30f622c5e831498a2e3848e8318cf10e0fa14a8ea2e3752108b12e0e21e43f845952465272f4cb070a464ccc30a686b0b62f43da4668853c40a8247433d171c24e43442d8688fe49919093a92344ab8e12a44749389327c1cc5252712e65850449d4922e6586592e0f24a8358408f24584595e13322c2dd4915248d4b2f50b)
(k 8 27 0x2f4599331c2098afa384bd2821622cc85a3228c9c9712b23a442c52c49c07549d7f2c6ae8aca7a2be8e85b0fe4cd0b18628c62a823a447429448c4b96628d410a514483859858d4142d331866889190b4644ccdd52405f8ea31452a9285824ea09195245251d10a5982d95a3749f1490a21f4575191ba2cca90122a0a921495053342caa8c30e148c53c4cd4114a48c618e12a2555791312a42fa49c3c899b228e8b13a5172041461272ccbd1192c52317624665848c811a23a46297d4cc1275ec1ed191969188ca663145da82384a6a7e0b11ba9f95d0e603ea4642cbe9025c4aea82344a68e119459408b2aebd8dd20491a3a58c2464097a2c407932241c5f52318a8e8ac962374810c32f54b17632d21))
(k 8 17 0x5ea9624651855ca32cc2925ea660b69669d822cb30e656c4a9961fc998e1296146292998e12a42ccbd0b730d3f05e94b32cab8b312e5245253318617f27632c88a928582224c47095132cb187f15e8b84cca4899a2e4bcb599660c4cd6308b9961965ea7693907021cbd22e18c588bf4cc35825422ca952458c99a2e27c438bf20c51cb18525174cc4594b1cc2668b89f24d0b0e130c8f5bc4cc08b8fa998975bc49d3b12758c4cd5727e22e49d4b32c4cc811662ec91a4205487942c4b4bf27a4848b25e45c15e9992628cd1))))))))
(br 112
(k 1 0 0x0)
(br 110
(k 1 0 0x0)
(br 118
(k 6 17 0x2325085645495a3c8912925049c93122248442c26e859252b24fc9989593351c46d271468c85a4cb45c24ea69521454ac4dd33296a48958cb48419455a822ae1522b84dca92624fd1b0a923658559444b1)
(br 81
(k 1 0 0x0)
(br 94
(k 8 17 0x9611915911c2d88d2a4a894126223e494289170872a2549310619232664ac8fab28c8f211224e488d624a4a846c7907905549c85a5223e48c2ad1b11b15d191250ab4cc919225895a4842742ae29d2123e508910692523e88b24a0e32451921646c24e5747192b484a92dc166958959862fa4a450a7615615294a661628583129990b2be55854ac62cc2acc34c416e54a361624850d41c1a42524689b08d2a4b12824e42a445a320cf2c49d0da0832a45389712a274791210949525889093a448399170fa1bc13c5895224a8c89d244cb)
(k 7 18 0x2952121a42c458710618872668f94d07f59c939171232fc8c95a2322dd571212448383881bc1c9191224c4872b44291d133294a9051cbfa524f45f91d2a51b117057a5657c9f844a2e5c4a4a7a14a5484f49491d22e50854a46152718174a12143ea421ac5540d2aa82b8369860e2538618e3214378a2548529160f4a088d21c1528b921256488489b68884644849d236434a510e234cb))))))))
(br 141
(br 93
(br 112
(br 94
(k 7 20 0x9112e5881961f9352329094a514558a103464387e9f9522b4b780dd2b4a928a1b435a7e25c908568573042a458ade20c558a113c5b84949891d21a2964888ea4224294856d6345d6f10e5146f01cc5b8ab4848928a1c41069093322c4888d1362b4af06f13d4845290d2324a49a92306f2dc6581969189e4d48c9610e230461a7e4e8b5)
(br 84
(br 95
(k 6 12 0x4d48891d252b68428ab24628d5b04f4591511674f44d5b498a422222424d52315a305171471592a2b6a1a0871221f49915610e1d88b11a1dc4e4730a530549)
(k 8 22 0x1330da2d48b82ac5b89922e5792919626c3ea4215e1e53d0790cc2bc4f0ee15e1e4428c31fc1963f8448852660825b8a8a2e09913c4f4a5444948dd4856f1172221bc9c92915e4857f04c8fe0fa2464d84d88d22ca18c30e6284790791362343a8ee14a5786188d15e27a7e0a3848c8318c3e8c1076bf8428969aa8b8609324ac7f09e2dc3b88b820d171fc998b715b262948cfa1a292375475bc0895448525226420cb72bc1f41fc891823544e8994fc5583f844ade37457936588ad8ad1364a49e9330ee22211a4496d10a0be0e648c6187e3b86a936089144ad1ba9f84cc7f1863788321c2b22c218d111fc4392326a0a51fc18d5b07f5bd7f0ee0468da2ae9e8c14445aca51654cc27a9091148c11c9093d4d41b5291ba9f83b8832dca3))
(k 8 20 0xb2852aa652cb3959133474245290a526222c56d3d26e52c2b658959296484246b68654f40869183b9129486088924631a7e27a2d61d44394659c1fd59116136178da15b20c6f09f8f221d7f13d2b62621b48b1460f2528c7a865f83993d13256c294832bd1728e1122742944849d22c45d2d2720a545cc88a32962c49111718d350079156a99270ae5784c8fe0cc5322c218304af2421bc3f8e650c618871594fc2ee51cc19632a64598f18c58a560da0c524690836a8a2464ea7e0da9685284da7e25c558ad13a1cc8b0428b72466295b27a2745889915a57856891962122278c613a10e18c61a7e0a52bc4e916354588578fe2f820c90973186b78de14610e28c588fe2bc1b56f2ca4444dd2124651d7f09885f14ca38988e61474b44894a0ee4f5232fd0d)))
(br 136
(br 84
(br 118
(k 5 9 0x4841c41c4a694a5889514614426c4c89511a3681b49915623473)
(br 106
(k 7 18 0x12b04a89e4f49189e93522c5a48c92926a51a7e17c3c8b12420ea0a2c38fe0ea0c122c52aba578514a72b25ac489210f2378a192b2922ea4849ea7e0ad1315dc5247923227a468a51629f8909531bc2342b4468ea4e4af60c5749e8a4ade4d495b4e23aa385295624210e9593f47c2b5294cc1bc294989231822924685453f5153d08d2bcae8468a30a34fc378da0ab5a45884d53f28d0d13f2b517)
(br 87
(k 5 12 0x14a08b2955d14e28a8b8908b117e4f49904c92a3683e91d2dcc10a52ac468ad)
(br 98
(k 7 20 0x18248c448a10994fc3187515613227aaa97d14a2aa22e47486a422881282a1694843d23221a1169e8992d445c10a5a8a88a250c419214fcb78528511120be41b0214a4fd0d08b2c22147309fb0e54c2d56b14d4cc90a3eac8389564388b851049058416ad24f4ab90d20c909430531fc1f41da662f8458860e28b93224617c7503487d264c115607a2324f575294bf)
(br 96
(k 8 19 0x428da254618990fa1465b81fc7d2c42b63f817da315b0b15448c89e4d442a7e27ebf813c3fadeb689a8851621c82429aa7e538ae03f8a51834cc830e6306439211475b44f4a315c4597e1336544f45685345bd5d27a2c8a71214d420cb115116242b2a162306ca81e9f822d951423781fd3d16251490afe47c4841f4a693d47c4308b09f89a4c97e0bf4d44ac4849eada8f84a96249c770ec16e2887d14a0bf23e2243d2323a81424a88c8ea2fc3488e0512323a8e612a618cb5440755553d2c449)
(k 8 22 0xda5444844c8be22454c4496213252854c7f05118c4c85889e82491237a922a6544939330571931cc7f45c43521045aae52ade1431124d863065aa23f85f0730be218be843264468a196e11d0fa2945f1122b44d8a31420e64844f55323a0da2b4168d2a890d0870891952544f4b150c4584494624828d430e622cb755c306a18ad21a2349103f9622943ca4e1121123f92309917c574c396e306938720da1465b88d29d3f08b16209f90e2f93223421aab85f02f932235231442aea88a6aa645c4687d0ee5282b8528e226427e4395a4897e15121c589770b114330c3c8a18a1b6e318908d19432e6a8b1e0cc9385ba8e2a2b584a569272bb8be9583681c45ac9988d2255128649c58a5629a1c81c8368a6a564a55112969493a7e27e9884c8bf2444fd210912951f))))))
(br 74
(k 8 24 0x13f22e48447cac886aea27e90af2352a2891847cb550c4d84da1616eb6a7a4c875099294a885b42e9510ea2424c95905d0ae28ad24f45912b2429480922465b9272d4be890ad20da144858c2514990b20f4a890a050ca545c7f0c60fe49c474b52648588d21a4a4558f22424a47106189202dd691fcb50baa564a51f1434849905f2425595115e2948905f85d149434b50f20da529220730a1a9a4a49093d47c4347f2242248ba6248c1f4c108313c20caf07d2fc47c9f8a1a4e3524c95117e2f84485f0891fc8f8bf0892922fcc10f442ca52c41fc0ea9091727a4c90b1210b25b88f9861212dc3d87905d0611b4992d44ac1751f4a425cb126a5081fc57a2e4d4868911122ac5895a0b74842929087a1a45447907514a1771d4af10e2925b9820b20b24a48b8608525b56910a5889494e21a22e608a21825d458912234d50368ac97517517c17d210a24c8b112e5a8a515a768dd)
(br 69
(k 7 21 0x5145086184d92b28a14542d3d22e2dc1acc524e4c96a2b46e8d501fd5913d45c79117314858b726a608256538a53045a90e05093d06b31493887264b51ba3557512207b132868831821829997e0b7142a898909912e18302e96110ad29171125a89b2649487516e9f8618da27e48850891294c50a5354224244b718616e1e4a50852844b8991172666298237521)
(k 8 21 0x1322625894503f9822fc528af15629c4d88d18a0c3304a105687b1dcb513204696211a3787f129049162a48832fc7726a48a2e0488890c528476828cc1354304b145c225351dc5905087927a2345596a10a22e5a929232524284890d622e488ee21c9a8da15a9c862821450cb116a9b9450f64a49c84ca7a768589121324b858a463542923f9820b11dc4dcb48c127a474c516a3549184c8da25c8f8c6375210970990264795649e8c62c41e4772924a48f96a2241f48b9222424f4a98ad4e4438c14ac1dc2b49906312b27e4842d49128a27e918ee16a4c91908d164b11210ee564389191126280f24d8a315a13c2e891264908519121d4a88870ed3146d05f8b114e484913550d))))
(br 134
(k 8 18 0x5b4b50aeaa2ac8a709d96a4ac3a98659415351d7927a0fe15d2fd6507f474085475a54fc5751f3149905744ed3120ec493229c5653f04c98a2f22bd8948cd508709930c8f9512f42d4ed0a91390993148705484fc1fcc32ba4c8b70a548c42ab22f4c5484053aa254ab24e44e432a58c5a483264265230eea3a426a85642946aa42534b8820cc54c4990fa5f8a89463b5190909861231fc55c1595453b2463f82942306f1950b15917d31085a4619c48c852fc2b290a7e2e25651f2d420e2ae1fd3123e549aa1060a32d4a98af106515313b41232a49907f0a5484ed2ba8c962048d4d0992f448c57ab69887d2c42a29090b26a29c8b9aa46459423e14a5f9328c93531417a8ca7209090654cb10e628c859353b491)
(br 131
(br 144
(br 84
(k 8 18 0x1a3256c489ea861295b46598a2dc4d4264298318a188f8c64c93568c2644f0bd0732648fb1e17a3b92b51ca8aba24625a50c9927e5cc519831675bca8862a52df8162ca9392ae50d29132574438c18ab29414c39a8e2f416d59ca1a522f4ae91d07f4f5232d417aae8a8ae62c65a916045a5220cac96e33e4fd4711d29420c8fa6a48cc302f5475f42645e8baa7e5bc8fab232a24621cbd1962fc4a8b10871862f4c10711846e8d505ead255a6a0754d4a30968722c41aa9fa6a0c2578bf0bf48c518dd4a42f422cb394a246bb9832569ea660caaaa67c9e9514ccb394b14948ca1848cbd1430bd4d4b69622ac26c992bc4cc4ccb1a522acbf05194360c4d53301b13c618bf15617e9185e9232bca50225550cb5f4bd2a215e9189993f1965fcb798252c314bf56517)
(k 8 21 0x2aca8a8e5884a9490389251d4ae9450b7a3e61a6a142292a1a8e12a27e58932266578999355b42d4b72f42f5230bf47426a0c2a8a666a84d49997a1292f4c793d50c295510a12a25aa2e07b2f48b1ba1472ca3f9232f223a6192503baa22b250c4385d13248c5e8fe8b82655928e28e5e92318c2b24a9235b41fc3191617e47c4fc2869f91247c5f8af07517c5c5595a44cc47c8914a14747cc32bac485e8a52b23f8254b11171d4528b21162957908b13a30d394d422c48c990835e422c5108b18631851a4a049254771432f4b730413a4b47123a35452860afe17e4c845876116268508be5b4c5))
(br 96
(k 7 17 0x1a348c5888ea7e18623a4f48314648c929434d427ab8a5627a4d4518a8a863142c4529232664ac9a9430aca7edf99f1fc27a588a51325784ccaf22c2d69f8b4a164d56f0644a920c928dd89989ea8658c83254bf45c50c4f4af17f29650c52d6f42c0f49e97f3548f81fd1726a1325655d19430c4f5434fcbd0ae959266494bd14724a9f8528bd24a52c61a6a4ad39)
(k 8 18 0x3916e4a84c97e2ac1fca310e5a82ceb8a5a604a28c348cac8a398a3741229f97a28e56430cb74ac1566a822c87186628bd4d40bd48c711aa32c264951460571fcb545c42c5e8a190b45c8f8b727e56495935048a2e4d44cc48c992a4929aa050cbd24ab4a7e63c2f42a53f0a95a427e54989216a296a28a2dc2646195295819d3306a93aa29254d45a42a52309b0af514bd0911742fcb545c1f42665497a318515490a396a12a5ba7e28a9a83fa2e12345cd51dc2468b8b513317f2d4c78bf2a48f8c31ba96a5212b15247d3324a09696e9496a1694cd351baa89621172c409196a58a525e85e98a374a1)))
(br 144
(k 1 0 0x0)
(br 149
(k 1 0 0x0)
(br 159
(k 1 0 0x0)
(br 133
(br 140
(k 7 15 0xc395d24a4cc7f099a920fe5eade1dc2de998991da0a8afe3f9330992bc4e91f1da5e8768ee588998609325f8266589675246eaea1332e6439160c0860a8a2deaea925c4a92a24c450852460d330ca5496214d10eab96d4d559)
(k 8 18 0x28a2d2264ae95916e524b505a92a3b452a2e1322d4790ed0bd2d47705a92a428a29254d42bd2d03d15e2d41843f97a1aa1aa268de15e2f8bf23e374a906e88b8952461e4998b13545b95211f2a46e93a12a0952242f9232c4254a717e3148f92222e9282b40e6a48fe10e5f8b72a48f87b0a945cb50918b506f4c41c9521745b89898a2f4994a42621e44296250939060cbf5a48f99f28a0b107f15eac830a6a13252a2e13368cb994e18f4dc17e4cace49c4743783f96215e6a84b06519652a2e117265450d516e2945f8b14d4a902fd171332945b9060a5264533461692a4a2ae62ce264419170832fd4922d3113d045a7a23ea99334c42a6929332c42d2cb93710e14abfa2e07f4945389933e4cc9e83fafe515672f4c1))
(k 1 0 0x0)))))))))
(br 133
(br 101
(k 7 15 0x4c49b89f2325388c8a74949993912314e4cc3984083f9324ec60c3a94d2765389889894e4f452935106bc9330a70b11fc9f2a443a921355bc0734d56f13e4a92e18f12a5bd2508f2a627c9e8730b113e0e65a86118129c0f253952b389e92e988538992664d5192725e8398cc84891e56427cb7b0611e5ea620c90b64789e29d17)
(br 69
(br 116
(k 7 12 0x871352a4a586f0be13c22eb98ab8a9ae69a898a4e68c4c43b2bc14eae85ea7626aa98d147c4c4295511314f40ec989532762049ea9214a9c94517d2921523a8358e60768e83a95a0b61fc508418ca528be9029a84e40e55d1452b5354649f)
(br 153
(k 7 15 0x22e344538f22f40feb9863149222167465350731695cd1721c5248315e043b3eb39af26e2bc6b27c59c3f8529112bc95053a624d4604d122209f44414ec0a6218d604b392d3459f09bb02342b390722edb8a4a725744ba7a0b2a2e2d4b789f16757442a624949c89ca6a1528c8b9a2204cb062ce9d9110a4a6ea693e272198d5344bf)
(br 169
(k 8 20 0x25a4182b20fe4189112abf83cade5353109e86bd7720c93a62192b795e1320fa6497e8b827a579aa27a5f8b6a2217ea685f53d294d10b697e0834f45fa7627aa685390e9a8988a929247c9c9252f41844a8b509f2a567296192098ae6a58b9a7a578578990ec4384389a8a925a9e93e0d127c278a917a5b827c792b20f224895122418e60d113e45c524c9102354508a520c214b70bf1ac5353517a59c17a358c09390cfa2e9891107f344834f44385e88718c1ad4b10c06d1221fcbf09f2b4a5a6a3442a49914a2d413e9a8790a5344a717303c83f97ecf8a6a8a5a5312de8b84f4a72322924e4872f453)
(k 8 20 0x9e86f2b6b592516916955c23a4c5490bf17c3ca6e26e5255934415b2fd3102155b28a5dd314f51711d2fe63cab9192b25bc9daba47c0c69612de55d4926227c734748f829aa4aae20e988ae95117e4f4a69694dc4dc55c834448f841a4e2b29d8bb835ae21cc318b8ab24eca5a726891909f04b9064a832a68a9249cbc95d23e4c4574a4a229e8c796f59c47c8714d2de1225ea969a82fc3111229c5f44e85faba3f89ea8a55c2764a9355645e85354917e2f4790af1cc2545e87318ca916916a4d410a17eb4ab65bc9393b1222d45a439ab259d3145d7307909eaae16f4d54b5cc14ea395724e2e20ea5f93b2b29a82229ea6aae8bf8a4a6a49c839312226886897a418ad8ada622fe939072ce52d170579a20f24f825d2d2624a85a55945c5e8578aea7a9a91918d6307309b9315cd4b09522e4ec2e68b8d11cc35ab22cec189b90e2fd93))))
(k 8 22 0x2f417a418bf083595170a71ec2f4d10bf4cc0f4428912d65e4548ad13d17f29d5d0c697b1222b5512928b8b08b0a7a5947d26606d27c0fe1d94a3244b8af0752545481523993e2bc124972f5694d42b654ca715e4cc27d312924f54509a9521425e8d14e408355c3f93127249c6895b2764f82f43f9392764f86e1a22186b07314e2789e8732724eca59271ec998bf07317e07527c13ea4a2e418b625c14e529331932f4af47409f23e9a8af29c29c578bf0de27c308be8bd1f4830bd1ed19)))
(br 131
(br 101
(k 6 9 0x458630fe2d422c4cc548a610c3193e152b781c4830870ae4cca30a91fc5e8ad8294a928c9f2c42a4708c505ea6a26617d170c347454cc509f48c1164c9511864d5474849d)
(br 98
(k 1 0 0x0)
(br 63
(k 7 20 0x92a6a324c18b51a204fa2e3744eaa22d45487d2c43189915127234496a76384a308b946ad91d24602a517102494b12a2384a31164ec1f5352724742a604f0ca51a2e28691939056214548974849d93a9e82a49d8d130610e4e818d212c44c8a49173247094699947)
(k 8 20 0x8b8a90872b43e9621ac6889a93a474484990c638449445c5495d544708ea5189d91609a9923449c91d5455b07d1231464fc28c2b8bf45ce127612328cb71252929a8519350329468b873276318a991626a8fa7a02a53522e58890a923444d5390b11524e4c90712724e8e128d3309d51c34427e9a89ca7a50d2116e384bf86f1210909525e8c91213449d85e8c25440974d52117a3247509917a98a3e0951bc9e89090e152278a309aa7a9f89f96e3840b72244c8a5484c1844ab24c51f5bc0bd4cd351c247845d310aa2dc23ca31492a45e828e548e610e20d6f020d3f2a485135146478255430a91029a92325c48cb748451ce12c4c3))))
(br 78
(k 7 21 0x968dd272a4a5e584a195b27a27c958a189792b17726e59d214f430d5b1234cc52d3901bd6913e4bd3d25a54a3a13e315530a592d15222c484cb4f423cc30810ba1bd1d45c52c1744aa7aa38a992117a2429184f92d1868b86588351cb13841469094708f2f46289f2a22a4aca3247c92935)
(br 136
(br 101
(k 8 13 0x9092b13d1465145c5214d425e9aa6629211639a2e0fe25c34867d3d2de4bc2de3aa666488113e23a4c95228e27d19051d6f1211fd4311727c21c538a486328c13c9f117266488398fe9a8a3a4e1328c8518c489e9452d2ea9bd13357423c53a8e3e81464cd3d0f4a50398ae20c4f84194626427e13e95aba9989a5496207f07f29c810830be0d2464a709923c484b50991fc8b1172b4484a904f4a69192a41e91e5889c89708712e0b92109910c4845901ea7a2b4b127cc5)
(br 97
(k 8 15 0x2dc21c1fc991a29083fa6a46417c5b8890b88fea89520852544f4a69172729a82244aa6a908b784aa421ccb70278a30e65b8318ba16e529a21214f427aada5e08156c7f1654fc4ac1f56547c2844dc2892aa883f94928e568892a41f415cad464a70a30b71174d4950a383ea7a5385395a294a905494e688c215a4ac48454d6f0aea2e2b44b8fe12a4c94d08f4ad430448648fe25c2a86486487a438a6a924a8449172053504aa422941fd351465b91902245b13328c418329323e897022e2d8aa1841e87f1f43289925408b94e2b98f1cc16c831462644b89a11f0fe4186f12e28ca52a4b11390872a4288438c21465b9191192648b)
(k 8 22 0x1a32da62427ab7a2e99854497ade1520ba42374152a481b43e95206d324950955e4a4a7a0a94f5214d45245f58926e5b445c07a1f57b14e0ea27d892a427c2a5374842a47f0795b45aa7a13f27c2a53d13345c5bd2150c1f51924e14e2ba5496e13d2b61e8730a91349385482a43d14a9ea6629a2b6555175742a4a716a375512c416a9e8993444d445845a4214a27a224569371d460c328da2c4a90449523082c42c5332a47d16a2ba48456c7f11205489a3a93e3749907f07d2a42a445a6a2642651929c2b40eaa19514842dc528992a41123aa6a4a84f83f87d2643084c91268a3e5194713d15a2ca20c4f48b4844752f1371395252b0bf45cc5)))
(br 143
(k 4 7 0x30c8c88c8a72f4162618e61ac3d88b)
(br 68
(k 7 23 0xa393d26a04195b3852d12f4c49c94d26a4746a9192a4574538a88a727a1b4c31322d4bd09e9622f49a91911e2bd330f622c22c5698a2424f823c9e9352323144396229c26a588a7272485470b127c5a93312e6581c2908e92c44c8c91aa594ac931276534a99391164648e93513e254a31a2065a5a30cb11460952c4564c317a1629088b04196257a7a47517)
(k 8 27 0x28c98835e16d26e54a425644f8bd4f49592f03e93d2b226625d2d2a45e89f22ea486bc6fd174f55b153594e129a5140c0a46194bc9572565345ea7a7096d24e5a45ba4a3241172de22ea99064cc48c2e93f1ba254b292b13e4c949117564a683ca5e70a624d42f41fc10a41ab254ce111730c13d52425d2d1464ace112d45d2f29a4ec2dc54a6a15264aa23a412e2a5510b21dc4c86310628c4f881464b11161861191321c24b88c90629c5797a11920c9f28a25620d3d15200b4618cb1fc998418b6544e12a44aa5a17a9a8c91d2588d1242a389e8295172864cc4b94d16e9692328e4749c899a3216e25c528ad13327c8104fa429f851c9f4acc5))))))))
(br 131
(br 93
(k 8 18 0x32a5613d17a33c6514f51d2314f50c88a8a5bc618a38990b14f445c4443192a6194b19622c1dd2b23a399330255172c45294b17a26a4592b14726a0c322e9a8a493211221cbd0ee998cb08752c8e8c1a5616245c8e92654826a8b8872fc4c94329e26a67a4612b30c9196e1161dc8e98a4e8254b713f1712dc8b0a92642dd2518a05246317aa0898a2ea196528e0695447111714f51ca91590bd2a535034a6a928dd18a9985b8bd0c6264598254af2a460d652664d420ca194f45c678c548cd5)
(br 101
(k 7 16 0x12305491627c52897a4662854cc50c52564ba7e29614a25cc524c24622d3d13e2465a8fe0992545489f0e25884d53d13f45c27d2325e5181fc52d3528c9599e0a319e2a4811c20a954cc502a4c50c52243eaa6328bd024c3f8b354d3d13e0fa5192d17a5886191716a21c428565352c42047f13e2944c84589f10262825a2c49926aac8952a42a49c84587a154bd13f2de4bce127533)
(k 8 29 0x9e93320c25e4cc5891d13a4199e47c6298b0162a9ade514af18a2742d92f0c527a9f94723e15e27c9a8b114a284cd98b0ae12454c9e97d1624089711e1c24e9611aa999630564989e85453f18a4988323e08889d24ce10b623d3312c2a45888f18c52c384498a918a584478d526a99852d2f274a7888a7a0409315bcb18bf13e24c3e8bd54c9a8a92e627499a2e1261264e93d4fca389a8b747c8b09798a13f17e27c318972c2294478d524c3849d11166c13a268713144198b0c55ec9aa661266794723e55c6b07089fa86564a993525e22c9d23e2962de204889593853319e51828d4b09a94f52c6e8834cc146a585b13320c3599e51c62a4613a17a12611e4eb1626a6786316e458b130c0bf2646a9521332a49316e47c5885b8d659858854c9f15e354a3a6612f2a44ccb12cc23c2945096324ccf0951aa1fc6e87147c2c44993323e33cc31533152b)))
(br 165
(k 6 24 0x24a54c5dd491962a4c49694f49784dd4318a4f498892a8222e9f84eb124d433d2f2765fc6a8e92c2a884ea4e4cc958b324651c8f8e3)
(br 136
(br 110
(k 1 0 0x0)
(br 142
(k 6 15 0x2ae0ae5ec6a85d93751d2307095918a57c4592b2869ba6654418aa3828257d3726a5da66938939230aba6e5390226e4cc8f093a865549e96726e4bc9992b38c23c518a1a6625c458bb1572be938c31aa38d6f)
(br 158
(k 7 19 0x5ece313354c47d632fa2a65546a86aa9e1c6a1ade23eaf9452ec4cc4cd531aa1ec478b72ce4594707b4fc176518b19169b84ccae91650c266354a31c613f4954314e5fcbb0e31ed1714127e58c27e8ba666582ed1f1aa958549172564fc5187d1172ec5995e29e26e2a42a54f15345c58cb31c65d8a29772aaa1845c719763d86b0a395e9587092e0a35eca18e12569f87192b61c1629f99614626e658e30a33853348c4cd57)
(k 8 18 0xc632cd0808e3a9666a8cf1492a65bd17030d531fd1f06a8cf49d2314351422c20cb697629ca19c61c632c55095a667082d2a98e6644266a992b47c47c810cb13326aa985da569382a52723c6949391f5143542ca6a8cb1270e664450a665d88f14e1aa45ccf1631aa16a5a53347c47d455744dc1cc538cf5749f8a30cb1762daa4870b1a99a4624e1655b4a88752ec1d449d6d22c2158d0754ac2ecc538c6d04ac2551f0bb5247514324671aba24e1288f91214323eae89391f4ac7196215e2de5d93f6340a492a5d9aa384282284d51d44fc5d47088f524ae94126a50c24e5d9233543552b5f40599324dc6a9762fa65a4e2fa8b849c59977574a78a927259d5f14f26e1fc92b3a1492a58d08138447d3554c71a663147d))))
(br 139
(k 7 18 0x176a189327ea892f020ccf18a4fc61a5e1465d9732c6b7858a4e2f650c9f9693122a44fcb799649d3d0811262861c24580cf19c8b146a985b2c648ca18678851ed7b4fc5ed9b07094650c92a7601bd8b22c518b0af6be8b12760aea76594b094623c28cbf17b5f4458a916240817e51af653cd598b08b284588b324c2cd2349c1bc50c1f95d33e918b0ab21a3564919862b24642cd27494bb38c22cac840a325542557d2862b25bcbb26e48d33)
(br 142
(k 1 0 0x0)
(br 158
(k 1 0 0x0)
(br 140
(br 110
(k 1 0 0x0)
(br 147
(k 7 19 0x1f44aca9a4a5442dc51c99a4a50ca297a5fc5853717928ab681ed5d1322ec99a462da978494bd4ec1d43e9a117a5e4b2951504e30a09ad25e45811c752ec9593b16e3841bda115d2464bcaf93b28e5058905939e5856502cc991c2ae93b28258848ce32a6584384508b31741762a49919e384aa8ea24a266dc892a8248c659392c2b2b3a24651c598970369c65b8812f44cca501424599e2f45d87d06b1222ec991c271afa4e8d5)
(k 8 25 0x14124657c057906408cb4cc4ecae94122c13e3997a1165daa6276a284fd2f2562ecae9371591575f4928aca564dc9aa6609fac25d9330a711e0a75e53f17e1c25789fa66ab895a5e2669ba467189f8342a997d2b26798b1465cc2745b4a517a1c6ac89faf624cbea6658d2f17b2c614a565330e354c9fa8253c27c71a8609d4bcce98a4d425c2947194117ad095916e4d433ca1afa3153b16613a5d9375bc176bd92b0bb4ecae92f24a4dc45897a66a384eaa217b4fc26ac8a664ac4ccb695d282134369762c69ba3e2ae4bc4bce126e1c29d95f28e4ac1c297925276584a39355645989f0bb2642669794a3552d)))
(k 1 0 0x0)))))))))))))))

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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H1_R1.H1 := by
  intro c p hlo hhi w0 hr hb hs h3 h16
  have h1 : 108 ≤ p := hlo
  have h2 : p ≤ 108 := hhi
  have hc : p = 107 + 1 := by omega
  subst hc
  exact one_case (by decide) closed107 (fact_or (redAt hr) (redAt w0)) (blueAt hb) hs h3 h16

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H1_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H1_R1.H1 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H1_R1_H1.result
