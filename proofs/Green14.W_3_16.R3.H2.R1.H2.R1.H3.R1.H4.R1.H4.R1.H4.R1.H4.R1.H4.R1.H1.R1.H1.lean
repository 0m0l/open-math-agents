import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H1.R1.H1`: the innermost unequal reflection pair
is p = 106, the pairs inside p are folded, and 1 more cell(s) are fixed.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
The reflection step (`foldM`) reverses every lane.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1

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
(k 0 0 0x0)
(br 98
(k 9 20 0xfc7d15f29d2b09d8dea784da8627231d3d32c248638a61961bd0d09545c32c6709314e066aa24994745c8998213624214e869261ec45d132b421a29c9392157c9584f0fe2bca794128c13b454909174bc45d0d12338c24c18c5c83f88b11e4994623ca894710e4b52324e08238c53926388a795115e26d1749448c1bc8b8d221c2d825e4794714e919172bd1308b8af28c51c9491749415123c31a4a2549088122e435231ec48c1bd2b226a1845d2b0f644c04da2e3d88f54415e3da4629d0d46c09310e96a56046a561729689b11645c930d292895ae620427237892a46504409172869d84ec498d22544088713b139544792465a45ca1a6083e8638f609225a2d8a7031a5657a2e25e4986389b14e24c3c81295e8695a5282d67192913d21a3c93517212a1b52724292815c25c5391e2bd0d2428d84348f44c8b84a892a5e55c4594f27a24a9388b93546c38d1312323653d0d07d12725e92897b4622c8f28c2d68695727a50c1e52509c87713c5252528655c9da9e1164948f10d1251dd1b13f44c44c24d174bcad2ac4944941ec49a4e21c8b22646c53c27428c930c60fa4b48d95625e9589b4945289092b2262266591629e5892a2362b4459021362c4a387b15e2ac595271bc5449792b12f131524ad13138c544568af27625aa3a4a0e34bd132368b9920ad056902958c129c2c8630ee4bc9386f0fa15629c608cb22ce7)
(br 113
(k 8 22 0x146959352ae48ca29150b287e1ec9793a929551175349a94526213a4bd211464c88b8a32c49e829c5e49f94545c8a90a10a3e88d27a24a4c95614627e2aca48a54951301dc8548d432e49c81474948aa5a5c892aca5cc868a78a70b12343689f046a4a29c952ba2f659c3b93a14f2e51705c93a4ca4624a5284a829c852e44c85c87722a5449d05c95e4684294a8996e23c2262e52f2ba50c2de53c24d2313627c5193918e4285c9232941569192d27631c3da5e1561569fa26928b10a32cc4c425a4e84285ad9b2752313f59489a4a24a13e9692f2b652ca19651bcb713912f14692a5605b89f8b72552318e26c48c9f494518891165745292b23cc9)
(k 10 26 0x528428b2ad61fc4997254c0ab4943e85ba2624e528449174b4b92cc2cc6d10214a90829e5c87d294c704e94f4949f09ca4a4748992a24a27e5c8b34ac0b727e2794323648c898888fe5c92b12627cad01e46514a2e5250fa224494ad0b95242ccab0b716144c3f89312527c448cb22c4854304b4a4a2e5b92104490a3049f12632c918994c42b52b33457846c8e92515e22ca4a562d25245ba6a2cc909ce26a7488691b10e4d409ca1a22485304ae94926a5b8869222349589a89aa4a1e416e92a9205c47d494c92b4868609d201f48e8c14949f1461bcc911a29c5fa560b25993a196939571125049c9111274b49d91b0538de14e22c9893953c0be4683fa360b64b4bb93a9f82293b524b302b445594952460a7222598954d44992f2dc95846c4592b0de4a99224e6397209546c9292739c2361925688d12a9f892a6a2cc44c2152526a46c9191115a5c85c92631cab4f42922929fa46117254b928246caa829a4e49f12a8ba4e1271b32e4c74bc45c45d1123a1492c29c91d46cb302152d1028d93f24255cae91109f25e29c8b8810926682651b18228a525570c10af32caf865a4e514a493525e5b446ac24a8a08a292d14953d1707d14125a2c86683093b29e3cada24c2488894f14e4484451b45c50444ad20fa16d3348ba224c93e07f45c2da4848e91370445c1d27cc92b42429784a8b7926658a706f14e8891711746c518a49112ccb94ac16e22e518cb2225cc5fa922c218e27c1b4648969664e5171028889192d14ea489799656853ca48a7af25acad8b72a629cb3a3607b5253f2be2929a91d14f15f11b53c2b46094f4fc5794e16e4446f48c54c2d68889f2ae5e4a79124eccc86949c2925b8579462c2568a4a5a24c2c225abc912608b68668ad2ce58caf9532ca5d44da9224e52589056a4ea28bfa824d46252d44517010d532365ac5594f49c1f53b06f57453d411274d41492dd4f4b42dd1308994a1824f87d07f2a62b417d3b2cc54c4f88122249c29c932766682cc8994a4688898e15e1a43e92a8b85b89daba4fc538cb28255c89a3a9ca1aa8891831c7d524a0891a8e49c9584a93223a4355b3a42561234ac608439322b45b87b1564a895902a38e950c29e428a79122822dc3a97229e4e846c7485ca1aa086d1842e4444918deae84e51b2540594ac7493e48c648b912331c2ae4fd0d574434428c744c2149592a12b51c9388894d2724f94f2cc7d04fa7e0662ae49ca69392a647451d1b15f1e49f12648d2b12d28a32c2dd110ab4e49a95715744c958b5a4e4742dc54d2b1562ae8d94f1450fa919495e50d0234b726a1f446d112cc9592312628cb9053d2331ce929d3d2c4048c4c92f5744f57929e1b4b14aca49310a70992c4e92542565888996614e6391a1d22c49d0b7162a089591322c5247494a052c93272958bf29e4d48886529525066d251963284b49906f274494b72544bc7524231c5988992b0fe2cc8b0af2944ac4c8c715e24a5288b24249c9316264850c8d96e06594e22d75222a4844a62052aba1b4498ca5c4a493512b22d253352911711122c4ac63a5e13c4ac888c625459859a361eca1829cc714f03c8fa08529c9795d11a4483797265853a2216627ca30a493e09348ca72b40ad276a496644419cc725e8ba56292a09622ac45d311212265b82bc9d0ad2924448d8890ad2e444429a27c8e95a5186254946c4b4951114bd17051a2e98a56116a1845a7a196b591332453c2946392a14f4ac8b0b929e2ac6f14f08b2e53514f18e4445693e11a31d6b09e96246ca73a515))))
(br 115
(br 116
(k 8 19 0x4fc12921a36a3e15a42a5a24e4e8429562bc528cb12f06891221a22c22d531274ac1ec3688909d51d3f0735352d08929d1f08942c274a52d415347c9d02751f4ac15aa289d2a6858b5040a1668a4e02049f14a8f93a4bd3f14e60824e5aa569c82944d4968813045ecc313d4bcd115a089294409774341fc2d4a728a2d4d108d4b4a2a1a25c55877102264344950294a71122045a8a3344c10a72b429c4182e8a52d4568ab27d1f09f93e3043b88128e4e827e6886d292274b513e2b44b9354a413e49c439392944a87b08313b15d4d49c94e4744489d10e254c111e1a2558ad12e8588689f2bd1b)
(br 104
(k 10 25 0x1a4b5166216538c508f256224b71474749092921a9691127e0c328c28c8892916a2cc5e90d4844284a4892225b82dd21129224cd051a4a25a5baa204b54b25656d434a44a51115343440a7e1122dc2ac995351f051c5aab25844491e47c55d2b2862049f982047a16474869294b416e5590d47c4b4959824fd3b06152112d21a44a3e05bab6968b54a447c791294ac4853f2929785e499159143264ab8b7484a4929222435451750a196e909612ae4742d51110d044ab65fd4310a5842d4bf92928a335110a3166348c124a8f96d1748896110a1c4609650c225e4455b1295444a46b08d1d4928b21120b4a2244a3e4954704797a2cc5a82dc8905a92110a44a868f875182bc894a7a11e2a66089a96f1022a28694118254c890b54a50b10b22224c791292563344d8ab12e23c528af0c116557492a1619a12a3352110a44454cc12244c53d2644c4ad93f14d14a5b466899444294c1314514669da938122ba85ea429f85a8bd16e6685eaaa16a16a244a312e2ac61ab64f4334578b54b415e5e96d33a16abe93d25ab485e8b525213e2dc5e8a556c264c10a88da2fa948948ad8da4842d5111c416e388c317a0471c4ab12f294571510aca5a38afe2424c91216e16e5589f17c10a4c85baa22525447f0561049512d17a0d2a893d25292a3e09f14a26d1f0b72ac5793d1d44345bc8fa6a26a8885125628e4c86097914a2d4c4812aa24b53d1455840ea8f854d1f225210a892d26a494a2a3e12b23e44a42089214a2a7aac83355110a27c9084f48e94727cc108f2ac27a609862bc790545211214b41d52b11f2a29291d304ad8a39354445582a64ec31a3e4fc97aa228c8896a34814c224224cd2dc5789751c61a922424b4a281cd3f0b711ea589f2d41594fcb73345584498625c57a525385bc5387b2d44f89908f2ac4b49114b2bc5e829c5a91216e60834853889304224cd27c1125a87b1e426a4497a16a47c488cd2ac4b4a695e26a16a96a92a8816a449492ce5b8cd4a50b04794714a4d5510b4a8e4fc4d51f1492952104f8a724427a3d96a9484485a8f629a938a512e605110859291ec558a70ce11e4687133414e908c313619a5587b14a4c8b495914d26a5d452a92071225210892b69485292116ab084b8912652d09911129c2a2538d21e4448b5304c546c302112428b7af23c860ad211b54495b4a102514990b557446d2d0a7053aa6514558754441c44f44f47929c9d95b0790a716e9f93b0ea5e55146c0ccad8ad94668d430a313b2b24d51b262242888124a3304222ba91b2044ecada1a4485b8b51321cc1a4a74951f09952425e478ab256182a98a88c146c3346089927a8898a16611224ab79611325b84c89514e608b495154c4f42dcc12768d82d51b071132236249612dd4942c514448a33b50f)
(k 10 28 0x275213146691f16e4a459a4e49414a6292b29a4a4484cd1c69785e8a1a3e15e92a7e13a0bb242a3848a3e5e8658b727c24229c62a7e66827ccd4a51b08b1023145995a24e2360de46c5853f11b3149797a27c59a8e27e46ccd14e23695a722d285895866aa62b4ed4649921e2d419a9393914e4a4a28ae8879765988f8a74842049c9212524bc5749092949ced0811128d89c8669392d29390f0ab16a9098a053a3e0b54e48c85a86d46cc52528681492528da7e2369587d2d49f061d5323686a4223612918a8da7e13e9a92f286062a7e25c988931564fa560da1ec868bb22c2822d492a7e9099a0bb49cb311f1213150f09595614349c9598a24e2ac2192b132294978892d45982ccb5484ed2451125a1324ac54d351121461069d932564a584ecac93a51d250b18a51a53558495831ec9aa6a1879025caea7652cc9ac24085d9129094d0529434843c896ab2224a6aa20fe4946692d4c4342053a7651ca0af254c9914b565212b65a4a69315145eca996304cafea192b0e68c839945256888112a1a6ab7806f265532cc2bea08afa7295a1614348450d9905fc1ec690a7265212864e8ac8ca204a887958456531112534888a2a329f82bea9a82584b79572964e48f0c513a0c9a9619cae8cd4855309d15327653a8a5bd2f0b5093204a289c84c89f126a98b5966272225351255f42ae5e89c8cb54c4989f1571d4a89355150b08f1254d42de9caba282958a9a3e5f54705e81257954cb29512628591927e485610a2a169e823c568b52c24f84c8a51269098a13247c4a87927e4e42f84196e244b58264b31ccbb12b1962c224aa9823d0b13e4f4cb18a4c892a6a23ea283b947125176314659329084ac5fd1f27a2549a921504adb120b548551090aa647c8912b13d55c2f52528616a27a92ade17aa28a316f474315214e4256658b797627650d1f4649d49c2244e422ca74ac20433553484132a989c94e598889412721272721dcb4932564a0a5623c4e53511f485450b316a244568a511f204bd1391352624089a91e4456f08915350414119aac88954d1f11f5ccb59630b0a3e9d84593b26454d3d15356c54c9a89e97a9c88f98a0d22244c8daa728585153d2b207e2dcab92f56c6298b12a5f49091f4ac9d43c13a0e26296a42c4acad85655d2e24aca3a725385749d9430de5e5472a228a14e51ca192718a20d5d2f21bd1f2168c84e53f13f2c21bca886d2b247ca74945448589393f112514a8959256ae92f0bb1972741764fc832561ac43d0b0ee4c8894e41351f07112f20c8c91f15a61813a478c34f44f96a5e80a7575192729f86f09f8a74e4b509d2325e90208916728e9c94e15a5e862ab21121028f8c517618724a6149f23e57440a165ad191869a8950232a3ab20ec4655124a2322892d29c1fc1121a49d14a14c3795d14ea88c50ee5d86141a5252324aca189951c9f15d0a70a9aba8c93e2ec4b8770c594e4a851851aba2dc25ca713e2d4990b52f41a4274990f214654c6b0951d42dcbb09f29d250bd0832745b8a304a97628c6d0b71c4224a70a31dcc347d2146cc1)))
(br 141
(br 111
(k 0 0 0x0)
(br 135
(k 0 0 0x0)
(br 102
(k 0 0 0x0)
(br 98
(k 0 0 0x0)
(br 110
(k 2 2 0xb745ce1)
(br 94
(k 0 0 0x0)
(br 112
(k 9 18 0x55c898ee5b8af11327c8b8aea9225a45cb51493240ae4d4ad92729653ca393e09f2bc8689515a2dd1710e6585b847a1a618b5949037a92a48de428b54b44d49f27e689250969a2524be93f24a908a4a1a15b4d5530659828b820cb490a4c8953449c925089524345211794348b8869825b8a48ae83685b8fa22452a924f8ad172344524a695b5245b9413449285b9723049ca5a16a292a88a4a724a8a88bc9a227e95aae07f22e5249f32d470b70af08745c9f93e16a9a895851a7e45c568c11dc2243b87d1392b45249516c4ad5709d29a13e609962924b430579232868464a496a264569a29e9620771120834f4c113d295172b627a5243e92123221414a90972978b79862ee2d6ad88f0b3847ab637824237b1e214812569784eaa24fca989691125e5245c8971212c44e98612d27a4452f10a1dc5f88f2a24fc870b114a19660a2e86851ca890a2bc5b81b4971365884d8af24412e25a4c8da5e48c8b92b416e25d5b4845a9a25d84d88b8a391752423ca506d32c06cc116f0590da1c5474649f03687b09f91e1644d9190f69e8c12d4c3112434274b90b516222e5296f2ecd9)
(br 139
(k 0 0 0x0)
(br 137
(k 0 0 0x0)
(br 116
(br 104
(k 9 20 0x4d4b45ec2545185196a9f8d287127c16a2649389128c30c952241126192e0e225444982089132524469252145a97e0b513d03b5244c88d1922b461881214608388da3f94a0572d4ab47c2d44294911f1512445a834a4616a294c10b551c51c6098e38863a7a2543c8ab0d2434468892d48f84294a2642fe55c9492f1469195a25a61830c8525c0ac8824293e2242144d8972b49488112a27a5294730579047c892d44b85a94a0d25685aa8a23e29511324a704b0f62b66488910d4442343e89548c25e4b85296b28255c295475a44f53f14727e5242929685394ab4aa228a5d4525712e65bc2fc968c95a51f14914929e648a994a2045251156c17e2924f97b24e968a88a8ab69793f0ada5aa3a461415dc9293b1674fc4ec8f88d5a463d470975455d2141ec28c49c97214328711110ad2148d23a10a3e84292a308a582144d992ad93b09644407f28c4f49f14e4294a22207a214a50c95242356925a5b4434a4a76ae82fa4e0672241cca70fe1ec5f8c712a26c6d047d4527a8885189b324515471475b40e20e24f8bf2149394a9f84f8a4a7e4445252f2ae2969494717149d232d4b115b13b17e13e8f8a72ee324558bbaba49ca515a15909f2151f08514f28ea484f93b0d2ab97506913b2ae42aba30a26a4ec8547c558b48a749ca50ab0fe23c5f91223e2ad772d42b44a826847c7313b2a21d4469192443f90a20c2b45b23a26a434ac8d24f83a97e2ba15326a0da3a8418fe1d88121420c5b07f2fc474690d6529821dd0b039962246538529820de418ad93f06f09b1fc2f94a5a85a91e31cd9)
(br 134
(k 9 18 0x918489234fc122b2a4a54c5795b2ee246b389daae276a289fa7229e14f1f4bb8a737e67d2315e5fcb79534b453d410a4a7e48d110a528a1924e96b05f574296304a494126a5649f0a51b44496a2fe16c29c5252313b3044e889214134b5102294608892146484f8852755b0852e4294af53c29cab85895e56d6714f28a162a4864941162968be99735660cb78b61828e8464852929d8538b12bd2f0b92725245245796a246888a49869f8a492313a1625c8ee9e814530c92a7e5dcb104d9929688d0bf2941492449698625aa08a712e0fe5f95a1e45745593b24a504a888d13e294294b127413a30d4514e5c81b464ad25744f82344f81f46d2c455a222741c8951929f81621d8e216c3694a5a8a886188516a53c2d4732baa285286f09f2d44085bd7f574a7a7a28a4ed350b1504c147c29e15e588ababa2d45dcb5957544a50b513b53c8912e061272214c99774ecc108c939282524ad852a4aa78488c11b49aade276276abace13b2c2608b52ae4e4a2842aee106b485895e2ce4b95b15b5252f0ee05e53d29c61aee25eb48a4ade28a5655b13d2fa5bca8a9e49414e28a4d49f18660852b0a2253b47d0b)
(k 10 21 0x1068f96a5ac4e821c9b13a9e88f94e0b547c9513d11f26cc11720c15b44ec5844ecc115d4fc5f57147ca09a925429d3d11559d3505692aaa85a8a092a0fe29c6196215b1b4c1172a785a8a50329624a8c917e9282d4b146414e2545691512e6184a94a23e588c1192318141224b50b5454454b914a3246c92a1923644e92211e88826c9f89695619c25a5f492a8e578618c925c9504892a529112c412e1b26192a1045c9a123a60812e1fc3a8269128f89c8d22148e8d92549e83242c4c323a4a84a982445150518da4e8b29582e4951324d42545682fa8f92a95895962618bf1dc1624a9352ba1825389912b3245f9020568fa5053f25a12d21447c69115524c312327430c445151624952b06f1e44543c923102468919220c24a8429320c3214494b113a528af0750ba2922c49294a5044551114914507d47c454731fc938a486d2c49e82c43b0711d44388f2941ec8a8751742bc2451f11f0a653c959251225293a9f892a460d26942b68f92b2da276a4a2a4941a54127a2453508f8f62950b11f14a5396a09d27e26ab692313d162174888fa5a8810b52da4688912216a2c49513d2644444885896a529b209512f1b44b51d4ac4182b51f2764b4b69414d41862f97125e26a16aab92f1024195b28253c95a7a09d96a49ca8a3e5049794f0e227495a3210b2156705888f93a9591927a5448a841a16ae842cbb89d4f44d51f043a7a4d56f1395c447d5d25e2162752713d59ca715d1191b49594f23a2562f28f94f4f44d48c8aea98618b685a82f95a504ae85a93aac82c49b05b2ba364c329420c8147c294a0a562568ea7e6093e2f22749485396a125264c195b4fc4f49702749da7a5249287516a0f62bc8895b4a4992725c83484e93b1472bc88a7a10a3a85393f14f5252309d15e9499213d01e9229f93a0af1ec91a523f856c9493e0aca7a4f9471921869694e6082fd4713f48cad8a7a5a05a52d296a7a4629e5b48e9454fc29ed1848a7e9484094709f90a17e29691a5aa7ab6a48ae84ba8e5a4ad93925a958919651234a4aea320da4ac539820f62baa394f1475ac4091108505325ea48a72229189f891b2e29c938be3169680e4648f62fc25a514b392f52523102ad8a289786d24e27c91a5a4e42b49125c17e369410c9574b8877102608a787f0f633a7a5889d8579921625c858ae228e608618ee2fe9691104f8952d465cc30ad29c2c46485387d744b288717e5897151c29c8104a8ad172a386f1863242c48107f14eb8b2ea7a9214716d4fc8714f27ec78a7058a8e9e927182b08252544428a8a5aa7a9210a9fab629230ca7aaa29e27c608b907f07f27cb507d0a48faa396229e2c4c34ac15e0c2538c12b69e93b2ca9784bd650b524e53c9d05695e15eb394e1dc59c5394f4ed1945409e26461a9e056454318409624f88f364c7)))
(k 0 0 0x0)))))))))))
(br 91
(br 135
(k 6 26 0x23e88913524598558988a48a495625453a76112aba3e26289836a4a27697898a9e10256cc598f524ab97126a60d1f25a1029793d29ea284d53b226584888ca14f58473344df22e4849f90d24650c958d9)
(br 116
(k 10 23 0xb556d1f1452b64c494a7609f4ec5742249f0a71822e56116a10255a3e2924ed0b4d4585470ad93a0b12e45187f2541e42c49d14abd91115a12909895a324bda3e2e4254af1961dd4f1bc2344f96105793e588c12225a847caf982055a3e1b49d92a3242c28f8932e424d0b13ea7820561192294ae856ae24c54922232c47ca488fa225a89f865ade34e49857216b591618727ea48c10a29772de9fa3e27e889869589a8918254162b0845982a7898a8e4e8889568a9452ae13e9ea5626a94848c5a96229c8e9a209353c3992b0aea7a9fa1a1291b4274539822b622c274c106d2c40770da4e85fa1a9593e13e435352b65694d0ee1c43e83692229c4496f09215416c5588b07e5a95d089304d11cc1945590d2542b62553f0a78c092a35aa085653f5749d2929584d49f4a43049f8b79564c4245813446104e8c106313eb0a564d51547d2d13f29a11e27c4fd3514e8a93913b25608d4aca1a22948538a516a9184ad472745bd0b0538fe4f49a85291e5fca0a3213e28a28a52a320334ac8ca1613550ca3b3e48cbf89589d57c06695a7eab8948a093a2e5250d114513a3e84ac9d1dc494b919f20c2744b14e2c20e61023f93a4a45c99628a274239168f9b214a2ae4f92512a59ca79152aa22a9893d13d08f4648f82d51f24a13cb391927d3b13d29e46498ad650c4b46b09f0a51024e8b512a48c9891532c4544f8930b5182454254a547c8b0aba624549ea9613b2942950b1021dc4a94b1161b232ca58b51624f88c8b0b0a50ca7a9a27a8aaba0bf9254ec5bd9b27d3f0d922a62cbe88909d22c2c44093908130430d1516a0da3245888f91517c1bc2e96a28222c4986f3049d25413b4546492a3649e91e0a52c4294d908591e22cb508b4c427d1532c1623685894a27e6ca4a0c0931255152722826088e90b29408b3051f22a4e8b11b20b122aae8be5ca5616111d514a70d951c5145153b2624fc093255454ac92a3e0e6204b109116a3650b13f2960b65293121614612a8585a94e294c10a53652934527)
(br 108
(k 7 24 0xad6b22a959410f60c28b84889f8852c42149ca7e5896124250412d4b1f45ac2c22447d4fc590afa560f613aafa7e3882fc9f98f2829594b44c52cb5b0614a2ed170a5ab256cb1a169285e51d1225054704985a491214ac8a5494a285ea5250c8a94716b07f5dcaf94d47427e92a2e689c614938c8992327a448b92324349391f)
(br 113
(k 10 29 0x5ca4a32610a8a8910855bc2441fd6b262634bd13d102295611395152b048a4a2ec5293951c4f496a5e2624653f0b95cc4f428a9797218f4ad4950c176172464ab0bb1632ad252f42f493484204085095245714ac978a6a629697309550c909921652625a4a2919176584a1ac612627c528a797a286af96f042ade1492158109f64c5d8428c24552d0528b229a146b590a48a5625650d2f06055f494a6945232584a1a7e544d109d077053a56c99174b414e4291717ed284bc98a5a13aabb02122296908854fc24a968b890a52c5293f28aae8bd88ba922bcc092d4541544bc6f0711574c41c44a92517b6045d9220de44a5a17224a55ca19511124649157428e2faaba5650cae8bb26412b2641cd4f4854512d12153d3f15f2d653c9fa2e2fe2b29294923a4844ca723262963e8515610fa2ca5554f15d485431612a29ca2a5e88b88b8ab2f41f48517f25e4fca7a4a0fa4844c5251021849d04a92b4b4a71172868a99217a294a4852c91032922308bd93f4f52518d6740de494911766754314b24a978a39651791794c4ac94555c2ae86931634a88958c92244fd3d09f4bc5149f95729ea190a25a4bc4fc42a9209514aa1ac22d24f428abb91715557c57d6913f62c57d4f17b475432f5153452304c93a2965ec1c451498857a5652c8514f5755714f1a555c1b56d4945da5a0b5a864bc53d254b4484a1a962ed3f27214f14d27219c4e4a3ade958928429a24e47b25e24a53d234b45d94345cb104a95e24c4bc1643b89510a92892a629689083994f2aec08b0a4a2aeb78504a3a425bc485572c25a413c24a9093e5d4b4a5ea589890a17729653d215742ae8c95529e5249e9315441f44ca8a0fa484a794514f4c4484989496044489094912539147095494df2f41225e852cbd089172a385150d4bd2d294224a594512f544a087112f0c0a565254f2e42f51945422e5e8a5a4a24aae84f51726211e928a892a5ad2d14e2ea26296890aae4949d095a2e8a992322ab95b2da0d6a499f2de5fc86a5a464949312465844f4b784284f8b334a48a8e9284f55759c09127d4745c2b24d52d2c659ca6aba256a78578c08da2c6969492ae978524969574f48c947262a88a08f2157244368578fe59cb08a3a9a5449796929ea58ab8bd09f52cb389ea5e12a969311326f9a21574b44e91705785cade27c5bcc951c958a694945d252ba5444844849d2a22152f09099255c5ca9612d45d4512f2de9c857a9e58a1604292f43425e5893d2a20d43292124428c4bc8b94a14a868e21624e814a97a1a4488b9a29689909790a0fe8b9452e44748b89d2424e47d0b913a4a9c206d0a527e5189d14109f344515812f52f27229cb28a6a9232513)
(k 9 25 0xc1ad24e93118213a49a7a2e427412660860ad22b61123e8952b2ae827489196565514f50d0b11962e5470295172624e90d28a2e5350c893a2e52b09590a45c21445ca516c3050d08b93d514ab90d32c254b129c6884586d12f55c6589310d2bc2bd3511e2a26886896a24a959761474448e94511314e5250d1575449a8528cb1494345a8c108993a3294745c498d104c91e43421a569120ca528479822d408945ca19475a495949274bb07d0990b2345490c1224b111d2e52d03044094551c09d4c48128a3053d172375170a3a2ea484b54712a545354e449c6884c4a2abe5d80f28691125a594bb2762bd2f098a8a8b92b172909c24549192923e42c09fa8a9e856a2a6482d442c895251f24a254948b30544892262454927202cd2912f2ac910922351f22e4549c8814445242528889147c4e9321942752512a5e894a6210b0ad2ac949121123e9252224c52113d09da62484276484538c34fc4fc97a2e17a8a992252264cd13b2cd1f14544c156a487d16a20432466a2e29c89a228c84f8b32226e85448a8ad8891154c4810e60ada5a5d94e8994727a464b789aa164940a6a889d9175458925a4bcab94f2b6575912c24d4b885e89daa2b49790a8a766493129627e4c51913f17609908b225451453245455908d4d4225114ec5154b2160f251531165464810204a7126b08e68f81264484bd311e44691742c9e8c913255c9f91912f08a8a65cd7b29a49422d4b08b4c422d5b08b2f64bc225772d24c45ed1558c2a24a874d3b52492a2e1311e458cb483e916448c913229ab798b06d0fa1ec3b42c4ec4ecb2926454594a398956cbb8475b711a52c095770d61cca74fc292448a72cd1f2acd1145384df)))))
(br 116
(br 108
(k 9 21 0x651a22442a2a6a7eb1ade5e525232454256b7a4e05e948345272fe8591e52849c8f14e448444a525231c4f91a6184a92632c31ca99290a59164e88f8a70a71bc28647ca720432c5344e94ea794a252688428a513a49842a8211a194639866085149494a1f40653d10a1cc4689f0cb31c990990638c64f85389193e24a3692a04d27d6f09f29454c8d11114aaf840a7e24a03f344294c34fd290c70992ba5048c93e4a414a4fa4a4fc9d0c708d4a4a289f90a1a252831d2327e2947d0c72747f09511a1a2514136be94e408650d111a9489f03e94a4e84689d14a608c347cb101ec438c317c30d1f29e29ca50c314e4789108b10621c4794924a1f495053a3e12e9f96214a4e8479250c22c4539265c89f83f94a0a54644f47d12a584ac92327ca089909932c304a709505153f4444947b2324f89d8c34544489293251c54ca51a24786049b1061364588909f25422ca710e23e46829d232c423452c9f23c13e588ac9824e84da8e11248c991cc11f0e24c89509b29423d8f2de162538da08f1b44d0ba0b127a368a711e1c44a815d3f574182b695d49c9f0918d24ac4fd3d0695b44783496d0b42b634aba2225291a27a5841064f982254a093a94847cc311e29c3087128258423c952e4b5)
(br 138
(k 10 25 0x2bc29e4652317b4bc9d1862ac5153f292588558cb037274a48a295a24e5787347c0a548d4329223ea294f09d4b48c852a4e4bc5248f2d44084e9232724c4b792d25216228a4ea4e23e49d3f0ab2bc2c4bf14323ebd94b2b64b53f09fa46a793d2324e4b395d0610a22c52f11e246948a8a7627e4ed272d41c42749396a30c9792312d4a4c104fcb512aa289f95629414f4fcb548c948cb276a493e2e42d447c24cb90a22949d8cb16a29e47d2706d3244bc294294b947cc11315242d4234c148c2be4a453982b892a5448884a8c120408147c4992d14e608730c14a4478a495627630c3e97e2bc6584a56118247c9792711e514b527d3511916d524578cb28e4ec2b52727a85811eac9812d44985a94a51410a8882d94aaeaf625cc10c128c24c8d06930cb48711560b68897214a14a5c82b9561c4b51491961c4c922c2d41465c8a51824a43048896a25c1c54522c578c60c908f9495ec358a7ad223c4b8a32e4294cb14530c76916988558b513a5886182d48b15a888bf15e2c422c56ac22c24c4578bf15a3249d1b410b0b61b4ad0fe2244e85c9921c42745198232c8b05f1862acb11dc2161865aac224c24c4749a9490a30a298a9e146ae88d08f946618b52e4528189921c432456ae228a2e42b49687f30c4e86484b89315e32c4ea8a3685c8c20fa2745596a1267696202d8ea8e816ca50a792625cad0fe4588e9292ba51808d28c9322c30b162c428c4ecb92526185c95f2d4c1254186a783a9563b4ae8710ed32c4783b4b114a4e88b06d2220e2b895b0b1222515491110b12755f0af0ad07d274690821444a51111eb096a14a05aabe4749d0fe3794519622c514c33049f0ab04995a23c1d4a51362243889d22c14a459822bc5f8276ad89353ca485f12a28c558af27c768b10b90a3254768a513a3e90295832d3d23a554c98bd8a394d604aa95b13d5b42e2bd95b53d730932b664d310479964d49695b262a58a78a5a5a1ec2a2a791617352d3104bd7324d192221193b453829cb11da22d7309894e4f84a96a2e4cb49c1275446495f172ae9592221828c860a6a1274f55528e56ca79314ec2e65ad3d0ed29e9887f2b69f94914f0c38c929a5844ecc58812c2c9a9e2fcbda922929a92f053ace93868cb54fc29e2c4cb0a657c9f95b5ac4ec9aa3216a139524b10cb464ed48c12a2344297230c204ed0e229a2d614f5244f8932329d89dace2923a85f1f4aa851c51ca48931840c8fa5c4889192d25555d098a225946a44999652425424ccb0fac982144e8ee2543eafa769292c42b427c9d2ba5ac618ab1da3784f8ab0b92748b012a9890a2e45691130c4986f15e1724e99218622c06f0710eeb2a9e49849ae625cb909489f25a4997e186518cb162608888ed11113a4f8c319207d21c428bf0872d62ac9513e4a4b11722b632c2c495304b54acc7)
(br 147
(k 10 25 0x324af0649da24c4c8a709b2bc65a8a25496857a7223eae8a506d18548c074a504949f47d3f013265a3226c4e97d28a7696129e4944591e25a4e4a29252549496a08f96a4e95529e4c49e89b3048581ec368ab89c8a55a4cb1195744b8a32741228f93127252c4284e996a28889862d409332c9d2de196a289b1224fc9f09c9da4a9610a796a52d2909b1cc859622e42d42d4ed21624c42c9f09492a2628589714516a4f98610a40842cb512a204a504a96a658245452725c86584086152d1852b45cd5d4a49f8b947c5a53d2aa27a919829a81822949689f19245824cb914a324368af16a11a27c712742b4810cb22432c4c962262134134b10f204d2745153124c24c369310b10847309718c27c58a7e294132275690c1186a283999629489049962274650309824092a8f84e56f29e47ca09451313244c83a98623cb913e458af162162658588ad20427cb509f49430455c988912e45681f54f2824c4474c3132a289c89d6342742c4c157429a448c12d49542c54c54cb513f5bca29313b42e41229293a2c42044e83ea4a30c478ad27c5845a9570ab94516a5c91647c57a160609722c5694753d4ac46427e9c9452ba12215a9893b5445c4ae9394644952b1232565a9831235e44fc53d4d5bc4bc4f92323a4acc12c40a893132c53d4b2c5251164ec9584ecb11162a26592b4648e93a14149432c9d9452ba4b4b496229c52c6592e14e13aae8a316a2b4c12620cb16227462c9359d231234d45a4a6a560934ad1d4f414e9191d2e60cb48c968af53c1962d49d2e248caea3294828ca7a461624b8af1232b45452d1232d413a579572221e49684e92630d4d09319652c519850c2996a895925a989da638918ad11242c52848c4448f88fa564ecb111f4fc2c4a55148590a05153b47c9111f2c4858538f20ed5155d0ed444c309504ba4a48c8512628e8f92913b16213125448c8531c4594e04a96224c428da4d86393f2464f858812b494b131c9190a47c48ca711e4a4a3051923214c90b11234a4610a68c925247ca72445444289123e24cad4b427e588a51234b44fc96a521234a511053a7685814e3996222c518c914a8f96a04890a4f8204a70858914a45457125649859c8e93525649a8a5688598611a2522044da3e5188583aa525a8538a684fa168f824c9ea5254c24c691243294a02f29a9e91d2524acc7304d1)
(k 10 30 0x48a7a60a9e584a7a52c09532da5ecbc93956c19248ad218e5a54114f48c53d454bc17d326ada52a58b693d28a5649c9412d225e20d5b55d0d26a17e09f64c16ac98c72c6c085ad931962c612627cb152d3d0c90ea1fc2c4855e4252be96356d4f1230a09234f55b1169794d524988688a78d12c525024cb131c3448684f92f56c9e8bdabe62d2326a052d0d29c6b44341b465d6331cab8d1b26a4856cc715b09e0d6a5a1a27c64c9b09f27455b1e0b6a1aa5b0a58831c62563192344b6868b2655d491955144ea52918bea6a5ecaea9ea88978a7a6aa181a54a5231560b124a91a965ed972de192162b694156d3f025e5b4a0982cb98b2fe57c25e94a9e4fc2c45397f27eb782c42526496a29c44a5e57c9f94556d0d0a58b110a48ca0a1a6882b6aba46a89352864c4575254ec12e6593f24a95849452c4ad251234fc5798e2565596f0a798e97895a8a5744fd532c40ab48cc729c53d2926aa381842ac5aaa216a38864cb50b5604255392624a44c9220850da4bc9f98e688544b532c51a46256618af3b42244ac2764952b28aa3951252252869620b523c638a2a462ac579da21a53a222924fd1d09f96a0b526229c9d5ec27e1414fc609532babd8af2745893e04a9234fc5893ea282d491282c585a99652416a2684f87712a9f8269962b4589561825bc122305451321864488d12609948cb11cc64827c5f96a26c4b89912632c254c90952bc254c295a16a254a09624e83b53f04d224578cb12e2ba604c90a4992988df89f112589569589f8a895d2d44fcab1823253505f4919414fc9f12e54cae9490b08b50b514e60ade1824ba6a2b65f8cb18112a648b14a42b422458a7e5a44989d19613f2c4a7a465742244a429e368ab2a2c08631630fe57c538b112b64c9f48ca0861ab215b1bd6f04fab69a95d2d42b44a8890b12b2292574b7844986b0a7e48cc90b115d12b30c4592515a6492e14e5a49a8b697553c29c8b08b1a430ca7a8a0de24cb694f28a6c56114529ebc891891a8aa889a82d504c14340932c4514c117e18253848cb12d422ccfaae1822c4c096116ae48e62c66045705a94edb8a88b10b112629c29cc115b30c54cbf1cc10a3b5532562b8448ed1841da24c488c11cd6164c29c30c56891962428c90b108548cb50448a727c619821614fc9e93513f564614341ec4d89309330445a5212314e5a9561562d45883f8b514e2c44f0379351925a9120da2ac29c5a8b11cc9f85615a09e2244a93e09e29cc330429c558ad1922c46087a09f0f62c427d0d12629d5b0c122c4352b04496a558c22a621a5ec648588e6b483b4649461625f84faa629d5b04f8e62828698242ade04fa524347b14d141434c107f2529f82c47b2ad5d0bf14726224cb108683284b2562489b07b15a399622441cca70712fd4511632414e2b50d30424624cb11922fc6088b4a412a6488d2ac973451f))))
(br 136
(br 114
(k 0 0 0x0)
(br 108
(k 5 16 0x5148b93f4643685aa7a27a4653b0a527a9a8b791a256869c24543852125249c91925)
(br 145
(k 9 26 0x2b43145a85583496a575490fa9086d08918a4c4948ad2aa938878a4a424949887d1e41b4aea5a13e0c71b44fa5a4a43c85aa1e07d4b4938f65e84e55313e2d45588114a4288689391931c9c8810b4a625449c96127a5a89910e0732b49c966112968514bb95d24e2329c8f608262c369862324e49e9772d424c3db362622ac8c94727c4f423c892629688c8994bcbd0585512ca514c48991275b49c89b2b495a42020a4e948ad2c214629456887143272b58f62624e46b13964c31d7b10d2729d8225391934b52b13915b272968bb9211129d92e629224545a46041632444fd0d1964bd19544328a1a620895a423248aa24089898e93815e5ea4e28615a2324c4bd18a9393d2ba10aa495611949cc74e418e4b856a9221aae8a4a721129385b4ab272a1a4216115a11243c9f8fa2da63a920f2aa9992fa8a82d68a8b19662d50f4e48f93f12e575490ab5b48983caaa0592ba584b19569e8569151124088798e15a1129ca422d2938a6a6224e86a8a588a48479272522529085e8e636818e4c8731b4c491960449d450494c711a30d2d15a2c4850628ab49c4c9811622f42c4af18e1e42629692e694a2850d6d226644b093f2924b4855a42f4294c72da5144b48516918e54c55962ae815612e62a5a2bc3c8da2c4a289394925a4284c8852f4551291290c558463894858aba1f549484429190f23085e9612fa0c31e54525231c4a45ac3d8bba56638bd2941e4519122d65782140519563688550d452245a469149056d4950d451e41a4c72c515344ed172304668c9)
(br 118
(br 104
(k 9 23 0x4ec4844a49713b22e4c88f484628bd11a204a99292ec6d2de14a25615e5e932032348491120f615e2565e92ed884ba421320fa5588f252062469452ec54c4490a9684494513f25644c8b92f126204a988d1325d96f17a3c82b2968da14d2b2b79852e65c4bc921664c491914d1e44c4a6955332a28aca52938ac81569689e8bb24e2c4b2b321e49908983eaa64c9272ca30c46ab23681b5211a4c486390a5148cb020fa1211622424ca561328f91712114a8788b93b49c4a5131215142c4791b4a989392d2157508f0892421a49789da1e2042c91f3145885890f1ec23c469312422c4494c726425262a2613242813b49cb09492249892d14a2345690a4a545056a42264898f2b4831c5e896869264aa8791b4588851912da484ac92927aa2aba0ab00c95663932132908618a5162448b0a9246432a4f52d24e204988994a430c94921292a28515211e4550ab07330c579290a308923c1ccc548411cc71760e25e8811620b22da949652d2252a495a0c72b47910a3082143e92f514a089086383c8fa95a922aa256a48958514ab25ec49125e81495bc792c231d2b28249c9795a24e22e24eb59472ac978979161165d8a2afa2824c49689797a525615a42f52903d86510a24227c8f30c4089596208b30cab1292bc644c729515)
(k 10 24 0x12e2cd2f21e45c558792ba23414a1122bc4f97a14a9e8ab1366f89ca1ea98ad22650c9583ea4e15b2865b44b894a56196448c212e928b30fa1292b215a5dd430ad5246124a4ac252628a300d640ac2309761545992511e28e63a5e5283d85593b12e4ac6392f32c4a4bb1e521093a7231c850908ab2526293d089214988c72ba96854d2509a4f42a21c52d0fa32896912554a4894a321e4224851b410a47d1711e08f2624b489232b08988c531c4f81e4a52ca4f44b44c495a92654529c10a56b45655d1024848913e558565212b4b50b301ec571669d9472a6559172be11a156ae921046a4e8696a22e2ac810224ab116204b52521292b4c71271ec575192942b40ad1bcc729431c814bc4c49f04d21a1564490e22e2d4af1260b32422ac21a2c8390f21a44bc939532263d9631669f95a25c25251459584242434959255649494a4c42b5192ec11e26c438ab27a4648909c8f622494a76554c794128693913139684a288f98362c2944eca1a421150f2b4242529065d4369862b2252b096524a49c5853f1252868785858d2264956927a4e45a87d2aa46436931264252a292527a27e1194fc4da1a0b658c4ed195a415a3889f56c174869124c52704353f2d2938ad9312c6a9856919554a193d1669c8449194ac1c42569e912ae821a4489f10a09a4347149c4c8b32d44ec07b4ed3147c23d132aa6f81ec9c89787f1892cc8912b4c41cc994f438855839932928c713f2b6295294b4bd087ad20a54ec5bc9f0690894e4c325e47893835827c735645a93216a448cc895ae22245ea721631cc40ad218651aa60f62569c88723e43ca3898a5e24258d6931c4e44e42942944116a9d96525e272b489f2629391722686804a294895d45d56d10e909694ec9295527a24ea889f1534e4968579390812721cc8f8f6a18435512c2b5893a1e0bb12f25c52a42958a389744c98a5262922014645d312ad692244c8c715143415a8c95b1324c4449220912d21f4a695b2862d22c9795447910d0a89228c9252624282d5195744fc4ec654b50892d248a3256c56cc52862c6aa821a5a89954cada621224fc98a5603da765acaa8b55bc9585f31c4ac388ad0fa17a4348908121a989431e5391a92622b64c5391736444356d0fa6644e4ad2d20e2aaa8a1122ac31d2f09c8368448f2bc891434638990ca179524ad0ab95615a63a5613225c1850d0a4a1aaea3e18e2928694d09747d2504998e14a8688927293a7611f525450a2a928b8574224ad24a2cc9f956272a289398aa1a4215d524292568c518e908a1a2e14a1b42ac489129592712b5542249ca7a25692a1e14928a1ec658bb50c256a484ac7d2da2569897d28a584892ac5255518e10a15550c4ad6d62c2565b5495bc514812c231cad454b1))
(k 9 27 0x13d02d54723c4b5452a24f8b90894344083745695116a21d2112f44c4992b05a9a2a38928892aa5bcb08a9a8e4345c8dd14a8b84ac2651721aac8b525e9e89093d2569c976709152523148f90f00e64bc9898a2521129887f176314198614aa9125446288225e2bc7b1261854bc6312e292249124c89497e1574c4651961964d49f89715e2acc92f4314cd47c70aa61128782ad171669e8145324891321fc6289f93528a1fc6297a0c92ac5d8a297a49a3e43c479a23748c894915192544a393d25e18a264314389312325842241125d8524892cc658f625c3f8c54a42bcd1056c894a46587724cbd0bd324192628498c52f429c489663285d8bd30c22c9088d14a4f49a93116a0e20b52249b12622c4b88114e2ec4c8cd02b96a17c8d34414e689152cc19b25e54d490491bc2bcd112e2b24691213f24449a3232cbd2ad1f1ba3853b08123e192097a92c98d127e4c4bd5146293d13e0bd4c48f09f29d1337c58927)))))
(br 96
(k 9 24 0x27c1572b5610954950b1622ec12a859254f4464928bb27a9f84ed45196065a8a2148e84a24442cb529c29c659762c4ad16a30c5181294e1344a8a3a961a45d8b10de1191c42c49524c46485275170ab81bc8b24d0b04288112a858b545c2d55d0954fcad9722ae2ae448c914615a0a73248984e9965753d1571a4428a291227a588a2853912244bb58455c09d32d3d1262ae53ac21865dad20a2926bc9650b4926ab84299614e2b44e87207911a27437624276448920ab912bc8b216234aa21965c8538cb4650d01864e9128b92b0e2494172172958a722c2249f2b22c89c9252b222813a989250b28b84ea5613f27c8f05149f165591316240da34ad213a5a42748b22442c9792b2e57108f13e10b5945893d2a213e47a4aae816942c1c4ad13ab088d16955c890932e442ca54352d0cb21a17d4b4658992b23242748154406f4ecae9435449393925645c770aba7650c30d2712545c9592621a2eca706d13e09e2d96724e24ea6834a4a24e2624644c53b4e4b28868a79191fc102c791e57d5709521a2ae5ca4a4989d85ca9e276989250da29e8e83d93a8b84fa5a06912d63c52a1a276a2a5e1721265689709549c528b395329e4e84352727c1392749f45c4345d8b915a25e53d17086b469390265a1690827c29a9ca9e2569f96f464ac95112b504468869122549e88c83328ca9a14e56d3d4ec27d4709eac255d5f11945cac9411722ba2e4a693d12a9ca4e0c349d13095986157434478b2a329d88c95527c17d465792be8ba426c9c22f4878df)
(br 101
(k 10 34 0x18b15c97a4204d485510ca1d414d0d293834a9621cb508b96a9787b2943c8389210b50594843482d5272941d2aa49427c652742d4ae90a18e2d4409214e44bca989093a6681a415651c9294a3089d4842769092b2a6ac8b52b44ac13529a55a564bd1912b50c2acbe92f48c1191c52b14b4bc9a8ad0fa2542468c95b5a4c7095a6219a919434e42254512b16b524cc945143225170ab0ab27a5a85a844a8a0d5a725351707924ca184d844a8a3695610a314cd169455310ab19427214a389152462aa988ab4644e495095494a28928b21f45693a2764c42469895b27a514a5947276a88830430be9c8b68a99234c4ab024d394648a8b51443e89c95e63a4e14d10a8c9751314e4a2a1a14725e8a92527243541049851c871261ec2949f584584a3a8640898a4e11909f58d2f1264ac24d5f14353cc5898a4e15aa293a09794a24c8731c27297a1a125262938b307d2628f9452ac0ad5149328e5845d85594732e2945d856a8aa585154b60c50c52545274584a28a2a62bd8b0ae68b81ed270b34e459b264c450cc994a225ad093b26319c70638a521a93af218e0335352705759c3f97b2ae53c9314d2862046f11f272a295f01ec575e43785e49331c26d5f4bc56c870c70ee32a528ab28a53493a560bb05709e1dc9d1792bc55ac249c2b54545d3b03f8af5842bcb50da0943c8528ad0ad2643e85292a6382555d5342b46293912a328529270fa4e44a852a624e8a392b22e12645d611d9534ab127434464b18892960a527424c7916a29649cc7094514938c70932040b0931451e43e8bea962ca5e04494a408c52722644a8ad1560ca2b4408c51e44e49d50d23484b105e8cd274aea524b45a456c274b495b55c4494d2462562da721b415c4c44c5471628b90d1473169183189b0bc48d5b25e47cb50a4aa218a3885e85a8918c096a3883113a55a6209eb022d45bc5792518ca1892a4e1ec97aa62747302643f86d2d291a621f4ac85a95725ea491e4a52d02469ca7a1c4aa8aa95a1310f2a994b2461b44c471435272c2564a8897a52302a4a8a11f52c2253b047ac297897a4a4342252714323e0ad47d3b1472ac4bcb513b09ca1a97a4ead84b85895651c25d2f4ac5145152f1610ad16a585650b54bc558ae9629d80dabe2765143ca2e0f249ca78ad2c2a18c49272ca4bcb0a56a685882ad611b40c64496a2c28c85591731451c5a91e1124ecaf28a30686a6216952ca184c8b54bc9496607d272a485684796aa28348ca93a2ca4bcb50ca1b56109d25435a5587914923c9498a0c090223c0dc9d5851916115b2548c8c54c44bc2b52729224e5853b12f51494a1a91a42649da42c898b90968a527202166492d4f45d8872256927453c0f613a8595e24c5acbb0ad176428b125a938b928e98a2e21620451c98829442d3145c45d6711757453a4e4e88f27c28a1b51727a49553044a2e2e54912705911752456c98a8a25ab494d0bb1e416296aba8582d264a8a2c449d5d29a9e80fe9695a1e5514340ad2a64355b4bc9d94f058a625f5170ad0ad0beb465788615a2c88b8de13e5885891927624e568939928682b459162a9849822461254634a50ad18c588490aa12e4e97285a42708dd21e09d95121e9294b116204a189d92902f58b15ea983d89328a17a2f2a8956a48a2902644892aa1f40bd1c4931021292f53b3141511845297a92a3e4f42f51908aa7689855d1327c11652823e44a92308ab28a25a3894d1022728c91545c204568a529a454948414d470992504988b310b0ab13b18a1692044585725a5695524a1951f0e621647828e14aa4a3e448651471530f69d90b22a62a52648951ba2169888fa32909be12722e7088b97226c538c516a2cc859231926c8e5)
(br 111
(br 112
(k 5 11 0x11ea68ad12e8ea164d43242b54b1761cca193f484978b0a2627e4e945)
(br 104
(k 9 23 0x16612f5242cd3b50ca9a1e2bc4989ea3238c045ab20ae54d5b25c988b2a9617c931661028a8538a993f25c59a866695a1664688912a06910212a3784d2244ec4ed7b2e656ca708952c1a5532325a83889f92e06f28e204892d49283792a1acaf0579122ae56c29a17c9515aa994b5240f62d5490dab485249545412a448449221532447b0b545456a420f60f64a88913b29c9909946420417cb51122642e6a995b296276a392a989768f8968a983e83692a2d54d15e1690fa56d2112d276a485aa7a44a3e45471868d491322a60ec5d0e623e11211e5d92a1125396a9888a99a0692ec8a89927a4945a95a8595644c020d311ccad89751c9daa652c12a988892ae5593f14910b49462a5e50c176a982ed5308142caf11626224c8a95a1123289792e1260e6568c99124c82fa8b92f54cb30095491224488d1650f642c8e88d24a3c8858d629256498953131292978859311ac9aaf21260681e4931041269895907b1a43588d15a454bb2ad1f08a8224954c4389562fc598ad1328780814ec97912143224b89350ab25e5255354410244a2e28e8a86b0b31fc1124fd510972acad84c95a1128a85924c15644ac22a2126398ab5642b6a98ab25e98a3ea288f89f88fa2ea28c54642ec2ec2b28ba3e464989024bc3989f2163151301a44ca8e43c5e5530c552c2b47f05f22451c8797650c9fa624648f0ab2625ac4c9c65e88590f0578ad54c4ec204bd29622c4b89b14e25e194ad5145155921648422c2243d85393605b225152d416c7d0a71ac2b422c569150360c5490ca484930448f68585a8a8912242569151d41b43c891089484359250891c42250b22a5e95614d11d4fc2d5151451ed3b27a27ea592f4651f11514e5848c90b44cc9)
(k 10 26 0x710711224e979097ad656cb19452a614a156488af4944953b4a4274952aa4b48a82e9471562552142cbd1762cc9f94327a04fcbd47c25e62cbd13e0bd47d4b1ca9484e986262296978831da5aca389f5bc1ec6194b2ba395451470bd4bc9892116627d4311e0ed4eca19560a5a3e51c6297a2b49e81c4544b32f4c896d4ec2ecb519a3b43b4ab45c13a628b519a25e76a261862ccdd1c64ca321290b51292b46049d5842b48147c2bc9102257747cc89714649c8a99195444f849497a7e09f09f274968458ae1cca29351024548eabe5ac18a47c9a93a97a9229208b2764f91f274c31610c527a5153b4651308994a4550b0a6912244a892943c0654c54fc9a8a49da9d92f44ca289dac224c5595328e4a40910e23d8774ec358628af132102a4829ea9a525282595a4649309492529256916112276224c515a4b817c931910915245846115a122a8912194358224a98a2b22455492321ac768e216524d71149494ab47c12d0832b694912a485b55125caa811e316949262743094a245250528811772452928e4bc47d2d15b4e4c522a11e2724e9452b689a160a99572765c51f524a792f17150c9c88f22615b544295714950f2f431424c408449562e64f4b195928a584a38bfa3e1b49d464116448418da3b42264ea7a4e42444098aa6814b3149d8a5a264e9471569f81164ea7e11d4fca59532051f216a482751f05e89f2a60a24e83092d2a6b0881272a491253447d255a424a4f422662857a7aa893a47c3882b43ea921c4ab294544a1a2a8b80ab2b42ce558bd2950b4944493f0ab4bc4082aced50c2b52909795a30c2250b02986d6a4890da19c5189912e05f22c930d25686b16d05f524498912f44d95617a1222b4ab29e268458b20ec4a4bd8920a722c58493132328668bd13f5855511510b1532b4890f611228cb505684d07533625d6d224ab115149225551151948113b2a62b45385281ec8119b102ad9262762054b1612d2a1840a8e1124bc570a35dc0f69d8c630225c6f15330c54ca594f08b4bc2054942d290ad04cada08e56a5214aa9892628578b50f625c22c22c16d612fe5684c84995a4095627e3295513b3142d455aa63e8498a516a244a985248b5844d8bd4951f07b13f45c03da769f8c347c2f51524a4e427e8fa865587311e4bd19484c9)))
(br 146
(br 110
(k 0 0 0x0)
(br 108
(k 8 20 0x5fabe4f87b2a6344438c7136036a7657c528fa2544d89d10b136a997a29c5d812a5883e94a5849aa7607ea589a93e50c31433a858b4a9a9584aa6a1ec4393d08709524c9a8a70499a25289f4ec54c9d96550d4f139474898588a50b12fc628a71769f814cbf2822ec538b78bf10e12a3d83f4ec272a794157c1dc5fa7e14e3f86894a50c4fa2e4c88e96314a5645fd392860e2322325972d6b49890b35245756106389a2a8a52c41e44ed610c25ea9e05da761928b89714e588a54fc09c8fa0a23893527c4b96229c5daae13b1c40b589e50caba9e5fc9fa7657c0fa9d91d26a4f96213f13f574af96250d172b2d0853895162194389222a62ba50cab9612b21753b05d4fc2c5173448538c61923)
(k 10 25 0x15313f59413a49a762a62fc4f93f1365fc39a8e2ec4a82ac931312f45d98a0558fa274bd14e24417f27c6397a25c478af14e2fc5885e88f12e1fc2c89515e29c2fc2f52f2c4930ab162379352650b0b128c03724cbd12e5344ac4bc373264e9550174d283d2f4b28550ea314a687d010b024fc9d2645da2e5c80fab297a29c2f44993a13e5199210a58cb69312420c213d1769184d8918391f437827e8ba7a6049508f1c41fca793d0e26d4988c242922484bd013b48c9113d53c90848c914c43291e5e93a0712749e8245170268e298895324a509109f1173825e85384f88d2cc5d89a16f29c5994a428b785eab25294a5986702d94a3d94b0a5324578951562ec53c48d590bb36a478632f49109f17a28809a5290a5b4368929e82944d8a715e428ab0578bb0bd2164890a29c559b548cc6824ca5122648c26881666490a1b49c86113a2fca30931922d216c5193d2f227427664cb194a29e989a5176688b48a4ae2c082d8fa2444fca38d10425e8988c89692e26890d0712f427c6512a1713458109c98e2bc369711f42f43e9229186c41353b29238979062d5d5a4575493445e85c4d16044885e95b1533253142c852c41162c4598a72762ec5589114626214f62cb12be16228d490b1344072989590eaa993d1312b2b8ad616367c17c14c6f5bc5e47f4ac53c5249110633859468b62604a389eab222eb8851d5f15e988a5857d574c4a392f5e52306f1572764c45ad4757c5ac9194b28ebf868b722ae2f4af0734bd0b2142620c21c49f8c948c9592f0a494f4c45d829431605171171171262bc45d2f27e6384ecc748c57d3112316c53c98aae12651962428912824e9212e52d22610b27c9a90d01dc4f93f45c7313f14a95845c978b21a49fa1a968478458c2a56858b107f2ecb905286489694a5694d08b264488568da858b51622aea981cc5895a23cc5aa29081fc5953f13e4bc2946d242244294bf4b46343191e25a9c89938ce119a0bcaca3b9ab13650c1e431c990990a51531532aca5a6262c4c4c73449f92208554d3954425c4fc9116b15309926d510ab50ca5a6211e6894d3242b26888f50412f0712943d922a885593b2c45445293a162a68c915133a9fa3204e9328c84e8af14e2c4c928217a1265d8af344cd05245d90aa981a56913b48c1a52f23c14aa498e09d94e4ac05c3f97a1248f12f2cc23c1ecb312e31c628c314e2bc730bd0254851c498922104689561222a8478c211e6699218e0da15e4d92b18a0da5d848ca594e2f65793b31c4ac29cc7194d10850e69c82ec9792b13e6893923c03d94d54c9d8a6976368c93449c86118a5593212a5249893a96929099047cb30e21dc5196215e4786489789fa4e9d91709d8d245c4ed590c3245612b415a5893950c24c61858992958a511f2566693a30658cd114718a0f28f84ec4ed271ec59992192192939860b32c51713b0b292e294b1a4e50c295173442c425cc90a545c5188f5841465889719230c52a56558308a70a38f68f815e6887713a2c4ad0b2a3e2cc3b85112e63c5295f0de21c9952c51c2c42c4ab13b2d24c4589923d92f13b30d2709f89d192498a54acc702953b13b1929395a1462962ccc947c47891435213b404794a45c2a242a4627e10a9192227e3c95903c922a08a1a426889d1533343352927229e08554cb32264ac4b49ca4653450d21324ed2622e50f)))
(br 151
(k 10 25 0x28225a4596b29e29c434a5048a1a6885e94f26210d2f52d09134462a461a29f8a0a7247848c53c4a90d2f4ca9812764791d214588b916f1534f43252110a3151705e85798a478b117222ca0a5644c4ec8989313b32444c64a7a53ca1868a564b40932c669cb916616345cc90933145384287d17345c44cc514e5056f2969d8314ab2bc969460b62ac96a4604acd11164a883514326858cf8af2166888cadeb494114144c63885a425ea2a11924612b2e49d24c1262ed170a8af28588b8a590b575191475042c68b95d2965e55512a56c2ae2daa5a462ed2b1470b690b16656c4d8e6256c0a4657424d3912b2b63791753c26c0b948d8f19c9fa865e851c4c52312a53c2545c9392829597a1d44649d2bc990af027ca72745d8b90992628584c50b215170a2976688b9a6a0ad27485a1a21a21a2d4632e25749aaae1761a2a295b17251c4f44e9c60b92650b0b91174f4216429a2898b48bb14542ca485f9c686a5a19218f49c49d4510d25a4f8af42ca894710d2ec2ed5308593ea485da7e25a1928595129c29d391274d4958529c6478968d121a13a4b4868b512d13e2d8458ba19c3884b8f625aa2a1631e264af0b918f25a0b65285c95e102a2886992859532b442c868a52a64d4b10859023255114613a71a427091f0c70c7057132568cd031c4e88513e26c990daa88588c74e42ec3899a5e84d8ad2d51928a1264acc569c5a89d3325f44d8951120b32d4be84ec6912652c5292b27427ccd464409290498d231c26c18e1e84d87b27469127244a284d02865da7e2f87102ba76264a28f648c4489718a4996214a0c98c258a9618a4b87347cad48447c18e4848f8ae8ca2a09d0584894c51f15a17d464c70ad94b13619a40a9219424c4f93a0ca435450a4ab60fa092a4a566384089d16156c4d85143b52c594c71194351f4841acada4e2ae5242a6a885f464852c49494606393a5e8a52420d22f4ad16a4792d1452524342a24ea322b627cb518a14918e274994b461849862a5a5382d5192b425a9e94922e4ac9482b56b4643029d8ad435390912cc2d43492b136034a9e5154908f16124c610615cc1a55709207d184b68c722e5153b0a2a763c84ec972968f8a291f13627c9196a56862a5a0de0fa568c525a2d49912915a1a4b301853b09d24c34834a4652cad08f95a4f8c51ed2106924e31c4b8908f218eb6893a8a272429626481329194b5dcb18b191e4ec5d864d5b27689917024c968bd11e4894d10a0a72764898ea8a4e1531325e85d9022c451851a5a6684f89488f30c588bb51445c8c9232b449c8ca7e0611a44c82b69da4e4acae81da969484799a2c26484b92b29c11e568ae3121324988929a29c5699919413f1a4992525d8b1052a764ac14a5189b12e4ec611621221a4ad05888e132a783d95a3c83143092d52456a466385184895a296618cd01b2ec58afa25631c618bb0792b5454842c416244a8a254948b0a5a33447c28c52cb14649692931c5d811e3495128ab4842a324a4ad0b09292b48c97a8a9a27690f076a2a6e8e5)
(br 86
(k 10 28 0x27429691855a4e2ccc91172ec4ac8fa2a2562562c54b24e454890bb2c24882087d1624ca42214324938274c95244889927a1765bc9eaa2454a0a1e03d8c349c958aca969096f4a412b256b78fa0a2b6a928a95927a5040f28a8851eca9861a522929f88a88aa529389d94910f22e292918f623e3c83492915e8aa420248bb25643c852421151e55b27ea48912b20c949c1e51524256551252a282ac94a2a43c0c549d2121e2bc5e822c55a4e1a5510f624eb792216223c85294d11612964fc485451664d49e96a2922ec8a89f0bbafa4341e5491f521082226d493a13f17c8508ca46a884842a24847d275190823152714912146489a825142ae908604ab1151f440a3e0b148461a4e1a447d6f2a651457848c4fc9a8c709fac29596f524a2a2a24ea0831d195443c90a6883c91203b87a18eba855a4e23e8698d18106534545050c1f48c3b93b23e4ac4ec8c99f49c9d484274919612264d49e9455445148532408fa4e618812ca2463491712327d2110a1c4b50558be83b96912b49c7d082162c093a2561ed610209925a8a54849e8559a24c82245fc4e89183cada9399224e4c9151452ed210c95444354110a87a9a12617d1f4c09450ee0d251479524868a48c72564340d431c868c21dd0f22e49c244c54ec1a4316638fa27e48c2a29f95328e28e19d230b12d2b792209ec084ca9a0f62f454cc317625c54c4ca7e3ea4e0faa58588b51668b89f94d24695a3218e28e0c752495b169183eafa27651d6121a53ca185ea323e8b52b64aca193d2ae10424c6185aaa6868a398124690a4e15f1654ed210f2644aa93d0e2ac89192145c16548c499351a4a79270692d42c49d05a256ac831ab08d2434a1a422b28b84ac20458a46a495930249c24624d5b4841e4c527a3ea1e16918156d0d22e2cc1622145e87127a8788f0c0a1e3c95548c23c3ca422b62765952329a2cc5796aa29921560fa9181e43ba92909554540f22750f32a27e48527246515294e4ed25a42c5c8588b513a18615e9c97621a28e8ba5a22e27cb395b0b949c4e56113924e1b52b16512d534bd97132659cbb95b2a6a282254526286a1611d21644c42d0d10b25a9593f5355708b94549cad85c962a182a6294578a9a9e989570930b54ed4d14f5dc96a162164e4a28aa94d2ae5c830af229ab2a4e4fc1454e4932a64b42ae9c96732649d3b10b5449fab6176a1a4213a2b69c89c89d4b44e4b529a26a4348ba761430f627d272da578a693525a4e5574f4e119a22a6e8e5)
(k 9 31 0x17a6c85449d2822c4919310f2628628558d197a8b8a7a162bc42d2b155365210d944c29a274d90e2224989235242a20b118a8eb22584d91564a4859232622553d38c938b52322e40f69083b8b92744688512725c2e45794a12a4acd93842e4164a54b48782747b1b2648cd1ba057992909170914f44a8485233144f5272aa0bd1c48b85e89192a9685898a09d24e5883394315e919174841172f448d4913b1269099244a6219a31c4acc90668c748c2ad171f42143029f9310c748c4489f2f4ae89899a18e9086386397a224b149c4c49096a8c890a52091292484389921924486493d584948c52aa878dd3b47282d4ed04992315d11948cb9a4e102ab893a2e4f457c9194728a2be8ba923144650d1232bead851d1952c1862ad2b057a621771f4558c75252312349c48cc521a909da0a2a4645ced43c9693b2c43b4dd22616225a9e8af1262fce125209da2e629c62e472827c9584598601e47d2c4d111a4b408b10e45d4b28e5752131430ca510a1492424fc9390f1dcb52aca985586182ae5ccb291f21ec4951194126224ab4541b5792c4d104923c224b551411456ca29614853905a455d31224418928a96d584be961334a3915484a096f26254d49090a929c8388850ca558448fa1e49e962254810478ab22421cc5049986314791314e4910c2a924e9da0ab18a4e45a92d13a7693205dc09261a9653c93a5a5142966194714e4ad2111f0c348449956122578938af10e669da04b49530ced4544b8b13445aa522e423a8a890a762c44ed3911d27ea496538c8c8dd1ca03b9390775244c869071464b515e2249d1ba3445c8bf1c670a8609f9212625249595f0890894c49e89692a2766289da429ca2e55ce329e48c8f90f0af14e24d27324a3)))))))))))))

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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1.H1 := by
  intro c p hlo hhi w0 hr hb hs h3 h16
  have h1 : 106 ≤ p := hlo
  have h2 : p ≤ 106 := hhi
  have hc : p = 105 + 1 := by omega
  subst hc
  exact one_case (by decide) closed105 (fact_or (redAt hr) (redAt w0)) (blueAt hb) hs h3 h16

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1.H1 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1.result
