import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H1.R1.H4.R1.H1`: the innermost unequal reflection pair
is p = 106, the pairs inside p are folded, and 4 more cell(s) are fixed.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
The reflection step (`foldM`) reverses every lane.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1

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
(k 0 0 0x0)
(br 112
(k 7 16 0x2565c8bd33e5d49090d33624e26e1dabe8d96e4ec8c95317e02dc3b46c2888d90e1429682144388113d2714e0854b5192742748d0909552a64b4b70b7464c3813b1bc4f63c9288f49c9b97a9782dc2dcb91328d93924a13a9799e25a2d633c9ba924c44d84f9a29788f1668d8588ee29c908bf04b336938b9068a6e2e49d95324cb5)
(br 137
(k 10 23 0x1962629c85ea220b132c18e9c91128cc51ba3b419e232ae863a4a5ac5593a1732742f426c9d31c275874bc056d792c45288f21aae8ae9253149d5a49b8558478979724e96e32c2842ad2511e4884896e26e17a48a221e9692a20d114224a4bc910912dc3d60413c4912f09e1225b8278c54445505189e2645b886a964446d09916e26c8892e26e24a48827a5e25c7914d14224427c9b2b64ec1d8b589787626d250c525e8892b0971ba2229b956428a389796e5d806a6398a65a8a09f31c3388f19b18e9786299629c5593703097a12a27e359a21426586586b19cb72d426ea595d0dd60428e629962ed2105089898aa38ad8c3ae6978678a396e9b89b98732e51c3b89b2b627c25cab375394cc03ea6e6290d1421bc688b90a12f21ac479692aa2d25c8494644b52422749f15b28c478a53142e46f51cc712e29cb7828e9b97a5f95f0b494d0c500d98a5a94f4dc9f17265c2e44e8a50c50c52d49f51c155544b905ca6e31d5d2720c71e4c50cd98e9990e0b48de4e94e05e8c51469b8b51764f8672be65c2545294e31cd14bc57c5e8418af9a22e59728e5a451caa9651455e44e80c25093a0fab49729b84182756b2e4868b114a2846886896a6396e060d352964ecc50de6387117a1722842155516a10a10a555330b11f4215252421c4c551c0bd1393142c4b50e43145a8ba4289994f1422e4714dc2744d94e26e4bc274b917a8882d44a8a3aaa444b90fa26a1bcbea622849901483d11a5c8a10d628c868b52dccf46c28419e6389f46c285390c732c4bc0de5cd2f584908ab0992b26789b8830cb29a2149f8710f419619d3727e508142c792a9796e13a4686798a5c833c379212e4294ab13e1dc5b89c8cf2845396a12313a0a2be87912a16e19cb52e69785b83094a2964a89d0b509a8fa5b85908d9464e8518cb16e52af226a2466385ba72d7a6e26e294c53447686383e96e32226e628e21612dc5197214448d2109796e264d12f515)
(k 10 26 0x2ac51cb13749c8b932cae8a71a21c4a689788cad61dc4395d1a231c539462962acb722253cad93b1531ab2a655851c4ca5e5445a49b95f25e9c89313a25e2a619c991264d897956156a68559460b64951125aad84c9254ec02da5e5a96129a28c889512ba4b55b1632ac9da322225d816ab98992a24b4a4a5e4454b49c908df05aa621da2f4d190a294565972b629aa5a6233cb98c54e46393f14b0518b316e6742cc5ba7a6e8d12623153904514552d4d050a722d4ae921265370b5554658df16f0b52725880d63cad6ac8519562729e8ada4e21c4a89d2964452513928e49d2f05896e1315dd4b07925e2c451b0e1466788714e31c5cc9294b49c9e89d434a79194cc9584bc35e5e462aba4e9751475849d868a8a1a2214b74649c83b49ca2229caea6e2729e94f09ba2231c26e889311392dcb491918a3c86d11116228449cc51ba2d65c90a09cafe9e9792b6554a7a5e0bc9662225e8b71724e8c52aa4e49893757451c12cc70c3937214314c70b746468a8a26e9ca4a32c4bc5bad6a2a324f4aa9312f45088c94a2544bcd11964e47684c92f37491062862a22222429af14732d1926253c44539545330ed17a2b668847821d114cc5d92b14e9788c88f10a3155d1111a25b84bca5a8a9286299617aa8a1a12f2dcaa94f18e51c989372b226423c16ebf8a74bd190aca629c8a79610b113a5b94908f1362ad192764dd2713732cb509e89daea5645fd2f4cc9ca7e025d1161d3724e1c4478b727e4bc5a94f2624ad2112b4b42ca3582444ac2ad372c4950951dd5513713727cb306b0b151c5ba4a0e29889291923c17abc8a38b11322cc4d4958951964ed3718c17ea38de13b2c4968bd13a4d5310990772541bcbd10e8c85889714e4bc5846f0b12aa1f4871875c498a4a2ee09112e0d6319629b95612a2ca9589a9314b4b72e4494a513108ca6e2c8ab035a560ee9b92a2dc658a70fa5a89f94f029d474ad2f0ab25e9b84b4a3a5612aac83e8cb2564ed3717960c255252c42d45452f26a495313442fc2fc57c4f88732c5596216a4e8a5242769be91802e96a28417a5baaa04ab1e29c8717a2dcb918a97a564449c8aa85f9212e4bb9be31c1962a263cd114a4446388d0b918e2cc9d0cfaee31c674b72f52f09713318e545113153d29227a93832d2f1722222221c46888889519f345452729795d2f437cb30149552e42f53d4842f431cd11be4e85b83d0e24e44f46897a528658b913a27252852a22484a11551be32c4c8810630952acb9292284b50df0991be5e8cb2765f8ed13319662a6e91a2a0d118a17933c5f8a518a9589c8969722726282dd2d0c71393145093a68862a4204fa5e2dcd11225a44caf213a53a6e13716e688bd2ba315271be1a228a629553b51112a2d4a78554ac82dcaaa9e4452f2d64cc9f8a30b734428ca517e37c06d3445299557c4fc689455e52712f14e49c6796a2aa4f84fc28cd155423d271665e833d4f27e65c9798a958678d105b9a229e3444f8c72ba1a25a8a5284678b31111a262a961022944389957c9180b363cb9ac2604b892a1324e8a71be2e233c5b96a27c528515810b08c233eb792d0934455502955d554b784f8b75341845aa9e515790ae96a5142d5610c45c539099142254c08f20ce2d4318c714e0763f9666885087916a37c52b3a0d15e4a79690b50e234561196284285113152f0b90712f4bf4dd1524a16a18e32c4b92710e1e4519624443884b8794cc53c5885a54f07949488a720f230893820d271e46388f16e5a97a13316228a928928e21625a84796e5e93a13e408588978c72be48c9fa665084f89c8cb13e24cb109323cac8a33b42c49184cc8d12707f2dcb52f44bca50b71255242f59108f2d42f5310e23c8a124418a3c8126418a7a5e9385343196e27c5f24649424d3b0ee29c23cc70b732cb50518c714e18c4fa5e48c388a1274d14351b))))
(br 93
(k 10 28 0x27e0ae8d8b30528e229d11066d134549282894e17aa39321221b82f49b13233a5e1ba5f8628dd32c6f8de60c14a25e5e8de32c6f8ed162354632a614714e02150d2f51b24244c9793927a4d408d4bc992364351549c5c85e9be28e454bf12731429e9396719615c4b8a72262fc5892f2946e8de3541a2ab84e8888951325e93949c44547127234508a908caae232a397217a9f859c670a78ce5985f1a228453859c992e52f0992fc11ca51ba12e6280b9254254a90a9104254990f21adbf0fc2e4a79550d62649385c966d38772ce03f264271832824843a820a7a1be114468ba1ac264795dc60c538938e61664ca5e152244bd03f14f27a49c62aee4c5293546348c091a2a4c9331a29381c4a5133123226688338de5e8a713288807746d7f0ce54c47a4e9288d9112fc4554f12d23629c9a8dd13218a2f4918994945fa8e32c22211553d252324c48996712311e9582a647a462cd272f4658274145850ce918b305991924a3393122651c9085fd23444bd115294990379660914b49089d26a59c610994ac53a3617a10a9288f13229ca90bd095264658a52265888a91122622a8d92525a5c8d91ba9784bc2e4a093125e8c93b0b9114265150bd53c4c4a51591a24bc40a1a3752337c0a704b4cd8f2b626458c03758d9b2a264cc194f08313c6112744cad8d9a66b3899830ab63194b0a914f2642a52d0991144b49994e14f4859b1b259a5e04854b2a46c8912b6978371325ec538774948d8df12d15b04b2645544ca3606696b6657412ca704b04b13d330271212cc3649688989aa9e17aa28dd4843ba821323755d14e0b323269c13d7b1844bc994cd9b0d996624429c7749424a29e538912625ed21131444484452e6097a4a90a9656c3651311314e4951b1312658308f11913cdf51cd502cca98dd23c2f5212ce46495a5e57c9c8a51327090e2be132a38a291310a226ab85f2361a23156705989b444508ba17a2e88d21a1b49686f1522c4ab8e105d1665e92505f44424a62a8e428dd19c17ca386e09c2cc1a2bfa222fe8d96721c3149092d22a294548b11b2374cb12513b08d97a43a2a2a4708d92652f04554f48c9d83452351c25643a5e374df06f876a62af93b1c244cb393f28e3b844d5f1324ac9d92328e4fc6592e4f819c14f48c969a217a869212320bd48d2714144c298991ba478854bc46425e93a26232969150939da22ac38898d94d44bd2323c4bc2469791e14a938e216244c8a8428e219d970a52652504acab85323d2f0ee25ccb83b85c9231ba388928dd50411a478dd19c2744548f1ba688a990a25629a4e08549ced0ed2651106312d2422f699a4614c9f84d49511e48c9903f25e49c90a4a09926631859c8f09c3b9255acd5055c4793108e4393d2425dcafa462562b9670ce4bcdf2ac37c13d4bd4f2f44e8a52b252453d2523251c2f53127e09f9672f4a293514a9793926293849cbd12f37d110892a449c5ac96955127464a48979424cc54a2a28e928a51be8d84284c4a0a5e3446f24a2546f82243588f27a5e82243588a91e5e9494bc4685046b2942625ea4a32c4aa4628454a1a29a25a2f51b01e56715223c94a1a54430208513a2a42e94ab3a1a11e59cbd10d13c4fa5a4ac2f5274bc21c54cab8bca3624e9997725686a9e4e49088685b5532d613c90a5a5151938457c27aaf97a05109534515044ace3442f5334344342f51527c48d2b0254d52f0a888a84bd151224c4b2921144564256c4bd14a4d44bd0d0769f8c1a8e0e24343095204f8ab2f52f13f60c918674951304ea320b2aa89101655526a5b4b083fa4649c8c92a12a2aa465212ba898c2089a6630a622422a4488418e20e224e0e249d2125431a54a5a25aae8c217b18c370951450ee49c9f91e0c2aa88a9284b4938a6869aa25e01b5530e29689d2a270a1a51c6f92312a2349f92122244cb11b2374b7)
(br 149
(br 111
(k 9 18 0x5542544854753c49587098844a4aa384a96ea285b945434515570baa8e4c53b05f93d5141220a74bd312145589ea762344aaaa0ab26a2624c945242aa85125a3e85b86313217e468850872f4afa9e12d27a4849a8810a2a8e4d5791645158b0831020b24689d27625ad25c84e89496e0b22c4870b7096204990fa2d24a89115620ca10791474c4a092d0952dca50448952f49d9570ee29cb512f26a2a65b8554b74c4a395715f67c968254b714e51cabaea2622d29792d2e421c588a709551d3b05a8a0a5e4d53114e644a30a713f51c4d5574f4d1028abaa8e1ac9da4a0aba8a5b59f12a6444792146412f514888e2988ab94f1454c50d0a3aaa538b712f164988b896229cbf16ea393505e97e8ca8a28e889371192ae2553b09548457c5f92f45455c55c990a761c4c4bd22a4dc2163596ea797226e22a5f90d2942fc4dcb925e45418c4fa9e16e8696a10e16ea784393127c55821d4f2f44e49e92d24a4449a96222a4a85cada2222a29ea761154bd4534523)
(br 103
(k 8 18 0x1022965a852ca292a4ca2a24a085494265150ab5f4b544c2d52d27a07e55d0b0992364e88a860489a2a4fc929324849ea5e10e888888e20a68a685a54d19c96a3620d4f11b4cc53d0b1214949512114246899b220c4b709e899a4a454af92f2dc485112722645181584dd152625eca393325e5bad622a4953b23257c6b22a22a9385245c87d1ad4f04b10a44848547181455550949151624ab3a24e599111194b49885b8b12822262148925e4445183196686a3609796e2eea795f09916e9ba2a55c98851a5a4444944f4a085aaea44cb708353caba4e8597a16222a26a2b28aa664c4454a896a14f4cd0d0b14951b15742c4cc8d91521622693a2210d1268d9112161275049297725e55c9b9114e44bc55d252369089c8b5216b5849c794544dc93a665198a10d13f2544dd352968d93d10d4948c897a4242ce1)
(br 151
(k 9 23 0x52826a5586b344c517e0338de4c88d08732c6297214a9282e44a8ce2944f8559a209c1ac631421bcb503894f4dc2945a9a25e8a78b4981344548688c98a793f3446dd631ac2f4551022d2604aa8a12e4830d127cb70d110e53a264c4a3911021c338a311e6285b8a92765ea4a11e14558ccfaee71c4c97a314658344552dc2059f169514204b916a2aac4b0e0bd534b5945040a9e514ac95b21cbb8a7a76cb853d552c25345c8a7a2618a285450d5a9ec095f2b69b85294e8a85a44c8b55156f05bca293b4dca78aaac616e1322e4a688d13a2a45a902c38a74549895728ea888a8d114e55d3f02dd4f0d14dc628c4996444ac850a8a29e9d85294e8a9312829c8ab9c28584c4b514714731429e3444798a31846ad62e44e4bd44c44d1101f4554bd11a284b92525345eb1e554544cb26467c9d14e17a548a50b92d419c2145e88f2d425236837a9a5c45b4b51712f4b715167c32ca7344214658b53154f14602dca113a4c8b517a554b914e13716ea694b14d674675550b58b51f45eafa12963cc0ada17a4e83794e6884f83454d4dc4398aa28b38a7020cb72e4658c098a28a634bd14e2d46303889d2dd6b14f03456718a21d6966d8f44d1518d14927ce1051b62554ca88a8a78bd0bd51417a8a891534d088a9126896f2dc2d57916931409aa6224cb513aba94f28aab85ea82049a9e3787d2ae2c4b797921c28a5894e17912ce14351b0326a7a6e19f2f4908494bd5145a8c523cb68b913719f0d65e8d1b0263453864cc3967102bea9e1772e42e47d11a3024e8a95b45142f46b2da4fcc396714e2059d035a9e5a93228a0bd2422a8868d62849f881604b714b0a118a10e468b715216e5ca8a1a28685dc3f5b45a99617232d590164bd4dc5c8544a79a2658b4ace17a5a84f98a494478688bd2dd132228a947262918d9)
(k 10 26 0x8d889a4a0b724a4a49193f272484b5121092a4659c90868ad6a29532be27a859631254ec0a68a78d10d14d43f254aa83e91a4a454ad65b8a5020463d1b5acb711a2944c8ab2d41a22d4cb48c142688a542c9da268a8274b53842dc2d4e14b5371b208c90b1c244cb71332424b5111332644f5394dc2328d89b9c248c89a4a0a296e4cc8d816b44c7d1132beb39552dd4d10b495372c64ec888e12b28a89b81ac2dd1b2429b88db3e23c6ca2aa797a2368688588f13922a8898a1112f44441dc6c88995255c9682c8911b22e496a22454ab57c9d97727254c16221c1bc589a24f42d48694a1752d52d0b51a25e85a8d127ac389914e384a314704b98a2ac671472f4528e284b4a5344a383f1220b2434b114e2342d41f45d1a2294bd0379562f4b928c28caf9c222a242a38a51b225c9905283594aba91311ad18ab2420fc28ed184e5e810ebf97aa795926a17a1065298a29c6c8e123d250d11c23145394f24a17a57d4755c4945890d0c5344a88baa5a14a8a8559722646c84b4d118a146929152ae484bd4450b10d22a16a3149e93513b17a4f50d0471b558c345890d156c14a628b915435e5bda314e4794f13b1492b2b1843ab653c23ca494f1322e4c48aa29d7f16d08f2f4868e10a7989104348913442a8ce0592f5471b225d250bb95b26ed79870ce51c13928c4943f58c479372ee51d7f29e2fe9fa9a16a4349288f28eaba163128c81a25e9152b222a629911254850b12d4351124c02c259447926a5a4a6745997a5e4296969a28c824d25314c897512544c3451126a8d84b421a96a164dca52a25dca2842c30a9a07d0a31749546c52d1121a8a835a8e10b4b48a90d14708f05a8a94f13544c10d2c41ad1311e169752625050b53444c244968c625a2c85114d12d5f06709144cab2d44f4c49472b252c2ae9ea5a0fa90892a222ea4849e8888fa8a86fd2d22acd85a496aca52c1ad4122a564a691163c515192ce29a86885a621114349291557c5a468aee22a5249c9310b546412a5a9510cd8c6a79654344351111951ca0855caf96f62c18d0d4951b2f40a94d4a6a1a13a5a846c93514565192724849692538426a0955a4bd21aba8534ab9a2969370b556490aa604854d20c929331322ac7092a54c49446d152421643450b11544c594b4a7a28e3397a5c8d92dd27))))
(br 156
(br 58
(k 9 28 0x6786f1e413d1e46450d19e1a444a1610a8987d0e292849820d0b1265187d11b0a128d1319623cb515214d27a27cb3814a8998e869572529794724a4dc4bd274cc146928518cf44d2112512744d23137059ca94bc9ba664f511029438a1626d2518a10b09089142c4da8e4fd2513d4bc8f1270b133c9793310b23d0d12d12f44d23061152485150c5113434a28435412ba1f442c8987d644911134844941bc7d127434b1137454a304ed4114144c3e92d434b595728e4dc9e95d44428e4350b29e6f97a22624c44d1529e2765148582d2b390a32c4ca2621ac194f0934548588f46c4c91131c14a6591121caba5e25ea4862a8e11113a2d4a695d11b2f52f4dc14a89a7a13225e8d89127a9482745e93d0cb4344789911b1564f5114bc46d374cc44c85a4a22609d27a44d154bc9f93b48c11b1692e685a1a4949e88598a2d21e4bd048a164392310b14516a6443ca1a4990a2ac29427a928c50b50870d6b48794350b1362ac9191123c42c9949c4f44452325e6f9a211b34448d1505ea36868a904fa3648c54921314ed0518df1252be54d270c0b6a57458ab632c17e26d2712e9d94b0a10a30961225589b16732cbd95357454c6b0ab25ca5a5a8694712d4dc4b53d0bd0bd15d2d4ab13616d132466e8d91aa16a46ce1)
(br 44
(k 10 29 0x6793f25e554574b592915627c0e213d1f4b10c25183c93a19e8a88561413f59c9d89daba55ca3196aaa2604ea6689a920872262ac4995924e0875150b28c454cb4dc51c16205d1e4a5079604679462252709d9465bca793f156162678588e289844a2a21665a4a09ba264f5332aa8889391b0b12a64fd250c732c888b991b0ab32c8895750411b31c4d4888ce22665888a7649d2f4cc4954f43425408f2ac4da5e10e0de9989996e16eac84489131c31c4bcb7504224cf0912d44bcb146d0d28e19e16b53c26c8d82d90e23667a8e28ec195715689863a2a92897a6e0ab11345446c99a1a5189ba4a62852489a1a888454b5a5e66c4cccf2524fcc19474f45042dd4f4b46f89124a2c4a88c509796e4954f177514b292928e24a2dd412ba8d89b10d2ac1e455a7a24a122448b14b428c92a762364c886a229380890c2ba87d0c728289a4e4dca58b1494146938bf0b124e2fd3727e514a792f226989110b128a62955054cabafa928a996e16e6389399e16e53d2f2225050d10d02dc91434518512d431d410b54dc254a394b26e60d250a32c45148698a8d8505271311225a93214a5cc9b94f0792dcbe92d162264949112d615f49ca39912c22e23085196292a7a0991841848917726e38911454262979be8597a092a364fc9688890b37cbd14217a2166f96218a4b46f92122a5a85ea7612d1f4629412224d45aa4e0cb31492a2691814a53827c338a711b222b38b74343145aa6a10d10e2745e8a559c53a2a8986588aa362ccaa93553c4cd3d08aa7a9182aa8aa8a4f45a846c89a2a28ab3afa54caea6e16e988a7a5a9784545aa9e26e2d69695326a4f4b709f44c9d95713151d0b13b053a5e9693518a4948aa7e0b9a762dc18c4bd3b46caba1a51c16a85a4a24a9b897a9e4cca2899a2221a0714bca78a2a6e52a2a4f41515f45a96b4bc06f2952f16e21c85a1a4dca384cd47495130a3042a364449e90b27c07a4e94a628a293d12d4c489a466384342d5752622e2aca1a25ac88b4b0a16abf965085584a30b516e2ad370b744c10a5e8c70b713f2949b8b328d3d1593140814b4a329e29c435134d50b09f8b717a3150b26a5142745b93f13542cab086a7e0a32c45e8c756c31d731669689b0c74ed2f13202d53113b2cca31321564784390a0b129428cb543457d3d05994a27a489132f50b0c089d0aa858a53152509496e21a3c84e88697142c5b8aca622be9b93528a5182745e8b116e868c528a4d44ca5e21a89a3605ba5a4cd3d18a9185e896967051ab2146a985ba5a55c9994556c89a1a88a4e276123222ac93f26659ca2885a5e9893721a454df3440b117a2244ea6212346c4293b292a2a222ee2c50d15621a938c504ea365a84ed1b4cc90852d23454ed04c52716e9692512a484e11b21be444a59472264dc9882b2baa2216e9794726e4a40ee5ac6b0ab93e4bcc384f16b2969b86326a5585b44c44553166998d9094852aba37d0d29249413a63476951252595672b24942d531292ab8b728e4f49ba5a0a3434999252a624a5253b10d1114bc5f895162ad82ba868b524aad96e2b69889926e4f5272466e8d5)
(br 79
(k 9 23 0x1132948a8a91424c52f16233c6c86388a9411334352f3144f49892d51c6e88894727e2264c49da5e25e868688c72ae4fc5aa1624a4bc5a8bd25a6789685354f12a16643863b4617d4cd6727e8688982d44d4b3a66899774bc4553f28e131222285454dc4d44bc63a668698a21618e628a389b44c868974943149292d29e45486913314aa94f0c0a9e5151525a29a17153ca28c62f50d10b4ec4453113751d2f1132624949b8bd12e1dd3f12d14d44c953451b091a224cc9e9473b413a898ae89d444dd12f3848504b49286ea2612d59d2f0ec4342b4ec9f8314978769093710d0dd0cf1a2b38950ee4dd132ac2668689621a2d44a9210d14bd0b10d11319b276356a292d25221a98ace17d2f24a043a2662a8e14744c9890d0be2545a99e5dc4bc859252264b53710d3b470a3625e0d14dc9f92542cbb86390b4ec33c2969b96d4bcac8344c726e89a363851528c12334442d3d11b44c9d9491ba2169897a1425a86898e4d421613642c7d2f459a4a13d1254542cc9511542cbd10b2c4494b51122849a99e266444ed2644f408753c7d2ba2269986f0a10338fa5345344f2a4c73141f410e9987a58863a5a22a928628438c51132361bc6298e97a1a08da223144c8fa4b49988522a76848d2f08744c9090b24a43410e9798a4a83e9253746c9962aa22a5e92d0899a217a24a1672f45a9a25b41125e88e275150954b5370899a253d0d10d24a58892a8e068a5e89a7e8d828a14f11d1546d370a54344b02851b28a48c18d1327e8a90d32c17a28e928b50b517a8a92146c32d2302596a5150b13a638d912f3842229996b2b64fc919ba5b8494554929a285897a924f45150d26e28a99891a2a3b426e5593b374df)
(k 10 26 0x9792314621c55a6e5649e848c24d4f2da58caca6e4f49093b2f4589310254cf53c5f8c724237c968d116653c9e97aa389ea5e071514b68928d128a8d92d4dc2625a94211e24c4495213725417a92833c979129896a1c417e928fa16a509628584283e9210ba2248588515217a8a8a1514112a2a364ed110cf18e59ca593315654c53ca28639311a213c2f46314e2dc4a8b319e8d8ab1594ed2f2ae86817a2dc5196a8685a92a1a29b8518954f453d21047823c588d154cb297a1a22146327a8580e6a397a2a4b3494345232229384c48d94712a2d4a2a4645421d0d03ea22939da0de0a34bc4a93712e5b92327a4942d4ab10e2642dc2dc9545513068a262d4868b717b4c4978989be25e21a9da5a13b4352512512528a2d55b266939233746c8d5111092a4e55804d59c3e8632ac5185590e42d2f44c4bc9998e10e49421c1e4a331d1b10d1272c46385d24c5f82141f4445331264393d4bca392715612f4c49e83c9460b149c5bd374944546114144442a165e846d113b46a85a8b9a1a4942d50b04d51b1274347928c175211aa1125043e93d10a88844d1b24a25c88a2a6798a0d109302547d1466896e8a92d24a9b85b8bd13b2be5a96905e9275dc2dd5f31c5f81963193b2d424c6f0b127429d150b54cc24c24cc714f1bc9385496e1625a89d8bb92668868a7e5ea5e0b10614cc5aa5e62a1a126a3886821cb10c71154eca397a5aca30c610a9285552f27a4dca3a220d609a3c91e08f2f48a89514a5ec17a86887155454b592526e51d1b090a9e34451d1b52cb704ec8731c9b97b27e13c4a85894113b21c1f86f2f42043e8d116221c54a2214633c8502d8f24784394a62a262ba1214f42154f2f42782a42f4610bd2c455d3754d2512718a33c7712f1bc1624347d22a9f89b89288117a6293f2260f2146628a51524a8a115743437a820f26f8a703c88f21a5e85892617a4483096e104508a51025a8658a311133c5b8df5ec4d49684fc9d2d21465e8528bd2dc2945e98a2a62dca684f17a21a3b93f18a23623c4fcb714a96856c588b7435352d421ca9aae93853c9796e8a82dd3f37c4b46faf668a1611108510e4851b24ca39da15d266b49411be19e2f49b2c6136a58888d6162b592510d32c2828892511e2a6445331969d9133746c8d520c12f46c508672d428d0b27a12a929c214a25a06f16a9389912a2625b8df49414249d2f12756451a5a1fca591b29425252a7e2364987d13a196558df4350b12548c21610e5b8ab434a6886a7a2744ca261470a7ad6678a396e2ac2dc55a7a2629785b92a2aa94a260b71f5231133442dc938a785b9275dc1bc224b70b7274c884296297a3625e948df434968938968588631211f419cdf49497aba0894949794f6446449514b344644929274341312d52f1be524aa94f24248d770df24e9488d92d09964497a6e28e49d1303e8928e24346892949c62c949312d64952d2aa9ea165e821d1b3b402244ea8237d2f216869271da4b49b95d07d4f45f47693d25a9897a29c50a22236494e11b21130774dc97a660c297a2ac8990a0762f45994a888ae8275574952d08f1562f45051115d21a5189949c919ba35491))))
(br 163
(br 58
(k 10 24 0x54c91222929412524d49d89a82da4a19e1da4f98b0d51ac3193b514314a68d532c1bc4949f0b633c6596a898354639375145a95529e3b494a460875145151314b574918ed46414644c3448f18a33d2529aba8929325a9231ba4a48c8ed27a4442f4978a59ba0859a2314978cf172465251322b66e8ed2525a9230992a41ba9293b1da2e48588c97a88aba1133149e90b1da2960fa29408ac28672961a323c5196a5e89942c42c5986b12656cc5812253cbd42c8f19e16c4d93b146b99194954549c0b942c08a97888a4e31c5a923025a224284491e166c1a4a464a797a0b34ec04b4943ea768882c51126c5a81aca327a2845a90a2d6136429274bc4654b12523cdd06e962294cb14b0c093f564b924613c8596d166142b182e2598cf29ca5843a660b2378a596aa2849545142204378d617248d4f354494889da9686793712731424a89842d2531424a85a4e2544e9462d409149444a1624c4d91923c1221e4889630b528cbd2b216a6289f29e9788593227a918629da3740b91646e89f936172a59261dc5982385d07752c398898c20d62799e48c44cb18b48bd8b322648c7327e4d86b06b13c2464a89913a4b8de0b609c3984f166438398ac827849a4a1cd4552c4b05ca9a1525385953d25ea78a596a1664c9a714f16a5e89ea26859aa9086a9252b6514a984f53b24a4b435a464d4949331370b148c5f8ed13b2f51108893656d2f2421454949093d42c19e4d8495212824d49ea1627a68a9e6f85145151904c972898a50b949c4a8a94d4a78bd1130cb11e1c468a8a0d1232a290a2328589b84cd4544d1109f19e515213141469085b44fa325a827d2116a1bc48a261464a8a910b2745289382748f0a5a829393742c49c8501b10e8989099e5e816293a1644ca29a237d2502962c50b242928b9047a162e459a7659cac91103ea4e1465a9331be8c892a925e94f4b4504598598b69721c43e84aa9216650890a52155484c518d10b2cd2553c574771a352c9f80f267a422a46287d0cf2e438862a5212a2ce5c9221324fc9191928425a909195344b4aa8ac95528292ae2a28198494cf2423b93f2ce899aa8d8d9)
(br 72
(k 10 28 0x659752b2a293b25e4fca494124216548c90a7a2764fa161969b85ca664a4529be49c4c51315224a25e48c4f8b7242898928529a24dc9f91928a8596a1272d48c9451324a42165a97244c908a91628d816e9393b0438438a34ec49852a6e9289529a4bc5ba16688a90b548c908b14b455490842c65aaa4ec5086b48c8ca22068846537222b595d2829682aa8ca5a25aa29412e4a4a3623291810a968a94645a9752ba0bf0b5a36a588525a8c93f266a2859a5e28a4b41f45148931c5e451a5e13a2c4309212e50b12d58c14515d4b49992131c67a324bd59097a16484df4944bc9091b53c23c2faae8296a2a16524ac858ae628aa08b20b30b12d497a1659437a5a16a9085954b1622cd1911a9282965aa16464494b29852165e44aa5aa6890a9e48d27093893a8a216968a5a6e4fd252d655c48d1111928a4b52f4f437c9084ecdf22226ca592748c998858b54b41750b552c5192149c9b89092d31c6fa160564b59125292a62043a365ac8589b11b10a2a4cf0c72d428c4787d4840478c628cc746c9989f27e0ecb71212fc5fd2f49448442d2504184a91e2350b23633c5b91118c91a4e8997a12137c4652705908912748c9e9372265e8a1444ed04da32232a885ac9d84785a90ac88b14944cc2140e2598a128d3b11e2ba3e94113613697a2227693a5a24a444b4ab624e44499a9624ea286789da326f826c9da4a8988c81dd114944649f28a52c46899226658a289d9be2d29694b1251be2344c9964cd3f3746c82d842cb710b21c2ce54c8716c49ae206e92d26637c5b21da708707d24a254b710b44d4d0498b70b744d1b262948499361ac1440862263085a0ba53c3b913144b70a112a294c189615128aa98358ee3642a2a994e439960b91bc275130a721c12c711ba1e4499320ee1724c89308a1724096a2422f255447a4a0d642c479130de9884190e0d62928d94f0df42c9512112326237936242236b389888644c4a87d2e44b4dd2f42741d81bc9b10612126d6b1dc46cbd99b0c18ee37cbdab62d866cb590616c9486b04aa423b8960dd4849314b1215142a53d1214bc3c93125237d5333cd5)
(br 51
(k 10 23 0x56416a4c8b714635465a2654409f44c9b4bc276898dd1da5445ba6213b13b32cb586309926d1321418a2a5131ba8886a92927691813718ea29252f54b13616a6593b1da8c885811e045494a942c4a85998a1bcbd1723448ca8a44c10ea29da3742169780b32625eaea1f4a68c542c42d5d49494876a3226c9d9232d442c2a511545270a8a324a4468a11192e44cc3e98a18a6884bcd1444464628b11a29a8448d50852c41c52911a4449a8b91421424a8679452324942f4444cf1aa12944c9f4cc35461314a9062a6e28a504bd2924bc13e6885096e4ec4c88d19e8986297215d314b682083e9625e86289228a345350c2162a88b91131a2514b695917a49d69464504899aa5aa361450b132ca7a464ccb588c9364d49282f45ca469d8b5a5e0d128a4ed252d25446aa1625e48c9da526f833a58a1623613742d713064a449c5c90b4649d86f99e5a8a915d0c746442c2cd27232928d110b5242cd371252e4554688b911156437c4dc63a8a1be9d86891e2cd1911949c2149393711ea4a3653c166858df30653c28d274c4bd13715d2329d93306321c32c9f0368b1444bd3742a44a8dd16a2844089f3b41362a48d90b13c408948bd1742045c92a1025085c84984b13c4786b16656c858cb21cd54b41724dcaca464d4628b524a18e48c6797716e0ee33c5ca362a4bd14632c28cc55146f88da5e8c9630df4c4a78bf92f17e05f82d4c722545494494c51454f4bd08f53c0c213246a5e25e5f8cb4c44c4df42c0b084a9791792254b162928c088f314a797a2850b09916a4f45196529a989351724652706784f82346133c9b94613e4f4cb17e49cc511e24a4c8b744c0b548d190b544ced018a85902a681f50b2649498306f2f413c2644b04b09e8595b0b61ac42c53cb3252a9852d5332c8703c8de0de4ca460e22e4988b50a9314930cd88d89e43a260b31bc5384c8ee2044384b12609512c4991352c4195312512a2646b07756c56c5b33cd51ba908d9)
(k 10 25 0x584b39412e4b695526e5249e86b26a0a12962f57117a2244aaf217aaa854a4a4f46e8c51da9093351414d26cad83648732d212664bd4f02845ac713544d86312633c978dd2aa5d45fa4256d31010e2f5792e4a59450d623cd514b28a29c5a8df1da9886c8b5266aa8dd15526292a5a0591122844786b27e37462a422c6979312964cd2915312132c2e498a5e37c37cb5b362a6c597b016aa087d27a55492a8a25a989aa0c4b492f52c354968a6a6a0c497ab62a62624bd4b2b69b852ccf12d4bc32cb70c699a3224a93832c768cf26e4cd194ec19e6a8ed0d517231ca68ed03ca8a678b126c1264bc9b49c1674b43798f1daa58c71ac33cad8b609626d8b1255ec21ccb0b924a4c497a6e0e249c5388f1963b53b06e8c516249ccf19624e9788716e4ed334442c45b98b0872a44bc06ccf11e21c6a93a18e26cb509b0ec18e31a4e16c9f82dab63641ba6783749283f17eb5946222438494bd2dc0e64d94b07616cd54840c626d2110a2dc3596b60c12533c31d3314a5183f0c655c494ae90e09090e9291e18e42a768985c83551924a49c5f8c71622941f4711b23441a25e93b2b249cb512525e4782c45a8a5464c506898a888df24c898554d511e1643547d11a224184a106d1524a89298a1aa11e628f21aa0a64793a0cb314b109298a4b4a51be3648705c85a98e4d4978df4649394f04652d2f45893529288806d8f16b495130185131729f8cda9e16a3b9aa364b746c0b734628427a9a16a9f83b81844f5344984aa7e5c9530b532cd516229e49c8993d13a494d112f18c13ca50d157c6c81212c4a6a4a938444429629798a24a06d12d1846f9720432dca9354354b5096925534479a22740fcb115f1214bc5f98a18a318d95c42d49e92d13d49c9889093d53c04b514988b50b54846747d49c49ca99872f65554f0908c62dd2f25a46c1f5374942a497889aba1aa9b86e1121125a93718a4f446c9393f1f54112f131484df12d088a42214484b50634b48d9374942a4d5184494968b512d4c49f91b2a23644c53712537c8c913344bd030e5ea4a56ca49b727e938cb26e9da160c548c898899234942f46c89089b4cc990485114955b1252469d84851312f2643b1331314bc28a99a321368990a25a02393720d3b25a4bc49876518b712317a294b592f0dd1a22f51937c276464919be0c748d210c506f4846ea2625a768d932c31c9695d1be0d10688cb0d11623e98e4851916a6282d51925e2a52d1bea294915518a2ccd787707d18a2cc238770bd33d451a29294f15508524a01843b174409112143898e6283793228a65832cc52941f53716e2222752f062a4a4843987726e28c5b83b97a4bcb51450ae90a3445a91104187d0ec6588908521c4d98e628638872524eca30b54944c83e96e18e5283199e9aa263651b056c7d2924649e88e1754b4d112d5641a29885e1dc484494df53c4c53b0bd4fc8984bd2d4dc0a5344bfa5a63824a658b548444ca310a4f4242978b510a4fc3ba8a14531ca7a6e628d942c9f))))
(br 170
(br 72
(k 9 26 0x11319e3444fc2ae302c3a261accb9694bc9897a2ae6e9374949e8cb2463b42f4518b994511e55c0f4a34942f4a912f2465b897996544a6a1a25e5ac918950954946e90d2a26a84a54516a4fc10b1f442cb12ca19e44c89494978a2a525e9192220b3514a68978b55d46a95d4344dc2d52f3442a45a8a7a26464b90c71aaa88588b515216a4c8d114676a361c2444998d118e57d0d2caab9312d61574344a8a717e31ca592f494678928e14fca78ab92f32c2c4b710d0a714f23cada5e2dc344cb48c30225cdd4dc9494d12511e5345489710a32c88a3209795d4649b97a29e10e9da1a8d85142ae5152f4948c93d1a258cbd0a11375148c93d31c4bd5913b33c162448d117e9889d8b514e1252d52f1965c827ca511a33c23cb538425e5aa7e12f3444ed250bd38488a1a8585388da661dc988b2a4a4fc2dd0d13313632cdd12f2d4d54b44f4888d280ee89aba50853c2d061132219772a42854515b26653c9fa9606f2dca59812c65649705e8fa989aa1aa44c1aa25e308bc9521bc7d19e8591909a1642f49512f26e354b512e928494992c424a9794f26e24a549130b74f42f42d5251844b9720bd464e11ba90856d2f28a08505ed3751427a1ea62166979721d4508ed4449fa4653c2e45142ac5e92f4c5232ae5044f497a2227a6889e9aa5250b12f1ba868918932a22f4859590dd4bcb193f4ec17a6aa66276524a093104fa169793f266484769374944c4ad85ea8a4cc679631334ecb3a326f8d9)
(br 58
(k 9 27 0x428a30a932c9ba2623c918ae945464232494869522b2309aa12f48c53d6f0b11ba2045094129a51486a2632c494d51690aeace434a5a5e4a4919574d44bc918d51da8c96a054a264648898a344868678a922228cbd050a8a6a8ed0599a228a858929615343554909ba4a276aea822d29a92913b25e5151909b93e28469c9b99e8996a8d82ce6ea1a4642f50b11e2b26a85a95915960428a5395218448cdd1561f44f8a51622e47694210b2f45c85ca4646c29cd50fa3b51108516a3744bd0d3852d24a29c5989f27e2a44b94b42ca092914b4cc52d2d26a48c2166aa7a4dc17a978bf92515b2522d49e8f26a8b151446c6a946111314574438cf29a4f48587d0a12d4254bd355130b50612cc5493229e44c42cc52e42162652f19e708dd48413233c5e8cb222b3846c3e86112a32c88a5e204508a921c5389704ed0b23656c9ea5e29e5c8264b944cc71670519722a4658a5282264408a131c46ca712e9f848c498bd1024444696328a484205132e45482fc678da28c3c8a925428ca54dc32c4384dc4dc91aba494a527a0a548d0d06387d2c610acd96f19652a162e432c9e92a26e26e9187d14559cbd4bc2d4294c717a2543c9374fcd10a79252364445f8a9226918b53b470a2a24a145232344909591625e85ea761f44088d0bd25523137264162a29420a742cb512126e48cd51da0a993d4452d12f48c929ba6f8d9)
(k 10 25 0x2364549b8d925a4849f8628ae8859a24846ca6a4b43450d085444c708c93512d42c852664842f428a5e95b2da2a49913b294a28792c2444a6a6e2540ec344952b256cbd46d150951374f48895744c53c68a1a3647084c9ba0d15749a86f0688fa5a88d16729e51533133262464bd29a3749e98a9789b88a8d12423645a8c992d115115514628b526255c70a1644c44d3327e42a5e25c216448688791a744c909366381369d98e564b598324257c85a369284349895908931caba3602b26425ad603b2ce2ea260c249844c9b95746c5a8308b51028598a2423148da2224a7099e12f1ba3143b90a44c22616685a5e5a855d0b2664dc89a4209790aa289796a4842266292d33c4bd7726e1a285a360d10930a517a6884498a9b88146c5589ba165643b5130812263b468a9a18e44d251c21dd15046d2f2cc769132422c46e889068a2a62a2251848415d3448693f24d4f26217a96a164cc2249884b412a3e89306153d154dcd146c2364aa263641dce104b2226e96e13311b242978979332a4c525a0c528c2941f4c70438a1184c54dc1450fe68a6e56418e68a7a2de928438a114f344b3a4614d5049286f44d2f0852a51507d07d51440a1a22a7684946d3746c9960894948c90d085a4a688a79572164fccb0439a2558688ac921445371374cc454ed13613b2c49f92312a2d4999250b52acdd37c28a9285b89b042b0e4dd4512516d1319609296e548cb3544bc0ce518b71aa898898a58fa5749b90d1aa9296a10b226ae9112ea2baa894d13f1110a94953751425e5e8a9434142549aa18a76831c6a96e27e9d83450d29a544309b726e4c48c842a6a9789f93742c08a9d8534454bc9b84f8a896e2fd0b252a588c827cc717e62897a1a3b46aaba5aa360fa2224284694226e42ca79a2236494a78859a21243096221633c28d2f27e5c8978bd26e42ce11251c2444dd02f50b4bc9b826e9d93142c4a90d27e46452a4a4cc0b74dc4dd3b2f51b29e1526a8da2367684dd0b0e125e25e9da324a48d8c98d543424a9788da1a4646aaba14d46c8585ba6e3554b2d52d02f4b727e898cb25e44409296e9797a25e55c4b98a44c9e8cf42c2d425a574658c20ee5a945284254bd0b70da2f4a92626a88c9c2375210b9a5e13e2225ea7658c4fc4652f56410a2dd0d27aa780658d5a9e68a5e4f8b90a2911344514c1a82222a596d0d1294b70628a909f2d4a6a5e21c5c828cd12f53b17e8d85bab658ca99334dc6780d52f11b0308518d65e8b50d4b706f4ec2765e8ba11b2dc6711b23c12e4f85e96e5445290a25e26c6299e36e06b2dd414951314f22619e928a2a36294af85ea22344478cb18a0bd18c2d44eca323644c17a4848da9e514b70d132c61c8727c29c6dd134fd2f0bd2fd0b1c28a8d90355212e6216c586aaf658c999252324553f2d619e4d82e468a162164384394e59c9995310b5ac4da5e13e6593737c83)))
(br 177
(k 10 25 0x8985590d05ea7a55c8c90d42c21c4dc6283b454398b744c4549b4bc26e518aba5e33c6386395744c5b861c8a92d18e9791327685a4a14128a4f49b94b2764c452a5e3744cd2d1da25e276999a236442d1544404a96e8a9a225a588a924222a6282594f21a4550b1da364cb033887059a322a25aa764fc494cb3745e93129e2623450b21a4549989b37c43444c19e0bd2d4474fd0b1134652728a13f42c4fccf13e29cb3a2a2269993713303853b28c67a4e4dc978d922a1155ad130850a922a4b50d05b44c6c887126388d78dec785e8ee518cf1261461f88a86725a388a90775fc6ca4e5ac49d2f2ae2fd0b4944bca98cf12f1c227caba164dc89a4216b44c97893827c93a2a4b4d12622622e5251b204c52d4949e92f49cab84fa8a27a22a97a9e5e853cbd25e67a1612d49452d27374b70bd14a27cb58c719e1674eca289f22a518ada6613a979570ba25a4289785b13324e6798344c18a2be5fcab97a1466792f49d0b0ab97a24a898dd2665b8315134dd1110d2764bca791526e1154bd0b1da4cccb098a224a4509192ae52ca994f21608c9429687924a9f9130950658dd5046789b2165080eac2a8a374b510b19e21ca5a620b209b574a59723646f05c88d17abc85b95292a421522525343a83f10e5082792533cada662961bc65852ca91b292833c592d46b0dd2324c4888c994b0f22153d03ca4244450a8a0b56743893113a928d91f44cc2d54f434d508693125a4948ca7e16e9993713632cdf20c27a1469789782629396e96a165e810268a5a44d0d10b32c4b424e2b6b394b26e8c94527e979132666e8ed1270a32f46893112a28d2d19e03b90a939572965a94f28a0b94bd2142c9b897a7e13f2ad330dd216658b30850855a417e2c4a357442cb507094617a858979a2968898a9a4e31c768ce27e65a1a0b50a5a6237e969452de55c4b463a5e5ea160fa9f9372665b817e9d8c72964cd2d25e266898b707d42c28c428b72964fca29334dc1662f243a7624c338ab14b54c978b722693a323652509b8970ea214899ba21a44c8caba2a42744b49b9ba2a498a5e52c4bd4515d1134949686ea1a9386ea4217a019d2718e5ea5a5a52519e5144bd2142c1125e9da3651112f2e64dc6e89786593b4dc438ed13f0eeb58bd2524c45ba322168693337c12154cb704c5530f24a4b725a6586b2262a60b22545085f14e19c4b02e82c8fe658bd20c03b1326587d1bc6b4bc1ac33097a424341ad27266cd81588326c26c3c8b912f0bd52c5d03b1ac5b9260252cd89624c27266b38a58a0a6649d530ee4383584f54b196a993316e44d8b0b488754cb992d066bd84d87d07d14f26c4390d24c508b729632cbbab62422422dd3726216e9692918b06b5e44bd3109b29649a4a16e89ad612152ccd94f25e4cc939a312662cc79672f656c1dc2704105d2265c86b0f22543e8a126c1dc4b33c1e4a582d437a5a25a4294b4fcb984353f32c4fd7b0d60ba4989292754d0b35491)
(br 184
(br 79
(k 10 23 0x4ba66484444969231251969d945242ab90b2360992224b465aaeaf88da9e0974ec5191524256c2ac24a969194eca292155caf94f216cb846d2329e2468a94d2764cd770cb1112465351b59c6380a349498a2614f4552330618f44d4d2ee5ac226494d11424c44c4bd46caf88aa16638658ee25d3f08892912c929232b644c0bd4951b2169f96e23244c445250899233149690b31c3441610a13152329a494c70da42c3c8a91b2658858d92641b2344c744470a2a0c724a42859cc74544552311542c344cb46c13b46c6289331c8588a90b32c34431cc54445a94622a24aa28a29672b24f49689ea1668846c8c9a2484999112ee57c91a6223609532c5351b34498921162898d90bd282708dd2dd3700fa31d4f0ee21aab8a346c4997a4440bd1465650b494214519111428d9134dc454c533c18a2226e91b0ce3445aaae05f25a42ca7aae0a78a29a2aba1a8d815144c65aae9990b65c4451506761c8511b08d96a338c084ed1b55d2d30e2ae49521068a368a946266222ab82150d2ae8d854996bb85e8b38ce3749912125a30e21696865a4215d2e685a2a1194545e932cb8988990aea2a92a9e25a5191b12322629e4444c8cb46c98ace22a22a344b99331c2c38dd0e14b57f042a1a4f432d231c219662aee43816a9288d91b19cb53021fc4393d0a8a36859a22d618aa28a528c1f451a268a8d924210a16b14668a7623670a5a14f28a46c56d232268a8d932c4b4688688a2a3631515444112344344b3454548a12622c4908b51b2384258455451964ec70a4a4c89692537537026451a320a31f42a23e94113d284a5345152424c496826c9197a4b49089d49446cb1125025a529a229e56d1546c9290a28c2f28d996222236428cb44d0d10d17a85821416f44c8599628468aba0fd1514522620c9894622a8885cd3b13629e919214ccc514d216514a4850a6e264968c524a5a8d931c43492853d0d1450575453028aa6e29e4356d2b2524d123221a70a361a2918244a5232434cb14525a22a8699d1425650b0bd11b0bd3451511532c928b144c2f53111123248cb591327e56c659ba364b74bc12a2c8b30964cc5587105dd3d4eca796729255c869251572765152f09ea46989a23b44d8ae89da6225cb989f9364cc2dd11374df)
(k 10 26 0x8689e855a1a254df12f1312f5191314dc4f53f01ad0d2f52715225e17a8693f4b42622a51925a32c28a97823297a4e688974346f94a1722626f9620bd4342f4df1724dcb513d25a90826e92a7623298896a9217a654ba89d27628c92a5a264bb92349c989a253ca2829e3454525a4ec594c1a4a5e89685a97a2342f49d14f2dc2144ccbd51432a52aba9784296237d0d19e17a1192b25e969142234850ea2d42f49292349ca793128a5c84652d21a88a3628a2464a855cb94943a83452d1212324a82fd2d0c74ec574588ab95d242d386793731c4dd692ca938908b153d25029ec597949c08a9690a29e33d1b49404a2fa484a488a24e968994949fa6224648496a7aa284ed252ae6f97a0a32223445095d49c1a24bd252225744b8a7166968cb0d12a65b8bf12731c6fa1a04c8b749c5a48d90a1123455d15737d251294fc2f53709885e90a2cc31c8f49d4505f8b117223642a4aa688da3216e1272f42f4b74949f897a3205990a5e8bf0bd4bd3708d2e465a5a18e06f21425e5e96e938df13b5645f8929628696a8581428693727e5289d05053f0a2af297a4a14110b5f5451524649ea4e24a49d212a213f15d4bc505274949b967262a682162ac35a8a48d272625050d2f5130cd90e23c4988d849c49c950ec4b9332a68692526e5b8cf0bd13a4fd0b13216e16e9296a70848d190df4c44cc5aa4a2664bd0d13b02f531292ab892a662ba97a1a2a455d1911125d2d01295d2ae929234dc44497a962f64dd1309726637d450989be1be928aba461969b9771254cd3f3742364289894527e49d231462649e92925a48449c499230ab55c214498b393f2b6574b6a4610e949312b28da3237c1f4b488925a2968c93d44446d133b45ac999373060b74ccc195729e56cb391b0a68ab27a44521266d185b8ab2ae4ccc191b44c630b72363b92716724c53c8d89324ec788711b2624f4ab94b0b3896998184aca6655821a4e16e46c775dc346c58770ae91b1643586e87d44d790770fa2928d94259c5649e94d0a1444b289ea529899e14f28a4c4a693d1212364a85593127aacad644d3f127127096a6e49d5968c1ad8f26226e8989384e12163d5711b0debd84c56b0934dd4f14f12713d4c45a90d25ad1a9625a4dc9890d06312a5ed4b0ec4dc2d52d4fd0b10d086a4e2964352d57442c93a62226c79670d624e1ac4fc86aba99a5e145484504a59454f45295925e5b45b5272923744a45aa1a1ba4351112f1371314cd2127e22227e4bcad8c2938c5a8a0dd484a0af224eb292927a92aa66a8d9))
(k 9 26 0x6592f24a26c9e897a2224a52d3713746443448cd105ba1624a4bc4d97a2466f89a92332d15242097a6e8a85dcbd27e37d0d12e8d88d8ab2ae768d953c4b497ace125132858a796a29eac8a322237c7688d94b34446c9b1b2598a790b1961232364848688aa4aa79674bc545111466285184b90a3444c92129e31c678cb27e45431c0c73458717a19ccb8a34546c8b50a6a5e54461d3d26a9b81962d4c73446ca5a1dc1024852f25a6795712f4fd0b0974cc31453d412be594315492ce5645096d11515112f4ccc54349a9210b34b418a6789949417a929350bd434b11570a31154bd370ee17a6388a9325a8d910d22a088a5a2f5372924352f24a55c3b8973451b0b307d464df0929be1a28a90d48d3b1252662669782be658a595b4444bc5595d2f656d250a5a5ebb92125a4389727e1962c4df0dd2dcab83446fa2a2ccbda6e10a27a6fa761154dc9b48c1a24ecdf4641a24cc5a8a327e628314518532662645a5a50a32d45097918f222be8c28f21232745aada979a25246ca6e33c9fa2a0628659a22f52f4dc58975242a795b0c998e4b4a593b0638871112f4b68d14bd771461dc4b92316133c48cb3a7e0659a21b9231dae38978cf53d0d0c71469286793f55c4cc678224cf3145a8d12468c8df46d4509906384356710e4f52f1ba8882d4908ab69c43855aae92a6642c10e9794606298e998dd32c31c1466282d50b34417a4c93697831887021c890a52842998e1bcc512e254cb45417a2a53f0aba7e6894f2be21a0afa6a688871150632be21c41a6a6284ecc743485014c835aca34bc26e4289724a01b314a333c18a42817c4190a638770ce4d85e8688fa284769320c74bc0fe59d2f13b4dcc52be65a3629a4cc528a91621065a95f24226e5e96e8981753448ca5a16a5b890a4a10e858dd02952d24a10aae96e15c43896a8a2cc8da1a0ce374994bc9f820d0d33ce1)))))))))
(br 112
(br 134
(k 10 25 0x14f28a048a3a2aa2f45998218234860ad25745dd5711d274514a10aaa525496e9793f27612f0832dcc1155514598a90ea27e9589f33c14a08f0894bca112b594215490d224c3b8dd2dc2dcd15146a85b825e45ca514657cb891d2dd452f41452f4b710225c929661495142dd9d29a494bf0b72c428c53c2848ba3a1425745da5e176a888f02aa8a2949115729a9596e4e84191717e57c8593b24a58c978b12ba2565982f4a2a5e29c5f87724a16e8b97654857417aafa5619c5348312b5dca496e4a42dd2f2164ec23c24452abe4fc9795d29c20c539760910d2b892e14e1dc3dac603b92a53c408b11192744b96e17a4784e89721445c9327616e2c44994e16646a3a28a0934ac33849a3a4a86910b2945d97e60a4e07f07f2dc2945b92b0ea5f8dd45c29c850bf28c8594b26623c4ad3f09d9462dd4314317606d2fd2b14358d2705898227c5f99e1820d62dc16c2685d574a506b614ba82151714e0a52144e84297a5b93e0bf2345e8ce08f0a32fc9110a3a859a6a15d1221acc48cf5c427cbd20c2dc0ea5e85b94a5482684197a234c11ba13e0c0b4a5645f10e374b719e42aaa18213321c2f98f36610614e31a4e17a2791713e0e214a508c109d214214872aa16c6e84789f10e4ccbd53cb70539825f97697824cb112b10623ca50bf28c23c7504897e3e88b93e1222243a85d2b221c5186115253827c588a345c8509333c294589ba097b1a2e64894a1271baa49312b245cb105988717e2692b0d224c890a52563e8588892ca4c4852dc27c5f84496e17e27c5b922304bd4952d03364aaa250ca5a565152714567c3f94f17e0a2abe939332824884744194f2965252763c5bcbb25a27cb712724cc196b16f2f22ee4742f8c789e23a2f4b313e2b62545257953c5e52b2dc17a14a514bc95b106179244635c45d96e09118c8f0ad8f618c5d96693a5e4fc05ea5abf8979664f8971821aa49c244a52dc18212252ae22f45497e15716e5885ba5e14f2dc4f88321c608bf2ec49c0b64998227433871179214438a193128a12ab392f2dd2b05baea2f29784f96225c2926097e8ea2e16516224c96a560b728a50838a564e89f17e162474c133d1b)
(br 106
(k 6 16 0x133554bd494a893d26a4c49b90612f4cc750a3a4a9493f0bd2448591709293529621c5154f14525c9f8b751d1b12558c16eb890b12637527)
(br 110
(k 6 18 0x1624f5254b421c8515758c21d2d12d2c43c87f16a274b719e2cd3927e8b851d3d09949c8f12d13e2649892927e2152f0b51227454716221cab9271720772443a96625c3fa5a5a4a8892a8a52c49d2927e51933)
(br 94
(k 9 22 0xb11121f44a49514234498a360a124a5651b58453d211254bc4853f2aa10a1a297817cb19a2519190978979624285891928c90a4a9682144aa364bc9f8a32425554312d25e9e8b5847a4e59caf9412b255ca988d84f85d16a21d2d02fa32428688b9252ba86092a29e475452629788c95912d0632d42545aa3215249ca54bc52d650c150413e97a8a4bc47a3a644af89f29e594ac9674ac47537262a395508f0a9a3a979551195144bd5f13e24e5154f0a4a3653c951512964b52b14f4dd4d0978bb2942749528a27ca5a7a02baaaa3a4b51928a23243a5e23aa79372be9982551d2aa908438b31825b44a848a4e0954bd212d60930a5236318a316613c3ba4e12d4713d25e8e8a594557c61c9f26e58d250a49550a153c4bd6112f5151d12f5bcaf95704ac979462d4a292149c49a4a2864f851ca189396f53c90a3a24a958bb04b24a4fa3605da36484ac93d53c1bcc689389d2141bcbb4bc4f4c112f49422420ca327d2d45cb71271254bc5a8a392d13d4bc1bc0de488b95145a89f15222e4ed21494a312d16a25a8b837a428e85a85aa3212f12f45c929224ac54a5a22e4f845ca6a8a4b445cb547423a979432ee4aca5927484b7047492919244c192b2dc49849c1b0b524c1dc54896a384b48727cb58a38b0a561221225b85b96a1ccb58b0a8e8e8488d2a8e51a2e24e9fa3625a294b589583a93b09624e4396351cc39170f69292142cbf)
(k 10 20 0x499720932923281e90a23cb70a58a299e5b88f2842565b82849696ea2a5e09e2e43ea4e3440a349cb71854bd191191d44f82152f29c1fc518b111b5944c4969271a2ba868896a5e1828ca8a1652e52145c57417e958b34b417e95a1657c4642cc4f85b8b10b349c2dc8946420d8d4b52f0bf1669c812223cbf14696a7e4dc28e2fc59a4e27c9fa361260b149c9790a24e24e5f8a73041274bcb709f16e4389797210a172588f61628d8418890ea2c44d89328c2c4519660ab94e4fcb10fe25cc104889330451c2d8972dc24ca32fd2d07d0bb1822c45d4bf4b41fc16442848962968aaabec1a728b94a12f14907aa48912dc524a111e2924b89f46c3045b9755b4688a2a324cc46d2147449cbf2aa4a8979191272dc9c8a126e33c99841849a8a2a49c81828c88b8ca20c439192dc5b2444589b12e22e4f8244bf24c1222d89b106164a309f17e47a5a18214e2565fa4e4e50b0a74cca50bf0bf13e2651724233c8d4f407f2844dc67d2f12cb704f26c518a392e23c4f8a396653c9385097625e5385494a2fd35033d332768c82fc8ca4e27655ca4a2e63416e5951725e25e07d51cbf16e17e8c8bb49d5d095a4e24e5b89f25e4dd4b05f87549c9793707545c94a8a24e5742da90a2e9f84784ac9313f25e8b8b729c4690a05ba4e0b9abe8b93f2fc678fa5253916524e99a4a0670734fc51a8e10abb96716e0e6978ab8be26c2842dc2dd47176a6851c9cab6ae89d49c9b827d170952dc3165babe534478565652ae19e5ba8e33e9b81f55f49c45c11ea3b3e2dc0fa3b89f9261ec8ba4e5fa4a8d829c29649d3b08f2dcbf2a62aa24e5ba5e1462dc9f05f89f9822c53b08f28e9787b0be2dccf4649b89b89b84a4b75244bcd1172a79471b31cc1662a4608a117212c5ba8e1669797e2ce2fd2731626d1b04bca733c4992114928c2c4678a3126928770fe28e0a511c2b98219c3b89394605a164a709159cbf12f2ce4fa1613608c93e5184289f176978bf4942fc214a71a29c827c9b8f6172284a346c4944299e12f0cf1554bd2510253848a422e429c93166126518c6830927464468518752e4bf3041f458849c834bc4bd1913a11920d21058c592444f97e085524a12dd174b4126938a794b1492de4b52f28e494c597708f0a14bc92a4e1261dc9297e5b816e63ca125ea79470ee62c3987d0baaca9283197216e25e50aee67850c08f5352b34663c50d752dc24c47a4a11e2f8c7a762b69785b8f69389f0b74cc4cc4cc9da5e67a3217e1a25b834a9c96e0bf2fe5ba861732dd6f2c614e9d85ba8e24c2e468a9e9385b8fe28e6789793e14913e978a39425944998309f1dc2dc93893306284bb89b28c5944f868a5aba85c925037252a48bb2fc1e45892f33d1b16b16e2624995548517474b5)))))
(br 92
(br 137
(br 114
(k 0 0 0x0)
(br 138
(k 9 23 0x9e2565ac2423e8bd06b0a114a29a46cbd1f432c5e8a225825410aa697a9587720c2d6a798324632c671fc274c91550bc85e8d62ca4a8cb12c7d2ce13c5490b5352b23a3253f12b19228c14eaf89e9396e0770bd292958c92dc8d8bb2463782564a8ce895b1e5e80a32f49fb1e418235540de4e88532426aa78ce15563d1d07f11a2363684a83f89625252a3a0bc648a932cb70c95cd2f06496e14616e2f6b589e1063f87b07f21d3713748c4fd0b25c9d89589929a46cbd848c3d93225c16418c458fa4399626e46865a921dc1dc8593b2364bd3f043a5e03990e1fd2f2941828ea362eea682953723423a4c94d2d44e9420c61420fa284cb12c1964bc3053f2851d1065b84bca149c53450841a364941852f0ee1d42380965b9374ac978fa041a7e5b897a6eb184accb1644ad2709b9425551d2f4bf02bab0a466591b24a2dc5dc31e9f89fa3656c6596e2464398302849097a3fad62369da3a49c2d229e43a3a09b29410e2fca5151314294a31368e99660418252ae610e50850828432d23322475b323254432d41554bd0ce1551465e90617a1966755513a19cc096e9784fcb708708728c5e85194297892a466485e8928979465344bc9914d4fc5baaa8598e10a12e2745e8bf4ac26c7b0a2ac253c389513422c2aca3a12e9383a89a8959024c89aa3a2f52f02f52b1bcac8854944bc4948517ab18184a11332146392516a29cc9006d4ac8e8c9534a153c5481b01851d11d0959210c22544b17ea693212b53c831fc49c731525e820cbd25659525019c36a9a23a999421c4408c924a23485042853a3a07f29ea6a565093a23613a142648670a7214deb021cc8ea5e5b857cc889d16a5f52b12b1d48c9410b55cc29d3d08104b4ac9a8268ce0b54ac750832dd491450b75245255947429e2d44684b98a4dca1102aa85a86291a1364a89d26a4753b304cf)
(k 10 23 0x18a44418ccf03a8979066289105295121c25cb14744bcc905333cc714e0279964451d27a4d4a596e4284292a142087244a792f06333c850458de575470b752c29c4f04390a5d9aaa282ba5b94f13d4bc852962225349899e1960c71bc9b95f0852769790e2ac13453432d2f18e3548515f52cb70445192aa15521d6f25e57c8545c31c284b733d4504bd1d214612f4444dd0c51764d42ca5ba3a4bc4444bc678b749425ebc9373162dc98a3a25e628bb11d45d5d0c518f2ca4951d15d45d690af99e53c5749293b4749e93518a18e22e3f88e8c533d110b70bb4442ed1d4bd450444ab92f574831226e93a01364397a638671562ed2f0911064acb712e4fc538aa9111aa4d8a70fa25c5583b96e4884891a19c9a89509b12e6289d2566785b9ba5486e84c4a399e928558cf35429c7706f31c4bccb2d41064747f0438319326284bd1d1fcc707f2dc23a0d662a5e9285396a16116ab989aa7644462d3d11a2764a9490b54941ec4441ec97296418a7a561d451c438ce0d261cab314cf0488439763f8ae96333ca39aa60825e4c8a7524648ab19e06793a4f4ae8ae9454c41a46b5243e8a489798e2ca5b85a94e149295310fa1471925287b1562ed5716533c4a90a0a74bc5f85f98288a4a0f633ca10a3067b164c431c418bf16e4e8ab49414642d2f0978c931c324b717e2a43a85b92253d250449222a452cad98b51d110b74ad4515725ea897a0751bc1454449d1523045092e55c14142ca28ea26d2f0609362ac338444ab12518233a5610e51d2f055a226499e628a2867aba22cb186496a19e608439766aa4e09596e31c10a31c13ca92dcbd2d614f31d3b02fd4512a31c911622741225493627e9899e928658c71424ec33ca70c117e9286309297e2ec978f65a833c28c294c10fe2344c8b51d433c9b0c61824198e1ec4b8a792513664842a562ecc505189992514f17f2aaaea5e25e9d8bf15d52c8727e638978f60244bf51432663a5e18e6090e2d5370bf25c294638b129c5144dc85063af20ca9b92f1a54444bd3115132426a3e897a8a063574a72849d09113725e4c45093a4682c5372540ae8a72152f5142f24ea6e17a5f8612944dc26eaaa9213a889825b817a42a8a0fa6081849297a0b24ccc126c4a82844c9824b84397e2dc5389f85089d89a8fa2842e8710610fa3d85846132242aba25e8889a864a225ccba9455457914b097326bc83ea4ae08a792f26e6441f5856bc3048887b12526cc509117b184a589d9492caa89254c49d03b9422fc468950a72744c87b2d4cf4742924c49113128e20ca90cf304bf8c916a2ecd546c04ca4a5f8c70cf46d3b0a696e2d46086385a97e30498a768e89d8ab55c22e5f87f21617e9a8ab32c2853d1371792fd1111b0b096ea7846c4e9325f8a309daba8888da7e3268b8aa81bc7351c1222a45589d0fe5b92b192ab8514711d44a8106548ab296aa89d117444938a792aa68594245112fca30474731452444196e254939329e80f428cbf47428a28a52c9ba7a5f92206f2443f83f8aa638c932c10e6393f0fe2ac0994c4bf0a097e53c9145c28c20cbf1d44c4cf0d289b2162c43e8a91843682a4bf09f8c24c92222e518174a31d455aaa17e1f52b192132282488a913a0d69580c751c8367c45d6b09107b2a49599eaa8c92dd252f444417a3f93b2166394724e1bc45d3f11b09d1064b93d0c131c266a389ba2e0834f46493a4751104ba364d44391113421c608b614d4ac6491d11a5582754113b16d250928f6264bd33c2ac648558c719218ea393753c4dc7f32cc501dd6324e2a42796e2c65392305e9220a124565163142888509566783384d89e22c37842d4f0b24c4a72aea385083f96e16e55c834fc244a799210e5d9aa37521)))
(br 139
(br 114
(k 0 0 0x0)
(br 144
(k 10 27 0x5744c8c125e50cca9934dca284c8a30b712e1ac9511a5744092f4dcb4865ae61829da3a0cb474672224944943e8cf11a5543689296e19e2dd1d20c0165112761fc36a865f8972aa32c992ec2dc4945092a64a2a236988515371769691915d27650cb28544aa87a8e892a4e23aa288e8cb0cb2ec4192545420c5541748d8c124c264b34944dca11652628e99e0cb24e8e94624a3052d049875112234859151424c8a184ca6e8e8498f64b4c713b2ae4b4ab0554ab2ae4b42ad252326085d2622ba8d88d29c25a494a30fe46c639925a89d85845192a27632c559822dd1524a594ab91125a9e82f91d048aba1cc9e8aea3a49c555151bc4744a8488aa4558d02554f1154bd1d58406f264b18e606b2647f126137454950b1aba5192718d03725e1f430ac224a444988be5490609885ba7aa68a312a584ac9115549384a8488a31322c49396151d450cfaf2594132588152aa95d46c9d90649c5853f1551bca1a8e928bc9192ca46c58961067cb0a3628cc58f6aa8aa8a39469e8ea10b20c519432465651503080dd25574939151bc24a8a84e932b09771621d56305ba62554a28aa9654dc9e85ba2a49d1d2fc25a0dcb58a1931041a5ab590b14f62d6314724e5953f4944953d02fd4720cd08a094724e48c51d191424882dc734b451c518b713250c9d5140c23162f241952928550a996b2c692aba2ee574a7a7aaa8aa96547426e2baaaa3a44492875454c705d14d2aa2ba8a96e5842752505596e4f51112532cc909b9474449e85ac9d9222aa30257446898a4e488aa8ce4549914706d554968ea92826c5992d0ceaa94313b26498a362ba2364c95522a8e83988311558c2a4b18b312a2747b07b0a94944a92249c20c9ea1613146d1d2dc46c599926797a01d49924ea78de061494938a922a9781329baba49d1d11b09953c454216aaa4a97822a4bd551851d2f423613a2aa92a5e474bd13c3041062c48e87e2ac24cc906092637a7e0bb4ec4184d9920369921764c8de48c9b81b4ab13d4f32c8892e0a3324324ab13f24a5e91125e2f8309152223041ec265111261925592e0c24552f05ea3a324871fc0c158c8328609e182282929062229794312546d3714719c09e2642a4c11d42d4609061152f49ea22aa820c938753045e97125e8c82849d9434dc46cbd4746499e6284fc5b90621c50c5e5252444dca985995250ccf0a10bd114ab89b8c9a8ab182299627a6485ac58d4731abc93d19248d2d1631922fa9e2f22f23f93f09732ca183f8ee444bb0c90bb58d770bd14f4b4aea5e13f0de5384185e8b9a9e2788751c488488fe2e60914b53f5c458d2f12504f4fc65976142314c904f12267a626a8dd)
(br 138
(br 149
(k 9 17 0x111182284872b228a5a42661b51124a304870a292f0fe2ec871328d94a2d419c20460853c6f32c9512626409959d1b159236888a191b13260867060ab24a8428bf98219c88a7a0b3892a79964392e10e1662765dccb16a2ceaa8de16aaf85f27a4bca30a1a661671591611b49513d4f17f2ca14563c63c8553c969112da474a510252885102308a483e90a48c9506312a4e8b1b4623a3241756414a48cc888921c584408950b35242559153c2d1fc17a428a78d12f59146d4f5858f5a428a438a76ac0b8a799629e1682f56914f58ca2871182c69114bc09513a44927564979461114bcc58429452462928e8fe49d3d01fca50292222594a4286d18225c4690e0732c210ab390e2cc9d020d59295910ac85997a3f83face1dc0fc609911a2968cb07d1b49516f07d32c399274f4518de5b82846b17b142544852ca5855907f2ce60824d1b0ce5a8a69611552d28db3e2c29285b9321424dc2d53b4bc950508498b7304368ac96a1829792a2f4214978c124e2f51b0e2c89110609115ed3d33c4f48e9262346049d11b2fa594772464c9250830812642464c85aaaa498a33049687112d1430de4a8a12dc1322d20daa28b72b21b92a13c4b9960fe2dd110a32362dc284cb1491424ec1544b99646cc1099204182508990c132c328e20cb305250a124a96849d2d444a512f0616e420c65822c6113a4c8a95846054506113232c218592842ee659460551fd112f4bf)
(k 10 24 0x2f418e2fd2f29a19c5d97732c555910e627e8596d0282c390b4bcb59112a25ed554eca78bf85143da224ccb393f2ec2eccb0bb4eca7860ad619c5ba460751761765f8b719e0ea5e96d4444cc9da5e9683f891abe33cb68bda5a4fcac94f0a30e632288a5e13f48c3452d10e4bc88996648648b72c253c91a4e1a21731515accb54c5353b0b4996204ac8c8ae66f4af87329e54d2f0cb25eb0a3a12f33c25e6389912a3587713b16146c458bd222099304cb2fc2fc23663a7651846c528cb31c29485146254608ab21c294a707b0a521c196358de10204c91b63c65ac23d8870c11bc3b846a2210e4e97e17e1333049794a182278b529c13c4b9565d84bc254cf0c74f55514629c4b8ce2dc087215590974f42545596e10a1bc88a660fe46ca305b92a21d2706b1362ac9d8cb4bc10e4e8a516e5384a99e6484b8b193b2662052f1614f4ac8bf0b1ac24f46757b2842dcb0abe32238827a4bccb09725449965292aa85b8aa94a3089d1552f4d1097ac65ac9e92919d584af8b70cb31eac85ec9faaab2982026cc74bcce897266658608bf4ec63d5f09d98257d4961c08732d511822b2584bc942142afafa0950951965a82d4a5304bf2b22769e81c4a51922ac9713f57c2fd4f13f0a728d2f10e14e9984fc9492f3046486b27a1b44c99e27a2fe9faf6b9a3aa185189689d97a978a521c608a111b254458b5102276bb88891a5f82225ea924982fd3d0ee5344689d92a1cc4d93204c94a9d8d110eb68ab05f96a0e64a99e1823425fac613b304a70b099e29c14e9d89da360954ec5b99e9785e8a294a25e5b94632208d4ed672be2765357717b67c9f9532c65f819697a764445b833d3b5ac9993f4f483057d1b0bf2c2418a68bf2a2d689d96117b46c9196367cc189d88da5a2f42f48319697aaaa785b8514146418b54ecc74bc5389719c22251851a3629c67828cc7027a768d96315621c2d4a74bc10a5e96e12e25e5b92a0bda761ac99a2222239867a9a48d3d021c5b8cf214314714bd4f05589753ccb32458432c9da7a2dc1fd4305b9420a527654c5b92d5249f9292c66089d29a5f84b808167c6d284c882f93b304bf06097e6b45b8a13223248746c2ee17c3f96327621c9e9462dcd114d1a22e6658215790a116ac88b4a8a8d8a690226432d891a11a2948c114505b97ab58b9996b0a5e8ea6e0bd04392f295813062fc54a222345a89505fac2282ac8c20fa12a4683e94a608369a215515c514b707f13b33ca7ab231c538ac90e0fa1262d45289b97a2c256541222aa8aab3a5f85e47d38226c2829d89d97317eb189db36126a78b99960d9a829da7eaa89d8b9a9e67ca292742c2d49f82945eaaa2d5630b51f57f02799e62a5e4193d04ea7a2d45384e8bf1964384b8c105497e888438fe1821a4a716a52860885254276538224a74452f04b90a559760bd18a9788713a0c22dc4ea8268428a28cb6a229e8950a327a2dc410a227a2942826397a3884a84b93a10a1e8a716e2f4d132525))
(br 150
(k 10 24 0x1450da37824a9e2b23f8bc87111915520c5d90a9789e83689d4448d8ba0851b4b104293a03d8d649c2eae20fa88a7a04e892165452d21841764286f1b4b11371628d85d9824b895064a7a6584f4590fa4c427a9f87f10e418b128c42c214448a958c8d8ac9114ac4bc69020cb11b4cb2dc28212b1f4c11550c68883597621888831982378ac86d4c420c4e8550c225c444bb1265897e2221521924e965182ac813cc16b453c8c9470fa1924e96209d1d4aa8c1164368b88c90853445b941182192888cb0c91623ea7a2c64ec214c927a10a5550b4bcc70675552329795108513728a978da26e6088d97923258d490c14ac60c2aaac90a9889884c51b3065f85e51b2ca5b429531232ac858839ae23448ca5e4e81b41b5372565f9332b21845643058346c53c2c4a7ab24289b8c12326389fa5e65a3a19e0de2aa2788c96708d294575552fc4aca11662aa5598217e358059554931426092a1824bc558ce1022244e84997e2a43b8ab28c2941d4a326c0fe8d9670cf0678ab216278b312a494c12362ed2f0ee28c6490a2764dc24c5d32c2942a51b23214a928c912f32c9898e5a85081b83a922285110de2744948d89793b1842ca92a4e0865482f883444a30928f6184b10162aaaba5149115528cc9838a3a041962488e6043554a90399521bc30a566582187f1562224e89509292b2745584e94a2546f1551b92549292213d2744744e889294488612aa0592444f5272824ab1a27e1555649f8c21291bc910a514d1bcacaa22b2c8848b060de4a837a7a27a192474610612a2aaa5e07f18429256d886f0a321cb5891112234658930a35349792513d25e21ca534402e8fe988359a2518890a324428c931c51063442c94a3e8a8852a7a4bc4489d4448503590a10a2225f92510c2ac8c9454aca92dc2b230228d2f1252dca7af253455c565254c4528494a314a53c508ea62c26e464833164c51103a90a2a41bc2c4ab951624cb0a32dc2451b03a9525086049da6ea68c4858a9a988a993716b58c4f448a624ec575194442924884ed2f28abc90b2ca4c5255541535fc6f0cb2fc5354f29246c17ea2a6e0ac97ea293d4943029285fa2255c33a321a54705bc98a7a4ed1129a53c9f89296e1468d8215111461425ba5e648b78488b121493897a328e98e25e12a214b70854aca08488599414bd250a159c988ac9512824c53d01b8ba24c598b74442dc8d8a12fc26c5f82449b46c459626797a27a0971ec21c5893a2ce3684893d55427a9d94726658c854444954d1552dc2dcbf23a6e851c13c6597b12a5d97306d32421c6716ea796b1222d48593304a9922acb584da8e42c58d331bc9195709890e2c606121cbb2faa78ab1454ccb590b2463f8cf0be85f17485848992176278870b753d3d053c4c55721caf9732d633d672462c64a91b60c1ab53c53ca1216b18cfb06324b99334bcd5)
(k 10 23 0x28a4ac5149584bc5fa8a1b8a2a7e3442fa2fc4a8a7a7a60860946634638a385d91117a4e85da7617e53d2b0bb2a42ec890a1a222147509d08d4f4c151413157c8514e6494a9285b86484196928a428639464d93a276548a3982136d585cd3b2443586791617a2c29eb162ac4645f96906e5da4aae8a295d27a2224acbf5343255109798e1464f46792b17660827a678bb27e8c88729e192af888a464bc63a8a1431824b8c7544c512b0ab0b7867a16428bb4bc3b8a197e18e2164acbf26429ca3494b50a3048aa61454bc518bf2b22ba2ccac963316b493a0638c2b08912d5252a24f49582d52509b2764aca328aa18529730aca8a9596e2ba28c528c19591252fcb50a51432d57d0a3664544c70bf4ac4ac5255d57c24a50cbf2b253c50d3d1655f49592f51414a9d85fb1627a9585b8b9ac2508c2a5e2cd693051d16504e8bf5752527a4745b8b53741926654509d544309691592ba4fc6492719e4c42ba09d444444c121c4a92e2c41322f6648a5444658af9824ad3d25ea28a398e6286893f2ca254309221591434f49892925ea2aaa10a222514c553408c95f2e2d28bb5954325e1272f49daa213a2a297ad216e21c2a2d292e658b285cd6b25e2649d2761b4554cb574544978c20db92e14aac89532c538b719e2745845a421ca14f4a895d09f99651aca1969784bc5a56f19e9ea766084f4a292f2149389d09d1912155d0a13049147431c17a6398a17a4e88d1562544b8a71552dc25c4acb7294a90a311d31cb50a90870fe33c2ed3d514a692f16a6a89e9ba998a0857d5921617e1fc67b06a28518bf5745645f9552c414727457545564146ce9552ba6080852755d17e554b6ab232cb1020c852c4554a30c12fc2a4b48ea14664b06528555590c18490fe28cb38c12da0bea692e25697817cb114621c978da19e2b24393a19e5484e8aa931286c198ea298a026252a8a264bf0cf60c648254cf5a4214a74946396712b4bcb50cf10e09b942609551761829297e16a25ca309b982978b117a0b74bc2742852f1845643697e16a428b2833cbf2d45e9222922d4b28acae2af833cbf6441855516117e2de97ad214a4bc5b89b97e5642345a8bf494c1063a4a654678bf17159497962ae85655515d0c7184b5162234564c5052a5e428b29222f5991550644c155543052a863149d12f193256274b495f1765f96a2ca314aa82eca697e33cb54c55114316124ec18215650c1a92694304aeaca32d5915d2f213a4b97e9b819e53cb11994dc851a20a528cc11220b52ec9b97e162aeaaa24a0588e657c65a4a2f4b28b560c595595a429e32ca39872ca50cbf0bfab29ba56027579524bfad261c65864d794dd2f5151d14528e28e379313551b)))))
(br 133
(br 100
(k 7 15 0x5e9450d124a9385eaa225a5384952d25c0c69e8751254b45ea4224a4e86a94a3141aa25e9294f49c399212d428c1a2494bd0928e628d2f0a25b8a78ab13a3f89392e8a84852f09e8a7044a765149394697a2a0d10d14dd1514e4c51b12713a0de96a5a13d2f0fe4286106b4542151b05924e5194a13a90a4a13a5b85287b2d4c70bd09549446cc50bd12e888a7050a2a2226293a10a5a8888bd1c4cf)
(br 149
(k 9 17 0x11125a3057908aaf249d250cb24aa7893a8e5ac49c12557d27294a712522290829e5f8774553f0254cb45455d271224b89389ea4217a122a79592aa4852518914f12d4fc14eb393d4dc5655509929e50906275152dc604b710e28c2c83e98933e6595916633e50829e4c92521d3b04e97e53852a228aa5e04ca2a127294c127e4844952d2fc5596a31416e24a9697a18249d2126a13210e6098a25a485111254bc4dc4841f96b304888a78a74bc24eb282aa5e89d6d44ba9e5ba2a678388a107121caa82b8870854b42f8c396e98828d3b129276234850872ac0ecbd05aa621689d8055310a24c97d2c491098a5e2624193b13b57cabac60bd01a962438855542f55f05549a942214b717e32c2dcbd14a2624555f20d4f09eb1227e3599f09eaaa59c35aae0a121c0d65e8cb2fc3985346d0c653a8e1212844d52f17e17a439491490992dc6b0b71a42929799f21465a9e1420e658851c7d142518cb0872f43ba7616f4bc59d3f015d9f16764c53a5a0e6b5896ade53d4713f2c65455f0519964fc5b9632425158705895f29c65a469889629e62c4389792355ca491112f12f26ab49212cec084c8bd16eb188aabe0e2968a789093d2224c8a297a62d55091a5a17e5e85199606d2854f096a8ab18c092d222c595f2c42c427aa285293d59d2d26a2d4a792f048962aa9630cb1552145a94905fa8e96aa24841625ea7e9883b8a70a721c2c42e92e12e46843859c8757c2f843a5a1424b86f0a115ca505190e658a38772f53b164df)
(k 10 27 0x15912d16d514cb98719e25a438a74949e84ed251ba2d4409494dca793f09ba8a4b4908969252d48ca3613d2fc9089b91109b9112949298e0529026397363d3b2de1374ed5f13d4fc5ac8899e58c31d590bf196a782948506d2fc5194e8a85045986aaf21f52d30e3446583052d0474bcc397e0a507d4ec2a4498b313231452a8a9298e17ea789282d45e97e524c729e3551b031ca54942951b0994844bd191aa37863a7e12f29427e96854981484d509694a5f94ea382fc3044289511abc98b1ba2cc31c4698a09924c5196a92857c5aa4a24a5f93f29c29d4f49c17a26e5f921494494dd0dd4fc6285f96a24a17e5ea3627e12f5dd3712f27e25e9b89ba36a783d8a310a32ca791b27e9d85294e8a82d93d22249410ea7a966f84e8548971165ac68a5a53c9f8c128a10e9091b06f2dc9b89fa5e12712f12f49d7516e28c3697a5acaa8971822f61bc2f52709d264a527e24e8d97e24e1dcb509795327e9389f94f354294bf29c1ba9095109d51496896b624fc514ab89892d6c53d1114d43745bafa52428c4e8a70872945aa4a14e2dc9fa5e6fa8e13d1ba5493109ea4e15225c5f94b16e4bd250bd33c214d512f24e25c678bf152538939a296825e2fca5494c118a24a24e264bf1aa514b50dd26225a939352aa314354b51a55153f0724d51c92f4a92760dd2f4bf0bf0d52dc4b9652e64449d8870d565c94a960a73544b8e60974f49899e19e4946e89693104f534949aac08678b71ba29c4a53d49d2112d0bf13f2dc4b45a93f29d2f13f52c4f53b0cf52429e4c822d2f4945189e86b14a5ba4e17e8ca2a25e296949572a656cb094927e53c9a95514f27e55496a622ae9289884397a2dd4713d29e8a9beb19061254c45b96725a55c4f4968dd4bc4954f0df4fc2f44945b88514e3452d2a2305270a2a7a46417a1b96b2e625c2c9314945cc9548417e29c63a4a464b516b19e0a2a9ea59211674bc9d85152f444df0afa464bd3d1591454853f09e9be55c3a925374948928458d11ba97a5a0cf4b46f96a17a37c9f92d46c4b492a3202c9ba2de9895929e5142dd4b494a88951252d49493d27e9baaa2424c49292927e13f29c92a5a29e5341f52525a939aa1320ea12531c2dd2d29e4fc3b85e5e91b14e0bd24e9e89d03a97a96831d2d1ba49c60a4a2544951b2fc37851428a98aaa5951127648421465a4a2625094912509508e5f97a6f8908a7043a9a2546f1be6a8928df18e2cc5386b12a5aa8e24a12f18c8d67c4bccf51428a4a24a94894ac62ae32894a9625248d3d2a212f51c9d81f49d2ea14725e3e95913a5d4b1a7a98a2207d1152102c8655143e892a7a24a978a1254df07315233ca598e4649b83d89289298e3444aa5e28c344b749c24c538950992fc6f9372320d65596a1961964c4a49be49c9b91916a9f8938df09097aa79490cf2d42d5372524448ca3617e2dc17a17a5498e9282fd252c45585886896e4a81bc8518224a5b99e24a1845a8d12744b86794e96814606c4ea5a2d454a4a232a8898a964fcdd12127a29e5380ba90a5a27a4b48d16a988538df1164fc21c7f1ba50821d311169784853d14d46c968df59c2849516d27a12a929111f4d55c491)))
(br 141
(k 10 25 0x1fc4a8df26e49c3789096e12ac68c717e1312426490e12a498244949aa4b4242b5a4a49c2526a92d24a1d55f176b881aa2ca98829cb74b43555f1455042f449a9e16e9393f5c4355292449a99e15b4849296712112125c049a5a27a4212d1bd6721c484cf24aa7867a9628a4941765986f5258116e24c538bc848a921b96d4b4214a55642dd3f1be31c5f92751caa92b23a4ec9781265f8928a712a918a78a733cb38ea4bc09e978832ee1263589d99e342294870504a54bc4aa9e25e3392312e29c53c05e90e3a92331cb3a762ce48d5f29a02f4931d420c8731d2f09333c48c672fd371372ce25e6393f292564b71be25e26616e29a979a21bc5a98e56416ea1a4e28210e9993716a1c45054b093937255491591ac5052f33c14a4389526e2b251a4a25e2dca73242fc12aac8948b526aa584997e679830c72a291894ac24ec06b52c5f97931c33c6396a29c514b72ee28c5753b12361d271be14d5a4538b5266097b3a428c226433c5e93514a5ac17ab59772be5b86345e98e2cc678a74bcb985f8a528d610b72762aa48c31d3b16e5f85f94618e979829b82769b9462f44a8525372dc6f9a28e8938a197e5d809baee4c9962f431e5e8ac99614224c258fe6dd8f0508fe2f5810a113cb70b6b0233a9e2d52f0ee1375dd3f0d149c4dc9712f24e5392d01b58d10610618d6917e12c2fd370a6ab29796eaf89397716505bab21292b2cdb1e29c498aa9815dd4f21c9f80d825c850852cc49cc116506357c604a8aea2cc5dc6055904d27ebab1e5ba9e2d49517729e9b83229ba9e29c938a7982514bf0a11329799e17a04a9592dc598a753c9f99e12f2dc8ea6eb58df4ad1505f94a18e1912dd5f14b2fd370998c665c4b55d33c50c2ba638b326e4e9a313761c68a4e17e0b719eafa4e484a595512d14a9b96b4ac4dc5f96b266574938cf14b31d2f04e97e33c4cc4bcc905552f31c2f82651d2fca50bf49c52ccf4dc5d827499a3a14a93a568a8cc8679752753111d25e51ca494126e13231ca0ad64cc1315747d12f5052d0a3344bd07f14b0c12648a8515371369991d33c0a898e9b8a2a8e2ec9924e1f495a5e628df4440b5155495472ce5f96b1365dc256b58c705a8831cc6aa8e26c22a5b9475dd3f1471822544e8d50933148a82a44b13f4552b07b16a2c42f4b73242a451cc50ae87325a2fd472d48a8ce2824a40da26525266a3848525282605572ee3069b897244cf09b93f2dc1bc63a8e17624aa397e2ee27e2fd375ac192628c11224b40e6a38bf12d554b50628f69f8498ce1c429d150bd4442f4b70a9354cf5640c54dccf17e18a9f8b74c46f89a87305aa5a4d4528b716729a8aab22b24b48713522a2945baee25a266325151365b4bd0959262cc638bd3152f09928224a5a85f8cf1850b719ec585fa862cc33ca18b32d52551c1ec95a2a2ca33d771750c92942d51513261c325414bc324588932fe20c4392b25e2ecc50bf48c6aa4e18e26e17e6391524e4b4b516229c0a38f69f89f8de21cbf26e31ca504c8a92aa504bf1924fc555152f414e9682d51531c488b385e98eaaa5e0c71ec265471472cc5395512d28a24a1324b499922a397a444264711253243249f9370e28a8a389122a6099e0b5a9a4cd472aa2744185f14714627464a7e19e938bb25e628df4ed19)
(br 138
(k 9 23 0x24253caf888850c6f2dd2702543587f50d1d4fc127065a86ae88107d4b432d3d2568e87a9784b07f12a50c2dc60a4e29e9580d6222428a9145154bd25a5ba5e338438ea10e10ea19760ce0a2a864451d49c9716710e14f32cad93b4dc2749350c9e93b25a4942052f22225e2d4929969582d52b19c2ce95895a6e2ba8897a36a254b712f0cb25e53d6112b52c0ee6587b25e2dc9ba7e2f288a3a097264659112ec24c2d4a525e1dc9693b17a022c9d50d1d4445ba4e5f84449284cc61111494688a74bc14b2f44aa5e21492a9e09550d272dcc905e9454bc4fc978608a932c4088d2fc50c9296a04da5ea19590529825f84389ba9e4fccb0cd9372fd491110a517a97a7a8e85745b2dc17e2ba1525faaa5e8ce025e4ca862ba5a9965d44e85854330432d3d12f4442f4b74752104292721c274b7324c70770baa7657c5ba561429789586593b21c5b82cd9f2f43da9e2be4bd5906b2ba26e6592b31e2a2428aaa762424bd11474df1ca918cf)
(br 149
(k 8 21 0x4dd1129e52ca293f1ca4cc296215552c4be89d2f25d413a96ae24ecb08a596d4f44f5512ca0ab67ca38cfa8a09d5145997a2ae5b80965f843a96a29b771c2c42f48707313a19f21cbd10aa28a3a224c8508a3a624fd8b1372ea9da321610de9d92f27e9094f0a7143262c38b726e65c5549d94b24258498a8e17ebc8529790a790e5893f26e2ac9d99604ba965b89d1511714c4a52422be4ec65d711ca5145e96227e57cab4b4294ba897aaa4849ba2206b53c2f492835a9e17aa2b164ec51caf8ab27632e438bf0bf6dc9baaa24a2f4379662965149fa86b2a3a9196337c67927)
(br 140
(k 9 32 0x13f27a594c09aa4dc1ac3e9314b42853318e2fc2dc979be4ec628678b59251061bc688b531e4cc5382a53313352cad99e2dc6388897e14b2b6ac8cb4bd2d04d9aa2c4678bf14e4dc2f48316e50c979be22237c689871669d82848312537c998c54fc5045a9aa61cae824cd54944c8c133c4b8a0b1e29c9989888337cb18c716e50c0ea498b719e4cd3f17e0d52f44c4832ae2843a8cb2ba9793b4854713325e05ac9319ccf25e28a4189726e57425e3ea5a1426f867a6626ea1a8e1475653f06b14250c9f93325eb88a3a76bf8a382cc990ee33c58b0a1d437cb51375942861f459a4a156428519162d52d24414e5349293d564368b532425c5aa3a28e12551c28e3a89290631c9b0a9a3ab998d18f5fc498b762c62dab1472ba34492a9612551c5a8a71a2ad8ab2764cc12e418bf18e29c498b70ea276a385b11612e2ccb793f12631c5f8b762c4b51d0b317e2dc53ab626c0354b5252821dc6889916e2d4ab58cb884bd2132527021d272421ac50a5e50c99851c989aa254df0ab12a37d6b16254c9d8bf2ecaa847449c4cd1d4bc2f53713323a9f9351272946a8dd2dc5a82f450c9fa3a3786719226e3f8c284ea662666289109b5549a8a916a10e929374bcc709e85884e90e59c6f5bc23a999252ae9793f16a5386a8c725e3752107514a24414a8e97a25e9e8bb16a4d46e9552fc2542c44a8d525c9d84599629c5b8aa89717e12e0f65f93212e6585e8871551dc1164a93f32c9d8b69562145c4972c41622ac6310a2d42148729c0a2aaa52d5727e3b96e488ce8aa947444659370ee17a9f89fa760b14fc6109897a4e8aa8b71252c5654745649789797a1622545592f17a19c52c9e96eb885099f2ae5149d867554b3085276262ab8264850992544c49d21c508b30872ac4bca71aa5d9be918e5)
(br 136
(k 9 24 0x4f4a182cca724a12f2ec8b0bb13c6489e88b25e2629286f1311b54735452c9d0cf25e2ec648968559aa488a29311223684589e99e5486793a0b14b4528c513a2a4a288725c25e4393d0870ba679530874c45594e0449224f4d51925b8c74cc5144bc59ca18aca7a43a5a25a245250a5a8a2781062ed3d2961665e4b393351ca1a5a10e92ac66084cc42a5a8e89281d4488a61aa25c679161224f46aa662d6538d14b433c831922668e8bf12516b5152f4dc2744dcaa93d0c08ea1622ac9104baf63788308569d251575052d4ec0555553113151c4bd3d0834d49992d37c2c614354450d47574dd18a2a49a826c750da06e9b118ec084d58c3e92229c68a5a16e495711251634b4a89060a925a26462a5e1bc4e8b117e5d82448730425e5da8a25e6491d49c51c6e9252d65b4a9a5a5355928a2f24946e96d2cea5851d5928ab88564d528a314515474dc5d849453854b665dd47096952b18a5aa24d46e8315252ed2f1925540974dc648bb2964ccd54f4515430d519250ca38bf49c8e93b13a9082fc750599432aa4c4c74bc9b829413a92a66978275471824dc4bd2d31c4bc9994e28618e9683793a93828a48a4e5f8979434851d0b71471251acb38a94cc2dd4326225e0bf494978a2823a5ea596712f4cd2d31c16e5552f55c23a97a4225e495370a1a3a4c42868e933515272f4266538a292f484d5057c97a3a6388ea4e2ecc51472aa15519c2340fa2dcac962265552445288a4bc4f4a882c4359222845f92f51422c5b95351c1ac458cb28e4ed771592953702ac605552ec5b90a0854f45f8b72f20aaafa1e962488488b727404dc3d2444c962aa8a12f2274b897a15526e5889d4744744f4312953137d23)
(k 10 25 0x16e2d44896104dd4b50cb09691323945aa6637c9e813350cb74b45d93127a5252f18232c2a49e9451764745a89d1823945248e8850ea20c6496328e24d350bb2e64749998d2a652c095182489513545a93558c419471ca94829e559430a197629ead8b3296156394b74bc59cad94f33cd50fa0a7354b52f2344a9a5a9384bcbd196176324a585a8911642458b067a8e98a5a25a9f8628910fa12660a7a09121c24496a5e3252707d2547291d2aa50d2527605f2dc8e8a88bc8b72a227627610a96a62296a18acaaa15150caa92a438584a8881294988bd16ea784293b24a32c4a8ba2865544a92514551c3190e2accb1474ec574770a5276988599472f451cb88af9474c52d2c51d37c29c6495123a1bea388ea6621c58a7a2ca32c9d9be5a45a8c13064f432d45474ab9512ce21c64a6e12e4ec9687f14e51c5b9494fc09690e2ad43095156658379321665e82c49fa8e9285e96e6f82144a9be25c5b8a131e15665a6e5249e8d609895d26e8e89d152604bd196524ab92d14e3252f11d0b53252718e0162a191652cbd24a0952c43f93f0ee6589714e2dc5dc65a6e6f89696a49c498a12924ec6097e395230b707b2a4538988a11be4d8cb0a126256cb38a7ae652c9785b95950c8706d10e4b892896a7a3744112a0cb5741baa9877284b384c8952ce9f87d0c090e9889b83999e2dc54c32cb715d33ca12ce10e33d3120c24c6709b9263a854d9727e5354b0cf31ea1896821ccb0a726db3296544aea5eb184b83d83d92629c4fc278df12e4da5a0b24885389a0931ed7307b55c1be4189716e1221cc9f8ea29c13cb32b650854c3716606f29d3f09e37cab85389fa5a48d7b0b31ec5b053843926ab850c931422786f27e37c4b9161324a452c268a583a95213c3986e4a4cf1dc26c37855c9333c598b727e0b31844f09b1b46f97a14e0f60f6b995b0952e619e949161662a83a9361baac94215b24c9997b63c21c4d8b61315343a96b2e229c6f8a595b0b3262458a733c16326c5e57b2b6a7a52968498b594226c538971beb2822ccf0cf1ec9195b13629c770a599e1cc0dd5926225d5709b05490e10e499161dc6f97a3382443b8b51bc5b897a7e65a8e0a72ce0d255843a8625e29c4b96b2cc51d314b451d6506f8a760ca3929156264b2a4628e6597613f25e3092d2624f41022444992e29c27e9e94219636a9e2d4c91ca055a8651c638b748cb494b0aa9be96877037a862accb02c55526232ca593516a4b4df4dcb996514224c9ea3a0e54c53b1731421424893d092aa663cbf93f2ee48d651ca4745d824cd51dc2ca48898ae2494918c717e394418c928e5e93b49d21)))))))))
(br 137
(br 82
(br 114
(k 0 0 0x0)
(br 108
(k 9 24 0xd10c926230421579494468609252629e8b1a225387f0a094e5d89b08e94e4c84942be6287d3041bc18a8e9566586293f14c495111ba8b8318ab29c9709723c13d2ed2f28e3145ea4e2d608db66a78630428de14126c874ec5e48ba3a4e4cb13a4ec3587f0963256b4bc53cb591758c455672b652c4bd5704553b21d3712f49c29e28468a3a4d462a8e63815153ccb5ac9293f0fe0a79968e95522a56cb39572524d4928c127e9c84d4974442f85fc9f92e65c2f8ae46c979270b523c7b06b12f32c4186f05d8964d9473544fcaf8d511522421c4e89709e32c50489025641a4eaf88ea2e3e8afaaa4c52509fa3a2d48a9253440fe8a8d523a50813d28ab98fa4ac94868abe27aaa8ab4745d8bd2924d4448d50ab19b0ca5d92b1964744747d1a29282288b8a293d27e4d4aa8b51fd7f2ce22a9b88b94e26e398871aa50a5e15923a0730ac418fa5557905921c23a928f62b2a4865a6216a354a111d272558890494330ac9d23cb7)
(br 138
(k 9 21 0xb50a12462dcc108532c04b13e196429a2464aa8831f53718a324494282af8a7051abeac851aeea492325e0ab29c4b897a16b9a4e08ea6ebb8b089fa162f84f0de16e1412dd2526e46d5f0b75ac2822968e8751f4ac9251fc2dc92a4610eb18bb08359c2ec3b18f13c2ce5db8e06f20dab0c64e41591fca30c2958ac87d474b718f27a658b1ae69780fe16a549065b91e0cb05187b0a30ec508bb4bd5d2720fc0fa5652f46c0cb1f52f1124948d8552a4b710e4f843ade5e93b0628a910e34405f3147d46c9f0fe2466082dcd114f23660a3a142344629492de0fe91a721425dcac9711772f45fd8317158413a9da72276495550c117a1390fa2a4631d44946893e0c65b88d48c3045e8a48cb48d0b0aaa3613e9d96f4753f09f9591465ac6092510e9d92332421c21a9c9554ec54822c9f31429c2e64d88b14e608a93241d49e8851822640e23041f4e40871653910a2243783d0fe22c5b89f184264a308f14211e388c11466497a060b4a624a8aaa142b696110a06b1f450a7a3451d0a11120c1284318ea1bc2725093e2dc4344f98a11e2144c88d096304a90752d41f44f9a20a1314142439822d468a3a65a5e25e2f48d9652469398e12e12f42c3d85090e6085096a2dc27623a4390b3044f98e0a31969581f4c114629d1d10627c5b89789799648cb2a7213b21c2847b14e27d1b1192d53703f8c20c2c385b81ed9d10631d2f09f256929392e62be8da7e18e11d2725ba7e57c928ae1324bc6589793914b1f4b74dc4ac4f85098e13e31c610611bc27d2521cbd0bb10b4ad270bd3b4bf)
(br 141
(k 9 23 0x5d93a0bf1a244494aae29c7109d53c648870cb4dc4949382f499142628b11253045a86f05487d18a9298306d0bd4944b93e18a258438ae0a121c2b86098a3451d08f4fc4944944f8911924748723c475115fca489f16a34450b3a59427d1d53c31465a7e13e4b8c601b0ea4a48f0c605e9824446291e05322218cbd27c871a22786592910e9a81f43143ea3a111315350914944d42f44b32c4943321c14ca312e2d4bf04483e97e32d2516a444589350593446f31c3449394e3554704fa8e3d88688e97a49458825d3f2726285e93727c438928de2d42f49a93908f324324274c50a2a4a5e89296a26a9b93e1920fa3144f81f48728468a8e29e0c553d5d4dd1d0690851f4688b543423c27cbf2ce28ea78b11a211e5a8de6381e469d5715c1f98f13a1bc4d84d8bd21c5a9da1922d4608489da53a7627e17a0a9314434c10c555c9b8f62de4748c9491321426283e8992f4870de5f81d48e83e9822a4c51922441524d4a791d15d4ccc527c538d116a23a37821d8314f29299899b0e0f2be8851115542f429e9ca66192aaa8a11e5a82145a93e21d5d0998a095b1f539139114489453041333063085321c538b50de32569434c705e94f1623145090e27c29c7310a4ac8e82149f55c29cbb06f49ced4bc4fc21451c4fcbf08f31cbd1965ad2504c9292852f0929272f4bc96a17a51c4a89d0c1524bca6e28a252544c116a494bc9395540b551c51d5d1825ac9497a31ca91252c41422d494a3a23a6091110a0614dcbd24e1c4d107d1a204e8fa608b51962be344b14bc9f86887e24e14626649d39182979512f50d0274a8a1a51c9b8991a2284c10c12d42fc4343b5249496519618292a6a142594ae89890a1429f8cb354b7)
(br 147
(k 9 23 0x4f48694f28a584768638b74f48b92f07d1190831f46d11abc84793a3b4b392930498857c8594f1452be978b891e48c949828688918b08b05f42c57ca59454ad0d1da68aae14f45cc90b54d431c117434c111e538d110d31423445d0d13a24a5a97e1824bced0479824d45f96e097a722beb896345cc112f5bc5188f2b2869352620b8a1a0e29793528e56447847a326093149444845c98a4a6882d4c73248552404a31d3916e12e22e29d0d05cd3d1492166285faae1f539145324c70c74d423d3313f11e2fc638c52e62dc6d30428a5f9220a73044c86098e2fcb51291634bc8c9311322d4ed2844bc3245aa4a2fc31ca10a1125214a716c24a0b627231a162169597e22c25ea3936146608571762ac1325cd3913949460a2e11623212f5cd5b21c4bc2ba9795756c86a46246c583048752c1bd1708f0b2a625052512527a4c821c868a1122479828598e27e13142c9127227ead8a59392ac2ac4fc17e8ba169c89c9060f6ad94b4f44fc508952ce22e4497614708f1ac505795d4509a531a4c4a889ea7295829256cc5a7218e858bb5cc15642d735142ed232be2be95a1a5b97a18214e23c3e90a58cae89e942182649aa1472da32832a8a1f42fc9284698e628b10c10fa182538c532418e629a229217e31c4891751c44971176ae8958c72de18e4ac514c923c31d1712b2fc629510c74e4bd025c5f93945cc51925756514105fa56928bb2724c444832992284324508b731c314d14d429c29c85aae0c929c9c84f21c3d8abafe2466389185493331c8f11704d4c12ee63d3322e29d2b1334e4588bb1a2284b71612be48c42d731394c42dd252b616eac8afa6a1761768ba921922169c98e9786092b22e22e6297e8689794703d976cd95b0a28ea244871574ac514ab296122919da2ba0872ed4535511)
(k 10 25 0x9f94f14f25e57c285195bc214a78bd2a451c5e82851d1aa2f5170f62dc5d08ea2e31d7b05d18ea588b99616e2fe2a45ba4a11a6a8928473745944ecb2ade5251711d3b4b509795216a51c444c51a26393712e29c1523452f45c4f46399610a24a6894913a444b7025e428975bc5494f31c9b8a709f8639525250d2de2d40be65a3a8b8222525b74345a88525e5bcab15f27e2225496e15725e8685f18a3b49297614731d4b3056911d1da1922a53d2922ec9a8324629526593714e19d4746293511d1526598e18a324970418cb2569e9291225944ad0d16a2c43493523a12a68949027a5497a2d51726e51c6e91d26a17a9790a21a3742f4b526a2c4bb2dc4340fe4fc54a1a3145384347f2ec4a4ed16147497a2e4d4474c73044dd4b02f8c931427c6f4f4c29751820bb3147f0c531d1709f4bc478a716e13e23c9794b2f4b294712f4749a8dd445510a912f0c7224418912dca091126211211e6393e5493709f16e6e826d7f0b7554488dd11231d1709b474bd0889766a816e4f8c74f46a85b91e25c9a90d32c1112f4538c719611127c7d13f4c49ba7a2aa8e93521aa88a11621622145e8a71592dcd10a33b4494a080d49793e6589d0b63545098a0d121a4d4a48bb1ba5b88ea2e4dc284d527612f344ab93521a1226a9960a1354ca94e17a17f2f498a4a6396a0a14bc2444fcd526e5b91d09714ea38474b71342845b13d0bb494bd05ba5e888978b731c4bccb0518cb11e6389b0ae25c418bb27e29c4347b4ec0418bb23ad9a5e57c50a1a0be8884284d9764742d88e96a122888fe4644745b97a18e6284b87f3b46aa2e60aba1252f44c8b7162284244cb0509226a86a84497a888658a12223c82dc4797a3543c85e8ab14e9d8cb0bd18e2ac478a716e355110cb1aa508639922785bd111aa32c13c6588898a4f8b116a2ac158a395f2dd4b0b73044d4928628264d11828ba2219222e6099618e3b46e8c516223c5b860a225092e0973044c92514e27c304b70b710e27a5e89909e96e65a5e12f2dc9896f2be099274c511729ca3a2211a444244cb354bb06088697a324949350c74745d96f4bc4b88892f51c4bca707f10d4bcaf9292222222aa8697a23a4fd1905ba1a688869622622c28e9920c15849896a8b83e84f8a3a7e28e378c4a5e2965b94f31d2511111d32d370bb12e0872f5253b425e5b9ba0632dc6951719626443821c592ec5ac8b9562525a9aa4285188f0259172f4c726e354348cb11703da2e658ed0cb051a8e9297a4f813e6294732c9292e0a89314f4948892325e9470bd4949b8b126a3746a96e0bd4bc435171624dc13e8b9373246a84f98a888a39172225d494888ac2b2952a285e85e93e2ac5a88e97329651c16b5cc6ea5e32c6894727c296318cb2d69b83d96b5ec091434608bd292554b1a5eb392b2dc15b2f431a5e4ac8701f4dd2dc5494729232c9d92e0c523c3148e8bfa4a4449f13b0319165e8cb02c9822922b26598a3244ecbd21ca88434874d45a8cea3a978359470fe59ca796e29e0fa22222c6598a0fa4289116e2c45a847992978de0b58cb434358634bc53d3b16e5fd570a78b727abfa6e63826a9795b24a4f456c6582f52f13a9d9972f6b98d797f13e5854b097a6a435670b4a1aab8b58cb5549b89da9e6387b156b783445aa5e4dca71aa0c90c925c558c70c72fa1e4c5434574222c685543451982276162868851822f85ccc51bc1fcb7062947514b08d121a1acb997a16e5a89e96127612eb99514745cc509371452aa5ccd998a29c5a85e973474524bb93b2ae5550d11123a29c5cd0d65d6f09e95209d3150d1490a91732c50d31c314d117f304344b71a50c517c55caaa1a504a297a1412ba5250d65c3045a55d2aa5384f8b714e5a8b9a3a27aa8a5e17a59458c34aabad65b93b13e6e8d545d39))))))
(br 62
(br 114
(k 0 0 0x0)
(br 108
(k 7 19 0x57ca096e9f94f28e24a2fc2dcbd4bc12b264b749c1625ea2e25416e93abe928bd1164dca393b22e5a89299626c4b88e81925a8b1495170ae2044388d27a264a705b93223d3f2fc4385ba6e304658a108e96e5a93b13625c53a2a0a927a2848722a2dcc70bd31411d32cb112f2f4889ba13a26cd5)
(br 138
(k 10 26 0x17eb985f88503d846c5197e5ad3726431d2f3053b24e03d87f12c4193a28c338a724e5188310e0ce5f89992e0ce21c5389591d4d44189a92ea282e8a74ec21c7f2964a809794e28cc14d4304810de2ac9d12b2a43048d16c4fc156409822545386f1a428a9f9331dc16b20cac8810750c54ec40a722768e98263828429c508ab12cc1214cf099081282548bf27c03f90626e9cac226e8e8b0ada0feaa81e91a4a84d52b2aa8684698e5b82fc509820ce4fc9787b2561d4469522ac5b99603185118e29c478bf0f6c09730ea204469821020a71463a8495392561029793718e4753b3044d42896e16e4299e19e4f8cb2d44bc05527c1dd1b07f18c8e87b0d619c9512e0a125e338830a6a725a8afa3a26e2361371fccb09a91d2824e4a10fc3d92a4f82d53507e26e504cb4fc4e45e4cb16a3bb0213e28d0d09f31cb70b52ac13d2718a68832c4cc2152b2be31225ccb25432d1d0b55ac6153913923a6396e27565008746ca688625e4daaa344b29424744f9253b40d123a5046548ea965b87b15142c2163f93f4e43782be17d592dc0de27aaf8732dca7a9a9393b2461644b11626c14d2dc5353724642c9da564e4870990cb2a43d88b01fcb74aca30b74742dca12fc9788f0a3053c439821c4508bf2762588d06f050a4e5b8872724bcb593b0592769b9469588f1360b74fc6288726e23c4d8b09421bc97a3a67851810e9b94233c0da27a6793f284b725e3151d31c216658cf24e1bc3d8b50439965f833d1b26c4789504b0ed21c3d819e63ab29d90b0de518ab1d41426782c6938ed33ca313b4948d818e5199eb58768572d64dc8dabe2fc17415228ced0ac9462a4c717e438ac8ed15c5ad3724e9784c8de0a324a5ac4c8ba85828d2f0854dc4782347f0de4a84c92f61c4dc1a22652b2b625e858608f6c786783f1bd3f0168574fca91420a691d24ac7a7e46caf97b38e6aca799b2d6a5863d0b27211b0a363c4688f1326ad2f09785a8580599e1a253d3f1522852b04c13725e46c7f14695876050a562369798763c1b93f59c4fc4accf23623cd58a92be4bc6312b06333657cc1a9a19e928cda361eca08a6a164bd27046ca311eaa88e9324e41ac3687f2725098e5b9060508e20712644284e44b6dcb7ad612a2858f0a10e53715d096b3851ab207f4bced0de48c46c4797e2c24bc869964942724283452f16126e8595f05aa5e48caa95b24a4749995f0891ec855743445ed5d5dc4bcad90b53c4bc56c850961634645092124a8583f67c25e688aa1a2378534534d14dcaa9411428d89f9210de196bb97e21606444f48cae22596163ca886317ea68b599642c9c89e9792725848ca7e9b84aabe48d4b2dc5748d93701532c468289324840b5185592464dca9055152464468054a95c47113f25e4e449497a3625e91a9e12f13d33e9185d32c2651b2844dc2e9230658823187303f9194dc4b0299424bcc192313c17c284730964e50b1465b8508508b58964c83933cc727cbd)
(br 144
(k 10 28 0xab82fc4644895931d5d51c464a092745c45d4f04f8b145c478bf89397e489710bf4ac6d1171172fc4ec7313b28ed2a7e928550448a39195742224f8da2625b86f51928232448aca928595176554d08d9114749c94f2ce55c8585ba9a24a24a1bcb5aba5353327e42c9892331a6388e8392a25b850a6e4454704f8732ba20c64a4a6343a91127229a2aa2eaa82f24f854a7e0aa93e2fcb12725f46494145c2c4a7a4e0ca31c27cb717e2648908324e23c28cc71d52508d8b72224e4bc97e31ca1514bd04897e1844382dcaaac28e851a4e25c538a925410e42c5b97a2fc8c9820f613f32d2513e2764792708323a42c0de5b84191d28d170b096e9b8518ab29e938224b731c2dc5593f23c2dc08d23d25142464c70589460fc2e9230f6505171394dc9f2f427642c55a4a49c4787f1232fc5b8bd1426096a19245c4789f27631c5f89b82589f93e6586f2ee26e51865aae5345051109d9321bc147445451ec272518888f62544e49927c0ee1bc1945f12a27ebe93e21c4e51d19265a2e3040a927c9c94745ca5a4a26e0e62a5451392ae444bb93f52c45c6f24a5b824a9f94f0de5b85b90e9382ee9384f2ae554265470fe5b89b1461d44f94f23c32c0964c92302444b514cb29a2281286a0a951565091272aa828c2a4cb11e4f91d1920c4a684919414692892a8a3a8928c211e11e43923304174918cb0a928e4f8aa13e1963f90b0c2196928468a11ac4796e6397a9e86384e84f4a12dcc11192fc929274d44fc48c46d372f405a13e588870de2048e88d1822d4cb14717e12e4f865a461964fd0b26426426e5489ea8e4949f23a1463c97a638919410a92651115603f27c2682a511264234c71390bf0a29464649f145264a91312224944a8c25e82fc8887f4ecc117f17e4b818d4fc5f25c4a89911626c5e8b116a28c1f86f0928c225c6384b8998be15531c64aae44429e1953d53417d25136192cb9522e68e93e01e89527c611461bc3c8c11561564b90e65a2e10b05197aa39172fc648ab18e9398a0692ac4e8b70fe58c254cb09128431aa7971181324a70a751c51c3986488310b52c284418c25b92707355c5e88f4fc17aae8b719252c338ab0be1bc3f92721c14b1fc418cb2844e89914726c5582ad5d17c32c5e8de2969f9275fcd50bca4a0a5a8e4eca787b49445d5726a2ac919822248c89526211e0ab2344f8b11528898a24a1823b992099192929311a43151b142768dd)
(br 141
(k 10 25 0x2c4bf0de59c518970bd1410e228a5f95519218e9c97aa395f4944a89ca6e4d44ec28a5884655524a548409411450bd2a4b151c4e98e17aaf98a0c72725e87743455c4e9a20a625c5183717a274b38518ee7683b86709f9a208520cc916909b4ec509a7306a387510d147494bd31cb514e4f80bfa8e4e4bd4949a8a3a3a2743393712a43404b1045a4549392c4c713a628174c5282434348bd2d43b93e13eaf8a718c5142aa0b12f49c8850bd30464ccb4949a98e04298e548c12ae444c514e355471391824344eaee18e0ed2a45899210d5549291d3044646289d51c554a710d05b314bf0c54e53b21c28c18e548a33152704ecc511155c5a8cb21a4f84c98204ccbd5150d0bd2a44e83250d28a1d4c11a22621624ec4ea3a55c1749897a204c509d09f0632a45f87518265a6a13b2322845e90a4349a96a6382c4d113316a5e88728e18e3451d1bc4349a85a98a3d8639350c7435270bf1325382844287330428c9595211c3f86f0871572a49f051952338a70bd2ae939da97849459492a7215d51caf952272c08316488992249b92f262a285a961634a897a0c7494b1065a9a26e5e9a20a1344494bd2a216a979191524a82f5550afaae2fd252a217a689192226086493f0774949d119098a3a508cb04dc7f32c4f9a224e92a6a12b4fc3062aaab9824442248d0a932c534b5042a9a6885a91d26628c428a92f52f0c1a5e5f85a8a292f24e5e8538b5282495692ba13a55c9389aa222f4c10a12caa789788e96a68abe14f14d2d4a10ee1429f89397a59465853ca12ca2f472c535830c91392d4634fd7731d0d11915f29e244b2aaa274649aa5b851d25042831ca728e2044493716c4f93123224a518bf09a9825493a0a93248d02a4539922fc5b0fe1ec5193707627c31c852d53b04bd0d10d57d352ca4dca3a220c7272588a8a8a13c4e853531272548c1063a7626c5f8164a347431c4dca787b17e9d89b2c45b1310a3a3a9d8d22d61821455b4a95045aca0aaa28a9989c9475345e51d14149d11181063a8e21c1d98f19227d3b0d24c44b895a4e9298a11d02594e5aa764dc7702743da3a5b8910868b0a6a5b44d421d0d12e26cc92742dcb506396a3a979232554489822340a765c2752f13631cc933a5b4ae95210a5894213e2dc3144e4b126244485058a4aa68588c51b42c4504af8b1272356628d5a5628426cc911a24a28c7512b595452a44c58d1392aa0aa93e244a951c989271190c526e4f8a1092952464755142caba1923c82c54532e31ccc858931574b50610b5494a28a1042a8aaa89c98a8e8628629312d6a28b528246448aa2071514c695d2a2584a08aaa724441d4a12326085ccb713913e3248e98e12f4e57714f504b781ccb71824e53f14f28a15c9fabe14d2dc2c89f1dc256afa4e8697a21a4948882da48a4e61cbd13a5a421a5085ea4a152629820c13248894e76849491354cf)
(br 147
(k 9 25 0x12c55cc918e33d252ba4c4688608165390a90bc925112c0a5659ca893922e8892f0a927230458847aca4fc95a8a6781eca328a22cbf09597eab833c8331cc50274b7304a11252ae11e45c8c923156608d11dc0e2494cf1829e82fc51517246608751952e256cb097f09d2254531a52c29a515255a4c902f26055f4cc5fa9a564c6a564e423c7530a888a885585146093a5b92f4cc169274b1a9a928609452a24e4a917e26658a6a24622e6492a19e2564e82dd4f0c131c8b82664a98218297b0255c4bd11324488514c12ba4685b96250825ca13442be648a105b94220464923304b50c109105896a6089d2dc274872222ac6790a0a296e8892517e2c433c952a228c42aca868a38b29234f418eb98d102dd2f15642c61485965316a384284c8b72551711707931cc55cd3d0608d14f42449948c2a4958ab5043129ea9a9c8ae8c115b4bcb0a3222e2fd1116a16a2dcc788b0574b52dc9110e15d2dd1709b1d428e2443a95263853cb74ac648318ad96e2ac23d0b14722e67a722ba42ca58ae92216e5a88c84796a4e5812565f82ac9592229656c4d99e45c6382fdbd0bf53c2dc890b12d44d8548a30892dcc70b71462562586325e2b63d99ea3823c629522dc224ab09b31cc910b10b504c18b719e2ac959174e5454942225cd511590b757cbf8afae2a2885a720b5544a28cf1594e51712f2222dcbf0648c12dc5a8b2aa25dd4b0ada5e45c15cc5a16638b8a468697a17e3144e85e862d4744462883256a285e95b4bc2ae9299228a4344bc86ae631453451d4128a14b19c4189715662828d4b30a344aba56435110b8a1a4bca11254f41a2c0a6a609da04b29ea296916a3244448c935304d5)
(br 156
(k 9 20 0x4888707e15c648632f44ec3243253d2f44093e1624e860a6a18a8e86496a9781562f5674bc4d42ba9797a4f85fc9f474a79a709f66c4bcc71850bd12a9796512f4744bc5e96abb9252dc2845e8b59964eca7ade17a494a5814b2f49f29e928c103d1521a4378c117a628b516e1453148ea5e63a8e26e53961704c899d2aa4c42640f6b5a222f4a083d5acaa946629a7062a3a57450a8e4d42f464a4a28e314b518526a674bb991142584aaace1772f4aaa9e0b54d43245aa4a24a5ec63931474a09554ec5a44ecc14343145e81ec4f0c74ec558558c68691d0bd4f4085444c52c22229e89513a2d48693e9799e0c71551115cd7f27c1e4638a90fe3048702449b10a1ec7105315ccf1732dc2e65bd5928a978609110cb0cf2aaa29650712b251c888c92c425cc121431c4587919e504bd064aaa13667844467a7a4c5372825485553d06493e25e548c71821fc8b282a698a10a18e33cb797a1962f5731733043057d2d28e85089e8d129a2845888e9821e8b71921462a4638a71623045ba8a5a43048b2824e89886285b9a232d1d0b72f4b49412aa5a84bcab0ab16e2d4609921824ec5a99e16a5885bc5bae62ce5cc8893e222978285730c43f97d0b71ac5cd412625e82ae60ad24ecb991113e2c49d04ea8a14d2dcb53450d45c2625a9111a216c55c6909295b2aa674b71564284b94233c28c5883d95b2f61ac5596e142444aaa2eb2852d3107115622d3728e1568b8928b715c8897a16a4c4aa99730e1328b82b9552f44ba766e8d5)
(k 10 24 0xb08b10b74940748505ba4a29a5097a31ab886786392f2dd7913b0a14749d1a213b5542dd2546453442a22504654af85b8a699eaa91112f55ca5833d2f0b531d410b72229285b8a68a133d4f05e86512a3089d1552145a84ea3a8ba1a12e23c9288c98e6289d90d17a284a08853b410abe87524a6a84ec8716b17729e51c51d4d2d69d941256142a599e29a5847b06499e4ac8e95611d2ac5e56b0ea9786a92f44465a6a11d28c3741acaba4a162b08d121a428ab9251dc16a6e8ed1351953029298a1ba5b95223218e9283890a1922148c93d26a474b72741a25a8654c93022d50d23a3b44c9422326a8588b512521a4f46896e354cb0a391713b1dc638ed13b156a58c22dc24a678d513f4d45b8ed21a4286290d25c3b420c76a76548b087533a5e48c89e84bc8e99e4ea6a2e6aa93b13d2341ec5b96a156ab89a9aa26a7694221a31ccb30412b304a092f13e628d52ca534b0897a4a3445b90d22e375115a422252cb716231c5084f96e32cbd2825348882dc9f12f31c679554949a84bc9f0c732cc50978833145b88d19c2f433d251d40cf604bd196534509112824d462a8e0853149d2a427d0d0214c50429625e9314942f5191025044ed350b7434508cb2d42ca5e95529a0ae33c6e8cb18e25c53a4a1bb0892dc478a74946589d0bd684509312825a90d24414d2dcb526e2f46286598e6886586596e3142d85097a16a4293d2226a84789b1564dc989170f628c4c4c516e16e508cb06589f1564ecb511a2f44b8c5132689114744444fd251624d48689d12e08696a8b94e23a9b8588bd06b2dcc70b131414616a4e88d2845e8638bd4942153d13b23a86831d253144951133c49450511354c15744bc18a324314c728e8e8dd1da434435350c126aa6876aae9d88b8dd2dc182ab8aaa3a4d46e8ed1dc1229782152f262c289514d1ba4c4a594726e5548c9410a6a3a9796a1551844285b94b4347693d2ba21a54982314bd04e86e9522d54d2824649aaca042922304688c91674c51729e51c3292f06885b8c70fe23cb1a1aa68c92d431d3508e98e2d4c526e65813e22e4b98a52d3d14e5745b9650a398a9a89a9ba2ca86a22a885585b8ee23c6386886a942196196a5951092354b50d527432c244d518ab2863862a5e4953b086a96355110f41462c46393b1961e8a717ab786a91106b19627c9d867ade112ae9250cb354a896a278c10a70c51924e8c714649445ccb08893a5b84e9a21a2488ed1ba4b80a09929d97313b31cb192b3045a8b7434b283251732c19e8694729e92860a220a3936929671254bc465170cb4dc49531032c9f19e9294b29e45c9b9410a316e8c98e1112828b83298e2965b93f29e8697a0c7494608574c732c27d113144945e8a596e6e85c4b4a4a7695219e17a5b89a9190dd4c42522218a338b8a7e1612629b89896151cb394f2be4ec2f4548b51562dc6093129e929651353544ec5b99614726a6795f4454b04bd55474296554bd43411145c658b233cc51da091164888cf494244d50c92842d4628ed17a17a929370cf44421a9791145c6a87e1174742844aa1a11e5a8cb17a21a76982c080592f49f45c4b8dd1aa1a225cc514213e5a8b111728e4bcc719e12e0584c8c51562f417a8b8c716a2ac9f2561f82747687b2845e8b51622ac65982b78c08cb21a2c42dc6a96a4c44f5c912e2a4a70bd0dd2dc3746588ea6e4edab0a6a1a2763446584a16a9a8a14bc0bd27ab593b6ac2dcdd5844ec65a4a02dd0d2f52f0a39229293113a0e2628ed1a22c8558913544bc5893b0c91ba5085e8b1494b293701c9066a87e12253b4a0a397a929350833744e85ba1a24a628989aa1aa224554a909a2c4608351a217a9e817ac0a4a5a90d1313749101065e8cb16ea3a4a4bc9b91723229a32d3513b2746e85aa1a4449f12f06798a304b098e4dc53838a2e2dc495192222745090d4755d21545))))))))
(br 72
(br 114
(k 0 0 0x0)
(br 108
(k 6 19 0x5148e8d506508919626cd50ea4ec5586a93145c4488f089164358831bc0963788f2ac2dc990bf2a4a58b113622e6397a0892dc854941966a94227a68821cd525432c988bf2222f42f4588954bcdd)
(br 144
(k 9 23 0x1944a97916222e0c723c2ca7632c8e8a12d40d62dc9c85f91e9e91b1551552f21a83a9824e48883a84528c3b88745c6589511727c0fe8b96e0952dc6111e22c07f32c478aa1d4a28a095d2ae0ae8ba225fa7a13a1290ea33d4d5549b8c12d4a105091111e22e2848c84e4bf13f2a4cb18222e888755140c25f8a3a2e1ac954f47111219e17e31c6786788aa394f08f4fc549170cf17345c6b05f91e3a823c9f8a5aba6795703517e2d45887b16e26c0b65486f16a184c58588f667867a62a38988bf08f2a4638479362c455a4e11151c27c5ccb74c438a2e18e42c55888a2e359120d623c23c5fa4e11eab93f06b45c95494bd05b83b8a587a0723c96301b96e2ac4585626c1dca92f49f84447f234a10da2aa24653c1549f8fe58c45ccf284284cb4f423ca793f2aa1dc4445913f19465a4a2ca142554bd0b7164b98652ae32c92a626a8ab8ab9822764c44ec5aa3227d1b058a4a6143a8bb2ea59454a22768dd)
(br 141
(k 9 21 0x27611e5554d09d24e6485d13e2344fc4a8aa8b70870d629a5b9122aa2c99e18e93871018c3d8af87b56d272dc4f8a307b18e5f842b065ac10e63a7608a13a4e52b14608a6389b06f1dc4f85b8c72642ea4a8c89125a85742cb6228e5494d0ea594aa8ce97e9f99e478af864a7e31c9da625e892823d49075284589af2740cf16e608c909bb8254495524b507124abc82285f8c12d43052518e0bd304a15540b733cb525e4443789919249458a628e814d0c65b8bd2d42be5aaea614928751292549d89d474939a205a92b57c9283785e95f2d4ae93315229c588144bf3053f127344a796e5ac0a4982224b510e142608a2234ac83999619ca709d4445488509d16a5e8888c12c4b71a20b52824ccbd14e2a432cb10b734428a5eada16e6098e06f2f45897e9786382a25e94b222554c706f3249f1822ae3d831cbd21d3b43414e2dc4d8bd4942f694aaa09f8daaa8bd13a4a9670cf28415f29659c37ae25b93f4c4d512f097aae49cbd1453240588ae3d89714e5da7621a276978a12d417a9793b21c55c4b8a324e2762848730425c5395f0992d464ad60a109f0eea297a11e5a85094e222494c133ced)
(k 10 26 0xbb23c284255190c9494c10d65e458931067ad230411e928ac96e304554a113732d1d04e4c14949d1190caae88d2d4182285553224e4c297927a4c517026ebc8a11922724f96a25c2dcc70c74ed1d27a688a7823c8708f2dc165550a30b52722c92a2724da8e09f29223c5e465a7e152aa96e22c43a5e09b17957432c4da8e4e45909b0e232c26c5923cc703883899ea38d14c429e5ad471ac05909b31d2512a3441d4a14bc16eaea6e14207f284aaaba8b84dc152508eaae89924a1644289533c3441175149f19e508aa232358ab8a28d1142658cf2222aa9c88f4c53d12f05514d182aa8cf284284411392e6388aab222aa33c6391e2aac286b15d05aaaa97af22a219e5aa6225e1554bc42aba5bc31d1111152c5d8cf4642ba1c52f0ee0d66589b1191822d4a293133c9c94f0609452726792a9289889c94b0a116445d312dc359a28e97a24a0c76d42dccb88f1450b7674a797a28aafae616e2ecc10cb2042aca705ead63585a4aab665bc3388b15657d5d08d0cb2dc508bd0b719cb795f13a68a5e07f2dc2dd4504fabe2dc88a6231c850f2504aa8550552bea28388d65e8a293a2220bd1fc88885514ae94215f5144295213e4a813e4aaea16925c9793902525545051a8a4e8a284f8a74bca932412a3796210a0fe31c3789f25e5e8688cb4e40de5b939324b50b514e16e14e97a7216e6385a85596e31d5d0468fe5d82c4558be3249f92e60a2e8689484689d27a14f0bd33cbdaaa5344e93d574a10b5ade51c2f42dca933c1566793f11a5aa621764a823c28a889975cc35a5e27ea38cf494d509e90d11710e2c45da7651caba5e2ae519311472d213151cbd2ae929650a31453045a9427684946792f2ae2846a96a24a558a32220bea72bb85bd2523a4440dd3927ea38a3b0e13627c3fa6e15513228ca5a722d55713114216c4187f0d655c45a2e2acbd05e90a688973741644789c84fc2dd2b17628c5915f1dc23af21061acc70cf26c2dc0955144c94b2dc2b22c8851366097551c2d46b0771b14fc45aba11228aa08b52a408a4d90b31c8f0a28c15e4588a318e19e4da2e25622c3d97e5e8182a38892f4c894d12e29cc903b93a0ab5f44e84784798e1bc258164b528a16aae8ab2dc890b51452dc224c7324bd11a1953112f28a0ae94f5c4b2a4a55ca68479823895105b9195153113105491e64a7223249453c929174e46092a9e8464a28b218e2fc5e45905d89b574c188b0de4786b224505a74442fc8b8cf28414259c21492a62254b712e10a539a20be14e12f27e57c29c692dc5f1230772dcbf09d12f28a5888544442ca105116a4784085391e5598214e05393912a11aa296ea481dd493045f06508914d1dc9c96e19c2ac710f63783b89d23c55d650b6026c44a8a1ec9d152988750b71544b88f4441d4999426485dc3045d42d5574ac2851129e4fc929731735c55f2dc2dd0b0ab017c7b0de56c5d96eb9a5e1462be1522a8be5bc45c63a5e2848715f15f16a9883d9591592acb78a95cc4585ba1647825698abe42cbe9732724bc8897e1574c44c52f48c42c6b2f50d09d15d0de262a28cf2249e89b0ae8894c42be5d888b1a3252523c2929292a17151428a44a62b385153116a444a13540a15d49890a25419e88a8a047a325e90d2d429e608ac94b515252ca11945c5383d9164aca5aae142444ab098a22595233b527)))))
(br 57
(br 152
(k 9 25 0x13a4f8b557c9f9390f618a5142dcb54bc27c55c60d3f10e5e8a72fc11d2f4b75ac4e429d2f4ec2f4544b74dc2f44fc29cb51394bc9b992192338264b50b54e51d13714e4f85f91d1fccf024a3255f25e5b88b1522344d85391e1ecb517e11a6789912515f2dca722e52c5a8d12c60ba9c8831762fc58a1a1c4428992740bf27e9286f1423444ac9f8b5264b70bf45c20c2a4c931c4d823c439512822d4c917e2164199e0b8952928bb272a683245f96310a5a897a7221c4584fcc94948b85cd3f2ec2d845ca11066389b0b522e6784ac9c9232d468aa28697a19e324ab92b18e62847888a8a2464e867a36494ed0c92e26aa4e27e2342f44fa2e29c11e5e85e885a2e9f93726a0bd4fd1d2dc494c5045d2518a5148597a9383142d6a5a4a474bd11d18a8d99e023c9f2f5250b745c6791b0cb2c4bf0cb0b716a5088f3542d4ed1ba9082d44746596e26caaa5e25c9b84d98e23a504aa94b27616a58895a4e4dcbf08323a6e86398a6c8e5)
(br 142
(k 8 23 0x2744a81c52516a39417a4a8c73046c91e067a42214658a71020a72d49098245c951da365550649da2f47281ad2f2b64ec479553657911718e68845c1b96522a1844bc565151b22fcb509d194b71621d446c9f08b96e64814f5851711e5b89091713e2429c88aa7e639110b74bc16a5b9152225f8cd8bf11e21c4ca365e84dcce8652d45d8b119231c8505ad1727e908aa2fc4e8650c722c3a97a17e588c92363446c91a17e4544f92a236768e52848c85a8e537428425e438574909392649f31c4446097e494688ed19213267829e6389f48446c5e99e4bc3c8bf10a394b108da6e33c4ec908cf31c31c4704bd152364ec9f0f61bca39365a80cf21c9f1251165f89b2f45a8c12740b51da5fa8e5d98a05aa7e6786088729c4fc4389f53c5b89f8b72fc6dc56d7706094e678ed4bd0d)
(br 114
(k 0 0 0x0)
(br 162
(k 9 29 0xa397a04296e0bf60cb517a14c37a1a2652f04f96a6284e54f05384b3253f13e0c50871d4bd13f14e1dc5889f4ec31535222a399e0bb2dcd50524b7256265350b533caa9392222f5370bb30e3061ed572567681ac3048f4945081ec1320d96e2ec9787b51caf895a161d48f14f0a94fc638b120d250b7284224438bb45c4a89b1252225f82745493d1062649c91e6797a19eb388b89297a688539170c10c726c5085092a18236846cac9172464e94e16e29c4a8bd1e466c888bd2a4c90649823385d8ea0cf14e2be8b84e8a75c4c920c0552744a992c688503047717a648852d4324d10bb14e22eb78c1a9e56cab8a795717a858d14e442d2b4342a433c5e91e2fc142638c922c3249b04198e4b8bb2566285f84d94b236678ab9472d29792b22e222919da0f66aa4e09a03a91ebc8638d61c452c9183243a94226d171174dc55d1908b8a927c4d8cb24a1924798e0a127cbf4f40ca09f194a787523d2533cbd05b8aa05e99e478bf22e325250771649d02dc6793222e4e8419522fcc597a4489286099e45c950c94d44fc2fc2724c98e5e84f8bf46c608678639328884c84c97a9b8888bf18e9386796a067304a1196628304a716e23c4fcbb0bb1dc888cf354194648c50c12849e9da375211390772d44281325498a18a5098e29c938bb17e3440ba5344696a16a4e96e16eb284c9961420d20de2d53b13b16ccf11b16e6244b94d18a2d42dd2519e9386890a11a2844298e25e6599225e344ed0cd8afac2494858378961252ed2f16320caa897a565b9390a94dc4a88b12f27a4944393e32c4d85b85ba6e49cbf0575554bc5556f2ce25e494c929e0b727d370c912c3b835a7249cc70979251da4dc9f0b532412a6487146c20cc10832dc3a99e5ea2a0b74bcb394f22a4dc4589b12e29c6385e90e4eca385ea2e3541ecc5139374d9)
(br 52
(k 10 24 0x1392f49785aad2678bf04f99e6293713717e9a8d50c11922d4ed0b70cf4945e864949324b50891b4338830ea2c64689518a34428488a562564e4bd434324d50c90cf20ced49c1da32c5ba6a27e689552ca4645eaa20c13b444423c1accf2f4aaa4a29a6aa4217a29231cc909914e17a5a84dcbd22416aa6a321272f4d11214944fd0d2dc0b5264538a92d21b4b713a31cb993b0b727d2f12f3b42644698a17a21429c4793a3b45a84088d9922d4c50c9464cf454354554bd3643144940da214a93b49a9391761425f86096eb4862aea344494bd1aa24a3144954d1aa3b44e45b89597e8696a0d149431cc50d12725e83045ea5627e2d49a94909d304c90b51612f539434494d50369823245a9da9382aa6485b8bf13e5e85491e14e27ced04797a4445a93a16e2ca4a2849a853d353546ea4214216a9292f10b09d08d2d549304304851521824345aa7614e4a84fcb73442eced0b70b7345651390a933cc512308d356979270c7127192cf93913e46c13e54a6e24a978288a90e26144794921a2a96e0994bc9cade25e9d88c8419820de6289524224e928b733cbd0c719265a2a1252f4628dd14e6cb521a22842c8890234cf22e4d4c92542fc494cf314534d50c1142524628939353541fc524cf4546c93a0e209d484bd85f96a14b484a90cf26c6ca4a17e4a8458b52846888a98a5e827ca909ca4e2366789f0cf45432cc72f45a455d2716a32c639922168b8939a286807a6089d484c684f98a2f44844eaa22428a8b53b46eab218e14d274548d11425b8bf13e33c0f213223c8912a9084488e1642246109d19e2143c8951362a46b0cf304554d91a25e85f833cbf4945e98a06498e27c928468d12dcb502dd1911e4944f932344ac8c508f1960d60a2cf96e0fe8d9372841749b07933cbd12e16a4a85a85b9923149d0950a1274a74545a432521111192484495630ea4e89a89518a4657d050a42aa85d3540de12a5385ea4a6786796a05e9422d44ea2a29c5485a89f9825ba5e1825f8d10bf55c222678b496e16a0b5304a7222344c90c95c43454b0cf192102538bf58c3445a86f10e29c5ea5616e91a4e12e33c324b72568ba1a07f46c10e33d1b26a124c10c125e8a85085498a1a28a8da1422ec46ca90a924e6285097e1924ead21825a864a42768dd60433c4fc67a1a4d49b84343896e1d4438c526e2f4679823443145a8679827685b8869a20cf16e3450d0ea608c50c526411a305112ca928ab84e4b70cf3050d18a544bd0a116a55ced49c1da60827e8b827cbd17ea7aaa19e47847a4e15276a4a908dd0a93542a419e9d9822dc314324b70a71366087b2d42dc4bc9398209729cc927631c234c52842dc68aca0b52dccb4542f48b8d53656d)
(br 42
(k 9 21 0x2766794710d4bc9b8aeaae2ba7689290d13b3b56906085e96e1825096a17e2d86a8b51dab4a4e09aa365248c96a1355956913d30449d3914755d3f0831926386385ea5e1426486393f3042f5271da8a86086591129a62864a6a1426a83b9113b46ea4217e2dc3549d13631c6e9b221a34420c648bb0d52dc2149f0b74ad690629da2aa86aba21a53c5f886a5e4dd3902f50d1aa3b44e85b0d55755725609596e8688689235476ad208693a21a5096e264628cf1aa3b4b50bd18320cc749c55431c264b72f44f49f0678bf4f45b8cb58c3b52b0ed222928c926a2aa5a8479aa375210cb061292434b28cb152494b70c533c2f4ed1373442dc9399217a63a2a17a31c4d52722e374d965404c8d126e5097a364328892dc1b25b89f49462858827c6497a0c25ba2a2d4c713913e628ae9621dd2511a2f45a88a92a2242f5190bd324cf04e85b9b2264a68c92ba5a8d113e31c67a6a1921bc8d85ba4a22c688b50a9142324678608c70c222c8897a17a68a4e8682dc8882565b89b19e8687b2d44289949c6ca2e11e1425b8929766a8938648bb17a27c6d09722e27d5715752c2ed3f0a91243f868a2a18a908b53b46eb02111314444ed0ed2f46a85b85b94221a5e85b99616e3193b0bd1ec6796a13a33c2dc548cf43416ced1aa2f42f46aa7208f083284b70b61bc3d8cf05ba1a284689192f4b549c4e432cc516e304315250b74ac6488baaa1829a8649da375210c916e33c76a2a0a911e5b8bd18e4546e8d53656d)
(k 10 24 0x304a117914d2fcc51214644a8629272343145b85b15209b30423c5b96a314bd0c54442a46288f19e134a912e29c4a9120c226c4a86b1dc888cb0610ca17a62875265211a20cf2f4428d124e3051b0832566c93949425e29cb51270bd5bcc719e0c91449c8bb3144a86285b9424e48d8cb1822046c97e18a1a217462862a42a68ce8a85b8a913625c2844d8970ea648c512a17e3449f2362221529d99e14212e5b91145c1ac4a85a83598e2fd150c12a455d1b2f50d0629411424455d26a324485550a9134d50bb8a74545a4a911b4fc192b4a4e18223694aae13e2a52508a9194bc4c96a16a90890a22768dd0ed0ab9da464a49251962f4b51a216e16a5f8cf3044bca3aa20c52fc67a7224a4bc2a4bd0a91925b87686397a24a4d4b51252ae16e5a8ee608868a118a2ae7685a8c524a2dad216aa88928a118a9c8629251252f4a88ed445270ed18255c8889d8b549431c27cbf05b33c6598a15219e9397a908dd05f92a1322dc7705b8ee264b51a2142292609da09927c5d92719e324c50bf32d1509096a02ec6b2762fc4f895485252a2434bd10d4e46884c9da37517054a4e32cd50a912a16e29c8b96a1366a8c51ba6c8324b507530431cc50a13b4928d5023cb74946281fa1a0bf2d4cf05a992638ab9da5e8638628c9434494bd1aa3b511017e47a4a1964a96709296e3597a08f494c11275343253505b19e49c2fcbd09f2846598a182494ed1ba9085b8d10d12f427e5fa4a0a13149f0b529c19c6099e10e1ec2849f19e768aa9aa8d81369d96a2ec5f8ed13e2dc13e5b8bb17e2a4658ee8a86a9151ba3143548a8c5142648b10c92f4d90b56d06aa721aa548c10bd16e162628ed1aaab85e854a1a638a4886a4a2842f52f2824645953518a24a608ed2d40c133c5ba4a22e658a10cf44432c5b8cf354304ed1ba9084f8484bd19616c5395717e555470d10cf314314c924a9a89c85e96a324284a715f3450d0a128e6a8ab84793e33c9d9113b51b09d98a10a648ed047a5e11e63847ac214c23d6b0f60e24293912746cbd05ea363b8604a497a5b87685ea4ab28649968a88a8d517a3243548727651c8b8dd36421a494b52ca16e4346897a4440bd494b50b13149e8ed55c3145a98e0ea0b558c8357417e33c5ba4a077494ed0ed284494cb0679da88a4226a4f476aa224e4345e93b1273b4b084699655d3f06397a17a5a85e85baae86862a2217a90a7213a304d504e8bd2dc2725e8c533c49ca709f19e24e5a8a70bd0fe5b8af9a2868659aa13e4442f4cf27676a3627631c4392519619e8592313e19e1425e96e0c931c658bd4bc3245e85e99e17a63892a42938979da8a85b9171622548a89297a344629b2374190ed10d1da355571356341da608cf5ec3b47f0a72143143fa7221a14e9794726e2ae7696a21a08f3545e8ed55c5448693931c2f48685396e4d46285e4bd30423ced2d5270c509f15209b1526792b0cf136939172f42ea4a0ea544508c530455c23c9f22e33ced0a091a494d54844bc324a10c946c19e5a9821825b8534b70cf4941ad2f0b70cf49d1b2f433ced0c932d150bd0bd2dc648d53644e4dd10559)))))))
(br 67
(br 152
(k 8 21 0x2a433d3925e1b4ab88f1112fc6398a14e2fc678b70cf2be45ca58c52b22a4a89924e85f88b15f51417c55cbf45c5058d14608ba4a5ba5e214b78c585f92f1645494b14b20cc7092a724ac2a54133cbd1453b455cd505b97a3449d857d631ec558bb1968b88696e18ea38a3a4aa2893849547514cf08b996275510bd3b433cd5033c62a8e8e89b8cb45caa813eb98b9aae2746894b5bc8ea7a0cf2f5250bea2e868d54e53308ea6e23a2ae62abe19e09997a2a4cf14e9b9575dc9d8ae8bb2822dc548ae962324538a0a1a9786492f26a29ca29da16e6aa3614727c8e91b02049d9374e49928e629350bd49428a5e8c509946c5385e955494cf1aa3b52108b9471394bc4951d1a25e897a6a6c82c4d913a28c5494b0589b225c428a919e28c628bf51caa8b713e6e8e5)
(br 142
(k 9 24 0x4b99e4a867867818ccf29c2fca49252e65b92a51c2ad170cf1b43a98227690831ab24943b96e28c4f8a712e144b78ab09989c92a1428c82854953c4ad2f13267982022a5bcc129ccf2844f8bf1162653704bd33434329250b74645f89931c142558c71762fc3d8609212dc4ca2e4e88684e48c90d2742746f13e5a4214954cc4cd5108b88b92a869821929096213218e928a59391394dcaf85cd3945c4e463a5e12a272638c214229613c285390c24e99e1b45149c8558f20d65890a1172545151954409eaaa18e3aab25088512f49410a638b746423c7109cab22ecb792a60a6603fa2e48ca594231c6782554f11727cae88f27a33d5504a908b792f063a6625e5b92326e264a145453c11b0f41162a91b25e8a9422744a9320f28b86d24a5f97a2f218b4e44e97a2e645d0d05096e8a9a22362fced08f0d622e508c72aa6c82c53913e28c5b9ba3942769991704cd1728e909772be4dccb0c149431c33d4726e2ac5cd1705e8a39969089d9172149f24619e4dca797e9c82152518213751d390cb2be8b84e9172aa90a8a3940c74e54f4541325f93b19e19e19e4e8b11569982fd151e44544ecb113b54445c9da72428ad8bf2564ec559825244cc3969998e65a5e0513044bc5ea8e1422de5e80c2608992f250a6667810a6784ca723042f98e10a5149f2c40c12c44ea8e928bb0142639252be4c8cf2763c84793a18e6097e3b51b030a423960a30f6a385187b63c2f4588c66793b0c157c4ecada5e2ec55a6618e928bc97e3b4688e5444c5)
(br 114
(k 0 0 0x0)
(br 162
(k 10 23 0x18233c304324851124ec9d0894bc6584b80ce469825b84597e0512dc574cf17e1924aca7274a1091a76097a766799253c938b72ca5489189184a8ab4bc6794e19e468c70b712b49c530b122c141444b7a6648d170b701749d1969991b02794232c6396e978a7274b992311625c6382749b45c25e4e86619d270c10ee14e57c589732824943793a44429d3b33c14e4a88b0950ce8b8da13a14623ccf22e32c750a31961bc4f8679271965b8c706098e4588d8b10cb454a7234c943445c4e4b7053cab8bb1524fa2e9088b82552f4e4444cf4cc485192729c96e4794f13e11e6789384799e4bd6f127182bc851cc155433d210274892dc63831c4523c33c4708f554a91792aa0d663a2e92828e4c9234e41d51112a05491e33d474944ac4aca149c4e4592fc24e67863831ccf24e4785497e0b75645951d1b0afa4e52caa92328255c2b25b86598e2829c8bf06f46d2f12322c57c3249f06b5045f92345d0d0b709904ca565b99e272918c905b99e9988b2b21bc1160aa4c94218e9295107f099187494c719ea086388316e60a5e0cf1bc4c885a5693a2a5e8359252de4dc2dca109792b2dc4e89f19213e9ca1a03f9271ac954541924e94e0275272c4919154345b98e68855525137454539171426c81bc9915f4949084e41e5270a397a548c1292059304a1264bf1460fe0a9264bf2be24a12e8ba4e888214ab32c13a45c994bc2528c94125e57c588bb4442154d0c932c10a9b8cb25e51ca0a7213a36832d8d162908ac8c9025444a945c9f1250a130493a2a0834ac27d370bd49d1b15724e4785483794617e5080654712f4cc49d170a31bc4597a0cb1465e90b25eb18344a31362748d02fc8310a5e8a10bf1825884e409d4f51ca908358c9906088526425e589421524d88d02e9428a8264c128c67097a6625e868bd0ada8e44420c4793226c9184da2e42ca91112fc20c5e8a92743685484c97a8a93e6381b4a32220bd26a6385f52f59c2f5270510c712e4f8608ce1394cd6751c2a45ea5617a37831cc14449908504b2c418e8d89d29a49d33051d1b162264a69274cc8a94248421ab49214e4484564b12769289c94d24a4ecc10979474ccb289297a2654109cb5627c8c9552be094a3a2217e28c6f14c4bc18e25a3628e9c860a229b99e628a791b04f20c0a15bc9b2f4658c5121152338ab16e25e3669999b03fa664a492a2e1ec1fca3a4257c5b8ab2365d85592f2ce939aa21a344b08908939822152505498a484869612922acb79172be4ec9e85852149445d632aa88823c60a4a29a51cb099e2aa4953b16145d331551a249c554958b1aceb094d13e8a89da5e18221a0674bcb38c9554a10e22242f5250cf3149589793e8d9da12f364dd)
(br 52
(k 9 27 0x1390c51272dd330a35a49086297e17e133304bd08f4849d0c14bc16e4e55518a8b8304c713a9a8888a12a2282494bf11a2ec5e854a4226a2f4c116e0bd24e4852532453a361061065e81826052f2a4444494c117a9399213a4d4aa92505b9521c440861254d485dc5cd2f22e6497d49c2f47910a1251355a49d2fa504aa8613053906496ea584a84aa66a88959170638a95cca79271025a4222494a933c31c419821ad3317e6284ac9c93318267864a7655c3245e8508519334e46117e304538b70b71bd2f46c2f4d14343046a49197a1596051b5644089511b315331321bccf24a42c6592353c5d8ab0a797a2745d96e19e53812b46c4b8c753c4283d96e28c14e31d4f304b38314524635dc46d3b24a9c99e2ac9199215909ba36304bd10212e24a2a453cbd46cc916e15213e5e8a33144dd4d33d5f0c719222431c9d12a17a428b71022ac02898ea098a0c2265191164941c4b712a54833cbd11b0a931c478c22ac17a9996e17a4c88b2845384ac9d99e63c5388b03253318a308509326398217a17a508b72562ec4a8c914e65a5e34431c5592512a1822362b25ba9231c9d13213a428215652a431cc50c534425628c3d86b33c858ab246236344b70b758c2be958d12ce5d97a93a2a16e4549a89d36455c88818d333042e8790da2f4254850c114d24a6493a09aa8e4785345e942a785b99e11e4d5254846c9aa11b2961469385452f4cc5ed252f42aa1465e8aaae648d152764441b50d0bd494a38c93043045081fd5909b3041eca32463451514e10a648a96041426089f1a24556908513e0f65186098d2845e98a1820a3305254842f4bf3b4364dd)
(br 172
(k 10 25 0x4949089d02c9124784948f304b38224b713e304638cf4545048aa1a5e84f44a97a5081848b97a549350891251c45086092a4349a84282144a99e31cbd14e29a3b8cb454c909e90d2f4609a208b86392e42a7213e46ca92d22fc4948b89d26e9085fa2a0bb24e9e92522a6085e89289297a0a32f54118426aa88c121407b2f4478c21b830a2221a1829993d28426c6f33cc51b20c918a468c10c12f45753d1210629829293d13d57432527274494d93545a42c25095d4cc3b91123654412a939332a42c25091124a1dd210a31828a9da15222214f08f51c93893aba60a4a24a142999672aa9c81649d1528d89c92722e8684a871484bd26a0a31c43284e88d97a1ac428bf2ba97895a4e3088b0b729ca102dca117a2149288b2426492a19e1c45395216e17a266a48cb53c524c70a318e9389392f0bea822aa4d44da668d88b12f19e3595d284c1454142434549512ba5e92126a324b112521a6884cc4598e45c868b10bd17e44447a4e24a8d88892e196558c90139445172ba5a53d117275332424349f0bf45425e9a93917746c14c958a945446cbd222182324588308b692897939046a2a4345e8c244492a826798a17a6c84f5472aa324658ab0c91b21fca396e2ce20c6c97a11613c2f5210cb5a46c9766a8889270f22f49795109d46c4ec648772222c43149297a54828ca14545ecaa895a66142a38315412e69084d4a13245ecd1304ed0641332ca554ba942464bd0b73249a91b24214209b2846790d2725e86093953ca4826ca10a10a12f52715632c9d829a5e25c4f89798e0bd4bc9394912a64a6617a2746f1168a82dc4f8cf455250aa86b4ccb110d3446c84f82d84e458a7a42a2e4348a82a4851621bccf0b12fc45433c236a78aea5e8a8454cc5f90d1163444cd1728465809f45c68a7a9c828d41454454c72425e98a15219251cb70832f45583f813d2f4cc6c9766a8b4816cc51929084fa365241dd3315d2f4305153b4550cf0cf304428aa8cf0e2214a926e5448693908b01ec4299e32d4f30419e64a4e2660612844d8c753c33d2527627c4586785098e18e298a30de22d2f0792fca897a17a17a2a52f24e86a2a17a58854807a2a49f2146592526a235330c749c31cc10bd2fc17945cbd11a51ca69374842f464a2a05b2349e90d12f2a25e8868469394cc434bd0bd182928c22828886f33cc513934423c358a126a6c8314176468c2909352da26aae890a9a14d2ed271253643653d35422a1415548694d24e4651b27a494bd1611331334bd150ee3149293d3043045388f4ec2848da422f62ce455330f216292a920c1485113b4410aa935364dd)
(k 10 27 0x304304ed1aab484a55526aae85488b8cf1aa6088682ed692568886f3145886a90d324182ba97a1523145186096276a6613e09d02ad733150d1731925e8c110d2dd1726a53c434cf24a998bf0c54dc6aa721421252dc22254992344ae85b8c919e9ca1a12e31c85058a725846891b2225041425b90d1926094d2f420c8892b3b42ec929aa93844428cbd45c6389c9322344a89c8bf2566586298223ca788b8c712a4e8b70a918a6785ba4e3b4444938cf1da2dd250ed32419eb19aa4d46ea4212511b2fcc506287733cc12ca524428cb053cc925e6785fa6e5e86489389926e5e8cb25e5b8d10304cf53c3253725e638609da8a86e9153640b72222f4a90c709799e648bb15625c25c6489545c45cb71a260a1a0c53052516926a31433d350c914c4aa66574a492917a3148c8d1282264c112b05b935434a7886a9260a4a93827497a1a2f42f40c74bc5fa1a609470c953c5b8c226419e60a4a1bd1b0a106298292892a9a6a8214c51922325e8aa8bd1624ac64a362221a224a62a8e4ad273b41da17e17e768c711a88a4a3243b8cb16e4d4508649aa2f5210308c73044486486f1163381fc648608ce5b8bb13e4a8d11da0ce628bd04c98e1422f4cf5bc0c2484bd24a3b4608bb2fd150bd36422e1a25b8318b78951822dc3f8a4a5e18aa085eaaa8b8b9a4e53c59cbb86f24e6784bcc91574449aa76998678a7a6659c93a368688697e21a13a67a4a19e1824a85097a29a2fc9d1762ac48c9f0c11a21924e8bd2dd151aa9c82dcc911a11a5f8ae921152534635111330da4845bc8d24e4442fd4d4d49c8534bf2ba2ec65a2a2721425f84e4649428a9175f4c506d0c945422cbf1211e44284540f30448c484c52a4bd11b17e0de22a9299e25e5495722e12f30431c67139144304b7064853d3b3143b99e55c5b88b17a54817ca90c70fe6088893e8b80612845b98267a2a9985b826ccf16e29e8b95d28421464a9212a3b86484298a888628b734418e608c524a454bd49d0d06d2ba1762425497a2144ccc10bb49cd51151a22ac64867864a369d83056f0ce45c454bf1a2324558b10c52a4a10c1232494b7891a2a2fcbd1474444945fa4276868895095354d91046eb0209397a50525081454a884bd2517a0a6a4a8694f49c4c8a7304325390a90a917e5e935115305210bd3444dc22a4c84ca562ac64831d1527c454254c133c22ca9284485571212f424a60a2232c444869472aa574a88444970c727d3d45cc50519422f43051b2f64843048d95544425e33ca11528a9da1826a82f4750a9354d912f2726e8ae8b3a4212a769551521d49a82eccb26e1da88888a36146aa88b93a2d24847694f4d455c5a51b494c5060a5e3b50d0c121a4f44e8a91a21d49a8a094d236344aa8a39174948698a9c88682fc63a722a42a5210835748697a123314434bd304314908c1534075284c10c52754906798a5745fa6a29a5a48d9da1630c151cc51763443681891a2746495d1252ba5e90d27224a4346505099e2dc3152514e575354442744689297a4847749c6e849ca91826a831d4f16e3044bd252ba594688978c532c76a2a1ba1d4494d51424d48a9b21680de868d524a9c8ab90d24a3b428c8694d18a3549a8b989248ca09254e42f4c71251aa2d83b8da9388d9491da26a254aa89398a508194648d14343047698a3546ea224ec65ad2155252524658aba4a284c516e2f4304d5062876925304688c92c24e4b29354442a4a110d2d20c1445251693b49d0bf2f46aa4ec08355251da1da147284c526a355270549da2f5550bd0d51572f5270b65d85e93eae827a55c8b88b9994951114232c29a888ed27cc514d4e41d42ae8898a46422c952f433cc91175549a8dd4840c11742690d0ea2344e8a32845d8ab13b2a4379251962dc3b86599216e688ed4541126a8979ba454d91556d)))))))
(br 77
(br 103
(k 9 22 0xf213e4284447f264478509460ea1324fc6113e5486f02423a9525185494524a435110a349c2664c90a8b816f2c4ae917444548f6214478a32742ac8d0772541d4274833740c2114c521a23c4c89f31c12e8d92f3b403493a6491128c3b87110a538549aa0a131429a4445d264408d512a1424e9470a32aa7686a94e12a5882c81b8868c20a10ae2e93262862a4a10a4a8d54e41844441fc4794928e444c72642783693a222558b111a29c4aa3a05b28c3b88a9422145391906911e2345588e8ed24a3d8810774642847690a4e83b90d25445d11324c10c912556c28a21a5742c871494a311e3540f65198228a3a85190a19223ca966c324308c123a27ca885493228e378939da8d82149284c9526383093e59cbd88693d28a8b88b8de9c820c8d9321b10a318e938a218e514a9494ac851d1b29e379174fc132a28490aa13c928450552647b0b621a4288f0ed324a91451fc27c2a447a8a1644191d1b423a3d89c90623c3b87f152214769821bc4343487b0e2524ae8ed0ca2a42a52509f21a428608da308448950ca25ea284683b92a2a4c108910a10a6398aa880baa389521a284770c259c3252726e23211913c4b05e4fc7686f0853249383d86e0b21d47f11121a5947745c1068b87508524a3098e4ea6610d24e254610c70c7565330ee1429b8094515411529b9590ac94f13230a5eb5841820cc716b1069b8368b249c990a1564284751810ee6484c88a2e8b586399218e6087749449c6f1273b51505189ca2a354830da1d44e827c7b1125495904e8f62344a93f0fe0d50e2279062821ed2704c9524fa2e1822651d04e9171522299203d9924544793a4744c8418da1d43f8de2b61fc6e89522a1714949909ba228e84a93746c61484bd)
(k 10 26 0x22e4dc728990bd24a5a8571fc4b1172041dc8d1621824b92716b31c5388b82bad6444ed16b3241da4b828cbd0ce45c7f0570fc478c714e01853836099a2e26418ebf91511e1f8ae12c45ccb2361982b85892e1ca478c723666c53a8e0970a931c5729e23c538609da3253b13705fd331334343fa2e3648a88b9da2b8b111e978374728ae4bd2304fca745cd505aa4e46c23c23c14635406c6497a9396a4e4658d91274552f0fe11149c6a8961dd9b12e0360ee198a723608f0eecd91b51c4bb6625e222938d51ca9186a8b125eb584c8a727e3b429d2f1929d81849387f1325a89713b12e315390999628884c89d94690824a224b53246e8c532c29cd50a316a1fcbd1ca8b8de1a23b405951ced13217c9798232c20c6091b22a1642f97a1fc4783f96a35472823d2f12e2c4518b52be48cc91ec0ee8b8b517a16a638dd13b0ce29c19c9f98e1ca8ba4a26612c918c71ba394a108f13f4cc5885e82d4c52760c73154711e53d334e42f45fd3914e0bd4e44087919229cc74843f0428b54942725a80661bc992469c84f2f472a2e3244948f1ec07f28a1b431dab11a1bc992f4338106214c72846896a4945ad3b17629c19247801998a5844590a478d12d4c716208f31cbd0f629c8b88e8bd0c72a45d8b10b988ead6628ed45c2d4638a91762f54714e4ca669780791424286d1521742f82e89b9a2484672d4648418990549329797a638bb1620d25382846498e3882d4c723c3b8cfabe1ed1b04c8514979528b98a152588d123a25e2721fc9081c43d90d2ce5fc851524bd4524a8b84ca365e8a71213b46e8e54440ea1fd15061224a38449521e422c8508523422d1d0bd4341423d88102257b2a48c97a24a0895ec4098a3683d82e84d0d228a3698a1523089097627a58a6617a3a8629921e41162f4c50e242890a3a1452f464a1a0bd5148d45c2ec950bd344538dd32c9f08ea660b52646082044c90d2a418a99a221fc5a92527c1fc539112144ba2e3649389f9271271823644c52129c45c9f0ed2664bc4f8bd23cc906ea424bc6a8908b114e27cb5090a2e6489b832c9f26a495332a429cc1097365551330484bd27c6098a18a8e92724a29c5a85393a09e1522d49f24e1dc29c7f27e868d506882597a3f89f1626e85e91e9c893a2a394ab))
(k 8 19 0x8e93223c5f83a93a25c508b13645488e93919c0ab4442accb3645b8a312e2a8444d920ca389f052c8309d5acab8830a145c6b0f61065495b4e4b727622c2f42a47b1164f82245086123a2f4369552dc549560f62ac1ec548a687b27c0f698a722acb70b624a9d88b2d42d425e4f9526285b8354a92849d85b9563441025b81e4b7116418d118a4ecb5222b489c8344b71520f65a90a16c25c8b1560f622c558a31dc9d81ac45812c9f2f41ac458d21163bad60a31dc106988692d46288f1ec2dcab1551314e53b55c23c6282153126e2ac688b29629ca2206b2146288f12e2ac4085e9628e8be998e5)))))))
(br 142
(br 82
(br 139
(br 101
(k 10 21 0x5f8a49821820c12c5832aa25ccf84fd6b564304aa8dd2fd530aa8dd27214698ad6ba8959372725fc5accfaea9d89da5e17a1a22c46d0a34c49583784a84393e5e8a8a5e2c4768538970b231cd10bd264912c204289b57cc905f3444f52f4e46284fc6f12f31c4bcb71465a826c9c8bb4f421a2f93728c09525c648ab26eb5a7e2c40be4398e2d22324f49c93b31c5da5e60a6617926eb593b1935d49f84bcc90974f4214ed1393446289b95d15d4bc4bcbb12f4e4c113913912e648a38973044e4d15d44652d0b0a5e4dc5196a99a8a18a1c40de978b093f17e4a87113f18e29cac814aaa584254bf0e23253d14318aa49822d42144386115613e368a70a794e52426d3f3045b82797a1824fc36a574c10d61166294f2669789f31c14c3046388d1ccb48bb0da3b4bf1872da4fc2764997e4acb5284266a18bc8bcad65c4b084bae69e860b0618e1b52f1732d4968978a9a7e9b89f13f0552f4558b528cd14544bc0a28825088d08714e268638caa78a7afe13e4185f04fa9e17c4e4a70a73047d0d69e85a44f4a7a725085952422c4f98a0c953c488638d627e608c51a2928a18628b1574a885892f4e53109f374d91ca17a1424ec3e88d1020bd5a4469263981bc439822ec5192a2e6869310732c407305b31d43143584bf12d1923146c93e0fa2fc608a118a9b857cbf1ac2f425cbf51c30427cbf4fc2fc21d370bf4eca395f0bf4fc4b97713627c9502d44888529c3989b1469f83086d1374b46c93e0be18d5f03992a5f962c18aa84a84a9225e8ed24a0b7254d11251a2588c29252142fc538c92d450cd95d40b2538c70c525c2b95f0b122a4f8b704f99224a608a798a364870974dc9f2f617c4dd3f2fa5a49686cae626e4944ba8e18e29c2e8bb1060964f89b0e651c9fabe17f50c5dd3709f17ca389b28d8309309331c6b0b109327c5b8c712e60db306492209f2445393f60c608932544dc3045ec8753c29e4398e61c10e9b92b51c2ec454a716e4a89b8aaa629f8c60e61824e45d9611d44b8488c10e45888d1434545197eac8c18b698e04f4dc524c71da65cbc9292a24c413d2b57c27c1f92633631e2797718ea79a30bcaaa53c5150d292306b4a7613b26ea494f5cc4ed330aa95f2e65b58316a4e4998a895f4c53f4bd1b)
(br 141
(k 10 21 0xd131c25d3b0970c5164524c724c438454d127c20cb50934b424a25a3895d15f1454ed3927c9389b2f425a2f8b6102284368450fa4ed3724e494a88812649884093a4b41ec3892207b284b507110217ab08b528c5244fcc58c728e4992d0a4a6e574a394221a51d5515f26e6285cd3b24ea18afa4a608628913020e212613250ac22045aa2a4b424c66c8a8b0b025092d096a2a30250aaa10e2847d05954f1615ccafa4e2e69da1a12724c3f98a0d206f1cc93494c10c12ed9f2fc2d485094942125244bd0c097a8a85250d24a5a92d2d64c4b706884f83096a57c508ed18a3d8870b618a638a717ec18508a727e1f45a90a24a6c89290d03883e92a2928692610d1f46309392a434bf04294eafb0631418ac198e0bf8b65f90e18a4b9822dcb113904f84a97e5e8a310aaa85e8b48e292850a622d41734eca316e24c2dca125a13a16e969621462cc993441252f44d8b328c2148714229c638929626485b9b2ba85e8a109717e27c27d770b526c214871331bca309b97a2142c54f2dc494988951a231c2f48a8910914b426cb510204193e454bd0b64b4c928c2dc5d0b71924283023c88516a5b93317e508960e22f4274d10a32d4538bf0ba28418a519624984948536449452496962594348930f224a6c8951da314631610a7165614a4a865a453c5255f2864ccbf93f5544b44b8c716918e0fe5383f90e508519a22dc126629552865fa6e0a395f0fe31c7929c518b29065545f8a292a146688a28c73152530413e5084dc6392606e509821264e85092217e284489622d47682c493145524304953442cc3049c93124e2c4bf0b73445b0950a12c4554c14b418b4e5810b0b024c4bf0fa3042741f5a32dc2fc4926626c244c72f4079284c12142fe9285f3647b56412a292b4a5612b5a4a7942292388a48a11b2af89d8a11f4969731553142745a8c110a0b52845e850ac25cc96a2a302688b9a722922926287d2e20e627c9c92a142302628a298f2e68aac2276524d160c2845e84f9a22926293b16eb7a6e13917ea493f0b51834e5ab2aa0d15b5751397045748d04e98a2f5511b2988ae8b509f17e284539334e4292a28e217a5b81e4bd2140184af94eb784e97ed28c68b12e268d4518a31d490a72de31d392664aca79821a55253b1611810932c4a78a4a76276999822f5554352f)
(k 10 26 0x28610e1433148c8bd2622d4c71b2142358950639a2538e54bc4546e8ed0b33645ac6397a2ec7286c9393153d06f1b21429b8a71ca3446e92e272040a5e6289d97a8a931122374bf0bd2760912f45d41e4bd17e8a86884608127c6112e22aae85f8bd4e42fc3106884f97a8a89717e4c4408b10fc1191c440a4e2ac438b617a5ed3f50c07917c20c9d88b2564f97a16c4ba660bd4cc8a90a05dcd127d3b0694cc0e24c53b2561921ec1c468ad64ac9893e21c4d97a292638ab4bc1a25e8b50be9a2629270315152724c48c8e23b4b58b51225f9263942c4388ce9a222c0be58caea325546389b17eb58ab2924e43944ec4b9a22fd3125696946115156272979421569684f94312d12d4c48c83da86b189c85fd331ed8b29e1cc27a2869c8d64dcda95d4540b30c2b99315843ea7204313ca11e4368a19391fc2629c9224b44e83890a5597a2d62622d64b4d14bc538bf2d443426e4aa86139564b09a20b993128e5aca1a721ccbd4f45aaf61b5266244bd2ca214b48aca922d49392d4ac4b43696205f5aca48979312acd90cb89893d53c53d432f4238a71625d82153325a6e8e52dc07d4acaf8bb27654c868de28416c1fc4f5652141bc3f85d92a5e8cf97f2853305196910d5cd7f12b1a43d8a11765f89b81ccbd4f44dcbf4545a49ba9e2ba2ecc08b989507f2851513f252a783889592a4dcbd0c527e4dd49050a925f89e87f1a158c34587163146a4a760a713cd91470934ec35e5f867cbf1ec5b97f1362ad7331e1732a258d3b176565871735f462cb98ab4fd2750c96814f1b227a7a29e3f9420d94f4b79331462dc6884cc8a8d94f55f1f414299ad22ca50c4f4a14dc28a50a9218e1e450cb994212e4cd373142e65893d4344545a96b0bb5f4b49372fc96a720b24cc13f29c428bb0f69d88b0bf5ac558b089e26c2fc7f2844f4d10a10b997f55440a5a16a93a322aa2fc4d8ab13b2664f493a3214e9b84fd5526ed78d11f41835cc27eaa8954549987f29c4cd5f26e07349c5aa32a184ec4ec93b0253857d271bc5e8c1ae61fd0d050a324dc284239192ac4589b1432fc286b18bf1434cd550aaa768685f9764385d84a85dac2a185da3225a9b86885094f5249685f2aa2869b9192ac17693a1a5b860c9e95129e2ec3187f2726353b1025acc512d0a129c50c28496a3253d3b0a14dcc70a14ad2f3041432dcd90d14bc9881f4d95643645d9620b1364850e225e29cc112a2fc5185cd430fa2cc648dd012e609192c45593d62c5f92f1464981c45a4935252b08516c2d25152f12e126ac8a49462fc3052b1a40b32ac688731062563587b02f2ecb719b31c244bf2f42ccbc95d0ae8d128c12e519822ba2ccbcad216228cb55cc214514628b9a862f4c14653b0b11a24ecd949d25)))
(br 145
(k 10 25 0x4bc928b50a285fb3a5e89314263c23c5f8b78bf31c9b98233a17e93a5e12f24ece8bf4fd1909d0bd4bc296b2982374182508bd1a2b0860a6e0951514bd1914224ab28b0a6e4c53360415d4bc5c41453057d1915955d50c4bc5bb0e18a305a31da8ca921315949389bb0224ca4a7227e50d3b05aab21b4428c132c2622cc7907a24a3287d11a2d4df013e5b94f50c9c891374648c11a2968e505b92a0b71e4712ba18e0e25b810e2a98e2c25b93216e9c94214225e26e13d5f43d0611d53712e4f5612842844b0bf524c705394227aa4a4e0870e612cc70bd4f4938a2a921494f497887312204a716414e508e20a4a8a5f92a0bb18ea1897a6e2929e8712dc6f9820c725e5099225e768e512f087142204a48bf2649384f44bc3d0962fcc715d29ea498227cc506393b4f44f49513f16e6586082d4a5b065c45593f32c9385a96e18e9685a97a4cd2f345150508950de18a3ea4e29c6f8ed25e2865a828462b3e5844089106084fb025e4b6895454284629965252f2b29b8c916230232c9d92d29250cc19a249498a360952922ac5e89e8bf29c2ec5f856d532962ed431665b8478bf4ec31c52cb764c2cc45afe938cb2d64942964cc688358bca925b9255142dd5d09132c2f429ea48bd27a17a4998f49c5f8cb3052f0bd0ea2ec292a587533a63c5e9332569793b1962f292a7e0a14fc588870c129c4a85a8a4982182508b497a9784fcc72fc564970a10bd304b888711a2c46896e0c10c129c24cbf574628bd16928a2fcc28c553c7689d9a217a182588bf2d52746d0d0869251a2315330bd27225c538c90b1214628d151426613646cb49514bc9c89b98a1a25898e4e84f88508f1424883c93a2c4b713713313731d2f3044dc9797e0b5ade2dc284bf1da9b8d12965d4ac81829b8cb17e6393313e0ba46c5f94e4ac3887d0c12dc768ae8c71a21425f97a14e64843832c9931c4dcd126662a5e8a8344c71621c43e95b12f2dc5f92b4b434410e47831cd14bc3e8bc98a2fc314ed122a18978c70912d21826390e1821d4b10c11e45f8134c10e2324574589a21f46293a11e14e5fa8a0c91f4c290a8c8608afb062922c2a284d98e978aeab2182a88998639a2a581bca71da5fa1a9385e9be39511)
(k 10 30 0x26e2d4658439b21962386c92e26e5b8e513922256caa94f27a2645589c92928626c2644f5111fd370a326e9289702861ec3e89f4e4790b516c5584454b0f62ca9e90a3942145aa5a6e8d12dc608cb10e4653314e2fc50ca793f2666388894324a2fc8c9334ec8a8df02f458cb30658e65085e94b0258e658ccb1f458c4c88f3441f468aee5b9b211c0b31561b87328633e279962ecb713e53cd9053997364609515a44e8a30a19b24ecc39775140b352c4d8cb3645d95b2768890e052c5d8cb17cb71430bebb89b364ad93b4fc16e5e91113a3045d95d27a4e42f54f30232c9d8a724a9982dc37442aaa305432da29c8895b1a25252d11116e9b8e50589da6f86f9112fc08f0a291e3289f06526c5f4c54944e42e9a21393444eca593d4956d14b2aa4954f0992622964a44fa8611e52c9883696e10e4d9a20ca5e4aaa4a65826c7929c5ac27ca7a4ab49b24b49b95b27e3949998e0638fa055b0e6c94e3449997317e9e94b2b658410a16e689b23245e8689821a23e865a7a544b08df17ea18728d14dc3884c98a255150ba96a063b4a96aa25bc2155d0da1e4a58c113a395194bc08f0fa0fa928e508f344a796e24c1f49f0b751c23a5e25c4382aa6c8b1192978e52fa4cc968c124a57ca394e584068aee5b93b1569789312e51c4f9254fc5f93708a94b10e9792d26e2fc364a7266888929be4652b0dd1564ecc18c512a56419b374458bb276a194b2b69784c8bc98e1b2a18bf26625e5b8ed4f49b8524628dd61c4f44d8dd25a6893b16a4cc2fd374e431cc5855a86a792b13d15907d4f4c11220dd0fa314638a757ca38930c54ed911593442ac6e95f1693045ccd14bc4a94b17e1c4b8a4a14e2fc5b8c51ca1a2a18728b7276bf85d0dd286614629652ba3949918228a92a321ba2f4978d11824e49e9490d24dc499252b64ac9d94623212f2845e95d50c9c94f2562f24652509ea5e50c9312d4ec60aea12d26e688bf16e2666e82ac645692be6c94b494314a115d2a24ec2e94525a395191451824e5490d94ad11099a8626e50c6897a28c2d49caca17e9294918244495893276b091549c4e42f5450bd25e10a52d45145244538c74cc49c6d127574284a48478b72f46596a2229d89391111e4e8c12568685b84f98e09f09f4dcc734417aafa6253c9f8a38a593727668a4e2a21772dc9889b27653c9b9425841224a4b734409d25a688bd2764c51110e1f4ad94f31c2847124e97831c7517a2745897e0988d94bc1eca310e2c4c70f22fcc515f18e928950bd18229e1fc5548717e29c479271612dc1614bcba92d2b25e452d6d27e5b89709316e5f9274ac49d4328426e9795516a3649f028c4fa6e6394325625c9386c84c8954dc9f8979465d428a95a4e0f6a196e68824eac866ca12fcb752409f10e2f52f4dc9994924e50cc50c51824fc0c128c5089798a12f2848716a0f6304bf4dc9f98e0d14dca74ed150574444a48a797a5b89352c1654ad5f3065fa4e5ac2be5e8b15642f25f82f49c96e0a8a7660caf93a638c952c345590971ed3f05a8d117a9f8b70b121c9f087031a4e538bf17a2222b629d3928a122478b50b532c429550b4ab660c60cadabe29c9d84e85b10e306258c660816aaeafe21cad8ad8cb34424d4f52cc709d09d16a5e8b12f21624396e97a1a37d1b)))
(br 77
(br 139
(k 10 24 0x1221614bcc91ca13a0cf3144e90a1267684f8c921a4c40cf2544988d25e488f64842148718e5e81d46291510e1e4428f625c688b318e3247694213e2f44b97605e92a34451457c4292a4bd4d0f24dc6489d8ae4f8648bd31c4c5212d453a3608c9224bccf10a25433d1510e04b2360de4bd2110e5e97d0ba2049f11501a4508bab587931e24d2f10e1661e41e4b531c2d64f93b0612f44989518f33cb9a420c21e4b13145384cc939492d42d53912f4544c52114e0ee5587b19e0a12d4a4966162929da2864ccdd1ca4c8324468979320d22b8670c51bc4e8b52cc9687f10e12a4b8a11a21dc768e504e90d2344a8ed0ee394408871325389083147933c3e88714e2d44892d13a16a688ed1ca588564494c931c3793728e2aa0910e4524a11061424dc4b56417c484989511392844506915c0d2508c20dc6946f08d4f4c913912523650c9b95513c494c751c1bd2933c2aa6490e1dcbd28c29216a434969214ec348868fa0f2324950e22051523212a869261b44285729c1435cca725a4e87b09d24a4f48688d2ac19253853a1a4b4518ab0d125a2ec4b93a438a10813145e82f490a7e1e4274872be2d65242f41ec4f01fad65a89ba364945392614246d591029784389913a314408790bd4847f02a89ba2a4f44f48d10a5089096a13a6349ea1a6485e8be63825c4649d1dc08d92f49c93494a48afa1a27e8c96a2329688691a102524c50a721c5e9620c8946928bea1a2e69788c828cc92328681548d97343411ca32f5270a4a360c928cc89750c92c52527a9c85e86497d43442a664849688d8254b29464cc9088521a5eaaa09094e5945192a2ac9694945409e0c928d15155484bd0ba21411427e9e9494542ac852424e8792845c49d85f49987727a2e851a8e26eac921284164909560ee484b1314cf30450c2e653a2a28614f50c5da422149f1151153249708706892e5645193d2fe8a8255152625395154caf84388c94e27c3b4974b44f4c709308ca5a5394303249529c9da2a18a2ec17a45a2a2864292d27c0c94849525a434974fc05097a8a8a311513cc71761dc242214488a11469f8c125caf8908909162aa5d8649562c41849127d871ca1a213d0b54346f18a648870b517c4c8908a33b45841bcb504f0ce5396207b2d421a264588811bd3f1730dc62a5e2f4204244bd27e638508c905e8c262822c4297a8a85d9212445382ec97a42588648c543451c6d1a21767693e99864892864a1a4886d0339624844c8a110a768a309697a1cc589a21da4b9151153042be8694e12e6280969f92f29c1b87706f61cb509113118a454a11a24345384c96a204c746ccb)
(k 10 27 0x16a2724cd392864ec9b93e2545dd231ca484990e50bd2a61ca58a724b44385ea960974dca3a86518918a326250c4b82f5332969293b23c2147285e8e52656104cd392624c89704894625c8f24a4ed4d27e2f54726e2d43d89b90e26e559872ee24c4b93b26648ccb06c90e2d4929330d919b23ca593703732cad92551c51c9b94648d2f0b58974dc4bd3324a5dc72a3209f0ce54c5d87b2de2ac4b8874cc499470e507f2f449a6e1ba364648bb13a2ac62899aee9793b0e548d11048aee2744ba1a3044dc688c916a2cd1b097a225388d897a6e8a85e8c9162344344598589da1a25ea2224a25c4993b24654ca7ac21a24954d0ab50c2c45989093d17647847abe1b223c3f08f0674e56108f534244a5a8653c52d3f26408696a244408c925221c6891e768bd09d2c455a5e0d13b49d8c90b52f4a30b546c0b12ec524b53b48d9150ab4346c86c9ba1465e85892e314648b31bc17a9e93708f1334349ba221223b4648b10ab264338934943b434458a4a0ce88b2610a2724cac2086a2247a9a16a3b45e8f624a5185da3650c771821232862464bcab12546cc11da11a518990951da28657c8c8a32d47296253a4e0652f4628d11272422348d897a1a5a825e4dcc792729e4fc5e98a908792642344c84c97a5181649909946c868044499154188979968a8e548c304978c928e0cb48d111849389d12f29e8d88f28423d252f42844c8c91a251809a479372642f9664382447b3b453844429e2652f1f4a394221a13d454969271191f41952127e5ea46364688e5048cc12365098a22a4bc9892511546c8c96a21a538585192364448a9da4984bd2305aa2a44444414297a2a4948711108aa6e438b52624951b08d87d4544294724a24a6c89e4649f97a1e42d50d14e3949f31c514142262598ab12a9989997a9c89990a146968ed13a32450cc522a3042f44cc4a9820972c4538790da21427e575833050d09f94f1843e899314264c1a6e2621662c4c51824343055d44418262a8e3b51b08a88a97a2c45e50d0c74cca486494e4c476a364652f33c1da25e8c96a344df))
(br 62
(br 139
(br 101
(k 9 22 0x3464e44cd8b29e13d27ca78bf4ac8d96d2f4928d918b2d42c4ed1ca2a246cb092b2a68684884897a12e6086098a0a718c6896a10d304bf0a11923b421cc11222d416e344b51824e43048717d331b23955f04e45e8c290915182628a716e22a5f8ed0b72d45644f897345430c505fa725e84e4c125c314254c10a118221cbd4541a28a9ad64c6ca7a09094e4bcc92ca2f46c9850d9315311ca1821925a8d91ca928488b11a22d416a5eaa216a60a1ab9825d2b0a6aca4845f8450aa46cc28e51da9892f4b4364969ba0c716e5a828c4f0a122a2541353d24a3449f0ee13e51c8709f2dc24c24c4b0f62ac3987713d2dd3f2f446c9893d0c1494bf18524a2544c4a73242c4928d13b42c46489990a1568a8a792f3045a98a375370d29822d4488bf25a0c125e1824bc3250d05b2d5831374b51b5740b5182c89621844a843462aba9793d0c118a4ba6618225e4fcc51ba6952112f27e4dc2144397906ad43182cf8868c29798b08516aac82f579485330874ac4ac999314b49285e92d12a17a2c4c11a22c2304c509129a908ed46d8105dca3304428b50a113d584248612b217e218850b22ac348950de54413cc10b5344bd04b982628ed45555)
(br 141
(k 10 21 0x928bd03e13e678931822723044292728c30428e9297a49c988d10c116a6285f0b5434c704f97a314770930de438554869825ccc096525a364a70b9a725a4ed0a696b2be4cca396a5941bcd92dc25c9d8b11612720bd585472f29285cd611392f42862a263b224dd3b3141736449314326e9db764b416ab49b2060ac2cf821a2a5e46c9422c22d46298d13b25a608a1895545ad13918a3644e9794c416949d9f26257430416a60b22205510608b55449c9625e50d2fc0cf4c42c8992fc4b0bf24cbb8850931315acc72f44e8a886126234428c9d16a204c51da29c494d919213b3142aa6292d1421464a99e0a314e2c8c72ee2154309d97e8686397a324c102aa434c129c3da7e51c3255f07b18e0ae3083b1ec3987714e4985a8ba0f63148109696a2f8ed13b3243b49927c17c3b43d93e4382e8c931e678514b518a1b4508628f21c4968d913a0e44084982daaa51c24d431022aa9b9825f962c18679a22c42b90d1da10e648a10e23649f0b525a3646898e17f1e44a84196213e488488870fe254a302557728c488b133c688938c7284bd12b05f1461cc3b87f5ac3196618a4b84294e05e99e9397e0c92c4bc8aa9514b4a288530259412a5953928a5444944c5652a25a97a2626c9150952da4349893a5b8aa8588a10ea9b82de4a81eb0225c5faaa9589b93a2c22f43a89d0792aa2d5651b2928b98770164a324ccf3142f49b9a2608968d91422fc0bd4cd430bf16a2f42f4b2a8a16a3452d4dd9f068b3e3b45e8d94c42caa19551421429993125ac586893f4342ca4a84a9152f44552d05b926588688c131c31caa90e1626ca9e15f494585430d918d271ed590574a7aaa0a34e4a785396a5557314f3653112a4b4b482dc95093049ac25093916b564bd1925e45856d1da2765149c98a0c55345bd595cc2b29c8b729e28a9d9a22aa4ec5754f4b43069c9814c53709f94d182585732aa182ae9450af8b151430555604554ae85fd5528a274a79829da1a16916b544bd1375bca7a569781e42729d8f60794dc990b553c5e84baaa6292d1b2324554518ed2842f4b704196d0732fc3897a3024689d14e25c2d4d91da0c20f25189d16a554c54c40933145ea6e4b4b495530521)
(k 10 25 0xbd3641b24586b27e5886c92f12a4f53b2562ac18e254930b12744889714e1da162648bd2ac5fcd9256938e50c524e21c4a8bf1ca1622ac27c588c707913a5f8a709f14255ad6394344ed0e53753905e93e13e6c86c97e29c558e51da978d916627c259732725e89d102284728c51a222aaa94709c92f5cd3112122a4e46c94750c4bc408d14dc494629da4653b0c512f2f472a564c8484b10b10b150c349255ec454ab24e4ac0dc286678f217eb586795627c4dcb11254fcaa8515274653b139058c9f5ac339161ac5588aa563523b8958fe22a4e48698f27e9d92706f2b224c87037ac64ec455431554accf13d21a12a24e2fa8624e9597e03b08ed980f24191512b2543712d2fc1bc675acc788716b31d2f0bf19e9297a0ab2762742864dd3b45417a8aa561315352d27c9385885f31cd1085145314ed1ca5184acb50b313e0b5a7a388ab1e45650d027a9c8f25747113916a938958ab2aa8aac20da4c85590d27a4bc5f9220d69882c255a7a0e2988c7484bd12d2742acb58c08852aa2f56116a454a117325a5882845f922484559151ec24e5a83222e9624e52d0b2a7250c3097a1334e53d1610de8a8454bd1265cc9c88aa5a2c293a5e688b592510e6c8e507907b17e5a858a5a394dd2dc4b49088319e0a34f48c85ba8631c92b3e1cc29ecf92e11560c3152123249486ac602f8c553c8696222a4b42545889315d5145f0e6434b709b91924a5b98324218e25462962b18599372642742792eb592704b89eaf64a98318e2d64b4b12424958b09d17a2c44c90e1264b4bf04e94e1252fc598364a72a231c4b5192d4b104652d29d7b17b12549ccf14327a8a8588811924f44bd334342722aac597e5ec998a316533c6c897314324b597a4589684dd4522a2844289d16a5b82f4710932d46294626e284cf0acaca92862a422c40525744096a434a72ac1214f493862a2a2d5911a22cab4828cc094e4cc9f93d28a8c897a5a5543220696512a104a2a1a1452a249c8aa7a062a7ab99156449c8b9a9e6145145088aa66aa8b51553444f425d5528a8692d02c4bf49c49ca736e1fcd2853ade33c4b89996b28a9f92d4657f12f0974849e96f0695714bcb5943455371652ba16a9c8c70755a46493d16113d5a5451b292a761460bf58458b0224eb288a8aa97e9685652d5ac2c22329696a554565156441425f94513b454afa860b16044ed694941552d44e850a323446296b286302afab2998585692a24553d13b18133d2f0a30aa11a5642be938c8a2ac496e126cf85bcb74bca3842a5a2c4bd4acc1)))
(br 141
(k 9 25 0x5a86593b3142d4bf16e099296b89b32961e49398328448cbf12f17e2dd55584bd1da9b959454588d9192065a9e2aaaea9628c7681e4cf0cf304c516212712331449c9b99e4ec33c9baaa8a8df28e5f92150c1614dc6398a0cf315551dabc84f8608bd2dc4e8ed15f314115554bf19e3b46f8a74bc2c23b46ca2a17a6789798a325852f225e33c9a8c517ab69474ac2c24bd331372fcaa96b0cf574266679552d6958df16e29c554ed44427c1372e28a9510d65ea9625cc19591621152f44693512e3144ea220bd29e25e4449695f11a9b96e51c2f52712e56458a5618a2d43c9832b22c4c71be6880cb9552dc93a965095105f895a5e5b8a78bd93f0ee68c53d375542f6aab0e67851a4e37cc12f20cf1e433d5104999e6098a8a8ed162324296958df08aa969b943306564589a24a8628d91a2266314bd18e4d4a78ed27e17e5a8df4c449c2fc27e6c88d10a32c5e96e25c53abe27cb592319e51c4a8a349431c274b30c953c5f8b51a23045194b0b9863abe1824e59116e5889716517a2d4c7ab22542f44e8ed0f22b2518c933c33e17a3996e272638972fc2dc304555512ca24aaf95b31c91a969f8254324a793a5b8b50952f42f53b15d16a1426388894e26a9184291117a4ec9fa965884392360c2c45a89c97a21d5905b97a14e2745a8a12c4bf14b18329c4b88f14614b5dcb70b529aac831c918a72ba5e443a765f9263062d2ac82c4bd27628cb51da0c760ca888f29e6082f53f0934ec5997e67a4e1661332f4c704797a32cb515d17a53cbf12b0b52c4a70ad98e5a49f0a117a44446851511274274b51965e4b71550692d4a597316e28a4e44d4aa895304a11964445e992162514aa9da18e1965a8c117a27cd14bd0d)
(k 10 30 0x27e2961b26e95f1ca989452aa4845ac4a82dc519ba60c9088714e31d431823452d26a05897e6845953128e1311626c8ab2f6bc8589314e4609714fd2507b18e2a2a585ac4c8e51ba6ca620c72866c93f09889651d4b4945385b0bf18a2d4608bd0dd1ca2f4a396e31ccb14b196458a1956979610374b714e33c639472429f9352c25349685b8b9a7228d3125ead8494c714218e9882c4aa95f0ba12d252fc558cf4ec54c0b14b4c89210ae605630be1eca7977126b58b5a860dd4b4b99432de97832c97ac654cab0b11ca37c5b8cf32254d7b05a8e5166555a11311cac68508e54bc4c4b113a324608c524a344b7a9656c9da6e28a1375645f5434e4b799109ca86a585aa9a37c9292109b92521414225d452dea19315ccdc84e4b115b142156b58214a11ec2148b56490b3a17a4dc2e2544852dea1b1e604374a18bd16230468a5a0ab29656c62a864952f27632d330559ba1ba5e945126b58b71923044e8c51329b98719e574768df1a24949d8275251ca16e33c9b97a304509611a21b26ea5e1662f4688c91623046292f24a29c4e8df4cd1105a85ba5e4eca688f2224cd2d1be30472a3205e5252dcbf12626231447ade54ca394f15621c0c1554af9451794946888d0b724a5e8c536443a5e4b49b9192663943b4df19e95851c9c98d2de54431d454bc678a7a7e0b74fd4b0514aa96e97a564dc8c9332423953d097a8a2442dcb513a3044393d14e4ac63a1a0bd28ca694f27a4e42dc9285899e53c66d3325e57ca99561a21a255896925374b08af9534dd111111264f428c999531624bc9e956868929610b5222254509732c2b493723243451a761ba0f613a58a4a2ca50d110c50f61d8a71422542b25b88710629c49a6e0934dcd1047a2250c679614ec4948b14624a514c28e51825c4aea322be9e849a9e17a0f65ba1a2322229d95f29a4bc9e94f24a434538c116e14667956ad829d692224348ca5606e96e4bcb52564f45150d13216e68911182574a792552d270979b23945a85f8b515633c9b927314689614544c4728952c225a4dcdd0d105896e5a8ed1922854305a827cdf2c4d11322dc978c714e2fcad8ed1922f450996143344a58a712a3953b098a76594254cb1baa784c4b12424bc5f87710a3952b06f8b29594dc32c24cb527c998870cb4b44b89d96625a5b92f18e688a10df3b4648bd554628c127a04f52f14249c4f96e13e284cb0bf12125e4c98e1326285ba725e8810df27a4b46589d13d2f45585e85b8fe0a1aaa5b93d1964ad2f13d4fc26e5b93f49c4b8a70992fca1099314c11da39416a9785a9431814dc6396e0b74bc9b93b49c06b674bd4f46f9a28a8276a293912a768b71ca2d44e899192304394bd49417a21d2f26e0991421225e96e0ca97eb288518a4bc594b097a60a4e05b97a43863b169284949fa662fd3b0689374ecdf1ca8c810a2745aa4e5b86381565b94b5942f4c749c5f982182c785ea4a18e2dccb0b72661774cd2f4fc14e938bf0c75ac92a768685589b91528e1192f52721a29cbc9252fc2fc970aea424f81b8870a597a9389391a4849685ea2a12f2aa5e49b97a508929625b85152f3442642c4aa93e24c4bc439564c4658b737c13a1569793713324e5e96e648194b110a494aa92d22a7680992752117a2c4bf10a4e427515266628e544523)))
(br 67
(br 110
(k 6 11 0x14231445d2d1111328b8992b65e8d118b2fc911450a117e2c45ba723c845d3728648ccb2961272ac50cb117e22c32d4f1650ea2145ea2e6c8e5)
(br 114
(k 0 0 0x0)
(br 108
(k 6 17 0x2fc1565e86b1161ec9d1562cc5ba5e13a8b8ca9282752516457ca188f29e4bc5397d296554639a222e23ca10bd0a145c751170a129c4785b8c72f4850a49a24c49a9550e246915)
(br 139
(k 10 25 0x5548d06d21a139196869152425b88a93e1c495058a8a51893a324c42364e8cb49409c9025b8bb0a227c45925254588a31962449888d2142749295505b8e24287522a1620de13a4987708da1aa496e1432dcbf1651492c490aaa2924c92d1962362ec3183f89ea1a648174c925a21418493176aa86493324e5888d8588c90849691508da1a5bc9092d10aaa8b20520f49929c43446cb72cc9530403197329c29ccb1666492a2341fc9798e2fc14e304a78850a718c3c84d27446cbf1960fe46c6483f8c913c9085841ac42a5e244c911b0371ac7f2741ecbf254b70bf0fe4c8978952aa5886593e1d4a10c709796e2aa5d8a318e2cd150a72441425b8ab30413e508cb4cc1464e92f4b44cd0d086a8a3044a91a1823a9a20961961461214cccb12c12d1b1554949f19324c3f832c46cc12845186b63c46c284334bc2f89d92b04aa42454cb0cb1ec9281eca112a1fc9684c8932442443922a2751b2fc1222549099618732c4951b0bf2745d8c151c3f96f25e0c119646c928979061425f98e1962585f93a2ed8f11b2cc558a30be1384f8a11622ec598bf08d850896488d111b2c4a787b2a62ac2c4bf32c21412c9f49497812c55825a364848a93e1622787f1424bca30831966081c84b09c32ca79251062fc9356428c608850ca2364e8bf166464388951a22ac6f0658aaa5a4849f0794544a8908650f22548a8ce242284988b346c4547104dc55284c124a16632c8532425aba88d8234b323624c5089d22aac8ac90d2556f139037a664ad6f28e9e855a421214dcb4a565b4a29512524dc50c8da42aa9732922929892504292a3050d10625a6889092525646c31ca132c594a9a7aa788693924e53ca98cb07f4ac6ac4e53313966c4357b093982958cb5d458427a35a728a84aa5a24e122a7a360ab4e48d895af61cc86848996236a7ab2af886832d3d21a46d333263222666599329e29e9092750c45446d4f4ac095344ab16629ecd91924a4e498873106b182ac2787f2544c9760b620c5e4b98231965745988366c1ab4dcb9956142ae8b996620dc52621562cc2849d1323595908313225a6893926232cbb256a9a5e03c84d2749105b2644844854525a4e406e8da2a5088a8d622aa98508f61226597e5b97a1322848d82793311b27c908a312e3448a8a125a658a704896546c5591525a5989097e7684bd3319113d4ccc195925e2ac4ec459290792aca34e41464dc4a8971769992517e4e88c89da661fc2d8a31264bc24e20c9b932639820c113e5884bcb1182a28aaa7a65851cb12b24bc13e18e5f895146a383c9da1462144f8bb196ac8695591841764f8972b228cc909915f2157d4e41925e897899184408bb2742b24bd330ed28d73029962aa82c45d97e17e1fc973051b14704e9420792722545d97e27c769320c238a3626e2aa2749f28c12e265371566083b4a39320771e4a313e15625c598c21621564b9820f2192519272f5731390c70bd27c8b13b28c608bb12e65a4210a2844e850a363444089917e1bc49864973126d085549963c28d7d04ca7a13e6584d12613e5092e14329227d550a12f4c70514639428d8c79661425e8ab34228c28cc90bd32c2fc408ab30537454c5)
(k 10 32 0x9d545272e6554af893a722224bcaaa8a588c9024cb116e07150c3c9550d12c468aa228e929390b25a49514709f4948f16e24a5f81a2aaa9650d192f449405b1a2a19624a8970d12ac5fd190b129ccb0659a221453a626f865919166514ed0575312ca4e4df2a251492a22284608c918a43463816e344bd50c2752f12f314768a28ab042a8a344b709d54416e2554f0e2126284a7071344c143429c214991da0b1514c50a7344434c14443b4a4a7293a4604bcb11223044b8b718e3252304b858a8e6f92718e3b4d10854c5432924652d091891a2215b14e33d1116e5893d146938cb2969b82aa4b4950a397a53c988a3996a58a71da25a2f476b2228c264a98b72fc055551262495471475145b97a3b453a4658c9da5e6f8cf26e314869274ac17e0cb94f2c4df50c5b95d18eaa93718a29c2cc3149b9622a29389d29e254ed07698a9e8c115d32498a420cb0a2996869621969585898a3442dc49c63812aa897a9789713e37d19053c9537c9b8a12c413a2ac658639425e85e96225c4dc9f11937d1109d29c4bc4bc5598232c5089714e16e5889f43414e929591252f45b88ca5e2848893d2624dc2ed0d13a0c14352725a13a639a209505589d2f52f29e4b4b712e27c2745e8a1116639921624345088f25a344ed0288b12a25641663d88f196a298e27490939315234cc04e932888cb24e2ac484638888155371374bc1ccb71430c74bccb0f24c93913a27a999421420aa3149916e4cc712f403f96e4e4429325e88113d4cc4b89f2541326581fc9911625c62a6e1c453c9792a09b9424c8710b7254bf304254284b729c26e4bd3d0a75544f89e97a31422cc73247680d64a89e9765b8970ea2744f8c71da166629a20952f4df48d1504c92728409594e4cca133cc105ea56aa85e8a74bc0552f5611c555452c5e8bf254bc9334dc2a26794309d25e508c70a74dcc912f0a18bd31c598a313727c4dc2e8639266782f4bf296959326285b8a109d0a64c43886119e28c508bf2f417e6784ea5e5389f09c84d4b7274a726614e1829995d2f226a30a5e6481821855f274498af99218267a4a0bf182679273150d1be1927682dc53c5f8c71272dc4f92349448c6126618231c37a5e145304a895d29c10aa292f2be274ed1750b749c53cc714f4bc32ced0c129ca5a72869372c4a385e8678484305594dcad8a3a569989ba5e49c5f98a17eaa94915557417a99a621bc86860c97975214658a311e1e4214990b12844e9da04acc1524988228754349d0ca1c4428b11da538df4451b)))))
(br 72
(k 10 29 0xcb09d9be4bc908a1a4e5a86d0b125e4946f93a0cb0d22dcb525a4f45097e2144689399224a2843a8714441424c44a9252745aa360b726e8892d0a383c80dd793229b9510eeaa8b7254ae89d8aeaee0714454725e8c8aaa6228e4bca58aca6e2dcd137c17e4bd1949c22232ca131c8d8cf2f42ac31c2546393f2dcc10ab16e24e4a8b53240b712a938b12a2cf9312f42f49f06f16224e1272a25a84ea4a4ccbd16218253828423c5097a4a89fa4616a5e52f09516a588c65b891a7606f2f49f0bd25e688164bd0bd13a418a116629c1464e99213a2dcd103d93a5a8518d60ca16a6096263a3616e4442f409d49c658c72f43a96a5e4ae85b94f494538538b50bd31c2543da4e27c5b9628d97e868495451270a792a2c51b11b32c4984b9566086081cccb2c45186113b4f42726584a982272304a14ccc90c10e20e28d82422a9822868c92508d0aa38a8a13b264498ab0a327cb29a20de2041929c8612dc5d85b97e1669686915627c27cd12541424c43b96e2ac5d8b317e1c44c8ca2760ee9689326212a49499a32194b12740a73045f8c72745888c93232c750958b2a665b850a3631c498ab2144c4524658a12543c86b0a70589262ac65a1a27216e938cb2541652d16612a17e5b886926508559a2608c58b7a1a3452513326414f2924c4a10a127d2f0a49552dc10a5ba862cc2849f2543585b97e286588524b897e284338851492dd0d1328d8588a482c549304c8899996544950539964b45986b0cf30519027c952c52526212a32cd13249096a23649424c46cc38f628c4ca7212a9088d92509508e43492892ab251a4e0de162498e61662649682c9462b8b2434a69312864f4ae81dd330851c4a30f213132d2f0a32fc4ccb31311669c8389324945541c50d09f89d0e28693709d164a392d1375541ccc92543453104a87259a3606f555210b50cb164a127c086a722a82a90a4c4ae81e97e5192124e494608be1421dc2545097e4bc1e4670d62362549092d0ea3884bd1b214608fe21a1bc6896d13d27213343446d492de4649eb724845d92a09d49c39846d0d12a465b917657490a8a16f099574592422ed550bb2625ac65898a722b24aca48bf25e256aa9310614dc51a3612a2852168c2d651ca68cb1a24645d91b2541648d95d51416a514a8a3624eaf9531734cc8ca1a0b298b1a2620b2ab24a92911b2fcbc92f27ad1a4a0bc9292a22ed550c24a84aa920b2a364aa4a4649888d8a320c2552f27a12a1fcb3214b704c8de07f3046583c8825089f086a3646490927146264bf10a0de274518d610a4e45b8be21a9298e12508555445892969125236aab164b49b835842aaa5b5bf254368938b325a16e4aa3210a49c959254f42cd3109324e0f217f20ca331c31c4a87b2dc53c93b4613323649ca35dca133cbd45c37c5553b0ca1549088528a4e409548c979be46c465172425a91111b08f02d9626588da223284289a0cb2c49543410a329550aa1621944298325a4844352f2d53110d2429e8464b513b2549d06596a2762c4651271e44cca327a13499121097a7624d0d0f62141968688f10a8d9310cb25a8c9920ca0209929c92a22eb48990952744354522292846ccb28a4b48c8e219625e868a322216a8c94222e0ab254cb08f4bc518c7344ed00a65f86329a2acb70bf2be8b8a709931c1e4328b23252508f2841662ac4e88f13e9297a13a3a88d04ea2e1d44686b18e52c979a208eaa8853641374445884b8bd16259a662fc2fd2f0bd4944dc5091732c25a4dc8b97a2c492a7e19611e598bf051a6e32c8b97aa28a3832962a885e93211e688588bf2626c89786587722e969252d42724444e52522c2d45445a9662145089556c52c8887b146264678b516255a4e6e8e5)
(k 8 19 0x5f92f1426c88b98a1b2588b316e2b252d391e49791115631452c610da9995112f0b72545994b15612a5e8d911e494364cb2d44bc4bc9c8b31165a8ab0b32146c9250d9444364cb12c0950ea4bca14e423cd904fa9616c558d924a5a8aa0690b50e64c91116212f2d439942ad89705a96e4449995152c214ab1b293823c52cb112e3983f8478479261a420c952d4388972dc8883b4a12146ca5a28c17a4dc5589750ca692f2221c458805592aa196a40858a6e45d2d0558bd2d527111095162624bd0bd2d4a58a1a5a2ac65a7216a32cc509396a6884b9b22f8e5))))))
(br 82
(br 147
(br 114
(k 0 0 0x0)
(br 100
(k 9 20 0x1662ac26c3441d86c92a22e628de11c5084351b20c0533044da2e22e378354952ac3da9e1171a226c6f0ea0cc9189329e28c3d85e0189624f42544d9462226288545c5f09286f05f4345181c45f4442c485042a4aa7a2e1ec5587e1564792e28253c498a9aba3649980d80db3662c9586327622e5d84a9161ec22e4556f3065dc45c42abe26cab0afa2ea982546f51c17d2325c8709b0a990e5584a92210eaf83f1b22d485a5e09a21c4545b10b2ac434236478791b22868aa5e888979620249263647d2ea2741263e89d0d2364998b225e4783e86d12f5a464457d1767c8d89191b26d2f08b8de0de4990b59d111490da4a8aba7a25e25e4989a07e34a1a0a1b3e9e9352665089c826a4a23c24a8ba5e50c135230d210e50895a3224a5e48ca221624945152f1424649595946c6ca5a24a4cc4cc97a1a8a98202768ba1a50c21a8ba32609312369788c93124a2e8ae88ba32041a1a25e369262452d1234d4b12d40956353f15154c5a84f1666a94e11e11e2c28ba5e28c8d91108b89e5b4c1116978d1146224a493714344450c688a746d150bd11514e5252f22e22e4fd2d46445c48d3d4c40ba9688d9624c4b51114d423c37826824c8f1161ed0b16a11e1c49b4bc4bd4305a93d57468a7225e8b89f829c9da2e26c3da5e22e2f8858de10e4798217a06f2cc44a2e26ca306f16701e4a724d2f296608608be0792d4a78f614e5241f48723c13c57c5f0d11bcad88f28d1b4340b34ec43825e37a76428c59168b87b2b652c1f4388730598f69783d8931bc4b89694e8584bc37a2e25e859821120ea22c3d8872cc5e89794326ca3060a2ea785fc9bab251c8b8d129625c4d8c114e28ea784d8b317a224a346c46c5192f2b652c9e87b4fc0bd0d1282af8ba27a4982ea9612651a164640c28a8afa1a53c8712f4448f494c7)
(br 93
(k 9 25 0xf2434c10e622c9d91125a2d52f1ba314558b110e214448b31bca19570214b13b41454fd1709b1623786b12a21c2f9823646e92e13201bc5d096a8a4ac50a7a8b84b0664a448c3c8c62ad0d08256403f16432a1a4388693d3b41c450c65079435250d906ca7e1f92a608b529c2ac17d2302685990a4395f25226421c3f15611121c5f16a36491a5e6a845c6e8419823146a8d925caf89da7e2cc9781b21b4364954fc364b110e4b86b25e1f82c46c9391828b92305888520d2f0f21746e8de2240de978be3d853c2451703c8e22469989114f12f45c39906448de1065084192a10617a1341a4650bd1c429c58a4a3786b12a0e2514a13041e43796a12f4949e9b217a48c1e4438850831ec04b29d170d618cc10bd28420ca94bc5884196a3642f11921a22a434bd17c53cb393f3546e96e142111182a295d0994f49a81b523454c5029c2c69689a2551707b284135253042da1a0de1820de8692b444348609428d845cc508d2849691922a2a4ed1111173b42d8868f6284b116a374bf)
(br 149
(k 10 20 0x4541465e8a74449c8c10a311152c5a8a727a2548c9562224388caee11121d472be43428c28d250e22141265f824ca31bc559821792825fa22132d38a08a70a74957f0c121c2055711104f55f434628bd22a608ab81266097eb48bd49411129d7932a2f45a82ca2d54730468a4a3652d05a982be86294516a3645ea821825191e04794e156ab8d9304518c525d0b05394510d24a598b53445e8969463142226289514e3b42f88525c222378378c506292e298a112a565111454944f50d27259c5a8a129d7f01fabe2be4b8be69c13b2ac971265182040b2af92e2f8a32ce24d57304a183b462a4a2f418a2552517a4545652d12d2c4868a195759cc153c2c29293122a13955c8c98a262464548a298a4545a92d161494a312d2a25948691510d22a49462946888969da2c41a4434a281daae318a10e610d25aab862a8203f4356924c5a89102b0398564995714225d430969690cf926a287e438444488de20c1bc1bc6d1522544082f82c93a55d1112c058970765188692542cc12fd1702585152524c21d352fc59c5a44341f5593044c892a82498a32be2cc24a4c84952d2ce45459c2595f434c11b3126628a189328cbf0b49823b46292e2ce2544c8a30b4a2a0872f5250c1434bf66d171110cc0a2ace608ed45c4c8a911e15929cb52962f4598c62be4549a93f11ebba3621a2be8b82ae8694545ca796d28e50417e215170d62ad254b445c4289922a8c84345fa2e45447a220bc8b28ba920a32fc55c871321569e89542c2d4869170870b22794209895628e2d525059a4aa091945c2fd4f06f232a282440d29c97f24a5f83f13117c55a2e9688ba222324793f08d9110b549450a2e5dd150830a1156ac93315713956445d4f27eaf88ba2216a59d532965dd0d1252822225f94f1312aeb38a0a7e8597a09e98b43416d2516a8b89ea2a2368c8a48ab9592222f8950be2688906d1ac5a835886835a7a2f83f28c17c9506d05f2d4b105f29c16c5988aad2b3a2e041a622f96716621c54c970bc21a8b9332c62d42d48d8a112c4f57c0c15648a84892a1674349296216a4344f45c4354b53c53c53d1506f4349e8bd42c43496a7e10610d22a1f55f52cbb8b493d0ab10e9689516a8591e68857d25364b7)
(br 156
(k 10 26 0x68d2f2624944fc6896e28a2f4304a496a4dc4b5312fc6ca1624a16a0c611eb396e25c59cbf4346ca3611e4fc27967222628438b496e25ca4851a4a2fcdd00d116cbd4fc4595742c62831a4a59c6c9331369e86c83647d13f2dc2dc6b4943645194931497838896a620c10f29298a5f8dd02ae8596a162a29822ae635110970de42842d69060aae54c42cb55cc2ae58b165b827e8597125258ca988b1362e64bb4a14cab885a7621ca315f4cd0d0518d112e4945f8388bf2623045097a3150b13631699a7a8b8978d114e25a4f42dcc7053a1a4fc9291e2644f4af9a25bc519592824dcc730423c979668582684983046393d17c4aa5a1e442ca143413a4a4c10d64c43053d1bd17045ca112a868991025f8a904d0ca589230b144417e1e50d1124dc989251625a89290b25e21622e68d252fc6881665ba2e13142cbf1a210a4786386f49445d234f423c5a818437a365f81bd1707b1465f8f232a45c2d4bf12a2e6d28aca4a96a1a0d61428d9312b650ca4937444bd047abe5fc9f89527a6c8132479172cc928b116a12a378a31171414441d86b2fc2fc973746a9220854340f2868d116608518a60a4a4b5171b21a24bcb517a185494494c10bd12530496a161822f4a19234f40fa62a224d414262a1a18a444b10c12d4bf097a1a16a14e92a163646291e0c545c2b26349317a858b528215f0c118aba896b2222c4d96f45c26ca327a56c17e5657f37e2b24f55f0bd1592fd6f0ce92631424d2d6450b49415f4950b27a9b89e845c5ea7a62a462160fa4e95f4d4888284c8a2e1429684bc9e9a28582f48f2d44445a9620f262a1a6385e8a08d111e435672ea4bc588b527a1172828890d2fc4b9ba3a826a1833053b1111835249d96f1420bf2de2dd9513f61cbd4bc29c4fcb70e268a1a8d83453b50c46cc526e0b38b78a795956d2f4351b3224dc46d314b49e886a4a10d2d45d44fc9b9a25642f53d1590bd23c51898a5e1bc9a9665b8b102c50d2d454d570afa1a2dd4509791654c871462f4c10bd05252f2d453c2844996a584519828685ea7a5f82ad0d25c6c82853d21a62860857c3452f3050d0c126413b57cc129c6c86297a17a9882f53d4dc2be0873053d17a8689ea922c4988d926e968184588a497a4a46884797e5650d26e5a8c2a820a357c2fe608bd1663153d0c12c457c47ade9298e8582ca9e862a924c50b28246c31668a5a4cc5a8a726a91888830a499331363653d0d928a639413041422c21825087d0ab34466c8314f71cd196e2fe6389b4f4bd14e0ab27a1226895f27e46cb71362c44fca19823646284fc37aea04d42ca1a7a336a789dab2638304c709350c5b89518a2c4348d925d2505b97a4f45f8b14c41b2588bd1514b45192f17e5a823626246ca30d2236448a10831744a97e4944d97a17a428ab0e225c5883723c9912fa2fca3222628136b988b4bc2f86394618e5889512f16220c4aa5a21c0f22f89e92eaf8c1a9e59c1624b88718a20c4a8de1422165a9452ae2162924e9575a42be858d2a92968c18a12768897e6089e84e81fad24cc5145093d2d231ca993357cab837a224ecc129c24a544bd0a10833444ea1617aa994326613a1e44295615718e5150b2e257c5151b3045882a260a162ac28cd10bd50c4bd332d4b7435171aa2b624a24a4293d2ac6c87913a1251564383450d4bc4a96e2765a8889621565189713b21a5f82ac4a9662c48b37459)
(k 10 26 0x2e6b093527a2dc4351922a1692fc5ba165d4c109da322768a88ba1a0de21ca31160871323051952c5b95b05f9570bf2f53d14e2d44a451a1a0272dc8742d2f04b9522144c85faba2165a89785a97e6085e90b1333051514b29e4c49b9192dc4353f02fd3b28c4d825c5f8b75e45e50b0bf43435ad21466284346294929e4baae21a42cb50a32ae16e96a6222c16255cc116ec5a2e365250a70c14bc8a8a9096a2e10d3052f3b46e84984da2e454c50872f445cb71b2888514859172a23146c86e96a989611172dca78c12360a30ac8fa3442fcc50bf5e51b0a35cc314314a2957304c38dd1a29da2e34ea988b0a99464ecab945444ad93309b52c28a538b512e093304bf18f4ec45cbd06097e5ba1692860842d5711728c60858a8a22e39a4a53c97a7a0bd494494c513b06b27623d110f65f85f88f4bc494b514556c2fd1b0d12dc45c9784fc45d2d27a9d94b2b654cbf305190ed28a2229696129e1829493529627627a67cbd1f45a8a94b4598b11a23153b0b51e42d58745c45d410a0a2e4d95f06290ea58968b53166ea4a1da50d2311124aad818e1412fcbd4944b8a11a28b85145f8951426094e3144792926a4451b0ed14618a928429ba0a337476a221da1666e8b112e29d2d11718aa280f69da4a2f4a598224a2cc688c546d1905488716a1466085711107108b2f48888508f134c116227a688b30c1314c7024cc722253c519573045886910a3749707d0b523c5f92f16653a4a858eaa38448638598d92864c45e83796e928bf1252d41a24653b12f1568886397a8684ab1618b29c8b45c1061c525017e92a5a59cab97a28c8914e0b24a898898a5a304ab9a228429c14e969250a7053a5e2fd79146ae9650a3524a898212eab853a222f50d42c31cb282fd2f09729d0d18b494a19194f404ca5e598bf21c2ce5f8b328c4b9ba04b4bc3042f52f54c4984455362c6acc5a2e0c122d5b0c110a46410a43a222c44aa767685089494e2163d89711614e498a916a264d513d13d45c12f4b48897a514a7a1608723c3589528609d91e53d0b2824fc4992f10b1a4d10a74445884b48f18e2d4bd08f17a2a4588652222d44497e3168ca4a1532fc4448f12f14925a22d2527625a889172cc2fc6f14325cdd04797a344549431622d46089da2e76a8e119344a491729e0de2fca089f85f95931cc10bf45c254b109514668a4a8d82dd190539563440bf12e60ae64653b0538b3a7625c4bcd13045f8524bc84e8ca0be268538e23444a8a13051716612f524508519a24445896e06911724c5097e16c3058f1665aa36868608a788b27610d3046f06f4fc30463a5e25e598d197e8b826a222a445cb50af8bf2368686b2c4479194940d386f574c115645c1e4b72222540de6092e4c42dcb317e14b13b0a712a8b97e4bcc11666151b11b0d61e49895925e5a84296286a4610a13f2fd251322a22369682fd3b49446d31434ba892aba0d146c928bf5142ba5b8c74f48897a3642ac21c46ca712d254b71421730872acb729622c3591e14e5a9aa12327645cc104288b9426084d126438438f22548c8a90518de254478bf94321c10e88a8e15624c8c89548c11e2544190e8d97a2965a8429252c4ed5c491))))))
(br 152
(br 114
(k 0 0 0x0)
(br 141
(k 10 23 0x2ec2f4958c91524bc5d90e09ca1a27226c4398a2d4388ed0f28b8688ed2149f09f52c1ac554870d11426489931c354a70b898e1b2438324c74dc9496218e12d32c5489d0e24dc6289924a2ed1725e5f8df0574bd1a22ba7696a17a54892aea1aaa882fc911be3b4688b14b44b4768df4ac1667692d14e2c4438bf1aa37cbb1b213e2f445c8697e2646288f14e4946c8d54e40aa88545d2d1854349297a2c4b888688ba5a688968ed1be5d85e860cbf0bf4945256745c9f92f4e44e4c515135427692917365c118421c978d11b20c724c4b86c9391aa439221b24b44f10d1e42dc6f876a2e95824a214bd21c3c8df1da3446c93e0b73443b44b4b527c488c51b25888692d0b53b48c8b704290e6a8b114e3646f97626e31c314792724ac13a3c88f32427c9297aac94b2325149a8b3a1a31476865893354515751be438a091926a2ec184b515717a768359a25546ca5e1da4d43b49d045ccb27c4e4c74342446c94e2dc6f9621a84349281a83e1c4bd10d25a1a5434968c2515392e22ec5897e2ae1761da3c8d545c5649796e1592f45d8d1192314658931363584887907917a4f8c931c53822e4e5372f407d45cbd4b49f12d2dc9aace18e6294b14e2a24b4ed0b73546c862a5e4380c527c969a2324c714e10d4bc9b96e588df13909123227c51485a4a0c2868992ce5c421ab2a5625632d3f1be5e8bb1625f896ca88b845c8727e6a85d9061da5a848876a5e6889f18a364564628b118e1963147908f52c4352f3241629692f18a4d52b17e4682724ec1a43fa5a26ca2a2e464978ed0612a28682d50d1dac6897ae25e84296209693e5145a811a5981f96232c9f1222f89b45c27c4dcb331c4b8092ae28b90d67c5f2ee5b9a235421a9c94513a17a24c8588713a4f89cb1a6281526292d12ea293519f4345ac76abe4fc4bcb717e95885825a9d90d27c15c9b0a910a25c1b90e13e2a427c5489ecf84f92d31d171170a94345aa5e25e479925185184b448d452f4958bb3b4224bf1454bc9c8a91922c417a9c89d93933e272266b39655142cea29794bc2c4b38a2a5e2755d45c5f85c4bd3b50d04193914b27c5f8c94b4b28b14dc45c33e57c9795213e64a8a628d926a37d11)
(k 10 27 0xd528e29c4f93916e2b2928a58dd0ab9ba05957cb7192314539452e651d3926e48d11052d4729ea298e2965a8554d554494863a324ac6ac9c8911526dcce919119644142514cb68c5141e43fa728886889c88732c32d672dc1c4c70c70cb0324cb27c5151106525d3d13254820ca4a8a4e98a0c91912923f8a7162b386285751119f32c588b759c9f06497125665991071106488a713a176a880f22f96757c53a729e93f43409f28d672d416417a9ca22264dd05a943214ac821c852444c89d3b428a5453d355170a0a4622c6b15f21cd51523445a8dd1472f452c524d54cc21d3b0874dc51c91857cd52d62f4a9876a8e4dc9d89f1a2a597549426e299451a229cb127e05ba463586490e4cc4f93b1620ba5393f43432c444b326e1225e82c53b1662f4a593f26e4cd2510d2dc649461450ed1922c48727a4e51131c09713a5053b2462a4dd14e2e25a8bb29e3b49f97e12226e4f8a3a7628ed489db362ecaa9631924cd1908b1960aaa6e4895f1562dc54a4a2d62969284f8a58bf495472f42fd6316f09f16ea39a216b4dcb18d120c9f857c4949b97a63863a7e9c8559aa14726e3193b14629c559928582f51112e4e48690b16e9581225997a20c4d93f1522ac4b8bf1392da0b6aea16d2a4bf6346388518d0b610e2ac9f92231c20caf9491fd391594dcbd13909c97a688a928cb70b72c43444e450885051a726896e5a84349f16a648ed0593743443442d8851925883255f1062d43784dd5f08d1069f9591366886892e1fc20c3e81ed6311a688688598d22f50b27c344ed28c17a5197e9285e427c3445084649f1c463a7ab582f90e0c9a56184712fc5597a0bb1754f45493e29cc909f2c42766c5570ab214dd1811a20e2548851ba644ac8bf2eace8ed0c916e192378c717e5a81225b89f18e4fcbd0b397a1e8c917e2c46657133a3662ac57c4f55730a59c9f8bf244694854342c4b54e41a2438689452c42c4519921a228d751530b71ba588d616212e51a1617a374bf494cb04394e32c1464fa4a26e32d6f02a53d14e27a3789d18e60d0d3240f6b193b28a2b232458c4fa8a8683d159464b10b31673245b8bb1fc05327db32322ac27c6f09f1fc0916155f24a27a4f9371364385141f56f2324f8488de1fc4d94605f4f44e98e5e82dcb313b21c6585b9626e82765e8e22dc5c45148c97a3d85e99627232d230bd2741fd2b1392c45d97e17a4ecac92b17612b2f53d17e76a222a213d1fc14e488deb782aa918bb4f55f1334fcd545d2d08f12f07d18e6485baaa25c4789797620c9c844823cc742c58c648b1ab22c49ca2e3149f032cc917658d171734bca0955296a78b99374fd25027ccb1322f5174f428e88a6a2222446289716205921ccb0589964f82f555196859ba4acd906585d85e92227c3c89752c57d5948c5193d25e08702fd2b08b32c9c90e0ed1e49793e919332f42f4a393b15658d370aba562b89714e07b2f45592b2dc17a5b9372c629c4f9660ed4bcbb4441e46e96217e5a8614bd4a42fc5d939494246272272afb0e4fc14b444ba92512d28c590e6a38a581d8632444592f27e58c94aee10e25aa3ace0bf61ca39410ab17e9185fa5a10e51a5608924aa385ba5e15f2725f92f4ac9693f15cbd16225c53a16354df)))
(br 162
(br 114
(k 0 0 0x0)
(br 139
(br 108
(k 6 11 0x1a24dd3d17a6893ec09a25a491169444444c94944954905b89f494b504ca6e26e4f98a2526a82ed2f2ea3446a967142a08dd)
(br 141
(k 10 26 0x15f304b88892ca51c948a104f942106608b8a568a895895ae251d9310d16b4ac8889f28e554305a54b44ecc509297a2441f43a92b304a90950419822dc65952588494c104f96d285152d4434234cb10d2c4b688893a2d4bb0c51252da3b4350c124a4e45542f8871764e417c9c862a764f892abebf8b743494892a5a0d11929f8ed18a4b45d91a15d4ec574cb1da2d4948a115f26e96ad218a17676a2208725c9b8252628be6384fd5510e1fcb728e1a20d112c2f96510e0e2a4a2a3b44dd2d25210e33e628d117a92855c9fb3e8693e00325c3d89f98e4d818a4f89ba4a434cbb3e63c07127d1509f5049688a92e17727c438c72c25484b9414e57f4eca31390b0942a193f1435fc608a909da72444bf84f841a222be285394dcc5050a6e5a863a524b45242ed430bb584af93f18e1225e89f07d2a4244b51231826281112f460b165c4c3a865ad390af98296a1a0f20fa608176b09823689f0c12a45a83897a2452508d05ac830b2aa9390cb2ed0d03511a628a10c525a2a5112d221a5a9625fb0625a50c768d51810ed25a2d448897272588791762a416253d2d13a1e43f8a7324324950b1146438a18d12f45045884ea7262a4a0472f4968ed12d2924e4d14a41221411c4a884112c5092d1431cc2a4a1ad22865197a2c44697e445750608bd4dc2f52b16a2c417f4548890e234648b15846a81464fa6e1761964f90e2fc17e67d3751cab8c09154ec61413e4e5112c25e537276a194f04e93e9585f9472569498a02765e8b327c5ba2a518588d653cd10791690aaafa235372865843456d454555291aa4a8518951422ec95a5a27214e0a3224508d127c6343156d2551513b1824e42729b98a62c9497e12e9686f29e29e254a1933355490bb8bb99f17a32c53abe26cb296b4cc5b8d595f33e66c9f15f5545f87691506f12a28c3249f5fc4549709516c114438b0a225f90b4ec1ec08a93e2ddc757d3917e67c9da861922f54f16917a55cb596517e9585aca8a9e2dac796922228cbf86090e60c27d710a30c927cc7a762e25255f0aaa76524ab85da56292ce8a916a57cbf4b50d59c2542552d0c10c131c3048a92d57c5b8a917a25a1412f47127c21468c6397a304910bd18228c4896a0ceabe32696992588324a3abec784b44993b1623e88a97a584bf4941ad4544697d5549b896a9250828c27497494889393440f22844eac24544e468aaa17f4dcaf88d50450d490aab3e26c2f5371412c22c460abe32d2515511a8898a2663253f03ea4a4544dd1112526e38892912182628d13b4142cf85188a97a272629651e4a892d1412a25483c8c52742f4d88a92a24886485e9225a8324cb2c44e42f4a92ca2c51113b3b4444850a89624e44e5933450d5641834dcbd0c9444a7859cc79962c2555811832d66045f44eaf21815f45ad5d17d2f45dc9da82aa82f4c50bd5844ea222c25f4bc9a217e0c52849f15229c5b8b55b53745422230539524554888b51ab454a495f09a274c115544459867d1110a5881a96a2346b4214b1344a70a31a2444bd058aaa2be3f97e0659113243993b16a4f8bd05e93e438555153058708704e53b17a16243afe6bd550c132429c9b11553cc70508bb09d52451982182888cb17a5b86483c8c92745484d16a306d082d4a145432c539a22c23250b0b889b29ea490b256608d0af2b484449f1521525f98a13f183585772d25645dc6756157c2f462ada2fed18aaaae08d454bc95753c95a828685a5154a444430420c5e49f29e42860971244c983f8c12ec0966097f22228c63992868c99372d418e2f5552da54a5a0bc9610874450d2ea2cd5504447f266869872765f4afafe4b4285371553444552b3b52f)
(br 138
(k 10 22 0x2ed3f32c888888890b0abaa0821ccb1165093e26425c3c8164791c46f02aa223f85484f45504ca224b92f1715753b1115244e4889425f81c42344bca9112658449464f98e132584265112562a420c6382c25b9422a96325605524a224549961f43c8fa2222a89510a07e5b9251463886f27d9f1615041d429041941272256a88c70523883c88344431c8716125e106aa9632560991fd3910e508d60aa03f07d5549f2522aa92b3e27649563050b3e4952b2725f84f51110b03c85d0e2658b727c444445551d450d630b72eca10b1a5ea081c5114955d2f412f15425e92aba888aea825440cb4e4a18e2196928690378a32aa32d3d4449704589732ca103c84fae25a51130213725d510a32cea093904b1364ac1e4cb1169783f9424385d9110712822ac5990d1e44e94e13e09f1c5252140af95238a4a5444948521a2845398e648584ae86b1322ec9594921a5649c942176928c92a25a8444b0942768638b7a560552845b90e13e648a702f49f2864a4959391662a89916e1432dc888d629d67050ad62dc13d2b0a121c9d84f476a2231c2f4b71542f4868da16e27c538c732c1c4428992742769293913e2dcb54bc2844f8a72540da4389d27a06d32cc918e0c51ac9910a06d254b70b760c9715504dc659925043283d1da2a87d27a2764e8b512b0554ec4ecb51961f93e1ac27cc705506b4acb70930872dc5592e519a20cb20c2c64ec832fc1bc8d1964449d97e1746293f12a0e23c93d2ec0832fca08a16d4a896f0ea438b592f26e27a524ac8aa9589492f2465382ec8326e58c9596e3241765f83b45520c9e8584a19492c628cbf4ac2ec291250fc21d5f0bf9712be594c1933216b094325e9b8c916109795303e33a9e9490fc88aaa27a4e865afa2ca2855f286538444bf0bf176a196b19291820cb18aa444b767c2fc11a5f97620c2465da1a0a1a7e5d82e8ea1c4a702c9112860e8a91f44bc8693758c2fc4684ed5311a4448335a2aac19591464f5250830a71062fc54aaa5b81650d0591c4c90bb3155d12f15513b32c750c90a112f1d45d09b21c434a3125564628bf5742fc688c50e21944d8aa6382fd3d14919686a722a616159c5f8751f421ced07d24a4ecae9495640ea9ba223242fc9d111192468b595f2822fc9292343453c2ecaaa8633ab0865a5649448d7d27229e574a89614dcaf89c85ed235544e9a511a3251113f192234869335253d25cc1)
(k 10 26 0x6b27a9780be5185497e1764386b17531c51cc12f451ca713d4bccb12e13d0cb28d573b425e1f8658e612b1962d45e87e4bca90d62ec2a44fcc996f02fd5327ac690b27eab9821826883459d02f8bf32c589825192e2ae0fe4b8cb0aa2d4518bd0c71ac854341ccb59ba10a282489751420cb1551ac95947214399a233e6e8c102fcc12da3745646e90a32d572ea4b96e1522ec8681cc5386f51c8692202c92a4645eb42302073465a12e23e826c6585b92a464c08fa27a2791931a134c089d1f45907d60cbab162760b24a93d1552c63781f47513aac825cc9b3e2ec7f0378fa5f92f5e41344ea1a608550711122745d8cb17a2fc6b00cab7aaa0fa26c5d8e26085547d2a4c58b311276825e608a967c2a9471465a8dd0710fa14f4ac2fcc090632429c4ed3f07d2fca7a8e28e6385f8520595549730425e60c5a87e86827c852cc32cdd06f10e32c6e8b71acb10bd0a91825185a897564374ac97e4bd410555592d6bd92b159163554325530911ac9d828d5912a1223593d4ad6f09721a27d93028c5893b1364ad6f3264296668a4a08717e15951c51c9f4f42fd0d044ade06b1823a89117c41aaa5e820d1927a9b8ab89127a58c51d930c15bc51c5b8b220c2449f1769280fab8a7a59c4f50d16321a97854d2f1acc9063b3e3045f88312227c5d8c0a8e58832c5bc9b1065e88905e8cb434c728e2fc928b11544f46485f89d860aa62c53d434970aaa4a2a43053d3b425c25cc913d554a388687d1664f8438a305eade4bc5395718e9d8b4ac61662c4c90d64284b98268a2216628e48825cbb28e5ad670bb28e9e8b58bb4bcd50b706b544608574c923266c508bf9768892b0b08658b72855d12a345390d0aba584359511391528898e18e2c4548c113e13d27c4dc9583e8978f29e84d4e431cbd11a658549190bfa323245088d4f5110b108306525d111823684bc3f8830a30a34f49f4442d88c8991465e93a628aea5229c21c2f4688e220c1425b92a29c1921344e92e2ec5888515f31462cbd1bc13a214970bd2dc4f0871a2152628348bd28c1466289d32428cb1065992ae8b727c2862145e8a4ade6085e8c91221a24282f85d8de6083149f15d5c4c732c27c3459d2922f5390a196732c57c4f81ec8731d7f29209b1823455f13e538608c917b57c7f05daca614a8a32888b282f8873042f5390bd10a658af8d127288838891182254a90cb13e67cb12dd3d09f04f8a91426482aab5985324cb574244bd10a10a688429553362aa5198767c2ec58407253aaa50cb4863abeae855152608cf843aba5b8b185f10e3446b4bd0d0aaa5e1769e85da22244d50a709c94e3443f8b717a1464fa5e464949752b25a8b08a107930494850962564ba8305554bced04a8b28974f53913e4eccf9293740d64285e8bf9714f4a3a2221a445b11115d451cc10913544fc88865992192589751ba12a6a95925c1223246b2760bd4f4549632de2aa5250d67d2f13d1ba30451c6e9aa2c4ac84490d4bcbb4b533))))
(br 141
(k 10 28 0x1550608445552f448a1a4a49692b4bced0b38cb1522cc6293e245873b40f84f10d53ce787f57c4c90e29e13eaf91125c28c5892f11e21d57086a5e4ac4f897ab25d44344face254a708aa5e29c930508f217122a4aced21c222978fe25c518a74dc48c4fa7e1761bc9fa8e09589d10e258259620c12c51112b5a4304b5149196bc8c631a0fa448b529e28cbd434a88992524dd2f28602f9a23e868860a2232c27c9597a97832c5e8c14bc1969792912d4f1112ec3453f29250c21a5e9652925aa2a4945dd19088943454929b229e495470631672ec9484aa7e6a96e25e04fa6e5e8d516225c62aaa23caf897a7e1aa53897a8e1d464a1605398212e489570ea8692d060aaa9b92913f49425cbb4ec49426e918b74548690b027653a1ab3a5e1714bc9290d4ac4dc16a508aa8a12fe28c9f0874e5151224ac9685ba1a21a45455c1f4bc4dd112f417f4949aa3217a9f90b51c2644ac4ad150874e42650b13e13e265114dc27c2b92f11951c958bb4fc306928a66297e1254dc2fca118a55c57d0b29e3445882fc6293514285a8e43410a868b126e2646087108aafe4d48694228c629494bc314a190d4444542d50b059da12be5cc21c4287916abfa1a364454bd09b17f28426cd11d40fa274bfa6e628bf85e93343494a9e043b064cd0d5252f043ab29289291151ca1a7216248c8599510d5fc4bd714fc4bc52d7710e284a79432320cb11e2fd0d0b14444bd4f2864644b9820931acd11554b414608f5fd194949f92f29ea38345254dc6c848c8524a344ed2441468a8a125a3442fd0d14e2bea78b50891e45549c94f2c407d0de6597a53cb694914e4dc284b10d12d52f11104e97a2c485a4aa382829b94329e4343a8872a44e8548e24445084e9a20b11f46d0a097a51d253142b2929b24f8588851464dc8a94b25a21c0a7304388b9a2a2a50d10d4d4434d114f4b4344b54bc22a508279152968689fa325e94704128e5d44dd5f10b2b24793f29e92992638df)
(k 10 30 0x13b4b4232245492be214464cb15906315657c478b34bc8c8d116225e52d412a69693b494b89592ea24ca5a4a4fc319b93062f49d8bf18e4dc97a8e1629a828e96a329484953b27c504d91be1d49c8af84f83055531c3448317e25418e688419825c52516e3149ea5e1329d8a197613d4bd390bb13e9f8c38c7176998df45457c4b4a09712669297710654c10e96a8e4ec6387526a05d90e0fe304754b4688c50bb4cc2cc608b129c478224d92662ec6896e0892ec628ba1da1323b49131c494aa88f14e2dc9990697832c5d8c716e0874dc8318a4f52f2764cc9aa2a0bd25a2dcb889e957292284688a725a21d5f276314504c74bc9a93327c52c8a97e12f31d3923237d111113240a74bc948df276296a9a2a958ab85b95724a304c39774bc2dd3f12e4545391918e4449c92b1be8684291125231c9b84f93751c29663a3224aaa84bcc51822ed711111d44949799219629c5b868cc716152c31d3d5c42de5b9760a94bc598a7554494c94341aa4b84ba1a34429c2d4c498f16622c539574bc5f86a92e5d8978c116e445710cfa1a638c693d1da2845895b1aa2546894f51c67c768cf8c712e868448d11daa393e0cb0c14bc51c609da55d2521a53c5a93f1d41a34bd2519f434a793f13f2c4c94b495852ca4aee25e4440ea9793d5540bd4bccb0a0a5e92862a224f98e1924b857c3046289e9922e98e1ac27c970f2062a7a2ccc1875352182aa94331c872fe9b89b83244f98e9788729c4a85c4aaa5e21ca4ab217a16a27a4bc4655d1da182548445372f5551d44bcc52fc0932fcc10cb4bc9289f93725e5aca11a265c4bd874ac29cbb0ae82643697a4cc5491119629cbb4bc1f53705d31c5a84cd2f344b74544bcbe89d1a50624c7444a4a2a4946a8bf4f45e8acaba51c9d9571ba9c89e8cfa1a3746a9be918928cb0a10a30994ac8897a24a9ca6e0372a21fd2f53c29e13295a6e6089296a2724aca707b1824b860a7e19225e4955f09f3141964952f31626462949232608258978a7324164c118a17a5749f4dcc70b191124a4e44dc9ca9e5e85e9550aa92b20ca107a17a9c91115d1424fa5e5b8b1817e48a1a1228c96a17e3e8970bd1d44bc9f26e26e2d4c90850bf25ca716b222a3828cc914714726ebc9491926089daaa04797a26e448b109da965998e25c538bf182355110aa9ba354274c10ea0c116e4bc674b11aaa3a22222c6b029284ecc912f2e6868b71ba0eaa395b5042fd2b4b42aa24a5ba6e17a95935292254444c51ba6c8b38284b48b9a5a48cbd14e8695d12e51c245251324f4588d537d0b))))
(br 157
(br 139
(br 101
(k 10 25 0x9f315511823b4ae8b51551da2d46e8574594944f464860a4a3e8d28bf2fe9586e8972ba5084a85e86e9429e9af0c7182588a325e0c713e5b4688fa1425a8dd2eace813e6384fa225e8c107d29c4b8439da0566eaf2b782dea09711629e8d11ba2ae9593759c17e5e8ed05949431c4f8bf11c28c34447027aaa2aa575251ba344595d44445e94234219255d8b2ce34a5088c9252a28889e925216ba85446f05f4f4588d129e24a648ed5e44104f87567c4948714e1460da5d92b0bd27c4f12e24a638aa92b24a6dd5715c17a548b11223045d85d8b12fc2f5570d125c508b520d7b0a398d2f44b876aaa31c538b54cd2d0c5ade5fcb38a12564bc5f8dd2c224a37555292315390204873055716a374bf2e60da278c706d65c087204bf2e6bf8c594e1064b82fc4f33a4e4638a712e378ae8dd17a4f85fa5e32e31c21d512b2d0867c9f0de29c4b9736dc2c44e55916a27a122ac9652ae1224649f16ac582c49e8de2a2b59571b4574105a14bd6f097060ade182539392a25546f18e0552f464829aba4e4324b127c0c95546293e584a495306497327d5d16a2722d4a706f2326085557331d2f4cd0d060a5e17e16d2aa25cc910a31c5ccbd17e17e464c14341226494108c94e28ccb8c717e608d14944948c96a96860a923142c4dd29e9f82fc304264bf16a3e8564c1164688c52da9295114f52463c28cbf50c574969494e413e21437a4a2aa638a118a5e84fd3911a5c42f8588549921923c8245392549f0c916a2c4554c10c148c3044aa825383149f2b213ea09671061bc968639394bca315117a2fe59cb993913e978c521c5646292e12225c2aebc9764e45850b13925a2084897a1625489c96a5fa1a04bcc74e45d8b394e2a44b853ade25e4f8539552c2648369a2868c526e8884bc4a8c5544929da8d8648959462844953f04389507d0da20c5dcb98e21bca33140c91bca327a236c68aaaba154bd14212a314bb27c11b504ae97a4444b8254c921c1e4a15a42f63693f29c11c4b8648da0951065249f28c538733445bc9590d2ce20c9b98213e4f4b99772a61491734f48893ecf8b392e13ed798f11b27a13e979535fc31421c4349f3249cade4fd331370793249596a05f27c609710d115c17f29eaa94326e2ea5e14e28c29c9f13c25e608d121c27cba94f043afe979254e41a2978a32660873145e93e9e98e1b93040f46098e18e5742f455152c388d89c9825a81d4c112f16a54460b0e4dc18263a36b98164c725c2545544b57b08346cc1176cf84e50d1769f97e8a8e5)
(br 96
(k 10 23 0x628de3c826c6f2c43644f11b0651747f0aba5a2f6929154fc2ce8693f03e8a14fc6347f1191bd2d1b24a92e236978b48768868508fe21a1647b2540c63f93f1744d83c8de15c13c378ed2c49711b4bcbb0a909b0751225086f0910fe8888d87b2221bd33115222a18d909555c9725e24c8703f92e0d125c6f09e4fc5092f2ac26c3f868a2221a9f9460f212220ca32860f21265198a2364b44987b1461f4b10c906f20c629361361264189998a4383fa5e0c63649517c24a4383e9512669e91927e13f07f0874649f8389623ea4a1594942c47d55446d671254bd2d13d50c08aaf22b28d83a4b446d5507d25e1bc3fa860b24bc1652d28638a4aae81f42c89d574968588851028c8d12d42c49781692a59ca1896a7a25a6886a1151fcae89e96113c9f9422664549c88a95d0912044a8fe2cea793f19f0812ba0a127eaea82998c684290226ce08b7b2e2544fd3329e9689e8814652f14f2565449c82c8c913d5756f0b59654b53f12b46491962099a229e95713329e588bfa7e50c9713905256b5fc4b54f2ae9784bca496f2aebface0fe2452346d0d068897a4a4f52d3b4a705549794f16250d392c614696919164a393703a8e21945883a92f29c4da4a25e4cd3d06f12f1c45194908694e928b50b128621c518be12529c8689710e1fc6507f2841fcbd24429c12653a5e122588868f20fe0bc8714610e22a0f249a5e4cc14f434871fc5185f27e4d84d92f09b4b426d3d2662847d324c715d013ac696b4e4b28975fc67d251552ed0d07d1c44e49509d4dc1060f62d8bb2c462cc70a888716c499392c4830ea31c7d07d17b31a0da5889118e8689a04196224c4886f4340deb198f2160ea3e89a4a831c4ab3a1b4548e227260ccf81bd9119f4acb985e4c8aae67d6769418c010418b61c8958bb1b4590c69069ba5a085afe869370910ea4ac2a286a729696a15d04e88716463a7216a5749128248cb28a8ae22ed0d10d25438a9221a584a10b2a1a67c9b8a128e444928c746420c31d5715d49455cbb1429e8bd8c717659420c368c74943a98a14276840892851a1a27e6286f13f5dc5b0750bb25441837a5a24c18a1686f33e318fe2ee4acb514202da7246c97a1a4dc5748698a134888a111b25e50c4092b1424dc4e96a10d28d490889469e8b23422849e84e555164c7454bf)
(k 10 24 0x25cb110e648ed17a2d4c08ac8bd16f0a74fd2f16650c9e9a215d2c4d906d12f21c4b4411061669e896aba25a9f8a916a2c49112d0d12c46ca725840b318a5b41522eaaa4f8832e22ed1516d4e45a8b11b2286689611370ac9a29690a22a62af65f8a098e9c8a92464b4b89551222ec5889790a2725a8ce915292161554d092d10e504aca722924282444d8a1524ac98e5e84b4a888527c5252f09f142628971625c425a589a23884e52f29c64a1a10e12a141564b097a2d46c8d11ec0f62d46c93e5883d92e25a364a70bd0bd5044897e9284952d3b51b0969a24545588c89e891254328348852320864a9920f24183096a0c23e881112041a5a4284284183e8dfb3e4297a2a29fa2a0b34944b48a89691b24a5993311d6f09b94324a2041c8931049596a0932d53912e6882ee3888120c5a95204189796a969492665b49e84293a689624f80693444dd4117a8a93e55c17a6749f2c2a882a49f2569c84f84f92546c8ca7e1a23788a8974ccc508521a4949c87b19242c1a43698a22a2744bd790f2076494c912f4acbd0650d11f4b512e3f89c85990a20417a59a5a0b34bd3305ea1a8d83f15224a5889711b1260fc2d98a4385e833e8a98a12296b1a22adc89b92f5dc184315255844083c96a5f864822a4946f324b3042a1a4f84d95224a06927c5484f9a28a85b0de4ccc51392fc0be2a4c512226cbd31c729461b24e4584bf2661371253149e90624a2052b0ea24a5d8b5062a4a4f4c71b20ea25c5e9a22aa4e4418bb17e53a2a374769191ca4c85250d0831250a74bc4357f10a648494d114e244368929811924285189b2a4434bb27c574c72ae51c2b297859946cf93e25e31c37ade25e2de504a38aa89ba5e9e83d27c4f0a093e1bc871472fe298ab0a119733e4f8fe5e8c697e96827c6495d1522ec5f86896d2f52d2928d8464648970c72fc53a5a21a998b154425625a488968fe55cbd1762fc4c8d13b428c5f96d04f9195fc6492f1da5549b9526281574bc51a1a0c546cbf60ca38b692d5bc306aaa9207f574a99572a29992b4e44f45184289d27a689331551430a3266599924e4c704fa7a5d86495610654838838897aba4f84949f2923f8978524ac9b8508c71461a2978aa15528468a3607b4f41c5251a21f49c92b5bcbd0bb25c2a219f28d5513752425e5bd252a2ba83d8a325e6355927c11a5189d25c25c2a43893e2a25185049f2a254c54cc95bd3d314494a48aaa7a4ac0f628c9f1874ac16cbb1494e4c52fd1505585f8f62649127a2664e87937413e5e95d2ce24ab68a3a7a3146e9b239511)))
(br 111
(k 4 11 0x599253745a9392664ac949231492f48a8e5)
(br 99
(k 10 24 0x4dc9ea4a314689b24d4244ed44424a24688828643a4652cc94dc27d7f04dc871a2264bf8a74bc2e93d196aa86085d0c13241a29290e4d44c892a46a784f97e28d15017e1825e8ed162918448ed142aa93744468a5aa389292d4644553f05fa5a86886891aaa58c6489f28e19749511146455331234e413712f1466093f454688c55549a8508d94b45a446468a5a5742d5352222aa19d4bcc52929ba824cc5051913f4944cc92ae21bc538b51b20af9514bc9f94f24a50ca58ba68a2a4f827ebaa4a9c85e8a3817ea3a326093f166928d12ba4e4889222222c4ed15114b14b17a9696129210a6086892d1d42924889f57425a8a93359c584ae9592ce554504689962daaf86094e52434aa08b9aaa59d334e52f12f2a2ab84b41c4539333829c94912d5e52f0c12825849c9255554f05b04e850a2a2f57f16a16ac693e244ae8c10538f22fc2da3894924a518a109118ae08a09612b23164e8452aabf85245dc97afe4945916d394fd0d051ca5a4a152978bd4645094927e4e488849468946564a78555374bc46a2a24a9a89f92f25a2f58d0a12864e49696124aae84b460d394bcb2826c791554bc99a921494e5b505b17cab83c82d81f92627d2f29e53925434c946c46c17a8a8282544bd14b304688539928d92925a0c14e4948972c50d4fc9e911068a5a61c2fc2720654449c97f28c8f16229c1d4bf4b4a58c530407d2fcc15cc59413e2fd5916696851aaa5845fd6f2c68c95b4944344b4464ada4a4f93d09294b27a4e5bf21a4787f55c07d14e96a3203e97a8c8c505e8b346446555146284c90af9925d475454a488a8ac859a96bf9612be58c52d852922aaae957037ade4541555718aad8ac9b29293906889f05aa82648aa9428a8910bd304b18574aface304574c924a1541559f1592aa3251b0b3aaadd81d55d15d3255b4b4314304bba36574b09494e46948d93d11b22a21cbf8c2a72df8bb93952c1bc49ac623667ca58bf1822964786e3423149cb0eb9a1a9788a95d0b5344968d90508ce85755522262a8234453a2a17a29d2d0d12d46c93e05aa5a2a460afe4f46c92207b1252145d04f46c1c47904b4852969291b2c429cc10bd28cc906297e2d4af8bd09f1422d468a5a24a9e892ac2a3a6e858e5)
(k 9 29 0x8882b8970f653d2d0972ac9f92925612e0a323c9fa5a2ac9b9331824ad1911b48c314a092526e25c608bb19212291a2227a958d14b49a9290910599228d8c12568c83ea7253c6c9331ca43859c9990e236246608c925c5a8244872c625d2d14b30659d392568682aa20c344ed21ca591b2924e51121a4fc9992b1ca4a42969ba4a0ba21a2648727a53c95925236ab89991b27e5c4648bb2568ca5e2320cb1828ca8e092a8e968c12a252c8c933272394395232568894f12d4345551b27e1623049c8d91923147292e2323b48693f23623cc397724a15d2f1bc12b1ca889252725e8c918a2cc166488b546c608bb060a1a4b4728c92324b88f1463f8999190a91622d499a4a14625d3913732c314999350aa89d21a25cdd27a27a9b8c94b4275190c2345112464ac8d93e06893d1628888d90a4aced13212a4788ca4632c9c93512d4949b94e18a494ae95515d4bc24a8c83b05aa326581cc4b8928c252c914442c51b17615515c4448715746c3f8c114e97855d113b52d12d12251c51d191769180ae608b546c2aa2da928c546d1917a4bc76a7e10e4444b9250a790e8d94727e48d3905a9da958e52fc2d2928c115d4d424a9b815cb52ea15d0b351c912829284291927ab3855cc0a4a8885a8c0a4a9b9ba2aa4b92b14712e59c3794116a608c91a296896a7e12d4fca70524a74fc958c54e46ca1605749297a1892f44f4c109f44492aaa58c4952b1ca9b827d1b2864e485a9e5f86f11e02688113d5a44ad7724a5f8c51923448714667c5a806e5faaa4649e92b0b486e858858fe494494b518234464a6e36499a5e1824ac8c96b0c549497a7e10b16746c888132858871fc498a10b2978cb2fc36969266344648d929d15))))
(k 9 24 0x4792d086a5a25e9b85084390a275172dc37ccb08522e5e85b96a1621128ba4a16a5f84f4a498962d231b21110fe28c388a124a2f4588509962fd2d08f12e12e96a7225aa5865a7e2aa4649c9171625a84453916a3c85a8b337c4e49a9b23a892897a724f4a3933099a724f4929554442a45a827a5ba72998cb24a1964f5471b28b837c2dc96a6645d0d11a4f4a3a5213a2d45fa3228e364928df42c4bc52c4b50b51ca788ca7e4d4365111be4e42d46fa5216e9986f89743425a5b8bf0de21c4996745d6320c1da2ae45a5a45c1114cc9782f54712f21d0b12f4dd2d22e5984cd3910e42d112cc2cc8b13220c4488f2962547f1331bc21c4f4a58890e222e4944590e8886f0a0a924789513228cab11924a6884394f2ae50454c9ea2e12345ca584a916cf8438be3649f8a932c2ccdf0b30f2464b5029a5a17c6f88312610e518570872ccb112e12517a24a868c225e52d1109710b54c5a5670dc5bc6f29e12e26e464cb24a58d171172d4bf244444232a388e2324b8b705a21c17aa58b122c4bd290ada5e2d228d2910e2fc4cc8b434654458bd48c0cfa5a4e4b3ad63647b0760f64b57b0b72229293f45c28e47896a223646f9360b1434889170f23642448505ea5a548488aba2e5f8c516e65822c24648a4a1bc2f4b50b524a254632829684284587d4442f4a3196344871634a44b45ba7e16a6fa164f8e5)))))
(br 147
(br 114
(k 0 0 0x0)
(br 72
(br 118
(k 9 19 0x8323cc58a34b4ae97a12a6e82a5252c54726d5912d4bc3284b52555ca895d08f2145899205d324b50bd0b517a4a87929610a588baa5e28c958978c92ed1b0ae90a09da5ea896a2a2b292504996a909328c8c12721762642f4648fa1212645913959c0772f24d8a71f4a78d113d0b110e9292d1649598216a495310b29392ce5e8b128c4aca1064af24e4949672da2844b5312568da2e042a4a0519a22769e8b529d690c913d5a45a92a24a255210c14a44948912148c508b2a623751711ea185e85ccaca8a92892ad2574a884e46f0c65a85e93916211911e648b52969d92508c8f6388acaee10e4bc85063c852c44396924c54421447a8a9184297345d1b15325228a638a12e25183b89e97a1732f52f25245c2f49eaca16252c4390a2ca13a97ad21364f494a46156ab89d94e1451462d571284c143427427423cab11a28d0d0411942f4494a289d4347d026da9434959372865e4b10bd1391762ad451320ca4ea620730fa6090d29c23c28cb10752ac539120ea24a5d48514e59519123091ae208a60885434a092123250892896941224468a109297a8c8bb2a511)
(br 110
(k 7 18 0x1192cc21c2ca5887533c6c8a110a888951a213209690e929465e8b50bd08593245d252fc264439111a2978588428a329a25a67a3245c22d192b652d5d2ea42c6c9512825149e88ca624c817a5182c52d495192b6a18275251122142b66794b14b2fc42aca88a8e10e1a215692851962868b512e2fc2c45ea2e11721c45c9297e23c9908524a5144a8ab16a56ccf2469c8d5)
(br 106
(k 8 18 0x8f15627a25e0c65b94246ca7086a7a4845f27a22c909532625096d33c1bd2511215629c9b15903ba1a4b44b52527a5b92a24a4c829d3d24a4cc5cd4f1125489889b0b74f426d2519e141224a91322b62a69b89ea9250860933434bd0948f213124d2108f1acb506092f42c6786b0f6142a584bca722c4c84c92e19e4d81dca111626cbd09299e26c8693f2a412a26cc117a2a45f035a4a14e5094921a1e4b558c07723c9884785b8f29f96757c21c52c330ae2d43189910d25427e9691129c2dc4395626d2f12f07711647a465d823d5925e0a124a4a8472861e54912d44425e9686f12f494094c129a2d50d07d48414e4392d1254853104790b68c3c843b1e2ec5583885d92ab3853c9296e9f92f4f4c9)
(br 134
(k 10 23 0x2ed17614948ab2569689e92d252252979735d44f49793f17623637a8a5b91a23c29c22e514958bb0ce8b96e29c952ba5888584ba2e9284a853a3604097e4aa4614d13a13a9684aa468d85385f2ae5d96e3b8b89630b12725c5450b749511063a4a292149135254442fc46c9f8d11765b8c70b748c7723419429c494590e20caa493a5fc2a892a7234825612314ca71bc9525e2ec45c1eca7a8a8ba362048584b8f6588bb2541f4b31a20ce46ca72dc6389b21424a3e871146012835494b10e24e8d113629c9302dc8d14e8b95660829c5944a97e23c48d330bf1f44bc85145234b709d24c214d1284548053a2e2c88a1f4a69262bac7885842c9329d7d08594e91824ab995d42c408978a582f8b889a5892f6b463c7927e8d827e5349d46c25a4fcb142c94a725b829c6f0b752c9793f0f20de0ee5b85f86f2521e493142ae83bac601697d20cb15cc2a85f8d6638d102c46f304ab04e9822fc5588109542c6386b0ea4796a0c12c4379110950de4b44992f14210b2541bc16c928a121c2ba36478284951f44b4134978953049896a0c12541bcb12363384b8c11c4182978ab2628882748110e4c44b893236518518b1234a7041853254ae8452a62cc5392500d84aa465392504aa4a8591e3443448d08d94e23623485a2e08d92a5389684aa162ac5248d0ee8b84ea222184e8955dca58d117c19445c9508ba163b8a292518212a969111a23489292d2346f04fd2509a2352d08f2ca888931423e83b81dc552361020bb46d714b49508225a2363184187745ca696205f112589265a96e0b314e2849e9821943a83787b2d44b48586f05f274b70b50d22743788714206f46cb70e21d43da5e0f20a71bc9d0ea8889f8a11a20ee29c5089b1a24e94616511b0baa293a21c445250ea1f48f31cc90552624444951b29e04a8f61557d1268584996a26213117d391310de9587b0870ee5d84a97e2622629289f8a32144a82fd732d41174f4d08b993a4a539296444648aa1462d4a696524a68a1609d4bc06e8b97e34428aa884aab628c4187d1a23784490a2be45d6504a95157c2fd172161042e24a8bb4bc11e4e8c103b8632a2b892a3c96a2b217e8b9830c942d2546cb705a97614516717e18c5996ab88c91a28d82cc8517e1c5312221768b86b48c65497892ae268c2b29296e08f5d4a585f96a16a64a161464585a8b296e3254f0bf5e4071142a787d2f2b889b116919331310ea3068d8c593b21646c5f89da8a9ca2e28a2369790b12f236928d613662c8587b0d62fd6305a9062845f85f11e2145531cbd)
(k 10 21 0x5f812ac59821925983c8678ab16e4a86b23c24cbf0318c118e0b6478fa2fc1e88d5e5252522ba11e96853a7612a6784c93b2fc564b696732a5d52f46424a6388c99e13f4643b88f2dc8914710b524a10494b70932150b11e4bd31047a5a14e978c70ea4ec4bc5b84a9295350b28a25a1acab3441bc5f8990b623c3ba4217e9185b851c9d8bf19e25e2dc678bf2d427ec1864a762fc2ca2baacb022b29685bb062e2286c097ea385b9595a52546c060931282264cf2fe8d85f52c29292ab228cb389297ea2a324841852145fc9f8bf50d190ea484a79752ae5349c92519e9e817cb705ba7a11e6892a0b74f468899236b285b84a9a25a8214504954f44c4b533c2d49e98e09513251c918aeada2ba0791c58b574508fa29e988954e4bc84aaea19e192a78c755d3d0992baa494111b2d5450a909d2dc1c4991460990e25f82acb718247a9610e4284c96209091e46c438932242de4793a264588a30988a3af2ae9ab11a5f98e0be2562148f0890fa638b11640f25b85b91e4a88d8b32620c91c45d0954e44e44d0b205f8f6116324a58b316a47afa44810ab88b318e296a98c91322e98f1f416ac081ccc71662548f2dc22c63ac64accf16f12a4bcd14950b2f418e0ea0a9114891564782f0c71bd251252423e813a2dc588a31664ad2542cc299e2baa4821651c358b149442c7d1164cc8902dc67a4a22c891321464bc7d266989235142162c46394b08951d250aa5f8a12328885983c83e896a62588952325b81623e9191662bab394e28408250d250a1464b730446410a3e85d62d912ea564988b31361ac3c8a1a5e92889142638a18588fa16e4c52d0b328646450ccf2ce284c151424a8c94907d50c348a12fc2dc2ce4aa5a1e4d118517f1674bc88860a928c8608b725ebc82251125eb694f14910a594514cf27e27e5aa620c146446cb72544c4d109790e1ec17c958bf51417d650d12142565b8de1430bf4e497a8a4c84e5452320d64a99e1822dcc70ea2721e425468a562729f8ab27651a7a12f5e4a193108922c8585e49923633e5188da625f85192a0f64d8d11762ac2fc4a90e29e09d1565d8bca561f46f13110a2f8bf18e5b81325897e4bcb316303e8b34ec26d4360450ca389a28e9f93111609528e908b727ac58a38932b22fd1b05d17e4e50b095146484c904586e1352b33d252f517)))))
(br 67
(br 100
(k 9 23 0x9e897a320ba5349791e22e9286091b31c338712221ec23c5594614e368608a72342a485071133304518c725c11e8d86f08da924949d27a34459850a2e11e88829d2322ea183789d0c24296e0de49457ca71666784a93322a3046888b0950952dc6094e4444d428460a2a0a929c284c12542be9d85489518267893494494c711524aaea36179154284236608509522ec5596e4a8254b70ba19436a2a05b2ae4bc5596e31d250a94442a4969468b8549151d42362c4c11162462466094e2ac4444d47d1562eca583e82594e11e12a3794f18cc78a7a5629e63a36142524638774cc4cc5583b94e52c5324a5b816cb71623049799e24a162494c711625e445331ec31c5392b28c514254a496e4ec8c91111a16e92868892919534a30c712e2dd150c71d429c29cb70ea1824a84b4c145428d25175172750d041915254309152b61f4b759c928170c70b71362ad175fc5fc3f08e65c0a91ed1b08b89e07d08945c4f46cb709e88da1a4944f3042844292f07c1fa9e04d0a91f51727622e9785ba462f88b0a30a32acd105da2e22c5585b94610628c5d8710fa2cd1b1363782b24e9311bc24a12a8aa364f41bd0d2dc8f08cab21f41f425647997305251251841f53733cbd04281c46f4445092e1eca788f09294624a3e91707d53c2cc16c2594629a364bcc50a916e52cbf8b78f657c1b46ca362be5d8a988f14313354d8f0acaa659d6f16f2cc4844e95f07e17d4f2ac2ac548b70962cc242928525732a69992d52c29cb39761212ac368bb0b6ada5e6a8a285493146c514a693d25e1429a84e8a9154c10b117a29c55a72142a58478c74644294710d1825a5250754845a48d85e92504ea8a22c5087512e1b821ab492d515810c6608c545ced)
(br 93
(k 8 22 0xa193109d4445985983f4b4b38893545b91523621a2ad1702f344588929b21322a68b923264ac90d0b7274a38ab25412a2a42f1563888b1122cc4d97a0ee05e96e8a85ea1a9186a9664ac264b38b30bd2a51b0b73648f0a195128a22259cbd4bcc5051460a2e8a91b11b0188611ac2464e92b23cbd106242538214bd22a29cd12dc6c8b118a37811a68a2e2ac4c8d90993149705b91b57c2668698f0d53641e4c5166978d12a64ec0c65e8a918a918b117c06909d48d4504ea328898a1dc9a83ba5a0692224849a98a92818a4ea224649e86d11a255151b25f8dd)
(br 156
(k 9 24 0xb11424347910a2542c43a92128c4e84acbf29e2844b9521624988f42c28c27a5142c97e4c8850c74342c45089d1524ec498bf25d1702a4bf0a931cad9495142150d4441bc4c9252764cc16d41125125434a389d1a42852112621a8899e146494ab3145b8314344c710d27442a160ac94224c5589b932858d114e2165ba8a4cc24d2114518a345110594a48f25f494a7a4aca694102c96e19528a5b92a28a55a1a8b82fc434cf314999214d44d468a5a10d42c2ae28c6398a0ee4ea2e047a1a4e9330ea484690c72664292d4944dc8b8a4a7a9198213124292851d0b4f427628e8584bd0b12a9e91b0989064ac0c6338a942d45264bf15f17e50c988ab2563455912f27a305230bf24a968a08a1a2e57468a2207b1461bc608a28fa22c565252666389795f1564ac2fd1b30e56c858d14450d0c707d17e859231420ce4c9112663448f14f0d14f49894512c57c98a1a4941bc2d84a9452fd1b18923628c1b034581142958d61ec2552f15f1251644a8a910a0be338214590be279568b89ea4624aad92103e9171a29e84a88543410647a4a21ab784a82a9325fa160892a25cca192b43499899282345112dc16e85842cb72b29286393224aa089328e0f23788b22224a9093333cbd04c97e4f460c9eabe4bcd911b0c51822c64c48d9068b8548a292d4953b09d84d97a5a42c51b12625ebe8cf20d0d11616228c9798726e48c9091b56c558274bd10a3442c4bf18a0ab274314868c72c451511304304264b111e5385591148414e31d0d0a74c51b1645dc8ba561820149528891b12a214c51112f42050d1d4ed0599a2434508588575572dc9d088ad21a25b85e925434791251172dc4ca8a22e13641952166276444bd16e5189e8ab96e918589b26e8d5)
(k 10 28 0x7693660d2f2f41365489d2643149e82645b4948a89b4ec3595b0cf14e25a6e89797a858518679ba2f47b10b0d122e45525232254ad96e13d494d904b50d60433c5e8ed1e42dc359a2216a595b10d17e3d82850d26c8c89d84949b3b43d85b8bd42c26d8b45c216868bd26e46462a5260845d2f025a7628c498908c11465948a9367686b0f62dc25c62a1662c45c538c716e4c49babe1823b4638b717a374cf0a71361dd5b4440a1222494bf4841427698236442917049488a165e89523217e314ed2a411118cbf1a23646091e1522fc224b13743b452cbd3363049d919216518930264bd42c8896613d24a858dd25c08f4449d850a427699e0b34949691922e5b867862a322fd1b00b65897e1528888d11e24c4845492e2845189291708da324bcb131cc51b216522e4f43994f314a925e3044786308ca36638931b2344589324e92d07b13222e22e548514c52528d88d1261b4968732fc4a88591b27446c8c98228446c9786f26c5183468597e3646091b13a24a638d112a2848f2f4678a712505b5252f2a5852d594ec62d7514217a8c9492ca315113362763169289518a2fc99a2e768549172360c245d2d0cf28c508952dc831191232a424258a2207d4950b0b123423453d17216608930cf1666e88c853c3717e1343c80f65497e22c3789313a3044289b1464bd9710b23c68a4a2162fd3d19e374bd14e0a91a231450a22574304a2ada182a493d29e56c8c9da3aa8e1331331174b42d28ba4a12a5645f2424f4bd2dc57ca78a331453cb102f51546c45447a4a132132514305190da4551711e628b485249e8b0a4a31a9697a165170bd4645896e4845a445517444bf08d92a53820c53c2551712c3588d05904b1268d9772a65882f9566093b0ab06287925a8b83711b18c9d982378af91e2ae04485a1644284d0791123796e65d1711e22cbb93b2f50d021a60a4a5e8a3166284bc8a70791825dc538a91465e5151255042f24c8a32b21822a52513528aa098a14e494b133c2dc2f46088d1462748685598a13a538de0a325c1824684192a2c4b717cd113714524209295288885111304cf0cf284304a308b24c4949093d222588ab1570bf19c1f8a325cc525a0a70c125a9299e2ad0d0498a2a8e304428a32229297a2ae28c868bd45c2ce2ea5f9310a091e51498a7a2829097a18223c3052529e868b12dc2dc4a89e97a3144e9a285814e2852127616c3155125a0c118a258b134e63c4594624255a224cca285ea2a25a44453cc11628b8bb91918a8d9da958d5))))
(k 10 25 0x2a49696e4ed192922322d4518b72b6928494bf16e8584b8bf25e8685ba220a912d0832d44b8d2274bf19e2c425e8c9462cc2323e8ea0eaa185fa2e1662c46288517a3651151c52cc185b88b42c4453b1cc5589d89d89aa225885196a21a4784d5112fc7685f8599412229d9232646a8444bf24625a45c91a760d23597a2dc25e868672be2cc2c49e93733c25e5656926e888bf246ad89e84283e8a92d45b95b1334bd0d12f1a44c85183e962264428692b692833cb11b28884c4b748cab4e42146786f054a324549911112633c4b85aa2a464c105e99e5187b10d068a5e1da268690692642f460a223146f0c124c4fc7712e2763d80a15fd3b2f4c70a709692528cc129e29a494a78a74bc4b53102697a7699e1252423d91162d1714b0d115214b444c108f2d4ed23618a4b89312119b27a0b518b0fc5fc7b4ec33d9b2a616ad3a4a8b84847b14e25c638c52be0b10f25199e8883d86f16a52c5389312e3385e99b14e24c508c704f33c6295b4bc31c464a746c8308b97a0ee23cc71b2374374314cf25c5a8a70c716a2428c9da3aa8e2ac1aa478869260d61e4ab0d525c43491a761628d81325a9da29e628bd45c2645e89311e3b886825a8b9822148d8ed2d46a94e04f0be2040be24a279112f46c8c516a1e4408f6638b106087946c5382d44f1ec1f8670be4982f4688c10fa768991bc0b1434ed1263b86088898a4b845d0d14224a214609212f42c4dd1451626295b33c830888a103ca2e6299e1dc156444c525c688ed1aa19e48422e18a2f9521b8850854fc269291a219c33c6f09d23cbd1b208b23c354a31a2484589172d4354a70bd0f20c545c9e83ea1a5489d12f2d4918d91a22227698e3a84c85999e5e92510226445d21236608b113144424a4cc6394530468a1a2ac22e314c1242378670ee0ab0a298a58858921495172463646392e17a264558b323c2f4b502751709d434c119e5384e8b114e48449416299a1a344c118e11e4c4b53b46a8b29c84ec929152d4278771e49e8672761aa909562544847692e46ca3833a462c45185a8378d2284888378c528c1bc4b8a31dc304ab10a8b8558960a923c6283c847a421446896a3045e89516245c93037845c695191f43c92326a0c22ba2768d8652925886912a8683b95622cb513305d2d4408ab45410d46c07d1352f2428b8de4e8869da6084e8a912f2d4d503363482d59b4b5171251174353b2223546f28ca705892e28a05d4cc8f1662c4370d5222908491b228c5a8f62462469e9152220b521a2783b4bd1422a45aa3616a1784988e0f621a21a4991922a4ccbd2be1d52305b08d8f628421a3d91548c8f08e1f83d8961232d47914e978c08269261746885f27e2b8478b511930476a4227a4844eccd8854bd170bd10d1eca331c5a4a29191410a126e28227e60a4a8a94f0fa286538ed03da5e2543b4c10538d22f45086f28c58a1a8d860a662149088d92f03a97a28434885183053a4a32e86a769f8214418a72864c44a8695cc7928c2c48a89092d254468851333b45182681ba8a4f49f89fa2a62c135252f4434978b146cc11150c12f44545e9463b47145c0f6978978c5236268a30bd07b2744586e1469088f0f28899e649360978b50970ed29d2109948c3584b9624d8ae17c47811a0e2588889820e296936314539da182648608ee48c11b2c4c109b3b44c92e13a2d4bd10a0484c126c4c93d09b2d4ed19225c918a723c6f0c61ec558bf16e5d92b))))
(br 152
(br 114
(k 0 0 0x0)
(br 72
(br 106
(k 8 15 0x142678632743889b2f428571067a6e4946b05d19e19e3889b17a1285a8bd1361982e8a132c0e2308b50ca25a514a10b5544414842ee164a088d1c44289b21a224bb12116e4bc1422dd212226783592119654853d210cf1be4488dae20fa19e358c24bc4843593a5e8478b712e5da9619e19e1065b8a71742dd6d0bd32c978678d60d6558434b72aa2aca39b122e58c979769e84e85a8d62ea21657c9faba54414e3886f4b53d05f27e8d92f3241124988d10b13a5b88b0b74dc9788f18452c8b1be5089912e11b25e5094e10a29c4b8990be4bccb05313a29cc915f2161be09353d2154c9789093345c6488b2ac23c459170b717c978df2ec87)
(br 108
(k 6 15 0x1c427c18488a5e2dd4b16231cb197e216a793f4941124f89296e5142dcbf45c6e97a22e3748d00565b91223c3897a4e88b8aa9ba2a865)
(br 110
(k 7 20 0x16502982e8aa2ad550bf27a2c42ad3d444b11545552532c554a32f41962a9421464e82ccb11952d0652a408b5551124646432a960b59629696a4bca885588ba2204c90a8894b4cc28d0d05889d4ec8ba4a1325a852d114dc9789988748d391551332149784e8bd0ed2149c8969524bd25097464464b52a2a381629290d10d2aa51a5a4644c92f272a282d51924a4bd3f08c85d2d419691947276859390b125e51cab93313227459865444df)
(k 10 24 0x5445f93f19e9591928a1a21393245a98e37c9b8bf19e8d9210bf19e9680f225e9096a2344c86f8cf27437d0d42c5fa4a2ae1be494a2a1a51c8591b2723249b842c9991b28a6881e4df2668696a4b45fa464441e419614f4acb893f2365b92f21408a9e9922ac92829c4ccb732428a28c639925951b2740f29796a868bf12d16e90a2e28a07d1ac3296a54809689a194b72224fd251468b92f1210a703e995434448852dd1b13e22e6784488c87d2165b822c7d1ec45c9ca1a0de434cb4b4b509b274b10554428a103baaa8c9912b2ab84493957cdf13326e5a854c5b85f8aa2221a95910a6f96516aa3822555484a78a098e06795f5c4b28689924e53727e514a7a364f408528a464df18e2d49091b48d2f055d1132a5d49795f37c464852ca514a791b27e4f467a560b8abe05f2d499aae6f94f2924b416a21d2f05aa7e5fa3625e42965016a9ca5e324b2a3622cb193331d0d0969374446f92f19e485251531392141554e52107a5bc5d89095d2722294926e215450438a332c21c8317531c2cc28a5542145f09f1bc63896232db99605f2dc834f46794926e99828c5f8b1183555391650942c4aeade4a45d8c90b10c217359446d5519244846af21961f5470cb0fa324a389a0f22e6468e29085190a0428499628d9232a658d8328e5e494a8a9285b8aaa8e0b72fc4845f8b14949788699625e4854510d242a6a3617443485266264b50bf29a29a2fc27c27c8721451cc732c2a42c48546c1a231c5b855a7213e8d90a33c5f9461452145d8428aa2fd110b10591845d83d0fe34427c3e8892144441bcb711117cab0854642ec1644490a3445d445515550548509965f85f88c8ab1765d4b713746c7b0bf4e44296a0d118eac8638388891564393e1ac2245587710e58827d6f2f213e558c728c1fc638410e25f83e8a309f4843f8c70a3b265f9795142ae4494533d254b51705fa2e24a29eaa9192fa32431ca5a8e17c2fcb711e27251c38852d474949f0a791267a421b513a296bc8a3962909510aa2149ca5e1392765f98113b60ccf94b14b325371391925140a34e4b393e8b84ed2f2ca544bf4344f42be9c96a9f82de4852527c2f94108723c23d5f0928960a92969293914b0d5370aa504bf13b16e2fc5188733c5ad3f1a217e1b327c638bf19e519190fe10a2dc5f93f5142fc8c94d0855149f8b793f17c9c8ab32c4ed1b45c4e4928b113f0fe31ccb11e2766791b06597e9b96a968a09550beaaa2740c2aa89a2da8697516f344550a3a969289289296e51cb397705d284350870f25884489287a5548505096e0ce4185715351c484cb0b743451d251232763b96a6fa165e84ad3d1464dcaa8449be0979be48cb509da5e13295a4227e4296525a8c8ab9231f4928b58aa9be9982d4968871468c921284264514aa91925648448c9796a6f8651234cc92962266648b5a1a0499368c84c8ee2729d865936498aa86f20cb10f610a4388f12e04291932c449624a49f12f2ec554a31211be21ca713b12344451858a5e0b12149f25a5984ec969392d4638bb24a4e818d4bd4510a4ec215854444bd191394344656504f8588ee8c90d2d44e5252f41265a897a2221443942045514428b527229ccf04e47b4344bc8511e234c946c4cc8d9a2058a2228468a36594ab8ab059c97a72272aa97a2acae8aa91111a2744c9622a85546889d1552d01dd391545599217a1929985ea5a17a9789914217646cd10648a71f4b121427259911192328234aca3625a5192f49451492a421122844849910a4b4b545ced))))
(k 10 27 0x9285bca914345c6f93325e4a54704b96228e2645889d20c52cd94448692309985eaaa2844c97509996e1b25e90a2ca41a22514548b50b710a0995f4889b210aaa84e91111617a428994cd170df4bc2d44286748c21aac8518afa665888b8ce13a9189917e92a7228632c6fa3212d0d95551109da2e659452661666f94327e1529290d0d91322dc888588bf16e32d652b64ec16e8baaa52c2152d0854342649696a14692a7227226a6f9251522d4a894527e97837d551474941e55d155364a290d2a24fd0b2522722ae2dd2d25e37c4690d48c4446f8694643445f8444b293a28c5f8ab25a3283b8652c4444bd14216e14742d2525e4e4658992a46c83486f89e8a34cc9d07d284968ab10e1566589c97a17a6c8858b72a48508525a3655507b09d9be858ab0df10b1be5886f8d22586c97e1b29785b8a58ee2f82a519079434a32d413d52cd927e2a4658b110e494518b52ba62ae24f84844393345c2a46ca2225a4b85a94e08f48c8b94f31c24c24a9089e1bc538b53546746c8c74bc2c4df019ccb45c888f228c4989d04481bc8919c3b8851468b96a768a905a9da274a71b237c32c5a9ba1326381f52f12662818e8d8ce4dca385a8428ce18e5489d45c0a931d0d23c4f42d4638ce9188da4213a214338a9444bd0969da23c48d3712522e23c6727e1ba978971be5587699e35539054a2e22e16324a8b99e5e8b514f27e3b46798e37c09a9da8c8a958c88a5e12114f2a4bd25e32c539aa28e21c4b89299e44445d333148d8224ed21a1ba3b41dcb52c4538a918e36446c4f458a2e4844cc8d98e3441fd3f05a8ed46d2f12f061484cf2f46a81529093f2be8b85ea362d4c54e413f29e5e952021d4524262a369788d1a23644bcb512f3b42d4b11111a24b87694e0a145c6299e16a6e8df13d19e4bcd5554831110495114b4dd0dd4841b51b0ed4bc2c4d91192a446cb512112125a9191b0f24d46898e1b215511a63a4218e43846cc74642e8b13144bc5a92d4342d4a708caaa494132549112f45388d1da1e4cf0888b33749692913b2d490925266434df088899996548308888cb09c955143514cb484a931432d0d11a1e429a21c53a7a1e4850bd21a688999da2226e80e63697a14511932cbd2a44290d272272688ed4b4484b525e02acc532c60d551da4b46ea42152888854942aa5485e8b107d10e548214604a9514a69110c2aa98a17a4685149094121a2045898ac687912f155514b512f0f26881c49097a2152d14525a4845a9da24a3b458ae28da2e4f897821486a7628d1b12e14228c538b11524385a89797a25c588a914e9182329b93f0ed11a97a3628cc7047a464dc9d91925e4fc5390d2ac31c9f9470c74bc9e8a71964f86a8ab17a29d1105e90d24a29c76a3626e8888533c24a8d8559da4b49e82a45e8284c525a18a928b1274cf06913a5a86290a24a4385e8494bd274c708525ca30ed0b528c9292d0b390a4bc8688d0f28892119c09ca423c87325a588ab10a27a4bc9097a12f0ce1a4a90de628a306f2325a85592e04f2241743c9622a4a888d27a5399616622246c28d2d2f42a8490f24347104395229c979aa8b9924d80ce2328dace25e5393f0ee25c918870bd0ed21a37453a664fc92842a5a0b1264315212228d82364c93e236769254bc16a154b11322a4648bd18a2142325a8ee4fc2cea28a90bd4b4978b10f21627686292f2fa46496a423749f0c925c1e49088513221c368a929ccb45c25a9e95911e2869082ea7e29e8d94b0a94bc5a9233543b46a9be4d8b717e5d92b)))
(br 149
(k 0 0 0x0)
(br 157
(br 77
(br 139
(br 114
(k 0 0 0x0)
(br 141
(k 9 21 0x5fd8317f25e2c46596d0972a49c9492462ed1127e61ca0811127cac96f0de438a309533cbd16a2aa19e518a18b3a924a959324554a794d27c27c952baa196f27e31c564cf0f22864e4a33145a488951111145504c50aeaaabc9714bc21ca19a91464e56d14f0a68bd4bc51a6e27463897345150b68970fe9ba4213e3444a89d0572d52d0c11665d42542442ec9527c429151832a42c4c10c106f24464946152438aa8679466397a18219e60cbd2f21f49d11534422a4f8a28c111a13e2a45d8ee5886489f13a3c83e9461fc6396a14e13f60c2ba4f94351c5d8b32f4bca4214731c2f8b10b103aaaa9c842992678bb1410c23445884aa2a11a5a88527cc54940910892541ec8704a8c24293e28c214cf1825e97112e29c1060de4892a1e4338751762aa4689f2c40cf2925ea722ec9189714e4e8aa86112f31c5184f99e2545d89714e5482c49f14e5a85b4a28a716a4f87918e28c5889734412f5045cccf16219e504790971942c4d116a9c92331414613a1741bc95304a712f0a30e2b9860aaa1464a8b12b24b4cf1972de53c5190e1463383046f2224b8554b99671bc2d52f32c32c8a85892a3145a93e64a1a24a2a45a8588b515d12e244c15543a8588bd0a6aaaa78850e217a92858959166584868b525e59c2a22d467a1aaa98225a44a7221a508274b13440974955511128468a6e12f2e62d4c11914e43388926e4b4908588a917a2ccbaa4a16a4a8968e221468992065899222aa8de0de9292d2eced)
(br 144
(k 8 23 0x13a9281453049527e9299222a5943d8a3112264b5162166b08a107d4b48c850d450fe324a78bc8a285d8ae8facf859a222ac306b1a5e4f864859aba3f98f147132a78bc94722a1c46387f18228d3f4945945986498e2d4b394358450c4949925428e32457569494a092d2c259ccf02f6a29963246087f0f6264518c3a8e9e94f25e4fca1032c9f25e1544bc8714333ca91472ed192f40cb14d46432c9191127e29a8c9475149f13a5484f8fe28eae863a7214332cbb092a7e2345d94326e1966492e2e6a78b695d29a4944a8ab32c4088d16a29a2f4468b52649f0f24fc5ed4f1432ec6485592e8a82a21968c8e1ae62f69b9332a467d1135e53c9f1151fc4b8b69761e53d12f2825344b94713749449428d4144428eb5a7a09f2a5192722726099e6286589297916653c5d83e8b259cb09822d458c65a322c250897a66768dd)
(k 10 25 0x12a3e90d28a24a4287b5642c48c8bb3045ac6891953427d1109559c09f5acbd18222286a7a0a918e2d460a1a2ce9e865860a1a5886e92f24a435790bf93d16225e4aa4a5989e8bd28c3748c92506595932429cb10cb13949488b1a2bab8a1a2d6518562857509f0b599e0424f97a1462f48d0254bd12e29c3f90a6889c9ba2327685196a21aa7876a6e05e922434cb1ba1c4688b50978fa3448507d21a21a5898228d2510428e768b112a4bcb88b50cb3742f42f4b111a2545a92f27c3750d1b419225e538272aa8aaace608418f66789f434bf814e6096a8c86086796f2febc8b321a2229780dc44555494388895cc3049514259c2e6c084448527d192f43042cca3a4a31c59c9734412a4f96f16a59c494cf0574cf15c388d112a9789d4dc11917642813d253052f12a76ac621a12a4f46080aeaa860af2acafe12e58a4a07f494a315d0c88ed494b8aaa59c5090d5d428c17a3e982182768dd272a683042c463a7a21c378688670874649f2f433c46555182344a317f26e4e8ac93d18225c4e8a349409e8da438915fc508bb3b42c4dd44416a589672ea16f12a5e8a0a9e25d2508716a768768bb14231c2324fad625492a7a1a25190d1ba65af604bd11146968c118e5e828a88afe524ae80aa48d112d24b57f2f4a10fa6348883d8e231c2f84f98a32425e9690e25c378a732c33cc10bd2753d1515349c82746f09d0e22922ba97982648469a2192628339562f4638418a48c904a906c89821622aa5cd2f4e430459cc50832f43049514911c59daf14e5199e1491c4428a727c5bc21c10a5ea5e2c43249527c0fcc10c93145bd8f18e25ccb43418296807e64a5e48c2c58b0c159c2a9734344c89f2d42aa28a1625ad673042cec098529a2c2d79734bc1422a5550ea3d8950cb4f4918b990a86969232030a32aa93d2644652d3b4444dd4cc5545d5611460a732d2f0d113e31c2ea2aa3246394662ca0a4a5e851a7219e2144f8bb12a26664a1a1622aa4a863a3228c1226494e11a4b85390d1425a99696899021a28ebfa4a284cf4b45d8588555734b4970498cf2664a94e2aa2f4b2a720c0a4a969392d4c1021a608972c52553c4646598a25a6e825c32c182b9a9aba84fa5e868aea82374aca929f84a8c710e58c8689714e3441115345044f511174a91111fc444ab11a1e44a93e2744bc146ac8ba444152508d11590851544dd5d22218ab184295d4942c6555112652f0978d127a5542147b444ac8cb21c4a93e12513225e5093e12a6084bc88aaa4dc929466797a18e07f11112f32c929524f87914616427e519822ac4b98a2544eae21522f43787f009eb197a8882f49f1264ca5e13213e13e5e8ab2de0fe59a2209f31ccb21c21a979330fe608791462545389719c1824b52514234427c444cf3125e96725e12a18a5195915202a982b99411425e8539a286a720928d1444494638a121c1424f8891a21dc284870de6597a2541112ca67aaa4e4a314e17a2a4428952ac4c8ea02151108532c9297a2820fe4298a24a314508da1e4132629524f8c112e5d850c2649f21a1a253a5e28cb50d10154712f44e8794440574a11fc2549d10a5e99e21c3c8a90cf5bc5a8aa87f29c4ccb788513a17cc71a219e4353f28c09e10d27432946234cf10a19e9e8790434cf28c5d8a91664a84a90e2aa1c419e51a1a4f4c716a1674349e92514510e4e87109d1a4a73042f413e21d0d0a156497a660a927c214bd12aa282ac6092a2a4a715928659cb50868d10ea21ca728ccb32515))))
(k 10 28 0xc70c71b25fd411a2244608b1494b094d28626e304b5923484998324908c131c999394bc18748ca6a6e3045d8a7156324bf93325e658a31be16a9989516296899aa250c658a313e2a221cdf12d25ea58b3b0e30427d4512e5dc27c27c991da2f4b18c110632463a6e162374648c117a27ca3a42314484494a198e4dd2312d0ae5dc998c725e9f89193329c4951546410e484a398e48c4b82ac4f4a58c126e10eb186e2eced2d625c4289f4b49a821d2d12e0de599512966e8a19354e409298e5e9672422c49aa8e4bd3312f2468a85044953331cc50c729c728998768d14bc729be888588df17a0ea28e488ed2aa27d19182324949211254cc6291533c28c63823d3d22232c4bc7b12f52c9c8a327e32e3245193d25c558cf4cc4f865821c2d4cb4cca78bb13e50d232720c14cc4f9634bc678a30c74fd6730e5dc539154345541772f41dabb88688f53cc921c13d970bd15c29ec38a78a79924f8bdb2e15c5dc548ea4fd5533c0a12824645ac992f49a8574a093e53c1f4c93142f5251da678b54dc2ee4387720c0aa4d4a69190a9086a2260aaa2cc1847510a43ace1672d40a916a8c88559ca786f32e648ce18a4fc3149f99220c3144348892d22a4845189f98a648676a433d8d0649524b4324ed5fc3b5711a20833b4c10872cc97011a9fa1a2be7699219c3048326e2d44f94e11959c264494aa9da9b90d11e1924b86794e21a5a89b93e488a7829a27c8690e2c460977242a78570ee678670ed29c2be8694f10d33c51983242cb861d0d1422e64f9492fe29d2f1970fe1dc8a97717a9f88892f12a345a70bd22209624c53992224688b316ab3a722ee5d81322441dcc1494998438e26bc9ba3250c5095d2920c1464465452ea574c529e29d4712d0308b524a8a9921594941462e2595214954709fa4a8a94f0aaa2a9789789ba324cc5a92127251c4dd4f04392f45499947514b69612841672b28a90e51d492f4132524bd4446c88a9a219226467a6a16a21caa8791464fc55405d4549f29a9b94f2929782f424a5e8d116a4fa3253d4703a9321f49285912f26e8a99e24a9c98a14d296b385aaaa19ebb95f1254dca79391a2768054982768b33248712227c2a43c8a716a14924a678d114e2d4a5a9eac84e8930b5344628324a916a768648b52f44cd390bd0c13b42aa769921da304b318a34427cb55cc4cc3d96d13e4b4a48ae92d5e45b51553d2f0790932d4314cf17a9f821c1747d2f4628c924a29c689468698e37d1b))
(k 9 24 0x2c4df092a5aaba321564b855a46286868abb0e1252151710d1be61c9aaa24bc4dc9194f29243497a9617e10a928bd2a2315111b2222434445254cc5aa1a59ca595b29e5249e98726e42c137575573125ccc389692e92923009a5a55c344974644353311115d32c4b89945c6c86f92514b1beb984dcad94f55d5d07948c5450d12e091495111114cc196ae91116a265171b24fae20df30e8c86faae53c8b862a4a9f832c12ecb937494b3a5a26e9788ca5226413a12258a6e4bc5089296a4d41b52d2526f93312d1812de5752509d1423446788321446492a6a25a658c544455c2fc1a4b689155c5d5671671964944b90696a1a0969252c43ca222ba9989517e5149f94345d63042a169b962928a14b44354529a2aea59492a250ca093d1574944ba5a2145e8a113261ca89411a252d1109e95b2a29b824487494df10d4fc4dc85a6a0b54953310b4a4495230731112140ab2f51112d2c49f9221e45a89945d55143027cdf2c52518a2f45f8b3152544888d9266058aaa5ac7d2164cc7693d29e0b1464df0a30889464f84895225c4e8588a92cc244b504f9222cc27ca916a1065897e92a5a04b8f610e428589962d44a8ab84ea225fa5a1252154527e50c4c93345c37d2951c16d05096a505674b45748712d25cc385fa2e8694f2c256c2c410e65a2e30651a4a524554428bd2860fa9a95b2924bd112469c8e5))
(br 114
(k 0 0 0x0)
(br 156
(k 8 22 0x4ba664d465b224fca0887434ba95917e2a6b78670ee21c4bb6e69c4355718359c2be5ad8350c2b260cc69712d68692f2a6cb8ed2ca5452d27a51c9b821c4dcbd15626e0ea6f96f4b44c8b592f4f4a49435542966faca4ccba8d502750d16297a6a16b4dcbf4440d260448a663546585d54312d434c194f1965882557521c92838a6e2c20a2ad65ba86554968a9a1a53c5c52519613a43ab20915ac2a424488966222588c58bd56412e27458ad65ba6632cb6a7a18d32cbd93d2d655c55ace16e06e6583daae5f8b38ab2c62cec197b3651718125e25c9991718152c2555b16d5545b48ba865949b93d24a5152908916216e1fc5087711e9989686590e2fc4792210e2845888f17e3a85bcb395728621d172ba3385753327c2ca4b4b71622fc65b6a37d23)
(k 10 23 0x21d23514599be524a793516e544a6886a8226e9e9252b624a2dcb39512324dd0b2221be4953325e45c65c6f96b28242c9785e9111be5b8a1a4a26e4455729e2ae65ca592f16e998998ab10e0df52d0b4342169285ea9e5b4a193d48c4bc8585350b2dc434cb137444a48278de10e6face2465ac55d3345d2d1231114945492928a0ca0cb494b10b12542c4bd10a12a214a1058a1650c8696a16a28a929292464cca90a105faca4ea229684349281dc7355c3496a246658928a5a321a28696e25e8885892e07b48cb337c25aab89929a50c88a2e36416216688a6621a918ae96a4dc5151727e1be2c48b92f1662a45e9374645f81dc1d4bf0d225c9f12a166254cf10a2ac6c84b9422ca5d4a289b91915d26e88a4a254b397a137494b109791e5a8a98588a9a4a3595d0aba4a435a10a4a464fd170bd216418d932c22c928b53552d24571086a5227452d191524946c85a8a315209542c25443a325b8494b72c45f8284b713d2321f5670ae84f42c6710e52d2f10d53d2d058a22998888a48b128a53c1ad3f252b585ba668b8ba85b92f444a28cb2164641f41ed2f26649452d0b1162ac58897a2221c21ccb0730ee599be45c2ae928288810831021023e8948d22a4b50e21625f8588a90b5544bd4641a4b32822841be3b92f1662fc524ab8ce25d0d05ba4a22c9ba2e14617a588409662848b8214bd21d110851371b46c9571522dccb4b49f04b91119e2cd3302c4df32c264b31374bc438971522f51921616a8b8bf07f1462c413e54aae1664b867a2e1965f845c99850a6e26eb38b32861624b8421fd81133058a229b90d21645c2a4d50dc2c414259897444274cf1372fca28a91112145a89a26e33c8b8d512e9fa5a48ac61a213624a4f91710d4a4b50a18b4a4a125222229065897112a162c084a8c221416642842a2e22e8890b2846a84098110b27c4282150d284b54b44942d50d15345c284851aa04496905532cb10d2368d51428884945896a4dc949232b245d331d42c48b82f69b923494604c89232f45093d058a4a2f4ba8a7ace868b5842a4a25d1710b14b097495372ce24aae9171172851106b27a6aa5a48816296a1a17a8893f54455c5994529228c6594b15615626e27ca59622552d1062dc9f891a1650c9984b4b71968682a24085b9422c52d1224dcb50b116a1065ba4a6f85f8d10d150cd955422237ca2a4a0bd05993a2a4b8861152489811122c4bd282859334941221465ea162a42c55328216b24a588d510a26d171532545099652ca1817a60db316652c2d662db34f4532861422a620c911963546c89d5c44dc2c5256744944e848a6e45cbf0b31a51104896245c34943296254b54b49f842c2c685ae25e89b26609297a3649f04fad6998df16321d1111131427cb516f2c655cbf10b048a5a888bf28a4fccb0df56ca5a5e26613a5996d2164fc628d916a2a4a2a6a02c4932ca9b858a4a33ca49be1be658c517e2f4598a926a0c20d2488b485f88f17932ca198128a27c912a21228897a146678d50910912fcb509d16a6046590211127c0f4bd2cc4442d5250b526a1529294616a6f848a7e159445170df514b14b5190a30b537c929334a547)))))))))))))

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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1.H1 := by
  intro c p hlo hhi w0 w1 w2 w3 hr hb hs h3 h16
  have h1 : 106 ≤ p := hlo
  have h2 : p ≤ 106 := hhi
  have hc : p = 105 + 1 := by omega
  subst hc
  exact one_case (by decide) closed105 (fact_or (redAt hr) (redAt w3)) (fact_or (fact_or (fact_or (blueAt hb) (blueAt w0)) (blueAt w1)) (blueAt w2)) hs h3 h16

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1.H1 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1.result
