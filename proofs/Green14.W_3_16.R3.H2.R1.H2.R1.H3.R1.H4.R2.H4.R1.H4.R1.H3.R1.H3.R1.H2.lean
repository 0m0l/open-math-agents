import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R2.H4.R1.H4.R1.H3.R1.H3.R1.H2`: the innermost unequal reflection pair
is p = 110, the pairs inside p are folded, and the colouring extends one of 2 cube of fixed cells(s).

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
The reflection step (`foldM`) reverses every lane.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H3_R1_H2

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
theorem closedAll :
    ClosedState 110 238 ((Nat.lor (Nat.shiftLeft 1 109) (Nat.shiftLeft 1 115)), (Nat.lor (Nat.lor (Nat.shiftLeft 1 128) (Nat.shiftLeft 1 117)) (Nat.shiftLeft 1 111))) ∧
    ClosedState 110 238 ((Nat.lor (Nat.lor (Nat.shiftLeft 1 109) (Nat.shiftLeft 1 111)) (Nat.shiftLeft 1 116)), (Nat.lor (Nat.lor (Nat.shiftLeft 1 128) (Nat.shiftLeft 1 117)) (Nat.shiftLeft 1 115))) :=
⟨(br 114
(br 136
(br 100
(br 101
(k 8 26 0x15253c50d2f0a912f29e42cad88328c970d214e3e84a8ce1463b8872fe1ecaf81b48d17c2789994325e49c3595b21a3f84cca93142a499054a2a28c8e86d29a21c8f0468da25c5344691d0ca548999324a43d95b13743451922132448235272ba4549c95133e19cb48438e625e1f93306b2aa4a4ae9895144a82452f266478949120a724419d332a429ca32cc18a9895b1525341fd672824a4262bf92f2829389389e12710e28d5f45c46d6f1431bc85837a6607d4a54f12f474534a194f4dc4dd512d44a41cc8d2ba0e65484d22e1b41cd4d03296a9391d0469521b48e89990e2453712925d3f)
(br 89
(k 8 22 0x27211e978ab94d4a453d0b1452164691508f08f534a1a6216aad91d09c93218a5a8472aa18c5192914b42ca694116d2ecae91d26213947ca1a32868618a7a9659c7313928a2d43a8478735748e92948c2ba534af9b533e19c4b8911312d485a1a54c2e92910a132a780bb1250439a4e11f2ba50c9916b634ad83d09a2341d8571291ec4bc3990a4753f0a30510f62a473252292a186709f2142789fa5e10b4a4ae91d2dab989489a1468f82a55d1324bc488af31e12abd8a5a6a0eaa4854ace2349c8aeaa64a48f075146ad83987b28533)
(br 83
(k 8 26 0xfa15f4dc0e261a6a4e44c5530c34651b1190c34555b0618cab1830ca9a36a486188aa36978972ba5041468ca7e54457c2da314654dc5aa960492a45a8a324c46ca9a1611946ca99632a242c979371532d454ca34a406d26e8f91a57cb195d15f46ca092914126e2353107b2628c8ada162964ba1a2964bcada2e1862eca991b25e1229a93f16a03e5890b11b0ca4bc9898a544535295145a4ad89f848ab63688ea161862f89faa626ed88b50af514216868af28c4b84a46d0ed4f0a5a1647c53c931610833149b8a9146a988db5e1ec4b91e06529a56c978c523e2d44dd1d1ec4488b8a923456c9888925e0ca8f8fa11b0ec254491322e8948895cc2254f05a15e4a45a95b18a4fc6d1291525182bd4d1372a45892f23d33)
(k 8 29 0x458990e613323c8b8993225b41c9792a2224628579625093f2b60925d84d2920e63b857a9e2462a42d9570fe2444488f16241827d3124c29e10654ad216c3a8b10de1ac449331221fc4786d2542245084a90d23a1744894d5a44386d08b2bc20c9f0f61842ed3f31c10e508a90de112479460a1a3e22c9517748c9996311a53c48c870fe244544931120fe50c8598e2a4518af2d431c2a44c8a322e56c2c4832ed150950951322eca78890da5146390659c0f656d510ca46c051534be863266514ae8cd1324a87f50c2256d0fa4649a88e87b2a44183f90a8f8548ce1761b48687322a518af30c2bc918a927e49c3b8bb2364a44589f18656c23cc50e62d497))))
(br 88
(br 102
(k 8 24 0x13713122e1310d47916947c1324d8ab5044dc0d5413143148fafa8a88da8626e47c8f09b85791e1649491f4546515b08647c498a92663143d13f1234c48d10a284a78398bb18622c296d294e2844f89b25c314ac8c725e53ca184ca7e4c42c92907a1e42648d09f284284bb0bb24c246a188d30c57862862a623b83148325c548c4845c49674ad8c48b7282a284c8fe22ede8a2a1a1324f93613314c4f94529a2dc4d83918624c1e4ad1322141953f1156fc4b8a129c5f)
(br 99
(k 6 18 0x224910469120b45592a08f224a111510c3c869069112948b494929e4d45baba10627c259630864cc5195f1151dc53d8b1335dc454c311a11630c8b85a1064553f1565689d)
(k 8 28 0x4914543417c8695a13e6282491215d20d570c54842649b08523c2b5330992d2488488bb2521c4448951342cc264ad454077224bb11610c5e45993310a4891a10d26c7f05993f264a7099a9a23c9497d12a5a43f89b2ba264a90bb0379362543b87f13e4c96a0852644cc8b24a45c538910fe2d44d9560ce2b4a315e16a21a46ca792707e154929412643495d0992b446c868b212229c5192511626841a524545496e0bb434bc90b27e4d49894129a16c569232ba4a45587f12a46c9288b13645c264a71462d4970991064e85388907714e28d3707f26225c9a92f2868d8195570a61f844aba15c1e84687313146c2344d22a25c9502f88d4dc458970fe4d8549021364e84285b93a0c64b8890ee534b303fa6212e9791f434264aa84e87e5685984e89b1941668fb0610cab8891514349984189b0ee9b83c8268ca5a4a71374552914521a136948b495a21a468918e62745848fa2a14e9991b45cc3)))
(br 84
(br 101
(br 78
(k 6 15 0x49112b48972b65bc8b8370a7216554ae91715a26c5b89724e9f94f0750925982794f1661cc9383e2860fead8732a64e42c88922a52c5988f26e53d2f)
(br 197
(k 6 17 0x488988b511549ca8898ace3145121650c2453511b22ab48244510fe1243a8ab2244bc8a91e0c34a48e88d26a1d447848a2e3d8478c30ce5741b9272cc30c4595b2be29c9797b1561228a88f4dc23ca3)
(k 8 30 0x2342aa9f8468722aab48a32661469a8a792e5f40e4b322a264ad05733446c519331661bc49039194234730512aaa988dada2ac0fadf8fe102ae8af89f8a32b41a5290ad5a446c89117454318990ea2cc4c4319172342d48b956d282441f23c54d5b13f1a52ad1d073236314ad8ab27ea685388b29a654af83993628c978248b52aa4bc5195b23a0291515600a47a6e09995d29a474468750de20c5f0962964cd4f136988650e62642dc7d08e1063d8568b24544a48d98608b2044bcc31366289482b96e598cf87329e4a461a2e0a31bca888b09e57c9987324e53c3aa6e2ac5313112f0926188f0c33144748109b98a5a88e946262558d4aaa0692d45745122a0a24894d2d20dcad11516a23c990308290fe9896b0f624445c4723449c559292cd71)))
(br 102
(k 7 19 0x27c5b88d13258c16e9890616e2b53f09ba6646cbf98b0fe45cae9671ec4cc7309ba3e9184aa8616e4b8539262d61d48b93613f1241bc9525e09d29c7f10246c55d7b15a27e47d330ad0be1fd43098a66a78a192e0fe2649b30c314ab09d25215c318932861cc408ab12a54c4c48f11748c1fd1516e26656853a9e25caf)
(br 97
(k 8 21 0x8105b906be94f2da13426c990a225447d4d07d17c2745a49b57426e53c512ae26d1d09928c1fc8d11f09b91a3d83f95711c4288a93f1344b8a6a6213a5b4c513118a2048fa3a2d22c24c48c93f56ca893525225c47d1b2a6534710c52ce4c8468991f40de8d84688722e408972525194e25e28c5b8af29e46c13c5194e5684bc8f892544b391b13223e2b63d8be48ca1a6605f0a22dcad2ba4744691b2d412426456a5214e1065552f16e26c4b87327427e29d330dc2351f0ad2d4b3)
(k 8 30 0xb314f05512459929236538248de24c5586712e27c124af024ad6c6824af624e2155d15b45c2cc5f09894e4dc8d8ab4cc1f459ace2622242ac5989248ca689713e4782625d95d29a5b56906f55c4089f12ea185383993e2645089714f26e419172da4885a420c910f2539232865745794f12e1325989311a56856ca71fc45ca189914e4d821c5312e18c9186712650c5592913215a5996a0408633165bc23d3729c8d9151121cc1fc83314919430491a42d45d87b15a50c949231064f88b9360a73145a9660fe26a9993a13a4981256957420c8d09d16a2b43f9332ba4e4489328f81bc4307e11a598ab13e51847d1b156274b7))))
(br 80
(k 8 29 0x468ad083099434928572ec4e85a92206f4349b89d53c1ec5a85a93e2447703293255c3d92f2661f44091608d2dc7f08329e22c998630bb1dc3997731c1a48f87f0e68b823e5688331c8709f9064981f50d25c3148b88712e18c4c91e08931c918730fe25c5b88f28c26623cc518e2443f87d16e46c8b95610e57831c264b72d66293707b2d44489f0ad234438930fe1cc558a315e25c9b1531762ac5b8998aa20c2048712e24c518992ba2743e8af0f2224a709b05791e494bc9532664e4b489327e0944f932274288bb0bb1321ccad8c70fe21c4789b1024184c92e1762654f0812ca234390bb1e420c628c71a452ca993325e50cc195b0fe23c31d1709f48c4da3e13e2ec398930c645c4d8971323b85789907b25c4697326223c58cab94b46ca9879126538369566682c88926625c2ec9910e1fc4888e94e14e8b89b0a72ac750990992d4b3)
(br 76
(br 102
(k 8 28 0x9b857894a869193621c2dc8f0af16c2bc8d09b30c17c8306d27c49817d433143c852d1f1441190911ac8f48cad08f25c15348c8115aad8418972742554f0ee10223c6192f2b6534cb0790b72325a43a8934a420d4113a2344b8658e60cb1cc4e51f29a55c9b98a9f8578cb09b4fc8d89f0ad23c4a87f0ea2326294d0921cca088d1ec4fc2b45b91b48c5794f0da27c4b88f92a434bb0931961fc5789b1064bcab0b721622ead91927212e979532ee29a8d91f11f23259c4993315a3153f09723ca704da6e23c4bccb18616ebd89398a2464887f13725eb0861afa26e3c820d372ec2f2a08bbad211e929391368f83c88106b694478512b515)
(br 98
(br 134
(k 7 23 0xc294d50ca99612f255ca496321628a8c82d4a29669386596f25c4dca994529a49ca1a3626e5348cab230a326c694b1492452f13924e5c4ba96129a664bc9532922cc00e8fb4e1fca792f05aa5ec68524b522449d0b0a75bcac95756c4bd17)
(k 8 26 0x2cc27c534b70f6398872de48841a3611546c1694e1542ccc30a78732cc539672364b88aac222e4d88a88d2424e49996d29a478094b3174245370970692ccab07311a29c558fe0be2dcb5053cb726e26e4fca7244618a6ab203a4782d16a10a2e846956236909391242dc4d84b96a4585ccb329e45cab95b14e4dc5a88fa3650cbb09720425c2dd5b12106749c48541272286999665dc4588f0a71568b9692ce46c2cc53a3e14e2dc7108d0a24485b893966918b697d4542cc4b91f28248c4396a07b2ec539152424e4458ab0a29b93a1662044d830a3235a2896f2362245145392e0540c42908161425cab08f53425c4e9a525e5f44596f5b4465390ab2342acbb09d454ad))
(k 7 29 0x1664e90d06517c2b4550e212e4580e25693a42c3791b28222cbb04e96a4484e8afa1a47c378551162244909d4dc2cc0e4ad23423e248168ce20c458790ee1f44292f0de4a82da3208332cb70b50c62ec4596d16e214c309d1fc2eca313e13a2ecaf0c30fe47c5b89f0b70ac30c8b1462bc9c88526c25c4e94e1062dc498618b74fc2a8970974345387d1362144f8a315e4085a49d45425c2ccb512229cb387d0fe2bc4d9561cc3a88f)))
(br 87
(k 1 1 0x133)
(br 102
(k 6 20 0x14e05d15626d1912e23c408832b4318538fe0ba3886398a0ab13a164cb0f64688a8ab1163485393e48c27e5348a8ad47c398cb2962328588cb1261c4a453ca6a3eb4893a921064689b14f0c6bc91b246204b7)
(k 8 34 0x14411a5b8ad04b96e48c359020c63786726622c4787b0ad0e43a8514479664f8598e60e6438494641bc5929a45c13e9988b1a4204b51120be23ca59151062143a8630e66382b4c51021cc3f88916627c5393616a20c950468c648c478b312a20c538810ea1649d11927e15aa689d2aa5a4278830e64552912613a518791561190468b718a56a621a48e8792042b56f05f5244fc9b11d19424e988b70fa5b48e88d26a164a589b1b41264094907e18c9b8871163d84092a0a2b494d11208b1845a89b0c624cc712f0c51945b8ad2cc2cc5b82788b1ecb785b8da4e8418b34545184685b90224c9712f10e2543e8970ce2744d8b711a454ab09b0b725c558a722a20c7f05113a3988c869136478598a71d4cb))))))))
(br 133
(br 88
(k 8 30 0x1334943344b84d95a2d44a8bb1924cd430c54b48a89b93327e539270468bd29c4f8b515a26e638cd17626e2c89918a2851b0c719a4284796e09916e4dc9185da7e4b45088f18a5754320c23c2252516e2ec5a53714231493a9e29a46d0d0b3a4a0af2c694a8653c9f8a11ba31c629355042b43992722a53c53ca713337420d1b1dc528428dd15a2dc529150c929c50c6e86ea4a479272f2286aa8a114d4355102b54b2ea5fcb7953141544b08a910a55d2929a4fca395d1294b49a95521a454938911274cc628a716e5984fc0e256a9e29c9991716a14f2ed2509b1fc8688f19224a63a5211e5796b25a9595b)
(br 100
(br 101
(k 7 16 0x9a91d07d2f49989925a14e8a9710a393f4b56f1390e222a48a3621aaf91713f0710c24b8810a21225a89f9722865985a8a71ec2cc3da6622e8aa5210a1224b8a522e12e538234912722528e8bd2a45bc20d3f1bc25a5491d2da2348685b0da17c710731fc11e599721262e44491521a29c4fcb306e294a346427e67cb30c525c9a8b094e11e518518de1fc68cb550424c2b62f9664e4998b52360fd27)
(k 8 21 0x29e14ea29572b6127284b314f0dc282958b614e3f8a30ce132428378b89292649194119a49ca2a6e11ea88c70a319a4f49391d2469985986b2662e6398530ce132429630de3143b84ac9923c2592718e5559309395b2469b91615e314a589b92b29c56cb326a214948c71ec1265386e8460ec4192913717c1cc6b14a564409610cfa6e51cc5a3225d1b0832362cca883f8a129e2bc5c93306f23c23d1b13f45ca303895e918b69492522cd350af16630899a6e2725048b94f17c5847d16a11728c7705995e1dc3e91716a31c6b1414ad43))
(br 140
(br 92
(k 6 13 0x91943266544598b72c22365285944497a146528ad19a435390bd1334a4518a72825b53f25a0c74945d8c54742664c89fa3a2724cd4109908f4746f11d08731ca512b45c4752d12d1174fc44a5214a8d8214b3494cb)
(k 8 22 0x2b25143685b9025a43f8a315e4e44e44d8b322a1fcb686d1462bd4110d2442452924a23424a8a9651391c428ccb0b350c28a6598a0e63145b92227244865a362ecbd08b15e50c6285193226e5d91712a26e46ca709b98e998a19654ac4cc295652b2a882dcbd13f28c3ea820ea25c448bb18e9285e8ad0ca5980ec3e97a3151d2842845e83d92318a4549494318ea089495a1428d85e98d266388ac91a1592648904a5614fc9192b14e4cc9b8650ae27cb58c518e46c5e9225443a846a6a66825a1d5292ca2346299620445c8d93310248cbd2ea102ac8a12a20ad4a49b95d2d20fa9691b266a184ccbd2b650c568c51665bca793719a26ab4a720b32d265865a6a4b43f89f15e59cad92326ebd846c6597a22c9688d1325644f8b70de5185e94a1461665097612932c9b8c5474a9))
(br 84
(k 6 27 0x9984c88b97a2d45b94f0378b72f628d3f12a1645a4972ae61455d4d0f60d21ecb50695543f91532c5e4bb1164dc1eca78894cc17a2447d102534a70bd1ba454bc88b90248c568af0a24784cccb0cb264b34a4508c5)
(br 86
(k 5 17 0xa315e1b48112232c9186e97a18920479051544545551511a447a5256c868a5)
(br 164
(k 6 16 0x4fc29e6593f2cc4fc710c09962a96f24e1665d84c88ea4a4ccb2a7229aad84a45528c1225996e1228d894848a82918dd)
(k 8 25 0x2824743345e45c53d2f4ac88118e5452513d11413a5e8ea166999530a0932868478c713e28c3a9332942942ccbb18a538929332aa2648691206f474a0a7e266b289f84489b18e504a789516a27426c8731255ccb02fb125445789f17a5985991e11e368c487512d204a30a7a72cf823c4d8af1761b56914e27c32d412c2205730a792d32a2f9410cb2cc32d8518e5b88e8990824f44089e8e2334b0a4a2f259c4ad411462829b88f09f2ccaa8669224cc5aa460cb16a29c892665851b14323631cdd4a43121962e8c48cb504aa8bb18e0d629c4497a29e9ca525c42869488924e5c50d0cb32227c5ba3a0912cd611b1183515250dd09fa526586b16e0cb4754116aa88a59391394dc53d330a1a8253c9b97d1125543ab0a196868495294ac52d171ba166b085052948cb8ae6173184a514346ca38185395654d)))))))
(br 134
(br 100
(br 101
(k 7 24 0xb33142364b81894d252584a08610b311a524ad87f22a1957b0924e52f33e2869d83fb1e0da4e56f0de4dcc32ae12a29a4c48a9412c2978a522e51821c3f93225c2a86d0d21c49884b9020923e861ade18a4586294e0fe5189392a24e5284bd431bc57ca491a5a89b85994122e4ed2f286166938598f6254418a50b319c29c8706f22c4b8a30fe16a4092212f12e598631025743787d0fe22c8d93714645c4691e048a5e598a30de1fcb9)
(k 8 28 0x52cb194e2e43e84712a2845291718e1c44992915e1cc30c454b30a2204508a50e258c9595325214257932137454b0a322c6ab852ca194d28e4bc9918e9c818a6199f1024c4588710fe31c9ba5e3386189794726e5ec598969222851927a52ca69571632b255d431415144b4b512b45ca4ab612d07145452a5e2045893123e18c5a91d22e21c8d09c9494bc5aa760a4ab6224b1896b2628aa58ada725344e5290952728aa5e2824e4948a116a9d89f57c0c34bd5b01fa5e584b991f12a5151925259c47d3b29e12e2ec5c89da72a1847d4318cab83fa9a23250829d2f23e5ec8c8a116a50c8d14325e2bc4f9611625988ca3a26250c8c93b45c29c4388b22e479460a72328a8c51374c4bb96915f534358b191e26e8e897a5611ea3841a8645d1b0af16a53c4588712e27c378890e22049b8bb2ee4544a87f23e4ac20d1b1624c527))
(br 92
(k 8 28 0x232514969892e24f4a482d0ea5f4ab96514105d4bc2451f176594658754845087126e0a315a55d431364ac97895a3225e5b8978c332d2908c9662843f97d0e255c9b96556c9384ca2e4ec2dc618cb47413a484a595114249c4a8a192230c578b51121e43a9665945693b22e55d7709088f32c2ee428750f232c8c96550cad9691762b4ae84c92f3422243a93d176465390514745a54b11f23a2dcb288f28e32c95aa249c5051712b22eab89094b0c22b45d94e1465a8639425285549697716a49ca52ba624c89812ca284a491746c4bc25e286c989d136908bb11e684ad9665dc504c495d2eeab9272361bc8b8ad2c44e42951d11e4ac5685297614a658a0b0225e3a9171222cc545432b22865886398a5142d5271435248da9a08ba8246ca31212142157714e4acab8af18a5942889119a4a481)
(br 142
(k 2 3 0x2729091b)
(br 102
(k 6 24 0xa1a6255c348a1ab2254658232a9a5e59c9e8c72a226c8b91f2964ec409572622a295a2a1432c49d97146c5646d0a1962525770ada32508a2a72252b4889)
(k 8 39 0xb7294ad9672f2634b4897a561fc509321d44694f23e554ba9492864a4a894524e8c9570a31425b44095f25e30cad9510ea49c469594e424cc70a122a49cab951224a58186a39552964f4a512a5249c8bb18e8d8538b315a4885454345c51c4e44b8cb2a65a423cb32fa196b29752c245c5691b11249d192ae15918d0e654cb09152da49c9688b484990d25944486d2ae514638ad2729784c9221d4c5117282988264a54ec4e84c96a53450c4a48aa5e29a50d3724e1128d894a560de5d8618c51640a22245092d2b449d290b24ac528ee26e4d91f0a191531cae8a723c27630c8aa92574234890e415a5249b92931c8d89d16a2b2528a312e1744284da2a5f469096ab21294c54d50408312e568bb2be9891f13e29a4d83194e18a8a9411462945a8f21124c82e2949864ac938c52cc11e282a489d22a9792b2765dc2851f26e4c44491b16a2942dcbb11f166518448a531cbc82c6599862ed29484b1)))))
(br 138
(br 100
(k 8 27 0x2be0baae84bd374643089113165430d570c35a42ba56c8e9712ae5ac4898929d511321c4ac8ae96b132a488517153428c8f91923a5b46295111f1fc358850ee20c2b87311f23cb48dd18e9c92915316947c429572a256d870a715d276979392d62146384c95e9589c9292aa564624ba96d4ec8e93f24e55ca695b24621462894a5654579062a7a52c9f94d2f65b49395110a8b82f4588c74bc6e8c52962964792324ea0853939262574a096708f47cad8c324e59846cc50a730c2f4a094649c27623d170bca3618c3d95111e539270a74fc1cd371791fc4c49694d2b65249e9370825542883518a19451986574314992a44a44ac8f2cccb)
(k 8 28 0x958c394e1965e5551862e29b89793924217a5392d2525e42cc3e8a32f2574aa949236618a39212ceac897aa20b34bd3f1294941665e92926e9385ea3e1324849ca562b21d4468bd0c3544cd08d8cb5acbc9222525d89b855a5ea089b96f2b6554ac95d1764bc4bd5312a06d204ad23613248a468c8b0a3a1964ac8f96111e2cc5b96514e1d4584cd25a4f49c88d0c3204ae91d4c4638264478ac92111a4dc245410da5452f12f2b463840a360bd265394649d9172ae4c4c515526e1d54d1550a724e5e95f094a6e4ad310a726e48ca312726ea489ba822144c89ba4224a554619662622ccbb1311321329595b3144ac949212dc29c4ac9b8a32462145da4a1fc5b96d152574b58c559c2d2544908592565843c9654c51f12925e48ca394d11e5ecb69272b2276ae96b22e2644952b0a72f46e8c546cb1))
(br 91
(k 1 0 0x0)
(br 144
(k 7 32 0x2e416217c36a7e132b487d11a2f457a8627e28ca12de1864b8a098a1965389f96f13247d2f0c51ec1365ea321434bd632628b850ccb17660c9891f49c9186392519647c539472de1cc8f14323e4644f8af1562745a8bd1324c4099215171421ccaab26314a48a724a53d3304b9232761bccf98f25e246428731765bc53a2e8d853d172368e95326e4ac59939)
(br 164
(k 5 16 0x51a36544998832b62cc9589908350c5689b24e49463941)
(br 152
(br 86
(k 7 31 0x50c45c9f93b296544a79371661172a43e8af16a27c4794b26ea18b499a9488dac219a2c4a1a5e2aa4d85da9a06690250cb488929a4d5170d24892d0cd4945288d08d31c25ca10c33142ec638cb164186334998a324e588bc92256c9b8a50ab0e2638b31963c9530af48c494234c712254c9b9611022be9789b14a314a59272368f8544938a74a4998c30ba574528c71563146692d28a8c939)
(k 8 42 0xa19334a45594d0813344ac8f11a5bc5786598a2ec639450a704583d2e649c49ac228c6556f0831344fd331124ac3683518d1464cd2911a28647847a9a658a114a11e578bb12f14a2bc5d9732c64aca2b161463281a4cb1cc63992054996102388a1584a18cd0e62ec5288d0ca4d49594d4ec11e554b796127630caf95b4bcb10cb0cb50c938cd26a4641466498616114e4cca6996628a51762245589b1751729605f286286146c48b532e31d732be15657d2914212f2a49996332e334638bb142378b11432664ed6708f1863f8a1a4e11e2fe31573286284cf8b51764b493a568b94b2328d86191b494a9851a460a350c449832c652c999232ba4742d52b19a56c2e941122534468a515e23c6294511b324639251ec9b8b311b4e42726242f95125e5487d18e174388a52ea504498b522e25e5989f0a32ec9a91924e26c668c52c24951f))
(br 80
(k 7 20 0xad2244b83d8a292e4c93d28e4ec17a92a822349a8c909293252c9d95727a474b391f26e4ad3f0c92a4a982b64ba3229c26c7b2ae4cca993b0b94e49b88928c09915a8c88345c5a94a1525985192519a594448c527a274aba462728d8b1)
(br 72
(k 8 33 0x50c9786484b8449965e92d0b933428d1f25e2c658432d4313620c5384a8a732450d2323e0872e4659462ae5854f53428c9788325a274398ab19a2d45885f2c24d4568cb31c0691921f45e96112a6589d0b613c2b94f50c50c9716255c978c7146136b188714e2868f87f0a348c99a7e9486394a26aad823c53ccb4a48da3a18a18a2accb08f50c958cd0c551456826a5697917a65a5231c2524cd3f23a504b288f2e42525696123a2bc5588f14a31c518970cb2f49996f0e6b492346517)
(br 139
(br 140
(k 8 26 0x58d2f584568af11262c4d8832de1b4aa90225e47c529724d46394556cb392b11e186bb96908f97a5943b88314a1844a8af25e27e47cbb2564d4a09271293342e53316923c2e54514131420c4792b3242b4518af256504479690f663a8604a53f2a54312f1ccbf82db1614ab58c52b64ac544a09565bca28c70aa98e2baa184499a1e431d8b18a26654852946286a297223a5045e9690f2514458a319a5bc6d12928a4ac399690e24b823c49972172a19452524acc932c254a296924e2bc4785c88f49523)
(k 8 24 0x14d0a6aaa26a2a48d8cb4ac2b46d1575c4495412c21123d8619714f45454f4a426a56a3e12ebb88117316153c419590f65fc5195727a554b59632769f82b4bd91b4a52307129425c9aab614d23e146a8a525b44692718a53c28d5b11f2949a9254bc0ad186194938af10a6946388f16a26c648bd146588418af0a326c4bcb113f204a90c934646d6109524aa084fcad1921743e92f0a92644e8cd18e23c2a4bd161534c294132c32452c66ad25f43348127a13d4fc650ad64c2b4cb0710fe4f46189e30649d8517d0b148d2b1230da4e84ad510da2d49994524e46c5189927e32c918a95341c44084d96228cbd06d50420d612e5292b629543))
(k 7 24 0x2e694899a86474498ab13e2bc568c70ad2c495827263972275250811622522be6494d47c5591d2565b51b0a7a662b44c93b2a62c4aa8832b650d6111a26c2c499a6a14b5455911f49c2a4b30a92d424a4cca18c74a4388812e25845795933423e50c3d8872be4ac9389f3244589718e2743e8951362cc588ab16a4d541))))))))))))
(br 132
(br 90
(br 107
(br 141
(br 145
(br 133
(k 6 16 0xa48a4ace494bb95331e52ca299714e28ebf97304fa8e9c81ecaf17e514888b729a54c2846350c59c2a4bf13e25c668af2c6988cb)
(k 8 32 0x29c5b8c31152fcc197f13e51c4e8588731ac57af64a46585248d1a22049988a82fae21bc5788a9a245ca29620772c5a1058a7e2e22c4a59452ea1dd492fc62d8f02548d2c57f1422e2949211752f44cd6108aae29cada16234451c4e94b2ae6bcac93913254c659a31a3272948bb2dc99a4a15509131e624bf89f12a265472f2c59691025845d8588d12f4508c922232c4e93914b4a4525572c654d2709497e2dc6192712e63c49493a9222455ccb14629d970a726611a578a34bc03f89f12e1ad4728a64cc18bd5b453a9a54cb495508d5fc4e88aac25cc0891ed4707b60c2c57914624e4c97d2b2a48c92422ed0d05f96e49d3105897e2fe27c5e9651925ec7f41c16e18c4b97616c518af0e21b45e95713a12e58857a8e1dc37851d2917e2ec3e8c922227e52d4d0bf1624e85891a3f85f87f27c51c5f8bb65d43))
(br 97
(k 8 24 0x4c89d11107b13f25c134a30e22a28389907307a5ba521524683fa2e23e48429a8e1969994921a24212ea887322e4e89994d4bc51c5352f22e4cc4e92945412f32d150e251c82af64484c89d12a5f8a18a916e508a199222a1968888d2e25fc2f84e87751c4a4a31322929783f8519128f83f83fa2a5f84487713332c7304ba5e28d0d12f2f450d172c44a4509050e64344e8653a612e1d88d0672a44a4710bf8bd13a2353f45c11a4f42ea7e624b195344408d6f00b0a150c7707f286dd8a9894a86d18a885f0a11ec869890ee298949111bcbb)
(br 81
(k 8 23 0x988974a4112b68cd19619a4a87107f29c5ec7d1112344a46d4fc33436b0a2722ed7709919245c494b12521e4369495341fc368972521c53306d07e2644292705b92768c429124340fa5e07f25244499905272448950da1625395e0892dc9c92f27424ad69450994f41fcd1955095225291524c44a4810a72c46493317d127534a88432863349ea22019da300c4291227453a5e8f850d1f29214c4e93e098ae6538432aa5a44e9490fe27e5553929649454498a5225e4a5271a313f4443b8a72dc174889761734bcb495530649d1f0a916d4fd3310d27a2dca49292aab185b89cb464fa2a12a112b89212c2544a288a86d4c45cd2f1212a40da3194e1124b85b942152264bb3b40a19a23f8bb19a16d4fcaa9252a68f84a99232d2911a52d07)
(br 57
(br 185
(k 8 25 0xbf8a6ada3b457a7e1f4998950a12225aca99512aa17c34488b2a5653d13f32c2da578cb45c1ec47c5f15e32c9e96b27252c55a8a1da4b96309993f32d671292165bcac97b2e252cbf9852d23b557065a162ecbf8af17e2dc3d94b2a64154911116d4a42691729658c4fd491da1da999594840b75353d23e6243d8ed4bc1f44fc5b8f62ac5794912e55cb795525e45c768cb58425e8fa1a0e23b46589d21a25ca496d14942c4448d15e1eca8899a528a8858b729225c5795722e16f1fccb08d4fc25d2f4c4152408b728a2c42dd531561525d8a9a725246496311a52d07)
(k 8 26 0x2162a2889470ce2ce4291716f68c444bf1674bc4451f1553465ed4d058a9a4849285f28a584a88ab12e2fcab91f10b444979292ce51d971290b71495b4284ed16f32ca292524ea68a697623ea38be9490d658476a5e09a1d89f0b711f2ec8892f2ae2f44e82310e32c21c8915e9f8768b7216444a48aba4a16e224268c910e3444f8910be2546b15224e65a6215e1969899316d6ec1190b0fa68d7f10d24a19a999392fe25e162579290fe2ed3113a07f47d3f0bb3b46486893e12a2bc8586b1da2744389f0ec2dc3f8ab32c7154c2142a53d22242c2352511152442d31454c58939332a62aa2c5291152dc458ab1da15c5d89d0cb0fe3b48916f42c8b8b389f51c4cd2f01da2a5fac60cb1fc1fc9f1562a2ab89497e2c6a593f035a528f8a691a0fe5d97b22e8386894908947c388b724a8285088593e534989af0be15c448bb25e2fc7b))
(br 49
(k 8 34 0x2b8652da9f92921645c1b92705e67cc796f17a2343383f0ee2de37859c9fa861431fc0e288a7e5d86724a12a17c3fa5227e35899a1663c8692e12e768214bb454112a1a3e13297806c970fe42c8a95e11125c2b8ed0fe3689f83b0fa1b44094924a5b806f05c8925cc99470be28e978a12d21f422cb718b0763b94312925e5bc9cafe5dd631330b74bc7686b2ac4a450c5253f0ae5d82b90e27e8b95707f42c8a88b0d64bc578f616e4449992523e51c9f94e088a869f96f112544938a91623762664a49290b50c8698f346534358449da4b83d95e1125583d94e24e5b91f16f2e697a620aaac63f87710a264768951565dc50d692e645c9f90b10e6584fc44866877284ab8bd11a0ae48a861c42d84284925c4083fa160fe43812ab4a863788b0bb2ac6586b15e29d05)
(br 91
(k 4 11 0x24441c9d13e17c1ec8909d32c1ec6719a264548ab)
(k 8 29 0x5f84c9760e24e85d91232425cb1099524525110bb2a41ec9f1563b427ea491711222e538a190a12e4389d1da2bc5e9291760b78d651c0982315e8593f25e2a49291f13e176274bf2864c822471176214ab4cc524344852628a81bc8b0a904495217c8892f12f29c8a8850e2218ed1221aca692e15229c571331744a89788b15258c9906b14e08cc797f12a2642f92f3242a4b11332ac439960264bb1c47f09f22c1ac8713a2864482315e222538a19565cc65aa605da52b68bd0fe5a49e88113e54c648b115652d0711a49c4fc889492d23b44293d28e4bcbb8a4a9a28e92888a3e0fe1dc368ed0852c45386b1561123b41fd0b3128889893e13f2663f8911da264858ab0ce65aa60992eca393925e5244f8af1969387b04f8bb0ee5247f07b1c41c4b115e15e4483895610a7683f83787f2ec548872654309f11a4bc4294d17a51c55a2a0890770f65dada4546588b41c53)))))))
(br 131
(br 93
(k 6 18 0x2f647c2cc1cc9514225c4e92517a28c68d2316d2a54b0a357c2755b0b3246328524a093aa182864c8491623884eaa212a5b87f065092198531661cc2dd2324a94828d430922dc9197b2922351111f02f28cab)
(br 53
(k 5 23 0x2de57c468c31cd4d24a58427c4f10a64c9c92f0cea989707f2524ea7e45c27458ad648c8a8b3)
(br 88
(k 8 26 0x19a097252388e60e62526691505a214468992f652ca495114b25e868345290e64948a88d29e52c40aae5189f8a98e6b784a4a328627c9d17a0974fcc316d1574a4a1a460e60e22c6269461026184c8de146a584b8be5244a95208d28c508bd06726c4ca8a0e62924a4a3246624a19452de51c5e8c30be2980ec4084f28cb794f0ee17c378c322e0ee979962965f81f5491962fc5089504c8532524b48aa7e2347112f1dc1fd430cb17c868c30de26cb7047d4b28cab)
(k 8 27 0x14108919a27a408a908b2f4618a9a222cc11240a862ac22c9f951274afa3e28654c4e95b1862cc9692f23428656ca894924a67c9c8c328e57cb594b1664b497a7e534444895ec5056314755c4bc4e9430ada720e22a48928a1cc2497d0fa584928a1a225342e92d09b0a350c9697d2741fc4e8b70e632c618b326450c334a32621ccb78c328e10254abe23e086a197a9fa522ca4a44f95748c28413aa184fc71146618a919a09e17c3f86f1226589f0771ec19c2a53f2f42ea522ac4c94b11a4b83340fe274a5ab66892d26247ca30de2fc4f96f15655c4d94711130c2989116e1cc46855a9a0fe5ea2a23e2b654d3f2861dcbd9572c648cb79470b61f46587307325cc9))))
(br 133
(br 148
(k 7 31 0x55c55c888306a199b0c663c968fe554a795b24626ccb27a06492e6592d17a274c993d2b626d6329ab392709e19c9c97f1232663445e95e2fc19a8897624e8f82ec3fa4aa58a992314f49c5f8af23e5b85b4b188b14e454b71434944b8a1a2216950ca299628649531163272a9853ccb22259ae217f49c4b95f27256cc28631664f425432c9750c5c5251632ae888af94347c0e6b89163d917)
(k 8 27 0x599250e213225a495231335049e91f1163b451c51d272664482bd2325a49d3914e0af0991492dd271cc9184dac62d69988709c94149c9993e26649c3b0388e6134a893d1da21c9989216e53a622e213647c7696e4142182991621c998a715c2644388b0411ac5388919429a929552724b4bf89514d3b49e8a72144945fd39274ad827d2522221c378571123b4494d114e59850810d4d2245994725a4e45384ca4a0e61669293948c2f4588ed15232976136a1aa629e49404e8b310264c1392d32e278e619d2728629d5332c48d1513925c48caf8f611f44422c99a4a1b4ad892a2a0e62b85f8852044955711f12552ca191514e5b89184c97a4e85d925266444b792d2cc1945e8911022a49692e0991029293125a15c8f8a73245441cc4ea4a2c48a99645d45))
(br 143
(br 136
(k 8 35 0xbf93f2821341d88708627c3f8532a226c5b8bd9652a2134234891c408d2525ea985b8da2828a85dab60e63185d96630c156449462f69187b13d2824e4989150f626c3583b32e61c5194f17b494a692f2be1251cd332de176ada8a27e5bd290b350c2dc4a4bd9972620ec4d8fe24a9386b25e5ac5991517f2ac3d8a688d0be5ec99a860fead8ae0912a22349e8b10ae5bc951712242358d0b71b42c4d10ab4542ad7d19a2484585f2462cc9895b2fa1cc8a95f19a0fe28c5988b24e998ab0d6264344891941b422c9f22a2ac4686b17d1f428c570f622a9e8b313d272454b791222a4a90229a1743e98711a4cc918ab29c50ced)
(br 91
(k 8 27 0x2a61624a41fca18be2465181ac7354c2489d0a6a52be8be94106317d7b1231144a5514fc1cced0bb41448ca187b53c868ab022976b78605232524b41fd39112534cb9512d21dc4d87b28664c55a8e286af8448a68be67c358452fa2524097b1564344e8a9a4a4e5271432f62869f9395ac5351505d9251da48d534c417a4497b102274539164bc15317c4953f0f664cc189d1294e4769051cc29aa08a10f62a41c98629c5352f05f8ed22c909611a22c45389d4342a51508b17668c4302f9761d84e84147b3365aca68991625b47689b4fd4309893928a4a57f3065ecc594348c1cc9190525e54c8a8d11122443e89516229c3b9021765582049f9912624544590d0e62992549c4145854312948c4a482a9a29a86894962112978399da1da8a8ab28d4b)
(k 8 28 0x17624e26d2526427e399512be18c618573765ecad84087e0ac3289d24e145495431123f8938a92be10c4e43f9769485988113ab582725d9324585043f94326453a6614111626c994bc0991fd4507f4a44e8570d62245388b25e3d89295613649d0d04149b56c4683d83fa46388772d6272a687d09fa722ac434d1224999310388c32424485890a1ec1ba5e0ab2c5150c30c34bcb09da0fe2524cc868ab224951391a22249793a11a1124c8b120a4c42641d942454bb12f272284b69660f61023690d22a0d4988b325e6489987b094902192a28cd4e49f89d176414a994e29a2eccb8d113a544ac93116629c9095f24e13ebd83f89d09d2ed051b74bc485331562c448d15494a30618e2514559531764cc4bc558b32d24f4a98a1504489211625843b43b2622556f)))
(br 139
(k 8 25 0x9e5ac1929384da965249ea5e5186b2de2644bc7330612f13a59c9893f32c32d451314a5330869464685184e99617c5f89b15e59813a869412a259c4294f17e29d5b10d30cd587328a4fc9996f58c2745985391528c2f865952b08458a115223496963065a664c8cd29e2de938ab14e2bced051a7e9187f17615253c30c7b19a57c5f8a6a7e0fe4fcbb0af9469984e8cb1129782ec6595f15e324a324eb0851956136224218658762aca289f9761fc990bb3b43b4850cb62d43133022c4d4c4a493f534a093d3125ec24e5847d20429a3f8da2b64f49b13d54425258844b065443d881332524b0a86156468b187310227e8a92305f50c4a53d29266815d272aa2ac9884d2824f4b58732665bc469492ec2a4bf8a317622c1fd7d2a22b64d8b30f627aa486b0da1761fc8d1963123246587b29d450733b511)
(br 83
(k 7 28 0xbd0b116e2344a481040a464a50d0ae2744384f24a414a32662462dc65a9e16e2a5530cd16e4148513e28a4344e95e2ae33497a224f4444929765bc454495291572aa494829025bca99332624f4ad9114fcaf95104fc3d89b13e4c4b494d2522349794f48cb72b625c5993351c5588b)
(br 118
(k 6 26 0x99806ca32c65bc2447f29e10c4b9733061329986327e21c599962a457c969862840fe2aca293d08617c4f8b32ae2bd5344426665a4225e668889761562bc4f87f50c10266a8e09d22cb7)
(br 147
(br 93
(k 6 19 0x2220711fc88a8653c1cc6f13322c4b8b307f28d290490e69c88897e1321ec3e89109a2543f97b2422c4650b71464e8b690a1231fcada1a2a6928ab)
(br 88
(k 8 36 0x17ea686b12a15cbe88106a2a5232424b42f9512624fcb495f29e594b596351cb724a28c9e96f15626208928d5b1494cc9693f0a348c5f82bd472dc56d6f4bc54d41028956a182dc6590d4549d0a327a204b789d24a48c9994325c1cc4b97f2aa53c5f8a30fa50cc596f15b4541cc5591248d1101c4a34bc56c9e8bd0b6a191129a1ac998a18a354c07128d2f0fe1aca89530a66450d0689121fc968ab13a2f4409710ab17cc48a192e25e86886a2ab68988a9868d5b28c5b9120a2c4855a66204358399322744fc9894f48c2ac5f32c1fc4489195e27c4c8ab15325a9793305f4448a89725529)
(k 8 27 0x27e50456c86865a621962645ea864fcbe886a9a0ae5052105ba9a2651113f2968a8a58512ca644bea5e08928ca79112c21743794b2a65344bc9925a4345f89f65d290510a908929a8a9392865b8a1a5e286a98b351c4a44c9212be5582862864d87f4a4ad83192e15e5588d09943414226c57a52599125256f01cd2325e2544b9390c62cc0cec9ab627c488d10f65841585b222948d60a328632c2652122435a7a14d2ae6743e9752d62a6979470cb65cbe9412864448913e2349e9492f65853324a1494e42652f0f656c469051020a4388952a2025c9913c9f8b34a44fc8b0f64f44d9510992f448894a0a0e62447f32c48c9c93f27a434a18a32925b8244cb2928a85b9422669284a9393449d1293241fc85)))
(k 8 26 0x5549c94b25a13c9095334a2a64a4659394fc3592f052cb6a52252408bd2dc4293925e444af0bfaaacb84452929654cb1997152a7857a6215ea484f8af56c2c465a66040a4a59caa94d1124e4978b32b61dd470ce1ec51af616e28d610af1361dcad89d0f6444b08a323452c14755cbd93125e5b8852c256caf4342644349f9122749715507f514968b72825ec2497702f204a38572961ac5f89d16d09d2c4b98bd2ce0e25cc65afa4a53f0a94cc4a4890812da1965b545524978658b743408928a5b94936656c978a4a1a588aba8216ed293309b3245e9112bd150ad88127e52c19a519c32b6102b38de8fa5349686695e0864f82b0cb16e2d8fe086248b68b11962b8b982b2743344f96928a2dca692d13acb88897e0970a915c3bb06a78a689d64ca3a524bcbda8605ba7ea29412b627e9c9430b7051a7e255432c61cc1469f9255b499a520b713c9d09ca7ec785b9251bc13a4c97e16e29a94a22434bb)))))))))
(br 100
(br 113
(k 6 20 0xcb0d68d88d9522344289517256c4d89fa86504b692d10d25a918a69392fa56cb689b25a4f94f0a68f612a51a3e08b2c4428cb1020fab291549426c548cb2da50513)
(br 83
(br 101
(k 7 21 0x4f44fca9204af8a309a454970c654c3f85487f25428c6510b24c4384b9362464cc8b08b0be42d1308b27a2524b87f0da5355105e8fe10212e9e8bd9132be2f90b17a548afa961115bc359252aa5a4a59072fe4a49f85d10e2f46f06b29a4fc8396f1262629c89e88e44c92854a1622eaaaa21222a23890b4551b046c7f28d0d)
(br 81
(k 8 25 0x40a0e34c4d83f2662c4858af13b2a245c8a94b15e59c4bd5b26648c85897a8a4b442c91a729888b92f11c4bcb392349458c9d8408fe0fe6992507622a578948af20e44497aa229a1394c4bd19a4bd5f0cd0492348b05342c0791b4af12a0644b93b1674fc1d8bb15227e1f81fa1611a3608127a2f4268491591945d92d21c6990b1622364689307f2542342a48d90e584154491a642c4111b2b224c8591711b1c497846a22102b08bb037194968d212634c4b4a91162354f04f29e5fc5711b07121ccd0548954a49b47c45c838771525343c94123e1543d84090e11a5849522217a3296615f47c34d3b08722e4ec49a0e2764c53d10754c21d6706991a57c1f96758c57d5712f48c578c29592c22c44989722e2768fa3629647d4f1768684d824d1f0ac8b88389e46c5992319a2ecb9)
(k 8 29 0x4cc5788d2a258c4988f8ae61415e34c4b87f59c1c456d5f2a65046515363ca794506d11b1ec1ec5742c4c48fa5e0cd1c5851663129183891a0f63341ec3e94d46d71444454a69235ec24c3282347b27a5a45283e92e1751b2a66151307b0fe0942356f166504528911764b4b92760ca21c2497a0b424658d1b11b2bc3b12f10b454949712462e481021d2934c899572961f42348127625c11316c7111a0a66996317648c4ba36236498b341c48c2668591f0cd48cb9854aa288885866266408b3af60a246c9309741ca98579665b53f1511514cc8f89197244c4ccbb11620517097abe1a62897d2520b45e88722e51c4695716624c9d8bb23644d0d)))
(br 93
(br 62
(k 6 15 0x8383912223e1dc318710d23d85705a31c9507b2f434c9388d2a64cc318930e61dc7f09e1bc05f0d649441d4321625c59a522c49514a1bc85)
(br 89
(k 6 21 0x11a49ca894727645ca0a9a164b925a4c4329390d341c9489391f2fa868a0ada0e6254838530ca13c2b8868ee25c91091a22222938be06219525)
(br 136
(k 6 24 0x2549184f454c61b3665cc289eaf614c0f62f98e09c21d5f24e2463b90b2548b9072e2634be8619230864c4a98350a646c8d0534b8aa26fc6690b24a24e6392a1c44d1528f873)
(k 8 30 0x1714a49d8cd21a4551b22e42c24c9f1522943488d1222c4a092308fa5252c8b94727648cb785712253c3989327e2e44f846c9d94321a4c87909615c34c872460a2498690b90ae4883993e3f84f54d0cd27a45c92972a881fcb912627c988570d21cc771710b2528398c30d22444996210e1fc589510274c48d05f25c27a949528382549921a42c5496d19a48c528b10951a6554398350b22a427d310d224c1fcb10d31dc528990714350707f2f42549119407b2551b20e1cc9187708391b2868f8b90d24cc3994f10e54c2786f34c2648d116104588a512e3585c84f87312d57c0c48697223454a0e2c4a3107122114435414e427c8a85124610c3d8771224b45189928229411b5c4a092a2a228c9e8b92e21646683524a12a698714a50711a4e485))))
(br 88
(k 8 41 0xe225491883a1a2347f28e1ac10d26ca88350921744aa0e2a44691109e19c2f86324610d1fc46ade1150be4f4ab92312a869470d69793f25c4fc9112653c4a4519110be5bc4a47727c28d0b09b47c1c4ad93d11a254968a50be53c8f94b02523894647d074ec28aa60714a48691609728c4689112a53c4f82d1261cd2703b92a5c448c4d8e60c52508689526c839570ba1e421a518ca1ccc310724e42933086a3ea282964ba0e4088384a90a89814c254a1a0e4f84a91613e16832afa0fe8688d12928c66a3610a25246d072822442d84f21a514168770ca20441c6709517c498fa252246869150ca5c48d84da0e4fc3583108a0be5489387d0c622c3284f26646c26c6f09b2a4710770fa2a481115126428a687d21a1248391b2440e21742486f05d46c1f8a21cc409452541dc24c48a1a4fc8d94a6584bd0d0a309714a4549694521a899a253c188812bc44cc7)
(br 73
(br 101
(k 7 24 0x472542289a0d25484f2aa08e528970a9132504590591542a46d1272cc358269361171554f07f18c1a22a44889a2f82223f85995218ca084107aa685a02d1414fd2720e49498a5a22e49c4fc9892d54c4bd1314d46c35a2a12e1fc4d91b1f44fc2524b8de0de518038fe4944b52707f2e44f51b42c14d5f49c87311664cb6a52514a086f28659c8391b10728d0d)
(br 89
(k 6 16 0x14c6311149c0da8889110212a968329521f52911a12549c46a2a0ca1f44a86d2a251c4096f172234b391742c17294939082868a388124a8f907)
(k 8 26 0x29a1dc4b82654709530c4fa3e2349394f09944c4342544c8911164fcb49270ee27c63a3e44c468f60328a215c938b90cd2051f2262344890a09947c4bd0d1a2214898af18e4d82f8af18c0da434991654e48994324e5454109121c2bc939131a246d170851f426c1445449527250486a9a10a6692d27a25a44c638b9204272698ee1362446186b0ee4345445493112a25a4091b2fa4949e9a68381dcd31b425426cd315e2e49888d9222043b86d21a688970839363ea5224a2e48d87d11a1b45289722e8582e41e41329e94d26231c4d4a49293628a8a883a26152348912e20b44688d8fa25c3b86d0690f62ea1369e92528a1322523347b22aa68a22523b8730d623e458a68da1366387d0990fa3356511a41c954443443449511a4f421c410c327e21a4aa3e2528d92721612a2e48128c12a59c7b1520af44c359a21465293112e4fd33)))
(br 89
(k 5 18 0x929110fa5dca38a78f65f4af2ce1bc4a4970ce2229f96f1250d3444b909732c8b91f)
(br 63
(br 143
(k 8 29 0x51a0e09f8be8ca5c51121a28c5e8839229483da4e2949b028aa650cc704109f92754c3d93618c9c93b2461dc4888d14a4bc698be1363e81d9324cc1511ec83973266438a346c50c3290d2662a28d8d60cd1110712da48c9998626d4d2e24c49692a1f45e8430ee1045186909b1644689f91b41c4c8a549421c1445f04aa224d84d8fa1dc2088d932a283d9070be4084fc9910a1ac3c9510f64e42797710710a9d88111118615ca88ee1322f86306b29626c870a31b44689126620e50c9f10d20e8d84da4e146544a511131cb912727e56c999230ee28c3d8a51021f44c91607717710c9f87b28c17a5190d24a50ca992714a4549b01b13e8d8438b60ca4583d8d62222f840a6618cd1)
(k 8 31 0x1361cc25d1b22e06894618c618af1a68693f24a42c1cd2710b51432d230a892524e12a9890d0ca5542f90b32d1b4542a2276136494a325a2be3b89f1974bcb784f9a214629a0e23628d2712756c8884bca345c4b4544cb22e56c4f8af11c1cc6b1670d66990b0692b691a2a5847109b1f416448d3115b4fc978992762448689d8e612e6885f0989468383351510b56d5312d15422c7d1071ac48c55447216434298af0fa52d7304c52f27e2bc4585f0fa1ad5b45c17a42ccb11617c5787d46c1ac6315b34c45cc34a426c26c5e8ca234969170ee1b4528972a22646691b50c236494cb13e14c28c870c634c3594311630c5785f2046381347b1960b41e8772463344091b22e23436972083936a983d92e48c8586311650c638c30faa3828d0b1b31cc9388b18621d33))
(k 5 14 0x1110af2640e24c8c710a1ec399172ce4d8772661364b91b0330ae1cccb))))))))
(br 93
(br 131
(br 92
(k 8 23 0x52844a82264948a70ca2745045044ed395344e95b27a23ec988fa2e21a9689da4a0d32952305d2e29480f51f30c7109693b2465149f8fe0f64692a1324b42653d2464948d8cd13a23521059c8f8531fc6988d264bc89d2a22082351f2cc2642e83b8a713e5042f89492313e47c5595122e194538771fc4a88953491038a1a34ca109d8298e20040883104228c1c87b10a1044892330228494a9a4b4a90a92720aa4691729228a9194124a58c3348fa522ccc489d0a94f42869f9860ba264a14444fc8884ed1b50ced)
(br 95
(k 7 18 0x11a2547303996210c4ca361ac48c9f0b12941cc9d04f886a1827d4311a2945303ea523d83984682f8fea1a1a0f6538234a92cc2b646c852a250c3e85510e1ec5b50d13a1e44692617f14e428712b6594a085450d25a29a3894a4a4234690a1a9a888650652641c49d24429a3e84ec534f4598930aa2944c90d13a3b4a1)
(br 89
(k 5 14 0xa18774344349713e15ca08b6a461945092909934c264671512523b4a9)
(br 80
(k 7 21 0x5b8c3146868a6a365141cc7d059494888932462f4a185b87f16221a618931461741fc990a307f50cbd0b757c4f8732540e24955f19450c9193b22258c13e868e254424ab609547c9290d17a24c9d0a324243428c430a653812aa194b28e46c9084aa465e9251262142b87315b294388a7132444d3014e5e8c31ec428714a4a8952296086a193f1525ccad8c328e504ed)
(k 8 23 0x3d9523344e8534a415cb72a2252698ab292504488d223448d0d14d17428e698ab27e2748b94a3b446c8697a15228d3b0d626209a8888d871234868518d306b2dc0e23988f85196e868fe11547c8d03753c2dc0ec714fc1cd1126414c5187327c46cb793128245c275290be52486aa213126494826a225483c86b222504a89da04c8e60e638ae60ec3b82fa8630c4442143b0ae4984989207747c2f93f0d61fcb704c8e61a4a188d1264443907f2f407a9e8ca0e24e8468a92ac50c289231264f83b93f25cb10d30d21941ed3f13e2a45582a8e2252888298e62741aced24495)))))
(br 141
(br 113
(k 7 24 0xb688b2c44fc9713e1fc5347b15217e2da12713449c95132514aa93b5357104d20ac8826a624a49105891a2e84a8bf274b0829693ada2d24fc3490513a1749528a59c9995f2aa52414454a7212227cbf2524c55113128c26250c894844a4a10a127676812218c4b06e4a4a8aaa1e4238a314217c7689d21a4ec9294e2aa0992344e8a72444a41133a084508410ce28c8f9251da484b9)
(br 95
(k 8 27 0x5f1271434a48f9670994ec5353462c93917116524539114f42864447b1328584c91a2861548b86927a59c8f88b13219cb98772762c4538464344e8870534542649394312742d230cfa46454298862624cc5cd2324eb183f88521a2c4508770f2132214910fa11514c8d14e21c4c49e8532a22189d2942e44a92724a5b42981ec46a4e1dc4885d13a24eb68850fe03c294870990dc92a8624a2543b8534542a2484528b10762843e90d1fc5f24c2ce5cc329230fa57c7f0ba19c4588713e2744148891a1734449d92313a4348b9470d649c910aa20a1a42185113a2c45290d28e4ec93a3e398d182291111a1a49396d2523981193d50c214b108d0e245c1e92728e50c218260f60fa2349cae64c424e3d8672925b48a9474f4538a627a45c91929276534a1a6611a4c85293d12227cb68990cca9)
(br 143
(k 8 28 0xc3534ca929042a2a4a4388ee274b110e112469650ba2522e2112869624c894ac216e988988b12f42f451c991ec2624c8f24140d64f87f262274458938f612a5e8429311dc1fc93a0a5084a85b9622f47d0989432250b09522a6649890b2be3465b87930a19a17c990956446992144414d4a48a8852661748893f0288b10ba57cb68d3534c686917c535312541a4711262344c92207a29a889052fa54809f2448589a544558a110517438a9a2224684ca521329089093f274484cd1521322850d2e45344491528c28421a5ca9a2f43e93b22a2449890b1462c41a4b72944a41e45113f0d24145f0894548683b85d0d64e4988a12943d817c954cc142bbada1465e8234a321a2f45288521c20a1d9521a628cb908742ca7)
(k 8 29 0x988be45414ca72aa2c40be7694743459c350a71dc08c4324205f14e9884510a10c1a9212aa525110b714e49cc58d30e61bc428870ee0d4b98431ac0e24a88525c2147d0b748c0d4a314a20a3d92505e8971114fca29da484b984c94d2de3344fa764e44c4498252b22c42990514a4e4b99211221dca19114cc3e89d13f4a413f2f452a623d8aaa4651c2a25bced13a1ec9192743449d6d03f9464cc698a54f41bc9fa4a508468a50462542943f20a28448cbd07114a4345f0b72448905294e2341c851252444a19210a5264b9))))
(br 136
(br 143
(k 8 25 0x4681cc44844afe286b88991664a9550f2a684488a0e22681d272156c68a90912fc2553d044879534618bf1262a44f46b13d4ccc898d2fa494c717f04a84d66d4d32256c559250ee1f4be9a92aa234b10a90bf8baa69852840f6be83d95208d0ba2649511207227e268469122ac8b8a70c41f82e8890891dc5993928233818afaa68b886628417450c9924a4cc6995f1125049c8be4a42347108d0f46341d04685d0eea68b32726344c88a09a254be9251422ac4c85d07a9e82e9465c807a28899254cd0911121449d01acb92cc2e4890fa2dc5085c8e22fa9481ad3f31c288174b90e62f8cd08915217c6994e2ad21)
(k 8 28 0x4e8999722ac639290ee13c3f849453c2449d0e6358292cc4b8a90fa2c4508399124c4558c722a24294a4e5bc4f55f0254a89252aaa68a927215ca29212624f43e8731274a47b22a14f2862c4499311daa698d22a2f9731292cc4e97e18e1da1f44693d19a4954322a5ccb18d318617e3985f93a54c558971123881f94522a152224928b94a4358a7a860f650c9d07310a2347719a34d230468992cc918a110e1dc5887104f2244b8ab2be1fca316e1521c448c9985f12228492972214b79530a627c698b71565389484894e0954a45897d2925f98507d2a41542cd9f05d624b908925222850d3126648d7302796627caf93127e3985c87316e2256f08731d0b))
(br 146
(k 8 26 0x2e4949420bd0398ee1ec3291222c4984494629c3e9425c46388d1560741c4284389320c4634a308d29c2355107a4a84a84eae25ca3e0990fa509611a619c1088d2e25982e895072644a89450822ac5386911a5c48529204ea0a174388a510e1f43b87b0fe29c3285c5052e4414a318e51419cbd2628f85095920a50c4b9711565ba421320f6485272fe57c3b89f14a2e43c85d25a112918a710a262b089538c12d0ba4c82751f2dc9514245422cbd0fa1c4858a32c428a104990aa48c455310fa1fc3885725242c398c71212e42c4952a2284bf)
(br 144
(k 4 11 0x5f05f49ca291709a524558b897238c5f923)
(br 91
(br 148
(k 7 31 0x50ca08589125bcaf95127a4c4b39611421f43893b0e3048a8659c918990e667cbd8ab17c254a90954c40b231c9e8cd14e4c4951562f4349611520fe4c83508628c37873116a989d27212a1c45586f0e622c518a927e2c43489127a4c4244bd3224e44e4a713a448a68fa12a4f44e87d27e9d82f8e32f6e589385614314348c5f14e72c9889d05614117c5489105f2f45187b05629d4d2842a229d4b29ebea3e12a29d0b)
(br 62
(k 5 15 0xa514e1c45589d11a8f86b1626449691514d0921c42e86911a2a42b88a98e27482897254a490b)
(k 8 38 0x151292a699d31a594cf98910a1740a11fc348855fcc68b12544e8a9246939472b221abc89f10d4e4af97302c54d2be56446a8654c4fa9e2a2b09c6246aa844ace51449ca197332259cbf9451564fd310e24f49d8868a109513248c519124142753f10d294274e3017c895a4638670fe2a4a289114a5584fd3d0124951a60b53b36a5b4b48a30aa27c9ea1a2344c90514138c276508e6051254468cd0e62a4489560f6a288694a179434a5a46a685081c652d0d2760e4afafe5e4b09650e2174268cd2465145f27a2353908912a1ad313228f88fa1614a1ec284d32f618c349052165145493f2622c6918e329c24e2865cc5bcc3224a99912da5849f8a547c69857127274398d9a722de7189715324e9896311f42ca29495ac54c12a1a44c8a7144e32f212a9d89d92223e588cface27eb08544a99415353d2c65242552326242d1502c476a864c4358ab22a4344c93b14e42c950914e52d)))
(k 8 29 0x2da5f8b913a1ec469510fa2544b88913105105e93250a72598770769421469892d2a222c469c624e4fd1714e166294448a19c60fe16656ca393f10d172938b69c630c2e450abe10d504bf4e42cc31141254990bd12aa88599a62a446871a6214253a3e145142518a50a12e4a485d0a11ec288bf05149c53a160bf50428a2a23e1392cc5f90d5044a8598a32843b813aa193234ca48512f45385f95223471a460f62869385c8412be2a4a492713a4389714a1528a85321638c282a68e321a5845488d2fc38c86a6248826810d285431232fc2695f1a64b48a971264488a19292cc54852a161a482a7245c3b89511a3b41229c9c623ea88a721438cb109d013a59499122174a6a8649d1f29214c698a911a42cb92a24c432630caf94d2624cd4311625c1e95121649c5489d2848b8770fa2144a8a71da2c471)))))))
(br 79
(br 104
(br 136
(k 7 24 0x22a0fe93aa62c51f2ae1ec5785f9260e2698a311f48c4b88f85f2b668c469232868389f94358c41cab12320e5243593923e8985f92326234c9393f12e0a22f9151462c455a66093a3e2a47f1a617c5f90e0711444a45f8f62668a8b142c25c3da0a16e1eca190b2262e49b14d13a2345196608b1020f63f8a62345594f13a58c118469262c68984f08626c5b8a693119a2acd316641ca7)
(br 130
(k 6 20 0x3b94a4295b27e25c5b85f1364c45f8b304294a2cc9894e1572945993149c29ca993321626c5f8b331a28e898671721d810a3f93f47c5f95b0b21f44b89b0be2e47109358c236858d6126518ab)
(br 148
(k 7 23 0x5fc93a2647c5389fa720fa5144554d2722fc9e8a6b162745c898a7e0f64fd7f17f48c44ca695524647c7146c1aca6a9e24e0849889190a2ac4e8b90e24e54308b26cad844ccd27a26c3889d21613a999711a69285b8b125c518519660d6204226254548a68e23e83ba5a10a4b9252c428d1f0b19468688a81dc7b0864093a2cc44c9311b162434278b329d07)
(k 8 24 0xb192329e56ca19492622765184289da46624ad975564515252ca2744ec21a428651021f4518712fa594ba93b1656244eae2a98838ba1712743d93d10a2dc8d88691b12d41c998bf13a27a2e85f95249c4d96212d5f446c1b0ca28c4fd070b10b42e84291a2629e82dd594341fcb947c0b61a416ab21ac9c8712ca41c2e8651722743d94e10a4994a03e8a2b8a1614643844c47d0d13b24a8d9632864cc4d8a71fc3292310d21c3384292656c1682265b9310e28d8af24e58c1ac2da464cc44c46d8927e5b4928952be54446d1f11349c998e620e498869450be4d9620fe2dc3382d16607c91823e8d876538712342363f8f611b41c1c51f12a5181d854d2529e398a316685846c8394a5ca9a05186714e589272664f44e95946cab))))
(br 81
(k 4 13 0x2e4888b305ca0e408a92421e45b8710fa2c4498e3)
(br 102
(k 7 28 0x2dc558812460ca9f87d17231c99a3e25c3d84e4a995124a51c998532ce898286b19271fc9b22a25c34c5c8ee10a3286716e31d0b09b16e5885f1da1422545c8ab8e645476a0e02a96241ca11728d8508650fa1a44688102e2e47685f2362dca904ccb92628890716e46c2d8b12a62ac868d329c216107444828fe5c90d0d24943e8b10992dc46ca70732146389a1292845c8970ee2347691b22a152538b123e498e3)
(br 131
(k 5 16 0x44c732c49f8a72462344d84ea8647cad8b3126504888ed)
(br 76
(k 7 34 0x4384710219c9d21a16c4a8270a658c5497e2365885fa8621a9885f06b1b4274711332e41ac7706b127274b705f13a48c358b944c1ace305fa4e7688594217e3d8298fe1da578ab0a11cc3b43985f0f64a4ab8af27e2c4718b721a22c5c93613a59897)
(br 105
(k 6 20 0x29cb722256ca194214e2a54d0a71f44c4a19270be4d84289a29a46847d131ec2a50503da2249925042814ca71fc859271265095b2860e42689b29426ca693b0ce49c9687b14a44c46a2a111214ed0812543b4b3)
(k 8 29 0x42c54c498508b72662e48d8a392a4ec2dc731ac54a3e0aaa1688a262c42c44e44d8d613c338792c6134a48911524cc498b92944c54f0a125c2845b87d17c2542dd1f272494499330be8a84a93a56c0e6899c60f648c4090b28a58ca186d25a5048288d1434445996109e4e42c49300ac932042688d10a4ec4448da462c42c4730a727e4e4ad92755c44d630ce458938732e48689187b1ac718ed13a2761c647cab94d0862145249110529a1349488dabe514ab92344c3d87194f4fc7306b50c2989513642c2748586d23e1ac8b0731c649c3d88d0b250c858a12a42a4a714316c7696e27a2168d8870e25bcad88d1422a49d8732262c44e98e11614e888498b3a7a4445254d46c2c5430a723429cb911b1ac63888a4e4b47689d4ccbf)))))))
(br 72
(br 177
(br 101
(br 118
(k 6 16 0x8929e2725153110238c499532aa24e4c8458e221a5c88d9312825589890b25e5b89c849a4ea189889b4444ccb3)
(br 113
(k 5 17 0x46c4c4949431161ed4d2b653ca093b15626c9092d27e22699953)
(br 133
(k 7 22 0x544398fe4e4a992714a1240e63f96e0974fc8907327426c2315f2fe54d1b0a88fe9983f93148c29446d232665f8a7040aa2498bf8a718c143544be97f1fc2fd7b2ce2941fcc744c0ee5b89727ea785f89b12e24c3d8810d22646f)
(k 8 26 0x1311311263e83ea869989797a29a9d9070a5274504591664fc59caa88d94b17e57c9994f09354d4d1692a649cc48810ba2649c9612f42f47b0b79272be53cc19124ccbd87b17e22c2e8932428989d09716e5bc9da0e2da16ea1a7e0ce25cb34a4081554352622662049f8931f4a70bf9510f6938b312e50431d1314a29a8d87114e8689885549fa4e50c24d0d08624e4b945127534b3a52292998a514f2cc4bca7282ad85c45e94532e4fd2933a5b42962f4938b24445387d14a1365892f16656c9d1720caa6893a1a91848c991662a44d8ab1230f63f8a529a0be4b8a7129254b888996241c98a5a24e20e2a22f4318a746c9f8fe14a4b83e96e27e9893307d2a45980fe8d94b4bc0f62dc7f0ba41c2f9111324b4498a525c5984f03fa360fe5b97e1362fc6f13b2ae458899274cc54d3f1cc2b69790d2ad15))))
(k 8 35 0xee0890ae10cad90b2c222c41c7f21a1ccbd10205ba0e2541c95b0ca4344e845224859a213a2e84e8e29488514e216468a50a72ac17a5b9552624fc539732b68a851c9b24c16e898a52168d84a51341441cb905f14e88888a6622616e1bc8da16294ad89331c2e49904b9365884590725a45c908a121a14b0fe5348d85f2dd2314a05f4a4288670b74548282f1cca18948b617a12a4089b1423d88a85ccb70be19c1ccb146c5c95b15c0e6234508a546ca382f8f644c9390b20a56c4d90a13f0b65b94e2e62c53302d86604644c44c7115217c989161163287b1724c83284cc408991fc278b92b64b441d3f2521f42952717c5088b045932858a71071541fc9b24c42cc72fc1ec428499325985e8499322dced14d18e22c9888d2a65049682650d0bf2843e85fa9e56c0fe5b83f92131e2847b29ea181349922d2711b4149d84a47b2e417e5ba7e25c448a716606c4d8ab266214e3))
(br 184
(br 101
(k 8 25 0x1129488509886316548cb09954a5752aa67424ebaafa1623989396626424ebe926112b6883a9a1314345498d2da50c448b12ca53491a2e28649d2d0388514a41ed892721128d89914e2464fc4488627e398b3274275110892942f49395b22e13a13a86a4617a4485ea0e04d26493089294434a722217a3e89784292746cb39232da2749685eb12588399272b624c49c711ac24e5e90d4c425cb345446c236298fe18c62d2712e29c59c931312525f8274bf45c2fd730972cc49c49c14c7f2fc4b89b29a56d2304b06525c2743f53c5346f07d14d2652d42c62c9193b2422942952d29e7189f92129e55ca593b07f2ac85824c7346c5b89714345c4848bae624e4588d89310c7188b90b2cced)
(br 113
(k 6 25 0x27e5b89b127224a993b12e0589322dcba93914a274bf09d9390420d69f9433526445c8a92fc8f9052524c43189a25d1b0ca1f4ad8b317525453885)
(br 89
(k 5 19 0x9d172c993b2a22148a8af1129c8a4a2224647d2f09924c41c950be25c34ced14e1a62f4d1)
(br 73
(k 6 15 0x52854a22469411622249490d14e4b44a4d11670d341c8888910726c538b15344e88f9151364a45891121a2744b8a526426ced)
(br 118
(k 2 2 0x69911)
(br 76
(k 6 23 0x21611a2f49492d25e41c8691f0358a2216218a5274274b707f26c524b11522049885886b17c0b92bc9f8d647c429270be29258a865f8630e634c55897)
(br 131
(k 7 22 0x8f9290ce29a5487b17a13f09255cbd11a22c9b0a691a294850b713c344344891cc11a4a4a19a6444a495b0d655c3387b17a11a4d87348c2f4950890d329cb916205397346c7f07322c29d392b65f82ac4391a2043448b0d215c5e89514326c888b108b13f47cbf0588be2e4888711cc1565e8a7224a4a9616229c9714d2da26c338434588711165f8e64b515)
(br 88
(k 4 9 0x511248f8352a618c4488d8732b6428a7)
(k 8 27 0x10a8d8fe2dc458ab0d6224524559a225c5349c92f2621168f886a9221c2751105f96e4a82dcbf29c358af12e9180f617cbf12e2251b57c14a2544b8ab46d5111129a93817e8f8571a21ac538a910a1ec4ba4645c9387f26c0a24a49693128a2f49c9472820e6a69732ae9189742c29c1025396e1ac4292728e2ac57a9e21a1174449693b25e51c8d2e42dcc7031d1f27e49c5791b29e42c9496e14e359572722e41cd1154c5342347156c27e5b93b21a4b4909472ae2e410c5b89731c938a516d13a4349685e92e2da9c8770d656c5ca5223e8b83f90a23e6883588597e4c45783da462944ba3623e97a8614347c869051021f42868f9210a65e8939a259c8b9150b71fc8d87709fa3e9194f14e214ad8c608110a434a088729c5594f12a544a18a6a0a4a41a43595b286204948954c44d83b97a14e52824e5b88121622d1f0d62349c8a914a53ca495b172444438af1ecd3)))))))))
(br 163
(br 92
(k 5 13 0x46d652a248c234838429071344c9295344a48112d504448e30bf274638ed)
(br 74
(k 6 20 0x4d8c713a0fe2744d8c725a1f438863a0a42c6988114e38cb705b94e5588396223638c38c3d96e0a61ccbd0812745997e0d35349f90a14d2f45f8b116638c5387f0b117a1a4a09610920685b92e1cc41d1b10a868ed)
(br 89
(k 4 12 0x44c9d12641c990d33b42b8e312e224538d1)
(br 80
(k 6 29 0x29a0fe48ca58a50a525e1a48d8d120a1f47347c17c9b12e1126989d20e5b88b15e14a5f8898d6252ad9330e22142e84d8a538c8585494e136498ed)
(br 62
(k 6 18 0x1361ec5593321649c828af05497e2bc5589713622434549216274b713f56c2a4d31051c434c2e94e21a4288d9c60e32dcc7)
(k 8 32 0x1369388b13a27e23e29a86a4e17e49ca79132f49897321618ca996e136a181349d0f2ab86509d262358358b713a3d83f9260bf26c3290b0522048995e2ac4b8d10a996e17e44c9d13625c7111531c7683b8349362649193b12655c3589738c272a1a6607b0932bc4c9451a24a4908269520a65e82dce317a1ed0d0b12665fc5355523e24c94a2a1621ec732fc4b8ab46c27e5cc5f28247c8592d0e20e25b85f8ca1dc4b95b15626c768e32140d11c6868938afa8655c858af2364fc5496f24253ca497a1fcb714d21438c4b8ee1ac14320a1dd392dc6893a56c7691217e4ecad8631c653c4d93315e25c4986b22653815e4496e5042dca525a4c4ad8919323b4d304ea962da8d8a597a56c26d5308d24ca18ab0bd34c455490d344c2344c4294d1534a709fa969681552f322554b494922a484ab92d2722143d9313065449d8ab0e2276b995325257ca1a1a25e52c5392e3b507))))))
(br 156
(br 101
(k 8 26 0x1649d2160c70d625c9394344c53cb31274fc252a1a36252ad94b0b341c665312f42665ea9213a454948a209d4542a50b2862cc9909d14a2cc3290213a41c9793130a4a454915112115110aaa9a344b6869132204a4883839932b293124c4a4838b32be49c4554d26250cada1a2662624351b38c14b266b39274a4a98a52921368591510b1ac2e54d0bd25c4fcb326238d23026a5202a4e94d1c69685287f0a209aa686921a5385593120e24c8688b29e26c59826d154bc9394125a444ed)
(br 131
(k 7 26 0xa5039a525944694d12953c56ca509b4bca59112622529184093221ca99492266991508d4fc11627ea68fe44ca197e14a2045c96d2528d8408b714a2644a4b92221dc5993a21a27e949152622048d8ab166524bd10d1364b8ed)
(br 104
(k 5 23 0x11223e44c4d2f4a48bf0ab164b70ee2e43885e8ba65450d891022cc5392d0a7234234851291ac4989d)
(k 8 31 0xf62268a8e32622523595b0e30771162347191516e4c4990e30e23d88598e14a2f87185f26221c9986b1cc2b8a90730f64d97e2ac4b83584cc9491f26245454b1a534bf444428444bf1025b49693121a0825b9531c649ca1835a3e0992fc771491c426d0b0ca25c558ca94d0e656c9695311a44c3b91131c0871348888121a52c579270591c499136144264e30c62ac638650f64e8359292aa4345e94323e25c5589d0ca56c388523f82864c90b0f626c8688d0522620a24689d2164351b2fc931da1432464d92f09707e898552221c48d86b1da4143b88514a4488894921a38ca70a70a72348685d1322f4769a605cc730ae6244b9312f429a8694a1545f8e32dc8285d129274358930bf42c2dc7126629c2248522256ca10d305148689a2489d1561cc2f8859264c8891295445393b14238cb304a5412c24c81d11a2ac638a104d4444b56d07b544214a707b0941448908d0f44e8b321a3b4b9))))
(br 118
(k 6 23 0x5cc939952fa156af96528642c9f953034a76544b989d0ca50d1b1c62e4a091308144438cb70b34544ed0d15247c538a1)
(br 101
(k 8 26 0xaa26c58a9a5b52905d4541e8be91523634894a9e4fc454194991342c4a72f2224242242be8b34a4a490d1a24e88391514122a2c54d2621ec5989707a224538d1594548c28a94445342a5330a49521c4c2821454498591a24842489d0724343d85d1f42dc838b312e4c45383e8ba4fc25ca908a408499151524344089488a31c9f98d2f256c688a726225258a5a25a4545b94a27e4a456d232664c4a28a6b3a22240818c890f61744b91708a454598870d224e4e8408b22957d0a4a82b6858a5a644294d142c2045991b0be25cce90705d4541c8be9622822888690b26652894ada4c5510a5a9a2e43793f2f25a4b59b329e694cb97b2a65244d94322a48c5354111b434a89212da4b4e3)
(k 8 28 0x2ae25a5350734c599150fa2744d8bf1534fc4a51308b45c41c9715e29e535271130894a44ba8625a102949261a213a4086946c284a698e1a229250d6523422e528aba52858524450a22924083991f234a888918e14e5249d11f4845f4ad8a92421159d09b14e274ad98520e2dca98b31128aa221261072745b91b12d4545490d11a21a1954d262204bf0be4c84848d13a42c9d85d0b25042fd491a22049690d2e455ca985f93b2528d88538c1162965b9212b642c9f89090a4544a51111b45c524a18a9264214a50b2a36c897e25c29c3384d4c42644d9c60a44496217222a2c54d2861f45088912e2ac698a723e38d33)))))))
(br 83
(k 1 0 0x0)
(br 51
(br 156
(br 113
(k 6 28 0x8a9321ec9695929a54cab95b24a236989552961024c53f23e4cc578c712625c47c9b097226658ab1311da548658a923e49c32c9b17ea884090a17e598a3)
(br 118
(k 6 14 0x1551154c44b866a0e47c23e6694630c2e51113b136698b7086a4e4c48a99623e2cd0b13323ea28224cb12e4c51b)
(br 68
(k 8 22 0x13219a8693f22251c2cc6682ca8399a30c1e9024444453d20a9481649b27447d33051071226868cd2228a84ea1620a5b84d89929217c50d512f443440a6214a11f2dc898a24cc4995b0ee2045498e1021dc3f87113a2641fca31862bc82a3604e8a2a18a184e85e8d6a7e27489a869486b2048888db3a41452894a2a282a688891b29a2948992724a5242f9154f44449e92325217a42c5289d2057910b0de598afa6224e1fd3332c1021351108a89d4a46694623441d2509b5bc54c8394a0e22e50d0a524a4283b88146c2948696d29254c3b96e11a61c5284b90229a8686332241c43a2607e5341ed1109e4c442d152661dc24c5f13f48ccb0989960fe8590d2b246c698af23e2ccbd34431c9e885a0a5348d96d21a26441)
(br 73
(k 7 19 0x689271274440812e47f0e630d070b917c204968a52a4378af0b915647d2f0cb0be1491524f442a2231c57972334929361a211128e8388519a494b91464c440915266468b68d21968286889b18e5548f8a9196898578698ee8584a53f20a47c6194115e5985c8408a230c599492261048d93321627499)
(br 101
(k 5 15 0x28c638b91562047f1160438a26889f9024eca089994a2cc349052745bc9709717e2144589e17c28c6f)
(k 8 26 0x132494b99572364cca287722634c6388d0d12941c40d5230811328585fa4e2e23b8c71562e48385c8a52224b46884d9a62f4458a309b0b92fc9995215610234cb90d22f44688b1a26685c8d117c48c2f96e17263a3e2865cc9e86319a34c618b725e28c9395b2c22ac638b920ea488f8a9216194234b918631c55a2614726c89aa614a1724d93b08126428c8aa8218c98a1a3f81b5111152525e9662223348692f2621cc319410924ec379250a92945190517a234618b71662bc5588b15c4b814a4c8430994443997e2bc5583b96625c3c8598f613224e8f93b2861944388b11a1fcb98b728c2f43d9361231664a4398872fc4d897156544a990d44c4fc4bca327625c5989b41c1c4329861362666192524651c5993b2521864c92d2da434b90bf17282851c9491f1664fcd88732643c91525e41c8990d12e1ec4d8a30652f488a8231c9d))))))
(br 131
(k 7 22 0x9189b0ee136a996258c2185593a1acaf85fa2619a2fd3f11f50c2c457cab25c1ac4e986073132668a52be1a43d89d11a30c3f89510244ca191b22417e8d9720949a28d8551321eca084f25e58c9f8951364982f42e4214990d23f87911a2a4499361f46881b85e5dc4544b09b0fc8994909e30cd3047c3e9a64fc8913a598ed)
(br 91
(k 8 29 0x24e25e47c2da89a1a584b787b344ab894a362e29f826c4ba26578c3a0a16222694866a3e4a84ba8a2ac12a295132762ac81054c95156899312964fc918fe23625c5895216344c3188b12e46c5893207f3350b064d1f26c8597a2362a6689af2fe316b690b2765041a28da865ec3454b09e12a57cbd11348cb7858ac62ac7709189b09b18d2709b1cc1fc8d9453445487b17f4fcb98454510f61625486b22c2b90b2fc2fc898812c214a4c93f2c65cca994309e1ec4a8af12e4e8a185891f44c26c9d113204b784f1526384e8b99132c44b86b26250c3d88915e618899da04f1dca087b18e2bc4d9c606b2a64a9130f65ec2b8c70e60d6528a915613c57885a92484d3)
(br 113
(k 4 14 0x1164c4991620f4278732862bcbf12626ca08c7)
(br 99
(k 1 0 0x0)
(br 94
(k 6 24 0x162484a488d2c2434409312be23e2052715223e5f8ed0811fc17e9393a4cc4946695f08214c548bf27647c69a8623e2fcc0a1617e8d8358651a64c44489b30c49c97264558d1)
(k 8 32 0x4a8288a910d11b2342786311621a938a9262494a185507f47c2486526405a4c88d282494a194d262154828650d23d84a9a2081264a587924630ca88b115212439865294bf0953341865889297e4d86192e10a254a19561361868d8ae09b2421f41b9772268f9232366980a25787f27e2828f8b12ca15c6890526c4946911b2344084c94a2a44b8949861dc8909b1211a23345483295648c4484da7e5051f2665c85c85c93b27e534992cc22c224d33b414d344a096926256cbb9131164fd1f12e23e4c4a49152b646c4091311b344a0a4e14c26c770102154978d626d1f34c3453f0822bc204651314545348d2824a8c309b2c49989396649830c9193307f50c3c88d02652c3188a88613c3987b264498ab12e1f4448951363445993a23e1a646c2fd4513a9291312e50d0b)))))))
(br 113
(k 6 25 0x1155105b9025149d2ae142949151131eca69330da18e49d41052214282288ab14a1025f8791662f844a621422e893ab612e26c348b32b61744289a3b44c4a899618691865a5a102928a3)
(br 118
(k 6 24 0x989961969386590b5c449cab1532368388d0ba1025e8af19a0e24d85490a1e4a884c4ab88b332274a49591365b4cb22a3348918624e698a886d2e452442d710f22e4b0a5a21aa088d96e13234d1f12f21647cb3)
(br 73
(k 8 27 0xa69a2414229312e241c0da2cc512a42e8691320855444109d594454b88851664fca787b25e59ca887911243483a820bf264448c7236494a88b31a28f8033275851155c42e86d1162890d1412241093d0921e45491b24a54529141077344a311b2162a44d88d9271864c8b312e4945184c9a6274688c72840be1a63fa0e2bc4f53f26642c2e51b10744c0d56512e31ca492510d2da659312a227a8a896ab20f442c8913f1968289d16615632c5c8af166689021461025c8b31364948d)
(br 68
(br 104
(k 7 23 0x3993a454a389b2462846990b1162cc8f9070a64f4868af10d13f20e34c578a123e1dc5b5652a64341c840977262a888fa7a114bd1161968596e1132dca5152097ab6949071661b44d84509a534578b728c25c47c7b2341cc85)
(k 8 32 0x9388b20e1fc9d0b71cc9488590214c698cd11f31c0fc5f2362522262528d894a4e07f2742291b0be4bd2302556c1e9020e61550b0f2025c859272f254565204aaa522f4cd04fc63897274b7084266b7953252828949772ac528a912926c1bcb30a0a164a44d17945455494a9a1b4cb14b434102414cb27a4bc5590721a47d3109b29a4342593d15e6643b88d14a46c4583b9663d86690d04d2948503faaa524929af2625042794f2da2cc8d8ab20e34c8a8af27a47c2747721a518264205410be1bccb20e4c4a68cd23e34c6390d27a2344109396e4346685b45296e69883aa642cb783b98e56c8288503783f9324345b869a4e22d2914a2526390b26c2f48289910568485a360bd246335290b730cad8771022264c92e04c99a9495e13247d330731a62949f8af07a30cb311320e4e81d84528ca1))
(br 43
(k 7 26 0x1ec252508d32e28391509a14c56c6b0d25341d8bf03b2a44284e91a10a2f81a4a311a17ca68a912e5981ccd132c2ca928cb25a48c348b74c42f5490a91c428cb90a11722349d93310246c46cbf29e1ac4b85f2ce2cd050b90a128c1c4b709a32c8aa8213a284274971022a4a5)
(br 160
(k 7 22 0x4c8519272262ac698c747c4b88516e0c709196e4eada54c5c99d20e5085ca9a2462e43989714644ca98d309d31d0b0b39322dc4589b2a62ac4b8c71469684c92924625ca9a661362845f12920a2f5510d329a26c1c86b2c655c5594717e31c5792d22625c528994341724b42487314a5348697e2bc5b89b12e2f43c89a13641c858d345414625c9d09a17cb30a50fe28642c52840a9e2fc5b85ba5e26c5988b18e4e8aaa9a43442d152a21e4cb)
(br 63
(k 8 28 0x48c09a284991c4989490b717e8984a4969952fd5b0bd0a92fd0709921441c9715623e5182fc638c31162ac51a3ea684c8698e2226194a892521a41ca117e30c4289d18e4d84d88123e42c5851b0d225c2053124a28c4294d2a28a80d64e8b89610f622c938690be4b48a8e226c2294d09a2c266931264868288a929a194bd16d544cb0bd1e4454658822260bd2750727a51c5b8af08a1ec8585f0814542746d0f22145488b29a26cd105fa522f4348ba29a4681868f8cd264b08a91562c22e88fb4223e2693313a104a88d12e4172a18ad8bf2841cd310be59d05)
(k 8 31 0x1c4bf22c59849d2f1424fc2e8510b31bc5584117e30c30c294cb1c42cc6191b2262dcaf0da4546393a102a8850813c8f94a1943191317e2bc379150da1742893a534d10be1022dc5f8bd166838839361052744d09f97a49c1321cc5e93a134a69050de24e459962dc2f89b0d24548385d1462849705e8af2748d0c70e646c65a6217a32c6985511a31c688f60a795e5090a0bd204a690517e2ac4d88b0f6214658a522a3c8142204469612642f92f1861cc638d632c559071465c8a9)))))))))))))))
(br 102
(br 100
(br 83
(br 81
(br 131
(k 7 25 0x11f0cb96325e509230ba1d4b8a52454cd89496211f2a4e399b2464d4454b132e8d8a8971252d88142949520e28a8491324d4b295d0babe88d8548954a56108f23e5846987624647d1109d88f1325343f92f2c253c949232a4d8a6223e4d807147c8f4eca793f25e4d4919612b6c2847d5b1314fc9793b29629647a2e2529682847f2964d49493923e46c698550da5841fcbd0bd2542f4991768685086511f2c41ed8525a1b4b9)
(k 8 26 0x54a3e252618da25c47c25d7f33e5449e86f2beb388fa2a1ec354af0d543447c2c50d2a24ccb084311f3549e87b25297848d2923257c9793d11f4ccd715b12e23c48d112a24e54f13b15548d3f1332f64fc4fd1f13648c47d550b122253d5733229a5d97d27a0fe17a3691f2964fd290588e28aa2e23e23c9486f0ee1ec49a4a0f608e3f8a114f13c2aa6aa7e0da5791f42c1ae4386107614c618490ba1bc3489f923151654418d703890e23491af643447c5d11611a4c44997f2464a49790b21a21c235192bc6d1110610da548ea2ec2c65097a0da1c4509322f66543892a58433e4fd152be23e9783708d61c4fd2310c246548432c41b418ca917a174348479622645084f27e152418931731bc971893466744a8d72322ce34834abe26a9298721a1aeaa81f21608e378831ed1b1c615f0de3685b0ae18c3b8352160612647b1111424393511f5445948f90d1423889b25a2c44988f0ca1d4b9))
(br 106
(k 8 35 0x12323659cac95d2f656c9794d2324e4969172264d4d0979176634a89112bc13254cbb11e4bc7f09947c23467c4a8ea20c1988709a26c4c91f2f62484ca5207f13248c419532365d9130da2884a8d20e254445c9525e444ad87d23e44d3302646d5c48f907246614ae90d22230814725491a0e22c3d85322220cae9530d209a30976234ab92f26644d610d70fe4b41852922e2c2898bda462a28f851d3f23e41c5c45850734c42d8908b154ae939634252234611040a436a220fe20c6991b2469880cc26a4609623422c510f64fd3107f10c0f6b0b763264c55b12345c56d134cc5448897f14f4a40d5071111544a84112911b22e9989915751d3111a4b9520d30da26c3f932a08ae87131a45c8391b2524344d90b1650c45d8752c24cc28935222544b908b07e17c3286f22624614ca893327e0c48695e20c1f4430d247c3b82f93e24c47907025a46594a79710755fcb495d0ba4343b89325cb1)
(br 113
(k 1 0 0x0)
(br 71
(br 153
(k 7 22 0x4444444b4a3a6245ca8952222618c29312842a52f13123e4bc9698f22e48c198c30c425cb117223611a9191525227c9516322a4bca893d5ec9288c898a365e8919554d44456904aa2aa6828e5491735e29a9aa3622a919252a257c4f892a5e0cc499ae0da584a9a9e22253425d1b13263c25d1725e15ebd91917245513)
(br 54
(k 8 22 0x1552628d869a26464c28930fa2a2142949150824c4499192a446d4b19504d51c8991948c2a45e9312328b841c359a635c8993923253d530994342e88892f0f614c8c85d21a54c8b8919863f844c918870b60956f30a45cb911922c0ea8995709a6144e4b9a2a2ee8693122e0e22849aa4650488889a7a236152ab9ae1aea58888fe53caf19523621c9d85d23252ca09130a3b1a54c89917282174a5a9a4c491a3e046ca15342485d1322e4d303d91546c711514e48b89a95e25e94850a3e1a63f8c2a4625ea089e93952c2f48b5ec4a44a51323e2f46152327622d69)
(k 8 29 0x4c4838a58c32ce53c1585f0f21ac2991125e2ae89abe2c6b695315748ca882523e464bd83f89187f59c9788329e282898b90b941c3e9a611725c918a11722f4a681911a1f48aa3605f1fc6112620e5486991615f2da4440d55127a4c42623192358c51d6155c25c979065748683ca5211b25d350c8952a985544c88b15e6151b2e25848694117abd825d2352c55c7f08da2a298549264642265489517a45ca7931296464c683b06625c2987f17c2344c83b2765a44598521a1522f9a61512c248c9294b2822557b47c2bcb916c57c2bc548a117a4f486a2624c152615571425a4a7af65cca58c30a948c2c22d93525a53c918b92348c85c9571fc7b)))
(k 8 28 0x14b2bc378a8a6648c2f8b398b10635c8fa7e4351b11b5ec1b4b905f2ec2e49aad22be55c8b94d2f626c3b93b4bc4582a50b0be44c9783e92f07624c4d9312bc5e8579725ec1423688aa66444ae9612b225e9e8b8aaa52c24d3f09715ec58899292aaab89fafe2aa9189189761c1b53110626222caa9ae27e83a36088a529a8af13e1c446ad214746d0d1ec1bc9784aa3e44ca792320e17cbd96954c48c41caf9765448c91f1162bc618d310d54c4352f22e4cc1d85d2ce262858d71fc25c27e06a578579ae41c7b0b927c8fa361572e5110b912e2bc46ad21723f88595d174589534946344cd0b00fa2494244c4c44d1b44c4952c22165e8b38952ed1b0578dabd842d9f5a446c3693117aab89b06d1232f4838fe1071fc1849b43426c284858d34a5410bb1c447c2bc6989e91a4646d1654cc0da5097a2460da3d8931061546113f17a45c9697141c3a90d1330fe434bb2e459c8f9112a499)))))
(br 113
(k 1 0 0x0)
(br 107
(br 74
(k 4 12 0xa28f8971294541468aa36434a088110a1ec3589f)
(br 94
(k 4 13 0xfe859364cc4a4970ca15c9790d22a46c47875)
(br 88
(k 8 32 0xca1c44093608325c2781c53f2ba4b4ab94126a13c318411fc20d511475ec2f88135441d0d1691dc50c9191e11e9988d129284354354af45c354930a947c12eab93d23e4a4bd96924a1f42f8354971dc8a88d14220d2704792e4fc838a121428eab89320e2bd2f0479252861444192f55c218252fe1f4bd85f1528d81bcd5097252478bda1a0fa498b605a1444b9312be4445ec5f22a41c9f1070998ee1cc9192e12e3f89f12646c4783f86a88129a5489aa1a11c8311b21432e4191a24a1029495b2844cc8a90d1261fc7105724623648d972b655c99927126a988a88547ca3)
(k 7 32 0x5493258539048c9888124e9f88722e13c398af1165483f857a465444b86d29e47c2f97b42c2d8612d26a88f8d51f42bc4d91a2b69992f049932928770af102508388631028388f0919524bc9289f0f68a90d08f46c48c4993f25e45c8d88f21448c8d85f2725349893f2da26c8b8d60a110653c9789f04e0d49689709b4552915e152c588d08335407148c979272662351f58413d1b21a126479250ee214a3))))
(br 92
(br 153
(k 3 3 0x11e07b53513)
(br 54
(k 5 21 0x990e22844094634cbd86720e5bc1fd3f0be21c3188f23631c2da3e2bc1ad13)
(br 137
(k 4 12 0x5126a1e49792710647c47a4634c63893)
(br 99
(k 3 3 0x8f1ec1ec9b)
(br 131
(k 7 26 0x2840de164ae93d28c8f90a2f43d86713e1e427e5889f2040f65185310217c950318bd9631423f9761dc399320fe21a4c8b60f619c2ec992340fe4c8b15bc5743f89f21c10c47c8b92325e1bc1a95d28c54d470b14a4308230672f43c96f0e658c3d9360a132a444a38bb29a4a49a8bd09b19c284850812543d84093d12a4c88d14b1cc205772c63f94f10e16cd303f946ab85189f46c2c48f)
(k 8 31 0x4984095d50c5082b17b4bc358630e642c50cbb1fc50c5186b47f0148fe2648885f1d4318530e61622f45788d19c978588c21ac9b01d4589363f8730a62d23589207f1324344688112a8f8512d264cb78531061e4398d324e46c5790e23e2844a8510f22343991b27d230a18431062bc7f63426421ca30d426c0fe1bc578530be5ec69ab68586b29a2165d97313f48c2ed1b25e3d828cb187b48caf85f0de0f64988f93e5bc9785322e2465788f9a61cc5d91b59c27e134c28812a251c4fa86a781ec938812ce1cc9796329611a43a4634cc691b1262bc588a316c0a30c658c3087310614caf91b13e494a78f68586710e4bc8b94d55c42c770b10f646c8f))))))
(br 77
(br 88
(k 7 18 0x1691471fd271065ec2b65793f48c48d2f07f24612ea184bace8595109347c899aa2ae399150195291029f820c3e8812ae9f9aa2ae86a0e20e4bc25c7f2f647c8f0ab94b27e25c1a9aa458268350afa0e2a693845483a5e4b96d4340d4af0e623c45cd515311e355510351aa548495292844a445c7f48c48c5783542c41d1f11f234a3)
(br 53
(k 4 14 0x15b4449288b1aa47d0b20e34c4f88d12a30c2bd15)
(k 8 32 0x3fa164bcb391729a1466a8352461023a95e4c84caf61f42bd5707147c4b91120e1cc478c7033a8628c1443d88f8989110e265cd8823e328ea1ed8d48cd510b09a2f8470fa3f8918815ec1d4970949468381647506a6443eaae4bc0fe8384e48394d12e3a929129444a345441c3d838946204610af0289020e4309110fa4a47f26427ea98e625251c4093d03f9aa8591522e2646987324c28c1fd1f23ca90731aab4857857a4a21c2b86f27a47c2885f05f24c4b8731061c4478c71242461647f23e15e3a90a22a24c8d0a920e5a4398c715b23e1943d83515e53412ead83d9a1322174c095121645c9194d2828a82692547cb689912a09c418731fc4694623e478312f425c9189507e4949794d18623c5e85f0494548391f44c56c0f642d5b2ae2643544c89a1cc4795217c8988d12a4f84a4bd14610224c651a622c8683895e2142f48f0e60be6389722630ca1)))
(k 8 30 0x5d90d0ee21c61a0e5041894f11e1521dc85a3e31c41c8f8a91d422e51cbb9692b65bc3f88729e4fc9390b0ee2ed4307147c9307523e5e86190207b2228393e222354428771762881ccc70e230c4c88117a2f88395111a46c638731ac0991fc5186d13e2140fe28ca917a478518ee1760fe988d60be0be639628f8970a90a92da5fc929231624789711f1743583f90a0da5e83fa1626428c948c70ca5da860d350c5d8f604ed5f1fc4d5230ba52cbb0e250c348c30a30851fc979431dc434732a2234434b112954c1fc9a8de2be34c4b90204728c86aae1468d85191f23c4385d93e1b428ca941ca10a192e578444979621449c91b29a1b44f86715b264418d50f647c06d2548ca9a42cad8d315e1f4ab8671aa264919522f48387507145513))))))
(br 107
(br 93
(br 88
(br 94
(k 6 21 0x4b9060ce3b92126614c359aa5ac928938fa20e86841a360925081fcd554c2b88393a13a468730892bc354ab)
(br 59
(k 6 25 0x518930be13cd528e1441d8571061cc5591f094a864d4bf92522e47cbd96f41c99855a2a26a24d0d0989aa8584494215628d531c624241c51a3622a38c8391a12e41c8f91527449c8d9472961bc2890b11a41cb7)
(k 8 25 0x504868268973541c86a8ca45c1fca30a31c44349308342c4d5330d51ac25c5b48346c225150831263e85708f9461fc7311b0ae4942d9152bc1943995d284468e313314620cab0838fa12119c2b94d0ea1fc3288d1070865191501ba0e46c9716942c8308d1e425c5b1212bc5249aa660714fc4c86a92e434354d890d26a5d54909953c2654d0fa132378a115e448225490e217cb70a320e60c9984c92e4a48b87915e2dc9d1312ac4f07314612e0fc3c82793215c5b83890a5042824c8be2461184ba164186f15e236214a11072ac46c4b91a12e4988d8ab45445491a662462164b8b622820eb694120c468650ae0fe1c48b88529646496839282194a310716e18c399b131a51c359112d28a820c4f0c642c0f82f0921e4428862de46c6f0512842f93315622a5784451524c20c3f90d1c64944fd2313f2428d94b2661063c88d25c1aa4192516c3b)))
(br 45
(k 5 17 0x6a84492a2f43d87f2e24844989710a41cb08af1564945b911)
(br 76
(k 8 22 0x3f8b28988a748c8f98d354504b713d44429648cb389251c29d1f1234fd290399aa38891a1a13929a948989aa25c9286a8e20f688a4e0ba25a3fa2e2468382f9072ac2221123fa5245cae9072865ec5581930a508e31412748d81fc309aa2844e9110e22529f84aa7a27a8d8189da27a4647312941c4650d15638c10a4488c88913c928392da2ac83821a220fe5091b47ca302545f4c4a184f13a2f44386f14e27e4b8248fa1420de538a610e1287f0a128c284398079413544e8e322427e8d88d1c649d234cc14ea591126654c38ca38c7a36a18a1129266af83e8a10fe8b851d431c69185b91620a284554490e224a6a9111c69389491b4344a46a95f11247c5393f504584ae9332de5b4af8a315928e8f8ab21a4b43552724a45ca08ed46521)
(k 7 25 0x50c18448c2dd1f22e19c388731fcb594324e2464e9aa0928386a90709e062aa83f10a5182989891a9989f87131e5fc4a91f46c2743888548425493224b084a90b06e24c5387d22e4cc8d95e2ac92809e949461c44288d0de12310528c929394fc839350212b2428a686e0c6578710de47c46a3624c41c9390b24650c7f08d4ccb7851aa62aca1028c1f52124a50c3f8f62142a87123e5bc9995311a2aca114341c3a8871aa2dd11))))
(br 94
(br 153
(k 8 34 0x4c9211214bca786b2a61327682485dd3d11b524a09690ed4c425c9924617c8f2a611e17c7329e5888da5216746c94a4a56c4d4549250864e823c6350c25d0b14d0a29c82c42a52323c2990247c6bd2709d11e3f84790e2521d43f92723e4544e92f24a42c8b1310fe5b42c5232be2929087d0b122e8c88cac22d29494321609923d250b153c25d5b04bccd9392a2584a59211162bc970fea4a4e47cd508d8d52bc1591524a2742d89711e4a88585bcb146c7713112e14ea887d2421944a8772d22368c81e5311542a4810732c446c532822463f8204a9162264118952461cd0b0399124399611e22e8a9562fa46cb78652622bcb49152be22ca187f34414e9787f09e94e1844691f24a8d84ca86252ad9530a62aca1)
(br 145
(k 8 24 0x50c9a92700e91e1ac8c87b33e0924d92704ba4e50cb0a422ae9493f29ea384bab6089132948610a21ecb08d114225226ca75a41425eca71b458c97894a9e8382864b952658670589212724495708f4944a893ab61ec5085493229c12e50c9ca524945b1255ec4a56312514b50c9c8a12829f894a0e3f82246f14e1cc4785b15246c8c85111a5b8a48a0a4e2d28c86d24a8a853d270a0a9eab85f028aae33e5ccad8430be5758715d49ca7afe2628d9631575ec53ccb2ce8585892507a2dd1f)
(br 161
(k 7 27 0xb4a7e2d2938cb12a2643c82550728425d414a42750505b21c9a855c9751c2a44e96e42c2c4688949124844a95e10b25d251272ac20c2691e12751d190a60864648297b0da42c29a3624e6352f0948fe0fe578ab11e8b85b9da16e0a11b44a5071fd1f)
(k 8 26 0x8d94e4fc9387722a19c25c8f12732c56c9b1562dc1362ae4b90d0de4c55b03f9969391914e4bc11a1b8659528d8ab0ab2dc2848f13f47c83055d3925c838478a746c5b89215242c4e95f25e2c46a96914723ca490d11b4649291729e47c5589b0fe3988d95e1324a48f88f2364954b12923e23c5cd35262494af94f1514bc5794113f45cb49270fe9082bd1b08611e5387f14b14e8f8a7a1641c5308908d90b2dcb48a114e19c559271b42241cc6d55c5347695e1da248458be09d49c5b89f9322bc4794b1fc26465ab62522c48f94f12a3444c81fc58a7ea392f0f228455a0e0d520e2825ba3e4349c8cb0e64bc478ab2ae14e8d8ed1292bc2dd0b14d530658b758cc991924a29c39814e9795714725e90987216b190546ca591715e14c5b))))
(br 91
(br 104
(k 7 20 0x919272f650ca595710a2a427c52c950830e64683d9468d82ba420e63f8468732244a45787f1242348f0ba13e828539564342464687f2041bc20d0d09f1463984495e07327c7f0a916c20c3f89220e1242b87d0d61c4b790b2a217c8f90a2361fca70851362465190210228c8d0af23cb1)
(br 88
(k 8 23 0x9f4a52722a0fe548a193a2348390b06586f0be50c7f0921dc4088d54c14c3988121627ca5aae2465388f9272f65cc839152d642c2d8571522344094320c4d88f09f0c653d0d1434bc27c2347312310c8f88f31a18c2f8992424641c53f08319c1bd071212251b07f0e60fa4e90b22a41c468a707352c4d88f5a44841bc5f26210c54c3f91b2242244907f4541fd4309d16c4548d91e578338919432362368a9060ea3884493623e4688f88d09e9792d11b09ed590703f11b47c73044a3e1782b87118c454448fa106538218979062d84490d1aa52c4089d1fca3)
(br 84
(k 7 21 0x44b1a41c8f96310622a4a45793d16342c5ed4320e3f8ab11e0b622a418ed0812251b03fa465381fc9493148c768a729e5bc2754320e5ac9790b1562de5786e08f20c8b04fd230e63f963286a5891839a160e69888b1554542de8d90650c46c3fa7e25a48c53a5e2aabeaae13f47c53893a4622498a420e63544b5291da25a8a8768e20da888949022aca3)
(k 8 29 0x12701b4732bcb79632868593f23e1dc48c9f9272861c41129191f0cb49c811fc13f2461d48896d1fd290462048309391f224a326428cd504711242849ca58d52250d07315e978ab11e13228c978ab11e4681cc9f92306e50c219192424c88313e28c1b48d25e13242c9794728653446a3e16c5588f46c1fc4fc9929c2547b08f867264b485b0539412242194642ced06d0fe1743488128243476a2a19612f2369189195e0e61444a8a723e19d3f07f454469120d61b81dc3985913e06c279270f615c828a70fe449462ac2d93a10248423e519590711fc9909d1ec6a894a6a4442d91541c0711733b4928e6254224830fe1128688f264558a711b14741c979272160dc3f85b2741cc8d0a31ec51c2b8af23e2ac538c64548b))))
(br 69
(k 7 26 0x5191a444378ab10249c8c90528e54d1b09b2643587f0d51d425e28c5487b49c469261cc4a49e9392224649294f10268c988498f61fc1595b1368585188d88d27e112519692829994b29251cad89324e768408d14547195e2748f907)
(br 88
(br 81
(br 131
(k 7 26 0x2042be3453f2a24bc278a926a948a9af62523989aa9e43454ca6a9626a3b89a89fa528b83f93e2a6c48a593f4c406525e948632925349a94b56c4a44f25c2da68cc795532e47ca7987262284c1a52a182863f94f13a5dca594d56d5713515254d2312f21a54c9091125245c2b91f2ac27c8fa362461fc8f)
(br 75
(k 7 24 0x1c94a44d10610d5b0fe4440181f1420ec60d490e2494398a715b1251aa444a48fe2b6a787107f29c97a4612727e6a88d0e21dc92a660539525644f2860fc1784c971296534178811aa4a421a5e49c20c9f1331dc0fc730ce8d81dc29d9546c949432be4781c55b26655899929156498e3)
(k 8 32 0x6a91113652c509171112bc5553f2924649289d0c1a4649d4307e4344323655caf88f1da5449e88d25e47c2a4194351414a45048112d27a2629488ba8247d0d0a9234236aa9690ee1fc2354913e5046892d23224cad91f0e6a683451b49446d1145447c32c8d85d0e229a9f95d0713449a9492b61fc0a838906252a991f5545048fa5e2aa1cd690a926a2049f0a728426a8d9da050a2ece92948446c26a8da9a4285351b08aa5eb896b29e3b49993528250caf9174641cc3f89f26446c4d923434242a188e123262328812864bc2048330a2daa09711235741fc99a6a0ca5053f12343416d6915507f2a44f9510ee4d55b0cb93348c8b81fa4e4bc470a6aaa16d490652e229c8690a6a87682048f554418991361cc338932b647c3f943234719120650d12348f8832621dc4286a5a4a092d13e0c9a5e8a92d35e154d18852ee5fca08632c645c4323254ca78a126a50cab)))
(br 63
(k 8 29 0x3986513a658af1294444688112604f49c5f1295bc1c51523e08127c890cb29c4449704e833a529f89f07332c8a91f2962a658d4724618d0710707d48c658a711242892891a0e28e5791e2460be83a1a29241c57a2e094a46659472a213c4088513a25c26c770b61acab8858e619699865881152448859470ec318a193f20c25c5f06510b32c9310b0434cca71270be2251f09393620c4c49319c26c8885f26669c50caf45c5348b96329624c419570bfa8e4b91e12e0e620ca49b312e4d92d0c650cb18b1a9645c47888a4617c1c4cb41cd5)
(br 153
(k 8 33 0x49413e3988b9128d9292e62748a82d8a723257c3a8990c609c1a97329e2746a8ab23ca184792656c93818c4292f27a5548c8a921651c4f86b26a4a51b031a365f45493248c258b788516cad88da4a04ca589324e32a534859292be2929a94f1235a48893f24a484d512f0b62849d097a465346a9292be4786a88da9256c539564b8e30ab16d4fd530b28ed065534508d113e5ec90838a7e22e9893511911a91825c6324642a3612e4549889f0d62894f2b612e4fd4311b4a446c9faa624c2182051b49446d0b1c62865f47195326a2344c49e9512468d94f12942c92a220972ac9189d25238c4ca4e09948c3789f28620449847a62274218973540a61cc2349908e278a925210cad8e312627c4091257822e5491e1524f9530a257c9782194e5a44c94f11711e498850a9274ad92327e49ccb)
(br 101
(k 5 18 0xa64f97329650ca992125e8d8ab0e6264ad90727e24cb489b)
(br 144
(k 7 19 0x20ea384314749c498ab093a8e41d2f14752c20e4b9111075b5510a189f2f25ecb28733552511129c76850d074f47186aaa61128f891a2e09f1cc26aa39251114f47692f0bfa0e948b8a624b855883262a98b892948c2848c8ed23e4c81249724a5248b91925e1da9892319d1b0970e60a751c51d1b222919851115a451c9ea6224e4989fa2e1aa10a8d9772d24c45108504f264499272240e69fa4a38caf)
(k 8 24 0x3396b27e27839076504539150d545c8f826442a460a142c4d89d0634a4134990a7216418ab02b2363594b25c50c531c611a2bc2de50c4926c9f8e31561f4428ce1aa5449e82bd1b42c338859364bcbda222468a89f55c18c3387710c1360dc858918de246a784b93e2ac0bd2f22aab91723e3988d8ab893112578ab22a1285c4949472f64444c8ab25a38c92aae2aea189322a26caf91723c17f28e5386b55cc18732de2aea795f1232aea589e9234bc8b851d231aa4557b23e12e4346aa4e21629e9187710645c9791f2f6a18ab8d511e4549d15708f20c55c9723e2bc9f1432365582886a91149c931c62d80de8d82f29614c51d23156ab85f25e47ca997b04a27d07))))))
(br 143
(k 1 0 0x0)
(br 131
(k 1 1 0xa9)
(br 83
(k 8 28 0x1312423189546cad94f03512e1f4468530f24d52305316c15f18c99246478b28ed2524845d046446a664d4a39aa5448a87f1c43549b21a246008c4948c868d63c85315215c2586511aa981993a10c428e304728c49846c8b9464488d84691b4ccaf91713f544929410f252cad9311122462d93d21a2144e89e9464549489b2a69784c53327e4a4ad90b12e17c3792306654c2189d28424626c9692111e4c4af9171da4f4a492f21a4649909ea365448d1122747b2bc24cd1)
(br 78
(k 7 23 0x24e11b2464bc1bd9d11e448268a18e22864bc7d11a4c89787b0ec28c9b12a24654816d1b27a254ada1606b48c3e8a19360e2859aa0a24149e9291029280eca30ca15c278a90b242c288710de5cc4a95311e4cc918891565095e0949123b4288750fe1e4549252bc4788d45428cd1)
(k 8 30 0x1fc25440825511272086388368ea4c8d115b28427a88a4a1aa2b81b4631842048d14317c1cd1b13327c48c850a916c5cc4a4a11ec1f4970b9a3616c3d9412b610c949128584a9465240994cd1b29a51c218570fe1321fc8b91216c46c7b16123446d391361321329892d42c4fca93b42722361024446d2620e64f89b0de18c2187b12e56d0b0a609546ced21a2ac479323446b16f0a29795e0e22520e2579521ac4387b2163b4869414541aa26206d4c50b264908ada7e23c1ec99a2e3b429a99a5e13f29223c9b1da17c2d93312a1f481111454144549a25785792e09549c3887b21645c890af112518194af2162248508927c3b48d142498e3))))))))))
(br 93
(br 113
(k 1 0 0x0)
(br 92
(br 99
(k 2 2 0x28c56d1f)
(br 131
(k 7 18 0xa888313f2724f51f13934c47c9ca8624a59d35139286224c695127e4d4a49475bc4d50d0872221dca898d06614c39a2e58c13a27d7b2e64fc1fd631a621a5389909f2c41ec4c942948278588ca28476911143264a30ed14721a624b12ba47d2d0a146c51c9693d2ca52c4946aa6a2368b886aba33e8889693548d21)
(br 145
(k 6 19 0x5a49913f286286b4817c50d41264aa858a1a28d7b046419670a32845789f14f146538538af13e234cf8950631fc7b07b4cc272272a1a3e34cb38a72661cc938af29e67c6b14348429d1b)
(k 8 27 0x46c12a9390b25a5042188727227c589252a6518859aa216a78a18a19272724491b20c46c938b12a65bc9691924a354bb9674cc90893a761214943785f14e464a690d47c29c2928d8f61ac449711625049693b2f653c9084849347cb186a8e623e9c817d1f49c1aa8f8861272643d8a7216b4850c7b24a4845889f07621c2c97323e5188290b12547c8d83d9aa23e5388fa7641a7e13229a2c4891434e4b194b0a623e8596714e23e8d85051f4cc5187711a0a0a4e418af0fe4ccb38f642809e8fa8616c518a70ee14685a220a30c25c49d8d50e22c54309c841946414379126345096124a0ac17d690955351f0830dc6153311f53c49d1114ead8ad8d50b24344a5430e6484b185388d12a46c3d96b1262744c8af22517))))
(br 99
(k 4 8 0x9e21a20c13e6a8ab14128c9547c8a87b)
(br 80
(k 8 24 0x24624a56d2903f88d4946993347c28d510a3272c291924224a939170ad85193a47ca711f48c3583d8a649c2fa225ac0bd1dc4b93a534b791715e27c3f85f2622642152350c4e44e51f43428c14685afe48c3f9272d64e45706111222c3c92709a83db1a444a3a6630d3f12115e1b88fa9a26a2a290a862622248312125c5643e98527645c20d5f0c624c2991f0764342b94614e1dabb93d05f4c49c94709f59c8f9111dc30a99a468d8989232d25444996729e23e2f92515e1fc9c88f8e228c5cc7b1cc46c1451f2ac17b4d44693b28ca592323e0fc46cd32865acc288fa1a54434c731432964ec484a193228c928bea6a1c45888d5a434c5395615627e58cbd1a62348887b0ab0e625851a9626a868adade484918c2a863f83b47b1622345589a94634c8d87115c08d13ca313545cb594b23651c8f83f14b26a909230a88ee4854327414e09956c7f4a434d230e61c41a51b0732ac5f12327d07)
(br 88
(k 1 0 0x0)
(br 60
(k 7 19 0x44416c69a0e1948d88b1265443d9410ae25c3b88313a0d61322ac298b62524c434c9526a249410994e42de5fc5b22ebd95129c095444990614342293926a5044e8770b21c44690a08892a9490d2a21dc2b86511a2f47f041941224d5)
(br 74
(k 8 26 0xbe4c4a722a0be4fc8896922a8f88fa1a0bea1883094867d2917c188410b20544910a22c3a9490e24b48c898a1a234465152dc3988f9432628d85387349429c354712623d83b53f13e1fca30d513e4c452ca1a1a2625583d94616e8891b41c53498813ea39aa535070d516348cbdade262a98a696b42c4fd2706aa824343a84cb1a66c8aa3e11a49d251912324fc9891522e5ac3a85397a13e4693524a13e93817c4f9aa83aa205b0fe6a9250ca30c499530d650c3488d1463882651f282398af15123e5c49d0a088e47c398592d650cb79530d69985188307733651d1f46c89)
(br 76
(k 8 27 0x13317a41c2926a8bd20e19890ac254c85883a3628224a90883ac22249c9111462428d92322a8f86aa52146444389210a317a6a9490c450498aba18d3556708d88d22222483b7217a8593a22e1396e48c9672a646cb74343b49985511b23e57c3485d02a4b4309461aa2d96d2f65c44c51724a0bd3550b11b34c8389896e25a4347109cae24e84493913aa089892116e41c928711fc41d1113422e8692113b46c558a0a2a20e4e88d9da1214653321614126253ca49073544151b21a4944c5392f42aca7a22c2813d1b13145451d25076444ad9532ce4348c90528209e4ec5cc830fe56ca985fd2117c51883a1a4551f14b2768b84fc8aa369982797b1415750b04ea3e45ca494d22a4945b90721a2428d86a88d2b64345048916e308a091b4a4bd11b27d9f)
(k 7 27 0x252744e44c448c8295f23220cbd1fc3a8430aa5544b8412ba5244e9aa17ab88a890a14f13c9089d0fe5186a89d4a44e45e90723e53c428b607e2344e91b20e28c6519f24256c1984d2b24a45e8921072749c85f26259c5787f08d2623b88b23e38826245cbd29a6a8691461c4429215043542f50723628d0d)))))))))
(br 79
(br 92
(br 131
(k 6 19 0x46c61cb49632ae56c5088f21a2369a9064b43388f96350c1b51311b2529084c8a190d132588c1a4223c9291f2362a4a30a32fe16c368a729e4948997144427694943236284a388d48c284ed)
(br 145
(k 7 26 0xaf24a1aa65c579670cb1623391124a28649cb719708932c9d4a41b45f05958c32c4d9252ce58c7b1422ae13532d2742c42c50c339969f82857f2924fc869251aa2fea190604328e63c9f96711a285430ce8d811c19c590da659462365385383fa6a42c32d1b142234579194cc20c8686b53c29c5194723c14ca78909363981989b14619c2d85f11e8f8e3)
(br 159
(k 8 31 0x3544309e2742651f50c9d82c4329124ec1b91121613cad8990f2274ab8cb20c32d1b0414b4a524b4ab86d23204c29a862846a925242504279472363d8358460feb381ed4353c23e1b49690612d11c929210861fca896912949c8c91f50cb38b128c47c4d93b16255ca09470a633847cad84da16415430f63544c85317c2f64946a8aab26a195e1061fc7304a5270ce1fd4321615531c9e96709e46c2f8858fe658a3162284a391f24c102b18a124a56ca3a6616e538e3)
(br 141
(k 6 26 0x9da3238c68a9a58c31d492224a49a93d0e3232c381e5470dcbf8b3a7229a9983d94223e5195739a6941946898510e1cc9c89d0da1ecb088d14235440951554c88859334149090d)
(br 57
(k 4 9 0xa389291144c9091f11e28c6a90d)
(br 68
(k 8 25 0x3547916e47c1297114d08696238c511fc534a913a29a5788f0da21a4d4a307f06b32c5191f12a1b50b0b124ece85193212a4d48683f95e1b451a8223e434bf9572e258c16e3f86d1461624c8af49c47d0b11e0d62c4cb12731c4114d06aa4e144858b718ea083111e9c80aa9a8998fe5882991a4144c86d14692832d271464346388f24a14149c99a3e308cf94d2924d49e9250f626c8994715e1d49c88d03fa4e5b91f11e688119410f638c8588321a4942796f12758cab8bea2623e3389b13332c1968598e234414a90b6146578b711e40832c4a4b711a4c8c717f494478574a995f50c9d8a92fa24cb788f28e31c40a3e6c521)
(k 8 31 0x19b096a4ea1969129494a0876b02146178abac6226af9471aa2be65889ace24ebb91929e29c272b395f29e264928a109e5dcb496328e42c51a663d85b024d272663d94f11a19c588a123251c8891331c2f8b709494f0c24945487912631cb393516e85844ca12e258cae967286888309111428289991a1363b85b9062162bced07b29c1ecd5125132518a18be24e51c671c62c54d0a343447851888a4e354a990d2aa5ed1f2420a724e204909291b53b)))))))
(br 91
(br 104
(k 6 20 0x10a55c4485888b12e1ac8687f0e64185f0589121aca387b22a44c2f96121a1dd0708132c2c49b03a88690a47c968968fa58949196494b0a4214655d051131211128d952242434a708125434c8f)
(k 8 32 0x4092a2344b99321a14c106434951b41fc431310c241c1d87d0f61bc4192321a2144093605331caf09392a31c2516712a41c578ed20a8d8219161234a47688327a2152107f29c23629cd534c34c4e91e09391332c4b85b1fc2052129e51c8383fa3e242418658da2422263686726c46ca71da0cb27e49ca78d62bc9d014ca734c4d9071da4789f8e64c80de2d8830f65391328641c3e88b23e4fc3389715e49c8a82f9321aa3a90b06e2de638859022464e834ca74447688f8fe18e274b092122251c9e91f1643995214e11293877286196b186728e19685853a0e47c32d1b0be24e2866396308e42c8385f0ee19ca988626253cb394d22a1d453d5718e51c9d91f16c14324e264af91b1ac5399651cb18370ee17c49c671062042690744c354ab9361cc224af07323c4b96211924a23e6a96118e274a7afe41c889630f64b4a3))
(br 143
(k 7 27 0x4c89d11149c18e17c92a7e5348995b3622144c9412f648c839aa18e558a311523c718a708396251c484a714238d1b13b1aa34491a661124449996922a4c4ad87d236494518a16341aa4d8a10fe4b485919282275390a92344a8d3)
(br 99
(k 7 27 0x890ea11c999492324c41f5052764842864da222628a99628412665a9e1128985d04d85910661c8292d0da58488a5244c9088135420c889131124e86b11323c92853450c4cd3149c3295b2760a215889a2a1124d45d0534fc1fc8997122a1125489d42c17c1f91358c17c89a4a6584594609617c899152763385491923c1744d4d511e4945192722a216bf8aa8d52a51b08951c8885191522253ca38d511e44c8312e5888d0d52bc4a8e3)
(br 156
(k 6 24 0x3988109b17c3a932194a78d10859361d42383b29e35889a222ac8d9331263542d95e28c3b8418770d2174428d520a2344c9412164fc3d9231124e8ed11e38c46ca7)
(br 88
(br 191
(k 8 31 0x22cad84a4d549c0ab1aa274b690d1fc3b84c44319d2720e54c252328afa0e112ab9464647684493f54413a3fa2665844c41a4ea388886591253492a161322aca111320e2f87308c9aa2249f931146578459270be51c3b8670e644c83a3607d50c5590b05112549c831071dc2ac8b0e61128991115e18332c8990728e8d8428be2844d9a224e43432c839270cb224a3102444928af0be0ca4d87312744d1511508115617ca68730ca4944c8d54c420c472262bca38b620e10624294a7e08c8694e14651c8f08321a4b8e3)
(br 184
(k 7 26 0x17d354a89491261ac4e94d0e6464a783724e1aa8985b2161062151b12d085194859461468a89388b2644a44c8a693b27e48caba362ac46d3113f41c4948b0652044650d24226a4a49883713a28cd508394d1f476881214cb08b2462a42d865a361cc688be12526caf08525c7184841e8a746c8a8a68b61192ce55d1b22cb492d28226c8f)
(br 177
(k 8 25 0x19c07d32c8922a3f898b26196b59230be53c4c44c5434852714e2841fc53a2223c48491a3638c444a18510be64c4596b23644d0b0e608f46c8893f2464c43b423c6f04316c3f91332c4c44784f27e53c3b16724ead845ad60654c54308b28444cab14f1cc71a6626629c478478662ac718899362841fc8311b1cc48d3f222ab81f47f2b65b423943236838509331c64b849c8329246c9a9330472664d49894304e24e8d9960652250b0895042251907d11241d23068a66478ab12e38ca3)
(k 8 27 0x12712355c2ae6a9122268d88da2a2ce9f8a991b41c4948d8b61324b8e312713f41c4351b14916b15741c3449d1741d51b1295d42683f923214484429121565486246b22c17410c7f1564088aa1a658730ab20e2f8a19070219565188b27e19c1d49d0e64c88a9331324f4a092d2624eca7969286236918999464783b92e22649c3f89392e508e30ab20e434b5893aae38c479362bc1fc26299853d27242214ae88113a919961cc5194315e24ea387713323c4189194e29a9f8898a946c838973555504491b0cb2863282e93a45457aaa284205130be6344c8a713625c3988da4a85911))))
(k 7 25 0x10b2bc3991b26622a0ea3990d2368988d0a927419c9886b13617cd10cb14c1fca10688a11a616ca39332aa8589d1ec1eced09b24c21a44c992244a4454cb29e50c44d0b1da224498d10f62e81328589d2bc6890d0be46c498ed214224659461366a8988ee20c7188f09d41c46ca7)))))))
(br 156
(br 51
(br 113
(k 1 0 0x0)
(br 104
(k 6 16 0x2464e8a3a3e24c619590ab4a4454b709b42c4449495e0b9444145912a420e4694611aa6894a6a1524d44e9591271fc8f90b27e23457aaa20e2352d)
(br 92
(k 7 23 0x12623e888299122645188f094a228389494720431d2f24a50c23e94a5a222829191111028d88888144c4a54d11f0812ae5dc9f81b28e50c3d88520a4d42989d13f2648924e23c888cb5042828f94d1262247105491246c24c710f22344c89d2760e25b849c812bc4d85106d55cb08b18be41ced0a09025849693527e0431463f8830e61466988f23227e44a3e32d23)
(k 8 32 0x4c85fccb09b3544b8d314620c2394b28e4ec4a5231322de8d88f2a4a09270ed1aa444a089d0e24bc8d95e11110b1c4a909b4551304fccb274418949324547696e0948a2354a92c2504518970f21dc888751322bc4104990b25e49c4153113a5494722a5043587715e2648109921418e26c43961116658991461dc3f80a926d1924a1ecca9230d622c2fa1625c42d1b0ee5843c92f24e204511da23ca0826d432748693d0cb4a4bd1112a23b43587f0e220507098854a3249c868ed2aa4d9132464b49481896e17aa08d30d21e449854a221044288147c22a31c8389d1da584888791264d87f1024689892909b4548388110a234ab))))
(br 44
(br 113
(k 1 0 0x0)
(br 118
(k 4 12 0x26c5c91915e2143c86591234c2dca9266172a88c3)
(br 150
(k 6 24 0x8e5187342cbd93622c4b8a90ee20cb38ab25e53c17240a2641c2ac8f09b47c4143886b11e4f48f92931c2e48d26a2e2204949a1274234d1)
(br 138
(k 5 16 0x132344a932c8f8a311e0f432869131234388811555643c911)
(br 133
(k 8 33 0xa3284a39252262f414358c9b0e2494a6a0a1e44387711a3f84f2324c42f9730d64cc2d88996e46c398d31162622e444d5b31c28c26cbd22444c5092e226a789f9190b657ca78971294148d93308c97a1125b98e21c2f4a318129a544b90ca1522e479222658508c71552dc4e8890f22a28c9311a68f8888469361465091334444c29617c9b50c2e53517a1363289d1532345fd7b02f936614329cd13a2f446b3a08a17c471875cc284792e22b6a788d8d5464af)
(k 8 27 0xc72351f2224d43552907f2641fc13a5ea0e1021fc114a323c4fd4d1612341747b07b1ac3888506048911a54cbd26428d2709d46c11ea698e1868884c894a261c4ac9232224d4af09d2aca10689524443886893a3a85085497a1fc791272362dd05047c8991211e4e8ab284e684ea0a1ec30d232a65253306f11a2dc5795518e05197a1443296f1fc3a8d507a2dc17c8d08a09b1463fa5e23c284ab10716c6387921a8f9330f6414b90ab927554929132ee0de8d84ea464bca693f32c2a250a322b631c6a84c96e614388832222ad31))))))
(br 65
(br 99
(k 6 19 0x2869494703555b2a51f30a30c47cb709d1ac979131560b747c5593d196554468a35341c50d09328447c8f2ee1aa1fd311131968a8e3)
(k 8 30 0x49c49cb70a713f2f4698e305127e1c4889723442e48f0a7234498399863f84488146cb185c9551da124b89412223445e8c311f1fc2e50d0d61724fc9911f49c2dc8d86d32c2e454a8618643841cb91a6112344bd0f6204438b726c14e8383b4a946c8f1c615229c935ec47c225432c65544b90d1aa4bc8388f0cb1865044b89316c4093a11e25c8594120a56c1d94f23e15c8689d06e1c4429111321246988110e49c3982f47f26c498449865084b89f97225225d0722222c1fccb2aa2a496850c45a0e34cc32622864c450a462269785c85e996938a189fa16454b70618a91aa2048894319634c9716e1248f1c6ab89884784f0d624d1b1c6558838a710710b50c9690d2aa4c45b9270b722427e5ca3217a47ac625e9191f098a5e8d8858b91145585391f1368a858d0b13a2ac9791532c41c9e923524102989da38ca3))
(br 104
(k 7 25 0xab29e47c9785329a0b61fcb72ca0d311c4c43521653c9391328647c5587f15526ca90ba13a4286589223c23c42c9d1c40fe9391b14d4cc4a55b0a729a8397209fa0e49c8f90b67c1984787146cb592f1941443225389b1a65c91512e0b9274cb07a4c4a1a2208f2748d92f2865788388923623c1fc2d84915e25c949432dcbd10223611e44c23a662ba9888122a11e8f9432c243479)
(br 113
(k 1 0 0x0)
(br 78
(k 6 26 0x9b6446391330a594ae9724f422ca712e4543bace1044449905ca7e828cca5a3224156105c8a72664a4ad907382614ae84129211b1c4cb0eea8865246aa81189b2041c4538b947c27e5c8d61725e883a1a21a4448f)
(br 92
(k 7 27 0x1071960934fc6a90d0d61dc2d88d15e29c69913236196838a207114e34c89821234b715628c4789f90a2644b4839892ca1e4d08c720a2f4a888f2045445955b20a29c4c9710e216c76912112998b086aaaa6143697108a524ae9a1232644468a717a4d52311f13f42c8391325e46c5194326623c59523102888b88ed0fe1b46393d26642c949792225554d)
(k 8 28 0x6d15e26c6a85e8a21aa2bc8f8734cc29ca889b30c1164545e9430f24b4498af4c48f0fe0af0e64c93517a126479462ba18638ac217a8692906a9322aa9488f20e47c8a9331861e4224ed2a20f4288292042bc5e9331023284c90a099204544d51330f62c251c1fc08a166a88ca0a24c8a8c320e9881945e936264298ed20ea185384d8a28f84496e26629ca390727a4548f8ed2ae1fcb089b1c4a90a709a11b29c3553114641c8f84d0e6548814440a7534aea625c48c9472f2594148650a250c869612a23544084c9314149a8a8a5247c468bd10a55829c8f0712668d8a486a9964549e91f0cb3b48692926415665a225442888209f87126c5542b693a622868f88f92685865a2a23e5188fa762be999671b94bca7850ccb22a89844c93936454472a48686b07117a5b86191a0be4bd1b11e1dcc7))))))))
(br 163
(br 51
(br 113
(k 1 0 0x0)
(br 104
(k 7 22 0x8982c49b17a2345484f2162acb70d347c4191b0a696e4a52f036a46534b48be21a47d310259631244a8ab1264c4b988b25e52c3987f069a3e4d9690be4793f1132d229a5ea2a136454a593f0bd274858f60fe17c479631122540692c48f0da454699864bc9f8b941c55c6992715e26d5b)
(br 92
(k 7 26 0x2dc2dd1324a09086d1524495315e5b88f92a4bc4e94b2b616291850c9794d0ca52cadba21ec9296326d2709b24c2c4579631066a8ab91e1cc24624294912234409512c21141b96b2ae2bc48d250891d4bb93d11f2f6a68498f616e549a625e2348297710224c5898e11e31c4991f2528d89194d28264caa8499aa29a9391b2ae1ecb18af25e9f8ed07f1aa0da448991da2c5070b11070a4ab)
(k 8 34 0x4c8505292dc8d87b18e4d446889a161126a8868ee1124b8899564fc20d310b0932354a08ab11e24d1f0699322a55b1da11e224bd0d518e4e92a12a838c32422c405b9122f41da5207c9f94d2c24c87524247c2248d0ae49444c930931c43285e91e3b44b4a921623e48cd51861572dc4189318623c9792512e4fc8a93a13255811a578ab2644490d0c2274264851865a55b0a914b24a908ab2a23b438a0e02bd152652f2a2274858d520e15e4491f1e42bc918730994fc8f89f9074bc484aba4e16ea6854d3f1fc4fc4b52112e49d2507120e5589f8ca25e58c9d96f2be48454cca99305e2bc8592708e9f893a261dc1fd4b15b24c44d7323e6a8908c31aa2429791f0fe24c8f2c410b50c2dd132820f4908630ca56c498a922444c8f1861523c87b1566393612f11e48c1e5251aa10c3d91b2644b89d18e4fcad9210da22c838c31522ac81))))
(br 65
(br 99
(k 5 19 0x26c8f894952414348791025dc4989d1562c45dca694223e6a897a6216e26d3f09b56c3d8e3)
(br 85
(k 4 7 0x7311b0fe8a93129e4845bd07)
(br 105
(k 7 29 0x4846196909a23e4494e56cb092d27a08f30d292820c329cd128608926a54ca08690f2538a92525088b12a03f29c908d11422a49b12925c41d3110225e4982e51f2f42e5270f62ae858619da14e8a8ab85a4a723e5acb9073264b094106e454b792717f42c3d93129e07f22495102172254899a208f3449707f50cb7)
(br 141
(k 6 22 0xa718325c13c5b0c323c938bd92a27eab8b912162c4996308a94d57c4992927a49c4ba2648c2dc388d51492525844e88924624c5c90b24e2dd710b71a4c391912a1dd6f15729a5ed2f0c323ebf8588d116ea18e3)
(k 8 35 0x6a92f0b9a760ec2c294ac646422c1da3e2f69190b4fc21660c7f25e48c278a114e13f26a48c97a0e42c9722653c570a717d41cb48b72ee58c2792f2162c2919932d62faabaa60bd41ca0897041cb896325e464c5aa65cca096b3063443685f0ca25d3f22c9194f28644d2108f96e40826c3f92f2ee62c8c99d2c2534b490b2469fade12f29a4d44e97b4a4a995706896e3f9610f61025486509e2842052549c25e1323f96e284538d520e47d0d08d08392312e9f88d1422149b1cc718242246bd9413468f8a12e661caf96313f4bc47d8b21a2828982f57b50c47c7313f5bc50c83aae3f87b2e40991fcb71dc16293926131226af9731424b49292312a1ccbf9430a74bc7191e13f56c8988391e50ca991f21a38c399860978852465b43d93524eab92e23c308710f214e5896b10242ca18b72f654c2f89329e1cc2a51f1c62e45b)))))
(br 113
(k 1 0 0x0)
(br 106
(k 8 24 0xab87f12344c199212a241c2a4430d61f43b854894a625e88985b15e0fe4bd2329e4fcb112747c41c5b86b23624ca78af226398579a60732c43b86d22624cab14b15e53c4286111a34c4989d23e29c5591e14e2c43694f0e641c478ab0b634c4e89525247c4493214f48c8d92715650c9081996244d33025a46124478992665842d87b0da34c208931122f4790258588fe2549b2ae1dc2d86b15e46c898d311e25a858931324cc8101029092316e4d8a947c2f85b09e1361aca70b12bc20e53a362c23d90b1074fc1cca68d31022549fa6611e29cad8409124983f86d2acb90432161cc8984496e2c4c7)
(br 131
(k 7 24 0x5c4b12c245421a538fe5ec36a9647c9488507f0e65b842aa656c2f44b8b7a9a918478730f61369188555c2c5132860a189248c368732c24343b92e17c8f98608952c5b1130e62145b95605892e4783e94e67c548aa9165fc2d93f23e8d839847a365c85c8a69a22925e8a90f62144c894a421029684c9215944844bc4bd4d345350b91c4d3)
(k 8 19 0x1a61271fcaf0588b92652317b2144354b14d47c52c1fc589326189197a25a02b1fc8f22c1fc9717921aab891a421791024795124249ca191922a99853a7e2522641754d14d5ec135231560e2ab88997b21422a36afe266bb8b085e9a22c45c8ab12e5fc1d91e12e4a45489d2f65fc4092321657c36a8625229d2123e2ce2bd3f46c26cc7069a5e0fe8989191b47c2bc9b1234842e4c72d209b2c23e8d11726c4538853364fc98aae25e55d6f1674b4a7812e589a217a0d6ab9361ec6985b1561fc3b96113a3b48fa861724a43448a8fe24e4fcae8b926449d7b07f1120e4b787111f454b889925ab489397131c264538b8936588399131a65bc3e93116f50c3fa1618e4148c87d1328d817c7f18e25ca904c94e2e493838a461ac988b112e2d8318d325a48c5399f2a24c557534b7))))))
(br 146
(k 1 0 0x0)
(br 170
(br 58
(br 106
(k 8 33 0x15b42c8d9210a75bca49511634cc59d5f08b53c22c4f0b117c49d1f09b13a3e8ad9020432c5430891ac2864d8ee1162dd1302a51929c4595726412e5391e1cc6989304d9332364fd6714d47c2083fa8612e3b845a9e2144c9610a74c4368432421ec4e94623e468b88858a7a6250ca91711f4358548da286868590a748442c8112d2629385c4a72864854909694e4791b10b2428995e24647ca185f09e16c3988b13146c65d4f22634c47893292418369330894a48f88fa4214e8d85890d2424b56b119246b0846471292a697212e20c8d93314e53c899560a94a427e32a3e63817f4a4a6931292ab91b0ee54c4094b2425883fa3e2344c8d341c10b2623f87326c204449461dcb485b0da25222cc70832dc28d3308923c438850919292c49d08300d50b13a5496e4b8189192664c8204b924c08f17cb12ac1fc51851a1624c89854a662524c96121a1b44b8ab29ccb)
(br 101
(k 8 30 0x55a525ecb495b30252c5193318613249849a9a20a24c7111e4fc252409721724c53509b0c40dc5c9313b4718388ed4541c4a796514622c4e894a0a4d4a70d226a26a29a5ba62448b080c4991da4d428a62c884c8e31124284787f07f4cc9394f17215f4ccb088f4149190b27e2dc24c7d0b92045351510a688b089a8ab8931c64553127e54894a2663821656d3523629c409292a45c8850852248393f22a3b55112924610a02a4c84dadeab8b723242c8994315709e93841c7f57c2f8afa360fe2644291e14b13149c7f0de17c999430a31168d85191e388ab96514e28c71a7e24e46c4fcb910a2244c93329e38c5588f14f27e38c9495f14f6c41948f23251855c7f2665247190b2365c48ca62a684347f28638a38d3f07f49ca783f14f5ac4fd1b11523c490a30a311e448ab0712748990b31cb1)
(br 113
(k 1 0 0x0)
(br 131
(k 7 23 0xa6a7a47c9489d27e1744287f03f88d08984925cc791e2b64e94f1521cc1246755c5b84d88f1632529d8851632a6af89d28646ca311724628d4b11b29a8f89aa7e5889484798654c45490a3623446c9d24647c2c53f13534cd109aa9620c3451b1a628cab0b102f89726254c948732c4428b71a64fc9b2040d32dc3392d226484559521c44d8812864fc8aac208928c909312c248c4ec96a5221a388811522745593218628ced)
(k 8 28 0x25cb111f2be8688d13a214a688b9524fcb08c72660da1942bc8914d1dc828930711ec9988f1da5c8ab0d1044a524d896a7e6049895104da9a4fd3d11f5842da939626444ec9e94e2162324a51f59c23ea68c723c28693ad612350c53a6a5241c4a181c54d1fc63a261364e894913454768a5865d23226a193b11349c2e483091972bb9491230a25384da624fc29c9fa2a29e15689a9a216828899daab96e1a2057b12388448924cce288a838a464f44ed4d6c42c42a4af5cc2e95d14d52446499a6229ab08c490a2764cd1307147c4cc9d0a90e24c4b093222a48d0d1570b14cc57849344344a88a91b4a71332265582c51f48455c9395f21647c499851462acb08a929a2649fa860b647c2a4a30da2049191313f6cc42d711da54444d2121a2acb914d31d1b)))))
(br 91
(k 8 25 0x1049090d0ae132388449052e21b413231a52584a88a90f65c8389411a4458389312341b4538a20fe2f85c90d20e46c2b86d1aa31c909960b91052a4a726250c2f8c71961ec9191e0b634c9387b26232c2f8592163543688d292454a888b18e3584fc8915742c9710511a68853956172286518c71563544b93603f0be31c369121a44b8d11aa2e45488f1564086587313f26c46ca70a72144545b0838fe06a3794614d4fc4651b47c46c8d11b08528c3188107a29cb90730be4789f92e31cb10b111e19ca089b11b28ced)
(br 101
(k 8 28 0x25207728c378510be24cb120a3b4718d51021272624546a9570b23f88142c3681fd5f27e48c218570d63b47188aade2ae4e86d19c3d84e90e1623982593b2c617c4396f24e55c36a36162a78938b10e650c4e9152ac58ca79230a34fc358871da8380ce54a36618518b60448ae22a28c9d0ca3f86f2364141523f8d52361cc990ee27e2f88d9da1624094f1c64583e8b122a4fc4d88b1461bc9d8e331c0be8d86d1c653c3f91e13a152948e31da42c97)
(k 8 31 0x1192460fe27e4c50b2be6a8ed17d47c8a80b628c9194e4a49a96219cc58730da55c439432c625ca485f46c46c9313f1ec2625098638c47c4ba262ac26c508b109d3547198e08689329248c408d1454909430be2ac3d86d46c4c4c71723547191e091aae31ca31a223c768e31265bc2d8730be2ac14685ac622c89a9e14247c6a8a32163b4d30be96227657c8aa3625a4542f93621c454991aa47c15347cb12925c4689612de4b46a9215644ec9897125a56cb08d55340a728cb123614428c5d10e1ec46cd510250c4d8588de17c29d1f4a446ced0a7146558ab88d98626ca488d48c69a0e031d4347c509570fe17c3788b12e4483f8aea3e57c2885f262588572de1ac8587b12644c8a8ed1152ad27))))
(br 113
(k 1 0 0x0)
(br 118
(k 6 30 0x25e36898a428d8b7b0626c658930ae5ec5353d12f1944bd6d11b20428d610fe5a44c5152824b44fd0b29e524a184da4e2864e850d1b41c534a1a2634c4fcc3)
(br 133
(k 7 26 0x262b8a5224cc297b2ba2845b8fe444b091523267c56c6586f04d9312c4414b916e2742ba65afe2847f0cb10533e5c9469f89e85f54c4c5232e609e4fc5089d2a63445c86f0e624d4f09d22c28c9f8b92e657ca7088afe8982dd4f34c8d856c54ccb1fca894129e2745c94314246d6f)
(br 138
(k 7 21 0x4c4a315b0868fe9d97132c6189796e2aecf95329225e24d4d04b9964783faee146538c4abe2624a49193d27628ccba3615b21a65ade27a5251108f34c444144cb4fc4b4a98afad25cc28d592c25b44c5510bd4f4a4847a9a27e6183f9a627eb789e93f4442be9da3644d07)
(br 159
(k 6 21 0x2ca24cb59772de9395f1865fcac8b297d16d41c2f4b992d2229e95d30656461ab65049a8969054840fe838932fea99490c31aa252a1a622a65b4a715f4ec91919)
(br 148
(k 8 33 0x26253c0bd4d49e99b25a5d4a09232de5440fe588d125a5a4429511722644a97b0b2a69612766590d0f62842d24b4a88fe484a094d50c242b78de0b10f65a45c8ab0ce6598324d2709735428c3f94e196cf83fabe12e2a48f0b734c49cb7a362fa1968686d262274dc8b7aa661c969412e623c908a74bc5c4a186d0d50d55a4892a62b6bc844a4218e8683689723c91a260a19462644599f35e3f94d30656c0fe5885195216c4095110d2e44c5710e6124368328d3224339434bc194cb18d5bc2b650ccb99f2c232c6993129a5fca89464b83f9435a42c54f023c548a357cbd9614ec458cb29a66cc19531a656c3794f55c50d210d344c4c5231312865b8ad96f30c26c549212864e89e94346d07)
(k 6 17 0x16210d2c4a0844a9a938534b144453889a5a1b456c96a0e13556c88a62242699050af9134f493aa624e24e25c49d2f1aa1f4b114e5348c9730da4c447a7625e54ca48cb112232989830be2dea198520e8d923)))))))))))))))
(br 105
(br 106
(br 83
(br 100
(br 93
(k 7 16 0x21a26a4351b25216f53c544a3a9625aad88741c65d5310d09513e1d4438970c68da7623e4a496a8a1675dca7a16122548838b614a1ac4a8770ea2b620d0711623623e869070ea4b42a8fe23459859a8a2989190758c1dc5988b12e1f446d070ac4d533)
(br 148
(k 6 17 0xa9535073226041b4279350aab68470d65044b5711232bc48c8395b2764bc8d86b25c2a2549661722e841c9189724489a1a44411f2a4919350eea690721617531)
(k 8 29 0x2629789b10e17c3f8912be56492898a765a447c9d957098a664bc4d86b13917d670fe56d2328211e4b8b692d2e247c9792551c528a591124a50491a0e10223e36896a4609e519852e42cc369232bc0a90e28f8975c44ed3324a28e14699ac21652a42688b24a25c3f96315e55c99a622a683a9a2829a848ca68b31312a42a49514a1fd1f24a2bd5d09c91f25a9191914a25c9293112a44c5d013d4d282184518810712342689b2ba1225c97d0fe1751f0b92949a89715ea8841857a5a1ac3b89312222c3f85f17123c53c9712d57c528c68da2c24c4b29452a253c0e5115742bc4b88f1741b4488955b433e98afe2969aa160da23e0da5ca9a4d45c5131024449190b08fa621849aaba17483a361332bc8d857aba28242d3520e22c4a91f1f457c2452d2b2554a691b2766348c9610b34e50d)))
(br 93
(k 8 21 0x1122d264d0b04b0fe22cb48232eea588715e0a912a5ba4625c07ebf9662ee42d5f09196eb182a48fafe0dd5b11f17f2542953926a4848c92924a11f2445494929e4d49297b2d2a68a288d2643e92d4ec47c919670d61dc4388911a4b4b926628a0fe2343e9122442e846ada2d2ae91111f2ba5144897211a908c596743447ca913148d1b14723e2cc14a2a45f15e51c908b946c2b12305144b1fd4b13257c1254f12317c0be2e87d0ea21a5c89911a4b49105f28eb18a595221d07)
(br 74
(k 6 24 0x96a3e3692967c1528fa6252467d0713146c58d2330a25a40889052ae251d5115d17421454ada07a8681593e488b326626457897)
(br 85
(k 6 22 0x4288723624c2f8ae8fe4e44686b14b10a0ec3891114f4bcad86305e17c279632723a8b32e44587d26227c52897)
(br 89
(k 7 25 0x3a89a5493128228e44441841a0e11e8985f10e1024449a8970be4c50b12d6746d1475f455d390144a92aa8f94926a49485897a22152998310b9224b1844ca941c9188123410a2423aa8e42c999552625b4448a38da21ca0841a524c84a5510b0a2647c8353411320c2f92510a264889412620ea8f8daae811f4ec8f29656c20d0b15e17c58c6f09648c438972665489690a1e83a9651f41f49f081272868a5)
(br 62
(k 1 0 0x0)
(br 75
(k 1 0 0x0)
(br 152
(k 5 21 0x27627652ca38770d654c4197d47c979631452d267d070a946c2a50b1464e417c7f09e55c86929)
(br 79
(k 4 7 0x48a461120ad1f0be4a4b490d)
(k 8 26 0x3186f07a10c3884885523e96837a162da2881a89617c2520c248a9a366b6805126204189232fa2c651c4a5232825c41842d4b406d47d07544534534468a6aaa4897d594152aa83d2e212d41cbe86151c2a58d1235a425a3688f952a68ea5c855c489729c82a883842a9a5c8a68be4e44d141045a5a4452311c17c1225051f08e4949a83129224cbe93910223e2048d2e42048f2241b41b4a89223584288b06d244a50b90a39072e4a88812461ac449550aa9722f8a7ac63683685a25a3484b49197237844a160ea9c8968ca24c4383294aae84889c8408b72142d8630d6554378312424d4388908a3aba0d6369550564883694624c4380546d2241fca504d234b917429e489410aa86d1d49488d31625e8997f1529195e0da11e0ac911124e44848314a4c82964ec4194d47c1d8a090220ea898d0912249c8aa89e29e20c4396726a44c9d9510da534be969236464448c23124e4a593b33eb18a52e50d))))))))))
(br 92
(br 133
(k 7 19 0x2a206d25a8f94621c5786b15b2045284084a9611d4b9829e648daa897f0750deb384091a2a2a6896aaa11e4183089c90249d1f2cc4cc7109912d1841d4bd09620c5488d13511e2544c857ae21dc9114a8985284795e52c7f051a5a0f45796914a498a888d0b34b4bb08d08d2cd11)
(br 93
(k 7 24 0x282939212fe2469495112751c868ab126294b996712213c9d87f23657c07b5ec398ce21aa08b3a6606b0614349188d2947f222132908910672421bc931568f88f8ab1741563f90d2462444681347f26452ca92c65bc5988729e83847c969230ea4ec8d8831fca291124221ca78910de2a44c8af57417c498490fe24477)
(k 8 32 0x4d8558a31665542450d34a2a4a59230c21349c8598a92f451c8daa22468884290d29a60446d51222414752244bca3a5a20e64857c8928e53c504b307a164968c949c57a5223452820a29a4348926c9115b4cc26d7b03d16c1bcb88da0671ec6b15b5dc19c37a460ea3b83a8672cc3084892a1124c8bd94a1221224495628e20e4685f21a21a4195524e4cd211471225b8aa88511e13c24c6116e294258889661bc2c8279064b45e94614128c4882f90a1143998d1bf1dc3094710d2e293828c1f16e1dd9f30e0ea29a4891e31a37afe1225348391128a0f4c90868bd2f25fc1e41d5c733e1223789317a4a5072aa0929c8254731ec218cf8be2a25c56f08117a1ec6d0812241b4a526c4693308128c295772762724c84c89e13642852ca314a1ac4a89120e3083686112268c9997712a28c5291e09529451c612dc1b4ab1fd1f)))
(br 63
(k 7 41 0x5e42364c4a092310e529225d87511627c3b89b25e29a858aea260ee4088f98e1343688d05048696d47c388912ba1762e92a56c3487b05a4143188110e58caa93913e1dc4b8c70de22c859132521543687d2249985d97a24c0e68f92909e4e42a8851221d46489706a1b44687725e4cc8591326423e5291e28c254af044c912f4ab)
(br 89
(br 131
(k 5 21 0x25e50c3e90d1362349691111e4842ed232fe52c52833a3e25413cc929244c37881)
(k 8 28 0x1ed272865ec49d312ce13e2545d85110251c4e57b07a1f4ae851a1a4b44ccc947c2544948d25a435690512a2a2817c439762bc6b0a6a3e524b48410924645187d24a4b46492317b184750751b412e9397a13127ca38268a0a4e4648f89505b5b4ae826a5a0b6c682dae20e61d9452ec21ca093132428c830831d44093210d28c99a5e55c20c47c4c420d412f44f912584968a912d1444347502d325290ab87d0da3993308f1e44687515289832625a3a9024c8a91255444184f0408ea294468991444cc5f0bd23c1b4249121129884e5712625a4a888328e5841bab62a22d69885332e5dc969293162669399331e29eb78672ec2c2648abaa24c4cf9132e20eaa3ace28e2ed7f0c92724c41d4a91128f82688917a2943381712a2a6419468582a4bb0d64bcae88113e11e44a2214727650499943264a787710e24a5789f25217d21))
(k 8 32 0xad9524f90d2261065b92d10a3242a4244238498489564443a9521dc308a696e1363d98e1129c87d09b3241dd450911ac90a3e16e2a5770b75a44b92306484f98d25a4893110614519ca90d61251f2d25d84489b28c2a246cbb2b654c9291323e26c2a4670bb5bc47c791291bc9784a992484ab95509e838248bb0da11f2ac5d92f11a1dc25cb729248817c891e4908611465e84889397611c3e8870d62f44b8c70ee8581f4378c71462ac448bd47d3304f8bd29615c3a97747cb489724641c9987d0c22ac5b83d9073248f083a8648cab94b2de4ec938c728e4cc89819c9388d14d1ecbb13613e998850bb184368a309b2ac90a3e1f42792f11f17642c3089120e4985591e528224a908d2dc8108f13657849c9321614a26c2d8812422445188309e1b447a3e2243b91317a2bc99)))))
(br 104
(br 133
(k 8 25 0x11126653ca384b15e49c1725a4a9929494999665649684b5390f222c36859aaa1fc5913323e5496313327c2946706713e20ca30b32442e44695d11624c4f86d14224a3989115228c44492a52204c908f8c9445130c92543247d0af5bc27a8f95f2924cc2e5390e662cb79272ae51c4f8770fa20d1b044a723244587f0fa5bcb18912b644c8d97a12323c49c9a89aa462bc750fe4542e25c95333e49d1f25a08f4d49291525ab39591271228286705f07f16655c4483f2b2a993e2724089c83aa9a4b44f86d22a4c44a9274a41cc3788f20c25a8f8810d629a36894ad20fa578aba4a1fd1316723e44c4f88344414ea393903b27c9a94911e2bc4195746cb7)
(br 83
(br 100
(k 8 21 0x29a4c447ca325a48c8d08f25413e8d846c8f47cad95211e584ab95b26a46c3fa0e0ea2483f8469462e82765185d25a469232ae41c249354342a446922075322134bd89f2ca1744392a2049c90d45411e2a48f92a4e4868b30ba9485190d23e25e46ca924a22c3f879102244711310a30fe26d1f27a174b69072ba56c8a9294440750fe8f9332466142d92923c9693d13624c23c911465c80c28f94712616c4190723c9a95b29e48c4388b1222cca50308ea27a3894f0de14a3f87917226c408911662a4ad8a32bc44513)
(br 81
(k 4 13 0x46c4a51f11e21c912b224c5c8af2224549e8c3)
(br 87
(k 5 13 0x152b38a516621c46c810935cc2950512a56c2363aa261728892d)
(br 79
(k 5 16 0x4942440b6478812944684892a0ec2f8370a78765492103b1fcb726624a328ab)
(br 66
(k 8 22 0x50a52252534ad94f2aec488d8932de14ca795712941c9688d8a20fd4702354708e4e49aa9a4b48aae211a1e45093510e4549192925a254488a923c4a4690b317240859ab208f23ea388722a2057f0998792e51114f16659cad897a1a4442cd152b2246469352664f49dac610723694915152574468ada7a1729992d5542665c85ca6a5149d92925a82851d1b06b44c1fd6714748c8689ca3e1062d84192228e22505082922226a38832ae4f4b310d0511d51507514d4a45153d06d4444a4832b212296915554b7)
(k 7 24 0x28e234498872ca4795511611a488691021229492d2b2122828a115212c21a23e4594a4bc448a109d8a6a0a51d1f244b180c24892d29523030d1b51c96a6a564145290910da5496e06d122284548ea25a5284b2cc4a4a39771471868d94f25a56c8293d2764184e42a54707f58c96897ab2156a791513d4a4b744c030a8e5295925a1a440848a0a12225894aa24549e88d2dc4b8a92540832a4751161e4248652b64549985d0751c511))))))
(br 138
(k 8 29 0x534b796113e5548f2ca1945952507f2ac29a5b8e628d1f1060fe2a697a0e03aa9a494969072dd672945794510711e5485290214741cbe8a52d214a648af051c64a3e1f4988612d2529332c65247f041c512543696e20c5197a05591e2765187d2aa1ac254b70be8f86f055a8e338a292e27c324a90ee20c5792346c46c548c94a416e3aa4e24a1562a42f48388928d2f13e2cc4bd270e22bc91ab60832f407f2dd47294b28650f24b42dd6310e252434c30bd1642949f0af324224b312926c1d4b492d0f22bc4f95617b1d4a294927a574969528989791f0fe1ac0c351d1f23c3b96712e24a4d8af10227c999270fa2ac9308f83aa0e28c4d88f08524c8d8c32a511)
(br 147
(k 7 25 0x13b5543b8a122622c4a89b2b64c4518449220b92dcb324a4cc96888a722f40d65ba8e8f9351924bc5782dd1f2c22bcab89f1424bc2dd13121222a1844a366444a95b13d28c54cc92e229a1123693328e27caf92f23644c9e9215b417a4495516626c64a1a4b529)
(br 65
(k 6 17 0x22653c378c92aa58c9895b2a612f2dc549551661523784f1922e50714626c4789f0bd0ce174388a32b626c5c8c31921d4478fe21a9d92d)
(br 148
(k 8 19 0xb941c56c2850710a226598428ce1545493d05d1074340f4bd34a1545493d1d441d5512526c17428642a1a204d284e58d2f454a4607b2f49e89b25489046c2dd1320e494751472f4329124bc1228989b14623c24d25284414950429123f8da04a95264c92a9a5b4a593d2662bcc90954b428422c8914b12522456d392f42253d0b7222694a287b186285550285551d4388da17a328448b328e4f48507b1125184492a20e1365c9924b421453cc924c1563693d2fa5c45192d20a1a4909528f83f8534892dc9f)
(br 79
(k 4 8 0x23617c478b315644c578a9)
(br 177
(k 1 0 0x0)
(br 72
(k 5 20 0x3f84491303307a20a558be5b8a10ee2ccad84797212a4085c91a2a43589b1920672e4931468f935)
(k 8 32 0x7f2dc9c92f24a61ca585312526cc9931295470d256c1844789b2343c87324622c549071532cc8881169e92f10a26c8383fa4a0feb294a20ab890d2721e41fc8d1212a44f4811211392a51110d5147505154d2dca115b24a0ea8990d0e22e4968b22425a49c83a8508a2336b88c8b0a574a187d2b25bc8281e90727246c9996f19cad8fe16e5997a08d94a3f89b11e30c950928a692d2aa5449e9312724ccb481748f0fcad89530ca50c61e43e88d22225a458bd1022848399214d11e5c967116284ac85334264cc284b0de4c48386316e2aca7836a762cc888a90fa2344e4710c920e1dc8894f0da2dc598ab4944a92320a51820e26c4491b33e484b910530cb78449568887d12a2945795129e20e13925a529072b6514c315248482830d1b4f4b794f0ee2ac4b8a695ea385bd4d4d40649864e4a794a51430ca92f68f9350754442a4a12421925186327a2ac4b8af4bc93))))))))))
(br 100
(br 83
(br 81
(k 8 25 0x2522a488919534aa9252ba544a594526a59c25e4b92a18625e3aa3622a9d89791b4cc2445483698612cac861a0e2e49689b0750dc2183a8fe8f8919152bc47c969332624e448c970860ea8a8ba0931b4978af0862ae868ca08a9869793b25a5cc9983689547cad8b310e2bd3d06d2ce23c8fa1616625e9e8918b306e8a84f2b612f4550704792f27a54886a2a4b48392311124c4da3e1023f88a9331025788da6a2b68591a0bda0e23c438ea5a4a09352a25149899f24a52c9d88394527212a282279662e441d550930dd1f0b94f4ab8af0972524e5330a942d4f)
(br 71
(br 131
(k 6 17 0x13955c2f8389615eca924a11a2492914712a11a3c88730c1c4368ea11a4083886d26425ca114f226444a594d23e1bc5091b0be174439220b621ca51290c614ca09471470ec2e81f1264f42d8a52e447c7f)
(br 141
(k 8 26 0x45454a9a1422621b45453d23438846ae20da2689f59c2880ea1fd670d2284630e21443c8a91064b8578a948c19f1b42886b0f2b38ca036aca4c48a9392465789f29459ca88ba222c28899220c359c368a12f62a4c99532ae6148c93125e42c9489f24621c4890212551c2e89da7a27c4190b1f42a4528a1102614a895f216ae8244899152a41b4a52f64a41c47547c276b392323e868419670c632e30c6d056056b488722621a3c89195e24cb91130fe2a41d97310e07a2a5670fa1a4489530b61ac95)
(k 8 26 0xb327a47c2e4a52662345145356723e23e468b3a6657c9d82cc790afa6657a2606124498a1a226ab809e9d9861f4cd82f26652cb185f07e0cc1d85b1fc2cc9188314d0ec2e9850b61fc66c5f0c32944997205347c2d8b796658ca78a395ebf86185c96645498a5219b44ca99310c34ed3d0330d621a9e92e9782457142c262918b32e242ca78872264f43e85b15e2845746126a0ea5ca4a22c24644c2988b1261a42f82351f2ba9d89514d4f428a5e29a8a92910e42ca9017d0b59c52c6192932a57cc5a3e1523023aa260762a4ae951122144310af92f1d5350c345511)))
(k 8 23 0x8692325e464989150b946c2e52915e2a448d570a92f68983f90214746c7d0812549d82ba161760da548b910259c8693b1941f53311f08591b1f46512e1848a83694a08d1b4b90a94e42a41dc268da2948a8711d41345c89b0c42a5130899192aa4c54711125e1844c4a908d4e51f08d8ca8a819a1650447d2d5c42a45d92a22229a47d1b4a412a574278ca1fc1662955d11a5c86d41c2cc5ed1b2460752450722a09a9c8328c223e1b45d0f227c1b47f12a409321321074c44fa364b49e84aac25442e5112524d42b83d49446c2ec9525221a5049e9472361bc9692f2a62825c8970a38b92525d8c35c41bd570ba8384a96622c57826a2233e294a285d0ea254bd94112941c4f4469725444c52d21a3681bc3f8af27218499236434469024d449)))
(br 93
(k 8 32 0x4ca3e14a0e212a67c9495d284bd8872c615507276142418790a521417d5b0a52a22545088d1074d4b914b42c7f0de2a45789f12553c294264612a21cc5e88d1524c43787d15e27c5b13110a4a4b385727256ca78731412e48a90b2d648d5302f5072164ec939530ba53c388832844c8a910e1bc5789f2442e41323f95122a4f4a595326217c45a3e4a4b48971521f45789f0e68888da6613115207b46c5c98524a50a3ea285c87325224a0ec194a11222e4269412642b85ca2209e8396609ca3e14b47cc693927a4c48a94a46c2953510e838b308753ca286f27649c5789f43411a1ec5e90d0862cca10a14e49d850a1610a9381248512a1e45e90d17c47d330b610d2849108525c3789293e19c77)
(br 87
(k 7 29 0x939251321528883f8e24341fc6b2824cc9897302cd132642f42e89f11a928494b329e2f49895f14a2344b53923cae88992530a574a10a2a223e8358862e248c171110a417155d132a652cc396f24e28e5095b15c10a9288ca72bf8bf88f1025bc67059a722683b09691e38844d1117a5dcaf8be1fc2cc9687108e51a1624c8d943)
(br 133
(k 7 22 0x244b308f0990bd11a1f4968ea598712629281bd255fc25d1109922c49889abe17a6383a9460ea5484b53914231caf8955bc4f87f2360a30ce1ac888a52cc28ca118e0fa36859a6225428c7f0a346c28ca911611a1f46392627d1f)
(br 73
(k 7 28 0x41c25a5344d0978ea5044889e90a54cb481d54326a11ca794d009936868a11354f44aa520979363a8a352c1fca996951c10a9e8ca8381350721a8d97220e4b4a90a30a30be26a4e18e9884c8c310649c888da11e2a53306397b47c5c87309126c1d50d0a949c9a91a27c4b82e44d94147c2854729a2543c88d0da02892a8f9521369389126a21ca508f12526c9393328228c3b9290519528391113e8a87d)
(br 167
(k 1 0 0x0)
(br 79
(k 1 0 0x0)
(br 53
(k 6 24 0x27221420c0852463fa5e5292530c5ec4b0b962c998989165dc5099347c83873226050a4a5b51f12a2e4bb8830e64cc8997a46c4383f92e444444b3)
(br 138
(k 7 22 0x1660b24c8ea19425e59975254428c708f30c4699129a49411e3f8290ae49c3993910a164a503117a9882103a92a208b88a897a3085e92532226498a3617a294109330ee31cba94d27217a308855045344c8510b31344a95214618e54a2223e20c71)
(k 8 32 0x172284bd27a5442f92d14a0be264ae8650550b4a86ae88f31a1dc2f9392e496817cb92a223ca092d2048891b1064cc612621723684789e13911e5caee04f294999312221544098627654cbd850a36154ad91131c0c220c3b9071364444b5390a50da2f85298e1941b43288313224972c082949b2a219c83850861932204611071c48d93111b1b414a5c98e11ebb84b222b781846198508a1649b0b92945e9310ee1b47909b0331349690d14214c3188308a1043291b22248823c06e574408b92de509512625e85c94a514204868a631c378c32da29a389364448d86d0f430c5191a1f430c8d90725426c4943087b2844c91614614a18c8886f1322048d93908e56c1d92f2fa66cb786720e14a09c9b0470763d9722444a8450290c21443182d0a61148d86d12a2f88d1421f485))))))))))
(br 79
(k 1 0 0x0)
(br 92
(br 93
(k 8 26 0x468730618e22221fc8d04714223e46932839532660ea9393b21608d24242c9d9292668f9120fe91846a9e1065483396629e4382424c91a1fc2e96729e1942cd291221dc6f0830991428392a1324b49488d20e2542b8888ce434a887107f2ac548770468fe5084a86f0fe1ec8687e42857ca11522cc41d4f2229a80ea8fa221fc8692d15623e1223b87f1352ac8da0e1664a8be1322229295e0fe51c41d1f15e10a2f883ac653c46d530a3a0ead88da764cc5fca789da3e434358af25a9184389927a4948d9114a4a70a125a4a41cc9514e0f4a492126a435411270b8a9a17c5992d0ba29d1f1561fc50c8885d2365ccaf12515259caa91929251c9a92927a4b49d8ab28229c9cab62364aa0a04c8ce28283a3e08f8c212a2f96f41c3d82f89229c3588d0a60ce418852763f89192721c24a8fa6642c29c534c690547c1289ea4231a485070610f40c24847f2e22155d11f4351b1072cc29c8392153ca5)
(br 133
(br 72
(k 6 18 0x992bcb30a25042f8a12a22f4152a68a6a5a0f4a082ea0a13549c8d0a92f448c7f15e5b829c8d0fe88823cb309948c638870af444548835bc2225986d29e2f46b0a924c2a424c4d45d17aa691211247c5992a13947d1b)
(k 8 19 0x2a55512324a56c9996f25a44466c2c92d24e5bd392ce8983f8be2264b492853a8e5a55f106153554939672960eab882951b2ce5849294d0815c4a0a8e14d17a2a53918e59ca994728244d5b12328e33e2f94e8f81d4b727a4b49984194e24c9395f58c264bb8ab93928aa693309328c2945b8b20bd4e493b0a22622655cd096f28a164b758c24ea396328a6949994b126b4840a46a78a384799f1332159b0a691f2dc47836912548cd95e6141d446ade1024457106d0a2504888375b42668889a0da272288a91ec49c9286127a20c28846a724c83a94607320c4e4751465e855c814b4b305313928e1fcb72222fe919331393268985283f24621c388a916416ea795f55c4a83698e1665783a8a524641414d3928c09e5b88110e254888770fe57c6383a95e3d823e53aee48c639471472dcd996f15e8d820cb758c4b))
(br 147
(k 8 24 0x8d8de28c892222841f89513657c24c369214bc16e9794f1324884d8be0bd2a4948931022342cd112b62e26389b14218e528a3a4a14a388a68b314a26cad92d24aa984688124a4446386713636844489264294224751564f4368bd12a1bca30a5102234508bd434294889474851f09910a0f4b892d21a166518bd1420de5b8592bc17a9c9490be4bc929471269982dc892765dcb49232b631c558a321a164508a507e17c252a798928e2dca495d07ea197f2be26d63)
(br 143
(br 156
(k 8 29 0x534838a230ca397a0de31c4984d0aa1e483a82449250839128d9610e22844082246128c2243a8b6146428a6a66514434534c691b152498a697a31ca2a520ba5349908929a888bd90d14b514978bd0a15353d03aa0e28c63a5a19907b2a49311e30c4bcbd2aa284558b71664ec9192d14d4344c91a07511a23c419512a4ae85d0851224cc9d9a12042cca68812368682047514616c998512644454112929a2348c9412245294e20e12917a5349697341c3591323631c7b18624c26c918ce2ac9983a94e21a2944084d97a478528839021e4710c897a2448917b14e14a41ca292d09a29c4096ea085e85ea52534a0ab61025042685097a0ea6188925a5181e4a507b1465e88312232817c810f64b4a68892e22949990a1194bc5352d12d5742825e8911444bc592aa284204932644b4264511424682aab38ba144de99d35a2dcc68a1282544949711774f44494d4447f)
(br 83
(k 7 16 0x534184a6a5255452925097a0e418478f25040c440896ae25fc2e840a0a294851552368683a851d2f27a55438897a9a14492a525fc284b887110252852a821e46d10505b4915c4aa90d2a24cd4d1214948d06e52f5c4929330b34f511)
(br 163
(k 8 27 0x4f2ac8906e1ec618618ab1cc13ca112101f5a4368371072441f936126418448558e648c428ee03a98709925a1c4a08da19b41cbd18419c5e94128a4a4558a120a2043887a1324893610a9d8339432f62043d96924cbb835a3615d5349694524254cb4830a0e44c419772362ac8f10713c29a3a81da461ac419692264ec8d8e6126224ad9230d6d18ae9210891324188125a56c9185915d2f4a09863f84889914d41cb30ae94b2f60d65dca52463f83fa0e4b41b85754d25a41c3d83faee4180fe33aba6b4a69672e21344088d25a429931665b824c448911025c4a997b242514388ea1645348303994a54c3683d2821dc418ce14a2792d2b61ecc710708323c5b84793d242514c725a414a9)
(k 7 18 0x16912f5349688f16e4149d9411462cc4a8bd0a68de4a48891217a368ae9320c9a52a191b20a4ec9188c93d1424a54d1054cca2888a8210a1b49094a4b4444a694120a2228d84191223652888b021111d49688d204908b4891a22ae8fe14a2ba91893166b0aaa0a21ec4089320a46c518b312a308245291522f48291b24a2aa8889516629459))))
(br 44
(k 5 20 0x7f1d4908a388328a61c2ea862423c87323625a5483d13919c88a0e52c99a52244aa88d)
(br 148
(br 83
(k 8 28 0x17d29a0b72aa4e4b48792821c44d8ab10e48d4d20a264554419025f490a26222b6836a4a25e0ea5ba1a15e2f88992325e5cc9ca36047a5a5a4ba92506d4d4a098d184b68bdb66484b28604753225a4909572a24d4a0a1a838419210752449291310d4e4b4941132414289120898ea51c812225049d9352425a48d96729a0ea4d8a689a2b6aa94b4f408e548a12424d4368510ba3288390d2b65544192f09d99f2d2514aa95f20e9694744c41ca79551948292522246d71)
(k 7 18 0x75057a2688a9a0b751cbd1474944953b14d4bc24497a1a1224a85e9212aa4448690625e434b4a7a44847844d4d0e652c548a151c2f9231695c49c92f46c07a8894112a2644087f2421214bc9696714621a488b196736e1229783d29e5bca28b1a4261d4314746c9307f0a92449097a09314d51c9e8a394d25a9c848a263a91b1322f58d0bd15210a968868a1a72194b29252da644d297d17a51475166b8838865102184548791b507))
(k 8 29 0x9c825e9e93b29e2245995b20c4c91903b494595712aa4b444c852462bc518912662a40da2ba4943c871294468a2ae22bc144912664f4235490914b44988d952a390d0b7554a0a9a0750c25292d204125142244578ea0a24683a9524f49092d51c8688daaa28ea084bc14a8d90751c7524a50428e8989120cad90d624519234d42421751b25a56d05059a0e48c8da2229a1414bc6551141c4f53304d4ec2185f23246c0a2a6941222575230a91221442583d2e25044c88311a4481fc428811d4a525a4353929c44467)))))))
(br 93
(k 8 35 0xe606b20e8d85f24654c41d4521649c9093301cc99254b68170ba17c86a3e129066434a89850fa092918f658c2e96b2a64ec9990b24e5bc359160c38be2496f0ba4ec9986514c46c5711f0eca10aa2361cc8310e23625c20e3092307707307f154832322543d92747ca7817c2aa3e4a4492da50812a1d9232968f9432c649ca788b2642d84f2dc047c7b1fc2ea360fe23e2fa0e54ca10e61dc7908f9424a42861348d88947cb688b12e5b88710605f06e174c396f0d648d1f1cc4c92211b2249485f12e1cc9984128a3386f0732bc47c908a7a0e282378770be24a5781852554c48d3312949c2b8a521a42c244a12cc0ee254909432724548d9332b61ac9287947cab05f20e2aca9)
(br 118
(k 6 15 0x4bc13428ca94e42a5470d61fc26c17432a722bc4a94311f28c9914110649c528af0ba2aca684ca624482451f5c4122979391523a85f57122a4bca6877106294308a346c244548af1565c51313328e44c9387710e46ca1)
(br 133
(k 7 22 0xab851499a7220c2a9251251e4369661fc2047513910618e6142ae31c53052cd8492dc3d89c8c25bcad88711f2cc458204832642047d2844e4a908f27216e44ac6272166918892de2549893324e4a46395f15e112272509291028f8670752a41246b2b64880a11d53947ca30399272851b)
(br 89
(k 6 21 0x15312205096e1784f10e26c4c83291e948810b72ac23c7911f2a69e86f0914cc0ce4c95e0da102bd847a668a847c9920c4c49097f1732524c4b49215c4a884f0de4f4a495b15e45441a1a448a3)
(br 153
(k 4 9 0x918898ab47c938af1461f48a963)
(br 68
(k 8 27 0x12212709e4184e5070ab5349787b24e43490a2629641c9ca4a5097115e15e20c9509156c0da509321360ca838ce0910be9c8488e61ec23c4f13952cb786124e0f6549712b620c20c15d20c98a7248c198292a62542699f09552c2ac4aa4e1f49107f1b41b5251390832443787d092674b497116418e2f95224a5a5210ce5b822648cb783b286644b890726252ca9a5e2a62f92511a28e369212d2478830a394a1bca096f2b62544186121a1ec948ce49c9b13906d26c991471872843787f30d1f08d92547c4385b2c64c4ad90715e25c5586d1522dd15)
(k 7 30 0x10652c8d87d11a1e410816ea585baba4a8c3032494348592722ac13631c948811d4a19131255ec5340b2128752522348f27a184bb95b26224656cd99431162ac47a0e9c8cd87d67c23c57d1346c2948390626256d6f0190c24c94218e2781543092f2844194609285f2269c94230c558f22728aa3e16e48d6309b15e2dc5193919c7f0a32a49394f))))))))))))
(br 99
(br 106
(br 101
(k 8 26 0x54844d33075554554868bd0fa4b43aa4e21a4d53106120c4fc9889f25a24d5b2c482858a22151245170238710aa9987f09f2249f8750f666cbf97124a20c9d0890baa86938512da45cbc8b12ce23cb081f489554928c6a262a411244c8b97a2f92d093912554b0a9a4345348b81eaaa4353109113e4984f8b717a3da520a1922434ad91358cae92d22e2e246c9f9315444e86d14a9784e82f52724a5352911e44c244a521a4c53905892213624c24494a5a2264a97f09a5f4a90a90b4b68588ba04796245c4989b2447d0a90da5189694a0512449d04b4a913449c5548925a24c3b86b1b44e96d4e413646447a7224a46c9396e21c898a31625e85885f1261265289b2fd0b)
(br 95
(k 8 30 0x1cc348670ca2bc4794a2ac4f8550d629a5f4b68ab2aa19414a2e92226249c1ea1a1229682891e21a3380fa5d92a2bd1913527c5cc27d4311c13e46c8f86911e988aa266859620a51f42549f1065b42452d1c40772454310e1343088b0d62ac478831e41848d1360fa0ee1493a14a20c4d85293e2bc2889d2044c46306b1b41fc1c45293a2c44592512a2049303f893a1617c1994a27c3e8831263d82f8266938be47c3689b10b4e43987b2444e97a11f18d0b451c512941f8968930a24891125e4ec4cc730c60e621d1706d1229488310225257857852a8685850cbb27622c9484893e204418be12a27c2864a93b2ec458989061068c8938e642c318932c424c2450b26cc907308d94a51cc90961643395d2722445588311618c2a89b0c92342fa4954d3264ec4584b0ce20c3509517c2890b0930be16c3188b10626c558fe162408bd25227513)
(br 59
(k 7 23 0x14a24c0fe5fc29498a864b4399625d8448792ac1e86d0f62740724482b28c4b89b095204aa93903c9761ec4089725e20c3688d2261f4c909e1bc0c25289711247804894a29a3e42c3d86d1364a9671562743185d9461068996311e0f4278732aa4e4b7)
(br 82
(k 7 24 0x48a16478968a6a1624c558871021b44690d0b264424d612425c4aaa26058a8e898811225549890d23628c2ac9319c245512722ec2442c42452d2661847f07f1a44984a90e1ec3c88112d11e184712a214d2a4648da25a494908916345357d0b114d2ed0d06b2ac46a3e21a2eca889f9251475345493114626c5348693e5f51f266234479120bb2c4c69612421a4858810ce1c4478592aa1b42ecc91f42049d)
(br 77
(k 8 26 0x9715e5e8950418224bd54c2e6a3a9a27e968398c62a62589fa228f83dace09125a0fe4191110c5ea8628e978a186e0a6a3e524978bd1d44ba4e25a216245432a64ec9788f58c22448a262521068f93a548488af08312d252a19c111e4c4ca84b2c654ca48a994303547c4787342c979672265485791a262275114e405f244b492905625cbd0960f447c4591a19caa88f9061c442c952dc0f21552241b444aa627e88844a268f9521744890d0fa2345793e17a04d1d436952216579210a94bca304aa8e2743f95514d2bc3c95b13e35849c4501cc9c94324a8f97a0863889507144c4b90d0ba1223e9112240a48d1270f2b484493a55807324e368952fa59c3289d47c85811d271ec90898a22262199524989684e5431528592f13e23e498a327644cc9)
(k 8 32 0xbea182a4438b709609cd998b2761b47f13f27c5588d07f5bc4fd5b0c950c2397b54c2de5d8a98691025048884905d1845595b04915217a434929311844c4ab13f1744ec9fa861564691106e5d8338e60c243a3e1523686f13e27e2a4ab91b0de21c19d3b13e1b52920c13e2442eca905f1cc3c8ab13f174868a6112368c92769383f8b758c4e83787d15e49c930892365185cca19063252f0b0b1a99824e4889f0c22a4891022325e848aee2bc49c9d192898449311525bcad86f0da2743986b2be4cc438af12658c51a1604f8b71ad1f12717c7b0a914f2c48989f1310c91b51f13a4781628d83f9221e4408c915221ca796f50c4e92d25e59cad82b0e2234399272164cc97))))))
(br 100
(br 81
(k 7 23 0x1d424e1064687322a4e4368a94fc20c29a3e11a479c627c57846a5e11e8b82c4b90f22ec4895b24e5285289a23e2ec9504991ea782224a97605e4984f1622844b83a9c60ea3784a91e1b4319351dc284bd0a191e858ad92929a54c4693b1c622a5792f04897a42c4a8790979111d4a92b24b4468c347c49d0d12f45c9b)
(br 71
(br 92
(k 6 20 0x398868c257446ca113e4944d8af0f24e42f82947b47c5e8910da42c13346ca52722445f9412764b4ae94f5dc26d2914d61447d11)
(k 8 27 0x26630c0c28aa262bc9485f8a107a574a191f42c4cc5092e1e4126548284c313b2fcb1899a8622a9294a23ea78548c314245cdc9a70261f41f8811224ece58bd44c2a5291172bc2a44ec12a49a3e32632639a2652830a861520c8248ea104058c2942035a9a5286a30a3e9620454b153435a261f444c6d18658c2c5430ea57c4d84da522f43fb5e1862a44686b0f21b43087d17a50c45ca125d2f10b17b47c5f0a92663d820ca8a3e51c499352c650cab89b21698850c8996254c438910c21fc4984a8da4bc8f87b2d211a2e9150a12fc4d89f1862bd110b284a9265485d0ea0c3454489310f25888aa1a1314546b05890d4559109e4e423e8a97a24a3089f0912265783f89305b1841e4350a51421264a8da12a458298f60a63580a258906258872fc50c9998f2be6449c8a92164ba360b10fa294294c317f1fc2341f54d2a51b13628623454a225b4e3))
(k 8 36 0xbb0bb0a19768f90b1161843b8f64f40f653c39933126144939912da45471a2227c488832a49685f8da12a176548630ea22c7d09b1064b88898612a8b85f90212a2fcb115e12a1b42545d2840e65f8134a926c718771862043e8af1623383d82fc7b2552f0978a1216574358770da888af4e454ca193114225c8d93b25e42c4d8af0954f47188125a1f52508d93e11b1c63d9412a64cd270c24ec978af1024f41683d2164b4368a116245cb92b618738ca6a261c612638c1691722a0e23a87f1761c65889f08306138ca912e0f64a8a789b09e1fc5f86708e1644383d95e1b4508920f621c5d4449d91a2f42bc26aa190e4cc51cbd2624bc8a88fa1630c49817d1f1d4a5)))
(br 139
(k 7 27 0x12223c47c5c42f68f90b2665dd55176464a088f50c9d96909146c2251307556c2742a44e8611ec378a31025048299613a2ec5188118624c4685f25426cbd0cb11e9797207b196948bf14228c1ec658bd2222fc9d0fe05c9111ec6189550c178ab2b61fc9d8a12ec4790619608d1d4488a92ea1f450895224b10b12364b84785f19626c8fa6245429e28c2e87d1d44d8af0fe6744a9631432fc8a8b122623cba8a125e244a5)
(br 92
(br 133
(br 93
(k 3 7 0x8d2a45287513a3d8a3)
(br 79
(k 7 21 0x1392ce2c45288d04f4b428665a7e0f61ac9c92627226d1914357c1266591e51c51cb4a4a2a6226cb85f27e1ec998a149c4fc93a3e12d0528ea5ba262544987b0be4fc730a513a1b4bf1530bf1ec47c299260a64788d16e8d8468952c64cc9385483d92614c5f933226254a0a9a1023985f93a888a18a28a921c3d87328c1d41d49306b294a984b10e28c28c530be2345094723e44d5b)
(k 8 21 0x1534fccb49cb7896a662aab98612522269285f9851771d451854c590a30eaa18930f612ca0a7e1524483aa9a0ea969190a50a528a50ca389ea4a4b4b88ea24c4e83a8de224388bf44d391292664956703da9a51cd896123618492ad211b50c46c4e8b15544fc9ca321969689f8e6196b4858d8b49c1d42aaa6919224939471262fd13037a7e519220b3ac6a186d075057aaa51a4e146a4865aa6196928658a612c8c91328ead850cb70aa82c9269f9534445e88f12a286a391307549413f2dca18a90c61fc9b0b72745f91b09d24c928b111eb895b0a90da2f45291912a12c3c84728d1f)))
(br 137
(k 8 25 0x4a8a25896e4654d2822046586526626c549391260b157405327c929625b89309e0e6939332de29a47d391554b42c8479521621d4cb0f2528448b108923c8d0244b1196504bea9a12c2c9852c65e82421e9352a25a43885ba822c4b892f2944893a0ea24e4aa222824449a8bd10e64cbb93311f23c4886714d11a44852b0a32c408da13532c49c9a96e5c4a093b14a24e9285b90529a59c9d8832aaae9c60951632d2449610e2126479555344e91125a9495b)
(br 141
(br 113
(k 6 15 0x2da0c29294309a8b70fe4e83d22254465aba111274a904d53424e5b96323447c3189f11f2c217c269521c4508531430f43f97611a0f49a8bf222aa89a94911a284a5)
(k 8 30 0x488bf1524e4bb92f2222dc9393f08904ea22284c59ab37e9f9061264bc4797122220c408910fe0ea4484483c94a58929089254868948a51625e8528da65824d3f24e2fca690525e2947b02793308f2ba4ec5b94a4f454847a524e54324e1624193f51c2dc16e8887b1fc979691270fe9484684f96e4bc9d9291711d43685d2d266486836aba222908911021848920a27e112a684726630cbd09d1221ec950ee0fe2f42485d26630c4394211920c9794609521a1fc548f62349309f9221e44e86718624c5196227e5f83a8930c230c8f019d4310caa83384f9265cc7b10e23c535392660ee5194a8f820cbf21a59c28c7713a1ac0f6528548a3444b385f2524ed431420ee5883b8a307a2943787f2ce3a8294bf614bb82751114a2c45f88d1c4bb))
(br 71
(k 5 11 0x1122aa27c41ade2e61fd390615ec185250894445345f12f1063d933)
(br 153
(k 6 19 0x2753506b2942945920a2044a86d32c224bd1794945083ba3e4b45142989f272254bb11a0bb0fe504a9a3e59c2994512a1b4978cb17e58d110a31529f947)
(br 151
(k 5 17 0x4e42f45b8c32761ac40a5224c47cb1050ca9a5228c36ab66593f1412729e8c389d0fe528a1a8e2fc92911)
(br 143
(k 8 25 0x4e43894a24c418ee4942a8631524fc10e9d87327a54c9692526c1624955b142949450a52542548107b2f42c49108927c0a14a49d1b4828e31692fe574b898917a2a4ba84f84891a1365e85494a08c20c332e612258863146414718c35344a45296b16220aaa87b1c6398a180432254d50c3d84493f1d4d597b49c4e8a514338c49c7328a30d47147147252a1a4a03653ca18c32d628c4ec9d0ea57ca3851a521eca2a725b8a08a51262ec829251021442f8e30fe2b69d871adeb085494d27a13c5895d34a13e288a10f219427c952820ea0dd5308d2ec1710a45d8ea5185d98624e28c5d27205543717e2853f1552dcaf94150c9d03d0a32542ed45272228242469710f62742240dcb8a7e138c3282a187f1c511)
(k 7 23 0xdaa52624a0a86234829351621fc3b858a9a1ac1122a4b096b11a284b1b066ac5f24a24c4a5110b89620ea2542861fc2293d0c23a8771eca9a5217c4f4bd1434341ec590da6584e8ad8b12729e85f0fe5285888d1422bc5487314a4fc4ea8e07f58ca391138c0f6a19760da294bf))))))))
(br 93
(k 7 33 0x2dea994229a12929e142a090612e0686f0a14649fa4e1424c4ab292a188fa4a0c62489d0a994317ca91434e408947c9293f2851b1530cc27ea98e628c2e63994a12928251c9ca7e2983ba16146b396e1468a88fab61e49986707f14a3d8b1)
(br 156
(k 8 26 0x152089a525054d11f614494a52842a44d2ee52411252a2a1222a4af13120ca784fc9492742ca692f13b28644d1f27a59c828a18a191259c1a51b0532944b844a7a23e8586f10b58c4a55325e23e4788f88f91e4bc3794344ca113129a58ca992f226a784648f9225bcaf93f2628a96e0ee4f43486511a1e4928a12165f847d3f0a944cb194f1865dc9991b0912fc528832744ec185431521fc6196322a4bc1fcbf19c262a196d23629242d33106494a78f656c294a685c4a694126a858734fcab9052764bc55cb79532b242ca69832c64d48d8792ee204a1a26226b384651515f42d3329e286ad850d0b2269485e5152fe56c9895612260c8317910b4148ca4e1529e9961421062849d09d32ca3)
(br 81
(k 4 13 0x1624545d51f2324149126623c3c847a16494548a1)
(br 163
(k 8 21 0x44c2dc66cb791b2451513a22abb848a6611eb493f0912ba1f4a18a19132dc4bc7907322a185250752045748aa7e8f9311932363d81cd2507547c8d96f27e85812f5ec9f9368f9812ae58c50d1b1864ccb78ce08d1d4235150a61f4448550c642c339312c450c5351b32214297933050ae68994914a5dc4e8b122a19ca917716e58cbd9532de5843d969262a784541228a93515e26c85a264948f13a284bf04a4ab92f2164492511f08fa86448a68e65bcaf92f2c65089d2922528989da2a112112b493f15e2348c95f216414248a113a4a847d6926254cc492509e5854f2dc998b117e9395b)
(k 8 31 0x12e588bf01fc8f2928989d2e68a88a8b222a338488ea2264493f11349c9e88da6617e8595b04485f4a423c988218b195644894ab60e68584b92a4cc21a5f54d2ce57ca79452824d4ad94308958c535291274cc0fa47a161124a4a88a9a2aba8279271741bc45a7e5888c90b0810d43e9a53225485c42e933224a52444544493a122454a89790b24c43c8a515244c44c98881152c48651d4106106226859430ee4b89d0d622a559692442a4810f24f452ac265844ca52d24a48593127e49c3196d2b617c468830bf2c4548ab47c2742dc12a4492f534ad865a2a2fc4088d08923e559892c210d32c8f9430fe3a88f91e1122e8af0d61124e8978ab2e6464b68a0a4e514b09492164d4b195b17150c5786b13a17490a264893614d2164ec5f95b26648841a36508ad824e39943252434a792125e6588308327442c93a3e2ba8d886ab648841a2a3d925)))))))))
(br 93
(br 118
(br 94
(k 7 32 0x3aa4e5083b0ae2749e935266524619632de54c578d7156294a290b27617d4322a29c5144b85143f9331462e8af12a988c48974345284aa2a2c62545ba9a142ba85194e14215d1e43d96114a9889124e4a4991694f51b09914e9c84a86119c284488d72a44e4b304c92e17c599620ca29c9a852ca307745c9f94d14b10c418c6a760feb189914a5097128e4f44fd410a32c425cb304c92a3385f13b30c514a90a310630d151414e507)
(br 156
(k 6 22 0x4a48da0e58cbb96b2ca23650cb1a6a5548c851a4e0ca2449920a54c2ac53a7620e13a94ac22368584fd2710727e94a222e24454d26620e59941)
(br 88
(k 7 24 0x9a8938e3172274a293d12750d110a30b39872a24f51750cad8b909617c6197b282838a0a421c69f850511454a384a96e4ec8582486513a2149f90731a6c412450c914d48888689526a5089a97212e5184890d29435d3d0a1a6a26a9885f51428429531484262a5a2a12a28a8693114a71a3626225c908e313a504aa95b2922948a94729e49c59a66266214a68a322a4fc5c8bf16645d19)
(k 8 26 0x9f8a13225f4b490505548296d07a17d4344486a9a03d8ea8d90d29e524ada6a11b4d42899129e32828543514445411492822a44e8a129450d3d28e04ca9a3d9492829988bac227e4687189d20a9684888d1355c4a896113224c9f873186296b193d28e50488a0e2369d81d5072cc41c50c578f61c44e89311b67c4fc5797330e5bca5a9e38c1d4b31171cc5454709530ca9841c7f4ec4fd330435512aa19c9e9752de2225d42f98d26627c48ada50428c6515621a4c93b50d274a45349da3229a4cc59919039a36294a79112c610ca32824b50b))))
(br 106
(br 107
(br 88
(br 131
(k 7 18 0x46c28a3182aab6a194723e494a883e92d21a5044e84f2465b8a18a1ade58c889252f6af89a95b23ea58a68912225485f8e226a50c9694b14b494a49234841292f54323e4845352323652c254b72fa16950d2d123096a52a1ac62b6338ada1a0ca549510b793f2f62f44bb3e56c9a8a90964b4a597315124ca187351c7f)
(br 145
(k 7 23 0x2aa9a8c292d1661dc26894ace5ec57a86292998999434644d57714314359d1711b49c50ca3a1617e2bcb3ab615e09a17c41a7e0b85f846c912bc448de0fe51828d3f2321bc159272ca58c9995b28ea781dca3af60cc3890b33e1ac3986f26652c4947f47c27e8f94709a1842a8350861a42e9650488fa4352905a1223a8489521125189d2dc46c9a84baea2a4bb8a32325cca9899a7e1521fd1f16e23e8588fa4a44467)
(br 133
(k 7 21 0x1224b9270914c4b484b8ba2543285f09757c2d8af0af0732cd3304b8ba4b4d39430ca3f82e86216620c472f61265ecb48ae8ba5f83087910a5eca784913a3882647f13317a2f93504d53c3886f22426a4492929e464a2817076134389251062542d8af13a24c7d)
(k 8 32 0xb9a9a4d496824e5b97508652c94aa62a49a8633864b4d894913f56c9116b58c4b85b1662d64a49a8a4a9ab484494d63453459a8a12963451c989a9292575691060e25ec9697716e4c4a994f2ce64caf8832b65254126a5154314528e4d41fd5146414149d4348424e4fd4725252c1fd5b12e5152504c52716e57c9aaba2a49298312e5b4908b32a24a426a2227e4b49895d16e2a4909352924a43f886906494a314d17a2545ad350bd494a48a1a8e4a447ca325a9983f83f85130e4b48f96f044a869f90614c39844a661332254b0862bc144999560551dc9d09a92719c3f946445171430bd12e5543191920c4c47117e2bc5588524a19f4344aa9a28e4c886aba1124345f1211340fe5ea6609517c8c9430de10c288771563e84495222e1129f9462751b))))
(br 84
(k 8 25 0x12a26696a6206a838a28c24a4b088f93509994f28656caa93510623ea28a25f5310de49c8d02893314e4fcb298d0de4692d48cae88393328a4e8419314441943784f0e229c888860ca2fe5394308360c8891b24e9084194614d14913c1c85194e1463285388d255312f626690828b1a5b466453aba4a425441ca19064e829841a3e49c2f935252484ae89312a232a6aa20755cd112cc5542363f8a307f534918baa620febe8750b61752b648c7f59c2091a2144cc9d1332223895d2242424183087505e1bc8d24447c20d1720e20e4fc5f29623e1ccb292928e8d84c9610b21942d9670ea2dc16491041a62584a186f23457a46236999270a6aa211a9895d0725649a9290ca4644e907224bd)
(br 76
(k 8 24 0x6347c2ca5e941464ae88fa9a43447ca190d12e5248d13f2ce47d5b08d2863888ba3610d25a5a4a69312de58c299431562428d8b346446d3351c2bca392d244244b2ada175464d288531a5741047d21a5b48907f031ab61f4ae9212de534505330a26351f12eaf830a0e0fa286418b31125049d0a18fe0fa5190d13a9481ec3fa8e22c4a8a30a328e5c55b2662fa8b8519122fa28699a8213a4943a8920fe4345184913a4852905f2452709711a2144a85113327448c611662c2614ae85a185185810b291a9883c81b9661942889d0aa1244887d2f417a514610ea124b698d0fa1e44297b13a2685d4b4875086575312250b)
(br 83
(k 6 21 0x5111f1311fc610725e94515612a3a96d07a0c648ca7a1a1f49689d1462c617a275232161ac4196e12e1fc2197f0f64b441853116388448aa0fe4291908b855224a391f28a1129a9232324b4389252c24448d)
(k 8 27 0x418a31660792543e85196e134504b32328f88b09524c4b816c9991221c339560ec92823e5e88fa0e464ab17c2ac488b703f4fc458971c416e0b6389224cc3191910e13a8583b09a1e45185f15647c928b313c244858b72824b4928b0a4647ca68931bc0fc278770de49c2f87b2fc28c7f04ba864348b8b70de28608c0b8bf2361bc35a4622c48c7b06a10c4e9530a624caf0912724649684ea3e2fc378533025845b94d09148c4987f12e2bc598a321a0ec4a92523408c2f43316e19ca986b0761349287108614c3787310e1dc418690458af2541d84724a4644388311a1dc5f8712ac2dc5512617a598469469882443eaba2a2518b74440e2919432665448f8871264c4318ab04193a48c498bf0be1fd0712e28d21)))))
(br 95
(br 100
(k 8 32 0x10a0fe48c9988d24a5357907a464a08bca6210aa88389722cd351320c21882a8611641223082216c10aa89ad1320c2b09410820c428859a225d43c89a1141e4268912a229c9514d2f209a888915b4222bc9592aa4e4928630aa4641e9990821c4be98d2e20e22c951131234164610950c42289226a234988b31321142c8955140a51fc919431165141850b5745784a8c61143888d12327c9984d0b22bab68ba2ba244859712324d44c89509450c598590622e4859512e24d5290418fa10a4a84a83987d1225289f0aa18d5d06a63416cb312924c2549989a166b68599232360fa4a84d2fa0fc1f50b15d114498268c64a4b68be27e1884447d08a8396209110a9a8412f20b16249507258447ca0b4218d0e2308790625b4a289520e104590b496219cb0820b42ae82c4954c44d4a1a52968948a3a4624eb094117f4c4634bca5a2868b83fa321228d850c7f141464938a747d0d)
(br 92
(k 8 26 0x10a14a9087908f93328e42c469610e2282a488fa324e49a830a362692553441d1107b24412a4d4a49795348892107a24523026ae222e9087931214e888b88225b4a0825122be82424444d6342d161050d712c242c3c8c224446b1a48cc49410aa9684b4912222e88f92d28e0ba9296314546c245231512ca47cc695549c4c94d242ae813ca513220c5c51f0aa1e45589f1262441fc488a216d11c8f96341c174352c42820fe9693541ca78c1a4e1323d896a3218c286a89492fa554c08632722c48c8cf9351fcbd94f2820f68fa9a28e4649da462464d4bca2e8683085d14313e24ca894d434214539711323282550d20a1949112d1c44b4a892315e29caf87a25a9f91b21649529)
(br 88
(br 131
(k 6 22 0x1f4869430964441a8fe5b43c84a8e62cc4349a9562b64ec8b23e292534b6a8a27c214a50a189529227d5f26a22c8896d1c44344910d5442429a95b143242a88952741f4869512222222087313e57c0b89d0524b491)
(k 8 25 0x1f457543038a361ac46d6706a4643f94d29e05cad8b3b0a29a33a4614551c4d0948a28682544e89102e9191b5cca884ea6624c50c46c5057d2be246a195d09fa365f457a163e89fada24626891a9e27ea895b09314750cb69550e668c35888a4610448d7b14316c9093349c2fe938630b65450d17c64c286d38911434952322e9691f0a08fe27c2153313a4d45ac8db322820c24a86b13a48d4311f13a2548314d42c27c2306913c1744f8ca2364b44e8292662bcad88513e0fc0d4418af13a0fc3589f1749108c88a4994a2f647cb689509f222d38733264d41329097b5fcad8a1a8a29299826a2e12a1f850c6320c27c3993323220c6711112150ca2a4609228a418850721945293342cb3))
(br 76
(k 8 23 0x14720ac688b58414549234a68a6a8212a428550cf91a48890aba28620c5389511f5048b92343424426ada0c28582514d18d154468e20ca254a591728241c538868fa9485294307218c504b314156ca289191a0e2858a707124448c504388b2b684892141c9d030a4e09a164a495523e19c7f24248ca293303893ab686d47142c20e4692209a86a5a07114eb09331666042487d08511a29cb49332ea49496a420e22348693f2361f5832da21a4fc99a822821fca28aa09a12856c918c247c8591b2661c43e94a8c89d94d0af107594a18912c61a44985f06a3422a8a51074346104a2caae81110b4a531)
(k 7 29 0x3597325208f8776749d22e528510de1751c413c13c8310e2ce3b89f0de22c3c82c84e1449d0ca0ee938456341c4cea4614a1450b12d1ec1055d10b17c0f63884187b10eae92a0ca0c2969290a56347f13507b254b29510de25a1e89f2521c53102c88d88d1c43094f23e42c9887f2ea0baae893a5a52afa1112749695123e4e48593324e48c3dada03c96b234a55344a4558fa050d5d544a088525a24c53923294208590fa1bc46a1a2461c455)))))
(br 89
(br 143
(br 144
(k 7 25 0x1a908317251c4987713e4fc8d0beaea428548a71261e8948be5040c69d842a828685494a0e62e25caa20ee29c6915326652ca888d1e42325c9621064357f0a957414e8c8fa1524e88691949c11a93a4a09950ca891932229cbd)
(br 81
(k 7 30 0x8d5844489685d4a924e468730ee20d3110a2945c896962be82d07204c90eb88a90ac4659712d1142c585131254ae8328b114a2144a8611f42a479046b4e1f4968b912a07c7b04cc859272357d2ba255110b12744cc9c846ae25849f8552ba2748c94d5b42348c855434194469052f65b4a187b0ee1d44a8830f2274b09512f41345c45387318c419312b617a1f51922251541)
(k 8 28 0x14e5b42d9112a25041dc3395d0dc4ed070f62765b54b09d5cc52d970a78f62a23382c45f20a4a43194b0f6274279610c2444a893b0e62324f88d07b29c4343f16c2a44696b24e098435192fe41c3d8a715227cb08bd0944648887d21d7b0a0a1a2f44e8b115549cb995b2464449889213e2a2445450aa27418c8906f24e5889d9521945e84fa82a18c29432da44416489172294a88468632542f8318ce0b22a88c9620f612a0fc3393b0be25a2690e24ca91511625e8ad88d2864653907b0a95444697b29d330a5b260e6588a91922e4dd9472ee50c50d4f0254fd0b)))
(br 133
(k 7 22 0x11951d3302514d1245e92d14a1849897f1465b45898b4fc1b9252965eccf927027e4188ba6abe87924a2545c91a264574512521122a49d1115b44c54d1310fc5e8a689387d2325444189d28c1e97b28e5a45e83f2c409aa28be131584a697b0a25b466d110be1f41ecbd1622c2a183da8e99a9e0924c44c52306f5d41352d2d645c185250bd27e2aae38731465dcd4a66099172a79510dc28cc996b63c4c57f03eade0de9f82317a254bf9252c567)
(br 131
(k 5 13 0x14501e9414d45487315121d3f12951c18c548ce1dc51c4fd4b2342da4693e26a27d23)
(br 139
(k 7 23 0xd3a4e2687328c1d8a933e20c5388c95e5bc505450a28c3ad6ad8672de5a4a08af24650d3516f59c4fc134548a32a20de24ebe91a434588a512aad8894c428c9f87b14f4c4939414b42e43c88917a2743596712e19c5789aade2a529044a865bc5b0548a70a8b1ab38c90ce65caf08e9982394f14e4a49688348450c274ad95232e58ccfa665bcba853c5789a5949495153428d0d15129a8c89a97a1f93b)
(br 84
(k 7 23 0x46a9e999771060ccae83d93a51c2bd7f06f15ead8be95b5bcd48b98ce28625a4c4a325251cbd86505f1ecb7851afe0a9b1267c4988910e379052f651cb78af5f4128a786e2a216c88b1a2869095d13a19d271312f62c5670a689d4fd3b)
(br 157
(k 5 16 0xa08bf8aa5196714e6bcbd94f2de2b64694505f4cc4cc4f1190fc50c631271214cd3f)
(k 8 24 0x5794f0bd29ecf93f242435192ee2b69a81dd4f4a426294afe2ceb78ad886a9e23429e4349889f4a41950c46490a8e0a20ea1444e84e8de4685f13229e9882247b0be3083d89d48451c998309211721a48d26a26217cc9112328a389995b05e54c3792323456c5f2da4b51913313356cbd1110be53d4104e85b1349f95d09f434968bd2c45b43284a97a4b49989d4a448c0f63a92556c43858a520f62490528e29e2f9410b60ea16cc696f10d2e421d7b1314fc17c6124aa18a88998b62e45115428c3a87328251c158331331eca886b1260ea3b8570991729083d8be25251c5e93316cb7828c8d26a4149482f2425744850d14c464ad830a66252a887d17a274af0989324a46489517a274448a79625044c51112428c249512222141b8ce1c84c89191115e4155b28215e17d2914f252908649115444cc3991206f5445b18d27)))))))
(br 83
(br 131
(k 7 23 0x2e60aea62a892925a494a2a765ecb798b12d56c4c54f15117a2f85555114c0b925a3f85b28264c4392120d0d0b195b5bc4854f10d5ecc78278469189f041a3656c2749f88328e5b8fa1291fc918d617b28a0dcc596d09653c438a2a22504a8afa48456c5f0568f89d8cb94512261c0882b2921f42fae651cc58b921a56c48d6f4d418ca89212e608c3e93128e21c2195f27e47d4b)
(br 143
(k 8 30 0x1120aa5e8889520c41125a24686851866112a79216c4358a50b717c4cc9088c8a916e1c42f83e42c0184cd7346c5282fa4612307c11c7f0a32dc2d8ad91a03ec38a2a161bc4faee0662746b1ec146ad94507646c9f9930d62949085f10c2a468d0b0fec5899aa609f89a2f49989c8f653c888710ee174318c917cd889692228c54d6f1534344694b14c41828c9191b27654c2796f2f2544ae8774c462c7f10613220cb090e0623e85e8ae9524cc9289f28e634aa97b2242482690a1523884492228a4e8ae94a23226496a1a2665445e89d50427e54cb69710e24144895d0be54a221334ecb984317a414548298be45c318a328249488a4213f484234a907a504ae890a1a5c85186301b0ea52cbd945152a99333257d)
(br 65
(k 5 19 0x26a28c7f45d5b2a6292858858de1f49483710b13c4fc530d60de5b89fae651caf91b)
(br 33
(k 6 23 0x5a56f29611c3e87b33e61cbd95553c56d3f0be2469d85148897924a1f4aa92d2425ecc993b53c57b2e262a995f16e27617da30d651c2991b)
(k 8 32 0x3f48c4c50b27615206906a988b18a313a2a4468532445c89fb0611c1189f90e4cd172be51c5783f853144a989194a27c2fab61f448c2996e27642c919472fe17caf87f68c45ca9b1603f0891461bc4f03f17c578470fe91ae61ac2629186f0af21c8683730e67c2f81980d4af21a9193f13128c56c6f53c192d38b71f448d4714f27c29e998d6216c58aa8a629eaf8f646c1334c4a5a36236bf98f1314fc57c4349da364fc969252c25194729e0fe4fd0b099a164ec33098a361b88d84611b1ec4883311b4c4af08926242c11a998912ba5349692929e9f82b14c0a6434b7912a983f829a6645ca51352764a43e93f2160fa9986b2b62f84695d0f662c9493e0b4a62ad90b1462dcdd97303b4fcb28ad93534653ca69933025856f16f2c26049faf62c2a38199311465bc9aa6616e3581ad310468da460bd4cc9c95d13a4b4a889cab629e4c5291514342993550567)))))
(br 153
(k 5 14 0x9523422e4aa5a0be988528fa12a4c48913a2f445cb108d444a092105f282aa939)
(br 74
(br 87
(k 1 0 0x0)
(br 131
(k 8 21 0xfe15119728e98a7644451d4312e21c8309d84353b20c9682b0f228ea18fe56c338a610d58c9a9253461f420d431dc58c11c7324cc7824a9e106358948b38a8a1a494aea7624a434b694129e59d471524b453c9f931236504b595150c2ce9f8a956c888be2b61634a4a291128252cad8a9262bf86b28663d230a18398a6444918b714326a2dc8891727e25cad95120c164a91fc4394f5bc4b49884195129a2743b8ab4ec4ecb708321cb5891a962e6498a28869222351b0b08c21c42a4910a62a2588b8a222dca0a868f82d97b08f922a1891ac62dc9f)
(br 173
(k 7 32 0x9131a57c14a464830d64b4c682c53f17c2c4990561c49388d17218c14ca936227e51c931534c4c989f82faa61dca1a8a2ac4e96b0910d2294a30499521244884994a0cc4e83f8c653c4c44894620c7b11931a1263f93111a64ca286b27c50ca78bdaee9189894f096a583d82f88350ca996b21d1f1235a445c97)
(k 8 28 0xa29472d64b42e8a3276af91710e5bcbd849d4125a27650c4a49108d0f61cca509128c10d54d9f2cea08a3a5aa68ae9750f651c1fc5f14128d310a693146c93b620791562dc288a6274cf9112824c42c4a092d11a4444888720cd896b1531cc6b18d153146cf9b730e19d9305f29a1ec92a8a25a276a0af608d2c2a29110aea76b78a31674b466ca3a8628a39a4628628aa9851b2648d4b47c24628cc69432962a6a29472f68f96353c1fc17d5f25c30a8d9472d621ca797b17b45d69085aba4140fa53420cbd25a12ca792728618cb131a1ec17c9695d2a421cc6896843aba2f88d2944e85ec8328a6eca789d10e39841b6209a2141fd410e24443e88d13a5bc4492610528e24c9d8a646c9f030a8a5043b47c13a248610feb48276528fe5a4a294911615ca7b160462949703da82518de8aea3e0c2968a90220acb789f3961cc8b8932c6234519b124e9882dd7359d3f))))
(br 131
(k 7 19 0x46a4628e4852d222152514228968b22868894112d4851f1214944b4a394d4d4242a38a39562e8bd9691320994b47f242948489292425049aaa20a94ec2e9172da54451d3524a48c2f92946c0a6488372de13c468b114a0915bcc68a50aa4b48f8b7a861d44689f1563f847d3b2d2234498a3a6a2484a5432765044f93223e27d4f17328248c9691b4850d13507f50c968990c607f5450d1212a55d)
(k 8 25 0x46a9e1fca892127e5741f9290be0f48692d12948c45d8514116254422428d0d24a51c9c9932e607467c8307b4b45cc5f5341e8558ba21a52d230bd94a286919111644448d0a8a1a28c5588d24446c1352351457420cae8a52f2968910832c45184511a9f85344d2ba0fe389230832445195207f25a528ab32651448863152464b994b11a90a3e24624620c2828697114324499152048af62f87f05654c5896f24c286868921225594b1190ca08c2382f13e19c4c879033929276244418ee5c4b9899296448590fe0641a9231525184c89f15225a5184d4fc28ca087b092234a547cb4ab610d46c53))))))))
(br 100
(br 131
(br 134
(k 7 20 0x1229c84b51f12912c294870872cc21c3f17764c62c4e57728e5b4bf17759c5bc94ac630c18c4394126225cb18be2f6c78b789912ea78a7946a18948a599f28224cbcab651c5999318616c48ca5a9e28d350910e256c5193126a47ca5a7626a48c5389a93951c8aa3627651c8f85b33e48c9f)
(br 141
(k 7 17 0x2860ce05d4a4a88fe0928a851d694f4950b9046aa23f923252b88b89692a2be83eb0a13d07b544918feae82693d0a751d3514723e4d44989a91a2142351513545c9187d2524884554d05391a4893d2a447cb189927e5e8b98830a147c3387307611c2f48f8fe294429430528fe5c8388910e645cb394b27e15c4b84107f2849507f14c14c5c93e48ca3)
(k 8 29 0xad84ecada6a9689aafa1520e8bd8560fab1853c9150c12d56c910d450c428762faaf84a8321521f838a7a2be4c8428ca0e62984887313e3d83e8ce166248b994d126cf8504575b429ca314312207f26aad8532865083f932152918c29665bc1fc672f42541fc731261dc988970922845e85e9220e212219cb110e27c2d8fa16d48ca70f4162a18a19462f44899f1430e621c4c89f30a5f8a117458d510b10852222c42884b0f621c4f87306624c508fe0ea2845889318c2282a816231a862e82caa267c598a10552342358d0f24a82945089f2343d95d2824a5350a50ba214588a71425442482491a3884682e92d28ea196325230c389354f407f44449a3e4d45281fd711c41ed5105b29c234b31625044d09510e21411c50c3992309c7f13e23e1863894a5184987110e0a64f8a50919431fc50887166428a70f4046ad95103fa8627c2289691a24c5187147c948a1244b9)))
(br 136
(br 148
(k 7 21 0x1721bcc68a914210a1311ec8d86b1f457d8d05f172255431435442a46707d26412a1185a2164f48b9252462e41c45d07b19c2787a5f8b885d1dc6147503d92a28cc689f0ea29a5c8a947c53446c7d24653891ada0a727a418772e24b9150570921acb3)
(k 8 24 0x4b83d94e2bc9a8b11520f447ca103d83da4e8f89382398d27a0c62ea3e27c5788307b1fd430751c42cd0b0b30b30bd89150d3f2be5c51f11f4944fd2313f42c388be29c29e59a6a5c82640c5710f224c4f8af0fe5c9310b325446ca712e4545491a27a0eca18fa29a1232e45d28a2a43f8af0b915e1fc8d07a1f4570b913f48c8b9270ce398092a199110629c2352326611a2e6c58e62be4cca8a2e8d94f2b62ba24449c3d92a6148584a83f1328d8712e24d42645122e5c829c1ec952e41ec5703b14427d1524a2369e96f0fa1523989a2ccbf08b12249c5195b2c61c71751b2aa4e49883fa8a4d45488a8cd92a9e84f8bf92a1e4538a321c28d9d13d6342557113527abe84287f14e0fe518c88de142b78438ba2aa3989f23410a5c8a110656c3c8a717e5bd5d09114d47cba99f1335a49e9452d6a781ec5d48ce3))
(br 141
(br 72
(k 7 16 0xa8a8642c5d31a14629c9c89a23e4c88f88323447c7114d185574c684d2460fa3889317c2650d0e610d144234a92de4c4a19c61422c4378a709e2bc4f96f22e0f42888d1c65c82644f91a0a4ae83d8851341e88692a2844a53117f03627ca18931311cc998fa216234a70a509f2144348d14e42c5d14d1321fc3483d0ba254712fc50cbd)
(br 88
(k 5 16 0x510be28c1ea3e10c2464286a25c47ce31331345144a8fa4c42fca104609a2790d)
(br 40
(k 7 21 0xbf0830be2942c8650ea2147f26a0f68c8c286550c1fd510539322684c8ce132214710852a41d4b911508a9322847f26a54447c3f8691063d8b913e2a4950951422a4e30af89559ca387d13d42c9489ea6a46447cb928638d330bd12a10629c398530aa1ac4c88fa1a5085eaa228e4a4a68ba2bc534988792e2434b085522a5444197e0a72f4a910d19c254b907b38d45)
(br 113
(k 5 12 0x13e4c45391a28449d0d07150c294bf0790714349513107b1c45087a2625482e45f8951ec4d)
(br 152
(k 7 17 0xf629c27a574468924ec9a97e0f4868bd5a42fca909fae65182545389228c370a70f61325f87d05190629c1e8552540ec4a89f07a15c2787b25c7f09514a0925382d14d14eae83b0494545ccbf0654cd1f15d14e5348b8bd21a24a624a686b22e50c4190d2841f47926a48d45)
(k 8 22 0x868a99232f4a715214e2f85f90649c20c8502297e1352ba3d89197a4349e94e1522645f07b1742948305f1542465f90a0fe4b94217a14a4359f23210cb592312e18892842b0a5842697150c494418ce0fe1344693507f5c414e999712321fc42915135234bf12550c22a8fa1a38847ca721a4f4c7853afe23e26a48c9294249c239434fc4f85310a2948a9460791ec4690d01cc850d25f817c7b1fc3a89f0aa509150495c45189709720c950a505f09e34642c438f64a51f13e2bc2943d94e14e99853a461421321ed3d2e2132868412fc50ca32e409a234bf07b284234a70ba614be95d14614e3a85fa2a0f64a829c7b2f4254574b902e8f613ca10a32f49982d30a2a41d91547d51))))))
(br 146
(k 8 26 0x514528e309f0ca308af0e312a3f83f86225c8a87183f9432165893509a254a30e324ec8820d274c442ca717a1f42e49907190629c3e8bd216208185451065c49a94327e49c4a8e31ec12a7194512e1ec2e56125a2f42086b14e1f5330719622a65c9610a31045e87d13129c4c4b893f1ed230b8a165b49d9350fa21442cb11064fc2087f2be49c358e60c228a5897e0be2461469d9852164d4b90fa0b33128594d085a7ab693b232216a18972622c545284534a285ca164d45e93114ea886151f2464c4cc9712a21312641e8a1a465e93326a9481751f099234998b130a4d438cb6a462fc1ec9508527a328b094222a1e89aa1610ac884d2a24c43982ea521f471)
(br 62
(k 1 0 0x0)
(br 95
(k 4 8 0xa5122584988a90a951499929)
(k 8 25 0x5e838c9d95149d1f13b18947c71a7a21ab9886a3257c1c68f8954b45753f08fa82998a598627e4b88ba6227e9a83791f5144ec5c96d2a61c4b993f162254bb8a126259ca78c30fe25c1fd270ae9184345c81a57c9f9670b90b45095110a2e62e84fa6230d2912311a2f45751f0fe2944ba1614313f28caf84d20c5742845c4508a7294a694b4342956f47c49c2696613221a528f210d49c21a8f8fe4548c935246194bd0bd2a41c44eca323423e529c60309461155d2aa464b69290e26149a93d1522347190a246504af94f0ae23e27c3f8672a65ad4717211a2e850a5217a2f8919292142f45127a25c8a891a624d471a8a0c214e948a10e24b45ca1608d21a28c8aae224c229850a72a42f2b8a5a4d4a095125208d2645d0b942c25c3b9420ea7185994a1325e8938e32462b92216329c5c8710ba2148a85727a49c50d291c699a720e349c8a9672e611a9187f0d61c473)))))))
(br 94
(br 131
(br 85
(k 6 30 0x11a5087720cbf91722a4f53b2da524909250ba60cc984910e14ca796f0f2224a08b12b652c19cd708fa864a847c8d8630f252c4e84312250c4a94f284a3)
(br 143
(k 7 17 0xaf8a103f91a5189492a252418b10991944842844688728c5b8910be5484e850a465ac48cb723620c6193f1ec2442491229628a91a1a10e48d970a319c4344e91b5b4142ad9a30994a45046513a21c3384a962146b68a91224854304c8871162854509927450c491291ec48cb716f30c63ca3a36296869ae12210ea183f0ce4ecb3)
(k 8 25 0x28418cd71521ae5b91524a2522d89489ea869083d9352cc2425494b1662dca705491b0651522749929c598234b35b49282853f4d45f43b08e14a2981b8d626a2e88b0ee1423d8449232dc4548d9292420ae5083b135494588a935c20c5982519c4f0a28b7284a09610b64c42864d4198ae18c0f85313f56c4c95f244a58a08912c2594a3a4249450d2317c2b657c2363e85528c3b9212de45ca108e2246b85b8ad8be1dca3a461ac2985b8508a346c830cf9321d89f95b1aee984ca8613f2fe5044587b1461749195f13229d29614236265311224ecad9412c22688d86519c284284b70aa5c4124b10f25844a49122e4c40a68d8ae20c48d2502728c20c5b8a72c228c3b15f2364c88da2a4a8a5929242246a397731614c5dc41ade28e8d88d9ae142a19634347f)))
(br 91
(br 107
(k 8 23 0x3a82a93911a11a4488d85a0f41fc8b20c46c7d2a42492903b50c2da939561222bc950951ac4c429aa09312422bc46a4621a2688b10d254248309120bea193221a3d826895274224770a889215447ca90b6274a711b13127e574ba9390a618c3a94b0ee1069187b2445384f0aa23e0e69f95f2de2ad4513a0be49ca788d13a0ec3b91b12a2488f96f42c0ea1f41a8e646c5353d0145532521ec732620a48d8a74fc29c4905f50c46c951123f94209903748c859892842d8ab29a45525)
(k 8 26 0x2ee91848d1b4c4a784894d0c228ca28691272ac9093d0a78570c2155270bf8fe9d945284252a19192825153922a1421d92310d2644fc4495225246c919151bc46d730e6418252a1a7e49c2489d11b59d0b11b57c578528910f6017c49435430661549886b03748ca111608622cab13a1348d8559232f61a49089d29c1eca30a36445341a4319120dc458670f628c8a8a52c200c538611320aa1d92327e4188d84353b29649d7f3222743d8a31cc28c4884e891a9a4f41fd3f14e0dc908a309d1eca15b44c42444a42f906a696d04264ca197b1165145187b14a4544c92313a5480be399231452ac8d9422344e8a30561348aa728f85395f23253ca087724e0ba48921216a48538770952742f88309d1062423990b224184570892ad25))
(br 51
(k 7 22 0x4311650c249ae25c3d9610b62369087d0be23e529410894e4991560f25183d8470c64841cca310b0e45287d0ea2424495126a1328c83d0a30de24a8c8af26a24a3196f21a4e4448f203e8b9660832720ec2e9312643496f2be1fc4588d13a2364a8ab2a22a86b8ee08617ca9)
(br 81
(k 8 25 0xa5820d3947c73cc38b1142a1849453c41a86166238de0de2183b15648d270830a713d0b08ca4e2b84646f14c0de1244e96652c998a72ce1ec3e8ee0b31422792725c23e9288357c4641544f18747d1703ea3e8d81cc3e837a72514a1892a425985649d29c4b9290a146d3f07d1061343b8b10762b28f8470a63f85383a87f0fa20c7b2a45051514a07e1fc8b9270b61543985328620c3b93b12e2949504aa3e0e447c4b96623450c8713f52448c6f152286af8378a62ac91)
(br 76
(k 8 21 0x216cf848c8595f1126b89509cb0a598e633e5383d93a23e2721124ea165bcacb2610b2748d11f0c242c184858f62de949211944650d025c9d2cc419310be1f45092113327e2428fa8a4644a90d0fea1829a9285b27e24446492966858970de2d256c48943414a085509d4549093b21ab58989152321fc17c9d9065481592924a21c3f8731251252cc7b08257c4cc6b89d0fc5487d12a9391709384911f0eca114d14a2529883f92e48c9f88fa1653828430a3e4f49490b2861548a88b14c49c4690b28e10c949450f64848a86f1cc2842be3f86f29249ca18c214e4189522a4481d87b2425488590d274186419621174c4af04cd9f09a18428499a86a386f22e47c9892916f08b47c57a162321fc589121124e8289522d2224b692504e2752735c13a418972451b)
(k 7 30 0x23e1fc2990b2da1543c8298d70fa1549509550c4386b92e294484a92d61cc50d732c612a938a586e0caaf8cda6601fda303a619232c6538b191f62447c37286b3820a50a3e35c6b0d724435c4f1311ae49c9992514a50c27a9213328e434b986b29c3e8912bc4842887313a494489332861ac4d030d3f28435ca712a57c1558724e25c1b8652c6418528a88a550c77))))))
(br 131
(br 70
(k 8 27 0x27a27a11f2c5512ce5ecb188da7e53c5485b166142afa7623e9689d94e25a1b819d4709a918b692d1475453902c54d19c5f93b0b6928a8a4207f50ca593b27a48451d932b64b4a78a716648d350439321c49f0b69620fea896315146c968710ad91f292a69220a156cc48a70e24f459a6a5842652145c4fc9e92510a10a968b8a460cebe83388528e122b894325a494194338a12c49093d16653d3513e1485c5391425348b93f2fa4f45c49ea4a5241553511f6341322a92222e599632428884848f90623e4c84704926a538a18ee48c5898622e4d49c93d3425f4b1858a9a56c21d2307f4ecc48a10a20a4a5)
(br 84
(k 6 23 0x4b463419c3d24c4e8908a65440f45128a23e5188916d1344d4910370295f5111d40714b54d2944449509d2840e23a91f2b628ca2863112544ae93d27659c2694d0520c4489111421948503d14214445)
(br 154
(k 7 21 0x888b6962284a097131a2449e9690b110d174a30ae8f6288518e214b45c52d1b10e30ca185f276e28b3a722da445251411622684286314f2752109d14a918a18a527a194b88b30a12c4869230a25a54d05d1864ec528910a21fcae8a0b124e52d15b096b8a4e4ad894a22a18b6ace0ee4884e9420aa598588b79424b48d89f4341423892d1462cca710d14629e4e84d09d1c5650930932448b8e29862cc26aa229e0febf96f27e30c1944d4f475)
(br 161
(k 8 24 0x24215607a2ac28ae28681e9861949e85b0ba0be2fc4f93b0922995b0532644f43c96922e52ca089eaf65bc574588994849f8b2a722ce4ed2d11f2de52d231712420ba8d97330a2845449d97b30a27d0d24631629a523f80ba3aa52484a08b13122549695d2d6488214508510991fd0d292504588968b12544356516f574534a8a7a194b584d15428c908991624e81747f27a272a0a2208faeea39292be03c9f88b8961426192311f4ec0fe50aca1325f94f10e0fe888888a20ce1d47909d13425a244b110e19c8887925425a58c8fad25741745fa424e45188718653c27911276a082145d1420b41e8428ee21c5449109a1428887915653c2787117c2821fc4d19463)
(k 7 19 0xa528c489212c25b49f94924a59c56c484752742c53d11f44428452d0d23e09ea82a8b4613f4a4a3ab602886747d51292584b3851a7a29aae9254ec2a29d95b27e4f56325a1641448fa223f850573242244428a10ea1469696326459923)))))
(br 136
(br 78
(k 8 22 0x1bca19c60f69f8a189e27c48c144591211bc548e30e28f8504e304404e4c9870ce23e5f4afa8a16c828a10f21dc99873126214bf04308538c3d18726a20ab890b07a2a48911723e16c2152313e42c3889114622447c9929c5944f8910f21cc9a8770770de3d8a309e42c1bc3f0ae2e25143c8592bc1bc3d0a3063264670852a423ea28a31061dc4888910a09ca714f14147c24c9f12748c4884f1272bc234a72e61321f899952ad96608d47c318919332e25acbd93556c2783d8ce28c21ce330c1dc718a11064fc4481b0f22fc95)
(br 174
(k 7 19 0x1d49e8428578ea286518a717451525017c5d244498351664949e8670f447d1b0a70b4c684293f09a2544fc3d24a4f45391708f9461345391209549d2331a2a81748317e14c2f86b14e2cc144e316c1c62ea4211220a2c45d14e14c5589503d9462bca1029945214792e20b61e98d2421444f42e84ca8a29c7511c5342fd3f2460ba534918418772a2238350f2a184294e14e288539c606312a2e98d13e12a448791ac508fe13d0f4a9)
(br 58
(k 8 25 0x1744f8991222a45981524385312213c2d85713e5991b0fe468548ab0a628447c6f15e46c4f89911f1441d07b16627c7711f0a61dc4183f10e46c288468af13e3d87f0be9389e83d91a338509461455b49e83d90a28c2845d38c47c548e314650c1e92748c0b30343b91b0fe2248527a2662cc5787f1ec5184f48d38c0ce4689548c2d021cb31c627c14c9107a468508ee17c1f83d8ce28d8d07f14d11c4686b12a1443c84c8aa0f45889e9521622e87706f28c4d023050a9a235a929e63c2cd2707a858a782ea3e5fc2a51b1c626647cb198d13e1fc9c92924aad8909321469194e2862849384cce32b61751f05d17c9183f8a320c71)
(br 139
(k 8 28 0x1432245f8a1a462e8a69320aa5387115209e97e04c6194f2460c4388951521e42a8830fe3d8419120464886b12129c224b113367c8d17f23e19829c3d91a0f4358332521a84c85147b112468a21331121ac8d2cc19b58490a865c4af8552825f4ad96f05d58c29aa5a6a4a42cc5387708d2fca0a666341335148d1442fd1b0b114e0fc548a315e1fc5f94f282284d285507a38aa224612222442867264518930a71dc588a90b114e5344486712a0fc214990662a4b318d1444d)
(br 133
(k 7 22 0x8d97129267ca78952fa4d4939632664a491a7e624b996d0ee2861542aa8da7e5bc1ed271432aa6343b8a73465cc1ed7147c6347114924e4fc589b523691a9a29a51814c2547b2341453d1342965ed7331214c5193525249cb3)
(br 143
(k 8 25 0x4884287b20aa692125229ca09450a10954f4be92128229d3f09128238846aaa29aad9392e209214e448670d6c68790a5a7a2c427879142244a085f0951745387115449c4287307e50453867099244b304287f0a22aca29534f4b29291120fc2f8790e2549230cd9232f65549c8ba2a22244a8a92e20f49c89128a4843c842962468c68e2b681ed3d0a8a7e65ca19052aa5c44f58d28aa68468e22869089f94e11ab6a362aa5182257106324e9f87908554424d8d0a0a663384fc991745149eaa609c9324689f0f25057b0e312a5149c8770be6342357d2a21e47f04295f265210852c45c4a70511c4234a909528c4d)
(k 7 22 0x99a4e38c48c2b6929511c693ada246544142414b29220f4a083d8fe1322542a8a1162224a99634cc4157f07e07b1ace3236938429465154d09297e5cca29212de38d8d04297e9493d11b27a494939632a653c0ba0f65953d46c268b324a48d4328215f46d3318356d3f0e3246494a7)))))))
(br 141
(br 83
(k 7 16 0x11acf9351c659c07a4e8e2244234428a90c2a6851894a9a38ca10a14f4ae81ec3a85d0e2468a313a38c5343a8855b41755d27a0f41d529544294288a926a232388a8aaa1529e8ae84a12448c71a421c6488a31345146188312248c908a316947d0d)
(br 82
(k 7 16 0x3f09507b49c908a907b23485a3e4d4c18519c611f28c3d8a92e21462693514238c468fe35e47d6704d2425448c87912323448430ad2144264a11620f44e97e1422ca388b107f48cc6935242868a691f2ce144c4850a0a274588a31c64649aa66046b1a69442838872094bf15257451890906434214b107a5c599)
(br 47
(k 6 16 0x82819d0509a624a8aba085174b107a162b8890a520f671826450cb11743d84d1521628c84c8830dc2c50d09916299842a6a1623b828448a3e2ac5783d97e2a4339714141d4e310d1c54d)
(br 143
(k 7 26 0x50c9e84e95d1220cc5599f2d65952128a624a893916949c484a2ada152a991910542c5149c8a213a49c3387f4a42247109d13442cb28449625442891928a4e48d0891251ec8c8928c20f6268c30938f61b93b2662323883d8994e42152901fd3f2a23da7a27a1ea9a12a0ba4fc7194d50c284930e32c45494611a284518a39622750d)
(k 8 22 0x1192fca29751064683d08548c5589f0448b11c6468612524c8468911c451826aa29c65a4b389a97e5c55d0e31221ec9a9291465758d047091132414bf15627c2842648d38c1d4670bf0f4448718ca0ea4cc234bf2c42144c8750222ac3f85507a3889a9490832153d14328d4d0508e30e20dc4f91a5744cc5d0830b69c6469332524f5210a128c2d024e41a869f8932be31e4f8711430f438c1e90e2845784889f2fc286919332ceaa93d27417e588850911ec544472324f408e3d95124a2bc4194213e5184487a4a84688502647b234ae97e1843c9190ea1c63883d8e3144548c696d2464e8a891229a9e84f8e32429a87196228c4d057899162a683f91228d0d08288d2fc4f8ab16219c112418e35bc2881424f9c63a84f0851fc77)))))
(br 146
(k 8 26 0x28c2465184184193254494855216589052743f823e42c918712fa264828595fccd8e328c5d08f962998388b10c41745449d2321e44104e94a264598bf14e1ec96a7a1624a817493a0a0712950b09d2cc28c4128a2161ec5994d1244a5330521329196d2325443cac20892c42c4e325a2cc539050f65848d04524606553446893a6a4a46a51f2a211ab88bdb060fea28329461123a8b6ad25884693514a6650b0588ca5442e8c20cab084e8f626a8c871a0a23e48c5c5831616a42c54728a1628593d2da4149c9334b40c4ae95129c8512911a1e89a89a97e24e5987f03b28c1643f88d0f68f894aa210ad889305d093a0a3d87f1662349a90b07f295431290f4a109ea8610a50c8d2a25140cab08469c654427446aca57c4156d13f4f450c7b26a1325f91949c26613aa9a0a9684ed1f27a544af947166294c18a70f521)
(br 70
(k 4 9 0x534b32865848693d0ce2241ec71)
(br 30
(k 1 0 0x0)
(br 176
(k 7 20 0xad92d0fe42cb996d28e5149e875142286ae8452920a0a869393b14259c53a0a4640929f859454966274918c347cb384ea821662283a91f13e1c4a49672a22a48ca7208350d5f0279062e87f04f0470e28f81d0610b42e8832425282e8a610b50c9489d53c414a711f38ca3)
(k 8 29 0xb88a51332848686710d302a184893a22429a4885108e60452966302828414b28c3aaa13449d6d0be1eca994d1642755d14d5142147f14e464342bda1aa0849c611231292e24651f2163a8a1047c9f84b2cc850e224c2b84f0ce27c0749a9192423a88b8f61629485888a11f1ec239410910aa599674346244f87f2ba0ea8f9212829183f87b17447c16241a4e4b49f88fa464e40dc93b122ba5993504d2a43893321652821c94a3e2acb19672be1fc9985d5cc4b452986a1849c852424644481f94a0ec49c6712118c508710a50bc2744f14357c49c9f0b11221c4750fe4c84ec1fc319192669090b04e9661bc9105d2854341420c3f9051412941883b9224a82449f0269623782f09e2542e95f0fe2984a82393a59c47c5d38c56c8f90d29ca3))))))))))))
(br 84
(br 100
(br 113
(k 8 25 0x1869984a94613e4b96314d32cab93b28e4fc50d2d0cb1111f44a8852f61cc4393348c47ca19310d24e43a89314d26cb688f93d143444439460da2552d49c0fa6588fa5a5288f898a4e28c9191a15d4c4266888612f219c4455d27e3e9510a6b46468a68e26d4a3927071272c88a6a3e07d5757f0cb50c5f4a517f146052659270d20f42697328630cb388714d1c485165266564a393b24e5fc8f991272294beac226a5844eca29432224fd3110a49c4c51f0c24e4a891567461c8f92a266266af92744d1b)
(br 88
(br 150
(k 8 25 0xb497825837a1651cad81d0fe2bc4988b1462164d89f86120c14626a3e0461345f095083134308458aa539aa2444c45793d11645c2626a9462da2451f22625c8f0b32164fc998534d548cac92f2da45c3551323e4f43d0d50d09aa47c4f8bf15e16c9797508f9aab885f1222682d11e40854cc49192da1e430979354208971460a33448527a2054508c93123c938af1f432c4a9751865344b9810f220425c9188105f1ae23c3d1814cc44d15085134710955142149eaf2244214a302d1d4154409471f52904bd4d23c8d0428d112a4f4ce841122949892622943e8d529623507)
(br 106
(k 6 19 0x11e5191324e56c4ec672362bc8385f13629c214830831d41d4970850ea41c918a713617c4184ba364a8a893112e2bd190a347c21455)
(br 148
(k 7 21 0x3888517c24e0ae658658fe2f82f8ce226ab8411024bc48c7101bafa8384795e13617d3d0408be2d8b31f448d331075b42364781f4730b66598d0822664a893ada2043888d8a22369e8bca0e10a5789713423ca305b06509a2363e8551c44894511629a154a304a99628c2f87f15e5144d85505a22c73102222b691504d21475)
(br 141
(k 8 26 0x2d84789a5d48c83b2e65dc8591f1574c42fc8d04796725e659312321fc8fa660b64a94a2622145383533a234910aa2fa88847d7b1266c416ccb0cb294538512664c53f04f48523e53453a7e23c99913514464a193348c2262548d27e27c1a855106294970830652fc539230822551513d13d534a891f0aa454988350e209491a0e11e4bc3787f2ca4649a90b27e18c8f88f90a35c2a94522248c8a89793f23e48ca70650fca31450c64f4858a194d4fc5389fa2229a2895113f47c5153122a25c51aba14629c3387f01ea9a4b8418a72342948b0fa2bc75)
(k 7 23 0x35e28a8888c8b79112321d445847166a69550fa898b79152229193f14b09d9670ea4fcb6ade12c88a6648cad91922a6586593d42c25c919191314548593f196c584690211129c6b8d112e518988cb5f40ea444998a523423c3d0fa8f846a0e49c2bc2268887d1cc4792307541cca842ae226617949c625332324544c5230fa3983d28623c9d95b0b311e8f865a26a6841c2d2b650ca393d216ba84649389a20ca28951161fc5107520553)))))
(br 83
(br 106
(br 174
(k 5 15 0xcf88f94627653cd11b446c3d0a319456d7b17b48c47d8d2ae2a25788b09525c48c8da8e1311b507)
(br 148
(k 7 20 0x4d05f0f6544184af11f46c6d2762fe2be5b4a88da4b4489911d45354512a12e888489312223f88b89f8af48c858aaa364cc8891312c23e369452465b4ad94f21644c83809af64cc4c4550af63459896a8e4ed5308f8751b49d9312c2444a89460aa44c8b)
(k 8 24 0x598550a3a3609794627d1f0de23c53d1715544c388da14641824416c8746c5115115e59851d1b1ed4d02f95e8584684442693528e469661ec1e826a32be823e9994655c48899a7e56447d4d0e24d4445130a229aa385f5b408747c658712a214c418d71b4a390b0be0bebe8fe039032368af0be51c1989b13123e11a8c96d0be4444d0d746c9a90b48c47d0708124645848d3323e45c4cc57ca79394c41b51f03f1844ec430691ec1989b28c42caf07f246a390713944c0e41ec7522c2e2634a31552d12d29e184b28a6896a169896d04796d27256d3315e2362f911023c7f59c3a8af11617c8d87b0c24693548c45d2f13f16d25a45c30a661c4bf93525e46ca6a3241c97)))
(br 141
(br 74
(k 7 18 0x14720e4ec8985198617d4d10e24406d0354d0e23f80ecbaa9a1548a85b2344f56113d1f41b4b293d19648c3e913444322a8859511614971111a2144b086912211e438488fa17c1f47f11a2689e9160b62441b4a307f1c4bc817d4d23c1c59d0a335c1c4a107a22c65)
(br 94
(k 8 24 0x51859d630870ae518d70a320c47c5515e1953909891e0cb0c2614352e2564a292928c5c53913942ca397b2a6ba8418a12ce4648f91553408e3483517e47c1fc832c21f46b88613b28c419154fc454a988d0d25d43087511928d230a327a2768f83f0fa32c5852341c4fc3f86511e18c21c8325e47c20c4786523e9c81a95e3d8509610a12042d87d23e41d130b088b47c479130965bc0965bcaba6235c899071a421c7f08f2bc0d4cb14c23c8f806f10d314ec0de18c919024398b28c4c47f17e08f08c3291f1048983f9ae252074af13114499)
(br 206
(k 6 20 0x7b534988a2831a8e4f40e5311022de978a6a760da8b89101eb3ebb89fa1614d4e4972344c57509ca8e27a5185322e4a50708d1540d24789f0f63888999629aae915)
(k 8 21 0x3d08b22620c7d03b11e18c4189327244c970a607a28888a464541a4a308999630c2989313e6c457939048b86444a31b428c5f47d19428c3887927a0e24185190e1461d8a10fe2bc4583892624612225d6523c4fa9a19629a2443c8871260f440814236946ae8ea0e2458aa11f07d11e2d8af22ac29511354f41b41f0ca22620c3681f67c1d8579020da0987f1463d81e4b09022444454d07227a188510c20fa2a8ba8ca28a2081d4418fa388ae94d0c28c89e86d074194bf2641b4445151652725353d0c31314cc7b04f54d59c40af607b59d1907f2f68f81854d22228440a261069f8bf0860ca47c2b91608f2fe4d4630ea4fc8b87d25c51c5d4b791e8389108f2be0d75344884311f21c2689715c4096112f22e5544555f2e242c9caea27a25ea69192c2bd88a91f41c2043d9165183693e28e918188a30fe27ab086d2226e43a8912648d))))
(br 71
(k 8 27 0xe29e88593d0fe11c4f8870c61ec7d09d92e3681f51120e27c43a5207c0763788727647c8389f1261584b89e14d55d5d2f61134bcaf11127a4ec5fd1723247c9690722a184990918fa2044c84f2765448a8bf93d25c0d48891f1b5450af54c14d1f5232c655c8986133e42c9d91f22a134838ca28a082a69464e44bc11d3311542c09a4bca6ace17c50826a169189888154c04c439110be89885a8e10e14699a3e27a5bca991f41c8d05983ea2604ca587914648c9d8610f61a44092e2762a6518da13c3f842c975f42f9962221969681ea9a5441f53d0a227c5193922a45816ccb1312bc2991710622648c41a5e2a20f69791522c8f891a0e29a5081a53906a0da5088b0b61e41c94d0621042586528cbd)
(br 87
(k 5 17 0x21624644c3a82f9314b43884120448c7d2fa246a69172224c81c52915c2643b0a62222448d)
(br 69
(k 6 12 0x1290752a64f44c539123444cb0632340f68f83d89e89ca3e8a86a0f63f91105e87b1949e95107e1d5612165183292a0cb20471)
(br 162
(k 7 20 0x12e1314449784e54b25e5ed1f2a246496896a525182a2518ae2d88f93f54c42c8892f07a1f43f02351122ea595126a464b092d2522988fa7623e4bc3e9192524b4a396f2764fc3b0194bd4e48892d07a1f446a460331152042cd1111142ca312e1464a9512520f49683d8fa146204aa97b45c1ec5b4cc8985186525a44c8885fc970b644ca993d1f4cb)
(k 8 29 0x13332c17b2f5391ae5549891712e65c41d892da5448c8cb13942cae8b328c4889c825ccb2629191f22623e9783283d25e4f458cbd08aa7258c9e95525a584baab61464a83f15f14c2f4989571ec89a0e2725445097d22a1ec1e97517a45c9892f52c12e254cb4cd2910b09488397a574a7a7247c48c8f93f53448d3323219685894aea254a3226a9859c8a91f0f617cc0907204a68791ae1081942686f276518950422d82b8bd2a635d6f00694632c498910fe01a92e40a5a17c1289e87a27a3287b12d2544f46d1c409128c3f8ea5d48a86d0a307525c710f68884fc4c44bd1f2162768394625c2f8b09ae1531fc26c368d728c998651d44b4519220ca0e23ab024091112a4c81c4444cb28e11c919c12ea64cbf93b13e57c4c91f20e5ec97a5254c7d12322a42c8f91322e5bc8d)))))))
(br 73
(br 54
(k 8 21 0x11e49c5795b26650c4542f6898a8a7a2452f2aa8d82668d91e41ca791345c5451f0950bea3841c8f89f12e8a906204544d708f2cc34406c5194725a19c9887b1324a89f09532c22e99966a2827d1f28e2644b4070666a8164af1864f48a83b12e45c3549923628c3990719620c750b30cb1c45448f2320ea6b92d4d423c898b323e1c44f9072843543289399615c3889505f1cc8b88b91e28423cb3a3611e518b893e858b688525a4f4b390b1021cc2651323e1662148f8811d44185799146c25d070af23c5088391b21649c8f8431221d45094627d29)
(k 8 23 0x4444a4cb1163f84a86e44c598af26623c4b84384a91324e9491713f47c9c85b1321021c47522a12a3988a91e0c283a5a20e44d1b11f05f10a6591315e23c8384a0aa254a3044c8f20e47c6a85a22c438750ca45c23d1b2a25288888a84ca621364090714a3f83f95e2264781a4a18fe4c48391f46c23c27a65af63989703986529e658d732659c4f91f10223e528599aa12a1983aa5a14a4783a8d525d3305f22a2cca992d0b316c5285791e35449d1f0b999625d1b20ebe81fd1529a41ccf8af2c22cc4b51f11e25d5d14d11514a6588106a35c8f88f2ba22a294951aa25ca313423e534214730ca25c544b314a268a124422e8f91513e3544890b0f60ce3a86315e25c444544d52cc8d))
(br 63
(br 133
(k 7 18 0x2962be17e91a3654c255330952349393f0bf24650d1f0a527c578d194617e13d2fd1b18d50ca98952ae1cc2649f23e12a5189885f0f66148a92326d7f25a31a4f412e9e87d4a44c851902ad820c9706ba464d91f2fa6a8478d714a49c4d9291021cc4c8af0f61f42f97a0fa26c1f4970975dc519510b392e4795b24e0e64a4889511640fa9fafa11e3d847a3227a25c4789f146102488c1aa227217cbd4c42f44cc93a7a4b48c859454cb)
(k 8 26 0x4bc7328d0717e5bc23c2e620c4c91e30cbf0478da6587509513210e838612222c8aa86d4cc2548d14d2b2574b890735c624659651ae11abea6208d5fd5f46c17c81088a36948a59535b44a4aaa5a1a34f44889912a1969891113d52c35cb1ade4b4409332da54d270910b232c4788b0ea2949688148c1064c44d2f411e554cb2622344093928e59c6b93302386d0cb35cc695d5c45e88148c96a3211751435c5f8969962f498a52ad80ae98aa6464aa894a4649c6b868a5a2545285e91e5149b05ecd550c26c888a18572461366a886286a58d112a21d3f0b620e1ecbf0d52649788b11e0c88a512a1b49c86927a346ae97e5143a9065dc458872a65fc2f84f93f22a5fc2f9ae8d84a85f8e29983a86b8da2346a89509529411a9d91e21c5349693612910c268612662648d88f14a5e84d8f651828c570a3194268d523617c478c60a8a224a96d14a22c468529464b44089930d1f))
(k 8 28 0x409964f432cb0a9e1222f9530764e43d885096a7e164d511a5fc298146294cb0f615cbfa7e49c468409ae41865032c7329e5bc6f06f0e6164970991f415c9110a19c0cb2449717c3d96604c8de17c4896689832d3d0762ce2f8530f62346ba360a3122408d511a294299430e635c32abe1aa1aa164990fa46caf0af34435c8b07d02f2bc28ccb840ace0ec4c4d525c3389eafe15e6b8488be4d81a4a31222946886d0be16c6b91b47c2040d4cb2f434456c1b5132aa9491912f4f425c25c6d14646448a36106389310a69661c4418ca11b30c51abe129222a69360da46c5f07111b4f57d06d06d1468d8911364644654d2b6ae8af0a347c0a36253d2ca5c4b692920415e9c9292f4062a991a0952644195b23e10651859902574a68bd226344166398a312a56c459290ca6589b5141532aa41dad5c44a91f1ae5352d45444c6b91f1362045e84889728ca1))))))
(br 118
(k 8 34 0x17e28c3f93b24e4cc8384e5710f251435d6105f2c4839432ce1023a8592a20a25b86b96312f28ca12f42fca18e20812fc8524220e61822430d070a746c2ca72272b18a512a234508bf16e5c8144a4a3242c4d86b95e4145589916251435d172e24ec5b95725229a35d4325a17a9e91323e41c2f54710a1843892123c4fc618a188f23e5ca2224e4f8518b117e35d5509991e29c448ab29e4ecba8972fa44ca285cb222c4ad89c9464a45082ca0e50c828a512a1f44291111a484969550e2488b3)
(br 104
(br 107
(br 54
(k 7 33 0x1aa346254c88b309a4b4a589127e47c2f8570b628c2796e25c998c30d51a4b68234d51291aa8d94708d48c354972165386a8ca14247d070e216e5584691e0ea8a84495e21641c8f9450a22ac5089527a2348b8731461fc3888f24c30cd78870ea2365b8672b61c425c5b9aa2da9188f04312a1d52908913d29d950935ec126599562525350b0ab1265782acb70a28a853abe88820cb3274234bf)
(br 88
(br 106
(k 7 23 0x20c9d12a23c23c3d1664bc25c790ca13348d7d14d24e968418b345c0dd0b14910646c478a392a2f896a3e13a2aa9184a0e619c88a0e12d1c4948b312613a419270be47c328a748424e4e85f1fc17c2749711f48d5d09189a5183a8969061fc4f8554c45d489)
(k 8 28 0x4bc8f09d27a624215152ba2dc4b93146c46d7d2a626a2dd2910b57c558a88378ab5f4ce86117d2344a92d0611f50706322e49c94842a362aca30a30a341c5b90b08546c50d2912a4f5750b709d1c44aaca13d23c22a4296712e6a4c992907d5243c94526211a3291f1468d8332b60fe1f451a0e20e9694317d0f247c8a8a71564a55105f13e26c4989711b22425d070fa0d49489a11e2aa8d9511c423c8f84482891a28c8aa364a4b704691e4aa9a13317c4cc7312e07d5349185b91a1343c89722a22a328d7a6247d1b16720e18d6f13d6545ec3293154c5ec54c8920e4c44b99557c4548395611a0392345f25417c5b8654a405710c534ab20e3e95d2da4f4ca8290cd1103991a1c48881e82f87d0ec4d49d12a29a0624291a8d82687d32226c3981512a4cc4ea520b63c8388ca222558a688509475))
(k 8 32 0x3f8c30599310ce57c8b8630ca4687110e26c45a1625c2245b9464845253328a29a0a2a7a8d8b30ca4685ba161c4a702cc8d42c235230ca57c4391724225c518c328a14699a6a0e6146468d524e4989e91e23e5585b95e11b2349e9210af45c2bd2720eb681347511e254328d50f2ae8a6a2a04d4f4aaa5211a11729c8f9aa23c838619262bc5593d22a9681123a839a3e51442c690754544783a9564b4b726656c428fa1aa19c47cab13e0ea57899a361c43f88f27426223c8a9071fc3888f8d22bcbf)))
(br 156
(br 138
(k 7 32 0x18919111b091aaab3a224f422ada664bc9512c25d4c28aaa924fc85947276714a998d1111345b57132a25e654652ca2945186551167452479088ace6345195727651c5997f2b64bc9992323e1948993d2a2524b894553447d2d)
(br 106
(k 7 18 0xa6a1653ca192f0a6a6611a5192747c25e8fa5a25a47d130b312e22c2ac9991a49846846a4e22c4b93125e4cd510b92926e44195546c2aa5448d94342ca395e24e48c9f8b75b40fe5cca18a72be53c4791b1468599623e50c858a70a6a3e42c59853a460a23a98f1676144b55326a25d5522606ad28969969485b836a4e5141b4a323622c4b85b95e216498acaa21266596557419c3a859a1624e8f88f14e27c4191b1161fc9d)
(br 136
(k 8 22 0x4f51f31a2ccab8aaaa65149999936a1e43284783d8be1122acb70b71d41ccb320e28c8d06d16632d5d1275b40f427a2fc7b234088251122aaae87909a5b4479572de54c3290a0751b42aa3aa7a4fc998a314d0e4ce8a6b1a054d2a5203d9292361953f1d45f88d1561864b89fa0e0f632cb303d97221c4583911a47c558bf27c22c4691e4e81fd1f13a11a618931132ba0a41d9532368582fa0e23c519420ca2e427c998bf1fc618b30b32bc4b8a311e5389389708b1294fc7509d5744684ba7a23c4fcaf94d2268d859a8a4c42dc4b94e28c83)
(k 8 24 0x4cc9186593d2364fc44c49a6a4bc0aa525c4579310cb2cc0a56513d2dc1065b89d07a4f4a113309f8c89724e95b087094558af0cb2cc32d2716e0a12dc8911b196498e0a9a1361ea524f56d08f836a464fc338712b613a838b90ca9493d13d32c4d4390b45b4858a11e43224f5291340a711359d4d2621cc3388f12e41ca184190b24d1b0bf48c5585b86729e1cc5597f28a2e49395f2aa56c9ea3e26621693b1a23e214b308923e4fc3d95926625c49aca27a48c6194622641c9d23441d5d14723e968a688f8a6a362a6899652343885c8da2164e92f2ba29a9684ea4628e694ae87b13346c96a6a24e42c8f91b1d44b5711472464ec48c9d14d2169a8baae2216968751555746511f1354cc4b50b644a5))))
(br 163
(br 106
(k 7 19 0x14312d41c11c672c44b5311121643693321611213a3a8988931b48395d06d42c9696614b41c8f0691232bc5b88f29c4b436a3e1564884589725a49c898590da4cc4e89311e0ea398910ce46855c8392e418398398fe27c2988b2ba25c558af1262751b03fa4e23e8d8949120da9988311f29c4783692d2bc2443aa1625a32227c4488311e24c7f574b9)
(br 26
(k 8 20 0x3d46c368a10b30b744c3885114e26c7511350c5c88d89a172478588f219448c9d13d0fa48c134b70b1274989491362cc5c95b29ebe8a1a5a1162440fa588fe2fa9085389d25c25c6d0b16741b4592ba4b41f4528d253d070bf12128a4a44b93125a5245c8a71665b8934142e4968949271fc1fd5d17b4f44e93508f4841d46d0b755c9985c95e23e59c91a3697827e5ca9a55c919132864bc5889d15624c41c8b03f8e62244e8ab0c624c61a3623c598971134cc25c9984729e224918930ae2744788b29c8d)
(k 8 27 0x9f246244618752e659ca593f0be2365395b13622ca784a48aa362c49f97e29a8983081f4368a546ca589707330c48a9a0c24585298d54c2928d97214a12e94ac2838a68a697e8283a8c328627d3305297e26c898a70b227c3a8c31725792709e89e9155fc36a36236a983f8b12344a8630f652c294c321622419c9309f2a69984194e24429c75049a3629cb908349c4d82fa33a362443a95e1432fd0521423c4896611325e106a18b317e4d43488d0732c52711327c3d8449052422345892e27e1534fc730f613d070a9a0ea281223fa3e5c82e48fa4e8588f047a0e2fc4687f07d2ac8b14e23e5249e865d2950c47ca121659c08ca7053a9a8989091f25282a362462c4859152bcb7)))
(br 79
(br 87
(k 3 5 0x5b8d509b2e49991b)
(br 191
(k 7 25 0xcb1162444447f0e62ba8393120a1ec0f48296e23c27e4e9aa14d4a49894527648c5291f20e4f4b08d50f22e4a305397241c5191a0cb224989562464c448c9390720a9f8912fc23e0e241c9393129250c8991107f2747d09a5887514e2764c48aa7a5b4b089e93f24647cb687912228cb90712ac5088891a4146aa360fa2c497)
(br 184
(k 7 16 0x9489189728a4e8aa89d12e544b11155740ea4ea3e4c423e589892624d43a91b2a2a684e91f25a4c50b0d54144a42aa8d92708dafa94821a1647c2f9312c44b4ad89726a4c4a510b414294bf1223e84a48992723e23c4b93a1f434a2211f2dc8d8a315625c44ca717e2748d)
(k 8 29 0x9d88d54c3e89d07f20c54c7329e55c4fc4152723e42d4311b12719d230298cb4ec4394d28656c2fd2726253d3311b11a194528750529965844687f23e29c448872745587b16e4582351b2ba4c50704547532cad8a511a48c5890725c2dc214b111a2e4a3049a3e23e23c9d35427e8a93314a2349e91f2164c52d06905110735a26c419132da0a23894309a5d5290be2241493d2ba22a5584cd5528a53cad8ab2264d49f92727a11c28855b7204c14a9a20e988972c42aa8d9272ca484c48a6a2a13b555350e61623289726252822c5599612e4196113641c5b8730b21969885890a2843d8ea0e65744785287546c5f54d1465c85b9433544a4999752c250c3d94d22a25c528ae97e0e6858ab2622e52d04987a1f4988bf1aa8284185396e44c5f90723563))))
(br 170
(br 65
(k 8 27 0x1431aa1cc9193b2a642c5b88ba9e4a453c25aaba162168b9150b71fc23d9f0ab2244555f28c56c9f91616e22c4b9432464a56f14f1562222ac0bc2f96e28d2910b2e4196338b92744c49fa2a93814a2c4cb49c988b70e615c3d94511e29c8b97e2420fa2752941c27a30c9884b2c49390b08604214a3884e88f2149897e13a5c85f8c344432c97111262558910cb28c14a5896e0512746d20a13a6a87b17724653449d0b2342941fcc327e2c42f9120fa2ac5884ea5242c7512126242c8a9272e6244559262922c45b42c4a34a50708f29d1b)
(k 8 25 0x1aa252448af0f61141b48d1261fc8a82e48d92729e4cca494313a4686194e26c2e4cb09f8e24b86589b1125348b03f9365883549723e1ec8395b196598888b32bc47c8589b12e41c8a8b157426c3f8a70b714e5785ca3630c5148512332c28aaea2a22a48c93ada11f4fc8d92716b2dd3d07317232d330cb41c2ac5b8889961968a92e368ea16e2e44d89d17e23c8394a14a2352d0cb1121961ec9d9332162e49389110a2dc12e2bca72be8d8ae92913a2c4d50cb0472748b08908946c8d0b141c22c5ba3e3a8274cb0da1ec528d504723432cb717e13a8383a862284478891fc2c86aa5a1e84984d8970f62cc6a8c326646c5b83f92705f07b1fc3d0de6584e85f1121689105f15632c618b711f2e424d1b0b92746d0b341c750b92341b52d17e23c67059a0e093a3e41c58915286bf94917e5b89d13607b13622c5b9072462cc8588d8de3a8731110f6274458ca0ea2c90525a6588f1462147d))
(k 8 25 0x1cc4d9311fc538a311e1a41fcbf07341c29d2308d1aa4b5350d532c4b83a96611a32c9307f2945346a91245449ca792f046c8f1665898926253d512c229a6a858ab6236899110a8a9a2843e87b19630c9725a41428ac89430fa4149d9310a35f49e858a9a0a72dc478a30d25084e88b0b25bc3e88520a15493a5a9484b84794646c9d8d2a629184b95f20e4c45088f29e49830c5b93d262948a1a0e57cbe9051074eca992309196653a7e13f55c51847a9e22c538a10b944c49c9b42c2dcbe9050b94b432ca503a1f4ae85b95d0fa85850cb72349104e855962419450f645c8388f0b10b1534a88a10832349e9050f68d84894e52c9997e11b44c1f452a92292478592fa31a988910651d4b393d45563))))))
(br 106
(br 101
(br 133
(k 7 21 0x29a2620daa691b2ae50c3f8594e4b38ae94531a4cc2c871554ce83987124e1fc2f89314e9689c89f85f4b4b905957c55420c3fa5a5888d898aaabe824c8323c5341fc588a34b49115105186a9888f1125ec23d570e644c8b81aa3623611933044a722c8988512441d52705159c5397a10610623c5e8a74e45893a11b2465e97f14326c55cb714313c8b8368de464a784ba660be4984b95d1175348f15f4b42a225c6f2ccd7)
(k 8 27 0x6b8a69392f45f49d03c9ae6a49396329e9183ca2625e093a3211e5e96224cd289d1172cc839350fe444d70794e55114f13149c8b9072224641e53956c1ae53cba9272265243d8592f46511305ea326b8da1aec885f53313a5fc329390da2e48393e0da2724ea0a2664885e91713ab8827e3893a23c10d2316e28c3d8971332cc448a894e24c2750512244498858a9a2e55508913f1270fe46c459ae1162c8af88f19c4d81b97a1549d0589ae41c308ca1ae48c9f11b44c98835cbd2aa4c4b0a9a0a22cc3c96129a9c859a0a2452911b5744cc4fcb30f622c4084cc6b962aa95f1272dc49cab0b11fc4fd7113344c22d2f099962488831434e45c83886d2322c44092126229c9313f41d2d))
(br 94
(br 107
(k 8 28 0x1211fc4084f0de05c22436858aa24bc208810de18483132136948790512444689d10e16c48c3b1290510d43291924e1621629193623420c2925c48c8f09492e20c8d91923e8581347307342c2d9530a6b38ad84ba4e2f853491a164bc4e820d474fc939211564a4b71732321064d9160ba88f25cb10c22344e83b2160a48fa662660ca23c8c85f2668592711a1844e93f2365789990b11b51c1183308628e5b88daae14c3785f11e57c16caf2c252c204988b3a6618c5cd3f17f42c4c57531e918ab94926c234ba94b2662bd530532162369891610b28e91a9e266266b994b2468b89988b15742d5b036a9e948a988347ca7)
(br 78
(k 4 9 0x9c91f2c64a4999430f241450c83)
(k 8 32 0x7f048d6729c309510a70d425d431232c44fd3b14355c29d2f0b149c8d91724217d2465143688726c5349392128a8c96f17d52c195910a71bc3c91b16e2345582947c47c939224a47513953c2448f8632868385390b0a327e4148c86a1cc9481a83f962a185388e2722444086109e1cc4687916e8f88fa364184fc51a6246c4107b14e09b20c7f08314c2784891646c2d8ab16e448588b394e8981851f28644c3c92910e106448110420c420923146091a3e23e518b72ea23482a725145794920447d2107f41c0be8f85b08246c898a308d20c29922216b19720b1a9e4b94712250c8f8892962e48f08d12e4a448947286224478ab4cc23220c9791722648c839a52fa21c9b0af0ca1e48988d0b646d0b1462dcc088f266184590b10a32a268c439932425c4b78610e649d1f06d58c47c230832242a64d88e051a3e9fae646c0d4970894a4515491232bc47d07044a3e2c8b195623e479331272dc67)))
(br 92
(br 141
(k 6 15 0x1055b51f30a44c2444655126a524b198108326609a898238a6232d086120a50d475342452314741c2da41c3c8da0f49086134a414898934a44fcaa98129257cb78af42c44459)
(k 8 24 0x2dc234b314a6144188f20e0f648c3065b95712359c47d732224bc17d4312d14e8280fc82a3e9484d8a741d3f0368f6164be90b0e629497a662ac1ec5290724c478fe13928e9984e4aa97d2ca53c7542ca8838a5213629c910a75b4478136484a71d4a188d12a45c479330b29189f2bc0de4cc478ab09b14a93a3e41c598ce17155428648a5a584268aaa22164338538fe14e908a513e5f44994602914e47c398830aa16426ae209a1882688268450c0ea5451f2463f8830b22cc479550a895ebc8a21731fc918ce0e442d292662320511c44d0ad8e25c4bca5ab0853946a681028594d20a6d4a38b8922968b8a420daa885393e146b184f8a349c23e49d472161cc518552e6414a8a522c2998c226613613f27ca71fca595714624429c0a324e9c8da4bc2f69ca665f48294d47c83ada19116d5546d34a41428a5214624440a164483684b4da98d342594c88a1a222445543291236851a8a24c90a3e5355d))
(br 107
(k 7 25 0x1230a729a1c453483095634be83694d07f1c44a89a16d1d45f11914d48ca59212622884fc7f0f51f1552325888faba23e9682251f49c1cc9d0830832c4b314b57c0be449562aa2aa4189519750c4b54f12d17c9892f09d49c1b4a69129482e68da3e2c44e9232962cc55a0e23c2748b041a3e59c949272ae1c44a98f13a48cbf85325a53c478b312722d0b04a88d2a24648da9a4c4af)
(k 8 31 0x5320e11612d2442aa462143d82308655cb186f0da46c3184b04d28c22d3908e5387304d23e2545285f11f0912547f2ae50c47d0b0e625c830830b6922539272525744108f9071fd130578ea2c81ec48a3e3384c48591b29a5391f14f0da488730ce2944b8e206d2542a84f0e619c458539465748911327421629cb29390f65549892241c399511121344689d23e20c8f04692d07b29ca327641c8996f25e0d214b24e9c9131d51f13158c1b94724216c4a8a50be09490617c0a83d0a22688912a5888f041a1617c2c48911e4849702ca8e4e96610648c9f)))))
(br 94
(br 156
(br 83
(k 8 28 0x2ea56c6589910b17213120c2051946c5856707526291935252414a307517158497051a0e47828c41a3e2ce309815ec1d557025e5195b2464d4a3a0e47c8307518c1464189630c4386513a2241d408ca309730c7b07b17c29e5195723ca111f26232c3d88d92e1e8bd8b091f29a4d48591917e56ca784098555c2585f3625bca10a152ca488a8815c44556711528e98a8a14620c4794f25232c5b02aa0e20e4783d09610c23cb723225c8294b11221c28c7b0be32c8b0b2a622e49497b1532849785f28e4d53308c891ae28d957312564a693528a4c446c45a16262b08a392f0d2624af95926a55ca593f24650885a7a246ad885a52262a785ba3e6b81ec971721d4bc8370b61842584713259c5cd1f1964cd1314704bcc49ae4d5674cc5c93f2a62ae858bf2b64a4a78c32261ecaf)
(br 78
(k 6 13 0x35cb709723c30d0708322c2dc4794520e338418c20831ec6b8bf0ce2bc3708f1022d850a6616e828419320b6204999273722243f90511b27a5e440844a0a44c4daa223ccb)
(br 130
(k 5 12 0x23222450d2928a524a789fa3616e8989905c94a478a28cb4c50b)
(br 63
(k 8 34 0x4194205f2849487b15f35c9186512952c4d85f83526426c3991e30d1f11b11b47c8c8af44c23c9484197e2bc618ab1023388fa661065189f89496128cab96323249c9e8ab12e30c5796f0672fc6b85f2264cc4c95356ca4812359d4b2ba57ca186322630ca894d1565bc939190a22944688928e24441d1b0592dc4186653f2462f92f47c9988f2e41e4cb0a89024c411e0cb2451b464988ca91957c28e8db82544a2ae223630975061564518b0a7a122c48a2aa607311e4ec831125444085f15628ca991a26254479008922a686ba528a856ca19429a8284204b928c4688b10e2fc4885f147119146bf894a8622cb70a12244b8af08335c1ecabae62521062fd1b19c2bc4d8a311b2fc8f85f23c6bcbf93511e4a48a9231ae1e49995724e658918af44c17c308cb05f11e46d713224f4c494d08d1cc948792650b)
(k 7 23 0x508cb2664a48d9071710af42c4bd310912dc9e86515649c2dd1f09141c4cd2912713611e4b9421363d88d865a3249c838b7091644b906d26649cae85b15e19c5c85119645498aae4482dc8913619c2bcb908712e8d8bf06532c4087906e0ce35d331844645089b5140974fc658ab20c61d572961069188fa4e134574650764ec3392f0439424649b2ce4cc8386f28c42c2251b20e11e9991511625c5193517e46899)))))
(br 81
(k 7 30 0x2322c43092920a23412e589150e62ac5b91b11e10b1d45889920a658284529751324848b9230de23d6353c1fcb9129236539060538a131265c909452da50c5b8474bc3780513205c268ab0761423f8671962e43aa521648a94b41c9991f)
(br 107
(br 76
(k 7 24 0x4a451c3294528618cb386f2665892e26c2c4be8fe08d25c9483fa36538998da45c4a5070419623388389714e9e8658658970e6b3a1612e41c3f899a162f89392914e5b8418a725e41c4da3e03b18c9e88da6610ca992722e2dc3990b13a5788f8218bf2748b)
(br 101
(k 6 23 0x1121620842c41fc1d54d29e674353120ce1092128a58425d0727e1eafa292585a507522c50c65079144242bea7a0428a84093a162144458912a25149a93f2621e59111b2a242c9992111620519)
(br 91
(k 7 22 0xa49310be22c2a6a393d2b26449a86a22a2bc49d7f48cb688d94e14d26a8da7e2aca28a3a4211620cb995315e9784489191b1fc2d86715e22c8aa521062254311541c17c0fe4a51b2e642c535430674fc8325e2ac378b995325e08c238ab0e614c5f91652c1fca728a48d1f12127e14e2f935029c0d46c9495f2962acb08478be5f4a2a9a29a8a8a18421062250767420cab94f25e50caf97d20e17c42d7f29629ab68af62429c9d)
(k 8 31 0xb125245c299152a625205892e1b494ade2622242994e1620e8b0a4203a918489490d203a918530e614e5785717e22c7f0a190b116ba891242564c89a523261445d8926a514368ba899a9aa88a226248c94a2a22a838be93d2c21621421b4a70e61a91908941c535890a722d6d1232748f0911bc52442ca389e9474a4a194526abf86f05891e5f87e8d88da3e1150b122448c8a93d2a65142bd17133584a70a724658429c8d29e50c9e92e11b29d2920e2748f0ea47d2f2b622a47c948b112e524584471129f816229c5588327a4a42b857a2e9791e47c4590b27e2f927))))
(br 163
(br 76
(k 6 22 0xca22c6449794d2621b4a99232961951f28617ca79670bf2dc9981a43c8470da47c3d96746c1948b29e4c4a593323c4d85f95e1063984189d16420c4e92726611e9796d2b62868f87312e2bc858b707317c67)
(br 26
(k 8 33 0xda8994b27e49c0b82907625c618af0be524858339721124649b14929a5885f8c256c5384548f90b0ca2043692108e1eca78b9097a36454a723c4495b1864c49f89b24e4183f8830ba96229c8fa362f69f94f41c5ec4548f11242c59041a360fc298a51122444594f24e54c398811562bc22c9b1d40a4a36418912a21643384b10214c3992f14a08346d4d2164c45594331217c7f09191223e858a6a7e4bca7a4e0fa478308b627e4584a52755c29c2f92711ea582047f4541f42e45391a2ac3093111614e4081ea5229446c8f151284bf11b25c5796e27e2ce19d1b28649c9994f0e62dc9d)
(k 7 21 0x2a28a88994e11e8f88dace26cad84fc53b2252490a0e0ce2394f12111e4e88d89d50c19c5912323641c998af15656c2849714a4544d8ea11b15e52c458970b12ac838a723c0847b0479429e92707b1841f4488b20fe2442c8ab22a5c4b707b11e29c998672e42361ec8315616c8a88b12e41c578a71621222848f2241422451b10712927a29cb715e4cca4961034b89151623a8998ab4c40345091926d4d)))
(br 177
(k 8 24 0x2c4a9889156274a890b1432e44c44a4352c250c8c8535275441652f131454528829322864e9962525089191e12742cb795b1564542d9452422c43d8a71368984ca2e28a25c9188927a5845345b8891515fcbeaae1328b865a5e44cb787b1721865085088f0fa538a6823d3b0ea224659512c45085fa86bd894a428d824e2b86513a6590b2260ae29c8f01a48f1fc218610ca1cc4e8a72fc2649b28a2848b08111e1620fe65a3222a0fe16123ccb2ce8c95b12e2682ad191642c5430992342c47d08d96e23ca78ae1963088c951266484d29912245d4b91314140595342a9455f49786716e454ad979372694c89432262643ea5216e0a696e2b88d2b622c31a16508be88f0fa6948b8730ce454899431321271fc5c88f4645090526c119534cb1d49113b019c5fa364193f29e1d4b089e93a0b79068d89d23c20ccb0832640d41e93d2a61e48b4a434a5f49f9452ce274ad8754ec979291368a88da4652d07)
(k 6 17 0x2e447c5c90610683898a2a16442c9894320e5448f91e06a3e8c89122324d827e8f97246c3e8ea29a5892912f02dd190c21a87b2fcab94f2b6be89494d0b21f4a19960b11152624849f91f1362695b24e8c88d26446d05))))))
(br 87
(k 3 3 0x14e09d23511)
(br 101
(k 8 19 0x23655d6324e5e419cb320ca58a326624e28c9989d4b450ce3049a520f43688f06d294ae9051331112169f94f17e23c149452749083691127a718368852455502cc914a4a89112ba16e9e840a661b4554e30b311c2c88f12a2944e89a0ea1222952722241c1fc8293a0b22042747f1228d83f88893a3688909323c44c8d92d38c9f12d0488ea2869e94d2aa23c3d8b34a49984994a57456c1c493a524f48991b20e2941490b08216e308b311e4e8a6a3224e2050506709f4cc3f8a312229a3695d22539)
(k 8 22 0x23e1224e483a222943a8e321627a08d2fc5ed1120a2951f2c6106858858a638cb70594bc1cc4702893a5089c91f4cc7f1051132745f83d8fe2042046d20e0a547c4384d20e48c508a683da2217c5088109a5f89991214c8d11103930c2690b24641c4448293a184275292dc2fc1c483222284439c610a14c288810e248c4486714d41c9989a94d0c22843887b24c718ea1051fc389220851134849c86d0c23a91117e27e2fcb38811220ea2751f1fc2144320e284a714d2ad1b09d20e4f82aa50c1a8fe47c26957142468710512949992925e16e1b43893a1844fa4e2461fc8391e2aa12923e484a18591d46d0ce2241c8451354cc52895222414a3))))))))
(br 100
(br 133
(br 106
(br 148
(k 5 14 0x1161242f87533e0452e4244930be369850b90ea614428991e45893f24a46c9887d)
(k 8 25 0x28627e9184795724e26c6b9431d44c4711274d418d1b03aae28c89387609353c25c5983d31a3aa4a24e2cc988b10735751702f8ea28e4d51922e4952d0ab8c648c204b31628985193526645c3f846ada4940d87d0be48c45d310ea1e43689a12323456d3f04d2cc2d0d704fc9b0d64cca78c63d85194e06c8b82d1a20a329c6d0d728647829c7b2fc89abe0ba14e4cc5182f91e488408e219426c850912fc898ae8f612e1684d1231f45987e0ad85f14e26a5a24c889450bf2441223a91a11aa89251711716343d0ada5a2e84685a11a9a8498a32be11a3dafa0da8b848c6d0b32869691e5c8598a72942442447d14a45c998732261c43c92d131344428310b22c24098d26a25ab88b889a116368b307909a4d44d9a12e22c4b916d5445116d09a564208593521c4308269390e66a4b69312ba9688b07d494168450ca294574853220c2468968855843c82e46d1271f43891324499))
(br 136
(k 7 20 0x8507515d2fa25c8516629ca10f226a48829e9a8fa8984287d14e25c2d1295c41946d13126a4684f4ba91514624c3c89e90a245290ca388af94f266454918aeb2a2e29491e09193d1f43685919452ca191e23453c732662a69396f0e244c9917f0a1aae6ba362b64fc949272461748d97232a0da4c93514f31e60cbe91524649ca9a520da6249292713267cb915357c1d45cae22356d)
(br 141
(k 6 20 0x9e846868d43494ae9910765bcaf89122e4786d0d727a5ec9a8d12a657c8b92727e2945f197286244368d60c65383185b07362c458711a20ec5293f26208c358fa0664fca197e08d2fc9314617e494b9)
(br 57
(k 6 24 0x246248598d714214a2cc851322e6af86731609955c2cc7526a89899a4e07d1441ac991852514b17c4b42882f9325c858ada2322c57f08f0fa2642f8f6172368478369324984c91316c264c58fe11a264528e21665193f)
(k 8 29 0x5744b4b311e3a8388da11c9889307b1432cc988554988ea2cd2309b49c4585ea2a1c45081d48f0adaa61bf1fcae8a79ad2fe104b2ae21e44c4a75848115b1b4388368852842f43b26627a0be5e83b2261044a52d0da2844906d2a62b6ae8bd5bc4b4b68a327e2a65ea323624641894f2ca0be5e9551261146fd3d06d284b919335c2f65e98528653c214a12e2575450bd0ea459329c8b104c9452a2465713166644b96f2c22725e9270b229e2c44990245cbe93523444c2f94a0a11622e8850a9a869e8931314cc2f4574b11342152d02a24797a215572622f6af8a2a9e5c44c442a5a11e2d825d4f4cc8108f04903d4b4b30f619417a918ba4d4af9720fe4cc2d94f26a5a498a4e0992be4543c93112e319351470b35c47524e2f44f91a2ae53c53c3384d2cc27a598b1126a18a1abe262999462a652a4a10a5745893112329e50c9aa9649c7d)))))
(br 138
(k 8 27 0x5294e2fd6f1ae2f4ad9450be4b428a6cc4c8712aa4f49698d2d24cd6f44c11e4da521ecaf81d4a893d2661fc5c55f1ae56d2f2aa4c5572ba28c2c4a898912657c9481b93628c3f95d232928429192ce5553f0d152c0a3634b495729aa9a4e10a4bc1cd274441d457d311314bc91a2e1130518ea2ce14648a2e2656d1133129389394b2f449ca50a333e635194bd0d05f08d04c91abf86314622c14c7508d62c8899729ca68b79332622c5a307f1acda8b38519232aa5cd0d0d6c885faa2171464b489130a2c4998812aa4a486a260c29288b90a2ceae93d13917e6449e826a621644897a10d44d270a725e46459d2317e4cc939ae18654c8889f14624c2ce898e225e9e86324e43429cd73451b)
(br 88
(br 81
(k 4 11 0x4cc6b95d0e62148d88f27a1e4a894f)
(br 106
(k 7 18 0x8511e10a1a227c458792952d0515b41a851d2d17c48c8123625aae85fc9291b534ae9131363e84082452751d310d10d72142e8a512645c8d8a725c55c13649c9aa521f43f8b912712e2f83548c534a543435e504b6a8e43496a3229a21551)
(k 8 23 0x48c24646c9288b17c9984d0d71c456c8d9261ae938a2923344850ce2464f89e92e12e15134446ca121513027e888be44c9992f09a4b43397e1423f89f0ea5c82842fd2546ca509726c4d53114e4345342fd1302895d1f46888121a5444b94e26c44c8514d5b41368992350c5c81c45747f46ca28c9a662a6be84ba26246978a6ada928999474b40923889b0ca1f49283894a4b4aea7a1232864b8bf075246b394f13557c29a91a5e4f43f846c4083b0ce1cc9744c8d0711132944d94f29650c5c92345c2d2af9170ba614a089ea6223694854c7f12218c398851725fcb691922e61cbd89b286a692d14b0ca928a695d13644c8ca4653c5f123071113234974448f)))
(br 83
(br 141
(k 7 20 0xcb93d22e44422e51a6a27abf835abe51c4f58b0be30c2349313525c28e4095d26a44451868a522665e89115d1b44d50d25e54c68ca5a6226a204bda7a0c229a9ca32b389982588c94d24a2f4999692aaa3ace4c40f69aa7a2668b94a29a584929312e61e44fd291352f40c88131643451c8d48c434514b4a6a28e9c957102232c29112a626a515290814f513)
(k 8 23 0x12909aa7217d232a61025b4968d522e28c239452ae434989294bc1c52509aa4626653c92a5e4348d0971191855f17b11eae8af88f4f40a6a2e9a9aa494a089aa5e2044355f04d51c9ea962461aa9c83091a0f44589703aa464883d9464f4499360d5174a595d54427a3689b26a544b895d27254c3ea2214a13523c408994cc13245c2356f64cb995f29a8c89aa222662044bd1921a4b95307d1aa2f4a99474a44d5230278a68c2998a524654c4b90d07b4a55b1394944bc9b04715f0daa3911266ab82f5331725bca985ea5226d5110d2f61414bc8f4f513))
(k 8 27 0x949272ba1f44a46b26a1fc49c712d20f64a4d109935c35d1111123449c5f06b0d11f4970971668b89393606b1028991e2d24cc8694525a574a59a327223d3114f1aa4c453d174fc0e21fc990fa1328994512f26c1f51126a222469694f42969784ca225c49893f26a9282fcb885909a4949ea4e5744d82697245d510b31ae26cb58b8a2654c4087d2ba234968a691e4642652514d4f44cd312ee52c49d5b15b4fd4709791e28226a439aa1ec4c917294234a30a6a265f4c885c89914a44cbf0bf49c8c88d2ba4351b)))))
(br 104
(br 107
(br 89
(k 6 24 0x29c2fa1943d87922e0ac9a84e8fa2149693142c1f52914627c4b9aa18ca691120a0539024bc9a90a1ec3191728444891)
(br 81
(k 5 16 0x4342148916e16e91844ab22669a89194e1629e84ea524c43d86d1224144a8d5)
(br 91
(k 7 19 0x254184b107325a2d94315627c508508da1622188b0f60ab124508952724484f8b9a363f836a2a04d9423990a07b48c910434bc1f48a8b12d65bc9e858a864bc5e8a60c2284bd96f24e0a24544095d2a24f43a92a22c3d86d17a24463)
(br 136
(k 5 14 0x22e2242243908e18c4d91507d1c4b111505d4c4510b11272668592914d29c4fa4625c3d86d)
(k 8 30 0x1cc4490d25a56cb112e216275230ea29c2989f2864bc458931224e416f28e8d94b22a45c2368591529e9995107f14c48c5b2be246a185391224cb10b14bc46c970da2865589127224a0c69193114325c1fc5f11b4e4488891434bcbd23c4c505085a36494a884d0ba4a41449193a50c5589192e0c63a84312f22436905272244710919432c4470124b10ae2464e88523c909311222543f89314e56c2189730e4e44496f27e4d89195349c246248792ba2463e88115627c2188b12213e244850b143448c35079272574a29310a656c1a94327e1bc4c47f086216458ab136244bd073122a884a88521a1f4479260952165cc9187322e46cbf0ea2ac2f4811b41291d425423c6d2f48ba462524f87f15624c9d12708148c319050630e29495f11e4d4458931432143e89125cd504e82911b1341d85f2f42992f27e0e43887f07929c9e8a1a2e2143988914224c7b)))))
(br 156
(br 136
(k 7 18 0xb314348c2e54d29e246898b70710a14f4a795f30a5344492716e1fd6d05997226c5188f14f11e0f65f92314f44c44a5217e8d93116e8582e85993a28c9891b27c274a708593aae86445393a4cc5b9310ca6a8858c89554a43c9450450f24bcae94548c98891a6617c8d82e54329e478949aa0a2538931b429d15)
(k 8 25 0x42c46c928bf2b653c8683d08a17232a5205fa36d290d27aa18c88ba24459d552ca5449385c8949665185296e2e22ac46d29136514214b911221a5384eaba24442cb71464b535052a3628d4d092a7e2162447b14e23c1ad2313e16d42c7515b434988970aa8ea598a68914cc5745104996629c3a87b13e23c4883aa465442cd332361fc4b93a2162aa10e1450b2fc5390d29444cb73540b360c8d92f1564fc9d33a5741c82cc9d2446552d14e4344495922a5347910b286216ab95b2ce53c3551328a4bc27491825a1654d330674a49e85c43f8a256ca70bf216938059204b311e4e9461aa4d8b72f410a1d459a52294a6836ab213a518a70b727ca1))
(br 163
(br 106
(k 7 22 0x48c999622ac3994f1262fc17e938a72442c499a262363d8588ab27426c970b887f2fc4b88b2a21ecc196729e50c558a72940b39365149087f0fa4356929e3a87326646c8985f8ce5e81b41689d24c9892314a2f43a8b20c22949693f0f2244998972624f88f02747526c9996615749c4787b1354cc3f83fa8624e2949127e29a988295251b448d2d17f46d0b04f90b24e898ab11e244b7)
(k 8 25 0x10b0869360b75ec97a4612f49d2950c8a88aace0a2d58a28e622c2f6b9a964fc49c47a660a6ade9192753c1663aab609b09b494b39350fe4cc8f0b253c8692127e49c828932fc2e28594e10d14c1190b05317a489230760ea3585909283a88114a1e8928fe4141d91e2f45084792a1ec4889190d5744b8ab07f14d430e60a724604948cb120a24c8f21617c8a8c649c1d4b746c46c29a1fc36ad248ccd90b2fa454b714330c1c45c9261362945585b92a24c57c652162745348aa4a0ea3c892a663384cc918ce408338a55bc28618c5c88b2dc5f8810ca1e4910b72f41268d8b71024a43e8a117a295051452ae598abab6898494184529270514544296e0a24996f0854cc82a261368585ba9e1e4ad8b310b2749f))
(br 153
(k 5 24 0x918544d52b629aa59232449895926a4144487312e4543e8a114a11e5893d14627c6186a9660b350d27)
(k 8 28 0x56cb78244b70be4c4a795b16628c49d155c456d2517124a444968bd0be8588a8fe1722cc488d609f44cd50a52529784e91523c3551709d2fc286b8838a2a216478a30ea1cc238631862525b8a146c1b42fc979254a42fd1b22a45c518a518623c9308996e2141e53527e42c9895b29e17c6a8a313a5884b42fc9324646c2e475244ae84894217e528b12a21422448d95b4344b42249196d0e628c4b87d32259c618a10fe56c5f94525a9489314a3682e4589362fc6704b94f14a54442cd50e63a86a97e30c1d8a32742449f0a54542961b44890525a1f52922a524274d51270ecb35543544c442d2926a5440eab3a3629430cb107545486aaa484968499462529791324a5388888a84d90a4f88aa3645cb996729e0e24783a92630c5e85c85293e598bf0b929c09b14e30cb48a52a60a4858eaaa88f22a284969272264949d1464bd3d)))))
(br 80
(k 5 25 0x22246ca38d62044a88891a15c1289d0e6184591da29c718b125e494518b316e2944f8d7)
(br 97
(k 6 25 0x4c8632cc5f9510821845383d24212c5889ca4a246264a187512e338162478970b112d470c68d84b92a14e3d97a4445195510a2dc38917)
(br 68
(k 8 33 0x2924945041051b44696626c2888c89227424e4da824ca7213126cb496e25ea788592f24e1ec998b31d416e9caa245c09b164289592669c96f0828984c94116e5c81e49791e5889c9270b10da3a896089a8e2944b9152464789d0c216498a360478ce4954329e44c8da4209750c3787b0fe22c8d9330d607a1147691721615d5351305126c44d1509b08c4b91e56c5992212516e12c5589d11644d471131d43f91b0b61e495090a3625c4d92f08f4e4a70275492dc8b813cb10da1bc5b8810c25fcb688b2a24841343d9490a20f61486f2444b8479568d80e446a362525b89193a2ac73073286ce8859232662f8465331411cca694311a08cb692125e14c5889d2642822c4992ba1749886f0960f43c9431362444e9151561fc2d92a066ad81990b2b654c4c85311b1fc46c8b12326ca70990328ce4d88b0b625c488ab22e1ec4304d25e254908a72ccd72f48887110a28caa89f)
(br 79
(k 6 24 0xb902f9721c49123635c17c7d0b75443c88d26627e3d8999666a8850b92643682c4d72744b93d1c64545290b)
(br 94
(br 107
(br 89
(k 6 25 0xab94e1cc2049d42c86885a521f4b68269225049f92f24245c13a2446123429d19264354929364d4265431da5448a875)
(br 88
(k 7 25 0x46c4b87313627448c398b98564a4a99430ba0e6928390fe0b6988ab1360fa4881322a2464e825c491021f48a8c64781cc512be26c8c94f2b650c248ab45c48d2707312e17d3f1330c60c64b8652a60c23983197e0a23e8351562464d83093223c0e449c5f0520c64b83e93648826c972740529190b12e3c823c5f45c1f447a326a817c3993229607a9891e5748a8a60ca1364084d8991f443)
(k 8 26 0x7f0c616d470ea4d44687d12a4cd230be5349895106301ac3ea924649118b49454c7929e50523017c7f48c9508d13918c4d82b29d0b13325218d2f053a4624629e48a1645c1143d0a72048f06309b1ec9093109d1acb793f0fa4bca896e2660911575044d12a45c8c93514b4c44656f1574942f89ca6685927156a18248612be2982087d12a4849f8e60fe414a092f2424fc504a74f445c46cb393d2962dc2485f0fa184992b649c4e89514e14e9f9da14e4cc9487d24e234a188b033244354951363b43992113a4b829a2689548cb386d2620d42dc5f08656d15)))
(br 156
(k 8 26 0x4342924d91950ca58532e61cc4b91b11e54c2b676a66262b386a94d44c11a292322ab93f26d0b0b959c99a461da26426d3111456d2f0d894526c7697b2264ccb392f17c5282751311323c529311e456c7689714a4c497a9e2462621ac48c8c9272643c891a368585305913a5444586d07a12c631234bc3982649d44c246488530da4c48f1da2869297e10b0ce21c990be23419c792ce0bf0b63589721a59c4692f23248c910671325184891e54419d3107a17223c6a8960c24c48988f1d47696623216611b1fc4e95f2fc912822624a499ab61d4a892f054c8f21651c9487b1661849988d236434912b2898489732364bcb38290765188da4a2265ba2a1aa46c238630d608443923136434948a3065204a7)
(br 151
(k 7 18 0x17512a13209524459a2a4d54728635416f23ca595b24e489360510861d43985f19c9f8478a1a46354910d5246988ab84c9224b96228e5b88a94617e274255152628d8505272269e8488a0816a8e938a3236948318b30f653917)
(k 8 28 0xda0490da274469aa918a691e1f42c49f92721a1f4a18b719c23c5392725c988a522a0b923c8593122a2944b8a711618c7908596252ca88338c65849087d17e1649387322a4fc308d514a8d84e86711a3d80c2928ea49cb312716748c05314905942c4587d10cb393f2964d9aa02309d10c3d91b27e59c3094b21a60cd52fc8c848cd524e3f891ae6a384d94718c2fd4f02189d26cb706f162518318a33b413ca194b12e18d331334545992223650cb390d2622dc455291da484246494a197e2164d88b03d97e8d8478a659c76892a2a2dc2954f12e1cd47055d2542c9093d2824649991529e59c5188d1da598a72648b84d943048a2a8d8792824844a4b12b603dae2489aa22a538b30b949513))))
(br 91
(k 7 32 0x5103581352335cb6871144408a69160a21a9712aa544518a187f11e1cca78be0e2254972c40a2a3a261471224a90a1361cc518670fe28e479512e2434b912d4e42147b0432263682549b2342529181d453d2948caf9624e855d230b112ea18a30fe44c369394bc07d13a589ae50ca88731462ac2388d12e4e51b35450ca527a26471915)
(br 118
(k 4 13 0x4ca7254c8987d1662544888f13a28c8d8a5)
(br 81
(k 5 15 0x1551234e45544a92d07b29c2d84712d23c8291b42c45d0d16257433893)
(br 106
(br 92
(k 8 22 0x8d85f91b42c5349681d48d0711350b08d59c2357f0931745552913312c7b09123c244a72ba2aa5883a85889c8a722e408ad92a1222c848a669697f07523429d5d48c07516448a1627e9488f12d2c4aeae2162162a398d2e21649c89392645ca892f2368684689121616c1d5431561cc3f89c8a19224d92706b2665f842d4d44c42ca3943085ae2604a0a9a49c9f8ab56c1c45909b5740792450b2ba2347b1474346d15b14d25a0de86a464e44686d19c19c0f24450b22649c9a89511a1646d0a716c24896afa5049094d0929272522546d0c25f4a09352424bd5102048f25244c9397d2422269689329a3a89504d19d3308d2168b95d127434b3)
(k 8 28 0x9a24e0c61cc2586b8a21ae4da4621a9896209517c2787a1ae478590da27eb8810a4c9ae44c1783d0e61c44785922212d5509909935c9d10b2cc214b08f622c5588711313a464bf95b0f642ca50b30711ec4e85d099863116434991e41e91127e2163687324c2824c4592ba0c40e9490a24353903686ba664c42749349c3988711626c4784c4d75fc2646107d254274591334b40b29c94a28e2e91121a0f4259021aea88a391a29c1ac204a708b05f1f451d1307d29ca583f94a2144cc8114313cb10529294c417c9924c174868f61262524d9672665e42082926a36824c6d2fa5b43f83d10a174a88e211624c8d12311a11e42c9f8e20cc3f8919364e82f8a38fe2143784d9022945589d25491))
(k 7 21 0x16210a4e882817ca596f24e8d91a5749690d0ca09e588538da1324e84c9c648835a4a13a4784894109125259c4994d2ba234869324d4205051294f413c2346d29c2648685e27e1e84692311e1444895d44448c671234953908d91a23c4b05106d23c95))))))))))))))))))
(br 105
(br 138
(br 104
(br 131
(br 100
(k 7 19 0x2ca5ec358a50e614a628538c21544088508f12e05f1b49f92f24c5ec8f92a0da5284aa3a14a519521462e8a0a1a08f94612e1785f30c539120a214627e3790e47c17c7b0e61262243b8c5214224979130de42c628ce0fcb50a90a909929c6d1d41465a8a70a314c3587712a1cc1f8830c61d4478971323f8259772a621c868b522617c9b88911e5e8478368e61bc9583710e0a34a53f22647cb3)
(br 142
(k 7 19 0x12907d2743985f0d63142de56c7f0be5583d92e1564785190613a5982889d126538628a730c2d4b70b318619cc689316e2ac368ea09d09d194a0a722acd584ea421665a8690da5282f6bba728f84fd290a35bc9791f25425290862a5e23c8f8948da14e618628a24b4254b517b28ca9)
(br 149
(k 7 25 0xcd8b295551ccc93f2e22429c86909d1e4a485ea1617a4c8558a225ea28909265a4968a910a0874e49fa9a25ea8866c6d0e621c3f8cd0752a4218590c22ac338339660b26290d0b31741e8b68b499a2d2a997d0c24fc690952d45145a9023362d4bd0b531a5a45b88732658c558b317a25a5214729451cbd47c11e598a9a5e47c5353f1215f440862a6e15611e5496e11229c7f0672d511)
(br 156
(k 7 20 0xa08515472e613c5497f0a34fcc306742c282a38371fc19c8710b252b189fab627e58c338c32ee3781468597a27419d4719a4b45dd4d52c2626685aa42888505771868f8518a5861ab6bd8d2941186a29b11a5484df8534bc16a5152f44c10623c0eca31665e98d0995b40f45e99a102328511262a43152d12921422c4996a2822d4a50c32d23a83c87b11642c1fca328219a2749909d30c2d4a531a14a5156d126b28598c344459)
(k 8 25 0x2a690a5e0992922f41d5531532948f0bd29aa58b186e56c13d3f0b30e6a082948f0fc19d1f0731fc4bcb551c5a45f13725e17d110a3ac646d770930ea4fd0b0a28de2f2ad90d0c34dc5bc8f0fe03d0a2194a69712de2143c97b54cbf87f4bc274119462ca4449894d24a4dc73097ade504af837a7e0dc3a83f2fe524e39252cc2a6b195f24a17c5ea1627e42c2f52f12951d9f051a7e2984dcc35dc28e618a51465fc3797727e8d9062520ea5acbc94d2921fca5aa6438a089715653420c4b8ab25a28c598c516a21d291634dc2052f0d20b25294b14719c2251f05197a3c91112c51c20d2f2521bd13)))))
(br 136
(br 90
(k 7 16 0x2249311d0934ac3f87113a4d8348ee204458409661374e44d9460874aca707d1020d24e4850f20d2388a687929c9489d05328c9f035a3e29c578871362a4498b31125589b9732361ac538690f229a398c1a3a236ae89496616629c4f89b2faa29920a227c27c69146474b7)
(br 84
(k 8 20 0x5130c144c55a429c790851f43a84e96619a558628314cd1447105123c14e598a698a1f44accd1911a465121252166998c32f6514b893d5f412c0924e84529a1b483085906224438ab10a3a8291da4f5550aa98a30d1d03e82a2fa19a34861194499652ba5349e84d1692148e8891da1d43c93e28c16c1060f64998a25c4dc751b42cc610478da5389b1334745199212e2248e93727a4c48f85114622c66847ccd11230ca711e06d1d43488f27a1f417c51214b7)
(k 8 27 0x13e132614b30521e43884e8691449c827c993343356f0af24c25e959861661f4334af23c46c9b89f25e17c398870fa26cb195b24e1668587b20c1ac20c7f2dc2724e86d19a1f4a687116e5243d02f966494224b70ae1243f8ed0c23343c8c30cd23c458930b326c670918c52165991b23e5bc9b89b18629cc906708f15315b1b4992925149e966052b781d0991343884c8f60da438368368521ccb71da15e1e87d03b274076599372661f49586507a4082e89d26e46c3f96f1121549f0c914429c9304c95e668ea16623c3887d1023b44e8cd09913a4f8830cd2dc5394618a46c5052711e1b45187513916e578ad93358c274b312514e3b44e8f25589c8a70752cd1d)))
(br 141
(br 142
(k 5 14 0x2d5312f21aca88aa8ee16e8992914b4ac5249791e276b98275370794acbd04797d4dcc509ba9244cc9)
(br 118
(k 5 22 0x15f29a4dc49847a669c88315244c8f97f0e24c4978c59461f44a8a514e4ac55885)
(br 100
(k 8 27 0x5eca990d1124c4a747c398670832144981b54514a4cc93a5e1ac4ec24ca959c8988992e13251d4914714e1bc3fa162265143c88121a2242a48f12a4f849854a6e17c9889f0d63d8a287f26254c8583f86d2fa43498ace5788987b2d427e1fcc32aa1c492885272524b996721a1125a89321649c4185295e5180632d459d692143aaa254c9e836a8a43423d312724cd2b0a692d25eb38478d643523095226126264a994512a2a42a48f14527ca495529620c23ca70f614e618a353444d8d24e4c52901b53707b44caf23e20cbd)
(k 8 29 0x752c25145187d31654486a6e2d4aa8578b396d2aa334a28aaa5e255370d6276292a3a26167524790afb1acb8b4ac22aac5859d2d544555730a3a6e4e45197a112c884496aa689b94916abf8554bd5f40a25157116a1f4518950a8a8e634a29332be16eb38a32aa2729793f2ba5854d34217a4c97f2a61e51f04e48f226b88b21495c46919b171312529790b24e4d09450d21e4a48990b563499a563223121b55113b5244e8a32262924c9231556643c9020c323c5b92f27e2d2ca85b8ba2ce3f89f05908113235a261864e823c99314164629561dc0ea6688313e2ac4089d2fa13e4acc5023a56618958c3554a712b2d2346aa85791eb984f8b4a56274b509da26968be92b0ce5e82dc57a262d44793912620c9f83494e30d25146948978a71064943d90b13e4dd31))))
(br 146
(k 8 24 0x18151c3697d264514790ae0f22cca68919332765249097a20c8f0bd6c4254a3147214504a50ed0bab4847cc58712921454715e28c4293a09951c4e8af19a66c1d4b71465a4ab03796e2cc9b8791da2742cc2c97a0a247885169544b3a5616e2924ac8f2b62669b94b27e5fccd93123e28cc30a0aa662ccd8492a21a46196126e634769474b459c4e8b318623e0948586112319cbd10b66c30c44cbd4a4c898d2da19411e4e8ea1664293d09d3b427423c5e8a24dc668672ca2ddb10bd282528a0a5a9c82954725627c5592614614747c6706b10a958a706927c5987913a5a848ca31230fe51cb693b2fa4cc599392924c48f13742c4a8991371cc4b4a697d16a5b49da562ba3284c8854a428d2f13344c47d270bd514c9)
(br 147
(k 5 15 0x1662d4bf9610d61d4a394122625656c575370b547c4a50d0f2504648931da3154d0b751499921)
(br 151
(br 148
(k 4 15 0x44cbd8bd16a2cc6290d2964ccaa953262484648a3)
(k 8 31 0x2f411f2d44296d126254b18af28cc914554c28c9d1560b314e2544286115e58ca98a9324b691e27214e918ab16a33e57a6e0a747c4b086a7223e5143f8b323c359332a62a6498ce14a2722a4578b32da28cb18ce90828c5a8ab4e426e9c9862bc5996d12a6249085f2fa1a45484b14e535610a70c90c92f4a9a72214b694d0a512129a16cb59532c69c93b4dc4a899ab63a814e9d87112a1ecd894b25a24c5a95b13b2041c4bd3244e8ab0c91d4324a9047a76a284d8ce66c23c9caaa2a6a3aa213928e5c45993d15e56cbd8aaaa23a96728212cb196e2722fe4e491a4212c514c916a4dd2b0b70892d4a28752562f4998a29928981947f20c23ca89210c328ced0a911f27623ca39850a21d43c93316f276bda725f4558691372fa56cc90b54f49f864aaa2728992b1234851d04c8c918a17a558a296609514e4dc6d156528a905199244852a428f823ab093659cb584b21a3d84d96a4fc5b8af2c620d31))
(br 156
(k 8 28 0x20426d0d04d2be2bc4390b2524e83b11e11e9b87109b2ce0ecb989712657c9988f23e1544294e0a629cc3129514224a919a2ac47c8e97a13b1024743193347c2d47718617a9f88f09f59c438af15654c948fe11e418ed1230578e623cb194b4dc59c8f9732261ecb5a6628c23c7f11328e57ca58a38fe94829d1f2aa9d85a5294ac2e253aa62ce48c2cd1f14a5355b12d23e1549092b27629a949131941dc4acb314a0ee2c8c317f2f44cd6b10628c9d05b037166ad8958a661ca39732661fc1fd1342c5ac47c672ac08f335233b42feb391f0592f4628a39061946495327aa29320a70aa28c269310d625c958491662949914d0a4514851374f48682497a05f226668a510a338398812523086514119a1e83f89f4b427c9186b1462ac5390b2d4504a38ab15e28ca988fa2627c4b945252258528448a51d4a90651522d51d08f27e4ac9d95f20cb7)
(k 6 22 0x67c11e9ba460f42588315656c4f8a327644ca292d1131fc2f55107f5041d51d12b23a5a826e9f95f16a9496f282538524a8a6e4acad8ab21a5284489fa824ad1f))))))))
(br 100
(br 136
(br 98
(k 7 16 0x47a92124398bb0ad11a124c2893033a6e4296a0ca2b4590ad15429c524ad23e8d856a5212e09325ca708d2d425c850e62ec194890b50b45045396636826c5989f11e29c8d23a2284b85686d2364bca493d2d447c9f07129c9983893323c23c4f89b26621c2297d0ad18c6912f0b54dd1d08f15a45856833264a9)
(br 86
(k 8 29 0x368a9ae24c4978750c74ac9989906191e2343a8a715c23cc296f62c33895aee0dc25a3e57ca48a59230ae5bd0b13623e5993f2b610b28d070890a6a3e5549896324629ca296b5c416a318da0fc9795f1320594947508f18699836a560a611e579772665bc25a169b8a982b856c93534c192f2be9b8990ea26ea28c716654848c618a28be2bc4d91e27c23cc713720e534af8991669f8a2a5e1d85385392523c23cb308f4ac24c5985911e838c3a5e11e24c9b12b31c0da8392f30d2917b18729c23c23c23e478ae538538d6b893308f186c192f13311eaf829d4520c292448970f6214419331869484789599a47c4193211e4cc498430ce1ec428971525544197714616415d1f1323a84788331d1b0a315e18b5bcc71370ec8d8144c75e44dd291322cd27)
(k 8 30 0x47cb524e23e5488d1750b511a3282484621c4bc9b86a146ad80ec6d30a2e88fa4614d47c570b51122387f08fab608ca088b0aea28aa9314a4a711b11a47c448654ac4a42524d95d2ce5a8970fe83846c2d44d86d4fc2e92f23e2bc4989f0a922ca725225c3d87f13122429c8d1c44c4aa8990ba514668e623e2244a47f11a4283f8b203388a1a4388312d49e91d23613236897129214468d61670b791a2a42fa3630c6352f1671bc28854a0e5388509195e358234c347c29c1b45d0a24a44f9125ec8591e08a1674cca91121ac23c6d2f6174838850b23a85384d9321c42b8970f62342c8890ea214478ee11b0ec4689f1162244c48f8af13e5143a9525d842c8f92b12b46c2592f136574a72f2494a088d88f30c4297b1121cc939061321cc478c281746b09a1b49917653454aa60da4cc1acb54a441c2f84691e5391d2cc2bc10aa688d2d4c7)))
(br 152
(br 147
(k 4 7 0x1472162cc2644da5e3149492b)
(br 131
(k 8 23 0x14b57c6352f17a2ec29c7f19a2a692847a3e15d42cb791f0de4751b051a7254828d2f32662ca495d24a59c4b866ade1fc2a69794924a3343703fa5e4d837aee26ebf847a3e2168d88726428c9b91b1764745a5470812368f9b112e61857d692365fd2b0a593d2fe5f55332a4b44f55d2ca5a4cf894aaa252a891b1515244a51d15d21ca081cc7f42c316a996314a1ec568bb1665dccf83f18657c9b86189ea384096f47cb5092a5250420494951316605530a324a5045d89b4dc14e519521863988d93714e12a8e94125e2f42a6568a34a442d672d424a9491d28e4bc4d94125d3f)
(br 89
(k 5 15 0x14514e54c9f86b1324cd1f2d62ecba8730ad4949490d)
(br 141
(k 8 36 0x2d420c2d4668b890d2b46185f14a27ce989508f20c4fcc5967106bf85a8a91c42a4d792e2ba30c2929c74d2d4ec1c89312d0fcc188717a27e8584ccb489347c41925346524204a305d2549690b28a2d4990ad11f12f52c6194e514928c70872d425e5392611e99a6e047cad4ec832ce5149988f96a6ec2f8630ce2f4638c310e68c8587312e218b3853a5e2b817c2d53b07642ca71063f8b383b1861cc1fd1f15e5d88f89785f2b46b14518e2f52b095346654296a992b346634979b12ea6ecd089559c2b4832de5f45ea5208f17325e62d6721a2b4a72922ba418b4a6e2d4d186b25642c2b52931442c579590de2d4bb8871863d89b96f2924fd1d)
(k 8 33 0x54c47a5e5a428c448bb18a5553b0e228a40866d2f544ac91d056a3ea39770afa3e5a4b9ace4b447d392921cc9490d1712fa564d896915368c8e94732a1cc4399f3065dcaf98b29256c574c72ce4349494104795a30c3f95917a31c5d8732924a5251372bd4b092a3e5144092925e9f82a6232ae9394bcb394115312cb49450e231cc48619532ce6c54b23a4fcc597747c18627cbb8af2d257c4388f54c3985498e4748693f2b2254a08c52525257932ab789baea116494c9ad614564c438970e662cb48c715e30caf91d28e6543890d2525d4b593f4ac56d63062a3e4ad33)))))
(br 160
(br 131
(k 7 31 0x2723025a8952d229c71cb7951126614aeabe5fcaa8a5a7a4d8cfac621a968c31395dcc58b78c65ac4c84aaa65245a5250e62be85897a8e474438978a32ca25e9c8adaa25d4a698f18557cc1897ae65548e98b24a654c388f2925a4a9a5209b2a63144495d0972f55b0e62945d8a729273cb58b32165fcaa94b23e9f89f8d5a5e5ac8e9252ee23cb49534dc4dd13)
(br 146
(k 6 19 0x19a252b38bd23c0ce51a6e15a2487325e17a2d51307f14ea2844c5288523d5905e95a42c4788533a6384dafa0921125e9660c726e5d46721644cb392f17629ca8a7a226a684788fa6e4983989349c47c538732b644d2d)
(br 147
(k 4 12 0x14d13b47c4f94915e26ca9945166204398bb)
(br 151
(k 8 27 0x6914a61d3b0965392330226d1f05282553b28c9b94747caf89dab2618a6ac6047ca34349b9365e85395e11e14e518852cc26ecf8d615a4dd13029c8f4ecaa9812c644cad83726e6288f82485685a2f50d10a5a858d4d12328c898ae08912a29ca31326048988518a4dcb18af0812d57d0a74cc22c0b547ca712a19c368250b24097d0f6334428bd0811fc204830a74dc5fd130ae53435a8a1665147303787b2be2144087123c5e8af0aa20c3689712a28c968b531c11e4c9261361c12a2674be92d2bec290d18529)
(br 186
(k 5 15 0xc2aaa4b4ac97948c2051918e26e5a459d3344d392ba27e4b46d12a4f444d49)
(k 8 36 0x23d1f25256856a6e04c95a174a888b22651c0ba86a761341c4552ca8f93f16f21a57d37123464a9891a525388f829c47947232568872ca1cc5793f2524dc4d9120ce8994533447c4795328a5988fa5a21a28ca994a11e8e85a88a11316a4dcad29655494840a8a48c9691d27e628898c52f41674ec3189f47c9498e0c726e57c890a70790ee57c4b8448ce14e26c9f15e112378868d62cca29292b44c8730bc8951872244da3e31c3891e5256f09d92364d1308f9132b46393f27696a9a0810e25194734627c3997f27e2bc9486694e5144b4c518e3f8bb0a690d2b46389b1021464c9260ae1361fc224a321a1326288f04098aa2a7218a968bb15b24c638f61394dd6b031d3744c3794b42c2163145a90257c528451134b4a2823e6385b1461e42495a15e3689328a4a439a9a2544389927a428538bba3e44cae8c50c513713944cae9453525e42c8932322ccad23c6156b18e52423a2092a42d33))))))
(br 168
(br 48
(k 8 19 0x15a24a638b510a49c4e4a304b4ad10e2e28594e3145ea36096a7651ca9ae2524c31653344955d030d2f2b44bc5951b166519470c51fc2ba6198e186c1896a4a11e654cd10e8c89e84d92f1864dc92a72334ae88741c574958cd10e44cb484498e2d48388d12f4f45eab225a3357d09c889af68d96916a1cc9e95b26e0bc86d30c5a95a6389cb0e28e9284ad1b57493854a0e2f54d0b320e62cbe92723e4ad1d0519692364e48595a27c638b30fe5f424c24d672d42b54d0b52a41365a4ad1462cca703a9864585697a49d29)
(br 40
(k 8 24 0x25212a224a693d26e294618bd18e47c8f0b52145243da4a14e4593909f06b226314b50b547c4187711e24a5354518b12917a215452e28c89c9294dc1268c89f11e2bc618771b42d52704651f2366745e90b5c4c295d06a49c948810ea164a48a90da1acc7089a3661c9295b2f247d692b4226a393b18647c1d46291f16a979752d6524096474852d60d43587716a4f4a9a7216a53889ad21fc9b06294d2d4b4862a6e4f44e59d08f4941bc5a85d0fe4944a93d1242524d8ad23625c478a5152b396b1675e4ae8968aea3614a479375242d4618da47d07)
(k 8 25 0x1e41ac6396a20c52cb594e14e9c89792914e4d88e9296742144da321772268d87327e4dc29d075549382d53912f46cc505395a28c4fd0b22c4dc92a3e0fe14e0a718c1f91f09341cad0f614e5989505c5394a58717a5a86191b2aa5189d92b20e49d6b13b11b42d790538f22bcb392b22651c8596b08d2a4c38850fe478214d1a0e368bc8b51712f220ebd98644c9386d2d62f52f0a30568da4dcbe89529d191390a92b4c712f16a16a8f8a72a65248591625e5ad4520446c9c8c525225251c4a51b4944e58724e47d4d02b52f21628e61a322155d)))
(br 184
(br 64
(br 156
(k 8 28 0x8690b0978be27c8f81a4578630b48383f19d124968870ca1c49e94e2ccb28cd26e5a85e4b31d421a8f89325242c4b87b10a1d4b588322645847c9f15e16a5987510622cb591316c15e518b313247823e46d9530e1ac9e92b0be24c4f96a1ec4588f2ca2144c8af0ea3347f0a723e4d85a86294e5248f96526ea285a98e0a256c5191f1162649d863092112514a70aa214b287508d26c66c650ad46468c6b15b44c47c478cd1042b5232925ac1442490d0fe29c9e9130d2104328b511abc8468670f623c53897152154e298a6184c8a31162b4bd)
(k 8 25 0x634a7057a36948cd2b22f44681b5192264ac4991f18a2f429d1b26428c8caea2265ec8f9376549e8d888992b5e54913d0da428958899863145b13b19d51c9490b13e5247f11308d14624c54a3663831d4727612aa4b122363880af5245194726e1ed672165fcc495a5749399d2b6314428990ee2cc15a8d8bd11a49c8f90d27a4b4ae99d0ee314599892fe9596a1461461bc254b50da5d44287128e5543f9874a4a593d23e575071372b2146a495d21615a5a92b12b41c639455ac48c4ed1f18e514bc92711a2d48b))
(k 8 22 0x16a16b2ec9510621a47c9b94d2320dab594e20e9789492625c57824caf23e19c3d8831522544f8971320ecad06125e4d84a48f8bb16a539190e621c3d8920bd4a429d0d23e464628fe2724285a894ad22728f88912e1b49f87b26e1fc4287322c1b42d89313e0da5788f8fe1bc948851362f48f0979166382d51b24e48c83895232264a692928c1ac1ac4b95a15a5397b0f628c15ab394941c3b88311e25e2d448d6925a08c5197b2764dc9f93616ace86381d53f2b49692f33a4dc4fd192b223223d7b1062c831a9d9232b49ba3e49d25))
(k 8 31 0x13725231c9e8a496525a554a287727a5fd132b62344a91f10e26c3f8970af27c2365697a25e5188c96613644c8da4e26e46c8f92b2fe27c4d9752929184a92f0a298d18a8da52236aa897a3e2ce2b5491294349e88d29c17f51d1b30621c4d8b32b644ca4ad615a85830e9fb364bc859132fe47c9b92b2aa4f4a384caba5ad0714914e8e854d07292624ce93d2fe5ac4294526648cac90b12f44c8f96a0c33123a8af11228a2244c94e104398710ca314438b38aa2ce8693d1832344cc4497a0ad5146388713e2cc5e9072ce2f8b391320e20e5388d1465245e96a18728a29851ad65e4ca86198e54c47ca28b5236918c191a16a5e8b305d21d930a71932d51d0c313624c2b4990932d435856aa62349e8870fe2f4cd4e44a448c8985f0962344185313e4f5390fe42c4b8870ad2f45185694e49c8b))))))
(br 84
(br 136
(br 58
(k 5 25 0xcd29c258530be134389370fa0a42cc8126646c43826ccd2bc468490e61944495d1562ec638b7)
(br 118
(k 5 24 0x2b8be30c3d91d0e625c47c9f0da234ca98304721c4c89d0b22bc5d85d8fa20c948949661365588f)
(br 102
(k 7 16 0x3e83c93a56883986234126b590614e258a289d61c2b4132c398628c5589b47c47c670b70a72b48f05695e2344395b1461465a96324e4bc618ab0f69984c8b216a16a5a4c323e1c44183494e09f16ab58c32642653312b5f44788388f07b4cc23ca7194c5)
(br 90
(k 8 32 0x24d9b29a46c348c70da1f45f5c494862956338448e20a247c319294dc26c25ead92618c3e8a31bc11f17c7b2dca48870144676545b93310e112a693d2faaf862815c7b2a65bc9995f1461f43c95a1784485ba0e10834885102228498ad2640be458932364dc4d93314631d3f11f0ad23e4cc8d92b3144c93e42c1c43e8ad2ec56c5d8892cc2cc2e28f85724c8d05d9662583484585688b18c4748708928c144b720427c650811142483188b23a1f44391a2361784986315c0ae58c8d0caa68919360570571c41f8b32b69f91f13e41cbb1950896b4af89f047534be89b4a4a7)
(k 7 26 0x1861995ac33a8abe94b2a2524e29212724ac21d1d040a3a22826865534ca88ea662aa1f44eb7231c59c8ead204ca665acd48590e2be8c595613e4e83918e5353d09f07d2059102d1b45a45a4c30a7644b589fa6e41c48cc9a5614d27d670492644dd511445a42d88f193264535550fa2f68e89b18e1b493847d674cc4595a1552b41454d38a0caca92112b4f45547d0ab4742642fad231c29)))))
(br 144
(k 7 22 0xae84bcbd2726281ed2f30c388388a50be5744f87d17a5a92311a17a51841c4689f3345a94e2462645a88d59428cb32662f2564b488d14e5f45aad611e25eac95318e62cb59372529d83152f2ea2743888f27620c5793317629c4fa3a1323145e91d14757d13066a5223cae8a517a2ecb724e1372d4618bb11e474ed)
(br 148
(k 8 31 0x6d1131361ec5188512a5f49b9072d429d551662245d8539861029883493a18729c4189b1764e416a9889d41c5993226e20e0b085a4096a1b4b489926225e638312faca92d05a949204cf88528a5d4639b13426445d89f11e5a49191323649cbcb5a14e9c98a12d2eaa888513212627d791142d425e6289316e41c4d9022c23089f2d22bc479274742cd4d049c815e4164c31d4236b092f26e56c898951122ec9387529a2ce4bc61256998205330692d4518c715e2dc4785a91d1b42c25a9392a241d2d133274a68751c441c518b0ab62bc4793722618ab89510c22d4bd11324613628c4497a4dc4f8bb24e474959712725f4b49450f21449685799a30ced)
(k 7 23 0x1165688f06d18e2f64c94520499847d1b0812f49684da5e5c4899392cab088d9391045849317629a598951612d25384c8e20389322d86d266514cd10a09b204a307502d8599469c951316564a682da6e49c8995a4ac4e445983226564438a510a255330e6136668ab0bd0e24bd1b05ea5e368a69767688d89b93931493863a5e24c4a89994e28c2164c99a2cd3109914e2ac639452ba2cca8889102294b7))))
(br 136
(br 58
(k 5 17 0xa28765688d91a6696925213e408a309b24e5585dafa14e578890e6554328b3)
(br 102
(k 8 34 0x4dc791672564c44f94137228c3f94e42c4ad2711b19c1485111b124ad9290ad41c9c84f8095a48f847a4224e558568af26c4ac3c91b20c53571036a36614908ab11e19c8d02348f4849884d0121e57d07f0ab2b4b503f9632465392913e28cbe9410ce2bc5a88a16a3984984f06f2745789f0fa5f4478970fe408618b208f4dcb491f13611a0c4a712965426cc30bb20c1754129a252228b88418b24a57d10218649c4d8592b409a4f87f0c21a4378872421cc1489b0925248d89f8d61c41acbb2d4c5)
(k 8 26 0x2249b23624c4e89b93e0710da19c692b44084d892166be87692b1fcb50fa1644b8550ab0ad8b25fc9d13e1fc1349b24210220e558712d44ac24a922ec07d1c52b20e3984f8ad8fa26c3996613919c26c9f0d64fc5da6e6284d9270fe25c2b4ab1270e6234568ce1042c8550fa9284f8599762743889b1da46c3b87d0b24384f946035a5655448d672361369b96a1c42c87d2bc26c25c56a0e1dcc3026c299070ca198bb09d124c524a2144395d24228c3c86d15e5383788b13e2344096e04626c9087f0da1e42c88716e1cc6191e0a7314478b30d21fc3988713630c8d8791462dc83)))
(k 8 31 0x15a504810978f2505312e25a42098a2bc2f45904495a3685e8ad2cc29c4191315d46c9b9712fa3085393e0628612b4d88ab504cd9710e62bc5984131a1fcaa9472565a451d1b53446c850c50c520428865153294314490c25b44292d4e426c710b329a1c4bb1460712544da4a1663144991328a27c5d9391462ac5396d4843a89291326e15a8f96e18a08f2265686716e28c5d9275042ac712b229a858a394d47c176928e624a5349ba560e24dca2856af61b495a3625644d210ab14e2b43a92b21646ca48592c29c83988f2f429c4187311e5846285d26e4845e89b15a5c4a09394c4cd08995e4c4518ab0bd46c9788115a0c25985e94a214ed)))))
(br 144
(br 136
(br 118
(k 7 22 0x49c5494616a48c710f62bc3a8d507b0d54e4ab87d10e44c4496627c284910b32ac2cc9912325c2c66a8730b21ec4c8610fa564a4889116284938d10971495a4284a732227c9e8b4a3e23a338b30fa30a82882932548284a90f66184e4911fc264618b32d42a4ab3144fc958c315e58ca487313a49486862a4e5a42e8671564dcbb)
(br 98
(br 131
(k 8 28 0x1d47f2ae5aca984f35e1bccf98f15326e256aca5e26e9f93509d5543d9452c2296264a29612ec2d49ca3a25e514c2a460fe8985c9aa0a72644489d1662e45091e27e5e45c85c8992d425cbb143152c4844a8227e61cc34f42d43f84994e2844b8bb10d3549191311223c5992216a21a4889914e14eb68a928a2563689588f4f4cf853a7e26aaa8488d10a12d49d0a727e6189a9769480e64154b2d44f4a08be2beb685d94e0263a8af8963166897709916aa189598616d4acb8aa68f84748f95f25ea596331a5c4aa85c92f2a62acda9370a92d52b13f50c25d870ea16a948590a112b4fc8f90530c29d6b13717652c491532824dc4796d14e4a48b12b44d51)
(k 8 29 0x47c5a8b911f27c30cc397f05f5e4a096b2c6236b29731656343f82f94147ca989ba5611f28222c4f89718e58c832e261c4752b2d62d4948e29f9331271361bc4fc7f1ac57c5a89f1dc1dc47c9923a284ab046c3f97f10e58c4087d2525c4a48e24d4ab93728a47429a7e5382d4bb8e22a45ca2612e2a46711f14e0fe4cca29130a62ac86a366a895a5e12b1564b8c325e2e48f10d1320ecac8b90ce17423cd10812d423ca904157727e29d1f08f44c2652b1564bcb487327413a8f93309944c2985d1525243388f1f44bd1d0a7354b30618266bb8be30cc595313220d1f0d626c4e49494e5acbc9494fc3382f9aa1294ac9728244c25c8f11f57c55a7a14e1d44c9411374f410c9f12e1722da514aa88d2649e89726c4dd8d06b2ec5058313d50c64c2f92f142bc89b88f17627c7b1b71dc4f4b31370fa50cd509f0d61fc65d7f44c50c4fa4e4cd23))
(br 104
(k 8 23 0x2861292e45b8a70fa2d42744d8969583a8ce14e418afaaa4742dc9f16624655d3d0af94e2be4ea260752264494507529c8e97727a25648c2f87b16e4953f07519c2249f2bc44c91afe12912948db32861f44e8d9a6620c8399711e14e3346913f515370b9186474b98772fe2ac8393724c274be9452ba4349a925106584a199726e20eaa8af2fe4744da5e1121664e92f3262dcbf97727e9382f8264750ce23cac97222c4fc5497d27a0fe5396e28c274930b496e2e44e95633e50d0718620e6687d0cd0b713611a599722841d45b94e0cd13a5c9260733162dca1a0e55a560f62a4998ab1262749f0b31124ac225072d51f)
(br 106
(k 8 27 0x12f2843486f09d0fa5543886f24a3345ca3e0a91d423e5487d33e9588fa66102b189ea3a15241d1315e5a455c9f92f1669185593e5388f8f214e24a5995d20e27ca087d116334bb0928af2665c8810d61dc478611161f45189f24e274369691562ec930838cd2849714114b0a92ec518590d227c398792728f89d1565a44b829cb94cc3d88f0fa22c9383e95e44c23d2324414e275070e61a49c9272d6494919492d225c5488b26c1222e4b4937142554a593913e4cca70a72bc4381fccd4fc4b87b0912666449394326e4f4388a92ec2a4b30bb22c47c8388b24c4d8794a42a4c7)
(br 102
(k 8 31 0x4fc20c9d0e6234408530c2504458911522ac5a92326e04f274a08672465c850c9588110e504519423f8838de1f43b9130bb2bc25c9fa6620e9785791e27c30c9b01fc6724a22ca9a0e274998c30b91bc4f84196e28c478a947c1322ed070c20f43285f30a48c289692a225c9988b1d45649c8af25e1764fc948872ee1742653d15e9596314627c3a89105aa0e5485d90748c48c41c996c4898948911524785cb0a0712a2524bca7e20c47cb72be4bc4f9291464348988f46c57c8f88f93228c3f9691564bc8993913e23d3309798644c2ad0725ca709114225c5d8418f615e4d86711e4bc93)
(br 75
(k 1 0 0x0)
(br 62
(k 5 17 0xd25b97624c5789f292244828ab1051525388d0f214e518508ba11a4d867)
(br 90
(k 8 27 0x3893a25e1449f9852449ea521728e8c294e10d654bcab227e9984496616629ca305989129c979521422449f0b919c5f48384893a4fc1ecb9091234369590ce13e5993d14609b4f4a947c08d27c2888b0d61fc9d1124c89389f83987747c4896621c41c7123648c1985494e2ac47cb493f1fc4582e47b132508144a11724142695f0da29c5587117c4fc5993e1720f65088b0ee1c43f8ab14e2e803d434512844e89123a27c4588d156264b72ec26e139252244b59611815742396319cb9116524a8a0e4fc1ec9d2362849282f93e28c2851d0a58b941c448990765d86326629c93)
(k 8 25 0x49836932083272618911664f447c1bd4b272a084886625250861aa2236b581748357430d1d030c7b1bc28a43932284579762262264ca4a4e84c88a1323388f88fa0a548a88a60264b35dc9d11e2bc299291266cc5592f0fe0d68d95d4cc49c99b0a0c34a45d94109d4cc97a460bb1b40fc3f8b30bb2644393a28c4791313f4cc9185d27a0969485d8f2266c28911265389189488323e12259932494156a197612550c4509993228c4d9130aac28448ce2463c82649d1768383794e099274ae83d24e2348e8bb2364cc869262ba20e29c5597644c41c672462989e93323e1cc8985f13627e4396b24e2bc1683d17614e388ab11a2745b87b2a475)))))))))
(br 130
(br 104
(k 8 33 0x26a26aaa9452e656496a3e4a457a3613b23c574a50ee12c2c8672825957f21a5b4a482949129259494ac25ac2955708925c4fc8309f9415fcb696525255ca387729220ca98ab12e2bc9f0c328e998478934944d814e94894a7e5fc6289994a1122584798617c67c618c8aee26451d3f2fe8f899a4a8d89490626cb2a561252ae4cc958c522449a4e13e4fc4d88328c2dca1a6213147d4f12509f14a2d44b8a91065246296b132449661432ee8da3a256256c6839a8e5acbb84793f28eb28af8be28e4fc2c96d5444aca38ce0b74ad1d06294e5dd4b10d03f94e514af89351d7f13f1bc52431471172a192512b03585f19c3793f0f62dc4687f0ab18a488e61723a8aaaa60a9132584a99724785c86e16e258448edaa6bb88b16628c2344ad2d112564498a92965385a8b71662f466a4a0ea6185aa868f8aa95312e55c3154353c1fcbb8c329e50cbf9068381fc6285492651d07266b18ed)
(br 92
(br 131
(k 8 24 0x4e4478a399317a5acb185f57c2ecb5a7e4b4c528a4d451d4114760c4fd6d08f52451d4f21a19a5f4558b750c6fcc30274931411fc5394757c379950b72fa3343aa7e13218a9f96d2e6584bd9832362d426d4319730cb183a92647587049947336a18a72aea785a89d2ed29057d392b22acbf98a2f4ae92d1475043796d21a53c9a949286a5854c2f5412baa38a09762e28d8a0aee11b29d350b74fc2dc4ca8617a37849b0e2e225a27ebe89d14ea397f2d4132c99872961fc3893f09b50426ca707103f93266b6209b0cc41aea28e52ca197127e1c47517d14e3348f0ae94e258ac9692ea184b289214e5ba5612b54c5151b26a2eaa199f29616ad8875091584184490912564b4a19611526a88317c67c6685f30ea785754327e61a3e27e28e23cb697f33628e2cc670be20c4d9731868f9390bd5c4a495729e13551d532d64ad25)
(k 8 22 0x17f2641766a4c9a565fc2569f9064356908f28c27409d2cc41a72176929320fc2bd570be93851895a3623c2f96129ebb8598a33544aca196e2524d85a9335cc224a394e047a5630d1b0f228c5a93f14e26c598b729e52820c2f88f2765751b13f564968672c20930fe4c97127e4d4928a33620b546d6113629ca50a524a4ac9f97f1255843d94528253c4896e16a5986185494a4fcae93316a152498ab136066aaab493f28c294a394f5841225196662c92a861221ec958832861cc4d94117a51c4c8a316e2cc3387924a1843f9aa1aa2d42f89121a2a46689d0ee112598a72ed1f))
(k 8 33 0x18a4e45381c49c98a20e418b329223e538538870be544b99ab30e67c63991256524bfa9e13211f29cd523a4d4a492928ea5862ac65ac5789f2ae23e2d2a794318e4e454d2929258c29e8fa5616aa3a7e2ba5e56515d0da9d8a591d2c60b2a39572762ac3389f13613941c599352325249daba5aca189315e31c8f1464cc7695211f17a3145c430cbd33a388838f62e2b585e92b13e4d49c96b0fa594a3b0e11eab81e93a46428cab2a48693b2663b4890bd0cd29c6a883823d6d25a474c49390711329588313f20ece9490cd464c513928c41c2497612e41cd508331c334af09d9065e9528d92509289319a4c95729e3b413f465390e25b4c516a2243b4a349c14f41c4f883053a3e958731862bc2cd3b10723c2cd3916955ca924a58c5294324e2f4b7)))
(br 131
(br 104
(br 98
(k 8 20 0x1647f2c26743a8aca3a51423c54d4f27e50cdca524dc5044a4a72da65cac8a509952cbf8614bc2b23891a14e2b238b1a2462aaa98be2da28e5597a34617caa91d2ee52cb088d14a5644789494ebc8bc96d25a5743395f44c624b697f16629c89a6a06d19c4e4bd0ab2642645525222430826459274488c31132cc2344e96a2265084789113253aca14a14a38838ab24d41d4528be29e9483e97a25654cc316650d1f0d0a3a3344e85d16a4b44687908d564295410a55d551)
(k 8 24 0x4fc584a5abe474a78a78b0ac69781e93528e2be2c6a793a17c0f4b70a619d4e53f1560ab2747f04c8ea1326692d26a5384483d0da2e4518ab11e13a5995204c826538612ea1ac3885d0fe19a4b94717a1cc338449224b4690d19862acb08b329e2565399f4bc53c4b8aa93f31e3a8731434bc2e45b8fe1a51d11d0432f466c9d0e6334b54a40ea1944e8508ba29c274ab2a643419c97075265290991b42d4a50fa234a59260a11fc9f8995fc0ab1fc4586113a5285c8672642ac4b0a52443582957f09e4fc339120e22882a45c94a12c2953933646d9109c94a53c9791b4944ac294ab236264a70a0a72c181fc9909d2825c8a70963183e92f1d414e619391472e4a78b311b19c505434d43344c85494e15229c9d25a0ea388b31552d52909f87f66c17c7d04b62c2e4c324a144ac8a304944b1fc358b504667c4c88f16617c672f51f))
(br 92
(br 143
(br 149
(k 7 21 0x3994a5649909933e29cd515669cba8c5a366cc264a0a7e2825e8c589b1bc264309414a41972642aca751d7714b2be2f89693f30c50c57c0a9932e6a097727ec381a8ab0c32824d8bb14a2cc53894922234b5094b0e4fcae9772b29c81cc931871990e24e54b26c3345a9561326a8b715f0fe5384795130d2f)
(k 8 28 0x3385914b1714bc5e89c9320ba5a8a5b362965492d2445055919762c5d9771864d414e2f4ae899141354479362ccd18a91292d40d52ec3389660c5e88f1561320bd1843c8ce2a46a94513d114264910d5126538b526c2442dc7368c24c4c8bd17607e23c9b14e118c189b09b0dcb352c15d5e42454117aa58a925a5d49a9692525645d88376c2a44798613f52d73054b26bb841a9ea3830e274c30812d4bd84e93262cc995125a3345da5209b4fc472fa234528489aa54cae8968bd27a575471471244e4b893f0de1b4518cd1561fcbd8d50ce2445da6a26acc94b18b0a393253c51d5f30e4e4acb021322489c97a2ac26d4b5054313506728e2ee3fabe5fc30d691472be62ca8a5217acf86f050abec385da7e2864945f15127eb981cd8b52c39eaf9bb2f62bebb99b2d24e49e9871694fc1bc9119768c2be9aae614730d43296b889c94707730cb514754d1b))
(br 148
(br 192
(k 7 23 0x1d424429c4f0c309e4b495af29f8538fe0c2a086187f2f429c4799a10e282539aa14109b29c7f08e0bc278771662dcb998f1860fe47847b72282d198d58c2564fcc307529c668539aa1745f030d834fc20541066a7e4aca735614ecb8de27e0b29e92d21a274b515327e5049694528e5ec2faa0a86524b08d54bc0fe9f9412ec4fc306a1b0e564c292d2ca514ab853a5e44c28660d395c44e4bd1aa286b999f24604f5ec97a8e13229ca39764d54f)
(k 8 29 0x4d07508f58461d394744745d27a5a429d0d17a14e1d4cd05d1b43f8378712241cc284cd16a2cc4787f2644fcbb13d09934a4b54f0ba1b45e8c525e3345a84b0bb1fc2d02e8469a829d3f0ae11b4fc9598f26ee79ab32e1dc3d94716a272618b706f2245588e94f25a4344c9260de53c7309a94e478958a9b9e978978ce1354fcbb0432a64d4b09932f651c4b51b0f611e8995757c2444c8a71fc2f05194e11e6189916a2ec9d0811260794e43089d11d4b4c31222be9583ab5267c17ca131e4bc2a460ca11465a9470b55f44bd9719a18f3349913f142274a39230671d44c9762722642d4cd33e44c478fecd8a798328a5f4b995f1565c451c8d8c323c4e53718f65c5cd2b0ae09e4985392b17c57cbb0a72566cc2f8bb186b1853a5e1fc4e52318c51c54d3927e4bc6d45b5394ac6e5b715f2ec51c3fa4629e1bd4317a26d41))
(br 98
(k 8 20 0x30c508ab1220f22443555d1411229c86aaf213f1aab29351d49694e18614a5393a0c323c7307f1aa274489760de21c498f611e5481d4a10810de4889b11212b3548711d2749686a97a3082ecc319c28451c912da1cc4689d0ea4c8156a3819932a096a08729c528548bd30c408670811fc4e88d25a10e5a8990a15053d0258bb0deac8b527a668a08204c325e23db11661d4ae93533a14a2e9610bb28e234488a13544d8ab03c92d13a4bd1d2a6244474a093d1021fc8d88d35446d772ea51c4d89ba6a2cab094e2d551)
(k 8 24 0x518b54744f11e57cac82a5473544c851a8224427a259131226bc2859f2ee27abf91d0764b4438fe282378a7a1a26c0bd5044e51d4f4a78691416744f5451224e82f5472242a45f0a284e8fe2f43553f51c2f86f27253ca1a6a04c94a0ec968fe1dc4f54110e19c6a91d05aa3a354a0a860be4fcb28990b251ccfa9e10e13250c959972ca5dcaf86727a2796629e869761261521fc4d89d2822acac99b2862f5470a74d433aa61760fe539b70ce67d2309a91d13623c7525648d2f))))
(br 80
(br 98
(k 7 26 0x9c85292204387725253c3d1264f41244b0325044087f0522ad390ba8e8558a707144c478811e4244890619262ac4487f0e625c2997f2261c4309431d44741ec752a44dc2e8c31642a45593d28e0a63a88ea5214e959aa1025a83c88f99a4c8538a528a5045e8970ba2641c44c95d2462d47f15250cbb)
(k 8 30 0x18528e4bc518913621f48ea6e1fc8f88d26a4942ed5913d23abf85d94a25c558b31521d41fc244958928fa8f92323a0c34944e9570a258c9594f0915044e47123a48cbb0bb1e451d3709b25c47ca910e2b2948a3097264a197a07714646c4fc8713622c2f84ea3e1f42747f2f41ecb30572dc4a49914a1864087320c1fc504af88e96a948992ca15cbfa2616a47c528890b51742495924aa8828e4e9590be494c285130c2f51f0b2244548b714a1844c95123c1762524396a57c8f8948962445986310630c5588d1322522ac3f85f10e0f425951146ac88f26a1d45294e09491f274b734a26cb58450a652cae8a50ea2ac549590b327e4bcb291f2b223e0c247a52294574ab10e17c3f94e28e9288f97a25e4584b99a1e44c9aa1291442486313228c548a712e30c9a88d0ea20c3888f15629493))
(k 8 27 0x23e29c4885911e9485396a4b4b595d0fa0c25b898a3a0bd4a48e93a13a4c88d11f294475511562ec29cd50478a710e1bc48939264978892cc4a45988f04f51c518aaa5e25c9f8590d552c559431861864fc9c94347c5d8a517aa78a78bb09908f4a48e8c329d2306a92325e47c3343a8bb2962cd4f29c449391562945e853853a3e4da6a09b2d49309689591b474918ab28a4bcae9791d44fc9795328648c29d292ba4acd515119c5e42292f14e3555f03d0ce30c3e96d11248c9cab214f355350bb06724ca513d0871c43397a30621c4b8a726419c5389123c16a338979265e45d8b312e27a26ca7186286a7808ad211e2994503f5fc1865396b4fc23cab51c25229c6aa9e46c5594526a4ac3394704d93253c5391e0bebf99744c4a4478a70d54d4ac8592fe1322d46747cc5))))
(br 159
(k 1 0 0x0)
(br 137
(br 106
(k 8 33 0x5242a4c525250c34a9e19c3f99f2fe49c3985394a246c29250fa152998549561423c8538da14a3d8508a50fa4e89b04ed2329c4189b24e1e45593d0ab4cc929720b94b43e88d0da4c83c8b915225a4c9250fa2751f0a915676876a32172668132479365e8768911722f49995e29e5043153d34264cab94730a2bc3888f23226c9287d23e6384188e8830de1ec23cb708f17c274af2a44f8671361da0cea388f2725ac2a51f1cc29c6b0615045a476a4a14723a504408a713e7694a1f45e820ced0ce1d49906113b2a4959552864e4bb8bd25a8c82aca789693221c3a80b94e464a913e1f44698a13a204919410fa18a4ca4e13a132478f20a723c1bcaf2865fc8f8770f61aca08790ce49c398ab14a26c928992e4b3)
(br 91
(k 8 27 0xd111f0b52842728f88fa8e49c4186d344a51270912e45a93208947cb30539a25483a8f616a172368a925a948ac9290fa8e89c8a748c4a42e44f48f24a50c9387718ea799f07563c0f57f1021f4458ab1231fc2e4af09c9668f85106f24622c3e8f611a2644091227c9d052aee2745a8af11e55c37894a4622c4c87d0a12a447d1b24a5e81d42e54f0d26743f89f31e9495f2a2614bb83fa3e5145588111a5fc5e96b2c246c48c3d93a494cd0a546413a5e96910627c61ccd0ae614bb87f14a46497)
(k 8 23 0x18511f64c9693d19a4ac8c89f2b22f4768958b501593a5745084e92227c338a70a2234ac96d4e45f43a8c513e4489709e89ea4a1a4b31422e42747515e4b44e48d0fa13a5284e9860ea36813a4668862a320a3a7227c8914148c5584b94e57c3691f3341e46688f89b244579252f4166a793711a2f49998f0cd2bc8f8a52a4769320b94d42ba2acc524a2646185593a3444d4618b91eca50892bc294b519a11e31cbd09998a30c3d8b515e3445e8cd1b41fc28e6291e27c5792e05293923cc515e8e85291f1592646889f19a2d4a70d11721723d91d4a44ac8e87b3b51b)))
(k 8 24 0xde5991b11f2dc50494a561aaba8530d5236539852d655c5d46aa5e3624e51d03b0ae94e294d515e50c2bcb71762aa518a7a7a46d2308311293819c8e9465a847d2f17247411e97a462d448d3d12913d46d5709ba521c44787511a2825e93d2ae54c628cd12e4743152f2629c84f48d96e5d84ed1b54416e9491d2ca4bc6288b49c23ced12b2721851851f24e3b45593d0fa28c5784591f2f45b8cd0c50ea5c81e5232ccd52844dca189c86192927667cb72c28f92712924c4e8aca362342751d11f31411f4a4529892fa1c4498c564cc28a711a5648d88312e58c8e9234bc4bc959232d65446293d594d1))))))
(br 141
(br 136
(br 145
(k 8 25 0x7f0ee1a23187b24e2de2ce13e5a94e1d80ed3723c1fc9f8be14e13d29c97ace0734dc8f12e1189c9695e414e2bc9799f23a325a34cc15e9b829d6765459cc532e26ec59870911bc2d52f13923c4cc9713d344448b71672ae5a4cf96f16a1dcc787f12e858d616f4f42d4998a598a63c9789f2ae67c4f4a3157604314c359c694998cd12230c8c98b4fc59d690b3a7e1d4a694937e6bcab86b0fe4e4c799f0e649ca596f42c531711865d89886295216a4c8970c51ac478d51a213e9e89d3027684ccaf30e6ccd599331e60cbd98b2ee534a59712160ed26627cbb8a12e2474bf9b31861f4a72169f95324e55c5daba09e99a4fcb49392da55c9994931e67d674a42b49b92f1324a46490b17655c99a8a11e2f2948b39691aa4a4a58a30f6344479da1dac08c4aba1a22e4cb93f16a5153d19a2ed43)
(br 152
(br 102
(k 8 23 0x8f8595373142655d14618a478ae94b18a514a98c32ae5343596b0ab68c3147132256862a861674dca293d2ae534a988ca56575330af0b53154908f98a94828d372ba17c99a161334dc8f8590c520c5b9a20d52ec5b8af0c22349e8c51462d4388998972a417c464712849b84882f99235457ad620cc58ab98611a3544f49995d2f2464354bb15a6481c45f2844f49995e0c94cd370a130c6d07915e146618770de122438830e227c559322661744894d0ca2ae118b515a2ac2b4571aa252a28ba98a11a9e8368bca16b88a68e211a13ed48a14d45ac998c92ae5145b9394dc42d0d14420c2649f344a7)
(k 8 24 0x972726294e184ca91f2861ec324bb1124a4518c71392b45582fa4f4a715a50c4f49332423e649062d2948c705f11f1ec5694d14505f2b45094e2d69e89ea864ac448a6a720555a51d314a90c5216bc8538915740ad21a15e4494e344438650da648538fa244948ab176284791392dc204284a68ad21a2acc5062a3e8583b817cad47c27c4d14649850a7a0e2948508771224e41bd4921a5d83599226654847c5589921656aba2ea23e0be3883496e52cb787f5dc1f92904b152c58ab0b713e1fc508c92ec0be8faba1520d25d8ab0fe184870c92bc2b4508ba23a284a329c2a447cc513918a538c927a4a5451370931461fc9f256524948c915e1acd104cd5f1dcaea865a848862a72344479da056a6621c3248d139474868548da1922a55d10b2dc559292f2539430fa3b4d5))
(br 159
(br 83
(br 54
(k 8 27 0x2a447c519371aa648ed08c47d6911f22407508d7f5441a2574235c408ca2a7a26e8e86893d28a175550618464e89e8a12a22747697619a428429694ac5b89f13d0234dc948c905f47c958b72d40b5214b48c913a3549b8126284dc9911a47c508c313d23e9584b106544174851020fa324618a12a41e4a30a95541f51d06a9722a4910c93442a4429121323549d0cd1924f86a84293e30c4e98a19209f2a4508d115e2244990a3148f96a19a3445c92f2ce27c17c618965baea08e3144e88d23e1bcbc8971261f43c85a95a15a4485482f96a2448f9921922245d0d618a2d4850a3284324c30c31926882f98b2dc5714d0c314c4c8a92fe11f5449e87d5c442ca897f0443f89ea5e2ea1f44f8892a619aa6a321724e8ba93d18620cc089115a4648fa5215f534325510fe464bfad216a5449ba3a2322d5550893b471)
(br 68
(k 7 21 0x8d0bb17228c17cb51a22a24683510e4bca913330c4c8a10fa3b42b430d512d22844f8d51da2d4264872740fa569921762e8228870f217c4f8ad17623e544c311f3242b45d89b8965a8ed4e447c3a8a30d214c4187f06a62c5d85696e27c6489d10e3b43b47d2441925a8b38ad2565c8a11a23b4af)
(k 8 21 0x13327a6f4689912721fc334c50af6bc59d7f23a2ec3149989e89e96a3144753319f345371331294f5c7029ace4a4af19f266bc8ae8e3b0e344bcaaa1225b8489872ba31a99a320a91c4bc8812a25142040a6cd97f61c534a8b2a0d65db3e0e26885d85713e9987f0a894d66cbc92927a60ca59532665cd752ba8f8569862f84383545f132564668c94f4489691594644cd4902e8be20a5a8912329c8b9a9a33aaf8cf8a136664ca591f0b519ab3a523b42a41c46b08e47c4e85cc578be57c9789d1da334ab97f2d64888f94932459cc316916a4cc9b9422dd5104886e62a560c530c118a328a3545d8cd1924198b)))
(br 65
(k 7 18 0x15a2ec0c747c5d97225c47ccd17f3143f85c96e6183890e23e93856ae60f619221d7f2561fc518b717209a44932186b58499272566884f8c30ae2b45b8688be544638bb23e9b84e49592e15a5d8991a247c3c89d1461bced)
(br 97
(k 5 25 0x2b4469725d4388c90ae1243285d0da498630fa2043c8730a66449b8cd18a344508b7)
(k 8 37 0x2d4568499724dc3b48913717252c9a96127a4742c86f2325548587d0ea234548990ed2ecaf0c55fc3d84c9332861cc5d92e10a638a313e2dc08724ca92de204bc9aa172544c90ad6442ec122569da31c5b89f14615e5485d8de0b52e529129284c187b2169c87688718e2849b85f21627cbf8c51462982d46b28a6885c8ad0963143459116e5fc2993715227c17d5fc46b0e654ae99f2f2354324ad0ea16a5c82b4b522435827a5c8de1d43d97616a15a1d4ae9c73661f4468d5306344629529982d57f2842d49492723215a3d86b09a1b43087d0ae1a4298490ca204859b30e63243a8a138e3149108d1fc5b8315952669b8379da2f8c71468f82bc9996aa487688f9763544989713e28c3b4990ed34413e5d9523c80fe5789718e1da428d513e2dd2b2fe1eca28638bb16e8f8a92741722a42583b0a662c3988111a1c4c88de2846882e49315255c48a562dc6289910e25c4e8a32921eccd))))
(br 166
(br 156
(k 7 27 0x2564dc4c8832d614e4f88f06e12b47c5a96b26e2f8cd0aea3e3d89ba9654c32264ccc9351928f94b30654c9b97b2ce4346681fc7b3144b89b90d514b7829c8921c47d0b2a2af8a883f9352a25748694957cb384ac892aa3353d0f61a28595e099314438730f22eced08fa6e4acb688313225cd19872a25e4ae86f15e4a476895aa69384496f2662e28f8cd0f62d693a2614b0c929cbd9192243d88ca261fc2ecaf10616747d2b19a54cc3)
(br 54
(k 8 27 0x11f05326628a27c4cc472f623c398bb3245c4a2987344559521928c823e64b222255d1451a25744490b27a4c811f1fcbb2ae2bcb385da6ea2899a56474569552e4474568d11e431461cb91332ba28c5b8d1a6a5145590d2aa53862a6e14e568731332649392226633a549452325c4b38b708930c2248cb2a2d23e899326232bc92711d574224d10fe8985ec4f952768aa83b96b32a3b53712744cbc8a2a524cc1425c8a7226ae893a3a14e1725d8a915a2844c88f926314264ed1271da4f8d1a8644d2b13711f5dc2bd2b1862568989ba3a9e96a2662a4b79270a705323c3b87d07a514429591321cc9388347ca184ac9eb2249847c9992b325370ad2ac2ac1e9452a214e3a8a128620c790d193329c9e945286948958b5992574bca26106688509450f611e5498a09b99254c9a94e2ac9393d0a74aca1829cbba3e20c9b976344b9053a6a4dd190aea3e4cc57a162162ec379135c4cd)
(br 72
(k 7 23 0x9496a3143d85188947c1ec530a727c418a286292e478ae88f96a44c579332b442c2bca910618a539192f21e45c92928429c29c8f3341565a87f13e474b694912e13e474c50b51334dc62899ae6569670c54d42a52b11f32423ccd106192898af08916a9490b0a915623c5c90b26a27c628cd28a538be25625cca98b0b552c948c92ee5142250d2ae5bc8e8a2a4e2ceb8844a6a266b685599a4644184ad334dd51)
(br 60
(k 6 19 0x5d851a3e29c2386b21a1744c9450af1ec4d454a5223c47c7d07d1a26683d94242c47cc394511e23e5485c87a4645589914242c29ccd2b47691d)
(k 8 24 0x9592e4c8ba862a5644ca91871125384b8a3464152ae8cd2e44ac7f0315145a42e4538ab27a524b512b4dc4cc9f10655c8c83da8a256578468fe5d8628cd2264dc5391918416a629453b40a72d4ae98d3022652b0a73347694534447c2865151f0894dca48af2d43a844a7a25c515350a93b466ae226e8e847cc396a25c2d52919a2525388fade1372d59511f19a5957909719ac084fad61524acb890d5d429d5d08922625d330b79129e9922be0ba96a2ba418be5b44c8a30d68f8770833344b844ade16a5389995e14e5587f06888fa5242d872d627c9993715e29d450cd112478998d12e25e4ae8b515d1fc5396f27a898b88b53b4850ad11f0434670e2448a91445196a25c6686693e1728984b90623c16a5c8cd29c1445c8a928a629050ba1123a83d9da0a95c42e88d1060f65c9190fe0bb4cc53a8a0f67690a0a72265a94519a4cc3f99247551)))))
(k 8 28 0x52d6524e344ae96f2ae0a7315351592262ecb59bf1865848e8af26a5bc649574cc59d3d062a7276876a8a0d6192264ad16e28c5d8a890649ca2a8642c4acb392913e129324a292649cb9864a8663cbf844d332ee4741f96b2ae13ca88998be27c688c309949cc504c98a27c578ad16e2ec9d1452fe50cd5216157314af9da044ca93025bcc888d3142da549352a630d3926e5253314e5c457cb70a143459c6f0b72524cc2e90b18a68899aba15a2ecac89133a634538d52aa3e88595e05596d4e49598a5c4aa97f15e20cc712b1e45246893214e09129c532162ec508c52aa5c45749990a1a4ba88fa1a1f43f8d11321b4be9921052b4ae8a92262ae53837a921fc5249917d284324d113942c42c5595e08a5548f8c28da1fc68a525a82d4314a914e23d39232344ed22569)))))
(br 104
(br 131
(br 143
(k 8 20 0x132ac94d38e5bc5b9b32964fc54c2b25b8a898b2e4c3abe2e2a185498a4fc5e8954d4555050b9256949250b98be4a4a598b0ee5bc51b3e0c589616e359291325387b07f24ce793f0ce67d4717715f4e4a591e04e55f28ebba6a2729582b1524a4b785328608c929052965582d4712a6294a292526a18aac83891e24a3a89515111e4b43389d18b08f5cca59052b22be3392628ed19532e4988af9532626cc24d2920a3152b1cc4fc2fe4944a9554d4248a91323256913928c3686689d1322043b8a909d24c5e85b8b228c64a5225296895a0a4c4c3)
(br 133
(k 7 26 0x7f29c5087b24a48ca392d15f62c4c94933e55c1fca326e3342d451a7e0e6418399520755449c96e33a4fcc50afaee5e89c8c923a554919574a4106a99612ce48c9694b27e2e45489925228ca483b95f62c4995726e67d6f0418e60835bcb93165dcab8a317a3145391e2a21729695d13a3344fd3906e3145e8b52ae5dd8f)
(k 8 27 0x16f14e11e0a74d4968b916a4e455a8e06d5bc9c9860feb389aa8a23aa18538b55fc1c413ca72862d4930c51929baa212620c3587b0e64dc5447f4fc14e9a9592ce4dc8994517c5158f0a71394750d0c498a8285444790513252d5f2fe92862a461bc1263983993a09d19a51429abe619431475541bc4790613a629a313f08f2e43787f3662724e830c8f25417a61ae2332aaade28e28c9586d0fe2d4a28931520dc18695a7e3249c864a5a2de4894e13f67c618be0a72442455f0ce2aa419610de1261153918b2aad989f9470dc4e52512527e9589a93f17c51da35b430c5cc730c34e42fa3a0ab51cb884f19a2a49c8b7a86324958c31431bd1313f13928e4fc1b4b71cc2585ba861264189f97a2ac5189f86e44d8f4a42541224b48f07357c51839b2a2dea194516f44c59ca1a7e9483f88e52c3e97f524524af9712aa24c9b92514e2a28e88e8c517cbb9392465fd31)))
(br 145
(k 5 23 0x1551774e4cf98f12a4bcbd8ed27a4ec9f95728e52413e858ee9b86b149152b392919a4b4a2943)
(br 130
(k 8 24 0x42c13e2451f09f54c6288fabe55c554bfa4e5242dd3b0694942952d12ea88c682d57f2aa2649f58447d330a707f2dc578990fa23e478898b219a524928ea2a2bf89714931447d3f51c314831472fe524999350af4f451c6d28a25caa8a89064fd43053a8e4cd2b11f09f04b13e5bcb70851d41b4910911c41b4992869f8c513d55429c971461dc334619061225e85eb0a27e3d8628c31322e44a87510627ca28a723c0da44a2622696a522925345248f1464fd1d)
(br 81
(k 6 18 0x42c43412c76ad22bc4c93b2242253f11f03696a648af1562649793b1862f476a622168e8768f623e42ca52e623ea1897)
(br 133
(k 7 21 0xea9a92d2b227c13e5b85c95f29d372622044dc99098952648af8d615f4dcc514925a27d1d047a9a4c4528c54e427c770852d44fd2905293127ea885c99a28426abb8a113e49c989294e43c89d1710d21e44a9290fe2744c95924c2522f98a0a54e4c90b88532b223c4f98b0921a53514a4c46292913209f17cc909f49ca905296e29cb547c1ac4797a0c916e2f48f14a27caf)
(br 159
(k 1 0 0x0)
(br 152
(k 3 4 0x13526e4ecc5)
(br 164
(k 4 9 0x5a4628b08bd2649d91d0c56345d5291432dc4a46f)
(br 76
(k 5 13 0x2e431e42ad216e5482899a2729689c8ee5c493a52574bb8a5)
(br 54
(k 6 31 0x4a42569496e19c628710f6664c78b51471a4ac93b2f65749690d17a2045298507b32444d7f13a3b44a486ae223c8e87690d5dc49955)
(k 8 30 0x27208914e0fe20ca52dc5587d13a2bc99829d1f30c1eccd4d4a285392e25a3488117a26a11a528ab314768b393b286564408b69672d24e4c28b50d2204c389d51c5345f2ae5c5291294f425ab48811da27a528bd1c429a9495913a234528b50fa4b46288117a3b52b03a96f2da49c9b86717a0cd224b72865645589727a57c2dc9f13a9a8ed256bb88f87f28a2e45793d1da2ad7f02a5291021e49f08530c578a73245a4a68710f650c0b710a44a7213918649ca19374d468d591262e4558c5294ba89ca5a2040d64897a54c0ea9a93a122ae8cd04fa9a5a8bda5e2762d4c928a8f89a96911f4bd3d43427605f295132a24f53926e684a68c29920a54e45a98d18a3245ead23b43b45ba52b0827d1328e55454889a7a2725385793a3b49492b11e8e84cc93a7251c3c9291924744754d09d514224cd25a3b525)))))))))))
(br 100
(br 131
(br 148
(k 8 20 0x870c210e9281aca72ec2785d97a2726289294209517ca915a1463382d4bb1cc4b49707f12521c99095132c785bcc596a16a5c8ad31e20c4b853932272928731bc05321d5f31e28c4b89510a544928ad17a14e5491e3165444fcb547c28c48ca8861102538731260a6429690e20a75c52d08528423e5397b075284a90a117229cbb08730e1c45d91d25a6bcbd9472ae67c4c96f14619caf96a14e14ece931322629860a90c33348f2564e44c9870de63c17d4324a2d513)
(k 8 25 0xa12b2161434ac9375c48e89e90b2a626549085a72ae885a4a14e44c9298b1492ed47021c8987f4e4a38a119a5fc6a86d2ae538a30de4f44f4b917a23e858539761f5350092a3ad228c5aa7211e8e98613d16a9c90b23e216a894713767cc5a7e14e5dc5d94731667d230a68cd27a5a43355d07f4e410e1895253852d5d4b4256a893d17a8e8731574942ec8596725650c6295329a47cb50ad11f254990a718a2ec4ba4626a3349b89916a27a9195f30c16a9e9350b542c9c87313223a4e4c509530c21d5311d4941bd1f4fd31))
(br 152
(k 8 33 0x693145d8a32e612cbb84991e2bd0b2ce14c494568af1522f84a8fe27244866a7a1523788f8d619aa892915926a5e4a494b17167c1fc9baca112169252d623e1f8991251325781b85f54cb784dd5f5445dd3d24655c8e92f1694a4a680d2a593f26ebb95705f19acf866a4a2eeb58bbaa6534918992524bc9c8af59c4f487276538b298615e9988f8bb14667c4c87315e4e4969232a24cc4392729a4bc9d9291868c85dc5785f29c948a507e474488671322f44394d2764bc3d96a16a95943)
(br 145
(k 5 15 0x3899a5744b9373023142ee55cb793f1462d4c585c48f16aaea6e14c5ea1650c5d929)
(br 149
(k 5 18 0x2241bc9a94529c968b553425d3914d4cc4e577139295130fe2ec498978b547c4093f)
(k 8 27 0x18a1b43e88f96a18a25c6686693914a1b4a70912d4a284e44b94e2729989ca4a255510b516729c59c92897a6665493aa25852944c252245391525c4b08af0cd0da2445493d1aa26abb94529c3e89c9322ca86844a4a3a8b28b51fc3345a92603358d0de2a4a70c525c9a8c318e5151325250cae889b022eeb0852a661fc498aea3e8c851417c5392223a5298712a22486894ae22a29ea2629a1229c8a347c47c86ac225a3f8935a44e429a948a712a2645e93d05ea526687d2ee294a2829c913144e51d0cd49486a2628e4e5370a72a44647f11f61449942113464810a694e5d93f12d29262c15e8c88c93214e2f9a710626a9f89f1394944355f16a0fc4d4928c69b81354fc7529c2ec992be14eb492716a4951f08311e5e819a8c853a6e5253f21a2d49288f28a4b57113f08947cb79571324cc4787315e49d2917725d0b)))))
(br 140
(br 130
(k 7 24 0x13f0a699a244bf86f0cd264a18c31764ac3e95202c99a4ca7219a44d6110b23e23c711392a2408216569325e85493929423c3eae2089aa21225e8a331a56848a9a2045292b2e244885059c9994e2648992b2a420cbb8792e6524a992724a5a489b026a8999251865844089714a5749509513316e488b891230c4ad390cd15247853a4a2641c47b0c350c59c9296b186b0823ca744c5345490b294b9)
(k 8 29 0x29a2f49f96f2fe3549a95909917a549514dc28a568fa18a968ae89c91f264cd11f68c334a287b0e62f44c87f61c26e4c93e15d4dc578772ec534b895117aaa89b8b923e33ec39550e662c5e88f0eeb388f95d33e1cc5798b2d62646f047a9a92847ca754c15a5c440a3e294a892d067ccd47c398a510e5487f0872ecb78b8ae65ac638af24a23d7918b0a91729f87748c2ee3e82dc398a91768f89f2645dd3707f2e44796b18b494284478bd31657a8e057ab260c4f8d50be5cd3727227e439554cc334c089f1222dc6185ca5258417244aa231c5349717a17a2fe27ca113217a4092f0fe29a5c8bfaa225a4bc4894a6289597724e2146a8a725a5a4569da8989c85c88147cb292d2a2334379432f22f426a5c9863b50d))
(br 152
(k 5 15 0xb382b4af94d27a47c41af2355072aa1671bc5792f256ca84c99a23c5e933)
(br 92
(br 145
(k 5 17 0x4dd2519a4b4c39790de2d45bc58414e47b4659c39a722dc5d894a862fe2f8a3b3e494a4a0e4fc9790d)
(br 148
(br 131
(k 8 23 0x2be2f29f92d28e5245e4af8ad28e2ceca94d050976244a691d0870f42c8ad4fcb508768c0234fd7913c54c8f02f8b54fcaf94747c4fc8fb1e10e3789f8a111e59c9902d423af20f630a3e1224787f0b528424c6f07a3982f8a48e64b49c82f90e23c7116f23a4b55111f0611cc4fc931062ac518a70498fe59c870a123e1422d48ea7e2f8c58de0cd2d2514438465d57912b2d255ca391e09313c2dc8f2ae2ac5a85a8be11e858cfa3e3358f4945841e85a8a22644e49d1715d4ce895024cad2a42687912a4d46911d2845e85391d20420d7b06f55c1425a8da17a2248f18712557c5d8ad51418a5bd9523e68cb293529a4745655f28aa88a18b0a3e2c2af9452ae17d2d30c2a292861ade5842184d579256654a295124a5398716a1bd13)
(k 7 29 0x2b48596d27a1c444c4ac2728997a68cc192f2de5eca996d2922a2a1a6617cc391f0c0a2617c9e9492aa1eca192b1426a92708f10a2543f9860d53352516f2868e8b5042a264ca9a31a6757107111f29c8e9572a257c999492969f89f9711712d429cc30b550c225332f217a929450911ec29c7713224a4188f0b544c96a0a16a1ec9c83da1644d6111f08f9454148e94e264bc95118620c81))
(br 131
(k 7 24 0x2c2204ae8a69420b54145383f8a72848688e91e4b53d11d2b259d252be4d423a29db35445bc2751d1bc0875fcac9610de4945fd531063f9af18a13c5b9b731e23c5b56f0b54fc9ba1614a4d4d197317a1bca18b524a4fc4d4732968f8515b317a1a45592d2b2284b88629771fc8f94d1864c829c8f94516a61813cc30dc2449924a2d29fa8e26e51c9a8b524a4acb397f1561fd13)
(k 8 22 0x5dc8991f14d09d1c43c89310e4cc228488528e228cb28b3a0a226a38245051849b9122a247cd529c2e2898a317a50c9b8a95840ea2b44194e4082045d94e3144993d2842e2539511422ecbfa3a0a5414991331ec4349a96929649c9b9450a654c3793342c2164493728621aa882ba86aa24144e94a2a2408a3089644414539220b250899113584b28a1a3a5a8498479422244e88993d26e16aa694726626e8e8a310d5a4a5086aa22ed8513223eb08b0a0a204c30a51674f48e9471764dcaf90b1429285c56728e314a1830a3e284a89371714753f))))
(k 8 23 0xc895127a1ec4fd1f12a5e427c538cd16e31c5a4c30911bc3151d12e1a44ea262644fd71133204b08be83886291f29d3f25a474a68a12c2264b511f0be474aa87324e13eca87b16a2bc4b933292858b08cd23c10e5388f82842d12e9f98a0be3d8538c214e21c990b50ce21c9517911c2d5490591bc19c544a4986284518cd12e5685389920c17c1bcc368c14eafa260be478439aa838838832260c29997a14e50d231553562043093d3225849397115e334ed)))))))
(br 147
(br 136
(br 102
(k 8 28 0x568a316e1562846b5351f01221b49c8ce498c90de5688716e23e2849b976102a185093e9883695e2a42ac418772e41562046495a08b19c9313127e5085093e106548af17c06d2e54d21a1f4750c90d5284b096f27e5144086f1162a49492e4bc15a4ba260ad192264868b51724a5372c613c4b86f12950c1acaf2964cc978f627e2ec9793307d1064ac9f88b25cbf93723e4e89889d14620c1d4b71726885a86d036a3e4fcad0771022344c8ab0a60fc978d109221c35886262578a68ea0b55e4358a92da1d49b9131ec1ec4c97255c5189726c574ab90d23250c9894b2a65249793f2662ec44d3748c1bc0a25a8812524d8610d21c45d88f881286508750a14cc4389d06506d2044e93e0da214ab12e1f426c5c88713a4ac4087d0ea61c3884fa3e13e9989715620ca906d34425c44ccb8871ecaf885afe2b425c9d0ee2164cc9f09f4dc4fcbb08154c25d2b23e23e26cab2641225a94148cc5)
(br 90
(br 118
(k 6 16 0x28a0a24c88911621cad8ab8654dc224388af2048e89f97613610a508ae10215e9f95a15a4e84e4932a22eca689f0da4c50d08918a558a3)
(br 143
(br 91
(k 6 25 0x21a2ba488a324a5e48e8851024c41f92913227c0caa1a54ca0867102104890e24943e8a25144686b1320264892b6e48126b4690992ec558448411b44f95a0452853f05f2a4224d1)
(br 81
(k 6 24 0x5c99226c8588128a2ac9b89d08909489e1743c90507e1bc4090b10a5c9310692cc1a49d30a1022ac4e9a20d25087d1363b855a3a057324530ad4fc3449f)
(br 61
(k 8 28 0x3381dcb90771525755b0e61945746b1321b43e82baad9512e4c286d0ad4a49b02fafe51416929434574a101d4949b8ae8c5ae26149babe15d32a584c393756c9faee10d1dcaea1649857486912598286449366384dc3892509a1f4224572b48b08693689856850848936264770772cc8e8c71164e88294315d26c1f8992262cc9f10d14d30ead93131e64443537040a529f8388da0e62cca928221a26cb910b252638a6a266282a23b9ad50cae9851ad63c4953f2724c4275372820ce948ae95b1925a44c8a924a5049f9310bea589f1316cc56d5f0531cc62d0b2ec56d33)
(k 8 23 0xc58b89452722e49494d0ad2728695d56c9b817c4dafe2ad4b1934ac0de298ae0ee2445591208b1525bc85afe5349f89f13663831c8944c26c6b26654c4e8930c913e09f2b4388a11369f8bb0932e4898ab0ad08527cb30b31ac204569320ad1dc5093a0be6386483b95a2a21ac932a60a64d912a185749b0548a8a1a2449286d0ae4989b156568448e21124c864a2627c2ac408992ba494b3099136132498911a242c6b0ae95a15a559391664946489f14d2fa628a99394ac2ccbb4c467))))
(br 93
(k 6 25 0x4e8a923a234b925215c9889115a1f4b32ae19c5088b1262dc398ab0b327c4a50d06d13e6b45490d29205ca593f4dc1f96f)
(br 87
(k 6 18 0x4e9121124c85c9420ad05e8986723a2e221d2b16e2ac6b07d32428c2ac6b3442cc28c4e88e5bcaf87617c50c9315b2962981455b1321b42e4ad26c21c499230f62749f8d10be2669489b4dc4357f)
(k 8 26 0x13a2de51413e274458de1dd5b26c44c6d266948324488870ce1dc89a525989f89e09350c5f02262f8ad56c4e93f16e5f52957c2b42cc8913a2ac5b8c726248d2f0338b74a42f8439260fc2cc6f1131dc6b07705f266af93f22663c4a56f0ae0be3583f4dc8e97f0990b327c56c4c8851124fc9b0b31cc2b47b142086936ad8ab27e4583db062b60d64d8a121c4fc8985e22663817848c2f44d6f0670ad17c278ab18e9b8358ee0ee13f15232a4dd5f18e1b45085493e4d8f60f62e83baa60ce4483b9322149317f04147b26c4694d2fe2743384d1052e4428de0f64389f98e5bc3253714222c558770e22b8a484fa6e1ac8e96f0b34bd3331426619c3b83692617c9f1330bcd794313763c278570d62245b93f4ac2b44f837a262744986707e5dca58c72de22c5b8a30774dd0b)))))
(br 84
(k 8 28 0xbb0bb07b274cb9232de27c9f9552621944497f23e1c49b85d992226639aa1664c89316e0b1a6a5fc639572865c5132de61cbe89d1492464c4638932e29786d26e4744151f0b354c2cd2b27e6282ec2b51f13a5fc499aaae88988913a21c559570da2cc638930c50fa4c8af1464a49b08f96644cc29491564ac1643387115a24c17c532bcb795f14248c9b9720a6ab62ccaf9352564bc9c83da6e5b48e86d3142f88908b274a88b92ba47c6392920c0daa68314991f455861112166ae86293a0c55345589d1c42ccb90b92348e8c695d15d2728596e28cd104b8b4a521d44a54d25654c0e63789492e9f8949122d22d212a7228a16c4c92911625d9109b9425a46d09109758c8e92b1440de2b8732ec50c40a0a6283d95e0864e8628d512e5595d13628ced)
(br 78
(k 8 25 0x24cb90c52cc3142cc4d87b1265c8bb122474490bb5f45bca1a8220a3444d8511565a42ecb31d40f64d53923a5f43a92f246272a9a661321d4ad1291292e5510bb2a23082cc2fa4c96f112ad84ca4626ca084990e5c8972d218485aba07b1662ba4c97242cb489f12e928689420ad136b79160ee0f6509da0d2169314cc91f2824acbc925264448fa0c22bca281b29224c4d88713e2ac3e88b0af2ec379aa17227e6a8ab31c0e62cc9181b06e5c9291761f4b7)
(br 156
(k 8 27 0xaf0ad1dc27d130b947c47cab14618a4189b0b92cc414b708d3244cc568b913411a2e4c51022bc558b715a4c8a09434740f627c9798a3248b12f434135315330ad26a309ad2e226aa68450ab22c134890de26a6b45d91d13225cc91533442cc458bb16e2044d91315634426aba15e1bc42c8f93220442cd10d109457c5588127e47c3aaa2266534c50bb2b44dd1d2e41726885d98a8690a0a11466889ba663244ccad4a4122414c52ba15a648af0d631c5582447b156284639372e42e4a325e0992449b0af34493097035a16578ab06e1144f8a306f2cc2eca110615a30844b261aa4589308b26c28c5094512e22c55871344324991334a4790910558770e21a43c9892ca51424ab6534419772a65d88715e4c49189f1462246a949136344ed)
(k 8 24 0x266ad88f972584bf95511f5044d93728611f2a6a688d4fc4dd7121a1aa2e55d0ad21a25c4d9262d220c648ad1f49482ec4396914625c6f0a115e584a496912e9989f18a0c5185371024a4558730c522c4ac27d1f27e6a862936129102998c527e27c39953156598b5a1a149314578a31061aca886f18e2ec20c498b32161cc869722dc4fc628ab14248c5b95a2662ecd511f22c4fd370d499244d411534a5452444fc2ed5d32226c4f9710c72b43e89709a9284c8b92664a4d10a104a4348ab145174572b49129a4c4918812ba5244d889146354ed))))))
(br 130
(br 104
(k 6 22 0x9e85f2c6b895d2aa114b714d42c2cc9f2565ac8925a0e62e5252c21724ac931254cc1b10ab534892565ac4c9252dc9f8b92a6584c087926624c7528a17a768c5)
(br 152
(k 5 21 0xbb03b314c29321aa2f8a1929132418b71462542cc4189922447c9b4642dc8b2823b4ab92d16a4349290b)
(k 8 27 0x16e2cca95c44f8850b905ca7e6a43898927a1dca9b0e6542a57921a44cb52c268424ca30ad3b4a093312e26414f4ad0d18e4cc458ab0578ab21a448b518e21c45a262266295f0ad95a4f857aee15a528449322864b93f0ad474264408bd141274228791122ec4f85f2a22b4b30b927e4d85fcb31da24c24d0d13251a7204490622c9594353cb795f18a2ec558870892525789b1322863684d92e29e2d49f0a195aa88a32c229557044922604b089b2ba27ea08a095b2aa2ac5d89f18e6151f0da04ca162245d9725a4b32a22742e53312e22c3e9aa2c2504858b34944ac4ac434b92b46a84ca26254574a92521aa1329493616f4e44f93f29a50cb89612d22ec489661aa638a18599412ed450890931526044c95a5a51f1430a1a9e6a9332baa885c48929a354a30a19290fa4496b2824e447c992dc0c25da4a3b519)))
(br 134
(br 118
(k 1 0 0x0)
(br 98
(k 6 24 0x3c84988d204ad0ad1b41e56109f1840fc498f61669789c93621c3984592e29e5e8bb12212252848942122a88cd13a2145c8d1)
(br 104
(k 7 31 0x50cae88111a1125a835842c6b2864dcaa98902f9222e4558b508e26c4f91f15e949632242dd5d11a4ec3082348912e294814e49184e495912988488da21613e25d391562844d8712c248c17294a866687925a23e20c4a5392161e45593a14a2cc3489729a1d494a3a2526481292cd39116604ae86b26217c4dab665d2f13951432493)
(k 8 29 0x2240a32d4a6a9e15abc93b18e1028993710648c4d8b34a43a8a50911262d41bca69772ae48cad0b30be578a542c2d53d11d5748c83541a347c9b9a169cc195356ca491910e254559231662954f2ec464949420b916a4d4af93d4e451ad61f42ed31024c8123a5a9910da5143c8ca9394c4b583caae464b087515d216272449352765ac6f1394f44c4b896b0ea514aea9a2844888f845a166a8a797615a3e99216a08953c918b32f29493a16a2749696b122284459450fa5748c84d9269784e42752929a25c5292325e22d4f10b5142725c9aa226a492d27a5845d9312ba2d4b7))))
(br 137
(br 140
(k 6 25 0xa199353c152ae92b13e5f46494d0c22e49485498e1f4514b798d18e4a4851493541f5711291aab484acae9523692d19a12f0be2849b1662e44288714a0de639226282654f2dc5a45c4a92bc928ed)
(br 118
(k 5 21 0x171314ad9852923444ba52204979525744d89d0ad2f4a88a524a2d49a941)
(br 104
(k 7 25 0x2d217a284911522343e96e1e404950cbc96e5845094d23e214245351566695d0b74b45c4968e21662949188b17a614ae9490224e89490b16c2cc2e4a50b627c4b8bd16e13a55a4a16655c33937142334548c917a2dc3702445496eb892d2562746d04496e5a88fa8a1329981252912e6282244e88533657c3155b4a49e8b526a4cd2f)
(br 174
(k 3 4 0xad4d46a925)
(br 100
(k 7 19 0x15a1711b4205512f22a2a49129489c9494941d4910ad2a442cb516b4b42242cc4886f13e2d4408a91329c92d2868f89a859a4a9584893626a5e43e86125a133514b493929a64430935524a08a384f9aa4882a529544354548da12927c4a4992664285696a0a69584b48121c4b4124ad25cc5)
(k 8 26 0x26a4cc47caa8b30a189d4cc5997226abc8969552652913623e45899ad61f42244e8a52d42b46a8a511625c5589f3142b42f53525aa084888d12d2644b8a51aa252a78e228e2662ccad16e252858972ee2946a90226a5a5250af29a95813a1024885995e31c438ab13620c4b55b1692b52911a24a528a09aa534b91414d44dd6b05caf242c2752529a2f4750858af2e45309182aab495a44a52274a48c3a4a2944e46691f5044a4224b32b627c4b8a512a4c94d53c3348b09184c9669485f18e1b4448ad0cd5a4b584092e0994a54114a5342e5352a2184c50fab882e4b88cd1362049b92312e9c87d11627c448ca95a24aa8862a821724e89ba562d4a1))))))
(br 104
(k 8 25 0x5345345c95717a5049e8990a54b4b726226219c429332ae4485a847cb921466a4a08324a474969632b64fc8f96e1dc4086762c2e48f8955bc272598a12a220ccf9572663340ea599522d52904287512219c948a90be5990e12a4584b4ab8920ee2bc4a95710e20c9119a16c9988b584172578e20751dc112509062043e93133e2d49995710e9b84a48e8a912a4c43e8cd244648af266494968b51064f8598813140da4c91f0be498448b329a4d42e48309f55c2cd2523a4b4b094624a2824d4494bd0bd474cb9292cc1dd3707e2549d)
(br 100
(k 8 25 0x5c82d42e49947ca489f27e2949588524c548af12e2cc264bb0b912d2ccc506286d2cc509511124cc2cc9718e1324984c95e6a81dc5c9262ec4b8af13123e224b309954c15a59a924fc2d49698a0a695abe24a25c548568cd10aa28910da4184b86a9761f8638629665e82e424c6312e2b41f8ee20c5e9462721662e4628c22042086d19a1c4354910b32847505696304c96615e449464cc3392312e9c8a78be14f3553508f9714e49ab260c54e5750b35252903a8ad06f20c544891225987112a1662c87d0af28447597096966294918572be31c5314f1aa6283f2824dd57)
(k 8 23 0x5baa2244409bb1bc3895329215a668a31422645aa9e272998bd0d51452aa2ec5495116a55cb19852b6a69330bd2822048e92928e5bc13a3792b27e1854f16a0578d61bc5e89d2cca98bb07e51cbf8832c624c991872e229e8e98f0b3504958a50be5146392528e2ed1f0498b528a2ec528c747ca983f2462bcad4e40912cc5b8a11334aca392553ca0a6a24a16e4cca78992cca0a925c85b83b85c9065fcb78892ba9c9491292b453d8b0b92544acc515e16e4f87d13f2a6654aea3e48d3714f29a4dd31)))))))
(br 153
(br 130
(br 133
(k 6 16 0x1470b92446695f0914a5392ae59c4493f1752722d4b3957544928669a250435429c47a3228c968b512b4e5310911a24fc6a9592a24c54d)
(k 8 31 0x143544ad05c98609d1aabb8ab2ec2ad2b056b4e4ac4e96d27e15abbb3e2564786194e11e2edb30b328d1115153c9da3e28630cb4989322344a688715e53c6a9320d5545550d5222a0835551474968444b518e35496a4a5aca49632ae51c948444b30cd2242ccad91f29e5548e9471110e222c4f89495b314539a9332644ad1112e4639522526456f12b14eae8b4967336554c294729e5bcc0a922a21125bcada228c8b48b789f15e4b4a28bd13a5694729e3b46392e15a47c3352b5342b4a493b2b255c9e94f28e6448e853a9a18ea092d17d5445451f5dc47c4ea4a1634a4bb89123a5bc8f8b9344494a544c4446a8bb17a12b444cd2a247468895292494969292d655ca1a621110ae92955c59d915bc25d470a1b1e4f49d96617c1848c94353c102599aa222a68598f611129a4485593a578888a68b32e54144c4455114a474af8a324a4c539))
(br 133
(br 81
(k 7 28 0x24a4c423c530b5059a724e8298bb98712e4c4119294e429ccd246525591221923a96f15223a27d4d2aa1f429c930529922e49895a23a3245689f2aa48c98a32a793f0c959c2cc478ae8214b3464949372922b42e49117aa787f0428ea08c9b87f2bc4a53107f10e9689d14913711e63cab9671325341b52919a57ca71262524492d0a69292cd232a4d513f04eade4fc874444dc2b26a89f2be4a4b32d61dcab94d24acb8688464af29d63)
(br 136
(k 8 25 0xce0c51a2958cd16a514b48b392b4c45ad8757c335191672eec7816b57c9bb3e2f86e33e3d8bbb6633e3787f0668a72925148c895a6eb589b8b94745a821cb328a4a4b088b26e1fc6386b14c4dc3f07b3253f17711e0a7166349870fe5844dd7367c5a56731eab8568bbaae2584783893e4fc4ac5f0f6b1847957152524166ab9124c49b89ba7e33409ca713f2a28c94514533a1d9a30d191e55da70f65782e56b2ee256438ee0b91630af3254514e27429abe224c78598d252411eb4aae31ed99191af28ac39351871bc5a42a48f59c31c668671aa2e47f0ae91ebba2613729a448ab92e2ecb18a6a3a48c8c9312ce4fd6f)
(br 106
(k 8 26 0x142598752a6524af9372a216623c142479525244888b1512241d4a712e272918458ce4fc2e4b99552da184a491355d290548a10de26e9c8674a52b1135ac4ac2bc529234e5250b31222845388f2641522b4378bd0fa4b4b328e5bc9b8c711624c4b92b02b29c3f82b4a9252214284bd0b2478308ce2722843e8bd2641eccd4644649688caa21acb593d24a2742251307b334710256599475dc4ad3f1122842647b0a931c2a4bd16148d1911a4f44895f2ae40831454d3723c9f87b2ba524359250a73353102a4a29665785792d2c625a8993523a0ea9291e161255570fe0f69f89cabe2e62ae3349293953c8987f4a4126948a52ee4e4d3931119264299134acc9)
(k 8 23 0x57460c4c8870be27d3716653444d3511908ea325449a88729a2cc5c91e61d4f135256aba724fcaf92d0508a883a8bd23c5095aa6829ad219c534b315f2566493127e4652908ca8e165464a09351725798716655c2bd1d10e1924f94d0be1bcaf92d33e4fd6b129344b38948ae86491d2325748525214a4e95f14f2f42f5134e4474b525a11248ccd0af90a14c949a112923c668b52466884e8598d14e4a28b55244dc9197325644c968cd1662f45a95f2b455c479812ba51c5d8712924b4448cd0c716a3249495d4e42bc970b319c294ad14567c595191575ad510751762b4a492d53459c2bcc94c525))))
(br 137
(br 136
(br 89
(k 8 22 0x5748503e90aab9292924d42ac8e9292d655c4f83bac623e1f99f11d4bcaf93a14e4b85a8872be5485c9122be27d2b13d14e6484641e9721849488108d25c4491e252344670448ab1222a49796a534a286712e17c2b87511e56850855a5e27c60d1f2be4a4274ad0fa324d50a295a132978b52ae56c468491812da504ba88d204a68ab27a2e45452b23a2d259d390ad0814e49e91d47c244a687d27a55c978b50c2be8a6aee15227c3e8ad3542645c87d274c5)
(br 143
(k 5 10 0x448534894e42aca6ab62863f84494e14e28aa68cd32423d670a74bc5351d)
(br 98
(k 7 19 0x6395a2a44bc264ad08f2a49716a12e2f84e43592b25c9109714e2e4c923a055a563246189723cad8b51a22c63f91d2721bca4a9a15a4bc7b15f0c91aa56cb791d14c9c8c709cade67ca6aae2745bcb515b11ccb855a6e192538a68ab1124dc6393917c4b93e0ad13a478cd0355692a4b997d28a4dc59cab13a0f65a8949022b6b793e30c538534cd112af8a695f1721fca1af64bd8f)
(k 8 25 0x428172368c9534a713a14e8e88b04e93714e5c88d192156ce844a5e1643e8a12b43244bca730c29a47aee3541ec4495f2c622c648672ee1dcd10ad1563549f0ab17c1325680f6ad99a66c339632bc48856b0a4bc8e847847abe4bcc908f2ac674bba9a27c15a949124b86886694e27c4b8fe0d52b46195d15e544a292f1561fc5c94d31c0a12b489192344539b72c64749599b1992ba2acb196157c548670b91a22a4509b711619cb191d2c2978a695b14c2247d0a72861fd850894dc2744716f5dc3b85393e15f2244f92f17cb5))))
(br 104
(k 6 22 0x13912b0229329c8b515229d2908519c4dcc523e3b44953b09c9329789c9220c5264c91514f44e4ae92b34e5bc9b9451922a448a922529684a52f5044bc3b95d14a5244693d58c8e977)
(br 100
(k 8 25 0x25cad850ad26693d08f19a294b79431429a85796a20423c912322ae23c3e89515a1c445822c8f102284972a219a928a51222d45046d0ad0a091e6a8b5272524b5a9a2764749a94f23e57c1f8ad56c3342d4668c230222cd511a4e48e92514d2b410ca523e19a4e5350948b33544b1394f52f29c2044a44a881544264b51221226a8f60949514e4528691722cca08ad96b14a51c9793b2ee2e459957114388950da568309224dc5a8991aa1f49e91921413e948c084396625c9b8a54e4355691911c4604791292642452d12f1813542ce428bd25e23a3ca720daa6a822729585052f0914e456a920812b45c96a15b14a56929544c5)
(br 140
(k 7 20 0x314979552766349585698d2565c94726a4e425d1d0ad58410a9c8c52942449591d13e51c7f00ea9794e5985098a504669aa12d25e538ad28e295250d532a5e8b084b4b30ce22c4792f2826a9da2ba4745e85289918e25c4bca93144f9450c528a6a8448961dc355691da1aa668428cd2529286aa6ec28569a112e2d24d4ae8cd2ea6282e58f166a08a1aa21aa3f8334d558577)
(k 8 20 0x1691251ec29c4794a1fc4883da5e15aa68489122f42ccb48a53544ec990a72042b21c54d2b6264c298a07b0cd2244b8b31322d46acbd2b42cc5e8994e4166768a108f2744f8ab1161c4448c717a314369aa15e2d42d4610ed2b45e89724422423ca90bd3342bc4496f2744942f4992cc274a10a1354244c50a917a5349b8cd15a09129aa89121665352f08f285392e412d29cb90c21fc4bced14212c3b8ad91240a5212914d4bd39161334af86a89d12a428a6b3e294ae93d26a23a8f92d5044d44d51f18a5046386ab1e27577)))))
(br 93
(k 6 25 0xb90ce15f50c918af8d627e9e9311434ac318a1932524e7aee0fc0fe4fc37972618cf8a615cb18af14955cc188714e4a45596b)
(br 151
(k 6 19 0x2b42bd390f623e5989318e5444e429c648cd2f665d5b16a514cf823cbe9951222244e8b5282b394558c8f93224a8e9732be2ac94943)
(br 87
(k 7 25 0x534dc30aab84e58f1021fce98ad2322644795b0dc9d352c3358d2c225c5985e18d2c22525685e5dc378d18966ec4e4851572a5af0b360c324c18cd58d6729c5247b28a67c2922455b26e0f42c88f0fe5140bc6b0964949d0ce27ccd8aea3a14e4dd3f)
(k 8 26 0x5694611d28631c9f83f18a29a4fc3f99b1ecb50c933411e6694e23a2c8ad93a2a4574a689d1521645b49926a0bc23c6b33650d3930c28cb30770ad2cc9f059946af856c9c9326ec5485123ad985393113e2252b1392a22a4671430f63a8ab09f2de18a11e648670d625c5a8b321c23cad16367c2cc3719b0ce67cb19bb30c5bc2ce649463f80c9264a30de19a478a91676ecc33061d43389f47c23c47d5d47428c9b81b9669fa4618f59c539730fe6ccb78672860a75cc62a9a0feaf8b9a6e23e6183f8d62863b92b15625859ccf8971865348f0aeaee1fc6383a847a9a2e41aa47a724fc638599433762995a03d17b4e46693123c3dabe15a1f8688b92863541f8c74ac262669568f82e4a894314327c354b30b9344534b508f4dc55861b6631d1f4742cc24c6295f1a231cb988fa722cda70f650c172355a718e2cca1a5625c9488718658c3f8ce5ac5f)))))))
(br 104
(br 131
(br 133
(k 8 28 0x42828c8f2a42e45f24c3e85498a5ecab8498da1222c64ac8995b57ca391d0961dc49862a7e21a3f88326228c4a94e1291fc5050d2d414e9f8b51ac29c1fcb918a668468b522c4fcb392b26e544b707f13f2e49d0b51293144187f1722dc3b9130e61f84a56313f2e42f8498e65accb89489359c9290d2ee52c899231bc2a4628b514b14c3592919a22c27e3f96e55c2754724644d6f04b048a524749290e48ca396f06b1cc8989d2cc2be9c94d2524c4a08585672ba4744e9552725ed3f0ce1392e547095abe258949470e64588f08e896518648c50e64c4af93916a28c4e89952c52d6f1472cd1f)
(br 146
(k 4 10 0xce1512d4c92fa5149b96b22620c62d2b)
(br 164
(k 5 14 0x1024e8cd1269495f27e14ea68899062b633853aea4e49594b)
(br 98
(k 8 25 0x4684694a1b4474b524630c478c910a0c91224ac52a725148697d26a414a09592f2214a708d1a41925396628248c9911f1562cce09591323ae3795f0b36ad2916f25629a4dca295d2ae1fca08992b64adab44c54808529a649522d4458cd4a4a29050cd2641b4b315623e3392b0a75049b87d13a1ad3250d0592342b68f90512e2ac8696113a535515a426e648730a75844e48108f14c244970b22742947b08119c428b50a2414348544a72cc6111f2464ac5a86715643531)
(k 8 26 0x2aa0d623c9f830c648b316e8e86f50c2056719320a48c4e88f0e625d0d26a2aa4e44990a2863f8618b733529048d3529cb89611265f42f9772ce57c9b84ea8667c9f87f63412613a8ea86a8825a9615167c5bd3909919f17723a534aa945272a88be53c4e56f56c5749ca462b60b52d267d5b2f6a795f15b5c4c58ada8e2ac598a799294854462c9129c3597712c14f1dcb9156146258b72b62cce386b50c2b65589311e48c598ce09124c5a87f27e14c598e614e23c3587324609e428cd13a514c347c50c29d0d20c08509129d0d16619a4e8a912a53430d1d1434fc24cc91329495d20ab196b03985a99f326324b490d28a63ca1aa26ccad93916630c9f97747cb195726e9586184c94e58c5c95f1922dcb893744c2ba23eb892b1565394321a4dd31)))))
(br 98
(k 5 18 0x50447c4dd1309ea2694889a8211a3f98d1da4d53928a1b44a50d1934ac2453120a5445a91d)
(k 8 27 0x5391326a4fc3d89b26e414a687f0d623c0811253925e1645c92907f44c44c7b11348c48d1d1294149f85392953498a3e11f44c4ea4a1372dc830a70a528cc904bc4b94e1224e82462c88308a19c174914a40ec5589714aa08c926e9c864971272a689ea4a13a4e54944c9898d2aa4c88691329a55d2b0a693f262519261315344995351c4e420c9c8770de598950e215c3088f116226494a715227c1728f8b315e2a44889f1062e2264a72ae1729291d15741455c8f8b320a1fc8f21a1669485dd232568996e12327e23c6b0b747c5a84ca524344f8a91ec2565b9632de29254454979252a695559c244b789f11e2ee8f94614111f4949487756c1e8949022349a8ada3a09c23c7f2ce246668a916a2549d12516e5c4948a30b71b49887b4dc11f2149912a22c5388f0fe1b41b4a33241dc928b910617c4944391e1b49342c30ced)))
(br 100
(br 131
(br 148
(br 160
(k 7 22 0x67c2645bc7f09524c56d1f59c2b44912329c21dbf0a304c8ee5a87f12e1cc1b56310e0c24d82eac216a254398de13228c4b8b329e2b4419632159312352451c3549188f166c999f2c65242ec2e9611aa868a32445bc2d2b7a3e25ccf9475f428c5a94f33e5a53f16754448cadaae10a6cc6156d18a65ca89434742145a93d06f524af95b0be23ca89a323e85825c4798a29d13)
(k 8 21 0x8f8bb1261462461fc3712e0968581b0b51bc26c5f09b2b41fc835e42ec518e22f21462550b0e2df8408c585193658c47c990b94bc5a85a95a21d7911f1c40cd5e49b51c9b94e1261395e50d11e1bc388992164dc8fb461612e25389515a4dc5e50b44c50d510c5102524b393f19f47c44ccd28e1ac4a88515b12e214ad09fa3e498c0a1a2261268f96a07a47d4316623e5d8334a748d4f06d22615a23e24c1a95215a26c3990a2d4710b8935306525512c255cbd8992263089fac623e5d97907143434653c7148c5844102f88f24c5489b0c524653957204c3))
(br 152
(k 6 15 0x15d15f2ba8f88fa5659c5754f27e246a486a8fe1cc474b50c524653ca192b43429c8692323e2d4bb10d4dc42d25)
(br 156
(k 7 25 0x8591f3121fc5a99529e50429d1d204a693511d21657c97843a7a47c4d86b0e230c9289319a1fc8f092a16a4853d1f2165684d87514a21c47cc326a2cca796315a29a8e8204b50ea23e4794e14a899250a723e2cd0b031a9aae252ca7a3e58c8e92623a9b89199a24a6249b8a512657cac90b4f4a49720c52cc5454f16a4dc619251cc4945c4c523ea384c84894e1fc29ca512e2a41fc5f2ec2ae2ba85ae216aa08c3135334438bb27a5650d)
(k 8 21 0x2be9594729e53410b60d51474b096715f29e4f50d14748c9289a8a7a46668b894d29656d2f0d51761aa1262642e972428629511cc5a462afa18ab0831a1a21a354208b48be2e4a707f6841b46287f2042cc5c8d50de1323546112a1aa17c4fd5f2ae2ccb398a0be5284ca9a0b329c4915f0c6a89222f23145454f21c2545288f90a52d3d10b12229447c8528c2b60ee11c4d93f2ce17c4aa3e494a886290e0164953d22623e8597229c02d0d2be5aa8207142c5d897a4653c29d132a249475))))
(br 146
(k 5 12 0xcd11f12344c9585c91e29ca48b896a10a528464612cc47c9ba628593f)
(br 152
(k 6 19 0x34e47c548598a721a5844ad534e44e54911f48c4fcaf8b52a630ca896b23251d670b54742ba8f90d2c630c8ea6e53ca088727655ca194d)
(br 133
(k 7 23 0x6a8930ee47c4b8369660b32c29caae18aae89f0b328c1248f32a22647d4109722c2645188f916524314a906b3342ccb50b524cad12912b09947c8993710617d390d526eb5862a321323788b0b928c9108b2543e823eb88ea2c227e6549a8991575c48f9221c4ac8b30a66a89f99a15229647c409229486aa3215e47ca309ca461c4ad14a2e236889a8215a5a94e0b094e55c959aa60c9491326e1665a86a8a329551)
(k 8 30 0x468a50971b45994912f2861f44c8369aa1365c8a696a1aabc8c314a1323982b952246b784ca925ac23c1852f54446a2615153c4c8c32f21fcaea3223e44d2b2c2628548852522262d4528b3244524ad09498a23c5c89b1c45051d0ad5844a4a695b54447c4ca329c86293916a5ac2a5492562d6b194b2ae584a8a7a2d21661321aa36a521c40c236a8227252859a92102504ad1413345aa2608f47ca784792e2bc2529c9415bc5bd4d2925143f8a0ab64bc43447d295c48ea4611f3552b14d0d556c8fa322922724c8cd16a9e89485e45c8da22c23e309225145344b12a2352f19a2d49eaa25393f14114e5d81d4b492947c9c8872761ec9b9461394a4958631aa49947)))))
(br 118
(k 5 17 0x4bc8ca2627c918cd28e2eca926e30c9292b16a50498939)
(br 149
(k 7 30 0x4e49b8c70e2a68188989326aa162163e98124a30ca794321a5441aa9f84fcb893b26a414294b7664244d52a630c9291921a59c9ba722ee839973562e248d3d28217142d5f19324a5746191d2765055109fa1657c5999731a08f63d511534f46189515e48d6310d2ae2bcc7a9624a2b59f12551ca7852d391772be30c9f89941c5054d1aa67c8e90547cb9)
(br 92
(br 146
(k 6 17 0xa8913053c9d23e2c95f09d20ab893b28e54ca893709d22641c9b9ad11f4f423d99296505590513548ca722a24a82750724650549)
(br 140
(k 6 21 0x29c0e2539aa44c634cfa9a1bcb1a1654c354c588f0c2da8569135bc17c931672eca893b25e50c86856c4bd2926e2b4a393f091534a71262ed4f11357444cc3)
(br 156
(br 131
(br 160
(k 7 18 0x14316d57cb39b32ee6aca794b1764fc13630d5b15b6fcbb8bb93a13653d6f0a3694314bc9892cea5a3e55c4344fd5b58c66459c81176314a6a462e2246b3a8e28653d130ada9648c479471135848fa162a228c5bcaf93f5a535)
(k 8 26 0x9309309311e42c438ab244518492922dc53ccd2645344991f11a664ae90511e524ac8fe1225d8518991c45484142146285113223e408b316142c91062524314a914a171244ad10b4dc61085a3e4f59911d52c2450d05190220a27e94922294b8b02334434b08e25389a92f25242c27e8291d244645891791fcac93a27a56ca793721651ca1aa22c22e28295f3024f42044fc8f92223a6cd714a44e83151d2346d4c2aa223a50d491291024c8b894a066ae8b899a29e414cc9772be524b888d2ba29449ace1712a438a9a20a52ca8a1a5a85194f2be51cc08ada7e29c0c25e5611028f89193f5ec51c498a314e6056308323c2045a87326a2ed0d13523ea88428b544c58c3151321a48c9f8b5274c3))
(k 8 28 0x12f08118629c3a88d26aad8a595a1cc56d7727a0fe6a8978af0c50a747c339510b71bc578ad06f1ec5bc4c88d27410c3d8a62ac9118936a544274b715a24894a7a15a2ba4c93d1020a2504d50a72ac5b1610b60f6ab98618916ca49630e6282ae8c309d314338812942745696a31c58c4c86f1862d4a493d2ae13229c529610ab4f494a5e07b4a4af11f5dc9d8409513024a4668912c62d56f1fd1309118e28c5a92614a5d94700f689ab6c787310e1665794b346226b79632a632aaf9472d614a9ba160ad16653c638c314a2a45a92323a5351f17c16e23d1315e1fc5294d29657ca993b17651c2fa0a17947c8e8af2c6524b39290b54dca093b2ba30c4d94329e4bd3f))
(br 166
(k 6 17 0x1075044d8af11e554a792f29650c2de83a4607515e5e4912820da4c8952168988584c922358aa88397652ca991d2828f841ca92826185051d54447d47)
(br 131
(br 160
(k 7 26 0x9783681326c184c32be21c2595712353c59d3f03315a858b78870fe29c6187a0a7926308b218a30c6716313c59c7306169447cb18c32ec3543391f18a2ecc19b72ae53c91a862be5b4a796f17158cab943292a384290636a28619a3a1220a7355710de4fc8e8ab28a53c3990b2462f8b191d2e2434a196e2b618686aa20e6214858b1ace47513)
(k 8 27 0x40a1a15a3265a4a49372f655d1d18a5bcb38b313a3346d5513022a28696a28a418a891d51c474532462c247c4188fae24c82cd4f44c5c4c084cac214ca890d2ec1492444198d27a57c9a85f23abc91311e68ca893723e8582654f11f1355849f94921a27a5a8439761025848f935176154c094f2cc524ac95f31e2ecb893521a51c85aa2308c529c21a2d429cbb306b89452f253c4089fa3a306ab851af62745458d0bb1692922a45d95a66caf9452ae4fd6319b23eb088f96751c2b45da4610a1b49908f18a5145a867106604af8950c22649a96744cc3))
(k 7 20 0x50c2dc274b31aa1525bcc544c49889a164dc11325ea0ab642c538b347c244b093b0b748c8593555429c91b3613747c9795730c226539852a217c4192f0419550f650c4ca26598898d64dc4991f53c544214912162f28fb1a1431326a97651c29e13a4bc5496689a3a1131ec858b32d415a2e26a93547c5794f30a29ca993b16928c85957414286504bca3e48c9d8b326e4bd3f))))))
(br 160
(k 1 0 0x0)
(br 134
(k 1 0 0x0)
(br 84
(br 148
(k 8 24 0x23e5a423ab08b316a146b8a0e524e093d0b514e40842d792e21342588326e524c511d11f5c4b493f2768284a8488d508f42c5794e26c598918ada9e628adac241497937276c882b629cc692f15e184916442c9493822729e89d0a7102b086aae210285a2654c0a742cd516a50c5c51d25e23a31cc889511e4989d226ca819a8389706a4748109923e54c2588323a6298609744c1868f8568830ceb795711360cafa0e226478a79132dc47ca328e32a9b81868f94913a1d4668aca2683a5e4ec314b30cd53450cd529654c85aa229a50c498bb14647c42cd546447c3145a4a1a0e20ead94b2764bc40a9e12c47d3d062a3e9f8a332a20e4794910709fa9e62a4654c5a48288396ab889b21646471)
(k 6 22 0x2ce272538b5af668cd50a75644e45b8750f62648b03d88f354bda6e23e5291342cae85e4d54d416f51ca8ad647cad8a316b4fc4996313754c63859b2a13114631cb095142d5d11f2ed4d0fa4eca7823d514bca18c3))
(k 5 13 0xa72260a31b4b326e6345b92929e50c9d92f1862160cd42c9791f4e4c5))))))))))))))
(br 102
(br 141
(br 104
(br 156
(br 118
(k 7 27 0x5b9292765642de94af650c9a854d0b24625c9e841a2a4a52d1550ea3288a8d61435558d1122044e85385388f262519431552dc4497a16e50c548d71442a54513147c29c5e8f24cc499270650b242c288858f2214bd92d2865784590b12e2aa5193324e4ec4989f32c18a224af93f42c5188f13a5144993312e18c9d93514e48c8d09f048a0e1b50b2665c921)
(br 136
(k 8 20 0x9f16715f4c44dd0b29c4d46ba7e02e91653a2a11a4785791525c4f45a87913452c8a95614e1566586724c1324990b10a9484985a94e8f810a538972d44994222a132539863222264cc9b97127a5ec5589f5349088fa7e2d41284d13f19cb908d1166549a8a712e5344285a8920922e88f92f1062143d93f12e3883387b10a12e539320e28a857c8d1645149983927e47c369290920f4408ea2a4c509594e3145c8cb22650c4aca115647c9093f2742d4998af8b550c6192722a6e82dc8d0a742c5a92923e454a3)
(br 94
(k 7 23 0x4c84c92913f42d55186132658971222ac5184490b41c20e448ca2524e841c8faaa9a857a4e23e42c8d10b23e3c85b9351074a4999311455c429d0b24e22a578ea22a29c57a2613a15e85a861465bc9993d2a249c4c90b28420e9a92f2624f447cb721686883847ac6234c292316a4c43c84527e5445793d25e4cd59)
(br 134
(k 5 19 0x3c93258c4b8a325a838c315e2844e8811264c49e92f16a4544d4c5)
(k 8 31 0x18a9a92d234155454b6a9a5ec969320d61d448a1612e4289a8b7224454859460c50e4918c32745084c87523e5c85194330651cbd9510ca1729695f25e23c4b8dd28a284498ab1864557106d23e24c9193d12326e4fc6b8b742c998ab03c89116c96a2a27a35ca31072e4a7050a6e4acaf1072161b45084d28a4546193d4940b947ca19592764cd3548447c0e50b0a25a89789798a2bcb893722a4b44551f27a8988388920422a1748586309a2bc42cb92649f820e448af12e5ec9595f1724fc8a8272dd9115614e2fe4088331442c930896e4175510c52d410262a2620e5349591312e2d442c6b246d6816a558a73145c8af0a22286293a17258c618af27e2d489a8605920ca90c894741caf93f12627457841a2a5c41528396e2e45550b15514557d1f27a18a919512863a8408c32265089fa4e2ce5548991f11e4fc618c54d42742a44187722a22453927264508b537529)))))
(br 107
(br 136
(k 8 25 0x14e22a0864f8b512f48c1d4af2dc99829ca92342985d0af19c4b84a8b51242348f05d28c42859029c512dc990a711aa483a8af11a4cc4b8b51325590513528425c5f45aa2a54c9f9271065e425c9f9154a498894902246a182fa6a0ea25c8a8b510250c3b97f32229d3d01c91e4684fa1611a5089e90a0e62344b93216e4551f2c407a4b8750e21844085923e1624f86520a144338a29210ca29c2052920a5b8398f61a43688b09f07b4a4b5098a3e2624b8590d2484ac95608b2d51511525e47c4c9526285245384d1321d4a908615cc68850f65e43085891a14d4dd0b10b1ac42d2711547c79)
(br 131
(k 8 29 0x58932090a6a515532964ecab9472de16cab0f62a6478a993a4544489709f58c24a94a4627ea18478c612e41827cb793532e5889d91e2528a9252fe2768f94625451ca197f31222a4a4c6ada65c4094b0ea5bc1c5510d624a469050b79469aa9213227c548de162858478469060dc258b50ee2444a8ab23e1ec3182551f28c47c6f08327ca182f0a39621834fc162b78de17d290e247c430730da8589091510a2d4558950c63583a8b60712523998a2ce9196e106286479152164fcbd)
(br 144
(k 5 19 0x13f25227ea39510d21325e92f26a624bc94927a4cc548ed13a45c58923)
(br 134
(k 4 7 0x2497a4d40d442ab24144c91f)
(br 66
(k 2 3 0x2163c889)
(br 164
(k 7 27 0x5351528c2c4af1562f4a386b0ea1bc22a4192b2e648c359452b2494968a72dc16e8a95123c4a49d093a2a2c4c508a93f4a48b88f2b251c62ade146988c796f24e3b8584b108f1529492505749c5e9595fca19530a6ae29e93311a26497935)
(k 8 27 0x1432dc1225b8e62a41cd1f07b2bc27c530891672c6296989454a41852509296e419811252c2cc8794544c42dc6545c56f4a444a2a1ec5355907b14c92839aa60b6a1aa22164c494af217f2de47d291291cc4c4af0f22488589196321650c41a524aca995d15d4d43c97b1741125b9591c412a578830ee1c4628b112323c8f89193a3382ca0a152095a528a96e4d44e9432ac17f59cc989f2de534c7a524bcbc8670e2234939351634ac9e9432b24c45a92e2529981622e29d97b455551294c4388aa9da6144554d24a4f44c51f26624e9189d2a650c9a88d2b2518534a90a34a4a3933246564a994311a1a43c93d0e24d492a7e12728c2a4a718a2349a858a7a2663c83c9560bd454558e20954557924a564a1857a168b8245311332bc4185b98a27458885aae2629e89494e15e8b88f1565ec5189727e51499)))))))
(br 149
(br 51
(k 8 25 0x20c20d21129242a388d058926388950cb22430c9faae0928a8484931564fc5151307e41cc511527e2185593e18a1b85b1151b451c910ab13e5a84885f27e27417cb51ac32c9f86d25e374359720b141c3590522a49cbd08993e0d64b88305e6fc628d5a7e4c4278ab25e5b844cb73b441c222398892c4368c51072d4428bd0c62dd1f0c6a2a1864792120e2ac5a8dd27e1528f8ae24216e1ec8291110a3740be5b9451cc9a8d62a44796305718ca1850d4730c23c5306b11e4989488f1b4af)
(br 45
(k 8 34 0x11304b94e52c1b85330654c2f86b10a14e2e94316a32c25c730f60d641abe10c2265392615c23d3715f2dc4452714d0c5445771514344a50508318717c079430e644c829372ae49c2185720ebf84c48a94e41ca18499561cc93a3e11118a5497720e204558b90ba2267692517526412d4311123452494a0a2ee8f90d11129a9a888a4e20e4285488520e5a88f96e4f84b97731649c29d631268b88a89309744c869214bc24c165131132243585d2864345a8a4a4e21aac92111554412d3116e0d64f95e10a4a45a84c96232cdd)
(br 152
(k 6 17 0x46a0e12a8894b08615e49854afe2229e849a86222938a891529c4450d0558e6628314a72a25352f09920e768a99114d42dd1f)
(br 187
(k 5 17 0x1525784b96a2dc538c526a11e5c89ea425751128a2444154712710c7691f)
(br 57
(k 8 28 0xc513306516e948c545444ced29621432d3511516e4d46b1294f43151113307d1ad3f02c8ba9529488d1da28a9a89141c455251150a289f6c43088995e4fc454a90a95d4a58854a4510b126654ccc88512244cbc89d1334d52d0515472ae588ed07d6342a5111074d4a585e13f32c5144293e218a388a95e30c658ab25a444571533062c49a8af16a4cc5153f5644fc62855a9a828a89132da20eaf862a0a9088991515630c2a4af24c454368891561c49f8b747c1268884cca9454a88430ae8b84b89a9715444993d17a2bc88a1a1061c4dd)
(k 8 27 0x8a89d0991744548906b14e2c45491137450d3f0a924c2248a9451493741d5570549269f88e14e5a90d1790a696e4fc888c54a4658a5933524554591155444a465a8a2520b28a899a225a82dd29244a18888588992228a88d1da54888b26292968224af4d430d5908d18a10a44a0a11e3b4ac8244d5b1a186ab912234558899960ab55d490cb11e314a1a8a2d5071492522a4dd1354349708a8cb094869071562bc3585d1221ec25cb511e14c9f1070c329c5889d18a1621e9112664349e97f226514558af25e37425cbd1da9091f))))))
(br 79
(br 191
(k 8 26 0x48c2885ca0e1e47691312e4c48a89882e26588f28c5391f4a41550709ea224d5210a94ec106839562ae23c7517524e4c8988aaa42288aba1a20e265131311e42a43a899126132288392a25d43c9352864348992724a215452c4484a103997215290a0a12642c8d0b920a3b48691510a4889d8888286948891ec5b04a4eca90a726411442890b2a2523a8898ba5f447894a2a0b6485352c4484ed0a9112828948418a74c4ab08291e4898a14e3144c5071071072166291f14e94894a7610a4683b94650c9396a22a44caf)
(br 184
(k 8 22 0x1da20e49422441c610d4c093d2b22345b12554426a2da9a2a2a389395715e85885a0a15742c16434a2a4145086e2ea49c4694d27a42c5ba62065065084478932c424cb91152161ec498b92a2a685c95e20e55883a6a23442d0528c216948692624540ea5c86510223c198a32dc7692226e17285959262234a68589525a89d9070022543d8af0ea22476896a6225aa3849c488ed28e1eccc91315e5f5150544c50b09d144509252645d50d0b50ca224288a121a414468ed29a3324c9810b51645790a14516a5397b24e14e858a299625ca189393a13a558a32262bd11)
(br 170
(k 7 23 0x30e17ccfa5249c22c9f91225c468949da18a8294d08908942c94a620732c4a109488942ca3094a0e55859c538ab4a462a2a19f41cb51510695d48f95928a4f49696d26e0ea9881aa4229a4684e9da2ea829522164a441c9b91647c5394312132c22d8b14d5dc1b93b24e15682932029d9f59d531464142a6948a722a235072865bcc592752442cb91612b2868af)
(k 8 28 0xb3a2a1455348a93d24e89894aa612e768a6ab21da448a4a462be9082ae94a5a62cc995d2d654c449872fa28c9e97730a48cac92160c2228a93d2a25653713715f454448a72a250c7698316a98894a7629a8285392320a63c29ced1168388a862a7a86824c5f2bc28c4e87511619c628b127a5eccf82fa662d4498b38e655c4c4af14e49d0b03a8948ab26a90a0e254a690508b2244889319f12229c7b1230dc54c8fa7e42c2524886286e8a82c521226454488c529a254c3a920e69986352912a4945c93d2924849b92721a414ac8a9a7e22a8585594e0f699883a8614e9196a0f661c558cb1222543b8a6a4e05a468a925c0fa8a8892bd47))))
(br 72
(br 184
(k 7 20 0xa915620e25eaa96d1324b4b715549c0de85a8628a898c4a6a9482dc988b529c938bd0318a91d45a8539372da57c9386b65496a2aa488588922649c9ba0a22a2f55114923414e5b8a11322348508910b4d4710b7a164554d0a91121949a92322e22c5090b1461ac538810e224c468b92a27690d)
(k 8 30 0xa91152f48587111a47c28ced0a7156524b914d4141da4d5292a62ac9892f2165345e88112926442c118ea22a91855a0a50c4fcb912720a57d492dc2250d09aaa24cc27e839154a424c6107529c8588591a264185051a352c50c7b21a4b5470a396e0b751c5a94e4cc4e89997a3b52109910a1291da4d50720a224869132925b87b126274508a931453422641ca98772dc458ab22e4b45ca521965a85d0c24cc508a313a1c4275350a342c4a4930b92924684698a0b74a4968c526e4c45593521644c868b9146538658989262748104782a4a713a24ccb4a4898b92661e48b8bd1ba234a390b21a4c82dc971568284c92322a4845e8b93b563))
(br 65
(br 177
(k 8 21 0x868a9a0e48ca326a15f25d7b20a22a88851a16292c384784794e10c9a90b0a3286378ab0a332c898c54a42f828c8890d29d2f09ba0e2a64349a8461da4dcbd1724145587b1121b497897af63384bc5b24c23d47033a6e15c4543794e09e1bd0715f26ea389e93750c564ed5144a4a19372924ecc59311262868693d18a4d450d1120a44c55898a5e3b52106d07728c628b72864dc3791349c286a393d31611e658ab16e414629732624dc88857226111454435134bc29c6f2fe42d57)
(k 8 32 0x15704f06e5150727a2a630c9192d28e55c51d4d3161462357327e2f4979271264f42a64c4d1897316588bd12f3b43b5231261da5389f95f2ea224a885d17ab98518e21464bd4d15620e4fc2e8bd29a6189492f2465cc93aae8a8838bd15224c4a4b128e9aaaa17b4a49897f1464b49293d50c454a39231554d476a6e28e3b4a897f2aeac8948509da49c9789527a50c468930a94c49b8791963689488a8be89850ca9a520a133a5898717a2ac25ca751c5652527662cb99311474dc9789327a3b417d134845445e85b94326a554368a323d0d0dd20e5c85e847a8e49c28ccb26e50d0511517744c4d50d2626289b95725257c9f89333e85911))
(br 81
(k 1 0 0x0)
(br 136
(k 1 0 0x0)
(br 58
(k 8 23 0x28a26a999b904a28a585210da26441d891072f4485491ba26ab893d22a28a47ca192127e2928a9a326661c9e8939ba1ba3694b0b918a4fd054a45bc4cd1548c4cd0b07922a1b50d1512c22169a93316126a98837157266a68b91da312534b0a0a152525451311b42248509d1962c450c25c7d27a17a40aae12e16c891264cc4cc8f0b121429c6d07b2e42acc507b11532c839520c316e4b8ab28647c5389333249cd09311162bc5c95151482a5211530ea689788b15249c124dd0ce47c578a717294849c54a2a22d711153b4ae8768829531dad4995172c088aa7a1c4991232da5fc828b091a2744147112645ca19373322646e9491722525e8af4842e44c96143555)
(k 7 25 0xb53744d4468b91562d50721a31425c658c516a1d86b1071ba1ecb7a2618636861aa648c2a455a2a10717d3f1214bc0be8995e11e226578cb0c51b5432161328f823d0727e4bc6e93552447cbb889ac25ecac9492424fc658a8a6e42c9196e19611c9e95520a54c918bd22a434a193f18a1ac4a8b51722ac858af0f62dc12e57a264bd57))))))))))
(br 136
(br 139
(br 107
(k 7 26 0x15115e22a2bc4285f2da2ac2bc630de5388aa5e48486899a5611a3587306d1325d8b68f622a94856af608f1152bc95a664bc42973132284519621464a49587b2922c4b18734d42928a9350a9514a692b27e9884556349c49c22a9984c94e4a4af2c65fd2305190516a2acb69632fe2843b86f2ed430aca6653422d2f0854fc3d92317650cc5)
(br 101
(k 6 14 0x4d49389d286234126488c313a548989020e29984596229a4ccbb9271860dc4e9154ac2869f9232e44fc9789111a27e40882ade1d4918b107e2e4c50b90b94ccb792323c2e53d)
(k 8 26 0x2be5bc2997f12611e518c90ad30c31c64a5e15a4e861a462bc9f85895f17208a9772a491b122e64d53325226eaf99226e08e9a923634b68b69352b426e4793f54427e5695f314a708d1311af12254979186564a696d27e4a49e9351d3544a713ab889b93122a4fcab92913a5c423c5392648c628d618a48cbba1a2be2bc2844689312a244c48b12c652464aa23144c5352ec93831414698ac64789315e5fc9e8c92e22749184327e2ed430478e21425785395229a9a8afa5226a989af24e50c4549d08aabe2a42d4a713a284ab27a22ac7829c4297731655c50abe49c57962252274ab8ce0c91ac4e8e606b0a65455f1264544a98e14e5c83d89722a6288a8cf94ebf8538b911e3b89a94313a4349388d12e24c399632ec2bc23ca118a29ccf98626216aa893d4bd2b)))
(br 153
(br 107
(br 110
(k 4 6 0x16d2c42c53514342c8a8b5)
(br 138
(k 6 20 0xa48af5b42ac1f45385308f314b116a144c28751372de6595229a292255a54fc15eabb2e08f5b52b0a94bc3151f17615227c478ab16218a4095a28a5ecc913d1621c50b)
(br 145
(k 7 22 0x13e06b1cc4b8712da4bc6598a254314ad0ad6bc4fcb9977142254429a335e534b689910e4dc4f94e1895ccbd94614e378b992f23c2320a654ace484cf94529a54c9f9632f65785757316225ca69a7326254d186f31258cc39772ae0e662976132cb8b39772c655d0b)
(k 8 29 0x12e16b29cbc97b29225417d831924ac22ccb1621d4292b292b1652c46489525c14e9ba9a4d43154305151929c5a94614e2d5b94fc5346f09723c26414e4acd19435f44a87325c3689f85f4dc9795e11a27c5189f95a1923a92b2861ac4089916216d1f0b50a725c3254d2da2549789b95e32c308648ea0cc398a2142558b386598a1bc4f9a12ae5b4b18a6b5e23c4fd8732e6fcd98a6aa669c5cd2f1492da4656f4a4122a19352b2142558b10b14a4cb98914d5b42acc50b12bc8c8322ca9832ee534a996516a48446a7e2543799714d5b4992ec2ae4ba1614e1592c6585a51a559cd9957272628aca3227e8f8beaa628acb854a7a14e59c8faba2324dc9f97628a4dcb7a162ee4a45893d12a5754314353531))))
(br 149
(br 140
(k 5 16 0xe60da4f8628f625c538c28ba20ac89290a752465a7e38e2ea2eab5977574b188f1564a53127254c9a96d)
(br 98
(k 7 29 0x2854d05e49f27238d4d2424a4b293d2a630c89963292c383d84623ec79c936659c1cd3f07a1875dc1cd3f2b238c9726e142558558cb4c413e9f8d20ca34aa48ad2722ce658bea6e0f5150488991422a45896323e2149f18625c8987105b10a25c9f94e32cb5)
(k 8 26 0x5aabe3184a8ae9514d4aba9a0c61dc539ba12e1ba319562b2302a6b1e05f15e59c1b84316213c4b8dd33a358c34fcba93718528657ca996d0a9aa2a6850a6a286a49211374e45359103eabe6e8a18538d28289f82546d47c478b91ba1cd730a8a9a2e44c94312e524ab1c425c53447d351c46e9672924fcbc9212eac386597d4c425c9f22a2b2454bb93d16b0e62d4588c732e694be9752ca2e4b69671854551f14d374909310dd54c0a7535731aa32c5787b30625d51082a869f85591515e375490a688f544b3a6e12a2f2674254ab0b2a697707b4d45e51f1022b2988970812c46e8e313a302b28a68e34540a6a6a721ba90abe468a68c893e5749e9512921f45094318631c9f85395e4d429c970a692e89829c9748423c538971ec0a65393d15e5f4cb9491560c757c754c427c4c5a32c444c5397238ca9)))
(br 113
(k 1 0 0x0)
(br 156
(k 7 24 0x11e91863d45156a695f4dc988cf94e544bc95928625c284bc8ab28690865aba54c9a8a1a3261c27c549c9232324508af9152da5684f92e5bcc38489152ac618af2464a45bc988b5a324544f5772a2152af88526a538579192e414e8a923275670c90a931433e3696b2de5949b98753457d3123214ea885597230ca1a3e23e246b3a5e19f2f6a698f25e27513191226414dd)
(br 100
(k 7 23 0xc89370934c4a485788f25c2a5151724fc254bb246374858bb82ded49634c5672ba4bc232b39912a6594585374fcd195712f232a4891a5210e9e8aea9a09fa3e9b92f544618e39a32c223e5dd912522bcb19492ca9a8dd15f2522deb18c325c57459d4527a544a693565c59d0b14d44ca7)
(br 177
(k 7 20 0xb68899ba5242d4651734c4c1898ace18e44c7b09f48c4a515059cad5bc5351329c123264b593e69cc19052a2484a18c72be9b85ed5f14d252465132422623d86f33e63ca994922a2be595371ba1454dd232444c46e9672462929baae2263744c4a726e4545590b2462c4af03b2e65d92f)
(k 8 34 0x2a62e4baa3e3748a89923248c4b95708f9221ec8c92911f2643589724628c23e9b89612239a7e26257862a9223e9088fb2e30c4fd432ba0244bb366176d788d0ca60d1f2ce9f8cb0b623e27c3288d31c3b8ab1460b999d2ec5a88b0865389b8ee11a5589309132c978428ad27c2e4c524636848ccb0e22e48114330c4fc73167167264af02ac6d13e5d8c71371dc518872465b43995725e2bcb394205329cb3890a464d42c88112227ca18f614d4dc8f04995a0ee858cb31254cab8810cb13e628aea3e988a2a2615a0a72b4489322bc4f92f18644c5088d1024b8524633742645695925257c1dc8127a23d15634196bb96527a54ca68a132e624bd8590e25b4a89572de4bcaf8c53661966189b9022346354312e4d4898732422bc6e86ea3e588a9)))))))
(br 97
(br 113
(k 1 0 0x0)
(br 100
(k 7 24 0x21961322a684f48fa9a514b19b3306265372fa61c9784ad5100f20d3f0498be8c84ad3f15e17c478f614e588a592f27e4b88f9352e2c497b08f9572a6a6a2617612e31c478670b64185195a2bc89a862a26e85d92948c47c5492b2f64c515)
(k 8 25 0x25247c4fc8f8dd1a4919310bb53413f47d191441449188e2a238834831a529e96503b8c611c979571ba4c4b293d0f623cb391310e24d7908fa7221c8c8ba0e20d29a8dd2744089e8438d24148d04187b2562b4bb08347c5188715e44c478b230e23c29d3f12e4bc8c98a14320c22c41a3e23420d2b12114653853aae15a4a42b52b23e97832c5158c4bd890b712e55c55ca75bc25c4e8219962c84fccb0be4ac4ad2f19c47c97a2612929caf2a451447c5b88d29c5182349f94e32e4197614e2b443054906498218935ec2a45d8ce2425148994d30e59cab88f9214ac2c8bb1570835148f85d94e9f98a15d5149785d9468c9320a74ac3c94312b284b391312b32c23c8a95a464534d1a460be22c4296f1421f82dc5f0ee5d89593f2fe44c919152de2ec9712b374b1)))
(br 90
(br 195
(k 7 23 0x60d491961ac959ab35c49cb38b707b306a185fcb99294fd7b06b2c432dab2c627e958be0c527d6f12b1dcc499705f12930659d492865845196f57c27ea18de09f24c918bb32e1bc5194e1ae5bcaf8b3996858919154bc13d29d234340bb50c6b162314bf8568951722349306d214c18c70a6a861bc7117f1dc5acd713f29c4fca347c898dd)
(br 202
(k 8 27 0x4ad3d27212a1b42165c93d5443092906d31427d4909f2a42ecb1534192538b92862c4264770f632ca325e04c9762dca893d0d66b85d82e4910ca6443e9270a643a3e2a44a85499622c5784f8c70da2a419c17c9132c579260c62bc4597b2be1c4399920bb35c7b07d09735cb10cb42c1eca311f0fa1ac258b116e35cc992b13e2442f84898a53a7e0594971766ac148690fa2144fd293145187915265c379ae42c28c4b94e25242d6f0a73242dcaf0c52e497a4607332c3b8a70972deb18314a94dc4dcad2be34a57c91a922bc48c9f0349224f43d86f0f21ac2e8b108e42c5792614e2c4a309798a25e4f4cb1464c84889347c42c27c569525ecaf86b1325e48f927325150970af4f49c93723e4bc58a2610b24cdd)
(br 181
(k 8 22 0x4f9ae42c314a693f12a0a6638b92ee2c51f15e12747c3788d2165d856898aa63b84dc3246d42cc49972be2bc5d94e23e24c958862be4dd6304f98a26e858f626e1ec42d3d1ae5181b51f25627eb987b12b57c5fcd71562fe828a6b062a6d190d29258c35cb394612b2e47715f2c5510ac9a547cc490b0c51521165389f2161e44692614e5784a8e61523e85392b1dc4ad630a91321dc7b02391f3244c94614e588578a335d1504994e35c389272164b88f89720a5bc3d97f2be2bc534b125e898dd)
(k 8 22 0x1ae2dcc89570b106b2eca1a4e4849784aa621ae3d96f29216e9e8499520b747ca714d44c4bd2313d32c32c4f8b3a7e2bc1b51f42c2c4dd06318a2ac27e628674bc378b715e15c24d1f09798a5385694614e2585c88fa565d8d188f94e8582f90b32424c00ea998d3145b8c697558c2dd1f0af42c42c4c55d50c4543751f28c86abe35c14c18c53a5654c544c522a32450d0b0990864f4cb1492c63986b94929a4bc538cb2a6324b115347c6e83145f11a12e978bb23e12a8a84ba1614e3d84a95e27c6e9261ba2346591f28d7d1492723751301cc9547c2349325e2724acc516223e858a1ac62ce32cb194e0be3d84694612b29c122499964b829d31073254a487b22a0e64b897ac60e64f85d9466b83d89744c42cdd5cc5445349941579))))
(br 83
(br 137
(k 5 17 0x4d457d532560da9b9611624a457854a7a524a28369571c63d8a9aba14d4acbb92e484c392f)
(br 113
(k 1 0 0x0)
(br 188
(k 8 20 0x2ee55d7315719213952c525574c412ebfaee2ae4f8bb15f2bd6312b48458cdd09f534534a895f326524bf90b2329f84bd2b10c4c48a9492be25e2799604ca7e6b84f21a1bc4f88f2be4bc3248b14c22c4a4c521a65c9595f0532ec18a958b63666586ba7e2621c89896e262859211ba4655305dd530c922c6d22a2c4c18418a6b62488dd33e8f84b82d84e45721a54c32a321165592227c47cc91424843c82449710627c6598b1ba588b906d2bc930911912b43245d87223e4c8a111f594a488fa7a2ee35cb10b127a5449a9ba27e2383695e1763d8b909c9225b86484696e8a8d193942c464cb0b1434a3)
(br 195
(k 8 22 0x16e19226853106123134d72161ac22d3f04d57c4848d13f4d44f45b8fa1725089183289a6284fd1561427e6b89faa65bc418dd2ee57cd893925e32d1908aace2da464a59572424bd73126b58a488c92954c29a4fc558b13066345b9972425dd532ae454d767c2da58cc89a129262d5f37e64cc280b638abe8a89ca5e4f423d7f24231a6e88ca7e9586b8a49194fcbb1932e65dcd98a5946306af8d70d99469f851b3e13f5ccbb2428f8979672be42d0d)
(br 145
(k 4 12 0xb78dc8c94bc9889123261442d3f29a4845d957)
(br 144
(k 4 11 0x13706d47d6b15e35cb19531ba6c4d1929)
(br 171
(k 6 15 0x12f134b7983172624a494d09aa7e5bcb189a95e57ca88b2aa61069585196f15e59c971731062ec9f09f26a858a4a1ab5929)
(br 181
(k 8 23 0xbfb3e8f92f1152bcd999754c3d83584f82d90547c5596f22caf84f25e2ee47d371062e6c5859d4527a579262a60d64588627e67cc588315e42ca8b0611f464b297d22a5242455f26e1ec4193d2e64fd2b017d3f314649672de23c5c52f26e16c8a9831322c43d8af35c35c2f94b22a2645584185f36260c8694904652c4ac8714d4dc910d751435c7b19f10c5dc9f1530dcaf8af2ec2bc4890b37432e4195f15e59c971511155146b89bade464a69531ba52c85ac60af3246b8ad1621725d836a2a2be478d186e2becf86ba9226eb785484e41410685a323744646b96725e4dca581c9ba57c2385bc6d2ce54c9a93d1264bc549721ba0c8b147c3463749ba3e5dca297125e65cb3898ac62189f92e434a3)
(k 7 23 0xae434ba8989164bca5a3e08b47c4197505f35c588cb2565253f15e13f42c5d92f25635cb792e2563d885ac6173514b78588b91353d058a326e82ee8fae662ca59312da584478a92c65249793d15e2a24f4a596315e57ca6a6a2c44fc971353744fd0b21a32ca3)))))))))
(br 76
(br 113
(k 1 0 0x0)
(br 145
(k 4 10 0x1ae0f26593d15e5f48c94925e23c42cc9)
(br 101
(k 6 13 0xc517b2568a85b8da2e4548489620b649c50c971ba4dd0b0aea16498488dd4a4156469051ae5184e87951423521)
(br 188
(k 7 25 0x1560da2865c8912ec47c730bb1f44e8b11193141ec9891925e248559312925b88f8b91062d8b694328424caf0a10ad20c9705ca3e3b8ab86d2de47c8f17d1068a83d94325445448af612e8985cd8d15e156898c937427ac78974841722845889720ca30970973145889e8be4644856d0bb1ec17c6d12a29a49d0b0bb28c3152f0c6a7e484a696d1624bd1f149374d7)
(k 8 29 0x8f83684f8be5b4ab9760e620cd715207327c9088d2c40d627eb993d0b62f96d25e6289d09f11a8a85351f24e2e46293d30e0a21b4d732655804920d6b2ec548b91ec1ae1ae9886d22a61cbb2be47c9085b60c27a4f9831dc2de1ec8358c1dc858c609547c5c96d29258c4e96527a5b89b95e0f635c508b122a5188591526e13e0e69b89d5cd67054d1f5ac5796323c5ac5d90b25c35cdd0d724e1766288ab0622aaf8a92322dc5cc9f9212625651f0a69530b659c3d88f2b2274c193712e4bcaf8b15acab862a7a37455d1515e2dd8d08358c244634ac09147c5f15616c4797b22a1dc9592107923242c9e8c9152368972ce2bc6e8a324c02fa3e5d9572de9f8af11e2044e8589ba2728589715f4c4b690d2924854316f1ba89929)))))
(k 8 32 0x4a84a9061cc2eca12ce0da6b85d8b7534578a311f142644931311dc24c8f1191921345b86710223c578a91629589d098a163d8648ad11e4b8c499644c6e9491c615a15610e1c4b6aa61cc2b4830ad19c4a8852ee8f96309125e6b82b4499424dc314ab2525249f05d98e27cc906495a2351513a23e35ca30512dc454af05f22a1c4908af146274a909f89f09a4bc4a8e624c7b0bb25c17c5789744c226569ba1152ac4e86b0f24a43d8af16e3248f08fad628c2196313544c2b51516b1d46e9292c42c4cb1c645842d4313d272464cb1c6918b9)))))))
(br 100
(br 140
(br 133
(k 6 22 0x6e8b385b17a57d7724a454b987b3161cc4f8bb93f4dc5789724658c20d431674cc2864ccaf2a659c4c44493e15ebd84f9221372bd450972f48f8dd35c6388f89904f04625c9194e27c399332c62bca3)
(br 80
(k 5 18 0x1470892c4af93b272a690d25e614b792312926e2e4428ad0e631c9195d1b44891f1764fc51933)
(br 138
(br 76
(k 5 13 0x4697b0974cca285492228ca724a2e2568168c21cc898dd)
(br 97
(k 5 13 0x11247c2c47511a1045145111f16c6e88992a26e3d8a2a5630a998e3)
(k 8 24 0x2444949793727e47d7b16b35c4f8c6a621cc338488ad11a4c4c68bd0611b4578e322c08f15a8997325647d6b26248c718670e6cf8c69762ce0ea1ba2768f94e1844c4ad3162ec92ad624c49497a6e48c948e328c25c2441c57b342374a723e4945db0e1160c629c949460c429c910a743423ca92c42c4a899515261caf95333e1221525885d09161ca70a216b2c42c54d2b22bc611760e322c28ca70be61c578e207129c7b14c0a32a4978611121c65d8af05194e588a695a29a939250a354d6b2520a72a648b0e37827d712b228c958450ca2f44988d12a6386e94d1225444a8c895212456939262a28488e302454d1315d421cad2a4288890f60ad0e32453b22657c3d92b18c2e94e25e578b8a5231c14e489764957905e894952538569890e25892b0614942b51308911e2bc9593f28ebe92f0f638c4aa660712f6b886d1512546395528a244318872464a42b5791331225e8b8a6261d81)))
(k 7 30 0x6b85894625c5c8af18616223d430b144c95848a3e2a236848b1231cdd0519ba47c7103754712253b0a2525ac538c286e895272b392725e4fd510921b4b79791714ac9b8d71291124891f11f28c4c9870a757421d615349181b4489352a65149697918e4e4b592b28647d471868685c55112e614488c725e4345191f24c5453310d2ec988e3))))
(br 152
(k 8 28 0x39a2e60c4f91f08b4cca985d24a57c6184481529d9170bd23c578896249f89291757c2a235c715644ed531a325e2f51f29ca309317c126538d62922765c4a32a630c8307112e17c4f91711f35c9514b23e15f2ea539522042ec711261ac8b88926411e53a562e21652a53b22e5685883a94e9485392911a2542e92d1ec09e8b8a8853a2e5ac398a1106594a994d27a4697111750c9192902494e2c4448ab92a12a488948a35c447cbd15123eae82195a0e64f8d74d41d44e41864a43128cb592329c29c9f0a32d42c4d72ba54a0e0af45d270a113518c53a1a38c4dc8f8a98a9aee22c9f82594623e4a849b6627ebf94e23e93847ca319c59c9724620e3996313f50c09e51845ca31bd6f15335c52cd798f2ee5bcaf89327a54ca1839a4649c9f95e2c609b8a745caf35d3318e0ad29c29c991ae1ac4492515e2c4244670ad1325a85694631c2b53327d0b)
(br 148
(k 8 34 0xb106105385318c4b9621449c87911216c8f8b88da0a24aa6a162c389111735c4fa0e08f9868388e22c28c990a36845a81945887d0de64c3c86d0a211e3087b07b2845849caa25145794e35c5688b0ad0ce22c408991ae5a9432a4998930a70c304a94e838b0b0e31c4bd332a44c89aa4a12a8b8b91432241628385894e24c998aa2a6a28a988707222c35933286224638b917a24c9109935c3222c51324a2e44496a14e224b093325e45c6b88ea684cca30cf95129c999522bc619ba17924a106519430c32c42389f41c8b92b12231c4c93316a514bb089af2938244588810ea254524d71ba49ca9176106448a88b11ba225130831522c86b302495150631529186b8aba46544b795f27249c59d3d0a71aea997b26a2869f82f8a747c8b84c8cf8a63741383d13f20c4b8b10b12d4ce8950b95449289fa6a0be8b8a19ae838b39154cd0b)
(br 156
(k 8 28 0x49c8395d27a2ec6193328a2d45189921a104545430a710608112e49c512b45c86b87548c2b53f26a20e8fa161320b941c6325644c5e8c725e35c4f92214e4785d8b926a1126b91a09f94e8a92f28e584939352261043986f21609a418670f626423d6516a50c06a47c09a47922354a728615e898c318e2ee99aa22e24080de5390b0ce24c91194a90a894e6e89a9370978c688e8aace25e9585390628e5d8194a747c9390b0974349185a8c39355549283d30225c2390d2e259d07021d3547c29d0d2265c89692550c5ec4b96110a22457d250ea1bc8f86bd6b12e534c393d1265192311f4d444cb0a661524c94321a31c8f05c4a90a5ad6a898d15147c37854a664949586b4542250724e50cd714716147c9b93d25e24c1b51325631c5a923266618449ba388e302765388913e15c3594d1ae51d1f2160a3186538991b4bca0e44c57d330c34bc1b53d13315e918dd10724a264978934fca1)
(k 8 33 0x1465349286b1765ac3e85b12261c56a6a839272862fe9182ecb918605b41c4890d16a2bca70ad31d4709125649ca8a5e51411e8389f25e44c9504f48f21a614a292329c958af25e49ca1a2e12541c4f8af24e6b8838b92045453f0b137453493097a6a9985885d2be104308c49ba28e4a82e9222761526b829caf91e2bc99987624545531c431c6e8f6152254ad0d749c4c828c568e224e24aa39ae16a488bb18637411e28cb2aa22543d8410320c43289115a5148694e32a18492aea24e4c83a812e419554ec319171865389d857a2e4f4d708f44c554afa5649c45c932a57108f25618945c2e8c312a5e4a28835458102445193f29c9693322e49c244952a4cc92b0c215e49c244a735c2c55f302a683c8162bd96513e11ca718e5143d8992a457c9524a1ac5d9811122b55905aa4e17f624238ad29d2345471a9247c5090b)))))
(br 140
(br 88
(br 110
(k 6 17 0xb69352bab8848a8e1969f89db625cc245130575475ed431715f4958b6a3e2be51d451495d45742db1a18649551)
(br 138
(k 8 26 0x1860ea47c08f51d5935c5cccb0a74ac899374cc30d0d2a208332c6b94613285832d332a231ebda4a146cc86594931c2d626e1526b9462aa898732a69d8b5a7e1aea39872561466589789b94661851a1615a6389b98748d710958bd29232c91ab242c3a8318ba35a92a8a151262b889915a48895913099866658658f21f45b899932186568afa4a15a32d7114e59c32c23c32d3332a2d92f24e54cbd97127e20c618ab061106518bb18e266292309221ae57853a62cf832d2515e4c44889295a338548ad0ba655511876652916b18e2d6519631761acb68b5aaa59c62d252e618a4c85199651462d8712528a9585192247c314a917b08f5c4b99552be4fc5192b1232448f89729c32cbd17135c35caf5342da4dc91af64fc4893309142ced)
(k 8 29 0x28618a24a20c574c51cc658ed1760b65388b48c6649709914e9884b87357c568658a713710ca305908b4cc2bd4531a0dc518a68a34d428d7117a6a8988a728a5dca38af0a75345e9713325fc3b0b7a465c83b98e0aaa62488c72f651ca18a347d0b18623c90823c9596f11624c3792e2e45d8c51ae5ccc18a32a62869190b1472164f8cb05baba6553713b49c514a895511e4acca9871864d4a3abe28e49cb69831465cca98cb216bc8e323e868868ac9272922dd5d17a2ce619351564ec4855314631ccc9752d6654bc92d18a25c769292a24cca6a5e1da5744ec30cc70c75347689125c30d290c72bc575453661847193344c1372641cd5d19617676837a6625c28c4b94e2bd0b18e35c958c324a4853f)))
(br 92
(k 8 27 0x61ca7414858a30c693f42d3706150cb7885891252448cb08947c24413e3750b4955105854d2aa4e4978bd2b28f8a70bb2b24d45e95118a29d475742848598e14e14e8fa420a6a3e59ca711e49c9d92f26a4ac948cb28609f196859434943754718a484ae8da1262522bc2187325e1d4bd8c50ce31c6e86f132a6a2638c42c9c9612c6574a89372524b49392b25e4ec4787b0a113e899da0828e64dccf9c719610e539492a25853f19f42c4ac8596f2aa9488f98e4bc42d4710b10529caf095a7ebb93b1052b49c96311e44d330b3a16122284ed2924e4418cb09f494a294325e23cae92148c29d0d)
(br 168
(k 8 32 0x38caf8ad24a2bc5b8ab0ea24c6a8a1a162f425c6f0e324476aee47ca992f25224a0da9b8cb28663c2d8a32de47c48885af22d6968b8a4e4ac29d3b32a38c16cc518e0e328e829252a658c478d70514e46594318a2b44a85d0ea4b495aba0f65e9290af23e6192f06d0c515e508c725238d13057a2676a9a1ae152538bd2e257c2855912a10529c414bb0bb574284af18e1465e8952862998b0548da9d8c332a5e42ed2528e0a918622c3993718e8288f9aa5e4ca9252864183d8ad1ac978538d716e31ca489518a47c61a524ac658e31da9f8684a12b22dc2d6858ad28a5e4af9272864ad4d0ea15268d2911e2ac574c72424bc9d8c34c43b454cbd1260a72f4a318a32c5d8ab15e0a32f4628bb1562bd9f07696112a24cbc89f5ec558af1e42a4224bd1bc0e25389515917a5b8cb1762bdc305e952a29290bd2724a4c309531c68cad2624951513143429cdd)
(br 76
(br 144
(k 6 21 0x17cc547c5588f414578bd1aa1dc434a71ae32c1429f8c31962b29193717a47d4712311eb886aa5e4c4415791da116898e3)
(br 152
(k 7 26 0x11f0ea2453b2a62b44cd2936a23c418bc99630c54ced12f4ad150ed4e4969372865745fc9f95f514918e318d05da7e5dc8f9da4e4634bd2ea48c28d710b62b29b8911334a45c44195d50c5e5451434350b10b23e54c5e9452aa48c5593b25e3b4d50cf8af2c620c658aea6e146768baa4626ea1a1613742c918ed15a3545588f1962245e9292f24ec5191663c9592f24e30d4d)
(k 8 31 0xbf80b5151b4196bda161aa2bc6110b16424ca92263b4518c31c61bc534518c31562bcb784bcb1a9a524aa9390d64944dd0b28e8a8a2a260f6828519234a432c9706121a454bb1c60b620c2889f2264346b93b28e2ec2bd4520a38c8f838871aea35d3f2720e22082d92e53813e8a95335a4b4a295d30a624beace2ac5d99718a18a9b94323e38c58d1312e5546b9394cc35c5388f1962bced13314e28cbd584094828c089f8ed1cc9187711e36824ec68c2ae853af62ba56882a52302448c31560925e84f92a2beb8829cbb28c23ea6a7202d42c4797f25c2c2a6a262468694215a1c4829ba09788628c5d8730a723c9ba2a214c29772d65748f8518499761ae3995d0b75f53f1151763685d84911e8288a8bb25c454ed17f2f428c478f62ac2b4dd21a38c91)))
(br 84
(k 8 27 0x2f43544a8ea23e8288f1451294c42dc9110b28c28cd50e22f411e2b49126215a5189715e4dcb591f2722f428c7145468494a0a284a704a47529c828ab31417a61c2852929c6ea2605392272462a1656450848a0aae83a84b8d2122289a1112454ac88d0a728429cbd0e23546d18e0dd51c89a4238c13f42c8989711231c478cb1569a81a4a3ac24d4a29a12620ad1847510b6041a56d11544d290ab1c442c8d131115584bd1774e46a82b46a8c759c8f92b196a986294222690850895a7e2448f9371c632d054cc226bb91f29a0ea8a856a6238cc309f87b2ba5ec9689313e4dc999223542725b92926623c309462165085095e484ed)
(k 8 31 0x92841a1623c42ca70c39768f89f8a715eae8970bb15a638bd05194e68c49a5223e61818d4153f604d887111e2b46a95325e4e4c48952c220a9a9294cc5345ea262c21764688f08b2b4619130d262828e4487b2663150511e35497a4227e47c99927252224b192f1ae4ac4f93b2425dced28417a50a1a0518610a73b50b28a14e6292928417a8585b12219c7911e13e6a8cb1862b43a92148c314ab1ba454c881da29ca115e21c949761743b4590bb47c29c7925615e6b89312a0ed42cd510b27c284c70ea3146186711e2b4658ab22a988b7))))))
(br 144
(br 110
(k 1 0 0x0)
(br 131
(br 139
(k 6 13 0x2442c44892929c9186b0bb50c2522a5551766289f9961766b829cbb1ae5089fafe0488d72c56f0d62749e94316a2e46f)
(br 92
(k 7 23 0x5dca991f36621c495733162845cc4193516e82853ac620ac38bb92d2c6ae841a7a1065489a8de2a22985e93544c414a308f93522610e8295129c398471422ec1cd8f4a4146318bb34a44c4f9872a60ce4693f0e22854302d94e2ed230439321ccbb8612ca544a396323e20ab58c3aba4d44a5132460f4c508f8bb11f1ccb794714e48c8998a224b88712a228cb5)
(br 88
(k 8 24 0x538c32a41cc14ebc87317c478a1286a38a3b46106544b09732624ac3396d28628d591a32ec29ca98a3b468f85388b143264c508f48c1529a84faf224495b0e2e257c5596f1462ec3791f17a284b513f14727c3798714623c9a87135c6244f92b176112b595116a5e59905a9ae57c53a9208f0aa61c918b729ca884c945314958bb08f51c5549f23e30e9f943346061196bc95129250d2d18f35c25c650d709906517c17d8910a32cc517628c5385395230cb509f1065442a8731465085485b94e6aa520e630ca59732a612e958671462ec4b4d735252525)
(k 8 21 0x18a22d6f106548549565ac9283142a49d2842186704ea7e65986059314314671aa2345eabe06baa6628548b518a50a3e1965185186593a5b85089919628c610c306157c750d610e0712a4224a313261841a2632c4fcb70c317cbf84b98a0ea44c8b06f0a92be41ac62a225825a562d45594e132234b29350ea47c5e8b705b05f2dca71463545589d2440bc9564c98a179284ca87d2ca5b4b50b529c9a85a8d223448cb71595ac2dcd50a713a354418ea16e4486b1464949f03d90617a1a4c31560ee4689916f1294fca313e2beb18d1a8648cbb))))
(k 8 31 0x2c42bd4318a9196b20a86857523354bc89e8105624cc8932729b942628b92566f5652da38c76933137142a8850ca88b70f625c8286f434508932e64ac5d8ed1c64cd9309195327a4bcbf8b51ae6546196b2f249495a8e5b4769332a255da10b157c51c9b9652a241428428d051daa18ae9792d69888692238c4ed5f1432e577020abb92e5446a94218a918b726632c718ed6141c6a3a6a2341c6958d52be2844986f2e62e46594926e548b6850a560a6629510a72a4c3899a864e4b89451ae51c71a7e26638c538c536268cb797911e32caa8d74a409fa864c93514e0f4519452be828c39ae13e5485d9aa20a63805f565052f665c498a731257c949471723b4a292f264c511e2ac2e4b72722c51f07184d5555fc5fd5f25c51c7b03b4972a5852564e49b91f15e5245c9532528986b8a915e65cd198b2e650c4787719649517)))
(br 148
(br 92
(br 139
(k 5 19 0x910e629c33a0e5244792527a4ac9785f2aa24c2b4cb15631c938af)
(br 118
(k 5 14 0x11221cb78a314e23d0727a2264085d89324628ca123e52caa927)
(br 153
(k 5 16 0x27224c4492f27e2745d8a688e152628dd0319ba408a1ac22c429a65a1612a918e3)
(k 8 31 0x17c2316118f244428a723e1b44e848a6a122548650611e57908f0f430e5394223e204338de16e47ca188118a4d43c96283820e8296129c6386d16242c409435d4978af0a105093216e8faf2694658e3256524a5871a0a1e4a18af4fc30211ca72244fd272aa1322f2b082a9626e8838730da1ec449930f22a48f9350de49caa8a118e2bc6ea2654429c718cb2765bca392f30e47c9c97927a5544aca136268c9684c8ad10a2ac4a9491965c4308a30b3a865da0e27e9384891254441d1309314e6e96a05b99f0e650d8741caa92708fb3e2d45889933a32ca189542c898508508ab28a675910914d49389aac225e6745590b2c40c24c92abc95153414e838a148c13516c51a0e5149c97103d28442c319ba2d455cbd93930e2d5432ea3523753f0a193513e50a0a2e642c8990513941c810b12562b49f94763c41c4fd052165b89fa9616a2eca38af48d25))))
(br 84
(br 118
(k 5 19 0x25a1e5071424e45e92314624c8f94d27e4cc958aa851454a58d71b92bc5c517)
(br 139
(k 7 23 0x4fc32a658bfa6224c438c71862bcb187b0aca92204b193128c1d56d08131424c4095a8a89892a2842622c42f99f0a335caf84f15e22ccaa2a10c5bcc58c32be6586ba7e4d45094e05e90e538471962ac6185f1ae83858ca7266554618a595e31cbf860d0757c9aa560cb4552712b4f441d43)
(br 153
(k 7 21 0x58457c32c30962162ca9614542f4a108f35c9a93f0891626e85b4629890610d4b7a2a5554909fb2a5549c97550c55459cb10c21ecc098f2be4d45093f286518959c154459d0b1572aa57d311311311aeaaaa629263ca997b26a4fca38950c25149c9811424c4cba46226828e3)
(br 97
(k 7 20 0x13f15f32c538a30de24c5556f1072b44a8aa8a718aa88a1a464c44fc2b82b95a32aba8a31165bcb19392aa2725546f17f5451505896144cbd9492ce28c9e93f2624ac1ea5e22a0812b410c8b10e4e56f10617ca397b18ed1857d132bc71861d0726254425683b468f83093927e8288283d8ad41ca1)
(br 90
(k 7 23 0x891ae4bc4f91f2c244c228950518c253853a1622a48832d0714e828488ad28419cdd1872c291841c9393e19c8591309f5bc29d5f25e24ca589715631c41d1f09f9026598a0ca2ea448a724614e9588a9462c2898dd2c42b485a620b735cbd051cb122c3089713e24c5186d10e4e43d89515a2854d06b90723e2dc3095a4c8e3)
(k 8 31 0xcf90701f45b06928c1a4651124184b0be106378478f214652438c5b1ae2247510748cb1018a8a9588a8b727c9c88f95a0de20e3e891a2a17c8284c95a21c1d52b12638c23d1311535c8f92203e9622d87927e32a4b87520a41cc093d0f66282b411112314288da0454ad21c27cb72ca4898129a0379464889715a3a8cf9aa2bc23e5bc9594d22627d071074fcb10628c788b28a0d44787d2c4568b890283851a725942c5550b1216a694b065a5a44c538ad2fe654a996558438d2714d1625857514b0a7554a695328a2bce69a514d1847192b4542c53f12a4c80496f44488b41ca69624544092b0995542565392249d7d0419022c47901349f98105911e63d9f2c4288950da4c8812f65349c8ad37428ca2a0abc8af87909122a53848a4e2765187d0795f5310bd284a88c7))))))
(br 130
(k 1 0 0x0)
(br 156
(k 1 0 0x0)
(br 88
(br 98
(k 7 24 0xd713e20e8990212e2245b8ad3022845926a20c53814e9aa0e4c440951514113106a68b2224229912c248c9893f32a5d45387926410a534b52460d428981262544449225245145b18e4cc1dc4fc831224c46652b20e35c544a713327c638a3889a92584538d71964ccb51334bc35d274542648f84f90285832c8f2be29c9a93d2864ac23d071494fd17)
(k 8 31 0x7a4943492d17625aaa95341c49a6a38c4940f4c350c06195a1e4aa9170be83a6ac689aac620e29cd728e20e958518b62044c8b526627c6397522a13f45c508bb27a22c2f89f94e4945789293e22e35c51b322e24d53112531c164b50dd1ae408bd0dd47c14e6b8cb27e21448853abe13e4088391631c5d86b95e2f42049aa3e15a1620c5344ccdd20e454ab8b544c50c30c286478915bcaf81b8c329c1bd7f09f94e2845d89928c2445f0399868fa0e49c35d150a7113454b510748c26aab8d72465d4a294b0ca2d52526613249c17d9f2c623e928b526635c35caf42c630c32aa1029597312f44c4ad8f0b557c9e84f95f494a184bcb51aea684495e5e48f829c7d24e54c9e9792865cc8fa7e246224590892469a8918991869889704f946264429350de29c28d6f18713e4585f2be14e2d51f091204478c30512b42644e89f26a5d89741cb7))
(k 1 0 0x0))))))
(br 152
(br 156
(k 1 0 0x0)
(br 88
(br 131
(k 7 23 0x4acb88c35e41e85a8c515ab589a971346535570b8912928ce8f218d5e4ac956146224d7083055af254a8a27e2c6af9a31795bc5588f23e14e6a8bd18a50cbe9592ae5941cd15179494619320d724a5e46aa7650ca696f52432c628aaaa2594958b528a35c558b892b30c2a2b786b4d435d3d17626e85885a868b823d1748c2245a84f8bb264a8959146514ed)
(br 133
(k 8 22 0x4893f1061bc938730ce5ccb785928631c28c9f0b713e22a518469121442a467117554c682f89293e6384996a14639996146578aaa3e09f5c4aa8a71da2bc3191756425c20c769591120ee5a96e1c46a847c5b29c5e9170892bcd714515e2344b9760a6514514d72662f48f8a718e0c24f94212228c31d2d2464cc6458d0cb58c32d732fe12ea18b79ae1129a8265914fc28d1f2fa332aa86b87a568508a72ba6ccbf90d09f32c9f82f4993b43b46711209c1e85d8a62b447cc711f4d479)
(k 8 28 0x24c25c8f0e608f29c8308f28c5a88baba2ca4c857d1750c50cbb0a313257862aa616a4f84ad1749c4ecb896e2564f4af8a316a49c264890c52dd2f1c6868af96f27e4bc448bb146554ab87911a619251da47c998a90a30715446655f1632be5142c8790a4aeaa88c52b22a2b08b28a918a2d4995ac45cb8a4e2be9984c9da2be2be9d84dc4f11e978b51261ae9984493249c1ae264ac95258c939961465b8659862d635cbe9272b232c8313327c35cc50ab47c24ced176c487692b18618665949266a983a959127594ad13b1ae92a2a132244a48a3354a68ae91727a67c518b51222ec549251da4cd23)))
(k 1 0 0x0)))
(k 8 34 0xa6a6e5cc4786f19650c4c850a562048f93d2a21b49290d19109d28429c92a0a20abc88289a2163a885a7a1124085398a0a190b3221c5051965bcc514e28c3792527a47cb50ac91a5e55141c26a50a462a226e8594325647c9e90d1234d44083d9aa2e2b5883a4a31d2d082a0e5c4a892f0de4f4868a89872c22853524a275130a6a6e5e4478a719651cb392f23e584a18814cc2861dc519491524991f14e4f429d0537414341caf93d13a514408a315e8593b29a1b44792725e2245bd671264cc3593f26e4ac8f89faaa7697230d3922e454308b1))))))))
(br 138
(br 104
(br 136
(br 107
(k 7 23 0x930fe266479624a44588713e2525183294e47c2886920e1ec09f4a434a4e28c4796e0e26288faf20714dca48870af45c3f89f27e0ca23cc48751e497832a8a4a448cb709f4c42dd1f13f41c534989452925193d2a410c9398915622c579810a216441c792f2314812721464f4ab83f8814fc48c730434cc58cab0a322c0e4af1371e4524549390f241d452d44a42c4458932e629d3726659d0b)
(k 8 21 0x48c504cb26e4f4af90b22eb18514ad95f0c541c85ac616e358b510b0b11864848314e514cb4fc3143aa9618a26249c8586b2f2418b22722c4b896916a5182ca6613248caf054a4645ca5841a0e4784d8731264cc658b50ee5e45386b1792623147f1235cc1629b9462664b8949790ee2544e8a72721ac5592513f4c44fcc541c48caf13323c9f098a164cca488f15e13f22c5a89b14627a27caf48c2bd2513925ca584fa0e4bc8bace0e626c5a8b72a61395ed3f24e8f8a992909f14e9983991f2ac4a89f98622e3148f0652dc314be8c314e23c94b163169b84a87907a1649c82646d1564fc1e83a90b2545889d2424d84e8a91ec4853709329c2ac651330b12a42e95316e4795e13e2dc498a71360f24a4af26e5a81a440851196264b4a524e49e894a9624657894a7e1c44a45796e29a3c92725d2b))
(br 118
(k 8 25 0x20c9d0f623c6b87506527c2c84f8991a40832c4cb224538812f24a44b9390e604087526c991252746b89291e1f4af0992542652f0af11e5486184c94652c3aa0e2442aa6587914e2664784e93250423cb109720461820c4791f22e1f4938915549889c86f22e1f4392a210234925083524a309d12e2c4a08a24dc11e4e89722647c35d251362043e895262534a08511323982653911e1f48987522e5797a28a2aa14632a521471ad1314b4ac4e51f0af4dc4dc92a1623cb7)
(br 94
(k 8 28 0x244949992f25a4a495552cb1814623a3e42c4fca70761e4274511562d5392560a32469c83d2a259c3a8d725e578970a324642c3a89594930d1722624a4bc488751ae47c51a660a326492a4e07925c1632748308313c5a81fc830a22d50d0f225c15c7510e4ac13ab18c644d270592524949c92b26259d3f13f25291851a6e12f49cab05597f4a45f0a32561e45585727651c9b8770ce17c458971cc28c91a962aa49d17058a4e2ac9593f26e4e5330a31bc26c8f32c1062a829c8342c3c8510a32d46b8cb0a32ac898c341c11248caf84325620c1fc9949c9c89792e23c9b90712320e4aca2a7e24e8f8ab0a99123984184d9168585052744c1ae918570c622c4b92f0979ae938ab22623caf0338af48c4a8530d20a65586312b12949c91ac61164187d081144145131d41d4a707f28cb7)
(br 148
(br 76
(k 8 33 0x9b32d270aaa5ead96e45c19693897a2622cab2fa16313e514a68ab0d65855b30e54cb989d2fa59c44d41045a4e65891a96ab8a591e1169b8b4a560b725c9ba7218a8388389f28c58ca705a49d1165598d2564e53304589d22e1cc5d29611442c2b6248b712e2ac8693749c4bc5f11e12ea59330541462a84193a0086c4b48a2a6858c3390d26e9392326628cbe8522669580a4a341cb105492e2c45b83aa6628c8398633251c488b0a62314998a92724bc8b92b20e9f84d85b9310fa23c5585b0b24ccafaa62a442c959535548b840a4e4bc5397d14657826ca313749c4094b0c525c4e51314e12e4884d8a32c252c3393714e14d49c4b90613e5896e1466184a82a8b1246ad9672962449ba8e28e9984e46711327caf4b441c49ccb1862bcdd05911e3748b84cd692c4538ab1062dd25)
(br 88
(k 8 26 0x1064fc498a726e152514a493f13b27c9b8810a945c3196d28c4fd2b01d49755c5195353435c9f92b14c8992306742c1a31ae1550722e5186324644ca392b0ea2ac5d08f52c23caf2661ae23ca3a4a2562469288b2c251c4f90b2264d84ecd749c29a28c3996720e20e4f8caa7e4486113f26e3a89711e2ae4dd4b16f13e4fc98a160ba19c8110b4ac1744d85f2bc4fcc386ba4e97828855cc519c83a260815d52d0a324e48c534a925e55c49d131063e829c8991657c578d704926c5184b93e23c5552f09890651d072820ba40ac20a29296e25a4bca093727e534ce9310e61bc5384e94659c2745193f16e22e4d8931f4242194830ea1cc9f86f14e59c3591223c23d3305d29a23c989b128224c4483fa66262584a30a924eba8cea260ba34851a0e4f89fa4a1331fd2b1272a648c4988f0de4b49f97524a45c398a352ccb)
(k 8 26 0xfa0a32ae44d7d2dc42c6b0a9114168122be91358428c9505a4cc939ad08a32c8592b2d428cc30490b54bc85926116628be91212e0ca9f86f13f52caf8838fe42c48c9590b06f25e4fc9b16344c5350712f27eab8939135441f4a58fe1541ae1fca912a20c3789b22cb703e8952dca889b07a3744493e1569981524596e2168394e3a85490727e2dc3590d4e435caf09c8ab2dc3994b25604949c6b92e4cc498c490b0fe5184b93324e22c498a31125957509730c3149c92b1261fc4f93612a579020d72d4b386b12629c558c315e26c11451196654a6a4a04f9165b8a32564cc498cb1065344d8a70ea14e2ac4987b14613e3789b0d61965a8390b51642d533244928af1744cc4cc7f2961529f824a4e1bc4f8938ba2bcaf97524a24e5190b18a4e86584083a96e35c4192e4cc929071462748f)))
(br 88
(br 160
(k 8 22 0xf249c4593f13f20ccc91f14e5342924f49893724a939961064b88f2964cc4c44b94654413225c478ce4344fca32ca5f4cc851996534890a312529aa4945266258af819ccb51d6907d24a4cc9f8a326249c204c521a3525a51f0c496eaa8584cb10b28d9911e4f84b826c938ab2fa5143e89d242c496112f48c9284ead251897a3e42c3c93335c5a44349788592f0fc49851a2e51c168512245a5611491124fc4913a1e41129390b2264bc9991732c3d)
(br 151
(k 6 19 0x11229a27432851092374535472e21f58902a555545a908f1e46586b8a8ac2374998ea2464c8519270d745c9291f4c427e2bd992429581ae44b12146a69470356a4b892525612490866565264534b5266dc869)
(k 8 24 0x5449b8ab2b635ca293310706b11e92967266a48a48b75d45555730230a32caa86ba9249569157226548484aa94551c9f8d723e55c47cb714641d611272d216e83a6213f4ac2aaa3a4e47c929a730628da915724a91890907246cc828d0724a20e6ba2e316296838c5a2e47c6b8a996e1491e49997f27e47c2c89f11254d2512758454d0b0d8a6e19647a460f2a2a9a2d22d224861d572c64b49f8838b726435a16a4a0e46c45baca22e41d6b02d3154903218425c4e84789958c4584e8e22bc9f92d075674e29652a44b43aaa22f649c989252a242d751552be42c1d52320eb083a84c892494969951071c4918b209924a1f4a898952422c75092a92938a4a7e184ba83aac23484c56b20ecc8216cc93d2a4bd851ad255c4ac7115e44ca29235f42bc4dc9f22e35c838a4aa613f12475161246479250b51644c94553571)))
(k 8 33 0x2249f0b729224c4e9ae51c418c50b724425c8f0b72ac3c8919371965848989b8cb23c51c9c92b2aa25e5b9612965594509288696e8993b0fa45c978772aa5bc4197b11e24465840a4e4fca593306727255432c832e659c479370aa45cab1271564e899897a6e62a820c549d310b70fe27ca30af22e2446287510625c9984b8a09332bcb28772a6899271462a449ccb2564c55b11329a2ac4e8930b21d49584f54b4e4998a347c5049f9331962bca70434b755ca688f14118a52d370a095e4fd470c51232bc97a722a42bcab12332c14155d6749429291aaa25e19c2c97f18a18a4dcb715256c8692549c989171554ac6e8755c49914b25a4fc2dca32c28385383a95e2b64b8cb20e5444e89b1462a4c30b52f227e27c4e8af2661065184cd4129c6185b99610632c539372764b48f97127e4ccb2a8e4c92b2da57c858a920e1d57d))))))
(br 100
(br 131
(k 8 25 0x1cc4181314fc3f9474a418d0d08635c5ad2f58c928478b560c19c9f08f44c2d4ab8a711e61830cb1a52b785e4a72564fcb592f16a204929831aea592e0e6a993712916a2964dcbd96524a534b99292c49791f0aca529d844a7221a858a5a620892045eaf216f45c4dd3f2623a8869792aa47c4793729c4dc9d89ba520e29c90b26217a9289968c54449531292a98478a723e14e469862a2136618548c311e2d453840aa213248af21864ed3713f25e4dcaf94b11e4ec4ed3145c4dc9f98b21a54c4f8dd1ae20c539390e24c45558c4949b9291320fe23d171175e423cc3444a312922212928c591225dc4694b0a74dc618b123e374bb)
(br 136
(br 133
(k 7 21 0xe229c13628ca9ad661c918730ba19c238ea16a29cca8f618e3183d89894e948638955e41371cc9b1521dc539320a9132988bb20c15258c95a621acbc9331646e89593113128a544b78af13e9b93928257c4acc71325689182b95a4ccd7)
(k 8 25 0x28a59c162578754dc28c4786718652c92a521ac4dcbdade2ec2826ba7e38d2307f57c35d5104ca4697835859ca71222a4b9899916478578b215124a1dd670b226cd797f1261cc3892e19c9f8bb0af0865182bca3132ad85788f1464bca8899ae62669e8bda7e4942bd2b16f1ac5bd2935c26c25c2f86d0ea478578e21acaf95a0b12564798e8b82bd171862d4568c71c6bc82b45898e1ba5185a8c70ea27c618da18c5b46514b14e61d5f0c31fc31cbb13238c2c45691e11e57c588b515a9984fca30a327e3295f0921fc4c89991e1864ccc707130e9c84cd375dc719528f8a2969282614b89652c65244b89f93615f56caf15f4bc5d899aae1cc6394b2a64ad310d71621621fca093625c57854cc72d42d4418bb1ec4a57909b2646e84c4a69451ae5456b2920ec35d3330e5048b8b50d74a4bc89912e4ac4f88b93331c9195a38d27))
(br 146
(k 8 26 0xfe11331cad18915a5a44985507f276a488fa7e5c424c652da2926396215a4f85247f29c48cbd1132d448c7b0ad9131262b57112e2f41fca72644dc31c978490b6534579791ae24c9595a48d1914508f2bc6b8c723e2d44593f23415344c418af24651cc595a4dcbd89314e52c6ba1627e42c8ba6226210b4c55f27e4bc185190e25b4a687b4cc2bc514505370925344b8c725644c2c95a4643f8bd49c1ccbb044a6e1124bc3788d18e4d89918647c26c589492661623f8d70dd20c3882c52723e5686ea162169c89916a408504ad2664bc4c94d25242c3288d24c544308690ca26e3886b9ba42c18c8d23e31ccc88a04d90227d5b0431129b8931ba4ccaf1762924a48f94e0f629cbd00c9514dc9689b14e25c248591ae4a852cb12ae24c3748d14e2f4568970dd2bc45cd715f4cc4f91923ca3)
(br 147
(k 6 22 0x2a294ab626205a9ae5194d56c9d91924661ca0a5e25ea9897a6614128c6385a93627d3704d9164dc8316b2825451304d8a30c24cd2f2322444b96934225ea094926415d1f1174ac5b4a98b11fc5d8e3)
(br 151
(k 8 23 0x71282464a71c6092162a29362442c57b27e2528b8459ae14e6184a517246a58588478fe9985798e2ae4fd310bd8a723cc096d27257c8c81fca74cd1f09b15f2bcb507f27e2449993728a52c40814e47891126388a910230d3918e22c5a93122e468d084f28a4344487f11e1a4a58830a5aa22a51f1510c326d391514a44b45793f2c6af88b8a912a23ca594d1065c4bd91a23ea98a0a661364e4a994b27e4f4a88715b44dc8f89b46407126d411195c46188d1621d4b6a4638ca3061a262328f88c8b211c2088109da8238c898e223295851a460c747c435192a66056b11926454447d1957c224b5071936bc9330619362be51a2e17954531094aa22969892313145c998e32a4ad)
(k 8 27 0x29623e18c3a98e38c948568a893f1761fc2b4c747c2b56314b1bc719532e22aa21a5546ba3221aafa1609731c31d4144c14528d1f1c644cb502b50d42caa8a0a269485acb54ac16a54c0af13e5cc6b94722d0b0d624c9b17658c42ca75ac9d92b4c40e352c4687f1764ad1f14e44cc30204ad0e25450b2925e49f93b0a959c29d2b12b11c488dd18638c6b93155d391290a743422d370ee1ac958aba2631c6e8e310b35ca68910c230c7b0a094508110b5048c95a23e618e34e43089148c2b4989490814ac505131224fc6e8e312a9985452918e8b848c710a91414644b95a4cc8b8790fe266468951232445e93123c23c51429d2314b5049f844a525e4af84fd5542c46456a660e22aa40a5611942c28ca092d23230c42ca75c4108410a2244d093b11e8685e8ad1028f826d712a625c419792ae58cac9332ce524958c314e4349da6221a5da722549902ba92464464c726647cb1))))))
(br 88
(br 136
(br 86
(k 6 19 0x2957c5f1491bc1d8cc93a6b49482c93e0912ac4b83113e26c4cc9d1e40c5910a9956a088f14931c17c810148b22449498a1650ea514408c7524b715942c4ccdd)
(br 93
(k 4 10 0x106388dd0ee2b6375070ab4ac6159d0834c45b899)
(br 107
(k 7 21 0x24a1564bc47a2e61c9e94523e4fc9484d9171871c52312532c1cd07040a465b81e433a4a418494b50ea0fc5385526214525e58c989491562189145c46891ad24dc8f9731ba51858c5ba922bc9395125e47c1e4a4ab2a08c98af146b58ab92742c29c5d4549bd34625c2bd2308ba8a505892de5ec8f13e1ba5184f93710c45c7707147c28c4a47749c2a44ba7e15625cc516f12f45ccb18542d33)
(k 8 22 0x13d58cb98a99634dc42d5b0990c69184f8a31d458d8718624e48d330a9827d2732d6329630c7724a32a4a52f14d10b14620d9530e49461a0e16728c55a2e1ac41d1f19513f4ccaf92f13e2c68391723e22c5594e0734cc8395f27a19c4f8a318e2345791e09095e4a42bc6b26c26c9325e47c26d3f0b527c4c4b712932c6184f8c54cc4188b93315e274928c30ea4a4c71331364788b90b23e23ea993729c58d074ac4fc4c50727a122859211291862528ba5609b41c5789318e23d7f12b48c4f84da4e4b84692716342cdd))))
(br 140
(k 8 31 0x156a693725261cb784ed4d2aa51cada822b65784ca564343996714e5ccb184a45492124e4dcb713227e5694521a9184fd2330c47894a6615a26692a261472a24c4a71ba26c48cd715349c44d5b1331ae569211272dc29c6ba7e2663984d92130e4c4a98b3a8e8682bd234dc246b1a569782dcb795b2bea093f30e28c95899a4a1135049293317a24c5488d1469798e16e494548bd21a35c9991342c584ac93f1ae2dd1f0918bd0621e4c1951504398751562c2949cd32a6c4d19872f62aaad96b0a32469d82f53f42c8985056b1ae42c92a661232aa22d3f12627c6293117a1cc8590d15623c8996b19c0a348d3f5344cd2b07f13744c9f8832564bc4bd3331c13f25e6393124658c5185e8ae195411ae13e2f5331562665049908b43435d2549ccb092aa6584b795116e2bc9f9273b44dc5592b1372b44c93115e27c8691f216374bb)
(br 144
(br 131
(k 7 21 0x4c897ac64589712f35c9e92513e4acc196929255c4fc4797313e60caf8ab14e4aca495917a0e64ba8e32a25cce96f3626252916345c19945c5553727a68c9895352c9288313e4a4a303aaaa318ca96b25e4948b9861874a49ea261ae45cbb)
(br 101
(k 8 24 0xa09571ae282b98ed1865ec8b9310a34ec584430ed1544dcb795331a5849fa661aea8855d3344c2a648d572e64c4aa98718644c5853f22e338c49b527e2c21549ba4e2828989db3e4c448ced186b18998938a9554ac93f18b11649c769655242f48f09faaa418919ae2829e90d2624dc9da8e1264bc918ed0d74cc618aa86eac251893951434989731334dc4bd1752c4cc898e617f33a5841fcb51748b94b152564b893b0911243892f27e20cc707f0734cc918c74ac264988ab0e62f449d13292126a58a927e4bc5c51709224e45c86955292518712b217f49c519064ac45c51c5d0e220c9595931d6b0a312630c479731324cca984fa264ac9892f2b245d25)
(k 8 34 0x4941323142489d12658d2717652ca38694dcaa96b2624ac9f82dd41524cc9731da0a096eabab21122651f11f0ae2aca71471ae2c8a912b18e4793314545c5656114b1410a95544ed3128c6190d28e5845b86199318e8f851a6620c5555317148c26c918a709b2aa4ec41a3e4c85651f1ae628919551264c4af95118e47d2b0b50b751d250d749d2f02dd4728aab9272aa314b08590869635054927624cb7933152664504c744c2263121ae132aa849224a498b504b684c96a5cc2d52b13724662cb988f186518898d729d570b21ae8b93304da262749f8c3a465cc99ac2948dd)))
(br 152
(k 8 26 0x1da31c9f863a4e494495591254a45382b51f23c0b794649c48b86514c68c756c8593345c4dc2a697a4e4ec9995955c1ae1d4ac93f2ce408c311e2645393b23e5b845d2f43417a929715a44fc9392d2aa2444f87328e20c3b5532e659c868c72de58c4793726652d4904d8a74bc4184d93230c4791f13e4cc859522824bc8f91731414e20cbe93f2962dd2f1da9584bc55ab64944a4b197525a56d411274acac93b11e18e23c5d53313f49c5955118b6846192b45c3150d0712563985a4992b24a4a093358422e6388ba66266948ed24a4350b17d1da524ac93b2522dd4b32c13b25d1723e4bc8589d91f28c4a53f2de3b4a989fa4a29258d4b025d4b1ccc191717a12e41826e549892d257c3290d5c46b9832e65650b2a227eb289d9863b4434bb5ad07)
(br 131
(k 7 20 0x1551ae27c4bd171491fca328a61c14ec390616a39861a8e186a9851a4a16a5b86198a15728d0b0b991e9584c86ba4a276a396321618c58c3ea2e2b451ca707f1531cc6b1254ac0bd4945490b0a63e90614e2b45188330c4ec85ace9f81fc8926e51c5589925618c4888b13e30c2d4b70a32b4bb1b328e5fd13)
(br 101
(k 8 27 0x1fd1331ca494d17aa089b25626e5192313f11e8b86391321a628918c515745d4b16103e96f2ca5554914624c859531122769b951099314a684fa262decc83c89d13254c48d6f15644cbd5048b90d49c48c629172164ac8994e0b722e22e9f916618628d711e44cb996722e4acb697b27e42d331b107d244314584baace54c9397b2564fd332e25440fe918a330c23c9587911649c4883f45ca91550c724ead93712744ca9845ca330c45cbda664ac9fa5e24652c638bd2164cd25)
(k 8 27 0x28209291889844d272464fc246a69aea48c4a7621a654a6a6e0e64e844b325d406119483226085710ea1165388995209b8622bc9695130e1fca587528a53454aae29c9fa162460de4dc89aae27cad07d12e2b4309025b89185945c19c8ba5618e2262bcb723c4ac9b9172a257c5191318e2ec578dd15229cc3093ade99828c9b13723cb69c12be2966296130e20c9d825cc30c21dca69671222a418a478a9122c3a2628e6388b96a54c9f8aaa4e15a958314868af0fa1365aa264dce083e91e4ac518a914e35cb71270ad44d334bc52c5792712f2d44bd2b15b2568b8bb10d24e2eca695a21a584450aba1a539330a728c4cc8592322e2d4a4841946274a909b2265e8dd26424651840ada0b22924fcd745c23d1305193e8584daf6216998c70d72ec1e4a489718e5c4289692b525)))))))
(br 84
(br 136
(br 139
(k 7 20 0x1311362ac63818a2886915c51857ad225e6586293a31cad0cb1942448f11a4f44c46195115615e2c8b519624c4884798e266628a592e2623a8638cb0dc30d0724e9584bd2b098936ad899326126388950fa11a47861a0e1cc51847a463384588f1365ecb793f1235fd1f0a70b528c3f85695e2346584988f2ac24e4087f314d7)
(k 8 26 0x9189496a24c408731c64dc5589b12b30c9386185a84f9964e497a0e2465245392b1ec388ad17d0524c894b22256b4829d232a65347185b052514b48ab25e20d37053b0e85891a4e6285a88e0ad16e9190b26e246938ab0ea38c499ae2461cc22cc347c2c64e44189113e24d9524e42c4c87511a1648f94612e4785b4858d748c9395e4c420e3153125e534c58d709fa164b898a921374fd5b08b4e42b4c325614e578ab0498832c635d310c51242b54d24225ca589f9962745352b2a293855d0b59c2b4a31c623c2b45a84d93e13a5387515635c958e347d6b062a3e262858751c623c30c65a7263826eb19962465695708d52427c4715b13e3f95f13f0b51fd2b18f2de9392f0ad14e2751f12b18e14e4389911a2045583fa4e1f43989514c2924f4a693f3141fca30f2102568568ea6b8988499ae4bc408990a70f6265672bc48c5692b0f20a65791e38d33))
(br 70
(k 7 28 0xb704104c8672325649c97a658890ca45c2c8ed1c6375211ae0892f4b292722e9885b8bd15941c8988921649ca491912320e31c939963746b9171393b43509193313e594ac92b24e45d211123b4308650fa41c2c82c8cb1061065e9323744a8d755c1da4c8621212f42dced24416e29c659790ea4c5210a214e19cbd2aa196488dd1ae25418b121224c57512154423e44c9392325e61c8b0e32645789f98631c5ad4911e2d49991720ea6881)
(br 148
(br 131
(k 7 18 0x23c6917a16a988832c24841cd4710230c10230cb3a7645c5a8408fe4c42048916f4846e90b28c29c618832c2485870409861364c8950ea116538830351f46b8bfa624b41fc348c21322b4619460632b51705196a29cbd1ba9f8ed)
(br 151
(k 6 22 0x4d88319628c0aa996594448952444084ca26bca4e24ea8857a6e23c718d7256226654a712748456c2e6aaa962aa908a8aea4fca69a145c2b652d2711e51cb38bd26e4ac9da6216e44c8c8c30f2224939da2ce44d33)
(k 8 27 0x5cc90af231c5392326616eba848a9a16e519270938fe1275e424e4892e12e919374fc45848b126c448d331632a659c85890a66232ca93f5bc27e24497216b98999791842c2939672ae63c9593709e25c5c41f92126e08c6b8c55bc59c5f04c16344c7f2ea0b55248ca7ea38718ab18e4f99613217a44c339961e4578b70c24789c9133122a88992114e16e22c8c9332269185524ec389c93f2be5d49994d1232aa4accb1466184cc1d4cb0a255c2389f0a30b443ac24e432d710992dc535ad09905a28c4f96a093245651865685b8c30628d21644d89511230caa96529a5a88f08a2f5510348750c257c3faae4ac578d72428b85a97916e4cc7190b0b535c3e9270caa725191720424e2c231a8ca7e4eca389f2a26592b15e30c40a620b72bced)))
(k 8 28 0x2acb7048ad6264bd11e16e23ced0538b71c4af09397a47d3106597a56476a66196628c713330d190b192d2ce61cbc94d0de4fc638c50fa5d457a32146769271864f498b220c523e2dc9924e4f4a485526252c478a33225444bced2ca31c5e8c22d48b95720e20411f564990995fc8992709928c4884c9025e428d0711211f20e44c9b93253841c9955c139265595ac1864c8b524e544638811a45b9170ea28e2964fd072b20e29591f07514e51848a2e26649cd70cb4649184dca708332c899232dc232999890ce2742756b23c23c6584793a4c97a0fa2925184796e76a4208f464ad))))
(br 140
(k 8 30 0x829c95e3744a86ea5e2ac3b8e323e28c30c5b90d11e2ac830dd25c1da33a5611f2dc750af2422c815ea0a724f89093f5ec4e4c510d12958c559761764a4b4824a9a568568a08ad4e5330558af16e514518c517647d411c64ac908ed13e938538b71760bb0fe1d43b87d2dc731da23c6ccab25a1763d8bd24447c9396325e11e5690d08f15a434959210d65784593e28c61057a821cc898b72560e2558b08ab2ec9992111e9289c929051a7276a6212721a5b86d266086ac63f94d2ac2dcbd094a4e29c1cd3f1c64349709f1ba254448410c229ca31271644589888330c03e4590d156569964c951)
(br 68
(k 1 0 0x0)
(br 94
(k 1 0 0x0)
(br 118
(k 1 0 0x0)
(br 76
(br 136
(br 133
(k 6 20 0x15e1225a9361d43e9272661dc0e64f92a0fe248ad92e15e5185197617610262906106658dd0369365cc9585b0af4a4b3841a0e4cc658bb12e5685d94e12b2049d04d95e37459)
(k 8 22 0xbb41d5f15620cb3846a3e22c47c9d25e48c5782bd6307f5ec5188314e4d85391e38c6e84d96332c29c5d9410fa4c45a9860514a49f91f11612a408ab0a31cc52c9711e12a5796e28265c9995f0ab45c4b8bb2b44bc4f9570a4a820a42895a12e958ab1335d42c88311f0be4a43597129258c27d571c65d8719210e322c6712b23e29c4e96329a54cad891a662b4bc96b13750497a7e24230a99abe0bb274478670812d45589b11633256a2e0ab0d6398a988625c318ad14e60c1cc7f0812a6ad819c56a7e27e5d9868398a09f56c2ad2b24654c2dd452822d46e8950ab26c2b458d2b19c2fa9598b20432c8b09f28c2a6558b516e32c929332569b82042049b13a9595e0631069597616e2b46e8b516b4cca08a989d262504909a32ec51a3e38d27))
(k 1 0 0x0))
(k 8 28 0xab26c9590b1ba56821cad25c2b48f05d0fa5f4228e229a3d87511a1cc3f89f0348e224c3a92b12318c4689d14e41c2550b0fe20e3d92913e28cbb08d2161569384598a1d49499608f94e4ac478d219c3e8459022f29489707552447d27029234b705193a22c468b498a164611412721bc4c52716942c9492b31c1cc54c29d232de52c1cd1f48447c632620d22484f8ad2043c85391f1764c42894d254029485291023e8408ad242498348670fa252498650932ac4fcc710727c1fc629022c654d6f524b50524712ec6e8a725e27c6284599623c32ca308b31c5ac5a8a715f1ec518cb27223c91849aca4bcad1494fc102d682b4791b4205392c21f50b4cc26c638a4a5658c919370795e41c4a707341c8f8538c720e32d6911e2c64e82d52913149c3c95a15a518518b214e274638ab0a347cbc8ad25249cbb45d1124457959))))))))))
(br 144
(br 131
(br 93
(k 8 25 0x53cc548c6ba2257c3f93f2d618aa19350ee286314a587f06b0fe5392251c29c9f90609d14e1c4ae8ab1432448fa229585391728620c4f8c318aa889f87322429c14c558c33148b14b0734fc1c44f13e0e28f85391a0e6af85315d29e5ac8b95f15614c3b96f2964fd3712323e1cc459864944fc3f91f20c07ca313f29e47c3193d1465bc388a792e1fd432841f4a193524634653c834b46e82d4419112e21c48709958c488b115628417c9f1431fc3b8b28a61065385a88354420aa1946058c7f2d5432a294821a4ca8628638a9e4d427e53d432d62ac3985714e0bc3889e8fe8b83f92d48c2e6a894711a5ac96883494b9)
(br 81
(k 8 27 0x5c4751060b71235b4a895f13eb18a133a50c4c98924a1625f45a8a11ba88827d1114e9f854a9645d3d0a48970ea18cab962162a191120a13e4c858a466b84c8b694e28691a7214e2145c8dd2a6488a49791061626b8b51a221c5c89924a27c489592724148902926b8a126e2dc5a85ea189b020c5a87b142a19ae3746597b2e25e48b8b910a264868fe14950d2f13f5fc13e3fa462462b8c31551865381d4a29792a4318bd10a624cb8b51861364fca712329e5b86ba2e21a555372be142978919552be11c4189f0c64e8919171235547f2a21ae10ca48418d71fc9b89b16a45c61a86b18228a715f54c979ab0890b52a62e56f26e14e9784eb564fd634e5291290b50b11c4345052226b88f054ada9c81fcd7162928a5b220891c49109b2e41f49f12520c122a594e3751f)
(br 75
(br 165
(k 7 20 0xcb51c26cc393912f35c62d4f0d732c3386a9229189ea2e22e9f8589475cc58c8b93d15624aa3aa222215c4458314748c53a5613d2c49a9111a22726290d29265d43091917132574a79730e63a8539224e429e5384caca5442a49b2b22241e89d31426c591422465e85ba8619c6e92509b2ac63)
(br 80
(k 6 17 0x264b118358c8989d2722a44fcc31931325e8a8b1213d68c8b92f0bea184f91628691820d2312210d3511317f48c30ca91222d4218a725ebd89f8b115229cc511328e48c2188b30e4bc629391ae58d6f)
(br 177
(k 7 21 0x2b8b51572c4e98419172561fc258b5122538774a44349eaca22e6a84fc9187d1221dd2932e5ecc488d2f44a44320a4bca1844c5385889b1524792313e5ac9faae4bca7877262a38b70b11233144e9512ba53ce989eb0645c4f8cb1864bc5b94344426d6f)
(k 8 20 0x8b4a42c5472d645ca793f0fe19755c8b97925e2acaf889a8e252a18abad62dc9d0588a19112fe948d755d5107f0e650c55d474f420c2da9f91122665c2c5a320a27e6192f13648c6e8e6958418c31ba3066588b2da1ac9a8c516e6fc3f88613628689923186186345512ba494a789aaca246459171834fc4956b17f20a4fc4fd2925e4452b12b22e4bca795f28630d8704487107c4364c50c6b9731525fc44d4f0c551c218219231fcaf96b25ebd89f8d71aa1ae4d4aa92f246246a39492c4086554b893150c8997a37455ccb0a7aaa51c6b9562aa5b86ba22116525392d6b781064acb11225fc8293527eab8a789b48c4fd3911328e1dcd111324626c2d93912c978a3ad62565c51108310ca7))))
(br 137
(k 1 0 0x0)
(br 161
(k 4 9 0x418c391713a2849b0e258c31979)
(br 97
(k 3 5 0x5b8378d651cb1887)
(br 49
(k 5 18 0x62ac651c8288727e2643983788f26c5085397a1963388ba7a47c55916a5929)
(br 169
(k 8 27 0x28e162444750861fc4bca710e0a635d1f20a26a5e8b689f09b494949790b103594717cb50ae1949b8d524a4d42da2997a3748b08896a4dc9296e14718a4d8d71ba4a45c96d4bc4a41ccc53064c46e93724a2e40be39a3e2f4439a21324e84884c9291311cc688fe06c1183305e1a2a389d0d120c2c52532c47c0991aae39052a23389f51cb79595ac4e42fa9e18a17a3148b12f4c43e845afa2fa8f8b9aaa23e4a505083196278418991ac0fe4da8e53851c9b07f28e4193158d3f05a96920a4d4b98d104d57f1bab0afa1aeb69372621ae928538734e4b58929872f2565831475c41cca3ac69f94932e23cb792b55c3145753d48c3148f95625e62c5b)
(k 7 22 0xbc8246a39221653153909627a5e823d3d29c9f858d4764c1d5510c535c8b52cc181e8b74ac142a58132144b11aa5b91717a284438a721a3f88f5cc01d48b86527223c8289927e3985322c9b52c671561ae1ae24a5b917172a59351ba2844388f2d610c5389b47c27e3faae16a26453a5216a4949f)))))))))
(br 110
(k 1 0 0x0)
(br 130
(br 156
(k 6 25 0xc2a6235cb297f2822dc638bd10d2e44ac6724a0aa5a84e9761bccc89995e196458554c54fc2d2a19334a42aa999292ba9b8ed49c538e3)
(br 136
(k 6 21 0xd71764ac998594b0a3e5a447d6b14e2b2a88a92e22742facaa5258c5c42ca2f9764d54b11f53c35c971431ec5a4aca56185564a994f336999494fc2ec998d715258d17)
(br 139
(k 5 15 0x224a347c5ca861ec3549ba6623cb28284a8976928972ae3b4628cb)
(k 8 38 0x2aa2dcb796d1ae62451d0d0b74a47695115293a8629c9a9491254cc958735a44591206257d49ca4ad25442894f25a22ca58c72669d828d2723e3446397761423238c95a862dc628a711636851c5195926a524b292d2a222c389331a231cafad23d8a126e58428c5fcb08a3a9623e9a8508da35c5b8c32be53ca18369465c46389d494628ed2a2186ac82e4890a11b4b0a5252451cb5a3213254892929144b18a18b91ec49c76a564ec71851a669f82dc518b8a4e928911525248ca6201721f4992822353f1225d8672ca4eca58ab18e2dc5186d30e8f9790a7544a48a925606717611c3e8731165245494f262544518d74fc638a715e4989d2d21ec949aa0a322447d3123c50c5193126e4ac998939da252548a71c623c6aaae286176928a1a524cc6a88f15229c7192e076ad62146a96158c4e81acb92564c43886731235492961133464d5ad222c2fe949a20c54c5370b966419d511ae4b4cb))))
(br 159
(br 140
(k 1 0 0x0)
(br 163
(k 1 0 0x0)
(br 170
(k 1 0 0x0)
(br 150
(k 1 0 0x0)
(br 182
(k 1 0 0x0)
(br 136
(br 145
(k 7 21 0x5c5a5314ca8524525271064f4d7073176b988d17208b98ad29954dc24e6b8a725e58c9c99614f4dc8bb3a17650aca24e4dd6f0314d74f48b9591865bd7b0c1a7a5644f56f50c6749ca820d1186a19275f409b594bb971694b498d34e62c4e9371aa5f4b1a561ae53cbda66099a92584ab9592e6b29711aa62cbe8a725650d85)
(k 8 27 0x628a997328257ce58832ec0cebc93324a57c1a56b2b223e5c894a9e26c5f2922ca49c20d834ac4ac9aa721265ac2f89d5c469ca29492b235cbc94129e654b888fb26256c1afe2e649493862976252be94f0a22e69e8a706d60caf9351655c54b2ae09317cdf89d2925bc958c732c27235c99a3e5184ad831ec54c17d3d0b7a52a287b29655cb49492b20be9a89ea7257c4a5711374cc95a862f253cb597f58c196a19573065ccac94914358cb28949ae2ca5896f14347c47c32d374cc35d3d0a74951712b27258c3d8992e261830e94a869781968ba864e49292b18658c35d652664f497))
(k 1 0 0x0)))))))
(br 152
(k 6 22 0x6250d2c6578bb2d64e4658a32966646395113d02f45da324c9491aa4f4aa9652a22dd4715234476a4e1629693524a4cc8f917)
(br 143
(k 5 23 0x12543116b488996e2fa4e93b2a635c9588f12752c891764cc4351909f494b08d525e4b48b911)
(br 151
(k 6 35 0x24e026d0d49cd594f2c62c66b96230c65820d0d22c4e99516329c9686baae31435d4b51c9ca460584a4aca35d233151114631c4444ca6621a958ab2be4ec499791da4a4a8917)
(br 146
(k 5 20 0x49c6585784692e638a733217c5e96128e2823d9111da898d528a54c4ad4b1131b49b917)
(br 145
(br 153
(k 7 25 0xb1aca70c469a730a8886b941163524315574dc675531731fc4dd6f054c9c8d74456534e614b7b0e2c628cc39852b24ec5e94b29ec68b1afa29eae835d4f4f4274bb19d1ae61c298e32e66dcd487f31a4f5610a91ae6a85d8e32722245c8a113e28cb99492c65793528e4b4aa919)
(br 136
(k 8 25 0xd749c9b89d1864ac518af17613255c519532964acdc8af504ae94313727a6f4cf99330e0a365d630995b4a18af18335c35d5709949c95a9e17614e2ecc521c6249c8a20d7282564519375144794315e5bd17041ac624e2deb19872e24f868a7229e9582189f35c4d8588a7196142518de2c65c8458a30432c4b514f1ac53c4f8e62e62845cc9933e6fc358b11726c4959a32865d82c4bb2564e4c30bb1ae26ca18c314e2f82d49124e4f49c92b52c12b18644d87286ab8fe13a49ca598728644c6593d0be17645a2e14f2565245b97d58c9e95314f52cbd8732861ac3f89f1724dc8f0d714e4ac2ecb728667c408c30fe26c35d170b11325c45c9392565a95e94849c48ade1ac579391ae1fcb895d0d745c10694976338e3)
(k 8 27 0x1aa2aa1af55cd597f2de4dd7b0689624e58932e5b49aa5216e6286a94e28e29cb796332c768e316d0d550c50d7b1da9e8458c18aa8d11369483f98a5b845b1e09b2dc9d0c553c58d6f05bd552c4d506a8b92c4a78d15842c24c94f12e224a10b09621fc5c55d286664a084e9a245c584bd14116a53cb90b118ac39963b471a4e04faae578ed4b51305551351c7693922e8c94b17628c226578256448d70f6578832f6244b092d0b72744b88b09d32d57025cc496e2f45caae53d470b72ecb18b88b08d1196a19450cb5f4aea4e1362ecc49632c235c2c5270516d4d088f31a32cd517d1aa1065743a94f1aa4ad431764dd3d0cb17615e2ecd529c22c11665962628ab835d372c24aca78d52dc2c5270cb5b42e49d14158c2e4a098a16e5d93d59413ea18bb2843542ed434650d)))
(br 75
(k 8 31 0x10d2a219cb8a865ac578ed2be60c959412ba5549e895a661a2a3850c9995d2822f476a4e5549e9611161cc4e9472966b8a711e38cac9352760488559321a5292c24cc618a916a6893512623c4d88d1c613a538a10cb96155c9a9622fe4d45898e09b2c4538e32bc76869cc697d2be9485b527266a1899a82272b7886ae22caa495d1332729a8e3445130768b8a52ab8d7176564a38a34b4444999aa04894e888990ea61cab8671162bc4e8891a223c9693d196555175a432c588d54642dc4ad1126630cb98a71ae53c9a88f1110c529eab9333060ea639551652c29c8abade14f595710539325c5471561325e8889274d418a31cb74ec76a2656424419d1345c18a5ba3214e518939aa38d77)
(k 8 35 0x155051a1a2bd432a22dc5a8555295c4be95d2922529e8b12be5dc9596b1da93965224a59852825649d93519623c99816218e4f82aeb19395fc7f1395bc27d7b2be0869d89ba6a1322d86591e29c2724fa660b131c7309f132504488b51a24d44990d1422a4539160b91a49d03789394734e4dd3936624cb896f2664c91926a29caf0c385385b85b2bd3913e31d2926a23c1cc3d2323a82bcb124e4cc4e8b294114e2749c93532d6b0b719649c8d1dab49b12251322e5846a911)))))))))))
(br 150
(br 104
(br 137
(k 7 23 0x990c549c6185d4a458d0511a204bb85f16922e9e86592649424eb196220e7683895e0c511a5845caae41c4e8ed1264dc7b21647c12e29c4d8b9162ab85f3360974e455d630c22543d98f1da57c5391f2dc2044f95e42c2ae4fa4aad855caf12949c16e4f98a4bc4bc4f9250e630c5c90616e494d789b33663c97b2e07b2bd0b107196b784694e3b48fa461329982785f24a20e2dc9f09f16e32c9395321a63c7f13312e5784ca7248d2b)
(br 164
(k 5 24 0x918618b128c458832f22dc9c87f2de4fc9589326e54492891a8e54c9992f27a2bc938c5)
(br 168
(k 6 22 0x13b29686946252494af8a193e2c43b4af1ae0f6a38cb42c42c5f10d49c1710b28696232cca8a9272504a68ed11a18a8289325c61835d0745ca984fa6620e494a090b2724dca98b914d4cc93a562b652d2f05f13928d1f)
(br 131
(k 7 27 0x418fea183f8871064e53f42c4592f29e4ec9188f14e45c414d728e051a46418a727232c488b50fa1dc3d89522e4b851a3e2ad292961462169f8971a350c9ca6228625c459231ac50c42c8f95515652c488d70e250c9a9462342c49727448c8b9da14e2349f84b96e19c5a49f0c21dc55937314314a3892a7e47cc3)
(k 8 35 0x52c4a42f87912235cb49352565e49e9952ea57c3f89320a2747694149c4787b15e5ac9b93327e5345351f0ed4940ed4f49b99647c32d551ae4aca394329612658c658f614617d6b07b55c102919162624ac3d9231cc27c51a6612329a4a43f9271464dcb72562d2988a72bc54c52d3128e2e52542c0b148caa9632625e5431ae4ac3c8a92b25ac4e93f14e4cca69251da4b8769292ae4951706b92e2dc5785528e54c6194123e2e2918b94bc17212628c4389f26c4189194e4ac8f82bd0d0d74a4768fe0f65b8b1894a7e47c4f8be2525bc8f9370e22454d09913a548a6a6a1724683b4b722c2dcc505b9412561fc469351722fa4e0a3264c29272f22a4a6a6207f0732e4769231469f9960d72744c4ed49432c4696a8592f09325d39)))))
(br 100
(br 131
(k 8 29 0x48c4a4a329224613548c4bc9189f29ead8dd2624f44c49aa1a518532d613745d4b0fa588a89292764c49b94f1ba2e43e8e61ac48d2b058a524c4bc92f26e574b592b2a2418a8a4a246a1815d2944c55c4f4a34e422e9ea7e06b4fc3e8ad0a32d414e9f92e0d63984cab210a588b8a964d4988a1aba4dc4e52b2262de52cc7a46296a896b24a0b8aae949512564dca5a2e8585185194e4e428d5121a2d42d86b0e661858858a4642c9fa8e14e10252ca89464c51f0a7a9225c51848a1a0951fd3113d4fc28d370a727c4c42450d5e40ea5c8d50b51c49a8a214e2164888729e1323185518628d2912908554451c9121623461162374bb)
(br 133
(br 110
(k 4 6 0x1252644a4488a927c398a7)
(br 171
(k 7 21 0x1511aa0c393245d5b266949892b22521aab8917684354b10a75042c5d913909712724652d3956ccb9672564ddbd0a092326620cad6144e45792b1aa4dc5c8d721421a4b8a728c4a45e4a08474e46b83894e2e2928579aa1a84346bab6564c199722e62cb389ca522b63793767c50d5f0a715e4dc4c89f0c21c49284a539172a0ad209b2465743eae2564539552565053f)
(k 8 32 0xaf64c4f96f2c231d5b27e1c49315a60c3263d8c61ae9e9370e62de8992523e54d392661aa31cb596f1764ccc2858a7e1f44c86a8c2245191390fc504c09252c2144308b12a22556914b14c2b4928b1097504b09450974cc41886ad22824a89c9aa2ec6b95150c1165486a8910e647c419a126e6c4991762c44a8ad0735142c4c70bb50c5e47d1392d454d330b14944944f53923e4dc58867564495414c444c44d251724cd1709913f2d45d88b2d2286204898d52a25548f8bb26e9c8a196245c998a7047d3f12a2ec992662b49bac229629a5215a4f4538b11aa4cc2ed2513f14150c948a0a4e4ccaf48c25c568af26e26e0de2bc2bc7b0464dc9b22ead83d88e13c14e988472829f84d83b94e13729d3909e1a857a4a27e1fc2783f94e4948308327c20d1f08314ca3)))
(k 8 24 0x14b0a32bc50c9748c97829cd528652d49143544a6857a322329b8c726629a958434a31aa264a6951282938146a1a3e48d39135097a521c44c97524630d5b30a5dcb49192d68b89e8d51ec9f858a621aa49c9991f22e1f458849d232e44695110a534bb1c609112e38c988c317223d0d17629ca89412664fca691724c4bc4bc6a84c95111e5395e2469385698e1335048ca9a4e43540a755c970c22043395a21422c990ad2d45c84b9861cc184a68b112316225ca727215a4095e2ae63a5247c6ea260c725c6a8951322d4469470f61fcac93914629ca593f2464cc5c5192622ed25)))
(br 92
(br 140
(k 7 19 0x12722e4ccba8c528e5dc9c8ed2c247c58d0b24a06b28689857a1631c6288f23e5bd4d1871da354628cb2864ec1d56b1292664c83b4914acae94f09145c9292f24e9f82e28b8b725e50ca494f2ba26492a7e5889483891f29e5895118e494dd)
(br 148
(k 8 27 0x14724e2ec6593b2aa29cba93909b5e463853d0d2d49b91f27e3b4b093308105190231c9e8bb24e47c4a93f5043487513f13f32c17d430e628c49d9714359c3b8bb13f47c17c952643124156317647caa9390ba1d4549355a42dca709513f244d5123143504b126e4cd0b07b45c216aa94323e49c768b5132504a794928ea682b4939532864cc9c9472c22c48fab65349fa5e22e04e95a8b94f1324148f94651c47c19c9914729cbb0bb29ea185d9052d458c85ac211728ca78730a32d4811da8382ec45d3710d53c4088341ca38ada4e10663886a8223c1d4af10b22ea593b1c64bca99331da47d510a796e16e5552311e2826a94d07f14e2d43b94558c5c458ade20c246246a095e5a5390ed13916e9192216e10c479372c6398aaa661272be3f99614e19ca68ed2aa9790718e8988589914e4ec9986715623c978978fe44c5794724e4e4dd)
(k 7 31 0x48c9f9832be59c9b891a3e4ac5581fcd51443554d10b2bc435512ba0cb3b4ca8ab176574a69351aaa094f028691ae235448d6128261486a164c93b25e1022de488b79da5449b8a8a1a83841d0b2f2534b0947414354a090549442c8698e1324142450d286354b095127a494c494126a47c76a4e1073144354124a4146a91f27a89a721594e4dd26618458917)))
(br 130
(k 6 35 0x9c849c9aa2631c308d514623c5793f2a642c9996b64438d43113216ec89c9333022c9472a42a42911320e574b593b26a614bb9695e4ac854a3e6a4a492b21a45c9294d0e2584a0931)
(br 160
(k 7 29 0x4ba262055712343412e2bd0b29e4ec999270af44d43085a86292659462625a57510d5ac49d4d10d35c56d2f097ac68b8859764fc42cdd2c49a8ed091a524bc9f95126649c5d8d73542d6434ad94d27a63c579232965dc4794f1da3553122e95895a3e11f2564fcae9832e249cb105a654ac92f26a3b46a830658aae91a8e494d4939)
(br 168
(br 156
(k 5 24 0x12718e29ca58af176564768d514642c3b93d2a6614bb92b2621da8c88d0e23749290d)
(k 8 33 0x10711716332ca18d510649453a1622eab885a4e255312764bc34971016507704ad88f15e54c9d94b0b550c5b8a70973541489993711ec894f24e4bc42d6118647ca39a94a44cc354af15631c5186f25254c5b9370c74944889f1335849d94304ba16b788f29e2168f92f24e8c858a9229a12e16e4bca18b529241c308812b4b0899a9a6a4a997110a94925256235130338750c24ac488ba2a4a68588e2214929ba2261528c9da14910b26653d5724e6a4b08839aa9486123e1966e92b0e25ac97a6a056a262bc6e85d10a28c8594d0a9164358c511e2dc29c4e8c541c44c4085d10a31cc89571465859b4a4769a911320e574b593515e5e47694d5c4468d528e35c9587126215a42c718579aa2dc76a32216a58bb24a3d85890705da0e644a49472964dc638af15b45c8f91315b22e939534a4b486a96128630c8f895464354839132a6614bb9690e25e4b5a6a1ed0d))
(br 137
(k 8 27 0xb112f058961286434975a4a484bb2a2aa5848687b22e3553d0bdac2d0853a726a5570b12643b9530ad14d08e629170c515a548d50f6216b08489171625f4a999532c4aa4e0a755c292aba2e30c45d2331e31d710b129ac0827c9b25e4e44a8ad0f65784b8b1132354a48810ee9982c82a4af28691907106534999a918412e4ccb137421620cc715e54c9b8ab11e32c538dd0974cc4bc5b856d4f2b42c54d14e30c99a524949c8d546412249c6a94d10658ca92662bced04ba663889995b1da3552b)
(br 140
(k 8 32 0x9d9372ba5aca994729e4ac8f92537450c7192b15a4953f11a2145b8d529a5885892215e494538e21ec638bb18a56c9993122e10626c29ca31962b4628690970bb26e4e47315a50c9287114d0f64a46593939215ada91f354990ada6220c354a70a94e4928569961334a4c513f1a44c55909713e9a85689128c8f8bb5e44a4c70949361f44285796e5ec9992519613e15e4c95a0c24c4bb1711324b85d8d22626282dd2908b2a4998a715a488c717c0c22ed3f18e4c4791ba26212625cb887707f26cd50ca27c5b9371171aa6384b95a155354539162c635cbb0b7286578a2a4a0e651829d3f374b142c9385c5431aa23c9a92910a28c3548b87d11e314658c325c49d2f1275844a87b0d50ad4c45397b1863145b8b11224bc4a4cb2b25149927247d0d09916e4cc928912524ec8b91f24e23c978cb15230ced)
(br 152
(k 8 27 0x6584349949c638a309925c48c8b13f1465389393f1e4354a5a0e1ae92a1655c35c8f9572560ca47c6393f2ae4197609349cb19832ae4dc5395915347c2d64ca1a4949189598621aa7a8e21a9d83553f29a49ca79252ae30c9d92345c4954916321a1066a8ae93f54c27ecf8c72d25649bac252c5189729e55ca48c327650c584ab91729a9188b9760be8f92556c7181cd171aa694cb98918a56c42cad24a54c42d232c2132a18a329255c4791f4ccb102bd2b16a858c71464ecc496f29e45c354519234ccb09570cb22e93883a3e15704c946308b52c45b9c90fa1d4a28c70626c4c08c52d2868954f49c8ed)
(br 56
(k 1 0 0x0)
(br 146
(k 1 0 0x0)
(br 88
(k 8 27 0x45c4c86b90658456933057a1653857ca193322e2ec56a16a693705f47c4789191732c6194f2924bc12f136ad88311664424d1725ce09810d542cc486aac254ca188f18629e50c9391716a29e5ba464dc3551f09f32d0d08b93f26e4bc8f9361cc918b529e2aa45c20c539461dc9792e17c53c9f98610628cb795f27e6b84fc29c6142c9793724613e53cbc88594d45c8688ba5e29ea193728c2a445cb096d4fc568c326e53caf9435a5630a495a15a8691726e42c4f97615f10c57c618bb25c4354f27e5a53b41c24e2d4638af26e22ca994329e61d0d23e21a918c30aa4fc99a8e14307a49c6b94526a4dca5881116859872664bc8f9ba9492b)
(k 7 30 0x810c548c0cb31428c830b567cc48ad5e42659526e0fe15a3094e0a7555330972962bcd742c12e91a9e146618838c3246122518d715e52c9985945c41d474a445d4911a252769522ec216314558af17635cc194b4a45694727654c8f8b72464dc468d526a5747696b25e53ca194949c9590d)))))))))))))
(br 136
(br 113
(k 1 0 0x0)
(br 110
(k 6 15 0x21647c2c48b1192724accb2fe60c32d370ce18e3188708326647ca88c719213e3c86395a2de9fa862562c4b510b1624b81d5370b123e4182c9960ec3e83ea662869c9462a214caf)
(br 75
(br 133
(k 7 26 0x53c53c4356910d4e495ac631cab84c8fe29ea293514550425241b0652ca88634b58ad58c4e8d5366514638c91762c4509834fc4d8a78932bc35c6f15b256c98498d72d4126af94f494326498b713e63cd79bb3462742b8c727e4585a54f0d54acbb92326299815b55cb189353c4196f0af19c3f95f35c3b93f0be3182d49b0fa31ca314515a15a5795713e494435352665345c57d10229e91856abe2c427cc91694aca08578b71522c43f93a31d13)
(br 98
(k 8 26 0x5083d85b0be19cb591734a26c688a196216e4cc148450de344588d71ac5088711621810cd75d44cc4da96136c186593128a50c4e87514212232d1706b35c4a539162344205410d74cd23054a66a886b8658863b82490d2ec5ac4cc638865444ccd727e26cbf95b2724352b0559ae152434ad1391fc4fd4b10a1ac53d2b0439292d4a88572442a4c70de1524f86b9a2152508509bf2c4284bb24c5a4688b11420a216e2a4b48674a4509321328689d09d2b450c6595729a464b190d26a1ac56ad615c4a48687f2ec4d84c89d4ac4ad410cb22ca88c720c2ea2ca4f89103a883155391625049aa9e1963f84f87607f3445a9415fc524a0abe1425fd4511754432c8b0cb0d120d8d04195a3065b8b1156162a887e16a4d86715b4bc53c5b92f0b727c1d97f0ce3782a2948ab0855d45508622c45cc715f63456d4504319c58c3b09f1bc2a47f15b2522ad2f17d13)
(br 93
(k 6 18 0x2865885895a20c2f84187e52caf86ba562742646ba7e12b50c5589d0ee3583e95e0d72b42b86b95622c6389d4cc20c951920b51244a8a1a1a2866389d2842849f)
(k 8 29 0x2a49d0ad2bc35c3686b163694234cb0fa2a4ab89f035c7113e6895e21c4a9560d132c5719212a284694cb4ac19650c5789d24c358379626a86481b86b8de0b49a8a92265899d07616426c9d1160c61169994215c2757916a25424ccb5442666b8571362d45b858956518524b12ee2a44c9392262842accb12a26c9f8b72041022ac4e96217455c6b1521341d8219364e43e91305f32c5a89516e3f826658c4513e1bcb11160fe1f92f0f62d45b83b2624fc518a913632cc706f2328686aa4611657c830ad0992c42d2589aa2844087b08695a898a198e15c1ae588d614953c9793f0f619ca59236542c5870a10ab2b44287b5e4518508d72d42847f0b50ec284a90ad2742a4638ad20c2ad170a310a6883186510255c3d8a913a57824cad1523e8950b51a20fa20ca91334e41e4910935e46b9962460d144cb12dc12228d5b12a44c359710fe65c4193919635c3e8d126d29))))
(br 145
(br 133
(k 7 22 0xaba7216c489751392d43f9632c268c1162c45c9754dd4d15b514a598704ea6e2e4aea8228a2ae688abaa65dc5056130e574504c38b558c27c5f1451fc4e468ab6898d584f97f22c5a483172324b194110e52d4f06f272344b18af30e2d4c587f2ba1eca31450d71169b8af13e504bb1574cc2823449f16a4cc6b84eafe53ccb065a9e1acc693909b2d4df94b2c62d2b08d130e5753f)
(k 8 35 0x35c131292b494530e0fc468952ea13257a9e07f35c6b0760fe5a857a2e0929f96f10d50c244d51725d8589162742b5130b13444392f15b1ae1fcca84193a5749f28225e99862d4f0f25d499917172574a69411520869894316a35c9793932c1fc35c459624d845c5a9364fca193709e53c22c2a9962b422c870a916c1fc6b06519655c4387f13632aa093e2de07e9b95725e32c3687b0a2264a18871365045c9060a922c4c851272504688b927429e5687f1325d84188511a1fc4d89f1520bb0ccb5282344979ae1961ae22c2993e9998a0be2bc264bb0d622c9c8871a22dc44c9f0b14dc2c45690613e45ccb0652d49794119c14c4cd4f04f8a79062a4a29750ca2dc432e22545c9391921ae5d8b50831ed2914f2bc2c49b0994bca3))
(br 152
(br 47
(k 8 27 0xa7814d3f10e67cc98b525e57c4f89b026c930ca6288319c2a65a4bb28a574c697f32626c5d52f1dd5b05313c27ead845d5b22ca0996093176b186b2f260c3c94f50c32c5b0d718c0c52aca28b11aa4d55b2a64fcae92522e5047f0bb31c57c9f97f15329a5d42ca9f99f29a4d4a4ab6bc856d3f22c22ca198d25e5c545063a8656d4f26e3062b6b189b31a68a5209b0b5244351632dc6896b282574a9858a9ea5815669d5322c328a5993176cc9a31291324e49f038b06bf84194f2dc2ecd515331c60c631935d51f0791261630f2ad95328231cbb28623e9fa561ae2642b4408a1152344a78b14a4639632ee578498499292c4204ad29e2842785b0f223e26c8b3061965b86885714f4343f865116204830ad2821e4b48b71761949f0b1976318b19530560fc5b9832bc2a4c742c1169c9630ad4ac6b85b1630f6354bb11f2a6494a489517622c7f0d72bc35d370af50d33)
(br 88
(k 1 0 0x0)
(br 40
(k 8 22 0x9b15a2ac6356314d32c9c92b03f9969989993e49832c9987115f4ac2d51f24d7516904dad63444f9191422ea55833a2e2d6514558862b4a7ab627e2b51f04360c9984987f18e4cc688aa62854c9908347c9c96e0ea252234388948ba5a84196e16a508379832b427c658498ce1d4638d11ac24c5498a18e99a1621a314b49851054cc3c94124a4e4ae85aa8aa186b84d87b24caf0d7106234a08911161d43d81898a1e45687704d1562554f18e35430650cafab642c99a6e15a4d46b95d2862bc6aa7e0ee4f8628e2106648a98b747cbb)
(k 8 28 0x126284b51221d45b89f8570fe31c1e4a121a13e2e87d14120c254c9095354bb0499ae5483f92926c2dc4c9a216a658458bb27e102508499aa27c32ca919231cad0831962a69991728222c22d1917620a5b82a4ad4a46898a05489924cd70ab2843f8d113726caf0b58ce6ecc18ad0a616a5b99326615e518a694f5fc9284f8c518e6585c54d26a324d89ab28a57cba94f14f17624c33879594578a7a5249499a6e256a081d49b52d0b02b4931923549b3121229494f25616c4588718e1dc4f8a110b28c13e629292ec35c4f0579763184f8af21631c3187f1763589510b1292ec264c525616c2789f18e4183ba660c615a4993332c1fc504c52dc3144584f93209f24cb522e4cc3f8af2a47b))))
(br 61
(br 173
(br 133
(k 6 21 0x1368994d5fc51495abe4fc9b8a30ee13a28d4f0b91d44383a8339131449b8871462649f09d2a427cc511322c26c2a86b35e1dc279370fa53c9f8c515a2982bd1310e4fca58a318c4a45493f0d635c9296e13e418cb)
(k 8 28 0x5785ca7e2041d90d1421fc9313e324d18550c609992617ca195a11c508950ad1d445c9b0b96341546744c11ca30ee07d2d22d49992535e2a4a32ae1ac9f94315e5ad3707f4ac24c830772dc4accf8830fa18c5b88d0953243887908326417d5f0b1a56bf82744686322e574c697f2563b93f13e5084c95e1fcbb0930d61549990d16e6582b89b88334657c5797664ca18509aa15e1d8a7992194409ae0931221ac5689d26c2192b13f0b945ca283396a27426c6b0aa13aca9871fc5ad3711313c1634fc368ce5acc59370d615c3085311a2749789f1326589789f1dc1fc870fa17f1324bc930ee60c3791653c57c959374cc4ac154932ec24c5d8b50ca6b85d8d715232caf92f13e13c831132dcc5))
(k 8 27 0x10c1fc550de4dc46883314858898639221f49f05553c53cb706721615cad14614631c8b04f8d63c85189f284286298859362865483f9425782bc65c671065c84995a574b085ca8a32cb18791164c85c90b141116628af1992722a8b2ac6172ae8519063285fc9b2962562560d65a94550c568b299653c24c9f10521c5b98a20c4dc1fd2b0b21f4508b715ed589b8a10fe14c5b8499965eca59832c253d0b14318c4588587f12627ca34fc18a27cc59431435449310618c5189984c91716a4cca28710aa1365488c95a42c4598a1f442c829421365782549f18a272828831954d10b275770772262bc27e499366480d6a182d22e58c3ca561f44588d21624c248571462bc50c990832746a90d09d13f20ca10994a4a58c91432c61c4308a8922514248671924a4458571dcbb08121629a2052921a354d7))
(br 78
(k 1 0 0x0)
(br 54
(br 166
(br 98
(k 6 20 0xad021956252116558932325694215a1c8650ea272234bc969156175050922d42b4a908295267ccb1132665c85c8621522b427cb91163384a4930b52844587d13e2a84149f15a154358750e22ac5a9432dc1acd1)
(k 8 28 0x132338a31521bc9f88d0e24ac1683b10627c688490f219428cc91960958723269c8d71922a69482547c419051392e24ad131963f8498b91963a849849916638a1ac6126252568cb07f5142485098e18e3a8b90931ad3307f16a32c518b71160c4568c20d10e22a464b965741acad2bc27c14c6b093266948cfb460f2638469291dc0fc571251532b5050d758c4fca3019cad265430a105f2ac3789f2440fc509062320998bebc89f2a24943f8772ac208a15740de2a23189f47c18c670a613e3b831a520ee0fc37b0655c519631065c85083f01c972ae9925d82847f0b909b44c508571ac1ac6715215a44d1f0a5a3e4982bc991722484d8ad28c41963041a3e5d8948fa05724ce59ae0d6234650a15750b))
(k 8 25 0x4a4958c70ae5d8949ae354408d10ea12918e60d1f10213cad0c722c1fca90b964c2d45d8991724f85c8c752c978a18a90652d49b0bb1723444d8ad2dc26e22e4d8a11729484f28252caf026d434a4a0ac60d7114498bb2d6176b187509f2445c84f28226ca594632c26c9c89f0de1f49a9292822842186587d26a54cad09f2ec3882997212b31c8305716a1c41c86522c31c3f88b16a106a996e16e6898a3062b4a58c92a657cb88bb14f1292053725658d0b))
(k 8 34 0x2b4bf89485c49c8ad314594b12baa48948fa1364f99d1425aca29250b59361951f0cb10c6a8658c60ed5b09353c24d3719335c18cb71636cc28ac9a16106c188595e0fe18a458b90ae3549b8830cb1f45086336610632cd9a722dc578d714c24c5a88316e5a49b9834ac4ac20c9496333e52c6a8b520a9b91f0ce5d8b198e12614d1324988b18a204670fa2c45d8299ae0fc1fcb71511020fe5c94520c948a08504932d4b49195e435caf0bb16e2a49498e2521768f8c715ea7894a5e09353ccb54c2a445c5d92635424cad2c607f264c51254dc5884d85c92249426cc91522543e85a95a0cc408ce1361764a49129245c9283b1022c46a87d12a194630c51765b82b4bb1321fc2ed5d2d25449b92520c23e4a4498d51425d84616a1946a8a115a6b84149b14d2ec26cc72c635ca888327c2ec358b12bc1268f89e03390249925296574cb0c72ca5a4828491021949c8af3321f4b18d54ad43)))))))))
(br 130
(br 104
(k 7 27 0xb190b26a35c9ba52574958ed2664c48b8ad9412628f85c9474942c625d293141e55305b9312250d0894fc55945089042d630564fd290a347cb70ab4944a4ed2663146d0a1ad255444d6326a53492894a82574a29530e24cc510b712eb08928a921a2045c92917c0fe56c9894d07f17ca7a163b4cb0cb1da2345090b16a2045485aa624342e4ab05a99694892ac21412653f18a498dd)
(br 152
(k 6 20 0x9c95f0ada9e94895a662521169999618a6389995e2f4264434c52dc2654d1330994a4488fe2ea4fd410c72668b89c89f2a21aab59172661dcbb14d06aa564cd7547c76a3255c40925)
(k 8 27 0x5445c9432b4d08852ee0a95c4d513332cc282a5911371392e57130a40885a8219924476a9a29a1f4a30b718a388c5a7e0d50fe2e44b94310a2bd291465045d94d2845446aa3e0f222428d4f15e8691700ce27d9117a2b46b8cb38222c448af1eca08ed1766c53923e0b94e4508d52d6574a29434fc3689722e4c89c88f89995a509b12821765e8ab15e1426b8a1a52116bb9690184a12ec664ad152a6886929644284ae8a6a82b88ed0868c70fe5086395244ca19330ca19c948ab3141324346ab225e4899a12e2544309292dc061314948992a45e8ed32c1765083aa7218ab88ed0450f6a08cb2e5190aea3e6e88c88c8a1aa2274bb1121564c8ed322144b489710242c6e91f1191da47c858dd2d24d541494083464992824a428e8c95d26a216a08f60f6a78949ae1368685c9961324a4a092e5442ec628a322c5a89fa4a2164e88c94d44c2b45ca3e37561)))
(br 134
(br 106
(k 7 21 0x4e45c86489326e2445c89b4a44a47f1515244acbb0a10bb4c55d0811424c44c5292a2a388b8b90bd4a4559512922ed3d05c8a342c4f93b2a225caf84f25eb58246ba8a356ca1894a9e5848c853cd754435d371314ac27d1330a2a2bb88b9372844c4cc8d75ac6583253128e4f4898cb2a2ae8899232d6574b92c44a51f)
(br 101
(k 7 22 0x314793125a422d192ae132cc8a5aa24f45190b4c40ab16a2dd793622b45191922e988b932a9482d47f18e2dc438951465a45c97a1724e93912916a4647b0da0b48652f4a88850d228cd10932acc2977246254988ad0e21e4488b518a42c97)
(br 91
(k 7 19 0x149464635290ada5261c9e9132d444c6b91948c5555d28a2aab2850d5b544c285aaee132b488c97a07a9a9391752c21a44c957026c5aaae35c0445a8d74e4b0877106d885885611250d310b5089554a1a5e948a99132c2614bb9351465a49197a2a217d1f3444a47b)
(br 104
(k 7 29 0x2164bc4e44b8a12d21120a105220c491160dc2d89f09f2e42e4a31569c844b4a1570b928ccaaaa314558752ca5852f1391444880470b65787711624c4b91235c1ca72144488ab1b4c893223e4bda10af6344e45e89f2d457c4f9694c45a498aa29497712f48c38935)
(br 139
(k 5 20 0x4d80ad5d44088926c4a8a109b6845b59917218aaeab62752f1762524f4d7256614bb923)
(br 86
(k 8 25 0x978e321647c4bd292aa25242c8f9922ea5a89795e274b49510a8a525c8ad862ad24acc29551422c4b295d28ac389793b17257c4e8912a22164c8a7a5255450a720e22c45092f6542d5910c925225238d312aa51450d652a242c0711d4c94e48fac20a7a52594a29924c4919491c647ca89160adabaa18a8a528c86b9492aa514bf8b529e1ec6493913a2ec4a9571725dc3250b30a544b48e323ebc84c5472ae5149d8c913a42c6d53923e5dcb29692a2b58388ada9e184b49230e34c535)
(k 7 27 0x18c41ab62bc5e9390fe6143d858d3126d2f2ee5a42bc4496b2fe2f4a788312e8582c53150c8f89d1c61314a49e95522638cab13e2ec4a84b8ab0da2d44f8af28435c718c917a514b489f23e2ed190890891224eca989893650cc3a522545e9352a2614b49391432ec4e90b1392529b8b2a3e38ca30a491926a214b119238c8589d13e2ec94a4601762191327619d71264c918a4bc4e8b10c52163796510a4d48f85e4a7ab628491a52544b9)))))))
(br 152
(k 8 27 0xa7aa21535358d0d53321e4992d21aa32d7526e20499865824c9488932c5d8af31c0910fe4493632cd509f0b5224810b49aa92895865a7e5b86592520c314495751941aa6b92e08d32c224d524a2bca30459aa19453d29266919620a3494948912560a44183b0ae1942bc569373544a84c8e21eca12720ea0fe26658ca99ae20c26ca30ad1d48b9022c4958bb09b31c2ca9c9352a68f8928ca0de24c2984f2be1fc24c5f0b11dc57d250a315a1f49b95e3069184ca561aea7851a2e4cc5d91f35428c9991f2d2949920b72f49a8a11262c44c9332d21fc4f8548ca0ca204a30920995d4b4a82081162658d74a4959a2858ab2ae50c97919)
(br 133
(br 148
(br 110
(k 2 2 0xb1937)
(br 106
(k 6 16 0x6595245c64899a262bc2a47b2c22aa544b91132842e26b92e13544c5356326c22699b2616d30ec697f31e4e4ba87f1365ec54d6148c9f91f)
(br 156
(k 8 19 0x16110256c645532a2282508ad9232a22a43d9921954dcb494124664c5bae20c91269ba7e1520f64598a1022de56cb29612a29fa3e36a2b49194d35c2e24c848c99204cb091a6e26ea6a66113534ab9652a664cb89612d248c9f8d713632d350ab8c99795c49995e24622c3a86b056554a696e0832dd7b0ad95e2dc5c8be1132bc44cb71221d44e8b51024cc548931fc4dca308915558ca897132c4f49b84c98a9f89b93f47c1963a8c523e2146b8a14d4d108117144ca88a108135c4d92326650497)
(k 8 28 0xaf09a9572da5bc3f89948c2c54514556c2443688315a2c5372f250448cb92dca88bd97117b2aaa08c39512f21f53515a448a8a3e1361768fa7e2460d26884c8d11b45e844a3e15a9f93322e15a344a927aba84dc9a96e50417d3f2ea4cca8ac22ae16a5b93f0ee5044d49b25c35c2a4b71ec1132dcb113a2645787b14d25c2e49b21414d2249b0b11a258c8b8ee25ca313d12e53c811710a228254d5528a4f427d351522c22f9330a0aeabd8a897556c0f2a695b5e42645495b1ec5c4970912d425d17068a6e5e53f0b092e5a458d4d2a6a7996162508c9))))
(k 7 23 0x4941d41fc929725bc32c9d14626eb089ca46688cb9325141bc4c8b518a4dc9f8f6194504c7171204be824cd705ca8256c8927e2543692332435c5188325c1371266495556c918b719621c8b89d132244ad0928cb1325d45d9612e4ad93f2fa664c695d18e194408ad12e514b109913510244c4887527e554c926648cd50cb374494083494d12e4a085a4a09a2658c395a48c4c87b28a31c328d52c225d4d))
(br 137
(br 140
(k 8 28 0x1510509125c4ad8a929e514535512661d40af224a15a4324912c294813e6395a32c4a8710fe1944d8b724a4b88d1512f414d27c389610de1f44195b155169534ae9252562baa084ba2e5698e26c1bcb915e1422864b96f2c254cad92930a5ec658910fa42822ccb1fc4a54526e1945044591748c58c5793224a5582a54f22e504a29aa13e25cb48a14ccb10af1294bc2d88b1962522b9390ca494468b09333544a4970991964e49288b12e2347f17a2dc7b014f664ad534b128632c998a4a822ac2b45895229a4c8a28b715654c549372d248c224b9266ae8245295d42b46d0569523d83d93326e45c97ad626631aa391a25e27c329331221b43d8b91521fc468ab28429a4ca726283697515e2f44895d2a225c2856924a768e3)
(br 148
(br 145
(k 7 15 0x324274b709f2c4b1876a9a16e4885b97122c2dcc50aa8c5505390a48c52dc5a98b34425c2b4af2840b95fcb71fc5d4554b7272b084f8a196215eb78750b153c504ed1752dc9c8d093a162b09aa1411fc5c82c54131a4f84589d344cb)
(br 166
(k 8 31 0xb16349a8992a62b4b7169514979551921842c656955112a08688b917a1d48f9351929c84f9532b650c978952c61f4999172923b45e88b152634a397d2aa2b464aea1752dc5e8c91262ac4c824c991b458c9724425c2b4978bd2aaa086d0626842653910a28647c588a9116208aa15a15a588f20e35043f9a133222c4b8a926a1747687517a3245b8f622e324998bd1da2c66893554413e1162b4c70ea449393926744a945156162498b92ea2a23d89932c58cc68cb2a22a2298bd23e54d6105498e26c4a8d11562f4a105ca8219231ca11412c45789aac23b4d5)
(k 8 32 0x17213d23e4c849972314588b517532ca88ab8ae5b4d11550b624c4fb321e42e49d18e1ec504ad0b72aa2d43f975162548248990673449505727245865a2e16250831c552726484d89116e2e45c4b1282254d526a44ad258409c95e688ab1962d43c9550f62b5690b49221125b9331363b45a8bd0ca1e4a92fa1a2a089aabe2045084a9922c453d1705c54f50d572924b92f0b0af6154689472aa5c42a49722e5248f8b12fa15728aa499926a6444d5392e253c5891f2b412e5898e12e5582b4b126a2544d85889f3448f8b92dc53c769aa1aa5e953099972083284ad1924bcbe8409322dc152a19622aa4cc4d97f2d260cb69b710a4e4b8857a2e4d48f95354461c50cb72e245c9a9492a255cd12245d44d53357d5b)))
(k 7 29 0x2aa27227c4e88d1da2d43f89b1a21a25b88117a448a10b1354325171391a22f87192e2d64e54105092e32d612ea0cb25d452460cb344a092f2aa28491a7a55ca18314ad16e3547b13212e5a452432c6492f544568a6a8e13e51d5b149164b10fa674bc89a868a8e8f88fa722c29988f94d1b43247b1533b525)))
(k 7 36 0x2c49284e4505431622f4a7a321929294b11956c504a12c28f9331da3144e8bb15e1c69f92f13628665856a924f44e5350e309caf64d49fa3e524a98ed29e4cd290b124a22ca78d71363b4629331424e46592e5c41724c9a255c3d8931aa2dc91917)))))))))))
(br 99
(br 138
(br 100
(br 86
(br 113
(k 6 20 0x8b1364ec528690ea204bc95d151214505271272b6928b511e57c22c5448123422c928a624e998a68810e2444a908f936444c3)
(br 88
(k 7 28 0x850850832a2338511020141285d06214c448630ee0f45f15342c4f822c611c4534951554ccab92f0810752144a8d212a248165130531190ce42d1327c308b792f23e46844c9506a3b87507525e218898c645c234c32562a89b8c30aa51828c850b243422d4917e4ac9894a0d20434bc552e64348593122257c9f91b11e18cae91710628c97)
(br 68
(k 7 19 0xbe0a610a1ec369064a49f14a2d420c8725630c20c8d1332bc20c9708d18c0aa24e45a3e21c9f91b15e30c4688fa4a45ca302046311a45d372564943696d0724783b88f42c15e3889f2de4cc078391862d41a892a1621630c8d98d29a4bcb691e0d623c5a8712341844588d1864cc5510b11aaa8a0a4e1515051f10b43513)
(k 8 26 0x18c4b414454461062928952ba3a83aa661365a8998d245c4cd270615045051912507b0c61d44a8898aa4bc6b2222d442d3322e38838a1a0e2434889460e21a48686120c1164d88f11a17a434ae8ce4b4349170a22551f0468832520d64b88f1d45a9130d229422d4112a2082723a91623c4695d12a294348870752148b88316a4cc490458af16a358872a249c4d95711e12e4188fae64bc45ca32324e531045847a262141b87512a4443d92b22e25d0b24e0ea3188710628c5a8da26620ca9098a7246c9294d0d61dc5186311623c468478c24342a84113111e1ac86a526189c8478af2b662c8e92727e574958a9ace0d65e4852364cc3491714685842c751b427cc084916459497a3e4c40c24d9522d481))))
(br 136
(k 7 25 0x288a63588b12612714d24cb52ea5044585d15e1264687b13d42c2151d26c1ccb10a923654c5791e1260e65aa6616a3183597623e2241f9872625d43385511e25c588ee11219c9b87b0e227c254a920c57427c9508f1d44d84a9620ba858418bb47424ca9933292254308430f65e45d89f234bf02964d84d84d1762a44690aa8a3e46c9886711e2bcc309b08f936618af28c49c4d8a938c28cdd)
(br 110
(k 3 3 0x7b4941d4a3)
(br 141
(k 7 31 0x8b07126e26e5482306e5ecd991f13e49443a66122b8852aa215258854af2126218e308f1528985f2fc418972d624e4484886f06722c4488125225c1ecbb10625a4a49993121a5ac9388d292588899524a89285fa62434318892928b82145349d94a23423cb11c611e8990d2fc4196b14945c294bd12e2a4448c214a0ba5883508e4f48693111f1ec3188d0a5184338af30c38c5288715e27c858a92924a4589310714acb50bb137254a3)
(k 8 27 0x1860bd26c9c91908b936448b10588fe0a22948510d184368989861864d8899122663a8a88b1234244bd0bd1ec4b84d9462822fc9995e47a5e057a262344a8831622fc98a5e1eca59332b61fcafaae49c718bb13e2d414d17e15f1c52d26e49c1c43d5041745909a4284dada22646889a524ccae85fa922f459c2f46128c0499415ed2f28e2bd1330e4cc9f8bb2ba2f45193746423e428bf1464a4998f610a71851a62928215250930852329293647c9993f0f649d2b02fd3328e5743791f23c3d9271c630c5a95211609b1132fc9985922e0ba4b541214a489c9464a45e9314950b)))))
(br 110
(k 5 18 0x2fd111962d4a3888a722824d93b0ea4743e9592b626694899a262f461925)
(br 98
(br 88
(br 136
(k 4 10 0x2345686110a15a488488d213e9e8998c624e948a9)
(br 140
(k 7 18 0x3e8b89412445ecae8306a0af68982a93b2b64bd2725a2fec399b31a2828595a25e15a53446922aa889a3625e2361841954d08920c4992d5744bd73276a384bca685d5744bd0d24229a4bc56896a260f449d0d5c4574a6b2a2348d90a23654844c9793f0e65dd672e65d49895b26e58422d2721647d3315d14d2dcc381d2e20cca893b1964a52b)
(k 8 33 0x2369388304f8b744ccd98b2ee67cb999529646ca9959094ae29d98d28e1275457f55c5bc4f8850cb4ccb896a2825bc99ac216150499a7e0931bc54826e2d4868734a54127c4ba16236af894844a26124298a90c231e8d9511064782dc7f61c21665ad60b8a2659c8697527e4b4244b526252c54a5246cb58a5a6697856820cad5045a91b2fc16a8d845ae28f8aa8a0a921f4448a957444ca997515a23c8f94b27e5ac998c38e649ca88834ac1129d8ab17e2b28d897126214a69331552629392b23e8b8489290fa2d42484ecab8a522c245872ea6594b17f4ac4a56117e57c9f91f11f1734dd2f0cb45d21)))
(br 91
(k 6 26 0x25c3089f12220c5c5130a623e3e87191a294a391d09b11e2444b95b25e44cc38a553422244d271bc458bd15608144d2925a09f2d448a422c25ac8f8cb14a2f4558770c6574478832a61f51b0534ac9d829a164c429519)
(br 140
(k 5 22 0x2922664c4288911f4379890ba214899a13022626588d13f4842eaac8c225ab894d2a222ca0939)
(br 84
(k 8 28 0x2fa35a3221c65d92b2725f45a4294cc9e8ca8da1174f44511f47411d4cc958a219461444bc8a3841a2e1b4958be8d89272d21b49d96d2a699aaa11d4cd79155266229394a465449caf92f27232a5588728e44caaa664ecb89c51115f44451d5ac4c44091b1f44dd2d04387b0c225c98899a225687315624c2c8569362229797d1331143284449332c3685689b4b42b47d27a15a389212d45448d9390fa0e4aa89304fa562a68f85aa6e2ce379391371c6998c89061872b54908326e8e93d4454d12905fa522aa97a662b4bd08e88e9969084bc8d97d08a32cb517aa89492624b434aba2422429997d2924c4a892d29a45ca5)
(k 8 28 0x308438448378d21341bc9d0ca1844586d08a0ad4ccb52451104586313a1fc97a22069444b52342b44895b2e210e9588325e45c810810a090627cad22e5f847d414ec47446a6223e42c7309f05a4c49788722e32c930810a696a5692d0fa1cca089f27694825e6583996a22d112b64b829249849aa622e5f8894449b09d96a1bc4687310625c4d8610fe2fc9789344c21c378459021225f92d12e24c4691e0e215aa094a05f844a3a4893d444529134845e8ab)))))
(br 90
(br 113
(k 8 29 0x1271961bc4589d0d655c8d8268468be2dc9995b07b1a43e8972ae13c5786f1962668984da765689b8af2fc32c9314a25e2dc498970ee4ec8111b27c21a47c9995b2ae22c5f93b2b4bb05f87d2be49c8f9222dc7f04d9221965ba720afa3656cb795326655d2727616ea08c312725c8992f0b72bc0d444c6726c44ccb1261965288f8ad2342dc4e55f2764091204d2ec2dcad0e656c8989713e0f65f865136122658468c211a2047d2a42b44f8568c619c9c87f0ee0812b45d952b08978cb48415a5b85693e2ed25)
(br 144
(k 7 28 0x2ae8993f3324dc5789d11613b2c25ac499372965e4c785f27e2765f9964c4978c32a6a88888f62ec9589f13f17e27e4d8af25e27e389832262a52712b57c0a993b5fc7f27e564bc86b26252c979962a49596e2049c84e8bd1628f925)
(k 8 25 0x5882a4ae84354c0a95249124cbc8810be4cc2a4b106b21626c5492a26e1c44aa62122254774442147d22656c09493b4c4b11452622baa48431560d631937266888858671cc910b11331fc24d2727613ca9a563164cc3989b2b24452f0234912c43192f2b22a5171330a94451d09124e26c4990d10e5e51309387f2c25acb494d07229288922565410b3952274528bd4e4cb03e90a26265a4a0b10ce4c48e84e91d15212e5e9220e45288d0e26586590a22257811c4ea224d88d8772ec32d252240a624e0d625e65a269489f17646c31962196888aa9364e4b700d62fc534449889b2442a45f8f62ac4f8489022342a45588711a5d8632b42369594723a4e4ad8ad2266180d24a88b136266569390a91362ac1e8630d24f43687311a4489d1371224989c8ba13a4084f4892c42445496e04a8b111aa89762041e89313a4e44d87730c92a2244d1f)))
(br 91
(k 1 1 0xaf)
(br 146
(k 2 3 0xc265931)
(br 156
(k 4 11 0x14656a3244cc313a23c464bf2423123796b)
(br 144
(k 5 14 0x672a499927089a4e20c8e8a325e23447517266464cb0ea24e958bb)
(br 77
(k 2 2 0x8c8a3)
(br 97
(k 5 17 0x478464b144c1551f2560f4249752d655cb088f9132048b86d2825689d)
(br 74
(k 6 19 0x8989708b2664892b1021f422c5f4641fc8901fc8b4648305f05525d2908b124b582aa2e2323888d0511843989d)
(k 8 33 0x26611b224cb1761d44e9711275441488d0bb5742886108ca361bc9f97530e55caf95122e1649594125219c858659521fc5d8af0c220c1f4891270350aa8ba17e8d90d32c8f9cd3662bc3e9711764ad192be4c45745751313154434929045a326584186717ea0897a3e568478920cb1fd751412664dc3395f0bf2b55705545c2525fa1625246410952488548590c6224418610924688c92e2661965f93a5881194bc2a46f11e1cc4cd2932c4b9622ec4e865a162bc4bd1f28c46458823ca90e62748e97e0b12b42e9412448107305f4641f4cb1ec2a249c959962568595f15eb58072ae9471764ac4b96232cbc9330a0a4e4741c8872f21fc24e42c97851a7e1ccb10fe1168d81548b32c1646b0b12bcbc87b46449c8593b2ec912d60b132d1714a03d4cc7508c88b28e47c5d922474958a52f25ad510da1462a48c8e22354d))))))))))))
(br 141
(br 90
(br 113
(k 8 22 0xaf4c4ad0970fe65865a5a2f29784f87e47c9d82fe488be428a114d0ee16e318612a22fc5283795e2744984f95225e4749c8fe49427d330911165685491a13e9d8ab92e89857c791220a2bf8f62764dc8982f9452dc65859c7f5242850d08127232cc513f18a1fc3c83f9962dc44ca91674dca2aa21422e4658c54842052504895a15a5485696e2bc3154b19624c4b87710d2856d41447c47cb8a8e1429c96514757c9f889a5e5145353125a2e49492526e4ed27)
(br 136
(br 110
(k 4 6 0x1222242b4a117e10a498cb)
(br 137
(k 6 17 0x628c28950ad54c2747f15e15a4e52927a4745a4c922410e1a4911dc214972ee12e6581b4a11721a43c8811922445889327c5f92f)
(br 73
(k 6 23 0xa68d62247b19625213e8f92b2ce1dc3f86727a58c618870bf2bc4e8cb2e4315310892a41dc430910d619497162324368a1)
(k 8 29 0x958be42c5488b15607b254092bf94d322434508bc85685597f255431623142456b49c49d9f3168f8b397224e858a60a6a48388b38bb35e2c49785da3e184ae88b156358a933e2185091f11c1724ccaa91d27267c870458bb17c286534c59672e62891f16726612a5c8790924390511f2044584b1ec5315e2744ccb12fc19214d1f0a693f14227ed998b21c6550b26208c378370b4a3e93a865dc958b39332eeb9854a2e2bd370af8bf0de19c3f99f10c5894b12a214938ab02e5431ec224871562c45325e3b8b7059c224c90c20ec4590e4c40715fca987711612a548be234989762c45085d96e2751f30c30c1aca4a664b817699abe0ad30cb997f07b05d0488be2044690b0a9314c581d2a21dcad13a4385d9862c468cb7156a18558da2e6988c90ce8f94915e25c631430b94cd630ad0ab3144e88b2a614c3148707f4f43784b89990e858488892c45c92f05f2fccb))))
(k 8 27 0x13f0ac91d25224c6295f5a49788120a4fd211961126e88d0cb2f48b86ea1608544c3baee04cccb4a4a94c419685913242a485fa9a2521124294d25e5249690b1762fc52850a1a09317e55c9f96527a4ccaa92529622ccb14a2ac4b85f15e47c4f92f27698885a2e58814c6e92729a25c318c311224c958bd4a4485051ec1c42565291f2d2234ae92f12a2729f9711291275a469139205511294141ed610be13920a3d8a88634fc8f9221054e45285f10220a54442d294fcb0a921962b48986318a5a4a392f13a644578a8a3a4150d07f28426620aa3abe5b4a99432764f4b28cb10214a8e849a2618c47d3f18a4bc94a4229a8b850893374b909715a294a490d17642cc9)))
(br 97
(br 110
(k 5 22 0x234499611022942997222c3f9192961f4988bd12a25c579330be28c1722353910a50945)
(br 59
(k 5 17 0x514e4828752b4968a12e51f252204718930464a54b4b107f0bb94a478e31461ec8892f4844b931)
(k 8 37 0xe30468bd90a0e2509524bc71a2212a9881ec4aa2244d192be25c38cb70fa2265290d15e28c24c8f04297214a898af12a28d2d05f1c623c578a11463c85491311a1526490d2b408d00e443a3e2f8530da19c8995a1bc2347f25e474428752a4308719025a4b91461f4af8718b723c324a515e25c38ca10a54349891228a0a125c5485492a14c338a29722b4388a33241132152d294226718f24c4b290d11258810a6493f15e4cc56a228b8548b92f405123c5d93b23a1334e4a292d27a20ca4a265c91115e4bc8b89503fa3e4f49994715a4741192512a59c5287d4fc94871962204508972744345e91d252204589570f22bc978a922209aa221ec2890617c3a8af1462953f038d1f2e4498a125617c57a2645c3e93112e9085c8a108d2944584193a44420c950fa28c38cad08f9722944688b14624c792a214a898af0485332a238c5694a5348f0da25d05)))
(br 146
(k 8 34 0x17108599513cb893b2943292b0791ec5c5293226044688e852489324c39ba15a6a823cb92f45589986aa168c8b391f085146648dd26e4a5610a120447c6e86e91228c3da4209da660c2858a32263742951f0a54649e96508a1bc94972355051691541293745e88594a2548e89c8dd25282885ac2284b90fa3549d0a121644c970dd09742d4512106e8bf0f6908509472a647d392e44494509350c648cb4fc3254d0908971924a4a294d44c514852c442c32417285a9a2ac792e2204908859ba4ec2950513a9684e93f29a10a5288ca5a24c828d51b40ad42d39176354ac8950aa2aca697126a4ec8e89f0c220c658892529885744149d28a5c94314a5f45854d23a23c3e8ad1194b4b686d2621e449d3938c27517)
(br 139
(k 8 23 0xa8a86988988949311765f82d24485a55f5349f8974a418cc91762c621a8608523c9308732c4dd2d42c1922e48f10a5fc5487b07611c218571265cc5d92f27e5186593a1629592113719682829a5949ea62868a12d21ec4493f13a2a4909060ad1ec60c15ac1a525dccba8618a44975062aa258d37056952988588ad112b485fc7f0b28a91426297e5d858aba1763c847946062a8a4786492e4bc5793f2d2574498bb4cc4cc554a932c5345493d1562bc3d8aea624bd2b0bf25e23c9d09f90665c5d87f1310f65f8bb87f25c32ca315e25eb18a8a561922be95a666a817d3f25e5c45f8af26658c47a42091106a894527e07f09e419764842ec4ccad2e623c508b12fc4fcc50890be658378bf14632c9d2e511)
(br 153
(br 48
(br 144
(k 6 22 0x5245c98a4f4af86294a17214252a262769f85d91a2265f8a18a11a420a5c97d27a2348895f32c9783145d4645d47d08f28c23e8996226e2fcd50c532244c9707b2f4988dd)
(k 8 32 0x28a1465c88b2921d4388bb222718cb1262fc4a90b14d17c192369aa2162e47b0c91225684649141446416242889a9aa298a2561ec7907b2f49e85c93a1922b4578bd14d2d21e4b927a448216648951961d49120a1e45e94d2940af5451137425ea49132523246e8bd25c0649228895d54444ce330e4f49ba3a2324749485c8719925448ca262322bd050b920444c649192ee18caf88d0ca2449493d584324d50529724e82f8449221125789d19615a6a92f44457c970a115f50c4451f3744a4315131ba5ea720c52922fc43a2232c958952a22bc9d91d2523745ea620338710f24f87f0fa2c42b89511a1bc4492f04b23c4b85190535411244d8f0f2254978a623a9f8bd32c1b48c8972164fc989111624984a95e1728f8dd051324162628a117a1f4499490e22b45c8a318f25c9793f1ba31857c530de17c5e88715e3748f8659729582f82997238c7b0e32ec15e1924388f11a3747b1960ec219132fca9))
(br 62
(k 7 24 0x13512d3251917a5349e91d1494a44a8cb12e4ec252718932c22bc5f8a529247444862a3247c4a52d17a1dc9ea2608f514aa93d252524ab93f0af2fc2c4cb2a65348e92b23e4ed310588bd13e47d1348425a13e9085d1566294d1262150512126210a8c9aa15238c4a8cb1624e858d0b2ec47cdd)
(br 41
(k 8 31 0x49817a29424c711e4b91aa2053905f8f26285c8aa4fc9894505615d15a5456920a0aaa725c92f26e50c8f8a51aa2b54d27e4c45e856871374910ad122718528e34b4111244244dd1469c86ea8a38c96992226222489621213142e4911625149f8af1922c24e4bd25a8c827caf1965f4b68811422c42e4ad1393149e858a8a0b94455d09f17c4e5190af21c2bc4f95f4841b44492147c2e47b15626e5f84391f16232d3f0489265288994d4b42fc529aa12617257a0a23e2fc649ba428bb8930a191f2a22548944c3488136611e988b106d32457c479c60ad38c369460b91aa325111ec2bebb889ace55c9b86f1462544995532c1b52f14d11e32caf9312941c6628ab1463549e865a5647444d1f126828658e34fc08e448d52bc23e4487b2622bc5893f2f4052b8e44c873146493115e5f95211921cb9842b1a4e44f9432ae23ca38b119213f59c5749c9af05e224278cb15217c9fa6ebba160e317cbb)
(k 8 22 0x15e3243dad22ce4dcc791938c5349312955c1729783595e588bb065a229f84aa622225f8b18b915e4fd0b04e91e4fc5f8bb1625482251327e12644cbf2566a89f8b197e0f67188f41438c9592f25c464588a32622ec6497a2261dc24cbf3740bf0bf44cc512626e85a724fc3242fd1157442cbb0ee0ad44d1f0ad32c314e302ec912daa293d2c442c5f94d196214325134b44a47193a0ab222c787b25e2bc5f93f1c6908204c514a13917e47c9f98a508cb10a8280bf2455d42c42d39242272898cb2f459c17d3f25c4443251f3748b))))
(br 92
(k 1 0 0x0)
(br 148
(k 1 0 0x0)
(br 110
(k 4 13 0x324116489352622fc28c9d25a5143f9431262a51f)
(br 174
(k 8 29 0x2b4428968a908f25ebf87b05f42c4089714d1022c4a515e2dc558ad46442c470b12245185497a17a4a8969960a938cb088144c4c53d0e317e28c498bb2621c6588a5484324a110b10a2bc9794d27e38d1d062a4238d050969222849e87f43424258885a626a86286aa262b49d0a50bf0c947c8e8569c62950d26a54c2ec71a2223e8583b9260b14fc4b8a50c938c9b90d2145b88f8e328c29285937173434a393d18a6a86a89d962908444b132c4dc9d04e489314314a511e5c49d92f0da25c4a87195a5144e8bf0e3534968588d52445786296e44513062a424f49688521628c5b8af12a1e505062a262c4858a31764f44e8cb2f48b)
(k 7 20 0xbf0913146499728e17154cb98870ee59c9d9761921dc8893d25e51cb11534b44ec8f0488ab44423c96aa64ed1f0b158c25c6a84b9928989f93a0c544c9787b17e4444b8a8a629082225fa7e25d050bf2265e86494617e27c3793123e4fc9797111a17c908af1224b4e3))))))))))
(br 147
(br 136
(br 110
(k 5 11 0x4388f90b2b4928958a19425a85a9562bc23e998832fe5f85a93623e948cb)
(br 90
(br 73
(k 7 25 0x7b053c5513c3f86f2445f84893e1748f8a88a91964753705544c4a84345491d25e2357527210d12aa688d23a1dd5105e0f4b909121427c6d14d0ee5d8144552ba25c3b99223e0ae1ec379294fc3c8bf0bf2ec2ec5d1241921747b05650c9790d2261b44a8a6a52578448c917642cb48810d625c98a4a1964e83d916176588a1)
(br 137
(k 7 23 0x55a1a34922256a682c6145690ad534912561345520a1743148d05f27c408908349122544094207f1546d272051224790ad1225c88685b897534b114d12e458358979125785081a4910ba27c58ad21b45f8b90e24e8b78b12162a4c9)
(br 153
(k 7 23 0x1ec448b11562141eca497655d4d1315f4534cb19229a32d1d5d40e24dd4d19629a3d8c92c2524bb91754447c3c91a12b17947c82aa23146594926245cb795a1371ec8e9ab2fc97852d4d29ea18458cb58c0664893a2165784f87314f32c97)
(k 8 30 0x8e806b5345b93918a8fa863f90d2de2e45329e4dc1ad0b10b1dc54cb106d14319220445a3e2345c8c522442c8f8b12fc42d6307314d244cb14315223e1523d8ab224458791723245795a2964ac4ad0b15e4157709f814d2445154412a568892a4928c9312154b28f657c1acab04a8ee3685fb560da17e2faea414398a60a6858134890da459632ec11a9f885ac61ec22cad2862bc86a6229e03c8f664ca58570aa554578892b41954fc5f87715626ca995a8f8a79961cc2b53114cbd90d21629ab19174a44e805f4a296513aa5971244ad09f976204278a12e4329410bfa7e2dd830da2ac3249b47cbb86f25e2bc98a861765f87f1432c439821c3f91d224cb2163181a43f25632c97))))
(br 106
(k 7 27 0xc50c502449d5a55128a26c14d3f0894a4ad10a1fc4992116e2bc1fcbf19d4c44c41051843c9172aa5d44683093ab49770fe4bc9f9961bca90a95741432244e49997e58c498a3152488772de2c6948972ec2ecc90970bea622dca88a91969ba162c62a42dd752ba8985b86292e28c578bf2aa24c9f84ad512924cc25c6b2ec98a820c28f89084b93f2b42684490a2748f90d26244c549621122c525)
(br 100
(k 7 19 0x4884d93e1bc574b908515d4fca10508952ec4f89b14d2e41a8aa1c64b84886d2bc254b10bf4340aa9f94d2d2468a68998da28ca908b17e38c2987b4c415222ce313342c5797915f5045548593323e4bca091912a428b12b49285089f9461724cc6d0f21164d9551620da1ec8d14362444c4d92e0da9885895e15e868988bb2ea9c828d332a44e44b95aa28a18bb0852245f93114626d17)
(br 92
(k 8 23 0x29a4e4238c51ec408b1242514508a081f88d2ec4f84898a2bc4fcb106d4e4858718761414fcbf0951441b479126282314718a32663d862a0a29a5144a87f21644c4997514d314bc95521a485291bc1ec1ec628de47ca90214359415145097624c9589f23a2bd251712ba544859770ee2c41f93320a4949493a07195a2544f88d544948a90bc94329e4896f25e23454a6627e4e8aea4a1522c4a089d25257c99a424348f9121ad50ca591311257cb798b13632c2f9792aa2845194f18a0419762f24e88150c519552c60d6ae98b1965bd3f1832425bc579332265144e8bf2c517)
(br 139
(k 6 23 0xb2b06a8921296584358cb3761065f9af2c69f9a317f534cb98b15132622ca49632425d54f0a19832d65e4659492aaa889d24253d130bea8ab7890a660551fccfa561432a531)
(k 8 30 0x9d0a2122448274870ba0512447b29a4143987f05b906274a10ea2344f89309d27e4b85b9023781bc9d2141bc1432b44f89b23e489531969f8a62720f63797e06f2744385d19626c5683790a1885345688525e4a4408971bc448aa29a5893113f08c89fa522743a92227e588e32723790b51454447539105089272a79452162146f162b584e82dc9fa9e4143f8872f21ec4996b13e29e21c4b8730fe414bb16237a422ac5a45a5652420f6a89750e627ea989d26e52c8989725e548508b10cb15125c4f95a4bc5f8ab08915a2044b86f25e2fc534e32a438c4b87190e2fc559292742a42aa629983689c834a622c4251c62de6587b11a0ee4b843a4224c4d836956087284558912741ec988831c644c4989b1562c49089d2fc8b)))))))
(br 106
(k 8 23 0x2a215e4cc45d134a44152b2a45146f0bd0c52a52111947c4847d11357444c8b1762a24c48f95d25e50c9e94f11f2325149f95225c9096221622658a5a1312c49d93d2b642c8b91f29a2142c5192522243d86d4341211124fcc553c465331ba0ad11d242658dd4cc9893f136548a38a94f444d1f15e42c968bb4e44cc44d0d0a94148f8dd0fa2c45d890a2e196858859124b56b1050f227247ca494544c96a4a0998ea14a5897e2528985f90a2663f88909f0bf2c4bb1134ac4c51909995d0fe55c9786125265cc597f286464bf22e53d511522fe28c3992b2264743f87d23250c499362a28f92532425c6e87b14a28c498bb9212ba898898da45c9893d25a2ec58a821ba2a4a4890a2e42c5f8a31222c49d)
(br 101
(k 8 26 0x6280951fd311124d42f89f2c50b29e28ca183142c5290da5256917e4bca6a2611314a4849127e28c82a2e09f2c445d131d4418948c547411320a628ab27e18c4d91710e948831465682d445c99a169496b2ba2d24fc8ba425e82c48b98a4fd190bd0498f2294b54344a44a45a8a55343d95b23a4b4ae85f13314a829190a6a2617c5290545c22645ca54845348b8a54342f48e9351b414a5aa7e5c858921090a0a4bc3e8ad294225170794644e54d28a16a2e4910c522e164419432323d858852a0abb89c9432325149087d16a5e8a8862232368a4a7e25c2d53108b9724c52d5044e44e4ad8c22f22992d23a25ca69172324fc3e9311052d52504347f2323149129e29e2f93b10a1d4418a324a45ca289d27e27c44d2122c2d4dd)
(br 86
(br 113
(k 7 24 0x2262bc9f89b1431e4a096a21c11325e62a7245850931282228628a62728e97915b22652ca189d26e5049d84d24413a45a3e10e9983189c98a408545393245481ec5f0764a4408711064dc999411524d4628fa1922452d24a23e5c8b1)
(br 78
(k 5 16 0x1a53916e4ccb922e4bc92892a0a2526e835a263142fc8116215250897)
(k 8 31 0x12f64cb126a435132f229a4c49ba8a4acaf8bf13647c548af23a4fc2a4aba162261768ca72122b4854a0a216ae9251432d49680bf50d5128a8b87b16e4ec2b6a88ab0ee2044d87b4bc12e5890a2a444c514968979522ecaf8bf2968b9952d20892c48b0f694845c910a14a4a392f4c429a94aa626e0a654a725e44ad6b0a512d53c9c93517ea093f10d47c2151d02a6a09421ed1922e8289794d1f444c5494122e5249a94d0912c43d93123e4743ba6612911258a1608144cb53142f24cd0b24a2168b98b2865a422453d392d65750d13323429a56c892664b51f1395842248115b5dc5a5191294141ec4348b93b2a647c929064cc518a896950cbb03ca164b4c592f2aa50c8b90d294112869622164e45a9194fcb91293742aa28c3d827c532562bc3c87b1460ec409124b41e53128250d390fa2165a89490b4345f842906272a285aa5e25a8b9190a50951025745190a4349f9622a4c9)))
(br 91
(k 8 39 0xea4149089d2ae2ae0ba38c8520a1349e88d105274c50315055049888111a4f47183784a9c84298547c30a5c94a1051bcbd14147430a5ca1623e4bc4dd0b2b6b789cb3605ca2627c5892b29aa093f2625ac5d91d50c2e482a5a11317a309490de25ca68a323a42c9f92d23228e7185312a4c45da4a17a42c7d07d2a40bd1194a48287b13e4d46f14625456cb929aa78a50c52c42865c95e18a96a1a0af14b2f647cd58530fe1bc3d8732421749b8a6ae22749124a7188f94a2f4468710bd204245550374b49e92b18a2265888993e14d4c50b0b12564b4988489c6b18a68b10aa274969762624a831a3a4fc27e509522268296a2322545285124a25c8b)
(k 7 29 0x15e26e82a7217142c4ac508c929e1468f88b10544c3252d0a16149f8972869c82949f972908950b538ca488285c9c68c851a2e1c62fc5093f07190a8c842a425893149445c3e885116868369052f4504519471122d4aa9312524749089121a2f52f08c94642cdd04ac44d3907a50c378510da10a4489f27e9294922e4a4b925e22e8689514222c4b8979ba1f45a93a25e548c5))))))
(br 110
(k 1 0 0x0)
(br 152
(k 5 23 0x9da3e26647c9e95d186464b08b72a45295329628c5a87924a4e4a18891624ac9790d)
(br 75
(k 7 34 0x2862f86b0b51451ad9330a1064f8629c61f46188b24a5b85a99626c5586294a19638ca905b9c62825891e16e314bd22e8998f1391c6b794b02944f95221ccb31e9982c5134643d95f27e28c6a89e85b82eea79625d44389d0912d41d4a90a95c4a28ab31453c4ea5208d314cb0b138d130bb3543c93f095a264d89fabe196a5a222fe97905)
(br 187
(k 7 27 0xae8508fa5289c8de04ecc52b22043c89b13a21cd52948b1932ae5855101e4873144ea6608b314930b14444cca908716e2a43e9c60e32dcc305297255c295472a22a23555d1569284489d9572dc4389994a5a86291d10624c5a8b92a2495170b72f5131761ec50c5489d17a2bc508a51625bc9d9334fc224a3)
(br 94
(k 4 14 0x1528b92523223c3a9391764aca192f16232c2dd0d)
(br 137
(k 8 29 0xc65acb10b4962888870c55d432c8e88d2a4126b48fa2d25089b0488b932d410244cb5a48b13347c8b88e986061314bf08b162558b595e1632e4b493a07d5a44cc55a22288a082e4baad2ab8448fa2d25051116930c458a923e5b8468b70c22e48f8af0855d5430b70a90c32144a51110e23a55894b0a256389171115bc2c9120de4ec8b9850e24ad6b17e47ca181a56929e5bc2e96b23e2fd4713e5a8b19572da23c65ac22861632844d8af2ba8885084f875122184c52c427a1d56911a2bc9695245cb08be13a2d22c661c578751560ea6288b2dc890b49122e5330a12222882e44e88d5a4cb2329c8588b491f25a5c85ca8e2ac8b8a149418a4943f89296e266298999865c8619520c35c5370b95bc2fcb50c52ac2151709f2725b43ea3218a4885c9422665bcaa89128e8f94a0c508b0793144aca123ab49491874e53b045a3a438811360c25482192628e8c824442942558b4a2e47cd5)
(k 8 32 0x5f42ec4d89493d06b2ec2fa86252b19334fc4796d2ba2668293b0a12e21722fc5589f96e684be9251221e409d4fc8507f2ecc32da5751113f16e3145895227ec285896d0a9415690888c51762a250c1acbb2964cca08bf1ec929470634e49da7e5b4ae96a2862a4510429725284454b1864789c8a93542e52d0fa4bc3540e26ab0e8684fd1121a5185d93926e50c548b10fa4ec518a521ab7850c5f8c514a9f8d52d25fc41925061a865d96f2664ec9788f1628b830c958bb21a8880a32e51130c28881274b48b71160690ea135111724893b09145c275330b524a4985c90d27c3e81225a885444a1088ade52c9f87d24a28c8bb0a16a5585091e27a45cae88f0f25a4b11171064e46296d2ba23ca393b2522c4c287d2a45c52f0b52948947c16e18aa08c322e8f85ca0a58c6592546432d1d))))))))))
(br 71
(k 1 0 0x0)
(br 167
(k 1 0 0x0)
(br 138
(br 93
(br 110
(k 1 0 0x0)
(br 118
(br 148
(k 6 20 0xa915511b0a20fa30d7b1554e4b09332a4bc82f92207d16e1d4a935c2326b83d2f6028b30911748695a0e2928618bf1665848da0e50498921)
(k 8 32 0x2dc8d91702b8a717e548e30e62742b57903ca6e4a8568ee152418548a31f42aa8d8b1a4e42c8386d092574ac8e309312e9593f12b29c518830e6254990d62cc90a2212a5c4ae81d1865149c9491ae29c3b8b34c45540a22d4b08951c61cc1aa221643c8d7156549212ce4b49986b21a4c47128e09946c5582450b15d190aa8510e6888b321a1948c8418e308335c398ab0fa104599672922f68c95225683838b020b5444790aaa36b092d266a685b87195aa08464ad2942544b87114610c3795924e504a68ab07d244bd1114941ae0b2568958b51e441a222444dc85111264548535371568c855a8e16a2550b06910a53485ac22629984451b0ad4dd170310f228c8b94929a328c997e08524a0d293a221ae549472165049992b2b2195450bf26e8684fca392a2fc548ab2e652c518c32b64ad070b19ae4cd2116610645c8392b26651c8596721a46c4a8d7274b1))
(br 100
(br 131
(k 8 22 0x990e61ac3b94114a2c429c2f52920c4f8b492614c2fd2513728c28c469512244fcb30b993f4dc2990b2b62cc448a312929c5894b2d40a217c588a70ee1662ceb188e244358834a4146238971221ac504b362c2fca9222234574a092b24a15c3f99327e9894b2540d22fc1cc9f0933142d5172ae1ac4b8529a320c20c894c42d449821a2e48854a920931069896217e27c9f94924a5fc5ea520d62a46314b27e14ca70104951229889f1620fea89468d82a44a5313148886311a252538a31626181714c55f2a2614b38c54ec1d8b11268f8628398a51221dcbb88911a4f8630c513e498529062fc5982fd631062cca70a398a29cb595d22e4ec5fada0a73151f08f922bd85f96230d0d)
(br 134
(k 7 25 0x15ec88b314e28c9d85382569ca3649c4e4bf18a4c86714628e29c598b52a648c62a3e132aeae230c2fd170994a42b249c2fd530ce0fe6287b2724ed1b0bf27c5651915955c388b50ee30c46d2b2b64a4a38b32d69888f93b18627cbb8af26e4a48c9632aea08b1)
(br 136
(k 8 28 0x11708b94e4942c9330fe1dc4ccbf15c448950c55e415d2726224e598aaa7a5742fd1d09e8af15c5196d2ba264af8b342c2146285993e24c8b8599252524cc504c52625f8469371263d82e8952644ac6b07b13f2cc9486b126254a893729657d731463991f0a708d08d47c3a859051314359230c525c498920d63144a87b2443383586f13224e2f8c518624cb50a727c13e4a90a01bc990e2468510f217c4986708a1644b8850da254490ba4184189194e19c570831cc2569f92747425cb108d2bc4c45789b94e0b29985d2f2173535490be11a4a84cd732e29e83d91f29a54435aba0c54fd1d2fc0a921c938670f68f89f28c1cc418a726642c4889998a22c8946c13eab95f14625c41845a4a24a598bf185504378c315529ce3)
(br 88
(k 5 13 0x46c46c954642c95509247c329571a927a2e93129212d21529)
(br 89
(k 5 13 0x28a1229584a4a99229192523e5442b98b2fa38c8b927)
(br 95
(k 7 20 0x18109891a21492829d7926223292ae21444c4c51314f44cd1d46c1ec9282e93312214c4e57725a4c98b42c1224c49c98b3228d86312648c9b83da4a4747184b47c2349898727647c549452c638c48aa2092b068d8912c648c7193349c2a22649685d28e8d87323a122a69231c6ae869c5c5232f64ca2e06526541)
(k 8 35 0x13238c38c998c347c4a53122e0a92644b9064a86f46c20c2a49c85d2ae534b882f8e21944688f93e59c992b60a27198a09511f24e27c9987138c469552fe4f44ca361ccb695b11b4dc2648b906322ab88db024a452845d1b1063590a1c64dca30ee0e35c45a92908d4c52508f9c64cc8b90b25223e9b89118aa08af13709493b5fc4180f26e32a2888595e262aa89fb5e0f6218a5abe0e21689f8462523594707f3144f828c2f4a91c46195d18a66c28a3e8d89d9314940f647d1b604c292d09985192b4fd1b15c144968ba0ae34638a2e23e555231290ec0352a48b92d46c910b88248da47ca494d28e1e44882349129a2f4969172a49184898a22e95898a528d80e28d8af2c64ac918c324a5e57126226e859290ba144c28bd25a9c932252a084f42ea364a4235392821228c82e8da11ab6846ca32d41468da9a0994c4bd09931446c570a3545450a338ca7)))))))
(br 98
(br 84
(k 8 26 0xa6a524e49b90709ca3e41cbd46cb896d14d17a12c4d07d05a2ac98a5a27446c2622f89c8de2f52913a38c8f95a09c932aa8bd1ae4ac42893a6e0c68388ba625c41f4b523e5ac711290a8a362d4b58e25149988da3e2f4585490bd4640715f51b25a2d4c695d4c44a44ca72ac93d09909d0892f45a86d10a4653924e9084fc6947402a17c4cc8b1f43d83e8920741c8350b2154b682f8991c6568930b31324e85a9220fa2b42107d1141f4718d70de2cc1d9332c217c5388304221c4989110a6449e91d5344486d07115a47420c8b933274274372be15a1c4b517e15a2249105304d2d49f07b0572a24389f29c2b4718ab0712749905711238c4989120e264451444f4498ad02a1cc48849a3a0e4558568e322e1bc9e91222c38c990fa2560fa1cd5517e6440e8211122d4a896d27e4757d0a51102f4912649090722e474a5)
(br 140
(k 6 25 0x9c89c89117a1e57f05a46c3e92d2d20d429ab891a246434ad256236c08489394c49911b4cc122534b88e3166604a09324cd2705fd3915aa68312fa1149487d1540624b428959264948d21b410aa093122490951)
(k 8 27 0x14d13217e0e29c95713948c9e95b5042246188b1328d89391f4cc2d63890a16a1e44ca5612355d210910912520fa3987f08a25c1d9450925b42a82d0ce1c4268a24f42e80d620c512446193a122598c895516a42813a5b8a24e4a705391b2f254c4f89713a4e4438ad2fa2f25b92230c8d08b2ac1441751f5552ac4f9ad2665b49c898b3218646c8d08d2cc38d8508f8bf2acad0ab29c0a4aa94522e4f4174495241864696d0fa38d210551212c6558aa9c64e5411410512ac4d10717e23e0fa538bf16641d9314138c1c471a7a0b20557d07310722c8f8c314e468358449c641cb700aaaa524492742926147d11b29c450ab1165fc398b303141cc283988a26e27c4585f5248d85697e5a84e827549234a684e85f1663985396e2d45f40928211a9083988a614569224c84888d1b511)))
(br 82
(k 6 22 0x2cc928429622dc8588691f26e49445d1b0b54e4488931662fc4290b15e6b8908f620ca68a72322544949c8b312e224434a716e41c38cbf2640ecad)
(br 94
(k 8 24 0x1330b715a28c37951106948731561069395245c8f82768c8d711915e5695f16120c4fd37099a762ad1f2a44ec9995f2ba25c8592327e634a28a20e635a362f655c8fa420be11290a0e14ea08574459ae4cc868ab0de1528f8a312e2bca091713a1ac910ee10d4e4b30734941ac15a8d8b52924a4928ee2644b9570571bc4e80e64c89711a928570aa274b309d41c13292a422a45796207129c2a5310e6494a092121a2c43b8ab1fc0552642643b46ca0857156132248a6aa224aab82aa0e116488a313a2dc95)
(br 136
(br 88
(k 6 16 0x1290d22644685b8992ba244349292240694fc9287912a398971560a32ac4492326e2dd1f04a8fe2b84aa526b86f07d27c46c27c938e615c5497e12e1f49d)
(br 84
(k 7 20 0x41c44a6e4ac17e3d86d07e61c3f85f254ad86b8d21070be4a9561565b8268ab0d238847c9b97ea98939172a25685cd3f29c47c5f9660da4c84588582fabe1468f87f29c1b4a692a0b89ae8f93f12257c8d0a70be0ec8912610a1c4b095d08d254731314744f8534468e65749387d22e2e68e84f88d48cbf0a717e1f44589323e45cad0d72ac2fc9946c49c5f87d26216eaf89313f2cc29c7f0e62ac4f84513222529)
(k 8 23 0x56c27d2b0be9385f8490e638838a362a2b9846a0e16613239a1609f132235554dc17e1249916698849d2b26e41c4f90b17e234244792542169488d1f415c5f89d29c29c2484c92a5b81756116e5dc4286f35c1c44f91709e234539560be2b4598958de29c6b83e9561144691212241c5f89994e35c7f16916e2d24fcbd85d27a0955a48d31a5544889d05f10e568bf26e4c844aa209926e4fd7127a615a915f30e30d590a89229084a8b7186cc85c4951223f8468991ae474cc8ad2b2224790914e51f)))
(br 88
(k 7 20 0x17c2594b1fc3b83b93e54c9992324e25c1c4859273164dc8688d82fa524c84f89315210d072fc214d70c320e20eb189f0d748cb70a90839865644c8632dc8bab61ae1fc9384a4a692a8d92304a8be9288da7e13c37a5624a20e46c4ca1a1f48912928c25a45c999272549e87d1462fd1f0d70a92dc1e48513222521)
(k 8 43 0x1fc14e4fc4aa3629a868bf10d18c5584693212a2b46b16648828827e8d95d144b715630c4693b132448af90d5ac0fe48a7223ab08538134a8aaa7189312a54c2c9272921f44c91d2a49e835c5fa36a386ba664dc152aa87196e35c5c50d26e1f42e96129a918a313d1c62fc93a4217e9282ac92a4ea0824e3d88d2fe0fcae8c32e64e54d2a62ac3793327627c3389d0ba2fc348428f2604b094115326492814b30e4b42e8be0de4886d2c22645111a1054d2664ec5f9252b4244b314616e5749e955122434a29532c22fcaf9510fa35d210a948ca391d2b64dc53a3e13f46d170145512c24741887d16628c48a5283834a1616e41c8e88d13e4e48f8bf4c40518ab4a47d12a348152da1142892d13e1b49c8bf11247c9e96515a53471)))))))))
(br 104
(br 101
(br 100
(k 7 21 0x2945442c91229c4985888e2a646c7f07f0ec998b78c613b46d7909504726c5546d06d1645895203fa524acae989126aa94127a5249291128a4dd2707f11b49c4bca9266224a288da7227e92911252988548950b20d4651392824c43fa1a252224b30a304a9268d84d97a0de8b93307f49c598a724a8582a638aa21fc4386528a434b687327e4cc6b)
(br 142
(k 8 24 0x11b4a41c47f12704e9670d2948fe0a346c7d1291acbd090a5e144891492945553f0948924fc998894c4598a09216741fca88a50a54fc544bf53417a0928db1228c9990b0fe6749f894a9abc88d94b0892945cd3f12628c998b34e429646c309131469493312949c2448733a2529886b1292cc49c491271f44a46f07f24e5582494a0e65b8a493f26646d0b0a30ab46c998bfa4e294ceaf22e81463e8d20d24995213749c9191b26611b524348b31464cd0b29a4e41a4a90511142e98316e25e4cc5b8672ad11)
(k 8 28 0xa513f0ab13a49c4d93f12924c7f04b4cc52a5612709e4cc930931fc4e4bf0952ac59851c558fe08c2188721665c3b93721a0fcbf8bd0c648c5f8958e62949c91726c2568d8de33826c25a9486b14a44cb28348fa1622a54d07b18c27449c732f49c849a1aa3854a2221c670bd1bc979160ce1fc3889c8a90e22c893222272378958d212b1fc5b9172461143892f2da2cc9989315249c96a524b83f83489b089294598dd0fa17a4a92d0f22fc7309b0b24c43593324e2cc4390b0c6254490ba07f2364c44a87d10e18c19d2716e45cbd2ac2946512724c52c8d94e0fe1164d8630ee2cc4392d0fa24c1cc2c91321a4e43e8930f25f93a2a49110b25e2f4a3)))
(br 91
(br 137
(k 7 21 0x4acc99632760fa28ea692d26e4ed1b17a13d0973143e9792c229c9c8a517a8d89b09149c5590d157162a0a5e08b1f4218472ce4749c84d98abf843425d2919c9c844af259c2ac912bc3144887f0a908b3151b2fc1524e51b47c52446c8e90d28a53492a522369d9391392bc9f)
(br 145
(k 8 26 0x19c4a40ae579121ec8e89f10a4d84f0b63144dc8889f0761ec4085f24a46c5b46b1cc11215c4a92528a46cd75a426cad86f1244dc9f9162364bc77035d2926c2049f2fc14c2f4730c65a49689f4ac13e35a7226e35c9589095e4e427d1b17e5284d96f272314b393f2364749718332e1bc56c9f25e5bc8593917a51835c892b62bc2b91d2564b45f85d1024882c47d2a446c0dc9da7e0ae4d84f25e17c868bf0279466b92b29c4e43190d25e6cc9693b29a65d1f)
(br 81
(k 7 20 0x23e3061161fc0948125e0bd5b0a90ec2249515b184d708e05b0f61dcd70de25c2308111f35c3793f32653804a408a50fe6b83b12e9c84581f15e56c9682244d64c4a8a714c47c2964491b282162a684307614c56d1f1560ae459ae25c6712721a2c44b93627229d0b11f09fa0e47c458972c44a93e10727d53)
(k 8 23 0x1621cc5fcad9071fc6283393620e9583f94e42c5149590b26e9f83392911252c13693a8e4ec9c89112d0fc2d24f89b28e12727d29033912a084da222a473049c891ccbd07323655aa6095ac62fc8f93717a44411a3652c558951362a6314910a6c184d87f26e46c358770f629c4a90721647c9f89f0c41fc4f83113c21654c2e84b2ce1ec4089f0d60d68d8e64bcad8630631fcaf0ad8a3a3e4449c82988693e8587f0ab29c2445596f2ee4445e92941c41d2f13f55cb1aa618c57813631a4e42cd706b23e62d1b0a74748b13f25242cdd9250ee17c258ab0764dcab91b0bf076b186287714e4f8a993611f27c6b2b626e57883a5e18c4309b13e0bc97))))
(br 131
(br 89
(k 3 3 0x1520e4214c5)
(br 81
(k 8 25 0x9d93729a2ac969672a611c8691f13f05735c4fd3b21a514558afade11f4fc4589354c978fe0fe4a8770a0a72224979110711124ec5050d262494a695307f2ac9b89ca5ea881c5655542249512629c0863f992a581784b53b22e22e8e8bd1fc9b81da7eb1814aaf8dd8c945c5391f1563fa3611d10e388de0e221a47c9fb0a19468c8d8474b41dc8f93a4dc4a99b1264f85e8712b619c198fa11d0438e2368fe14a3e95b28a0fe5593708729c19c890d71165895206721c4f8470e62c44e91b0298fe5e9bb3462b6b189f88762c27e9499210e8b84393129d0b)
(br 83
(k 6 16 0x4984984b33e18d315132628d88989f58c57d7b0c55bc0d289aae21c24d4b054a520fe529222a644cc909e0e231497)
(br 133
(k 5 13 0x27c2a657c9c93728e4fc2d84327d1b22658c06b46c9f10e14c93)
(br 98
(k 7 20 0x16d27c2ac2a43e92d27c731120c91c49117309a4e83988628e1a43b8891224ad632b62a61a44492b10e56ca589124c22c46c934dc5a424ca9a523249c92128256c27c8709f44427cd72961dc358891224280fc9f094a360dc4e9264bca09112b645c4394b1ec17c5cc908e24ac9d84915656c4292e17e24c1f451d570c9534a295b2a62361f4b12ba4dc9f11b5bca086f25e48513)
(k 8 28 0x810b48898ee4749f8872a62363e93e0c444c67061d5527c3b90d5b4a587907122e1dc6e85f2c652c5e87d24444c1e49f25446c4a8c935c23a2943b8e6558fe0fe1ba4f8d72c62944a85897e4584f9131ec2c44301565f49d9650f65041c8e64fd512a6144b48490f215f1ccb11221f446ca517a444710464e835d6f2242a2389171161bc1fd130ca2262f83492a2e61f8898921ec3e9110ee52c1dc4acd7096124ad857116b18850864b85881f49f1ae15c378670f252c888951161165f8871cc6485892e0d2294438c944c1b47b0d7224a90c915213e2888707f2ac93))))))
(br 81
(br 107
(k 8 25 0x22e60cd19390474558b12624ed1f52c29c4747f1615e44e84e9624a51b040a2e34647c9d92946d2f0892d24dc209492f24ec535391615ccc19630c6514abab62925e49493732613c4496b2ca57cb194115e4bcadb162cd510fa48c27e4949695d48c4b93132e624a888b843a3e494398b152c48caf09d1fc47c4e8b157c1fd6f12f58c9b09192f5ed111114cc1928d95b12a0c915c9494e2e246c892c20fa5888f93e272a28ab2a41624751b2c61a415e8d87d204036ad8572aa9782b9561632a2ad98326e5244f07f0d22ac9b892836af8a594d16226cd996112956d3f06707f4959303b0ee254a093e2768f89296648c998588589023244f89744527)
(k 8 27 0x21d1f04e8ba0b98b9a963394d47cb694526e57c9492d2164c4888974e43493623e8d89b926040a3624c4394d2721e49d91f5448594e069474a913711f26d27010e8f9369c8a708e8ce859272cc5888f81c51b0690e2504a98fe4443296d13f42ca694e4a46248888910a53494aaa11f0fe2b93613721c858654e426ca50e609ca165341ec37a365396d2bc1390d55548c26e4d91f1642e68f91b4341124da4e2f65449193f1024cc498532be46c48ca90a71368f84d95e2be329274bc12526c398632242250b0de4b4a28a92ccc90938ee0d28d9230b342c888391525cc9f))
(br 136
(br 56
(k 7 22 0xc54dc8f84ba4252ca08790b8a361cc26d1711b3144cd5f2c254c15ebe9560d212a648ba9e92707f1230c65ec5123610e548c507249c5f85491b1164f84f8950f41346f094a4a0cc458ba0f22245495610b252288fa0be1244386b89a228358950ba26c3248b08625c44962a684a87312e21c8f89395631423e558d21526489c90226c2ac9c87b10e29c6486915244a3a0fe6e84d93907b1ac474bf14e2bc929292fa1744f8938051e49d)
(k 8 30 0x8f88fa72549252560a43c97912e574369890ba0e626e254ad92503a5043c8ca1ac2485705a224a288b15e26e4d86d12e6489b91b1a458822ec48b313ebe94d24e5a40a2648895742cc6d03a1943d17d1622244985d1f453426e628a9144598890c20fa2496128a49434a52204224dd05392648c1d8439292a43e87322e2162a4bf0a74ac3b8438d60731524bc8b9633144492b0d6338538c621618caf8a735c29c4fcd725c15f18a8d9922fc3e87307a19d4b09723e1e48592326c29c3583596326c6b88593e25caf0732cc7b11d0954ac9b87723629c4585393e4e8ab))
(k 8 26 0x13eab92959ca593f0c62fc1fd1f1ae1512f4a691f06748c3e8430952fc8b88fa660fe9883f8e614e15e4b48faa21cc3e8670ee31835c7f25c1fc3b89719229c9314d12e6285395207f44c4992318a1f45486926215f1457113a4f86b9a332617c4f92b0a64942be3fae622435825a661dc53862862ace1f41c462b2a15eb487744c2bc9f98b0d635d0b15713929a6289524a225230968af28e57d63112274358772661cc8987d18c29ca94a43240fe6493e0e21142e88b126205390fa0fe5284fa160d64a4bf09218a3c85292b2521f43b91f1223144991207b35c1685d0fa1dc9b91f216318435511a41f426835c4d4e4498950d21b46e8892a42a43f92921625c498c5102244a713328a4349e86326e47c2c434a8e35c3c9395848546c1aea886912647c51d130ba48c928899022a2bc8872821ae25c8f8c50ca1dca09924852715613942c2bd292cc126b387f2ba5145286b0d225c8f864a4e35c9b))))))
(br 100
(br 141
(br 98
(k 8 28 0x13f26610e6592e1ec25c9907b2a4a98530ca2b40871fc488488c66588113f1ec5694e0fe22e1fc53885132614569530b394e45a225649495d102435230488fe4344087b67c10717c264cb25d8f0a710e9584388883fa3a5aca988120e2b43d9472c64b4938850a64a45f24c15a264888b132cc30cb38c24c65a6e44c4c45448d0a257494844926116568538f616425c850ce226618b11854446141c5312652f0ad25e2249b98d2262c4428991220fc888710d61cc29c4887325c71abe0be544d18569ae2a25251316210d2c4710b116444c9b907040a7244449aa25742c90a08616ca683daa244c5889129c2b4e327c29c3895307125a2b5310b2434ae88115d56429d2f0ce51c838e308744c204869222c51f)
(br 101
(k 8 26 0x1861460a6438a89862a2254388e62642fea8a764947f0892c40951fd5122c7184c87f24c5443f8379ae5381c4a690729224c439291fc650a70e20b222459cd714e494838fe1f829cd70711cd7b0462161c46b8650d441c2149511c42c3895a0fe8683f8570962946b8730ce2464cc971ac41c388be0890255510f47f1cc254619262942f8490a88925684a88e12a43824d511ac2b48b05493725664cd883f544710428e6634bb8b109722c438935ec116499230a88de5187f29c12688871116328468a938d3f123063146264329510e668411c691fc14c5f15a21c9292b13f24c9b9532269380be3fa6244c9b9970ca12638c3508d1ac1fc4717345c389872661514c4c30595ec1ccd705712e22c9483f2f60f45447114a194488890d61fca714b4352f)
(br 113
(k 4 13 0xb20a930c468a513e8f84695a29caa86b54420891)
(br 137
(k 5 17 0x2ce27d510d647ca705930c338950ad0ec328730ad2bc525272be43429cb1)
(br 147
(k 6 17 0x428762449786f0ae1843d88f9121125782bc8924625c2303f8732249794710a2a4378910f62988f91627c1cd2b0af42cd7)
(br 107
(k 7 24 0x10a0e22244c51f28c4cc5ed51262194949833260ed3f1511bc544ad0be31291848ca94bc11299a1605721652c5894e17c338530b2162388a50ca244dd87f0662142525191248caf03d94e28c544ad27c2142344b96f2b48387b2f663c9f92f23e35825497092216338530ba4dc9293310e22c4282d94525a1a4a30a32a44f8e60fe1624a8972f6194c3)
(k 8 27 0x24a838a322e1ecc39332220ccbd8a92463f84c92618c1cc51a160d64b88b0a910e568890372762765443f92b22e474cb90e5ec5eda331615a1fd7307f25c08d6311f18c2a53711148c5dcb1a160f68389d81bd3b15f47d732222a627eb9898a2227e8f90e054a76b9a0e2a24454d03787f0aeb984745c1fc1b91f0654eda32461161bd6313b3160feafa5e23e23eb8af627e85834a1a5185494b4a40b615245849ac64dc889972b48387f0f648c5f0712944cc9186b20e4b48692253828c28c5e5632a628ab991a15a1ec0889116295888a6608e3f86514542c42c6b15f2568692329caf11f1464cca38572ae624b793f25e25c458af0ca18c4c47f2f62c4c3)))))))
(br 113
(k 4 8 0x9717152cab81ed4d49c91840a4a28265891)
(br 134
(k 8 28 0x15312d48ca09372261268b96b32c9595f26227c5785985194d2769394727a514ae99930e2f6ac9890a31864dc59a8214b45d5f0a2a6261cae86754c49caf1311ec282169312b431493a2627646857a561461364ca46132b6a5e15e32d3904ec5ed4122c93a962e63c9a1199644489811628f844caf11615e6544b95a2945e87f2fa272519172be49cb3a160af89f12a2b4d08a74b48f92f30229657d4115f4c444946022628519265cc6195315f2161364c4b684e47f57c5684c8de5349b9462766289890b5f44bc9da520cb1cc3f14b27242cbd89229a4e45f03f946ab85193eb182c6968e613e5992f61d07)
(br 148
(br 57
(k 7 23 0x25a11213f25d0b32c096a823f9374fc5449710b2bc5193608ab68a68a224a4b43296d10a4e5710da01f1fc459132662143589924a5e49509510a42c8115f4c42542649b24c4cc42caf1465984a9310c25245255726e20459a4e2920da4a88b2aa2bc6584a8ba2cc61a220fe03e24c938670f228c8893622c9b91316654805929226a7e1c4338890f24cc45a9a4742e9310972040e2a0a5a1021749931402ea0e17c952922a54d262224b1)
(br 43
(k 7 25 0x3783f8378b128c19c8906222c1fc8526c2cc4f0d721c9586b9274cc49c910c530c10a4590717c1b44584d31a4ac96a461512224d84baae29c6b97f26e18c3588b24652c25d271072cc2cd530971ae1ac5988b4e49884455b1ae59ca59274bc17abd8ad16554498a4a2229983d8852669589c97f2ae12c3592326622c938b322285a7e17924a1748e8bd2fa8591129a4bc43856a4e0a32247f05d2c4488204ad214af)
(k 8 24 0x3883886528c2f92b41c31841ca31864aca98fe5344d8cb0ad52c2048b0654cc2444ba262a24e4af0a0a9a4b4bd8ad48c1464fc6589b26e35d3908141d0b056a5e4c451d4d49c2a29c97a15a102939172aa5249597120e28c858950fe32c4d8912624c835cbd2a227eb688531a24c9997d13653458a4a22e35649cad9171414cc9b8aaae24c52f15b4fc9592309fa728580d4930e22cd070b307926c6b92324e30ca30a721692820e388c512aa8a9a20e0f2518912f44b4b112411620e9f8bda462be518aaa4e2bca88ad53511)))
(br 155
(br 57
(k 7 23 0x9f88e927444a394d0d630c6b93310e11152c5490b2fe8b854d3f4942169294d2661246296722eaf93b1112a62f854c2fa224f823a858492c665cc486d0be49c51a2230c5484598a9184d94924e95827d0b34630ca586f1961ae57a7224628c7714b24651c659414bc32d13065a7e26d07)
(k 8 27 0x88892a161c44fc8591652c629330951b4315392da2be42ca085398a15a898911624bc3b90712a4088f8ad0ca2c4968c50ce164a9083b12107624a92ae4cc658c53524fc88822c6b92f18a409334e48fa625a421c628ad088ace57ca70ce2549691716332c48d4d057a462f92b0991968990709f4ec6ba9222e1869c87720e5044a88913f57c4bcaf24a55c898c528a4ad51088b1224a6591f25a5a4569510814c5270a70af12d28c8ba161dc3792b08947c5882bc9f92d17a574409570ee4c49c95329642ca354422c6b10b14c2bd330858caa469cada13928c889570a74bc9590b0de19c42952262554959331ae474918ad0a31dc85a4e0f624e8f96d1524cc22e469464ac4450b09b4e42b4770d64985383da466285185f0d61dcb181fa2e19c9292b2ae4cc5798608e4c42c8c310e838a691732c57))
(br 131
(k 6 19 0xae93d11a2244a8cb2da56c53832c730ee26c3f9512b610c538598a74eca313f0a92048707f47c494438ae27a534928a22825e84fa920e6c392b)
(br 162
(k 8 31 0x54a2232c7f11a1363992b2262cc216105911ac2168892f22e2349d94e079444398a931a5b44997113d10246a9208fa224bc4292a1cc1a8451265c4368411440da8898a10b524ad0b2053ae22a43f9253426449ea724fc4992f18a2548995b0ba49cbeaf22924956909ea224e45392525e1028b99d1252b48f88b9115741749e8ca988938928992761642091a174ce95d0ca2ba6053d2d25f4610989322bc429110991945392215a24a5389b07b314a9892a8e4ac2b4c192b2ce4fd0b06321449ccb14b4bc2889115c49424a9ca16ac8a48812daa883693f12a4942c9792b24ac89891534574569271ae5acab95b08fb228893924a1668583d08f8823697912f4c41cccb16744d4105909914e4e4812f4164244428ca2a44a89714920414e88931226ab95911f5041023155d1525c446a5e5b428866465534b1)
(k 6 16 0x125059a16408a0a4e32c44d2d10b0fe55c9c9734c45cd1111359c2cd330339665bc9f8770fe28d5b0cb15c24c48caf28e4b46288109b2be9c8ad196958158a329c2cc938a890244d2f09293224a538c512f2b51f))))))))
(br 136
(br 88
(br 81
(k 6 25 0x11a248790e2184838650d211f224810ba5842bc850891dc4d821a8a24eaf83e95f4a44f9ae25c2dca71563744c89d)
(br 107
(k 7 21 0x13316e60c4084f2be30c5f847c2dc31a7e1c498a364a48591705f2fc47d5b0634cc4cd5f1fc25e5b8ee27e4a49f0a729226c47c5389b13e629072b6558618468e24b855cad8fa16e4ac9894126eb189f97e17e4693313e18a558972a23b52703f8ab46c9f8c313e3b46e9071e4224af)
(k 8 26 0x9b0a687e17e41c9493ea992305f8ba3744e9322523754b05a17e8b8939560b746d2b09589f24e26c928dd4a41f9171322ac3c89d1fc1165f83e8bf2dd8309917e27c930b713e20e398ab07a11649c9b58c24c328dd2520842443d0650fc2583f893122a68939560dd2644e85f4914a44a46717e0b4558e617e4bc9b9251124f47683d0fa19c16a4614d2ba3b49114e2ac97a2e6580864899649c2f86b23e05b8fa59c979292624ac399961ac4089d10a24c8f85386a3f8951362aa3148b17e3189593127a1c45589913e0be3b89d24e1ac1c55f25e47c4a8dd17e9989991b30c2924a44f98a2a4ae8ed1ba2544e92e0dd2fcaf)))
(br 81
(k 6 32 0x3f91f04492923e5242284d29a2ac469ae14c8396e49429c950e21bc6e89b0ee0fe1ae5387d10e6595f0ba1ae7688ea1624c112408ed11a568b307a2bc4e89f)
(br 87
(k 6 22 0x1c81c8204ad2643e9670931e41e84b0ce2742b4ad8911ac27471137474194d72fc204ed07929c6192b0912245589f)
(br 84
(br 98
(k 8 31 0xce1864cc5f92b23e12c1789f12b1ec309531661ae4481564f8be41c4d8b3076348fa0d40683e9910740b49b83b0e227c51055b52d689ba9a0715349b8da26e1832044dd1b474391610f6074a995f25213ea688a23a2cc6ba9217d0634748b05a544598930da0fea68a688a25ca70d727e1a43888b07f1f4cb1890814749105245f19c13e408a70d230c498cb46c0da1d86613c4595a1511fc9983892e3223683f9966f415a32c5164c1cc3909f114188b88ce07429a1fc5110e524988ab0da2f8a692726225c388452a62ad8d09222c3e838afa268d68204ad46c4b8ab0fe124908732624f499)
(k 8 31 0x47c6553923a30c54d310a71f4b188908711b0a64a53f3464dc5392f0c322cb995b2d61868b95f20e42c21ced35c2242446b8fe4d847d1b4ac29a2347690b2a24bca29ae4c49b89b23e4ac3da4e0bf35cd192726e0ce8f96325629d3312608f9021e44887d0e248c469164acaf90b0d252c4383e97e18635ced24e1844c88390b1ec2164091b24e998449071da1848f8690762644387b1862785451f20e4989b2b45986b92e0e655818c256c3a364f49b9332622cc2491a13124e41c89049a36575550b758424e33aa629a9b88e93626e3686b95a28835d3f45c4a4569272c218c4d87b1162cca591726624d2f02588ea6649d2f2ac22c8b8b309724c4bd332160ca3f94e1562343e8ad2441fc3e89115a5f8489326580e2538652fc9f))
(br 95
(k 8 28 0x4f820e2f93d2049486524e534be84514d1349098a2361784ccc557c4684596e1e41ac3890b24e4e8618fe3b409f1ac2f8450ee2542686513d13a6298b22c1b84f0662dc3f83d98647d2307686b0f2214ae8452422348b12a1dc3f8358be2dc1d82f0ca3189996627e3149b03591f13a4949794b24e30c3d861204268090de13c3b84324c14e314530ca1362b89993a0f29384a49d18a10c5384629a1985683c9164984f87b0e22dc2291d11a5c4a68320c527c27c7912a398468a7136534534510ca1cc2902e8731e41442908ab486b8ad0b64cd1706b0e21949984e98a2b49880b90217c6e9321324e43c88d126274b3244534ae84509e3744d86723a1f4429290c213a409590f218c6193311d13a1228da721362584c9661363989508b2721e44094e22e388629ae3b449)
(br 60
(k 6 21 0x6f24c53ac615629d2b05f19c2b8610993b44e8470d6266266bda721da5f4ae8dd2241dab1aa20d6258488979565688596630c8e881)
(br 72
(br 153
(k 6 27 0x5344fc5687b252654b09650d75344e93913e52d491ba1f459862a624749592f08157c8f821d1d4842046594d0fe57d0b04957455895)
(k 8 30 0xed08d6b419c2de4fd230fe214298d693219c310fa628524c51da1285b8e624c1320741e88d3141288a2922084cb0a15a1ec54c4f86514e5b899126374810ba11d315210ed57457c4087f2525349505f15a134b315f2ac52494871132484568b71562543492e043a925a44d87b48c5b890890912498a4ac60e6a68ab0c516e5444d92716f25e68c959552625e4b486f58c3e88d95623448d1712124c1f4391da1746302ea9a2f2485714a44848e88d1da9c8398484c548c5589703142c0c448d2125618d2711b24c989320de2365b8671260624d824c9d1fc55aa6252049136544b089d4fd491da0e84683785f0fe5154925235c9784d1da228338970ab0e69796631a524768dd6142dea491729a5e452d2f28a0622cd3f1da0ca4c8452d24c40eaba12335c558b312e1cc8587b0891fc4e83d8fa24e42c6b254cb))
(k 7 21 0x9386d21664c9286596e2043b4859165691f2be1cc3f89f0770734dc0734dc7711b47cb983ba662422693e13ead88711f22c4983992e0ce24e2f9662366188591f05e1fc959a30c356ca594d41c2ac26e47dad0e26741996709f22c810122744b88d2560ce3490711f30cad1ad13a6743d86929a1bc46996628114908733142182f2ba25436861256224768710fe32c9b))))))))
(br 88
(br 72
(br 101
(k 8 23 0x24d270fa25422c585274842749087d1dab196b12955c26494a462143294d0b09161fc4ea1a25289842929049434b297325645c8591313f41c1fc5b8bf55ca68e613a234858c529a9986acb1a624fc4cc6b9372622dc8589520e3152910a53441caa8c51324846e85b16e104a58a719486a821361fc6282488b0ce3146ba4e2dc41c6293112a9f8b494e2146905390a44816e24ca8a524c48394d1123f85f05046b9332622ea529f89f94e1161cc4921a0922529392325655c99a962ae264b089489242ca697ea483e8bd1ba534a904cae25149999d0fa5846e85d2fa2a232a9385b11644c6b92b14e2dc629314a44a9871da2a25e8ceaba14e374429524351b1310fa214a589b09e5044ac6b91321a5252705f0fe9089509b29cab)
(k 7 33 0x920af96e1489b03d534bf0c64cc09f1944085722e2547d0c622c4989714e2ac288492a226c76952024a525ba920e41cc690821643c8dd1122525e8328274354a49903e9212924cc2288106a1244ca522344a50d3142925f8970b2242628bd2661e42746e8c52654105920e2f49083cb222146e85b8fa29c8f8411742fc8692914e2543e83d1ba3b42e8ab040aa65e8d70bf0b7174264c517a3744a8e62929986292622531))
(br 81
(k 7 22 0x1c4a893d1ba32c5491210d18c558fa186b088691b2742245b9022622e88b827a764680fe4da529288d93e1364b81f44da7e1dc1c49f8c30c63b4a694116e294468fe2bc4b89f5244289d89b93b48c5652f12727e9285ba3e24e9983e90237432c8912527c4b89fa0e2bd2135c4c8bd)
(br 76
(k 8 30 0x9484b50725e1688393d174a48a39074842968391324e534a491b27e4698a107314ac94125e49c55862a1a0343889727a3b4908d221a46c8913a2f454c9387925610c1d86518605d4a49094917a9f8ab26c30cdd018644c218634bc1993b3265fcab94d1294849687113e3384151ca483b27e2743282481693e1fc4e86f2162351b1265f82426285f19c41c5fa7e18a224329360ce4a82107f0bc8d8459862264b89d2dc2fc61894a56194b38971563744ea4a1261363f854956658194bf23630cb3893839936958dd1162dcaf)
(br 144
(k 7 20 0x918a71471164dc8f9130971534fc5ea0e37444c9f98a3386182fd074fc2f12502fd5325624c8b92332c2c26596b5fc9b9131574a48f8ce4bd271632560fe55c8393b33a9f8ab25e10a4b92535c2aa44ccb2569980e624a1cd4749c26c431124cc274bf32c4bc4f0388fe2d81c4cb2e247c9392f14a4945591625c4349e98a2c85b93f24a16e9493e17e2dcaf)
(br 148
(k 8 25 0x424f82fc9f12a24c5389b09f0d47d2da17e27c5d09b07927c7113152c27d2511b37431626c9b9252cea393a0b722c498ab26e5344f8c50f418a4c51b4ac28e6292b25c22627cb70c660c9195522e5cc499631862ae95a1a0e225c1a8430921dc2fc532564341f4ab13a24c4a8dd11230c27e3393121a24c9b24a2c86193f2f409310d2743e83e8dd2a42a42e98aa38a0aaa338ab14e31615222c6e92d6541f49324a16eaa93146c2c2534c19730864ec918c324a1cc9b833a0e44d4725e4d91732c51c4fc5f9964bc4f9254cc296398938fe27453839a360658a72aea49374fd231415cc8b89fa4a1129984498a09b48cbf13f1964dcaf8c513645c9793330c1a43993e25c16e4f89b07125c6192f22e504ad90b2764950735c0292544d9ae1746e91314e1e45f8bd0b227caf)
(k 8 22 0x8907349caf983276a393f2b225c9784ba36097b12658a74ac27e525712765b86587f1161ae5b9862bc42c95a6624e2fc41d5725e24e42cb70d75849f885ab22bc68cae9592c249c7695f21622ca989322e8d88d8bd14e2049f8af13622cb08f2b184b93f18a107236338539ae4fccb11b1ae5b8ccab22b2b0aaa07f16149c9d92b1275244b8ce16e6b8af1532164ec768c346c29d3312c2562547118625c8d8491ae2c24695d1ba0d732c458971865e8388492dca90a885f996564670c32dd2515724a16e1523990d0f2594768ab41c9f))))))
(br 84
(br 144
(k 8 28 0x107252a98fe474959230c644c618ab1262244b8e31ba29c5985f8b217a5185b89627c41c918474b720e518ed35c41c6b8a998617e29d2310745c2ac992263b4498e3166b181ccbf1c64bc4996b49c1fc3e8d727e29c448934cc08b4748995341cd695d24e4ccac86d3141e4338a992926e15c558971c47183391211c4983488d2142623f8a31262342f0bd25219d390692cc6283985707f2dc5386510a2ac629ae0c34a46e86118a2245905ea6e2aca5091264cb)
(br 81
(k 5 17 0x35ca71260972f4cb13238d290d741c224c307116435c5ea62102568b327a47c2089f)
(br 176
(k 7 26 0x5341f4ad12e196629550ad48c9380fa8e92d32c544ad09b1322cc475313144745690211d32ca991b15a8983e92220e4f86286195a32cd716e0fa1272268d8b7474204ad2a215a488430ae1844d8dd09a5f88eaca196122628ad53411d314374bf22c48c7f22641ca98970ad32c968498c232a4896929a538488d713632c9c9071864dc25c53a2630e93839a2e24e0c28994926e35cd593f4ccbd0a723a4a8144ad24e71a524f45343091a294184ed)
(k 8 27 0x5b89f2261222725f89f0ca2542447d15130d1b24e2cc1f4c5016cc52aa2443c8a2204af93b2b411a659324cc2b41125e96d25a49ccb11b0bd52cb713e24c2b4b30bd26c2f46f20e21462841c54d792f44f92b10729cca8951c62244988384ca5a6283e85fa36308b31492b69385e8991c65b88585b923624d8973166314d70a70712fc4bcc525641cad08398a1cc59a2e0b715a3482693207e5e996b885f90725a6549797f24e2cc6289f27ea683146317e2563994d1962f4c3839a0e2569f865926256718b492744c5149389796f2fea5859272aa897966a884ccc51890cb2b51d0892dc2289915713346cde97923a51c5b9073625e83f9ba9880d4c52a61f42c9312962dc9194d04218495821c811322f43f8931c65349c817c7f4ac4c44d12a8d88da66116899869481ae61a0e2dc4889c85e8690de4892d23a2949e94911a4c4cb33a2b438c990cb1c44f84f88e9022e24c93d31497))))
(br 81
(k 1 1 0x99)
(br 101
(k 7 30 0x2dc9484994d11ab88978590be1ac630b71cc4a5a1046ada4588da7626c3d8a504bc9b8730ee2548d14e5742393921a15a6287f06329a5ba361e41452909730c3d8a5136a889f8596042aa9fa422ac2f24e4768ab12e5949d8932422b42c89b2a64a571048ae259c2c95748cad9250914dc15a48a561e42b42cb023149909915ab0862a820b708d12f2dd512c21e4224c546cc09212822ac25c991368986289593244d33)
(k 8 29 0x134990b686b2644dc4995a44c9d8b314e2bc3991a4884c927276408949272763c8a48c224e928a68912aa1fcb8a820991024693e11619cb887912627ca69514e406b1fc2282114a2044f8392443c9493221cca88491411743196124a12247d3915aaf815a288432aa264912ae494b088da72474254a709e27417c6b0488f64f84c94a08f8a2488e61323196e23610d132ca9232269c95d13953446d910da23444844d336042645113f246b889b0fa2724289caaa23e1028d93b29a26d5104fa362584084c8512361262ac8117c27c691365688d89492325e4eca68e62acb889912e9584a4b725e08917d4d13693844d2f0c213e2fd1b29a26cb8a3a2361361569795a3c98a0c527c5b89710a24e8e86915e2e648a4203f88125c5787b2248f8b314a2544d85b9212825844a8b323e26c8689cabe4c8598578b72243d04a51b23aa888112c2647902c902928264c523612a5b89b2b4c3)))))))))
(br 136
(br 110
(k 1 0 0x0)
(br 90
(br 145
(k 7 21 0x27a11d27a34945314ae8b113742cbf29615237963186216bb87713745c28a6a4872ee61cae97927a5bc318970de28d431432dc2863152921693817c7324e3f8a492107d0ad4fca68a6876949af15765cb181ed3f4f44f53715768c4dcc49974cc55c5fa1627e538ab92927a5dc5b9731acd7)
(br 152
(br 88
(k 5 13 0x5d43893d0b75743e8c925445d0d15d07417d450d72a4518bf)
(k 8 25 0x2964a5490da05f932c191f26e27d7f0991ec8685b94e09f29c1fcca9332ba2f8931125484c8448870fe1a52b1161dc5f87b13d2a41ed3714e05f2aa548fa26e4cd1d21a0847107129207a1b4d09521f42a44d0ba1525fc62a561912a52910b31250c2ea7a21686849cd703da3a4acaf94221a5684c8ba14e26a722884c8af96124e52c5f26e0fc27a3d9b9376594bf13e16e0b8b895d27a0f4108a68a21745692747c9514d2ca2be5749b9494cc12a9ea52ab83591f0ee0ae438bf0de24c4f8490951ec2ac9911d2ba2647305083a9c84c8ad0fa54828a1a4882ba399321325b9390991ac2647910d314538713b442c224bc8c50ee8f8a70c52fc8b8b5a7a0da52444a661327691a2e229ad4829d1f574a990d22e27a4a854b120c55f4ce99922e42c86ad2296a48b2aae13247ca686916e29c1f4a921a254911174a42dced5144f429c93a3e31417c6b2861ccc9))
(br 72
(br 177
(k 5 11 0x925dc4e87306bafe274893462e417ca705f4cc4f937)
(br 91
(k 4 11 0x948b11422b41ec9505f2ac4e83185e0cc4b8a7)
(br 86
(k 6 20 0x17c450450be3d8a90d60744a89d00e90e2ac378c6a182f94229c4583312e14d17c3d86109a5a4558448ee1f44c8a12521a4a488b11f2a44b89d24c47c47d3f17e23447c4e9265a4538ab12e35d33)
(k 8 33 0x9985d23a14c4697226e24c9497e2842fd0b0771c44dcc506f5254d0331ac1fc571ae3d8ab13a1621a4498870a1a4e2a4349571ae21c7b23a29c8907b0a10dc4b89d0e62181ec3988d1622ad4d12e1ae3f85713a07b1fcb901fc7b2ae5d4a2969252554b08410e242c2987927245ca496f5347688d1622ac4e87d0de2e8a71263185889354c1264cc629490de42c7b1ae22c549212d24a40e8ab0ba3b44e9320af97e399270710fa264318a62863592b02e9ae264af8b90850e21bc348b120a21c4c97e5dc2e52717c1ec8911a25c1c4628a90fa2344583f0de4a42525f83f2c245c4b97730e5bc43a4e2490b127172087254aa92930a264a597f2e25ac938be4841f4a914d3142648d2168f8a703985ca865ac5f14e4cc46aa60be7683193a2421fc8586305d2645485711a3b44e89724d3f))))
(br 83
(k 7 24 0x8f8389ae2e605486d5cd1f3461f43782f0964385702e8da6b94610c152518a1192584a48ad3464dc5f89f0de1441187623ec988f86e2deb181fc8706e27c428b71429586b0268ad0ae1c4b186f18c2e8c92fe2fc4f88516e2f83b86f086a982e53717e5bc4491f2a60dc518c90d7234c58ab14c23497)
(br 159
(br 100
(k 5 14 0x5f2e49e97f0b892929a4aaa21269395311a42c6293347c398a3)
(br 107
(k 7 27 0x485431da4f499873146254a888d16e14c3598b0712143b2e612a449af13d16e28c25c95322584a48922ae25cb115349c4f449c731ec2a25749392a554c684316e2241fd4932210e568398f62852b07693218c568431426bc6192b2ae23450cbf16e49c588a34dc314ae88b1461fc9b8712a20721d87d1b52dc468b1152644938ad47c2523d95527a034a48b10c18fe1ecc89490869588d14608c57)
(br 75
(k 2 2 0x4c8a1)
(br 81
(k 1 1 0x143)
(br 88
(k 4 10 0x47c0fe2645f4ac4f80d17e12c61957)
(br 73
(k 7 23 0x8f9522145f13e6eca48793160172a8a869391f0fa22cc99332e615c4f8468e63147b2fc448a68ad10a234448790fa6644e89f2be45d7718321c6181528f972274b587d0f22244692726e60ca495f18a9588f8da12a08c8f82f97e2b43148918627499)
(k 8 28 0xa8a66cc97f2f24f45b87d17c5f94924e5542ba0f66187d0ce214378a117c21c4705f10c448530ae2344e82193e6bc2591d1212fc04697e249872c25dc7b13a19c5b88713e93a8655c0f62e57308a30c474950f223e2343e952252ab83ca9237647c8595511a274ab86d4dc5b89911221c938e60951ecaf94926e1f49382552911a4f49091f26e27c44a860f65689916e21c3186d62c2b28f84730610c3e84e51f2f261c30d5d3765cc9088d0fa2849384713e0a117c532d255cc598313a525432be3152b14304c842b2a9582924e4388b13e0852e47309f284468b711f58407f17cb913e12c2b9491ec4cca89272922b43305f24ed78c512713e2748f8871165f89b8710965245f88635821c5b84b2e61cc619292424e5993065545f92727a22553)))))))
(br 166
(k 8 30 0x368b90a11ac09f1ac6d1ae4a4b89325841592869594512628cb947c1294ac9e9792162343e8c51ae224aa895a1a368448722d2d688f8895c45a58311f5159104fa5664828aa186b98657c9985ca568f89314655c8b83593e3d8388b92fc5881b44c8e250c3b48fa6e142a28ad1721ecb08bf2a407b47c5f07b14235849d1f2244ccbf2ae5848597d1162dc3e8d7574224b791f17e1fc948368851125c8ab1ae3b42e25687f234588ee03bb522ac3f9722a24f8c31162ea4dca886a4994ac5f11f5a49482f99235c3e85698a2c40f68f9521889c8248e24b88f83d84282a8f65c88d11f1c4308792b22ad2b05a5431b49b876a1a58cb888d27a42c9916e23e5488697e17e5085f9715842ac388792ae146769511424a45f96135c2663da8a2c42d20be559172ae4dc30cb74acb79120f2193574a288f98b26e6148b8ed2de2fcb0aa22143f972184588468e23b8828d725c9504c97e1dc9585fabe58549)
(k 7 26 0xee224a10d607b2242be9593723e2641c89f284a98448d61129989492a2ba234b10775244ad990f2515690ad2a44cca487b26e27d570a194908b4dc5485f14347c1ec230954aca2ad26b85dca490d2a62ac9e9ae4dc8f85f6840ec23e27d2b1acc90af9512666d4c894b0de1348913e664b09490d745ca296f64c5c8bf)))))))
(br 118
(k 8 33 0x2a41725d4acaa29599111a3229c8610751e4af8468da45c4f8ab13f2643e8a1a522a2b6850c6b96d2fa52c9c9552a43e945534122a1879146b484fc50d2722e4a47b1521f427e93939514b196d2744ac7194525c69c28d392144e45087d0b25644e5692528c89fac20a1a4e464ad0da54d0d14325627e2f8992b25848c8a92c44fd210469729e85cd652de5ac2e58327a5343c8371695d44285793a70c1ed571062722ca9f89f1565544e8910e6a28b2a4268cb1a6e2a250c9085645f1771ae5488d15a1b45389716949d3f13f4a48b8ab21a1292a53d0510a92aa4aca11324349e897272a68488488f65c98a16226531)
(br 106
(br 139
(k 7 24 0x22c2b4548f662c948314a94c45f575086172644511335741b47906d2144c47d09148429c9d1925b4868d19431522e4274a1a525bcaea462c44fc99850ca935c5747f21a4c4890918892a4539510f62745f89fa6e26e2a2429722c53d12e1494cd2b)
(k 8 26 0x9d1450ae8d72453f09a1c44492113a2a6549370449ae2ac832c6106bb86b0ee2c48b2864ac4fd1f12e12a08960c9a93d1af574d3848aa21129c84aa3e4a4559ae0de3d89b94913e4646293d26a54cb791f2ae1c4d197e2929083d9922744c46b0d75b42ae6b92e9983a822d372ae315330ee49d230515310af1314cd3f13f0de6b83191228c55d2315143418c418c94dc9109113a4846b9770f64cc38a3e4644c4b798b1064f4574b59692520ea11d5ccb694932e4e4874cc1b4af35c26a9995317c4dc431311ec4c44fd333144fc4c46f4ac4ac9f13118a5b451abe3864fc4fd452a248438a3e2de4fd232a4a70712461221b5330a5aa2434588955d44cdbf0b594e68cbc90d0ee1acdf987286bb88e91210a414959192da554869434e429d5d13f0a63c9a90a32464cc2c94330e754d49932a4b9))
(br 100
(br 84
(k 7 19 0x8b0438da6191726622e6283694e09117c9913f15c4f89f89eafe27d230388da398369232ba33829aaea7e49cab91723a5249b96b26647c4688b8e25f8594628751249981d47d25245c9e8e218a36a6209f8da5394613f4ccab83eaba61c3f92710a07d29c919430a1574388921161f43488306930e9192a04929cc50950fa4c89f91d06248cbf83d11a2bcc30a714614e8e83e2665747313e3d84f8a72ba20c938bf1165fce3)
(k 8 26 0x924c85d4e44b846899292a28228da10a2f8a305920c2e4790b938c4d42349129c4cc29c4c922be85f8916745ac4dc49d1f4e4a1a1a2728e85086b29210a418a722c0e64a49117e4ad1707b25629c8f8af13228cc3091132122998e31452fc8688d14e4a83d8b89232a645d454f423a508952326442a8612624344b8790ea1b49594909a19c30c4c8bf22e4ac1ec2fd33244ab97227c1ac9593d2c44cce304d22e38c6182f13e51847c9126a1ec9e91d29d5d07b26e1fc1c8af0da0e612a5086322e2649109120c588c50f229c4b8fa1335d41332448d1c650d390d20f429d0d053a721223f869314215ad16b6745d57d08d17421ca8a3a2c42347922e29a4a84890d2642bcc327a1f471))
(br 92
(br 113
(k 4 10 0x2fc99899a3e2425352b2962642654523a2aa91927)
(br 145
(k 5 16 0x45c30c4f5170c3284aba862344fcc513d65c8c8a71435ccba8a2a6e2f28582fd372725243b9794cc4f55d)
(br 159
(k 8 22 0x11d5d27a1c49b90b18a08e8c97911a0922889ea4228410a2444ea3e5146d14e4c9510a88bca565389d28a2f24387328607129c629431052644a9b32d654cc391947c2863d9af2f227ccf89bae629c4c89d10e47cbf0af1190a1414548be49a662aa2843f9490f2518145242d499529c5ad832f24385ac8764cae8bf28619c3f8a109149c2f90611a314a18a487f0d22345689528a1622f95d2f261c831931052a47906f13720d3505f07129ca112b0a7544a6895b5e5744a8ad0f25143145f26e28c531512ba1555443f906286a287362c4cca2a3261818a9b906106106a893750c62d9307f30cd9850cbf4cd17)
(k 8 20 0xfe254a19450ee27a10eb984354550cbf04aa66ae89994529c51842824486a725749913329ca894b0a71e4258730a762c50d2712a8f8298992ae5742a92706228c3790d27c14e998730a728c2992712b1424f4992c62a2a195711f4dc514b7a2e17747c831b42729b9331774aca18b595317c8c9172ae6189b83ca3e26620a9c92223e5192722e2326183ca8655c8909c8468734cd1f32a3142c8bf22e30eaa88f9060f6a189994522e55c5194330ca9))))
(br 84
(k 8 18 0x4f88585347d1c624ad648c15a1d8870e61ec48c9d1c62ac49a6613329d5107f0c624c2fc730ae1a40f96d07a1445692207d47c6b91216b0e638c1e88321c4f8930fa2ac6d11d0da5145590509a2743e96d2be9082463985f24e5f8831262b42fc990ae35c5588912738c8b0ad10e53424643a7a29aaf96f2662244c9511452745592b45c5548c8a103e1061483326e0f4918891c64cc20cd707f10e2844e88f9c624c538a229a48cb194b32a19cab91711cc3)
(k 8 30 0x9f05f91a08d16e418a74844484e8a74e41ed3708310eb68530a735c38c690ea242aa94d0fa26e11a4185b94e4fc4990a14e21a5b85207d1449394927e1344853d17c14e289551540bf23e4e91abe8c685512e1a50517f14e8c9321325446b8e210d214ab09d2b42746d11d05f2422990d26250cc59631c649cab92b07320c38cc30631051869089915a234d7046a669b89095646447c9b87a05f47c9588331649c558999ae4c44b8429864641e90505f15aaf9575ac348124c314e2a81b4a71534f42c92718755c54d6d21a48406d0ba429351269f92315643498a6e27ad8a8a0b22c69092945c38c538bf274a10a890e49c2989f28613e3585f0348920f64cc7314e28a4e97e1334dca69532562244b85fa863b84e4a716e4845f9ae14e264998932da27c398fe13245c5384499d2741cd6d15aaf84f9330da4844e8a747c91))))))))
(br 144
(br 110
(k 1 0 0x0)
(br 118
(k 5 18 0x464a127a5149594b1264ccab96926a4a4af93f15245c5187b)
(br 130
(br 92
(k 8 26 0x15d2645789f14e2945595f0d21320c20ec3b89f2944893f0c529c474e317e3f85747f27e1e850ca59492de51c8685d16a27c5f93b26e529b525224431a5a0c306921c8689313e2bc5fa860f45293a0bf4ccb687b17947c50ce30f20f61cc4382f0c61bc4c93f13e1dc2690d2d42443c98a28e38c348ab13e0f43389d1d45d56504f13214e3c9124683f91d09a2449b8a721a2745294602993f15e42939234a28a193351c50d5d07f28c2f84e88538c948c50a54b53513f26a2449489aa5a1844f9c5362594af84691223a9c8c50628be20ca513745ca909902fa3e3f84caca4745089d05f27c1fc8d0ee0e658cbf27e18a2d56b0995bc2944690628e548b593f18a6186194e45c51d2514528e50c9b94b2ae2448ba6a12213e8e86326a26430c9d14e2f250a522be2d48b96509230c9f9468380e62448d0ca27cb28f62245486107a17cae8a31852951908393227e249250f265c868a9276464d5)
(br 106
(k 4 13 0x4cc6292b05f20c2c9432a4ae92517e35c83877)
(br 98
(k 7 27 0x57c68ca192915d2a29d935296122b087d2fe2d499a3e1325f84c8a52fe1d83f92e1aeab84e89a0d72843e9332d255c5d22e1322256f08f8be4f8b58a8a2e17c645192669f84fca95244fc5f84cd3f46455a6e0e317c20c8e9521329b8548da3224b89d0a92ac47cd722e296a48ce2ba5b49b91709a2ad0707d1521942b89d0ba10630c3d861a664a4a112241ca7)
(k 8 35 0x1265489f2ee21c4487925a2642e86b156434318be2349296a17a3b84d2920c31ec2143e9460f64485d10d2645594e14e2fd9709914e718544b526e54c9d93310a5248687d23ec485488e9c6234558a30ee1345794920ea189c8a70bd28457c7d09917a29d0715e5245596e21a4a4b09770ba2ac5e8e32921344c92206f2525387f20c4fc5652535c05f57cb51ae63c2689d05b8be35caaa7e524b788313e2345792e10729c7189d15625c6b8895a435c2a44745f92b21a30c4b850a665246b8fe2ac4e96a4dc2688313324414ca7146234a5041d8928e4cca12c214e948af2d29a84e4a109935d19))))
(br 153
(k 4 8 0xb995524a5f4548b123447d2d)
(br 148
(k 7 21 0x2f893122224a48c51624743a862875346618830ba2740fe2659517e27c5893d13a29c1646a4c3075314a482a4b50ba18c4889d50c588a30c527a4caf25c8548c51ae4d45391613a09d5e4b50c34743894214529247d890a72841754326a30c418fa1ae50c314b9354286544588d716a31450a7e47455d3d07f0d6be92d0735544f52312329210ea195f1265fa2e13528657cc69a30d61dcbf9552c628c1d8508a19ae4192318a8b8b72f507)
(br 113
(k 5 19 0x14726a56458b1a244549652a258ca18a3aba48cbc8872fa22c968c3)
(br 131
(br 92
(k 7 23 0x9d33292830c51b1a539572c29a85d2c60538c347d3530658d5d0c32c44d54309d2864c8a389932227c2ca5a14a5950d05328e5943f89ab2a628264a190d26aa3849a4a2a4b99aa23e50d6d13512d30d3d03547f3149a89e97e9183f89f98a27aa192513f284b18b197e18a96a2e22e5a84fca196345c4383a98a51c28c4188729c2fd0d02f27c16a9f8be30d1d)
(k 8 26 0x1472965cc4c96329c47c830e655c29d1d0c54fc4994326e27c29cbf0c514e5a89aafe07f315230358628fe20d65286225171170f2224318752e220c1c469544294618cc9592645f18916a5648f8a30d22344caf213d2f4565474941394fd3d0d557430d1f0d748c39853ad614345ca596b2b257ca3af21ae2f8a1aa22fc4f8268248fa0ea2f87110a27a6a81f5472644f51709c9865cca88d529cc504697e4dc5088f94e112528ab18a57c4c9472d4a908317e4d49297312627aa196d0b557c5187718628449450d472f42f45f9175645cc5194347c1326b95f26a31835cbd22e4485f91a2dcb1))
(k 7 30 0x5a9190465591ae5a4bc9612aa5f48e9492e2a388f8c523a27c4389d0f22d4b925a18a9e96d0b9544518b729414a5c8ba2321243e8629722153b0a713b2e43e88b13246820cb193723e5dc4695d2a22dca1a8e1c4d509916b294bd0b517a488214b517258858d472864b89b8c31574753102e55d28a65c38a8e2345b89b9452fe55cc513d5e42c4d717a30d23))))))))
(br 140
(br 84
(k 8 27 0x18a4b4544d50514d52de4ed4d29c314b8ad210b315610991bc42ca118610a1063d8284e30e29985189a29a37826986354b90a75b4354ad0a51f409b9aaa68a129c2b48b14a30cae8990fa8282c885a3e1c4998af2c21ec619450de5e8858911721124eca70de12a4584c9464e4618a8a0a2dc4e4315052b442c710c920a3e856ada10529c3997a099a3e51cca97931622d5126e50c958993546ba7e2d213f33e50c4f8d73145197111a2e46a81d97a26638a1630d2302b42f8b747c378af13e13e538b49aa1fc3557908328cb195f09926ea18264ad2fd0b1792d22f52308d17a4aca195924e54c4c92d29a216519920a75152906297342c42da325635cc891f4cc9d8c34c4584a692d10a4e4959272762c2949da2162644ccd517e588dd)
(br 150
(k 7 27 0xe318649410630cb910b29c42c955441ad910c32168f93917126429da10b9216c081ac852c42e56114d1e442c266859430d65c97e35c3e89ca6225c12228cc91322c4ac9510f2214b48c343423e2fc9926a26a868a69722ac9d9292a26284896e0af3225c95a0b3a161fc8f8a32862a29293b252216c38da1e442cb1073514999aa216768dd)
(br 156
(k 8 30 0x2fd7f2465b4a294d1054dc4154331227e122a18b8a6e858b58a6a164342c8f218d414858a3246d1805ca8e4ca0a534913422259513f1bc4fca3943256435870498b8a16a6a3e0a759c28d1f1121bc6b8bd2864acafa6a161434c30bd4942857916926a9985e95d10514a4897129ab280f2858b72ea434a10ad3155105c8829324888514442c5342fc50a1621449ad625c9189aa660f2928c31c412e29429d0b244a893f186494998a33242fe2e68f95f2a6434b893f42c6193b4c44ec5c9da14e6a8dd)
(k 8 27 0x434234c905ad4d2c28697d11626629ab591a544234c918612abc85ca4a50885a52252b68468d221a3c84f89a17242cb10fa14e1628695a10d29a2c68585f1261f4c52522543487915a5b4588a22a26a85cb223744d4a6842d512345596d14e0a742c9916e13256864853932092569af31e1bc578a69725bc2e428cc92868f84dc995a4b8a1a0ea324bc8692fa9484294a3b44cc76899a165889a84695d15a2c50b1f420cb590d12e2bc3f99530e1c4358a88de1427692b2862ac9997a374910a10434b92ca50c9486d0fa25c9915a18a2b551244bc8399863744497124a35505))))
(br 100
(br 131
(br 156
(k 8 24 0x2945a86b15216a1144687517a2a44896f30e15c278971865182b85197a1e43d83a8da1744ec9291f0ae13c8d0910fe5285f0a32d4a703f9422442f90a0da21429ca18471fcc504716323e5390d18a2446185707f17c2706b106224528a112224c1148518a14e4ac9b9471865a9430ae2985c8868e2534a49810735c49a8510da2a4428892622845393e0a496a494868852e4194a90d625c5e8ce3745a4244a72fc2a48585250b4b47553d05c93d18647d2d276225431593142c2b8a5224a5e894a9a21616aa18793660f2aca1a0b917e3152d3224349e8bd17161cae83ca4a6058914d28499)
(br 146
(k 5 15 0x1e414b4c50b2d4418892ca4f49f88593d2a261d290c32a28f8dd0792fc50935)
(k 8 23 0x5389f84897e5fc5c8890c25bd1730e15129c5f9470fa374baaf212a518c30731724c83f93b27e2e24ed512d417e51caca5a2246e88ba16588a8aca2f227e5aa7a13230c2e8bd2923141fcb912e3744b49194e5944481cc9927c2444c84912d1fc7d0dd2a2c8814e2e4994b4cf88913d25a8b8dd17ab884f47f1724ec2f91f13e2246e96209131ea18bd25a2aa8596f1a1544162498c347c4b4ba8b12a2af83f8d60a65396a9485387f28442c27d6333e30cb293d2864ed0d0a92a20548e25f82fc8329c49a2e0912fc7b0388fe3384192e0d22a25e4ae9651fca187331427a538be0fa9f85489692318d57462a1645cab94d2764fc3c9292ca4c85392d47c47c890a71432648f89327c2a4b10910e225c2e82f4a945ca102390609e538574a947c2c8651621c447ca106e2244f9462464b48f98612a13d1a53b17a5c4a696f2522768f89da9245c9183f91f42c42d371431ac14ca72d531)))
(br 148
(k 5 16 0x13d18629c8e89f8dd27a48ca189922e30ca90994e458cb509cace4ccbd25a5343592b)
(br 66
(k 5 17 0x284495431254d44d49fa3e2446289ba6659c71a7230c3e8b51621ac95917)
(k 8 30 0xa3a6a9c96558443447cb3a8e48848a6e0b4a72aea861395855927a0a1a72a396a2cac08a3962284928132b2a1a28696a620da8b9332be2a4a88294a70be50c4f8891422e4399711ba15d1322ca9e81897a45c3e8c54c428c5e94a69c2fd2315d2e25956113e1cc6e9520a32a4a18bf4740be2ba27c7b22e2f49e86d0e698803759491286988588ba624c685127a6a84dd3148c5749a93d17a45caf91f584308519891e44c49eaa22e44b8dd5142d2ae95123a57c8b8732ae51559041a6225cbb91f434928378a385f2a249cbf2b22bc5397712e07662d6723e1cc6ea5a0a72465f9452662f457d730538a897e4cd314dc2fd3d23a4b40bf5c49b8892645e951142a182fd89172928539469c83d8bf11f22c92825577054afe9389f1124945c8a12649983694624e2582fea9aee20c9994929c2a42586d1422fca498b614398dd14c18c2996a8585a9394ac22c47cb514e4d4e3))))
(br 148
(br 84
(br 110
(k 1 0 0x0)
(br 118
(k 5 15 0x95a0e1832be2dc9da0e3995313b59c10d550a327c514bd2664f43794b)
(br 130
(k 7 21 0x14c8f89f2722f4558a72662dc719551460ad2da2545e8a32665a8ab1c6508838ad1865cc718c8a3e4e4538411424ccaaaa220c244244b507a274b90cfa7227456af217ac0829cad09219c418568a130c284b92926285393223e544d5)
(br 133
(k 7 17 0xd25a8c51422be8b85a95f26a5842794e0769f86b8c5132418bc93e2bc0fe8b9071174fcbd0d71915bc9fa6620e2bc5395f2c2284628a31062f4ad04396a2642d4ad08726614c368e22465384586d20c2d51713a5f8538a312617c4196118a5451f011a0e2dc5789310617c5e4919aa2745196214e62c1d4831072d4499631171cc938af0d516a3785a88347c14c5f1234ccb9)
(k 8 33 0x9307121c4a8b90a22143a85a91f2b49c8d2644a686d26a3142d4913022c21d46b94915abc89d05196a1b4c306d2645d4ca8992aa604a68754c4262bc89d1464f44a949172a2827e5ab2a28c20ca72aa57c4f83693a1fca28911a3535510a496a50ca88610b08d2544b91868e82542d53d1a42e4c316e2742547d15a544a1099126274538c31061845687522c30c346619631061fca714535c438912625e827a4a9312f25a8398bf1f4448c31465444e8832c410648ca71621e4a89aa193186164b08734fcd196317e0e6d382e4bf48c2f4b1061a8617e9f8a31265a8aba5a2be95a2e83933)))))
(br 152
(k 6 26 0xbd04483f91f2be27c45a0e1e45184c97e18c938e31225887b1071865b9512d43548f8c324a5a48395a0950c31c4289271225a8b71121d43e87b15a17cc09850bd5449a8832845391d1da3746286d)
(br 130
(k 7 27 0xa891d13f2e4d18d72d43c9811161724b4a1a66274838c32aa4f441c5f8831164d45395f2162dc488c3a5a545610fa1b44e42b5512d230c9388b0da4f43e899224122a892e13541d790993144b4d50b949426a186a289530213ac2883b4613a489332da264b911225c3e9512845e8dd)
(br 92
(k 8 21 0x5148b8488a30aa53851442ad25cc48aa22fc4f8398a71434e4ed0ed18a4c82a9a94944e48e84f8da2649e8ed1ba3f88b8d50d20e64eced1624944c8851865246e8e21da10e2fc9a8952ae488b10ed4ec55d17143544618a193547c614a74b4474188969322be51cb095113a23a348a10f2214710ad2446144507f1675454909d0da628952d5071490b1aa22bc2fa865cc9c91f0792b4162a6a4a55427ea89122864fcab96748c5c4285454f45349fa3a23e45d2d0a4a7e99847cb39231b4ab93f18a29a9690714225a2746291f1ec4f8af29c5e4a184897e47c534a704893264d3f1632a22c63494249c23aa89121229196a3750b)
(k 8 36 0x3b8918e212a3f82f9262743c8911322f50706a10c3192712e5a84aaf224a4184998612e9984189f92313a6b8772561bd1702acbd0fa18c2ea0e3548901ccb541c618af12e4944f93513a5b84c94605aa7a8389111227447d2d12e428e32c409f48c10c1fc488a22ac2d51711622e4184e9320d5072c4244968be2869a891a662169386d07211c3d97e10735448cbf23e2d29297115e1b46188516a56802e92a25ab892517e6942dd692a28393d0bf2745e9620e42386324e5a88315a42c3dac209742c4485f02e9910fa1e450cbd2a2274b526a838830f62b43691d122508a71da37462939)))))
(br 152
(k 8 30 0x1dc1844cc951fc5b88695e17cd513e47c21a2b45e88d2c4998710f620e2fd2d0f22244f8d723e45810635c3a9aa1942a92b11a1e4719622dc4f91f0f61c46f0d51f42c4ed12d17a27c388a5264912b21b4538c51424e42764484fc1e50717e3286bab25a4ab9510952442166b8a1a0e5e891aca132998838bd2b28f883a5638cb109f3140f24c9071461c4718c525a7691d27229c5247b15a5a847c5a85a8890b52ae2695926a83883a464ccb289f1072fc4ac8d1c6588419072f4368858fa28c3d91d272284538ad18a548dd)
(br 139
(k 1 0 0x0)
(br 56
(k 8 35 0x18721610d23e468bf2d42ac4995328648c52a4a06d10a21ca523e20c4993509e2bc378a108329c488fe13a2d46916b24a958529461874d4489992d6af82fca70a23a841d1f15e4fcaf8752a64f4a38bf10629c9189d0b5594992e5390fa22c05f16a5c8ad09e1e46ba721bc2e47f14655c579864cc093244468831ae29c3d92b4e4aa94d12e55c9993d132294928a13b40b54e44f44ed0d216528a88ea0c541d91171186c088593524430c85a3a1bc5c49910758457883a4a13541c629530d64f4aa8a53b4b910b21a2bd2312e55c99a5a0a183f83194314cb517130c4349915a1d44e8ca87f18629c690d626e6292b2e4aa88695635d390b961cab93352409194e28c3688525a5ca722b4a489a9861bc5a86194a55c3e88b266264a91ba3545e8b1)
(br 168
(br 94
(k 1 0 0x0)
(br 110
(k 1 0 0x0)
(br 106
(k 2 3 0x2e6a6925)
(br 81
(k 6 17 0x1124345393510621c568ed0348b52e42c93321a41446a7235c5083aa4a0ea6182d50714e42c6b93724a47c469331044b88388724a42c3a8ab26635c4a88320a528b1)
(br 150
(k 7 23 0x20e15915a9c94a2868e86f2ae514b91050aa1bc8e8d712620ca997720e4d49113542c4dca185ca3e55ca28d725658445905534414b726620a4cc9d8af11649c4188711a30c538691051e45292a0be29c9a9050de22c6b883266254ab9452925483098a20e7682dc9125c58925)
(k 8 33 0x256050a4aa593b2a64acb5ae650c27c5f8c51425ac9d94d0c647c939472a65649596a9c8670de272768c302842898341d8d1da2d55f2664dcaa9725a4ab94516e2c40b90f65aa722444b8d701ec438d729446a72308951060b896a2acaa88331a9c86112a2bc9395a14a629350a588d4e4a705290a50829a5a8a21bc5396e16e41c9d091174144751160ab16e489da16a49cb10ed55ca28288ed0f221d6913b27254ca29672ae30c9e93526e41c57965162a4a1a0a19672d4a993b28e554a6a722bc41d3f0ea294af8ed23e49c959370de4f49a88b1864ccb495728a2dc58952195276a489516b51cbc95f2ae514525332da47c9a89c95255505))))))
(br 130
(br 94
(k 1 0 0x0)
(br 110
(k 1 0 0x0)
(br 106
(k 2 2 0x4cc3153f)
(br 86
(k 5 15 0x28c2a41129c94326a2dab8961072234b905f2dc911423148f959)
(br 91
(k 4 10 0x5a49c96a5b45392d15220c9a925)
(k 8 29 0x1431fc244610c5284518af8f22a4929350ce2c25c48f95524a2342d42ca5a9712842845745d0a74347f11a0a72844104e942a281e47b1bc42c3da9a0c220c5118613a628164a526a99a720bf16a4cd392a42d49394d27a42d6913d20e9689c8c55244482563da722724296d24e11aa190b1a12e217c538a327e5090d0a13148f861d0b28e83862ac24889e8c519cb90133146108a5284b48914e4b691f14d434b90b94b44b55d048a72a486d0a3186838284539724b4ae93d0da1332e4a914a2888b0fa11a92849539186525710c519c4bb0216a010a8692b2843793f126615a111212222a726c42689d25a13d0d620c5fa7249493937156554214a128a47c9690b2da534ac89391ab097216a4a89993d25635c9b94520e1bcb6883a162ba9689730247cbc9591124944ab22272314a1838d393125f46b90b26e41c969255843149727a1725288912a5b54909c98a3c87d0da2a499))))))
(br 84
(k 6 24 0x7688392247c468a528a0f6315350ce23a6186f0b92142346185f13e2244989110a2165a95f2761bc558ad2844593316e3546ea722f44c8b1)
(k 8 32 0x17e25a8f8534a14dca188f8a126e144a514914e9f88e84893b18a768b8a9a1229a8a527a29c61925048a6a49495a3e21614e3f93711a26a4e93d0a5314474b525650c4c9428397225c2e45a9129c8dd17a2c417c4a807749c9d8a12d44a84f1856110629c958af16147c2359105f922234ad09d96a7685394a142c0935013242851a3a5b4939722ac2e4792842e49116e04297241ca12f29a8af1aa1472163128f95508a1bc2e91d0a22345bca709318ab69352e445862986216c0818a5388d0de30cbc89313e4288b1d45782f8a7354244795343149704c9227685342d5791da2dc52961142488c52b42e42dc8589911a5a9129c8768a710635c958a517e17e628af0ed2b42e51f2ca42c9b95511241c3b53527a1424b93a12a28c7694517e2b49a9621224e4bb93d21654c919693125f45787d186604628d5132584aca5a2f50d)))))))))))))))))))),
(k 1 0 0x0)⟩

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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H3_R1.H2 := by
  intro c p hlo hhi hc hr hb hs h3 h16
  have h1 : 110 ≤ p := hlo
  have h2 : p ≤ 110 := hhi
  have hp : p = 109 + 1 := by omega
  subst hp
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact one_case (by decide) closedAll.1 (fact_or (redAt hr) (redAt (p := 115) (hq (116, 0) (by decide)))) (fact_or (fact_or (blueAt hb) (blueAt (p := 117) (hq (118, 1) (by decide)))) (blueAt (p := 111) (hq (112, 1) (by decide)))) hs h3 h16
  · exact one_case (by decide) closedAll.2 (fact_or (fact_or (redAt hr) (redAt (p := 111) (hq (112, 0) (by decide)))) (redAt (p := 116) (hq (117, 0) (by decide)))) (fact_or (fact_or (blueAt hb) (blueAt (p := 117) (hq (118, 1) (by decide)))) (blueAt (p := 115) (hq (116, 1) (by decide)))) hs h3 h16

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H3_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H3_R1.H2 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H3_R1_H2.result
