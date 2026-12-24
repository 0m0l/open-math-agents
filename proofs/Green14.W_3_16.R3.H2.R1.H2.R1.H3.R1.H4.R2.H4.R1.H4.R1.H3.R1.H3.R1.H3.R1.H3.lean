import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R2.H4.R1.H4.R1.H3.R1.H3.R1.H3.R1.H3`: the innermost unequal reflection pair
is p = 110, the pairs inside p are folded, and the colouring extends one of 5 cube of fixed cells(s).

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
The reflection step (`foldM`) reverses every lane.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3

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
    ClosedState 110 238 ((Nat.lor (Nat.shiftLeft 1 109) (Nat.shiftLeft 1 129)), (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 128) (Nat.shiftLeft 1 117)) (Nat.shiftLeft 1 115)) (Nat.shiftLeft 1 111)) (Nat.shiftLeft 1 131)) (Nat.shiftLeft 1 116)) (Nat.shiftLeft 1 95)) (Nat.shiftLeft 1 114))) ∧
    ClosedState 110 238 ((Nat.lor (Nat.shiftLeft 1 109) (Nat.shiftLeft 1 105)), (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 128) (Nat.shiftLeft 1 117)) (Nat.shiftLeft 1 115)) (Nat.shiftLeft 1 111)) (Nat.shiftLeft 1 129))) ∧
    ClosedState 110 238 ((Nat.lor (Nat.lor (Nat.shiftLeft 1 109) (Nat.shiftLeft 1 99)) (Nat.shiftLeft 1 116)), (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 128) (Nat.shiftLeft 1 117)) (Nat.shiftLeft 1 115)) (Nat.shiftLeft 1 111)) (Nat.shiftLeft 1 129)) (Nat.shiftLeft 1 105))) ∧
    ClosedState 110 238 ((Nat.lor (Nat.lor (Nat.shiftLeft 1 109) (Nat.shiftLeft 1 99)) (Nat.shiftLeft 1 112)), (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 128) (Nat.shiftLeft 1 117)) (Nat.shiftLeft 1 115)) (Nat.shiftLeft 1 111)) (Nat.shiftLeft 1 129)) (Nat.shiftLeft 1 105)) (Nat.shiftLeft 1 116))) ∧
    ClosedState 110 238 ((Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 109) (Nat.shiftLeft 1 99)) (Nat.shiftLeft 1 114)) (Nat.shiftLeft 1 101)), (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 128) (Nat.shiftLeft 1 117)) (Nat.shiftLeft 1 115)) (Nat.shiftLeft 1 111)) (Nat.shiftLeft 1 129)) (Nat.shiftLeft 1 105)) (Nat.shiftLeft 1 116)) (Nat.shiftLeft 1 112))) :=
⟨(br 113
(br 99
(br 98
(br 130
(br 103
(k 5 11 0x544ad1092a41729aa360fa3c889a7228c1e51d1391a4508e1)
(br 55
(k 5 18 0x9b95f2d2544338d92d65748a9331c22d45b8cb126474848a3)
(k 8 26 0x4749c9492da4ec4e5311324243287b09f55c32d2109f2722e4399631364749d9494a4252989462129e8295132ee67c398b91c252cb1957262484b7ad629eb0899a3213e384988ad14a5349493b2320a7aa24f89d126898794dc58c5b8d90f22b49c84fa62928ac91527242470abe1964dd0b13b2fe58c8c8572ee59c9b95f0b927c899472a25bc4854d0be454849ae3022e423ca50b914a5855d2425ac5450913753c2953907d4742425ca4a8d8296aba4a3f844c9f0832da1325aa120b54949b05ba524cc9a96116aae88489f28c2947510928e61c3a9712629e8e1030899a123e88d08d49424cb509f2aa9e972226236a398b27423c8489996e8e87091314a2aad98899424544e8b52be62c32d4f5ac4f49288323626c5c84948314746c5a89b1f44949d2a42742ea98a4a46c8a8a523a5689288d9725d820d511425849892113d3647091b176a6824cb914a242424a30ca284a891535d1f)))
(br 140
(k 8 20 0x23a1434755d2c657c6583e84a51d3049b93b13244cb531a26a2524d4b513257c9b8bb262a68999520cb58d4507906f19e25cc114a57c5d8a92664844ca4e29a2f2a2aa219650d7506b955176ae97909395f264a891f0da5645d91d2c6a68cb11d4cca2a7a0c796a2649f2ce33c3d87f26257c8f927176090a8eae9721a4c3a3613d4cd110bb1ae2be514a68c124e1e53714a44c9d91d2ee23c67a4a24a4cc35c9d9252de57c3793e2d4aa8bb1c25c515)
(br 71
(k 1 0 0x0)
(br 90
(br 112
(k 1 0 0x0)
(br 93
(k 3 3 0x28e4242152f)
(k 8 41 0x8f899a42989472d24d95f12f1821822751f2e40f65ca362969d82753128aa6897a2a2aa18cc197b2364ccb59392c656ca49432620fc26c6109b17cbb87504daaa2143a96328a4e48d94359c9d8a5a9e15a448a1a425bc3f8cf0a5a3e4e49994923658c9d94f286a38810de1024f860a122c4136a598728447c5b47408fa968e929304859432365149d83f0fe2642348e9451ec33d310de4e4264a1a1223e4c5470b927c9308316e13c4249311f26c19ec38419321d4b793b15a608908fe23e9885b89b212a384f8931bc3045b44c44c848a790928a57c9c89d51c475670de1fc8a92e02e94520c468b72de2b41cd853362622e4608fa4242d94312e0e6a389291f26232c46a96aa95f55c27cb189d04c90627cb912e13e4d8aa83d4c446c97a8e26227c8d95a22a4954d12f4d424a4f9ab30e4a43794d16e3048aab62269c81e87b1721e46091b08d370524ac85526220c9b47ca79572362e527)))
(k 7 30 0x22a27d3b12924a6b87316e2c40f26ba1623693830a222da4d84fa6612535d4f03e93e26d2111b1ae9883289f22a24ca788307355c3d93229e2dc6599f14a35c4da260454ad1ed5f0fa2746593113e17c5b8de384974dcb78cf0fe4bc8f84843792f29ab190b19e47c514791525d46096b0a2a6e305332361fc299424245d91d)))))
(br 112
(k 1 0 0x0)
(br 108
(k 8 36 0x32d130424a126a8faae58c9d8a727257c44d3728a14a44c9d9511f4a7892952828ad089a0a424a39451824449b09b50c27682a962be93852a6207d01748747c909110a64dc2f8af94624ebf83d92e568810de1c44989f28a24e9d8899622ec2b4a71315343f90920a9288d28e284c911f047d4132438885276264bfa4e57ca587f21226c5b8a91764480a1424c394f1228f8cb27258c9ba0a24a9d8b1296514b895118250c8892126249d3d06f1124244189728a8a829c57cad29a284c911a2449e89d4bc24a6486095122246cb388328a4a49d91355424a41a4e5249888f0fe1bc1f4539450fe4d52f0a39924b88297629a5b8b10ad4542b45b86f25e1fc4690914e49c9d1474f51d)
(br 100
(br 130
(k 7 20 0x26c9694f23a2c28f96d2be2145c84c426ca909b53cab95a21427d610b52124e49984f8b1a9e5d4848b54853506157d250de0b953ccf122226454ae9092be4748faa21ae3f828cb915a26e28d3114a454489512ba58c8494542c2664b4ad13647c8e9552da65cbd95f2162e54714f2ba47c968a7212474b594225a4dca69392aa2b49d94512544c5287f29e2a4a891d46c4945c97d2da474988d726647d19)
(br 90
(k 8 27 0x49ca392f26e1fcaf91f29225c5494d11d1710394749b11d49cb08a685849d4853509f55c4849ba360f64748911d11a4084d92e5684f849c7b14e1fd1b23e534548a608ea42234ad17449c1ed1b42c4847312144c0a24da7213644d1509b21426e3d93123a44c54897162455451770b94bcd384699e26e859151121bc4b89391f1768d8610ad2041e4850cf0ad4c51d13116326c96a9a25e15426d1f2621e51308da3a5885c91b57d2508511b14e5ca3224e13a5c8a5a3a4884988514e25c4d91d2765289294f282454afa120ad0c68e89ba4e2948c875023a3e4d4359572865548dabe15a8a8cf018d5f2764652729a4bc6511f42426d130de12e26c2c949212464678690e61948307d244c1)
(br 132
(k 4 11 0x47c518c115f26ca51422a22951528244c88961)
(br 86
(br 143
(k 7 26 0x13a4cc8d8c130e5a4a895f2861c44295532a284c086929627c8e90e15f06349d250be224a894b26221c0a55509d16c4c44297212721c8305b24e224238969368e8fa25a2be9288a0870874c45313a174b68b113e5acc088d0d21ec4d8b929a5180fa43a4a5cc9993129e52c8e84292526c1985b07528c4494a1212ae929392665449ba2622647515)
(k 8 22 0x16d2b64ec8704b54353c979272163e95709089aa363ea6e2a29c81e46b89b1352740d49f08333d2d0ca53829d1d12d46d4908544c2868e92f12f1d45293b0ca44cab94924e998b693110e548a1827d3713b2e45294e33c8ea2a06f53cb689b21652493abe143454938539492be49c3ea764c450d4f50410619cbf87b0c64d88929619e4b84d8e614eab84d9794dc16c8706790e2984d88728625ca512726e2f83c92714a5189393b1691f55f046c9753c2392d1064bcaf88d14e42c8a8a31bc444a785a55f1bc8a8531022a428c871360f6539ae07d5b4bb8852664d4b19212222349d88a93614a438bf88d2722244ea9e46c978b919e4744bd1327d25))
(k 7 24 0x23a42c3f97224aa096313653c968519ae2963e892962284939132620b90611762343c8932c44b8870b94ec98a4a13a4489b1225441849297123a5b4aa8914545094a09b94b12652a4a554968a11ae26d390a322a5485291529c2a424e26e07d21cd747cd39772c65fc2353b0c61cca78752269288ca3a5bc978a12942a48330423a978cf2c258c4393129e22a5391324e28511028d4b4746f)))))
(br 92
(br 130
(br 101
(k 6 21 0x7515549428c7d13129e1344c95a2948a842a3a1412622844c95e1dc358310b613c5487b0aa294ab91b1065a83e8fe09495a44ca29150e20dcbf9892665d4a927c29509)
(k 8 26 0x23e57427c469872dc2f96928a23e96832ade16e8482d8fe23eb38d785b95955ca2abe25a4dd4f0b195a5749696a0bb106909ae23e26e53c8c955296524a2ae22d4c88912144f45b945010a4a44c5d93a16a56ac222620d4704e92d2b4a3846a1258c8599e16e1325a95e0a547c4949d28e4ecb7826252a4a424568910ce4f96115e5184cd25053d211595fcaa8a78ba0ce56a4a11a84892ada47496a3e46455d3b05494a4b45693b28d7501f5551ae4b44b45116d29e2625195a13a488b523a8f947276b5827d1f284115504908630b2524b08418e20be8589115e1325083d8832dc455af115235373162da2dd670fe33c504b891331a2e25a8a10b511a44d912c25243097f22a24a908569414d44d49925225284a3e24a44cbb1210851325b494a8a5042169ba2a1525285b5150a2584929352422347d11f4255504dc9122a48489aba13e5384f8ce1fc6785aa3e2ec92a324751b))
(br 90
(br 146
(k 8 31 0x2344e8143265310ba5040c4510fa2a41c8f62c60c48115e234449132b43b87f0b613e1ec9b8a511a52c2d8890ee8d846d4f0ee1fc9499b2322364a457a6e5382647524c1fc47c7b2ec5a45d89926226e908932329384f8468af21649c318bb14e26cad10417c4dc991842621124095a1d40ec990ad26c27c2092623e308274991dc830afaaa2a4be89b1212b45c52d214262a5a3a11a20c5551d0961648c9272161064d9572be1361b44285b29620c3e8cf2521d4ad1326084c88d0411d43087f09b57c8e88114a55ccb)
(br 138
(k 5 17 0x1555649aa3e0c12262155508d2b43d8cb15242d3713a2ec50d2d21223e3051d11f1212bc8990b33c2ed19)
(k 8 25 0x19e2365692929e604504a7a421fca584f90657c27d6915f5144d8b591f29e26c504aaa262c6908750ae29493a5e12747c898312ec49ca095e2365083e88311a658509211765241897d15a42842c9395f09b3368f856a264ec3a961274b486d2da32c46885062ba88da1215a25e3d89b8a09064994b13728eab89ba8612cc103eaba5d4a193315e23460a320aa947292568cb57c32d7124229e57d3707e60c2b4a199e58c4dd3b1374c4a28658930ee1fc2596319e29c4f94542c948a1a4e6244dc8f867a9e29e5d8850ee21649c930851fc9783d8bb57c14e9b94325e0fc4987f4ec07f47c851265785791f24e608578834a465a3619684849cc12425c4ce82f09632c5d89f28a4c461c4faea4cd194b44841368f875304a294726a60c26c3d9964ec304cf0af16b4b5310fe2868d88d92f44c32ca1a3249d1d)))
(k 7 29 0x1423e94f25e2b4299092944e81f418c454a729e22a4855529227a8f83926226aa88609ae2a29384f8aa0e2268a5176568b12343684948890b24e35c5795905a2ec3f83f2525391528a57c8f90a14a4e8429790920cc329492664c420cad11124e47c9d4745a43712522a4c4518cb42452c4187f14c235194b430899)))
(br 90
(k 8 27 0x8c85b8ad161464378972b65244e896a4e8e96312753c474db89929653c2645f19657d432ae50449d3711d16314f50cbf9373266944755d2ae585272d232d1b0ad95a8584bd1d48449c475434ec26ea488da3253c3d8970be26ca094a11f12620d2d42414a2b4970a126c4e8b12424246511916e8988f9432e24748589919e2dc498a52b2424ab889a5e8a84cc8f9152525e44189d2b44987b2864e43b86521215f29e454ad12f4ec948b2a3a24c9b11f42c23a4d96e2641324d94a24e8ca4a12549c4bc8faaa2c44c827425d1d1f4cf29607d44cbb95f4dc44d3b0de06b26c5f09b9425b8a59371264744c95e07b2b46509b9422bc2f91d0fa2743d88d16e26ca511d19ea188e86f23e8c844ca142535)
(k 8 29 0xfa5681ae5288a87b0d728c659572361469389b2b4294611062453757ca396f19e23c9791f22652c5785323a08f89735c478670f232c578cf25e53d2510624e24e13749d4f25c658672d61431bcdd82f2d651c0ac4f35c0fa49c9722a9e89b94724e4d89387e24a51843ade0de1969b95e29e4948f0af16d25c4794733c19c22a3e95e0e42d88f0d62c46784d1961ec51a5e1156a44784d19670452a3e1432348a9374cc08aada47d43234ada3a24e11c6788f23e474832b453c9291511e5645b91d524041aaa28c8d0752944783909a4a44e84e91d2144f4cf2ea56848a6629ea483ea8250821450d4f23a23cad1265645b8a69682ca9297509e564658a12aaaf92723a46c494af11e51c39a3226e284990928a129509)))))))
(br 107
(br 96
(br 106
(br 100
(k 6 15 0x4d93f12224c4b88592a1b42694f13a1114b421c8d13a54826d251163888f8fa2224644d94214f2425bc8f91950c6f)
(br 140
(k 8 30 0x23c1f49a9812a651cac8632f2174b5892a761d4535412529f81d4a32e423c9913d29423ca105f49c27a23c9a94b14213ca35ec1062346894621428c20d15252438469361e51f14148411a8f93f0da28e47a660a111a5b8de24a3444689911617c4186f24c08e9f87917b26649d1f11e1bcbb022d4d1361dc208b91a20fcd297914a5184dd154cc948372422643c96508d1b4af08f2662d6459590de4dc8f8afaea49c5cd1129a10e1ad254b425a528bb0a32ee214aa8a54fc23ca914213c3788a92d2bc58cbfa4e48423c378bb1362a4268af12748496a9a27e5645a45f14213c578bfa4250c565330af1469d8ac91e9e85289f9465ec859272d622c378af5b497)
(br 137
(k 4 13 0x731162943a87710e55c3d93f10616c4984f)
(br 150
(k 7 27 0x1d45d8468bb2544986d2922125b85910a1062dcd10971e425cd49790ba554369492ce4a4a389d23e49c4944b92a5bc4dd110ee1e42c94623e23e9b92727612e9f87929e5285b97224a1245194d09291a279152bc29a454d12441a22ec8d24a3789391127651cb59412aa4fc5cc9493913357449cd13125ac4a54d0ea8f88592e23c1368f933276184b49370a6a794213b14d53c5794242521)
(k 8 23 0x9ca9a8f850457a3e9a85187d15e51c9f93325c4782845d1151f46f057942269090a14444e49492555414a44450851a2a5bc28d3f1329b955212be85789b83193b1374a4d6a7a24e3a8a7a8624ebe87118a5091524a2ec4794d4844e40faaea5255c478d11165a4a684da160b628c9492e14624457a2a23e4a55521229ea5ada02111e26e9c9424fc84854a2a4e82dd1f14625c9483f21245492850a7e17c4790614212525c8a8a311e20c5b91f1f47911f24a0f28a88aa7e1cca590b29e1bcaa88f2124686d)))))
(br 98
(k 8 37 0x938b2890a7a2649a98313a2a4484a1216294bb9932124b837a3a4a4b38b6abe51c2b8532d61dc3389496e11125c5f147090a9e4b99e26e519131294fc2646893347c4f4b58a329257c9f9252164d48f94d11d4a54b09984cc5198f13a22c9757c4d9354dcb394b0de2dc6796f24247d1517623a1362dd4d0d29512ba2eca4a9a5189ab0229aba8ae94d1b458521199199292534afaba2654314d0a328e594aaaa2604ae97514a688a18cda7a26c899492d699893a22017d371ed5f49429a518a912e26e529212ce8a833d691251ec544ba80f4a32ba5d45c8a914ab4885644644651914cc5351513350c143644a31744cc4c87b2ba0fab1927276b082359114a3682e8731e413ca11c29fa320e6226548a10b128c268508da26aac8a6af64845291e052a6e444548a12d628c9721254cbb9472764ccb79152be19c498b727e44c9489ea3e1dc5d88f13752d57)
(br 138
(br 140
(k 4 9 0x17750c9f8bb8e12c65d4ac96d2d623d65)
(k 8 30 0x2664b8a69465f43c856aba27e116568532a2244a491a2da504498af1229e8929062dd371332749a8af98f2525ac9d97755c6796f11e4748f82b51f0d618c3887710e42c4993b2ce24a504ac89326a5949c9792924f53f10a0a30ea2143591a5482548d5ec26c6f0a31e413f2349a89b2545686f2f64b83792215a6889f93526e578468952ca4e4a89352f658cad9670f23449d8a32ec5741f8791a25b86884e92a418519250ee20c4a93931a23ebd89113f3445794a9685652511f26619c5b48e9165684a9061dc1524589327624a2f94a0a347c5283f26c0a69293509e2144b89b13a2557b04694a3089102349547c9a85910a244b791319e8488f8de648568b7a6e90828c0a34fc0fd7b25c5f09e4444589b4dc4e9670de244578cf2de23c8f82b48d12e1c22353f09523e678aa92224a418aa93f4f45782bd2544468a5a48426a4baae2dc7d08d17620cb393f15e444b092114655cb9))
(br 142
(k 7 22 0x12e4a8bd81bd4323e1f52d12d4840fa67992242939132b4234b916d3443253f028c5b52d2509a87d12a4ec569c510a6bcaa9211a29691327a4a4a102d8d113b11e51a861469294a12111f52cc924ec184e4a126a444b092517b4ec9e913242c68a392d0ea4d43c8832224fc9296123e11f2c422ca319e6484ba262e450ad213a13a8f9291022c4939470be2ec5793f0ea44c5b88f27a34452a6623e4fd19)
(br 140
(k 4 12 0x1465fc42aca2f87912626cd388d11e0364ccaf)
(br 137
(k 2 3 0x27eaf8cf)
(br 132
(k 1 0 0x0)
(br 148
(k 4 12 0x57a3e28c489212c252cb193b26655cad)
(br 166
(k 6 18 0xc08af2ba2ecb591f35a23caa96313a4fca590b127122162468929924d4c68a115208d142a193547ca49512169684b5554847093d)
(k 8 29 0x8583b86b0fa4dc2f93b3241461521cccf3240f64d8cf13c50d4709b1465085191604d1bd27121028ccf4943688110a1343ea3e2f824a47ca8ad2649492aa52c9b86511f21c52d351a224e47cae9552a24d49989126e21d4109322c6714f19e9e8a88670ea2c42f8cf1e447c50ca0823a4e4cd2d0874dc3454715514a52ca093d4d4b18a11c24eca781ec9b1bc8d06742c12667a7e10b494888529425784454f23c05b21c4793b26628ca396727e18d2d12d49c909765682351f20c121088a9e9b95f0b62a4968a314a9288d1c2276a58a7a7216512a9693750c59453d2d242384529751225849c9552829985754f15e0ea908a54d44dd51018d4f07e2a4708a515e19d2d14649d3d0bb1c4a495a1764e824e55c5888d0ea21cbb95f3022942d94b2b5252924d49e96b1325a44884f05b4dd0b04cc9ea22929610ce484b58be096a4242c9aa9e2848f28e4fc97))))))))))
(br 93
(br 167
(k 5 18 0x23e5484692a3444386f0c89a22145487517259cad14e29a1bd1d10624a4e84694a15a50a5a4844c8c5)
(br 88
(k 3 6 0x165344ad222968a5)
(br 136
(k 4 11 0x25a354315192fe13c2f91d27a45447955)
(br 171
(k 6 17 0xbb9452b24ecaf93d11f4d498847cb744c205251254e40f28f93b09d575210a88fe42847cd12423156f1252624848991e14111e9c95111f4843f8b92da5143451535505)
(br 130
(k 8 28 0x8f0a305d0da20422515344a09310ea0c89a2454a32349c8474c52853f0d15bc4fd3b23248448868a2621412528d3f22a5dca993b1125bc909192ce44cd504948f23a4c53f28221c4892d2420bc9d0b70fe16e4692510e1d4a713f24a344b79510854749095a27a4e44b93511a12a9295e22a528146284af88b4fd43066494494968a51222749a906234b38ad15e4ec899212e4378314969460a3344b08991164d4a8abe224578a50a31253149d0794541a29695a10a67c9a9412ca224988ad0aa2754d10916ea38968da15a28c28d091324a4b58892622944e88324428c968418652543786895a2124e88489d4944a59f1326a84489d15a2bc4886a8c64645085096e90817c910849aa67c508a5187344a987515a518a6ad216e928569162bc2dc7f4fd1f)
(k 7 19 0xc550c3888b14e2e44fd2516d2a42692d1228c94108a90a23c11e469525941e52108d15212e2e45792223c908344471222947909159425c954b40c2a09792662148904292d0992a4909a7464bd8235411328f9652ce23c83068a1222cb18752764948a9452524845d05b9a221c8995510220c448991bcd517b28414625c8c8854b492a3a0d51724743689d0f259444a3e44c9089718a2c64ec8e8d1454ad10922a4d43793115e28539))))))
(br 84
(br 112
(k 1 0 0x0)
(br 100
(k 8 24 0xda5441871f4ba9690824fcbca9a09f1f43495912628c712a22da2051514d4e449c5f47d4244951f3143149d0a32845544d9334c44452d09523429c8a81c52d5b48592729a584484c515f2c6654b098127653d6b053a668993111550424229c9693312a2344299e0eab49370539264fd4f09757c4c48f91614e4384c48b26c10e274429164f80f28888d06eb6857ca306652c9b87913a29ca78d229e1468f8cf4c4531210b61363384f8f222c9f97925a2747d494ad12546409528c4fa4a5288f840a4a17c8889128219450c6d08224aaa88d25a171494a09692ae244a89610da3881449f27e47cc082d2b43151309998a1c4968518439261c4ad15f1ac5313325a8c818a4f9165082f84e92d27c1f871184d5)
(k 8 35 0x11a11604f8e60f83088b2bc3f9424dc3385f11211a3183f8b60fc1725094616e4b4a78632761d43694d13a1fc1f8a0946418968d6045a324dca795122a2143a82914a9689d29a38828c8b24c2747909f9332ae3091e13d0612e4a69550fe5092a1392dc9687129a2244e8790da53c453549884180a641a321844387f2ae49ca791f0f225a4786b354498469162144a84695e274c49314940ea11a6a88506e2442d87924223c51a5a5689293d047d335342d86310623c3f942114a796d13a6285184098a55c4e8a11f427e1726a86b0c622c4988911e28c8d4240f21851911e4d86293215a5384699e01f9aa4444cc3e8be20c899392da1c407e22a9f84c87d21650c3589327d374942649f8751125682220b93d072454168d52329b9932fe11c1322b54317c8b09089d0fca6927216a787f19e2664948f1150ca4956b133284c514e4244694125a4b84649f19e23cb687d23e424b1)))
(br 92
(br 78
(k 7 30 0x9fa4a4dc9a9572a25855d1255dcb68510b0aba648910aba6ac0892a7620aa0852a7a2ba9988ea622b43244c57116227650935106244a88e14b4a28929312ae265270710c25149993523a4b45889128e284108648648988ca4d5050a120a3f89910ea189fa4e505090910e2314b08832a2385150af9153249b9512c24244193d1321c4569a2286908af28c4148d)
(br 132
(k 7 27 0x1d4a092d12a0b718a8f8125251222148a94528252450d2d05e9f8af0c90714b48e8508aa24aaa915292514215210834a4a08fe4d410a4d4b685f28e4549489f12a4b543282244388ca4c40fa508af13e4fc9899b05e21c9aa7a07d1c43098d1124542151d2da484a39292824d46282dca10aa9e9310b41944188110a56caa8b0a4a0fa8a896a8e2829094529216c488c5355050954cc355270d522a4749893d24a3694653c4948d08524e53d11)
(br 54
(k 6 29 0x6a935143444b090b2524844f8c52264c42886a9061f45893d24a1153546288926a4c428d512c218aae851cc950c4dd1127a2c490a324742766492a192454ad29e33c0d520ca32dc5386492226428ca10459aa2648d)
(k 8 26 0x25a25a8895128a428511110772843587126244c4c9212324884287d584444ad09111114c568b72d225453a2a4743545ba4a0fc47c47c23e4fc7d27aa19312ea829250ba8ca6ac5149090610a5084f46119c51424aa2a7a0aa22a5149394721458afa27a33b3210ab58c0b0e0fab6a320faa88ba99227a4a8ac8929352828a8928ba59c9492716251c564b6a3e1a2414415150ea494a09aa28447d214b41941fca10a224a4196b121324a898a11619c9e822a8ca7e51c9392112747c852da3256109f91f2143451512a51cb089f1068e85144f43e882837314614841163ea2a20a9295155c26a29c70a8649c6a9212b42b41428f81ea2a264989512325b927106488a187f25a15a4f9672ae285110852bca3))))
(br 69
(k 7 38 0x689312c255c3e92528a8284711a1044287510e1444094620c508d5212484338712825349691102222a8828894741b4c526220a90842a5a2422549d0ea648948753541e52715e5183a89d13e43852a8203890e294a326c324a111a5689911e0f267851cc929c378629c2244a7897)
(br 83
(k 6 31 0x15a414949212124f49382728e91528a6489110a4a4939090952dc46a7e2bc4787f28c378830679270c642c9089d2b43296f0b61d43891127a4dc438850de222588830fe11a5b88f13e53c3ea5a16e50846a3229455ce1)
(br 112
(k 6 26 0xa1838a7e4ec468ad10a59c939450fe5bc2b54d28255c9b9212622bc4782752713e4dc9f88d24296851a0a2868c89114a53c4fccf)
(br 104
(br 78
(k 5 18 0x2045895f0fe0fe528a10e22bc3782b4c94dc23e64a821d44388f10644c4c897)
(br 88
(k 5 13 0x234c913947447d2d22223c579461f43a8468a115a23cab94a0a54fc8f8992228c895)
(k 8 31 0xf29689e88fa5a23caf9412ae16e9485f0ca2b29b9311324ed050c55142dd110794944b81372d258c9894b5346f0e6514a393f2ea28cb096e53c4786a9270969aa4dc3487d0e68f8a326223c8882dd2d0e65691d0f2424a112624e4b84dd05494448829321d4af096a3e6482dc3295728a4a43a8c52264ec9e89341418a23e2bc6d2824b42a94626c3190b1222dcad11e0c513647499887226244478630ea5692e03893747d4d12e24c4490b28a4ec4d8de8a820aa296e15e4884298a8c84249522a55c43881132244454cf1124c49c91123a418628912324ec1840f68f98a55c47d5f06d5bc3f862aa224c15c9111f2148c9452768280e2489411068291d24e4649689533c4489711e3248d0c923a4642766491924e2768e8aa1f4188af11a1062344d89311e4e44ba5a26428c6295a2ae4e44b8ad1aa4894f08f284a5)))
(br 167
(k 1 0 0x0)
(br 76
(k 6 24 0x10a274651374e425d1112a23e509090d511a2144a9090fa20d25063d092424cc948b1142354a68853142ee284948851aa534c52924cc9e9315744149491f4e49d94524e4455709f1ec57946504488ad)
(br 88
(k 6 30 0x33d250ea4845697311d50caf9472921b4a894509aa964e846a6e2be528b4a762429694d0ad444c928c27e62a322422b49b93d2324b44689ba8a4244c48e93a2722b4a54cc4948f1192dc242518fa25437891)
(br 75
(k 5 17 0x9992723a1a4988372725689c94a2449689292d2a2648a12821bc8489d)
(k 8 35 0x13a11a0511c4c396b13a4e4892f211a2d86515d294348c927682945044a3e2124c49d92950c9394526ea8820c89484a698a0b72a21743e86511a534678894149527a27e16e8f92924e4dc3e942204a310a4444794125a06289684b5252143c8670da0164e8a613a9f9922845794626c3e88f16e56820ab0946544408cf2621c45094d25a23ca091146437828c5044686f24e514889211069295527a4cc4285049d10a184888909362923189ead24e44f5451494dc1cc9f82513caa8a0ada2424f49492725a5b4b59552925194225a328585250fa27c8a94526a4f4a688524e4449998a1a413a4e50528a4449a93324e4dc8909092d22a225334642045088913a234a502a9424b4ad2dc13a1e4ad13e1b4428a12321849f909324d5009528c4393947c948712f25743291124249c5293315a13902e5ac298de1fc5ac6111220ca12dcd526246491)))))))))))))
(br 103
(br 90
(br 91
(br 146
(k 6 17 0xfa1a53f23e8e83491d13a8984ea6223a8289791f57ca08414c52b447456a4e23e9686895e2aaab83151f15f4fc8e9452869c8a9)
(br 112
(k 4 13 0xfe4a95b2ce29cab97715a0ee5782da8e20c4b963)
(br 143
(k 7 22 0x9112f16d18a344a1865534bc98f13a5d4b0a3a1229c98b03e55c4148e8a31156149693106e2a44c857942505090469a23142bc4b45796d21259d4d2c24e44ea3aac850d1d49c304475090ee0dc988af25a1426885792a5fc5909512223a6592134655c8a97f15250c9a96d1065685686895e0e6418910d157c1ec3724e2a513)
(k 8 31 0x5341a2464b0a861cc465772b259c50d471474145853311d4548591b0a695e1545888115225c5093f0f22748592f2360bc5396326a9388515a3e9410d107f2bd31131524af89893f10526a3e8a6a8a454908a38d211d1f53314d54c0fa504508a751d1b0c51a297807c8d17c4146086f2bc5152715289841a12113314348a925a49ca495f23a50d390c555c2b6938ab25220c2d9532964ccbb96b2ce5fca39392c6274aa92f12d5140fa2582f8ab50c1dd2f36e2863f860a360c14b59d20a28e988851272b44fd690d14e51d12d42c3455f2421314144e96b2a6484aa92725e8984b44fd293449c9712328a868a1255c91))))
(br 147
(br 110
(k 5 11 0x4c4ad2721464951f10a27e58ca388e95aa185693928611c53131584ad829d932bc47519)
(br 76
(k 4 15 0x4949795f0fe25c5191b272534a195728a31484891)
(br 98
(k 6 14 0x1a22e48d913286146558652ea484a298d2e214544c5a51d26a4e4ab92f2862e49885d1466482b5132123055f)
(br 75
(k 6 20 0x11d26a4e40b851cc15341ec5d01c9824d48592514e9693107b02f4948c9211124e4b38472862328e92d14e05cc913151429c8e8472145195702a8692724743586511292a1223a24a9693128a4d4af)
(k 8 30 0x28468a5a44c4889688f8ea44c48a3655c2e49ca6a09d1652363444289513a968a4a522365c9212bc1b837a2610b11d2f11f2262d896a6a226418899560de48829a3a08d495572b42ac15a61cb911c51a861720592e52529c17250459d132b4ab9212864e48488b12212521249957286244c10ba57c5199224a0af4b49a95709e70c518ab2522ea899912fa484ad4c450c1a220ca494312a244c7a3a31e5c9812ea5e4929826348d97119216c90a3215618215e689461f42ad3511d4bc4bd631224c458d4307346c5711d064a4a42a8a0fa0a71648f9190a094e9688b14208e2797250ca69452724248e8b090a0d39932862144711ac39132322540b88b3044b453a6a24a3f829c508fa1cc6f1190c1424a30a92444955f12515c7b)))))
(br 83
(k 7 24 0xc946422ccb12e27c419672ae24450d4f2721350f65c8972b42b45c919344b193b1411130c42f9191021e43089296224a2085c8d215aab85ca7615a688588d12448d0910f611329e8d8911265c93913e13e22d872765483d89742c33650c9a8911562844197244c8511b29e12e658d111b42c4191d2ce4e4a389142425c5c86f2bc42ca3020ca34644596313a2144950b2124ec549ba23a1ece1)
(br 81
(k 6 23 0x1e93151d1d3148591525a15c424e3a4a5bc20d572823245783e95212eaf857a5e28ab3825c7d464a184b497083494475192ae50c8591f34447cdd)
(br 75
(br 171
(k 5 17 0x60b2e59c1554ed092d2414a4979266504bd90b53ca38ad2862166e8e1)
(br 163
(k 7 24 0x5687d23432d190c64a4549390730732b4988cb3142c45d1290fa6089a9412851315d50c474a198f2624e4a795f1526a4a092226a3152111d4b4b8846cc542457c9a90a2824646894520a4e49895e23a2b4e10e126411cdd)
(k 8 33 0x32e4cd1308e398853264b40b97f4fc4e5432a61ba4548290b2a64cc9095f2264883754307e494afa961228d82851b28659d3b0658c51ba9f8689822ce3d86285e284bfa1213b13b232c38370e63753f2ee5ec3f88dad65049693329a32caf90b2ce4c45fd4306e9314fc0dc414c50fe4a4a29352620bca089f1060e65680d265a7eb194b11206c85a4a68cb588aa664ec1f9670cb50c27d1911c7d1c211d4649c84691913a5044a8688a21a42e8850c620458899112928dd2924c4b390b1c257811d436bc3b80c13143ea269289915f20a99865af22264e56b2964ec4888993946c4756725a0694e44e4cb26a4eca089924aa18398c508e28496a9214b25a5d4a493947448a62113554509311ba9086ea160c13143e8c38c187218ab68650f620d250cb182858912ce375090aa9792ce244688a1304af1433854f)))
(br 59
(k 8 29 0x25e4544693526650c3e897a3a928e11152825795b16f5248290925a4a44953127259c1155552f20a0fc4fa262868591923609113e54c298430de53470909262bb8af91b2ae0ecac97f0a618c070c122c96862a7250c2bd1d15720c8985589959c2d89309f2ae27255c9691d6dc1786e13d1f09f3244bc565152fe5bcaf9092525244883fa2622ab385ca164b48d95b17750c8c99613e3d85787b09e4e420c578a58a6a328e9822364bcb193921296865a62236828dd0c13142bc8509f50c458078b638547)
(k 8 36 0x13c5c95a3842598b27653c8491922626453db707e2129c82d84e09e2984f8e12162a4a79192261ac4a89917416da732e2bea182b0ad23a66c2e51306e2549c8c510c06e13c97a3e5148e93b0d63848990a09f51c8c913286bb89104291a57823e568c51924e4848e151cad8dd2264642e8579322544888313e3982b4a1a8e3147095f21644c8c8650d620c13aa3a6a2c42824983718a1a4bb92d2be42ca18852844c895122454c10de1fc458ab09f182234ae8dd26292812a5c8ae1cca29192622c41f5090f61163a84b1122841f84f0de17c4c8ad2264744884695e6584491925e15d67)))))))
(br 96
(br 140
(k 6 24 0x1130ac8c0a6aa38c194d226266689114742849e8b959c25d5f05ca3a93829a8eaba5e49d8d12224183e84745b9271964ed694fc4cd812fe13cba8770da484afa4a1728a98a4b4578910b738464887)
(k 8 24 0x47c508564a7a962848d0631724d527050c971965694f11e5544593316e564870b70ad2aa9688fa9e584a485ba4a05b146a592e484398524ad2442dcbb92110e8a89512d2b62553317729e47c5b88714251c9387310668a3a27610e93abe2960da2d28e84395753cb588ea662862f8a199624e5188ea921145b4ab2b4459151221ccc9053c659112be4e4c52ae244ab2ce49ca38a11928485c88f88ea9e58cac93b06e17c9795624a939474f423e2ac4c8775a45b89693a5ec998972c6266a184292223e9095f09993d25c2f8532d64ec8494911e1f45491f1724bd4f12d4fc4ed57384072594948552ae4849995149c4a9150253243249d12751c478b72b2554848a11c2a08b388709709091a46c8591509749c4cd252760ce709354b4ad15657825d1507d29e6484727a4bc2b87707d474a392716e31513))
(br 84
(br 112
(k 4 13 0x21d1f2dc4b8b12c24244785f14e264a1895)
(br 110
(k 6 13 0x4888f8af4e4928488a71672accb1252b4b1865a1621c494b914331414e92852d1f11f28ccb0ab50caf8538cb46428c8708e24a4b88595a44cc9)
(br 72
(k 5 15 0x5c85693110a2bd050ad53c29d3b0c208faae5ca120fa8989723226458927)
(br 85
(k 6 24 0x3e99211e21451899222534c512a2749793b55c8992d1612a24c48a92927652c5192113a444a091925a23ca192e13a25d3910949c4685f15e13e588b7)
(k 8 33 0x274b68570ce484c526259c32947102504a691f04b95a01ed510ba4b90928a628632325047d07d1a440a262142f82547324c2748b07d29c519922e42da47cc927251c4c88511e11cc694113a2b54b1474f455ca111513a468b70850732b44a824c56833a2622d470fe53c2625693e0d64c45cd430fe198274b495a928569311023a84e9425c80ad27c7b0b61aca893951c4787f11628d5f0cb07d2b49292e1462b48a95b2aa52c9a91927a13344d5128612e53d3104d5134cd47092a124f4a194d2ee2b51f09d48423ca10cb2e453d67315050ad29e47ca39272be52c29cb392706e4986b0a395a4f9111961fc5188b0ad11a4fc2d8a329a4950511e1264a85c9421e44b93923296846d051274c4ab91f12550c3382990a24a5186111625a9d94b28a4242842845b2e44489911e20a5b844cad4f4324952324548714d116464b106715a4bcb09250fe1b4258508ea2544e915232444af)))))
(br 98
(k 6 20 0x1091050aaa0a3e9572de11b425472dc5696710523eaf92f2765146e8ab8dd2642aca11920e6374b104fca293913a1e4a48e61a4a199293919)
(br 87
(k 8 28 0x29a11b14e5c9510ce4743793f1460851bcb194705154d25a21495474b096e8291125e20a3449d11d4c44d52511d4e45549912d2c4938829c2046c910ce2644aa3e1ccb713a16e7090b27653c9293514e51c979272422e4ad0e120a32c3f8992425149a91109d44c988b11e44cc8494126257c9d87524e2144752d15f15a18c94a2a264888a893146c8593524a4845892e16e1a28a8e14642dc7094719622c3b9610e22244b8ab14210a24a568790c25448a88e93a514658a10fe1b448a0a1c2454a29352be42c9887f0ee1c44488b1562852f2321724a88a93249c2e4b10ad5345191a24a10a4943587714e254a2892a3a18caa911051a3e9aa7214648849d250fc28c8887d212584a293110aa884e5355fcb583f93532c26a9c9110fe8988e91a0c9a4e28c49a3e4c4b684ea262444695a12a8c9ba0955dc4e87914225c9f)
(k 7 26 0x32caa91d24a25cdd04c52511e4a4509334b4aa94b2824f41549f8810f229c389ba2aa4bc94911244ad0dd5141d49a92546c2b47d07d1224d44949aa3a46c4288d1925887f0928b1125324a894b1162643e93f3750b064a8a5d44a93523a1cc439251328c8938dd48449c468d11628484a8ad45452cb704a947474a28ab10611a9f9252de57c28a5b94210653848a6212a6482128f92919650c9291515a68aae27505))))))
(br 143
(br 91
(br 142
(br 130
(k 7 23 0x2a20468fa494d914a3888907d2045d8a1942628cb0a121418a408a11765a85096f21c284999224c4968af02daee12250cd924a5740de2acc56644fc6509b13f5dd151155d45e5971965849684a8791424fcaf12529a50cb50911422d4579762fe44c2bc5a996b38a192d27ea39a20bb2444d8830e2224398cb15e1f4b096924a2744295a1a2454658832e42bce1)
(br 112
(k 5 22 0x16a9794b3164e4388b92a24a8b114216a9389d11212c4789f1362b43388704d96a21c3f93509614caf)
(br 140
(k 6 21 0x314bfa9a2d64a97129268c579332d4528711562ec659790a501887f5342c9751765a86d07b234a8879344244528670e223c4683c98a328a6ada1a2438b9)
(k 8 32 0xae868a7e4cc578830ab304286bb95d2664bcc798a4d45e59728e4a414a1e45189110a254568b52ac418439420d91fd9716f69c3393f06e15619c9b2d61cc4e4658712c2494428b115a254af0a30ca4fcb58ad1222bc2acb52742bc21cd916a0e4d3a520b6c79470c10ad3441cc3f85f2d42595153418a558d10e22149286713e254588c115a27462c4889612250819cab26c3985595e3a21c8568ca51c8d52c18ca68f625e6648494d2ec1a2c88ae96b212a48cb15e156bc8a198d2ca19441a9a66416a21cd111a624b88688b52951502bcab3445197926a1fc418cb3123889f1492142bcad03888f11a6888706f2b45193315e6244f8852aa284418a52ec2845a962272535311495b44ea5a0ca0732aa6297107b30452d2924e5a8328e24b44b4910a3454bc85090e18a568969252bc364bb5a425e4b4569562349288307d0a5424689690e6244418af07e5849289d304b9))))
(br 112
(k 5 17 0xa3a0aa692f2c255c3396d1722749e8ad04315a554c526a21c4f8a9)
(br 132
(br 130
(k 8 28 0x4a9461dc9111a4f4b084891e19c2249d0e61c43449b0429a25548991b2ae5848a9411aa4849496d36428c8324a4c40e61dc4a943136a394b0fe23caf86f09527a418ab2666282ae3892126650cd92624942c86d29a2144a89b12245499048976344a50429763142447309a4b444d4d0e20ba4a85d94a21c3e89d28250862cd90e62043c89106289623c9d28e2945089b2261aa46c9f94728611c629252ec9f07d0da254344a495d09a4844d929554b089d24a51c5544a96d1e43984709527c2548d1554f4449311422645295e29213e9e8af2624b46886732c07131420ca51120fa4089510a326489331a2518cb2862745097212d524988a31325846c8c513127c928cb13a13a4b4bb2d4089494bc98513a23ca88ab3542345c88910a5f43eaaa4c49e8a11762d4a9)
(k 8 36 0x1550810a692a0faaa9825c4948631521494b48a8691121542d8489361cc5286d146234899253444c8554d5272659212d41a25a8f212c2446a9152e25449084b2c244c9296d18221c578a911e2944c95d0d51c44e86f2d2224bb09513913922a9684a97617692957344354831322a4254b50d52724489c93a1223e89699724e224ae94d1769495625a1766a85a947225411254c4304b10cb1153044d925162264114a50b20dc398af07f28c5557f216274a397203e9390e2559aa1065d82e4a58a33120fc4a8552362043d9aa2ecab9a212a4294713224a4e83694110265868ad24c4448b119c176a49313642ec5042396538e69c938aaa5a559671625fca3a7a1721f49c8892624f45292916232c6c93e11552c2c95d1aa4e49e8bb13a62820d4d2865a44b55f2c246c6584b17627c6c8b92ba264438ab2ae504a1))
(br 137
(br 130
(k 7 27 0x8d93d1b227a9f87d1365d4b695913d254b09470d90bb534b6aa2132ab84a8ad274364832aa10e2744d8ad26a1f4a692915e509310d92942bccb14713a6284dcad176524cd93326a56451c7d0ad2bc9896a0d12d46c9552e292851c8a96a284488cb2a24f86c83eaaa4f4a9057a2a5a4b9)
(k 8 26 0x36406f2bd410ad19c4495f1211f44a4448851223c91513d344d516222a5c82ac612a41569c82ac3c95f354d13045054713d1524f83049c86f1522143647f354830af13a5348a8c11a2468534a39a24ccc50c514a2b49914115627c354832722648aa6a12229a3155514d26a2c8628da2c24547d09127413f354a12721b8245392bc4a88a9a24c455c5348a8e61f4909310432be628afb0626e948408850fa224af1372a44c8ab2b4484554c51424a4988612721dc9f1392520be488990579422344aae61f4688ab304b50b527219c4f87f2e22e460853454cc51822941b96a2ae218870d52bc5c8a90ad19d5509f2752505a85a94a122cc8d12361741a24391a27c478672a216a1bc9d0871aa4a89995e0c2608dba7a51d41142314bb045441aaa32c0fa4ccc54dc2b4d12be5a887156282338af08d2442d4a90b50ab494bb12718a51d3d1252e569))
(br 138
(k 3 3 0x2821141f505)
(br 152
(k 7 29 0x6586c8c52ae2c43388f13e9287f25a07d364a51210ce5189684696a5d862a324f425a68a0a0a11361dc3687d11a414a894710e5545288f4b45198927a5b4418711324bc589572443649d15213e294b90a50ad27228c589472aa4a44496a1724f5050ce5444f8bb2da4845493513a234af)
(br 170
(k 3 4 0xc112224a5492d)
(br 146
(k 6 20 0x2144c8af0e219c2d4ad02c96a6885a92a20c364608d12ec3545d89d24220c8d0b51f45ca4e16a629731390835657f29627c5c505)
(k 8 35 0x1374f4b29612da52441919354a394113a4d42ac27230a64457ca4a7216458837976689474b42447d2fe182b69572c2484d18892d44f45049133a6143444d0ce1b426e68aba1e4448712fa2744696d05aa722729688d2a6a4816cb515e234a88ab14a2545495a16a122688abb22214548a311225a4a97f346294bb0a0a7a224398b50f25f4610a08a6b06afa8e2e23e89ba4229215a5a9b13460f4258590ce6444a94d2fe4f53505495a2ec9e8d128eb09aa15927e969673265a4be96514a624ba9532ba5445489d2da50c609612fe55c9093d5e413d282674469534dcd54cc1470ab2ec518af1361ecba96d1aa9696a19c9e9334641364b48c9a32ae2245696a418a38ad2322944189d2e44f48c85a9562ecc549c3454b0ae92d1526a89511a114a497f0913446296113a8282b48c8bb31499)))))))))
(br 147
(k 8 40 0x688204ad12d1f43f88b122214204a112a2251b1251292b44a88928c28cb92325a80a361c459852f226c3e9192626452d0be2365c89522654cb08912d54709ba9a5745c9321393557f0929aa52887091172468569210c21c44a8a12a212cbfa6a19c5c4ab0ab4f44e51d1c23622b4998770fa26c5c8952425849a824cad26a0ea5089912a5844d8b92d43548d0990ea21c4685a8c195ac392112254d4702395a5e44a89b132235250a116d11a5449993d2c2494ad4744e4ab0d124a4f57f0d112d2b46715f2f6475193042726894737428c608671325fc9a9211c22445c829a3a5895e20c628a1898a4a4e43e8d112a284214ad0de2c428c9d3246c83797b27e53c899330dd464508c916a16c2825795625aa98991060fc3d8a32ae50cbb)
(br 87
(br 155
(k 7 27 0x52c17d1b2a621c218a127e968953125fc5494105a8d127e2a51b414a884f95d4d49e93313a25216a4bc8da6a2a4554912665442d5151125c45288aa7a274455050b493668a2626a5345a9ba0d518205c38a6a4f45486a9212846895111a3749997f14611a3392d08e5dcad06a8a926665a7205c93eac96d1332a4909151824e52508c89b344a888d09796a5c93520a48426c21c829964d49095111a5689d1052a5310dd24a1ba494d12c4304e1)
(br 163
(k 8 21 0x1392360ee0ea2344882ba3a6089f15a264b513a29a828670b697252450850a261721423b96a2b40ee5a9a20ce3c85aa9e15a438a0a326a8a585a866588519193744e45492108d4b44e4d526a414a791314b01619c9791329e09c1b9352e44c45495f284cb031866374bb0a909091d304989594b44b4bb0c22646a90912d34409f284d515a5a451931212a089d1624642da2b43e9292be4e4d50ad474a086a9422246888ea322be9a9310a613557d1311d0ea136b683d15a264989965a86586aaa22345489d21224c544d137447)
(k 8 26 0x414cb2e48c95117614a60852a8248442d2d0c12a44e8b11c20754cca58a31415dcd513546c978608a6a3a354b517714f304528b527a6dccb9292625fc9785a919474a596b17648868865aee384588a496a9c89c91d11d24a3046a94f1221962391b272438b9a5e52c571551aa26a9c9ba4fc2d42acd50aa96a899191c24c4156439792e42d4529191c244c5ca3a0ee11c8c8439724744c9762aa2d4dd09c9ba0de138b92ee1ba234389aa1ba2e51d32c2ecaa94d11e32c2e4d11c22d49891d4140580d63b89b3045d8470ae2ac828dd1962193f07d0de2244c854a124749c89c91d3443549caf60954754b11d464988e10d1374588ce16a2e4344dd20a3849d59c32c11932cab03f9968492f27e52c4d9aa0cc8993123a2a46e8a50161bc708b116a4f865846a5a4e44d9351054c41e51d12128404953c4988125226c858b94b49a982182234e11ba2d4ad)))
(br 96
(k 1 0 0x0)
(br 93
(k 8 35 0x10e8e8998468712e46c8b129e3250906e23c6288b132135325470ab44c98822c872de4bc9f95f28eb98a78339464bcaa9150d515620a4c88544c3c88f1054c43b85355c20a147414670be5c87911e4740b1052841565ca5a28e8c80f68d86123a4c497925146204b910a4644a96a374082ae65c95f11e465470cc9f01ac9f2244287b18a13e338438670f6148370160cc2988b1052649691916a344508950be23c7f0d525e46c4c80b06e51c9103e16c27c6f14a2b441967)
(br 104
(k 1 0 0x0)
(br 106
(br 137
(k 6 30 0x1364dcb52f61470b95d42a51b0ee4242f8dd2d4471475cc659330e2314374670a92ac528570831cc2d4849391fc4dc648332442b4870dd2749f10916a3144e8b92143784f91e61cb38d9)
(br 167
(k 7 37 0x1796a524b096f2964f4bb8892ba4844687f2ae4fca885449f5c43e9722143c828e4f83111a5c9ab10a524a69534249c8278a93242a49912a0b92d4ad0142a196aa392f0e61fc9b0ab36427ca50b916a48820ca593e498438a932c21c9d0c523c37967)
(k 8 39 0x831724f49a94d0c61d4aa96b0a61f44c87718a5745689313a4cc5a8649770a61f43a8992aa2825a8711425d44e92d35e66c488931fc2b46f04712f2524b49c93327e264c397b24250c565352d4478951122be50823a321c4374a90dd21411c3b98a2121dc4289615f0cc9115f17c4246f0424a35dc549560565215dcb91874b5371770fa4dccb0ab055905192bb94b27a4b48c88d2e42f8330e61529b86f19c2e4ad0534dd25a4f4a926e2844245aab21375644897319219c1994b28c08e84a7e0e25685a89e32c5ec732bea381f94a012d0911c8a92d28e4dc418910290c220ca92e44a8a10a62b44c88521c2acd912f0b54244893724a1724398b2ee4f45687d0de1fc6c93616a1cc3744b2749f09c82a52d2aa5746590e5193d0fa4bc058c50de23c4e8ad04e5dd67)))
(br 86
(k 7 27 0x2a8c91522342e45449c96913223644cb54dc9e92d1461461bc588b5374214a51374542e46e93a08e284949132a21e44389d47420a2851311a274518a523a39809b2d4c92424595f2960cc378ab10a294898dd26632cb787309e55d4f05c58522a294628b14745a8731321bcaf93d2824dc5a4a0a6a494d90d926e7093e23cb3891)
(br 59
(k 7 31 0x3244ea4a284a893925a2c4a393709d1b2173474448831191cc5894d27a1bc2947d0f22749685a94d374294d906e91520a2044187f1623645a95713abb9561734148ea8e0fa2e4968a564ca30ab236294850c921c7091327c44c629431ec55cbb86ea6e1e44e8831c244c4389915649862ace1724888b0bb90a4d88f)
(br 35
(k 7 25 0x424c53162d44dc5a9252728994f04c8fa51cdd06728c4393e082855a624245a94f2362124298a18a5191925a3744393eaa83e821d252da53c8c8494cb374988932a4a9862946364364b112526cc90a3474398e105dc5a87f0ce274c50a34543d94f25a18a8993d11a1131462845a95122a3e93d25a53c4e98b2a46e93e26e4d88495522a1b49e89b11a1d4499432644385aa3a214b90d91ba3846f0a3913136464c51b21ba274b123c26567)
(br 78
(k 5 25 0x10931423272214af91323609c178e114a1e4358831b24f8931621bc27cab14223c4d8b5)
(br 67
(k 5 14 0x2a43e88d2b2518a11af1251562a43e99253cdd1361566c89512623c70899)
(br 55
(k 4 9 0x16a44c9e92d11a2140792c4a3374478e1)
(br 72
(k 4 11 0xcb04c56532ca9236454828b51c2264374b9)
(k 8 32 0x588484b49750e2464a893d2e44c91323a4b46e851a2a2ee6590909298a2be64a721ba32cab14b1ba1ba20c9f88d25a4f4a685310a1cc4d86e9325048986285ca4a454534dd132658e14dca903728e44ca688d2a24e4428a51521526583e885152648570a9454a592d31653c84a360333148f02e4570a62c46491329e4244c8dd0961ac3d8892be658ab00e234b791b098a6e374670991cc1f42b96a18a4787909c3245a89527a2ac4144f5310f62acc51c24948a9b24f87f14b0a32723385c8ab1ba07d3745286e9090dd4c4c52be52c589524e4286558559ba57c5fd4d11a648398ed9565344ca2a0b914a2ac572d49f041aeea3841b3e1464e45594122a2845290523c2946e90511e1d43246ea721cd8b0b49792424e49a96d1ba5343886b0e623c9f2365cc27cb50f6a7815c5a820d77324af9474249b9b228e09ba0a6294116a3749c85a8e651c1995f27c414a51b2898e155c15223ca30b54e567)))))))))))))))
(br 91
(br 147
(br 150
(k 8 30 0x1832d48c8355432722369b91114928e17c3baf22a4164b11061c49115a2ec5254114e163336a199333e56c4189714a5d4af8af15a0912bc588a711a19c518831762951b28e10229cb88b10ba234c086909726cb694528e354ba8a514d20d191374e46745f0ad444d102364884ba1242cd12d49c8831523f89c8bb14e42460a7a1aa9786893714e20cb918f05daf267ca298d0fe4e46a98f15e2ca4a09b8304af937534b69454649125e4948496a1223f8ad27a28c5489d14e2e47d0b783793f50cb525e25c4bc9f982182588870d12bc2865a9762e42d49d0a72b441a3a08c84894226ca990928a42d6f17251c9f9a24449282c4514e42d4a313920c2ac3f91a0af5347d10e2a44ea6215e4bce1)
(br 151
(k 6 24 0x149014d5b4c399d152948d913a234a493531a899aa51c708b914e20d410734f459cd79c526a4f4a388315a55cc513d49449531)
(br 140
(k 6 18 0x11d1760de09ead262a7e494294bb2821766a9333042ecaf0e11fc385211250c50d10febf8bbade51c57860ada27e53a3a46c4955f2422ec708d52d45482ba6087f2d4b49511462ec438e117244491)
(k 8 28 0xa12666a93d24a544a19311c21cc429214dc5c95a0b5236485370b60dc2d4730ad13c6896726250ca698f58c2b4671355bc0ad2224e8b11725e4708a91824c5372bca281421425a842ca4942568858a913a5f4328972429e92535416a2c87e2ce514af94a1aa3388333a50d370be4c53928e2ec3f809e95a8994218484921172272b894507d28a4fc84ac2494d509e844d3d29a569253556310651c59cbb009e5098b1561ccad2ce4ccb89471295245d90935485925242514b796a0bb4945caf221298854d4d50c7086a8ad11b244bc95128e4f46c93128642cb79a2a0857a3a2422b68e96f31e4f44f4a693524a46c859212de9b84fcb50b544c5291d2b424a484ad23444c9f91128a2be9290b21219c1b9210fe4749728e2ecc5))))
(br 155
(br 112
(k 2 3 0x27c97935)
(br 137
(k 8 24 0x4b86f1634fc539872ae44431460a5e4848309e2741426294528229c9996710e25c1f84b8de4c482a722a419caf1472e42c23e8592624f42f91129a5449c89d13d05aa7e6898a414414af1522e49095a22a05f1cc1f4b11421a43d89b2d44e8a727a4f8284284b525217c54a0a3044e94914a4848893915a22a12a60aaa2ae4bc9c8b115a9e85926227c9109d15a4449792922a1b43c83c8c227e2c88d9290ad224b49152425a82844890513cd91553123648288727a2544146f2669c85a84e87d2bc9f95615e1f51906bca12bc0864f96a2548c821a0abc81849096a1648304e96a4fc8a935156464c107b2f225e5e4b5232454419a20af2725591b2424d44183ea324bc6c8ce0af284a903f0a120a0fa8a945266464af59c0ce60919314d5)
(k 8 30 0x155414244aaa2a5244696d27a1428c9610a550d452164a48885ca4a22a9c9a22a420c9f05a89f2bc15517cbb97215e3e88111a1e45a9462722e45dc419465085c8861424b80c6bb972122cf8b52a41a25cac60a111a58caa9390f24943e88312ea290e1672bc9c9551342423e8d122a1e49f92923227c418a324a4d8aa91212228a54a862364e49793d13e4542d5631192a485929156529aa11b2849d1252c41cc23855aca60851c4149f2e43c93912e58c4ccc13145682951b2324a48885a95a16a979212de21c1b4b91052a42e49c89929a1e44b8af25a4f88d93f2442949d4c42b412246d451125793d26a4a42b52513f20c34498a7213e4a43c86725e444a898a2a22825789925221c9ea4220a3548890a1a216aaa88d45413d2443290527e46c8a8995145693a13e2bc489623046f18324a20cd397118225c9f8d517146caf855a225344d52922a24457c8727a414d9)))
(br 112
(k 6 25 0x3142540c4a307b106214b50fe13c558a113e23c4483097216ad786514e29248a3a2a29a826d1d2742de6895e2aa9e88e95a4c4548a5)
(br 158
(k 4 12 0x5592944ca2896a2a364858ad2723149891d)
(br 90
(k 8 33 0x314988d1296262a398d2c22751d2662942f228e8998d475592921444c939113514cb88e94d4d449460a82182274b695d13e58c9494b28ac28bc91d48435e628d12ce5a4a39391828585b45f32e42cab96709a264a294114d52453ade2263148e89d0b652d1515209b1a22045292104d855996c385f1253043194726a2783d86f16c5dc7f0c504f26c2f042a4a714a489492a0b6d789499613acb817c4b4554b03d9b20fa234c513a568a593e8e90b2825a5430631125d814d55468a8620c50cab2e22aaa28448f22ec8d969474b389d2725044c90b2424c4911252625785594d2f25249989d094a82929591414d48a94b2e24848594335414d495552662542b5352b25bc3551512934462849462aaa2746c93e5c4274bb15559c5e5492964e4a1abe2920816dc5388eace51c2f88ea921294756d32e214d10e646c9093913e2ec6a95910657d2d)
(k 7 24 0x4842ac244d918227c9c8608d90ba11c4f8a911a2749993510629a9c856a4a08e8a85db2e6a894a8e11ea8a261563552d0ab1822ec5694150c628bc89c98a98818a155344d909d494b0a962bc1b268a2a18a5c9672725582aa5b4d915e559972ce5848a9255c414b294ab28e2e44297929a275490d95a45d824a4cc688af52c4ab22174b4873292608a710644d1d))))))
(br 147
(br 110
(k 7 24 0x2166a8ad0a32622865c8590b9444084ad0d511c21d3704e54326e519421468587d0b92a253425c989512a4c52b624aa484d90b13b424238591421f45c8ab14a539453246889296a28a286ae93d29a1e44c8b51aa222928d146419255ac62322725393525e51c5289d21657c3e8b91321926296214614a648a127a22c424b91361ec3a8791624e4968ad0c6244438a71a28e86886aa22474af)
(br 98
(k 1 0 0x0)
(br 87
(br 112
(k 5 18 0x16a2b42b4c111219c5ca3a4bccc945262464a08a71322949a909)
(k 8 33 0x29e14a688949025a85a86f0ea2545088124443a5a2641ac969792925bc0c1494b50e22a43696158ccd98d2baa083a93a1825887f46c16285925066294a494651c0850a6488a109e66c4398d0a55c4389992ea29c88a5a8c85a81d4c14948c9112e462d7f10b4bc4fc671252340729b92d2729a8529761352d51309c96a558a3a8a10b2b53d044d4d08e9b816a8d88114a21c469334dc559421f45c91121248444c8592f4f44f59d16733a5248d937222b189ea8e1429a82d4aea6e2ac4b97507e14c3599325e504a790904b94253d1b4b45d88d8a693d32e2344e9772764d4b79512224852f1764fc5194f25a5fc3a89762c2822854d1724f496a320970fa1dcb51362e4c38ab2fe464338a311a4dd25354274309592ca58c8489b0968972b52510e4a4a38910ea284338a91625f45594514a2649793d26a465310b38a1292244538b908a58c9096a25c3894f27a5e43389d1764e4979112362b51d))
(k 8 30 0x13105197625cbf96127a2c4b491947409f97113f1d4a699220c7b25e8d8911c225a6884b45901bcbf9925a4a39360cc2f85b17622416cb950c5084b484a7e988d912f5044c53504da329b84d91d5bc7087d28cb50850c94b4c19351a2a78648ce0c92947105a497a4a282bc8899214dca896727264842a862949488712203253929a9fa1653d2d08994310e294c95bc44cab04d8c91222343e88714a1d442a5a8e8e1021cb4a9e9291d226244d911b2422543a8851414d4b394d1222944b86f1b20de8e9761769e89693711d364898e11222e4b12b413a2c485892a5e5bc4bd2d10a244324d1096a9e5c95a2843f91944446499))))
(br 93
(k 5 20 0x2ad1559cbb94f14e4746e9052bc988c52864642d88308e55c43897)
(br 108
(k 1 0 0x0)
(br 87
(br 75
(k 2 2 0x9291d)
(br 83
(k 6 20 0x98a161422942c4b52724bc9d8ad24a11932d1d0fe24a469332126e8a908ea5e44c8c9112365c89d0d1454828e1)
(br 159
(k 6 20 0x4cc4bc8e95f08526e8c93314a658571c223a464b91821370ae28c6a88e464b524a232968a8a522ce8491b20a42c44d15)
(br 151
(k 8 25 0x14559c51c6e93d13a53ca89aa5dc988608dd4744754b1474d49091b216156928928d5050a264a48d921136252374c388ea383ba160eeb395f1c25a89c89f090aaa27c858d526a504b523a2b49ea2a22a3849c95514a65c4e8b129246c908dd16a53c9291d4b45dc3885a8ad08d5dc90855922658b1ace145455390689352d4770b52742189f1524f4508a50be2a2244948444a15145b48889d152899211211bc284710a14f4244950b51e49283ea2a2aa0b942c913441729091515d4ec454b52924f44a84d9a22be5b44e93d44c10ca12ac58d671410da54442cb509b59d3909a93924a11cb5216484a89672b4d51112622a29c93d11a2a49292d374374489391725882da4f9892624e4ab26a2a26e86f08642c671c21aa0a78b50de1e49b2426a85c91a2944f4772162544b4af942488aaa6a22a92844ca796a238354912162845909115259d3909a86e284ad0ab272338e130537)
(k 6 31 0x9151c3687915258c9a9752aa27c4c5611472a69c8a893969cc98a3ad6222a589d0b52b44288f14661c4dcd51724ec9685884e9729282a4cb24a2844e8ad2aa232689395dc5446a92d24a99859ccb47451d09)))))
(br 90
(k 7 23 0x18a84851a162e49ba4a5049c84b90b13544cd50b101726a93e928611a259d6346425c8c892a624cc9796715c4883549793e3454703c9468e86a95a1191dc859961969682392509116c4b87f1564241a9671421f450c4dc4ba16aa88314627c9c88c85cccb34e59cb793950c568972fe2a6a39350ee5a451a3a4cc4742188313e51c9c93315a5bc4ea5e15a5c842a762a4a7)
(br 104
(k 1 0 0x0)
(br 83
(k 7 33 0x8916261c2c96321251c9f8370d21f4458470b62344f8952322945095128a1464fc569190da4bca88952aa224509330ea2628888c9722942a4b1324444910b11728e854932222106569870b255423a721923f826e889464244892e1464449d13923c428ab)
(k 8 31 0x1fc49444d3712532ca39330f214c4593e1d4aa95d25a13744cc91221bc2ac32cb1054a6e628628de1fcb3a3224a3b86587f4e41525cc8595f55d091092e259d1d0ab1228885494208c8ae6287910a2445589926e324a50a321255ca79131374946593521651c8e89921c2a418a54a324e45095722223c428264a92822848893927c458ab82a4315312c251885112444a789910242d2528e848912264b8504849130c518420d512a43a955272284488772226a813e848c94949a9412a24b4488a11624449d096a161fcb395726618a15555c3ba4a4f5090a35fc4b52f09f9924e864a3258c2a5470d52444b51d2265c8c3828c6593d36e69c589874b44f97f2c69297727e59ca3957272504a79330b9214978910792164e848a3a2628989908e23cad)))))))))))))
(br 106
(k 1 0 0x0)
(br 141
(k 1 0 0x0)
(br 146
(k 1 0 0x0)
(br 112
(br 130
(br 103
(br 136
(br 139
(k 7 29 0x9d25a5c444828a13aad95260ca78592b45c4b918a2247b2ba5645545715b52c2d54914315e6b86292219a8c898a46246a88a5a42286bc85683d96a2bd351b20ad25ac48b51ae15cb09590e25e453d232325249a8811b29e8ad91316950cc594f10a52cb09991b214eac86b8ae5e46295d2a252452d3d2aa4848caca26a3645dd6f2421fc4c56b2ae24c9199225a2aa98971332524a28989454f4ac9232a24d539)
(k 8 32 0x2d458c152b5a5a63cc18c78b8aee32c5589732621abf84b92d5145dd6f4cc172c48d74e44252314355d4f13d66c0a71eca28530ceb889511e304165515311315a423cd116944cc28548da3142d53d0adaca214b3a66164514892b45c54913d5640ad25d315fc3055516927aab8b78a72aa5249115707d1132ca4e94e59c6296130a554ae9921452b414ea2a5a554a495d13123cd70b527a5145bd6153451466a3254469ccc9492a23149e9194e4274a2abe2de15a538bfb0258c84a460671a4545570af25c4f9560d95dd354fc2de9998333657c479912da614b58d12aa5149699714f48c5b8a714f4d521))
(br 101
(br 108
(k 7 26 0xab99258cae87511a59c3b93929621ca19170a393a45cb596d0ba50cb90fa44c4e4a3a6615d2e48f12e27c1065c8a793e45c4ba4207951c8f9171922544ba322468685089f4f44e48990923e2724b97712355c48d1714f22e46521133434c108f956464a7)
(br 96
(k 7 20 0x2b45288e84646d0674cc1c89711e4f51309cac6918ba8ca27a11e919770e6ab88eaf6a388ea5a14a9088c88912a4841b84cd1d1594649192125c2048b09723c224a912335c04350cd727244c998ab2e4c5a9e15635c10a5592e584af055d3d2ac849752961ec8c89f09f08e255310674b44f4989472ee27c969162bc55d332428f86284589091a194b912a1b48c89715e58456a2e099a5a266898b0a46a38af2424f50d)
(k 8 24 0x17d2c22be13a98a8a2acb984eaa62d68c845d2126aa595d2ce31a9690d09d474b189a88ba42a18a79415bc4c48fa7a22e4d49096914e9186893d4245b49e9492aa564af98f2fe434b79432ce2dd3311708d12a368a52fe424af91924229c91a7212d27a4c54526a28ab488129a58ca99092322a29089ea4657c869ae2463f85a51f28a214968c915a2bc55c45ace11eaf85ba6627c4b88ea8614328a8ea9e0a7a262b5474e423ca704ea9e84855d1f4840ad4c49aa8a484a085baae2423289a972102b48578b762c2744c53d4e425d4705f15a53855c37a3a4781ed45242504b4a5a14e64a2e25a29e9888f13e424a189994f44d6f11f2724cc9e94748ca9)))
(br 96
(br 107
(k 7 20 0x2728982a69ca2656d7d21252ca795f24255c23c8c9212ae242b78951134f45a52d15329e8ea8662c2943788d1069184496e1654e51711711e2f62625a91d2be898b4aaa23a2242c92e4242b51912d19445898906102628a9a4618a5b85f5841c44fd532bc10257427d192ce57c4296b22e2545292d2d4329410b555c45c478ad13e908a38b611e9197226255d0d)
(br 98
(k 7 18 0x2a6998a9a3a5bc2752d033a665c87709d42451d0d13d27eb081dd3348491851d6114a0eebba3e1431dc4e49087927e0ec9755c14a9f92323a1dc5c91f15c2e42e49d45c1944a91f17213a4b8a52dc0823693912e0825a91d1395fc5dc32a6612d535c71332d65dc868775e45dd9324628e4742b9232dc9089e93316e0dcb197f1720eca193f55cab)
(k 8 28 0x55c8f2ee52d312c24b451cab2662ae51d2312319445caf1332465b88b82a5172464e45baae5b4af92d2669085a833a664f8b08aba8e332aaa3e28e48c6a53343459c2d8a50ba2425a8650652acbe96d16e4344aa3203d95e584969231dc4e8b38e61924993f1524e44355709320c20c3b9392fe50c4484309e55c4f83729e55819c9523c2261229697953c2a53d1394cc988cca32484418a79135dc56ca1aae4b859d1f2e40894c448a262268c8ab10a52c9f89fa3e4cc10d102b08954c44e4a0a665ec4f5190b91562c94b16147c670ab0e620d770b9272968bb91f55c1220ce47aa691844c99a7246444d0d2ae5e4918a925a4ba8e26251cb391f2324f4299612b62743d84b0b61c4cf82448f44c44c4f0731dc2a46528606723cab84f20c23c8113f1260dc37871102254ad943172a781d91912a1228992e5dc172b086d12214caf45cad)))
(br 108
(k 1 0 0x0)
(br 91
(br 134
(k 4 15 0x2b4968570f62ac5c8951421fc9094d12e27457923)
(br 43
(k 4 13 0x34c4ccaf10615ec588f172464899232c65bc9c943)
(br 85
(k 5 11 0x14327a8e8b7a8228e9692124628648d5727223ac58af)
(k 8 34 0xde0a944c630be12c668830ca17251455ca925a2ae66865272108568b921c34caf0a098b0da544489332425249caae5acae93d2c620c2041b8479728b8cd2c22d42f90915e4b48c8a295726a21cb395f2ee4cc9692150c33499a262297d054a2e4cd6f04515e22c479550ad51cab9632725f4a196f534274a09ae02b51f1a2a287d2b2152a894d2c252c4b89155cae8cd15e59c9e90923258c9c82b5631551524e95d19a5f48c8b395e17c9e85ca6a47d1711f4b450c5c87f29a57d130ab95a998abade3d923050d610a62fe5c8b08b969c4585b296484b793a0dc2f8172899a65748494b25a22c2585b29a17d2a5172de17c8f26613abb98b139286a292316316a16aa18531064841183b1631942b4cd2965dc539330b948d571311720f6548b52668f82a44485c95aa388329a1425a88c99a19a3288f93951455d8b21c1e4d709d09d50cbd97f2ee534b196f246272a29332bd1d))))
(br 166
(k 7 27 0x15e2625548c8a132451d4327e59cb094127a27ea885aaf22a25848e9571262845584923213a369121455848508e992918a392e112484910b224215e91a72232484c50b528e898ada5a13e25cb69552f2474918a73264cc558af2861569096f2c24f41c9412a22242046525ab489f85a88529cb194f1192bc2c83b8e62424084528e668c394723c35d0d)
(k 8 32 0x51c698672a661ca896712d0a916a52d3127a23d1d2325144c44c48c94e4cca8a7e19a4cd0d06925c4646d51d10d13a545910ce24cd197f2da29caf13314521ca3abe0d316a5157527aab8668b2853aa2a28a2af251caa93d0692cab085491a16a8c8850da244a08be8cd475171512b657cb7a4213a0b25a9192aa1b4248910b54b456d350c657ca395728212e9095111e6b88e810c4f0b21bc9a88506e554b197f0a74fcb39332a28983b8e614e3384e98a0dea789f95648c6d4968a717f474af2be0a72d48baae1472d44fca730e5fca08af14a554af93e099a261ccb39452ae26a8b91d13f10c5088eaf25a88e95e4b85c87313d4fcba8674645145fcb527a56c8994709fa2652ca294e14e4888baae27ea98539062324f89734c50c4c517484152a391e9c91f)))))))
(br 107
(br 87
(k 6 21 0x4242853132ca991925a4344893b26e0c0b1266c4695314e4e98f29e918370a75545149709d294b491127e34460893)
(br 71
(k 5 24 0x5c86184e83b8cb0b20d5390be55ca182d98243441946444224b70c1424ac91913225c529690fe3453d)
(br 78
(br 159
(k 7 23 0xfe2644b50913629c3287d12a2725084b9862244b549093a1209a4c8650fa254b88849125249aa7a50418289a6218a6486087f48c1fd5728a28e2469e94129255ca2a9a18a3045694d28a50c4a89713e44d5109914648cab8ad2625c885)
(k 8 27 0x4f4b095328a1949087d21a2245085297244c969311fc5396f10a0f618a5a8990f25545c88907b2948996e25ca184253d272112ad9822de9b82868498254ca28629392a652c3c8a528a28e4a96a2129a8b92425244d50d13d22643490977292968899214dc988a727c136378992fe32ca38832125243e8c32d644c30c7912e136648a706d285510c314327213c2728e93d2a255c2125189913c2192149c4854d314305772922429a88e92127656c474b92929693126e0b0937304b796b0fe21c5089e56d170f213e528b0a1a0c13152310a1bd4f09099251c969791214e413d170a348c8691308916147413e26a7221aaf9232269e8498a316e324898b52beb584f94e2e4ad))
(k 8 28 0x1022e53117f48c3d84e5471924dc3d951286518cb0ca1bc52812d2e4990a34dc5b90915b244a789f8da10d3909f4343285b88b2041462324f96a48c21867136544498a70c34344dcb70ca2424088b0532e448d0944427c5b9371461944ca8626e2dc3f9431724482049b92d2d45384316e5443388909f434ad07921a534cb0b92422428694a07b15515c5a8990e619c4a88c926518a797219428ca508924e2e491a7e27ea98ad10214a5b8554b92424e45291312d4dc869090a316a2e4899652be2244690927a50d111374fc244b785ca4e4343d9211134f51927cc116126e5544d8930c65ac3c8991bcc505a96e3243288d18632c3787b14aa28264a78ab8e64b48e8c31362b44fc7b14219c658a509093e328a309f1861e4538a54342643d98f24e28ca78fe0e63798a51497))))
(br 139
(br 83
(k 8 24 0x4e81324e98a3253f0d92140fcad31628ea2828d3d28e478478a52824f4b705953f4e4919312b63346f0ad28e31490ade27e9b827a4889ba725548c8a94fc28cbf89d30cb48892621224e4438c31fc4c4d30ad12a2844199f2fe4e5450d92e4364568b919a4786c8b9325111511513643155b282294bc8b727a4c46999f23a19aa3a860c323ccb09d05ca6244c2e53529651c3b82314a4f42a4872ee26d571023644f5450b95845a92d26e4fd1f0ad1525ac4b87914a50c9c83388f2443f8d32422225a8c919a2e4af)
(k 8 27 0xb505fd4f28c528ad28e19d370d62a4698730fe5141fc22460844a3e135315491522645093a2b61464c5654dc2754109d30c11227469aae5b4b488326ea2811d5730223aa28a32d65749684f2225c84443d98a2f8af9471a62e4609654e4b70c536411347c418972dc888731924e4a38771464dcb08d909d3043045f32c23e28a668b90ae63d5729e28c9f8d927232c870c10ad2264dc1ba3e584508d117215c468a318614a6c91e05ba7a2d4a293a6645c93727e2b66299750c48432c9f9630ad5545a98513d5244b9771364745c88f9554c49096b14a334484c92745a49fb2e1965182e5613042c2659912da524688a15d44f47f09550caf02744495e2553d17223cb48cd2ae344508a32b651c51cc50c536493))
(br 143
(br 101
(br 91
(k 7 21 0x12a19a1eca292306a8e8710c32642464490a464275610338f61bc8c9691565841b95a2962968e97726e57c9084e95a4ccaf03295a23c3c85699aa682748b0fa1c44388f2325848487929a34455c36942b8848ca90ab28a44a8e2822b4a51372de514b0899232121194ad156282528a129c2e44746694527a5443c94d1165dcb086f0be448870ae4184488b3145845691d28e56c9f)
(k 8 31 0x27c27c6096728e56c45a4e5142195711307c3043708b15a6681fad60a3982938962dea78938a715f2b652c1b88b304a787d2d63344f08b15627c870c117c4c49188729e3f84f8ad1823782849f23c09f3249d2964849b8752622b427c8709223c9686d182618731272e41571ec4489b8de0fcbb89f29c1b83b0be1b45dd23116124528c11061cc478b91565480999924ea9a1bc45afa5bcbb9690922541b88f03da3249c68a8a27c5585f1311b45c85ad2714e266bb8095774c43246d11e2e4248572241b47506494549c7f06d15310ea6a3a10e9184492765c1924ea6e24e6083454d0fe2d65a51d2f64cc3a8c159c0fe534368490a26149685cb1a4e8a897b07f4b45395921c1b896931234cf8918ad0da668a295528259c4f91d29e5aca584933e5ec850d14243248e97749c49cc108919a29d69584af))
(br 181
(k 7 21 0x23c6086293a19c30c2accd16f30443aae1d49a9470b7142344a496926220cbf87526a51c14e5baaab08b78d114262c99157262484b90424912c2b895528e2e57d27e54c6482744c52111d15e4d45b8451861b4cd0912ac688a898a4b54d09330429ca9172568d9)
(br 100
(k 7 30 0x12731ab0a622fea38652124649995924225413e09a30c8993a59c4393f05aa4269c52923186474ad9672d251c9f8cd29c9b813ac096f10a59cb8ac22945cd3f514242408a70fc2a690aae09a304a8ada14e5595a2a22849b89915629c9509f8ab155204ad1428c9491a2242628d95343f8b9)
(br 92
(k 6 28 0x8994e5f4609a61ecb094904b2263aaae5b89b15611229c9f8a112a0dc2785f0d64843c87330c1865b91e186b68b517124c2d52d1a2314468548ba982314968b5474304990c324e3f86890e364204af)
(br 104
(k 6 16 0xa10892445344651d2e25249ea8a23ac585491d1d455d7d04499ab085298a1562943d89b10a5d4b508915e9b8ad2dc25493)
(br 96
(k 7 20 0x26e9e819c3dac223a312b896e2944755716154c27ab0a8e266bf899b321535fc584b74641dc5ba42628c9893a7a504908a393a4dc9695a25a2b48c80ee13a9a51ca095655c485375d411233812c890ca44c5a4692b4464a513755c24cab4c416e408baa6e4845595e2a42744c8a914d5648c8aba125a46c92a13e0d25699f1b22a4908952ae2bc8f)
(br 108
(k 1 0 0x0)
(br 87
(k 6 18 0x25449856a6e4b4909592125b42b51d0f25245289b07b29c338449312320dc478a12b24243c949334334538933125e48e9590f24f4a490912aaa87f)
(k 8 32 0x2460891866693a14a4c459441891147504918c30da1122acad0a51d42b51d0ad5143148e9021568c99a5b88d029d6f2c21f48e92d0b219cb49190d21d45a88d1025687f27e13a529530e669806e5694e294558c5254212ab865121224469530e6264528f609d08314434c4329c36830c274230ce0dc4195a224488f60ba3f913132124528ab2a40ad13a224be86726e2046196e6690e16a498668a509d14d1564644091d12a1eca70da0ad29ca90ea17cb71372d44990a2ae2c2067505310da2d44b4c508a28a8c8a0b3e668370f62ae61819d1910e30c4e95a13c29c991a61cc3f8a926c34c1360a72248995a21d570be1ec3f9230d32941b85b26e5b869a322345589312a2a48f07b0890992325b959292699090f219c489550a29091365b94a23c5593e0a2a9a5a94715a2125d4b088115623d1d19a264a1)))))))))
(br 71
(k 2 3 0x30c608cd)
(br 67
(k 7 30 0xcd14f2865a4a28d114d0a6a1abb94512a2e49e8bd9a22dcdf94f0fe2629c9234cc32d6349ca996b0be14d16e48c5ca4e464cb96957c57ca79631a64f82aa4b58f06e5a44995e34c6895f5840cb4f49d12653d5b0af44444457b3e36415a5ac408ab1a25153d4fcab84e432c9f1b255c4b94f49d47)
(br 159
(k 6 17 0x53848ca71b24645598b26232429cb91a653d3905194e4b85393e34429c628a2a8e1cc558b92b625c2d565282568c1)
(br 167
(k 4 10 0xcd2469984ea8615a689512d2304b5961)
(br 73
(k 6 28 0x13916f0890b93046693926e2aa989832ce4ec5295e4f53315527a4655f05795aa8853b0a2863b85392e284474d109f56cb5844ac215aab83798a51c6c87f)
(br 96
(k 7 33 0x9b81e52709618c28c6f4cc4d83d9061061464344089d076b786309644c4d8ae1225bc318621461f96309f47428c3702f8ee4f4b08b60ee4589982f8ae4b81bc4fade44c9c95b13c0ee4f81b90616c2791d06c4745a8a527226c4b88310c0be9392323a4b54708e8de51c4bace2acc515e5b85c8968908ee30c4b93d28e48d372d64643148491d12e44d6126254c750bfb0a30cb194127a4e4c195b2e621498aae1ac658ad)
(br 78
(k 8 31 0x98a22484a69574cc1eca68a50ce668911554eca089198658c9c8b7923266ad8ad84f13e504ab93514a4cc48ccb4f418a3793309e26c5a94e2be8994705349899a5684cd3114a4d48e8852be48c9c96b2a429cab2c2056aaa5049e93b2ce2544b8aaa865753316e4244e4a913d2843c99714d33427a9894a15ab096b2bc1311bc9187f2ae998a532e6148496112ead832cb715a03f9965393319254a8e14115e9e91d0a727ccf88524225c649a61922bcb513931e5048485090953465d310a327c2a4971092d4c31332be56c449720ad5343c8b921213c9c89f04f8f60ee27c890da2e44e4b52125b820ccd32c28ca512e62a4e13e48c28d5b0de2d45c84312e294d9)
(k 8 33 0xad2722a4578ad87f29a224b08cd3245a8569722ac6883798615e9e8998c527c2b4d309951c2ac8514315234d570a725c4f4bf9392ae4243c8a51165444084f9a61fc4e5472c2284334a316a28a2b8529562e414913e378a5112518388cd27a2844c8ad25a13e2953712751d0d12719a558ab8ad0cd2ac4c84931e4584f92e122328568992041fd092722465a85350d2c65544d9651022b44c9092722d45349f1652ac524aba7a102cf98f28e13e4484f92eb083c972628af2dc27cd90564af23a59cc595b2ea66c9193528258c9c96b1864f4ab86cac26fcd394713d2dc2a5370921862944088319258cab95b28e2dc5704f9b255863caf35e20c519471563445695b33e2dc9749c398b912313e2dc4486d1562b4518970e654c5c98a6585b90d1462b48c86911a54ca29410b74e4a384854d1962144693b15a4f891a2250c335130b74f55f))))))))))))
(br 134
(br 135
(br 151
(br 108
(k 8 26 0x27891182a39af0911ac99823a4e1223b8234c15b469816c770be1cc4d8b91ec147304a695a15a4a8ab0ad3149a88997f2dab08558ae484a485f0ad0ec0fa1ecad32c18a534ab262129305330fa1ec90b620c566c9906715a358a10c12c432cc32b24b8658fe2ca0eaba9af0751fcd29550ca10aa6830c7528465ca493530e2e5930ab5a44a826d47276568b78d6478b78329961ec9095309617c9d9492b21fc584ab11615a25ca10ad22432d35071196238b90b39312b43d8972b25243f88b19ccf)
(br 103
(k 8 28 0x12a28ab292912d2da5ec509753525244a97926219694894aba276c38b127419cc9068aee908969723140f61fccb95912e484af2a662c89869a765acb705696e65c449a30be5fcb68af2ce254509590c51fccd0c555c2b41dc7351c2ac629470961ec34cb72921e4ac8a11724a42f8d11964182926692d2da9d8370c61ed6f0bb8ee4f8688999964584cd4928e6149894d04fa52b4856af215ab2953056a26628a69532923d89494720c5cc8b16108b32c5f3162c24b53b19b25a578a38dfa664c4b287d2545dc18d47276ab8949412929080ee4f86718a525772aeb783289912a5cca48772dc0ce9d8194c544c2f89515e1f48905a4ab19c22cb72e4c1)
(br 98
(k 7 22 0x2956d2dc5d55728e266d785f16d4b43783293732e6bc939671af18d25a4fa8e2526bc4109b26e908ad16d08920c2f06532e3582da998630f220c4c8b2a8e338611122545248b1dc26c2a9af10c1aca3877106488b785b8ee37851c9b24e518b0aae608cb8608b4a42b78a492d51ccd1491492da5a49d937296614ab9792ca65c49c62cdf9332dab492d292949824d4ae94512d4849708513a484968b694a32c328910912647f)
(k 8 32 0xc128214a2e66ecaa9a132e5845798209732c99099254ae819cc1224568a117a25a6886097212ed78c91469983249d53414a588ea1fc5058511e0a52745088b17225c3ca6225aac92102dd6f2962b4bab0a0cb294b78d651c12e6bcc98ca6dcc384b15615a4f89b94a162939671272daa38a59370de31acb96e2bc13a328973161845787d15a5e82dc5e8af23a59c9b302448259720895bcd099315e49c568c92826bc95304172609460a5a6e484b6b2e5346154712aae85d40e45b52d274658b1292584a698228e6484497214cd28d1142575330a50a52dc4b97518632c7f01924e8af0c21fc508795d49514a0c95758d28e584ac8bd4c42765294926651c969611625d4508ea948625415142ce2269b9821dc2b49728e28e939590954c4b085e9a63246895d14229569))))
(br 101
(k 8 34 0x295312be504cb959232232584ac96718a589772d23640ab0952aa2042f98230c45891172d28bd15a13e529bf09f29a4b84f8c30ee1fc3c87317a244531429495914618a584518a11624c43b8650ea504368cf0fe8e88eaee1b2ae8b751c0c50ca4a417d8336442855ada504488bd1861f54711957cbf98723a35c5b8a515e9a81f44f8cf0fe2bce38972de2c4df8a12ba2dd2912950433cd91614d42bcd10d72ee2bd194cc29a8ea8a13151cb39450b74cccd0a3a3aab85689992e18a28e9488b29228c5c8bd304368a509f4c40be6c8ea2c43647f2b209e2443d865097554a495917a5d452a6a2c230c4cca32d66b862a8a0974d55709d28a56caf1332dc5accd49c505210939355acc189491e2dc679210685472924c49aad633d630c15dc4a4a08b12bc4cc7f2b244d2d025c3284b9b2294608aeb4a94a9a5dc5dd4732e334a292125a34537)
(br 96
(br 82
(k 7 24 0xa9a520ce18a8c94f16226c55c930a21f53b29623c9b8554b29953226a4ab9630c25cca58c52ee484a7949535690a494f2ce49c3e9732a6214a5895262a694111e35d6b1292e630a9b94924e53c9d95519e5fcb5b0229aa38b91473349698d)
(br 176
(k 8 20 0x9686d28e5a4ab99e2320715d4a3a522d2a6899a5a4288cb22569490ad26c518b71750ad0ce25a4285302906526cb74a42dc9919228c9d0651330974a4a584193e53ca687b2b4ab9b22664a531056aca5a4a795711252ca3a821126684646523a54cab8d92da52cb4899a9251c2095f2f21c42646c9712da5a54d0a5ab606556c2687719e54ca898316e9d8328be6545f54d19b25aa484f04751c2456d4a4c50949ae24cc394f16d51c989571414748f)
(br 150
(k 1 0 0x0)
(br 170
(k 6 29 0x2d29bb4a52c44d330b21e44c97923258ca797711a6049d9412e255d4d029a524dc9d0ad49c4a56b19a2529098d0ad5445c8d9)
(br 202
(k 6 23 0x2660ad09b95a1e4c55e48c9c12926143ea52292464b12ae1814a44da82a6858a620a651ca993113265c8c99e1292546293a334314d931a18a908b9)
(br 186
(k 8 22 0x54565062a421360ca628392da58d2915a11a6c844aa20a2c89790f224e64856ad229e49cb68cf2961e51912926698a9a02929098a644b69794ec679672e65a4a8931534a595f2a6b5835d4d4742da58d2923a664648a32e259456d2729e4c54705ba52464358d912613b2264f95a2325a4c518625c24c5695e18616e948a324e65ca7a8e0d95345791e06d2a65e54d192252b48cf09b4cc2c8992926b851d290be35c5b8cf1315256b119252364298fa4a8b9)
(k 8 27 0x17d2ae1448c89d8a88991b213c1c8a3ad2165232369a54a411a9dae223aab84c93aa698a1b255cb4a923342caa68791325244694f19a51c99a826341b22ae119535831224dcd48510ce364c531a2aeb68b7a925f4bc8c94ecb482c5570a65b44d9492d24654125290830a1e4c532e6a4b697d1925e447a7649c16e62a522bc604bd2662425696906a4c548436a32334a398d1b2328a68d2ad22344c8a6a923644e8d29412a265cb99472d64ecbf8992d21b28c94919ab298d2546146797230a634b495123a53531)))))))
(k 8 39 0x60c25d9919112e4e91d2ae484c512235c9887b10e1948985192a5541366c8c91125e84a962252479411270ee55cd312911e10c3d91310e1acc314a0d94eca39332526782155112a242ae88f2aa2944d4cf2bc25c4184e95ea282c4a096556ca295910e26c989552d252426e3b93112a2f4c7865186264a48ad0a1224284d32aa5a4a2894a8233d4d14d69c5345352719a5a498b2662ccd855d3b0a6a424c44c9cd56cb697529265caa9692b2bb89dabe252bd9730b7951282554ac9492529dad6252a984e93b1294c54b16d24e9982f29d9330f630cb6953296564aa93129233cb4a9a334a0ac229a15a948972a631499a2609148519049d4d26254499a764a467a8e19e2b4a28af252252a58aa92213a5e9470af4cc51ccd1330b489d19a51919224678433151d0ab856a2629a988cf2aa524a2aa22e48e8a519a2ae544528cf3148ca6a5b92d))))
(br 107
(br 96
(br 136
(k 7 24 0x518969211466295d2a66543e88d27a4648e93103795a252578a30c55d465a6623c18a9b8ca18aab8518af48c2ce9989915e4ec48cc533c12a28c9689f314315292dc24cbd0b19571294b4c52ba2f48c91d262c28af957276aa84f95f13222c2198d17223d13)
(br 176
(k 7 23 0x1629993e8e92d056aaa33cad89b1061b52905a44b8e224c4ea661ec2789392213e9683b2f6628b2a8213618a2c4cf55c12e67a462d249ca30ad19e2141bcb123449c57c2787b28c5f05f0972c44d9472f455c246ab90a47824c852bc4645252d0852ea5ac2288f474ca89db0a2741f555262504246428c52620ec4188b33d4f)
(br 166
(k 8 25 0x26d3727a6142b51314b266378c387e13c90827ca4a524cc4b88d28e12a5185908a9389097a0a32545e8be11927c52c9d29415d4dc90a524782665a48909248c5183795a9493b24257814d3353c27a49c9d0a793a8eaf609e96e4856f24653c6584f11a56c4c8970892b45194714a0fd570b2a5228ed293d5440da578ad16e428694a096b2fe264952be53c988450f24ec5ac94aca61447557146484478b2a3224e2dd1302d92a28c8c84f48c504919670724849d8592f22148c94a588ab89e89196e2b53330a2aa294a4a765e455cc915515e615090b751c8c8ab9335ecb3891abe26694884a266782f24856f121465271635a45285894626cbb89499e54ca588c91d53c5a5671475ec4845a4568deab8a592157c296545290ad5a5371b148cc5)
(k 8 38 0xcf0e28e97917248cb59472a61ec2788f2b4484bd1212dc5189b1212c48486505c94712a6793b29e10ac289717a26c518b114f595410b71235045189329ea483244b92a2e44c8a330a2f4589214c433cc28b10f65ccb49552922662c5230c226ca5033c954749da7a13b4744ecb92d654c5293d05148ca48a33144cc4cd2152c5744489514a274aa8b9266324bf969126524989534dc4dcb692321232c5194928eaf812a5b88ea46378cb26251d2714744d570be23a4f91925a24e948af))))
(k 8 24 0x8924226452a6e1b4294c90fe2c45449d17213a4dc4a88526615a4d8cb2dc4cc4e93d29232c5888d12a4d57509d14aae82155159c5356104c93d29c5889d4b45454b13316212294a760bd172909592a2a783148c93d196192568aaac24d413c4fa8ea69411275ac0b6234d68c315a464a0a9a25c9109f14a52cae87f5a42e48f0a70c513a554b094926a29c4a93d2d25b89711e24456aae29a13e568c514a17cb49214dc4854f19f4b42b453c4849688527c9198a18aab8628851fc314a72621e44aa22518a68c904ea4e6587b11e2e45b829a6593a12709148d4d15a59cb596f2764dcc537e2c2cf88f29e29c18aa7a2216e4dd210aca229e83d94f2829694607f3146588d282aba8a1625ac4485f0de25c4f8c92ee5bc478c30c32de2dd4d1a22f44691329e84848c3f11114ccf))
(br 103
(br 105
(k 8 32 0x1431c59730e1d4af0fe22c478d90ad5ac2f8968d9212514db91d2a69e850ca9b0e418528b91b222c258b118223da7056aa6bc8968e612a2854f4bc28ab59532622ba8e94d31660cc797f25a6dc3f8a7a429d89783a94d12e11215e5c88d232364ad0b72c44a84b98224d6514254cc1aee182a8856ab62d64eca7911336524ac97f3062ca6c95112656c50890a86ab82dccd0a716e5c8930ad2bc2b5131b216e5885b94225e60ade182182a793e286b1827c4594e64890847a265149a87f2ae2bcb69491dc4383a86689d1694b46c86f0ee24cad29a12e609192a258cabace05dcb72b41b88d2ce979351822c4484a512a11e898a119222c4989f2c621d5f)
(br 151
(br 108
(k 6 19 0x453244a88f0ea1672accb27a0ea5889709730429cbb9732f25c48896915d50ca7853a9a4f4a3957155584255310971d44cc4f88f1429a8444cb19a51c918a7514ad)
(br 102
(k 7 19 0x1ec47453829d1d274ac9113142dd2d28255448c8892a16e5885393218a53d210aca7644c4485ba8e2d88e9420b14744a8c1226478af0ab32407c23c6712d10a5381249d13c1b8338da1322c8c105393a5e43d8372de648a09130a210c1b86525a5b8448a12bcad)
(k 8 24 0x4748b1962940b14749d98a1a49709d66451c7d08b204194a78550f26645291a2ae4c84192a5043d83269998a196458b6a762d24486291a2762a8286a4879194a512a4f82f91e09e19cb90d48ee25cb08892ce4ec4786755406759cbb8372acb480e93b25c224b39330fa234408770d224844aae3165a4cb0b2242234a787b2e42e43b91328e4795a1092ba484771122543d85588912aab99212a1b44c9090f62e4ab93b05f484969412aa16c4796e1962524749a93b2221c44495514e4e81126491113a5384b29e9088512e13a588214cb14a2643c9424b425a274908ee4f84c84449693d264a719c149514a10ca484968670cb294b717723a608538b72e44a44cc990da5349d8a1192224554670a7252428508491c428653a420ce5c85c8810e2224b72b45149986708915a9494114519453959254af)))
(br 163
(k 8 30 0x1e4252899230e6534588b793213c9d11a1fc3a88f10e24c4d49497233432c9f1162dc162949334eca0899a3a09da3a989430b75244988f1324f4a087329a15ab193555c13b55ca6a46a28a98690652c49d94529a48cb695713e234538892b24b8ae94f2766aca69611328c8aa92342417225447a3a01ca6625d131625ecb193b0da694b6a52424a4855a820da5ed852ca172ab8505292944a53d0b0aae1949988b2924f44aa462dc5851909daa25a4419712c65d48494932e2d250c9da5223a9e884af62769198a099a8652957157254b0a620ca5844a54d16129a2249889e5b44c5572ca6c8b093313350c4a5c71332c6cf88314148c45852aae2269e8a08a54c42945f13314a0842a96f10622cab889a3a3991911d5dccb04a82f90a948b72aa574b096518a2c6bd97729e464849575acc105ca76196b498924629c4395526a1d43f8b728a4cd2d)
(k 7 21 0x2925795b2261432bc3d92e20cb58c91132c424c5046286c8f601d44c6506ca26b39491095b49711615a52856ade0f6579233043143d84292a2b8246608632d62949713a20c1dd3b0f60ac305430feab8254484d92825149a9111564b87f14a48c4f88b23c2fe569a2047982559722862844498711611d304b198a2b65785699227647850a462862399a11113111a5ca8620cad96b282584a6957143364a492311e44c87))))
(br 147
(br 91
(br 96
(k 6 19 0x12f51c3784bd471e48c8978b11025a49e9474741464894713c4bc51041a8e3289d14725c2c21b48309e1060de3b9464dc9f11d1714bc3b17123a20c3c845a8e48cab8a612f51cab314aa8af)
(br 102
(k 8 27 0x4f42664ec8930a4b4a2856d6b3369e8c32ca5656f1570f25c4a49772ca5643f95f1ec5a5470da27652931048ca71321f4418b12ee59436ac2254569432d6294cb15f2664f5351a20beade8e9470abab6b59772ea17ca19130b28fe5288995a6298f021244ad25253d0450424a71c489ad232c2d98f1a62742247930a14ebc86d5845544894a0f2295652422461129e8c5156594a189d6a40fe48c528654f4658850f24a8b11592c2968b4896a46688112b0ad256868d47286564ae9492ca34c2b49d4c52f056a7a2acaf)
(k 8 26 0x254a709e4cc2f88328627c15c3b85141da8e979230de29aad9372ce09f23aa688914a51c1883b061922b492f15b4b41dc9d5bc0f6a68fe0fe12297b5e0ee254448ab142c18ae8b792f48ca715d2424bcb3937156af98a55415a274a28d125e06cc33061fc1788b14a25c999430f217c5595e09d15e5182d251a121464e8652429795f2622245697a28e30c568d12e429c14ea189d4a42a2489622b65dd2126a57c15a5289729a4c4909094bc29498a8a29abf98334c2b4274a10ad244aa9310be25c4a84b94a22c244ab32c18a28e978a88855bc5e862a7a4c4528b928c1dc539371722f5332be1474bc3784b0ea4cc4c53d1961949d1510a3424988952c4aa8449692b557)))
(br 98
(k 7 21 0xde194a38cd12e6fc9a83fad217c9d94313215cbb99f0c28a1a125194525a5fc458c913a27a0a31dc458991065fcab947584a4a46192bb83d86b19432e519212fe428a399a25225cad4bc534a1a3215a28e3fab625e2b4a504e8ad5349f)
(br 87
(k 8 23 0x5a561286aa95b29a34423a9194d2849884bc3d94329c5587f146528979a62125e8519622e42749f0b125e9a8aa85e8a51863445c93528c9311d2146482b5430c4a8a9785394a25eaf85292e4c466ca784ea7aa68464cb25414e648a523a3f864864a464bca88ce0c92b4930918a195a6494d2240f62325694e4c49b8792f450ca695f10a29a2052f2a224c6693111260c2f93717a688ce92f2e41968e9621922465695b1421e4cb94f2320ea6894512f15a464a795f142524adac227c589312a224c5c9322a232d350ad9555353b4cc48c2151d3042742fea89210ca4f4649552765685e98f26269c5089f2ca2546486493a4ec9796150c225090c929414e569234b417a1ec0e6379262acbd9212148492d0f2324328a53043f84896221250c34456a9a25ca8959155484968a32d20d22943d92119458c8e962192988519092542f8c132d29)
(k 8 31 0x2b425a568c3142464178751ec5893b0ae6fc4394622c488cd28e4d40ce288c914621c9a891a3a658a388634c50c0d4c32241fd9f1721124243796709d4f49a9572ca5ac2456910a254c59432764cc0d9554c91331474c445ad224690813a9099a59c9d890ad222c4a88111a21864969266378619724b4ad0c31923f8569621312b4b28950ca10c4497a09e9473343b85195a91815a21a466c86b13d08b0bc7b32c162488792d222c329311562b44188497a2aa4d4c95342446c9a6186224989af086194968d34a52f0214671022246193d0ca2543c88ea1215c3f88b4bc55897962196488830832844e8d325c1862866c8cb0fe4244287b274488b927c1a65689713a27ca50848cd28c428c9122194448951a61bc528ab17c0d9224c925a1d42466695a50c51c850f215a5883d99625e4885692e15a464b794a1124f8668be2e499))))
(br 108
(k 1 0 0x0)
(br 73
(k 1 0 0x0)
(br 167
(k 3 3 0x1720b125d43)
(br 91
(br 155
(k 8 28 0x133027d2930a2949696d2ee48c9d87751c418b10de60828d2d25248c4b8c28949829789492f5344b499911194484a392f6ec2529793a048982c28de6284d91e17a4d4af0518a112e65c3d913162274284c315e4485317a4cc4a9a911e1565c8cb5fc31496885242688244518a298aa395b2224cc4445f15e668adaae222534a28970ce4b44a49d2b4314a39450af4b46c49f1494cc4bd2915a484aba7a091aba16ca19312a652c6192d51cbf9212a24cc9495b089534659112ae1125684191e1ec4f94e22256c6094d12f20cd309098228cbb969306186ad84d48934c34cb904893d34ca29512222645c9772fe51c918bd29c484d119619925a574a597929263cbf8cb242544ad94e66897aae15a54ca394518244d3318153555)
(br 98
(k 8 23 0x4841e89985c86f26c7927628a28823a94848a423c93d292147474898b7947524524510f2444a194d11d0e2144379432965e529099949475215a4c114729c2d2295091fc28e1ec4592e14c4d87f0ee5bc5a48314e4f8b089125252c651471094743d96f0cfa8e9192111d38e2d2a199b2220caa49211220bec283b11d13e51ccb9735bc19451322608a75fc1e44253d12352429535133194a58b4b1e5644f51128a266908b48a266869448c9109e3c9b918612c4b89f1823222893a2464a44e9420a328e1b4428a127cdd9a508a1e44e8bd14e065132114c119c918cd1492c2424ac93d22629c9492218f51c834b4294ad)
(br 96
(k 6 19 0x44d6917214d26222c5192aa39850aa0ec3b88f05e4843e812a4888511d0ca214a3a662e49b1320ec2a89f09123c9d2e22c40b7906589365297f)
(br 148
(k 6 15 0x29a2e45885796936e1d4519971a22e453a3a0b49a6aa94a14ea389995a08529ca38bd13a32c618af4b450531)
(k 8 34 0x1421814f4b289894a6688508934c3355917214a4c4792d217a34c6589914a15d0895d4c39432de0dc619355a42c8992b2444a2826d45147224aca462ba2f8d327626248c6985b26a514b79591325294b0a50a551d2d33455c13a89a7a47496aca2e4089504ac99a2269892317a2845c8f228e28cba861a465894e0bd51c9194b2e24b4a286d1a22844889f30a14e518b13261ed09029c29d472765b49b12a1dc51c5f0b25fc3f99f1a2668b90ce2b46584b13e44d3306694e908079224bc8cb2b25a4b59432e64243b94b1234cc26c61a5aa384e8f614e0b63a97919641833afe4842c41f17931259cb994b292424998538761b43d943474194d112a246568918ad1bccd13ebb83c93d22655456858a66a683f92e2e209f24432d7712a5fc3389b0712b45c93a2664485fc8917219c1d949474515852625a4af)))))
(k 8 28 0xb389715a136648891492e466a66484478a2a6e0cd0bfac223cb39531335d56f26e4d52312e196428998c9424a192d03709748cad0ad2942b452a4256448c59cb49972662345e93b30e50d3d2962d2908b90f22f24e977554a70a52222668e95513e5649baca12e27a584568bf9bb5143255d11d5dc4795529c6995918659c9ba9a19a2748491161429ca2a623045c44cc609494745c95909f294989372c42445544d8772e661468941484ae89f19226e5693b3422843f89515d2124e8345210fe17c3a99621232d67053a12c9856852ad2968b905294e9888e88f2c411d6d4c59311562149d909296484db96f2243c865192524b68cb1722949b92d30529)))))))))
(br 142
(br 102
(br 103
(br 57
(k 6 23 0x4188f9191263b8c11161e44885f2ac468890a612a4648f162182254be856a225043f90f11c1dcb50932a43d89795e16f305170c115c43c87)
(k 8 31 0x46453c16c8f8baa5e1bc8f14321cad0911840c247a9a14d4654904795a429090951e43f847916152232a292608b25e4791215a988898ad2c446845c5688723ca112108f2dc570ad149464b50873242dca695e3140652b4194a118a5a4648795151108b142388a388329e11c2d889304032a921bcc50f225422c890790ca3f82d8a62fa898d30b198a3d96e21c478a929e20c498c91422c45781eca9226124428692f2314b0824c7722e50d5b1221c41a4a706322453d110a70a71ed2f0a72262548f0a091234c9688f13b16c3896e5693a14915a0ee504792dc9884f54746412662a1e23224c4903b1fc5784885692a214468b2092164b286d282244428790c55a4c1019c77106106239570e20dc274a7232184ad3242929786b549314989194443049791f0be5fc329194240feaba9e12f1825691e192314569422a4ab))
(br 91
(br 88
(k 5 17 0x164488ad1164d41e4752243785b106274608430da49c5a8c5)
(br 54
(k 4 5 0x1122444a84d8af152478ab)
(br 98
(k 7 22 0x182aa860a5a0f453ade1123055313d48c20483524bc840832a5ab08274c123ebe8a296a1022b453ad214e274790811122f897927424292ab90f14651c8f87f0ca29c5a85f2f22b44a95613347c6087b4641612752723e03b2861ecb093a0f45246510644888ad221ea9853a3228d5b0b7aae13a4bc8c85f1362d54919650d17)
(k 8 35 0x8f8c2a689d27a12a978a929c524194212aa89147c9d93109223e9a92111f4cc535271520dea188fab623e5793a09d0c329c548cad2812a3793a56c9887f2421dc5793308e18c5705389d1942a9090762bca191e032aaa2141e895242b794345c50d910650988551863294eb489391f46404b254438852745785709222c8c88f1e428e5390628c8909d11f15729649d612a64d4a183785493a50d2f2a2484275330952668c91223e8b84a88e12a2d883156112989961092325842924aa62214a722e2a411e5385708f32c998a32245f023ca91364cc2a94d12a449a21232a4bc9452fa4b447d6916a5348c88f8ca156a397f0892bc8b88f0ea5682549d26a4cc478a310634497a1e13a0ad2a22751f28a50c2e94d07a5242a8d13224484ea622d4810a095531ead92f1272ce9185ad6f5340ca56afa4241956906554c408b513d0954bc534ad26243c5a92d153424b4a6627a8c8d11ec274c1))))
(br 136
(k 3 6 0x54409d43c5395e998c5)
(br 96
(k 4 7 0x4c51f11715a578579364cc62927)
(br 135
(k 5 16 0x15553449cb389b232998d129224e2f9310af2c4324a322e4bc4c55708925ea38c5)
(br 87
(k 8 31 0x12309d534266b08a69230e24b4549350ea5d45082249d1241b88b044ace3fa3e4bc3b82189d29ccb093a7a4bd6b12f0caa186595b242504389092925343c94f1a24645242b632a8a20489053a66a98b52d21cc7b16717c224398da15a65c29a4e9430beaa897a925ac3c90a09d49cab11f14e20493029d553248494f1a2524be8cb156464b485f1261b4a30bb8999968fa620a898726258cad94b4f4439211264eca18a329c8f044a8a4c45a56f16a28a519771261b5170cb13a1dc0ea538aea4e12d2f22e2d4b1)
(k 8 23 0x988a21ec3787510a2449e8a2a321925489885151f5348911e5687f0bd17c5a4df9af0ce66ccf98f1525f48c97b2c65ac2f9450ae0ca14423ca291219c0dc439162aebe8a298a2c4568489568f85a428a3e0be5488f26a4f4358a11614b41457d08954c5058f1194c437ab625e3d9961622de30c5695b1925048c91251c6297d45c1352424e93b21215cbb8a916a2c46298b2d208c1ba5e26c8c85f12f4c4a314d056d272b462963276244be89b0ea21c9d0ad3244bd470be2d4589531564c543)))))))
(br 90
(br 96
(br 98
(br 103
(k 7 22 0x1a46322610a4f5295241c9112124e442494a421145241d0822425696912f11f4a47303ea5250d1909993b2224e49490f23e4bc9f2e42e4590f209e07720c1d93d272ab90f15a1ac4989f10f04f4bcab92e27a53d4304151c8c81db06558299192c6164a78770822e495)
(k 8 22 0x4bc49c2091943c5b47704625a25d7704e4ab25214c90a1ed78534c985343cbb8776645ac4b92f1164887b22259cab8a491923e1e4298930f628c9b28625e8b843d290814bc898b6a124e44a412d2f524102b0a4e26625c939974f40a64588328645c238412ce4f42f8a31975b43dab62de5248b95b55c0c444c5dc5b20455a3e23225eae89b1562545a44151c47c4f847c8146484b3a5b887851d430ee1ec1454f27c8b9571472dc27cb107928c1dc3b08993e35a4087b15553c9d07725453c9b04188512a1dc9698327c8b87b17cd70bb8910f625c9d93e23e939112ae3983324fac26bc4a890a8624c35d6d0531ec888ab13647c979672ae45cb9))
(br 107
(k 7 30 0xcf0b914306e25ccf0b22544287927c3b86793d0fa1e4570cf0ee1f44aa5218c14c998d613e3d8a1ace2f42aa67aae1721f845a4e45c4a50f18612a4d8424cf1361643c885106464b704ba5253c93957082232878592c427c5f1332ae49c7303987b33c9495e2861c43494922e55c3e90915b53c81)
(k 8 29 0x2b44988f9060b943c951296344b5730a30dc4a49727ca195711f4643e8ae8bb89492e1cc8c91f15d075465470732521b8498a192e1d818c9d55c5c95a12ece83689d242635910909772ae5691113e1f48f9092c25cc2e4590b94641daaa13ab884b93928e2e43c9294c424c2092a09ea488b33c0aa4e4a194f12a13a4b95a8b82750f15c484938be0ad33c9995312e1dc9786792a47c5595e12925c3e86b29e1dcb79190be2e48f8a393e4d8678b889f2742491924215c5e94929e54c2c8ab21208999e124ad28e8f85f0ad2bc275271172053d09895e0bcd682708213e1ed1f2ae12e8b92113a1f4b102b8964f413112d2927a4e4db93a0e25791f095424ce9690914645585f0f2164b7)))
(br 136
(k 8 21 0x43c9c856d0f4b4c510e52c5494317215b3145b8a90f21b49f19b2bcb496f22629e91848d334bc53c4ea7a0c548ca712d16e35d3109534a4f4424a49a71615ccc592d28a4e49d1552143983e83455d2744286892a5144f8a912e244ab09d28a4f45495a0ea2ac4f85393a4cc3f8af08e2546897213e2ae24460c8515a5584baee12e3a85695e21c254a1179071424a48c90a62124f93a11669c1d8ab15a314b953c56ca28aaa764e452ca2aca0d15bcab0ab14d5e5331333368c85797287850d57045aae5c8ab8e244c3990f0a62dcd733c3141ec4294f33c5595317244c22d430ad146b784b8ae26c9e8a195e29c93)
(br 91
(br 148
(br 166
(k 8 29 0x6d2c46b9991225b4aa8ad28e11602a6b955274a481a6588da47d2d18617c43c50c99a5e628a70c5bae14c5691927a56c9991307669c8f8898fa29647d8f11f18c4b54714735c539690a2a5e3284bc572c42bca3a866787b0539472c66791f21e25e2847b14735c1ed6b11350c1ed270952ba2f28792728e2c45cd490f207236884ac24e85388998b4bcb586d1ae1a2939430d151c618920f628e678be25e2964cca199e58c619270cf344878ae1981ec9d2f436e6b83e96b21e35c578f607b14e2bc333ae21c4194717c3144192e4086798b2c65ac9388123e43c4389b0da2f4ab00ab1e23e51d0f2a64bd31)
(k 8 37 0x25a628b0989212142a289790a2aab48a70af2b45a51312f484515a71455f4c78b28712ba524b396d10a684b49610769d8b086558c50cb1a8e21ccf11735c08b484652a64ec6b9792ca2c4db85f1a659c5792d2c25bd5b04ccae94521258cd12966844289d2da25e9e83b12f58458d8d15556c195470a121c4f47f097906458a5ad215a4f4a734e6789f17a30c22ca38af35c2a6c9a1e26c56d195d42bc89a3e2b6b5845c970979522ac8b85b0e21fcbf93b2422544e96d0ae6797905145849d2da678ab12c5785726629d4308fab632a720a928634c5e85f56cb790f23e9380bd4bca3afe644568a721e5f49e95d2b65254b10e04b33d631ae4cd31))
(br 88
(k 5 12 0x4a909136509a307f35c4c49f13545c1e56f2421f4254988d713e5bc1a84aa9a4849187d0cf42549)
(br 78
(k 8 26 0x8b85693d25e15a254a98ab44c3287d1ae2925392133cde8350421868499714921291884ad60cf4255507b16133c33d494c414915a3d93115e699bd2de424b595514e26c4f8bd47c4e49687d4cc2e611718d4933c938b7a461868f831a1e292bb89b15a27c4e54d0394844d59706a0feb583da266284c4a71ae3149091708232e272b08ee23e4d84893948c47d091212c24c4c4aaa1f4790624a112a6789b01d87226c3f881314348bd25c2046189522e2b43e89f0ad48450c8b83b0fa4b49093d09f1a53117a34c6d)
(k 8 27 0x4bc14e5691910a1848bb7a0d4b492d15e26c51c5f13e5ac4389504a9a26645e97153445d430cf48431458d234e42548c92e2ae4bc1166292d25c9191f0c530d490d117a184618ad28e1d423253a4628611f5252d2760a6a3296a4e25a8781fd1917c5cd211231a42da96a722e63c8b993d58cc514345c22c628a935c8109f1191422548489b0eaa28da07b29c6ba6207f12a29c4593b2c621c36a465944b84ba1e50c579311090611544297327204a3441d85f0c24b48993108b2554707d25c22ccba1e0aa51c9890f14e0941185f15e18c898611dc4b48794346425cad08b47ccf07f49c48cbd11f2a4ab))))
(br 86
(br 151
(k 7 19 0xee22c8995702bcc92ce8f9212ca4a49d93d22e5390f1133145dc9892e0712725bc9693a324156a39670861ec4a46882a8b24e462d312c25e4975d45d44b44a96d0e64b86e12aab8ba92945c6983d88d03b8f64b4a288d25c3a95e12e548b90b91561ec9a89d2ae2421084e95e2ce4ec4d51313e244650750dca733c29c62862a4653c8b99112a2e4a385392e43d27)
(br 156
(k 8 21 0x1732ae15e988c09a68f9452a62ac6889393d4a416d2744992d2624cd1f15628aa795727654ca3a9a2c654cc514f25c4b4a1896a9e59c578a935c192b08b91a24d4318ad8d323e154932ae24262857a622a50f11f14729d170af04e94e43c43caf1ec64c932765fc29d1714f252a18a181d9264a54705112a4d4538832426249d9470921644292e1721724987e26a47c8b9471cc2761b5432ac29c4b8550e602c9d8d72a634455868ac6ab99e2ae22cc98c327a314968a324e2ae4b87b09b2bd23)
(k 8 25 0x9f0b913a2c62754712e1728b8a58a3952948a79ae2c2b8832b026784e8cf89733cb19291a626c9a86d22e324a5a621ae2bc4d8a32e2594308d314e2c28b8a39653248c8c512eae89495b0af25c548c52ee664a997913e4cc6ba422ba4084b9472ac28e3b8a9172484578a79ae56d6f01944595e28c4d88745cbb9310b61d44a4930b95e44f85ca6629e5489999213a6285794e20433d6f1ec09d2ee3455b266578ab29e9382743b10647c538710b20dab29792d224e25a5a51f35a35c5d48f94b2c28786b89395e4089384ba1eae88fa8a94856d5d48c6644cca18d312e4f4309893324b4a38929897116b2fe2bcb78a30f612631457a3e19ea78a99ae276388bb8d74c44082056729c4a4a2a8648c2ad3d11f15e29d2746419e4a50f0e24f44b8a728a25293a42a68275611ae4842a54f27a25c9396921e47d57)))
(k 7 19 0xaf4f49c87710e09d45cd118624e62891a8e28628e53caaa6228e4f5233165bcd712f2ac22e98a5210227413a689312bc6b93916f51c4bd8b12f1cc14e978fe55c3369ca8a2ac49a9a0c50fa6b93e1421170b14b499857a861f49d1312e42f9ae1d4498da262534bb85f2ae51c6b8c51268781a2949432c2ba887a5a27c27cd729e2ac97)))))
(br 98
(br 81
(br 145
(k 7 26 0x4cca396e60c9a98b3765ccc784e9362b4658469ae4eca69115540d727444afead91909d4f41369792729267cc795b0dc15d4f12f0be5349c97f15a4f417cab14e63c9d9192b653c630418be2b44898327256c289a20fa4b873)
(br 83
(k 5 15 0xad28626c6b856cc1943266a689b2962d21fc9709742448a5227a50d5722e5dc4ccb9)
(br 57
(k 5 21 0x514232554ad8831621546892e1e49c96f13e61c3f88543c5c89d0972ac9e87b)
(br 107
(k 7 23 0x16f046982879471192dc183304999392b61ec9d14f4b4304c1a4e4643048d1924f830411a608d24e87922eb686087b2865b43f0b70f2a2899aae111272ad8fe12a1829cad218260c908792ce43c9704f9822dc5f04f93b16143cc110a1069c833aae1ec0f6448fe2b688853c9f09f16c508850f255c1fa8608a225192e41822745ca1e1ec3b)
(k 8 25 0x12a12a15649c114c14a4689572924b88c8c231645d212de12e2b468877162488588fe1224e5450a498232490aee0ee60c9d13623261a1e2e4a193d0850c143c3452f18f25e30c4d8a110a25e43d470ba2b826a660be5e8a3ada0f23f859ca189230cd3841ad63d86083d8f2284b9093ab6ab81890f0b61e43f93a05e304279332ac304a38770f626ca185f45cb704e4a392e6b46b49d43c5c9431a24bd4f0524c10914a490a1e45c3f9350de9823c848a8a0ab0f28796122e50c5c90a0972ad4f07912927c8b04f8b90ab55cc110a32c8894329e1ec5709116e0c32444849728a4d455cb90feaa848a861829e91729e9783041e529172584ae94f26a5145349143c4291712950c43c7f6643050907f09f534a78c326a45c8489b27489)))))
(br 107
(k 7 23 0x274468a485849493d16c10256ad24fa8e15a90825c9f49c11a4fade21e418b694710a104d793d2d24649388914720cb38632dc27c7b12129244c658810a25a44186797225d5706793a524a18831728b833c9d0b91610e49698b2fa5ac279270f61bcb78aa90609ea993e25c31a9e1832744b9172a643cbe85111a24c3984ea9e4a879094909554b491922e0f42388512654c3c851092584a389f11a25c3994f26c1249087329e55cb1)
(br 103
(k 8 27 0x9c9490b74bc878b79121d44a85111a46454c9f33a5a43c89796213a8f82752f22e5f4b085b0f251c969190be14c2444bc209390a650c9e8ae45cb111912e3b8378830ae2443d8370772c48b09d47c398cb12f28e4f851c8fb0a4bc8b95d2b529089292484ce895272234588792d2ab86645856d27cb905c93951c4b8791222542b8b1116c182b52106247c2f9472921e44585912a19c51c7324c2ae25c4a9091224ea9e12f25cb098328e66451d3913d50c25eaa8cb23e196a193d55c55ca18aba5ea484b8aba1e8885249eaaeb384852f0771132250f06e4b48c94708e17c5c96e29a274909194ccab)
(br 167
(k 6 22 0x3320cb49c1965597125cd693b2221963b82ac9764d0f02b56b0de4ed0f2465bc9e97b16c9992116b2c44889b2fe196ab85c8f64bca1917)
(br 91
(k 8 25 0x4e89b08b12f2740de4da660763b97d55c1c84092a04b2747b16f13c274b0922157124831730de29a5586e2a62ad2107706f2749e91949c2e4558be2c44f40e2b095365c9709d09113a0de47cb19361e59311f09c278b595625c1363c8b112e2544104912d25c754a41168fab6012c6f10d6f09147d170ab23e0ea278812761569396313a45c2fa8e25a32e4b85312926cbe897aa6106a384f0ee2e49f0bb9292aa4e44e84f9728f99728e48ca193b1622d82552904e87a448b10520761dd191192ae4b48305b14c54c64c9d11325ca393610a204791571065c84a55529246444811c9d22c4d84f1332e49f16f28e44c64cbfa922ae8f9332ad0f)
(k 8 27 0x2764bc9997329654cad9470449561495a51f0ab20411c5593a28e998299974842c47717744444c4b94924e28e4493d4bc5b47327c09f51c4bd772ac498b126c60c5b42f91f08119c9387512a5fd472224bcae9212e423e4b48493d2725fc978752de49c4d8952baa3856a6621e3b9211621e43909b156b3826d2922222c2f86713a489430f614d2aca49390ea56c1e4b155c09d49c4b93d27c948b12924eca59672ae15749cab24650c9789b1bc43d17))))))
(br 94
(br 83
(k 8 28 0x24e0548651bf27aa295a464ae92d07b05ca9ab61e48495726222e4e8a28be09d49cb726aa1854ad251c44ccb05baae0cb10a548659161e44a8c92241a8478a22622f90925a1c51f0a393b2a4568cb27a2549898f232424ae92d2421c44b8af48c2544e94311911257a9a0cb51c339170e20be5b87b2ee4ccb392705793150c8489d22eb794d35c15e234d78ab2ee998b128e4a44a8c928644c5093d05790a4b81957530a4a4ce82bc218612a21f4184b9102224ad03ab1e204508af124125a512317242ad21424a52d1921552b5212a42424a44a8a15d41a8c90e25741ea620a91621643894323e32423d3118644cbb95a2ac508aa0c2a68214a91e4254448a113d28c9d04ea7a84a5e28a27a9794d12e2bd11)
(br 88
(k 6 18 0x2b82548f0ad4a48c84790a26cd70d7274c10752a4558b91a60b94bc8c8c12461f49394d1a2284a309519454c25caf2b635cc5a6a13d23c4892328653cab8a30a1584a984f1724cc939961822bd1f)
(br 78
(k 7 18 0x99851a1e48c9e84f24e21c478d129e142344a797745c6b88b9231334c448d3d1ae09b22468a9a53c2e5271330f65195e24e1468791721235c6889551c4a4534b734c45c9783510a092948d112a1c42b94d10e13ccb04a4d715743c298cb2543a9610894245498212309b4c484844a9a304b70239526585490e3451f)
(k 8 29 0x26d0f0911a226c08510e93a520ea398aa9364c418256a2e53c534429090761951f0be499350468650f29989125411949cb094f23e13490a9a48c8b93d0eaa288f91e57824e47cc12a64ec9891728e195291223444d9090f225cc30ad2ac2142bc950ea50c8b84d9ae4d432857a421364b8ad2dc12a27a4daaa50c468c90f2194848328713449a96129e4c42bd210b720c89a5e28a252ad9232e447d571421ae182093ab65b8c12244bd310b70ce21cada8e15e23c974a415e5c8a11928f84d49987b11e2849893d224428c329e3044d92f1aeab84489796e21c6b8a10925b50f2a45d42e5452c250cb78730f62acaba2208f8924d4428b92c6484399332a62ac4a4b1a1e23ca921215c4a8549ae53c4399615a14c6884711e55c5c91728c060aae46450a1e4788724e25cd3))))
(br 78
(br 96
(br 77
(k 5 13 0x1ae2aa252b7a1e65c4992a01ea389794f27a8b84489e23c2551f08f2e41bd83)
(br 74
(k 7 21 0x51c9f22e35c9888f9964f4418314a4c88a393b1290968791f22230c4596712255c9391732427c3787311e2243a89133c029145291124f4ab99125c8484b80f64b88b10a4441cc6992722249b52192988890ea568c32a428c87a9210935c8f93924e4bc8b83d2ca43c35ca92c42524f94f1474ccab88f91e45c23ccf2e41bc4a44a48912cc89532fa65c5544104b4f46991f12e14cb7)
(br 58
(k 8 22 0xcf1ae23c0cf2a46b8a7a421b48b9272e43788327223c530554d727c698832ae13e6782391e0b933d1702da5247c24ccf0762e43d88f19c1c41ecd706911e678b125cad09c9132b4698cb29e1065c8821551ae4c52d146624418411962dc770938672e443c4f8cf35c378b70ee1e89c83e9529e86ba121735545544b0de1454909f12d1726791f10235c5894916e42424c4f83b1064845b9492a48505493e45cc286f19e0e6478a30ee484588972124f48d)
(k 8 36 0x19e03d99e43c6488fa924481f53d2621ec499ae2c4378aa1562146b8b10da38961093106484b90551125b822443d612145893d0469126591e13d224648712725b4b084988f2e4b286d5d433c9893d1221b45191f1623b854816d1f0d24f8931561c44a4488de20c20c2a47b1564b847d83152bb8678a92a651c8fa9e1554a488896b825441ec3487322e49c9791f18655c498ab09f1343186b09e2264789729e1dc37ac22c212e5850f56c444a8869644114558ae99211c3791109a448229610ee2242a53302445c3b0a924e1166589716211294917272908948a920c054710cf1ae5c8878d7204850c908f09f192192378ab114850524e44897109f204988491721b43505499e35d3d2b42429c8569520bc3b92906f4c424c4299219ea4820a7a2dc31))))
(br 105
(br 136
(k 5 19 0x2c20ae99eb09450552b4379732a69796e172538b0ab621c3b94d1863244d8d1)
(k 8 30 0x29c2397228e1920de6794e1d450c9313619e4784f9864f4ad11f49c27c938f607712623cad29a09ca483bab611cbb85713129caf0772c44384a45ca621943e96515249c388ad2424b49e9450ad28a4849a81254d30c56c9c94949c3e87915211f56c56aae12a15a57a621fc47c9c87d30a5ac5cd2f24e5c894ac627243849d1f5dc12a8f96f4f4272ad92d2ba484b596344c15e5bd2750c5bd17157172cb8f62a25744393d26a5154714e01fd3b2269a9421723282f0aa5141dc9129a2142384ecb90f616cb787723e4c43e88523c5cd551494f40b4230b94a414c3b95e1723881e46311714c349350ca50c3e86d08f26247ca197211c950770c61ec8984f0532bc5085c86211e3287d2b423c9082f2a40f68990e272378569130de4bc8f94e09d9723287721e0ca298438962542a86f16247c9e9166796e0630962c43c8730ec25e44c2553911e678932b4358398ee162a788314e25e6189b1a249c97))
(br 87
(br 103
(br 73
(k 5 15 0x35c530f63444887311743c2787f08e29e4384450f2723389ca3e52453ca191723e1e4b9)
(br 60
(k 5 17 0x179112e44f88890e19ca78d123e25c14c7108e2541c47708929c42873)
(br 101
(k 8 28 0x56912504a89091524e4348ab0ce1dc3892111a1fc45c9784885b9523244cd990b92b6968aea12b085caca2fa908114a14e44d11f5245949713312f4845250f14547c43db710e2444cc7f0654f44f4314a42e43888927a1a828529154988194a79ae2ba5cd1716e2442a88b95a23e4389f1734f443c4488710a0d4239092924b84ba621524c4be94e0452247710f1c42a4ab5542a47504bc65112a294d3224c42895d2725042a49708712e5092a2ee59450d330ce48c0491948747c1dc44a5e1122a5170909121984887a2aa3f86496714c1dc750751c447c3a9232924a4988a92ba5449085322243c3f9172724bc1e8712e421c470871440f61d49486d1224246528443c908a122e2445d0972521745092a12e1cc339562c4d1)
(k 7 20 0x45d350c913d14e508c0a2297856ace09aa783b8ea2628f8ab0ad5342b4a18a122e4bc5510f35c2a4a498509a2e42b688aaa14c6b91f22e244d10568751ed390ad1111722dcadaaa4d49c85b8b91340a12dd2f22e47ca793d1aea485c8ea0ad56c8b8750ce2e4d15141432aa56856a5e3d856ac24e43f8a10652e4a48a74a42dc538b925e1fc1347729211c4b8712224283489125423e1944b95a56c47c8729212a688978ee45c388879ae1fc73))))
(br 136
(k 5 16 0x5c89543c9683d88910e658932de19c9a9433022dc918a712328a9e94d)
(br 101
(k 8 22 0x1331334c443c9724215156d3907545c56c56d4f4f45dd2f047a9e254aaa4627aa484bd3369c2c250a122c225e9e94e1a26c44387738e50cc905c92f2ee4e53326a594a491730a254beb321852ea919312ac214ad98512a45cbb912192a684f52f0b72aa999af32650c9896b1a2614cb95b2eea9824ea68b3aee61447a5e266ad89797225ecf84ba1e5ac48d5514f5248ba8a14b5fc52da714d66c538871316bccf93d139262c789ca6654c2cea68a74bc2669795b1464c54314b15b50d170bfab659c8ba8a94861419d3359c5549aaee65cc397f2ea67c19359c872aaa2899850a5a2c2c39353125d4948d107b16ebf96756c56d0f2f60fe56ca6a9e17f53497a9616e59cbb94f08e29ccf97b25eb589a8568c929ea69492824f499a4e15b1723d94513e4bc4a8ad27a2ce918670769c81d4b725e67ca792d4c44c49794545d1f)
(k 8 26 0x173127584d48d7322484ad30a5b49d94f32449cc312a2425b42b494ac22554d14d2721e494a622664e52313145c47c2b455447cad48cc91294c48ba5e131325490ad29a56c5191e0532e4b101d82699250c8bab65543389b25e5244a8750e248c21c50d1721e5549392f0fe5c8a693123c5344391225e589a2093a72618ab0ca4d444897a8a4cc5151f26225e8b9431ae9e81ed1f08e224cb847d3956c56cd716228c1e87929215a292a28b12622469e87526a2543b842a8610a3f9422525c89b2662acb7068ab635c97))))
(br 136
(k 7 29 0x2dc8789659c689932ee08c33cad0b744c4c53b1061ac4986793e196559531312eea185bab62864bd4f10e26c4eca72a434428a6793516e6048981f09e27c5c99654c2b96f02e52f2a4438ce1dcab89b14e9985ba4615229c688571361dc559231122e4c90c95342a4c3)
(br 166
(k 5 13 0x30c98a5215a29cc90ad28a48cab8a710a6b898a9e0ad5bd550954f4254d10c92ac1ecb1)
(br 88
(k 6 17 0x1ae0625b81ecd725a0eaa49094d42a9460e235d390ca11e4a823cd721432ccf08f19e6889895a0a332c5b87910a1468786523e4bc6792727c23c97)
(br 85
(k 6 19 0x1fc2b9421dc9391f10e27c4b84c45b86510a20c3f9520ca10a4493933c25d230852842b9270ee21ccb0e226c538ad)
(br 187
(k 8 30 0xcb0b6484b910e1965399e47c28e549921529396f0cb53c2786f0d713e87858c7509e0ca4d5432ba255310cf22e29e8792e21e50c908792265bc9d8770de45ca789b09e49c1ec9723eab829ccb5ac1650d2544cc8553162544193125c9385709e658770549964496f0f2524ae92121226c1f4448b924e47cc94bc2e47105399614e4f8d712628433c870cf1bc5189b12e4281962d8a10ca25ca910f44c2a46d0cf1ec08b544ba97d3325043d92d14e549432ba988a1ace090aae54ade06d35c6f09e1ae4f816c5399e8f96b09749c2a2679452ba4848482324e9789b2dc1922aa4b4b79211721d4ad2766784ba5e15c3b92709e1bc8f87134434523)
(br 104
(k 6 29 0x2664f42e4cf24e2249790f12e04cc4b0d611c2a9630e61247b11a56c448c91860aaa964b91725e324258c32b653d0f10618c919270ba4248f95223c2b8810ee21ccb)
(br 81
(k 6 17 0x10f0b0a526b86f28e53c53cab96b28e4b4908c30de4d49ca6223c5452f10f1124bc3fa2e19627c4686f2124bc35cb74f417265a4611e11e618cb0ee2245b89a8b74bca7)
(br 74
(k 8 27 0x9881eccf06508b12ea096e53c33ca712621c418d705055b2fa43c9989755c4e4cf1bcad2921fc53c55ccb0b60b61fc498a747c2ae56a1e196a48ba0da2b48f1361ae2dca09850c35144989b19e5c81ec67aae1449993910e16c850cf0bea8a328830de23c224d729e26c2dc9c85555b5144189d92e53c4795aba8448f20aa97253c6599e49c3789b1864e52f0cb03687911e29c378871fc1945b27611e21c538ba2146b96e508678931391bc418871361868786d0fe64814c4486533c4d94f08b96e10c19d6f29e2a297899a6222cad29210e19cb908f16c93a86424302134979865fc3188b0ce1b49d85699e5bc4185b92e49c3c823e448a129225c979865ec9e8cf29c4d94f14f35c47833c6513653c9392f2e42dc9c8ad4cc4cd0901f32523)
(br 101
(k 8 19 0x25247c4cd0f2b421e51c8fab62148912729c2d8730ce2849e94f0b90a748c359550fa29243c5091235c3688329e0f64f8a492e4f47f09f27226a13eaa8830f629ca095a50cab84f87d5d43f88f94222490a6212e23e98a2e10a2dc9891e07510a2b445a3e22630ca710623ca789f2521cc5850f2669783383f8ca62c469310aa29c5686d09727c18c750f60fe25d4f02f0ce11c8f853272214478e614e648a88ad2ea50c23897a5a53c3982d91e27c2b4c91420968ea568692124b8fa23e27ca782f22e2342385684ccad1ec9708d2243189994e29e9083d8e610a27c8f44ccf)
(k 8 26 0x13e29e5b49892f0a720cad898955326684ada6610636867a8a13933c9784990a19e909171061b4ad88b2e44bcc312126c47c97a460871264c4a18b6478678c3224ad14349c3f8126b099e5544e5311065250f0238508610d20ec5b0f25243a8a28a61942b47b0a144c44d2f12f50c21c670ad224cf1131b410a67ab613135c8b02256110a0b65686533c158989161b4ad9211f40fa26a538978ca23c178aa8860528f833a8616151c8b1210ca9883d91f2760cc2392d25245c979132865699e0f64483187b56cb908705fd5551c5449ca621bc8f8b64f4449672b626a4596f25e1ec93a4615721c4483d0964849386704492102e284a71bc10a448fe0b902488614c36aae2851f27a4855b07f35c55d0f13e4a4c32dc0756243b26a21e5692111630c97)))))))))))))
(br 96
(br 103
(k 8 29 0x12104987523cb908c91aa993d1620a431e4989a0752e4890d756c1d47119210a418910239122784288f1ec6584ccbd84f10643c9ea8e1ae3993e0b924d2915709e084b395611316c398ab21e55c3495b1060a46587b2323244883a91a24c770208892ac2c9652624f455c732322a4388291064b835cab88323c4b8711bc06755c8b8d712e47835c6d24c9989f0e23248792a10f35c8b89f0d625c3b86f1174a44895e15753c45c730e20da4a89126611e48438a5e1269490f15e2ac3b02925213e23e54c8f554558448721645a423e97a524443a93d3220b4be88d1a4185555292421645496f0eac4814894a7a444c88951442ac498d722e0b4c908f1563241c831152164268950e24284c57d4e41cca69392528c8aa11e1610a92357522e5c8b0ad22ea9e8cca322bc49)
(k 8 23 0x14323e9489384850f24c49d1f0761dc7508d11420c35c9325447d4f06d04f574d283a95e4084091f1962e48794f0ea23e468d312226c418b693e1dc8515655c47c8f0aa9ae1ae1ae4aa52172a79a704ab4e8f8448d754cab83a89e2142826b8e609312a8792313658c6b91e21e558c091f59423e4644293e4cd27055a3e4e53d51c43c0a4af192234aba5e12623c4d94715535c4184492a2e4aba2e0d71cc0b6a388b1362445191e59cab89089543c35d2711f45c27cab2c429e1c4879551d421e9492612924caf10a252558450b125497))
(br 85
(k 2 3 0x2c464893)
(br 105
(k 8 26 0xa39264f8af2224bc4b85c8972dc25ca714509ca8a11e979724b48784e56112406e5cb1e2e61cc3d94f16c25d1114211e2e44a87710611e428a113b25e444988d21729c8af2dca685ca321c40ec578a732429c4b8b713e23d21044c652a41d9350e62853d04987623c4b8ba92a222428c211308f2e4498af12e25439952152648771060388b87321e5348c86127247c6f15313d5143087129a4e48c885154604b111307b25c3886f14e45c9089f1261528784987b2bc2bc73095242588548932e52904e4a191e4bcb717946415ea29212a253c97a7a2341949316212a39871244cf)
(br 87
(br 103
(k 8 22 0x549390b0825c6521e34448952658ada22254a88890914644b54d2720d12aabc889232a0a8a2ce12101411a8a4e448a5e24238854c1eccb1941223290a13432c8790e12f1949f085224c882494e1ae30ea19692724988b8cb1cc10a4b8912ba24ca69510762c6534a8aca21c9c91f5b40caaa8e21222a4954a459c4bc7114e2dc5086f22235c49ade2c206ead92d2a6134a094d11959490a9e12621410e5490f2342352f12a2dc8884f8da0ce448429924e4b9)
(k 8 27 0x11299822c4486732c124c912a5b4a906e1025182a4cb2223248ca1e08d194550c21023684e488ab6498514c92da61c9997712a0f65388907b5554d0a90c90ca254878874a53112726208d2a4cb08945c4a52d2461dc7311e1265c84c48794f34a444204c911e4b49c9232a4d706d3442525391710e53c8792e08e2144a8b90a925cb70224a69a349c978a692f5a4bb8815544a5530c21b44a4d126a1d4478b729e1924ccb92464c521061090881266538978e6548949ae31e2494d29e2224988f08f2dc68a7a25e12e6596f2521b49390f29e45c5b8d10f6065ab647c5386d4a4a893309a1a43d8711264d44a94f22491))
(br 75
(k 6 20 0x2dc3d88d26a254a79961941ec195290328b60c2398891451d40f62a8de0de53c9683e1ac5157712d58453c3e92f35263c4305528a6a4368948d12aaba9211ae339961971cd3533c22e3d88321e47952214498b1)
(br 72
(k 6 22 0x19e4a4204c321e0d49a84e4a722250c1a92925e43c278671161ac8f0f61b48c8730b19961ecbb92326a22c6791912a1cc8929a344498b1)
(k 8 33 0x2429984f89ea421bd2913129c4c48f047c93a8e4f88d0f65bc2394f25e444ab92110645c30c5bd2703d886408b90cb252988449ae5388f94f21c49c94a1e0861941d8c310e252378d710223e878610b65b8338da0ba929086989ae498d1053a4e4c46b8853242526b8e605394325a4bc309292f25049d8d72e4259352421f42e48519c2223392611a10842895154234659120ce32c8794f0ec378a10a28b92542d87d1125b84b4b194f21e0c44f9110da224338932e4a185512a1bc5090e14e0caa288d32455c47c9f076224658871cccf05391f25e6789784c42691a26c3088319c9697222c2547b04a99e688a321e172ad88923ca9023d2925e4293d2c24b453a9a15208f33c8f8549ae1752a228ca932c4491919210e4594e1523684e4978a32a45b89b1390c34bc8884329c1888b24e5c8678e62c523))))))))))))
(br 132
(br 102
(k 7 26 0xc311e1566093326a50c4a8d12325544d887033d470834bc449712425393309796f16a554d399927620cbe961246a3933112484c5102344b709389398a3044a89b2dc2dc6f29656c89853a3216e909432a623ca793f25ab184e88125e51853996444578a0867906284b58c50bda922f4508d1332254a59512829789e996246bf8af47c254c9)
(br 98
(br 162
(k 6 29 0x2dc969232aa53c16356cbf9791225253f1924cca588d27655c4c8a1a4248c9c84b8a74bc50d6d1232d25b96a1465554723209b2dd1f14a2f4484518bd27e1464e96319250cab07332c32cd9)
(br 108
(k 3 3 0x1431354bca7)
(br 150
(k 8 24 0x11f14f33c3991317a13e5384d4a9867a265a91906bab644caaa5253c4a51f09f195390b689f4a45e86527653c9a95316ea184eade0b185b0e29f9532664ec4289d4a48988329655456c9799e5b491868a9e2f51112f2942dc104cf14629433d1123e55854d7112f44cd696f12f5843a84ba462ba51d291292ba5255504e96e16e55a4e23e4ec5b127226b1855a2213a22656d2928e6b9210b6a7e51d433044e46b8a30ce4445092717a4d4274a716e47ccb)
(k 8 30 0x24e58428ca18a38ad8b715d0b52264a982484d70b71bc5386b8b71fd3d10a272678bd4a42424ed3d19404f47f4fcaf99f2661ec91a5244c9091917a6b96f0ca2dc67996060ac64e4658c30b529cc6a7a544a488d17a48caaa222664844f5272c2ab889a9e24e28e5bcb0a7a2729f8cb28627aa789ea2248c649560d709493531a58c618732d665cd38ab0a65b4aa9574fc388b72424653d29e2526089ca8e5a8cb17a575530a396e8f854c94a7a252304b086510a264b2ad24cca595117a25293860ade4fc5397724615933c6096107619cce8a524657451a7248462d7f2e23252f))))
(k 8 39 0x24e196304a59130fa08f35c754a49986096a252a38d127628c019e6ba7e274bb93331254ca59232863d89b17a5a8a29325b4698c315619c38a22304a39270a123c018a523048888314e6b96a5145588f13e5189999696949139222514428c119623c4497f16151c64a5e0b527a2de6788f28a4cc33c3454951d2d2be55caa8c10bd19e48cab9112be6b8539125b8444d719e2848d0588af1361648987522253c9d88f304978a314e3649986ba8a4a8a684f4a48c12dcb0868aaa2bc4f9412e2234514994b42dc6091e32d1f14514e16a5353d4642522f46789529248ca08a32861132e2969494bc4e88f15255cb71823246584f4d119619c4f8c92bca513f051c33d571865fc4f8a512e4e89b13d2acb710a56ca793f05599e8894313219ea2839a325a8a393d2e232444a5e1ae478a78b732d35)))
(br 136
(br 102
(br 135
(k 7 26 0x13309313a55c8bab6564bc855c5b99e98833d335942bc99afe19e3884ea9e17c33d490ad20c5252f1364842fe4984ea5a28d371331263f8b2949142534a793710e9a8579962926885249d0e6284658c313628ca992d1822ac9f8adaae59c9b85f29e628d90ad2324848f)
(br 87
(k 6 28 0x2ca67845c538950b25e4368712a2679232420679329fa5a26634836ada1454fc4a8b52f29e845ccf4640f69fa9a27aa995a13d4bc4a94f2e22c2b191922ec085386e142558790a723c45d3709d3443f8b7)
(k 8 25 0x992b56f09b8a28cba7a919655c42d5312dc29c5f0b71dc6081ecad4fc4657f0304b72be4f4c52ba4c56309d15a6c89892609ba2e5395f4d42b6304b723c0a745cb71fc0913148cae256cb293127655c9a87f4cc186568b70da4cc87119324a78464628a493a2849111e3042d44bc4a95215256cb4829106a289e9211a44bc29d454b42b6a299530655c9d9352a23149193d2beb189aaf216421c2ad3528a45c4a9630a123c9905b1171a54f07b464ad04b53f0d91312a44c52d07a1a414a8a52c9095106525ab6890b0a132629792ba14e55ca59174f416c8ba9e569590f2525650569632b617ca71131492ad350d257cb38872464848c8a2a2e53c4bca107b24c5143d8871cc2b99267859c8c92d2623d9571712dc5596311a54d4d)))
(br 98
(br 108
(k 7 29 0x13d272324b2846a4628a5694e14e5a87d14627a9482b49724228c9d0da22425c9197a28a2ae918ee2b6b690f45c4d89f0e62e4559692aa53412f09f19c6b09f24c5a95713b60c8b8c30ab2f44653343c3d95b1462e417c4bcad29c274aa94d1fc5c53d4d44a4c1)
(br 96
(k 8 22 0xb72ee59d2f1435bd552c64cca68c486f12e16e4c9693064cc948914dc27d39050d6f2d26152f3061acb896332256d7308230a16e555291325a42dcb909964499899ae68784f8a609b25d3f08b92ea789b9172665c4c895a1172dca193f4646245b894a5e30a8b81c8990b253c5592e4642049f05cadebb99e1851645cc4f97227222822a5209916491129172d688d16d0c44a5190b713727c5199129e15c27cb91b4d70c78205555bcaf93b2920dc5f5132dc2725ba520aeb18ad0cb53c04b8de27c9b4dc2f9ae13335c4089d25e9f84a53f1cc524949212ae4e46b96313e53c9f99e18133cad89ba9e27ca696327ea589793930635c9f94f15a32cad89354c45c9789f2b2464c292111a0ca6bb1a12e2aa634cf2c62344f94f2ad3d)
(br 81
(k 8 21 0x1172524ecb283dabe4d4a6826c7b30c368c913e2aa4484493d4bc224ab06f2b425225a5ba9a87848a9e04f89b4dd2d25e55c2e88d17a2745685aa7a534a78890da2ad3f06d1cc4fc5382f29a4cc4187f13e4a45144491926626a4fc4fa521864684f89498653d4d12d26a4644c9572d50f13f14e27c94a7a1374b49c979132224a792327a4cd2f0932b411a126b293343c9e9564b85689696a1fc3d81ed8f26a4cc535a709526e4f8b74a41b43dabe0fe4cc610a726ea18c487f45c4b49996d214244892ae0e61124fa4253c0f69b83d94d1222853f11a13d30c8907b29c5705843d96a4cc8c9511064852d2e40ae28a94a7e2e42355f48cd7)
(br 150
(k 8 29 0xf65389495a1ac4c88322e10cd71361cc4e8812ce08329e3d9174dc27e3d88115c3b813e3d89b27a45cd70ae52c9d88d1022744c8fe24c2443f9862ac13e0f61d49d87e136c983f986464bba7e53c4685dc4d8f68b92e03292ead94d13259cb708d26e4f4c69190fe9989b84dcb7534a78a6a665dc3481f93207e2f93f05f2e50f04ccb921e4f8a627a56d2308d15525c4f9432ee484a7937246978ac856840853a521b8752324ecb39134fca793904f87529e2146535c2423d84fa9e4e48c97210248435cb92642b64b8e60a79065dc9713f29c3f89127414ea195629e1ec770408ab21453c8315c1ec2b13917229d2f0ad13e8786b8a629656c44d2f2dccf)
(k 8 21 0x14b4a49193b2ae8b89c89d2ae9f8abb1a2ac35d3715b19e4f8a583da6ea7891ac224633d2f06ba5219e5954f2664ec878b714d55c27a94afa29622d170a69ae43c4fa6e1ae43cb28b922ec68484970d243c6189f26497856c4f94f58c2b632a7e2b63992f0733244a49c9211861d897956272325372b42646185312f27c8782489912a4e4b70a71749489b1712c2568679a22924e4ad9752c64dc4a53f4f4a693a26e10c9990f25e2748d5144bc6b919252b486789991304fa9a4ecb58cf4a42ba7e1dc33d210ab55c5b89996543c2d2948311295d4a79455f44e52f034a8a5d49c8572928b82b4bea7e9b89997219e43c3251710f4a49786b10f19e1a4b09172b45243da8a27225e99b1a19e2f2949174fc9d0cf0d74fc2754f26e634ab92f4f535)))))
(br 94
(k 8 27 0x19429d370a70c115cab93711a9986ba1e1594fcb78c112257ca7a4615a0af35c50c2b50f1429b93d1822d415c4e92e08d4fca70d72453313758c43c6095b16a8c89faaa2624789e96e2a66149a9595452d0890a292113aaa89b29e57c9a8b514235cac8912a48ca2e01953f2a53d2625a416e9e93a5fc87a5e0651925796312a2149886ba6a44c918b50d1274a694b26619b4dd0f10f25c4f4870988ea5b8ad89aa1e3025b54d26248c6086b94b4f4a2847adea9835c5495e214968c11462d44e82b9731311ed0f2ce2a64ba7e1a20cb35c4dd554f44512111e2a612d27a3d96a0e2278a9196152479ae2423782490a0f65b8418c9274464569465389f89d1554b52f4a415255ca71463045a91912211e1ae4985694625435cc10c112e21c9195b2ce5fc9d0932d44d4ad93113a5549e95e22e5392f4a4a798617254cab9691171ec5194d1922441ecad25e5dc43c9786b0ae464a997725c9995b27a234d9)
(br 68
(k 1 0 0x0)
(br 90
(br 154
(k 8 23 0x24d1718653426e1868b8952bc871312dcb488b93f1925fc2fab61923fa525dcab8a70b908c8ad25a9f85724244cc18f627e9886353f5344fd1715e5dcab9ae53c97850c5f4cc14e9f93713d4bcd904d8d930c4992e2665246b84ea2e12145cb92c655435c2663d85307c35d5f2d665c9f0d089d4cda70b9025d4f5dc27ca707cd383b3642fe99b0612e2ee99a1e2b6c58ad97f2663985c8275430e64fc29ab643c2e4d915c5b8ad84b8f6ab89d95629e55caf896ae26344a85caf2614aa98b4bc5e434d610a197221eb088309924c9d0b9254275b10b92a418d8512109d45d551611b4585490539723e856d99272968a28ad4642dc27ca72ae2e4ab05389f0f65c8b712a2ac570972324b4aa97d0fa5842b94935d6512125e2ac8c8a92929e84fc6b94b59427da70ee07b45d9705627e2994d0d757c5957f15622e5b8b2a6615c35d3b4a4cf)
(k 8 31 0x22e15a15556c5b95327650ca695e0d156d0f0af1a2c28688be26eb485ca46172609191611364fa5253c4e41fd294bc1313449d25e9984c53d29c2e45c53f35c10a3e856c56c428431ed3f296032ac25394d50c2524f53f71c4ecb716320c14e2753f0662dd9113b1ccad04e4a74fc3b9190692dca10b727627cb293f43c45c5089327e4e44e89f90f0e63d9a20a595e27d6b68c10e8793917c09f204298732729fa2613a5154f09f0d11a44195615a2524e8a92424e487a5e27e08314eb08532aa3052916e4cc9193b13e27ebb84c90a17cd194f2266b85385787313217c158a791660c9485d10a59c2b4a712648c56d5521c1f96f056a7e63468ac60a75ac4f9292462d8574a715c01727c8712655453165484574908d12ce1b429c49875242568571824e8ad9651ae9c83f9062b610e9993b43c0da4c88311624cd383f2428b81ec4e9232ce175551564cc9c8531823444c94f0a72b52f2e4cf))
(br 103
(k 8 28 0x16322619c3a86f22e6593b1ae2444f90f0e613408ca704e8fa5c85b90e24c4784fc8792ead88b97b266484b78910de35c5ca9e12e29d8f14d14e0f69085388a0da12621e43ab64e44fca71024e89a9220ada7e3d86925c08d8919b28458c9ca9e27e0768b89f9172460a4dd9a52c6cd94f3121e82647b1222052f0a927c2644082a5451b45c84843683da6a5948789f194664771024e84e89927246461065244cb05b8b2a1e4ec651221bc3a98913329c4f8a163caf11713a10e274b916e14e898a109a23c4889713e428830af0b72424e494a5e0da5c8bb8b6534c796312f43c1bd5b11e0972742bca711e16ca69134fc4f9a62ac23c4fd652da53c6592f2ee43cb38252aa90a498af09d25c1a44b956464c1)
(k 7 24 0x11e32ca792f1a22b629c4684e92332c2c8918d226445d6923219668865a1e1a25c95e5345153104e95e3a88793e17232cd709f0194af2746b9969989f85c9ae1d44594f2662666892613522e5486f10e234909532d21644a52f27215e6b86d1222ac8c8a325c4f4a695112e0f68795b34c01ed292bc9d13e54c4193356c2bd2f12e152bb88f29a13a69847a62252878d111735cb716513313b2ce4fcbb91329e2e48524c4a4d708a2bcc1)))))))
(br 144
(br 102
(br 151
(k 8 24 0x9d0ab13ad18a6afe53c9391714d23e2acc594e56829c5295a4d8bda6e26aae82aa5395a30ca789b0ca1fc3e88f0ea6c84c9622ae2dab794f34e9982753117716e679b15e42b4538af32c2aa8f9221321065491726e47d2d13115e1fc969531964dc5ba1e0679562aeb49370b72044eaaa1555649b87313a43cb4ada0e6bc8a691253cc50a98895545cca715645c33d0f0194c9224af15523cae93729ea485688fa9a6888f89899218ab89992b2224a48a09490851126786526e19e29cc50cf48d550c532c14a8f9a22624dc629795943150f09d19e314aa88f0fe53ca487536545)
(br 145
(k 5 20 0xb78ab851429d3d5bcb722e4d5271270feaf8a28ea33c5bd372a617ca788714d23c6485695e29a6092d)
(br 166
(k 8 28 0x554ad2dc608ab926524b78811491350e68f820cb72964c4ac9a956c4ecd913b594b9a1e1192b48b18611f22447d3526c1312dd0f2765789d8fe09b55c8f10f11e55c9d93327a52460b4e18a26c2f98b2aa4f4a593315e54d87034c4596333c618ee2bca487f136a781065688f47c8708750c274a3141047a828799618a43ca891310617cad97d28a53cc585ba3e204439351b2938569a20ad50462919055d532b45b8ab0ad4c44d5450ca8f94b28618a9d852ae217c1124e8f62622bc629452326785694653833c55829c6795328a4e8ab5049d867a1e1cc408c32b44d9490af28cc9)
(k 8 29 0x13705ba6aad8ad8c513d14328aad94e08d4f55115b5fcb189ea6a2c49b8d945c55c26aaba6eb4845d455dc56c9a90622e5bc398811564dca59590fe55499a6215aa789b98209a9451b2235171565248c8712ae2244588f10e20c2b4a72b2304b7a8657c9999e1824f55306195a26a26a514529492fa664559530b6a6a98aae10cb70be1b421ccf13d6242dcc115e5651f13d02dd4533c9b9492d23444d96f45c4195f14349c3147f0cf2bc4dd310cf53c4dcc113128d3b05694150cb78ab1464dc9391f2666482628f8c52ba324bc8c11b2ab95b2b26248c94914545c4d53b1a2878a591f21e33cbb93326e4ed2d))))
(br 98
(br 108
(k 6 18 0x49cad1321721962952914d54c26d2f0a545c14aa2aee1329d8978cb26a9194e2de3686591214e9b8658a725c0ad49ca7127324448a529e4e4a317725254c4987f09f5350f17722ea18c1)
(br 96
(k 7 29 0x23e58c4f90f29a1022b52712e949592da4cca78554b729233c398ad21e97897aee0b69369796b12628c2085321e32c8c94f2e4cc8a59433125e4a490f2ca1ccca98b26660c899272b653caf9630b713e9c897aa62aaac8cb2fe9b85549b85f31a624a5a7a5b4a99512ee564bf93319e53c4a5431726b8948a1a6e43c54d4d2be2869394b22e664bf9394ec2dabb90f30632ca193911f49c4bd372fe664ab0a68de33c2dd2f48c35d57)
(br 81
(k 8 28 0xbcaee5a5972524e42dc7f12732c6ad4d15548c2ae3fa9225ea191929e1191fd1709c89f232234b89bf17a6bd2717262cc792d26e55c648cb15a1cc2524e49ba7652c8ba1e21ea7ab60ee15b2caa290f25214aa18892322764bd4d2dc648aba2e32ca78ad5bc22e27d392864985556f4cc0be1369c96e534658ad0e653c55a7a2b60a527427a2c9554a458a4e2e4bb844a6e13b1723faae2ae4d52309aab65a44b94d246a789e93545c4f4a6a5a6b85346f22e14d5149685ba4645d2f31e15a9e8d7172464a7)
(k 8 23 0x2047712e4ccb99272b624e8f89ca2e22e6b897a8665c8c89b15b48c9e84d50f13b4b49492726e30c33d2f0cf50c13e3b8661394a44d95725e8f91711708d25ca709d95733d3d0d71263d92306ba5a26eb18ea14e13d12929c6ba9a25c8793e45c4d88f95624429d2322cad0275295348c89919e47c29a3d89d99e25ccc836a1e2728f95910f58c33d171860f22fa8a27255c9795954c1eca5ad212e9b84a47f15654cbb89b2661f45696f25e9183c8590e21f4ae8a289d2b44e4ab08b564d484cb225e49984f91710a17c3b88314e50c4d93712e1162c95d2f2244918ab4a4264a1a7a1568ca6a11f14d4a52f2764dcad89799e1e4d48a68cf43c369631ae4f48c9174b4b7))))
(br 94
(k 8 26 0x53811a5045294e3445aa4e6bc5bd8f50c45cc108f32ca7a7a4dc5544e8d14bc8782445b4af28a4c53d1554bc3a97f47c16e9789724657c439272765fc1e54d4cc1a945d552a62c4a78a0af2ab8c90a99374f4ca8732a25645c8cb2aa053aae2c53d504a6832c6094d0ea9e93a19b5548b95f2a6534d290f1622e4bf9654a44288c96a25291845d3d514d71173640554a92e51f2be294505272461c45a91712625c6caae2bc5894f0aaa620af15256ad228c6c86ca461462bcc90ad25c29cb112216287a5e35c1ec5b8a34a4246af94f23e9e81c4578b1262644ad087324b4814a7a3626b92d0b51f44e84496e564a1a9a13d5346c9174642b46b8a709147c3891929a3242c50f32d35)
(br 68
(k 1 0 0x0)
(br 158
(k 6 20 0xb2913286cb987162b599666cd497126658c3a93b1ae48c5349391705ba4e9495710215a559192de514688c12d49b939)
(br 152
(k 6 28 0x4e94324626a33c5c9431b213747c438972c656cab88f9653249390f2aa0cf4d48c96e48c554324632caa688fa2625e6195a2c426a45cad2325e4a994f35c534d111728c6096f2d4a88a790f1ae4dca994d32c99939)
(br 171
(k 6 19 0x6492329e1fc8786d0e20932e4a295332e50ca795933c528c309d25c2dc559372642b4850a193a4dc8797313647d910ad28c33c5c9ae14e3e8b1)
(br 70
(k 5 26 0x11f022eb885329e504b93122acad10e2643b8d111e679590fe24ca489d1461726092316253453519)
(br 62
(k 6 18 0x1335349d14e1928f8d3094a9a3685f25e1fcb28a512e2c43044a4a512e24c9185a8c12a2a684ba6621e6b85bcd726629c5a8991a624d434b429c58a9216a8c8d9)
(br 96
(k 5 15 0x978cf2b433c6593b5ac2b4a529a25e5546796b15e47c5b91712608252a521ae5895914d4642e549)
(br 140
(k 5 18 0x5accf15656847cb521e5345588faee35c2b51714d294534b74d43654314613953d3311e50491927)
(k 8 26 0x16e979271ae0b2aaa56844cad4cc554a18b7829c5b8972ea568a935223d551554cca7a5e5642b4d70291dd2d33c1ae998c32fa49c9b89b146bc86794a14b2864bccf27658c918a51261fcac93721e35cd1067a5ea4823cd117258825c438a919224c6195a5acb99171621fc4d90f0ad33c528c792f19e14a2aa6796e26e87867a260cf96f2766ba8633cb996356c15a5b4bd9734bd174b44bd4915348d290b912f0579965f4999531262ac4f97710e6788f032c8999e2c4ad2dcc88978e20af4d55b21e96856afe5e427c15a8b99e2ac554a70cf1dc33c591860ec2b5730ad194389692b226c52a725251f06789991725229d4311643c1164fa3e4dc97897a46568a314a26cd904e90f047c6796a948992ee14e6c87119630c6b9270605a908266407b194511462bc6786b8da264c91861c4969432d4248d92743252f2a29a8b111f25e58c56d55344ad0b75254d))))))))))))
(br 102
(k 8 26 0x1271122dc579632765743a893162314678a3a7a5fc09fa3e5584c54533d4118624e9e8b128e19e60860a5a2343d8a308f9566580cea295f2aa52d1f25a4f4af13b1452dc8f0ad2762dcaf9a71964f4b3aa6a685593f15e514a3a8628e0a75351f0d21ec2b4c32c632419619655a8e8784fc912c22146c8930da22c898b12c657c9d88f99ebb82dc8791e4393314710e1ec1a6a39452bea9a8621e24c6493b26633ca19872bc33c33d472b64cc32cc393347cbf8e61875354f14728d350b7049d8d112a395f15a314194d919911a2ac3d95f2a6a6a8a2c42dd631594cc4cd5d0b74f42dd3514723c2dc4399e3242dcc10ad2bc504579451cc33d4f146918514a393535a5dd6b16224cb18365432824ec9695a43c50cc519e3249191f0ae30517)
(br 98
(br 108
(k 7 24 0x538918584cb0a624c37a4e26c558572769f94f2664d49c891848ca68ad186294a732c44a3e0eea988b84b88b2ad0f091a4e3f8731720ad2725389b0e614d24e4f4cb47ca98b91ec15a9496f0fe5dc4695f29e27c398ab28c27cc1)
(br 96
(k 8 30 0x32c9714660c3b8b74a4c69652661ec9e95913b554a58ad2864e52d2ba1062e4bf955196524ae8114cb28654cd68b0abab588126660c9c9ae0a34a55f03ba5aa7852c96a5243c5953951c33c4a54729e575791272c28f88f88f84191f09f49c4ba1e2b4a793f0b132d2d058a52a3889a7223e43d49127574106d18cb21e114a4881306292a994f2f66349c9aea6811425c5b1962c4ba8a328e968b0a5214626c16d4935c26d632f250d173322ea35d23)
(k 8 27 0x328cf04b9672be52cb496f16f51c9ca9a4ccb704593925a30d4d51415b5ad2d4fc515230a396e9e83c96f14d19e96aba12925a5ba8614315620c8988512a26cb19270fea394e27a4b49c8f62345154f12909716e4a4a4a1e56ca59af17a4cca18891ae48c1aea18f653c27cd29292b61fc5e8c92e45bca713902d92935d354fc5353d1451cca30a392326a54c5599d31a4f4219bb31e33cb747c2e45749488d1464b4b545c35c16a9396126a0f640836a1e2ee6791f2dc49c8f8cf48c4b48faa6286204990e645c32aa29350ce294be86d1534b53924428e0b2344b89ad2c64f49aa9a4fc2ad2713f47c1cc7b13535c918a2a2e5a843c6b96a20c2c4972463328f84313533c3393f4a41ae9491727e19c3784f96e19e55a861131ae26c4f93916e2528f91724e13e458a32d433cab0de28a4b85114a5395a0d712e949430fe57c3789f29e252448ab0c229e368b91454e49185390f12e1bcbc93d45ccb)))
(br 94
(k 7 25 0x28c13d2ee6ca869f8c929c608b385892951c938872825bc44a1e14e43cb512d1292d442887116204508a52aa21e2c4931724d4a28a735c4a4d301d4a093f26a58c554a32a6a188911e575290ad534bf9710b91826b86b962324a7896a1e5782826ba869985349a9332465046c95a4f45a91747c10e25d2d27a1ac4891f1121626b99612243c51469a3e1e45a894a5a28c45c7526632cb7)
(br 108
(k 5 18 0x45cc289f9172c632421a8648c5285f29a53c4286787b43c3f84392e30c4d91f)
(br 68
(k 1 0 0x0)
(br 158
(k 6 21 0x1ae9489b2c62dc99945096a525794f0ad49c2d42b96216a5195d0cf3048b9410af32c4fc6b8c35342bc5aa3e1ae47939)
(br 83
(k 7 25 0xb934c4f8ab26630c988cf0ab0fe1c46b9130ad4eca188f9434a451cb915e25250d3f12949c4fc6b8812722843c8490ae1fc938f615a8b858a4619e28ea69921352dc3d90a5a850cad24617c3e95d23e4e4648679561fc4292a0b50fc3d86712a48c9397125c33c8f0439351925345b96a30ca313222e294cb05a9172b48d)
(br 101
(k 4 7 0xca3048b8ab23e16e5c881)
(br 162
(k 7 21 0xca2e5352521ac3a94313629a30c8b8c912a584558b914a35c2bc33620d4d0932a650d352d45957f15325a488a3ada10e5c9172461a4a099e13324c918b74e4ad11e24e51c478792c24e4a30971864cc648ab11e35c5c90a0b74d4948d71fc5348d)
(k 8 26 0x11f584b187129a664c596f2520d70fa52caa8cf4a4a18b92c64e44094f14351cad91f0b91ae25d1730468a5a1364d4ab06b98249c8f9234cc16b4ec5c86711e35ca38a393f50ccf0c12943a85ca4e28c2e4b10c143c51c60a7209fa525dc3595b2e21956145c50d330870b52ee2accf1628f84ecc11226188b85c87513f09150c25d5b17747cb2843a9e056558a6a8e0f68b96a19ccf1465045888f12d30d350878872862bc45cd126a35c4ed334b4852b406535c25a2ac688952be5a4a1a9a59c5791f33cb68948b12aa27d5d18645c35cc12464e42b4752d4478b92dc19e948b10810a695a15a67a52252618a99321223a89b17245d2d12916e4a85889d91713e22ca68871422545b99e1e44b9414e444c8f0aea5245c5b9826980a14a4cf29e214698c918648c9f91f53451cd112a24c3989b1272e4468949464cc7f))))))))))))))))
(k 1 0 0x0)))))),
(br 118
(br 130
(br 96
(br 136
(br 132
(k 7 23 0x27c5cc3b86d0892ac9696321e0da112548b5132958368ca7044a454b321562ccb6865332a59391312f2554235435c449d213142cc8106d16a2ac9b047c8955cbb95d05b13b21ca691f23c408224ab1463286292e07523c4d16616f225674f410e07e629312ac5d88f966484408b22962351704788bafe8fa8a13e55440927131234bf)
(br 97
(k 8 26 0x77484929312a65bc3289d2264fc9c92311f12227c1122b69c955434b68a911f4a46884293a5692b10d2a25049f8850f22a5250920912b44587b0d64ac7309b09d28d3149c093a3eab88354cc298b2e65449f97b2824e49096324a1acb584ea5648d0f08f91355c8a91e1121dc7f098a4e344b787f1222a48a90f27a4948711f09f2765b48985908e47ca094d0b893e5fc87a8a5543584910d2745e88715213a9285aa629387f11e11e5149e93116a9face0ca2a52d)
(k 8 27 0x12b4b48b9362b4b693d10e504a891f2722249084da8a5549496f2862e26293f21a18a272112949221a24e4ab28a1cc958bd0f22145a4a184119e674ac92b1166148f9552b44e4b51292fc4c839955272549250ad11228c9d0275452b415d0d2f22aa9482c9522640dc51a720592b48fa562723585f86d10a0ce5e91226216436921252514aa86b10a68859cad11221c4192b30a47c4c96a4d89c95b0ab5b42684eaaa1ac4c89f2625da4e09d12421d452f61b4ab87f06725c4c93f17a23c2a56316a1121dc4790d2ac1648697618aaa85a95a0ad564349291124f45a89913e488bba3e252598a295513a5e4a687f24a2d49e9292a223c8693b2564da2613b13b2b44c8890ce194b195129a2fc8b88725a4e43f93d14128a1fc8b96310e4b4a893927a1a93608949caa9222741a29392122e4fc969391525f4b78bf09f4ac5d89d164238b30bb3145052513923d0f)))
(br 94
(br 104
(k 6 20 0x8f15609709b23c55849294408b8a524acba88512b2652d0229792c64c43592b2aca38991061dd270ab4544b54326630c4a4418650e22445588f28c4cc10a4d8971069384bad650c5948f22a584ad0b495a30cbb)
(br 86
(k 8 29 0x714a5d137a654ac9252c65e4a2a4e01c50d10a9392528e4ac9b176224244830712acbc85b14611c5988f4e44e52304349e92549c25c3129e564328ab4e4238b311e5056b1274fc30c0bb43440a725649485b2c653c8f922136bc82c8c2252548489122cc26ca343c30c4ec2d92327e2cd29266b680cf4e48f8773126c4ac96910d7049128221a4496d24a194bc8a910293a8608fa529394a2868a8a2ac21291dc448a199e694b18b322e25c5597714126a4f4c0b124fc5491528a58513)
(k 8 26 0x2722721cc98a5292899055a521cc8916b21e294998b20e24080febe87b2f262c558b5146604969232529c90f1224e8329795142624e52528a244408995844cc9c90f15713921e4cc27529334558a3a765445051326223e43c834944e44f4892448f10f0ab11220c87844a4a2649b2c22689c892a4644d430890892525ac4c89726ca2933095a725151728649d15089aae5a4aa87312e45c9894b08795555d2731251409d49c5a95f3522ac6797766c8b893a8a50426cc31065cca593b2de9c8792865850d0ab10e282548690f620c6190f28625c4ca1221a4ccbb099a722962269d89ea662628f9532464492d0a993a2aca09294944f4b0aaa1228688b97619a2769c90943cb3)))
(br 143
(br 59
(k 7 27 0x314244cd2c25349289b15a434224bb84342ba4e569150ca4b4c310a112468344569992564f44497949c2f88329a314b088f2044a49d1332a67489396a0be30c114cd0a3534749254c41a44f8b52464ac4085f13a4b4988cd1d239866a2e29a3a49889d22e19c669434ec13649cad26622c4491506530c9693144c2244788128a1cd090ad33c28c6893213b25649c9694522e344569361248a8e921222c3a85f14650cab)
(br 139
(k 5 13 0x4489593620c9996f0989125989d12133ca1890a4a3145690d)
(br 147
(k 8 21 0xc35144089113a50c4183d9d2146345311323349283111221426cab1314242acc512528a3a45a86898a10214a7495a1523a4850730ca908409121368482047108a1e411491045af25698f0ad3a4122688621d2418990a322429485179112548b69434852915728610a4d95615a4e93e14a224a689b0ea5d45a8a928a2ac9589496526a2daa09552ce2ceab8752b442859d294f418a5189b10a22ce906909b4c49d0ab13a2a656a4a6788793b15d4a50d)
(br 31
(k 7 20 0x62c0375149f19ca58c32123149f84910919a25a929311594541664f8d10e6494671d213ea6a8e0e6424868b361c26c0d4574842ac2b48f4ec2b41562588a8ab16a89a8e30c470be31642423c33a8e17c8a99e09b55c568b30964ec6180722a43c9f85f04e1fc3385e19a9986f)
(br 51
(k 8 27 0x8f0428e221ebc93e1cca695d2863a4a5852a4224267890a622c254ca2a5a18a8483888496d2f24c5290b20bc3792508a5344c8791d22244d0732d408d23c9b102124a30c3a26598c9862aae226569872a60e6c599f10628c312660a527c999092a6b785f0ad0b31a22a45a8ad44c3795310667c43c252879312ae898e908f4540d244a1211e998b526c2245699f27a1ac378831164082f91315a6783449e88927ca28ad0c56704a49f14a2cd134344c4548b78d12ae6699f21a2b45b054902264b790d0ea23423d530ad1bd3b)
(k 7 23 0x62c528628fe1a244ca188523c9e9251d21cc56896851d0f2146693b2b24c474842a12212598449091669086694716a1cc74868909214111471e42f8968de2e25545599e0c54a4389792d217c3582b0f6164ac8a91122cc7489d0c48a82ae5649f28626c9289f8563a5470f22aa6785f0de30c6914528230c2f93b069484565150623a46795a11e2ac9d88309f2cc3f875096122a18730f63a46886f19e2b4618b62b826d6724a43533))))))
(br 150
(br 162
(k 6 19 0x295230e949ccb9672ae4d4479512e256430d130851273a52914f504215170654844a45f91729a6242c89b24223cb0931134848b3)
(k 8 27 0x19a4c42d93910909c88f24649c928912b2988452ba348b78ee24e1f8b505994314a49ca393f24a565312fc16a2cc5f86d24a275312b2a981a92514a2c89095238823c9ca4a558494408b31c53d011e848731664fc928e22d455a62484b78bf132269291230d242423d0f08149c61455d614a443ca396645c2fc4a55744c28d3d0812d44a455ca1af25494d15349450c899560ab146156b7a564fc11d130e629e94895aa628622694ace11e9992512b51c4e4584cd48c2ad1716cc50690fe2cc369612d22646690a1615442ae8989e84fa26a18b0a9e4ed290c31ac28d591361225589486917654862a2e157314731432c652ca393322e54ca7aea156a68938ab4943345051322e2a4938651642529191e0d29584ad61156908246348bb5a4b89272b212754d250912ac2694d4c4d1091a52564a192b11a1cc4b8832c254c5f840a122d4548ab129454e9))
(br 138
(k 2 2 0x4d8d1)
(br 157
(br 52
(k 7 20 0x564ad1591c444a421a2a28b0a4a2462cc4493933415a26ca7933484c31235bc55c8ba123147490d0874a4495410ad54c14a8684cd392562fcad12115a9289498a504848e949c0ad4a53344c186868bf10d2cc2fcc517642421cd11772828993310d3a50f)
(k 8 34 0x2b89b2f24845994f2664acaa88f4e4534c507e2a4ac8991213449e826d273a45283b89ea4ea0842921494272998891321794aca19692ce4f49283f152264aca4e24e908a545c1a23a5270ad4e4598620ee49d2909b4c42ac5b09990d5051308711316a3b85f28a2a49392912e26c50c851d22ec598a54240c51a2938489762d45f92509b48c770772121984e8621bc4247507721c166848b62124c862a264a42de93a822947304e9661fc4c92911621ca08971362944299a2b61363b94f286124b389c92e1cc49c87a123344cd250b62cc98aa60911392ac5f8339662d49b28621e898488ea16a988cd1252947490911316c26c9913427243423c851214a4515791362522685b077564ad2621fc4a4a5127274848a90a921cc3))
(br 132
(k 6 19 0x91314398b555ca99171762945489b262136a2826c4587514a245572ac214558b620c1462a52b10e59c8791e2cc204e9)
(k 8 27 0x5586928a50cb68a89a2938cd2c24347489290f033a26252ad9851795bc2095908e1222d5311214ac3a8868d62524d4ac89916a52cc513915a344b78bb0ea4ac628a3a1ea98314b79462ec68a862a67481d49115a44828d2930c22cbf49c4349c947256534aa92510d1464d93d282252898d11d225226d311135bc5f88991e1d2a9a6610d44c1411ad274a4b9893ac623c59c44d0d4cc4cd3512754ca582fc99a264d54309b27a2fc999632e64d4ca84728e23c49d2528652d3912958454c4cca29614e52b1273a48511321e22c5f8a315211c929391862d89097d2de54ca284a4c52ce879130b214f314a29312c65343c95324a224651362743986b0e221e242928712824c44c91323c5483894a66aae19a4c49087313913d21a18a989790ad1a25d8a913256426cab296ab855a4217666a4e21c5297345c0a22fc52a1e49d3f))))))))
(br 116
(k 8 26 0x2ae9d94f12d24e53c9d2660de275710f60f24fd4103096a4381cd1f29e4f44b9232721ec48ca525a4ac99a8a152152529152044ec8a88893f27219c3789713e4952727a5845a8a72ec2ec4d85693a4889993908d21caba1a28a3284cc5297624529147266478969562322fccf027d45294d11531534b43293916a1f44796115621cc508c8a3a2a5042f9274aca69430ca4ec3b87b12e29ca293310223c5d8cf17e17e87a1218a4244b56123e26c8a89d15e2ad31)
(br 136
(br 152
(k 8 28 0x5d8af16629cbd9671092ac29d4b29218a9c84e4c548c07723cb08ab29662ad218a8f91709b18a9384586917e29c628812d42648d0c51672cc4d85931a20453a524942f5190538c517e2f4478b08ce2bc5985e92b14e4884090627c1b5290369565185e8f68484f92913629c2c86d35a1ec478af154890c51664a48f8bf08116a53a7e14e23c959a22122ac478f20d149c5388b1275bcb09672521b42f54128619428c6897b0e229c5988d13e3e8bb90e4fc2ad1712930d151694340be22a689392f4a6a8a0bd2649d)
(br 104
(k 7 22 0xbb0af1324ac4ba5a17a368a714623c4d893a1e1523082a44c95e8a82bcbb1e42a45147517a4385e843a2a558938bd0bb0c28a95a0e21764ca420f62bc264bd0d24488d16912d2424a48715a1ec4795331428a10a94a4e2341168a8ca23c48d0f2ce1c43d88a8be55c49c2a5290ba908538a30f21945788d1b40f65487d11e28c3288d2242b4539675842a45687b11a628a18c513628c249592261f49292b2f2584478bd4b4c3)
(br 138
(k 6 24 0x18624e4a4aa94b24223c1e88513a1e4b185497628c13a9398628a30c9b0c34ac5595a5e4388b52c228684865)
(br 84
(br 78
(k 6 18 0x2cc27656844a7e23c598cf2462ac94a4a4e422e5793914e12e91a9215949c3688f19e25c598891c44952b03d95a1f42496315e1b4cb92b1362251314921c2a92d)
(k 8 32 0x378bf2761b55724645c418b694d17e67449897122186c7939059554c898525658c5187149c2b4a98af464204870b497a25c398bf2564e41ed550d60912525e8c31468c94d26c204a714512459c8f09494d49c4794922e29cbb08c97a678479562cc45c2ad272d42ac23e27aad97a448a716655509027a2b91e2fc399292f52d02448fa522cc5a8972b450d85092264479090e24ac5584090f22e2644799510e4ac38909156a4a4208749c6152911f4fca691724619e96951055a4e5445d97322ea18a08b7a5a8993912b2764e4a6969322aa89592949443c898b322e5cc55d2129a5a4a89252464fc94a9225a2debe9292962d4a895316643cb392523e45ca692327e9e89393921e44cb992b2ee256918a70fa53410e9493e6182b86912e10e2523d8e65f84ad270489869495a16f44c94949204c5))
(br 140
(k 6 19 0x558bb18d435392b25045553f08f9222d94d0ab2242445512329c678490da5d4ae82048921a17ca686d1465a8bf)
(br 60
(k 6 22 0x122434cc92b13647c9188121e30c9494d2d2214bc93916a52492889212129272434579791462244294549ca49252124acbd)
(br 72
(k 8 37 0x4e4ac98130a574a894b32e1c48f856a520ad28a6182497a58ccc89f10e61494ab6939410acab69d844a2e1b42b44492e5cc9ea1a04693b30a9395a5d88f19e2cc9f8b38c31594ecb1a1e12119e2525a49195947cbf96315619e5d88f12143c484b30894f44b95a434aeada11f21a43c678bb48424887a5225cae8bd27ab089e9214ac12e0b24e9852c60f6619612b49e8938e21b4ae8b35544ad090af27a4e49902da522f44c88313a66436957302194ba897112574959092764fc2e2b489f19e4a4aa95f2824ec918b32c623cb093f5151325a10d10d17a448cf2a25693f0924ac9690908b9664349f8af23e48c61a7a674225850591c44c82caaa2747d0c31231854352721222429c8f0a721a1ec9710924e4f84797626449c810e619e5a824212eb4a1a9392b2aa4f44c961252194479bd2b4544b490943c44c8b90d2ccc5)
(k 7 29 0x62a4211e54ca097713e2ec5e91714e2045aa560e69389c8694a4a6a122b41325a927156578518ad26c04da921f4bd224851094b44ed2505a8bd2bca987b24e4e84848911316652c8b8990f61129498a1324090e24e0b284aaa12728c5a9860b34b425c5e8992a630c5d9672ee2bc21eb3966112408a70399125a94d42411a55a2e226a892327e49456a7a242a290d))))))))
(br 134
(k 1 0 0x0)
(br 78
(k 6 22 0x24e30c2ae604ad25a4e49d92114e49d290aa17f4854529a1863e8938c324623c03e90a924b4a794d226bc8a29022a24a8485252645655510e0c2528cd)
(br 146
(k 8 29 0x730b48918678c329e569535446694b10f4fd2924e17a5593b2a42a5211215f4969312c210a18527ea994312e5348f92d12923eb09192a221e4a4a88a748c5d98122e6694b087a3e21ea398712e45c5856d1cc48c4cd6944cbe833409243a1e52c959434a54f023ccd1334a56931a60453879232254898991949d82469691e9885d9561521b4ac90f0e221c6185726650c4486519a4c4a08a349c2526198112e56829ccd1362a45696908f1322b4a52fa4cc3d931484d1)
(br 86
(k 8 32 0x2345989f091a4e59cc328e28c998970c312708648c3d94126a524a796350c2ed212b24ec30c5f0c34cc4b9a21a221430d2955c5a8ba83d9a24ec3454516a1949115724e9585488f26417a2d45995950d17042a52184b59590914842155712e45ca50578812a4529592a24d8a192b2ae53c8b861a929c80b628c5aaa6578c31394ec488a51a25649088f46426cab1450b30a9455290e2604a08b49512444a55703288f29aa19192c61c4488f228a9f8a4afa2d4398a6956898428429862444c89b29ab0859848815750d7530c4b91519e9093d16653c91848a2665450c90a8a20439a524645c490a9a2acb08a522427a9c8912b6272aa92b23e524ba95122a44c529170ee2d45596114d4850f)
(br 144
(k 7 26 0x49c0d15143c8cf2e64b4958710488a7344c31021d49c8831662a54305496307a5fc6787722e4e440a862cc848790ea20c424b529a43d490d12643e8ab1360aba869485d45595d2624e54349cb18958d1584b996507b4b450d3f09fa8699896a4645c87861a9a664c528c58519)
(k 8 33 0x98847c0ce5ea8e94894aaa1e52712953c5487d2565344c48f106564b19a225a48c449470f21f4668a710e5dcb69590ca58ca692b26a524989413142449895617a24e618992561844295d2920ee5585595220423ccd0c529ca68b1a2a84893866a46534a9931256524b1afa0a51293351f2b24d44395129e48c345150d14c4b1ac225a2f4b30948913448fa7e256294b50688c52ae948b5166998688b545c544335311565e45496127655449c4acab8a72ce52cbb94719e4d4a199117149c49d510824eca09332aa8485e8f621e30839a622046698a18aa4815e2a443891264448ab204538b311e8c8519332ce51c558af2b22551502652711e454678bf13e5245393b464618ab18a9189e81a49919e2fc53a322cc2de84a2a5044890f0ae314b503499b028cb52342b8bd2ad0945d390cd1862a4ac92909122447894ad6504989610d14b43455710629ca690f1362cc5a8558a742545)))))))))
(br 132
(br 141
(br 98
(br 103
(br 170
(k 7 21 0x9994247c5052714f4ec4ecc287535a564d197b5dc2bea09592724f4a28b2ad64cca591f4ac47c9daae11f614b30c11572be4eca92725a4a5a222b2504888b204f24ca593b2ae1228f8a11b41d2a7a3a12b69453ca111f302938bba762cd5309714a29c518930a1222665a515d156614991528b89584f2a661c8b93d2ae24d351572964d4748c113528a509390694ec4ad130a144579)
(k 8 33 0xa70913a4528b50a78730fa1341cc8f0ba5951d0ea1e45a9912a42958d132224126a79172ca49c9aa722ba1cc9c8d21d20414f49da82585810851842452113d3041ec5594208714a5088943453d4b0549654e55f0a11694ecaba622fe47429ec58a78d25e4b695f55ca981da622cca59391264f85497a1572a4368bd2ea5b4a294b2424a49c85f1574bc8b86910e49cb495f142888ab8aba2229c9485f25e54c5099f2664ed1f13d28252c1e44bc992722944b0a52240caaf90e0a70b61ac438ca4743f94153c282af8bbaae54c9794f22e5e8888a123e55ca588892e4f80eeafa9e49852d4f28247cab0539452ee2591710ed385e8a31854448f8ab3165bc498a0a9e55d274ac53c53d7f32e05594295a822f4c391f2664ed13))
(br 152
(k 8 22 0x24e2ecb38b2a2265c5bd3d0bb24c99850a9e14b2a24ccb593e4d449aae2f48f8a08b290e1cb504ca88897abe9932f21246695114e55c909a74ac1264c8bd4bc29695a5203f8e2244999692f214e444b32ec5e88711269caba7627a9c917049aca29c558b29765e44389f2420eebf85d9424444e4bd09f47c484bcaae16f2d453ca32ba22e54ca1aae30a888574a369455d1f1574cc595214ad5f1572761d23044c89f2de4a4cd88f94512225d532beae9650fa2820ee9d8a0aae25c488afa522524ec4b89169c0ce598b60e2b78488fa2ac95093aca2ecab8ab14e2cc4b84a8fa33448a2e13225c5384b92628c4f92921c2541e843aba1f4574748aa12a66957604635110c287d4448f87713b7442ccb122e0e24987907728455c439114ac21ce91b429649cae8cd1764a4e88b1312b395f0a14aca99574d555)
(br 96
(br 187
(k 8 27 0x18124e4f8508ee55c289531391d417321ca14d42ad5f12210a2ac485112d420cb114a2640ee50a2e0439423f93928c0fe9a92b2720d842a5e272598284a365c2ac9c8a54ec1fc5648d28666c8b89a945242488888d20ca528830fa26454822ace2ccbb0558ee55c438d610e1769d87f08e2deab9390361acb392f23c284a29352d25044d55710a4ec195132721525a4519214f44f5830bb272868959b92765bcc19124b89383b9562642ac5708e0ee9d96725e4e51f)
(k 8 22 0x2ae15517645ca161425cb9a5e6bc28527050aaa9a8c294f2429d89a93b4f45cca296543c6142aca127620c5188f32e59c598b62fe142aa93b31a23c558b3242276514bb16743d690a0a9e4ecb99970972ec9e98544c27c43843c8713555c8b9272850d0770775fc5552747c22e2aab79422ae948a31292ec594a994522e99897a422522ad4117949c9e91f4ac5048f85b4e425cab8aaa5259c8b82ad412f29392125e24e5d8d0b1a282878aaa7627a30aaa95723ea2939444156959391424bc589691521c4614b311e2768683487324e5a4c29762ae9a88b9110a94ecab99f31647c1c5270bb44c5a54372c4bcbe91324e1c49c9436bc1529c8971422f8b38b322e2eca98ab8ee6bd0f214059444ab12b2844e4b316f4ec1568b8a516220ca996732e87893b0612e5944e52727c25c8f1651974ecc385f2724f4c086109721487895a221ccbb12747d93))
(br 59
(k 6 24 0x87811490955244388cd13223c970ae12e4f838b0a0895dcab1692560fc8b98f11e15c4f8ab58412e558e609125c5f0a34342424f9761a42c4668a29330aa1f4bb1ec43c8709f47c5a943)
(br 89
(k 8 25 0x12e9d91111255c67d1f17a2ae21c9da1e2c24449ea3a0ca444aa84bd3d4ec1229da1a44c4ed4f05d9225e8b791255c5549da3e0a7264438ab27c22e428b112e122b487b14655488a3a27687aee1761ac2b85f0da514548970a75a433834aaa22e8e90f0a727c45c97a4210a27c8896210a5cc888a9226268264a716c43c890f625e2148f1970912ecbd12917d4ed1f64c07e9e8b513e2768f8ab8e612221d0f09eaaa1a45489710a5048798d44c1cc8797a10a11e9d8bd434264518a910f2f44b92153c654948bd0e64ec8b88722585)
(k 8 29 0xbd0622d45d89f0ce17c1f89d8d21210f644c9d85f2f249c5394a444a109921c142528692728684b91216c21c8514147c2f4428872aa0bc2d86928608e4bd1f1424cc8694617704628c970b11064d44f82708e47c339430da224878be554294870a529ca090d0f614a9382f0824981424b8992824ec0b8231061aca510e17c9c8710a6174338e922205e5488516a47c5d8e61762220e2448650f614a8686725c878e915c2f4588a91d2214509560e625e0972852b272bb887a761443388712b2644d5670510c29e8438a61563c8e909312e12eb38a72a42085285295227c5191212621c748a90822ec5f09992e3d91e13204ca9e4ec4795525ca117a0ca2ac5a8bd114bc887a3e14a2648e87d2c42f4530d2444428e90820e615c4f86922221427d2717a2d44b91213e21e558b516d69))))))
(br 89
(br 140
(k 8 24 0x54c272a9a6a2849093d153276aa8488bd16a27cd38b114262457167584db89caa25741532ec448a12e6b3897272a68338668a15bc2153b1b2484518cf52c59d8f1331321ec51a9e2722c4c09612ba284aa94f24254d8713b2728f8be854c99146588b50696c46c5350ae52c8a94e29a16a2156731a33cb495d15552c4ed4f2422a69988713128d971770a329c29d390ae2a6478c38ce10a4b84fa6629e5da820bd2645a8d91522142f433a7227cbb8731469785bd7711f59d0f)
(br 134
(k 8 31 0x8305e9221f4b882f0da2ac468214912c4509552ae4b84b8ea47c21cd91711ec2c51d13b266878438a61623385e8972bc2c4558870ce4f843cbd13e5c49c87b23a234aa84b9624a827c650a6224ba9150fa19c3a89507d2c4710bd27212e6091f1625183054f14620c4a8af0ce4bc4b8bb11c17a488872945bc66c872d610eb89771066342391d2aa0dcc993922a15c5d92f2d40850e6305911125f43a8979312662c49d8c1284024870d20d47f060a7a2d25e92e0c121c284b11026945d8508ae2243984292e3084b8a12c2468608d932e3783f8d9a1e474a18950de1d42986b2ac284588e214220ca30a1162aa85099e17a244af10f19c2c45094a0c628c988372721346084a9562bc52915176554b545c4ecc08a513e44c438449b22ecaa88f09f284a7)
(br 152
(k 7 20 0x5bc8714b0c2488668de2aa3f8cf2661615555704387d14d5bc3393308354c58aaacb8a98438ce9e84703e8a112a19d551624b8444b119a1225a94e4bc366398364992bc2ad1328611c2f88897721c4b8bfa662e2554a98472aea788894e4bc9f0608589062d55525e224a1a2e09711e0f44f8fa2c43891515e334528b50b119c1f4d903e9322946694e15e0fc7b0c15048897627a23ea58bd2865842d4b2a764bd39)
(br 68
(k 7 29 0x7f13b272a79112ce5ac9489f28223c4b85717d2dea593519e54c338b399716227ca78572a625ca09874cc3669daae2fa53843d4f3165eca09772425ac889352762663389eaae54c2b89714e5cda90a750c9782ee9d88baae54cb5887a9e52c3649f17750497a7abf89a815857a7a55d0f44c2762bc670ae4e51f22a21ec6971)
(k 8 25 0x2ce4ecbb95714e09f30429e99889a764395314f5044eca717614e8e9421764cd2111329e9784a55525c0d928490ac214e97af20a72ca2c44697f222484979411764744bd570ae508998f644c2f0674e49a8a78194a7aee19a53aaa14e8a96750c1223294523a5047d08f0ce22a4a51f0f6298578286949115549093521e5092f45c15c438951111623283108e10ebd84c8b1594254a68b12aea085887a3220b2b297b0e621c519820fabc8608991461b25d8970e62bd550c10ae4bcbc8bc9223a819cb112a4f8214591225045894a0653643dac22aa22e2985892a1d44b86510e2947105d96225c4387315e5143a8a52a42f53907b1822ec589392c26684f85592a554519890e623c438d922233cb086c94a4e51d1170f628c5d91d29e26429c889624e44f91f19e2944b88710a2bc8d10f122474aa899176234548a72d53d)))))
(br 116
(k 8 30 0x6153d21a545692322445d8a50bb4842949f1020bb19c8b9272ae4f4b105894a445550874ac2724ecb51b24f4710fa1dc464554b526a1dc4394202f0894842948713e49cb513d55c3b87d11961495b4216a2aa8c92725621c2c5392821513022043e94a9e85aa421dd7708922a4849e8a71624ac409322d22d2439571621dc3e8a12ac2547b0a125c294438972a42c449a6229e678518ab2424bc398692724548692b155282574a596d2ce5845a90d2424bc9994227acb9811622a4134319732141349e89a94555caa92e22e55d3114a21a5d93b30433c8f)
(br 80
(br 134
(k 7 32 0x14a534398f64d45589f0be2349d93124e484388852ecaa887025c245210911954526230a25d350be1ccbb10666c9388f07327c25c8701f4452ed8d0bb122aa86914a60825c939312f49501f4c1266d298f08247c9d82f2aa1c49085b15617c498d924e164af95711e21c3499e17a25c488a510e2ac2d87110a484aa8ea11e578a708790a294b110f28c2bc20c9f15549c6792f14e2ec4996a06533d1d)
(br 142
(k 4 8 0xa519e23c5a9110972c4558d9)
(br 170
(k 8 27 0x1260da5a8879461fc1ec9397612a2d5790691060f42b85911a5386687b25c1f4450ea176264a507b16ab48668939465344b87d13e1ecae88d06b294cf122135232a685199e6c84c81d4b528c5287b21c2d433ca32a412e5d91e19e55843c8707f234418913325eca78990b623c4f84d08713e1a4a90e6574145276c2a226645cd3512b6044d5772662a475094a56b089aa9a26a0f4a293b2664c4878bb1221764695709149c5852919453c591791561cc518da0654ac988e20ca6684f86d2ba1d421cab846a2e5943695313e49d2b2941cc439272d4c1)
(k 8 30 0x1944bd4f11218226a2664397957cd28b6a962aea28ae92a08728cb5242141594710ab28a23c389b229c264b12229585bc978a2a9e958aeb3a444b49512ce55c6a57914e484334711622645157d6345782ca1da4249c3d91128a2baa094b2ec2942bea2845d4b2d290982214a195118d504518a70972a44a8608a32d4182a090e14a4849913360c5e5530cf22e2ecb9aba131304429561676353b09722e578ab93b12b45cae9672a22ba89a1e0851466788f0f62ac29cbb12a25d75097a56182a087b276294bd1312824ec879690da2f5110958cd5744acbd21e94ac214a082989752f259ca296924e43c4c4b51331d49a893a862c2a584bae610f53cbb9311dc0dd1f162a681dc6c8cd2ec5a84f90a2445345353543c2eccf1522ac1eca690f1565e88791e28c266878ab16a43866c8529c21c5bd3513249c558712a217a9789394e2c4428a54ad19))))
(br 74
(k 8 28 0x16110d2c42622c43f9150ee9c86d1414ac1cc4990655c435171155546944093943c2ac4f8e20ee5d85d8af29c224878512821144690e474b5014455a2a588fa0fe08953421a5da2a5788a8b64bc2ec690de20c4552b10e1d420d0f2f4214910534851765e87d10e4b81225d94d2c42f49710e3d85d83da6225c8f17913e244558a70e22bc478a310e528454b52a411950427d31256448498af21e21c2c8450d227c28c652d42055106d55413e264af1843885a94e47429cbb081294548208a523c2ec7b0bd25ccd)
(br 71
(k 8 28 0x8c94a2043ea1e21e0ca8c891226584a183c8914c424ca510633c45498a5628c156449150ce122548731f414d43c89262ab85289c9224bc418cf1465350d041a565b4b38a32c24c4972f44d4988a519e4845593221e2ac309153644c55523a27c1570ea4842394312e3e92b2ac6787309a58421d3110628c28c4b9221229c8114570f62343a8bd22a4e42ac870d23342f8732244c4990a359c28c5293e11255ca93044349095523223e3b86709728c438d908124c27a6091933cc584b8d917c1dc990a93344349f61c5344b87b0d21cc978930ca4843388d19a264b384c9b227c549760a52ac518930c125c23e608fa1e42ac8907d2a48c8990ce3882628a93221c678ab14a2a4a7)
(k 7 25 0xea5192107a1f42c8d220c5489729a4f44f8851270259629589e8b50f24a49a86912e418590ea27c5c48505915ccd276132204548b12bc2d4870958590fa4ec693641f51d1221b2214bb0890b11c42ed0d23a1f4678652aa4c4a508510e474678972aa4c43e8b12ac2625a93b11a27c559510b24743a89e9222bc4289917625d11)))))))
(br 134
(br 116
(k 8 37 0x26a524b487705a54910a52d332722ca28c4499d12e54453a6a0b155493156255170a6a5e8c86088ba669e8162a6983296204bc95d29e525172e25f4b29610ee2844b9932ee21c4896928a56c5d858aa65649a95e16aa08499511420fe9a94d2be59ca294312f45461d8332e5bc4d4af2b62ec3b9412a6b985794927a5a4af973176514bb95b282564a9a1e10f3045a8692de4f439897a72574a59452865dca09532b6ab8978a711e284469352ae2bc60a7612f0b515e24c5727a2955714650c998ab0c22ec284970ee23c53a422762425299e15712e45c3694a184ad89b12216d1d)
(br 96
(br 135
(k 8 24 0xa7818451a2e2ac528c313e53cafa9a23ca0822aae56c47c294aaa6645d29062d5b47d6713913c2ae8f94f266a9899ac617d4cc9c88d2ae2d455c4cd4d27a9a811221d4d26a4a49c93622cbf9771065bc618a516a9d8a48c78872ee594528519864ed4d2844ec4cd4d45c13ea697e9381429a94932e2d45284d9862cd4d11e57ca0977093b1e3145988f2be15c4384f2664d53d08561ca289aace4ed13181117534b49a511a514b1955129504a9939276282ab88bb265dd6109da2e15624452a4e5d82764da4e61c4f5292be50521)
(br 93
(k 7 28 0xa15a48d0a51ec9d8771566345e86f0aa8b8810bd2cc1dc599132aa2aca993d2449c8528ab2c4a089f0ce4544792116522e4ec29e8b850a26504a988d1563e88f0a59294bc28513242489550ab1dc9c92e10a364488b48829385294b16627c5585b3140a54bcc392917a1dc9707e14cb5890aee1bc4096f22a23c398b11662ac9c9435cc49ccb973162294c3)
(br 156
(k 7 26 0x16119c4296f52cbe899abe554ad9532822342c4519220998ce4d859a2e24455d4d25222eaa95b19e8f97718610621cc50428ca234be9552824b88b9560ab45c590b510e23e6293e25e2be2c662d4b0b22ad1735256c25d532ee8a8e391f2aa2ac555572ee47845cb329e59c6189f11ea1833d172fc194ad85929e13527)
(k 8 22 0x1434d4a68a1aca4ecbe95f135554b887b27a23e94894ade8b85290e08511e4f56327622ea596f0f6364519532e24b88ba6222e29a4ed2f5dc908b48a1102214be88d14a25cb59213562aa6788918a4bd2708f88faaaa087d1135bcbb8a2a2e28c1cd3d12964c44d3108bac2b195326a26a4a43e8b111228c629312fe2c2b8a9622652cafa5e1574ec8fa421352521c5571355549097f15630c43a4e11321c284b32ae2943f92f0ce2c45586f08523d432440a15348a96b2c64c57f0a6a26514a799b2ca484c3a6625c9a825d150a144c8f81b2ae0fd2f05dd1f5fd5317f07ea5899aaa13607e312aa881162142a58679332fd4d0de28c44833ca1102244388d923e1688f836315271270910ecab0bf1412ad43149312634348a4a825845190e362504b091510e25d2914928612947d410c54844a4b28ca2aeaa8ab96a2264682c9b2292a2862a622ae50d355c49f))))
(k 8 29 0x4d85ea4e2e2528b1048a4e8e84496a4d44b82d45798d2fe5cc8917a0b352c489624646796914a8b89e92754c50829e225171351fd431364f48c92108ca2e9988baae30c4f8a1a3a22e528a5ac233cad953282b1849c9113345c2f5691065248f8988fe17a5091508b9624488b8960bd25c4086f292484af91f0fe3a89c84da2e24c20cbd2d42cc7d09130c20ca50a1a2e8e83393e2622845296917a94858d2722e5cc4b87d1362f48e99e9782f416125d1923e2843895d2421ec9108e0a52451d15727c618328a529c2845e87d33d2f0ee5c4438ab15e47845d39186aa82f4599292764889b18619d1309114e30c3989313e19cbb0bd0489661664188715623c4489b15e28445d5723e5193b2520ea50c9488730a5dc9d9271562bd1d0a133caa8bf07d2ecd909516687809519c2d4c34e48b96310e5544b9431061f4478ab05390623c4b87510e5989f11f29458c9c97a518cf0579462ccd917e2ed4d)))
(br 148
(br 98
(br 96
(k 8 30 0x15744c878a5089a5a3485d94233c2852b2761769385f8bb1dc1663392b24e1dc3fa3e0f61b44aca91328881154f1472723d8a906521c6251107b2441952706724e1d94628e19e9397926a5c4999392762ec5990f256a98ab9712c22ec9c9531414ac4292e28629e52956051d13242295572fcbd9712be6149a88727a52c5d829634a4e0b45556d262a18a38bb3525c49093d112214d08ee6ec51c9e94f43c0bea190611243d390a5a22c38968a11431c4ab9970b62cc9eaa608eb0812caa87355c21cc5a222a6879132829585053d262554b0852ae217c55c9e8e624ead889ace286c28555132ea2142f98528a878ab92744451d2b1614e51f04897d2e2ab8aba264b823d5710a6142853528a21c96a664f852d572e65049996924e1690da509212c24c4a7a8e50c55d450a94f451cb6a3e22e28e93a5a0da2a5110a316649d3912b4ed2f)
(k 8 24 0x3225543c8bd0f64883693911227227cc316926245c8e8850f633c4b8ca14345cb312b13d4e4bd09143ca30b31cca084395615c23e2626194625a6787b14a44c8f023cb31c44288919e30c23caa8a3244a08a50a22842b9520ea20c178bf11d6141cc6cc8b99123e2f43d94651c910a32242849f1472cca884ac8f50445d5f12b52c25cbb15728e52d310712422421c52b14b33ca38a39664c499048a3a1424c8bd14323c9d8a3a3e30a9e848899214245411474c56915115b0ca514af879112ae98112d254a0a7211e1b412ed98a113e474a787b2448b92717648453d4726651451952978c581cd1f2a45e88918921c2423da4e256a98aaad228a50895a760d28b8548a14bc1a4bb0bb2d26184486d4c425633d7d34a50c33d551392cc52ca71555a452d3112b25c30d3b25a272978bb05725e8b84c55549c910b343d11))
(br 136
(k 6 21 0x2a68783298227cd28a92e24489e8ee2a6aa81dca10a11943c8810ce214450c313e4385e84f9424b832a4e28a4b4b48b21548a8aaa621c46c8a7)
(br 158
(k 7 26 0x5d42ccb48c31466545f94130428c4f8cd0a29a8b09412d24c495995254c28899572722bc9d95325a29aa0921322164b0a1e25e6c8598c317e3880f4c117a54823e49c6094f10ea187122e518264bd1522444f8bf1829790f10a614a294a09519a2bc48921264548c12ec14a1cc8b8ab19e30d1f2e62fc9d87725a24c5389912e2bc5d8590ea6449c8a919aaa91d)
(k 8 28 0xea4accb98707545ca083688b10e694b593b1229385292e1cc1b45d0756b466975332574c10a555c1b4a9932254a899105289d92f19b51cb79411852145faba4ccc11574b4408590978439861ec6c8cf12629c59aba4b4830c128c55460a8604b8ea5a5755b40bf25e21cc11565bc49aba4b44096d0972145793e14f51c5192a14b5744bd2117a504c2a9a22e1850ca5746689f0f62142b995294baa5e254478958ee182a385294e22eaa97622e55ca6a1eb08ca955474a114105ea5621c419425f45056d0656042a89592a454304a50955844989a99a14a388bd9575543045545090650d4d0aaaae604a18a715529a5b5470451021b47128a1548a89511f28c4993e1425782fd5528629d3b05e93b304554cd2ec0daaa87119e29c958bf17629e1322fcbe9764aca28c14bc5789797a6c8608a199a585714c428421cab1365349788114e264478bb17e33c2c87114a4545784397a54939))))
(br 85
(br 96
(br 116
(k 6 22 0x10a8b83a88514a604a12aa2422144ad2d14f58c9c822ab22aa9a9432b64386f12e27c5894d1652424e442912504a295309b1492aa52ca18ee8a83b8912d62945088543c1dcbb)
(br 98
(k 8 33 0xbc4392128a47c2384f19e1bc3f89912e0cc5099328228221c9094529653ca3889a3e4f96b0562ae3a89394623c27c51c752424eccda8612e5045553b12751c2b8b11f428ca19410b22d4a789f1275ad5311114327c3b8be09749cbb047a864aca50970a547d6111f1212828894f07d1fc1389f2c22d65fc5292128a53c4797721c1f4b594f51c2251343c4ac8985f11321d35021d6f4aca295926255c56c95a4e52c8f9532869c8298452de43c22c2b12e28c4445951f3420ee5d8851f4508a194a2c517)
(br 80
(k 7 21 0x14514122ea488ba62664b782b17744c23d0f13b5f447d5312b12b21c96890a864c44ac4707747c51851a2eb082de958a0a1e4d5470fc484a28a910a27cb797d11f4b4d095911744c4c54d13122eb08a1a6a23ea08aaa7654c22e9692b0ea5b49a8911464843e95543d5715710a1cca985f12221cb594103f4d41accf14610abe82b94a9384283a88d55452487242262a283aa2e2da4c56508750511)
(k 8 24 0x47a5651c8b895a1e2ae08d4ac8712b16628ca1a2e54c21eab91713e6eca18a32568f89586e2ec2389589f25d3d11f10f55c4b8bb242a085248f2569c843a2a2de14345c5250f22644a6a0ea2ec4b91122645c54ca511a9688988f87d4f52708d15223c5d85912e49c9a9412a6aa8234148a385723e9e8909765549689b23c939390965842f89f0e63b8428878479122cc6c8bb4f43a8b522a10eaa9390ee3884387d12b444a594f08f13e245572c228e44c7109b45c45c2fa3e2a62ca4787312252ca3a7612255d270b553457caa91711e9c88b1112ed31))))
(br 116
(k 6 26 0x4ac6291127a50c2a52128a18aa389095e1229a92d12a10ea088ba620fe5891d2a627c3e82b91d2624b4a71171dc4e50f11e2844b8bb)
(k 8 30 0x2624d49093227244862a2e2845496912e4542d54d14a3645788b97a2ec538b313923c8984784687515b24e4f96911333c25c8f03993238827c7d50412e959310e22b8678448ae25c479520fa2f898942628ab93618a2642f96b2865145188f13e9c84ba3a26248828d271421c4aa93922a25c489622bc5d88f8bd2cc24e4aca295525a2143a98a4c43c8811220e25091d15e2cc870899621d4958bb22a33c4394e07515e449b2292136244b58bb13e989432aa2626284490a5a426d4d08961c2144c99e112264b31465a8264c51661b2224911462845e87545d111391265345d8c514e21c488a111e3644c4bd23a2944b8b316244c95055ca092122e2c44689f2ca5acb0899146888ad92722e4ecc526a448952265545d8b314a8785a9530ae49c3a89717a21c538bb21e2cd19)))
(br 162
(br 116
(k 6 23 0x8e8b14ac4753b2be54ca194d26a52c988588528a94852f12b2244b46c8cf162a3851d2f45453caf097aee51cbb11e14743cc511d2864ad3311512f4c5670b114a53911)
(br 96
(br 98
(k 8 18 0x11e294428b5162284448b313d2be60c449352e24f84791333c284bf29e17e2249e93310a4b8ab92f19e47ca385da269583d82147327c771210e64ec9a90e45c4ec258678e62fc33d2f12125c4b4bb11f12f444b31552e22f94f0c2a5eb189085fa762ed0f11f4cc4ac871214d425c10a4b9622842c49f26a2aea18b399e25adf88744c2843b89792e224266b194611aaa93913916c4284b90e17651c9c93d15c8782eca122255c9c88910a22c4b97e0ee1224b9621465a825a4892e21cb345c65)
(br 80
(k 8 23 0x25e2a44291725a5bc4bc8ba624443e9852922fea59531494ec4c48baaa2ae2e645d470735549da3e23e8788b845c732aa8996b33e61c8896721e25cbb0731551dc4391704a0d45d87d12e4d42ec4521e24889a8621e13e89a662a611e238478ee0d28b88d18650c4f8874ac25e43c45c8993329a5dd4f584a993512f4ac6a495a86286ab89795727c2668b8b3a2650c4292222e62555097aaeb683b859a2e8f82aa9587b29e58cc490f13eb0895a5e4cc9693510aa384ac9695545c45d6334a51c8794d312108aaa2222e0d28985da665f445d2b069554a59530c31662f51f0970e64f8a390e534575114c465)
(k 8 25 0xb192e0fe958a5a8e55c10652c40a5e5348895526c4284ac9711e398a388f1d44ac51c9b5bc19c59859a7a23d6d09709e92e5993325623cb78852864888b95525ea485286512d29a364b694910e454aa906444bf09996644c959430ce69caa97b0ba11c3b9470e6534bb0b31172764d88b10a58842a1e17e28e3988722225a3a88f2a414709a3497323e2c43e8912cc8990f0e622c6192b00d91a2263293113b5a427a51c652625cc3e92b12243c468bf5ac44c4090f57c134a30b55342623290e33c9b08d0ea5349f113081135410b117e5b48a90f1861628984d0920b46780d94627c398752861082f4439354e4959311161b4488770925a43e91510a534a087312e4784b87529251c4688f11728c5a88311643c5f8c318c1864691f2a489)))
(br 136
(k 8 27 0x5484885045726c458c312627c4689797e535570f20fa408bb1392bc5082a62a52f23c4f92123a56c17a47a762bcaa92e07347cb503398a2d4a30c517a3b84b8a91125383990e27214d23d3b25a87823c5098a4e447c3685924230c2295d15e4889c97a18a348478ee14e3c88715710e47496a1e2964bc7b0b514255489902328988449021229d8bf27a2a42f47311f4e45d90f45c2a610ab1a5e47caa8a11392c62b95b15f27c4bcbb07b48456d0f23a1129d81f47b44c19c3d91714243c8992113e25cc52c41125e8bb11a484b891f23a584aa89f0ea2d4d9)
(k 8 24 0x314972ba6149ea262cc9d82951319ca194906727c58d2d2565dc58d570baa5650d2105d8b309e24cc514a25ca6881112538898a730c314314a12c226c61a3a13147d390cf2a48a88f83153914a2964b46c8a513e9785625e5089c8978a11944389e058a5ea59435342cc8b8b099e2bc618a529aae83297a15e45c908c529a62c7d06511220ca687514a4ac850c51124ac3e88532e27ca688728e998272a5a2e5a4a095525a4b8979332c256ca195547447c9c92111221c5794d0a13648f0bd2665348b91d272314a91351394c51515b43ca3))))
(br 71
(br 183
(k 8 27 0x47c47c31455d3319c23e33a7613144d772e623e13eab8ee266b5847d570e65acbbb2e58c0ae4cd5754c47d431412269589893b21c28299b0e11327c95a6a6086092b4548e80f643c8f952152ab98a10e0874accf30447c5e8ee0ca2f49b046885284c31b210ec385097617a57854a2a1528ea22089131284ca9632ea1f46293b26a2d29e895ae65ecb29532824e4968b095343cc115e4754711f25425633a3203698a2644eca929a454448bb444a39352322945794e26643c579d20bd0ea2344c8a719a2ec444d912a4d43151d4ac5294d2664647491515e2cc97)
(br 176
(br 135
(k 6 19 0x2244b49e98110a554a99391212828f89da562a6315870874cc4b56713325a4849ea9a6091d12b2768885992a1468c8e9)
(br 137
(k 7 27 0x112598c110e528a115d244b695727a0a13048508aa324b47530a232b2898ae2142aa85557728e2f43a8852325953b1470ce2cd4d14725408e4b92b27a1cc3b823a8e5d8a38751322f4b892d0ee57cab95550c06e8f92f28221419ca509955c2253d2322549f066932294a70c10a50ea244ac9420ea5d88522a2f453866a3221c4a9860c12242f5192aa254a90a9142888af)
(br 67
(k 4 11 0x30c8a8d917a4b48e8b329a59c57911)
(br 143
(k 7 25 0x27615f0e650c59a5e59c4495315319c14e97a7662c4ec5b3142f86793614e518668a11220dc989390f615c8a9861412be5a4b8931292aba222223b94d0a32bc294a38af0ee4acd905997b4bc8897a13227233a6630e4ac2764e4c50c55cc8a955142272988aea9aa392d0aaaae2f4a6915276a084192b67c5043392f5ec504a395759c504ab99f18661c9594d4ccc1)
(k 8 37 0x8a93b2a6554498851b2284749411574444a91d13b28e54c3d9392822344289523a17c4d8cd22a50ca909995f4acbb0c32f48c96729a2cc0911b23487b1261342c8a51120dc9094d19e1cc3642cc912564d84a93e05b164a914765c58c4c99a256bb86694e8c82a5191c4a18534c0ac629a9da62232484c30619872424b4998d94649594314e1d4ba8850c35ec54942292ab850a222ea9e861a3a12a74819e90a92292ab8b191d34a574afa7a262a893915b50447488ad2292968bd91d50c112b1ace242a3861a66628af94928e5a4a192d2ce5045e93910a4f4c14bc2ec508909573044c8bd29a3b8af)))))
(k 8 33 0x5d85d86c8989392f44c94d14e2ec59c9ca760a1166594a6ac62f86695233c2cc7332e32ecfa321152f4c3054a328e83398222a8884e56717656ca68cf2761126199718227c548a711a0caaf8cb911276968cd23a9e8b99d22224c4c398a2721868eaae27664c8aa86979770371870c51d25e49a8cd27233c528bd08aaf8a33264b85b0e951c998af98625e8e85487f2ee29c9a8cd14a4cca399319eaba561824548e91911d51c9d94d1dc57819c5992b2e6464ad8cf2f676cc5a8e17abb99f1461dca095f2e25fc4f51d2aa4ec5ec30cbd18a2a45999f1324ed431771862384289d99a53855d412aa464538af98667c9d97717aae8a1a2a1674bd331572aa5c43f99f2664644a8bd286a684f977122694aa8a717a454428ab9528886695e8f8ab8c509b4f45d95b2ca4e4449792da5549d9352d625424454a3223e3043f9512d26acad9a730e2ec9c949444356aba56272998a3a3a3a50f)))
(br 64
(br 169
(k 8 30 0x64bd4bca685b17624c578b52669886708e4f40dc4b9322cc9d82bc670c151c93a3e1223b89e8b129c29a20d3155427c5d85f0fe4ac2a4a72c215ca10a115f25a988c108a53448860976142aa8508f62769e88a8a4aae59a860a78b51122c497a4e98a7214224e5190a14d2aa5181a4b30598ce5e89309f28419c7f1360bd28c970ae13219c850b52a4538c314d2c52f09947c264a393b25a55499a56505190292b2a8e9c93327612a9395725647c2b8b29551f4528a143c284294b54740fc9d8448549662562247318617c4896a2625e8aa8fa1126c8d38afaca2ec3f89f34a5d45a9820bd0712cd314542d48544429c9695528e52cbd86d1222a4a190f2ae24e3b9412724ec2ed332624f44b8a310626c4492b09b10a554528bb304e9)
(br 116
(k 5 14 0x2844848a931266528509522425f91d2824443046d0c14ac5781d45295236517)
(br 136
(k 6 29 0x12b26244ca893b286534598678410ca41867a9214cb89150ce4f40fe958259464488514326217c8a86727a5d91d08943c4c4958651311b42845f0b350c2085322a19c9eaaa364284992d44b87b1362442d4bd)
(k 8 31 0x3640ce9784b97a16c2f8570d91a4a088d2cc3d88c8992bcaa82948909797a3643b9321a42fa3e23e9d84388a9b216625cbd15e5549d92a30225d130b50d29591d0b51b250c4bc952ec12a5e438a5e25e5e91d0be50c5790a0d92cc3b8a70bd2648e9220912f49b18617a5f829c3989114a17c3591317e5a95212a4c4a488725a55426c990c317a58c9694910e4844b9551522ed2b2761863d91323a214cd04ec5f84f07a11c3d88b11220c4b4971c4618cd2722644aca310e1dc2da620cd12e4546522e598bd1521661464496a0a525c4f9762443a8853041a428ccd14a4745988712e2bc5f8d397614a47ca09470ae1dc438950ea5e89f12b0a52ec2c89f11a15c3b88323217ca088717e2bcd90b3554a109c93b224a09512424b4aa91d2d253452859a322850f))))
(k 8 26 0x1761325248a86f2e28896a19c9c85f15e43c4885a91216a618379521ec314cf14a0fe4b88883388526ca39790cf0da1fc2687728e62862a1e28e5351f2f451ccd0a396a2944b8bb15e12e448cf3641474bc6715e5dc9d89709f29a2a49d88d08e61c4c88fa1e284bba2212e2b955176294b319707747c285272e24e412e2698a0974ac7d2c212eaa8939060973146709f51c1368fa7a1271943b8d910a4e45487b17a4b49a94d0fa6786784d22425c554a14ec1dc1dca39425d8ab98624e8a88a84ba7627cca94d17147cbb93529e554b330416a939470ae4c43d855c9f3043585289f33c2384c8ee09f18a9392f0f65d85487712a1b44892b25ce9))))))))
(br 134
(br 108
(br 87
(br 106
(k 8 37 0xa7b0245c284950ce54c9e9370732050f2de52c518a71360c2899661541d4692221429089f1ad4c42ee47c879932ae5085327a2ac348899361dc5389311e8e84a89f0fa284888a70ee46c4995a1644689b8a72ce46c87887a2e91898a4e0752d498a2a09b1d445c952624749385911a455390a12c4454408f20c22d43b9270f224c5391d11a1362c8da2664549089f25c19c3d83489721c9091103d2045383a93624c0d29191a12e4ed5903a935284598870d24e48889347450c3d962059a1e1ecaa9425b4565750ce2469093910f2c54d0aa10e1d4469231b448c3488110e24c878a10872ccb508d2728a88ea625f891)
(k 8 34 0xab94f07b1942993d11211c5591910e4e51b22224c4f87705d96622452c3087d2224885f1265e95b08b942274aa94d11259cad95313e51821c7b23e4dc2848f4844681d4b32aa5a89711b1124e4c49170f62d44f89711a4946704497a47c5d89f12e44c5a92a2aa17a9c9360508f68d92148c1663d8ab13e24c4692310e574338b52b611e5ea1e16a20515143272444368970b212a449250751f48791d2422845d85d49c093112134479294e4a329c4e4bf04489713624c89891a4247c49d5b44456c6123622e5989526a2b624c338690f248c4485524407d115450ca43c3a91b12a21e5983a91258430858d814d40f288869624245652a25e83085ea229285e8610794854d13724e8a848cb08a1a424689d2ae15f2341fab626c9c94d12a2cca896a2424cc49d4d23e14545cb326e4ec1663d89748c45c5da362d4a1059a461ec4b84b8b55149f2b428c5383da7246cb1))
(br 137
(br 57
(k 6 17 0x49c5548da5e58c3a88da2245424ea494f2a29188dae624a46d5f0d51224385da762462d49d8d524a4a4b193110e49d2113127623cbb91b20c46c5989b24625c4ea3a1662524393522a52493a1e24a55d17)
(br 62
(k 7 28 0x13a24e12245c379761d44595a26c4385694e47c4a888867a5e2543aa4a22e25c4396623c6a833d2f46c46c5389b12e234ad94911b2ed1d16224e21cbd11723a25d7311b57c5cc46cb34ec15aaf91d484354609114c44bc2a293a224949d91d286918918ab9594ed0f033ab252515)
(k 8 27 0x928f65acbb8928ea5649896711e4ec4ed1b242514a18598bf2862344e9254748b887a4e1563555510f26633c9186f27a4c4448830b3254a894513aae91522210a4b8474b529c43c6703dac22b24d49895f2762044588f16697843a3615423c2cc8712e5582765d982878508ea24e4e85988322246cb111b0ce1dc8b92a22e4449a95f13a1668d8ab28a474978b11691fc91a86176538509aa4889484a4ad49c438a710a2c44697713355c4a4d50bd634b28aaabe51425d3b1510d549d712462c25551516912f5155926229e57c9e93128a4ec6a9061821ec91a4224a354aaa3a12321c4cca78693045a8b123e2349093d2b24749d92715a55d0f02c54524693856abe55c9791d4449b)))
(br 138
(k 6 22 0xc11390893542f42665554d252608ab2b264c5253526232a3052f49cba89cac218d2d29395549449c5694d5149b0a315a4a891a3623c598bb)
(br 142
(br 77
(k 6 20 0x15b2aa4f4bba224bd2324a25e9988f2522ac65c28c9d993484b304bab69c897aca0bf48cab93925e28c568f62d28f8889232726784945aa7287931)
(br 156
(k 6 26 0x59841824c93957214a291b14e23cbb2d22344590f2b41a8550ad92223c518810e21947b0e626a4e9310ea3545f8879312d467925)
(k 8 35 0x24612e21cc996f2ba5141cc42a3647c10a8da2e2a22466aa4e0ea21c3f8ee15546cb50871c4635190599aa5394216a4583e92617e17e5093a04294e43a220b30b530e8d92522225c8708524e53893a424bc8f9460712d40e25a94e1ec4b8d216646cab0b52342cc8b84f24249cb108d942524ac88d2624848895b0ce20c5397613a4788b8b12aa47c9193725225c9793d0ee29cac91922249c6a9220bb0de222539230ee20c5188f33c4b8912520a99764dcac8a113e2acc49931465fca1a4e48cab83513a1543987529e1a55b1515d426eada424d46a89096647c50c6aa2e0a149c8885922e47c589234941f44f8930ee1663d9930cf45c45c690b32e24ec978470ce5a4c393326a17d8124e484588a72468d8b52b422e564a98770da2ec9393326e1ec9494222c4988f11a274a484ccb34945a85aab65ad0f)))
(br 147
(br 77
(br 96
(k 8 29 0x422346796313a9c8370b22043e9971421e4a892901d93312e514ad0ce2343e8872c611acc8815545542a9452724f856d394445348892952c272aa87d2fa544948c9a9660c4390608895aa59292a258d3b04f9390ceb682d276744de9452c69b8568569455542b52f10e918888a2aa217a9c9651aa4884e4511393542d66a96327c4a58528a48cab12348427c41897a7253494a622662aa5dd3728a1569d8d3a464f4a48165110aa568ab9932929a891b120771542688885a4c46a9632aaa68a69353029cae20949a14d42253930a0c2558b1104654a4850a6a2745ada52c60aa91b2626aa88b68d20f64889aaf21f413e9c82aa9aaa921135664b286b4a4a6a58c908ab4950f)
(k 8 27 0x7d1c43096512a204a31ec554b513e58c28d2f24a2845584e4b528a0ce51a620b14c4d514e0d51462542c8a12d4890888e2368988b10814442b8890d6274971312224943e83d942254538bd13a20cbf05192a2743a8891021463887309d5dc2b887156234368791423541ec9f14e218224108711025e8b506d27c2f4690fa1349490a10a10a8c8ab0ea2741445951928c214711194c44492217a2d448a1e0275112a2aa97a4949a9650c2254909310752044484b9061b4194850f22344f8a7156284cf))
(br 83
(k 5 13 0xcf21c518d51561f4979250ce25c568b112f22246cbb)
(br 94
(k 7 27 0x11b13d2524645c5450f228aaa894a6a1825182b8aa05f56d770631462ec4985b2361c42304348c594ab2b43a8872440b6254498751122ac9150c3581ec3b2360ae6084b0ca1541f94316917c4086914633c9894d0e64181764292248cc68150f256404d5506a15a2a8650ea2224990f14520c678890ad2c4a493129a3e9250852745a8bf)
(k 8 33 0x8b9821c43c88116220c0ee1762349794246440922428350ca3549d9230ea6345a94d0568b10e2104418350c2124408b505a6094633c48cbf03792239850ab2182244378652ae4bc889391762c451a620bf13e439110452b49d0872b6204678a30da0d4358b509a1c4550304530ca2a29c9292324885f2b65643a9532862044686d29a4c46787713e1acab0484a13045a8ad22421c5187110a1ec4f8ab1762c4569260b12b4448b51a40b2146a893125e4f49d94d2425246a8bf304448cf1f42343884e48d10e4f4408568e26083296215a4a4770d614241856b1a1b40a12726088726e27c9131a2c43588314642856a321a40ec7306a1466a88929a1d44e8cf17e4b84f8c12621c44498d23645c8893b0b219c4993913a28c5590f1069284387b23e1acad8551061c44e8bb15b2b45586925e1f4679251462c495))))
(k 8 30 0xb395d554a58bf16a6dc5994d099abe0bf444469595544984ba3212a6794d4e44e54532e2ce9196f2a25c44184649b29a33c4e8bd176254a28ab8a146c9488324a0954e51706a9222769ca661564f845c912c6514558b517e4bcbb87348c5c45d8d513e4bc418bf29a4944b8fa9886a89d11a24c588a327657c379632b64cca994b26a15691929094a724d89f17ea798711b12a1d44194d2524949c9171394bc26cd510a2b4aaa6e25e12f3044087530624c3f8bf15b55c558b54ec65c9198512619cada8a2729999b0f65c45198710690860a1e037a66614cb8ce48c6794b24264cbb90f47c2380b54c53b354319291565fcb886d24a28c678b328646c478bb13e2b4b495522e1f49194e26a5dc8894d2524e48b8a719e2ac5f8b52423b82e2354d08690aa23cac9192449494d22219c9c84897a254928cf14e2fc5a9214c487))))))
(br 116
(br 142
(k 6 19 0x4b976908588d52944d88515e21c8f91707b17e20c4a89b0ce45c43a1e1331e43089d136678ab12114a4949a92f2de4ec2f94f14e1cc3689519e21c918d546c56d39)
(k 8 34 0x9eaae5a8c1484bf95f2de9d9372224a4a984849caee8c93524a50c27a4dca988311e1dd4547c4ec56d574bc5056709ca765389792e28a27650c9c9413044399e2764a49295328659c9b93954414e5298b2b64dd4b09716a2bca692113a16526c5190e4dc4dcad11e28419d5713b1dd330af25e5d85392f24615e408870ee4d51504289992e2249d8a1232528910ae4e40b69993d276444a194d2bccb87f2ee1363b8a2aae14a539620a5276244cb9290e21f44a88f1421dc53a3e4bd591331650f61a4588bb2ba27ca99292949c8af296494ab8918ee29c97a9e45c09d88a274398872d2484a50854bc9993926a4542b9112825a93722e1dc3e87b15a15a4b9231453042b4cf0bb1ac2ec9511e8d82a25a92329a4bcb39751362249c9570b52b69985fa1e4dc478774ecd5))
(br 96
(br 137
(br 148
(k 8 27 0x4442ccbd049d2f222ae86d34a5d4a88d50fe2249b15d292cd893b020b662852a4a73c614939250b35a42790a2a2494a496930255d610850a110a23c5f98f29a5f4cda662cc628b48e6504bb0af9692a2b89a52461a49d8b4aaa9a8aa98f47c4d48f8b4a86418b993b2222242a87729247c34a420852761dc4b8870973ae4885d94927c5a4488a52ea2f5574cc41b1a0ad292999a52fa48c938832420ee3fa2a050a4a3548724e5543544f99b32e57cadae663c2c24395b2aa6254905e8bf1662b4529612d23d85b1aa10e6188f2be5cd4d14964c2f53d0bf10e338ad95f27a8f84f52723eab86051f11559c999491852f45da824ed0f)
(br 139
(k 5 15 0x4bcbb2de55cb1ad253c4bd551552f4bc93d266584b995f)
(br 164
(k 7 22 0x1752b4c396f26a4bcb896722a30e286b193d1062d4af99b32e5dc9d87731a47c9094f5044ed450974441aa9991125e514c995d55c484123514ab8d55c51149c2cea094555407d47cb39772c24cc61d6b276a08a6a4e5bd0f)
(k 8 27 0x282ae92509e2ae4b89ea464ec55cb380ee284b0aae142b184b99e30243a825449aad24ed331691231255049da4213c308b25bc13e999574c4444224b89250d24c4bb89b17159c54563143534c7ad24cca793d13d55c48d790cf4bc2fd3517a9385343c93149cb992f26a2f49d90624a514999352765d8b983988724e59c27c9125e2e64449704887712e60ca685950497aae08727c4e92f15a4183e8a19225bc42966b493b0895e42825149a931156b49112ed1b143056945444791365ccaf8bd2464eca793d26a664b093355413ebc84b95a8a81429a8ee03c88922a56ca693b604b0a825bc872e62768f92705152527624427a8f8bb07a1363095b604528bf242a096f55d0f))))
(br 97
(br 71
(k 5 11 0x8a8871214dc21d3317623e4ed3922228a9789791f59c4dd29099a6e5dd31)
(br 151
(k 5 21 0x8886713358cc697f28a13b4cd3913b4842f4470ad1f48a97710627219cbb14213c2f8ada6e1ac8f87f)
(br 143
(k 6 18 0x1211dc22c224a595326c468bd146057136568a311a224770ad4dc65c949422222845914a0a14a45189b27c4e52149c505151212728787f)
(k 8 30 0x1150588244572b4398d51460ae26c810da1624588d13e3b84929a9395f21e09b1dc9d8bb12228cafa662924c4a79452beb397309da4eb28a48fa2922f825216aaa84d1aaad8889764f4a686349c3584d8fa0bb2221a4ad20c2ed8f04695a244b094d13a2524f8a32fecb8889392fe58ca19232da50490b0e4544ec2143e93109a1a5274cc1dd4f2e629ab2899abe37827d270ad4a44ed370c64482d442a1e43816a43c9294d1024d84887124653424962938610e6136428379124544e89c90e5fca180ee4d8871a4249460ee5d8a52f430e87810e4494929a58c56c634442f5532a22a69a888a46122aa81fa762ec52cc294f30229a5d8ad2ea2245e93b4a427c448774844ed0f49c1aa0a5290ee1f4b689b0d216449c8916d4dc49d752c6176909451235849297f1234c5330b5a522f9422ce4a47f0c782a29ca223b94d09b2244f86b0364c42486914a9387f0bd21c0691dd2728577))))
(br 147
(br 77
(br 156
(k 8 25 0xbd0d2234c89110a35556f1564bc2d4aa89aa66cd84445eade4bccd94914492821c7b3544cc928d55f44d43092f09a534aa8ab58c2f2ad945222cc8a992f29a9881dd4d0b595754cb888d4d45585190e1350f14d252444a28bd24a21c558d50912d48513525e274948879560ce5e8d610a5149a8a333c10f56d4d19e4446a9372ee2ac5552931628d1f0ad15743d3b11103093e428872762c4bf0d593d3365355517e2145bd0f16f6ecc3899ad65dc4ed6324a4c4bc98b29e44517)
(k 8 26 0xb1883554a994f0aaad23c856a765340568d2aa8568b26ec4389f29a485111572acb198114a53d4926a4f428aad93b2a62ca485572463545e93514553537163242448a492166c4ec91a1e2929985356319e2f4558774c44442d43cad22b4348b4aaa4ec87922027c7b104518872945e83c84e14a4293b050971605350358f227d791815d4082879792aab68338bd224988cd8892ea4ecbc922454244554a135455cb49556b44d4aa8d217a2b52f0b78cf2964c55325e4184e89110e2f4988a113e2249088544529))
(br 152
(k 7 27 0x9103990e4f8a32842da2749a9429482849f2f21cc4e8b12a64bc529572224a43787722e25c6916333c27c59094922558888ce2c65e814a50a9e1dcbb27a0d390e2248893e1ac21d291765f8438bf0ee224488fa11721d39)
(k 8 25 0x252025266b4b4e594c08370da2229293527c355552760d52850f1431569c820c9f11652caa96a1bc0a64f88316a4a455032aaa4a49c93b1420fc8d8ab09f43c3d93a2962849e89aa1e518bd04cd1724226ac097d2e226aa88a12b4b29230a30bd0b2225391421424e497156888c9a762726282f93e2ae1425d9370a14449e91f0d24e44489d1a913e4e4a32762f415438aaa0f6314d51392ac40a522224dc2854513e2145a8ab17a4f49a9392764392210a0ee628338c525e5349d8162aaa768b93d4e4a484443b8851124dc4593527a48c9d91f10e4896d1566244f9154a42148f84109a4943b8bd2da274a48550d227c7309f2fd790a12ae34e43c10a50aae10aa4a526b45fd451635e420c628a14ec1a5650420d2928909461292b49297f2364cc4297728a244b293b1568f894a7a22a12e418872f4a5149077244bc8cf0bb2fc7d)))
(br 138
(k 5 15 0x11f1e4a1933514a52aa2ec4391b21e1dc4493914914a2fc5688523e4a517)
(br 148
(k 5 17 0x1429090f2ae62ca53365544f8770a0a7613712220d3b4bc3d89f26c4851f11f1cc3553912321cc3917)
(k 8 30 0x284975a425c4c51b24228a12eb19551a42854d1210569331aa4ba5e5bcaaa921335a4670ad59c46cb1aae2142146354927a584a695718a2f57909ba925a45196747ca5009b88d0de28c3f94b50447a8a3c9575a49e8b32aa8d89d897a92908a2a3e3e84f8bb1dc524a289183d95a276a483929a4ccb48a4a629083b9065549b09f14a534b1921131524bc90e0918b52842d95309a2f45886927658c9129a4bc9286709b1429098910a5248f8ad2240599222f51b5a4a4a2e22e17a058aaa8b92129a9d8cf1175d44ed4510a4d4a096932662c59d6302e6d09312ce9da6647d4b2da276ad867aee53ca993618a8d9870b1a922f53724a9c80ca3153115f27c429225444c4b4a8a2aeb18ad17625ea491f3125551114d06849aad62943788709e356684df8792a621da711e4d99726e9d92523664c5d85e53b4850f))))))
(br 148
(k 8 37 0x12312eaa887106124ab9751021e43a8891392f42b4c517e53467815d4bc6189b32656c9992305fa864ecb58bb12e5f4a495b49c8991d2c255c3b849c755d4ad075174a68aba1e0c32b43d32a18a889a509124e23cab87b23e5c418657d8d2ba4dc4194112752d6919344c4dd0f07a5d430c3490f14b14a2cc610f229c4bab621e25d2329a6a81d449c9198ab894d25e20c878a7966519421549c89d4844446d0c69692fa194912da574a494b29a33c5f89d1852f48526246492915)
(br 88
(br 136
(k 7 19 0x11247c534908691123542b69b90a938928bd25c49d1d11f2cc1669d92518a28c3d91310a2f52f1390892bd170b346c166112ad98a19430c852aa104765992c209c892224c55e43c8d5244314508565452245d84d8f25548bb0a242274628c30fe1b48d8bd2f227c48a4624e2ac8d89113e2429c86d08920c5d96a09d49caf92330a594308a12821b4474b50b5236ae8711764953104c49b106474488bb2d43e8ad17e2cd19)
(br 140
(k 7 18 0x4cc454c327226a48848ac20c32459514d1e430c9b0a526aac95a24e8d8429662363689d9392d427251a6215a0b891f5d53926aad9230fa1b4528b54744e45295b26225c6185d0f62f48b89b2422fc8a95e2ea06715e5aa1e27c568a6a722ca45d3114d46c484511561f45984d8ad454d5)
(k 8 28 0xb512e454a29430f644c2e85f942274468b31763145649c9222763884b92322a2eca28630f657d2f139166928af8b32b65342e87b28a1c44e8911763e8454bf12225c24e9d95f29a47d391660fa3495a24a4482f26298316a8e8a129a224349131662963ea360c51362841e44b22616a9391f12745423a5a8d24f42fcaf8c213e4746d12726e878ac922136289aa2cc0f26294616a448bb18d0bf01b2ecd595f3064cc4083f11227c3389b14647c7912229cd291511a0d2499792b4a50b30e246c928891461f4579561221272448b8a728c918a12265242f49b0a3474a084d96a2924e5152760449469c95e15d2660d2a58772d44e52714948ca0848a362928a84d91513e284268970f65785d12a1f42d49d8da34a2763498a0c2599aa0f25da62091061089244ad4845a88fa7224e8a90f24a61885)))
(br 138
(k 1 0 0x0)
(br 80
(br 94
(k 6 27 0x22527262125450ca254529650d2534c4935292184444b52ea494022a8a2c89b23250cb28691121944a8a524a5346786125e5249a8bf49c988f628a47898a822a29990f)
(br 136
(k 8 29 0xba8b489d88aa285d1361e4919311561d41e44489b09233c438a4ada6243e96323a574850c21b4388d511d0a291226c5795a124288bb07924418644ab24bc474cf0cf1c42453109f0ea224289aa5a85a8a30bf1f44d8af0bf30c9d03992715629ca284892e1065d91d3142489b1432fc3e84b8ea2b29289d0d22b63c849c7b17e6a86a966056a969395f534678448da10e0c32b48907133cb506795a44c524c51aa5049d88f12f57c48847ac2112b6856a6e1aacca460f62263145994b26e166224632b42688f0f21b467a3e908979370861aa9885112e33c3da3224e1aa988cba3a44cb988cac2262a685a8a22d2a28518da2344e85d10a23c3d8970b216a4487d1560f22144485796a24e91859a3a4ecad0a2a264749d94d1454c4c511d26e55c9791f2c24849d8591562b45d91933d1b)
(br 152
(k 6 23 0x2ae4ec55c9b92f27623d1d0ba534c696518a2244757124a1b42444792514a3c848a3218a5da4245c24248a4e18aa289d)
(br 78
(k 6 13 0xb52261ec2ecc312526c29c4ba5e21c1f4830ac8752b49d88d5c4594910bb276878918b546c2d2918b30f61751d)
(br 180
(k 8 29 0x998a6a5e5849a85aa361f42e87b21e1130d22ac499750fa26cad0b3474354590b547c2cc8314143c4884884495e1244387b0fa8d8cf0792ec48c3996d26e52448d1d2c2124c514d08a57c504468ee474438a71761f4c314d4bc116a18c30912b21272fc793545a81f8ad2ca1651d0cf4bc15a8d8a08873547b12f58447cb996d29e564619492322fe978afa3658c87a9a5280dc318cf49c2d49b0632bc4bd190cf18a3c8ba91a43c3e9460f228c348911762ea420c50d509264c5d9869087925e4d4314528d55246791e23a23c6d1510771229390a2b26049794d0da92945)
(br 144
(k 8 29 0x5282b25292e3c85b49f1261ac4587f23a21cbf1131aa27d5b025ca52b43b89324a3882c95613b2b4879251a44cc9b14e32e29c9294d266578ac83994a618ba82487b1361949294d0e2ac9662461862664b89b2b48f89da1e1c4418651668c829a5787712e1a49287d184a285f8ea2cc8904ed850f260cc989314e1c4a6ab24643ba3616630c5d0a591d30c598a728c0bf1e4a533c55c618565372ee6a8528e221c354b311b46455d2f11d29c48c9d83b112464b592f106938918870ad224a319e5a84bc28a978cf1261cc8e89e43c8988309749c2bc7716a0ee6195a5d8528919864bc56c52a6e18a4b89b14e15a6791e23a3146d052c4f8ab28a29ca50d530c8d86aaee674ba8510da28246c3f95713e224978f61125c4ca9132da4b844c770fe2ac5394521e46c8e97f23d5903b95a5d85d12f28c2d4b30ad48c91)
(k 6 21 0x21414a24e21e2ed3b46ca48ad54421c8913630c8e88d9660d2474a3057a36ae893a5e12f48cac8ada1e24452b0233cb50851ec3688f)))))))
(br 93
(k 6 26 0x3c92e938514bd27630c8e8850f29c95a1042987515610a5398527a15a908538924c43689f1552ccb082aa32274484b5)
(k 8 30 0x14e3896621c9b94b092164b294514623c3687b04995a5789711d15a6283d89f24619c578a310e4bc5386d30c0569454848917a544aaab61569c9a904d91216a224aea46595191233544185a83194e28a48ca59571aa16b1aa44a865945ad5b11a58c8e9552f256861a425442ea9ca321121a46511912448c6a8a297a1944389f1562c8a28b54bd6909b2de60cc697926e27ca19192ca5143da621371dc8b8225692f24bca313e29c51531043ad29c98a2c63685782c93918a4648995a4c451871159234ce95d2421944f84914e3543492e9389385985f2b44b8492ea1ec5188f0b20b34e449d6923248c5a97a0b31a44ba3a16a125312ca038892989aa16a29c9c8891172b45e97511d48cc51392b22244ba421aa14e112629665c45ea268d84482cc390d21449196a1244848d0fa5941a4248a311e3285927411a568449363542d5130ca5543a94523a0f45187b11e1b446c970b54c479)))))))))
(br 135
(br 147
(br 95
(br 106
(k 7 26 0x16b24aa38852da54c5a890a6e4ccae93528a4b454d6724627644816a50a32a085292d554ab850a5208924650a22162494448c34e4326b3a7a0f644c4c93d24a2344489d16a454ab8b115a14d494205190aa4f41ec8d13a5784383f24c2bc6915b15a8e857a466c8438a5132628509350b25dc4293d18a27421c4287b13a2988b2ae26a2142c91518a4f4bb8fa2c4c1)
(k 8 29 0x1bb1815ac504d9326568a125a55c9e8c51a20ad54c688c52722748984493292896b165142921ec52a4a3282daa6a8a28a928710d61232b57d48430c265395bc085126508d911330c9e9671173142a51907b4541ec992b46893b4a425692913276006a48a117d4b40b82b0ce28ac584eaae1763d83387b2aa2b48127a2429a84e83e28a1d96f13512d535370a690e248bbaa628a494a512150406e4d8670ee20cbc93d1a22b46294110e124409394a44944ea2a6084ecc11a215e918428ce29a3d8929324cc9e891a2e15a9a9411454546c96f23a4657f1572d654c1024d88b1ab18c21c9d366524c99533361ccabab62566199711915ac184f9492ae5345691914c524a991732e60c56843a323d8569834740f622d5b48c0e63d89b13a284931760771122d46889b25a1cc948673264555b19321cc197f15b48c48da72ae136929172bc314568bb8b1304428bb4ed11))
(br 87
(br 116
(k 5 19 0x2948a9392aa2ec439492324f43b87d2d2133454ad152284245290772043d8d5)
(br 106
(k 6 22 0x7b30c4fa32226928ad11a508991192d49e85492a1529193912209f2949e92d3643b85a96219a3e8668da44436515)
(k 8 23 0x4085e8aa8a09154dcd91322a240829986604ad0a8a6e1ac528cd16a1848f90a26e56c918b52844e4508ca15a4884c962132559450a1272294668b12324dc92a4228a4944089b3425c4a989112a554588992742b49094604293528e2b52514145553242474899172ee4ec525232b66889c94126a2445192314a3349d8b11562b6ab9450ad1324d4909792c621cbb8812b648c8b93b344334a10b58893445293a2d69bb162aa53c8f8918aaa262144d8a32b62f466a9a4648a93b4a41362daadaa655456cb115b60c37ea98a31624e4a489f47c15aad9321ac508530892aa5a82d54d2728c83598611209ba8a1d48c8990e645c328d9252454bd2b4928530d63d81374e4a49452aead95a2d668868a4a5d80bea99774dc284ab1865244eac617a1acb1a461325246199d16a47c2d5190da246aa8bb4ed11)))
(br 55
(br 116
(k 5 18 0x1212525689513a53c4c8d10d62249b15235428cc512621c5d91d)
(br 106
(k 6 16 0x2a4908b122a25a4391d24a18a2248a89d0fa6189303e98248c61a222d48c87b0499862ac439650fa4944492a246668d9)
(br 136
(k 8 24 0x2a62a61dc338511262aa224ab26c3052509f10c2ad151531cc2f86d09d1ec2764da462768e892a5a16a2ac9d8aa8e65fc91a8212330cc50ab21c1690aa93aa49824942764e8173441ec930c11ac9b0e62d45d8c9856aa66ec448bb11f65c519a32466184d94d17f2f4ca8ab22eb38694a6aa625824a5688b14661b06182224c50a33062acbb90ea288f86914954c9d87310a2ec6288f9692aa2ecc399722a48cc34a451428a9d8ab252544a095a58c358a08fa1b43885b55b2f24ac892464886185e8929862d4558bb54d19)
(k 8 30 0x618cd02a4b395a4ed4d26658ca997712a56c6689d15624489113494438d9044cad4a4908cd16a2ac9b125344112929292fe5dca2a6a4749689482c54d1ec5a97f1568c8a2862a9a3685692113a4ac5a8c5156344489460472b445c56ca4a52ab8d915b55454c4498a29a9e8a992221c55d2b2fe1a215662895a6a9c8ad97f29a30d3b15b0c54a48b93515b0c3252aba762b6a7a421563456309b1a215c8f96327a4b46287d24245cbe94110e515251394ccc112118a15659d391862b6d59832662928e91348c26ca994125234515))))
(br 59
(br 96
(br 77
(k 8 27 0x1290ad2043884a4ad454ac83b11528ca78409d21629084091a1ac48446a7a2644381548127c10a9494215a2c44687d0b24e5350749029681655513724653cac96529a5687125a3649e8b89d2145524b698530e5a4a6a42082514b28b12fe4ac3e93d26e485350e92de15a94a7229a3a49b8871328a8ca04fa224e4652269280f6509113369481125a4842a82306a1ac8a8591134943e85246c925284870d92c4534331254e421c929a215a408969392422c4a29d21d24693a25a2649096a2ae1ac1f8a48ae2ae9e851d532269281f83e47cab)
(k 8 29 0x2c8c52ec9f10e2349189d17a47c4c8890910aaa524b48887b10e10ea493d56c56d4f0b29223455314f18ab5850a6a26a918889025180bc9a90e2642b93727a3547d043942999151412a634525024a5099a44433aa612928cc520c9d85d94d24a3544091f0fa8988993d1a2164429371aa2244691613528cb50489465883d82b87d2762d42c8c508922c469224544f95a28a4b49e9392fe5dc459571455ac3e88d2424ec8a94916274850844d352764acad88b04f1642590e2ec568bbaae17755d1f087214234b114654cab))
(k 7 25 0x5e9110f608f95a5a89d2fe28c409250732849085aa8a142494569621112465e93b25268815a5a89d4546891f2762849c9232ac9b0b52a6ab8918255232d51d0289234e49114924a2c43d8444932b48909c8525111f55b1061ccbf9251a25d8a385ea9a2d448a26065344cd0cd1222ac3687b24a1f4464b13542423548716a55c568b105192b16a888d11322c44f9223345d98a0ad3148a889123344e9))
(br 67
(k 8 24 0x890c334511122149445390d12b627c9c8914642acd90c5254508cd0bd2642249c9152fa5144293512a5a812b2a489314d50bd0c34a49089f19a4447b0d1062ab68889b14269c668d90f62725e97512a5344e91329e9185a92525226c5194a2464cca28691412f4d393b26a2fa96850b1604da922155b44428aad9334dc274830959425ac3891310a53c9a9151b2b78810b5a4a214ad93b30a6a83660a326d9328421983534389a32d620c3493b1b2292888854a4495390a30a325a6a841a22226558558792149d88b314136365254f45249c9372a24d49e94725259ca798308889b5ac5646911a28ca894f27a66ca3888aee48d5b1114b45ada708893628c9a93d29ebf9252262529985043a8c525260c5ea2230c9ea7668982136224528a123a4448a9671264ccb58608d39426bca69153064f4418951124449d8934a4b191924a2324a48e89525a1ec9d8c14dc4cc6c93b354e9)
(br 35
(k 7 20 0x284608831166180b04e17cad868a3a48c3145d8a316a4b43a8408969165ac2c8a130429838952146418589122546c892889a52688a99d252861893274304328951023a47b08902d284688608d128c2b88c9aa274cd0c10cd1ec4e8ad2a622c99)
(br 51
(k 7 26 0x1a21226098a24c9081ecab875126244a50d208c1d87327235454a3e46455c591234443447d0ad3644c83e88924a24c3149910a668294c10a6748498d5122334b114d14a1b42f96a1b22c46692a24607354d370914a4448a6a8a16a2c8d105930c4683a51f1d4194b106526430c7d0b53349b)
(br 43
(k 7 20 0xd91122945314d2b41d870442855112ad93724a284c59632a651cc11674549992309589b55c5349307662c119330be3546091569c4ac831570c112288854aca2241645305f3144447d04cd3717d2505308c16a5692611126c7105335414c17c9b364176889251aa2b46c95718a214ab0b626e4d49c9471422e2a98931534a4835ac11f3044183096a3145daa61129187d026474e9)
(k 8 26 0x7485301e49b54c66d5b25658c1b221ad62f85a8218835ad370cd2742a4569aa23e1589905351c6188a8b612c3a46c8a12724449298b26e58c959531cc3653314d22c1cc748cd28e264609590b62746a9530960ac0381b24a2c41daae1d29180ca569250764cd1f1b216c349130c12522b4748d923216c418a9284248d51162441a87d0e62744a8f60a1304284e91a24544a9761224a45291f12a17624ce916b2845682eca691d22a2b45f08c16d1308610a25828c96a5258c9589310a2a4194cd16a4186093a14661834461b26594888d91262845d8e61464c84a86d11a2645088955c354244c11324447491f13a1c4418ad1120be398f61384d8910fa3148f8bb0c155cab)))))))))
(br 139
(br 102
(k 7 25 0x57c9ca4a574a7868894a4a2eccd97d52453d751555ac5ad6f1154dcb99592ee24a4a45da5624a48ca2a5a1362ed570a7a46a682bc4ccd11ec2a487146234ac860aee59458a360c1494d512558c3053b1294744984dcaf166304ab9390ee5cca389318a1fcbe8499461824d89ea4628a5354913d4a455d631aa908528c996649519)
(br 55
(k 5 21 0x74c9b4ec475972c64acc98430f61ac5d91b14660c8a9230b3256438c52ce57c46d33)
(br 138
(k 5 16 0x2ce6882ce689832be5ccc087d2c69992515f4444c95e254ac8e9)
(br 149
(k 5 17 0x30414a6893516a2844a8bf18a2b449a763549292917636429519)
(br 142
(k 6 16 0xb50a11b224246cad2cc948950d53146889e9d22a23a533055851d3b584a79663a5191591192cc74aaa2762fd491511372cd2505a4d53265989b9d2b1877)
(k 8 29 0x46c5bcc101d4aa8b55ad1112a284599231612aa9e8a506935462cd90b14e44f53525a0a7a42529af55c1aa5f8ab1623445e8b514224c8897f1761dc9ca320a54f4ce9af316314b69372924d4aa9570ee2b49c8aaa223384649b2723149b8d515a2ec3b9220c51a23fa369d854a5224a16a2cc9289546c0d6544a393566cc18569aa3169286cb26214518919a225ab9894af624258894ad60931aa9084316226cc58852c2242ab9354ec494909572d628c56a72a78a7891a36aa8484928d11514e54f2aa4a559068a362ec4287b2724a4a6a6e24a4ec949452d6a48236cb9494ec4ed6b30e59c358abb0626ebd8449a257c92a2214624a88ac62c24a4529d21660ce5284b53b24a1ac4994964c5d9392ba0ce4dc730c9a766acae9772d2b18ab081224948a32b21ed192bc1665553b1a24a533))))))
(br 155
(br 142
(br 59
(k 5 16 0x14505595a584439494549c88c9aa155162ad99a2d4998c524a3a49d91b)
(br 116
(k 5 17 0x1a25284e97e0ceb482712a4e40dc9115a22c6288327e152294498d921c2b84987b23c2ecab)
(k 8 35 0x169169232344a28cd1b29297712945465468ab62324fd83059952344668c516a338b590e066aa69f9a131e515710ad9a248819d252c427a57a4230624cab83a815c7b2aa274ab97e2ac8c86510a1a24789b56c36969122087454489b21425a8c308f2b66286891519c1444387b0ea34ec19660ae5886891516621c634445dc599332ae11154da728e574b7ac61761292a46895930a1445899a514a515b1769d830a508c32da4d49f9452ba5784aaaa1c44187d27a494408ad0a53144a54114f55c18454a422ac294b515b4e45f81ecaf13e55cb105491e55d1f1291b41ec478c344423cd907b2722c221c41855a8e1ac4a4a12ae444a928211e9087d16259810e5091f0fa5546c94a54c9e8ad0b318a30c4885f0da56c2e91e2fc589114ec585153541b22d64789f04e274bb0ce08f2a4c508f2224386289f3546d45753f2d42846d0bb4944a85753f3442ec5ad111ec21ccd15d1669c818c7b2c51b)))
(br 102
(br 96
(k 8 27 0x6e49f4a461942164b29450fa17627d250a393b3165044da42354da94d2a64ccb395527213658456c9f0864d4429552924ed291332765247d5ac8f8949212669682c632936338a689a9413451b1291369e8b994909f484968672761acc511b13e5983d96b45411f505252922b64ac5cd532f64e45648f97a27ea492d4a4a29631474842d643a362925a4439472b626c6a94129a9d89094128e0572b658cb4a429d8d52a62f4ba96729a4e5770bd15347c96a2a4784e4c330662c3887d28a12954cd12824844a55b2361834842d9294ec56d6318a276598628b353d57)
(br 106
(k 8 30 0x1ec59a3215e5493b0b5a8e5348d9411194a49d8338a113e4792b08f0b63289493a1424290e24c13f21ca12ae4849d88530c468908ea10e4ac529060a095e5cc9d8831321b4289153228c8f21194fc8a8a51c42ccab9214f42cca988d2ca47c9d88312655c4e86d22a19c4793d1f409a0a15a4ad91535646ca994123e23c9ea325143a95244890a72204264a696208f252508ee142aa86192211b284b68892ba5149699511a54c8a8530ce1dcaa93d27255cb5)
(k 8 25 0x1534a41a28a84c8850ce266a391f2ca4b49caa655c068aa627d29372b492d565251294ac30a8ca3618346c9faee236a28c69412aeb185788f48455c564179770d655c4987129e3d91956c26455d1b2c41328c843aca5bcab955119504969251191a2a992b29e58ca394922a9a8ac852a8255ca7877162554bc93510a9d88f824c5d9831525742a48f46c959672a647cad96d2d28c82651b4f4aa8c49772e255c9995b2761c4619552d24f55918a4e4a49151025154d)))
(br 97
(k 8 24 0x891451115aca12661aa09f1595344cd2510e44843a7e47d6916a2ae968abaa251453c889452ae47d3909fa32bb82253b14ca90514914444e9392ba478354a92942fc578670da4f4398872724444e53f4841063393f13605cb10a50bb4fcbb85328a5aca78872664ecd113b153504564284872da10c9586b2924f423d3b4a44ed3522226626ab59655bc18442a3e276908458a98510ea2ca9d89aa521ac5653923ca797615327c8f94f0854ed57304292889531255043456d12a08f54ca3aa228e8c9210bf2c4525352723549485329a47d1512d159534a484b11a4f48f9392ca63c23d4728215a2726091104e5dc4a85f87e214ae8d50ad222354608a21d4304bb91f1260fc8c8732ba238ae94a53553125514908a3a2a5ec7b)
(br 148
(k 6 21 0x2243c9112d61d4499aa3a45f8c14ec4587b05a4a917e4cca524a1aa9f9111d25346093921c2a45792215e5d8999391dc2bc7308f26c4f915)
(k 8 36 0x90815219d192365985097a5acab9551a22fc2d4e9116166558c51622f6569492562d28f94513606747c968b10854645f8b34443b819d1f09b0ee4452d3322cc8d98211e34a6284789b304588bf48411e3a4a508f2cc608b12453b015abb8c53321d21a44295528a36456ad2564615512922aea095317a528749a22c4a68894ec3b9195743053507b2ec4f93902ee8f8a11623453b085464c19652a62d4b59214449f93514a1ecae94f08f92d2a45d8a6a8a2845988ca9e2c413e59a4229e5a8598a92aa254428b10f64b4a6aba276444d11110ae21d3f1451662644388910a9aa3615b444b89492e651c46d4f14f5344ca7211e5749f87b2d646c2cc3d9424e41ec4ed192fc4888d962554889450fa6a8ad91158c9995e22247c9c9612f258c5995534e4ac9a94d1828a85049f94d1365cd450d554cdb8b4a7214ab191126a4ad25)))))
(br 67
(br 187
(br 140
(k 8 35 0xc982bcc597f0ee60cb78572a29d9130ea2148f0f22265f87113e1ec0bf44ca88f6508599021392fd6b0532d42948935405499a499425bc9c92d32a4f4b49670da1ec8989507f2cd1b0b324423c2851306a94124259c5786b26a5993f0d215cc188f46c0ad6305291b2cc5f8855344989f17f56c56c9da3a1424888d96b23a2fcb095212a46d391366c8478ad94f2cc9a96327e518669132fe46c9c8950a626c47a561aa2d45291b3a42365989da264e4b195b09a16c4992b0ee5fcb58af14626c7495634421415c8f13615e6687b11b28cb195b28e5e85f89c96660cb39631a22f4ac92b2de8889f8cd17a3448a87b0909424acbf93d0fe27c8aa264e4c3)
(br 116
(k 6 16 0xb52bc8e85aa7a26c2d51127245414a4088913e28c498d52a4478ab236246246a495d27a5449c89327659c5a94729a1b44498a142294c1)
(br 74
(k 4 14 0x3551b11e2d43d97f2d65344d92b19a3146191d)
(br 136
(k 6 21 0x1210572a4c18934ec5187b08f17a5789e9454b43885fac213a4fd5916a1526284f84796624c4d96b22a1b43287b0921e4578b513a8e88e9aa0c52a51b07d3642bc9905984795e9e92228a4fcb78d525a46ca1)
(k 8 34 0x11d46c304688b2ab63543453b27a4fc4994758423a23c9a89346ca48fa0cd1a24fca38c323a3552d2266288993b32646d4d2d60c530491a7222408f11b25a5e4509aa62cb18bf2265496b16656c3b88931434959132364ba87b0ada9e46c2653b58453c628a930a3349e88f51c46c508fa3064ed6d18348c23c50850a261a43b8d93043649da7213228e58cba96b2b2504c129a1b22855b15624c8987d5240d2608a10fa44c4e4c53452106295b29a1a4b0a423443f8a69122b64c8ada72139264484c14ec35696893564aa96f0508ab22656452a42505490479a29a85487d0a49a24843ea5a91a5625a2f413a47847ab22945a8bd17e30c48d451265bc23cd90c1164bc955524a691d0fa35515)))))
(br 136
(k 6 28 0x4e55b48cc187d17e604b694d2b24a456d3d2e62b6b595512235456d670ae30cdf893256256b788ea3246c9d89b)
(br 195
(br 142
(k 6 20 0x9c8d52262448d8850a1314494909391a2748508bf17c23c748da13f13f3544d9514ccb794f2ca524898811223a51903c94a5583d9b227e46cb504e4af3446ca4622661915)
(br 137
(k 8 33 0xd111e2cc8a84a88d85991b2149f8a091e9295d2de2044e8ab2465ac4f43d97a56c5a4a0a2a17e6888da426c83498a1b2468b503d942554a08850694543e8bd27a114628c08a914a22ca489b24669cc98670862741363591e11e3d83da665cd25094942274a097e6080f6599470e22049a8a11365acb79b23444d4b52562fcada3213504a46129e5749f8b5376b087d156554288548e2284d915546c4082a51b5042a46ac5487107e2044194a2348f099b3656d7f053d612822a49ea32454850a09294645aaea2b623690856d6136436529264b32d64ac3b81853f2424a49e88d1122044c8a5166454a28b50d39663397f13a5f8aa8a922a484c10d927e2544293d13a4545797f2362a48c88f16ab984298a6a84846089527ab08c516a2f4b784d46a98253c38923136464628950ce4f45f8af4a4c3)
(k 8 24 0xc10c153c304948c98bf2bc95a4a36417e9493228a3546292513a48c5a86290a518918af2669e86c94558cae8928c14844a457ab61261522d4af3a42542bcd127e4ac498d913212aad8e94e4234b28c11d28d8609552364aca48c9a4a9a89286897a2d44a95b1aa3a44c8d94544545a4ada9e4947488f2563445e89b2de46d190a1094a726894d1524f44f4af03c9a2504a68592aa134584549421cc2da608ca146a793d18a1c43ea921ad1455244a59b2722f457a664fc51414654a52565891495945958b18b1cc2924fa561393048d14737e60d4149414530668a4a5f5630a7925302609aa06098117a6cc4aa529996f46c26c618d524c2c6ad860949246508d5a4a46cc18b50c5112498509861235249c9293443153d15b2bd210a3ae616951ca795d0e64fcce88f28490899a821473558f29a4ac5cca6a360b346cbd09530c23d390a31322d49108f524494d1464cd)))
(br 149
(k 1 0 0x0)
(br 163
(br 116
(k 5 15 0x28a13a4b44685a8a1354348548f65f94112228c514c1156454478c5)
(br 106
(k 8 28 0x15b04fcad99a484af0af534a791510213cb2a3219a9d93922620c55889850a5206510a339850fa4b46693d14653c8e89a913242106519421423884a8a11d42187f4640d68c89929ea88548a120456d412cc073285212ba5148a8b511a2549e933272274aa97e03595214c3287d10a2545f8a32724f47b22a61828451a324485aca13144b4909220590c2508c509e5444293d2ca2aa9d8ada424e48a982020c610964f5612ea5343d8af142252b694f2725988d0ee27c4655b1222ea8e88b2d60b346492883116474468b504b2844f89d27a5f8599561424f4c1052a324e44a933122564aa91d129242564269412a24e43aa4a15c4e8a12d62343b89f23cd9)
(br 140
(k 6 20 0x9e9b226694a4a53c4f5632d21668e82922649fa66b094f33262cc993d2fa5a43999a2fc4094d16a19ab793b)
(br 96
(k 8 25 0x1651610454895846c8bd14a2148f5245949ca762c226d4d1611129a890a9e16a3589d97e0d24a4b316d1861a4b19231462929a88d16a2ac3356528a364a08999a20e09952d25e54d1221a5290960d4a28a916a234a0a26508b09495543e894853529284c513318a554b28ab2b64f4a2a5a25214273c555330962f49e86527e64d132425f4b28a3272133284a48bd3345042fc50a5228c9094a2525449ca9e0619425649e97931e5056158c2145095619a2f49e93918611a42a8a142334a88bd246484519652723b848d45132484a7a5a0f662c5588f36525)
(k 7 26 0x9181292147b2a44789199a594448c08cd524344992b22cc23ca7867364152a283ba26c98478d92a2b182cca328aa086accd97b326918712a22acb994f23a9ca4a5a43155b13928a474b9969166564b79892525d4345334b41329496330a64ca78929b256caaad61361c4b18bf1b21b25987d0772d2234950d95648e89295928a2f4b19550e2668b52b68a83d8d925a28cbe8ab28a314619712c65949ca9a18a30c669234843453b)))))
(k 8 27 0x246a486cab24f4ae889a2a266525410a49512be364a7a66d5829523205611411825544cd4f2a26a8a79ab2ac246544bf9825256f1592da9c889a361415bc6ca9a24c53c16b4d4d52fa5d4ae9492a253d3327a0cd604a896925a2cd1b11b4e45598f4645bc9fab627250492a8a14a29e6696f0579aa2ea608a293f29e4e4498612aa6189297a29430c2d2a799ac486194f46430a5a54f4b46246ab1e998d92820cd305491250d91b34cd4f2de5d463d4d0ae1fc9ca4614f46d3d13f0cd3555b11b1251aa608d10f62bc558c52ea63cae8509122f46199b0615ac2f4a794a25ac99151251ab64d4908f5041fd4d125292504478672ea12d230d556d134a4514e9))))))
(br 59
(br 187
(k 8 25 0x1ec444568d513d1d42145a9352f44c83da9e5ac23d3b12a5785888897a4d84c95929e3646d04795e8d92b14917a4b49da9a1112f4474b1132534958d545414d53d5b0e647c8888f25646c9da320992b48d8a10830fe5f8a6976345131231361eca99472b24e4b494d14f2bce911f2b24f48c8344af4842bcd910622c4f8b107d2ac9585acb511e514588579a28d89ca2a29e518d51d224c891213142725788e96a11e3a444a764ac898bb2440f6968e9162224628ad1574442fe4d9650ea1ec239591124788313e24229e9a94d2ec344a0a2a2fc519820a11321944f9822544288f0a31763d858a2a08d4848a8ab93a2148f93b12a26c4489916a3a88d85a24c2b66887d2bc4e4a793b2265ac958a1236534368b111224cbd15535429e1269da36484ae8a6a5a226b493912226c68915464236b893b474cd)
(br 47
(k 1 0 0x0)
(br 142
(k 5 12 0x2522ec2d4c1a461aa8a9190b51b48893327646c748c5)
(br 171
(k 8 29 0x4f82842748f305130965acbb132254628bf0c12ac5a8a093d1325549491f2b4518335133541bc1593044897625455a261291022d4bb17a66c4c93d29e254558962262ac8946c534b483047d17e25444a265bcae89110a58851a722366c84a45099a29e252899594846ca5629a39894853ca09ad4a49689d31e4ac6c8b5242595131620cd29e594c11474b43799b56c5183da724d88d8272948f6ad8448b12f25546a9391451ed4d0449a2c988db0a29a968899b25783441ec40893322948bd2ca4e44a8c51762d46a88913d12c5891b334398d91495a553012cc115e669932d64ac9c9471a253c588d90aca3eb4a6a18126c589211264aca78af1aa18aa68a7a729d89e8af3a44ac554c12a660c5d91b23e5a511)
(k 8 25 0xc125208cab6a78a2a4229a9d8569a21b2ac85ea5a578a29351aaa98908d50af4a52306ca465ad2508f23e3551504656b242a68bb0a689d11e5cc4f8b51122fc9d9215ac238bb304304b79690fa6c87312217e5bcae91f252244578b535491847cc10c11f4aa8d9041584354730d524234853521494495450bb245930810a14a413660ad61f4d144c2d49c88f2da4a44e4568952b25e9462422c49692911a2743c9410e2204488bd28a09d24a9c8452421c4c294511f0fa2044794644c5e9a20af25a204d5284628b51762522aa68a664ec29a8c8d11b44b424a4d8bb1253452910245426c8f08e594494aca8211e28d3912d2b2595210a3314258588a14ec4ecd5304cd0af176454e9)))))
(br 51
(br 163
(br 116
(k 4 13 0x9d8991a2254518b1102232948c529223c8a925)
(br 106
(k 8 39 0x23c5349488ca724f4969552a215428959364b311a27c4647d2ae4742cd4105840e68c8ea174ba85b09a1b44091e1fc9c95716a12c3e9661ec4189f24611e8ea42132388790aba262b48e96211f16a8c929224b588b0952522342944ed1910a254990a52249689f272474bf01b25989f29a47c9944c615232a24e4419531164b44a86d0f223444a4a28c2c49099a51411e1341c89505e1acb32d628c3c8750ad1ec4688910a22c5889f16a5489102cc4299a8995112228c9c98b1b24ecc1054ca912230451a3e4b4a89393144b4c3)
(br 96
(k 8 26 0x2ea66a4655c136a28c32ae4545298529a2a6a8847a82595251295242f4490a2a3e5045696129218647ab22520b33358b20422a514194cd1329296f29a205631b216323e554d1aa6494a69454b45049c8b6a2ab5921159066b16a2ab61365153312106113623e524aa92323c4187b0fe9484a4855f45a4a092111a30d4512908f504aa88d4541666688d0fa1ec584691245256f057102688a485989b26a5648a87b47c4692119426cd944c594899491b25f8478b0a72364b7856a521853b)
(k 8 30 0x28a5e8a099a314524475230c30e62b4334a28792721b49491e22417854ccd0f25f43a8bf13e2b4710bf474ac88f8c544d2518f5a447579344598505530b344cd91290668c3614b4aa61a2a2aae08f515210bf0cd14158d15242306b08b316a2526c96f185474b4a321662f4468b519a3155b0d911d14ac789b0d158c4cc9ca2a14aab868ab619a8c8b324211e898ca2529d82f4ad13e488548892664649d85990a314488d920425210a6187d14a5693919a252a28a353426a598c503989b11e578a4ac616c23d210fa2443888318a2d44f99a5bc44d4d0ca2049d88d13b364519322422043491d1b24ec2b89910a2fcb1))))
(br 171
(br 143
(k 8 29 0x9ea4251427c92848468abe5789e8a325aa6a823a42a6548d94a44d86c94d1d227a5852164c54d8b0d12de524c985999325a9489b34e3a4a9ad20b493e948598ad0fa564a288d14a1ec4594d136a08949aa07ed9894b1613ed385702349b0f621459a8aa98a31291a25a4a68de60860969292594c29252365356d0cd09b305350a9966888228b326a5046891147451427cb4a52474968572925bcb6ab64e4304908d129a2c49c9410b3474c191b04e19a4e4af15357d9b0730669824d8ad22256d2b)
(k 8 24 0x18509113d26c908730de1b2578930af46d3b089a3626c96a9a27a1366096b13b2545199a0b32d254a4a0c511e909862365144ec6198a554b114519a6886092d29ab189da6a23607f46cb31135ac3687b12a64c689630a556d1d13b28a7489d9a32ce3a4c5aa615b25228cac95325a1acae95f13b2cc4f87b23a4953d4449c89d862a423045e95313b4b43e895042a9a9289d96225227ca69b218268858a222226149d813a9a618b7a6a9584f88922615cad8932721cc5796330a5a43d94123a4d488889a9a2cd49))
(k 8 27 0x56a525488d2ca3543e8b118a24a22a949a22d49a85792224a968a4842a526081a23786895ea98348d11aac988113260c4897b0d14e4b0857a361aa136609256045896b3340be9297f1d24e4252668e916a2b49a9365848d82d91b2bc5f8b30e25eca89552d6c58af8d528a344a097f2d6266454b295919a514968c1282928b5ab628a67cd29152ba5bce797f53457ca2a368988992558c4cca089327a4e4a494d23e15ea98811a22f45fa3227a46430a6097931e5949699319a2c4a09634946a94d30c3346889e8b4a4a354969334a4304618af58c5883f9b2252344811135445bc56d2927a4cca995a24a9c91b1d29181a28f89b3525846c9812de4e5532b6264488bf16a314a888fa7a5246097b25a58c65d232d646511)))
(br 43
(br 171
(br 96
(k 8 27 0x153524276688d2554a69731a119a13a3f9690ba2ac51c9d9765352904d94a2eca906a84344d6b113292b1851d41252ad81361fd292b612c2988b2ee8f8cd94d0ea34454cc351c2264b5294f4b59631564f81949b15a14c3d88517611f4b4c31bc2528f93d4fc13e4eca50d65f8a49590a4af689aa213d4ecd91d22529c88f8c49452f666c355412d65b4ac8ca91a478bd89628eb18b997b2d647c449631363f85d97e17e5944d8d508f2a53b11f1bc9c82ea5da261ec5491f2c62263f86f30d210ac949156a99212a228aa08bf176594b598127265cc784f8c307f06127d9314a73ca883a88e5949c8c2af612c5f93f2da5354713f282334a98c30deb1a4a24a47cb188b1562524f84f98a1f44889da7a5545f9214d42ee8985bd771fc44d3b31616c9a8a09293343186b0f617637a3603fa3e2245088f2d6524459552c6484c325a46d11)
(k 8 26 0x54c5152127a5544fc6547b18a2d45e88511313e94889a9a06e5149f9422a65dd2b11d4d4252669531268f824ca515e1a2a097913b4a4344d90de96a3608da26b49452a22ecc993528e141129285532265a4bca7e1a2388a29295240a2564d1112568559474b454c56ac614146c56a424ac19b47c514bb28e58c4846f2a54d0bf1812f4d94942a63445e8f627c9d8ab17e23a42962276ad854844d2930c9587d2a256c9e8ab2aa09f0ea548690c21cc3c87f0de628529622d436849495a425f8449b26a85dcc58532c2524aaa8a2522929f819525292a29861864d9633565bc2765791f56c30d690b52761d4b8a3a3164751b4442b4449532563146c94915b1aa8e92d2aa33427e2ed534953909c91f224e9))
(br 116
(k 4 7 0x40813a3f97e0c65a88f2bc4848d)
(br 71
(k 8 29 0x668bd1290144bd2ca2948f9491634b4548668e2565252ee5e5533442b248d2523a9e95b276252b481aa2619aa68b492514d285210c52344f4910629526a807b26c42a4a05a238a9a3e9495b15358c24a61aa22a69a97716144c4a53d14959419ae78c35043348a9aa2b22a4bc9892ee56d2d0949424b4ada4216144d690898a1266b4a9a2b22b26692d18a56ca49334e444c8d0a6a924b48f9332724a53b3043444f4bd19a484b78a6ac25dcad9690cd4e49d8619aa245190d10cd08530c534a53165748a94114d0b22048a93d694284a90e21a42da52282558345292bc30d211253143053b25a2a28e8454c32b61c4a688d13e2ac2d86913629260a720af335190c52321526683352914a609390ea2acd50619aa344911843049691924a27c494af1412f49c953113474d9)
(k 8 26 0x1134943085e89484297e528b514ca985f853204ac91d12218266892a7224a44cbb0c11ac2746c95a15a3984b4c1246314359212321cc548bb15a6182b453354304471250ac1251cc4487f14caf0628fe2ec17039a8a1252fc9195b2aa1c45486b23e089982509211b24746693620c9e99315a948910ad4e41f42ecad2041d49d07f35405e88a4fc8e8792b26884293a4b5250fa5346a88111328a3549c86b17a1f4062688ad4943444b19a5484096b2f64e44d95b4843548d06a9524886a96215a6c95e28a354464a98c127a61b9e3d8304a522c1823f95614a1330945f9824748a89483fa3e13a3492d15e244ac8d923a2982b0e6252365230c50e6284b183f2466a8c9a720c15ad5b13917e515530852ac9f))))
(br 87
(k 7 23 0x49430c52847ac62465686b0fa1764298f2f26885493b2b648c599150c61251866891e5e8949232842c23448f15a2f5190ad2044cc9188108118c5685b1421f4ad8b328c1469c8b0932908a996a0ad14661a9a0bb3449f04ca4a1f44094d29e474d90528478fe0ecd90661e44282cc8f2a43e8bf16a16a11e598bf29e4c84798611eb58430991522d4530961523589f1466a83f8a30c6354b103994a1944093925254ca086316216c5188f081454e9)
(br 95
(k 7 21 0x1cc0d5132b63d8a49620d91ec531022f44c89d0a51131cc9299b3564e49a92d2f654d571575dc22d6b0a558c9d8c58528a655c5745d96b22a6ad131fc1cc528c22263548e9394f4294294851ac4a4908d11b24e4608ad2c616c4c93e0f6354c3)
(br 63
(k 7 22 0xc144c3c96b1462544482d623c919828984b14629261a521823e844cc14543982951513a5346a84e847957294534a33044a53f0c12cc69d234941446896211308930cc114648ca697a16b44c618d146419a92a3a16a334a286923a4fca68b30e625a91a7215744c9188b1464c82ae1f58334662d1316a2c45e8992f65ccb194d27253ca99b22422ec618a14ec20ce9)
(k 8 28 0x1770cd44c8e9232a658c528ad1123146a8688750c228c4a95d1320a944c4855d1325244298a1825d85b2720b4a5258c9098247c8c8b59854940d289a2a12cab8a0aee11e9e98b272176ad8a30949824e4258b148ccd0d5474304ad27c294b51132f4534a98d52724a4748d92321cc2851323e18c4f06c90600e398a116216c4a4c10961b2318399321ac4cc3984f1322947b29e14c106669462b44cd392cc04f294ba9570c616c4e8bb2925985d8e65ac508d10fa2f49ca7624a28c13523e28d290da2042c8328e22462983289a2b25e9410a14849e8a99121f4968a0ac64798217a4cd1904545ea4a18c8f0c22a42593d0e61ac4596907b4e42992308f28c1884d22613cd10484d528466a762c4c3)))))))))))
(k 8 33 0x4d92d0c51022643b8a123634448ca72522744695304990e624469252a62844f91212d2d49114928c46c7d0914c4137514ae9223444e8ae8ee58a4e24e3d88f0c52ec3145d88f4fc55826e93a464fcab88f2b446c28644899102234429972a29396d2961f49492d2aa2b49e877232524548c294d1ec9295b11e4c4af0bb1522b4970a28a2921102569972aa1f4539611364a4ad88f2be4b4929310ee5792b45418a07a448971465748c86510629c244ad3124a43c8d949c509652424544e93133c10e9391512e2bc9e9372422628da2e2ae2bc8a97e0ad4dc58c9fa4e164a49752ba26eb492110225a918d10da4c4ad85692e28c2a49390e0fa3449d11a24e50850d2d12e56c9b97e10e8a811e25ca92a64c4a09551b21fd2d2ba454518b0a429584551b2ac1f49389398a25cb10929624d82745392549c8c89b2b64c4af13747d1d)))))
(br 114
(k 1 0 0x0)
(br 116
(br 132
(br 106
(br 131
(br 108
(k 8 36 0x282604b912f1c48c96528e5844754511a05c9165389b24e60d312a22a29188916a16a234a488155423d2104686124253a5a24614e5c9452440625393211a4549691921e4848e8ee08f4b4ae95525401448b1f44894a29e4392d0872541448905fc7d5f49929c49852a1e2465a84c8870e61d43d8931221dc8791e5d822c4848d28e48cb92321ac9388908e16caa83d0da24c3d89b0538a21c43d8452d43a8790e610e1769192f53c4c50f12f1fc4183092a14e25e4d91e0a72e4398ee262488aa94147496a9a23225ebe9592aa24eb68a4a3a1a42e863282292a293125a24c4089914d244418952c44852b04d15d22a49c459322aa4a86f0ea25a244c50f625e4984a91220c958978e6638a685d88912d2648e92712f1ac4988d29c57c48c952c42385291e1bc4187310e26c97)
(br 138
(k 6 17 0x10a5c87714ab294906394e968890ab14a9589b24e12729c9696a11e4b4939311764383b9612a2628538b928e25e42afe05caca9788708f26c4b4a72921729883988725c2d84994a5f8b989890e3145a94d24e4b535)
(k 8 32 0xd29093551c528911160852c5512d43088111924c988a49352424c8a995210a22c468b108b164ab0bb12351cb924e0d25444588d17224c5f12d55ca721e2324849a89097648ca489aa1a2c6468a4a3a2a295820ca706956c4389321e968538b10e61f45297f10a0c24349312f2e42e51d0b94d458c8d2562697e0a715b0b1214912ec458490da09a87896a6221e4992b24e55c9511904994e25a4d4a6875172a4a8e21c4287926c2ca498a8a1a54c9388d22449c2949797e2d86f05c83d92643c4c85487504a0e4b29492966542a89709317c3981e9321352d2ec4488d136294a992b17e4788687d31c1625c89097649c8791d2562349688792a1bc478ee135594918378a8a6a52d5731e03224d2f0712828783ba626041f51924e0712ba538c711a1222c94110e2ba2c50f1552c252c58a2e2b6228ae97e24645c498da1569585da6a09a549274b4c5)))
(br 135
(k 8 29 0x578f617f29446452a8e234bf0bf14c17e9298a364504950ee28e2c45489689686d2fc8287d11a388a88c51761d8529b218a268ada6613eb685f9171ac4aa620eb8a551c8b93b0960c2578b52d25fc4388f2fc3a87911a162998912da364548308a92554d0308475731623d97e28e9d86b2ae2343684d10a1d4628d92e42ce494bf48c53c998a52ae2550d0c513228c24ca515614c3590d16a16c5886290a55c6c8952241722ec8713e4b4cb8b10b91dc928af1b209f2c4c70b145c938be14d4c44c88d11e21c908ad9264344f9672ca49483)
(br 139
(k 8 27 0x1ecb911a1d43c95515222cab94f12a21c918a509a16c3088525a1ac6c8890a7a9a474548b12e60820d21b2468a62925a89a29e868a7853cd91349991502c264890b95544548504c4af5549b149136214b08428a6204908912622bca506c852962a69390d2434c097d23a4c51915524609a369151dc1728a8a533e14a6c94f2ae5fc99889232318488b54b4a717d2da2caae83baaa2aa4287b14315d525151434748c89189b4b44498a0d645444885246294364774ac06f2552b0d929c971492aa634ae835a5653c8c825cb1434454869572e42c44c9330aa2daaba6224415e4cca74d429c525553144c458836a2a4ac8c93302446929c3c8979625f49a8832562e50d18a5288a94947423a58886858a8e524c686f18d4cc8c8a1a9e57a9a0fe29e538199624cc4ac5f4b421421c83224bf)
(br 65
(k 7 29 0x2252b10e484548a30a34545387f01a51511213c3c83f2a22453b0b6254314a511521422d9f13b23c54829d3b27c2ee8a858a1a2545489118a2244292159419c9b0c555c2a4a492e2a25c863a8e0b919c2c4c712e27c7304b17e3152d09717d2f12d22a3b8d9)
(br 147
(br 98
(k 6 20 0x26cb0897a6264c3798d18f2324c5233060d6a3858d3153c53d5514f22a438b6a661154656f1471d45286c8a7a9251c8a95725a5855f29c3d889)
(k 8 25 0x1f42d41e51550c5353104544fb0ea18a7a460d2928a4b662ba1a531091b3a638528286a6a8e5a4a59570d2a78bb0de27c8aae224653c53c4da8e6142ed154bc1b2a18a52721369895f11614a348852761d4bb92322a998578a89b229ea38b506922c438a510a2ec968c7a2a22a9d8a61b24c4ab91206d29ea688913e16a6c9852da60c8e92322a4cd190a3951143364aea9a45452852a924d491ade1411622044895d18e6c85d11924c4288d16f266294aea8626648c8a9615242924faae0994643389110a234ae9490a64d4929331761dc4d93929e578d595111a60ca795726626abe94d4c410a2d48a8be1b4ae8c713210e5344d8a20da548a1aae126448deb394e18e11655c9da6609c338a315218e578638a218e4484490e1ec224a514f10ea38638ee14e4f8369724a84bcd929225e9687715e28c528a913e4b84d88725a25c5289518e1ad2b))
(br 151
(br 95
(k 8 25 0xa5242504a89250da5384d92e24a1c4ae89151c2bc8e92511d55cb994917f4345fc4d2c43c88f0931330852944894e5c82bc42962204469471842ca25c2f88524cab8730c24489f10d14f2e64c54d4ec2324943e92112227c9717758c295730962d2a38a4a4614a338890a72e427c730b953c1a43f88f1269d85396a5d824c4bb861e44888f13e224c706d1252344d93b0b6302588852de11a9993226248c574a510a5b44c51b11b4d48c842a3a6285888c92125c628a1a4643448d4f4b41cc9d8498fa19c27c8509617c2c49707d21a5384eca72e42caa889326c4d52d05a43cb0e23447947494a29352724b451d332de1628694b2c228ea891b06d0b12d51901b4b12a22347125c1c45384991a0e23c95b29469431c8db7698863c9318f25d2b2bd15)
(k 8 29 0x14f07d18c2d44a8c51325258125a14d1b4af0812a412c4492e2b64898e17c11a2997226c2e498b2e0af1265388d0be2142d8319521cc4587f32e2e416a31caf0de1d44087d0e622c5318a2ac358974541f42344287d2bcbf88b15625462863a9e22a2144d9720fa918971121aca1816126102136469392961f414c4998e2320b14549b2d4a70b553c3a8338de3145587311622a3f9230d625c370af4ac364132368209725385c8b60b64986f0aa1b22e473096a2a3488b0d62624884948d0d22044892a25a628750d92241b4572461324b8850a717c4d8ab23c156c089b2560b64793e0629562bc3489924627c5a98e454364b91e429c14e4b8912542094f17215c588652ec23c38804a4a9510da2644794e8c847126122589570ca4aca5))
(k 7 19 0x13115e29e9182d47d26a314ad9312722443c92114e1229197e14e3645f91e29ea18a78b7a56494bd9194b42bc4b52b27250c3584b0f65e49089712d58c3f94f14f242988b3a464ed3312315e53cb391927623d4d0af0fe2fd5d)))))))
(br 98
(br 131
(br 150
(k 7 25 0x28c5f1822d4be9590ee57c1f8850de1d45ec8ba222a41c49917b43c9595624415621cb48850ee4546ca3a2444d4a31324c448c87a822a448d1125610a2a49b23c2544684d07624423ca90952642f92f136398a08a712b444468691826785049911a29c5a97e1a22fcb1015922304548b50a1a5e5892328a4c40d2aea8224e888ab9272b639858a562f2444ad8914d4c7)
(k 8 27 0x2348e86e504a78a091d5142e5350bea5ead8950752a2b68a18a8a8e4388ea562e28782351712b12a2141e4710a52e452c8d1715a4c086108d18e5a4c12c28e95f09323a5848cafa1172969aada0d14755508514a9e88ca6223a8788e87148c4d5410879221c43b92b16a0f49188d0c24c86889ca8a554a093108a18e9e962b289197926a26a33d272c61654acbd95d2a653ca085c8cf0e69a8b9a7210a9394b14b4f433d6313d24e87a3a24e4aca195f2964c4aa9472462c4474a70fe31c7106f0b929c638b294b2828e96345c43c52d1d2fd5703794e1726789a97949c49d630cf1cc2ad8f2fe1565cc8715f25631c7f17e28291850d7927a4ac3995317ea5828c54a562ac5391e2b64c4a091527aa290f13529617e959632468ba222ba45c505270a518e8a91925648c0ba5c8910a74446087125628c2948f0ca28a6883a9761cd1d0872d4d9))
(br 95
(k 8 29 0x13e59d0f0694bcaf85486951c27cbb13b08f4bc444870651b49a89192f474528b98b657c1a54f12510a265475141f44bc572224cc8e88790e2349322e05b21e2b85f2561628b89ea9e11c43c2b90e23c5d88e93110f05d21ccf0da414889172a411e4f54924a19e4996710608a234574691626254725e52a362de24a4bd4714543c8891711a968b393b2fe21c0e22c43c87b26665c2f9251268d90f53c43c992be19ea391505f45c5256110f23c5d8ee0922941d8aba46494b49110714544953111721ca70918e61e49992f122184235352be26aae84994e282ab83f0ee262a38a3a2a14e8b849ab21223051d0b62824bcaf91928646c959330ce55c3f9470c21549191709a47418cb584d23a1dc9590f22e48c4497f1f41f4a70961264689e93217c09a229225889592d2a42a4b4915444c7)
(br 83
(k 8 27 0x4949ea4e5c88f04152524e55c979391224d4525530b15bca082988526a54c929274f4125611234b4cf53c13636445a4e5281d88d92d33d1928624e5c49a899ac61a446d53033414b08a491e44496973286988498439634c49192d45c26cb09190e22c449d3d20a4b48e97315c4748d8a52f24643492d0a0a9e4d4988a523c9d857222a283643b95f2c22be8b8cf59cb987f1734bc3655d0b951c47897a8a47496a2a25a5e4a4897a4a29291897aae4455b05331622aa19692e60f22a2a494311d254979171054541f4a95e44748a89999eb88348518fa3688aa6a18f0bd112822449885881ad4f49c9d892a665dcb495b28a5640c6a7a465844c53d13d2444d491a3227a8e8b3a220994c51758c06924c3ba0a2c41a52d22e4541f53d12356c29833d05262489111c4c7045a86272604b78a08b12eeae8a7a7a2c28e89aa2a8b88aa2214a8d88aab6214ab)
(br 103
(k 8 27 0x23a23428cc104bc3488e20ca988d122a388723a43cab839a4e52824c2887d0da20cac9365049291b11e1c4850a527c1272948283d28214d5d0ea5243e8a0a3a5484ac256a394111a9d91e22c23a548c12c60ec2987331c2b8cf8ce2de9189f1471a453d5f24e214ab85f21e2d84d843860a4e1eca091b25e13c2389591e1cc1d86514f1242f92613691842a1e1a43f84991624e4189598e358828479321cc4f8852da1a44683b24a0ea41a5a06b2a4b693d1465cd1104184d25e53c3f98e24e399110ce2142f88b2362e4b104993327a51c8c95324aa785723622224c8f21e31c77)
(k 8 28 0x13b0a925a052ab69e852a362a44145c88d494a288da7608753c6910a26288882a5a1268e8888ae25a2148e91148c4b4c70892ba3b821d312ed0f12d1ec8a91e29eab91710649c2224d49e8892be4ec8b8455272d404493e9391731c3396226c8313b56c0b149cc717ca387f0ee2ec5293324653ca28ab50c0711524193116216c2988b95625eab8498e61721b44895b10ea782a2b793e3643593108e4cca789d9112825e48e85d182224a79332a41fa4e0a7982bc89113221c1ac7f51c29e939152ca4e4448c11dc28e4e449a4e0ec2383f22e56ca32461414148e87522227c4688923cc714a26d2b)))))
(br 90
(br 131
(k 8 22 0x1352fc4348b9191652aca725649c2355718e1762352d0a12647081ad2d2ae25e8b92b10a49c9195333e5cc4ad472c42945b05da5a3485d8509625b8ab9353024ac9392f28e5955105da6a2fc45c2fcb126a8689698e514435711c259421c9aa8ea48b982949aa1a5cca12e216c3485f90a51c2ed651324482ed2d18e25aa295321e48c93a2212d2e64996529a2c4388e115b2562aca2a220fe1431fc4394e3489a863a221f89aa321452fc96a8e54c2ec9e96126a27a529510e29784388897e54c978e11112dc5b14949c0ae26c4687b444348c11bc4ac11a959471769a92725e5944452d1c242a2a12d514d9)
(br 93
(k 5 17 0x8d92d0ae2c4a090504f52543d470bf27c9a892a2a14f43cb90b950ca981c51b28621d2715614e868b7)
(br 108
(k 7 23 0x1a4a72424643886b12a0f614722e484a0a6a1f4a72e449d2510a56c2bd150a758453cb713520a1342e94b10a1f52b1174b44f90f09795e49c2f8829725fc28e4da9e1fc919171172dc438e61723285c90613510521c92858a2a27a8c941222484a721e8d945)
(br 138
(k 8 30 0x1710a72e29d9252c24d4419112920fc3286b10550c2769985fa361d45449926a3049186b1c2214528691272e4b1a8e24e969732b615e28c3789f4ac24e538b92fe24e5795b27aa989b093a8e1ac9191b17e398a68935145590d0a687d29c4a84d1821820932c4af0be27c4b473152584a291b2fc24cb910a1623a8690b127a4b4348732640632c4bf4ac31c968b91ac3042bcb126c29c79029d1b11b51c5c97e5288d852a86938b29734d52f16715e31c8685f25a1fc4a8a897e5ccad8c11363848712710627c3990d17e5b8294bf17220c4d8ab0af434a186b0ea24c434434af11b29c919270bf31c4f56f0714ac4f46b17326c50c6912b1cc29cab16e58831caf06b26c3786916e1d4b18871322e4410b94d4b08638a929250c578448d22e45589b4442928d8870655cc388832ca4445589513615543488a862225c90a2ce5cc46cbeaca1bc4388b1462ac3a89516e6086393d4b517)
(k 8 36 0x7b22e17e51ca510f5145591b13931c938a911b086849a2e49d2f1215144d51b13e5285728209143422cb915228c5444894121a294af0b921429e1fd172ac8d0bf56c0752249089124cc705594a3492d059d2f4d4bb9652a250c51d2527649c4f94148c2e6a6a223842ce4489e8da5250529c504ad92d27a95845ca515625493850a1e26cc10638a3a4a65c68a5e0929265244c8912765f90d1820e64185f12a2a44289e8ce1fd0f1162945189b086a7a494b89415142d24d90d54c888418d127c28a9794f2ee5a49d9115442fc9692b28e52ca79432a2ab86390d2fe444458a348c25a638cfa1a2545488b14654c4e49b2569984d95617e1b42250d14a444a710d1064acb70a597f434b79731064ac5194f08d1cc435992d21364ad472ca444c58bf94f2de2bc4d8c729621a4194314d29ca39692da9ea2e29e4ac4ed2f182444b28c71525a4a3a3612531c8d9472665dc6092349cb1)))))
(br 130
(br 104
(k 4 14 0x13d28e214812662a4a718226c878ab2562fc4948f)
(br 93
(k 6 24 0xa0a1e1322944f9192c2364608892762aca990e28e2b8528be19caf89714d172938750b950c5b87714325433c8f)
(br 135
(k 6 20 0xd22ce499360612e4368c127a4eca7867869152528b718e23c578992fc33c750cf1fc2944c8b71826c8524d9254364448c11dc26c83)
(k 8 29 0x46c2ae14a6c8af49cb928a16e3687529c518c12562ac4b89f06ca5651c952b60a72e48f0c72a42bc890951fc23c1dc47a5629c5585c93256c4f8a512e2249309191514a5c93612604692b53c2e8833641883f2ca5cc1cd5b09a46c454919270ea184929310910ce3b94e14a1dc7d0b6256549112e44b86093e106518890a3a5614a0b93643491123251436ace2a4a72bc2465388918228c2d8971524cc6392d2222bca28732dc1e42e4c70ee1844b89f1461a4234b725a244918892224799e0c7234a886111227c4b89915e2a4bf14924e14e1288b0921b45189713e2bc9d85c8c22ce49c4b8a54cc304750678e29287f11216d2fa49ccf54411a538a30f6304d92320a71994cca488f0cf46c248912e49291928a56c9d8a315e444a8a7a24e2bc8885ca925444497323256d1514f15ea18951322ac85))))
(br 82
(br 134
(br 104
(k 6 24 0x41c418b394e53c20c83943272574a798d28a55c33893097083ac6428509025397e136285730a721c4f883a1e14b4bd2509c94e9d88f053a2e41c4787124a244b710756c558c1)
(br 96
(k 7 19 0x2fc27a46cbf4bc1629e93926a9594b09748ca185fa2a09e926b2897a9243c50c5c9761064b89524627a04267851284454b108527a28cae9432964844b89355c2155341c59c2ae6790e56c4a8a14ec43c2eca12dc48c19eb89651429791b2762dca594f2864d46910f0b712e454498672fcd38a34cc1060be4290f15516c369571725a48c8652fc3489516e28517)
(br 138
(k 6 27 0x2e625c429491024ec2d96219c268591125f88713e23c38816cb133c29c6904297e578b72b617e5245c85b27a2050726a1e42a961)
(k 8 33 0x839330ce0dc5d8811462fc12ec68a706b20e13c2292b0bb1fc8c81fd070ce5f8ab93e42827c492a249883946534b10934841492c4b48892c2464aa92124a5949199e5449994d0b91023382fcb14f49d89f11e8784f89714eae85390726a5944381950710710e879572aa33c930b22248c961242a288388515416220e5089321e0c4ab8a333c4a8892861625f8508aa1fc4f8b60ca19e50867aaa464691332ac10a494bf2bc2fc979330b656c3a8538bf24216ca886733ca788721e17e2e426ca70b91c44b8af10e42839a6a24c6d05f21e1440da214a896248c9593526629a2d8a69852bc4f489044962c68690aa5f9610e22ad17028aa22ca90935142204791072464cc1b93b08319c5784192e27c448a694e56c9104b83f8971b4908872844a88f08399e2d88ba660d2538551122ec488508f22bcb7))))
(br 138
(k 8 28 0x12b0b1514a48a7262584b18d92a659c9992712b6343499e12b27267a7a14e4f8af08d892a765f8bf8e22ecb089503397e4f49d97254c408691b249c33c2e4d912a2ec9294e0be57a5e0bf33c364a72dc15e9796129248c93825e4094759c5f89329c49d5353417e5c94505ca5e538af26a385430bf236254364b90bf2bc5ba3a25e24c42949053a5e5943d9722bc8e8e123c5585f8999265f4b988b14e28c4a89b28636429c4cc931b228cb91515bc3485c8bf2dc2dc2e52b2ac2c4af45c2bc5cab623a11d304a29721b239839a725343886095623c2e551051428a5e5e43c9493644694322e1a49c91d2045648ea7a23a5946c8bb2a22c48b98d29a4f5550d90815349ea3238417d3647d0b929250c932aa0b13648d2961b49ea6228a2e4a886d27a54c2e48515253470a6a17228c4289326a4745255349d07)
(br 142
(br 108
(k 7 22 0x2799e21c9b0fe8392514650c4f8b714e28a14e979a22a64cc8f0a791e33d0f22e13630410e41cc1256678430979824ac929171164994314e1e41f4a309b14b29c4290f0f624c51962256554a49332862849ea4210e23cad92f20e4097210e484688ca25e0b94bc90853a8649c3d8b70fe14e40897122839252ec29e14e5b8d10ca4cc6090f10e8b95610610e53a3614f29caf)
(k 8 22 0xab94523627c2fd3d2a69785f9062ac4792b0ea126438388126589722449096f11b34460a7a46455840899972304a4a868b824c9e8852ec524b114654c47a0e2ae1192fd334ec46c29c9d97254d2708f0bf45c4193b24e2d8204a711e43c284b12dc0813445da66133204b10e646c478832e6524959071a429e634106b9a0e22c929721721d8911072c44ec498c11624bc2e5071cc116498ca29e2928393625c26c5d8c149c26d5316e0be2fc4d8b12b20ec358832a61fc4f89716e508a48508138da1e43a9912c224e909725144b89116e5389d91b2321f4958a70ca284690850b7126548a123ccf09595710e584479172fcaf))
(k 7 17 0x1b2a28678e62a4a794311e0b9a8e4f4a888f24238499a8a5f84ad532dc364479331262346887b21c46d270712ce5cc4388f29c2ca2285c4aa890aca678a7a664ad471622342c41e56529a364670a11b25b9430a68b733c87a4e10a49c3c84d9262dc1e4bf29cb90534a28af2fd470b90f64393b2be19c4b94314514e2844ba5e2dc939532ec2bcab))))
(br 134
(br 135
(k 6 24 0x6083399e21c6396d1562e4a893303f97e2a8b70b75fc33d2509316ea785c8ea2548d0bf0bf33c5b97f20c0af2fc2fcc112a468890ea3b86792f122574438ab16e514608932a64e4a793d41c47823d072ec68959)
(br 93
(k 4 14 0x10e5c9672324549292d12e27c3f93b56c998b1)
(br 167
(k 7 24 0x266c488933e304ae9732ea5549584f8af11e29c2821e8510725d4bc8b10e65c94d0ca2243a83a91d184475390638c24e52505bda12844f955282184bc9b12e22dc518af4d4cf09a9a71626793d2e64944895d54413d41cb125610a9193545c4a8589333448d0a08b123416d172b21f49787530a51481)
(k 8 38 0x2a215f2368a84d0b65cca892b23a48cab88389ca564748c85b11524c952b6494a2841c654f43a84aa5a54c4f8cf27616531cb891b0b95ccc886529255ca58534af27a525330620fc4cc4d2464642352d11517e6784a8b60b63a84a8cf1f4a2a5e5896112f4844bc551211e425429cb913e23c5b8bf24418e9993913312a45cb0967534a889c99e12a4f50712e50831d171a44bc5b8cf20e56c8c9570455332343085b0fa5f48d92b1465c8468ca1d4a2858a3a5849089125a2848105392aa082fd2f0498c70b72551512225a9e89b13e5884aa8225e6788394212a5346d0d212a8e9453042dc83ab2182172678b713941c2e455a2a29ca88399150c245c750c120e48a6a22e2c45f92b08a4ec3289324a1224d52f18256cd10bf10717e4f43683b24a5cc4192b2b614e479721ec2e4930a719e4d8a30cf2bc4f85f92e1172e515156224454678b130429c839a256485))))
(k 7 21 0x1472de2b24742348ea4e1b2b798e15e4b82c55f30415e8b8fe17231a561462dc9f09f5344ad2f03f89f0c658863a62152b09450922ac9788729c2bd5b0f21b25d84d45348e9526391e0d92c425d2f05b962a68b914629c304870871fc4748f12725e4c8608609529aa0e0af2e4554b113e4d8e1)))))))
(br 130
(br 147
(br 131
(br 108
(k 8 27 0xa74649e89c93d0a8a7aae95357c5ad6705c8de1acb715f4b4b194316b17126c5c4b70ee64c9187b14652c2722524097d2e4c08d1282544172b58b510a29ad68b5a5216a269552466a9930469725b8cd93a5385c4d5286234a09392a22e2948450b61cc3d8a313ac185c4870fab18be83d8be254a88bcaba3044e9631322dcc71792de3042d8733525143b87512a1ecc1aa618e28649acea785bd6b356454a88d118264cc595514a4f45b9390b748ca985b98e878539672ec10200d2dd5d2a61d4528470f63054347c2e4528a31261d42f89518a2d44d8419a29584d84e89e936644239632864e4919532e42e46115d31c2dc891432a617c54d6b1362a63e93912a2249194e1729585383184d8a724c639721ec418890872dc29ca35c42e4a50892eccf05498e304224b714a4b82d4bb09728ca784696e1765c85314f31c25c9909516f2e4688c50862d4c194b1bc11c4b93647d3f)
(br 136
(k 7 17 0x2d463ad61ec21d791bc4a50f16e4fcc385397614e1a4cf064aa68f84d88711a31c948b75742dc5da822a66885a88a8a72745689f8fa1cc116ae8a733c5745d0930f628c23b0e31213aa9a3e2dc14c2dd5d23411c5aa8248cb9)
(br 191
(k 4 14 0x5b94122a344cb87518a24c4b88729648cb5963)
(br 143
(k 8 29 0x28c5c428a43c9b146a99511924b54f0b91924b4690b914e17c4187722a1523690f15a4b4a28ba04d97255cd18a90d65b54f1060c4c127e0f24fdd31530a79364599b3065dda70a71451522a65686353c252a18a326a304b393127a5c93f24430422cb92941263794521e28c47157122106a98fa14e5d8a88c1171505bd0ad14a448a0a5604ea9e4fd1d32660cbb9672be28c2e5412dc2a4a099530e24cae8d518a6d4d184592a5b4528530fa19c3b96f27e2ec7306f55d1125394126a59c9f92b26425a5387d34429ca995f1462864d9351535144e96727e2643d92b14a1ccb5)
(k 8 27 0x4399e18a2b52d08700de4d99e5f4af87d1165c8b50b931c6a8670ae11d5715f4549309322a5484994a19e4ac4d8b527e0c74b4379831062d529172454a994604e90e2a456a5a5d84389b146224528711524b84b48b27a25a9a8aba4660c5d84597d25a948750be25aa58aea2a54ca70a91a253c948cf15d29cb70b8aae59caf8970a717c2791516e2ec7713528658ca59b305b54f0a733caf846a6a3792d14f48cb195308319e31c85176ab85394a1aa2445f27ea882e45714a11c4a4ae9673164f42e4cf14a2ec8709e16a2f824d571bc2ec7716748c5c4a307d60ca98c70952dd0f)))))
(br 143
(br 103
(br 149
(k 7 19 0xad0af136444b90b9136a08890ae15e26c7114f2042bc470a092629e408c22ce102238570ce136499770c6998a511b28c254531451465b86093e09f5048305c89309620c3c8ad26c605b509e28c2d9a314a0c44f87d0c62dc9d)
(br 141
(k 5 10 0x8d51ca08a3aba2e415ea0a9e1222bc5289d0231cc4faa61a353d3d1512faab93f)
(br 153
(k 7 22 0x66c64429d4f54c92854d7917c5e59914f5b453d3d282464305850a522411629d451452e4a093d20429c5714550c26d5709ea8a54c5b585232645770b961c2e4ce9112325749e94115351449ace0af29c268bb0fa2dc3d85f14c26d3505d9721848c8408a61f45153118a2248887124a27465)
(k 8 26 0x2ba2faa296914569c5a59b0716145d8b4a7e2c2514538a793aac925189444a88aeaae2c2a08a8a522822e547145172bb82bc4883722a274ad18a116608a18832945c8a9081172254448831924543a88d0e23224e89109f22c5047904887508e13c2b8c922a08c62972172348ad13e1385c88b21427ca50571f41bcc89b509e15c3a96d21e55c5189f14a1f41c5410dc2bc274b914a6c93609d2bc5c8a5106928a78812a219c429791061744f94103793623426cad2bc928574912e428cd90c91524494e0de0de2044a88d2c214a6c91509a5c98523229e1bc4885b0e6294ad0fa20c448d614a24aae8b92ed53))))
(br 87
(k 8 26 0x16a08a2743888129c4f8274b914e4ac28a454b91e43183ca3211a2986510227d4d0998c6454c911524a28a454b913e9881e49b2540932d51519229a3689a0954544544c96a14e4283cb2e1322982708627c47191131264bb0264c929c14cad2ee364388a312a2d44988d13e16c3d86525665c399122dc2741124e9922dc46898a5a13a9283886d5742e44d8630a229c469b215a42829cc90892ec5b8d913e355150a7112244cb8790f6364991dc275290b89432d49d89913e11c9a8ad152204b0945085092184b08912ce4d44093b13211cb909f25495a7e0c9172a684988516a11229cc90931ec4da2a16a224910912ba254a0a7e16a4f8254b90892d4d906c86917224cb48912d43b8890b94fc8d0bb29a3244f9254c42245d96e2f83251b24a14e13c3689f2d4a192913214e27c3894f08e26481152274a5)
(br 135
(k 5 16 0x5b41325a8d10895e4a792d0b5182a0aa64f45b97f24a4c41223ba661065c893)
(br 91
(k 7 23 0x20c2b4c88751523049f88324422a3051d254274890d11cc9289916a22a304364548331125446094f1a22d422c5b5140c93103e0bc9287113a5285389d23429e4e8a51321d453c8b0d920c454a72e4294988aca3a948548951a22b44c89f17629c20c6d16a4c541)
(k 8 28 0x2943d8ad27a1344aa9a1369f85a8a694a50c32852a52106548d51466291d0b089516aae98715a8a8418b60d926c948d1286bc841a361521365fc4a91b2d47107b2749884e91215d294428d12362d4449760464b517cc509523650c4587d2ec51857132274bf8a92440d1244bb13a4c4bc9150e220ca789924a28cb48ee1a20b51249b04a893135364535432566449b0ee4743a88915d2ec518be09517ca5015d451cc2f0c511226ca78ca12629426cd90ea2248309146c1a22243684896a2f8832822a44089b1c44e9820ae94a40813ca52742ba408510c2344a891124a28c5a92d014c9127c2394f08d4cc3e8b525a3691b0a51c43498a12222a3499229aa084b4a898a9884089b2625482049b28a46c5197916a324ad04e98a454349312665145a8ae1412752906c86925a134c51312ec5a91535427c4ed150d92951d0548a54c4515152e42a48a91b4d4a7)))))
(br 135
(k 2 2 0x998d9)
(br 149
(k 8 26 0xee4a8b927413a3242f95e4fc518b54542656f08d1ac5285792e08d2d44e87704e4c46489726c514d11251b22825b96f1063446091218e22255c968a31bc9285728e1725784707517ca78d113643854831c9e8999932762d4289b22643654111d5346a8de4c4b90352624d8638da4942e45f1a22b44489714a49824d4f2f251c3e93122a11c298810e62645a81ac27ade4392515a6288e92d1461726c89b27a2dc504ad22a06f54d330692828889987d29424a4e8a92fa51c2f9150b95149c84690211caf33c2a431cad262264a78d1122294578771822dc9f)
(br 161
(br 83
(br 184
(k 7 23 0xa515e14abe898a523245a8bea4623a4e88e96e2223064e888a524c44d8cf27c5fc584b76dc4444f49d5a433c429291a255c48c812d21b24f8918ee1b234953262a78ac97928a4cca093927ab38ab84299e458bb92310e1f4ae94d14a234a994f1a24e4a093d11163cb6aa223a53c378af2ce0c44a8d115a544648b50da2244b89f2d24c44448124c444948a946463c8e9aa22254525)
(k 8 27 0x28a2d64e89f3123544f53b272129204d917f48c0fa5e5192a42bd4f11a2eaa08a6b0a22a5c92508895131e4f81d8cf48c4b9af2fe13a578b9115234a08579aa29aa78d7888a76b7b0e0d9222409a210a2746a8912824c49513955c2948a96904e90e184238a50ce5044885f224989af0813442bcc917218a4584f9852d44549527249426ccf0d953c53c494cf22a3581bd4d29e5a43651514a4c467a3219e4a46c85a93e25c8354c474b084da225fcb78428ee3449e94f1614e4454b512a13a9288e9114640298866293a2ec9e9190812a44d8d116a4f84088e9b25042e5112a22f85344123a6a86a899152324528d125d5d))
(k 8 31 0x2324948a91115a2d462867a5228224a678234af0af4fca88810894a49182b4cf11ca091944433d4f08d0dc528d11713242bd470cf23ac789494519c4942e51121c23a679772fe62cb48b514a48d570b527c2224998a0612e4ab9824d833ca89151124445a8870ea51c6095713e4d8c51162ed5315d1b24442d4b71ac28e5797f33e2ec5756f4ec099952324af2fe20c2f8d51a22b49b25c27e5a8a91aa2644588712e15e6486b18a1066089f96e2ec68a5a0b92bc77))
(br 159
(k 2 2 0x6c925)
(br 167
(k 8 24 0x5a8cf25227443851c9e9512bd2524616a4f8370ee2b4688c918a29415e274cf13335433c8d13e18e1b267a3a52c0af5044f9536051b0b511963c4f86315a2dc8911619e35847446ae2326a897f3223444a9452c251d230449b2604ae94b2361b2679263021231725fcd91815353d272494a995d1dc3646913d0919724089106399e204af0cf24cae8d12324288c84096e24c1d8b9294a726a24a54d2d09ea466084885c4a7494688890d6314608b72464d53111b0a74c557)
(k 8 20 0x544d51410a52d5250d92fa24c8915333c9a840a8a584989291531b2c88988989454cd110a51b29c83653d2528d82bd1b5bc2829292927258488a760a2a7a52cd908524a24c9894a444688ad16e33c6393e0aa94d2a24c4b08ad15f2d46891a1b26a89489d2e23546388b27d3d22261c4a86948c4ec2b46a86a992264534930d9504af029a764f844a2215e98821c6893e2b5230af25c2768a9231a24c4448971924d8628c716e3249c8d912a6784283b2944446c8c716e2d49889714a41a3213e51557))))))))
(br 135
(br 131
(br 90
(k 6 19 0x2225248fa8a2b463a524e49184e93658c448c518910e51c6a95f29a444ba9152a24e42b88d24c2fc7f2ca3645b92d)
(br 142
(k 8 27 0x2b64792d0a918a062ab69c97334e25ab58631bc18a1786b22c5cd8353c53ca515a13f36421449922638498ee0ab304518fe1292745696e2ae2acd10612ec53c7d1294c45251517e33c3644e89318a2ac5d89b03eab6bb9a731e18a434a487b2ee2ec4db362521bd8b0ab60cbd8a791619c14a5b8d51fc4fcc10d11725f89f8d92fe63cbb96f0d22b44a9152f6304a48ab28aa98a98ee1a2ab8a095333c53d3147c1573048f86ca824c445a9e9e8a2862a9e33c4e98727243523)
(k 8 30 0x292a39515aca7a62214b78d927a56ca985154f16f3042e49d2a651c364b28d50da264a499913a5d46116d54496a5228e1265ca2a2e2505790a0ab62449490d11a24c338c10ee33c988b70a622cbc85bae65ec9e842932454a892d0fe8f8a782dd4f5144fca7a625282a69494111a5254f4e413d22c4a49d0fa2a44a5152c62344f5492be2a6a094d1414e4b59724b55d086a8a524678c513130426cd91522ec9693948c53c5292d0bb5acb195b2a65043a8d90a5224d1)))
(br 143
(br 91
(k 7 16 0x1330cf22a0fe9891a13aa2899ab21724a84c8af22ab292509d1b233c96a82282106549823445a85253b21a1cc5788aa62528398750fe2bc1c49d1761823b93e09d2b42e4d90b933c2b4830712fc2e52504c48f2743689115e20ca90ad125364d10a91726084ccb94551d)
(br 59
(k 8 22 0x2824b42e53324a6782f8ad1923e88912624a505470cf244172214cf0b92ecaeace53c2b46892509d2e42597e0b90fa5442998724651d7745457424cbf4ec24c991462a65584d8911fc1ec1ec1ec9b2e49d8c50792644ec9f0b928c1ecbf10a23a23a4a967192368ab1124785687322a14d4f42ad7728e55cb697227c4689ea3a1332b52d2520da9d8a09aa1fc2e49913d364514648bf2b255ca39290e2264890a2aee5ec968d52e651cab8614c42e46c98153c51ca892d494af)
(br 51
(k 7 20 0x2948910628c2b8611921129d88b15613b0be578ab26256c418a91822949313127c2bccf09f55c2948a96119e3045f93b2e42fc23cb91ac1592bcb918227cd90c128e64c8a9572a661c5a96f0a3574c5044a7611e5293122a4949996f0be3f82a4c119e4c45785b2f248d1d)
(k 8 31 0x5c93102ba7653c9692928229e5053123629ea984553b262a8811cbf16c56c9893a1262bc8a89d1224eca88531a23043f8b51761b82bd790febd85c8473242d44c8c10b95042d4910a63444ea8aa384c46a83f91a0dc558a891e2c24c8811822b6a08649a22f2bda8e15e4a853547244070a30b92622b8ab05c1362e4498ae2644587f1464198f2be15e2622bc6487515c2799e1364c46f18b27c2e4a087d0cf2bc9886796d56c91a3a12526c488931a20dc4c89d0b51a253c41aae2544c48f02e22c5d86f1561fc6b15326253c3894d29414f0af2d492926244298969792643a8c91a2a385d8d611e1d43d8830fe244731532945595f0de4746788b13e1385f))))
(br 95
(k 8 23 0xd1a9262c9c84f49b0b548d3b2d627e8d8204265110b51524897626c56c8d07746c5149308d33c2d4ae93a5c8948ad96a5346796b0fa22573282276968968949263154f14129e29e99a3a1124fc918cf1763145b9111414752511d0b52665c98229e2642a52515e24c568578851f44f46d0a90e22ecb50b55844e821cb5132488c116e528948cf14f26ca889f2ca1b43d9492b21f4a689da4622416a4393329446caf07d4745048325a28292a1a10e474b49470fe1dc3d89928a2146086294a6884485c9151992b49692927626d332ae5044f85d8a93448e896a4a2944443b96e13b2e45b8a914aa389f853136578b18a3ab648d8b09d24a0da968448d118e5493d12d33c609155cc2e424460b024e4688892922a45153353d31)
(k 8 30 0x10e2925b8ad0d22145249313a324a296716a304638bb94718e2dd3113e55c14c33c608a9afe23ccb8ab26c262504949533154706959c25545047087294c913b2d45d8a493131c4742944d2dd5b0cf09b23d0d09314a364638b516e4b48888517615267a4a0a4a664a45291e14a31c5a8ab3642b8628ce48c475150874442666393a0d4218c1176147494a291d2ee194cb99e13a5b9572e417216721c8f07e4ec9b18e65c5a89895a1fc5d85717c172478479b23442f8430fe27c628b7156224608ee13f2625148694907b6053308f0d90f4179831565153d0d927264d290a924c5684cc8f27e6489c88e2142dca50288471aa1ec8f1fc2185b9120b9274988b73022b4219291dc31c5f16a5785c813a5c91e24a11e5c87725a22c4c9b21f4568d108ea782a45c91e628430be48c21d15156224474a50fe3045a8bb0449b25b85154733c2e51114755c6b06093e51c83))))
(br 131
(br 145
(k 6 27 0x23a1492c28f818a48af62fc4b88f2a26143f93d19e989791b2214192a798e4a46a89d11d4ac4d90d26a9684eb0e13a528b5)
(br 167
(k 6 28 0x2ca5843b9452522525384696e13a47896926272678852920952dc549491828f86893f2b429d4b08531c29c179721169e85c94a0c53447d0ad94b28631c6789d14e26d2d5051d11d4c4a893528e43429519)
(k 8 32 0x1cc4fc5dd4114e1a213f2acc107f29c5683e96e0872d29f853ade5d89f9361765f855d411226782ec62a7e27e594569575bc679790e65852904a8ad0fe5b89d15d314d195719e2fcbc83e94e1565ec9b15b504344c147d2d2a64f51d0a751c4c9510a74444751921a10250c50ca292926a4455d25628a4acacb26286286314649892324a4289b134259430853b221c49a95f2a6564c0adeb58968bf972a5895ae225a4a49a9392966083d853972a38a29c726a65c8f89689b17e28c638852564d45959f2223ea7e14357426d2911d4ac9cb0e07b23a4b4af95329623a9e98722c8c93928eb1828c638512d21844a9492e4958ad11f13a408888fa26c2e56310e4649a8b711a4b4990ad182a884984da2267c6391d09b4b4bb8a599e4ad314541352e43d9772724f48f89b23252c9597114e1fc29d511aa2dc63a2a4b4b5)))
(br 143
(br 138
(br 142
(k 6 16 0x40a9a29aa99914cc2e5450a7524b999330e14d54c770bc8c3a9a408a91722ca575334ec29c9eac214ea181dd592c2608ac8b917e56c3993b2fa5253f)
(br 152
(k 6 20 0x6a4624d397b2b62d2a2846ada1692bd7f16d1f454ca5322b399d09b22c09b54cac94e6ec9ea7614559c959850ae56c5f87f1125644d9aa2b6ba89d8ad5249f817ea98eecb815d45276564b7)
(br 157
(k 8 20 0x5e4515931324cc5251b0d228e8c84593e0ee4d8a28da2daba8bb95d266a68b3ab20539465c89d0a63144c89f1366a85385e499354448ad15329417661ca723c2483493a22c574538a50925e42949d26c0e25788b15c13a388e611a0a25f8ee0a71c49f09d28a5b82d4af0a7274574d52f654c398c513e15e3b8b72b630aa205aaa61a42d48d11e2743685d112539970fe11a5b85c85a8569925385c9b230e2b83b8fe1b2408a997615a4984796e578ae93e888458b70b5294c1)
(k 7 32 0x5848b3aa59cc697d2a6116ae8458ab1029e860a7e1829a89e93a07511959c4488b17e99857b2256ca68a984e83497f0be634a698f29ccd98913d37ebb83b8ea13645a6626abd8aeae614eada2217729d4313348c2bc54da7322bc82bd814ac0da21424cb5444bc8951aa288bc95d584246bb89185794e57511136c38a994a0ee6093f0bdab24643556151c15ebc93f13a305515141dc4c8b513a2ee5393e1112a229d4514a1774ccad16a234b7))))
(br 141
(k 7 36 0x1a71bce38810ce5f4cf32617c4956d085564604d936e192bb8229762d46a8a29721223a94e25a4799730e1cc2e42e4a886b0ea53a8e17211cbf0a74ec19c244a759c418538538bb07f2fcb5034992a282999e364408338b60851a49d15228aab8548812e4a50bf16a55c570b513a2bc29cbf18a4f820d470e22749994f1123d82244e8bb12a5f43a92511e24c4f9af0af364cf1561725f9a130a5749d8991aa344628ee0ae4ed3f04e8ee33cc1)
(br 153
(br 91
(k 7 19 0xa78d933c2584314517ca88234b92de19e4aaba09117d3b0a90952b41e8da1761dcc104792229cab0488b94750d1120a89222744a97619e5c83195257812aa295214f2765493a988548b914f4b4448712223442b4ab1821822bc9d2625446116a23a095474a91762b4869492a24c4a5)
(br 83
(k 8 26 0x5f8bb88d224085224af2d4359432b648ca78911a23146480eca513a348b4aca0d143443489102102528c526c10a2a5452b6234628bf33c276294af29aac8b28cf1692ec6291e312558448a799e23c428ab2de13652857b461672bcbb05722c1a46b54cab8a781e5450c653c4699e0eea98c09161b248c5f05f1164782fade14617d3b0790d4514511762ba204a294a5c8c08a90d93141235dc812ec2ecd107118a8c84899e19ea0868a4a8e84685c94948ca09191126a84585d85d93a494a6aa21ac245571d313c102489574b46789b0ae69c2746a8571a222c5d88d2a42ecab12d47454ca50912e531)
(k 7 30 0x2e4cf59c4a92525a5445a87b0af1260c65497e14c3585491e1526a8b38ee2ac33c5f19f53c3f859c92972354a88ab5741825ca1a2622780ee19cb933c8500ceb38c10ea22d77246534ad8a327e4c42799e2fd450a1827453514499530761ac558ee354ad9760cf2e422cb3a8a7245ddb71563558713104e95e3ba761720ea6a4ae87f17e4ec688a90b922d771563551d0af17e5144d94a047923182b386b19d6f)))
(k 8 22 0x1cc5cca092b332434a493f24a1ccaf0af55c51d5909f0cf2bc48c4786329c688b52a454433d6157415a478cf0fe5b8a38c09251324c4af1dc14e5ec3b8cb8628b764c558c94c54f19334464d23147304325ab14f5642a6988c9252ab8aeada13aa2817d4f4fc5a9221410bda4a534649575cd31182344ae93f28648cad8b52ec5045381911e5744e8711aa2fc4c9251522d43d90a14e53c1a2568da5e42dd410a72bc2ec244d117c344538ce246288a79aa1a24d85b9b22fa29c4e98a286534a989b10a17ccf92b29e5747709f1ec5046294d1162dc5d93114f2a455d5d09d3642b57933c2b6688b714d5749f8a7ada20c56d413051d023d4f29a68ca9a3a5b441949095302264b094916a2b45d85dcaf5053f057923474a70f65456f))))
(br 103
(br 167
(br 141
(k 7 19 0x122578810a73643988708695e4f4399250a72754109123c5c4bf05395eb083894a0c22443a8a09522bc288ad14a27a1b29293314a274a72ba1262bc248b8a4a1943e87517e2a4528e255c5243a8af1524086c8bba72b09722ca1724896125a628464528a2274308771221c4358c517ea882049d0af21429c9110e1ec969923522fc474a915a5442f8a313e294c1)
(k 8 28 0x13a14e62a3a5749f88e97e18e428c28d9262574c0afa62c3155302556f4b46c9232a423d3909d14e578988d94a44b55105388f4c4389513164a44ccd92569289199213a21c6394b272364c1030533286364a4a3a23a5495d1925849c951282a28a28578c1474a509f204474730958a192b0a22bd7112b1846087b11d2724d9531394c4c0898898885595251692624e45b8612a6494bf0d9122a4a66204b09412e45142bcad133294918bf192314b9a3204d89c8ee55c638b72e4b784e94e1b43a8890409724a8a30fa1825288f232324569490af51496a661cca096112d5450d))
(k 8 35 0x8a88a8a3a8258ca59432a24e49196713617226c259632fe5044b94314951c8e9252a217d331164288314929c4cd3105ca923b83044754921c2f96326248c5b0a2a6649429d1b24c2e44cd3157c18e8e82dc9c95f4acb18a2a8648cb91766c831450cce97f096504958911b23244d88930e3143f87b1764e8a315a25c63a6646c358732c622c4192544457445895a669684946c92d13650c8703ea564f5772ce51c9898b2c622c53ae6026d4523a31d330b75042fd6328e1cc9ca7e48c5295f1114945398b2eead84d82054708a97533a5345d929302a38a537e4e496853a4a988b71225044c5512de43488a6628a8d85cb1628eb98a2ac624a8e85f2bc27e25a8e9a70962bc4489b4cca597928a5445393913148ca088b21a20d57))
(br 171
(k 6 28 0x4ac26665cbf22251ca69412a24d4a496318a56c4d92d12b27a2bcc99411768e8b3a6217e9d89686b2dc4ad2313350d3f12627e9c8d911b1dc5390d)
(br 99
(k 8 24 0x4ec3d9252748890d2325244b895a6208314627e11a264bf2743b9722564788b13b0af4cca745429c6a8fe0b94ac3b88312b4ec6a86b2c64989993f2445a4a094909293a4ed2b4741dc8d941266594b191917e4942569da3a444a898a06d14551c2f95e25c3d8c113f11e1ec2f97258c398872326c83142e49d296364a896359c3f91d14e9185c84ac1b5252743996f28a60c5c9234fc2e44943689518a998c123248cd92762465381dc614c453493296a782bc9d9725449a94112e49498b1611514513a4653327e4ec41a8e2629590d23a9c8a28959314fc4594118a4348c8a724a27e6c9632b21eca7ae62922660c12622d53f2e4c59772a28a925232434918a756c2bc3049894910622c6c9412da44492a7e4a45644748aa625043b8d91264a492951222998a72364352d)
(k 7 22 0xb98891472bca09971a261cbb96329e26c929430974749895b11b24a1322756526224a8e81ed655dc51d3b11b276448b386e2ee9683e89b0be3443092e998428b930e1765791b44459ca7a7211d4b45c96e14926c4cd3d1065ccad860a8616a10eb89314acb08b71314b4a8804e9522353321c418af1325c89b13e2b51111115e4b84ed4913d565234544b44b51d09f26cc5))))))))
(br 131
(br 112
(k 6 23 0xad14e23c4b877292264474b72222a41724e8932924bc3e9551462fd0f054a1e9888f99221e6084989717e1fc8890a16a8c88f962234484a527e54444947)
(br 142
(br 138
(br 139
(k 6 12 0x951fc1fcb714e27e50cc50a5364364d512f10a21cb914347c4bc95ad20b99722b49331a4fc6349e90a296b491f2fc524a196b0734fcc595512d4acc7)
(k 8 32 0x5244d96f316514a995b25649c4098930e5e4d5834e978bf52cd5a42564c796106ca565849893f13f5247314960450c7726a1b243d730989b243d7b10a29249d1f0bb14626cb28d9172888a1850cc15842eca922221e4e8568ba0fea48d92ca9685d8a4896a864f56f1261769797714333c5dc638b7ad69384789b61c1cc3b88f2de08eb1a960fa26d9512f24e5c849d6b62c49d7f0c768c50c629111362e5791272865255314927e4f44198b13f54d0f08f47c2c69f9b30b790e14c559c710661d4312f5dc8f8b15cc8b11f25e4f4b794b5a49c8bc96326214d4bc9aab64f4aa89e852a722e6b293550c4d4a193d0ee54c6c9952f22dc888ba0bc96f32a61d6350ca991f3165249a8fa2f62b2ae9392625252d056c90a5e4b4a495335e2dccbac662c0dc9685f2d212d7717b5fcb7a962d2938bd95d2c62549898f24249c87049cb7172b797f2a65ccb494b5aca7))
(br 135
(br 106
(k 6 22 0x4fcab0ee1165d9232c654cc785dae6091314d90ab1f49e8a795a1768f88302054115a6c9ab156156ab85308722cc79732e44c4b991f08b24ca50a51fc1f421cd9284156488a131c1f4b114527a484bf)
(br 104
(k 7 29 0x4695613921c4b55d28a4e9270ea1e4444a923e6288321a2fc4e4a509d28428cad29204393f2223143893a554369452423042f8694b49791f21a524314ad0912423e83297e2225484a9421fc9397609523e489212723045487514658ca995514a234b705bca52525948f8690c210c5d8c10a52842b8791020ec3896e1dc6286f0f62ca2ec3d8c11024884853729255c939230fa4fc9787b11a3a8528fe274d905b8832943385f156314b1)
(br 181
(k 8 21 0x3648896f2a655cc507308f18a14a6ca9e574c79a70ae3e83153f1bc9889b843837972a7a520c23b8529612aa2449088d1425144ea4e1b2126628b924e4fc182949762345699722c116574c5136284bd949242364304a5062aee5689faa60c553c6f59418a558569b224c24ca924e434c71532925ec8693f07d2acb11290399562545898a14a5d8fe05949111a568aea42304509b21843f8ae845aca2845d93a14aaa81a48b2c44a54508b1524a894a8249c8696e27e594bf)
(br 134
(k 6 13 0x141030a826788107d2343a860a7a2b653c6f1571161734e54f2924843aa5209d53ca50a790a17e4e8912c42829c8c116248c514cf0cf1f4ab8bf27a27aa9a3e28a5252f)
(br 189
(k 6 20 0x1fc628c19292de4f4a48a123c2dcc70b72ec5c5772aa66d4f13961c4189f93d05b89d53d1f29220c67aa60fe988ad95315322d2f087062c952ea554cda9e5b84398a69cb196131e54cab8cf25eb9923)
(br 91
(k 7 31 0x2748f04794a1d49e96f22c6795b1761fcb28710762ac5186b1621dc594a11532b64185caf22fc2a6398bb2b6484548752b41821fcd9116468888ad11e3782e51f5041d46108b5542a64a434997274a487f14f2c41856319e0de5692a1292828f8cf1b214c5da4e149514c097527258cb78a4a4e48523)
(br 160
(k 7 25 0x15a2529f9370cf54c3f93d0cf2ec204d90c72c447c6114f27245854894a8ab182b6568a10a6c28610fa58c8d0409b260c1f4bb12a28c54c6caae3222c6a7997316584b792723e5dd2d2220de49823c46ab626c569630fa24c7312d1b23b8c895322c588b899e07d2ac678fe0d92e4c70d2a7e2e5d331458c4fca98e610ea78bb5d4484bf0a295b19eb89491b25d44ea461521b2608cf15a31c5f8bb2922c555)
(k 8 24 0x5d9611024843f9a721c4d8a12a6176574489312224843f93a11923cb08911523044f53f2226283154f31c588bf13733c4c423cd91362c460847a4249c33c6c98e4f4ad04786c89d24c4289510626c62aba05c2b8670ee136b187f15611e638b11cc5dc1524e8c1085294870ae2c43392f14f18e2c45c87758c1ac5f06790e4d8a79631fc574ad0a7ac64785c8c51822c48caa61823153d13d25a4c49c94924e1fc9f95747c31c8322c1ac3146c8fa9183f89b27e20c3387718a172478c730615b3144587524219c3b949252558b297e298a79530bbae62548b0cf1cc939932ae17322cce98f22249cab9812d213722cab927364608b158c594bf17747c36490ab660c91b0e0b90d93122b448881314364c70bea8a5352d29229a47cba8752aa594a4ac24c54f09b22c47c7704c54f2ca43ae627a9187f12733c6f))))))))
(br 144
(br 108
(k 7 21 0x22e1fc3093904e9a26082b95a50493a7e24e4d89f8de24c538a28a533c4fca90ae8a72745189b15a5cc919411021d48b9720ea06d1f4652aa1533445394a47825c4daba554688a294e978478b714a1cc408770fe5044385299e5d82342f88ba7e3e8cf28229c3f95531c172979530ea1dc3c8a113625ca085383e92e5689198e45c9e97f0fe274d5)
(k 8 26 0x2fca59271562045ccb91365396516e083284c10d52ec1065095a2a42fca514105494ec792f5242ec4a49aa5e5acc395717e2923787f2d228c9e850a7ead8508b91762a43f8ad0bf2445294916c56cd59531462dc23cbf3445940eaad93a1943fa221163b82ecbf25e2e46542fcb92d264cab94b0fe1dc308a31522ac9aa2e1525385c9aa22c29cc724e4982fd3d14e12647850a5e2ca868791451a4a087f091a7a6a856a5a067d5b25e569769a84384ea7a528771f428445c504d51265fafe14e1426091a15d26a5543a98115d0912b54b1552a44d94324e5389b94314cca8ad8de14e948b297616529c548c2252608568b909d21d411414f4cf))
(br 150
(br 106
(k 7 32 0x55840824e9495b126a785bc9392a6543789310a3a8ab0ba6d4249793020ea4e92252ca712f25c3991710626c0924391f50424c3151f2a429cbf093a526385d85da821d44188f3642ec628d928247cad0c705598e47ca728424531127053922628731264acc997d28247c4b8bf1422ecb1)
(br 98
(k 8 33 0x14e16d116568144379021d48f94d09259421c3a99e10e9a8b2a625ac4988d302444a7042a9e52c53c8d0f624c5193f45c33c4a88117621cc11bf2fc26a53a4617ec986786248842a820852042286091a254459560c112223c2688a50418820b0a64c1d84892a44422c810e25f49595b27423c5f89d1cc2ac4084094e364989172225484388f888a86554275172d649c9193529c1162f91e304204bf26c29c30810e22c8112645c9a85729c608bf24428c5595b17e23c22929274888731526888b93f2f22a48f95b10a24c3088b842a5256c8f97929cc997d0ca2ac3992b1172fca08711a2588b29350a71dc29c47946214cc845a22182a092717b33c2441cd6157421c678c22c2444c087108a505790c13442444990215d22c4093a0861d4588c115b53ca90b79a21142c8710ea2043f89b13a21c548c114e4c4d908f081274a292325614e5f9351a213a5591747c7d)
(k 8 33 0x4884888f19e2843586126a20c8b8d226e989410da2a41c96e3042ec3045d24c2449a91a02ec46a6eb291f344be86f14f514b494122e145364c725222d751651221947b0c122e23485065282574b58c744411e4a4bb204244bf0a28b29a23288b10a25c94962145244468bf0914dc368b11574a428a94935152638d929c2dc23c429692ae0d25397628c3b89718231cab04794e4c4608d10810772dc3d8732ec49c6f0a733c2d92a25231e609365542ec33cc118e2fc4786f2d2644c091112a29c948ea29e29c6885b87f11e29c2da21d291a22043b9221a49517e092aa8ad9520a7514d908f16e3984a8d12844683452922233c34822cb7364308a919429c850c103ba525e4418d923e23c569163a84a9621822f6679360872546785d90aa088f8cf4ac47c958a0911364539310b10a91d4a299e2623285f8b13442555d0a12147d0750872548f87d12968c538a90753644d8852aa1b29594b45c9d)))
(br 147
(br 108
(k 8 24 0x2b44988714512312626cc51f424cb10932564e82b4932ec298330a30fa5b8464ae9825282dca52840de9f9492724a4750ad5542e43e8bb35428c4d85691a3083287514a4bc9702c54f25e28a9bb32504d993d24606f0a91724094153c9785c96218a569111222341b4a50872dc58c5159933d711690a7b32a1a3e082508a093d24653c610cc94553c508d52ba684ab98532e63448c378b906f5ad6f0b92c453cb715d60c8fafe1aa28a919795242a6628614e4a594e15a53c978a90ee1bc3288109106b294b70932ec3049d0d494e6288ca3e52cd1)
(k 7 27 0x50c9b8610ea275571532c65d4cc98f2da4dd2916e29e5089bad213c48d352962aeb592b0ab8a7a86b796b296ae8a28a10da5a44895318226c5b8972561dc499112c4284bb0cf17cbf845a7e4bc5aca792b4f428a408b913a4fcab84fca90a095a50cda833cc56446a84a93aa28504cf34e4d43b982a983ea5628a9ca3e2ba29ca58ae85154f4f4a5955252568aea8223453d390a52a44f4d516947d4915705294e8f92f11f304d1))
(k 8 26 0x678498cf2b61341d8918be528670d61c4214770fe22e4185b92e09b9021fc2e4b12a6274919ad2964c48c94a2a4a701b916204c704097105224c43965152539952ba1dc418cf18e1d42e4b11825a5450c22623046f0cf2fa5a43886f1421943a88d18e1724286117647829d5306b0fe29c8f96d23c2f8a98e64a4e0825d2f6ac0d5450c26543b85b94624c2948f9822ecd112311e1d48c9361372a64082f91a11a5287313a172328469820e223c4289327e5d8438a52a4604234d16a448c4648b64c29c9b91945c23c23c4694e274948fe06f4644908d0f41fc5289128c28a5384091619422c71119124d4993262304690a912626c8b8ea0c64fc479812626398a0538610e62a4c553c8f8510f61fc29cbb0c54fc3148d1a227e6089713f2de6384094210aba8b716233d41))))))
(br 92
(br 138
(br 147
(k 7 22 0x5842beb58de33c5892916154c4a52f29c9f84e89796a5a48b15347c33ca9a1e16a47ca4b4e18e238430a4a6a354a69872fa5bc9791f162564878cf1f42d4991631634446c867ad22d49f92b1cc1bc878a317647cd38ee0b122c20c3b8e63644a96b2dc0eea494310f36487)
(br 152
(k 7 19 0x568b5a222ba5441f5631934aca399559424c9909795f2d221c64aba51c5f93f5ec4bc458b10d23245dd1111c57549057ca750ca894910e2dc959473262c65f82f8bf1369fa2e2a657c479671b26442397f25645c468ee2c645cb5862a223985a4958622ee45c6a95911a5256518111c979c736615f54c9b0e667c5cd4727e8f8292a3ad62a251d6323e8784fc9d2c64f539)
(k 8 22 0x10e4991f2ee1957329658422c949815340d20d2328930b510e2dc991021262d453a9a12694a421029c890a92214a50b9a5287829c3c83c9024a42d499484d503496a4a5511510d5534949352723645108f89aa42ae93f13f4a46289f90f5ac1cd8715f5dc5dd4b44416eb292f0de15a3a97d2721344e93d21e2e694982102b484a4a721a4fc959390ca274b108b90f28e9485451f032a3eb48c905b1a429c9317943c6385683d3652f15316945d3d11732652c51565292694195791924fd2b11f2e62a2869810655944ad111175245f53d21e3e82c4648552749ea722be4fca594521e5a56b0324ad1aa1849faa22646289510a21ce39b90ca52c325652925843ea6aac88d)))
(br 134
(k 7 29 0x8f53d1f1aa574908b526e5945391125e0544ad05d275412925e497a42294b78852725642887511f2c447d4f2d24f5452d60604b995737e1dd4f1a45049523e5d50f10a2826a9530a9a9e3a829e2d4d38670ae08c2f88311e4989d2ea54d0f4dcb28b116e2fc6792f14e949432564d4a5917)
(k 8 29 0x54c47d272864dc918a703daba0d24bc3d8aea822c449cc70a62d54508736455ca70d94dc4f52317929a88826e53a4e21ea885a9912861b49ea8a14e278a6a9210a9785097e61c4781b54d5cc28aab8a11733653f09ea4e9184c8b547cd513d0f248c8f95d28260a524ac46867891a529a84a4b517e364a3894a7a564608b113a33c6395a26aa596522e11f1763e93f0de3244c8498e64a44d855aa666c4693d10e05048f514d90cea824a4930d92345aca2a7a28a9f8568d207d0aaa293d14a26c268792fc2fc4d92f2624f45385f27e1853509315b1f45155d15b5dcbd93f1b2141514bb94722e4fd4d11a28a9e9830ee28a959431415cd1f094a7a5f43988f2d23243c88d152534a0a9206f29c9791f21e9384f4a7284d51290b294e8fada252638cf13a9084f42e8aea4e45cb29350690ea6c98a15d515212629c8b7)))
(br 147
(br 82
(k 8 23 0x6c8275592d6324364aea9a2aa94a2a4dc23e23e40a2a8c846a9248c0ba6c93d08e1cc918891363148c91f21e6a8574539b25249493d2d648c48939242bc8564c50a198a5451f29211c9c8b731a43c5187d53c0be1b29092929e4dc6491913d47c9c94e5a8a293d29a2a48a8970b6324314931160a753cbb16e1825a86ca7e27e908cf1152349190e15d314a9aae14929c8fa6a0b54a4428c0a3226c3a9571b22c45d90f1923044688119e25c569421534a4d1)
(br 72
(k 7 25 0x1113149b9712562a29f96d1922a29a8d129e232ae94927229a9892f12d4f4584a2a3e25a4a8628a727447c13ac48629621dc12a5b95a26c47ca713f2ba3146f16b33c14eb185f28a2649f8cf29a564419930de978a79a29680b12d52d53ca29871a25bc4e97148c13229d892ce55c8f8cf4d40a747c8798aa9a5213229c9713523e4689e856a3e9089e81354b4a753c4d94529250c44828a5393553d232a60d68793f0a725cc3a5247cd5)
(br 99
(k 1 0 0x0)
(br 91
(k 5 13 0x4444e95908633c548d1176364a081423496a29c6899b2ee2045489911a96877)
(br 75
(k 4 11 0x1824445088b0a72c4548d9126264688bb)
(br 59
(k 6 23 0x4390a29e4e83ca2a234888a9abe2be9a98a0a4a52a7a5a1713152314f1f427443a72484254bb112538539a21cc3550f1422c4454c1)
(br 93
(k 5 19 0x3642748782327a1b25393512d48c2547b1322252912652443c47152484315111432d68a8cf)
(br 86
(k 6 12 0x24c314cf08b35425a62902292454c112d2a68c894915364324851420b529c468c9444232968d5116454b1067929454324d514230521)
(br 88
(k 5 18 0x8a8c91124c4408cf27228cab88d29c29cc50a74444e92b1154b45093f)
(k 8 26 0x1aa3248894527a3643257126220429c464d90d24a43652d0a924c0fa6cac643c54d572220812a464ae214e5189496a322bf98a48cb393f2560c9a5254c679451322048894e4f446a9214e2d5350930d220c4489d11628c8887b11a2046ca4212913a12d26a54d4f222538650ae2a68788a94126a4a4891192e248c95afe1b29088789a94e22c9b97f242ab82b9a25a84e8650ea2346a92a20467814ea895333c6c8950ea1a25a9670a711a2d43889522c878a292924c4dd7f10f4f49a85a88d17c22a4a41bc5d5bcd509b19420410a949aa28c4e88d2a6a798a0549064d8951aa9f8b192d2464aca987d11a0a735515222254408cf524870354678473148f88d25e5241d85f19252c9587d24c7309494647c9e9591292748c8439922543e8750e62045498206c82f90f06907a2aa525a8991293445388111a438730d51f421ca92be5649791f19233ca1))))))))))
(br 152
(br 154
(k 5 23 0x6dc33aa6554a69172ceae88725648ca196b09b23eab9372964a4a491127e344a094f)
(k 8 27 0x3244b45693a6a88d292444878610f236423e968611b223cc518228a4a860a7e1b294833c9d292354378ab1174fcae9290c554cc988f0994ac314498ab27e25cce8c94bc2a46a97e1925f4ac9912326549694733e23c9fa3e1293250f45414e1c4648bf95a8ca9e18a22a64a7202ed455752115d5349e92b0bf51ca59572b25249191727e4a454c2a62c4652925b45391715d2926a88f27a234399b26944e8c904bd733565fc3eac64ac5193d16345c930b2aa62dc27aaf91729268ce39b30e667d7b27e8f89f92f22eaa85cc4399f2525acb19435749e8979b28c8978b19b2a5a2a08d1166a8a2947454299392f62dc9f94927a47c91a1e1aa4f54f1a2528534ae8204c545d2d12d25445cc915d2749788d27228a5284aa5254c644d511128ea589492d4fc29a2ca5395d2a629a648a3a7a15a8b85d24631cd516e304448cf4841374b4c534491))
(k 8 32 0x2442d50d04e87906b0be29c3e96a0a224640879364d516316c2fc398ab1125249190e21aa982e8591761d43e8791121b2568655940b52ca6a9492325388311243c5f92b15d47c2ed291a43548f15228d2119e2326284f5292144a5391652dc2ba8698223e4e49b92f24625c959792c447cbc937146214aea7e08f4848c8b50cf24c9e93912f564575610d93543d85f96b2c44849494e13d36494932126a88264538f24e487890a520a2a885a9622e2aa8aeab22a28c8d215a50d4912f18251c2d87927243c429551624649592920457cae85aa7a2ba8c90f33e56c43d3f2724ac5cd8747d1510d27209d43c5b8b54a4a594326e4fc6792f53c48453449a5268817e2dc61cb5484b39612b25c4a696f15b5444899f0a9a42564b8a864351f2964ac9492326e16c33c850a729a4349b8b55cca486795321c24d390bf19eab93f1a253d35))))))
(br 135
(br 95
(br 142
(br 104
(k 7 19 0x1391824b44f87906d23e15c3b96f18248c47d3926614a279172742a69989f12220c3d8a111a548305372ae1a42a89d09c93e4395d0a223c23e339330d621c4dd3b2943f86093645c3c8b131413e4e82f90211c2053127e4443686286d0fa2e9250872a45050d0fe1443d8b111e284bb)
(br 62
(k 8 29 0x2443c84995a2dc06a588c52742c85d0e26787514253c408638f638433c5097210a26c4785b93a5482288113aba815ac88791525c4289812c2a28a110a3846d07328253c5c94922e11c3f8770ce31c579250ea1e4678870c70c54dc9f1422f8495452b628aa4a4619e28a58a1a15327c4e84796e1fc4d88715e24c248268da2e2388beb025d48c84390a45c288a12945f48c89ba4a9e8528c5234664628315375c45b84e9522ea5293d09b4649883b8a55242c5810bb126568a08a093a8689ea2e18a469821412324cd451721c4b093133253457479122284919aa27a4c44ea4214a4fcb992d242524a98bb93334e61cb19210ada7e9d97f2e654c70aba2ba6a8b0a4627e8b92f1334f515)
(k 8 31 0xae95224c9d15d444c09752525c4a48438a5214338888ee4f458a4a10e628c721a354569771224b46092127245429413ab99772ca4bcb593f119315392421e49986d09313a1b49693f13c3d82e694a9e5643f94925e4fca0919266608948a51aa398999520af4fd1510a06d274428a913f45424c8a8af1369988aa7a22a2e13e29421c9d06b1066387b1492628a821d4f24a9185c84e94a27c4cd1524a9488b84e95e3f8998ce060a9e998ee25ab784e91b4bc56c9e90d0ce5bc9489f106524d3a760b9274548a113e294398832925cc9296e11e2345689d93aa088bb162661222949296e8f85bc4198213e548ad2824445c93b4dc1425c8c527619c3592129217c3d88313e0874cca532e10e3989b22a434c58ad23e67826e3da6656c9796f27e62cb984b2761cc3f84718a294bb14c07f5cc6a8c51625acb19752424b43995d45c535292f24dc918a932e5bc5d8cf23e56d57)))
(br 112
(k 6 22 0x28a07b24c574b10ca14221c3a9393269685f31628a6096a26454894ade5842b69495a28ea98949022a63e88d17723c5c889)
(br 92
(br 136
(k 5 15 0x13a09313a2b8991670b518e2dcb3a66a992909d2c48b8a28b549426446a6211e2347b454ab937)
(br 134
(k 6 16 0x9d2954f11a29e9982754f47c17461046a9a3a85297622e408908a52466a853c6d2725883e99e29a2d42993d282a284cd4d1aa8a8a28a696a0ea8a85893a0b145d552d20fa678810d550559)
(k 8 34 0xa8a4a4ec488a12c245c408194b484528a214bc9a70e6644a88b50b145c94858a4a252a68c145450ab215a5344388f1222a46087916a2147d0ba24a24a9e917122304b08a91025257d1491a4565710438f6a7858d1529a23c4989d0672c41b849a2e4ec5b8a487b21c5094a0b12948fa6e0a515b2b49d93729e6049309d2bc3494d23e5c4548914c44549d9491152c53915328a9082d54d0a62644291a55c00a92615e2b96a5a441a8e23c468750932c419c4ec9311a1ac1b8832644548704ec7d574918ee16a9b8df987162b18a8a7227aaa8a6ad603ea765355d4c416a8a91f4cc2424c89895924c46a4a29a51424cb555c265171251252d447c5889154498a9e126509aa2762845688129226c24c9da42274988a918233d41)))
(br 152
(k 8 27 0x1621fc4a42749baba4e415e9296114d514a929255c9d94a1dc45d110d219e4ec8723219e4552114714a4ec949112ae2649b11f3041a40a9274af0fa23c3b9494548d1170c72c52d09328eb58589330be9e822a1d8a52bca69370e61f4548c113a27c5896b29e484888832b45748c9221712ca28a9489124c9e8a923224a51c8a94f47c51c6718e292ab8870c74ec16248a5a1323b88a9252764f43488d15a27cab8991761cd11099a2246c9b8711325248a925184c5093036892a2a59c9493d1262396515a4c8bda6622a8b88d0368ad0995dd150fa5ac455172ae5294f11528e62c4994f14a56cab89f0572ec454c712d21c918892521f44193a15e21c2bc9d9452b28a8775fc21c5f0469252753712122e27c44a7207d117265212fe1ccb6939266242b59226a84b4b8a8a31c8d93d0c5274948c117613a6a9375044dc9293d2fe484b694925a1528888d0ee2ecd1)
(br 136
(k 5 21 0x27631d1510611aa48671423442a4c50c55b4b991f0351dc568b722e55c488b9a5a15a8c937)
(br 157
(k 8 31 0x4642d44cca69192ca2a4608ad962bb9552b271cd39290a99212bd873228a8578be232a78b6a3e20c15d5b4b9a2a46c3b96125222a9e92d0c3ab68c9792d625aa793351c18e21caf5243549104f4b129a5a89f152214bf94f2926284546791f5b4a4a1a14551cc390d3444355716e4dc48ca79752b64bc8f8c112f23e56cba91b4dcb4839a422529c91514529a454a485a9372ca304a4a7aa38455952e656cc385b2725b829a9b93d434b689ba5e19116a90ab633cb485aa9216a9485ba7e21a9c89ba9e27e5251b574534868cf27a5a4a28912422046089ea2a16a5ba3216d292ae97f2a44dc5b95a1374849c90d2aa46c94ad609d2648a98a29e47c27e4395356c24cc511565ca3a6610e4dc9c959242524a39a2528524c51aa43541)
(br 87
(k 8 27 0xa393a28e3e9810be5887710e4849c8908f212634a4a1a3495411392660e6a993d0a512647d2911f1aaa085f56c1f4812ae1aa1aa454995b44885a8b490a968289410852c44e83b1151dc9684c91e14c4885f2ec24a5a8a5434264498b50fa294868c72b42d48d95727e4b4978775243265a84094a14a354b109d0e2205390a68a545c7b17713a244ab90d1625d8b98a0a4a2884e95a10e274c7094a2e2f8a6a3e11a3ba9e24a09ea4aa395710e2648d8ad0d25a88d22e16a3089d0e24482ca2c44da8e1eca4957514438c70ae4e49685293a1844687122e504a9)
(k 7 22 0x22a3396a4cc1b8932aa5fc354870875242d55715a2722c49796d29a24d0d15d2d24f49f95b14746537033a1a5245d93915a274299192423488c90d5ac2323e8872d64a4c512323e16a94a9e0259aa2695710a28e9b9321152d49c93313216c9b9292dc4dc4392934429ec48b711f6cc26d3d11e58c8689d2da24c5248724210e6a88fa6e46525))))))))
(br 143
(br 103
(br 146
(k 6 22 0x15f04d83717652aa64c49198b11a5cc4e877052a8e9495b0ae1523146717304594a358a12dc192a289b27e51c5b8a12b64c45c95e13a30a93a3a46c2948e8a297265d0d1590bb47462ca515b314e392d15249d37)
(br 82
(k 7 17 0xae84f8a6aa6594b3a2a3e85d82e09c364b70d622a1ac992424a410a3645489d18226c7d1222bd1d05c9764ccab97314620c4ecb709e2644f84198a2244d9160ae89f17646c471f451899272484b392915d22cab8418ce2bd87)
(br 160
(k 7 25 0x8e86148e8a291d2548caee484b28a2a5244426c949922becb8ee15a177152585454753707d172338564b959c23a588d92ca1cc2bcad2721065c91115228cb728e2641f42751d23412a0ee5c8589368e896a8a2649c881222464a496728e484b2aea23a2e53d0ad25a98823a3995f28e484b39bd27a4cc409372b4448b949c0e68e91b09b274448812322644585c8a92c48884da7a2522c52d05728cc511d09b172869472ca49c6b)
(br 174
(k 8 26 0x4c426c5885883b972444b092d0ce0be9395e13624e9985325a4a84c9922a637888a624fc0ee9d9335ec54cb714559c26c8b14508e2342b98727e4ed7308b13641a2a2442c45c8a92724b498965079244c50a314526496a520be1221c44e8a92ae6282c45720c26cb90b14544ecbb14514c15caf0a125413824cc519c162284bb2724a4418d911a31454c454629165c89489d26c4ecaf08d4cc2bc531dc18a4d88b1761dc6f0b90ca20c518418af12a5695b0a63645496e8e8a28b92422044a9291531721cd1537a6449c93d2363584d89695a4cc254ab95f07d2664b49baee0faa28474b12141f4811dcb388e8652ca2bc4095b1461acb711d14c4b46f0c91392bc8d0b94a50d)
(k 7 21 0x9b09313326c8128e8a85893f31490857a1a28a8e83ba364dc948314888b123a23a5d89927e998a116e5c85692d1cc4448e99727e2ec399292424882bed189b2a646c8693f2b6999292141363153322c474a688ea621cc8d8bb91d0c659d0d1524b49091a17716e2ce1d88eb4616e968a94cc6288b32e4fc4cd372ae51c54d2725256c9d0b91ac45483)))))
(br 91
(br 134
(k 7 24 0x99976358650de1d456a3a234158890d21829c91504494a39823c8a93a5c82ecad0a69d84e92215a578488bb15e12a2e4c10532b28a8891dc14a29a48849272304b12f214c2a8790ea2248316929a45496921112928224a53442842997d11a4a4a78bb15a504b5)
(br 68
(k 5 16 0x134a9294688929b22845a91924e2543b91128238456891)
(k 8 32 0x2225484a9725bc4586b2b22043e91e1a49e8a09621d44187f1850fa6c8d11b4b29394742ec5888e85c92520c494d11022bc4f8992661a25341cd3715a4a43f8992a22844755923cd901c4a923c9d2940691b213a2e88d0ea368674749c8ee2e6908b509d3842b43788111d1f49288d24e5943a88316a3852d03648f1c2928950ee2e45d8a20a51021dc14a4e8ab2e42545547449c3707d4ec708384955144186523214a689213040952b42695e0d65282548f2a423c3b0ab1c407f2944aaba4188e9192fa5e4559112c249cd908eaba57ca494528e4ec6c8b109d25441a6215e9283b9820d91f44c8b12b26944eca9afa534c89252464e406e359272760d63ba665c8b51c28a89f84c4bf9b219c969950ae1bc309451760d4218771c214a588528ea272b283b0e11f51d11a28a8885685348c49c5104e94222cb49190f22343386f27e5242b8ab1726084196a48491)))
(br 87
(br 93
(k 7 23 0x12a3b8fa184ab8a98be0951dc4889f1260fa22aa98be46cd508f4342e42f8de0b115a214a986d1921bc4890d1dd3304895a24c4f86e56c4848a932284236298a3ae6194928b10fe2a44289313e2645095b1ec5e464a7e15a4484f95304d03eae65c88aa8e1c4508ad1ec9d94104646c1dd331151bc2844787613e21856aae08aa4a3b9122649f95b27414ca5)
(br 82
(k 4 11 0x5aa4e2f89511e1fc4e91d06e28aa3957)
(k 8 30 0x434454455271533641b8ab23622aa3858a1a4a4318588930b21343e91b0b94340b87129e3d83e88d10a134318791224642f90d15c2225c88d27649d3d147284b50955a41369395a0b149d2d1154c42c51d09b172ab88a8a6126478435151dc0fa0ab23c17c9511a6c88516a26423c9e86f1322d5150d955cb914216a568454b924c59d5b0a66a82ae588ae23d3f12704283b8fa564549471ec4c82b9265c83b92a1721a84da7e162ad82344c9722189f8371aa2a498aae4e813a1c54724a4d90d29e17c7f0a3a8a4a4a79112ae22a9390d22416a2341e48f102184a793b08611c28a8e047a2a444948910b22049d0f20d42a85f1360ac308ee0d51dc6d09d936938478fa1724a46a9620fe508268309265686a88a96a1853f08d15b242134888b52749487d2240ee22515172204478d52524644552d14222a5685c9624285caae07a1dc53c9d1264a42d49689d564ab93b434c9)))
(br 112
(k 5 21 0x13f4b5370c11dc4a88f27c4586f13617c339672ae1fca38891922945c925)
(br 63
(k 6 17 0x2441dc3b0a620c3683e9761366098a1368684ca2a4944781f49f1062244e8a11462acd514a14a11c2ba8e14a648b5)
(br 71
(k 8 27 0x13a3548a8850bb3641f86f1368e9471372347d04e19c1f4a9132224b380a9474574ad2424344ecd14dc1d51104f47d25a8e9aa48c3154f12959c53d471324fcbb13622433922126518a10549365586289513a2ec9b8d521a284c90494689532520fa5fd314dc1f4a313226c9184993151c574344998992a6694a913a4549ca7653cc50912aca504d98a47407d4749188922a6295a1dc3d8ae0ee1ec6a832438a4aa38a296127aa988d12329a0eea7a621362b84c87b5040a35dcc54444446a9472729d8928309aa4ec4c86a8de9489883b9aa1d43788b24a9084c94d03d9161f44694d1aa8a8a525253ca095a08a93aa297524a2ac428a7a523544a87311a4ec454932b62950d06118a2144c4d922a23455a3a027454498d917c4fc5298b2b64c45685d0fa15a888a2a421412661b57734e868498e613a4c9254dcb9)
(k 8 30 0x53c07710a1c4499273147d0de0fa51a3a12317cd11164944c90d07d0913446286922a3645193a2342da3b9121765086895a0b11f55b13720c5485082b55d22a14cc50c524e68893b0e26eab8a929e5288a956058a3a4fca08d10da4a4928ab11228c5498a2b89282f8939a24944986f116214a098a18a5590d1322a4671951a20d5295272d434422c49c1d4988ee22c2b86714a4898a2845695908e61c4194d0a523490868a1a2c4308b522a5e4a098218a05f3145a87b31e31e534aea5a5e44b4712222249eaa657cc3849caeaa6304cd9872c2474cba2a4fc4549d8c098a294b388e9a24fccd98b25abb8a9af64c42b45aae60a2a4e4b55327e61cbda4a2ac4949d92948c59d0d0ab1452955b0514a9a921d4589732da262ae9791a21c49386d4744750d0ad98a88aae28a204448ab262434ab92d4849b)))))))
(br 138
(k 7 30 0xa5192076568a90e2092a621f458c64962a38812222a46c95e06c94a445252ee5243093b1322c44a88d08f2b45450d1472d4b90a294925e3644093124a578c51fc4ec9f56c4cd1d15b3049b0b38c52e6594a993b04948c936adb0e3243185b0e62bc8f2461ac5a8c117669d7f13f20c678c722e49c5b877)
(br 155
(br 90
(k 5 17 0x127172384558b71822a28685291229a5649393b18a4f4529251124fcb194f4a4998969b22ec27cd5)
(br 112
(k 4 13 0x2664e8752b620c478871262424fa3a3445c8a5)
(br 59
(k 8 30 0xa686a91127a29a4c4a48ad4b454cb724245c912aa49486821d4d0a9a665142a8d927a20c3492115a608c50c510a4e4510be27c129314c10a268821c9f1ec2c422d3318a6789e8cf1cc33848a1a1b2a081ac8b24c4352522e09d2620ba628855748b9712922044780d256aca3d86d15d18a4a8a0a1a2ca68867a7a48410a638b70ea0be4ecb58d92623446294f2ecc107b133305271f41b4989aa8e82744752533c2889526221419e8695a17660856b02182938470ad1cc13a6398a24a4c8999460b99268e8c528e54c588a34e41b28e8852aa4954f15613217324c7b2424ec3646d10a4784c49d0cf4349c96e25249412a4cccf11e5244295528a2051d09114433c5f15d15a4e53109d3044cab20be3644286d19c365170992526a97228a0873543593314224c5691108731d2724243489)
(br 71
(k 8 32 0xab0184314570c5444912829887527e11cbb11a09f2b4732de4e417c8512a11a4382b491274214a30811aa62c88879116222488732823d8a104f92f4743a9472de1ecc7029e6c8911422ac908931166a8852aa5144ccc52ca8e89888713a2988d0e61f4a9096aca4a49093218a17c1766c87b0d228c559aa285250348c509118a274909494b49c8a909f364262628a22345096f474244a310a1b2929693441ed0d07d11d13a4444c965244b71922422525586c82f9563149ca3a2e631d250a9254a28b7146264365110c5242a482f90a284234475592de2649d0b99762643093911a3543a8f628a13a3da1a092ae646c9993a2a44c9551aa2542f8c5139144932e4053d25474b08ad276234b71165bc408911aa264d90731b26281c42e41949d4c49e86d28aae96f1564e45692124c15b0e49783e8b71cca38ad13a6c9a223a34549090926648474458d5364a10932142750d2940a9294c524a43489)
(k 8 30 0x2a41b25684399e4943596f0512a433ca12522548ba3a19e5b83145688b1464bca493b28a4e49f1821462747d09f10eb7899068a3a534568252a2224a39452724a4364adade304b71af24a4f46055b2e646c328c110e13ca3951272464449452762755906c8e651d171472a427c852941843046790a4b44489d4342b633c8b857474888a90594ad22e364b74b42f86b1120ae6289d10a0dc4c9221b26a822e6c96b2dc98867a5248446941127494549111322142785f1aa27462972023a7621cb90a22243d85c8be284368139822441b9171522c42b9260b92a66c9452e63042b8611124b49d8ce09f3143585ac6b22c4a92921a51c508568910a6678a90cf18a5c88b89f2dc2e47507d1224984f95926224c509272aa254489b218a232a095d21c4b44f43090e27c5482795a18a4888b2744fcb985f0e62a4989194942e49904fd1d364b29471264e43d86912a284d5091224c7)))))
(br 91
(k 8 36 0x15b5753b53c39a621fc509193566744687521a4842bd451821acc798122255cb293d1b28e94924605ca3a5243986c8fa10c3f8c10d61526886895a284a8945246464a391724e254588bb53ca50a204e8611761d46d2461ac3e83527e10ca495a434938b14b405d13227d4f0d21d43e8570fe5043095128a1e4908368528bb5cc228990c26744f9412ca4e8a6a8e4449691e234919270862c525054cd9282264d28611622ec8892712a1dd2515a4485890613a5a8cf)
(br 99
(k 8 39 0x1b224c47414d1ec499b2234a284c47b4ccd52721269695e2045149110a0438c224cd523a4a89986c8931eca988d06622c2386f09e1dc4289f1c4a488e86d14115a474b793a5244f8854f42a44e88d15a9d84e8ad434244568d615e5084e94623a12686972119354989510d21e4b9929272244388929324eca48851922845188d28a2e44a90d1444747508e95224a3698a1934c45ca4609f4744683d95e324928a30ea2e44390d17c494949123848f15630458a9e2d493883)
(br 65
(k 6 23 0xae2521144e98a4844caae08ea386294a1828683090d2e421cd106e4d82e42b91d1522c49b4945a88f0cead9170ee2ce938d5)
(br 139
(k 6 23 0x3848c9212364bc5696a15cc18531125a49393128e1dc5c8a685730646c979272ce5a4989470ee928d92663545291d)
(br 171
(k 7 28 0x2d52910d04aa763393165c65c8115608e918579b20dc4e8b926c4384d85e2ec32e5045733ca284ec918cf26dc708898a24cc296f38e62c3392359c1414744a8a51322d423936bf867a8ead9270ee0528b521a4f9271272de294ad9264d8b905e10cc18bb53c358d5)
(br 51
(k 6 26 0x6d14a484968871922b6548b3a222144492323c608b112a2d49b05155b1121f44a97728e46d672d223c529211521fc6c92d2764c44395e49c11eada3a35467877)
(br 77
(k 8 30 0x7d1522b48f25e4643587b0fe4841d8314b91b229e54919222484bb92d276438951820452942a4a289794a595471474ec2a46f1422628886cb2e234bb892a321524a8a3a422b42b498a5a152558238fe10e608294b399e86ab615253c9f0b3ad693827c868a91262045c8c511ca796228a21cb502e6c3a4a5242e4a518230e468c382e292b286cb6e0fe5585c8e269c9991921c2f86792a4c48693d04f451949314464cf15b5fcb484b24e4fc873161fc33d0d2e62824cc3e8d113e12c2fa9ebb99715a2c51d12d19249c6791d1562e44785f02e1ec4689d21a57828a444c51421f49985f1a259c6489895a2ac3f8c10de2ce4f896a1a2d44c45c95e2c55b24e2b89892513e1825690d15e18a2ee4fa3a21a43892a4633c77)
(br 103
(k 1 0 0x0)
(br 67
(k 8 35 0x14a92806113f2a25d95e6c8a394a28cb289d4943653d2766a88111a28468828498aba64851c9eab62245286f1a23149894d2769c8a9941276428274a546c295492461b25349c8c50be214a28c94643643553d2447086c86c9723149193b0a55251d0d517259c274a50d64f468a1aa78133122204d509e5b4a0af6594519531421d43e8850a9274468d130a52491a9e9684745789307d1221acbb10a2744690d05121a68862a46246648e153c448868c529448d670bb06d3148696d2924fc9185f4b44c911242bb91e49c608b5)
(k 8 25 0x4e96a474b3818a1521b40a25c9b2a39bb0b9244bba620bb2e5230d52744cc36a3a14d4745149d25259c4692505dae64cc8e953354918951ec14c4f54d2523450d0af06a95e2452930e5dc2ed1d0bb5a4968b3a32c58e153c2b91e15e3848927e3040c918a3643c8b11822387b0fe14c558bb02e2d4c592151ca50b517c21a4b5771aa48cbf98b2921c49288518a2544c9631561444487327e2a42f8a51ac0d51924a4568851311929692353c318a30a513c2ec7f16214a628c10ae2d49086b11d5b))))))))))))))
(br 134
(br 142
(br 144
(k 7 24 0xad56c142ad9aa20c9d8c11161f448c294294b928a14a9188f29c5147d2b628c55825d332dc25c2753d31c1f4c12520fa4f86a83a9722ac6117f22c2b494a5e9b86a9365cc1374cc53942444b59411825249d9732ea514c193d24655d43065133294aa9451aa2dc3f89999e95824c2fd772469b897aae5145595b15a2ecd1)
(br 153
(br 96
(k 7 21 0x26e428b116e2442f94b27228ac089b26a1fc7722e0872843d8aa94502fa2eb288524c5887f1362dc67821ccf1622ec4d87f18e5fc4987d53c3797e1722aeb687129e9784d92b2966045088d18114c3788112e5bc978a50b60ee8b92a12ead85f8a50a63443789b1161425b8d62ba604a29970ce31c5ba7614a09e94a2ac378d12dcbb07f2fc4653b0b11761e8ab90a2ae4d86126a45d1f)
(k 8 29 0x9b84882de22cbb48c6789b89e5695529619e3da8a222b184e94d2bc6389188fac2a783e92e14b2752f04894e4dc458c70c233c3a8855a42543eaae11f2c49b10e1692145b85b93710a25c910e255c2fd292942224e92327614e8f8ad16e688aa9410774dc538d112221ca10b745c5848d13707913711f504ad93a554a7a8a28a1424a88127a1443aad22b6a584291a10aab89ba522ba2c4918794bc2c4a509d244176a28615d48b9723540a6a6e8f9532962dcab88b91f50c8d94a31c26ebb92e26e58c4389718ead82ae8f94a25c63a5e23e2c46894b2361dc638b726ea785c4c893d36a61ca19372e4b091933c2329791f4ed39))
(k 6 15 0x5caba2c43e93a16953d3d0cf26e9c84455d0de5a49cae61375744f9393042ba3ea562eeb589e94f15e5e49c8d55045a525139344156214c11465d43a8ad15e29c274b91652c517)))
(br 139
(k 7 33 0x1770a596f14e5249794f27217e3d93724647c389352fa29424d691152045a8a12ae5c488972505590a7246454ab89d23e2ac454bd92b2be50cab8772bc2c49b091a9e345512962dd3d04e53d18ea79220c25444e9652fa5a45a8a12e24449a9412ae2449b94f5b44f48925a3044b933)
(br 92
(br 143
(br 162
(k 7 17 0xb12ce2ce3c88a96e3e9392d216e5bc8b067a669b89b892a829089091b22a5a44095e282484369151022c45d8af2de2444a86732430e9994d22a4846f0a50bb2224e9150da48c1d4850c92044e56929e4d44d4910ad2c4162528a2538454a72ce2949091b1825a84f4c90af5cc484c126e56c5893524653d57)
(k 8 29 0x1694cca893a22a192368998a091a4e8a193d2fa5c4889492524d4a09332b4a715965c2724e96e1922369c8f22e62b9210654c38afa924f4a716e4d51533e2be99865d154945d94d29e0a54843b9232745244848894e5349495104e5645b93529e46cd899f32e67891933252444cface11c5445708524aa085c46493515e9997d11517e908a325611c2b94d4e45dc8dae69d89091b19f5dca69232d29b8a79230ae4dc9d9220529412722babe9354ec3596916f48c9b8a0b3e46c1b94e11530248c9c92919253971122444a0ab226e1c49097328215c471152bc3d96a19e1354cca6a9eab8a78b708e0dc908b51764a42d48a97e2949b98212157c1bb4ec5f92f11b4d4cbabe2544788115f2bc485331735b5151671ec488afa9a0d62fd23133242a08c1052ab2484cf0c112a4ccb996e14ab489ca6e55c67))
(br 151
(k 8 29 0x236578679391222d4948b10e622c3d94d15e24cc753c33d970919628a88a88a99e2c4ad16916a27448965142524a09392462b8678d60b133c830b10ad0812944694e284234c71692745a89192219ea097e14d27648cbba664e4ac94156c18e8a8a55cc11a6398228a12623cc71024e4488a128253d2b13b13346c958c12b6ab8564af2ca48c958b51594a4b9935122284b885aa9e504a4a862b6064abe2953b2465a4aaa2a2b6999732524acaba420bf2826788da4667cb196f24a23653867a52534a595b2722ad37)
(k 8 33 0xbb0bf4f4ab8ab9672deb292148cae85d98228aaf9af08f5dc27a3661c046a82485252a64f44a8648fa14e88a3652424a22253a3654c4aa8a2423093514126a6088313628a282a79231624449e8831364ec9aa5613a504889355bc3046f11659ccf0a752ca694305f56c26e54c9e86f46c928d528659c9a94d2b655d390bb4a4515631232dc48ca08528c712918e6782d43aa523245296f0de4e8518a72c426e3b8438a70de56c852ec19e948c710a4993509d2ee9d85a89e2525794b14d0814a4a58aeabe3549d9354e54f05f8c748d11092a9e28a9c89b9624d4a091124248cb709185452907748c8d99ea7aae29e4a4a091150c15553cd1a5254c9e94b2be34aa89431b34ac305351aa29eab97709b58cad9691222d44ad452824448dace99915)))
(br 67
(k 5 18 0x9b304469232561ac3d89f11e2454f0a7a765f89d88d2d468850a4235463915)
(br 87
(br 143
(br 150
(k 5 14 0x952f20508ee5893a679350b61c4908d5192454488b5)
(br 171
(k 5 19 0xb553cbf96d3225cc4a95d14261cbe824abe64c4d94d16e56c90939)
(br 180
(k 6 19 0x4e87f2a21b43249129c928655144a93510a1924688a87f29453c454c92d42ecb708a9924d4a099730e53488ab222a33921)
(k 8 30 0xee524aca725445685a8c92de2ec0cf57c2586317652a3650432452a7216abe86793650c2ed7529c23661c2fd391360aca70c214a8c84999e1cccba420e64e44e8b52dc2ecae9531022c44a8d50e665cc996f2fa564ba891272294b38775342dd7306d16a4844f89504e87f272224bc93d0fa2fca714a2d4ac96f2e265cb3abe4d4574b112111c57c308812925751b0b515c2d52515d2dc24aaf87d17e2d4ae8a532e2b49a94d0e24f4a48774cc1dd734542142be5451119e9982b0e62ec062604b115a8a8a6922040ac22fc3793527aafa7215d30258a4a0b12540cf324429350aa2fc5a8950be4e458a665387b24aa0833c57c4e94d13c69d191434e4488bb29d2103ba2ab98588588be484b7514376236d19873264ec5198b1364953931250ca49652ea514a9892ab62dc3b93530a1ec948d0a9a15f29ca99755f446d512e65054f))))
(k 8 26 0x14f28a2fca591b091294ad84daae0ee9689711e28625e25e64a9e1e4488b529a4a4c394b2ce0da2b4489391022724ec8912f514888929620814bc854cc5dc2749a8a10fe244bf8b54bcb394329aac951092a9a5f82242d4852c4678c911a5a4324ad2c24d51509d25c10a4097615a5744555910a2ec4a8a112252c9c91b2d26a82364f48a8a6276678ad1020c65f84f2965fc0ec930532ec4b81628aa8aa18ae9692ee59c4b8ad2b2ada5e23ca894a09492f53cb399e5fcc594317e25ca691155ca70354929a714a46cbd95d25a52cab8cf28a539874ec15d454a0a76a18aba525cc4ba4228a53496864a362725749791133c33d5917345490856d151461cc29c908b50eccb96712219e2b68a911122ae97528a55c24d432a24e423d2d0a746cc58774ec2c45f31c2ee999592a24f49495b1224b46a8a512e2fc9091516a55c31c909512824b43ba76958b7))
(br 99
(k 1 0 0x0)
(br 150
(k 4 11 0x24a29c5f98b14619cb992b16a09e56915)
(br 57
(k 7 22 0x13e15d4649196e2762368f9291625bd3713713759416e8aa9a56491aee0b747c47137276ab88a8fe15124a9b99e22a4d84ed1f4e427619c4ec7d0f65f84709f20c5584993609c4788b13733c52d250fe9789dac619e4b84ecbf53ca511515c50477)
(br 157
(br 71
(k 3 4 0x2422ec538b7)
(br 59
(k 5 12 0x2ba2ee608b114624419e58a2a27c3055710a354958d1)
(br 144
(k 6 24 0x529151870c90d115a0625f41f8a1324a50ad184a691125229aa08911764dca732e8f84f98204e9924445094129ccf14115c9192b0cf55c1a257d6509e61ca595725248cb7)
(k 8 35 0x5f82928a8cf59d1f05751b47d772964e4459330fe12515a176998b51164649b97347cb711516a284498cf56c49543020ccf236b38b397e2845687f09f2d52f0bf53c47cd10b517e534518c928656c9b15d15c22a5749c8cf47c2140925a99131e5f4ad92331219524a61d1b454a6a3e28447c3f11f5744583699e266158688aa1a2aa8428d9a3e9c88f8a8a8662ca297652ca512314a4542b88114246c678f208a96a5443e8cf47c5f822a360dca58bb2b44cc294a6a3e52c67a9e16a2949d0b109b0a5574b50b146c2c47f1231f44cc5284d2364e8a2a222eca58a13242725a8d12962b4b70c9162204d788529a06e8a93932e51848cb54dc0ce9b84ccb50452fc9a8af9922742d55b0f22665d85da6e0ac1ea3e2dc88861296534949225384bc5baba958998959372fd57))))
(k 8 27 0x99a46525652e612cac97e4d44ac9282c5654552f1774e42d867b162660a312662c92973156244428d119c8d8b515a2665f84f936266b798759c3f8344999652142d5150855a44a88911532422a3591610a568a89561922a84293a15a3c8a997603f15a5d8950d25945f87913a3245892208dae2534bda5e4d4da98b4e42eca69025384e91e8f89b8525232b2464a895b5956317723eab830e67ca72a61fca686559429ca696a3046481a51f4e448d572ce23e9a92b11e2ca4f84099ea78095305331332c4488b51a2246a7853c5b5a4595370b14e51f13e5ccab96e12f54cad96b2a24f45d97305da3eab95526e52c25e5395726e8d89ba562cab18b70b648d21))))))))))
(br 106
(k 1 0 0x0)
(br 138
(br 151
(k 1 0 0x0)
(br 163
(k 1 0 0x0)
(br 82
(k 1 0 0x0)
(br 74
(k 1 0 0x0)
(br 136
(br 112
(k 1 0 0x0)
(br 147
(br 143
(k 7 28 0x4ac2b41a429c8d2924acb91321eca18b109214e4e82f8ca5a8de99e2042e419e1ec7926d9105695e23857846cb51e48908165c2d49f04d8ad2561ac8d96a398234ad256268648ad13e3b8514a89852e2c09432a6134c515f15a5d8448b92dc8e93f)
(br 149
(k 6 15 0x9b13e2bc3b86929236415e6495a24a20ccf09f19e6284d9621068e826caf8d233cb78a32e43225c8c512e20d870831721dcb7)
(k 8 27 0x106234b796a3144f92310e28a4d96d0b55342e46785a84745aaaa5696933e0532e44395d23a2645899e4b46447d16f48c21c9f29c0625c8ca1722d53f0b089f29c6391727e628b58b4a8a54c2646293e2144687d2f228a4fcb51c94a45acca9915f4919330af45c9b50c29a5692911a15a67b660c91a44c89f18a2363eb3a2aa2865bc1025793f2de26d4537657cad32e32e1e9613666757f0204a295d172569950af2342052d1c921c8e96d0691f44297d09928a6549991731420c3149961c26d6950caf9b333ac286284fa8a25a2a6a2a86172de8a2b4e2868b89991a1acd987333a98858549246b88d785688108727448d6f13f1ac3ea861cc3d8b10b526c4f95f0c7314890b69692926b4c695d0ea5f44288d50c6384fc9b2d4a59850fa57c9687349405754325a2866395e4a4c91b22dc588c50fa524a734e11c9185d89b27c39856a3a13157c238732e477)))
(br 139
(k 6 21 0x6215e3325c85c93d5849484eafa4d48d84da7e9887310e61caa8b525a17e2ad230a18974c5730af9b32e43f906266a585649f836b0e5c96947c30e274b90fe3152b)
(br 103
(k 7 21 0x10e548b115a2c25388f8ad09988a27e61cbd93315f5dcaa8d21881b06931450c2b88e52c3985f49d11f6746292b29a4f4d6a460ee22c5acad2c44cc4d8790be2fc398872aa52c7b2e411e47c9d2da2be5687d46c1323b85694e5a42f8c88fa23e9283b8a75f42b4852d65bcaa92d296578bbac613b5cc5886513b5a4b194b25a5551d)
(br 145
(k 6 14 0x4784684cc4e9252dc5bca72e429c5c91d26d1f09b27c2e4670bf31c4b89e9430fe3646488911d3149588b30e43963)
(br 162
(k 7 30 0x990c4398ee2244d8470ae22c9295b13d2d4be9432f65bce38c503b972c3862ae61fc2bc478bb2364c45689d30e4f91d0b287d30e6442e88915e2e64e8811323497d2d25344cc5a8751561f4cd9732faa993d0b50933243a8691562b85c8632c44f8cf83c93a9882d4af1729284e90a136324c5169474a705785795aaf8b523a5b831c5c9632761ad3313656cbe8c9106524b996b23a3153f10e2baaa94b)
(k 8 27 0x276439332625c89589296f2e4c18b383d91e9997331c61d431161723e89598a27c4b8999360a9a665fa3a13a0a716e2ecad32261cbe8b10a71432ce24c5893a2ec4598732429d730e61b24cc4697b17e1ccb94ec2a45b8324af15616cad15d2e4ba99f2e64d43f856a7a1cc6e47d3225f42dd7b27e988c38b90b12bcbe93f0e68e8474a731426c670a71672bc29cb90ce15e5b8731564fd2513d0b908d046853574d499124a614b88891a426c9d29cb49591621953b0e62ec9f8b71565944f96a8f963)))))))
(k 1 0 0x0))))))
(br 74
(k 1 1 0x133)
(br 82
(k 3 3 0x23e22e92933)
(br 156
(k 4 11 0x15e4949a88728e2049b8a726223e8c897)
(br 136
(br 98
(br 147
(k 8 25 0xa0a7ea2a3e5e49491b13a4f9350914dc31c890ee4c4aa84da4a4cc5c847d310409292964cc9b8d95341795529232426c9d5144c52502a24f848a3e369335346c9492aaa191d29c1bc2625397923a1ec4493e4cc870a8b1e67cdf9ab32e1acc18a1ade5fcbc9312824cc9f96748c2bea98c727e4c52d13f12626c8ea561361364e854ad611929c4192b266488a889b5e426c514a72d220495ace1369284d8e609b2325bd450ca224bc9252a24ac9687b21c47cb08991621f48e99726e194958912e4cf13127e5bd17)
(k 8 25 0x19e45cc88b52865145385485c8a2847a7e8e99e55c1ec488bf1442f8bd97605c86e549570fe4fc9e96f0be1851f0b94ec23e2922fd37514b395f2ae5d431cb68a74b4850a90f647cd90cf54415129c9f92b2e4514cf2d2494968da28a276678ab2522e433d6f26c5a85f8c7256544389352244c42452d45d330b7ae24fcbd9872ae26e4396331656cb395116a17747cba9512ae4c4c5a761514ccc705d9372f621c9fa666c94325664ca59170e69185c829a3a24610a47ccf17e27455ca0a3a17eb388f8a6345450a70870f6479b223a968b50a926a8b88946c2369f96f16525a8e9672be364928b52a247c9f))
(br 90
(k 7 29 0xb3a8a9989f13b17253929296554a49191c221c4cc7b2560f69b81b53b31c49428a2e45d13f4d4d792b2328f86b14e6544d48926e244494871352dc2dcbb02c4a9a4a52c9b941535331494a42c44498e9384ccad87b2f62ac9494518e9287f27eb18ad893a9aac8578b91762c46c8a72ae2244853b4f42e5172ee15e16e0da9592512626e538bb49c8ba5a23e24a9d92748c27e31c999194d4224a717245ca493d2ee5651b)
(br 141
(k 6 23 0x83141096aca157484a72aa1655c4aa9732c25f45dd21276a28a0a6a9b899a622caa482e57712329c4fc7d177234ab8a0b161cc43853ade9e89d93357429c6396b292575270772bc25cd14744dd5f09145cb391f)
(br 142
(br 78
(k 8 26 0x5744fc33ca086548d2124a47c23c5c8a1176344ab95d2b650c4d8b71694ac5f8a706c86215e5489b13755c9e8a70b226e8f89e89b494cf054d654dd211451451746d0a28b11a29b9612a665c4dd2b2da17e6393b15e17e3889b09729c50c6d2629682ea8217212cb49312a65d54b1451a265c8f93b2962a4b69612b626e90890aae4c492853ad21b24889f9364b5230b909a50c928d15ec47ce14cc33c928af1624f43652b55426ea288327e10665ccf04da3e9289282ea669589f1a224a2b490955136344a707b13eba86c93348d27)
(k 8 26 0x48ca09871629b92b17e31cb794b10a26c5795d32a6149a8ae8d126a47d3f1a527e13127e0dc8f1651dc369b213f2dd9f13d654ae8a28535451454dd7747c365571422ca29d85098ac6b4854d5b4ec7089b05f19e31c5c95e27e2a447d3b2fc11e33c5fa6e22c14cc70ea384b68a715e654ab97b2ba4ec4d9854b404b2dc3da6e24c6788b13631d211a72ae9aa6615e2ec588cf55419e555451454dc1f53f2561362e5850c72bc3649ba6a5a44cc58922266308579434b42e43993723e52440af21b291850d7948527))
(k 5 15 0x4dc4dd351375144297b13e17ec889bada55449c4f97317e56c4294e1d414e514cf26c49d2312b26e8b8e1)))))
(k 6 28 0x22e23a0af4f48f99330a4d4aa8871262dc8c94d09d20d29058a7e26d4912956c2d55311e968a90b512d2524ea4226e4689a93154449d33127106a284294e24e92889))))))))))))
(br 145
(k 1 0 0x0)
(br 141
(k 1 0 0x0)
(br 85
(k 1 0 0x0)
(br 138
(k 1 0 0x0)
(br 112
(br 132
(br 110
(br 147
(k 5 20 0x25c438a48a111655c4b8cd2964ec4285197a3445a91f286434750d64e4838af)
(k 8 27 0x519821c49f1321ec30e19c5293e1bcbfa3e184bb8a90a923c3588f97a1424b8a3847c8f13625cc12ce1dc3f8a114a264bb9120b54a48f95e0a147c4b84998228ca0892a7650c4197f31e11f24d3921a4bcb190f55c15e27cbd905292514bfa3e58c4689512e244878a515251cd1023d391821ec5190f28625c93334294aa94733e1f45a88113e59c9996f14225455d112cc2e6a393d2a65fcb1892a9a554524910428ea8f89693d52c51d4528224a9994f07f182878598bd23e3085e9121ac304494a32224f4a092621e1824b94f1a23345a8b32a42645089289f2d44789114743ca094f1dc222aa90f4a50b02f52525225c54a163345994115e4e4a194f21c23c51d292a223e9785551f31e5c4b197b1364bcb519a838264b313610a44455d1f28415ca512551c478870a541c2cd0b13b43420d2912520e548a3a1e19ccf))
(br 134
(br 131
(br 148
(k 7 19 0xb31866486497a24c428598bf55433eba98534a1fcaa94f051a4e1fc9094f594928cf2ba8e8588a52aab98aa8a725e1fcc2889126474b98a5244285510934d42c2494b68a330616eb99532c6a694f182878b18a190a574278aeaaa1423647321e14a90842aa216292a5632a554528588cf14e2de574934ac50d4f0b12aa584c19532da56c6794f43d41)
(k 8 38 0x5a4678678d90d930cc2a565086c9225c4aa8244a11b2648d105393d19e95962059a7a52ca694119224c68a3aab89ea9230e2c55b09796260867a9e04dade6c9530f25a44188f1826444884d92a5b46498528a5048e96330656c688772aa21cab89329e5450f15d29619a95a4a06ca7a5a4878854bcc289328a33caaa32162474334a724a33d210a11b22921468e94e162499250bf4ac4748510e9381149e8a3254688b319e9a82c46690f24a1623f8892542448518233cb702fd2f10e5c4c695529e4649e89326a1d4539632ae494c19211921cc5999e49cbc8258932c6244b12b6528b7825d1d29a5fcb89250ba57cac94126a2149590f2c4bd))
(br 135
(k 7 27 0x8e82541125bcb694294a9a5dc4a475326142b484f2dc13e4a8770360bc218570d61625b88b28a6086091a125295610a155c16e59ca29412ae54c9da9aa88c90af2f449421cd923c304949260bf59c6c95715e4d85894625268894ab624a0a5136928870de22c5710610e4f8419625dc224224832dc278730ee1423d8c933c182678928ee5dc3392717a344518c312a2dccd)
(k 8 27 0x25a688951424acaf9250a1474b711a36433d5712630c648c11360b147446899a4a59c179592be1643384cc4996b2c250ca88489b29392924a16e538948b219d3b04b8d914d5bc4486092658429c8d49c2547b27c24492a265f86793b3343055319d1424a44a9250a7364649434d45e83444ecb749c28ca71b215b49d291662f44d8bf2bc2dd4112b23c23c15440836999312644c997911e1e4b4a3a4ac53452a524b4b707f112618578b728c5fcd1042a3a5fcc117f56c23c5791a0469824f9b215e2ce9497a11d0d9254c105b2dc5788f1352ea5943294524a294bd30a15e9595b106345710294b329c4188b1a226c6187b13e1cc3687d0912f4c912b1862c4418c10a72dccd058aae5eca28af2d24844083731a11c3389f16e12912b4948505b2265243388b1361cc4b91e5285bae211a5992d1b211a13e4b8b7304304c933d2f)))
(br 148
(br 83
(k 6 18 0x11d02fc67a3a47caa96a4bc268d941c4b95d22223c448bd84a96a16516a9e91f29a838aeace4cca18a30188973325284b92a5449996d4bc5483284a8a941c5794316e28c2ba3a928a391d4b428d27)
(br 94
(k 7 35 0xa2850ac69e8478930be4ac3591f0bf19c194592a21bc23c771071d424c3d86510a50c8729628e4ad6312f4cc194b510728c23cb710f32460a4a2821ec4948920c14723ca128621460a3a1421ed6d08f3642849289296e3045191d2cc21d0b1072c424ab1850a3a4b84d46491d2852709711f2564d4a98a543caf1114b44746485f2964cc9d91327a4bc9584196e58c9690f1072c48f90b34447c8788790a11e1945a8a1162838599822dc95)
(k 8 23 0x2fc4291326652c8594310f1cca132255413e5f92636433cb32762725344295547c51c83952073574af10716e2cc3885912a1844b8a394d52c4aca92661952f13d29a608608b312a284c91ad1524d44282849323e4ec4f8af2548985fab60fe21c41c7b27664c5794b13e167214a999310e2bc27cb75352510726a4ecaa92723e5292d10711d20e29a529351365889334447420c710fe1a45489510241c4385b94226ca312d23e8886144a8490ea2dd251252c4c11112cc0ce4293d25e4b421d1116653c5189395e85810e3693325e5148f8b304aca1ada3693d26a4cca297e20e2785f93d194a5859494535111462bcb792725a6c89a89a91d11f1424f85f952164284b715e24c418b34944951112f4b44095533cb5)))
(br 71
(br 104
(k 5 20 0x13d2dc8883a97a8f85792627aa291911f4b44185b90b4744f852a7243ca188712e28c83935)
(br 130
(k 6 18 0x5fa4a0bf494295491861524c8c90a52cc494cd30e29a8c8535195151f15325419a5b8c10c12ba9e8b325a25ca3ade2c227a2551f44c1c53928611f2cd0b)
(br 102
(k 8 28 0x1121d4549390838a72cca510a089992538872e22dc2cd470d658c9ca4a0fe1d49b15355423e9e94914a5549c92d23253c4d94762c224a389b5f42dd410a94742cca30c325c4945488512e1b43d92d14a2f4a126a12f16e55ca52721d48e88711a0ce538a392141c2a46907d44429ca390726a2040ca54a3e21cc90ee25c24a549322141f42945930441ca133c04e4a74bca508a2f4548790d2204b30da5443d86b0ee14e449352861d44389729e2dcaf0a114e4988c83b9425dc5b90743c28e9785282d9072a6154a388b14a5387717a30c5b8c147c234830a72842dc21d0715e5a43d8830dc36841ca71320c41b8970ee2f4578ea02d96e30c5789729c6b12f4d4c589314643c95)
(k 8 28 0x13664859a8e6c95b11a2a4898bf2760c94ed5714b20e8f86495e4e447c930579450ce1cc5f9668589710e1665b90f025683a929e93b2b644cbf94d2e21dc8c80a341c9b494529413644bc9716f42c29a47c4ba4a5782bcd94b45b88589b0a53650f0bf1524997a17e33a1822fc4f8870ea43c448bd2162bca516e928928ca4284f80369791f2165e86b13e6c93910a1843247f15244c5b90f1264a82fc888a547c878870bd4b4648a327227c3f86495e2144a8971392dc54ccf1b2508a68a6a8eaa8428af20e4e48594e0930e64ec4da3e53ca188518228c47caf25e2dc4b8b34740cf16e15e53897186979550a541c9c9432a243c9d94f2224b449aa647535))))
(br 64
(br 176
(k 8 22 0x4c85293b4b4a11122343354d02251f334859a21a25195d0b3554a285097a25e49d1918211133c4394714a27c6091926c2729689799e224a3911216554bf0a513233c4ac8927a49c4645f9824b45190b2864e5050175052dc8892f1125382b6969792846c84d1062223a95d10b344a89470a526caa94543c4ac515112fe5c4488c92ba43c4295527224c938a7232345070598338b747c29c4997e5a853a2216aa285391a13e6885199226c5485989c9110b518c2923d97f3443ca3e15e5184d2ba234a10b52aa4284998225cc284299a10a8585b8c14151d)
(k 8 29 0x51c27a889072b68f92121e6248c93b12e2246c96b2864e44745b8a72ba25d2f19e19e4ec8e89b12e56c468931b2968539392942dcc113d21e858509320388a51fc428831522bc3487d2b61743992d11a2844c91147c458c312e1426789b1262aa42cc133451c678d14144e4978572864444484496e534ad882ada12a2155510e25c29a2f51f364908bfa3223a5389e8931112f4a69392aa838a4a1e112678889194b42222dc418a52d44450517a25c519a2a2927))
(br 147
(k 1 0 0x0)
(br 91
(k 1 0 0x0)
(br 81
(k 1 0 0x0)
(br 130
(k 5 18 0x1121261dc8c8af23a5fc731673441cd5709f2aa9282fc928e65354747c4b88714e53ca1939)
(br 94
(k 5 13 0x971664f4a38978b30a515e428d1286152838a10ee25e4b887514608b1)
(k 8 26 0x59907043c64a5e679552724ac4981cc9912e3054507327c3b8870af29c0fe6089921e24c5087b2fd250735f412f21e32460932a288d2ba5f466a160668af1cd534d44e5410671824b4618d121624c43a3a066aa642c618b10ee344730a294a2c45389541c8504748590f1863449591f1cc57aa6b784bc669550ee5049d90b23a22ca389721e2449689313e19a578c354c1ccbf02952f13e2fc9b1221d46c89328242c8791d1122ccc11a229c5711f4442844284951f2fc1ec9904982697e8f93325e2cc5144a8bf3641ec444bf0e22947f194a7892a8e11f194c1010aa2a4aa387b0a6a8a338888a38ca5986c92a344364af0d94d43051d12f5dc1ec4997e4f8a29330da4389796229c11d2fc21429d1d1943688d514388d10fa50c66935162838838474a114d17e20c548a10651a41cc490ae304364850851dc214a7232235250654d54519a4e4264590a69323887d33cb5)))))))))))
(br 144
(br 110
(k 1 0 0x0)
(br 86
(br 134
(br 131
(k 8 26 0x12f26216604f50b3248f12e4990f1d41d4cf0d96941d5570935340ad992329268e82253d13a344cf89723a1944f5292b2544458c11865351109d2521bc23c3b0e22c46952f09b8e667847a16186488af89111625c5886519e5388e99a25ebfaaa0d92564794324e4446797206525c136ba8ea22c4bd7f2be1b23b8910e22e48797a13112f25d651222f4bf15729ea082165c9b22aaac86caf61b49b8a712f33c488cd10b1dc8e897a2212f36456d0b1945553d232a2895847963146859b331630c2589b1621865f817e1fa16939830a6a16ad86c94e25e9b898aa20daa08cf8ee18287860488a6e678cd49425c2f48f29414b1cc938a72a226c9322250d0512916233cb7)
(br 130
(k 5 17 0xc226214e99a9a0b95348c97e0ee3489d122334a297327624e608225332325b94115750c96911)
(br 135
(k 7 28 0x5944ad5733d4d26e13c6698d2f21b227c4d9912fe4945c8bd1620b94dc7b0fa1bc4189118622c5198d4bca783b97e27647846a3a1266089da4e2dc495510aa8cf13a64c6c94d4bc3652733a2763a84f98260c4987729e62d29)
(br 147
(k 7 25 0x4f95712e0fa4a52f0b936427413a2998b4a45c88d2322526c92b14d0845552514a17912e5954b32e2946492935e1dc498a6a6685892a8a2529b93112954425cd111910b2953d1251225b95e30442c1d48909124c529251822c4bd10b26622c4f951106514b593d2861dc9b8931b2304a6913162a7812e6ca161b2538349262663b94333a55c266d7a762a24885ba7a27a94885a26474bf)
(br 95
(k 5 20 0x13327629cd992e27c4089d91630ca78ab8e61165c85298212e489294bc244b70ee28689893)
(br 103
(br 155
(k 7 22 0x1251cc478a09260e68895105912d2c4970612565049e92929468dab1b7554276c0ac62aabd9450b1274274b713b24a2944988f28a608929511632e25148e9875949493d13a5ec9b13b12e444a28abaaa4ac8e89b25e61da50ad95e2d2aea8622214aa19254cc4ec302c397b444a19335dc2ca64897912274218b11260ee474b48b32222bcd18a713a24d570894f44948ea6626ccd)
(k 8 31 0x1571334ec55d112625145545c94553c50ca712f59453d5913318264cb58732ca4ec671332a626c5889d23a4a4989410b65449e94311e6143487532658ca2b9232253cbf99b2fa6948c94d30656ca19692ea58ca893d266d784688911e20caa9455ec5143394f27a58c998c14ac1ac9286f09618c5387325632266cc294355c4192936456c9d926059276504b486f56c9e9290972765ec5bb1a63c4bc9daae58c95a5a15e266ab8832562e42b97f14e16c889632a68580e69d9551b250cbf84f29e9789d12f2bc1aca713e26c49abe2aa8984b95b19a55c77))
(k 7 29 0x1b20574ec998ea5344a499b520ae6689126203d12e9792b2d644c9d9771662ca888aaa9a4c42bc278cd0da4ec8907e16c5e832aae5b84eb06544224464972c44453d15507125d0b0591dc11a449310ea5385b85794e25cb594d07e27c368c11624f4a50a6a1615742d590d94c4a187725629c668c331658c8993b0b74cc609511629282350b1225fc4e88594e20c9b9931824eca694f28660cad95127aa2893)))))))
(br 92
(br 130
(k 8 27 0x13927e52c9585b0ce60c5388b88d2fe534a995f2bc45c9f94525a60ca91175e44454329e2b65b98103988124e5f97729e30c4c80cc9288b24e4986b29e264b50de29644883276116234a095514a33ca70452bc0932fc5392d184aa845b1a1bc55caf28aa6824c53a0e4e8a28b52768885f88b13a2bc6188d1a2554490b6839a965346194f11615c9393b0ce499820ba0ba4e852a5a20e6091123c274938af2dc04b29ccf19b26c2486b18120c4584597e4ec41cab98209d41c4494f276478a5853a4a9384491104733caf13115e5b9528f8468aa857a9a2e2cc88b47c298a328623e4e854a7e23e5b89fa2215e9c84594a304a7a6613909a1a43783d2da594a297b0615045a8bf1168382a493494bb89384792698829d0745c4943a84915257829c610b52bc468309166342494511ea685485797e64ca78c31461d4430579526784988b8cf2bc9d0bf29424c6192730414e45d254b50b)
(br 142
(k 7 24 0x49c932962bc5884ec9b15150c8791325656c5f81d8b52521ccc58bca228384e8a90e64ec8995529e4788896e4dc0e644c8f69ccf0b73442a49c8a311656c9b88f16e27432a6226e99841c8f15e49d0b0b50c24a4858b725a4ec899550632268b9330cf4dca6883a621244087d11e10c5188b13a49ca7)
(br 146
(br 103
(k 7 27 0x238f60f69b95f29a29445c8d0ce2ae0f68b9261b2a184694d14a2b888a5625ea9854c9316a1b4549453364ac258b125e2350711115e4d45888d2a6b184d86d20c4b48f16509941d4116b2ae534c088f1b29d85549c91f25e9b86f16215c4dcaf11a50487ab64cc45d19107132858b184325a6bcbf06f0ea4b42bc4d91a23c4184329c29c8fa2615244cb7)
(k 8 28 0x7b26e15e8b91129a4642a447a0e26e2ae52cc08670894c4af08f41c24c4d90722c2a424caf2765a887a268f8dc95109341c41c7315245c89a1622e43c978148549452fca094b0ba1cd0b0da614618a327e20c83a4e0892824c49a89b11a5791116a54c9594310f4fc368afa6e28c9d91323220c838860932fc43cd92942348893113644c52888a3e4fc9ba661b23241e8250d630c4c87d0ca26c4188d2721d407541c9886b13618434a3e3643295244c458898931b25295d0614b444c8897d2164c44d9374cc24cb529c1262948b13230c4688910626c8b9370a73645196208b03f44d1f2664443491915e5b8858732262fc9d92722e4cc218548ea224c1))
(k 8 29 0x21624c08fa2e4441595b1325fa5a20c4d8a313a4cc3084495242d57054a5a9b84492d60445c8f93f52ca185f88b84c8408ea194a188d1824d94f17e968418ce2246048f0bf44ca688ba6242cbc91933c5341528ba5a52c2d42aa6788ba5296887a9a19c9585aa3e88897a624cc4dcc0a864640f68ba16266464892bc22e3d8834e42d48b92f49c1062522d44e9430c247c5798122642c8c80516d07ca69314b44b5a53161c44499e0ea9c8a311649ca700e62187d27e53c938a92d42d52913620c1f4a711f22c2e8672a2498490da274a08a30de2c44488f41c10f1cc5f979266ab98114e1b445cab9161829b860a864e49390714652821e3d94f11f44c5294d29645c52c994b48c88110619e57896a6213aa285294e49c47c8920e4e4b7))))
(br 155
(br 131
(k 8 30 0xcf0a708f28a5e4aa8b509624412ca716626ccf33e5fc94a3a2c44b9591120974a4bd1294fc23c9f9a24c46a4d903aa3a9783e8679814445a8bd33e60c9f867ac609333c648bd27ea0833c498e6ad85991225e2586c9620469666789345c5fc33d3d4d45ad2718627a2d4498a911256c9387712e30ca74942a40ee4999e4e46186716249d0f0d92c65646197729e4fc8b892a7a504339450922443b88124e2c44b8d12522755113d06491e2745389b2b2344518c34444487d0cf2c43389727e45c978a533433cb7)
(br 136
(br 104
(k 3 4 0x1290bd47c998b7)
(br 146
(k 7 16 0x2cca592d34a28a9f83d8b360460c9d95f34a498aba7a3346091726625c29cb70930472bc4f8398ee0dc538b70ae2ca478368c4a5a0f4d288f1824b824cd918215e304a92b23249b039932324cd0648991ec20db30af224af88f4bc58d4509f2b6112b188f16e57c498692ae112a292d4eccf)
(k 8 25 0x2aa25a2b227c348523244b4990931021cc5907526c4799e09a8b72ae69451ae25552d2cc4f51f15516a208711555e42cc998ada7a5e8a58752766082dd550b72aa3a82f4ac91327e3a88d0cf304d90cf4cc9d8712f25fc9701ed5515b4d434b52624b29990cf3245950f0825e438a3a16505b2a43892933c6493f0a92d46c85123e09715464a7a5e4a713d13508a4f43293b1922d46c8990648712665a54b104cf13d4fc51838a2e0e29489aaa226abc90f23e4e86153d4e42a42ca9a87d2a26490f0264ad93313ab6aca6a52d16a27a4996916d47c349392b21928e88eaf20d23899a1a75b48e95517a13b4f4d9272544ac91f51455489)))
(k 8 34 0x4fa5a1622cc4d99f2a228c3398712eaa8aa94e1c4449312f2978968d92be604ac93f11256d4511e5040bb9a733d2d4bc4783d96e29c38941131224af0ee24c25cbd3061172bc16254496a2e0af15ca28f615e4995f10f4bccf15319c2ca58d172a6504af8a31dc364a707b16215c9f15160c938b715925e3643b95f28a27c5b9390d929c938ca0b2ad85043b99e19e9a97b25a515810c923c23c26caf2f4364a5a76928504d933a4ec9aa862b64c51d0bd2aa25e298d912629c4494327e62c9aa521624e4d112f24a24aa592d18634e3d88ba822dc3b89f11e604ad89aaa65dc949272768f84d52d27e3349896523e89819ea091d12227419e54d654bc0f657ab619c4489d92630c5188f0c1a4a9a897927544316678cd2c42f69295347d0f12e29d571554cc12633d392ba544af857a9e554ce9353024b48f88f2524ec959332c65dcad95317a49ca089f0b755d3d)))
(br 162
(br 146
(br 57
(k 8 24 0xc317114a5f85f92620c704cf1112a6bf833a622b2505791112f261c773364e44fcaf47c27e58d512962f220ebda3e2f69e8771868b84c8cd43c4fcab94b56c2968b8b30d64fc9e93129a54c838832b64b92b11723e22e9ea7627c56c45cd94641b25f8af11a30c5993f13e56c87a4e18d33c4e51f0d941c8b8abb161acd995b11730c4583051f24c23c772c620ea992b0cf1268783a9712d657c6ca4e0435540a48f0ee43c498cd0a24646499b12e58c9591214b47c878cf27d0b)
(k 8 33 0x57c8b95910b1632fc18af20d21e8838922162a89f17954c4d8859074bc5b812d071365a8acb020d942cab91f49c2d4bca7216a2c812ebea4e33ca995756c3653b0a90ae15433c8d2761b24b88316e27cb314a1322f2be92f2b220c6d29a0590af2643b8a7364ac85529a604368a911a888cd04317e58c9d845c9fb8233454a5a1dc2fd3912727cc1117324222504528c13646795d29a60cad8b712e29c9d89da7a1528589590b58c6188899a47826c6192747c45c2bd2f3641955b08ba725749399157ca68574c458c888b1a16a885489716e334b190705d4ec890af2b223c9390746449c9893f14a3346094d15733c4f88fa0e5445b82a9125750f))
(br 83
(k 7 27 0x5f8c6548c928627e888a30ee4ec33caf09d2d5050aa124c093d09f92f2aa6649d9a5326604cf4b44b52903a9072a46495b2fe8e85491211f274969295342bc4992e294272678a8a0e47c5e53520a4fc25a679021364594d1792944492204d634bc9650ea225190cf11e11e8385108f24c23d910991dc1d48b14a22e0ea4e99211623c9108f91e1dc592b2012a0a4e9812824f45293b22422e5651f19e4b4a6a326683288d11e274d9)
(br 65
(k 7 22 0x20a8f89312d43c648b51124749e93b0ee27a56cbc93123253c958ac91927a0e64489d16a8f8828cd24c9d8bba1e1324652d14f1264b91d33c4752912d3641cc4bc9727c23a8790549c25a23e9790509e50c4989b2764f4ae91d33caf90f1868b841c4b9521cc9392f1121dc53d172f42449486d14f23c888bd1161d44f86512e2a4b7)
(k 8 25 0x49c9f8bf2e660cbb8c94f48895f1272bc4fca199e24e4f866a322dc9d83b90724e4a50f1074d46c8ab94f4b42e623c9325a33d0516515e56c41c47d2f15e20ea1867b2213b33c4c8590af2a44594111eab8ada2266857aa24744752911f2f493824ccd20e33c4e91d42c0b341c348af0ce52c3b9174a4a088d2aa2a41a51911e2f24c97e20e4d4890bd0a523c579b205923c33c5292b29ec8855c8f3042a5290a92bc9894329a344c09194b43045a89d06195317e2d495a3e8c94310b4e48b8a1b2234457a0a27a4d4b688927e5ec97893a0a4f89a0338af1349daae2fc8c90511208d47ca7826ccf2b2264468751cc449510ce22c51a0e49c4f89d96e2f44b8269b24757f))))
(br 148
(k 8 21 0x12708161c47c9383293541c2908391f56c9f91212756c67a2608f0bd56c67a0e1068b8ada26a182fc291a427a6c8a9155224411bf4e4336134931642729a856c5aa6aaa99d216bc88b8b713e6881225a8b14d45316d30447c88a5a25a16a9f92729c42c8ba5e276504a788929a4fc6098b09a16ec38b68cf41c93a1e16e4bc4b51722617e938cf15543cbc92b20e4e47114f0974e4a89412a652c9997325a5b45b8cf22e21e9792b28613d5545a90f19e5d49c94125e83867a264ed1d)
(br 169
(br 57
(k 8 23 0x8347c256a693d07620cc89411714949c93527624a8791d1a219e98aae27a8c88793e23e9782ca97a4a5dc8e9512164b8588a52aa62c4e94131a544b591d2ee61c8595f21e47d5b00fa5e4fc5b464c388891528297b16a2da495350cf4bc95892a1e132a6a3e1b21d82d49294b25e0ec9c95b33c8310512b26a92a221922965dccf42c23c6799d30e2da6c9312b6604bba7a25e4b84944789b33c6188ca7a66823c934744148e93511f1b2565251dd07)
(k 8 28 0x838578bf55c4f95516e23241d2f10f4742ca4acb59432a2474ab8a94b4b997927a6344488fa16538838538cf29a13452d192aa2bd1f0a744441d3928656c41ca1a9e8286c85b51f09119a838af21e23e4988b09e10b41ca927220e6c8839122682a49319e4184bc9dab64b88790761c126b68d921625d7f12d1065b8648cd0b741c4b93d10b33c9791d2c630c6c94e25e2bcb891928630444857a7e4ec4ed5b13e106538ab8a720a678838af25e5ecada622765b89fa7a20eb18a090514e9586c8af43c2568391f42c47cc34948f16223e4acb286783d152498d128206eaa8b185e67c2d44f26620e9f85481b93f23a58cc090b2824e4c394f32256c499430da83a0a2ae5789992e3649d80694d4cd23a838d91124151114315e4f8414cf14e968539710da978ad92f20e504a68ad8af5549c98713e8788f90f2dc9d))
(k 8 27 0x878aa99a5049d8aaa8611733c9888f13e2dc538a889341c334889313028f92708343c589334d41026798208341c0f5652762485051721e5542491f24e8989a85b1a26448785396a5742a468a3a11e3b89a8a72bc0ea2d44c8822c4608ca19d345650aa89eb222bc409922688eaf219289aae1c45e45a89e90627a8583b26644c538aab526741947111d4c4b888e9829c88790724e19e5a8911322bc4c4a730e3044e47533a152aa91f0e2ba82aaad935134539272262aa3893f2662da1051f1a455c8b95b21e44c9d8690e20946090b22414e889b226a2da8791723e4c52d00f49907b19e4c45a93b112222579921953509927c388b10af504325392ea6246c92d0af34485a9a2d62d2988bfaca15547c9ca0e272da96322227eab89caf227e605350ab91123a534a75449693b139262998aa9076445554311f131534af91d30252cc79651074fcb594325a4449d90b56d05)))))))
(br 92
(br 94
(k 8 29 0x1b230211124ca943c8c91314b42ca182a4d904999247a0e26a20e9289d2864b4978c20d943cd2975286534c9aa21074bca69651074a4a889b90e464359135742bc6490f45c15c8b86c92610d43d070af10c358de10b15e9294325e938554af02246723c3783d0ca4a4618a527644c8596525a20ca797525e5486125649c8ba3e13527eab85f0d64c44396911356c23d0b1174a493849cada1e1c42a46741c494a52fc50c50c9315244424cbf2624d51d127222998ad83aa5a4c4a1854a0e0f4869632ca2b68e84449d4cc4d4a50a919ca6835a5626a41887a4a13a598a32dc2bcb1)
(br 90
(k 8 31 0x11f10e17caea0e444a880ce538a313a2a4a8853a224e4a1a0e0ea9f95d26e464a2a56272a788f9924bc4ad550bba9e8e883a5220e14e175294d428d3312943c2952d1321b24a49990b23245c538591114bc5184f286232a58b326221624a8f99224a4452b0a349c47d050a31172521646c8f62043895b26242c469254e445c85a3a578c106c88294e4692d12625a8792923a4cc22d0b0d91b4414c114d25a5281f49314e3653510b09619ca892d0ea49c992fc23a8889923e20c2e82a5070a921e4e4358bf23253c308755744c84d1024984196623a38849496932a682cc991b409aa588f9523648d13b16624c4694a14941c45c9327419c8b853a1647c19ca50a64cc9f91929e1264e92d4141ac4e4bf13a60843c992561d44993920a474ae8a72bccf)
(br 156
(k 8 32 0x1071b23d92b2aa50c45c7124e075364a31322dc9da0a4dc1d52914f2864aca69272aa28caf9851324dc9790f16e4a5451453441b2bc9821b25293a10b15e2fcae93b24e828d92864dc898652523442d082833c53a0a29457a164e94d17e43cbc92725e4dc5b95d2ae4ec6ca6246419488ada09d21650c598a5276828650b299e42c3291128644ca49825b433d55107534222364a1a0e439270b290b414b695528644c9393b29c9f93721e20a578349324bc8d0294ae8c11324449d8b7262475794144d91326e464689552da2e8938a527628c8991127e4bc878b715e2f24fc1bd4f21e4e829282a0ea594d26e2ca9483a9a2464b695556c33cb116d14a9a8a79292ca4d4b98bf136344b693b2924bc8c91126e44d3305299e4d4858611b29291f)
(br 82
(k 8 38 0x49464812c654c914d19c939770f613a6c88d414c194326e514365790c1574325650c11520e63f8cf13a5f4aea822564388b1451d45895b22e5ed071071369783045d58c18292aaa093304bf0c1434364a312b2dc50d2912b0cf4953b12b23e23245c53a4a4a52d1250d7a0e4cc9486d25e28cc94d40cf3642f95b16222c9aa0e0cf3649b0cf24c938959520f2538c914623e5b839a1a4a48319b28216e589a51352622345897716ec694507a24aa492712742cae892a5a4bc4e91727628c5352909b3050f)
(k 8 25 0x83859a0a47cba87b14b07f41c9f86c8e62cc329452c645d1108f49429d270cf4b44583a9522222222a50747414e549062163685493323e20ca890b0bf3649b9270fe6084da1e2c44c84751109b92f41c750d953c1a253c754ec33c9303aaaa2a8554435111d4a2a5611d14f1111a46796e3a90b2629684dc5b8a92163a95e4fc51441c958a71d4cea4e0e233d1723e2aa5448890b11d41c20e94a8a20e6c91f43c41c888ca2643646644acd9514398930c25749691f5344cc8388883e89330a264a1a0e28c2dcc11529593b0b720e93841d2b2668e88e95523e8b8a692b19e262d899d1321d41d4c125a55457a168293a157222aa8889274744c94d25a4a44cd2f21e9a83c8cf29a24e25e5793b27e10d23ccf2a253432842d0724e82851a662525150f22e4e8678ce26420ea5a3e08fa0e4e8872864bc869331f423e88a6a494c9)))))
(br 104
(br 133
(k 6 19 0x2d4478869272f488a0e33428c772264cc2fd3f08f47c2f51727a157444af25a11e55c9392d22e4e45aa5e19a4e50f08f27c1cc99)
(k 8 27 0x4f4162998978ea8693520e1394f48994d21a25e9995312e1d49d09c933275110832222cc9f8c925615e4389f29a20e45cb50b143c45c8391321e488a90a30ea1b43f89f29a448978ce12b2bc87859a0e528838b52fc15e0549116a5b813e4e8b72d49e9132229ca520af21a2dd2909d2f4c092709d25c3c8911521f41c45b94a13a294b111a3346515b12941c5292d19a4f4868e622e0f68382bc9d20e224a30912dc9b88d19a4354504e95e28c5492f16e097274b12641225e87314d294a593916e4449e8948fe25243d350f22a44c8948bd5444d53f10f4b48c87d11a3348f0b70af11626c4c820e3f96e4dc38883a9a4789322644458888887a0e4e99a22e9483b96a10f2d4bf0b511e9685799216e4fa3e107054a0e5f92715e19a534b747c5194312b2d48b95110643505))
(br 95
(br 56
(k 6 20 0x9694a24c488992761dc4f8af16e4cc538d916244444440852a0e1945890b1322dcb509796a8e8978a516e2441cc8f2f433c6c91d1624b929)
(k 8 37 0x232152086ad86f0ce53449897887a0e8f80da39a0e5a88791a49c54d4116e264678c11412941b23aa2e21eb193b0bd4ac538839620bd25e10c5a96319e6344c92d21e5342f52b0de2c4988ca4643ea1603294aa293e92898b164cc464810aa97a22228a9595724e9293b22616a8c9174f417a11247a7a48827aa28c11b247d0b4e443c24a879812765dc7316e264b194526233c4f92d27a4cc9c8a74d4464590a50fa16447c264a5224305191555442958b0a929c998d91192d423c4ad072ca5446c93314e2048b927262be891272828b481ed5b555290c12ea8e89385244883a96285a0e55ca8883a7a1229984d93b2ae53ca893d23c67858a3a44c26c4b9b218218252a1e21617a83a2212e12e4795e11e30505049a4e224234cf21e2c43a87d11e21c9f16e29d0d))
(br 89
(br 134
(k 8 22 0x6f15e4744f88d28242c2c46494917a5049d8c14943f88f17513b1292165e9222169591d10611a648608fe1f413a9393e16e324a701e4692dcb103aaaa4ac4799a2da29d4515716e20c3e86526e26c4789994e305254bc2dd3d03390b0de1ec9384326612c4f86d0fe978a736423455c5b89f14e10d2f0ee2bc6c8b133c1292b664c9d92d29251425d0b2f46693309a1f4b9a5e27c679054445745948599a2166088894f52c4acd914141414e37a4e2220ea6c8cf0072dc42d251650fc5945b4bc1452914f12f25c2b97a29507)
(br 148
(k 3 4 0x12e2bc978b7)
(br 142
(k 4 9 0x33c3eaa627a9b91115e4bc93945)
(br 162
(k 8 33 0x23ca504e4cd47c928369520e49785289a534b28bd1b23285e90214a3344113a09797a1fc8c85b29a58ca08a715517a52a0e1a43b89795e24a9e93b16e0bd19c3993d45c26c528f623220e9e92212e3348d0d926e51823d253241d4669820ca19a4893a27c4c823c488c92ea8f9172ba49c4389f12e1dcad9192d628c5793b16e3650522452412e2bc3695b16e274bd19e244649128884189b0ae1fc26c8722227c5393729a414408c12a228c4e96a2323253508b8912c6534669052ca4f4652222752d)
(k 8 27 0x838829062dc5e89122627a88888a6a3369c8a48ea27c96847cb28b141c57841c8f92d23261c4891e5294f26614a9d9350bd083a4a8fa5e0832249d12f19e47cbb8c12764443b92d15e2c44e89f12e398624ce88fa9a52c47d3f0e256cbf9632564793b2824e410747c3493f23c929571026787b1623049988391f15e8582048fa7a8899a0d94942a24d45d4a52825341cd4b47c9f846a220962443a93a8389f90e0a923ca489927221c9692b2764cccb89f15ea798712e82aa60d954c3f821c4e93f1cc9d92d2ee4ac4088d1222a4cf0af4444f88394e13a3e8a318249cb50912928b81f44b4d945c4e91f2a64ec9589f2b64cc5e84f45e8892669285ea3e27c2d4cf12e2749ca2220ea088385188f25a6c91f26656ca504fa4a41c388b113a4b456498aaa53c4892b2729784e4b713227c9694144c1129e90752537)))))
(br 77
(br 148
(k 5 17 0x5287510d0a521cbd25a27ca58a918621a25caf23e29c8b8a4a8a20e9a8488754749c8b5)
(br 134
(k 6 16 0x10e5e9b21fc49951083b2e4b84ea1e09d2561d4b1302077304cd28a3248888f33c4f83252f29c3049e90729413a678c14cc41d05)
(k 8 31 0x1070872f49691320a2c48f88e99e2bc538750c10b6a3e4accba4a4bc17927a47897272534bd94a3343b8870ea11e9a9511868388ca7621e9682bc66a3e1fd1126619a408a7057a7a4e824a83a3e08f41d3527a1dc438972664e44f8af25a4ed310668d941c4f8772ca25c9d9330cd2bc4e8a71868289e87d475530a720e2f42bccf45c2bc1c49d18221cb502d4bd19e5050726a0c933c1949e94e19a4b89797a19233c8f1112bd2513e0da4f41f49899a27d1f025d3d2249d0aaa4a47c9889f2569682d4a5125334608a327245c2f5112a24ec33c38a5a0fa8f89d43c1f51311122e324bf90f2864e4aa92f524495330a32668ea6e22211f41c8b89ea2221c890ee23e8c8328fe1b24b83649d8ca1dc8b98228c4f8294c111e4443a89f11a2748c8af33c3345908930c1328f96a16a19ca706c9129a88f9194b4334519115443645484e9862d4b6a0a47545)))
(k 8 29 0x9294526e44c2dd0d20e2244b84d12609f434929b228c0c212b234aaa4e4a4a30ea1f49e87720e2948993f19e45c8f89991718123c1a86510219c92a0a4d49c992097a1a41c3a8b72243e93912e4d49692228a47d1910709128a1e46509120e3e88d29a2224084b48b96e1d8888594144c4839461464b49d2525a8244b5102134ae81f0922749688f1862bc949522ae2dc9993d0cf434938974744dc5185a96e4a41d4c32c4414192618b725e4d48c93d11e1d4c09124b44b84e9524dc678b126404bd0730c9d1464dc7d038986494890c317c41d4509325c3b91908f1945285290724e50caf95b2a22249695725e1a4898a2a2e23e9b91123a5b88885ba6e998a2a162a65142dc892724fc2dd2f3164dc4684493224c8892512e6784c45191220a4bc8f26e444af107226264b10752c61143e8652564c45244493a162838a505923c33897922099946578a53250d06522224ca29192d4cd))))))))
(br 135
(br 134
(br 108
(br 131
(k 6 24 0x1cc6786785f1822b43388524a23c37936136e382549b11a3f99f0b930d2f12658cad842a9e544ab82ca494aa8a995a978b12a219c9b18618649a6e13730ccd8510ce1ec989552ca3245f87321c27527)
(k 8 32 0x4ac92867a5e1444e88b0fe27c15a3391e1360b85796913e2c4a79132ee584a491925a0fe9784e11e2f8b59572c24642386e25a544ab8da4cc4bd5b04fa6e9885689f04733d2912f64c2b56f14d1622bca11252fc2b47b0951350af0cf1cc670731ec1b897ab644cad29e1fd670cf15333658c99a9a24aab8750fa274c789ba76234bb826c850a695a5788b06727c9a87f09b15e1ec2fc46af25bca487f11667856a66978ae13b0af0f626e4f89117a23497a9a15e4bd572b441a4e15b59c0e649ca788f2ee5a5352b433c938814dc3a87d13a0c3a4a56aae1252662754d2f4468ee24e27c678af21c2525695145c2544689f094a6656c9594f34a25ea69372142524291e1724e82fd672564b498b2610a9d88993b14d4c5570b117227c4bd3b3262785688522630c9b9491724bc2fd3b49c49c24c8545c26c2b4852f4c1))
(br 103
(br 96
(k 7 38 0x52a765e42e86310215cad975266474aa9452a24a4cf92d24a234b086f10613c3488931612c294852c61ec9788b13a44c2540b24289325225e8393329424c3d0b92342547b0de1dc4946688525a4bc215570b228a494c92b42746902b52d0de57c9894d1ec4989ba7664c838892922345f89e4d82742ca922b48c95111a2243c88b14a16c4a8852c412d214499932b4534bf125057214468ee2ceb089d09b2949f0a51060ac1e89519a2c4b7)
(k 8 29 0x12503a95a514af0fa2944388b05ba524cc9a9412c2694c796310e514a89570438b7495490a2a4a2dcb9112428528ad5341dc5c9ba1362b4b492a1292141e87b11a1d4409790d2254a688909e184989191543889ba0e2ba5a4a493512a21c2dca490a3741bc428752ae21c96972294256b29732ae4d45892f41c2b4830850ab92f0921e96e5788b12927c2b44a4af1ba1dc4388b14a15a588e60ee2ba5790726a4b44388b14a3093a20e2bc9a887116124308a53240ada6e3996f0de41c136578449421bc238951ec9591309b1dcad2920e21ec5696225e4184aa76282339330928a52bc2d8851064ec2744920e164b710e374cd0b905296e428870772bc3088b1621cc6488d1ba26c7909f10220e2665c93a4b44a47922e0c92bc438dd292284cd2764985448996120e14aa485c96e1a42c9292143c82b4b9254bf))
(br 148
(k 8 25 0x56c20e1225092d1922e42e5555746e8ad8924e96130213e2745785f12a26c2dc8f17e1fc214890b70ac339170e621c2e50729452454c838871264dd5b262564a6aea15314111d5346e92d574b093a13a4889317e2f49395912d554988b2a9e10a26e5095541cba9815a49a810aa694216ea096b12610a348750534852e6568bf2442bc7f17356c4d5611655542dd4906d11226c1c82c49d41c5c92a4ec5349aa620952b4bd1ba4b551013a5bade45c1d8b12b25089326a4ec4d8a513e324c08bf17a3747909f12f214b98550ee45ca48c317a13a838a312a1fc5c84ecad2fc2e4b71ba17e52853d0706711e4dc8b90a4982f4694519369b856a4e2c45c89397e1fcb98b7534c1093049a824cc8517a2dd25)
(k 7 26 0x14509f0a337656cbf99324cb58a4aae6089d93a24a8b8a692519c3a860957142294b49450ce1ccae8fe13a1721625941453b0ce2fd332b2524989195345e8a51333049296e13a29a5448c96117e185332bc2c43a88b8dd4949a9194b41fccd01aca11724b49d11a15a528911a23242b4cd0531fcd79670be2f4578bf04ea4e608dd13619d2f0911428389a92d2824388f))))
(br 136
(br 110
(k 7 20 0x21cb54fd2513a10eaa9491824e4989772a61dc19a928ad2da5542642d5290692152d0af5a4334910d9a5a5c82b50b304a48215294e46053508119a4e85689122498a6e2669d811d6706728c99a5e19e137594a495d0ae55caf19a5bc458911062045cc9309321c6093b17a23517)
(br 102
(k 8 36 0x6124c59413a5782daab97923a5a56530a4fc9894d2b42b5834dc4dd1f0428932b42b87d56c2bc5f08baca3881ec8b926264b505b4a6aca5694530426c831371522648ba4a1063399e0c90f21c45084d13a498a90a93043a91e14523eab86711e134b78830fa3047f0b0ad655cc686309a2a42748f84d2ae4d88f0fa54c33d6f0cf56c3a883182a48284cf46419e5142b52f1824fc4695316a4d87f41c2bc5097a19517a4745792512217c8f106584a49670de46424c9b0fe618389a213a15a15e2b4571a2bf8770de4bc3fa6610a164388b526a1d43f9250be5184881b93a5248c92515e28c4796e0290e2494af0da17c3084d23241c618a917a1f43a95310628c5b8d10e623c870498a12bc3687f2662b68e91f15219c4dc871864aca68bd16a0ee518c1019e328874dc97aca2f4608991462d4ba87f4c48c84d0cf17c142514af146929670fa20d0b)
(br 94
(k 8 25 0xbc82a53f0998f64e86126a5648c82853f2ea274b69832de4ec9a93324d2d16e26e4494908ca8aa684cd452aa988a289313605f2aad29b72da478bf2ea4c51f07d1424b48596a0a947c619793024ac4fd5d26e4bd070ad3045b42c9352922d49f8c154424c1d44e8f65249a847a622665f89aa0e3044b4b725e8e821457824c852e68f87710ea28b70f21845083a92b1452243790726a30423c9b0ad1342dd5d09b2848b8610b721ca91072d423d2d14d2b64fc308b51822853313f14d26a8387726255c8b86116e0fa5a97e928a893515110a3049983d157494671250cec084890e13c308478ee2045a8ad92510e9481ccb9274266439572b620c4d8ad27654824d3f45c604a6a0e0456049788716a41c4889d2d255496844a622344c4c31829b8608b55bcd9)
(br 90
(br 142
(k 7 22 0x1572844f8a311a57840891116554a496f2745ac4d4af24c338988fe26e3e88f9491a25b84990b20c54c9897e17e2f82149316e4e4a485097e4948c99e14547c9b1193042845190b05729a5793113a4b4ae83aa6e5c86793712626c1f49d21c4e4989352f621cb19512ba26aa996b14626d070b89490e6244cf13e2e45f8d113654d2f)
(br 104
(k 5 14 0x2ae09ca5a4e87d11a25a998bf23e3d87520e1b42f8b7)
(br 78
(k 5 21 0x8b55c3b86512621c8f8a10fa134419071cc4d49f2de4dc4b4b70830f45154909889b4b4a28cf4e421c61)
(br 146
(k 8 24 0x4c55d15a26e968a893f2a6998a48ea2a28f83048517d1265488d2ba525450c32ba524439350652a4398a30cf20c46ac626e5d4710534b18ae20d290bf1cc468fe2524dc2696336412f25a564189830ca0e64ca6e5687104d1e45b88711628c46832a8a1fc8c84960428a8391f13e58c979570d94dc5349b96354c4a4490734b459d3311a4d81352a49f4dc7d05f90a13628c4695b2aeae86c90e52421c519521b41ed0b1822ba10e548572924d4978831161523e86d33cb9)
(k 8 24 0x8f8cf20c54c9f8575074a4ab8752c64ec8b843a664bcb914d4c420c6791719258c998af16e644ad09b1521e44386d0fe0da5787713227c2f9b21072e47d0d923e5145b8a11452aa594a899e19e3ea6e0ada529b9172ae21c39256c4dcb19655bcc998108157457ac22b62bc9a95d2b4308b7a622b69c82182d26a2142f8e667867a1626e27e8c87f26217cb09355544d42688d0f61fc458870be204d901dc9f2b49587d0ca4649790b0be19cab88b1461fc4385696e418305372a65143a91910e2fc3f93326c4fc8585109e2a49493303d9332fc5790e19e2f849a2e2e2608b0a6e0bf2a5311291b4b94b413726c5c9b2284204bf2662169488516e38949)))))
(br 104
(k 5 18 0x5c92d2661dc514c92744692910a2aa9f8752d217c8384ea6a2fc5b889)
(br 86
(br 142
(k 6 17 0x56d692a4a6a6e2e4615392c6544595330c149413ab4a6219e5548c95129a54d2d119514514a88c12ae9d8999452ca49483899aa2ae865d570a899e5b8a31822043786717e27c4795324a4dd2f)
(br 91
(k 6 15 0x9d33c850850f61b44789913c26219eaa8f623ca93020eaa895908911e0dc458a89531320dd454942624e8891841ec911294e447cc3)
(br 131
(k 5 14 0x17220ccf25224c56c4991e4d433c6d0ee2c66088b11228c23cc3)
(k 8 30 0xca2c628a8b8c92b65449995226245cac94d19256c998991166c86caa62622a48f14527c45c4d4851dc5349f8c20aa2e4a286783d1423244186714619e4f88f0c2a88cca629b866cb926e264508a30d91124c45095254ca888f1b423c26e5143386f2a624c6d1531145c88d22e4d9513062fcc11511815149f93126a5748b98610a08555c7b10b2749a9650af59c8b814c8b95e4649d9650de514478674a423c494d9304364771374cc4ecbb8369b242c9f04d98218215c8b8f61bc26c9d3824ecc99571851dc4dc2a9192629c8429651841dd5b01ec9b4dc7d1291cccc8911422642b61cc7b24c338948b912924a4fc3b96545c1331ecc086e27c2747715b15c3984f97b4bc49a6e13a2144988e19caf08b86d24a5caba1721dcab857a5e4cd3503da2e56cb38272ae0ec318a11221143387713e1824090627619cbf33c25218542cc109f4c5372ae1ec8b8bf30d2d))))
(k 6 26 0x2660ca26ccf2d620c47953514498a49925e4b687d0b71b41544789b0d65753514627c28aad88f29a578ab94d30c5449c9335942e457a1626a5d49c95d4c42e4c109aa3e1f45b92f20eaa80ecb71dc5d471)))))))
(br 110
(k 1 0 0x0)
(br 142
(br 103
(br 86
(k 8 27 0x14704daaeaa92520e1523198128a4641524e42c56129ac080f9375545b8b093a272a28a2a4a03916e69439945232aa86d2e441d5113730e20e4949b1065bc5f849a8e2c41ec9f32619c2744a8a92dc4e53b4a4272c0aaea989b92927219a9283249b0520ec3789126229a4c49a95b2743889511a554cd95e25e548d384e8f64949c99327c4cc9309b51c55c670a119a20caa97316a4c5070af15355c9d827a8e5c8339072fc5544a49d1064c45c85c8fa1223083499a4d40fa4e9524941dc5790725e4944192a10a3596e0e62bc2b8a14655d0274af14c5b96f33e62c509532c61f44889328e16e26eab8ee20c4e51307712f4dca896326651cbf97326c47c26c9d2c64dc5c9570aa56ca897341d7b05cd3b2f64dc9b0de64c3394716e2bc26e94a722aa494554b706e4e497aae2ae318b187b2fd17)
(k 8 31 0x5ca8e3f84a80fe9c84f10e2725493a5082722a49d2849886f09a16494ac25542a46502a93a428a48b29520ea5c94d3025bc3084390a26e4a89b8ee2447d0652a64e49d97e12a4dc6b2dc58c0fa5c8952dc388b10be458588b9464254b285f26a4ccab92f0d247cd99131621dc085284652265443e95d2725ba4a0f612a438e62c2464969061521c49b0a932404aa4a4eca68790ae1d4bf2142a497a0e2449688319c2e467c5cca99312ba08ea389b2ae5c84297e19d070e245cbd93327649827441cbf0a621c9793b2924b4589552e44189b1421948d0b089c8ee22e929420f6488672626145483b86730a6045492a4643989311a26caf0a397e4f84a82aa5b9172c2b98498b7152a383f0d612a9884997e494b9232608608a1064a6e4289516a24ccd))
(br 131
(k 8 30 0x4a9492745c981106234488a31362923989317a2ba2a6a2810a43ae66ac5b9372c2142a49511495142924393611e388a4a625549d0a359424c770851ac2925c8fe1726085e8a1344285810a12c401b48524d4716e2448f0ee58c9392f31e5ec5884e88f594ad08724a5ccb28bd0b21c421ca11a22c45696a1470e64e43daa649c2155d0ce2dc6088f15261428aa995a5fa522a6ab8a382756f29e73cc59b7326604b096d1194d45897f54c54c4d4a92dea88b0aae63c2a2b0a9229260854929292928498bf33e63cbbab613526c9498b1862a65b96f0ce1bc1cc771622f25f89a89d544c087f5042a5311812deb88ba8c31622a4d39d7136724ab856b5a9c806e4e9292ea4e42596e1ccabaf60bf29e1dc489652aa54c589814d4c796f2b65c44a45f9821865a97b60c4a52747c13a1ec438bd2dc2886713628ccd)
(br 96
(k 8 28 0x1371361c43b89f096a6e10c53d1f04f8ce42827c931dc19c9b08f08f28e618a3ac66b43b95b2262b84da5e26ec784ea7627627ca294125ebb95a1bc51823d0b2fc5dc4d94524a2146185dca79615ed0b31e28c5aaae2ae29e26c9d0eea484e90b25e998429312324e4a489b15255c4a96216209d2e4c79851865ec8513e3f85c8bf5c40ea104c28530852549d0fa23c4888313e1dc8c861162494b70a492a4a52707d17215c07b42cbf22c3385f0de1dc9d92f2ae4dc418c314626c58a2e1192144e85516a2548592f26649c308b10ea5e82a65692517a1fca28b147c85933292464cd)
(br 156
(k 7 23 0x21cb98669620535531629b97129e29298a161fc545172264bc7b09b95d42cb691929245c8992f262b2850ad229a21c98a662de4c43394f09993a2d4a696d24a20429aa220c688bf26e5b856a8e12a1ec8f19b2c25f4a08ad2ca514275333765d4b989321660c9a89ba4a4eca38cd2f68f8b994f26e61c11e5855b2e653c92aa6172d392723e45d2902844d8952bc8594647c3f96922e23c5f)
(br 47
(k 5 13 0x15e1624a45c8ad97e5cd2511e24a988870fe45cbb969)
(br 61
(k 8 32 0x1fc1a456ca297229aaa8a68f228a5498505caa645d290b926a988aa8b52623885c8a9254534772748c88311f344b711a2522a45344a4b528a594a78b92322a55d15d20c5949511a172618b09160ee51864a3e4c447d5712f1d44a51726a19cad12d0fa4384cc3f8b15343b9360b723e4e86724e5c4a489b0f20fe978732d621c9f05ca9a4c4bb88722e1ac3a957152514398812fc232588589374a5251331851720dc5f9550f25c48ca9a4d4a493109d2c4b496b00da93aba2a4ad2625252922e1fc930b72c21dc4687f0ea21c5e95726a4948f15d13724e26eae88f494989772e245cb48a342c2b450854a162745b85ba5e1d43f95710e3444194912a23ccd)
(k 8 25 0x16a5bc494ababa5a42545487d11a4945a9932ae3345ea5e4b40c927c8f88d17a3343ca9a4643595710a2c49286709d0c21f49a8aea4e2145c85c8b51224a856a321725e84e9524946696e13a4d8870568a947ca288711a2f4a38cd24a2148c91e05195e5448c92728e25a4789d1372328f9710f2a691714d55c5887f10e498751470b528ea692732645cbb8a30fe55c3a89d10e5a50b032a5e688da14d1722ba10e5a8530ce23d290d21e44889495342c3a8da2a4bf)))))))
(br 102
(k 6 16 0xc10c123c534514cf59c28a34e8f8d12ba42cad51c9786093945c58927047a6a2c45ea0e0e6438a31172dc34533)
(br 146
(k 8 24 0x1420b942c8ba5a2243c8579b21b20e847a6a1642bc950369472921e44a97210a6091728a3242fc891624d89990b4e42fc3048f19f2ce26a9491314754c54c5c99e25e838478ca45c4a4a995e226c19b20c1272b9a8a28e564c9893272534a2857a1630c60a5a19e5b95a0a9aba679630ad4e458ca3a164cc44c978f625633d4513517c51d170d917e4d4498af22e4cc678b9294172a387b1330f643a7e2922e4a306110a514b996513e1dc2e45725a194c101743269f8da6ca520f6a28ad2921f49c9650c34bd0716e0ae9420ee39ac626c8987d25a3049c9072c4b504916a22411e24c6198b0deae88713525e4d8b515e4ac8b9413640b925422cad0852943b91715e6c86c8e6564959790c1912a29656045145a8f20bf4fca3a6622e968568b914223c39a1617e1ccb11821825b97a17e4bd27)
(br 131
(k 5 16 0xa385e51f12906d11e498872f4d586b51451cb715d1fc47ccf3062eabd843a724bc2d4b1)
(k 8 22 0x4bc859314b4418949a25a87d1b23042763645884d22e4d52d0c14a43046d0fa574bf14723c4497d09796a0a9a7e28eb48af2b6979774b45745b48145c4a5272621224a4588bd2dc1dc5e96127e45cb68712ea608892b413216a608d916216a6797530a4d4b18a393613222ca5146968bd05ea5a47810a58a5e4e4b710e224b91392f242c4495d17aa280f65a95a16a5c9452c64c44397d14a28c9488f2541cc57894897a8e28c851621e413523ebb89795e23e9384588127c418c31291724bc3786518620c4d8a32c40e63699e25215e388529b24d46192219e8995a023d0b252a38bf2765dcad24e60a5a2640ee25eae89790a2f2a395a2ba85827cad5bc24d270fe2c459c9387729224cc98b115a33cc11450c151d3910b28c5e96a26a43815a589350852e45185a9425152d13513b1fd1f17a16a4a8c111e23e449412dd4d))))))))
(br 150
(br 130
(br 103
(k 8 25 0x14a3048f2d25343d8cd10629c579491662dc8e96f1222d416ab0a221064e93928a13a584a187b09a4e4398af0b219c3489b12620c468859b22042944e8549365b42c889917204474b730420d110c12d4b90634548b29294d08a5a4369352ba31a408b0a8a26aa089d08f13a27c3b89b17e244668a516aa487d3420fe2bc4b89f3225044784919a1b4a28b71392a44e969594a88136958a7152b296f13a5343d9512b65144889f2728890a11124a2dca1a56544ad9532264cca489f43442c4e4a794b12e1b49a991312b088b939226272a79a326a4e8a58e609744c5b9770e659c9aab6152b684fd131064d4a6ab217744c8f11751c51d5305947c55c51c2a51f54d2512514f3050d030869594268a996d22226c5288311e53ca296908f3047511114758c8105b8a716d610a90b28594d09327423eb88a792616e54849a4a2e25285490a188c689d4d42824cc8893155d0d2e4ad)
(br 139
(k 7 26 0x5b85f8a72b40fe9c94913a55c338b329e5bc304b72e42dc5c8bf51c42c9f94f0be5185baa20a72e4870cd0b72b4970b95b41025f8e615a11f2e4c15142b442d310e65148f9512da57853853a628885ca1a0a34e4609b213d29e49c439512d651c1e89b16658d3114a1a4858d927e2224b8fa23e68851c8585a9661b26088510d294b91472dc4b9a12a24f525)
(k 8 29 0xb95849885c95753429d5b0fa4eca58568a327c56d4510a544ae94326a3643050d0c797292849460a565bc5c897286544ad932344534584c128628a9e95310e27451829c56d3113e58c42cbf2de305274e444495aae2c24e4609b25b4a485f9a20b5365254fc51442c9397234424a5f89721a50cb4886a7a27a889512b4a485ca721fca989d59c434b705ca1654d470d923c4354f1614741c4182b889b14e5c8ab8fe4d43e89d29213a304a48569490fe2944c83f0ce1d42c9351025c8c68ad0da4296e15b2b5850ab972264a49355d429c5690629a48849cb93024fc4289911e614a9a8e18d664539473265d4c496914a4d4b894927c24c4d89f13234826652ca295130aab98263c599892ea6649a94913229d6d16116e5782562946093a5b95236455c6c8af14e9e8ab86d2a6126578830ee11e5384793e2dc998a38fe3652514708128a958bf2a6474498a93451f)))
(br 134
(br 149
(k 7 31 0x326a2a2e4ec5bc45cc12aa1fca29930e62f46697755c488b12c224a5bc399b21571822e5375a44f94b0b5a4a5f83fa6a15e51843a4e1622225c97724e5b833cb90fe244b48c1294172678b75041653d06caae574a99412965445c9454c42a24dca099ea784d4cf46436493a8615733d33)
(br 170
(br 110
(k 5 15 0x1570b30492e49b0b219c5884e90613a4884997a2ae858cd0b15844bd4f05993a3b8c1)
(br 103
(k 7 21 0x19a2a25c87b0b92fc4949b1660d24e89293e11a05b2e4833042e51105c91e304419b225e1824dc859992c2b796326654c2e51726a2de94855d5d53c26e5c96f2c2d28538670ee2dca896907344d9311109d5a4b0b020652226c8753220fa97842cd958499813a979652a234ad21bc4bc8d14a1544a48516945c9708525e4dd5905529e8c82c469334ad)
(br 139
(k 6 22 0x2529e84f51334666c2c9352e2564bb9452762e527048a7a304b4a32979492a212f5a5110bf24cab8538ab95a85925)
(k 8 31 0xcfab633456c5f94a15a2dd6f0bf3054329e59c599571434d4ac95313d1620a7966948d10adad2568a715b2949b8599364d456cb1296604b89492745f88d28a55c25c29c939572ccb08b11861f42f88d0bd2d25f9b20ad2266ac618b11724dcd92ae2dea486c88629c52aee1bf5a44885294e4281464e84894a6548994f0a71fc294bf1729498915b10629c9e85689b2b6528bf2a64d49bad25c48c977302514abb0a2ee0715a5193342c46c982978ab85a4438af0fe948b90af464689512c225eab96e53c5f84bc9d305331271a14bd250538bf1615142754919a2de25ca32ce326ab8b0a4a2b69b9334bd0b03649d16e0592b4489130fa26cbd09d2142bcc30599b25c86c8fe6142cca71062163649f09d3441725789b14e2f8c109112514e204429192b4268aba7a4a43f8b71a22e4bf4bd11))))
(br 177
(k 8 31 0x5fa7615b2b460a4e2ca9295914b1828584dd2524eab860aa64d4a087f0428928b5aae5699e24e859292de2ae3f8a310e32e57a2e1172fc6e87510e162579592440d25245195b49433cd90fe2bc489351665385a45c8c12e6584b799e5642e5450ce4f46c9932ba28c3f89129612e26c538cd12228ca58bd10e2bc4dd290fe30c46a2e56c8995304f96f33c6685b2ae29c518d911a30c5e89127aa184f8bb95a21c3f95311a2f451a662ca8c90b444182b495d2b626cac98d1115bc9485c94e0cd33d132925cc68961137544a08304cf54c4a53d33e63c8c8a30fe52c488af2162fc8f18524e45c33d572ea172a28752b64d49995311e4dd4f)
(br 184
(k 8 32 0x5b830a88a8a464ad0cf16255ca48d91945185b97a2ae5f96128206796e23c3f90b166124ba9851862fd112c24f44685f85689397e329b20e2a0850a921651951912720c6886c9592c423c618bf27649c5188b2e41c4614912f52f032aca668b29ba16e33c8893b2ae1bab289d945364c10a296b2961844893d2161c48995a234a48a28568a73649a8b7226464b69491944d47d0653346e95145c12f04ba5e5ba9236422e6ca2224e8c92213ab284e8da20c5c8cf0c987711e50c9e95317a19eaea2227ca5823d112bc538978a72fc42c9a9455642ccac8832b629d610971669384e8679725b8478ac99e66815ead8cf14e5acac9354bd192b4244dd1d417e0295145895b0a76549134a33d491572b449d893325a45c8a9aca15a2c4b09590b754c4bd671331ec8b85b8e223c9a88714624d1929464c9985c96242c6e88d149266608a719a62525)
(k 7 21 0x9712949c5155708594329e16e8990a14f2e49d09d13c15eab8e652c2dd27085a260e45393528a4b9a50a51c4504b495956c2145950b0b68c84e9660cf56c4d91311e22c4f87128a12e539b2978948a091925227c20c972269794b0e21dcc10b316e282679112664c4c4a4a0974bc2745c99e0dc5bcc117e25e528a8a9e3444452904b833d4f2cec99354bc299a544c42c2dd6f17e4c4a8a4e25229caf10b1315445454b49517)))))
(br 136
(br 110
(k 8 25 0x16a2cc655695c4519514cc66d552c61242c8ce95156452c830594f433d3905686907a679392a621cb91552a63f82e9950852e589027469126675894a445c22eab94b33c1a46d14b5744dd4d2b22529e83f8b225216a4e4a69612b215aaa99e9f8a59062c6a1953137544998578408612c24d49299933c669890b230a9c8a327ab8aca1265c42c9591325dcb793312e4f81052912223cc119713d4cd2f1332f415a6644f89d26440885312124ba9851634a426e5aaaa0ad564cd1551a458433cad2e45555d0b32ea488989850b55549f8655a412e949672f50b)
(br 139
(br 103
(k 8 30 0x28a0331d5551454c43684886d226cd8d91554642a48c83d9b29e8a88aaa9694854589494555350a28d94c45c53d2aa3043648315767c55c9b0da26e92859a3232689aca0b6152a28a29554dc94842a7228a0ae2d8ea226368899b22c28c84f54549455c369722aa465354bcad0770b92deaa8a127a0fa489312720bb932574ac9131ec4186715229c2b9570a92840d2b092226e3649312563420cb71554a49c8a28bb8ae9e8c11772d619d3b02bc9d584668a91424e45b89c9329784990a4d4ad1290b32e4a2a3208a16c4a4b32fcb515716a2ae2aea58c0aa25dc2d53b1a45b49288a2aec6856ab215acd82ba7a3352b)
(k 7 29 0x2bcd913f4f4c297526a554958910569b25988b0fa17a4689b90a15aa88598ce1b25bc7710617c0ad364b913f4dc4dc6c96613aa889b8ee1263385f12244c4196a27e2752f0bf13a4388c96128a20c568b91b21662b46713f2fc429510a32744c8c329c36498a4a26a0929b2a297a2cc4e92e27e2bca299a2724ac6684b93a364428831fc2264dc418b90fe6c89330444c538af2c652c688b917e304b7))
(br 151
(br 103
(k 8 27 0x9d88b2e626c5784e85c91e5b841b4a17c585130af69c554470ce10644c970b92d42b65549d59c2e4aa93909d2aeb789f12e4085bcb750c16e2e4ad2665b42fa8a08a0832b45a8b713e4e84e845ac216cb69855142b48116653852d550755842e57308b6145f89f0be1728993942c17b5c45789b2b256cb593b332214d58bda6a59c5b53918555cad4dc47426a4dc5f94516a0bc7b09a17c4788512222ca90ad27c4c857a722c25c8a72842841b28984e88f29ca296d106568ab8b51b29b83aa729e82dc3488318215a4c8d9296a295d1672e45c5374942d44882dac226c398b09668c8514ab99327e67ce099d2d22d4ad2665cccd91d2de13523acc99b30a624268831225442a569584164ab95d2b25853d2326684f4b096a52c9f95b2ba2ce5756d12e4dcba94508cace694458c117e23c4d89d33e2e4b793755529)
(k 8 24 0x1d49705eaaa11e514928672264a49a95a11a514911726c856a6612e2f86ca720b92b64e4a9aae10b52c15d7b4dc55d850b317a3445088513a4b863442ab692823c3d95a34450ad22160e24b89f4fc52ccb98d30a4fc5c8ad8bd59ca2a5213a3644f93914215a5f8b916ab780bf364ad25c688512722e45a96713a35855d711729982f53717caf09295b13e2b8fe08d13e4dcb529c2742165685f5c48c92514e668aa85993d12e23caa9372524e44885b0692d4ad30a17c5e87f24a5b823cd92ea4d4489453361365a85690215e9986ca5222c3e88511a1692dc9b89b11e15a8589eb52364688ad9724a45e93a1fc418da056d9716a4e96e3444d91928a2fd1d0b295a5148588324a2e4668bd26e26cc1))
(br 94
(k 5 18 0x21643842a261cc1d4b94fc4fd6f0ce66c42d2b0c24a4a896313a3044191d)
(br 70
(k 4 13 0x859130e21cc5c95a2846892525617c59887)
(br 103
(br 155
(br 170
(k 6 19 0x1660752e4ab8971220f64e4c083aade5783a9822de1984896e26c0ea54929256ac8304752ae16c4895929a9f8dfa765444fd25020869614ad9453224289fa6a568b5)
(br 154
(k 4 12 0x16a0485cab65ac9f83d2b4da8569b24aca8929)
(br 102
(k 6 19 0x2142744ec4ed571365dca91774cc488b8a8a2c6595590ae214ad0bbae26248313f5a455cbb9594ac494958bda7a14e4ca161362153918904e952d48592964eca69b53324e4aca622621d51d)
(br 156
(k 4 9 0x1632b4855b4a58d92ea4c44f4b5)
(br 142
(k 5 18 0x55c55c9d94533a534d294b5c4c88b2ad26044c48f1822ca958850b26145956d)
(k 8 24 0x1322d44b887126244948ad93e2d65c462489981594a28d914525c5146c8812a2b1929584264830910a91a44c9292dc15e5485b8da2c89594b0ae1ccac9132765a4e79b92525dd6d0a90b55c4b49293041ec298c113d13d5957126c304a291e0daba85940eab2952568b710e20c25c438c116e6b44187d2642a48f0578ca264479422ae52d0b49404caae5a5652b4a882b4a94f4948548b216a48855cad364264949422dcb314b0b29520e4269992b2569b5023ca92b49f8873653113113b044d612fa4ed993126a4ce9812622625aae2154228c89452625495a0a295a42ca8ae220c488752c6ca8a29360d9312b2a7a5d4285292743041ec23c7508f0f6499291652c24e83d9320f629c5796a13f5948111315e8595a5c85b8b512625c538b0ad22442c9a909b1225644b85314eb389fab6264948b693a2842b5451775ec85))))))
(k 7 21 0x2ca9282bc13c9b29c298471664945f8a10d61ccad1262864f8568812643d81d4b90b92644f87d09f2748709b30414e4ecbb95a2443351313e478438854a411e5385389d334216568f6304275390bf0853051308f4945149f1024a497))
(k 7 21 0xb52165dc2785f0de10e498970e61b24789d90b0be5788590a0e64f89f92b3366345087f2e224c42963494364a293d0da214338770fe55d6f01c4b52a60ad3f2ae1445990b29ca88c6a5215e5c4bb89f26a15ab08a314e2cc6092b2748e8cd)))))))
(br 140
(br 102
(k 6 30 0xb70a529c9893f2564793929a8f93b2ce21c4b8b382dd2f1821ec3487d34e6d4cc91d2fa4d42447523ca188729a494245610c11fc5099e23e5886796a42c5193324e24ea2917)
(br 90
(br 92
(k 6 18 0x45c9912f0e22cc60a3e50c2fc9d8c327e5acb18b351c33d5b08315c2b467a5228e9982bd170f61329794d25220d0b12521c535270c126a58c2f87f16647c978710da294508873644743394e14e2164fc870af24ca3)
(k 8 31 0x9785b82dc265174bc9f8a70f6679630e223ea68b090a22620c5998216e33d5b3160c21d51d10e49c47c5392617e6c9021b2a18b3a6a25e26c6192b10a2965b94312629c4396351c51d250cf0ad47c8b8b710a21c9396d0b729c2f48ba4a50d45033cb70c24fca392b2c624ca29021028e88726a495330ad24a2eea993922e85814e2dd2f266514439252f658ca597728ea990b27e62c939174f44bcb110b25e5185986793f0cf4bc56d272261068b861a165687f10e15a13e9794e0ea2762d93318647451ccf0811ec2146795d1a21fc278678f6aa8a6ac610222c4292723e56867a2e5b82fc588e213451c8b94526c5689332628ca185f99e2dcc10ad1b263c9f860a2e15aa387123a58c5786090a19e8585f9620e23f8871cd29))
(br 94
(k 7 25 0x710364ad0b325d2f11726ca793f30a4d445a5220c608608d9204a28569131062c5430ad27e9284287d10622ca994329a1c4618b314251c4d8ca0de5c8364948a31069389fa2e4cc2fd0b18249845c58a5224ca990b1dc49c24caf28e514a48b947c19c928a387d226154488650e22942bc2f98127a28489a162e465d2923e20c8ea5e28c6091e24a438b7)
(br 86
(k 8 25 0x1863041554bd6d2b65349e93327250c50d4712f54c2046712949cbf11744c4192508b126126609720f61720665ad69294228b322e1949c9251422649896e0ce252939172664f4b688316e50c92a8a1472fc949432c24bc928b715e4781934bcb09351665894d4a4a28930b32bc6088991e4b88f847a5e514a18ada8e12b5bc3b90644cb084f27228e398b68a28e644c5787513e24c6727e12213694a2e06923c2dc948da1cca293303b4fc498a695e25e859172724b8a286711f1dc2b91712e164329820c151c5b90b2e43049994522e1649c95d494cf017e42c4f8676fc852042d85f91f5146793d12957433c8993f23c2453512e2c46182d972172765331355c45193129c28e5f85c99e24c5193f0bf29c294488b3146304b191323c1ecaf1391dc1dd4f054d3b33e26d2f27e2bc948712c62c66093310644c53497a9e19ebb85f96629c9705fa52938328751655c49e94f26a8b89a94d514d9)
(k 5 17 0x4ac33c5c860962a389715e25ea48a396e5549c867ae228c5753306d51428c23ccf16425e4ed5311451527)))))
(br 133
(k 7 26 0x2fc11e605393265448984dcab8a71869c85397254d1f0af344bb8a5a6226eb58b0a824ac9984288f972a68bf11751c4e52707514e4dd452b42ea19e2fcc1262b08a128e2f4184b5165344a91292ae5ed550b95a42e5490598b51a2304988970fe51c4fa722e4a299f2aa23ca3)
(br 139
(k 8 29 0x5c84e49b858a525994510629c498b90750f65bcc984885fa5ea786728a296aa8aaaae6795a19ea38cd1711715944389715e1fcc295d35a53c58a621374e5490b5026aba93a63d6110629e3294128e55cc8931116678a597e19ea284e93112eaa84e9020a12b42f9471391dc9886f10621c518972cc2c24a42c88110652cc892b284a395528a3f8598910910cf12e29d2f2b4ab8a92c41025699a25228a4bcb51661669a947322334aaa922aa2cc2b5351164c44188710a5c96e23e25c498988b72c4d109b95a5cc688679372c4429490e2205771371665dc408b928a51c8f93112f274bd0bf0de6445a94723e15a5c81365c929584a48a912e25e228b11162fc6699e17e9887f0852dcc1)
(k 8 29 0x4bcc784791f33cabac2534214a4a525b8db90e16e9b88b0b729c2c23b9665bc594970b127c4d88d00608fa5486d2723d87f1163a83d0e65342dc8511e20c5a93a16e5989b11a5bc539723345f85489784e85454f23eb094d2aa50db72665b8584bba5e62ce39a72823059f12f19c2a56f04cda725213cb78b7aba678554dc26e9789d89bada5b84bc9d4cc8f84a4cf2a2609410b7535970a908b0da4dc4193a3045a88d2de19c4d97225e2c4a695d55c2c65b8978ea204ab97e1432725cccf15147ca094d2ae5395a0ab96ebb96b27625ca182dd43272304cf17e9884b89a95a6885c88f23e2444293117e304bd)))))))
(br 147
(br 76
(k 8 28 0x16e304594810891662bc6093a13a89a7a1c42051919a82859a821cc17e27ca09473325c4c289d514b08a521647c9a88d4e4102829a223e6e92f2922849289991f1264bc2350b11914641c8589d534375250fa1b4a89720368ca14e334812f2594448839612864e4498a69571134e53d08120e858a2a824cc5445b8da4e89d91f28e5946688d2821a44a959216464610538b747c578dd1a244ca909f15e3989a97282925142364ad047c932e48c88d12b27e858a310e20c42cb322645c9784e93e524254d916e284668dd2d40494ac4e5170e616a5c89f16e304838298a2aae464898c12b6254c28b31a29e85b90730a44cad85b94e10266883aa21ccbaa3e0ad47cce8691663445f89516a24c9e9130a32e535414305251ba284a48d94c458937)
(br 130
(br 108
(k 7 25 0xa181064394d06a2443289511a9c93d2aa0ae598528b913a5387709d324272254a72aa324618b309564c3e9412ce1d44187713a95a0e2322942d4950b91d4af04a97e20c5289d1263981bca728a172a18bf2324d50d10713a4b8272a292b28e5048587711a2e49509d25cc10a691f254178469121b43a87108d5842485710628c5bc9d1922d4618a914a1f4578a72164f82e5070379392e4a089529ca393f23e1dc2e4af1921b49e89713e30525)
(br 133
(k 8 21 0x1552e4a78a54e42728384490a294a70afa0e2d4b7aae122868568af1dc2ae538af0f61b409d2bcae88730c890ad1dc528ab99aa682b4a299a4b80b7a0e1f4a32e4368cd152b289e16b2ae8386d2de53c4bb1e14e2bd250448952b45392519229443897122146c096615e204868be09c95a254928892bc2993e28268810a5148e9552e4869615942a5330ee20e3695d2d2244688a510d494bf05f8b513e55c369332b4488a914629413e428970ca4c43592a63c4e8b330420e568a90e2274668b48b0a8a2d48398218228a839471a25048510629abf8a595b31e614af8a6ae215ab09472ce1c4a71071dc534a2aae1cc68caf1714951f)
(br 143
(k 8 28 0x4885bcb31921f4428b50f24e89f9260f63986094a28a338a69860e61f8bf9a23742d4a727c224a289155c2d4b905a88e8ad8f66093b24c538b31452443297e1792aa4f46087d262448a285c93d66cc09612d21f49d09d0249125e43688310a56aa23442551908c9025a96e1192ae2dcc11ba1613048914e3a812620c3c8b317729d59262a28ac9825d46491d145464515411692b63b8a2a9627e2dd510bf60d0712b0850921b5071a23749e93105e0fc4989109d20e2d93f31e3245985396a3044f9520912dc15a5b8790d2124298b310a2949d0e23746891918224ccd1550b7262a29613021e46885b96a5d43885f0ad2942b4cd1663749f8a90dd1ecaf02fcad23a2dc4f9515d525)
(k 8 24 0xb71124c42bd390ad45c9d1a217c418dd11d2e44348513b51c4e4bf04b8ee8985f9434641125b8af5844e498a4a0de5144b85f2322cc9f8af14d2ae324388974342dc5f8af26a17c9f89f4c45044f91d1664fcb8ac214a2dc4486912e4745990214331e13ca693f15e44c8c8bf11a5743891225c2f84894a2cc2bcb54f44cc8b94d0c94645a8c30892e48e8b09661665b8b2a8e17ca30b914a25c4489f3164f4a88cd494a70bf16a2e46194713e4fcb08831462dc598dd3041224fc4e96124c6e94f16e2cd07))))
(br 152
(k 8 31 0x2542743244bcd90ce192578b11165389a90e1425e88388758c29d254345284d507126504a694924a54453c57a166689996e25c5f85144a9254345b93e04aa162943297e1dc4e90722e2e4ab8aba56334648bd3043655513f51c06f10714b494bf1066c9332b250c3055f29a2ca9488b06f2742fd571254d42344d4b119230ca70d928a3252f0933344946695717e2f4a112514622c689131423049f13528a578a28652dc3345089f2950d27e5689ea3e2a44a48f8a72d46e939)
(br 134
(br 108
(br 131
(k 7 27 0x4a92525cb09494bc544599250fa2349b9622b65ac858de2aa6184a4bf24c1bca3056a5ec78214ad57c5c4aa94326ea789d0ad12a508508ee2e42c44694e09752cb796913a234be9672ca25ea6961155524ab95f29e62cc18932a24dd7f15520c2fc5390e12220cb08c106f2ca9e94311a52c9293758c244538a117c4bc2496714217ca193729e1d49290b3242b52b)
(k 8 27 0x578911721f4b18c311224c3b98510e50c58848ab6534284c911a20c4f84e84495e5448c9290961642f8670b32545c8b110627c4b94e13e5f9770aa92a1d41a85531a12f254a692e09212625425ca7534495350975a41ec910ca1cc12a18d4d0d21d84ba26095535292fc4189d0a70aaa9a5787524a2742890b252648a883393b2664d43b919554cf8370c612eb59291515a489885b0a1f425d1712f2444e8a6a6e20cb30858535552bc892e42bc4b8c296642c605451291669d88505c95e9a88356cad00ca3d8850d60ec8c8752fc4f88909524c4a4af0af1c49b95a2e42bc9d2b620c618a6992234438da15a1620f656842c9527c2548d0d61663997e09f254ada3215a10b2cc9296b2b61acab9512546f18612a498b88ee2c6518b905fac624c388a31729484fa562f42549d19220cc1))
(br 96
(k 7 24 0x650ee5a4369570b74f43e88d15a2928384497a5445452508ba928582789f2145284b87e12541c9305e93b0da4cc499572b49509517c42c6b02249527c42cad23a2dc598568b229252856ad22668c8a4933276948568d25f8589290b1524dd04595a1cca489d14620cb9)
(br 102
(k 8 22 0x4cd35584a191d0b0a3a574a28ad41c8b8538a108994e648850da2944cc9730a37429d0711d2c44f5554bc15c579330a20fc45d4314941c50d1d5442f28e93520e3c814a2dc5899d192448a126a0ee594ad8b21ec5dd612921624bd074f44f4bd0f2215590a4a5e14927a978a10f26145289995e538a4ad251450d59097a7652d172d641ca78bd46452444857aa2928b48928999692b4af24c14a448af092b12a8852864aca5544f4af5642bc978c21624885382c82c9422445894f564448acae22484b92f5a4224245611623487910721c2151d0ad24c28c648852f50b)
(k 8 24 0x49422456aa25a4a192f16541c594aaab214f2e55714f146a484aca52dc30c568692ae4bc3c88713e3745082355114a1e42f9131425f856a663445a4bd05c48908e942a49512ae53456479514688b142c5a429485a5e41ca489f1ba3442b4b15e45740b4b1292344509690f21625a42852f4cc5e8af2dc27cc924427a41ca733e53d1904aa0e2bc9a8b1a9a9482b4578a129214552489a5e9e89304494f4f45295d50c5454d0d21e428cb908d1c41ec8515d0af15d2dd490b7276ab95f26a15a27d510538af584288b9474498a785c9454bd431ba998524af14a214458b11262f45c87710e25ca8a1615112eb19610da2ccd29951224bc4a8ae89b95b594c889134a1951d1922664ed551ba15e5293519f16956cb18c95d52905b95d0ae66cb18b310625d290aa89e9784ba164ac648a78b721c166278971dc5749107724c4a45546e8d112e428b312b42c6f0b72c44d49eaae2164acb08a751442cbd41c9d))))
(br 110
(k 1 0 0x0)
(br 154
(k 6 30 0x4e8ad214a09751494e4b08ad99215ad394f47cc18b341c3993b29658cb58a310e25c2e4569690e64e4538bf2c4578a295b4bc47d2528e27c99937)
(br 142
(br 131
(k 8 28 0x16e1451824e82f46f5756f26e31ea785f14929e498609620deb5a525c44bcb587326e1bc5e9291262b4b2a7a2deab824d4f14285885afe2722745b97703594b1865943c94e3045e87b126664a68771a22b459a8a50439853a5264c29d8b29e63d1f0a710b47c3994b26e958102bb96a23e52456d0b182a28a2b4e2cc69c970de15b2328f93d2b4584539491663059903d88515aa293d2ca4e5851655744ac7304b95d0de859431269489496e2529785a9625f8a48524a91292d50b2722eea885a8fa172468cd93a2bac7849b02146bf8b310b2549584294e55c69c6f09d33487)
(k 8 26 0x10b0ad84dd5b4e4998f651c56c9719256856a82172a48ada7a2164cc5f133162599772d202b4b34e4c094910e2f42497729a8589328c22e6049d9552b52908582e50b2b49497e4dc6698250c2bd2f0a28c14cc4b93d2920af5752914545c598cd46420494985256194a18bf1172525689f0bb95e5fc5ca6e5388b845c2163788d2cc588974e4af2aa1469792b2863049d02e54b1454dca796942ca48b105f982428578bfa16958cd0568f64e89c92555c53a3e2fe304305190b92cc5393323e4dcb7))
(k 7 26 0x9995a574b292f1822f45041265797227e8b8b50da1f427e5f90a20c3b8870b929c1725f98227c8389794a6c86c8af2921244386d16a1d451493162504514c12e251c3046c8a11661c4c58c92922d4438af2de8b89fa9a1825b84bcad1cc9289f2664e453a7a47c4cc5b9071821eccd))))))))
(br 148
(k 8 35 0x4dc1422dea185b2b4298568d905e22d2f0bc95a3b92b0af19c59cb91668699e056a5e474a899739e12e339bb2564c50d2fc474a716a21c2aa15e8e9514349b8609515348c82fd132d44dca910d286959632dc2dc5f856a5e52825e3050d14e6793710e858ae8868c14bc549312165185b90b17e2e6a789315e54c688a34e40d94dd652c66351102fd4d2b6868b7149464528a712621a3649b91929269461d4b10d3245298f25658ccf0bf14d2c667a162b65485a82b5372ce67a2216e989394940a715b554574b74bc3044e8c22ce3b92b2c621c27426cc14dca5a1a29ea88b517d2a49cabe0679b2214b4a324ec9c89d29a4dca48a351c0a92dc648a313642d2f12f2bc8886c8c1494988872f42dc15e9294d4bca7a8a21a254b489baba51c5697b111214548a516a5144352537454c434a6a9e9a833d1116716a4dc588bd17ea1860a5e302a38a32169fa6645c8391f)
(br 143
(br 71
(k 1 0 0x0)
(br 131
(k 1 0 0x0)
(br 57
(k 5 16 0x6791324a9a93b2b65a8c128e4c4a596f11a4dc9e957)
(br 153
(br 136
(br 110
(k 5 14 0x2d21a29c9510cf284459491392cc55cb917a4bc448c10911fc55ccd)
(br 92
(k 7 21 0x2d45398f2562a43397b16e13a1ac149534d440a3a4fc608d90b75142dcbd2ce10a9285b8d90ea828214b715b2da549310672d40ce5aa724fc2a49c96f2962f482aae2ae6c82389b1b426cc12b45d49c9592924fcbb95330215aa88891b25342f49d0a12dd37)
(k 8 25 0xcf1592d4b493922633426cd911213e689490214ad27a679490a7334464a4a6a4e42fcc10d63642146f05f89b33ca488b2a65bc9c8f615a1f49a93217e29c7f11a15a828d109b12527aa28cd1a24ec9a90517e4988919447419ca9226464a483299a19a6888d0fe3649a9051122485a8d90f22cc608a919a2444592b1422fcbd05a9262844d89915233c15e2a48989155ccd1572a6568388ad29c1f4c11123649c88e8a719e9b869c932f48116f0ad3341d82cd1d0f61fc4c8fa4ac4985b93e0ee6484e466aca988710a72264ed050ad2242dcc113b0a75bc4996a27a152448a15242dd371571822d43f867a5e4dc9b1a207b2a42889b1261421ac978a71221d8408d10da524710372dc1c505112578688c92f49d)))
(k 8 26 0x4f48e89c90257cac95328223a5c89d24a16e18214b2b4b928224a5dc3a9490fe29d530cd20424a5ca3a1829585bade17264aae5144fa0a2722eaab90515720aa08bb90a5542dd6531e2a292892abe5642dd3b1254d4a493f44c14b4f49896f414a284f2d2214c78aba7e0b752cc088519a44c5e93f50455d2b145564b088e85ba8a20a989612a22f46e9720b9515350b95246c86ca4a13a9ca9a05395a2bca985c9191525ba3a374a2a5e20a5044e85aa72b383043b85c96e364a28a28ca2962a2335312b25248c9022a5051ba172929611354e49793229a5dd37))
(k 4 13 0xcd85ca22584a389f2625bcab93711a2745293d)))))
(br 155
(k 8 34 0xa68a6a865bc988c14744749f0a699e1d8a744c578931124fc4c8a328a4944e4145584bb99e5349893f0fa53cad14e165475132d224c338a31828595f0ad544ac8274ad1312bc1b4192625610bb96e9ea3a5641ed3f05aa3a988989456642c2328c78995d4a29514944744e97213f5c4a29691226a4b1977272b388909e95a2266088ea8a1e50d0b721a2245c88714e25c4f89fa624099e34429a6785aa62224a984fa4a434dd44410d1814948e99e3044689f1a25bc1a25ba7a54c49a2253c4a9552ba222858bba7e5145353914a95819a1d4cf2fe18c4296117234446a224fc6e8af2a628c5452b302564ae94512a294aaa9213a0ea56885856aae50c508b110e324aea4a2544c9532aa5249e8a52726c88891d2f4554b295714d2bcba8a52b22f46c94513228cb09392562728593f1baa085b8bd51d332764d497917)
(br 153
(br 103
(br 136
(k 7 22 0xab9050a75144158738e256b3866a3234e9284ba6a1025f89582155d192828c10572b4a290b2e459c13a53913232668bf5bc2b652c275431612d4ab93d4742b4cd1222fe25d450b95244491913215a2e52509d27c29cc908b09f12e5a4a48ca338a2902978ab9251724e4c39ba1b25a49893d0c61e4a288110e2241e4a11260b495a9788919219a9a93d0ad3644f4d6aae15aaf931274275490ad27ca69512c64ad0d)
(br 134
(k 7 19 0xcd29a304898b4a8615a8c8b914e59ca494115723a1e4a494d54434e5b8c157c584c90c12326c9250af24a19c428791725341192b49724a6c892b6e1193642686915e2145552559c2849d8b929aa086093a15a5b89da8a14214e578b92768e84649f5245a5570673252f)
(k 8 29 0x14e5693a1ec3b91924a19d1310e8e9410870ce3043b98131e194a0860a32a396725657c3653f27a26a4754501ec4b94f272509190ee8e96f2a6334a495f10a5b84651d4c4ab8226569552fe8e94542c15aab8d9112504b395d10a4d4958b329212529c5993123224c4394915e1ecb90850b953ca882d0924d49e95f112494329492325b869c899676644f97731a334b69712d2544a093d262464b785c95a25d3f11d28e1d83391d54c44c8c8ae13951c474a695929257d435144e45396714f55d0b4140cd1529295a6e816aa397253ca48970f22449e8cd26446442ca18a110e2744291353c9e95f27e6242dd4d1ba55cb093b1324bc81)))
(br 149
(k 3 6 0x888c128e50485919)
(br 151
(br 163
(k 5 12 0x17e928910ca27c4b9692725bc66826a11ca78bf44cb714e8e8dd)
(br 110
(k 3 5 0x92857a222b49c94f)
(br 95
(k 6 21 0x17a2e48c85149e9491723391306c92e859250c15542b4b31455345147f08d29d0d060a1a528408b92d42b4b8aae29a5b810a4f9824f4b493513229c5495116a2b4b12720972c51d)
(k 8 32 0x25c689551020a1aea53c539553123249d5756127216e44c5197b2a42cda728a8e8950b72d40f65bade05695e5945aab61ec2f945136a982dd5b226254a28fe149068a6a194a4ab61f4898468c94f51112a554cd1120f26c85c8974641fc2aa4d49e8d1142254a29665b825c9d2b42c8aa972324554a285395a234890a75044ec88a3215a554a49b21694d42dcb92aa4f42dc8912a5241665b92216ea294116f1fc8c8c91ec2b4474b72264f8364a719d0d02ca5bac28e94129221a6688914e3649c95308512226cb289f1b25a444a322645e8b52c42bc508ad16a2e45e8d9132514a50869112cc528b529e464c1050a26544ac89919219c5a8cd1b24e49a8a728aa688894542c15a6c8cd1826bca290b4940d91ed110a73245890b1022945e94d2aa27d3f))))
(k 7 32 0x21492a0a2445782f26212e338a30be0cd494b78ee0ce4497717e59c6c85f8cd1422645488b16628c8986713a4e44949721a514af8892c61fc489671928885691112e2549a94921a2a4528a11a2262598bf1b22bcaf96727c0973743749f4446497f27259c828af28e8589296221c44c2b482a4a2644890b29c41451c569728c89c91953c8e8b7))))
(k 8 29 0x5150716620ea6885b0e2bc4f87713659c53a5650c9d91126a2a6a396d13f44ca782cc950a32222cca79490a3274282958a291a50ca399d2fa5644394f27e8384e9825c96d45c508ad05c95a22e41c4fc4d4cf2a631654d0708a35a575450cf27c45caf2b445c590a5614a4a4a28ea7842c8f5540735149f94f1464a841d5b14a19cb94142d48b91312e1c4538a55bc2bc651a317229c8102545ca0e25c6093b16a27c67a0a2bc95a9a8c814e604a59631322a55322e1cd0514f5acab95f01743888f09a2fc48a0e4fcb598914627c618b1465472b222e9594d142234b089d2262b488a7a2c297931))))))))))
(k 1 0 0x0))))))))),
(br 132
(br 98
(br 67
(br 135
(k 7 31 0x51060a5a46c919892aa4cca8896a62226b295d53c418a78ab1465cc652c259c2829691b22e2d45484d2ce5fcb997e4640d21b41f86113a4648b93b1825fa7a25aa2898a4a16a2ac548832e64f4751055c423c226a78be29e369671312fcd509928a4e43a8d515645c9e9651273049305f9aa4ec89051b0a2a44cc6d2925bc93a220a323c23c5106a10c2f8831820be558ee13d4fc6089d10649c4a8b924a48c5b8a34741945b899232678e1)
(br 139
(k 6 21 0x264b52b64f44e93f1114542748d0a6132282379062225f88a9263043a8d523a1b22ba898aea5a1d44b539115444234bf11124c254cb0658d553c4b47f13cab13f2465c84e91e28c2223a91523a354a9)
(br 147
(k 7 19 0x414415232623044485c91a0172265450502f48c4494725a4185b99e10649833ca395107e48c24c6b414a195220a0de889492762257f0a925a8c84c8831c2474888750992444a86b11a1b4678891822f89f93d11927e958898fe2326589ea9e2460f64193e5044549e87b23232c2359b13548c891c213e32cc12d4274829762463b84f8a9172364a396717624c9994f0be48ca3)
(br 159
(br 101
(k 5 19 0xa091d2ba45453c3ca4617c3d86d27a4b43288e98222c478911322e4246348992d44ac83)
(k 8 29 0x13106089897210654a564941ad4f0be2d84e8a7a5ab0846aa212a19e41ace13a0be9696a224414899251aa2985aa362ac524a09312a25f8609412a25844485f26a46c91967122354548a31561f93d0bf56c4c53302924f91d304478630b21b44891a1e418499112254474b713b2745d82fd1b5fc2ac5f97f0d453c2352b2d422a0ca9888f2368995116e5e4aa96d2c24749988954c234cf1462369e8d21854b44b52b2c25c4929732465449e95950c708b28548bf1ec1748906b1b420d452a212a46896a6a2e4a485f86b2665051d1314ec6748ea3624a1051ec9198325a9588f2f2292b79310dabe836a7a2362f84a859d254ac5f97f09912b5fd051055244c4a4a36106518b70bf13e4789590526a6749e9450be5ca2a26a1cc968595052a51304188a4745193d0ae1ec4f8650d2264cf1330bf4b42fd1b2fe0fc2d84ea0a112899768882349192d0c61343e8bb0da2445c85344c44c83266274d9))
(k 7 25 0x51c4c455a6a56c4d46f14f2569185f92b59c5757112b24a4f4998952a61bc559355644b5431475044acd50d50bf4544648f24c2d451ca0a0a1054ec8d1aa2ad1301dca7ada24c6a895a5a256ae8c110533c9ea8e246a0a9212353c5c97f11e4f45187725a6c844ccf17e2ac5190617e1352fd2b07e5045bd130ea13ca98d52661bd5705499e226276469826144ad15262272919770833642fd5746c708478a94742ca54a221464f8cb)))))
(br 112
(k 1 0 0x0)
(br 92
(br 130
(k 8 21 0x2de24a4ac8e90f2e61525bd2353c49423523222538549962d432c6510611e29c4aa36304504a3aae19e1dcbc9612ce27c5e4d914e17c9d828cc14f44f52514f51c87853a46938a395d23a5249c822a7a56cb992345443c9196f15f0c11b22f4519064cca38cf29e22a2368899f05b53c6c91e9582be4193e938a793128e3048a823d2b5dd730d92e232899b1e4f42f89891556cb1a7e1225045e8ada625e4aa95724e19e23d4709d12ac6898aa627e444a08ba0bd33c2891a11a1a8308915744c465a2a1260b64f8b730513)
(k 8 28 0x7712b11a2a4bd095a462ed730bd03ba4637624d2b4d4588308b149428c5a95b176b9afa2e62d4a393323645c9394f09a3643b955126298a0b1a2824e8a2841a468889f94f4744c4478cf2be56c6085f19614ca283a0da11a9191d1044c4a391724eb0850d2323a364ad93314645c9394717624c6511117a365072ba0b641d3d0bd28a0c28e89112a604278731521d45d8b712628cae8f20da274544839322a441d6f12a23a998b128e0911068e8b10e258d5b1762e65189e95b234444308770d6544a39172364cc9789ea62524388a38b655411d1bc51494658191071b4418b123c1845894144c189262a09512c2a2898a4a17caa86b1222343b8d910632c388f22225aa1e08309523498a224d48987725e2c4ae94727a41d15))
(br 52
(br 177
(br 95
(k 7 17 0x12d2ce46c9d898a1e47457449a0e22441d23139246ab8538c21054c460a7a20e4bd7f13d2469f8235311072464c88f0e64fc4497a27641c8784491e1344f84d49f1cc11e3983729e49841c9987a5388e8932ec13c7113b55c27298a4625e464610aea6241ca19552ae64c49a2ead88783c93145c3087314748c48c512de2ed49)
(k 8 30 0x5ccb706d4bd4c51923a5845bc8c93948ca889113925e1fc3589156c9a8538f61b49f89d19e24c3a8d508395b29250c89a5a6542625eaca464a8861189244449710a31232de53a6a17a41d0f04f26a888539611221fc458771261ac449490bd274a1a3a468a093523a444ad85ba1e9e8519134144c4208ca1052f45b9960bd25e56c9191d1072869d9491262329686107b244791122749f97607f1223587307624cb39432b644c3d8a317632c9f089226608b102f1931268c95111612d48c4f91144c4c50f2922466582264445f262a7a7e1964fd43098a9e50c5188991624cb11235cc17c4586b1944e8144bd23a2342ec9d21e44897846a5a46c8b93328622c9196128a47448cb13044fc60a7a0be21e448879823b9560969622a29a89913c2393f0a709941cbb0a74f449ccb091962514234b6a6a9c84b50727a48ca38e62461ec6093d414b5))
(br 188
(br 130
(k 5 14 0x29212352467aa22b648c4fa6a2269691d1514542353d09d444184791272544aca3ac22c22f519)
(k 8 34 0x1dd2d454a899d20e134b689127a1820a39152ac8d0b52443b84694616a5d88f11129d2d27a2aa4a8608ba25a3d8792a29a88928a0452d4b11111114fcad97e12d2d49399f236364b09512b64544881d32a514c48890f25645fb0a059489a0e2dcc12a29a879302114a496128a5649eaba26a22a968fa22a4e88a9132366a8aeae21154b44e891474234bd19e0b993f17a9a93b12a51c889652345882449396f2724687916a2b25889aa92664454d530a222b296117a968588168bd22a4d495112544450c11b251c2a9610f2594a28b11aa2e85e8305151769a89f12a2c4b28fa12d4449d11516a515710ab1622fc468c4ac22451d48c1228e88eac20fa2552d11a4549e9812a22f51905f8b7156554a8a0e2c45a96d10632c4494511d234b88bd12a0712c54922223a4445e93b4f449c544bd44c2c45e99e3050f))
(br 199
(br 45
(k 7 17 0xb523259ca994723a4b43c865a0a234274bf21e4ec6786088a89d94f4b41ed6f2a24f4368cf4442ec8e9712de2fcbd1aa83898882a928d84452d2aa234828b513a1b4514891314542245a9623045cd47091acaa78aea3233d13)
(br 34
(k 7 27 0xb51070658cf24e465854f4a898933258817ec2a7aac91516544c5184d0fa2742d45903fb0a3785f8da2b20f624c449192721746596a4a8ae89d17628c8a91935427c8f058a5a5e85e8f2156156898b522a24e4e8510da1dc6788f1468285f88890f27c41ca31962f51d)
(k 8 28 0x4a8bf0b211108d1249527a104c48bf11116432a5a15416e4887a20a5a8a489a5643d8cf0ba3044484a8fa11a1aa4aaba0ee28c678650d632c4990f1762dc184b897a3045584997e11aa1843c6d41c2f4890e21124a8414bd28a2ec558791266a84a8f64e88886c83d1111646a87d2e25744e8e21e4a283087b2f41222d45187d13a38a0a4c84a84d16a5884a8c117a8e91915717e1846594315d53c1e51324e46c4b4479450da2c4aca321aa4483696a0414b51511917ab88b59432ce54c4e86ca261945a8890a749c9d9712a24cc8d9494442fd1d16f1aa234aa8988e253c4f9890bf4448e89c9620da39846a4e156465150ab32c4449696a9184748d33c2d49683897e6089689da0e52433c9d1312f4588658ee28ab38930cb4f424cbf0954750f0bd28e5bc8a9192c25449e9330ee29c1829997e33c2de53ace09f48d270bf43c53ccb4142f)))
(br 78
(k 8 20 0x3649694e0965f896a8617e228359260ab12ccb04bccb5dcc10bbaba30841c4b4441b4ae9051962689785dc6148c12c6d27e0c2678cb0fe1ec449432f412612d851aa444b88cb1c43262dd7709c89656c714ac2669697125e5749e8bd0bd4748285d8cb43c8d85f9154ac8882d5151c53b05e8ab41c9587b11250c4144f96a4a8445051161fc4988d08d1ac29d4306616c4485a9961969585b88920e3543b86117a474a392f25441c9ea1e1952712d0330de48ca70bd2545d85b0ca02329cab1272d429cbf1234ac6083052d1c424e5386121e5748d91d12a23d050a70a74149f8bb0b62d45590f1123045f8454f427a8783d8c1414a295d1aa65a9e1510f256c4986f2de2546d0c20c28a8bb0411941b43292211e0c8a290f2244445e95616e678468951c422c5b94530513)
(br 56
(br 221
(k 7 23 0x11a828a71622222e8235352fc3e85f93d13c29d2713d2ec2a8889052a22445387d1112348393b10543cb515920a28c5585f28e1dcae97310529c5751315945c6788f20e4bd1506a95b2e620a9c9152763648d48c1562649898108a8882ed112549c95d2925646a898a0a11a254b50fa11322a49d353040b4b10b723c05e9f8a712651c5195f11e4185888f2463052f05f2465f89891143d2d)
(k 8 30 0x4e495111244a89711aa09ad296d2ba14e2449795b0a21cc9f8830ca4ac478a309694e8389a93214e4f89a96e34a2c882a1e33c8d0950ca5d84682d091134bf088a5a0d5614ae8910f44a9712a22a85b8551744d448912246414968bf2b23e84b44a8cf2aa2243297174541027c8d2262ac9398130ae88310b22aa9e9591121f4ae94909a6085959113d544879231124549c85d1820c4ac9050fa264c08e8911524415411351140eae884511207a4c90731a29d852e225a444952da5a84f43d2626941cc9393134a304c4aaa504c693912d454a896d2e21f4a485faba0fa0484d095354b1))
(k 8 25 0x9f22e49c4688b28e50c48c20d1921e5b8958d624c234b693d2d453c4f86d0f6224498cb23c2dccf17611e53ca305592a1e4918930e62ec4f4b50b72f4a8849a768382622f9565441fc4991a4648784a96a20c6788f44c11a8991b27632c4182248d2d4918a321e6085597e2764fc9185f22e44ca78919192ac4b52706d11624c4f849a8e5a841a1e24e46455a7a33cb10588d9264988c11125c43047d07d24c225850b15740e87907d07d59495095906096a7e16487a264749e95623c8d05b8ab48c20ab292a5e85b99e020c910faae8952c45e95103d5042f4310914144f4988c21626085d1054542f4829aa0bb4f48a92b19624c4a8b74441d428895062aa84f8b11342b64f8608be32c5b8830f28e88a0bd17647889156234415270ee518244a08c106222aa48588fa9e88d12a5142696ad28a7))))))
(br 57
(br 177
(k 8 32 0x15b2465749c95326a4746c91113e4fc112919691822a29895d30a2de9a89f2aa12353cada5a2de156a386d2a63044889311e6c82f88d4442c43b14f2d217a918c113e4b51944cb08a39234cc17a5590f16e1e46c9511262a444c8f11c61444d0f1b21ec6094923a5bcc39335fc4c55727605e27c8788f17a2ec548478f2474b092327697817a8793f25e4446c87b23c8e93b266b3824c3e81d2ac3288e9124644a8910a923c4587b20a1b46099608d11287a7a141262494a918222c4888913243c5b8a327a2c4cf13f16544c6d4890f64f44fd2328e5a84c444a1e4fc9e92313e2d5270449392ae1fcab18259c918ee0b716a4690f2e225a589592225bca28a909f9323c8d52a211a9ea0e0bd2c44f82f44887b2da2ac8d12d18241c711052d4494352924985e95216a53c5b0911dcbf)
(br 188
(br 45
(k 6 16 0x1231c44ad4921e1829e96d0a66cc2a5270712244d51913f4944fc95044a7e51c2252720c2dccb1111511625e8932ba4b460849a2a06f2a4cf0a941d13)
(k 8 28 0x11327e17a30409246a7e4545a95633c8387b11e2ec5b84794627c56c8a824a6a1d4378cf0ca498588899161ec5d8b714641c5f86f10623c5517117a184a484aa3a1bc9a9050c44745e8aaa6a448b895d58412a608bd1126c85e88d2aa4144f8b52923641dc5a9590c64fc65a6a584510cb17e23c4f9351aa144829610c224ca901485116a2349e9624146caa227e12a8792d0b1154679072e25245a851444146a88a91165948e8893420bc968b53025c44a8f220a2fc448a90a92c46595916a22a3e86093b0774d52d0a907e5c4a8a4615628c4792520e1343e8bb21e6c811a4a9074b5111114f4188e2135234910bd1b111317c4495123225a9e89699617e608b299e16a8396245432c4987715611a6093d0ba9a89292d3224549a87532a5643912b0726243ca0a0bd2acd91194742342ba48a3a4e42e93d17ab089a85a92a28c828d944445))
(br 199
(br 34
(k 7 20 0x10f08ca3a454989250cb43c9fa5e5acaa88ea0a27e53d2313f0bd2fd1118726667865aae21e4cc9185face4fd47051d313542241b4ae91a588b5131414ac88298211a88a2619e1969989f8be3648888997625eb7882ace27eab8224ab16e27c478d625e3b86596a1564645b0ab51c33d0f54c2328296129e4745193d0ee1e45aa4e0a32341d4468de17e588589aa26421e8896a2ac5452313b56507)
(k 8 29 0x6b364888b10ee1626587f1264742c48391a2265d88a8892a41bc6d10727c518cf0b120a47848d310d520a558f21762645589320a5a83791320a6085885f11e2d43b93359c24c5e84fafe5f82684ec9f11e11c1984f2a622c559272461dcb10ab254448bb1222dc234a312d56424ca903126444cd904689a5a8468f221e6584f88d1472fc268d90ee49c658a3414710224ab11a414444bd0fe3651323a4644fd0f0ee24c9d883aa249c0ee9d88f4549e8939962da246a78a7a3243c9397f2ce1dcb093d0f64b5470932fc5b))
(br 210
(k 8 25 0x154991b21dc8385d1822fc174b109a2444482e87d2541dc6ca460791349e8d907a3284c85d4445a85584d17e4fc4b50735a2dc888b50ab3648d0bf0bf4b4828cf0be30e6145485897a478468bd1269585e91320c41428c67a5a9184a88992b2c29693122a5b48e846a7a888678ee2ba4ec96a4e0a94bccb09911a5a8978aaa4a48c8a90513f474ab097a56414418a3364262a79252de54497888ac22625f8a78ee4644ed3d13d54c24ccf11111a2f489067a828ea1e12617e4688e89a4645a8ab08d1563b95111125a2643b9311568a8969aa1466c896a468388a11225a2ca9188916e1ac2b93923a4c54f0510ca17a4495324a87865ac22268c8899062769e889a2a1dc17cbf13d13e9389f84488d2ac4795329e28c2649f126958658f614f2a45899e1492624f53f22a44cc109527a1f48a8891aa2e24687923a364234c10b749c5a8bf41c5b)
(br 56
(k 8 21 0x1564ec8d08d4444995d06d24a878b690f1522ac7d196058a7e51cab1112fc4448d26a17e4884690727e608b29074c42fd3307f49c444a3a1e9689685ba463c8b29114f42c44449f1124d40d62d91a2444c96a1564ec20d3f08d2dc5f84d046a7e88854a6617e3b84fa4e11e5188896a24e9e8cf1968288893b058a4a5f8224932ac24c4f45b4544f45fa9227a2c43f10713443c9e9b205b1b24148d48c52423d3d08d2c4368bb1463b8a910501793d16c26907444b5141222414cb16f14f0860a6288cb0be2fd3f13f43c49d8b095594624a38f624e6085252b17e9189fab62b69789f9312b6454939235ec5253502faca1ac368c112b4546c8a7a1e4bd1309d87e4d42793924e48c9794129e264ad8d50b115453d311b24f5074b5d1)
(k 7 20 0x23c4c85f10643c1f86f17628c5a84a95629e3b85a996132938558b2a5a23465d0f06f23c36896a2220c4992744c4fc5a8b3a7624c1950f0f64f84a8a311259c6c84fa9e24c6598211353cc293d2c24444490f18249c5186b0ee20c44cb12ce678a390f2fc1e4878951191bc4b4ab2462fd07))))))
(br 62
(br 130
(k 7 18 0xb5256264518ab12d2fc2acbd1261dc48ca708312b16c5584e97e44c4985197a2d5471470a34ac8d853a2627c4f0a705128e899762c64cc898610e217aa091d27627cb88912a46589596117a0f66c8cf0be544364a70958fe9e8af9414ec11c770a716e2d4cb1132a2918a39312664f4bc8932c62d44f8611221ac3b9150a74ed1949c2ac5b8bf0bb48c2dc6d16a28cb78a909333d0f)
(br 135
(k 7 20 0xcf0a3952145311b224c144548548c2978b2a2e2825f58114f4cc53c8d04695d4bc839195bc20eb88cb292918b789ea8220e918cf0a920e988229220d95048d054a62b08549829688392d0389324f46c8770a2a09760cb5044191349c4b417a5fa6248c2f48919e27438a4a16f12a514b10832a4750a79075144e83d13e3642785d92624a6592324e6a82784a9525242448f0ee20c9993d17620e309271b218265854a4a2751d)
(br 140
(k 8 23 0x5891d1562fc5e8d50ee4942ca5885d88a2a44f55915b494b0861122304614aea2a19ea288a9aa5c42f5230b14758f17115d13b2a4a893d30a194b885497a2ac494932c49a860a2a354c086a9761857908eb1e2a2bc8c11226c82461146aa624bc2797a1ec4f89327a13e1325497e092468469222c413cc105f9354b43d0c216e0c2469b21625a891a4eb18254a31522265592d13b2c44f4b513b226418548c21074f496a4e0c25f84553b25a33d251073645b)
(k 8 28 0x388bb17a4aca28d90ee4ec4f44506a92617ca492b0afa5e45c8393f2c42689f15211d5049e97a5f8b1a4e24e1e4289613025645e9410ea11a11a838cf2562dd6f1321c4a393d2624cc17e56cb9981266538b71821d42fcb10b15bc65a2e20e234ab0bf2a413c9396a08e2c4ac8b527a1064889905b58498a2a22a5da5a0ab2f45a88922a49c3b85056324e20cb397929c678d946c1628a81b4468ab2c5470f22242fa5fa625c44b53f0b154c5453513f46c8e85896a33c93a4a2ca4b42645b0965e4b78c127624c2782793523416ccf15249c2f5470a73644d55124a1622351544c41c8992724a2628a88312a1b48e8cf0f63046c8b51964e817ccb0898ca4c42f45b8a94ac8d906106a1846a9e1162a4790329069384f9b21474acad946156116938a3196274549151065383082791a83851d151dc1dca48a927e2ac2ac12ca92f44f97e0a72f4478448ee4fc9d8a31b249c4897626a0b6588cb2d523))))
(k 8 26 0x2be13c898bf12a0ea5d8538c22a42dc3d20a23c1b4cb0bb08d096aba3185522211a8986d1112fc478bb15d19e4e41f8931e4a708d2dc234c109f2541d41648d28c41c3695221e6581f96a38829c5f83b89322227c7116e4743d8a3182468ae962162189451520a90ea388264988e2c8854b1e4742fcb11825842c83224c8c11c5494b44a8288da268418b102d2d44d48d04d164368ae87b2fc2d49512b162518414b504b2fc4a8468b112a4184faf211e51a2a13e234588c220a24c5a91921e1e446898a7a9c889907107444ae8790ee54427cbf2ec17e4f8b13542fc4aca31892dd1d0b512d44c6595d20e20a33c8c90743c2ecbf10f474a8952228539132462642986311643c4783b8de194264bb08a28c678890f617e6083796e1763c8468d5474414959130f624c878d517e4188296a0f26586a8b72549d)))))))
(br 106
(br 108
(br 94
(k 7 21 0x246538514970fe3e9352d25042a8a390615639850c908991462752323244c8d2ba0b392e8c95d26a2645189d0e69383f94f0de22c978732425352d12d12a57817c578b12549085525e958418894fc1cc1cc92a5a2ec1a4468812821cc4c89d0fe18c2392e2249f91323c1dc4b849c9d94159ca70a6104b4853ab61ac4189f91e8288989523287818450c9711a53ca709092e96846aba0fa9385392625a5b4ae94111a4c87913a43d07)
(br 88
(k 6 15 0x8792e0fa1a47f07d0e625a4ac9708f454978bb1968c94f08ca5a1fca495614327e34a4e13a578918ab2445245509711923c63)
(br 131
(k 5 18 0x14d09113a96890a8a464464468fa25a2a8969065384e9122c6a08a1a3a4548785b0ca0fa3c873)
(k 8 26 0x11715e2743e80e2b18968ee4b84f0a22443094e15e828aea2602688f2549715e574a491314313d6f098a264943d88111e3984b89d196484a8896a6250c2885b0e621c898650f22452722a12d2acbb11909549c4b93e2862bc2392f2aa584908810f624ca889f28249c2a87d23241447a5608f2bc4c48a8972c255a7e0ee2744986b0ca1022f89113e144a88970cb2ad0f08d15e18c2787322a1442d8650f227c5d8ab27e04ba324a89123ca308d1562048a85128a474a094d0ca1f447879176448348730fe154908710a24545390612a02d50c4e94711a558274968ee2bc30881097244a090512d104a706f0e649c8a89312e5449089d0f6958538772564fca18650f22747d0a726a2985393e25a49d0f02787322a968610de27c1fd0512e4785389513e21c3e89d20c43c29d232242464b88f2ec1569594f28c99))))
(br 138
(br 130
(k 5 11 0x5384653116157c990a72a4958489ae2745755102bd672464b4a713f44d271311272d4cb)
(br 140
(k 8 22 0x690b52bc22d0d0de27c468538930fa434990aa1cc2bcd70550da4786b92e12655829caf09308d4ec998e6548399760d21c454a5a11a5b486b0207313b2349332e1ae5886ba5a17c519811762de604ab0bb2fc2a48702d91224c8996a1132c44c8fa08d16ca687116a28c3e8409622acaf51c1cc435430692ce9d8408fa64ca293526254d070730fa0aa4b8af15628c4388d0923b83781b4b51c45488725624644a4e0930732c45aa5e16a3487b13e25e5788695621ccb)
(k 8 24 0x11a1625a8c651c25c4d06355c10d4321a4d4a484c49d45c2752b11e13b24c8916f1574eccb91b3024cc118a1a2e524499322d22ac55176176488a68c3a4a4344187d0ee46c2752b13b2d49a8551ae524370a395e35cb793317c2744c88d16a20ca48891769f81f4931ae8384eca3848a5e2ae98a8645c29c929524fc2a424c5332c9984ba4e122156a18bb15e57c2bca75844eca99472be9584896d1326042689c9b528e9881d24a1949590d2342342f8af2044cc6046b8734bc9895923a0820beafa2e2be9d92b2fc09f2648d0e622c518b11761ae4cc9d87110e548af92247820c650da235354b40eea4853a8611a8985b099113274831612ec5183b9561131dc939620d2b789f27e0824d48f14319423d2b0b54ec2641dcb113e2748912d1ae544a90a187f1dc448991220fc4f91727e4d45a88d2fc1f42a52b21a04335d4313f1fcc5855a264ec4fc5f14316a348b4a6a16f25d2732d23)))
(br 153
(br 101
(k 7 24 0x8c85fd191514349729259c9692b149534a785f2621ec5053f097126aa83f95f081464bf0539524651704ba325352706b94e524488a924e224b38650f24fc5f853a9e9189892d17e2d42ac54a325a42597f21a17c4c47d43c1ec8795e29a0c25bc7f0b526248d191234e44b495919102156359523129396215645c4652f24e4fd3513117e25d05)
(br 107
(k 7 26 0x11d21a5149294f29a5396b0971344c4692ae23c958712b61b44a87927e162aa84b898a322bca794d0f22ac3993f11623295a5a0974b49d0ad9a32421fccb8ab29e2b62184b12a5e8730a64fc4ea4612e4c4bf96f27e4ac4d4ab0f2504aa8af5242f41f44089d2c4378911562bc448870e65f83085f8e22ac989490de1e4478950bd25a5385f91a25a4e83995e28c11e8c95249c93)
(br 95
(k 7 22 0x211844b82f54326214c5346307615ead83093129a9c94e0a72346b09715150d1716f5a42d48704097a4847303f94e4943990f2d6264288af2aa55853922262184b49764ac1a456c7b17625e318ab097224ab89127623c4387321ebf85349313225c448910bb0c23483e87124a878bf89115e0f9621765a446858afe9f8d492d21e5444e44ba4a48c5553b2562249d)
(k 8 26 0x1c48294e2bc4991d25a2628793553c8682465e91a2ec3c8b51565dc5781fd2368c53c9325a8c84c54f61413a0d253985176a797715e11c1187916a2ac2f08ca62b48a2a86098881126a18a9464a489525a43c4887310e4b850412eb18930f64c4308bb1524b457a324eca708e953276879230791ac9a8b515617d4f56c2741f4a75341225d8ca05a94e4b5190fa2ac32962048c4788b2ae9792e4c4a387113a15428e91a7645c4894e11a8787905f2ac3591206e156a38a924e2621bcaf0e621c8b8650f21528787d14c25451c8f4ac494958bb12e2c53f))))
(br 93
(k 8 27 0x11241c3496217e4c8a30588c2478911512a414c58a2620a2ac950a88972c4a19130952ac7707111351c9d23a17e50c23d0f4b425a488388fa28e9d834a0e1bc5494e016a53912a68fa1a453cb79651462a4b389913a44d230f223247853a5a13a82844d1943cb4847a7e0fe4a9072f42c424c8c91d1022444c95f26a5f89d08789d41c5592a0694b52309192f2f65bd072825949697f2a621ca393f50c2ac2752d0fe8981d46904c8d21f53b29c09a4a95206124c5f90d1461f45a93f24654c4e9120611f42a8812d25049680b29e11c1f4449564fc3791320a43c3c88f1621cc4983c94620a1ec559522741e4952f55b)
(br 67
(k 1 0 0x0)
(br 88
(br 168
(k 8 27 0x3a81fc4f8a31328c88c8e24343a94935c2f43a8d229a248268aa0e6a086591955414865a1e5740aa549560831b45d0d72824e82e9222bc18c5586b8e65742790f11249c2a8fa08ba324bd4d23653ca296b25656cc093f0cb24e4ec4fa460da13a65aaa232839491392568684f8af25e4fd531191128796a12625c9594f1120e28c85523c24a534a085f2925549721a4ec25c7307112443d5d0711741a49d08f2bc0ee39898aba0d47d1c326248d4310d0da2ac4b82911924c4f96906d1c44e8c20ee9c88d90d244bf)
(k 8 21 0x9881dca1b02918aea5e4ec48d1314f46c604b51b74ac1fc50d235bcc9891a7212529a4c48b8370be4b49792e0da9c89ca7625435c611231f41c4af4642749113f09732e4ac9f9ae48ca791315e9384b8bf10659c9794f15616a8993f0bf22623d23145504730134bf24c418ab11e28c4b85fa5a2748695d1132544895f43c23c9180966b91e4b84b52b4fc464ab02f44c24cb528657c2ac968fe14ea7848cd729e2ac9f86e09729c5511343c20d3b1222bca9))
(k 8 24 0xd60891324b8fa11248c8295f29e3b91313a1469384c8be0fa2047f04f4ec464828bf0be2ac9d87a23217ca08312a255c208a32ca52455a720899124689923223c828c207d25c9504d4b41266b8951c46049c96a126488464a4a462449093108690548c4991b22e50c9732e2f2c088293a12e388cba6a49cae83a93b16a244908bf25e968d217729a4b4b08b52921d4a79132b66b83309797a918892821ec9d9052a413135c40a5a61cae9932ae54444854a9224e3b9132364ed5509311917e49c7b2362d4af)))))))
(br 94
(br 108
(k 8 28 0x15e2049292a1ec2784b8691fc2550f13f4144187502bc3fa264a91d27a1563b8830f6469270c61355048c85f21e5b84a8b72ec2344b4828630f6484a195e4c83988ca5a1a4a296212a1ac9329a1124e89f9461131cc9887b15407728c5b92f4ac458bb21e2bc25a4684f09618c328930d65c43a8bb16225c41a263e856c9513a2c5071351622042564b90f11a3e8890ea0fa26a2c43d8d24a832932095a5a4b96e12a4e81b48d12a494af09a95e56c4ba0a4780ee9695131e054a494d20e5149715612e9284185853126a96a322a212aa0949232444a691a09526a968ab0be2a81a87d4844e83ea7a13a2423ea3a26a494af11925a2263e88f0c219ea787b2be2bc234192824449aa0a53824ccf12748c1269394e13cad8732a223a4150f20e50cb9)
(br 103
(br 131
(k 7 20 0x1f40ca23244c5b8fa4bc50535119134bb1062929389a9271841fca92725089d093514194899490c64e444cb72da28c9a8931622745491e0ea23249c4f5351f4b189d29c16e28c938fa1dc49c9a94e23c9c91a2825e42469aaca514868a2a1e4f4b9)
(br 137
(k 8 29 0xa88aa5497924251cae9392220a92342097d2e612c3a8834948f0b71ac464530731dc51d0d03991923cb11192ec264b908f24c4e84184654d1f4a708905ca4a3ba1e11b1f4939510ea48c12e2ec53a6a4fd6307d43c58d8f13507d43cc6af2274908450bb15225c538752425b4550b9a4a51c91a9a09aa822347d43448c8f28426a478a117629c499190d649d6f06505714e53c5d8b70ee24c909112621e47528a264478110b70e411e549620fa9389d4b42645b88321e0e6478be25a2da25ca116229cae97124e504328a2a323489296f11a29c318b92bc05b1a49711a11a5485497205e538b292617223c5b93a0b749c538be30a878a0869262304308812c21dc418e62bd05)
(br 135
(k 1 0 0x0)
(br 65
(k 6 20 0x20a2564f43a86549c2a9231234bc4bd4d12762c4fd732422244e848d272e412e9597b24e5344e8b925ea38b793b5fc25625ab624e2f873)
(k 8 32 0x49c31e594bca325d48d1792468289c8ee2462e454c538c110218448c2f13a828b188e57448d4d23a4344153d0b60de0e69195d2e62ed2d11d07348d3f09ca661853b03b346938469272669a88294550435a4686a0b12824e45397323c0f4b928a1643b89d0d22bc1a8bb0a69782c48f28212c1a89d0a61543b8828d2105494b946c2e4478b11d54f048c8f0ee1a4a08732348902581d52318c2f94e1a496834a4e2dc3f8551274f44d50d08294e155192842c6a783991e4146b092a4646411e4e8352b61342a47b2324d45093d0be1843fa0a20a4992d14608f34a514969525e43f8b113217c3b89306b2847d0b949c2848915e95811a124368550de5844091153c2583d2821a49685f04d414508509764786b13a2bc938939723289a9250ee61c828ad9b34ccc592323655c9f9270e622497)))))
(br 93
(br 52
(k 7 18 0x20e9a93b0de4c4232538b512d09a8394928a9784c9431432769a8a32329189d8b1a4623883a7e2de25a9f94f27a1dc3793315b0a74d49e93b4bd1d12346c41c16a2750723aa093313548c3793f49c56c4ec9ea0e8785a91928648c9990f2dc2a613f58c909414d55b1122dc4e87724e89844ca112e224229310f25744e9432322824f4b554422c4b98526227456ca721e1dc59d5f0a723d05)
(k 8 31 0x4d492912081246898510ea5082f96a0be1a84308f24a358508ab1dc3d81fc37840a3218c988a90ce26429a5e15c5889aa8205729d6703aa6ab788c89e2de29c5f0f61534bcb506f27617ca0abe26a50527058a4a878085414fc1ec538a3162478fa26a24690891a8683810283887a5e22435ab626a3b847a7e25eb489aa822dc93853a868e82848388b1261ec44d210b225ca1853a62b281107d1d40fa3a9021421e84c952142588ad96a2752d153097246508a713a4743da0a14e20e1d43b88f12e0531fd4721e509050790811622a8612be46c44d3f266558839352d44b44b90f49c10f44c8e87b2be3e835a0e1620c2838810f61e47f2660fc47896057144b713a4a84649705096a839691074b4929451431942253b0974cc25c750f61425891b28e4fc4791107d43c2c93112d28a40829c838b722249c5a83b15422943242494449320ca43c6120a2753d))
(br 88
(br 158
(k 8 26 0xa185ed171594cc9d93f2c664c608552deaf95128a12e888a381ba5e53c9d94d49425e4bad22ca45d5d08f1cc8e91b09791b0fe5aa8220e16a5fa1e25a0a75045049725659c8b883a1e5a8af1722569288ba7e938a293120e0d40c88927220c5048396906e534b507d1ae608bf86306932c9693949c634a2ada0c6ad8bd8a88979ae51c6d0fa0cad283128a4b4ae836b629284684f10247a321a1282304b9981594be96d02a154889512364743a92721e308e1)
(br 153
(k 8 26 0xbf12d0118326b92e32c2354f2824c49589293a24a2789587a5d425c95b2624aa685f8c208d494450afa4a4654506952525d431c211a2d446545022a4a3296b2821968784691e5d44948d97e21e4956514f1d41ae5f8e12744fd2b2a44944fd23092abe5ed6512d1dc449412da24a5f949125534495431c2c086b82fd43119494a78b958c3289d25653470a3a28e304495232869c8b795f1896040d65f92e13ac28531964ac25c91ab62569c8a0a8630408a31a320a192eb29194b457c8ca1e868a092321e4c527)
(br 142
(k 1 0 0x0)
(br 162
(k 6 23 0xa689ca4628ca992b1130e45596925e5044950f2d64fd470a325a56c879130971463994930a4ac25c6093135a5351910f2765249591314e464af11221e889652825486910f1545c96f20e0e623c9c96b25e86943)
(br 42
(k 5 13 0x732de8b92325650cae8a919549c28246943152ba84aa7629e878e1)
(br 163
(k 8 28 0x4b83f8e65f45c85f2fe2c69897511e2bc9d95f15f4e453d1b173524a993f13a27e46d2b24e1755245ac91a9e0e695897aa614e548e1997464494959531254bc9d96f0be1d48f02491e4a82a52b2b29f8b291916a5249f94d45d2d02568c92e644afa4a4ec5389527e5244957512d4e4ad8a795611925c55975284caaba04b48d494a4a5e2369587728624a4e4a485f0c658ca697f4fc4ac6114f5cc9d9310a905114eb19932a250c8d8c7a7255c3094d27e5bc4e86948c5ecc39932ae5449c95d0b6534b791b5d4574b90465254bc959752ba57d9522e5f8ae8ac92a56c5f8a72865b5690898a108d2544fc6248c85f27248cb9afa5448d97e275250449192fc8995f15f20c4e94d2deb2847aea232348ad9728789892324e2a49597d50423456d5f2a253423cb69512929189192b64c48c57d934944b46321e24629a9c96f2b64ac47a32868e1)
(k 6 26 0x50d191724344ea4a5bcaf99d17e5248894f25655c69d3f039a5e918a1aea2a69c886ae64eca089192b45c2a69793f10d43ca087e1524e49596924e8d8b29a72a65a531)))))))
(br 153
(br 78
(k 7 23 0x4fc988b915625432c4a96916e4fd050cb49491853ab643425d4312303725c559251265f89686d17e578579271232844c50524a4fc4a9111fc10f1ec3f87524653531242204a085797e50c5092d0aa2ac4b9522ee4b45790517e24e5c8ab4ac25ca287b0a6474578b72861ac3b92b12332c4a85fa4a14e939122824343794f2864b4ad92321e608a08b512516a4691d0971522852d0a911e9189524e6b8e1)
(br 159
(k 1 0 0x0)
(br 73
(k 8 27 0x5148ca9e14c5096726a2d4829412ae50c15e53a5e2c64d4970d62ac2b64488113216a2343f9430c2414a1156232414a713d21e1b4ad87316a2ac1d93b1542249289e12520a4d55b28653d392fc28a5f85348f0ae5044b8ab43c53a6227a50c9aa2e15e9382bca725453cb0847a321429e8bf14d4d4828a7a4e1f4a095f047ab63f893a86658534a11961ec938a728614e4b8ee17e21e21e4785797e3d8631425c81784488a2829390524a2e4a79472629580776052f32cc10a708c92e26aa09422ac478af29e2325048908a1d44a89a98211a2a41288b17e12e5388f0fa2bc4c84ba7a2ac4aa5a152464a09274c4d7)
(br 71
(k 5 13 0xd748ca92c24349e93128a2545dc4852f32e584a394d1124b88b93127a53446a7212ea0905)
(k 8 23 0x18c415312c2a39a530a3869789789795f1aee1a46152a78b099949c48d6f1210c2ad8bb95b2628b84946b96f2fe584a193d14357d63123434385193262be5fd21282232988a38794b414d056b412e6b86b8d6a4e0dca7ac664c8b96f17e63c2fcb915eb4857c2a54f48c3589db461236b52722245cbf9431c248457892891a32484bf9ae12e33254d250f245ca7890a1a4743a859d274144852d28abb844ab6bc817e4babe504968372b653c5781f4971e45c993091a4a4b4a91c224a9385fa6a22e9e93953408d2326b98f2ee2ae3f92e2de1e52712753c1bc28231a462e45188c92e224a90a92bc51c332548c653c5591d2fc49c3765c53c1529287096a8c84b91943451c8c8992de55caf96912e45c2d50d2fc474a68aa4c412e978b9132204309212ae5d4a69310ea49d3d0084974f48ea8214249454a5a11959c49c2f41581)))))
(br 57
(k 1 0 0x0)
(br 58
(k 6 23 0x9888392e1242891329c4f5270b224c3c8812220d260a5a28a308a3a6a5444348917211a8783496e112548e1)
(br 83
(br 130
(k 6 21 0x16f59cc58bdae65fc9e95328223d4722653c519691232f228c9d95d3265bccd9892a6504a8ab647448ca49192a63d88b34a2468d8af)
(k 8 27 0xb513b65c2d49790726a1fcaf93149c49d4f08ca5e4ec385272825a48d9316b42d4708d713c2d463d195141544bc9723c12e9aa2e15924e5f4a893b09e24e53c9d82aa0e45c57a825a8b7ad247464d4d0b2384888b91322048d9310c25758112d2320c4a897d2ba2bc408b923a23ca694526246d390b52e25042054d090a1ab284a8c24ec64d13236574708a924e12f484cb8af29e18425d410792fc4195f2364ec938e14d42cea093528649c97aa221a384a293a232224918551b40974d45f4c409786a1eca928609d2353928a1fc8ca462ee8d83191935c23ca791b44c224ab12e2425a95311b15c4652d0971124a8534bf2bc29a8c94f2622bc5c95149c70a4a2622d45f97d06a26aaf893a8225e96953044a5ead94527646d3d04ba6a2d44494f26217caf89a97e4ec918a792a12a578e15a547))
(k 6 20 0x830a11272624750511d20c4784ed5f594888fe49449424a93a0a1ae5a91a16ab684196d1964c49d9212222052d08d43c2245f9272bc57d4512716d24e8791b06541c418c628223cb70939ae2fca28888da5c8e1)))))))))
(br 90
(br 138
(br 112
(k 1 0 0x0)
(br 136
(k 8 37 0x4b49a95128a11a8d8832460348fe2ac4c855a662fc2fcbe9521d52d2fe54cb397b2be2e45d8890a91534b52515f674b895128a06b2be4a93a24635c3f05c8bf2e25652b63409150c4e92a54cb39592e2634be94508d2fca897f0d732c970958da9e85c8a94145451b26a9f83a84cd3d1964ed3f524087106a18b98a192e5c4d70e652457896aee9f8a18d641432cb71054ec9e846a6a54d4d0a1aaa674ab84aaa65f44b4b4a9a286c597115e24aaf8a1afe2faa89670afa5a9d825c8348c6351b2664149a8c6a929389692524620aa494e2de48c5c8d733e64cb89872f62549f94d2d246c4fd270af17e5454914e27e9a8afa6619696a2e054ad69f93b16e594b497318d50c254910a91125f89d062d55302969992f25c4b08d254c5c55f27a544a284aa9224ebf89394e25a4f4c4a6a2e507)
(br 130
(k 7 19 0x9509592210ea495e1a45255116e12a57cb39352e24cca6a4e1495453d048a5a2c8a89321225c8a915117e9d82fc712562d82552b1ae0b69a9472a659444caf1725c4c1046a8e524899260d72bc51c932568c81c53d2e6464a495b0de594a993b2462fccb)
(br 88
(k 8 25 0x2dc554a18b72366741cd2525e2ec898a9a0e20eb692a29c234a928a5442264a8cb2b6554a29514642548909315e50c8c97e3024647d15552435c4651307129cb295729212a2443a8691ae1952d11903d2547d0712744b4388932b655c4e89105b35c5394920c0fe2d82893225c1183107e13a4988912225e50ca4b1e4cc8b97e24e13a4b53f17e5cc6b88ca5e658aa8aa93ad2ab206549c32d692322caa484b8da43425c8d13b46d23046a8e0b65f857a5e2aa4993f18f55c2fc6b93a54c54ccb24e2a2b485cccb48c0bc91a922462728cb1a15525418919152b284ac468911521ccbf21a5a44192324e2746b8cb5f41c5075c416e659271732bc44893a26036a26d0a3217e4bd7104f53325e49caf1225cc8c92d29c838bd89127a524658890af5c44ecaf97e24eaa893a6645c9308ca5e44c939172fa4fcb990d54432c16d7348c4cc4f92f2464b44bd3d0af2fc4b90735d4d)
(k 8 24 0x2697e1a45444b9430d241c5c93232c1714ed35464245a117d2466088c8ae0d235846856471464918912241825e4af9592d254d350c124d2d0234910b6ae23885791232c4996917254ca8a6ab288992d2ec24ab893d16e25cd08870ca4e82ca09592eb78ab2be6b8a70a727ca9a5a25ea8850d2d5a44c8b90c14ec49a6a2249e8ea25ac081c84997e09a35a38ae2182ab8310a2524c0923046982969590932a665a9a14e5a4838a90fe264c88b925a1a465aaa0911444c8c12e2554918cb0ea1a561)))))
(br 93
(k 8 26 0x16256c5f8be24c4147b21a06b24a8292e21a5944e93d0e2254254b126425a25a595192a25891324249d0709920e43425a49d074f42c55110e4154116527a46ca99692924949197124e5443989120a10e86850a2627a3e94d0d69a84d52d13a4f4a183b21e26a4f487a9a564359051d449c9289913524a4848d9274f44e91226a49c509130fa1aca685fa0a5c8919552be49c8293525a8888289693d28e4153529c51c1fc46d3528e25a548a0a32162445430972769789d0931428697e49d33)
(br 88
(br 134
(k 7 19 0x731ae2dc8392d25e57c232398a0a564949192d20e4683987e14d1ccbe92b25e9e8a394d2b648d9f097a82b9856c5b8e62569e9435648d81f0b712b2262fc6920e5c4a692f15f35c498b9a322b2a185b9222349709721e44ca491b25e48c464691964944ad3d0d46944cd9529232c8d8d71195ccaa9591334f4ad92525a43c898af92d282be88992b17325d5111941d39)
(k 8 23 0x1122fd810af464d28a6919256614b4a4e0e635c97127302658498a69963844b85d2a454d110bd953534c085f91a5cc0754913f2a45c4b686246c32c43d1115e5254554435c3e93a08c95e49ca794951c91953095275390a6a322fc888e10e15953d12525e119534302a695349465d5b09516e60a8e24e9f8a388a6642344b9272a6878b28aca7e11abd93924e9191300918123493a2e24a25654afa10f24a234a795313f49d475242dca194d152c28524cc8975649290f2a656c8c93b11a50d3d1c219650c5496530a2a62bd3d29a4ac9f945226a082dd1741c1b44fc5ba7a2a4a692322641c4a9274452d))
(br 112
(k 1 0 0x0)
(br 134
(k 6 21 0x6583d94d12d4ac8d0468d2244919070622769e98f2420fc484af25a32c5094e04b94e998c16041d45f88a2dc17e4989715e15e105391224949d06587313325c50a82244be8752641d559)
(k 8 28 0x9704d5114f44e93b15e1b45c8790ce4687b29ca289a9111d4c093f21e48c4f488848429cb1a229e93f10e2449724630425d4d12a1452d041c5555b29a9a94e43c8c93f246a88504a74e40e2938a38691422bc1fd1312628eb489f29e28ead94e4fc44432d274ac32c96893a5660893a1e8288d86b92e41c990499410a23043585b2224698112a22c558a112e35c4894513d1d45b88708a264890e614e0bb94e20a268c10ea4b96121e21c8d0732249d896a9e2e424c9510549c24cab09794e508829252b64b4348ab2361ccaf11720a1d52b12520a43c2fd2b44456c9785d24a4c84bc2de4394f4d49313549c25d050bf5ac1a50f32c9f891824d3d196554a694324a19688888a421f4970970f49d8af29e20a9c89593d25e5fcb69211322248795510569cb09232869393a2224d48c8bf11948c448872721cc26a53899504d74cc244122658a74cc9183292b4444448927e41c6b8871321f4a9))))))
(br 112
(k 1 0 0x0)
(br 78
(br 130
(br 107
(k 4 10 0x11549c49c518b93044b92324a2aca88a7)
(br 52
(k 4 14 0x24e5395112332c5f93f2b623c8a931146254558bb)
(br 108
(k 6 23 0x1829592d0da2264893d21e9392512728c3e8418950f4a88af29a06513e9387916e6583691e2ac26654d2729c5bd5b05ca566ccb996330e5c49f97b28a24e9991b21e24e5bd132b624ea887f11e67893a460a732c97)
(br 87
(k 6 21 0x23c08f07b4942b8432564754f2a4a893f12a9991303ba266785491a2ac2e49297e09c92d2de1849395925654c4681344ccf196254558bf2844084c5330a933c8e93b22a32c8d91312a1dc5f94e08a2dd3d)
(k 8 29 0x49c950aa624499390c153c3d89f09a15328251c5b8330da22c4f8ab0d62982f44c468712be24e45414f5ec2852714c4a95713223445a264ec49d5f246246a397216711122a2d9471425c87f2e61342e4951462ac8303da56256a391511625c518ab0fe20c7705c952ad85482843187115f1741e96122a20c3b97207a4699e4ec24c6d12228c3f89722647853c6097256d3d1272ec44453ca90ee53844ca943c0832e44312e1dc4993b27a1221265c9825f89e91511e2043695b0f22fc558a716e11e5489732c0a68d93317e4543d9275441422284cd2b05b454b8850a2654824ccf5ccb084787b1dc16c35915262408a31561525f8a71272ec4c55109719e0ea1969988117e1845d9421ec4f84d0ee24d250b74f47d)))))
(br 134
(k 8 26 0x2ba2dc2fc651966084ec8d2e62bc6592f0c24e50f0c1254a29251762668a84693b16e2ec65a460ca388a6aa228a4c8d08ea5641f424a5447d11a0dc1fc838972da544468412aab98a097212c1f4a10d25f8a09561d44a83e8928fe35c454cb1421845da462a21729d8ab25e50c9c87d24a4f42823488d1947115f11a4884555f28a29aaa92b097a2a3b8d71252ac268712b644c4789519e578a396e125544469331964f44886528a2fd0f2c404b92511a704aa93b18212ec08feaf90f2c4305431461540f6b294121e5788712212a5b96119e29c9081a43a88d2c45393324a1544887d10e5089e93328e23c4b90f2ed2d)
(br 158
(k 6 24 0x2768a90707f29aaf92111223a5f49892f2361b4349212d25b4c10b14b4bf11d25c509270bb24ea087521e21e6c89691124e43d252ca2aa32ca08972dc55551)
(br 142
(k 8 31 0x658b71622ac3c8650ee23c4693b09516250858d2f2fd2d13b2e4bf82a52d16e5349f889162b696715727ea0849ccb364282a1a2e06d4b45b4bf53c2e465afa0ab1525bd4317e0c65c88f16e5b4b092f29e4cd231331ae5844a94522a59c9d92b0c6282c988f1066ac5197d1575ec50d2329ead86ec6caaa53c979392fa49c2fd1149412e969232da5ecad8bf5a4196548b127249d0f1452aa1d450d2312a5384cca92ec29e9292d33c1d4a18469b22825c88795212c365271152544b4878951565b8468bf35d07)
(k 8 26 0x1121c404d554bf14e8892712625a6582908d1942085f8aa44c839521f41dcd712224a41c9597211a4443d12a2223a869046a5607d2a41c4aa8b90fa27cac84357424cd713b2229685c5471b4a684194d0fa4b4478b6b528b97e13f1716042a8bf8fa244bf17232c5d95111e9783692d17244434a0e49c23d130a916513e4c4839112a645c958bb272264458b74b497018db90d49692720e14c3591112e27c3e8692264082990724e4a9621722344c95b2265c4ac92d1022ac3e89118235c658691550e22aa5485b11e33c518b724e106898b291a3561dcb892e077234b908144425c4b4651a4b148c15e32c32c4086854d262514658da6b9110bf5c457c8f143254574b905ca4693888aa25885c96e21d69)))))
(br 74
(br 138
(br 130
(k 7 30 0x8d21c5788b0a925ca987b2e659c2a4931b21a42bc5f14627c4fcab0da20c44c990b093224c8f15d1f41273043eaba5c89d99611330454933172b6827c51caf2be28c999822e54d1312ec0d28989aa56ad89884ba325383a84f9725b457cb995e25c558a735c3045489111e2ec3b8938fe29d1d)
(br 92
(k 4 11 0xa635c4f92b0b1474378cb26a28c548bb)
(br 75
(k 8 32 0x3289129a588ab26a56c35913182057d254acb129a4d4b088890e0ba5588d102244608548fa4642685f13e1522c4b712b28c2a55b0b144c458488d29682a4444389621fd2d03a9522d96905b57c0a91d52d4d45194d41c1a4a70b705e1ec5391910e27c3499614e2dc5888b0d23048915512d1fc448910be464538589164749a86f0fa28c770912320f42490d29a17cbb046a5a0341e8910c229c5595f0da5e4245230b15344b4bb0de27c5187d10e4d4d9)
(br 142
(k 6 14 0x609524684696261463c50d4d48c4bcbf8ee16e95848af21ae23c8d92722e1a4488810ca2ec5589f21c4ac9d93328a56d69)
(k 8 30 0x8884583fa322aa5b83e95525ab682d8da11e548aaaba11e499622321066086a4771162dc9385f32e2bc8b95d2e216e2bc17c8f2be46c999272468c883ad620e8893f2c42bc890af15d15f16e49c304af4b5bb06120cb981c43d96291857b4a21cbca561a48d0578290af464b89230921c42f877234348912d29a82d88315224c3d8530e22244089914d2bc16cc11161a4438ca12d4646087110e2449a89915e4f89590715251844cb10ee1544c8690fa48ca717615e46411e8c820d4725e20e479572922ca9f8b2a2e48c8d11949c49d110af194ac96223248d351766c817d1107d15e1243087312227e54810d2d4bc4bc548770a21f82fa322aa2aa46aba08b4b55915515eb88495432ec4649f2c45b8265194d4ab1191191195347d1ae1d4659690ca1a45392d10e25a578a6ab229a489611462ec9a8ab43418235c8d12629c2bcd912d2ac305070a914429d690c1464348559024346f)))))
(k 8 28 0x52424ca91724fc4ec53a262da608919064ac4ac51d4128a5248791b2b64e454aba13f364bb0a092b364538b71b42324cd2728a4e4ad92b2ca658d70c143414548d472aa6c44657116e304c095d12f25c31a4b94d0da234a795d28a20d4114f226878509760c2559620b8a262d29389936453d3f0fa46c659232ae5245493109929c465330a756c6b90d0bb444b2a6a10f0c113f44c8795e4cc3d9232b627c4b9b25245b8ab09712b57489935434434a72724c42ca499272a43649395f25e4c4bb095a8e6b858a86133142584c087911e5a4538bb594aca329685350517224e9f95b2624bc4684bd5f48c55846a1e50c5b8989521b25d9194941624ad3324e29c29ca910635c9fa3a1561d49690f0aa5b43c93512e8385793b13e28cab8ab14e26489))
(br 150
(k 7 28 0x256455051052fc1b2828ee1b24197d10f5cc3654d0ea2929a8938ab1322a5131134442564cc3297328e1dcad93d2825941e88f284548992324bca691533c4cd4320e1521265794d2824444c8a135c29e8287529c44453a4a5546245f8911424949c86d2c45251d)
(br 134
(k 8 36 0x302525152261c4b092102fc4895b22655cc09a9092524b1455652e25a42c55515d50424a1c4ad9412c46d0452242449704654d2a2524ab95522e1ac289132365e4268714544b92115641cb494129c67858c454245332a2a6824aca44cb120e5a4a08b71564843888919e3b823c6547409108a195472664748394f11e2666b8b71563b9412de185231234d40da5893d1122ac8c8650655048e819461594ae8912840b61225f88713e25c289610e248c9a84d0ee8a87a1ae23c4f91725e60439830942142b784d23625c8e9351d42fc790838ea25cae86517e244a091343c2fc508aa1a44ac29a8c86b22656c4f9ae4f444cab1061561472ad150c08af45493115134b4848a4625c4f8692fc8e899a8216e2a85793b33c5c82a8730ca508aaa1e608465150bf5c4ae8ab07543c15e588a7242b785894225c3487928215499)
(k 8 33 0x1722ca2a43e84d2465840d62852b0e611cb2841ab622c9183d2e44d45f02d9524799e106348a31474ec888608ee25c1dc8a95e11d0ee67869182998ab09597223c8e96d12e2aca49ae0a953c1e9150da184578910d21525094e0b64c551047899942504959272c61c42d9350944553b03599e2265793b147454928710be152418911843b8d70721a426a320b9454578a70a74cc4cc8f12e2ad3d0a91ae2ac5386b23a48c8889f1421a4bf05cca10de6093d08e1f4af8a311e48c304830b94eca89330a92fc4b8ab0cf1a42a5110b935d3f14f1522fd0f1151725449990f1561a49e95b14235c990b924e1843b8730da45426513122534498971460b74aca10a756c226578ca1425585c889a8e50499897236454172959065343398223a544a6a4628e48c9591b15149c9993b27a5343049111e13c1e87b22a25d1911343cd9))))))))))
(br 108
(br 137
(br 130
(br 135
(k 8 20 0x2449d2dc3b96d2a62e46a89508e8ee25aa784ca3648c8d06596e9285b8a110a5446098517ac48508b920c4e432c33d611949b87722a3049194f49c2bc5b86791549c4189710a2f46316123c2b21a45ea7216e478b912a2ec8aae627e3044a8931161cc5d83054f2ac5c98a0a62544e88d1424b4b892726e524454990871569189292d0bca0821d530ae4744694133c4b4972a44b4488770fa25a2a43e9422145e8c10d218a5c8a8a4e454a9850a5222c2f4970c112d2a49509392625c608a917a4b44793a48d07)
(br 147
(k 7 23 0x1f4838e19af20e274a29690875bc3987754c33c9709726429c254cf1a45ac969395dc2357f22a30411aa78a7aa69f84c8a712225a3e97d13a918a997f29e9289b92322a51c9289f9426a824c6f0874fcaf07d0a794224c4b95223227e6296e18a5e8cb0d209533c5b861176574bf93f2525c83e94e12e608298932bd41)
(k 8 28 0xa79422748893513725cb0a5a59c2724689d10a5fc949455443088b04691e21ca288393a0614dc9594533cb70a9132274a283ea9e41cbd045a9e6088382ed6f2a4bfaae1825584382a4444b71564382d91e2f4244bb30632e5ecb7854a9e3ea5a0c54b4958bd182349514fc5444b427eb292953ccf2f62645d8ab12e5fd2504712611a2dc679514fc9493b25612a3b95719657892a8e1531371169c922554ab9932d256cbc87f13719ea78c9a8a5049a8af276494a394e28e5945089b89d17a2f608714ca126e29c4689126a51c958652a42f84e8d229e57823c4a91d1224aca94fc284bb33c2a4831562dab39570bd13f22cc112b18262a362de2f6678b7a7e9182851d31248c9495718a2f68388b24a282cb94711b246575350c53043e9721192a45c89515626a4c82bd8f29c4b45399e30515)))
(br 106
(k 8 39 0xa72acb591720e5fca794128e25e9288f12326a14f474a39732562c53928448d291351e425ea08a7a5a6285382b49105a9693123425a4392355420e9693f246908368a926a2844b5212bc11213a474ab17a1b49492d25e2354146c2249f96f0d22349a9650da41c9194713f485370a394229c92a4e22a46ca097f25e53c4388f1765ccb68af11a49c7d07d2c65bc9392324214e839311074b429cbc8a915621d1508d26257a3216311d29e54c494a7ada1c4359712ca4eca395d06d5848724248c8a837a0e0c2658352a42a4bd0961dc3c85492a0c22f8254448de1d45595a15a2f44a9310be23cac86322c22c6906f1524885e515242494990a924a4e8489622323e83e91549c4fc5495e0872324bd1d2f66644093b0be2b44a92924222cae92d12241c9f8711322c4938af2843144c4a924e4845088929e504aa9192350f)
(br 98
(k 8 27 0x26a24e56841c9115a4552d11e24ea0896a361d453c8704894e9888a8e61064484b4a72365e84b48f2dc10646a7e49414e0fe4687d2921e49492510257497a5a4c84692a11a9c85384891a4e88c9152522544987f25e6082b48f126254489761655bc4793f2a413722c8b9822369883511711644810e449314e46f1171445057f08913a564a89171061c49498f17a444bfa4a1169789911727226492a4624a8a8a72ac2a45397224a24a6554105d8439565486525a2143c8690be41c569492ba2dc174b888123c4984093a12660a3a1160d212c8f12a24c4e92d2f42049f8651064e4b492728e5249886112a24c3e8a90ea4885e893a524c88e84c95a8a83988716e4e4aa86f0e2204b88912f20e656cab22a24c4a95128e2648d15118241ca493112a4a48a9732e50f)
(br 94
(br 142
(k 7 23 0x8f2b460842912879431262c41bc9d2ae1729c87507525c11a4fca195708a0c42a88b594428fa2428b887a4627e4bca78931529a8478a913a1dc9d9352864ac4994f0fe4bc8ba4a097485450b929c23456443caf0af4e4ab88caca5148914e55819e3e91e0ea22ca48a72b44094f0752c46094114151425d4308a12e505350a724c4e92315611e2b4304458e61f445c378ea4e48d4b44951b)
(k 8 31 0x5b94f2b633c3f92725a24c5482ad1912a2649f84c4890950ab126548238f218c3887f2ba298298da2042ac878be92855a5a5783b8b725c4946b0c112e2a4830972c425828e4b9314943a88512a2329a8cf20e17c8d93f28a478a704b48d93f04543c594944c8b106a24a1bc4192a12eba892aba63490841ab2214494752e23e896857a3222c228988af0fa4a98110a4688b9492ae12aae98129e29ca2947282554ac93f4dc4944a8548fa91896858aca1452ae4fcd4943194939811525b41947d0ea2145596f484515472b25682bc30a6a2744c94f10a514838c11562da604bd94f0da41c98a8212d2b523127254ac8aa25a26a9b8bb2861125590f0550732b5190af0942b47510219e5047d08a2144d49514f2c44e83e89729cac8d208b4fc4197726e41c5dc972464c51109891e24cae84699e4dca289522241cb9))
(br 86
(br 147
(k 6 19 0x19e8c8b12ee5249f95d26a3049884ca2a2523ea5a17d3664c43e8b125e9690f23444846a462524651712328423541)
(k 8 27 0x11a8794f2522423a92f15611e8b8469312429f845ad248c5ad3513755ca18a7a3229ca282845592321e909195045948c9620aba2e524a1a3a29cd985b89ba6a94818c7556411a8b98210ea085b96227e5151101316f45c97aa21456648b8a72ba4bca08b111a3e82854f18245cbb9511621f48389a94e8c8909593225843489116229ca19511325042dc3a88b29e1cc505234445752914319e1f5190549111766788b22e4645512f1064654509719e4fc4fcb70b72ec3a863088a7e4845528a5ec878be0b7574ab97b0b229c444972de544a19a92da2423aa0eb28ae8992225249f8552ae5445394113f45ca2a6203b8b66790f116304af09a8a911a398af09a942a78aea7e48c608cc96229c98aaa9684b855176264a09232b22a4ad8c107312e9492a0a94b49495114f4649f94721e8d84b48e96e2a42349118208b0d251d0f15b2348d92b28a55d6b0b72c44bd4306f464464a726a48d15))
(k 8 33 0x22c2aaa792b12241c4594232c3b8791061fca187d14e49414c5593912556c9092d0d2a08928ab574a28a787d0a75bd2327428641c9d4a43881f4a90da4c92704ad17474458bb14e3042884e8d218ca08710be49c4c8911621cc970a9123454928791762ac852a21254a4b897925a29d190ab444465350a915e1128b88128629c4288a92f22e2449b962624939510a74642654726a48c29d410af4448d0a1887b2e30450d0725646d1d0a22c4238551021e42862dd1d234889450e22ba939892a24d4b9))))))
(br 130
(br 92
(br 138
(k 6 22 0x2b23e8b715252c9e8af28e43c8893926a48c8d82bc389291f5272663042d865116116658608a729243c659551524f51d)
(br 131
(k 8 28 0x48c9d828c6f16e1264f9ab12368c9d99719e10a3082747d58c5d88e8b5a523c8b5b765bc4f5991414fc28cde96b09e5e467893332304830a133253a4e2f248d5b0a75241633163055d31a60cc794d27229c4a55311d66420d3f49c9197312956ca593b2929b89b84e94e8884192322c1271528ea824e49f8628c2254314215274a4458bd09d98a2824e4a9a4e57cad8a90fa4e85b8ae98a1ec459592be234bcac214149cac9391164fd4d0b70672a54919913a11a6088b10a24eb695f0c22f53d1272828889da468782749e99949c9487d27e56c45853a46a283045b8c515267cbb9112765149488f2ea61c3e93f5052b)
(k 8 24 0x878888a749414693851142514329572c213349c398851522ecb79390bb584929354dcb9853ab608d49c7b05f14ea3829d3719641a460a65782a50f23c2bc4185f16e27c3494511e5bcba9872ae46c9c9372b69582a44693546c5d95d0a25bca382f847a56998af2c65149d827ca796b15e51c51a569382f92b56c5157308719453d0f2469f826693a3a51c1141dd711022545189f06f18a5849c8534ac3144f99657c9aa6e1334dd2306f03b8de9594727e53c6588b1424d4468850c25753d0952bcc113905d29a1f48e89d1251220d69b96149c49c509525386507713e52c4e93315e17a9aa560eea395b12726a9193f13911a4449f97b2461cc2588711656c8308343c4ac4196e13a474308438372c61cc388a70c2204a91161429296126a5144951111b1e49488323ccf)))
(br 65
(k 7 30 0x4eaf64dc9149c8891924a4fc878b70be21c558c10d204f8da939490f66285483ea0e39843d0723cb9887883a8221c928c52323055b10724e9c82452751449d15054a6e8d94705c47d20e17c8787310e4fc60a3a9186092a1522accb0bc8a091a28c6a89398a4945e91b22a4651d12a264349391822ad2b)
(br 142
(k 8 26 0x28c3d89724a04b2dc3a88d0a72444294204fa5628c3d8631f41f4b896d07629ea098108e83853125194aa9521525d83595616e16e6795e2522bc4985122a1ec1f4a71565b44280dc468fa184288812d6554c093922a549961222bc49ca712e2f8488d21422bc4888b1cc1426590e12228423432c7d266494c089105b8512e21bc8d10a28448a56548bb23c53c939370c61fcbd93d1762ac8385f0ee22c3e8488a120e539aa137272678534a92569396312741ca285590a23c438cb4641962442fa6e28232c6b11643c9f845a0e60837828d070ca60429cbb0812dc27c750a71443d9222462dc79054a0ea084e8b616e1f44791a0592446918218223c8707d32c1dcab31428a56443c8d9192664f54112e594232a0b220ee5b8af1f446462a5619e398ab13a304bd)
(br 173
(k 1 0 0x0)
(br 157
(k 6 28 0xf28394e2843f93525251c9c90f2365e4c388b2824ccaa9732924945351919653c9f8c394726e41cb9a560de22c9b90730443923)
(br 155
(k 7 28 0x57ca713e62c2786b2ee2662ec5f12e43c2a28c83d0a65143489733c20e53ad64d446d4f0a7a0e25c6a9772d63469989f28c9f82847730429c8393211a39899a5608c94f5449128a2deb5963236274a908398a48c9f8a91824cc9588d1324a850af249453c46a8204ca0e489412dc658bd)
(k 8 29 0x25615f076445330fe504948a126a22cc592d11b494a589491b4ac254c153c8a88a95314b29e14e5ad2d12a4a4609532728388ca6605e8de8c8991330ec5089d2961e4c595e0a92721a4a287f12a8c9915541332845793d2f2314268de14ccd84729617a308992829583794f12e3983d89313e26450a4a16d270aaa724957314b58c232508a912a17cb992d2b22aca286f2ae4e48a89904a8c21bcc11166585750729e5b53f0b713f494af85111a32c8c91523c1825796b0cb494a993f2360c129e57a6615e3486b43c29eb3a4609915e6585b92e61cab86f22a514518bb15233cb98912364fc878ab21c25423c5391a3549a9570cf51c9496319645549)))))))
(br 131
(br 92
(k 7 27 0x12907508513a10a4591a2a46554114f57c215272a2878af94e10a43c7904f88f09f4a49196b25e11e9884748f2a2ae87106f2dc2f8770ca1848a8379161e45da1e28c5398a222b285892a23aa289387d25e1b4458b128448517)
(br 72
(k 8 23 0x8ca4e18a8884988b43c4488f0c51e44283c92a19458847ab210f2b44a906162a285692e22a14e9388d35435411a8c90f4b495a6e1aa4b5230c51aa12e8aa2e08f464444ae87b1261a44088b08b29c5d89ba462a4c50ad20c1026289d1524fcb5a8a1462a4918891d44fc8790a27e6a86a92e15a11a62a2e37e4ec87896a960c44488788329645a2a8e81262a43885f0ea6aa4e45c5b88d2ca16e5691912a5083045398a2ec54895252144a28b110625d39)
(k 8 29 0xbd022d0f1520c44295a28cac97109a29c11aa08bd4b49198a09b98a87aca0de53cc10a92042b4b112d2841a49d0bd2e22046087f13a50ca08a92da29d75045a1e1fc3c8ad2623149f8bb3543544796d15229c2848548429eba898a5a3147512718224c4e88f16e2349b9752ca073354b2a324b41cc7520c1275048351415a4f87b11624c4087f0ad282224504b70fe5e89d1522343a8a725c2a45642dd2111a27e989494b4539411aa50c42a2e11a2da524a598708a4ac40a5a24e2d97924245cbe88910a35515)))
(br 135
(br 101
(k 8 29 0x13e24c2f93d03aa621a49493d16e4885c93a6288e84e87b1524891a24a8a81b45315220c458410f624c3b8651423e84e90a1e41a497115254574990c522a204af95112e4b4c1045a3a2a4489620930f2234c51cc474ab0b70f222a4695e2622844a8810e22c42f8690e64ec4c9732c21dca095525222caf850a4a26e6293d1275441e47d131234d5013a9897922e4b4a091d3548a95e3045c83e952495210548de304b085ca7a2343b8650e64543c8971622845589915e4854904792125a22c4895e27ca095d24a4f48e8931061e44b8b718221427c4598a28519)
(br 138
(k 1 0 0x0)
(br 155
(k 8 26 0x4882dc4cd271d4398910c6504ae84e8ad194428328bd126224b894d2828ca3a17a928468912e61124e82f9164943984e8b71f45e8939322e4c504ba4e4a86086509d2b4968b7156172458b11551d422e56aea1165e84f90a27e4c5251321412b44599e2ea4b84589913a64491197122214388524ad234589a92e6274aa96127a264a09512324945e8a9594474aa925132508218ad236264488bd1164489392a4182a420d7147492844a322a69388d14b56c17a4192e296245171194ec9093f354244548554bd2e4b08469121aa4385c8e212d3551909117c4a8232b2a3a1d4aa88d05f2e410eaa952254244d52b42f55113111a17a1412f4499125245c8814744a83e8ad1224f8224ad027c910fa378872ec5e94712a2f8993148f)
(k 7 17 0x2fa3a11a5e8b12ca17a3a8850c517a1b4a48a90bd07627c5888b0d62887510a56892857aaa57c1c8472521d4388f62542ba23a6298556caa8952da0bea49254b421c5d8bd1622543893b06127a4b4af09f1e41c5253545349e877079274578b115a21418a9285510a5e83792a5c8928650ea21462881092a3a4f9511252a42bd551255b40e637a7a1c44c9121123543694912a1c4a1))))
(k 8 23 0xb7a6e29c29ccb27a25445c244a1a3a28245d3d13227a9988b94353c23a9b8ee29a4a8a0a8a2869884588d2f696a461060cf4dca72f427c4f5231cc32caf13d22a1dc8f0578cb29e4d4629371724684b54f4742986117a15aa0a5623a2aa2e43a86b234659351e42e52502f54d12a9393b1222249b8569171949e896a6a21445c8e88f0a720ca298a28a11a62a462628d857853d352e2594aa8bd1122a86527a204588a912d2544599e23a92a320de244062a668ea9e4b44d53f2824844c9254dc4a8bd22e27e579561152649e8710fe1bc4593311a2ac8c88506522a1314dc8a87f0e24752d11a22a538cb0ea214a89222f497)))))
(br 138
(br 112
(k 1 0 0x0)
(br 107
(br 130
(br 86
(k 6 18 0xbd94e93ad6236c385713d554d1855c9d8c14f57912741c35a2444f5074d4aa95b2e235853a6215e27d1310727a23caa8951024c4a4a7e18249d2b1794647189d)
(k 8 26 0x49cab94e2c24e829d2722c8384691e13a9f84092a21c518489310c220e38c408612623893e5c8468fe25c4f46588f0ee28c4195b0e24ac8393135429c2bcc129248d5109d2fc558b68968a729a574368850692744a84e9823893d01a52d0ce274b48ea20c2ac851722a26089514e4681a52d14eb0817ca718c658468910e257860ae209a1a4c09493426449597112e21c3d85b04b50727cb88870f6388959960d229c65ac222620c3a8912566084b88d2fc41c4888d2543043889109527c5f95e3f84d4bf17249c5ac9d94920c578a492a2ac49ca7444b50a389113e5386592e2565f89da0e38c4788712628c5588146405313b1d4b529c3687122638c4a95b2aa4c4328770712ac4292b20e2fc254c10a746429ca31272045c89388b274c9))
(br 134
(br 140
(k 7 29 0x1592145bcaf51cba96924228e9c85aa7a276ce9452c2276bc94d2a230ea585b021cb530e9d96563c4cd230ee192304489752a2498998b522c29d8116d25e968579475cc1c6b99652a24844bc9ea5a5155d0bf96248cc597326a4a422cbf96a658998b54ac1ac448a315a2c507)
(br 154
(k 7 20 0x11b13959c9e9891714a4a49690955845b4a5b164ac4ecc393311e28d230a70ea5c8ad13d54425e2546492225e458389722b4a8ab22b2bc827c4b8ab0ea5aa0e16a2242d4324af12a2e456965244a88c145c2d464a8a28e4b513)
(k 8 24 0x4b41ad3320e4ac3787194e5ac458aa92e13422c9f027c3f9071849e96a2740e25aaaa28c55483afe5a42c44b8ab1692d52d11716a5f829c4a47f13d2c4b50da0772c49d10a4889183886927a5a982a88578b12464b45b4a2b023043d90725664812e25a538c129a1dd5f2360de5788f1263f8a320e31891899afe4a8539511542d4b925e2b455ca891b2921162d44b89f14e584aa8448a22ac4a84b5512b4324919173041924b4aaabe5f4b15dc4e45dd2f2aa5f50713b2aa5a49c96151c1629daca2a25c8af8c90de1f45a9612e616c6594924a55491a9a25a2663b93904b4bc3045aac225e71897a0e172144534b55a42444b50735451c9c9552a241d831472ca1629693325e8dada16d48c5b52d44c8d)))
(br 131
(k 8 35 0x9d1bc274930932c4a497f27e0fc2785f1121ec1f4648d523c324c10d49512c49a8a90b65f8b6a228b84e94627c13a588a315227c9a9720468891222045491e2742b81d48d2ac3d94345c234b12b42b44692e49c5bc2348995d0c2244ad1121fc5c91605faa2304c09614b434820c348a292a4f8bf1728881fcab95d5acc59832ce5cc9e96d2264ac3e97d112524b88852ca2fcad89d25c1629da7214d2b696a9609a2152f07511a244b887b1621fc938692d2524d506aa5a25aa695612f3545f94d2228b8554a924e22497a420ad2423a83a8fa13a5586112a2e4448b112d444a28bf12d4ed2903709a4bc5951315164427c830f64fc55939122254544bf2e23541a5611274842456913b4a444896a221065c860a8a9a85347f08349c468ad0ab224339771724ec4e9925a82346096a1ec48842992204214b115623c518ad0ee24d19)
(br 140
(k 7 26 0x14726a5ecb530e23c24aa39aa0af2369788f30e38d6719b49c4bc2b45395eae85346a92919262cd58570fa1ac4795526a5ccbe9254bd2d0971dc28e5a97525a5ecbb9430b54bc6089f156658c392630e0af29c6087f30e5a9168984b4b50fe4844093b19616a6a925126304aeaf252c9995f)
(br 165
(k 4 10 0x524a1a5a27c548bf1061bc91925)
(br 136
(k 8 33 0xa4893a564c4a197f1724ecb384795f156114c912e15a2de9692355c2989f0c907b2de4b44788113e50c55899a46568468b9214a701848d48c648371569f81dd2d04532453a4a09e99233625a9988750cb989130e4ec8d88111e2acad27e27c3f916116184a4822d854944490609182b52350c46b2e60cbe86b2e6484b595d4fc5397f2de22c484919925a42349eaae192578568a72a20fe8ba5a246c5891a8a27e8d85354315a45d290ad4ec45d3515513f14328aaa86b2b4be850d5557429d2d14306246cb12be93848d3d4944b46592513b244579490973245dc9da460d25589193e10449cad0872e52b2d40bbaaa5eca89734fc189352d25144693b15e5a8672ea46c27c9991d0aa5b4ba9252369189f99216a9685fc910e2154649a33225549298117220c9a8ab2625b42da5691211247a2e24cbf)
(br 139
(k 1 0 0x0)
(br 95
(k 2 2 0x928c9)
(br 153
(k 3 6 0x192568b929229291887)
(br 181
(k 6 33 0x8d1262746a8c11626fc9ca5a5946594910615c43849ccd9592ca524b52364f8af2b65dcc393b16f51c2d5af44c55d8f2fe192275670d7aae50c8b14711a558a3a4a23c9f95f)
(br 145
(k 7 23 0x12706aa7e2044e83e8cb1023049f12f28eca8c90c11944fcb11c60fe4484f97213e939a30850c64ec5587f19651c92865886538588b923c16a4492528e1f44792b2544b4ad01f9254fc5c8ad14e4b45599509e5a437b0e11e3ba2613aaf93d)
(k 8 30 0x4b44b43e89d57449c165584ac9292ee534ca96a08253832956354122538ae91a5689393f4ac55c774b45bd3b0448ad2d4c90cd98f32a5dd2d2b229a5b4ac8a91721dc3087d1022c4c09712625152f25225a9d8aaaa25fd7317932a4d49384bcb53025b4ac91b2762c2938c92561dc98a5a29a5645c8811924a91d15d2b5690579552d4aeace89824e2c4a193f08d4e494858ac211a5788f0b12543ba5a224908611020bca6a5649496a6c4d19950a6184c11292e44b4c9029a5a53a2628a4d51b0b50aeac24ac8d93b1922a52d5a49893d5f425e3255d2922a55f18528a25ca494d2ce5649e8ab2565449395f2364a525093aaa4954715504b9492ee564a8a265bd2d12d4a42bd3515646ca689f95d0fa23c55a8e2d2b38a3a4a57d87))))))))))))
(br 92
(br 130
(br 131
(k 7 23 0x2224d4a29611615e4428b5aee1ec585531791115854b09d29c4ed5b13b44cb289a94d27ea493d1615a411a5849313d13b4fd1119e5d4264814ac2b45849d3044d45353b4e44a449d812a62d69a8cdb0e276c89770994ac4ed6516b3049cab229649c5253b27e3051d13d15a2dc2b87d2ca304548abaee474a988f2564fd31)
(k 8 23 0x13326223418a878af30e4d44295732c2bc5fb0226a9184990212271806f2447d57513098a66122aea4e04a922aeac230244c939615e4608a393311149c5f89f26a18aae846b2213aca888b0e2663589990224e27c9313313f1bccf0af1332757904e932b0849c6f3040d6444658de20ca94ac2540e65944ea563055d1522569983b9492c21044193d2b65cc878de2b41062a46086f575131922667185497e30831511182514568852da4d4498cb13f2de43d2709d90632d3d12757c26a60ab613e2f8a9a8e182234959612b25f8af0c52ec2a4e32d44ec49d3f1222bc32d4b13f55c49d3d2222ce49d3113124e204488a316e4d45686b2ae4fd3311e57c679162ba48ca28a92925ccc38bf1c656c49d132224d4a7))
(br 100
(k 8 24 0x4c425507107107154458569c64ac498af49c5557d1432460f68392115e4ac9d27a09941d0f0ad13a8981c64e93d49cad893a2641c14e9394913228c479072b44cd650a695a2885549197324a4f51120e44cb2a4251c4fc5190728e24c48a6a20e408368bb93a4cd3114324a58849d4345c6308989118d0d048a5e38c8b93527a2b4838bf0415cc34889a4652c41d1112743c4455f12f5b42468990f20e2225689194e2de938489134bc43c539629d8274211074bc4e50f4c40ee24c87a762865b52f0d245cc49354340aa5892a1172b4812344341261dc8d29c71)
(br 135
(k 8 30 0x15d15a1dd1d2c24e4a99210e251c9797312f5445485897e4f49193311d45c2a64bc8b5645451111349413a5b8851263149901d4a9444348c52d4af84989d29a9380c12dd55322898c50c52d4b686b4990ea2c5272229484eca9a5215a1541c48b4442744f96e0b54a4c512728a65449d3b27a4c42a8b72b22046917e24254969127262468b9a7216a2e64995924e9781d4b78cf17645a3a08b234389628384e8a2846a624ed1126656c20d4d0fa2142354908d13a8e88896a08d4445b91d0b7614234b12929e84a8a89162d51309f05324c2f88f10a1dc578990e2378d991116a494289491625f85b96d17e5642986928a2650d0bf16a16a93a5211d274a68592921222888f0b611a4f49f13d1bc5a84692a1265484e9320ca8998a658e3)
(br 95
(k 7 20 0x41d2f16225e868469612d488886911484276889432aa23c578872a49489a9294ac4ac97a3616d52c948812a25ec8da4a0635152308d26aa38274838c64ac5491156441c41ca74745349496904e95e88a660872b6304499510e623c6326a2345aa2e15e145152888872525449d11a9884f8b511109d41d3b24211a98851102222589230512a4609471114d471)
(k 8 32 0x830772745684694e1322895b2562b62f88892abc87196d4ccca846a4a0fc27644c94850c95a224d4afb0e4f4ad925045a927189d9760834454b2d618252d5d09d2bc38d3320e9f89d94e24c52441cb39331261ac9292b0ad0c43149d1320a752c8d0a748c4ad1b44429aa49c62ae27cc104697d29a2743295552cb093d25650caf091a52898579969389191126a55caf8bb0f613c5796d27a50ca289314e27ea59595ccb50bc8832b25749296b196255272566045895512744d6913323c2f253513116106a195f2ae4f43b93333c8689f8b52962a413c8691a2265791b26649c3293551c56486826a4c89aaca91925102304534b1126575130b127ab682ae5388f48c40a8a24a16a86a961135fd3b11325638cc09652e64952910d2425955f13541d2f09392b1964f51116f23ccd8a188d2f65a4b29730e65889389f96abb886ada29c5555b1112bc9790745c49c97842a268e931)))))
(br 87
(br 135
(k 8 35 0x11e08ca6213a4684951913a244b12fcd50ca224a48899254342c54518208b14c224469265a82d622c8944c8293317c5442daa393332e4644886f1163048291a514770929562d49f93120a274298c12548e84685a91227449a4e13123c4986f24e5248c84c92a1f43d84e912548a38770c62a44796e13a23c2f9130909710ae5343e8bf28a1a5470c24cc770a25243990d0a61944f86a95622c1ecb50730aa4742d87711e27c988ab2240e65a96e09d2621cc3e91a5489384b0ce60cb995b0a65b42c4730472d44f92a16243422c2d93111a4a9211523551905aa7a8288c88921a608888de6583990533c4cc3d8990de27c4a844ad60992348c8c110a2444f94d08d5745f08d0f63b844af217e5a88ea2e21a238b704ea263182dd5b28e5244a85f23c5188b2b4af8e3)
(br 139
(k 5 18 0x1bcb4a4e6cccf92f29c9592d11e0b552ccf92f27e55cc196f28e3046a9870de658659565ccad91d)
(br 147
(k 8 31 0x1671c616aa5925113224575550b558424c651131dc9893d12a50c58856828cad32450d610ad4c429c71159494574b112a2a450c6796f26a26492a5a4fc32a2213f584cb12d35414ea589d8514b532c6093f4f489a0a2963368993b15a51c62d431960a594eb38b899682a3225a05acb0b1e829811165448d9531461eca58b159cab8d1a5a49488871a9215a9894e02ea0a5ac9289159c8893130651ca487f1822c4968ee27aaa85892a69c9f88913eaf832c7b13f1cc518d51922b42245a8de24d2b10516252498850c9885f444950861f4c18a90b50b54ac3ba2651c21c899aa1622265aa3233c498898de2325692509d3242262265a88b66ca587d1624945491224aaf8494b538c5b)
(br 142
(k 5 14 0x12b29244c4592f26a50c678898ee22422ccb14e2225f8d5)
(br 151
(br 152
(k 1 0 0x0)
(br 165
(k 5 15 0x9282fd550b123c5cd2d2521ed0d26a584a193f2b64ac558c9)
(br 95
(k 5 22 0x498ab9550e62044c8d5134ad945046a1a929472a64f4958a2a862b49a9511524fc65871)
(k 8 24 0x5a853890a320c61ec0cc531c651cb561c8d8969ab0b525a4d49091a1eca1ae61730de2444289d15a4b447a261ecc90a8823a5a23c56a260e326ac391b0ee23c86829d194b49093f2aeb993d04750ccd91638e0e25a8772ac08e14c648ad0fa5a88c91e4b45587716c4649a95727e4a46a9812da0fa5893d21a554bb95909a8d5252564608538c25fc71a264f45596a3255d01265ab0e155130b51162049d91a1872864eca9a261dc7195b1432762549a95111632cc9ace3791b0654b691a8988cb024d4ad8e311e4ac4d4c927a50d7309a85519264ca685aaae545132b64ac9e90d15a238224532ac555770b502089144d191962acaa8ad27a1228687711eacad223216221a648b99531c607cad9470661bcbf96a5c4548ab44d250ad0ee59c9e9433265bc4a88b1623244783ba5656c9fabe187464b3939252534968aa9c62a533071aaa12927e5aa864d545))))
(br 152
(k 6 20 0x8f1132d69f87724a1bc8c80be59d050a62c49c9572b6999252fc2fcad11350c52c4fca5a6665855d132242fd1b167226498899160bf414a70a72361bccf)
(k 8 35 0x32c11c2da1dc9a92a564408870fa2a44789f1aa2d89d3360fe2c447a5a07d13aa39250ee13f2c4952ac08d2a440877182354328fe8283088f24c2546f016d472ce5a4949352360b3a8eb6ade196ab8932d42386f0fa2442a881152448558b53242345a9050c656cae92d0ae56a26182af8608912fca58968958c957c658ab187236aa9192968685a85f8be56c2d50d0bf23cb99572a226a544ca93b32c4156b05aa329288c95216223cb712557c2fc6592124a3249a8a327a224afa7e20aa594351420a899c62264d45488d286326c385fa765388992d0fa564a295111e1568295f2964f48b0a2abe61ca997129a2749a82f93b196524949350bf59d0d25a52c5b8af9674942fd59256162559af32e0bf5153f2b625a719434cc6ec544afa5622c276c0a4a4f49a85328688861c2f95f51c7192525a29ccf)))))))
(br 137
(br 62
(br 135
(k 8 24 0x2dc5889d92d23a6294d12d2acb3894a8e16238ad62f2549212464bc9f89f9aa16b265272322a25245497624e27410a5691912a49ca493f4b4be83b91a24c828589963547184b51d16224ca39512a64a44c8bb2fa4145b8ab11a32c71896a3262aba27654cc10569314b4bc8e31123046589325c26416c3296232c4b87711a43449cd54944a43a92d12a234938c1107162a4834ab2194718234828d25683288d1c665832d2f2924b4a98a48d225ea293f0cb2a44a48708d415610b11969286592727e38d2116d354b5)
(br 130
(k 7 21 0x2a214e2ac7188b14925a4ad0712a28e4ec9d0c2b78a8ac22ec5b85391e30e5685bc8f20425612e93aba4f8628e311e6c44297115a10a48a7e13549c9d945292354b0af215a214a28712562ec5b93f33c2344f8cb19e41c8e8812a449d31)
(br 140
(k 7 23 0x1aa5ec4ed7f15d04129cbc8a926225c154ad26a25a468ae8693142d4449592a2122628bb24c2ac9198210a6aa5e0692624d4b395b182574558814bd9313b15d24d4716f10a24c4b8ab2ea4c861d2f1dc1629687730e51ca29751aa5c490a4a15d4bc9d9731875ecba92d2f24949894546c18a4285b0832a45b8bb0852b42a4428de25c3b89323c24625a62a5e25c498c123659c9294733c2dea692b2f24c527)
(k 8 20 0x15207f09705d7928a4a45882fa7627c1796a68c2c5250b565418ca700fe4594e27ccb08d49429c544cb6ac32c8f4bc1069d99e16216abc8853462b4ca88f14e33cc889fa4aa482c4a724a3b84d4b51aa314a48b115a11a41a4e0995e4ad96d286594a49850b15cc5253f06082f96aae97914e2a65255915955c4d56b58425c585232761a4810c12d65851d0568c54fc478a724a5cd310b515a2c297a521874fc9582453f13a328ad32a544b592514e558559311823b8a894304b4a49396131e4ac1fd492624ec5653f08d18212c58846ad64a84691e15a3b8cf41d2d))))
(br 72
(br 90
(k 8 19 0x18a5742c49513f02d234a9a5a09541d2f1c61432528394e10a5348da3225eb484bd0f12f29c9312f2d666ca28cd85f27c9f97f2ce43ca4a4e13a2148916b24e1fc5586f27e6588799248c1749189d27625464885161234225690939965743389f276214a70c541c5442bad59594bc9398d10a19260a3211a4fd1b053a0e194234cb06935441832a5e254234c94b45b4b48b743579065886214939572d25cc188671511fc6097f2364fc6492351c0711a49d07f434354cb23223220c8d0a98d243c279612525a48c94731e41c979212b4434c904aa0e968419c611a41c5656912d54cb39492ba4a4868891c62b49086483f91a8c90529d87)
(k 8 22 0x9d13b1314b48c93221e234b107e25e6589306f27c4286297613a13246877126214869735e42ec469aa2a61a46a8750aa1c46787f2ae132ae89511a13e608851268288ca4615a0ca428379965484c8ad2ac09320cc520e25e9687509191a6a90d15d24e59cb9a0a1524bd4712a30e234b111b1622744a95623213a9195a26249ca189f2b664c9d9732ce46ca3ad653821c4ad2d2b43b88912a24c3892312d2a4659791824b85884989685a56d61d2f24625ea884ea4e10733d6b067a0e8282192f51c4bc09d2d28e49c49a3219e2f88f0c6538851824fcc9))
(br 83
(k 1 0 0x0)
(br 67
(br 135
(k 7 24 0x13213a4087117f0be0b52b44f86d1564182f8de16e4a8891c60e24784a8c51842ac3146522c2d496a32348a904e86d264468a90c22ac5b0418b511a22c9191d2ba2a49685719e9d9492722aca39af61c38c5aace0c52d4548ab24c2b48c8ee18a17c2a26296a4843b8e311e4282a4d51921dc524ab16e2d5251532ce584718892f249527)
(k 8 24 0x9d09957448c891aa0954fd0515d2ec498a904b96a4f89688d2b44fc82afe0b54fca98ad13209da0a32cb51262257f31e38c27b0e18aca89f91e0a38ad2d444a7e0ae918a391e5fcc39951264184fcb5176382bc97f15a11ac382b91632ca996931e65449ace1dc2e6265055ac12a5a99224232525091a4a324cf06552352415a6655116120448cc132a4c52d0b524c7188903f96a2c28296b0ae24cb38c513e4b46a99627e224c913f4946142d50515a38c9f9251063257f0992466787749c2a6b796d2e2564828a1a522144992b26248ca297f0971823246a88315a16a54a8e1dcb389191e8c84b4254b54fc4fd2506920cb09190b52b42d4cb0651fc4948932a24ac396b1261dcab))
(br 90
(k 8 22 0x2241524686591248c25c6f0a612e4c865ac21563382d9c6b684b9161323889193e19438c830850514b4ad13f15a1628392a0498c14b42d0ea144c29610c2544718a891227e4584287a19256863c6d05b2b4304c91041b4a389512e2247121aac84a820d051322e92f1925543692321a2b5450568861fc2b50523225c3387125a2242c49512627e7184992d11c2b43052d49c61caeafe25e25c6099607e0ca4f86f25a45827cc14346908318719c4592528e54c4a54914948c38d3f15a2a6968a89922a2428448951963885252d49c2b46494d1c6276499274850f)
(k 8 29 0xad896aa655c3889592741c43c56a8e1aa9089d81c50f61c4789712659cab9051aa4d4939162424b4cf08b05688b43cc50fe21e58855ae20c2b097d049a1e9386293e1565d855aa24d45b825a559324d4184b713e214710b125c0b12a294a1e5c40bd1d5544b445a322c252496a9a0e32b52104093282aba20a2c42c44783899631441a5a21e18896a3210c3382d90a484a90174552642ac8d062aa25490d2c24844baf21212a5231270ad2648684c91a464c902a8ba0a91164fc9587118a4a91a1441e8750b11843286288f112204d51062425444d09327c2343152d21414c4585891a368988811bc12d43cb149c1126297625c24e4a8468970de184719211065444c8aa648a8a1a1325ba4a1562b44490d246414c1))))))
(br 134
(k 1 0 0x0)
(br 142
(br 145
(k 5 12 0x718b128a53482a6661caa92b0c526a2a4609552ca4b4bc957292ad943)
(br 170
(k 3 3 0x22e2569f88b)
(br 180
(k 6 15 0x12729c718cb09d56c9c8d5a622ac4b52f26646c9e9170cb2ce4f42dd332b62fc4f51715220ea48e343c45d2b)
(br 62
(k 7 25 0x10212e60a5a0a44985112d1944b55710e4eca4862b4a25a5492707f18a458c7962152bc84c4c111e154a4861152604b88872425e48d32232c31441ca5898ab608341d7d32217e659535745252713b30449c5fa2e18a9e8e343c5748b9aa040a0e152468b126a32d2d12e354c891b29c2624b4959430ca65a661460bdab6839592fe5b4b8965322524308e35749e8ad196127314a70914cc27e6288725632d3110a2a505)
(k 8 23 0x5849893d2865243148d16e8b85fa761dd0724424c6112d44429d1b20a0a494e50c8897f0ca1dc0d83111232c9127a59c39a4e2969584fc6588f31e5dc4446595652c5f8b12c29693b19e29c9392f4cc2449693b0c21493149f92f2fe2dd1724e38c83a1e22e22e354628e632c8291114e20e524b78c123633c3992b27e9d8a4a1ec38558bf26a49ca19070ee4449d95720a22e96afa126444314314a718220c97a5a20e6a88916225e3b89f91e5f46597f12d0ad52441cac8ad1621cd3125e54c9993d22e23d0f12e38c8b)))))
(br 135
(k 8 30 0x575492a64bca39172662744492d1922bac584a46a97e5ac49c6293a21c378972924843885f9562665d8a30ab2dc4a8468bf2a44ec4695d1524a50708d30426662a0a2ba4848b95b2924ccad192988839331811314455d18222262825ae6182a485f992674568aea9a152439871495e567088ac220ea489326651cb506588d17e4e88f13b314d297d1174444cd4d0cb4842c4c10bf324a490515a14b5748b959266176359671925a85aaf20b132d730b395d49c9997927e324b995b17ea288b90e9e84a4a9a4e5ccb28ac94d156514909962fd191c648925)
(br 146
(k 4 9 0x648d7a5628c6293b1763548c8cb)
(br 147
(br 140
(k 5 15 0x4b44ecaea0e224534ad0ad1dc9116720e3143992625a388951aa20e82882a664ac2d4cb)
(br 170
(k 5 20 0x6f25627cb522e62c5657f28a5b42865151157445d493362869184f9162bab39332624f467877)
(br 130
(k 7 21 0x13d15f0ee26a57d2d0ca25c1ec8313d24c428c91522b417d6715f4c44ed5341c9104c8a72ee2356b08d575111314ccbc82745753f0910953152d1264ec2f96a10e4c8770438b71264a94b14633cbaa6695825c389232d4cb)
(br 62
(k 5 17 0x18a214588d510724cb5244be8770d211c2d92326245c65933)
(k 8 29 0x4a8ad050c9d52c2d4a1a7630445862926838a5afa08912a83899116304468ee2224fd613021ac20ce30538c92c21c4b524216a83852cb525c1885aa7a5bc6789f0d61dc3249518a5354910e1063247306487110e718538e32ea10e9f9a325e3054308316c60d170e614e9e87713d4cd23010646c912d51113e11c6286b0e64ec3b8992669584fc4986b3565a88732c444a192b4c42b43b85a85f19e28c3ba5614e12a2d629d07444ac9351aa14e3884191a20e328a5b2a2b4584990a1a0e62c978a3236564a393b2be54da31295242542365aa229585a99620e3b9222ba4fc50d292924d4659590eeb6811a889229893d05b89d2d4e310704194b1aa4d4a491b244ac96a38c38c4292f14e568470b61dc524b5abe20e9e93114332c4b916111292488772be564d193d2c232d231071c609a41c888470e24f4b513212a988ad2566481dd4b10720c22ce319648c7315f45d2d)))))
(k 7 25 0x2f615f55d0702a5051c4be97305f45c22cc91122b44e8bf4fc9082568888b2ba1bc8b84d4fc871175a418a8b92615f4cccf0ab8b2a7e25a2555d41c998bf4ec50c4455d31e4cc90a96322224568c11164142257b2723b8998bf51c314cb13f46c8c92f)))))))))))
(br 135
(br 112
(k 1 0 0x0)
(br 92
(br 98
(br 130
(k 7 19 0xc111e1062625e8e3274468750fa16e6584684ea825a8b48a2226574838533021f4228e31962d4710cb06b53c08e9da0e1f492894aba23c7193e27628c4ed07246182658e311e3b8a09022c24ec9193213e4ec4792216a44d490c10c14c4899470fa2d4679071c654911)
(k 8 34 0x16a09f2d42288f14616a08a0c4429990449d1b125441c7504e932be84297a13a2d4a79070b60c8718b524a27d810b5105110b51240c42117d4c43e8a08b509d20c7107157413a5e8c22045884f812511274479491465749888117a2c4aaa9a2220ea5a845162488264928cb2d45109da5216a9ea72151494445731414c4979471c64ec9996116a5482a44197a32c4f820d252645893b122b484948993b0d64e89294f20e1cc9d9130b62146d0d21442d428932254408b11224687196f28e56c3e8b522e4bc8988d2ba4e465092a8a1522744a89110e3684e8860da4685f19e5843290716a1a47913716f514488cb0c221449c950ca1e49c881152234c106f14f2444e44445d2742548d08b6344e4bd06f524515330fa13a929170cf17a2142f8511025245baba10617a838e322246ca30830932744085119e304790c10931449983999624a4f85b22210e678832a4184469172c51d))
(br 113
(k 1 0 0x0)
(br 130
(k 8 29 0x4e8938a784ea7a434a491124a182988938ea9989913e6582f4a923c24a4f45694914621d33276ad84e92751c8d8939061529f8a786a11a8381e43ba0e5d8308c10fa2b44887516a0ee9893f10641c5113d2dc2f84453d0cb4e4c7973276434ad8479522ec9f94928e91822cb9aba2b6a09492220eea28ad9524fc9891b246494a393333c41c4e8931825f8214cf126234268c113a19e9388eade22c4c94f44c13a175604b50e24e50722617c3d8af2925cc358cb26206593a2dca98af15a20527304ad93f0c115d2bccf11e2fd29)
(br 84
(k 6 18 0x2662261134c4932f4358bf15a41c514bb0bb19e40813a1b52509a584c2a6633c3a86b12a2b483a221769084ea2e1265a883)
(k 8 28 0x9d1624fc9183d0bf184898850be226678733029280f65043884319e2bc9d0cf214275130f29293b29a9c85520e2262422145052525e6785ba4641cc4883abe2aab68ada661235449c8c917e1e483a9e0a107a4e8615650d09d0715451104e52505b1965b93d155484494391212149d0f2126238a306b2c51d1331212de574cb08541c989472264441854bd252aa48d5104ea3a4c4999470d6544cf49c19e9095a13a484678930aa194989110e249ca88ad24408f4749191320e20c408992225b95f07a1cc1588508e24ca38bd11a4a8468cf042a1aa089509308691a4e8a34cc409470e25645698215a13724641c7711e14ca693d2e611d2549c8712aa22ca112632c41925107282495511924449d10a2fd29090a1a07919e5b8a315e44c58a3a32c4280da679330f25b88f21a214bd04724c648bf51409e89e5b48d2524e92728a5a81e44448696a4c4a28ad544bb)))))
(br 87
(br 113
(k 1 0 0x0)
(br 101
(k 7 19 0x5883ca4a2ac3784c49d2425149d9130da17cd50b511a1a4338ab13e1dc4088f10a2451909d9628684ea3a16a1bca387723a4a44796e16a8282344e94d2d24c4408852429291202c48f0c616c4a8a117e225252422ac8989f274a90a3a1a2ac3789f2624843488123a414c1)
(br 95
(k 8 27 0x4943d8a682d47b10a4e49d93115628448ab608c868ad4644645115b17c9088c9824fc08d305192d25143c9112624743889110a2b4909125241c41564490a20a6094d0b509311e1a4852341824995b4e428aad8560b11ed5d15b1625153108d10a4fc448ad96a4149094515a3985a92152d51093063126308850b64e81328c91d24c465310e617c9f8c114c3044648926260ca49112da48482b1606d2525243d853cbd2c55128a4357306d0474a78fa9280f88a1c4a493b2224e4308992324b4b11822b4a9)
(k 8 24 0x4944a97a4149695121a678170c62dc4594f1920851aa0a927444849a0a3242584449d23a4944b430ab62447b0950f6288a14cd4f0d54a42a4b703e88d10e16ca693d24c64921122284428954648f0892d4224c10c11422a44e9212924952708906792d13a8993d29613a3193314c609490f609944c2d8890de3543d952234ad0b70bd254184b520a57c319271522844693d1aa2b49988e03707a22c9e93908a09c3085110a524388d5226a78b728a2544890d142588324891822d46a82b65aaa2588650b291a51c8b8b51161ecad0cf15a31851cb519e19e4b46097a4346aa324cc9e95f17c2c4112468ad0a391a15a4c89133c2a25691957447a264f424a2dc3e94f0da8993d2746ecd1a6652c11a4eabe49c77))))
(br 137
(br 113
(k 1 0 0x0)
(br 62
(br 98
(k 8 25 0x1b4a08548892f43488390a304574b52e213a2c4838588692d4b28912ce5c441c8514d48c515491124c449cc11450ba114791531825fc4495625a2c49897f1124ecb99651564985592732d290b8aa62144e85891248c9384f99e4a449c9317332d2513b125204610a90b61a421c2892d19e18485122156608a99451823c856ca925a33cbd0c132c49a3a2622d4609231120bd56cb28cb1125c458a3a4682ad451262f4468b115a6a84b52902d469156838bd544104ad28e534498cb2920e29184399e5d42b53108d1322a57309911a24c2ec9f1442a44194911a408988ca152b885b8b524505)
(k 8 27 0x29a58945147254908531250390535349183b96e1c4839765e9310b7474488c10bd2a4494831960be2244b96f23a18ca38770ea24c8f0429211525fc6098d56ca88b51125685d8448694749d04496248c568852da16e5e8c912630430a1a2924849d8790bb25c418a10970419492c507242242c28632d449d2326212e6085894524c2dca389323c2d50d19628a4488ca4a12a1228c9920a10a616c2d5654b4498412322044c8c924a4c4478e29482d456a322848693124227456cb10e24fcd50b709196a54c8691b23a514c2973050a0e548952622a6948b9a8e494324770d5194bb09d152568948be20c2dc7119618d050950b54948d0829524342b65754124e474948812b4648990ea0ee9287116225a2a45e92a13a254318931062144f9275145e51911d20a25454922095434514ad3042dc8e925224cf))
(br 72
(k 8 30 0x252969512ec608c91521d54f514508cb2f219409f41c9188926218460875106354588d215d4a448cad2641f8a9196534c50ad4848682c4a798a2645691a24e26456883232434468b119225c6092121422c508b12544354704693e4c43a883156354a2897192304548a110a8289d8414c523a4345b95b1343b86f112214a389713e32c224ab15228490ad62b61ac3c88d1623249090d2522ac6087112e1dc448a128e20c93093a525e49c96f1261c4a885d8ad27e1343094d26222c8298a0daa38831560ea608cb1922c44693a0be24e6096112e41c4685da3232c534b1112354868628c1083a4e574305534b424e2996e192a68b3a4632c6a826912435291651aa9096a083314cf)
(br 67
(k 8 25 0x9482883496e464b985b87510a415651192d4a48504cf2a4ad08b13a8e9250b524c23a4652912a33c77056a0a49d4709d18c3881bc82965126484bb28e14c3086b0ea1c43189f13a4785684e8ee5b44a86110a24c64a1a2a21d43886113a4683c8b512623c3888d1524185689d16a4948904592a274c109f847af6254bb24e214469aa05f1274c52d07e0be4282ec7913e4583c8ca25a8c842842976464690c20f26786796e4e41344305319e4e8949250ea4145b8850b22543888b0d61944f88311a3681a5051234a4b506923a53c8906b1165248e89512d49c2d48513b184549820da4148e83c8de152299270ca22c4e8851762d42d4c119e4998a19e1844590d12619e939251922142b48d0932ac38829952354a1)
(br 103
(k 5 16 0x12e27d2d0ea324828c51624749c9250972a4428bb0de15241c93)
(br 144
(k 5 18 0x544a293f2ba4c48e96d10a24cbb232184548c924a234938d5)
(br 98
(k 7 19 0x494b2929514a68588495235049496f2a29689307111a2546d0ca25a8c84954527623c4996929a2344085e9964486103896a27e5449f0932ac2ac79071195391450932c5710890c62544089f08924c558652ca08a5888296a23a2f437a32264a90ae8e25148c91d0de224c289506225a408498a216a588a2ae20de2d4468da10a23a49952185070ab24a51ca889915b0bd494a928a282544a3a324a531)
(k 8 30 0x3548c92315620cb513e1842521164a93f1029688f0ea2f4a297f0ca32c4494715124e254a385a8932f491a4a5a43b8928c2152989621520414b49296a25a3496d262388225291521dcb4858a464285a8f224a5b8588b74342c51d20a0a2a52594b10ea56ca48bd23a14c378610f251c8290d16a5684c85497a51c648b11021c423c930ee27c2f45351d2844584b498a32225510b71aa5fc6486108e4c4929230e29490d0bd15a8282249faa641c9186112612cb51291051192d5071125149892328e4fc951510a115a2a4498992d24645bd072ee4c52d24a51c44a4e5d82f465a4a24a4589521a4748d))))))))
(br 113
(k 1 0 0x0)
(br 142
(br 103
(k 7 22 0x6292d1165a4c193924227656cc11224f44494b0428fa14c3388b2d225a2447911218a4f93924221a6083e93a282399190832c45748d41c998284574ad0b72ec4a8732969b87b12618a458bd07d25c2323e8972c4594831dc28c508912a421d25)
(br 62
(k 8 21 0x5345b93115b1622525b83aada2529084d15b0eaa489317a8383c8a125441d3d05ea4e12a18d071626084b90512a1e42dcbd12647841c5b8c12c4830c10c12c4cb10713a20e5184e8da49c4b9211822c4419521274ec508bd354102568a921a3043287520a0a92b45e8c15b49089d126354bf0b11524148d089060ab62b69ba765944fc5f8a94cc5056d145584276a292245c15283aba2ba20ea093a28a6584dcc12c26345488f0ca144aea9225228ab28bd11232ca089d276a78a4a461022c454a4a152152ad8b293a988488ad91a4a45b89f0955040a217d3128220ca31022ba5882890a1024e846ade17e6089f9522669181dc8515265853cc154c41c3ca4e968a7815616c41b02658c097e594a798241c5e9254f4c5)
(br 72
(k 8 34 0xd25691122e4f43a90512603596f13b27c9c86117d4f0ea45c5189513a224418b71261066084583c96e0ca5d86141c28c4f907222184418a26285694232c2ecd50c52fc22c6a80b2b29492ce5a4498bf2b64185f87a4f4a785124641cb189c8ca6289d1765883042b87b594ad97509e21c3796d21a26e5b89713e2ac8296f20e111314ad0b298a5f8a12344b45348b27a6bc4f97712e0834a4448a110a444a4a0e2c4468cb22e93810e0ca4991130e1842696f53c4198a28446963236414a9137023cbb11645c3d95a1ccba92310a96862aca2244a4970ba1d44984b9464e42fcb10bf304558568c523417b4b4ae98a8282e28c88d53d3b08b32c2c482a1a13a508628972da2ac5092a0531b4448c11625b853d2d35453c6586d0f62845d8509260f65f88d20a548658c549d33)
(k 7 26 0x56c20a2b41e8d50f65497b06310a4e89504e91250a6627c13aad9461525b91e25c558629822f6b7888a4e11e11a609172429e84288f17c08b3048c96f2ba3543d93f26256d3728a4845649988f2dc4ba520a110a4449d8970ea0ac6a8ad4cc17c448c10732b44f98a23245d292fc222549191374b4b39490be11e4285f8bd91e2a4c518b49c458952ec1dc8b91114249c2dd2924a24c444a92f623c83))))
(br 134
(k 1 0 0x0)
(br 94
(k 1 0 0x0)
(br 146
(k 1 1 0xbb)
(br 90
(k 6 20 0x58d0709dae2464aea8a5243d88394d4f42e26099627a44862971192525770bb48c32d670cb1126a8870c527a99955027ca128a838ad2825e4b69670ea53c1789309493d41c9686d2826293341490947)
(br 144
(k 3 3 0x1310ad2ec91)
(br 101
(k 5 16 0x23c20d4d222232a28938a2354c50b14a4464651173044e87912e2fc558a1)
(k 8 29 0x11616b0bb30620d532c69b9234a4c584dd5d4645357930a18abda5a15d4ec3046293b15a54d2d2f22a45acaeaa2828574cf0c541c990835045c49b9412325754514d2a6aa8b8a6651c19e15a83aba304a097f1295c499a7a45c4dc998cf59c2829b911224153304305712ce33c3988395a2a5051124646a8b12841074b5295244b41769689986f1072344a896aca19c418bf12d14641c4e93229a4f97125e62841cc533c44894a7a25a594a6a8a324588a9105062a9e968a2a9a28ab39731652245888319e29e9e858a522ca53d07192888418ada5a8c8255112a24a4a2aba05891131249d2d3144b49d0ea225170c116256c5f9171062ac648a924c5ec9488126e1c4c29672ca2549c97128a5745492722e6a92204b53724c4653b13a5249109b9074b44f8d52e256c418ab0ab2fca2941414176234379172ba6291913a2c4448c91564f46a89a2a42d8691f531)))))))))))))
(br 144
(br 134
(k 8 32 0x8e850d2f33c4486791d29c258918be256bb895a8e19e8d8730772a248c2f88b11223c4b96d0ad1cc558b518255c4f8911652869495b44c2358904791a11a5687d0ea494498d516a2ac5f90e19e2e68995e23a2863897611d50c0692d46a89314e33d1317e52c64a8e2865d8fe2a29e81723046791a1fc4dc651aa4ed1d24a2d43889d95e544959474cc48c318cf1724bd4505751d19e5043fa862645aa0e0b919e44c4f94725252d370fe244458750b92642e5071132ec5784b92b1965b4968ab4cc4dd2509d2d4b70508992364b45a87d11251c29d230b92361f46092326e52cc915b19e99867a2219248a7641c6aabe0bf4cd190970b50a392e11329c890be5e89ea222be214c115e21c265290ae14e3d89f23a3f84e97217e4982be538530ca4a43b9733166048e93b13e44c8d8bf15e3f9aa12e2253715a26657c51d233265bc51d69122534958c14644cc5e9231269784ad2941cd7)
(br 106
(k 8 32 0x1270a083e8a148caaa5251c4793127e898b791a57c12329d271424b53d12d12349c970914ec3d86f491a0e4b451889a8245c558bf26a20e4fc969351964ed5b0a12f51d1472a41a45aaa2083a5212ead9510ee4745588f0bd2fc518ad26e29c9d0a217c3d92526211c3193515251cd702ac9109f44caa94b2fe4ad292b623c4b95f25e08f2851d1462f41c49a97e12725a52c47a522fcbb91d1a45ad310bf2ec468a927651c930bf1ae44c8e88d24a45c730176b1a2661d231161ec4b9512621e51910e2bc8d933)
(br 94
(k 8 34 0x1422ac649692462fcaa94b2be4ac9d93126ead927056cbb11a2e4bf89ea7e838bf4744d49faa22ba2ac730a12a49781f53f51c4f511014e8387715406f2a4a728e2052327e19c3246510a282b594516522c8897226a4b88925a09a95a3994928a1ecaa92f1121a4a19072649588ea7a6789f89f8c9224b494b25a57c9b92f2564f5250544bb19e8991d27a8d8c10a08690fe29c229765a8928b945c29c67a6605694e29a9aa221ec5f92f2aa27a919452363049893f2ca56ca390724a6b824ea096514e5ac989450d24dc9f9172a64743189891a2dc8893b4f444d2515b4b48d89eaa24bc2e5471234cc5d93a1ae23c5f95528a2aa51c9fa264f44f51725e57856cbb17e1ecb497729646c9587319e48c0f267a6e29aa893124e35caf92f16f45c6093327a8c8e1)
(br 90
(k 8 37 0xa28bb2861fcaa8a12c632c29d2d2ee21ca491709182e89f5bc60a6e504a98d72861fc0de6146b89f10e13edb95d0e62ec2fa52324a08c14b441d4d2ee15327d8f1410b738ca194d4fc624a18ad2ae8b85bc96a0e64c38d3f2aead86591a89841cd72fc26e38d134ecaf92f05da6e234bb95725e57ca4a362925792b04fa2645ca8871a0e8c84292d2222846594b17e514a887b1264ac538d72be4dc97a4a091a0e20e12e5355d2ecb68539ae4bc92a6a38c5787d31e4ecc088999650c469492561c68c89d22e9382bd130ea21c5c93b1924a46b94b0e346c4647f15a45c9b92b2465349695f25ea38389291370e22dd1110e2348c9252769e84952717e246494559ae4bc3e9192da998e1)
(k 8 30 0x14e14e274a287d18227c46a6e4fc44caf0ea52c7195723657c9e84d45535c979310d745c44c839410ea1f46b97925e45ca904b9ae4c53306787510a29cb7a265d89180fa839572764fc9589d4b425a574a286113a9ba260cf235230cf49c5b95a0ad38cbb0b92a42854117e2ac38c2824d43082515e3e95a5543f88d0b915a67875137049a0eb69892aa4d42a93b1ae2bc3f94ead8594679166085b8aa8b728633a3a95a2bc978a70fe2e418cbf2969482a83e891107172458a498221c41cd72764ac49d3f15e5687f1412dd3d0898bb33e63c988bf0fa574c4a6e38c6092f2524fd1b1291652aa44ca495a1fc274c10754b4938a945c1122da568af2ba534939411c650cc28d71968892f0d72ac4dd232b64c4aa8c14cc70a3a13541c8b93d464a3925)))))
(br 173
(k 1 0 0x0)
(br 147
(br 130
(br 103
(br 131
(k 7 20 0x15a314988af9370a125aae9632464ac29c3b29620c9112d50415a898c51cc2ee48a2212245848893176648284a88c524422d2d08e14c428a915a6086297a17a2841f48d13a3249c8c1116444504ad5e42ae29c9115d4b4284c90e64acbc94117a9e89c94127a0a727420d3913e58c95aae2b41822aa8a1632264ad3928a5e8ab88324424c5e8fa2ae29ca90948915acbc963444b9)
(k 8 25 0x25a55caf91b096a56419292d62568884292d2829288d92551c66cc9a9e10ea893315e0b92ee8d9af0b915e4a4b7b3664c46d8312e47457c244ba9514dc4ba6620c4654b0b948cd58c591944415ea895a26e2bc5eaa626e5c4b49930ea54448985262074208ad2a6ab8475372de54c9194765c4dd2d0aba9e4453511d232bd82451109f48c2451d1234f44f5251571f42e49c9452f40ec4e55f2f6214c58a8a4a17aa988b29666caf59ca7029d514dc29d4526a4c446488a822de4a4af088a8a648c08a7a6e48c4b8832c24ad3906f3146081f43788d2f2584889511922c6918b753cbb85387d574988a8a823052d0539525144a93910a3044e8a795a2e4918af2f429c4e4bd2465aca7a8e0a953c9591949513))
(br 98
(br 92
(k 6 16 0xc084f894aae09c4ec9496f3050712948c20c5104598265860a662de48c7b0cb20e2f8379522e25e9470bd4fc4cd11)
(k 8 25 0xc109948c53ccb0f615c5d89b83eaa22e291953171232a6883aee26ab4824c9f30427c539962f51324a4ac53c918a79969e89b94f4c448c2469a9312565fd132d64ec418fe13153ca68472fe10e37843a46d78968cb1062dc518992a20c127c359311131bc54d074dc24d3b24a5342ec9693129e9e8a763c26e439391825749290727a2f49da7e24653d471250be0ee13a65a6e9983e87f0c153c9f89f10612b21d3d4745754b2be0abad62d69a94d27a316a593915f58ca9a0e2be0ee0ec4f85f4dc62d4b30420eb58a90ca988b1834ad654c9894b4fc2a24f52d48c13ea887f18129ca689bb2e564b489ba524e48e96f27e48d3b09bad64191911316f4ec2a50759ca389d89ea5a95813d4f4cc25a839670ee464a69691071134fc8c89ab2a534b5aa22665489f9064c49586544491))
(br 93
(k 7 27 0x8c84b55114e050ac22549698f2de54c2651927d1324a5a87b26216a254c90a70a73253d02150729ca08a88fa4948c9aa2de5e84a50707b57cb90b928244c6a89517a4949da7e1723281223487b2f2af8732a64a48993f2825685b53f27a5bc5e87f1524951d04e8d557c918ee27a11129c9d92265caa9251195bc8ea660ee4fc8709f95325d47)
(br 83
(k 8 23 0x9d99654c3e85785491924a98a661a42669892220c444970b4a3253cd709ba9abc888ade46c53d1d0cb35e8982ce489451451375454f30a5ec9ca6626eb787f31620c658bca2635c9693548c83826a91aa24c42d4b894f24435d7b28249417aa8ad237a8e85555120e4c59917b16aae855d3337a9c88392327622cb916b2de664ae8bd05e18141c419612a20e42396f324389790fa4dc6587b2824952d07b1ae55c96a3629a52caf4f46bca994f26e2e45199b0f617c4593b0b906f1ed230932264ccb38831962b49703d88b31e8387e2bc5153113b26646ca59671ae32c579455fca3a5212907114c9112620c468419ae4744c89e9725342e5690b52b41b44724a27a3d865a622a49f)
(br 107
(k 6 16 0x1824dc4b9310b50c11fc2345bd3724623a658508bd4953d05098238824aa787113d5bc932e427820d3d1292e49f05053d2de184aa91325c609312a62e54709f28c27e9295e4e8ad)
(br 87
(k 4 13 0x2a42e49e8f6284569132742892908e17c6093f)
(k 8 32 0x6f1724f4b184f28a4ec4b87f12247429e898838954dca5885266608508da2824c8608ee1ed292625a4a695f17516a9583e8488ee4683b9463246a841d1354413c5a99602e8d621d2b2a42e4bd07d0f60cc1f89514216c3788d92525c1ed5f02a64dca294f21c5ca564e4afa66b79232ce14263c3688d1024b49d8bd11628c4b97f0fe8385ca7e23a504438c12464b457cb520c1069d8cb27e2146a92d0fe4f84cd2b2225682461ec6f13e5c8952221fd830388ad13d2e46f16e27c3d8952221fc91083a7a2849faa244c1826582988b226839311072dc5183f9530f625c9193119621c8306f29e1ac9893d16e9f84885b9072e48e8a312e3544393e0b71acad4a411b1bcc125a4a42e523133252b3860aa23542dcad12320c16753cc793b25a354d586b15a2dc4595116b2462dc911bc4189541c5e8a787b20e4a49195113c1fccb12344c4b8ee4e84ccb7a5662c9494f09744d47)))))))
(br 106
(k 7 35 0x11925a6b913122065a8a4d51312253c20e5ac9793d244a19611621ec25450a465046584e9ae54d2d09116aa885249113a4b853c4489f2443d89728235c5452313a9b8a89234c44ec96a3209f4dca0a7e1224dca993b474244a292d0f64fc4a9851624c454cc92761ccaa8509ae32d5d13112d48d170b525a43827c894e41b42559b2bca5a52292a38c511a4948d933)
(br 98
(br 90
(k 8 29 0x1122220da465290b61bc468979125dc2252513289869021caca22534e18469964ec9c929544609af2ba9f89493f46c3d89487d28a8388391127e07b26e5f441875292968cb14e9484e91225a8d8a691a488465072e2af94b1112aa4dc4ad251322349c96d2ba46cb48c12e414ea994b0fa554a084452d2c62243c93f11a5a5131292e45855d094a0e9d896a561794dd1b09310a20cc124a5244a4cb25e9a827cbb9410fe888b12f222641d2d11a2269a883a721225391914546d2314d09faa25d511232494a1a2e2ae2369a9c608944453cb922e9989a87b0ea2b458a7a246a38e1)
(k 7 29 0x1069182f494a266549c894a9e5041520cf5345ea5a8998f25e17aa7aa225ed78a691a12924446a0e51c9182764888d4b4a08bd47448ccb4649a84893f4f4b59331af45c14d4b4a293b26e8ca4a1134651b11908d20e0cf20c2352d2e241d19544d78e312d1949a867a3a2469493344411a88abe2464649491d52c708544832265ac999970821dca788d2565749293520e4f4b9))
(br 94
(k 8 40 0x44d1114d15e2d40d6678bb0be214c997727e22c66ca794e3364b4494b515a4b89688519255cb58b53125f4a493f12f2aea096115a444aabae25a6b8a7a6e14e57a2614ea5aa205a8af29628c458ad1961ccb1176a886b94eb488c8831762549f8a10eac188893a15349539014e67a4a8997715e8d8ac8d20c944cb912525652c5c96945c25cc116f48c19e4bc5a86915e25d131ae304919174d4989071c218253c3a97910a2325489d1724e4398974740e11ae4b8bb0f64c435c9d11933c9c89fa2e53c5792d2be52d2551c0774442d4d7292b495d0929ae3254d2aa1ae9a8bb0c9274678469724c49187d22e4bc609394cc14e3e84c9ae4e49895116a4b4998731762bc9a92523645d3d)
(br 163
(k 6 27 0xe115e4c45c95729235c958cb32a1d4ba95512a2749193522e095a4a5fc5691b2ea21cc78891c65a8cb12629c4e8c12d24c4b794525253c6795715e48d13)
(br 74
(br 141
(k 2 2 0x2d513)
(br 156
(k 6 28 0x5851328660435c9726a4fca9a5a25a2c4498872da508cb2b22e45791729a38424d3b4a43288928a5a8cf11a4ac98919)
(k 8 37 0x15e022c3f83289849276444489192c43787b10714e6488107d2841a49b9260932d427c7f3042468985694e8b8a3029c3489326e899624fc4085893f0fe5b51114620c5509115a32c5096e14e6785690e0de578774a41110e2205292f22dd130cf21c3f86795e2268b8722343a82222e4578c15bcae99e8e8122a19592c20cc5886b8b65552d2d257ca582d5071074743b95528a9b8b910e5e441d2315e32c2d4831073244448e8fe11124633d2928257438879142304649791021d49fa261921f52b22e3849d025a9b8a70f648c9f96a949691c2304a092f11a475351130d654826e27c3f8a71025043e95d0b516c8ea5a3244dc8708e0910b744c3ca5a2b42388925ca5a52226bc8298126a794d1125d4b544c5394b19e324979410ea475350ad1dc29a41cb508e5a4ae87712e5e4b10472e4549764c4928a68af92e26e8e9852464d4aa8bb25233c8b92f26230533)))
(br 90
(br 158
(k 5 19 0x7b26a5c4a094929a52c4b52315a949391124ac438cb15e46c8b925)
(br 153
(k 5 18 0x29e1721b44b8a6942274438e10fa9296f22e5b49c9292aa4bc60923)
(br 78
(k 6 18 0x2261f4284538272224fc4b8590ca1ec284418ad14e2dc4694b41c958cb24a96896a3622420c348a107e224a08b915e71971)
(br 139
(k 4 10 0x119089a4a226948929ae589350ca2b4a192b)
(br 113
(k 6 22 0x2bc6040a648883544918390ad4a4328458d615a3e860a361d412e1543591b17648c9f94329e48962246399414b441c4b4930ea48c8d89928444857a4a3841a49294d28a4a45789131e604b903fa0e4bd57)
(br 141
(k 3 5 0xbb44492a6a2be4dd2d)
(br 145
(k 6 19 0x5252d04893510e2e460a52a79712ce4dc44888ade32c1494b460a9e58ca19572f659cbb8c91628993f2be4bc46919)
(br 96
(k 5 19 0x1062c44f91916e21c3da5a2e45786f2be52ca08e119223456889)
(k 8 32 0x58aba1ec4398f2be4ac48a9a13b22659ca69b32f6324bea0e5bc3d9531ae58c6587f30a20e4644283685249794f14e1b51308a0fe9aa0e5089910e1072c4d712f324658838c92b43da5a226578968d74fca5a520c4a5a838538f62c45c94b36a5c49f949041d352265d8932ce50ca492b10632c13e9aa5235c438af2320bb14cae89710632cb39432562b46b8a9a3230a589412e2a6aa28884a4ad29a4bc5796d2564482da9697d302325132ce4dc3d9430a14fc9d95919621c578892322e4af8e14e4c9826a9682aa9a5c529282384ae9931724fd5512b1534d4578e11725b5690a72342ec9595f126162ac9a714e4dc3e94f1134fc438e1172928504a797626a839191261f4c996d08994e2b45c8cb29225a4b97f3264fcaa9672e252d29056a6e4489a93b15e32c9f8b92964dc9c9691125c454af217629a21c5ca224ac70971494aea8a0830992243494510e3845c8da41cb894915a58577)))))))))
(k 8 29 0x9d26e18207d41ca11390fa51457af252ccf1114648d8bb22e14e38c5791b22e3842bc3d88cb320aa648489851ae5a48c92329a4bc51553282a888e8991163a88ca2e226ba9490832ea7195a32d2d0d71372aa45c4e85545514d1425158527e48cbc97523a26e53c538c92ba35c5ed190d717629d5541c444a296e14530a89a822925349f91945d2d2b4708709724e529071a0e0850854444ca5a5688ea8246c8b91911944c9893923457471822289aa65249183da0e27c8e92f11a29271883982222a092b4b444d1b22e9a853c5140ea949512624bcaca5a042a525dc409313125f4a2a5ac28a5ad65689911d504182568ca4d5072aa21c578e12363245c8cb22e9e8ae88ca8a99925))))))))
(br 137
(br 113
(k 7 22 0x2e43786293e1a44784ec7d16551d190b525c27ca10a11fc5ccaf17b11a544a49112624a49a9450de2649d8b1182464cf085182314414a92b42d50d0ae9451625a93913a2a49495118a9789a90d24a464c90a92324449892f2443051d)
(br 148
(k 5 17 0x4b4aa98a51c6782b46299e82897ace2245d8d712e55c98867a3a4949a8d5)
(br 152
(k 4 10 0x8e9191925043f8af27e4bc6a925)
(br 168
(k 8 32 0x26e13a4145e88295a23c5592b1252244ac8d0928fa444a127215aa385a8ab2c44dc914fc4fcaf21a0ad2ec9292e3244951908296a434c114f29c09710a86985504a495315214f26e54a0a244184c110d444244ad125324a289b9054d40cba4ab99472b22829b99d29226ea28791712349c8912c2548c1162324958892762e450511125264bca7e17107d2f4c297b2a62ed050d22649591115a324588c10bd5149da321192f4a4911314cf14f0538c553c548ac941574a492b1221bc8893513b4645dcc933c418ab12e29eab9534b424abf93f35c5645d97d18a33d2f)
(k 8 27 0x4d5191925046a8a9302b49490bd3048292551c3789f15e4b453c4e84490a5e426e29e1f55d17a51ca11020a126a5b4bd94f5954107128eb489ba2228ea295218a2f58d1191a421c428be2c4152828c5222434bd9721474148c89723a9c866c9d93935ea795e2721f45e9821194dc9a882ad237e2752d27215d415471195e41f4bb1324885253514707d16d0528a2bc8889923a132968472e61bd8304891d12e2c29a947292554a094527223257aca26a5ca5e1394344697725a4944e94f324cf14755c2da62892aba604b49831474e44d5611922445954516d4dc5b51d13714251d890cf5ec324a09622f62d42fa2203ea825a94526e475790cf3053f)))))
(br 152
(k 6 30 0x4fc6294f29220c21d2316254a3a2f6ae94519252caf8bb0b4a6e45c969225543153d19e0714cc9ba3226e718629721529aa22222948c1272544928d5)
(br 130
(br 107
(k 6 18 0xe211a51c5e83f87113e14c9c99f192584a715e0fe5f89195aa885154f28e8c8a797f18c0fe9faf627a60935)
(k 8 30 0x7193327e23c5f8ab2565489f96a4a49e81e53f0e312553c6297133cc68ad2da5848890d27a4ec9482f53f024ab287533c71a9e2725a54717158c6289ba7627ebd9ad2a48893a2524882fd3948c18a38d3f2d413709d06f5c5251164cc4e57316528251c62a561f4cf17ea792313f2d4504e323409babe9c91a38c5f2e44fc718fe25c314a78628ee2445653d0c54ecbd96d0c52be5f843a521fcc10605373044dccf11a48c5d90d3225c49293b2925e4409412c24e44e53d13710d5756d06f5ec5252909d38d1d057c53a9e52cb195911e26e5499e5ec33cc517662c4b88317e5cc9e82d4af38c94892a761c491a5a1b30a74e49d93325251d4f08d1dcb18648b515a1dd590fe38c5f8ab182a884cd492ce25ca08c12aa20c9d89d28e38ca892d0fe4ac33d1d21a4f5450524e3182a392527a33c9589fa6e26eac89713d48d350bd1aa2b42f8772c62145a96718223c5f93b0954ad19))
(br 84
(k 5 22 0x29c4753328218a9f9552ba304474aea9226aa889915e1334752b16a2564652d25e45c9c87d2f251c6a925)
(br 98
(k 4 12 0x33a5ca7a0b94dd4517e4b4678c12ba4e492919)
(br 67
(k 6 24 0x23a25a2a207d33d372b24b4919422ac498bb12e20c5f891a8e868578fe21a64846a2e2d408d4cd0d12a5143192523a4d4d70cf12a4a4969171262ec710e34649f8d5)
(br 134
(br 142
(k 4 9 0x4d427453cc10c14dc2347d14f5ec48a6619ea28e3)
(br 107
(k 8 24 0x2ba4ccbb899a465a45fca709717a48c11aa78ab13e2564b83e84197e5a86091228e29ebb89f2fe3a846ace51427c5795517eab82348f14620cbf8af45c2fca78b53164acbf9490da27c57a4a12e28e919454dcb103b8fe2bcbf94f35451c389256142e4ac8715a44ecab88315627ab484895a51c9c89f15e538a085698264c4e8552ea1d448d4524a29eac8319aa10c4b46a8af326368589124ac2d539222614b4b3ea88a39390aa96229d2d4bc2ee14e9688b2762252f31e11a5f85f9821bc244af0b127c13e608a28c12ba429812721ad4f09716a2bc4f93d1fc5fd8508516a4e496ad28c84b87f13e1a4ac93b15e44535)
(k 8 27 0x9982142829c86115a2c4288c123429d2d53c3051933c29c9c96d24a718608e31fc9a80929722b4c19551924b47193d25e5093a67ab227a464b98b517e2e47b092a724d41dcc12240be578478a79c64ad5f0cf61c2353715620c5b45c8691ec304718b510638867ab21fc4e48951c1c633c9593d0a74649a88f2bc448214cf1822e4bb9871069d9371f414e1ec9d09baa2388b548c2142c4bf11e4ac388651321d44a9111aa3249a93708548c910aa8c113538caf07f4e451c63133604bb86499e4dc91a8a0bfa8e494a79c629c9e9731064ac9b92352c2a291976053972a79352561fc9989e9128b897)))
(k 6 30 0x830e24ec9b91914b2e4b6a7a6144a8ad0f224cb49651c62ec48a2215e4f48ea6a2a267888abe126a39290fa12e4dc8e85799e4d4af92f28e29e8b89d0fa28ea5949176968a2a4a3049c8d5))))))))))))))),
(k 1 0 0x0),
(br 140
(br 107
(br 138
(k 2 2 0x4686f)
(br 96
(k 8 32 0x1bc3f9530f22223689309a4742f25048e9532361ac3b84f444bd13711a16cc096f0da438498498872721c4109332342647909a25e5bc9b95f1b44cd1d13714c4dc9b16a85839a9616f1840de5087752d0f0994a411d5044c95516a4f4a117a46c298430ce0e64e47f08d0e610c498bd07a554339290aaae84989a1ac3b8b68e20c224c1e95d2521347941426c7b03988f28619c148772344d8790da1343d8652524f48314326614c2886f08d21c4493d2140cc4185f174314810b510b21c4792210b23a4384c91e174b905120a8680e2448c521c26c8d0f64bcad09912615ca39432824ac8e82989926e4753311e4a48790528c0e61fc9929609b26e3188f0ba2048e8c215c3584cb2e0c62184d2aa0dc948a596a0994f4a584c942a18928a60a6878a32bc4cc9f88d20e46c9782f09e17c2587b13216c319430912bc1263091e28ca5)
(br 61
(k 5 17 0x2794a858a2a622869f8578e64942392b0b652c2650f21a25e8385292641426483)
(br 92
(k 6 21 0x20a2d44e4a102e92628c47831916284a508f42c4ccbd0a11bc2843793250c29e4988930e1dc60c45a822c6878a795a10c5a8830fe1268e8a30c646c85a0e23a928478498f22244185f0fe21c5aa7e21e4c4af)
(br 80
(k 8 27 0x4980be9f90b0b646c4fc8f2f4568998de1851128e216978a310b2bc5bc978af2ac4449f8a32364ac3190b11e20c52c9f93287898a820ad1845a94a12f2a61346693d23a114499472245291623a2822bd1128e2b48592d0a522c4c8a201c5331cc24ca1a7227ea8898ac62b28d9650ad184578a196a0bd1b4cd2de8894b256504a38a553c17a2862865e90b18c3349344442c9909329446c8b15628ca588529c1b49c9370c620c9e90b2ee4448d8a341443c4187f10e63ca392b29692854ca095618c8d92d0fe056498a314b20a569252c62945a89b21683899849a7e1c4288879110fc2ba88aa621426449a0e19a578a513718c4948308728c4dc3791127ea18858a7a0e1fc4485295e27e538aa1121129f8a9a0e568a9a8e2368288e88d20a4ac8d9434c535)
(k 7 23 0x558c22b4478a70fe31437883286234a98488468569325390f1360cd4c4ab0992d41851b44429c5297a05eaba28a568b7b665b51119a2949e95526215c8909351c1324fc3f88f2821bc4592515d4cc4993119a1221c44595d29d1114a9a8264a70992d4378ad42c1392649faa62f42196305125a2f54b1262943191b41c8e8b19531268288388528c0994440dad25048e82d146144318a520a2acaf))))))
(br 102
(br 92
(k 5 17 0x438418a11251b4979690b64c88b12621e44845a0e1065b85e8f2414504494834542c2829394c4284af)
(br 80
(br 136
(k 6 17 0x9914e4b44192503c8be0c23684789a1cc6286904c8e64943695613241a7e20a4d82ac832b408c4d97324c4588704689522e5e4828912ac24c4187f1b4458ad13609a438288be11a478794c418caf)
(k 8 30 0x1512664fc5cc8b94f27e46ca18a71365287f0469321140d86f23c05b22c47a2e26d83037a164388bab60a550d31097aa247ca292d24a4e44d9830de21c9f88926a2868591d2363184c47321646c318a61391cc5eaa606617aa586f08e26c348858e61fc989261312342995331424c9995626624c3091f3926d45e4c495922e505312b62e25443190b2821e4bd0989452924ad3912b1849a91f68447ca7a3663505043abe5048291b036494a78c508a0c65394b26e1bc5595b08d4c5630af0990cc8e85712f2ac21c930fe1bc1e44586f10e1fc4d9431148583c8d223a4e43495d5a4c68c543456c4d8910e22d2579412c22ac988564af0f21c4a793517a26c2bc8b93326a26c992948d8c543c29c8e90b0a64b48d9351160732ac1cc992164c4bb96311aa98a508617a4da0e20a41c4c90611608b4bc9924a41c9f8570852ac4888308b21c4145311726ca184d88742cad))
(k 8 31 0x3091a45ca884d23a4a43288f0d20da5b85690611a4989510e0d255814ebc87b13638c85963445070ab2f49e92256c8a88924a214828af14a0be1dc13950c31a7e47c568aca0e22e8690529c3988f27a4a41850f0b614e8a8e313720c1e48b11121c1e49312911a27e455412544345051527e53c99883aa655853853a7e62c4548313638c5e5290ab3148f9430ab2b429c7111621c478b21114fc9789b082144868950e251cad84da6a24a1b5412164a48289a94125225492a2a5b8569512242868a88911e1c48783da8238c94905222578234a70e241c878790e64544983527a5e82f2434711e4504bc8af23e4a9511c623c4485929499)))
(br 138
(k 5 14 0x1415649492515d2b42e93511b2f46097914e2ac5288d)
(br 142
(br 92
(k 7 25 0x11720a2244d85049296326c878b710a10a498911252549b88b0fe4bc4784888b9024144289532ead886a561bca99060de578bd14a137294458bd26223e52d0715e1022f50f10f27242c6f08794a42d17083a822944393322e9f8ae8bd2c653c295174bc10e45c9e90f20e4bc4294a60828c42d072052528426c828b0a522524bc718c64fcd29250a541cb5)
(br 108
(k 7 18 0x122558b70de19445c8508d25e54c829421ec21c889120de8388b09129c234690509331843392d2a629c959170ab1164991f1174bc4cd0f050ac629c5b14652821c81252445251052e2133414a50b24a44ccab0ba64c329170a1494a9891089444af)
(br 96
(k 8 26 0x870ab133224979393142687b12627e368590a24142c621cce98b25654cab20a1442346d20421d1f0c5214cb89c8d60831261248296a26c9790f09a1cc429390a24a82d49526245c45c4d0b221a559590c65784487f0d624c4888518a1bc8f05795614f26e8896127247c8712a0888c25d4c08592c24e48710a2543689309a288a0a2e0af1442311113c9583584f244254558a62d429e9c86d25641c5a93309a4f5052841025a8911564bc42a5223e244c085f0a211c3185b11a4949484991e1363f87b0ce2041bca30912d43b8398d6214bd0558bd0a216c4888712a1345905b25e8b98b06123c8393d03988fa7245c6125e2d4235070734f41b4451220c2429424a4a5)
(k 8 28 0x2f94229c468930ca4fc2447b15e0f69785115615610253a0e16a41c3d0691b45185097a1560de5e90725e45cba8af1cc3145d1072542f453a7213907329e45cc18c20845388108a326266a585522c21d3d14114e838e308b12f1cc3490f24ca103085e9162dc3185508a244a113641c3387b0ee1ac8686a1422044386b0ee574b50ba4a4a51531170a64e4368c54cc83845a221423787f2ea20c3388892f11617a4bc8f8a552c3391703a41c469291565a8a312a14a5385e9170aa314c086d20e28c378952ea194538830a517a1a4b52442e8879170de14c5185d12a4a48895e44820a604ae8a75845192d0a6144a10ca2448b88327e2243d89320e4a44ccab0de0a12948b8650de20c94a5e1a44a8bd21404743c9b0f641c9c9372164ac8b92907f116478b196e5042888b8c228c978a712a2bd25))))
(br 152
(br 92
(k 7 21 0xa545c14a9ea5e564d78912c2674c687925660c0da52ada14445cad08795d2b4294b526e9488794b2b22b42f8b71365449988b14b4a44186f4342d48394b27a82815d052ba2841686921a2948713d0472b4b692f2ba16ca78830a29c92d)
(br 82
(k 8 28 0xb510e0a143438c710a216c9988715627899a2e254448448f210e4684ccc11cc284ad030517284235052ea25eb688685218220850a7a0a12d44689a0e63489e8ae91a434a98770f6142af89317330458447a0a21c5a8550422ba9f8e2204284890791421a8b29452c2434911054a445c45cc12b4610308aea6615a399430d216a1a8568aa5082a922142184398a32342247922c11b4bd0f26a28ca18b0a6615a53953056a2e949073640ab415330f65bca588ba8e58cad89ea8646c8393723e624a992f27e2253904f4a1112235750424e4b088b95a16a5844693941c284790ad21e60845cad2a64ccaa94b161286ae9353641b2568a222e438aea524143d15920e46ca39432a66252d)
(br 87
(k 7 18 0x2849a83727223c4a87b0c613d2666b4309024344787b12a8281111bc7314645c978b5234a190f30416a2864694218c4787b12a3480de569021fc478952dc2d529143061284911111425588293326a2884a8891421349e92d21a1a454c9995a4a4d9)
(k 8 30 0x25e468872c22ac9c815a39862a660e6c08631c6434a087f13650c910560f453ca28c21362ac9996a45c2353909b23c0be56aba0a221c29979106224ae86306f2ac9791711e504d90a124c2b4439468881cc9111251c9503986126623c2ca2223418a18c2b8592ea23d11156a587112a4bca394127a2841cd172ba4e41e893146224810184ad0a216a8b88b04d9b23992223c498a31021224a856a7a574a083d4a42841cd1f0ad53c518ab0fe23c4aa0a0c9a6613c24c9e90747c878a595611a9c83688d21e95846a6a56ca193611a478a325e0889434e48d27a544948ae91128224c5a92110e4bc4790216c878ab45c1cc6f30410d15a4685127a3085687112a224a08a111a409350560f43d93920a574a7))))
(br 92
(k 8 24 0x4a4182b2a2e1a49b830a16286b782ee3056545c4486f1069c9530585175745456d50414a85a1a2c654d070a507a54c9488108b1342545d13d194284bd24216a56899a2e14aba85eac282847d0710524ca185aa2e2b441c628adaca5a4478f217a3785aa521322d4a89252aa314478a128607a2422e8ad2ee56d1730452c83a5a14b45c6d0b7a0e554959430da1ac4792d20c4f45e9121254a50f1412529fa9e25a42c8b84b44d0612b45e94a4942645288f17a448528793042ea508c115e2b4a98a324a1943f86f01fd6d17a4b48d88110a509324fca18c510e1e4448da2ba4a49690615a2f50509911629e428790c21cc858508da20c56a0e25e4844884148510e1e4c48838da315410872d4ba92943559)
(br 65
(k 1 0 0x0)
(br 66
(k 3 5 0x26682860a2e21ead869)
(br 72
(k 6 20 0x5dc1825a89915a254558b723615a308438ab26a1a45e82f8e6508278de09e2d5110b51fc628608caa2830b2620e50c979113264684487b26c305a5)
(br 87
(k 8 25 0x1325a8ad14129e4d4879212b2414b08990e229e29c439730664dc87839a160c2b18acb4222ec989c9634144f54114161442d531c6508b090d0ba234ba8870e25a852d433469794a15a4d5250992822d47b05a545554998992520dc3188f21a4b51109908d11e18d1115d2049494127a04a0ec719532664a44ad1706150c11e18caa91a1643693d09a2b492a72a2823c8113c1c6468a28c20dca9823444a22108998ae4a44dd0b1332d48704cc99514438510ba2d4235552522244085907f54c3595611a4142788f0590da50c9921e3d84695310243c4e5052525049e93306414329e308e323453c45c7328423c9913d4d49485095652842d250b4a6e38d1114f294948b689a15a2786b10b50c4ad2f06d4f4b7ab26088b8a1a9630250d0b1b253c4dc8fa6a2ca4d5392e24bc2e68b90d2ad5b)
(k 7 16 0x16e2c84395a2f48686d08d15145c5184d0b262cc109b8791022c96a22418b2b4448c25046086d0931649911721e11c1f907132434ab0950da2d494a7e20a9e853d1b2564dc1783f12d042878b0a3e1794cc5dd4345c0f28688797a1b44698209a304350468e646c9694320e45cad0438ad18453a1611726c2250f12629c43a7e508c582648b8894e47184528646c4094229c21c6714622c8f)))))))))))
(br 130
(br 108
(k 8 19 0xa2a2e4ccc12da8689daaa14a13b434c126c1068f90d4f41822851f10e56c5356126ea784848588d4ad5908d0a20c14f4a14742347d09e88d284a28852b25349c95125a4a48d83ea3a7184ec9b2564842951d216838518af52409b2161ac4388d0c65291f1c65090d0958a52729e865242164458ab11a8e81bc3fa0e22c55a92274a696e1424ac295330fa2163f8418af21647c4784187f2aa47c5788f504b715314124c458a315e17c998ca2168b8a990e2be2dcaa93710e45c9988b12a5a4478af27a5346f11707511645ca1434b908309b3047b)
(br 96
(br 86
(k 6 18 0x22e1368f92b0de35c4386b0794d420d6315628c528b921603c92926c29a964f49b8a30de2ac9c88f95e4ac9a8b921656533)
(k 8 26 0x7f13343c8891d1724ac43c564b51594cc2047313221e264839151064ad8514625216aaf88ea9e35c4c915099484282a79a74ac2848f24c0934750f10f4c4399592fe53c6b8a32b61322f895a0e2bc5326c4c45cc9593b2f6474c18a315b15c9b2425643a94f45c24d1b0a393623c4754f2be2643790725628ca98754dc35c5bc6ba564f44e51d0f221a9495904e5454349e88aa3a11cb913d43c4cd5f12b56c2bea989c93d4cc51a6e16f2e45289b26e83a162be2bcb48266a095127abc8b90998f64f45c8a111e21c959262da2b8868439722144187122a544908bd0ca34841a3a23a23a99a2e29620c3cad24d84d94602e44ed7b64c399362f4931465448da522a22845caa68f83f857d1723e4ac8595122a23c908bd0d22d47112b13926cb687720e5a4950af1bc418a315615e328a895d1ae53c839420931bd5507912435c9cab222e26c992342649c83ca624cc4c55522a4a535))
(br 92
(k 8 26 0x11624c99847c718c222cad85318320c4c8afa4214a519730b5242b188e88fa62998518e32e658c999214a49b0de0610e65285b29220c2953110752c37a1a25228822c4ca3e38cb793d2962428e88f8994b447d5d0a62769488f8a52d44dd630fa51c378c6131295170e346c24c45c9b4e42c626226483276574b5a0e24271947032a3e99898a1a45c38d2907923e38ca511b23a584aa94927a4c48b85728e4cd392dc0f241c4789513a65c408a513214426c3098915e1444ea825b89892614a4dc4307128c949534ac27a5095f16a0fe5bd0722e4cc6691d26e4a50b0b712b42c45c8310b4e4948d70b74c515)
(k 8 36 0x2641e51f266554309412925749c86528a4440b752cb190738cae9450b2544a994721e5dc2b298a22262484d709b1c6ad88f8e321c24222c3e93615a718f22924847192d10a21c990ad26e9c8399112ba4e53313115e8694221a8b8ad8f646c0ad4453b272504a485695e2742687105a554988d55342bd1509888d15e4ccb48930f65348da2220e55898a2e1568a8bd16e5543e99a15116e50a3a14211a9884c9364d4ac94129a121285612d22429c89891d22a61ca391721e4ecb99632d25649c9072dc18cd71562a25650d03e9422b40d21d4a111a3090d1e4a509b1552bc9509d93138d291812de2bc4c9390a22742dca48852cab6a5612b41d0b08e9421bd3d))))
(br 135
(br 113
(k 1 0 0x0)
(br 108
(k 8 27 0x12b04da1a5053120e21ab188698216e9088f10d28492826d072525343b8890f64dc8693347445c47d1126a5048eb0624a2844489d11e1546295125a1f48b90d0e242c9088b0de60cb98950d22b4b909b04f26a1824d9424989d88ba3a4a4969212ba1bc9a93f22253c205252ac24cb98632164d49494b2ba45c45850a66183474af89941ca504d95614a5083da6a1c44bc4d91a2628f84d97214d1cd3b09b0732357308ba1a5cc9b94b172474b594f2824d488b060ac1cd0b117252204b592d14a264a089b0894eca792526a42d2b12b0af91a47431a1a4a40a2398430c65b9110a149485853184af)
(br 136
(k 8 27 0x950c611d49441d3123e5098f26e4a49b15a0c60cd2854118a2b49ba760c241c730de23c8b88b306061284aa8c53023348a8ad1166b822d07182b989296e26247c4a87118a1630f61d53113a2549496e23c20c8b0b55cc9b85a83089d156204b99264d85586135c1bccd1834548b92220e5189894b2bc2926b99309327e1ec4d9a328a22460907306a58a30b516e2b457a3e4c81a45b8894c44fd350cd3141e54d2a205f47d4914d2d2a583c91d16e2bd2506b8a591a9895127eac929046a4a4c8a88c54dc494988f624a53c9b91d0a660a6626635c9ba1630218a668a12ba2651b)
(br 96
(k 8 27 0x31824d492d4ac9691122823e89bad6136a886f0a0ac646898a6a8e814aa08911124694f18a8d96f05c92651cad9374544349910d4ac4d44c9461464752f0a311b60d1721617958c95851d3114914d4c427ac6a588515a2bc2845793216320cb922a28d2514d5cc51c5048694925e4d49ba969982049b0d74345286b0f620c216929831226246b91f47421a18c98ac62b4999835445cd692aa0ab26caf2de23c2885b16124a23ca68bd1e42b46f05a94a3891509b28c9aa520932643792f2a203b94f24c55a7641c1c462a564c56f1461328a84d91a46c26c5aa3a23653d3511542c4bc8aa4a45d21)
(k 8 28 0xa29810b18499325288b1062253b13751c4351d16323a4c4c503096323a9d89d11224c6290728e504afb0615e8b8c187320e9a84fd2b42c3545e90728c2dc2dc9599314626c9e9472622048d97b0a220d412660a1295773361d42828694d0b620c3797929ec484ca4a21a5343a8693366251729213309325a22c9b0a52d53107e45c8a8a30a260d1d04e9325048b9472be5c48e91542c0f226497a1a20cb088915925e8a8449154748d85ba4a11224c8a8752664745b8a542d2902988347458c992e628cc509e94a4942886d09b24c839152f4b9)))))
(br 90
(br 165
(k 8 22 0x43422441c4991a0935050d18a15f4346325e2bc15871057a824ac3894f2ca2f4ac91d4cca98a0a8615e299821ae0830a62f4b29311264d982514a793f0b94744491b16e94898a6a23a968488928608c65791b0af47c2457310e54c47c8304f11f20ca98989229d8494af18926c5307708ba766249b0c118cb99532c646c29a9892215ebb818caf1bc97898a9e3082628f89e50c3792622e23e98a7e024ca896313c96a764d8b718a838198af1261584d8bd99b16e8f92f13554c47d3315e4b426c99ab28ea2226a47457c9b11d2dce3)
(k 8 24 0x514524868894eca78909514c458d5b11f54c54d071430ac3052b10d183304a9aae13241c529721ae0c657a162b64ad17086a8642d2d1c62520fa1e54107520c58c8725a3268b8978e221a998a19021421a51111716c2e49d0a2a224485053b2c6564a792b24a4c84391d4dc50c6b90742c2e48e89890d1072862944996515ea0982102a28a093221a9485049493f29e4d4579829988ea161822824e88d15624c4d98109a1d4cc9291328887aae8529172b20d74dc18c448b7a8a0ccaf13f4c44c5931315751109913b4448b8b728a9485052556c29823e4d8914ec930a52869585450d15945d1d02944ec9923aa086d4349f97211212f2e4a523a1129292b262908628aea82a9894849892a86244908b95049f91d1410c6b79530a68585c898898a2254c5292523a0ac4449113b09b574b90b6a0a0e26e47ce30c10ab2224aca193f27a2929895906f4749b8544c14a5411c6998868ab10e4748591146c61))
(br 80
(br 160
(br 102
(k 4 10 0x2222229294327a4acad91b21a42c23531)
(br 136
(k 7 22 0x5e91a4d88113106926cb70f22642628faba2ba518ae88fa96439370b6a62b7845ca59432da4dcb99369c8e309d91f1161848e87926c4a8510da2742996143417c8393908b26cd513126e4bc26d072ac41caa88126646ca185b11e244315370f2584315311464b441c5f0c52ac4592535c1844893929c3044c54f0da23e4c8a8ad238c4096125a274af)
(br 134
(k 7 27 0xc63089329458d3d2760c2af83908615c4f51f0a22744186f0fe31420c4e51d25e2944d93141c488499310a64ccae94b1061bc3f8c50d24e48711f28c474a71072344ecab15e14642c9791b0d631423c30a3a2768388392f494544b19432bc20e5c9490d62448e8de18a41c4690b04da565286b5cc23452a62099314a888526213252b1a10628ab291d0fe3156111f15e328308a60fe50c9795f12a194264c50e242c98a7a6084c92f2924e4d5)
(k 8 28 0x1211725845288ba7a50c9a89d8d651cb982f943604a485e89fa424bc418ab26e354ba96126a53c3693b23e4e52b15952c3045b4af1ae2164ad9313f474a589e91d27242cb923e2046aa4a22e4951b12512b484a49532862bc6ba5a23a988629252e6584aa9492863049e92b14b4b445d1b0734c49b9b238c4944b48f95314624cc198d0d2264314bd13a594b912d2944886295f48452d510c110a9a896a620c52e45b896a760d54ec830b747c2e531126292558558a5304485354744b44293d26a26c9c837a3a25e6b88e94e85a0e2e61494846f14e2dc4389b0e34fcab9672b620c5593526e51ca196127a4c48f8af29e45c9d94b5bc3144690b0fa2945788eac220ea4885b1a094a896513a4d4aa93d13722e9896f2be50c9781bd0746d5d))))
(br 150
(k 7 21 0x1c642d0724a54ca19330a54349a81e53121a46c8589925e2629282353b1ae15c9292f14e4748589d946838e31312bd1110b4ac4bd1f13921a8b85c8bd13251c9a90d52441c249250e22646a8245311721b497a1a14a85841d0d5bc9a9b2052ae64bc9d885a2e68c8e9111c63995328646c99a4221a47429ce328e35ca99432661728588390d1b45688695e1728b8cd0b949485)
(k 8 30 0x26c4ccaf2de0e69789292f4ac3e91b10d2444d4cd1174fc2e6889531361f5071ae2424c48e93309e20c568ab14e3644487d11d2446b88715e23a6089b0e250ca381d4468a32ca5fcc195323621d3920e5bc9790d29229c4948942c4c4485073544c4719214d423a42ca31065ccaf9251c650c998cd13621c47a7e23a14e7194b09ca9e5aca595a26453d1b13a2725e84e4d74bc4c50d06f41c4bc1cc9a9513064745e96314e20d073343349991e10729c4c9431314cd3f10723a10733559495110af96b26a4ecbc9432de61c1b4cd24a8895d23656d1f4dc2f826c859174349095f29e4fc6b897a0e50c718930be47ca5)))
(br 92
(k 1 0 0x0)
(br 133
(k 3 3 0x10735c41ccd)
(br 144
(k 6 20 0x7f15e5bc9f830537454538bd26a41ca789d2aa4c46a8ad14a15e8b84d8af2de46c568a53643648893323645c5e84f4b441cd7)
(k 8 26 0x2661224340d28382e6434cd41c990fe554ab10e08aa5a2644d91a1ec2b507102554d710d2bc4c4c144421a3143f8952ad1d09893513135c9987f25a1f43051d2ac38a9215e4c4e3111132a189ca7a21a95898a3e10722a1ae18a6691a156579492aa305112724c44351d25647c8da4a29e086a5a4d8af28647d1145c24a4c8cd1aa29423a3144893322e0fe958afa1a4bc4c826c46a1a45c8a86b2bcc11111e44e8d51253346b83e94a19a26c3692a558868e2a0808515a4d9828691b1354ac2c8a525a2545b8d74a44341bc3f90d060a1a54c9593523a5795624a0952acaf45c8f862a0e1f42bc2bd3109e214308c1252494ad08746c3268688688d52ca093f1c647c8392220e529b204d95e4d48b98257c9f83f0c61bc26d0712a2745e8ad057a4a26cd903f314528629ae1fc89)))))))))⟩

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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1.H3 := by
  intro c p hlo hhi hc hr hb hs h3 h16
  have h1 : 110 ≤ p := hlo
  have h2 : p ≤ 110 := hhi
  have hp : p = 109 + 1 := by omega
  subst hp
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl
  · exact one_case (by decide) closedAll.1 (fact_or (redAt hr) (redAt (p := 129) (hq (130, 0) (by decide)))) (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt hb) (blueAt (p := 117) (hq (118, 1) (by decide)))) (blueAt (p := 115) (hq (116, 1) (by decide)))) (blueAt (p := 111) (hq (112, 1) (by decide)))) (blueAt (p := 131) (hq (132, 1) (by decide)))) (blueAt (p := 116) (hq (117, 1) (by decide)))) (blueAt (p := 95) (hq (96, 1) (by decide)))) (blueAt (p := 114) (hq (115, 1) (by decide)))) hs h3 h16
  · exact one_case (by decide) closedAll.2.1 (fact_or (redAt hr) (redAt (p := 105) (hq (106, 0) (by decide)))) (fact_or (fact_or (fact_or (fact_or (blueAt hb) (blueAt (p := 117) (hq (118, 1) (by decide)))) (blueAt (p := 115) (hq (116, 1) (by decide)))) (blueAt (p := 111) (hq (112, 1) (by decide)))) (blueAt (p := 129) (hq (130, 1) (by decide)))) hs h3 h16
  · exact one_case (by decide) closedAll.2.2.1 (fact_or (fact_or (redAt hr) (redAt (p := 99) (hq (100, 0) (by decide)))) (redAt (p := 116) (hq (117, 0) (by decide)))) (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt hb) (blueAt (p := 117) (hq (118, 1) (by decide)))) (blueAt (p := 115) (hq (116, 1) (by decide)))) (blueAt (p := 111) (hq (112, 1) (by decide)))) (blueAt (p := 129) (hq (130, 1) (by decide)))) (blueAt (p := 105) (hq (106, 1) (by decide)))) hs h3 h16
  · exact one_case (by decide) closedAll.2.2.2.1 (fact_or (fact_or (redAt hr) (redAt (p := 99) (hq (100, 0) (by decide)))) (redAt (p := 112) (hq (113, 0) (by decide)))) (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt hb) (blueAt (p := 117) (hq (118, 1) (by decide)))) (blueAt (p := 115) (hq (116, 1) (by decide)))) (blueAt (p := 111) (hq (112, 1) (by decide)))) (blueAt (p := 129) (hq (130, 1) (by decide)))) (blueAt (p := 105) (hq (106, 1) (by decide)))) (blueAt (p := 116) (hq (117, 1) (by decide)))) hs h3 h16
  · exact one_case (by decide) closedAll.2.2.2.2 (fact_or (fact_or (fact_or (redAt hr) (redAt (p := 99) (hq (100, 0) (by decide)))) (redAt (p := 114) (hq (115, 0) (by decide)))) (redAt (p := 101) (hq (102, 0) (by decide)))) (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt hb) (blueAt (p := 117) (hq (118, 1) (by decide)))) (blueAt (p := 115) (hq (116, 1) (by decide)))) (blueAt (p := 111) (hq (112, 1) (by decide)))) (blueAt (p := 129) (hq (130, 1) (by decide)))) (blueAt (p := 105) (hq (106, 1) (by decide)))) (blueAt (p := 116) (hq (117, 1) (by decide)))) (blueAt (p := 112) (hq (113, 1) (by decide)))) hs h3 h16

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1.H3 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3.result
