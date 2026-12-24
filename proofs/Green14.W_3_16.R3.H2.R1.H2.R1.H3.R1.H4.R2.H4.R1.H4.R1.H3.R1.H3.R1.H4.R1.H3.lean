import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R2.H4.R1.H4.R1.H3.R1.H3.R1.H4.R1.H3`: the innermost unequal reflection pair
is p = 110, the pairs inside p are folded, and the colouring extends one of 2 cube of fixed cells(s).

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
The reflection step (`foldM`) reverses every lane.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H3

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
    ClosedState 110 238 ((Nat.lor (Nat.shiftLeft 1 109) (Nat.shiftLeft 1 96)), (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 128) (Nat.shiftLeft 1 117)) (Nat.shiftLeft 1 115)) (Nat.shiftLeft 1 111)) (Nat.shiftLeft 1 129)) (Nat.shiftLeft 1 105)) (Nat.shiftLeft 1 99)) (Nat.shiftLeft 1 93)) (Nat.shiftLeft 1 114)) (Nat.shiftLeft 1 108)) (Nat.shiftLeft 1 102)) (Nat.shiftLeft 1 135))) ∧
    ClosedState 110 238 ((Nat.shiftLeft 1 109), (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 128) (Nat.shiftLeft 1 117)) (Nat.shiftLeft 1 115)) (Nat.shiftLeft 1 111)) (Nat.shiftLeft 1 129)) (Nat.shiftLeft 1 105)) (Nat.shiftLeft 1 99)) (Nat.shiftLeft 1 93)) (Nat.shiftLeft 1 114)) (Nat.shiftLeft 1 108)) (Nat.shiftLeft 1 102)) (Nat.shiftLeft 1 96))) :=
⟨(br 132
(br 106
(br 130
(k 1 0 0x0)
(br 139
(k 1 0 0x0)
(br 151
(k 1 0 0x0)
(br 140
(k 1 0 0x0)
(br 68
(k 1 0 0x0)
(br 88
(k 1 0 0x0)
(br 79
(k 1 0 0x0)
(br 113
(br 107
(br 81
(k 5 16 0x14861234488592820b42044a9551062450d13a344a48992523145c87d)
(br 69
(k 5 20 0x4fc9397e5cc2d93924255486849d134a43294f0de20ca189713641c12e5495521a96933)
(br 65
(k 5 13 0x838972a448c2169692e534409130da1f44c88d17e928b9)
(br 100
(k 6 19 0x494368930e22342f88f90d2725b49a9470e64ac8592307f60ca68a69432724cca394129e48d272cc4782e86d11a25d3f0c32745f913)
(k 8 28 0xaf4948a86511e5744888525212b26a57a1a1b45482bc972be23c3788718626c2bc5482bc612344385494b5549487b25442857a1a2452d0610549531221ed2d24e524428931324b92929a9f8a4891a1aa085915508a91a18c3686b2524d5251572cc3286f2221ec4d9072862143f8fa10d48c469a20e209925cb32746284983395e5c84fcbc8c513a434a188728241c5124e534b70a392a194388530d61dc3d85993249c4e8579262464882893621d1f08a90d24e2a44c8950b9524af0960e62986b0f62751309595e02f8c214c389492bc8a91a2e41f91f0de22649825c612425952712223e9487b07f11a0612163186b296578579660ca4b93221c5b89f85b1272cc9d127314bf11f04ba4a11aaa8d12ce2452d2b611aa484c88fa4a23cb397d1bc48d0d1235042344ca6a0d69592728644d33)))))
(br 131
(k 7 27 0x19210a29e4b4254c921a29e9a8968de0f41bd8f1355bca48b6a824b91f08712a9385bc9719cb31160ea9f84b0a591b0b64b94a1641f43f86f23e2344390624446c9484b0b258c9393f2dc4b4b910d16e1d49389d90d3248f9490b22445545b9a22e4b5064a4e0ea26c688648e24b8868ce1928f93f0973144189290d0755542f9132924a46291e18ab78aa96e2e4ab)
(br 95
(k 8 17 0xb26284e51306d2ce339112862369589496a485271274b446c4d4af55446c4589720c4d4aa93925a57c1f4939921ac5989da862268681fca51161dc888b30ce628969272225ba4a21a22a8d93f2444949683f0b624c5a8911162bc8d91342c24441893a56099245431565c89389396a06146c9391507f494a512719c4e82ae1fc832da8d8672424fcc512518a598554868fe558a08a4aaa4b52b10d0b94b42583d22a25a9585c8fa272b092121629a28846a4a11a0fe4896a2beaa95e10e534469612da49c558673251f)
(k 8 27 0x472960750c25790d26624428c4e9550af91a2522393308d1d49c833a160a25b95e1155242052513a2643a8469722cc732d42742e4b516695a3e09e0751224689496ea38632722cc2d52b18616e1f9430f69188b00331ad1f1865796a3f88f8b709b15509b51c689152bc4589d2d4619712c64ad130b51322a44a93f18650c3d85a94612a4984a8fe16e254d12723145b0b504e5271328f9772462ceaa85a96e24ea08952bcb18de12a24450d2325c32848c8d20c0d107f2aa5c95e61c555732d2674c69392825f48692313a5a8650e22546284b1068d84b89b2c6434aa9391064384694726630c4d921146164688c52722443286f23c2d44e52714616f554958d109149c3453924a5782a51f1a23a85190612b0b95742bd5513a13a9ca3e2729287512523d4b11f1272564e4a795b276579330714fc5987510619406f55495a3e23e1f95b11f52447d2516650cb94b44596312e558c9))))
(k 1 0 0x0)))))))))
(br 110
(br 141
(k 1 0 0x0)
(br 67
(k 1 0 0x0)
(br 95
(k 1 0 0x0)
(br 138
(k 1 0 0x0)
(br 152
(k 1 0 0x0)
(br 140
(k 1 0 0x0)
(br 112
(br 133
(k 7 26 0xb992e27c3f95b292224a695d28a5ac4e94111e53c948b309728cb385fd2925e55c4b4d752c4b458d294fc4cc2cd4949c494cb8549365145188f2824b4325732ce52ca793f51c1669394f2448f8a38a30ae8a327c4e89549c979771ae5cca191123e2f52b)
(br 98
(k 8 30 0x13e0863b85b2ae52c498cb0aaa4a504af94f0974b42b97b2ba12525d3f1361ccbf8cb0774444452f25613e4a50714b59c0ee4f8de25aab827c970761bc46899aaa0bc95ac60ee3094603b8ea4b92925615cb39570c21ec499660ae25c910911462ac4941dd492fe084215292824bc8394b27c9f85587e50c1cc8289a2762446916a32d2716110a2660aa5183aa5a2143da4a08527ca4a1a10a9485192613e1dc97a220533064fa0e14149c9799609351d5712b24e2585584311a16a4f851cab18c2989b12633858c9f1474bca294109652c27d3356c256a492d222414a29223f824d2910d0fa9684ba4a1bc348518f62146589989f26c4345152b23414694893274d70731571fd1f)
(k 8 27 0x12d1fc3a93912a0d24492b12d4448288896a2a42a4494b32825dca189f12265c4e94f091434958929122ee4a92613a494978bd35c07f11e5193e1129984dae6312a38d71671ec51c6b89f4b42145199209d18c398a28951521bc2e87d24a5199609f0392241cc4491e2043f9670fa1dc5546f042518970d20f44283496a2563d8999564989f851a964cca392725e0e2969610552241469f96f24e4cc3487b25c42842a4a3a8224972f40fe9384e92e26c9584b15223c6484f92751cb34a44a44945e93912e4bca491131a164b89054fcab8495335544a50d19224424d471291164fcac94d12e1d4648b512255ca494724a2f52756c09393e4495d27e286b392f256948771461fca98b30b2324bb8912ae5784a97f2e23243e92b32e16c1fccb0c22a42386717a2ac358931274ccbb8890671330fe3b83aaae4e49592908924c2cccb2bc52c8f08b53c10aab92b1922a45589d5cc49d4708b41d1f)))
(k 1 0 0x0))))))))
(br 118
(br 130
(br 116
(k 8 31 0x25612e4cc9a8bf55ca6887147061d4f2f239881296146aaaa66644b45e8cb4c4438285572e52715725a30ea795f10ab18998a989f49d6f09590e2d8abae60cb2e56d0bea565945f54729e3f8c193322c12e939650b64d45096f28eb3852d2750c2562849d1729f8a68a184ba969395e1464fd6115710aad89f87717221c5b865a662bd450af2561129393f10612e5984bade31426ca092b09d194a11454d455c9397227eb9a2626a15e15e4ad5716e1574b45b9421163ba262b69c94b15728cab1274ec2353d)
(br 98
(br 92
(k 8 24 0x2c83a91632c26a9996304550c22c5914347c21d1311344422c5b2c21168593e2c60b23996e10b25244c3993e58449c99aae4d40c6558ee13e65849c3144422cb75c41ec4588716e24e559612941fcab82da662941f95211f5542ad4724e4ad3f11322e114c2835a4e13c47c939852e61dc8b27e488858732622ac8f95d2221522291323c1fcb302293511255527133244b992d1274e49f95f093a52438b704526aa38c2ac224e32d710c9a4e2ac2883f8de26a5a85b2664fc5084b0c40c56513513126a22a2e18b4d50b052c6127a4f8a9a4e6b4cc87b27e42ca08452668f822a220e211e508892a4a3)
(br 85
(k 7 22 0x12927e4441f94654c1b8572de10e459392c617d1124f4b594325247ca30921dcc195349c0e69596e09fa3e0f45b84b0b2b09392225bc479631162d8a985b16623c3b92e2c62cc3982b96a1124f88f1326585b89713f4aca1a7615347c12e65a4e528a18a090e8984b44acb52de1428984f854aaac295308933c294898b224e5f8e613ea0aae14b584c596f0c62cc899270a520d17)
(k 8 30 0x16312155d2b14747caa93d0a350c368b08ee4e4be8991212dc9a93b1522cc88867a262164f8505272164e4528a919e224b995b1315544e495a9e4f49a855c9713256c5489f19e5bc8f2ce24ea3849c115571cccb93d2d659cb7a3e31655c5493529e58c9c893a2242d3f08f15ca193b15744c1ccb354c5bc57d1f22c0d251ca345c22e6581969587718549c9699132e67cb393b54c89aae484a1a660605774fc8b9464383b9432722a45b85728213e4183fae6256a985f3162cc69c8897b12b55cac94f19366c13295aa63264fccda8e28e564a9ab62ae548a7a6616ea184b99607555d391614b4a30a3a96458aba7627621cbd91f28657496a2626632c28c32896aae0f665896a2226420cc194244c9f2762861422295754c2844191f276a382854335a5f82b8994e4196138891464ec45887272a085089c8d2444a949d29)))
(br 92
(br 58
(br 147
(k 7 24 0x7313e0de35e0a24454b20447d5d06a4d4548a994251850b362962b83983e08faba4f8c326a2a49d8ce0e623827ca3286578578d618c5b42c84e9421464393d1122449c8449863d8448ae89a0c65791a30e6789a85546508a2249ea962049c8b532c2245093d10e0af10c2988902323e5187327c1cc55c7f234114509225581223293d25a444a3963146a58b51132ac3583f0c31dc224a38f62348b)
(k 8 24 0x5316c812ba51c9f16e1022288f95223e50896a6a1632ccab8b19862dc4f87e12d4fca5a7626613ea5a52226888508cf45c33c528a113e3b847c99aaa5fc5a9632166589993f4e41420cc5a88107e32c730ce5acb083f90e1dc9d9114ac22cab13d04b2040ce55d4711e9584f8de25232e8f98622227a6155711f5c49c9352f6bb88f96e2522529a8814cc5dc47d4b10e8b821ca118654d3f0c3222b18ab88f0fe58c5b89f90e52c21ca142c29e959532ac29e4444f947112438ab0ce45ca928c2d423e5145593e13e5a97709a19752c39a221448105108aae8a58f61568b84a49daba5084595207f5749d9112624544891a1529c81956111e2641a9b52f22d45099122e1ec4693b2662a42053d29e2769c9854b414d52d171964a4969572ea5dc4f9394d44d49c86b11e44c228470a22c296844c814544f4b5142614234a942caf))
(br 90
(k 7 19 0x4fc1dc449025bc2dea395349c4f53922227a12246a2e2622daa38a54cc32d6313d12c51c4c8a50d447d0b0591344f49ab0a13d1224d54709a0d4c2a2629628c618bf2666b49e94303bb0a898a128a6646053521613d2044d8af146444188452868f8b8ac214149d3927c19c5189b0fe0d449c3b8d62ae2c8c28a313a0d52d26a222c984489d3261022c99624e9d8519420a11645288d1352b)
(br 81
(k 6 26 0x11447c8b01884927a2dc2aa3e16c4444527c1951716626c114189170b62047109d2649c88f024aba488888ba22e9a8618ae93a23c2e9350b645c511350ee5089a9120a527d0b1560fe258a9)
(br 78
(k 7 16 0x6587724e2848f92d28a444a6898a721221445f85b1314ac659390f6234c2ae207719603a96a623328893e27e58c9593957449c50af209f0b6ab965045276144b092224e65893893a6a2dd2b0454fc49d1f07328432d7111f444196b89612865149c93519d2c24c93b0a223e9f8a113f444595542aa2d82da22284a9)
(br 69
(k 6 14 0x27c06727d2722e24e2668f8ab13358c2d9220ce49c53234554939862962448ba1611a2bc2bc5b15649c27cbf44c58c9f8c22962c889)
(k 8 27 0x13e0870fe9385785e07349c3d07362c21c4f0875ac49d3b048a4e1ec47ade12ca285b0911974cc27aa195e8f91a5340a628527196444a183fa2a0e62849112722ab684511f2bc1fc6107f13c259851274d42d83d1941cd610578b0a8eb797716e534244998ab2f2535572c64ac27d2704d2fc25a2608f4ac5908d15708d13e1c47f05923e4d8cb10e939450b62dc47861d1309b4cc26d272bc5984447f16e2cc65ac602352c9111557c4cc57911087534b08e623e23c5489b1bc670ab83ba5a338ab1522bc5988f16e584a285b2969c82044ac7f11f1ccb891a85824e059222ac2bc338b64ac678c31132dc19d5f12711c37857833a265f8338aa1572564687a08d4ad3304b0872bc618b31942ca7e12b0ce1bc5f94d4cc2b99d169266a597704d8ce93899a162864cca69394f4c2857af20b352d6106716517))))))
(br 80
(br 152
(k 8 31 0x47c1fc1cc4cc48a4e4444f899a52aa8612dac29bd34a0c42c8b50736346651312e51413aaa8a795f16e4ec9986511252c6d5bc0ec076939572de23c6d0622a6229452766b4b0ac62ae28a8897a0a7b0a4fca0a4e96858cc595317a93a8608d664bf185163244a789f17e4a4a188f28a4ec9fa6a1062ae4893529e1632c248ab61069d8b2a2250d170a7ac650c9f94b15663493a4228654ca591f1322a627c8f8af23d0b1571132aeb794d23e4b4a1941096956938b0a5224e5f893a96a3852d930cca229398d1532c2ab8658b2222226b0a7e15749d6f0ab946948aa8b69612aea992908a4b8ab8a34d44fc30d571325b5210ab965275330a52522a65193350c146ab8b7ada554a1834a7e5f49a9a50975049994b1574a45556b5144fc58cb70ee21c8b93528e2424d444d810e630c999290975bd570974444f94323d2b)
(br 170
(k 7 22 0x5152b12950c2c895a7623e99b2656c25d4105ed4b4a58526a26a8b82cd172865bc89aee196584a093b26664ca988b58c28a51d1f2ca23eab94b3024d53f1130ab54c4b8c31854a4bc87513a286e08aba6a156c093f49c14695967322564af9af2ca54c44caf2765dcc2963282282938959272342c8599454fc8ba2209aa4e5d54f09f47c2c99929611e5482a46d09f47c4b94b0b2275112fa5854d)
(k 8 25 0x51c13f13f55c4ba422d40eacda5228a5e8aea860ca36a56518bf2f6256b785e95758c51c8f8b18aca3e519432aea0852ca19572a642cc18c305e1865b4359812ca50c2290b11e2acb71065dcb79634ad8516327c2a64ba761292ba5051f2bc27e55d1f0b24581952b2b253cc096f10a6744ac9730a2bd1713f2c653cd09892a65054d0274a3276504b791f04e94655d3f10b10e4785913f20c28d1711727650ca08991862344d2a60a321cab04cb0a5b89d8bb90b4fca0b3a9589f25222c57a5a0a092e9594312b4ec8b94d1474a4bd84bac612e4189d92922d13)))
(br 152
(br 68
(k 8 30 0x5922e4e93b102484489151941a85507a22c4cd1f0da1343785193f0ce1464b9470b64788899323426c4a5331461d49f87713a5b8a38b75bc54c4e93217aa182723687526a4848893b10b2f44b91e4a48f92714752c4895e09744c4e96a07f26c57857ade2342bc750e620cab0ab93323c9f10b057a2e52d391465349086f0b616f1464fd4b16e1bc8b95b2668f92902da3e56d132861532b68fa221c3445630974ec25cab2cc19d2756b16652c4191f1571865dca305a858d85274832724f5271271cc3a86f1431465584acb192e4782ad6b2bc275290a31292ac9f0af1462665e8b5134cb0a0857a8a5a9471324449389d16e2cc44c2c95624e419290cb27cbf)
(k 8 24 0x1472ee5ecb396f1390a347c9591322e62d2d12d59425c4b49b16a11e136c9946ab89984ba269d847c5a915226b093322c0fcab08f04b8b72d651ca32c652c6a55327644cbd8b558423c2cc5b2aca7a7e13e2ac3b8a349c25c44c9d93a4e422d1506942c1f88713645c938ab2fc27e53cb39470b6b096f2665348b92712d2fcbf96b08159414a409210ee5bc999271a57d11f14655c5f9332e213a9a9274a423c5193317e49c252998ee52d4307509b29e2acc186d09619ca52ce22c6194327645c598438a50ea4f42696a13a2d852a3e2662668b97e1462debe9612be59c8b93b31a4184ad6b2b650c998d7a9a484af89eaae584b388b27623d630de42ccb))
(k 7 26 0x65c9388319752c47d6f09389a658631275ac9d8970670af14650c9f14b2cc49cbf1575ac2ad7312e23e3a84099620c5e93b4a4152479530b52cd3f027d1f2b250c9d96f5845f1452ae8b894a6a2de54c9a88fa7e45d4d1475f447ca5a222529c86854538242c9f9973625a4a091308f47d3312728ab185b826d5716e20c5a9464ec1631956113254cb78b51564a4cb09116e28c9717e49d2b))))))
(br 150
(br 116
(k 8 25 0x27c9b14633ca593b27e2dc49caf26632d531532f41968a8fa2261fcb317e25e8b8658a316645c8a8ea256b285b8aa91a4bca989709b2f416a4da4e27c2d4cb0a121c48832aca2c2ae87d07d21426c26c3a86f10659a2a185454bf0bf27e2845995213e214c28752049d0c394f0dc285132aa4cd3516526244c4f94125e5249e84d0ea654579a526a5d5210a331452c554484a58b52f64c4af11624452d6308d44d171134fc23450a562564f89f897116594988610ee5ec9e94328e52cb79615042ae898b327e3149e97b29e10ca194b28ea981b93f0c2454a32ac52c558af1462c64bc8393f10e2dc2687b0ee1cc3e88b106898c52aa4cd45)
(br 98
(br 147
(k 7 25 0x2a6b1813eb18e68882f15732c2ac710ab51c614910ab91f2ad390a35e4156ab9421392ac7704c9461325588d0ce5c8abade12b2de5e4030ce25c2ac7114a1ec8319319e89828cb94bc146559a728e54c9d92f0de2d54308d08d1d49d92f0ce33c4c9631221564fa0e15627c9c888a2650c8713908327247ccb95651c8b1a722e156ab9072264bd3d050a8655c8392f282286a38a9a729489592f2c62761bc97a862d4bf)
(br 153
(k 6 17 0x21616158d2b22e44c9d846889a924d45493b12b45cb911322e5a8b08b9296aa8d39172be23e2629589f30a2a57129e4d489955276a282c6b09354ad530898ca5f889a5251c44d2f)
(br 159
(k 8 26 0x12e306c49352ee2a452895a8216465848a1626a41c6784ca220f4438a923c2224d475146504ab0a311e418a28ab50c15f28c25c8f42c5997b29e59c5a8cf2aa41c3f9415842d4b0a720974455305726a2a4528cf11a2ac33d132a60f42c9722824ecaa9112964d415d07272256678532a650c5c96e27248425d134bc2dcd39832a6554ab85747c28c5b90b51c51c978a14a44f44b9850d3a5647cb38cf276b08571614bc8382da261463f88516612e2943f932256b7897a522a45c8ce0b22162c64192e2ac1e97e28a4a44b8bf2c220ca492109150c2451f272252559830ab44c4d41ed4527651cb0aaa1472e50b06716e1d48389123c8b)
(br 165
(k 7 31 0x27c47c73083863514ba9811634bca094321647c28e8fb160c6e284693e0ca41885b360ca5282948d28e42c83ae22924d55511725e8889aa722a4a30cf15c27c8fade1555144f88332c0e6469071325984f94729e948399290fa5f80ca8ba8a0ca8593b25e41ccd89487326a27cb296f5549c92e0a34ac2c23a8630752cc2fa2e2c6a18a08e628e8f8aa93e28e9083a94a22e47c9a9470c64ec830974a4ab11f1574acaa851a164ed53)
(k 8 27 0x5152b2fa2ad1729e28a909351211568888392f62c33c7311154c25c23445c4ad0b25e44c9717312e5b8598735bd450ae292aa83b84849726a41c8b8cf2342b85928250c5091f2ac4ac6902ad131cc3492f57425614285963282518b72765bc598574a35542989f11741ca192f226478ae88f2e411e4890a2760ab1f4752ce1a45c885142548558730a35c49d9160e617d1224794654c5c93516a5553955c55428454d1128c908398a627659895a2613e4849585f0d2c58399075bc2ac590ce0e627c9110613e54cd2890a564ed451172e4bd88b23e2c6a18fe2aa28c2a656c9723e50d394a40ab55ca2b1621ca797d22e41ca9939252694c0a8e25644cbf)))))
(br 92
(br 90
(br 147
(k 7 26 0x2841fc1fca327c1fc532824bc898570c61ac1d4c319e2966589d93615552c9c93b226458319131864d44e93f2342623792229e2a647ca494f52caf14d20e4383a98510e2449d81d2e25541dd4326a44d7908b2a613e3785328644c5914708e7196f01fca327c4594111a074ce86308d60c41d130632447184fac60d42444f8a306a38cb1b0a558c291323e50caa9472964fc4bda74f42aa318a108750c4f85322638cbf)
(k 8 31 0x5351f055d5529e264b18ea2164889e272a38530534ac2968f94659c9a827a2e23e42c48843ade15c45c8b18359ca9821d2b1dc2b04f14630ca989f2c623e9c9350fe59c8b8ce15e9d813ca327e6149a94328e97819c3a8339028889f92216452c9f28e2950712b4cc4acb1a2604695e2fc4d94f2b6b993f0ee38cdd9a705621c47c9c99630ca985793e14c4d43f93f28c1468fa5e22e4bd1106722eb182bd174ec1424d4874ac1649a92b216488409172568384fa2629a11a8b94713e42c535132c64bd331cc16721d0b111554b08a4a2e1c629220a9a2c29785989f41c2865554929aa382aa1289935a4088d06a2bca084d4e4264a088d30a2264f92b4d515))
(br 95
(k 7 17 0x1b49f09d234454aa8b627e9a98d2d2294a2839a6613c4547f09b06d1fc164871322341ea561f428214a31a4e26c22c4e8650be2dc9d9411529f87313e2569984e9c606527c3fa2633819c2652b4fc8b8a122626c1949f12c19caf)
(br 85
(k 8 23 0x2562a62351511610715c454938710e6328b711e21c1e86d1464883e913081234af09391a2e8458af0e6a28b18711164d41fc6d11f634a286f16628c2e93e11511a2dc1ea5622c578570d40ee27c4c48f90e518a908e2dc27d0709f10728ca10cb0eeb78a18ae18c4788f9162a638c8d065a4e2cc4686313550c4794716eb18659534ec8b9130938ae2345c4a393941c658811469f852c8b88747cb7819ae653cad88f0a618c9a88d27e38c888aa88f93e8993b08f953272a681927e18c469131c69395e3a84583311e4ac51c95946234a5)
(br 80
(k 8 23 0x1c6aa8c2a665142e85926a5243e839a5614b47c8991725213cae97329413e3782ca622941fc252f251d271131162384f8b61225186192b04d28ca384719e23c5b9354fc33c1647f0d408727d552bc54849d5525651c438771862dc29eaa92b28e1cc2687f11e26443826ac22aaa48da8c229e549460b71349f020877266369352262aaa490b1c6578a68e082655513ea4b3e41cd892f222134a297d252584528ca0da9889583da4e584a193f2224ecaf95308730c978b316e26a858470734cc2dc9f0b62ee49caf1434a58509f33c75)
(k 8 20 0x23e0ce6188f93e38c9d8585171174542d9351475d442ca393e22e8fa661494cd2f04d41c47c555154e420e8a88a96e2cc8989d29e594264311794d422c654fc0ce41c27d2f286a394a03326c5b8a52761d4438cf1552624f94327241d2b13f2e638c2a47f44412f1bc9f26a0fecf96913a33c0dc4896925e4d452936938525470c64fc8a855c7528653c9caaa594a093515523e4cca2ba62aedc8811362ba1d49a91724445c718ce2ae9d8a1a22296938aa93544caf)))))
(br 80
(br 170
(br 149
(k 6 17 0xc488345c9715627c44c55a4e2dc49ccb1115d44eca2a8630c25d5318b28a52cc191719e4d4a31134cc1896b428d7745ccd89f18613ab295d28626445c8f2be54c9fac216f194e3)
(k 8 25 0x29445a521945594916e15646839a8a41c478a912e28644c939111522e6a99290aea7e52ca493314626629246a2e47c3d84a55d19493893aa6268a9a6a2ac50c9d14d29e4ec9f94926a50c548bba0e5bc41d11065a3e61894a4e1665588f92727c23e328938eea9b0a13e2c247ca99660d217c658ab9561dca314a10e618469172221fc4b8a927e4ecaf11f4cc4a44e8ab1862dc93a262de11c4b91ecf85254526a4ec4b96f2a627c0ca4ba2649ccf11f14b534889c63a851c7507745c67c6520e49c6783a88f0e638c9709d1c623c3994721c35a3694a26c458b209d25c5149395921c54c9f1854445149b13222c7196a12e1360e64394514530c4c8a513c13d2915620e478e31491ec830b49650496151113b4a421caba3e252a384a585514ac888b5a1644a53515931656ca783da522cc2c9352de4c425d3b0a32bc4192745c27e0ca889295744a53544c38c45d352d42de8b9134cc91))
(br 148
(k 1 0 0x0)
(br 87
(k 4 8 0x5a8ea2fc38c4d13e53cce943)
(br 152
(k 7 18 0xd38a5aa6a38a3a664fc9d98d17e584898b193327e2fd0b16115d30aaba8213a658b191330a2fd4318d24e838a294f29254ca38515892be4fca994955c1c53b16f504605430abb0aae94b15328e9384795326415d55d6520e46851d2113a6b43e854d45615a54ac1942f55325627cd684511e2745585911a57511)
(k 8 20 0x23d13047a7e5643b94f19e16525d3b10b504baa56256a58ba9462764bc4196a0a79226151729a5dc9d94311328250ce08c31652b21350b1414cc6248514152c44ca910b2352b5141af25c8fa5628d530b52660e227442ca091e51c5bd3508738d2b09d24e45d9502354b45ca994351438c9092720c2d45052b4fc2c2858a2a564cc41d4132a5345bd27085a8a328a294b4d449d47107256514999c6b1a9206544c55c999c14ac55c5728629a978afb3a47c8397922251c9393e2962b20ba946958cb2d2106a690749c2d89595747ca288f24225689a926344ac838a322244d3f13e5584394713a4fc83889922106a19271632ac8891f16338c8b)))))
(br 152
(k 8 22 0x22a4689d29a55425c25c4aca317e1fd6108311e4e94d09d51ca508113a9c84384cc8f05a21c1f94a5b81948d2cc24e1f93e0d627c1dc9388b16e27c6193a13a5183393642ca084d2d41365a84e9464881693b54c0d24795f28e20413a484b891a2045a94621ca687710622c938a51863a81344ec7524e4082d48118622c518bf2748a84aca523c21cb30a30ea4f85a9226584b848a7e4ac44d3b28e1dc32ca305b45c5f84b93622cab0a2a221468b855a4e2bc99852a7610e8585593a24ea3822eab946256454a293b24229457d1758c28d1f08d42c2dd131474cc5784b9224785b88a956a185589f92e42c578aaaa60e699823a863a84ba9a21612e54c8d0aa93b594a397b0732346522a094554a6a6627619445059266094bd8a30665343793612e578b1a9e5985285593324e0fea190b4ac4184b9665344ad1115e5f8ab9110ab54c9994312b20ea08990f6282528a9a7642c2ad4d32c7d)
(k 7 19 0x20e398e314617e33a8a0f45594314328a418ab8e320e658718ab1d428a4d83a99644c5f93f15e8892f09590632d5309791358c51455aaa1491cc3291a0ea718bf0832149989b2cc51c2cc518bd58c1d4af0aa9531d55712f32c58c8526609a2ac55c8d0ce2ae679430872ee5186f27e4442ac398ea2224183a88528621c9d9969588392b38c8f18911138c95842a820eaba8b1a161ec2ad5318524ea182ba8e4bc26c8d24428e5f89fa0e4bd29))))))
(br 95
(br 175
(k 8 31 0x9b27221a234b186b27c548c50fa04f53f13e4c42192f55d1309613e8a8e322c55d4b2e60734856515625e4189f90e4ac21c4688b27e12ca112f5dc2150b089a8ea483999622688897ace041a26314718ab22a4d494a7e2844f09c9474fc9a96310a27c659291424350704589b10e67c5888d4cc8588345c12f52c85a4245c4d583073454274a111741cad895a7644405e42d6f145444ad87714210d1312f27e948484ab88526a1dc629834ac33c8332658c8a89fa2653c8b90b5cc33d0d15b17f27c9589c83b1424ad170854549485355744c5954512f5cc9da660c54ace325c28e4d91727e50c24826d1527e50d390e9294438b915216c4d4a111725c4589984d1cc4d53b09987351c858a91022844597710e25c8ba420e64d44b1212ac358e32224a4af)
(br 160
(k 8 20 0xe90734a53f26624252d0d14b2728a822a4a52f4cc9f08b2568581ec7f2ee534978b72ae5542dd3344c4ac2a55513e88855c9f1064e49596f10e53cbb8ab1dc1fc399830a1ac6958670b912b1fd1312b4cc22cd6a5206950d3916327271a4e25658c5dd3b26648432c83a1a10d4bd6504fa1aa489991355c32d151152569c85092127a44c9c94942c4e51111349c4449396924220cab90d38c97127152514a5842a0e10a4d88993e15241d2913f28422d0b1270d2514838b728638c948774ac2868a9812725bc959211722ae94822d131dc93a66a3844c719ab2f65bca5a8e49c8884b21622c4b8a129a2ac9d93914b434af)
(br 165
(br 149
(k 7 18 0x17d1fca192716e12c4f88309e31e338cb25212729e9989b286514948b72ee5cd5707f4fc1fc49d832528885aa5e1272ac418872aa0fc658b731e4a4a39c622e10e5c4c1a8a22e3a49d1172dc9884cd574a445c94a6a2521256f24e25e90841a2216a284e31270e6204b78cb22a484438e30e34449a9290e911a3d8b11fc97)
(br 79
(k 7 36 0xa699b32eb5898b063152710e15c5598b2ee5bca38732f2574ac899a9e56c9e96128a63c4cd650b64e4b18b309b29e51c4a4cf10658c9889908519c53cb34bc2b232d2750c272979155242850b1330cb534559473165bcb09592524e4a285b16650ca4aaa24e83821c83a8642d11)
(k 8 36 0x4341a4224508f61652fa554a695906966c62a6633c5558b302434a7a7214a2283f8a913a46844b5a1425144b18b4844e5771628b97f1352724cd4713958c4e5070b68bc90d25c592ee0e616d972c62928388b14933c4e55b29e2dc5094728697855d391214cd3b13b1074e53f13920e4cd3124e21a15749c43a6663cac93f0b341c55d3127627a719433023164e549196338a18bca2e38cb387d18a2849892142c2cc71898a16315110af276948978599072424b9552da1eca19832de51c51c97a2a4fc4ed311c64a40b515641ca698343471949286b18772529386287d2de5c490898a528888b93f3a445c5148542c83)))
(br 147
(k 7 33 0x870f6295330fe33cad88131618c3e9795accb2c6284d397701a4675245093d27ea382746712e32d2b1330ee4ac732b20e64e49597714230234a762762aea38a12565657d13907b2e51712b4446283d850ccb27d290a393e55827d4315620450d2b0e625c4b0871960fe274b494d0e265ca398b2569d93118a4a4889060d6aaea384e93e5346784ea222226288688b2c427cab11121a41a260810ca4c4228730997041d89710e33959156284af)
(k 8 23 0x22e44cc99470b9256274b396519ca494d2b22ae9a963062aae9c89aa8627258d3b0ac92e2bc9aa7e22686855c988fe1f4599692862bca2a2222ebd8a693e21a0fe8b9131322a444c8b95e0e62746904e9723a48683fa5653c628674e418a4ad8925c3a55908ba1a9a85951516144d6f04351519cb384ea2e58445ca12b24688b89890d19cb11475145853b12b0f69483984ba265349f4cc1d2959063122668b9630962922c531196444418ab14227c948af22c2c28b862a222de41895a8e4e44fd35286454869292ee27d07)))))
(br 90
(br 165
(br 170
(br 116
(k 5 19 0x49ca796127e51c9e88d29a4e48a94513a26a5b8ab11b2cc658b11493142cd3b)
(br 98
(k 7 33 0xa98b707727d2b16650c2f93b2e6514514872de25c9c88b27a53c83a22584388ac8b229211abba2e28aa384f5111b41721892227645d9911f6145e4b78b34d4588a484ad111cc938d22767189589130653c9d9430b315645cc1ade196a29271692766c45b9392c245c2ca7a08baca9a8752e65849d9422769889f0b355c54d1f13d4451b)
(br 136
(k 6 19 0x9d1061152b2a65aca686d0b950cb893b13f25649d1f29e2569e94508b4e42444f93d19620d1b09b27a598b89532b65343693b27a41d31)
(br 134
(k 7 22 0x418cb18654c2f2b5841a0e9d96128a04192e59d3b3361645892713b2a666c589968d8ab93e26aa693901c5352e6658b92fa63ca2ade22ead855c6751c20c93a9216f4e4a3a2a1272444f94927216c6195315332c5994f4cc4d4e313918559ccb94330e1628b91b1c62cc4ccb8aae29a4ed471531864cc558912b650c8d94949c5ac54d4d1c621ccb47c21c8b84fa8a534a1)
(k 8 29 0x11f11b23e2c2b893f20e0e25f53b28a989ad127524a792b2b250c4ac2ee4ea928b8b785b8598b70ea49c218a305720c4ed9929a54c4f83199e8d83f8cf26454d8118650a6a08723e33c9da369e8ab94920e1621a51b13e4085893f29251c9d95625647ce3272454197704b8a4e4540a34f49fb326b44695b2665c44d93b0b314655c3b1865cc19ce318161c3b86b53d2765c45113d2a6a28a9a4e8f85cd1f4e447d4929e14747cb788730a52465939236958a998709e53c99893a565249ca6a22a4d5431350cf23646848aca236958378ce58c274a345cb9)))))
(br 49
(br 149
(k 6 22 0x2e2628514a10ee3a83d0731644e9271022944385592209d284939394cc21cb90b730c2ac5199618a32c6708724e2ac2d87f25ea18468973a42dc4b90622e4bc4bd6318628ca38831622ac9b0c51862e4e3)
(k 8 30 0x3a59715cab8748fe50cc18431c633c9f83394349c4f55f0b724ea08285633143a44d93f24e30c678e30eab89330b156c5c82dd414c43a44d9611724cc8ba2a27a21a1969e865a4e2851b1c630cab8b8a2a27aa18939d224e4f55b27e169276b18cb0e21dcc28b92ae49cb09152b64fd410bd0b332c9da622863a45e8c310e4f416cb32bc5043a5172fe2f53324446c74ab22de33cc49311c61d46193f17256c8d899a86a683a5175242bc9ea160419664b8c314626c8593332e2dcab8774bc06726c5ba1a3a49787710622e6288699b25e454b912715e9888b95627ab789794242c7195951c2ca2ca9a99b31216697a2e564a096d2f22de8d88bb5a286858ccb020fe74857a8e34246caf90b2ae32cb796d18658ce58bd4f44f4cf145216a787492f302a68a1a7e56c4ed3111b38d39053cc9ac655c9396929a8d97528a454a18672b65244e50b09145c485711394bd11))
(br 159
(k 8 20 0x13910b2a6b192f32e5cc454a493541c45488921292be8939152042256116323eb285089d51c48488888a2a51d2b0244b32249a8a146c20d4d04e4b326a46ca39129e8959c61562823f85990e2b63a95329a51c9e8958732341d50b14938c2845193524e6189c9470b6578cf14320e47c718c32164bc4e8a519e2b8989272361468f8a111cb90b6a824e4a491125e4c4c288b2c62cc4e55316d4d438d7128e4f4216519720e620c2369a8ea5598a2ee4ac9394716e41ce9)
(br 38
(br 113
(k 4 11 0x244a28b323e43451d4d22a5242cd390a12569090b)
(br 141
(k 8 24 0x14a4bc5e83fa762565b91112f42c2dd1f16d49c2e51511121625d3d0b9534285310b317a9c889025ca510c9c8a30fe0bc8f8b332c35a5199e09f6b4598a12bc0a15bcb30bd1fca99872ce5cc5183a45094f25caf0b30feab91f041946938598a62945c90719e2dc3147707111a22425c9f18a22c5c8832e641c5b8770af14c5191f19e2dad60b0ac65b4a79072562949725e25e5190b23e2829384b99e27a3b8489162565b84896d4c457890a2e2628a85089d98a47c9890d2ae2bd450a553597)
(br 134
(k 8 28 0x9f1471322cc4b8cb15e5049897f186524938599611364f8ce13d47c9386f12e284bd1b14ec24e5183b0de25c998a22764cccdae22c2a1890a9e11f132524a693d076d8ae61271428f93b25ec28a68a1136224468972c2524288bd2be4ed8114d30665cad94713e525631532825dc4b883276244b19472624856f0bd13d49d0704b9672fab09572ee2e4585ad3025cc8394f26250d391471ad25e2e4579731362c42c5a120e53d3930a1ad5848394f30ab882c539132584b8a9a49c5c5631395dd17)
(k 8 21 0x244909425242852b0b8a8a889070ee14715c284970ee27c651390b728e508b12868b8ac83a94227d6b12b142c089593132c24442c22d1f2624e483911276604733144c44bd4949c534938e2098966399392e259ca196b1968a89c89c844ade1b4733361442cd1730a272a49670a2912b194308b96e144678c32422c89f24e9e8117292a290728473286454b894a0e67485245992f2164c8570e630c2354710b1b4c285919e23e1642b90730a2629391528244424e8887128233d4927c282a486d1142e28f88a92727c8b8992c64aca503d2562563a9420991d42648d30a15c6786f22461416571244b9))))
(br 82
(k 7 24 0xa30a1042264248810720f42c93d0a114725e45d0d1022ac5728641814286a9a21c9f09f46c26d2b04d85f2ce524508fe0fe4f88d2c60f42c8ab10e15c9d97215667813e38a1a5883284388b27651c2928fa7a5c8851d421c3a95e08315915c868c328656c97ac62e4cb10d10d28e10cac97924e4ac9887519e509752ca4f4910a112732ce90869422e4e3)
(br 181
(br 5
(k 8 27 0x4f97146c8b92f24e08727c939061dc49d431714eca989d0a12dc54c9391233c2e2489961166184c89f1122849b08f93e51820c7f11b20e27d970a210cac883ade236c388da8a524a192f08742c49ca494345c45c6599eb182cc8b89125e42c9385f23e4187f0ee30c224590c327c8110704f8fe47d2725e23eab90b1875bc679172e41164891f4cc2e4748b9a3624e2c2989495c45b9172bc41ce308b91f13e1dc4f4a32bcb192f09b54c298c308693661c678b715e30d330c326626c8b05749c2a651833a4e418c0ade41c71a8e23e13a454a6a2e3864cca6a7a5f43668b9155244f4b0b0e22ea288aa164d4a98a9a363a4454d09795bcac84f51750c5bd3108f98a5b84bd4955c4f498a2216746d4f11f38d39)
(k 8 19 0x1122724e820c5e91211258c5918a1364fa1a12e26cb3069284284628ea11627426c7716e4cc4f89710d2cc910a2a7a4343a97113e408565270b30ba204912ac284349c611f49c2f833a7220eb194727633c718b31365c84f89d92e2ac458a316e18a718628ee5c41dcb923e1125e95704b98a9384f8b32851b02eac623e9c897a8e2cc55c8f93e28422cb71c66185353117f614ac935222484a2850a364e42854f16f50c719172bc2769e89ea662369391520e2e4e9))
(k 7 20 0x86a724ac26c11630c8127626cb90b7614718a118a2724f44ed7f4351f12f41c4356313121a5789e9d225c2e44c5710cb22450445d354ac2acc515317aa393d1c629a45c5593b434ac8e949c2e4a38e342c1724ad3d09f2e21b45ea6231511)))))))
(br 170
(br 116
(k 6 16 0x16d2843f8b10d2274a295308b1625050d08b92713a5ccb08b91564ac9b234514c516622a45c8309992b2851b04ea4e9d88b9151965145890d13b46d39)
(br 98
(k 8 22 0x2443a939106236a284f23e49c518378420cc25c25ca104ba36888a4a8a51c9f04b883244b70939725844193227221c4b83ba4e5585591b0ee4cc33889a4e20c4d49116628c4ec972345888d84b913266234a192b0ce6053513e30a888ab28e5c4a491f133106938a354c16628c3689f46c5084908349c339811a42724c9c615747c4fc8712b25c445391112a64c8910b21564585196f51c21d3326a055aa641c54c09444bf94f2e22829d86d0874d49e8a4a724cc44c99aae51d2713b09f13208b32c5b90e38c2dc89ae62cc2899d2769a89a8a325623ea989f4f425cb797955c2ad4508715618c518cf12e1449c8cb1662c69da8208a4f44694112e2451146c73)
(br 134
(k 8 23 0x15e22651ca9a3e13e47c4e48a8330ae332378378fe2be4f88726ca184711f2cc1bca684719e16c59a2e1367183388b8872d264cb987726a4895332c4d4a69422265048a8b31c632ca992e9984f89b05e32c719350965cca795b2a6284b19462821320e24685990e0e23b88b0de22a5591f16e4894d15727c2441949704a10e8b8411325348f9a52865089c89d146284a98ab93e5c8489c68d8cd9850a15bc7186709e4545bd1713651cc094920c5a4ab864c974ec7191509e0cb46d3928619c4f98f30226ca495b28e838c09710cb1061d94323e5b427c5c943196a68510af286b784d4cb19c4ed4909145c19c3788313e4cc8f8af29e172a6a7227a4e49b08345453c50cab51d27)
(br 92
(br 147
(k 7 28 0x6182a87f2825bca38cf26630c2685703e2843793e0bc1e84f8d6244244630208651d44087722e0de488e61430572bc1a86b2ac5319b22c2ac8b8872764d84883f8de2641dc811162c813e23b0e47c9d96f19c0aec289b2564cc378439861865184449b19daf0619162bc1fcc383f9461cc4593e0eea388ba720bc33c378ce0ee2c89b0cc33ca694726a4ecb79631964e53d)
(k 8 24 0x8f93f14d27645c13233c958a345d332a64fc45d1b16723e50c5345dd115bc2bc6727611a8b90e2364ad354e445cbb95344c45ca987f30e30c5983b95e0e311b32e4d53329230c1babeab99b09f2ac2446f09f15c2668b8ea03b27d2b11322e30c598af19cb1833a7e2722728b88e28c0ea2842856f46c678cb16630c4584fa6622e5188d88e19c871cc54c2269997b2b64fca993b1175cc8f8ab1cc45ca32d650d47021d330254fca2a3e4c4c89471331335251711155c4cc9fb0a14155ca184f94719e5cd3329a4ad130b2a2e38cbe899a2632ca991130ae4854c2ca56d688b93358c45cc289d2561d4a695346d15))
(br 85
(k 4 9 0xa09964ec5c51713623627c4d87e2c45188b)
(k 8 27 0x2664d85b2748f93f11f66c1d55309d49c2745988b20c47d1b0810812824b8910810da5244e84eb225289b26a236244872e22822b83fa3e19e2d88d8911bc1bcc306f2c420d1532c1cc4d4322329ad2b244c9729a1574d49f46c4c40914c49746c7513b514a381d89e1415bd1f11b0c68881dc7f1b444c4d89f8a31949aa920438e68d89928a58ca49112ae30c6784b8ea27cad9471468394309aa364cc4cd450da5248f89aa7650ca3a2e0731d44fc832ae22ca19616041cc4ec9729a604a49072864d4e304397919658c3f8cf4d425d492ea58425d4509e51c9f83ba763828889a8cf2264fce486d2924ed4104ba365e4b191154c22e44c1dd3525c4f89b2ea445a503b92e20ca31862de54d8107f27628c4c8c328e4d4c0957292719434ac1ac418459960d2518af1362640ca4caa61322c8a50992b20d24ea9208b1064e9860b24d45bd2b50454c9f49ca1))))))
(br 183
(k 8 30 0xa995f10e4ec5b8e315326c5293d1428f97f2e64449a96304faae0b62b8b196e4e41662daee2be52a362622e462a162164c547046c732dc749390fe2e4a384f10e958438a528e5249588f8ce9f82dc4ac6590d284bf8e91668d84f13619ca390610e22cab89b2728386184393e938a187315e0ee2bc590af27e448429062942444499624e4d85c9c60fe41c4f9472cc484e92ac4845946586588515e33c318b8a76276d68b724452854c5b28454d4d0b355c4c4b8abe21a2881d93e10674850ab24fd1b02749c3a4a79274e427e4d4559af1d28d99927a0e2409812e65249d9214ac24e55936256a2832d1b42c46c3995b2921dc8393319619cab89f24e5c4a98ab13b2cc859453144ace315328a4e43156335e2f4b388144497)
(br 147
(k 7 23 0xc5062b0651d532664e44d45c9d22da8d8b69ad47c2e47489230a9d8bf8139d29e88b08d14a245671634c44c467165316a188d8a1ac629ec593526623e52462aa65d454d3b4ac30e8d9310871225c9421221129589f12e20c3390225628c89844d4958c9ca2213e1bc489471064e4c30c51722ace3)
(br 138
(k 7 20 0x5b21c6791b2e45594d17a5c419c5c83b2244195908fa8e564c2a7e112658a98811722ac8d8224558b94c43b0b927c2895958c41c58d1b1662dcb39334d419e4f8bd29a978518a193e2fe66c6353116e4d55713347cc297119617a8384f8b928653450ccb46c50c8309999628a1a17d09b19c8d95320e31aa1a1a4fcaca721224e4e3)
(k 8 36 0xb6a569f93d2d216111b58cba8ab2222052b1c641ca693d1362cc7490d0629734ac7490d4843387715960458d5312b4ec4c57116327c4fc8da6a4b8b1ace1452c6db8811d25249e9c92b6434128b94bc8f84ad1b06292127a236559532ea56c85a5641c408e3166256b89350cb4c4284e921a4b850a26256c08b291b4ecb385ea2212b2151f1652c64447489b1724fb4a10a27e4189f5ec0a242a8e1d246c4d49f3924444895e25611b244408771c660428a4d4ad93d6dcb294913632c40a564bca992e59c8f84b92b27ca3a660d230c338812a62c64f89150c0c566d1b05bb36266b3836ab28f94f10d50c53d6311b41ca38a3a163a488a720c527c27c1369996527a8f9590de5ccb18ab12e5f48394f1634bc9f93b1c64d5810a21d290840a2213c3a4b0a72272a189e9531c62849990d28a4d498a8e13911b4f4ad93122238c9730a5c4858b923e51c2d94324557))))))
(br 160
(br 51
(k 1 0 0x0)
(br 80
(br 149
(br 75
(k 8 27 0x484294909533628d93308994aaa96d1461bc2947b0650452948711b174594bd05d2964cc5ea6a09fa3654ca595b2164cc97b0a5bc83a8a28a9d847aea0913148385d14a2dd2909096e28c9d8cf38c314a905e86f2be4ed311c62a4889210d221ca48a52ea3e81ec6506f23c85163173276a28b0aaa1749a8cb8a330e3285cd451f45749aa5e5245850b08f0a21f49a90a5d4889210a32964cc2949986f13321ccf276628a289b16e838962aa5949d88526638d27043b0e5dca4913222226978439522dc46d0724e0764293e2361f4e9)
(br 81
(k 8 23 0x2ca55433c555631b4b69491c624e99843a7e1cc9092911e6341b42364891a0be4487311e42c2347f0c509b1fc2688f2b642c41ccf12c12ca182121658c6794b24e1a89fa8eae89394b1dc3141cc9113605d314890fa4ccb718d2b24a4a393f06a0943b87d26658c5952718410e0616345b8998e61f4838e946c4b13611a478478cb2e4194e314342c94b0228e28e584a191b1221fc90843ac6628c686e0c5224b718152c23c4d0d298a1288da0e0da3b8938fa418aa8cf1c623c3154b266584909290c21f57511b2525d4478831225e8a98a7ada56cb196b11f584315592aa2b29f93351423658ca59271061348398a1f4a9)
(br 97
(k 2 2 0x938b7)
(br 71
(k 6 17 0xb78438af9212662a48996e5145dccf20e2f4558678fe0c265a3619e2665b92121656c44d7708e2be4193b15626c6592f27eb183f8b713c33d47)
(k 8 27 0x58c41c2ba20eb7b1a25e3f8e60452ac6154521c2ac369456c427c2b15d70c1fc43a960e20bc3d0438ab1cc4316f296cf85b8774841569093533e3a4850a290e0cc5e8690be38c418732a427c5b9228d83993f0ee9988399e28641c1587b1d2124368bd26233caa95308546c9a8b909f10a38c909224cd27021d1b2b638c6782287358cab0de4fc3d8a526641ccb0214b71cc41c39a7e1563149494307a2149a95f17a1562c8838da2ee6784f92218a908898c628a5b8a29c610e998b787f2a61ac998cf2263a59711326638c399074fd1b16f2ee21c9f8e32762f46790720c20ccb16c1949088514a3a4cf8438e94cc9b14b11307f1cd3f51c0e643852a4e1562388d99e1b93964a42f89124e3982490633c218ee0ac49c2193b50c3d92f12732ca390712126c4f)))))
(br 79
(k 8 24 0x10d1212668f897a9e2e4aa8c6a622ae8992703b4a4a50e914a4280ec6522411242a6a08e0dc2d92915622c439472aa25c5d0b087707649c6504924e4483b90a468aa93541c0e6328691bc21a428a529e4a4908528da2369a810ad892725e4d57f11e16c34907614614aeaaaa182bcc69850af0b46503a1a4178b709b29415e294c69135fc7708b41c1954705791a2d89aab2252aa84a0ba1bc4d9522362cc8392f0b644c368b1a6a26a13642a6630aa284d461564aa8838852a404e55a4e10a1272bc4d85b2364a43488722449d6328e5654b12710a378af94b29444c4388fa8e2a4448852ce5b43486f24e0d2839161331121d8a92b22cc9711416e9988986521c4cc8992e51c21c8b11b53c33d271591062368995624e83822c870fe1944792f28e0cc89a861bc54c9991316d50c1bd5515241d2931458c5c91b29e29aab84392e26d0b)
(br 65
(k 7 25 0x2968d95d294b68e928e524859210a51dc4d91109b47c548a305582ac7f295c710e22c4b8a323644454a4e2c626c8511b10a51c489121072c62cc9782f11216c5e8a946c20e52a7e28d6116310a868aa9214a41568d8a323c5842956338c25c60ca328a16e39851a1a0da948b19c623cb38b19964fc6794711b1c632c9094b47c25c5ba5e28646d130e342cc5)
(br 84
(k 1 1 0x153)
(br 131
(k 6 24 0xfa4a53b29e59ca495b04a50c988286b293f46cde96928ab797534a2868882455d44c4c4590b994334a5246595721a56ca7825555350c22364298113152c52d2f0559532449494949c4c547)
(k 8 27 0x12f2421222242c91130a594a494f26a9f91f286262b78ad88e28c55c7711310e47d333022aea58a1a5217a1b4c695d33629e329a52b229ec28e30912b2b08b795d1724c5571451644c4b9a6a2ba898350a30e65642b9572266283294a10ea191f05596629425d630c514a122ae8771c61f4870771b4a698134aaaa3612e24243a1628a2c2d28c511f28c52c5929e524b188fa62594aa94326a4cc52c8f9334848596f08e605470aaa8a2e4a19530b22c6998a32525bcc086129638c25d0b08eb3843458c5288d0da4fc1e8772de09457a364d42d8449553149492128e2968f89894721a4a52f0e607d2bc8509b42c912dc19426a4897212c2c8c51632244283f8af2225355314b0bc2387712e2aa25c6588910a2ad2923638d27))))))
(br 149
(k 8 24 0x49c1dcb903f18716c9390728e3283684f972574d299609118d4b0891620fac689b122c281b44c4a5a3e3288a31a31a6594a1431fc518a914acf81f493aca9088faea1211fd3b02a9465e88f965262a282a8a516e51c5e9632d641c9c91108397251c5e8ca38d3f09b0fa38c555110b28fa5d4d7955242584cb0e227c9726a24225c4790a1074fca585ca4e5d41f53d08d22428c9f1652f427625d210e6429355241b42dca32de086a591f28e0e69f85910a11f46d4507749c5d48886d31a5bc9094f11a4e4e3058996106888e31272361cd1f01d41c2a45907d214a38fe16116432d274ecc50bd08746ce9)
(br 131
(k 7 31 0x13b1312f4ad95d28621c398712c2262aa92226c5c86d11a294a48398a929244c9d9064f446c7718a27642987098922ab85c8c514b435391391062dc2187310a52d4711b2ae4f8428cb29213e214554cb1c61393917a9382c93124e2448b062aaa4e51113908b454aa94919649d35)
(br 137
(k 7 16 0x4448f87728e27c27caa8ae9224c42c95922a2aa11a8a8faab8154b949c2bd3514f2c6171244328a92ea47d5724e51cbd0af10a47ca51111721ccc50bd26a4845493b10a38c5295524e444a48c54fc33c21c9f11f2dc9f9471d21dc83)
(k 8 24 0xda2445282bc3993f51c8b2e617c598a590626c7183994329652427d6310a08d2e43b94910a3f8a516b0a532c831431729e8444ab93654d8313d172224a304393e294139570b22144447328e62850cc522c26c30a6293e51c5e9522c671a4e09b1c62bcab985316554a991f2860aa5ca4e9d850d5324e514df93b16653cb997d1c656c47d2121a52cb18835dc34a21caf09128cb709d95555c970b912728ca58b9b464fc49c832fa1968a89b16658ca98e31d253d3926a0be2624b93f23e5dca98af14613d2de5748687123e4891526a1224289e97a1222c96649c24404248a7a4342b99616349cc510d4e42cc5308312e11423432d7710248844b0e0da2488b08d2dc3e90e1352c6488c514a32c244872e42aa418a52621f45c8ee0be0aaa3e0dc2b8be10ebe9351b41b4771621624882446d55c4448d12722c1465c8532bc2349710a4f89898126a4e4c385f3a51b))))))
(br 141
(br 43
(k 7 25 0x3f96f0869063b893a9e32eb0831912454948ab96f27c55c3b92710e8f8488a611f434bbae22ca5cc4b93f336294a19270244a112eaa8a527e50c9399b5e46296d2c24c44488517a454b8a0e2221222a8c51850cc3793f1632241f8bd10a29457a7a27e7481fcc50838fe59a720e64e4cf0a2898942aa8b12722aa4f9211974a4cb)
(k 8 22 0x3788b2c25094d2524f441c9f0912149085192e4445e84ac09e4e922469530b7276ab84882f5a41d4af05f1b42dc830831dc166ab89109761c9f5bc27c598af2c42dd3913d51425c50c1d52b0af2448d0e210a1d4578bd27643448873272228258ee18a4488b86291a748a985c8970e64683f0de11c438710662ee3a9662723a49892b16408e5087720e2cc9f09f15914a4c43193f2a64448a85516622e3e91a1bc4d5071224185989f0e6444c789da5218c5188332c09c3b88913e314749623f844487185284444a992b49c5c4b705093ea68a29312425fd3b0b74e458a3e08d0c63a9711160f41425192211c2c93914a2e43b8489391124443b8e627ccf))
(br 131
(k 7 21 0x15913167c4d9b312b57c9e850aca5dcb58c59772d6a98a50b10a3235171535ecb488a916153554b589117a4546588514a5fc628450e24f5271314ec294af9532224ecb5a8a1574544d93d2724ec42a8e2aa86849ca996f28e16c45aaa25c51c8508b1c627ca99451dca1854d554ac5553f1275ac5553b12b4c421a6589f2a650cb59471d22cc4d87f16e145151152f535)
(br 139
(k 7 29 0x26a1d23a9472761645bc8a9452e265cc98852425cc4d8bd1124eca38b32c6444b08e92445544ed6547c18c5955529e9c88f9932424ec458c52c449c519432aa47c9c90627249c9a8830e95a46fcb11574ed810a19351665bd5528a4849caee27626c9387529470cbb94524e50c2d91f03f91acf96f0e92924f4b791f1361d4b99430a32345baae14633c5292e95929)
(br 157
(k 5 16 0x32eb1a7a47ca491129e4a498841a8e58420cb712e55c9c8b3)
(br 143
(k 7 22 0x2115e56cc29732c24e4a18a9b3e28ec58a99961069f85304196e27e939c61c64d8b30a9aaa4fc41959127242614a4942314658b31cc2c226c599432349390d13e30e7190e256af8aa8e316e0ea50851a8e142428a984593eb48a3a425154d15515551c459390a1a4e2d2a393e28e4ac851436142bd45041b362cd87060d2727c9c9690ae26c598cb33651c8708b2aa5ba5214621c4ac98ac24a44fd5315e26c65855483534a5)
(k 8 24 0x5189fa22071a221dca987131438c444c51f4428bd1364b8a78e34d425c6310610e1f8d196151c298a3aee26a7489f9351495545351514d4f433c63090a221ccac88d13e488a9a5214c5dc39ab618a53d83088a9eb88c195355c1314455527e294444631064f4908cf4ac214889c615b55d4749c3a4949111062e44d96f0360bc28c9f9c65b89e95722c54cab96b14d26c908e3196578306a6a4e6fca793f14a56466ce32c25149c8872d60a6b06455270ae56c4193f4a462cab9452724c57708757c12cb726a5bd43)))))))))))
(br 139
(br 130
(k 1 0 0x0)
(br 162
(k 1 0 0x0)
(br 148
(k 1 0 0x0)
(br 71
(k 1 0 0x0)
(br 103
(k 1 0 0x0)
(br 133
(k 1 0 0x0)
(br 143
(k 1 0 0x0)
(br 100
(k 1 0 0x0)
(br 116
(br 92
(k 6 21 0x2bcb51565c4438a50ba284919410558595351525f91a2953327e09b24d2711628c3a891a0e0a1274b7095184214c50bf0e62a49388716e28c2b86114a48c81)
(br 138
(k 8 21 0x12e2de9f8a18a91365788eae62965357d0ab1bcbf85aa5e4c493829a5797f0ab524b996aaf85293f4d435c435350ee21d1b0af2044349a8a92365cc5557d11b2faaf812652a1a21a588b3136274548b725c20c5b9562ae2aaa489314952c5b1492662745b8e62c2ad8529960fe46ca49612969f8234a509a8be564a69a92863f85716226c594589770fe8688da3a0fe5486111232caf2fc434625352b6604bc9492fa4fcac85989d2ac93961102166274ada3a08d21c588b73144d4b50ab4f42dd4d26296839899a1a11a2c4275331fc2fcab11649c5251b0a488b1fc4352b2ce56c4a8894d457c348de2929f8cb14d5bd23)
(br 98
(k 6 20 0x1330a48fe27aab895ace13a999471232351b14956c4fd2d12d2dc2ad6f22626c44c8b03f9611662dc5fa7e25449a0e29616e44cad9334fc4d89319c9384b507162518cb)
(k 8 25 0x24e5ecaf8a18504cb25c56d4b2f42fca50e234656d0d0bf2dc11925ccb1361fc438b50d723a4b4254771562de1d8ad8a62fe2a4b384ba8665896a7e4c49d12b23a274ad8b71524c4408b52fd330bf2bc0832f53d0d717f274278bf4342f53f29e17e578afaeaa3832d0d11d2c65f8b39ae1425a8659162543aa6a0bf4d45ea360af2ac9f92d17e15f29a4b94f1a91fcbc96f0a6a665d4bc95d2de44c9695e2aaa385045f4644bc2fab623229aa097925a574a4b2608517c5f8cb2924f4249570af50c59c9b0cb6a42bc4b97ab28a585a9ae1364b94f22632c5990710648c9505f8cb2922ad330af2545ed23326b88999168689995227a938aa8bf46c49c4d94f23621a5f8af11b2551d09686322620c5bc69112594b52322fc408838ee49c2a95923a1d49f96e15f28e534b98a4a9646c9f8712fcad8cb2b25bc4a923294b1))))
(k 1 0 0x0))))))))))
(br 116
(br 103
(br 130
(br 147
(k 7 21 0xc79572965dd6b2c6554b92464ccb795304e93323ac894b0be136578814ac4ac408d613a284831533028c841a5a10653cbd02846d08e8da5296f15e2e4999354f44cd5313d0dc14a338bd1122a44d9530852bc508374ac17a9584726227c418a915e1cc7f13d464cb04895e1572e4a110e1ae4549e8e21ae3a8a90da274498a517a3151b0a51522845b89b2822f6a982495e46c46d151222e513)
(k 8 24 0x2e41572e4d703f9352a68da8e17e5483b96e31451a561724d851906534b68bd13f12b25ca688b29646c50a4626a2825149aa564c4a686ba2a22abd85eac62364992344c26c4ac2851320cb685f2964f52d05097a57cbb8b917e554b28932ce4f4a595714b4ad5b15f11b4fcb38af2da534989532b62f4969234cc2fc1fd2b04d0be8d8c547444c5045548d26a8d88129a4f4b693110648c5f89b18d4cc3a95b18a8c8cb17f0d714546cb9a3a2caa085ca725345e9352da1729192d03f8b62c6a3a2632c48c89ab61962365f8b69ae9e84d916161465310891422328d8bd0be294628a928d4f))
(br 98
(k 7 36 0x51d493225cca088910a2c49d87b46c5493f07f15c236528ab93e4382fac25b41cd772ce2dc2dc959312741fd5b04ea663397e2924d92720e44c6589388525646d530918bf26a32c43a7e54c8311b106458468831bc51491946196246a28ea11646cb9)
(br 94
(k 7 26 0x21a25e35c4e8b711653c9d9391354acb797b0a307725ca3a669193127a12b48c51a964fca9856c48c83274a79751262be518450971963a84e9522b61d46b9420ea5b8a284ba1a2149fa6a968434a294683826c2a92e196428a52045149a97f29e224bb96714a234a38b724689886897102136a295e1131022752d14293844d4110a29457a36136284ad94509744c52ccb12b21a2951b14614641846a0e49d19)
(k 8 26 0x4740ab92e49d152be2e49894f294cb11a2765744651d28e3b84e9071524284b9155242146f041d1d1625149d1a455c4290224c5788ea7a2622625544cd3d19616e8e88aa9a256a293a28aa485291d2e44ad210a4a6625d351454648397e0bf234658269624c489a5a07524e4cc5f8852da22c9e93a5089893d08ea92316959312f617ca50de53c5092723244d1b145133555410a115f0cb256ab8d71264b8588a494a48c03489626d5f2949d89d29e5ed5713e2e4bf09997e33816228e9a89757c4394113a1722a91d13e5f8730c61c46ba3611512e27c498b926a4695b10632c2e49b5b412353cbf97e5cc6b8831422829596e1962848b06908d2846b94614613a588850852846589f1164bc504b292e2052d0a10e2236b68a311635cad8cb0a51422045892e53441a3244c284b292d1622950709589587135cb9896aae32ead89794f5ec268a52342353b07746c504890a144c5c8cb2bd0d))))
(br 98
(k 8 26 0x77010e4293b4753f12610c5284988d4cc2783b8ce2dc96810a2a4524690b713a9da3a9f8931331dc5049dab23f89e91910a4b42953f51cbf035a4e2ac9f9c21d425e2a44985f09e5bc4d8952b644c658671ccaf825a4888d4fc2283b9561b4548931962544d91314528ea78751fc0ee9793e49cb1147147294b38b72262545a8a90b72cc4389f27632c2fc4f24e16c3aa6a25aa989e91322c1dc3494611a26a5a85585193e2d4598a907f44c4a88993a5641f8b109a968a28ab12d1c44a9132dc2762551d5845a48a97e0b511a2fc0fe8995651c2cc5fade9f90a16a215530439463b85184393a4984e92d49d0702dc7f2864f4bf12a52c4d8a30ee22c898cb12654c8da0a06f13e938832265cca495b2de594978ab12632c4291b27e2d4b9)
(br 138
(br 107
(br 140
(k 6 22 0x11a4d40932de2a4ae93151c8d20a134a19552b2535650ea2d6554959331351c52d0af44c2348130232cb0927)
(br 150
(k 7 22 0xa907512727253498952be8b70922442268288a2d416a9f92a16a458828d217e998ae9464349d2924d4266a49232fa574aa83993513ac493f0a9474a189a8ca49c8993d2f2226a698120a4c48d1430aca4e829130fa21a46846a0e2fc4752f2662bc1d53f0a252561)
(k 8 27 0x2bcbf27e28c4bcb517212317d12b12e919672755716e17c51d4924e0fe4a84f90d2d42d43114610d554ac9492865749e83888127aaf95e0974cc2d4bf27a2a4a193f13a44c93a9a16a29aaa87e2fa43446c3b897234254a916e2d9622862dc4ac42a468e89191b1a44582c52332c29a0fe8e8a32745c91b0d23a827ea59232264694523a2e53505891a4bca591d26a4983786047f28e11a4d51b28a57846caf214ad8988ae25644d7311b0b755cb517215f15eab89b1662fc4b88528e498498d616628c4b8ea1461bc498690b62d4a694527225c5f93f2b627e8983ba364e8a196d29a23aae8b759424eab93512750d2309f15e4d45c88732d05)))
(br 131
(k 7 20 0x12d09d1562fca99451721451d12d1d48c9492b225a588e105fa7628ca502fc9d16a5249685f47f2fe2244686126d3f2a62cc868b912a3848c90a2323b8aa82a4b0a7e9690d0b151cb89531c24d48c8cf8b5156514ab8830e6a582fd1d1122ac599131c22d83494613e58c57d572fe44c7725c2745a8b314a20c8993b10e26c5c8950ab28c7092603a89d4b56127e2c4be885292224b89192be4d49d8abaa62e527)
(br 67
(k 6 24 0xde5784aca188905f59c248b70b92369d97e256b989b0bf48c4b94910615e898529969f810a2951d2a62753f2042251905b0fe4f87708d1a449875)
(k 8 21 0x10512f20a4689f10a38420a55c8e88296a8d9264b449c4bd330a6a26434b52c429658886a9a4747d1272364cc9a9054fc49c51c2345aafa5988b2865dc4d8fe1051122a49994949c28c474828fe2d4950951f47090d5841dc4fd1329425a4683ba0a25c4d8510892bc4ec732921365284e96a5b94513f05744cab15325a418234af0de4bc9f9230ea5c8938b912e4149f86f15665814a26d5f266152d492e0be5a99327632c5341c46594a2d49895b26a21a56d57172578a5a3611ab38bf852a56a38a1a3a1964ac4294348c2d44749d4b446c4ccab25a4ec17f23565434a6a3206e22407d294970e615c2f90a5840fe5295e5241c22c94926a5a8a4a762e45245290546c2b61c44b8b50be46c7f09232cb386113e5242bcb11722389596e09da664e8828b72764c42f9610fa3f8cb15e534709352922d52d4fcbf))))
(br 130
(k 6 24 0x1462be1bc4088d17f20c35c9f10e13e4b841a7e1c52705c96e51d3328a4e857c2b9913462fc9f96512a51c9d4b44cd5b0a92aca985e8bf13e254b99652da4d4afa3613d2753b23248c898af)
(br 88
(br 158
(k 7 23 0x1460b6578cb4b4ba896a764e429296a6652ca6a1a1543a94526225e4cc578bf9332964e4ae97528a6b4a6a1a4b42362aca788515e5eada20ead8cb46441c97a5621a5b822c97969214a284b97a2bd1d12d2762bc9992b3465748d8ab996aa88388c91b2965f94a0cb2fd3f06b91b1024642f8cb2f527)
(k 8 27 0x35c8e94d4cd5314a2ae1dca69732ce29618c4e44a82fa5a9989184f272d69ae2feb589192d55435d1d0af32c48c8314a8693112d23a2cc419552724c4ab92350c9d85944192f434a193b14a4754514528e04b90a9194d119114234af2720b54bd2d23a16e4e86514a1ae4193b07732d0d09d56c9897e0d716e16e4cc9d92a4e4a197f434918bf23a32c4194913356c5286ba8a95817e2d56f28a99a7e0b535d1318717a25c9894316620c9993f2be0b54b45b93a9388c98126228cab88b0ea5544e923226474ab0c98a0a960c69ca1a2ac25a86ade50c9d886a5e12e5293f2621434b52b2a644d0709982550d16a2445191335c458752349d92b13a4c4528a9119514af93f24e8d89f))
(k 8 26 0x59d1d25d0727e0852f68e9421425b8509164ec5552708b1943a9312362d40bd95f504a99392566b8931462dcb528a214528ab2624749d97a03595931257cd72d54d04ba4e204559a317256c6594d2e61d4a28a527e24eaba5e08397a51451953256134d71411ae5b497aca25e6584697e2dcac9554b42dce10184bf12e17a2e4d727622c508cb43421a6b8851124a86bac225a5182ce5f94d1968696a2a4434ab0ea17ea291b10e0554a12fca789325a27ead8cb0ee21aa5a3a1944a8750174469612845c90d042ade24c968873324bcb08b92fca2a3a2045055f35c5045050d2d452c5b8b291d25ca294f03b4343786b89a234518ab2f498835d6d2be8d89794f17e28455821c5ba1a2d48d27e1d4bd8a948c1ae8685ba464841f8752564c4ac93f51c7093a08688da3251c3f9234bc5b9492fca505096e48c528af23254c5a93549d33))))))
(br 112
(br 98
(br 147
(br 107
(k 7 21 0x3f85f2fe27ca193f0b2a5a25a8683b88d4bc4343b9792ca0fd612660f64b8ada5214925c9328c4bc9694725250d6f0971bc25c8509993a48ca38a32525b85250d11d55c4c9412aa21a969250ce5f84a4b11945f42151d11a4fc3294127a12a214a787f1325044e9264a4e312d0ee828c29492464bca192920e12eab88e92928c114949555842f8bf0624941f8852d44344996127e1ec328518998654a49f0ce22c4e9052165bccb)
(br 95
(k 8 26 0x2262268684f8aa8a391d0cc4495610c89a6613e44cb111d1ec1c52306d2cc13e2344cd1d112558e628e528b511d0ca3f8429254ac04322c51cae94321a9281b8520ec3f8592d6282899562d43d83b94aab8294732541492565591324a908b32f242c930932661942543724644c971130e24f4ae8a392a4b427c9e95556d2903689ea662cc2c47f14a24cab0b20fe4c89712a2d5390b0a1a28ea484aa7a23a499392565544352d20a4882acb327a5244753313944c928912164844aa3e2ae0932d52511a484a093f27a29455d39077574e3)
(k 8 30 0x4845187f12253c398ab2724bc9f4749593f28211d4ed7f0868ab10a1d43688b0d64f97d27e48cbc84f2b6194cb04993b595250952b6ab8b2ade2528fa0e51c475050b8a0a4a465a5a2862cc5197f292156a38b5b0613abc8ab8a32b25d4a18490da4bc3e9614cc2743714a4948983e80ce559255542756f474289412263484289a292494b09232269689981bcb320e2149d2268f8a392e20e4b4b297936a47c36a522ba4944754928e1444aca51254b44b52312e44c4ec96a528696e15d12b1462751d2dca088d32e4ec498a527e718b48b524a1060ee156a4aba0d651d0d10d68c828aa92a25e92886a262769496e2ba188a786b24c9f82ad472c28f88f8ca226494ae8e632c2ca32cc0a3a44c9297d2c24343a8832c627cbb8659a30fe09cb09135044a883aba5649c9052164bc574869332ae6bc9096f4ec9f9472924b49714738d3d)))
(br 153
(br 107
(k 8 27 0x3491d0fe302518952ae26c4b85f16133c3a86f07e2fe28cab8b62969289697e28a498b10a092f2c426d3d2fe49445890a9644cb089f28a0c65bcc0a9e226a384693a8685a92f2c217c4e81948e96a4f89754c2d45f8b11364fca29432fe44c4a92509313a4ba521571365cca49131ccb78892565b44994f12d4a45f8a28c28884b891a1a1cccb03584b97e24c298cf0b64fcaa96206e4fcb799312e22c9f0ce50c6582d4730c624c4b9362748515718127489888a529c8ab8a338c1474348b0c644caa9452b209d214a2a3a28c9293924654c1fce3252444b7)
(br 103
(k 8 24 0x498a551c8e86110d20a4f49295f2aa4448f9560e323aa391f4e43a8ab9961564d8558752c49584b4a48932aa44c95a8e1ec6595b27c2744889f12654ca29290f65dd4f0ab2fe47ca2a7e0c0aca4b486a8e238af8bb8eec98a393914a067292434bb93e11c4c89d1cc8994f0bc8ee4d8588c624c1cc5f8f6126ab8cb047c7327cab89308e4ac9c99f22653c4db261bd6708b16d51d4b14509f4bc8895713625e8e8529112744352907538c29eab956111524719714e452416c5921a2928c8ab9266244e51313638d4725c10a484968a78ee224ab0674342744d11d47c4884594912448c244bf1fc2f82749744c4a4e32561d4b7)
(k 8 30 0x6117e2c212d19d0d2b252490aae292bf88681a073475af0bf4a413d55c8992329e2ccb714a264d78ab0e4a994508b12e3d8a28ca28aa0826a3e28caf889889a3e48cada720b247419c8e95b4bc7f11f0530fe26c4ba3a51c7189625e25c269770e20f48992306d4e44281354506e44c5b85ba1a56caf95707b1dc1954f28e5f95320a48827464d392a6494b72d238cadaaa58c1fd2b0ea08b23e338cb1261dc59882862454d0547d6704d5fcb19552264a42949711f584525471cc0472148b1362ccb70b61363f89491f19650c9599f2aa1fc828b752c2ce8fa7223e414a389321aa78a39560972fd5b1464f827c27c4296f19cc090512f25a5bc4889512ea38bea525f9531c62753f)))
(br 159
(br 107
(k 6 18 0x484978932da0a356ca9a5a4ac2da9492a25e3891904d48c4857f1235242229e92344c4a4b107322210aa99491629285950738c25a3995b41427ccb)
(br 81
(k 4 8 0x28a4449e83e92e2ac5954709732c4e4e3)
(br 75
(k 7 17 0x25224a6793d09d09f4f51113627a444bf13b464444590bf4b427d0b0ab28e898a2a462a6274718bf27a25283a7213e2cc54c67a7297841d471c64447d09690b11941c7328625a5252313620e588a28c605f514b308d0cb4b52f1291f4899220cf44d05)
(k 8 29 0x13e272495072aa504859432c62aaa79132760ce96857c6755c9188387616651cb292509e584d999324650ca994b4bc41c4fb0e20e2fc13e3291661c2e92d2aea28a29212c64ec9d14738c2fc1545f9472824ec23ec9a8a2524bc8caba27471803ae68384f54724a5584949f09259890aae32c23833a5a39892892a8a53ca492d24655c71a5604a96351c7190b24250c8886f12632c4e8a519d7707311a0e63692d1d4514116a28fe20e559770ea38c4e86e13e574b696527a19ca492d23e42c2fc2fd1f2cc1cc9310764c47c9d28644c9182cc9297e44d2f11332cab8e359c156444a19392ae33a0a05589dace4582d4735cc448990cb2422249d0b508c670ab38c19c5592653c9189ea2626c5899e28a302514a1a0e1225f89ea522322fd5d1c607f41ca49632862fcab11f0f42e87d042a0e4e82cc558bf0a64bca193e378445072264949d92325e9c897a5a1568297719e0e32fca387555c57))))
(br 85
(k 6 23 0x28d070cf64c8896f2924b41dc889794bcbd9630970cf47488a7211d25c9792d0fe4588312513928cb70cf2c69095f2864ad5725244c5f91f)
(br 81
(k 7 20 0x21a01a52b2aa9d88ea7228a8c93e4849783992f32c25ea2a22282434b741c51c595070ae50cad877196414889ae28e29e83a4609ca76594af93e484a797f25a1aea589d8e6282868a08d70e64b49799629e474868834ac49a5206ba5e32cb395f27a4a42dc7f28e16d4b12648d7b09192f2226b864ca588956c95a1a24ca186f06f41c35c8692f272afaae20e7190b)
(br 89
(k 5 19 0x23a2745f9190ca4bd3b242838cb2de1dc9189d9c614f4ec932b64a48990b)
(k 8 31 0x2463b891a5e58a1a076254b512315c0e69d86ba5e2543793a0b148c9d9652b61c4bf091a8e6055307738c48d0714f20e38c930d71c64bc499612a641caa939136274a290a12548c9796e0b52150b03d87333c48cd720e24c5fa2209d48ccb16f17ea184945b90a4f49d91112653c6595344c4ec4984b824d073064b49f09333c828398f60841cd6b0731fcb196a0cc47c4305f8e62989696e2763189d89b1261fc4ec8f93e2dc5f94a09b16e4589f20c08325d3b53c474679212fa4b4ad8cb1262fcae96329e948a2a860bfa525b95319e14a399470cf13e8f84b92d4941cc9497e97851cad8cb29e2fc499634a48389492e50c3296212e7184849313a4a4c184faa62dca48909252fe4a5431071a425d6325a32c41a1a28e55c9782d92e2fca196342c14309289a5aa5e5cc2994922c22d0721a0e65f88392610a588cb2aa38c3f9ae4ad4b)))))))
(br 134
(br 113
(k 7 21 0x972c49397515e51425657846a4e144a093b2d650c28c93a0e26c12e8396617eb192a24a22c4a8ca24e55847855c912fca794a0af14a9396e14535c515072464e86b8595272dc9d92b11a2945590a15e25225c58837aaa28c5993b2824a86528a2945589b28e998ab8274d74cccf)
(br 103
(k 7 24 0x12f35c258a525a588a38a38e64b4a795510a5fc4483992e474498294c955c3d89d0bf0a6264b98710fa1621fc9b0aa05fa4a9788b28a1f49707e24cd74cc9585290612d2348f01569783284d2946b97e274ab8410b29987112620c448ce14a2ac8e88f24a20caa9630bf27ccb0671ae5b84b44bd332566b91d30a19c4984da461269d92919657907)
(br 88
(k 8 29 0x911572bc2784885f95d1fc618ab0bf24a5792b49c41c9391623c5184f9470d21c48392e20e2569396609149c978a31f41662d96e12e1949d0aba7a49c4bccb2ba4944782552f51ca084a8971468395b1274a51d09515e49c3487b0fa13c2d873146614659252f427c8e95d2524b49098517a2665295513a58c9584b15d12e13ea384b0bf2945e89d49c3887d2b623c5b84a84b22c8505e92a2743687d14a16c4983b92549c4592d2b612a6588d10a4188e848c3289b4cc7f13a266474770735043d96b20e09d4cd2f06f56c5044983293a58c908352ba9e8328d213a1fd2d147246504978b62666581252f2f424a3f89e23c1369989f2fe574145271062244895530a24c4b43f09992a5f8abad61ec478928fe0a6a66978490f623c89ade58c55d4b09d4844cd3d13d41c9712310a23c658ab92308f4bc5b9672549298514124a23c932bc2bc2bd3317a5f49686d16548483a5228cd7)
(br 95
(k 6 20 0x14d2bca192f2da324488475bb55c3d92a13b4a49f1321f4474ab16e1aca28d094a09f25e4f5330fe48ca286b14a4b907)
(k 8 31 0x5f13e12e0b78e2aa88392a5997f2da2424189399623a27c4992109e1bc24d2b12e11d254c78cb1065fca995f24251cbd11e6b86ba264b44cc6505b9ae91819428a9996f18632c968b71344186b0bd1461089709e614b594735c898b30fe12e478ab20e97827c505672c65bcab94f4f4458971212f44792d28a50c8992328e13e9d8ab56c9d0dd9ae57859a4a05995e35c2888b0f632495041849d33254a595b2fa32455855146b294328e244bd093aca13cd28492ce50ccb30a083996534a196f2964eaaa14653ca396f2964bc4585b12a2bc7f06b8b497a4a96e15e26c8389d1b416e4e8fa20e9292d10704a9462f4929ae16c4183515623c4b9470fa5ec934a428e1444b92b24e24c9d2fe56c3983b22617ca197524a32c3288d1561365782dc4e93641c9297d25a5549396311e9490a094a0e4785f12a49c5784a49d27ca5)))))
(br 146
(br 130
(k 8 25 0xa380fe5787529a6b85791f226574b0a7a2a4ad8a511251c1266b8831122d4a38a91966793b55c35c9f09b0af47cae86794a25c548752b62253f04ba7e55855d612dc51c579211561dcb309191f4fcbf0ab0ee4ec658b312a57c5b8bf0d727eabac60858895849f9475ec5b8a912e294619430ea20c1d43f9661562d43a88316eab8559964844aa4e28c11d26d570ee2548c89728e4ac9ca6604f87715225c5793608551cbf33c51d0b1462d43a8a396e102938939962cd7d)
(br 94
(k 6 21 0x16209555c2b9631360ca58c369210af42cb10514654bc9f86f4cc4cc4aa5212a458ab92612942c498fa6b8ab92b27e5988f91212925d0714a28c1946ba4e25e5584a4938932a44a8b314a28c5591f11e658b7)
(br 68
(k 1 0 0x0)
(br 82
(k 7 27 0xf607f1925f8cb11620c3a89ea0e8f85fa1617e4b8590c908b0cb4fc468ca4e44bd4712617ec184589726c51c7704fabe32c3a90b25225c9ca6630613632a3227e58d2b20e6781f4bf2dc51848c858ca254af12b07d4a427c651291d4b10959392165dc178650f62346497e216398b112654c2fc3f93e07f22624c4f8772fc8f0cf25c2fc950b225e5b89491f41c3a8831463885591f49c2dc2350717e2d4ae875075194e3)
(k 8 25 0x2660652fc8533c33c970ab87a3b91d1471322686791a25e4d8a99291363e9070cf47c4a8ab81cd5347c5b84d93223e468770856944198112e2a66787d11f0c34fc9987d16e58c67a523f88f93f20e20c2788d12e59828aab8770d61c4a39a535c6188527e4e49491f11a41c5b83b95e3a8a309f12e12e5f88f8bf1cc930770fa33c5788b12e12a2bc8f985126214348494a41cc2105e1464192104a8fe2144c88312e328752c441c458a319e58c4195712e1f4ab0ab49c04b2c42084d11f164e8999139634a292a1949490719e1ad1f45892e2c6235790a31d4e3)))))
(br 130
(k 7 19 0x4744a849c93464bf02bca2ace0bf4f5570bf51cb592a15e478ab24e5842daa59212f629a9f8ab11e116a3855a4e4cd190951d4294554ab94110624c8e8ce49cb084a90a4b4559968f85bcaf12b55c938bf25a6b85289511e5b81168c9362fc5b8a516f32cb19332ae1d4548b533c16f534b594512728e23c458338b7224b58a94f43ba3e55c4b8cf13d26c6b835d2728c9d)
(br 82
(k 4 9 0xe65a8b097e38d2d11e25465907)
(br 95
(k 6 21 0x9480e24aa962569384aa162922c9910821ac6797d2c28e88ea3225aab8bc9294cc1194f4a4a3a38d451294fc2051307d13458465)
(br 142
(br 103
(k 5 16 0x7516a27c558452c61c48c89b0832149488f11a164718af)
(br 94
(k 7 22 0x1cc4091904f5dd1f16225c14955ca58af2549189e92b0951d4b39330be85841ac20af42c58a326b8a301249711626c5a85f09e4bc2c9611529e9190b523228c429628385a84b92a93842c971f42bcab01bc999950ee51c27ade16c5588f2c24e87528a4643e8a325a2d4b709d2166586590725e49c3e8b52c21d529)
(k 8 30 0x1f45a9112760b5292645272165cca193307e17c888ab27654d4f1695142cc9f0751bc478e34f412713e4e9ae4cc2f81fc9993a4290b2524ec524b30e323c28c7193b15222c599262668892a12949caf0950b538c184930861d4524851622a4278aa95e15e2d8ab0b31f488827c7f41c32693aae15e55c838891cc4188b11e8f89992720e42d1905251f216599291c623c2d53d5844644646b8af52c499330be13427424c3789f47c838a912e266408579c628c2c56311f46495018cb51522049521416e8f9124d81fd3d09d92a4f9432da42c9186ba9224e8f83f91f4ccb088f32c13624e4cca392a1a4a293a2148c91f11952c2acaf0954a40a29e89a16444a5e0d70d72bc3a96a104389272c226c5584da0e12a7184d11e27a47c9989b2248d)))
(k 8 32 0x47c4785906b96a8594524e4ec35c16d0579aeada7e9491910752c255570d74cc5184a91325a5844cd2f25251c5193f2328584a4af11e28c558b31524982b6449ae25e5793334644ca492b165584a3a4e24e4cc898831161dd1f10b324bd12f1fc1649f4f41364bcb5272204b193b09b4cc938ab1624281626b91f2c21543a88528e2a45a8b308992d246584d725c938a31561ae8397a4689482528586f0ee2cc51a7a2c4bd12a2148f8ab11e3e82244a42d91309e4849987f09a2c45489312926c519ae4ec558b322224e958c927247c4fa7a4e8085a529792a1f48992d4f4254a314125a93851ac21ae8c84529a2155d04ba3251c3a92913a35c7112904cc9523e51c9c89f4f42a87507658489897274598ab11e1643f87110a464b70d7232aa84189d15e67818d04244489933194ba9a906a0544887512a1443789325a6b8b11453248ca7a2cc558a323e658e3))))))))
(br 131
(br 134
(br 141
(k 7 17 0x4696316a28657c970912dc5fd3523e49c09a5a86116249c51c974e41425b45a88d48c658a30c2634d78a7a8e60d1d19e0872543488d24a23e3e84794a2c45a8528be12a4994f17913a21c7f07f32c11e4699e6481e8cf14126a5a45a9792ca194a2957164c5)
(br 147
(k 7 23 0x171028c558fe9d949336af97d31e5a42952328614348d4f2de08717c35c7f4d425c9e96e27a53cae9431465b4c79494742c4648a11460912ac9687709a214418992be35c9d07f12228c8d1353146f13b26a584268c530656ca191d2d454c52ca1a3a1ccc392d47c3244291f2c25b4a794923a4f4cf13b0ab9494d52d4e423e272a795b4b45586713933c6b97f18a47529)
(k 8 21 0xa191d1622d44189128e32c0c25c52d123504399250918fe5e4a7aae26a2f85297914250c4d8c51234d53b09b0be53c8313b19c50d1d12d4f4948475434e43144b54324ab1830c2f92557d4725c51c5c4afa964e49e94123a4a4ad9632f63148f8b735c67819450ca521ca286492a2ae4b8438de1490a2af85f12a24cad8afa8647838b1e15f21d7f09da5a6784195b12a5b452c52a8eb186b87f4a41fcb503fa3e5b823c94a7262833e96979322604aa85957ca48cb12654cbf896a769a81fd5f2da55c3242bea39c50de1fc8fa5a5548d13228e9a92918a11a25cb516e92847c9d935286a58cf474a3)))
(br 98
(k 8 26 0x2761fc4983a90e2c45485f27e2944fca309319c0fa5a9964b91f09d1322963a8651726784d80eac1a3a9195728a1b44694211a25823a26c529432764b95d0b5234bd87723e1b467aaa28c3063a8438438438468e89b5b44ed1f15719c9c85199e19e2c83fafaa584686890e5f41b8a52264a4369212d20e49f9570ce939560b51115b4beaaa274ae92713652d5f0b123621c3288d12e1d45994f27ea38be89a8cea0854c12e5194f24e51459a3a23a9494313f51c52d3907f1dc19d411365a84babe57443ac60b688d2acab8652fa12d4b06946c47d4727257c3694113a0ea5091e09fad2234478ab2be4b87723e0b28d87f146514072a584f28e2844b306504b7050a4612e4e88d127474d713924a4ec10eb6a3a23abe9271472c6174aa94f2224ec65a821ad3d)
(br 160
(k 3 3 0x12709d25d2d)
(br 90
(k 8 23 0x9383e86913b32ca49462640de4d52710a508689560aa09e1f52731e2da1646f2d20faab894aaa51c2266891a4b89688d24446c2cc7f1dc284146aa8fa51c52c1fd2d09d4d4a388d25c61868922af81bcd110657c6183f9969182ac470d648c494b30aa47c3916d27e1f496a8609a4d858c8311a072bc84194210692850a925b8164418721fc25a5b88e8fe4883faae2649507f14b12549c2697d252174a294307f3441e86725c33d5507f1544884092a1b4650b69252745b5632525c4af9471272acb9013a3e881494588591561d44ec8d2f24b86514612d0ea2cca39431f4328a31dcc9)
(k 8 25 0xc324e26c3694509397b3247f25248ca381964b8a32e6254c90da9a828c4b47f3243689d1a22e44d88308349ca29231165583e8ab19225c9a8d10daaa806ca311649c3b87f0a921c5591a12320c4687d28a664b70c316e294b791f0b712e49c8d07f116558911272e449c08d831221cc5c8659a22349a991145674b498525222ca109d2da518c1a7e58c1224b8949421221a22793a1b42748d1495142953f0715b45b449d851d4274854b42dc2dd2d2544b45296524258ca296930a4948d8b296613a588a327e4a43909727e23c274b719e2e53d0ab039694a28244ab6d4589bb31e58c94aaa1274f49289f94a2cc55865a362964892d09b5541c4a30952342556d3251d)))))
(br 107
(br 98
(k 8 30 0x57428223a5097e1f5271522143a887013a43942ab94b2c24443691d2f62dc8a92509d43449c6f23e918274a119e4789393622648ca094713617e369450b6468132ab94923a91aaa11f12e91921256454928690a149c9e96b23a1f4b888f88f923142474512741cc9b12b27a9488f99e2ba3a8a903f97e4985093524a12ea18a913242a7e0a947c6701541b8992721248e9652522ae5f91111d49c9f92148c970ce47c5484b9261b4678b709726cb107b11e33c2f86f1261f43692511a2425884797e26c5b86722a47d0b09710b0e22348994924e444bf2aa1132853f23a454868aaa4a20c49c9b0ea458234b728a1fc8988fa7a12e8685f0971bc4f52735e12e3284ea2a4ac548cf28619c45a6611f14548cb796b12350c48c9522a5b91d24a42c2788715219c45972266234a3)
(br 80
(k 4 6 0x27e296a68c910e33c50d33)
(br 134
(k 8 38 0x28ca994d47c12d28cae93d22a8f8b30e64aca299253c11a4551f23a1c4ad89b2a64ccaf2c60914b45f93327a22660499a9a22c2fca695e1624b48311358452d6503728c5c51d2529382bd2d226584949452565b5411274d41151021cc2a94128e574cd82502e0ac1d84f234488b68ce3191f29631e4c87b16e14416e999655843792910e30c4cc5b9661942bc2795d0ca51c949650de2452705991a2543e87b0ee13c4383f0de4e855d5f24e2969494126a1329291f10e5f83f92920d230ab9272fc4a42cc5c48f26a5fca789922a1f41f88a88a92a1ac9495e1555715f1a428257ac221d230bf5ac27499941534498a325c1660c657aae52c2f83f0fa12e1a43f88123c2346f07f2546189310e33c4196113604948d145232dc8996b1165348507f0b126c9a88512d49d39)
(k 8 31 0xea2e416d1f10e5cc4593d26624614942c0b624a23a148c64e49a9412960dc3589124e9195e0fc9488310e24c950771942fc6f08d04d04093a234510362cc188770812bc1f8930f65f84599e21d1f09d1d40b327e1ec328870864a49c94126a50c5f94b09211a3faae49d230951dc488691264b84e92721447ca08650de59c9495b26a49c5ca668a8a314512e17e12325c599270461743a8371860fc4193d17e2ae438851265492904a1244d86789527e2e447cab88729225c9197e23e5982347f0fa5b93a14d4fcda929172c684687f0de5ac1b9b52522dcaf17316e554958b315e30c2cc9724450c4d94d22233cc29672b64f425c5ba4a4ac61a6612651a2a96847c61849d5f27e5c45194126a48c468918b327a3191d054a6625c8700dc9faf22345d53425cbf2542347111f44d151625843e9920a3274d1))))
(br 103
(br 98
(br 133
(k 4 9 0xa322213d53c5194232c4289ca3e1463a91b)
(k 8 36 0x5f82365f96e21c9d4ac44c930ca2e4428b113b2a42fd1f1411cc458a586728c2968f91a16a1cc4690d25c4ac7500ae8d9632521a47d29e1745f88b2425a86d22a2dc478b107347c4285a8852645b4a791122a58c949352424ec99a96292a08871720fa54aaa23eae8a5a7a2563789b05045050d46c3b93f23e4f52b0750f45c88512625c46c8f84b93d2ae49d0d10a2c88d2ba23eaa89391f2aa4d4b511626ca102351f0ee5a847d2526a4f4a2a8e1161ccbf2c61fc8889720c25652d1f2c65142d5555c40734345911f0d64ecb791529e4fcab927504b29451064944ac8fa96142aa8aaaba23e9e8754e45544fd41126214b78750b621a2142f9692be554469892ba1d44ad3d1728f87712e26cab13f12b13b2725a9271272ac65a9624e9985a92e2969e90d0b527e146c783497e2142ac9d27617e1c89f8f624e958558e256cb1817ea5a364d54f17221c99a4a26d1d))
(br 90
(k 8 35 0x12b2265c8a5a4e2da534418bf284858b88518670fa32cb595742cad94f14d51c4e5630c624e3f93512e4ecaa9334b457d61155226a28b085854d236939352e64b49ca3a29604d27e62cba92d0c625c51a96475270fe57c57d8d2b612ebf8afae25f451d7309fa4eb49332c614b49cd125624e4ad0b27217e3582154712e18c8eaaa0991265c8ab1464e44b8cb1a220ca7a6a08353c5789d23e2663393921649d134943445251f28a1cc2f88eafe0aa9468fa4a4d48996e2aa17e9595723e2669688d10617e34489a4e4750d13f23e42c2f9331222be8d88d11628cc90958c946c909332964fc2bd2d24e13a9a846cb942d41)
(k 7 27 0x12b28e2145887355cb1864a4e46c508af0c947452c5493327e4e4488711274540e62a696a1a5842c93f2d22ca9e8929561c4a5828d4b0e24ccc497b474549491152e51f1152569a86492e2565088e88fa4e4d44b87f21a4288e90d51428e5a44993d24e4448f9922449f87f0ce2acbe93944c44c9d91f22a4845493525a244938b927ea083e8b942c1132ad15236434d127411e4749ca5a32475)))
(br 95
(br 143
(br 141
(k 8 26 0x3e8a514d21c16a4e5491254ec5349c95d52c9092927e1fc276cb9292424e449aaa32483155192b98aa95f1722d43b8b711655d1514d19251c4353950424e868869921414345b86d28e42c4596524e9c93f2422c82d4a5196254b29730a5554b488b2da444ac83f82dd154e54d0b751c36851d0d2348582e8e224e3e93f1724849492219f5544e93f2ce53c5296b28e2de235410cb5a4525392424a52b13b0912725749f973157505150ae51c389252162a4af)
(k 8 25 0x8a8c527209c1b8691224b452d1d29e5bc2aa3149c9711252d450848a5a3242dd1d0674a423a5b9152944744752512622c8a8cb2f655a7e06712c471fc9d90d2be1963248e86721c0c562c9287f312ab8ee11a0fe1ac910ce484368338fa2262c8958e22be5a89ea3a2be2a45c87151c2a53f0915ec2a52521657858486a8e0a2629651a34a4508409726243f9212225242929690d50c306a68c50fe8592b15f2969e85aa8225635aafa2a14b4fc5593d09a2dc8a9612de59c0fd710514ac628370c521c315290f65dd1d0bda962d48a92b06e4fc489bb27257cb8a7621a45448a26091454296a68b12ba4544f47d2be4e44892d434a09922be5745c8a12d22965851d28251c5a839a1a23a2d5251320a6578a0a7224a8593b29527))
(br 159
(k 8 28 0x5b9252528e8919064b49c8929922364899f09617cb188da762920ae2dcbd93548c498a111b3245145927256cb189155c2769293512a32cbd89598abb896925069474648a791b29453d772c6a18af8928b70ae1bcb094348c559632ee28249a2a13a2d462916256578969350e20e6628af19656ca4ace23a46c5797208346c54890a6a5ac2d88e9162842e4b713b0ae2dcc59772d258cc52b6a3857c9da361ec494b72ce1645c97b12232424d4328229a5092d24293825d2d29a4d4a387d1272e462a1615e0a92bc85a5650c42ccb0d24ec6294d156338b592d4f424c5a8272499066289195f2da42c48961272535491352bc9e83391b0a915e4b93515f4f515125097254cb12b2e418aa4a4e2365b86292b28513)
(k 8 32 0x14a045abe2bd57132a394f2b258c8a8a10aea4a4349a8a115ea48106a4842134ae94f3523f8d6a222fe296a49694ec21a494b09592ce574a5abe4ed710a389aa6862b2e24a2cc5a48694a454a681396a134a7a3a13a24a498a1222648c08a5992a18cb8a510d2d4508c929a1f45c92229a0b522a9588b2c65355f22253ca191d0dc94858d49092949122a395d1563143f98129e2850d12629a444868934d45791525219d1306928e164a69592ba53c578912de5948892919f4ad390232765848a87d2fa574418c90da5ecb495715e5e49493505291d16529e59c4d2ba55cba8a18c628549149604578a3ac24546484ed1d29e9a9130914a50d0ae8a550cb948c16a4e52b1434554102854d14aaf8c515e4d49493935624ca0a7a149276488c92b6594378b90a54749a895272444aca5a22290824c5b8578ce928713161645c84aa7259cb089c98a18a509112363250b)))
(br 100
(k 1 0 0x0)
(br 160
(k 8 27 0x13d2dc51c8d8af2aa53457c1ccc0822850a9a9c95d15e1429496e2aa468930a4946a383894920c4e54309c96e694b6943296338998af4b42dd230958fe5584d916868ae8af49d1f01428d98a2ac3196e48cab95d25a4f53528a0998af2dc314ab0fa49d1f0b72345c93d11358d1514727220c09d2dc30a5ba72869270ca2728a94d28e22a4ad2d0a124419d230952044da3e4380aa4e4a124650d0d11a22ca38a30fa19c3791b13a19451cc5106478aa8a693914d55447c4891a284b72da4d53f09e98a4b44f52b28658497)
(br 98
(k 8 24 0x11f0aa93947c4784f07a25c8995642c47493852c9d4e45093528a4348996a2aa02aa3a8f83d12719cbe93d52c4784f07e1ac8591312e9588dac624e24e19c9094526a4e45086127a2149987303e25cb784f52c47a8e24a12b2aca392947c4a53d2d25142ac339270e625c8da3a18cafa7e11d47ccf86d11a1acb996f0e625c479672be55c9e9352265148596323627a9ca2213926667c8a98f21aa58338b65743583f11e23eaf84f0e62568d96321651c4b)
(br 146
(k 8 27 0x12323a26a024c4749cb92be28c918771323a89b09b2c48689392a09551c4d89a4a4b508d16a258a388596547cbe97312757c9192d0b621c3093d0de2c89394a2a425a2cc8d4544349388f2ba4f48e8631364d43888727e2a53914b12d15511a518af29a4cc8e8518a3aae4e41584c87a4ccb505946c1065a9570ab29a968afae208c3d8872d22652747c4fc4fd1d156264938de0a696a4f4a28a510e16cbf9132524443892320c85a2a296b196e1562d4ab96309e42c8995f2361fc4a84d8b22e44793a15f2bc4b4b32264344c89d27621ca191d4ac2dc8d883272434a191d2262ac97)
(br 133
(k 6 34 0x162a4a3e15f15729a57d490b24a8632521f43a8472bcb514a17c388cb11f20c4acb904aa3e4e9634b4ad95d29e21c9a89713544ca19450af4f4b088f)
(br 145
(k 7 26 0x2528686f49c548b09291525bcac8ab2aa12a2645a95f2525242e57128e9996e0ab96a869154ec4547515714b5b52b12722c9082444a95e344a389d17215e5088b0b51d4938a94b42a4cb10616e2968e88711e5f44195d2262742dd334e425a8692e04ec954551f4448d84e52d12e07f49cb39214744754f28e57c4792b2aaa1816e5a8a513234494aae2aab094328e5745089da3a23a9389389927415e8a91e25c8da7e5144e535)
(br 75
(k 5 23 0x2854b0ce296419631362cc9d96a11abf99f1464cc9097510d5342c2594b55a44e9112864e49e8ab)
(br 142
(k 7 23 0xa12524ec16a4e4868339910e257561222938a59612342d85aaaa332b984a5552922340aca11661c49e8b91294342d4a50711394b45a94d139434b68b32e65596e15629a5a85a8ab2345b55518616cb9b0e096841a2a4e4b719626ca512a4382ca5aa9a1c4b585896e4f44385a94a32c88ad21565a4868584a52bc8f0b75dd1f02569392d0b1434a29912b6a58a6aaa5bcc69650c64ecb526a50c4388f27a4cd4705592d21a8f84d17223c9d)
(k 8 29 0x5250d28653c94a965fcb193927a21c55893854d2b2aaab94d25212d143295152522143389b07f2849f91317255855a7214aa38948e601443b88d1465844c9431fc954544353924e14b1f54714b1cc226869a2146b983e9294ac4ac59129284908489431470faa69291560ab524d12729696a28e4ac29aaaa2a8d852c4d83babe1b42952b2ee095081454299211864896e4ec52d4708e1225348d0aa9221e85c89505a25a8a8b25a81694212a25852a7a57414d2dcd28b32d4ae89b0b54e48993b0bfa5212c5349492d166234671965249d87110e19655a9613928454cab276584498cb294534266a6aaab789da3625253458496a8e4e527434234a92bc19c156234b7276534a191b0ce8686f0ca25a4191e13b4545cc8d2725dca38870e22a45295d27a3447547ca285252b2b65d4ab91127e53c9e8872722ad35)))))))))))))))))))
(br 138
(br 110
(k 1 0 0x0)
(br 112
(k 1 0 0x0)
(br 118
(br 137
(br 130
(br 116
(k 6 23 0x2865ccab857a8e57c838578ce1ac388cf1352dc4c49b2a225c938409271dc9592302d95e9484d90a24e418b313f13a49c3b92915255d2d)
(k 8 35 0x4a4a08a18704c29592e4b8a8e264cb95316e5d4ae9871710bf16aa0a7e1dc959230c34a5610b7286388b7ad60b913e59ca99a93124acbc963252988ad604bd894a4e04f9552c642cd694517e5c95e2044c9791614a45289d0e21772fd270b211254844ae25cc2ac4e88d23c554938bf1124d84a4af2b495aae18d1365795d0ad5044782d0b25cc9f89d23e6644a54526a998599330ab2bcbc8aaa4e5e8458c097a8383895503aa622fc549792564492e1614a48505e5412e52d0989792daab92d26a5855113f25a57442a9a17e05f94a244448ab2bc2cb1e5341223ba824d42951f065214245230af16c0862953110a48c9aac623e3c88f9234fc47c504b093f50c9a95a0f2a88a99292662a4971471452e4a0b0223e215731634b441850c910b258ca38992f40ea3b84f90a5ec9a92331e2529697307947c5eaf212e4fc969334acd1))
(br 145
(k 6 26 0x5544945785c9d227e514c392928233d21286a48a0b1e2425bd0d0971dc1212c68689d11a5c4558b92a64fcaa86928a38d49121224bf92f28224468a4e11e2929f96f216b98af90b4b43a457a3e141434bd)
(br 150
(k 6 22 0x6915e49c8f88b3a4419430e94fc9797117e23c5c8a49a249415358c5f92b13654492a6285898a6611a2fc4fd0710634455a822ae5c46796f2b21a29391f2ce54c9992f29a4ad1b14d55449c998af2362e529)
(k 8 34 0x10d1a22dc588b91124fc3d97e02fcaf4348588157c2bc5706e33c439362a42d89d0bf22c3488f2e6a382165f92e59c6185f85f8a51cc459671365785a85721c6788f2b403096a868970b56acbd95311a33c97925252a093e08697e338fe1472bc751332625849125629215a5fa0e0635472fc4d8b11d24c45b93f2a65797725641c97aaa149132534b78b71c6998892b254c9a92f2561124b80e6ab8ab8ad2bd0d15725cac827d475cc9a95b02bd5f4345692912e5656f09754c25d2f1551fc2b48709f2dc3a92b2fc26d772f641c770ad0aa8ee5c8e946c4bc5544395931a2dd3327e51c7493147c2fc8f90626626c8597a09b1312bcc38b526a15e4c45eac6344aa883042a368388d95a4845e45aa7e33d412de4ac5f95615517e58c524850ab2f4344911865fd4114147c2fcaf28e43527))))
(br 147
(br 130
(br 116
(k 6 17 0x1649a94b27e172a68abafa159112658a315a1dd4515d50c5758115223e4085c89b15a5785795715a948ac9314b44284daa20ee4b507)
(br 104
(k 8 25 0x15c379792ca9883f9452661165293e14a4b8711362141ad5118620c2e4329a92565449989b28e264791455c42a65f89b13230c419512a42bc529221725185e5310fe28cb295d28a51c9a9122460e6a28a326251d2102422191150c398771d4318831432ee9183a8cb544544a32ca5585f8b911630c9f88928e50c378ab1061e54112112b514ba9812ca50450c8b28e28ec281e5795c45e45f0bca829a83a85aca0883136888ae54c998911465c55506913647c5793327e24567057b0612c6598126aa895a1861a4568af12217930ac48c30d24cccc899224a397a14612eab8bf1120d4548c30aa90e2fe50c9f11120c4c4528a315250456ae2a585c8691bc10c2b46f0e2264578ab1125e8a186f1ac4dd3515526c1aca190a0852aaa1a8e4b529)
(br 92
(k 8 30 0x98804ea52ce9630ce564b288d3526594128a0464888a1bd4323e30a4c4811364accc8a91294d416331e5544c9373aa59437979614a084d8bf2a64ac81008aa39164dc751dd3117f286b3851c9aaa6515592fa28e9484eaba2a55704f8c31464a4cb41c2566d4cc8871369889113a194be975286594529551022a4590d6945296664a397f1962aab3a8256cc083126a5b4959072b432c4fa9a1796152d04fa6e6bc5a86327e19c5f8535632a6408c31462accd85fafe2ee4dc1d1630b44e82348126c2f2555435744dcbfa9635230ca18ad47c2baa18620ea2c8b1b32155146569071122aab19852a447c1fcb784da3eaa822a622629f8a6a5a1ac1ad370a93322c8a197e958575432964b4a697916a1fc5196348d11)
(k 8 26 0xab88fab222212e4889f224bf9992522aeaa8990bd51c9b2861d427c52c1e49f224295290e625213644a8e2645649495e296565550b530ccb13707328a1b8811562b65b4b18852a2604659650b2146889675e45b53316a2442ac518aa8e62bc5a963266ac8949124d44d4a1959484122aa9431125fca39352de54c22d212d68f8bc8a90972f449048a224e95a252574cc8cb2da1645652113223e55c488c32246515717a5f45f88525a09d1571cd3118628e438aba3e65832d3128e19638ade13a4c8989021474c5990a18bd64cbf95709230c5299912e1d4b59873aa5f4d489d5142246514317a25c408992ba4b49f89b4449b898aaa2a52b0b6af26a4998491126242ad2114a5654d))))
(br 131
(k 8 24 0x60c74a963a23a4504504711d2344b6af263c2289d54c5051b21a2a692874afa56c222c98a08b524a16a3890d1d23442d4bf111252bdaa621d55048a6a5bcb295925256c60d415fc282344a592f16243474aaa2fc274692fa22442a862221112aea98a327e594b59432de988972a215656851a4a26a68848b0e2952b04496a0b554d412fa46c3e8d11d2434ac97b58c5042d5532fe2229793517f1563b9292e42442968896a33c039a22b88cf27ea98a52d666c8d956306505290875542d48b18318c2ad43037aae2e4bf1314d4a2a6e2aa5c49a94130c296988d115646c58c3e8bd0e25d4548832aaa19511572fc46c688c32862e5412922a29a855a523a52d)
(k 8 29 0x1450ab12b07e1dca32665149b957186266578fa5245dcbd8ab1ac58d670d115a1a45187726ea184a4d10b226c4195925e444910338ad15e1d4bf1362964dc578ad2acb397214958c2aeb195a2fc3d92f2861dd410239a22b51f1115fc1862bc518972b45f8429361364197d0914b43592f2d42fc5592d236918e911227ca39312aa13616a2e4999972ca47ccc8948ca73465d7f09493e594bf15a156a48beac617e7185faaaa585f8bd10a2d49897d1bc262a38e322e5342fd2914b50c8d9062622e49786f106214c091f2a6296a48ad19e45c8d12f2aa2965f94509f4c452c8325c5e41a4b9352624a49176444842fd2928e2d4c08a3a3e2f58715507325ca68af1315e44196511a2d4b18082ab8bf4c4d899f15a9a945186485371290418d4aba5b45a8d53269095309b5554912215ac785197226abc85fb56132978a4aca2dec085597a2aab3850d21302594bc945136a8844ae215a7191b48d0d)))
(br 152
(br 130
(br 116
(k 6 20 0x4fca2aae2fcaa88b0ee4e4a896707f51ca59431472ae2a6c28814cc5988f90e13326d2d17158c4fc998cb1365645f94b2864d45995e16622507)
(br 104
(k 7 21 0x998618a19165c85b0de58cd488927e26c5588b9332161720ea27c45c892825c58911f1dc651472fcaf2ca20c5052d0af4441225797a0890f2184348650ea27c41b1232c888af25c10e2aca52be6643b89b0b625c224831226a42e87928c2945c8c323e50c2e4a315ebc8b095709732c3294127e30c3b9371162bd29)
(br 92
(k 7 24 0x12b5bca9aae584b18a395e2664694128a15e9b8584af42c2753908f41c2525184595e514489552722ae99a961468887f0624b48f885845a3e9f8a594a17e2c29691113f2de8f8438ee18528c8b12b50c5846309ca16614aa97b2c69b826caf59c146b1a2e30a5accca6604f8ea958b555c4e4889412fe51cdc9991632343b89b41c948ab92d2948101dc8f946ab96322e1472bc37a162169f8aba0e52d35)
(k 8 25 0x14b09594a4a5572161228f93f1062048393508f08f2a22dc1a88128cbd06523e4cc9496625255c968830f2c288f91613a10625cb299608ac084eb3a20441c95aae2ae9b86508117a294999714b455d1f0a32723c8489562661dd2926c15e5e8598ea2968f8a3a661dc5589d22215e25c3b93722215ea996326615e28d4311f26eab8444755b44d50b2442cc618b20752bccb02bd97584a18adaae4f8a58bd1961fd070b312e41848a521861dc8b94728a4cc418b712e2ac4c8b529695857815d372d4ab86f0aa1743c8cb1172ac4688112127c418998cb4ac20d071572568884ba520ce2348f91116e4e84848d1942dc8b04ea3e2bc4888f12e4a4a326c8904089b1c4bf))))
(br 170
(k 6 22 0x9b13f12d52d5914923c6894533246c52d3925e4a4a08a591b4dc1e4a092f2d45049b88ba562c45a94b29425ea597e3a5071864cc578b9)
(br 153
(k 7 28 0x52cb385c8a5a920bf51d434b50b10b16a4b825d2d32c4e4bd1434fc4b5170ee1728d8b59b90b8ad65a9432b65f4ae9650524a9a72b58a491e574a586a53951c9f94314a1f459cb942c26d2508946c46d9709128e3b84cac234416f2bd0b16e58c4f8772fc624a4a5a9b8968b74ac17a2dca49472d426d2d1595843b8d10cb2fc67a8255c9491f)
(br 131
(br 97
(k 4 8 0x8d0b90fa224a99290ee2f4a3)
(k 8 29 0x15621c8592f2be50ca489f051996234ac95716e1a4b18e90ab2cc22c2ac95887045a224f9472d46a85a92215422c8d0fa13ea089d2e455cb896313e22d1b52c2d48314b0cb2d44ad1b13e5288f04791b244af96319e2dc598672f40264b528cb92822454b11e3b85285a97a564888a8a561a49c8e911e1dcbe94925c42c04d1a50b13e6744e87d14a32c9594714755c6789c97a18d4b22e4d8ab84e49b2d42dc8591b05f444679224a4244889352525253f17229654c3b8cf17220cab08322c2e54328e9b832c689832a62cccba962d4528889414fc1f97e0a31025045289d35a5646793716e57450cab12b2c669c6a93727c42d1b2e4358558fa20c58c9711b27e1224b96123c50ca385594952cb30598571963eae2161177524b917a25d3909f0c18fe51d3f12e0fc418b32fc52d25042c9716e4445a9470b29584ea963544c9370a322c5589f0a32e49b0ab09729451c959724e4d113f3a52d))
(k 8 24 0x65d0d11628cdd848b52504b781125789f4343b8cb2728d8c314a0b1a6e6a4a895d2b25c5573025942d54129227cb78af26c13621c6194315e5a94114a594c088f252b08d108ba1a22cbf27e4ac9680972ba264a326c27d8517a16465a5a1368685e8a9a724497f149122a384f9720894fc5b897132136236c2a96282d4917111296b884f8e21471365248b943224bd137236658a3a5a14b26d392d445c0af58c6316654d472f650416ca98b352c4b88313e5f86582c95e68813f4e4a18e230c5a8d528e44445cb91a296a568591f)))))
(br 162
(br 97
(k 8 24 0x52ca091f25e51c28652c9f92f256b08a5a3e54447c47c85a861449792b1529095528e5685691f4ccc289c92125647c5b94725e2be999811855c42b5510ad20ab087f2aab689f89596a8381dcb917a2bd291232962aa28c48d4b112484c895a4bcc290b44423e11f5bd390b7224b517a41d0d09b84e53724665c3f9112d50b0ee16aaa895aae256c38b70b547c839295244448390d17a11648d492a62349590622221aa18fa13725248c889912f248448d630a34ad0509114348caf1294cca39392924bcd108d28e4cc948bd23e4fd25)
(br 87
(br 116
(k 5 18 0x2c222cb291f2f25dcac8b3a865243e882a6a55c5b97d2a24849491b)
(br 130
(k 6 22 0x22258c479212ce2dcb59730b92cd370a954447d3514655c9f835a16564a9855d61063554ae8bd2da2fe6886b1a947c2b4b091f21655c2b57f1565f45ba4226aac888a7e5442ae9aac6a18aaa8222e99929)
(k 8 29 0x5245dd432f25ccab8b71494dc2865aad632ac082c48d23d3908b2442b4c5a8e11b57ca38a4a6e55c9f9832c652d61139564a887d0ad17e4d4c687d2c21635252316e5c4a39254842f29ba8285842c91a9246c3387716e2929b9850fa23c2729a941372246d39830ce1dc5b9175e4bf9472e4b38929495548f89c89c84d9532928f9172d44e54b2a223e90859a4616a718b989123c3e84e4a5955246544b551c0874e48b96a534b904dd3919c8b9432ae2e4bf16723653450447c859172a6535392d49188bb2622e48d2515522eb08a0aa216a45cb90a596a484528bd2a65554902c87922e2b86111610cab8b92fcad434554d1051a3654cc184b2b626c45ca9a3e21a9094717e1229188ba4a5bc6887527e55891a5208d5b44dd492a658c478910ee2dc4b97f2ae6145c93f2362ac949412ce45c8f8d114955511)))
(br 82
(k 8 31 0x8312233ca689f28e58c3f8a348c8b92f23621a4ac97925544568918792920f29799125645d7913755c434bf1372d44bd210ad12132ca095726e51d0b11b2164ad6505fa4aac85595326e56c8594716a4bc9594341c2929295221a42cac97a27e4ac4d91728628ca591b26648d2904ad4312e9490727e4dc54859322564b094141432c8695722e4bc32cbf1570ea5a86588d59450494a0e282859720e6354a192f1332d4a991b24a172919491554fc958a947c4ac22c4bc9732c5195f099a0a8f843a7e21452c4ba0e48441d490ad46ce9)
(k 8 33 0x58ca0837e9c92329250d1f1aa54cb592f2ee51cb18b1a2e584ac9511493a4b292b14b42cb50694fc5b8af8b711223c4694316626c4f87f1a25e4aa94b4144ccbf2522de51cc5967166272a195114b3a4a091f2921f42347493712228e4dca685fa2e1ac27c4d4cc234390aa1fc3e87493a5450d0731468593f32c0ee50c4d49fa3e828b325e13e8696314b52432d0b08b25e2cc8b92b23458d3708b2fd5709f88f97f33291917414c88b530a52497891a164a5111570e948c4d96f2c64ac2ca749412c6345051574a4b384696e21a8b93713f2464e44d985252525112ac41432c27c438b7157414a327e544282a5afe4a5351434ac52c8d13f2fc9b895ac63a48885fa5e8380ab2b4678b3435411461d45489f2c2564688b722e0cb33d0709f42c958e92524451b))))
(br 75
(k 1 0 0x0)
(br 134
(k 5 12 0x28210b2bea08a3a965a9250bd4bc4186f2aa2929b907)
(br 146
(k 3 4 0x1390a091a91907)
(br 116
(k 5 19 0x13e8f8cb2ca8289b1565f44157315757c5484895e5545f9170fa5249791b)
(br 104
(k 4 9 0x9596f26e2e420d0728e4bc9c949)
(br 62
(k 6 19 0x17e1c6968a9153524aa9170ab16e8f89695e08d4b51b1554cd5908891f2364cca4ab242d6d28e5c92924248c9b883)
(k 8 24 0x23eab9632364bc3b8b72561552368f9352c29685a90b16e4fd850f22865f8959552164b45b88597ea4895aa20bf4ad1115f27c8b846c51a5a4d50713f12f25646c9a859166a589f26641d6d28e09f953146b0a0e504998af2222d48f9552962daa1a7223e55c2bd393625eca394d3aa554cc9c10624b45482c9394fc23e5495720e888a1a6629ab695d4144fc4d52b2662a4aa9ad1aa5249692f22e2bc8da520fe20a1725aa160d2458af05c5614149994925a4ac9c94747c6151125e20a4fd0713f0ad12b0354b4b91c6a189b12125a478a3a46246524718d64dc5988292d4cc2165695eb18a390705a93f28e505494b49188f12b2462bc83a0a4a42358512d14a41c791074dc8891f19455c4149c8cb42c8391128e4dc42d2f1492569188291111a4d4a393947d6d0ab97212b41446a225b4a99231334dc5b95128251c5792915941c9694925eaa85690510541c2c92d20cc3)))))))))))
(br 94
(k 1 0 0x0)
(br 113
(br 107
(br 81
(k 8 35 0x13313f27a969192aa5cc418928278d20349524fc938812b41d48d06e1146a89113a2be4a87b0fe1164d88e84346a83e17c9387f102af8ee24a1981dc8b11cc909d1aa2a41b93f1d22544683248e93b16ea58b641892933444266648b310626c4a8b918a57422a6e0b620c348e91722546109c8438a51c43088d1d24342392b3245c92619e24c3f8691f45745ad4b2bc2768696d27e5449a87b12616ca48a69064b4aa9371661043a8a91252b416c952563a43f0999160be2541485d23422c7109520cb08649d24345053b1723157308b08d1164ac5c8fa3143153f0e22a44887514113b49c9692b26a4fca5052afe6744887331a4345fcd525a0fc9b8b94cd1947c478868a691d2764cc548af95a544c90751f4498568e629a5789696b14a4cc388b94640d23291d2829b895a6a2da9ca5e0fa4b8d1)
(br 145
(br 147
(k 7 21 0x1865942344b96508306725c378b30af95e46857a52bf8b2a42b083f8b91663d820c7f11a5b83e97e10d574a09370868ee9488518a266a489b8ea30d5717f16755c2355b13620ca093727a1bd3b07f3a45745f8850ce2b44d83f8dea18869672b24d4c995b2ea2545c949286286a0a5a2ae4cc96883286688a48a48ad584689414fc4cc315432be88856caf94b5742bd33091464889212863452f)
(br 155
(k 7 31 0xcea6655cae8d52bc628b915a13327e57cc384f15a2144888d0565dcd595e3e8651331ac2bcbf1253242b82a4578d155c731571ec4fc8323e14c3789990e15e5144e88523e4ec3d91d2cc10a528ad172444c30732dca192f)
(br 104
(k 6 21 0x1360771494d425a95aa2ab89b28a2443a91915f0c60ec6187b05607c4d843296a194a15e8892e2dc438b91661bc8f92f)
(br 179
(k 6 17 0x2ae26a9e9432f6544282df98f25c2be5cd3d23a5b4a19134fc4ccc913d1bc15e6353f4644fc831572fc55d4b33e1131d4a083eb06444629a70af4bc9d88713357c50d4b2f62828686f16d4655d)
(br 87
(k 8 26 0x3984cc4d92a0fa00755723c2d4343b93510a26c4fc571772445683f8563187506321a2991a0318fa434a8949282468510d6164428b905b2444d9aa09992a1c4c387f136af8911bc11a001a4a5042991a4f456892a66164aa91e214858790ea1ac488c65283f02d80b91fda32b6ae8ad312ab87710a15a8f8baa6a2cc4946f234a88aba821ac4da761025b852a5214a24a2955f25e2144d9210de2e44890d46428a3e89989681f48f2342c90b21a2d88586e92899a6a5444d54104945b55c5153d0ce2149a82b0d5a66bf94b05b1cc4d86b4fc4892115a1bc97)
(br 55
(k 4 12 0x9716e5b4a193b242514619191062fc2347f)
(br 151
(k 3 3 0x19216e2cc8d)
(br 95
(k 5 19 0xab8a593f0a69294a13a5b88fa822e4598910a94443389a514909790431dc152929212261f8ad)
(br 75
(k 8 30 0x52a5a152027a76528872822d8fa4683f81220c16d4905226c1f46907e11a4289d06e2ae618a092503183f0851fd25232314948952822ee164504c523a434a88478fa2bea184f2924653b10e0b60dc6b07d12523c7b0d2528430e62ae4b4869192921cd3303eb465042da0fc94a4a584a192b2921fc3a82da5a4783eb424cc9c85293a1a49f84f08624a41a9627e618999191d2314399363084e9431224853d018d250fa1642a91303e0dc3f8950ea30c16c3323c18c8687e0b63584f1061ec748ee0a1a4aaf84692d06e4aca092a3a43e89d2cc5542a5254444fcad)
(k 7 22 0x2769295d0b70288b32b6434a293b2341b8c51fc488a515a2fe2349b4cc5742153f1722cc48a3213a13a3f83f16607e528c915a2980a92548ca7e4443b9570b216c3388711f2ccc916e4343e8ad1724a4c309507507d0c34f48e92a2964d871294294910a923e4e8328b205b494630c323c3088d20c27447943292144948c905726c4888d09d2dc4f))))))))))
(br 133
(k 8 29 0x525375049c8c50af4349e8634af58c49c86a5a12eb592b28610d2449c9430d204991a48ad62149e94952c25ca4a4a25a09757d252220fc578fe25a10d24a5f95e33cbd87f16e20c959670e625c5b13718a4349592d2c65ec4895f46449c8c92b286908445270fe1c449d0d2265cc8c88f12e4ac9c9772865bcb396b0914dcc90a512a464a18b911e2b4c308d2962bc19e5049511650c2bd1108d1fc4286909521c4987b09e5741c43e9aa5bc8682542dabe5bc2793d10a2744599223c97086852c8f0fe0a4c897d07a434b0abe11e6492e27a3289691a0c6428871265dc3c92f29433c8304b99252c4995b2fe22c479132c24dcc305b0a62be50c339290c6458811871ecbb88709724c9785796630cad18a15e5c89296eab8d1)
(br 75
(k 7 33 0x11657a4e5cc46822caf2723a4310ca14a9a90d106314aa89d1572fe9f8aba761dc2948f1274951308d25649d2d0ad50c3f8338c526649c1f88f286494a900613152511a20d5727e4e49b82c9264749a9731452bc90a2606c1b81acaf2a44589108b27633cb79272f25685698f27657ca49a70ee5948683ba4aae94325a5f8b5a9626c24e9f98615e49c9fa321bc888b3)
(br 137
(k 8 27 0x5290d26a52457c5849f8432ee4e49097b55d4107f164328710ab93f276af92113d5ed2515f0952bc4891d2e43125747f2be6289285c9164e85487708b2bccd8270ce282979a70f624d270af09314d28257a7e5cc4892f46424a5f99e24e618528673241222aa16c3d93f55c2197726a2aa4ed2104f0ce16c648a50f615c6783f2768f97e21c1ecc32b41528f91907f1223c8c32dc24c24caf1064ec978b19492765349f9572f6ae8c319221c49cb74dc4dd6b0a53442764a4aea324e44891d29a4345689d12a1944395723e33d33)
(br 162
(k 2 2 0x4ccc9)
(br 100
(k 7 30 0x93812a9981746192a598e90674342986111a3f84f09555c03f2948e94d05619c299430b6144ab87511a3f8ee1ec21461916157294831572765f85295724a5048e93b11a2fc20c3f0a511430a7e26617e26c1d51114a1248b2b430d210b31362fc45922026ca511a22d2510e1d4748ca164a49571221bc3b89517e10e5693a8f85499e12a22c3785b07f30c869371222cc979260a530c1bd334ac47873)
(br 97
(k 2 3 0xfe6a933)
(br 104
(k 1 1 0x12d)
(br 95
(k 8 30 0x26a0af14b1bc2d87b08e569390fe4348c8579aa4fc9a84954b2f62dea093f4ec0ea498312724d4cf8610aa354468910fe21c3ba863145b86b4a08775742a99707e2043588310e10e1162442ea821549a95a2cc9d93a14b14b2b452d270ae4086104d0aa1f43a93a0fc16caf16e2cc1d4950d64ec1e4872a41d4439431225280de24cad1062541f8b90ee1224e88716ea58b315e15eaa9372f2296b785b09d12621c7f06e127116c198f4fcc091d2ee39a3e58cad92b)
(k 8 23 0x4346283553329a16c3f96e21c2bc912da15e458b947c13620c2d8931221064587547c9793f29492848899a1a50c3f8a912a1843287b0ea21c958b713a1575048e9732564cc43925045a66294358772d62662b4529364fc3d88324e4ac1ac7f0b721c8cab212514a5ac8d23a21c95ada15d22c9299d23a1e43f92b24d1f4b423e11f26a56caf4cc8d10649415e46a8211a9b88faf621c10d4643d88310e8f85b1aa5b86aa4227412d2bc938870c646847242594b92c637826624a554752c64749387d0f211c2e90d4b4a0847caf4ec43857a6e18c8d2425988f)))))))))))
(br 103
(br 137
(k 8 24 0x729998d106214d28a085044ad672fe5a91925c0d84bd674cc2ac531360dcaf825cab23d3f11918b2325a8ee1412aa57cb532e1dc3c89d11e2e454a361554644289798a2b8bb8aa95a19c0b48689d2de264a987d0862b58713f57cb18ab1725f84b89b15a46c478bf156244299920e60b255414c7d0531dcb50b52742d4bf27212a548830aa96a558bf93b0c3a7e6593315f5ac97ace2ba2d45c93d292292aa89b09707d554af0912f668854a6616a1a88d8a6484ad07d07213a0ad5ec7d2d618c4093925c5489b2424ac4c8b90d22ac41945315370b50954dc398ab11a2e44fd4910d5045f96e0af15a2fcb509c91d2d49315226c478831563251f08ea6613c0d224c429632ce32c8eaf6514468af11e2d9210ad3444889924a20c14cc90ce1fc8709b8d212a489672be67c8f9450b52bc2d4bf0c94842147f2fa0af2d4ce8a92822fc5593313620cae93d18a325190c943527)
(br 143
(k 8 37 0x1190910af2d46297b0378912bd371371ac4e8489264ad3b1334b42387b06e16a024d61236164928952d49995a3a49e8499a2434358a91322443882d495464af0469225587b049a564644a97b26646c57972315270b51dc2e48b11e25624412a5a94124216c3b8732aa5796e15e1e48727216a2dc749612224944acb90e64dcb993b2d64e4aa88f0b622c830244ad49c2d893a764e4bf0306a59495349985ca865ccbb9550579462766587b0ea5fd371614d452c770952dc52d2f27215a3444a939244b50a314b2da5242d4629724dd272ee55449d3b15e5589390e08b574bf47416a958578872b45592510615e3a4868550e20dc9582a9a23142acb909595a5fa4e5ccbf9392aaab809321d4117e2a52712a2aa9990d08a184b59250b62ac5a9922822b24697124a4849c849d41266648d113215e2a48b0e9292344aaa3a266868aa98a2ac9b)
(br 142
(k 7 28 0x2440472d43452d2fa9381391a16a568570ee2724ed7707f2dd430c51cc28d2b15e0b708d2b4b50ee544629292561fd5511e15a0914dd431376744e8c511e62c958388b8a6e254398c52fa9392e04bac22e496a6e524c68af12223cc590e3a51b0aa96125629abb9592763a51b11e26c9a94b24e9985b4b54bc418999922acb393d)
(br 155
(k 8 36 0x12e244a0a4e52c9295a5251b11a02bd270e618325c9309216c2394346c234a30a6024ca349c2d8631224b90e569215e4494c927a2644587728a08b0b528a8d87527abc8b70f23242dd432542364aa322ac2b45a97e04b42bc1bc3a9412b47d12a939450ee194a1af24651b10e4f4559a208716abc90611b1f45f8711563242362fd5712a928471064f49093a12b46d2f01911bc518fa9d91a5243192b0b23445baaa15e2aa1c4911552b45b8470b22c6235271064848c8ab2e49c84b8b731a5fc28d2b59c09592e9390e5ecbf98d2e22aca28cb0d22d43988b2aa4e4c51451924d933)
(k 8 34 0x16e11946c4ea8a4ec5fc8b12627e5f817e2e45688d2fa9598733a3151b0f23a48694327a04989117e2b4548470ea2357932a61c74a365743988b0bc95e5c52521a4f40de5787f0af28c45a1696811a1e486a562e4af464998a18b908e1cc3391115e5849e9255052711e09696e9388f15eb3842c99a4e4d81264689b49c9d90d2aa46483026d0b09a2144991b17e2d454a4e648ab11b04acaf254244ad49c4189b27a3a4aa88ca1a2565f82f24b43c99f0920dcbd8a30f61c49e8ab2b48697d2be264a091919250c5f88349c4713b5fc4784f50b59c6289d1574cc9705ca3650c928831922dc5592b0bf514770ad0a33247497d0f22346288521a54ca595f2c24f42fd2b15e264325191196bc4189695742c505671a24cc87)))))
(br 100
(k 6 22 0x1191342e28691f2261944792f19616c558570ee4dc56a4a5292113722c22c1412b48894522c5981f8ce354468a512e48c2947749c294cb038a4e3f88d8b6438568de1164891d)
(br 95
(br 147
(br 149
(k 7 25 0x11946ca995b2c65c4909612fa5fc319770ce2dca2937302a688684989ba26314b50af4649f8a6a7a16aa292115715eac89087e50c2d57d08723ea5af22b26043e90d2b650cbb97d26e464b28af91355ca99214948e93b22221a2d50b0af11b0b54948f94327a3a86317955c4383f1564ed2d)
(br 136
(k 4 11 0x17911d2f2ae95a354a286118a264b8925)
(br 143
(k 6 21 0x2a633e2d45784dcb52965689527a8e8d3af244cba83f99f07e58443a3615abd92113755c16ab895711d4b4439062f655d5f11d66c4fc9b89d27a44ca693b12692919056922494c08a550443499)
(k 8 24 0x4343f94d28256c9b87110d42c8989511907744c4388b0e65ec46c46c7d2ce2cca190d12a10c24c6f2442f68daba106a582d4910b2434bd9414b444c2311b25e8585051348455c6758c16a25e4997216e4a92127a8e82d4830e619ca2846d1d5743f0910b521a4b44398146c3193d14a44c50c2d53755c244ab89e33e8e9212b42d45688692d2464dc58c7707d4f48c9225dc23241ac21bc0a0a868d91958c9197215758c62a2625a8e88d8ad099296b186f0912c65d4a695b29250d5d0ce5dc8ea76268ab8292b8a161bcb38858b21544dcad0e250491123584244b92b62ae908338754f42d4af8352fa2649b8950fe51423859282086bca262268c85aa3a578579710f62dc5489d1320dc2499f12e5ec438a50fe12615e1344395a8d9130ee51525))))
(br 143
(k 8 26 0x8d9571252be4bc9a80ae469351721fd1b07ea089d0c22ac21c9908e1dc4dcb51235dc09cab8c4b4e338505374e513097b1aa592b02aa3f97b0c24e49285711e2d427a36c39770e61dc959210ce9d816abb9168e857d5726e2349189927652c21a4ec8d1512da388a52449292d2320b695f55c9d85694a67d130de494bb95323226ea5843ab2aa844d5d2aa50492a4214b4ed3902548d4ec8989307715c2b4472d41329da5627655c8c92d2724ad1b0a9aae5653f17712a4fc2d537474af06296a464aa92b2722ba8e82aa4c8ab126578a50f65c8aeb2615e19c730a596f0e219c8ca766cc969392565446351d2e631454b0e11d23664c6f2ba5545298737e08e8de6fc9c8a92bc3b8a552cc783f67c5758b0b921cbb88e80ce4696a2ac498d393270cd88a92bc5291b4fc21c4caf65046355759c236488ab10e0fc9b8b907f294a5855a3a4acb7)
(br 151
(k 8 23 0xb909e88d21a4acc39635142645747f21a1328c8a90ae4d51312b52c568ab9134ec44d1d2bc5b83b8b515e2e42ae578b914a469390b52b4515350771c41dc470572a42948986f2de4e49696e116ac856a3a137294869133147489da328d8246578ad256ab8c523250cc388316e4ecb1a4a2da5443886b1664d424537156434bb86f24a2b4a591104caae43489846a6e28a9287115265c8c94348c968b719c11349444d4126aab8b9aee4e42bc8993224a44c969192861ecb511324c3791d19622d3f13911646cc592d15a4843f95927e58d0b05286f0e23a4568951455e45c85547726e8c92b46c9f85851b26eab8670caa3a918a2a1650567)
(br 175
(k 8 29 0x4952309108d2b51b15615a598899063143d9430771ccbd88da7e4e5370a2a6e48d6709ba7613823620c4e8ad0f64fd794dd2b1375dcc3802eab8ab87e2e2a293928615e92a6e07715e9ba3607746d410ab86e2949d88d3465dd6305695e4584f45b61c4f57b25c55c4716e26e0dc3ba5a24688846c772822742f2555372444181b95a4b44951111b4ac5b8472e425c968fe1392c65792d42c123256579352861ec5b92e5842389594a1bcbb90b172ac94b)
(br 142
(k 6 18 0x13726a2c6b09872222dc969430315494dc1f88b0ea5c450cb725221c2d5131615551b00729b8b908e1fcb51168d8a196e21cbba962262dc951d22e29593d)
(br 172
(k 5 11 0x12e2ce55d232d4c793d0bb85927a4d4974644d52d2962aea08b7)
(br 69
(k 6 24 0x21c919a72bc8c86b04e49462a6e27e9a86f08e26e1554fd232b6bb81d4ad1223389b9454e44187728610e1372b4aa9192c620c9292944ca186f46c8892d15552c46d0b)
(br 177
(k 6 21 0xa08af09aa8a5fc5a9b334e16aa9857a52306958b727e5dca1a6e16e5dd2519b52c9682943ba36184575251320fc55c3b97219cc79774ec5c49a87124a5045b8de17744c2b8fe1195150b)
(k 8 25 0xb7a561132555713a484968830e6bc83092e2362aaab91916e5a82bc952822dd7109331455c5a85aa6a4b42ccaaada16a4892b2f250cbb95a0970b6c684cae21849e95315508995a10cc7961292514b884f0de8dafe30e3392313b444969775ec336aaa961720af2264f4b08fa1bc599432b4629772964655d15d15707746c918991f41f52b08a1322997709952c308b5122528578aa81ba763151b28616c909770ce92848a162264f53909713b2821fc238494cb256126ab96d2ca5358728651425d235dc12e9d89ba8a3394b03f8ce5c8c3a364b426a494aea264e44e46117251406eaa9190c22b52325a2b83f869cbb847152ab82b977514a59192bc2d92d14c2762424ac1f525286594a692913b46d8725ca581b11b48c44c8d89d2ba32c95a8a14c968b909c2828984bac24e4a187f2ca2e48d94b25a8584653b2564b4a0987216b382644689b8ce484ae8ad16a578de2dd3f)))))))))
(br 91
(br 147
(br 160
(k 5 12 0x1a225a1f448ac62e40fab89aa48c5989d28631446d11)
(br 142
(k 6 23 0x2554d09546cba85aa8616a4b88725e4443c8833445989d10a09b2d4c52fa0af2d48d06892a618559724a47493d)
(k 8 28 0x5e52d3024cc4b54913a2f28d8852864fc9e95b05f4dcb883452d2964f41f88713216aaf899a3250d1f11f1434b442877296594949712b64f49b8d11862646711f27a4a4a1937292bf8e1a5e4944b50d1592ac1fc07d244af58d130a596a12d25e868b32262e49142c2451113f12214a6887723e1065648f81acaf18625a319495347486190b4948988d10d294b51572a49084a94611f2d49908fa969983451f2ac24a8d82691f53446c2be8da9a29a8f8a325409a378a910249499963242144389591531e4438a526e2ac4695e1492d513464464519720c6134b306b3540d630c4c8690f61cc12e619065a8d515228c9e847c952344dcb3172294558c212d0ee2145192a44c558b92742d45f5193152b03ba963a4578852ce4cc9a93f07d4dc5c8c52c24f48c9430b50e92fe3549b94315e48a9244523)))
(br 143
(k 7 21 0x2264886891d2d49285989b5b42d5370b516c3452d12305a95e8e844c9b2ac2554b2ae2cc44c4a98a33844cab29444c474af0d623a5587a0c525a5594112a2588e8af2264dc3286f1362444a89d0e62646894124a5c82348711d4b43144d96a494af891132504a304b51d16aae94124a14a8989b1324182451346c0ac92d0c250495136a696a10d25a4893d1a22e4b7abe26443937096474c311b2822bc3c88d2ba2d519)
(k 8 28 0x6a92f0fe50c7489511e12a528428e628c2351b13a489590912e434423d132364cc1e95912e4952b025c570c621caf0bc58cc304346895e2944e8e927a1cca48b9244519591863b82cd372b24353904b89b8951363a48696a4f4c784aa922924689ba165789b8e626e378898fe25ea58579255645185ecab2e4524c319c11b2bcb512c2aa58c2552f246ab85a8be1bc478a913628c5c83f956418a28a29a2b288982d4af26a12e16aa6a362ac0f4a511b4bc3888311a2cc4e889a7a2e462a6e8e89a8b92aa1fcae93d246294a295909612f6049133a29aa496516325e8d90d464034497474a2ade23a244af2be15e9e8b90e64946290b1469b8ab0ab5651109b8970e25745c89b27e1434dcd11068e90d24a4645587f2be55c46d5924623d2d)))
(br 143
(br 90
(br 147
(k 8 23 0xc34ac569791a20a4a9a96ae226c5291327e12d21a694599615c5a70954cc9d9251593861dcabafe23657d370568cebb88d8792262944c93b2665dc55a6a195144bf96530e4ec3c8b308a1748684ed3721a54c9683c9810de4fc9d90d5c42a6568b90ee4d447234358d5186204558a515c54c4dd6119b4ac9d9332ee8e85345857152ccd8991564d4959131d2908468790d61cc238c315d2444ec6924a4b4408a51322ac68a820d613f5e51b1564cca089b26e57519)
(k 8 35 0x5e4ad4ecc88b921aa58b88d5524749732460eab0856a4a0ae908338fe4ac9c92d0770ae2728e96b544a08a8a2614b4ec270b6a6ebb85b5672564ec2bab21512265cca0acec989c94115a295351132461b8b39770d64b4aea3207244c1dd3b23a9983b82e56d52c4708d14d136464465592664dc4e5bf13b4d46724244d3f08994b25a2cc9584aaaa46aae1571dcb885725a4d49c92b14b2b423a3606e13b166565552e21ac928d1156226458a314a4d44ec9b2722547757c1fcc3))
(k 7 15 0x4ac2aa468b924e2de49cac8874ad192e255c55c5c95910d12721d7109ea8249d130ee17226c5492b554ab0d52329b8999572e26349285493f33e1cc4d95126a898472b429686852a269c8958aa87f23246c958a32e42ad7126e48c9ca5a30c1f44b41495a524618b91a22551d))
(br 147
(br 90
(br 142
(k 5 14 0x1a209f8ea20452a36514618674dc6749525e1fc4d95b)
(br 59
(k 6 18 0x10d46c688ab0ea4941328d8952e4236a693330e13c5585921a54c9da324bc4645585958c3389b09548c51847)
(k 8 27 0x1f44a86f2f21a42c8a52ce8d84d51b2b4998d102357904ed4b46cb32ce0fa919290721ac498d102ba364b4812b53709ba16ad88d9aa08d4dc52c60d7f25262c9d95309a4ccc39672be569632b24b4ada9a26a5041f5232c656561048a9a4d85848d95f2b4b90390de8c84890b2ce48c52899027464558471729789f99b2be25cac94d26a1e43f89b2664a4a284d8954642547d14a584e90ad2324bcb384bd6309c7484721a8981363e8ae61c4b83e92652c1a4b302d164205650574ec18cc321a57c8984d49452c4b93327e4ec42c2ce56ae217cb08592c69b856a460272b51311b4647513515f14b25a25a468a55e4ab97707d0968de2b24287937e11aaf9a32b44c88e8d82398609695a8d9352be1a21a25984f1bc4649bafe0fa2cd5712a0fa6192e26e25d0b14b61c9985350b266264928b919c2ae85aa62ac1fcafa264ed2b)))
(k 8 29 0x234b693d25e4fc94a4626668963236266898585371e455d2d08d24c09992e9b8811a25692d23aa48a31493a428d2507d14926a4a53325a254688a32c653492a1a166434c313211b30c3c89911a28c99a561411235f49292aa28a09231fc23a9183e8a3186568919a21fc7494a136266959aa0b32340ea8d8fa4bcbf8d117269c4d825062244b28471aa43491a320b32b4c597927658c4c89b2ea44427e475232e4a690b1464bc749252569085049123248cab))
(k 8 28 0xb51dccb94105550d15f2e4998a9272918d526a3444a9415141332e55959c2e44a8c6a324cc3889b1520b955d5f27211959c23997504282ab8751523448c89b2be4e52305aa322e44a8794dc2f29b89112a9e891867282868554ab0ba2543a48d21a2b858d814d4244aa96d32e61c235570aeb9a2616d2d459c9fa3258c21a2447757c4cd732ee52d3b0a2ace5dc598e926652d1d08e8711a24e44889911d2ac86a462569f8d5155464b193b1bc48d2d04ac68a6e2e43794b5e44e4b30be5fcc596325a23d0b033a26246474339725042357110b34419c6f08d1e4948a52be06e9d95a1163a455c2645c8a0a6e254528472a24747705e56d0ea4fc269c104e4d4af8b92824acb091a22c8995a0fe4dc959a23a4b50aa1c45490b12b13b554ae94137e0e46a933464474216a2ae2918aa86aa324ac569235651b))))))))
(br 106
(k 1 0 0x0)
(br 104
(k 1 0 0x0)
(br 133
(k 1 0 0x0)
(br 136
(k 1 0 0x0)
(br 160
(k 1 0 0x0)
(br 146
(k 1 0 0x0)
(br 97
(k 1 0 0x0)
(br 76
(k 1 0 0x0)
(br 116
(br 130
(br 90
(br 107
(k 8 24 0x950e21cc3095126a2c24d9190c613a4644d05f8c91fc6b13929a5b43184eae24d4890bf13a224a684d1d41a46f03d99d29a2689b0e61d4b691959417426c6593a1443a9355141341464aaca5b85f89f87b236b283fa5644c8c8751120ba5ba520e611c4a89b2b42746594a20e17313a9688523647c7f03fa4e9584ea8a0b23a84a96d53446c4703fa362753d0834641ccb711b2fc568a29364f85283588a26c65871161604348ad0692244d47529a4e44a91a0470e24f97711226a3482291a32c4909d1794d4b9)
(k 8 29 0x1271261ec4f9872be6045286b13620cbb8b7057a7e63c348b72a652d2b2ca4b4b9849d2b55c23295a66256ad94714b32c29a9393b16e5942d87f0b24d4a995f25651c55a8648c0e22be8d95e32c5188309227e1e4578bf1224f854cbf2945b89388d0d25849d14517e274b593323251c5188716e4d89393509326a51cb28955645f972172234529568f826d430b9252584b5a7e54c8c8ab236b188d8a295329a224af0ce56ca192b2464ec5753f2ee23e1d49588930e24c238cb1cc4fc579564649c92907127454d4711f2dc2ca260af4d4ae8950b22ac9700f8532ae4f4bd8211575c44ed190b9294b19392264f96f09d97b27a1cc9f0b3514b89392c62142d8a314a44cb5a7e0519063499b14a24cb985b2c627e8990e1722954b08512d44c4996525c47c9f9562fd07))
(br 153
(k 8 26 0x18947d5f12e5549d86b54c57cbb9672d658c4395512ea28ab95613f54cbf9452fc2bd4b15756c24d430b6a5a658b293b3024b49889328624e2acc394312626ca281d8b72fc5793b08e89b34e48d3f27ab38a512d54d1f0a196b47c9d92d2a63b8c08af0a525a1dcb799e6588f95311d32caa83fb2e19e9e92d0955bc33d3f15a4588f81c4651a4ad8b725aaf8958cf3262fcb39432be52c919912ca4ec9faae0af14333c98a4e4b4ad92eac8469711265149a95d29a2dcab92d2762acb7857d594ad4702557726a8f89393d33cad8cb12727aae96532e61c47c8d0194388bf2de579233228f89359c50c9705315349d471452ac514b74642bc54cb2ace65c0ed7f11a5dcaa89728e15e2e52b0d65c4b191d46c2869f89f97e4ec938cb12b574ad92d4a453539)
(k 8 23 0xb92c25148ea4e15729659cd746cbb8bda860af50c9da7e4644fd732a65945dc5b53f30e50cb394d31a236ab8bb99e2ee235271614749884ea261cc5845184995e5c849cab9724d84199b0cf5cc8991d54c55a3e29609a2b22d9512e652d3f0b92ac3b9532ae172af86915721455c9716f514498bb8b70d2594cf07f44d070d723e4b4c691d2761bc2d9130fe0fe5799615950c26d1d1274b449d5f15658cb991b09b113584af96d0b6214515274fc1745b8ab1729a8a6a961595cc8d81ecc0b369392d2969e95511f1aea888d95123a58caa94313632e4f52709b4fc6594b4ec2b28f9912a209f47d1315627a5b94b2aa474b2ae21af47cb296315646c8993d4642c226c8d0e25642363f96525a1cc9d913254498cb10a544af1571614b42e4529611062544689fb2259cb8a3e21428d5116158c28c9309b25c143115595944f51912752d0711307f4fc5187713632c8d8af19e464a5a52ae923)))
(br 142
(k 7 26 0xa588b850c9faae17ea58cf32a4e44888b8812348f8a34b49d04b9134b52915754ca28b904a52d23e524a29211665dca98419462de47c499552624e49e943346525171728387725e18a4f8bf0bf294ab052c8d574df9a330e2ac41c8b83e97e55c6592e33c9eac60e65784f807f4c4899352b6be84aa9262cc095941c9d92b2c21dca9a5a5fc57855a3e28d6b09daba8d82547d49c91933)
(br 131
(k 8 26 0xb28ab102ae91f1624a49393b2ae4fc27424e35d29156459314b449cacaaa2bab889493f2fc64851496a7e0ca2749705897f09d162518951122452904ea5a4d49e95f25e3a8a525612d4fcafa764645254b2ee146a285890a47cd70a503fa6a594269ae2ac8d052a1a4bca58b111208912a6b93a0e64889d9362de8f97710a54c498ab32425a9a8bfa528986484b49f82eafe24cb787d09f4bc524b11a4274870935f4312a493f28a4bc4e97d2422247509d29421cc94a4a588d05754c44ca4a6a13aaf8a9a3247d2703aa6a3145f9725a85189fa5212d585313162622ca94afa0fe8684eaee252458ab0b52e517)
(br 137
(k 8 26 0x2348d95d26a4345c85ca52294b50fa1452be54d2710e32c568b712e6049da323024ec648cb0ae1dc458b616a3257302ca324345c87714a1f4ab2bc5741fc4a8851195148688715a2dc4f95f17224ea489d15f4ec4ec832d42d44691b12e3e85a8c92361d44e97b1265ad7309596130a5cc5688d2d43e864a5e5c4ac86155cd709d24e2b4468c929a21a9796f27622d23032446891a6a2dcd72b651c428b12d41ae9193b1925c4a992f61c1126495e2ad3f0d70af24e5cc5695d1ae5843b87f0faaf84e93e8f84693f15e26ad892315725c35d291926342c60ea9aa4e4bc5ed432462ac8689d0d74e41a84e89654c4bc8d0d72dcbb82c52747c1aeaba760d72bd5f0b71592bc49cd715d2754d15d0ac962558ac93a9f84d89312747c4a89d10e6496a23e15a4a4af09535c16e5893a2ae868a991f46c61cab12926a2743a88124620c3b8ab0d725d2f1f52d04692f464cf)
(br 107
(br 139
(k 6 17 0xaf57c8f949312584a897b0a4992969650de1332ce5844e89b25e5fca5ac65f8584aaac68d89a89b4a428c5f91f48c418b7)
(br 90
(k 8 24 0x25e12212f2bc28d1f1894cc47c6b53447d4914b2326592d10a4685782d1ec47c510bf27c11ac488a1165c8979472423489c95119648c4f92d242be891827d5757ccd9672de2fc5792b0f63368f8b92964bd350918d22bcaa8b923252c97a520f64bd450a38830d625c4d8b91961c49a91a1a41fcc925266c4f88fa5e5283f84f4ab8fe5253511947d1b05fa7630246452d2925a514252ada56544af1065244cccb095292428949612a2464a694510652457caf28c4ec64a3e2be4b494899a32544a5ac612d25c5b89b19628d231192a247c9689546cb1)
(k 7 22 0x9792d1925544f5212524ac48c27a6498557c958ad32e12eb083255f0a5484bf09c97e9a83256d2aa22ca587952426c51d4915b52caaaf626a5852d097955324bf8bf0f252d2907f052477234448712b69185fabe4a43494b1362bc4589525a5ba660af9929984b48d47c22d512565844cd295ac08d2ce5fcaa9212c2a39773024e4a29292964ac8f93d4cc5b462d63133324c094527a4ad5d09d95e658ae9062ba12f235331bd19)))
(k 8 28 0x95854c791025c49c8510d22c4a4a665cc418972c655ca5857a5e11f294b99632ae51c2888910e28c3488fa4652cb50c21bc52c47cb522caa88d92f0c49532be8f8624a9a329a9712424e4bb86911927258891996535330af51c2c55d0b555451d2d0bf52c46ca595155c4cc2fd4d25a5f4814ec28c23e3b8bf29251ca288c89da3e5a95e25433c2ce28a57a3e55cc69552c619ea3a6628ca594a12a4b9921672324b4ad94b4bd2911b1354bc4f88b0bf2bc5b8a312347cb913314747c5594b12eb5917))))))
(k 1 0 0x0)))))))))))))))
(br 130
(br 106
(k 1 0 0x0)
(br 133
(br 148
(k 1 0 0x0)
(br 144
(br 141
(k 1 0 0x0)
(br 94
(k 1 0 0x0)
(br 112
(k 8 28 0x11609ca969294d0d750d5726225a55d3f0a097955d1f11f2cc50ccb1071aea7824d3f20e5f88f93aa98b2a2e296262465650d72725791f29a22e658a9aaeb784e95720e26c928c528c54d3313114b35d270d729a6344891d13258c95941372324ac849a722142da47d4b4645953f1075cc28d4325a55d450269392f248c2d8ad0e66787518632c5989914329e5dcb692d24a2724994d08e54c9580f2429264943a88f0ca6b88ba7e29e9183991747c4e4b32bc2b50714323e15e8b97e0cf22ca510727426cc509d28c52c8e92528633cb991f17e2a4a696f15e4b4b193e1631462946188320e47c5eca593e56824d6514a5ac6597e29a3f86593a29a2e84f98a13e8ea4e19749d332e42bc5988f12727c2965149331e4c491a0e29a5149188f2a6294a79412fcb98938a0aae18cba90710626c618bf18a25cc7931131494919ae24e2156b0af50c25c25caf33c19258cab8ad49c51893a6650ccb14b4b50d)
(k 8 34 0x4c9792bd0d18a21ab08214ad204419252560cb28a19686a8e4cc9f89710d1964192b4c411f4c54515a2948692225a0c64c4b58a519616441a1a31468ad20af4fc9692b56426c659bb17e21ab79772b64ac0ea57a9e0f2b98690e21969984daae24a428b094d2b49f8c52b29c8a90918cb4c49589f14a22e4e4448ad10a2cc868cb13127231650c672bcb695b25615e8f9735bc5cd9f08b94723e51b26272998b090d65c5b4b9aae15e5b85189f94529497152478968592d247c1469894a264a78cb2ba2145493915a55c9993a1334e4b597f2d2294ad8a109b494a194b1a25842950d10a28e658285312729f9732ae2a57d0871871392bcad29e4c43889888927455d250b31425b84949d5a45484f92b3445147f08f4cc47c9c8b7434c33b4a98d723a2e4938c9))))
(k 1 0 0x0)))
(br 148
(br 141
(k 8 33 0x1190af1ae2546f1271271bc1bcd715d1190ee379ba1d413e9393a24e488a50a32e51f1ad09749d130dea3e0dea88d73324e4899124d424e27c891192b42947f1132542ac24d5d4d41fc9d0d74f435c6b0d70ee6783889128a5c86b8c64586b83893a1fc8315d07a1743588314a15e35c6d0832b428c9d22625c4a8ab07f12a4f414d1323217c568bf27c5c85f9132ae25c23e9393e4996a0b50b6504c39262326b8bf12e4d449d3f28e4b44e9552265985288909f282498a097e2826793d23a2749c93f2ae95816a8993e5acb193f0832263995529e52c9c86b17e46424e4fa76116498a32562cca38773142ae898194a516a13e35c7311628d1f11f4f424e4fada4ac418ab16614a1aeb697e1134b49723a689d217e4d53313230caf8a9286494838b7)
(k 8 29 0x2da30e9196b0a797f5b4a093f0559372d6504ada3e13a378a895729e1fc4e8ab21461a8613ea5a4e25a5656105791f2d643937050cc352d5928225d8d0939572d624ea08b31068f849d432d6a793f26ea393903f88fa8a518970a16149c9114ac50c2ae5ad7f26e6f49195d31a5656d2e64b45993925699830cad2965fc49d432ae2dc999472729d8b48b6a9e4e427c48ab615749d112e647c15127c568a8986939951712942954b0af6349ca865849d94143419e2964f91f037891afe52c9f50c5b54115d5e49da4e4e4b0989256629da58c6b91d2aa2e4648dd))
(br 158
(k 8 33 0x26e13e4fd271666b9471162ac499330c64e8712564649a8af0b98bd27e5dd6d16f2249a86b28e21c9388309f17c2fe324569ae21ca785b0ee2f4998710de2bca30af24c5584f89329427cd102d95e21c0aca09ae4cc276b68e24d46897e15711628cb99472ca5dcb59332822ada127e2a26ba6e16a1ae4693a040b369390d2662b29a9728f83f8bf23a1bc6888b0be4649a8913465b45792e26e2bc4dc2f85310e3243289d09f232508af18b0d6378398a30ec14c4b97e0be3f9ae11653cb91331425b44289717a51d3516915e4d47113747426e518730fe2145e80ec649ae5789312e4b42b46b09708c35c5309748c4dc7149c1a29392d2725dca287f4accf02e48b47c3f94719e52c9c85fa3a4fc9685751f16a4fc2385329e1fc9586b2969385f9562ccc53a48b90716e44c61911)
(br 73
(br 163
(k 6 36 0x6785a97e8f82d4af17e33cc79630d62445289d57ca58830ee31433d331414dc599d224e3749724a22c4c811a74b5a32c418b917e688c927e23c90a3666ca991d13e45c838d7)
(br 131
(k 7 33 0x5c83995a16d15a2a44493e4dc5585692e2cd3f0b5a3e50d270ba2728e827c65a6e2b65594630c4d89f9ae5f449c9baba0972b44892b1322945c94b27e28c1fd1f2a635c6189b2faab86287112e4e88f15309d45ccf15119e19ea0893a56634aa93128a26c42a1a374e11922f46891b484b192d)
(br 141
(k 7 28 0x1334dc8989f2a22bc9385c85297e16c438439272bc44cab04337449c7b052b0e49d9314602395e44c5184f0b6af8d132e1fc9985715621c5f06349f2769a83b8bf4b4294a32324cc558874dd1f15f0508be1841ac8b4dc3f8a095e52c09149d1f28a544b99872962748e9571bc474bf2ca0de544a28ee08a474938af0f22948990e0be28a9ba666781252728a3749704f96a418b33a49289911e30c9f917)
(br 104
(k 1 0 0x0)
(br 81
(k 6 20 0x10d0b62e49f8a593a2d4468ab2666284f0de374478871921191727089f1920dc1388727e17c8b95e2846791f)
(br 112
(br 110
(k 1 0 0x0)
(br 103
(k 7 28 0x970af03a95e1524b94308514cad14b5445ad5b13f61425d8b4dc2bd1f14f45c0e24b98a0e62c845c7332c5ec6b02320c4cc5f0b91964585789746445cbf11e0ad19224439a6e2948f89d26c1cc3c90d2a615a4b88f13a22c5f99309f294d706ba9e2bc658bf1fc2de998ab222534a593f13a69cb588f0ce26ec19430921aec983d09e47c2fa56014a99b722fc4495353c8c88324a4b8d711e57c2f8670fe13c9589b23e45c77)
(k 8 33 0xab80ae5786f14a1fcb90ce5442f82395215e5a83d93e56c658770bf25c52cb30774ec264c50a535d272a60b94cc5486f2960bf55c8115e49c95a7e18f30657c869512fa214988ad30a32c9da4e18c5295b2d61dc4d93f4dca2855d6d17e20c388ab83395928256c9f893b26494c692b2fe2942bc96a9a4ecad0ad26c5983f18620cb905a881256338850f668c3999b2323244897317e30d6b02155715256cc996f2b4598831224ac8c9552d6a98a884dcad2aa20c6492b55d1113332c6286293710a654488530da54c15e92ada4b4a293e24e27c7f1331dd1f06f11f0c533647d272fcab0a59570ea5791e24a0a911e5697d28630c9c95d24e474b912e8b86b8b912747c9d)))
(k 1 0 0x0)))))))
(br 163
(br 112
(k 1 0 0x0)
(br 142
(k 1 0 0x0)
(br 169
(k 6 29 0x3599e16cc38af27e44c12a4b96d12244ca79a21d45a85f90652c224ab2722cce90e915e3444f9630d665cb38b3196998c50e91425945e88f1964e4579ba1fc4589924a484a1a364dc83931)
(br 141
(k 7 25 0x2d428c2fcb50b5274d70ee0fe5781dcaf57c3a8519a24dc62a3e1875049b8b55dc15e2fd1f25a4dc6895626e998b312e12214628428c50957504d723e26e2f817a5092e3f887113274548a097e2f634491a9e294299331720952262843b91f2fa3095e679d217e3026b97f11e44c35caf1925946588b13245c6e92520e50d3916e66c9089f)
(k 8 40 0x2ca4c4a79431521d4a294d0f65789894528c2bd9b0ad14608f66432d6313152c22e9c8b534a544508ad10a574ba96f6b44c56913761c19d7b0f25784dd615cc1a4a50a356c968a910d15d5854316353c4c49ca9a9184c52529e314adab22ae11a9c9ad15a2a4ac9732864948689f29e9984c4234af25a4dc48a9626e4f9452b628a5489dab2326cd9432ee8f8b09454fc52d41035aa58558cb922ab96b4c4a32e64cca195d10a4ec5494124a53d2b0aba6226248c9c94304da624ec51aee34454956156ac8688a11465a44c8bf196528ab9251a455c7b0d10794c4349591ad5f4cb85494a4f8ac95a0fe4d4b298a47c5ac4c55710a2846652527647cad975171574a78b4912136664a7923594214ad055aae4888f97913624491b5213227d4d08709b2bc9d94f14d5dd394342b2a19690aa4fcb1a822f24c4a09a929e5ac9c90d515273b48c8d7172324838dd)))))
(br 100
(k 7 28 0x8b1467485e83a519224c085fa5a52caaa3e5343a45151f25a5349c9274343a4bf8748af26a2ac5287486121a4599e20c478890ea2cc65aba28a4e49d1374cc8389922e49447c8c9ba27c6191d2862a48881b44f95b17e5f48e95d16a294b68d7049442840822578411125687514a1644888311e2fc4599e24a3f86796526623e3ba32374e10b30b32c630cad1ba35c4d8830e654cb094324645c67a4e0e686849ce141c5189714246d21)
(br 110
(k 7 33 0x8b29e7493b0e955cbf8872ce2822b51913b5743a893a6a23c3a4d747ca589727e0ab184c509d04e8895051f2e2284be9670ea23e5145e8cb15e5c44b8d72322e4b39531fc9f862a965b4505354acaa94d2c22269c91d20e50c8b8c313249468911)
(br 139
(k 8 31 0xa593b584ac8590f2264bf92214519e32c894e42d2ad9712b26bcce94b2f2ab8c88ab9229984ccaf27633cad9832f25745488350c1592fa48899a7298857af21a2b7a4e2628f80fe2bcaba76b19434942e22cd6f2b649cb494311628c276a595747c234a914f4e452c9d163494344cf2665689b9611566281a42bc7905923c3daee4cc5848d13a1229b8b188351420c99152529da41c8c9411862e4aa8d723a2ae44432c2e4b187f2624e8ad0e6272888c6a7e172ae9231451dccf1312769b8928b798a9684589147c0c532d4b47455432c6792517258cad272574235231ae50c8e95e1222b44589d2de7685b93b17225c9f92d1374945787310223c8c94526251850c9299e51413a4597219e5793b2a21232b49d95b13a98857a3219e4fd8914647461afa196939c246d21)
(br 137
(k 8 40 0x12d0a50ad0ee6b89d1062ac5a88b276a88b69790b627e4e8ab1274d44d55f18d2aea78bba762ae35c4895f4b421c45ace0ad314688734dc10e9693726a8684e8ea24e2d54513705b344af94f24e244cf0a91a244a3e1428e9d21d29c93e016a22c13ae66b8a93a455d672be1dc968224969d25b44390d1ae938a0972554234ad0e933ca6a3e4e43587526e578b31960939d26886525621c4e91d29a1c4869552861dc1227497b0e21ac54a6e4e4628830be2ac598af08a2246593b2ae53c4592e1d22bc4184dd512c65349a9432ce6b87733a63c5c8b310a32c9d93f1168c88f20e2fc5b92518626488933)
(br 131
(k 7 31 0x23e4949c96510a458b6a6e30cb994325608b47cad85d0da58c2358515b4948c8850c68e65694307f5b4318c32fa9f8a18ee1a41668fa4e16d47c379632ae12e9b8bf32c18aa99390c660c6189719648cb194326e23ece95d23a5f4868d690813e0e68894b2e60e6ab89b2ee57c444d70cb1fc5dd23256908c6a7e21c5b91f2626286928a23ca312133c5093b17a344968ed)
(br 141
(br 91
(k 1 0 0x0)
(br 146
(k 1 0 0x0)
(br 97
(k 1 0 0x0)
(br 76
(k 1 0 0x0)
(br 116
(br 89
(k 1 0 0x0)
(br 75
(k 5 20 0x4dc4680ba6a6b8910e2294434af05e24e8c94508e05697a0b8a515ea887712b4cccf2ce2d42f883)
(br 103
(k 8 33 0x5728a4cc37813a2b5371021b4348650c211c9694511227c2f97e1fc388951221dc5288f91a3148c95121c55caf0af49c3182452715e0ea379460af17c5c89b93e4583991f0568952de688239425183987b594344630731dc4b4958fe23e5788b0851372842356d09e2b426a0b91910a6884f88e0e23f8308ee2de47c951352e573052856ada4689a96d17a294ae8852844d4b913a49c2e4470f22992313909149c4d446a3e5446f03788d4dc4a8b921c1dc1ccad28a4e43f88508d2844e8a52fcd70b91ae0be21c5487112a284938b927c3d8a50a122c6b)
(k 8 22 0xbd8a50a311a0de2f98f0b624e3d84887f0e64f85790e2a44187503d94208b1c44487327c4088307f21a5184185f16f224208910e21d49592d2345e8b695a26a22c4498108349c37965254d70d127e9b80ac5fa82514998452be2a45693a0a923416cbf2e412a4344e85f0ee4f88d172224508bd15a3585f85a8fe55817e3f96a1c42f93315a254688b926e52a3e04d58b12a20c438a797214d1f0834b44b4b508315cbc9551414ac2a5650fe1ac9c93e474c5))))
(k 1 0 0x0))))))
(br 118
(br 149
(k 8 23 0x9692e19455c27eb194b584658aca86286bc8b5a8a28a3c8489321969ca620695843c95a14a594c524a08727e2b48faee146ab8988d124a9985088f0d613c3389b2dcc304b8890a1515312da34425c8896d1524e53f15a4cc928c553c4c49c8a92042ae13e51a62264c395d10a4e4549412ac14555cbb9413824b9110ee50c918c34ec23c559452ee70830d252de56c688cf2225ac919772c2514c58c52f24ed37026d2559426cbc9770a12748fab25742ee4b98a09d336ac8812da4e5a316b266a0828468a6656cbb93e53452c4e8912fec1852b2627e988b794d24a5ac6783bb0614cab17d0852d6b18c523e1ec658532663f862cab196262be88116f47c5289b28c11128ca69561ec9c8691c219c98892ab2a181cc8719614650cd114a1123b8e11572442ad59051aca989395145348f839a4a3449d96b2721ac32c4e8ce50c5bd311061523f89b30d27)
(br 147
(br 78
(k 7 18 0x1a5252b4559450ca21a4f8569c22c6528a79432f25145297e21a388ab86589e60c3d8750ca65d3115b0b55acbf94f17e65cac9372fa2ac3583595247c5293621a444911630ad434928a911a1064c4348b22b2bb84890d10661873056a4a50c3f8870e6bc8488ea5089291f12230d3f)
(br 134
(k 8 21 0x30c2249c90655c48c910f6122b284e53b14d44465965092494a89692b48f84ed3924630ca696517e26caf16527213b4e4b291f5acbb8af0f248c690618678d25682b95628c8f9650dc4ec57965156384628c309b2444d0af13650858d792d2cb8286b18e1186a6965026c89444928c329a4e4b493119759470891092b88b28d24f84889c97e2846287932e0f2a69772461ec99025cbf4e40c6578bf156568319421062685e47914d5a49c93e142488418d68a110e2fc9f1224cafe13248ca5)
(br 85
(k 7 19 0x134196398f248c458d6aae5ac2b46304b936c183583c90e5149ca2215a8f83c8a90fe385430ad0ad47c3184d2ae5189d8ea0bcada3c9590ee1ac3f8750cb3148f899262528a089b2bc50c989222e215b2b49288329e2fc3aac62349883307327c27caf1321065494215e2da2a9450ad26c27d310af15a53c8f993286ac820d6329411222c41a8648824563264d1)
(br 156
(k 5 13 0x99ad624a568a92de53c4287314518a3c891b5a4fc8893b)
(k 8 27 0xa189d8658d15ac5b5570a18cb2ae624b588d5b511088aa253c4d54b14155d250d0ac65dc9f95b2464cd650cb5741cd450ad28a8fa6e041a4a56c50da94dc6893b0a1ac65099309bae2918a362c3449a87b29a55c8f8735bc1452b579352be864420d1f2b4bc9435fc32c2f29b93e988659110cb1e4c505e49f4c45188f94a26e495a90a1314bf89224a314990d114a514650890ce5f4b794324644415d712442b65144dc8930a2ee348bf14648d791a21064c8c88ca5bc58d3129a26ed482fc895fc1452629baae48b320872221cc6146b34e4cc5e4cf3424fcad97706591620c33a860f615a61925061a864cc468970af16a1d4468a51361645499932acd9790cb314570cab8a6e2da494b195b2ca4445b59717132ca699313730c30a5c5371255d4629791062a2b69a52825ecc98ae4f8b694b26258c9d9652eebe8222b1a6eb78a32feac969)))))
(k 8 23 0x14343425d970d6578631165cc3f8a30a78a95bc0d657b0e4c44c8d4ad215e3f8b18479112ca344c98a7b1ab795b5dc2bc52c88aee19c4c8a928c50c3b9115fc1774c4af4e429e4e4a5aee56c33a7612d52c5953165c4e44b8913852309d9690974e44597715264c51ac6ab821c9ba46494bc93b15209b88f48cb490d5bc4e95b2965689baae262ac891a72618b19252865b85945b54d3849892515b5649d892a7226e4e4a698524a2849d8ea276438439862ae4896b11e345330b085656d2c2504c321a494535310fe65d4b0ad5dc28abc861931564cb95b14b282cc9691452a44c56b55cd48a58b30b74c4adafe24a7082d2b7a62214688b695a998564bb9610b352cb4b1a5353b47c23413e4b898a3e28c4c5231255dd4b1771fc52d390cb30c8311f0429129b94b2c623e548a59a25a4708b692e2641375b52353c2b53b09d8e12c625cad6141327098a26e50d3311f494585390c32dc2c28f9434c53f)))
(br 103
(k 8 23 0x13109b2bcad87317e665570a94b46295f1724649c93f1550635bc05c398b78892bc369831591521cd5716e5442bc5c88927e26d4358c4e54f131056ade294af1729182a2579570af26c919771cca799730650d530851535445309f891aae3197b0e654c65ab60d22b44e479112564969069b89b96306b48d2b041a4633892839aae53c8c98d2565544887747c48c2de98aae4584c49ca4656c9289b2ca246578fe2ba16f2e45787755c8c8c509721a9694b12d14f55cbe95b282a18aba723269283c97d1728880ec971cc55c5babe2ae1cd1f15732c10a5748e9312c6376ba89d5548f8c525a17250caca7e13925c9fa220be6a4790ad2c6658569392944e54f0774ac2b24e42689d2965e4c492b2b43c8a509b29e6294123a24425d510af32c55aae11d4e4b74dd33)
(k 8 23 0x1964645c9532f2172aa87527c9696d2d62daab8a6893a6229ab599d3165bca98a68ee172969790b91d4b68b6a229583a98b2a69285b8b32ee26c479572da54c9690624e4881522aa3992711e2455713a448ab1662944d8c30af1dc418a687727cad05795711e20c489252dace92d16e9ba3e25c6b80ee4e495a6e27c25a8891d0ee5748693929a50d4f2dca985b8fe1349f87316f2ba4e44b97e27e15a53c379391369b8430d61fc12e9d93f55c445531551cc54457ca348c2b49191905b55c3107f13b28c771a31121dcb986f10226c5f953296959ae05b8dead855d3347c92895a1a31647c3111f17c1432ad6f21a41855afe106d18a89ae1ae4b8a791f2b22b44b8d74dca58269729380a349cb935ca188d0de24eab89709f4dcb99232a62cc5593332cc5)))))))))))))))
(br 110
(k 8 28 0x45c5449596d1022fc8b84e8b90ee1ccc515a49c4aa5212a4744695e252544970a3a522fc4a4c52be9989596a22c4a49a91f116224d713305898a5549a85051f2d43186f1023248e9274a4459460a39565ec9d9574a46b86318a2345495f44c5142fca392b1f4c28850933142fcb507f3243788b1461626b83e86124e35c5683e8aea82518589521265a88b12a16a1dc4a95e8f85a8ea23e51c938c91ae5e8a0875131315354645449a81d4348fe5fcb38bf1ae13c4b8a313a3148b8b924e9488d1922f40fe62941474579667494d11e42c92911)
(br 141
(br 118
(br 134
(br 145
(br 116
(k 2 2 0xa293b)
(br 86
(k 7 20 0x90a762f4792865845093311e27c518a293714f2c2574b28bd34e5349e9355bccd93314259ca195e11a32c579721728b853c9b9612ba2e4a509094129ab79371722f4b195e41c8b9835a44dca69450892e46793527a29527)
(br 72
(k 8 25 0x11e2ccc08cb14a38cb9834a7a1dc428a2ac20694c4599612ba635a913128a6045eb320cb5a4598989121343b8852c2bf8cf94624e50459aa22ca0b55c485a8a574c69511aa5cc4293d18a888a2aaa4ec53c599170b52246a93527a1a4b0859aaa5784487732a574aa832d315147194f13d49c2d498a2235432cc50c51cc5a4855e416a5596f10727a9388f1420ee228ae9663141cd350a10872ac62a9611e4e8a58c526a504a32e429eb19454841e42fe988d55a423c6a86ab025c857ca0a9eaa8c190b5145152127c4ec0b55554f544bf98d2c2654328a524213e194cc951172988196b1a624eca18790ee2145c9213142bcd51634d499)
(k 7 28 0x4cac652850565266634b18b326e23cd893d1312bc2245cade142838c0ae655411257af22c65cc999250ca634aa94532c55444ac20b95c4a296724e32d511322de2244794127a2aa5c8c528a2de679731568884c9454849f1312222bc2ad270b2224318990d22149098d354288b1a2e163142528fa0a558d3b))))
(br 90
(br 137
(k 6 18 0x515112d2534978d52861645893326a5842e455c6a88527c718bd1122dd4124e14125ca186789d2e4579272b42dd3113d5bc25ce9)
(br 155
(k 7 16 0x772665c85c90732cb98b1a760c227cad0b90e6938aa90617252c5e88527627a6592719e528528399225045697325c2669896e14244427212e5e8cb27617ca1922988ad2cc4e4272598d615c3985993e2d20e64f94213e308b10912245a45056f30650c9391f29a27c9a90b2762e4ad2bc13e3c96909f264cd848a624bc9c9334844ece9)
(k 8 24 0x9aa620bd42c9a91f22e584a8ae2488ad17914324e5e56923e6349793b2a28885dd3b1461dc4198716e5348892f4844c438c5695e2c82cd3124e4f8665712c66348b97909110e5ad310ad544b913d1465ccbc95322e2cc4b9632be1725443886517a6642c8ad4eca685ca5e4ccb69352c2aa88886319e132658b695628c8b8554b314b32c58c59a2e2dcaf1332da61cb193d70c45d6b05938c5bcc50b30e43889ea4e17244818d990af1121cc9106e1bc6789d15628c4b98720e122939c32d65684890624e5e8b593b1535bd314e452cb492f2be45c2bd453a40ec908712662f2988e924e2e4a50ab0e32bc4f4cb36e1c6cb865a0e13438898af255427c419552cc5a4c50572b42bc8913b3a455443a721554e42ac224ad14218c30a7629421c83a621574c41e93923e32d692e414f1221d80ec795dc74b0a13e838ab0a520c4b93951451499939242c38528e32dd41)))
(br 85
(k 8 33 0x1411fc0328d54c5410a14dca89732c2142a7ad24f4bc89899626e5a43295144442922534928b994307360d3b0b92642451f06aa7652c9888fa8a9c84f87f2c647c35a4e13b3549b8a18aa1f49a888a4e13e59aaa48449c55c5b87f2c649c4b9222824f8939465784c52726e4189b99e1724dcb195111f4eca78972c215c47c4493d29e50467a22484ad01960f26791f242a095a1fc4893d5e4a18af2c24c412552ce49a52baa093135a66ca99652aa4f5691aa6244c9272942b40ee3e88721421d5d14a13e2b45097262427c590772bc61c1fc9113e3985c96e0572b49708f16e1dc62955172bc8439550b258ca790689855cbba8258ccb9552ce4f44393929e2829b9d208897250d4b15a55cd58a316657cb08a51d24c517)
(k 8 27 0x8f82bc2cd315c43695d14544d691721146283190a1c665922624a682dc3f11215c4b82d89115e44c4b90e10e8393e16e288898a515e5bd550912f458c44d4333c1143299712e55c5b8c510a33c928bd1129d89896913e2e21631e4e188f2bca11315e4c48509060a09632845cc835a4bc94a0550732bc928d518ab498911a5e48914f10b41c398a52e4132b185290647c67a76098ac68893549c5149e8b328260c5bd4b2ba41c99aaa9b8898b914a53ca29d2262222a29274e40ae57941049425d4526e15e4296f2baa0871aca1cc1e491143444a58b2a423145c5270cf5545ead25093b0731123144e8b10f610c678835e44ec2c612e574a194f0794849294b0cf634b7942b48710835e4838bca76a095524e5289d9133a449493a722e4ad06a8c54c49088f28a5545e9251062b4a3))))
(br 131
(br 150
(br 137
(k 6 14 0xcd971050922a09591a21222ae16d4127c458b88c68e62a43085924e53c5055910a5596f1291a22e24f8832c22d462a6a0cf5052b0989834ec57d2b19e50cb7)
(br 92
(k 8 26 0x4ac2449e8c54e42c956354858e32c62a44e4b313a2941569589123c12c504988e621c2f8b8b0e60c93847ab20c416a3987e19e958a0a6a1434e47705932c17c5302b2cc4e93e1660810f24685f27c528a91a42cc4f09f15626a9c8e32565b81a52b09ca624f84fa162cc3e88f12251848d350ab3545489d0ab4ac4784f94a28cd10b88b1a5623c5a8c693e53d4122e13e53d231632de598b889f42c2c6a089d0fa4d46a97154471858c599232169889f1d44c46294f2a20cc5a8990d25194214a49c27d4529e31529)
(k 8 21 0x693444b8750fa27c8583a8e20d2c294106551452c3a8ab1062ccca9ad2ba5c49c8975e42de1fc59aaa42c991230792b2b193b26e52c658971632dca1839a562cc234991594e44098a0b2314bc88115632c4c96a097284d513913914b31458cd12e22646a9892441e44c9392ca20c9f0919962844b971286262b28a3554344a08fa2729584195230627a4dcbd9672aa4e5635642b2a093b26e1a29ca6a38d271550b758ca18489c64ac14ccf0fe11e38c9e95518a518518989229189d92b2a449c33c7927c4945e5311d40fe33d3145c2623f93215d52cab94342ca50b8ace55c3995f27653c438d526a5545c58d2c21e4554939422cd29)))
(br 90
(k 1 1 0x135)
(br 92
(k 5 23 0x13e13eb880cf5153118a50c9e8a92c2948a52e65b44a53b11a2b42c935504505392c6594a5937)
(br 155
(k 5 15 0x2a250525156694b795d27a0a2a8266c9c92b26a555252f648d2712250c5985b)
(k 8 27 0xa113e2a45e94302942b4ab44cb18528ab20c958bd2ca32c5193113b0bcafe5c4549424fc2858d146554514b59634ac295310de2c5811812a22a523495411134f44896f2ba13d0890851cd250853544acc52c2898c6a4603b48cb7aaa2e2282545612b205a89891a8a2b42b44f89721432d2b13a52809f285312c255c928ad10a32cb68a2a764f455a822262ac9589f1962b4d2891aba2a55510c5546a9571421cc9d8de9484953f2da5dc678a313e50ca996f2ba5146052315f32cb29572769a9390cf2462525949f12932c2ac4f92328c48d35054a4ab18558a34ac4a455a7217f0ab4ec50427d5532c5c4678a52f4285574a454c4f93a1969c92b2c65949149c0a930689897123214c6a8242c9596f27a1d44895d1134d4b2939234262c08c52864fcb887515a4ac24a28c4e86d2aa508ab49cab85049893b15a3448594a2f4b2a8a2441569292b2ae634b88d128a9a93d2ba4e54b)))))
(br 139
(k 5 18 0x970912625a9331720b52e442d3114220cb18a524a53d2d19e4a49595515648c9d927)
(br 82
(k 7 32 0x50545096a6252ca89592ae2465084c465142908411c6344578a095ab1809f48ca095f26653d3115a2a4ac84ba4a50c2842bd232e64399558c8f95766c21c5b93123448c578b492d2a6508d116e2649e8bd23e4889e96a0b52bd7f17244cb89550ee282949270af4dc958ab)
(br 157
(k 6 35 0x2cc5145144b54d30248c54951282aa8d11322c4af10a594629611d22d48f93525215e9086f19e49c4193911650c4793d24a4c45b8ab)
(br 148
(k 5 17 0x1662dc5046a9451664c4928ab26a5096f2d250caf8bd2ce44513)
(br 152
(k 7 29 0x12e0d1194b94b45e9350a79722842c98517a2dcb50969722584689f48c2dd2110659ccb87d14527a3145b8992b252c284b49590ea18a9e8b0a72968d50f20a2a46b8a9e0b591265c5ca224dcb526a17748c968cb4843142e57127269c9093711226eb593511e4f82ca96ac22d462b1a17a1d49a9a24884f89b92d25ccb8d10b72852503c889244ae95926ea0815e88922bfa161dcab92b24e44c55955)
(br 146
(k 6 30 0x2721372b499943146534a99512aea284b32e5a44dc9f16e3441669c8d1296ac850ac64841952d42cbf95e1bc3b95525620c55927)
(k 8 37 0x25a635111710910ee25a26e4895e2044e8cf16e2645184dd4542c2854116353458c9f1455fc9f8518cf0ee978b68f247d1116d544b09722e29a846912216688aa8aaa9e544a997f1121949f93326a3449715117256825a8589f2e4aa96a26a898a08c3a6a514bb8c510e748a98aba8a55823ea085727e21cb1933286564a68a144c28285a9e48c48d611612dc6285150b18a889374844b44b535242418969412a609ab294d10648c6589f2fe4d45595549c4b4314aa849d2d28a4bcc088f2ee2dd3522289888893a5a1ac6793323e1e43f8cb11e2acb94ac0ad2824b4cc85149b96a164ab9a92822a4b93360b52e559444b096905495a908d142c242a79455fc959551062ac9a9272269e828a47d7726e28a48c25c5a8794dc4798b23e26ebca221c42d4c50b9504b08b71614b50b0b9344b387724e4acaa8831d22ad39)))))))))
(br 113
(br 131
(br 103
(k 8 23 0x50cb524d2d0fe4a4af935068a5a2522dcb50ad2aa2844a8fa16a3f8b14740d14744754b2ae5a84a89d0b5284ab84695a969292be15a9ca4e1550370fe5c9292d4af8b11322a49ca4a19422c6286295a2a45093932c4b424c469224dc4c93515255462a824344342b51d21c4744a8a91413147901965a937344929610b2254508712922751d27243428487135504a294605692630e1e8a114916c259450ea1a4938b91225a95f44c1169691e0939225a88712a16486a3211e0a32b49a9612325ed270a307d2b44a94347444cb50fe244c9)
(br 91
(k 8 31 0x831630b54a4a51461852d24a2344c88f0a525a4e50d0615642753513f252aa818d0d0ba5b48c84d26e5743684b26a4944e88f1060e65293f2b20eeb1849c9707e12c3696f27e1844e9aa0b24345f086922279861390b511a3452d49cac91947c5c412a25c8309e618611622a4478a31322342348f94a4d44e8fa1aa21a1fc4e9421424352715514a4a430a461068c88d21c0c26a9232424949a90d1425bc4e93f07e1869c88f15947c468a351c1fc9a93924a2744785944c1423f8610831bc2688d13228c4e9721426282d248a5223c3f8a313a2342344b92510a284cc90e4fd1d)
(br 75
(br 97
(k 7 21 0x25449c3250b2d455545242464464911bc2553f1a220c4c848d0d2822de9a93f11d3441555506f4643b8ae837a1a4a43a89d354a11190ee2f8aa8a484d16a2c68c9251a22525986113a3786aa8e11c2f93910629e8ea5a10a1dc2784e96655c9f96226a5481f53f1434749685f12743417cb507d1dca50869221243e8b32ae4848f)
(k 8 36 0xcc629372fe20d3b2ae52455c4703e30e8684881e528a10a56fc6596b0c622c0dabe15c49d8f12d5bc1783f0d12824949a87518a598cc8952822446f1250fe2d45298d1234349483f28e5542f883242a789d0d126a4344dc4845aaca5244a83e9225983e89a18412a599256340fe4398a16a2f84093a10e508b116f16a51827a8e14f2d52907f16a52848b068e83e93b13729414a494a796f2161fcb532c4292114f28428cc925226aa0892a322753f0308168fe272658a11474fca529e244588b305a92246821c9114a28c9fa3a29e4fc8c8b52820bc8691d3144ea8a26e2769a89aabe55c4754515211a8c8771221fd130d124a52c9f95f232504628469350ee2c4379712ca5bc319292925989910a2745091323c5bcd5))
(k 8 27 0x145246244368610ee528990569864e4bb88ca3e61c3794b28655cb7a1a53c15153d0d2521d4215250fa1dc8b1521862b4a78612425a4549923563c8544710c68e85291a14a324a08511422d9130c309509b8ad30d490fa554b6a5a21aa09130a12e4284a90be264528b795721625a8f99614a9282b4c329e1e4318850c21f454851a4a44c4d451996234494a53245042a4c924a1422e43187120c4095126e17c4c9aa12747c3a8a92de24c2e4d50751bd190c923a264549130a32748f0478a290b252509550aa619252322a44c88d14a9190e14623c928fe0ad1bc234648fa61c1fd792d625aa09451a24644c82b48f30c1f437873252484a293728e6a8468ee2745c9661165049c9270a528c17d37172628b5))))
(br 103
(br 134
(k 8 25 0x5444949a96d0fe2d45b81c4974ac1fc254b74e48e95e61c2d4bf192018cad21c46a4a4d43c84d0be5ec388c512a54457c9794753c5a850ada4744c8d149c60449c5b9a52aa4d45196b1322d4950af23a928c51395042a2634af23ab688f8a08a153ca88650af2d4bf85a91d5b42bd5511d2fc49cc525e1dc3b0871c451ccb12707d4744c95f2823145f057a9e474258cb0e20a149cc91a415749c87087254184af2aa5041c8711965b4628e6b489695d30e4e429e8e9923a44752f28257d4504696a17e276524c596aa384f0e21fc939111694bc4283e88e0d64c8571471dc25c5f96207b2fcb7147256578398c50e2234c096d10e2f6c38c924e13d1f0c512e4744a8850e21f4468af07d4bc3146916a1fc5b8afa4e23a2695528513068a4e4ed19)
(br 98
(k 8 37 0xa08a12e657c388cb2ae47c9d9c335a51c3188f0dc999552524395d02b48e9452924e45092e184998b72420e668a6e1b43f850a322665885091e17c3481d4569a732e49cb5a6a0da499192524843f9112564743494f16e284bf44c1d48e9270da0fa568899a217c2646911628c79021c999452424644ea264b8a116e22c5191a0874754b03f8932562645b97e11f28e524958b728a184bf1622143f8990ea5dc5b0ee0ad2fc972ae4dca588b146165250752325c815a26a3e85d25c3c8811622744c89aa7212e3d895056a4aa684bb5263c5b5490735140f43e8310c6254588ad13a1e4c7a3a2144dd1f07d03691f4d5370aa1349286528a0e617d3b08614cbf0962e43f89c93728a93a260fe3485707d2dc5087711655c5192b2d42b50b)
(br 90
(k 8 34 0x29aaf96f23e50cb59471161dc2447d0a61b52d1472e42e45b8971841d55d31628ebb85cafe0752bd2512b0f5190b92b416e1424596f24a93ae2296aa825aa39254642c8bf2ae1fc3b8b70915c47308fa5a4945fa7215e24a4b8914ec49563056a3ea78c923a2a22b415e508ae92614208cad13a11c4281e9a21265c84e8995040ea57a3e12664a6a09ba6a4b8f612e3f88f92b49c23aa487f31e57c9395d24247ca096e26a94857839aaa61c349371229c8a384ba562543f9410962dc398c94641dc2b25154123228eaa92e0fa938b91272fc0d6498f624e3f846a9e09351d1f11d2dd2544c0a14644692506f2b4ab91d2bca3)
(k 7 31 0x2ca96888a6e4ccc29611923a49282856d22626eae94315242c5196b0655042268f86d29626a9f94724e1bcab92d28628c8ea4a15221655ca38b65c89292d2aa5053311d11d2845c9470e223c929a256812e8ea6a55ca19792a22c45b55f11349c494951132a4a594111d2bc3086f13222c3f8a31a24b44885f88b2e45b87711d2848d0aea86a2919))))
(br 95
(br 147
(br 142
(k 6 20 0x49418a51ca8a9659d3b2de5944354d10d5f44948715d2226492b0b2a4a29458951276b4848c87256494a1852ae252c5a92f53c9687519b4dc9f929)
(br 134
(k 8 19 0x1421bcb18c526a494574244512c459855c9a86d21c4895a0fa58c308c526a5e4928b31fc25a3e8af8de60c8ca5609a28a0de3b94724a4ac9a89323e2896a24a5281cc254b50fa654ae9450de2855f08321c3f18107e1895944890e44caf04b8268b1079544910e65a84ba4a28ac081355d14a5784b8790fe1cc874ec296498790fa126ab9130914443b8a109710e25492893226184af0269224ac2c86114216a4ad4518a2568c8fe122514a39164c84385a9452161649594d1225bc4b55157c2955d08592224c9a925276314b105a858b2a2845992515aaf95e44d390a58b315a234871061428983f94a1024b8899621116e449aba2261982455d134c9)
(br 72
(k 6 27 0x524a698127655d6319251c9c850a3e1543689d2f221c2d4ad119294a192b03f9c12921bca193725621c649714b4cc9812722b44eb0e1472d5450ae95e4fcbf92b13a2b4b92220b8a5296a820d544494a9e29289899)
(k 8 27 0x11311f04589716650c9daf69295a03a95e2542596a59d2d11320c47c5b9252e26047312922643820c5884b0b296a32226a289a9492322643b8a10fa4ecbf965216514c51131fc1d41b51907a12c2c94f07e48c978c526a6549493b1325044b44652515a4182bc9293f57c979292fa4dc8c97f28a8984c8fe5c4a505096a514c08a689294111a164509a7294514c54644d4ad07547ca7a562c247d570968c5294568a0a6a24a89896b8626aa683fb3e0a142ca39672864ed450ad25e399234e415aa08af172464b895d2f28882bd1914925a5bc3e8992a247c4e94f4ac9c81b4af42cab82850b1fc31489aba23294895a6a2964ac9712b444d5119052a3242c8f88b29a2cd251252b4c9))))
(br 143
(k 8 27 0x5a84d44895e5bc09c7f2e650ca089cb0e2a28ca1a0ee5ca7622c1dc9dab22722389da6e1c45482bd4f42c61c578a39729284353b15222c4e95944415d5701dd3512f11c949212d2a38a91572b4b7846890b0a31ab48812de4381dc8d4342947f1550fe488a3a721352a4c905aa6aa883b8d515a9ba260b11aa1c44793513a2945c88712a2643092526e2a5130b6464b713904a55d494b489f95244421d3509a8e68696f16a18408361d414e415c4d4872224e53744c3b9670832dc9598a181494b595d25615e39843a9e4a52d)
(br 155
(k 8 25 0x1d40a12d5470b2504458c905a4af0b61dc3d94151c9588b355191d21aa2d4398592565c895a420731321dc464972940fa5290e3a483052c3b96a2dc438e94b4910d54e48882d4b494b2729291125aa784a8395544ec4ecb90aa1c49c9412c6494ad0969724e8a7a3a07d42c308772761a45695529a484ab8b51160fa8898a2de1495bca289daba55c8898a5ecaf8990c23068c8dbaa22dab0852a82242bc86284bd7322c16d5a4970971dc5c88d1064fc5b9b7083574b508b21c2d4991b7292a088e85a86e4642b8870e2578234b5292264a08a12f26584c9410c288a6a08b15a275350ee2dcab89111d2ba468532322645c8af19653d810590b74745796f2c25ed3908b19220c2d8592722321c85098a18a388b735416c888a12a513)
(br 67
(k 1 0 0x0)
(br 136
(k 4 7 0xd52322de8693528a16e8e8ad)
(br 179
(k 5 15 0x772722a4aca5e13b2d4a28a921a52d1929e2b45e55709125c628a2a562468e943)
(k 8 38 0x19213f3144a92513a5446494104ea8ea687f2422a4b89291068986f0b51133145707318d44d0d27250c55d4b1355bc2d444c7757c494ad1450cb2929f9632ca138315130dc31424a5685098a18a309710b5264184571252951325c09ca26399712ae59547147494a190d2de226ae81f4528931321852f5b42bc9711958c3794b35420c2d49c9632826052b2864941fd0d2ca16cb704682e68995f3021bc9c96f434b74bc918e915a31a949210e250c579192440c6a266aa325c44889d2724d4ab8e92862b492ab21aa4bd0b12b25e2263b832d35296594859572d4a185aa4a2b4b925a15f18a28e86a5e42c968e92864846592553c28e44c5496b0833144944b95729444c990575c41b83e89650444c592ba27425ca396f2b4649391d29f94f122434378772864b45ca7604953f51c2c9a332a4844e98d32e1dcbe9612e25449496b44cb19732724b43256f0de50c61d4f24652d1d)))))))
(br 100
(k 1 0 0x0)
(br 91
(br 147
(k 8 32 0x2262940fe2c83c8534af0f628c4c8b230c2d51f4642d5490ee55c4389d282232898b916625a2d4a10770b262807d2bd19226c78c510d53c3ba8a4e41a2969134d4286868b925a88a5624a4e49a92d4dc21c508a518a4685288708f98a4bca125252c2d47d14614949519145444464574874343785194f0e60c621d0d4b416a5288692e14a398610a22c45492910e2643785a9424dc9f894a8e61862862a325c90616a0a116a1ad650a11852b1491fc534c51195442d46891a11957cae9872da234a194f51c9489735450d2315928e1bc518c32ba20ca28710ee59c9194314a4dc3457113a53ca08871494e48991116626425c254bc96a18125a2842689d2554f2ba44c468969060fe9585a8831cc18c619662a2688958b32645182545aa8e8c8274b54e44ac5aa9a8684652d58c23e8c9432269482847f2e49108696553c5c8a1ade344979472564fc9292909d4dd1d)
(k 8 26 0xaf4445a83554517224519088986b788ca7e222a786a93a12b2e4c509c8830834fd450732d5130c315f12e5cc969112ae418af13a9a85b4aa94944cb784398a4fd1d0af23a3144e96549428a5a92d246294308991574acb782850d4e4b19592a24842c4898a14d444cd126e272122a689d2c6858bc88695e888418b49aa8c8959132e4214535192c22c43794b21694841865d1313546420cb51fc295470d113c2e4a33140a1434898c64a51d4bc18a8983f839841a7251d132162725796a2baac8aca2215f22221c948c527ea7a9603d92218513113434a599522251c929aa06120c8d14d0de1842c89d2162bcb906aab29685a91126a494898994dc10661a321aa4645655f0a0a9e16a3fada2649493518a958a08a128d1f))
(br 106
(k 8 27 0x96a3e49c30d712c651423e8c89394534497a56574a7847c95a32244aa8b594f24e4695d4dc4b449d191a21f4368b211f46535046a4e9285084d1274650d0a1135635130a10b92349487d12622648847c6121c285572e64dd41119051c939992d2634b888e514b188ca5e5c8170b911a958771460ee11a239663a84b14a12b5143e95d25a5089492224a2b848a1a5a89789148c28449c9525644c25a8584d0ee1b4a88a92269b9252469c8605190de444b89370b2a1a4952d28221a9c8a68b52ae53ca09392a24352b2524d497)
(br 143
(k 8 26 0x17121a4885aa564e49fa4e0b921a3449c94108e93937152a388c82ce9684726eda95732a9390a69414d2d4949592822643aa4ec288716b21a4fc5c94216a4dd3530212d21a1c5272944342845182d50b2521d452a4e26e9a92b2e659d2d15256893aee0e92725cd5113950428250b024a4909691475745487526e9d82448c8b92b22a45688c9429daaa276888434591722444789515a2a42b88744c28228e9691a5949390b0955343a92924244454a9e0ea02b8ea2c50b28e57c528992760ea469350fe0dc949552d43b8afa2612d25)
(br 159
(k 3 4 0x24a4649a957)
(br 140
(k 7 33 0x9d9492c6664438c32d26044a8a8a8a6545898d2465949126603a4632d42556d0ea2842d48510d294a685aa922e42d41fd6d345272d64cc2d4c310e09794d10e2c49158d672e612224e50a6e28ec68caa8a96893b4214749c4f28216a92806d463254469a52da594a2af29694924a1d45bc868d128a598b289a28c3c81dd4d68cc094149c494a519623c434a10b528a0dc9093221a438b915f44c94a5628eaa82e5672ee4dd35)
(k 8 33 0x1272b423a4ad0d2c221a2c8cb2e6494b2858cae925434b08472b232cb2a8e5bc4d55712b284255671d22e49b92125221a9c8928ea24e06324d0d2424a4ad093a924ac929650ea4a4acabe12742d4f10ea58a91274442445696524a5cc49d6d2c621c998c30254910cbaae5b424a5b4b54dc9a9292b424456a1a26e50a4e5cc47a161862851113728e4949c8752925649a94d4ac49c0754952712a284c189106e58cb52e42da514659830b24ccb29352a24950d27251c509372e61d45c8a94ec51c4392b0d14dca68752522a54f13747474a5a0a3ada4cc6886f0f2264b798d26a868a1252aa828a8683baee29eab95510d524ac9274bc4b8a9125594a892b0b944494a8205bcb59595245095f1266ad5513717cce9af31e5ccb511e2b42b8970e226aa08aaaae21c5492544c216489350b2922234a288e8b12d4508a7a9293846aaa2649b8512525643a93915249523))))))))))
(br 136
(k 1 0 0x0)
(br 133
(k 1 0 0x0)
(br 146
(k 1 0 0x0)
(br 91
(k 1 0 0x0)
(br 71
(k 1 0 0x0)
(br 106
(k 1 0 0x0)
(br 166
(k 1 0 0x0)
(br 116
(br 142
(k 6 22 0x13713512144cbd846a5a52c4ad415bccf2ca59c14f26e59c9e93928225c6b97e28c5791a5ec95a662a494844cb291a5889b98a4fc8b927)
(br 139
(k 5 16 0x852fc5186f0f25dc9685896a6b86b97a20cbe89726aa895f)
(br 98
(k 3 3 0x13b2ae2322ad2d)
(br 147
(k 4 13 0x4582748f9874b4408c926246467a524dc52947)
(br 152
(k 1 1 0x12d)
(br 84
(k 2 3 0x2a25e8b1)
(br 140
(k 8 25 0x1471028f8234cf09f2fcd70cf25cb382346b95e25c968ab1422fd2b09f20c59867a6e0429aea08651662825696328a4d5650cf15e2545997a1ae20c5085a92e2ccc90b29621f46b0cf26a898a38ea10d0c08be8f95e28c9e86b11f2fc418b313e4dc02e25c31a1a6043a955097514388830a36144588517e2cc4f8a135cac91213544c8f9260519ae27c16c4089f11624c508bf33d0d10a21a3f9590ea21a4a90e15e15e588d117e27cc48510ea2046795916a48897a520950bf07f4ccae8a299eb284992e2ac24c9f08b05f33c5689507d2c4498bd2bc5445eafa26633d350d72d44d4d1434ac9290cf1d4a5)
(br 148
(k 4 10 0x13a969ae61c4a96729e51c528cf)
(br 143
(k 8 30 0x1fcd70b505a8b92566b8a312a1543c8d130a2b44485f92628432a821ae9a95f28a20426e4987f29435cc90b92ac224558b914a0b9234930aa5c45087d19289a1a11215f2a2a397726a59c5c8a0a7616a15a28c9a8bf504dd9210e21e4d728a20452810e89a6a5dc9d8d716264a1a57844c5689d434648ab126294358a11064dcbd035c1a5131336045193b5049b8b90d72fc488b29624687509a97e528af9133243254533c5dc9d8b932a2ac6496528a9e959)
(k 8 31 0x28e53cca88b12a4bc1f42942c4999554ecb49955245792f156255651062cc9588914736a9c85443e9ae2ac4f85510e15e2c456865256284cf5042cc504b11652949d0678ab5048109b84b89d2ca22c9b8b35b42091a12e4193b2562845189314a2acbd06797e4ad5f16f2be14135d511428989d9133242ca25459abe20c4897710e4ac4e85252335c5ea8a0b4992294918bf0bf4ec439492ca2265086f1164cc5184593b2bccf2969a824ccf04ed330de4694f10257c2785b28a2d4bf13e184b90bf13e2ac918971b120cb38892a65f4a484dcd74d44884896229e3f89d8e22bc6496528e4bca2a7a8682da5794709d0b293aa88a899e6a4ca8652aa2ca208a3a8a6b8810bea26af8a890e8684a922085504b28952da568c902850d14632e44c9595e2fc4899e1a45a8754d45f53d2b29693f))))))))))
(k 1 0 0x0)))))))))))
(br 118
(br 133
(br 112
(k 7 22 0x52c53c50c518a195e8b89f11f1cd4514f62c998a4a1a21a2b4bc91f18a5242728bad65dc889435bc2b44e9394fc4bc4e53f23c2862cc4d91f0970976ed39049614a7858d794f43f8c995b2ca714db9832fa624c296319449549514d499b0e21f44cd0d149275570b1a1a4c4579255fc28d2b)
(br 145
(k 8 25 0x15e1664b85992d18a344a1ade1bc4fca191e2eeb18a294929e4e4b188f30c21c868fe10e99853c18d4526a4cca195e3444e9961432bcbf1061864f92b0af26c24531057a8a4c44687d12e27c418578ce2a44d93321a354239462c626632d870c32563543d857226bb97f65c50c28caf32e12e9886893629e2b8a4afe64d4b25e12d1429894f15b13cae94515221430d4b17e5cc58c86823d394c4a692d14d354354d11311e4575490b0b5a3454f08f0dc5d5432bc272b78214c328a31563262658a58a798631417e57a8a238a08c5a8a9f8b19311934fd1351c0ce5785098625c524b0a5a5b45682bd6344c4fd4510d1e4524504c32be97857d494ac1325799629ea18a29431474c4968a4aee2742bccb07961c2bd1321c314898c32a4a5)
(br 150
(k 7 18 0x24a5856314b51c292a589e1ec5852b14b244b48af94750c2c2b88aca5632c5a9494fc3c8136c194709f55c55ca38ca5294312213128c5f9432e65249ea565c5450750d1075284a30a327cbb85091609a4f49128a11e142518fa2564c4b514720c2d47f30c4cc5b84b827d5929a9594104fb9aaf8c30c52cc314b555c2d84b88d22c27e4b90e2be4fc4597e2668b82cc9720d131450695845493d0b094250c9f1a22c2344d50912045a89e9c62fcaf)
(br 180
(k 7 24 0x10d2d4af2260afb325f87d2b260cb6891222338a49062964f8a594a122b9898aca32c8f84498617e2628696e226c38a7857a264fcac8e35042bc89a2e0af434a494b22e354b695955c4c42de28e58d872ae15c44d710a26145fa822e25b87d1065dc9784fa628696113a38ca1)
(k 8 21 0x14521c21d3913e20c4b8a28a12b229a51c9993f2b224421c15d5730cad1c631415ea29472fc14aab9970bf15eb18a325d4b05a8af1225c428cc305aa8a564a497f0fa47cab8cea592b1324d8578972922fe4fd4713e4ad130c512e2f29288f12551c6893d29211e16a8989725e50c998b2986226a4a1a12551559025d132842854b28e2a440959272a78629c628e25ca58659c620c4f92b25e4cc9f97e14521a2a4488d13065787f2664f45349714652a8223e15e21c9f94b2ca4ac6597e9885781e57121a2fc688a515727eaf84397f60c50d4d092a925c462ab21224c82fc8728e98a9644c95aee09f2844cc9fa261470a25095e1869c8bc94a1d45049997e28213a5aab215e26c5f85a90e25cb090d4c4434992dc1394f4b18c5514354166664af0faa289b1164c4298cb2f65f89d14b20cb989ca6615e8996f12223d17)))))
(br 139
(k 7 29 0x28a1393144e8d50775144391324626c9392e23c4489ba622ac49caf13558468925157284564bf859a7253c25c47ade12e89846ac62729384b965222918a296a33c3c8a1156568629651d22d63a4ad14a27a4587f16223cab93107f4949387493a44c968a11564a4b08d55c419e458b729e4dc5984e4748cf2465cc68a9658c928b114a4bc9732e1fc8f9312265846a8a111e2ac5f88720c2d41fc8f28a5846a8a115633c8f8ad28ca3933)
(br 153
(k 8 34 0x2b41570b8aae53462ad235541055ca5505290fa2d2c984fb2a13e4c93b2928985f9634bc27651ca6857a8658cb995b2caafade2be5ccb498725eb684b92f2442d4c309f47c5053911353c16e9d91f0af55c4f88730e51d4b26e09f0b593ebf9472fc6193917f28e5a96349c0d253527312634b189715757cb295d2724ed31019ccc949584b989f29ea39271754a43c80de59465889186938c3a8e4f87d534294b9852498a8e3542246927a5b4672825f8988a6a4e4b8b294d0fa5d49395a07d2da9389128252cc68972fe584b982b42489729e284459a7186245272952f26e2ca74a4629a18a2c66596549c2b5710ee57c27644aae634214b70794949b9c2869350bf1d49692b)
(br 150
(k 6 27 0x3449e8c516e5bc9887b256264528c317e21c5088f4fc578aba764d46a95925227eb894f0629c2634ac8af24a27c898d1444a392f)
(br 134
(br 147
(br 156
(k 3 4 0x12922c92963)
(br 145
(k 8 23 0x5b4c18c1a86292a293e14903ca925a4589126bd7f336544b28e119e56859545146189594651892d45a4cb276b88709492fe6284f94566458c56af2222514910913543852f17119513b1e4b2a9a2646a8912942a22b85694927a5d49f09f624348c326e4ec244d51369489d85299628456826d952ca714c184d9422b4629775241943e834877196528c53529780ee2ab2aba8a5a522ca69cba8d4a9234e5a8c52146649e9652440cea687d0bf2bc558910b528c136a4a5e1a4a18c51426a8b2a8a2fa22c569655e547)
(k 8 25 0xad0ab32c4d89d9422bcab8d5312296a1848a5228688857b464bc32c9d8a12225b4ab8ad2fc2fc5a5472b63382b450c9109f0fc579561ec338cf60c112122494d498914a459312ba4ed4308b1115ad6304319d370cf2b61065753b25e4b81712ac9b9165bc3394717e33c3f93b50c530132b2a76534bbac63543d92f3124a47303b8a125266d4b22258c348af03c8992ac46911142124a286932c4d92f28c22250c5294f24a234b296b0ce9b93127a514bc92f29a51cc30912ae5a4398bf2ea53458ca389f4bc5a4c314b50c5751113b6a4c496a24a2c6a59752ae5a4978a7a9aa4913)))
(br 87
(k 8 25 0x14b13b25257450488ae29b8b8ada246bf8264b494d296246a099b0f2b7aee2524dc52c16d435dd4f0338d548cb48c31795147494916f4a49b95b0a350c5bd7b24aa384dca12dc3a5570a32861cc9486311e53cab0568d52920f652ca188b584dda8e5dc3596d2fc2b4bf9c21662fe69cb08cb37e354a7a461ac970bb8a3a929d8bba82384cb891891ade9b891a9e2b6ab925286b18a38b528a2c26a8cb11e1e4a49a704f50cae9971234dc5b89724a55d310bf16a53c48923057d4107f48c4311e0a697eab8e6356438bf8735cc1223b91617e2381dd6f13219c928b6a385ccab90a4f8ae8bf2decf8cb92e14951c9294d2e65fc5bd1132e53cb495758c1d2a08ababa1cc5a9a717e5589d94323e5a4d392310e65d7b08911e12e5097b2dd1314114d4ed39)
(k 8 27 0xae8a113132d230c35bc889391c214a4ecd295d13b5c4359ab3065bccd87f12f276354cd8992ca2845a96127a574749224c4bf89ba7214a4ec7087f3065bc8b13e4a4a3aae50c8f85e4428a11aa4bd4724a5b4c395716e5cc57cb792e28c48c9f06713b5245252f1565bcab94d2e2a2825cad2e258ce10a49574bca093d2e22b5691470a348cc309d96a51d390b19c29b8519d20e125c91a522465dc97a860992845b84c97f2d4ab93914650c59a3ea58244a7ae258d13)))
(br 151
(k 4 12 0x7094923e6a43e8a1514958a2a7e58c618d1)
(br 156
(k 5 18 0xe12ae2da515370af26c3155909952458d4f16e14695941276644bb88718622468927)
(br 175
(k 5 25 0x4ec4f92529a4a49a94f2465794b2565945293115b4fc358cf13747c4394712e04ba26a2a822c46a8c3)
(br 90
(k 6 25 0x24e224a196f29e1dc9595927651c3a523102276629111c626a388a11114f438cbf13b584a5862a6e4c4518d5)
(k 8 27 0x974f523185159514948792ca5694124a344a489d8e30e32c20852acc1aae44461a7e2763b89e89daae354a29872924a4989352861dd6f0d3aae5bc9893530e574a189b58c25caf44c27e2ad1321c2ae8996e05998a152514514892d23149495a7088b16330ca48d131a9b82bd3718661ca094f2fe21c9894d26a1fc9195727c4443a5231132ac5049113e32d271231373061fc7188f1aa112a292913750425d4913e634594b596929a1cc9498d2fe1fc61ade344a193f4448317110649ca1827c579568994b0b79c29ba3e15624638cbe95932a35462a7e1375b489a22294a289f24a4c4a10e92ba4f46293129253492a8e1112ae89857ac63a46896128624e4ed2512552ca489f09fa46156898993843f9371362949897e1862fc4fcb192544c4d8a51c251498a560c5384939250e12b4a3))))))))))
(br 104
(k 8 34 0x24e4a4af8a916e1fcad89392e2ac5a9792ca51ca88890b50529ae4dc388570d74bc4bd1d0ab99e2254325c1c49f0a51ae45824cd728e4dc4f8cf4ec24c678bd28c33c8ea0e142224b74342a2938ab23a9a84cd0d47c4cc9a82451d284a48bd16e5343987d1362ac328852a24eca38b51374f48f92d23424e1fc368851272752919e3a89984ed33594558912fa1d4a69270d758c9aa320bd4d5310658e613e49c6595f2924b91925a89812e4b45b93b28247ca699e56ca3a262fc5584b51f1fc948d49452d4aa93327a9f88e889a5a2f5173a45792518a35485911)
(br 116
(br 134
(k 8 30 0x19e6b8958fe2349caae5b45f9432f622ca389ea0e21435d2f2ee16a4dc0aa44947129574ba92d10a21c4f8ab17e204509650872345685f94a14a2fc4685f24c22ccf2bc2d59347c15e274d758c2745e94128a5dc678b70cf2bc970388af2d4b914312b27a35d3713d16e51a3a1074745aad602dc972748ea7a4ec5792f52c196b69430fe4ec0a127a2b48d474558892c63b95b25628c8f8504569752ba4b4a59514ecaf0b757c0a521cafa3e5a8428af25c23eb28ab2ea2d45f8cb2aa58c958972864d80bf4dd6d2b64ec3f89b474958b72ee194af95116a47d5712329618ca692f11f1c48c84499e14a4284bca529a498ab951232b18b2a6e17a21c498792caa085296e2045b44652f554282b6825a5e624b194b1262b42d45faa29489ba3a6b8b085fa6e5249592f19e554a1a8e9986b85cc968c927651d1f1575744b96314a554af2d633d13)
(br 153
(k 1 1 0x11f)
(br 103
(k 5 19 0x14223a14510a37a4e52c5ca824c426d1914a116b58c917e838532762bc9f913)
(k 8 30 0x4dc5684b42f4d7122384a4a7a2e50714a0b75bc50c4fd2d0ea2529b9231c22a424c5c88127e26e2849d246938509412345bc9f8b752c2f82dd290aa5f8949172950709d20e978708a52f51d1290b709393d22e5f4c896d274274750872344587d25a8e8650bd214274a50be525071fc1ae56aa206ba0e49c35c5528a1aea987d1221ec4988709b3244f8bf11725e54c419433464dca5a5232c9d1562945c93b2d42f49497714a4c54729a0932d53512d2d257c4088d0b52747089f97a24e498cb04d52741cb715620e988b914a4dc5f93b29a8f830a9a8cb0ee26c2749f1928f84b49f2b4ae9552c62944990712d25c27d1d44c11d4fc5a9770d7274c791f2c6838b724e1dc4392f17e7185bca092911f325132a64c4bb8a28ad2fe32ca48b92da5dca9aae554b193b28e23e5052709a294b28e325652c5f92f27a15a38d1d2bc58c5792714a2f519))))
(br 113
(br 106
(br 131
(k 7 27 0xa092335a52c3c9452c22ac929191255f45a85b93ab2861aae9392d1370268fa1c4508b292250d2716f464a28c525c29e4b90617f25d5528e1423244e82849b86f30c970fe23425c9389d2dc1d4b50509ae4c8c507f49426e619251221bc3f89b18a2d45c92624e55a7e24e16e6b8be24e978a586ba7e4651f051d9124a2343794b0be2dc971450ea458871565dc8f0c91574fd13)
(br 133
(k 7 27 0xa39452ba48c9a9291321bc3f88f28626c5b92b27a19c4193910e24a2e4bc857a5e5bc9591f0fe24aab9ae0bf2e53f16123261847d252ae4e4958b5172938a594324a4e44e8b727e51c9394d256a785852727e89853cab92b2266b93f25e47c92849d252cc5a9920af2d4a3)
(br 150
(k 4 15 0xd74646195b564a196326e4ec5194527a22c4b925)
(k 8 27 0x27e534aa88d14d56448d47192514be8832b64dc15e8f97d4bc2de5643ca3e56c998b512b2dd272c61425cc5589b1264649d89908d091a4e50454a7a4d41f4c31195344f5390b6578c50f2232418c911f2d449c5a893a825acb984ca725fa26192464c989391f2fcbe92f26e4e525013516e2a461ade4e4af47c2fd234f4978b19452aa1bc8d24e888888a0a7a6145a8a0af258444cc925e2269b85045aa264ecb08c94cc9d0d707d0a0a7a4dcaca4e15e998a913616c2bc4f5272344cc6507d1e426cc5127266558c30af24e5a88344c9288fa5eae88885f8c929e48c57893a7217e4688311e5e4aa86ba324d42e454ae62ae62893a2215e998ab92226d132ca4bc8b028ea6a3220d1f27e5644e9572fa50c9595d0b55544f54f26a5dcb194511922c2caa6a4e56c9b92552c2ca26c6b8870f232499a325744fd3d1221aeaa92525223c4e94631a444aa9572ba20c97))))
(br 98
(br 131
(k 8 30 0x21c11104f2a6498cb25209e4da6ea7855aba23ca392e0de5084b8e60e45c8a30fe8e94506f35c2e519047d5d35c4e96d1564e49908f16525c9c9472de4bd23028cd72e557032d6d08c196b892913c3b92f0fe48cad8cf1720e4328a128247cab96a11a9285cc931572ac2d8b916627e5196309a2dc3b8cf2464bc8f9c208e9564a43a8872461cc2792e35c8c88f17226cc791116e33d130e11ae2ae384ab29625e918438ee63c29eb29421728f87d22223437a498e12ae26a8891f1424bc6795a13d25c654a12de63c97877222b18569132d453c21d6127a52c5b53f14f1342d4772ba1444a4a111a0f291a3a46527)
(br 107
(k 8 27 0x20424e9195d12527a8992e1dc428508bf24c2851f0a123c48c9b9362223689ea3228651c9784baae1dc3f93b0fa4949593713d47d4b07909744d3309709724c428328ba0fa3c8abaaa2323684195212e4d888a66232479622262265f92327465ca588f2ae2144d89a9424dcaa87911f09755d131c24ccad17223e13a4cca124a1dcb99112dc55424c9da824f44c8852de58cad9330bf5cc9b8a12c250ca592b1c24e49792729e48cb2a7e15d4645692b12e5191d)
(k 8 30 0x47c9591110b0f255c9d87f0e61dcbf1564dd270a3a4e23e4dc4445089912651c1552b49ca2850a461fcb597e27e51d6327617e17e4f5390bf51c4dc4dcbf4ac5044192628e4dc751412b2534495552b465d2355c2b4b189327e2841f51f2ac2e65f8be32c14293936898948bf52c44c8f9112e44e4a3a6613d49ca28ab28c2fc47d274640fe5c92b4bc12e4645b88b25642c51a7e4cca592325e47850c23e39a269388990e145445372aa4642da24c8c8b911e2aca292b44ccb12717e3f88591928c555570ad2264fc8c9572c64bca292b4eccf11909727258ca192f2ae4ec3ba4e2dce111124e5551d)))
(br 90
(k 8 34 0x12d256a682754d44c2b5372462aa9c870a8615e4645ba5e0c3554969771c228cb1a0e12e20e5cd3f25a48c41cb289d19e5092f1724ec5f92b1232bd1d0b715513f51cbe96d2723245691d2ca9a94325e1554fd070b752c4dd2b5842e42e4aaada3848996155c5dc8e94b28655c9192f25a4dd330568a12ae50c8f84d41c89979276465270a59650be1fc3d8ab10626c3799d29e5a49c98f0134af42d4114633c1c8b713a3243b94349c50451d2d26a2749c91309333c3b9430fe24e5b8a31925551f27613b49d1914529e26c5b8bf13a38442d272aa6849da5e14d44c568a32fa24e4e94b1c250c4d8b725e4b4b2a7e4dc0fa4b87f136384978ad1964b4678b907d47d070671062fc70893a0e15e8988b09b25c44c751924e4b11194cd25)
(br 140
(k 1 0 0x0)
(br 162
(k 2 3 0x24e16507)
(br 91
(k 4 7 0x10718c4793f25a5b44fd13)
(br 150
(k 7 31 0x9184b82349487919258c4b8831222c4428b927e32c12e7088317267a164d55724612f42cbf0d721c2e4a089726a614a193d51c42ca326e55425c3796b106234c18ab19e8385793722261822c94a0e21c919830f62fc6792b03aa0e51a3a04b93f5b494a0e30cba9853061eca08910ca5e441cd727a2e49292f28e47ca68cf15e4ad4f27656933)
(br 166
(k 7 28 0xe111e5ccb595d2d22ac64895aae58c172a090b44cac93b14f50c51889a664bc6654727e9289791321444d612ea226aa85fa6a092a22938a7a1623e1888faca5bc4955519622244cb59550d7504949352725bc6591617e97826d254fc444a312723e5bc9c8970ea4bcb49b52a24a4aa95e5d56d08d284ad)
(k 8 30 0x504a5a4e10b47d572c650caa893a6e26c49cc92561924b847ccf1272822bd5726a11e3a88714318c42c791114acb49372aa6b843a8e22215742d4b4bc2fc4f423488a8262cc78c31362bd2744c5c46498313625d3f05497e44c6594f2ae3849c96528e4bcb1864a7e9d844d272ac42c709461924d426d3f25e51c1d54f15744c49ccf1964dc5c8c30971111112ca5749c92f10a93935059564c910e22cd741c44c9a8b92563846b5274cc070aaa10a4d8c19274d42c89494233cad155192b18148e21fc1661164d8910fe4b8e12a250ca38d714f2da9f845b5629ece8c319e63c2969fa4e9e84293532c5545093d28c22c9f9721115b45c93d09732c6791a83850965584959330cf0cb4fd131232bc48cd294b27250c979752ca4fc2e5272fd1d)))))))))
(br 134
(br 147
(br 133
(k 7 28 0x49aca0c5214388690e61fc3ea9223435cb916628c2fcaf0af5c42945252532432c830c50c55251d089252324ad0c50ad23583062a9217f2eaa497e4884693d29e15a428a3262514ba8c96745152b08516228c9284995a32cbd0cb1ae52d8f0cb14a27c9d0a510ab585f89728a5c46b9631162c448ca50cb28c5c83295a60c25e4b97a13e53cc51454ad070c51722cc2bc930af2b42947f13a41d57)
(k 8 24 0x918b70379074f48e9ae50c1124653d192568a497e27a579251724bc2142fd570bf32cce98f15b2329d8528fe14aca88e91a50c5982c4d749427a4ea9214a24c598b9256474474ad2bc25c568ca15a2fd230af09726e1e46f2864949587d15a2ac518a51665e8378b313e1fce192b27617ca18a51722bc899250f24645f96e99813a5e8a31261dc9e907554a48ab2862c49d84495e29e07a44883292428658fe09d194b31552e444cbf08515510a5e9852864ec578bf2dc2c4d190710a1e413a658ca2b45c94a948bca8a2761691e48996e5e41264fa9214d6952924a16e9189d929226b18a30664b724aab93d1725957113b17e958ad0588f22fc1dc5f89a2944643c92644c4ec32a521995952535c2e4429432522a29192f41c25e2c4399ae2329987b11a5a4b58b323a44c0f283a521ae9194332cc5))
(br 131
(k 8 24 0x16211d544aa8a5292a09112ca4c4b5859a7a54c23d4317e49422c9787316652417a568b90c527c598928e6294524b106b92eaba16282a88a894317a56d3708e98a544cb52cc18588418b352c528771fc959290971572c4928b725652c4f92f23a18a88862a5228a1554908d08d19662a160aa8aa4e9291a42345151113d5542c8c51624485297a5186b0b595f52ca99431162a6928850972fe55cc798b1364dc6188f1465dd410d70be1dc3f9112a65549b88f53c52d2b252498cf)
(br 107
(br 171
(k 8 25 0x5f84491632c519254cc0c94509e14616e146398650892825f8814cc4e8379722b41325fa261462798a13a09b4cc8b2f415a2749b09e858a50ad0712c40c95d27a17a4486514a1fcaf0b732e2943987916218c918bf34a23c4184f018c931ccc98bf13a23cad2c66784cd3b1a92765e433d512960bc2789d86e44c5bcbf0de1460b599136628498cf2b45447d0a52745e45a49d146348528cf22c13a448b12f410a20c895f426c6284d97e1f52510b2222c49791d28a5d4919372265544295124a2fcbe84497aa4858852a46224224ad2bc97)
(br 69
(k 7 22 0x2b4214c52529795f52c679892ea494c387f2a260c9e9110c61555348585c54b29a18c518568da5242bc568e625a5944e8bd2145c4a786d5d41962f56d1462e45f87d15a1ac578895542751d0c54952f16f2ca5544b92510a60c8893d5743fa662a64181ec8524cb1913)
(k 8 30 0xd4ac61cc2bca3025c48a5e6296504fa5eba86d0432bc5c89795a2dc1c49b062a5e0f4810fa2f425e6291215eaf85e94f5541cc568a317a888568c517a1ccbe951222428ae8712aa49a6618a4cc2bc9988518644d6f093694588a52ba9b83c88f2aa294c78bd2b661cbb95f15e6a42b99d2fe32c12e978ad17a2664288e9960ccb116e60c959372fa5449e89352c33c1dcc50fa2b46489328261ca89630994452509728a5943e88514b49449829e999930fa23c4f89b2e69786322654c41833294b197d2a285864c4cd3b28a9797519e25e0c5106978c928a9d8c321624c959135bc4cd9f13b19c18a97aee61c17a979455ec0f55f0c50cc5bd3710a2dc514732a258c9d1111554cc7f)))
(br 177
(k 6 26 0x28623439825d434ccd388317e23c2a29b89ba824ec1997d11e42c55d232be4ac5f9132eedb88b1775744dd6b0b7916a684b8fe679250ce64c5194b)
(br 81
(k 5 21 0x1eaba16cc50d22bcb70b71fc26e6293e1346586297218a4484e8fa1cc5e88d15a23c85893)
(br 51
(k 7 30 0x99899a4a2f44894934e20c2f92e0b288928699ae21b452d2d10a694a295517a48ca4aee18a2146b04cd3b2dd290851fc5953731630d2f0cf08925c4ccbf29250c418c911e1fcbf92b226ab98306291d2dc6483993e296c58cb16614a918ad17a1364e87f17712952cba9112be5ac6595715a2f44e87f2869d92b18644d6f15742c27d5106f4f415715a5545c88512e4dd2f12f4a48913b1ac2f8a50fe5f45b95127a57893)
(k 8 32 0x2fe2469b9492fa534b595b3165dc399732a624c3f96527a19e9d90b1322cc898ab8a78bf28618ab781e9722c42ae9b91929a4ecad0ca29e5299e32c12e1e4cf444399254cc1e426ccf13c17a9992215a1cc5f91e11326e2cc5292e524b996530654c8594129a32c9d88b24a1fc9f0c524a55cb594313630d4b15729664867a562aeaf827c2e40aa1944b842912aa8c92529b95a12e528999434945b99e12e8587f162244478b32962f45f95e14a1725b9250c30b9475292ee2b40770f22fcb74745684d19662826c9498a418aa8ad92e478c91250ad3525245c97f17e5549285599217c2e4589162865b8648fe998ad9066785f8ab95a8592b0bf11a294428cf09711a2b45c89b0fe4a473085274a18c311642c4193e13a50c52cb898a9b844867aae30c15a678914cc1c92909499e52894a9612225c8e92b2c4244528fe19e9b8b72bd2f)))))))
(br 142
(br 98
(k 8 26 0xbb87945c448cf10a5a420caa8792d25b8ad14935c44d5316225e5582d244a225253706f2da0ee9ca0e085143524b287f14355c9c9a312f645172560e28385f89a27a9d8b305acb99430f68b92e19c3f8b132c41c7310754c33c83865a7654d3709499e5c82693727c17c33c2dc8917e42c9719626e4e5071721351116d1174a4a493d2564ec9795308b5543f93735d4b08896e22232c498ad2baaa85ba2e26e18c4e9ae1341728b8f220ebf8aa8893065049e92d2760dc9c89327c0ee5bad616b53c3989b2564ec4f92f25a9489491742ca313708d44444d572a62521e4448cb1721cc2f8a342c97a660b52aa12e8ba522525f9a90b22aa3c8c2ade2b65584b9390ea2fc97aae2dec888b92f2722ac42a922724a4aba6e4ec32c32c42a0e5c85188b93a2e49189f1564dc359332dd27)
(br 86
(k 8 30 0xb485880ea9b94518b5052725626ca193d4a44f54b049252148591292a555169644468c92721624a56d09711427a4996a2aa988b919e1451434a458ab64e44e53719612f16215ea190714333d4b07113a9385f4a955c2a420992515550b209b85312662c9e9410ea41d292ae11e67aaa44839b2258c32467a621462bc214932e51704f84492e26ca894d2ee24c4dd430ce4acc9891a5e2a2a593b33c838bf08928d110b51575d4a092d0e627ab292325616a51853cb945c12e5aa8a29e9385792717a32ca092d28a6152942c65c319293222ca9b92f2aa4c53303a8bf1564b89d92d33d13)
(k 8 24 0x41d4b10a5149b9171862dcab82c53326c498ab0d728c44c9b87d28a2ac9489325c2ae859661ae25c2e49349c25c32c13d28c4789735cc68aa33c3785490a2dc296838b72cc1dd31224b682cc691d444c9b13d2d412e1492d49d91335c25cb306a1542483a8de32444a7a12e6583a91e2147d02d5312aa2cc948e22253314512741c35c9994623c45d5511226c4288b96e2624cc55d5533cb927433c45d311494443b93d156578598b291713d42c4f52913a3a84488a2ac1f4cb10b2144a49b1292dc324aa93d5142bc5b8932d4bd)))
(br 146
(br 98
(k 8 31 0x1aeab84453f1390f2224589772b2674ae89b24c59a0e52435ccb19e27e9689fa9a0cb41c2cd114bc55c6b9461dc28d2b12f2ca9d81f54b08b55d1f05f8932864ac8fa9658c4bd572264ec52c5aa2225e23eab96613e5690212e2b4978b30fe4fd1707d0da5b82154109693d52cb19b74442b451a2e4ac5b5991072b2ab89c9ae47d371490bf42c8398f33a6648f96515927aa093b29a44d2705fa7e15a938cf23e5749694d1274ec418518974444456309744cab0b525a58c8c8792aa5749393925644c85a6616e25a6b91f0d745c4fd0713f4e44bc8b94d0524689d93320eae93708d23e9389393f11624c528fa16e35cae93728cb9)
(br 94
(k 7 29 0x8f8569261e4aa8b32bc514892562c4b6864a9a4c4ac963282057aae85a5e4ec3b9132322a69f82bd6345c25d07058aaa4448392b19635d370b12321c4a311f16235c3585f2fa1bc3b8a52c622ca18a30e21f4418cb20e44c4ba4e1111626ba6615e558b7)
(br 90
(k 8 25 0x2fd271264ac4d8bd9ae58c22c6b89320eab82bcb90ca0e626c4d12e1f47f286057aaea2a5e0af55c8fa5a14549c6b0d724e99a162fa8993f0418c947c5195d13e216838d29ae1324b84d8a31f51116e23e49d3b11f11f2e46b8831164fc5190712e1f43b8a29550932b4bf16e575171112ac2864452f27e4ec4b51923e27a25c24cbf45c4cd1316e41c54c770b915725c8308c95a5599e20e2ac0e6978bf2b620c5b90727a8c8a4afa1369c9630734ec2fd1324e45cb102bccf45c6b9532ae19e888b324e4cd37)
(br 82
(k 7 24 0x3a8b8a7a5951723e4ac2a68f8b92ba2b43a97b3064acb195b0ee8388393d2c4a684b8b944c4fcab1172bc0cf5954b2f65cc318ab2ae9788fa4e28c4bc6b95d24e2c49e91323e99825a464a4a8a14c9591307f4cc358930ae2ae5c9ae27c398bf0459432e6a5a2e12e838839462ae5885793947c1945c8b10fa93a162c641c8f88b9394f537)
(k 8 32 0x4445786d4c68a5aca1a4bc8771124f42a4c933244d111112ac4458b0ab534468b125e4e4a999e0678e66952f12f2e49c96327a8c858a8215b444a09792a6a28052a593f0e615eb188333c8997b45c4cc4494d17e664a28b318324ca08514971022a42e49345ca9aa205951752c989510564f49d8c31174dc6cd3f29a26e2e53910a1cc3b97314b54c329332bc89a3e1624fc2a43b8b9a2e8f86522c25c47d2f0b125e9fa0e22213941c8c9625182c58b1721d46b88126e2bca293b22e93844852c5488f8cb49cb188529a464a18aba5aa295e22e5f8938c60a327c47a0e24e2cc9317109341d530499632bc4f90719630c4d9170c62c6939ae12658c6b0632a69984596213325e579170a62fc8386310623c8f99e20e1469791723249c9712744d0b)))))
(br 150
(br 98
(k 8 23 0x1ae9f9171061c4658b72da524979191431191190a48b9110b955c55c8111922220cb752c28a6b8b91564a4468cf22e1d44190a2ae1f86b93f1ac1ae32d4b0b255cad22c2522de42d331334fcb198b28a20c3f9ae4ecb58e608b45d1f10b10b2529994f22eae8889492ae3b88b85691135c1f85baba4cc2647314b27c95897a322ac859461ae1ae5bc8b8cf13a2ad3f44c52c444a34dc29a444b58832ae898410e24bc6a43892f45c4dc4194d2ae1c48b8412522aca2ab222611758d5752417e888cf2920b49f0791432ae54c65ac68586591746422e9488ba3254cb6871065a7e8589e93a2acb8894a262aa518b6a6e55cad0732225049d94515342c3c8b113f4a44a4a311153c164a492f4dc4a54b35c97)
(k 8 32 0xdb99e60cad8a338a66c408ab16e5acd494d2d5192c64f4ab9232824dc9482ae679292d51706b96a4a45c8e216a27a6b89125e4e81629789b10a524ad95126e4a4d727c16f4649893d35c8b98d42c45c979372aa29489ae22aa4a45e8464b54bd1f1574ac19eb794b11a16a3e8594444cc26689a7e1ae338770974dc5194b09e93a8b89b9172ea55ca085909a1c49894d14a5788b96d1021cc519332565344e8b92ae0b95b4d742c1552bc930ee4dc9486b29a44d1f09d10b35d2f14b0d64ac4991f4641728b9231a942c3b8972d24f44fd191114cc1dc9d11e23255845c9e8822e52914b15955c97aa622e8f89490605485925c948b90971cd1114a5d42bd2f1064ac5b5332a647c98a6e29a27e8896b44ccf13d22627e9489494a2aa5b54b05933c2fd1f0490a442889a6612e12e6b8a319e45d192c4ad))
(br 98
(br 162
(br 147
(k 6 17 0x10b2fc12628d5714b32c5554914335c32cb945c45c4e96e4bc4f885a3e2ae2ca55c6594b28217cbbb264dc32d232562325c8a7a5e50d0715b2325449e91f4ec5fcb294f1964ac1064f87f47cab9512525c54d)
(k 8 25 0x1066784d97219e49855c5fa2211a1069c99105f2442ae9c93d246a495b08558c214bf12f4dc2757f45c2941d4b341c9715609ca164f442d1f2222cd070974bcbb93b26e5349f055d4f1061dc22d071074bc2259111725e4a57f2da2764f8529574dc22e8385116aa892e1914442d94f0ee19cbf2b49589189c9432e654c9788ca164ac9b94d10b55c4a48b892a58568ea754df84e5174ec2149b8e612e3f87712f444a89ae09b25c4f8b52824bc234cf2ae4dc2e86d0cf2748f82357f18d58c27ccb41c27ac692f26e504abb4a13e274d7091214224b291f09a4dc1493d2525692b0d712e5ac9da32216a689490b25e534a192319e1fc14883b565cc8f8838b24dc5c93b292b6a7e22e0764e8a6a324f41f8770da5b816a234571ec6589909724c15c7706d2dc2dc3793a27e558524d729625eab8e627e13757d1107f4bc9589fade524a693b0ee4f89f9174644448b93f42ca3))
(k 8 29 0x5f8ab4fd1113f0971ae4985b3161fc810ab48cb494912332ca093b0ab47c44447d5333c3b89996e10b4fca597741c1d452c6796b07555c52d5303a222248cb25c8f83d8be19e5b9692ba266a093b4dc52c8f9652de5049d9334643125dcaf95d1ae5e4a484ba464ec5688896e9b94d23242ca30970a0a0e5245b8812725592b21635c9da4e0cb2925885fa3e292d194327626c2d4d1a221632d53f17952c35c8391f42c4fd2b08fada26eb19272b612628c712e61dc898cb1629ca5214b2ca66cba92330e2c4bd95b2be544338cb4dc458ad2ba1dc50d272822864e4899ae29e8f98d0b292e4e5710975dc5ad3b2ae8b815a3d8891664b83b96e22ea088d13f2ca57c958772821bc5188b27c53c9ba6616a39837a4e2ca4a4d708313e5595313909327c27d2926e33c32cd716e8384a5272924acab89493f41c678771394cc9d91747c47c58c5a8cb4a4198a342c9d))
(k 8 24 0x3795a52c2521d87d1292b45484794642c9705692e558888e622c0ea5686526e1ac5895e2aa898b28b3276535191071265293305695e8f855ca186d1522943e9332e258c5892b1945690726c49c3b8891924cc5891f32c2524b82da8589a17ca495e1ac6353f08915a5885894329a55d2706b26c55c4a49329455d331774dcd707d07d26cb515720e45c4d8e20cb35c19c971662449587516a2949991f1464e84492b0ea2a4358af1464cc8f8a516a464b7))))))))))))))),
(br 132
(br 90
(br 118
(br 98
(br 141
(br 135
(k 8 28 0x139111554ab8a11774343189aa2616e9d92e4cc8f811f10ac19b30a5a224d4a2ae69e844a82b296b26616e35d532a232ab08e315344c2825194257c69c65cab0a2a7855a7616eab85c8a127611c8989911225c4894f0ce49a7e09322e5542a8a311a4b8ab0931a45c8a793b13d5dc53d2114f2aa8e8aa94b0b953d67177504870850fe26a43a2627a53cc789aaae4f8438489261a4cb83f91228c9c8b943434e484c396f2664ec872a68f96605bcc194b28a38c3b98f32e2c57725c28a824cc9e9732a247c3185cd110871a5444c98a5a7a515834fc5ac752a62aa4849911155c156bb9573265cd3511145d2b055d35544a095f2c236a25d3b0912645053916e26a2765b94210e0a3285414ac1dc4286b32e2dcb797317328426a509464e4711132c507)
(br 165
(br 107
(k 6 22 0x59ca30cf24433cb703b885504c49592c654c988cb3260dcaa9512ac28cb90792c420c398b12a6508959312ae3a83a8449462dc50a5e0cf4bc4bc1dac621ca18a9ade2c65588f9064c8a7a2e12e4c50b)
(br 92
(k 6 14 0x4bc4f9070b333c319170338a31143985b21c264e309f16685865a7619e21ca70b30ce1fc3989919e27c8d08716655c9384fa5614653a3e14e276ab91f22e20e6789f16632cab)
(br 85
(k 5 13 0x11220c4e4388790631444c8372aa234730aaa221e4ab85f0420dc4b0a927c748b1)
(br 57
(k 7 29 0x1731461d4548892a65849d86328a57d6320e4fd9713d4e44ed310ee106508988f24342a4b090d262ec871a3e55c2645496f1c61464387904c9c64fcb714125e8fa560972229589110e27ebf86d13f4f43c88b2764348f8a90be1c6b4848a0e33dad0830ea4f89f88d13247c6789d90765c4f9572cc26aa887913e47c5093913b2ae4e48fa625141969aaa6122b0898a16564245111d214212e889b52a555)
(k 8 31 0x26213d2560bc2d8752445092e54c198389661e4838e911f2a42985d0448ae14cc18790872dccb09c9661d47f0912344584b8850b7276285070aa3a4a705ba7e29c3c93122e41c29c7f2c40972442c85d2561d49795332c3c84394e328418b32560761948714241c2988b0fe124244cb26414e2dc912a60e2548331326788882cd652160b6889222a4748b114220c9f0751960ea548a128c12e4888920e33c0daaa9461e44b1c605490e0a90ca438fe18c2f88d1d222421c99092598a10ee06d18c8b04596302c719960cc4ecb196e14e2580f4858432621d4b70ee29c8b8870672cc8309f1062c665a4e08920c65a561352a23a96523e27c4fcb10961442c54122210a7483a94220e33c719521112a46728c21c4289f0f228c1fc992161b42b8e913f0571b4b10872242444c88708a678888a11962dc2b09f14633c1d4b32a42dce316c69)))))
(br 170
(br 57
(k 8 22 0x3a8510aa1264f59112a6c49923e5142856133a142ba828a3a13541c8e89511a1044c87923e4f4a9850ac22e859a1614235c54c8598932c9d8ab0cb20c284a30690f25b84baae47c93a622be5d44b98950428c4b8992a428c36895a629c85b89f14608b1a49d89f26432c950b913eb0821d35106504318b70d25091f0511642e46d13d2a447c98a721428e8e23a42a4458831261d424c5f12e1dc28ca101d32c468b30ca06513e4b88d19b2a4910955a42a42885f0ca2449916e3a511)
(br 147
(k 7 22 0x13b2a64c4458d714e4744689f1460a12b224c46b622441941949f2a6564c393911a4caca13132d6907116461467b3a2825584b8a30d261c511392a44d43a46955c25c2553120e588a1a3e02f20c4ac870a633c33c6930e47c504772f22d28e83a8ca4e49d9434442849f8cf0ab32c4fcb127647cab89309887634834a0e3a46d)
(k 8 27 0x16642c4989f2a427c9720e32c870ee2dc4693509f2c41662dc46a2241c588ae0548761524d44a97f28a50c8f94f276bb89f21c8386d0ee5083491126441c4c89f0cb0e22644d4b70b24b81c44f8a70ec658590f44593924413248ad20a912e32d3f0ee53cb996922e6b81643892e234288a30f23a40c86d1072c46b89216513e1748593b14e312a096d3821228888d2c24e421c4f88d1ae4a8838b7272cc883962122ab92e132348588da98823e5189929e55c199172be4ec8395222c14644d2b0d62645388b11a4ec3b89329e4b99e0524d44581d0625a421c5d09227c839610724e425cb10930920c84b8b1264348591d21e4368ca20e284e304a93510621cc287935c10e8895241c5993b1261fc7495606d4443391727629c1589f0e9146599851222842a4cf0ee22265969262264b9)))
(br 147
(k 6 23 0x15610a614bf9752862ac3b93f12e2856523e0a35945956d29e54d2b0baacada91d0cf4e42ac5113d156658c2a62095b06c289115254cb197544416cb113d4ec5a4e9)
(br 183
(k 7 24 0x2c24fd2b2a66dc4fd7726650c5dd1117353c2da95a3e4ec33c83ac60f2c88e912b2ca988c3a7a19e8688893b2c28e88893e35e33ca995f16641c558c3a2247d6b03ca3a1344f96b55c33c9594f23e19e559312ee2e69f888aa650c4fc8335c4acb18ab2a61334acb999157c9896113f2a68889fa3a0cf35d5712b47c6d4b297d2ea53d3b12b3a597)
(k 8 26 0xa34fcd72a4598b716255c2242148895229ca195716641cab043952338c184fc2acd76dcabb0a1529e854a0e2c49792e25641d1d1574d412e658a71162344991d2e61e42aca90cf2845c8214971652a49a8b9126438b28ce1424192f028ac254caca3eb680cf2ddb725c9110705b84890e41c348b1284719632a29591f2aeaf8bb81c4519522e4cf16641c5b93e1734f44f51d22653c8f95f27e6153b01c4a347cb195317232c594ab2ea474a78548a311a25c5b8ab1774d46bada23e9d858ca799b5b50716250c88a720b21123388323a5a44e50714e55c4e42153b25c658b11722724885b93e60d0d12b30e55ce905d1611854456527632d31))))))
(br 113
(k 6 22 0x2820ce4e44f98f1662ee4593333e4ec42a3e25ca8865a421968e8ab91d2e452cc30a141c8989c94349c588bf)
(br 134
(k 7 26 0x2441324f88908551c56d6334e4ec988cf1269785043c94f27a5bca489327632d5b19e162d09772a225c489314e427a65a3a12123a266679772764493112e5bcb712f059a3ea093b50c2c4bf18107355d071072ee56c9992f1ae474938cf1424c5170338b315627c9a95116e9c8972822b6938bf126244288a130a24e4ecb08990712769a8b327a1861b89d89a52d0713945c90a1e13243d13)
(br 92
(br 135
(k 8 26 0xab857d3d444a28388a317c8594729613d55d270714ec2c83396620e9a8859320874ac6d22e4cc276276b0846ab62ac53cb341cc893d2aa1b453c2cd07276194469390a91c4b792713288a5a13f0ca49c41c954449a82892210c36861a764cc444b30c44e4b092b051a7e4993526645c3c89922428296a2622209ca3a5193325a504134712969fa9215308956c9da2249ca389faae164444a292d2aa254b6ae21340f2a08710b255c4113d4ac4446d13927c2649147c5ac9c85185194127ca991d27683888ae62a6489331dc12a838959520e622c7129220ea589928449ce9)
(br 147
(br 197
(k 7 23 0x39a0e35c5b49690723a4aca315361c24dad09309c28c3510732c32c6d2d22623c96b2261965b4988a11224ed41096946146558711321b489a7e1222646588b126678272a7a6233d050d71111d446855a0e1bc898992d24484893f19635c4ac672d21563b95b0991966788b2daaa8594459530ba1fc9d94b41c144a31d22aca7)
(k 8 23 0xab0fe00c9d98709933cad89d8cf1144ac4f8ce2e23b88ea0e032115691352241797909912612a338a31d232c28cc310727c5b09a96d2aca089111a146618a713e33d0512d0a88e2838a78cf20e22426237887156a0a222aa41ca4a7219615288a0a30a0314455526433c265074bc27ce91491413a5695f417c4c86d23a224a095728e4f4b4858cab32c979331d229e55d07037a82414aa81bca317c659470ae4bc28c9f14e1b432ccf11114283aa6cd84487511a22c488d715327c8b84689f2646794709f18697851a663a4a1a9614944456c14d532264bc7489894650d4f1391262ad2b09fa22544615311b42ac4c8989464bc4acc31446853d12f27eb4851cab0ab28c9a96925e3b84986f11a2445493d1324489ea0ed38888a7029956254b6951122224d7aa65040b6a983894e0b66795b66c4458310e22245841c5b58c0fe55a864cc0b64c92630c12a5589318665865ad23a56f))
(k 8 25 0x6189f8cb22c22c9511a55ca387719e186978b314e27c4bc990871324984caa60b315629d3f08732ca3ac63a44b422c558932a43689513e4ac244548e61144d4a0a3a1e4b4a0e0cb47c47c5986d26a4144690e1dc968cf0e251c5489f1d229697a6619e4bc838ab23a2cd1708b42c1264752b1112a44c89f1314b4a19352d251c2f8b31112622829c8772ae1330cea096928e55c3a9122cc4c89f47c4751713f4bc2248e95f12d1b45087529e4d4a994713225a979310f245cb4a0e0438992aa5ac9f23e22427cb311f4bc9f89f9868883a94210eb3882a662a64bcd70438a12ae59c59a3e27d4114e27e2ccb8a8e4d421d1752c1311662247321c2387713e859460a71fc1fd071ae4cca395513e3a513)))
(br 85
(br 107
(k 8 22 0xa4a3e13928d2721e1b4428a91c40da2a4a30970a9224938e60dc214cf08918c2a42113f5a42652d10688828ca91061b42d94b0f25bc3102fa825549687502f8a2a1e448cf12a18c36a221e4510a09632e627d1128e52c4187948427e1dca32560864b96208924e9f88528258cab89f296a1893821ca29468893525a51c28d3928624e90a6211229650c4296321e4e4a32dc10f56c9391220c98a2e2ae0564b94344c28c4c8cf0e61435044c90a226b189711f52c52d170a943c3c84fc8908a33c1285b11a474969172dc8b)
(k 8 27 0x28ca18518ea4c443d650b32145b8548ae21e7488788523428ccb0088b711617442a221143c88d0820cb4fc8e92d2aa1442e8631c444c41d0f3a421474aa203f19628c3195b2ee5d4ab8510ee51c892261743ca424c40b6888cb2a22cc6787f2623a8e60b643c4282de9f85121e448959d239a960e91c45993e26211a8792708b20e0c47494324e17c0591322244844996258288a91d22c8388224a306632c46895444248370c64b42589f2260e628caa89f22e4ec898b60311c45d0ee1645b88525c1043b88308505122221e3b86613c9a859166a985550727233c989352c62cc2c88524247c9f264108b1))
(br 162
(br 116
(k 2 3 0x14687911)
(br 88
(k 5 14 0x26221e6b9432961dc5f8a713e06d1468892e12e3385f9174bc4842da7622283851)
(k 8 26 0xd71072a650c8592f296518bf03791261825cb72662fc3f8c310a55c838504a308789718cb70a321c2dc7511141c4454b2242fc8b12119c73036885282694a32920c4838d211d25c418851640508ea8390b28c1e92f04212f28c672665bc19c692861642b88324c35c438c30c30de398b712647424d2d08ea222249a8212e25447505b9072848b8b2112ba835ca112624824c4492e2b9961074743996f28e21428ccf2ea124619660d25382e87327c25cba94b2344d4b08428a10852cc8592b22614ca196d26229cc489f4842488b0d22c2998288b20fe56c9894b1164cc9785319e19c1646592e16e8989f13521e839551cc9105191f0a322428c14d1f25eb089da9220e9e89fa268892b09792b41c350a35540bc5d26654832c911529c80cf174a3196508510a94e4a48508a948424251ae21425b88d0a15d4a8931039b122487f14e24479)))
(k 8 29 0x3798627c468b70da2149a94928e07141c5249aa76214a102ca7a5249920a2225249aa960e29c85b8cb22413e8399e272998b309509949c6796d1124149994726a4ed31093971444c493d2be51c1c50f3762cc99859ac296812e2a57726a504339464ccad8792d251c59a1625a74828d4b4bc34e9396121e2cc44a3e19e4c44a8a120e43d5709d92e164349352662761749a895266504c4a624e441ca90a0a0e244510511c443c3f16624e978598a347c6b50505f1e449ccf1d226849883a4e2dc41d0f25e3a5130828914443c90f15220ca38711663a44c4a793215c4b4d70b344c2652f26633c24c6bcc194633c9796d2263a52704990b44459a3e24e41c518829ae57cc309aa3a47c9792d0a10e2488792e23a44d4992dd3f)))))))
(br 101
(br 165
(br 107
(br 139
(k 7 25 0x16516f2365985099e49c1664895626c2acaf06928c2ca5ca2a0d23c85ca1a16674857932149232284c59ad0e2644cb971594084b9336514515351224842bcab25649c2691b0f24489991524e62c3a86f0bd26c13ccf1432dc8d8b34bc1dc454a307710c8f8832365bc5085796e1bcb1)
(br 151
(k 7 19 0x11f22c9996115928ca48891724c44082d6b08b9256c299b0732cc2683716e6785085ca9a2cd2d08c99f33c5b89b0ae2fe99aa611617c8a9312569f8749312322b29990d25c23e508e9172a284588332e2cc4ba3606f2e44e8b709e2044d91b2a60b70cc49c9b1021123b83b8b6136378e609e598868a9a620dc9702b916b582988b4fc5108b24e51543)
(br 141
(k 7 24 0x2cca68bd08628cb889d0ea0845585c85189a274cf14310e1a48a8f21129885710212126acb8cf262584a10ce961464a883fae62a69c9272fa3068a895326594b38a9a7a146958cea6253ca1a7e2a24c4868b90ea2caa98ab0a247c3c8810ae0aeb09715545dc5189891f1462cc41921116199432644641d53f24e4e46455529a1e4b0ab20ce2845187f15e5889389ea9e5bc5bd732b2454bc96723e172a189ea5658433d311972cd8f)
(br 147
(k 6 24 0x14d64c4c4968b8a3e1fc589412ce524298af0ae26c9a89699726aeb877256a9867b5614f33d6314d30c2a64e85f22a2445e8950ee2e44b9c716230c5789b4cc534c7a1a50c58d5b)
(k 8 31 0x1e40848689519b4f4b2b02a6975133584a49451334b45357112d564585c32728f81cc5789994233c284a32725c4b0a3e5454111f2c2454b993128a41543051aae47ca19612de9582e2a688119e264b905751466d212b20f2a186913a434c491613d5049584d22a4649c9616b408b146c0a9a4acd699716633ca986e098a328289d21a454a692e050a624e44a93d0b94b45b89b13a2ac47d0d06550c2bc992ae6242bc5196233c8aa9a25c95aaa186081505332a626c4195720a1dc9e8cf08928cac82e5194e41e4851332728a85851f07f54c8c95f33656498a1a1491124e51f50c28cab28a25d6b1190a3455351155dc28a2e4a353cb3870d1f0e60cc0d82707e62cac8ab15e10cad8970a697225c3493160cc48a099e54c5895f2ee4d53f)))))
(br 149
(br 116
(k 4 12 0x2242aca98e62fc9f8b11332dc3394517253c54d27)
(br 44
(k 7 24 0x46c979574c42184b93f0e2bc8a799e45c9383c8692323f85317e24e3186504925454d1f08923e5b8529c617ea180d4af8ad93220c7320a5848f82b88638c20ccf17345c22e3997e18ca194224e5c8448a12622943c86326c54cc30bf12e45c988cf29e30c939431312dd33)
(k 8 27 0x4b91215b1cc3f8158ae10c388852662941a4cf2842986316e47c284870b730c454e30872e4172518430c61945b87f1dc2249a84497245c439560a292e4487f10a1dc438ab1864d84488c9610fe14a678c32845f88f850ac230c83ade254274544a12825b44a8c311220eb092f1272fd310a9a62294a88c32425049a92722e1d53d0690b293a3068d8b719554c54c9b28461aaa12e18358497942a285bcac9125588b92712e254650a138c8305716e30c8d96226220c42851a4e186274a88950ae4385c88726c49c9997e0a094a3996e12a238c08e308e4b88c8b945c670a31771fca09572de0f4418bf0ae4cc1fd2718638c55a8614212e2f44089d15623e2ac4522e8d8378a110c93893ab618c20ccf0fe38c18c8f9720de2854325e24e588c303992e2e429a6612e3b89389726c91)))
(br 156
(br 116
(k 2 3 0x4cc5892f)
(br 44
(k 7 19 0x4c91b08ca0e4889d91b4c4a0867a5e50c4ec97a920488fe8d92f17e5350d12f4b433c59a2e1175bc9b07f17345c2195e30c694989c625ead8868352b653cbf9672a64c5330cf1c68f85584ca2e2bc8d94f11b41c22d3f0ce30cb9)
(k 8 29 0x29a8d9352ce10c4593b2862fcac92d0734bc2b88da2e47c224a195928c5bd0d0731fc2ac9b18650415343454c772be53d1b22e1129e91125a4c45bd3b09708c2cccf10d4bc50445a3e23e2dcc32440feb99172a615cb194f1562fc4d8a323e30cb1041a367188fab62364f4114b92a656caf0b922e1dc9e95326299828846d07166b784d51b33c9784708714655cb911b564968b7a8621a8b84b8b313a5542390d2861fc4d8ae20ead88d9c612f4353312f14615d1f16727a28cc31d4464245612921dc4b8b71655349995713d5144d89d11f2e42745199e27a9888ca1a22e4658916754c47c8aa8256c6188d9c62fc6049f95527657c4d8b1262434a98a30cf6fcad8e341c67)))
(br 170
(br 116
(k 4 7 0x24e0ea594589454cc8893f)
(br 58
(k 7 22 0x2e52713d55c6c56f27e1630cf2851b1272e44d8c32b616499a6253c4cc34a863025bd59157514a48bc9830ce66cad96f16f4d4998c34648a92d2220b324e36e98a9a24eba84596e14d49c992221362dcc388b10e3395747c1149a9732ae524c096b2e20cca895b24e07146c19ec29534ec6929a142142288ae3368889e9535bc4346713145496a0e172444b09451464ec9393323e43517)
(k 8 24 0x28c9a90d2de16c4d87f1c48889510221c8b8c3086886a3e4d93112a0e28a8a28d222a8d88d88b294b107113a45c228572222549706914a09e22c570de264618b116e1623f8348a533c7194202e8b71a421ca10b22951b2a65f4b889d9021191664cd352645594513b162869751190fe4344394522a66cc4ac212e284108712e22cd110a511f21cb288111f54c8686f05d1023f8ba9112c42c2a99562288f9c60a146c8f92722a1dcac8988b21191a5172e23129a8992224f4cf0b088a4548b855aa65c8b88b0a761c4339571664d449c8730c91)))
(br 139
(k 4 15 0x248688128a2c43b93d1721d49391b0d228c6791f)
(br 177
(k 8 30 0x4c441c284cf28c328430ae37e8685898619e5994311559c1cc868a51021e90625e37945067a0e4348b3062ac6fd1b0cf2dc4385984b4a117e2c49fa0e4359710d38c49c1fd310834649e82ba0e106869831560fe8d88d9c64b8399192422cc8696529e4d45596128a4b44c8e323650c43875186b882844ed071bf1592f467a5e2b2cb98310732e8d94320c46ce31862c89098521a4d4bb84653b67ca79492222369880bc831d4a18bf1c61fcc09152d670ca28cf27e4b56f17256c28a4b85e81fc4d21c4086f1561e452a362dc0d89ea420974c44199e2224f42051917293888850a825649f8c628220e9d8cf29e1728c898a425644315f166a195b1311ad50c4d9192b653c9f96b4d425c4194316e444678b91669783494114a5ac4d9752c256c2cc9896b14a9d85dd3b41c908939ab4bc5849d4341fc5b96221a618909c63a491)
(k 7 27 0x5fa1a5cca48652ae4b4bb9451622748a9430bf2dcb393b14949c49d4f2c22cc888b915602dc630a217425c8117a2542cca5504ac9111d24889986610d1dca68810ca4d455899a4e1fc8f8bf13641c518712c41562944c92113a2cc408951d24889388120e2ac5f89b0e2534519620cc830ae24e61849cc326a3a949302b8886a7a24e43849ca0898a0e50c8f8b30e959c5c49710e4449110724e54c8f8b12b248441aca284a694925e4f53f)))))))
(br 130
(k 8 27 0x89282444909312c61e445c679632a2534a09112841d4b90d722ea197b2320e655d1f0445311112845c8c316150455c9927a262859434acbd85087545c19c67a3e2be8c86b95e5188ba762de4588b98127a53c54d190716b4cb8988f230cb18a52864b48f9452822722642ae98972564a99452ea504454e92869595104ba6247cb191914a2cc6794d284165214cc25c830448b92b6106a1a624ec2fd412da62c14d2ca544d785b2861d4aba625091f04b9952fa56c9697710a2949a9752b250a56142b68af0ee5c41c43a8af13624c398bd172294b68852ea4498754c4ac262a99ae56cac97f17e8c84492b0ce9120d7224a183f906889570b24d42e8752da62435ca79892ee5054d2a29884ac8946450d8b2ac50c5045ca569e84e8b930e6bc4b9ad16504b12aa995662c4c4bd0b94f42fd812a229ea09354e40e62ee0fc331262da408a51421fc2696354c99041aa650c4589b1264f4a78b93a527)
(br 140
(br 141
(br 107
(k 7 25 0xcf284504c188b3269f93d1122c45786f1561624c8b79652c6488518ce2624b893ab214153d211595cc54c54c972aa2dea0857162594429752c65353514126a8a8a795335647c64c9926a9c8c18a9ade53c4c5631324552b1410b9b06b794f4cc12e2bc5bade326a998f2fe2e6bb91f42c28458cb99275652f)
(br 149
(k 6 18 0xe6051a82bb8b725cba88909729416e9c99e30a4295113149cc98a0a662eea78d29332de64ca79274fc2ee97a2a27249cc988522a5951f)
(br 156
(k 7 22 0x1531321d49790b0ae1bc349c730e2e62045c8910952c41bc8b21649893ac64cc19ca30cf2cc5d4978498916b4971411ad12a4886f2aa122388489622685192725e20c458b30ae5dd9b0a9a4e244af16318c264499411722ca5046793d2441a527093172584558ea15c871ad13155419d3f2c61535bcb99062de218678c647cb7)
(k 8 28 0x2b25082e89aac604a142b7a762429e8268254c410c5e8951e458c1290216e8f9060e621c3b0831329385093521628c8397f282cd84856f2144d51515510eb889d807a4e44858c398872843b8349025048a84108628cb888b12a2249307f1461dc22ca52c449c2249390b266b189719c264af0a12e458464c2cac992e3497521609521a54ce499d37267c40aaa5b49e885a625d5951515645448516f6448f91510b484c489f9ad0b62c647d6f2162f4bf93b242a08a095327a64c2d90d49c18d4fcaf96916f264d6933554ba99110a4848a9594d457cbb8bba822aa9a95914f61c42d2116f41c7552710b47c9dae220e11293962488d291524e1e52f))))
(br 134
(k 7 18 0x9d84bca512f454678b30b347c4bc930ee23e5ac8711f25e58c9c95b1669d8aaa3a0b9474b8867aa24e44c96f2be524c48b145c2c5314cc838ad92f040a5e998b7a7658c339211624c416d9b09cada5f82647523a558b690613b5c45284ba66264b193924420c284b11221d48b8cf2f422e9c9ae45527)
(br 92
(k 7 21 0x8a83990e1ae9c94d31626283841ca356c9d8284d722c27622d3f5dc4ac43ade0e62b8439772bc4cc1bc8722a2545289b1264745f8571224bd0b09314123a5acab15e28c2bc3f96f11664d772c669c5052b11d4cc58d3b0672fc1d48713315c4e5071864bd2706b94604754c35cab49c4cd0b20e3b85ccb7a66272af90729a216a795b1274ac5189ca5e47517)
(br 85
(k 6 16 0x15312e4888914609325d5b16e58c588d70a34ac57a7e09125c20d5315919353c7309b23e4c4b10751222c4af0751ae5182c44b87f0c61cc4a92122a20cb1a9a4ca4e2de8b8e9)
(br 169
(k 8 27 0xd72a22549d89b13f41c41c930911bc20cb78cf2be3b82452721657ca886f06617aa094d19e4b84b8a6a4e19c8e85725624c618a52c62a29997509141da912712217a4c4971d427eb197123a5549d92b10a35c8f9070f21dcb70ada66748a095e0968832f44ac9335a256cc9491271644ac3b1221229a81b92a5fc9712726c5784492f35c4bd3f1862cc35cafa3e25e2bcb721613f24c9389aade838b0a3a5084985093f1cc2586b0a628c8f8859ae12acd8b1083244528c313f1bc25c5b1072cc47ccd95e20e1069390b5ec2d64992f27247c4bcb30971bd330971af49c604d72164ac1ae93a5e2da5343c89514a41c9e89321449c9161425cb98cf1124bc9886b2f216c418af0de57c858ee272504ba8bd93f33ea68999664f48f93b5bc4c4c089518615c598b194242cb091d25647c998674b481)
(k 6 22 0x45c95848a725bc5289daaa6b4b899b13f6246184b8b79aea08679555d465d2d1694742768b99756ca684cc5094f2b68b95e0d745c9694d14a61c9913f5dc4ec97ac60a356d07))))))
(br 150
(br 116
(k 4 9 0x25c4fc245272749e94509d4cc57893a2e27e504ab)
(br 92
(k 8 21 0x8588f8af10e10e2fd0b26a33d3908e23e2b89c9161dc9d91d13f4bc2bd6709ca22839331392568b8438aba1612642d1712b4e43f8b0a7e53c4ad531172164893b0368d74fca78572a64ec678b34444fd630cf10e45c8890b4745cc45d5f22c4fd2f08e9314cc7713b0b3445071cc58456d1104aa2235c9994942c8b94d26a23e5254119b22c4cd2f05941d151530198ea102504838b221cab27a282a184443361c488a09712aa4451d22e0b22bd3b1534bc50c3391725e5f85f85b30d27)
(k 8 26 0x9f92e5842164b89b54c4594108a20e47c8b92b0734cc54c9710a2a69384086612e49d1d25e2a6a084c8e26042647907324c9510b5241d4a309a15c644e328a1210ea4bc972a6074312444970970ea408444751063f84589735d451171214ac42d110b747c4890712b20ea08909864bc4bc2052158c45c979162147306ba16244af0a1a162a66b9460d715ea9917604534aa93b2862aa578cf25e938b08a32925ec319810852bc6552715522e998c4a7e24267a3a22e2bc3a8b78712fa938aaa2227e29ea694323e22c389062224886b8b330c4ad070af2ca54c939334ec0745348152449c4ba5e2aa4c4c08bf12228c59a1613325c9794322228c25d3f30249d1d27413aa484ad49286474a2aa69a88e89720e7194213a534599792c6584a192b24212a8b8a31411fc4ac8f8b30ca24c67915264a495612a15e47c811261d45593b22e4849384d0ae5153d)))
(br 160
(br 116
(k 3 5 0x2e42e527133434578b3)
(br 92
(k 8 26 0x13f2ae27e8884ad3f13f58c2b8bf2ce19c3b92f2be1668389b13f2bca688da1a2b635d3315527eab82449333d3909c8e31422cc6b84306e1563fa3656c459430a18b68f895a7610e998438ab0ee27843a16236ab88f8ae0b6339670ab2562cc4d8a52b655d071392fd6f13913147c10e5592233c5288fa3a1aea493513142c1fc8face292838a6a5e8a854c17d432aca485594a2c64d8a1116156518b7986272998408ab14626c528871264f499a9a3169d89e89ea9a4fc1b4c32864cc5351519e2955512b13b62c4482f26633c4397b2fd27)
(br 134
(k 7 22 0x10e1dc9113b272ab843ace2ae4583b87a272258abac623e9e93511511546cd711f1ae518af8ab4c40fe2c5154bc1c62951b27653458cb12624bcb39060af10619cb16042aa9c95f34a21c528aaa764bd07133048ac245455471a724c51b29a4b88d84cd555bca11812364e51d0d734a33ca495b0a147c5195730247521)
(br 80
(k 8 32 0x16f12b27605d25c4d8cf1461fc499832864195b23e57ca89610aaa4e35d3f54c458a995e2a6ab8988b08572043797317e25d3316f5949a8889222624ad0b25e2c612720eaa8ba2624fc99ac2286328aaabe21417421c2be33d5525d6f10a1ad5bca89352ea5556d4ac1cc2bd275ec53449c429ad12a4d4958b335c9d8bd0de16624c4593133c2155f12b15f16133ca6aaa30653467a624ec9707f12e0ae4388541da50b708e4cca185b14a33c378931464ac33c204d71312f45b907276224972ae2184443892e2549387f10a10a2d8d712733c9d8b08b292e1ac3c87f33a4d4839752225e86f2451b039a3e2444b84ba362d68593b0934bc9a8c3959126724b992f2ea41c9da562fcaba8a11b4ac8f88338c9089d8a1a4e8e85ec8e92b54d81)
(br 162
(k 3 4 0x14d5bcb092b)
(br 113
(k 5 16 0x11f0324fc259531464d4c08832624ac4b84f22a4844ad49)
(br 142
(k 5 12 0x2155334a24e8d858cb15541c5150895b42088a8b217d18b674ab524b0939)
(br 156
(k 4 8 0x570e6584888b329a2be388ab)
(br 192
(k 5 13 0x2ca958b1ad61ac5795727650c5986bb1641caa823e2da939ae4ec83893a564fc9a91245553)
(k 8 28 0x19e624b296718650c9d9332c2b791f2224884f07349c2451529a122b889b0da22c2b8a31070b12621a4a885893b24e4bd3d0b24ac378790b12dc499a529a15e2ba3622a5592a0d765cb592f24e4280ac9112628cb088511625c529210b112e95902156a488d93520e2942c60ee3193f3462951b14d54c9d9752662fd272422b24c4a990727e95846c55a7a484b898b25c6149ea2211f20e59c989ad1462bc88a7ab082ad852be2fc4b86baa666435cb191b29a1752ac6312b584b3865d1b15ea99114f44f4a9a6a122194d69612ce4d4408b18c6b68c2ae2b7824c1e55349cb096d2662a65bc49d2b47c8592f12b4849aa9213f2ac0823885b1634444b8bf4c432a2a2ae27e4b88a9562769398b13f54c20c591675b45844d0b319446c8509f8bf1244c53b35a39818d1b1354fc125152e222cb69672445347925489))))))))))
(br 170
(br 116
(k 5 20 0x93a5626cb394f2b657c49d3d2a2584ab8a9a662ca2864ea2e29a9c8a9a8a2ac9a8589354349d8b3)
(br 92
(br 85
(k 6 20 0x40846c810e65943896327e4c8952a21ae488938d755c8a8afa221bc4384d88f86b21c4a8e308610221c93474256b292711d28d1709fa4e4d424d531362cca68791324c4c096f2723f858d2709b1fc57)
(k 8 24 0x7f13624c3393525627e45820428c8742c35d53163286ad8228ce24c47ca68fe22c46c228be2662b855d3130c30c8589526a54cab8d74fc126b287f13215ccf4e42169597e47442c05e37a2e23a9f90d095a7e2bc45a220c9a7e3798513a17c578678b619c535171c654c3b95746c4c48e91b11c2362d89314a30c9f95310eb78379170950b2524c88ca2bc1bc9b0b60aeb78e347c2664580ec6d2bc4986f12b4442949b0814743317d23a54c618a8a1647c4d92b1c6c388b97e3989585197712a1322456527e1463c8b3aa62c2a68de23e4ac4889b0b30cca8b0e2624aca99570e22cc4c8cf16c2229597e2624ccaf45430e6b82d8ea4f49589319e1865f8a509326461d170a54ec114910c3a2221a5f97112227e618812ea2951d11d26d27))
(br 134
(k 8 27 0x4d49d85088e92e22e4c8671ae2724894d4cc614c30e32c45cd0711d2ee2c4a896b2b24d49cb2654c14d57d332b6b782cd3950cb187193310624c439752f24e427234e8eb6e60cbca76564e089daa620e5896929a0cf4e5b10839974ec1b9873065b46bb262c654d6f1772de35c9c88303547458b56272d284e4910e2474ac935145284a898329a35c8b98718922e9996d1772bed596f05bd772f25f49992e624d891d29aab8e650c5351f09711d2457146c45cb88b89b12c250cb3a9a41ca8a2a0c8a0e5094d2a215c9c8b110726c5dcbf06528c4ecc30a12d69983aa862ea9e8ba86527a4ccb59692866251d028a0e564a1951122b68a189917e4eca68b118f41d5715b0b14751703bb0a4f4188bf2ee56c348511026a4b482932241c2c87512e106508508ab4746d0a10d24749e95133c5c44cd4d45527)
(br 80
(br 147
(k 7 23 0xcf0834ec54d314442c8af29e2546b94326654419441d812b26244a933262a6895a2e20e0ca4ac9d4d45246bb16256b684cc9755c5bca99221b154cbaa3a19153c41cb39594d4a889aa3a26a9d91746c2744389726c474bf)
(k 8 27 0x23e1fc1b43f88f888a9e5988b0d717c4d8a508114a5244393b23e1ae3295e1065b8e63020ca59a3a2de5f84c87538c29a1fc379752924748895f17e60424ca31cc45a0e23622c4d9451c65248e8a308d95f1cc45a0e0ca53caf2864ec4ad1117e1589d8d691d2629f89538262cac84c52b5bccc88891d5244d88ea661114acbe898a76564c596f2666654f098ac228c3593309a248b093312b55ccca8a25633c571535b41649111d2225846509d4d45794d12b10b2ca475331164ec9a89122220d170988c8a0e544c48c4aae9a895ae65d4b094529e23a64d3b21623a15762535194584178995644c54d0a7a625648b8b3116534a293b4451b12b0995844588314a27639975122604a689b38c97))
(br 162
(k 1 0 0x0)
(br 75
(k 7 32 0x9d0a22fc3587f0862cc258a50de21c3a8670870ec5795722e134168494c40712449589d0b30cc678670ea0b53109a10e42c3b8510e2248488768d821c95066535610c28490be144378751cc451462a64f4810492c28e812438a3624e398ca095244ac95615c498e3)
(k 8 30 0x13a1644d8b311635c4acab04d51b24e614b89112c221c248ab1cc189221d42564543a9329c9570a51142b8c307f2165884589b10e9981d8de07328c5989b1561563f8870de1584c97e0e6408838a988b89daa69393a20e49ca693f1332dd1b0632ac0da9395e262b08a3055a0e24c7308d96230c2d8bf1022bc5188327e604c596123a2ac430510ce2c43b90723a7181fc9393a22c8388ea561e485855aa60832560b6578ab2c4438791268d8a308b1462bc3f86d26410c618931cc144e34542740b6488e62acb32544ec3a842c3304aa36589ae27288840ac25242b84c8af27422c2f8e638c12d1d0b21941913124e00b2528e239a621164d44900e0ac328c31262c4579271c6488a3024a2a1649e8652642c41913457c418b09161bc438bf0ce2046187a26a1062ac58a4e1dcab95b2164ec4595f16e08b2753310e1bc1648597e0fe2b82c4a32044f)))))))
(k 5 14 0x418399614acb894515e4b8b920e22c9c85c88305ac594cc319433162c4419074e51713f272888e3)))))))
(br 103
(br 131
(k 8 23 0x14e1020d2508a913a55c4f94613a338348aa08b10a2dcaa89f0662a43fa965284093214289821a4ca4e5f8338b7232488868e62ac49ca587738c38c256a0895a5a38c4c8731312fc464ab14944458c710934ec16d4b097a5a44ca89350ba69c48969316474718ab2a6bca4e1dc49ca121a5c8508548e621ca291123a55c868e32cc0911652cc671568c8992e62f4ab92b0b3262534298990fe4e4890851dc4e50d05b038922599422dc2148b13938c294598a128c2e64e4b32aa1dc730b30e622c55877048a824989a91729a22c398931d42ca9da725c849d572725e4359550d228c55c7121a2a449ca127c0ee1225083c9125b5412d224e179654751b)
(br 91
(k 8 21 0x998d70bf2964ac969320894ac9712b13408946c7328e1e41cc31a1a4ac8e8572828c8a7047d3323a464a983b22e4ac2d92d2226b8214a59ae4645e86722a25caaa365182fc8911652844ca711648828c7320c2224383a843a3a52c2c91705046325c910be5bc6b879141146428a746c3b8832841aca992b12215ca285b2aa29c4b8519425483b84f45190d09e58ca4ae61ac1d9124b42986b9061469593b13f44c2f8a512e558a389710a28ca491323a20ca689597e4b4e3)
(br 136
(br 158
(k 7 18 0x4f89115244c2e52b23a35c4189312e28c28c52d452c62565593f22615735c9593b0ea4fc9ca362c6214570419029788d9721724856f0634748904f87315622c518e21a43b8931ae20c4b9455549685c97e1122ae52c8995f2e499)
(br 81
(k 7 29 0x66c4b98b24e2594909247c9785f1269594511621412b5549723e4bc329272b6414a28750be22c2092110a524969ae0d2419424e446c939310a0a36959712724483493a15546d1d041a62112a59551cc4f83489f2644c4ab)
(k 8 27 0xab09a0da524558ca0bf4c48f93b25625e4191312f16644cb782f93b312564a898d2fa5d48988527225c113595612851b11f2628aa824747102e51b17e388a605f9163887313e1134c51b021d4922497126338a4ad214b2e4990898e212e8d88528a4ecb49712c617e50b0a2d646cab91523a2fc498a493117ea5a4e15725c498a913e2444589d28a1344acb90a712b2e449a4e0e28fa0a1729682051b22613a9f8898b3264204771131665f86309920c538508b92924582e49f12728434845614498e09850ee18c910614a123a2443b8e2142a48ab17e20c3389325c23e4f89725a49c95893306b881a43389f1664ed1317e474969390e647c458932a41724c8a71161a4498a651555)))
(br 141
(k 8 30 0x12e282b994245454ac20b69e95f2261ac98919055d41284869312322447f0e64e44d446aaa0d72848b08519c1cd1f09938c1ccb911f29619c35d1908638c458429664742854127c1ae8f8a60d715225c3f8a52be448a984fa3e2cc992ac152a08a9a7a53854d550a14d48b88910e1144692f23a5044f8a724c27c5093310e1fc4b8b1aae2343491712738c4291d14e2e8388d70a708529610e8c93126a6b8751274348b94f12e0ce4acc697121a2ac3faae24eb495f2c6448a089647449c3a81a43185b1191d49735c121504452b24d48706908135c978890b6174a90a690e8f88b07517c5048b9212142a46f1551528e83aa1a0f21d55f284142348730a719c9311f27c5294607512e5a443932464938892ae474a08a711714e504a291d142554914ec35c488530ce45c9d88c8a51425988721a57c4354108929c3a8584a128cbd)
(br 66
(k 4 10 0x2824347192d2a22045f88712207528ca1)
(br 46
(k 7 24 0x2640a154ca30a31422349987f09711a1fc4185f1324cd610c6a5850a5a9784c9565bc1a54510e244718bf1391422fcb90b91194e4908570e6269050b92a64540da4ca32244549352a238c53aaa1392e4938771ae25c4585c9562a49094510629d3d)
(br 92
(k 6 14 0x11f11f4cc9f10e45c4e4bf09f44c71839a762669f8b304c43b92b2e69c9331669797110e122b195524c24ca1)
(br 72
(k 3 5 0x3288d24e13425c71)
(br 67
(k 4 10 0xd21348692725a2f42749917e5bc43545)
(k 8 31 0x292117434af919264690f216649c9d93f17e1dc7317a4b4a0824c59a922f44c8bf0be4b49d902296144ac91d06e27caa85988b9ae4c8a724e4b45654147c4644481cc4185b22e62c5e85f52c868599026b8570a349c4649710d57c47ca70971dc9d893282296a283b8f210d09758445d4528c2054116627c2f91d12609e4e85728414650a5a0e2284bf4bc0d74652f0ee2fc538538d7139504829132762f42b8772248a96f14c20c1a4e325a2ac3a89f1021c4508598a124e24ca30519126b839a9a44c7f0a312e2fc8694528222c5389f23a5284652f044814c8947cd70fe45437854c9920c0d26b84511a08c299150e2408bd25625ca30518d2458978b32fc25e2cc9916c17e9ca761029689988b22e1ac8f841a1a3b85f93e25e3c89314138c4e48c8932aa24ea594d25a2f41b9150ca538ce13211617c3a88d0d21424b84d0de1fc5e92d35c1cd1d13e1acaa8a717e0e21d8571c6164a9))))))))))
(br 97
(br 131
(k 8 26 0x5289d1221cc2e9a712a4642761345889114a9f851c9d0d650cb08e215c498a3a261722be4e8930ea55d6f09d1748b1412624f80de499722545088c8b6a98939c6282a2816c671dc5845f9190ee26c4f8b311954c851532862f450d9b0ce2325fa1a04b4934542196726a284b912d51c1d51d0e22144b44ea4e4f48c90d09355423a5091927a11ca90792541d4938962c411c2593f2244d9461465b843420d531194b46b12765c4b4b72de27c3564389f16e4f42dc8912a9584e96f44c5e8930b32ce5144e90d2ae5ac89889a4e4ac1264ac6f2c25159717e2aab78ce0b94ec869512ae274a29632d65bc464b7226a3824c1cca130221a19d274ec24c50b0612621849a722721c4938ea276a396f47446450824cb0a763992d11d5144f52b086926338b090d29a49c4fb2e17eb7816a8e1628988e90d26a5b4b792722c8500732848713e9589524ca394638d0f)
(br 147
(k 7 25 0x292a982255323a51c9c92d07526c4e52b0d74fc1b54b08943cb916228635ca11112720b91ae475112725bc8788293a4492d13955406328c8789b444b788317e2c44e8da1464a836836aa62fca11c42565c91d0ee20c588950e60da4e8a110f2fa5182625f8e220d3f0d44cd3d23213e51d69033afa1d46b88929a8a8a18a129643d0d050a2242821a5187f13658ca4919286a593d25a504418bf2769785c94320a2743491f2562f4428af2ae528e3)
(br 91
(k 8 33 0x9507314d0e64c50d2221dc4391227c1b83990d294224af2a613c0a588743caf2c642d4d2aa21a4f91d2264ac4d88312a2444ac4f22223ea189d0af4c41dd2f28415e5091d22258c8992b17c2bc5b09115e06a2fc9d0e68a88889d12a09d284af0e254c9e9194fc21610a87820cbf1cc8915e27c670989425b42249d1221342455510626c458952323c82158f2824fc8c842854c3a8e64491904610c17877286508a50509124c42250f4342748d1160ce4d88c90d1c41ae2344293f0e24545289f2aa398f213a4a90b28c0a547c22d331ae4750d15e4ac2544d9852ae4449f8af43c28ca12c413e21a9c95e4749593f0ce2fc3794313623a1f88338c10e5245f92f0964743893d1cc0891cd1f25e4755310f4aca1913089464224a522a254a9)
(br 87
(k 4 10 0x43c284858b30ce244719492148c913)
(br 59
(k 7 24 0x8902251f4354b10e444829552320a24a92d11550c329ae2944f80ea9c98b52c52c52d392568a824d1f1cc24d7126a41429a8aaaa11f535190931ae8689ca3a25e29a8fa225c83a828a2a1a4bd9332222544287926c1b413d31284a327611509e50c8c98b1121cc4d8a128c428e342cb7913)
(br 151
(k 6 23 0x112af94b2ae2be33896889654215190b98c65082855f69c4d8b335c4996730e13e18d4714d13c5347f10616728c6f17a2fc4753b)
(k 8 29 0x25622c47c95a1e56c5dd4b13a23e13943c4f9154ac0889729598322a13c5094d4fc4fc8c93d2624ac8293525aa59ae047d0f4447f0ea13c4d8a12b652d530bba7e57c43a861431d46f28c2fc87ade23e27c8789111208c278b30a31a427c6b2622845149b17a24c2d813e8f9ae4595f10f1bc5faae12b0d728d110a350c1f89592616c5e90d19c07a29a33a1e20d3b11f09fa9650cad93b25a88ace27e1460a34fd0f2de524b186b1420dc8a89526210e23a2210e2b9433160ceab8d705ca1ea28e342c4642c42a43a8b65645854321a42c8e8a147ca988aa5643d470a48a0889296a193528e6b8c38de2fa338a1a1611287849a1a54d33073044a924f41ccab92b22a27ca5aa64b511266146a183710f0be4ec3c93325424443902286b686ba8e0e63386ba1a4647190a2561166b89328a20d13)))))))
(br 95
(br 113
(k 2 3 0x434938a1)
(br 134
(k 8 29 0x19c8a89f26210f26a296c1a3245c5289f25e0cc4ec4293527227c4392f49d0713955c2c44305926228846893a963184c96615513293a8621e13260d2714c57c9790f4cc12e8b8a52e61443388708b41c4650f2dc13297a4213243c3b8692664e4498852042dc24d0f2841424288791725e4e4b713e24c298e60a11264c972262578a3890a9a25c8b8a091a15e188878822e4b49431622822bc9d85131264c4e92f28a524aa89912f2948b8b92a21a4464b111743d33033843a8e5acb4a4245c0ed5129e554a196625e43c99a7225e838a89414d46545248d35a624a287917221ca18732e6564bb89f2c24d497a2a7482822dc58a762e4b9a0e5548b96925e22e998af47410f10f10e554734cc4b8992dc178a71261fcb796324e20ca18811722bd13)
(br 92
(k 7 30 0x10b25e9c896a0e1432764c91351c50893a5647419c19c6325e42c95893a2624e3589b13e888838862f28784ec4390522e49c548fe1744e92f1122544d86f11a27c1344088d112898530464e4358590b61dcaa8e621e4984695e11a42c968a115e43d3310f1172bce9)
(br 140
(k 6 18 0xd243c8e85327218c5e87712621e4748510f44c25e83913312554a089f23a4b44687121e2143b8ce2bc95933)
(br 162
(k 8 24 0x8713e24c43ce90e925c44412e4287310e7486f14e27c528ca14c1d227cb6a1e3c839a662343a49d055ca123a4849e94d1d2444731074e4534b490752c8a9670a11211612ee21ca685f2d21acc29424448910a4b9432dc1d243c8894948483888a824cca88ce21e4455503491213a4d8a126a4845b96210643c999550b24f48b161044a1e839020bd2ae4e44688b2922c4b72229882764cd0f286504e92bc11125c4091221c4ace90731542f8a513614c2923991d2562c4850851fc1648b0e94cc46842a7a1a4a9)
(br 87
(k 4 8 0x2c4e908888d24e44caa8b127499)
(k 8 32 0x10f23a4c43288a97a5549682763f89710e12e1993128412d1313e2343b83f8b6534b592f0ce1424586314e4f4418598599134442cc951520fc358a50ee44888a861129c8e214241c8996d2921949e9391061fc5d0a611143c4586b2724f42c90a24c4bc99088895a42748510971c489879031a3a408584890ee59c9588112d554899352fa4e50f12b23a5549a93920e2056d11616e23a8885b9111c4298aa8ba0ce32a9220e27c5b93910619c9516d49c22c3b9112562f4969550671fc4988289596e2cc469550921744992e21c4fa6210f28412a348bd1429889313e256749620b68b23490f10642c4087116d3a41a84e53122a0fc9390f0aa0d43288104620c3baaa24c9908907341c7490f1265293a0a129e5249891d13e13114243d652724545288b0a21c43c8990458674c4748d22868591d13e1425896e2ce0b7225391312c57d1612549d08949c3a52f27a21533)))))))
(br 94
(br 134
(br 135
(k 7 16 0xaf09c9ae20c970a612a4984b8d72ac51844c8926c46ca505b8951362654d1462451f0bb9d22f8448a513251c8b84d30228ca88a111b3a4b316b29a2ccb193d0ab0852cd1b13560452a0e16647c22e999d2ad828cb11ae15e25c9914a28527)
(k 8 26 0x28225c2dc4b9630971328a85396651c49a5e50c50452c912ee29c598b122e57844a260a710a16c4395123e418ab15e1cc6b94726693816e5f45587f106a09ae2cc439511150b71ae4488315e58c5c4b32444984493a162538438b114b24479097204528a5810922988438a18a0966488b141c2cc9c93216e2cc7546c5084d49c87f504a794728656c8b8990824ec2f85451b1425989316e2bc5285ba6641c4d9d218346ca08b12b64c42c49b2e251c3a897a4e47c8a9460528ce51d6314718d4bc5894624c428b1a2e07941c29ca30e69c8939221225588389c94659893ade14b4e51f139162245330731314ccb709993212e939ae1625789793915b4ccc093b15e7480d2598af1260dcac9326b435d4116b41c5584e4952dc1325b8f210612a9c8731262684094e09735c57962166528449071d42c4a30b13a41265bc93ac629ca146d19))
(br 116
(k 7 28 0x11925649c4189b25e448a315e1a44c95b14e2542847910aa984b8ab4fc4acb109692b44d4511945c0da4fca1156a88349662d24fc878124892ae5dc878732761b5412a220c518a71512cc52c9990f0b35a44654129e4ac499420a12cc2bc890e62a4588828d8398972964e8a082649d94916e20ca596127a2ee958e6a99171625148d8b344426c8c855a821e41e4a141c2365089d0624f4a5)
(br 85
(k 8 26 0x46c570d629420a321549113a1fc368750ee0534732a51b13a0c4278af12e1224d8331394c422e4292a448136399772364490f25a49c5483984a96e2bc2f8a50da1ac43c489369e8770fe24c5104b9ae5884b88310e1cc65024c9546d4308f9492261aca191211b224b704aaa650caf13a24c4387f12e2364884aa2e49c96844a628882dc4a91935c3f8f204b8870f242a3653843d41075244b311b08a9224a82ca622e850d410ca444a48792622a458a0e20e408a3)
(br 140
(br 141
(k 8 26 0x1352842b8930b79322250b0d62549722a2949c8670822164893b06f09921c2244c92e564048a115343c1184cb52132498488ea1123f84394a28c2b96603fa5620ca69310d61a49724e5bc338592e24e48a8891ae1e54104887f2242149514a122988a113228d0709595928c8395204cab219cc79510d72849727647c5485720e24cb108391213b214839512c45289594253835c2250b1512725986926a454990428771128592212a938570b350412a319622945185894e5785bc8792f23e0bc4a8b19221dc9981f8d60d63184b8b666c6ad8d0ea1a520ca7933226294b1a562d2439425c40ee488ce12a538af14d0832a4988b18ce454538630a12642d8418da0ecd707328c0ce4a93d4e4b7)
(k 7 21 0x2850f2b2584338a325651c998af0fe214499270ca25459842caf019c6954c8b96b29a1cc5791f26642c519664ac1e4d707f29c28ca120449c10226d5309a24c9916e0418e6509460cea086b87316e42825c8115d2f0b09462dc539072a4284b1))
(br 80
(k 8 31 0xba51c1ccd713a49d310d74b44a83986a1948388114512f13a46c07346d3125a5bac635c8314541453429489aa68781945054525c1e9272965443f9812fa5252b097146248144a085d1023991124e674a18b320eba83994d06b4b42686520e43c4ad1b26426c3b82f12a47c4987f16621c40820443a561a4a30ae0228a3595410b6264b187723e4cc4887522e4c4a993b2225442654d2d224c59a360a0a36296a28e6204d712b0ea328888b74144cc518910ca1fc4193a14645c4c90720aa3ac215128ac483991152447d4d33a04928ca68d70ae41c4eac2bc845d310be2820a992e544b1a36b084f159534504a311717cb70830ea408b31612642dca5a9214b4c46503f9ae5855702f946a1898961166a3847d311061fc4b92727454d0514d43d6d)
(br 78
(k 6 24 0x6b86b9391329889522e1392dd052243a8831221fc4bd2711f1328d95121e10512a448834444e52d1311941669889921e24c3c88141c5884094e0ce2e8a3)
(br 150
(k 4 11 0x851310931cc6b8690f24545385712e2dd53)
(br 130
(k 6 17 0x5791124e1649992b10e28c9912251426c26cb70a9a6221c4999d31647caf2f228c528a99665b473139134538a9)
(br 81
(k 2 2 0x408b3)
(br 131
(k 6 24 0x13b15c910be49c4989b13110e4449386b226524b88a925624c2482144c4b32e6b186b0ea124a528e14c214912be1228785f10f26c4c91217416cb7)
(k 8 33 0x54d0f12e2c42dd310be57c1325e4329612b65042447316e4bc98a7a49c3ca222828a82825848996e1d43787724e6b87f0c620c9f8870b725c248b114a24c538b3122264a189500af505a50724d44381d4f420cb732659c8b9590872a43a85d43aa7a5849135cc68a516f29653c4c93122a49c258870b71cc58893a262a43c8a558c1aea5ae224c4fc528b12625395f46c1cc2486b90a2cca588aaa65e4a4a5e13135c810b751c15321651ca191723e4ccc0a7a236b09412b6a5888a622c28a93508d95b4f5450b75e493a722822228f93f05485735cb7111264bc888b02222409270a90394454943c14e25446c994c43a89121e1364bc10a4a8731662642dca746d3d03b50c264650992c41664f54b2043224c4d687925ea59492be56cc0927162505395b489)))))))))))
(br 75
(k 1 0 0x0)
(br 92
(br 116
(k 4 7 0x4f4af0da256508a311121c444ab)
(br 83
(k 6 18 0x28c8711a0cc454314440fd051412bc46d190a316c97851a5a28446d6f02da222b637a4e15e284978a0aa61343692d0b6a584595624e4ac9f)
(br 81
(k 8 24 0x8a88710f114474a10871d42e82983a87711621c430621c43c85d15249c9f046c508a925643d411fc2287323a1242e92a08888a4391d09c1fc1993124e4b42e63fa2a16c350329021c43b8888ea4c4548951423682986520a45c3388b0c61dc204a107f0ce18c950ba16c9895f0a1115650284a19275348e8fe1748793f11b16650c968ea19d530950a111446c7517c22c4fa5e13e2623f92f0650841c90f0811d49f8871664c82889f27421c4f8a90e618c3c85f13254cab07304507714129255c218052960c45788a289560e41dc319020e25053f022a22548188a095610e878b09430fc3b96947443c4d057863102558288ee0c4b289d09a44450c7f08452ca18a91d417c3b9320511dca0a5e03322a0581a8424ac8e85b14b0423a93316b1dc13888840a3eaf84d0f22824641884d09e318ad90e3383b822c8152c3c9712c64448d90f45c89)
(k 8 28 0x27c116285311ad46c2163689f2220dc4e8910422344448da6250caf03595eb4857c4f8e650d1313118c4384d4a592d26214c4895e1bc5085f10e5bc1b83306250c2683991a598a586f21e5aca187f11621c4f26449c5b08d93221e0892654d1cc4386311b5cc27d6328622c116888731d446c5b091132598398ae166a58432ac10c5995213e057554ab45416622c994bc0ab15c4e89525a2348e8e616c9996b2861fc5094b28e57c459570994bc2ccaf4fc08792f13957c3323e1349faa64c94123a1bc4685b11621c67))))
(br 138
(k 8 26 0x52c2923c844a8218ca320a0ee28d550a34644f84f0aba624583487113421d650830ec23e458ae0954cc5b11f2922824593f20a23e8c92b2ca50c8503b2a411a2a42d29888d47c890a9464b685b10a2ae1ac459172c218c42913434aa95113e3988f92f22e08293a4a91909a5142988322c4287326a2a4266ab955272464c7a1a4fc46922087306306589990ea0ec4f94d0e628cb88a946d1125a1412ae4494d27e45c958504710be28caa85d0dab28310a34449685b0ae071464a923a558969d22964648d845946444224a085723618c3595521a4b48e9562c450d870733a48581e4b116caf0275332328f8852164b45789514d15cb592b08b282519631d24441d8419622ac9b)
(br 152
(k 7 25 0x12a44c2b2321c422c54c9595625e86851a3644c8911b16c41829a121534a4a962893f0692a69793921a2968d83c8d61468284ea2620c8c9172242a622a22554968e613509e296b787120a448830a99564a84d21a4c810ea593a15f2248992d0de08c4f83b10e2364885b05720c7312a5082244aaae4bcb194327e2369c84f08928c8c84d2222842d82795e15c4e4a714b434418da1430a12754b0de20cb1)
(br 159
(k 8 26 0x732151f26a29c959564cc97869087916464a195746c1cc9787119c1d446c570be4cc3495e4484651b2da16c4591a088952449330b64e4578d62224c8398a328229ca896d54c10f4448928a4b42d8af2440ab22cb293525e29a5244691d20a4d49796512239890a7a44844932292a28899531228885b25a418579192c429d550af0ce22c19c890324a88992b3a42823a4969060515cc968232bc54c4f12250c20c3b25625410a8d8c623a438b08b629ca10731d24b42986725e25ea491d2a62344c86b2a2244588712aa2549d)
(k 8 25 0x4cca291d22258c52c318994bc8b94308ba86558a9a162965ac27a42a8250cb083d2228d8558d2a368984f51f41427c4c8a3116484b082d0e61643c8a915609a0532c4978a710651d0d15718ca18ab2ca0e2b084851b2724bcb094327a594c0a820c655c4353327a0c6a08832ca15e52457156cb8a582484aa8215cb2a66162bc9471522968c96111b0ce0aea988b1611cd3d13d42c086a09614bca18a593d2ac52c998a92164bca19494851f139236889121567484bd191d2554a28a989e5ac2d824946524a19812842a4508c08a910a05595212ca1953504a39352b2444508af114859122c5135344645087108a21c2b9431d21d84385ad4d3022bc348910425dc749121124a92b0b14e49d))))))))))))
(br 139
(br 110
(k 1 0 0x0)
(br 130
(k 1 0 0x0)
(br 100
(k 1 0 0x0)
(br 142
(k 1 0 0x0)
(br 162
(k 1 0 0x0)
(br 103
(k 1 0 0x0)
(br 143
(k 1 0 0x0)
(br 133
(k 1 0 0x0)
(br 148
(k 1 0 0x0)
(br 64
(k 1 0 0x0)
(br 116
(br 138
(br 136
(k 6 19 0x31a5c9852e269ccc9592a21ccb78aab3a29a2ad4917e2664fd1b0658da5253d06b8da5c45596524e5349f8a95f42fc5c8694d425d0710715e2fc4b84b9564d52d)
(br 88
(k 7 22 0x4684352d01f06a1f44193927e4b4bf0bf25a53896a0e224d508d24caa93d035564564b8886ade5b88692a07b11626caf27e1acbf886a7a2e6aa92332c11ab68bfa1a1a49389d11624c5189527a17e53a3614e27a658a32ac46cc5)
(k 8 27 0x3e9aa1aa3c8a59962dc32ca90a72e43583f92f066cb329a2e48d2fc20c294bf1362661accb10e2a48388d35425e86ab21aa0d4398ab16e20c598cb0ca2e49924421a296489aa6349e899236594ac8b690d32c6909b12332c9d10d2921941390fa2e4cb14625441a96214a486b4ac22432b224f4215070cb21c48cb48fe1965b8544275712361ccaf0de27a3d92314332c439590a895e5c8b72fc4ac3f8751124f45c9072647111b05297113a594bf3426244c9592d622c938631524886912f1d49309596d2b629c2354928641c6b96f0ca4f53508d13f16d52caf99d14920e868bf5441a56113a534234a892b21a57887354275590712dc3543a8992e42fc46cb885d27a9a96b16e5956910427e584b4949244498b717e2644e86aa9a4f52d0b89514d4c51892e22649596520e2bc5c4bf2b24f5810c49651c555)))
(br 98
(k 6 17 0x1561568881fd2d06b2acb73160a3444a714b15251c9cac24bc24653a662965f8524bf0a09669ea3617e2746510714e48c979392da4642cd2d13d584488651d425e838b32462646597225a46d2713916e878b1)
(br 153
(br 83
(k 8 24 0x4d40fec08890ea27aa5947434c99610bf4e44991105f32cb38869675bc2f4a915f13a4bc3f8bd10a2c29e8c49491421c49e89d0ada965554d0bd1622ac658d50e2a0a1a25e1a2b19af1961bc26d5f33e1965f855b324f488a6a4b8b394b2aa57c5053d49c10e2c621cd50aead94b28c2fc2c4cb13a12e4844e8bd0b153450ca508d10a21c5f87b43422d492c2244d514b51caf1552822a43f92f2be8d85f95b2e435448d7f089246af92f14d4f4508b92225245591b35c65c56da917e12ec98b724622d2d)
(k 8 24 0x15614b09922296a7a50450c4d8a50e2254bf8ab534939392748c95526a12e29a2a2a497e31e274cb04997e438a696e11a196a689526ab889a9722826b87109d25632c6b9a28689690d69c10d0be658869364b893afe1fc2f4b712d35c5cade0959265f9a31528d8a890f2ce5b459496a826a83549714935c2f52b2ce3121364ba7a43c524bf15550c5b855c5e87f27a64ca496f5fc458ab15e052b38710bd0fe1f94712a0bd50c5f936246292bf9ae2ee958a69460bd1961566893635ca5ab68682fd0d46cb1))
(br 92
(k 4 13 0x9117e9a8ab14b0f66a8a520e22c918a1126444a7)
(br 101
(k 7 18 0x1aaa895e1ac4f457a4e13a4b86f12743c2c53f12b59410f24e2fc6b97a2bc8ca7a52d2f2222de2dc88a462ca9081aeb799710e2444c93a52c358b323229c35d274b44f44b9261a21d535026c9709b4d48c94f10e35c58a7a4b4224af1aa2a4ab)
(br 88
(k 8 21 0xdda562829792325a869112ca17e4e91b0bf35c5492704ba5a58c22641d2d21eb78c48bd9434bc4f54120e5fd0d10d5445184b8c595e2fd2b096a7a9f8a889e91a8d81354122635c9697f2d2444b293927e9189ea4e2a4bd16d0af2d214e5bd2721e4fcab91320e5554d10a56c8d92b1194b451d7f0ad8af4642d89d11235c3e9462562aea093925a4bd0d04b8bf2865443ea8e2bc5056d2aa22ca591b21a24e5356f2ca56d493542fca48a324e21a6b8af222594b7)
(k 8 25 0xbf4448397f2a250c8d9271ae093a96b68490834b44bda31160b2bf90f1262ac518bf0bf26412e4d88217e8882095e5e82fd1118c484688e216f4348d96113a5cc5956914148c3452d24210d1aac594912628d0716f53c2bd1309092d354a7923464a18979392b24445294d0c651cad95514b0bf46c444b99652ae4bc439a29a97b13526ca1897abe12e2bc9c8bf22221caa93a2968c8318d14b53d06a9191fc4e50d0d525c5283452d26a24cbf2c217ea5859a362e65256f07f22633ac61aa46c5dccf9632862f45f046444bf89b0b19aa345571574bc3c88722635ca79562822369092d22c46c8c94d12e52c2f53d2ce50c52ca195f24644caa93a0d113aa39614b488a4e5385585390d2561ae44d2d274b7)))))))
(k 1 0 0x0))))))))))))
(br 152
(br 94
(k 1 0 0x0)
(br 138
(k 1 0 0x0)
(br 158
(k 1 0 0x0)
(br 136
(k 1 0 0x0)
(br 151
(k 1 0 0x0)
(br 113
(br 110
(k 8 21 0x27d25354a8893b1a5b4134272a89aaa688f996312a290b1554aca5855d511968682669289ad08518d504d42ca694b3422ad2d0910a351ca587b23e27c8589ca5633c42ccb15f26432d8d1255cc55c4daaa3a8a690b24abc88583f82cd4d49c9589f10b5acd52a225a3d8a31721e4408a113625c9d04cc990a22fc4e95b0d21f43da8e52c4f8790a34ac5c8a124e6283983494525c3d87f2a247c8596725649c5554b4a425a9f86a94d13252d2712b42cb993b0c54cd43)
(br 131
(br 106
(k 7 22 0x26427ca58755b45454d14a2244d8ab33a12227ca916d5bc2d8488a530226c3e94e1929384f8c927452ca892743423653a460b949c86a5a2921cca592725a458a5873152a38659492ca224a29572362de4ed550c9484484912824a43241d55548c1d54f14b093325270a0a7e0fe46c7729e4184c88d28a2ac9f83b9664f8328d14b497)
(br 91
(k 5 16 0x27c4890d2a64848992912748c52d552362368f868996142a0896a7e2929a8c3)
(br 103
(k 7 23 0xd2938518a70b914e4e9921274b4751274d46289293e544909290a347c8989393546ca285c9272a4458a28628a2a9651a8e0b349ca38ab24460ca39492c25ac4c8cb2e653cb295f2a64ec54d0d25247c26525236b880ce96a9a5ccb59532264d4a5ade1a2314939512269c85851b11f2ea15252d572ca58d251221a2969391320eab792125244d55)
(k 8 29 0xc91253144890d24248c8d828d3f55c5989196328257ca593f2764b40c53452525a18a6499124227659941286518a91364f896851a6a2a45588b12626c3390628427c9da26183494555355243443247f0d128c4b4a929c4e409731a0d43b91b494918a531e1cca89411f49d9924344194d04b94b1fcd11221a2969960ce4b49f8a72ae18a898469392928dade04583fa7ea595f25248c3144d0f62a49f0b62846596f2e432429a538a69a29693f16514e929291574d4508c549c4ec498651426743694d09f4349905c4658790d2368a12766284fa1a4b45c8a930c4b4658a12765245c85c9a22724f94b132a78a58a69a24a4a09231865451f))))
(br 143
(k 8 20 0x4b42ae968829963983d06f24664c9d88319e2769f86294752c65a4a14b4944f0cf0c532c5b9520a99961cc9f8c5344c89132da5845c88b132b7892a4e2ae8d83454b2aa48ca691b1325b5390b715252c9c8a115e4ac658591224b4bf04ea360b92344d96f2ee59c2e40ea5c91ab88a59471564895e17254833a6615527c0ce4897102badaaba962a455c6515766c279771063f83b8216b895e5ca5612d24a252a3ae2938578a8a9a9c88903986924a26c559120e6b68b69222a428c830829125553f0658e627c4194715654c7d12913a5792704d4b4b714b28e1324884693e11249c48a724ac8285ca5a5f9aa02499e9283b9aa29eab8cb18d46cc9)
(k 8 32 0x19c8d1a43687d06a972498af31a264968b708d3145082bd750f626a8d8b692926a654c294155c2dd8d1475945589a8264a594108d60cc69794d457d6533a63ca793f46c689612b642c3a8ab4ac2fd430274a898f2ca56c6189b2fa2bc9112652c689aa2dc558a131a20c9aa9a2be4ac579b32c256c5594328c14b3554d5c428ea5a4a29a4953909332416e495392ce52cba94129a19c2925bade29a354a582ca4a5e45890d2562343e87510b2e4af0d555ca186aa9e172558c30b91222c4bf4b5270b927c46c46c3d92e44c3b86296e59c17e8d9612e2325271275342dd471254e41669c8b74b444c9292d41446ca7a1a6780a7495134fc5051b13220c53cb70ee216b38912722fc9195721a534cb))))
(k 1 0 0x0)))))))
(br 116
(br 98
(br 131
(k 8 27 0x1562c42dc43a2a22d3f1c25c4156888d12f61d4488b117eb288514e5b44545194b25622d350429569c842a8e24c4b53b14b13a9184a9672c2b183e85589f4b4a583996e2fc5385d1652749c896a5613a8aa8a22aa988a89aa465c84288aa7e9788895328a68ca096d14e4b49c92f1729e896853a6a635190ad956624b996d14625aa296f22652c9c8932a259caa92307d5c45053d23254c5c8e143c4fcb096f29e52c8c8a72da4e4b892325e2c49a9412a64f527)
(k 8 28 0x16648cad848c8893a384a588d166264428b113e2225484926a222328b7a921321b49e94f0fe08d264872ae2a44ea369f97e2ac4585f888846d114f470a8a222928505492768284385f8da4e84e9260994f44e91232c16617c872ac48ca29712920a255889302464b796e878a496d0bf514658b312f4f41252ce9fa3624c9f11129232c70ac24b44bc9d15622d1505593e1345488530632c3299710f59cb488922a16c39947266a989f92316651825a0da8288d1323849d0a220ca496e16e2f9351261ec328b349c444b902224e8d206950d2d2922149a82697233e5189193d53c7088a96202f2345988729e1f49692609e65a4e0aaa2a938e10ea2c496a662825b94515656ca7))
(br 138
(br 112
(k 1 0 0x0)
(br 107
(br 92
(k 6 17 0x10a4884d43d86d234598a30c623649ca72662fc83a2228e4bc32842a562fc8390d1c41c4d5111152414d09913025849787d2da4343909132c2349d)
(br 106
(k 8 22 0x10a2344649f0690e22348693653452caf0af2fc4bcb307112255832e57a32136a496114d244109331332923191329c226464958750bf434851ac12b1d54917e584244af06b0e227c3a8a22d8868a485b584cc86d26a9689192f20a44c8393f10d1d496b0210e2fc839131061d426c9f166134358ab25e214790912e24e85392b25a1e4598af15624e4d86b123414c084893a0feb88872326582452d2e225a4288d2a45cccc865ae21a4b28a92d22343690d22426aa49462e62fc31857a5e0f68c8a908397b51c958bda9a96886b0225a89854aca25a232a5996136a483692d21a274a691913632c5fa461271b4a4841a5a6148392f1222244b4855a4b1)
(k 8 32 0x2741b4a49610f2234bf1520c45c48c81f49d09294325a5644887f2748693611a4a8a32c4898a389b49c254a4aca1942c47b11946c379610939228284d93e5784891b21a288152b686f2b22244fa361f44bd3d21a21c4d84d95e4b485021a488830c62247f0e2468b728a9a84b48992329212ab79272ca585471a40d244956226538868a88d22ac7517d24a2dc9584a95641c5392d24e8889f855d332564643593f13f48cb11162d24b835a4e5841fd11145414cb)))
(br 81
(k 2 2 0x59cb1)
(br 141
(k 6 16 0x2cc4e8b921a1352444e4712762ae8696109d5645884194a2e49e8578be857ada4691117219d544b693a2a29e892a762a29aa7e21a4f4a72fc93913)
(br 95
(k 8 24 0x13b25a464a48aaa5655c25a58a4613325c3f17113f2c4cb0972ae498ab8910b125d0d12d2ae0fe2349994926a9f8aba1aa389f846a5a24d6104b825d7d3261628694324aaf8732c21aa8c84b95f59d2f14d27a4d41228ca5ea389993f51428e99aaa15727eaf89928e3544387326a9d95e1712924d49e96115e48a0a13a0d425643465cababe5887327615e4ed191521e49a8958970b15b4ad8a928648892a7e2fab0a5e4f54b026d2b4bc9194d2aa50c9281963689f08a4ed2f11a6a9050a72ae144930af0535192bcaba5ea386aac24d45494908d2142ae91a8a296b190d5444f4296498529aa0fea293f0d527e4292e1aa9d84893a8389f89d13f5f44692d25688829ca89112bcb9)
(k 8 29 0x5792e48d2f03d9622e24bca50fe5848684115624c3a899274289450de21c1621bca713b25e51c4ed4326a524328afa5616d2704352f28621cd496105a4acb2a5aab8d58d625ab1814e93a5a83824e57a324b4b310704bae64949d8931525389112d5840a711624d192bcab88392525c24c9d8fa5844ec910f249d2f10727c328a8a56a58159465713422a42895712251c8294e50c968a5ac2524958ab0d6998c08b109b4b48ca4615f29c899652e61ac5985b15625c8909720c19c49c3e9570ca2244186722c828938a71fc29c870d614329c970b14ac2bc5f12f59c4d5230de659aa2864944aa2224615e4b96e16224e65865a9615c3a83a8cb25c4ad5f1062542bc8922227c5b9552461ac829454fc44c3788c805b274af11238836962938750de65857ac224c4bd4712241c25c6b10721c12e4d4af0fe524bfa2248c4183892a27c730a70992bcc093f0d627443955222414b9))))))
(br 153
(br 83
(br 85
(k 5 20 0x389a22244594307e32c9c91b4bc379111262143c95510e53c5287f)
(br 91
(k 4 8 0xcb0918fe6b8a528a2a45f8a3)
(br 107
(k 7 28 0x8c8d113650cad96f28a0ec7f12d04292d2c226cb483f25cd50ae504a5a5e10a3793d0d522457892a9a1a24e8a1091162484a287913a5849e93532c12548ca4945272b19532de1bc9e88da32484a195b29a25e4944bc318674641bd1b3542b89193a09e4584e95e25e22c5786a8c62a450a5a12f22d4b2f422417a3f8cb48c48d1b116a789284b8a09491a251cafa9a1a4429352466aa4e0d510a3f90e44448cb9)
(k 8 31 0x11b4f425c2864b44995719626c972ce5f93b27a1962785290a4e4505190ea8684b10d54c2c49191b152a28e11412be52c689232a6555270a495725a56c659a72a6044a29214bd3510d29a24e4ea9e2820f8b787627a82807f434d59812fcab96529249d2f24246c59d2525a0eca19532c255482857a8aa38579722424344349087f10a4b42ca3232ca79390b7a862be57811a5792e8c93b2ae2962be82892a325e8a6a9e4d4535491495842741fd2525e1f4a594a93865a461631b418c448e21ac3787d0d12149d8048fe29a9c8b929e5f8514bf46cd50d512e584a3))))
(br 67
(k 6 25 0x242384469191362dc9a95315628286836a861d41e8359aa5249587112a1326b84e89e214549271410af24a938449ae54c9191908e1bc5590d32c35cb9)
(br 88
(k 8 28 0x3546050d0af89b434239391262bca18bfa3253cb295512d4f4a28bf84fc1f51403e4bad22bcad95f29e4e45493d49425d112fc25aa296e28c4fcab0d5302a984948693f34e5dca388925c5b8868b701f222a295b28e1c4bf0af0ec29a86886a8e56c228950e223859d4509729a868b719c01925d6728e2dd530ad93654c25d472ac5fcd543c21e21e9296e2aca992f23265897aae1961966a9230d63445ba4e24a958979692ae2bc25692a7e14c43d4f12a28d1b06890d272296a995534e21421aa6ae227eb2a4a504535273325bc25c514734441cc2f4972ac25c2bd5328a9585f9410e28c8aa93f46c292604a28692ae5f9850b653c389191562544d8a316e17eb291113f4b4508cb24e91829a86919097134bd28a5945494322249c4d8a30e22dc6591207d48c55c9b2a649c2329694917a50c56d2524e274a692e25a2bc2f4969363682f49b1d448ccb1232ac26c4ac9727e50c1f9271462fc89354d7)
(br 149
(k 6 22 0x12135c5dd251723842f87b14a53ca9851d2549c24d3d22209e95f24a2e527274a79a73322ac8d95328e5d4b294928a4b50526a12e8688890526a54d5b)
(br 95
(k 8 30 0x10d2324845350f2b6384888968b8a4a59c494d70bd43cac84c89e842a082950f514484b7122089434a10bd142264c4967272554969652b256c2354148c49496a222863893a27a9a8a2a0a0528992349c9452c256ca787919624c3e8912745a48910f414ac93b2824349a824d471212fe514188850a2244971125048693b29e35d2f090a86ca84ba460d23449d89b29e29519097524ab9aa14a19cb905791a4ec888b91264e453ca52f657c8c9350f62a51b)
(k 8 30 0x2248c8a111a2bd0f25c56c9b12a55ca194f24e1273544893d14232c32c1a4bd1322543c89135c17a6b88653c27a939252242f50528a444284908e11221f43889528e4b48894520a5b85ea1a05ea425bc4c86b16e4b86aaaa1f444959122384a093d12a514b390529e4453f1051aa3d85b94a0ae594a09672c24fc978a50f622c4b9392de4146aa4624a24e65850a1a584a38d543c9d0659111422f4868932741aa4e8fe1eca78ad8d7224518470be2dcd108d46c35cb9))))))
(br 101
(k 8 27 0x1512bc9d91912549c9786b1572fc5b835caf16ea99231562560f6534a99432ae4ec2dd274f435d2f1560d70d65e912069624065732e2114a08d50f22444a9211562644495e16e2bca50712cc8985ba4621c9d0a692527a9391329c4f49692124a48c95a1a0a12749089922250c4bd2725635ca98979271274ac2f4992d654c38a825548c89f9432964ac6b9272322ac26471062514909492a6144688914b49726a05b87149c9c8958af1ae5093a54429d2533221e888bf1725146894926a464a9a0a06e4bcc594f2762ac8c94324e2e44392b12f2c493)
(br 158
(br 92
(k 5 15 0x13520a5cc9f8550d6434d72562948885988d14a4bca0a3643c83893)
(br 83
(k 8 27 0x15e02bcb34bd412c63449c8a7a965544e50514a2fd1b0af56c2752522248446d3b03e28c46c28458ca59472768d8a524207cbb8e111b344588504b3524bd0411a29aa4e1ae344589732aa4e48289f2b64449a91929e54c5f84949d4bd4d1272d255cb297325a554af9212b615e9d885272414a99452324949a8bf50c46c51c9a96522257cb994334459c890852bca692d07f4eca994521a56c5f8761460a52f4bf8b312253c3887f52c4e91107b0de286868a326a9092713e4bd07096a9646c3789f09e554ab070a4e4349286708935cb7)
(k 8 29 0x83a3201fc4fab641cab1511cc8c9361ac5087115b20d0f08caa6524a08a335c4bcab94b2863448397e1364b46ba221412ac2ad254ac51cb7043cbd2864b8b715e0d1a1e418a5a925f8a49ae17a4645793b13e35d5b0e28688792f11924a5045189f222554d70e229425d0d46c0268f62647f1060fe5b44b891132598731162acd72764444986321e058cbf96f1625050f2a24b94312f41c8292b2f48893b1264d8959461a92c46b95e1422bc3b10e21e4f826c1f8530229082355b1a4148490b2284588af27220e5b44e53f4b44ed1b11b35c4ecb6a860bd09a878912569788d95b4145fd0d03455f302444a59392f61361250f5f49d91b494bf1c21422c42689b2225b89f85fa1e5447096f12d2868897f29e59c485071420fe5b8908b21a44950510546c5595321a3893a0578a6850a8227e8294f25e2bcd71463849d1251bc5f50f0af24c26cb70be524bd1a293935)))
(br 88
(br 168
(k 8 36 0x10f01cd0f28a15c4185d0fe10cbd9630d69287d2864ac4bd4b2f42d88510f44444c8b29e12e10d43c9b1ae5784fcb492325e6ba364ec43c9308695b246928b393f04965caa9492fa464a089332a5fc8894546c25d4327628ea7886a564bcbf0ac94d1261f444911494a313955c4eca48850e222cab97f0974ad070bf2ae5349f06ba4a50c9d868a0e5382969291b1ae5e8850bd48c3587f10612e539112ae5548387113e55824a8c84494d2fca783f8be1f4bd14a2744889193617a5588b13e232116a594f2925148d95e246428a309fa4a52d2b14555c24ab491b24c17f4bd4d50457c5f92b29e55ccaa7212b4fd550bf4ec24d07083a568689289794d4648d883a4612e3894f15254c4f8a343cd50bd2360afa9a634ba8a314a2149f89f63caa84d8a52bca792b3544e8a99420af4656f1256049195728243c8393b2fa4452717f24a4ac41d492222bcb7)
(br 106
(k 8 22 0x9694e17a2744493f2e252c4ba9a9389794d2aa4ec9197e09749c97a562f659ca99732be10c958830b62fd431232a45585a47f17e1232d644c7f27e13c9791b2969385f87f25e46ca09730bd2a65c51909b236a489390a14d5249c95b07e52cb2955236504a2aae50c970bf232214a48911522d88d8892ac2fc5389925e16c26c7d0fe0ec2285f12246c8995b2bcd705ea364b4c495529255c9291324657c9593b2868689694908553cb995b2ce46c35d2b1124344b457a322f44993b28c48c5050d2f659ca999325644c9d89307f25aa5a0e17e17e4b44b2a66248d92324a53c5195f24e44d0f)
(k 8 25 0x4643449593b2e619c3e88929e09748c2f45084693a9f93b1ab43c708b2a325f854a2612b4fc2750f3162a49b11b24c46c35d4528c1cc4d8e11ae2148c8a94bd2528250c2364acaa88914a4ed250d15bd2712321e83827ea297b4b45084eb325c44a9270925b891a922b627e56cd728613a194af25653c2bc8918d44cbb8878d728c43d5512d2dc2f51b14a41d5305ad072f45b97f25e5540e6a582f97343c11a879365f85f94912a5fcb395b4eca7843cbf2bc56c9c94b4942a687a262aea185784ba9648c3897b1362dc5bd1314f28cd70a0a0e46497a5617e2bc9d9412ae57ca490f46d0d0d11230d720e9692e50c8d89795e286a68234d744c26d3b11b17e24c338a3112294898491c226ca193b1529287116e49ca70730b644ca28670e224c838910fa46c41889097434a78838fe20e5185e84b92a2143e88907620ca7a1e554ab)))
(br 91
(k 3 4 0x10d1fc5f8a5)
(br 131
(k 6 29 0x2acd1112514278a12a25cc6a9232a62745987b106a582586b2fc3894313628c971c22a4174af8a31525fcb792f23221a3541d5632ae0ec4e9772a24eccc8bf10d2854b1fc1257b10d53c5c913)
(k 8 31 0xb7892a36414b0829a2949b29e28657a4e22450d5710610c5f88c92725c48c97a366a81fd2735613a4b8432ae688908bf2ae868534c09aa23692853cd54b4b3891ac26acb9893aae594a990d2b6b1886823493a5e504509512fe2244bc9d2bc56d232a61d48d9672aaa5817a4e848d7f2828d8fe1242b95305a4a69232f49688daae56cb99431fc46c48ca096149d4912744cd504b8912343d89b2bc2bc25d1b2ae14c3194b12d2925348313a504218a106b0f652c3182f8af434a789aa3615e92879152284bd0d55cc2ba5e21cd704bd4b35cab848c7b46c5f86912224c438e114aa282f8bf10a21c3a9720689210fa434bd95b48ca58832ce504439aa6acb997f11259424e6aaae2462b86aa8a284a98af0d72928d81590d2742a4b9126518464ab89b4bc449560d550d3b)))))))))
(br 113
(br 131
(br 141
(br 100
(k 7 19 0x12703392e2f24f91a1669c94f4ec4283f08514e1a2a889d0ea14e5c8fe0fe0fe5caca1512f29d8751665944715210a24c599412422e43a98a053a764b96121a2e4abae607e15224ca724230c4d4344c529a26abc9212e22a49f1991bd2500f94b27228c258b91fc62847152658428a90853551f09f16613e2f91324229c43424a9a9a244cb892124c65941272244cf)
(k 8 26 0x49428c52c1fd3524a0e6524a18ce4f9930914e4214a109d93e284338aa13e3d820ca35cc60caf99626a9489494911d32ca396e09f4951f0b7155252a88aa9470fa9a83989157ccf344292554b993f52ca798f2ca55c4749128651c8f9215bc2dc6582aa724a49d8b31321fd2309da3a4a49c91f49c5b4a92820fe57ca784293b09955ca08b91571412a29d88552c4fd390974845493e0e65089fae624a1a4b70a313265827d2547c1a25448f8a15542754124215152ca08a14d421461d4b5ccb792709d4e44749a8ea2728699e6285b49f16f2be55d5524a13a918a929249c8f88329a1bcc304693b0fe5bca6891a7228c5c9a221ab492719e1f45494129c132aa84c89d1264f8aaa9a4fcb19710ea13e5345398d28617c27da54ec4d56f0a093e8f85ba5209d1124a45392334452c468b70fa4b8994942e23996324a5c8929412a450527155484d5))
(br 147
(k 8 32 0xb188e819ecfa3a16eb18a32be072124971291544753b1755b42dd354b4244850ea6889693b27e254538972bec48949354343456113211f34525067ac66e84884b8b714e244428ab2860fc3a85f07f56c2446731254cd122626d3912d1babe88e85bae29182acdd504474e104492e47cc48969a23742a9aa23a2965b88ea464944d8a7163272868b92823757f06791d0ce688a12264945346791324a4ec832fa16e7088b1365046b048c971428e8cf0b747c468652da2da33d692ae57c3390d1ba504c50b312d1f4b39430675bc2449698f29a50d0d0a31a212233aae302a784b50d1ec4fc5389b0ca1cc4a8a324ca082d84d87e28cb913b31426a688810b34941cd0d2be21a2689d98a1469c8588fa2443d9410a7174cf13b2ca2e42ccd121452c28d3b2828f99212d2521326e84996109a4953f25c2553b0972443854913955c434832b647cc3)
(br 81
(br 165
(k 7 26 0x428992ae19e9291f2764e4c516620c32c9b121584a689528212a408499c22848686593f3744fc254c94b43848f96e294a485988325a26a25cada3a1dc528a496e57c4ed0d28625a5d4c4839a4a1549c89290a24a678a3abe2949f09298a544a1a3e14925c968392ae494a18cf2ee558e13440ee24a6293e344b9)
(k 8 29 0x1631253745288e9a232c2ccc92921928684ec8e97d2da4346592e56cbd8b7152534a49395544ecb1a822ae2728e8a71722a44ecdd50c29a94a6a09da6a6887d1365046e9491721a292a5a276384a182868e8293146888314e2045c94d19251ca492d24a0de4d86296e0ce374e109daaa4b4948dd2823f8928dd55d630c91c2cf892a6ac0859c2a529272b194909f50c7086f0a72dc57d8714126c5dd352f632d930d12be55ca4941081142504cf2524d45b94354c51c62a4212e2544489d0fa4b412e9295109724a12cafa7656ca19a20c5495390d158425d4909b2840e662a420c93141a4929a22a45355f2865249f15550434529129139494e10a198a0e68e9ba0e65c83e8c51362a44c9292825ba7e10254ca090d1363751f))
(br 103
(k 3 5 0xad4710a23e9c8e1)
(br 59
(k 7 26 0x629470fe2646aa9614b1fc1fc94a6a51cd294909117c55d510c947462a760c927d430a70dc2524f8e628624a62b1e01f8fe3155f13c154c307f24a2c4629362be13ebc8de1320de6a8d10ce55c8e98f18651d6f1ba4b83f9c244c8f8b7)
(br 75
(k 8 28 0x28e18a354968c329a13e9aad25ac708a912329ea5864a721ba908136a58fe6586892d2c63146e94929a9d85f0de1923851d0cb1c24b44092149413557d231c23446a8dd08e8e11ba2c53b4949494731e53ca1aa60b10d22423e95754c3141f29a20c538b70a2a42494cb12a264af8810c5384488a1085344a0862a521a2968a987d2866a9490689c254c2e89b1aa30ca089125a264dd4fc07c24a6481f272524508d14fd1312324a3142e87b23a254136928d528214e9d9432463384496e44c104588911a244c8e885324126628d54848d)
(k 8 24 0x6281e8592dc4589b1520d113224c7f20c2047511a3842dcd506a96e488b928e324214354a91c21424e4658a91fc355471435bc494c90b710a8e91329d3f16630c67cc488d2720e630647c7b10a2ac899a212552cd50c55041fc1a4a098a4b45388307310a25a86913246688968e152428ea5a3e13a9c8a122c10a57c3f0aa1ccc9024c8f869166a58a1246244148fe19c11a39a8e0fe9c84593623a708af89d0ce52cc50732dc214c49922781ccb727647c499930f6324338d61aa2349d9932ae4a4348e10e14e45089916e408428d50e66188f896916324508c32a49f)))))))
(br 143
(br 91
(br 112
(k 5 13 0x4e42541ed251624b44e8ab1368e96d0af27c24eaba5651c31483)
(br 150
(k 7 23 0x135571152549f1b52ae488daa3a50c0ee48a4e2925d52b14d1f4d11272962c84f94d284524cf1862fc1226892b0be26c3e92519e658aa92509a1643e8a12422c48e8ab214292b894d2e659cbd92325633c2f94f28630c5f8cb15657c4ea7216232c3e939142254bca1a2a4b6883)
(br 87
(k 7 33 0x5444554b65c159692e651c428732be2be9c8a489a29267868a261aa9489916212250a9a49c9584e46a89b28e4fc678a69124ac3e9295fc93afa1aa918665332de4a4ab92328e49c9584d0b646c4c8a112a52467a1a0de1ac4749513223a5088ea0a296435490cf4e44d996234b6852c950f22644292719e32c4487d11a5b48ea4a1aa4950b282274908c3)
(k 8 22 0x32ca19592aa3e90d0cb47416d2521624a93923073073136264208ce0ce1f455ade24e8e97511d21419d1511d252aa80e51d49431e339621464f85554742c34a5890609f4144c885484c512723644c8288d292488a5834a8226cb78850ba5946892322a2443451d2aa9c88284cd4b4548689999644c52d2521650ca384da520de474829392929f848a4e12255a9a081081274108851560d24886d22428c3485b2da0bc3385d0da1344112b155434d10911463e88697e13665849cd10f410226c48a1a418a913913a0ce5c54749421450cce8ee1493447f1522749f09d484d5))))
(br 103
(k 8 24 0x899150e11cc9691d1ba24e18aa385f19224e5c94b09f2424a44e8990c551c34481272348a59c209c47442a66928a491d25a3443583248ea7e24e42a4a414ab11d1a2324708dd59c2e427cd1139226a384c9c21463e88e89f2ac28d67142a6852c991dc488868a30de57c8289f12552c318a929a2ae8a86290a244264b90a342c16c3b95722c55c570c522a938338912164ac8a848a4e5f81ec7d32428e5499327253c9389d1775cca08345251465c54b187454b346c42c3e89d23a5b450885a72264868dd11d0e44948d2ce384af09c8a326646c489771051cd570f614b28c9317e11c558af13257ccb)
(br 95
(k 8 26 0x17225628224e5c843286a39152de2a248833a722945493228e7088da0a4b4244dd049c7f2441ec4088d19c244831272e40c88693945424e33a560ee219aa06aa1a3753916228420a4c8dd2441ba93a562a4370375392424fc338b2284469251522e25c89590528e4b4928a91a4708b114a2382a51b2724f84e8a513c1dc295272424949f89093a11c548b1116254508c51ba384730a107f0ce6a8ae24e22612924cb909a2da4c8a513a6a8dd1622364488d92a2842c5251c257857854aae6591d)
(br 101
(k 5 26 0x42d232962ac15e1bc8a8692542f87d2661ac558470aa1d45887b0e620ca18c515222c518ce57c6489b)
(br 98
(k 6 19 0x24a041a368a8dd23a51c24a51a9620a455671424e4474a38f6242b78519472a437446d2521410d4cc9930c08ea38c313c2343d8a30ce474a19164f927)
(br 87
(k 8 26 0x14b0de59c910e6494534b686b27c42ca30aba5a4ac9293b57c0ce1ea8e11a4ad1519d1255c52709124e51c9b04d8d65597224e868868d213a3c88a9250b9354a483fa0a48c4e8588914b446c1663f92d1dc5c86b28e4f84488112a57c2d86f2e6414a99332762ac86885094aae3f89da2a518be92d4ac554bf849a4e494358b11564d9a2068a4a858689361022f868aa244c28c950d548c19d27142504b6a721660da2a28a929126214b90ea29a4892724a42c408a6a422749917b2a24b51d1861272646a9253744e4e1)
(k 8 26 0x9388b08328cb38671560a3236ab86b0be4ec20c28cb912a42ca7957226a382143f9aa2a44e8b32d242c732be3844d826c5c8ce9986891608b23628d5750c0fa468519722cc4a8338a32763f84295657c70aee0fe1aa918831463d84d87f26428c6a86b1322cd391422665a4c30ab83993b344589461ac2f9132de30c5dc9c99328216762d4b0be44c2e4c32de08e3382ae688831fc8546c2524ec999432568d8a310a4e4869321aa2a8ab1ba48c3d899957324a385c8209064cc969430fa1aa2396f2162cc918ab12a468e11363b93e0dd1fc4687724a2ac3189907f26c6f)))))))
(br 103
(br 141
(k 8 29 0x1932248d15e9285389a093554a6a8a2aa2e97909093509f3455513f414494b30d1674a898d2e45085382c48d4943a8791425bca489090a4e51d05ba4a8a84ec8e96d1524845b8770a39a259a4a284264cb11d2e4c503d9723449d0690b951cbf057d6d3441e88d28e5542e85f26a5945392517220a4d4a3925214398a91252049d89594f2c40ee5c97e5347d08ea964e4428a922a4882c44eca49a25f4948a4a6a5354b11d2449c8a749c14f28e2349c98aa2a8212e1a21f429ccb1274741cd2149429c938912be5044589f2e4c90b70c92342e4414a8a8e28e6883da4e53c4c8a396e1fd4d07d2742e49a94222ab684988d0d21425b93b0fa12e658c910a27cc544c4544285254717e398a39921a293864962282508af0fa32d0d)
(k 8 31 0xcb0dd2bc9394d09685394d16627d333849a91d13a234b6870abe10a3f89995e28e3e9210708751324289f2964849c86b17e47441a7e32c4494f1a20fe958a7a1649d25085942584a688d1562a44c89d18a504af91d0e651ca58972665b86586588d3444cc6894d2c220457a4a898898b309718a22cab93922a4843692d23a1fca599617c48992057a4a234ab9791252dd0b29259c3e9550be4ec4fca594912e6594d26651cb09460fe44c1a2544dd49c9a88d0fa2dc658c9434226276938af0a942ca5a4a284b9))
(br 101
(k 6 38 0x5f91d0564e4a98b90ee0488ab2a65fcbb9ba505432c264cbd97320a354a711623a28d970dd23ac392126a27e22d2522a1cc4acaf2de1028685712b4ec4955714352407f374a753c2e5230b944c29d1b12e2dc64933)
(br 79
(k 6 19 0xb91425f8629324cc2b8a707e4b53f10a2bc648d10fe43412146c4ba7e4cc4c8850ee48c588af1c242d2508ea86518b7)
(br 147
(br 91
(k 7 20 0x544a59252c25c457a562926889125244c2fc6aa462469c86950d31e594899212845c54d1291568e8a6a160ee284c29390fa2bcb094d122a085e523256968508a724a5e44951d12530c344671255849589594617ebe88e98a12d3449109c98a4e89694950ce1)
(k 8 32 0x899252821f4bf24625c9c90d11b2525349a96102252b5254114919c12286a724949085fa161224d5231231d4282499920c6923524948752ae50cad8c9434b09212ca5a4a09352964ac5254d24a9d9aa23624a2a2869610fe2445c9210ea6a89b1060bf3551312a324c312538421a48cad84f2925353b0a3a4a578868d62963e891a86688256689212525793922a1d4a188312e5044fc868b12fa4acab87f28242cc928c434a11252da59cad8b92de53cbe9692864e4918bf1928e88597921a1c2624b32de1eca79430c948c558919411624d88314321a57c8e8750b24aca685d1061ec9290b25c6189297e2543e8a14b44b49c84354748c52d1b09690d22657a4a264b18e11864746490a09d9395342452d282286959aa20c2ccab8830fa4fc2654315e5e42897d25a3849ca4a2840a23f946474dd15f0a4a6a4942fce116222c4985f9062849906d4e449565099454428ab1361d4494a323a324c5))
(k 8 29 0x28e8d87d11a5dc9d98a5353f0972265a41a86b0fa6a92d0ee434bf26621412e1fc4fd211c20fcbf0bf11a4984c9621643a86f0ee474998854942646a8c52cc25c9b156097077384c528c1429c8aaa3657cad94928e2144d92d21a44c5987726628d670a494d0ee2149492125a1f413f2fc814949a89b266434518a9354a7054853a2a9f88da960d54fd570e64cc2b8a10ee24a428c50c524a519721aa264a491325a2768689f97225a3745c94929692892a6626c42947156a782ccb190b494869571262845591d2966880634acb92722244a86b4fc5087510a30c6889b1c242c26d0d23a28caf0288c552423a2c9425b8c9)))))))
(br 106
(k 1 0 0x0)
(br 141
(k 1 0 0x0)
(br 134
(k 1 0 0x0)
(br 92
(k 1 0 0x0)
(br 68
(k 1 0 0x0)
(br 101
(k 1 0 0x0)
(br 112
(br 131
(br 110
(k 7 27 0x27e54c2a63695525e5d4a8a4a1dc54ca112750c27c93a7653c4f5692f624aa285397a2e625c9ea8e20c146629270a38734fc973365dc4f47b2a620d630aaa4a51c48883286ab853a9a14e4589e94728aa59391553448f8cf)
(br 142
(br 135
(k 8 22 0x292388888ab8ce2223e8a2ac6146b983ea762842159b0a15bcc510604f8e66298618a2144a8c9095274a4883136498498f609e1eca488524a20c5496d2dc5e8cc8912fc296214a3aa658cb98c30d118a2a4928bd13624c3d9622fca28ca20430c4a83d9423145149b2de2ac2155307f2dcbda3e18a4e49296f09a8e69d862b0624c979731520e65f8a11ae678186428b731ea384bd250c5254b6aa623e38850906332b28b9ab660c255631531a2a789794618a28e5f8672ca28c9314d49c34462a7611f24cbd14548529)
(br 85
(k 6 22 0xc525c3b8830cfa764f8d712a5ec2f92f2922dc5e94725224c60d1f05f0ceb789b07f25e2dc4f94e17a55ca39992da24425ca723e458cf)
(k 8 28 0x27a27ca69451471c49d12a17d344648fe0fc9791924a5845385f17e14f1354ecb68451264e86892a26a2f87309d4f459c3997e63c52d6f135484928a78bf48c59d611614bc12639a56122b898a1ae30c648d125e1265f9022864ac50a521ae1c4598870d61a24985196e1cc4a8589291fc21cc90a494261824c4287b4a49594927c2525bcc195129655c9092b2929e8792aa58c9189316227ca70518b31f57d2324944a4428b8ac2628c18c52aa52c9e891286252a78c92561265e8589ae1463f97d2de2dc3994924629c5f06189d98a9497e938324438712044a8a10fe3446289da52166b78688e6214584bf1270fc24c6b13613a6194716e48ca2853ae68f85393d16e1c497841ac66784283149f14e3449d820d7f25c3d88119223e5ea9613a5b94f1864a553)))
(br 146
(br 94
(k 5 12 0x4fca32c62cc8f847d3b2564d52721e0931369f92e28a5f85585192e52c939622526b8b7)
(k 8 30 0x4bc5150f152524bd95712f634be9632564ec9c8a28c32769f87508d09c8da48553132628648315112728794d2ac1634453f4f44e4296a992f22c5b8bf29c51c878b70d70fa888bf2da5343288125c2aca28558852345143c8da2dc6196d29a5182ac5f84a98a9da4e16d09f879256b68428d24bcab1425442a639a7a2ca9c8369866292717e12e53855a9a24e32a6a12e1dc4d94915210a55c9c973276524548931365596312a20ca68a10ca21e618a716e2fcb10bf15728d2302bec0a7e628b116e28c6b8cf15209315b0f68785b16629c3a92b28e3253f1522dcc68d719e3e895a5e02fc9357d3f2462dc6b8cf4e447d751391dcaa824c1fc598da9f95b16248c9794707d1d5510a90caa28b194226a8888898114620c6489fa5633c3b91f28e9e8b192f16656cbd9551ae60c9188789328a5ec6b98619c214cf16e0f648c9787f28c538c953427e628bf4ed29))
(br 154
(k 8 23 0x5b49084448792ea998a33c514851520b3a5653ca18bf2aab988894d4842755b17aa58a994529c33c39a3212e2329e92b2862f45196214218a61a4e0c998a2153f21e5f49d84b93d0d69392b2924645e8cf2ac21e678bd17554c4e97d2ae4ad4712748c54c274ad97d13221435c87b226285596e2fc2724e9a224e28c4b94e21e6784ba8a51c48d4d5440a353ca895331456c1fd6b2fe6b4599a716550c4b99b28e54c5b4d14fc4458d0c52b650c53a76083214bd09c93a508a918149c5cd4d12b18651d3d13917d49ca997b28651cb994d55529)
(k 8 28 0x9f9110ada4e0da13a1b43e9ad14e174952da1ae5e8888a932458d2b1274ed2916351cab94b4f42da9ca1e24ea88b69a22222a61422c4b69ae2cc648830bd29c9d9472569e94b16d34442a5e25621e9799e25ea4829c208d717e11158c4fcd70be24c6494b3465b49398a9e92f29290830c1c4972961649397d2c24e4c49474f44f493a52214b6aaa16324e9ea3213b27a45895a1e0e66196d09d4bc4f5571662de2549e8b10e2524598a724e5b43fa7e5351f04b93955d23)))))
(br 136
(br 110
(k 8 26 0x3d8104972e6369551320741889284b93224c4d8928fe21c3494f03a564a8ae214624a3889910a95891099a564a8d112b20425c958770f616628c3dace4cccc859d55345291552bc12e4fa9a12e2a24f4932f406d13253c948a130a4b845314c08952a209712262a7a1463d86293f29e4ac4a8452aa4288129a6b85e8d70fe2bcaa89f0d2244a70ab12e9c8558832723441083314e2bc3d8508711328785988a42c314688a70f65549c83188220c3b93325c2ad3b33c2ca9992515e3151f)
(br 135
(br 103
(k 7 22 0xbf8d74ccbe92f10652d2509a1ccaa8204a88fa4b4269212fc2149098a1425b8aa9455bc35c62a6a18a558a6a9225a4d4265552564e82054b26a0fa5593913a25e4199d2de388958b99334b452cb723e524d10a109d3145c53325e47c5789aa4a18a4986297e2dd1d)
(k 8 27 0x4997e27c24c9715b35c5b87104097e5446488313635c5b87d0da3fa4a2545344cc4ba4a0392fd5b1ae8e88f93a24a9a84baaa09b09d42c7b0be4acaa98523e6888e8a313a13a3892507109f214518a2a4aad842b0a2dcc5179292584c29552a6544928bd29a558688931222fc2e9790fa1ec649252aa5844a86b97a23e4844ea9a2dcbd92b0934d52913304b94b2a24e46d242ad89b2562e692855a922bc508a29862fc40856d2d35a5fc958c331a9482ae11a27c9715e2052d56c958752926885f8f6534252314970ce2ac6490b24c3226895518a4e8929792f412e55cc5a4a3444a55315753ca2a6a14217a2ac9b2aa2743e8d147c0be4387d146234a98af0da35ca495515625c6289d2553f))
(br 143
(k 8 22 0x13e1065392f01b47310a629571052fc4a93d0bf4ac27d2509f13a6493904f90e618498a724667a7e19e1cd1d09f23a0871fc8127223a6284386294e2849d0a70812fc5711d27a274cf0990b321c20a338bf314b789309f1fc1c49b09b11c4e5571cc3246886d0e633cab4cc4e41c51d1a220a4f839a561ec2ccc91dc2fc2c29995313a458ab1332465dc9592513e554899532de414c51865b827c3d8c30be24c458ab19e8e84090e0c3474338d61a25b8928a12fc3449b14e0754f5051052444686885f8e229c948b72541c4c92bc29c648831862cc5592b0618f65789d0a72dcbd)
(br 107
(k 8 33 0x5084fca78ca20c25c7d10a2dc388a927228ab793523a67812e3892f33ca28bd26a5549ea522522dc428813442f43d92a2b61ac55c7554c56c4bc4f52912f264429452aa524be88d4fc4fd6321613201fa7e56c4a84b1061ac45aa65fcb784f0be0c44f85b25c468cf1862fc42a264ac2ae26c990e24a427c6d17e33d33036a8a4a49e98513310a688831455244a52b58412e20d2953c5b8573142ca54525046897a462140e4cf04f27c328e22dc474c9256628389254a433d3d06b0774cc4689b1061b4a69322662b89295e27a4a9561022e64a45796110225e928bd194a489513615e85810233d2f28a4b8af07615c858830d29e8a916e2c224a4b91d26a5cc268a92de4e4194c50812841f53d2529992b0c51fca709f89e2ae9798b27226694894a8a29c4a47b14f60c29d2b15e2563f8399330fe56c571292663a8a929a204a3)
(br 81
(k 3 4 0x166344538c5)
(br 91
(k 6 19 0xc50c5157474aa92b10652c9699e25a57899a26226a6862a4a30c5e8bf12d27a4d49294d4a4474950c526c48ca7)
(br 103
(k 8 25 0x86389131ec4749a8a798a9c96107b13d3311d48c418b30c51cc4c93a62c1cc53c9e8c914f47533246555450c925e27c8989132e20c5987314e4ac578a92ac2c28e8a7142414958812145549aa521021029992949429e23a0e26497f306b3a66554b59575ec4f43392b29a55c8992510e2bd5f0d10ee42cb592b10627c59ac60991262cd4f2ce5cc688872c64ac12b2744c89c8e24a4b092d18a4bd4f4cc4b48113319c53d5f0e64954b09693e55448814e4f89092e6292b0a64e89092d5145549ea6a07b14252d6118a9285095e20a4949c839a8a21cb302527a4e4268c52565f8628c90ea0f69a9392565248294534414e5f5452144f44f52b19212e4e8912723444ed3529a09a29d2d4a41cc45899272324598912ad3f)
(k 6 17 0xbd25a92818a9c81ed3f4ac9aa522644e54512b24c515570c512a56c95885a4ab8896aaa252554a28899330ae1dc5993e4ac57a9e1023151d2fc49464aa612d3448e895274344ab))))))))
(br 91
(br 85
(k 7 26 0x8b18a1b53307644c9699e0ee3e88c90623ea689c8772bc2f8870d6085314a8862a7a1b49912f28c1b52708725424608a43ca18671461ac4a8d26284a8da4e88f9522725283e86925c43c9b17a1ae2742591325626c4389127a1f45292729a19e8f8bd12a17ca7)
(br 148
(k 8 36 0xa692510a4eca397b5849396912227c519431062944b8bf23a12433d3d1361d424a9792729c4952b2422869a893a3e097284bd1390d74952309d24a43c5786d12e4a84754d25a15e6baaa1130929e9252c448c13a8e94230a9692530c614474cf2464ac2c53509a2668986787619e878c8a3e1d4b68bf8fe2545e9a21554e449c9990f24227c9d23a19e9792531443c4948799e20c5195518626c4d4b79a224aa18529334ac1ec9505f99e9d93d28e25eb487514e26a93861a3e24a918939232da43c8f84199e628508d726a4843e8c514d48c5293a14a5e88e9552c643c9184f1234e44bc6b8bd1869394d4b457)
(k 8 20 0x24a2bc3f867067a664589114649c4f88312a07b29c495231332844a88ea1e5f8c309193333ca391d17a19e3f9ae0cf27228c899275349189ea5a6883687f14e5549e90514627c9391d0cf35c5e8d11d444c4189d9a24b8978a4a461fc26a5152335c29a4bc96a7a484958710af30c918f627c2c250a1e272aa8b781dc298f69386715128c8794b13e6285184cd2712a5bc58a4643c7d05794222c3389f2aa48d1f0a103b93908e628a10a69982bd3929e1f5230762668989192e6785085844d92b286998a3314898950cf47c48d2713e2f4a727434413325ca120a19c5788b1a267822c811421c44294e14e5e9351362c4a5)))
(br 78
(k 8 29 0x3493e50c908832ae1343393321e0d4d715621e03f8e2475290a15844e54512949c4fd3d04c826ae6474828234b41fc978d251c2883bac20f62d813c7b24e1544a86d28e4cca107b27c8798a29e4b4af93f26a27d4d35c35cc90d729221ca195b2766194621e528b312609e5e806a43cb694527a21eaa92b09a254d113628456cd70ea0d11ae4f49595524e4081316626d1d28c1ccbd0d6414538c92bc0866b92e1326e8484c52928f83486292f1dc9e91323e1344986d2422cc2a8af102534cf)
(br 81
(br 97
(k 5 13 0x24a1dc4a41b496a462528788d2863063d98a49c25d0b10b2bc40893)
(br 98
(k 8 26 0x4fd2913f2e6929192422349e8a3a3a27ebb84ba9627ec29051834ec8586ba56097017b16584d72ad2f161252b482524ba66a189291d2764bca584f2d250cc188b0971ae9492b51425253d6d35e2acc192b2ae1dc256979ae2b83b9330fe24c9494304c92eb088d27a4144392b49c2e23a827d252ae42855d2f0fe49c4bc9e84ba169693228425c9317121c50c7937425e27e1dc4f2ac0d2558be1fc4fd29094a5a50a46123494bb91d2921dcab94f28624c8589f2b64cc4ad2725e4147b07330249cb303c9ba1f49785f2321663753d23a1fcb088d29255ca7)
(k 8 39 0x4944189502c2b392d10a4944a99b2fe5249099730a4d4b8a5e9393f0859ba0dd27e27a94a4e234919354bd472aa1ba4bc5986924613d2b12f57c4d85e95e24e38848c97464166978c955c09d7d29c2bc730931ba87829cdd2464749989729e1cc4990f2321c45790e15e2347f0dd0a72a408507b4bca7246294bd2043989b1662543fa8a2529c89296210642cd103f9a221e5893e0968f61fc5492527a27c458870f22043aa524643e8951ba514d70d712e374ab)))
(br 76
(br 110
(k 5 20 0x14508502c89310b33c57ae24ba4a0e6a893927a256c28508b31b422887a9a2545488113347c93943)
(br 146
(k 8 25 0x12d25e48ccf1ae1922e852a161268786b8da25433c1ec598772462bcc285d29a2941ec5986725c43cab93b23e52c4653f0c52ae418af1932cc5299e0422cc6d15224c4fc9b54c27c951cc25c5894d27a1dc4a88715e26c8f8b313e42cc309327a1ae3f97e12b08713e5099e15e618350a11041c85789a0ea4984b9062c6a88399362924b4d7067a7e8c8498b225464827d2d31407542c62a5a87840839232194a5a9a07b3148f8cf2354509349c25a4f4cf0d20d49f90513348c9d8af03498a3884309789e0e49586517c33d1f10649c4a8679661ae3149c8853243249314a18a4d8598b11b4ab)
(k 8 30 0x1dcab11a22627e2349f2424ac3c83493f07748cb1816a4225e2e8851394d4ab12f099a5a4696324621ca385d58416c7b31433d0b0ab24c268558da12e43c109861564ed1f0d70a998a55aaa26a2ad4d0a12bc35c9b09a99e2bc9396612d2926286d15626c5293f16621e268af23e24ca6861a6aa289a862a5e64818a6ba7a4a86287729e2142694d15e51493a0a18a2ac9387529a2c449a8625e4d4bf007b33ca6ac249d2d2844a8b32aa50c8583d12f5145595119235c81)))
(br 110
(k 5 14 0x8b0a917ab09850c64ac4187308349c1dc41a1e14c25c9f15e18a4fc9b)
(br 147
(k 5 21 0x9983d840a664aca70fe1f5610ea35c5895112a2846488998a50c418c30811cc5290b)
(br 85
(k 7 24 0x9713307118ab092d1261943481a4c514c5ccb115229ac292133c25c6293b0fe43ca193e18a35d2b13327e8f88793f25447c1f97a0d651c8304092e1b43f95b0e220c498954641e48f93626a4849590f27e20c438bd12a6485394a13335caf)
(k 8 25 0x29c1c853825e4095e128a510625c1c97a0251cc9b0fe23a388c30d717a8787d06d23a1cca101286787224c2e8bd2fa167584b197d12e4cc95a3a2a26b90242c24c950fa5f82fc67a8a26829cbd19e26c25c679423a8678af2c42041dc9713319e57c5886712e29c918732264bcbf0ba17e49863ca11061dc9789a94e2543394351c2fc44c4fa1e1dd1f0674ec4d43382e94229caa94b2bc15253873126167152678732865348f97e5ed1d08ea5e25c5893530a21c9187525643c4993f2f44bc1c53f30a5549c8a50c644cb1885a1e256918830ea1cc4f89326c27c27e1e94325e2c4bf0b128424c670ee61a5203b8f60e4650fa21ca38d70ea234ad88109f2546788314a648a38b129252c909450d655c5080671b450a52b68cf2ae35c2492d28a9f85fa4619e4689492b17e55c4d89528a8e8619730ee5dc6786b1ec5385f84925cc5))))))))))
(k 1 0 0x0)))))))))))))
(br 100
(br 139
(k 1 0 0x0)
(br 75
(k 8 43 0x53a4a0598e214e6a8fe23c24e9aade57511242245071251aa454ae9ae4ac4c50b28a0e249823a9a1a412522249d9f28e4ac4c4b8aae5e4d09812826a87d1225143555524296896a661310fa9190b27c41c9292b2fe27c9994d28c27453898a9a27ca288f0fa5551b08888f314bf028d4312a454c529a4e428e8393f4945384d0d249c969332569e84fc3e89295748c8d89112a5345193d25a8399613f4942363ea561b4c6862a7a35ca393324e24ca696d14e1a49699e27a444838d7246246455350b6a2293891111514b08659111ae49c348932429291b095535131152345741aa83a5a2349e92b22620e6287b12618a6590b12746c1628393e0b65194526624446d152941313553b13a1849e9812c22544895128252c35428d4349c838a298a6e85189a93d41c9992109a32c41d230a3196a286292b23c2fd1b11120e4e86e8aa24e9694d0fa508274cf0cf46d0538c5795243c4289925e464868bd)
(br 141
(k 8 38 0x651050fe3549f14e49c99a4a51414a1c4268b114e515252fc24ccf0da454e322216407f23e4f8838cb14b12516c3d853ccb22d572560d2438b312147ccf067a4a354a30cf10e1a43d88f1863546d08720c1f42be2ae9da4a6548f2fe59ca297e16747c95925454e30cf24c38c838c313224c28c4999e48c559551962444fa4e09db0a564b393f2528f95525649c48a0a4445e51325e43c5398a10713e235310e3494948b113a33c478bf2aa1c6829150fa1c62c4268852aabc85922258452a9a17e4144990724a2c48888d262574950a190729e5843e92b13a719450e347c4151314e234929422bc6b8d12a4c691d2324f4868bd)
(br 106
(k 8 34 0x7f23e23e5c49d8a719644490a4a2ac4e88f98a09b20e57c968838c223e4f93311f48c41ca711a3fa7e51c8988b2560a68fe29cd718a17ca088527657c3d87326a21c0ba1b4c503f90eaf9430be4fc53862a8248d0712523e25491a5a23e898919169385c44aa961265386d13a3144793f42c18a8f8950951b4558870c54eca29352662da9594d25a5188f842887196519330661462d8471272cc0814b5251965386593e23e8384ea8a14627d2b374e300fc9989310a16ca99112264f8a747c93a0a344579522fc9790f23a1f48c90d)
(br 112
(br 98
(k 1 0 0x0)
(br 84
(br 110
(k 8 27 0x49414623c82851a8a9e84f52728a859411634e4a723e146a58730b32bc4f53311f06524a24ab08af29c99a5227e42c3d9331ac23c51a1e0fe47c8504fccb14e42c8fa4a51c3d94b0c610a4f4a3a524cccf03999e52c3084727629c5e93611e68867a9e0a325e928472d643c5793924e47c67a5611f4f48589e89b0c620c5187f1966a44f46523e02513451945106208468c292842892a7a2c853939414990a2851a7a264348cb0ca2baa589b2c25398313e21c42cd72b651cb797b1272445786d12b2524944f8af4ccab88550c27a928cf2522944287323e8384a49e91f2ae35ccb25e53c579730e654c4bd3315b43c4d92b12741c9d)
(k 8 39 0x1ae2bc097a7e234ba8830ce48c4fc6b07e574a384da2235c939160541da4a0d42685915e5384520e15428a2551d1a22da8393f06a4e86b8bf28e49c878670fe4e44a8d117541ca2a6a0d732c83aaa14248c9388b07620c3988713a3a80254943a94e51c6b89b15621c8b21e3444f88d0fe41caa8951f40d713e2bcb0a3a4e9452ca27a9f8752ea368b305505520e3299e1232843d8cf06a1642f91309a24c24d250da4fc4695512a1d48502151f11f2fc5988d26621e48c3a8bf2661ec979962f432c47a1621c579274944e8d129407a9e94509a4c84a88394e344a30508a51f4b79451261b49e8a292a13d47ca700ca88a3e538412f253cbf86d14a5ac9c89913e50ca393a23e578889a20a732c92a4e28d05))
(br 73
(k 5 16 0xca1cc1e89b1ae49c2f43d90a26482a4a33c0f65e87527a57446a221b46889d0bd13a33d0d)
(br 110
(k 7 22 0xa1ace25e4a44c8468b253859a3e14c4a4730949331d4a694128a0d4528850ee5184f5330e650ca593f2ba22295aee1968684a56743c296979810ce59cb09552b64fc9d8732de4e49983f1465748694355c4e4ae86111a23c509291532142c82ca3e2f52510d23e159286518731a21c44296f57527)
(br 136
(k 5 21 0xca4e95d05248d5b14e4143c8752aa4a42f87119e1a2428b30b226446925)
(br 156
(k 6 19 0x9d474929965093f11e2645f849c494d727e82a1610ab68a7a1e27a978329a24d4aa8538cf46411e4ea3e28a4748d)
(k 8 34 0x9388f1ae55d6512933c9e832a4248c4ec94aaa2461ad3532c9d029c2748f2aa3d8cf10e0ba3c8911023284c86a1d44d0be2cd0d0e205bc3d8670e23b8b314e2fca192b4bc4794b27a06129c558bf30e94853a4e21d0d0991fc625550a5a1a43d3502b18949ca129e4fca5049c4d4345392b1365b4b095512f06a2844d9a243c4bd450fe1d46b85f1664fc2c87128c4d4a293f2564cc68a0a17a8585350547c09a414aa92719e09110ea695d0a214e244cf20a2ba91886a4e6593a17c599350e28e89391d097a1a5190b23e5548d12f09794324e4cc3a83da52165612821b43888d1324fc5293528485091a0a514358732a242cae95b27a4a45986119e10a19c5187b11e29c3c9430ee21a42c9488513d32cb3a5e21e5f91f24e5281022146523c5197a9284bc4688f1ae5390529e1b442852a1e53408f2f45298b0e61b455a5e9e829d0547c06d5dccb20a2ac504871022448e87b33d19)))))))
(br 76
(k 1 0 0x0)
(br 151
(k 1 0 0x0)
(br 94
(k 1 0 0x0)
(br 134
(k 1 0 0x0)
(br 135
(k 1 0 0x0)
(br 84
(br 87
(k 1 0 0x0)
(br 142
(k 1 0 0x0)
(br 113
(br 136
(k 7 26 0x9d86d4f455d2109a5bca291533a634be98a1f44e94f2664ac27a11e4389b0fa2ae24a4f4871864f855ade0da8384193a62895051a7a6b94d2ba8f883925256398a5a4627a898a717e14113541d6d146214b08d70c557c539232ba535271570e29688d)
(br 131
(k 7 26 0xa12625b4a686ea7a14a968a712d14b0653749386d0ea6d43e89525a18cb796b4f4a6a3e196aa8aaa8e2344f49d0aca3e4eca092d2ae534539354fc3156302ac4d94a4d48710633c53854c7f0c627c9a89325a29c65a7e51c518988ca5342e228c713743748d12a24e4e852962205251272444f49f9472fa5c4b59590854d44197326227e4f44989f29e1ccb593528e5c43297d2aa9294329a23496a4210e91913)
(k 8 34 0x928a1849c690f620498898a5a5cd25374374cb14f41414327242cc51424c4a995f28251c4886d55c3143394619ea692d0a3374b788284887d19caf8c34cc2963752549d1f08f99e3744093a26615ca994315f0734ccdd2c61ba93851a56238494a323428c95057047374399271965284ac33d1f4f49689511a294a694f28e50c4e94526a4156709c88f1661ac4d9ba10a4f86911624e3e84d29a5142156302beac9555f4c50da50496a6624c374a111a2749a8628a12a282852c82a4a9087312a438104cb24a4e4999352565b4a692d11a2744a9274540dd28d2524e24c509572661c48294e08d07f32ca389147d2308f8274628ce29d3f142ab96728e21c9387b2fc28c09ea4228d252144a8610851c49a8691260fa9986d13a5449888f0ca5b49591528a604b9939314a088d14248c28d2d35c196274908a54944a88d22a28453810523c5392728a244469162853f2fd13)))
(k 1 0 0x0))))
(k 1 0 0x0))))))))))))
(br 84
(br 118
(br 116
(br 103
(k 6 21 0x21cbf12629e9995312235c4f88f14e17a0bd2052b2aa24c97040aa65cc4892125a4543aa3217a1d4429421024682fc732e429e2996e232458478811424844f91d112234b094619b44c838bf232598a288f3142151b)
(br 95
(k 7 19 0x13b10f41c1115148282b95687a5a2aa5153909f3145294b042a5a8b8529720b94cc96a2a23a13f454839392824eca294b22e3fa560a11fd2f095887274445450bd26c5144d11a294414af1424b89589590a27499a422661174749095e41c9798b50c081455610a543d19)
(k 8 33 0x2e423c4487520e4fc43cab0b18324284489716c544a515314aa68479751262843f8839562944503aaa62949f8851ec4cc96ac21424e8529722329c852a365e8a0a5e27c8e84649690f2f44296129a1c4489115945249c8852822ac5b91d25a284af08789728e5e4bd14e59ca58b929e50c828a51125242dc3f91b276959cd2720d4b693325e475450a0a564749792726646c4e90f2c44a85b9194542e48caaa1562562f4a78518558de1fc459732c650ca5a5a544a395310f23c4fd1322e172938b141c9d92f20a4cc41c4f8da1568d89108920c27ca507f1ec5398a172224368a12ee204498852b6504588972341569688d14221e5c8a51362bc4b91920a59921)))
(br 98
(br 131
(br 135
(br 150
(k 7 19 0x474a317e2cc2cc6727a57c2cca792727e74c9c96f2cea088f0694ac4c8a0b121264aca791d27c2e40e649a76618ad9551864f54714f156276674c315c2e45854508f56c57c9f08f25c3c9891325bca38bf58c167505292de51513)
(br 142
(k 7 23 0x584bd9554ec4f54f0714a412e4494f2aa245570ba49ca395b03e956428691160e225c7315515627e8894615b28cb186b28455c8d88f28e2849f0a9ac24fcb396d2aa618339292fc4ec429453123c855c9dafa342a0a721b9142514932aa51c529631624449d89d9862fd73)
(k 8 30 0x22255cb983b28c1e96f2d61ac4b88b0ae0de9d9550fe27c0c31bc519732de398853562f41bc5c93b15b1e4b786b0ae67c2b0a364c28c5b4ac4ac8f05caa630cb31c628209313d1cd534ac59822b0622c518a9a9e2a6b684797a2564f895a7e38c589560a34444f9a72de5743c8a9a76b18b98a352c4ed4719d13d28251c958b127eab8949325cc2acbd44c2aa558c314154c4c885172222b68aaa96252bc84ed414f42964f5412f471a4e14108913d5053b14a94861a4e2645e9632965f82aea08ab8a229e889794a46149ea762c45556151418f4a5570ae4e4438438599261341c85590a60c488994ec4ecb112927c3485197a8d8c29731860715052b32a38c545472266344a54529617e24c4b94511e9d83a97a49c2cea0885444a1)))
(k 8 26 0x146a0a4e24e44428cc193e969732762229f83f8931644b49912d1391c41a96d1324587911e0e22724594723a5ec1794531e1145983e88b0ba2d85306e2944c88f0f4146a5abe11d10a21c3ea821815053b46c54c4c96d11e28ca393b2722964b48d84127d5511d2c41d4bd07f156111474a39592560bca08ab28c718449162ba8d8a08b25441b49692b0e6aa85d11e0cf2e4a99910ae51c1c4910d25543d88f1c630c3d051a5a1cd5f04591b504a38851271cc9f12f0b92229693b1c6a580e69694651c1a81aa561642e89f05d22c4795f514a109ca820dc268a71460ab14696a3a4bc5884b48991b1c49f14225a27d45054c598a31c452a521cc589220734e43517a07d2aca993213e3d8e30a323c9712713e1fc598b6ae65841d8398ae156aa85984fa26514970710f4af9630b352c4c97e04991325c9797b28e4acaf93f1869488f12728ca194b2a638c5c91b12d1fc67))
(br 95
(k 6 18 0x7193f16619c38ccf2ee59c538970ab58420c7b055a1ea2a2242c8b92f0958f65048e89f10f30c5394722e60c4451311649ca18a51c694933)
(br 136
(br 113
(k 5 9 0x12e12e559710a09569393914b55425c9c88f55cb3867)
(br 130
(k 7 17 0x2aa3784eca194f56cb6a5212e8782de489410ea5448f95521ec29392929f84492b20c22424e5199e24e9f88f08915c15c2f09721c8b8992ac25c44d292cc4ac53d2707b4e4a594913f44c8f84baae2b65384b96615624e4495714ca88b29632e296851ae6a98b184ac730e24b82a9720ea5589591e1561985f2a259c44c8b0974ec2e5170971562b64fc5ca5610e94883272166b389903225219843a3e1568b95143d3d)
(br 135
(br 80
(k 5 13 0x27e35c0e89308912d2924b91724e1b45c8ab08f47c3494627c2e4c3)
(br 173
(k 6 15 0x25c9391716b21cab0e64b44ac9d89727247c9691e13411c5591f2a615610e449ae2cc2e56709755d3f1531129484796722e19c530ab0b94acb792917329625c8f966aa86b95315c112558730891bc9f)
(k 8 25 0x6f23c53d1b1325549684b8b314125a4ac938990ce1068f8bd1cca484b91e5180e226442aee0dc5e85f0a23988f11620c0e92723e6b84398615c615290b311e17cb911b10b1326e458c6713f614b792921c28cb906755c4283396227e5e84a4730be4ec4792610e1721cc9317a4a48909314128cd708511261859a2e11e2ba7a27c25c15c359ae62c419211660dcc389f10e45c9395615612e2ac948c31062ccb585107e0e6438c8a361665c91724e15c2f0b314f28c1d09328a2e4bb8c315515649ca31744f44fca319c4f88511209e9ae4b41c4974fc2aca325245c3389f08330c07a389661320e8388ab10a1bc438b313ec285bc9763c93afac985dc6b95325a4a49589f8be3788b2362ee1266b9061564c85591e0dc2cc470d715c166618d7156ab91724e27c53)))
(br 170
(k 7 21 0x6148589905199e9e827d1b22e50c418c32161749487314119e558994ac21636a9619c458419291851064b4a296d2724a42f11e4b833c7122e63c531a713f25649c28ccf2162654f12d0c42e94b14f20c14217af630c33c730a62882c69594649c2ad4b0ce0a64590b56c504b3)
(k 8 30 0xa28872c60b94accf1164ec17c614a9a7e22cb18c292e5851d15b4e4a1845a2611233c9393ea089f8a18438e65148988b14e05e5c84398619e2b93b09756c4ac8f19b2ac19e5188d92e30ca98bd28a214a195b35c46c9f504a112b15b11b27e52cd492116d5452b2a630c8588fa2619e539432ce55ca7849a5e05e5e855a7635e9ca824a430a1d4948972ac9d92f2c242ca194951573067a824ec588a0a7e45c5048d89f07311e27c9711650c8591716d44c8f93b25250abe08505f2ac8989faa65d44e54525e50c1b48f504b68671323063d9912524182ae4fcd70de20c4f81f4cf106c293910e56d4108757c3691714c33c4f97f3261d4419532864a49c92b2be44c4391715f56d3d02f11e1f4348c313e54c8596722e5dca587b11327e3992f0be0ab28c1d02aca34accf055a7aa28559162869385c42f4a449c5301ed3f4ac8594525e45c8988b2724f4339722b635cbbb229688f9390974b4b3)))))
(br 141
(k 8 28 0x47c23c9322e53d0f05e1cc2c8750a985947190e2ae4e49750425d0b23a14a23a9f93913242c8fa7a12eb3848a2e8794614a348071272a08e321658ca79464391d25e45c4985711621e3f89720c10e2f4a352c24c5e91f24e9d811e4190e15c4988789325c47c2909d92e53d412cc10e558670ae1e49390a30a16c25c55a1e282898712ae52ca194f0ab2144fc6d0d2644aa9ae052a3e55c5594f0d28788527c2825194f23a44c9393b0930438692161b50f0e20e21749724e50ca34fc4fca0a96146ba86b90a0ba7189f28427ca715510e1462e89f1120d4428572ae3d89484ac3504389f28c7106b142428b314e10a4745295529638c5989f15c28c910d714624c598531c621c3e93d0e622c3f95723d4127245c0a128c244932261544593b27a2943e9390e638d4125c338518ba264cf)
(k 8 31 0x9683aac24cc0752f0970f40f5510a22c4909325144aca10b12acaa89995f2a633c156244859170179265144792e2c41b49525e29d390cf104504431721ec288a51292852b02c5392c2a989c8bd4ac4e5570d24842889594257c1cd3321626643d451415554f019d2d244a88b125e9e9460914f4b88cf15656c4784109727e33c3095527a1a45e93b34295941414021d5b2a69f8671ae27ca29172764bc5f4e449cab2564cc0c98505e8b113e24ca31b42188299e1443d8a514c09312928247c59a1e4f53910f24490855ac20e64185128c5093b22427e55495a1e23e85895aee45c448cf25e25250a9609f87943c9e9461ec67847a5e4289689f94125e42c5388294125a9484153f54c4ac559415845855503f95621ca50b9156a28ad8f6518828a525e4c851966a18570a127224c9d83d12e20c339550ea214e3)))))
(br 92
(br 95
(k 8 34 0x5144744f89589c95508a154a090529a63c8b92b05b55d430fa27c7b21e13a30c710a18e219850c6725633c23022c594e46190f5cc06255d551cc718a493f44d110870888b630c38a0e2684d94a0e22046d05b20e514a3883a1e2943997a20a16719c9c852a86515074ec49c8e8444618f6514898e343c1e89f2765089391113f5145e8a118605b1ec9d92b21651c5092a59452a5e4cc04fc9c93b21e4591aa292b14521e6191344443c3e91513e2d82745b4cc4b46d10f2f427c4a94221e5296e11550caf)
(br 107
(k 8 24 0x2dc444b3236614a88a78f2205552825d4b2888a2a56c6785987953424c711462242365851529a2665e9490ba4b4234751268c83fa860754fc8a89f92a0a34b4ab90f4ac28d5b06d1042dd4f10f0de50c4996622249c9599e1462dc890b714d2c215c678731662d90f17a2bca88810b71c54b08aa368c88882da3e45c939192aa1ac15c7121e54c234228a896e1747329212a4985b95e2f5392ac0a3504b09331221d51912a9781ccb32ca4ac538af13e1561fc4384a9265188f12f12f236475610f22083a95556c146598e216e6794222229e8d93925e5048f8888af0912ac5389d13e28c3c83a9421bc1b455a9a0a62f83999e22cb705ba2208791a0c42b8a74443f8af1265994b0ba2366795110256d3d0898932aa56c51a1e5249787f25a47833c5d21e1fd2b08b0a99112ac2e9492264acad89343c33d4b0fe2825192f22416e2cc51a1e3389494145545)
(br 103
(k 7 24 0x9987f4649390714146c2dd3b10724c4e8a509996e16e1a90724e22a8d823ab0a82ce9890b72ac0684792d2c65ccab92727656c4488aa5653cce94927a41d390ba4688a97a0ea8889f88f8b346c99a8a16e23c1560b62a92b23a4cc439152dc244a722e49c47c670f61fc4e91146c5284da9216e96843926aa84f88c83d9071c63f9451d44592d2ca23ca11270c1a4e3d94b08b2964b56311e234599531394cd05)
(br 56
(k 5 15 0x14d1125b82ea0e20a458730fe59452511107154444790da504978a5)
(br 94
(k 8 24 0x2245d0452520ae19c4fcb74146191321645c9392d444a384f53f22a2b6c88352a24b4b69414e42dc6d08f58421ea0a364bc4448294221e14928a879752a216d1127249c272b6a820fa1a8baa5a286bc84fd050fe49cba9650b65053d25e2da8d895ac24547b12b36a1f4479152924f4889172760f49792d0a311b43c5506a49c3387f41c27e56c3684d2da9c92b4640a12f20baa0a1e4ccb18b6b0a4ec8994325e54496a8a464a396127aa68488a995615652428c2dc41ca127a15c5d15324c1e42115e42c174ab29230d0f0878f29ca8a10b4b43d91b5848a848a323a82aca307943ca5)
(k 8 25 0xa108e17c8e87f444af90b28e29c414b729a27c20aa185b1661fc4593927a3a89d14a25649caf8752349d845a262562dc5183f0ea1b45284d27633849ca09422cd0712b12a54c9c9572924ec41c438a28e60b62292b15513c4b4670aa1668288b04d224b71360ba498ab8a296e12a8e89fa5a2ae2e96712919c2dd2b10549c1ed074444149f06724e21ca28fe0951b42f8b3a0e42c4494604d41ca543c10f4b41bc50a9a414b711f4e447d2712d19c3f8509269985b8a72661fc4aca34bc07b11241d0f11a5b893095284409652ea0952dc498450be2e92b13f4bc4e4c28790ba2249fa661545283da4e1fc23a508a383d9424a96522a282aa99d0794e4a30b741519))))))
(br 94
(br 140
(k 8 26 0x912942944714617458852aca4784d04791b21412b0b649c3f90aa095624437842b2a25e2e847ac225c3d9072241069793610720ca70ea08f2944c885204225390aa03d8992568d94e2364ac3c84091264c2f95123cb082bc5391e17c5107d2ac1564896e11b29d070978fa5bc5793612f14d1462651b36a584a492d20e418af2662082c251d7d29a1b4266584ac91314a51d41134da8890ba2144c90731a1063e80744192e1749123c214ab165150558d65f89e891102828a1)
(br 76
(k 1 1 0x8f)
(br 141
(k 6 22 0x62c9f9072661cd452846794d06a21452cd72e24e487861443c8f214a286712629a5783a92e1ae67912154224a522a1e45395f)
(br 150
(k 7 21 0x26c4aca11ae3220750b747d8536a2c26b86ba9a50a8a654284410a32866250507551c5156522a2942ac5b90a2222ac5b9b52f22141a96129a27459085252584bf2e210b4445598b23e35c4f4b717d292564d09712829f889aca2745297929a87939)
(k 8 30 0x44c22a9f88331a5d4a5a5688887a9a294444bf28a50c43d0715e282998a9855c972ac8588322e4e49994d0a9a7e56ca68a50b251423d3914d4cc8b8559062c4a8a1e11e408a0a961625196102155b4444cd4d26c444a70889434acbf14328283a7a2a613d14a878752244d11120e2bc9c84d0ea52cb38d723e20c5f87a10a0ab4448393343c8b9150b611e3f89593a0e63a8a51e44fc087ade28d051025f4a996107a634baa925145d4b095b2caaba562a69984ad112ca54ca399e0eaa68a2a0e5080fe558a12246b8bea7a19c41d0f2724152701129f91328e49cc0a0a56c518812ea1d4209792c25353d14a41c8a81507a1e52904b9270fa5f9291464f52f)))))
(k 6 20 0x3e90a5593d2aa0fa2ad072fc2bc9d06754c718a493225c99883a3213a5b84ea5e46c51820c46d1f0d224c57a3257c4a89d28a524ad91511a45c4b8ab35c4648f)))))
(br 139
(br 110
(k 1 0 0x0)
(br 130
(k 1 0 0x0)
(br 158
(k 1 0 0x0)
(br 143
(k 1 0 0x0)
(br 162
(k 1 0 0x0)
(br 148
(k 1 0 0x0)
(br 103
(k 1 0 0x0)
(br 133
(k 1 0 0x0)
(br 116
(br 138
(k 7 24 0x13332ca49070ab23c938a314a3145388123614a2344094d23a2ce588aaac24fc1984ea224b45b8b0a0e5f85891b0bf196889354c41572a25b4a692d2fc3f91d274838751162dc589491265bc5589525c25cb388b28e534a893f2922c4438a30fe29c599072be6a84991118a5c8458b918a13a5f8b748c2e448c8b04cd611fcbf0bf1022dc5889312a4b8578cb35543)
(k 8 24 0x25c5590f1665746594906a9965b4bf96727e48c14e32cd52ce98943053a868e84b4d54642bcb79492324444c89325426c558cb11d464b10448e22c43796f29224c538a1232aa85891111a29c3550f3444acb911d2dc1128e97e2aa8d85f8538b717e2ad1923a4ac9f8954d53306b859cd52c4bd0f21aa9995d0fa1944993507d2848788995625a5f91b1352e4598429a20fe2755512aa3843c579494cc3a87f12641c438b316e2fcae9472fa4d45e94a0b34b44b4ab087a5a5f8a532a25ebf96707f4d4539270a728c2cc5388914a4fd6f08f2e44645386523a5742d8ab2ae5245e8b91366a81e4a341c46c558ea21e458ae855a224645e90f544c5))
(k 1 0 0x0))))))))))
(br 116
(br 138
(br 103
(k 8 25 0xbf2c44683f96714622cb089b10a25ca5085314b68a709987f0fa2d9510652144b86f0529624685951b12eac8c54940fe10e4b8912c246cbf29a2e428a2205fa4a21c5387513632c4586f0f2429ae23652c6b95f46411a91a2608d4652708d24c2ccaf02dc196958d713658c978735f4b7a7e3f8a72a622c57895aae634275331462448ca5a08d95e126a38c529a389450b324e534b92da5444684fcaf1362a28d8a8a4e4b51309b29c5148da3210a16c6597e828ae8ac8aea0a48c8e8a72143151112618a518cb1162565794b2c254c2949724e4b46ba9211a2fd07)
(br 107
(k 7 24 0x5d06d0fe41c5b85fa661d4b11021622dc8d10622c1951b145524494be91b2a21444587512212c8504691b1125ccb09570ea2048992b0b64e8b748c518b90af0ab184989672fe22c5c9aa0ea9a85c92625a2e51105b91a9384e86a8ea494a89312221f44395f10225a5895511a22c5192e2f62bd19)
(br 70
(k 7 32 0x24a0928290ae2dcbf08d97e9d8fe05423cb10b125c1c23f89a48c3ea7e08da7e2c4bf2cc968a4a2220c3a81895555720a57c559470da67c5297b246ad84bcbd95b28654c8da7e928529060da5993a27c898a70bf2e445842821d3f4448c8b70da83829907232118930b628c4a927)
(br 131
(k 6 17 0x499110ea2244d8b3226558b72924ecb192710625c8c8629112c25344744b92f274b691904b93a9694914e2e4bf)
(k 8 34 0x97019c9d2bc5c92d2763148e8cb09d92d11c4e83f88513a27ca185b0a51c29290e09d4957709d5b4274429065240d4309622560875257f25a10e308a3a6250c9281a9622949798a23a1228892d15e13a258611c213a4c92f13e2688d87f25e4ccb694d1334745f4b0a5a154b188893651c708730872441fc4b0da2946706115e5c8cb4fc5bca28659110a2184968fe27cb70a58b1514969612365b4418a2996464829490438a52748289b062524a38fe6344888925c2aa9888e9470fe4bc308c53465fc445051914b4658b91c24d4b7a5652459c95a462dc1c46592d20a46c545112924b895a960aa93ab093b18a47497a662b6a1aae5f8751193544985f94e22c5184e87096e294328b92321cc408379aa4fc2663893529a5b48c931222494a48b914e5848992d31a3848d8811262c4598912be1bcaf49c18a2dcb08910de938b92be28c4388f232514a391b1062ac95)))))
(br 98
(br 135
(br 153
(k 5 14 0x9b09a16c2986b32e29e888929192fc1157f13117e9d8cb16d19ea484c45f91e28c5592d0fe5e927)
(br 147
(k 4 8 0x10524a20a8e93b25a32ca3883)
(br 101
(k 4 8 0x2cc2e4414cf55c4188f09b49455919)
(br 131
(k 7 30 0x9a51c9797f11252ca7955272614b3a825c45c8912325cc214752a648c528479621362b65597a2722f4b085b2322b69688f2fc1614fca2a5a888444b884ea5a6055b2722945049697a44cbd88eaa62b6919191629d8474ab28a274a385b17a5848985e972bc85589f354246a2aa228e2fcae91117a1e531)
(k 8 29 0x2ce0bd44c3788526c26c2f2ee0f22e413224c792262248c863162294b389123c4d88e93a132429110339263796622c51c24c9b166474459111ac11e3c82f1fc10eb3aae19e10a3793e0b351c4986517a1f45c8730a655c4489b20c27c13eabace51c458a310e1e45708890e2157f08997a112429112fe5584751120a2944e93903ea9219e8e89d4ec55d2f0da10a2b63397a17a8c82c4bd13a21c3892f2aa1842da8e2ae16ca4a5a292073236a499e294368bd25a2744d0bd09d444cb9770cf48cbc95116252c9788d85e8e62ac4396529216242a8e26252a4a5f84491d07f28e5f8478ca2a69682ba7e10e8980c64797a4b4498da0b62fc53028a924b5570de1574445c8a32a62949f11110a254328b929254c3c86f11e44c458a512635809e968750d61bc872cd4f)))))
(k 8 27 0x17a0b34147928e16c8e92d27e9388f08e91923c1c51b0de4ec9184d1960f25395711b27432c39a4e0932361d5051224fc96923276898a9927494b0854d3311d55c599132560e6c3888a3656c4897217a52d4514541ccf15724e23c6595110e56c5193e01b91e5181c51117a9f85b1364c44a94723244cab0a72364fca286f24a2e44895713e49d2f13314f21c46d191414745251107f5dcad8432462faab8651572a22b81ec7f57c2789286e52c339671251652928d97b0c248c8896126250c21d770da6344449893a23ab68a3a5a0ce46cbd0a528ead851488a4a9989d9510a8a928d9332c25b4a1aae13a05b5fc5451146c5e96159d3f04f8e629446c2144953f51c7f23a4ec46d6715710c2589686e9783f94e09d17a26d110668397e12b0e623c6a8930ea2948992f1fc0b2a4a9d84b14e2f4bf25624c89a3622c8c89393e28c83))
(br 74
(k 6 26 0x1560ab21e494509111c218c6886f11e21c9d0a22644687f0f62942bc16c972c42746b96e9986a94e2669a858a0e13a2bc4394714e2343d8a51a2594ad89127e828b3)
(br 103
(br 130
(br 140
(k 6 15 0x46caf08d91351cbc97a17a5283447349c2f6509661332bc5bcbd2f2634c090211b2345295b2ce21c4d89f23a1cc9316e0a753ccb0bd282a2875)
(br 135
(k 7 21 0x166a9a4a3025c89132e2fc888b2a46266a294115328a968b3a4e171274890cb04dafa594625452a24e89693e1ad310750c2594449512824cc969272344cd6f0a49572fd1b04089d49428ea2a624b454d2732e17a8d96f0b91ac5b8939968984f8bd11a32c5c96f2665141d531133474a51450bf46cd1)
(br 147
(k 6 20 0x4ac5c4cb54cd999d04e3443f8b332e2a68991b11b22654cbc94b53c29c99957196a8895afa066c91a9e50a26224a8896a2257c4b8b717a28231a3f97b32c4884894e55c998898d63456f)
(k 8 26 0x9f9894aca88cb9134942bcb911628c4fd4b03f91e65cbf8bf29622c51abe62c2a24ac8890e12ca589317a19cc597722657c2fc5192e2bd1b1251474ac9b04ac9744cbe98b14652d3111b29c13f2bcb78a624c46cb311b23c4d88d97e2565188b14eb9892895a8a24ad9899b3a14e4898b1115f44cd7b2c60e68e98711652ca9ace0bf2be544b697326a2bd3f25a4e45b93155c658b387112221cab8ab97e494538cb09b2e4a58a331654d5b044ca48b31465bd3f10a55c46aca22c5c93314746c5395b26227c65a4628a5f444c5782d94b4acb3a7e5445243a9511262744da66266458a70195114cd3111354c1fc99a4a14548d8b12351c0722243a90e4e4a295132e4445e89caf65045797709d29c8992b145246ab8439168d85e84792b46cab8b728d4f))))
(br 94
(br 146
(k 8 30 0x1368792b514a7887a5e4742b96712622c5795314629c5b9650a297e14a5155b2d614751457a9625ea98a70bf35c51c51d4544c484a2953112958d18a3a8a9192e0589712fc2fd6d256a285fd4543c57da71116645b9810c8a8a9892115b48d33044a1e35c3e8a324629e9991a17d2741fcd72844fc15b25a5cca98a524671c9d15367c6b92e21e5b84e91629ca793b15e24295afa6c4b18a365c43ca9947296c593502dab24749a95d29a5f4a788d0bf11a87896aca1bc53497a4260450a3213354c4c52d49c6446d4a293f256284a4aa6a8823d332c607f2c54504e62c448a392e2ca95891b2e44c3d97714548445895a9624c518a78ae19cb9840abe12e878a70892bc5292746c194918be88d43c5088b15e514b9)
(br 82
(k 5 13 0x4bc908a25443e89891d0fa534878892fc8d8b908a274b0881)
(br 142
(k 6 15 0x135185274398a2a9e28a878a70755249397515e2924288c90f41c43c5f9652562bcb90a70ea8d8ab93f32e46c9786ba462569390f0bf41c41d7b0a146465)
(k 8 25 0x42823625cd71671cc3e9314644284291b37a534cc9310ea9183aafa12e1ccb195727e53c9897d0fe5245397e2bc2fc3a92b0f624c22ca11361cc5797211e96a6a262b08509022ca11646c4d84487d4641893f0c2242969110b92853510a1725f9611752043508a0a1266b289714e41c9892715e4e842a1e2924c48391304146444ca48538ea1e4a79071ae4ac154b72f612e9a83aa32968479190bf1cc4516d0f60d6a994111b29c6f1190c244d9d0988fa1ac1c9072921ae1ac751460ec5388f08a4641d09717e444a989a232448af11b2e545090996234bf8852a628c5794909a5745c92f12b46c4d54713f25a8989aa6226287844d2d53421e21ea492f29e4ec89a5a2e4b3a8a11a6249aa0e2824b5270a39072ce898cb24e58440a3209b12d5144e84d1ae2249711a1ae508b91d465))))
(k 8 28 0x11a14a4b8af15543cb69270a546c2353305290a32ca48971262bc5b88d8af29624d310712e49089922249d2505b12346c9885f97224c57a6a2b68c88d9025444ec29e44c87a3241c4d8b3172214a554c1c43a85552b274791490b92be4fc9396531648488953494a884eade23a32d1915b2049aa9a12e5ec8795327249c8d88b20e4cc5794214a5d4c49552da29c888a114948c838a4972b0823a5f8652ae59cbd95b2be12e8795129a4c48994f27641c8c8792942e4751262648886f5142fc4292126648c518999652345453513b534c585f97215e8789aaa66342349351c1d4468b126656cb6a5a2da4cd41)))
(br 131
(k 6 24 0xb1055c9b4b46b8ea5e9672a216c4293b2ba4fc878a1166554528b751c4fca890f15616c509111462fc5b9a24d45c927)
(br 153
(br 78
(k 8 22 0x2e4a98e11326596f11d14135c4c951514474b122246ca384ec588528b95bd1d132664a28a2889444b08612fc14a929112ae29ca392f2825bcb092d11d2c52308d4c443c8d92308a1024452526229e6595314e82820a9292d2bc7b1311721d4534988b92dc5088d0de4bc5890f10a5b420aa69770ca21c4992b1322949d87f0de4bc468b1494b092349c4c4b294d1434b435d2b28a20a5bcbf14328a978828b924e214a994743c1944d1212948d89891b12e23a6b8879475149692125615646c95abe1ae29e5bb4e28aa58a712d4bc56cac8a3a1e4e4a588925611255aa627e46d0524e2952512314a1ae2e46527e4448d9a528251c93895a8ab097a2860852fd2508935c539a21ae1ae0bd35c9b2aa4b88924e196828578ab4ac2bc828e221c52825ccb43c23cb10d7344d5)
(k 8 25 0x2626ec4b86ba2248415b25c4948951425ca4896a621348eaa65881b44b9625043f8a111232c91b2e17735c4c50f2468c8494d746c56d350a293114656d191364b4a715b1969580ea889ae59c5394727eb0824a35d2d23aa28ab06a6d448c1a9112421e45092b2824651b2c24d4bf0af2c2194959450ea2ac9f90f2625c89a88ca4a48d2715314743d052f4232368a486b9622243d92329e28c25c22446897a326b88ca4e15ea794e5e93f0972ac27e4b88911e3984fc5392735d5512715e3c829cbd4142ac9110e0af29cb904491e879aa0da24c508e11221ec3e88724e29c5f92f3442e424c971252fca50919452f4958ab1722fcb7))
(br 142
(k 1 0 0x0)
(br 91
(k 3 6 0x538b91ae58455945)
(br 82
(k 5 22 0x43c9d95b11c339232fca4a8a234c595311626c4984b93e15e4ec8994f1268d8a31aa32cab927)
(br 87
(k 7 35 0x1123543f9572f42f4a710a1f44e9410e255428a4acbd8ab32a4c49d98b2fe54d2523224a13f4948c9712924e4d39992ea62cb09412fc43d3b12255d5b04697aa784492650c9080a297e878c8a5a2ac8ca4a17e9094f2865042acd52f41e4931129789fa3621e5043ca2611a1cc8d85b2965049f92b49c0454b48d9272c4d0979242544498195252742c5752ca504448d535c1ec852aa17e9a8a151c2fcb914d414598cb)
(k 8 37 0x11b09709b04b8c497e2ad7d2a244c2891b43cbf8e104697e6b88d92d4652551c4fd8d01364b94329e9294125663498a8ea995719161451d7510f5bc0a7a3615654c574bf43d470651840caa5a5a9296f1312a244c449851964aca49792a65fcb795b2b29f95710f594a09115142324186b23621435c7f0f624c3094f2262ac6586b91e6a88b08d0a28ca4b9465e86a9251969395506b9aa029a8c9ae4b9aa59ca98552ba5145f893a9255c9d89310a50433a8e10a479550814b42244d8bf2742f53506a88f4bcb791123244d5b11628c70891196538b310e2aa25a25a5893f11219d470b623c9d87321e1ec3c86f15624e438911966883fa0a1ae4f8b9)))))))))))
(br 140
(k 1 0 0x0)
(br 113
(br 110
(k 8 30 0x6286b29e50cd523e4fc9988b1311264b8952b60f421cab09a1a44ac7f14207f494a38d5214314a183d14247ca587f25a49c55a0e12648852d4712e4d84189923c26614b214a33145089292e22ca692d27c13e8f95f29a22c4695e20e49caf94114652c558538af4ac9690b14224a8f88f33c2c69397e17e11f4f4a2842a4a4c93f1261ec509071464b46aa720af27e20c9893e494969390408ce1fc534838a52629c96f2c655841a561cc5f8418ae23e4597721629ccb09718a33cb3)
(br 80
(k 7 25 0x32c236679232da4c47513e19623e57425ccb11f46c4e99e48c28cd706b8870d752c678ba2fe4f4c691f28e16c428a21a4b78ab11f2743a86b9462364a49097d23e9f83889d09f1756341c33c48c519ae938259112ba13e4b97e62865a5a19e1fc4094d14620cb70cf2424c4a69220ea468e1)
(br 112
(k 4 14 0x2fc28e8f8b12c62dc9992b24e928cf10635c51907)
(br 70
(k 7 30 0x4b435d230d752c48d252aa2bc9589692742c2bd1f096a3e9986b8a744c2bd0535429c7b09f46c2044899e5c849ca197110e2cc5589f12741c9f8969264ac4151314342c9d80c4d720e22d1f19e5c91b4c427ca513223c5182880914b48a8a244cb92622ac254af0c2224d52362646788a8a712a2250514a28cb708925c236678fa1724e88a92524244452a7a14a5f8b1)
(br 106
(k 8 30 0x47c5b92b28e4c45390713f0a5aba274969472c64fd072164b830a364cc598a315e2c24c52711b08b4b4b90b7196a68988359726043c83d2764fc5289910a26c6593905f554a186511220c4f8419250a307520c35caa95e5c84aa4626c2448f0b70e22ae5c9961723f8968ca0b721c891571574b44389910a4fa3e06735cc508f8ce4e88b12725c2dc5c52d15513e4b898a4e24e6b8169162224ea0e0b91b46585b8b910635d4111219447c9f18a22c83a2616e35cb32ac122578579722cc19c6512331441857a8e08920c494950714c4214b92dd0506592e2464f8b711e4fc95855d2335c2aa3149742c49caf2262e42423284747c5d)
(br 131
(k 7 23 0x4455528213e13e28613e91aaa558aaa3e1354b09f1742ac36afa0ab27c9d0a5aaa4d4af8a52fa1ac4e53125244d3d04b926444369132460fa519ae1415b4be890a7a4a489a7e28224a9c9231e4272494ab49c5fd1b314b1947106244a692d)
(br 98
(k 8 23 0x46c6b82828888f2ba4fc444a09332e6415432ee55821d111ae4fc1fd3945411c28cab0b665852c85aae16c339060909ae55c1e89d2625cc0f53915741433d772ac3ca4a1cc0b69088346d1f0d72664142b91b48c47c8dace17d06d23cae8cb2824f43387b55ca58a2a1628c9d867a7e46c970cf0cf0f2254b093928635d1f2662149e93528aa389a8cf0f651c3a93b2962a69288723693810555c5b155494cb9712865dc8893f47c1111fcc697120a8face23e4f84951b27e4d4a1a8e51423e9f87321621ca788d8ae4d44f94728a3489715d04951b16d1f27a59c4b95b043a768989ca166784e51f1212721949a897282a385f52b44491a4e06946c4b8831b449c28e49c49d252422d89f12722cc6a3e1fc4b94527a58c0b63ea7e3d84f488923264a283892e4d43690b35cbf)
(k 7 31 0x32c14d2dc2e8a524a4a8730e220a4e8812fc3a89b13e1953f10e51c17e454368554bf2c24c5412428f94526a48d1b27624c428244652261968f99e28e55d330bf44433cab12d07a244428cf0a0a2a4aa4e07b414a70bf1052144f9472bc0288fe16c2292a112559330e22145389f0e621c4096e194d7035d412aca3))))))))
(br 106
(k 1 0 0x0)
(br 98
(k 1 0 0x0)
(br 92
(k 1 0 0x0)
(br 141
(k 1 0 0x0)
(br 152
(k 1 0 0x0)
(br 138
(k 1 0 0x0)
(br 112
(br 110
(k 7 22 0x29c578938f652c9789b4e4688871392648389708720c4acbd12724424c4e8d125e32d0f04b9329984cca716651832ca70a72143789291e1968787b13a1fc4c8d119e85825e5197a24c49d430a355c4fc6b12941c29d3323e17a5589d0fe4e44c8cf51c2ac9f09f9292f442d0f2664ac839390fe2544e89919e28cd7)
(br 130
(k 7 22 0x8d0cb4f4689250659254cca296b4744185f8b74ac28a5bc4892b10e59a9617e4fa3e14ea194727225c32c2cc5385b99656c8993a13a3988e89122c5257512e13e478ab94a12e2825b8352469c8429a22aea984286588554d2515724a54d470ab234cf0a2a7e1964e86716e50c9c98627249424c19c5b85d10a4e9232166588f9a2938a3)
(br 94
(br 146
(k 8 27 0x47823a30c43d4747c83a8a4d41ec5b9071969488e86729ca991211e43c399060f26b820499ac22149186114a47c878734b421e21e9491e28c969621962bc2591d10629c3d02bc8f224590878d7186408ea13329c9390f24c0a26148920e35c538b125228c4b41eaa64d8939070b225c5b86b25624c4189b1ae27e9686714655809c49a1e25c5b84194e51411a499ae47443c28ca70ba27a6b85325621ca989b23e1ec5b8ea20e224ab0d612b2244528435c2bc9992b24615e9f84297e1ae4fccb29c29c750e629452c99a3e23e2bc930859961269f88597e4d4b28499ae8785e4b197f52c9f86d17e4849585fa1e35d07035d7523c4f4af2c41475153f0f62144596310652c48d2b0835ec12e498890da214618af3826c4cc98117e184d791316252c2243aa8e594ac8a543c52c9988392e8ea5213d35c6591f0b141c26c672ac1ae47cab14a4bc3d90b49c65)
(k 7 21 0x1ae398478a492e51c23ca9a5e50c5b8a302e93a54c50c8b14643d071074a53512114654c948b759429c94a7e15e242b2b122525945190716e2045588f5844d52310b04793f29e8384512f20e6b87b25627e9989791d32d3d21e2dc1e8792822464742229e9412765b49f8174d74b44fd2925c2226b8e611d09a524439475849ea6611629d1f2562525184e96e222879424d5450838ca44c9193f21441c2fccb21e4b4a5))
(br 68
(k 8 26 0x2fa4ecbf19621e4f8830f29289291613a938970a499643c5f95624c525110730ce2149388f1224ac2388717e5784186535c32ca70cf15e32c8889716e20cba8912cc2bc2152712f444879861b432c398658ca3a832c30cb71ae2c4baaaa2ac5f86d2541ec57893a3a35c8d04b99611ca38d72864bc9384ba0e20c4a88f34413419e5b88728e29d610fa1943988b0c343c215271060ca6b8a29a223c22d07087a9223c419471ae22c939812825e4c2a6a508a3)
(br 66
(k 6 21 0x1426588313e1966b8cf11e22c48c6b8cf15e5b92105b8d72843da6624641cb14749f86d17e17e5f45889b1225043c86508229c6b85b9423e8591a2186468a3)
(k 8 26 0xad9862cc938a71451a227c4594b15633d0716227a528839ae25a28e858791625f85f8790f620c990938d72bc5984ea0e19c2385f0c320c53833c7f12e28a6895514a13a41891116204651622465f820c9723c474418a10f22444784e9262c46b9562164c89e86a2b6166a28820579a2998cf09d41c5f8d714e2c494a6a65803b1149d33c91943186196408d706a1331fc4889910e22c4b8471d4948bf09d2cc8985f1062c45396e0a532c294b720e2cc4d89905f9965bc2e92918f2ac8385fa3e1ec25c8f16226659892936678410d229c6b865a222226883690729222c938d734a614a11f42721563e99651c9388713e2dc590578ab0af2dc45883a1e23c0d2658af1660a42089496eaa8aa9772462cca4a821e49d1252c447cbf1324a81ecc319e1643e89912a0cf28a25c5889513e4797e468a3))))))
(k 1 0 0x0)))))))))))))
(br 116
(br 112
(k 6 22 0x9e97a494c59452c217a8c92b24297833a1e24a43c4eaa224a598870b124c275271321fc9a8b71422665149a93f2a2254cb)
(br 106
(br 89
(k 6 15 0xa19512744d9192621a48288c905264938a31050fe124a089d0b21843885151920a18c3891b25c5294e2545c90f)
(br 138
(k 8 26 0x50c9d2364ccb087d11e44c2c49b0ca5586311a06a4993528e0e2af83d94e21a52c50d3f2c24c4a29492e255c4c57d2ce46cac8ae90d5448e93b12d21a2cea1a2e0b4aa22342684691e5249295728aa585f23a4ed2b1332861cc9b13b24a24a9987f14e4c459c99ab21dc0cc9daae27e1ae4e8aeaa250d4714714e8d9490978fe29d0d10d26621a92a9a13f2ae989332b65345cd0d08d4ac4fd4345d5f0539321324694d25a9a97e0658e22ac428650a1a6632cb992b0cb52c8d9530ca44cb10a767c469794bc439451468c855c59d4314327219686a5e4ac4344892f5444ad6f10d24c29d4916949414e3fa3611a1353f10d464bf2265284e89fa56464a889941425c2747d14e2344d9190fe2c527)
(br 82
(k 7 22 0x99a3222e29c2c50d5448e8912fc24c8d0a710d2c48e9351fc32c7d0ca4fc4cc5890d24222c9291d276a18475174ac2f60e21b4514b111d215331324d44cc910b143c2c49997d31a5a5512fc5452b4bc11a1628c97e478928f205f92e38899a861f42c88f14e0f41e4538c61254cc9593f21e2448d2741c44995625493913)
(br 153
(br 95
(k 8 30 0x1c43688f23453d430b24e85b08d0ec2747f21a4ac298450f2524658ab07d07d2624849593a24a4741891b08e08c9c90d2561949729212e5392609d3265bc8d2fe1f41e84787309d15c3c92e4145446f4b28111965248686525c55893062b484e8fe4d85e4b287f4bc8b95120a43c9f87917c9a81b54d2e44fc5e86d21452cb792b27e5248688f10a1fc4b92210229d1908ba9a25c5104694e3d88b93928225a6b9450fe53ca493f2765344652511714d184a093b2fe988a19172e42751b08ca8aa888c87143c06a4ba1a5888c88511b29c25c589051941ec7f0fa2e420ac08bd296594d287d1369889891a1960e22349727499)
(k 7 29 0x468790a70810e6234478990f21845b4d730a584a59672a25e84d0ca1f42393525c274274ab1c42f47f09724c0850c64c43e97a0bd29c9b25c3285b15651c9584bd210ae1cc3286f22e1845585b0fa1c4d710e1fc124930f253d19053a323d816c6592e93838832c9d26c4889341420a5597214753d0f))
(k 8 25 0xab0771fc9090d126a89350ca26c4a9270da1ec969191270991021ec899411721f447825456c6d4649d81b90a44c8d94ea387f21e04a92e588c25e824a9690f0c65e93a061264134bd13f06d4649290d27646c2650f0930471844d13b29aa181fc1cc3d92b1c45c9391b4a490d0711dd5111e03d1b44d8fa0da25c1fc9913623c2485d2723196214e07b29c7d0d213632aca21c28e4b90a0fe23643c86a8e24c8e93524427e0e229c9751cb791d04b89323a38a360e61fc4321e07a3193a2aa4948d91a5f86f0f209749d05)))))
(br 94
(br 118
(k 8 31 0x4649692e26c9e95108225a4289c8ca0974b5111135842224b97d1721853108a09754cb093d0ca2e486a8213343d4514125a9a893816cc29614c49d0d25644fc9728228225da51575444c5451134ec4c5391134d4a493d1314cc4c51912712727a62cbe96128a4b48894b28e4ed3128618c8987f126c78478b922663d0f15313a5284baf207f4c4a4919286bb84b53f2cd050414a394d0fe5449a96f44c8b8c2b284089892a12e9a9652c2544428a508a27488a3611325c4d94f21a464534a3a620fab284490a50c2153d16545c4c53505f2e45295623249c2143e8492ac9d9620854cc45ca52224fc14a9992d43ca29052824d4bf)
(br 103
(br 130
(k 8 20 0x2251325ca78530ae28ca488788526c528a093a0de2f817d41194224194512cc5140dc3093a524528b34c42cc2dc892324c4ab91d0b343c938938e64cc2f8f22365149a91908e28c3085129c4d4a29312925849596f0fa4f5110970bba4a4e93f09768cb989ea565242f90f09d44c0ee6b8b60f68884e837316214a29a529226c9e8a70a2a082744b8a72256f03b91a4644486514726cb320444453d3308d46c9a8b306113a2d88ea8a24a23893a1e21e89814c935bc46d650812dcb9)
(k 8 32 0x4e91b05944b4352424443085b1321948d94b2741024e9392cc234895f4a887d14715111236a3209d22411a9695102352712e89a1e27e9993926c11246a36256a5851d0f25a59aa60a395b262a993646c598d722222a4a2328e896ade12e46d6112d50413926d0f29e4ac599412f65445b9192ae5bd0d09715b16650489a5a0c2288afa5652c6b9111620a2a887d0fe11a49c6f05f5bc4491b21404d8b1214c2a5e10a998510de11cb091924e9694e0ee22421e8c92e12e9986ba362149794b25616c3f85f16653c53a8a11249c898b714e35c7901f5514949393d26611aad88b2e425c3c93d09a4944ec8914e1f42cd312a24445ca6a26a25c4853121e544a5))
(br 88
(k 8 25 0x21a4b8a9a4e44c49c8691343c4cc0931248885726244c4e9368788792e46d2508792e35c51c7704953c4484504e95326c979331123686b90a1fc214a723611a9589291b28e4345b11b24e8984ea86af84fc4b89b2348992b24e236878b92868b8879272868e82ca9592f30a5cc318868ee9694f2825343e8b914d29c4494352c5a4ad82348521a2043291b21e26c1e9314cca6a321ae4644bd432da05442a8a09f92a9693d0772748984a97b43c26c7d29613644825a248a329610c288c222c3e8770fe4c4898afa1e08a4489d1330f48d08d2148c95611a54c8d927296214a792b28621e1124289d2ac5388c93135ca283d282a88868af83d9725bc4950d2360c24b91a1a421e3d8fa2641944512525a98899ada21aa884c8620451843e8a723624c4b88f21ea28399121320c22647f16c1943d12527404d274ad93315f5145c90f286545252ea5048e85b22e3682349711211485085464bf)
(br 85
(k 6 22 0x6b90f09751c2995726219c8b93626217e448059360dc930bf1dc1e48f0bf4d42386b9172dc2247f04e84da4a10c1c90529e9985308e23c1d8bf0fe14828a921025284b89520a2943f8bf17c5c913)
(br 83
(k 8 23 0x4d2745dd1b17282a4e56ca692109257c479170b32145f88c94a21a969450a513a5049696124a978a482cd6f28a8c90d0599ae28ca486346c4d88ca8655c8284b94b292254ba92124a5349a8a323693828a979052fc6111714d2044794517e41492a5a12528a4b54b4c54714325e2945f9112629d8254179021024e88caa24c4889411251724b4a991b12f51cb793148412d4944ca5e1bc5c88912a51498936414136988972fe5049a94d286484b0a4e2f22144d88935d331052ae46d13)
(k 8 27 0x4940a4971252fc2681508a1944bc478a28369ae434ab9612361024e84b8d210a8b97e12e3b856cbf2fe45c3b94f43c93a6628249c7d04d89d2fcb907f13a25c2f8f211c43cb712f17245c3c92716d11b0bf2366053d14f32249c3492f3024e486a5a2a698951494195411724e91a086a669284ea8a090a4a4682b072514af80ec9d26c2fa1e0be6b886a2e13a4284da4e11c564b722413a1e5332942b64b92f0fe35c43c8d0be294a192725425ca391b4d4494998950338b74ccb997924e25d0f1272cc504d70bf544a4a0a05e4844a92524e8c913))))))
(br 92
(br 118
(k 7 30 0xa68a594304e554a086d11e514ada624fcb990d2be4742fc414b388f14652c330be2dc458490f25c476d1d2a64d4a89411222546b84ea4e9988b86ba4e5341b49513a434a10d730e4749f8a3142244af94527a88893a762ae1b4b797322e30a93a2622a45cab11713a5350f1312cc2cd1b)
(br 85
(k 4 11 0x44d4d2624d48e91127e10c8d45445505)
(br 74
(k 2 2 0x99915)
(br 101
(k 5 14 0x1c4938910878d728430a22a0a4547b12721c4f8992749a810e4cc790ba4749299e1b4588992dc2386f)
(k 8 36 0xbe9392628c9f8572925148da2a13aa386106d05889991a4744c8aea864e9390b25244085f4542887b26a5f90f2821331224681b4545152aa23c4091a5c40a861226484a284ea3aa69350e2504ad8b343427427a4ea3a50887815d0d72448d2ae1f52b21eaf91d08e90a4c56d12b4cc24a4f4b7aba0812ba4f4cc91a6b889a1e1224d83113d2aa53c4394d2824c44090f55c888a7a6605d1158549ca2a0a13611a87a1a11a2855105d01352b4149393113624e9e9512765948a91a484369252224bc4c91d4d4cf019e2cc9103d4cc9d91a274a28a3414978bf22e22a4d467a1a1152346d04ea66544588492425143691325e45486a4a53801c8b6468468fa4e4b894727e21c3988b0a24cc3093106243d050912049091127620a89895a8a2261e53508d494a990d1326794311e1b45882852b2624f4868828d722645ca891a50c478b1504b7)))))
(br 74
(k 4 9 0xed4644e99611932d0d14a43c8d897)
(br 85
(k 6 23 0x14b1570b69ae9996f23616c0be868cb45c389451225f96b1da464478514548e91321e256494998d723643c8994313e22c5088f13645c03f93aa38d722e5f90f28222c350a20c4a491d4fc44897)
(br 140
(k 7 24 0x14501d2365f89b0ca32c8b81e91b19e508658c24b419e29a8a91a5140b6368a8a9a4549586514d5bc6793334a196389652e628c4488f29417e42af229a4881dccf46d0d07d0c432cb7023d1517e25cb497951c9894329e564a091729a474a98652262846594524a49cd7)
(br 138
(k 8 25 0x51c2746babe62cb69430a393ab791d29a69459d3b0d726629c4991d46c46d6915103b8ab8fe50ca293a29d5f4bc2629795511d14a8d83293d1121f48e89113695899a8617c539492340b63f88d2662045749d23c1814bc4bc9d57cb98a4aaa5450d12b2865b44bd0d14e25e2f9494b42662f94912216c9f88f1331c429c8d87113a528cb2d24b4ada2e1452b25253329a21a27498aaa474ed2fc9386b96e54c2348695710a1dc9995329611ca48cb0be29ccf)
(k 8 32 0x23a15f234279b534e4e5250e24f45754310d544bf1714c44cd5b25614a9f89290f2142fd8b22244c14a25eaf89b2fc4496d2264acada2e089435411454b404cd4b4bca89592aa47427517434295572fcad896a7e5045090f2261c4970a385348d434bf2265457d2a649c4b426c4b87723a53c5b9571334ac4284b9ae0fa448a70a12950d09b5144754b24e67829429c6784d8ca50a1a4fc9385fafa14aa28494a129a9693132c2aa4682144fca5474bf1965448891724e2dc89ade04f10d4f51d29a4ec308852be292a594709f97e9c845282444988a72a60ae9391311e2dc6b9da13a2941fcab8a72da4bc9897e45c6b9270d74751b)))))))))
(br 106
(br 88
(k 1 0 0x0)
(br 140
(k 1 0 0x0)
(br 94
(k 1 0 0x0)
(br 139
(k 1 0 0x0)
(br 151
(k 1 0 0x0)
(br 135
(k 1 0 0x0)
(br 113
(br 110
(k 7 23 0x15128e1cc429a93365fc378751c49988d47cad8b8ada0732352b11f4e44d94508f9229693f04d93227ca389d2562345f8a549429c4e89596622c4384e49295b2643192b2fc132338c32721f8244958c64a83991a26c56cae846a4a5c87f13f28d27)
(br 107
(br 95
(k 8 26 0x9480fc710f25ac1b8828de13419c7d0711ac498770671fc1585311e4e9551272ac254144792341e4988b213a5342c951282414aa8a68924a4a28929211f41c444c1187a1646d12525c9c93212a26493892a16444909391054a42084a89a0f28a9410714b4bc8592a23089892d0da204469550ba1f49104690b4c53517908987f47c9128e2ae9192707f4a424d1518d134264a395f1840ceab91327e5aca795f0e651c458da27ebf8c992514c1269387e16d48d3514b2fe859720952043f9410da0da9883f9224d50d)
(br 75
(k 1 0 0x0)
(k 8 29 0x2964e44e92129a5bc2544e93916c52c8a9852fa5843456d29a574345130b223e3e89b04e92a44452c7129a575252ac24a918fe1052743894726a5548892509e534898732ba455490d11341e45d04152d2548506f2042540c24a91110a14c8a87348c8991a12325448c8d49c5c45244e5251228284d9a24a50b04ea96a08378828ab27531010a389392ac952828696e26425448848a0a1224442688123447d6d0ab4a42ad512b611f2665841f91109a378812da54549090a961052355714625a99882a1663494a560b79222049085b2ea584bf8a30fa554aba0a3f89992b5142ad352ce24611a3a96529a4a4278932de09e2dcab94b1468f88b1021142684694d4143085d4c414d4709f0751cca692924254c518931161fcad9312664b49aa7e24663414f54d1f0fa484b495693824830ada5442ad2322a5249a9315040c69197131a4ac3396b2de56ca989323e5045590b12349c379471234d49985d44cb9)))
(br 75
(k 6 18 0x4c819c2687d48c9590b12a9385fa9e292469050bf2721ac4790d29e57c828d114a235251360c26584896e2acaa89f)
(br 143
(br 130
(k 7 17 0x4b426525166296468bf0469222aa10e488ea10e1b84711519c1f4574a68ab22a4884d11a5b812a3096e2ac9f09f1224d89597e5c89589127413a3e86d48d2f2134518b70ba1f4949729883a9510ce2dc2986b14626c5988551c14b4942155522a5b89910e1d44884a9962cc7909f9292764c4619221349592d28e12d1842687d254d1)
(k 8 25 0x5b97f29221c9584d2ce1dc9396d1025041849192a04a634a684c81eaaa13c4a81f55d11a11a2f86b12a488aba5626c4a4a6a4e5582ad2b454b90959152ac790872ee2dd25092972a380d69692a9c8574b72725048d9471022650d0358d10914e43095d0fa46c9896e494a389910227ca50ab27448cb318611a09551c4a45ca4e488a3abe48cb081fc42d4b11a294915541cca58610fa59455d274ac2525052d4e425429212aa88fe44d3925a294a384891a27295a1a2822e43fa2a09549c46a4a5f82bea5846a5a59c9398d25642c11a338de51c5191b2e44a8cb13a30c75))
(k 7 27 0x13a338959312d64b48592922a55c910ae1224545989aa164b52711e08287d2453125627e8a9320b2528898b916642c9511b1e428ea592d49449446c91093a364a52b14b56c9d89612219d0d08592a2aa89a725f812293a8228295955136414a79561d44e49588d12b2e4b38772624342a25144c8a71161dc9c86b262434bf21616c4da8e2cc3aa4625668848c9c9565b89f)))))
(k 1 0 0x0))))))))
(br 118
(br 97
(k 6 25 0x23e484439712862448292924e2748a85ea721224a893aaa27c4f4b706532c535190bf29a1d44f90508f43ca52c217e98818cb74349688c858a1e2dc658a52864149687513e5188791922224513)
(br 94
(br 58
(k 8 22 0x52cb714b1144793554c4095f21a45c9388fa365586714642c3483c81729c8f2859610fa2944491310249c6b8ab1351222cc5184a84792e2e69a9274e452a3612e42a3205386b14a215191e4449452ea4f4ab91112d1f4b09430c23d8448ca16e172a882281cc9723c2083108e49d3d13a2321132e5790ee26c5989d14a1f49e8f6122172889192662942451b0c611e4a8ae1123482cc892224286449118424e88a922b62cca6a1a1111ec488b61723282ad1b10a40817c790ee26c5991128d0f)
(br 95
(k 6 17 0x2920994c45851724e4a53915621e4543e8570f251ca293512a114a097222258859d614644548ca1a11239913)
(br 85
(k 7 27 0x4a8438a2a1e50c50d0522443c9722a2941fc2283c88915c3e8810452c443c56d1310d1269ca8216225889a8e2944b86323c46c58887824e9ea1e1262c50d28a1fc369352245057310d184a1a9a5445256120a4b454d191270b2bc8bc90223243ca886124e45c4d86d14a25c3f8b70e620431896274a388721444c8f8972721ac3f95b13a5ec439430b745ca59272320531144386b05e2751b08624c9109110f1f4a3)
(br 75
(k 8 23 0x42c9a8a727e434994649484528a2948a89511950422a9c9221f49380ca21e42b26598139ae504d6859a8a16c4641622cd1915c8b91e11e18d310879311225053311912a3198b57c14a204991cc4cc7b09c932244b096721a5bc5894503660c6ba961325b84994e8d81ae878d39668da26162184949272261148a8a528a1f44a94104088696260cb389343c4558d0951845382650f35d1b2c20ca98a9a09924e35c9494112a9c90f22616e4887b0fa82827a9c932968a98930ca45482917226584938115054c45b84d8f62c511)
(k 8 26 0x19c5186d0922146ba7204ca7a5250f2d24c443d1713149c89a2210f4e42285711e274950afa622243ea8e0be8da28c990a2524b895d0d22e5191112862154114a04e4a783d2e44c87d4c46151521e1ec265734148d86d0b211f08e1f48986d43c4a8ca2145288994e08fa725c8491320910ae2886928244d310954143981a46717c1e85d0fa1942550f10f1ec24cd714d2944282e53929c2ca320f62e44c45f2ae50d0d03da0a57ca597529a274a285149343c8590d26a2544285148291e2364988c94ea08878c22941ed471151314144a94321a489123c84648a83d91e9c9751ae2324284522250cb1)))))
(br 75
(k 4 8 0x672fc888e32a62ac4791b)
(br 82
(k 3 4 0x5f8b750427d19)
(br 92
(br 107
(br 85
(k 8 23 0x1790b74fcad931196a18731a554c8c827eb094732e4f51f0a322a9c91905e4a347ccb2622f2a985352c50c4f8932e6b788f941444c78889391311d454c9ca824b4aa94b17522236822ab600c9465557915b114a093f32c8ca4e2ae8989f91e03e9465cd412965e4c28448a622ab788f2262ee4fca9a8645d1b11320a4c83684522a4fcad89f29650c444938ae28c8d84088ca625948914505122a3c86b21a2041accb226a082043e9461ac499112265884c8b70f446c8f02ba9646d170950f21ac968968be18c4583d0fa24c4c88f15344c27d1522e3aa9a11206d28c9cab62c429857039932358ada960d617d1b11323c2d82355b24d0f)
(br 130
(k 7 22 0x49c142a189328c8987307343c2353908d122284409321462969888d23e4e840a161112348f075065274cb08d0c628c358432dc5744e8888a2a624649391a4a448975102448249111221e84446524e2dd1504e89f50c498498a65243988d2a657cb98b722e4649c88f0b744c4fc94a1e22a4a488888a3e5749c9172262264fd492324489c88142c791310651124c4a316e43c3c97513f22e9c9131751f40ea3294916e5d48987d45461)
(k 8 25 0x1110ca126089444408a88923984fc8d1b44fca6aaa0eaa5846a721845352711b16e234950a6a362f83c98514652c4a93322646c1e46d1941956943c1d488a6225a444990915944e53510f10f264b30774546585554d2a2524a093d2666c44992d33a1469c82514d25aba8a6a1e0f25346511b1f4599652c20ca4c83a9314d51905706d2ca605192c22328f89a90b29e6588ca3a14b464aba661969395b03dac20fea693f1162c2479131461f42cd9111a9686588c91715f534754c45344507d29a2dd4104c8da1963a8b72364d5431311461325044599620421e3096e4a849d5522e292878a0a3e2be9891304c8e659842d2d23e524a09311dc61c4f444a1)))
(br 135
(k 4 7 0x1390e644c368f629a448e3)
(br 165
(k 7 26 0x86a195654c3d8558a612231829b064ec28c730a319c2dce30475cc5ad330b12664b43d86745c5981084483c9464f83b2e61245993b22e2de9ca0a2ee53c988a313e4fc208911c610e45c652841e407f28d270c62dc9d88a8ea46c399562cc9f9730814cc49ca122e3e811429aaa1dc448872ca2645891b0b0a3e4f93927445cb487f0a147cab87d28219c4883b13a266938b22e65f996234a390b)
(k 8 28 0x932641ed332d21f49d9132821323394512708704d836a82245551125fd2716e5584fabe1271464fa360875053f15724e50c3d8a088d9569f8b347450c398439463c847c8d9569d848ae619c285171172fc12d0da9391b2fa57cc98b717e4ecab2e62cc8ba7207d504488afa5a5c48a8a6a2e2aa9ca6609b1d4328912e24542553913e8589c8a11322dc328791625c48d89f274cb0a1a22474b98e30e644c42d3323407754c14c29a9394618cab10b4cc4ccb707b2a650893a3a2668b845d5b29a4fd7317e6587d12644c5988d46413ea68a31274c4224ab1450628a855afe13a9985589d25250432933143455392761552e28fabe0ea1949393b2d24543da2e22ab98bf1172cc9f89111a8283d88291a42d47))))
(k 7 28 0x428bf0f22a626a8da3219446d1d04f89918f35d1929e0651b51f2924ec9e93113f5cc4794508618ca187d12a4744749d93f24e2326b85193f0c6a593111910ca11c66584a8992744645f89d51c454910bf23a1448d04f86b88e8fe23e319461125cd1909f15c4a86b17e26c0da4f86b8d65cc4d8a60a612a4f9832e650c318ee23a9d99638c4984891e1468b9472265584654d27a49c219491024e45591111e24c718a30454342655b10d1950f))))))
(br 139
(k 1 0 0x0)
(br 113
(br 110
(k 7 25 0x498a385ca3a5ecb88c9942099214a5a72554cf1575acbf849cb9544a289504c89549ca889130c5fc4887f29414714c6187f49cb315123c07e67936132254a99510ce4fca28d15b41874ac4fd5108e29c4c8571fc55ca50ee2ae9d9251366583182ea4892d23a49471294bf0b28b4a4a939712d623ca39451115442a2889455342229cada13933c9b0a52444f93a2ae07f23a3aa4e2941b95114e1dc3389f09351c4a839172518679c22222748d)
(br 134
(k 6 26 0x495231c228c3e95527232c4e4ab11524a57c939132461843b87d2760f4448751621e44da3e53447c3a94d146508a699e26455c9528246c5f88d)
(br 88
(k 5 18 0x3848888928a5a44a94d25a2145c88d19e2fcaa91b4744c8cb)
(br 70
(k 7 23 0x8a96e204a391312e2ac9d2464c43e895055c910712744d8ab0249ae9281ccb728aa393b0bda3e998144b733624cb78a62aa2451b06b90a8a83385b22a4749686348c2dc448a71161d4918a10e22444e9325c8a50b925435cb3414494bf095444478a3)
(br 82
(k 6 37 0x284040a0a17c348a30d61fc3b88924e5851f23a4e4989132ac2685d0fa1641fc829420c24f96e05ba0a49d1f30c4294713a6891b11b25c0ab96e559a24ac8289d1261f44f9474945994117e24a4c879)
(br 112
(k 5 19 0x8f82844f49689d5351f1325744b9392428289ca4e5549f8a31661d45f925)
(br 75
(k 4 8 0x5099e32c4791d24e4b441523)
(br 147
(k 5 18 0xb29a20c51f28248c4294f2dc3a95d11133c989391422fc61899)
(br 78
(k 7 29 0x2892529e13ca29352ce51c9f92b06f06f24a8f89591d46c1cd1307751c3a99e24c4f89b1322fd0506790e1d43989313eab81cd5748c518d12e40b747c4493b26642c918870ea264ab89f2565ca2a23c2fd112721e4618ab)
(k 8 32 0x1961722464e448822a3a1a296a3e25660c3f0814f4b726a44ca089914b13344c4544f92b05c90a0de3693324216c52d1d2ea0fe5043996d2beb595711628c42c55ca086d0e25b4ae8960da3a91d2842e45b936276a89961891c4d495d2ea2041e8a58de48842a4a2cc1565c99e8f84742e8c21d43f90b11619c3995f1464944291e16e10e2664a4b72828f90b2da474a885b26a8d88d8488950da26d1f2da10a9e91d11309110b2ee61cb389b2a25849547cb6a9a1d498867a4a29d3f12b05b8afafea692224c554459424743a92530c33d470928cb2361d4d295d0fa2cc43a3e3c8ab89f0ea4c82962e9812dc605610e24542dc4906f1b48e845455c3d52ca394f11e54d4d0811e4284990e6048cb955d1f0b944c92848cab4fc478ab8ab28c44c510b70d619c4889311e8589b2a21e4851666b9394141cc9691d0cb454bf))))))))))
(br 92
(k 1 0 0x0)
(br 137
(k 1 0 0x0)
(br 141
(k 1 0 0x0)
(br 112
(br 110
(k 7 23 0x8784c8b349421c1d52910a52ca48992e260c1a25994b10a26482a3e2244a50d0894944e5430ab19cb989da1e658aa9491124bc274aa9a22444c94324a2342c90f44443c2b89925e5184cc4a9665dc2cd7f12e49c4c8a7066099a72678cb54c47855946252a18679125083398724e29c99a5614612625d2924e4f41468894e5e816d271324ec9f92b21e4944494b0ce214a18cb87f28c3986b26625c9f)
(br 94
(br 88
(k 6 12 0x214268a312a0925f89b25a292328d107a9783290b2522561368784a46535c9e887a3e4786b92a065434611461b525)
(br 73
(k 7 26 0xa5a1e5848ea162aca8887a520f6a193527a0ca9982552914e9f842a3214e2ae59c9b286448a527617e959711662ae2de256b3a3e27a5f92906709c1b8ab88e17ebb8a192e21c47c3c94e0f643cb79330da584a794912b224d713a8889fa4e28c28c4a8a51664ac6b88f29e4f50d0d72762229584d24e68891)
(k 8 22 0x5b861a922549e8a524e2148784a97527a47c30c5b8954745288511143d2908895b2862f84d2ca49c86a6a11e266244d1040a6651887099a5e5bc43a9e12a5b8369ae12a43c6892314a9489991116e48d4313d4fc28c2dc9549c2551f06906110a6892719421a4a44cd3d2225b9610ca0ba688a507656c246ad91e2b65993f09549c1948888124e29442a3e4493a17323c474c310f0a510e3c861afa0d68fa522dcb89274948c8a191124625e9f94d12e2fc328d713523a4481a54bca996112e59cc89192521124652716699a3a4fc30c979274ac4a46b89f9129ea4a2942cc958a327e2949197123235c4291e23a08f08f4951d2e24fc52a964849691924e8f94e25a23e48c9492f25a8882fd0f0c22949195f14e55c4ccd70d69288892228a0654952f21e9582cc8e91e688478851864ac5288929e24a8e93d50c43c88a7e49c27e49c9528d0b)))
(br 130
(k 8 27 0x1a724e49439a1630c998952a607f32c3093f1365c4b788e9a21a24f87724e2aa5389917e4ac488688854451f050842a3a8f95d0ee25c5393d232264a195512228c9ca8a1a230cb70cb091254959561a2498244528612a2474bf24e54c5593312628c8d0ab0532726593d16e5548e89992224c3451111a1cccf00e69393328665a3a29e919352924845351f07521432c8f14f4ac284a327e2ae21c9689716e50c9a8c312a8883d0ce5c447c9f11f5544c93a0a187b31665c4d9731325144594f2de554a093d24252d5742c959271462444689317e2dcd7)
(br 107
(k 7 27 0x2461b44b87312316e2de6784294d3124f42886d03ba1a2dd6526a4e4b11222463588692a2244089192e1451124b4a993515627c388a30ee659492aaa18328a123c134992745f919151494085494519624689304793a6893f)
(br 134
(br 135
(k 7 28 0x19312e25a5cc33c25d2f28239899a9a10a5b8b1294295832ba52c9399616e264a112a0a52c55911226cba86597e23c2c55713317e19e2fcb12ae474938b7136928428d113a26c47aa609d32c4789b0ea1969395724a544a308905b4a12a64ec958d111225529274c305088f1462c461a5e46893)
(k 8 33 0x19624e2869494926a50496923274a289492a14d2d253c498b31a24d5274f42c57512757c286939692464644c9492824b49e97528ab084f52755c1430973444c8671224e9230d12e2528b311214a53a4e2525049d92359c49d3528a5d427d5f14355ccd92d12699851868a869588e97e2344cd251450a1065a5266ca995716648ca79451465bc5b8508a61dc4d9352744d4d10329969989ea321e432ccf47404b8ca1acd112a4e8851124f46189b1424f8670b324633d2b0a1494274991710cb26a4949689914e5752712e214ab8672561cc29c5999e4f4a50a685324632ca50792468e8b32fc474958bf2352f01d427a4e855a525286932c3f89926a2dca885289912e5889311293941059a4e8e86886530c196294488931125252714e4288f136254244bf0b34ac2952512523555))
(br 70
(k 5 17 0x1262cc9e94324e29c1e89f0ea2442c89b2222644a8c30a3222294a1)
(br 66
(k 6 18 0x1561ec3296d0e624c6182dca190b2d628d1d24ea487504b8964d4225251322541ccb08a52de1e99619c32c9f12214d2955513346419c1cd4d2fc4d8d1)
(br 104
(k 8 20 0x3992b12e4f455cb329a51443ca994d222679292ba12e2b6ab8abb02266a589688f19d2f07312a4ac9184aa5e12ac08ababa2aec28bba9612ea689359c2b688a6a07532c3693d24624c959352ba25c6790e25a2a20e232d3325c2e8abb0a2c28786590e24c4791f53c32d4315713323e1d5115bc33c3b9432765b4388952de2469788f8650cf4d4b78932164ccb28672864b55711126687847d652662543897327650c91865a5e1bc3cace9c8878a1ac24cccd9231026e49c84a942694968b11212ac3693549c514a3)
(k 8 28 0x4fc2652b08f4bc47d0f12d5544bc47a9a1d4588b70b31644a8a30f225e19eb08ab2a6574589291572fa448a727225a48c94a3e0f24a894a7a6584383299e43c3892b0e625c5b93e5285143a96b252254cb09787332c4a92e1dc438b70a4a8a1ad1f03b23c43ca313d50c2dd6f04c8ab9968794a21e2c896a7e21e8c8224a51e41329997e16e4fc398a314e25447a561964f94228a224958b314e27c3382f12e06d10e508a71945850f26a554c30999965243c96b0cf44433c4b96650c5249b12323c4f90f12628caaa9e1432920be528c32562dca10e248c4998b1625d4b786596f254aa84e946464254ab26a9389e861a8a29c3883d966222524cf2da26c49d350b09961dc5391121e1ac9391255491)))))))))
(k 1 0 0x0)))))))))))))
(br 135
(br 87
(br 113
(k 1 0 0x0)
(br 145
(br 100
(k 1 0 0x0)
(br 152
(k 1 0 0x0)
(br 149
(k 1 0 0x0)
(br 103
(k 1 0 0x0)
(br 101
(k 1 0 0x0)
(br 151
(k 1 0 0x0)
(br 91
(k 1 0 0x0)
(br 171
(k 1 0 0x0)
(br 118
(br 136
(br 143
(k 7 21 0x2be28a17a54cd71424f4a0aee0d51ec5ea7e69c1728a89121c1e4530bd27414c5dd5b34e5fcb50469225dc3c91513ab68354770a69d81e4bd16254835d5f0f22d4a08d123a4fc2b93b13e3385c8b50c64a44e93b15a284264851523541b89f11e5982344ec790461ac5a98b102285771461ecc315310eb394b)
(br 146
(k 6 18 0xa91a25848e8d512e2ac508bf0ae4a44c810a479622549e95114217e4e92d2164746b0d514c2fc9b11711e2646b8fe2cc5dcc3)
(br 158
(k 7 21 0x5588d1124fcb191d0ab2f42fe54856af2184bf1172d42f45a88761c2d46714f22e56d671532ee5146a93f32669c2fcbb87d1ac598b506b46c970b50972f45fa1615625c1624c9450c625c4896a15642844a162b41acd50973449084b8b92a442caa93f0fe74c308850991aa598a30c62c48d05e88659ccd97b2c24a4599170ae1ace79a73261fc5a8a311a4d9ae0a321cc3)
(br 97
(k 4 7 0x142344478ad2ce0fe4a90b)
(br 167
(k 8 22 0x56c49c968ab2f46a8b089133246cd596a2da5fc5ea761721726aa821462d59303295b2f456cd512e172568f63562fead84395b2e4bf15d2921cca58a925275ccd9632fe61cb296734e2fd3f0d717a0fcb395517e17e4389732645cd391b06c16a2b65cafe5dc4f85f8ee0f64389722e2c4b391b15c2e40fe5ca3614c9f8990b95243e8890549723d8d617e2523d93b25a25a5189697a69c1191b3441cc5dcc38871a22826b946264428a92fe25c25aada4e0532e5a70a31ae9f82984a52761435cd50ee25c28d171772c69683d84668c4303f28a1ec6b27607b0953545310a284518ad1622f59360c12e2d45fa7e35d0b)
(k 8 25 0x17abf95349c8e94515a0b94542f07b10c2e45705322e59d930ad35c2a4b309742c56d2107f21456c5c8bd0f64e885b4e1560b9224428ab0fe59c8b97a1844e8b30ca4784d8991ac2165c863156514428bd2d45145c84c97e58849c7b22e1525c8b52845fc2643d9552c657c56ab61624788eb262f420a35b0e42c56caf94b2aa8b96704321615c358a90a6284829ae11e42c298ad2ce2f44db4e688688178a297a1d47910a10c239051421a2214569ae2cc4684496a42ca3))))))
(br 104
(k 8 29 0x25236223a172474ab3549e99b22e9c95129e06b4f4b396305e1944e93314642c9a86722e8d8439171ec2e28e92e1674e4ad10a10e618949421524e41ac9ea364a5210b903ca8a45ca39532b4dc8b10656641e5270b12149d97d145484b08ab52415694a262924f4528912da4ccaa91f2522b493913264474354ab2921f45288528a4ec4c93d2c653c8d91324225d2d0569492524b53913249c6193b2c625aa79132f42ee45c3e9672c64ec9386723a5543c89d226454c99aa5f9050bd22a4e4162a39490d74cc1e4d510e28458d835145244ca5a155514bf14917e898a282da92294828a147c1e454d6929247c508bf29e4b54109d08f51cb398713e45ca7a5228a1ec5f9130e6354214d72522b4509520b12a48a96d2728581849d0ab0f65486d15a1d443a3a1671e454454539079525470a958419cd51474a421c5b050a8e5f90530d25)
(br 144
(k 6 25 0x1425191312e2741ed69276474a2ac2244618532726a8671524f44789b112524b681aa508f614c8a96d122264d593d2f24e4858b30bf2b63386a91e28c5a9831ae5691b)
(br 72
(k 6 29 0x2e6147354cd92d08659c4393b4e44c87d1126144b53d152226b08969452348e835a0a272a88a11514345e54f12e07e5a8630b92cc2521e4b912e4d45a90d23a8d8c3)
(k 8 29 0x14f27a5245988f3265c45596112a47c0bd0f60f644cd52b435c350da1dc2f48912d614a78f226cb081848f93d0ea22c3e90d23a454d52ac4e8b388ea7a524b50ab20a45c8d09c95a44ca489d13664c3594f21a5f8a093d5c4b90b39171ae47cc989f1aa568a091e9285e85990242815a4f4a92c22cd2923a4951b0948a308d29e44c559021468297113a46c8697217e428b316a1880811b52d2e45a894a0a1131aa28c4b8952da94a2a2528d90d0bd494205712645fc0ea1e4d516a27a4b4811392244d89d29e102a485aa0a07b35c8292d27a468870ad12a5443384091a2244d89d0d65f8515152f42d5712e43e89494f23a8d84b5290bf2042d4d70d242ca88bd11a4c83da4a2881ec9d9410b34cc8f95a354c99860ad2fc3b8970ad24ebf89f27664c6b91b1464b42aa2a4b9354ba86d132294a10d70bd524b1)))))
(k 1 0 0x0))))))))))
(br 149
(br 130
(k 1 0 0x0)
(br 106
(k 1 0 0x0)
(br 138
(k 1 0 0x0)
(br 158
(k 1 0 0x0)
(br 173
(k 1 0 0x0)
(br 75
(k 1 0 0x0)
(br 137
(k 1 0 0x0)
(br 89
(k 1 0 0x0)
(br 101
(k 1 0 0x0)
(br 112
(br 110
(k 5 16 0xbfa2299993252222b3849a7221c24d172d64bc444338932d65145a92f2742bab19a22c454927)
(br 143
(k 5 15 0x1264cc1725454d2f454ccf25a111534730b1112619572629a94b15249c42d21)
(br 134
(k 7 29 0xa689088529e2f49d9311224d44d5510be5183025ccb3b0657ca992f2aaa693b0be6182f0d6948cf0a358c30c25e4ea9a1fc58886097a424d4a893b2a6948e62e6c984857f16d544a5963594535610a30c92745f8b924c545251934b454545042aa24949791755c2dd2702449313a464ae9312b4545291325845885196e4b533)
(br 88
(k 5 16 0xa990a5844a88f1324dd0b2ca5449f93126a4cc6789d)
(k 8 32 0x948612b4b394b24e2343fa9a17ca4842a42254529ab139684c197916e16d12a8caca224998859771ae28caf894ac61aecb8c30a2a32c69830d75e442d410ad112b38b70b949c5756526e28aa588ca724cc9a84d4b516e2148593733c19e498c345c16b5350b11e5045e9830a6126518b71869689495d29663c9c92d2ee2249b9654fc4fca94944849aa5e14d17230d252964e4bc9a316e2ac9b93b55c2a667929262574b492727e52c68aa22164d41374cccf2d4bc96d2922f4545851851fc12668cb68ab18654d2d5542d467a522541320b714c5096a55c4d8952c6678949860b524cbf10b324126678be16a42c8d15327ea583d8f22f417256895156284478b717e4bcb195311a30c3f90b2a52512522449521099a5a4a56912d21698a220cf266b285749c92d2924cc4d4cf4449396a23c448689492625e98509f8cf44498895186224a893355433c4d5332ae5b92f14a5149d)))))
(k 1 0 0x0)))))))))))
(br 118
(br 104
(br 138
(br 106
(k 8 27 0x4d48c8fa54496889a520faab899a6e4440fab4a8a5845049096125a514948d64e44dd1d113132bc8a91222325b88e91e11e568a291d17e444ab92e22652c2fd2749426642ca5ac61fc4087b08614c3b8a52e62744cc972266b84e8992424445591347c194162a29330da275252c25b44388514a2449387d2f24a44c893a325189a84f856c9f1163c8472a6a08691192044d46122e1d41e48c9520b2948399322fc27d112a228a9c96d0995844cc8e8d721658c8f12226669d372e411e55c8892d0d6474a28f22a64cd372265848f8650752444cd390792142446914a0fe22c3da522a4c3)
(br 136
(k 7 31 0x9fa3e2d2a59390b14849492d09b96523a5049fab6524264b10d62b6a58ada4e1723fac60fe92852c7920a6184a97e0c6af2674ba9a92965c4b295d2b62ac2ad490795544c92949c14cbf2c228ab68b702ad1f2cea2a4a0ea215811054fc4fc9bac6306969390b70531d4a492714630c569414744b8e154c4dd0b)
(k 8 33 0xa985b94915b25c968c30b928a62ca30d628e5dcaa93525a8f823e3c95a555734e445d6304e4793065dd3723e5a44ccb92a2ba89c8ad0842dca98ba09c8f215a998a9a3e30d4521411f28ea98632c6604b995115230c99917514a4921216928b99491332dd29023d372dd6114113956c299732162d642c8e9634cc9a856a52584d712513a5e49098326a18c3e9750ba16eb088712e59cb693f22e13947d4b0b224aaa85ba6e16e1b45289d2aa58c9b92535c4f86b91726a4dc2e95b23a5885197a558a0861ac68c88fa0a38424212a0fa5489112d5e4b59212b60fa34a825b839aa22044e91d172042a4aa0951242475610a9a4a5688fa0a46424aa3a524cc9aa2615616e9490521645ca593726a28c9c9320bd28c4d86707616c329172661ac299131522146193713217a4dc9749c129514b18ab2e62e48c8e123a4dcadace62cbc8590fa554bf)))
(br 159
(br 97
(k 8 32 0x2429288f2964b44089108ea4a24a4b48f0fa125214bc9590c21f49d95d2964b5291132444088b05e5089ba721fc2d8a308f21c494bd0a303a9424293a24a2dc9512d1225cca5054d372264e4a585b146928be09d494428b7252294b08ce11e2724943e88b2663d82f8ce28c4391314a5684289b9a54b48c8872722728588e93a3284a43d2fc2fc28e575132a61e4479651ec2d8548a652c10e15d732823986509094125253c5717c1e46708f12a3682dd3b2b24f42994b2ce9c9aa1c24a4a289ba9258ca793d24a24a33835a3a10e8c842d5710b4dd2d10528a2b46a93d24a90823e3daee60cb19870ce52ccb9370dc5149691f59c21ca99290594ec90939146254338b115a52cb710b17d11)
(br 137
(k 7 20 0x464968355412365443d8452dc9a850ac2232438891192645f89d0850851421b44c88d86a294b713a2325f85ba7a90829450a4254c1ad191022644e88d9624cc5f92d0ce21c972921622545295317a0a98b12a4a396e2f54113a19c968bf0bf26451cd50a296e8e9934942423d8810be2742d8b92b42829296d2ba4ec9e93326a52505)
(br 141
(k 6 19 0x4944ec971bb1425e4858e660c47d112a447d8b0ca2f442d391562722989493a23e4649b9332e448894a423765049091d25257c5e8230a642ca3)
(br 88
(k 5 20 0x474494a295b326554ae83d2725cc9e8a2a6a4cc4851911616c8e8b728c548ab)
(br 57
(k 8 25 0xa34449d26e4eca59512e626e0792747b12a2244ca722acb196114a0992ac6d17308f354a904c9ae9489c92d2142e5051422224b8a39732fc25ad289d232604519632be4dc4391d4944946ecbf1ae9981331b52d0f2508a30a521c3a88b0792645e8ad29612e9c8b911d22244899a0a25a264ab05090aa88a49111122c68e9512320aeb98c1a4a2c2bb91f29612e9c90b11124a3544c82314a25cad97927216c85aa65496e0d52bead8a3b0611f3553b29627a8884287b2b42dd390a128c4c90b13a49521)
(k 8 29 0x28e9c91f086354528950a51d43e94b0fe22407b17a1b4568951323c92d24a1725ba720f21e96125225a828244872aca315160ca2828c7b1561ac4598309154421d4510b0cc28c430875cc47d370a316c61055a7252c25a4744a88125249455a725186b1aa2949d10b1732252103696e5542f85b92a1d45290513a52c6a83c8f65488e92525a5d49a843252274b09051729982e4a305f1e45688913a244a286b15215292ac616e16e3c90a2842ba2ce42a6658c15957272444908ab2fc4dc4e86b17e21c97))))))
(br 82
(br 106
(k 7 19 0x5cd692fc4a44283da3235c5191f11e2848da5a282929851590a297e39850a2635c2981646323c23d1f08b28d21089a521949e95314614c5592230a0d62fc89a424b4bb890a32232b890b2be252c991d0ca494c304dc42942908bf2c414f5a4898ab07235cc985faaa56c8d8a323e1ec4888f4a49d11326614cc99320662aca9)
(k 8 28 0x89890a36044b4a89896ac652c85839a6e07352c859294944a5930898731ac8e9292e64dc1ad1f29664c85a3624a46c8595b54cb7017a264884b51b0b22248e929125194a592732656d330a612e252c2a0a0661cc3e952058c6d0ea224730a14844587b32628a4749d833116b989120a2a4b75dc0faba88508e1444a8531125e854cba9932762522269088f5849b8a99192ee928432ba18c2a6448a10ea18c4587706b58c9b8950da23d1b296116242449290ee574a589726e23d5b113244b72ac06d2acb71221a44088f24e2c44291b28c2acbb95b09092e348a12644841847325212e928992320ae47d1b2a625224533094a4282853146568509531214945691925225ab3892a6e16e2149d93d2324dc568535dc9386714611e488a930c0ac3d9573266bcce95525a44c548671565f82fc850f61942c463186484ad8a323a2ac9d))
(br 47
(k 8 25 0x26c4b97a2c44f97918635442c8883992e0bd4455b23a2ac224531aa11e3183c9869c84c88992e3688897205eab62ad3928c139494b690b28e4eca992914630c9a8d52a2b490512ab080f6ad84ba2230c9a8f223e949452266842d9852c6ae89393927a4dc4b93b26a4143a9291aa2b6318a5a4a14c3988897e44d2104447b2722555b1722f45186d30a2ac9289f186968229210a30f64848b9930895a45fa72242c1890ac208f56c51a5a112b1851a4a26e61aee17a48830c4c88f54c4a9731624cc8985c9aa1861ec118531562646aa4a11e368912a44dc9496324a14c4e4b91465842d8a11aa2a4899211865684cc4851314664c8e8392c4308a90e61ecc28910a64b51b)
(br 78
(k 7 28 0xe64cc4f92e14c5143d88f22446d130318bf11eb4a520f2618254892ca28424a5155324e4ec968ab2c625c4c86d0bd5544a9650b207a1ec8b89923c4f8b109718d6917e88824e889352721e48589128e449460bf4ccb18a322630cd50a326614c47a3a2b45141e444a222549a8bf2266148d97223a22430c25a4e47b54c4a844946484b28429428893511f0d651c858a1494558b117e35577)
(br 66
(k 8 28 0x52c2843593d2ca4649289d9452c44394744c4a88c9221626a858aa62365489297e2b415cbd2720974dc63d2d2c617a8c85b90e252b08a90972fc11e4b9372c6524a892d312928b1216998928a11322544786917e398531452425184dc6a94924e4e5210a623e5188f0d54cc53d5327a1c2514938368d544c284a313921c2293d4a454826c970f22545e9412a6584a488f1c24645486b27226485a5a01ea264cc3986d0a6254338b1354bf010cb196e2fd212255b047a4a28c90a0a146146508951c22f454cb10a312912924e4e4432a64dc9eab6162358ad0fea28284974b44143d9522fc29a2207b4dcab91327657ca383588f2dc7085317a1949386912a27c1f49108f28cc31392c22c230c1cc8fa8a1869c8bf44442c9baa617e8b93d1021861cd2d1112b44dd3508fa22264a892d1022b49ba0a12e8c89b87328e42c6b95125a205250a917a28c3f8b12a24f48c92d46c2323d87335577)
(br 173
(k 8 25 0x1cc22226c730a61ac28c65153504b92422c49e9290c626489888852cb728a6a95326e508398fa2a644cbf0b3a72114a28e10fa1413543e9591328c9294cc1e4bd02b8328d507622e47ac60bc4c84c8662f4a98952dc9380bd534e41e4131532e65f8a593917e9985e8750a9354998810b7254b592729616e9c86d08c474b1957222484b113d0734ed1325c5ec4a423c9704b96e9c85b91f24e5155305e1344a8e6142888ab8a958c355330b712e898a31192f4ad06d0368f6554408952a64cca110c0d526654c7b0f25b9271522641ae31a721aa2986a9461528c8651721ac910a91570b1a222842a5610ca10cb5a8a174ba89108eaa69c96e2264a93316228a2c447d3929245c9493d2665189917e2f489)
(k 8 24 0xbc8bf54c12c5f83b65c4c8ad0f65cc8b93724e55c1794b27210c11120a448a915a3c899854c9520a18122444c9549430639a2212a8c894986548618ca0c64e49109992e5e96e1523f888854a4a5884488612a244a30a322641444cc19390fa4b88990e20a61a4211325c990a91622842187315a54c408770fa162c18913540660c64a84fa261cc5e87d2dc4cc810632441a49909b54c219394b42448b8892ae1cc2243196e44c8f90b28e1ac3f89908b92e5885ba0a444244c308b95a1b42e865186508c1a4228c7b1452725c84ccd507e10c2e87d152444618532fd69))))))))
(br 94
(br 116
(k 8 29 0x1450ab14a4fc4fd470a556408f515412dc4a8650672cc5a53908949c514528b12a22cd8b18b25c2a4e1494ad81e52724a8c8938a9a32ae849d452d412e544a39392ca1a4ac9552b649d454f45f51713923e8d8b39472b212e9395d27223ca491f27e46c9e8b52b63848b9414cc50454ca38a52fa55c40975534938ad12a2ccad95d16a8989397224e2d4ad8a52a22e49e96516655c2d91b2722fca38a9a669d8ad94d22628a5a95113a112588a51392ae104b313316e55c8c91727a4ba1a0a7912938939334940a68fa7e294a88b914544c59a0a26612e28ea997e24c828770f210c9f8185452cc49c7f06528c0f24e45723c5a83293228a222a993a08f54c998a315315c65c9b3842cc54c972544fc7095646d2d)
(br 112
(k 7 27 0x494495192ca134b695526a2b42ee4fd25058d4113f4a44b949494b4892a2e428479591b42055524e4b49aa8a09491226cac9692b65b4aa97929aa2aea232ae825d45544126548892e44649106527447cb712d042a7e928912329984d946254524a88b92b246494891434254b5)
(br 90
(k 6 22 0x954442c418d0b0e635c488690ee0da3f89b0c22749911b1344648b93324e5349a9493021343c9131395645296d22a414869121121664caae13235c8686914c4fc59946089444b7)
(br 136
(br 97
(k 5 16 0x298731021948c8510b649c968a313a2545548c9224f4598bf)
(k 8 32 0x2b626c449221e48c84da720cc2ad2d0e60e68a89d14b494514aa89915a45492823605cad14119c948b725c478569123995222a24495036ac615a8a9720c6136498ad10c2162c46d22a494568991365184489341464c5897e24a28cc98bf1321cc530d72f24dc45d4923e23c35c8923228cc589b24a1268586320a52c7b12726e6bcc59571122144984b92212e2484dc5759c1cc470570971ccd709346c4e85f90215a2d8770ca25456c8a853c7b07335c3e87712a3c86d13a5c854835ca914c3b956097244430ab09713a26c732dc10524ca90852448591528a2b29286523c09724d5b1122e44a9150b612e4294b1362fc990938d71ec398990ca3f83d97703ca4e2b8972be4fc8d96204990a23c56d4520a4f4ae8ad122548a28f628a8a86512a12a4e8990ad232194b90488f22ac8c93d57c21a3e0da15a8a87b13651aa61221228c9290e61948b849a0a494a491523e1fc2d89d09753c42cbf0f62e4b3))
(br 140
(k 8 29 0xad282548348b10422144a8226478a59ae26c3687b2c47d1515b4598a5494c682aaba4a48688a8ad2e44d49297e1512b43a9650925749a8850aa4a486895172188a68a78b71722fd410ea254c48b1104134589322d22b45449920449ca309288915a2895d23e2e43e84b9628d85043e9520994ec9992931a10c4d9411562144a90d16656d5124e4d4c4b0229644c298a31126145c8b326a6242c47912a152429221521224293508d8aa30cb11461220f22fc268892a45993724a568aa8ea0792645b8a328230c4892a1625583a83ca7e56c224951ae4cc1a8b32e45cd154e44d44a91516626c3e96512e2723a85c96e12a3484a9271026043b8b31362ad2509923628cb29890ee2cc4d8690722e44108630c27226c591021225c8ae2fd2d09909d962478b925a0f218847946104248ad14a2dc65)
(k 8 26 0x15324e10c3a89b06224c504b707b28c3096d2365249e8569022365588aa7e1b44c8a691527653c9e93f5444ec8591b2825252d03da1a49c4cae22cc29a18c3a8a52b42441334e4219225c889a0a2969296e136172448c228234848b361221885689124a26c1897111e4f4970930752b48103c91e5749693d20a2dc9d9270624e44889b2145981ec4d91527a9c8b716651844c25d6d5049684497255423ca512a2cd1b15531a1221229c88112617c8d97228ca492505c8f23e88525a15a828569362cc4a8ab0ab1dd5101530c0592965484aa725689b25a274189711665f89c8309524ca520bf454b10518b14e465))))))
(br 106
(br 92
(br 138
(k 7 25 0x2c22225ccb095d56c2b59118f2b6468b12a24a44dcab0ee27226e56aa665c5149ba9615a9383c85aa22c28a583ca4e868d39932665f83022c53321a1dd1f23a4a45455b25a444c297956454cb0a1658c2445859116610c998a0a1a8989383ca3e1265a88d2a27485a87d11a1e4cc8c0a8247c9396d1275342c57326e26ad688f9612042052d0c28daa885888d15623cd708d0531e4b99331665fc899522a65650d1334e519)
(br 134
(k 6 23 0x296ba96649cb531a64cae96917e2c408f14f1b54d1195cc791663023a89912a10246840ad216a3b8a895a1a417c210792441744686229a5883c8ad16c5585aa7a2fd39)
(br 89
(k 8 30 0x4ec2a42a45f0f610c4f8a311e19c9b8549261f424c6b2a288854937284a69330a59390da5a88d07b2a51904096a2a88c843a2210e4688f13951c339372964f44455d29a1f54112d0a95048d91726e1ac338691321f42a83108d1b41d55114c22228cb183713e1642495911152cae9412d4268312d22846509f14f26645c9b8432844a86d0f61f42688f1268e81428ca7e06d0628c9372965a4c296d23a5746512a1f4ab87b1525042688f18411e96a26053276474a90c25445b08b8b525a1ad1112d1392d47511f5049991d2a2284898550fa185450468a0a5a4f4a891d2d5351d214553d29)
(br 166
(k 7 29 0xa092a25a28c508bf296b09392ea948d72ee58c9d9272aa5b45a88101952d2dab09412728c8a0a8a61414f4b5615741b42d53910c4b447c6b8f64ecac96322658421981266574a2ae21421612665e4aa8552ae49c9ca5a94a6a14106d2d454893464a297926aa884996216a9e8e9)
(k 8 26 0xf214624c299132664a4b08e953caa91f14b4643e84a5392b41e49996b2c2142898531263a4369110d6548188ee11746424d112349e89686d0e95749e89911a3280a94a41e5392162044c8f6252ab8930ca4f54f0d72ac9d8468911b415a54856a3a15a8893327a0f246a3e2722353509c926284b19352969b8a990b11d4e49b83d9260da53ca328226eb193b2669684e4a305f26a3986d0725042a56316315c9b8284732824d533162152498508a92762ac2f8369ae126d293716958c35c531851911925a5e44e50b2da58c8d89c92d4a4a288c83cae653c51963079194558e617954cb996308c9bb163024f49a854a5a89a7e25a0e64a8b11322844983da2244c9e97e1111421fc7311d28cb19372661343082992644c7496a25a0bf12a368a11264a42888882f9374e4c58512442447b09152c89a7e0ee17c2b11349c43)))))
(br 116
(k 7 33 0x17e4b4a694f03296a1a43685929a1e43984ecbf294870b355c2d59329613b21c4f8ce0c28b8508f610a0f51d04297ea2821433966498528fa0fa24a5993a06913a5aa721561ec5713b28a3b85a87b0f25684e8b1a42584ad91f0ca4b48c88d2b226454d134541265293f22656c5189f1161ecb1068d252fc8c8a121a1dc9711524445490a4e2a44a88f)
(br 136
(k 7 24 0x3d8c307b2444288113a194518970fe2ac498b505181b98617c7b2d646c9d90b0ae2d44b88d8b758c3f85bb46508568c316a9e82d4a11ac2d44b9620ae96e518ee12e1ecbf0508a92bea996327a4ec2a4971022c4498a30be478488da12e2445085f17e4a89b854a325549293d12e12e568a311e27c498750fa22e4e8650da2325a9151374e4b3)
(br 140
(br 84
(k 6 24 0x468b707b1d41047908e23e49d1511529a2f86190a22a268670c327c368a513214a4a8a68b327216c3688b22a358459ae0ad1eca091514a4789d84d0d61b48a89525c2542c95611a3f850902166498b1)
(br 88
(k 6 19 0xfc8d8ab2d44c8770da19c2d5130f62268a83b9ae27c2845a96e0b2478998b54e424e3d89724c2d45088f28c2dc95)
(k 8 23 0x815e42088525a5549a86b0b69025842da5a8ce041584909710b6235131465988a8569668684351554445496848465073454b51561fc4594a093aca8a8485274e4c092d1ec1ec8a91326a1ac791131dc5dc4084109a1fca89ae2424545106507b06110b1eca50a08f6ac8598c31a46b82b5811ae89851885195210a564c2944b44dcc31ec8d85296e236348f212d2dc4847b0ca4b84d442aea8e8b987b12130c9995323aa896d14b0428be5184fca326e908a58b694b2cd1b0a5a36bf832a5a1991ccc0b260bf8e68d92d1661dca992e04b10e4b953226164618a30ee27cb72d414ab192d11330c2d57f26628d2701ed272961744b86548421c1ec4f8f2234b707b1fc598852da475692840604b712eba8bf0ea5085f9661a44086522a908d71f44342fc9398126a8a896a9e4ec6b8308ca368308ad9130f25b8850be2042a86d2724545991e3320f26186d2822cc95)))
(br 97
(k 7 27 0x2c229a2144f88b0a51245489fa4a204bc86d13a1425987948427d6d07b23c284950a645456417c1d48d0ce27c408952a214d22c6112659c5995243411e3094a2fc1429089311e4e95a23e485390a129aaa802f584a14845848f0da5544a9221669e8948fa14a5a865)
(k 8 33 0x11a0a293f29e1acb7484a89274941456d2aa2144893525a1dc4089916112e29e2d227e17ea3ac2898ada3e6144c89292e68c9d92712558c265374840bc3c9462c41ec5f11b09625d6d2aa54c1ed332841cc499131465a8234ad4f423c949330d6204488990ee2fd3908f0ca234b986b0b2204488990a61dc5fa2a14727623c8e9690a64a41a4732b628c22a898972dd21272868306509392c62a44593d4844e4b52aa6b83d90d12e17e8a96d27a554478fa17904e57c9c8a34346d049c22649ca28e6494a581355c1cc7b0462962184b9624dc4943dad646ca11134a48f815c285131dc1796313a2c6358490b25b850842a26434d70b10721648f12614c51a422a49e96d2aa5285289725405a90d4844b89f55c5193326a4b4929930438c23d91b2842fd4122a5b44a95527a4e4b3))))))
(br 75
(k 7 29 0xe10e1142908950e14e4448434992c49684c96a29a16a708e624a4082b88ca6e384b5856a4a08cc190b16626c358b12a41661584dc499932f621c8b9211023989910a42ca58771361ac588631ec33a222b62223393a1130554a91c244d4d2224547b2b44c8b31262042b4a50a113a2cc40889126264854a40635acd99a329a16d6713a4344d9831665cca998b00f63ca58adaee09d56d5734e2524f5173a4bf1562448d88f)
(br 107
(br 91
(k 8 24 0x47c9485048a8b12e42e42192218d3924a27223429873444444850b92268283c9051624a49d0890f6708708912944e4385150e15348d91108d1cc308591111f44d93d113414429254b40792248c91b07b18c9a85926e5896127a2b49c8430a6444399054842c4448369722b49911114f23e56c1790b07b10c368a34849683d86129644cb92660a31ec90a5202c8e6245210ca1b42593313623c4e9121330f4e12842e49092523a45cb09292721720e68988d2242251114554c4546b0da2441cca11c22945895208d44cb192522260c54d1f27210c4589b1222540961cc2d93f2e4a310a23e4c89d153294908632ac28a4f49c953222448b114a18c29854c56d1107619c2989b47c2194608923239a6e2ac0a3484a99628689d1112342948b09b24443489a2a1464a89fa66384b5)
(k 8 23 0x4689125a24c1ac518932760ee2244540ae8a8f210c8108d1ec1e46513a56848a6a9c88a8a3236464a695b25a1ac8996a10b2d49693229a4dc9d91d22e4cc468b4932508464489425444689c90211aab89c8ce23aa4834a8222e8a86b15224cb30224a31329c96207b2744689c8f226e8a91f2262850508ba362342b4969731229c8a312a55c5849326a2c42849920a4785055b27e16c4888b346454a593b0a61ac478a916223414d1b0ae5584b53912d1b45491d21a224e108114610b264264b323a2346d15a1551b49c8f610c2b8b112607a488a69291262cc8907307a8285994d2764a45088f1262c44893725a1ed4505a91224424cb31535441e52d0ac5489d9532b660c5893723e23614f46c47d3d1224dd530534ec4f52d5dc2342d57712d1ecb34fc2a62cc4985721696ac626e45c3b93f2922ccb18532168a826e4547b162534931464ec1adbb31622e4dc9db462a6299630b126454d1949d11))
(br 141
(k 1 0 0x0)
(br 95
(br 116
(k 8 27 0x2b84283f892a665493925a4844b4b50b52e451470a2a2c659da712d2325ec8a9ab14a494909632d6bb85c89315a9d8949410f60f4468a12c22242186d2721840eca9139434b321c1ed9709e94f29a16c5a90534e24c8925a2e4a490d25227ecb83722a60cc78b314aab84e8a1132294b184b0e616c598ab08653c9f82708e60cdf9a72eea98aba960ae1fc8a92d14f4cc770b9823962504c087331656cb2957276415450871392c50d11a21a4c886a92152968549562844e51912d24a282a295114a4cc8293d2765844b4b521aa784e945266414a993f28253cad0a510e948828a522a4e45592d24a3b8235152e5470a393d252a78b515a23a5c96312d384384a509d4cd17)
(br 136
(k 7 23 0xb91122c43b88b26e18c3994b0b526e5093f0be1268aab610e619a70991932e48c86324a48450ad619c05e5995215509b1264644487d1e4b925a15b1cca90b927424c6b0892d4428a10ad30c29a9394b26e5884dc5722a264c09592aa514ada7e2cd530ab94230c5fcab89b0a61ac730b324c2f96b0672c49f8b94ec142568599521dc1e4b91628582148915754c2f9172422d4e1)
(br 88
(k 5 14 0xb921a52c9d9532b622a9993213a5285484610c274c307b10a70941)
(br 80
(k 7 25 0x39a8a45c9d9570b6594a495507517f07b4cd294948295210c3184394522c2155d14a1dc45c55c8686515b5044e8898b6a8a434828f62cd4d14542c9ba422424dc4850d27e5a95a24ac9810e1dc5290a4cd252b64748c9172ba2645a9c20e6968b9)
(k 8 26 0x991172a44b4708430c61cc6190d282224599154e4276549272a256429a8c93b2e4898a8a7a1944e5350592828e8b0a8a28eab82890a2a24e9050428f6151282a69452268a84302c9452a45c9122822147d4a414d454b943417228a8a91d0f62a5390fac083e8555732a6949411269284094a07312921c5049c88529a4097722e0f6a89372a4858652ae10c8688293a24cb313912922456ca92327095a0948fa2fe154a290510a2343289d2ccdf8a3b561669280e6598572a4ce92926e62d9708628a1ed0b12643424c448992327095a1252325686b2d662c3e8c322652a4211529a4d44a9370ce504a795520a4f42052722e0a6968a8a1a0a63846d0c630d3910a2a20e630d3904610ca086d46426521166294b5)))))
(br 89
(k 5 9 0x26e19c464b521a5341471ecab89f2b4a114a1522388f)
(br 148
(k 7 25 0x88832829e90a9a19403b44d4d2a48882a545614a114b294ad0a695a0a1215112fa4d5490da16e9683851122648850aaa1c25550d0448b98f644c518429c25d4ad28e295250654e4444494a922624c999272d24e50513f25422211ca104a8458be4e4998811250ec9089ca7652c2395a29aa485691f444358448fa5489105095a47850aaa1b4528f24f4050ad2929750ea5695530a4d4328a54640fa52c9b953232584929391264cc4795a43515)
(k 8 24 0xec5193326a44c9385f1161d4868812242d416aa69152328890d13a1b4b10514a122a8893d2a2b48508f64b4254444794e408927617ca8b16474a99a32324dc93a225684fc52c52d152a64ecad1624f5110d620a2848f21a1b49108915a16949415ab094b24aa690d24e1ac5884488d24a12c4887b26e47852d3f24e434b494616a3682c2568792243d87d2da4b49292726e889421628a8478ad0a1435194842c207b0d6504a12dc8693727a08d2852516a454938930ce908a325a2744885329428a2420e6a6969224534908f60931ec8e92128242c489853064ecab89528a555370a28e68283987b11314c4993a0e628a54c791225551501d82b86914c790be5843d839aa61124089d91a24d112b4368a52a416ca685690d2248e9492324b4358790da1372ae28ca0844a4a1e49aa8a27e5049394f2a48e95d0a4a9a9691928423cb112a1424fc478be2d4e1))))))))))
(br 116
(br 103
(br 101
(br 110
(k 6 21 0x262514a893d32e59c3187b06ea384c84ea4a3b81fd254fc2b88b2762ce232b5a4e21a4c49eaae4742c4939574b40eea59195fc59c6f)
(k 8 33 0x5ca3a299a731649c3f9311125f4b082e5334543788b1222543e96528a13a4b834a225642dc5111113a948a2a5a28a4085485d30a5cc4488b23a3522e46f0e212abe8aeac24f486822a5213a9c8228da0fa3485c90a12a2a4812a21522883293d1122d89987d2a21728a91a4b415232a4a28a4ba0a21a09b2e49d2842749923222a0c2868428fa4644489f08d2544548b19b2b249c9906124425529152514b10a28e611a588771322049494a13a21a1b43392d2764fd130ca5ecaf8af951564389191250674eca508d1221c49e8b91125ecaf9191021e4a0a622b22444b86d0ce55c4087f0be2cc44a8a14a4583088b2be4281849688b455270de2be2944295111a2447d07b13122614c9d040936a284d8b92ae52cb688914222ca88d25243787114a28a36850a1a1fd05020a4d8974349d23227246891584c9))
(br 137
(br 146
(k 8 32 0x4c48d952434c088d8bd414891451dc9482a54737411d2a4b698124e524ae90d2343687125a454948691022144c86521c4e48a8853242346ea320ee234649272325743888122a4b4328fa17a374970a90734549489d1052942a59710225c3b927254214cb90d25e4748289f25a2549491517c22425d151ba5885a4a891a2a451d2723e5c8ac9271524649694217228413aa994522a574c992d14557cb18b656c51d2f1632542e49327e46d73015246aa6434589122545097312e5b8121225452f42a9db04697ae18368ca056d58224972a451c990972c44a91d14212e2c50d0c945459c184972a64e8a284eafa18c3e95f32e4744a8a122a434b70c94a42748a8951520ae4287b12657c1bdab2e412e549ba0da2f44e9051921bc6e95f356284770975cc54c274bd2422a41b4b91514a44c81f1422ba8e84c9c72be17cad91d30ea285b5474342a56758c9b)
(br 76
(k 7 26 0x5744f92f2f22144e87f12d2dcb892110d2346e81dc968d2114988a12f26244f92f28e0f2868851ba29464a5215a2dc3b97908e22442823936b28ac95212a0ee6e9622323749710d0b70a69697a09495a8a92d0ce2f89689b242214648b912a2a4989195043248689b15d374548bd25a5980de1e4909892b4468b11922951528222527)
(k 8 24 0x12909d1528e856a1a2c44a4a110a0ee5294513125c5e8dd0bd13682858d152be61c429051622f46ea5a1874ec9f8931024a43f86516e4385149d11a5442b50517a4fc9d8379054e421d1d08e95511a51ca896520a5144b95f274b71654c419757cc392f26c2f4530fe23e438b3192968989472b64ec9c88e98754c2dd2d17262c979972362ccb0881162548c28b9037a8a5b94d12d6dc2351d15f51caaa42a084d8a395a2c45289122a69ccb91d04a8fa4692d17c2a63e86f2a25545297b2ea5a48d92d2424e49da32044ace2742f9291452d257d53414a38969455e45ec9691a324588a297a1054a4bc9475845845052d185454a292f1620fa9488a95aae88aa922529c9550bd97131a564648b1292574aa9af32e4bcb18bd504a39154c4214a518f25a8c83796648527)))
(br 143
(br 47
(k 8 30 0x4c86f1dcad24a21449cc91422c418cbd26c2825184624c3e88e90d2d64699714a0f262d5f02f44d14a2e42332e57c458632f624c86b461155ad470b584659c1bd3309c2f42943d8460b81194746c17a51c9b24e9d80ad3243caee2849c88526c3785b11621a4685684610a3e8a515368c4986e022936428a526617226c24d452c24349d8c9454084990f210a50812a93a5a4742d8711121f43c8a519246c5c8992765646d17b2764cc0b1334e44703c97a5ac5c8b10954542247d121284325050b12443b03992a252b684697a49431898a3617a388569360ee1b8a621a4b55b0448f22e4c090525211a1b8530c929467)
(br 59
(k 7 24 0x11107b2e4615412722f4948948a2a8296831a4a22a4944949d3242625e8e204da664a54524a8285694a17215a5342e49d1bc454c90954644f8a517a1cd590bd1321ec8d8732524b44a90d09b414184ad346136b984d0a629437863214464b10b70e24484a8b915a508a688b2822f45c83ea1a4149291a13b6dc8a88503c8a65cc1cd8132ebb84e94a16e588b693959c54d5709d4951d)
(k 8 32 0x37a0a4443492510a2e411c9313e2349c8911321472a60dc4727e4951534a24e908a11620de6484b1672b63188293b2660b949c3e8b1292694b9921454adac20c92d6238b90de5e87b11655c0422549f8459212e41b91524a12a3e8de2c4318409922ae428b091a28457093a8a5ac3788b076534ab95b1224e44a8398ae48492a5217a0f24a92506e4cd0d037a4e12549cb986f18c038ad0f60ae5c8932f61e4a393a02149c3192921a1e4a38e21251025e9390a2a4a32837876414b092922a2442b49521a09d0a237873282484b90b91850a24a88b0e23c8a10952c4b7)))
(br 69
(k 1 0 0x0)
(br 147
(k 4 10 0x8a8a886f4946454b1052249c9832f614c37529)
(br 55
(k 7 29 0x9294d2c24a45c98726cab839892ace4ccb09194742ce524b08b930e4dab23742390d25a2155b0b70ec3385849d1723254b10e46c2dc59a7615b2cc5305849b1525042553b32aad8aeb36244968530ad11c8697b3065ac8288522a19ca591b65c65cb3b4620a4ec8c97930e1f4b585323625c5bb1616523a564a9ace5ac8d93b12e65c5bae62963b85f)
(k 8 30 0x27a131096ac63b8a915159ca2a8e2ce519af5cc51d2f1732b2c388aa320ee8da4a23aa593b2ae34626212521a25c94a8aa38b5ab22942a4b39ba2381704e1ba4348713f15c4946716747459ca3b0e0faab8a296e25ad784387d16e554529451ba4f53b296ad810d2521e42e49d276df8548ca554429670b714c48892a5a25a0e62995f16ea398b0570dc9b039a8e55d870a3abab58308bead91b2964543387765c07c4544541dc92a5a66d732b64844e83889113a3755912d5041dc4690a598cb8fe1411dc51d5155c06e3ba9612d2347304d8850da1f4ac8a5296ad89117c1c4670b31ba234a916e25c99092ace5541f48514554411d2d08c92e318bb8962449c98708a14c1b8930fe2642fa660974941524d9452aa4f43b96d2428e887125294236599ba41459d1512510e8686ea3217d7f)))))))
(br 88
(br 101
(br 138
(k 8 31 0x6242350d0fe1ec8e91725211a0fa309b12d24e49d09b0f622c3692227c49ca510a1226a88e9720b526c9388b28a2144f8b92524a88f12513b434478ee09b4a4478d5144172938b63322a8939714c42744cc9111a22cb882294a2d4a49290e264851cb516e234949125cc5f84e92d2fa6b45b88527649c4889b33217d5749d86258445c8d2e227c4c9130c911a2646d29211a0829da1a1925288912f0fe45830a8a1454942b95b2761365149682b22256cd593d47c5152f1670735142fa4e0e26a92914707f5143d97e0e6449172d5510a293a5842947d1322628b88b24e2546a95206a1365a87110a2643b8b92264cc478989aa234cb88912a474ab1270b59292265a92d2624cd4710d35406351cb989f25223c52a1a22c54a7608d434a28890ee23c9896e8c8e1)
(br 110
(k 7 20 0x1842d44e8bda72a388b27e16aa583387a11615855d971cc2e6a3b0e2fe2385259728e9382bace2be232514b59870fa57c9f93b2224943996a5444a55723aad816d4760c2749c94711a2e6968e12928b89691922e49c8895b23a4881391703fa8e46444865494a589f0e622c9d95724e474a9)
(k 8 32 0xb522e28a117194228af91316e12ca58ab27a4ecb543496a9a1451ec5507b4447084ca3229a274d50274b5534708b92342741dd2528a3851d022cb50ce1dd4d28a2f85a8d524426c5b8a895f15f3545589d29645c4f8b9494469571c228a8ea7e13a9882b0369512729291d27a4645c88b05ca9a9489111d27c4c85c91a06d122a68be9383d8968fa3844f8939222e49888f23a464468a20d528a22d1d5a44a49391923a3848504343e89124e16c288da4b44f88d1022e4478ab5349f87710a13a8e8d52524a85f8952a4514464d513a23457c8ca1a2ba388e108d2dc23c5a92224e245310bf2a41f49c88b1aa4a4a28a1474a50b511a4745486d12a24489)))
(br 91
(k 1 0 0x0)
(br 95
(br 112
(k 5 17 0x2ba16a4b8bb93f27221497aa623cbe9312c255c5c8ab12247c3b91d)
(br 140
(k 7 20 0x14d0c8a9e5a8d526223408e16aa293151cb08b39313544683756c19ca50ad9aa8b8ad8a922a9d8245674740f65a9170d51c4cb88d10a474970ee4342a65a94714a4c49c9451224443b93b25a6e89492d2a25549d8a52625a45149715b59c548910711366e90d15d4541c48f8eec58cb93316a45c9694b22a2449898b23e118a985a9152662148694d28246ca99a31330c2a292e474a793b34e61d7f)
(k 8 30 0x1250be8da5e80da5ad3114a2242694129ec48dd11f22254c9c9812c65640853314114700a524b49112fe5e8dd5142249894d11a2ac9c91b13aa78368dd14a09c1f22e9295224a374b512d4a46a85ea7a1dc0fa22a47d290624e4d516a2949e88d29212d2c298835236234aa8b92b22149e9a345c28e94a8a11f2d5111172a434a8f97a16a6e82893114a46c9493d2ba2b66e94b1aa4e4575151774b40e6b396a11559caa95d1265dd870498b50faad92d0462ac8d91f65c1c42d49b5fc56d170bd2e456c851291fc2749891a1aa26cada9e22a0da4e8a12a611c77054a8a46c4f53f2d2152a78a7ab6252bf9530852e446ae614a6048a9732b64e4ae89722e2e48db4692aa203fa9ea88a3a2a1349d84297225c136b99ba8691d)))
(br 138
(k 6 23 0x2441ec3b93a4d88123222c3880ce5a9364944b87f252868470da2142748f047a4a6a84587129424a5a892a1a449922b28b8991c22a44a87d)
(k 8 28 0x2d486825c9927245c54c8b03293a3091909d11653c8f8712ac07c4503092e265451452242247d11d4f411e548772ba4443e94524e2749684712e428308852545145f1250898690fe47d252744083d15b11c2347109a2262f8510615143e8850b646c6d0a9354114428e12e423c15b28e549134949b0aa5d46a8952aa4448e93d37413645c971ba2250d0234891cc4e88c92d1534e4a485449d08995b51c45aa60ae2252714d60470a4a55c8b93605149b494732be22c56c8d296464428932262547d05f14753c1d91322e5591b1aa25e27225cc093655c8ba1a1c251c9c93b12a46c9991925a49c5188b2266e96a5e88ca5208fa8aaf93d2d24fc4955129e1251ed271134649d8851aa0f62348f044ca2892a2e4ec4b80b2320dc4590a4794a14a98847ca3a1a2ac8d93d27e4a42a96911e2949888122424a4da22112368b90a884b0f625c9393326cdd3243548c88696a22444cdd262444708a912a47491)))))
(br 78
(br 106
(br 147
(k 7 27 0x89865d1502949889752c3085508aa38b50b5192264528fa0f63fa7a0fe4a54f0a547c2d53b07724a47c5a93144c2043f91714a31a468975840d21f54711f3243888116425c4a4714cc18c8f9130a65a42a85d11a1a4a132c226a38b524a14712e02d8b35e16c4982f2fe2842c86f2ce9e9660b51151dd132b4284a907124a5e83f94737447c95)
(k 8 32 0x5842ca4e5150ee244104c92262e68f89f1334ec6e8b095d4b4aa88b95d4f4378bd29a9885990253c5a5411421962621968b8dd25e4cc508a081e8fe929670fa9e832ca547c1dd150c944c4544b96aaf91d2521320ae9965fcb391f4542688fad617eb088b921234c2a624e44554d0de0bf2640c4c90fa535252822ba82898a52038aba98aaa0da5e8a396a1314a482a661170ee3253126626255ccb2da2eebc8b52824953d08bae65fcb3833ab61ec4289308a2f4a086f0f22d4b309296623e4a53110a414b4845d254fc2cc9f929262a58aa93d2954f065a424bc8d96b10e584b695507a4c4ad93f0e64cca094f5144b49294224a46c969310da56cdd54408f4544f955062504cb23a414409570e225c898871561bc6e89514214f32c33a3e548ad))
(br 100
(br 112
(k 1 1 0x133)
(br 147
(k 7 25 0x27a4cc77112659772761f44d89eace4445ac9987d4c427a8a9671264e49d87d2ee4cc8896a5041152d6c599659c499332225fd2508a91732d2d08ab52a98a11412b422a4cc1228a92154c8915a5049c8b50318794544491326c5ec5ca7a4a51f13111f0fe44c8929415d32d052522e5610cd8b52a2828ad2ae45c11f5347b262ae92d0c491132c6d53c26c4b9132f44c4dd)
(br 77
(k 8 26 0x1472a24cc184909112662051509ea7ed288aaae22a2e47707b06722aa2a3e03127e47d152ae1f4a09214c428a51c5a8a10fa4e52525c4cc3ba760398ae9ca9e32e19c379570b525cd5892b4a5043294f0fa47d130ad8aedb84bca3ab621a4b8bf29e5cc8f89894f544ab93b57447c28a9f91123e54cb5ace24a4b91327653cab8b19572664ec98a52c9849447c6732e58c4354f4cc0c64fc56c352c64b44ba6653c1ba7a4bc25c3b99624c3f8a7a8e4ecab8ad91248489abe07b0de4841ed632b2214672264ecab83f8fa2ce2224b93b0625a94f04c2fa444ae85529a4b4a786517a9895f2c22d4868b945c2e453c9693356c8a8170ee13d19c9681044492911e1648893b12212c3287f2660d4670ee4b51f0968ae5454f51453d312ae22a8b88b8de518ae90d0e645cb69ba0dd0734c49094f06e1fc29851c770f47b0772148b95716a2241dc9711f44d7b)
(k 7 29 0xcb22a196a88c48a89472f6bb9652824fd2511504487351ca6929494978cb282988b4ab62a232c5aaae0ae3d8928bf22a4bd1711521c6e82455b05ad6d11e9894d2ba58434855172658810c25ecaf89da3e1bc52898a66504a78a110a1474543091b2f654c509412662145c95127a4452503d8909129297a1221b4b690d3745a91a098a4a54448afa5c43294d1264b48d96117253ca08bd115434428971ba28513))))
(br 86
(k 2 3 0x4748f8b9)
(br 112
(k 5 14 0x9392d095112999291422aa4ba3a4fc554dd0891ba98894a42544528b5)
(br 101
(br 110
(k 5 16 0xa88fa26c8b88d2aa4e44a4b51114b43682b927494c285912a13e868a9)
(br 90
(k 7 17 0x4687909b2661943887d1ec4486911325c4cc9e8b92641a4909512b225ca2a7e23e5585148fa22264388899565544452525e1224148d11724eb68468a68f60e2ac9050fa5c846a1a8a84c89087b21a3484524e0f6a68b0a0a9483f86722e2343881b08625cb312720a24e4547124a104a5)
(k 8 23 0x339890b3a664149091114c59c92a822428f88a93e53c3099b14d56416e469321f4454889572821843e97b20a174348732fc234b3052a4a1e488927092a3e51d05092ad64082950523a4b533030a664b8a288ea4a898115052e405b94f2ba4b44ba222cd3104254525316484409132342dc5f93211d11a4bca3a66264ac84caaa28aa7825111194265132420fa4089558416b494aa9134740fa55caa94f4154514551c4c95125a48459897504a91210c59891724bc2b9521524692d2be49c8894d4c4a08454429270ba8ea7a204a790d45c07b1a47907a5349f8551322fd2911720a15d1ecaba3a1f45b88f95225ca1)))
(br 137
(k 6 17 0x2141712dd3b2422143d9362e42247713f46c10a3b8861364a82247705c1dc9907729a10c370a8a4a4344293925a4843c89323c23ca5)
(br 59
(k 7 27 0x7315927214a9986f12e4ec4d94d11127a98892a8a0da5b84f54f49c4c52f0a28b34952d16d24e1fca292d0a62dd1d13343490823c8d17e18c5586f030a4a2ac378a626c494b920a17e5285290a8f8a693d2421e44286d14a52c4b8bf1661023fae602597e9e8b32fa44486a2e5e8950533743752908d4543e8a1)
(br 95
(k 8 25 0x12d23a19c4144c947625252a48b83527a08a05c9534946d242214a2ada266bd89088919c4843711755c1fc271325e84d93d4341122356d21a4148889313221cb50870732244313311a08a8e8b52c245c4890d27a484a504697a19cb30a28a926216c49a4a4b80e288a664e49097914a2d49789722e53447d1d05294d2a4c89535ccbf84b4a297129ac49530ba296468b6b2e1c52527a4341364686d272434a29592e482a2a16a9484d93d21a244949ba08d374969210fe504a788da2e4345088b9252d425d452760fe438a7a8e24a3752905a8da21c4c8932e42d4469452ca4151508d1654c49d84d172374a09522b20c25e87106e56c888438ce454ab8828fa4a42a4991420892a43e94a1728688a86d14a514b547d51)
(k 8 28 0x19c19c891024143f85b8891bc428a90bda3e4b48e8b52fe05ca78690761125b833952328ab028a5b45c95d0da8fa8e5652523a4f48881b4730f209cb710a2621ed050b64788f93317293856c96a8e1a48e86f2664f44743696e2144783688f0f22ac938ce46c14cb904e388299392541cc449390f651c2dc3d864d4f51d2510a23e938a91472ac3508628e49c4097f0fe33aa79212b623c2d88d2cc266448338f64843c89091e52d0d0b32941b4aa94720a65cbd95f2a249c54cad94f0f2554c59312363884d1721668683388626452aae05155b26ca089926249d3d11e4349718b2fa2049689fa36224a38a512e4bc9c9312422a4b19272e625e868ada3a25517)))))))))
(br 73
(br 100
(k 8 26 0x868870a3a1a448c21122666a83207110e4294a14a2722148925a2e46705c8b98c256d471c2294898f64c432644d470d520ac095d06e21c5c9310ac2245290d0c21ec4b46d16a19c708e628e28e21c4490a26c53d571724c439a7a52c1131ec6a85e9124c442a3e28a52a4e2cc5044ec14490a9a9385997223c4f47f127294388428b526c26d8512d594355251121412ae44cb527259c3688714a354a5a1a336829311c294849493a524c517030a264c497119090a3257411c9b25ea39571471c45f97908c96a43843ad60e23785704f57116a575194cc4b88b0b54948b84c8ad10a1945f9051aa134b911f11f14c399252524bc96a4e16623e9391a2321212d4ad11e5c4c29491721c42e4939491125445691a26c96825d214351312708b44c5f89b11a4945592d2fa1e48ba6238515)
(br 94
(k 7 22 0x990f62245288f90a1b49e8a696a3741c48f88d15655c369b732e61c1384756c5f8548f216a384971272b617d130ad97e1c4aba5a11249c9890d1729082144523c232575792422e24483ea624ccaa88691f5a42a4c9890a724cc97a9a2946e8238dd2b64852d14f17947c5a8dd414464aea7a09da8a8fa4e25d470bf25a8b8b3)
(br 74
(k 1 1 0xb3)
(br 153
(k 6 23 0xb50ad14f2d48885f23a4c44c43b0a6295192922345142d46aa9e5344ba8e2b68b8a897211a1aaa88e212e24a5a9c213151c239365f82f8ce1729385f93911e1fc3395f25a6e8a9)
(k 8 30 0x14122a434b995b043890a4e8a890aa2232a096a16640830a6222a388cb8f624e44c8ca9e1b44887d1130630aa8a95a15c08d24e5c8be21d1f14525c09920a6a92d21a144888590da28e46a2a0da5a85c8f610abd8434872cc11aa89220ae568264d509924a8a88d8792d48889106111f2d48d05f166868438e2475190b512956c972fc21a5a91d22451c10e4c8712221ec4491d0e62143e90d20a2e44c4a78791aa1ec3691a5f87f23c22611317cb38ab122a3893a3e8a87b0691b4514970fe53c47abe0570f62645c9112d44548d1150dc9891d26c4642645ca2a1b44b88112247c52d2719c2d42d49925a25c569ba24a3749c94123622a8697325e29a5693123a1c44088e91a8b81ec4b95a708354354454712924388d15a16a4b97e45c339132be49c6e8e1294454a9)))))
(br 92
(k 1 0 0x0)
(br 68
(br 138
(k 8 28 0xb509396a414510d225c4386d0de27c15cab0ba2cc4788d1160da2fc4d8670fa2cc991022522950d2be15f23228e8984d19621a8f8ab0a24f4b50ba1222265a96b2940ce614b52664685aa2220415cb5855266568468485132d42a8528fe4649485124e4f4c888517e20488a4a6486496b4c42ad1723a1250fa5286716615c2989b12e44c938610de22c889052a428a5286d2ee1dc4f91d22e11a5588f2dc2a4288791161fc3387728e2149d95924e4644f86920a264948a50da4a8e1)
(br 91
(k 6 27 0xd291e23482a4a17a9992713e1a49d9190a94444c85e94a28a147515254fc5151d0a92041791cd470ce4cc8caa617a4cd3d08f136868435211dc2a4e12c22842d49ea5228a56891)
(br 134
(k 7 22 0x1931324d816a338a8b0a2945f95912a9c8ad14523a624408a115a4ed8147c3248713909ca8e5a97f1ba255190469923684a53914a4144589f24423c898a52524282148985eaa28f88f9920f2468dd1dc136649662a28b88fa7a1924b94b)
(k 8 38 0x8993617c47947192294b892947c4387716d2fca589712949c59a0a23ea68a688d1566592f2aa4e48b95b0851522542fd390a29ab23632454d9351c14d752d2694bd1451dc515270ab32cc0826c5196a9489c9ba9285a9253266049489725e45c569271ba9e864852a0a5a44a46e96a5085a93d13f47d611251962acc096110e2b49c90202a2a697a548cb2362649e92947c64a621271454a5511424eca08ad092a4e152439550b54f43b94729625d050ab4c49c961097375330a93843240e28f93b4144a8cb22e1052d5272aa3846e9310952b5111552ea5a42a692a8a8c83251f15a464548cb2442945ec414ab2f43b85290e17e488429132b49e91b1ba25c8b8b31428e83125449e98134a5b44c9114954519223429a5f54744c6594b1c205aaa68fa4e1522d48c91324e4f4488610da4395511f2b45991712e37521))))
(br 91
(k 4 9 0x5597a4345a846a2a1520e28a92a284948e1)
(br 143
(br 100
(k 7 23 0x13217e13228a8e0a528e4542baee298610de0a2458528fa22aab94111a2d41346d09da2a658e107717a4d84d8a311a23c9294111653c3697b1c211e9891b14a2f8135152622f4468a5252938938851474fca11292c22444c90d09a1b48d88d1aa2940b82706e1c449ca111e3d86a85f9424b4828b522a49c2c85f8a51c487)
(k 8 32 0x928b53545443988121a1644687d09c94a50886a2a2442d8ab21c1b8428b51222ac3e91515c2b66a8ce29e3b846aae236a488c8911022d5452fc0733065ac9e85b1222acd52f61eca7a8e1422b99616a8991d06588d2d4b49450b09964c8810ee9381eca111e1b55f05706519c9393617e2e65ad1534a196c995d0ae28c4887713e194af93924e1bd310a523609a11a92a8e18408d4c4ac89127e5354724e1943687b12724a5a4488470de55c5593f284458bf0fa514cb1365485a84686d354950a90730c655c6d156184378518fa2d44283508f1ec4580a43d9315142ac770e24d84c88615623c3e8be2624a82ba1a1211325f87b294515272f4294e1))
(k 8 30 0x872fc0e216aad92f2925fa8e21a2d47d0632340929925aa8e21a489110d554437823b2e23c4096613215151d250de68c4596b26641459a6209d93228a4a46a87309b2643896a5ac3ea8e4448289f1164cccb01cd3b2fc99afe10e324988d515c2344c44c44794d30e564a28648852f21e4c39195444f5971514345589f32c529aa0992b29d90525223c3e94522c294b326626c77026c52891102234aea8e4c4b357c151099324bf354af8650c2584378791362ad1700672356d0f61bc4589f0ae6a89b32d1323a0929961f4514a551c3286f23a55c354b31164cc5b5171191328997f136444a904c86d242554948790655844294d222414c285a8e66589b0915245184c93e4743785ac772be4149694d2a25fc9d93d2661948d10e1922b8a922e20452a4e24e4a8e1)))))))))
(br 130
(k 1 0 0x0)
(br 106
(k 1 0 0x0)
(br 137
(k 1 0 0x0)
(br 89
(k 1 0 0x0)
(br 49
(k 1 0 0x0)
(br 141
(k 1 0 0x0)
(br 138
(k 1 0 0x0)
(br 158
(k 1 0 0x0)
(br 112
(br 134
(br 103
(k 8 33 0x9d56c8c9291ae26c5c9352ce4c4c787b4b44bca6a8a5a4a88870215492c2a284bafe474c08cb0cb5745055b1676cc75d3b31e57c57ca0b3628ad389789690a0c99a2b0868aba184a493abb88704ca8aa684294d5440c993a9689532c794ccac84e84a49d2b4a2aa611d2ca39aae12f21525055d654bc94a4207324a524bd94154cad94d2ae266a883da8a1e465a6e13a13a979572a24a5170ad12d11d25a57c9b9c710ccda664c43c9212b245d8308725259cad95713223ac293724a45cc08c9981292494584a4a662ae8b9692a64a52d15726e3c89294d2b65752158c25e2149d30225c929832b64dc07a34a429974bc4398f2a260c9b925276969852b245c159572425b8928aa93a69c3d96712111d275370ad584968ada2e1e493)
(k 8 43 0x344534a30bd0648ce06953b56d2f2c64dca78097344269962c44d8a1584569632b6196a493729ebb897aba1a45e8b94b425d4d0a552c5344ba3a4e84b8be0cb1ccc094b10a3246d0648bd274658b710a25a3a9220ce93897a3225e5347f0a29969885b896996a884897e375330bd0b72c45f95923223cc1aa603385e96e25c4c8dd30256d2f2a22b48ca66448a69864841625244d8b90da448b98978ba99249cc1aba58c4b85952f4cc9d26a3364a85090a15b0a31cd2f2f45f82145e95a28d510c08712b4589731374bcb69612765244d5310be25cc3167266564a98bf12225424e4e96e3f828cb10bd14a3d8ad0fe30d2d0b983b8ae28c3585190a4c43f93a0e6299ab12260c5a43394d4cc534328752626189508517ccb033a9a324dd4a4624b9aae15111a504c28bf2960e64b94d16e30c4a8a525258a4a122494b484d14a5248c9310a34a4b08c311e2646e8792424b4ab8908852c493))
(br 142
(br 94
(k 8 33 0x7515d4c424c2623aa4a4b49095a3444a8908e22ac17214c930ca1c44d89521426849a52222b184cc7b2624e8ad89d25a4844888523c4c4c30b913142ca304d95729e35c148949724440e46d11e28c469375149d9330e21341a8550f25541414a4ad26e489491294b49889296a2542e49d534266548ad9874944a97529a1252a61489129a4644a8970861252aa9986911e1dc8f90a5cc15a2454d276554a49174a40cd6303f0a62b43d8812e625c478e617e618d1514495310d1274388a6a424484493114d12d26d331314944b9572dc5540a92b48916a464a48a2a4a266328ce8be0364785b92e28d292ee32e9893518697856ca318654c1c494a4a4dcb1)
(br 90
(br 103
(k 7 23 0x55c2144445448529a5944e897242568b1122aa85c99229a4949695711a2445888526e484a8b022aaa48a10ad4e40f61c42193730612d3909d4b4358a109990e54c530fe2449785c91645ca48ab3441ec498711e412a60454d4d2624b4a895d2425687719b284545612761252143f88b1562c4a492133252d2f12545c1ecd712215a9c8d14a41dc19c6b2ae285630950674cc5089711645cb7)
(k 8 27 0x26e1c45c8bf0f22ac4687f1362844a92506517e1843a88d1221645dc10aa6ace47c8582b8810e65dc3390b5749083997e45c9a95a13a3884e8ee2921dc889360fe508f625213a3d8592165185ca5e09d2b63d9ae24a0a6569212aa524a889525e4643f9861330593249317c30c1ac932ae4bc6b92e29a5dcb10cd9530ee58c4d9972b6a695124a45cbb9332dc1111cc909272a252c9d9372d6524aa96d2e660cab9632520fe5189696e2542f91714b4bc274b156cd10569a2554928bf15522253ca68bf126858711862ac2ba688d712d42ca69251865184dd254a426eba9512928f87f039a168b84e51155c2f86192e0fe9784cc9d2dc184928972521cc6194b15624c5f9832c531))
(br 78
(br 103
(k 8 28 0x19326c484a884ba520bc3b861072224a0826aae4c48f84aa722c40ec33a9a15a3885cd5568c4dd632922224d49b95322e4ec3f9a22b61524841d9122423b83aaa21844ec531315349c8b2a5e2e68580e47b4a4554710ab1524a91f32c3c8e60ce11a6583992a2aa1e894a722a626c851295241b8790cb34421963222198ad95507a524b730616116e52c9c8399ae2852f0d74ec6886895b2ce152c193b142658b2b1e1a2bb84e56747c2dc4e4cb0ca2723d8d8aea9b89c8a94c42554d0c792d2ca56929262cd85084a9523c86895b1315742a56726a88a6602f1ec0aa0ce8895a29829ae626e2149a95b35c0ce889290b9534558791ae4a86b93652493)
(br 100
(k 7 25 0x23ead94d252216042aba52cd291127649c895245493908d2e4a88350da47c2156d1a2658548a2a2299859c9bb0a2a4689532229786888b95325e485450b95b575030a3d8cb214548872421b49d842a8a26d292ae1968f91116d242a685521625e6895a23e9a89a9212ba4e531)
(k 8 22 0x52cb08a90ad2e4534a295b26a5087713655c4d4ad9a212a0b94e5311ae8580f6b393530d1f10a098a525448b8a930c8902844c4ad11e1c51f30cb18a325a24c339772b61dd110b922224c969952aa4bcb496510a4d4a6a6625c514a49392a25b4548b2a6255447c8f0a1254535530fe2c4284a313611299899aee15228d5b03da9a266a99572e44b96e1175844a9392922c6c68850da4c4524a09bf262a592f26e2ac9a9a30690f62e425cd12721291d4aaa6229a4489cb1e2ba0ad555691a2112bd86ba624e4a90a8a5e2b68893959c25d354cc2a4688aa88d05e4d5312c42969b8bba4e2dc5852d26a8f84c456a5212e8582dac223c4284a9422342aaa48ca1492254d0734d4554509491a223545046a6258986067224aa8449561a49a8850ea30c4788d1292c4254b928ccb)))
(br 103
(k 8 27 0x14d4643a8f652c4a469192368398ee124438b68e22844488d1214e4188552624944a83884949a89528a9c8610e21644d04a124b69650ea2241089c9721ad584c28651725ccb1832a4a165291292c2968d6aa21261349492d2dacb85c89b06724d2121422254d213445a4449292a217296aaa0a66741a29ca962c232892a2e2b69d892a6224a9b84a9252da33aa89552ba9988f892aa64c49d9454d40de5cad224a26eab8924b40a15dc9c93b4cc4b88baae27c3599648414c2496e10e2665c9374442c2714909372aead9510ce5142da5e13326e5049317b32cd383387624a248d12720caa9b062b625ca98872ae63c9491716eb1952088a6e32d330f65443895b12a1ac91)
(k 8 22 0x26e949532ce9c91f2ae49810a64844485224ab91756c4a92f514224751ae085484cb16e344484b098623e444445332424944992f2725492d08c9610ada8a5445c9ad0c099226e948f635c93119254465392da112bd90a55490a9a1121124e45488f2fc9a8b6a6e32c5b8d124424c495330ca444a695726a1868f9391465d496a620d724e4dc8b9262a43a8cb12522421c49a9a4cc0ca4cc90952154948952aa10cbaa621961ad2d049c6d24c3a91122e494658670aa0ac4a8a91125f832c8928c1723a933344126a68a911e3444a92216130e2454d23245cc342c2422a424c852fc1c44a875194478d126e2dc97)))))
(br 136
(br 110
(k 6 27 0x9484d9330ca1c4358d10ee254d194912d1225a44e8d158c5099e1a25c83d9334e44485fd3354455d8313e23c24a9999213a6592f05728c468234932f461d53)
(br 146
(br 84
(k 7 23 0x42c8f8c295125aa986116e4bc5f816cc995123e23ca99261263253f17e32c2526792e126858a10cf26e2e45eac625258c8925e12642d312b419c4b8871ae2dc4a41953f07526a678448ada52c09912b4514a9ada27eb285685132425d510bf1e450a660652b45b92d12e32cc30bf06149321614cb915623c5f97a0f66496519658c42cc3142468449511262346188f2ca4a87f)
(k 8 30 0x989025689f156254388990ee23c42d6d0c3284b18a301ec9724d331361265c84c8b535c45c7f16e32c9086b84b8a5926568a12c60cc298751360ac4b40f6568da26cb68e62524a85685a9261cc4d96d21452c9f9491362e5210ad26615a8c9830922a22c9492522142d4951563099e0cb42c42cbf12a4685690b06796a2e4478a311a68c9316e54c61aae17e3c85684a8850f64987911e2844d90b11a0f65f81ecbf1fc65a3e0672162ba4d45c99e23c10a678754a4ad2620ba3f83d8f20ca2f9921212a68f8cf13242c5193322426e8591f1860f29898110b25c568ac8da0ea484a6af22424b5510934a44a84992115a2e494807e32a522241cd2112a1e44688f15a192124a48750811946110b28c6184992e11a558dab2a2163b85353327ea883083a9025451f51442d2d214bd))
(br 74
(k 6 13 0x54ca8a521b48b85aa6219eb285448909333d1f0cf4e42f43f88917c09990aa29122742253125eb489c83c93a4b8a9)
(br 70
(k 5 15 0x2322a49c8990a89265c83a8e260cb189d1462da61885aca32c5087f)
(br 150
(br 97
(k 5 18 0x131514429630ad4a4ab8d122e4bc9d8bf29e262aa9190be5b43f951)
(br 90
(k 7 17 0xd119e0ad4cc6ba6e4645e89b1572fc13ac985f302544b592f05660cab8215932d660cab83d9264bccf0852668584e95119e9c8689465c84e4d10d12844d8d71322fc8c90b16e4b856d3329e2148c8c8a5217c308751425349883a9ae2fc71)
(k 8 26 0x46413a3da5212910a0ca26c9d2ba1c49a8811ec4d46d2e434461097a6619e634152a2a665c87104895533ccb2720cb1ccaba1610a26e39a9a19e5b82d8990cf26c458389224e4430cf10b4cd3105326ac1819435c7b13e16ccf0da22c2b90b11e1c49303b16e2666587127242c4794213a17236aa607542c2624993518424c5b29a4bcbd0930cb274a31572fcad0d101ed3707b4cc6599e0e6978148d2244458998ae1269a890a165544295301d885194bd0932fc2744a4931c45b88f2b41cc5b8bf11e5092e0ea22e5c88f14660ca79a126e4c4688be09933c5b8bf3060ad56c9314653c5949aa6636eb486794226ea68999960a32665694d2a64e8b68bea887f)))
(k 8 35 0x6782d4b93226d4ae99d0ee60c998d714623c6194914213aa69691229481ec6896a26d1f17e1228c81a23d8a119e4bc9d4c4186329120d4245850688cf0995547b13725cb4849b0a5142e56104ba9e4dcb4b224644dc9126223c4495a0ea2245f13107b47ca91330c35248b9190be5744b8485792aa5252925e1725a8cf06891f2f44f9612325249c8971c45087f214344288d717e17c3a82a84b912574c18d11774c44cd6314617e6185c95a5e8618fe12658ccf09d1a4978ba27233c9991f2ba464c289317e17d651312c247c4c4bd1332242e4cf0cf4644648f0bd17c5088c9ae368568a909d2e4688a5a9ab68cb))))))
(br 110
(k 1 0 0x0)
(br 78
(k 6 28 0x56830d2f19e26c5b815256d2f0d61fcc188f216b6aa61c44994f1465352d0ab95311e42ca7a5a28cd10cf52cbc82b52d4c44bcb114a1354bc6189312e5e92714d1629c849d3517a30c65a3e16aa4889)
(br 144
(br 148
(k 6 22 0x29e2da35cb993b30658c518c329e968bd0ea3443f8b116e173555392f20a995aa685f32256c4d9371a28f897a9222442ccb)
(br 82
(k 6 24 0x9923242cb195d17a968c92b4a487f0ea2245b9391412162164dc8c98d28260cb982995347c2a667a8a126478858cf224408a997e28ab195a06524cd716e32d250cf3442fc6b96a196344ab0732c432ca3)
(k 8 33 0x2f424c2965681ec4fcbd2b417a5b4a4959312d2a9a6049316249c408a98d64c424cb547c6ba4a0b15052d1531d43f93b27258c8b92f0b5a4a4d4a89312922ae5c8892760ad95a929510a64d455d1f27616aa69262ac97810c504aba3e2d4ae854aca15a8ca4a4eca4827e5688116d4dca288d30e2c454aca6a49d94903b9aead89111255d2f0a895a35ca695d0f258caa9812ee1c444949276dd93954c1ccd133c3022f45a8568bea4a4c54d25a344a5a3e35c4b9652c6234ad91725eb98a305e897054d452c6a5987306614ad2723240eeb1a2e28c52d311832c693a4a0cf54c939a33065cc4494f35c11e9297e5a49f85dd2527e56c678bf0869785c92f0b91ae25cac98923226425cbf19733c97a4a4e54d1a28582b55317a4c49389710a58c5896e11219e9693726a2442998323e5cccb09291e2ae21c2969fa6e2dc40898836a5a244a7a1626eb495a344c3)))
(br 72
(k 5 16 0x1945580e29a88b19e52cae9264ccb18754a45888f0ad28c65889)
(br 150
(k 7 21 0x97892a164ec7324e53c33c42d2f28a28a4fc376858bf34aa9a4a2ad330378871a2216658bf0f23993310a10d5b13f12e2fcad88f29a5948bac616a5884bccf14d2d4938870e22144ccd10f22fcb187f16223c65a5210b2b44d53947c1a25a94624a6189492509fa164cc7516e47cbd032a5217ec896d2922765c89c93226c4a4d711a45c2f50b1862c43c93313349493)
(k 8 31 0x5b4575290714ccb1826986174a48bd1465a88f10b0a51330ad1ec5941b42b5650ba294c6a525543aaea15aa299e30c19ea292917e30c5ca1609333d5b14527e8b894a9214a2e49f91a252a696a2164d4558a510a2dc5f8a318654cc295b4e429a858f204d8d726656c4388d14a2fc4a8a30f2498ad0da2dd453324d4b297a2722f5410d719e2dc8b8b911e504b124e9289c99602a64c99e398ae95615a4082b4cf4a45196a16c468c315d42c25254d5d534a08bd11e97842c8ba4a2846484d12a7144c8a30c232cb09120b39265a8a993230cc08ab0ad4cc478cb47c2b569)))))))))
(k 1 0 0x0)))))))))))))))
(br 118
(br 106
(br 116
(k 7 40 0x44c2fc21d5111a2a2ba8909061843c8a920e5545893f13a5149ba7657c4854d1122b42cca12b254c8d890a8222c44cab0871bc8b93322a2268f8a293e0a69389394614547c9d91724e5c82cc9d9729c8838309664ec4695327a2fc51a5a14a4b497089a3e27c9991724e4844b8a125a24c91)
(br 140
(br 92
(br 150
(k 7 23 0x135b5362644239672e21ac584b306b5542ac618e22c21c824c5851f0de264811ae2ac4f9590e649c9a871116328a693f28435c2a4b314227d1114d0a50932041346d584348d713f4e4508b3a22d3829a9dac22ceba89da6a8389a9913326051514d16f2ccc893720e4e51b1af31a5548a9612224ac4095b2725dd5105196637a8891b0ca4e53d)
(k 8 20 0x61c4591b0a095229e5189913d2ac59c599260a32043688b28e8ea7e24e1669da9a09590e35c9b94b4fc30ca51110674e4b30d75fc14224cb32664dc95a3622222c6d0c08a52cc8ea0e0ad24cab54409aa6951116284888a51dc0e65089313b2641684311a224204ad0a559c359352fc28452888a0e20ec093e0875ac2982b69f9425189a8ee19c21a9aa0e282b389990752c4cd8f13b1428d8b796b4dc27640a7217e28cc08720ee27650a4e0d62852b0a50ce56c8d8a68a694149cac95b216518408620e28e89f95b58435c604810671c4cf8c32ee5982f8a51664dca100fcd72cc9396b0ee56d3b0a50f256c9b8990ea1c4ab47c2cc2253f17141ce089f282664c2a22ba835ca3a7e2044d4a69775049c877332544b190711644d15))
(br 107
(br 138
(k 4 10 0x14d2144fc96a3e6549c9353021a4b690b)
(br 84
(k 7 19 0x16116b146bb8aa88fa229f888a7a1662c895a722b24754105451b16e15c3a8792858505994215c359990e22c44093910a5054d0b31b40d64286196524e4cc4c8e26048e9550831a44b99925a5ac5192b2944fc89050a6660429883112166429770ae1ac2c8a50b347d6d)
(k 8 31 0x11f00fc65184a686b2cc22e519630e64d49092d1595344586f09592e5b456575352204c98a890a2b29688b46c28c4598604092e4ad1b29427648440aea57cb096b22e42c3791d0a34d49391f29a0fc61afe15c5b9421062150d07f0b3264338b716403a90e4b942204ad0a314a264790850d236828d2121a4d4378872821645346d11a0d6558508f212e4091316e3b825cb293724e2148e8790ae42c219422dc2c8710da63c15c20c9725665cb98990fe9d81552147c10a418d627e999130832acb11511662c420d3f11a23e5692d2824753905843f87314d1bc0b52b0ea2645992712b5c4528812842dc770e20795644b91d2c41625b461a3e2aaea1023491212e4e41951d2ca2b49398127a4b511)))
(br 113
(k 1 0 0x0)
(br 136
(k 5 19 0x2a43184b44f0a349cb386b17e2aaa0893b026648f88e8711425984ba56438cc8ca08aba939139224368b1)
(br 97
(k 7 21 0x10e4dca6aea59ca39272a22cc24d390b32fc4f88fa2a1fc2cc6706914d455651952a664c4f96515149c4688927a4d48991541c1162dc2794218c3087111a204328890aa10c9b8a30ce1fc5991529441c9d947106534ac8a517e4843f92b27214c339150a12dd2d)
(k 8 32 0x838b329a51c0f25084555929a8990d1212365990e6ac2a61dd3517e4f4409271469684b45690e2a8284870a12fc4b4a396625d8f0a10838672cd1306725c21c5507f2a4558508892dc1425faa29d82247311a1a4908991262042a967116b983022da9d9412841e49f8d21b441c379730a128c2789f0ee4f430889204cc86521c2cc584ba9350ee32a0c8350da438bf0726652d4742ea9f91547c5880f25fca891b21c1e8210d215325c830b70ae41c9b92d08a18c1f85f07a2c94212e2cc348590ee1e49e92d2143688d1261264c88f8ce2041dc8924e0b21c4aa87722624cc08430e64b44485b87301a594b096b09307c2194259c284b32fc166508892e620c49859a2625c8f8652363f8d68670c21a4e08852e647c5b86527a1b41050d25a6651d11614d5d49691f16b4745993e25a42ca09812e647c32a2a06722a388892a447cab1465284984d24226539))))))
(br 182
(k 6 24 0x17245ca8a1a1810ad204b928a8a9270abaa28e848a766e42e44d0ad2a424e9da829c88a9592c64ec6b8a52262a49901868f937266604a294f2ea22cb92e627539122534a08a52264ed6127a594428a1)
(br 82
(k 6 33 0x909652ea5448f9332562449694522a474c28b128202dd3b186508591225dc59a422aea397d0a15844c96527e634ba92b26650449ca394d05259d5d0695142851d14145496991564ce8a91124f4aa8b9)
(br 137
(k 6 23 0x1f96614c5b9072562429188112b4542cc4f9672a61dc9a8ce2443291d25a4cca08aba7a1e44850d162554448b9)
(br 68
(br 147
(k 1 1 0x16b)
(br 134
(k 5 16 0xac9772b68f97129e45cdc86923a25c428992c22c539)
(br 154
(k 5 19 0x282569b1342214b296327653cc891d2e21c48393733a6145893d)
(k 8 39 0x4398615227e186918a2ab6194ab92b13f2044fd5d4f4ce9ae162baa225342b4c0a8264435d6b0c34545f88893f0ca6748a99113a1543496616435835d3d29a214a284d15d2c57913204753d4fc2794f296194c4a224dc4f5172664ac4f5b52762c6d487711627e8d99931a204246514c491d444c59673326a4acaea1754fd9d32228ab586113f45423e2a51127aa094d1110b31ae1a4b994d4fc3b88b3523525d5810aa46cc888aad65049da7213d244279592822a4a694506ba728a89f8354ac13d28c55a228e8a289abc86b17e5c80974f43288b2721acacaba0d42388d13a2b25186d1028894d22a27a6189317e164598c613f35c4888b27621c6184712627a9b9331a94ac2e46b0d747c624b133230e27ea287729e4dc8d88b2665d55909f98d26e5d4b0a22bc89d29ac284753727e45c9d8313324cc958b13025344ad5d28444479))))
(br 88
(k 5 17 0x418a11462dcc292325651493a425544589f12641c9e8bf)
(br 92
(br 136
(k 8 27 0xac838a7a58c53c9d93f13d194195812cc4583a85190227c4588d1529c8194a09662fd2d0a92444f58517f1862fc5089f1162ad2312315c3b89e8871224ed1709f3063688f92352c1b49693b11a244459630ce5aca994b30a45c4f1a727e5ad3703a80e91a59833926244508ad17eab92713f14624c5f8a10da1ac4fa561814f44dd9725a5cd9112341c8a828d3d27e21c4b44988729632ea09662828393722a27e21d2b1075ac4fcc0851aee8f847d810ab4b44993717e2853b12d2768e8a98dca7e4b4c9854a765acab94b2e26149b92b5556111f25a4dcb596f0914e4a09812560ea4b56310748c2b44889eb7a6b84885a2462cc959372826b41a93911447c9b94b25635d151712822cc91b0a0935dc9f88b20eaf8959852824dca5ab2102302ae8bf4ec1cc9c8570ce1ac278ad22a30c2a8518d21c43c8bf276234488a223e4aca78c30e241c9184f96613e4088b11a4ec6d08b0ee1260e8b32ad79)
(k 6 24 0x17e53ca895915a0aaa7645d2d23e52c9a95328e22c99ac21023b856a8a49c5053715514f5054d12d48c47d1d16123a2a22694523e564a69274f447c598811594550d4e4388a1))
(k 8 30 0x5989723a19448a421b4ae8d248ca69072a2088942204558508e651c9994b2a26a47928a6645994d12e194b09351355655506186d24619442a422c85e5555048a93d11122a4753915549c30c8f93326e46c4f44f5211114ac5587f16e4cc8d82851f5545552d12b5e53f0419ae91856aae1372762ac91a222349c8612f21ac41834ac24b8509210aa4f4208e215a4886d17141c2b417c0e29e96126e3529d95a48c31250a0e2c2488ab444bc8850ad1649c86d4744ac9b94d23e4b46a5070b29386b89fa3e8a8a289daaa0c35543f86b89a644368b320ec1826a7a36a96927087454208abaf22dea68592725c455a8238ca904fca32464f52125a164419912a26a4bc89315627c9c86b9522fc8a9552644750d)))))))))
(br 98
(br 116
(k 6 28 0x9189b883a8220c4a94d0ca146a791f49ca495b2364fc558b31128895d12744c8b9331132a241c4593723e5cc44d49146444b0a5a4ec224b704693f302888890c61fc9d8b710a9e882a720da708bf)
(br 112
(k 6 21 0x4dc9985fa420ce28ca28bf4fc4e449d4955c4fc590d23325c92b0b91b4625910995b45342ad215e41469ca3a0da3c851a6a09ba924b89923e4ac3b8692ee1e4b712d1115258508892e2e451059132124ad)
(br 137
(k 7 28 0x2dd450ad46c4a89913e2349992730a554a48ab2a6242868434ad16e2443891d156615410ce4f408525c5f89f116908c32c4214718ab2aa4f4488711321bc16690a3e30c589532925482766b89f10e50459a3654c869494d411d21d1b2ce49c469530f25249a90d0bf284589261791c62aca3927292908a4a8a19c6b93d0aaba90525a1a4838b9)
(br 136
(br 107
(k 8 23 0x1791622f24892d0ab0970b12ac554e4245890911145e51d19510e2354911b08fa3a5584b89a24456839a6e23a428572a43024b89115a07e549020448ab0d68e9492ae2c4a90ae19455d39102292468915145244186b26e1442b87f0de20446c558450a24b49b91d106204970e62b43a88710c2a45188513245810e8ea3615c4084132a2444c9420410554e49d95129a48cb112a55443815d452a4cc8c0af222c6d09fa36348282919462542b90b2a60d428c6d0d606d28c8b0de204488514109461cc9f88b24624446c459524484591a5c810e4accb8493065496f0c6518852a6254468b11222042248b1062ae9b98606326e44828c419125253f2aa2acb7)
(br 76
(k 4 11 0x28c4493f1661463488f93e13e859722a490897)
(br 88
(k 4 12 0xa2a9a60c5492330c4f91714646caf8ab)
(br 91
(k 5 18 0x20e10e8e8513224ec224ad94f2ea284a892b25a14483af21b4c28692aa53455949)
(br 92
(k 8 22 0x27c61827d230a24fc0fc6d1120e62aa919561c92a4a48431344b4b193f2cc0c48d08b186488839232847112d51427c8393f0712345d03393e3b8b08b324c4e49504510b1861163491f2a4a48618ce08b2a4b890b29aa285488e10e938438751b41d4ab14127c0ce27c3f91d41c9592609f41d5706d1948b8c294912645c8f91d2e2272918ee0c31fc49c9311647c4e51d22e4a81d46d0e250453c8e82f2a4ab9172cc2829c91f25648c15443a4e45c4fc69224a3)
(k 8 21 0x55c3692d29a41cc30c1aaa4fc4989b8972cc2fc4d0bf5ac9584f12714527e41c8113b4dca592b10713c10a499052de47c9baa608741c9f11f2c29184389323e13c5f96608913e408fe619521662be27661833966625531160c290ad48618ad58450a8a24e4b84e43f895312619122be2257913b08b16721c8591f30cb794b2ae1dc9385f2b627c27c970895ad37244186488ca0aa09e49c3111d22cab05984391248848aaa28455a360551cc4482aac199908a2b6b584d11d1a4a590b1864aca90ca18c872f2124a3))))))
(k 8 24 0xe30b706535c4085ba6e4ec4591250843a1a4f48f8a6a9249c9c85189321627cb191d0d721435ca12d64dcab8a684fc5993d26e56a8a618b592238ca889c91d2c657c8b86727a55c959372762441229190a2cc4fa361ae969520970ce07755c8f949142518519526b8e309130c499272c406325c519ae2fc598b729a4ca421a483848c8393f24e0f22f2a08838e29696d28a16d2c24f4a34744ac519265541dcb9844a9286896a360ce9d8b09810b3414859551264c8a291d2361e4b58d713e40a720b313e4992d2441412c29c838a1a144a328a4ec48a3e284b9)))))
(br 95
(br 116
(k 7 23 0x1cc528bd13e21a918a1126414a0851d2104daee2c4544571265050d27e444968e10b754c99a761c225ca593324627d390baa1a5154f0e1564087434a695b1c29d852a422cc24965222564968974644e45092d22252c9f89da42564a993a14a8a89185084f94f444cb987136399571264e4b908c9472944190d2824fc9c90512e4449992d4dc4dd17)
(br 131
(k 8 26 0x4ec59c9309943434a0d626c9ba3a51c2049bac24e53b29a040aa29dada5bc2a414252839986a996f49c13b2143f0364e460c754342849b97a0931cd5b1370ad434b918d1724f4b79471520ec585810aa2245255d2ca2f48a93921c434ae96d4d458c2e45093749c990a10a15845ca5a25a0754d49e92729a265531728985c92727e22c5087326e5bcad8430b34d54b4641e4b093a0cea28358a114958415a8e8509861fd3b08652c09661a8a0d69c8438f208330c498b32245bc438aa16e0fea993611626cb105254524e508b325a254650a48ad30c2a8bd2c22544489b0ce4e84e89b2641971cc2194208c568932e511)
(br 136
(k 7 21 0x26c14242854912ab8870a61864e829a3209d5fc939170ee42c4988908625ca995726e5684296215a11261ad612a2048a92309b2c42a48928a166568470ca2746709b2641ac2ee35a462568a80b46b49c3b91708eaaaab854d2711cb5826c6b2244fc23073284b91190c3284284a915b21c4c96e12654ce1)
(k 8 28 0x5948b0f21542cd3b30219cab822c8a8c30895849f9232e53909c90e24cab8e6116a283b86310e6048c9674741728c93926a27e8291d12ea085ca2617f0e3292465270aa2cc2986b0e24f433a9a9089b0b92ae4544b8b30d2968a503c92d1165d4aea3215c3287328a474909573845e8b588909d9329c95728a4745290a1122843484ca421421a54513955c4d8a51c22e47192d17a54809d5342193f145295630ee2a4a111660ca985312a2b49e88327222a272449862a6c59550c3434998990a129a274be98b2a660c8a955266898e12dc26e20c9991322a554b70a296e3284d8c30fe2f449933246868e11c6204b1))))
(br 107
(br 91
(br 112
(k 2 3 0x1b4218a1)
(br 80
(k 6 20 0x2ae06319465c3c96315a08cb68e62749695b0ae55ca4a7e1bc5249b1111dc52852aaa0ae2a45855918642ca09790a34649993711b554a49530b68f25741b9132754d)
(k 8 28 0x892b4730ca28c4192d1361dc27a56c9595313f28c4d9172762c44fc652f22a64c9152243c95512a0a9224248792aa2542b4570ca4e4554b111530ca98449369b858c21a7a4544689523a2b6518792ad1108d92a2aca98732c21125681525591290888a8aa684dca993326a4749c94d22a44cad1c42b4a693b5b40ab26e584188bd2242aca327620cb5847c891569c89ba9a54c5893325a548430ee26c9a8995244e82255b18644c8da1a26e17722658cb996b2664dcb69612424f45053923a2369a8519624492d22a9f89b0ee43411326428ca925a0e60c8bd564219412a62b255a9a8c83a82baa22c4279993025245e92d05a45422cab0c20ab18644c891625d496a421195350d0571dc28c6510b2424c85593613b1160ac1b88d0c21944390b2661dc558430c68c8b124414686aae274a5)))
(br 97
(k 8 33 0x10cac91d26a4148715a1524493b1225c8850a3534224b3119134a988d10626c1a49517a26e5085982042ba42544b091326e5e54d0ca2f496a8a13f2ae398790c62344396b02b22c408388ce1122989b0a151426e8593b12b15c9184f14526e194ab89510c224b30c2306a989193656840854aa6518664134a904d1cc9b94f0ce4383ca0a244ab847c8748ca997f2de4ec858278ae0433323325187921c710572842b46f11a11c4a8ab916122358449665ca221511a49d0a343419c29a4fd3928cb10438da708a5)
(br 144
(k 1 0 0x0)
(br 112
(k 2 3 0x266474b9)
(br 77
(k 5 20 0x33a32554912d62944b888a9a2c44652d0b226e3296d26a4148a888a924345089d)
(br 88
(k 4 9 0x2245451925ca289d1424cc8a90d)
(br 69
(k 6 26 0x56d1d5ccab90517168c2ad4d2a24d48b92726623e868a126e52c2969ca924ec4e4d19490ee4b48e8ab22e49c9994d0d64ed1911158c5288d0e644c2b90b)
(br 75
(k 3 4 0xbe20d3d0a112244499)
(br 66
(k 5 16 0x888ae0d4a490b0d21e4ab86510e3987712a19c3f90d)
(br 136
(k 8 36 0x7702e92a8f8712c610cb905f244599565dcb285e8de122418448d618c858690ce1fc09e8a68890b4b094613d28c5f0a31ccc1aa64fc1a55b15366c3786b1552acb926e1e44890b1065949907f2841fc4742a45048e87e448a122e1142246906757c3a9461125585f17a42c1c46f0c618435828c3f8ab1425c9950c61e49f965264488830ae408ab91a0670c083b8532d627eb0b3227ac1aee634a09a303147c1e41313d0541342d1120864556705f46456d6f1a4a2896896ab68e89f94f22e4744728c9d86b0652644889519323428c9596312a5588f8ae25a858bd26e1832825853f27653c369a32e658c2cc731122ce9189112a1225e8ab2ca2342cc6b0ae26e858508ab132a682e4b3216c983495a172b786146c87)
(k 8 33 0xaba720674e4448ab11a204568448ee4c8a50861fc2c28d83487724e57c8aa82604a894922e4740438ce2ad4147c2ac7923a2921e5710875cc5045511946c1a58925a27421c919335445649592d2542cc9f92b55c47c99932112264409610861a49f8b3266a9a7229a3a84c94a51855a76146166a09425c88d9060b315a5c87f1424882ac22a1b4ad8b327a5841794f1022b4448452369c88aa9a12c898348a608a5590e2944a90b1222343793b2e4ab8570d620ca9)))))))))))
(br 141
(k 5 15 0x571121fc4981dcb744c558e90ce254ba9451462c49c911)
(br 97
(br 112
(k 5 20 0x509462149b9492aa8893b26a464a39571362549391d24220c568b7)
(br 136
(br 92
(k 8 24 0x918be94b59c828a12d65649398321c02f12347ca321cbf85306e0d44fc8913f1ac2baee24e4f84705f55527a2243590e59cb09530a353c4b493ac624c49ca10892b458c9e885a9e91891a8aa68a593f4dc2964fcc390e474b188faa614c47d370d68a8ac91f23a4b49b96615a49c1bc51a9a1b449c711664b48eaae24e4fc9184d88f94b25619ca303d284284b324e2743c8951224381891a166ab837a6e2ae0e23393e14249ae209b9664d91f0f211c2b49d1022344a8a112222c55d3f12748c49a7608659c4d93b2d665c4ec8722a1cc5688b2465bd07)
(k 8 30 0x9f9154dc2983b13e17c369232a62cc244599370b70d42cd1917f1744f8bd13f1664289324e0a92cd570be39832ace23e3f810caa8652b46704a86a8381cc950ce35805f24c8f8372b4730ba4b4470a91452aa17c838431cc4d86b0ca24c3f8851e42545b8920672b4a3020e4890e2f47309e1fc5185493638810a4996106e13ca79272de4ac219232961cc4f85723e1043590e1fc5e841d192543884a8de28c4490229a19c19d452c41152b55511211c4f87f14619c1a94929a2cc9d15720e10e49c24c4ac8741cad08b12422c5f060d3721c710ab8e61843892d06e1743c93a20e4f883ad621620a4194d20e1b4b7043a4610e24c4e94541cb78b72b21b42f89e0e6274319792b22244ac4729a1b4112919024640bc5f28ca1))
(k 8 33 0x2c204fc87584b92824649b92747ca888114119c4cc9321a254319054e41884d1422949d92110a20c0a94dc36945284bc9550a24544593d12a2c24e85ca724343384492617240a9a2cc03f2e4a0a72184b293b12349c1729c9730e2504b28b3544a383109a2145085980d49307e5445984d0aa5643490e1669b8b694211f5349f0b927286a320959729c96126a2249f87123a4ec428b3142ab8408b094227c9c850ad6102338591c64649b90d484224459ab09e4343388ea325b95a10516e4ec1186913655415a8fa2a48c358b325a27d391422943f9221492c25b49e88121a4b4930a1013b54c932cc458a519c509720b91c47306765c116276868b924cb295a2761729690d51c2a42a5372a624c8546424c5094602e4a8aa6a494710e2449697314222c42a3228c8293e2a62ba4e49f96b12a26c8684310e9b96e38c2e52325683847d0d14a4fc3286706f41c5189d10a204ab87f06f2847196220e204bd)))
(k 8 32 0x1522843a5532da524274b122e1d28f8592564cc4c93726c40821ca13843b81d24b90726d190e926e4a83a4a90e92c4ab14d0b25144a91f10228d3d1110a141c910e12329f813a749362ad230ab22254c2ad1926642c4096603a42488712241d192dc3f9425d44e94509b2aca510709b49d150a48ce5acc387927e45444d1922426e8ca6a13324649ce914a41c4893d0449d21dc438a52ac27474a6e205050a09532b2464e913a4d45051f09b5d45188724e45448a1a2323a4838b10951d22c53b1122924e899a6e204464912da4f48a88a98743449d450f24fd39)))))))
(br 113
(k 1 0 0x0)
(br 116
(br 95
(br 112
(k 6 16 0x3289f0851220ce43a5210c264588fe20e4989292d15a2a4ae91f44428a8f89322e3d8948949421454b4930ce4b89689695b4a4839115bc09718a9489315255ca2a5a25aa4ac20552c45147f2942ae49a420e65e8b9)
(br 92
(k 7 21 0xdd20e0790ce5489d2c65b451c8d454508438910ba53c3d86911a374710735c43084f88d24c4942b07b11a4c847c7126e121544751512229284c869242868a913c2341cc9d504214499aa15222a4694126e53c9283109b1544ea0a0da32c26c9d14208e1cc9309d52c3742b0c489f06e54c9793621c312369486e88889f23443)
(br 82
(br 162
(k 7 23 0x10a588892e2154189732ae1fc196588554ec4c8791395b4434911252a42c454a9216e28894a420692dc9d1191622444e9262425e8868a913a464c391b47c0d22485892343432c32c9b2744ec7f23e13a9984a4492141fca389eae612ca981fc9325c659aa0fe8d86e95209f10c54c2c8ba21c4494705eaa6688a4a5210a3449e8bd0d28c8790b127410c9ea4230e53c99ac216227a8ab2a11f20c548dd0d624c911cd51)
(k 8 26 0x2442ca3f97f2ae46ca487311f41c978dd54404d2348728e17c658dd4845448f8e20e69b827d0d11f454b711523e484a488aaca4bc235074e41a44b1510930fe8a9232365883f83f8e24548f89309d23e3544984e94a7611523e9d88d17a22a2243589311f5cc9192f2668697f2ce21c3f891a0e4fcb184ea0a53c8b86e84b4a49b09b4944b88a9521292ca2c4a69372ea15411a868468ce3269e88fa426a8bd1ba9d85888627a4351b0b157424c9724a8c88f97111f354a48b1089464829592720ea9493725e46ca596324a0bc2253311f2f421c4da9e284a38430f625d53))
(br 157
(br 163
(k 8 28 0x4a420e1c4918fe20e418892c45457729a1629f8398aa28ab29050b12343c8298352c628aae8832de64cd58c507e3740993316d5ec9d0a496d2a21550d2665945ec652642748a9812b20aca289907e13d1cc892dc5e4604bd11532c375871290d2ca89687e0a65b8790bd2144148696d234998ce4d81a34f4cb23e5ec2f51927e2242689310a25a5094911f302d58a2952589210b78dd2ba4d9771a432a4daca2ca8288d2363e93700ce4da52c49052ee234870588c522a4fca2989163594a687124227459905039a9a4685b8672646e9364dc4392226ea58d5)
(br 141
(k 1 0 0x0)
(br 165
(k 1 0 0x0)
(br 189
(k 6 22 0x23e45441c3f18a11c106a9aee5bc9794d10e20e5349192d21a4bcd18872742f8a787113a2f47f11f16eb985bafe0aaab89f93324218c969870d208aa3e5b8ce658dd26c4a49f09d2cc1fc93)
(br 67
(k 6 20 0x6880e2d58a4b0e3f8c523e948344c544447d530c513ac983f9320fe41d1907127c9b1524dc4a44e8e635446891)
(k 8 25 0x1fc565152c627a32e8a81cd1541c570735b42754f07f09e868588891ba2b68a9495bc69c2aa320428feb1b561622928a90d1ac43413a94a0e6aca491924c15c2a92d11a4444b55323270c4185b93a20ed58dd31420a13a8a85b98a4642dc7930e13c498bd13e3987f47c2a6275072525bc27d5b2e65fc5dccb0b72b6234a983b2de5ccbf8cb242b194f1ba05c1303f1194544148921a999360c51cd3709e84ca2a0e6888dd05641441c8912617c3f841c733149788392f03993a90aae22a47c99a1a4d8515072a441c86a32c982702f4498e621a3f818a520fa6584fd5b55c6e93608d26c498f20be1fc3191f0a6d589fa6620e4f8b311c08f92125aad8e61944e4711624bc1944ea2a058a0e2dc8f9113562655b4a4252ad8562529982f92d13a2f4998b7644534145155244a5190894346745b9063749b11523e1d44298b1121fca49190d62a4cb044a7a47d731664dc67))))))
(k 7 19 0x3025884f8991365149eaa25844889b93d444444a88a884c91157458d2d2a652cb5939167514b10888aa48a321621844e8910b12644f51129a6289694527a554a68bd2723156d03e9370865888313e25c438850b12243189129a1e44e8554345fc1c55118a45d330cb17a25ca79371661e44c8630f64cc4f88729a214a9)))))
(br 91
(br 104
(k 8 28 0x29448c4343e949196246968e61fc1d894a7e14a9384f8831944b4a493f2a65548f971282838952c414529427a764e441886942484b28cb24e4488f90e11f1964b473234189434a59554a4588451535f44349f26611f565450c22b4b292711a3a82b64da7658c9f88d12e21c3f9652824b44a5274f4495110449271ccbd04492714a2549b8cb47c4589710626d0504195b1cc1a496a261291cc8896249482841a6e254c51230d225c1d50d19612e838589121149b8544b12945251110d2f422d1909f1415150504521c4913b12913c399491964943389715c0431168f9122344d8cb27a4cc4b9112ac4342251f0ba53c4b8cb0c523e8388d2444b4e1)
(br 112
(k 5 16 0x20e27c348a2916629331622ac3a8a51451fc3152515a48450897)
(br 101
(br 137
(k 7 22 0x195136524b088a9565fc93937137464535211234342468a89b24e948218de13a14a06e5894127e22abf8610ea48c829290a24d8b08d60a23794f13f12149c890890de26c359232ac2941a8868f84f0a10b12743a90512a162434969220822288a93f02e184cb8448d60864b499065654a78e62ba8c8a08a61121a45591931648c4547d234178fe25226cb595f0e60cea393f2824dc97)
(k 8 37 0x692941cc278a285293a8a96305e45c9493907d12c4a51124a46420c651522844c89529e4b4b10229162684588613a3087913d0a5252584a7a764142c5252243788689d06a284a790524a3589e828aac962284a792520a594a50c2444378451d41a4444892321b4c506713a6240dd2902e5dc6244f08a95d2724cc94a8a484b18a10e21d44e94a4b4a79222ee22c274948630ae4142c51f0d6bf8b588920c154a48bd20a9184b4b133652c8297724ad78b793317a3143590528ea7a4e0172c47f12705892d0c245462a3e05c4187508e0bc9b11253c2193f0fa1bc3f91a20a16251d272baa085348b22e4849494f11a49c5e90525a1bc6293f4dc22a3995613d2922f486afe4dcb299708e1fc97))
(br 80
(k 4 10 0x8f87920e4cc3e87f1464dc228a5)
(k 8 28 0x2524543688b1128993d2661fc2ac1b49f0de21c415270c64542f47f0ce8f8a62c457420a4849e93a4cc47d6f0891d41b52d2325e9612522444f4b1027a5218a8995929a4e490905144224ab08f9128689495b4541469492729e18a8c8712424942ba94a3e4343102f51f49c3c8912c24649993b07327a5249285d2824152903e912588ab21a1621a5150fc4b93613a1d4292514179172662549b13d20e9497305152927e18c9553c3898a266928ab44426c26c44818a2a41c4a8d20d23e8898ca1322341889d0e22822792512a4cc33ab6282558928da3584a88a845a0e0bc0d47f0468d2358838fa585130c51b421d112664f41cc8992315619c5186b47c194b112e2248689a06b034a0e969253149e93314656c4889727e9b8225130968d28a8349361f42c46d11a41426c4486d44426c448ae15a225371132f4465590892ac2250d12e41c8309b0890734351f266414a5)))))
(br 75
(br 112
(k 5 16 0x9b22217cbb94d28e4649287515a9692128a28c498dd)
(br 153
(k 5 14 0x51426e4e84da8a14a948910913548695b32c514b115628c96887)
(k 8 26 0x4bccb5149b8658d5454549070e22cc4686a843826e4996b21c3987d0e26a89108526d2911627c55cd113a0d513e838d651c13a8a9292ea2524894928a5049c82aa4213a1ad8b0a551c6882451522426d112d61268c88aa5a1674552514d4dccb0bd9410ae59ccb24a4dcb584e92654c8388920c25a649620cb9366596b2a660ca39492222543e8b31265ea4e0da1964484d83d86932c4189514d2243e8ad2ba1941cc56a4224286a2a0992521a464844a0a0c2868969524dccb58426464a821361969087b12a20aa09370ca2b48395f15b0d24dc4c86b4b4418b327410a8a92d13aa9826c9d24e414a486910a68814927e5048c9450c26486526e20d2d28e4a4690da5346e88910a24cb10b113a32c4a8a916626449942091232658851262ac3e9071122b45995b20a504689372364684945152d11a18d5107b10a4fd5908e25a2a93723622c838431265e8184b127d13)))
(br 153
(k 2 2 0x9694f)
(br 79
(br 106
(k 7 23 0x1fc12689a4e5b4928834a45493d11a1c4438851a20d60472e4339261c49192d27e24e3f8d12320d627e5094a25a4545f14646c41a3e13f41c8992d07d514549150ae244b111f11323e5895b0da4fc4388d4dc24e3883887d1349d1ba04ca2a06254a3e17249c9308d504688a12b41268988aa4e11a5c8a313a284b3)
(br 67
(k 8 29 0x4e89b1c211a38420a41ca293729a89919093a0e948e112715cb7a5a2464184c84ca36598709362e4264dd08d4f449c429712ce26c5c9451c28a89d896a261b42f83ea8a554a485188e2b69e88323624e9b8278a30da59893a4a0da0daa0972226b389d9155c449c9da32136144308910ea2cc8506d1a215c8c89d17246854d0716648cb09672364dc8c95512d146185451494949e85759454ce11ba3485d4968be2748985c9365149c84d88395d49c2e5134a441d1910524e8a81a46120c24a369c246d1f093a0e13b56c5702bab67096f24620c11628cb924e4a49b8830e627e568ab13a3851f15b24a1cc4e8e11fc5ccdd07f06b49cb32360d647c418ad2324b4688850c221a226288394209d1fca5)
(br 136
(k 7 25 0xe105ed072ce22c9193f244548d12aa464a492527a56c2388305495324e8388b2ce20c928ab1ba4d88fae613623e838b326e234c68dd1574f4455050954a42ccb9a965c89493b26e23441856d0748c8c92d6243744fd8920e1ace1070a0e49cad0b346cc5)
(br 80
(k 3 5 0x2a258848cb149c708b3)
(br 98
(k 8 27 0x11f44cb11150368ce47c9eaae27424c6b1062c259833a8223e388d115a948a6aee0ce4691b1571722ac9c91b0be274418b315a5849ea0a23ea78415131664e5370599152528985f1ba5142b9414b49182e44689d0e220c5187d59c26c49ae62829e94f25a9288a848a6e8c8338ad2e65249d9c205746d5352d17255c9d85134267c2cc6b3265dc4a5051931a4a4859c691229e859a4a1452c4a593b2e22e44e96127a65c5688d20a2cc70a2a22a2445c94b26e2b87091f21453cb3a463752715d0ea48c5691f0b15344a52d073274308a30912344a4ab26e2c25142e9712e423448a7a09b2a649c912822725c8a08691842441a49d11a1f4a08a31264a84d8da26e548948b90968d2898e223e49d7112d0914a43e9a20c255a0a2264ec96868aba2351909d0e24ec1a494a5a0694154112d464548b12645949d91f38507)
(k 6 25 0x41c4e9652ce5749f9452ae2a42393b26e899210ea16241d0d27a26c2b89111a41429483826e389252c4a29051522343fa2620a93a3e27e708b3))))))
(br 69
(k 6 27 0x5f1110fa4d832a5a2a49b9130e634453cab1c2244c521a838a11aa0a64998321c4188916229653ccb22e32419cbd)
(br 63
(k 8 32 0x9b0851a40f4bd152284315130c50d215c588610764986311114cb1851ca6af66acb18a10aa4bc315130ae4f45f2721ec418a38c5032ac9af22249c93d51cb11062cc4c82cd471522544493f58c8894f32c32c9d094a76274308950e22a44c8e141c2cc8b88623255d4b0cb1cc3151b0b320e48819c9310e2249d8912526a88d04a53b07e254269190e24945888d126524c51552f47094b2464544191b22e518968d52ac112558d521a28cd10691c26485748296f22a4d9772f614c8692d3362842186b11a1ec398911a235455a3e0b19771522548f925292628d522a18c299130931925984b5411aab5882a9e1923d90e2341ba454928731221f4d5624418234a31aa6886b25e52c5894717a32d270215073548287b0fa2844189b24a45c978691622f4a5)
(k 8 34 0x455752902e98a3846d0499273147503b1cc4a8a921a1ec0be09b0ca0ae20a3482f0ea1d946938370a644c4c8451222cc5489509508a3388d314bd826c51a2a22228c26cae8da0ea9e851a8e0d23e8951222641e42f05712c298b3059a9a4f41f52924c26c8d3141e5232425c820aa09725145bd1122a2b44a85319248c3d88d0aa2844892125a464431151240c512a9491949c25515142244908a9086448b18794341eca512729e093a5210ca0ade2e4ab98358c9f9532762322a54711a284d500aca488544c9191123e339560d22c64d9c224e4b4a293b1521542185c9262646a91312a1264489114a284708e60c99560ad130ab26c2392723e1122b45091f354218e11ac23e6285330656c219470ea2943d8830d638486891142354599a2838708709112464142224da764349689114a1349b9210861cc298d10e12ac41839a268382523249b41c418d1126494899470d6938631423549d))))))))
(br 130
(k 1 0 0x0)
(br 106
(k 1 0 0x0)
(br 134
(k 1 0 0x0)
(br 141
(k 1 0 0x0)
(br 145
(k 1 0 0x0)
(br 138
(k 1 0 0x0)
(br 158
(k 1 0 0x0)
(br 112
(br 136
(br 98
(br 110
(k 6 22 0x13206d26a6d4c2b326a52d2b6594aa92f0813022544da522ca498b79556344886907312e4bca8aea0d23084bd510ca53c3496526abc8959172ca2054b05c8da2544c89721421589)
(br 131
(k 8 28 0x1814949496333a53c9d832492a9a08110aa69726c4605a516e25c508bf544689910648b9142214a7a9ac2989151296bc8269324bc2ac61535484099494c28c9544ad1991292b45ca8a27e5144c92123452cad9212523444a93a2a22ae92aaa0951220da56a8a4bd1916728a33caf9572e252cba96523e6744e89aaaa344ad92126e4bc47d8d14d46446a722c24945452f12e22cb18d126e5146651914526e275392aa8e8459452c2544aa94d2524ad6f)
(br 103
(k 8 24 0x5685585ba8a2742b51d1394dca48b9252126b58a5a164185690b2924a4408972141f8ad93e0ac9789d83491d24c530ab27627c7f08593224c4ec4b95a0fc464610692dc4b4630564bda30ad23a3985f8931454743e86114228a4b84b93a24a4a49c97b23a4d4ad16eb98535812ee47471068d650952144899b4a4b59572f20d28e8c91751c44b49912542c624b903b8ce20c9f58c0a627c8705690e398338ee15a318210770cc9d9631562926b856a3a09935c3f06725c25c7126e232524b713515b4b4451453268588e92d2de5152f1394ad33)
(br 75
(k 8 19 0x13956c5249a9850da535451244849915b216614488ad2a6978a4a7e23a5dd7914d4cc13240873046254bc92126e1b4c183914953456a4a04089d16e28c56932484689356645441c93b614aa8c889d0da484928d11c46e4834b42b68e92525ac4860c2dc5192f56d2d051a5a4e49798112a9b850b5a0e22b668b320e24e89c8752aa5442489d0ee1562dd83332254a585d204a483884906d3457d03ea5a2846b89528a4885697d0e292a521024b431840b7230c4741952d2149f824c850ae344ab0ba28c3986895a25a2044b46d12a1744985515a28c3994215a204ad85d2920f49906d23519)
(k 8 28 0x30d8109689e0e2a683d071235991361264885348719419c2b48c84a4168c32ee2744f1729696712d45daf12f22c64c7328a13e15a36e9f94f28c584928e215abf8530a319c8bb3229a19d4b13326e5fc9289513a26e464bba9a32ea894b13724c8f833b269a84f84f82b21c4e4672fe0ce2982e52d5dc5354b25e45d2b05c90a2ad8315b216ab8da0ce13e518ee12b27c252204d709f4ac8f98624c5589d2960da32843ab62447f0870ce4bcbf033a6628c5f91718624c4085d2642e49b91909f19c389792feb782486109e22c3892508a5b91d)))))
(br 103
(br 110
(k 6 18 0x3483d92e3065749887126a6246888b4e41ec792b215c26e3da662ba4e44513742c4ccb91391064c84b90b17556cb295111658d77)
(br 142
(k 7 24 0x3448c85f292495450834dc21868b062745bcc19731c420c850ad13758c6313b14c45818c9728420cd723e06727c4e883142214218532ae60cb91772b623e5bcad9391074ecb915666c2753702f8f625c9d887284930b94bc12a24c5693b25a2457308612124c8525e18c41d830e25f85cc548c65b8498791722dc5583c92a4944b43ca6e165514a594d2c2545810b90e65f84dc750c226ead89c93a2b69897934533)
(br 146
(k 8 22 0x1f45699d26a2649309328413ea28ca42c2b8568af98f086326bb96b1ec2b44f07b55c5cd17216096408abac639822d29094ac62c64095a4188c83a9024d4b2b0617e978b188ba8a5449592f4b4252b192b35c0329524a43e92eb1856926534858c925e0e64fa6e07526a2a49f0bba9a5e41ccad15f55c4f92d10e10e9b92613e60c9b8a626e1fc6b87311641833841a0eb182fd5115c4d52f16342cb903492e4ac4c89313e13e5c88b23e0d2c992f2ac1fc14c872c62c64b8cc94517225a21cad0ad2642fc850ee398298ad12ed38198cc8e66b8535292dc5fc5ba6e0ad514a684a8ae3362dd292162ee1c4b0a5e0859525f92b1920ee56afa04f2dd3718c087174cd87d13e4dcb90732b421cbf07e498b292f12e2544989f0b29aed992b2ad33)
(k 8 30 0x99868c732b41f5490c61294cca105096e418d708bac655cc189f1294cc970870418572f2b192e2d64f9494dc4a41ccad26e60c4393324c2b4549392922d6949832fc594594ab9a235c5483312657cab00f6439752f68f8855dcb584fa0e554a595d242302958afb16126ab8a8b0635c9b9171514ec5745709320cb193115f4a4559721722b4a8a5e12656c274458a10ee35cc18f62b619c9f0d125c5bd2b12b17c31895906252b185fa5e14d2b64c4872c64ec6b9510ee25c97a662425344e8d112e17cb2899ab64bcab133276464da93926a4ac9796e28a4fc4cd290a64ec489512ae252418ab13a2645bd5516b0632dcab8531066b90b17227c4ec930836dc979394dd2d))))
(br 133
(k 7 24 0x6ba5a5148e9332a61dc4589303ca6652c3a91f30a4b495899a6218c61c6ba524bc4c4c32fc10e618832ae1ec8c8610ee22c4985c8fe368a313714b59c9888530e1d49f04997e4c55b1372624b4d108ea62648136508d729e4649710a1343894d18626624cbf1a2254bd03892e27c4a5374fc57496959157344a689893e24c4c9ba0ad4c44891f25e4fcc38dd1365dc5e95709b25c9d)
(br 110
(k 5 16 0x9993a949372c25549294d2b26044289925a5445e8a3)
(br 150
(k 5 16 0x1a217a5852933a17cc294d09727e618b70ea4649895124a35c64cbf)
(br 91
(k 5 17 0x1023441da3a4a49293715a26c4b96303fa5241ca88812324945f89530c518ab1ae2525e883)
(br 107
(k 1 0 0x0)
(br 94
(k 5 10 0x508974a45591f08c9290f245c7b2fc25c950ce20e68871)
(br 143
(k 8 35 0xfe2fc04f132498432fc3889d0499552b64943e8a12325688d33a15a328911022a43c86109214c24c990ea1c41c47f1cc11ca998b0e25dc3991613a41a0e0c341ca78270911423f85691612240841c45a9a2b5290711d43086b13a4cc4189f1ec29e3d88393a2662186d0c6214d11311a21cc4e8ce4dc24c838ee17c05ca0e2785c8ce1dc3889527c998d10439a23f87532410e24cab8f623a24a21ca589e1fd070671cc1ed3709309341d311392742747509d1dc1fc6d0bf3449b09f133344ab)
(k 8 26 0x41cbf1929f8568da28cab820e64c2f9331224f8491061e43f81e50709b3245c90a1dc1fc3994b26622c41d6730e4381b49f28c2e8838ad0daaf9174a53511a4744c83b92926e17e838a322e30c7b13f03f0a130d2925c53c5743993126e1849f22e4cc4fc9886925c4c5490d14742629a99d32227eba9212aa544a6aca0a799531626c508774a441c872ae545792ca6749b9492629c868ade25241c4399127255c4891d22e60c419b533a4dcb096f2a2555450d110ead89927410e4992f1464dc6484996524a624c692f13e20c518710da26668a5247475))))))))))
(br 110
(k 1 0 0x0)
(br 142
(br 131
(br 103
(k 8 27 0xab0ae9561ac4390a2fc3d91f0850ee2199326e03f51c9793724252cb788d10e4e43f95d19d0ca0faba90a4ec1fc5c8d125212aba87911a4ec344948bf28a4944d5490692e43f93eb982763388d54c9b8b10861fc4388b1dc19c21575332254218552de174589571b52ac3fb2617e1a43d88b1722acb791f11a388e610a4dd830429723441d9490ea21c8f8910f64183981a46713e3b94b2740bf214a28550fe3981708308c1784188e1ac219570f617e988398ee2749093758c0ca4a88310a4dc254ab0620aa21891068aa6ab8948432742ca39ac660cad0ad0f22fc54c7b28455454c568ce0f24396f0be0c2c08bb8874dc4ecab1510ad19c5c8438f20f25f86494933e1e4628b9156218aa93a3980e621d452765246526e4849c9514a419c2e53b1fc2da55c850b91fc488791421ec8b24c1fc5085491658cb7)
(br 98
(k 8 21 0xb08b99275e4b68953120f29b83c8712a2514b994d484145544a3aae5bcc79372e422d2f0b90ce1a264a760ee0f249ae20515444a9651265083f8339728f86b8a129660c4dd5330e3565f8d598126e146b28372142a2ada762a21456ad8133227cc392609b24d1f033851b022a65fb4225c1aa4a0bf1e4cc83c8b9544c34e44ec3062453b12f59421573116ae9ab0936642843488a2e625c3996f10a4bc2793908a284a30852da244950a31869382855d13b5956307126e6884589329e2e4a89274842449da8a0a12e642af62e64ec2b54547d290a6a725e4aa92915a57447cbcb0e12ab284687630e51c93a4a116ad824d996ac24cc314558d19)
(k 8 24 0x1a22624ec1f4792925093917519426cad0ce0e6b69550949ae27c548c30792fc4d81b44aa522de29230d471ccad8949460e66884e90613e9b8a49191f4a11572acb10a10a2a2894851aa217e9c89d0ce2b44295715b574a28531a4284519722766482b430e6186d12a6cca301890e4ec9b09b1cc5249d8fe2fc45a521dc1f4972ae10e2b4a129649828413aaea622a48c87d24a214688b11532fc22c8708728d2916e5e82847313a10c5c89b1922b45e854ca4845a524e43c89b24e5f89d0be17e3f8a98ce17ec18ba86764c26cbd24c24c2a25696f10a2a49393b1cc2e49b2e25242f9ab0e26183889d1792965f9621264e45895604324c8303e8e65bc218831dc1a2a98c32dd1f0a49262c44d9552722b49a94b3021a42c4bd2ae4c521)))
(br 91
(k 8 25 0xb59731a24dca99252ae0674a5132c62145f9330d114226c4193526e2751f12930c1861ae30cb113e2544184e8fe5089ca5a0d22843089507222cad13b464464850bf1424c45697b26a8f84e4b13441569c93755c284428ad10e28ca91b42748fa8e0f6bb8c516315b2fc25a29a495630ce3184a54d4cca99931135dc2844e52d2ee1f4a888122e19c8306346413c4b46528a3582b9466645148b3142049d00a942524c3058aa24ccb6957102464a3a6214626cab05f9624e4928d217e5492e2920d11254645686520d291295cc0ae5093b25a99827a6e0ae4cd3909526e194531332a60ca949520ca4dc3b0ab95d09e4586115a1945493723e076488972ac4ec989971292b496899a6e47ca483bac64e8428771621e46b8c507612e15a3b93a1564a91f07b28435c7f08524225c53549194194bf09112e8c89495215692a26678979b13124b4a29712425441c83d9ae524348492ae47cbd)
(br 86
(br 103
(k 8 21 0x1ec4dd2f27c1894d24a10c4884faa255c3b85592a1ae1dc9291728e55c9d92f2fc2262a95129645c1d8730731ec9308d13e4bc51c4a8652143d92115223e488a987724c24c89a5228e9d91708535c2e427c732524385d4930c6ab89082261590e484852a64ecab8630ee5f8ce2764b42ad5758c10e9494204f1241952904f0e43069c8d22261cc4309321c1a4b90530c44e4a12744ec1dc3452d26610d2f0c61ec49896a9a0ce4389b896a5e2549a94d0e427260c9d26a15c8c84e8ca5084e4ab21422635d39262164c4820a9a5e4aa94554424c509510629281a4652a42156304993a194b18ab55c97)
(k 7 19 0x5724a6481b4730aa5f97f24c158bf91609318628e47d3125a69c3a8bf27c670b2a524ec9687528c5349890e1160f623e33873172a689b19217ead8b294617e3ba161261cc4307b3442625194d136252618bf24a136429ae11f1ec98aae2ae3446193528e978c50910a15344287b1ae26a9284d93a55c26e6288526a5849289d4e43489314d216332328a6a4229a339571214bc9a8952fc4a53110b2a497))
(br 107
(k 7 24 0x19e629562843689b4944082f0cf15c2047f08d5bc54467a66085102664c3879314610cf1d494828cab0975343c8cf332254b10ab4c4142324969294c49d09b08b25d0b15119e4dc9d99925a4a44e87227232830c3e86918310a5894655cbb9132a61ac44ccf2163d8bd)
(k 8 27 0x4e428426e9c98a554b689caae18a39ab612e618751921425e94512a26c5150b06292e5244a8c90f65cd7716121c408b90a290a14633c2a86723e19ec98754a456d370bf20417e1252914651432937534514409375dc0e2b095603098158d5d2ea2c4b99490ca6649c8cf46410a629360c525cc30f22523143e819cbf2543693710220c5589b2321dc508d20e60732fc8fa5219ec9839aee1e43a8610732c48c8710678652154d01e97e19c2c8610e21e4571062049b84298626c7b0b999e1163b9921624dcbd022ccf10612a3391921422cab1363246186118a1e44f9729283a92d0d21625e895172325310629422f4648ab12a2e40438ce678b115230c194971464dd2510615712e20451a4a6286d29e24a4f87925a4284f936172989260ee1b49d)))))
(br 144
(br 146
(k 8 31 0x10a10a6289b9530cf11f18733cb197754cc188f9532c628d3703999ea89312b41d5bd11f6742ae568a917447c7d0c55cd350c51fc214b9ab652433ca88a915696862854a6a47cbf0a488554c8d02a4cf594ac97329260cadaba1365e83153712f54c8f9621812ca4e4ad12e2dcb98c917a2fc5885f8fa1526bafa2b226e5e4a88ab0c0a3e678c514a28caea6a5c864c9318626c5f8a304caca62a2e17d2a29a96326256447cc08b92a25eca59312c62045eb3249c9592d29256d4d0752a231456cac9191364ac618c1b6e54d2d23e5e4ae94d2e62f545052d4523e19c0a6bb98754c9392f2fc61c9f0c51cc2fccf0a9aae49c9787d0e24b81cc9728d0b)
(br 94
(k 2 3 0x34458919)
(br 150
(k 7 22 0x19e1554a43154f2de5dcab9592320d1ab68c8711462e44ea764aca8931292a68a913b2c433d170ab1a4276b785b4d756ca28adb1606915aa9a5215b4a48c9460b93159715b54415a4d43a8c32922645289d1362c5534dc18a2b45488125c35cab13612e68858a521165f8a5186d184fd292ca2b6cc9191221ec52957152b9a5e25230a9d92629a10a949192624dc68a3e07310e26cb192b2da35cad18612e518a51a24c50b)
(br 164
(k 3 4 0x1324fcb189d)
(br 154
(k 8 28 0x1570308cf24cab939594ad1ae20e4d89ba5e1fc3e859410e64a6e2daaa85f0f217406d4a4851c5071794bc20eaaa7226e58c9c99e62849a2619e2ba9ca762fa5886793b0935b4388b14645e449a6204389717e65c4d95f29654d292aa274bb8b125e2645b8d70e2465732aea6820e949770f6264aa93124e4dc932ae5c80434a45f9268392f2624ec4c8972ae3485f89f2322da1ec679770cf55c33da3087464bc97f2b4689271514c452827e5f95729e1dc4d8c90761c43f854ccf9451861e5293144eada136bf93113f2ac64d8307309cada2743024e56d1525c4af85d18a17cc313e1f4c19265442a53115333c558498c54645cc7f2e41815b4731925445c93924e53cc1af633e2b48309d345070cf0c51fca295118618a4e96e4dd1f)
(k 7 28 0x468eead95713630d3b296594cd86725e25eaa85b8cf4acb994f08c99e56d1f05219b2649489a04d2b44c97e2522889ca6e2e45b44eca317c30c5ba2e13b33c2449722e4dc5c92610a17d3f047c4f9721ac244ad11f26ce083c8ee949b916d15acc8b2b1215a689551295e45cd5d33a4644c88d2ae4dd07))))))
(br 146
(k 8 27 0x2e619e4cd5331e172c08812b60196048395510a1260f61a4839652846198313f56cac9530ad44caaaba136604b28795b4266a98ee9482b4cf27e5b4aa8ab192978a991a27ea683022dc389632b29494d19e062a522e8a52b2594811874ac22ead92b62d5d11a264ce84290713258cb90ca4d4a9a920ab17e1ecb0aba18a3991736233c188652c419e978c314660c5c9334b45b4968c52ca58460424d9919e5944d55312d2ac4b56d13cb985955d45c58841d8124e58cd59852665344697731e2c4a98ab2e6c186551c2acb689a97254d3908719f18621c4dae62e6428c92c6252a499d11a10e96a8a10a12e5183c9625e84a48508125224cbf0932a6ad85f95b0ce4bc9993e17e5dc6baea30c18a2b497172518a3a7217e6dc3f99931612c2fc9b1ae194648518e630d8509909954c9592f2962844592933d0b)
(br 94
(k 4 10 0x10e499271021ccb795b26625a9791f)
(br 88
(k 6 19 0x12914616e066328992764ac618912e2a683b27225e28cab216968adac61564bc4b4979390c554caf8bf186a685bb166f454dad0a3674b0aea1564689a92916eae907)
(br 150
(k 8 26 0x10b15356c4e412e54cc505733d9327e252e389916b16e4f89d88527e068c395b2de1933152913b2fc2aca30fe214450c5104468c32561ec25656a16a68858ea34e64c518752561fc388a532e5dc5ba6a2ca8b85c83a8c32b4b298b18154c5ba8e1325945bc2dd5327e5ec9d8a9ab60b74a57315358456c415344a47b28e12e3a96d0cf2e4858629862e6388629469786284ba169984395318b2a69a85ba5230c99a3e1262a65b93513251c20c970be5bd45)
(k 8 28 0x15d02caa60ce568b993b2ea5bca58a324e838b7a720a31e52b5345c8665070ad29ab290e172178a69925245341729cada1dcbb8a9aca2ca23e3d96b29e54c6197727e35d450a698a35c5c90a4c44b8c38b28cf18a9c95351c2b52914d28ea589494615a594a3981172ae85f8cf1462e421c67864a7660ca594712e22c488a12725684a8b93143884995d3065e4a593914b4ed4d028e9fa52a995d29628cbb9391862e949021cad1cc1ccbf0a693f3164e4c1aea5ac430f26acbd8679162dc2fca68fe3151f41d3504fca394d41cd5a521d4558aeaca52433d1f1f44acae93558c33d171472ba2ad2f09c89d89312e2dc4595a214519632ee9a897aba4a533036a7660c8d0958b2a52a6a1620e13f116569490fa58d3521653555)))))))))
(k 1 0 0x0)))))))))))))
(br 112
(k 1 0 0x0)
(br 110
(k 1 0 0x0)
(br 94
(k 8 33 0x127085a624144d8c32b2525112265148684446587122635c2da4e1268d9621522228d89a0ea32c5495914a44c6b92e0be9984c5112dc26226cab89328a8594924e1a4998c314a44c4090d1cc414af0618af1ae8c893b2a21a9c82ad0744c828a528a0d4850418e24444a94676835c0e2938d70ea2242686326c1fcc30920fe5588cab2204a284650746c5291310a1cc829da2bc3d8a316415e26e20e58c31e25c9993958d0d052a168d89fa6a98849d0d2c40b29c8b123e48cb095913946caf091125191194ac4bc58a262742bd111430814e44ea0a2a4ed1864eca29324a49093d24a1f4688d5)
(br 152
(br 104
(k 1 0 0x0)
(br 100
(k 1 0 0x0)
(br 84
(k 1 0 0x0)
(br 148
(k 1 0 0x0)
(br 146
(k 1 0 0x0)
(br 86
(k 1 0 0x0)
(br 98
(k 1 0 0x0)
(br 118
(br 92
(br 131
(k 7 21 0x2a627e55c2550525e504a300f2649b8711aa17e22ca1a8e2ac54c6aa9613f22c9119e3023b84581dd4b2a642c618438ea12a3789312b2648b9462ac22d1d1532fc9b99615710e5193e1aa25a5fa2629614b33d2b05730c624388951364885152b32c19ca31aa25a3a8829322aca88a5a6a22297a4e19e64cdf8752a24d4b396528a26e8b8992be42cbf9532962a295896a324e51b)
(k 8 33 0xbf8c093f151474b487950c5284caaa2cc4889f1ae30cb594142c1412bd0b08597e998911122accb03f19614c9b13928e2bc9b8911ae5ad4b0a5ad6cb8538a3a969789f8754ac2569f88595e4cc7311755c45c6723e2d632c97a4e0890c352d0b2721c46582dace11c3389594e2169795715735c1aac1a4e47c42d171532aca086ab76518ab86aa1647c52ccb2564e51b032c752be564b488b2aa30cc186f07521c5f8a7256859671394b4b294113f2369789f0ce0a3156659ae25e9391f464b088896111609f927444ab96907f4e4a094532e584a3166464379ae256498cf095abe8b9370a347c8593315e2fc4e4990b227e9a84ad6326635c9b838a9626a6752715e2564c895a2217e29295a721162564452713258435ca306b91a578518964a8a532c09951cb19432164cccb24e6241a8792564fd6d41417e8692d25e46d13))
(br 130
(k 5 22 0xe267830ca1907256889330e65b8351461566596d03a1b420d9926a5245f9210b213240945)
(br 64
(k 6 20 0x45c232578d70af4450b0996042952b10e15eb288ca5a55c9386ba5e13255c969852568d87319e28e2c5071222226191f)
(br 141
(k 7 29 0x3191723a5894107525e50cb18a314a474ce9410c66148ba1628241c8910d1566b99621c41c9789f23a5046b9175942dc65a2216309125c888888ee2663991d12a658872aa27c5792657c444a70cb2222666b87523a554bcaae09942d2d10725e354539172ae5accb91d1ae22452966162435131554ac6791f)
(k 8 26 0x8912a8381cc85a0e22c438bf09b3541fc9513a2cc9909107349c790651aa1ccaf1074745285785792a618838559322bcb7085936518a390b25e2a2ce89313e86863d6b13e5949596126e47c97a42122ab8aa842d6b51cb0a6617e898b79ae10b0d532c9b9655c452d1125e21630c4f888a5e24c9595527e4649b8bf2caaf91f10744c26e859571373553310d49c0c619326ccb22c4a92b16e27c8986597e5548f91127e274990bf21a8b82724749b2ae27c959073542d8931221648c8951324b82891726e18c465272262dcb293f23e444d711906311755cb091311627c61a1a22e44cb710d22430ca311715c2dd1123e5786593722e4ac8991f2224fc4595658810e88933264cf)))))
(k 1 0 0x0)))))))))
(br 118
(br 116
(k 8 29 0xcb47c8c9ae28c28a0a294aa92b1052e49c92322e4bc8689192f2564fc57a9610d35c970911fc2348c9452aa4b4b2a6612232d271192a2a984186b99658857a3641c5649691b11b14d4650d24e52c56426d2d2442c4898e2302b88a5a7254425e9394941c244b9123514d506ba9647c35d231262348992b27e49d211230659724ac589691124143788312e52ca989d13627d272ae126908a32be11a2bcab0d72dc4ac4ea5a46c83a2215e4fc514b09214ccbf)
(br 140
(br 107
(k 7 23 0x123042a9a234389aa2b45048589b96226e8f93346c51c858691aa4585796525c42cb70a3ada2e4a305bd3542c90ab224664c5b9515841962ce8d88b0ea86a5e24630685b024ac4ac9189141447c4ad391232b414d0b086a9a48c388cf2565951b25e2148109c88521ca907109f2e52d033a729f864c4dd232de554b293f256a691b2664bc96a4e12f35513)
(k 8 27 0x21c5442e52f2924d4999712c24845692b5643397923e1225b82665cab2828a726e26e2c85face33c0d546caa94d29229ca38a598648c9c9372662924096d3022bcb910a2dc4ca1a16343458d2f2c44bc4bca341c4b828ed599628e5654d0d58b132cc78c32a69785649926ebc85ca7e2cac085895e1728282bcbf266b3821aa69968f8839592a25549795215132c2c50746c51c296a395b2ce6e454a9a4bcc093327e594a0859cad41c959aa020d4715a19d4d2b652d0d27e4cca08693022e45495125655452c8695b2665649195159d4911b26e564a98d528e29a95a5a938166839272fc4fca39792566a822cc32b442d3316e13351ca8961156554969271222fcaf14146c25e4998d28e4accf0b741513))
(br 136
(br 76
(k 5 19 0x12212d4145189f2e4449590e621435a4e2c459d0b1272bc1ac9b1665848f91b)
(br 88
(k 3 5 0x408af92a354938c3)
(br 107
(k 7 33 0xa489f93715627ca695d2c22444a9793469199114956447d410ca1dc14627d4928ac29570de544b92aa26e2ae5ca362aa09b42c954b49082551b4742bd1725e25c604a0a4e04394630cac95b2d64bcb79570ce66cc395f0de27cb926e33c428cb13625caa8ab1aa2dca891b4ac48ca9)
(k 8 33 0x8391601195a47c358b3524c311d1fc4a8619361a4c886a8e22ac14e1aa0632fc4a86f0d529c57a7e858ab25e8e82bc2bc3f97e85a8a12f50d5913e4ac59c670e616311ca31360c328aa19492cea584ad432b282855d0b1ac25e6a8a330a58c8b9052aa598a4a3e5c8aa92e23a8d8a48838d530c8d8ab2b22f20a894920a618752c62546a8ab0a34b50750c919552e42fd4b11d1cc4289b0b91ac5791f49c35415cc32dc42c27e41c95873296214510866543f8831366189720a2245991f2442e45989c8910578a31265c9a3091224c68b712e8e97129a859050a4a165bd5909130c2b43299d322254aaa9626c5151f0959432e52732c14647c3f8cc95e2a4b91125c44185c92225c8d95523ab082824b4a58952e24dd791169397327e20eb08a4a3a24eaa8830e62cc5192312e46ccf))))
(br 130
(k 6 34 0x28a0b91ae32c418a722e1dc4d8b31491c4a32f2204a287915e256c093709a1451aea497911722c4d85f95e11c2c8b32b42e50b2e2214a0a721865b8b3a0e07f2e4911432644853312e54493913)
(br 56
(k 6 26 0x32c42d492866a4c292b02faac8a895a6b981266869a9102146a492b27e5c8859815e45f865a3a1814349116e116428a0a0e20e96847d2158449c9910d44c4a8a9)
(br 144
(k 7 24 0x47d275b42c8a52c2214858a30b75244dcd50a4a964c91309925e28d23034a16548435590824ac9796d122584599452722dc6510b4744bc2c54927e4ac9b9432262b4d710d33c29249c499390e625c5912242cc292b0822b426824e4bd0d23e4ac5b9624dc4b88b1944382964e89125660cb126e1cc5188730c5991d2f2264b49960bf4346b959156204678cb13e244434590ba1226a84124e474c897915a2a541)
(br 88
(k 1 0 0x0)
(br 92
(br 176
(k 6 17 0x2466a83ba5e52ca18cb26e5b44cd5928a26695899a3a1aa5182ca0e2a251483853ab228c1888715e2048992d46c488d7)
(br 76
(k 4 11 0x2964dca395f16617e8691f20e44caa92d)
(br 81
(k 6 20 0xd50d70aca3e46d412ee4fc8b8aaaa22a2b685550b23ea188693623ea486190b29add8c0a564b44b50712d475390ad49c50523)
(k 8 29 0x544d504d9960aaaa2b9a1a286c086511219c2bcbf23e19146d0725620e4753f1814cd3906aa1a4aca299d28641c2964dd395b54d11b2860894e51f25a48c32d3327e156838650d767435d5523a42cc2a8209f94b4e42698930a55424aa25141895923e5349593321aa4842c4fd8112a2ad392aa33c619020af045a5e99983156a08a193329a2046b9972a6574b29572ce8d8535390d4a1a60d4115651d5510d2fc4355115145c91853539145505370cb61446d6d0734744dc565414fc46d2b1592c635ca29910c245c95a9219d0aa902a895326a26e8693f112286c088694d4cc604a1869246474a396527e4dc8d8cb2f2a0a721334e44e55130645c8e8312b2a492b42c46c4fd1d41cad11f2aa46c3092b0d5244c086b08e48d130a185fd415343551b183244ad0ea48c8e8ab25e4b527))))
(k 7 23 0x8991d15e21467830d1d2ce55c30ca0a261865b8972362361cc8f99e2c24d95a28c15e5689714e2ac4d8b69375343a8832362942b4a323a48c6789125a4bd2706196e28c610a6a4e2dc5045b8751561dc4b8852a249d130af2fc4cc9a92f2365c45593e26467897aaa0ee9c8a34342dc50c8f95a1266186114b26c5183195e0fc5587529a294a49612824344c9961860c228248996144679551aa2a545)))))))))
(br 113
(br 143
(br 91
(k 8 25 0x1220fe9392510a2342888313e1591ccc51360d526c671392aa1555043e96146c528910c55fc19d2744c49c20ca512a2d84cc9fa9a8e889839a3a2444d8a54141f449c318912f2534ad0c225e674812bc0fe628ad2ac1f48e99e064d2b0e607aa595e44c2f257a661135349f07f63d1d14a494a185e4af48c13e57abe09f23a4d49793944c919533065eca194b2a29b857857aa2ab83492f29a1cca18a516c1361e49508115a33c9112b3549995f08e89b2964ac4dc81534af12b55c244730ab44c26d2511d2952701fd270ee489bd32a224928cb20a1ac9a8a50911ec4f93925e5551b34449c8c95208947414b0fc254ab47417d050e64dc6a93910a23a5295f3448d85124a504908a928c4fc4d96131a5fcb892b0b628c4acc3264414e9)
(br 103
(k 8 40 0x27e04118d2e48e87d0f224452c951522ac19c8d0ab2e24cc3f226256419352b44c8318a62cc5f95f49caa89f26e5ac14b2ba614c89612fa5244897b25a5958d2a212a0752b4a59a21a4af0af2beb88b317e2a52746c1275348d96b2424d4ad24ab688ea5e4e42869393316627c8e8f615e0ae3453732c2362a5370d149c419392869d88e916161286524ad28c2e493a320a8a9650c8c92d11620c9094123a9392f196495591250898da468ee2a22e49792523659c24e49a261464181cd3727c49c8b0b915c2647727262801c8ce504ad2965b49b95f2324ac2ac951664744884693a20d270ae1b4659724bc9c89f0ee59c5199202bc938ce484a192d2a25c92b2fe1e49f8c52b44581512e46749cb995f17e3141f97f13e15d1b09126446d370851dcb880ce498750fa568532ba4d4bd8b32ee57c9992b15650ca986b1166895527228d57)
(br 95
(k 8 30 0xa895a2744c9212e224c618c50fe22c19c8d82bc2bc631bc618379261e4548b318a0de9095a2a64ed77099126298618fe1772b48314b0fca1a4e159137634234950920fcb918a1e4a1875152494419712362ae618ae1720ce9584d32e1e42bd0d232254910488b326e224d5286314418732b224c3547f1164947707f13b354a502451b2425049284894a1225683f2869388d8ae2e29b92f1ec256468a524a50c8c8a912a24c3d89911630ccb04eca0ace5c85ca961ec458c324255d550338314370af19c9a9a9336a09510f22744c8aba42568a5067244127634ad2a246c6295211c46c7717b1fd130235132765c8c30ae59c528899aa4ac9f0af0af1fc4dd1b4e42042b55118a5c43b9390fe8e8e9)
(br 87
(br 97
(k 4 11 0x570814948993710a2943b919122938cb)
(br 116
(k 3 4 0x8c90535441557)
(br 76
(k 6 26 0x2fe908910621ac3695a13e3c83caa209149c899255b42b4b310a2043f826a1a1668c8469711dc29a9391b25e9581029395aab859a72294659aa2244a955)
(k 8 29 0x635572b40f22e418c8114a1d455a4e544b592f0b9102544c892136e9d9350fe2da8c8488810b69515243e9352e648c3a95f4ec4bc2995f26a274488c61fc05f2342b49b2323387f2be214b95fc2e4598791dc1350d08109393b2a23395f08d1dcb912d2763c84088e24e9a893a1a9581d5372566582e41044091a1444d92f13e568908ea2a6969592e62ac9187713757c3087f4945049b8939212a226a9194120aac9710f24355703395a0ea938470ee899aa1564a89d877166205390ad2244655515147424c634bf88b0851dc9b2aa28c5284e5132aa3f92b1354744dc5704aca0a36584631722544487711626c8e846c1a4632964996123a1e411c5c8fa1724584992a0de19c9113657cad04995a4741e89528c46c3554b2823f88d94129455a4e1271710e47d0ea4342e95514d4b4aea322766045287727244d250d523a65818309c6310a9397726e0dc04e5688e28c2b8cb25e27caa93955cd1))))
(k 8 26 0x14d13a4cc2e5571712b26283553f59c7484ec672a42cc4f0d52aa4b4a31571551dc618ad10a3a47d0f2146264748d21864585046730e4943d92110a0dcb68690461861dc498ab10a5b5770c322cc90d52441cc5f0629722b4399392764d4cd8950d21bc19ccdace20caf92308b3242f96112223661a2607744cd114b1661e49692118622c648d126c0d54ec898999921ec77136528978a58ee8e86892f2a24e49a8790fa2e44cc9b29618a9d85c9464945289103d8ce5491905caaa5c49908995114a0dc9aa366a80dd130ee254a59192864946a93b30d37)))))
(br 147
(br 87
(br 142
(k 5 19 0x1370a694b0b3a922dc318954dc91a36236bf8bc8fe292ce86b1366888525e4846195b)
(br 116
(k 4 8 0x4882ca964ac99921061464928a5)
(br 91
(k 7 22 0x3e8868c64883f0a214c3584892e122558244950ee428a50e628c58c9b163494d124600ec6b1364bcd12963e88690a2741ac810972541e55911a484484288850f21a4ab92f0a6254899492445044d2b41ac46c7d05e42c9b87314659c9792533c2c24e98626452c89)
(br 145
(k 5 24 0x292274810ea1f44288912a2644b93b1224a49a84a5135044d85c84a9a24a51b2a2484b895a30c3f919)
(br 86
(k 8 29 0x1794dc0934dc470692144e8518f222c4ec9117942c94a362542746b0b3494d111b0590bca1668a6e17c1a52512a408b6ac202053724c3794b26a584a495933a2551b504448b38b326459ca0840a4a4683451b2a657c5186b2664ec3a98113258446c25458c692fe674c39811324a4adaf25853714149406755d792343443452533a59cad987296c59722363542cd6d24a5f846cb330c252a489d9494b4928952c2868494d526c42c21ac0a4a978a0a4218b5049b92f2c656c2c66883548d4dcabace1a2b686b1570d661ca892b1863445fa922fe9284992e43513)
(k 8 24 0xd53444890d2ba25c1f94104897e174bc89591910a1dcbc935252689252c2126448950d5264a0a3613221a4acd542c2366a91309a2245f8b94bc0429262443a8812525051b344ad84894e2244d848a162265f8950814941f85f8ab4bc7d00fe40925534a98d526a294d12762548c89924251821418c2ca5628c86a364bca096733c3448c835446d4d3443447521a31ea59810933025c851ac22544486a9321a24893b4ac3452f17e484a096611b4acc3))))))
(br 103
(k 8 27 0x958a6a263148c90d0fe22c8e89327650c2b5570b326e2160ce11c3992615c6288d214214a90912742451921a12a89850c5f1a20c63e93b07d1ccc5823a562cc50d61226314868572be568568214d12443e92e32e4dc5c90d55c25c8b05995a5f8688851492ae5b4b793714157cbb90b25e0ce9d83d91611a899724348c94e1721ac4dc33966292a1864a325b44584089129c5f8488fa102b08972e2b28498ad12e122599328d828229cad2562fc64864a8622c4e84e8c226419cab11b2ccb912b07d604c50c96440e6569a24842b53b2e29280972444a98b2c24946290d46cd1091524b716d12d4dca3)
(br 157
(k 7 26 0x648de2fc9f87f25e0568c93545b2b62744a86f434358a18bf21a92848c7f2cc3248307f14a7489193727e0fe6892515a4283f93231426416cad30c0fe6a8bf186314971572ac192749361d226c9295b26e5044090d1a22e4618ad13c2366a8e61d2434a19371521dc3e97105625c3a9210fe2343c94607f46c5f93f25e8e92b)
(br 91
(k 7 20 0xa6937292624b28b89aa10ab0856a4a1aa9783eafe29644c9baae0d5244a50968689aa3e90d156524ab8994ac4ac3793724a2548989b2c620c3e8ee1a24fd4303fa1a618349612ae1f43b9432de5c45252325e628484c510d2441f8ad2fc25650d2d10a30c5f92f2528e8e9)
(k 8 24 0x3f80fc3fa361565c89335446c8303a9925347b09d1aa518524468912e224c2ea3607f35490891102a689712d43420c852c23781028d8d112e214592b617c8684f2c255c9295a1a28e82c851a1a4d85346aace584a09252ae58c2157944c156648a313656c2e489a161728c97f23a9785bd772c24b5430a88d54b411d432c244c5c93324a484429d208124a9f8ab2fa1dcb487f23257c2b5571f407759ca084dc46926bc8b30fa1663aa3643446d6109b86f24c8c87f0e62985851b55c3385690b2564352d11321a55d77049a1655c4b8730fc24c8587720c28289a5e122a185c8932561844b47d21a55c1f51310b484a1890ae29283fa3a5f88e8959322365692f31450c6891335222c558d499266c57ce92de10aab8af8afa1a96874ae24bc3e8bf0344ab50cb8a3a07f2be1bc5f9292c2538852e23b8c518626523)))))
(br 151
(br 81
(k 6 30 0x12a1aa17c4e8cf26a5651b2c24f8892b632cab8a711b0d55652b21a2169c88315a1729288691a1a28e82548e92d2b62644095924a434af2dc5482dd1d314a188591924a2e48e94a4844d8c9)
(br 87
(br 91
(k 6 23 0x3590d156494308772f2898cb03586586b1124747d46c55c4295f48c19d3914a11c258ab93e1224d84e54116f4dd8109122626cab95a49448d0d3441a2c08cf11a224aaa320de9681cc9f8cf44d0b11315aac899)
(br 116
(k 4 9 0x8c94e232a89572c24d4554afa8a1aa89925)
(br 106
(k 7 22 0x12b09f1221fc6893544c9694b13b5dc44c631365c444c4f9592c22cc4d971172b685caa213e2b889a1625644d230b6a269c8af96d2fe4ad450aba262ae91a4a1692da4d5132a22469594b0ae2cc96847276568af88ca26232ce92b30e4a49092d07d52ca29572b611a59848aa228a91939113232534a895b25a2cc9d94b26c2f289a1649537)
(k 8 28 0x46d3700f48d29cbf0e627c3582b0811dc1dc1348d26442c3914d2a64d4ce97d2b627ca589d2ba0d4a092d23a1f47f0ae08d2265f8ce282544af92d2b64ac1aace11a42c23a56a5656d6d11d13e1fcb698b2b655c3092111c55c29d130ce4dd250958fe13246a4613227c858a725a1f4ac9634644d8504ab1552564c88e92b06a46492875234474ad15115c2ad2132c2564291d0ce1321e8572325984d8aba362249f95f2c64648585356712b2729b91916762cc38a0a1a63c4350b2ae89856a4a4b413729a8d89f24a1b43e92b4644e95d2da2b48e9572729d814e19d1b214ab8ab23a49427d131fcd1))))
(k 8 28 0x1451134ec15744c9d8a925a1aa44caaa322dcbf05fa268688515126e5844a9392e21a442a8a2cc748c546c1fcd11920c9024454aaa2d96113b44cb917e15c218d113b099464598ce0ee3f8649374ac86a366049690b16e6782a4678464bf1fc4186a96e8d85c9a22ac9099618a1a29b92b1922dc969232868e8264564cf137474a2971282344528c596e19e8c8e946c8692528616e91a9605ba26658932762e45289e19e46ca091921a52c2dca59964b4a192314a9985cd1324632c8585726e4b46886910a1cc15d126ab9392da898b199e4646491d18a1572fc8131e2144752d1375dc7490d1a28d93314a4589b)))
(br 155
(br 81
(k 5 26 0x4742e95e5ccb292d1260d12dc6928220485a36494658ad14e4642bd3b11a264548d5136484648b9)
(br 100
(k 6 20 0x659331264ec328ab10629c3b85f2fe2e412e11c6885f1228994316615c5381b9161228ea3611d46c532e2116ab853a4a13c9590b)
(br 103
(k 8 27 0x14d10a24c4f87b14e5c8b7057a66314419872c65844f8633442e49d095204344790545550ee2749a9722542352b17e27c598912da2a20ea6894133a27caa85d5143451d08e95e5b81e93528a4b83da3209323a4ecd11521a43c8b30ae5843b8b91492dc959573142eeaa9195c51b0234239724ac3a97146c4189112e2dc5493211b1ccaf95328a1ac2f9612aa1a44c96529655c968b32562bd3928614128659456972928555132564e46294b24a25d0b13518a234315631524cc8c865aa22149292110220c8b)
(br 91
(k 8 26 0x11c488d524608d9a255c4189b14aa29250af6747d0d50e615e55c958bca360e6134b293e15e26c4fb5e29c184950cb13c4e8fa674224ad0af524aaa262360d546cab8a910a2747d24a4e4328ad0f620c1f44b2be1cc528b60fa2b46596f1123584489b04f91314a309530614747d07d59454d4913a2345699d24a5543592e2de1a24ba8608d90a4fc3e83e9962ae908afafe898398be52c2d8772de628bf09d03487729a63cc50fa1aa659772ca2051b0c512e2a4409652c21dd1307d2bc3152109909727c7309f474489860c55150b11d0fa5552d)
(k 8 22 0x2e426433844cb90ee458890771cc4b46b14550c308578f22cc8d0af30c1061cc4f8b0ada8d87d246484c514d1024649f84ca26254968cb15a2bc398399124b85682e45695ebc865aaa59c5989718a494b893928631822658c4092b4fc9d97227c4c8972a42825794542c2e4858af152528a185ca368e84682998d2ce236b68d52b6256858b6aae5c8950cb46442d430af232bb8c695225c5993924415e5685c9322cc4b89d9aa294ab9432724aca293f1165848e9252ee4854b)))))
(k 8 32 0x2ee314bf1262ac5185f95e0932fc314c314a50c9989f10a1a44089119248c9691d15e4b8226474949724d44888b2562151b0909352a2474b90ce1eca492b2fc4b92d0428af2e48e92d292998a297948c9c82e4cf50c2fccb0af2244a8a329c08989755ccb2fc8e95b29250c1f8930c31224acb08b946c2645c88e1a4558a515e1725389f266214518c91fc25ce913607d12e62c489552fca18c50bf264918851464b51902b5132324b4ab8a32aa4b8af2862e4539a217258c4d86722617e4b5790b946cae9412d64e46489098a30c6895742c2c291891a8626cb188da162c289889992272a08a31d234499ace27630c4988b2160833549714e244648d1053a165c9330ad474348851463a44d8ae0535132c66888d13a29c8e89129650c3445788311a658991522fcac889a16679570be4cc969231862366a89b14a3a4b7)))))
(br 104
(k 1 0 0x0)
(br 133
(k 1 0 0x0)
(br 142
(k 1 0 0x0)
(br 97
(k 1 0 0x0)
(br 160
(k 1 0 0x0)
(br 64
(k 1 0 0x0)
(br 116
(br 137
(br 147
(br 144
(k 6 19 0x85324658a19472be1a46a9291ae524af0fe17235d2314d0c92bd3f15541c4f86596e2d28f85b51f4d432412ea6996214624ad4644655d)
(br 88
(k 6 21 0x5791614d4b4a393f1193255f1126a88d0fa2746291b0e620c4b44e96e2a62bea6a3e16c25a35c1c4a723ec383fa522baa689316e6585ba461ae29c97)
(k 8 30 0x2520af0ae8c24ac4d93aa88a926a0ec2bc5113f2dc498a708e659af10657c4644c88913e2a4d50715544b432d5148c47c968cb14e6285385399625e6b882a3e2342c8969294d435ca91aa248449351963285144e8da24c288a520e26a9691f3240c64b4468c52ae614c496d0fa574548a52ee105510e21fc9793f15127d1b0c90da55cc098504eac2ae9232e42344a449996264951892a6654a28a535e5dc5c98f28e4fc2e55f1ad5a43295929a2be918d552429cc488d25627c83832aba1f4448ad0d621c5c8d70af0f61bc1987f1126144f90757c1925989f16c1bc4d89528e1cc5993f2521fc6b89f0d530a6849a8952a2578c399282819ca71ae4188f95f2dc4b85c8d51ae918af8948aea6a414c287d17241c4f8a93541a52311255c4a8b32f220c4b8b75842dc62a3230e15e21c5ba5a25e9189194e3244991f32c91)))
(br 131
(k 4 12 0x544a99211569f864a92214b092915d3545c893)
(br 98
(k 5 15 0x338ad46ca29471162249186516e3242dc539622e494963)
(br 144
(k 5 16 0xaa8d52a62e44595f2d224c5391919223e4344e98913e54c6a87f0c95345b96327e554af15726422d29)
(br 107
(k 8 20 0x9712b26a6595525212e57cb792525a4a48696323ea88a713e0d25b86596213a1125b98913e5544ac8f9624bc18d5f09d29c22429c8d3242244141c5512742747f0a21562dcb10b7515692bc196488730d62945589691a12d584a70ca224958c9152106589aa14e554244c90c21ccb915725e1949588913e5148286aa8e4fc4e8948c9554588969521fc15248ada8d861c9790d25c9491f13e13e6a8b724a6545ca4612e3542bc15e6492e1fc5b8d551d19)
(k 8 33 0x2b43548908221c8c98129c5889b12a2cc3e96104e96e6585b0e658c4b49c9290da524a193b26a494ae86f2c213a3125cca487b06f324214b13549494e2ce3292b0a70e28c89706721a0ec329291564481844894e568538fa254354b31190379225445891929c339961122b46a90e0d52a62ad6f1572450508719259c21ccb4fc29c2ce3389d15a1564b992aa817d074b0b0e4fd2f12f1921f49293f2ac9a865859b0e4d48f93f544d785f52f5cc47c912be21c82a8e0a7166494c90fa254388b146c4b4b72bc23eab92323220cbb8ad14e46c9f0378671355ccaa8632fe0c224438a3e25ea396316611caf13e21c9f8cb1521ac3a89da0a48cb9))))))
(br 131
(br 95
(k 6 23 0x1051fc2588d2a65291122e9f81fc5292f20a234968490ea1cc850914a427d1127615c8f84b92127425cb112b434d714e24cbb8b9)
(br 107
(br 92
(k 5 14 0x46927296829212be60cb78612b651c648b30ca8ea49ca3)
(k 8 28 0x6105f2dca29460c42747f14522c1a42da96a7e0d2b79450b758c3d92f2ae9483484f9192769488928a1ac8f9571562cc9114b2329085b96223e096ad650cb749ca58892e61621a53b0ce55c0d25baca1ec4392f1562cc3f08d12f1a49713b25a4a49a95725647ca88912ee5143783125e0fc4b4974344648504d13f32a5a49d81fc9734e5bd2711a0bc258e20472145307152c5247b0ae0b349c6706b4bc0d61661ac7125c4d8de09b24e3f9bf08621c3b03692ead825a10c3d9295b4970972cc4689d10e1bc8309724e2147303489b1c49089122c22c5f1510914b45889fa7622c9493e0a49663f92d12227425c83097514568ab9122324385249f9669d8968e614925c8b1491062f8b61512922b4909612ae4aca185b49c26c8310e8f83a84b90a2ae4491f13a559aa2ce4b4d797b26a4f4b59172564ecad80e68296e9f91f04555cb49732be12a5996115625d11))
(br 147
(k 8 29 0x12d2cc1fc0921fc6f1aa5385726c524470b189d574a507913a0fd4b0d519420a28a8894e52c428472e411157c4f8a52aa25aa594e276a29290ca15c2e52f27ec48ae8bd8fe438af83394ecf8ad0294d557c3795507f26c438d62de0dec984fa9613e3f96324c06729ca693b09a13c9787d18d0ccd515a2e42b8932962cc3292934e4fc3786e12215a4fcc52de172af86b2fe2244a88509526c438afa3e2925286aa3210eaa9162f61fc94906094865244c508b2e43151f14a18a8c94902769492a4649796f29248a5a2b4aa8891061f4648b620a14921cc926a4a447d2d0894fc5294b0fe2c44f94609b2965541486507e6286b2fe1f4568331161d45889314a5244488297217c238a335e324418e616b14a55c43891152224d50c91341fc932962541c45b05728c54c731294444585393a2923e84ea8a1663289f25c27c8f81cc910fa1b49d16226c26c6509b28cb7)
(k 5 14 0x5c8c50a32be5a447cb19870fe0fe4f93646414e315352cea5827cd529430e6296213e39a7627e5b897))))
(br 130
(br 107
(br 136
(k 6 13 0x1161565793b26a11a1fcb29772c65651b25a1729385599628a49c5792d27650c4696e35a1fc9191b25a9489d8b92365752b)
(br 72
(k 8 21 0x13a22c598c914a29c4d80f90a58c18c3fa3625c08b1123d97746c4e89514e5783dabe09d2c65f91a0452dc234bf55c4a44ea4e1294b48f89d27c0e62991906a6044d8d223613a579561711514f51f08f94e1c52717e2b44682fd1f2c652c4592d11b1d54911f07f5244196311625c9b0a7276b38938af5840b62fc7f2d26844594b12ea185fab64e450d2909b24e17e4ba4611a2752b3542344e8ab15a18c2b44387530251c9c92913e48ca710a254b9)
(k 8 26 0x2dc15e3c832c891144687b0d20ec2485193513e5589592e2c227d271848d9710970ea2343c8ad0544a71361f4b886b1b4b4949272534de8a8a8a4f4bc8a21462bd1913a087184890b24acd50a18d5544b193926a2e221c4f88b1461cc4293926a5749da3225447d5b13f524558b6a3608fa7e52cd523256c51ae616e9582086922449c5b94a388558af1166443f93b24e27a49c9f95d1515ccc896728e4640e25ed7747c4aa364a40a228d512364f45452732a574ac81b57315a308b6a326a84a5511aac08a8aca2740c92b0712942099213a13e2244eaa223625c5792d2726a85251b4a49e89aa56136a29612fc18cb9)))
(br 147
(k 8 25 0x4e86d14aa8a7a614a292932c324229290cb1b49b05f2b44a8654890fe46c5698512a8c95e3141844e9061065c82543f9966143a8a910631456a220ac93a51cc58891369e87926a5141c43986f0af13a6aa3e4a4b08c5106b885c8d613a52c1c408a3895e0de438548c25a49489e95a50cb08893541194a4570a8ae26a8412ba254c90268cb15a4e88d1524d4c2a220f64a4c5046a3e1c461c8713e3149492d2c28d84e94a0a9444b929c32c2541053d07f4644f8a51325143c8c923624caf18a5845c96615e2a659864818c530fe224949aa28657c8b14348c5489491f46450cb329c14e8f85b1122cc6b0af2b42bc27cbf88f89d2bcd506f4a48c8b326c1726285720c3985389e9aa4b92223e2c24e8951221bc568659721725849b0cb0fa514248a30be2e44d8931224380c4911961c4548a31666a86592e1ac418751873152b0514af10e4a4cb14a244b7)
(k 8 30 0x7521c4d89a95e1574ec7f07150c26c4ecaf11b2be5389526a3142e4bc9692de5ec9f8538fe12446c5387f13f2bca197e0c92bc9d0bb94e5184eb022ac4ec54d3330265813a5f9672bd590b93151109aab25256d1351774ec5187f095235a10af4651f16b11b0af1fd3f2322549a94318a52d47149322528cb8a508897e1fc5194515e9f93e05393650c3f96b2de4649697b2368f88d11614e628a5296b08444b685297e578cb2562a57105382ba8d88b29cb38732865c4ab93514366c594a39532ee50d5913561c17e44a7e4b4af08d1ac3248313b32c2a4ab0992864d45582b25a22c6597b2d24da3e13b47c9f18a52d5113318a5c4a19352724b4a396158c2bc970b09962fcb7)))
(br 136
(br 107
(k 8 25 0x9f831a3e5c8711521fc9d857c8d11293893ac226c4389f0874ac4b8cb0a2a925f44493d46c14e5ca520752e53304aabe29c4888d19646cb109fa662348d97e27e4f4a683fa3e252518519721615352704f97226ca195a2344fcc6a3691835835a662869389e9460a21483a95a22c579552ba1a44696e08f9612b625c9a91b194918ad0e65ccb3a8a2345f95f2c645cabad209399629cb98bf0daa19772b24949ea5a24628c4589a9921bc2e51b15e0d64f8a2ad20ea968648972c4ab)
(br 79
(k 5 15 0xa194e4948f93525a1ccad93d08d2765f92b14652cb18af)
(br 150
(k 5 25 0x286cb9251524d4c29552a61d4c586b12611ccb16e1965389598a93893abe2fc25d1b1564f4b995b)
(k 8 28 0x11f236061caf1525fa2e22c8d8531562541d5452a64d4628690a70ae21c458a327e1a4b98c547cb90bf2c446847c8dabe21c3f9230af15c348930a72c4a185f98a22ca59571469d826c5893528a1fcb484d93a3144198715f55ca70ae2ac8b8cb16608b24a579510ce16c2f97d2ce21cbd92350c4ed732564fcaa94b324314b72c603fa965b91b1462b48f813aa5977584c294d09494b29c3285b2b40b64e8a30de24c448ad23695853abe14b4ac8d86f2be15a8f8952e44ad252bc57c5c90616e3582b4c913a2364686492259864823e5388d25664853abe1d4498b127429cb916e15e3996125221c359362a61bc5395f23647c2b4c931413a4fc8b8b315a3245ca8691a4e1172de286224cb2c22dc1175549d4ac5153326a2b29491b19552446c910fa252274399450fa1bc5b8b1106a5865a4625646c5b8fe13aafa4e4f497))))
(br 107
(br 143
(k 7 26 0x448325734649a84d8b12325249a99f1aa998999734b45a57b15a51c28c2768c92f15a614bc92b266684928952fa4e4469490915a4c946c2d22b25dd5f15a5249a93d3244f97b2361365ccd528aab856caf266b0851c969aa30eab9451165a55117228e55cb704891a5243c925172144bf0978d51465cc9b0e22dc29c9992f465210ad1572b657c6b0d528d23)
(br 139
(k 7 19 0x4ac4b5a127a5a4979350d52be0b158caf17255495871112a88a88a492d2c56d0318c90de5792f26c51c5654b2dc25e9c94927ac08578a895f52cad92314b4ac4ac85292bb89e857aa245826d492d21625b9354cc524b996d1362be5bcad98f16249497ac65ec27aa4a36292aa8b1b022fe918a4a6615e5bcb75c448cac8b6a965fc9782b4af2fc5257708322cb9846a36b082c5591361369788d0635dccb)
(br 151
(k 7 20 0x25c5889b0975c4324c88319622245f9550acaba5e5710a752c645352bc92857c2fd69296578cb25a4ed3316d2be26a969555842c29a8b109126c730659622beb0b1232a9482bd5f2462152109aa5a4e429c52c9732c4b55f1592962945fac24849daf61922444d4751628d8574af2964cc3a96313e26c1f52d17f20c458aab0228e4b441864a76604910b12bab98588589aa428388c948425c1c48b0b16fc3593b32d19)
(k 8 26 0xa89aa48c5b4a4887214b49550f22544e8b712e26c2d96313d4b42a29d93326a2321e49108548c4d97e2aa9096114959cad85193332a574aa9192d2534c897127a5849093926a5141aa519392322dcac93511a4b4a8a765bd5f1334ac48d7317f2a248ccb0162b6a364cc388734645c8ad12a13b61cb717328c464d508d1845b49709511a4e8969190f64d89593b12e2aca599128a9a84e5332de2e49a96312d3555f1491354b426d3b54454435494a769084ec658d54ccc394b31656ca72bc3245dc64a662ee4d4b6a9651457c9ca7616d2c4d8aaa192274469772c6514bd96d1844ccb68b92fc2c2644b693b4d49593d28a5dcaa8b146c244a48850d227cbd9732fa184ac94527a29a9c961252c084ac6aabe2dd2109d9794ac9097f29a4a4af8bf5441331fc26cbf2366a8b725225a4f895172534484a88b90b6214a312d32457c998bf2c44d4cb48d57))))
(k 8 30 0x15f2aa4655d31223424cad27251cb494e2729089da9657935037a768d85b0e658450c909692462b2a596116162cb386b15a51c458afae21d45c8992365cc9aa8a14526a56c968bf2bc8d95f55c136b39472b627659cb90e24b42bca195b4cc358950a520c554908d512655c50cc926a2ce8c9232964b452d5b29c29d611163381464d4a6a762c4b08d529c0a888d4ec9a8714644e94e17e5c9690e62acb08a346c2b89d826c5151909d2fcb0abe66cc394d29c2fd470b62ac5445851924261c4703251b4645712a2de5142451b2e432435464a325695e0911346a8c90e22763788315622c518b921c1625ed3b5f45148d95155c0af51557232b984cd1932c1622b53317e5452325a8f8aa8579624b8a592d11f2fc4b8711464f8534af8ad4ccb709ea5e32d17))))))
(k 1 0 0x0))))))))))))))))⟩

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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1.H3 := by
  intro c p hlo hhi hc hr hb hs h3 h16
  have h1 : 110 ≤ p := hlo
  have h2 : p ≤ 110 := hhi
  have hp : p = 109 + 1 := by omega
  subst hp
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact one_case (by decide) closedAll.1 (fact_or (redAt hr) (redAt (p := 96) (hq (97, 0) (by decide)))) (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt hb) (blueAt (p := 117) (hq (118, 1) (by decide)))) (blueAt (p := 115) (hq (116, 1) (by decide)))) (blueAt (p := 111) (hq (112, 1) (by decide)))) (blueAt (p := 129) (hq (130, 1) (by decide)))) (blueAt (p := 105) (hq (106, 1) (by decide)))) (blueAt (p := 99) (hq (100, 1) (by decide)))) (blueAt (p := 93) (hq (94, 1) (by decide)))) (blueAt (p := 114) (hq (115, 1) (by decide)))) (blueAt (p := 108) (hq (109, 1) (by decide)))) (blueAt (p := 102) (hq (103, 1) (by decide)))) (blueAt (p := 135) (hq (136, 1) (by decide)))) hs h3 h16
  · exact one_case (by decide) closedAll.2 (redAt hr) (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt hb) (blueAt (p := 117) (hq (118, 1) (by decide)))) (blueAt (p := 115) (hq (116, 1) (by decide)))) (blueAt (p := 111) (hq (112, 1) (by decide)))) (blueAt (p := 129) (hq (130, 1) (by decide)))) (blueAt (p := 105) (hq (106, 1) (by decide)))) (blueAt (p := 99) (hq (100, 1) (by decide)))) (blueAt (p := 93) (hq (94, 1) (by decide)))) (blueAt (p := 114) (hq (115, 1) (by decide)))) (blueAt (p := 108) (hq (109, 1) (by decide)))) (blueAt (p := 102) (hq (103, 1) (by decide)))) (blueAt (p := 96) (hq (97, 1) (by decide)))) hs h3 h16

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1.H3 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H3.result
