import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R2.H4.R1.H4.R1.H3.R1.H2.R1.H2.R1.H2`: the innermost unequal reflection pair
is p = 109, the pairs inside p are folded, and the colouring extends one of 6 partial colouring(s).

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
The reflection step (`foldM`) reverses every lane.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2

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
    ClosedState 109 238 ((Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 108) (Nat.shiftLeft 1 114)) (Nat.shiftLeft 1 75)) (Nat.shiftLeft 1 219)), (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 129) (Nat.shiftLeft 1 118)) (Nat.shiftLeft 1 112)) (Nat.shiftLeft 1 147)) (Nat.shiftLeft 1 84)) (Nat.shiftLeft 1 156)) (Nat.shiftLeft 1 165)) (Nat.shiftLeft 1 174)) (Nat.shiftLeft 1 183)) (Nat.shiftLeft 1 192)) (Nat.shiftLeft 1 201)) (Nat.shiftLeft 1 115)) (Nat.shiftLeft 1 144))) ∧
    ClosedState 109 238 ((Nat.lor (Nat.lor (Nat.shiftLeft 1 108) (Nat.shiftLeft 1 114)) (Nat.shiftLeft 1 75)), (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 129) (Nat.shiftLeft 1 118)) (Nat.shiftLeft 1 112)) (Nat.shiftLeft 1 147)) (Nat.shiftLeft 1 84)) (Nat.shiftLeft 1 156)) (Nat.shiftLeft 1 165)) (Nat.shiftLeft 1 174)) (Nat.shiftLeft 1 183)) (Nat.shiftLeft 1 192)) (Nat.shiftLeft 1 201)) (Nat.shiftLeft 1 219))) ∧
    ClosedState 109 238 ((Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 108) (Nat.shiftLeft 1 114)) (Nat.shiftLeft 1 174)) (Nat.shiftLeft 1 57)), (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 129) (Nat.shiftLeft 1 118)) (Nat.shiftLeft 1 112)) (Nat.shiftLeft 1 147)) (Nat.shiftLeft 1 84)) (Nat.shiftLeft 1 156)) (Nat.shiftLeft 1 165)) (Nat.shiftLeft 1 75))) ∧
    ClosedState 109 238 ((Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 108) (Nat.shiftLeft 1 114)) (Nat.shiftLeft 1 174)) (Nat.shiftLeft 1 66)) (Nat.shiftLeft 1 135)), (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 129) (Nat.shiftLeft 1 118)) (Nat.shiftLeft 1 112)) (Nat.shiftLeft 1 147)) (Nat.shiftLeft 1 84)) (Nat.shiftLeft 1 156)) (Nat.shiftLeft 1 165)) (Nat.shiftLeft 1 75)) (Nat.shiftLeft 1 57))) ∧
    ClosedState 109 238 ((Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 108) (Nat.shiftLeft 1 114)) (Nat.shiftLeft 1 174)) (Nat.shiftLeft 1 66)) (Nat.shiftLeft 1 153)), (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 129) (Nat.shiftLeft 1 118)) (Nat.shiftLeft 1 112)) (Nat.shiftLeft 1 147)) (Nat.shiftLeft 1 84)) (Nat.shiftLeft 1 156)) (Nat.shiftLeft 1 165)) (Nat.shiftLeft 1 75)) (Nat.shiftLeft 1 57)) (Nat.shiftLeft 1 135))) ∧
    ClosedState 109 238 ((Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 108) (Nat.shiftLeft 1 114)) (Nat.shiftLeft 1 174)) (Nat.shiftLeft 1 66)) (Nat.shiftLeft 1 159)), (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 129) (Nat.shiftLeft 1 118)) (Nat.shiftLeft 1 112)) (Nat.shiftLeft 1 147)) (Nat.shiftLeft 1 84)) (Nat.shiftLeft 1 156)) (Nat.shiftLeft 1 165)) (Nat.shiftLeft 1 75)) (Nat.shiftLeft 1 57)) (Nat.shiftLeft 1 135)) (Nat.shiftLeft 1 153))) :=
⟨(br 135
(br 150
(br 189
(br 113
(k 1 0 0x0)
(br 21
(br 87
(k 8 33 0x30c30c898d5132234cb16b2fc529052562565b88999e2e48e861a4624655892a161372f4678ab35c4ec6191311e47c3492f13e56c3b90b0b34aca18bf0c635c42c9311354c2fd6b0e91ec2dc6b11326c26d2308111e26cab14f14f50c30d0b2565ac498619134ec344598d61ae3a47b0cf16e4d8948b948c23c658d72ac32c748dd19e48c5fa2e2d86591313e51c9d8cf2a61a250c888b730c30c89a462ac8585e8ab2a66b9160c88386ba1644c5cd192862cc44ce91434342644ec899964345b8d50f6618898e90f62f46e91728223c85a5222648cbf12320a464a09434ac2513b28647c438dd14359c7490717e504929170d62e44789f2a618cad8c50cb2cc5b859a5624a858d710b24c35d6b05b9863d8928b348c23c659562264aca790516650c9b0f44ecdb)
(br 12
(k 8 30 0x50c83861a763a46e8d714332c8c88f0cf4ac5acbf12323a3a5130dd24a4650b1592622e4478a720e53c499130c31ae42c89a7647c9188ca56196a189daa614eb589597e1aead8748d711e3d844c5f31448c899361864f86b885926318a18d61862e43589b256598859372763a4ab10c186a79b60d114a658572a621a4c4c30e944c30d550b948c30cd50c31023188991e4a422661ad61ae2dc748f61d230c6b8b324c434ab13136c1ae92905232474949411ba858da11111e53c8e9ae504ac8b122e2dc9e9052624ac4091f1ba41c918ab22621648d2511f226948839aa1aa2ace90cb1562cc899434344c4db12325644c949112fc8b)
(br 222
(br 90
(k 7 16 0x5593b1961dc4d83b0d619e48c74a262d64950b0bf45c49482a5618632c32d2b0dd42c8c9130b350c748558b92c244c86a4a2184ecc325618698953226474919290d52e430c7b1232ac196889411623750b1b415c4088f1564ac6e8b91194a48985595a226838839aa3a42526191318a2ac4da1a458db)
(k 8 23 0x1323447492522e5aca08659864a48886b8f654c44c7492b24c30c6ba761d25589d91126a41cad92b226494a18b31d225650d190b929a21c599372a60bc4788e18632cc5083a765b8861ae464929592763750b12529e6d8958cb14a27661861aa6166918d515636c30c6e8c6226438618bd2222acd711915a3548b8b71565c89b91942c36c618ab2c22e48698a4583e8d1166354a989f24629455855a825ac8585c8bf45c35d250b914a1bca99232dc2cc8b94129e4ec870ab1ec19e6592b2464d85285e98a3448c92921a44cc30b32626d87a222494a7931286222919052761ae8e8d52521968f8dd0cb41c495130d51567485591343430cdb1e42e46191919615ca786a8b950c9d894a1a2629b88f0d54ac435530c32944948e8e944c54cab13136c494445372324a4a08dd42c6d))
(k 8 24 0x4c4c31962ac898e913b1d28e88297211330c5598a1861aa65a4a0fa30c9d94f1ae2b4710e9222474919361ae26c378a7132474a79170d6504b58870cb30c35c7b0bf2564984c8d54ec3a4ab09454c60c979964ad0b0c32162dca99312764749189195623e94892a261ba3d88990b23c44d071073542cce90c32263146b8ab4344c4a18cb2562e49491f2463446e9130b341c464ad107354748a19131562cd0d2d48b0c336c30c408989d22cc30cb917e4148c85ba1a3543588f2561374ec6b8b923a56c0cc8f226658a995629e6d89b86ba4a4649488f1ba858da2262e4958d70d126c378a728245cb587b1561069d85991315645c930b92324dc6ea1636c534bb87b2a648c869312322dc6d9131aa6187a18642c6b8cf11323c6592910b46432d431292b432cd513123a354e91252fc26e6b9431374c48c8d520e4a474a2225644d0d14f36c79))))
(br 216
(br 87
(k 8 23 0x14f32c35d3b1364746289f17e18c498b32562aca98c32462a64a4918e944c35c92a162764ac858c311d1d2898d109b48c32c749562a647d4111921a4c46e92f1d28b92213150c958ab2a642c8e89d9863443a48ea261aa2ad231191a2374a509f2e4b514f25647433d1316635c55859a464ec2646598625635c30d133143146ba1625648c9d90721a374748d71a218682892a1623ea087493b1ba48d1724430c8997e2d895865a863a46e8bf0c348c48c7499e1666b89291d1d289835d251534650b1844ecdb)
(br 72
(k 6 19 0x13b15644454d0d0c350cad8dd23e48c6a8b925616650d252523a44ed1d0e92868c89d92520a474ac8dd42c4a47494321a49513)
(br 207
(br 48
(k 6 15 0x23a4ac659371112324dd0b14a196a186786ba164dc870d52fc4948ea26226a7888a761ae44d0d11111133c978b71aa5349198617a30cdb)
(k 8 27 0x13742ca791323a23a9188596e256ac889a6221644ccf11d4ec7489d91343430cdb1250dd42c8891929e47432d13262186678889262324d88ea761667485991343430cdb0c479092a164ac918bf0cb1666194f10b1432dc83a761963a46192544c30c919361862c4444bf03b2dc4f8618c621c4193518a35c85865a3256c958868b92565986a8d62464d8859231d2504ab0c41569592f22642cbc94733c53c989b62164ac918c3252374899190c32266788c9562267489791343430cdb1e42ac658c31d28b84dc959ae1968e89b14a50ca786e9074ec4ed311231d2475131b65a8860b3474ac8d726253c2f92b14e5044d92522e16e528d50e92ac4389195342c44d0d27605332c8988696e354a089930c32c4acb312530c499531ba18686888936246948a1a324c448d131133a42ac4650b1d24ec8ba3a188478cb36c5b))
(k 8 21 0x172829111564748b8989862944392929e4ec2b42cce924a89854d1924a8589792323a50c9d93112b584948dd20e24a89852907354748f22d64aca19134344ec619b61286190b2764c4499532523744c51929e44c4c4e90ab2d626ca78c323245d1d08899642c9592923223a4789193624a898619aa282464ab0b33a47907928644d0d0c336c3116a16e26e859231aa50c8c88e9562325c91725653c9d8a720a2fc4dc4d8b9156354528d72166589d9134344644454313244ca094d1aa2dcc313b36c61))))
(k 8 27 0x45c4dd0b0cb30c42c35cc34ec276618ad2ac7486193b4741ae9293117e3448f8b320e3a52312b23a47c839aa26a50c8591e0d54ac6e9261d230d531232769488b9052565cc94a1a29e26e6193136c1d28e90d24a41d131250329ae1ec91949172618b70b94c43451914e23c9491f126374899070ab19e748989132465f892a5616e41d05107354166a19134344c435cbca6e41c8f92b12b24c948b09d22629288c8b32b649450d73256a789d9732868686491d1728999629e2766193136c0d))))
(br 57
(br 113
(k 1 0 0x0)
(br 180
(k 8 33 0x474e90cb4ac4dcc312b4648685c90b49435cd10d750c30d4f1232569888ea762761f4989b62f2494a792944c4ac5991318653824a9ba16504d19831a2584b58d52525dca391d1ba41c16c85a4623a8f93129e0cb4751311945c1ae8591354c10e5b9d220e9d83c8659866d8929192ee51c8b93d1a241c8f883a461114651d26253c6e892a2619e6148b8d10e27493b083a9e6d84a2a61ba4650b1561928991711326232ce92762626d86224a42c8ca561ae11e838a523a36d0512922e4bca1a1ad885b4bb92935c8b8ad17e4f46891f29e14332d190ab48c988c91ba24a899071073544c4b70d119644ce90a1a169593b0cb12341d0512f226868a093136c2b)
(br 198
(br 21
(k 8 17 0x4ec9191f11e24c6e9071171a2494cb11d3a48c8838e924a8985b8b324629489a5615a464929171aa2dc529952b24ec6ea161961566b853a26196688a50b31ba5b86ea2e4944ac899722324950b11d2b24ec9191f14a618658b32564d86203230c5993136c42c56d4326248c5595323a2569d891a0e2946e892a26286748559134344c4db1e435c5c92b28635a294c31664743452311e4a44356b13b2ac32c7492544c4c4db15924a4148b91d2822949d8dd42c6d)
(k 8 22 0x14f1860324ad313065cc30d531ae4a4918344cb0c345ca99291ba33d3b12b1974ecab0192563a45987f56435c6d8c346450c598db14148c9b15326250cb91531964ec59a3a0990646e92b24a8587910b256654d196d17257ca3861a864944ac91a6253c4346e9074ec4ac748cf54c4acbf12f20e23c9289b36c311071d229c92a26123226252749251aa4448593b1295042fd1710b29441c54ce927644d1d0b3226a789d93113742c918a523e618989b618b621a242c678d710b2cc539250d750c5f94f10b24a618db16b2863448b8c320e9d87494f24a8988592b1aa2948f88fa4637483883a260e2748a08d54944c4db11311a4646a8cf2be48c9a889a7636c48cc311924a8589190b15a36c748bd1ba294b710b21a464928ad314796c443))
(br 216
(k 7 18 0x2da5649d8dd25645c7493113146430d4f13721c49474a261aa464b914a2264d4a994122e8e883892a5625691888aee2944d8dd2623a44ad1911f4744948e8e944c2868c92542c2513b29e6d8928cb1374448693b20e47c529191174c47488fa3a256a78a79b61d24949594f2764349aa2637491)
(br 207
(k 1 0 0x0)
(br 204
(k 8 20 0x16642c9b87d2f2344a19a30cb5b4a9868a565048e8658c34ec4ad1712b53c4eca79b60cb4748692544c4c4618d720a4746e90716657ca712310b564a793b0b94ac528bba3226c748a79b629a9888393b4743a48ea262166e8898e91060a52645b93b22e6594114e2fc688bc8d10b7494b30cb1664ac9b13136c4c44dd0b2764d46d91f30c4ec6d8c32b22cc4d91323a2e46b8dd2623e87a14a1866d9252462465c9532521b68c892a261967489d8d744430c9da3a2324950b1b42b)
(k 8 23 0x12b24a2626194f1b61869d86192960ca986a929216a08859722fe53d1723a2764c45c91723a918748c33442cca194e21a49432d1d44c24a89931172474474c329e45c8286ea7628686859a562a65ac9d9131ba46444ce92562524150d0cb1664ac9b0c453cdb08322614c8f88f20e2dc8b8bf0ee4643588996732c54d8b0c31564f8a98cb2cc2cd2b14f36c36c5593721a2c45c8b326c3d13b18636c9891924a2566b874a262b24ec8993148c26d4122e1d22ac6a8c327654c8290765445c9197219644d1d1b44449592542c2b)))))))
(br 216
(br 87
(k 8 26 0xcb2263a48695b2e22549784aa0a35c678a19862268e8928d548c8586a9721ae2e4ab06188654c30cb30c944c498a1a321ae858d51250d542c82a561aa7488990724a4bd0d0b91ae5584a08b29ea1859a564a453cab23a1569184348b30c22d3b10d08b474928b12a63a5131051164749da1604a2b645865a562ac8e92308b30c9d8658e92864d49192544c56422cd727685b3e22630c9d8b72b62349188f172314358459361163558b15b2cc44d2b0c52ac2acd708b24a8584592b2864148b8b321665b326345b1c62461169d9b612912963441c6ba761ae858899662165c9231aa18a5588990b54c2c4a0a5625647c6a907414504988713a425e5b9431aa2c462a1a36c7191606861)
(br 204
(br 48
(k 1 0 0x0)
(br 198
(k 6 21 0x13723e5645692b1aa4a4838dd10744c4aca1a322a6748619132868689e2626d8e322c0384642651127a2dc4152b1a248c8f9071ba196898ad1114946a8a99d227650d0d1172d644c9197e2a66d91638c2b)
(k 8 28 0x4744dd3b262354929591ba3a450d0d02b2fca788e8e921a4949a8c944c4952b1231174948393520a4444348d09b18c4bc6b926226b58224c32ac2accf09b3a4222a193146435c8ca1621a4949da561282f5250859ae8891d2ee4c4678d127641c41d051aa37426ce92562524150d094a265f8a188ea164dca98cf1a241c9d883a0a3546e8989d222686892a5612944cbf2445b1c605b4ec989b6ed8790fe10c2cc9586b9964d4a08c3125232858748c944c50d4f11d4ec30cdb0d729e3749891320e2b46588ca56354464ab1d2256868db0cf22247461a7618637447d2322641c6a88e9962ac678e921a0cb4348990b15633d3b10d4ac30cdb544431c60cf44c988c52862945c84596e35c8e87b12624a35d0b10b62c33d2b16b1ae4dcab0ab504a79170ab29c41c458b72fc22c9590b2266585ba7628622c8e94f27623a899861866d8e316d9f)))
(br 210
(k 6 24 0x4ec41d2322622621ce90889369288ca562324950b1b60c342c8e94f1ba44cb0888aa622eb593b20a192838d50c31665f8a49313a44ecdb0d523295aa225650c6da1a38c308b6ed843)
(br 45
(k 7 21 0x21650c6e90715617a6b91322e29c5f8d514332c6786ba561367493b15125648c4a8ab21682812913186868919b638c4c4928524e944ca1889a76286868619234144152b15311150c95a320d74649295318a3750b13136c35c918e920e44c44d2529e1aa5387714332c32d1705b9d24ed1d12542c44c8691922e4c52b0ab18623c868b92cc2528997e11e6db1a38ddb)
(k 8 29 0x21617a6b8cf0d7136658d51112945c85b8b32fc50c9190b2b244cc312920a4ec958cf1562349a8e923a24a475131432568c89291942c4f1b616630c9187111a2ac6291d1ba44c4ad191432327489d8c336c4948ca162b24c48c8db4344a442d1923e4ac2c5251aa41c528dd09b3a42ad0d0c91d230d1315336c2b1e44744dd3b262354929591ba3a450d0d13b53c3a48e90d26a89845d254ac47c65861a8626c5688f14e2fc6e9072b614c48c9496624a8986b8c625e35c931135ac112619561566784d9d211150c98a321ba1ae8ca1622e42c659354ac2515336d511251862646a92916e18c888e923a25644d1911d31437462a1620a9d8619b615644d351432b253c6e93125644c569071965846a8439d21aa41d0510b4a432c89a1a36c30c50d051b69d8618dd11f48c8990714e2ac678d51d20c344ccb21a21a44c5590b4ec41c6b8cb4ac53cdb5444367c71861)))))
(br 21
(br 69
(br 113
(k 1 0 0x0)
(br 168
(k 5 11 0x12f1314ec2acdb0ab48c4ed530c32866b8918e944c44c9d90714a5c85591347444492a162164352b)
(k 8 27 0xac898a2248c7496b22e52448d291560b94c5250cb4342be8e92944c44d2b1114d44aca1a3215a46492a162766d8959131b6a786b8a191732c858dd2323a45ad2517e53c42d2b0c9186475131b65a84d8ac98616e9d8d7256136898ab1131864688898a18a8e8a4a6a25650d191b620a26e888db29435c618c542c2ac5989b23a32c48c9d929162619131133441c56111122e48d310dd2946d96a196494839231d254c6d90d1f442c6291918632c8991d2e5bd0c322648c194b32162ac5c8dd1d216228498a1a196678679a236caf061a164148b9952fa4a45b89b31653cbb9590c34ec9191f20e374495131aa1564dc6a9d213650d0d1232fc4eca79b61664348ca560c8b68cb1b653c2acb91234ac4ad1926a196a1874a2624644c6797e2266b8888ab0ab494828d521a4646d91330c2321c4929ae2c46e8d542d69)))
(br 33
(k 1 0 0x0)
(br 237
(k 8 23 0x8b95913749435d1129e62c41d1d2761968292b12920a8685b88999e35c4989293630c31eb5a7618651c9bb1618626459a862265386aa8216e5f91729e22695830d430c344ccb1071864445b86a9961367492b1132868688e92b2fc6d66453cdb1232264a4869530c32dc3445ba762be2dccf25619650c478b71725988e92b2268c826ce927644c94889a1a166958959134646d0cb2269a86b89b1561569193b29e4ac32c7490744c790d70c32cc558932d633cc792b27627c4ad170cf54c35c898e911e31830d132fc51c9d96e1d2354a9907262918b62766db1a24650c958b71664ecac8dd42c9f8e3)
(br 204
(k 1 0 0x0)
(br 113
(k 1 0 0x0)
(br 109
(k 1 1 0xc3)
(br 180
(k 8 23 0x898b91ae28e5f8b313e1968b85ca46226b584d82530c30c7b12319627e7495617223a899232562269a9590bd2fc4ac89ada256318618f623a628f214f32c918ab25624647474a261e88e9232dc2ac89aa62269d865865a264ac678528c31192e58313e1663582d92618644d6b0cb2265f8658538b660d5f12b3149485c8d548c3d8899561291d28992f24657c4d4c30c325648c89a861aa44cb913c4bc888e918c2cc618e954c48cb71134ec190a1a4a204b88a5276474b58dd28245d0b)
(k 8 24 0x26c4ecc311944c5c86198a1365f8918b71ec4456d25628653c9591332c444918ab27644c8e88e9d223e948959434646d0cb226345350cf1ae2dc6184751332c30c9d86b226a186a92b2e417e618f62261dc958b326cb50cb09b13c13d131563143195322e27c9186b0ab2dc5c897a7622632ccf0c32264dc6e88f20e29d6b11329426c6597e19623a3a51325e5045b9531134ec9185b8cb56c3a461ad645c44ca70cb2fc5b08f19648cd70c32763a47b1051669583226e4749596b22e2c45c9252823750b))))))))
(br 159
(k 6 17 0x1192624749192b2761d248d130dd42cedb5628648c8988991d3a495891a0a0af9d244ca1889a1a4ac30d05065ab1134d44ad1919f19f50c8996d27622e8689da524ac44491a0a2269a895a324886ea16068529b62d8e3)
(br 137
(k 5 18 0xeda927492b2aa53c618749165c49893d26a4ec4dd072c2434a1925)
(br 113
(k 1 0 0x0)
(br 6
(k 8 28 0x316316488b91314944c4d122e35c538489861962dc61a8614332d4f0979869d8a38cb19e4a48e9172fc294619b631a0f66196b0b932c558dd232232858a1a1a2164652b1231114c46aa4a53c2aca79b6ed8b62b2196618a994a1a4494b90a64bc8c867d3b56c5584994e2b25f887166474858a184ca5e2866590735c464a1810cc32869d89da62564c189d9a22b46a8ab12654c8f9231ba41c74898a4a286a78db15328630c4dd3b1a24949191f1aa41c6e8a988d1364c4e90b999650d0d1230865f89b8a9a9e4c4db08892f1aa618e91ba32c8c95b1ae42c48c6ba4a2d8321171b66588f22254c74874a3a21a299190db56c5f8aa9664a4ac8ab0d51569188e9721962e42990715a23c6895b1666b888a1624635d251b58d10b16e46491891a4a9584a5232b22ac9b8a719e14a6593b1b61962cd4f13116645d2b09b2fc6b8a793b262354868db30c35c928dd1aa85ad21848b)
(k 7 20 0x4c46591714e2e4a78559861869d9352321669588c92542c4acbf0c336c4748b9411a2262928d714e1ae618528d12da51c979532825ac8590550c32d4f10b4a42ad3b09143432cbf0c336d6910d11f1ba45d1d0cb35c8c8a718d3444346e8e9186ac8c192349432c9594127630d3118d36c36d4f76c5b)))))))))
(br 159
(br 109
(k 3 5 0x13b26e53ca98e3)
(br 113
(k 1 0 0x0)
(br 222
(k 8 26 0x15324644cc316656c33ccb2824a474892ada41444d2b12b46437474a1624644c838e9166464ad92b0c325644ccb1112862468e90d28257c5b92915f3a43a56d0b34ac50d1916c48c9894322641cad86a996504474e925220e5b859a561aab6895a324289891324654ca08bf19e2dc47d292b616e748a0ada4642cd2b1b4136749132da50c2ad192a64ac44d0d1e430d0512b232858c591d24644c2ad1925622e44d0d15b54c94889a761868289591942d690adab39e5d4cf843)
(br 21
(k 8 28 0x44c44d3b1062fcad888936226869052324ac30c9591332c4c4898cb1d24344949b25221a5b859a5618682895a324284c5432264345b85b9d223e4d861a0a4642cd2b1b44ac8ca161434c49b9252b654ca097720a47cb68b72522ac32d1d2461269593b11d44c30c65a6a26232c8e90d31426c32d134643a48ca16b483224644c358c52b641c6592b1ba3a450d190cb2fc48c495132d641c7491717e464a195b29e2269589591332c4dd0509448c8988f1ba56c838cb1113a495889a321888e943222434828930c34ec56c631235ac95895a322d64acbf1232dc8512b23253d0b0919532263a435d430b35b44ed052322fc9589892b2266589591942c18653d432262264d9412a62ac5b87b1265ac95895a462629d895a0a2469489591942d696ac1916c21975)
(br 225
(k 8 37 0x89856841a1a44c688dd4ec9b94316615674865ab64644952b0c34144bc659352da2e44799d34e6ec358931562fcb394f29a5fc6e93d26e41c89891a4a196b595b1234ac32c830851aaa18959662d67484ecc3414474918e91ba56c631134641915b2264949a9112a6226619230c620eb58b316b24a748a7956166958a1a32414222658839134ec9b91f26a4a412ab092f29a4d49b92522261894a461966b89daa6196ad86b12920c32d2b1662565586596b0e27484ecc341430c748c62268cb1acf84753b16147c9e9370d61864d91316b3a444d531560619aa47d3b29a2c4b086b17e35c5589b24a5fc4790725e2dca98c522e868a996656c355431294ac47c59943256828a1a32ba87488ea323750b)
(k 8 27 0x1232263748691713b4c448d292b62b2444e912322641c659312522227488988e18644c7486f18c8515b21a32c83937222354559291d260891a562868c8b5855a4624a8988899656c4f4e91234ac44d196c430c9ba0a2564650b0919311d23749b90722622686859ada2fc8c92b1310d520c9591332c4ec95a0a2564650b1592625dc678871ae474599530c61aead892a262ac2ad2325625649850d1126c4ad291312269d8598c34144ac8ca16b4832d58b6054d432263748c90b1254ac44d0d11d24a7486190b4156910d222156919131ba222749190e942c32cbf1254adb1123226374869172b64c4948889d24ac44d191234143a48ca16cf8b648975))))))
(br 180
(br 57
(br 113
(k 1 0 0x0)
(br 21
(br 60
(k 6 23 0x17233c6187111a34447d232764c48e88e9311924dcc51262b64eca9956216445190599ae438679362468386594a37433d1311d2267486a94343430cdb)
(br 54
(k 6 26 0x26430ccb2d6294478b711134432d611264f43451719233c4f52914f1568c85995a2fc42cd520e374495130b726232ce90b71ae2f52b0d118637483a0a26244c55a1a0de26cdb)
(br 30
(k 6 27 0x14335c42d4f2ee60cac95b15654c5687b0b32869193d26247c68832d1f4ec5f9071ba24a8988591316e7492b094a5642c61a0a22e4743d96b15619289a1a26e48cb58ab1662dc9593b26c4ec988a094a30cdb)
(k 8 30 0x928b142c8c9230c54ecac8a11a241c2353114a2e45693d1363a4465130b910b5ac898a51d235444ccb0e945c5048f2522269da3a14d42d2b1ba172444838d11ba82835d2b0c944d0d0cb15a23c599b624626e74892a5e23aaf9171aa53ca3889a3226e355431134ec41c6a8e954c32c9195327635497a5224ab082cccb1ae2fc5691928415a929a21861868593b20e3a4134cb1921965686b91e26c1f5611192946aa2219642c9493b1922cc5f9314ac23e9192b2162ac8e8dd4142b4aa8bd0ba6d83552b18636d0d0642522166598633c5ccb70b120c498d99562fca996b0f63445693d23e23a919311534ec529071ba24a8986591d16e748599194ac4ac858c34142dc4ad312262ad0d0ab1664ac9b14f0c6282528c336c31))))
(br 186
(br 24
(k 6 18 0x42c5983b9d232c495131a24645391729e13742cc199b1a24c48f87b2a65acc30c31a29d8bf0d750c35ca796115a3748394d27a2949d91319235498a5617226aa48dd2528285c9052262cc559530cb30d0d0869234c4db)
(br 18
(k 7 30 0x8f26e29c4d8b719624c8b891ab253ca386ba7a4c45ad1323e23e9d96113b3445254d15a37444d071aa26e524a99473a430cbf092a6ea186b8cb29e4c52b094a563450514325e2cc8e9052263144f8d719e30d0d06a9234c4db)
(k 8 27 0x12357c21692a6e51c979531265041b4b710727c8c91710b53c444d114e1966186497e13a26ea093550c196859314ac45c898cf4342ac61a7619644461966282344948a1a1a3749da0a2626d8b626e26a9295f23e4bca3865a26196a78a7a3250451cd114e45c42cb713e1ae2ad5310b24a48cb31132fc2cca794d2c220c538bf28e3543d8d126247ca998621610c74a8617a2dd2b1431aa29ca7953166474898c318a35c4da1a23e44d3b10d20e4446ea0a2b64ac8c9b64888889b8958fa4d4a498522e2fd250b9414b088fa76276a98889a224a54d430d719e4a45c91d0a54ad1915a3746a88e92341c4951313728651ca99d208ba8630d3109b44c5591918a8684453136c19)))
(br 216
(br 24
(k 6 29 0x4a429e658c94dca088ca5e1ec3248f1172ac53d6b13254c569231233449e865a3e4c4b08d520e37449464a2623a264a08d114e444e90cb4ec1aa9292922e9584accb20e37461a0a1962cc44d43186868a094f1862ccdb)
(k 8 32 0xa18a9a5648c569112fa1564d8a52624ec839131133a46d8859111254aca19131b63a537092a7a2b46dac21b64d49590b35442cdd0ab22636d0d11d11d464888a717e314a989927a47c2c52b26223e918ad1aa186689070b916229ce9107414325131ba28627c6291923a868599b623e41c6e9131a230d3b2442dc4950b0b153c6e9311352868989317e1261dcd70cf0762f4298b726c4a4979430c645c918d12a647c989072263744f4929d220e4f8bf244444658c32cc464658ad20e264598c92623552b08bae630c5991323a86883a7622232c2cd0721a3750509d2766d8b61ba16e4d88599635c8988993224a598a711934432d171252fc59c8f8d72626188b92553c44d3b09ba4aa189b94f2e629c3e89514a45c5f8b12ee554d18d110b54c9491f13e5645692320e4ec7489da62355111251252e46b935262958348d720e4446ea0a12932c8990519e30d0d0cb262284628b336c25))
(k 7 28 0x11d48c28662a1647c8b9612a623e9d8930d72ac2dd1915323c2ac5ba561ec47d050b32b46e843a0e354344679d215635d0d0e9192898948a7a6e41c8f88f2924c4508bf172584b595b14a2b435ccf1562528993d1133245ad0d14f2dc3252b12b2164747490d20e6a895a0a11f4d48e9132569d99618a32c6186316623cdb)))))
(br 69
(br 87
(k 8 33 0xe929e474958c52524ec4995313618a858dd2262cc2b4929ae16642d050b32266886597e19644cc30c348c2646591d0cb44c4995b2a626c6a8b71d233c4952325618682874a16172598329ae22642c8f0ac35c479561d227a9890b1ae2ac3552b0c32cc2cd2912544c2b4a113728e47c97a3a2269d889a461ba3a4b103ea22688658dd20e30d0516c3549790523a29c8ba1a161222474cb15330c898b30cb1a22b45c94f28e5ccb59072a64645991323a9b88997e232495290b7276ad8218d548c3a49b1254ac2e48e8e942c1a2619232263a4a989b2161725986591e1587499e226558dd062a162ac6591335c286658c32164746ea0a19644c6191d4342511316624a4748991932c54ce90cb2e43a4d510741444c8ba1a16ead88c9054ac42d2325218632cbf04797a6b8748c321a48ccf08f226558da2466d8e3)
(br 207
(k 8 27 0x1232b654c8f88c8e942c899312ca2944c5110bf2a644c6189ba163751d1192262ac98a6a4ac32c8e8c34146d8988db18644c8e88997229c958dd2169d88c8ad10b4946588298644c839ae20a23a89923222232858dd4a430c8992520e2b46a8db43453c6b8e920a434bb91d19e1d2919310c34ec9584da261ae568629421ba4f8478772ac30cb114e22e35c4992b2fc23a658529862fc568528fa21c30c9b1ba17e5e8464b71d28585b99e23a2fca10c327c538ab0bd15632c6190735c50c898c3136868860c310cdb0a523a44c838c514235c5f9171ba1968c88c99e2b450c659d213686865a561868286594e18a2b4ab08f36c6d12326244c74855a3224c345111115541965ca0a2226b90d2cc0d1531d21066589d98644c44d2910b56c4f8ab10b1d28c93514e196678929ae2a65f85e9552ca534658c922e5846a95350c50c50ccb43433c558b323242d2b14313b30c558dd216828479b6ba8e3)
(br 12
(br 113
(k 1 0 0x0)
(br 134
(k 4 9 0x1312262cc5091d2323144d8db)
(br 21
(k 6 18 0x444659192561945986ba161ec5588e90b0e24dc559312e46e865a2617a8388895a2222dc6591323c41cd50d514a26c5acb93a430cdb)
(br 109
(k 2 2 0x988c3)
(br 231
(k 7 20 0x5c91d0c33446b8ad1ba41c898e90dd1d2678618cf1d215c6e92645c5389597e1862e49490532c3a4d50b715323e6192322637432ce90e92b4558a712b07d4dc5c9051922acb30e91962dc619134642b48894d1aa27c838b72fc430b720e226748d70b732cad9291114ec48cc50c345c30c628dd42c5f853cb746444cc90e93543552b0b72ac42c658e933c374838cb4146d)
(k 8 23 0xe92dc35ccb19e56ca993b2261964682f93b30c30c678c624a5849b98a2224d861a4618648cbf13b123494ab0bd14f2dc658c91aa51c42d1723e226948cf0cb4ec44c67a462265f8464b71964ec898ab132354c313c2e4474629862fc898d71962646e8ad20e35426c898b33a45b0b70d13a46b8c514a53c9891319227c9d8a719e0d7444c3143276658898dd276445290e9276b08749aa16e30cab1b42326b9134ac2dc619110cb41c5590b1ba8286191924644c648dd15a26e748a70fa1d2679170a69863a4cb09796e33c9191314f226619171960c3474aa9314ec4f1aa2b654cbf13550c49467a56172344478991ba44c8391715a354658a99d22fca18b627642c4c8dd22623c8389b9d245c44ccb1255844ec91a6a2fc4d52b1aa23e4ac919134a4a18da1725246e92941575))))))
(br 186
(k 8 22 0x899231aa5843191127642c50ce910b31433c5ca3222244c569412ac4345f8d127644d291b638c2dc3750b2262b4659072323547494312943442c949194ac4346ea0a36c718562461868886ba7634495895996534568dd22641c6a8e92862923446ea0a192344628a115a3550d1b638c2511d1d2344a18a11923748988d20a256868619134a444467a321ae558db1c61ba3a50b0b3216534919071aa44432d3b1d250c2e50514329a4148ea1a36c718748dd14e2ac6d8e318c4f00228e42ca692f24641c6a9111074ec47ce917e50c2e50514329a4148ea1a36c718b61862dc9885d1962b44c8d13149d)
(br 21
(k 8 23 0x19616230c8b913196928d520e58433c8c9d223a505051053443a42b8ab1ae23c85a222626d8829431b6868898e921645c9a8dd2524ec678839ae4ac3a5190e95841028c92532c494d10d515a508408cb1a22b4478a51ae888858dd22241d0506336c414a18c31b68684a216162598d71862266593510754ca18d10c344432d3b0d72265585b94323c5349a9255843a4d50d52169588f907196828989b60dd42c919134a426c2ac8d16e46462a1a368e3)
(k 8 25 0x828a19864ac6a89299616e7484dac2284a082cccb14e2b4498e94444ac89a3211a558619192563248998a36c2c28891320e3a46d8c638c3a4618dd18a8586192f24641c898e90bd33c8b92b12b276444cb0e935435d430d51ba44483a0a15a4446a90716e5f8898ab16e2b450a1a36c718861286b91920e50c898a11a214a7489ba625846a8cb1ba286b685ca5624642c6ea522562cc898c54f432c839134ec32c6e91120e828989b615644c6da1a38c15ca190b1ba41c568b30c52ac2acdb1d22566a8678d718a30c5fa3a1923a51307d1362dc8f07118a2b45b8e92e42ac898db434718863c8829132823a46291114e2fc6b8205111d24144792b1aa31491919226a1835d1318632c8ba3a2223153b0b31ae30cab0c51ae2e4508b12763750b0a536c7185f8b31924144f8cf28229e859110b721c538679ae4ec2fc688cb27635c899051325045e87b1aa618618d72ac44c559054346d8e32745b))))))
(br 189
(k 8 31 0x56d2f2d650c6a96119e51c9b87d25626e4c90523e1d2989071ba1d2688b5a7616689888a322e644d4f0d145c5392909b2fc44d0d1432164dc8f94725e2cc748aca0a20a33d291292949a89aa3226c4c51106a8be53c9310519e6b89ba3a2528980ed1127a4753b32c18a59cc588316666c5c8932ee5648b92342c3d93128e4bc4dd1314d50c53d61045d0b6c4c296d26a5845389b0f65accd9592aca989b929316304aaa761965b90511d4344948e8a728254c91931354c3065a7653c8391924a6d8e3)
(br 21
(br 113
(k 1 0 0x0)
(br 87
(k 8 24 0xb34ac7491d2d630c9d89e8dd4144f4a113b34432c958b34a4868838e925289842c1383b13e54c831661ec538631265ac558a19861869d8619a2256868838e9252898322263a49294316629c33cd710b4149d911155166344c31172fcc10831362cc3d8631265ac948a19864ec35cab21a24a3a494a26188628b317235455a4616e46442ce923a41437863186256949230d624cb58618f618656c5ba1a2169d88593b24635cab11d20a4449d8b71664d87a2b648cdb)
(br 12
(k 8 20 0xb709b2266790b2862cc6b8658de1664986b8fa23a8b889a7612535c5b91748c538659172fc2fc9285393232c898bd21a354c315b26e44c658e90e94bc56d3d2c21aaa1874a6220e9d89b09b2269586a8cb20e8289b94f1ae50c9d93110b23c6aa220cf44c3d8ab14e8689e0b330cdb0e91ae1d25c8dd23e2469e847a624ec5588898a44c1566b8b94642dc4dd0b232948928449865048b8dd2329a867a5624a3a49b1071ba828b589b2264750d11936c6d)
(k 8 26 0xb098632c89889a3223a35ca18bd14a2c4a093b1ba8585c9d23542dc475134341928997e16e33c4389f07d42cb587b10b2aca986f14f24c475171134ec2cc678e922e91855a8229c32c8b97e23a32c9d9132462f46a9862b64acb58ab09b5644ad4f23a29e474538c344c35c618d510e31861aa62465b82cc58a4a4ac8b88c94a2ee5c8e91425046ea1615644d3b13c250cf19b2cc688a39364ac5049312b53c6a859a861f48b8a70b72fc26411d251661f444cb914345c6886a8c94c4cb1134ec4bca194123e4ec9890d1aa6187a1ae5c4479551624bc9a8a518644c5c5191253444dc89a52282a1894ac220e3446ba221d247c838f619644d31088a864d86789b4ac44c61a7620e3750512f0cb4ac598c51424648e8ab4346d0d718b2dc378cf14a24c42cb68c516e47c9912b53c6a868a8629e324898fa45c5388897e2324c46b8b31a2252899962269d89292925e5049d91f262354c31e426cdb))))
(br 113
(k 1 0 0x0)
(br 109
(k 3 4 0x13715353c928c3)
(br 96
(k 7 21 0x44c9491925641ca19112a61865b85897e56c474b31132ac42d3b1aa1561a261a461a27489591f4144148991d43444c44cc313620e8e91113e54c344b72b62fc474b31132ac44d3b0b91aa2ad231d218642d0524435c928cb22623a4c8679a23548b8a710b4149d9110cb2862ccc30cb2fc30c858ab48caf)
(br 186
(k 8 22 0xa08d72624648e86f13229c5f88ca5219259865a0a216a99111134ec5047491748c2e49287d33a5b45e9411a2534868d530c57c8f9372a61ae8588ca5e2a6a7883a7616695892a8623e828475134349d11f24a4ac44523226226838d5286292828929112622cce91312264750d1b4196898b32564d46295312626c979050e942c55874a8221688889a7619e3a46a9432164ac8291748c1968990b22248c5e8d530c1912523a4345592b1ae4bc6192914142c3a4b111334427cb316b216829110c34ec30c5992b276a98858e917e30c599262225044c91748caf065a3a3549591725e2aca08c30ab48c48d290c335c30d111112323a48b9712823750b0889869d86190b41491)
(k 8 25 0x1dc5989315645c958d711742c4f89b94733c444748d518c0ee4a48c86f32c32ccf22e2ccc789f0c622e9588291325641c439410a64d8931132ac24c618cb42c32c9591356c1912b0c342c4d91d20e1ac3d8932d656c51ce910b44460cab10b27c3746b8c625250c95966216829221562fc61aa622633d3b10b29e4ec6196e15330c6a8ab1d245d2308e99619689888a7656c4c52b0c548c44d5309b2cc42c8c97224a4784da0e1566a88391324c26c898cb3a432c858ab1868282cc89a862ad0d0929d230c8c90d25628e4648694f44c3a49194122229c61aa62322cc8895f16e48d2912523a2849a8992562c4b89411ba8584bcc34ec30c85a0a4886588590654c498b30cf35c264ab14e3445f88598611f30d3b0d143441c475291d268c5393b44c24c2b8d51569195e069bd)))))))))
(br 113
(k 1 0 0x0)
(br 57
(br 186
(br 72
(k 6 25 0x1434349d93726a47c838d724a4445e8c51662326483b99e3a442d051ba4744948e90548c5ac4752529e284a0885a32344b90ab2c24dc8693b2564d832d2b2fc324678e944c30cdb)
(k 8 31 0x468a113223ca48632822cc688d725e41c8f85ca464dc9a89b20a50c888dd23227a7488ba562824749b90d2c24ad2509da22628a091115b4648e8d529a4ec748dd42c142989b624a464b094d2223248b90527a1569186b9862568f93118a4ec689131aa41c44ce91ba1aa24a61a1a25245c979352224944352b1434c4858e913d46430cd716b23e4651d10d23a899962626d83223a256869112324146491f12944c8395313e2c4558e91ba2f4628b910b2cc2ac678cb26c44c4d94e17a4ac898cb26241c679ae22e16e8588a22e33c5997e24a314988bf2fa2e46a91748c3a485a8221632c32d3b2862946a986232414868a198626c6e8b3344564a79b6188598a99861ae888c91ba23c23d13286464494e91234141ae929371ba3a50b10724a464a18e920a43445c8fa3a44ccb0c336c6d))
(br 216
(k 8 26 0x1662e4618ab27644c6a9071ba2267492b0b3186868888928fa4f46488d21a41489832a3a23a4a4889054eccb12523e2b6444919314ec978c523a29450cd70cb41c495350cb24c3196b1362ac45c5ca5627a748dd1434643445e8c91d2898659591112b45e86a9722948e93b1d23750b09421a8b9232a630c599b60b95646a8a722e26aa786ba5615a9193d1323146891f20a41c7488391f474344a521a23a41c889054ec30cdb1292564ec598c31b69888e8cf1d2435130bf37491)
(br 207
(k 1 0 0x0)
(br 21
(br 198
(k 7 22 0x45d0d26249430d1d10e26c83865966294498d71563742e4e91434642f4678e944c50c8c92f26e5649d8dd1d2858869134ac4bc315432462ac6e90722623c6a8ad97e2627490d1234ac35ca18c317260c6888ba7629c52832a3a44c749961562cc959361886294f0b330cdb0e91864448e9191562269d9051434349585c8c31d23750b09b1724c44c8c914a09a8e88591e44ccb0c336c6d)
(br 204
(k 8 22 0x464224c316e262628bf1a224a8993b2c2354838dd1361ba74861a0a4ac44d0d13523a4648592b25244c748628ad23292835c534444343e942658a78c336c48c9891915a374ad89319e35c7488f20e1d2898bf0ab2cc286989131d26586b94f26e4d45893b1ba3a50b0dd232958678cb0fa2fc5b93b1664ac9b13b29e30cdb0f448c9d8d525e41c30d531265ac528ab1ba23cad91315a22274864a324ac284598b11d23750b09d89a26c8c8b913b4746b8c191e44ccb0c336c6d)
(k 8 24 0x42c8e8b9aee33ca693d17e3444d8c523e156354a18d148c8393127624a898899d206f42d2b10b3742766592b2262ac838b34342e45b8ab2464c49d88f226354838dd1113a48692b12915a4646493514a4444690512b43489832a3a22e9d9961562cc959361880c94f1262cc5e8c311e6d88e8899ae2466194321a1868286197e464358a9966226286988e9276658a3865a6e50c5893b1ba4bc74a1624a958558b32564d8a78c322e48cdb0f462c6193b2d62acad91323223c748a1a1a4ac5dc6193b14a354a68e91ba858599ad2aa14a958ab0d723a4ecbea1622e478d12263a4cb0c336c6d)))
(br 137
(k 3 5 0x9299e324918e9)
(br 198
(k 7 22 0x4dca191d27a47cac92326254c9d865a0e3a46e92b065ae616e61a1a24a50c9b93d2b23146891f2464c49d90517e41ca98989d23749589d8c3434310a10c3064a793136c36c978c321a47c929291d21868885ca322566b853d251d24dc9d8dd14a858869072622cd1d0d11aa3a46295348c6d)
(br 204
(k 8 23 0x6886199642c6e8e90c3494918a09724a453d190c347430cab06b24c30ca719e1962169593615a4ac918d120e23cd717e18632c958db14e598a68918864f44649193d5dc8391f2da414a98dd1d24348b88c92516630d3114f47432c83a760b64c4db0c30de3a46e94a0d532c6194e1d230c9d9a24889b8b71434643152b2624744ad2312334448d1f2a62229d86ba0a256838679d23744ec2cd43434262628cb15a2cc479b6128858a4aee5b49191d2624eca99071ba1967486b956196868599172323252b09aa6253c8388f36c3d)
(k 8 22 0x6a8659291112f49118a32420e5c94f2dc35c9199e2fc35cb30cb23241d1d12b22e10c8eada11e1b46497324633caa8b323a988858cb2624a48b97d20a47442d1921a54cc30cb06d30d3b13113629c498c30f622c8393b17e45c958ab18c5cca791124a41c9189b36c2e66d91f14e47447d3b17254c919071d2374a51292863748c8d724a4ac42cb326a2524d4a6a62186558619b622e252989051bac18599734744ac6eaa61b6256559291d245c5295348c2c49a9171865f4a188f0db18c8592911a4148e8e91baac83208697226ccb1ae2ee618a78e91355dc9d8dd42c494618c91362cd3110b47430c858ab22e54d2304999630c8291f26a57ca71071d230ca512529e30cdb0c42ac5550b1ba3a48297724624a98861a3a1568686e91d26245ca78c34a418a618cb4ec42c7492b22e3186594f18645cdb0cb29e35c5f8b31b64788b859a565387a1d230cd1))))))))
(br 69
(br 87
(k 8 34 0x618b312a19e6b86191332c414325132ee374ad91119e4ec858899ae22691aea21a3a48e89313654c8994121635c828434cb30c44d231112163a444cd720a43432c988d750c44c61aa622691b9e218898b312648cbf0c51ae3a4ab0c30c34948984396626c5b8dd1113a4262a1a3217e30c5b9262ac374cf1ae2323a50b12319e68856113276659072223a430cb311d29e8c85bab626c5589b99e232858dd0bd35c50c9190b4142cc659a21289d861a3e44c748d113635c858b91ba2fc344cf0c348c30ca192f0c6464988a514229c689072d624c4d95b2a6474898e917e3746b8cf246252434b311e1ae8584f9721586b8b92acb510d24a44ca98b31d241444d231131864ed29064a268c8659ae1ae558ba9371d2858da0cf4948b92f26a48c899074ac48cdb)
(br 207
(k 8 29 0x136b99172fe4bcaf865ad6464b398310748c36d5b29e23c30d132a61965f88688697244d430c327c4eca725623a3750b15611942c8992b2cc30c5f99e10b4bca191320e6b88622e172859232622c4688cf20e172748749aa19e9d8dd13b43435c6e90d41446489889a462328593b19e3a46e889a1a16e2cc6493b22e29c6ba6218620e5b8e920a28458931192314688d51ba4346791714e18635c89996ba8321861869d88ea1644c988dd1aa3a48689f19e45c5388291332c850cf0d530cbf067a4a45c918b34ac48cdb16c4a43544aa4a4bc9a8c914a14f30d110509968e89492325e82889a3227c538cf11335cad89b8a1a323a50b1232265589188f15624c8690b2cc464899171922952b0c336c6d)
(br 12
(br 210
(br 109
(k 1 1 0xc3)
(br 21
(k 6 16 0x50c9589b8b942c918c51362c4688cf1563748989492f2227489591343433c5997e24a0d54a50d0cb474889193061ae8587b0cb44cc3)
(k 8 21 0xbf1663144389f11730c678b71114ec828598b912a56c958cf48c30c6e8e942c1d2858cb1ae56c44d3b22e4148684d8d7226a18498cf4ac33c61aa61ae53861a461862cc4f90716e5f8861964749191320e2b41bcd51234d4318c519e3a435c8ea222268c8618cb24c26a65a561ae37474a16368898c31d233cab10b1d2192899171aa50c6e889a1a4144c4858d12266189497e15a31474a460c548c8591115a46444ce92861a2828d51ba28644d0d10c48c1ed0b22645c44ce91aa37444d0d14e18635c899961aa32cbf16c2cc8b92520a26c44d2313b226948e922222262889a321ae37474a1621630cab1b445c868d54ad750629864ec5c92915a48c688dd20e44c6a8899d245c44d0d0b72169586b94e1662d662c899865f88e8b72324d4ad92b286494324c5136276828ad32c85)))
(br 186
(k 6 24 0x32c4ec978931562ccb724a44c9189b11e3246e90715a23a6a8c519e18a888889d219250d191430d749474a1619e216929171aa958db)
(br 189
(k 8 24 0x49447d2320e44c4bce921a3548b8a71961622cc6b88f14e44c8689f50c4c45290b1d2374a994d20e56c4f89b0b950c30d2315629c50c898c9172598861ba2cc4993523e56c4f8cf16e41c9197e21a4648b9052764448e89f1ae33c4148e9531aa434c30e91ba4986e8e942c48cab1b44446191913b42c919311ba1727486ba1a1d2435131070b932c6a8b711e46485a3a1d24348c9560688285ca323149d9231a24f4868d523e41c898dd1253a45388e94322e414749962224142e5232fc8514324a44c83a561866d8898329962cc8390509b48ca98d51232dc444cf15624a7488994329e8c88c9251d28585991319e3252b0c336c2b)
(k 7 23 0x6191d20a24c558b31d23741062cccb43450d5b1251d2898445434644bc928e942c4c435ccb24a44d2b13b14130cdb14d1d24746b92f0cb2269d89da0a20a8687492f20a444528d750c30c74aa61d241d2305690744cbf0b319644d2b0c336c430c31a248c5288f1aa14cad90721a24c558b31ba24a8986599e2b2444e91052263a4478c60c944d1912f24a3a50b0d524a44d2b0c336c2b))))
(br 109
(k 2 2 0x4d8c3)
(br 54
(k 6 13 0x35cc31054ec564e90c34c44a50d14353c32d190b34ac30c64a2629a494978b72224648b88f47429c919132ac474928ad1921ec5b9051aa3a50b)
(br 18
(k 8 22 0x28624a918e914a53c88891a3a21a5588291d21a5ac478ad20e494d713756c4347490744c222a1a3223a494619231aa3a50b08ba1a48c8989920e9586594316618691861a262846489d99e26c6e86191a1928c86e85ba4a858898b93a4434928e923253c8e864a26186345230d519e2dc8712323a4349b113375b11591ae4ec2b50b29e44cb09071aa3a46e90d14e18635c41864a26658b615348c478ad20e35456ccb2fc41c4a52328611e8890d15a45c32cd50c32ac4dccf11125e7484c543464474928e942c2b10b20e37486a0a2322cc9190b2263252b66454c9890d13150c4d91f246374899071aa196958889d20c31669488f15653c5f89b26e35c4750d2c29286b86ba1644c6e8899d21863a5311aa1aa868a717e1562cd2b12b22630ccb16d7b)
(br 6
(k 8 25 0xa193b1d21d28988ea322224a86193e26e5594f1ba23a5395b1132fc32c899ae1966786b9191d2858a19132162cc499234ac5349795b20e21c529132462e46a8ab1a2374444e9064a268c830ccb2266b86599e2323a50b11316624c4da561585c8d70d742c5b92311329a5dc919531324446a9861ae5386b8cb33c1865c8bd15633c4f8a10e22b4588a196e196498a706ba16222a18d12cc2ac6a8d148db11131864646b8b92fc2cc8c91314a3246aa5619642c748dd14335ca7865a561d28986791343433c2dcb32fc4448691d24a4648990b1aa6185624635c288a122e3248c85311e2b44986ba164ac678d51ba3a4839130c322635ca792b2cc538618d72ee4d4898c514e2b48e9960c944cbf16c85)
(k 8 22 0x11f2862ccb590b2323747488f9434342b47490744c2cc85935226324839234ac186a1923226294749111134743a56b0cb56c2dcab0b718c17a89a32186414899ae1966786b9191d28589291326a41c4da5615848d2514332c748dd0cb4342ad5b11d1d241d131131d2318325134642868c8e942c4948b91921632491a5621644c6e8d710b474b094d20e162a1889992354355110d723e9d885a0a19e44d0d0b70b72ccbf1310b74345c96b1234749291922642cc30ac35c48d1d276564868d520e44c508cf1ba3a4375050b318a4c91729e21a494678c5232688a70c31ae5dc898c514e2b48e99622630c4f8cf15a444bf16c85))))))))
(br 189
(k 7 24 0x23a315252264a48c859a3e3444649b12951c9b9430ab4ac2cc91a2245ca7889a7629c8686797e4141728e90d26e4a4978869a226e55905232166858559aa6185652915b35c4dd4f1254d483913129474828a1a1a47c0e28e91725e1a29b98f1924448390b4ec2b68696b26a4bc858a50b7494558c94accb12f24654cdb)
(br 225
(br 87
(k 7 26 0x30c858e92262ac2cd5b0c343433d2b0c32fc5344690d1662ac9a8c32264f48e86185f59c5689b18a2dccb0cb28621a5989b23e1aaa784734663cb39531265ac5f8a99862ac44d3b18a22e20c618bd2dc42c9f10b18c44c858d51369185989b2323252b6c426c6196b21622e5843b92b11e2cc869962d649840972186918d508f1365598222e30cdb)
(br 72
(k 6 20 0x9b03b9365c9612a62169d9291061ec6a8899265ac358e910b41435c8c95616e868558a72625346491720e3544190d17e9589d8569ae534be93d2623a43550d1174744751332c4c4db)
(br 207
(k 8 22 0x4f43251921a4d4529052222ac8e865a761d29188c90d26c32cbf12b45c44c928b32da2ac9b90d29a354c310b1ae44c6a8c919e4ac2ac678c51923545b93b32c2e49dad61965f91717712542c918bd29a354c30644ac6193b1a2374989131722b46a9071d22468288991d1864ec688d718a2dc59c9b0ee6596a19644cad8ab0cb2a69d8618c624a23a8c8e942c35459a5621a4d86e90713b4350509419e252928e942c9893b2261aead8ab21a17e958528a19ae26c898c323a2569d996068528c336c16e49474a16434989132762ac35d5b0ee45c6792b17e23244c9d98f25614345d0b18a658619b66089496b22656c4d9231561569d98f13e1064ed531131d2444928f62a61ae658dd1323a50b055a1a2cc6aa5636c85)
(k 8 21 0x19e2ac7489f1664148891d0cb2269d8958b318c32cb706f1321f46a90522233ca695927637474a1617f2c26b892972434658d112544c6a98612644c2ace91864749a911136196828c516e2ee5b4889051ba47474a162162ac6189b48cc1098897a766594f0d635ca995b1561969589596612520a6b94d2b237474a161ae8e8bf1291d2475131171861ae8c90d1724c44c4e910b49453c85a3a2fc4a47491d44cc10d72321ae4ec6a88d32c95859a1a2dc4948698613130d1d1291d224a8ea2625250c829112fc8512b1263446a9071363a52363435c6e8b31313a4629131a24342ad2b0d753c538bf0d712944c4149b156474868b918f354cb22e2e653cc596b35e2fcbf93714e494919670f660c5e95322661aea12326cdb))))
(k 7 17 0xa091d0ab22624cd711d2cc3a46e93216668867a622569d9170b753c33c8b97e29c50c8f93b13b33c47d051254744951123222e9893716b5fc35d0b0b34bc2e4d530c5b4495311862e4444d52fa4f49a892b1641486886a265dc41c3ba3a65859883a4654cdb)))))))))
(br 150
(br 57
(br 51
(br 162
(br 109
(k 2 2 0x528c3)
(br 198
(k 8 22 0x22244c5c8c52463a46a8c917e24a48c859190f63a4c30c314a23c5f8cf23e65833ccb4ec4a432d172463a4888c325e42cb712f1192f4678cb13e45c1c465986246a692920e35430ce910b1365b86b9434143748394a2565c89b8e919653c42cc32a644c91a3a28244c6e89f20e4bd3b0c40c4919c628632c92885a824d4829290b73a446919092a161a26193b1962948e8e94444d4e312528238c8c8991a2508a191921a44d31141107474c51e433c6192f23a172838e91ba38c5b92923e27a8285f85f9864150d0cb46424c838e327647ca70cf44c4ac7192f2be48c6e90b45c2a6658c31c641c97a9e20e4344d90534491)
(k 8 30 0x42c35d2f1d22dc35d231a241c4749b97e50471871a761c69589599631e2fc5991e17e67865a3e1c64ac49907276538658cf1a23a49290744c19e898e317aa788c8cf13e47c478e32164346e92f45c2dc9193118a474359190d742c748dd0f61bc4189b20e16e1acbf1c61c69d92b15f32c4bc35d0b23c2fccf05b9968f83a492a6e47c8394e22223c688cf24a41c8fa261964ac718b71864bd4f1132164ec6e8e313e4bd1767c5ac5992525e30c8b94129e27c414918c322e42c9796e19630cbf2761d24eccf0859962e4838bf166898a795538dab0bf25e33ca095315651c9892325632c748dd1c6196838839a22e416e858c343435c2fd2b1c6295050b31968f85c8dd1c641d3b0bf2be4ec8f94e08b32c678ab1d22e483a2618644c838d519e38d4f0cb1c63748692f2be19e8990b45d69)))
(br 109
(k 2 2 0x4bc2f525)
(br 180
(k 7 19 0x12516e48c7192b0b7464558978cb20e4946ea1622241ca712320e68871a0a19e30ca1a1a16638d1f067a223447490724a898688cf186528869072265c86588f13e38c9790b19e8b8719432262ac8c9071864bc67a9e14f2a66590b25e44c38cc30cb33d3b)
(br 98
(k 4 13 0x4ec858479ae32c6e93108f4ac6891f20e2fc5c913)
(br 198
(k 8 25 0x232414d719e2265f8d51921662accb0d750448c8c9861562268c8a11623744da3a19e8b83a51d2da50cb593d23226c569551a221cb7111226505250190cb44c928d519e30d4f0b116630c8c87d11232c444ad0b7324509234c44948989f19e53c6e91f20e2168c8bd19235444d291313a49585b86b9964ac978d5434435051191d242c6e89b4743445f8b12847911123a30ca51c6192216678b725648c6186313e38c6e92f4ec20a5b91917a4949790718611d2dd3b16644cb910524a4c48f91920e3a4528dd12b38c658b909f1ba4bc67a761861c44d8a529c495130e31724ec618cf25e37485a2e0cf44c618e353c44c598c334491)
(br 72
(k 6 17 0xab35c6592326224a898d114a2dc5c91d05fa26a7865a76276718718bf1665387494f22638c5e90b45c2ac9193b17e1ecc3)
(br 30
(k 6 14 0x6788b97230c748dd26229445c88a3a17e8388ea0a2263a49292f1368c8658dd42c1f44c8c31a241c5388f1962845c9ae15a254e3)
(br 24
(k 6 19 0x494678cb17e24a8989f1aa32444cd110b30c528b90c347423c67a2e216374b711d21a2cd31065a264146a90725e30d4f12b2263748392f4ec2c4e3)
(k 8 22 0x1ae4bc918e925647c8b9070690fa565130cf1863747190e1ba9a85e91326c354a6a6224621a9892f2dc30c6e92f17a9d88b97211a3245ea320e22e498a3a16623e3449919e23c649071d232c5089895a17a5c8659c612330c6597e1562e45e93623245c9793b1724348596ecf8959432162f46e9231865288c8ac88f13632d0b1ba38c829071072328e8d1125186988688c32945c8b58cb24a34453a2625e27d3b0ab216a085b93725656c6a8e317241c2dd3b1862f497a9e2264745c86598627c71a2ecc88692b1d24948c8e30bf19230d430bd17e4d8d10d72e45ac659251a229d13091a4a988678e32568b88993710e2ac3791f20e4bc4da9e1c633c978dd4ec2b68f98b21a42c9d92f1725b89291129e4c4898dd1d232c8389f1423546486597e21a26cb70dd19e9d86e8cf1a252853c89a2e5c84350b2463a4c311d1ae30ce369419)))))))))
(br 21
(br 180
(br 12
(k 7 24 0x32c2b4cf14a3145b826d133445f8b308f5045394304ca1633cbd0cb3244642646517a53c588d10f629ca09292924c4c31ba2268f82f5254ac2ce858c941c32c568a72521968889b19e48c558c335447c958a4a162ac8892941432c30c65a2e44c839d22622b2928b6a2241c9794314330d0d0c314a464db0af18635c8e8dd24a26ce3)
(br 54
(k 6 16 0x2dc4ecb118a2f444cb3089996558a98ab48c4945b8cf1ba45d0b0bd15642c6e8d223a33ca505d15642c4f8a725226c918b322635cb91292162ad050d11ae4c48e8b92524148f90d0b142c5298627630c6b91d38c294db)
(br 60
(k 7 27 0x19e1c6618ab1134a44c88f22e2f45c8dd2565348291f0b94bc30c71a4a4744bcd51353a438d070cb2cc6d8688c315332c748db0cb5b4718c92dc4146d94343448c6d98a23a4ac3451314236d1909918a4348e93b09796e838a508f32c6791322e3750b)
(br 30
(k 7 24 0x17a29435c9318a2846e8b915a19e7485f0d645c5390716e23c8f84c8388bd30c898a72cc44c29cb34ac30c9597e27633c9791120e57c6b91929e222898b892f42c45d350653445389296730c4dc8990b23215d4308f1254ac688de47c284e91130c342cb332c32c538d731e50448c6f1661f49b13d24a2b4508d723a374e30a51862f4db)
(k 8 25 0x9b93b0d144c508ad23e2e45e88899223c6a891a0e20e5b8dd0b71aa95841caf0cb44ce912320e44cb309ba224ec8990731444c8c9361a216295a0a22e192898cf18626d0d03891321a328772324ac3245918a27c545350c5166b886b94213230cb112f50432458a0e1968b8dd42c48c8b8dd20a474e30ad1ae082658bd2622fc2f4b30cb4142cc65a1619637832cbf45c1a26597219e2c46a90725e3745092313e2f4828b94ec2b47d0cb29e45c4c8d12dc33ca510b1964bc6a9070993a51d10b1ae22e929311aa22274868a1a47c828a530c2dc618631923743888d38c31050aaa294db)))))
(br 168
(br 204
(k 8 33 0xa993b29e4c4529050cb4346d91f13b38ca192316622e688e918a2f416e859721c62e4bf10b26e63c588cf2be53cbf92f26a2868f8e930c4bc4d5371114148390d2624ac719ae14d42ca78c51c64449da3a196222678ad13648c929071d247c62a261d26e84c94126a4a4ad95f25e33cac8dd14e3449b91f24645ca79311074ec48d531073a45288594324641c9791729e4ec52a2213532c748d14ac2ac48c83a164ed1d0a70de3449b0b30bd33c528bf1363445389b9d247483a261864448b9c6262264db11327620c2b50b1aa4ac6e8569c618a98864ab611a2049d96e2264d889956232344a513136c4517723e45c9193b25647436d072b24c46e8d70ad38c2cc9b226186748b91f43d0d725e4ac838e310b4ec4bcb91a245c52855a3254c2ac444cf1a22cc5f92544c2fc898e348c44ce91b61aa534aca6220e38c8f8db4144ac8993b29a38c988dd4746d)
(br 198
(k 8 24 0x11f0bd35c91891a3a45c6e89327644c558cf26a23433c5f90d16e4ec979071922948ea2213230cc5052a1645c89a561864bc325432568c833d1326c2f4619d210d30c9293110b2dc9d94f14e414464c912534442ccf107294325131d26588b91138c13e888cb1662dc748c92324c46a8b914a22e44d1d0cb22e9d852a0a2222269296b2828586594328229c988e923e216b58bf29e1ec9d8a530c444e30c4064a788f262294db10d0cf44c5b8dd1aa47c8b89b1a220e9192b0c33a435d1910b2e45352514a38c6d8a68db2b29884948686935c9d8e91ba4c89d8a52b2a083a5112322e4a990524aca86a85caf25246e9314746d)
(br 216
(k 8 27 0x10b15935c598b71961a48b88ba6224a4c46f1131ae6881a52924aca8859721d24447d10d4ec345050dd504528899171968e85f8c51724bc928831ae2dc5989b25650c6aa9e11942c7490d1a24ec5298622e30c3e9c61ba4ac9190716626e8288ea7622e4ad0d0ad0c932c4c9351a2474839251d2898b58cb16e4ec6194126a3750b0cb286444e30940c48693136c33c348d116e3548b8a19ae2e48f92f17e4d46e88993621644cb31114a43752b11738c41ca50c914f444688a746444444d2548c44ce90d721638c4da0a36c4649290d4c42c452931142264718dd4746d)
(k 8 31 0x4648291d28e47ca689b2464ac6492f24a2dc748c51aa2865c86aa62222a791714e1664acbf2763161ec4350b22e29c9893b1a2294c31232261dc538b32ac1928991d1ae53c4bd3b28629c4ecc3183414414d11d2658568dd262718748a0a2256435d252764345b8d5092b5a618ac90b4a42aa8890524a3549d9071baca864a622225284651120e5348ba3a2322be8591321a29cb91072227186203253cdb0d715332c8394725e2e4a08658934aca18bf0cf344599050e915645d230899ae3d8958d12462e49b14f2465b8b98ab1bc33c65a7619e1665b88f1aa20c5c8cb23211e8ba1629e6d88b89b90d42c919351b647c7498620e444e30c31324348990715a36ca08e924a3e87a16e4449193119e354648bf14e1ae658d10e92224951314a24a5c8a489925e47c6e93147422ce30b950444d3b0b910b276658d117e38c74a2e2765ac95943282a78db1611c64349d93123e4d46d8e930c6d))))
(br 198
(br 54
(k 7 22 0x1371c611e988dd1d24f4a4861a1a4ac355070a720e528619b61664ad4f0cb18657d171174d445cb912521a29465d5920a3750b0c310d42c8b93d24638d2912b1c648c98a3e1722f5190e315f2e46e8b69d24d48c94f2768e8558cf19645c928d11d247d13)
(k 8 24 0x95885a1a3748f8a0a0e20a919131432b4a4931083a82928868b115a4c4628929aa388929432168c832d17226748b590738c48c32cbf0a744c30d1728e2bec79070579ae858838de20e9d88f13b17a9789d8bd33c6a85e88d132648388d11863a42c8bd0ea5888994a38d1110521635c899252323a4719420cf2168894d25e4144452320e4ac2c5251aa1665b86a90b2e42dca51313a442c6594f11744c4d8bf1072cd1d15326225e9b897a16354678bf12548c5291f1d2618af92b38c311230af4aca990725e17aaa8a536c48c33d131923749592923e38c8292f12518c8e8d51433a41aab695f25e5845593d1ba4945ca2e196838db0cb2cc4c4414cb2563a430cdb10721c25659ada15a718c92dc32c6d9130e2868918db31417a8991128636d1910d1414449291d18624a8c8a522637432ca142c79))
(k 8 24 0x4948691318648c8392923a2ac41ce917138c5dc4dd130de51cc790722e234478b72762266788ca6a4bc32d4f1c688855a8222232c35ca10c32c4525791021648b892a824d46ea1621650444d25292464988a108d434a78d131441c979b619e136688b3ad630c3d8ab0ab6fc858588ea2fa8b8898cb53c41d410d74ac4ac61a7625648c688cb1ba1647496e2da1743e8952925848c89b17a1d4988b94942c4469c620a254328ad1561d48e88d17a44874874ab62229d89b2565c4ac9051564d4859411ba408928e32842bc619b61e8688c52be5b45088d26a50c505610d15248c9130c5474389712521a2589311371531568992320e2dca391725e4ed110c316e74895865a264649794322e868a191124a718958a536c79))))
(br 216
(br 168
(br 72
(k 6 24 0x494a49432564346e91f14e4d47492912b46482861a3a38c4447191d1baa0895a2e18668871a9e286374a514f2be37467a7616615a4c8a70cf474869071a249474a2623243492a621864c4db)
(br 54
(k 8 27 0x44c8b88ba324bca193b1864a444c9d9431664c50d10b19624a899172464ed111130e2748889c623e564a791d4144ec989b61724946b8e329e2fc538d11b68388991d186234748dd1ae33c23a3896227c568a50e92f432cb91192ac9a8678391964ec2e5171865049a8dd42c374839c62326d86190b20e38c6e8e91b63186592b17a2b4478db14e5988b892a162569d91f1861966888ea461725f837956186599351d22166e8919c65b888888a4636cc510523a20a858db29a504294d510d23e41c6f11329c414d123238c74936128568d71a23a4628cb1412ac8b8659721aa2e4a712b2fc35cb30c94c4444a507129a264a08dd2228e86894325e584b694f2765ac528e930c50c889c614a6d86215332c3e8659d242c6b8d1113262918a7a8226435d291232cc8289189922e8e8578d724c32ca727629e4ec9891d23e3a4c30932562cc6197e256444e313136c5b)
(k 7 20 0x32c4351110d4ac4353b14a4c44c51d10d3144349b19237448d0712333c4c4e910d2568c8444529962cc4d8d124a41c74a2624a44c2c4c314745c9a8b311d2dc45d3b1325046ea1622e4449491d256374e30d70b942c42ccb1921111968999e22233c69085a229d86e8cb2dc98892a4622674885a0a2225284ad1721644c3e8dd2828e88888ea1621a9d88cad62947498614e45c3e9c61885cd4f1864c4db)))
(br 180
(br 24
(k 7 20 0x1ae48c749430c34c48e91f11f45c8294f0b74ec35cdd10b41c49485a5614e26d130c31365f88c90b13243454ca723e3444c4c31aa22674885a0a19e6b8568d120e4153b0d525622261a4a6586e8c919630ce30c923a264618d734658416c859622164d9130992ac42cbd12538c53966262294db)
(br 18
(k 7 20 0x34444c2dd3b4446e91f2924d42cd432c25044d5290cb4645dc8b888a462646a91f30c5e43888ba2244c839d220e23a8991926c2dc48d0723a8288291319e868478b715f32c838d524a20e9d892a2618a4c889a2e16e6ea162da524b58dd23a7185793114a464db)
(br 54
(k 7 26 0x2862ce8985ba322f4a0843a2e5e44796124a2e4918d513b63c9486e95623aa686e9922265987491141c2ac6195341444c8c9252228685b8cb22e2646e8c342c4f46e89b24a7189786b8c342c8b91f0b39962842f9251ae8986790b26c42c9f0c31d2318b08a0a4a50c6891f29a3a52b0d74a442c538d724c42c6591326e29d07065a5630cbf1112cc30c85a0a20e2dc988cf1aa3a5231071869d89291138c5b0a50b64ecdb)
(k 8 25 0x2fc33c989962cc44444d251a26b82cd1353c2e4a79311665b85c94a15633c978dd4ec32c9d8e9166414c30d723a374e313b36c32c5f8b322e46444ccf0cb57c71889a461c632d350cf4ec1a24691920a6184d8e30f614a65865a761665587497a27cb70a117a3743d94142c30c478b922641c658bd15a6288c9b60f87491111345c8284994e13e558558cb11445c89a3a24637889a161d235c8893224a7182dccb1c64bd3b10b20a38c558dd222a08a992f20e1dc6b8b328638c9591918aa78434991962fc9a91f10d1ec718e930c2cc858889ae4a48f9171a237430d1910b13646492a2616630c6a93e1662ac61aa610b32d2b08ba1630c89a1a19e32ce912b20e8289d89b16e234e310c44c589232163445e91d23e45c5c8dd11135c2228995a14f32c8fa560b732c6791e1966a85c90b1ae8385b8c33a44746190b41445c2e46799630cbf0c34ec494889c62d85293136c91))))
(br 207
(k 1 0 0x0)
(br 195
(br 109
(k 1 1 0x111)
(br 24
(k 6 17 0x928929ae504748d10d72cc2acb90d553c5388c8e924647cc30ab1869d8478831868b8898b911120e4353b18a4ac8f8c325e226a1895a0a2b2598aa92f42c33d2532c584a190716630c6789f2fc1ec6592b1ba26ce3)
(br 18
(k 7 21 0x5b53b28621a959291ba2fc628d71661d26186b8c348c434918e92ac50d1f0cb2229a888abe2b23122ad3b24654caf8bf45c4dc95a3215632c4c51d0e23a4838b344c4949b98f28e48c949432be44c6bd170c526495892a82276978dd42c23448cb71ba26ce3)
(br 45
(k 8 27 0x14f2263a44f8b117a1d2678ab1ba31435e8ba162165c88ea462cc48c689ae2163a5410cf4ec42c6b9261ae538988e921a45c8598616e494a197e196584588952623a4568dd0fa494688b928635c24c67a8221635d23049a26a78a7095a6235c830b72fc2ad3b0d72464ec7498623a5844754120a4648693622648cb318449441d4322629a858658c32642469896e1d28e868a5618653861a760cb44c61a9e16e30d4106595624c478dd1d28b86590716630ca187713e5f92220e444e3)
(br 15
(k 8 27 0x11d20a43465892a2647c415350ab1968b85ba2219e6b8378d11622ac4c91a23e4449898625650d190c32822f4959131ba8584c9250e22b4c50ab2462cc7489b9861864ad1f0ab1d223d170bf4142cc4da321252dc568cf1ba4bc6a90742c44c44ccf25e50ca695b09d96e5848fa2e25e838c51b942c5999624650c4d9c63083d90b1864ec5c8a712516e1eca092f1ba558858b72cc1bc9791d0b22dc8c9a324a05a8b9071aa2863b90b2e24aca48829362da33d351052cc414a1ac21868f8509d2658a690519e4a4a090724a2cc6197e2ce50c4d9c63684951125e47c869352325ac499292563a435c991a241433d1d1c621638c5b9861c644c8392f19ea78868d120e2e43189f1c64ac6ea7620e38ca98cf1563754113b25647c898e91ba38c4fa2e0cb45c3b8d116638c4f8c32fc91)
(k 7 19 0xa132c5686a96e2567487116149448d0515612b4648390523450c8ca1a16e5989d85325e41c8c92b2823750b10b10b1922dc55a22584389253144945b9c61c6464918ab21a3a49b0cf24a42c8c92f1322165b8dd20a3a46910d29a2945995b18a2b483885a4a4c48b9132325c8b98cb19e30c9191f2be1d28992f11951ca78e31314ed1d))))))
(br 24
(k 7 17 0x95894a464343d84ca161261a267a262168b8858de0b7264899561665386a8cf53c50455a7615633c74888a764bc8e86a97218a4c8b311d4144650b10b35c3552532c5b44651d25e25e9d93122e48c50d1f1313a4529862924d4959c619e4c4db)
(br 54
(k 7 22 0x56432d132463544f9492523a4a08ab24a0cb45c9289f282988929ae1964ec4991922e538b39c6196344928a39c65f8928d12cc2226591d1d2504528b326420a6591725e4ec718c553c2bc989b621a1bc6b8659d24c45f92323e38c6d98616b3a489882a9e3445c925286256989230cb2cc162929ae1569d8358d724c4c4db06aa562ccbf13b38c35c7193b29c4746b868a7648c5f91f1173a4718db30c5b)
(k 8 21 0x8d0cf2c4558c92861d245cc30e92f430cdb1662e436c618bd4640e45e92b1ba8582e50d23a3a46e91911138c928db2dc494648db15a2f46198a22232c7192523a4bc919430e245c7490709b4344aca1a3236c44ca196619e2f4959411ba8585c8c317e2824d8b324621c6d8a51c65b88990b1424ac6d8bd15a6288623e35c919310b730c9d87b17f44c42d0706ba164ed2f0e20cf42c8f11f35430ce911921a2229d91314233cb390b29a1aa83888a4a65830cb738c4ec2f51319e42c9592316623a374990cb2166b86790534435c689251f41aa65a9e166a08989190cb4ec749862be7188619622e5b8d517a294828b90d742c3a51d2821965986e9324ec5389b8aca164ec8b87b1aa3a4c311716630cbf12b38c5b14f36c91)))))))
(br 83
(k 5 16 0xcb0e22f4318a510d22e618b91134ac358c513635c44cab11f2cc71907)
(br 180
(k 8 34 0x3144acab2263743b87d23e19e6894303bad66fcbf9311aa4d49491d1725e444cd11111bc8c895a0a256d1868a0e2161d89593b45c45c2dcd154c4948ba5e16e8f99619e3a52310722e42c4d8c610b32c6789b246344d70d11564f8928b720a2f4dd86319e48c3b96713e63c8394d26e20e6897e0b734432cc924a44c44cab1252f4b311138c38c6789912624a558d51d2345410cb13b38ca1865a264654f11935e59caf84c99e5b4a9885ab653c98865a762fc42cc923a504bf8b72461968b8bd0f62b68f891a0a21a6a88f9d238cc3086b5a46497997186294db)
(br 168
(br 109
(k 3 6 0x7193b24641c988a5)
(br 204
(br 30
(k 7 30 0x20a56c4196726e47c918e920e33c688618f617a35883ada246ac9310cb4ec5286592647442d171172fc42c8b8b3126958858cb1664d862a8224a434888e92ac4ad4f0e92862163248c996494838b344c444ce9c628644c8f92320e4bca790d25638cd7)
(k 8 26 0x8988ea1645c9d91f2564c46e86ba4619668868a9a38c345071113a450c6b94f2269286e8e3216a08888a196635c68859a1a1669591d29e4ec71871a822564c4618b92d64349790b27654cb70cb1c64bd1710b1ae8988992f2463a4828dd276678558b32164f82b459a26414718b920e27cbf0ab29e27ca98b117a50c6287d0c92cc42cc316e20e9d8d120a18691859a261862aa3d90713e5f8889c61722fc598c920a294718d60c62ac6893625e4ec918d520a3747499e1ba38c61a822192210d30c42cd511d264828d112b2168b885a463a44950714325e48c7491d27645d11082a163a49a8b921a4448e8dd262bc8e3061a8656c68a9e0ad2647491d29e494838d144c374618e350425))
(br 198
(k 8 21 0x44c8b8d51d24444ad3b0b942c3552511718653c9d8de1d22ac9295350435c838e91a2918474cb20e3a46e92526430c42cb914a4c48e885a0e4ec918c51ba34415665a261962dcb311922274861a0a12624a45d132fc42c4c8d722616e6893b113474828558e948c4946a936196a78a1a8221648c9d986219222d641ce312b10d42c9182dd0b494988a0a76286a79131433444ac4190b45c35c4354320a2e68591d30c3748990524c444e313119630ce91432164947492b4641913123a4349d9430de41c9191120a27c6b865a161ae9289590b1a2598b991353c7185e8d10b332cc18650f62e46a96d23a53c9888596e21a9d8a51d238cc31250c5444689361d230c8592550431)
(k 8 34 0xcf0ee41c5c8c918a47c20e8e9371174ec5c925262658899ae23e45c830ab226228a391126c3a492a8622e495231172fc196899a224a2166b8d12cc4ac89a9e22e23a8590d15654c9d8e930c718618e91c642d410cf26e51c4f8a11622f45294d2622e4599231ae42c42cc31aa4bc6e9070cb3a432c74a322262cc74907172315250929ae45d2b08ba265f8979170c627caf8930be30c6f12b21a374bb9052be4bc8596e38c50c9592f53c434958dd20e38ca79534ec16e8593b20e44c9b12921a19682907344374748e32a6414688c350587))))
(br 162
(br 198
(k 8 29 0x4446792f2564ec9192923e414a08dd1d224a838869a2156898958d11863751711d09344c6789f28241cbf0c324a5048f9311314ac8e8619d2294434d12924a45ac68a3244c4c46e8b91a244d170c32fa59ca18a116e51d7910c57ce31311ba24a4d865a262dc7492b18a41c42c8f2fa50c45d1f16b1a26b86892552416e658be19e32c930d723e41ca4a5e1a245cbf0d127c42c35c992cc7188b93b2464bcb095317e47d411232162468f89f17e24c978d51c63a4c306445c8c9252160e45585591a5042ccb70d730c4d485a4622630c88ada38c32c5b8ad1722ac959412869d842d1724a5247194157c41c869193143445b9363c84acb70d742c4c4b317a2e45e51d17e0b1344678cb44c4648591345c42c4c8b722e1ec5291f17a4bc6a8e930c26c618d750432c97885a22354749412ac494959c6188898c31c641c97a9e20e4bcdb)
(br 204
(br 30
(k 7 23 0x4992b162414264cb1a224a47cb71114648e857a2e222678929134ec45d290cb22e5f88992526c24a8891d2e247c94a46222344e9113196988928ab504494e31131c62f48392f53c2bcdb065a222869d8929c654c5591d2b242ca092926a46448d1f1b63a4c3)
(br 18
(k 7 23 0xa9a2e2e69291f34650c7488b90516233cd11312cc50cbf11d0e242d13088a2e9a87490b18c474559352169184c8cb1a26b89590d1a24688e885a4a628b090526c718c1923156a0885892a863545b8cb27638c9a8e925e618898e320e4bc61a9e20e4bcdb)
(br 48
(k 8 30 0x162858591ba3a4838a1a264148f883a461bc3e8471a2216469410cf1869d89d90b2dc4148eaa61a21aaa0a5624a718748c34d44a46191f20e8c83b92b16625633d251564d85587516e3a43a46e99e2849d8e318c5fc8990b1c62ad1710516117a3146aa4a3a48e86aa821f44ecc312b1d2b68e30bf24a33d130c319e495190cb11f30c4d8e30fa4655f11916e38c85a2e22618a618e916e38ca1a6a218898e353c41c979b6196186859431ae41c42d2513e47c9794f2822fc32d2b0a512b32c5f12522631892a2e18a354748991063a867a4617e33c9187126c444869660b31aa6594222e42ccb89f16641c8f9672be53c9796e16e30d3b11124a7188392b36c5b)
(k 7 19 0xb91ae2ac5986b9862fc42c55a4624a2ad2b0c30d62f83e93611742c9796e1aa4948694211333c4f9174ec27c5c861956186598d710534450941091a22434a992f2165b891a2e186a78858d744c30d3b1111a22c48e8e913e4146e99e18644c929172fc196558b30b32dc5f9250cb35c98889a9e0fa4d8679053443754115f2e648cc30cf2be9d8864884896b25626c6e9c625e4acdb))))
(k 7 31 0x1132c24c49591f25e25e8694329a41c508b11d22f46e8959ae27c5c8b318a22e4148895f25e4ec838b32dc4ac898b320a50c4f907276ad87489296633d2310526c32c18d770b2166588931361ec6e929256858e31071ba35c718d12a64bc8fa8214325e888b71774ec8f9231aa38c749860cb45c7194123e2cc619072fc50c89a9e15e30cdb)))
(br 195
(k 7 23 0x57ccf08d0e23448b87f14a1aa5699619e5e8b913e2cc628959731564149790713e2ccb70e907f2cc67a4620a4d8ac91724a44c9d92942c4948891353c3a46e94f28647c688d75044745cd591114ec45ce92c2414a791f2466188e865a2e2cc4dcc328233c4f9072fc22e6594320e26ce31230632bcdb)
(br 24
(k 7 23 0xb744454d1326a48c949170dd2ac44ca50d7414375710d12e45549e8b720e47ca39175e4495491d22868c8948dd2924651d065a2e44c598c94c435ce315328638c32d1353c374748e31a2a08b595324616e86886a2e2ac5cd0b23a2868c8e31d26189592f14f4c4db)
(k 8 21 0xc9226658b324a3546792327624a718b9131474858688ab1c62fd410e927648c7193530c20e748dd29e494a193b19e4c8569250c61c47188f20e6b848c859862469293b13b24654cab11f27c30cb31c61ae4949da5620a68855a261962ac618931ba38c5ea2e2863446189f20e5047197e19638c89a9e488989b61d238c8585b9962e4a192b1ae4642fc5b8e328430c8593e2565586198a1862ac9d8e30de17c630ab0fa4d895943226598678b722e35c9585e96653c898679053444acbf13b21661897911256284838e924a3e895a821d230c9d8c520e4c52313b38c5045885311a2f4a787b1a24d922136246618a536c4313d0af1ae2e50d10b4a433d1323e48c748838e947435d191232269284c8d71a2a4874865a2e49491a622aa7188b8e3226a785b8ab25254c8f9431d23454105ba764bc1150b2fa2fc91891a3e24c718e930c18c478a536c19))))))))))
(br 69
(br 51
(br 92
(k 4 9 0x50c24d171ba47c8392315646430d13)
(br 98
(k 5 14 0xa1857d1144c3789f15a23c9589b21618623a558a71424c48f8cb35c83830d132163448389f256868db)
(br 162
(k 7 37 0xca434444b717a3542dce90b341c6590522e4ec6e88995a21a4f8a10b329c2dcab08c9865285ba161962ac8599e2a630c959131a22fc658a10e26b86a8cb1867188c89b29a18c4a85726e51c3d86f16e0be9d88f1562cc5e92b13e33c33d0b1534bc5c53115a48ca08b11423545386aa0e19e688dd0c33a448c898b32fc494e32d42dcdb)
(br 168
(k 8 20 0x859231863a46e8c91232fc658839c60fa1c66b869246a18658c329430c748cb20e8986189f25e9d8db0bf19645cbf92f33c44c598e325e33d4f10b25e2323a4c31961965f8b722e22650ca393125eaa897a46222718658e316e2cd1f12322e4bccf061a2638c5588f0de33c43a9e22647c9191720a374a51b629a3742f92f4ec4dc9f0d727636c89a0ecf845d2b0d742c318b11ba48c838e91a244c44cbf0b138c6d8598d516e32c7493127627c719861c630c528dd32419)
(k 8 26 0x870cb30c918a725e1865988896e4145250d0cb53c2523a4c30ae32c5b91f20a4bc4792350c32d3b11f24644ca50c32ac858a985298644c688bf1966b8918e92166786191314a254538ad20e08153ccb1ba0ca32cd726228448cd110516644d1f13e0d72f48f10b23a6a865913222254a08b117a2844f8a514e2ac9787b13242c478d52466484193b2164bc7492333c48c48d1315a16e5997ec68619b618632c4d8d538c4a49b89f11e2ac648dd1aa33c958ac9d238c41c6e8e325e2851d1131d24bd351112dc475050e31962f459a3e1963a471a2e16616a898a712a2b45089f156354678d743422661865a862945e89514233d190678d51022ac31a222dc9591d13e48c978dd20a9d8569b61ae25e618dd42d69)))))
(br 216
(br 87
(k 7 30 0xcb45ca694725e4ec929610c64dc62864a2650c6881c4cb1124744a51918a6188992626c30d050b737483864888986414b30b319e91883a1636c2dc6789d9130e22848b92b13b414cb2160fa568d520e36d0d0c51d25582c49d96e48c319a330654c559131665c8498c906530c6a97e22617a858b915333c389ae20e54ce3)
(br 195
(k 1 0 0x0)
(br 207
(br 168
(k 8 23 0x1374449296125641c6a8619d223e828618d71022e4b692520a2dd4311922e41c9791d1ae414cb0d712944c95a1a226988569c62566785c94323a24a899071aa45c9884751f32c958dd1a2252494e910b41432ca192b22e51c98a1a25635ccf1111962548c95b1ae26a10cc31362cc829232fc41ca19c61289291921a2aca691111f0f69186596e51c9786aa0e4141ae5c8c32263750b11121a494a38d125e414a68b91864c4a0a8620e444659c636830c92a262ac828d51c621c378cf25ea786890523a41c4f92f1ba9d8478c3123294db)
(br 189
(br 48
(k 6 18 0x26c53cc323a2dcac861a7616e9889198a186a188691356c978868872ac30c898e335c33c6491d4644ecdb0c316e2cd0b061a2641c6b8e31ba36ca51072c22b4a09251aa464b9)
(br 54
(k 7 20 0x958e917730c918989c61d28b871a0a2223a49891744c3a51d07116e3a55f12b226ad8ab0558e3234d70c94642646a8b720e3747491918c4ec61a1619630c558d72166785e9b61aa2b4748db16e5649da6a24644c504b926236cc5)
(k 8 23 0x16e4ec5986a986504558e90b89868c90b14d216678db09b23a2945ca6219642c870cb2164948391f25e6b8618cb38c32c988e31625c48992307142c4c519156162408a79134a4354c310b5041c4e90cb17e2dc598c55844346b91329e226a18a51c64ed1111122648c829071ae23c5c9a21366d8a18b32162dc918ab1d2196718db0db21644cc312b23e3a54110b1864ed171130e2474988a146436c5b92f1aa3a53504d11a4343e8bd192628f206944c8e93b262186718c90d11ba5298f29a1c6558b910e2cc30cc50899864c48ea3242c48c8599e2264ac568cb20e6b8db2d44311f22e234838b718659c9b847a1627c54d5f25e51c32c618d716e2e49790550c2dc61a4622656c9589316e4dc3790710e2ad4f0d71867186592b23e4dc8c89f22e294898349c69887490b33c04a61a7636c5b)))
(k 7 19 0x4d9231375646587d28e2947192b23225648c67a622266286ea1622232c8392f35c4dc749612464a48c9052162dc71a8622e24a8590523a21a6288ea325c8cb86b89b50c8c88719e20a5b88698a56d4f1b624a36c839131ba4753b)))
(br 168
(k 7 23 0x4ec2ccd723a4c46e8a713b32c6888ea0a19e869170cf35e958a989b25651c8f11124a4649890d50c57d130d51193a4929432825dc8b90725ebf85b8d702530c9191727c44ca18c52462cc5b9192628f85b8ad19656492907262354bf11722241ce315312542c8b90525234433d0d22637432c898ad47c50c6a92520e45c8297e1ba748a19852ee33c9593146441ce32d46d832d1320e35c6a9051c636d4f)
(br 189
(br 48
(k 6 22 0x1231d24949b8b921a2546a88725e2948291913e196678749561668582f5131966b8db1c60994bc388b71c63547491330c2866595b22636d4f)
(br 54
(k 6 19 0xcf1962dc2dcc31234bca694711354c2dd3b09b35c4447490550c558748a11ba9a8469c636c3746b8cf42c2e49493526e2ac869311b68c8378932324bc2585708e26c5b8cf15636d4f11121635c5f8b324636cc5)
(br 60
(k 7 21 0x1864ac8f9491ba35c989251aa584a086b95625650c83a320fa7486591318a464978ab1ae8684c8cb2562b45b88fa0a584838959aa29ca08ab0b33a423c978d72264c48fa4a1aa464bf15317e35c67a1a1583555338c314db0cf16627c628ab25e2945b855a4642c286bc8a71a26b8659c619638c4c8d516e3a4c31b62188e8ab22638c8c8cf2a636d4f)
(br 18
(k 8 23 0x32c748a72260de8c84091a2fc9585f0c31963e88710b35c32c6188727642c6b8e214e558888d520e23c5b9431d23188990b156355230c326c41c4d88d38c2dc2f91d11e26c8f9661866d8959130ab1866b8bf15b29a658e30690c31f49891d0c32e4859191c46d86191320e47c918e31b64d86a8cf15a32c870c314a2fc6e9920e22fc8588f23e598c192315642c6e9411d236cb70ac30c5f85c96e222868d50c34144f8cf0c34ec8b88714a2325590b10d374538958ad20e6b8618d714a21c5b8b923a65841d4324a718db16c2044786b9564945c96121a36cc5)
(k 7 23 0x30c30d7926e50c5386596e1866495317924ca685ca5663c4389f15618a26c649661668585590b33c44c658899866b84d9c61ae444ac8b913648c65d3106ba22318d10dd4a45286185897e47c9aa263a4234e30c52223745c8a1474224509314640de659191d235c710ac1ae618e917e1ae658b32462463a485ab253c53c5f8a144c3a4b10cf20a68830d13166988839c62d8db)))))
(br 167
(k 3 5 0x2cc2fd1320a2da718db)
(br 90
(k 8 24 0x9b0cb50c5b9231564d430ce916638c6d8678b728244cac8dd42c1d44698a0ca434648b923a8c86596d24a2ac354b92b22dc41c8993b1ba8e889a462943245288d4c444c9b0c33a42ac8f88f17a5988895941445c958b32465f8e31b61586892f23250c3148f1ba2b45b9070b747c41c9f14e1865f8618cb15a4d88595619641c569661aa2ad231193a444c98a4a38c6d8861ae50c618b91d22fc33ccb16648c3748690b5644745f8a144c374b10cf20a688648a511a988e31b62d8558cb1860d2a19251d22868c895a6248c5289495941432c618890b229c4691d16648c9b05f11e23a8fa2619644cbf1c636c4f)
(k 8 26 0x1ba1f46b973262344a391f25633c5588714e2948986b93b19e44ccb0cf45c35c748b725ea9855a4623e2645b8d51d227cc311122e474838b71aa48cbf1c636c494859051114748f9230cb44c4753508745c6e88e9073144a4558bd1728c88e9652be7488591328e50d0d11322e3549197e38c6d8562a62cc41d4325644c35d1f26223e3789f24633c6e85c9a21322f4e90b31564c450ccb2268686a91122e48c8e9071365f8e31b62786d90723e4ec7192312944c44c829311b6a188f91317292836c928d1132415434344ec74a2e2265648291d4d433c9791d20e44c6ea162222f4928ad142584a09351b66288992b22e51c9a91d4646d))))))))
(br 6
(br 48
(br 162
(k 8 31 0x21616e9294f26a4f48291709f48ca992b2622fc294d70bf38c6889b9861668f868a522ac6e86595b20e5249892544c4ac859312b641c5091d4644ac8592333c48c959193a430c658c9226374aa86791e4c48c9074342e2618ab2ee23c4dccb1ae4bc678b710d4148f94d2563746a86a90541c2268890d45c4f5232f22228e86592b53c29e888d54c44448c9d215a2f4898b949418a858dd26230d410dd1364d4e3664324618b71c64146792f12545c9a9291ba47c3751d08396e26ce9111256868649171422e4a38cf252475190b31072dc679411ba85855897a4a434899191a2284b093129262b0e2164645b8bd23a414928ab10b4bc6a8e90e95342dd3110b3743a4cf0e9186354838871422543750b18c34483905234444898c320a4d8869290b74448b8c2a2641c6a996286718719072263a46790b48c226658b915a4945588f1112dc2f4d711153432d0726262af625e41cdb)
(k 8 29 0x1928990b25e45c8f865a1a4946e88e92515a4d84d99e19e918858b72ac2dca189b3a444c4d90b1ae598888569d235485a6a1362e4618d70ca33c8685ba168c85c85b962264648d517a2844ec9f19e1723750b1131866b88c9131ae5283d94e13630c6a91a226374978e92564985c8b72ac1ae618e919e42c630e919e918465112163246b9660c8a18c338c44c8c8e920e23c5c84ca1a3548289b1ba2a6678ab0b942c414679ae1863a46790b18c44d2313108e42c6b94f2cc57ce32bc4444c8c917a2ac5085ca82524b09313145b4db0c50990c344ccb2822f48f8d72524ac19467a0a2dc5c88f1132b4a68d51ba19692830d1325e5983748119e354979d223a4146aa0e05730c6aa6a2262e43791f26a27c8b92f1d2494838ad464264478d512b2dc678dd42c54c958e92ac2949b9b6286444e30db24a2ac948e31aa1567492f48d7b))
(br 54
(br 87
(k 7 36 0x1130a50c530c4351719e2dccb1a209932ccb8a11a22943187b2925044f9352322dc9591f50c4348f1aa2264d861a0a0f653867a5216e568dd20e35c21cb30c311a2dc4092619e30d0b12948c474658d72e430c6597e1ae374ab09b38c4c4db)
(br 207
(k 8 22 0x9d90b172294a0885ab23748f92b0dd2ac918db262262598619d21367189291144c44c6492b17236d190d52d6444978c30c33a4718dd2768e86d8cb1864747492b25223c6e87185ba629289293545c4ecc511135c38c928c516626d1f0c317e2cc9ba262262da618db4344ac8993715636d190cf1862046a92928244c6ea1623a4c430c94a1a344b08c52325caf61962865b88716648c7492922241432c97a762164f88599e2ac4c4e313136c45c8591f12544c42d591d238c8e98611e32c6890510b2b4838e32626baa20d532c6786312530c444d716e4a435c9792517223c5f92b232a188890722e71889ab620e33c61a761664f5050c309b44d0d0b72325586190d226324c510725e23c679131ba2cd0b08f36d69)
(br 12
(k 8 28 0x25e4149291f1ba2e444c4c4c3434414cf11147444c8d06a96e8386595f45c3a5351173142cc40a4611a314979562262e46b8bd4644ecac95f11e1ae67a161367184444d8d53122e4c326a3a48c8ad0dd2dc4eccf05f1ae62889a461ba33d0b0d52522848292629c4dc8692f2cc35c5b9562262cc558d71a233c8f08d38d870c336c32c8284698635c6a86ba5e18a9d86f1262ac918e31b622635c6d92316638c8f936186186718db18c2e4658c32762acb70b31ba23d0b08e996374749191b667af61ba35c558db10d30c7193e22632c718928e3232a197e24611e898b71723748f92b292504468889d21d29a827d113144452911319633d1912322655868a0a1866d8898c31b68686b91d38c2845c90711e2dc6e8b342d6911d196226748c92224144bc53a76246528d70b927c35cab0e9216678659c61366d88890d26236c71888a262627491d30d51)
(k 8 21 0x3a44ec9898636c5289d92b41432c959ae1965c8e305ca7645ca08b31ba4950b0d74d449488a2621635c678b91b68c87487d0e921c5289b1724ec2850b1ba38d1d08599e45c91885a5e41c59897a864ac2268e8b31ae4bd1f11316635c6791e226a78a18d71864f86594e18635c5b95611950c9297e2a67189d9b6c38839111a236c928559ae4a448ce311129ea188892544c3a4718c516641d1f113136186a192b1b6868678bd1022ac6da321662b4479131ba8588e8712624a42dc94a1a344b08c52325caf627647c30d0520e20a494d72562467186193145c43488a2620e3751d14325627c6d88146433c568dd42c2165b91915a4a46a892a1a216838c52e551))))
(br 18
(br 207
(k 8 28 0x2b450cb70fa4dc598410a5464cb1721bc3489f08fa264648290d30c345350c621c21c9b0b914a44d0b09d9966785c95623e6e83187b18626c6587135c21a498b318656c4f8b72fc50ce30c322642c558e948c32c25ea296e2b45f8d715623c5c90d17a6283a4c323e4bc222618b31724bc32d0524a35483a865044bd4f28e25e8b844cc348c3553b1af32e4dc4792f1ba44cb3a16196958618e927c3a48599e29c19e6587113e2b450d1135c2dc678d714e504ab09318632c838cf13e2dcbf15324a41ce316c50c5e8c50e330cdb)
(br 162
(br 139
(k 4 11 0x898cb2562265594d0c347c6a92f12b42c718dd)
(br 33
(k 7 23 0x21615a345111ba47432d79262222948658c3464474889d217a2e46aa4a1964949787498651c30c859132523748ea7632aa98978d750c50c7496e28e4dd7912547d7b0cb29c25685a8212f42c4448c98625e7489f1ba2266892b2821866b86e99e20e8285690543432ca70b3196bc89290721a4151f5a4494a08c32ac5fc8f8cf48c2cc658cf10530ca097e24641ce30991aa32ca18e319e41c978b753c41cdb)
(br 45
(k 6 27 0x282414949112462844f91f29e2c4688b30c5166618588ba21647847a263242b49919e3746a84d91320e748a71a320a44c44c6b17221c988a120e6589e8a120e4144f8cf1aa5f88392338c294db)
(k 8 35 0xc309b2f48690517218658861a1624c30d231aa26a6484d99e1ba30c7490714e32463083a164446489921a2f4568e91ba5b86b91a16e32c6b8bd20e2b4c5123226246618d52fc0c2a22a89531925644789b20a4bcb893525647ca48b91aa1628e8898b5a3abc888ac24c4948dd0ab21641c8f96124a8c8898c31aa41ce90c9172344928ad18a868658bf29c20e85a8222630d4f6644446b89296e584528b127a344508a717e33c9590517225644c8f15a20e44ccb1053549888ea523744d44d91f14258438a32136344e9062a222b44152f435690cb0ca2e4cb89f23e2349a8a515635c30cd116e4a4a991920a42c4792b2f2354444991533a4444a8a3a26e678a185fa464bc678e91ba54cbb96716e2a29589b92b25e354bb8dd2a6d0867942226b09470c34ec35cab5ac32c5f8ab29c2ac85a821864aca38c520e1bc678b7156a7af61588890738c41cdb))))
(br 87
(k 7 32 0x19644c6e9071662269b905061a268688b9130d530d4f0659863549491d1ba41c89a760c34eccf081252918919b611332c748ad13227c5890720a26c5e92b16e33c4948389b2823753b0ad21a988509aa20a45c8f11324c24c4c8bd2cc44c2d088a26348898c319626c8397e2a64a52312336d690c542c32c829071b64746e90b294374ab0ab15333cd707115a2fc65972107234e3)
(br 168
(k 8 26 0x9b865a264bc8f92b1ba41c5399529a354988899071ba4bd1d12b2268b883a4622241ce30a11ba58462932222a0850a0a246688619313a442c6b91349445c898e353c47c748b72562aca191316615a41cd714e2ee45caf94719e4bccb1c625644d4f1132625dc6e8cf20e38cbf1131ae4ec9790b13e3746786aa46252748898b91ae928a71252262c4978dd1d25588890738c262898e326e374bb8cf20e5f89ec38989b62223a4558cf24626c9592522e41c828d51134ec988388c51aa26c82a1a2523746aa3a1ba8586195913637456c6e90729a33cd72563a49888396d2628c82ad1929444cca9594a4374558d54742b12336c50c8f90738c53c868dd1d247c4d9252464c44c51d0a19ae4c5190a50e330d1709b41c2cc4d8e321c3a43285710230c9290d44c4310d252464a091d2e57b)
(k 8 25 0x8f8e916e50c6b92b29e44c45ca191320a21c4ac5f19e6586b90724c5388f92f20a598899432224bc35d0b13e29c30cab19e2262dd23061a2626caf9193a42dc5c8d722e9289e2262266191726e27c6e8cf20e5f8b69c62766d861897a7642c3a55312b29449474b06196a1855a9e11a718db0db2564d82f8c31369189d8e321c444659251d241d1314318648c558989b61964ad3b0cb1f42acd709b38c89830cb72cc44c6e8b342c2f435cc31d2374688c61021f44c8bd314294619411ba38cc905f8cb30c30c9b14e42c30cd716623c6d8e218635c4d8cb226374870ac17e6191d0d64ac4d9072c24dc4f8a519e3544393b0cf42c23cab14e11e41c569ae11350c958a12c219e6b88732c6d8838ad1aa718b61962dc3892918a2948c91d2e57b)))))
(br 12
(br 45
(k 7 24 0x2865b8af162264649230be1625685b98a3444985b9661665f8499234bc678db1c622236c8b90b2260e45583f2821ec8f8b910e2541bc9b0ba2fc6b8e317a6184348892525651c98a8638c5b86b10e36c83864844aaa29c508ad14a26c4786b20e898b932c11e6586197a33ce90cb1c62344a8b12163a4d5)
(br 39
(br 180
(k 7 20 0x658af1252e418cd723e324678d12263742cc1bcaf3a44c48e85b97235c710d52265f88892508d204558658b71d28c8b90b942c6a98611e48c678ad1aa3a49591f1961868993618647c599291322ad0511720e374469c62222ac8c925316324838d11425849598a11150c5b89f1423544446e8951aa2850b19231453a1a15a294db)
(k 8 36 0x658418e920e47c5e8c91a224c5995e48c628ab1ba08732d0d0be0e25c8a50c523220c4a8a114a37459a16196898a707118a32c678d11666b83151110d2642e8cf262324a08bd14a2c44a8b929a4949186596e1ae3d8919a22ac6a88f9173a4c30a19864ac67883a4616e2e4958cf494a68d52fc134aa8a536c4ac4c55338d8d0bea22494a385311e4ac508ad17a4745c8b11aa2dc9789d91f2568b89f2461966789b1ba41c3145ca1618633c469ae1131c45b8dd246494838ad11e33c4d8461ae32d0513b13642c838d71ba318a70cf1865584d88d38c38c898a7196498a18c91c64ac6a93719e41c5b97e07530c1f8bf0963242b88f18a2f4498ab0c32dc5c8d72165988392336d87))
(br 21
(k 8 29 0xe919e19e2dc4c8c91264a44d99616e8588f1562946e8329721d289874a8629c1a4658b90e2284688cf35c4c44bcb5aee33c9194d24a26c4f9410b53a45b83291a25464859962294294b91561565e8869aa1ecc305eaaa23c529b619631632c4d95b20e898b30cb2dcbf12b2a671b1a22211130d0d23e48c469070c32165b86185e9ae27c918dd4ec47c570bf0a64088591e166958a70b31864d864a3233c54ce90e9354226888e925e35493089aee0de9895b29a354958b719e47c50d2f14e2a67486aa4a1aa839962a63a4919561864dc9193136c14a8891720a41ce35ec45c648cf16e19424cdb0c6226918d70b72cc3149892514a4bc8c8b10ae1ec5b91f23a2628b898a822f445cb920a36cc311d24a47835d1116e41c508dd19e8585c8c319e2dc588dd2ac41cd50751562b44a871142354689d20e220e444508d542c898c918a36d0d0ad19641c6a88d38d69)
(br 98
(k 5 20 0x888b721a23c5690713e2f45592b24626c858d710d1c42dcd12622845c8db)
(br 180
(k 7 30 0x11144c9291f21a4bc9591708d3a4539051ba2ac839431b62b4588bd0db18c36d231073546483888d13e5f89a8898e26b85691124a41ce30dd19e858658712e44946587115a36c9b083a7642c5e8e91ba2e42e4a515636cb7)
(k 8 34 0x7132c718d726a56c5c89b10e33c9d86ea1648c4d48c8e930c42c4695619650c8588f1925989891d1ba2e45296e1534447492b26247c6e91920e45c42cb90cb05f44492a260ca4ac89a1a1c650c5b92f19ea788f94d2224bc6e8e347433c6e91d20a29d3b544294db08591311a5a8e917a2e46a8c914a37435cad1620f6538658c323e4d84792b28642cb32461d230c9190b1aa2e46e8a52dc30c599430d62e44f8b707148cbf0c30c33a4858dd18c554529b608e23c598692ac48c959c6c68749531ae4ec9592317e21c2b88f28629c8289510218c6889f0e92c4678ab1921ba858748dd2f42f4db063294494e310b35436c8595a19615e7191d1d221c67905216468658712e436c44ccb11e41c8f93622e47c5984d9862ac7491d1723746d8a52dd7b))))))
(br 109
(k 1 0 0x0)
(br 45
(k 7 26 0x99444839290a22f44992f0c32cc30ce920a186648ad1aa29c5c8dd0c32fc374cf1051aa50886888a2611a8289b1ae45c359711423546790723a2e4cb04797e5886188999623ccb8b34c441ce3119142374a50cf0b7414d1)
(br 39
(k 8 28 0xd730c4eccb1d24ac8f8dd06ba1667852a462868c94f1434c45dca7931126598598d723a51c8f8c32464d85989b830cb74eccb21633c538dd1d22e454c598cb35caf0ad1321025b8d51d23744444d8c532c474209372c226c8289f1921f44348111e234568a71ba35c5c8e2196988a116219668865a2e1ae32ccf51433c6197e10e48c7487b23e0ca9a90712a26c528bd1ba2b45388f1ae24c468ab0c62e4186658d720e6283897e344858a144c26ce3)
(k 8 38 0x5f8651360b45c8c506198a1ec298b91ba4aca988315a41c2c90525229ca89431629d89313e2f4468949aa16226c8f0bf48c45ce30e91c6318ab0c317a6b8898e916238c82a6a1963a4569711422e48ea3211e3150b098a862c4498bf13617e618691ba3a45596e17238c6e8d52942dc829a225642c9199e13b32c6b4c526265cb588f14e344469070c344c498b326a26a4d861a4621a958899d229e15e9da0a0af30c988c4a2e27d190cb0c344c948dd2468e830caf42c3a4ab06595e374cf11124a41c5687d2b25842c8328e23445093119e6b8618d52e426ce31191a24446e8a129447c6b91324a2544f8931364142988f1561045f8bd25641c264b7162294538b91ba132568d50c33a4508aa91725226c8291d0d6234478b9126294838b71aa284cb1053444148592333c494e35142b))))))))
(br 162
(br 109
(k 2 2 0x65907)
(br 90
(k 7 32 0x2cc991d22ac5388f1ba2b42c8c50b31d20ec828e218a2ac4c9022e45285f9623246a86e82c98a2fcb7091a26988a10c911a564b29531ae26c5c88f25e4dc2093129a4745288fa0a51c3795b20e3547492b05924c23cb715509a2e42ca4a284cb1053442848592333c354e3)
(br 60
(k 8 23 0x22635c689051725e48e847a8217e9594f19e47c48d310cb52442d291ba1364c46891d1428c88989520e748898d720a2e50d088a4a25e8595f1494748b891a3e24a5589290b23a8988b90b4346e86e90d33c375290cb2562dc388a1464344928a7252354559d211144c9594124698b322564d4469c619626c5c8d520a4745289f19e2ac2dc59a160bd44c658711a25ccd70cb38c1c42cccb0e33545b8e930c4449490710e5348b95f18a464ad8cf1562dd4f5ec42c2e4d719e47ca08d511f4148e88890b23e2851910b3146e885913196838658cf434445310c516e4f45e8ad22e4ac838cf1aa918568bd3a44f46e90b4a444c50cc3166434ad89b2fc41c8892538d69)
(br 18
(k 8 31 0x26a8597719e2266191d1364c48f88fa4623e23c5c8ad1c46496129a23e828dd25641c6a8619d229c44c6197e1861628590d2a64449d9411ba2acb711d22244c838a732d990b7186444928ab09a98647458a26504314898449862c48397123a2850b0c335442ccf1ba4c44752910b20e26c8f9610e28c84d8d13a45e4829251722b48f92f435690d717e2be898ad2b65348389b2c210e414cb16e324434cf2f24ac6a8b58c34746e868a3e2d634461a46222948a1a6211130c85a32222474e90d7137344899071962568685e98a26c8c91f4943a4689251565385590b5057b12320e414e3065a3e4ac30d1324a1bc718ad1aa2ac628b720e56c67a9e11132c9292329a2ac6791f1aa37497895a1638d17)
(k 8 24 0xbd2e4689230b330c6592923e3746a9071073a435c414c319e86861864a3e37483a261965386196b1665f821c990d12c46e8ad17a2e44f4a52dc494839c6c68678619962acbc8b72564748294d21621a979231aa19642d070b3156748e30bf1a25391f0bf2264349d93720e42c378aca5e35c7191f4944bc9891f216a0af61ba2165c89b09b2cc50ccb2261962cce90cb29c4148997e26e44c44c8113e47c589051562e46a8e930c4648f8dd2824bd290a1a1647c8392f2f226c569051728688890538d690619963244786f15a3546b95b18a2ac7190716e33d4f0cb18654cad8d511e5ac5593b25e256858dd1c621d17)))))
(br 168
(br 12
(k 8 21 0x21a4bcc320a42c6788596e21a959310dd2522e51d0cb20e4149312516e30cab10736c4a455a4625630c919aa1864c4e91432164ac5c93123a36d1910738c2769b8a520e37474865a3e20e8c850d0d4ac45ce310736c38d230e91b638c8ca620b3444a995b21647c6e923262222929071d2898618bf1ae29465861a32504b91291723545593b1c63751d5ec50c47431513444a68c5a4a2269188995a23a8f8dd1b63448289ba0e20e6a8ac9d22163543e9292624146da1a28648ce35a429a4dd0b19e32c9d8a79b648c36d3114f45c36c599561722769b91717e47c919863a450450d31494434d108ba4a4a4688dd20aac86491114a5649a8b924642c8f8dd2b64c48e90724a8988394338da5)
(k 8 27 0x2ac89888a1a6191717223c35cad15f3545b88fa4631e959411ba41c5388b84da0e44c6ead6107434d11133a44c48891d2268c86191711144c4bd0b2562b46a8dd20e2165b889a463444ac85a822327496a22245c859134944ac8b9231aa4148e9072fc6d8959131b6a7861861a2650c688a71ba33c7484c93723a26cb321623c32cb91170d530c6597e22655842c8997a414d70c322642c5b8531ba33c959230c3216598898d72ac2ac8592620a9a89792523e374688b91aa3185b936226748a792b2164c48e8b9464b514f36caf14324641ce3))
(br 180
(br 87
(k 7 23 0xd52863a49289b94320e27c8ba221372fc631371aa4ac9891725444cc51434bcad89b1732dc4450519e0cb44c6a90716e324679170f62f49590514e3744d9414ec4a46aa4618a226888b11428588995613220e478cb2266b80c92336c54ce3)
(br 12
(k 7 17 0x117034a266188e907226658cf12f3a444c9511318655888a521724c42e51d17a4ac50a3223e4ad0512f0b344c55a1a36c44c6d8d51ba5288e9c619e2cd0b11123223c24a97a1647c89888ac24c4688a119e414958ad20e38cd7)
(k 8 26 0x16230c5e8db0e32948b861a3a19630d130a533c3a4829114d42f4ab0cb18636d191110e223c719661d22529d8ab21a3746d96e16e4347199225644c82972142172618b71ba33d0b08f1564948c89b1724c45096121a36cc50c31d2474899431ae1f4478b325218682889a1a16626cc511d4d426cdb07d38c35cab09596e47469111226474a50d71c64d4508dd1aa3a48392310e3146d8c61ae44d1912b226314b90b919e3748b8c342c6d0b313132c5085ca161966794f0cb4ec389130dd3246285050b2ac588828cf3442cc74a4622616e5997e1ae7184d9b60ca54c948ab1c62e46a8e930c7911119644c23c40a4a2e444c5b95616e9185ba0e256828ad1073547484c4c3256564898c94344dc30d131665f8929c636cb5)))
(br 189
(br 12
(k 7 20 0x24a41cad91313b33c6b8b312b50c9184d46293111a32899088a26c18b70d72f48e98622ea08ab0ab1aa748a191325229c5c95b1ba48c678b72563a44791f20e318b6856a224bc9288f14e27c7490717a2ad191532522cc5b9412562c4508cf1ba85853d1120e45ce307d2da4c4db)
(br 87
(k 7 19 0x618a6a2e4ac5b8cf2e24bc44ca19410d2196619714ecad8db12948c3441c5292cc2cc6d91e20e2b50b15621644c658b335c42c6b95328653c4ac4a4cb15637483a761ba41c50a26196186898b31429886a8ab48c2fc5396216268883911232528db2d424a859131662fc659722224d4e3)
(br 222
(k 8 25 0xb71ba2f4538bf26219636cad14216e2a661962186558658ab35c30ce305f23226c8f88f2cc1c6618a51b64c4588b718c2265f8dd1c64d4c91231ae0be8990e19630ca08ab16e5c86189796e33c898dd42c1641f4812c24c4688a11b662889874abe434b391128e4dc9794f2a6196a193b1ae27c434cf20a19e3748c9172828586b956196718db12f1aa32c5986593631448cb72163a4c31b44bc6b92923e4c46897319e50c9d92315644c2ace91254643a5411131d25044f8ab45c32ca70cb28644d4f1b638c4bc5c96b07e2dc678ab0f627c718d51d2618568d51962dc8395b0cf26cbf1e432c5b8b315649435d0b19e48c6a8e90571669888991d1ba948659134342b46597223244c989230b90ca388b12821ec6a8b71d26184d9c636cb5)
(k 8 26 0x6a94a2b46e8a71422c430cab17e23a5c891a260b930c6d8e22263a4558a71b63185589d9866b8618cb1b62adbb0b12263744f8ab21c30ce304f97e374c90a1a5e2fc5b91f11e598619832824ac919131ba8586588c98644c4d8aca4a2e4b090d1b6628898bf2e2444a194726e4bca98871134eca08a51ae27c2cd0b0e948c3a4cf0d72ac32ce31b616226c4c8d516e3a4719861ae44c5f92523225644d0d26223c5c9a23685893110b1663484da3a56c208c52322ac264d70d127c2cc7d1120c530c6e9921924a86a8b12843246b89b1b65384c4d713636c558d52b430c6d8e317a42c6b8dd2942cc868d114332c6b84098a2fc30d192e4790a990742c6592f23e62c689172ee4ac918e91112c24bc74ab2196226619231669884bcc31ae4c454ccf1564753b0d52223a541089ab24ec4385ca5e27c6b91923e9284d9c625644c71a9e36cb5))))
(br 90
(k 6 18 0x14f23a44ccb28635c4bd0b1ba19667889a4622252850ccb4c42acb91132622ee4c4a68b91c4265252462f4a087b1aa2c447cb71d26185988998633c9197e136718db)
(br 60
(k 7 25 0x156226888b719e2046a8a71ba22e44c958a7192658a09313a433c92942226588919133444ac858c34142cc8994713650d0d1172564749a8cf13648cbf1b620e44c6da9e1ae2dc948dd1d221c919a91b644c838cb15a1963748394a26c2956111d3544ac9e90756415c949411921947d0574c435c898cb0e24d4979431aa36c8f0b711342c958db1aa86856885a5632c899611a21c4b96f426ce3)
(k 8 25 0x9491121a41432d3b14a2ac6d8658db53c4453511135c4d4e3058a22495131132628c86b92f23244c6e8b342c4ec6e8e929e45c8691933c2e46a9311d2284888a4a32262718991ba8e8958868d52464d905098a222e2898ab10d414c31312343745ba3a2524153513146427c618c916e4647d09b36c4448e94a14a30d0b12f18623a658a52e426ce31111864ac688cb14241c928e32626bb7a2b24948f8710b74c49a850a3a26c318c50c52cc9189d8dd246858ab23250c2c51314e1965aca09251a21c4d7105226a7847474a264149d8cf11942c52886a6219644c52a2e22691859956618354c31662dc67894a465f84d8a51864c4db15338c19))))))))))
(br 189
(br 216
(br 87
(br 54
(k 7 30 0x1d230c628bf1a241c3586196e42c6b816cc31ae47c4f89b2cc0cc2989a98662c6b95b11e20cc497f23a354b991f2564bc23ce929a276b086a8b749430d4320e1ae8284791f21a5999636c44c44d2948c24c32cc32ac1aa658ab2e4504958bf1ae30ce3)
(br 48
(k 6 20 0x8592b11144c4bce92862cc2ccbf20a24644c9d8b72162acc303ba224a48691d2c219e7495b0b72768589da5e262a18ada4a256828a992b22e42c8eaee2164ad4d20e10e10e859192cccb0ada5e6d84d92316e54ce3)
(br 33
(k 8 27 0x859864ac24a4650b1ae44ca194f0be47ccb14f1065b8858de2262646b8c31ec42c899254ec1aa618c61aa358618e92ac30c748b725e2ac6b926186a08928ab48c2dce314f36c2cc7490d24a24c9d8e320a41c6b8db29c38c8994114e2cc9b0cf20a688678c3029a2620c5c8952621869d89b90d234829961966289f2860e26b83a52911e4345c9662263584c8e910e33c6a87b18c30c748932ac30d2307d26c32ce311721624c618ab11e26c7196e25e6d832cc320e23c418b33442509319621a8888d16d3145b91f26a26c4952b0811a44359512b2aca085b90b4a456495a0a196a18ac9d215644d190cb11944d3112b1ba4645092f1024ed1d0d51252ad2312538c464688dd1c65284f97236cb5)
(k 8 28 0xcb50c55864a2648c858931ae1966894114e0e907b44c8699627c689232766185e8c32cc18641c58a265f8688cf1ba2b4838b91ae10d2328992b1134dcaa8898d63544d8b920a41ccb0cb2fc30c30ce917235c5592318c4a48693717226cb307b14332c558b331418a618931725046ba16128254859964ac5b92325e35c418a727641c569430d224c748dd1a21865f88688f2cc24ac59191365048884090e48c4a8a11a22cc7d0b322630d310cb1865284f9725a8989b608f444e3))))
(br 72
(k 7 24 0x16633c2ccb91a23a482862a3a19e5f931153286a7885a821563a5170bf29c4445b8e90f626c3794f0a74ec678b09ae21a5f89d9aa61861847a1a1ae558bf27a26c30cb90ab33c508ad16e13b4453123e4aca688993b58442d0712b3546888c828a227486a8b90b930c59a4a6588393b21a464db0889174c49491d20e12b20e65a7635ce3)
(br 207
(k 8 36 0x1961a44f9612be2ac5cd0b19e5249e8b72823a435d2529a4ace895928e25e4dd4f23e41c53d171aa1d2948a78ab256828aca462164dc42cc329e3a48390e22e374e30cb21a41c8986599e18671a760c34344d861a6e4ac718dd1d247c8385089ba228984dd134647d0cf1362dc439231c635d3111f25633c5b9071aa196618e31ba2627493b47430c839b61c630c829071ae2ac539412322f44650b23a3746d94a20e24a659431ba4ac4989b2264a48c8829562b442c5652b2264a48c931434b9)
(k 8 25 0x4dc264c31aa3a49e8dd25641c7186ba0a1368f86ea2e08d226b692b24a2b48388316626d0d08f1ae8c85f8c33141ae678ac9863550b0cf1c63554f020ada4ec4791f18a19e898bf15a65847861a1a33c5e9071d217a9286198a2268c86584797a5684d9c63e83543e89b444918e323e13e839194c430cdb0ada5e2aa9889b21647c8394f2dc42c65867a2641c718dd1d21ba3146ba821429da3a22647c948719864146b8ab2161568c91d1ba36ca510b20a2da86847a563748f94311f48c50cad0cb41c4749193623e94895a321865f8618cb44cb9))))
(br 51
(k 8 26 0x2464148386ba5e54c8c90d0cb4ec48c499671125cca08832324ac3790711e32d0b13e2fc42c528b31ae3444c8b944c20c9d92f2a648c6a8dd1d25044c8b717e6789d92b2264945f94e23a15333d1327648c8592f13e8b88691914a53494883262474688bf13625e05a85a4a29c33ccb16e0ab4452317222224a5fa2621a6a8e90a745c4350530c29c5e8cb19e6d85ac17d1114e2e4a184d97e898d712b414478dd11347c44d0d09da26928d520e4bc2a665956186ada9e2622629d92528647c32d070c335ce3)
(br 21
(k 8 35 0x9492f0d61ec3450521a5b87499e2ac31e59a161569d89193123e4dc868832263442f4b31724acb990711e26cd70d709342c6f1252225f85f94e53c44c74a2e19223c9b95325e354528b92761366ba862164dc8f9291a251c9783b15637e5985990e1bc538930b554c344a50d52e425685a0a226988a68caa2241c74a3a15e1928990b25e25e9da2e2f22cc929ae27619e47483a2656c97a9e14a44d4332c53c20c6288d1a226c5296526a464a395f092a6e8591d29a29ccb2fe11332d530868b532c52a5e2da26cc195317eb58a996e48c1ae89838966474628791a2294b59321965c844497a1629e929561374eca1885a2631854d1325e264558a71ec2ee8690b3425049894d2d62943191d24629cd51d21964bca389d8b923a4a4a68d52324c4a08b753c918bf45c3542650b27c276868bba868298622241c919b622230c50d0513741c658db1054ac30c92a2e35ce3)
(br 6
(br 113
(k 5 15 0x29e48c579892fe41c53d4311e22e5f92b11741494898a3e35c4451d)
(br 109
(k 4 8 0x14318629c2f52521a54ca0923)
(br 101
(k 8 26 0x21a6a9611ae2345394f1324d450cad84953b1ae53d3710b1aeb38930c32cc29e6baa688882a7a2d64954909ba228c88f14a27642d2913b344434aca2e2164651d0b09a72869d95f17e56ca48b312623c6491919e4753123e41c18669cce9af122314bb8bf10d3241eca5444584ad1111dc232314c31374344795316726a8591719222ebb8aa97eb58434c32a6bf8324c350c15c4790b2cc0ba86a6229e928619c519e8e83f97241c8fa2622668cac89b262354e911d1263a442d0d2324d424d0523e50d2b)
(k 8 35 0xcf444e911a2645293531647c2f51d2323146489f1264bc9d874aa65842ccd70cf1ec9b8b92521ac6a892a16088a166b89b14a4a48e89926e4ac4993d16e374ab0b3226868598b91aa4ec678ab4142dd4f14e2222dc445232fc3a42accf23e8b81668997f2ee4643798f13613256d4f13e33c2e8b722e2ad111133a422259a5e2e44bd0b0e929c0bd4455521a45c0e8b92b627c679292fc26c85a0a222434b294f282474928ab137226494a09314ec859492325345c9ae04d9728690b354c3))))
(br 113
(k 5 13 0x2628892323e4148e9071b62cc2cc238cb30c41c2ccc316a3186192b2a65b8d7)
(k 8 28 0x226618ab0473a4cb9670be1dca394f26e4ec30d0b0e94bc358a723e1234bc8c967061a169b96111318627c8e9412624f485a76222bf8830c31ec8f94f256216a697335c5c8568868f65f88f9111d2374a790d27642cb71131d216e9291931647c8290d26e4d88593b17e6a8a792b22e2ac8591e16648c4d91341c0f6979672fe53c8f826d552524146497e41c4f83d8ae2e44bcd525623c444d394713e4bc6a88f23e41c959230ec35a861b35a410e57cc32c26fc53d171268998328e54ca1830cc92fc45ce916914f45d2b12b0bf22e62c9d94f54c5b85715342c559475dc2fcaf8be35e4dca794323c50cbb93b2a64747491729e68d2f09da264aca491d29e988858544b9a229b96d26245cbb8d528e1a251d2b23a276979051d26789593719e1ae9791d17e53d5b0b341c30c464cf1134dc4a56715617c5b8d52b637ea18e920a41d7f12525e2dc6b93720e2cd1f32c33c2952f28248cdb))))))
(br 45
(br 237
(br 159
(k 8 27 0x12b2462cc5b889a161ec16a898d70de6588fa2e226928929432269884451320a4c88b94e226a78558b724c9d8b09251d235cbb9592766188b92b2fc494e31311892566786ea162f4ac89f15654c5992310e24a5c832ccf17a6b889a9e216828658b316e48d1d0d72163d8558b724c45ca727629262c44d0b2b647474885ad625eb0885a8226e6b959276618888cb2565f8a190738c0d1172b62e289874a6a5b45b9bb3161a29196b27641c30d050cf4ac226889173144746592b464196a196b29a4bc6e90716e8589d9c6338db)
(br 162
(br 109
(k 2 2 0x54d31)
(br 51
(k 8 25 0x6794312653c558631d21bc6e92f20e11124c6190735c30cc508992357c9b12f2cc1966790716617c8f0b319645cb70cb22645d1f0ab16e33c9f0cb2565f832d4310b30c9793b11f48c6e8e90cb41c19630c82a8641c8ba1a25623ca98dd1d26787491124a19e478a722e53c8f89b16641d13067a265fb3217e23ce312b29e23c899531664ec4f92309f30c30d2f0b31ae8f8558c314232ca799e0cf44cbf06f26a26ce36ac33c5594324620c4988c98621a9795308f18c838559d247c6e817cc329c5c89f1192cc27c648cb1aa2e49594f276388418b318627cc50cb0cb42c978c3246166588e910e5b8598538be47c4386f11330c9b12b22630cbf10738d8d)
(br 21
(br 198
(k 8 23 0x2b423cd711f30c598d50b33a430cb914e11730c558b722241c5092f216186678d110e6586192f15a3a46a91716e1666586591e4ac0fa35ccb1861ed1f11353c2ac30ccb1d2284498c917a2dc6e99e0c8c792b2261dc59c688c333c2dcb30cb23c8394f26c2f45b8b30cb30c5c8870b354c30d0506598641c4794f14238889a1645c4f8630a50c326c5c92922e23c6590b20c2dc598c324c30c7b0cf4ec4dc898e91ba53ca08b7276558a194e22232c3891f25e53c929410f630c839ae1882dccb0d530c839472fc494e3)
(k 7 21 0x44ccb12650c748b31ae1ae2e5250b914a32cd114e27651c8589ba5e48c988cf23e618469410de1f45396728619661936166344618e91ba41c2b4b91aa32430cc511f45c2cc958c32165b8a711328642c50d2f2e665889a9e1281f48991d32c748dd0c32cc414b914e4ec2cc618bd35c1dc6591a2323a4478b91aa2dc63143166358678c31ec2cc619261ae30c438cb0ee53c9b2d416e6586a98641ca397e25237450c8f38d99))
(br 6
(br 198
(k 7 24 0x14725e658a50d12c45991f10b27c2d46f0d72f432cc90cb3146a8829722268b8928469114c45296e2925048c8dd22e4bc6a8e94741566b8cf4ec32c32d1353c2cc294cb1d24c88b94e2be44c24aa1a3e44467886932262498d511f3a43a52f30c256a18b320e16e618d52fc444e3)
(br 195
(k 6 19 0x12314342c5992f0cf25e65891a8251c2ccb710b59c44d3b0cf54c44d1711722642d2b12f1668f889a9e23e5386893b23244c5394d1ae47c6a8e930c32c8991124a41cbf1171ba2fce3)
(k 8 33 0x26c8c94a434838c523a2b45584a4cf44ca986f24627c988899662269285e9052e44bc8986799648cd70cb45c44d3b0cf2622945c8d724c286528b30cb44c6b8c534441c59a82226a788b94e13219d42ccb2625048b94d24a13627c5ba22354749862562cc9291118614cbf11117e23ce30678e92c4a393728647c8292f03a554359070ad32c33cbd1aa256196678b32d432cc90cb31421cb91432165b867aa61664f87b1131ba3a48c92f26e53cab1134ec538868d10de584a493734633c3b8a71ae2226288599644c4bc6593235444ce928261857ccb1ba3151708ea26374ad91120e5f85f88f38d9f09f11330c4950b25e166df889afa186538899562166791710751ca0889a9e1d2a989791f19e91874925126958918c314f50c948dd1073a4b70899962865b8b32844dcaf92f4ec4ac598c32fc53c6e88f38dab)))
(br 195
(k 6 23 0x4444eccf1d24bca389b11e47c91847a0a5046a90708f1d24bc8393b474958959232be4bcb729e23e8b88990b2764aca790d25e45d2512529c2166791716e4aca79771664bc839962562cc6197e24a41ce3)
(k 8 30 0xb533c928b310e17c8f89f0de0f6216658b30de6b86b98a20a35c678c511a68865a2e226a78958b324621ca991729e5b889a761660c66794f1ae49883a821965388f8cb16e196af89311f2c2978d51d2618678cb16e30cbf10717e23ce366450c899312464d448d710cf584bc8b31114144952b089a22ac847a822226a9070c547449549083a4653cb70b7156a985b8d74ec44c8892613230c4355920e2cc679051ba26a6b88994e24a68882a9e47444c92af2186a08618cb4c44954924430c4891d3a432c4451315a2d64c88f8cf15c4148f0c32dc6a8a510d2e44ad411ba21a9886ba0e21aa48a48c51ba8e8e92d444456d0b111294bb92f29a3145b8b312f48c8389f29e24aa0889a3e24a5c8dd0cf21a958929d217231488a3a32a494a78d11663a46a90752443465a6218844cd11d2375290e924a37e21d1110b41c494b910b284b09314642cc658b70cb30cbf12538d8d))))))
(br 168
(k 7 22 0x95a1a47ca392f29e196a18b589b12685867b062e453cb71134c44a4649662d642d1d10d1313a5530ab0d744d3b0cb4143a48290724a26c5c8d548c43444465a264ec988659aa226678949113a48286594335cc30cf13132c8b89b98627cbf1232626d8a192325645ce3)
(br 195
(k 8 24 0x41c67a265dc979470d548ca99431532cc354b929e22e2cc5394f24a62d311133142f84d9071664349e94f2dc4453b0e9256414859261d248c9892f23e50c67a820cf4448592f28253474889a2e27c4351f11348c8288f9ae24cc307b1962eea189f20e5f8888b738c45c41c67a265dcaf92316e5048f92f28e1ec2dc930b750c598b38ada5651ca19234c42ac59aa6226a78898cf2169d84453713b44c858b925e5348f8be9113a44a4b324641447cd730c4ac5990713730cbf15311150ce303430c444af2aa23cdb)
(k 7 31 0x18632c4794927a26444ce919226e67888a465dca39411aa53c9789da2e47c5c89da0a3743a52b0a6a86928db0db17e8384a49d8db50d0d1912e265caf93d3125f4a09232ca4d4a794d2c25645c91d29247c4d92b159192658ad0c32f4838db3144d4e312b15630ca18dd1c61729290d25e36c41d3b2dc44c51d2b131252a197720e2e4868db46455459d4929a5f45b9472564ec44ca110748c44c9da4a20ea0865a2e54d0b)))))
(br 210
(k 8 31 0x30c6e8a49962e45f8e309b494554b31252626b895a9e1c65389b891a626888e88ea5638c9dada1ae414888c3564344618e922e53c9290744c23a44483a262269d8b70d548c44489aa61962cc3e8c31aa41ce90c315682861913256354558c516e8688b92538c35c6194118a2e46ea16158618619ae4ac658ad1661864c48c89f1422b46a8e2186648b912b2463a46e92f10e5b88691120a1bc619360cf44cbf0cb1862b45e98a26a71857ccf28641c978dd22e858ce36c216234cb17235c688bd18a47c9794311324c196559861c4374990ad48c1326596621a6a865a0e16232c599d21d245c8596e10b4948e8d528229c3786798647c6893623a3a4a088597a2cc86a5621a5641b511414226658c312627c8397e1866d8888b738c91634de999)
(br 195
(k 8 26 0x658a991144c6b90723e2cc4f95f15353c9786b8b750c4c53b0f61d233c9309f19e47c6a8e948c5388988999653c5391f0f62e45b92f1d218a5598616e2cc44cc32be41cbf10728626ce308e8a7a2647ccb1263747489d94335c5b92331e1ae9586197e18a48c2dd0d2cc3a4d106b98653d050e910b30c5592f20a3446a8dd18c444e310b1ba345410d522232c9295f29c48c9793b2ce42d070ab1862cc5f93e15633c4f8b70be2fc71a2e48857ce913b30c8690516e45c9788f2562226b8d50d741c47c7b12516e4ac6a92f20e858a711312f42c599072562267493122e658498b71662266195f20e5f85295525223ce351423cdb)
(br 180
(br 72
(k 8 28 0x6590b19235c6886194a2c46e8a120e3145e8ad0ab22e5386597e1865b88991d22e24d2b05b98a35c6e8c61623443589f1aa474838a13a4226889291a25988f92b41430c748d72823446a92922e9188e8d727630c6a9c60c310e65852a163246b8dd20e284628ad1622f442c45ccb2dc35c930cb0cb4448e99e2b65f8a98bf27c196899254ac2dc6a91118c30c5b8cb3a41868992b1722f4b311f2568289292b2767185b871a223a438d0726a44c2dd0b18a9181a11945c4644d93717a2dd112464746a8b91ba16e7486197e22627c5f8b72cc50ce30e957c38d0508d1c632c4da0e2268684ed1111e6284fccb1ba858ce12f30cdb)
(br 109
(k 1 1 0xc5)
(br 162
(k 7 27 0x4a4b5882a3a4948c91115645c2a65e45391d60ca791714f5aca18931ba3a43a4b115a19e5092520e2e46b8b344c2e486abe0b544c16a8997330c528931292e46857922e2c4a08dd42c42c4fd131ba41d3b0ab13f44c8b9352524142dd0719e35474a4619650c45d11252504bf143155444e3)
(br 12
(k 7 41 0x2849b94f0c657cad93d28e27c4994d286314588bd25e3748f8a71661966b8ad0f64aca088e9d21968b88896e2529184651129e35c8f8e92926186b95949415d3111309b35c9887b1062cc8f0e9354196858d52e435c5ba0e20e53d050a18b6a164bccb16e4ac5c8b320a226538d51132ad0d0b71131726192f1ae2b46a9171ba9d832c4da265f8648cb186354e3)
(br 21
(k 8 27 0x348d72c4828d50b1294868a115a38c8391908ba265f8618569963a4838bf11c4ec718e918c648bd17223a4ecb70c322638c7487148c2dc588bf1c62f52b123172474618b5a26598658c310748cc50c31ae41c5c8dd28245d0b0649963a444c4d9864bc5b8b30e92529188b8c347c2dc628dd42c6a8859192e44a46b8dd15a9d8658d721683832d2b4142868990b1568682dccb1865f86a8a115a294e30f40f64c4c31d223c838d50c32fc5e8e31723243a4cf0c31ae21c5c8c647438c618e921a5b88b8c34d450c7191326a658648b721a6282e4cb1ae30d0b0a729e45c3e93116e8c8da19633c6b8b317226229ebb9610de47c588e9282618618b31a23488291d1ba5282c5132fc494e311318632c7187726cb5)
(k 7 18 0x1862ac748dd20e186598b90c31aea183a8f61869d86a86a9863a4630b33143a49596e16e30c9b0c32fc50c8391115671832e26d3f2524f4a1a264c46a8d71724149b8e320e6586a9110833144792f13e41c4c8dd22e5050b))))))
(br 109
(k 2 2 0x8c8c3)
(br 198
(br 72
(k 8 30 0x5c87199630c8f88d26a2168c94324612330cc51ba1867486190d5642647187198623cb30c34c423e6193e1963a4cf0c31c65f8678531c630cd70e329c464839053444449296126e4eca186194e1c430ce929224aa78529a241d1311321626430c42cb9226324cb0b73145e8a10b92b43b8a50b94c49d8898c3132678679a224c226748c637432d0712517a2643d8932824352b0c327c50ca78d135c186898d729c1565f449a264acb30c321682824c67a2630cbf10738c2dc4c8d11564a4748d520e38d23034196a18c3216186499410ad53c4f8294c35ac30cb914e14e9d8658e915a47c64a2616e3546193612644c7492f1ba27c599561d22dc98a4623242ca98dd16e474828e933c19e8997e38c67)
(br 162
(k 8 31 0x61a2254c629172464ec6a91f2924ac8e892a8223eb890714a2b4748dd16209f162889ae15a15a5b9421969886b8b334453820c6191306b104cb126374cf067a2630cbf1250dd33c33c4505a905284599290b54448f92f11a4c4389961964acd11a326454c8896e06c41c6f27619e35c989261a342c6591350c2dc3750b1664c4bb90523e4edbf0e919ea088e867a26a7889a2e16e3a46aa4616653888846492a22859470f64149491729a5849791f2462f4a08a1a62354524e930c25632d1320e2dcbf06457c889c621a2e48e8748d144c32cd71134943794f11145c35d3b28216e918a70a18a9a2688899162584a692f23e1ec91892a823547498622626cbf0e92325052b1230ab35c619132cc1c4928d52c22cca10b31863a53112538c31)
(k 8 29 0x35c628bf2be33c3491d16e1665b448cb72622ac434c523e6185b94a2264944c91d1ba50452a161662868991f2464ac8588f1ae284528c618a3a5351132da3a49290d26250c628831262fc5b8b302b1430ce8991f12a4c4a08e930c444a50c323a5b4958dd292294508b12828596a1292d4a08b724a344b093118a5c84acd717a2dca78a719245c4a45c98618655a3223a4c4538d715644caf85b97e33c9d832d111d26188690547c44c838d525692847a164d88889da0e718658e923219e42c8c93d2924acad93b0e247ca19071d2898b90934c43449f0cb2cc44c5589325e1bc599ae26244c6aa4a16e4ac67a8219619e8992553c2ac6592526257c8ca2e24a47c9590726254d2314e2162228996111350c5b87b25e47ca68d51133a4a09231190fa505251174c4c309288e99641d132fc41c4ed1138c19)))
(k 7 36 0x4d450a2663ca69252ee234828d52be50c26d0b18a2e4648bd16e16e839470b747c4acb325e27c3d850d0b2266b889a2e11332c858dd2ee5583a513216498958d74ec42c678d748c2cd4114e2fe33c8b92323e58447d2f111534445311113547498619e2dc598b598657cbf11124a554e3)))))))
(br 162
(br 109
(k 1 1 0xc3)
(br 180
(k 7 24 0x5c92b18635c978cf22e5acdf8ab2fa35247c568cf1533a4a18b117259c839251668988fabe12f32cc512b1563a52308999e5086594313e45c9197e1862ac7b1051d24a4869112dc2a6164b53822dc5998b2e64ac589a120e434bb8a51725c4898dd1255042e51742c2d6898899869d86b8710c9444e3)
(br 198
(br 113
(k 2 3 0x4448389b)
(br 60
(k 6 20 0x659132324744f92925e45c32d5f26a1926285c96e50426d6b0cf2ac44c1952b1aa9187b1134ec1625b8a12e25050b12525e5249191922e4a44d91d0f64c48f8d51d2414c3)
(k 8 29 0x30c69d4326c648d513e4bc8b93b2462264dca094925247c4d8bf2348e89d9354ac2ac748b91663183a53533c4ac9290d2765b89591319230d19061a262f4959073142324945ea22524bc97122e2946e94142c1aa2764c98618a65941256186234cf12b2dc32c5b8c33a4474b59432562845ca3224a039464c314a2e4b89171ba5050b0c312b44c9187b16e5f89e05f142658c79665dca392f13e1ec4ac4d97e2acb58cf28213544d7d0cb57c1f52308cafa468899196fc4746792b59c44d3b12b0ce23a748c32765b86594318622e9d92312b2dc44d3511313630ce91fc45c898b92624652512f19641c5c89911e222559ae14332c48cb717e4acc50a5162564b882b511264509172828586207f32c9d89ba264ac4c48d0cb21a6286196e1ba8e88b8b91868c8618f620a2dc6b8bf1864d88c9073225c4958dd0872cc9494142cb5)))
(k 7 20 0xa989b1968988d0cf48c6289197e19657ca392f21a50c919862863d88390d23a14282a5626e32c95ace17248c6187b25e2acb71172224946e9351367184dccf1c621aaf92f4ec5dc918cf162554c28a1292294d092b2262e44bd911555e4949172823750b))))
(br 204
(k 7 21 0x4945b8b31ae48c9d87b040a26559311aa324628a51532562cc898a522e858599722265f88994329e494a392f1131dc8b8a3a3a34433d3132c45c9791f2264d444d19088a3285886a6220a4d98620e4944d9c61366d85b91319624a5c831a2e29e5285ca821ae26c3ea3a19653865a6222642c559172826786589b2fc2dc9a9c636c47c6b925226564988e330c79)
(br 180
(br 12
(k 8 33 0xc315942c5085f3165844f88899e4d45b8c927a524a093117e47c5251d1723749592911138c6a871a0a23a2e49891341c2628892f1134949aa2e1aa7486b8169862ac4d92b434344888bd0b71428589b0e24c5190a79964f492889ac219e5094116234435855a764c43d91f22e3745c88991e1969586595a22232cbf0cb41c42c889192dc44c9b12b354474898d11867489590b41425e6189b19e2b4558b70f629d0d0c324a354889c6278888889961ec9b8928b91ba464a494d2822dc919562cc4449b25e10e4dce91aa2264652911747c35c6591941c18a89a1a24630d0509912f30c678dd22e2dd0b11d1ae30ce319c4c4db)
(br 109
(k 1 1 0xc3)
(br 90
(k 6 23 0x29e23ea99432620fa9585294e56c318831531066b96b0ab4ec3d88293627cb986ba465042e46b9660dd474b70b92265f8929c611150c919411aa1ec5b93b1c63a4c3)
(br 30
(k 6 20 0x4dc8e9250ee26e59a261968b874a461d23d8beaa60ea9587496e16e46492a1623ab387491928416e688dd15a9d842d251a229d0712b20e828958a1a262ee858a14344949a88d28630ce3)
(k 8 28 0x688cf1964144f8d51922f45c87d16e47435c9937e12633ca6a2e15635ca72825ac48c6597e29245ca696b2be51ca792f246618b38751423545b92f1865055310d1563d88892f1362b46a91720a2dc959074ec1669290d2e641c8992b1ba2948b94142c4746b8c338c1d28e90d1aa30c9790525214a1a24093123a314cb282166558898a50be584988d721a54c479472be6fcb89431aa4bc838b744450888913256918618f60c34445c8b120e172928a12823750b05695637468a7623a35c619c6278628ac86ba32859171ba47c9887b1922226791d1aa41c30cbf0cb1ac32c9b1192dc30c5b8c51ba3453b12323a958959074144dc559d21712228594343430c648cb222474e31e41d48b8e920a4949491d23223ab39bf16d5f42c5350e923a50889ad61729188e9232dc32d5f0f626a5586b8c338c30c719351aa2dc6e8d14ec26a619233142dc928b128245c5ccc342c6d)))))
(br 12
(k 8 20 0x11d2462a64ace312f4ec48cab14344c2b535111252354e90c309b44c95a1a0d7196888b72466288990d23a374928b92824ec61a161ae2e4558cb1368c8619532e648c8f847a264c42ad5b0d631654ca795b26a65865936186186988931661ac4d949282a18ac931162958948ab20e30c6a9d209b44ca78d70bd2e4a1889a624ad1906b19630c3d8b72fc3549192b26a7189e2626d83149ba224c46e8b9143256868bf1232cc9288b8dd25e5b86b8c3464444748d526c44c59a3e17e32c91a0e19630c8ea0a0cb30c9293b20e5048991714a3750b09b1864d4e30c336c67)
(br 222
(k 8 22 0x658d119e5f432d170ea494494b7282136b58a98de1ec33cab0b3252205232760d72c4a0a161aa32c5b9c619e32c749411a253c991b628624a3a51322e53c9d8a52b24c4719051b6618898d12621965c88714a1ec5588992542c475231322269d8529c636c44450c8992f4348e8e90cb47c5293120a38c6d9861864bc9d92b29e414688888c324a89885a0e48c719ae19242c9592311144c8c8e91192f4a0889a4a2329896509b38c284a513136c7d1b444c6b88291a4746288b9311563a4829860fa35d3b13113223c748c61868c832cc32dc44cb91072da4ec898d4ab2644959411ba8584c8dd222528929c619644c5c93117e30c7193636cb5)
(k 8 28 0x2163748392b1063a49885f0e24643e94313e29c628b31191aa3a4c312b2dc5c8bf0a7a2650c5b8c320e42ccb11119653ca192b142196418b11a25049886b0f6196498bf0871725986596e24620d3b11319e5cc9198517e51c3d986278658b318645cad92323e41c958e924a4645248c8e91ba4a49d90747432d4f0bca6e5fc6191f22e53d1307d1ae30d3105b95a4146894a28653cad9590b74ac899072c24949d93118a5c88b9232261ecbf0c44ec4c51113b41c929c61d241c8691128e50c6b85997e414af91f15f30c719361366d84d9112463a49493520a38c6d8838e31b633d3b09b2865288992520a38c6d8c6186234528db136af89d8c32dc1666b92520a30d0b0d522e42cb90cf29e2fc8f8b713e4bc8b8c91728c83a541172464b8911276222988a529a8e8da1962ccaf87b1132ac9186598a4d45b4e316e1c69d8959132e435cb591322e5050b1b62864749d8e9226564988e330c79))))))))))
(br 159
(br 198
(br 149
(k 8 26 0x82865972374bc95527a2fca49310b94643554114f47c3552524617e17e5990d2e606c838cf3568e8829c6346414719231b69d88c92319638cd710d10b28c7492514a5345ad1d2e65048f90724638c291551ba3a442d1923e41c918e31b63e828d0521a6888ea2613b0be374a336623a375832623568986aaf22d6a794310b2cc748948d5494374d10d748c718a62aa26e868dd10b414d9882a464c4498e312336c8c8de1c636c5f91f2265389191911942c539611662fc568cb1aa47cb98e926244c3a5071194943148591d28636659931226868929c636c5b)
(br 45
(br 109
(k 1 1 0x131)
(br 133
(k 6 18 0x21a28a1869a888a3a8c830d0d29e4653714933c2dcad137354aa94120a4ec4652f0c348ca689ba0e226748dd)
(br 101
(k 6 21 0x262868a2861a628c94d15957c4c8af9aa2229ba861bcaa87494a35c5c91d10e33c558c19192be54c5f8d5a3a4dc444d111d564a194f11945c4c450d3523a23c3d8cf3242347494a11ac5a2622671907)
(k 8 35 0xcd824d2326e8993d2fe23c444ab2624a45394118a53c6491f22e2dc136929c654c5c8dd1aa4bc33ce90dd4342e6718a71ae43497a0e16e44d5b0ab46441c544d75ac48d4311f282584b694f14e41c8c90d1ba2e4ada0a0cf2a6518931365f848d250ae524a795326243453811728d454ec3d98b2a629c6490d232336a1a3e24a28caf97e1a2948929aa11a9784dad62be2229196d2a64c46a90d29e4a53706ba465588289b2e4222232555252c2ad91f27617e6488888148c4958b0d13043053709195326e584868a72144a9562e513089a4a718e930c1d2898b72825ac9793126e16e09b6ad1306193a4dd1f0bf6ec194a31435ac8292f4446482ada716e5ac56d4323e4bd1912362c478b92521ac30d0d09b41cb3))))
(br 109
(k 2 2 0x48c50531)
(br 133
(k 7 29 0x10d23a444ad96d26e26e50c3588311e2b45993522e518bd0b344c508a516223255830d192be544a4886a52284564949492a22851d14a6484dd1d354aa9410b941423a8691333c44d3b11348c1dc8ca5e5342cc86a0e226748dd)
(br 101
(k 7 21 0x9785fc9d8472ca1eca98a7122564988b7554b588997e88888a3a45c45ce30e341c6ac28d111312c2a18b726e434dd867b165acad9074644c4464464a32d28b96b051a86978e310e23a8393711123232a8e94f11a41d13131294c9)
(k 8 40 0x464d588f2da35c09ba46295111a22cc5e8b72825642b9a73565849b2da5249e88f09b464a31aa2e46e9292624348f848c30d1f23a51c539364c4b092562c48d2f09b9591664bca33864755b29e28648d1720e1461115148f9712924c49e93511e2e4839611d23748c8518e909d4951d1114349b29e35c8b82f59b22e3598b44c498b5844c8f92f28c948f624c91aa620e718bf9610c328c28ccf0b5434648919665044454d0861aeb58d51d22dc6e90516138c4148ca52091af28895527a38ca796129a3a55325e558156aa9412a20a330cc5444445bb2ce53cc59532b25b45c9492624a46bd0d11f41428c89ac224a7183d90d274444c9062a4aa68719aa5ac35c929112823550708b90513a354949492623245c98654c498a115a5b8b0a5e3753b))))))
(br 180
(br 177
(k 8 32 0x2ce9589291d44c5992318b6fcaf88691106c44d9b095a46378bf0a0a56a7867a2e20a48c4bd1918a57d6b08ba264349894f23e41c5f99b316a9892855a569d84152b50c2e41d4dd26a48c8b9131d24350b0b329c2dc688b92fe45c539a73826cccb95f2da2fca198b2b25aca785ba92434979311174644350b1aa4dca988f9d26188e92f1113a49596d0c941c8f8b711146468c465292565aca7a16216256648b92ca57cac9292629d9962aa16e83905252374e31112464c4db)
(br 149
(k 8 21 0x53c8e8bf1ae146918e920e20e928e310747c28c6a937366414b985195632459885a3a4c50d0d50b519686851a3a29e4c4b3119494a09231b623e71b2a23a4348c9315e43251310720a44cd110d1ae32c6893116650caa92322647c7488fa3238c53107246344988dd1961ba4994f1d24947184d9b62528c8de1c636c5f91f2265382f94113649436ca52c24a47191f07d2e41f50d10d35c4951326220e414899a246419648c71a3a4145dd0d11d44c65d432322264342ad0517a314839ae2329889e9051514348f9232321ba5288684b2764150b0b3196689310cf44d450cb1ae4c42b8bf1265c96a1a241c658e924a434318931c636c6f0e31b62fc8f91329c53432c8c91f50c5693b24a38c6d91353c5b)
(br 45
(br 148
(k 6 20 0x2ce192a19962326894120a48c4981eccb246504830c329c568a196633c30cbf09aa864bd2514547c50cd727638c42cdd)
(k 8 39 0x1ba67a264dc8c98b17a2225ac37899182558c517232448ce31555344449314e226b089da621ae8f9531d235497871a0e2be8b88ca0a1aea195b11d22241c4f97e13a24a8e9492be2fa9a8b9055a268c8bd2da4c44758b2a6276a6898ac2276828918a6a22a18ada6e2324dca1ad624697889a2e24a7188b9aa3a4c30c1a3272cc596529a47ca999b2d622eaf95525e56c5548ca86262474b996b2b65b4a48a13165f44093d25e648d511738c8399622222e4bcaaa864746e93723224cb589f20a35467a1a0d592330cb598b2a615caa8c919e52451a8a53c5e96d27a23e32d1714222e5f88f15a2465c8d50cb434ac82b5174c423d2f119474498ab1433a46e9070cb38cb704d99b4446490723e5b4c595329e32c9895b0b117e2228c93731653c6493d12689855937434b31191962e49a88ca3a122868cf22e3a4a090525e4ec838dd42c4c4db))
(br 133
(k 6 21 0x863144dc949962c4508bd16d33c6a89a96e2644346a9921728295511d48c5652f04a51932c9aa2e3a4a090712f4ec2dcdd)
(k 8 34 0x12344c9b2becd96d19253c9e89e9ba5249896126e47c6a92f2a61925549bab645c838518d593644ca992f19223ca79372625b49e8b91aa41c6e86b50c45d8b04d98627c6a91725e35d0d0c34a42464d8dd2a641cada0a26e47c918919115ac9789f20e8c89311724671869d1315b28c3794f11e3548b8e91ba29c2465190d33c4d84320a1aa718899611aa38c7490521a45d530e34a435d2f2ac1f4989b618a36c36c6aa46246a695f0e332497892848cc54448b96b25e4146a9863753b08694624c8b88729e10d25ed59374648e8d715633c356889312865b4ac8a9a3a2e69299b21a146af91f27a18aaa98b44c4453b11738c8385590d27a1fc6a96b25e4a4594a691f2a25249e92f2524d54310d41c5288e9c6648db32c4ec2aa27691a2262c8288f2528f8930cb2ccb58e31565249e92f0cb41c444e91ba2864c48ba320d68689d93136cb7)))))
(br 168
(br 109
(k 3 3 0x22e2229d931)
(br 81
(br 207
(k 7 28 0x17e48c42cb71663a456c748a54442dc95a862ac1ba67895a466b88fa0a1ba9d8a709b92514e53c689612a64359b28647cc58d511f4143455b23a246559291552e48c96b25e2468b90b1d2618435292864dc265251134ac44cd112b1dc53cd527625e50d5516641ccb16b22e44ce3)
(br 113
(k 2 3 0x2768b913)
(br 149
(k 4 8 0xb98a0a3a4948c9131922265f923)
(br 216
(k 5 17 0x5349b90b28641c5c92f24a2169486bad62229d892ac23547486193b22686886955232988dd)
(k 8 23 0x33c8c91d0cf35c598c517a3545394316e4c49d8c920a23a20a9d9412463545c8cb14142c5e8e930c50c648b318a2dc918d720a23a2326594d21a414c18bd1d26188623a6e84757328654c57d5b2822cc9196b2fc44c929431d22e48693b12350432d07143246828568e942c6e8ce2162462f5132da50c26cb91564c4688e909b29c4a54111d5ac42d4f12922648c648cb4ec6e89293b21a56c8c98b20e22665838923414444868e926a4150b1ba158a19131d2314538d720a2dc44ca0923222324828bd1d2618899172fc6e8b64288891913549445ce920e50c5550d1074ec48d411231373450511921a4d4828991d2858dd24444c8c9172464ec4955529e246a19410e95ac44d8b25e41c54c9d91725e41d051292464d4978e942c584a191113742cb68e90e960c46485aa65aca093b1921863450516b2224ec558b9216918fe37545)))))
(br 45
(br 237
(br 186
(k 7 23 0x10b2dc919131d2444628aa99b12653c6895b23e4dca688f2564bca190735c648a19ba2865390517e27659c8f9051ae5cc949373162e462d2329a21aa1888afe1aeb589d9aa2b67492f03ea328598623a434928bf28e324b59432aa4bc8f84751345c44d0732c50441cd525632ce3)
(k 8 34 0xcf1aa504568d10c62dc4195312641c918b31d219e6b8dd0dd21686841ccb29e9b86e8bd2465c89597e19e9d90515b11144c9d8b919642c6a8e930c41ce30a1a263a42dd191aa4a46e96512a4c48b93b21a55435d371924143d8a717e11144ca09172464ec978ab1723547485ca166182e5132864dc528991aa2266488ca0e1acaa9961ba41ce30342ac5c90d0f624c3789192f554a09592624ec5689929e2849588c96e33c688c51d241c6a886886966828c922e3744dc9d94e2fc50c8592b23e29e9b86b3122fcaa90732c41ce330432c74891a32156888a71772fc44c7b10e1966b8858dd17e48c6a8b914e2ac9b1132164993b20a23a56ca09cb1aa4ec4ecb72b245cbf8cb2165ac4652f1d26188b88ba867190a05aa4a8890b20e3a49889baaa17d42d0d0cb12942c9590d19d50c4953d2628c8978e93744bc9190b4144ac6593b38db1))
(k 8 24 0x679231923145b9311722cc4d8d111d5049d86791135c35cdd14e2222ccbf111216499050b916e2228990b25e32c7498627a4149a91d38c45c45d3123232432c95a3a56445d232824ec6b8dd20a2b6444858c92824ec8286aa462f449892ad61969798620a41ce32443147490d22233c24c899ae3446e90522e29c5f8ad9112464bcb590b1aa3a4c317d2223a49792510b474839961ba474e351413b2d6918e91aa889291965b48592b0d741c2468991f20e2e45596d5549e89d90b4344dd3110b1235ac8f96125e226a19074642dcdd11323a4d4e311f0ab48c7190b4144dc8f94d1aa4a48690520e51cb594325657c30d1713e2dc4997ecf89b888a26494869432163a430c49491a2650d190e92765b88e897a32494a18e91a235cb91132a645cbf10d1924653111d2264ec9190d4ac41ce30e3375b1))
(br 186
(k 6 20 0x222246678e926e41c6a8c51a21568b8c91ba414538bf125252344a69672e662c988d524620a8f8bf2fe3a4b58d725e618979352624949e90d12b4a4a696d12b56446495a3a2226b888a766586e91d252414e3)
(br 216
(k 8 19 0x28622e5c8d72b6658c32461ae9d861a82246558dd1231ae8288c93726a48ca08dd15a3a50b09b0ab35c658c9113264538bf4ac22ea18cb1867188c8c327641444c919ae222529351594ac749250929aa2943897223e4ac8993b2fa4346ea3a15944c9da62196144e32d44dc9d94309344c5986b2b60b7434678e942c2ac598c94ac4dc9589aa165545594329a3249d99625622ea18cb38c3111924a47491917222256ad89291d2323590511d2dc32c932a6246558678c31054346e8e942c48c869114ec3749b8c938c8518b2b620a9d96b0d62cc4148e92323245d0b10d24a3245f91d276658869232765588c8e917e35c9190d4ac6e845d4338c91)
(k 7 19 0x62c858b72d656c9d8a71362fc35c5997f25e4946a8e930c2be8592b2264745f8b723e2328b90732c32c958dd38c3a46e9231664dc44cd714f1bc8b90514e2fc4949b888a2642c749860a268c8f874afa29e9b86b20e5545553b32c354838ab26e4ac6e9c6068a092518626c658868c3564444919ae28248c6ead6256a786ba0a24a53d4308ea26538869052326886194f38c4649294f4c448c85a2e1563247190517e354988f62221928e90d4ec85))))))
(br 109
(k 3 6 0x22ea294a4948893b)
(br 186
(br 81
(k 8 28 0x4ac858e918a3746888e97e4c489848d0535c2dc858d520e4f49b91f24a35d4f12345c21a828c54ec314ab024a889ae918608bf2da8994f1322b48690b16e374378a09d217e8b8d133c5388292525e474445232525ac47caf92924a20a5c83d9a24d4b293114e3253b0c109b50d191130c54650b1373a4c30b395942c9a96d18b1d4628ad2921865c9611a235c9e91f26217c5086490b44c4acd517e2be464aa90b50c2568ea4a2be24a8891d4ec4748c8ad2d656cc196d27a594a694325235444494a2e4aca4ae641ccb15f20a374e3)
(br 177
(k 7 26 0x2cc9190521a33c33d1312b42cc589916a1bc4f8678f62fca788c8e92ac2ad170b720e42c7490d22233d6b12320c464599072c21ec6a8ad14a45c989111a2434898cf24c37467a762322b6898b328620c9d89b35c2cca71430b8a3e9d96b25e4c48e86090d4644350b11954c7498626e222748c92561928589bae216e838bf137216949612922865e4869552924f4b085f1424c49b91f20e4ac898a724a3451932c55452505226374e3)
(br 45
(br 237
(k 8 21 0x16e464918c90a54443a4cf14344c50cdd09da460f624d1335c2d485a0a2564646ba9e12b2dc6793b34447474a2e29c22e8e97e276444828a1a1a5b44351d13756498848d6b35c2dc7b13729c45cd39411366885b97e125464b090b44c5548e9055fc4ed2f086a3a6a8899113a4c309ba3a2be948888af91342d191134c429a85a862229285f17e284a388896e2166a889a3e5544748c9114bc3a430d0d22642cb591d45c2cd0732c2ac4d9252864d48992b1ba32ce3)
(br 162
(k 7 21 0x1052524649d92322233c33c234d744c44d431071bc50c41a161d233c990b524c44d4f11319e688a1a2e29c414bf11317f49491847d3b2dcb590d11142c5f92f1aa3a4c31352623128894d1aa4749b9672fa5cc7494924a2569490732c48c50d0520e374e3)
(k 8 23 0xb0a26222598b72a650cad88321a25e859170f64a45386488ca3a5549b996246828959132fc42c930ab4ec3148c93729e56c495132b242c5f8cb1255ac978979ae5b4a68d505f3a4c311328645c838dd38c444688889d22cc2cd4f0b743448cd71231bc33c9910b4a43a51714e21a584979291aa5acad850aa650c5b8831662266b9961ae226658f623a48d050cf1365f88990b24c3449b91714944c858cb0ab3a442c2e51346419289a626189d8d717e374619c60c88c92522635c9d892956246a08868de53c499170c5172858b597e29c474918d517a53486892afe2dc858e925e6184ad0d0d8a168c92525241c3251711d5646a86197e26241889a862aa23a8c9722226b99614345c828dd38c91)))
(k 7 18 0x19e166748899ae216498598d753c3a46f22e3546488698a1662dcd114e2fc26e6291321621a5c8b31322d668894ac221a6a8ab1133a46b888afe1ae9798618a50c7491120e5544450b16e2acbe844d3525250c9596125e4c45ca322226b8c197319744d3b32c4f48e90720a374e3))))
(br 177
(br 96
(k 8 23 0x4650b2225049b8c520e284868d50cb2fc29c4c91732444ca196d17e314b31d21562cc4c88698650c85a0a24a718dd0889ae30c868cb25e4ac838d51d21969486193b256828678c342c45ce30b30b91a2618e90c335c33ccb0cf2846a8659921965f88b9c6008dd0d70d748c2e50b18a3a435d130c332c4ec65913554196869313246a8898cb2fc45ce30b7374311fc474235111364d45b8c510d42c7189ba0e23a748858c341445c8588598632c5fa3219e41c888cb2623a49490b21a2168c85b8a53242dc8b90b41442c5e94d23a3a4719861585b9ba3c8444cf11942c9188396e2c45e8b31d22be5548ca1a21a5c84ecd1414538588bd19e32cd70b312333c378a724c6a889a2e11148c85885a1a524b092f126354ac93122e3a4c30cb2565f8839c616e6e8b612344c32d0b20e37474832d1343441cb914e35444cbf1131666b85fa2e414234b691d29a2328593b17a3a4c311738c61)
(k 8 22 0xe915f48d11123156828c918a3744151909796e4646ea161ba9d885a1a1ba8b89597e166538948ab2c25ac86868cb734e46426d432b68895321626e7492f1aa618b095527642c7492b29a2fe978b09aa232948bf11941ccb11322e4146e9c60b348c33cab0cf44c6a8831262fcad943068966264678599ae9594f07d42c42d3b0de29c3a48c8c914e4eccb0ab45c23248d1117a264ac94120a5fcb5865a6e4bc989531aa3a4c316b20e4146e9c6158a18b311f4348385ba3a33c4d54d10d494465231aa4bc464a495958447c8c94d24a948b58c324a7486592321629ca186297a4ec205070652cc9483e8ad35c494918cb53414c8f1235c4494d50c345c5cc53a1a29eb5a2218632c95a621074944951d38ca3))
(br 81
(k 7 21 0x95b224744652520e344979651aa5344ac4351d1ba35483ab223a494959172c44ec619235044653510512b464929071665cd611072d6b883754323a53492a5220e4a4e90ab19648c9b889a3250c858679d2226568d505f23c2450d0cb276539070cb2cc44c26d232fc26c919ae8889792b1ba56c6a8b722e9888392522e4ece3)
(br 45
(br 237
(k 8 24 0xab14332c598c516e48ca090533616e8586b8cb2264d86583619637867a9e15632d6b10b45c35c930d529c44cbf0cf4ec4d492971292504ac9292c23544dce92d64bc9d9861967185591921650432d2b1115546e86a8bf4dc42d5320a2261d267a4619648cd70ab2463d88990b24c4ad3b11f22e42c9b9232b2504a98ab0b74ec4356b10b4bc6a8e930c4ec659c606850c4d55b2165043d96b22e4ec9798641c474e918a3741948992920e23cd711d0c344c8b92b29c5f8af90b12550c53d372aa41ccb11738cc1)
(k 8 28 0x57c7490b19647c8396d20a4ac5988590722248d1913525635cc50b94ec4d4e30cf18645c5393b1c6318749231c65b81926596e24c6b90514e38c85a861862dcbf05b96b3368896d21615aa496126a4c4e387499e56442c8ca1a246498d50b332444cdd10b4a444d17091a2235483a0a24635c8991750c444a712b2fc4a48588cb4644497888aaa41ccb12520e7181a0b71665fc8f96b25e6192b20e374628e90b31866b86194e2fc4aca19372aa41ccb11738cc1))
(k 7 15 0xab48cad90b1265ac9d8a71362fc2228990b2da276a68e91aa4bcc311d2aa2ca9b91f2e61ac3253b29a4a48399626e5b48e8dd38c2dc898931372cc918559ae56c9d91714e2fc42c9d8b5a4a3547492f30c57c8c88fb464ec97888aaa4a4839962c25b48e8dd38c0d)))))))))
(br 162
(br 109
(k 6 26 0x82a2e1f49e94715a494a0973276444598e314327a23ca68b30d6354b98992821bc9d9370cb29a679254ac30c7f18a1860fa8c93618a4f89ba1a1869784349b554a990714326a4347197728e4bc5295325645d31)
(br 113
(k 7 25 0x2fa2755f2f29193b0c52768993d2ce2be4f53116b5b4b08928991aa26cb69612f22c4a88c126232c5093d4dc444b693150c2d44dcc52fe4950713126e9585ac4d88893a9288f142544b394f11a54c26d31256a08505314d441c32491a3a58495a920914945f5412620b4a6e2fcb894f2a688ada2ac9e943256585551252262469ea521aa20e9e8b8a3a828dd)
(br 101
(br 130
(k 8 32 0x45d2f10659cbf8c129e51cad9593060fa948c922224c62c97a1a46415e8cad623e59888aa610d09b29551232304b595911f444275292b613a9a89308d27a9582dd1f16645c5c8c126a24ca150c1114353b1665e4b58672b224c959ae25616e8fa9a12f29a8f8bba224d494ae22d64bd3710e23245cab12f2764444389b2d24dca69aa1ae1428c99e13b2945f94f1662c65ba0e20e2c62ccaf8c32a65c486ad656494a3a2325c48b8609872aa5a4ba94d19e6452b1492e24eca8a862a29793512b4a50b)
(br 131
(k 5 16 0x15520ca493d0e64c4ac91d26e68c518b32265344c8bf)
(br 140
(k 8 25 0x1a945c344b08635171c47491119d6249d2a2222928a1092a9e4ac649772a656ca89114744448bb5a14f304689912ca5dcb18c92a256c8888d2a6be86180ea6a4ad6d1134f445ca18d60e24449e85d1365f48e86b16658cb715f0a1a224e93d0d68f8445131312a646aaa23a5c85291106b33c50c8d2b46f53708ea56868928a98b6a268b8e92224dc5ac4951d61445d3518530c4a4959172da63c7498515a4983258d07730d4311128630c9d1114350b)
(k 8 33 0x2520cf0bba76be99512611442d2f15147cad88596e54c5c5432d4488a715318642c678871226a96d44555142264a68a513b18a33c859792b251c50885a5e6489293b45ca488ba7a27619289a3a149325350444c31a25e4479610fe26c8f92544c26ccf25e1aca893529e284b294d2b62dc346444c945c5c8d54c445c434992e661c6a94d24a544948a51a24d498a563a411d32e8898d4946497f17e21a9788f11d644b693d10d4ac42d4910b5445246b18718689892ac22226884746b3a45454f26217d4945653b17e614a797127a524b093128644c95aaa2c656ca19492f61ac989131662268ea3e25e4c48e94a14d42c74af211d30c868bf0e2284a793b2863448f9612a25249897212b5648886b28658c5653b2c21c44691f2e24f4989491d26a88593b4d537))))
(br 97
(br 116
(k 5 16 0xd51d2c25b46783b88316629cbd88b464a189ba6a26e9885c95f14e4c54113747c4d5531194a4a492f)
(br 106
(k 2 2 0x82917)
(br 136
(br 145
(k 7 17 0x5f85e94d4945ecada262b68b85fb1e1433147b1250bd2fcd70de23235c9f0d733c4952f1772fa4bca092932e5c4d59310c5464c4a3e1131ae628b712a5ecc78cf1369d89d9311132343145f13b1365b85b95b5f447d8918509d1ed2509d11a8c9a226e0f6c29172ac3149797716e26d0b)
(k 8 28 0x50c629ae614b98b72ce20cbb94729e29c3d83146b93e1a217aaaa862768686296e2dab382db1e5fc50c7b14329c5a52f29e1dc59a3e1a28b8bf25226e35c4ec8f8b72fe53cbb92f50c4591749421a6292f0f62cc9a8bf2f65ac8eaa64c414c8688b46435c3152f21c08b4ed1f20a5c48e93523253cc488728e4c4679a326c28e9294f26a1169489891d0fe9b85fa2e26e6b91f0aa9373153b0bf13a6788c95b3451316d24a4649a91715e4bcab0aa86157525e565375ac5292928624a4c87715e15e4a4ac8532e2435132764d44651d03f16a2bcc29632fa14c8c8bd314558559293244948c906232a08c78cf25ed3853c7126c26ca30c52dd0b))
(k 8 27 0x1ae8f91d13b2e46294620c5996b1362ac9294111d17a18aa094920a45c4952f14a4d50b10d554434c90a1a4a8c8b597e216678aa91944c1468991929a2cc97a5222e44d3118512506928647cbd19e4d4979461c445d4d13a1052344e9a233635c828b914a5c51d0d120c42c899661132823d97e4c52311718a42c4646297226cd68a8b3a4d450cd108b8d116626d25534b6885a76276b088594d4744150d12525221ac5a6216642c9da5e22ea996e0d156cb689b2ca5c4ac94925249427d0b09b23ea68571252465c93121a2325249493516e47ca997f11f44d1d10b21a97847d0529c6488c95629ab084ec8c9a242d1711721a614a4967156324898f622648c339771322c4bf9370be27c4985d282414494494bd20a6b8951255346891f16e20a86886a5e4c4649612ccc1))))
(br 107
(k 8 28 0x113032a465689f2da535111064bc9a8ab2822fcb114a47495860a1a4644644ecb3937106624bf8730d646459c7b44c2b4ab2a653c4692f33c1569790727a4a4a188f15e434889190c12229d8830fe2fd0505a87d13e5192f2e424a8990514148cbd04f97a246828990e2286979661564645c87113e4146792f22c2ac9198a16633c8f86f26a2345590717a1568c84ecd12223743086f23a41c458a729e5044e8bd1568290d11e4d89189d857a465692926a474a985055f11654c9d94f4442acb9088a4a4a4a78dd2925649a8b90ad4654309ba4a97821cbd25e8389a90611115e8c92610713227c57a4a44cac89323213e3f8bba3a4343896620e82891853d2514f464bd2924742f43f8961bc1bc8f19e2463d89d9023142c50d1722841ccdd0b141444c9310720a464678dd26a1bc5a8810f62e49f0b120c23ca53050b)
(br 83
(k 4 11 0x19222c5e86b1322ac9b8a51364ed13)
(br 103
(k 7 28 0x17e04da629292911a4d52328232411a89a321d2a98a992b53c48c89a6e24c4946b0bf1ec978464e916e5049791729448caf1234ec45d0d12328453c9d9171925045a92314a8588b895a4642d1d11337442c8b12341444cab)
(br 134
(k 4 10 0x10519237416ea1a323452b24a44c98937)
(k 8 38 0x17a324958b72fc4f92f23e1410b34950b142544b896122221c9e93126a3248f89f22e4bc2565ba86264c526e0bf19414616e59a3a4c44185b96263ca996b2e2888488e24a42dd1711124c37826c9d25215c379170f627c8b0b116e5a8598c517a44c3298222444c9514217e2f4ad1321664380e289a225785f88b3245dc97a169182bd252ac2625f9aa15e11d2fc5ea0e828a504ad191428597110e554b08a4a5e20e52885a8627c5893d1aa47caf937083a1641523050d0b28248ca3a329493111912517e22c478ad2f4a990510b50c608870bf27c50c9325e4c41acd510b2bc528b145c898b52e40889050e25196e20a2e54d25e29abe89924a2b44ea464dc5784da26688445311074745a8ab1720be8985ea162325dcb397f1622645295f22647c889312bc2dcc125e4f49a8859414a46a9d2123171444829a328ca996735e63c579351254acb096b25e22c5585290b2d4569291929d842d1d11d3a4dd)))))))))
(br 69
(br 12
(k 8 27 0x628d1252276868444c316e8f8e921616683857a5615636d170444c347c928a51d2bb86d8c348c444c9061a9e4acbf1c617e41cb91171c626e868db1929885e9412b6234aa9071a23148693d31641430d111922fc2b4869964dc42ccf1562b66d9532468c8499432b233c868a11434145f93d3162529d8ac90d4ac50c9daee1668f93120e38cd70b30b742c9188297e29c42d071aa23e4accb0cb2227182cc85a5638c8f47432c8c9432c218c3889b1a235c1a2659862cc4c8b921a494444b10e32b45588c8ab23a252928c92f42ac8f15f42c838e944c3a4dd)
(br 109
(k 5 16 0x6590526a41c3188315660c9189d96e314a986298638c47931)
(br 90
(br 87
(br 21
(k 6 18 0x3146a91f25e264c30992cc748b709d98616eac93119221a3251323a232528d132c2dc8f172186444408b124c32ccf1132ac44cd710d2322dc748cf42c32ce3)
(br 186
(k 7 34 0x4ac7490d2221869d9230c311a434b693144c2cc4ecc313637491a3a1663a4930e91ae8584f97220a4444794319218c4d90b10e54c4989f20e2641968696e284568d52562c45e8e91a22166b89d90b33c918b91ba21a3545897e2183b8ac98a3744a8b92ac4948c90d0bd474839111ba2269b9051564ec9190b0dd33c33c859ae2d85688b91920a474cb1d229c688cf1ba19e414d70ab2e444cbf1b441ce3)
(k 8 36 0x2225f986314286a78218c34ec9891d0a622247464a2641ccb02e986314648bd25e598474868991aa41ccb16e3449493b166368354bf48c32ccf0b31d2374930c538c44c748e318c44c719561aa44c718b326c434748ad42c44c679ae0fa2dc8594d13218c748dd1a252832cd52e44dc4ed1f27a2f4529311922646a8a123a2b4838530cb20e4946d24623c538b91262cc4d90b19e3442ccd710d166958dd1d208f43464941222344508b946418a4795619616932d1117223c5589b1262c4858c91d23745690744c0386194f15344c434b72825649888c9922169b86197e2166786593b2168e88584199e6b8b91ba0d530d2312b2ac430cb38db1)))
(br 207
(br 51
(k 6 18 0x4bcc30889534bcd71ba41c23c6ea260de828858c34742be61a461964bd3b0cb2dc3245b8b347c4f8445131665f86b8d11ba6789a9c61924747189f1664bd31)
(k 8 35 0x8f98644c41953142344568e920e3545c8b312618c1788696e21c8589b0b723c6e874a462ac26ca713e0ca3545c9592fc2dd3111d26a414e3061996354498a51d241c858b710e26c6e8868b92cc2dc8f1561365389f0b307130c5897e16e988989c6ba8324cb2860c34353b11d2dc8388725642c4d85b91e3743a5231561365393113e226196618b32fc2c4e36c450c978cb20a2b4839ae24a3244f8e921a2c45b9051134ec5588589921a45c8e923156354749861aa2cd3114d1d25648e8dd19221c98a5222635d1911d26a7188891923a38ca50c31963a4b91b44ac4accb1a2374cf0b91665646a98b2b64bc438a513e29c5592b12f2566b8978dd1d285861a4624a5b86192320a42c6ea3a11d30d3b10b33c264ac88f0ae1bc9e89b2564bc8b8a520a324838b71aa21c678b923a6588e9c619e2dc718b34c45b))
(k 7 22 0x224bd2322cc6890d20e45c588cf13b32c6a8899922868286b9135546e9230e91965b86a91720e54c918b34c41668997e2224348c93115f44c4949928248c32cbf2a62465b89da0a15c558b084c9564dcc50979ae8588e97221a2e4d51593a4c30c511a26ce3)))
(br 54
(br 87
(k 6 26 0x8589923e434838530f62dca09310e208111948cb72625c82dcc530c1ed131aa2c4538a11d220a6886b99e3246e8598c32fc10d4ed0523235c899352b24ac989251052fc29489a3a2768386a9726588991120e48ce3)
(br 57
(k 7 20 0x6a96e48c414c31a233c464e922635c35c468b72f42c4a111332445c24d1320e4145c97e2166e88c8b72ac32c6a8a520e7186e8d11d229c898e31563185e8c91c6628678cb1aa2fc9891d24644c598e326c4149b8bd2463a4678c50e927642c9198620a2cc9b0b7374898e3105186374678e31a26b8598cb29c29c898b32ac32ca10c319e2dc6e9921c632c678c32fc2b)
(br 207
(k 8 26 0xb917e2dc919591ae2f4978649664144949192f1d261818638a2638d1d0d71c62dcab0dd25e27d0b10515630d3b10b2763a46e99e17226e6b92f1d24c4688c511d41c1ad170c332c054b11aa1662c50d0d716e32d050b128421c6299221630c9f1ba1d230ccf0d729c2dc6192320e534599052fc35c568d516e558b691d20e4c4e30344ec2cd1323a5048b847a1632450888919111324cb1c62265581bcc32266b8948b7262474509172aa8686b9ba1a242c718d51968286594e22e30c9f12b2163748b99e12630c4f88f19e23e5b9071665f8b61252226b8e920e45c9d8d52aa24a659311252dc2c50d1194742dc68a820d12c45ea0a1625086193e37430c7499e18a33c619921ae538658b320a5f886891a323748995620e3546593138c25)
(br 21
(k 6 18 0xb90d120a6191d11d2cc5089193624a172619ae22e9885e8d72168c859a9e11f4dd130d719e4148f1130d730c679561ae6e8628dd3242b45b8cf2b623c959071962cc648d520a5f8888ad20e48ce3)
(k 8 26 0x1864348b91311d3748286a90738c3789b9961ae2fc6591e22635c6590557c17e8995b1062cc3790709635c97a9e11e3245b89f42c2e45b8c321a3753b10b1d22ac478dd29e678b68c521a5e47496b20a3449e852a6a2268b888a9e21a9889da8221a8e88291d2fc41c4dd0d2e442c42d232b233ca7861a82475251052162e4a10c322638c8695623a4ec989921d26e84c42e465a3a5b8bf13e35c5590519e8c81a20e4dc828c322618674882a1a45c6a8dd1231d26789186ba263a4a08d520e8885994213b30c919131ba55861917314538618b721a414cb113196648658c338c32c6189f16e2cc838cf2fc5b0cb186232749112762846785e9ae1862c50d0659728e8528cb21635453a0a11335c6189f19e558749ba19e30cc90cb1863548297e1aa50c8892338c25)))))
(br 66
(br 207
(k 8 24 0x558bf1363742fcc31d247c8b8cb20e25e829230bf1ae30c6e90744c26c898d71ba988658c538c4646292f20e11c588d516e5c8828ab22630d3b0e91a24c48691720e354648c50de38c8f86299627c6e87195a16638ca709b1665f89196e2aa3545e8dd14a2ac8c8b72e420a658c34ec070e91721965b8a115a42c718b10e32ac5380fd2f23e598828cb1c62dc8f0e9262434cf0d71c64f85886a98650c648b311e5f85b9ba21891847a1611e89889a1a2c49d92b20e45c748d51a2284345050e933c314c914e23a186888b720e354ac97e2269888b88ba1a44c8e8a715a6585b9ba1ae254a18dd38c5b)
(br 113
(k 3 4 0xa5324618dd)
(br 39
(k 6 16 0x1431d21d2958c51a244c508d519e19e6589da0a22633d230cf32435cdd0cf1665f89d94315644c6488897e09b20455a46354c3)
(k 8 29 0xb718619e8e8cb22e4142569b91f4ec4ad3110b44c4bc6791f48c2226299216e6e8618cb19e47483905246354bf06f05e9665c8cb19e4dc2f9130a097a33cd708f19e29c6b9052864d86b9ba16e6489190719633cbf1371ae17e8993b12f4146796b1112269188990d62c2cd0b0bf354559861586b861a222766592b21637430c858d11ba868858cb22e678889d22da23a8b96126243483a4a15f30cd794f11e42c8f8dd44c50c749071a2414a78dd11920e6589d8dd17e868978e91ba41d0b0c918642c6e90744c0713711d30c558559ae1a4528898ae13e3e9310659ae4789b9361d26a8919072aa5c88e9ba12b2fc858cf20a3750d0ac67062a6e584c595323e2cc9492323a4ec5fd0d26224a898e920e1d28b8a1123414a78d519e19e414d108132435cdd14e23a24c4753113e414839771aa3746797e1924742951320e414538ad32c5b))))
(br 87
(k 8 25 0x509ae5cc6a8ab2461aa618b30cb324678dd1232fc1968b90b1ae37483a561922b483a261ba748839c618615a9d9712462ac4790b14e3a46b86491d26a8988988c9964389a9c68883248c89b90d44c8392b1422e46a99642c2f4d70d72ac32ca713723a50d2510b50441d230a121a678e910712530c598d52fc3a4dd11120e71b62216414918c317a314598c919e2465f89890b29e4ec6b9074ac748e313720e4948c8b314a53c858e31d28888691124638c9a91d22e32482ab22324dcc58ad1d254c919071c65848689b44c3a4dd5d423a6585ba3227c508b117a5048589b11935c678e921a19e2dcab0cb4143a4dd24624a41c6a87b1965f86588698a3544c8b72163a45598617e32c6a92338c2b0b719e374d1)
(br 57
(k 6 17 0x5ca16232658b3222414294e326e33c4753b15622253c20d3b11732cb592f18b4946a90b1c63a4c30e32764382ccb117a42c55a260bf16e3551d2222f45094d216648749ba28642c30cb913e344678e314241cd7)
(br 207
(br 51
(k 6 14 0x16e35c829230cb33c2f8870ad1ba44d0b0cf15644d3b0d71965c89f0b32fc2266592f1322f4678ab0f63547489f30c30c8e89f23e374e3)
(br 45
(k 8 26 0x19617232cc31662168e87495629c30c9f11d33c438a18c335c42cdd12b2fc444658b328624c6485e95a2ac7490744c314748d122e41c5692b14e226558b311132c67867a461865b889aee22646531123232508889172fc648a78d74143a4dd11120e4348290b1ba8eb6221a44c6e8d125e33c83a7629e5c46b8ab1ba718a192312344c838e926245c2b50d2aa2c46a8a120a21a6892b1923744148c8c92462dccf14e1865f8868b917e1bc538ad16e3144d88732c30c8b91138d75)
(k 8 23 0xcb14a4749191304da763a4a991330c558a713e1d2678dd0c322241c4f8b715a354355232fc4ac8984ca863745690735c286889071ba414e312517e41c439170e348ca08b721633c30ce91115549d8ab0cb434435051130a214a8e93146423ca19131c641cd70e937426c438d714a464648c528448c928e923268b620c530c748d117a2b447cb90b92843a52315629c4f87499e37445c898c320a1aa9197e13223c658ad0e2314839ae20e32c8b91138d75)))
(k 7 16 0x25642c918839231965c9372762161f474a8214a6486597e38c38c658c92762ac8690b44c4ec858d141444c44d1d2624ec4f8bd14a2465c90b1aa2267483a5372ac7198617243455850a164ac989130b91c43d8bf1112b47190735c3a4dd)))))))))
(br 57
(br 110
(k 3 6 0x33d0d2264148e8e3)
(br 130
(k 6 16 0x8f91128638c918919b62ac53d190c342c42c3449ba4638cd70d126aac85e91f27658c538b32c25247187d1955f4aca521961968b8ab23223c83859a165ac6da1a2321469193617e434294e32164651d)
(br 140
(k 7 24 0x163246618ad31626c2525b9b32c6504ad91119233c2f47498627c91a161662ac524ad26e28c478cb35ca991f12541c2ac5ca3a07d29e29e6ba1629cad9851a29593d065a3a19e929552865c433d1126e345131651724dc598c331648c4d95b20e98847d432564dc6b895a624f483a1a256494db)
(k 8 30 0x57d1703553d32467a3a2e48f8c529a3a46b8b311322e3a4a68d74444ad0711350c3a5410a197e61864b162268685f93622e3a52f09a9924950b0c52565587195f2aa1c6899292162f4678ad17230c8f90d4ec564c79732823145794714e5fcaf96329e4bc9a91f10b54c28c978cb4ec26a619d21d2528bf0cf17e5b4d793d44c4353120e32444ce314f1c62fc9d8c920e4352b4dc4ec6190d2624acdb0d5107125524aa8d526a8593b11333c619311b62268b86191f17e41c50c5352535c8996b22e4742fcd52a629511046a224749a9c61372225cc4694135ca191f2562dc989172fa2fc71a5224a74a4624a19e9190d27641cd1))))
(br 81
(br 72
(br 51
(k 6 17 0x2ad2523e3a49888fa0a36c4ec82a1a2ee4c5191721964ec8690518621d170cf256a786b9c61868588892523211a618b916238c508ab08d32442d0d44c4449292b2462568592f20a41c71a3a20a434dd)
(br 45
(k 7 26 0x18a35c6786199619e898bd1372ac9e92b1a23a4598b713b4bc989071c636c8b8c90cb1c62ac3e8d519e4351d111113494558db2a62f48391d1022e4858d548c2e44bc9b8b911d4f4cb1d24c4568d1166196838619ae15330d0d1b68c830cd71423245591711e1745991d0d1434838e31b62c45e90b41438cdd0c30c3464464bd08132426d1f0bd1dc38c931aa27c838b718a2ccbf)
(k 8 30 0x324495230b942c9d9071d238c4647192344433c4c8d114e2cc718cb1022e414c8f21a89885a0a09933c829ae36c11a888e909b46433d0b25e45c8288fa1a3241ec868d52fc4bcdb0d727c5598620a434dd0c325e1ec9e8812562e48595325243432cd5092a468b8a50c325e9d85fa621aa5085f8cb474558888d7216a090710b20e648889d220e0ee41d0b1d223a888ab11d32c5953108ea2e494538d12829589895a186868559ae8c818668a7642d0511d3743745693138c4bc989b61888c8cb19e3a48891d16606b2fcb9085a4a16688a6e2226a865a1a1865588e90b2dc2229ba7625647c8392f0c3344478a515633d410c34144145293d15a2c4679ae16e718a09ba36c85)))
(br 177
(br 66
(k 7 25 0x48cd723e42c829190de474264a514e26c3e8b31723545e8c51ba32419e898b320e3244f97e2268b85c93127653ca188ca163746a96e0c94449291925254c35d2314f4745e8a71372e4988e9123192415171172fcc30dd14e718db)
(br 63
(br 30
(k 7 26 0x9b89b9aa48c354bf1a25048c8a71322f4748c513e2cc8387496222e5b8ab19223a528529c60fa26c8c8a51a253d0512b16238c5c91935c6d84650b23a5043d8a71ae2fc9b84b2622169191727654c4f8869b62acc30d71c642cdd)
(k 8 25 0x2824648f8b122e48c748c520e44c598558812dc6a8619b6324294e30b92fc1f4868e335c30c4c8891022c47491a1b65e8858bf09b33c658ab1924143a4a509b38c2c48286313e6b86589f22e618619b60685c85598648c748c520e2cca18a18b31425b8c91aa0fa5f85c87d15a6b8569c621a474718ab14a2dc5c9052160fa6584f8e31626b84d90b1d22acc303430cdb10c4acdd1130961ac4f8c910e4ec4d8d50f62941f50b10b2e41dcab0dd2dc13642c7722e27c6b8ab1623a4c30919ae2aa658bf2322f4598c90cb2ac5286e96e21627ca991730c2b0c521633ca19131a23a4538b30cf07730c688b332c4acab0ad21a44c6e90735c4311323a32c8289b38c6d96a24a4748690711d444378d114e2268b92f06b2565b9430dd42c48d050d74ec55826d0b12b33c598a71ae324cb09a8cf42c8b9613164bc9b93b15654c4f9862522946b89b1ba718434c336c31))
(br 45
(k 7 27 0x46871172374598829363a48c94f1254ac32d1d18a50c5249786329a54ca394313248ca089f1923748390542c41c8291123e48c6f12b2524147494311f3746896e24a9886e93722242ca18b343435c48d112569d8a711d45c33c50c979964d4a688c9a22229189a98a2f48e89793724647c329723a498886a2e54c4eca730c25632c6b89b47caf9c60cf21a898b71925345989f1ae30c829072fc4ecdb)
(k 8 32 0x494868d529a54c748bd22e2fc5289f33c628b316e38c97888a7636c2fd191922ac3449793b1d236cc313b22e42d410659074ec6d94f24642c71a0a21a26c629312322cca78bf11e33ca191325638cd70cb186434568d527a3a4598d72e44149a9ba19657c9594f13e5fc599131c61c644cbf11723c41d2f12333c6ea3a21a32c665373062f45396b2824bc6e9251d21868c90722e53c958658cf44c6289196e2cc32cab16b12544c1968f9074ec95862a2eb686b9c619e30c9d8b71362cc958e91c63755909b1ae30c6a93b21a9886592b2462ac718c31ba8e88c9051922c45e8b727641c8689d9362b46ea160a730cdb11f06335c204c319e2ac958bd1aa3a45b8dd23a36c2d4e32944ac658d12764c45a91f15f48c868bf27a4dc838dd2263a4598d72e43d))))
(br 207
(k 7 22 0x21a1864350b1d236c4dc979292be2948395524623c598a7a3e8886d8b945c47c8390d2fc6484ec528772da2cd1f21648c6da0a0bd19233d4f222414bb8c31b68c88b9c624609950d111662b4718cf2624ac8390d35c464948e906795a928678c34344ad6d1192942f53d0cf4c445ce310b0cf5548f1928982dd0d20a6e88c96b26a54c8f8c92222dc9894d1aa232859410c94ec4ed0525e1132ac56cd51724c5230b941c414e314d3751d)
(br 12
(br 66
(br 109
(k 1 0 0x0)
(br 30
(k 8 27 0x354658cf1564745288e95f2dc4ed050bf17a21a628d51722ac6591d0de42c4752f13e3a4c30a738c2c44dcab11e2cc5c90d25638cd710511d504dd17d0c3474b68ab1424f4ac8829ae2b4888cf24a2f4434c51d21969590716620e9885c95f1a22ccb70a532435ce30b322e5f88695526a4c44d93d24a42c464cb0994ac4a4d114e3a483a261d26eb0e17a1323e8d525e2944a4e920e4ec888c90b319e3a48709b41450c9190510d3444757d1054bc315112163a4c30a738c4dc9d86511e2e4868b325638cd70a7375a5)
(k 8 20 0xd50b134455844cad32c5c85f97a32427cb318a23a2e474a1623a2e4b71050cb4348891924a2226a90b1d217e314bd0b92acc316b37445ce30d72b2434a796d1232ac4eccb25642c598b91d227a35d1910710532c858c319e2fd1d05fa2e48d310c938c4ac40888a6e294858e923a2cc32cb90cf35c33c8f0cf2ac71867a1a898a788ea826e8560d135c838d51d226c4c8b9166374648bd18a22e33c6597e2163786594e21a2e4858dd1565b8344810b135c628571560ca658a50951f4314bd1aa21a5c90b1313a4c30a738c5b)))
(br 51
(k 7 22 0x32c234bf14e2cc33cb11aa3145c8bd16e42c6e90707d3a4494678de29e6886885599e3a51710b19e29c6592514f464689174344ec5591d13b42ca0a0a22629c5693122e21c4d9c636c32c2f93713126c8289ba1a29e9d87b1561ae2b68ca5e1bc2fc9f1b642cc3)
(br 45
(k 7 31 0x11326e9290d12b53cb68930f62466289f13219e688a7111504528a117a3545989b9d22dc3a5171254c42dd071c618638cc913726221a42d1d22623c44c8e8c917a27ccf0c32866ba321860ca6b8ab14e2cc6594f282354b690b1c62f5050e91c635c539ba22245c204bd15330c5689523e314648d516e27c599072fc53cdb)
(br 30
(k 8 24 0x49423c74a2226c3a50b20e2cc658e30953245846a9372842b471aaa16633c6b8c31965b49b89b0b74f4a1a3218626e6b8cb13e1ec5995f16e8685590d13b32c858b31c68288c92b2aa38caf90526a26cbf0e921638cdd06a97e2cc5b88ea823245293b15619e6b8dd0a1a268686893b4142cca708891920a678c516624c558b924a29c6a8c932c4944dd0d23a41448d190de2ac4f865a163a4c30ab23a2946e9c6bd89b93136c44c44c5f9962165b89914e314598b11d241c4dca192f4445588ea824ec21cc913b414474e31b623a29c9d90517a4641950b306504749311b6618444c32324148692b16638c839ae1c644c749bab488e89b11942c9d885a0e56474859a2214a434658bf1922ad1313b414294e311136c314868cb2762aca08c920a0fa8c886a16262748869b6618444810bf4345c88f15624a9789f20e156718b32566b8858a7375a5)
(k 7 24 0x10b04d97e48c9b90b20e26468a263a4628b70d12945389d91d14a658e31561962dc32c6f14e344b90a532448c598874146d86890d11d32c32d3b1921a28288ea32196858e90a736c5598624a444828c5232136868b911e2aca78b310d4aca19071c66b85591321638cdd)))))
(k 8 31 0x42c8389ba1a2fc6793522221a9d8db092a6e5049189d9722fc554c510d4c46d8e930c6485285e8c922233c6da9e8c845cc32fe51c9786b1065acc58872a6284558cf29e42c599072462dc6d8a717e4644da0a111294bf9c626e4a44383ea46186aa8a517242c538b3061917434cb0cb2ac4c56d15510b4a5191174f430cc91c68988c93b14d4448992515a24a2ad6d11f0ee8689aa622468386791e2cc2ace329e19e958b935c44c7190537419e9593d26a4c4a98d529a4bc8f889a165049d90713b414c185c84f95620e5b8b312b2fc988cf1aa9189e9c63751d)))))
(br 177
(br 66
(k 7 25 0xd7494b593d252559131661722ccb7262354304e90b329c6888ca2e4346488691d2fc9d905137252434749252321a2378d514e6588891718a2daa1899094a228694d14d494434bf10d32c5c91d11911935c86a162524945c96e21a414d512326ea988c9373a44653130c4a45691d38c38c7492f37429cdb)
(br 96
(br 33
(k 6 19 0x9ba2636c859531aa1865586da7638c3a4889194a43a48c9074c42f5170cb41409a6b85726235447a9a2325c89d9251c64c46da7a2524dca18bf20a45c6d8c52164650d0cb1134645b8bf19e2cc628e34742fcdd)
(br 72
(k 6 23 0xcb44c54d0b1662849890516e3442b8e911345c629071b612a35c628a71a24148b8ad1b64789b93b2164649892520e44d0d1aa186354b9067a265f8889c62d8dd)
(br 45
(k 7 20 0x12526e26e4956d2823544d4e312f2864ec858c92824dca494d4a44a44a5372565348b9254344345056d4145b4868db4f44446b9131d238d5908d1551f44092921a8c88b88ca222229a94d0d7414508889aa232948d11d252894867a1a41c9d8d51b6988b690d10d354748b317e5c889865a162dc678bf22e31471a3a1563a4dd)
(k 8 24 0x2aad686a8958fa8694725e42c8b86da461aabe85997a5349e89e9255b45b5411922da23e8699517a828958859ae23c5f9131c62c474ab217e36c8989f1ae2f51912b23242c6d8931aa2ac898e909538ca512921a4ec6a8db4c45f442d0d27a3a4b6972186196858b71662fc41d1310533c9a8c50c938c58a3a1566e83290d16e33c2ccc30cb0ec478d509f22e5c8659ae2b20ec9587726c44cbf11d38c6d8658b30bd35c8687d26232432d1d0c92fc6a8839c61c68b87196e2626d84f8b31d23448b8db1aa38cc308698635c528bf2562cc9e91315a5c80210e26c598bf1720fa5b8a509b23a71885a0a1261947189f1721f45e9ae36c54c4f8631664c48b92317a3a46d8e330c0d0ab3747f))))
(br 21
(k 8 28 0x33c33c85a4a4f46889a9d241c6288116e1ae5c94f26245c95885a1a19e6a8dd0b347442cc912950c42d3b0b32fc345050b51924ac9e889a6e47c5b90714e354ac93112926a4bc325432564c49b91f53c5549ba1a14724c6f0c926441d0512b4ec5544ed053442dcbf32c4dc2acd71114345c8d522e2fc314b71a246423250cc28bf23e1d9962464bcb31492324dd531174c442c9b9d26189d9112264ac8b95f282374e30811964ac868ab0c353c7190711e4c4db)
(br 6
(k 7 27 0x21612f4444450b11e47ca19071066b88896624c9d90d1ba16e314898b3474374c90b329c2ccbf0d14142fc9b8a1a1a24a6a8992d62aca98949173a48e886a1627647ca18a9a465245c9312326b9860c30ec5595b2f22cc3b97f2be5ac478cf29e44c5c89da1641c2768fa3a4c47489b913494614899431434351903b99e5f8aa90721a4652b32c2ac5f89ba2245ca084c929414958dd38c4ecbf92f25633c435311c623cdb)
(br 54
(br 45
(k 7 28 0x9296d26e2348f8c51862646889ba1a1966a8b722e5349e93113d3a45091d2822224a48694123a8c8858d719683898929143464c90ab26e4ec85a0a21a474dd10519630cbf10520e444949c612f30c6590724a23cb68a52324c4db)
(k 8 26 0x1326b8b720e24a748a12ca4f49d91d0c32fc44cc90d526e8688e9ba13642c86a0a10542c5b91d26e2fc86a3228625e8c91f22659c95889a3a0c944c85aa61924448690533c47d3b26219223a6a8a541c46442c828c90462fc89ad21aa839311661d99622641c888dd1ae414e304c9864c4838cb2326d8948ab20e4748988e94d2c2314c928624a88871a822fa9b892ada1c636d3d11f15a495551253a4584a11371b68688588698621a658e322236d0505c9ae2cc45cbf12532c4746494e3449890d1b68c8718e937425065a224d4a693d0cb474678a714d494b08889aa3a43a5310e926435c74a522222569ba1a2466886588ca1682874a821568b86a91319245cbf1110d1414b595f1924744350b2823a4c30b71d26e89a93123a4a46e9c627630c6591936c31))
(br 24
(br 63
(k 6 18 0x43442c5e9ae45c3a53114a166558e30b95f46d882894a22494558632165ac68865a321965f4b71d238c464db30c464869054f432c4950d1d24649e8e344c30c85865a7644c678889c620ea0a3a23e3a4dd)
(k 8 21 0x44c495590e930ca793b11a24ab686a96d55444c7197e16d10482a1a22648c655552da2fc4350527a3146d8e31f41a4c90d52a6564948e91c6a086a8e323e2aa888e92945f48692527a8c8a692927a2845593b1554342f51914a5c88395f1b6554649194c43249183da164149d8e3222166a0865a5e8e8749ba2224149493710b494415611aa23a5c8949d223a988a98478fa474989370ab2e5190c545c4dc8994322e47d0d0ab4ec47497886a164ec5c93122e3547498616e32c6197e1864ec529b623a57c9b91311d324e310b1d26e8b622248c9e9311114944448d17244c5352917d42c4951d1051aa86889a2e23a41486a3227a4348e91915a508928b30d530c7197e11930c6293d19ea085992910b4945586f1862646a97a1d26e8888e329a1745e8dd32491))
(br 90
(k 8 27 0x4d88716618c688b117a314a19231d22fc4f9170d52e45b8a50cb35c50c42d3b1561ec4d8b30b33a4c30d73741f4e30d72161ae618c52863446e8e912629c59867a261724752b0931865f8a18e921a474474c909546450cd71553445986ba0a30c4ac61a766588291d38c430d7094a1a4951329a50c9e91f13e21697907143414445231194743a4b91aa45c50c9196e2269887492626e9d8a690d0cb42c5e8e926245c9d98619e6e85b858a265f8589c62d8db)
(br 18
(k 8 23 0x22e44c988ad2fa27a9a9110ad5944c47191a4a4648839172225051d11124ab688b8db2d632d4d088ada495550d52223250b16d27a5089b8db4345249e91d25243505091a0a3a4d111d1722b43e8bd2aa4f49b9052c224a948db21a8c8749ba24a42c4ed1f092ab291882a2e1563549b8d11d238cc30db43442c9d8d72844a5131291aa45cbf10d11f5b49793527aaa87199211738c858d12223a4a51372c24ac6d9530e930c9490d46444c8390d0c3464b916d0d5434a68bf2aa3248ca6222633c9190d20a42c6193b1c68e8a18e93745b)
(k 8 23 0x10b15648c678e92261966b8bf113123464748ab2764bc931110a72acb30b319635c678c30ee4d86591320e4352b082a7a7188c92336c38c8e9193244dc838e321a4646da621d26e89b9231d21aa859071375b45b48ea3224a2328e94117433c5f5231d24747d1112326d87490b20eb2891a2e2269e8918db216a686da1a24644cbf0cb21a4748c8d717e2cca111d292464c909b28642c6da0a23a6e8a19112824a48b93138c43095a822fa9b9292924c48e8d128623a898e911d24ab68478b72aa41c6593712a3a456a321b644c5f5374d444d3d11120e464c912324a3546d8c919650d4d11d0d130c6da0a1a232c6d868a32868828cb18645cbf11d37444c8e91138c5b)))))))))
(br 189
(k 8 29 0xe9226226678d11923748e8c50c941c54c5991d2e65849e93b0ab18a1f449a2216a8991f262434474cf2fe20c4783d93650c838d135c34474a2e29c48c679252523246a89f22e0f6498b70d65f868859a168281826ba4a2644d95320a4345396109b50c35d3b2fe3145f89d96e1ec988a189da52585131372462acac817a6ba6e9289ba1a13731486a7629a94a222166a8e930c2169b92b14324a3445392b1325b51309ba529d93d14f4bc42cb711329454d0723e26a649592623a45a455929474474afa2e2aa2226b93120e2da4951312b434235430cf226568a1a7a8c8978c307d2b64dc2051747ca6894a1a41cac91d414cb11727626ea09052326d8445411134d42d53114e30cb689ea2e2764d48ba0a20e4f4538cb4742544c5174a445c94a56374e3)
(br 45
(br 237
(k 8 23 0x2ee6b867a3a3750b23e111474b310b166868419324c42ad3b0434cf18a558dd28647c4d9190992cc838c944c4346e98f23e4bc6290716635d4f0e9166688688e945c538a98b3111474bf107166828a195526e47ca68aaada5045b92f14345c48d311925dc44c9492f2ca45c86a3224ac589b95941444c5c92947435c435291235344a54126a5249891d25e3545ca762864dcc28a1a1a3a44d867a262bc8ba16618a194d2e64f4a3810aaca4a4d48292f2322cd3729e21695895a3e41c98842d1945c45d5f23a222216aa8bf19245c9e8d090d23e5f488a3a41d1332c2bc414c31234c48c88f29e6d8a988fa464ac9491713b22e82891a3a374e3)
(br 87
(br 96
(k 6 18 0x3745c8e908f35c688b314e2762cc5b98623230c284c924a3144d9310c968cc49550c950c5c90711d414cb0cb2fc4ecdb18b25648ce3)
(br 109
(k 1 1 0x12b)
(br 186
(k 6 18 0x45c6b86295633c4c8e91ba344598a70b71d2314c30c32fc4dc948d529a4f49a8a1a1a3a488885a3a232a989b9115644acd7143414324b30c32fccb12b246414e3)
(k 8 24 0x18a22641c828da156678c91aa5048b8a1132374748b305596e2243e8932e4688a717e14e344598bf2166189290d1ae2aca493529a2e49e8d52623a44ad1d22e23a828928c92524148e85117229d190c32cc354bf32c41c9d851162718858ab19e31437937192414a09171323a46e864966344538748d130c4148c94d2623a4959250c34744bd071056245c89583ba86aa8b332c32c618d52fc48c959c61882dcb915a45c748c51a22cc538748d130c2ccc912f0c950c928b31d2474868ab32c6e86597e0d526e658d72462cc6e8bf1d2958e32442dc558cf192156629171323a4538d116628619e9b9071aa2dc9791f31e21a3549aa562328b94d17d3248e8b332c32c9794d0f64c49196b14e54c598991a24ec6a8e930c6e8658c31aa5f89d92b38c25))))
(k 8 33 0x4ad25132222598e926226e35d130b343450c89a9e1666890522e29c5f8608ad1922268e8b31721365f8ab1ae414cb068a7648c62c9ba4a58465898a9a354464e913714e8696b0b924a32c869171d2859860d75045391716e30c8e8dd38c26e6b90b2a64f49591d25e5346491f09aa22628e92622dc688dd1132560ce858e927a4c468a321ae838d51131862a695a1a21a44c7492612330d0511f25e2dc4f9074ec4ec95a2e20a2dc53d0b22ea188e90529c25e8e9311aa534aa885a0e2328685c8c356430cd720a6584451326e26ca18b320e27c828932fc2ac9193b2563748e9c6cf8276cf9864c4319b617a2e49491313b2dc74849a623548b859a3a16e868c91ba1a2828a717e2222da9290d2a620c5393122e47c4c8c50f644c2ad7f17e17242cb70bf3544bce930c47459889a1a4dc5086f1321666483794e1a2528529021aa474b90b935c464a493d2accb1070ad4446592b1ba7189d93136c91)))
(k 8 26 0x8c85a972474748dd42c35d130a61bc44d3b2561ba26c7499e2862cc95a1a2225cc9b93b21a4f49893523e374628d510b4746791353c172598e95ac3a4d10e945c2166b8cf4145389197e1822263d91110d2dc26d2514f62c45d2f1563a42dc89a325fcb58868a490d35c748b912a5ac4d91742cc31110ad4944ad0d11144c4454d27a5ac435431592848f831e86a5247c979354ec4353115f2fc554b720e22664864a3a2568b86195611a4745689ba2616ea18869a24f51913727645cb598320e59d0532c48c53d1d0a74446591325223a415171174ac558dd38c49482861a464c4db))))))))))),
(br 144
(br 189
(br 87
(br 96
(k 7 36 0x19e4343e95914a5cc8288128641c4350b28e4bc4f8b117a18c748dd2761966b89318a2865b88f0932ac2ad230c92cc2048690b14e2dc9193b156196598e930c102558b31ae5c8d50cb2fc7389893b36c48c95953276718b090d14e2b4689352323746b8632a611a498b30cb2269b867936216478b918a2ac50cb70cf48c44c2250b1d248c5b98635444c6597e39c48c9b8b336c54c9194138c43)
(br 186
(br 54
(k 7 24 0x418419aa659131133a46d8e316639c16458865a163a4c311921635d7d0cb15a50d590ad8a532c6d8e72323e8a693d21aaf8858e94741726a97e11932c5f8b1142648dd0991b6374888ad20e3a4bd088a2630c32cbf20e38c5e8e91ba4686a90517a2ac5091317e38c588db1ce4d8678b114a39c8891934424a658ad0e22da2ac918c9444718e73141069592521a30c50cd111d3a4318932be2ac918e31ce374b7)
(br 48
(k 7 26 0x2626590b3549e8659b64eca99612225f44451313d4a454cbe8c329aac89bada1963a4ab14138c2c48393724a5b49e9130ba504b913d35c7386a8a50711f5051131262cc558c31b63a4bd13d1922b4b890546442c57d3b13b44c9b92527a4a4988db1ce86826ccb25e3549a9111d28e8dd)
(br 24
(k 8 31 0x3e85d1964444f56d1562a6a68e91c61b638cad07d4a430c6d8ab27a314749292f432c2345d20e494918ad1d24ec4d0988e35349d9aa0d22d4928b33521f4618a726236c73a1a2b641ca693b27a4c49b91924639cb90cb0cb4bc838d516644474a3a14f21a35d95126126bc8a7ad64645c9411134dc324a707b54c50d5b05691a4d4628b74ec2dc504cf1ac32c748c52222b4830932ac738bf0d748c54c9d9c616a38c5991319e39c9b0d52163a43891918a39c7d1b617a2e4868e317e39d250d51b6196748ab45c4146d8e324642c6291916e3a4c312920a444739a2218dd)
(br 12
(k 8 26 0xb325644c738931b61aa8592310d54c6183a4d553453c619024a4534b6ab22ac53cb914738c1ce898e32ee3a48f93729abe85b90b2223a51d0b923a3a4bd0cb22642cd70a521644c918ab4ec5843e9072da38c8894d1d21d26a86a90b0cf4dc5f9251c636c6895a1d21f5290859aa2c4648b31863a42e856b3a6d4b09250fa4f4949051344f4568b12e438c748d72ac42c558d51b63a49497a1d22b5191732a644c598c324a2fc6d9311ce868658d71c644c839111d28e8862262524789e8ca204bb894ab253cb690b0cb2ac4ad4d07d35c988989aa1ae9d84f4738fa294b69851560fa98ac227a2f46a8892e4354db13138c4dc554d51b62e47195a28644c988c316636c73a1a24642c7191320e44474a3a2d8dd)
(k 7 25 0x554cb30c858e91663446b8ab12b23c948859255642acb910726289889a4639c6d8899c616626c509352222c471a3a0d54c4a78bf1ae2cc2cd0d2522e48e86312626c558e72a630c35d2315b11933c478b91ce8985894d24a2e48c9072264d474a1636c414a086938c43056a1619e898e910b5dc83931232035132444cb16229cc91112fc50d0511348c47c5fa762162ac659ae0b732c468932162ac7494a1aa2acb91ce36c2b48e9c62d8dd)))))
(br 21
(br 90
(k 7 23 0x15656c6799648c618e920e11e898b69052764449ea1a25630c898b34c4434948d515624c88917474232a790b2b22f42fd3b08f44c5689b955352868d50c321a44d3110d26e4a46a89322e8e8b61aa2acb91ba10b12f30ccb1363749189f12635c568e91f4354468650ae18c4d8e91ba2cc629190b323c33c8c902226918b91562266b86786316e498628ad1aa2e474a16458e70dd20a718db)
(br 24
(k 7 29 0x3d9131d226c538dd16639c718db17e16e2e45f8e749424c658b31d2858a18ab1b654c748dd45c2fc8b99216616e659a21962ac718711a239cc511311a42c6d8bd2a648c3556b0f63a45b9862263a4418ad20e2f46290d17250c9d86315648c4d8931663745f8db0db29c29cd71c619642c499192824dc5989b1b638d250e919e37453ad639c33c599a22825b45e8992225ac919530a71ec6d90b15638c5b8e930c5b)
(k 8 21 0x1ae1326587527633c358504cb1bc5b8659c617e3d8719561c66289193636c2dc6d93117244c588d714138c5fa4a28644c32ce915636c6ea2e39c32c5b8b334442ca09130d55ac5e87b1d22dcc30ab1d245c628c91ba344a18b317e0e954c89925132204689431666585994e21a464688e9156618a3953276718e70bd0e348cdb16c4ac50c9599644c918db11330c3d86a97a37432ca71c63a44ac719191d2a08a78b741c4c46d93b2822fc8c8ab1ae44c5c8e34942949491311e36c558dd45c30c5991917226c5b90b1d233c6ead61722943e91924a314569a239c8b)))
(br 54
(k 7 23 0x2260e286885a564645c88f2be4944f4a190b3a41722e92526a9d8748cb23242c928f648c32cdb0c31963a5110b90e2568858e91b66a88691311e2265f88912639c2f4db2463748d0d511e32cab0d119644c918bf41c35c6a9c61a21aa44ccb1662ac718db1ce4d8658c302d4445f89f24641c7187115a39cc510b2524d4a093d25e4c48b94323e284688ad117216658c311d3a47193b1ce374b7)
(br 48
(k 7 25 0x42c658711614649a87d24a21a6a9111d21ce46465065a16464749112542e41c8e92623542550d23a4d4388990ea224354528e71f4224c910d5345d08e9d25e89a9b60e22f45295a1b6346658a09d25dc9a8e70cb2fc3a4ab16241c8d1ba24a718828db1d223c4a8b115638c739362b64ac6e93129a38c918b910b23c9289f20e2f4738ad31420ca9895a164ec9486324630c6d8ab12b24c748949c6374b7)
(k 8 24 0x20ea688d17a1ce898d71234dc0ed0d15a19644c839234742acb912b2fc48cd510b11a32cb089b1662f482847a26ac84751321a9886b8b94ec6d8a690738c2f46593720e2b2889251d2354354888e92941125e88d1d24dc8e8d224a34483a9a1aa30c8c8db16e4953107494a344c2895262284448988e23148cac22625649e8db0995b4ad1372827182686aa3a4c50d0cb1aa39c8e9722188690b2264ec5c8b30932fc9185e9ae2b444ce30ca39c6d8e91f46e8508cf1172dc8c8c92824dc32d050c92346a8ab0b354c5f9231ce1d211a9d8ab30c30c4a41950d0c34dc6a9962e48c92315a24c5989b1ce38830d132565847398a15a4348c9252a62e46a8b71d241d0b13b26e48cdb12b282718559612a64a47491f16123a35c9e88d20e39d2b1434dc6a89594343432cc285897223cad90d1ce898749432265343550d2c22e48ca622262e46ba7620a44ce31552466d8b637431))))))
(br 207
(k 8 23 0x10b26247c8692520e5b42ad2b2263a46e85897e19e2dc6e91d132b58679432226888e88f21a1a25c86b98247c628c90e92dc5f9312cc2ccb995323a4ec9493723e3448394317e14a89a9e17e50d170d729c5cc4ed5312542cb38528869aaa186794f26c2945b9310ec3b86a90b14f2e48e9370de9584d83497d2825c9375b4294b090726454c9d93729e4acab12b2163449289594a3a49304d08ea165c96621625242d2b1664748895320eac85995314a262a19ae2524351307d2162cc9e9310fe45c5f91910e2ac628b723e649962824642c5131ae226465372462ac8e8a48a727a51c689552864750d0f61964345c94128e4dca692f10d4752914356460cb70cb3547498639c4dc4089b08156c918bd1662ac7396d11e434db088a6e55424661a2e37435d0508741c4792b16144ce3)
(br 12
(br 133
(k 6 19 0x692cc3e85c97a17a61861ad62325286b91e474a9861a2627c43495886a2645ccf13b1869485c865a3a30cd50b099620a869532465b8e91ba25a4bd07)
(br 91
(k 6 19 0xb593b4148892f20e45c2e52923a30c749230a52da26cdb0c33447188e8d509b1d4588e315a2343ea6222e5647191d23c6e8e7)
(k 8 32 0x1ae23c868d50821945e94114229c47ca512341c30d4f1d24746e87491d2626586e9235644346a8fa226226678689862fc748619aa3748d09aa26504328bf1aa48c6b1411863743e9c60c932c4990d1465048291d16229c4f8899c62f45f8659aeb686b91311e5fc8f8619132fc358cb2e423e5c8571c623cb308d1d2374ab11d14a41c5e8bf22648c598a797235d2b1ce14a2f4679b629e4343d9952da5643552b262374748a7a0e1b6478959111ae41ccb1c6222194444b68654345c88f1c63751305e982374a688699641c479111313a46d86da4a38d0f11120a38d1f1ce4d85c8c321a414434d724636c988e746428c6198310e4bc9291d1962644d87191326e374b5142304538ad0c32cc474b90ca0fa2648f0b90c328c5997a1c69582e53b4344348892b1c62b4ab1b639cc5)))
(br 222
(br 96
(br 60
(k 6 18 0x4746a8a51c623a649231a242c8b91920a5044742dd4f17e4c48997236c738678d11232c4928bd0fa38cd711d27a2acaa9252da1144a93709a1125e87d1134a4468d51c6618dd)
(br 30
(k 7 22 0x11332c344c31d241c5f8dd0632466b8918e9474414b90b691a9586196620a44c5e90d2628c89595639c6d84dca78632c23a4c315621a32ccf14325644c5f08f0e22c4b304698635c5987134429cbf0fa20e6a8db1131b6928a126c444c50bf38c43c91891a0e3a46d8e31ba5b89d8c5a561ae868cf2525249191326a5645251d1623145b9071d23750b)
(br 0
(br 110
(k 1 0 0x0)
(br 45
(k 7 18 0x529371d226c3a51d0ca39c478ad11d20a6b85693744c474e30bf4a430c348651aa2fc928b71ce414569721aa324354c321636c8c9054342943e8d72622e47390515a68861913162294568c516e36c718e923454c408ab1aa4a4bd)
(k 8 25 0xa18e918a34453d0d0c344c328869ae1625f9172b21f42946b91e0fa34474a5239c30cdb15926e474414ab25228686855a6215630c9322e1025288697e26e3e8528889ae478e70a536c1f17f2aa2fc8f9c61862fc9891d35430c4350b1aa2ac828e72265c830cab13639c468d11ae0b4a98bea6e2b439c8f10b26e898619371ce2fc6d8fa29a4448293143414e868d14a42fcd515938c44c6b8c50ca27c6a93117e39c5b8ad2e448c8594926e4ec898a728230c65895a5e564c29111aa45c718e94744313714a44c8c90b08129e5c46491329a5b473ac2564569311311ce4791d0d14a45b8748ad2ac464858d743439cc51aa36c30ce310516e4746297221a3544685915621a32c748d71a4448651c61866d88f26c67)))
(k 8 28 0x32ca19251d2a693103a2345e86599b47417e9d8cb23abe86b9255644744685d09a2f432a2617e6a8ad1b6136718284cb12a4ac4745711e294688a71d23146d8bf08f35c3286191d2042fcd515a38c48c8992b24a284b91ce0f86d8269561360f6618db2568688e97a1ce478679ae05a234810bf3547185291d2e4234950ca18a2e474919174444ad19c5b4168469562f435c4d91e17a2e86510d4dc1a52914d2942fcd515a38c414568a52e466c989830723548b8a717a4d4a0a3a218838659724a4718e90b935c478d116d2948993524a39caa8168ca4642cc6b97a2525f85ca3e222568b68bd252234234a51422e45689a2d86496d17a252aa8e31ce36c6b99d15a3e88b8d726244cb689923a41c738db21a9e8dd))))
(br 81
(br 90
(br 51
(k 6 25 0x21a21a6888f1922f4568d51d23745c886a5629c4eccb0a51ac5588688912a29c748ad23444c1dccb17a35c58936222374c50cb2842b4618a51d23750b0bd2cc374e31ce36c4448b90b19e4bc558871ba47cb7)
(k 8 26 0x19e6b8349962cc4f8c91aa204558b925e29429aa991313e619310c345c42c959371664bc528d11ae48c7491f12b23e8288890d21644c5391f2522953b11346498861a2e0f88e96e1724749b93141c718dd1ce36c5f4b088d2a64648388f2624dc6a8ad08f15a8987497a2c23545687494a5c8e306932a2525c9311ce36c88a1a20a4348591320e44471a3a10b32c5b9492b2344628b320e38c6b8711b639c749051f46e87a2222ac8f8a122e3245e8d524a3a48385e97e3144d8a716e42c324b30a510b2e43e913136324cb1191ae48c898bf1aa2f47498616e374e31ce36c4311319642c32d1d13641c9185699e2dc44cd123e136958a51d22cc6d8e30c30cb42c629132e42aca18b119e314d71ce37435c4d5132622b4869254645b))
(br 30
(k 7 18 0x748d117e4945b86e92542c4143e8992cc2fd170d729c2dcab08ea1626c678a717e44c838c51922cccb11d1ae718e71232626d8a692924a2dc888811d226e8c98f1aa2ac534ada1a16d4dc8ba5e2b64f88ca0a25e6d88c91342cc3)
(k 8 20 0xb924633c748dd17e22648cd111d17e344748dd5ac33d170d729c1725289b1ae4c46491314e2cccb09b28235ce31ce1234c4db062a2e4ec888e920a36c4f8d715642cc312b15344c9190b25226442d1d0cf53c1ac67a2e1665385b956262354648c521644c538b332c4744d9411ae718e70a536c2468b9131b642c948e930c1f0b11232dc858a717e2565985fa2e2264d85b95614f42c8993b18a41c5993119226ccb089a4a45ce31ce14a6d89293722224a6a92f2a64a4558e930c430cb12b2dc918e32162aca092f1ae264264a50b71c68e89d8e345c3448b91317e678528b923a37426ce35ac33c44cbf18a4c45e8ab1662648e85596e35d4f1ce1366d8749130ab4bc538810b92fc4f8cf30c67)))
(br 51
(br 60
(k 7 20 0x20a50c4ad0b2623744c8e91a34344652320e2825f8658a744c2cc628bf1724746ead639c71832cd71724dc6a94123239d251b614a4745c8dd1ce8b8828b117e27c9789922235c739372466889292f216246559291722fc888d51c63a4c3)
(br 90
(k 6 16 0x1ae14a9d8931ba2cc4ad3110d2344ac91a3a1965f89290522245c8c9231d26189a89b0fa2e45288898635c8ca2623a50c9598a39c1624d8d5186718db0bd18654c6a91d20e44c948a51d23750b)
(br 54
(k 8 27 0x374b70bd2cc828c916248c6b89923a24aa092f13e24a5f8e70bf1622f4cf1b614a24a898b717a4bd3b0ad16e2f4589771ae3748392f13e48c4c8d119e2285c8c51622f45b89f1b637833d1325e39d6b08b24a35c4c9172a655826c6b9962fc588db29c2fc648d516e264a09c61ba1669291723244ca0a1619635c958b32fe50c5c89b17e19e898899322566a85ba5e41c73a9e21a50c5b93118a32c8b92326e1f4448570991ec5289f14e276558bd172354204db0bd18a859411c63a4c3)
(k 8 20 0x1d25e8d114a36c7188599639c5084f97e21a648408a54646e86e8a5232568678689864742f4e91b63747383e9c64688c8c32e4294618830ad44c58883a4647c718e71b64d86193126e44c718bd1b62fc6e8e72326282ad2b22e42c6d8c31d254c719311ba5b8294cb17e2cc35d230b342c4d5310b3264719132520b72cc659a22223a51d11d2264bc67889a862f45ca2e17e32c295431664744c8e35ac60c8e88b9725cca989b26244c5f8dd0ab33c42d2f0cb41d4f1ce2626d84c93713e19640886a22494598ab07b3142fc2310d29c448918c52e4264bd10d354718e930c3d))))
(br 21
(br 90
(k 6 21 0x17a26c5b8dd1232ac748a71662225f86b90d25e17e5b8d52824645c8e930c35c9b88ca9e4ac2e93b1172b49e9290cf4342cc8f10d4746886790d44c354618fa2764ad3112b41ccb1ce26e4148391d1ba718db)
(k 8 30 0x474598d71561bc9189910b4ec495131aa3242dc5e8c91ba67850c9b1662ad6b0ab45c35c4d97e17e5386b874a3a54ca1826a761ae3e8d122611a354648bf26e4653110b41ccb1ce17a26cdb0d738c4944c85299648c859192624a449465a2621a2cc711312e44c4d512f21e6d8629c625e749862622e626d4f2a650c689370b317a8985ca4624a4f8359131362cd6b0d150424a89a7645c5f8a18a7a1644c8285299e14a9d8d732c35c5994e2764649293126e48cab1ce1366d86b8c91aa2646594138c1c44c8a0996494918b710d5345c9310a53548286a9b624a44c5e92342c44ce31d2618da0872ccb992327627c688930e21eca089b1322ac888cf11144c42d250b350c8b8a707b2fc42cd503d8ae2dc6a98619e24a859370a74348f8c914a46430d131292863e85ca0e1369899639c4dcb08d511e4c48695b20e6d82dc9b282162618629ae474e318b1aa44c6e8ab3a479))
(br 54
(br 45
(k 7 29 0x294858d513233c30cab13e2f45886194e2165c93b246284688bf1ce2cc4d48591f1ce3186a8b324c6d8479c6374494659311728c8af9433a446442cb92b42f4a18d51c64945688723e1aa74843a0e39c9b0bf0c32f4718db1ce4445c98a1665dc859472be54c41d2309b38c4c5430a545c4ac598cb53c9d86a84da1a504718e930cb7)
(k 8 24 0x3499226c52855a4614a978a111d226444929074dc50c5293e38c2dc8f0cb1b63547d0b51964dcb909b196246aa94320e6b89ba3e24641cbf11d2268b8948d11b638c8ea0a39c6e89a8c913544c98a3219647c8c8e91c6a0826cd717220ca08979864f49a9370d750c42d530c323a91832c4d1ae314918a523e3753b0d723247c6e9071d23185c8c31ae374869194c4196a191e1d2948e706a9866d86b89b186718958cb25239c888b93443a46591114a474ac93526214a5c894a8629c30d170cb24a5f8e31ce8982622630c5b85f8c32cca391f1264bc2266190d1ec44d172a635c30c6ba76166358e714120a4c48c8d113744c35ca091e23a5c95520e6584ac9324645cab15525644c948b7172474494c32823a46ea1623a226aa8dd20a718354c336c1f))
(k 8 24 0x26c44c8710d0ca6b8b3162324558a19722945b82b8b91021124c8b71aa3a4c31ba23a718e71b626e26e4953b2564142dc65a1a46432c9289911e2dc7396b2b6a791f0cb14a35c5e9771ce48d4320e19239c8893123a59861aa61ae1aea68c326a2f4468b714a47474a1610b30c8ea2e3741726a95a23a374e31b617e4449b90d12a5b4989171ba48c8c8b91ce38d1310c23a659232223a439c65a1a21aa9874a322f46e8ad0cb41c4a4434c3276474748dd42c2b4918e92163749308f186718db0652224d48388f17e4c4a191724647c6e91917238c73a262d8858b6a1a4d49e8e722e464465312462f40ae619b63a44351f0bd29a88898a0e111554829592624949a93d35c7183285e97223c9e90d2da4c4718e744c5349e9351d25048b8c91c641473a3a37461))))))
(br 109
(k 4 12 0xc50a73549b8bd2da1945588f21a41c7189b)
(k 8 30 0x8e84da0e5842f94324a262ac8c91aa4148891712b53c9d85990b4348f85b93e62c6e91926e13148cbf0c91664dc9a91123a2645885f9362948588744c48c6a89ba52136868bf1022ac6e99e11320e5a87d2c2314688bd11d24c5988895625648d2f14d50442c9a95353c44489a4a20a445431366b85994e14a2764ad4f32a62c7484ec9594a9885ca323244eccf21a1464d9110e94744349d93123a554b995b2166b85c85ca162163e96614314f4152b1a262c98892a2e32467911136ac80ec679051069d852a2e29e8590e18216a434568bf33c9e852aaa4c48b8b3172898a791341ccb0b92164744c8cb11d4dc4dd110c52dc8292f0a32628c87b06ba762c2859561052e450d173442e45855f4a423a98889b425dc8c90530a49435d4d14d4f4aa95b14942c2ca1ed3b216a3a1a0bb98529a9d8a7434989aa25e7498639c5542828b97e5fc8e92b1ba0bf4452316d414e3))))))
(br 195
(br 150
(br 81
(br 60
(k 8 23 0x1728985ca16262658b71661664786193e1863452313b45c95859a3e25644d4f12519641c8897e1a22e4748b71ba41c42ccb14f4944752b14f2cc4c85994e1ba30d3b12519645c5997e15a2265c8cb22245c9891d0c33a44c8a71ba2cc44c6791d2463a46e90e0d530c568dd294494659111665f87a18a26c598c31962f4528fade8e70d114e30c928ab2326b89893b2262ac929230ea284748529072dc32d2b14e3742dcb311320e4448b91924a5f8e71131962ac959ae398a19c618a30cdb)
(k 8 32 0x6286b24626c7491925e374418ad15623c50cd72a65048388396e14330ca98ab1324bd8b11345c44c8397e39c44cb313b49459c6792f22e658898c319e3748ca162823452b1531562ccb38e753c2cc9d9131ce53898861a761968985e9d263c4f8a723e48c5b9071131569585b9661362f46a8c320e2dc5997e37450c838cb0fa4749291135c738e6123344598c917a3145c889a1616641cb71ce22e5f87389ba2245c7493129a4144992f11348c2e50b0e91ae2fc7516e618b089916639c628ad1f435c8287d09b18a2e46b9865044bca720e20e5b91711320e5f89189639c414b3062a26558a09171ac57c4d9430ee2cccb1434643748691942ddb0d11d230c8f90713b20e5f89191335c35cab1ce0ab44ccb0cb2cc5046191742c731131a22648c90b4ac41433ccb23e2b45b8d526e4bc8c95b20ea78ac91722235c4092f1ce9287a23a26c6b9c60e625e1e92b20e48cdb))
(br 231
(br 24
(k 7 21 0x632464d48594729e1aea1847cc327c27d530cb2fc3553b0d71863886590b4ac44ca71b639c4c44d8db232598598c311d32c738db1726284d9c62ee45c439592be41c33d2325e36ca786da765b8898c328648c8386312639c6d889a7638c8d)
(k 8 35 0x15328644c5983e9722868586f06f35c42c9b11329c42ccf0e92a6a08e714338c24c71888a269d8a79b622641cb5a4626244c738931726885b865a5e4449b8b91aa38c7498618a3a44c8b723a2fc9d8d70e9186a086b91349444c5fa2e222a788994e39c50c9b94725e41c9596b2166586593b38c30cdb0f444c7492b2465dc4f8b117a12c348ab18a2dc9d90b1263742f8bf1c61c65387192521c5289b17223a2e54107d35c738648a72cc32ca1a9e2766d86585ba6235c978e717268865816a862dc978db21626c6a889a3e4d4749863689794f21613642d431435cc498bf39663c44d3b13b28635c9a8e22263a4838d718c4ecb70e920e9189190b1722ac9f0ab16e48c5fa5639c30c6b9313162e4739372cc5b4e302ace944cac93b29e2dc6e8e3216a98a694f36c61))
(br 54
(k 8 23 0x9b15b16c2224c8b730c42ccf03f0727484d9aa3364783a4c31232cd8b0b30b316cbf0d729c4348989b2864144bccf23241cad99611d544a18c517248c85a5622635c44c6e92f16cab1ce27656c919b62625b4e30529961ce868b725626c828dd11341c4acc513b2262946b8c618644c930cb4646d86aa461965c8474b718685856875126264348712cc2646a8b72ac30ce32bc414c295323e5dc9489d91f30ca68a6a5656c83889a4624a988619721864c51d1ce1966a8678a524a4ac838b31722da6b89d96e474978c342c4ecdb1ba2223545692528e7188991d3a473)
(br 57
(k 8 24 0x23a4448392316638c50d472be4d43a4c327a2868f87191f45c4ed5b052a2222e659071d2156928b317239d131430fa41ca995b1724c462a1a1ae2e4899292a621ab591d11345c9a92f1863750b0cb25648c474e92b24944d8dd1ce2566b848cbb8d14449596124a41c748711ce8988391d38c4946794122e4bc6e92b186858620c20c2648e746453c619b626244ca78c325e4d4748e705f2cc41c5b8c31d22349f1c61866d85b88d23c41ca1a5611a26cbf12526a42d1710721a26c6d98a22620a658e924a444528d711d314978e71862268b85e88999e4bc6192b42c30cdb1c60988891317e35c598e712b4146d86d98626a8b86b94122e30c95a1621a44c918e71b6628e307c1968990d25627c918d718a2cc73895a0a30c4d5170bd28245c6192b42c718929b6188dd0e326a26d1f10b46479)
(k 6 24 0xc911d2228990b11d2dc4d886a0a47c30ce90af20a2fd2b1561862acd70b74c47389899f2166786589da2626a8fa2e2864ecdb1131ce3a46da463742226290b0e248cb30a51928c8c228671813)))))
(br 168
(br 81
(br 115
(k 1 0 0x0)
(br 110
(k 1 0 0x0)
(br 57
(k 7 31 0x6fc6b95b35e63caf92f23e53ca08c51723546191119643483867a162828e88e95910748d0527619e48c858c32d64ec558c60ee4c48e8d727c32d2b12f18642c7496e23241cc90b72cc718a987d1962768b9051ae2dc7191d256464838b32fc26cdb)
(br 12
(k 7 22 0x11315a3245891914e48c5e907166226688e918a2fc5b88c8cb17e344b911324a2c4d7111286414c194121648c5e8e930c474e30cf36c3d0cb10d30caf89f23e23c42ccf1234ec748b313b1964acd70c309f47c9a8b32fc554e3083a6e30a9485cabe4649e9170e948c4750d1c62cd1315536c5b)
(br 45
(k 8 28 0x48d1326e2ac538c52864bc0f4cb29e172a081e9ae1ae8e89ba1a41c50c1e9234142468994325e41c8588999653c47c89a2e4288f8d74ec23289aa61969585e966102294c912b16626cb711311345c598d72624ec9597e23e718675a91665dcca892ab25b49593123a464979071073245c8d50c31d28b859a0a22645c438b332c57c67a160d12945c8d710e33c59a9e38cb511326e2da6585b9724648e94127629c2e46a97e41442c869052465048c8e930c4f4868c523226c929072566b88f9c6188db)
(k 8 21 0x2fc14e3d90a42c47ce915641c41444c8532c2143b08548c32d2b16713b54c3b92b35c33c48cd727c494688a72cc4ec5f8b32dc44c3d88f20e2263589b25642c324b31562864ac5999622e42cb90bf2dcb511313671891882a7642c4351d0cf2fc599192b24c42fd170cf2ce222a99172462cc8ca2623a35ce30c47f0d713b4348e92b2162ccac93108f45c2d69d97e2164eccb02b4d51926588719ea78679551664ac5c929216464989170fa3249193d1314751308723a7187a13b50cdb))))))
(br 69
(br 115
(k 1 0 0x0)
(br 110
(k 1 0 0x0)
(br 54
(k 8 30 0x8d2224745696b1aa2dc9791724a60c4989b1663a483857a264ac30c89a461d248d0b0cf1d25089d9b626e414e311313735c718b714e2ccab13713b36c5fae617e16e8288ea1a20e95882a6a246889130b12846d8a09051d236c630ad17e718ab10542c414898a11051022e471105434888e315636c4150b2140a4c508990d30c2950515638c858e9234191372b645caf9410d54ec898899c62dc3a471a464ac44c658e313e35d0713b36c4150b10d22e57ca092b22633c85874a4622648cab10538c6d88892f16e9daea20e4dc82882a1a276415411ae276888899232ac718db10542c8516c42c8995b172354355071c62524450d1132fc9893d1b6aa88992b2162dcc914f2164c4898e924a43519)
(br 45
(k 7 24 0x48c6492f29a5dcb68b72b23548394f21633c8691111f4ec828678d3a166b88b9052465cd1d14f20a5649893b22633c6486193b2565f88b905474414b30c319e91b3e21a2cc8993725e254568a1105344748cf14e2322169290735c30c6a97e232648a191721a1928992b20e33ccb06430c5f91f38c44c6190b1723a435cac864a264ac838cf32c26c3546598633cbf0c918a1c4b311323a7196a1c648cdb)
(k 8 28 0x1411315544090521617a598c92324dc8988b91e1aa5c85c8e92ac33d230e91aa41cc593d20a10b5550d2b65849591911723c2dc749052ac5057d0899863a4ac8cf54c445730cb3244348890519e9b8408ab26e91bb62864ac42cd723a1aa988b314323c4756d1072e445c959562326489d92b4dc42d590af26e4651311320e91aea0ba718678d723242c8293b2be276a08af90556444c85a9e20a5051d12b216648949371aa9188f9c6428db13c03888865a1a48c748e325642c505190b32ac4ac719ae36c45c3550520e42c24c9594220a5984093748c5b4e31052463a4ab0d727630c7491d18a88861858a0a42c918c51c61564151710b5544eca114146449486a22ba838cc336c4f10d1372525e8e31562845892344c444898e321664885064216a78d727656498886a261aa5c88995618a64889a6e2aa5048c8c94ac2dd230ad38c6d81300e67db1)))))
(br 57
(br 110
(k 1 0 0x0)
(br 115
(k 1 0 0x0)
(br 96
(k 7 21 0x27619e899190b117a6b8468ad5642348ca622828e86a94216632d2b11d15630c748bd2dc628e30b71c642c8c99222e2dc958e31665f8344cf15a17c9192f25647c838b71d218632c4d9ae196478688d71d22ac9f11932444c588b714e4acbf10d15a3249e8b917a1f4b318a23e7187a1864ecdb)
(br 30
(k 1 0 0x0)
(br 109
(k 2 2 0x91959)
(br 216
(k 8 21 0x29e658839ae48c9587b2622628b88fa7619671871ad624a434ab0d119248c9291944c2fca090521a8e89b9051a248c344b713720a63c8e93b246678bf14e1dc718b326c11132d1316630c8f8a122e42c8c895a8243441ca7a0a22648d1d0cb2265f88f90d2269d8b59c623241c859050ee2cc719360988589ba224648295911357ca0895a3a15630c74a4626e42c8691920a2cc9b10d4ec47c828bf38c5b0cb1372fca08d723a38c45d3b12326c3a40ece327c4752b1132cc2acc321a42c5b49793b2465045e8e341444d190d52a64a48591932431)
(k 8 21 0x29e16753d0b2561ec98891a2e54c7189590d4ec32d6b12521a5585f93723248c718b344c42ca090521a8e8a08771aa4dc918e3156564319251664d84986b9565ac6590b2325b49293d123504868ac94f41441491a3a25644cbf11716b43489a7620a718a78d119e29c928e326c1311115657c9196d17230ca790b0c9464a08a7a0a21a41d1d10523248cd712b38c3444154f24a29c5993621638c89a762d83153b26235c8e8b912326c5589da1a22e68c5f8b31c68989b90d4ac4150b23215341c718c314a42c8c99218845d3120e42c26513282306a78b0913262b68ce96d35c414bd0cb27652898a7a0d27197d13121a8e8559a916e4ec5292326c5b4a697d23aca8a094f1a230c8c9252e420e9b97d1aa4a4828e356419)))))))
(br 66
(k 6 19 0x12b1961aea09251aa4448e8cf0b948c3149914e38c4c51717e2322fc5295b23a4c48b9071c648c6ea2622638c6e92f4ec44c44d1123e4ec5b894a2e28648d3714326442cd525e3a47198639c4ecdb)
(br 96
(k 8 28 0xa0868a52284445372aa4142051920e25644d0d117256478d51b618a36c5fa7623a2b4e311d29a4f4868b317e2b4b909aa2638c4791911353c23cd716d1aeb08689054a46a88c9374343544d51321a9883e8d52e45048291718a38d1d06430cb588997232c8588f25e4ac538ab15a24aac8d11d22868c864a0e19e49865a2e3546286296e1965f8569c636cb51ce3742166589b23a11e6b8e914e24c5987d1aa1365f86a9725dcac8c511d2dc2fd3b11328647c8b98f2764bc7498623e718e71b63743d)
(br 186
(k 8 27 0x6a96120a4dc8c907172434a991d13653c27a9186797e234509071925548c8e744c354648e74ac434568b924a3a50b13d15a718dd11f1ae564749252da32c9891d29e4ac6e8648cb41c26e67861a463248394f1a24948b9191ba39d130ad262374e31191ae2b4748dd42c190e921a4448c90724a504a789aa1620a689cb10b63c56ccd9cb09c5dc918c62169788991f10d59d6b28e18642c9289917e4f86e95523239c6a94d28295873889a865385596120a465170bf26e464829412ee24cac8dd54c50ca99c61aa38c8892f1ba9d8da2525049a91d2465648892f1435dcaf8a1a3e26e57ca1a2622639c6e8cf24669cbead616e4acbf11317239c618871ba5dc9311313e50d470d52c28b8568e92b237485aa62864ac73a9e1aa4bc898e72229d88289b1ba474e32d4564db)
(k 6 22 0x628889ae2b49d8991d23442e4b324a53c42c59a863548b95914e20e5f8558b72d621a6a92f1d24f4ac98623248c48d1721a41c59a6222e44c9890d27a474838b3143414cb1ce27639c919b61ba23c829552864a4e3)))))))
(br 81
(br 109
(k 2 2 0x538e7)
(br 113
(k 2 2 0x6e905)
(br 57
(k 7 31 0x32c9291713e2b49787d14247c588d52823144dca09863a4838b725642c4c5191375cc21a9da0a22242d550c348c30c8990e2cc494588c335c22e5f84c992344a089d94a474508b114e2b4838a09d20fa6288e96e26e2fc9b13b41430d2316624a2c4619ae0c80c8ab13642cb093d2464dcbb96d0522847495518a464989591ae44c689252e46e8e7)
(br 45
(k 8 31 0x2263446592b22e3a48388c8c943435cb318a23a2e4868c32dc6a8658cf23c6e88997e1352fc32d051925049186289ba2648c5c8d11d261889a32136598dd0c32863148c9ae18863c2e56730c6b84795619e3186b93e172629530d54ac5e8c909f2cc42c6196e22645c9d8b71664ac5697e3748512322654c64917216464bf94f11e3549290725633c5b8bd25e284568d11d2374538ad91117a374838c52562dcbf11f2261dc5392b0cf4945099617a5996a12b32c62892a1626c9d8dd2461ba474b714e2fc44c8b8951ae2dc6291124642c5e8e930c2f4b311311345c44c5f14142c928751422b44dce920e4ec6e8b39ae23e35c9f0cf48c15652a561ae598c512b2164ec919071d2374b71aa2265f982de8ac8510fa1725592b1ae2cc8c89a92645c6a88ba8631453c8e89b1ba5b8a71131363246a8b71965f8a69170b758447cd52224bc659232162f4749860c8e7)
(k 8 25 0x679ae2e4474b71665649891717e2764dc8e8d11d24c4ac986346346af9171665b4958c52e65548591944c6e85391f07732c5b92323241c8b94f1564ac16a6197e1965989592335c33c8e92928645c85852a3257c918ab44c1ec5586b16732c678870bf26c9183b25619e444d70d727c2c44f96610e30cb72142466786b8b0ab2659672321ac8390b0e91a25284396619616a6197222632c559261966a861a2e1ec30c658b92fc16a658bf1ae2cc478fa19e2d4599360b32f464a5617230cb76f46e83e39c7f)))))
(br 69
(br 54
(br 9
(k 7 23 0xb74ac50d0d27647c8893522e44c918ab0978d530c7492318c718a79b6246858919435cc2f44d90b0e22b2a68ad2da2ac8686aa6e2fc98aaa0652f47190d1b62e49898a26e42c5f9131a24444c8e90e348c528ab20a4685f9131c66488294126a4f48b97d24635c898b94646e8e7)
(k 8 28 0x24635c859312321862aa85a9e1965f85f8c344c32c6a95914a4746199221648c82956286718db0d51314345c90b15644c91a7639c6e87491f14229ea196d15645cb98db2b248c5c9371c64c4898a194f1aeaa8a18cb226494749072621d2378b70c347c4794126c2e48e9371c644cbf0c32be47ca085d1ae2ac8990b2469d82dc6197a38c868a11b62e49898a21a45c8392b2263a4918cf0c538c5e90b081564475051564685f9131c66486d9130b7414a0935464738dd06445c5b9250b5434749230cb464588bd19e19e688619ae2844346ba0a29c29c6a9260b7414889661662046a92919e29cc91ba19645c569251aa5f8898479ae33c918dd2ac5b4e31ce36c5b))
(br 48
(k 6 15 0x13b20e20e91891a2645c2468999236c474e31134c44a4d70b322e354958b717226c7194120e5f89d90d21641c2989315636c918e34142b48693d464738dd)
(br 110
(k 1 0 0x0)
(br 57
(k 6 23 0x4bc4d9592624748891726e49430d1f1d241c50cb31c619e38d2310542c43485a321c6898599132ac2844a9130de4442c8891622945e99236c4446588f20e6b8e7)
(br 39
(k 7 21 0x11f30a464ac92b26e56c8b889a0e29e4acb710b35c67897a6221644c8897347444c74a462da7186b8cb2165649e93112b38c8b92312b2163a471a3a22257c918a123232471a260c830d131134348c90522223a858959132ac2fc6b8b125e2dc989662b642d5911332430c67a4638c850c336c26a659111562345b90b2469d8e7)
(k 8 24 0x35c4bcc31aa3a4538b714f2266585f8cb41c2ac5fa560b7414b311119eaa8748cf48c6d8e31191c66486188ba624ec628d72321ae328870cf26c7189891e11e4c5551292e423d1323e19e36ca094222636d5f0c32461ae858db27638d050cb22e4ec898ad19e5f844ccb1c664bb61d24d46b94117e2ac33c7116622e5b889936314718db0d742c36c475071c633d230c323e14c598931b648c71a0a2ca4f45690d1b68c83216e30c444d723a2ee8993119e1d2918a09c636c2fc678b71ae9d8898e332444c858db1c63545684095923444c88a1a4c49eaaa20a43456a325a8e7))))))
(br 57
(k 8 27 0x8f89d9964f4568b72b245c928a1a5635c499231d246448d310b726c35d071ce222598658d71112fc929172e6464918b31ce898a08a0a0e4644c90d22e30c7492542c48caa9c61d22a62fd1324635c44ca196d1c46287498626e4d8b32561d28588890732444ce30afa262daa1a1a24645d7310d26e35c898b917e38d5514d29219635d0d17e344ac865a0e2fa2f4b326a14a509231c6828e70ad27a8c86222e3544ac8c8bf414838e724618648cb312b4a445cab0cb2e432c9b0b399e464648c520e48c598e744c344828aa98635c9b8c5156464928e7434434649231414ec8991d1d235c6190542c414a09c6368a9865a1a1968f86aa5624c558d722248c7488691924a4c4b910d3144ec9b0d741c7385f497a0a48c739112cc2f459ccf135324629192462cc73a2619248c829c620a464919291ae18a465412d645c618e924a858321866d8dd)
(k 7 18 0x95a0a48c9d9112a63a46e8a9a320b348c65a0e2761ec3588311e26c558ad20e286659111ce4950d14f2ce2aaa98bf23245c9189d9ae2464d817d232225988ea5637473a2624629e9592927650424641aa64bc6ea1618639cdb0dd26248ca1929143624e3))))))
(br 81
(k 1 0 0x0)
(br 207
(br 168
(br 69
(br 57
(k 7 20 0x4ec868d729a4f44ad1d12b41c918598d7196898e30c55646e89d9131ae21a41c5ba3a20a8f892ab227c6e86189b16641c8989f2fc474e319c5d4898bf23a234ac90b1d28b89e92b2924bc5f54321a4dc585250b12e45d4bea8238d6d13b25644caf9371622cc718dd2463448ca6239c53c9d9b60c9b1)
(br 54
(k 8 28 0x5f9110e945c8989f0c62ac678d71ba41444c868b91563545e9412463a4c30d518632ce30aca22628989b615a3a46ea161ae2e5191ce25a5b4408d525642cbe8b910b0cf35c8ba1e226ca885a0a21a47c82a7620ea08959132228e8898d755441c82a6e2564ec85ab223a45d310cb226648619131d29186b9131aa29c919563742c2a78e924a4ac9b94121a4c5191ce18a18a6192336c35c8e93138c190c31664948893714e414918a115a3546893b256324678dd1d211330cbf0d71669886192b20e53c8988732c2da1c511314738919b623a654e30ab19638c6d90b45c5b)
(br 109
(k 4 11 0x3549b8c32da39c9190d15623c838e3)
(br 115
(k 1 0 0x0)
(br 45
(k 8 34 0x8589291144cad8d52762dc32d4f15b2cc4659514d47442c898cb41c4749d99e25644c6b89b1722c48ca623745648e93b48c45ce30b71d244c3a4c30531a44a8ab0ee4ac42cd71ba5fc2acb320e21e8c8598b74bc2b43e8a11122545587e16635c5f0cb166b58978d718c32c59a3e1ae478a713e1962345b99e19630c4f8e914e3889598a1968b8898dd15a2cc8389f2fc4ace319c4c49590b2d6564c58c32fa4a4bb9231234744ace30e3186a9885a7624a3a4659071c6898dd5d44345dd130b942c6b93714a29c558d119e4ac4dd2f12b2cc4ad311aa3a44648290d23a4ac898ad32c42c6591341c1bc618cf276918e31ba4288995b21a53c839051aa2e430c74a161865b8cf24620e4351d11321a988859134ec45c829c6374b5)
(br 51
(k 7 24 0x6b8bf17a2c4678b70ab30c408d51c623438c5b8cf1aa9888c9132e4444859194345048292322e2dc71a3a3745649d9130ab23c348570cf53c4d874a5235429d0d0811aa5c88390d47444c65a62186718dd2d430a618859ae4bca996b2b63543552b13e1865f8b732a1ae2accf125564a6889a3a1aa41485a0e1d25652312b2265dc918c325e42d3b1ba24a4743a8b118a324a7a621ae30c4d8dd38c19)
(k 8 23 0xbe91312541cad96519e2168294d1134ec44c74a6a1729e90d10d2568e86591322e4745592b1362dd6d086996324898b1232988dd11323a4ed2314732a4c4a19c629a2ac53d0b16654c6193d2fa5b4828bf2465dc49483ab238c2f46192b1c66b8959071c68e8719251d28b8618b911e38c86a26375751311434649d8e92262b69b86b8cb41c35d2b0b3222aa855a4620a718688e933c44c7191932426c6b89f19e48c6197e3748513123a4ec8988f11d38c3a4ab12b5643a50b13b22620ab685fa3a22e988ab11d38c34492ab2ba885889a3a224d09d132a53491868ab238c35471a622ac48c870cb29a9db621aa196409721a23a45094a29e4c51909d9964ac5f99e24a19e658c322641c569ae374b5)))))))
(br 57
(br 96
(k 7 21 0x38c4441ed1748c9292b28232c6a8c312b2ac4ad0d13136c44d0b0bd14a8c8868db4144348e8d515a508918d51562fc71905252ac86591920e38c5e9921962d6898e920e49435d611aa554869370ad16d4349d91d4444350512338c444c513136c53c2c4d720e44c3e8a727636c9b0f4738dd)
(br 30
(k 6 20 0x6586b9662dc2ccb917e16632c8e9861d248c899560fa1d4628bf1661746b85117a114648ab1ac53c688b726c0ec2cd2b22653832d132b24c46191d45c47c32d2b07d19e8992f13e3753b1ce26e494db11713236ce3)
(br 54
(k 8 24 0x25244c7391122e42c9d9531314d4b29191495f44c4928e91ce9e8e314317a828858b317e48c6b8e324a8386b8c31c62e54d1131c64ac83a3a16644ca190b24a868988c336c6e86590b0cf44c8e9112524dc958e31ce1a2465050b7196388958e3354344888d548c748898d129e474718a741c45c619b614f3446186323a4a4528e92644dc719051ae26ca99251d241c1c483b1627c8c8919662ac3252b2b61111d2494cf1ae2ac598e31ce89844c2b4994b48e8a120a48c2647b28230c74a1624a30cdb0c415634265a2639c9b8b320a1d29194d23a232958d510b20a54d591174c4628858b31268383e8b91ae44c6893714e39c9b0e74ec4ecdb11738c5b10b12d44436d052aa46473a1a375b1)
(br 24
(k 8 25 0x2b24c4618a7a1648c1dcd715954c8e88f9174ec2fc3f937142324389191ce8986a90b17e1c49b9191ce3452b13138c32c6b96b1564348584350b262a791d0c30e745d3b0ab13253c9891914e3445f8e7192958989c60a72fc6b86799625a8590f26e4ac649190e220c738e344db11310b72e48e9231ae23c8386b8ee11a465130994ac9a8e91ce16e5f88294e38c2b4898d71ce30c718991c4670b5986256658e31a239cc50a510d33c5f8b72ee4c49b93b0d548c738e326c2845d46517a2e43a4890e2102528991c61d238c988e719e2e8858c31c6468c61ae42c838e722e2fc9d96b1c64f82652b23e54c4354312b18c42d2511e554899311c6344538e72cc53c6191718a6d8dd)
(k 8 21 0x1ae30c748dd18a44c3a45599e1669584d97e17a2fc8e8c31ec30c4f9172569d8558b322e48d311ce1aa4ac4d9c60ba2945049515a20aa792512621638ca187d1868b830cab17e3b84ad4f2b249485917204524b311e102344598be6588290d14f50c9188e9372463145090b23232473a261ce56d2b11d5344ac92ab217235c89a0e29a344928b14c429c9b90528227c618e72a648d3b0c32262ac8591124a3a5170bf20a718dd5d430c8b92518a264db)))))
(br 45
(br 237
(br 66
(k 7 22 0x2cc294cb19e1963787b2823544bd1d0cf07d32c8e8c91aa41835cbd19e3549b10b2dc35c868dd1a233c451251965f88994e10e35ca795614a1f49911d0a544d170991ba9d8e30ab0ab5b450d0d14a21a9d88117220a8e8d51d25647198639c50cdb)
(br 96
(k 8 27 0xc922644453d3717e354315592ee21e8e8d1232216828e70599865dd2311d29e54c948d550434492a6224630d3b1251866d8e31192523a4928db1aa38d1710b1560ec378871622f43189f18333c499531aa2fc444829662dc2625b8d748c4a48991d45c9d8e707136c7185588117232c6b88d23a4346a8e31d26183237444c988c92164945e8b116e2e4a095923a1963782e4d711444ca71aa14e558859322268b86ea7638c7384093b1725348e88d1564346a8e317a3a4c313136c3d0a19ae26c344cf2b22dc628e912921a4bc8591920a658e70cf2fc1566590b0cb30c928e945c6a8e31311ae475071ba36cb5)
(br 186
(k 8 27 0x35c4acbf2824748c90514f36c7386ba4612344c7394f1b68b891a762f2718928992222346a86aa1a38c748b930c4dca099529a4c4be95317e29c6a9292ee5645051d1a24142dd2305fa26475171ce2466d891a762f27189291327a5347191d0834346b8e930c191ba19e5b4599412765f49e91d0c9534bb9591ce3741aa86a621869186a8d124a29d0710538c3a4559291a2494738e345c314db1b42b4d488ca7a434ca882ada21aa6895a3a564435311ba22635c8ea0e39c4146e9c636cb5)
(br 216
(k 8 29 0x1112e650c9a9292ce39c829cb0c668460d4d0b323a30ca6ad6374bb86a8f622659ca1ab663c3a444cc348c35c35cad0c332c748dd16e858858e924659c6ba821d25646e9312165055315b0d742c8396b17e4f86790b25635444cc929a474a09592ee4c4688bf1ce3745051920a1a230d231132b24746b92541c32c618e729c6d0cb38c2ac444c31d22b46a8618d733c5b86eab2166988e712b38c20e8993d31e474988e332c20a8691126e2e47392953cb513129e6d86d8b715638c858dd22244d3b08999642ca18812762766d92310e38d17)
(br 90
(k 6 16 0x21a4c88f96e33c5f85991e132958d51ce226748859131864143b8f625e56c829433422cc989962764648291d1ce48d1714329a7189591323a29c5f8d70ee838db)
(k 8 30 0x99262474a78b587620cc198f0c65cc1bcd71262cc5b93b12926e918748992ac1dc5997e17e538e7092a164f8a79b62d6344598872762e453aa619e4c4a69771b648d1711738c56c658d523a4344c88ca260b74b4b91c63a4c316b34653caf97731650cad8d73061ae319cb31e156b993b0d548c5388997e2dc738498b72462e4739661ce6d86893e1562cc9d8a754c2ac8990b0ad32d1715538c4ec6d9232164646b91d22644450d0d1c63a4c306433c314cb1262ac5386797e19ea989f0d10fa5985293223a5b85996b10228255a462628b867a7639c48cdb14338c4ec44ccb1322f46a90d0ab5b4538a19b638c749861e8888d729e4c46a91d20e284648dd1292fc5591920a282c7859a6a20e628e70d71869188e96e1325053b0c30c33a46a899156132918b70ab1ec9d8c624a1f44c8c316e54d0b1250de5ac9d8bf27c44ce30931564948c92310220c44ce345c134528e736c6d))))))
(k 6 20 0x12335c688889662dc49495ab2252a08acad61ae8e889932226a791714e2fc4f4a193129a504ac8d723a2868293732c2fd3b13b11144c8c92f21632cac9251d26186e8c322e414e31232766d8e7))
(k 7 21 0x5789b4ac216a18ab24644cd710b53c2ccb71a20a542c648d50a616a55ab62b2474a7ad61f48b8a72762fc5649590b1925f453d411ae44c8c90d12f56c44d1d11d414af8b08ab2b6594af90521a9d93732c44c42d251962dc8893711a5348691d2da0ae7495930c4dc958dd20a7188c8c32aa6d8e7))))
(br 45
(br 57
(br 30
(k 1 0 0x0)
(br 186
(br 109
(k 1 1 0x135)
(br 54
(k 6 19 0x11324620aa184d8ee4bc598e70e921a618899591ec2866189b18c53c6e9232268b98f12527c44cab1262267187386a8b730c7192f4ec414598ab2264a48e93b24a38c73a562e65049295313e30c4c9171d23750b)
(k 8 23 0x234b38ab11d30c5e8b399e2fc498e70ab2cc3747398a2dc494e312320a4ac598e7156354718a726c2cc738cf16e30c35d231c6318ac9472d657ca7b1e12b44c4d4c31c64bc6e8e74ec2f4928bea8230c748991ba85853d2b12f4ec748a7a26344ac9231baa988c8d52a61ce8f9312462ac748e31ba8b89b8b31ae2fc838dd0de4f8b691323a5349891920e22e568659a2156474568d54ac718958e31aa584991371c69284a4c91c62e48e8651ce9e86789924a30c73a1a28654c899d214a2b43e90d2323144d8e729c24a8991111a45c828b71d25e8dd0c444caf92b052996a191f1ce29a618ad86f1565b88f9134ec62923166246718a189d98635c5b92b11e38d770a117218c6287116e2b4590b71c6588898e32b62ac6ba6a22633c15aa791723a658c31d2858dd09da1644c3a4632562cc738ab26c61)))
(k 1 0 0x0)))
(br 186
(br 69
(k 8 24 0x2e4355312a621ea79171114dc6d8e32261724c46794148c9d8659131c65f88999239c2e446a0a22641c6a9251b63a45897a2260fab68ad46433c659131ce36c61a1a2263a432c8d2da1ae85885a9e28458a3a186564919131aa3a4678a708318644c599ae2762ccbf1ce2a622e8995925635c8c8ad18a658a79b638c4c4468bd172324508b1474611ba24a41c918ac99626e7493113135442c30d134342f489b162624f92b14e20a20a619ae1aa2dcab2761a23a49d92333c6e8474cb2562cc588c524a5f8a19c639c314db1b420a659252162ac598e917746442d13065ab64ad370cb25644c8ca622162dc658a741c44497aaa18a6485b8cf48c718dd13b07b32c958b316e2b4bf1ce36c850c323e4ac658e916d44c57d31159262aa874a4620a718dd10d2262b485a3228644c598ad19630cd71ce36cb5)
(k 8 32 0x1132da564bb91d21a1969888f1052849a8a71133444dcad10b2e4838711264ec6e92307135c7184692926e54c3590d20e56c3d91314e5dca393527648c3889f12638d430c31c632cbf082a324d4b31371234aca797728e47c838e327642c2cd4326c33c27cb317e30c9d8e31261ba38cab232318e71b60dd1f4a688ca6241c9b90d1072e4888db1ce62832d432a61968589318648c4d8bf23e23e9d87493b2ac1ec918ab18c6d8e32dc48c8b94713150c2dd4f1ce1666b895926246a988b9864942ad0d22218a4347392f12637495a762b654c1d4ab0634ec4d56734635c468af9292866588e8e21112cc9b0b93149588bada39d130d718632ca7925129504a991715a3a46ea1626e48c629b625248c6e92538ddb))
(k 7 24 0x50ccb26a2dc4d4db27623a858a7a261bc4ac8994329c32c74a82282a986ba4638c42c899231c68b847858a1a2dc5c8e726e688888d723a44c6a8e92b261895888a2648ca692f28241c5b91f1d25646e919113246688e70c32826b93110d2264ac568e753c32ca711314e8b8af9b626e5046aa4a38c8b)))
(br 186
(br 69
(br 33
(k 8 31 0x4c4cb2222cc558db2165049b8679ae38c8988598624abe8be871a9a35c61ab209a314a10d51863e898a46216354b912523e9d87199239c5b45288d41453c44c74aa63549d9291925e8748ad4644ec6d90b19244c738c34342dc749351ae42c7183e9721ae828a14745b44c88fa9a4f49291926241c44d3713d1f435cab0c33a44c45887d1ce33c8f10f2b432c749aa246354db0ab38c35c618db2761b6539311ce8683a50b16e39c648a14746111d0d742c748a18e24c49b83298a14a5091313d4642c4ad0ad2342cc658fa21620e6b93b21c2e4678cb18644c9893628644c568ab18a2dc8691955444cc914322e354bf1131d2918829c639c6d90a1865647194f1ce4142dd1d0d51c61c5171234bc6b891956226ad874a2219644d3b0cb1c644c8e8ab4ac38c739113141f456a322762ac898e7186868558b719e3a50b1b65a8dd)
(br 48
(k 8 23 0x8f90d1434ac6291114142c6d8e313d48c4448691715642c91a761b648d310ab17e898888b72824bcc90db14f4146492526a8c8719192463a456871286354a68b720e2349894f5547389e8e91ae4ac3e8cb21617a8996d2622b44145691e1d2a68688e94a448c7491915a1964954f1ae4f4989721963a4d50c31266d8559c61ae2da4c8d124a2c4618db2621b6538e74343a441c8d216434b68e3474011ba24a44c6191f20e2cc918e91ce1366d8529591aa36d3509b1d23184a9c611a8e8ab0d12763a46d8e71925b88290f1562cc719131ce9588994f1b64c4738b93142b4738b920a5b46d931464474898e315a6b84a4d724a2c2628c321a33c74a1637419)
(k 8 29 0x9488116e3146e943246464205070cb4147388c8652cc50c9591318a39c8f0e93544ac898c3434294a091d2764a4958c32263a4678dd42c4a46e9191ce8b8958b322648cab098aaa374e315925e41c718bf2465ac468c523a2dc41491a2222686868a6242c8b8988e3324928dd10b24644cb6a322b23728e96d22248c8fa8210b2148c8869864c4898b91aa4dd4f04fa1616e978b920e45c988e31ba1869185b90b47457c9b8dd2462fd132d457c5b8869862ac9789f19e3753b0748cb22649495a1e4dc8b98f15617c4797f1c611332d1f06b4bc50ccf0b32642dc9591353c4f8599131c633c659ae16638c388d5162538898e31665f83e89da7a2f44694d1aa3a4869860c8e719c2b20c93118a4345e94f36c18641432d0d2624ac838e916631441d0b12b32491864a2616e44cab0a9a164c5190a0a1633c619ae39c30cdb082a867183237473)))
(br 57
(br 109
(k 2 2 0xa78c3)
(br 54
(k 8 30 0xd1076474529130fa5dc838dd26235c919a331e18c354a0956564738bf08f1861326591f15a2f43e8bf1ce5984690b10b1baa99261aa54c8c8ad15637474a2e0c639c5598f1232cc9b0711363b8858ab1863a49f06a89332c6b8ab1ce9586e90538c4ec828a9a3a246989591ae56c50d2b17239c6e882a32256598959562322228b8ab1d2344928e744c226344cb0a730c738d724a868464cb15a15a4c8b722e30c928e91ba8583e2a639ca18c311d38c598ab0cf0bf2221ecc31c63753b0929c62cc73a561aa2625289922621a294c90a530c6b86a95a2864ad591052cc5c8dca3a314cb14d2b20fab697d16e2269d8a51724748b8c31d23750b0c421e658d724a21e749191054ac9a8c52223748392306b1964acb30cb2465589d9251ae30d0d0cf0bd50c5f8931ae2ac598e744c4345c92b21e2b48c8a0a4a44c44d1724630c748dd42c45c6e90538c19)
(k 8 24 0xa987b09350c558d716639c3a4c311338c24c6290d1c648c738dd4ec38c4c8b314a39d2b14f0a511ab6886a7644cce93d11746433c6a95a20e15e4c461a2e5b8b31b94746299607d26c4c88cb725dc618b126a29e8990722e494748dd42c45cb5887a563a45b8d128230c8f861a6e3143151110b1a2838b68a70c34dd0d0b921a928ac92f2da3145992522248d550c338c7384a47d2925f43d94115648ca68a517a474468d11c68287483d9862ac858e34d44f486a32374310e91864ec6491911343435d2b1ce22248c749195042ad0510538c44c71a0e25638d2509318638c74a2e1d2494888810e226c3484505a12a2e89929a294112a18c913246864a322325691d18a2cccb14f282434899190bd4949191d22e30c74a1637461)))
(k 7 26 0x3d84a52b2ce6588717235c5ac710cb27661865ab663c4ed3506591a3589290639c414e31231c64acab1432cc6d84dd670cb4ac5592317e2cc838871b639c4ece326c2ac9f1290e236c919131ba2ac71a2e1c645c54d5922236c5c8d11ce628558c31c64448b96b0bd1ce9d862a1a3745ad1918c32c8c861a463a4928bd1b61b6868e31ba5b882882996434af92517d504a992322615a8c9171d23750b)))
(br 237
(k 1 0 0x0)
(br 51
(br 69
(k 7 23 0xc517e27c6792f15618c5b90b0ab35c35440a4a14a4c88990d1d26186a8ab48c555351ce24a6d864a3238c60c6d89923e3442dce914e276a086baa62ac4ec748991aa41c409052344a46194148c2b6898dd20e5648ead61ce36cc50c526a8b867a560994ecb59232b22ac958e718c5aca09491ce4bc6d91727ab68e30cf16e37483a161928c8320324ec6791925e45c5590722639d4f)
(k 8 22 0xad86b9962869591926a31432c9195618a474528e713e45c9a8dd2469d8658d516e2fc739361563145886797e2cc5c8e744c5048b925186654529591ba858628cb0c342c4988f8f6216559a30e74ac5391326a16e32c59931172224a78e726c42d170c31dc4746182d21a45c688a71721645585d10220e528dd18c41c5b8bf1ce3446191a11a30c7389515a35c4d9131c4325190c4264b59252623445c91329e16e8b868a6a29c26d2b0b71ae3a4ab1ce2162dcc30ad19626c828e222632c928c331454c558e917a264628811aa39c6191a4647912b38c30cdb))
(k 1 0 0x0))))))
(br 109
(k 3 6 0x70c18261a76554918e3)
(br 113
(k 1 0 0x0)
(br 225
(br 186
(br 57
(k 8 35 0x19e26c5295b25e578b731e2ac5b52b22e1dc8c9962c4494ad20e48c45cbf1ae2764a48e9131ae51ca99111624ac918e22269a88f986314738a196616630c6317d28233ca698f25e4d4bb94722e2349d92318647474a163744344792927a4dc9291f23224c5386aa622e4bb91d20e54c748dd0a996e6289f17a44c588ab10760c42cb31131665f831925222344d707b1966187491348c1368589196633c6e9070ab35c6888fab61dc2acc58d72e656da30c32b6b38b995927c8b86194e24630d6b1132fc464a18b31ae9586b90724c12b5ccb71562b46290b1ae45c5991f186658c239c1314312f4ac9194122e24cb593b17e15e2626a92921a2825c91d0c944c599191ae314cb12b226a78e711f2a6618b086a9723a46e91942c190932ce23a898b31565ac8b8658f663c3193b13e226a985b8d519295832d43226a78e710d2324946598629a3749291942c31)
(br 33
(br 87
(k 8 22 0x4ac858cf1ba3445c8b314d26233c378d723a44c434c921641c598b91566586a97e22632c858b330c50c5c93127647c958bf18648c41c749251864ed1308b27644c3b92b15a4bc8595b11d45cc790716665832196159204898e933c5e8c916623c5c8bf1622dc918d50cb2ac32c599866088986b92542c748dd1a229c618bf0c31364acb30d525e286959a330619e898b315630c4ad3b31e658621964ec9592f2a62ac2dcc31ba2cc8c8559ae56c8e8931364d4918618cb2b64ec4da2624630c631432322f474a16308e7)
(k 8 20 0x22626cad92313e54c5584fa76136c78a1a2e136958618ab18c49474a1614a4d456a3231462c4c523166324868d517e1ae4445f8b31726188588f20e29c5fad62522952b0c317e3446e99e2825349e90d252174ac89dafa474475130d52b4cb2d41ae858589662dc9d8ab11356c1ae85a56119504a50bd1663e8959a2246b586ba9e45c538bf0b727647c95867ace4bc858949ae2acc1849b1e45c2e4b332c18c8995322e2cc5f8d72223448c92512542c919860c8e7))
(br 12
(k 8 30 0xa532c5f9531662c4648b71262345e97d15644c738c313b2043a50b10b27a959231075343a44d93516e42c9594d2b29482e8948fa24cb891925e5f4858ab584534659230cb50c89907222232858899d212b2dc6b8e71964783e97d5846112b24a32c9b8b091f30c9191311d41c44ce91111d2948da0da4ec9895922615e8b95a24630c9590b10217244c6b91d2ac2ad4d19623444c74a5217a56c988b12529b88595a338839431d26a8dd12f16644c92889a8639d0d)
(k 8 27 0x6335c6885f1721c44391313648c7489f16e374324c50cb29c50c898b34c42ccbf10d22648cc311327650c8b94726a56c5389f0e933c978931ae18c264408d530c2dd5318a24a3a50b1171928c850ce918a2766592f1ae08c29865a2610e5989313b226618658b31265f95e1ae2dc5388f12644cab1131d2918da39c50c8592b2a629c8f8ad1a241c748bf11d44c6e88589b2325988598a1d2918e713c2e46b93113e2c45289317e33cbb91d276192898e707b226618628e92ac6e889a4630885))))
(br 66
(k 7 19 0x4ec5c8c32262f4748c51134748c88291135c35c61a163742766190b0d72269586e92627651cab23253cb58c510b2dc354b087d0c34dc44d0d1134749e8ad32c4947488f45c23a8997e20e3a498a46218464bd16e2c4648c52464748988997e1aa2dc4985d21a474c185f2262b4cb0d70cb44c85986ed89893b12944c5889f15633c958c525e4446190b1ba20e3a5231131ba8e85652b18632c9891d226314839ae368e7)
(br 87
(k 8 31 0x658d729e464a98c50c62cc4d89f23a4ec4ecc316e24c46474a161d24acab0ab1869186188ca163a45f87492527689845898a5659cc29172b62cc839960c850d132621969d9590c654cad92b1362dc8e8930d542c3544f9721d24acab0d720e9196a2621169d95b23a4344d89f0c624c4a5131662f4a989298621a6a8ab0e9232858658b320e4c46a9722164a4598bd1562866b96b4ac6e86192b2fc41c98a46d881bccb0cb204474d718a4345988f1722fc5b9231aa196558658b330cc11ce218ac94f11a2fcc78d712660cb995315644c8e93b2563143189f14148c598e70cb30c53c598991862944693b23a3a50b1ba3983545c90d32c20cb713e4ac918b311330c26c630cf20e1bc8f9372b64ac6288306f26ca397729e5cc4389f0964d4c186316e2cc44cc32460985993b54c4ec930d722655853cd72b233c4694d1864ec8ea1639c6d)
(k 7 21 0x13b2b235c4f90d50cc18b328e20e919530b916695977143256a784a4cb2fc8e8e711f1964dc6b92f2223448c92530c2c4ac87496a324a78c326a4947391d44c26a6b9292322825c9432fa2349d94d23a37474a16166222928990de24c5591d27645ca78a717e27644ca692923a434478ab172314cb14d2c245c5992f24a282858d12464446a98639cc1))))
(br 168
(k 8 27 0x11359c23c859ae47ca98898e90c64c98b0d71729d889a5621630c7d29e41c4acb709b1dc8b8a70d525650cbf1a125642c59cc32264748399639c30c5592316e26ca79771264ac7396618642c9f0c31ae4bc8996b1ba5dcad8cf16e2ac9d89492f4ac3753518a1d230d0b09798623a8996b1ba5dc678d70899969d81f48d1722cc6b8711864985f8c61869a86598a2765b89dab62269586b91942c3a435d3b2ac2b0c31ae4ec8992b1562cc6291d26a4645b89592542c5649d9131ba534ad92b166414558c523a2269a91916e1d24950b0ac850a197e1072d4cb126186598659313149785fad613b30c630434ac8c830cb51d26789d96e19e6b8659132562cc628b72762d845c5b996ad8658b319e4d8619561ae4ac35d1942caf0ce25e32c898e92322ac67867ad631430d4d20e37450c978ab2cc50d5b16e1434bc59a561d24650b0643a48991d2164646eaa61133a468a4639c8b)
(k 8 23 0x14325e4445b8e91ba41c20aa196619ead8c50e948c7385696d19e19e8693d07b27aad89896629e8e90732c23a658e90e2464928e744c2e48c8dd1d285844ccb25e4ec4948f9132226189d8cb14c4ecd71136241c53510d16b44c538dd20e31889a32136ad86596e2869586b95622e628e7105192464629111ce598748d51564a4af95b22e4d52314f232264a994d2524446a91d1d2858da186252898a0a46186b598f13e4ac5f9170c354c9d859d4318a48c2cc6331e27ca986597e1aa9d9171234ac310c3226234958b31564983a48d27651c9592333c4448392f1aa3a4194990992624ec9181698a3449594f1c431495a821864f8598d711e374378cf15626c628c625e4452522e3684d94f276234ac91d2924ad8911326e9a8e712b15b48c6593528e30c9d96e19245d1912542ddb)))))))))
(br 135
(br 150
(br 189
(br 51
(br 113
(k 1 0 0x0)
(br 139
(k 3 5 0xb9a563a473923)
(br 167
(k 4 8 0x2e6354a1913222494838e7)
(br 109
(k 1 1 0xa5)
(br 72
(k 5 13 0x24a32c494d70b3264898cf1a21a2828a0a3a21a9d8658bf1a2414a71ce2162629d92323a44cc3)
(br 12
(k 6 15 0x20a6b885a4a26c35d4113e2dc414b91132945051d1414ec35c65867a26b58314cb17e538e70811562e4738b71a254c948d521a44cc3)
(br 207
(k 8 22 0x65852986234a089196e186a98898de26409c930d62269d89f25617226c958c32cc1bc619561ae2cc658bf29c2dc44cc31ce4ac498b312b2ac630e7222628619251aa4a46ea1619648c95894a2639c8581b13e6fc32c4650b13e2f4c31251ac4bc6194e1864c885aa612330c979535ac504858c31ba3a45992612330c898d72163d8988a71865584c9412229d86225648c8e953276294295130cb10744c5bad62328586ba4a19e2328590e22632cb91ce2864448593729a3545b9863084951316e16e749431294343a5111132224bd3b0e731432c95a32246558b59251aa30c948dd42c6d)
(br 237
(k 8 23 0xcb23a48c898599325ac2649327624a858748992ac32c5f94e39c5648891926227c898d530c32c5993124a1928986599e4ec5c87495617e32c8294e39c2c4858991ce2dc9490d13e44c6a986188658929d242c8692b2261f48c8658b320a538e709914332c5286317a5346a91113e618618cb18a2dc5989f0d64ac739a223a4945b931131344325130cb33c474ab1722269d85f8d70ab414a71ce23250c9895322648ca68b71aa6186225632c5051d2be1c44c96b2764d43a473a2615a8c8898991aa2dcc30e722262861a1622639c6ba4a1e8c21962466197710e1969a861ad654c6b86b25611a30d1308b14330c1d88718c4dc88a4a18635c868631ec39c5bab610550c3592b2264d44712911d2e48693725639c9b0c31964446a9074ec444c51431ce4ad19123256558a98c5196504618dd42c6d)
(k 7 22 0x16e2524952310550c2f52b2ce25246868a3229c246a1986246978a0a6a0c352432d2b25eb58658e91aea68928c351c30c89a6e18644d53143256256899230c315c30d5328e2cc9303d06530c5b93525e39c30c994ec30c8e8e731448c65891a56494749352325586288b0d19ae928c32323750b)))))))))
(br 21
(br 113
(k 1 0 0x0)
(br 54
(k 7 19 0x91a222dc7495320a4a430d3b0cb4348c94f11e246958a18e918649473a2624655854cd72b24ec618dd162858194b318621a658a50b323c4089a9aa1365c88b98a2262cc7488f18c7389593b2dc2dc6a8812a6918869312ac4a447511172504618dd162858321866d820e5ca465849b93b21a1963552b11e21aa98658e918649473a2621a4c4ab058a4a524a09292323750b0c336dbd)
(br 30
(k 8 23 0x89867996494438b316e2261d89f22e54c35889ad618c3d8ab1134ec2dc5c8b31563749311924a858e70991ae252658b72a642c8c9131aa618598cb14a2e455841a76226358529132462c4348872a62cc558dd232498558f616e4ac7492324a4d89b92542c738889592624ec9495321a46489986de8619b618644c9d90b23e1966b94d2a63a432cb91ba41c42d5b1434ac35d231131ac30cd118a1724344796629e32cab0cb15644c388b116639c9b12336caf)
(k 8 25 0x11d12948c9b92f28651ca788713e54c318a98d6226b58959262263d93b2161325584c51d45c44ca71ce14a1ec8c8d11ce4a4869530cb44c6a9862766d84a52320e24c748e71ae4d450ccb14f46448c82a56246a98568e914e39c92a261ae4ac9b95342c4ac8989b28e1ac26d3b2b63144f89d8c65ac738b724621a44cc30c354c2528990d1ec3144d8b30d748cab0c3125232659232a62dc3d96b1ba8588629e6d88f92b0d732c97923129474a9892a261ae47c5f94322651d6b16b2829d85f8cb29c32c748ab45c4645b8d7156a78e71b621a44c6d90b2462e45587b1aa619160c87f))))
(br 9
(k 1 0 0x0)
(br 48
(k 8 25 0x3a4658c329a51ca19051562a6858a710b1ae929171132fc4754f0cb22650d2b1072229d8899434342fc888d516e3a4931ce0e94a4558b92564347396622214e8e8cb2764ac32d0518625286895a3239c53447d234d432c749351ce495130d726e4aca09532324a46ea162464ac4750b45c071c60074ecdb0b719621a9d8d72b64d46292b1562565989da3a1569188caa639c6188e8a49d24349a8e724a898918c5a564646195326e4a46ea1622e4ec959351ae126858c313619e30c6b8bd26a4951310b1869186184999623c5b8e92ac7382dd0b2263443587d2561c46490d1ce5988e919262234568e7222629222466d8e310c4746593b14a35c3a468a261aa9288ca161d24f865a2e226a78a091920a9586a867a265f8e707109b32c8990b29a3548c8b730c48c749112165045051d0cb4ec44d4f0cb4ac2226597e39c444bb89924627ca68d516e618658c31ce18c3496b10e2951767c7184353136c31)
(k 8 23 0x8699648c7491917e246958e7143256598658e924a39d130cb2561ae61a820b34ac35d372324a48e9532463750b08599650c88929166252918919562229d888aa628239d2b12b35432d0711f20e8288e93d3a444c9da1a2d86195b36c718354cb2263a4a091111329444c74a3a28644c6b0d72ac2ac870ab1d29186793639c21665923226354c312b2c24dc6194327626a8992921a1868c88e9d21ae47452a222829883a5132624ac739a21aa2dc598cb2164647492b0d722639d250619aa54d410cb22639ca70c31ae56c8c8a72addb12b1962ad4f0bf25632d1716c3f8ac8e9137444be9612a64ac30d0521a1d29486592b46441c749251ce898958c35044ac8c9252b23750b2447183e95b36c31)))))
(br 33
(k 8 32 0xd1953192504c595b14e3145c8af1ae53c48cab2762dc4ed1711663c2dc9f0c94ac4ac6591728e22c9b98b13e56c5b9532fc444b312330c44435d2520a4750b1ce27653c4c9b61962cc858bd13e2dc2cc44ccb16e4c891a6224a558859725048e889a9e2463a5171ce2d632cc309b19630c8ba7625644ca98bf16639c6194e1834ecdb73c42c4791f0f624c838bf12532cd19230b956c68829a5626c2e46191f5ac264ab08f12b32c6f0cb186538928e944c2ac898c353c42c748dd2468b84d9b627642c558cb22e19695861a1a23a59919143186a78748c334442c9b0e9196898988d52229288b93725648c6a953276374838e90c343432d1310726c35488a4a188598b094a6d850c9599630c899351ce53b9ec68e31cc3085b)
(br 57
(br 198
(k 8 20 0x4ec4650b256374748d124a1922c48ea6223a5c8748cf44c738959131cea789590b0b326451dbf2a6136918931861969d8a192b2463749a91f136b58ab0d71962dc9189f1bc30c6b8b1172354ac93517e5387392544c4ac7393523aa786214126cdb13b2563a46e92345c71865861a1654c379230e950492891a6220e54d3b0a12829589589d99630d171532862cc73a9e24a2ac5990b26c53c4152b24639ca99a21d232c92a2622e4c4528b117263c5f8e72a62cc9a8c329c71830d3721a1f47192336dcf)
(k 7 21 0x2a6172859131d24c48c84ca3a27644ca711353c4952b1ce0624749193b30c50c89a1a2b25dc918dd20e47c4953123a1965c93b21a232958e70cb1d24951312b226a78ce10d4ec32d2b15654c8892f1a248c74a2e29e276619b63163749896d23239c689291d22168291d13553c4a48e93544c50461aa60b3256658e717e30ca70e9216584a9a2e1864aca99174ec32ca192b226868c192324a294989b6e78e3))
(br 216
(k 8 31 0x4a4c3216504559532924d432cd10de4ec4c9171d229ca783a5532ce8986a9194ac50c9b9470fa4bc228992a62b2a0889a3a4c4a78a716734444d3510b1869d8a190724aa485fa2e1aa4652b67c4aca1a1a36c23a6592529a50c465110cb0bd4944ed112c22ee4ac89a32e789920e20e6a8929313a441d0512336c50c898db43491065a8642c4c4c32ee56c8e94729e23a4d51312b4ec3a517089956345230dd20a445530cb26244d0d1b6c68e30c2ed8b61fc27813)
(br 204
(k 6 27 0x4bcb89350de33c859672be5aca395328247cc793b13e45c5f889a9e2265388ca5625632c8596e2824946a89b17242c8ba4639c0c69d89b16e1ec65855ace4d48b95322642cc31612466d8e3)
(br 9
(k 7 31 0xa395f2ee44c8e95931639cb5873ace60c3d92f31e27ca98931412ac30c6a9134ec32c619322264ac7393b56c2ac598d52a6345231410d749461a1625644ca712b19629c91a2e2f2504bb90b37e5ac9291727644c44d4f0ab1661ec6a94e2265f8898811aa4945ba4639c32c4c53b21629c899861585593136c26c9591d2d656ca991315621c4752310529444d3b0c50dd2dd0b1ce2862629d90b226618619b6458e36ad8d)
(br 198
(br 45
(br 109
(k 3 5 0x1412be22ca78c3)
(br 113
(k 1 0 0x0)
(br 87
(k 6 19 0x2eace4aca99431662fc738369862a69d8b70ab1865c49a8a10ee3444d8b32b6318d1a1621630d8f0b32164f89d92b45c54c55a4628635495905435cf)
(k 8 21 0xd523a464838e725e276888838b348c748888d5216928a7885a321ba9d91316648ca98d515f2a67492b10723e828989132768686a911495ab0c31ce3568994e25632ca7a2e0c8828cb1d22948893123a48c4c5411324ec6286ea1639c4348998620e47473a9e282354a7a4a1ae24630dab1ce4745f9291ba2168c91320e354216d592b22665889aa62a674850a0a2524c4738898cb67c92a1a0c89590b15630c4392345c6d14318654c65861a764ac4ad730e72cc32cd522622683832c7d10e7485dcc3226868989131ae39d2516b21650c738d713130c4aca704c98639d3b15325655873a9e20e3a5130d5222928a792b12944c739a236821a9d98644c1d8859361363b8e714332ca7844cc319626e8587391349442c9f29e15885a2e18631465874a2642c44d2529e2768b88994e39c42cb710b27dcf1732262ad2b0b71861f4958b91ce598622523a46a88118a3449895348ddb))))
(k 8 25 0x204928899563a46e9071ce102658528c31969b85e92912a324508b118a5986b8cb15639c8f0cb23a5c8658e93541910504f4a4988e74344ac858e724630c47a2e1966d8e30464c3226226928d10d64ac2ac61a1639c50c8992b32c26c55861a7644c2e4d10d64ac4650b0d7494738959432266589e1ce15665a9e17e4ac47a2e25642c7392914a45ca99410a747442d6b10e26261895a9e21a9d8929192824c4ad9562d653c688e7186495130bf1aa22655a46368919b618a24a4c4a191130c3596d1364d435ccb14f4644152b16b1533a48392544c5ac5b8b329232c9594d27645c618b12824946ea162626d83238dab0ac3f8af))
(k 8 23 0xcb16630c889352b64bc8291d22e2269d89f0cb14a5387495617e95832cc31d22ac9599e19644cd7119186494508d51922dc59a1639c26c919b638c434898dd186464749251ae2329589b92b42c495311ce0b7196b58e92822e46886590b35c4acbf0e9192898598e92647388990b246354c30b5a4632c9b92f28e2262264c956316c789f12342c2ac6591321661892a56252a08748d111330d5312f13e41c889534edcf16c4c48e92b22639ca716725648c5fa2e38c294db1432e64748389d9b644c738d553ddb))))))))
(br 168
(br 177
(br 96
(k 8 24 0x50cb918a41c688cf1d23741ed1310b25e4748993b32c32c4a4c321a21a498b914a23cd703b0ee4ac678ab2764d86597e39c30c8691314a4646491d18a3746a83d97e2164ac9d9961aa838e910b4447390a29e30cdb1c620a4348c92b11d44c7488ca2239c2ccbf10d23a324828b922230c6293b32c464738b39862ac658d51ba41474a1618653c9d9b638c3d12226e232858e918a41c3b8b309b44c29d171aa2b68686b8b32329585997e39c44c5992b1193248294f1724448586f1864eccb14f27630c53d5b2466d8e310c42c4f8cf24a20c1f41f52b0a6414598291624d8344cb24a3d8858b3114294990b919e558958b31563a4930cb1bc6a85594e45c1ec6597e4ec7388690b19629c8f96716654c9198618a53c919b638c5b)
(br 66
(k 8 31 0x6b8cb28630c9d8b31ce1294952312f41429c598ab26432c408712a64a45f8dd24c474d50d541c32ce91231d28886b8ad1622cc9891d29e354648c512b2dc47482907222355230a52d62ac6886f10b35c9d9721965391711314e284408b113e1ec6a9172762e4bf1ce24a1ec4f96722e42c59ccb2fe5aca9986158598d727618a494678ad1a26582dd592ac504659591bc3a4d51410fa2045c9311ba4985990b23a444b3a9e1ae539170a71964146a93b28645cbf1ce0f62464d89f22e2328589daa62ccc30f42ac5e8a51622e45b895966166a7895ad60ec228898b335c4f84c8c654c33c5ba462521968ea8224a1962986306641ca787d1bc504d51430b92dc748dd24c41433d252fc2cc658b934444ca713145c9d86a8c513e29c5591917262cb386ba1632c918b32a6618e716c26c59d0b19650c9b84d85c9ae9d8b30b9196748928bd192958958e93546e88e8c3226868e710c6d8e3)
(br 21
(br 113
(k 1 0 0x0)
(br 90
(k 7 27 0x6b8f668ca996731642ca78771232ac42c932b64dc2f8a711e41c3a5130d624659859a5639c474a78a527a4dc8391f15644c988c18e23a4868a1a0a2cc2ad1914330c628b7276658618cf17e1f44193b25642c5c89d8c32266584c8679966b8e71fc1863d85f29e4dc3b88f2d62165586b12629c839132562cc42c5992b56c738958b92624348e93b226658da2562cc5688f2762945b8771ce4d8db)
(br 54
(k 6 22 0x2262cc97905222474475670a524c3d9411ce19661889ad623ec79530a19861eca98ad20e26d3b0b327c8b8619560cf4948e8e71d230d0b061a626d89491d2162ac47cc318a3448b90522236d23)
(br 30
(k 7 20 0x464156859114945c88c94753c53cb70cf4c44951d10b4ec4ac8e92f27647c55ad607d3a42acd720a918658cf3442cc898cb2564ec9b0ab27635ca722e0ad20e8987b13e4ec8b97e39c1aa5f91126e172868d724a62c2ccab1364646590b30c4ac2653b22e48cdb)
(k 8 28 0x2262223a4ab10642c2cd2b11126c9d94f12b24a44c749411aa50ccb10d16626c4788118a2e4d114e45c32cbf1ce21a264889251362ac8c8cb216618a793b36c1966795b1665dcaf91f28e53c3d89f0cf26cb58e716e48c8b8c31560c632d3b0ab27627661aa6156256658e718637474a1615a4348b8bd36c4311d21625ec79a30f60ec8f91910630cb595322e4ec32d2b1ce14d4acb7061a764f85b90b29ead8a19662164ac30d3b18c4446598a15a2cc5e8c523230cdb0b313b30c6d8899d291844d2327642c6a9171b65586d9132864ec958b91ce4d8e627644c91889a9e42c9892b0e924641c8c8c52da5049791123a42ca78d716211432c6f06a99633c6b92619e86a4a1963a48c9a20c932ca722e11d1928993b2fc7388889921a54c688b33161a2919251364646590b30c32cb086f26e254628631262cc5e8c336c31)))))
(k 8 41 0x17a2e4a387716250c3189f14a2645397d26e256678c917e3548b8c51a247c839311663a49e95322637432d1d21a39c196858d521a54cc30d5132374839172569d86b8928ad42c45d1907d3a44693d2261aa8e93b21a39c444c31ba21832495a524648893b1861d28b892a6a39c27c8ba3a1964ac6b92f22e2e49d9432fa264a98dd1d2858622223546589b21682835c4316644c8385c9d221a9d867a2241473835d3b2162645989b30c44c5c8d723e4d49791119221a4dc558c9172474c78d510c4d8c794a2dc6193b32cb50cb16e0de568bd1663144c8c336c7189791d2fa41468889aa624a948e913b44523))))
(br 225
(br 113
(k 1 0 0x0)
(br 9
(br 87
(k 7 26 0x8c92913253caf94726e25e599112764d4828659ae166c1867ab618c55895a4621a8e855aa624c73822ccb30c2528c90d29e3248e8e744c50c9792918253c598d507332c5b97d11a5349d90523a39c618e942c30c8693715623cdb)
(br 57
(k 8 22 0x8688fa8657c979372b635ccb166252414838d522291889aa627635cc305c95a234a69052763745b88ca3a3a50b0c910b4946aa5609f49444ccf1ba35c628c91664442dd1d1134ec50c59867a26868898b32fc8289586b9563a5231191961969d8d130c311ce0cb30cdb0c51722fcb98b71ae2ac3a5230c61d24f88996622e869050cb1ae5acc3093186a986588d20a5345293b23a3a46ea1624a45d2b119119474898c51a23a4678c322223a44d3b0d14146e8598c3226868408cb2222c46192b0e223c839aeba8e70c336c6d09899639c5989908a2ac8e8c312622e50d3b0e93445ccdb12b18636ca389360c3a48e8e744c24c61aa625618c6d94322e2fca98b3126918898e920a474738c329c3d)
(k 7 27 0x889311864749d9051ba1968988fa9a41c30cd51131727481ed0b0b932c9191315a41c478899d235444d2b1baba829cab15a32c6893713644c6e9070ab3a430c6589b1d25c8828c316648cbf11123a45c8f1071d26a8ce2862cc898c3434738619b62822169291f20e354648c532a5dc5b923172474988d10b344c5053b1435aca791714e2fc29433d1d13635c33d1314e414648ab0b92cccb0b31962229d8bf22629a5ad0d14e618e70c336c43)))
(br 69
(br 57
(k 7 22 0xa193b29e54c54d130e948c4f8659662766185ca1639c48cdb14f2862fc91a2e25e39c5994e23243432cc31ba3a483ad619633c6190b1aa3a46e8b592516686859a2639c6daea29e44c619ae16644c7495624644c749a21aa4946b8bd22632473a560c9b1)
(br 90
(k 7 22 0x324628b72326586319e2ac4d8c31131d291874a162266b84d90b19241c59a5623a48c898bd2163a46e891a622265f86599e21a9588990b15a41cd75d44c447c8ea7644c858679ae196828bf0cb2166184190b2262cd2b10b48c5595e39c430ce2163629d907226374568d89d213b30ca1a1a1964445991913650cbf0a5186475230c91aa2952b0c331430c748ad1565b8e776c6d86d)
(br 87
(k 7 21 0xb318644c748e726a414355231131d2948658b34ac318898e7262475191261ae2e474a16246414738ad3443a4b593b21644c44cd720a4345f89d9861474958312f2262cd2b0e9256434688c354c42d231431d244c6e8d720a22e868d112f21661886a561864acbf10b48d751ce218919b60ee44c5b9560c9b1)
(br 66
(k 8 25 0x1ae30c47d3b1ba19698892a522768995315a41c4651105c98642c94a462264946e88f17a4645691722242c0111924a44ca68a72ac6a8b285ba4a958899d20323446e8e92566789594316630c58913434278c5889996534a094726a4bc2dc9b2464148e8cf16125e619530c316e50c89a7617225e61ad61232dc89ab61d233cab11942c474869192162b4839ae2163a491a221d244c658c91aa4749d88d10b444318c520a4345b89d931226618528d516e3252b11324a344748b348c4f76c738db)
(k 8 21 0x1964ac9191320e166888889d241444c598c918a27d430b72d6498988c617235c8891d46448c899562b23a4618dd42c47c418bfa8648c68d1312359c4f89195611e8b85b9d228644d0d0bf186a98ad849a8644c6496619644c648b320e9588639c4441ed0b1133a4464812861a2828d51ba226868898c51d29188b90d1aa3252b1ce23230c9191315a344838899d21a2828d51ba15650d0d0cf19635464a5639c430d7226226a193b20a18a888dd29a41c504b59173a46a889a1a226434738cb1aa958daba86190522220a9d91d23e4c46e91315a41c4c4e912523a48c748952e432c5f8ab23c3a4d50d719650c838ad16244d0d1ce338619b60c9b1)))))
(br 33
(k 7 20 0x8995b0d72ac35d3b1aa50c6e9071663a430d0514314135c9a95316d4dcac88d276414a68e91ba858414c31aa494ad94316686894859a4a45c838d54ac4d4899291aa286978e920e2ce9b89ba0a4348f897b1e23e45c889492aa4a4979072b64dc3994f28644c1da76226494558c94accb1ce16630cdb)
(br 30
(k 7 22 0x53c6b89312f42c9a89aa26226c186295651c8f8a18f628ec788b8b348c47489aa62164f842cb330c1865f8ab1969d8558c3166318858e725246464a562ce2ac3185b9664ec958e726c48c619b613132c8591d03624c3444515630c6d8658659869d8478c316e32c6d89f1bc2cc6594727626ca983b13e30c5313b16630c8f8bf29c156658a723a21c6192345c4aca193b1ba41c73a9e119324748e744c67)
(br 109
(k 4 13 0xde8b91928e23c8890726e494355230c35844c89b)
(br 24
(k 8 27 0xc315620e8985b9371ba858899d22d686859a5639c4c44352b111262ac8d718641c8991d1174eccb0c91253a4599111534748686b4cb4ec354559194ac32d051ce29a18ca992530c56c6b89908a30c52831aee48ca68dd1d285b622da5f4a493d1ba2ac9894729a3546291f20e464749432762868684351710b4952b11714e2ccbf08ea4a445231ce1492cc8b862a4654cc30dd14282845ccb166414619a2ba8859230b935c678ab1193a432cbf11d24688889a76216828e710b30c35473a5616e2ac6786598641c598b11ae44c4d8e743467)
(k 7 24 0xa18d71922ac568b3a2648c44d5317a2e4c78c517e156598e70b32dc618619174ec1966a8c91ce9586193e0bf30c9589dab63189b92b2524746a9172c25f4a98dd29a3a50b1252524d4899231d24444353b23a2563189f0d11ae2fd530c922259865a0a39c4ec318cb16654cc30ad2325f48e91129a3746a8e942d751131373a48291123a5cca9865a765ac61835d251863a50b0b31aa958988c316235c89a1a39c67))))))))
(br 207
(br 113
(k 1 0 0x0)
(br 109
(k 4 9 0x13524a30c732b64bc4ac928c316c59923)
(br 69
(br 57
(k 6 16 0x47c47c689862b2919312163a46e88ca2617a30cd711314e5586190b22632cb30c32da2cc89a1a0c8858cb192958e7)
(br 45
(k 7 19 0x16b27624a859131ba41c6a8859d233c49489ab60be45ca491d12944ccb1230d742c5592f1a233c9d9051ba41c658d50cf3a48514323e4dc7493120a56c9198b2a6232898858cb47444485a761d26a8899563689da1a22642c64923166958e7)
(k 8 22 0x42c21ce913e2fc918cf1232046a8ab11343442d1114f22642cc314325e4c46591f20e434d70cf21a35459a5639c62c2fd292c24dca98dd1252868c8948cb44c83897898a327486b8c51968888588c9d239c678d71532fc42c931134ec4dccb12945c4c543081415750e93541ce89a1a2324348995624a354949191ce958658c911d2dc858859862542dd5b0e948c194478b72fc44c4dce917e50c9895b0c928665861a761ba82aea24644c4eccb11e42c6e8599d2428749aa1d22fccf15617a30c899ae0834ec89a1a23226c8990b1922cd2b1ce2188c8cb216374898989d245c4dc859132c292892a561d26a85994316244d0d1ce33832186186659132462e4568d51563a46e89d9134344648990b19241c59a5639cb5)))
(br 57
(br 51
(k 6 18 0x23a6586295618c2dc9b1251d28588e8cb504504a513e12a5c8948ab1369888ca5623a4ac898d120e21c5fa9e0ee0ec598bf29c738a1852a166186189913e54d3b0ab2764ac319231d239d17)
(br 186
(k 8 23 0x232859131ba47432d3b0cb43442c6b9861865f886a5641473841d1d2224ac8b90548c5dc858a196732cad8ab20e2a68989b0ee27c4952b0cb444748e71112cc42d0512523a4ac988ad22e4152316c42c434cb0c34ec42c6312a59c18ca98e235cad92b0ee2cc2cd131560c914e344cb1568c8378931d230c4788923444c6ea6a222628948d52a63a5230588762cc958e70ee4d8da2a613e54cc3196246a191908b9969589291d19253c538e744c494618b599639c9497d29a354748dd42c3446e8a14143108f8cb4eca183191743448d350ab0764d8a99664641aa65a562524348e92525653c598e744c0b92f52523a54ca6905222354748dd42c19)
(br 216
(k 7 17 0x14312542c898dd17e35c3b89f1254ac598e910b414738598ab1d230d230d52323a489867a3a2ac32d3b1112fc4952b1ba1aa868929864147385592920a4452310c32c92861a762ac4a4e91ba18618d0d1254d454cc52321ce32d2b12323a3a473a2625629a414cb2d639c528bd1aa264748dd42c31)
(br 30
(k 7 26 0xa191323a47caf94f26e63ca997326a48c498589864ec47ca796e3144f92b0cb2cc4646591d22653c9dab62ac2cc59ccb1d22f46e8e703b23d0b0ab22632c9894f22e4ac858e923430c7490b11e2dc3a44991748c6310b0c64ac5b8e71662ac9b)
(k 8 26 0x7d32c858932262ac6e88d1d2186868c5166216828558cf26c7389d90b2dc35c598ab28242c95917186918648cf2263a48f8b723a1969d8bf1254ac2dd0d20a39c32cc310b15630d230c91864446e8b320a4747394e2186590b2b229e6193b17e474678959ae1962388898a39c598658b3156898558b318a50c4f8ee0b34ac6190b18c2ac6a8e92a64ad230d71964ac598e70ee4d8da29e474b99230cb24c5398f2a620c44cd7156314598e71312dc4f93512330c186a9a7620a30c558e923a8b8a192b16639c9b0919662aca09171264ec618c60ab44c958b71ce8c84c9111964645b9531d24146ea161886593123a0cb59d130cb56c32d3b0c34d44f8c51662263a46a9172ac958e70cb0b31569196e2862cc958e726c24c598ab25639c618c612944c958b71ce8c8949412fa4ecb29372564d48294d24654c748dd42c19)))))
(k 6 19 0x1266b8b3132434c586f2565048e8918b72ac20d1729e29c2cc3d97e25642c8b9132ee474cb0ab4ec7384ed1f1a344c858cb166226a189f143564c3)))))
(br 109
(k 4 9 0x16618cbeb06346619730a548c478e3)
(br 113
(k 1 0 0x0)
(br 57
(br 72
(k 6 21 0xe9129464a98c91ba2f4468b321a4148891d11d24a3a486a2610e628e711730c24c8b8e74ec0766193e2b62ac9593b18639c630772262cc958e726c474c193b2561ae5e94329a48ca98e920a3750b)
(br 54
(k 7 28 0x10d262494cb2e62948e8a091123a4949798639c6b86ba462e61869196e1966289d8fe25e4f88b93b246c188691d54c1fc770a18b722cb311d20a2cd5b0cb4d423e9d8c627616e599362465586a8e74ac4a4749071968984a51325639d190a6a861669a92925e30c4653727648ca98dd1d24150b)
(k 8 27 0x23a23ab58a193132cad84748b8ad222504cb17a60c528931ba48c83a7639c4a48891d2cc50c599364d44ec918c62466b8918e92ac435190cb28654c599234ac4a454ce915a3247390744c17a475252fa2848894d1594dcb093b1aa414a98dd1d28583a4cb0772ce898b331e1aa9188e926196378b38f627c24d5311353c4952b0e925655889a762864ac929192a648c5c8e910e4751704d8329969286aa562947493b1ba858558949963a5411ce19643417e6a94d25e32d3b11942c5b52530c4c4a79732a64d49489b1562fc958d722639ca70c425244424d4f23a344829962fc5b98f24639c50c919661a23d8958b0a6a4a4c78e716e25697ad61965348e93750420a6592316e4ac739361a24ac5f8b3222a98659862864bc5690722248c1d8cb4ec276618e91ba4348291d0e944c498c62765ac5593e143262658b916730c918e945c51c48d412864bcbe93729a1aeac93b2a6374828e942c3d)))
(br 69
(br 87
(k 7 22 0x4ec8694332c4992b26e56c35d0b1ce11e434859662621869d9131ba33c6b95b25639c4a48696623c54d0b0ac2dc7390b26c4ec5cd6121a2264d861afa2fe62c572d618694874b06186a986192625e9588eab623a434b30c92262cc7391e16135d0b0640865aa461262dc589720834ec23a6598654c898c51ce2fc6b8629664d430c630c348c9585693b1024988bab60b932c5993612639c748c9186858da063434838e92466a8498e918648cab)
(br 66
(k 7 21 0x8ba561ae858dd2262b46a907061a168888391310616e5ca4619e7486191343435c6185723a4ac5286190256c3a50b0c3216438898c320a53c5b93648c42c2652912a284588c920a5986190b2264ec5296129a32c749072e444c8591e23a30cd51232263a4ab0ac32c6191129a41c6782b94a2c454c812b64ac5b86ba16256434859661d2255230d718622e658ad20e3a4988952e42cc5b8d723c474619aa22624a8592f222354749560c8e7)
(br 12
(k 8 22 0x44c6593b25641c8286ea1619e748e70bd172598738cf16e30cab12b2163a4888e723c3a4d50b318644c568e74343a430cbf19635c508c517a4dc44ca70c354c3a5231372b426486895142414648b12cc24a5b86199641c7497222642c8f0b921630c439aa24644c7495639c2b04093750c6b8948a75cc4ed8306356c9583e96647439d1308154c44d2315a12a1dc539131d25588b8e9262254134c32e44ac658bf1ce478749aa16644c828c34346712328654c869071232cc2b483a263a435cb8a222469a84dc8998656c6313b196204930e712f32d2b1251ba3a50b12923a54c8990d1022e5190d722639c6186ba22354ab1b4294858bd15a33c1269d90b2dc30cb1137216c7889ab61869186193e29c29cab0cb2fc44c7492f2b6434558a754c42c6b913192598568cb0e235483a5639c43)
(k 7 23 0x2cc344c31422c44c90d192354839131ba2167488592341442ca991321a8c8898c31aa2c46795629c2cc6197e39c30c5c91323a6586589898616a928e92222466294f1732468e8acaa60a52d4d711e23a4ec97ad6276ad859a5623a49474a26196444a98d52562cd3513121a1869d94d15a374ad85325641ca99131d24689d8b720e5cc9195b2a624c2b88f2563188993123a204bb94f464276619232ac35c4dd1124a3a46ea1639c2b))))
(k 7 26 0xe91662d66b91920e20e9791f28e50c4352b16b1bc9d90509b5046a8c918a21a24a5990b28e5b8868b33444154f14345c494bf14e1d21aaa191321a4446b90514f42c4c51d20e5dccb1ce0afa46929432222229d84ed0d354d185f96e45c59ccb11926e858a19371029788e90b27cc3))))))))
(br 177
(br 66
(k 8 29 0x5590b23a4642cc4d9d247c6e91321a23210b2acd711d2cc5091126258442d2b26e435250ad22242c4c8de0cf26c5b8c534450c6e94d20e4c4828c91aa59c2dd2b156a786b94e1ba8b8598a723a5f885a7619224a6783e9673a48f8b728616e5c8d531e4ac4750d03b35c42c4194341420c8f9311ae2948ea76658e70d71431374ec444c55ec678d11ce4148e868a9e24a5f8b903b59cc58be96b2225352313b63c4ed1725225e8689d94347c4c49d94e0ab2761d9961a232c8c90d31639cb313b27c2fd5315521a6a9862466d8e3)
(br 96
(br 48
(k 7 23 0x5993b0ee39c4f96722e14a958d509f166949530c32dc41d2310d2ac4a48b9d213132d2512b1ce4448ea3216e1062ccc317e354558c61966289291d1d23148c8e744c4ec2e5191ce35c468bd1863546e8e942c7189d94f18638cdb)
(br 45
(k 7 20 0x2ac2ad2519620c20c991111325986b84191332c649531664ec7d11124aa18678928fa2dd850869964146b8b7166688898b91252ac748b30de498d50ab29c8b8958b32fc738828a18c60c68596724647c2acb313e45c868d52a66186294f2466d8e3)
(br 33
(k 7 35 0x44d0d14a54c9a8812b224c9283ba3a23c1d8a70cf2fc4f85f9662e4a78bd0cb35c41837a0a48c8b87495619624d3b0cb444628b71aa39c17c658a70c627c8b8b72322ccc306b0fa2d65c91114d4a46288f16e50c4f841a2e54c6a8dd1d28589593126e41c2b8d52466d8e3)
(k 8 23 0x2cc30cab0c329c478538f642c2cc6b05ca8642c959132760eccb063166172498a507623cd706196633c1d93616e32cbf1ce1d22269891d2464145c8a510d35c6a91727644432c74a1622242c5e92f13e2dc5c9171aa928318b313e45ca989b246618e70c426c2ccc336c71859ccb16e4ac59861967256286598d51ba4344ec958651ce2e46aada3f8958cb1868c86592356c2cc919672564d86193e1924ac9191720a39c1d8d51dc2f4618dd1aa2ac630b313b30d530cf1d2434928e744c39cc51291252e4a98ab13245ca18c51aa37474a161866d8e32442045c865a1a4d4ad9290cb4ec5b88f0931662dc73a56166918d50e92ac1dc9190d31e59c5f8b70b72cc9588f1564d827d3b24639c6a90615615661aa610d30c918d51262ac6311131426c918a19923a4629191662f46b8e744c5845acb91562846289f22e2dc4788caa650c6a8dd1d2858e30c329e4ec6a8e336c3d))))
(br 186
(k 7 33 0x4bd4116660c589772be4d4a39712aa4f4b095923e276415291ba166989250d145c4155b1293a445cc5129464738a69052ca464929352ce45ca394f16688865861a8e564a791926a2cd1d15b129172598ab12935c8292b20e45c6a93548c45c958cf27620c5f886986a98928e9095a52658b917e2f4628c929e46473a2615a5f4c8971135464b693b25224a8e90514f444a994d1ba35474a1638c4ac7191712b53cdb)
(br 21
(br 90
(k 8 32 0x26c48cab14e23c8386b03b32c418770d750c8c8b30934ac4ec65a3a10624c3d89b1ce898558a6a522e4465711422c46e8e942c4ec858cf23a2dc5c8931aa4346e9071d21d2898599a22561aa6197e39c24c928772ce282858419a2474898b31d21861d51932c3d1431d232c32cc30cb17c42cb909d9862c46291922e5f8658c3172294479ae1622946187726c738fe21a35c979592822948e8951423446e8c523223c5695b0d64442c50b1263a4539071664ac24c5593144c7386191114a464988d10a52e48e91332c15a9194314a2e44791325639c9b1b4718db)
(br 54
(k 7 21 0xa08439662e44f8d519245c24c5997e23444cb118a2620e6658b328e5b8498bf16e3d8378d516e45c9e90d11e4dc538b31024c4ab0cb4ec4448e8d523e4ac528991a23a48b905276918e708692535c628b39962fc434d10d748c5b8a1a3e2164f86596654cc30ad36c7189b8ad1232acbe8d12324345c91d22639c2cd290b71ce478679d238c9b)
(br 30
(k 7 22 0x50c558930ab42c42d2b0ab1bc2dd4f0b329c2ccbf1ce26242ca18d71261d2528b314f1428e850a261c48889291d12944c6b93265860c4395317ea78c516229c98867a262cc73906065af295a762263a45f88d18a1f435d0b48c2f4598959966d89588f17e8b8294db1ae2c45e91319e29c738bf0db2cc9b1c604d32c18d1f11135cac8b320a1729489f22e4348c89d9b654c7198620a444918e924a434435131ce374d1)
(br 24
(k 8 29 0x2dc3e8d719e2ac8585ba9e35426d4322e0f65f93b12b07615c89826ccf1dca78d71561bccb11329c7386593b1433544950b1362c45c8b713e2ac9189196654cc309b1134ac9d90b0770ae2e45289b096136959191660ec498c516e658858f6136b58658de11e558598d51ae539170648bd44cbf1ce2764dc4d8cb23245c5f90b1666188616233c264cb1aa294648c517253c42cb712b226a9865a761023545ca461664f8ab0d729c4ad170cf2265f8e71a71aa47cb59a31724dca989f16662c558cb21626cc31fc48ca793b22e30cdb1c62ce50c5c8d70360cc6284b10663c5b87b11326c32d2b16625e558e70b315691895ad62b61ce958ab18c1ac9f22e2226186597923e474889230b730c2fc9f13645d3b0d716620c61861a76a984942952b142658ab1d23750b0b715a294558b317a45c619b638c73)
(k 8 22 0x82a5653c4650b1193a4918a1a2643419e5789b17a2e46286596e18a31823d112cd250b31964aca18d718a1ecd114e45c1ec12ccb2fc7384a90d1a257c6281d9961964c90b23226c5b92316654cc30b32766d8e305f8d730ca790719623c26d672861ac418658ee2cc8c86291922e1ac4d8e70f648c32c834ac0766192b11e3188e9252322cc538bd29e32473a2603b32ca187b25639ca996b16e23c588dd1d28586a937166434db1c62189d92b09344c4f8c522e2ccad89d95615630c478c62d6748898cb24a8685588d2269489a9b62b61669593b0f645c4ecc30a136c5596e256256658c31b639d190b708132c888ad2e2284478b11ba3a50b14f2ce1dc6891316629c7393638c73)))))
(br 48
(k 7 24 0x29e4c45352932c414c30ab4444a4e90cb0af3a55b13723e45d1d14343435c3246793d17a2b48b9071369588b9862944f8e70c348d3b13b2562948e92520e35c8889b2463a45e8c62222fa9198a25639c9ea3219e48c418bf14a27661aa621a474598c91ce898948cb1254745dd1915a4d482894a22232a98d51863a50b1191424dc5e8c516630c889070a548cdb1c61d238cdd)
(br 24
(k 7 23 0x6596e35c748bea2213b2dc5989930c30c6313523430c9b0989d2ad8e71251ba57c4d9112323a5291352223a4d50c326e8e8738e925230c8892f29a4ec9a88d1aa2ad23119286252618ad1623550d11919e3a4434c354c2569294311132c7398a0bf1668e90d23232473a2626a53ca48d528e54c9792318a44453d1914a1aa56d1d27645c4c8e704d2322f4529170c635c4c986172748dd42c718284b715a48c5589517a314528b318638cdb)
(br 90
(k 6 24 0x1352ac4d91d23e20c4eccb1aa24c859190c54445f86ba461964ac98a8616e688dd1292a65988ea26226838889d2216252a79072b66449791f2da284958d11294c49b94321a19e89961494718db)
(br 72
(k 8 29 0x25292a5651ca993d26e47c98907094a4a91892a864ec8982b4cb33c474991311aa748494e934442d0512b29c8b90d12b2265f8e7085a4a2464a49d88d2dc6a953132434c310718658441d3b36c42cdd1c619e0d54949d9191566583b9d23144d84c8c619641c7491931e5b88caa627c4a4b312519e17a8e8b313e3a47d14327644ca722e24a48cbf1193442f4679071322349e8bf27644c648b326295885a0a0c932d0d1ce1232dc2523552542c4c90d30c48c378c322e6d8859ba38c43)
(k 8 27 0x598d729e2fc9585592645c6883b1ce30c30d3b1060b74147490d1563246791111a59caf8c523229c688b30772944bcc310535c8991d32c2dc6592b1a239c9b0c51964a46a8c32d62648291d232444318e92a627c8b8dd42c2b44d8a519656cdb1c618a32c10b23a5b95ea789497229444531276434898559ae16e2ac6f0d7344282659922262269590b24654c504ab27627ccf0cb1d26a86494e1665f9171ce2864649290b10b232658d521a264a998617244c748e717e2cc9d8ab24c7189d8e336c5b)))))))))
(br 189
(br 72
(br 51
(k 6 18 0x5985c91d32c6e885a322fc8986a9d233c2dc7493b1ba8b8679a223248c859134a442d051434347384348126e44c4d9232a63544f8ab276414c30a522e6d8e3)
(br 96
(k 7 25 0x32c4750b2262cc73861a7648c44d590dd414374990cb156355111d22c20e28e94d1534344c8bd4a4226618cf21a354739491f4584409291aa2ac5ea8215a234868dd34430cdb1c623a50c899252c24ac478e70e72cc32c619563a42ad230ab1ba8286289515a374b91aa1ae44d0d11736c718860c32869292323e234648cf17a39c6e9310cb474a993b11f41432d071aa20a32d0d0b5a3a41ca193b24639d131193a435c2accb17e315111b638c5b)
(br 186
(k 8 20 0x33c344c31d24348c93b25626a4648891d27644c6299612548c479291aa2348695623a5f4a994d33645c589591ba3547492942c4346ea0a1324947491714e3449592921a2fc7388b92b29e42c8e8d727644c444c932c2cc8e897a16464898cf1ce3e8a692516e43491913276354c30ab2168286230648c48d110cf4646a95317e3a4a18949134349d8e70d71722868c8d12a644ca690d1aa6189190b4145b12514942c898dd1a24646a8e912550c95865913434738928d712544c918b71a2354c311f20e8288638c53cdb)
(k 8 21 0xb72223a4538c919e45c68855a0a3549486e97e20a868e7085a4a44c408c914a3a4889371aa16e9588d11323a8699622e6d8e30b91022ac4f86326226ca987b2462865b8991aa4346d93b1c60d10ec5989944cc30bd15a4dcb09132924c44692927a3a42f4568e7464354678c91ce3e892892a1633c979231493a473a3a37447c83a0a0cb50d0d12336c718860e92dc9590b1ae504678599a24ec4ad1729e29c5f8e70b316e4dc868d51722ac6b9962224949191320a2f44c90d276354c31b638c5b))))
(br 216
(br 63
(k 1 0 0x0)
(br 69
(k 6 26 0x54c898e92324d4889312c23549b95b13e2ac538cf1ae41435d0b1172265f88ca5622642c6a8ab4a441c89a7618644c55a1a39c6d8e3)
(br 78
(k 8 27 0x598b717e4ac4f8cf13219635865a7614e55814c9942c378e70cb21a27c8291911d4446a98619630c9d92325633c348871ce8b8ad9b638c4949b929322524b88b12a64ec8f8dd20e4c44c50d22622e21a32cc314e41c6a8e21862dc6f1533a44c51909b18688865925262354569190e23e8588d521a464649422324349b94f14f444739a21411ce4454326e1d285889a5251c4652b10b41430d230e92ac32c749aa16644d0d0c3156a98558c321635c599261ae44483a76578e30e336c5b)
(k 8 23 0x11d35c1f51f20e3741f51910744c264e91374c4414958e729c2f48e93749432c749aa13e2fc4d8a517a2dc9191f1323752912b19642c8c9532868b8a48a4a864645589b4347189193b36c2465989198632c8990d25621644d4f07d50c4dc869291ba4d49907d1928f8918c341444c7490b54c12930c89a4a3a48292b26a4c44785ba1a464568e720c39c8e8a545c2cc898e72765386e90b28235442cc31663a4889262766d8e316c41488846a524dc868dd344444a192f29a41c988e912962c4a5611aa4ac4dc9594322626c73a4a1262ad2309b98644c4f48ea5241c4a561316226a988ea323a42acbd1372b439c5e9721d26a8b623e4ac558b34146e82d943232868e313b36caf))))
(br 96
(br 87
(k 8 30 0x2ac35d0b2461f4898cf13229c68865892a16434c31ce2fc23c5c8c32cc3a46587d17e44c538b30cb2642cc65a4a39c234858b330c2b46e90d344310b099626c478a9956156498b31052e42ad2307d1a22fc5c8b711a2f46ea52354226a1a1a21a196899592b642c418d52a618c498d720e3a46e8b917e39c434479661865b8378d631423cab0c348c29c9b0ad1ba434d10c4431c627648cdb1292262cc6b90b29e4eca99112464945c8b71232ac6a85c8b724c7385997e1a232c858ab276618919b638c3d)
(br 222
(k 8 25 0x748f632c1d92b2161ac4195311e2cc9188e9051ce2b4b90e9276558d5113434294db1c60cb156678658868c6464c31432dc32cc91ce2fc23c558cb2cc3443a8b11d2464539251c432c6b8cf1ce3586baa616e1c44686b132498658e90fa30c59a1613e39cc50c310242c919530c52ac418b30bd2163287391e3a44a51111114332c5fa6e354324a1a1a158e30c336c6711d21a234588bd15a47c838b72763146e8e90529866b8e717e136264b30d719644c7394e2524346a9592823e88692b21644c658e74946d8e316c44c6590728654c5988f22218a32cab2c23a44a4a989b27a50c898c31728c89590b28644d371aa18644c64a1a2b66d8e310c44c8c88f26e26e598cf25229c5f8d5156434344828ab1662646b87d192494cb1ce36c7189e9251295f42e9052621728e96d2a62f4468ab1aa4346d8e330c3d)
(k 8 36 0x2e49b93527648c9891f1425849289d94e4ac4f8c91622f4a988f15a2ac474e920e1d25b85b98a35447c44a0a37435c44ccb2562ad0d05b2fc73888826956434478e72cc5845c8c32264d4929112a65f4468b315a434478e726e374d10b30a535c898a722e4ec948bf19e3545590d09b14a234478ad0fa4346492526e658e71291722169b9130f648c6a8ab2a627c9d986188e312336c4144c8d52224a49d90b22e1bc538bf08599233c8893732c355250c521a558e713136c71897889a6e4a42e52321a27c6a8ab2a64ec6d8e330c3d)))
(br 51
(br 12
(k 6 19 0x3a43a4b911d2626186195653c9b93b20a464958dd18a4347385993b12530c8e8b09ae1aa9b895a1a658618cf1d239d130b0b462acd99373065f4264dd0f623ca99231aa3a50b1c61c64c4db)
(br 222
(br 78
(k 8 32 0x35cb317e0d5494cb0d133c5585f8b329c42c9591323229d4f0de39c26c8c92f21627c558a727644c6a9861964ac7489510e2b49d8dd1ce29d171172626d8e31171aa5dcac8d721a414b586b2b647c8e95f19e48c9492b08d2ac6295327618633c749592768985388897e2cc6308298621c558e915a4d8e711d10d30c918e91ba5b85b8932464bca98dd1d28589d9b638c5b05ba2e4bc30d3b256434829291ce15930d6b0ab16635c83a4616e4ec959231ce2ac6311954c32c30d251d2898959132b44642292b2463a4438631ba1bc931411422cc589111ba48c74a161866d8e304c264678d70d144c5586f18a1325b85b8ab5ac9d835d2542c27cbf0cb166538a192b25244c68a9e12633c5588745c73898885a2248c4c89f15654c9d9131aa618e30c336c3d)
(br 30
(k 7 18 0x23a1ae859130b911e598a508a4ac3e86b91332c2cc7492526e4446b9232a66885997e28642c959131564645f907132a783e8d72522c46495317e44ca71732a648c7488745c7384c91127642c8291921a44c6a98638c30cdb)
(k 8 25 0x10d20a33cad865a5639c8895f2264749a94711d4dc6a9290b316e50c6ba46226a983551116244d3b18319630cab1372c22cc5b8d52a64a46e8c51d2858619b638c234888cb25633c5f9291ce1724344391d17e4ec6a8cb1ba5b85b9431aa3749305ca4a748748bf1aa324738cf0b31565b8c6222628658c341432c899231323546ea6a17a33c73a3236c7186b8cb1122649488f2a63a46e8b142c5b14324a102918cf1ce3546286b9234444448388f1aa318c59d2186828678e74641329195618a35c588c31ba3a50b12336c7185614732c5e89f2a621a23cb30cb1bc678990b75ac9d8a093b2ac4948c92316237474a1639c4a49b8ab1724146a90d30c4ac7495321a4a4b586310e4ec6e8e714e8b8619b638c07)))
(br 78
(k 8 23 0x5390b07d2cc4c913232344344e911343426d110de1964645b91113e354c30a536c23a3d95b3162e4479cd12a5fc9892921a4dc6a92b1b644c73a4a25632c5f8b31232264ecc31191f450cb908f1d229c5586f10e35c3593b20e2b49b1ce2463a4868dd2dc4ac8998a196354978a11ba3a45ba1636c5b0531961f48996b1321964993b0de24a8584c95617e2cca710b1923548e8b117e44d4f1ce22242c8c90d2264ec6a9862b66d87a18642c9d92b0c654c918bd1062c44a88715a374738db14e8b8e3)
(k 8 22 0x42c4d8599ae2fc504988ad2ac5286a9722829d885ad619e325130b31ae2ac588bf13644c5ea9e20a2fc6b94e39c2328590d2262e46a89f276618a193b15648c7495310e374738a745c56cdb1c624a48c958d70b742c8988693227c678958992ac2ccbf0ab1664a46a8bf1065388f8ab2561bc4391353c2ad6b12525644c6e92639c6d842d252464348993b1aa36cc3061996474a9887276374738db15f29d171c61e89b91d1ce2fc6a92b20a4a432d071ba29239d1311324a988e914343442c738cf4644ac918e90a550c53a2e2766d84092926e374869a238c6d))))
(br 21
(br 87
(k 8 27 0xa992b226264a091d21653c4acb7276196559230b921a2acd70cb29c738a190d24642c5b93b17a618258b713224c8c86f14e14c319130b31ac4153b0bf5ac2dcd10cb4342dc9b10b1ec24cab0ab48c7389b892a164ecc310c33c325131d22dc9592321635c7389b96622642c7391e1ae558568dd34444c738b71568691616630c9894111d4dc5585ea321294148cac22b46a8929d2126234918c31d28886a8e7232508568dd344226a1a1a0e932c959232262cc4dc868ab35c5386597e39c68cc48d512542c5b95313e2ac9d9862d86238c4ec919b60a61f420ca18532261f4cb2a6166318228d62c449882a7616632ca70de5ac2fc7b0932ac2ac59a4616e6884bc8291d32c88892a162ac5b93b30c2ac599131624d8919b638c3d)
(br 24
(k 6 21 0x4942e42ccd12dc6488699e5ac2dc6f0e91ec2289b95635426c7d0b753c5384d97e17e8b842d1d27629c558cf1ae256528d1226324cb1ce2222dc538991622344094d17a4346a98638c4c4db)
(br 12
(k 8 23 0xe919624ca185f1723448985b97e17259844ccb1f42cc2accb15a41cd70cb29c7388e91322232ca690d17a354c30aca4a3a4839172864ec539131a21ac4d92b1132fc1025c85cac21f49b8529aa3445699639c4445592f1961f44694d17a354c312b2262b45b8ab434431c6136464ad9b616e30c958e7246564a9898a761ce898d50b93a447c6b90741430c7486ba162349b9292261d28c83e98a8e8499b62166e8569131ce2ac6da1a38c8b06a9614d48687d14e2229488ea7a1b69892f1292162dc388cb25e6188f8db1c644474a822264744a54f46432c6a8b910b4dcb090d11e4ac94861a26464508bf1ce36d25047a1650c918e910e2c46e8db1c68b8738e92222b46e894a1a19e8c8c53446d)
(k 7 23 0x2224148f96126e1ae858dd1a216e9592923233ca994317e24a8985c9d225644d0d1ce36c7184c83ea6e4c45b9292264346a9051b638cc305c9661ae3a4ab0ab11433c931aa53c3e91714e2fc868828b713635c538bf18a324558b30c920a3e99639c2ac42d3721a4c4918b70f6354a993b226618ad9b638c3d))))
(br 33
(k 8 34 0xab13244c44ccf22e3a4538d11662fc7389b90d252564434c914a444828a19aa2e4598ab32c53ca395326e48c9d9861ae2e49888d23e2dcb594320a48c628d51ba41c8692923224a898599a21144d8898fa53c8b8a72762fc234a791d27623a8991127a19e8c8d710b3144d86795a658e7085a4a4648696b2a61968993b1aa61b3e38c2bcdb0869112525dcb589314a20aa7882a76474cb1ce1566b89d8c631426d232a6276618ac92520e3a4628e744c6d8e30bea8217a9791111a584a68b11ba2dc6a8e942c19)
(br 45
(br 12
(k 7 23 0x6b9071d244c678dd17e19e5086b9961ba6888399226a5289292a1d25c89e9492a6474a79434640e29a95a1868686190b1f448ca9abe21a344838dd1d22b4738e323433c888ad1ce38c838e926c1569290d1ce36c8c98a17230ca689e9964748893b15624ca989e9253a46a894a1a36cb7)
(br 54
(k 8 22 0x9d9411d262c6d95322638c6e92b20a4348c8508b92daa486b91d2762e51f0a12829e89d9134a43a46592b25236c899194c44349591317239c9b91134439c8e873a7636c718b5a462626890b11d4647489894116632c748e31a288885859a464c8868d11c644d2914f2562829186598650c898bf1ce36d250d11963a46e8db1c621c56a2ede88e85e8c317e9290522235471a6a23a4647389ba16354b0889a5241425289a1a1ae888838d525254d2310517a33c9b153246558899114ec35c7496225644cd11c636caf)
(k 8 21 0x24a18a858e91a22cc20c95841a8644c2b83b1562cccb0cb29c7388997e1024a4d189f1563549d98638c6d86783e96635c948d521613255895a2e4eca78a717e39c4f49294d20a1f48697723a2348999623a4a4a9894a262ac829192461968889f276354c31c636d9f11920a2cc918e91ce4a48885ba3a4ec32ccd894b0a24ca1a2619e132618d516e2ac6ea6a2824445b9531aa374478e942c494738bea46196558e929a4746a91121a4a49b93b0e923a48ca193b1ce89889aa61865046b9531aa3745888f1d285b7a12b28644ccb28e4bc9d95315648c5f8e70e72cc44c6590b1aa4ecc315a17e2cc6b8ad24caf1c636c9d)))
(k 8 30 0x17126a554a68da53c9593b2465644649b93b4746453d14f5844649aa2224642c8c9490e24f45092b20a4346d8e306c4d48c94929e47c7190d27a4acb084d8fe2e5cd04c91f1b4a793d1d21fc868db1c6df89b91f2564bc9a90521a5245c93d2c2298459434c40b92ccb711f1325ac899961fc5f8db1c622853d1126a50c8695f0994f4ad8bc8fed185ad3529a354c894321a4acac886a62ca89890d20a48c6d9192164bc7d0719169480651d131434a99132522fc589191ce38ca711d21a36c7190b12f50c38cd516226e38d11232618989372c24bc9a94921a4ac9493d14239cd08db4944d4ac90d2be4a4a994d1624447491d21651c9d8dd1b638d1708b8da4746292f2224c45594d10b5849d89ba564146a8db06d3a4949531c635d4112521a4a4899071d22528c8e726a444d1))))))))
(br 213
(br 69
(br 222
(br 113
(k 1 0 0x0)
(br 78
(k 7 20 0xb69732b25acaf885aa64bc8e94718b2d69188590e2464ad7709ba16a795b1111ce9d8648a144c4bc73929196444d10c325e474828d511348c4684da221ba8588898a1962c45b937192354538bd4d426a8990b4a444d3b113434738ce1ce30c598b72ac48cdb)
(k 8 24 0x8f9865c8b320e32c494e92c24bc888749aa1729590510b54c4751311d11d2e5190992222b4628b714e55820d0b16132c898e71aa222a991e19e1727489799631455874a262fd3713b36c35c344b31964ac829112a61aa6193b1ce17289859913246558599131ce2ac8291e15a5b46e93d58430cdb0ac3746892318644c5fa5224a2166b91f1ba41c958cb2263a4295192862b24446e8cb4d441d0510b24644d291051ba39c889a21d26a87492f0cb4448e96b2a639c6190511348c408749562be44d2908f91330d3b04c98a2e4588e91aa3750b0ac32c948e725e2dc3150b1d244491885aa617a598859231d2558858e94dc44c7392f25615c8b8cb23c41cd519c48cdb06445c829431aa4745589498636d0d)))
(br 12
(br 113
(k 1 0 0x0)
(br 51
(k 6 15 0x22632c6888e9d24646b8898cb53c32c898d519eb58e711323220a659861860f63a50b24656c9a8cb25644c738619aa928658a71868b8898ad20e4bc6a8ab43430cdb)
(k 8 24 0x8894316642c9b8dd15a44c4dccb2b654c2dd2b11119682882a0e354254979d21ae44c6295612944d0d14f23a4c4898b71ce8c84c89796e252659130b741c748ad1131d239c8f08f14d2dc4c8dd1d2858929111d24bca091714e558898e91969b832ce9354252898ab4345b088a763a4ad92f20e2cc958cb226524445192861962b46ea6a35432c899194a45250511323a2ad0d0b712f42c9195929e4ec2cd071ba4148692b1ce0d54c46b929222474cb0c944c3145989b2844f143216286749591ba16e6289f14e33c5f8e70bd35c48cab09b4ec2cc71131276444858d516261864a2617e32c648c52846d0c30cb4ac898e722268aea2466d83891925644c6291d16e39c8285c98623a918919021d25585b9134a41aa444c34ec2844091116216e5c8e91aa3750b12336c35c898e716e2ac688db4342b)))
(k 8 24 0x2fc6b96728e13150ccb2a64d4cd8c526e0e25992b12656c9d88995625644c55a320ee2cc74a1621644c478e91a23189590b0de4c49493b22639c9b12b21633c9d8bf22635c9190525239c4a4c316611732c6b8b31ce478749aa2263145ba1a1ae44c4c9562d86a8b91ba4346791d2462fc6b8e71a256c2e5130c32cc44c598e725e47889a7619e32d370d717e3449d9134a444c4795618a1726593b17e44c6b92316639c618d50d72269490512b2264750d0d711e558899a22daea2466d8e3)))
(br 21
(br 113
(k 1 0 0x0)
(br 87
(k 7 19 0x928d708a50c3e8d514e45c464bf12b2dc7386a8ab1026186589b34442c7398a25642c3784092645c3d8a72d62ac1ecc310b4ec6890d0b334659c73a260c820ccb1662fc6b8a72d62ac42cc310b4ec868e71a216668cb38e744c310b31022ac6aa461661664c8a70a61ac33c858b7166658d10de1968b9230d530cb58618f62269d845ccb16e1ed0d15324630c658e92ac44c9598f1664d87a2b648cdb)
(k 8 23 0x8990b1252ac598d727624c2cc990b353c6a8898fa45c5384997e1252e433d132224c42f8991ae2b46487d32c73889885a4a48c8f87b13650c9d90d17a354c309d9866d86b8b708f2cc6889b25611335c838dd24c2653b0b353c5387d22e2565f85c8d723a28e8998f0d72cccb1ce1721825591110232ca190d1aa618619b61e88386b95644c35cb329e1f48b8a717e39c1024c94122261839d5b3442e489a5626e4746b97d20a46424c6194a4345588f226658598cb16e1ec558e71864ec9b0c336c6d0ab1232165987490724c3587b14a11448cd11364ac3a5131414ec2cd4f09324a3e91714e2762dcbf0b91ae44c5b889a3a262c785c966658e71232a62ac5c8949964c486865a26354c30c336c19)))
(br 96
(k 8 26 0xa53442b52520a2cc648d51622ac4f86f13229c8b86e90d23a5b86597e12642d531134ec2ac7486926245c3e98b1aa918e71612d629e8592f0d74ec8b94321a2f46a98611732c468b311930c498749564ec5f8a19a32225ac9498f2764ac9b0b31862649d8ab18c7386188f2524bc3d93b1565b86b91917a2c44f89922e3546e9531563a482a161966287a19619e8988596e3a4598599ae29c32cbf1ce1aa2ac4098618644c6e9a219e2dc958bf1ce2cc2cc9910b30c538ab0c34ec688a792b27629cd19671ce8986224a26c5386f1a25ac8b9292a624c558c30c34ec6a90d0c316659cd193b1ce8987a18642c55a46578584c30ee44c9589f1aa256499530c52dcad8ab1134ec5f88e96639c42d051431aa20455a463a430c65919444911732466d8e3)
(br 51
(k 8 26 0xb71360de6595322625644ccf10e1329d8859ae21632c598b120e2b44c91353c7386597e2221ae8591327635497986166216658d713e26435ca099e39c33cbf0e922239cd110b26244cc792325e4ec4f8d530c9d05334644c9794705353c9d86f1ce48c344b310b2ac1bc930b326448cad93b63c1dd6b0b327c50c8593b25e48c4f98619e2fc61aa6368558d719e2fc5987d262142658559025c450c598ab1d2a0874a221962cc4f8b71ce688858e91ce2dd2316728648c8589f21a54c6a92f30c1910b2864dc9794710b2262b4838e753c68d6b13e54c33c828e734418d3b0cb166a085b8e90fa42c73a462864ec9190b13e54c6a92f30c9115f1962fca712b07130c6e93b11e39c91a2e2566d8e3)
(br 109
(k 2 2 0x2953b)
(br 113
(k 1 0 0x0)
(br 186
(br 72
(k 6 19 0x60c748b3a8644c4f8a715624c868859ae29ea988e97e23a59862a224ec2e45b94118a45d231ce2c2494558b91a2464868a1a26354c313b24642d05)
(k 8 25 0x3465b8bf31e35c568b31ce3544a4990de29c9789590b24c4f9170cb1ec42d53276226558628b31ce3547491748c5844bd2929a50c5c89f2a6414868d530c26a8994322e4acb088ea1a29c6a92920a54c24cbf1052cc88889a7619e35c5692b20a45d231ce16e4ec4a48e996444a396b2a6434898d530c9d12b30613ea195312635c55867a2629c474bf11d2cc54c85a0a44444d3b0c516e3a48ba4639c4ec8593119644c6a9860c8628419962cc5f9311ce35c32c530cb1bc54cab13130c30ca710b4ec4acd112b2762acd19671ce8986188592b22e2cc8999626242c930c344444d3b0b711a14c3793618644cab1133443a4b11b45848c94d21a4dc6a9112b6474948acafa2568f9471561d239c8ea261369d8a1a5e1862ac9daa62b444c618b31564993a0cf4ac858630de54c978599262ac32c599860b332ca710b4ec30cd11352564ecd188eace39d130c41c45b87b15a354a991748caf))
(k 8 23 0x15922251cbb94f13229c979170f6474738d72d624c9d8a993b1aa2dc948b930c5588e9311a230c948b12c24ec73a2611a5346288f2865f4c58b126e354509531ba3a50b04c98626c4dccf25e45c4347b09b2fc3552b12b24c60cab147256c786b8e918c42c9f14f11150c9596617e30d530c34ec73826d0b23a4ec8b8c32dc44485a0a4888b8b329e3144389f0cb1434c4c31261ac4d8ab1ae12630d0b12b21651c6199e18644d3b08f1323a46a8c639c42c658c31a25b95e0e956c83861a7642c54d2b1aa45d23))))))))
(br 57
(br 231
(br 83
(k 4 14 0x45ca995b2522acb58b32562566b91318a474738e3)
(br 72
(k 6 14 0xb30b348c44465a762ac6e88e92544c2dce9256286868868c34142cc8992b1ce8c88c8b9a3a534c19231d254c9593b20a3750b1c611e294db)
(br 54
(k 7 34 0x32c8e8772ce54c599492b224c3789b15656c4789925e2229189b9ae20a958ad25235453d071ba44c44d0d1d238c53cdb1292224150b1312524bc9e91d2268c85c9432165546a94f2622ac50c8f1ce4a453d2b1a144c8c889942226b088ea1a36d2511d2764c4558c321a36c589231d2374738e345c45c30d111ce3a48c92921a314d1)
(br 78
(k 7 20 0x65a563a46791910753c32cd72461ae22cab11d1d2898a1a1a39c53c5e8e7222598db14311d42cbb96d23e4aca796116610e88867a2639c6da4a15e196a19231622e4748871ba39d171c60b332c629292462e45b898a76276558bd0cb35ca990d0e75b43d8d51b638cc30a199647c6b87d20e54c598a52463a45c90d25639cd1)
(k 8 27 0x4a4172919434949895b20e32cb68b09372629593b0b929244461a0a172568839aa23ea9885a323a41f4569b61d239d13091a4a4c4a693b22622683892a2e4bc4645b9d220e6aa3a38c38c749ba25224a9b93d26247c59d2327627c4755322e24c838ab1294ac15a8892b46439d130cb2a62e4d113d15a44d610b713d32ce9085a4a3a4d513d1a241d0513111e6d8e30e31d26e8621aa4ac9496b22620aa494d2e22ac4095323236d0d0cb27642c8c8e923e19e899071ba2866b8b117a3143195313e0fa598929172fc738558cb1662c4b70a4a4a156a091748c42cb99430e22c4a79131664d833ccb20a2cc739a210b53c989232b2554a98ab11f4ec3d892ada2769e94d17a3548698638c23c3e8c336c3d)))))
(br 51
(k 8 29 0x61a4a4dc8391f14a4c4958d11723a48993b1ce23e828dd0d724651c8388f1d253cb08d517254c8f92b22639c5582450b2d647c9a8a52628893b0cb24630d0501c4944149ba8647c8c92326224a958a513d4ec414b922639c41cd50b73a41906ba1648c9d9051ba9485f8cb26a5b48c8c51861ae32c628dd1d24ed0b47450c8c94943430cdb05b9961325588991a1ec44c65ad64d4444739361322dc930d71963545f94e232618494cb16e2649589f1aa37474a1619630c89a761866d86213224c6187b2622e48391f17e4ec658658ee1966895b136186b392b2260ee24c598630362646189f2a62f49d92b68c1966b95615632c528e716e18c4789f1bc1325989b15a44c658770b34ac30cab14c30cdb0ab1862cc6a8bf29c3d11d1aa60c2f89f0ee2c4a98ad27629c5589498648c868e91ba0b26d8631ce8b8e3)
(br 30
(k 1 0 0x0)
(br 109
(k 3 3 0x2623129d923)
(br 113
(k 1 0 0x0)
(br 216
(k 8 22 0x8ca7a4449294d21624a5e96b13244c4a48d1191725345ea2e2da2b4d10d52323e88892530c9d8858b12463a49a8bf2268e8dd05ba3e41d050b399624a958930cb4449d85ba462224c88b95a15a8990709911d32c958e716644c568b709897244494a4641c44483a76488959aa16e4455316b2862a65b9d22561a28f8b920e828b613611a5ac8e9962ac45d3b14356c4f897aa64ac30c89a322322a65b9d215632c83a0a2b24a4b09531354449b86b932354748dd42c311292265250d)
(k 8 25 0x4bc525252464f48c9131254ac9d8898b0abe4653111121639c8c9133141909911f2dc42ccb1ba23c569071d24f49589e92b4644947112523239c919661d2898a69252924c48c98a0fa24a858ab2264645c55926c9108599648c9e9312762fc9589590b24c30c7116617e898919132564f4988e72326289595b29e2fc9d8ab1a229c8991926c5b0a7a1648c475530e94f48994925627a8c86217d50498a861ae44c8c88f23a444a68dd4d46a8919131a24ac8ca52292322958d11ba828829292264750d)))))))
(br 39
(k 1 0 0x0)
(br 12
(br 231
(br 54
(k 6 27 0xf64744d8b72462e44c95315a23c6a85312641c30c5c96652416e8e9d224aad89da5218a39d2b0d724a55840a1a14a6d84accb1b68c86b86b93230c444c51d23546ea1638c4348e9191ce4a513)
(k 8 29 0x19650c5698b11e56c828d72561ae5590b1ba41c8985b9d20fa26e4189318644c44d612862b5250b720e6a8959492aa56ca1961464196a1a1a2263a4868ab14ea985e8b11864348992b19239c4acab2cc718919b610b4dc4ecc32a62b4838e926241432d291434ac54d830bd2cc4a52306544c494838e92623145e8ad2e435c898e922e2049d95622642c738ad23c494839aa11e6d8a19131862ac688db43471856132282828bd11a2b4b995320e2ccc893123a48cb88b11ba1ce898408991ce628469d215a8c86b8cb21615a8c8e94444744688e9622e46294d1ba1aa569191c433c8c867a165084652b2e230d0d0650fa2b4868e71ba688e31b62d8a19310c348c958ab2263a433c748ad1ce2f488a3223235c6e8e942c53c8e95b12a69c659312524dc958e71aa5846286ba1618621d174944aca68c31aa868919b638c67))
(k 8 34 0x14a264b098b2e656cc88ad0ea16e6889511a24c2fd530515c4448a1902102508a18c611c588678e24d450cc318a26e88888a762463a4738c944c35c6786b98a3a49d8b11ce3750b12b15f2864645699626c949530c64d4558c524639c4ecc31231d239c64a26282494949192c24444a88d1623a46a8dd42c33c8991d1ce2dc61a1a2184e8b92924c4c59371d2584a98a9ada24a959131372ca8c873919314494a0a8629248c8991115a375350c316e2fd291113544646a92f2ac3450511323239c628b7186868da38c6d84d93b0cb4ac6191311346435c6e90542c44c8c8e74c4464e917d30a23c65929226172a4885ac24ac738859aa928918e927642c738ab1ba29d170cb186868919b638c67))
(br 33
(k 1 0 0x0)
(br 21
(k 6 19 0x18623a6592916648c898c51131d24dcb695322e4ac629722264785b9aa1aa44c7491a25650d0d13b14e48c6b91320e23cad92b18c44cab1b60cb4ac898e715636d191c618a35c4c8e91623750b)
(br 216
(k 6 26 0x1251aa1866596120a41c30cb325254c45d8b11d56c4f8cf14e11930cbf1ba35c2cd2b13d4ec4648ea262263a46292b34430c89a1a39c2cc538d72ac6d8e3)
(br 45
(br 222
(k 8 26 0x2e48e91916623c569071aa32c30c65a221727485c88f2522ac6e8e71ae9884795316644c658e912550c54d231112ac6a89d91324694aea292374688cb12a828959191ce2dc61a1a2466d8e3091a222fc4c8dd21a32c978b12263546d8e325628444d071d21aa26a508951622b4b68c517a4452512b28642c738e311e8b8978cb1c65385c8d52c2414a993b14a30c6d8ab1ce4a471a8222233c6b8b92a630c8290d1ce68b9e0cb2cc4995325629c5f8c513e35c4393b21629e44c858d5276618658d733c738598a71ae558918b729e4bc859432924d48b95313e33c538bf2564ec7388c9ae172828a1a1a14e44c6b956ba8db1c62ce5246290522e48c9a91129a504a78c328e14147c919131d2464ad92b13e29c6ba86186a986192623a4448292b4ec2dca78c31ae85889a1a16629c6b95638c294db73c9d)
(k 8 25 0x28644ccb11130c949230d235cad93b1561962ac868e731439cb30c31662ac5e8a52822c4469261562fc498a718c32c5993625644c73a3224a39c6b87b16228474a1638c6d8a095306ba169b85ca462c29e85fa764ac42d3531644c4748c942226374979621d2504738712224ec9791725652447488a6aba8749aa0c542c5893b24644c7385c8d530c2e4e919c464a08e711a688598899963146488713e35c958e71264ed3110b1ba3550506ea1648c89a5214e35c899562264648ea1a25e35c8e8a12324a4b8838a4629e8893b22616618689962232444a792f1ae688898e94c45388293b2263146a91d2fc44d0d1ce16629c6b9564e89d9b638d9f))
(k 7 23 0xe921a48d432525ac9d92b2a644c23a388ad20e6b859ab62ac5acad92b156318db15323a39cc512923a524a39711ce56c5e911464264a08b72223a50b1c60cb1aa618b31d21865b8a198a186828de8b32769189daa656c2bd2b0d716630c9314323a2be7490519e39c9b11315e2dd290c511750d0d17315e22235491a764ac4995b18c24c91913162558629b61174ac898e71b68c8e31111d239c648d5186222628dd42c6d)))))))))))))
(br 168
(br 177
(br 66
(k 7 27 0xcf2565549194110254c9b94d25e2ac4acb71ae1ae889071aa3741ec889d217e8684952328206f4649189f25e264aa96e374748c942c4445391721a9d835d23276828464bd0bd444829291291f46a88d1114dc4954d2624f48e89b96b434149414bf2aa35c918b914e54ca095f25e42d3b30c1dc4152910d54c9588ca4a20a8e8959132a66489913b1d2af86a94e256465410b7192838839132cccb11f13d4146e9c639c33cdb)
(br 96
(br 30
(k 7 18 0x6a883a462ac9b8b31234444f4e313731441c9b31617e35c5c8e31ce898dd15311a50c4c90729e3745991d4142e49d8651aa41cb69252623749b8bf4344a44749499e47c9788caa663c838e31054ec41cbf18a6588c86aa1a41c6e8e31ce958948ab1725341f4c319e41c4688ca1a45c5b8ad1d237473a160c34dcac93127638cdb)
(br 33
(k 8 22 0x1ce47471911186196828619134344ac718c31bc14ebc90d1ba39cca8e34ec5e4b5a161194749e8bd1724aca68d51d238d4110b22632c618e720aa78618e336c2e46a8a12c22b44f53721a1aa5fa4a23a2ac8990b1862f4748e71c68b85050b26a44c9b8dd1d2414738e32f229e988898cb47c1ae83a4636c48c8885ca3a3546d90d494444858b9196354598db1c63a4c31051294346e8e73442fc678c31d238c6d8bd1ce8b8321462265f8b716632c618569c61ae5e89891a3142946a9423442e4ab0c3434748db0b71d2294568bd27a36c86a320d148c6d8ab414738739ba488918d512b216678b72762ac648b31d22768282f9112161dc4d8b330c474e31ce2564348995f23e4bc649110762cc619051c64ec8399636cb5)
(br 45
(k 8 28 0x2225044750718a37474865a264c48690511920a494d10cb1920ec6b94316e37482a9e1a28b8d50b312632cbf0cb29c254e31ce29e6d88e867a1a42c649191264bca993122e3a46a8db1c639cc310b246504a98b711d2e45989918a3a44dd0d14f374265051051ba2e4d10d145c6a8a70cf12632cbf09518a718e713b36c4dcac9611aa2aca991d1724c4868a71c645c48cd11d239cc30642269290b20e29c6a86591332444d3110b30c8b8c50ad38c6889b9b63a430c94a1a18632441d3d2522b49b8bd1ae554b08b90c34346da322464349d90b1b63545591d17e828e70bf374910d714d4346491122e54c688a115a2942b88f1563545391d10d2e46290716e16e748dd1132fc7388e8aaa2642c64886a3221a8290717e6588e9c636cb5)
(br 57
(k 8 27 0x344658e925e504325070bd35cb08b90b14346a88698638c2ac718cf45c45c48cc3414474868991c618d3b1191d2414888e317a5b8c51ce2266e88b8a123a23a6594d11a434568e91ba39d0b10523223c869b60c88c891a0a23288835a0e28633ca9a160bd35c6310b45c2acb318a2165b8bf11f2261563b8b326c22e86a7620e3545ea5638c4149b90d17a6d845d192162348291117a6486b8cf0cb30c50ca70c62ac32cd114a4c48b91d0cb41c7486a97e31444c319361865b8559132cc44c434cb1ae958b09b622e294838c34ec2fce312b156434898a7a165c92239c2ac738bf37413)
(k 7 27 0x1370e92ac35c508a718a2899514a464294810c319e8e93108724c20498b0a21a3e83b0d723c42ca19723548b86896e1864ec688e918a4ac54c6592b14e898438762163e88f11111e6b86190b0fa868d510710d4649e9552264dc6a8ad2e4010d517219e6b97e14a7185995922632c7188f28e53c6798f1aa0ec9d92b17e4d8619b62166e8e7)))))
(br 81
(br 115
(k 1 0 0x0)
(br 90
(k 8 28 0xad172534a096d20e3245b88d20a2945992b1d24642fc30cb91664ac52a3a09a44c868b94f42ccbd13b10e30c9b10d3744ec32cd70f61ac8592b0b32564d88f1562941868597221a6e83e07b35c5b8658952166189f0cb35432c772ce05a3588f0c32ac2585f16645c958a50c32e430c5992b26c434dd0c4444474d514a3444f90723245c6492316e33c5e88e9ba2cc7488ca0a0d14148692b1662e48c9ae15542c8694318a4c44f91717a3a4c30f426ce30d517e42c7490728644c958a716614a7184795623244c494c317241c6e9ae12f30c5289b1a22cccb10c1aa30c8c94332c438dd2464ec44d5312b33c3186193e41c828918d1a7644c9590735c49862a2e29c3746896e2763546597e1367184d9662d88e9050393543548d18a5048c92f1430c530d170c52dc32c828dd42c838829c61aa568b31d23e8db)
(br 72
(k 8 22 0x858e32263a4628bd11d33c49426d1920e5f8658e34ec3a4d121a2168287190535c6d86890d22e42c658e91b66185c907092a2e5f8b319635432cab14a22674883a7643433cd70d14143443454307b35c4d8cb11942c42c9f08d2ac4dce930c2b4989c61866d8621563245f8b718a4dc6a93b16235c7486ba0a1922fce30cf2f42c50d0e910b32c6b8d12e46d86a8a1a1a32c32d0b26245c434d11d236cc316c17a5f8c91112dc658d526e29c48c8598624674865966196558679ae23244c838d11664dc6ba5620e9e85f9c61865ac7190b41446482a1a20e434828a51c633caa8634ec30cdb1cc3a4dd)
(br 30
(k 7 22 0x2462f4588b319e354889131d23449885b91d45c45d3b13743444c869072fc23a899612226485f94138c38c52a0a24a2cc588c517229c8c9ae36c45c4650b1d22ac9b8d720a4f445c9e9a213b4dc82a1a14e6d9862863a4dd)
(br 24
(k 8 23 0x858cb19e3246e90d0992ac829171251965f883a762a6295410bf29c45cb58cb23a2ac26d0b2a621a9d9231726188891328632c9590735c45c658ab1367182fd130e942c48d1725e4dc4c9412b64c45985f8c914a2cd2b14e2b66b88fa7616e5588c93719241459867a266586890521629c7493d1054dc5c90d30c3549d8ab13632c588ad38c431230ab44c2fc9b31656c8e8b59c64ac4ad0711d1c69d86788d1a22cc9289b32c4ec8291d24a41caa8d71362ac5992b22686882a1620e38c53862a22648a192f26e5046193d20a4448688ea622b46ba3209f264dd1cc38c5e85b9ba33c748d51ae2266588e9252265f8658e318a464918b30ee4d85b92516644c658d714e5c89190b1a3464949111ae1962e45593128245c8caa659c1dc9f14a3a4c308d1964ac899a23f86186311e4c4db)
(k 8 22 0x558e91662dc2dcb910b50432c3b1aa24a9885c9a216e4986e8cb50c5053b0b910d494d714e45c17a8994311332cbf1290d5414919111963a448d0b30c2b46293123e374e30b922645c5285f8fa23aa085b9322cc48c59a56216378a715b35c47d3b0b72ac3544accf226324cb13b20a21a6b8e921632cc30c5262374568cb38c430c336c1d24645f92b44c838c51c61c6444c91191c652868a0a17a256658cf4ec33c58a1a12f19e55a1624638c5c90b1364ec5596e2b621a9d92f0961ae9198b2ce1dc558cb10554c7490b30c4748597929e6e85e8c336c73))))))
(br 21
(br 90
(k 7 28 0x618619252860ec628bd35c6a8a51722846e8931a23a4838a70d618659821a9d9865f8434d720a2cc5fab619e9582345ca264348e8a391925e2263b88999e32474a162cc50ca998616682882911252474a19554eccb1131ba294e309e894a1a474cb17e3746b8829c648c32cb31a244c3543791e1967487195a3e89592326e41c479131964ec3b8e326c738db)
(br 54
(k 7 24 0x2cc5e8b11963545b88c97e1ae5289297225e3786b8cb222539411072224346ea3a11324c7b11d45c374659562829d88ba0a39c1aa538c519626ca09c62464c4db10517a474a093b226374649171ce8584353b27a4d48e8b72aa4944d8b329a1ecaf94113748c719310bf45c2ccdb10532448d0b1d239cc3)
(br 30
(k 7 20 0x42c97864a2626a958dd1293a447465a3239c32cbf23e256598a09c64c4354748bf1c639ca711936c474bc95f23e2fc988b948c504948d50b9464b08bf26e36c4750d49450cb5888a4621a4f90b1961965993526236c36d2f0d721aa98e31113a47398618644c748e734447c478ab22642c748989c639d17)
(br 24
(br 63
(k 6 18 0x5e8b7166314528e30e341442c628cb35c648898e32fc0fa718a545c42c558cb1665c89d9b62ce2dc8f8bf12a276538d70b727c718a50cb3a45985c9362466d98620a4ac899a22566e8e7)
(k 8 31 0x8890514f1bc7384a8a726ea08678ab14eb58bf06a99627c748fa226719310cb1362dc9d8e347c44d230e729e6d8b086aa462fc9b8db21a928718db19e42c7388f1d28b8898e920a2cc739a20b74ec718db29e4dc48d8b2fe32c7490b1ce6185c88ea2639c828e90e7464869310ab19653873a3e4ec444db09948c2e43552317e4dc868db494504e30db1c64bc858e91ce8b86b8cb20a2cc5c8e734468c9d93114a474c789f2ce2768b953216232748919b638c5c8e730c5b0cb20a2dc4f9172322ac588bd2b22b41f4e918a41c434619ae2325c8a526220a8e867a261964d86196611135c5c90719e35474a4616e16e65a5609929a30ccb14e648958b32462866197e16e3a4dd1ce20a294899291ba7185e8ada9e45c618e336c73))
(k 8 25 0x14e4ac748e721a1ce8985b92b14e39d6b17e196434828e91f4474e310d36c44c748b917e9188ea6219626c5b93b24638d1f0d71614645f9371b6435250e31b633c858e711e3a5171131d2414598e7344444919172ce36ca789da6e246c597f0e332c7490b30c1328596b0cb53c59d430cb4644f8630d720c3d89b0b92cc9888894329c32d1f2761329188894f36c504e30d521a36c5c8cb2ce54c7190b1d2618828e91ce688919112324dc8389b9b65845f90d49444c23cdb21a4145f90b1d238c73a2e2d82ad1115348c6a891a2e2fc9e90723a4ec95892a161d25085f9c61c641cdb1371aa868444978cb30c47d4f28245c68a0a23a1f4388e91294949b9612aa2549e90d20a36d190d52264148c911324738718e937473)))))
(br 90
(br 109
(k 1 0 0x0)
(br 45
(k 6 16 0x50c8c8e916e32435cc51a21ae89889a56374538558dd246614288d50fa28468883126678464c32fc26a898839254ac9e92f2ce2cc748c311f4144aca1911434cb1ce1ba44ce3)
(br 33
(k 7 15 0x1131664ec738c322e1c648cab0ad20e3548890524c1ece911d2562b4c59054642b4445134342866b8c322e3a473a161d25b4869050ad53c888718a6a22414692762269888990b4744f486a32222464a510b28e4f4988d114a47c9d8e3166c786a8c32e4cb)
(k 8 24 0x23a27642c4a93122e618d12463a4528dd14e19621cb310b0cb30cb90b327644c8b8be05990e658e914e2f4418cf14a3584ecc30f65f85e96d0cb5644c8ad20e4c45288f35c35d2b0659562ce588a507130c9b018a6271842d0510b494478dd22626cb38619662828c86aa622b4748989c61aa868869053447d1ce17e35c5989b256264478712262b46a88885ba764accb10d1aa21a6595342c6e8478ab2524345e911464294e90ad1963a4739192e42646b9110ab44c44ce91ce4145843b96723a2cc898e9256658419131024345c8e71863a50b0e7226988749ba10b494ad8b926e35474a460985853b0959964f51d0ee4c4898d7166838289c61661ba558e711130c5b85f9aa41c4ec88883a5644ccb0d5156434738c31430e45e8dd42c1865b913222355290ab17a445191133a43548e8bf1ba39c8c9721aa2b4e30c46d))))
(br 72
(k 7 24 0x11712525e4a48b8d544442d412564f4a689ba1a1aa5f895a3a26e6d88c9131b698841c6da6e9d8599132225f4b08c53241668e90d24a3a4a116b2164ec6da0a23a4a48b93138c4a48393b2b626c978d520a2ac8897d1b62229b8559d291850d2519622e8990d26e41c7497239c3a4dd)
(br 24
(k 7 20 0xd50cb18a8888fa7645c9895b1722ac2e4e90ab62c6e89289d996868829174744448e8b70b348d070d520e45c73a56222474a79191a24945c867a1a45c6e8e744c48c829191125344150d17a2e44d4ad22e374748e742c3149893725644c948dd282444e314f2c24dc989071c6434db)
(br 45
(k 7 31 0xc932c889191622f44f86323e1194ac9a89f27a18c8f96e50c948c5166282749311a24346e88ea0a1722d674a461662167492618a8b85594e20e32cbf0dd4ec4446595321a23e9d90b1324c47498639c494898b32d64ec9590d20a29c688c326241cd71170dd4a4e315518648c4bd3b26241cdb)
(k 8 33 0x232174a392f23e1ec4996e35cbc96b13253cb08d526e3146490d1a221a6e8a09232fc33c85a2e16e2326b87b1aa4344c8dd2ac4353b0d729c26d051251aa444868991ae42ca08e930c41c8f91925e2cc3552b1d2186869671074c46892511320a344bf15327619e958b318a2e53732c738828a52522c4888c51ba7185589da224649190726238c869b620e11942ccb22623274874a6e3144dccf1a216e3251721a37423a6597e2569d885a0a1662b674905276918a19050d543432d0b14a3444c9311d2618e709b0b332c898b90ad42c5392b1ba17a445192626b88e9172264444c52938c30c4ed1726e48c9890736c13)))))))))
(br 207
(br 81
(k 8 37 0x3b97a53c9892b10e27c5298b2b65649d889a3a23c978a121a2cc4648ea1624a8389d95a20e588599321667488f8de374688988898c9464889411425346a8989d256c858a52b221a6e89f1534ec4385fa3a4bccf03197e538ab08691d29a2869295b33c5394129e21c4d89f23e41c97867a466b89191d28229ca79a322e2cc9da0a22226c9b8a9ab62be47c67a7659c6a8b929e2268e8ab0ee1132b6a990548c4ec86b1e2b64f88f891a229784ed0d45c4dce90b942cc30c523a4349495b29a2228f88ba0a55453cada6e60c47d4111d2869e8a9a5e0b29884791323a26494a4a41c25a898a9a864c4c590d2b68c88990d25e494ac9313440c350d1726e41cad92f1dc45d8f11d12d33c4348d1195045395911d3244c8648ee294689074ac599962d61126491120e4dc4c8dd20a35ce309b18645cbe8a7119294558e31326d8e7)
(br 69
(br 57
(k 8 27 0xb947c50ccb13b4348392b1362ac8990b19e2b2748c91c61d26e842cb713e2ac618c919e226919852ee8c81928e9962cc558cf1722dd6d1251d2464538b31c653d310bf0e92dc718a717a33c5590b10b172598868e32766192f12f24a2b44da3226e4ac859072264bd4f0b316e344748e319e988ce1cf2fc688b911e41c7492f15b2dc678ab216318918a11c66d8339231b644c648d11c662885894a324449290d14f5b432d3118a34455865a563a43142ccbf44c4c4e311720e38c82ab21d26e8db5d42f41450b1862165c93121a33c8289f1c641cd71ce0c9b1)
(br 54
(br 45
(k 7 28 0x2b45ca163748f9231aa2167491923a6ec20e6ba2625ea99170b71ae464a98c91663748291d0e948c6a88392f5644f9175ac2cc6b92618648d8b10d4ec35d2b0b322648c8c8dd2ac538748c333c2cc45cc316e5f8898e94c4226618b726226ea78b91aa2268e95b20e658889311ae20e8e9c62866d8e7)
(br 12
(k 8 25 0x16e48c748e72264445849b90d4644ed351131d239c6793542c32445ccb1a29881c4c3216948474cb0b31c52b0cf18632cd71b616e3a45f91310532c738db1861c49b0cb1d239c42cb31b69785b956262444838db21a6283a48291d30c8691a1aa4947493120e2dc918bf1ce3183890b1d235c739051ba41c1c5611071665b92623a2229d9311aa33c688e916d216868689075642f4d70bd20e43462a562224645fa261aa44cc910d232558e714336c3a4dd5d4354658ad222294354b90b745c6890517a18c4f90b10b35c558748cb33c44c7489f1564ec8e90d30c738619b62264444f90725647c7398a338ad85c9ae2fca68d519e30c6489492b4744446baaa414414868b94ec2cc2fd131d29188b92523a4a46aab216e3253109f23244cab0b7374738db21435c8e9131964c4e3)
(k 6 14 0x47c9591318619644d251132b46a86aa0e232254508c91aa2dc6ea161194c4e914325632ce311324a4ac4f8ab15a41c888418b32263293116d2dd0d1ce18a30cdb)))
(br 109
(k 4 12 0x26e494ad91926230c7392321a2ac478e3)
(br 115
(k 1 0 0x0)
(br 45
(k 8 22 0x6a8ab16e2828b90523a27c6b85ca164ec44c658b72b242c6a93b1d26185b8d723a42c8f0d726245c9d99e1d26e86a89b9964ac568b313e41c5b97e22241c6a9c61861869d90b1724c4748c910b4647184792b1c66b86593d24a5b45e91121a89838864a3241c8288d16e1ae858e34743a4dd5d41bc978869661726b91711e4ac8393b14e1923544799619635ccf0b31ae4ed1f13e19630c4f9072fc45ce319c4943a5372761568991714a1f42b8d120e62c4649ba1a21a42d051251d29488990b16e478749aa21a4649191f17e5c88c90d20a21c6b91d15a6588f9c616e6e90a0954ec26d1311e344979231663a444d070e92942ad5925642c6e85f99e22241c618ad35c35ca79131724348e90732c434899071669889891d38cb5)
(br 51
(k 7 18 0x9193b22623c958ad0cf42c838d51432e46e86e9133a432c898b34c4354569c625650c898a19862cd0d1170ad44c6a8e31231c68e8648e325e35c678b72b698889a1a20a44c838d553c4649b9231022846490742c21a6592f0d230c85a761862fc8f8bd16e5c8dd2144648899b27656c4650515635c95855a16216478d51ba1ae8386188bab24c4e913b21644c61a1a23a35c6191738c19)
(br 90
(k 7 22 0xa6a6238c9a8a517230c7492528222642d4f10d4442e53b1a941444c4bcc32462ac858e31ba8e88e90b20a375590cb0c344c7495b0c32e48e90715642c49444d1d2cc3a5591134c4354749192162f4558b94ac34462a4627c32c8694325623cbf04accb50c6899e23a6e8589c6d886190b27a5344353b17229e83882aee48c4f4868bd192898dd13d21a4ec30cb92163751d0cb20e44c59a6216271aea286264464cb22630c6287115a41cd7)
(k 8 27 0x2222e46794f23a21c318dd17e26c91891a1617a8995313b11144c978d129e54c74959216618838e9226374930cb2262fc5b865972b684a48e996988ab1190e942c8e89b17e2165b9052cc444474cb11e314388ad20e6b8889071aa7182bd3b15a354958b117a314558c910e54c5f92910d30c858b317218633c6592b35c918e310d232325310e91c6444868d144c4ac8992f27648c5c9071aa434828e34743a4dd5d42acbb853d1944c4a559113474a68a196e1968285ca46246988619c620a678898e33241f4618b311e5f8918ad1722ac53a7637485))))))))
(br 57
(br 30
(br 96
(k 7 27 0x41c388c904744c4a5230bd4ac254390d2226474a510b2e40ea65a620651c53b0e956444c74a6a18635c30cb318c33cbf1aa22632c31926196558e71b61964446d868986434558e91aa4683891d38c36cc511d032972618e90f624c5f8e31565b88586f21a4c4838d120a29c9d8db26c344dd)
(k 8 24 0xf62464dd3b11e1dc6e93124a39c6b86b1262465992b0c32764c49287f18a4345c89d96e33c4ed770cf35ccb11d2b24ed8b0689968389b92b1664d86e9231d2558648ad0c51ae8888f0af3a44189b11953c83867a4a2cc73a2629250432d2526e58432d19156414868e91ba39c35c748d521a4a4c30b12222049b42c264568d518a41c5988f0d62dce312b10d4ec718e72466d8598b11133246e8d114e464234ad0d715a23c5291f1d245c9d97a1965f88c97239c2b4db0658b22868f8e92be374918bd08a2cc2ccbf0c627c978db2dc222658c31b6628204cb2261a4468e9256284928450362c44c8db14e3883b8b31ae36c5f94f1ce2ac32ca70be4d88b8c316e32c478db38c67))
(br 54
(br 186
(k 8 25 0x10510548ca18e90cb4349587199239c50d1912b2cc29c9595617e132658e311e4349b8e91ce8981952523a4144751911945c649411d239d0b09293b32c6b8bf22638c4fa0e1d26e8719250cb1c64ed1d0892f432c71a7a1c6958b9105226478829aa2627487195a1ae38c82a9a16e32c9591343433c618b712b32c8c8c92823a473a1612b42c598c91ae48c898e341c3a4dd0c42fc9b88fa0a38c649732be5546e8e71171d2918a1a32256374ab0bf07b30c5c9191563189196623a38c569251ce3a5130cb1a253c53a0e1ae4ac8e90d20a48c8c8a520e4ec8987b22e324748e71ba8583e2163a46b90d26e1c4a9885a76324325130c94ac2dc8b9561dc35ce313121a3a4648d1234738749ba1d230c5f8e34d430c5b96620a4745597d21a50c5687d4643a44c8d118642c838bf27645c7184c87124c631231c62ac7398a19644ca792b15639c7185b9661dc2aca71aa4d8b62e648cdb)
(br 216
(br 110
(k 1 1 0xe9)
(br 45
(k 7 21 0x44c71874a5225a888958cb434495411134dc50c958bd464628b31ce186232899562264ac7193b48c44ca191929a4bc4fb161d2ad8b391713230c4f8d70d72b44988d1d239d0b09f2b21968593b1c6828858b716638c468d741c2fc4990b11e2cc2ccab13b38c6310b22632c748c520e4c46a9411722269593b0cb2165b8bf1ce38c2dcb310529c3b93629e4ecdb)
(k 8 21 0x1ae2cc558d51923143a4c30f645c474b726223a9586197e2267189890d22244c838931569d8678870b930c8c88f1260b230cc91422325283e8c32b25b8d11052644949791719e5349891f18644c719371bc2248d18a658b391317a68cc786b8c63145f9411c62e4598b71254c49d8a70ee4d8e709d8de264db0e31364bc558d111e33c2acb71d219e86888986156192718c325e41c748f639c38c55a0a1ae4c42953b0c944c44d1d15363c474b32b641c474474c94ac50cc511126c4ec958c538ccb1251ae464a78991254dc35cc309143435492a5620e649411d239d0b11718648c5684536c31)))
(br 45
(k 7 20 0x24d111c62fc678c31ce4bc82888a46186598b70e922235486941186414718c629e30c24a4d87b1d25043eace374738b7132858898b319e2dc8292321650461aa611f54ca0a7622638c618ab14f22623a3895911a658b394f42d170632262cc718a71ae2fd070d720e45c5f93e29e4ecdb)
(k 8 28 0x11929e324748dd2b2196988b92464146b853814c6f26c6e9561aa5549b923162284528c917a1bca08dd1569d8b31ce38c2ac7398a2860e29d8ab1d24942595930c32c3b8b341c3a48f8c51622547388f1ba1bc4d8a51a2468719171869a855847d174ec7196e1c64ec5590d27c2544d8e322e09ca489309635c9798f13e2cc3545b95631830c3927627c078ad16753c418a990d2cc4786b93611e9b84fa0e074464a50af56433c6ba26234748dd1ce1aa3a43d91718d0b1071ae20e4d8e3192314374ab17220a598e713b1566189795b27653c5596e1d22828c91d21a232505790d547c4648731e4dc614c1a0a20aad89796641c35454cc914a958b892b38ccb0cb13233c2e4c31aa2b44689b04d2a65ac4796e21a46464aee24aac8a5282374748e742c3112524638c598c313239cdb))))
(br 72
(k 8 32 0x6b9470b314e619290ee45c4dd7310b54c42d7718a344359892aa41c528bf23e22e47c9b9550d63a4a48b320e43543096aa6414415174ec2768291126e42c3b8d122e9186b89922e19e8e9071d24942c50d1a2898598c324620e8e8bf27c42c33d1314e1f4688b71aa4d835d251a241c8e8c922e3a5591432162ccbf9072262f45888f1d212953c47d3b1d241c688268e9564bf96e17a6b9722c23a4838a1a1a4649b94f1ae2ccada621aa3245e8d118a47c599231133a426cbf2aa23a8393b21a958e70d713d254569550b64c43592b13671826c52a7639c4c9b61a23a4dd)
(br 24
(br 109
(k 4 10 0x958b32b24dc8393121a23c718e7)
(br 51
(k 7 33 0x13b0d6232114ad88face2f46897f2461acaf8dd1664bc5f96e16e2585e83a254558538949862946e8d10d62ac8388e1968985f853a2e30c7b10b4ac35c930c34d42544186908a3443e8e71124d85b93e13630c771c617a30c5587721a3748b8a70ba16434899075114718c61562646e9411a20ee6187d1022248d03547d2e44c8c90cb2544d8e2186226888e31a239cc5)
(k 8 25 0x4448f96d11e3545ad4f3162acad8a1a3254c5c9312763a46e89da3a22e46473a561968389d8a198635d0d052996196888d70c6494ad88f0bf26c9590710626a748b31ce898478cb2322325b9230cb324828cf0f624aa0895a1a374748e70cb3063a4a09290c661a1626229c618d7136374e306aa3e41c8891913b48c55864a5634432d25136262748a192b4340ee50c6b9964145988e986b6845d4316747c45d2b20ea795b092872324264bd11d1ec285171251aa61892a82286bb93b07d4345283e9d28588e88ea221666595514a4dc4648e992162838e944c73883917162444e30e9375b11071130cb2229ba4a38c748b68cf1aa50d0d06318a53889a2e2844751911d2326488b9a22223a48e9195044445e96d1724c47187d5547386a50d11a38c8e85d17a295050e937575)))
(br 51
(k 7 18 0x5686899630c3e86594e2844f85e8cb1565988891d1863748394a2325c85997e39c7186a8b31c625638c659ae39c9b13b22e16661868a460fa5c92f13e38cb703b0b22043189f12a2cc71865986264710b71c62f46188f1a239cc50e70fa2948b9191c6264db)
(k 8 24 0x2ee494a7882a763a46e88ba6218a48d1d0e916639d2b14325639d0d12b1d24ec6e90524c25665a0e15632c57d1714e1265f8830cf26c32d4f0931d2688b31ce8983486192a35c478b7136718294cb039264448bd11a2543187b11e3545648c95a374748678e71ae2dc599361922e45cca988f2dc748dd1ce50a1620a4dc9193123223c739b60cb45ca18c31d22b4628d7166434af92311d38c5c88e9251c62e49b8e921a898b693121a465551ce2da43432d3b1c68284452f0bd4948e9352525dc919592762d633d131923a473a161721966a8c51922fc6b8d122638d071732466d8749baba88e92516d5047493108d282888899112da328719074f42f48896d1562e49eaaa26e5b495a1a12a34486a0a29e2e48991107d4748383eab60e2b698517e36c98a320751f48e8d515a5083e93d1c65348291117a648e70d1374c1))))))
(br 45
(br 115
(k 1 0 0x0)
(br 237
(k 8 31 0x2cc474b92e656cb09372a63246a91f26233c4744d8c944c7495918a26435cdd1a21ae8385b91343444d4f0b74ec50d050e92268b8a71251661ec6290523247c9b8810d627c479071aa56c5b89b2fc50c42d1316e48c47c60a7623a888678b326c4a57f1131ec59c8b845d3b4357711118a55885a5e26e7488591d35442d5930c4ac4645854f45c9b91f16662c2dd0d23a22250c9e93123a222af93716b2cd1310d1ae82897aee2268383b92b1664c55b32c30c475130b541c4c92922e37435d0538c41c529231565548888f1c6464db)
(br 66
(k 7 29 0x11f26e38cac8a132a2b4528d11664bc928d728653c35d0b10d32c2ad6d1254ac749070e92e430cc914f2865dc91a322764ac7195f20e3542e52513b43432cbf2e68e89d8e328648c9295b4c422ebf8bf1195e49e91d1294946786791e20e6154f0b93444dd0d44c6d8dd)
(k 8 24 0x141444d71aa2dc62937192374688aaa1a1a22dc5593123a8c94f22e29c45cbf20a1aa24a888bfa264f49b92f2163a4c313723a3545c897a16494868b316e35c42cc32b62fa4bc8899e2168388ba0a658958d529a41cca94338c41c989b61aa2dc6b85ba1656ca3859a5e27c32ccf1260d71d232cb52ac33c558b72649d85992312b2ac9dad619e24c598b71724ed4f14e1965f848d371324ec7490b30c5e4d18c338c53c9596b0f64149d8ab12648c434cf2be2166192f13e8b8989b6338618918c32da41cd71662ac2ad1d29e4c430cc590b44c3153b11f45c2cd2b1052163a4568ab33c45cbf1372d65847492522250c8390532c314569c61866d98226217a44d251aa24644d110858cf2d51d0dd2268686e932226a78a98b34148b8a727622e5f8919111114ec5b94d0b742c42d2f10b3547498617d464ad95526e42ca099715a52488845d2b4bc44d0720a6589891120e374829c636d75))))
(k 7 23 0x56448cd720e24a9491d0b52ac4ad0d11353c42c949371d2a08a710d3442ac4bcb356c8b885885a265645b9412a653c8e91744426ca78dd5ac2ad050b32fc9d8978b9276166898b5aa6216558d52fe3a4c3085a4a4dc978ab2624648691f1175ac8e88688ca821aa9ba561aaad89492f414554a0a762c24a49899265832d3b09126c539371565b4958dd38c4ec959232aa6d8e7)))))
(br 81
(br 57
(br 115
(k 1 0 0x0)
(br 109
(k 1 1 0x123)
(br 72
(k 7 23 0x32c475190bd196898ad0cf234838d11d237430cc50cb1dc2765f93e1a291865a5621a33c898b135c42c358d71325585391d0d133c9d92b216318539c617e38c6896e2cc41c7491f2262fc658bd0c3464388c51ae5c88b9251d22cc45ce3156186868c529e375310b717e2f444ccf14e3449b)
(k 8 27 0x1562b4cf20a41c6486313e114918b11322266889596e2845e85b98a26e748dd14e2cc4949191118a2e45392b35c474a788fa762e4c18a72b235c5e8e930c1ba4c91738c45c4451324a62c7195b29e0ec44d3515b58454cd71724ac3588291d0e26589b20e3745997e21a4749b88ea32314688e90e9172898899921568288592341c4348c8bd1d241c6295a25e414a70b72cc5ac898b916626c95867a4a41cd70d73744146791115a17a648889aa2dc929072562cc6e97e11345c5391138c3115f0d521a45ca198b0d626d1f21622e659131662be2ccb70d54ac30c898d720abf8465131963a4ac8919ae504828d51922dc5e8c323a4eccf11723c47483a5e14342c6193b19e44d4f0d737435c204cb0fe18c3b92f1ba3a4358b72ac314a19a314e26c33d132b205c9a8d729e18a6896125641c928b31ba5f89d9131ae2646e8a738c3d))))
(br 72
(k 7 22 0x11d11744c44c9b1d22cc82861a1a2ac738b70b738c2fd0725e2222fcaf8cf23a4346a89b0de374738b720e29ca792f4ec4744351119238c558a51aa2cccb0c91c623e8b8dd2464bc838d74ac33c2e46f09f30c5b8e91ba39d0b0e714a6d833d132522268b91d0b32642dc67a9e23a869410b74ec538679ae37444c8b8cf1965f859a0a2324342dcc524634444ccb10d414474b90b735455886a164bc7498625654c6e91338c738918a536c5b)
(br 12
(k 8 25 0x5ba3a226658b31365846a8629921729489ba1a1362e4bf07d4144344a51307b45c8894107b48c558a0a1627cc18948b92f47498614a718889050cf51c558c52c22e43b88f17e53c68d1f13e41c314e318f4945992b35c30cdb1ce14e53cdd0f4504749432762b46288f23e4dc918ab2622cc898d71a22268b89b8d720a4349d90b16e2f4748dd29e678679171723246597e196538889591134748b94120a282918869aa286c1886a162f4978e930c254569311ba7189d9b639c5b)
(br 45
(k 8 31 0x11121645c749071ba23a42d0514343435d3b1131d2a992b0cb2cc6288c8e924621c688c32dc6a8568cb2fc474e310b23a45c898c90b748c324cb15621c29444c9b23a3744f94f33c3753b11319232cbf0cb5042fca70c52524748292f1aa48c5c90b1d261830d3b1a344c599072566b8a089938c310ab1ae3445b89f2761bc3750b0b34bc48c898cb1d2374cf065a5644c688cf166a78a711319232cbf14d28612a315111562dc474cb1aa4bc32d0b1323a4c31171962ace30f411d35d1324654c4d8bd14245c628c91723548592f20e4ac688b71ba3a4828a70d72cc44c6a8cf1ba2ccbf08ea2645c838d12324141bc42cab14e3b8b332c2946e9c65a86b8b9166374648bd18a29c3245997e21a314659232be2e48e8d5216196978e930c41c858c319e3745f96e22e7190a39c30cdb)
(k 8 25 0x1ec3589b2162ac6592b1662f43a45996e554648d51132fc474e31ba14f4dc3489b26241c5290525620a6b85e8d514a23c7d1c629a5c8c90a7a264c51912520e186a48931020842692f14a23c948d51c68e8a79ba4283d90b17e21c8392b1662261ac959ae1ae2cc9b13b29c5581d8771862cccb0e917e5b83e89b38cb512309f4eca792b2b241c4743596e2765f85b9664c44ec43a2e19e2fc2fd112162ac5392b1d232c838b344c1f44389b38c3a4dd0c40c4db1ce3f8869192224742dd231563544793723e4c4898d70ad1232a650cd71d267848ccf3442d468a0a2268b8a711322e324bf18b16d4343051d1323142588895657c5b8869aa4bc858e930c44c8e88ea2250c2acc91aa23a409412b62269d8a731e216958d120e22e828b332c2b46a871286444bc8a722e5045b9c639c4ec4bcc336c3d)))))
(br 69
(br 12
(br 66
(k 7 19 0x4348299648c858d72262b445c859aa2168388c9d21ae30c6791d14e3a5110c913e23ce31ba1ae286354c319e4bc33ce915a284828a70b717229c5685f32c17c47966196474c90e937429c619c611332c598ad2225f8b639c1b4db)
(br 186
(k 8 23 0x85a1a474475130e9504719071b62768b89788e9c63a46d8cf48c4dc6d9422524ec859231c6828174a51724f4568951b68c84a89b1251d2858cb0ba4745b8899112fc194710b14342f452a0a24a5689e85d10b2e4569114644a4b690d33a4f5551112aa464988b93144448990b2463a4568e32342cc9d8db2265089e18638c4446da6e2fc48d1d17217e9d874a1622e42c6da1a21633cd714122244c9891d46447c658db24638d051a92da36cce8d527a4c5551b44746a9051663142b50b2b248c464cf1d217a30cd711d38c4dc8c90d4c44acd110b21a46471aaa20a5086290d2ac32c5f91944c6d8e611144c7199239c3a4dd)
(br 115
(k 1 0 0x0)
(br 110
(k 1 1 0xe9)
(k 8 25 0x50c9d8d7256256b68619b617291886a62324444bf1310d530c868d7172658949c626e2c4918e317e2f4478ab192898a08ab18620e9190511138c85a3a16e30c434d71723545088997e17eaf88fa0a0d542c810a11322545b8a5136314569961aa4dd230c336c4dc5b8db23c30c7491316648c679562a64a4558d53242b4888d538c4f10511f30c748a79434644646f13e65c4ecdb12b35c98865a2638c38c748db48c44c658be20a6785b8d519e2f46ba521d236c898a71c628463105226688838cf1ae2cc718db23c2f42e4b716227c678c326e2ccbf0cf18632c9a9311d22822fd2527a38d5510b22629c599561323548890b16e648e620a19e3293716d444264e311e29453529105434be8749421329a9411b617e3a4718db18c4448691d20a5b8ab12521a48c82a160526285291d22636c98a321c618c858b73244c44c4b12822f4648c52b22947491a30a4349795b18f41c8c93d19e19e858e95546d)))))
(br 109
(k 3 6 0x995b10a48c838e3)
(br 45
(k 8 22 0x3a4c320a42c558cf14e15a41cd71ba38c38c6e99218638cbf0b71ae33c85a3216e294538ad1ae2e4679961aa3a4838b72563749188f1661aa2f885a9e1869789199e20e718a71111c62ccbf1432624ac828d72be53c6795b32cb50022be3142ad0d11e4bc748d120e4145391313717229c568cf32c47c97966196648e30e937432c89a9e1aa32c569112ee374679072fc850b916a23a44c6a88129e4dc678b932c2d4d71132ac35c6892616a598dd20a16e9185b88993732c3293b2d64bc4c9291563547490b1a26186588109641c3189b1664ac498b117a354bf0c3196314e3002578e7)
(br 3
(k 8 32 0x1660f6618e915a3890b1ae2f4528a726a2164d8dd246136678528479722cc618e91ba5b8988c3226374630cb1322c4528d7234444c50d716e5588385311e71823cb71aa2c49d89f20a4dc898a70d52fc678679ae38c6285b8cf12642cc91ba48c42c5b96616e5584c84ca76354858e919238cc373c30cac92526241c434b9232474434bf22e1963a4a512b35c2f51312357c7188e8d1232828a109f19e558598ab14a42c619923757512b0b741c45d1920a3249b8b117a2846789a8a647c318c330624c464e914e1868988898a20a688a19132fc6e889a4618632c478bf1362e4b310b19e6b86b8dd2ac4448389938caf1b473801)
(br 115
(k 1 0 0x0)
(br 216
(k 7 25 0x9d90b1863a46b9310cb1664450d11f2168e886a262262cc8f09f2e44ac618e92ac44cdd0cf48c2b4e305c92b0b730c648a118a344918cf0713a46e91309b12633c598c32fc32ca711319e30cd70d716e2ccab09f20e718434b92262cc8f91d162284828a713b21a23a9591924a44c5988732c499231a233c4c4e91ba0c932c5991920e414bf10b19e6b86b8dd2ac41c4c9c6578da09885)
(br 39
(k 8 20 0x45c4353b25641c4989b10d2cc9b874a1621a8985b91e1aa5c86b8e92ac44cdd0cf48c4348889323223c558b718a34432d131112b4748858b322635d0705b99644c588cf216928749ba1d233c9ba46ed8a18d538c46498874a2e2568e8b91ae26c32d071662326495f13b41435c74a162163245295b20e8986290748c6e8589c6ba82fd131965044dd3b26a3a4828889ae2224155912b2be4151d12b2326489b8d5102918bf9c637435c8e931246156898a149485)
(k 8 23 0x10b1d232c988d50e930c6283888729a33cac9111864ecb710b2cc3a467a461aa42d0711157c35c8e85ea7642c53a0a2165088c9133246e86b8b71665585f8a715a71865867a162cc618bd0c3166889170e9196528959ae17a48d130bf38c224689194145084f8cf2ac29c598ab286354978a521630cc91baba8658b5a2653c196868d130c6b89b1ba22683893093192598678c320e4450505e9ae3a486a161ae3a4898b12e419692ab61962dc9a8929d2958a98c31424449291f25218c4989b30646489867a163751d11319e91842cd71ba558899231327195e36801))))))))
(br 45
(br 237
(br 96
(k 7 15 0x38c8f87190b35c8396d25e4ac4348890b23e4bd3b0959ae294b6a3219638c86a2e24a435310ad1374349e9251172fcb68c92321563a4bd1252aa3247d17f29e95a261ae2dc42c899862fc8b88f19620a5592f18a38d1d0e917e6e8e7)
(br 66
(k 6 26 0x21644c9490d23e284979071aa1262dcb90919ae678e91ba264688b30b33248b86897e1ba5390511321a464648d720a2cccb1111172fc5598b2b632c8595f19e0b9434d51324bc464e930c444bf8dd38c738db)
(br 186
(k 8 25 0x1191aa444748dd0bf19e35c568dd24a39d0d10d222658828cb23a4ed070b91a2144468c50e228450d0d2aa324838dd1ce898444c50e2374e312f2aa494b08d5119434948211624447495f20a3246e8e742c42c869190d144c748c51663245388897e1d2444868d723a4bc5999641444c8c8a399624c26e869aa524978991d2618e712f3742345691d1ba719221263a4a192316641c628d516e5049d8a9a3a324474dd20a20e5f8a712523257ca08ab1922cc8299639c21a8889196e4ec8582107d3549e8bd1322327498615a4c46e9c618874855a2245caf8c923a276a087489da2235497a4616632d071ba39c53c9da0a1ba4448e90538c15a9294120a3248c9531263a4738dd42c6d09e9861729d94f2622328e84ed1717e9588899213e6b844d5f33c444b31ba39c2ad051071662e46a8e948c4948c91d246414739361352b4498e925e3750b155252414e32d4564db)
(k 7 31 0x44c928e92ce4dc959531322526e8c91aa4bc4d8b709f2e42dd0728647c2dc44cd74342d4b30b753c226749a22468b8a71112fc8288e8629774445988b9d223a8c89b20a62c9185f16e42c6b89325e6186a91d1134342b51712d4d49789b8acb0a888889662b282889a0e186bb99639c4eca18cb2565349489b38c48c718a7a86584db))))
(br 96
(k 7 30 0x465131d21d44099e2dc504c927648c5881646f2ac6a8bd0c92541dc630b72642285592627c114bf14e19e24c4f9ae1562dcb3123123474a79592622ac7493b30c444e30b91ae33c5f8c51ba434538ab1323445990508e8fa4944c8a71a2254828b332c53c32d1d2b24c4558e9276618889c60c8216949ae54c8688f29e22e958d51561ae5c885a3a1869d8bf11d14a2c45c90d14e2ac6b8bd1668988e9c63749110729e6d8e7)
(br 186
(k 8 26 0x24633c828c31ce1ec889171172865045c9071ae414cb0cb474a792f1261ae39c6a8b7186558c59c617e22e718e716e48c4f92f4ec4645f8c91ba38c9194f1ae2cc73a5614106a5c8d51322c4568e91ce3750b0c31aa256658c513648c748b91ba25623e618dd1ce2b50d0cb23a4ed070c90c657c9d8a71ae2fc498b917a56c418c51362ac918b31ba39d1310515a4448e8dd38c4642e4cb15a374748e742c1915f232324a0865a3a5546b91120a53c47d3b0a72e44d8749191924748390d2462cd1310d3747383242f9052be4bc9a9962b46e8e91ce858568dd18a444e30c417233d0b1863547490d1352fc434b312b38c565052a625e48c71a3a0e330c558b725e33d3b11919e3a46291114e2ac918b31c64348fa2625e6e8e72444acdb)
(br 231
(br 109
(k 3 4 0x25648c71907)
(br 30
(k 7 24 0x35c2465b97220c828710f633c478e91ba2b62ac991073542acc51923448b8b31112fc53847c67a26216af90718a2dcaa92526e222a786a9720fa5f88ba8229c688d7166414cb11126e45cad8cb15642cac8ac9d235cc31ce25650c9d90716635ce3)
(br 72
(k 6 17 0x1ed0b22e2ac678dd1063a4628d116629c5048e850a261564c95514a29c1dd4f1a22cc6b9964144348f8cb2163a4ac8d124635cc31ce15a2dc5989b14e374e3)
(br 24
(k 7 22 0x1d224a898ab23e4ac6a8c9172226a7856a2e1d2689431662225f8a711911d4b46a93121a5549287d17219e5f864a8614f2653711d504538d120a2cc6b99621a2646b8b92523445b8d52b24c4564e930c7388e8a522229c6b8b316226ce3)
(k 8 30 0x44c8e94124a2b4cb13e29cac94f1ae24c618e30714ec5c86aa1a19e4d8659561115349298a1d26e86196639c25e24d431c6828618e919e4bd2308b98638c6892f19e3a463091a2e51c4f98b2ee57c599051c6444a792f2765b88e8a717e24c4f94f27644c6ba0e1962e4a78631ae1ec419170d730c4f89325e3a46e8e742c22638c7111e2cc558619961c648c5c91319623c73a86222748748e74bc204588b919e1143a8d1192284528bd071264978dd1113a43912f1c648c659552263a41c5110991ac5c88e0ba50c6a8ad2223a48d061a224946888f1ce628ad867a2624c4d92b1ce3a5190c31c62e44f8b322232ca792f2765b838d1d29e4ec898d741c28e48cb71ae2348b86325e374748e742c19)))))
(k 8 34 0x2a64dc8f93510e294829732221174ecac91130c748c523253c6e8cf1ae39c32c739661724c49d91d48c30c930951722b45389b19e2cc628d72221ae918dd2ac15e6590725247c6e92329e4944d8b10cb2fc4195b37662c9d92b1722f4558c50c629c498559ae222598e744c2b49d8b72862944789b38c2e417c3e89919e1ec569962f426c559ae4bc434c313e24c748dd1ce8588694f20e5ac629372822ac4c8a09d2324434dd0ad45c324bf0c929c688889664141aa85856a262ac5c8369d223a8694312d1f445cbf28229c464d120a2cc6b99610b26e47ccb27648c978d51d2618b09071662c44d8a7222718e70c424c5c8c920e3545585f99e2565b88f106374628d116629c4c84dca98c918a4ad1320e23a868b91ae47c978b32866589489896e7490511f2163448c88c9d227c918b315635cc313b11f50c8991138c7392229e41cdb)))))
(br 96
(k 8 27 0x19620e8588f25e2dc5291715530c6a90d11926e56d4f0f62ac9589894f2e432c95a3a21643482a761662acc90a72fc57c4f51917e2e49b95521a898889c629e6d8dd1ce11935c658c51a233c558d51d21968684da0a2464dc988d10f62ac9d8a71d26186597e23a57c5f8b926e55486a2623a718618e336c6e8e704c4a4aa91726e21a6791d20a10d42c9b95926247c689864ec6a8a70b7284558899d2314648559ba1922ccbf023a162d63895511a344898bf1921865988f1720b2558829361563252b18a6588e9c639c4ec2696121a6d83215617a6b8cf1a23146e8e92221ae598a722e3243245997e2168283891926e20a6889313229c568bf142262558899ae2e4474829362cc629962da474e31ce29e6d84c48c9964749493510d4ec648e7246246688ab1d238c38cdb30c3d)
(br 186
(br 109
(k 2 2 0x56cc3)
(br 12
(k 7 20 0x46444d2921a5045c8d52224746b9051ce22e7185fa761ce38c5994e21a314979112b653c688b916635c7493730c35c6e9130a71ec4d91715a3547495629e444a190720a38c4dd3b25e1195049ba56314599960cf494be94d2222ccaf89f25e45c6189ba1a41c6a88c99221a828e91ba39d0b)
(br 24
(k 7 23 0x1ec2fce311a314a78d122e26c33d192824dcad8b70d6374869051ce0c94ac7396621a444978e72a6464ad9611723a49b98622244c918e922e2b4ab086a864ac7188ca26226464c911d23247c9b94f24a3443ba0e20a5999622241caf892a464742650522e464648dd1d239d0b)
(br 72
(k 7 22 0x10b22254c9e92f25645c748ada62216868a11563242b5190cb2b663c95a9e1ae828658a0a5648c508e325e8e8978c513e47c9193517a53c858e322e41467a7629e1665f92326e3447190d44c3a4dd1ce20e1ae888e31a24348b898a3224a4ac68a9e2b28286197326238c91a3a29e444858ab21a4dc828cf4ec3a46b8bf19e2b45c8e321a898979ba39c13)
(k 8 24 0x5acc589f22e2867198f26a5cca384b2a61c6499372b62465994f18615a5592f0719aa2e46e93729e1c49789920e29c8989b4ec35c354e316639d2b0e321a4c48c94f0cf17e898d71722be4151d11323238c4c8c32b26484ad3b25e83882966658a08ab1924148b8c314a1ae9491126a48caf883a5e4ec2b5131d239c6ea1619e16e748c313b44444c8694125e45cab1ba2b648d051ce2562cc889061ba30c930d51862645691138c2fc9b8a0a2e41c7195321a1928c8d11191c6828829666585689928241c2868c96e57c2e5231aa19e57caa9412f48b86b98621a828899d2324738dd42c13)))))
(br 231
(br 30
(k 7 24 0x7b27645c9188f15a2dca79252562cc4c4869731ae6589d95926249473b162a68e89593b24c45c748a71ce3748295611f32d07055a1a414738b32464d857ca39372621f46899641cad93b18a18c4d85e8bf494a786594e1d2958959ae222598e744c2b4a798f27618ca99071922f45b92b0c32cc50c4988313654c59917186578a785996e2f88e93e29e979591ba3a473a162ce23ea192329a2cc958b71aa41ce318513b56c678e320e48cdb)
(br 24
(k 7 23 0x7499e35c6291f28241c434dd1aa3245c86ba9e20e6885c8d72cc42d0508f45c5383d8a713e2dc6a97e1561ec5b8d51593a4528d130c4dc8e93b17e23aa08a71a23a450d252321a2a394f1314bc4ed8f23e2264c4ac98512647497a2e2c2444c795b1d217c6b98b28e53c9292f5dc4bcaa90d20a59841d1d1d2464598c94accb1ce1ae44c8e9292c262c8290716e4ac4d8dd38c2bc619071ce294db)
(br 12
(k 8 21 0x7191121a14e629350c346492854d112863a51310620aad8498d62cc4743d91125e53c2593b2dc33c6e91314e39c6a9051863a4ab0d51d24949b0d71c62cd070ad1314349291d20a2a65284c9c62841c4b91563142828c90526a648ad92f41c444868d129e47c928c517241d3711122e414869491a223c7196b63c4149b1172224348c9051c65b8a19052cccb0af0b332c6788c8cf22e5692f1d2374738b98dd2a659c6796b13e3a4598e72dd0b0c33065cc679071c648cdb)
(k 8 26 0x35cc322e1ae4acab11e2cc648dd2324bc30ce912b16648c7498b2dc2cd070c31564ed051ce2562cc889061564984d9132227184448684ca0a35cb98e2324cb90707144c32519156132529551432264ac5591f29c464869a24943a49291f1a2438838cf2569b89d93120e614bb9591c635d8f16b2cccb0ab1662b2474978a5232414889962b23d865a8216e378aa9863a46e85c8b31ae32c5687b0ee4d86e8e9234738618c68587197320e48cdb10b172354494cf18a344978dd19216ea790509b4742dc7b0b320c9d94122e29c5f85f9191561ec4c8d125e3a4539861ae344538dd18633c5f92624a4649588ca6e434989070cf44c2dc5f0cf1868b91f0b323c5f8839252262cc648e91f43546194e232689962be10e45ccb1363744c9c639c444528e736c91))))
(br 24
(k 7 21 0x6ba223a4978c51666186ea5621a4d86ba0e39c474a09251d225a8695f14a344aa8c92322cca78aca0a2866b99619e45ca988b9264ac6b8ab0e92323449290d17258483996156598e744c2d6658b91324948e92913e57c48cad0c633c528568b3156898658869322845c8c320e6b8dd1d239d0b0b720e32c629132224a49589b2c2374e30a6ae62cc71907246294db)
(br 72
(k 7 23 0x992f4558b918a3245b8d125e374a090523a4ec8b8a70ad1662dc6a97e16e3547492f24635c628d130c4749d8c31ae26c8891f1722ac688e924a25642cd50c3584354a6a1a17e57c8f92f16644d0732c41c8b91f27a2b4888dd38c7384c8c336c27c5c84d99e4ac648c51a22cc538dd17e10b54c8693726a2cc5289922235c898cf2323448f9961722dce920a15a29c4c9c639c264db09da160e29b87b2464bc8f8d50cb38c6d8e930c13)
(k 8 27 0x931d23749ba264c48f8a720e3145c8b31aa32441cbf16e39c6188e913222354e314353c978618ab22229c899071369d8a68d525e50c749072324dc598e74ac57ca993b25e1dca68a70a6a5a9594f23e55438d6713128421c9595625638d41088aa64bc9292b4dc54c959311c6c788c9531c6554628ab282444408991866489290d56c2dc7191325e838899666581f4379672a61728b886932658899662f4618264bd0726b8e91ba39d0b06f1862648392336c2dc45c6e9132ac688a71662265f9051ce1ae56c8b8ab30c0d6598d520c2ac9d90724c5048b88f1322b4889c615e464468a51362b45b8b0a9a38c628bf12d2e44355513b57c1c4a114d2ac5354109918a3445091f2322e53708ca2e1f48290d63c464958e31866486889916e5987191341ccb0569363244944c90523254ca09961bc8b8529260fa2dcb30cf27c32ca9abe1326192f1d237473a162e660c8392336c13)))))))))))
(br 189
(br 81
(br 72
(br 109
(k 2 3 0xde88923)
(k 8 27 0x5686497e2ac5987d13235c464cf14e474688e90d11ae82827d0b1a14448e9051d2618e715904ca2618a868d744446907252474234cf26a39c2468b96e28639d5b15619e4349aa560b326ce910d1a230d05056d4f26e29c838b344ca192f1ae34473a3213e41c444cf11e4bc6ea161888c8c51722fc44d2910b2b4494d50d254c4c50d0c33446e91f0c335c31485a5e19e35d4310b41c42cb316e25674885a0a39c4749d8c522639c6ba4621865897a864ac838750c318c32c5f046a26af88ca4a2224749a8dd19e4953b0c313e56c3592b196628468ab26a9185f8d71964ac710618bd2fc6593619630d0b0b917e414a10c917a598e71172563a4858ab2dc670bf21a33c14a33d13256659230b13a42fd050c32ac50c8992335c598628bd21a2e47d11150430cd10b914f32c8f8e920e3445e8b31192fc388c549435c6588f0de414859231aa2f85c8b318a508e70c51662e4618ab2165b8b6136234e3))
(br 60
(k 8 24 0xbf14d33c978d504da226588e9865045b8ab0cb29a434889292be8b9351ce19239cb313119e30ce9095a4630d05097a7648c958e919639c71089986494838c51662f473a3211332c678dd1ce858658c320a33c8e8d70e223c45cab2523745988891323a414838d518c738688c32dc4ace90a13144a42dd3143430cb38e725e284928cb2a68c832cc314a2e46e8e742dbd11717e32ce3119246434719b61ba294838e92da34432d371411f44450d1b60b1435311ce16e5989287d1b639c8f0ad2ac2cc4ecc3192564558e716e474528db1d2348858c32264c4948bf232474598e72e43a49d88693132c3d91f15633c7390e23a4ac5592320e494d711738d9f)
(br 30
(k 8 25 0xbf1a21366786ba464945b892ab2246599410d729c2dce9095a468285f8d71968c85b8cb2ac2946e883972858e70898bf44494886a865047491912362c33d0b20a19e8e8af91321a33c6f13b1ae4f98622632c2c4b31921bc5e85998a2fc355250e92dc4ad410a545c2cc658bd1232dcb90a51ba2b4928b942c7389b8bd14a4d47392f2461ec50d291725641dcab10d204a0844a32226858d51d2414c36f4434584b9262254508a711e3145f92516639c568fa14a35ce312f11926ea78cf1c66d86196d2921aa528e92b247447474902196a0829cbf2f4434db08d136314a091d4c42b4a10c319644c8c8a523a2f4b9056a263a4b107d1725986d8cf186558e711f20e17e618e91b62acb7123226464868a124a6b86b92538d9f)
(k 8 25 0x1862e455881252464478d51d2374276618b34342525f8dd19e3a459a2620a2cc6ba0e39c414a191316660c44cc32b641c9799611332c4f85299e3745b8e742c2fc6589b25e41433d230d72ac2353b17a1966287111d1365b8868afa264d45b98f2fe27c7491920a618e70cb2565988e91319e464978ad1ba39d0b10c226b69432624ac6587d14a3a49291d0c91868c86197a2e40de618cb26c48c5592f23e5b8e711d17a2646492f13e39c358cb2cc4ec659133142be6592b24624a8990742c6709b23a21c6b9c6186294db0c322647488865ab217e988ad0c3294434c91421d2588b70ad14a37462a161aa918869560d144c8693116e414528ab15a42c8e8d216e21a6191f26223c4f92b23a4dc5f0c51234744d8e921c2fc858c327644c8c84095616e9897216e32cb31ce24644c8c90d24a6b88b9c617a30c528a736d9f))))
(br 51
(k 8 24 0x2d638c6d87d1964bc6e91f11d29c4a473a263a454c9b8b928e4bcad93146433c9d92b1ba56c444d72624bd0d1110a532c679412462645642655b24697885a9a27c718d51d2618859131063244f8e92324c47189794e36d070c526e50c4d88f1962dc6a8e92562764c50d1b641c7386aa4620e7191f10d44c5c919494252898a1a6e47c47881172414739a212b2dc6186f24a3a4628b914e57c2f88f13e4bc4c51f11f38c73a2e0711722644791d44c8f8dd29a4ac464cf1ce33a5b8679532ac2ad2f0cb56c4bcd50cb41d4f)
(br 21
(br 12
(br 69
(k 7 24 0x83861913444678e90cb434ad8ab25e4148e86598a2563a49291f20e45c978ab46448cb70b742c44c12d0b15638cd71251ba41c5b8d71569d86a8c50812f4558e30ab3a442c6a8bd2b42aca70bf1c6508ca15a252899051055647193b1ba9a8978619963a4838c517e23c8585696e47cb313721a44cad92325623c6a94923a504948dd0d53a430cab26432c19447a264ac6b89599e1865b8dd11341cad8ab53c738a1883a7648cdb)
(k 8 27 0x8d33c559231a22dc4bce91ba2e4628899ae25648ca9a161569d844d531ac3187b0e90ad35c930d750c2aca70b72fc4ec5588993732c5b90b0cb4bc32cd70b72e4434d50d727c44ce930c0c66489296e30c949c639c4dc5e911192434738930ee16e478ab10738cb311920e48cdb12311330c74905232136a186b90656c35d2b0ab2cc358e70c336c30c468a538c2bca19351422b438ca50fa35c4d8ab17256c6d99607b30c658db1ce62883855a4638c6d96e222196928c322e2c43d96b28239c32cb70b141d0b10c2f46a85899e5045c9050cb16e8b859a3a35c4bc8b94e1624c8598cb24c3d8ab1ce16e16e4d9c61192b4628b716639c588ab53c4c4db0b322e18c6d8e31ae11c8c8710a626ca08bf4d4464929372261ec8396b1ce858528b111126c559231723545b8e309936c504c1a161ae5e8978f621a44c9a97e1ae4f8e930c6d))
(br 87
(k 7 23 0x12944ca18899d23745c8bd0872cc5f89f10d2323a4b59860c344c3449b1ec30c6a8cf24c19e659ae2762cc3589311e2e46b8c639c50c9d9b625235483a461b648c6195619630ce30cb1073a46d8e31a230cb715324624c5991922e39c4bccf186858928c317a29c5b9410b2196508950fa344568b921a39cc5)
(br 222
(k 8 25 0x2b44c5111d219e658919564643552528223244c5fa2e1963a4928d12dc7386a8cb16e7184d8e7162294678ab16ea78ac8b71114945c9170fa222a08e742c26c989b62524dc5995f0cb45c5c91d1ce414918b71aa20a718979b62825350b0bd1626785b8ab2164f8e930c36c36ccb1aa2ac5e8c50d52c45acb716b4bc42d4111d5345ace90e321a39c89a4a14a39c5f91345c42c558b311748c7397214a2ac858b32624945b8db12538c44d1728247474a222222c46b8b91ce414d113710d4bc4dd131b615691853a522e426cb711738c4a43897e20a434d516142c3549a93e22232ccf1d2618da1962fc15c92931136618b923a47c978ad256226839230a5186408928f639c32c61859a465b8678b323c50c9192b354276989252ac2ee6b90d1724748c91718f4ac445131ba19683a1621a41c919b62225648f9052fe41c8e8d738c354948813a479)
(br 60
(k 7 18 0x749611132c48c85110d4c4b88811562466d9411c60d55ac9794142c32c978e91ce38d1710b27644c6b8e71b64dc988e321a4652511311314a6586a97e3245b45297a45d1109b172204739a222236c3d88b8e23a4898a0a162c432cbf16e2e4494d512338cc3)
(br 54
(k 7 22 0xa526229e659052525c45e8991022c4558e31b620e44d232820d51025056b42c534978e945c354739134944ac8592311d35c5f9191ce5c82ac209ae53c4651d26236c5b9410d72947186b9250d23a4ac94129e299174444a4868d717239cd113711a1c49187b1062e46a8e909f2dc474a70e945c4d87497f44c718658b72fcc3)
(k 8 25 0x2ccd71a45393113648c6a868ab214e9d8b710b1aa6584d8b34a414c5386f2e43a47d0ab1722dd050ab15a2dc9594a19635c5c92f20e1f45996b1368e8e705f27635ce30a536c276a693116642c67874a265dc6d89b2462fc719862ce5cc30d5f28e4bca186186ba56b59530898d730d3b16b216918418b322642d5b1131ae47c8387711e3d86b88599655844cc31ae39ca711326e47c838a70c31cea194126c4448391f24a718958b5a2654c4993b156a78529b62d86b84999e32c55840a461a2388d50b31965f8598fa1132fcc91131965c86598a10732c444e92dc7389d9b61aa32c5b9c61562cc44ccb1ce33d0b14313522e9d92322638c2c4bf12f2dc2acb315f2e433d0b0e736c2dc6a8e927c50c859131b6aa9861e88b))))))
(br 87
(br 54
(k 8 26 0x1110cf32c5b9351aa5248e941256464599291ce4bc3544088f3a41ce898d6196354599131ce92889a4610630d050b726a7189b9b60c630c7191d1ba464499562c24bc8b8b715a2e4918d529a41c1ed2512b20e2cc4c97a2c4a0a161a213544d111ba39c444e928225644c94a2e2563a51f08b19226d1920a1968384589b1962e4b30c31966286593b16635830d132764ac4d8e71ae1ac630c324c30c628b348c4ac919562262dc65893059524508b313530c35cb12828588693736c4ec5f8c338c131131a22644ecc316e42c6b8b91ce1ce26c6196622639c858d61024346a94928247c9591d0c35ac9795b1533a44ec98ac22629285291153430d0520e2cc50cb932c434db0db12530c4995624a30ce307c45c4352b16617a30c2c50d11e3745ca2624a5f8d71ce29a97889a463064dc8988baa64bc9189342c30c919561aa4445ba7627635c8ea0a28648cdb0b71962fc9d90b41c30c948a538c5b)
(k 8 27 0xb935c838dd14e2fc4d8c50c92cc68820d832e2294b98cf33a4bc4c94313144c4a9190de29c688b31ae2accb137162264868d50e22dc559531664154f1ce22248cdb0b738c4dc9d9352be5dcbf9472a656c918db1234bc5590b29a4945b8d51d238cc30cb29e474298ab1d24ec498bf1ba2e4678889ae29c738659b6344344388199323545b8e91566184accb2263742b8b920e35c4ecab1531865b85b94a36c6f0cb24626c83943126264750cb1b62469285ba0a3748389b1d23e88c8db17226c628c32b632cb3125136718b611e4146d8ab10218c0b498a2241c7484795a1ce5c84647d162868d09190a241c40911194718618e93546e86e8e92f415a89894a1a222989411ae23ca69071b62ac4a4e91c6468838e919638c598b91a239c9b0b91963448c8711c62b4738d54942cc618811562f44f8ad1ae39cc50959063a4a99051a250c3a4c31ba256718db2dc61))
(br 72
(k 7 22 0x2222fc30cb726e26e5691d2163744446199e1322dc688dd53420a5b8e229e4ec91a5e21644c8f0c32166a8958d741c73888888956204b08d526a4f4a490708f4746891f2520ca42d1912922641c85889afe4bd0d0d756c58486a5618a42c8f96120e50c899192e4cb1112466d8619372be474a491f252414839c62264a48391727a444e9)
(br 207
(br 54
(k 8 23 0x45ce31d2414889372da4348c8db1312324346d8c329e5b48f8b950c54ca198a56c2466b8a5172838869192624a4738e944c3a4558c91ce2b46aa5621a4949b8e722625e4951925285865847a164ac538589ae1664f8a50d61ec32d3b10b16e55895a9e4a45f88b8859ae32c94a2625242c558b71ba45c748a533c7389d9b62d6494e318b2b636c9197f2a650c719371ae474898d51133a4c307c5248c92b21a44ca192926236c45d2310521a2b45b9322265dc978cf2464a48ea2223a21a6191f3546e88591720a474948c553426e2e4b31b6355070b11422b4929c62824f4a99313a4311291ae4ecac8e923a3749288397217342d610d71d29885c98a25232c50d111aa4c495a1a12b434ab11d16627c868ab1724c5191ce252494bf13b1ae4750511135a23ce30c336c5b)
(br 48
(k 6 17 0x45c4ad4324630c4948e9d224630cc512b46450c95a1a56c1729490d0a54c49e95b29248c8e9071ce11e7492544c4bca986b8f62f4a6941256374738b720e25659a1616e3549291138c4344ed072462f4db)
(br 24
(k 8 23 0x598ab1412dc8f9430f63444d92b14e22248cbf22e53c9d86888b8d12e44687d13644c6499612944c5889916e2465598f11342c6488733c7385b92538c26cdb10d1721c4a993722636cb592329a49457c9796e25ebf88997e38c2dc9f1aa3a4c31192622944084ca2224a2949b2561362cc898a52842acb11111662ac92a1614e7186b86914e3545288a1422647d0d717239c9b9a22564148ba821663a4718b947435c678c51662dc558e753c314db1431c64dc388cf2521965c8d51d2618f22261ae6593114a1aa5c8584b753c4f8a708e9723249b96619644cbf0d5132918748b32465585fa2e39c50c435111aa5345b92507b464ac9411d2618928c338c38c869b63f85f86b9962dc528b913e48c32ca9a161ae32cab1231721f4b311329c1265fa7639c4344dd1129a2dc929592325046a8899d2618529b622e4945688f38c5b)
(k 7 17 0x5285c96e314cb1112fc33cb123a27c2e48e8992cc2fca71b639c2fc5b89538c32c899231a2494719ae24636c4793b1363a445ca716638cab0d0a224144c8db15624a5b8e322e354749861d22626591317e16b45ce316b2cc4ed410d549468842c8299629cb914122234448d251c66b86a8b926e474a995b1662ac8388753c738718c536c132889051b638c2e47196e27c6a8e930c43))))
(br 60
(br 33
(k 7 22 0x598cb13b30cac8d510e2945c8ab159256474869131723748388f42c44c6b9072524f4a786528229c6e8e923e2fc98abe39c494839c62326d86d85598639c718c917a2fc8d0ad24a51c958ab1aa41c41d2323e39c6d8e326c32c8c90d1b639cc505f93148c7190d28620e9d8db14353cb7)
(br 15
(k 7 27 0x5396129218c3d8830fa14e4d8510e2204948e923219698850b2a222b88b110b2ac6d9231111b63a5411c61412e4738bf25e14c6b8a71c64c43ea4a1c623e6591929e23c4c89f14e33c898e70b92fd170869362e49a89910239cd105f99625e4c85f24a2dc5c9172fe2227189f1aa3a4c3)
(k 8 24 0x21614a2e4cb23a26c5588ea562c23e8889d22228c888a464c44454113b36c504e310b22635c4a85e88a29c9887d1c69286594f1c64948c91313e29c678e717e8b8898b926a39cd111119e2c4af87116627c5f4e924a2dc36c9b91913648c5f0cb2fc414b91aa38cc3088a864ac6289b20e374444b311756c23e8b90548c4ad0d10d1664c46e95b246474838e71d222292a2618644caa95316624aa0a161aa2a63892538c2944d9b60712e46187514a354599351a232441cbd2462ac3a46b8d121a2546e8c62fc738e30cb186354478e31d2468679b61964ac8e8b918648c828e323e41c738db26c36c618c923a39cc505990b33a26ca99432625c97125e374528e31b630cb701c61)))
(br 24
(k 8 22 0xd516e142959532b215a888b098a26c32c6f0a73a453d3112b2ac50c95a3220aa08db1052265e5230b3252434418afaf239c678d51722825591942c47ce30659aa5049d8d717a464978a70fa36c718e74942aca992f2b657c919352263a45f8c523242c294cf1ce8b82c49ba263148f89f16e23c828b91ae4bc739a226e4ecb99432fe2fe57d131b638cad8a1aa627c5b8dfa4663c294d51ad1a22e45e8d51ce928e910d28636c8c91d22248c748d54bcc3)
(k 8 25 0x19633c868b92161a22e51319216e628ab0ab48c4f88297e28245ce308999653826d13172598e70a536c48c5f8db2be354658e921617e898588a50fa2fc4d99e618a193b2463a4898b317e2523a4d11115048285ba4a2164345f97218a2fca71b639c2dc5f8d538c4bc36d3722e4747190b11144c4bce930c1f11922653ca195b2a641c9592311d5245c8929422324149a8a5584524710c34c4719ae11730c5f8b31294642c48f25627c464ad17a186409231b6186528d510738c264649560ad1c4b91611aa3a456abe1ae12a618c913e18c5c88f16631e958bd1255046e9071ce858a494126236c91888a52256a69071133a430cd50bf38c8d0ab232474828712c25346188999641c4ace92824948f8e71c620e6d9361ae42c6191921a4c44c4db17239cc511d125444858b31312228388ea0a36c474e31311d238cc30cb25650d4f2dc61)))))))))
(br 216
(br 237
(k 1 0 0x0)
(br 195
(br 57
(br 24
(k 7 18 0x12320e4bc6a8ab0d549456ce916b2cc50cc31ce2d6828b58c54345ace30bf13657c5b90716744c2b55322e4d46e92f4ec2768b8e915543459d3710d4bc4eda120a53445ce32b647c838b332c4748b94f24a38c599052464342cd1f1a239d2b0cf25e50c599052c22a6889411ce30c8691915945c95a1612330cdb)
(br 48
(br 45
(k 7 21 0x10b1d235c4790712f2dc4191711323a42c8b94d29e4bc8397723e6588997e17e30d3b08e99642c928e90c629c688d729e23c8691323e2fd2b0cb24a68c5591310b2b4748630e24d8e711324639cb3129143294479c620e48cdb)
(br 15
(k 7 21 0x12522223d131d239c26ce30bf19e2dc628ab13239c7b0ab30c30c88a1a1a238d050bf0b738c618ab25e8b89591321a57c6795b3462768392f23e1c64ec9791f29a57d170e921a0b4a195f136468c51666584dd5924650cc29350fa5ac5f5412524646197728e54c8b8a0a564bc6ea161c639cdb)
(k 8 26 0x11a568a524644c6e8bf08b14a4d92b1c639c6d89f1311352b4d508915a4c84491932432435d0b1b6508648c31625386188f1d238c958db18c30c8c89b2cc4747192924a39c988e91aa2b471065a1650c8c8e711e5c8888d51d236cbd0cba161aa839491c637468871a0a2766d8bf87197e8b96e23235c4789929e3748f93121a2628985e95a41c5f8db1ce6285981eca72763a45998639c678db0dd2ac2ac8d0718fe5286d8dd1ae2ccbd0bd26c354a10bf19636c5995a13630c748e71c6588718c31d22646d8c6186464b91590ab1866590713e2cc9791d1ba2e473a161174ac2cd071c65dc6d85990748c378cf09b42ca7861a5e2166e96e1ae44c6e90d20e2fc6d8e731413)))
(br 72
(k 8 24 0x2b4cb08d2ac5f8b31ce2dc39c8293663c4bc738ee15632c4b0e930c45c9190725e3d84d88ba26318e308ea2645c918e726a4a4718631869d8718771ae2cc3593e18639cc51191ba2cc838e320a48c868d123e39d2b12321a3a4898d7166ad89294126a54caa91322e4646190d25e37495a1614e21a6b92b19241c5989d87b2dc44d190c33145f8e71112864ec3b9672562628694d12b41c164c51666584648399630c6b8b356c47caf9c619635c3b8cf2ce2cc7190523e39c9b0ad1614949b8b90a64bc618dd0fa4348c88ca2e4ad0b04c35c8385fa2e37450d0d14332c4749b26a22e445191412624652b16d286748e7095a46828af9070c333c978dd1ce4ad0b09b11e4a4e316c30cdb)
(br 60
(k 7 16 0x5f88999e192918b31c639c2cc5c99611a5584698636c18c678e31ce30c6da76256464af9131724f517111282494618e742c4ac718bf1863a4978dd0a532c5e8889663446d96e16e4646192515a3446d8e73142c444ccb17a38c32c445431c65f8b91432226180e5111421c5191ce19e6d88c89b2cc2564d8c32463a46e8e31b65b86d8c91ce2f4c509926a2cc949111475e48b94125e30c958e742c13)
(k 8 29 0x1114ec5842dd6d45c6b95f1ba38c32c7193150c32c718e22bead85598a1d238d231362868c8889660ad444314679964a4478e91ce8986b94f2b24ed050979962cc898b929e838a091123a44c8b92925e3748c8e718685841d3b36c4dc2e433cb714a4bccb26a19e748658b91ae92886a3e56c4d8dd20e2562dcb314357c434c508898691895a3215a434888dd16230cab06599e41c948d724a20c538b117a31408a929562e44d85897e2cc73a2625232c4588f136194e311124a4345653b22e5046e92b23a16e8c92f1ce26e61a1620e35e9592336c131171d2444948dd14e48c6b8631262ac32cc516726c4f91f17e2e47385b9661ba9d8749862263146592b43413665923276828598cb41c0b488865ab24ec7491d2622943488923435c8e9131ba4a48c8830fa2324d91718639d0b1ad14a674e313b36c5b)))))
(br 48
(k 8 23 0x838e924644c8f95b0ab4ac738b310738c41cdb11349441c8f9131ce33c9b0c324a36c7398a2da36c9d9890ca4ac62a1a1b64dc6192921a4ac5ca321ae30c678dd25e2cc73a161aa41c678d715a23c7486b861a266586ba5629c3546597e36c738889231ce598a19c62d8ad9131564c4838cf1073a46e90b1ce36c918618472cc4644d97e38c4ac898a71ce4bc748dd11341cad855a16136598db0ad48c7189e16e32cb904f0e744c599a211332c8290719e1728593b14e37433c659ae20e32cbf10748c738919b60e2598e316c18685883a4639cc52bc2764accb2262569a8a3a3208e8f90b1c68b813)
(br 39
(k 1 0 0x0)
(br 54
(k 7 24 0x25611a898a717211c2dccb16638c494838b726c35d0508f1ce628a18b725e4ad0d0899869d8618e925e2646792316e3188e8d719e4c49b8b94643146a8b725e38cab10d56c35c6190d22617c678991aa3747392f42c4ecdb086a264bc9492b1133a45c89b1ba41c30cbf19e28644c619351ba4a53b0c341444c9311348c32cd710d23247467913186858e70130e224c4d8c52cc48cdb08f1ae2dcab08d38caf)
(br 87
(k 1 0 0x0)
(br 81
(br 24
(k 7 26 0x15b1aa4ec5c94d24a4c44148e813a260ec8f9962264d98f1d23745b9070c316e63c9d8ab22e41c631131dc56cb39ae1963552b1170c332c6489b1aa4ac9b8dd16e5f8858e927c7387393122229c6b96610220e5249892b2e4558e91aa9188886315332c44d1720e1dcc789f2b62529192b1072dc6a8ab16639c4dce91172564ec948e743420e91911414494678c31324ac6e90d1ce859221362866489596e7184ec9b186294db)
(k 8 22 0x12911730c678d523e434568ab1ba26e749250c329c32cb30c94ac32c8890713e2dc5997e15648c9592535c7388e8cf2222345b8b312b4142cce911343433c61a1639c2dc46956488f21d235c6287496e39c5f8859962762265f8cb11342c5ba2e17e3448f92f1ce2642f88f50c5988e899232958658772562cc738e915a3e89d882a5641c5996753c4bc6a92b1965383a90528450c859191664446b8e718a928b60871e4928b111e294a08d738c5dcc294d1c656c8392b246294db))
(k 1 0 0x0)))))))
(k 1 0 0x0)))
(br 195
(br 69
(k 1 0 0x0)
(br 81
(br 72
(k 8 29 0x658ab17223a45cbf1661565b92312535c538d11d22568288c9112164145b98639c256899071662dc6b889a3229c688e91861ae41d050d716e86867853aa64a4958dd0c69d8858c316e4651708b8cf44c8290713e2dc388b32fc7386584699e30c8f8dd136344838770c663c4f8a72562dc44cb30cf48c2fc958f616e748494cb2ac53caca0a20e44c9590d2326b8e704c7308d11331432d6715618c5b92331e39c32c5b8e921a6186193e136598a090d4ac226618e924a39c678b745c23a45c73a26444838d146448c8895941425e8c9072564346e8e742c310d71192228994125e216a185f16e5346a8b31323748386ba0a20a464d10871aa74845d311ce2cc838dd43419e2cc9590744c6592f53c20e898b31ce32ca712b23a464838b31ce3a47d07520a508a190b1ce354868ad0fa264388bd18a4652516c14e4689b38c30cdb)
(br 60
(br 109
(k 2 2 0x628c3)
(br 113
(k 3 4 0x14a474838d7)
(br 30
(k 7 27 0xcf2be44428499061a22a7865afe504478a1a3e2163789da5e37442d4d31e17e4f888a461ba5b8b31052869585087123a3e81bd111ce5682e54126e2fd070cb1665386b92b24639cd110d35430c3e9d21aa42c8688593639c8c91126235d25)
(k 8 21 0x2dc4c8d10a135c2dcb329e2ac8b86887d24a354cb0cf1ba9d8679171a22dcbf08f1bc2cc6594e39c50c858e930c216678c919616e628bd1aa262558748d747435c5e8d216e42c53ccb2e45044c9172942ac65882a7642c978d51d22dcc316b1962268b92b24a41c4f8b71665f8e707c222899191194a44d8772563a444c6b1ce1725985c99623250c8f1aa0c544cab12b2764f4949114141928989b1ce3750d159282494738c342c344194b91d22f4898ad25637430ca70b72cc44c5e8c31362ccbf1112944ac8995639c48c899250be284959ae3982a6888ab24a898e92b641c958889661d24d867a1a39c50c9791332c2cc958c341433c618dd1ce4ad0b67c31))))
(br 30
(k 7 18 0x45cb114e23a126538d132c5e9411662e432c8ea1619e918475411a245cb70cf11d1aa47c4d87d1a233ccb53c41c88855996314d71ce0ab17e8890b13e4144451729a47c5352f11148c42cd51133a45b9862264ec53d112622fc6b8e74944745392538c30cdb)
(k 8 24 0xd74447490725649433d0d12f32c2fc65a2e1ae4ad1913b28646433d6b15a29cad8e716645c5892b20e3a439cd10cf1d2508aca4a898af8cf25e374958e742c26c325132221628593120e374748c50d72b433cbd0c32265386b8cb11e55885a562229d87489b2dc30c658cf13e3549a89b2562dcbf1ce1361f473966cf8658b915627c56c4650b30c9187b17a3a45b84fa0e29e958dd13b29c42cb30d119230c6e90716e26c5997e39c2c44dcc31964ac839ae398988d51323a4648dd18a2fc8b8bd14e27c6b92314a1ae4ecac94126248c748a530c3a46e91729e30c5f96e0b7494b30b3186444659a239c54c32d1321648cc791f20e1ecd189f1ae2164d8539432461d85593b1ae41c6322e4ac19e899172fc294688c329e2fcb70d7226598e767c7f14124a45ce30cf186294db))))
(k 8 23 0x6187b1aa2647489da0e4ac6588f23e4bca78e71b61d22266592319239c6d95314320a4341ed111b64ecc316d19639c6db2e19644d8923450c739891d241c9b03291144c829611aa3746da6a18633c528c91962868688117239c6da32276718598839964a46192f1b61aa4a4a992b48c7196e11330c5b92b24646432d252922b46d8e731468cc194313e24c4952316744c264632562268b95342c4bc2769b99620a958dd23e2867488fa461964ad25111464504a696117e54cac95f45c32d0705794f32c45cbf17256c444ab0e23143188307b26c41d2b14e0c64acd716639d1317722627644d25256474978dd21a4a4738869862268c88c92b45d0b0afa2e4148389b38c4ec8892336c73)))
(br 213
(br 69
(br 92
(k 5 15 0x3c9492dd2b2522f46193b15642c19c8f10744c45d1910d2b452525)
(br 21
(k 8 27 0x2fc44d7115a62c8c8950de23c9795b13e13e9d8a114e33c44cab0c342c344a5113286658988b3156a78e7038ada294949491424c4d70bf22630c748979134446a8858e933c35c6191d21c344a51ce11a3148c91314e6586b91316639c9b1cc474898dd23e2268c8810c51ba858c593749442c8991e41c6a8e71131862dcad92b20e658688a14142869d89b226374ad93120e32c95a1a0c86192336c48ca99c62223a46e8a117e4c4629430e22b46588f1134644dc8f9195848389ea0a4942cc61876102918898b72463a4ab1131ce4ac58a1a1866a8919b618642c6e8e71132ccad8889131025588c9961968286ea7641c3a4d512336c4446592b1aa5246da1a0bf4ec6b949232314868ad2621f489a4a398a992b38c79)
(k 7 17 0x12b16635c6a8db1c625e618af99624a30cbf12b1ae32ccf13e1295aca0a3e22647c7489913e2f4588e345c44c718cb1b65386191323e2dc408e726e688618cf2be50c9d90b1ba2b430c508d10e2494839ae39c26ce31b61662fccb0dd23e2fc658c313e4645592f2dc2ac9291920e434988e71b66283219e3245b8bd1622649290727639c6a8ab1864bd4f)))
(br 81
(br 72
(k 8 26 0x21a32c41d2308d44c3750b0cf15f2fc5ba2e22e24ca70b7216378e7089a7626c858cb30c25e3988f12535cab1c613630c858e92864945989d90b5346e885a0e2263a55b12522e988464cb53c45c9791f20e27c5986a9961d8354cb1ce358659a227642c7b1172f24949891148c35cbc94f132558928e921a4152b12520a41d4108d38c3114129e25e619b622e53c8592b20e2646e88ca8635c68885a0a18674844d1122e355251ce24a5986a91125e2acbe92923ea08738c325e2fca70d513e41c958b32a69185b9c62466d8b63125849786d97a20e5b89b11950c265251d22b47d)
(br 24
(k 7 20 0x14d1d2618dd1ae2825987491134442d050811aa2e48fa4a17a2cc8f11d4bc286899112fc4a4898d748c44cab1ce12b22e6790723e57c9795b166658948cb2561c45b8b325e39d4f10b0b914a568b725635c47c6598627635ca709b0bd44cbf10b10b2dcb308b99e4145c8b7186688e712521641c8891348c35c89833276558e623a2dce312525e48cdb)
(k 8 23 0x1d94f2b63548f93519e4ac7490523229e5982dcb32222949a94317e358598c328e4d89d90b1ec30c898d748c27c678b70ee558e70b918644cbb8872522ac978b32166585b93538c4bc919b622e3444d8d51322dc558a520a282264839134742fcb91251a26b86592553c35c6594e39c3a48290b30c718628c336c256898d71662dca08a7a7613255886a2e2945c8a193b30c7386a8c325e2ac649960b32dc738c342c4ece30c51866d8563988b8a520e3746285b93226c378899a229c828e911349448c658c51664acd708299644cb90d719642c5f98639c4ece312f36c67)))
(br 21
(br 12
(k 7 19 0x1531662f4408711aa16726cb114f2ac32cb92be256628558929965b8898bf4ec738a993b38c2ac929291d238c838d548c494a091719e24a898e742c4c4db0b927633c6a8b71d21ec5294d2622268f8948d548c7188893636cc3)
(br 57
(k 8 26 0x3590510732c9295f26a4648b8c30c31ec5593b18a196868a18a9a2248c8e9071d24948f8e744c4ece309297935c5292b1ba4648b9131ce18a61a1606899e4951331e18c45d2b1ae5ac5989f0cb2dc495230f624655874a8217e9d85894142c2f445cab16e26c3d8e91bc3a4658d12762ac5293239c2cc928d51a22dc6589f26a4648f8e930c57c9b8b7256718621962cea1865a565ac3595b2be4d48c89b0c32cc5589289da223a48f8e744c34486a0a2264ac9d91124627d071412221ae929132a65ac504c322e2050b167256718da26230cdb)
(k 8 21 0x4d88ba3a2e46b88ba1623a41c85a821ae92895a9e2ce47c8b94f20e42c92a2615633c5b86ba169d8898d514a54d231ce1ae26c9a9c614a6d8ca91d1d24c48c9432da5246895914a38c7391330c444b594f1d22466d886a3e2c2899191111ae5046a8b90fa928e30cb2262fc718db1ce53844ccb0f633c738e345c2dc588e72466882cd0b2465fca98d51d247c8289b22636c719863c88594119653c5f8ab27648c264712263146d89b232185444a49311aa1f45fa4a38c1566587b1aa26c718bf1b639ca70cb2261ec5f8e71c68b832ccf20a2dc988e73444948894926238c5c89b21a36c8591330c6d)))
(br 45
(br 231
(br 109
(k 2 3 0x4bc9190d)
(br 54
(k 6 20 0x226196748348c3444b8883ab61866b8a120a46442c89a4a1ae44cab29e0c530d3b0cb29c32c5993118a958928cb1865f8e717920a5ac928d122e4445593b18647c9796e23e3549895322641d2315318648ce3)
(br 72
(k 7 23 0x33c8990b13729e47d6717e2169d8a190b54c35c61a6a39c3a4b71131863886b9531ce31833ce917ec788f8e927c32c2dcb917a2fc988a51ce95844cc32cc2ac658c320e5382682d14a688558d7252354838d148c196af8b738c33c6a8bd29230c858d708a38c8390528220a6891a1962262e4c316627c918e731421665885a0e38c749251175047d)
(k 8 29 0x156b391907742c42d170c3314b98bf0931869d885aa61ae30c710d51321ec748c614f44c528b90be4ec50cc316247c5e88f17e24c32c9b20e2266b8568a51362fc3b09b1ae2fc631cc33c6191f17ec786191729c3a48593e0ad32c628bf4ac37e8992b2cc7387492b19642c60d071115cc9796e1563a4989531aa918a993b38c32427cc50ab2e45e8ad09f2fc44ca71111866b8315112cc53c4c92528442c898e926a3745f962186294588991022e4d10619d21ec498ab27642c444d7132318618b922e2fc568d514e4ac711ce14742c689172224ec6191f25e5b86a91f15644c83a4626e4ac3555338c19))))
(k 6 14 0x2dd2b0ad1ae898c50f625e3545b8e930c44c619361ae44c9b94113e41c6ea161aa5386197e39c48cdb15338c1568990d1ae2e4828831054dc838afa162a67184796636ccb))
(br 51
(k 8 24 0xcf16e5644c94123a2e4898e705332c42c65b7e21644c4c8ab2464bd6b1132565384da7616642cc316b2824bc9d8c354c23c678992be4ec618dd1ce8b8858cb13e4ec959261962fcaf89f24642c6b92f0a72ac44c6f0dd26432c8b8b71066784da7624642c9d98639c2166b92b196498f21962ac4f93b17a2645986597e2dc5c9410e91964a48996b47426c659071724ac9d8b713e3789d8cf2be48c7493d45c7389d8a9a1a45c5c90530c31089a3215a8592b10b59c2e5310cb17c29ca111323292892a824ec2fc6192b1ce62847d1d1ba464979252b64ec5596e12632c588a71c44748591320e4dc8291a1ae4947390b26c35c5f8c318a2cc4d8e716e6883226e718679b621a45c4651315a4949d92f18641d4f)
(k 8 27 0x1961ae4950b22e22e8994f17e39c2cc50d0b30c2e4628bf28435c6f1134ec504619172763d85c8bf16639d2b10b2565e45f95f24a53c9d8a79662acb70e920e35c928ab2269189592336c4ece31252da4ac7495916e2e48e8859775042dcaca2e4c49d892a262268c889a9e2626d88b8e94d41f44c8e71ae2e4711c624a50c9d9232a63546d8e323e3a4c30a990742c9d88ca264d46d86311e38c6f1291d22ac5688f1324ac839371aa38c8291a0c861925276186598ab26218aa09171ce2fc23a958959ae4c4a190732c32d4f1072223a492a260d72ac9d8a114a2e46e89f16e3a4738c31bc494619b61554ece30c41ce9291d1ae2ac59895a9e1bc6d93706344c719361aa2fc6489a94330c598e71c653844ccb25630c5b92317239cd1))))))
(br 104
(k 5 18 0x2868891928e53c9b9172b262c4352b2aa27c5c9070b72b282886ab620a918e7)
(br 81
(br 72
(k 8 24 0xc516e42c8b88f0de29c53c628b916647ccb1252fc738e31b602d3145c85d21a3a4528cf11227cc3117077136619591ba3a44c8a712b35c73891888a4a5985b956136314cb13b18624a89a9e26a41c8891746456432cc313223c6e8e742c47435d1120a41d4104538c53c619b60f86289b94f2fc29444525132658678992ac598629ae1661926594e39c3145dd1923a47c8295921a3a4529860c547492a8216e7185399536c3109296e2fc5e8ab22e1bc2268599625645d3b0990de374cf1ce24a718379b624624a8990b18a4346d8e930c430c32224348389e9d220ea48ada322da315310cb15b44c5990753c45c5f89917c5086195b1964ac828e729c4448391f1325f49da8213730c408b92562644a98b24639c6aa4a16e7186194f36c5b11d23235c7190d1722862e8a0a4a254988a115a3a47d)
(k 8 23 0x16e32c4c8d71562943786b99e19e47c538b745c504508fa39c45ce30c536c494598e720a2344d8b720ea788990b17a1148c8812222225f8db19e27cc305fa2621c528e916635c4d8ab29e4945c89187b2dc26492917226858958a6a2e2943e8a7166658e715338c314db10522242c3e83ea2e63c4f8e918a36cc307c2fc5c8b317a1c4538b126a314648ab0b91bc26cb707d1ae494889322164386289b0fa918e712538c33cdb08299635c6e8ad0fa38c8894a18a32c8594110248ca98ab1aa3a46d9862181a46ba221f45e8d52b23a49491920a2e42dd1714a20a5ac8b91126246489a3a39c54c8b9c61432266590753c49494867a322c49e9492b25048f8899d241444d0d30c2f4528c536c31))
(br 51
(br 69
(k 8 29 0x559ae2844d8a51623246a99523e3a4264dd1ce2fc65907246196434918991569d85b97222241d130d71964ec5f92f29c4ecdb16d38c57c4752f19e27c5b92317a5346a8e92826189d97328e56c9191321a4645b9534c4444b69411c63545ca4a23e2dc6789926a464738e345c1968b94321a2ac8c91320ea788591120e354948dd1d22da718b916b14330d0d23e1ae2e5250e92d689874911192235311432268c85c8ad1d24c44f8dd1ce2c471a2e1722cc5f8e325e36ca70c32862e48e92b282374918db16d38c8f9131d22223547494149447d311432268c86591314a39c588e345c3145e8b917e4bc6d94e0c89d90d20e44c5893153c6d)
(k 8 32 0x6283799633c6d8e717e2629289b1722466b892a2622636c8f92f22e54ca712538c4bc899431d22dc8897f13e38c38cbf30c32c33d131cea783286f24a2fc658291c644c0d8b906f15a4d84aa622dad184d822932299350cb26a8b9190e31362944c8b329c3e85b8e9232618568b90744644d91321632c748722162645394221614c1f4ad1722944482992a0a64d86594e2620e8929421622824d90b1420744089513e3785993214a45c2dc991365049283a89a114630c41868589b0ee2cc47d130e92644f89796e28249461a4624a26431a5619626c4c8e91663e88591945c26ce32441f45f85f8b329c678e7065a16618319322168b89d85f9861d28b8658de2e44f8992dc26ce310b20a4449b9134d4190b719630caf92b26a26c710e32626d89d8cb14e504838b32264ac6d8e73143a4888db20e4147191323432ca192b1665349890753c73))
(br 57
(br 24
(k 7 19 0x1924445f9311ae33c738b70cb1729286b8b3276494b10a523a494738b3264b884ca460fa2ac82a82166132b9816926564c19230f654c5dca09595ac5ad650b324a3e8b9226858959c62164ac8c8dd15344c918e91ce38d1712b29e6d88591726e4748c94f0f647c918a51b628e718e92b239cc3)
(br 12
(k 7 18 0x49865a4a53c39c92a2663c4f8959661963a46a91125e1d49d8b72ac21a41ccb264b884ca4622241d4116b28250cbb92921a33c505251ba4647391342c2dce310b1c644c468e92624649aa2e24639c529b626e42c8b86ba3a2949191f1c653c6d8e92b239cc3)
(k 8 23 0x6f062a3a35c6e9232824149929e4646d91f22639c5f89b06a9962fc599131ce5382dd1126e56c4c8cf29a3549594925e53c918e74945b45b9c61965348f94f2462946e8e326239d171592323a49296d1c636ca782dccb18a2e4a78534ecc306b25642c5048b89932c2647b10d20a2648e8b114a418628b70c627c498de256558e714f24a314389ae1666d86291717e36c9295348c7189b93b1b648c8f8bf1c654c7498614a2b44787b16e14c9b0cb18644c8b8e71c6538f229e244414949964449d8488cb20e4c51324642c4f8658e921a53c678dd1ce4c85849b8c54445387d2da1d44094f1324ac918e71aa928928b738c2bc9d91323a3747493114e4d48ca2e282244529b622e1b4718d719656c8c90b2b23a44d4db1191d28e8e730c5b)))
(br 54
(k 7 26 0x5295e4dc948d5126374568d717a2c45c86597e4ec53cab1172dc7389a94326442d8f12948c4ece30a099e53c5f8e32862e462aa610b22e4995b1564f86b91123a44c7495b2821d2ac9861862ac9790712627c8f90d20a2e43e8b724639cb31311ce294db)
(k 8 24 0x868839112165aca99291d237499136414918958d525254d4114f47c8c9130db2262c46a8bf1ce56ca994e19e42c8993b24639c6aa4a24a718898e91ba48c858e71c68b844ccb1723545b8e913236cc588f9132328e84a94a564c30cb12b29c26ccf17e4d450c9927639c5b8529b6346c18928c663c4ad0b24614ea98558cb1d236d4110727c7186591321638d170ab13e4945b8db1ce48c7196623a2226b9192b65046d8e30cb44c434d51d21d2ac9860c89891329a1f4a986594e2ac53c6f14f4ec47485925264b892311125254c8f925504718a98bf22648c71a2e14f4c4529b62a6594b095b28e62ca689f25e5dcb686590b35cac8e730c31))))))))))))),
(br 135
(br 109
(k 7 20 0x2b608caf16e15a988969412e42dd530a0a7691841cb921c5642ea5c8cb13a98850a0e13aa68658e21964683798e224d50af0d532c4a88721a3d823cb90f65e8e30b92cc25a4c8af24a21ca98b317a6784d53100de83a82554869314ecb93142e51905b9661662e44489314f2bccb26e38cc3)
(br 113
(k 1 0 0x0)
(br 133
(k 8 36 0x59906618ab2c645c528618cf4648e8418ab079264c288512a2044688f1262842f8c911d33c474ac9491a245c3b86f18e204478931922864c8a11124dc4f18f58c33c9b0c725a51ca532c4755b059a3262865a822f414732c8b8932a68e8f60d12cd2311d26e234948b114a5045ea9a11732ca988d2d650c8292d2822143d92317a31d2b1594bc2a29294923a31ca994f1424ac1a2a487d2a25548289a94254c4a9412c259882912137494ad8892c254496893282a18284b310222519125534474c51252f429e535252862f4a092f12a224a989311a11a3da2212f2248f1351255246291d29a504a18c30e254d2335c17f316928b69591a25553313353c5355b099162a49531232a64b49a89350c469ae1562f52b14f19e9b8b718a294ad0c33541055049a95b2f2544a694925262c5e8d515a3152b4ec44453d1924a3445692f10e3144646796e748dd)
(br 101
(br 137
(k 6 16 0x26a24a58438874aa2948a8a3a23a5281dccf14e50ca788b18e4ac44a3219e2bcd1098a3a50867a0e2e4598c5)
(br 153
(k 8 27 0x1662845688c8469d24ac838b31294c41a4c90a111ad68b593144441c448b365c30d430ad4d4478d12bc30c2b11908ea326191f08d3a48392b27a5846a93527631ca524a1262b433c991a223c538bf25631c5087494a4d8928e9186ac88f8cf1864ac83a0a1864ac74a9e0a526cb908889aa5211c9b9831866792f18e4ac538b91422ccd709926a11e6488d1aa0c94c54d2e612a3e8d11721724986a9420f6ad898a0e2624ec8e99e19e444d71351aa5683d89326c7103d898a0e4585ca1a09c509411a225a544af94328244494a0a4d44351f0a54642748296604ea2261ac62224bc4451924a8e89d855a2251c978b92524d4262b191f08a528829aa4942951d1832ccc713115e648888c5a864ecac9472be5ad1704d88ea324f4a53a432498a560c79362fd311922644651d1662bc379632b22628392533cb70c91252ccc5)
(br 107
(k 3 4 0x29a30c67911)
(br 157
(k 8 32 0x27a83ac6a097305ba0a1bcc188b1a25cc95aa216e5f83795a2c65c88290615a4985cc4596e9688911130c2e54d10729a6146192f5640f695a921aa5051d18a06f4453511120a30d2911d0d52c2618c710628437853d352e6255291722c64d94d0b74bc444932a2314a192b4c447d3713127a4dc8298b26a4a4458c511125657943324284ab013cb741c6199e45c4746a9552e219e1ed5107b47c9593d25a2868b88e95f13a234569594c441c829723144ac9b1a215933c8e96b30631c9792b172625294342bc4a4a523a314e9)
(k 8 33 0x14f08c89e98e3146a92d0fa564928934c414a4e986264a691f1d226286861992a19370af4a4dd88b9292e453c2bcc90fa5644c50d4ac4646492b18a4dc6891f22444497a0a2224949e8c925a23cb78c725657c508b923e4dcc79471565982e5052ce4348c9171195cca8911316314af947186bb8958294b74c49b0558b94c48f97d1124dc4452f102264958d52e64345994720aad8564c35ac1ed1d0b920a8382dc618ad274192a191d4bc8690517e5ac8b9472522accf)))))
(br 137
(k 7 22 0x3a419e9a9234948392d26e23a6293d26208d3a46a9354ec41d5f0d543449467a8617e0e92f55b4644c48e8e92764f49a9430cf48c24a5f9aacd89281eccf3a58b0c718a4649a9432be538919ae2b61628e88b286264b095314a41c4796624a958e7)
(br 97
(k 7 23 0x23447c4492522c528831050bf23e45a8624c5ac990bf5343d85ba1a0a55acd50b1ad62fc950b90d148c8885319e2d8b598a11250ca71294dc24654cb096d18a22c5c90d2324dc9991d5ac449ae18b4948c95617e14e50c4693d17e414d11113541726aa1a2226785c8bf534344c3a922ac222689323149ba761114642868c90d1724dc22d1d1ce4149189298a35d8b2c628e3194d23e1fcb30cf1124ed2f)
(k 8 31 0x63a6253c9b8a52524748f88e97a23a4c48f0b729c4eca10cf21c50cd50b70a396e529a214a13667b362862b65244194324a5b98b28e66c568bd3144a431d1d5ac16d2dc52a3a17ca393722e4bc9e8988e2494a18a12e414a5b956172958c920a4342bcbf1123742be4a41428ca3a4ad3326a54c4390525e2826284751162c2fcc90d12944455920e172a186398b29e5796609b18a2348287b1325588f28641c4996b2b66b84948e9434c417a4f4469564a4d72a62228f8a509b5ac41caf0b3414474b918a24c8b8c91aa3749d8a1a56918e7)))))))
(br 153
(br 115
(k 1 0 0x0)
(br 109
(k 6 22 0x5794d15a2e4629492b62cc4d95516b15f5151f13e2aa91846a6226aa7886a6e29a9686a959186928a29254644656104d95613682861a3238d110b91c632c5991f1364dc8f)
(br 140
(br 137
(k 7 20 0x444b59611ae5591717223c5f888ab64c460826c8597a2da4945987d2741ec4d90b1965c4ad0ab2049886094a6783d8ad3440bf18e5dc4d8d70c72b4cf444388c51722f4689311a433c8d0b099e4c45c9672164dc5295f50c42c5dc9293718e304af9661bc628b911629c958d722e4188894741c2cca1)
(br 107
(k 7 31 0x5684bcb30be14c3794f19e22c4494314e2465588f1365e83c90209e1563046786f26e5e88b2340bd2143ea222bc5188f19620860a1a1168f892863a22348a085eae24e8469a22fa444348d11464183888f15a5f85598a222988b90ad0bf505070b328442d2b)
(br 142
(k 8 25 0x186324328b316e1c4cb0fa1865c861ae20e24e859a8216e859310478892740de618b32fc234c10ea2164d8598fa88857cb727c30c09b2ac5788f28a22caf91f444949050d7a5e8b9710c72341bc419312e4cb0fa528b88b8a2e5e4c4941126614859690529966089f26231ca104e97e3252304f966116618931561564d8a72e24a4479372562948290b1825e823c1f4bf08f0f25444193617e608c7444468a526e6785085799633c32d1118e6bc9791f26e7485f85acb38872be5ccbc98b0c6889510c2598e918e4a49b8a1172928858c11d2544c5)
(br 152
(k 7 24 0x1861615cccb1612fd1726e2cca795f0af33c4d92302a64395a28ca085d0e22fc4489d1263044a99614a648a99a73062ee658c99561963789f19e0b75dcb0a8a5042fd170b747ca19860b711a504cb1d42fc5994128657d670d148c1a2598cb26c31c6585b3a511046a2e3a52b06792344507)
(br 145
(k 5 19 0x22228208b2fc30cb318e26caf8b717f295111112b4508ab192a282bd4542c494c525e1865c917)
(br 149
(k 5 12 0x74a9e67d452b65cc4dd051452fc2adaf0c50af304c923e2862e50d)
(k 8 29 0x659434142fc5989519e26a4e8c910e434568869a21866588f4441f529032d2f414adb5211609e658e929413a254c3111344628bd0fa2ee479431d24dd0b09eab63445b4cb2e42da619a917247c9b95f17e2f430c4bd6b2862ac498a111e82861a5242c30c8896726a186ad8ad1d230a858c91425285acbba0a23cb38ad1d22849a92517a585af58c172658ab16660c2cd0b21a2949b02bccb5cc85885a6e26cc191141c4a4b08c92a6644ad80e54317a8294105f828d7716959c929912e631c2dd0d1d217e6598617e5689b0de15e558bba8e47d8b2be8886793741c58411d1123e4dc59888a0e32446832d1141411a889a22f4539d10d1504a50d12e4196868b0982494a08d118a3a419caf96630aad8b9a3e6bc42cc2a0e30a9b874b362e487085982584689420ce4443e8bf14c30ca996b4f5450af8b08af2fc5596714243430cb9216a28ada5e3a517)))))))
(br 130
(k 7 31 0x16e38d3b28a56c588bd1825348397313e5241ecbf0e328a9185b96626a968598cb44438d5911f50c0c671a2e23e9b92911f4ac558cf92910e63c9189f2be33c9792d22e85856c9491f4ec42d4f2568688889da5a2bea29ad26a45c8587926e16b6a52911f6545285451f55450d410389965149ba7a564719861420c132c9bad61943e85f13a234678678e218c449790f25a497a3a17e4ac6a8631123448381ca46246ac91711f4344ad292e42acdd)
(br 110
(k 5 21 0x4ec6917e4dc629312265b48b95f15a47c529591174b4749432824d49e923)
(br 100
(k 7 26 0x891434c4a08bf14216e1110ee869962fc5888926e4b4528a12828e9592a226e7185f93114238d6126a21aaa93d1315244a88e98a10b4345b93527a4c4ab1612622fca492d2aa4f4ac9412a21692cc9d9311062aca89414446293530c44523)
(br 95
(k 8 30 0x17a4e8a115a2346089f2da2bc8f9350b694f434a191f1594d4969aa0cf32c3891f162344568bd11a15f1669293b11e0f66895123e50c2749322e2be5e86795a17a4682ac63d3b57d3105593b2b253ca39aa6fc598771962b49a8d13051302b9664348f88d182126589ae8882cd112dc16e8b97225a32c6b8d10e222250d2517a47c9e93530c19ea895313e2dcb48d11ae30ccb8bd26aaa86aa5608699e2f51316621a5b8c31791c450886a2e09b1822f43e8d718645c388a123e54d5f11ab695b0b30cf44c88a6229a958daa6a8e86884a85993630450a625449a96b2862f4559552924a49e92b172a088e95123e50492a6e0d11ae2b5110d5544988ab172554a493d26e4d52314124a2e45791341c30cc5)
(k 8 36 0x18948d11061820cd733c9da1629a608b5a3a4d43d96d12320e638c517a1065b973067a164f4b093118e4bcb985f16e2bc688858c52524c4578a326a419072cc1a288ab653c4794314e4ac14d42cab32c4ac559aa2228fa4a13144450a8208390657d2338c5c82851d2468b84c51111138c9786ba0e25a858cf186216a193517a314a49291564ac8d1af0d7a568b8a527a524a192519e53c8f9d210b48c98aaa12923a196284958a7564968d12c22f525172294a18e926238c8fa6e1aa2162b4539562745894526a56c2b4a510619e59888a0e4f4688c11723142acbd2922c29491f22e51caa8e344c0b30b31a42cd311868884120e11a9787d2922a294a5a2e4508888c314e56c9596b2c62cc5c95522ea18c512d0b3444839551a9354ca94942ca69451294750d))))))))
(br 150
(br 201
(br 81
(br 115
(k 1 0 0x0)
(br 109
(k 3 7 0x48c8f91926a54c598c3)
(br 60
(k 6 21 0x6a85f99e2f4388d11922c4988b71ba09944cb30d52e422e5ca0a1a24343e9ae23ea086594e2762e46ba4a142748448c92162cc558cf16235d1d11f22e3a46290b30c4c4e3)
(br 36
(k 6 18 0x10519649448d1118a464a185ca0e23e9b82accf26e45c33ccb1722fc2fcbd1421c5131193246e8a49292323142092f2562dcac8b926241c6b8dd4344acb30710c9444409411422f4588b70a53446e8b342c35ce3)
(k 8 23 0x1aa44435c2cd1322e6788297a374264659562229885e8e20d29a867a3231421cb719219615a678dd42c33c5b94a1427483154d20e1f45f8e925e1d28884c9ae8e8b5882a763a4628cb2166186b9c611f48c23d1721a31445ccb12b464314870bd18a144508d1172264388b110e32d1310d4dc4dca193b2a64149792322e6782c5052225286592341c6e8658988d54ac91992226598568952821c4688a11620de5b9231922f4628c31663750b0d738c2510d0cf0cf45d131ba41cc585f8ee2266b88993732c4ed05065a3e44c91a861962b689a320c619e29c138a144c4191920a0eca794720e4dca18cb26c2469292923245c5b855a9e4dc6194723eb38284389963144d9230bf44c6e864a0e504828b11a235d2b107286276918c51925ac6e90d27c44cb30c919e354588bd0d2294ac8ad16e16e6884c9ba276829190ad45c9192508930d0b15b38c3d)))))
(br 87
(br 115
(k 1 0 0x0)
(br 48
(k 7 20 0x6590723a4647491f05ba0e9589590b1ec5f88596648c19633d0b25e3a4919562466d88e91914e30c498829a24bc9491f2462aca50e926242c9d92919e434478a717e4d4af92345c2fc354cb14a2c4508a720e2cc748d118a898989c615644c8c8db1664bc629720cf141264ab17a41c718ad35c434dd)
(br 36
(k 7 28 0x10b32c8695503d96b32c6191d4ec4792929e23ea688390b3441ece90c32cc26c8390516632c5f9ae129264588e915a3446499e25641c8e8c316248c42cd129432c559721492fc509292324f49a94321a21c5689914e4dc8390b18a3446b8678891426585897219e528b344c718db05897e284919432323146485598654c9b8d716638c44d0d11136c444d14c4434dd)
(br 30
(k 7 21 0x44c44ce914a4c45c9050a6374598c917e262374628d7172918898cf16e3146e8e92ac2ac5fa2e166538599a21a237493111166314749861aa0a152488a3a1429d888a824a44651f1860f67489d9071423545c8b32864a50d11310744444a621aa928859ae658ad9c625648cdb)
(k 8 22 0x216414748d522245c2dd4314f30c8385997238c6d8889291c69188684c9aa4144f8b117a4a4679231a221a618e91b69d8889294644ac8891929442c678679964d4528c520e3444d4a11062cc74a262764ac8c949246314434c332426e46881081504888d5132294588e34744748890d1a227c589972be30c919370cb44ca189316635c718db4c438cdd11126211d12b4c4cb18633d17286314838b314343432c8892514a41c6a8b722e24a61a161aa2ccb91b60cb4349591d24a2be98865a524bc498c30b7142688c50c348c748db4ec474e310719e444294509312b648cab08d2c41bcbd0bf2e4538831a23a4628659ae2cd130e337419)))))
(br 69
(br 115
(k 1 0 0x0)
(br 60
(k 6 16 0x24a23a918ab1d231436d0d11746432d2b1ba196528588cb172524628bd44c4acb309b38c32c898dd20a4648692b50c32c30ce30bd4acd70599ae5dc8e8b727623a478ad14a44c6a8c91423750b)
(br 48
(k 7 20 0x12320a2e44d8e321628e6d8b309b29c2cc5f95618636c5f8ab14e21c979294ec4ac619231c642c6f12b17a38c659ae2763a48c8d71a26788c8d723c18a5591921635c65a2614332c718bd14e44c3450b16633ca504d97e4748c8b918a2cc858db2844647190d324434dd)
(k 8 22 0x4342dc4699621a56856a1648c628bd1c61065384d9b61aa32cb91191b65087192b35c35d130bd1c644c2c4a1186598504d71b62dc529131d25584c513196504474e323227632c8e8c34442266a87120a4dd2b2fc30c30ca520e11a7491d18a2f4718db0c520a33c6888912a3286d8cb2e4538628db28438c959ae196898828cb16e4648896611135c748cf1b65584d4448cb20e33c6294d4ec54c314ab48c9b8b323235c30ce311309b32c689371669597e0c89b8b924644445c628e911232c5c98621c5588f94a2568c8b30c342c2e46189918a444918ab2168e8196389aa2c459a260b130ce30ab14253c8e90723e4ac899311c66b89217e434dd11d1c630c86852a76374c9))))
(br 63
(k 8 22 0x5b86597227c8b882986232858bd0c332430ca50cb44c32c5c8e919e30c4f8a52ac718838e3156918378b117a2e4598d726c2ac388a71121864a86aa262cc2c46891e08f63ca193720e2cc959365f84d9b621a4646b88ca22314838e30cb2b438d2f1aa19e898db2343a4dd11119626ea193124642c628e91c6196444838e335c42c598c31d21865592914a31471a3a13117e5586594221c4d4a723220c5288e96635d130991866d8749ba1e84c45f9361966b8b70d72cc2ac870b32e452923059a1a4c46a91f14a4648b8e930c29c4c895936156658a120e08a9188714a42c42cb31ae8989192f38c2545c9b621a6e89225e47c45ce920e2cc4650b14a494718858ab48c172658a54ac33c718b32762949b15b0bf33c438b32162864691f0bf4ac9185e8e945c52a2616632c718a71866b89d93132e6d8869ba308e7)
(k 8 21 0x48c8f90d20a2c433c979660bf234ab17222247cc31354742cd0713536c48c224d512308a6790520e11e958b30b336c41d471115346b82c513292a1865a6e39c7193626a30c8e8dd1d239c5ca2e17e2f4958c314236c73a32256196388b312f38c444d107148c2e4db1191c63a46d98624638c4d8c31bc2ac6191d14a374450dd324b70dd20e324868e7314132868d10ab4949195b2864ac838b72c219e9d8a51ba2528c83548899e4d49d91744c3151d28239d0b)))))
(br 183
(br 81
(br 109
(k 3 4 0x14d26226283911)
(br 36
(k 7 21 0x2fd0d26226c4c52316e47c8e892a0e222748e70e92ac628838889968c8619ae3744acb30e924a4c4888772a618c4c8a10e219e6885e94e19e438a18dd35c3a5170cf32c598e744c3545689313e294234b11132ac8294d20e2dc648bd2823146191d1ba39d0b111286494e3)
(br 60
(k 7 19 0x2fa196318b318648cb38a1a7619630c989191c44c4c51194ac31488a8217230c9888394a374b713518639c5b96218a2266591d18637473a1616e718718bf19635c6192b0a52c4408e92342b4628b916229c434dd0ee2cc7393627611a8992317e27c619051ae2e4739a222641c7490517232c718bf26235ca1)
(k 8 27 0x464bd19e2b5131d23145087713e45c534cb10e19e598b90bf30c48c9da0a16641ca519238c2223e8e318a2648b8e94742fc719ba232374618e92ac738888ab25638cd70e911f38c32d0d26e23e918c513637459848cbf10e1bc949170bd2342c46aa1a4745593518a374508e91ce8987198b28e48d0714f27648d050cb20e50c738c94643a43a51d192434599051a235c9b9414ac494588d52464444f9411552ac828c920e2dc5e8c51864746e8e742c250cb1254348883da5e26c32d07068a0a41c8ba462568c88398a37432cb301c8e92345f8bd17219e6b8ab0bd31433ccb1662846e8e744c44c6a8b113b434838b31922f4a08c514d474618dd1ce858ad93b38c3d))))
(br 99
(br 36
(k 7 23 0xa78d52622944d8b117a2244acab19239c8894d19e50c6e8b324619e3a46589a9aa17933d4318a374598e744c1f48b90538c48c738ab11a6188393136c2cc32d051124443d8a50bd464198678de53450d0724620e8e8c91ba39d0b)
(br 51
(k 7 26 0x44c8c8cf20e4344453123a3a46d8e31132cc2764d89890724633c4d8d144c8e8a718a22e748b30ad38c6d8bd06426c588b714e3545e9071d236c718509a2162264528e321c3a452a2e1e84197223e4750510b19626a5994f23e41c899ae2324341ed2514e3a45e8559ae196988e31b6166828b910b1d22c46a87d2462e4828e347432c5c8e91c68b8f226e35c4dc8d156294749171c62e4c30b737441c7191114e648658ab1665f8e7)
(br 21
(k 8 19 0x15b07d35c718c30695343a4cf1362e45284d8d741c2e52311125242c5e8c946438c8b89b11e3149b8cf2324ac6a8b31b6988629192223a4588b94744dc7492522e4f49d8cb1114c48f8bf13548c20d43166898dd02ccab35c4d8cf14f30ca18b926238c25698a461866d8868e314a2ac859291d29d8958e922e2fc5c93123e48c9d8e347423c448a526217e6a94316629e8388c99614274a26374190a526220c558b324613b344c30c32e46b8498ab1d2374508d516632d1307b16618a558cb1421f45292323a464648dd42c45c5693516e718619b61e8e7)
(br 109
(k 1 1 0xe7)
(br 60
(br 18
(k 7 17 0x23a444a092b1863a471871a2e4344d47190d4142ac9a89b2861f4688c323456c5593718a26c86b661c6156889291d243473b2e2625c4689111ce8c89d8c321a4655f1071434c46b9131aa658928d12464748b94118639d0b)
(k 8 22 0x2e45885b90b4444185316638c38d312861324d84d94e31414e988b9216388a190b30c2645e90b14a3e84a89918a2b4d110723a4446a8e317a3a54111722642c5586b9864684c8d503a2b4389192621f4719420e24ac2ccb727618c7186b8630f63245c8b31cea184c8a726c4c4928dd48c39c829111ae688738bd31445cc3056996294558c32344ec61abe23a1a48c9170fa414648a518637473a161b844c9b1d239c468e31561c682871abe26e6187488d45c494c50d543444459a3226235c5c8b732c4eca394d14a1a48e9412a64643e8d12463748b8cb18639d0b0f441c45cab186414918659663148689b07495632ca192316639d1309b1492348e8b738c2cc6b91d2321f46e84d9a2504388d522e32c618e742c13))
(k 8 25 0x47c618e921a50c889231363146e8828cb41c41c65a320e23a44d8d52621aa658c52862cc6e8e744c48c4c51117e414929c614235c5e8659562943e90518647444c559663246e8e742c4443d8891ae2944d92917a3247394d19e474619231d23146e8828cb41c1d295a321d241c5f87119626c918a118a50c6e8b31ce898988ad222494e30a520e33c4ac7b1ae1ae8e8b324638a618bd2823246e8e742c1910d256414a192318a374598598cb41c32d191431d226c838d516632c928e744c4948b90538c286b995326e30c558b324618a8e9191963246e8e742c3d))))))
(br 87
(br 36
(k 7 23 0x4eccf2564c4918929562b48e8931173a44d8c51ba41c4c4b31ae2621c44c4cb1ae29454c4796b14ac7907088a86344aa95327a624ac9512523149aa4619e438919422526e937166898e711136c11a8891f24a374e3092a7656432d1330a31444ca529a5dc838b30b330c91862a3a39d0b)
(br 231
(k 8 26 0x19220e829191662769190b09344c276858b71724c4918b3284434c51292164d85988897e30d1d0cf35c444e305d07d1c4589310d21d2618a11191443a49914a48c285051c6468869ba1ae4ec9294d17e3145c9231d2374619562164ec32d311ae20e8989497e24c4ad050bf2cca686591329444c558c523a5048b89923e34459a461561ae829191923a4cf0d12623148f8e930c414e310d3742fc888c329e3a4a093b0b14a4a6883a62294314858c34749184c9564147191a0c829cd511e2645b8c923232c4ed0b25e4a46b8929312462dc5c8c517e474ab1860cb2ad171d223a2e49d93d186445050cb2564ec32cc91062fc949134341f4bb89b0bd1bc918b117e2ac6183d8cf3a46291a0d6718869ba14a354558b314e3a4719421e88592b1863a4869070e933c6e8619662262acd710d2b21d2679072266144acd71434c4cb0cb2b6718c239c444db)
(br 115
(k 1 0 0x0)
(br 152
(k 4 13 0x11a898cb1c641c629192864ac474b31a222e618db)
(br 109
(k 1 1 0x111)
(br 48
(k 5 16 0x4149190729225220c46a262e4598c523247433ce918608d33c839194346e8598cb20e24a559ae22256ce3)
(k 8 22 0x86a764ac4454f14a4747489b1c61c6838869ba2e41328e9661062c45592b1c66b8529071ae30c42c9d8e9192474cf172216448a1ae2156918a796638c434dd07d17e37452ac227635c414e32323a4a16f4414868e923e26c8391d1ae2ac598a191d27641cb9a16374494e30b32e43146e91d48db711120e24c8588719e3a4539170b1344104cb0bd1f45c8a51ba2cd131530b344c494c329e50c1f48e8d11625858510b5342cc510c941c29a5fa762765b85f8c32161129d8414892566b8d11622765bb7a18632435cb329a1ec5f8859562dc9db6e19656c5b8bf16628661889a76d284451323a30d230ad0ad32c598951d2584a08811a2678dd1112324746194a19644cb91051ba284e306453c9d92b23a3a483856cbf44c44c658e92341ace30cb1d238ca112b0b142c659ae1c66e849488a263748b8c31d2558658b32e43d)))))))
(br 60
(br 36
(k 7 19 0x588bd08732c2dcab26a534598e31921d26e8e70e30cb4447490d2345649d8e34142cc8e88e92926a898e71569185c9b616e0e2a188d1d236cc30db21a39c5098a17e32c2b53117235c598db1ce8c8b68a52b25049d8d118a3245b8c324641c30d1d1ba39d0b)
(k 8 24 0x12b07b42c474b311d2fc2fd3b0b341c2acd50bf1f450d3122e374445231922e42cc5c907262374b70b910b35d0510729441c8288999e1566b8b916e4c4648e932c4943a51720a2945f98613150c9d8bf246374929c620e20a5c9b639c2346b85699622626ca71ce17e918719922265c84d8cb2cc444c312320a5592b0b936c44c528711ba3a48ea6a1492b2898b91a258486a4a1c61c6b68e745c2fc8b92b19636c73a3220a1869d92f2e6374918659664644ecdb11d38cb712323a2b4928e91ce628414cf1ba3548c8c515619e6587d192166528bd0a52dc8e865a2e23a619411ce85b9e1c6444a992315617e354354cb0b133c9ba261c65988397239c53c8e91126a82888986276196898b92be48c6e8e31ce8b86a8b326e27c628c91ce868898dd0c932c67856a2e4dca085b9a248c618e742c4c48890736c67))
(br 115
(k 1 0 0x0)
(br 109
(k 2 2 0x9193b)
(br 36
(k 6 26 0x1ae2ac9d8a51052e435ca10cf2cc98855a4632432cbf10b1ae2ac629171964d45291d11d47c7498608a32c568b917a4d4c79191064dc4c95b0d52ac2888f22e21c8589b14a41c6b8b344c45c6490538c434dd)
(br 21
(k 8 24 0xbf14248c9590714a23e8291d10b4644d85fa261866b88c95619e748dd10b20a3549d9292262628e898a4623a4c882a9a15642c5291d186888678dd3a5bd1431ae2cc648bf14e32c24c85a561ae5089b1111ae8988995619e748dd6dc2fc898cb16e20a5c85b9661728e8529422264d9351923a46e86e8e92ac41cc5143226284748711924c5196ac44c6b86aa4646442ca10fa9288f907246718618c51d22645692b2162cc2b4559ae23c4f85116e11344461a461926586a8e91962dc8b92333c44c9b11329442c898d741c2dc2c51119e3246b8c34c46e88891720e7183226235c42cb319645c9d84c4c34344449b1562c24d44d90b22e4a48c8b323a264528b11ae898679d23742fc558c522e4646b90b494494918b338c61)
(k 7 19 0x1d219e858c321a41c475051721ae9585c96e2265f88ea463246e88e9c622642ca105fa2632c718c526e9882fd1314a20a598c91ba33c858e310b1c633cd7055a2665c9591916e34462a6226e38c918e930c190cb17e3748c8b720a2aca68898cb4444752313730c33c5b9d22263545b8b94944d4e318432c32d1120a2ac4f8c329a42c628e91ba4bd3b)))))))))
(br 195
(br 81
(br 109
(k 3 3 0x18633c4d54f)
(br 60
(k 7 21 0x95895a1a464ce8b729a48c2dd1d0cb0b72e46ba0e17a41d131c621a568a09aa23e464e90b11ce465250bf16633c5593522e27c5b92f11342c7194723a3a4618d7246888718ad14e2cc9291917e314528b90a51f4208e726c35c8989b2323145b961172494418bf1ce688ac85ba46224718b326235ca1)
(br 36
(k 7 23 0xa1835d4347c4c5110d12dc49482a0e22241ce91251a24d8988cf1ae2dc949171364ac73a1a3144348ba3237435c888cb2cc4946a9111d23442b5311622ac5c92313231450cd714a246838234cf32c4c4a116637473a261a22c42353b1922ac628bd1662dc8e8c31ba39d0b09291d4ece3)
(k 8 25 0x50c246829314ac4ed111174943445c89514e2b45f8c926e23cb08d741c41ce91074643449b05899e286ad92b136868c51ba123414659661352f4688e90d12c44c90714a11a568b910e1326583a48d2ac354a10a11c4464d71663146e8e744c2224753b38c19e328ad13e08c3d8a51925049591917a314598c323a37473a1611a2ac344b71d229c8c86b9422b4629170b32f46a8414b72e4648dd0d526233ca18d123e4dc9290520e2cc5b8dd13e324bf1131313544c4b914a5044d8d714e6588293b2163a4c31ce14a26ca18d738c310a691f24a6590d19e50c47cc30f63444d8e918a21a41488a0e22eac82b462a0e918e712b2226b8dd0d722219e659662221ec2c4688e933c538889121d28e8a12462e4628589ae256528194cf32c33d0716637473a26256564a085299644432cab246464648bd18a18a8e8b318637473a1627645c3f94338c3d))))
(br 36
(br 69
(k 7 33 0x838e91aa4945c91f1071aa8985f9624dc448bd1924a4a68d719e22e6188b92f25216e67913256868284af08a2649b88f13e464688b91622dc294c91122f46b8c3095a2ead94d19e31889a6a2264d841ccb2568286b9132cc28450d1348c7384691d16e414ab0e721a628679b621a6e88892323a3246e9c624a1ae8889da0e276a18ad15f20e8992f1aa3750b)
(br 99
(k 7 21 0x24630c7488892341caf888a862b68c87393637430d0d11720e4148896b25e1c44ad732a621c8f93716650c6b99615619e7491916643456525136354294cb1111aaa18e744c474738bd31444c9d89315632c6b8710e7344a0905252132345110c54744952f13730d0b13b08d41c6490538c41cdb)
(k 8 26 0x1170d74ac889252321968389b1ba26e5995f111156918c513b4342fc374b119619e558d117217a6285c90e4d41f4b31ce8985b9251864746e89b38c3248c88899e344a092f2762dc8e8e71868585b8c31726d8468888b32fc5090511d2dc628c917222e276859371d26188290b1869186a89915a4bc5b8a51d2558dd1412222cc82907131324254cf1352b46b99639c41ca79b615a2944d91f1ba718fe16622e7490526e434628dd20e22e4ec8890517341c598d732c44467867a2e4a49a9191312b4748d118a2e46b86797a19652841a4619e4386a9424dc6e8b31ce8984446b996344918c523229435cb3119474a08e70b330c97a1629e6d86d858ab62fc8f8dd38caf)))
(br 99
(br 109
(k 1 0 0x0)
(br 60
(k 6 17 0x32d112524d45c8e71d22268e865a3e2867188f8e32468288e85ca462aca395357c4dcc316d1c64bc899532be8b833d131ce32c61a321363743d86b9662ac529170de4bc658c323a85844cab1d232cc5)
(k 8 24 0x1562cc41c8d1ae414b99291362629188b98625e8f86592b4342cd5f10721a30d4310d0cb4ec749251562fc6e8c621a62895a321313a421d3b1421c441cd51361366592528639d130cba0e2fcaa94729a4dc8f8a12be49432d4316e7185f5251132ac8892b17a5045286920a30c285190c5474648e71ba8584c4e91074446e8d726e4a4929732462cc4d897a3e2564bcc4a1a166af865846986a182fd3b20a374868c323e45c4d8c621a6284d85ea568c8234e9156314869190a532c59943136286928e744c4449291723a414e3107113444949052322328e8869aa2769782646525e33c5894d17a92849a2e1ae61a160c88b888a463747490d12b50c2cc4eccb1ae325071073144ad1903f0cf3a4a190717e32c6a8dd14249473a261321a29287d25250444d111051c42dc6f1aa14a6588ca3a21a8b89b9868589d92312357c30d4338c3d)))
(br 87
(br 48
(k 6 20 0x12f29a2dc9d95f20a29aa1841a2226c6e9231112cc6285cccb41c35c619261564c45f9071364d4b09230cb2846e8b918a464688b31ce8988991906f32cac8d72ee474738c342c2ccdb13b0b156ce3)
(k 8 25 0x9b8958e945c3550d17235c5f8b324617e718a890d4144c5610cb11733c598c517a89838cc35c44ac444e91c6a08748e317e588869ba39c5445b83d962444618e91ba5c448d412ac3146588122e564b8899162504738c342c414498b925244c5f8e7344262958dd21a286b088f15a4942e665a0e3a448d291174643a46591744448c6e8c324c2345f8bd1d229c5c8c51a22cc6e8e744c35c568d12462ac5e8c52324aca08c923a39d0b10719656ce306443445ce912335c738bf1ba41c5244bc82a1a474749251ae6588698a17a30c95a321ae498748659aa2fc5c8c517a2c44192309935c3e8949ba29c688b31ce898648889962cc9191920a2dc928c323a39d0b1071967187a17e1074348e91332c748c517235c9892316623e7188691924a44c918d73445394222253cdb))
(k 8 27 0x17e89a222ac2fc4792f26e264a491f20a469170e32b49592923a3a49285ca0e286868db0cb23a494748db1ce38c9b0cf17a30c8b92b1b639d1911d196294918db1864bc4bce32dc48c8e8db1ce284c50cf1474449794120a2948c8b723a39c61a1611a1565990516e374648b903d9562ccbf10b27648c629371d26188386191244c678ad0a12e4bb8b31ae4c4cb1ce1422946e91f38c53cdb0ab0a711e598b71ba3245c844cab1292cc8f97e2862868592318a4dc7489330c2b28896d1d249429d052324c4648a98e925642d1d1ae658e709b1ba30c32d1f38c2845c9b61885893114133c5e8c51722946e9190cb2dc6b8b329a47c4f8c31ce4bc26461a4623a464ac87d26e194978c317a4aca08dd42c1dc959d223a444839c610732c678bf25e38c628b71ce465250ab17e4ac8990b1ce33ca3a2e25653cdb1847f)))))
(br 207
(br 81
(br 109
(k 3 6 0x6194f1ce4d486911)
(br 115
(k 1 0 0x0)
(br 60
(k 7 17 0xb344444ccf20e2269192b18a286928889ae22e61888a1a16e30c958d726a8285b9c625644c828c532c354588bd1922dc628871862946590521a38c8d08699e4ac8e8c31ba8586e8e915a2cc9b8d71c632c5f88598a2e49b)
(br 36
(k 7 21 0x959072464dc5250518a4a43a51f0cb262868688a123241c5b8c515a8589d891a0e23e828a519618a859294742868292b35c2f48c91d13229c588a1111162988d118a19e748b911135c194cb0cb2949b84ca0e898918d725644c859663742348f905192374e3)
(k 8 31 0x2524445e94926e50d131964ac33d191422866485795611a4aca508d21c5c89d92b414ac89d8e930c34474a6a37444c355110cf41c5591715a3752311307148c959661621ec474c31422ac6592b35c29c8b8a538c56c9d859a0e374868e31565b88c91d19262886882a462cc6b8cb26e38c9b0d51622945591d1922f44ecb7123564598dd1868582fc48cbd11733c354ab44c6889f11930c4c8830bf284588c918a3a4838919112dc6e8589662222c4618a135c30c3490e21a2466ba0a20a4348b9192525c8ad8d738c2ac9893516e4ec58937172534748c51ae4bc839291c68e8958e3226474a50c41968890521a2e4434c32561968b93518a3a4948a1a3e22e4ad1912b20e4a4919492325b4928c542c20e858e92224bc2952347432c2651d29e598b691d20e4acd710d1564945b4cb1aa1f45c8a523a19e749070cf2cc264d744c434dd15b1174ec8e88d38c3d)))))
(br 51
(br 99
(k 8 30 0x5085891a3143e8bd16e4646d897956113234cf10d142475050ab0892345092f20e528528e323a4f8718719ae36c870e913233c8b93b1c617c4f8a530c2848297219638c629191665f86199237444450d0722e4a48c8e918a3748f850ccb192868558dd17e32c8f89b1664dd130559ae26e6193b24a4ac898dd42c324508ad38c6d8322da57c8392522e1f46a8cf14a4ec9a8e9262474a191909b20c42cb70bd2e4718b58ab30c6e8618e33243a4858c31a24a46792320a4348385597e38c8d0cb15641c5998a36c3d05113641c678899562222aca529a22291885966226928dd192276828598ab15a224838cb35c26ce30919ae3748f8e321c414b91b611a324418ab30c490ab1132cc4988994e34474852a0a18a2464c8bd35c35c6e91f1a2439251c626e35c7498618644cb909914a27c9b8831c62ac9b1b63c8e7)
(k 8 21 0x14e888e91323447392544c718c917219e32d170afa2e5244c8dd1a25b87191930c192988cf1ba86865865a5630c7191141426c5c88d2328385c9b61b62f4648c31ce6286885999e2dc8e8ab13e2326192b22e50473a1622637471847a562cc4448b98623e474a51134642fc718b326c44cc510d18641c89a161962ac9b8a11c644c959ae14a17e8989f1363745092301138c354b91ae9885b85b99630c2f8a710535c2ccab0a123c6489f1131865f85f8d520e2dd231ba10756ce3059a16374748cb22e678320c51ec5989198626c30c8912341c8585899e25642c9b8c915630c8994a3742cca18cb23e41c9591335c20ead9c62485b9431862248990b11335c32c828ab17e6785f96617a41485a562162ac6191d48c2e46b8b3284464c91ba2b64d4e318423e4d9b639c8b))
(br 36
(br 69
(k 7 30 0x64a1613741d3b10d53c5c93d29a2ac52865a5645c8f9291d2142928859072868c8889c623e6d82ad5b1660de8591744c2ac618468ab44d2304d95329a344cb8872a220c4792a434568b929e2468b93723e3a45c4e325636c509191113246b8c54c432c32d13186142748c51324d46b8589c616e85a3a21a6e8e7)
(br 87
(k 7 24 0x2da2a2658bf14e2ac889251662e4a78829861968b882a824a48f883a3220e748629191a22849b8bf17248c838a5166898889c62466d8928afa2e24a9189da0e53cad91f1664ac9b8e311136c68a621234442dc8588341ca692f18a30c444839d24a471a3a21a6e8e7)
(k 8 23 0x18691882a763a45588ba324ac4446ea6a14f32d6d18a26e4ad0d0bf286464508a50712b4688b918a4d4598e744c32c8897122e204e313b0d1414a092b1ba30c92867a3247473a1613632c618b936c4ec889071d247c8b89d92342c55861a321726d86a865a229882dc7d18a41c9896d1b646830d0529449441cad38c26c468919663149a9170de29c8c8d7196284558a520e3a51310d3242fc658b917a2945b8d71862269184f98a42c71a3a21a6e8e71fc48c7490526e3742e50721a14a172829960e92343a4ab23220e4d867a8647c26c8f1112cc354cb26e39d131072863a46e8b32dc39c5e98a0fa4ec8e8ab12b48c414b322220ea0850a4a24a618c91ba39d0b0c9222414e313136cc7)))
(br 216
(br 60
(k 7 21 0x44448d0712345ccb95b1564ac445351ba3142569da1a46411e8894329222e8c90d2624744450718a4dc73a260b1564568710e7344509612a65048b8a525221a888c3177464464888d5474464a491d27649473a268585c8cb222494db08d24a47c2cc9b25245c8e8b726a7188b8ab26e374e9)
(br 24
(k 6 23 0x16622e618cb26e41430d0d0c323a85865a561867182acb7234234838e318632cd704a9264dc3890b13232c2c4a7142344748659ae41c444b30bf20c6286a9728984a8e33242e4db0d116e42c6194a1d26e8e7)
(br 18
(k 8 23 0x2b49d92b1d231483898898a7650c8f9371ae56caf89b18a41ccb1370fa5048391d1864950b0a799e4ec53cab22e4ac418a121641c8f9670e21566b937166898dd1ce25e56ce313711148cdb10b27647c42d111d249430d1912f2e442d171255349484eccb1323a4cf13b2946d850d111b635c8fa6220e7188584d9b638c82a4614a4c45c8c547424c354ab13223c8586a99635c948a544c434dd1ce458ad9072622cc7189b1722566d8989172229188ba6a29e3546190547c4448b9231724dc5594a3141868690524a5b452865936858678db1724a4858c34642324145ea1638c988c335c232748c517238d1d13529e2fcad9312924f49194326e47d131ba39cc7)
(br 87
(k 8 27 0xa98c31aa47c958e90cf42c8b94d24649456498a1a21a828db0ad2225985f91e2524649294d20ab088994a0d5284559052e435446867a1a2e4888d717e8385e8b123e7188994d286494838ad4dc4448291710533c52865a0e1b62ac83a462561429d94117a2b492a161562625f8c517241c3893714a28459a2616633c9890715a6b8b693538c1f05cd074ac5b91910b50c4ed2923e444498bf24617e32d1311930c324619660e26bce90a11aa928829c62d66d88621a6e8e714d14a4c48f92f12f33c5b8e718625630d231ba25683832d0b20c32c558e71ba4d8958a117e39c0e9660dd33c61a7611723483959156374419d22226d8738d510692841d2338c5b)
(k 8 24 0xcb232494748c911f30c4650d18a1425b891a0e22632cb90ab41444d2b0a123a858e30e3196196619ae2da564838cf0fa38c629311724d8838a11922ac5c94a21a6e8e70c30e94ec5c865a264ac44d0b0b71f432c8e8e92621f4cf13117e48c628b31724d84c90715a1666592b35c354e311d18a434719921c642ca510d3747386e23a50c918dd24a2e419e2f50b35c5f8b311120e284528e91aa2ac5389924a898919c620e2fc618e34ec33c7190d1ba8b8414cb1ae42d2b1ce2d882874a76474918b313b23a858558bd23e6b8dd15b38c41c648a11563748c94a1aa2cc4790b1ae958498cb1ae8982fd131ae246618c90d721a5586b8c316e8585891326c2266594a37456ce30c31c64ac898ab2cc431ce458568e71422ac928919722cc5e9111865acdb)))))
(br 87
(br 115
(k 1 0 0x0)
(br 48
(k 6 21 0x42c688b117a30c8f92b17e4a47486a8cf1d247c9b8c517a20c5f8b344c5347493b2168b86890b23e5b8dd11348c4aca78ab186828918a121692885867a262cc8392335c444839c62d66d8354cb16e36c59929232314b9)
(k 8 27 0x19641c4652b0d544c4f88f17220a688e91ae17a5f89596617e1c88e98a226315230ce93b44c931c61d238c59a6a1074ec719232dc4648293717e4345993620a2644691919230ca092522e858869ba172132a79411ba30c7495613b4349291f2464ac19697ab22164d8b323a2868c88ba6224c29e1bc8d3a45c87490d2ac4ac295171a24dc869055b41ec5589914a32c6797f1063a432d072b634459a2620a7184c8cb0fa2cc679071c6344539ae1c66e83225e4ec8e90d10b4448984195a0f66a8a1a62186a68b712b22642d070cf11944c598bf26c44c8e8c31724a462a4614f66ce912316617a618c50a234497899216928539c61aa2648b90b26a3145b8e92ac38cdd0f441c4ac8f88cad635c9897f25e494a199648c1aa65a260c9264b310538c749422464c4db)))
(br 99
(br 109
(k 1 1 0x131)
(br 60
(k 7 16 0x24c858c324a39c08e59a322324188c9960c62cc750632ac50ce31232162ac6593b2dc23a858b71aa294718e92325085b8ad232204529371ce29c33cab17e2e49b1411d239c5e98a19616e688d522e264558c3149504628899d2102294588c34748d)
(k 8 27 0xbf1362cc5592319653c6b90510538c5c871986136ac91d1231ba38cb70bd3142ac8e9131863246ea161a21f48b94d21627c748cf1ba494918989c61c6b88c34ec738898b11ae4ec558871c645c27c6b87d4743a4c30d115a30ca523450c869112da0fa6b9170de37464889a3213638c65a621ba20a598d22222769190d22e4655f13b56426c8895621a44c6ea1610b35c8717220a1c4748d530c2848ca3a20e53c2e5231d2374478c323e38cb70d1226474618e922e3753510711342c6e98a39c2dc618e920e226568cb1121625f8e30cf1865586887d1d23253113b1865291a0c8828b3226374738568e920a434ab2462d6af8829962263a4a113b26a50ce30c319645c8f88f1c65b86b91d25644c8c8c319237473a162764448696d1863a4a784c8c917a8e8658e94c42b48394a22e7191a23a3a45e8e73143d)))
(br 63
(k 8 22 0x538e90c32cc508558499865f89d90e1865c88894a23a4ecb70931d23146e90712c44cd70a0ab2474528dd22645d0b1671132cc284d71724d86ba5623a44c8589b19e16e0fa678991864943d8e94ec6b93132c25ead93b19671830d4f36c1365f85f95621c628dd142294828748ab35416231450a2642c55a761aa5c8c91232165b82cd0b2463a45298607d44c23a3297230cb69310ee5047489494e04e4d8828c94ac6b99627635c6191d38c2e4db0c450c20e60d5942c9495324647ca08ab1ba222748a1a322e27188e919222435310e31dc1425f8b30b320c6e919172294264ab16729d1311f17e44d1710d24a4d48c91721623a898a51ae9584791120e5accb9b6308e7)
(k 7 24 0x26c95a26374ac90509193659871a6a2946485999620a5c8e7091936558af8e328e47c9795325648ca0b121366d8688cb15a3a45e8c92344dc8f98626a8e8b691345c45c918e32b62ac4ecdb2da4d4b7067a2630c598e70bd4ac6d97146436c838c921a39cc510723a0f66b9431ba48c2cd1309b32c32d530dd2949591728239d0b))))))))
(br 219
(br 69
(br 115
(k 1 0 0x0)
(br 36
(k 7 22 0x50c888c1ab2216958e920e2e48f867a2e21a21a839251d22ad3b24619e6d85f88ba464dc6291f232324958d74c4494919c62be32c558c52322649a92929e2f450d2314a41c4793716620e8591f1ae898355130a13a461861a0a4d46b8c50c542c4c4e3474434dd)
(br 51
(k 8 24 0x2222568e88b9861a2918e90ab3742e5070b91862fc6e9712463185b90e1964d8509ae31426e6b9431362945093b2563750b0ab1aa2fc858dd17289841c8bab647ce312b23a44c9b88713627c858899ae4bc648ac98621a9d889a461ae678898c313e47c9b8c514250d311ba2262cd07137156748898bf1ae2e4989191429285088d0d72b4e3064196528cf1ae2fc8985f96608d444475194c42fc678b341c2ac678c348c29c6b8b3284648dd11f20e4d4e318447cdb)
(br 21
(k 8 22 0xcb1662562acd711e27c8f8224c353c4d8a51732164dd070d71d2678db1c60f646455a262262ad2311325648c5b97e16233c8f8e91664dc45ce3196324508db18a2268c92b4c44645f871992314838a520a2e51d10d37450c8b857a5635c17a61a161665dc98abe16e5f86194a2325c8ab10b48c53cdb10d26244457d0b18a4946d9231922ac74a7622e494919c62561567490b16648c71a3a26a1d246883156294688889622e44dcbd18a2cc4d90b11e47c6ba2621a6e83227630c748d714f2cc2cd2b0b32e435c7d10b29e35d0711126c464a50c338c47cdb0c348c434508a1a4636c6292b232988918d70d532c85a261d242c26d1120e414648e3474434dd18432c4ecb709f30c8988590535c6484f95621a6e8619531d267894911192464678c32fc32c929c618a38c6190b19e415230cf36c1c68b8dd1d23148f92317226e928a11b6465310e920e42c898839ae2c4524e347479)
(br 48
(k 8 25 0x12527625e8891923e53c82832d3b41c5c8a50c348c53cdb10d2229888f92338c4347491921638d1712b1d247c9b9052be48c71a3a1aa35c6590b44c434dd0cf0b932c36d07286324448ab0f62325289dab21866b8bf1ba2cc45c659191aa898888c91192dca190519e36c6e8c6172294cd9131662fc6eb1220e7186e91120e9189d9051b64bc8b8e323e3755f0a11ba344748c94d436c8698a19e4ec8e9131423546ea16128658ab1862cca788591226c2cc6197e15630cd713b246162688bf33c41c658d744c50ce310d3742268e8e320a5289d8cf36c4445288f26e284b08d51c6374869194c443)
(k 8 21 0xd11074444691d26244c408c91ba09344cbf08138c42c5c8b748c35cab1071d238d411131ba344718cf16e30c558679662884084d9aa508718d1142374569621c647ca088114233c6e94a16642c4488599e1ec32d2f0b741c6e8239c61c62dc83a4615a2ac508b11c69b888919216144898dd1425288997219633c618d71c6378658e31ae30c8c8ab2fc2fc658e916635c82a562789184d95a2acdb12b16638c35d0b1112328986b8f620a9d8ac8de18aa68a691a1432e44689b2264448c8d741c36c8291917a6786191348c2228699222648c8c8e3294494888e316e32c618cf24641cbf12522e4dc8f8e321a3249591318a35c8ca622623a4628710c5204b88b920a2c51d10d37425))))))
(br 99
(br 36
(k 7 19 0x35c6a88b9d22328389b20a4dc628dd10747c30d0d10722e2629d95f23e4dc448b328635ccb0509323a448d0710d3542accb28639d130992261aa9282b4d72ac2847d186344a092915944452867a321968e8c91ce3750b13136c2348b88320a324e3)
(br 60
(br 51
(k 8 24 0x6b256066859251361562353b0ea11a2f44085d0ea2ac630ab1ce628618cb1c431430c471361c4929660f61a2858529665883d8cf13e30c5f09b25632cb70cb1262dc4f8991861ec5585591126c1744a88115a6883e8872623748c875102294390c357c39c5e98a14a44c5887d0992ac6191a1ba35c8e87d1a239c27cab22e1bc658c342c3d0871ba1866b8a517232c8f8bf1ce15641861abe1869185593617e4bcb30b3196a186589b0a724c73a2616632c8f96e1962cc618be2188c8ad10632c598c31720663185683a066629a90e218a9885986b2dc2347d10b3441ec618b317c354689362462fc8c8e74940de558e917232c6792f1869d84a13645c829c6082354838a51a229c4487d1c63a48c8b9262508db)
(br 231
(br 18
(k 6 18 0x469251364bc354cb08d156df95311148c47c599232dc48d7d14330caf88e8e73142649287d113344388cb16e30d0b11d246718ac9312264649a8e918a508989b622e44c5586f1964bc71855ae230d3b)
(br 45
(k 6 16 0x888a1a264d4738e91134744d5052be30c718748ab14e2fc6591345c44c738cf18632d190b316e2e49591f13e29c918bf41c3a47398a1866d88388913633c6e87b19630d0b)
(k 8 24 0x4accb15644c53943186226918e91c6494474919131c62f4a08bf1d2888658b09323a4988714ec1bc588bf13e3744d82991218a38881114264288e91f430c2b4b114e2dc5c8bf1ce688929171121f46a8a51724c4539422626d83889893639c3792b246624b895f18638c265350dd1724d45e8c918c5884c8dd0de2f43e88f17230cb70cb12a2e4569a21d238d410e717a6288892516216e6891718635438a160de42c558e91864686a8cb25e494a1961282464988e32844c4db13c1d2538cb1662b49286192a1c64f8648dd26448cab0ab23242c2dc710e42643493128229c374a517e474738891aa2e49b0bd0e95047d07d172464448bf1ce232569a215639c5e98a1562944d8d11864689290720a2945c917286584a09191a229c9887d1c63a4a113136c43)))
(k 8 22 0xa50cb22442cad10220c5992510b2324a86193e246374991232ac2dc8c90b1d21c8928dd09a2e4569362861c47d09517e39c8c88115a6886e8e715a2f4c50992261f4688c32345048388596e1f4988389c644c748d52844c4db0930ad2dc42c8913e20c3885309f23c1c4950a517a1c8539362321c47d09b1864745287d15a3a46e9321361945b91915a6882651d21a464389310b71f4719422626d83e90d1ba2045684d17a6285691318a2ac748c32344f10d22250c658e90e24a473888a46276718918e341447d5f1862466d86d8e91ce628718cb2263a51706595b44c958a11b68c84995f19e4bc658c31ba858b61ce42cad93119e37450d230cb16e598a19c650442c7d0cb21638c59a5e232264c311136c2cc5b919282474628db1722fc688a741c4445e8b117239c4da4a15a6a8348c33a425)))
(br 30
(k 8 29 0xe92468b8d120a47c30d0d11150c2cc65a0e2a64ad190679d2276838cb1aa494a18e744c1567492350439c8e98a0d7344889191862f4958828ca18aa092519237473a162626d8234ad1122f4528c938c2ac6a8b723a342648d12c2504988569c63a45c8db2842b24c83d8832261d2678b316e41c690c51d41a24680a0c31a46f0d1132169190b20d25f868902276648dd0690ad264628a71a24481052521a36ca11051421d4448c920e234951412c2464719251d236c898fa06f4148c8a7166324508ab1ba5284ecafa0a284b90a1172464284e92228e8234e31ba56c4d8bf1aa33c6492316630c628db4c473856135444a18b71234bc748dd0cb47c718868b71ba48c5c8e31868b8a1a0e25644c658c91362fd19123166af85e98a36c1426b89f11e33c2ad132823246ea1639c67)
(br 12
(k 8 27 0xa891120a20a5391d0890a144d190e91f4a084da4a1966888c8ab1364bc3916622e718718b3226a188c8de39c262718ab2264d5231071c61ec5590d17e1bc1ec83889262294cb0e35046b886a8626c555230d70de38ca0a6a1626891a22e54c658d557c4bc748d530c53c3a55320e47c5995f2e639c918c312538cb70e91ce628989b626e48c9d95f0de4bc4dcc320a35c41c7b1374ac41d4119237473a161ae1668391922e2fca18dd0c34344ec8b92b20a3a46b99623a628918b3186504498c914a4ac6ea161172b49891d192284e30c336c3444c92514e284858688e933c33c50aa61d241c8309923c53c7d23e50c6ea2639c2b0d52462cc678b11265045e853a3a3a444c871922946e892a3213e1f4648934c42946e8de21633cd113d41421ce312b12f42c5e88f0be3744487d26238c839ae1962be8e8dd1c68b86597236c2f4648ab11a3a45c98639c67)
(br 51
(k 6 20 0x42c6b92323e38c4d94f2562fc5289597211aa185c94223a2945c8c52be30d3113715623c5091f17e50d131b61622945c8c32262ac9195f19e9d8dd0dd186648e7)
(br 21
(k 7 28 0x2dc5291314e4ac6a94d26e33c5e889a321072bce918a4342850b11321c59865a0a29e6d85388330c11a8892523232c418bd12530cd709913e38c4d8b30fa29c208b147433c33d2522e2944f9231b65045386b9863a4ab06da0a5c8868712c25346a8991566488b8569c60f6558cb2fc6e8e7)
(k 8 19 0x1110a541c8b91911756c4149b23e37426295a1a2e623a41d2b26e1f45c90516650c6b99620e628238b32321d25589b17e32c6a8a128637473a262224948b90523a7188393136c41c5b4d711744ca088299e1a444ca52561568c8c923a37473a160d64ac3549b0e92ac26cad0ab1ec718888b31c635c6e919172324710e91aa6187491121a44c4983da5626c3a461956468828d526241c8c996246af8658ab0c64bc9295f12f38cb88c32869d86bcb98ab1ba47c59a5638c9795f1ce20e38c55a465b84c874a3a39cc51111ce6d88989193635c66c8f16627c978cf1862464ec8987b256474a09563246e8e742dcf)))))))
(br 87
(br 115
(k 1 0 0x0)
(br 36
(k 7 21 0x4344eccb19e222558b329e276618a50b32e4435171055044ec9e9234a445d1f0cf46441ce913b36c20e919c617e464528c519624a6788320e3a4868b344c20e888a12462e44ece32564dc6da622161aa8394d222142749370a12642fcc30cb294948e3474434dd)
(br 216
(k 8 26 0x838d1252584a48c523e24c959230cb44c5994110b30c529190cf3a448cb91b6246718838cb16630c7197e17a41453ccf24a6a4c29070fa38c5c9ae11a2868c8a11c64dc6d8bf4c42c45089917a294948d50ab2e4828e3474434dd0d724a3a46891f2321ae958b4a0a2e642d0709da1a6194d166216434929111d2ac88c94a1665c8db11f38c4149d8e31869189597e0991566783e8bd22441d230992945c8b344c222a988ca1a5845c9231c64dc6d8d74c4324628e91aa2045c8b113238d1d0e937425)
(br 21
(k 8 28 0x64883a564dc948b10f62f4628839d23444ad051261aa4149b19e2fc6e8b30c338c4dcab0e320e374958ab48c32c838599865046893542c2dcb90451a22624691d14a4dc47867932284858931ba1f4538b344c19e4c8cb20e1c4719411721366887d14e6b85f8932863445b91f1364ac74844c9890b4ac9291125e2cc5385998650c7499620a42c558cb1a24c4839ae3742c4688ad1d22f4648dd11a45c4099e2222c44092511e284e306443464864a0e08f3251917e48c48c5296e216414cf0bd35c26d130d71862fc434cb2344c4839c613238c7492512529ca110d3743543249922e2dc528dd28230c749561e888846a626d89888926e3245587b14a47c2dc82a5650c918b313b1d2314c312b2fc2acd70cf24641c9d92b16e30d0b08b97e4a48c8a52160d52accf0cb19e3145290723459a262626d8dd0c31aa23c838cb38c61)
(br 48
(k 7 22 0xcf29e2466b8be8d744c6e85f26262c5988297e2b6b38b3a8621656da91232322e5250b32843a4b715320e30d3b0619d24ec85a2e15642ca09191d29585392b13b2946187b07d2244647110726c9895f166156898bf0b72a6142958e92322048d18a262a199620a444839c62224c4db)
(k 8 25 0x83845c8d20e4148f92f32caf861a864dc3a4cf1661869188695918a2b4588d142c246839c61964651306a8c948c618e32fc41c4d8e31966b8869ba1964948b89b17e48c598d1226314858d72323a4a114f24a2fc228659863145c9411ba3a4ab1251732ac32d131362fc5994311f30c4452318a222256a885b95a3150b2821865886a97222242c658cf35c262cd8d5156748919371724445f8a741c30c5f9a219642c8b911186435051ba20e374e309d8d51594946490d262414cb16226c918d71663a4719420c88993123a49444cab13648c598c31131ae3150b0d72c445c559d2504196558b71862fc4c5231173a464a2207d2344c9412222e45f8a741c2fcd110b23a48c5391723e1a2619114146e86595b38c41c32d1711d42c898d71663a4718a72843d11108d4c4db))))))
(br 63
(br 115
(k 1 0 0x0)
(br 36
(k 6 20 0x4353b1b648c8f9310c3444559170c342c4ed291112947486da321234446590735c29c41cad38c30c988e332435c8891720e2fc528839c64a462a3a12548c4eccf14242c688d708c99e2ac8311a20e5291744c434dd)
(br 48
(k 8 25 0x858d710b2cc35d0d1aa24c958c91563147488c86ba16838dd1231865f833cbf14a374418ab0bf29c9e94f2762e51313b07d44c5c8c8859a928e8acae21866b888a6265850505222718bb92f0cb42c9193110d30c2f96716e49444d1f17251c32c98a8623a7187194353c59c5b8ab1863145e94124a3a43189f1c69d82e4b717e32452a561ba38c658c517e2e49b1111c641c658cf1866b8621c64ec7491321633d1710720a276a69612322a6979430dd4c441d230d75042ac2ad1322e2fc41d2325e888989371ba2ace90ab0ab48c8c87d1422dc5ca4a2924c46e95b13632ce30ac32c898c50a52dc5c91717e30c9794310b48c6b8588d52b442c4ed131ae50c6192f24688894937156748a68bd1724649891110b355251ba1424ec4d8cb38db111f10753cdb)
(br 24
(k 8 24 0xab25e41ccf1132fc33cb30bf29c208539aa3245b88e9722263a5170d717e2e4d111d29444d4f0ab1d29d86b923276314748a530c2262cc9b0a530d3113b0b7284468bf256186648898c314e558d732c5ac6bc97ab64ece30b319e32c2cd1d17e2dc9d82f4b31aa5c8c909b17255917097a1a1969b9231d247c2fd1730c29ca50cf17e3145c84c9aa2f45385f95645d131ba27635c6193723e474e36c433c5f8d72163145e8679ba17e2ccab17219e8288b8dd1f4224988bd13e3145ca763242e4b714a18a41c979110a13a45fa3a226444928ab48c2cc3a52f24647c8b8a530c3246e8bf20a284e30ac2e4db)
(k 7 20 0x1662e44ecb71ba27c928bf0b348c4943149914e3a46e9561d2a085b8cf3443a467a2e156374474b742c16e5994a19641c929ae1962fc918ab29a2946e9262864dc9791f2463144991922e3a4c313b1ae2626191d38c53cdb10b166414648dd17e22e3745c8a72ac44d3b1112165286b9130b742c7d12f06342c598e922e47cc311d10e1aa4d8889860469887717216e958d72523a4cb13b1ae2626191d38c2646192536c2b)))))
(k 7 19 0x1134c47192f1ba47c47c71a0a4ac6d84d8d51c65689a9d20e350c6da4a1922fd07065a764ac6d8c91ce4a50d11d21a3a4738e31728b86b8748cb33c618a11b639d190b91b61b6919170e930c1b698a3e246888618dd172528919562628c8838559d24651d0ab1d25e96e1ba41c6490d1ce628408cf2e23445286ba224ec5b91d22e5044dcc31ba39d0b)))))
(br 69
(br 115
(k 1 0 0x0)
(br 36
(k 6 14 0x1431d23749290d2762ac6d89d8ab2b23a44d8c923a374b708892350ce308f0d5434928b325226d130db21a6282f452a2635c5c8c31b68c89b90728648c8e92b2263750b)
(br 51
(k 7 19 0x32c32d1313e47c5992f05c9965b8598cf2268586b9862269d8dd1372ee7489191920a42c648b7276196618899d23746110b314156618c5232284308b926e41c6aa4a1ae2ac5b8c311350c6ea1a2867188585f1122cc6e8e326c2acdb)
(br 21
(k 8 26 0x35c9893b25223e9195912344441ca50a545c31448d4344c44c988db46435c9d8d52b23a5350ab1424ec9591342c38cc91712621c4a08b117e314838b920a25664a3a21a6e8558bf2b662c4d94f2ee4ac9d91f20e2e46d86da622525652319217e8b8a50a10fa2e4988db46441c4dce927648d1d09ba867185f8d510b23c8fa261d26e8321ae30c989170ad3549493b156172928e90c319e8689d9b614f50ce30cb17e3551313b1c636c9591326c434dd1842ac898c51724d45b89b0d732c48cc314a1ae719411d21071f4a78b71728c8db0618ad2c46d8a118a2e4648a5232988838b72321746a8e947479)
(k 8 19 0xd712f42c50cc32623746a90d15932c4154f0c31ba9d850c9313642c8ca2621a44ca69561ba7484d92318a46450a4a12350ce30b936c4946d8e30e330c4d92b32e45c9a898a3e17a4acd70b70d730c59a161b66286b90b2628c8749311722c51d08f0b31aa5f91f44c434dd0942e447c6598626c41cb32162566b86b91d2624646499e1726d88b92338c35c65a261c632c858ab2265289a891a0a43430d1113545c38ca509b2868988993b42c36cc510b2264ac3a9071723246da32222464988b94742510d37461)))))
(br 81
(br 109
(k 2 2 0x4c54f)
(br 113
(k 3 4 0xb7107444a1925)
(br 24
(k 6 19 0x2fc6a8a116617a31450a162c445ca710e20e919051ba3244148e94a16641cb91132ac1728991f26e4bca695b20e2cc958a511342c828c51926584f86599e2acd7091a0a3a49d8c5216618e7)
(k 8 35 0x3545e8a72ce2ac6291f22e2e46b94f17e494868a528e5343d88ca563246e907166414618e725e27651c97a461194accb1072264c46e9352c226c9594123239d430ab1254ec9b8a72824648688698645c4dabe24619e2ac62907246898c325637473a1620e5b4325431d2374738ac9112cc2dcab32e2568c86793631430d0d15328611a7492b17a2ac628b31ba2846a8e744c41435513186658889071961dc9b90d2e62cc55917136af8678ab1662aabf859a3a2dc918c511e27c9784c9ba45c738c342c3d12b2864ec749371ba41c50cb332e31430d0d0b326c50c6b86ba6a464748bd1723146e8b31ce8988b86786544c979961b54ec6e937282464868a71a224661917136af867923156226638b71864746e8e742c4916126220e898e910b504464d120a39c42c829962824149493148c414c30d525e3a51712317e39c8ca4a19e50ca992321623a979172be16e52885996888899071722cc6b93128479))))
(br 99
(br 36
(k 7 19 0x2223a48691926e4ac50ccb1372864ec9190d234628598cb41c41c8893b1564d8a78cf1ba494919170ab1d24685e98a2865391f1071364787490e2465989899639d1308924a294569c62626d82cc559ae11e50d132764bc6e88890716e354979231ba474cf0d730d0b)
(br 60
(br 70
(k 4 8 0x2641d28995a294658658bf2ac5b8c3)
(br 51
(k 6 19 0x3545e8b114f2ac4f8cf1664bc6e8c91ce26a9188b986276828658b341c32d5f13b1ae4bc6e87d1a239c3791719630d0b09b16e718db)
(br 231
(k 6 17 0x33c2cd4319626c6e8c91ce41471871abe30c4947193b45c44523059a561a2918dd1c65b85e8e731431435cb317a13e5594114a4742ac6f22e232618cb42c4c4db)
(br 18
(k 6 18 0x651aa0ba5c8c914a284295190754344486b95a099194568e20e2464951251a24d85685d23a0e8868ad3141944a85d18a268828a516e324688e924a3148c91d17a3e8dd)
(k 8 23 0x13205a528ad16d1c4318529622dc8e86d98a1d2414bd0db2e438c6a97e21a648e71ba26236c688cb1d24947d113172564928712324c43e8e31b650823d0b2322b4b08b90e21f442d4115f4c42e48111928450c751c636c32c618e91922ac9d8bd15a3744796e11d2845b8b921646444cad1ba0e84749914a4148c8e70b22fc5c84d1021aa9284514e4d89a89519e2fc739191022b4d10dd21639c4084d17a6286e0a741c5987b07d2645e8cf11217a588588cf1121d42283a0fa2c44d050a3a6284aa621622e8898c52b438c6594a1b65c8869923747384c8931c63146d8ab1aa918b621a186859351ba39c5f86a996196898388d723c32c8308ca264d4ab0559321f4538ad26c14a6589b1d44149a9c61566d85c90523a30c528d517a464648ab15a374b707d1ba2b4268bd31413)))))
(br 30
(k 8 25 0x1071862b2598aca1a4444d8529561869d85889d9d241c584bd2863546e8a124a39d130afa76186a193520a718739b61ba474508d11ce1bc5583ea4a45c6a85b9961ba9782fa7624661a162224ac7490d11150c6e8c514224632d0711126c5fc33d431d2354928c51ba28465a261ae60c8b86f2a623c95943246162af8cf25e50448cc32763750b16d12557ca18b738c6d8e70ac41c8e8b32b64c4538a50cf1568988317230c8b8a399619e32d4f1c620e38d0506f4ac494a193522e2dc89a4620e6488b8e32268f8dd0e31962ccbf1b639c67)
(k 8 20 0x5090d23250c6e8b312b4141ae618a5234628598cb41c4ac9b0b114a284388bf26241c8f9232863146e8b31ce8985b891abe50c9a9c62626d8558b30a098a8e867a26324618e71ba8588e8b321a2e4414c32224ec48cab12b26c32c33ce909b3548391f246314a18dd14249473a261362dc8b90538c39cdb12512535c4a47d0e7344a08a0a3a45c35ccb0d74bc17d3b1868585b88319239c6e8a11234142ac749372764348d18a16632d0712b26c26c5584497e374508c50be1364786a99647c598e744c2845592511e41c6a9170d732c9793b1868586b96d26a47ca19c61ce6d8561662f47186594a1965c8c30cb1d24ecab0833142ac4f93644c2845291e0de4343a4991ae5043e8d118a0fa4ecbd0e32dc35cc3234434c90e313627c98a3e37438c658b32fc6d8e719c19))))
(br 63
(br 115
(k 1 0 0x0)
(br 36
(k 7 17 0x6d92910748c8f8ab22245c529191532566b830d6d2464ac838d516e2ac5292f1074ed0b0b71312b4e31170d10d26788ba6226442d4924641c344a5172315131311c66485f8cb256624a68a51ae30c9195f26a314858e3474434dd)
(br 48
(k 8 20 0x32c718c315a4348b8cf10e2e452895966172558558b348c33c55867a322cc9193518a8986191d0cb44c97a1610748c858cb0c353c32c838a51664945e8e914e898839c618a23e619311562e49f10b13b44c5291d1962dc828e956438c618ab21644c67a2e0bf44c52a5615638c5f8b326dcf11d27642c6190d0e347c435170c32fc5c85f8b94ac41c8b92b24a42c5fa461562fc5993114e4949d91723e48c52a26d882fcb317a29c628b920a32c718c335c48c988ab36c434dd)
(k 8 21 0xb315619e9189311342ca78a70e921648c6289330c41c619ae1562fc599361d22dc2dc934ac42ca18888fa226958b91861426b93132c47c9193b38c30cdb04484c8ab33d131921ec958b71664146e8898b348c46489a16166344a50b113632cd70d521a4bc8f9171d26189a86f23e374e30ab1866d85618642cac94f25616e528718e947445cb90e31d29d8718b92a650c9a8c548c32c749560872cc498a51962345591f14e45ca7a261ae1ae858c327644c539370c32cc8b8618b92762f5050cf26c1aa898e914a558628ab186918388d122e29c5b87d0f635c48cc326e5f89286f23e26ce310d14a6485621a4ec8e874a2e4644c5111561c635d2318a17235d0712b1c64d8618bd0d54749da1620e45ca996126e26c8594a1562b433cbd16642c6b8d10ab166588a5172315136c42e4db0e937431))))
(k 7 20 0x24c444e314341474888a524ac92873a1a11a558b908fa46618648b941c3a49aa3a26a6d844cb11964d45989f1b647caf8e71c64d8718c310d2625fc958c324a57d6d45c48c6e883a564ec748ab21a1726d96e2862fc294cb25627c508b718639c6da321ba41c6490d1ce6284c8a3a22354a69072462949591707d494979412762dc494c31ba39d0b))))))))))
(br 168
(br 115
(k 1 0 0x0)
(br 195
(br 110
(k 2 3 0x4a4608e9)
(br 130
(k 7 30 0xa18d52c26199510224ca38b719e294a989b20e42c50d2314353cac82bcaf99633c588bd29e6b45288f4744651125210b464919112b24a4b305b9966482928e9432a64f488a764dc6094719e2866197e17e8b8a69234d423e68ccb29a64ccd95324650d2f1372ac5045b88d0e23245892922e1328e9c623e53cdb)
(k 8 29 0x59827ad692536c618ab1c635cb593126a47436d170b30bd31d1313d29444d4325e345231134a45051115f23a2cca79612564441424ad1d24a8397e226494d48b72da2ac168a51724bc988899c64f46d92b55463c8e9112fa354af92916e4bc9d94f18632cb095542c56494885a9e2e49d88d17a30c8f91311f36d370ab3a42be6795529a30c8f94327a56c959170a142c6da1a2a64ac9490b18a48c889921d24a4688310e222448c9490606798274961246494a494327a29c3aa262ca4096d10b50486861a3a0cb4bd11041c8d304d70949ae5e88698a2865c854d2926e4c49597e216474a11370af4ac918c52522225f99236d19)))
(br 45
(br 177
(br 66
(k 7 29 0x2ad1918a3445894d10647c838cf0cf23a3142acd748c33cbf2764c442cc32862868b888ac2232508919aa0ab464e915f2328688c91d0d742ca18cb26a2fc8ba0a0c3414919134dc4748997225648c6190b3243a4dd1051ba718db)
(br 96
(br 36
(k 6 28 0x10530c8588c94a29c5689ba1a494ac8b117a4c46791d2562ac6a9171373a4628959b638c5c84c9171d2354868db1ae508858e33244748885f2fe53c45c46a3223c8f8a144c38c33d132fc414dd)
(k 8 27 0x68a3232c749432c22aa928b91564dc508d521a27648c5591d41432c434c32cc4a49599245c6e8928cb2fc718719051062ac478b936c41c4158512635c5c95926244c9b94313d2847488e89486548c5ea4a23a4650d1aa2524acc922e15a32cbf083a3220a658a71ae44c414a10cb2acac8c51723a498855865142928859194346a85392b3248b8868cb2fdb70ab1ae4c48890d11f10748c8891923a828bf07d44c2fd171293a448cc592929a4d4568b12c2554869374942fcc9634414dd1112324dc828a69a2434558cb30a564a193b172354628bf07d44c6e86591329c748a18a11562fc9b8bd49444d176043a49b88e9232868292508d4448688296244c958bd11333c464415852ac494829263544a49599245c44c6597e20a6eb3e17e7182acaf36c19))
(br 81
(br 110
(k 2 2 0x828e9)
(br 107
(k 3 4 0xab33c888c3)
(br 36
(k 8 24 0x4146a8db19650c888bd18a42c8e8c91d229c598e30ab192414c30bd21632c418cf1c68985097216617a898e32fc6445091112946438cbf13b2daa084a83ea9e828749112b2434619051c646848d0515644c48cc329a2cca79310b44c4c912f20a17a8c9232822c51d0a117e5cb620c3414494bf2261865596d10546441d4f14120a6789185a1051b69d9421625c86199224a44c5fd6b2524d471a3a1725986a92322e46464a62cf865895a9e4c48b8e91b61a2828b31c6156414649861565c8a18e316626c6797e0cf2fc9189514289b320fa2b4448951320fa1c4650af2762fc898c52842fc5094e1621d48ea62142a088e8d52e433c828bf3443a4628db1c6468468a197e42cc310b18664b1a13b41c8e9131aa4444c9171d238ca5)
(br 30
(k 7 20 0x1569191928647c5c8d526e3a46191721a16e21665a0a2762e4db1c62a644c7197e22641c48d2522e36cb09371d238c45d0d08e95e4c4619131d28c88594f18644436ccb415a5095a323a4898bf22e41c4650d26e38c264619b60bf30c9d9171c682b3e26e4746193b14e2f4568b318a4c48b8e913b36c36cb91c626e32c7197e2464645ea26cc830cb995f4645f859a2645c9b9050d148c434b910538c2e4378c336d81)
(br 24
(k 5 14 0x12b28619e898b718a3a48b88ca1a2325c874a822265f86485e97e2e4629231d2618829c623230cdb)
(br 12
(k 8 27 0x4149b95924644c3e8829a24c46a8a716e20e9d8bd18a45c7488ca1a1d2a089d9b61963448594317a5045386b192414c31c618620c6a9722a644c7197e17e49441d2326e36c45d0d2164442fc658e31a22f452a0a22238cc90c929e4c48e91128e4f4a09af46430c958e324697b4a22e1a2858e91aa32c448db21a4dc718868b333c354718cb2fc2ac5f98623a5286791f29e48c5291d22e38d050cb1c664b1a2464148e8e31963148c8468d130c4ac8c91132442c958db166a7891a26166324cf0859924dc8f0cf1861bc48ca11d257c569561663a46193e18650c598e32769786d9132e4276619131c63445c97ec088b90b17e504888db26e38c7489ba1a089234618bf1924c4509411414745c8db46448c7192f1664748c9110c332ca796d4159f)
(k 8 22 0x10726211148cb0929142928db26e38c7490d08d14a1442e4ad14222498a321b638c4ed2323a28685a0a2322ac3252317a314689411863547493722e2328686894f1968289d9b638c4344197223a50c718b91365fb6e0cf256858ad20e2cc918c526245c4dce913b36c7186d97217232c718952fc162918bf2862465ea26cc89d90b0cb474538b326245c48cdb1c618a3a464986246898689411d245cb88c933c30c298772461bcab0c92464f8a18cb22638cbf0c325638c50a5e28220c5f972c0830d191174c49e95926a494a08db23a57c7188c8ab44c2fd3711921c474928c32524dc6a8ab22e36d230a520e1a2588ab1aa2646d8bd1c62fd050db1051f4929592841aa919411234147193726c36c558bf2e59f)))))))
(br 110
(k 1 1 0xe9)
(br 99
(k 6 16 0x2264451924a26eac888ada1628e874a821569d90d0e327642d05034a2232c989071866b8b90e31aa5f86590b1d236c718718ab2463a4c31112464c4838e335c4648592344c5c8718d52fc4910724638cc9)
(br 87
(k 8 20 0x2164648b8ab20e26c8f8bf2566bc5995f0bf44c9b8898c348c4dc4750b15a33c9193b14e2f45c8c50cf44c8b8e90c317a354bf0cb0cb42c8390d17e44c598cf26e4143445ba461962fc748c530c256c432c8890717e44c598cf26e4142cd230bf1963a46298620e2a6858ab17e44c598cf26e4142cd23059a1a2fc748c530db70b71d233c5589914e30c928bf22e43448c85a0a2469bb3e17e23a528cf20e4c459937246314748919722322fd136643544a5052464c49d8bf1262ac33d1322e2327487490744432cc9634490bd0fa33c5888f20e29cd71c626e48cdb)
(k 8 21 0x11317e19e6b883a464c46a8c527629442cb71922e412a598b114e264528e930c314658e91ae4ac4acb3172156898959132fc35c628b91569185617322e8c8bf2be2328993b10d4dc4749da0a142324a98d519e2acaa8bf2be17e8988d26e23a4ed056941d22fc8c8a518a618a113635c958a19662e41625fa26cc8858959311ae8c8b917e16289886a6e45c35d0560435c628b91569187a2821aa918c32224349b8e90bf0bf44c6191726e4345c8d74644a43453b24645d051243248291738c2acdb)))))))
(k 8 27 0x11d089a4a858bd11a4c4aa8d513136c42d2914e45c41d411d21568894f094a2245c838e32824dcbf15510b4dd0d123256444c907d17a2dcb68d116647cad845ce925e4753125625e8588599229c8693711d30c9e9410bd50c5c89595b53c48c9793d28235ca396b2c22e49b92541c6da322465643e8a529e4749d89b8b31968386b94e45c56c6597e22e718719b6828898ab1c63a4dd1250a141c4950b141554539431a24a46586d8d74dc718e915b24a2cc558d74444456d04695e32c438ab0e3264d78d115f2226797723e23cbf8a744c30d4f13b45c2528991d2d64dc958e315f45c8397e276186858b5abe8682651d0de29c9a9172c250ca793d2aa4a46195f22264849488a9e4749587497745c1f5852a61969889ba1a2fc45d431722d64945e8e920e50c8893d142898db46453c9e92326a444948859ae54c435590d72ac8e8a18c32cc4eca722e2fc294e30e336d0508695633c748e3375b7))
(br 30
(br 183
(k 8 32 0x4752529a4bc6a9410b741c9d8b918a45c74885a1a17e9b88999610733c45ccb4c4828e30e332417e8f93124a45c88886a16314748c930c3a4829ba23248c9b90719e6d84ec9194f15a2f51f1aa5649592523a3145c8ab20e45c504a12223a48c93122626e4945599e21a17a4452519630c2f5050bd4649597e38c21683911232648988a1a1a6e8919b64285583e97e464618dd20a38cd710b0bf44448d1321a4dc494ab1ae32c35ca122e324a08e905299623a5b8b317e35c74a3225e54cac90723a35c2953b24646455a0a2467187490d37438c558ad1426d95e2324a48e9252762845389913e554a6850ccb324588c5172354558bd1373a448d1111319627c588a71a23246a97e0b7475410ad17e1bc978b313227c958a117a6b89e9c6136464db0d11926186584ecd147c8c89e9ae41c539591662fc9191d1b62ad05105374c1)
(br 177
(br 96
(k 6 24 0x4ec4f52321641c9293115a3548b91d14e2465c86a94223a95885937232898ab1373a4648c51ba11748c9291913658486867a2650c5997e1054ec3150712f42c929130c92fca18748ee25e5992b32c718839052322e4db)
(br 66
(k 6 20 0x9d88c8b91628990b222504a188ca0e232b088c94217e6a8e91252aa19e8ea1a23e534ad8ab23242c838b341441441d231d24ac89a6e24632c588ab10742c88992222718829ba15f4ecdb)
(br 81
(k 6 19 0x949111b650c8b9250bd5845c8d50c52ac9b8929112328989b9d24347186792311744c838e32fc4a4a99431c64acd705599630c48cd716e324598db1aa38c8b86a97e2c45ea0a25e3a4dd)
(br 87
(k 8 26 0x2162228c86aa0e2fc5c91710b4349b88c8bf44c748838868cf32c4d8b322e2ad0511d20a464568bd1a22cc628b91d220a8683795629c929170ab44c2ac6597e1569b8659112163145591730d9f14d2322b48394f10526c628bf2462cc5c861a6224a889171262ac748414cf1964ac628b917e6b89b8bf44d991612324148394326e20a6a8b91194c448d3b18615a495110ab45c7484ed052322e495a1a24a27a558bf2825849b90d1d216e30c859411d28c865886a164ec8ba0adb84348c99b262284af91132c9189593645c498ab1d219630cbf0bd1562fcd713717e89b321ae4ac6bd0718a2e4558d11d24948f9372262d64a46a8b90d72ad2322e20a868958cb2265fb021586b93b24626c61941142354988959563a4628b922e29a86855a2619630cbf12b2cc43448d054dc2766592b3259310538c4dc2dd2336c3a4dd)
(k 8 22 0x2ac6593719229459855a0a156294598a71722fc5b9171d2618414b318645c85a4620a314588bd1722fc9593619648c5f8b30bf44c41d4126e21664865a5622632c959362ac7486b8cb19288b3e23a156528cf20a19e6b8a0a9a4c42ac9597e2225985988397e2e462a4624635c48cb31724ec9b08e97e4645ea26cc8a090538c16e658b318a44c5f8b918645c559371d22324dd0d14138c16e658d716629471a0a1aa4945585997e504b090d26e3a432c6190b1363a51914138c32c6b8b314a38d056dc31430ccb1d22846b8e30e31865f898aa625e598b907d1862ac85a4626e32c9b0b34ac1625f91917a89b321072fc4751926e3a488832d073248285591348c4dca190b1424ac659ae21a5c8829c6c08560d748c5f92f18a20a658ab2823a49b84eccb41c17e6589b44c59885a562267182cd071c6294c964c4ec618a136c3a4dd)))))
(br 201
(k 8 27 0x10b2848996126e50c5995929a4f49a88b9061069288c9d24c448cdb1c612345c8598608d35d1108ea462466da7622633c989171663146d8cb14e4dc7495623a49495a1a0a144cad8ab1b64f4a195f1aa4d47193b53c554445131a235cbf93d24a4ac8c9311c62222a68ca86222b08518cb41c38cb329a4dcbf01f50d2be5b4c328633c4f8ab21659ca3923042d0d4ed1d2b24bc9a84ed232ce66c679352b232c8695b4f416286a2e2da8c8a191d2cc22e65a9e38c4ecdb414262659190cb30ca696112b4dc9a8b30cb42c94911156648948e3099414dd)
(br 219
(k 8 25 0x6d86da221428b95348cb08b91a244c859291965b4444ab0832262ac6594d1724c48f8db20e5846a9172225b5251253a430c508ab22245d1d085956a782f438d1744c48d072a620e37883a56286a788394e34445cc30d52845e57d26e5f815685a6e444a193b43448c889920d742ca7865a2e1d2495131661968892b0e92f44450d0ad1d23445394316657c4196e1964d864ac226e4a4869072224f4bf0a198622e5e9722622828e8d7226434a11b68c84bc8f9962769b865a5223a4d93513748c48c9b966232474c91232fc4d5591234f44bcab08938c2cca79b68288584ca0a38cdd)
(k 8 22 0x22638ca193522e42c28436cd5494495551374f422691a521b648d411133a42b511092a2641c8f961107474554d516638c4f891a2e2ac959372fc4748b93743448c9a929282444c905fa2628e50c9790d33c30cd710b53c508a196e2265c88ba56286649310c92e62faa995f17e4dc8688717230c6b9960e921a6791126c6da320bf47cbf96726e51c978d1a0e33c23e9da462cc47cd71234645cd4f0c310d32d43137286b68858c35644dcab13d38c2ccdb4141568292b1c63a4dd)))))
(br 210
(br 66
(br 110
(k 3 3 0x25227a828e9)
(br 100
(k 5 14 0x41c7191716228430cbf1564ac23a65a165544654126a25694911)
(br 177
(k 7 26 0x18a32c6888e97238c4750712323a9d841b5e1b645c6190b19638ca7abe10b2acd711d23448d310ab11a5fc4794f23e32c9586f17a4449e8e32868983551d2844646da6e2328684ac9a93d262434688a126e27c83a4a226588c12a64ecb094119623a5b8869aa534a189b98635cbf0a51460f6658a12b22b26b8ab11d42ca794114334430d171c636d05)
(br 183
(k 7 31 0xcf11d2ac32c85a2e3542f4e92762348884c9c613b48cdb0ab26261898867a6e38cd71114344444955f15a2e46b95329e47c28845166524c8886aaa4f4be94329a41c4f8d516e23e618cb10d4dca08a1256464bf14308f9869d8d71c636d05)
(br 201
(br 39
(k 7 16 0x558bf45c9194116b4149b9071662464149b9191d2858e31b615636c2fcb910d30c948a526e42c978e94ec5642ac8b11e2349b8a50871bc3e85593229c234711724c468a2612b2168e93126a47c598d11624946b9130b936ca1)
(k 8 23 0x25e1bd0b29e4ec468a117e47c95853a2e23a528e918a2aa284b9117186988598cf17e838989c636c38c888cf44c48c444d71863448693113b21a9b8a111123a8c88e94a15648c6d9721ae1b68c91e11f48c8ca262262826b93733c4bc868c3276554679071aa444418db2be2354f13124a344aa8d721a44444468ccf44c30cb326e5f820e5f8ab1869d8919ae344ac8e31b6828322da3a4bf9251721426b93121a2866bc918919568c846ab22da186869194dc264558b12be8989b91e24a4dc6899e23244c50a9e24a5842ac89a2219e658c31aa2268689dab6196958b326e5f8918534c34ec4789b2861ae6895914a38c6da0a1585f94326e48c6189ba16252a08aca0a20a9d89d8b91d24bc439252262cca111338c48cdb10511348c6790d2226545c91d2b64ac988e335c43))
(br 219
(k 7 18 0x92ab22328e93b22e44436c4ece31ae2b29291923a9189b92323e898558559ae234bb96d2a64ec658e922e30ca099e15b464b99071192854f08ca2e38c7491d0e32353114d22286845d231234442228ea325f4868d519616b4a465abe222a088c9864dcbf08d18614f32d0b11f41c6b86ba461866889e97e20eac8e311f36d05)
(br 15
(k 6 19 0x1190bf4144652313635c59d412da2464146ba861d24eca513b20e5c874ab22469888886f0cf22291a2620e47c8990d1d219498a6e155434888e923435c6586a97e958354868b92626591316635ca110538c464db)
(k 8 24 0x2ac344c318a29c4d93b2b22948f90722e3a42acb910d2fc9886ba560b3414558bf0cf254628ad24a658db09f20a718558bf44c414898d713e4c45b94224a2948e8e922234448d3714243423a55a322762855511923c48d1311934241c464a553c38c8ca6224a24a8e99e1174ec494678ab196898d52b6504355070d54ac9b97e23a3069d89926a196a7885b5a14a948d12b236c71a0a0c8a091d2464f49a91311936c718e911722648d2911d21636d5f123232285551194442848ea4a156868918a189d97a898cb282354355070bd4ac9b97e27a23e5090d1a24646b86912a5b4ac8db4143710b0d74142ad231191d24945398644c33c588d511332c598c326e414bf1054ec2768e8d726244ca110538c2e4aa8e336c43))))))))
(br 12
(br 177
(k 8 21 0x89855a0a554328a10ab46438c6b91322250c8311965430c88a8220a9d85093b294464b910b16631471a3a3242b4898b31ae38cbf0a1a0a42c918a717a31474874a8222e5c85e8b315632c5c9ae23248c828934744146197e38c6d8464ab1422cca68cf0cb4149888d2be2269b8858c31562e48b8d548c32c838ad2fc718509b61589d8c32164ac8b8c5324af05fa2623a8390b286504888db26e38c4dce913722e8685c89297a314174c9142254568db27a3a5191431a2276658db16638d0516d0c32fc5591918a2845c9ae5189e8e321a6e88591712544c23471a3a23a64846a222265396d2fa284445411134dc324bd1d219e4dd0d10712f42c8b8d721a2b45e91326e36c7493d46441c618d726a4445590d23a2fc598bd22e36d05105374c1)
(br 183
(k 7 31 0x11d2522545293b11a2e51327a4c46296129a50c5b97d23e38c6a85fa0e50417e92a22282508559b61728b88e92b3242ace90cf1b642c4455543429c9491d13d3246285095a2fc8883e9d2226b69410cf35c0fa898e922e5e88b97236d1913b27a464948bf2862ac32cd723a48cac8509b638d0516d1c6414dd)
(br 201
(k 7 17 0xe31254446d8d148c8688694245c45c8890b0bd35ca18db464156858b10ab48c868e311d2224691f44c2ac4751928241c688c32ee36c9d8e933c22e9495924a56c8e9111b63549a95f11aa788e95f2222aa918a192b41c598989c619e2f492a2623247883a6e344bf10b2da23e30c559292224bc525234ec45d43166252ac8599b614a71a0a2c21968c8ab2165348893525226253c62a56648a6855a0a3a4dd)
(k 8 27 0x16b47523113494378a72da4ac5e90b1aa30c2465f92b2768b841d234dc6d8a115626ea08b688d156888988c52aa38cc91373a44448e9171b68688e88ea1623a898679a2196a09111d2222868c514126c618619ae22e5c93d1112b42fca18c91d2314bd1b68c8a788f99635c618d697e23a348a4ada2d6a188ea5223e8686b9a2252ac8b59b627a71a0a25223e718a1a0a6e82628391122e1aa928ab2529194113130c6594f05fa4a69ca68d525e47d5f14354c4c49a9292229d883a561c69b8a112336c24635d2542c2ace90bf22257d0d13107d38cc91312164444a8ada9e50c14255a263a4284d718a22e50cb90c35049e88895a22250c978c51d25e8db4640a547ccb24642c41cd723a4a4868b69a2186ac8b59b622e71a0a27a4c4748e3375b7))))
(br 87
(k 8 30 0x12544c678a72625345b8cb132234528b31a231445cb9119324838928c3584748afa1a2467189288c9869b83e8ca92a23423cbd10729471a0a0b710d4c45291332c6b8b32842468b888aaa4bc8393b2162225b8cf26e2ac658a11921294c41a96124a44456a323a4234e314f097a0e9d9591c68287191d50431448cbf20a2845592b17232cd76dc4a441d052be4443546190548c4154d0e92ac2868ca1a2324ecaf8d142c718918e344c294989131724aca79254dc20c5f9662324749199e13611a8595b1422ac958cb1724c4d711115341cc964c38c749ba14e2aa658ad16e2c4988c5186106688599422e432cd512326e9288397e20e6489185fa328b8e910726e464a6a1a38c3a4869bab189885599e234508dd13b4145c86796632453882913222344bf0e945c344628e930c47c2850d23244c988e924a20e5f8b932c2fc828dd38d6f0ab131284db)
(br 81
(k 7 21 0x17e2dc2528997a2c46a824a8ba4644c5997221c2fccb0cf4dc4ed0b0e910e5588b91928448ca511d5044745fa0a38c38cc90a1a323444dd0d24a444858c51d26185f891a0a30c8c8c51c62e4509ae25e3a4829ba17230cdb)
(br 109
(k 1 1 0xb9)
(br 177
(k 7 21 0x55913141444838c926245c5c8c31aa17e9d9432c24dc748e312327642ca68e341450c9b9192568688c8a1a0a5b4ad9072c24c45288ca261869b85f936196558e910538c1865fa2e23e44c8592b43435461972158618cb23a2ac748c50cb2e426e6592b17a4d8b30b32328984accb16622e899432fc44ce30e311930cc964c3a4dd)
(k 8 25 0x11312548c979071aa56c8e8ab1964ac85891a6e1aa509411d217e4748885114245c41a321864346b8a72da50d050bf20a26c4091138c21c8c99204538c958c317242c689131d25289492311942ca08b922e234508d51921aa838e90a51927190d0b11863a5370c30a74eca18d12522ac528e3415b110d232314528659422fc6b8838c548c5c86b88397e32d131231564651119217e32c64a5622e112aa90538d7510d1d26e88e9251aa1bc8588325232c444c3156434435371425047485f91138c444c912315645c378cf20e4c4418c946442c41d3b1ae50c528e3414414749badb8898b311a20c688a118a17e5b8869ba166828599921aa5c8a988fa7642c628a526e4bc7498610b226508c918a2b46b8b932c48c4d8cb38d93)))))))
(br 177
(br 66
(k 6 20 0x23222e9186ba2242ca093b10b3446288599621633d0710b28432cd512f3a44450d0a197e18665852a3a35c5e8cf16622e55a0a20a48c89a6e19614a42c95a0e6489e8e9374414888dd38c53cdb)
(br 24
(br 216
(k 7 18 0x8990b28235c5552526e3a48685991120e4c4648d7464444e30ab10742c9d8a51c6828749ba1072fc42d191964dc7491114a27682874a822267189d9922be48c9b9411d242cc311920a50c718b914e284959ae21a414dd28c48c2dd191862fc6291311135c494cf1d24349b88390b25248c5994326e2ac8ba0a2220de8399238c3a486841374af13127630cdb)
(k 8 28 0x3d88299e4c45b882986534414a5166216958598c32162ad230b70b72ccaf90b1862aca68a52624dc2fc8299e12630c858ab48db70c538c30cc910b1d26e8618cb25642c8b8931361965588b8d144c74861919494294558b3186418828bf29a2cc858a526233c9b8858ab1864dc8b8d548d8d12b324718749ba578658b314e2265f8b722e4ec7490d1c6216276918e341441d410cb25626d370cb14e2e46292521a45c7490b30c414898e32566b88690537447c508c923229c4c4b718a3a48b90d1722ac718ad92b1962ac6897e24623a5f8e344c29a8290d22e3a48598620a50c718a71424acd710d1d26eb6e2165048892526229c898ad2324ac918b10a730c8b8b316e2f47486198a2e44648291320e5f81863292b48ca19ae324324e310d3758d28c53c48d4118645cdb))
(k 8 23 0x8ea0e50448d2526e434748628c90b21f4444890e22e44a8a11a28c841ccb216354a691723a435051c61d26e8a78d72622e6838bf1865345995f0ab44c41d370c933c44c5c8ab18a2fc6a90748c434dd10538c1912322e6d84c51d28236c718d11d217e55488a4a284868a094f2924f49b93121a196898db464284464cb216564868b31b638d051230cf26c659131564acd70e921a6e88394311d42c8b93b186504869371d2156325111c620e0c66590b2822f4559532322cc71a0a2864ac2b50b16e4c45c9171d2434558e312b24638cac8a71a25f89184d97e38d130bf2324142ad2316e42c62986db8748469862cc5c8cf12b2ac48d130bd21a4148e94d20e5f84c4cb324324e3634414658bf1422e4629191866b82652324a23e8b868a1644c558c52223a4868a68cf20e4d48f8c5136294989131726588f8a0996344858e918a618234cf20a2ccd70ad38d810a115645cdb0e920a6e8325187f)))
(br 183
(br 66
(k 6 18 0x2464942fc98aaa5f448d3719643417e899562848b9411d228645c858cb1724c46ba320658bf4ecc31ae828449c61192168e93b2566487490d374464db)
(br 96
(k 7 22 0x17e4345b51926e232648e91722f48e8b318a2625b891a7638c2466791d17e3545e8c926e38c8d11d50432c33cbf35c324c30d718648c9d893414434dd1231c615a8897d1424dc7485fa1a35c3a4688b717e444b68b31362f4a085e9ae2e51914327630caa8d717a828829badb85090d17a2b4db)
(br 81
(k 8 25 0x2a68f97716648c4d92b13b434988db15642c4154f13724ab6882aaa21a38d170b920a50c748a129a41d410e332450c9593128236c4da322a64149d90b1c68e82bc65a32246598888d12fc558a722e28471a260bf30c59868a465b4988c920e294628b91563a442c9494117a8c8e310711f4ec858e347441c5983e97e32c71a261922945689d99e1668e8bd12530c628e90cb2844649b1192e4558e31071c64ac6190d2fc232678cb1112fc508ab1c689b6e1062ac4c9b60c85992b1115649296d19241c528c51722ac7493117746471883882a4642c71a3a246234444bf15628471a2627620a6192320e2f45992b23a314748919722ac7189593128638c5597e19e17e888e919638d136dc53c53d0b0d113e54c95a764c4628b91563a45f4b58b72ee48c64a3222e7189190725642c71a3a0e91532fc5592533c8b8cb1c689b3e20a2acaa8a136c310e920a6e855943256374d7)
(k 8 21 0x2462aa9288d21a3a4508c905915a2624489b0411a4628950e22e4508d146453c6b9231868288695b14a2cc2fd3120e48c628e917217225e59a3a17a33c4087118a28468a261562c4989aeba8988bf38c5649d9b60aaa4a918e91424349b8558b72864c4688e9464464658ab45c7183723797742c9a93b23e38d0513120e648509b620a4648991118a2e47488c99149430c59a3a29a4bc44d192223145c8e9129222928618b34759f0cb3244c48692520a475070cf26241c8c9ae20a718829b6ba83222619e658d52da2945b8c31d24c464450a4a2e41865fa3a1562c4d7050a0a48c588bd18a2e4748c88a1494a091d1231865f8558b12626bb6e20a2dc9186197e23a6785f9ae2ac42c658e914e5b433d071664c5190ac47c869191662dc6193118a3a4285252821728e85090535c44c598c32fc35c508ad17e4d4618c516246b6212b41cc90bf20a7182695514223cdb0c43a4dd))))
(br 207
(br 110
(k 3 6 0x2dc538d114338c858e9)
(br 66
(k 7 19 0x14123a1968b9071313a46a93d26a142929550b74444648ea1a23a67891892a865349d91d256504838d51554349b97e2160a71626195913e246529072162f53b23221a284d71261a2284b68a72ce53c3b9112322cc67936216464ab414414e30a51c641c588951424d49491119e2fcc9181172464db)
(br 96
(k 6 12 0x11d1c645c859412223a44dd0d12321630c6b8bd14a29ea184a4cf23a2f432d1744c30cb946435c6584d8d21968e8a50f62acac8451268285793b1862e4db)
(br 24
(k 8 21 0x30c5987b24647447c86a7623ab69070b326c48d310c345c41ca517217e32c628b912a24c50a2623264832d0b1929589892317e136558b922e4dc4ed0519221648c6b9251d230a8c8c930c23e6894a17a1a25f8711722845293744db10ad27a314e30bf13649456d0d2622e4628e923238c1428290b18a23c958e347417a5f888a4620c5095f162434529371c68989490522638c5092b35ca30b12162fc5e8e915a2cc5c85fa264c433c7486520c17a568c51622648d0ab20a5b89291918a41c5c8d51d2216869370d121a465055d42f44c8d118a4c45c88f12b32c589ae2467189d91316d4445c9252aa3542ace920e58442d0d1c62169b8529072b24746b8ab1c682b620b741c988d11723145f8b3284464888bb97e41cc92bc4ec8f93111e45cdb)
(k 8 28 0x22e4444448d48ca08cb1563a448cdb13742c38c8992526eaf8a10bf434474c916d22235cbb91d0825044d9310e22e4508d11b68c88b883a164ec6194d1aa142868e31b64750509d9864ac858c923248c748c510b16632cd717222e9885f885a1a2e46a8a741c344858bf26e8988e9372462fc5c891a76284498ab2623a44648ba5617a156678e944c32cc91732464dc6b91117e34492a0e0c85f9c62626daea12347c48d070f65dcb68b32b249448c9b14a2ac9593117231474850daf26230d1915b38c4aca0883a464d48890b16238d1d0b316232c344bf21a4dc71a261961aca18e31424acd70659072461dc588bd1425b51f14f494888ad1662ac959311723147488393124a5045e8c346445ce30959961668592318a41c71a3a12a2765e8e91423145c9790cf32c5990d1624dc71a260ab41433d131c6284959ae0c85088b9251865652316d4148c9b65187f)))))
(br 66
(k 7 19 0x50c42c9586ab229193b2fa2346590d1234dc509411d223a27a6b8c312b53c508cb26243448cb720e8c85284d9a21a2518d7162286564528b6a9e474b31432f450ca713b23a5088e97e27655a0a38c4ac828e337442c8b891a0e4ac5f9411324a46e8b12226488292510e464db)
(br 96
(k 7 33 0x20e4344994d26a444a799e2f4ac8b913245c959251622465b91d14e3543d8a11561362c46a97e17a5988c9922866e86e8599a2828679051d24453b08ea1a35c42c41a322ac6498618629464883a321866b867a264743247d1372fc5c8ab0ab2b46299618a718828a12622e4db)
(br 24
(k 8 24 0x2762646589b14e3443791728230caf9370c942c508ab1d217e8682ccbd23a234ad907262284a08c94644ec8e92314a24c558e34144bc749ba09344c598ab1862268b8949963a442d0d0cf4dc26c889c609ba0e33ccb24624c558e34143a4dd0cb0c32fc558e924a23a8c883a9e232b685f96620a26c599422265285f97217e2853111316632cd71311863a4629131ae2e4558bf20c434dd11120a374e30ac2229194327641c598689192468286a9052842f5130a13a46e83889938c2fcc88a14957511129a2646a93b2463146e907324af0ce07b47c4350b24a48c9589b1724c4628e90cf2465dc648c34647189191121a32c94883a164ec6288f14a38d1d08699e444748cb1c68987490d14e42cdd15b1561ba4d8cb2566b94629e1864dcaaa764c4db)
(br 63
(k 1 0 0x0)
(br 81
(k 7 23 0x4c4cb21a2628c895136246568a717a314748579422625988c9721965588b97e38c46441d23222414868b128238d1d11916632c4acbf1422ac71a262b632c5592b35c1bc4c90b3743448f92b1422fc559231724c4628e910b2864ac988b94647188292b0ab42c2fca718a50471a3a17e4642fccb14e17e418b11422ac71a2620a1bc2990b14e6e86888399e30c5c96d14e53c899431964acd706445c8f9232324945988726230cdb)
(k 8 24 0xb30c311a1aa508d113257c4a996136538bd15a3a46285597e17e41d2317215619e658b32626b89b87d10229c388a11a2898dd071222718859132822aa928a126e3a48683486194a4749887d0c91c44d84117228468a321627188f9231864445591923a38d050e9375b10e329e554478a136c2cc4d48c92519e4748890b32c3454114e2f4464ad1d231432cbf11120e918839720a217e8c8ab17234450a260bf32c6790527621646474986186628559052dc2fd310b11963a46289920a4689290726e2fcbb93128432c958c50a741cc90ac17a858cf15619e6593111e41cd710d37420a4c8919051c4e310536c19))))))))))))))
(br 177
(br 96
(br 60
(k 6 23 0x10548c899251660a348d11156354618e921a2da5f886a2e20aa185b9052847188699221a6e85598a36c73891865a2245c568bd21a44c6d8e74642568c94322e44ca788f0d748c978cf119414868c91ba39d0b)
(br 195
(br 115
(k 1 0 0x0)
(br 24
(k 7 33 0x1f4898291721c43494d1322ac588d507517e38c6d8c3216288a5141162354a692a21a14a2e8d52528288699221a524ac93135a23c949131d238c8b8d114e2fc318b91b62dc5589b0fa224629351941f55510d24a2645294218620a464859962949594920e26c8988896e3546791717e2ac464db18a2527191a25e494b68db21a4acb094318a9e85f92326e504748a520a8e88c8a5222568649052f42fcdd)
(k 8 30 0x5988ca1630c509172264dc748e3196554464db1232ac35c6899e14286850d251c64acbf11f20e25ea192b22e2fc598ab21a22e6d886a164745ea0a21a4ac8599221a6e830d1915636c599131c63a4628b905d0d72349514e18a4c84c9a212a528889291f420a468c514a1f455aaa1566a83e90d4f41f52508c90535c628b948c48c48d191d238c8992b2164346d8ab24a29c8b8718cf2fc6289a15636c748a72aa568719052f44646d9251ae434a10b719633c9a8bd1863a471a3a19642c888b72b24a48b8ab1112cc918e33242fcdd1242324688f98645caa8a11564dc5f8e31d217e8688c9b62824ac464c31b65642e51724621a2e8919ae21a858bf23a8288297a21a6e88c92b2924a48b8dd17e38c9a92332461)))
(br 115
(k 1 0 0x0)
(br 24
(k 8 30 0x2324ac4645ba464346d94d28623247cac9292462650514d4948b8a71d20ba12f30c8d23e44c928d128645c2347d172328829aa1c636c4f8d72844646290511a38d1d1431c64641750521a5f88f8929364646290d4f4464529112b4414bd08896e23e6190b26e2c4a48c5262434678ab1aa3a4464db14d4948b8e30db1c635ca11112328985c87d142314748a51c68e8718cb2fc57c9194323231486a7a2322948895a166414bd6ac4ac8e9191d24c48f91321a2323e98528620a47c8992521a35ca11aa2762266797e2268b8828ad9ae32c92a2238c464db67c21a959172462f45f99221a6e8748a3a32262cd90735e57c9b90d27620e2b68891948c5049890d1ae508d50ab246898e31ba166354718cb2fc5845f8a11aa9289b9b61ba1565f8e345c374718cb3258d)
(br 48
(k 8 29 0x5588299e6143e9431351945888318a464508a722e2fc48cd52762dc50c8591730c444b31c62326d8e91052f432c5b8a19863546791717e4349b8e31b63a42342351915a36c588bf0b14349e8b91944ec5590b21a36c8b91d414414bd6dc4a49788fa7644c8b8bf1b622e718e91051b642d2b0c31664ec558c548c414bd6ac4ac23523156584979431d24944946d942246a688ca7a222568949195545e858a1a1c65f8868db45c2dc9d94315642c4c9171b62f50566444c86855a324dc6a8bf1c62228388c90617e9285f8e32842fc71a2e36c24ca189b12b32c558d517e2646d91723a2f50567c434dd12b22e38c5e9051ba48cc9)
(br 36
(k 7 29 0x1a2618992262c4678932b24ac6a9370de38c6d91727a2fc4445fa4a3a42fd4d08d17e5689197a16e2fca08e31d28e88ca1a2861863452319642c6d91741420c6d91f26a1bc828a71622fc718e911917e4147107d264510cb2162fc7199221a6e81f51d0cb234868ad1b635ca1)
(br 207
(k 6 23 0x21666c8695912626ea193110d2c44dcbd11e33c6a8e90ab44c414bf11120a2fd0712917e928858cb16e35c989420bf44d171c62162cc5f99221a6e8db)
(k 8 27 0x468a110748c9591735e43447d3706f0a43a4ab1234bc1d26193717236c718a221a3288c89f17c2348392f53c898918d126e678858db25648c4c8bd22e475050bd1b64783e91d2324344a8ad18a5f8829ba0cb42c5e91f1aa45c718db166166619310d11426b8978ca2465c88c92b10b30c8311911a2f88fa2617a36c8f1192624a497a9e16e42ccf0e319e5f88c9230ab30c9d8db21645d0510d375b710b1662fc414dd32446455852a464dc718db16621a61891a621426b89197225642c830d71944ac5093717c32c8f2261b630c5592f1c642d4f0ab26e678719172fc36c6190b21a48c4c91723a2f5050c31c62fcc910d375ab0cb2162dc285071aa4dc6d8e31d22e46890d0c327653ca08cf16636c9189917a4750510d37429c7197e2322fc9a8b32562ac688dd44c254354bf246284b094d49438c568dd45c4646e8bf3258d))))))))
(br 81
(k 7 20 0xbd44c4351720e2be8e9350d14a4b09411d209b57d1110d36c41d0b13727a58447c8e95f524a18679962f4b694112b42c42d290d14d48b8db1c6828618a523a314719920c319688865a162ac6493714e2169591715a2225e85c9b617e8983c8c33a5190e920a6e8e7)
(br 36
(br 60
(k 6 21 0x8585ea222dca091d22e1aa5f85b91941c344cf26e0ba2641f4a527a2ac4694d1aa2c45e91723a33d05083b0e30ce90a1434504e30829726d8598c3324738dd)
(k 8 24 0x918b3083494508cb22e2fca193721a21a648e9094a1644c9b85ba463a483a32216254688bf16e2cc618cf2865345c8ab41425647d1926248c838d51d244c598cf26e4342168c911324324bf065a0e48c688b328633d050bf45c5b11119630c8b8aa97e18a465071663a48693715f2226782cd0d18a2fc678d532442c42d19222144cd95928645c8694d17e2cc918b90cb35c498ab415871c62324dcdb0e33747389491712948c859351a25042ad1119220e20e658d12262cc4da323a47185c9b623228665861a464ac4d899216354558db1c68289491711748c649350d7444859411d2186444658d11421044d92512a3a49ea3238c45cdb16b12356c32d2b27626432d0b1362166a8ab1b638d0561c15a858e90c9434958cf26e2ac32d130a135c41cbf0ab45c718db1430994ac918d522e2ac32d0b19e36c71a0a2d8749ba39c7f))
(br 115
(k 1 0 0x0)
(br 60
(k 6 16 0x21641c898cb1072fc8b88e9c650c9b8db1d21b68684ad8b26230c6b8b327a1ae918d3a0e2846da3216e48c48cc311736c478919ae24667861a8616e8591d17a38d050c33243a4dd)
(br 87
(br 109
(k 1 1 0x12b)
(br 30
(k 6 20 0x89aa62863188b99e27c508b714a41c2fd311ba17eb386bab61ae3b85590618644c5688314259882859a264d841cbf4ac136829372322e6858c915633c53d4326230c598e914e44c5f9961ba414e3)
(br 45
(k 7 20 0x23a4bcaf94122e47c989292222ac898dd1d222e928988b71424dc8297721641c59a321662ac6191748c20c2cd131d226e658c521a50c508c913b2fc26e65a5629e57c44cab1d230d0b22e21a6e84a2ce718232958a38de66ccb17e2ac89895a6e27c918558cb35c12c830cf2cc2cc9190b1d2618829c61d26e86ea2e308568a09962e4928b11d235c3e86a97e17e20d0714e17e6882fcd5284464c90c345c434dd11338c9d)
(k 8 28 0xb3186444678c916e2ac6e8e913b43444cd70ad1d241d0b0934ac2b2a092923e44c9894f24a61456537192464a18c31d229c3e8bf32c284829c617e2cc828dd1922dc9d90b1132ac8b8828bf15642cc308914a41c8294d2a62cc9b8cf32c44c889c6b7820c46a4650432cc91563a4224928ad16e41c74a32142718599230d541c528cf22e24c558e34142acb58d1375b710b22257c868cf17a314568d70f626c558e923e4945f91312b4dc44485a4619e5985f9c62a6538829a221a42c9d8e91c66185ca2e20a434a09ba308658cf1d235c538c31072fc3a4a512b4dc264b306b95632c5fa620fa264538e21aa2228c99238c2c4dd0bf1ba688928d517e23c388d10f62b4598a72849d))))
(br 109
(k 2 2 0x9b905)
(br 63
(br 30
(k 8 18 0x2528e84c55f48c68935282156888e919222632c6189b1d28c89593b15642d0512522244ce31171424d4aa88ba465048890b1d238c4347199221648c839131363a5190c32464ec5590b1c682b6e17e16642d231132acaa94326e3a44650d0cb11148c85a0a262508659922264148b9c61232ac5f86f2762844f93616644d2b6642ac828b913635c6791309b1965f8a0aa6186598858bf4ac314e30e3284444868cb3242cc889352be30c9790b15691b5620a434dd)
(br 45
(k 7 22 0x5b88313632c559131a22265f8a70cb17e9285fa2e22642c8b8bf1bc44c8594220a48c6590b06797e8986194a19e1ec8389f35c2aca196617e8b8c211d2cc859134ac4444accb3244442fccf0bf50c9d90b2821bc41507246324628a51d217e5c8d70c319626c4f90618a468d10b7216324539424e8869ba0ee45ce3)
(k 8 23 0x4d8ab1963447490d26e125474868d12fc354a11c616627c8b8ab21638c52a0a10632c558a722e34492833d132565f89185b97e2acb31c619638c8594218642c8b8e31bdb7083a0a50c858a51c62865f855a621669588ca2619e30c4c90b48c2ac5f93621630c598cb1426b8445052263a45693723248c418cb0cf234650890764bc26d070f6294289171c6378c22864dc8592925648c4348732433c9892318a41c48cc922e2945c8410bf26c4c4d71170cf2fc6aa262562ac8990b13228832c8317e35c4d8891f430c6b8de1963148391322e2648d14138c29c418991c46885387d18a4dc6b8c91a25093a20a434dd)))
(k 7 16 0x919311232229296121a504648e910710b32c898ad1d249441a3220e4ac4452322e42c55a0a17e2cc65891906434a08c91d2196204a09071d21c468a321ae41c5c8bf19e4d4379174141f0ab06b956918b91192fc618e9119434434c914145c5c4b09412224ec8ba0a2d8829c612642c5593518a1bc5c8b326238c538c9284434829071c62b474a6e1d2434dd)))))))))
(br 195
(br 96
(k 8 36 0x19e2e46894932e41c8e91f1ae5fcc593129e54c4394d57c5e8b31c64bc6192b16e22e6493718a3744a48895f41429a4189ea0a2ac468c93664449b9412625e46ea461ba48c7491d4d444c6ed3b20e2dc645230e2284bc8c91234c49b89b18a4acb09491c63a54316d046a0a9a9b639c2f24dd2307d44c538bf1ce32429d3520a2226193107b45c5953d1234a48f88b942081312a18a132c414919131ce958598e71364f45ea4a27a868db4641068c8b319e24a464a1156126658a0a0a45c4650d10d222254c90cb30c4dc434a124ab085e91d0fa44c5893b25e4a4e91ba39d0b)
(br 81
(k 8 35 0x4ec5b9072d626c858c523a1ec9791f1132345092b17a5b4538b91aa45c658a395329e56ca191f22e5cc4f8c516e5f82f4679492c22cc6893d2825f90713e21c5c8a516226c628b725e4ac85aaa222618a0a6e17e444e31134d47488591d222868659372463148592b32442c16e528838d12bc5996b23a678d723e11a6192b22e2e44447497a27a226c58c32fc444d499618a32cc908e99250a3222e2228c9b621a2cc4eca0a3e20e2952b2520d150c509112828c8ab0af0b9464db1194742768f90757c32c8892b35c46450a1638d051051d26e8e7)
(br 36
(br 87
(k 7 18 0x2ac8fa224bc2cd2b1d231483850d1719e2ac45d1f12f57ca082cd2b2868293712b41ccb1ba1aa56c9187495f33c6593716637513050996584648d7132192ac88c98a192388d515a20a948679623a50b1231ba718718cf1666d8e7)
(k 8 27 0x2f5112c24f49792b18a5545b90b22e504719370e3216839351b621636ca11d226e868538b91112944089b0cb2244685292a2b4628889a21a2d4859a4a22e508db46430c174b904d5345290d19e0ba558869624f42dc8d23a14a7186b97a8286199239c3a4dd0cf1861362cca188d18a4dcbf25642c508b7196262a089b9d2324172598a719216e618e919617e9584d5316a44752513614a50a3213623a649c61726d8498b318645c8e92919e48c858d70b113e8885e932216528919c62ad050e9374738fe17e57c475411b60cb47c8b92b2162ac6da0a21a4c4c911d20a718588ab23a2946b8e31664d4858c544c294618e314245c5591348c3166590d1ae4945c923216106748c515a14a2b4d10cb32430cbf0d744c9e8a11b68c8749ba39c8b))
(br 133
(k 6 25 0x24a4444c8a116e16e6287b2aa434978d50a53249d815e40b322853712f12548cab1614ac0a28c88141411148cd718a5e8869132c448d710cb161284aaa821ae948528cf13720c929073a4738dd)
(k 8 39 0x11348c9d9491724f4478d550c628b720e24c8b84d9c61ec9796b12f0c94c48d0b320e508919564accb96d1963a44ad0d088a4a2cca7953262584a695b1365245b92b15f45c718c527a5f88f9075cc2768f81fd11494bb96129226c628b71d22849e95328e4ac9790d55450c86a6e13116e8895529245c9e9251d24accb8e31369488993b16e6a4c495925254cad96b29a5f4978a118a5e4b092b26e48c74a6a15b38c9493b50445cdb08fa7648c47d492b226c8b8931563129589a9b623e948a19c62be8ea0a21a3a4dd1ce1ae113445353224f49493126e0cb222c591328e6259d1360cf4449895a50445d611131665048f11359c50d2512320e45c9f25628432cc9052931246958872be2f4949112dc7385c844a566d861867a26316839253a519)))))
(br 183
(br 115
(k 1 0 0x0)
(br 180
(br 96
(br 24
(k 8 31 0xa198f27636c718b32d641c9594921620ab092f0bf494bc88c9115544d48ca6e20a868869235342fc415194f42346d95a3a44c47492350465c8c88ca22294b893520a50474a3a12a2525c8829a25249b93129a23e6d9172163a4868a090d2842ac2ac8d1b62843ea3220a464929292b24353d0db14a534ad02ea3238c74a6a3224644651114a5c49a9052823a51d6dc2dc918cb1b638c5c9311ae29c6895517e628378ab2f4564b58a125e4dcaa87d2c250498888a1a31448d4d1114d4948ab1d222e1c45b8b91664dc558db4642fc4194d1aa9289b919256504748c320a8e89b91920a564868c54f42fc8c95a1565eb560e942c42d052864dc9d8a11aa2dc414c313736c7183451944c4646290b2264ac8394119e9183e8a721a47cdd92b23a16d44cd516e2acbc8e31664dcbf67c21a658e3324434dd)
(br 39
(k 6 19 0xab09b32c5991f16221652855a263545e8c312b35c42c6a94217a748e30b715627c5891f29a2ccbf119434434c910b374464db)
(k 8 24 0x2c45b92317e2542fcd515a2f435c8d19630c4444f8bf19e558e30e328438d17113434464db10b1d25349b92313230ca50bf37438cc9111216172918bd1aa30ca08ab1234ec62855a264dc41c6797e2268b85e9d238c38c8594226e5350d0e33242fcdd11936c1f10b25644c5594126e3549186896e31444c5892b2fc2dc4d8d541c2f4e91c621650889a1a21a6485f9ba2326d85622244c8392523a3a4868c91ba19e256828b724a2cc5ea321d217e89956252444918d526c44c6b8c317a3a4a09231ba8588f8ab22648c414d10d12dc4153b0d52fc0ca518b315a29d07142434648e910b375bd10517235c5e8d51a230ca086a97e16e355071234ec8b8e921a284648859bad58828b3a324749289196e354354bf1132824ac53a0e1868b8e921a284648859bacf8a08e9314324e311936c37)))
(br 231
(k 7 31 0x20e216898afa925046d85f941444246898db4c448d3d0af97e4f4a0a52216aa85ad132b635c678cb2764ac5c8e32f22ccb094918a27c9e92f26e42c838a150c749171554344344352b3244a48e95f4d448caa8b927a4d48592b12b5248e94111f36c948e34144a4829ba0cf50c444e924a2169490726e22291882a7a352988b91234742dca110536d19)
(br 81
(k 7 36 0x8892310e51c4f8a51562c4b693523a524b092b113464a6865a162e46285f9ae2dc444bd0bd47c4ecc310b45c4c5411c627a2ace91112aa5249496b22e35c5590b1613528c91d1aa38d0510512b47c91a5e1d21d28ca6e2561662e44da4635c5f8a11c632d0712b10532c414c34344dc4352b324414949ba232414db)
(br 100
(k 4 8 0x56495a1a0567194923a4a442cdd)
(br 21
(br 213
(k 7 24 0x22614344c8e8bd216919411074ac9a871a6e47c748539071434948f92b382644919371660e4628b927a4c450a3211144c749a2131216919862aa4650d11936c4646d90b2468b85b8c325e22265838a162c4a093b1b62ac71a0a21a3a4dd)
(br 110
(k 2 2 0x718e9)
(br 219
(k 6 21 0x15f0d150c629072da38cbc93d26a4dcb094911150444489a6222241ccb1b645c7490d11121650c749612622846da322924a448d2b27642ca08ab1b638d05)
(br 222
(br 60
(k 6 25 0x918ab1664bc9b8bd256314b08c31c6284859492824a49e9351134c46d891a2e3a4868718b31b642c58935156828888bf2623445b92b22e4145c91d14236d19)
(br 78
(k 6 16 0x464204ab20a36c468e31ae2c4a08e91192e4464d10db1aa5085597a26a4648e98a1aa444658e320a27c6b90716e2e42dcc3105434bf)
(k 8 21 0x44d1121a42c6185ca0a26436c74956216a088988d2169d89198a1d29a88892321a9889b0db216508958e929433c8b9052164c4508db4642c4a090d18a5c51d15f1565c45e96126e2c4a08a091148c6288ca6220a688c786aa2659c7192b1665f88888d15a4dc749251aa3155510d1c636ca12bc2465b888a0a2f45589196238ca086a94236c294898e31b6354748a711d504494b10a51c68286297a13e2f4719ae6384d83a99e3546ba6220a2ac918a11b65c82c4a18c523223c5997f44c6592b1362dc26d0721a33cbf06296e2c46d89525e354658a51563a4539860c8898d519e2f46b8e3142434859411b62269d85592321c35c71a0a45c42c9198618624a6a8db1f42845f9052e44147192b23a528a189197e4dc4690714238c629351114c46d8a0a2e3a4868678a52462cc618e31b62ac9aa0a17a44c858db17e3a5192bc3d)))
(br 60
(k 7 35 0x2fc8989919e2b4598bd1564dc8e9591232dcbc92f2564d4b68c512b41c8593d142584a49411134c45c8db11326a5052912345c7485fa1a23e48c5c8db17a42c8e8b126a2ad0510529416689874a165248690722e4145c91d14236d19)
(br 78
(k 6 19 0x2321563069191d33c434c31ae6bc53891a7638c508509af4dca08db0a11b69588c9052225e83548ca2623e8293b2ce27c47ca726e4348392b18a2f45c4e32825f8a19d22325056d)
(k 8 24 0xe30a14948894f1d229c6887d23e45caa90d1111564c46892b14236d190832e4618528b112a354838d117a2cc538ab41444c91905232344869072fc4144a8a51a21a25886b9421429e855aaa4342cc55a6e14a568718c52f4234354a11f42c4388d11425c8918c34c42cc91a262221aa8992b1c623c6586a95a5f8678b721a27c6d93645848d131ae4348c88d2821f442c6d9191ae509170cf3443546d8b14c442d0510b2466188c9131c6528828b720e284b912323e2f4b68b726a4bc9590b23a5049b907142222718db22e3a4868af87196e29ca08d10ca50c559354144146d8d117a44474a325787a17e2326589b1863a4414568c541c4150d1052644d48c8bf344234e31191c65088c89ea264ec829562322e51715b36c31)))))))
(br 99
(k 7 22 0x26c44d2317e2f4558b5abe50444d3b07d17e4789ea522464655514123248c5591a16235d3122e19e6884a8d5196445050db156618558bf1132cc5b8bd1234ecaf88994e50438c559ae45c444d11352324dca0a6213238d0510d1566185b8d51a22fc5e8cb1b630c7d06433c559371aa36c5e9410ab35c6190d11941450458a3a38c26cb708e96e354a10e91969d8658e31665f8f215f4444acd111e4bc6a89929445c32d051b641c599132e4434dd)
(k 8 20 0x8c89599622218a5597e2e46b937166246619410cb23235c619111aa82867a0e12544d3105ca328b85fa1a24a718858e9374464db0d70cf2ac598b721a1f44789f13226c44c718c348c2ac589714743546d95a19620a689131d2528749ba0c32fc598ab226254748cb08897e4d8829ae22620c5585129c35cad1131962f46194a24645c585191b64748689b17a314b90e93741922c42c4d84d9563a45b91d2824dc50c979ae38c6d8629860cb0cb2ad1320e38cbf0e323a35ca08b126a828829232323a4b68c522641cb910521a6e93a26e4648e90d17e38ca1)))))))
(br 60
(k 8 26 0x1c691831d2329a9293519e5046d8918d144422691a3e12542ca08e329e4d4b094962474892ada246948495230d541c2462d66a8cb19eaf8b326e898c51c64d4bf1311553227452314232c6293d1665e4b094925e4d48593711138c958e950c2fc67a1a45c444304e917e584bb8b323e23aa0892a0e2ee6b88386ba1650c1bc91a266789193534416e88a6223a56c14d4124695883a7a20e5090d11345c5c8db4642328591d27a47c4acd72864eca69172a62c4869711434444acd115f28642ca698638c4f4948a522230d2312b36c2953541445c9599220a434dd)
(br 30
(br 81
(k 7 29 0x85891a2615692820cd116e30c748e319635d111234a40468896d17a30c558b717224a989492c24f4628b326a2848e867a0e32c959371c65f867a1a256648918c945c1063a49195e4ac3a86523a35c598a718a1a25b8b90cf2fc5e97929258450cc93524c4344a11b68c8658ada464ac6a92f29a256868a199e196838ab13536c4649d90d42c5051d1ae38d051131c63a4dd)
(br 99
(k 8 24 0x16e48c48d0b20e284688b126e1a2678e90bf38c42cb30cf4346d8c312345c41c6a94d2222ac6d8e34142168c8bf20e2845995f11338c38c44cab48c33d0d0ab45c618598534cb42c618ab1c6828959b6d58588cf1132ac5f8899aa38c344718ab48c2ac6796619e868db1862468b8688839965346a91117e2ac6d8e3415c90a11612ac598d51963a4718898e31a21bcbf10729c33d0d1b630c2ad17059a1630c468d717e2ac6d8e3415b714126e4649886b97a354678b91193a432ce312517a38ca797e20e38ca70cf34433d0d11945c54cdb18625614a6594d1aa4445f8ab1b638d0573c42c508ab26e3a47186a8bd2fc35c83abe11135467a622e4465170bf4346d8c309d94a35c5c8ab18636c71a0a338858b71aa648dd)
(br 87
(k 8 20 0x47c898b6a4a314838e310b2dc44461a8623a9a8e90bf434434c91432462cc5c8bd1232dc64867a62584688a117e8c8959112e22c43d8bf246344498c31c62ad051192be24c5ca2e0bf4442352311f474629071c62165b85f92350c475351d2434434c91112823a4928d11422fd1911921a8b841ccb19e2466189315638d0573c3a4869ba14a1d2889071262cc4452323a2849a8ab0b59968b8c51ba17e2846a86a8d11723144c97920e9188726e37459a261625048e9112524948b91324630c74a161967189226e4acdb)
(k 7 22 0xa70de44c678cb1562348b8c31d216230d0d11949430cd11191662b46a8d111e41c30c5c9965f86599217e1965585397a2cc688c51722c42fcb70d12344445f98645c74867a1a162232a08810c344455a0a18664b9e0d54948b8c928444c749ba1962fc2c4c31ae2229888ca2618648c7b13717e414ab14216e2e5170d541c20e918e920a15a2fd1916e6786599221a6e8ce2624748892538c2e4db))))
(br 96
(br 48
(k 7 28 0x32c558b326a114288a50ea1944c89b91a4ec58867a462846a8c31c636c36c5592345c5e90d061a762326d90b1564745ea0a20a226888919c632c5997e1561565b8cb2462fc5c8b11aa2f4464d718628441c858c323a8285f9c6232474b30cb1c642d17119186868b691936db70a999e232828b71564ac6a8c317a216748e30a719e20c508bd1562cd13085a3238d17119186868479b6cf86590d166474618e3324414dd)
(br 109
(k 2 2 0x378c3)
(br 24
(k 8 31 0xb10c66786f11935c8387713e3145c8a513229c234d516e232958e908d32c5e90d1c613e38ca10a12cc264ab1862761a29190b186474868ab41448c949ba2463748c8ad45c21a658c32462fc719920ee1a22fd1316229c748bd16638c50859a0a324868dd0e335c2fc434c910533c8c99605d29c4c95619238ca08dd21a8b88f86591a35c9298629222e8c8ad24a3a46ea160e942c718dd1a232c898ab315b70ab12b324324bf2824149d93726a35c6e8b30bf1561bc6e91726a918929c622e374598e32dc48c434c91566186e98a1195048892f26a45c929052b24a4748dd42d9f)
(k 8 25 0x32c6789b24a4a46b8b31c6474444868dd2dc48c888cf26219e898bd1ae2cc649614644146e9191d24753513b1c63748f93214a2e4898dd45c2768292330c464a08ab246324828b71d23750b16d19e1a29193519620a9d89894e1aaa191d12538c4ec539432d6138688979963b89193e23a26d2b0a72e438cb30e31966b8374a32a64ec558e91c6434b711916e37432d3545c3248290d30c2845692320a324558e91ba85b6e2162646e98a216246234cf17a2c4508ab1aa2e48b8cb1863a48685b8d71864345e91d14a828e30b11660c66783e9c62e4828cb1564ac5389f2fc3a4dd0cb23238cc963448c899071662f4538c51863a49b88c9ae284648dd256222414539972da3149a93721a35c2c49a8dd26e2ac95a2659c4f8b32fc434d48bf2324ac508619924c46292532c4948891738d9f))))
(br 48
(k 8 29 0xcf1112fd1314242c47cb714a41c8b9371663246e885a0a23e3a4c30ab2562328290d19e23e948b30b226c7492517e658918bf142374929c61ae2225f88f96e2948391726e2cc648dd10b41447c749862a656c2850b26244ca18ab17e26c7499619626c6292516e71b6e07642c8391114a2f46a973256284828c519257c3a4b715618c9b83e97e29c688a99861dc30d1711915342c8994d1d247c8392b2622845f9962da2dce30c31322845f9352cdbd11f26e23cdb)
(br 155
(k 5 12 0xe31714748c8ad2563a492833d05434256829132c442ca1119196648db)
(br 81
(br 110
(k 2 2 0x718e9)
(br 24
(k 8 29 0x2764648590d19210548d2b1d21862351d11944c33d2513128430cd710538c44c4449287748c8289f26a324658d118638cbf0992ac464af8e328230c5592345c464db11119e48c8e8d51d24945c85b94222629c3e8cb1a25f89595615a5045ca2e35c2fce306f36c17e918c930c41ca190b15e33c658d52224ec47cc329a26a6d89e94a35c71a0ae482fd2320e294858cb2da2645392b18a2e4444bd1622dc464ab0bd2cc6b8a11d238c42cc31194342ac9d88ca461964390b13d2946b8e341446446471a0a48d171231c64ecc90ab36d8d12320a29e8590d11f4ec48cc92623a432d2b24a196508d70cb44c718679431a12825e96d16e27c6290d19641c648e314e30cbf12b132558a68cf1c62b51711936d9f)
(k 8 27 0x1232824c46891f2565f8899aa2dc504cb21641c2fcb3172216618a10cf45c464e921a2566485f9c636c504888db14238c7490d4ec132958cb14a11f344c315633c2850b0b936c71a0a1c64acd7029d11282474bf216284648e31d24340de678ab11a284658c914e45c5c8d746433caf865a1623e619231624d46b8e34146d93a1962fc7491d14e2329295f0de3142e47496e24a20c9b1ae256868495132ac2c491986284648e31412222ac919254bc4944c8ad18a3a461a162326d8509111b638c56a2e2224a44ad052762ac5894111920e4445586f18a918a19ae2268684452330c508c91c619230ca092324a978658c90a52dc748c342c324a98c31c62b5170ad36db71432225f4cb94123a2765b95f2163246293d1362229a88fa524c4508e91234944acab1c62aa44513046a2642c918772562ad1912b23238c9a8ad45c464db67c25)))
(k 8 23 0xa1996286858e924a4ac235731422ac5f895a6229432c5fa0e38c2345593b44c414869ba25642c838771c627c418959362cc4c8ab22e3246ea462566d8619192824c47188ca4641c41ca50b30bf48d130c334430c2cd2317e2ac8b8d133c3a4869ba1c6374c90d727644c598b914a234688c3192658a389597e17e9192f132504838b70de1a24689198645c7488ca1a0af20c5f817c712cc558c341448c829c6196354718ab226344a111d0cb464868c5324414869ba2464d44451911920c4c9410ca41c3784c91a17e619171d2232868a0911156828829c6232414689421962946199215a3a4dd6f42b11f36c9d)))))))))
(br 207
(br 115
(k 1 0 0x0)
(br 96
(br 60
(k 7 24 0xab07499e27c378c3196494478b722e8c8db1c62469d8a786f4ac48c888d52164dc718cb1b6838a19191b659c92a3e22297888a1a07b33c2dd1721a2c444ccb1664ac719372fc35c5b93d21a1941681947511e5c85893635446430cd717229c950b92949a861a162325e91d41442c6a93d1c64d4988ad1b6434a112b3243a4dd)
(br 180
(k 7 30 0xab1292fc589592623545c8c529211a828db1c64ac50888a3a4bc9b82347d1424144c92b14e838b6a8228236d6113720a8686287d07d355251051056746292526e5054d0afa0a50c6a8c524a4343ea7a15f60ca19052fa48c8389aada246a688294e5048307d14a36cad10d10d2347199223a748828e92f42fcdd)
(br 45
(br 36
(k 7 26 0x8e88ba324ac2cc7d1a22c49892924a354355131d20cb235110d15344ed0d0d51965f865897a0a2c45fa6e38c464db11706342c5f8e33244ac8988d25e4a4a68e92ac464868e91561949285d20a9e8cb8890d70be468b912a36c5893d0ab1d25285fae22b29184aa5e14a5089790b2b636c0886f0ea41c918d14144d08d20a5e88c8bd1b63a4539552b4434dd)
(k 8 30 0x49442d1928629c3793717a24c88885986354598ab1d238c6d871a764ac4452f0d547c1bc8f10b1aa508558e310648d171194344448b8d51c64acbf12328645c8892929a4349e888ab22528e8bd1b68287192b2164c4c904ca0a6e86b8c319e3145c8a724a45c6586f26e3545985b9422ac35d2b0ab3a44450d1c60cf44c8c8d516e2cc7192b2fc6d89e85c8ba4348c8db14a2324345f2fa09a8e8bd4144c4234528754ac9d8e3324292869ba18820d2318621630c95a324dc718e9119494234558ca106a6889a7a18635c588a716638c9e8e924a2fc2d1192163a4ad0ab1bc2fc7194236c2fc7188d10650491a2e2f436c8ca1a13b50c8590d1b6216a986ba461ae0b47510d474be8bd414434dd1431664749d865a16196618a51264d4918e332461))
(k 8 26 0x1922fc5c93d18a4d48ea461926589e986584559291c61c633c474bf1622f45592544c44d1713b504748438951662248888f0de4d4328510ea27c508c921a4ac558ad17a19e2f4648c319635a5091a8c8db08d21a11a8c9590ba2e42cc579b64a44353d1aa23e52886a3a2f5050bf3741340a292a4650448d110bf2b45e868891a3a4690d05ba1a6485e8c50de29c5996116e20c749251132fc958c919616e5084088d1312dd071b68c84ecc31b611a4d88f94a48c2557d12621a8e8bd4142fcdd06442c898cb1862165592f2764f48f92b1112c46a8e30ab3a42fc8ca4a1c62ac378e9144464a10839c630d3717a232868db12b27650c5b82fa3221a85885ace25ea9849a4621630c752fa21a8e8bd414464aa92f2764f422265a1a4145293524638cc910d37461))))
(br 81
(k 8 38 0x57c71252594b89072923444951d2c25fd1323e27cbf1622225b8688d519e5e4ac9492344956d26a246a092f2563148588e9422ac9b850d1130c748e315f26e868929b622632c6193b25615f2fd231b642d170af26e42c4a94126a4a4918c518621a9599214f44c958532fe51c9b96128213144495ace3a426c6788349435c9f14e216618c90bf18629cb70919132fcb390b14a4745c97945c4dc7490e2523453d0c928448d1f10b4344dcb998b19644492a0e26a6da3219150c5551119e2acb59472b25848b89585ba468c8db11122eb688ca7a246af86da1a2469b865a1621694886a3a1424352f088a4632cbe89b19e6b85b89ea325b4a189f2162646da0e38d0511320a3a4dd)
(br 51
(br 69
(k 7 20 0x558b31ae29c449132622e42247d10d11a4a88995a1a21c46d8b726c144689131d252868855a263a47196220a2ac1c4b90992f46887d15a1562f48d0ab31444c6589b18a27c718c32fc2be659132163a4a50d10ab44c718e92c4190c30cb41433cb72164d4628ab10521c898619a219644c6b91a20a42c7488d2c41f45588d10e8885f8d74c423c378bf26c3a4828ab2949d0e93744947194221a374c9)
(br 100
(k 4 8 0x21648c9d8dd26e4c4528d5)
(br 99
(k 8 23 0x11d0d742c5b850a82464618cf2262b6a789b0c327c26d3106f2e42848f0e31aa5f88c9111565288c86ba5e41c6a9111b638d050f41c65089b0b120c5e91311e2465f86f1b62ac4747b11215a6785594a12a29c5c8934c43144d9191062845e8bf1c66b8418ab30c4442047d1c645c4651308a3446191a1b6434888ab2261bc4c90b28245c1aa5090e162475050bd12f2ac568bf35c194569a217a38c658db1f44bc464ab30c2649484520e4645f8932824c4658d122e1bc7188c9864685595f13252ad20c871871a3a1665c8db0a14c448cab09320e42ca50b31c636c8712344c42c9789f30c47c6d90626e4144d8ad166478619131d22b4cf1111c62f4bf1e4414dd)
(k 8 26 0x1962fcb3126234508e315620a44c7b0e341c2c442d2317e2aca08b733c32c95a6219634474907294414598c32265c85b8718de0de538d126c23c6591f15a3445f88fa2244c6a8e90bf16e27c3da4a28432d170cb2864bca69174343550705f9aa9884690517e354a09071d23442accb16e6785092338c3d0b71961968f8659ae44c568989aa3442ace911321692865a2e26230d0d0d541c494568c31d22fc688cb33c48ce30e31aa5045f942b48718e93741aa4d90728221c5289f25e2f449859a3a2ac8592b21a4dc7486b93119e44c5045e94a4ac86891a0e2e5190d71563a4c30bf38c2dc7194221644c4393b13e24c7192345c33c5b91d1aa47c4c94d1a222e8885b8cb4342cc71a0e8287490b374790c526e464db))))
(br 36
(br 60
(k 7 27 0x5f8a18a148c9a929156504688588d144430c6592f20e504688a11c621c5c8a516e4ac9b9291b62ac5693d55474867a1a28224a2fd1111144c838b91a22b4508db4642342e46d84d9a232cb70ee1726a90b1564a4958559ae21a5886d91e14a6786b97a4742c4e34144346891714a5049b8a118a4ac718db172988529921d2414dd)
(k 8 32 0x4451f2324c4569252524745b850a0e4d474833c9d996868c51233742564d86b1a22e4378c51ae32c508ab1664dc6ea260c9444508d7156414465411623a50b11122e414a68cf20e2865995f26e13622261a4631448cdd0a1a221668c8e921a4dc6ea2628219653d2b13e45c568931863a50b16c20e918dd38c0f4958e336c1962f51127a6cc8f91d32e4bc959371c630c4949d95927a5e4a496125632c9793711a38d4318a434b693514242c434c912b1c68b850a8223a558e905fa464ac1668990642c4385291a2848ba3236c32c56c5552350c9592f20e21652885a9a3547189a9b62ad0510d20a6e85088f99616e26cbf1924bc41d2b1554949b8b30c548c5c8508bd35c2fc35d0b246618899c61c646486a2e1726d89d861a4624c558db0d14d433d0b1c61c68ba0a1d26e8b63f88b))
(br 60
(k 8 35 0x22e1aa38c8389310635c598cf2fe23d1328e56c9791f25642ca08929b624a12526231d131c6889891864aca091d18a0bd35d0b25e4a4354ab1112626793548c15f48c9893d2f25a4948a72ce51ca791f11e1051319615cb092f186504958c52922467188326e285551413a42dc9ba1a1023a4568a50e222650cb394f28e22648d1d22e2944391f4449b888ac21d2a0867a0e1113a489a621d2958529294f442ca11b68c88590d20e20e5b91f232232888e31b611a38d6d12311f4449d8e3256a1868a6a828529921d2414dd)
(br 110
(k 2 2 0x718e9)
(br 180
(br 24
(k 8 25 0x6593716e30c474b908d5542e4d50c31b66287197a17a2cc2e46516e2ac8e9411628289186a9425049889b25636c7d08895632c1d8e30a12cc6b8599364acbf11111148c42d612e27649b88291e4a427688aaa246629970e95044356d26a2224d48ea3213e3545b8db1729889290d2324c44c51322e3146b8a71725093a2461725f8629862dc509a223a6483f937192414a50ad111464948b918a4748693d2564dc5b9490952c4b89591c63a4354b09372162c5250a71114649ba6224a2fcd111120a5f44691726ea08b085f9aa38ca094220a4bcc912536caf)
(br 78
(br 12
(k 7 21 0x22e91859a320931946b94111a38d0526e1624186195622232c898a71364c4a09370d54ac5c889a0e2b46b97e22e38c558ee24632c718b721c5045f91e12330c748e327c314db11115a2165b8991aa41c6588b8f6226b68bd1d24bca099e21a294c9)
(br 30
(k 6 23 0x19641c59913216264528688f626a4185f9aa4ac2fcbd0c32c42f5370d52842fc678bd14a4989190d2ac74874a8230222e4351111a1442fcb10de5c455935282828529313244f49291138c414db)
(k 8 31 0x5b8ad1d22643893d0a63549188f0ca55468830c6a97e888345231c64387d10b35c2fd610d10a421a5fae220e48d411722be50c9590b2524745c94126a8286891f1d2588598cb1b6988658e91c6344a50a726a4644d8531963442646a91a1669e83918a2e5130b11aa504a10d510532cc910d1131c632cbf10236c9585f9361624185f88235c48d711132aab084acbf34445c618c49563a485a7617e33c718db1f41c69190e246a086197211148c9789b172474589412524d505067a264ac8b8cb18a21c9b8db1729888b8e31b6508869921a23a4648e329437159232494d090d16641c4649a96d21a4951109da0a2ad6115920c265490bd4dc435710bf344748898e9256355310e920aa08829c617e354718b90d529c688b32825086590518638cc913b36c5b)))
(br 30
(k 8 23 0x89889a4624a2468f9174448692f26e4ac32d0b1d208d33c618b917a45d190b316e355070a150416e5c8d517a2c4958ab414284e30a12326d8718e9142354a08b929442c9599222230c2f5191065c4a496126e1aa988511112c4434d105fa26498b30d5284196959925047486590d16250495885a0e354498ab4144145e9c61c64ecdb2bc59c4649b2be1aaa186a8bf49457d411c622e50841d231c64eca096e20e4353712b36c2f46d98a0d524a509172e250488a1610b2268890728630c6a94d21a38c8d10b324c7)
(k 8 27 0x1025e8ad1b630c4f9411a233c4c85f98a1131ec678de15644c7193548c2dc618cf1c65887194218635d0b11d20a30c4c8ab1425989594124621c9b8c51b69886889890520c468e31425286290d3242dc6191d0a7204b896116234441d372aa5046d8a11c623274844d230ca4652521a11244c839311662847188f136434bf0b72222647190d0e2534838d51628285090b324af08928633c509071b638c2fc6aa261b638d37049a264644d92b16e33c5594148c30c6ba161a22f49b91116212a5f8ad2262ac509660bf44c6d92b18a4a49a8b31ae98874919222234718a129423a27d811111c691850a5e504475970e35ac948d10c35549d85591f26c36d3115f23a5289bafe156a785097244c3543551117a5f89b8bf23c2accf14921657c9a91922236c71a0a638859110cb4ac989920c87f))))
(br 30
(k 8 31 0x9186785fa464651325e20c8b8889864ac9b8b091142c465411552ac7488c885a6e868658a532446456d4324629c6b92b10b41c5054d09b35505117141354649420d64149d9c622250c83899072314b69351422f4538498b34947188d21a2466192f12345c48cab0c34dc9590b1d2142a085b8c5186648678c311d20c3250b0bf26c4388991a2848ba3222242c6585997e24c3b9170cb4ac42cd515638d051fc414558c336c41c27ca11c63a46d8ab0e315642d110e345c36c509721c62ad290ab4344448e8d720e2e4869192fc17e65891a0e534ac88ca223546d8e341442c52992638858b31a22946790716e45c4191d0c530c558cb26e222a093521a21a648888bea8644c51d070cb2dcb09670bf494958a1464748919c62326d8598cb19e1aa8396727620e5288695621aa688390b2dc6d8e3414af)
(br 78
(k 6 16 0x8889ba0a42c748d720e19e26d130b721a8b87710b4ac648558929314645f8b9ab64349b895a0a10ebb8d1131284839962222bc4d8a524a44c479c623244491971262344508e32cc414db)
(br 12
(k 6 18 0x20e42d231b64a4558e90ab444bf94f2261868686d91e14230c5e8ab1b68c88391f22e354b595321a5b4958ab1964646d90b41444c7195b20e2cc4f97e15a2ac6d8c32823a48b99e2562fcc9)
(br 100
(k 5 13 0x25e33c8b9312222dc9d8c324638c4748c94a534474d5)
(br 48
(k 8 27 0x15b50c9d8a119e1068589320e26c3b9130a735c18d230ab18629c9f1c6196284719370ec2ad2b0c3106599170b336c196b99432264d48f8b727624c918d11862c45e88398a4945c8e90a1434415370ab19641cd710538c598958b736caf0e31b6292858a4a3a3a4889250e32165ac8b91f2562ac898d548c2acad12565c44d4313143433c48d111d24945091728636d1911f23a3a48991721648d350ab2f442c8c9411b66298e20a23e6186799617c33d3120e2cc628b71c64dcbf)
(k 8 23 0xee15615a918d52864690714e20c1bc5f0b71325088f936232284b914f44c4657f0a123c42c9f10723238c9194d22223c6a8db216828658ab16627cbf0d116636c619411d245ccf0cb0cf414839131622f45588e98a24c414b914e344414c310729a5f865a2e3a433d0d033ccb44c95a621234145096614e718479b65788f90b24628429cab09b44c32d3706338c38c898ee20a50c508e32cc32c92889a3225ea094f23e13e8388391359c30c8987620e9b8829c619e504828ee1065995e14a3544994d16248c838bd166958a0a2e1260fe558c313e2dc8b8e326e5f82dcaf36c31))))))))))))))
(br 213
(br 115
(k 1 0 0x0)
(br 60
(br 110
(k 3 6 0x1f50522642c7490d)
(br 100
(k 3 3 0xa729445cc3)
(k 8 30 0x4446189327a4d49792b17a4a4468ab1aa20e719310e32944d8b90c744c4794f19e21641d371961426d91712322657c444e32922e49e8afa2e2228389da3a23aa09291361969593718a5f8e910b11d44d0d0c108ba46888c523a22232d4712376450d1f1362947492b172434838b394324a89840874a3a9b8888e918235c5c8c525601446867a521d261a6222248c74a6a3022462cd1122645c869070b3294391071af62d610cb2462dc5c9372566885f9071965847490b50448c32d132d63a4a184d8c34d448d25045a26478a7a5615b30c86a3e23a838a62c22165594225244d3d0c336d191232564dca78b5a5e4ec16e91a0e434234e31560c65986187b18e4a47188fa462465b88326e21c8e86f2762345589e2566d84ac9ba9e252978c342c17a8c8db1c64bc50a6a04f4ac9e8a7a6e4a4888e323e4ec9b035d2347c9786ba0e38c4d8ab21a2e66d93e19642c6d91e25248c3448ea6e2c4868db33d05)))
(br 180
(br 96
(k 7 26 0x1434647152327638c6d891ad6262465290992ac4652b1055844ad4d1115044152f11310748c71aaa2329b8e91054344348c94207520c0e8bf18a2c46a94d49452442d2521a65cd793726a504628e914a4151d12520a4a48c90d18a9e83e8a511a36cad095a1a6486b97a21a414dd)
(br 51
(k 8 27 0x5c8919aa2f4a091715621c4651d0bf314414b106f1d2528559ae2464149912b20a2fcaf937196688658bf30c48c858870fa30c2dc6590d414a08ab26e1865f8598bf26c2acdb1c616632d130a71564448f92b136344569ae17248c6190b06597230c5ea0a2c4a08ab26e1865f886a621662fc9b10536c7184450b2564c4d70ab17e89832458828e937411a6a88e9c64c45294210547c8c9171d22325c90d08d41c898a19192fc504c511326c2f5370ab36c57c978cf13e50483a16226226918a50a54144154d0b72e4438829ae38c62852a8217e2ac9b0bd4dc6d871871a2e6186a8e328457c4152f19e5044f90742c1910d374c71111062ac9892f2861566b8a50d130c869171c6232898a1b2e4dc32c389110a21bc7490742c2225fada1566288b9051c644c68a6a23a30d410ab1ae174a689920e504588d121a3147191a2821bc688ab17e4d87185f9aa5085b8bf3746d93a262374c9)
(br 81
(br 110
(k 2 3 0x47c94905)
(br 100
(k 3 3 0x1862bc42d2b)
(br 24
(k 7 22 0x18633c6a8e922e56494882a2223e6d925262474a08a126e19e558a513735c718748ab44c41c8893b25642c629171422aca08d517a918659252da2f448d191ae2ac868b31364c44752b1aa4dc3551313738c474c512341cbf)
(br 78
(k 6 21 0x344cf1668c8d517236c5e8b714e30c8b88c8de1ae5594105ea4a2464ec92a2232c6a8d722638cbf1194342e29197d1c64aca08db21682886865a1636c748a717a9b8929411d2414b10cb1c642c5c8d726236ca1)
(k 8 25 0x11121626c958e911a1d25b859996314538b922e504508d51c62326d85591f30c5e90d1430b34646a8cf16e47462867a0e434b085b9365f8a689da22504b08d521632c839491115f46d8e3414294465131966bc958e917a4343151d24a2e42e4ab22e20e354a114e1562dc508db23ea792f161156a085091935c2328890b0ee1bca78bd1d229cc316b0b920e35c9aa4626c858d517a2ac6d8cb1c6828598db23c34445cc315a29a5c9131aa50498862a0e20ab089b0c31c68897e0c8858cb0ca2645b8e31d2232628889562e46d8d517a246a086d9232324d44791f18a344a111945c38ca70ab23e618a6a1a17235c57cd114e33c618be9962469d90d1aa2326d8ab17a38d0511f26e41c538b32da4745b88c97a17a958c515626c658a11aa38c355132fc3d)))))
(br 110
(k 2 2 0x4144bd0d)
(br 21
(br 100
(k 3 4 0x13120a38c43511)
(br 24
(k 8 22 0x11913619e8990b23a4ac234b11315c44ed6126e5047485fa1a2c2232888a52828285f88d0f64acd10cf1432fc9587b27642ca69072820bf44d230bf41430c414cb20e5c868891a4a5980f4d517a2c45f0ab2462e48389919e5b88294a1112fc58861ace414d71fc314929c611338c4dd2521a464a111117e57c92852a0a4ec7192b12522e2ac618c53224ac9a86f48c4c9370bf50459c748c324a988928e328435c898e31d25888284c9866895e1722dc678c5186494db)
(br 78
(k 7 25 0xb59862949a87b48c5c849a263146b92f20e26c5c4899964ac17e9196732e4bc9a9172be6a820d191232ad0b1074dc445411373a45548ca1a11a444e30cb17e38ca11b60e214a8893b20e5245c8b110b35ca08db1c64d505)
(k 8 23 0x4646890d18a41c568d514a3a42e4db1364ac354978bf20e5049b8db10e658529c61964acd70e31aa898719420c5464918a120a858558cb2164dc538bd166232618559625047485fa1a19e6885688fa465051711925e4446a90721a8289e9c621a38ca11192566d95e18644c6785fa2e41c658e90c343454c5593b4147185e98a36c44419661a3e1968b90723a1bca093b1563a4628629c64dc4c50d1b61623551322c4946d942156142598b11aa41c5b8cb27644c32ca52823a50b0643f8598b117a3544d86597e414414c325e1a29b8a1a1a17a95889a2e1962cd0b11d504314868e920a558829c61c642ca111936c30c4accb1665c4b08d12263a48686189499642ca4871414414b111d4dca089291326e4347495620a7187190b2844dc8c9b657859859a1632c5392b17a354748e31b61566189791153c2851f22e43438c5e8d52fc44483886a163549d8ab1b638d0531c3d))))
(br 24
(k 8 26 0x24633c658619661c64987714e4dc4451d16144c44c8313165c444ab0a70b94148710523c21c9286f5544c54113b0cf2ac9b05fa3e3a4b11251c64c4588ad35c45c6a9412324c46d8d714e2e4a10bf10748c958a13442ac2cd2314730c50ccb25e3a43a5410bf2268b889a6e25e8688b9054ac45ca10b31624bc6a8e92222ac9d9412262f50b1111427188c9b63f830d0d32438c508c920a528344c311a4ac858c520e5049d86892644c2945b8cf16244c8326e17e4d8659192ac748828ab1868688390538c504588559aa38ca116d2566d830d0d324af)
(br 78
(k 7 19 0x42ccb11944c9790719b3a46a8b70d54ac24a88aaa4eca08e31b622e38c6186b95620c2854323e4d52311723e22e6592b1ae23a898a1b2e222b68889c620e6297e1325548ca1a19621a959922522fa889491624eca08db1c64d505)
(br 30
(k 8 25 0x1192221c45e92315a2fc57cd518a2642f46a8991863148d10d5c42fcd12820b732c41d0b2462cc55a0a1d24145f96220a718718d524a264688b32844acc91972be6d85f88f91730c4d92f15632c9b8a6a1a14232c61a1622e958889923a4284e30e923aa08db0b72c25ac4d97d29a2161985ba223549d8ab1b638d051fc10b2851d10245c5f93516d444b895927a58494862a82196988e921a21a4f5050a114a33c5ea32136106679053442dc748bd2e454cdb08f9064ec558e911a50cc312b324c7)
(k 8 25 0x568cb1a21969586f10e4bc8393b1563a432cd7136314314e326e20a868559b617e4646aa261b65086590d32441c444d71d244c50a16132294508ad1d236c718b30db2e42b4d51233441869193731438c9b97a15635c71a5214286844c6aa222f49b8e32fc204448a513234458a0a13532c629925788884fa16354678e91c64bc44d1f0a545c8686a9114c4415411190b14dcd08e92225c4a08a547442ca090e17e414b911936c2ac4f8b317e3448b8cf23e504958b914a9185988d15629ca198617212691979061a0aa18ab10e186468829ae1ae989971234d436d372262862e4898c555432c718e92865286585fa5648c6288d15636c89a320e34146d9361c636ca10d718a4bc7491313e23c378a142c8b11721a584919292224c4439920c87f)))))))))
(br 30
(k 8 30 0x2b24a48f885a3a17e8894120e38c4c495a2e24a6d833c9bada624959652b265c8593523a4a5130af8af17a8899114a2c43448d17d4745597126e4ac508b92f24f42c5491115644dd131253144454119238c9893548c45c8597714a2cc5688b90b15a91845cbf11750c53d2911a3249aa2224651ca79536448f867a0e1029b888883906a0894a561929e826d432ce988858389925089bac22226d8cd9d28c82865b868a0e5c5231434446788709da3e6192912335497897a1a252464cb0cb27630c9312b5b42be9195b19630cd70cb29a445350a519e4ec9b0d720e534618b310748d0b10d2ac4ec5b4b936c71886a3a828958e31563a4dd)
(k 8 23 0x3a5132564942cc498ab2e22e463cd10bd3146193d2824c49a8e348c48c88a3e23e44d2922e2524ac8b9432be38c8e9372fc44c9d91f256234509174344348588b9c664862d85173344a18a71862868f87d0834ac62daf10b324af93d08d23a11a8894108d1bc3b91f2564945c85190620e598c948c2359b0469968b844ccb11750cbf10b23a4a46488fa2220e918558c349432d171131965f8a61ae2d62be85996434839132846da3229e24650d1f252474af91725e3364bc5f99614348d37091a32b589b99e12b2cc468cb13e35c6aa0e25653c478bf2c233cb59262ac4acdb12f22e718a18e326c25e959a129a48c61a1682897891a0a3a4dd)))))
(br 115
(k 1 0 0x0)
(br 110
(k 5 11 0x50cb09412464f49a9172622865e4b891723e4a4b088b21a828e3)
(br 130
(k 7 22 0x196a194926e26e619a129a4ec4ad5928223e8892918947447c9490d4bc4ac979ae2da29e8c935222558cf143222838c495b28615e6191709ba865f94d28e63c6a868a22286978ac91157c2fca6a6a23255888a52918b991727666ca79352be33cdb13d292474e3060949256658d71022c4a69712824a50b)
(br 140
(br 180
(k 6 19 0x4088583c9827052511a182a186094a1825e8ad0c8935204e908d3448693118941c33c5f8a3a465f49294f12357c53d1d12541c50c2dd2319e44d3144456c61ac228644d3d10b156508db)
(br 60
(k 7 18 0xcd90b08f5cc9b88b91d26a4c4cf027a562b685874926614a095628e4f88ba8622e8f8988be99e4dc9597e34e44d072be1262eecd89bb0a43433d0716e45c8708897e33c9b85297f41ca18858cf57c958a1a3e1721ad1748c50c749294f441c45cab2842e4db)
(br 45
(k 8 23 0x678d12462cc5283511e2b42eb0221628e2543a8d114a59c5388329e8994326a888889134c447433d1141c48d4111719250895ac228666ce90bea222f45c92b12934442d410cf2b474888a4a284325610c31262ac9591319e2f491a2e0fe584a08c90a14acbf12457c9187525642c9a9431261725b88d17a196618a707d1bc48cc90cb24a8b846a3e22e5085992b2fca31110a091a44ccf08330c9491d16632c9582895629c2d6858de286585170ab49433cbf1134f45e86599210d3244a942608db)
(k 8 22 0xaf1565e8c9256222989411d241c2242c8512c22acad04195a688b0972188a504a17e05633cab065a2259853a8217e838338de19e988598a219432c8d0cf1f420cd10a1996618659433249d1132223a4838650de2344ad4319235c434c317d32c20483a16518889b619236ca09420ce32c5392b21a2228b9a31a250498859a0e0564d8db26a0fe8f9610678fe5851306750c254e91842ac3a45ba1643442d6722e19e345131174ac254b31072fc2fcc913517d4a46499623a2fc628652862b45ea4a15620e5b8952846d9823124944d51114a1925085e96627a869411a219298865a0e20e51c9b99e584444db0a310626c46a263a43d))))
(k 8 43 0x11128224a979732ce47ccb93b29e50c42d5f06ba222ac469432e229cbc96932e5246a8c5256aa8afa524d4b696127a222988889c62e4658408a118a53cd797f25e50c5c95514a29cb68d12e25849e91f26a4c4a08bd1c69b8db15f11133c18a929562f457ce31aa4c49a9972da2bea196713747c6588f29e5851322e28e0306228a3172474aca465f43099728eb589314e32c8b88ba528996d29e2849e8d11c62524748d18654c32d3157c5b98b088a625e48e9614d448ca1a3e28683891ab650432d2b18a4dcbf1373a42b2859131b641cc496d16e50cb093122e4442c5554344749d94d12f444222a1a62294474c52824d4474e32464a4c9)))))))))))))),
(br 153
(br 133
(k 7 31 0x30ca535c588b722e2228e9a126a51c32d3f29e564a494319e48ca68a794d1962c4da8c51a22c24e9492aa50c5557d34e23c409234944748ca6e056a326b94918a45c6792329a50cacb8a12532c7b11d11a5c4a086ba322946497a13734e6b8cb2c21f4b28c92822dc52a561a2a9832cc324a948d52763a4828dd)
(br 109
(k 2 2 0x48c2e53b)
(br 113
(k 1 0 0x0)
(br 101
(k 7 24 0x1328693d25e29a9885ac5b93130d190c32542cca12c20ab464c911d3544754f0d544c568264468c31022dd0d33cac85b9053442628e8890ee23ca7913136628bba5614a838538a53a44748983a942464a68c34944142dd4121a4949488298645c23a61a323144485b9aa1dcb910d2324f483943142584ac949262494d7)
(k 8 29 0xab26a89867b16166bd85bab64ac4785595a23a6288ead65845288d1254bc2e4d52865048c91720e14e2c4e91920cf28627ca095f2cc5896117e35c648bd0b34743e8810d754c31c4a9611a2be859a523544696b4444753b04d8c54944451f1a2324839171aa4ec6e93d48c474869291aa4bca89111ba4ed051ce26226e8e9292b223a8984a9a246424a588590fa2244a8bd11a3d8a5151264649052e250c50d17282156b08e70688e74952f1054ec35c5856d1322f41652525e23a564b093119254c650fa4a43d96b16229c35c948e20a1a624e8b105d494d10d714e2ac54cbf29a4683d96b17e8f8688c5a325b868a768888290d354c3)))))
(br 69
(k 8 31 0x24a0270d2688c530c7385ca0a25639d0d12b2224a88892b46426e6193216e4951d0b92562988f08298629473a5e2461ce869262464756b0871725585f8529a25b45c8a118a24c8685314e4bc959374ec39cad1aa172314564c73a45dc8e8711325346288f15a33c929ae14948c4a92527a4148692b23224c6b96b276355071ba1ae0b9474b31ce41c6aab619e1862765289b2dc538a115a2cc7488e98a23a9a9250c946430c9d8d7166534c293719e1728689b1aa3a54332c2ae1ec478a720e53d2517b2fc54ce927a50c9d8cb1aa23a8687494a2628c8619ae4acad8dd1ce8988e86b89d0d713a6887d17a315252822b2959530d72b49d8a78929ae48c9d8ab4442ee97a0a4a46a8e91ba8581724da466d8e3)
(br 109
(k 5 24 0x2e4318ad2a657c6a9551615445994d28e524468e321a5ec4394f0a0a769192526e4d488919)
(br 113
(k 1 0 0x0)
(br 177
(br 63
(k 7 39 0x17a48cbf1d254c2e86915a534a192f22220ca08dd20a2548b84b1aa1bc4689912b1a2528c918a2c444cb90bf53c414558c921c3149f14e23e1729596e4ec2ad0b0cf26e23c5393b21a246899ae286314688a1a224dc6a91721a14e979191561ae859860934ec898b70ab2e41f4b318a2b48c874a162343548e9412322cc55897a0a156859861562ccc91ae658e7)
(br 99
(br 133
(k 5 22 0x494a485f19e54ca393f14a344629412223545b91725232c8c852a3a4ec618dd)
(br 137
(k 4 11 0x12509b41c7495b27a434a192b0e9464658e7)
(br 169
(k 3 4 0x11113b30c8c8e9)
(br 45
(k 6 30 0xd74c4a68cf17a494528a11922e447d051aa4345694f1662fc739171ba41c8e8ab2521ae41c558dd48c35c73a32246ad8c51961664948c9171ce3552b)
(k 8 38 0x20a2cc5c882a5632c4aca510535c30c6ba2216e2cd1d033d075ec6895f16e37462a461e830c9894f4445e88f08e1bc5088d0fa2dc8295b27a4dc678b915a2fc648d509b41c7391718a32c9491d1ba3a42350d09b1ce8c85991924a45c418e71aa958921964748895b0c348c35cab18a3742e4e921a1568c88c8e70cb4146aa563086192516e16626d2b2b63142946a99621a4651d1434441564d8c51ba23523037a224744150724a166918ab1ba3a426d0d09b464324738cb24a45c6aa56248255110bf4144989aa462ac6e8e921a15632d1909b17232d2b18423e6185ba4a23e8291d072234628ab11d3a486832c7b464314658e723245c928d54ac7909b14a35c9d94325639c46847cb732c4188e13632c6a9171c41f14327623ca793729a24c50c919ae4bc6a8ad2b6474838bf11d32c444ab18a37474865a1a4642e45592523245c738d54ac37)))))
(br 45
(k 7 26 0x33c4c85723221c5887b276234858928992f4628838b910e3749d96e0b333c748b71721445295622241c2643e9d2a08314e927c6a85599245c5fcb59612a6414a6889a0e50c9d9411ae5f84988399e3784d93510e4142ccd711a2dc5f8c527642cd111d29c1569891729e524858b92521a20f691a4a3229e888a0a2fc8685f9aa2769b888a32276a998639c2cc749251324d43a51d0b72342ad0b2321666289899219e568a79132fc33cc30d529ccb)
(k 8 29 0x1722fc41d2b1252464d8929ae1bc50d050e94449d84d8931d2858d51921662224d9a245c2fc6b94e2dc3444a52517e53c829190d742c869371aa2ccc31ce1361361f43b88f17e53c94a0a19e8e8d50b72e462895a1617274885a3229c47c8c88fa3a494c313123a6499624a33c9b94326247c8c8a120e37447513033d1d44cbf1d217e6285f9063545c8d114a3244389f14e2625b84a49b2464d45f8ada8654c26d8b0e225295886a0a2e4474b705fa3a628c92cc59c6b867a86246928ab22e42c5ad191313549b90d0d74bc4355330c23a5b90b10b1dc898cf26e20a43543113286598a193b0c54349491921635d3f0828c24d42888f1a22fc6a85296e2e46287126229ca894f1924a4899252329599639c37))))
(br 189
(br 63
(k 8 18 0x6790b16224a5f8b704ea464ac868ab18a324538b717242cb30ab1ae8c8a18a18cf434524d71aa464899861061869d92b17e4d45689b156464648e924a42c414d732c4c4898cf0d142c434ab125584a0898a22156748558bf4643546785597235c6499628653467831a7645c5c95314a48c26d131133546490530dbd10d24637489889a0e50c888559d22522fd1911921a48c89894a2e27c4d9051922ac8598620a33c4ed1d23256ca18e924a42c6b996c08e7)
(br 99
(br 192
(k 7 25 0x50cd70c34c45c93d1ce45c959052c223a9b86191a1925f9530e7464948d511147c50ce91ba12b2cc738d52768687398a13b2dc6a91932c32c928e92863148c8e744c49435d6d2a645ca389aa3a30c5b465a6e4a44dd3b18a3750b)
(br 12
(k 7 22 0x2e426c5ca462566b8ad8b722e1bc4688f13e2f45296b1262ac3593718c2cd530e74642ad3b0888ab274528bd12a2e4444d71324a4a796b1435049b8a72a64646a98614a2765b8d5232658928e91254d4a18c513646473a261ae504af96b22e33cb994928e5345dcc323a23a9192927654c6a86ba223750b)
(br 207
(k 8 27 0x1663442cd0b18a47c988c919e4ec558ad1ce2dc6e90d09b44c35d0511341c42ccb11d35474895885a4a30ca7885a764649894309944c4c50728235450c858d523244ccb1d21e86490b1ce4145595316e30c6a8828d523244ccb1d23089d849a262cc4ec9b0e74ac5b953246414464749561aa4148399613632c528c311a3747b0b315a32c6e95316e3550b0c30aca5e598cf10654c899431ba196988d511341c3448392548c2e4e90f423a659232861ae9895324a4642b4839251968989b923186374a98d542c2e4e91841668290d18632ca191910724a32d1313724630ca98d542c44ce91e41f0cb0e74ac4386b9564ec354c32a618647455a46232494658e91ce898958cb42c5b07b1662ac8f92b11d24a4984ed1318c4ad2308e26c658e708396632d050cb2465b89592323a23a39d2519654c6aa1633850cd711930c9491f2624ed11)
(br 222
(br 51
(k 8 20 0x4ac5c8ab196294318871ae264494c318a1968e830c7b4441ae9291f20e3752311954c41c748e719635513092911246284589ae3146a8cb1ba85824a6193632c74859a1a2b65b9190cf1269588f1ce276b58658c32463187498a232a989a89b14a464628e744c23a534889ae3146a8cb1ba858560a1a226196b1ba47c51c61a46246ad86b1961052cc738d54aca988c9251d239c65a261ae4dc95a1626a39c5e8ab3145b0b31962dc32c9b0cf30c30d110d720e4ac5f8ab48c50c959231ce23874962061afe4dca3a862c4ad8bf15648c630d7196354678e2232a989a89b14a464628e744c35c17d2b26e354658dd42c1f)
(br 45
(k 6 12 0xc31ce3a4828cb1ae1968e82dc52a868888890523a24a618dd48ca9832d1d1d254c628a523239d1309318632d0b)
(k 8 21 0x1ce2e48f90515656c9496b0b94ac6586194a35c32d1d0529868882ccd7156918a1aa62e24c4868e92c23748c8e744c30c4dcb3246564678dd42c39c5c91f20a2acad9292d6262958cb1072946b874a3a0b730d110b71312224d96b18a45c378931ba4ec948929869188391954c494a18c523239d1308c92535c9d8c31ba8587a1662e43544698632c528829ae1968e89da2217230d2311954c4349a94318a46473a2624a564a9929222354658dd42c50c738cb1d2196828c50c347430d1107b1869188caa60bd474748a518a464738b144c2cc4954d222354658dd42c3d1190b3262958cb14a35c30d1109b4742ac958c348c4655311d1d2464628e744c26e494d727630c948dd42c7907c2cc2cccb1d239c4ad0514344450d6b0d72ac3449286b9869186191954c494658e923239d1311d11d5648c96127654c6a86ba224a4628dd42c2b)))
(k 7 21 0xa7a0a474b59431aa494748a1a221362ac7b09b2b651c5596d26a1ac9b8c6246a9895a3221a9d85b92521a45c4a8b90e25cca396b09919e584a48bd20a4749490d28e4d8a1a7629c9b953232354c30839432dc6a91932c3a4ac90d25246473a261265248e89298648c9498327654c6a897a223750b)))))
(br 51
(k 7 31 0x919171aa4945c8c91252fc4f8a716e27a4dc9595323227c538a507647c9488f20e3a44653109b2e4174c519223a5b8bf14344cb30b319e868345050b31f45691317e12b2dcb918a1132949b0b724aa1835d0b26e4ac688bf14e5acb985f11241ca189b2264c5191926586b92328251c5292f29a2246289b13e1ecb58bf1722de9884da8629c8b8b71234a44753b27a54c8284c53b43455c55d2544c44ccf1aa618e7)
(br 33
(k 8 29 0x2326b86b98633c948b926226cad8a727a2fc9d90523e44c6a9072863742cc559d225e8689a89b23249485a5639c4748690b25632433c59a0a232b589d92b5342e5070cf21aa1885ab6172748618b94944ac9b32c2cc35cab17e3246a8cf21a4144d88c8d717226c568c51926588596e16e8885f8445252ad231ce1ae4ec948a52d633ca9892a4645c5f8b912344c6a986de832d2b18a2f46495b1ba50c8f93526223c899072323548b91d11330ca9855a461054dc8ca162b4246618cb1664c5250b315633ce910b16623c55a2239d9f05c9d214e6187494a35c2cd0522239c30cb70b312530c5b91110223c948e91ba3550b0cb16630c9b10b1254dc9491125e4c4868e91aa41c8fa3a1ce30d530cf1aa3a48c9251ce8989592926223a898dd1ce3548f90748d81)
(k 7 29 0x19e51c55867a463744188d1263149595322e19e5f895a0a1569d8678ae17a3783e9aa0a52ccb112327c24d0b10e32448c8596e16e4146b8d517e464b90b729c50c50cc5a624a49e8a7192414a991708ba868691911942c9b8cf1aa1aa8998639c4642dc528c950c8991d0ab1aa74820d2b414cb)))))
(br 201
(br 33
(k 8 23 0x131186474b092924a3148888e92f35c5f82b4bf48c26d5b1664644948e8e921a3142cd3116229d131592222cc8caa622e44c9792350c738196688c52b633d3b156186918dd20e2ccb70cb23a494589612461ae5693b28654c464b7222156748d51ba8584d90524a4748892317a14e1a29d98623a598979250b33a4c512b18a474d7061a268c88b91325e48d431ce11f4ec4d861a465b832d3724a584948ad27626ea188c96e23aa99111aa3a46ea160c8a98c515650c958d719e4144149b2524d4889230cb30c4144d4c32269d8e714f1862cc8b9110c348cb713718654cb09112524ec6a8e91ba85b3e0d7494898559d231444cbf2c229a958c917220e828d525220a8684dc89a4a4a48290d232618748d720a584b58a72561d29d859a1a50c2cd131aa1865f86a9050fe4acb915a658e710521a3748892f2322fcad9072862ac4bd0b2dd81)
(br 99
(k 8 17 0x4c98626c4454318a156919191661aa5244750d25246473a2628648d530c328648c7b1072dc4d4828b32a6464648e72469588e9412b24a45052b2761ae619232223750b0b70d54ac438d70a61ae39cb32865ac354c313b4444ecab0c324a918ac90d25246473a261ae4145ad1d2524ec6186ba223750b0642b632cb92864ecb588713b30c6b865a3a27655830d3b44426d23125081474949191ce8986b8589414749d8c320a1ae888dd42dbd15b15a4c48b8d50d532c929191ce3a450d110bf4744ecab0ab1369189a90d25246473a262b24448c9350b3344628cb276414948dd42d81)
(br 63
(k 8 20 0x748c91722265f8d70b91561ae958c92165986ba1a16e2865c8c515a464468c921635ccb1232be50c6a8cb0d726432c510de3244685998a54c4ecb723224a85853a5e6184d8c917e35c2ac44d2b216324b30ad1562e46b85111a324cb1230cb1563555f26a294344992a6276978c911a1666286596e2268c86ba1661b7a13749485889a0e2b4978d5252444474e909b4342dc599131562e46b99619623a8993b21a5ac918599722944445c9aa54c32c8596e14e97986c08e7)
(br 39
(k 8 29 0x1231192225f89f14e4ac6489316e2e656c8c86ba162dc958a7a0a444648bf11e5982acb3434414678711aa42c628c90b32dc4a4ad32c50c45d3b24623462868a5e2dca991908742cc310b26a4943889f14224a6796b276354648bd0cb2e4a99432c24ac588b70cb09b33c6ba1a0b732c6793523a4a4b88dd4148886ba4616645c929112fc2fc6591121635c8c8b718a48cd113b29e32c32d430ab44ca98d71661968586a94a2e4c36f4474898859ae324958d51312dc44c6b8c51922e46a85996e2b4cb12b2169a867a8620a4749291922e2acbf12944422655a461564344751324654c8c90b2522e452986c08e7)
(k 8 23 0x3246b90b16e18a2e433cd72562dc648bf28623cb30ab43409335d0b27644c4d8b71aa61842c828e920e534a1857294294b924a1ae868bf1921724985590b23c1f4950a52b430c829366585585599e24c4d8b70b726235c898cf17e4346488f2cc17e9194316e1ae858d530c2c25286b94229c7492521a3444988b95a2543145b8a52e44d9960c8558bf12626c5b8a78ada3a23a8591311e598a08d723a434929311192e43247d28626ccb11d1ae21a9d8b72d654c918b912344c6a986de8558bf12626c5b88e8499ae44c5c88f2cc2cd0d125102102889291722dc868d530c294858b715a434928d12261f4618b912a1862e4c510526ca1996c08e7)))))
(k 8 25 0x9192b26220c898cf2a64a48b8559d241c6e8749a23546488e9721ba5b9050b726e4bcb995323e246ad8c509b3a4445430e94a48c883a0a14f4152b1925988985999e8686a8b329c4948e9070933545694119245c829112fc7386891111723e5f99b31651cb3937292474344992fe53450d2f11126c434b30d135c6283da4a27655891a162868c89193f286234738a544cc3161098a3a4a49bb1647c1869fb0628eb59072ee53c4195b282534979430e945c4952b052a32264a092916626c8e96e28664897a0a1868588994335ccb)))))))),
(br 115
(k 1 0 0x0)
(br 110
(k 5 14 0x26e42c3e9132865b4a490525e27a9183e9c62b4a08e9)
(br 130
(k 8 32 0x31c659661f453cad8ab16223294986544a0a5e1729d88ca7e26c5f88f93d1826a8a0a6e27a8b84d99e2a25254d13b36c4bc8c935282284ca8d52d68585994d48c4a4a48db27648c86aae14f18227c9f86194e17c305772461a44d853929196665570c151c32c8146419e6597e2c4d094d0a68c95ac6789f1462f45891f1322843292f29ea885c4cb4dc4a4d51191723e8734cb1665b5411515e51d02852f08bb6220c5191f0a230cbc83b166674aa9961824989ba7e58c3e86188d3451919e1729194d1534eca508c90d15b45cc326e42c6d85cb2633d4311d38c45d5908c98214132c5fad64d4aa93d2f21726a94329a52453d5919e2c4688db4ac16ea785b92f2b221d3b1c68386f42fd5130ca18b6a6a5043448732a644a695920e36d11)
(br 140
(br 109
(k 1 0 0x0)
(br 97
(br 137
(k 6 23 0x4745f18e4a4ad84fd0b53c5c89497e24a55894a6226224a9fac217e3796b0cc8b216cb296b09d2fc2687b0631f45fc890ca234438811a25cc1ed2912a252988d71821bd11)
(k 8 31 0x1441c5531d217cbe8b30fa6a4ca96d2c21962dcb094a17e2b84e8ca08d2fcab05f43e85f28e59ca195124a24cbb8a74446597e4489509530414a8bac631c2cc4f8392be29c519632c21c45b94312a1968b92f434324558952e61562cd0d112554528cb53c1568e86918258c5297a0bd0d25f9630ea2949b04689d07b5051726a27ede9852ee324d4961166102b587d0c94c4aa94f314063274ab91f1365ac9f935182888872520ee528949025f4638638f21a4b68c1a8251c978752be6886083194a14a4d91f07127c4987d1463446289d2be2fca18cb35c3448e8651ae4a4638c548c9b86584d93735ca78b096e1668683c8ca166628528de25432ca30528f2444bd13f14a11a35ccb146304ab07732474a1615614a2085290226c5e9512ea5acb09431a253c92923166304b9))
(k 8 34 0xb34744fd412c22b44a89d42c448c111a6584b0b326c3490d0608d72266589527a2b45986921a22c8f25e558a72b641c9189f22206095b12643a3a4446b90716629c4d84d93e20c2f88f23e53cc70fa2fc44c474479ae2b45288898e4aca192f08895644c4785b0a24fc1e4ad42c1ec8d11328c608a712f3147488992326e8385fa2e5e865a6234419619610e55a2e8e96128658c9794f24a1f49191104da1629c5e90d14258cb315a15a689072dc12f1533051725247c449231668e89f26e584a18c729e41c888bf32405f32c56aae584a192f2c63044d8d729e44c448b324a41cb9)))
(k 8 36 0x16e204cf1621445c8a1434bf15a4f4a4961032d51252869aa2fa688d715147c4a44dcbf1a22c45b8a52b25245691f234a088692b45c098a3aaf8cf2fc7104dcbf30cc528611d44cbd02e4659251942589929e314568d12aeaf8d717a564a493d23e45cad8a52c25353b0ab38c434688bd32a35ca493d2562e4989252a62345b96d18a50c8faaa23a748a09b62829a819eac844986554b888d1aa2f4629612925053713709294132c898932ac5e92916e354a8a3a3442ace932a1f45293b26a85886a0e4bc22e7192b32407d0d72aca9abe1ae30cd12fc5f4bd0869252fcb710e294718c920e2b4748db2168880d11425cd0b18aaca4a3246a9552b62949d8e323e4c435d0717e1ae24a8f8d52a656c5b89532a504534a99a219e57ca08d50792fd310d72944c5070b732435d0b2a288898a7a1ae9a861a2e22e5c842cd14a523))))),
(br 115
(k 1 0 0x0)
(br 81
(k 8 36 0x2a28f90d032c88a262ac4c9492d6534598bd18aaf90b1625445b91f2568e80de88a2642d350c73a442d4127a38c4446593d21a42d070b936c2b45fa524bc30cc9061a22688618aba2636c74a2e0c3444a189918a2dca692b21a5b4588b925e41c44d1d12945c718db4940fa2dc44d5149457d490b936cac892a7a50457d371115ac6252b11f4a49794311142c64a461132fc2fca192332a2dcb591f10e4dcb69290ab58c858c5282474979862b41a24a4c332c32ca51132e450d0d0bd41c42cb310b4ac14a658b7222284838b30692fcc911d1134441bcc94c444c889ae36d1908ca3a4d4a092927a4346b93725e29cb685f9432cc2049bab245c4ad5b12354ca789791f1ae9d895956282434d513b25245c91959166888a0888a766d86da0e23a71861a1682889891a0a38cdd)
(br 177
(br 63
(br 109
(k 2 2 0x4942e523)
(br 30
(k 6 16 0x4dc9591f0cda6e899172165549191112b1368c86590b22245cc91ba1a242d051131966b88288ba864bc649531564dc6a8cb2163a4c30a10c34c4e3)
(k 8 31 0xbf26e9190d222106a195b20e21a658e910538c4d44d4a12b64444751924638d130bf19e32d2b0cf0cb30d0b11d1d217e8691723242c42cb71234443a48d12b216648a790b414324e310521a48c4650b25e54c888e91c66186e1aa4ec898ad14248c59859a0a2165888d0cb324284ab1132464388992f15648c8b8892e4166838d1294494e912314e2ac74a2220a718922222fca085ba32172345051aa22683891a161567488591917e658658a5324414e318423467882a2220c718cb35c434dd09d9aa4f44d9b53225ccc597d2c25645991f2aa4dc919111a250c959292161427489ba1a0cb42c888ad20e4c4495134646b88e9c611f48cac94f3764dc979070c34ec4bd2b13d38ccd90b414434dd07c156465130899aa5f92b28223a1d2a09593ae41cafa161a28888fa762766488c8c91865288e8c32e444d2311135c45ce311920e4bc3444ca3e38c8b91124642d051053745b)))
(br 99
(br 109
(k 1 0 0x0)
(br 113
(k 2 2 0x28505)
(br 45
(k 5 15 0x11926e4c4928c509a986888dd25641ca18e90c343451c9b8dd246898899960c6294898c31923750b)
(br 15
(k 5 12 0x17e2468c8a4919414958d51d24dc325070c54344ac9b8dd2468988392932c474619431923750b)
(br 27
(k 8 24 0x23244c4bd2316e2349b8a12863544dce920e2fc48c6b88ca5642d0519237430c9b9051ae44c35c8891348c414b903e9aa5f8c910d375ab0ab1314447488314243426cbf11921a41c9590b41432c5fa4a32442cdd67c44c9b8a124630c8b891a0a3a44348297220a5f8659232266b8c91bac088390d2824448c89da0a246618d719237448c8997e26e23e9191317e4ac6289196e324a18dd1232568c85b99622637461a16de86191318a37456d0516e50c4d9190b74ac2dccb08f19626c61a16d5885855a5644c8e9071661865b88ca462b42b4828ab4446a89b9963a420d2567c34447d231432cc538ad18a53c899371423548b8284b32468e9291d21d265855a621aa5f88292b1365c8c91bac087a2c20f68894318a45c5f8c91aa37483855aa64ec7485fa1a32c4746e8c342c79)
(k 8 19 0x20a21a61883a2642c6a8e910b344a18558b31d21bca112321614e618b916650c6a8e90e9232898c226e658309ba3244143151d1ae2e4bf08c913444838d52523a46e8598c34144150d19623a37461a162264dc8c8d51863a46b93b10b41442ccb192374354bf1847901a20a5649893b252226558c31ae37474859a321d26586e8bd20a30cb915b2563a4868dd23225682849a7624645ca18e930c4a4cb11d1ba30d0b6f44348594320e44c9886196e29a918388952628888c95a354354cb1d21864dc5fa4acf8444c32622e4659070cf284559171d24dc8689190b414648dd0b31565fb262461968c8c31564dc8688997e22650cd711921621a55a0a324434dd6043d))))))
(br 109
(k 2 3 0x24a48d3b)
(br 45
(k 7 16 0x67a5642c23a9ba264442ad1916e4ec2dd230b70b72f4b912335c42c599923745044c8dd0de54c9d9351aa45c869111a242d0513523a2768f8a4a46564a08a1a6210548d2910d35450d3721609542caf93723e658b5aa63a4c3117192374e3)
(br 27
(br 60
(k 6 14 0x11723a4648592324a24a74874a2223a648889ae37448c5b94327642d0511724628688937216354658e930c47483925226374e3)
(br 30
(k 8 18 0x9b95f28248c889190b33246b8dd0ab2168286b90521a42cc312520a1c4e31411134348b90b1ae48c8886b923464648dd12b216828a691128617ead8889561a2858c92a632c7498626e374e36f4434949172be20ea090b24616e32d191194442fcd710b3246e859a0a22250c9790b1963a4c30a526e374e36ac42c26ccf2322dc42d050cf3a444c74a2211148c508a71966b88c8831969289788ca464349b9532764947498620a374e367c4dc4dd0d11357c41d4121648c2e465a322328886590b2222acc911135c6e85590b41444491868a1656494931282192659371d26186e8c938d81)
(k 7 19 0x17e16e59883a5644c1f48e8a51d26782e4631bc226678f61569d86e93e4d42b46e8e942c48c858dd21a44c831130e91ba414cf21c5389191324a4349d8c535c4642dd0511750c4353715b42c6492f1d2618b093111e4a45850d2aa4947499620a374e309ba2648c8b91916e42c294c91ba1ae2dc85a0a20a21a9d888a862468b86f25e22e558a1a16324a98e930c2828c9370d541c30cc932c2ac648dd38c1f)))
(k 7 14 0x10721620e749111ae26e8688ba323246e885855a4682886891a0a42c9b8e916629cc31051ba44ce30539361ba5590b1d24645b88f92326e3a4c31192464452510d23228e5f8c3156216648d732c5cc9b8dd38c1f11920a48c464cb216196465131c632438cdd0bd16635cbf10b22238c748b317e618598c316e2b4748cb2e479))))))
(br 45
(k 8 30 0x2167490722223a8988890b4644755f16e2169d889a46246828db06da0a44c748598db504414bf2624a44dd0d159344b91232162acc9189246414e31052322468894314f42c42ccb27a22e989590a1a3245c2fd1117f48d1312338c978e930c232918ab12544cad89b1c641c1ed2b1966b8a685ba52414dd0c70e92ac958bf16617e9d9432460a997f475372222568c85f27645c4748ca1621a468b10cb22247c9291721c91a2638c474838e34146d88f9592261052cc748cb4742dc828ac9b64185ba621565f895a522260fa82a1a2b26897225248c9d90b14338cc91112be2ac918d11720b94350525e2cc9b9192fe2b6a195921621a658e316105cd19494cb126564588a523e2648695319e554a1862d194446a89aa6e1bc4648311923485923276898e930c41448d11286156898a0a6e111166304a1a2641467afe1564789da0e26e718cb35c44c828e9375db)
(br 15
(k 1 0 0x0)
(br 201
(br 33
(k 7 21 0x32c8e91318a2f4588869131232ac9b8e930c2dc91aa621c5288c86898621c5e8e9204464558bf23c4dc4452322632c509ae0c32fc50a621962947489b20e2f4d511923a23a83891a26494568e90d520a8697213b1f4438629862acc911720a7187190d3742465c8ab36c444868a1a0a494918dd10522e718678dd44c4ac65a321ae4c4649112fc464918d726e354749051c63245f98619630c748d516e2c432d432e42e48c90536c79)
(br 60
(br 109
(k 2 2 0x494b9)
(br 39
(k 8 24 0x839c63a46790d0cf44c6e889861956434a79072b632cbf0c31722945e88f15a41c978932ee53c5b9534642268c9ae26e46486ada11930cb30dd11732c6792325ea18869191ba3a50b13112344457cad97325e24c91a7632c749071ba414a98b7113186718d70b7059956618cb12623c8690725e4a482a3224ab6886865a3237474a1623226cb90cb19e48c9790b1baa1b7a226156888e916e38c8289da0e226868679ba2462e44996b2b62945e8b72a68c88993b1c632cd70c317e4dc8390d19e324828b72e65aca989b2cc44c585195b430c658dd1c6a18869191d23750b6044745b90b21a4c4948cb2324952b)
(k 7 24 0x26a3145b96b2b647ca994325e4a48b92b2aa222a08c92463748c867a0a0be2dc65a161234449d94325e2328290b19e3145b8d522e4a4658e91926186b907226374e309a97e324918dd23216e828628b71968588c8cb1561124c4b087d13e3446794d18a2f45b8b92fc6a9412524dc749051926183e8ab38dbd09313632c918e923216e8285b8cb42c4dc4dd19172314b595311342c8b90525e50c5b8d525232c748c930c32c558d738d81)))
(br 30
(br 109
(k 2 2 0x1fd3b)
(br 99
(k 7 17 0x9ba2648c2951128216e839291d221630d1912323e2328592b4142cca08b0a4a4dc509072164f49490d0469868c88c8d72164ad056f4414e311320e43444d1126245c45d4125218a748858c34644ac8e93b2162ad0510538d810bf324414dd)
(br 63
(k 8 38 0x4dc85a3a41cb88b11a25849791f2525546b85fa1a45ca09112324145b8c92a62569185b8ab0cb42c9311d2223444c94d2d62dc948cb246414a08e9232246a192f11345c2ad0b13b54c32cc930c55430c6aabe5ac9d89311a27c4389515a264538b11a23145b8d71d226e8f90714a54c5ad192562328592f1722768b8559195049486b91f0d74ad0505fa2635c4c89f11a2845692b0c333c5590b48c2cc988a53258109b14e23a6588c9422cc558559373a444d0d07d2463448e90d0d22dc30d1723e4dc8c8cb17241c9597e23a4ec9590b41430cc96f435cdd1051561ace3)
(k 7 23 0x559aa48ca09172323244a4dd0d741444c5b88e9668585990b24c2ac9290d16e3142f51920a534a092922e50c48d3725e26eb5855a16276a988e9923a4c30cb0dd2ace30679661d2659411ba4148c8b71921ba918898b71668585f91911148c9b90b1324bc445051113545b8c91d2618559c6de85f8899aa504649191ba4145b86ba460b71663a51d15a344918dd42c24657c8ca26414a993725e136a1855a16166648e930c32c4dcab38d81))))
(br 109
(k 2 2 0x48c48cb9)
(br 99
(k 8 31 0x8986b8b32a64dcab0d650c5b92f23e5acad9071963a49490d123232958afa7627623a7492b5044d48c92b4141568c8bf26a1ac33d550f657ca092f18a3548b96b2b64dc509071961867492911343447c2ad3b4142fc8c9234ac1911f1232ac9d8b918a57c67888a4a45cb595b14241c958cb1d21868687488ea1a9b89d91925682b7a23a3a4ad91723e41c9792921a60cb59532be50c9d9412460fa5f861972232828828cf4ac4145594a11948c8995b14a41c958cb35d8111720a1f42acc32463449da1620a718958bf32444cdd)
(br 63
(k 7 25 0x13144c33d251ae4bc44d3716e17e68929091a26718918ab54c38d5b1262cc7488985f9372ad0d02629b95655446a266587498b2a65845c8b71aa4c471889a1a50882a0e19638cc9030445d11196558932d654c8692916e4bc6490530d1912322662c65a8628e4145392f0de4ec65913246958a08659863449d8c91d248d0b10b1d2414dd)
(br 39
(k 7 22 0x444918b92b641c5b8e90ad38c47d4d18a37425e61a1a156434528a71725847188f10e1ba62a26222246929171725b49890d5e448c7490720a435370ab11314a29c4992f2d64a48695330c5b883192415190bf246284568cb1923748c8b11c4232888cb13e2c45b88f25247c9794120e284649052e65aca996618638c9192f1baa182551920a4a46a9432761ec868dd12627c5888f16e41c74a162524348c9051ae20a5f8a724a48d2b)
(k 8 26 0x2228c874a2e47c8690716623219e82a56196a78829c609d30c528b30bf2c46a86f0ab21c354a70d52842cccf22e23c71a2610d2ac4dce925623c678c916e48d0b0d71c66e844491a2645c838c91ba18682855888a268c865ab61d24348caa6082a4661ad623e5b86b9c622635c678cb23238c710cb17e324829195b44ec9b9231d2324a990523e2dc71a6a18644c65a862864ec930538bf44cb30b9a0a2fc6e9234ac44c618619d24646e88f16e48d0b064186919372b653c56d431d247c838b31191054352b11738c2ac2ccbf1623542c52315a2844789199e2e471a2623230c898b7246858749bac089184da862468c8b723e4bca98c511e2e4948889aa45c6592b14241c7482891943448c6a91f24a4a486a6e16e48d0514121a1566193b1d24150b123324414dd0ab38dbd))))))))
(br 109
(k 2 2 0x49454d3b)
(br 60
(br 27
(k 6 26 0x899111d232c9490d2be1ae4ad1919237441c5ba0a0e9294898dd42c48c0b3444609532ac4fa32534a087b23e5acd395f1924a49789d96e1a28291728632c858e930c47428505226374e3)
(k 8 28 0x10d2264dc838c91ba2568c9051131d232d0b1130ab4648292f22e4a46a8cb2163247498620a50c9893538c2468994118a4dc838c91ba2568c9050a096632d0b0a995648cb590b20a3247498626e48c6b8dd38dbd1232264dc83895a323246e883a0a22632c74a162c25ac97917282414858c91aa3a4c30c920a30c6e9c6c08495131312fc445232762dc8392b21633c35c619591728285fa52226658dd10b3a42acaa8dd20a4650d13712350c9a8dd38c13530c528ad11e35d1328618a8b8b921641c9b8a12563246a88899e2164ad051194a444ccb1133a42ac5b95f25e718829ba1565546e90523286b7a2624ec858e92b24343a42f51921a89844cc318a42c678e947448c8992b1964ecd712b3241928390538c35cdd6044f))
(br 30
(br 192
(k 6 14 0xa1a4644c9b888a1623e8b941089a6e7489d83ea828388399221650c959132b62e4508959368c89b9c621a2566092f1aa4448389b2b62ac71a0a20a3a4dd)
(br 27
(k 6 18 0x5f92315542cc892f13150c42d2b0bf32c8b85ba0e50457ca110732444ce910b0c335c4ad132621864d8a14644dce30c312b2e430d3b23a4bc6a90715638d051171d2414dd)
(k 8 19 0x3248c9052763746b91311316e3752312511e26c5395920a27d370d713627c8393b2fc44446517216434465051aa1ae979291363a4c3065a864d4e310b10b11d44c5ca6e4645b93b0bf32457cd720a2162ad2313b2162ac748d7226156a982c8d11aa3a48d1131562b865992618a193538c414869ba3f85095f24620c559371113a47188ca0e232868b90bd2fc30c5590b29e38d050bf186648829ba63844d2326e41c48d1910d374649050b31968589d9191a232c949252c2564465311195046a8c91d2618a193538c1962fc628bd2825845ca6e22e8c93b0ab414648a092513291892846a325046595f11943450c6aa0a18a6492f1d26185093138c414749ba3f84651316e2329294126e354838e31133a44c50d172136354bf0c316642c71a0a186648dd31dbd)))
(k 7 27 0x28691913256246aa886a6e2be50889a165043545ba0e1567486190b32408f42cab055a268887b13e47c8b892ae641c9788e8d748c30cbf2d656c30d3d08350c08342d1d2dc504952561966486191d4c442ca1464324839c60b748caf861a3226ca18ab2b227a7195b26e23a959070b342d0511320a38cdd))))))))))⟩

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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro c p hlo hhi hc hr hb hs h3 h16
  have h1 : 109 ≤ p := hlo
  have h2 : p ≤ 109 := hhi
  have hp : p = 108 + 1 := by omega
  subst hp
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl
  · exact one_case (by decide) closedAll.1 (fact_or (fact_or (fact_or (redAt hr) (redAt (p := 114) (hq (115, 0) (by decide)))) (redAt (p := 75) (hq (76, 0) (by decide)))) (redAt (p := 219) (hq (220, 0) (by decide)))) (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt hb) (blueAt (p := 118) (hq (119, 1) (by decide)))) (blueAt (p := 112) (hq (113, 1) (by decide)))) (blueAt (p := 147) (hq (148, 1) (by decide)))) (blueAt (p := 84) (hq (85, 1) (by decide)))) (blueAt (p := 156) (hq (157, 1) (by decide)))) (blueAt (p := 165) (hq (166, 1) (by decide)))) (blueAt (p := 174) (hq (175, 1) (by decide)))) (blueAt (p := 183) (hq (184, 1) (by decide)))) (blueAt (p := 192) (hq (193, 1) (by decide)))) (blueAt (p := 201) (hq (202, 1) (by decide)))) (blueAt (p := 115) (hq (116, 1) (by decide)))) (blueAt (p := 144) (hq (145, 1) (by decide)))) hs h3 h16
  · exact one_case (by decide) closedAll.2.1 (fact_or (fact_or (redAt hr) (redAt (p := 114) (hq (115, 0) (by decide)))) (redAt (p := 75) (hq (76, 0) (by decide)))) (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt hb) (blueAt (p := 118) (hq (119, 1) (by decide)))) (blueAt (p := 112) (hq (113, 1) (by decide)))) (blueAt (p := 147) (hq (148, 1) (by decide)))) (blueAt (p := 84) (hq (85, 1) (by decide)))) (blueAt (p := 156) (hq (157, 1) (by decide)))) (blueAt (p := 165) (hq (166, 1) (by decide)))) (blueAt (p := 174) (hq (175, 1) (by decide)))) (blueAt (p := 183) (hq (184, 1) (by decide)))) (blueAt (p := 192) (hq (193, 1) (by decide)))) (blueAt (p := 201) (hq (202, 1) (by decide)))) (blueAt (p := 219) (hq (220, 1) (by decide)))) hs h3 h16
  · exact one_case (by decide) closedAll.2.2.1 (fact_or (fact_or (fact_or (redAt hr) (redAt (p := 114) (hq (115, 0) (by decide)))) (redAt (p := 174) (hq (175, 0) (by decide)))) (redAt (p := 57) (hq (58, 0) (by decide)))) (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt hb) (blueAt (p := 118) (hq (119, 1) (by decide)))) (blueAt (p := 112) (hq (113, 1) (by decide)))) (blueAt (p := 147) (hq (148, 1) (by decide)))) (blueAt (p := 84) (hq (85, 1) (by decide)))) (blueAt (p := 156) (hq (157, 1) (by decide)))) (blueAt (p := 165) (hq (166, 1) (by decide)))) (blueAt (p := 75) (hq (76, 1) (by decide)))) hs h3 h16
  · exact one_case (by decide) closedAll.2.2.2.1 (fact_or (fact_or (fact_or (fact_or (redAt hr) (redAt (p := 114) (hq (115, 0) (by decide)))) (redAt (p := 174) (hq (175, 0) (by decide)))) (redAt (p := 66) (hq (67, 0) (by decide)))) (redAt (p := 135) (hq (136, 0) (by decide)))) (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt hb) (blueAt (p := 118) (hq (119, 1) (by decide)))) (blueAt (p := 112) (hq (113, 1) (by decide)))) (blueAt (p := 147) (hq (148, 1) (by decide)))) (blueAt (p := 84) (hq (85, 1) (by decide)))) (blueAt (p := 156) (hq (157, 1) (by decide)))) (blueAt (p := 165) (hq (166, 1) (by decide)))) (blueAt (p := 75) (hq (76, 1) (by decide)))) (blueAt (p := 57) (hq (58, 1) (by decide)))) hs h3 h16
  · exact one_case (by decide) closedAll.2.2.2.2.1 (fact_or (fact_or (fact_or (fact_or (redAt hr) (redAt (p := 114) (hq (115, 0) (by decide)))) (redAt (p := 174) (hq (175, 0) (by decide)))) (redAt (p := 66) (hq (67, 0) (by decide)))) (redAt (p := 153) (hq (154, 0) (by decide)))) (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt hb) (blueAt (p := 118) (hq (119, 1) (by decide)))) (blueAt (p := 112) (hq (113, 1) (by decide)))) (blueAt (p := 147) (hq (148, 1) (by decide)))) (blueAt (p := 84) (hq (85, 1) (by decide)))) (blueAt (p := 156) (hq (157, 1) (by decide)))) (blueAt (p := 165) (hq (166, 1) (by decide)))) (blueAt (p := 75) (hq (76, 1) (by decide)))) (blueAt (p := 57) (hq (58, 1) (by decide)))) (blueAt (p := 135) (hq (136, 1) (by decide)))) hs h3 h16
  · exact one_case (by decide) closedAll.2.2.2.2.2 (fact_or (fact_or (fact_or (fact_or (redAt hr) (redAt (p := 114) (hq (115, 0) (by decide)))) (redAt (p := 174) (hq (175, 0) (by decide)))) (redAt (p := 66) (hq (67, 0) (by decide)))) (redAt (p := 159) (hq (160, 0) (by decide)))) (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt hb) (blueAt (p := 118) (hq (119, 1) (by decide)))) (blueAt (p := 112) (hq (113, 1) (by decide)))) (blueAt (p := 147) (hq (148, 1) (by decide)))) (blueAt (p := 84) (hq (85, 1) (by decide)))) (blueAt (p := 156) (hq (157, 1) (by decide)))) (blueAt (p := 165) (hq (166, 1) (by decide)))) (blueAt (p := 75) (hq (76, 1) (by decide)))) (blueAt (p := 57) (hq (58, 1) (by decide)))) (blueAt (p := 135) (hq (136, 1) (by decide)))) (blueAt (p := 153) (hq (154, 1) (by decide)))) hs h3 h16

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1.H2 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2.result
