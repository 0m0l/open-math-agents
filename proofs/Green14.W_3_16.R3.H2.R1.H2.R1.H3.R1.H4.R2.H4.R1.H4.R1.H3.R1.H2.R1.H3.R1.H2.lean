import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R2.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H2`: the innermost unequal reflection pair
is p = 109, the pairs inside p are folded, and the colouring extends one of 4 partial colouring(s).

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
The reflection step (`foldM`) reverses every lane.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2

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
    ClosedState 109 238 ((Nat.lor (Nat.lor (Nat.shiftLeft 1 108) (Nat.shiftLeft 1 114)) (Nat.shiftLeft 1 57)), (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 129) (Nat.shiftLeft 1 118)) (Nat.shiftLeft 1 112)) (Nat.shiftLeft 1 147)) (Nat.shiftLeft 1 84)) (Nat.shiftLeft 1 156)) (Nat.shiftLeft 1 165)) (Nat.shiftLeft 1 75)) (Nat.shiftLeft 1 174)) (Nat.shiftLeft 1 183)) (Nat.shiftLeft 1 66)) (Nat.shiftLeft 1 201))) ∧
    ClosedState 109 238 ((Nat.lor (Nat.shiftLeft 1 108) (Nat.shiftLeft 1 114)), (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 129) (Nat.shiftLeft 1 118)) (Nat.shiftLeft 1 112)) (Nat.shiftLeft 1 147)) (Nat.shiftLeft 1 84)) (Nat.shiftLeft 1 156)) (Nat.shiftLeft 1 165)) (Nat.shiftLeft 1 75)) (Nat.shiftLeft 1 174)) (Nat.shiftLeft 1 183)) (Nat.shiftLeft 1 66)) (Nat.shiftLeft 1 57))) ∧
    ClosedState 109 238 ((Nat.lor (Nat.lor (Nat.shiftLeft 1 108) (Nat.shiftLeft 1 116)) (Nat.shiftLeft 1 135)), (Nat.lor (Nat.lor (Nat.shiftLeft 1 129) (Nat.shiftLeft 1 118)) (Nat.shiftLeft 1 114))) ∧
    ClosedState 109 238 ((Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 108) (Nat.shiftLeft 1 116)) (Nat.shiftLeft 1 133)) (Nat.shiftLeft 1 139)), (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 129) (Nat.shiftLeft 1 118)) (Nat.shiftLeft 1 114)) (Nat.shiftLeft 1 135))) :=
⟨(br 144
(br 110
(k 1 0 0x0)
(br 140
(k 8 34 0x45d3512a2849292f2c65dc3e93d26e29c1968ba8626c9588b9d219e5f8c50a52cc3148905094a2ac9e8892e453d0f11748c274558b31a23148da262162163a9ae0d72cc558cf14e4d4918918cf44c37852a2e1866288d15b2465f97a125634b68a561443c4d4cea2e6549ea62123216528bf22635d070a7a5e4d4db1ce09d30c508a527a1f49182c2a1a2e5f85998a29e838a732442d0d11b09aa9e679732824dcb69632a62942952b05c8a117e51cc489b2cc5f4a50f65055b0d761435ca08bf1a229c4d89526e295070bd36c1ae9794548d05)
(br 115
(k 1 0 0x0)
(br 130
(k 7 25 0x13b2da0cb4ec5f4d10ee528689661b69b852a5e8f91d17725e4dc2be598b946d0d05c93729e54c2e4a557c5792f41c9488d88e8c2a762ac56d492aa2e4a396e2f456c6891a1326da561866788392f11a4ad2304dabe6b81425796e45c919471ae30c9b9c60cb534718d14d4256674be96d0d131c2747d055a5e86972324468a10f635c294469322f4264a0a3a29e6a85294d4ec43529068a5635d2310d33c8b8649864d50b)
(br 135
(br 60
(br 141
(k 6 17 0xd111147c8989b19233c868a52563a4838e31b61721b6528c924633c4d90d23a41c5e96e14326cd709b18636cc50cb1723450b)
(br 51
(k 6 17 0xcb22626c6d96d2b22f48e8689411d221cac8bd21a46889a9e30c32cd718a38c9586b92542c44caf85b9722944d8db0cb45c44d6d0cb30c44d4f14335c2e4c51c64ac256a192542dc3)
(br 21
(k 7 20 0x1131aa4742acc31422944d4db1432c4345230e92f426cb909d9724c46188f11a4a4a994f23a2f4b714335c958e30e942c38c6d98a1262266593111e4348391d1363a46d86d9661d24384d97220e1866d8e924a2fca391f26a53cb714335c2e52b18a38c24a598e942db7)
(k 8 26 0x6595f1b630c2da88a864ac7188e96d2cc3a4bd0c32e42b436ca513641c7491d11d4345e92b2dc30cb69ae17d35c658b91d24750b06899e474b691714a4c44c4db29e4ac718919862e44946d93121a4746194f2562f4b714327a474618a1ada6b8688bd0c332c7491d42dc310d1a22f45b8b91133a49891723a2fcb6852a222265994f0d530c7192b14d36c38c659ae24a32c74a16c38a695524a36c988630d11d24691728214aa788708d30c3e891a7a20e8e90d0a520e26c8e8e3226b68928e92f45c89d92315a1327486da624ac5e91d2dc57c919ae14f35c74a16b188f94f1964946890716656448c6aa2647450ce91252f4958e30cb1c633cd71251ae24a95a161b686b3e12a226869921c642cc5))))
(br 99
(k 8 31 0x7192325650c858a6a764d42b51315914a5e874a8224a2e874afa1a2618d706797a594411721322f4be8651021c4aa8fa0ca554a18a11ae26c62a7a1c6648468e31d28e86d9432268685b88d1133548b88919e3442549b0cf2f450d5f0d121c344a523e2625c8d711f30c41cb30c336c36cc51c64ac35c68a161b6314a1a1a1c644cc91543a49190d13150c344c31562f48e8d71362cc50d1311d2469a8c50a136c7192b12b1ae858869923088895f24624aa18aa9d22f48691d17e2469a8b31c64ac3551313b22632c888e325636c389355b42fc599922264c433c899d248c8392b10e38c2bcdb0e330c4a50d0c32762347191326aac8a097224a38c9b13517a26458a3a128888cb0bd26cd70e3314094a68c342d750320f45ac44cab16632c4ecb70b32e44ecc30b726c628db1c64ac1ae92a163385cccb22648c598c31132d630c868d719626d4311d246af8c512336c7192b0b342c2b)
(br 87
(br 186
(br 98
(k 2 2 0x35d0b)
(br 48
(k 8 24 0xfa0a21b65095a0e431852a3a0fa3889aa7a1865f8269561722b49e8ba1368683290b1d22dcbd0cb28644c8b92325638c8591a15a16e6a8b91ae2c4679412aa30c2b54d0a147420c28afa12a5583289b4342ac5c8ba1365f8558e31d25e86586315a4ac7191adb88e886a7619e8990714a29c588bd17230c689231ae2cc7192b1b61d28588897e1aa30c6d90b1c69ab3e19e27619e898db57c5293d26a2cc6890b16d27a53486a860ba388354ad2da2acbe91d2525b8aa8d72f426cbf0449d24ac71861a1a46b0e27a2229294123a4c447c719862825c83794e216a784694114242d3522e2226885e8ad2865fac622641cc9)
(k 7 17 0x1745686523a1c44f4a10a143453c929111a2505550b714a30c7d0b72f44749892b22638c8691a1864446a97e07d18c5b88d32442c3e84c95a204388858711aa36c9b8b1144254588c62628e88e8e92ac1950d1171b63a4354ad0cb5b47190d1ae344a109b2f432c959131c64348d0bd2da26c5897e2162dc30c8d32419)))
(br 21
(br 177
(k 8 22 0xcf2162dc5e96b1b63a432c6d9422c4598e30ab2e418ca722e1966888b8e32fc2dc32c8d2162f4719861120fa5691d0ad2648683797a2941bc6312a50c5f8aa8ad1c42b46a91d1562c42cc9921a29c6894229e30c3a49925645c7191a0c88988d27648c8592b18636c718b317222638ca992b21623c748a755426cbf0e211a435430688a72b45c91720c4ac264db2a62ac4a89f16235c598e317e508aa1ae1dcd18b72ce27c9596b14f36c598e30a51c66183794e22638d3522e21a2b4d10d52865f8c220e434c910b1c644cc5)
(k 8 28 0xa08a12a648c6b8b32262ac268b6a1657ca18c30a14342554d26a222388bd11711353c619411c6468538b31c63a48ba3a08d254558c61425b450d232fc4ac718c31a244c5387d21aaa8be96d1124a4888d114a2c44c9652be4d41454d0951bc1bc5d10b2ac4d51d21a07d2945c9351625345e91d2dc2643e889172344538508ca1c44a8d717e568a089914a48c959171c6468320de2e66585e95641c7485ba822c4504b918638c598619172fc26a928b916238c5f8d728456c6d92b216aa84d94e21a2b4d10cb1d235c898e316642c9590d20c550268d52845f8b118616214850a3a38c33ca69560ea1445f87d5f42fc9e82a15a2844da1a09520c5d0ab1c63a4bd11d2d6504619171c6468c220e434a09921c642cc5))
(k 8 24 0x5f8d129a2244a9431360ca8690b23a1323e85b95a15a38828b1227a2161c56524a4d45890d2841863e8b70951d229cad21a1b6328bd0e21aa4a4b08e30e2345350cb1365f88e1351313a4899962fc6190d1c6468868a13242b4718c91562dc9898a20e2266a82899e5048b8d11722c45f8d711348c598bd18638c9586a846a9a6d87198a11732d0b0890fa2b48885d49436c67a1a1964344490b222264629922a86a8e91352b42b5250b69962cc61a7a142a185697e0a1474ab11d3143a50b0a105453c8e9315344d48eafa18a3a4328b322633c7197a0e95045d0db43452486992162474474a11922e4448e915a148919131ae344148650fa2fc5093d1864355514d23a3148982399e3a4989170a248c528e323461)))
(br 63
(br 100
(k 3 6 0x50cc31c642c598a5)
(br 48
(k 8 22 0x619131364ac7194321a42c92898aaa1b630c858cb2e438c74a822162fc4193d35c38c688d74d42fa6191d1362cc495132aa48c958e317e18638c30ccb50c3a50b0e31d2a085f8e31a29a8618cf216284d70ac294619231b64ac899430db4f450c651431c64d90b24a14d4c5550d51425c8688e31b69a8718e950454c6790b1426baea1d22dc588c31a24d45292b1b638c2dc2b5352fc4950b10b226aa86d8bf1965c89590b1966b8748b729e4448b8c31a24d4858a525636c7182dcc31aa5f86d8bf1965c84c89b14229c479aed8b0e196474678b30b723e6186da9e0cb2e5430b74c430c85aaa09f30c8d1232fc718af94344c3447190b1b69a8678bd27a434d758c30c6891d22e3a45e8284b936c4a51312350c7182ccc32fc38c5f8cb26c44c718d14d450cd70b342d1b0e323a41c898ad1ae2e4c5)
(br 186
(k 1 0 0x0)
(k 8 22 0x32c718db29e4746183e8bd1622889da821c6494688ca2566b82f46526c36c6a9422aa50cb90c31b62b4598ab0b932c9596e1c6444c513113544c6b84fa8645ca492321a41c8e8a51c619e598db1071b62c2618d1222af83887d1d25e86d89b2e42948e92320e5b8a09111b662a3617244c7490724613544cbf10d22632d4309f156284b30b32624ec6d8b926c958e31231866b86d8c317a2e4c50cb1d230c688b316e45c30d1d0c329444c5f9421665e8c50c336c48c8b85e9b626c629721966b8a7a5638db70b92624ac749071c6434929130c34745ac9b0c314a344568bd10e53c5c9135b444c689231c69a8618a6a3e44c8b92b1c63a46888ea1a494565550ad2da1944d8a12aa98833d251a245c5b9234d58712b12932c688e923a41c4a5130cb4d4718568a716e5f86d8b32aa57c5f8fa27645c5ca860cf2fc65936b183e92335c4c47189b14236c8398a8d87a1621125c8ab276294468e917a4750b))))
(br 100
(k 3 7 0x32c9191d18a42c718a5)
(br 98
(k 3 5 0x4741bcbd1c6172858db)
(br 48
(k 6 19 0x2348e8a51422f46d85e9720544385fa2638c44cab1430a52e467aaa1b633c8891d2261488e852a862882fc8d1a26184c5131c62dc68a6a1d28588e85ea1633cd7)
(br 42
(k 7 16 0x16612a5f8b117230c5583e8ad2dc14a26a9a15a4f45296529a4757d21a26a35c8e90b21a2886186197e2dc5590b0b4444528b10cf254868655542b43787d12a2e8898e32163a4bd0a51323a43e88117a2845892b22638c8d)
(br 12
(k 7 16 0x1361b6528b929e4ac355131c62d654c9d9861aa5086789b35c35d0b13116626a8e8cf10e29426cb91b64ac7188f8d11b638c559861d2858a190b35d751350b730c508650d14c438d1311122e38c89a861426b85097219e2fc8893616685a361c630c47d350ca11a89861a8655430c68a6253c50cd717222233c9b0e942c2b)
(k 8 23 0xdb26226a6187116664453d55172194508718cf26c26c46a2621a5585e8b71862ac6306a8872b24345c96e2f48e8b11562cc47cbf0b730c30d4f1c64ac2cc5f89b10e89b861366b830d251724ad0b0ad0db294748a705211a988e31660542f4bf1721c6328ab09b284439130712265356d0bd23e2946d8e34d426cd70e926a8e85e8e942d9f15b186282a19732a6644918d708d44c44d550cb2cc44cab0d14d448c898ca1aa5085c9b638c95853846a762fcaa8b70d14c4294aaa9e1a250889b222264394109b2e444ca189b1946b8868891d28ea361664ad0b0ad246196748ab17221c898b325638c6d8468d123e38cc32160e242cd75d587))))))))))
(br 145
(k 7 26 0x5ac34456cbf25e57ca495914a2e2988a129aa1857d1341c6b8b325646c718db11b30c44c7495f2ca88883aaa1554454115f4743a45f8e311a4ec9885fa2e30c38d112562ac9a96e2f20cf172839ae3545684ca26226b58bd11a30d0b14320e4445b95528238cc9)
(br 100
(k 6 18 0x5548d91d19e979312764d49e937047483b72c39a321653c9a99614632c4d53114f41c67a2613d41c679324ac46c31d0b2224d4948d528a4ec6788712aa08aa88d98671898a2e10732ca5)
(k 8 33 0x28624a9d89f2ca54c948495a14d45c9492e60bf44c928b6b0a2e4448c54dc2746b98613aa08598fa2268e8b70cf234444a09c617e9e8e91b61ae5cc5ca1622642d2b0d70cf42d2f01ed5b1ae44c4ea222cd1f0d71124ec8e8ad2be4d49e91f1aa23ac29130ab2fc5c94207d16e38cbf10e1c48593511a5cc8e8b91123a51700f68f8712c217cb9935444c31aa18a554e310e23e4d8ad1722249494927a36c8e8e925e4ac858cf53428633c59a825544d89da262e45094928e4f4948a0a6a282628b723a5ac7492f25636c8d90b5dc2be5f91d1c62346192b25e3146da621b650c6890b29408ea165b8bf1c63a42ea8225e9b8db2da1429e94d19e445071251961362762229babe5249e88d26219e9494d20e19eaa97e2be978b91373145092b1b642d0d))))))))
(br 141
(br 162
(br 110
(k 4 13 0x5245056d26a47c6295f11f54c8594322639c988e9)
(br 115
(k 1 0 0x0)
(br 130
(k 8 26 0x4ec52ada1868c89920e5248e861abe2beac89ba162a6a0851c528c1464d09712929485a50d11a2948e9411424dcbb94d0f69784a4a528e4f4648b117a434558d996641ca49530cb4bc534bf23a1ecac9174ac22e5f8c348c2beb689d292174b49592c25f4a68bd4d43049a92f19b234b985f136336858a0a9a21aac89b8fa56c4652320e6b89589ea326d80ea9a9ae54ca392f2be32c26eaf88b2d25dcad87d10e26ca993d43423c65a162325290723a14a5b886a2e6782fcc3142474e3)
(br 140
(k 8 30 0x790d71565e89306b8f2344c319647c47c67a6a156568599061564686296e13aba85eabe888b919d294a492b24a26a2ca57d3728662446861a522dc8f88329e5e492949256c586ba462ca51c27d8525252453ccf14154c2b467a6a1ae525230b3972afa161232621865984e99e26c89a2229c33cd118219e5692514f2dc5c97e1530cf60cafa625ad0d0c326a30657c4a45310e5e4a09354c453d0b17a2266792b14a48cc90a7a269e82952324a4f5070c924a508db)
(br 100
(k 6 32 0x32c44c5994d10e314314c326e5ccc68899c6554b5a22624a38bca6a2d29d89bafa2626a8bd05fa1a8e832d0d23a5552f25611250c71ab213557caa97f25653c97a921c6a0898a462625286188942c6253d13533c44d29)
(k 8 33 0x60c8ba2254cbf17a51c6785b9aa2944d85b9411262cc628ad1962f452abe5645590b1724ec173504ab1622f46a91f2aa2fc988d118a929491b626257c5086314a5244d93718a718a0b123a44c52b0bf085a4aa093141c33caf8931721c6445312ee54caa94914a4ac8390b50c65c85a5e4f423e38d5f4a424ac697d29a17e688ad2d6564a09472a62f4a48c79492825cc52a7635c97861a6e2e45250b03555f494528bd11a30c889531ae8e8615252ac5253d1494a474a4626e4c45b54115a2945e8cf1aa564bc9492162225592b2464a471a6a0629370de1f55f0fe5f9292a614238850936156468cf0cf2644949ba9e5e457cd11372522649a88d27a5e4418d750c2a65f93d11aaaa2623a2fcb5953276554c496d2862dc4986189b94f0b74c4558c32fc33d552a6186ad90b2ee47c97a2228453d611313168b858a9236d0d))))))
(br 177
(br 140
(k 8 29 0x32d1113e224529052465f4598598988b30ea659671a248c3447d09d2e432d0f0b72fa524a18ab14e2cc5c9822ca749860cb30d0b0e92f453cad11f19650c4096b29e20a4bca79432cc4a47d1565945e94114229cba8ad1923a462a7a09194f26e584c3414ad8598f623c658ad1123049897e26a32c8293610b53d0705397e8982cd0522213a68865a82304568658a32262b53d14e4c4839ae21630c91a4a0c3414c195f2ee2fc8f94325626ca48b9216868e714f292554db)
(br 133
(k 5 27 0x2aca3a4a919852e63245b95514a2e46795f2c22e6ad94f28645ca9887a76414869111d23747392f)
(br 98
(k 6 20 0x13d17a87888a6253c6895925e4ac748e312f27a53ca693b1823444da1a17e38d130478a73245f96123e3444d92529e8385f8e328430cdb17235c6e8e7)
(br 91
(k 7 36 0x13e414878992a6324b3818c9113a2fcb399623c4f4cf10e294a689e966246aa9610afa4631aa9860a7a5c4b39552ca53452a62839351232b46891f10530ca194f0a713632cac94729e3248e8988e2888b69722d62e52b1564bc41497861a466d8889054a450c92a2e0a117e9894d17a2b4e31ce11d4ac8b84991f414dd)
(k 8 31 0x1311ae554a78c325e2e453d0d10d282888679a2584718e911d44c434a7a3e2628b8aa9414944c4db1ba0918992b251d072264d93729e32c3b8d109b444a98c31254345350508791126d41061a6e54ca791f1074ec52886a0a27c688b922648c6e8fe20e16641cdd8714748f89ba261964d8b91ba48c6318d23e9788888893e718434bf1c68b84bc7f2765243b9b6af88991724a4c4718db1ae95828d171c656465941071986264568bd16632c9ba4a5545290723e4ac509491ae2e4898dd50c06fcbf33c6194157c8b93b14126d251924446b8dd2c2234828e9246595290a1a4a414bb91f17a3746b92b2c254c978c92b23a46d8c32524353d043d1d0f62cc474cf2c22b4aaa2650c6191129a294444d727648c4f8889a24bc3551f0c94ac30ce30c319e38c47d4d0d14ed0514137424a61a2e9a8e7)))))
(br 186
(br 78
(br 110
(k 1 1 0x105)
(br 115
(k 1 0 0x0)
(br 45
(br 70
(k 4 11 0x14a2326289b1a22846a8e31563a44c913)
(br 207
(k 7 29 0xb313e24c474a796e51c619531414a4a493d25616e41d3b10d2ac554c51071c44a48e9062942853507d1a28986186197e9b871a8642c244898ab20e21661a3223228464a461c62fc678ab14e4d83187190d0c630d5f232222688e914a4dc9190b1b63788e93b41436c658a117a44c5f88920e5c853d0523a42cd7)
(br 195
(k 7 36 0x1312da50cbb8c527a354c294d23e56c9592f16e45c524afa1a3a44c52510d21c4c4a105fa268e88e86538c2fd371b609b9963f8b71d230c629562824647b061a2236cbb8a12cc4dc8c93623a1369da0e19241ca50c948c5c8679ae22e18a929291d24650b0619ae5649d853a6a3544d90b22e5044c91d41430c589591d24742f8869ae4ec928a11aa44c838e31b626c83)
(k 8 25 0x262262658b720e53c60c930cb50c474b31b626271953088a3236c8b8d123a1bc858e330c35aaf94f23256460c9b5cc4648ea0a20a5c8648559963445c94a1c64148c8a110e2e46d89b216418ad9532aa898a79552da42c629072866b86b9071d238ca991748c14119248886a3236c74a622be8997d2b22828e88c94a42c5049b1192821bc5290713644c6d90b4dc232889251b6aa92f0bf35c35c9285123a222598c90951d4b388e94a1ec5b9561ae1d255a4617e5c8a79372b226c9a91d4142ac678d123e4bc71a7624a2dc869191664146893b18a36c5c8d7285b7))))
(br 195
(k 7 27 0x16d0e32e251c9795322e4755f2b225655892aaa23ac48689862626288891a4dca188ea6a23a858b91d24a448c949ae0ab5ccbb8c513b57ca994322e47c53d611424ac9e9491b68685989917e344a79252868984c54f1114348390b17235d1913717746488888a821429a8d513247505)
(br 207
(k 7 21 0x17114f4c49492533a254ad871a5e4f49584da6e16e2225fada1366b886a8622e4153508897e628414d71865b51913744c4748691317a2c4629073244746885fa2242c838a51563a46b8a49111928689296b1a22cc9ba2615626c5b8a5186285190bf1425c85c8c311935c9a959132475050641b69b8918aaa1a5f90715f2842954f1ae21a8588894f4644ec9b91944c0de5f8c316238c62992252284b91410b953c9d91d41437)
(br 213
(k 7 20 0x9293d1255649d93711d48c30d6d1d223a719351071b63a471a62252564d70c950c6886b98a282414504829424d8a79412fa5b44999b2868c820e4da3a4441fcc320a48c719191ae21a35d431533145c97e23e2628690523a3a48d11d2324a513)
(k 8 29 0x689860e29189b1d247c3e8474bf41c3a48715f284a78b90cb42c4c5191231564649495b29a554988bd1426b8718e92342fca490b14245c6d9552328686789b95653c4c91944c4c46189ea3a48c588e332467447d3b14f35c8689923a8289188f97e4144c4b911f20c6884d94219e2b653cbf5b426cd70d71a238d3510d50c2ac5f98a14a1966199219d5dc5c8ad27a5b5191370cf2fd130a792521a9893b2da4744392f11d2ac508d714129e8589497229432c32cc3324554558d126e8986b864a264c4d68ad21a5b450a3221a30c1ecd726a5644c91d4141908697e20c4f82712a4aca995b10e21a558919ae21a9784d91e47c57d770bf53c33d3b0fa2465c8a09422942946199211a50c6285ea6e89842cc31ae156898a1464674618bd29a4344c91d4142b15f0a718664855a6e23c48cd723e23a4348894f2fc35ca117217e2ad130b91ae434b69131428c88691925245ca09351324750513db7)))))))
(br 72
(br 110
(k 2 2 0x56d1d)
(br 135
(k 8 25 0x23214f4c51127a4a48289a93d674be8990cb4ec414d113d4942e55908d27a8988c892a522e46294d25e35c9d95a2224148c8988fa48c9494324a38cc31250a22345293b22238c629132f432c5989b18a5b4929051b6524739194342dc9494122238c74a3a0e3534618d70fa5f4bb8b924a22e3a53d13d4a44f5130e312535cbd14d17a4d45cab22a653442d4f1a25646b95a2229d85c93b20e8285dd1720e2cd0d083a824a48990b22238c749354759f09892920aa68d389a16e8e8ad26e4d44d51114149403a568c31723e85c8a115a388a493b43453c495354f43549287d1114d4569121421c6af89b15a584535351a22e45350d11d4156d05ba7644c718db0b726d730e32f4444d710d1cea186b8e942c4f49790b1ce36c8890721a8c8448a11312cc6d90731587)
(br 115
(k 1 0 0x0)
(br 45
(br 94
(k 4 8 0x2264448e89922e38c64905)
(br 207
(k 7 22 0x10d0bf55438c9d98918a42ca493525241cc90e348c21a61ab22aa5c86494f11a31485b22504434a0a0a21a8c888861a6e4649a8a3a0ab685987d11a53c678a115a4643d88c94a48d7d0d519238c9b8cb44c16ebb90d12f68c5893726a3a4859054742e46593118a41c9e8cf15a284d7)
(k 8 25 0xa687d21a2344c51914f4144648688d2b629e828cf1c661861a4616e30c4694d20a5288286192f434c91772b648c7191915a2948fafa1924dd1310d20e38c898e920a8e85c84d9622b4468a119e344d710717d4d445c5596e50c4748ba1a29e858c513123a38cc91370d748c8d10b2224754116d131434858a11b648c838b946430c4647d11a354529472524750511f16e2ac8992f1c69db6e232614679072b650c649232a62b6be89aaee5842e8adaca56494847d111364c482a9a2aa504a69722224159d0bf1928993d10b22e44c58a4a1664dc57d3120e4ac9e92522e36c89a1a22e29c64865a8230c749892165cc9190547587)))
(k 8 21 0x4942fc62a6e28429a8891d24638cc910d1231f44c91a3442fd1708ba4a2226b8e31a2a08569131132344c50d27a41cb68a51722846da321a34dc918a0ab24ec4acb726a4a45e91d4142344ed23222246af94f15f4dc5c89193650c2fd0d1ae2826288ea6a17e8990b15336642ca19172826249592326a4a4898e332444c4a4ad2462949893d21a2846da322925048c895a9e4ec529352522f48ea0aed830d2311a2225f93717250c4dd0d1ae29a6289ba6a24685913097a222be8e941256294918e32526248993532453c4a4ad16e2949893d21a36d1912f1415342cd0d2564d4948bd1c64750567c2f49a91d0afa3a50c978db2165cd0d1d211a2faafa22142b093d0db52429a88aaa14f292869172164d45e93d25641c9b898a3a38c9199223a38d290e323a4f49294326a4a4858b91a2a08888c321a41c6b8b921636d1914126e216869190a54bc9192b26a4a45e91d41587)))))
(br 48
(br 63
(br 207
(k 7 21 0xc320a23a508bf1292e4435310a1344445550bf4942fd170d753c4c43e8ad1724d8468db1565289e8d721a8c8444bf12342c5085ca322b49e85fa2e2328685c87d17a4348ea0ac384d85ca0a284558e91054344c46ba322942fce31b645c2fc3450523a434558e92326183e172166658a116e48c6d8599c62b25f85ca3219e48c5c88f1324f45e93b26c41c4787b1966b8b621a2168e9922524649e8b923a2b44c8d544c6e8e7)
(br 195
(k 7 23 0x23a4c45e8b12262e444d0724633c32c990cf2b42aca50bf26c6e8e70cf14e32cd70770c6718418e31d22c45689b15633c648d71ce4f85f8e317239c6ba5621a32c688bd0ad35c508b9226598db1350c32fc38d4345c2fc558c920e4f4568b71362846e8db17239cc5)
(k 8 25 0x21a4645593d26a2b44c52313d2e49486bafa2464dd4d20a172ac8718349ae5e89888d18617a6b93d15a2947d06b85653c870bf20a2849a91f1724a45e93d1d24953b13b3242ac9890d2562f4948e922e38c82a3a196434628b91864dc41d231b6276678658a52342e51916d29e4ec5697e1662c4619ae186474c907c2fc49486b4a19e8c8b923a2651311d374738a08ab11d48c8c90d15a1d25e85291d41438c868cf4ec30c6591a2b2474c911d0a72acd79431c649438ca11722868c8a79195cc30d311191325048b92f31e91865a6e1c632c9b16c26c588588b916c508bd11a2b4bf05b26a4a48ca260b642c919191426b8dd1ced590f)))
(k 8 22 0x2ac5b90714a1c691886a162166b86314123a4343e88d4142b45b91d2463885f94218635cc50ab44c30c8e992226435431311c6534569234d4284be90d226314648ad4644448c8db19e2342e84f9862f430d5929a27a9185f9234ec8e8898e92ac44c8ca1a16e4ec8689b23a828678bf20a41c8c8a135c4646190d23a64b0e3747388290b1a22cc6d891a7644c718e70a533c53c9d9921ce57c858e91c64d51d111216224569253143542dcb923a2ac8b8cf1d236c738e30ad2fc2e45f8ab1668985690d27a688898bf1c62dc528e71b62ac33c870b71b62cc5f9052e4190b70b3474a78e32260c633c739362244a5590ab4ec45d431131c69a88c8e942c39c5c98a21b3e16e2e4568bf2162ac749131b639c7185c9132cc42c5c8e73158708594a254588990cf234a192329a4747198623a6e8898e31d2374bd0b31ba41c5f8cf35d0f))
(br 63
(k 1 0 0x0)
(br 81
(br 12
(k 8 28 0x86a764c46b8ad8390ca61862a7a44c5f46b9321ae4eccf10d5fc3448f1af53c4c49ea3a0952fc718cb45c08a5f88911e538e90bf4ac434828bf26e12a9d91314236c73a3e5b42e48c8a12b219e6b93d1052c48e9130a1264232a093522e918469922f88997a0c321a5b46d92b1729893b0e715f50d6712927a5b49aac21314349e90b56c4a4d717a2b653d1365c3a4dd068a825348c93d2264a498885a1a3754913514a30c595310bf4f43a51d1ce17e6e8838dd48c9306d9422ac628bd21a5548c8e74944649b8a71a2374ad082a324d44688ca2211a2dcab192314859171c639d2f)
(br 195
(k 7 19 0x4088992a0fa5e82046f18a468ad1621d25289924635c33cab1ce141474dd12b10d29c3e8c513236ca111915353d0b0b91062845f93d1ce688232988cf4448295f2ce29454d352462dca190b1ce618988c31ce48c9aa2e172284899191ae39d25)
(br 45
(k 7 22 0x44c8c94f2164bc4c91718622e6483a5192942e5590c34ec30c9d9291414650512f20a8e82fcc32264ecab11920e918838b3232344569592764dc224bf0bd1f44ecc5136232435050e948c2ac5b95910e4eca1058a4a284558a71862fcb967c4ec32cc91c62cc8e88c97e20c4647d18a23a5b85290e2aab989b13b23a828598a52e44645c9421361428c8e923a494718b31b69886191723a91b5618a4644d94323a33cd71ce23a414dd)
(k 8 24 0x504bf09f4dc3194d14a18a44c838e31322f4c913642c41c74a46186434838d71a22845c90b1b68c847cc31ae4649192b26a4a45e91d4144dc4451929e42c6d8a99862648b8a52b21868288890535c3793b23a17e57d2308b98644c4c99216e23a5f8630de57c30cc927c30c8c9172462b45c8a129e978958cf0f644c6b9232adb70439924d4a19731d23444a8a52462ac5f8ad18a20a4d8868b6a0a644b913128433ca18c535c4dd130b922635c928ab18636d1967c6e8e7))))
(br 12
(br 135
(k 8 25 0x658989721726d8cf166324898e31ce26244cbf11921a31455895132354658650bf1ec719861662fcb694114e29474a3a22638c7497a14e2ac5688314250c5f9ae23a6e89892f2ee57cb08b123e3446e89b24a3a4a090510748c4152b26e2629489292942c344325311d28888590d50c2eebe8a515a4348394346435cac93123a44c918dd1c69ab3e04698626c5ca62524829292820dea68b6b4e0e24648924a56456489a6a1d2234bd05999e6b8588a5156318a995f474414dd1430b9494738e942c30c738ab1aa2fc988b111a1b65686523a1864c85999233c5e8dd2dc4c48c9251b64347393d31587)
(k 8 24 0x6189b89b2525648e97e282918d710d50c9a83a4ab1ae858aaa26226434c90c921a29456a322325349a90d17a475050c314a20e8588d12a53c568d10b72e450886a8644c53d1905e8c32ac508b935c4ec6191d16e2465c97e22230ca693d1ae628828d726c524ad88d246534a091727a29a8e94f1ae98bb61725049490b1d221a9293d2562169b89798a136aa8a110d50c47d351415b44ed1311323a648929134644449194129e3448ba620992ac568cf12a284d767c30c1868890726e5f92310d50c50cd71374d441c9b0c31ae8589b8932aa898619351113145b90b14a648988a797244c6ba322765641f5411ae4d4948bd23a82b0e1d26e8e7))
(k 8 27 0x26a26cbf1ba41c748e71b638c6586895a1ba64871a862cc5c8528b90fa39c468651920d1294679322b45e8dd2dc1864c5111b639c8398a23a4d4568b12ee294979232764a4738dd1d28586493d11a3a42e8ad21a50c83a3226249454d4123a3a4505591251c428438a92282314719864a42b69292942c38c858cb45c42c86a8621630c8e8c54444f4568cf11a434839434645b49593b2e2564928dd21a4f4d10a529a4f48e9231ba35471a6acf8434718e92c4234a514e20c568b30ca1f4438a115648c5c86d91d20a4a44152f06f48c9a8ab2dc26c2accf35c35c7490d1b66284d4d517a89886a860a530c678d72268c88685ea224148e8b719e4645299239c474dd0b319e3545285296e4ec838e92464746e8e742d87)))))))
(br 195
(k 8 26 0x29e18a4953b1d223aa09312c229ea48acad648c2825b91f2aa48d5b3662923146d8dd1ce3a4ac905276a98a7a8e21a888a694f28e29e6d9171c644c748a6a225848693124a222b39551ceb6844d1d25e2929d8e311d414b28e71413745948fa1a276918aca9a51d5f11116d434d192b2ce5c4b289db0a4f433c9b24a5ac6d9232b29b8719132225943188d11326c8293d1413746ba5221e153524aca264ac5e5471862b48f92f2c24a4a68d12aa45c738524dd414474619531aaa09230c32cc5045b54723a5f45e94d20a45d114d426e898c321a21a6495517a4f4a6892a821868f94924626c9590711138c54cc19772466b86894a22e434b91cea182da988bd29e2a6b2a221ae828209722daa484c49ba222e495949434508a4a7a41c25267a26226b58509b6494918e74644744a450cd74948890523253c6e8e9159434978928cb1869d8918aaa7653c8eace2524d46e91d21aa98494cb45d0b)
(br 207
(br 97
(k 7 21 0x2ce9a97728e0cea78db27a3548b8a79434a44a5252be3a435cc1a6e26e7188899239c35d2310f1aa36c48c87a2e234628ab19238c888e70c14a48290d25e3a5591832be22e97865a8e48ca98e31d28e823e9aa225049493d23a196928ab2163a53b)
(k 8 39 0xaf93713a304bb8ad1ba6d4ca9ad33a5b57925e56c9590523e1325ad3d2a6594b088ea22222718e91072465dc9795f26a21e9b9531054ac8f8d514a26c4a9111d2a08535412e4524738dd26e304ad99d2c24f429c598d719e4f473ad6624b28e92228989b92f43442c7496732a5348693b26aac8bbaaa1075044ed5f33a4bcbb9612aa54d3116b2be59c959311ba9489885dd6b35d191791ae4ac6e8b92b24f49491950c54c595311534a43553d3462e69b8b1136252a194125647c8388294a20a4c93b1d21d2898e30b92626da9e216216659612aa4dc9493117a3a42f4d71c613b57cad9730ee2ccbf91f26e314a194f17235c948bd2fc35d350d74648985f8d720e4648597729e678919b6434958e74944342a68686588d28d311b6294958e72464d46e8e91c68b843d351ae314a494d20e26233cbf1724149590b13b4dc508dd1771354c49b92b24a8c88891944c7485ca1a39cd1))
(br 231
(br 97
(k 7 21 0x1a335c38c47d3d26ea7828a5e26e56db311954c918e90a9a862a6a787d25e57c43c64a2e4f49b8cf11948c7388c9d21aa92862a82316948db4c42fc3450f21635c5588d18a51ca98c90d74447390521a4bc35d291d2ac88293510538c5f85549ba2248ca79292ca4f53114f4945e8c915642c74a7629a2dc8588319660cb693122e65cb38a0ab651c918e32a63a51d)
(k 8 31 0x4ec4ecb99652b256c4cad635c44d2b2163a4979051722926e90d1ce0e72165cc718e94746cd591722e69d96732e5b4ada6e2d64ac9797714a35c5c96d23e594b08e71f43752911346456d550e70b732e434ad92f2e244d491d24a45ad350d74653d1672564dc588e74c4132c58d550c25e5b8bf15314a8893716221a6484c50d35424d4314342c2e65b8d525e41c9b90b2863247d1492645253b1d22624ecdb119196898e353c3a48c93d48c24c51ca796e57c3753525e35c4f4cf1564dc3466aa6243c4dd0b24650c35d112523a471a82149504af93d29a584aa887ab22e6b692923e5dc42c83a9e23e9a85f8a150c48c42d494ec53d1908fa7656c9e94344c2dd2b12336c4750d1ce928a784ad1d13d434cb17242c8893b20a2946d8e724638c748dd45c246989372b224485907256246928a11ba19e8c9171262626588293b13a2b49293728635c988b32165c867a263a433c92a1a39cd1))
(k 8 37 0x16e5189910541c558bd11d3545c9172aa5849793716b4344345b89957c6255910547c4dc82a2248c5048f91126253cb3141276444d111716ea18e908ea1a92882a5225e8c8928dd23289854cdd4d41414949793b53d0b105232374649372625285f8a0abe42cc595526e50c9a9051052e44792f12553c42d29131444529190c944c8f99622650426d4f09f4ec43820e929532fc89a3a20e4c88699210d4751714a232748dd20a6788891714244ce313d23248c929b639c49429e8893524a9891729a564494ab27a474748af8a7a328682fd3b2ee5648ea0a246414e31312ca45cc29553125f48294d1434f4b09591621bc4694728248c9493b2164d4c91ce61829d1924a2c49494323e4ac9e93117e167554a692914d4d45ea22222898678c32228e9070b3a3228ebe95b23a5648392b41428cdd0b1284d7)))))))
(br 135
(br 168
(br 51
(br 30
(k 1 0 0x0)
(br 109
(k 3 6 0x5ac6192513b4c48b919)
(br 113
(k 1 0 0x0)
(br 72
(k 7 26 0x42ca78b727a5b4658d522e5345291d276314648e91251d289874972232958e71192766189590b11a5e8618bb8c31a2858a695548c56d310cb4f44956d2a63a441d1d11d4ec4648e8e744dcf0e922648c2dd1d2b226c6b8c31ce29e4746b8ad1d28592b0d72f441d3b0379ae4ec918e94459f0cb18639c89a1a216828dd)
(br 69
(k 5 12 0x12b0ad42c618e90d717a2b5110b91869188fa3a20e828958e94ec39d130e937432c8e91325639d0d)
(k 8 21 0xd12323246190513248c44c5e8d54943244c9051babc89286b93230c4a8d111a58892a3a13230c4a8a120a3443e90225632cada6224a30c74a222264aca7094a7656c3d8991562f29192b1862468592f1072268e832cab2b6284958bf1ce3552510725648c6191f19e3756b70c252899232765ac978991565c416e24ccb53c9a90d2a64ac1ce92a161ae21659986cf85349914a2e49d8d51d232c838cf5041f42acd71ba1568e85b9962945c855a7619e354588c94c448d050e724a6888e8dd24c42c658e91ba1ec838de1968686b9862264aca70a723a42c53c991d23441f48e9131362e46a8e7494444559235ac2ac85a0a19686885986e1842cb3246264a791319650c7486b92344434485a0a1968686b8b330d9f0641569191319e3441ec9b0be19e618a509b41c958dd097a164ac8990715a5985b9311aa294cb15420c559231863a517))))))
(br 186
(br 72
(k 6 17 0x2fa2829e8b129a2647495917a4a4284ce96d2529288591317a9a8a1a1a12932d3b07d17a31474a2222641c41d3b21a464858bd1c68e871923216828dd)
(br 63
(k 1 0 0x0)
(k 8 28 0x48c9d91d2164644954314241447467a1a4ac474c90c51d25586190b21c738989b638c324718e744c45c4c4db2224ec7492926a414718958db22622483a1a20a41cd10a127a43456a4a2262aca990d1c68e8888e31ce6295e0ad494479111c615e6590720a284d70e93743548694d2a63249488ba5639c9a91124641485861883a1a2e45693d2563a53b17a1864c4db1c61d24a473a26216264588c317a38c86a3a24a2224c8cb21a4146887120e2b4509ae374c71252224f48691923a29c4445991d2fc354a112b324435050c51d2558e715336c718748e31ce8983894325e2ac929132222e48383e9d22cc2ac61a4614a5692b1ce38c6d9590cb23a4ec7392342c38c7497a0a11f4868bd286534828831c639c5f93610b294988ab1d22e48391d17a36c619232dc32c948989d22fc6a8ad0d5434918e3234494718e7314af11312542c988a729e41c508b91a2414a18b118a4ac618e30af32cd70e937419)))
(br 231
(br 72
(br 110
(k 1 0 0x0)
(br 45
(k 6 21 0x44ccb1d22e65292b25e1ec498b9a9a2766189ba862864acb30cb16e868568bd1a21f48e90d2242ccb90cb1d26a8898e91ce30d530e91ae918598cb256838e30c31c62846591917245cdb)
(k 8 28 0x1232162dac288cb3a3a44c54d1ce232468a119215aaa9491192829e88b949186be85ea6a1866d868a0a29a2b494898a7a3a53b0cb24642cac9071b638c74919192415111131ce30c448b320e8686592313b30c4652528229c8b90b1c68e830d3d18a2b46b89297225e9888caca226b692b26e584aa97d1ce3a4654ce91d2fa9481329e8a1282929294d444d0d10721a50d3b12b216314649071d2a689289da86464629071d288885a0a38c144a6871232434829b60c8ad8e32b21d239d131072e45652314a2b2618be8e94ec5b49d92326a6746da622fa5b5050db1661b65690b1d2324828e353449430cdb0b332c8c8e92269e85888b8e7534899251122cc83a1a18632c32d3b18a5fc8892f28223c5391721638d1d0dc32c2cd1329a172858d718a2f45b93b1174345f885a5618a648e70d7196618859131074752308ca164ec838e944442d051c629e22e988c336c43)))
(br 42
(k 8 28 0x2b432cab1ae156588b91132fc51cb71ce0fa29c6896614e09cc310b27c3a4948c348c1a26192b17e9d8738c3276345530d52524dc5c8a520ea0829cab1d28b8e305998626c719b61660c68985ea1660cb38948f62169a8a390b09c8687390624c55885b1e24a4a52316725263c97ad61ce4952b10b30c21c678dd11a2fc558ee13230c9f0e91aa4dc52907504346658c32569d82fcc31323a4738b3216345530cb1aa30ca690d2a62ac918e945c718599231c630cdb2bc2b44694d0e92ac9e8b91aa54c898898e924a9487497a1868688890d4ec4ed050cf2168e8689132522e523113166838528bd1363148c88d0c5284db1c61d26e91623a4bcb395b33a534bf96b2a623c5990b25644ca191915a1427485392f21653c9b9292864aca68e92da5048390d0ba5548ca4a18642c74a2238c53c56d3136cc7)
(br 30
(k 8 28 0x4c4a186a943494cd8b3b0a1962590d0d64d43d94127624c47d53166344354c314f1ae2f48e93b42c44c3b9672ac2768591d63c44c618b348c32c6194e24a39d2b0b313b30c5590b27c4949d92b1562627492345c7184952318623c598e336c42ca69552925b46893d20e47c9895b2324bc4d52b1d219e8990d1ce4144351d0529864ac8391319e2fd3b10b13b30c68aa609b13e928c920a30c5992b48c42c558e945c4ec6195311e1f4599170f66d8749ba38c7f)
(br 63
(k 1 0 0x0)
(br 12
(k 8 24 0xe924a48c42cd729e2cc2acbf1a229c48d2b20a434738a19132162268e84a8de43468d3b14e3449599613b4c4a692321661850cd517d4345c9292a62ac918e945c464989292ee41c5988ba1a4d48988fa3a186a688eab635c45d2b1ce2525048b8c31a2918dd10d13b30d051772b633c5c8d12763a46a9231ba85916106464558c926a2cc958e711348c528919363746b889a3a434618618e94ec3a5110d51d24448e91332c43461a0a19615a6b8b92ee4ec6ea16638e30a513b2e44d5310c63144d87b186464db)
(k 8 25 0xcb1aa54c899291562cc9a93b21a4ac73892a3a276619050d15dc30c89a462462b44a8c5256a686b8ad29e2f4a68e927630d0b1291d235c558c32aa4dc6a90521a468e306a94238c5c8ab36c36c749850894947391726a4ac59874a1629e8c929094a76434cf0e92b2bb8858d548c35494895a9a4d46493d4c41ce959232163a4ab1c61c639d1317729e4ac7191335c54c8593121a226918e34748b1592ca5243e8c91424f4a09292fa2ca4a4a092546435d110cb4d430c3794d14a3247197a165464888e32165648d13d4142ac989b620a9d8a18db25644c73a1a22642c6594725e38d1d31c3a4dd))))))
(br 30
(k 8 26 0x18642ca18a1ace48c74865a2628659cd7113216a98a19132fc9585f8e945c7385090d1566d8558659864ac6d94f14e344b30679ae44c7390d20a2268e8b5a462626a891892a1639cb911f21a41c5b90b25644c748cb4ec42c618ab1cea98a190b2464ad1705297230cdb6dc3a4dd1c62ce34453925286262618830961ec30d5329a186c786b1262a68588593e18642d1711315691892a5624632c5b8e72564d84ad4f13230cdb12f25648ca98db17259898842cad4948c97d27a54c958bd276276868e720a1968e8838e91ce8985590723e44d2312529e45c3d8c336db71ba38caf)
(br 63
(k 1 0 0x0)
(br 177
(k 6 18 0x1431560cb59cada262cc91897b1e1569d92b17f1234ad0b06b9562cc89aa616e32cd11312ce26e5995330c4ec858e927c2ac74a2e29e45c4c8c336c6e8e3)
(br 113
(k 1 0 0x0)
(br 110
(k 1 1 0x10b)
(br 42
(k 7 21 0x19e9d8679ae2944ed1d17214aa7874a2619e30c528932e64ac89873966415851131a23a4958e74c444c9592541c49468907226918858c31d233c468bd2324744eca11232fc2fd050cf43445d2b226256648899191d2558e70cf2262cc959ae458989231113a4838b325623230c8b8ad1a28587490b5ac3a4648e744c35c858cf1865b4a685d0c3474869132aa39d2531c4ec2853129e30cdb)
(br 12
(k 8 29 0x50c2dd7331626c3b88731e59c4f91d0f644c598d71ce2766795f156156b5859aa620e2ac9313b5dc29e659862e653432ce91262cc3e8c31a28585990b25644d230b994335c5395320e4ec749492264649888995347468889a1aad8619311d223e9d90d20a2cc89861855a468e92b0c342c4a4535252322f48997239c30c679132566b91624a18c505191924446b8c32762328e889a1a26c958e7028a5630c2e4e945c32d051232269a8838b33141322c4d717230c9da166388c8a117253cdb)
(k 8 20 0x19644c48cab2a61a29d8618d61363d8688ab27c5992b13b1a233c748ab45c3a4738b71864156b0e92264ec8c9310cb4746893721a4ad5b050996344748b91aa1ae91a1618629e508ab36c54c618868e922e9d92310e2cc898c9098a868c8838e95ac9590b12921a2f4b91132463a4ab1ce07218a5087b36c2cc6792b2266b9162524c48f9231114ec6b90d1664744d92b0e923a324738a744c48d051232269a8959071666282cc919ae2e4678d12768582853136cc7)))))))))))
(br 177
(br 186
(br 72
(k 7 28 0x1d21d2639251a2414868c91ce45c156658b730c5f89f1622b445c73a562625c888865a3a838829662f46b8dd0bd15a41caf8dd11a3a5230b30c932c6198a24616e958e923224c838dd54c474949191a239d1311d15a4ac8c8c51724ec748dd42c718528b920a45cdb)
(br 12
(k 6 18 0x2163147490721a44c648dd22e2cc44cbf0b329c7389796b24a1dca190b26e4ac494ad0a7434a68b332c2fc18ccb1666188693d15a374d11c629e4444c90521a45cdb)
(k 8 27 0x12525250c9792b20a4447384152b4ec444d113e26a20a95aa645c5ac5590d30c4acad94d1d23545ca163745ac898c31569182accb0ee25289882a5642c9196708935c534c30e945c30c9f1ce20e56cb58cb16b63c5b9a325e45c9d99e0d730c89aa625248c8e9112cc39c598ab2946e8fe38c20c4d8a120a2648b9b6196444978d72ee33c839492a62cc9292b13644c9a8c314920a9192913536c3444a48ba564947491f23a33c918ab0992cc6194317a5b8888c91ce30c6da322262626d8e73146e8e3052a324948b93b1863750b31c42c5e8919723a48390d2263246e9171662465f85994e39c1dc4bd432764ac829112162845999618a0c6658b330c4445693d1ba6888c89d9562cc8993514147450d6b22e57c444c30c32229187393628217a95a0a21a4648e8bd1325848289da222cc43543186b686e8e720e628598c319644c6292b2229288c92522e30c9d8dd42cc71c612b53c5c8c336c25)))
(br 21
(br 87
(br 113
(k 1 0 0x0)
(br 48
(k 6 24 0x55867a264a4af9350f656c5f8b32d635c2ad232322dc44d5311d2a69d89f1234ac32c83a0a39c23e319232d627c5995330c2ad170e718619e658e942c2b4508b92462ccdb)
(k 8 23 0x32c8986793624c958b72d639c1bcab0992569d89a92b54c47c599672522aca99861a22cc8393e13257c618b748c2ad171530cb4ac8b89f23a3a50b06f22e264619b616e0ba4c8e91a22e4588892862541d5190cb4342e44a98a1d231452a162564d85986294221a688bf2b4434db0db156204828c914a3a4bd0bf1422264088311e16e4990d1361a2828e711936c36c508e720a4a84d9ae3e8749ba2562fc6b865a6e24c6a861a1a374265132461324d83b90d22e5591a0c86589a95630c859172a64ec5b8e920e2cc828948934ac6e8659134342b44a8a13144349590b0cb3a48991a16e42c9d95b1412ad231131962fc598b725639c9b12529e45c619b62162fc6b8b318639c6da321e88588ea2648c3b95327624a95883a0a14a688a715330c42c9f12545c4947396625242c61a8219644c95a62142374679d228630c958d143456c959b625630c5e86894a36c738e946455)))
(k 8 29 0x15b05ca86658d71ce2dc2acada4631659c9789307650cad8cb1cedd88984e1432cc4986f1ec2fc738b7246b585c93e45c2cc8b89f0d6618628cb1d22ad3b1131d243473aa6196166829254ac30c5292b24633c7491d1ba858e30c529e4ec619b61864c45c8ab15a3745083b11e2944995b24641c898772ce42c0ecd716639c494a193b1a230c5c90b32c32d2b0cf17e2cc958e726c30c4c91736c32c9a94317230c41d2316e23a2e4838a11322b45594d2b64143d83b13648c74a76276a9859a56256528e715929e30c4c9b623a30c52a1618632c899ae374611c63f819))
(br 72
(k 7 23 0xbf1b611a658d725241c9e8e914146430d790bf45c414d111129c5342ea4a2464c4409722fa4148891930a172948c291a5247d1c62524f473a2622248ca39531724ec50ca6ab229ca793d2924c48c8e91c6216958a79b6344ad0ab1aa2dc50d130c34444c8db1924145293b1c65e8958db19644c94a1a2764f4918bd2224bcbe8d52e227aac85f90751ca695318a5046189da164348b8e34743a4dd)
(br 60
(k 6 22 0x18e6588d24a2468291d2b659c8b8ab17a37414a9491d2ce2344d9d22626288ea322da4f49a8e724a958569254344ec958c354c354355251d246473a261863144d8b9232434db1c624a2e4568c314a4ec8e8e919e3750b)
(br 48
(k 8 21 0x11348c6594314330c30d5311d42c494b920a434434659531d242d3b0e921a8b8859134ac30ca51ce16632c618a71426b8e30c3132494db09599618a858c326250c5988d12511a8891308d27a8c8469d21aa234db0db24a2844c8e91a229c5f95a25236c9591329a50c5297a19620e9d9231d245d1d1c61963148c9291622b4898d5434af0d51ce414619111963a423eb892b22e4d4a98cf16648c32cab1862f4b70d5276868e305c94230cdb0c91721ec568a518636d190ad12335c8e89927630d0b1071c62dc9590b1b639cc531c3a4dd)
(k 8 28 0x2560ab4aca192512b464628d516e6589592625e598659a22568b825443929156318b322e6195f09b27c1c45ba462464ac61aa61961dcdd8933362cca996b2562346489914e34473a2629e3545c9612d61ec9d8c31666d8e3065a56256a793b1d23548b8b92463446184d93e41432d1d42c1a25b8cb08336ca085f9361c47386d8ad2844d5291923a44c47491a1a220e9e88d29a828898e922e30d1d13b43414a1d25b99653c6495b21a4ac739171b62766188e1a22e4568bd14a30c6da3217a39c508db3146e8e31231724746193b1ba8598e27a2d66d882a8265caf868a221aa8f8888db4c44acc511150c858e32261a238d170e3222948949d20414d45e93d4641968391126a2fca68ab226234988cf14a48c3a54117a3144f8a696630c5250b22e2c471a3a1d26e86a86598644ca78ad2523450d08926229a589412ce0e2284ad1132543a54922e21695861a321866d8d111131450d0d49455))))))
(br 231
(br 72
(k 7 22 0x434a18bd14a2e49186a8ab26e324469472924c5132a63148c8e714d3a428665a222fa2f46a93d21a534a99592d661868a0a0e912356c8c8cb5248895925257c44d4722e534a08c34742e42dcc51ae444658d125e354474e91ba85832ce918a23a838bd1723448b8dd25641455a7638c4ec30d3d292464db)
(br 60
(k 7 25 0x27a30c748bd189474868dd2dc9b8a0ada36c48c48d2b65c48c2dd9725698873a2626239c6d8dd3142569291117a4146ea6a38c30c6893127a2944d8b913733c649171ce374478d522627a749072923148692b1c6a1850d112264a4958db4642928e88d2322f4a99612fa324448a516e23c5c8cb18a3446a8e92763750b)
(br 42
(k 8 27 0x2ac26ca199e51c9791f0c514a2c45e8c953c9589596e39c44cbf07d14e344b30bf172355231291232ad41063166618618b74ec4ec858b31aa4bc498e720ea988592327c3a4618bf45c26c9a892a864ac5e9051ce20e5b82651d4ec4ecc30ab50462ce91251d248d110cb1a23a43446514a2f50b0991aa444568e91ba46874844a1639c5e8dd314474478e925644c73a325786591323239c7489ba3a28646495aa6256a0850525256918958ab4145acc311d2824d4948c34ec50c474e918635d110b7196444c194325e2f46a93b1ba8598e38c28449461a9e45c529b620e494284db20a1ec49861aa61b691841a8229c59c9b17a2627488296637418697a1a21a89891a5228644c9490d26a8c8829131ce958988e71b6628899ae14a2dc628cb28e66c4d9732b648c598c34742dc898e918a30c9d95638c24a8e91125e314748d542c8b)
(br 30
(k 8 26 0x6a86799618a7490d2564a482867a32166a985589b24c738959232dc5ac6598623a4a4c788313e53c4992322e54c559134ec4749294d1aa3a46492b1722f4618d142c7189d89b36c444a98ab1324346d8ad1aa44c7188c9d24683d89316742c898e71662268e889a7a41486865a521669786591363c39d1f0e916691850ccf1ae47c918b91ce2fc869362822cc9194324a46473a560c62cc9198625663c618bf4ec30c55897a164f8858919862ac73aa61d22ac9d8bf45c71838d4f1866d8fe141414618d516d444a6882956256568e917a37432c74a3a252868888bd1ce6288e92b4644743253521a4a48c8e744c718979372626d83151d2fa54ca189291e286888d11963549d8dd42cc7)
(br 63
(k 1 0 0x0)
(br 12
(k 8 21 0x11109f4ec4a52b2462765589292b56c498979d20e94ed1d0d11d22cd530cb4344ad19067a4a29ca78e91ce898a18d516e2ce619231d23751705e9ae2e42283e98a3547493b1863450b1c611e26cdb0c32a62824c54323a43439d1309511a74865a0a22656c959562e61ce899360e248c7391d2265985b48690523a2dccb1132ac738d70a530c6e86e97a3184489f1d239cc511d226254868b914233c739292568c8828a51424645cc9b36c7184c9532c24a49d8b91ba3a46aa164589e8d713d1864d50511a4c42951129a222568bd0b93a44ad191ba2562ad0d0cb2764d51d0ab1962cc5e8e731424a9a94321a4a48c8e744c7185c93136c3448e89ba2232ca394325e3549d8dd42cc7)
(k 8 24 0x12b32c929232a624a6a94d15a444344c320e3a4868a68b0a622f46e9490634944989b1ce24a74859a56a18e314f36c4ac5599725e53c4ad732a657c918db0cb30c6e96e27616e7490d2262846892b1ce38cc514325639c9491321a47468a3212535c8c8c51962e48b8d51d24ec618a11a28589892916d4948294d14e24c39d2b12526c568bd1ba1422b50d10d44c26ce90a51d22cc6b8c347444c7495609b254558e91ce2dc6b8d10cb1d2528bd2e221c294c318c2ac598e919239cc50b719e2f4739292568c8b995326e464919b638c23a6b8b918a48c588e91423446e8d542c8b)))))))
(br 195
(br 72
(k 8 26 0xe91ce2fcbb91f20e66cb98a396653ca9895a32262af888a861d29d85b91921a3549d9862864acc511d2323a4838d713733c6a8c921a4ac5c99624a57c678d12322cc628c91ba43473a262ce16e9292325e4ec8b92b2a6414b09291d23546ea1624626c414b31563748692b1ce2fc17e928e911a314738d144c3162e4868c950c9d92b32c32c559532c23a46a9052523750b07c32c8892b1d225682895a3226232c8e8fa29e2e48cabe2566287491a276618bd1ba232868b692926a19e8c90d1ce8988e9112322e4a99052c24a46a8e91ba8589e0cf44c6592b21a29ca186a97239c33cd70cb50444c4c9a2196222a1ae6286618628c31ba39c6ba162162ac5acc31d2a98838e94ec42c55a0a2d84dd1124a3a4958c91ce1968e8d525223a23a74a761a28288ca1a3742869290d1d239d130c51ae2e4528bd132354688e91ba8584a38c30cdb)
(br 60
(k 6 16 0xac8e715944433cd71aa29aa990507d20a4ad3b0a49d28e88ca523742cd0d11d24a3a473a2607d222929192c23a45e92b1aa414948dd42c718db)
(br 63
(k 6 16 0x919070d74ac584e911e354192d198f16659c959961ae948dd0cb2528689b9472a6524a190d2324ac5992917239d1313717a196558711d2584a98d520a4a46ea1638c4ecdb)
(k 8 31 0x1d24ecb591f1564346e8d126a2fc6b92b1ce2d64ecc30c357c30cc50d50634ec9b98f15a59c5992b21a6588e858a4a3a48c8e744c504588811721c46a8e9132284618d142c7189e9b6098a6a889592ca45c30d1d27a4944795b1365845c8ab256284648e70ab4146a895a5225230c55a4637415a958ac996868648929aa2cc6b8e744c18a5b8d125e1ec508679d23546ea1638c4ecdb22c4c46591d25246430d231664bc54d0710744c5e86795a354474e911911750d0d1c636c23ca18b92a62329790d1b644c33ce910d5844acb09432269e88e9192c2435071c62229488590d2624d4749aa2323a46d92b21a5691613d41c5351115a36c718e90db43436d1913b2f438d2910d18638c589ae2325b49aa2625e4ec9892319e29471a3a6388595f2c2554a791729a52486873a5636d250e937455))))
(br 207
(br 51
(br 99
(br 109
(k 1 0 0x0)
(br 113
(k 1 0 0x0)
(br 42
(k 6 21 0x1566b913276354748bf16e18f44ca71052e4528d115a16e39c9b1192f46e90d08e99239c5e8d510220c4d8fa2224146a8a51a26586b8b330c50c294cb23a4ad17)
(k 8 22 0xd72cc42d2b09b44c9d8a509b29c44c7d10b1ec2946a9960a691865b46226b589593b2ac2ac658950f625e238b711a378859862268682ad1321626c538929961ce6889d95a4ac6e835d0b1963e89190b41424c478de1a235cc3113434370cb21635c54d1d2d61ec9d92303668c498ab12b21633c918d717a1f46e8de0c632ca706b19626d131434344eca195325257c9a9190cb1262fc478d114e2ad131364ac8289d8589ae3750b1434343710d09935cc32442dc558932464d48585cb4230c4c91d276375170631961962389b2762dc47523186106172748a117e4ac6e8c921aa18ad92325644cbbb2e1074949dabe0ab35c918c32763146ea160c8498b31862acb691918a196958659361623a4738c91aa8984952357c494688cb1aa4ec628dd42c3d))))
(k 8 28 0x659431664a497873a561662ac89a462564993511325650c4fad6232618508a998a32c748d11ba27d0b0cb07b2ac4991a0632dc5990b1ae2fc739361d24ac5f9531869d8748659722644391d27637473a2e38c4ecdb1372464ac929131963a44652920e1664789b0c32944a5312c216e42cd517213e2242c8a723e26c509071f4568a19ba23a3a4898c92b233c438a518623a8592b1ba39c2849591335c1911120e494748a6ac232c475231352166a8b90cb4a4568a19ba2a88390b41447c8290b1d22ad3b064a263550d1c62766d916216494749310c544c8f93b2464a46a8c917211944cbf1a24142ac8ca562762e4828d52165b895a1a39c50c216a18cf4949193b21a618a690d1d24ac2f87719e4ec918dd1ce8b8e313136c91))
(br 72
(k 8 28 0xa993b1562f42acc318a37486873a5624a354468c51ce3451309da3a50c8c8ad21a44c948b325665845d3136c718478559962dc918a50f62646893b1aa3a46ea161961965b8ab2d64ecb892917160cc794918a26cb995320a4349588e9664d44a48691911e26c598a71ce898c3092a6e48c8b9432564bcac93b1aa3a4828dd42c7189d93136c430b322239c6b8dd1534749490d16b2524946789929e34473a2621a48cc30a1a4a4748b9232564bc6a8dd1d2858839112aa2f46e94d4ec42c95a0a38c4c4db0dc32c8c9312c22e4948ab123494958e71aa3a48e88e8e94ec30d050c3434354748c51a239d1313136c718719ba25635cb09532523442f4b9276354748dd42c250a72562dc858bd1722fc73855885a226b874a7624659885986172a186190b2629b88f92b1d2a984d51f4144c4db1c623236ca1a1a3745b)
(k 8 25 0x748cf1a254c5f9231663748692b1ce1666b83b967286434649372e630c599292566586892529e3a473a2617353cdb1c611a3145b47d1722f46a93b1d247468a161d24448e93113b4dc6a9531664a4959352462ac33d0d1ce1aa54c868632762348c8bd18a618959ae19224a6a8e744c4c49d9b638c3146b8991a23a46aa161d26e916222474829311ae42c95895a0e2f4568d522636c7189b9d225e22ea1a1a2222229890d23a3444c98a1165848592b22639c508db4642226588e9d242c94861a322f4958659074142f4748c3106325430c34346d8e311919650c74a266383e90b15a534899850a1474a490d25636c73a4a1d26e8aa22648c48d5f2da414868db15f23a9d8e3046a2214a658e921a38d431131c63752915315a4446a92f1c69a8a191325639c6da321ae23c4c905172474344b7276354748dd42c79)))
(br 21
(br 60
(k 7 32 0x11f1ae524a093d0f623c5690716e3542e52520a56c5991d12626c3552315616e7485ca324a48684d9054ac35c41d23256a989293b0b73a46e90d256b58678c91d239d130e91ce6289893b36c718618d72a62947484f972414465291aa3750b)
(br 42
(k 8 24 0x2529289b1ba47cb093120a25e9d923226354315070d550c33cad0d1216888929232765588e86aa4a7485b86aa86868839372822b2929052862e4414d50d54c439d6117a37456854cb73a42945e91d15a414468bf2fa23c648ab2463551111316e49485a521aa57cb685996e869161d25ccad9432264ac73a3224624a898689d247cad90521a4644444c986216958b709333c4450714a3742dc46a6220e4d84ad3120e14a4489b23242c828828be6588e92322626ca18e72cc42c6e8e717a2ccc531c7184f52529a4dc388c5232414db)
(br 30
(k 8 20 0x2a648ccf1232cc438659ae1f4528b717239c44c9318618650ca789b25244c9595319e9d874a2e16e32c598ab162354748dd42c2dc6592b1ae286598ab2460cf494a78a71ce89835cab54c41c9310d30c4ac618e91569d8a78d71d2174618d10ca2f50b0b71962846a91315a2647491a23a42c7492b172434738dd31442c7490d1724ac5e8e7464af0830a532c9a8ab0ab48c958659661964acb72be2d6618738cf17a30d1909917232c6a93b1a23750b10b17a374868b31ce6298e38c4348b91912b494db)
(br 63
(k 1 0 0x0)
(br 12
(k 8 25 0x11d0fa928929aa41c88888a862245894d14a24a4a89b0b32f444cad0cb3a46e85ba1a1964bc569111d23748d0ab2163a4868e71ba628618cf25644c5e8e71d28c850c85a2229a928cb25241c5989b9434f423d7d2262266a8a69d212542cbd1311d22e4538cf1922845591317a9d82dd0b276354748ad99621694a3a1d2568859ba20e32c5685996e8691622650c658b71835b432d670b753cb988eaa619653d970cb2cc48ca1ab64ac4ad0511343432d290cb57c2dc6b92330c2f4678e71868c8284589ae2e4618d52763750b0cb2262ac598e7314c71c61551bc508a5232414db)
(k 7 18 0x2623a4678d11663748692b1ce35c5f44a53126e474a68c915a4346790716665833d251ba4348c94f0fa34473a2616645c619b638c17a9291728230c588d51d228468a1611d2da524a9a764ac599130db57c4f49593118b65c89a4626e4346a9131d2a18be8c3246a089d95f4a444c6792b1b68c86193b15644c6a89b1ba9a835c9919e2dca99291d23546ea1638c8b))))))
(br 72
(br 18
(k 7 20 0x89861a864d46e90724a19e4d92b1d2414738888e7252414b31c61866d89288d1362b4bd16d2865c89293121a584435291115b44d9351115c4a089e9253a42e49e9b65b874830d3729a5ac8ea2236c7394131450c898e71b68c8a68bd0b32e44687b1194a4a992314a3446a93b1d23750b)
(br 33
(k 7 21 0x44494885a4a5541963eada20aa485352550c3883a96e28626d3d089314495130c925298862a6a0fa8c8a191129a4ac508d52b238c898b11d2468a78db1d2276b592b1c644c355251ae33c6895a1ae2b46a89914a414628db1c64ecbd0cb1b644d0d0e916e20e9d91328248c738c317e2c45e8c51252cc868e34743a4dd)
(k 8 29 0x16e1369d91d1aa1725e8c51a243433d131922fc5391714a4c450c44cab17e4349590b29a53c3b8c515a59c5c8d732c738858a52c22646a91f2d61ec869532464ecc314f1866d895923172344528a713254c8e892a2639c48cc31b6598e30d7105534b092903a5645c8a7afa2acad826a461aa9e862a6a0b41f5312763a44a51911936c7189ea262222dc6a8e31a23a48d088a7650c95923166226928b11d238c5f8d712333c6286a9723444c95a0c54946d94d2925acbb9292be51ca9917232286a793b2f44a48c95b22650d0d14914e354af96b252564a699522e4ec4dd4111930c868e34744f0e93741326b867a262dc688a719247c62907067a3a7487494a4c46e9051312162e48e94f14e44cb310515a8688b92923a35485947132344a694f0e94ec494b91ae658e709b1726d8e31352625649d9231a235c6d8bd1aa4344c8e330c1f)))
(br 60
(k 7 21 0x13635c6e93d21a4a48e8c316636c26d2320e0e94f49590d1b64c48e891b2e13b36d5f2dc57d6b12544c3a4738db3144948e90515a444978bd1ba9a8e314d22e4c4294cb2923148392b2c244c9e8c91d24346e8e71c6a189a9532264ac738c31b68c8629052322848e852a223446a8e92763750b)
(br 42
(k 8 30 0x1ae2c4a191921a4aca788f14a2841fcb717a1d28b85b98a41453cdd09b27c648bf10d1ae44c8c8e9276558578bf34445c5b94e0fe42c8996639c2bc2bd3b2561f4928829365f4498b313750c2bc6a9720fe24a858b3474564a1a1a35c3547492521a4ac598c92863451332c45ca68c4a9e54cdb1c61191fc9191f0cb4ec6a8a6a1a2f46d8e330c2769b861a86414534b917a16e35c8390554c498ab252156958829662b43a4d51052a64a5231232b632d7d0d51ce8988b8c51ce464619431aa868928ada9e6d8dd1c61322dca98dd1d23550b22c5b49a89a95a4ec828bd1250fa56482aaa26aa4894aca2e25b48b94926a504738c911a4145e8db5345949aa622564ec919132864a48c93518a9e8959730c950c89a1a0751aa5088d252534889531d24348c8c517a29471a3a374c7)
(k 8 31 0x11f2622fc898a71a249497937186136a184d8ee39c44cd712359c598628b31ce958b59833465f4af96715a1dca690d2562cca189594321a5646193b2be4751732c22e9d9b621a4749e9232aa24653ca4943494b5891a821966885e932ad8e31111ae2f4a981c4893142ace9172354508d142c14a27c58a6e33c5f8d716e45c5e86194d1aea99611564ac438c91ce1868288cafa2a6598d51254a4474a1ab6186354948ab48c474648e744c4f4b6949186464a1a1a232262a79252d66d8dd1c60c52dc4c8b11a2374748d542c8b))))))))))
(br 168
(br 177
(br 96
(br 72
(k 7 30 0x17e29a91891a224a45696d2fa1062e46b91324a1d445c8d17e3a44aa322329b892a6a322654e681d05a134688751322dc618d522e6e42e9412fa464468ca222464559915544746a94223247505065a3a14a8c8c312a5f4b09051c6554a69922822cc8f8c31d24ac988a0a3224682a7a1c65e84c51920a868e710523a6e84bcc312b45cdb)
(k 8 23 0x2c29d9070a523e6589ea5620e899311aa4bc738899291ba918aaa8638c374e91532821929e8c326e414aa96125243473a3221a45cdb0cb20a36c6b8aaa462b4648e322e8883e93d0ca354a695518a2b44dd0d17a92848d4112f2328594f09944cbc8d5099584538829414ec29d431134c43550d12323239cd11073a47184350512342c749311c639cc3085a324d4628e32463244ca222324349d91d2223a45e8e345c20c948659563149e90722e2e4b08bf1aa4dc2fd0d17a9285e8c320a4648b9b60c88e8d522e38c48cdb2c2534859291d244441c889924345944a50d27a474988d71662f444c839922fc6da321791a29d861a462cc6a8bf22e36ca7a0a246464988db1c64bc89925256aa8e70a737455))
(br 81
(br 110
(k 2 2 0x8e8e9)
(br 115
(k 1 0 0x0)
(br 72
(k 6 15 0x2463a48e892a26166888db0e92ac3189899217e62864a1616d2829294229a86888865a3a44c45cbf29e23a838a1a7a4346d8d746435c5f84d9a238d05)
(k 8 21 0x1231134448e8c51252fc4d492a6e2268f8918db41c3450b13122248cc912527a5f5550d727a5082fccf43450c5991125e5fc528d729e4c44750723e4f453cdb0c34351910b232232918db17a2cc6b8e341423a9191326e4446d8bd089a3a559431111d2468468bf31423a83a16099284889921aa45d0d1772464bc30ca51ae53c9883e91d41c4a51f27a186868a79b68c86b891a0e2fc8591d16653c5e8db22e38d050643a42cc89a22474494bf10732c474c92861969588b9c622e6d88e8d11928588886aabe868b2850a3a4945c8ad1d258486a3225e42c344c31ae36c598e325253c8e8c921a2c45ea0a1e871895226294558a71d22fc6885f98a2c4504b90c532448c9eaaa17e344ad1110bd414748e32561066d9431929b8689131122cc264c916235445cdb15a35c749422922649892322e504688e92344dc82a1a2c24348591329e2cc989071ae4146d8e946455))))
(k 8 25 0x42c828659b650c628e926238c4949190541c285131112464947194325644c56aaa20e68885a1a26e56c918b920e44c5e8d71662846d9054645385590545c2dc4bca715624c6192319e2648b99216630c558cb2fc3a4dd1ce5788c8a124642c4d8839ae53cb3888a861563b8829661968989290533c44c9d9232fc42d2b1231563a48e92b2268b8899c6142414db0e318632c4c9921d26e8e71411d238c9491126247c89820cd71b69197d0ad5542cd4f1860fa1964aa0a20e6890d0b708330c5e8db20a8c8a70ab20a8b84c8a713e1ec5994d2d624c918c316e45cc90b31862ac6597e1d26e8e72bc3d)))
(br 195
(br 96
(br 72
(k 7 36 0x11d1ae4bc475312da294868a715a27ca68b117a3548f93522226aaf9550a74dc504ab0b323a35c559860c930c27cbf136504568c523442c42c83a32378889171920fa4f51d18a9d82328b93526253c5b9922cc6a8ab21a5086b8c348c464859a23a448c4f4d720e4bc558bf23a29d051ce20a474899ba0fa374990bf0b142c8890d26e156328869ae2f4aa8b91aa39d2512938c30c8c91714226cdb)
(br 42
(k 7 25 0x27a4348325e4c4948652be264588d526a0cb4646b8e926a4694d1351c6354bf10724a534978e31563a5231191174346895917e36d0508d13d36c558e92565b48590d26244c6b9420fa2ac53c8d1422fcad046a32444c906491944c918b116e30c85889a1a4a432cab1aa31471a3a1c62ac748c920a5e89d9131b64649593124aaa8e70a71d244cdd)
(k 8 22 0x2528c92f13741c6e8e71614148f86e91948c1f4b310b4346a8a790d50c5348590d1ce688859d225e48ca784695a3151110b0cb474988ab15b57c8295927648c748e717a8b88e9c614948c858b908ca86418a72763a4558c91c639cc305ba3a232678ad17e2c4aa8bd1aa39d250c31720e4a289295a2f48696d36c47cb082dd1d41c869051d239c6a8c31c60c34648e93b26a48c748dd15a85882891a3239cd111921641471a5e11953cdb14317d4ec475132b239c918db1d22f471a2e23e4bc8c9232524d4a08c515a5643151d0c52651111d21a32c9590b142314568d517a1726d8e74943d)))
(br 81
(br 110
(k 1 1 0xe9)
(br 115
(k 1 0 0x0)
(br 72
(k 7 20 0x22e15635c8b92f4442dd231b6226858919d24f427a5fa3a12548c8891d41c57ca093727a4d49190b2524ac8899222e16e929131d242ca11312be868898ad92350c48cb30de4ac748cb2162b433c59d4f23a3148d0b326c4753117223a50883a1a1366b8db46436c8592316635d05)
(br 42
(k 7 21 0xad1aa1022469e93220a30cd106aa4a3a4b91073142942d16212a4f4ab0d51b65b4599311562c46b9131d250871888a461c65f90b14a8e85f8b720e44c6893713e30c4a8b9162534558a51344dc8297a1a22fc98925256aa88b9551172fca09231a23a48d0a11aa314688b94342928e9053242e4474bf18a2cca08ad14e4ac749250ad344508db20a35d19)
(k 8 24 0x2468895f11f494b693d12347438c9292350438c89aaa24632d0b12517e36c8ea0e16d4949e94211117e9ba1a1171111c51d32444c678a507d2cc2cd0b2463a46b93115a1923884197217e2f4410ad3446d8a146430c558c9246284598a72b24a48e8bd17e35c71a0a14d04d2ad4118a4d4ce8a0a7a2b44f4650d52822c4a106aa4a30c658a757c33c315112fc18a558bf4742942fd132f444c718e923428492aaa17e4a42ad0b0c357d0d0a1246444c90d127a1868e8c5252142748be972226344a492b1724c45095a2f450c928cb26e4ac8f97e222868d71b68c88588ea0e1a2918d51b62f45f8d71c6828320ab14a2c48ea462fc948bd11a47c9897d142354618e30a13a44955513b1294dc85a1a10757c9b929282444c90a11566d88992b2ca47461868a4617a5c8a7917294aa8ad91d5b448c46b0a23a9888e8ad41c3253d1114346b8db4641a26585298623e6d90b2324a4918d74143d)))))
(br 186
(br 72
(k 7 25 0x42c5b88d25644c4c91f0bf45c2e4ab16224a5e88e9864ec718db1553541f4e90bf2262ac8ea222221929ba9a113494495111d23248b8e323a91841d192824ec918b31563446b91f15a3a4928db28442caf91925644c6da1a23e48c9a92f23a29c718d7414738dd)
(k 8 26 0x46432cc916622e9592911942c42c9311f1926188ea4623225686913246468234c950c464a10a13a45248c9234142b45f85c95616e50955494738749ba1ba414889c62466d8b68ad27a4d4888ab11a4348b891a0a28665886a6220a508a79b64747186591f22e4ac7197e1564ac719ae17e465130bea3238c5e8b1216354c90e9374739161d229a8890d0d52fc5e8c91194f49a891919474324a10cf2221068c95514292868a0a102314e309ba8a6d8928cb21a41c828d1172858e71ba63831474a22434325170c34742fd5f052a324d48e8c942c53486a0a226918658991a23144a8a123229c4787d15a6b8e70e93743146e9c62466d88596d11a4f49a93124a45c8290d10528448cdb0db1d255850a3a38c30c988cf25638cbf10b44c44c718c3216354589921b638c568b111a26c859051d25e88294325638cd70e9374739160c87f))
(br 72
(k 7 23 0x8389b8b720e3292f25645c2fd1d28230c468a09c62466d8b0846a4685847d1155442c48d171b65084c55f2464dc719172c242c94955324234e9055a6e4c44687b20e36c508d52be8686788897e3248e8d11422165b8b90e945c42c618e920e52883a624346da3215636c254e321620e6b92f414738dd)
(br 42
(k 8 27 0x45c8e8e315644438cbf0e324aa0883a62156948919923a486842d0723e4446d8e34144449290d5544445296117a504478ad1a24946d8e94644ac4ec47cc32fc4dd0b23244c35525052a322e46a9061869189e8e918a2b4991311aa2e45f8c5284414d11232322ac7188f1d22849ea8222624c688e31d28b8919b629e3544c90514a38c30d23282344444949d2468858b313230c988a726a4a48b9923f8828a292b18a5dd1920e2dc948b312533ca68a28e948c494829291d2ac883a3a23a285310b12e4314748a15043a4ab22638c276618e30ad32c6a8a113b4144d8b32fc4145e8cf1c66b88892b232649161c6414c19231862344dd0d14e4ac74855ada21a688678e920a36d1912325636c8b895312734408750ba674948d523a534868bf49436ca986514e4ec9591317e9e85f9052f24946887d21aaa8749052322e45f97a0c55343151d17a4f4828bf1c6a08558b321630c5e8d5324c71ce1163a4dd)
(br 30
(k 7 26 0x4748c96d27a4eca193121a2826a8c318a2cc5f8bd1251565ac9799e23223a839923a42fc8c93b25e26445cc92468885c8bf4a44348c8ad18a48c7491a20e42c86a0a2467188c92336c4741728594248c7487495644c294b311930c284d72621665392911d434718354c324a2dc6797e1ae256659231263a4988e32264684a8e32168289d90534448c5590b1d232471a2e2466d8fe39c3a4dd)
(br 63
(k 1 0 0x0)
(br 110
(k 2 2 0x7490b)
(br 115
(k 1 0 0x0)
(br 12
(k 8 23 0x464a095526a5b432c9d91a4a4558d70bd4149288b87d2e498882a1a24689882a7a262314598d72844648292315642d1d0b31c632c618b71aa2e44d97e222234628a11323545b90b3241f48e8a0a4a4a45687197e2462ad3715f2465e8a4935234495551554344449199226e44ca991d21a4a424cbf17219e6b8db46442c598cb1b65b471a0a57892891a7a1aa5096d0bf4746288895615a858288a52f4226719172163448d11132433d0d0a122215a3a48d1921925f89b1b68c847d0724623eb596122236c71a0a638868af97e24c4d92520a3447488ea0e20a6d8829c63254d)
(k 8 22 0x4944f4688ad2528c90d17a2466d8a723a314504b90db1d2558e30ab35c2353112344c4c4628b31ae5085988e98638c658b71aa2e4bf0b318638c8594329a3545299219645c2c28897e504858e90ab0ad48d25091a4a838b693d2842ad550bf2aa8689199218a2b42b4bd23e4c4b695527a4348e88ea5e106928a09422226d8e94644748f90d23236c71a0a578918a7afa4743a46588f2fe53d1317e11d48c658ab5044950712542c2fd5502fcad26a9294208938cc90cf2be868468e90a5444508c917e8c88891f21a4646d8e3414c7)))))))))))
(br 219
(br 30
(br 96
(k 7 25 0x1474648291f29a434618a6a6e44c9894f14d50c415352c239c718a696b36c4349891d354594e906ea7626a8986ea86534749414a4286a793b2b2474a08c526a2b51111d27a3549a90d08a534568bd1ce9289e88d2ca584618d11564d4a695b29e4349895f21636c82832d051725f4558a119244d3b125504748bd1c639d17065a32192838e9246474628e30ad2e4284d720a39d2f)
(br 81
(k 7 24 0x6a93522622e6d8a516230c74889a524748585691d4444756d1251d247456a9a23a4f46b91315a558958e33242045f97a07d4449285297aaa8958c31b645ca090b1d24686795543426c4f4cb20e5043e92514e2b4444e921a1126288997235c325310bd104688408c92c2508db46448c68868a1643432cdb15629c6a8e317e3245ea0a1d26e8e7)
(k 8 27 0x2848c8bf1aa25644c949923a445c749192be5ac9d90b2262b44344511d3244ca2221a1968c8ad2463146b8e923434453d3b16629d0512b1863a5410e93744bc8890738c2844bd1920a5acdb1ce22645c5c8d51863146895f2821868597d142324494cb117234444b89492564d4538d127a4c555117434748858e917e1869190d17225214488a2635c475310821d2508d14642cc859194143a4dd11322241ce311920a30cdb1ce1589285e986534494a11232ac3551d226434445790cf0de222618e32fc284314ab26448c6d8991c65e5050d524620e4c99222246492923156284468ad2f24f5550e320a44ca71053441863a51920a474679131c636d1712320a4649e8a11d220a4d8ab50426c658c31132ac7488f8e9284554a71a24c44450d11d222142468bf21a44c538d117a8c8539c617e38c858d1414444719071622ac539921563a42fc931c68b84a88d18a284db0ac3a4dd1ce3f867)))
(br 72
(br 115
(k 1 0 0x0)
(br 45
(k 8 25 0x1290bf45c6586514330c718bca164ec919070bf10b2223285fa3217e8e89ea6e222b6867a0e53486a4a17e0bf4651327642c83ad61192fc6f1a21d232c688b11aa2ac8b8e32343449e90d29e45c838e311742d050bf0653049e8c514a20c378d11250b7464ad125156aa94d0751f4290750b32e4448598fa20c5285295a13e6288c87d20a48c8d1c628848d251c6414990ad0fa47462913092a326588c9052349b8d71665088e8e311930c3e89918a4d4589921d26e86194d1322945090719232c325131c62b46a89da0a374a70c314a4f430cd118a4945c93b23a3545f8ab1ba38d4111929e45cdb)
(br 210
(br 39
(k 8 26 0x61895897a0a6b95f21a47c465310d726cbf86890527c38c46a3a31447829d0732446464905286a78b910b26e414a10a71562b48691f172285130899662dc829431c64acbf0bf0ab4742ac6da6a17aa187d262232b693b1252f29b88c92522241891a7a27a2168c911324474888ad1062ac9b8b92521d25885694a148649375342c45f8b71aa8688c91d21a50848d6b14f4dcaa8c91a24689d8d71c68286196b2162e45f8ab505cf0b31312864d49d95527a5389f1622ac57d0d13d4dca68bd0bd2b44dc8e93129448c8991d1a22643e93615a34438cbf1924682951d1aa36c6894220e4ed4113b14e2fd0508320a2fc7192b1426b85f8d52e4c110d23a23a9e9351495f4a392f1134dcb6832ab21d24688c8bf53c44c44cbf57c29a91b122e244468aaa19641c888c51c664894891a3a2f4628e311aa085e8d51b65c88e8e91c69d844d192824bca18db26e23486925284474868db27638d055d4344dd)
(br 33
(k 7 21 0x2268c8c923a4bc6189588ca22354538992ac2e46b88326229c688bf18a47c6f11d23e4355f27627a47455a461562268691a27a748838ab2865845695526e3a48694222642cb682d0d51f494845cbf2f4a685fa3a0ea50855a8229a474c30814344745ea569288e9c623a6e8868869ae4ec6e8a11a238d05117232414db)
(k 8 29 0x91850a4a4f4828d12c241ca78e923e29430d1d1aa11942c9191f1d2255291294c48b889a1a17e9589190b25e45cb711922653c8588d1aa57c9b8ab2b235ccb11d20a71835cc323a4ac508e318a345411b6196314569231d29d86d8bf15635c898a12e4434829ba10748c9497d1b617e8888995618c8e8a18b73242265f98a0ad35ca792927644c5e87d23a27c68a1623a2468891a262474a108d3a442c5091d2aa86842d0722250c7492526e5f4b89292c226caa8b90bd35c5c4ad2622224c48eaca2524f4831434346da3214d35c689112c2434718db414474869ba0c8534bf20e1bc8f92f13620e44cc91254c4b09111134dc44c4da86262528658cf35c6a89197211950cc31074ec464a092923a2265e8751aa4dc3287d1928588d13d3a4232658b324a344748b91ae4dc469420c34650d11d38c474dd1232764bc889611aa29c6e8e341430c8c89936c1f)))
(br 15
(k 8 29 0x15912542c26d1318a354659431721ae6193b14d3a4354a126222664868a0a0c92cc5f85f99626c5c8c541c50c89a1a16e2f52b0cb2be3248591320a23c4f8cf45c4945e9072aa5b42f53d2fa47c8b8931234bc4bc8d2c25346a86288ca3a2f446a2224a6188ba862629d83e93d3a42328e9412fa35caa93715a494a1088a328684dd0d27682aea2622b4e31ba2262628b84ca8648c6890d1aa19261886a76222a088e90d0ca1f456a1618645c3e8d123423a6590b21a2b4a11d218635c5ea0a1564645089197e45c6a8419862f525105374719822aa24626cbf19617e9587b25e17e55861a8238c44c86a161723785fb1217e4f86b8bf19e2648b89f1c62326891a1a29d86786797e8384dc8d0c64ec65830cbf464558872161561695f13b1945886f1445048c89527a2f47199227647c538e321a35d050b09923a46a859a4a35c9b90d20a508749ba5185591920a284db)
(br 39
(k 8 22 0x1061568c87106795a3448d06891a9a9430ab16648c4988e1622346f0d528430ca70db0ab31c6b9360de36d1f0ab1422cc538c63142ac6589b1724c48b8e311a5b86d8a123c4ec718952864dc528b91424f8b59071c650c9597e16231c618b717a2345f8e31325346299225645c8988ba4a1925e8c327617e7194308e992858719aa23a4688ea9a11a7484650b1c62264a8c51b64eca68e944442c5893b1b63550d1231b62f4538d71c682aea22e48c828c30fa2324f4c90e32f4344748b71b62ac6191a0b344c7197e2525c8a7841986344d716b0e345d1d0c51a24c89491d1425546a94d26e2f5250b30c948c958c515638d413043a4dd)
(br 33
(k 8 21 0x25611a898b32463a4234e327636c5c8648bf30c36c9d8e92ac38c3448d5044c49492528238c5c8db1564ec831171071c4b085124a234748d52844645b8d543442c6d93525e38d0512320a4bc50888956434959431966b8619052824c4718b920e28468868a1a20a2aca70d11865f85593716636c68b4618a30cc90a744c4745f9192622e49e9071193248985e89f15a2e4868fa23a508d15e44442b50b1864c486891a26928324a11565049190517a38d1719c45c464a7131324bc9350de4ecaa9370c930c44d230ab5040fa5f8c51362b46191a0b0a2e649791ae354748db2843149911934430c6b8db41432c558b31862f5253043a4dd)
(br 12
(k 7 21 0x284b68898a12ad25117474474c910750441850a6e23a6288b8c52346889ba1a3a453c529132f22166191d2d634432c8ea2e25e524af9850be23d252624f447488a0e2262226182c95632c9589b2fc23a8b8898fa5f4b087111a3a45694225686a3210717e918a71ae8288e9ba1ba254e31051865acdb)
(k 8 27 0x8592518a4f47493114e44c9588f29e5f48388321a47c44c9593724630cbf0bf5ac689170c95045085689b2862948999d2c241c8f8b29d243420e5694122e29c8f8a513732d111b68c88691922e2166b91f27636c71a0a28638cac93b2e65b49a94d1194745f91326e252748d124a2e2aa85fa0e16b47441d3d18a534c907d1195b49194d23a8883a8d511a5088c91d1b63550d12f24636c9a8a71ae38d0508d1c64f45e8c529a475415d42344448e9b948c5990716e226c885fa6e42cbe9410e323a35d0512350c48c928db26c1d25048e9563448693720e20c47056a462fc828a220a4346894231441c82862a22648678e91562fc9592f0e917cb0895a621565c9070cf26c30ccb12b47c528529a236d1928c3a4dd))))))))
(br 42
(br 45
(br 115
(k 1 0 0x0)
(br 110
(k 2 3 0x3a468905)
(br 170
(k 5 18 0x2da888bd2b66746597f2c2232a1891a6a4f4988db25644c36d0d11129c28525)
(br 21
(k 7 19 0x144499170d52fc5689b11e2325389506912a3285f9231bc1448c8fa0cb464749171c62c49191a11d15a5b52514e2348691917e5087189b9563a4990e9119494d116b25e53c9e9171625348e87d1322f45f8e314e8286594f16641c7191718a648928e927a4449491d1561d28b8a718a3245f8b320a38d41)
(k 8 26 0x1252845ca4630c86865a2e5e4434d11254dc2b43d9071723148693d26e288689254ac246859072d645cbc8d121ad78689052fc36d6d0cf0fa30c688db2568c89594322641471a9e1862648b97a08d1428c9d22865388e88ca2248c828bd3243a45c93b23a2fc628d720e38d4111d11a16e36ca1222314314ab0e32f43885e9d21562354d03e8c323a828ba0fa284469061620be508ab1122e4628b31052f44d0d115656867a1a15a1f4234bd22e254208c514e2826887117228482a3226a444719232164148399217a30c41d2b1c6414bf28c30c558650d626c9a96d13e44c3a46885113e48c8d13d11aac891a0e1d24354d0d14ec4646f0d12464ed051194c436c6a8990db2949a931284294435291aa5c830c8d1621f4d7105196282468d51c68e88e8e32565f8688a10d12345f8a72b41f4619111c6234a69921ae324828e92f4c1)))))
(br 115
(k 1 0 0x0)
(br 210
(k 7 19 0x4dd0b11344430d1d27a4c468871a2e24a44489a3e36c5052910b22230c5294d13d0bf4951d1434ec8b8a09722926492914d4c420cd148c284919d226e4a48ea1a2162f4838bf08935c899552621949e89e8ad20c4ad0d10b23a3a4a11b68c89e9491562cc6b886a16464688db2b238d050e914e344dd)
(br 110
(k 3 4 0x11634474905)
(br 15
(k 8 23 0x32c859131924ac5b8c31563a44150d0c319e3253710538c414db0ac0ac8594127a4148e91f25e48c928931362ac9588f0af3a45c8db4643a4628678db4f43e9312261c65f820c7d464588890814341f46513d0fa5085587d14444c6b8b127632c528d51c63151d11d0c34647194d32430c558a52462c44f9412624ac678b722629a6d8bf105344718e92342845f9232b41bc3e899192414bd30416e918e9105284a791d14e11a61848d1d1aa344868b914e53c56cc32fc2fcc90e92ac21a9d9192564dc928a717e50ccb10715632c959ae22e7186794f1c647cbe95f14224a5f8c914e4d453d371a24f486a2627654c4c846a466d946276172918d10bd38c6d86da9e0fa3890b14f2b49892b22629c2ad2511943555)
(k 8 22 0x958528cf12a47c82a3218691865a2e41c9885597220a35ca110536c7184d8c31964acbf0e319642d1311915657c98897a3a26c50c5f15f20c4651f0ab56453d1313723c38c4dd0b2b253d05085a26474cf0a727c414719231d244d3b17215644cbf31c2328e8e317a2946194d3242fc42d1d11d20e4f505183174418a795a4dc44ca70db4ac7488e87d2222fc95ada20e414628e35044ac5f9052ac38c8297a2462225f9051a23a4a08812344ac50507324234919132564c49288895a4f4538d155447482a1a17a196889611d22844bcab2822224752528620a6da32518888bf0cf4345b84c9b6166be8b114153412a828bf17427a828a129418a2e90e20a618869052ac38c9e9ae21a4f49aa2628232c678c320a2c4528c51c63551d07d1864447194d32436c899430db1f49190b25626c3d8619ae26a4c888a8238c688e923433c588d114e36cad06f0fa264649052f4c1))))))
(br 12
(br 45
(br 115
(k 1 0 0x0)
(br 109
(k 4 8 0x1051312dc568cb172314b5919)
(br 99
(k 8 24 0x558449d232c53cb71aa41441448c9b41c2e4558e924c35531105226418748d730c554868f620a29483a821623a45599e18620c508859ae44c568b91563147484c90532cc111119e27a8296623a6e84449d8bd2165ad2310b2ac5091d1aa45c8686f14e2cc6189d9231ae29d0511932c474dd28c3a44454f107414868a7a524ac30c8ca163743151d07d08344c8691d1aa41d25082a1a142928e9222b584690720a354628dd1d2a084686b10e4745286f11e2ac294cb17a8b85617a4acbf0b71ba53c61917324314e3)
(k 8 32 0x5049d9192ca4a4528cf11d4c45b4830ab5349a898a7a0a5445550d119e568a1a1a18633d370ad2323146b8e923430c6ba0a1ae4c48e93b15644d230b90e933c6a8bd1861724ec6a91114e2f461a821d2468c5156474648b305d27a29c618d50fa534838ad32c58465a0a11130c9e8ad2562f459aaa256868558859964c48994f25628459a6e11244c5e8b31724145597e19e4149591335ca311d1d26e85b8c51ba4c4e312931626cbc8a12b647c9892f2864ac9a8b918a25686867a6e2cc5b9551323443450527622e9188c8d11434345c98617230c85a82282748378a7374246618cf2263145e9ae0cf2ac4acb71662c44a8d51862f5250c538cc1))))
(br 115
(k 1 0 0x0)
(br 210
(k 7 25 0x15a928bf0a144c505172ca4a44454d27617e9893d1412fa4f462a3a04aa4a3295529a504be88d1293a49e883a3a12535d0b0653444748889291d44c6a8e92ad230a192b234aaa1a2d612aaf9413242244ac475132845051129e5849b89f19e4a42fc5597a2224d850a623444a88895a14f42c53d2b2465285b97236c2f49195526261894a1a14233c5e8ad35d1910b10d26a4f44a89b32c1f5190d748c5f8db2b2246688e34144a4858e320a474dd)
(br 15
(k 8 26 0x3542f4b31563147490d2be19e9b90511d10d4149b94f15a1aa5f99621a50c918bd1d2618858b315632ca19ae256284464c916e354a18c32762627489b92b4342ac8b97e23235c4d8bf22253d050cf1362ac6a93b16e30d230ac3a4dd1110a22c4e308ea2e4ac588b717a2cc4d93b14f5549b8649865046a8684a08a7a2241cbba322ac9d92f29a4d50b09522e222618ad48c504e90a737445c8393214a6886190721a35c42c931362ac5f8b317a375050ab08333c4a93d21a19e5f9171aa30c5ea4a18a719820b127a1945546a95a30c5e85f8a29285fa3a2224693119222e718919d226e474a121a18622665861a1617e4f91f1361dc42d6709b4ac42cb70d12165982fd292e259430c8d6145953111143429e8589b41c474649421866ba321a24ec57891a0e5648e8b329e2f26b8a717a38d0514d1d250ca78a7374a313720a554868bd2a630cdb)
(br 96
(k 7 20 0x888d1282918e91c64345391329e21a4d46da56232988a09723744648290d32a4c4a68dd24650529111119324558b929a4c482a5e0fa50495a3a1854648693b26236c748e3192618868d12b230c9a94d1314749e93b11f4146d888a46504748bd1c68b85f89e942474558c30bf534aa850a1a2f525)
(br 81
(k 7 19 0x22612544450a463449489e9065cc468cb0bf4dc4f4949d220e6489ba1a1d2494558c30c32fc14cb30a532453892a0e35c9885e8e2192508569a28c847d3b23a30c5f87b14e35c5ea0a16e3a4dd11714e718918992a630cdb)
(k 8 28 0x2fa55446941106216508870a117e53c989071bc42cd114a1d25c89b9860d1235171113248683a4ab20e32c4d90b1b68c85091f21a26c9d8d117e36c71a0a19620a6888916638c6b9070a51f448cad12326c2ad1327a1ae5085086da0a4a53b1194c444c509720c34dd0d09196638c629074742cc719132565f8859133248b0d12323544a8b92462ac43491a9a1aa9e88c95a2f432c8992b1c65f85091927a224c905ea2262838c6f2321f485913132504628e923446420cb315632c719ae2525b4be93d262474a68bd1aa4d4979592be4ec379231421a242d0511920a888475191d2558989b620a71823cbd1c68984c9112865346a8b12166485e8c322638ca19ae45aea1563a4dd)))))))
(br 45
(br 81
(k 7 17 0x246196829291a238c41c918c34943448ba6220a868598d1142898829921a2286658e918a284568888bd14a3245380a17a20894a1a19298a321aa2dc688b317a30c5397215630c6792b35c4642cd13282414919071c63551d089a2219e8b91d13e354a08ab1c6414bf11d1d26e8e7)
(k 8 29 0x468a10a51a2829191594944a53108c9364185593114c494871051566188294e20a1a2528e317a8b8748a51c6a085590b186434628de11a3151d0a51d25c842d1118632c839ae2224148692523a1963541d26223a8386b0b11562cca11723282c5131c65f8265231a230c5889e90d4142854112a20a2e8509231bc284390c6106a68a69561725e85098a18644c4c9411c645c7491a20a464628992762e4414b6942232ce88297a4c4464ad2261324948ba4624a46486a7aba8858db1d229c718b69862326b88cabe232a488cb3a44c9588ca6211a9486a96d4944f5350515342649e9561562348b8b32f446482a1a232276829232fa4f453aaa0d130c748e35042b08299635c718d514e2cd1d0ad98632c898e32fcaf11d2fa4d45e94d12657ca09051564ec9190b1c630cc91ce2863a4dd))
(br 15
(k 7 24 0x17e89899156314618cb11d3249885fa2e344508e921a07d42c8f9232862829e92b21a11a30c5b90723e4951d1368c8658a123248c5f8bd414474dd1110822dce30a136c0cf0ca30c6a8bd49437a464ac8b8cb0cb22264883a62282718419a23a4504a121a11a2545e8e921a08e568648e235c6285597226c474204bd1042b4d11428c8839191661a2918d717e2f471a0a2863a4dd0ab20a464619b6518e7)
(br 115
(k 1 0 0x0)
(br 81
(k 7 20 0x2264949a90b11d41c5c88322e24a9e88ea623442b4a114138c284e911d4343245e8a517219ea089296629c2e464a0e2844f4d11ae4c51914d21a6543e8bd15a3a44c88ca4a1d2a0a522323443450b21a2f471a0a23a3a4dd12522e54cb58b914a30cdb)
(k 8 25 0x2545987d14a47c9d8e320e44c5f8e9262345231132843a4b913730c235171132226485fa1a0e92ac838cb13642c6da320fa47c8c94d21a36c71a0a11a18e344719132b44153d18a19e5988290e16e3289da822f4558828cf1c66b86885997a3144c89f30c34482a9a226284b910543444c8290b2462251d0b31c644c9597e27a2268e8991aa50ca68a53248b19113d23a43456979464325230c92641868c9231c63a48d1114944948693b2da1f44c94214e21a6192555448c838a527a45c718a15042fcd110723248c6d8e341442c838e921a4749a92f2be1bc2fd2310b414ac882a7620a508918bf20a888475191d2558ac94536c2fce30bd1c6898445131c650c6a94d186648558c322650c719ae4584ed1f1c650c9e92b24a5649193112b2628c89e9922e438c9197e27a5548c8c944c4c48ca3a16648c839310fa2848e93d15a6b89b93b17a60c718db57c444838cf29a32471a8263aea0ce3a4dd)))))))))
(br 30
(br 110
(k 3 5 0x14d286344538e9)
(k 8 27 0x2464645f91122e51c9a92f0bd4dc2fc8b98624637865a522263a4ab0bd4ac3a48692b10e44c6b8cb2342f46ba0a1414745c8c31d29d8409c61a235471a6218632c355073242468392b26238c5c94a156414509b617a20e648c321a35498864a5e1429d88691926c9a886a5224c4bcab1d221a2fc3247d1d22b42fc454445048b8d513230c464c917e5349b92321a468838b3216465050a720a718618a2a32414869b657b9e2fa2b45f91f25e4ec8e8b11172846a92b1c630c7486b956232aa82b4bf246888899432aa868869190c32fc50a6e17e1c4bd0cb20e232889351c664848d111293a433ccb14a4c4a68ad1ae38c6890d23441c6b8cf17e32c5e8e308d46505091a0a2848c9532d66d9463224a4888a4a3a49432941125284838d10bf12548cad1315b42fc928db55448c9899220e9e88e9134344a48b894a1a2ca9891d25644c5e8db4644ec8b85ba3e48ca791d1665646da0a608e7))
(br 72
(br 115
(k 1 0 0x0)
(br 110
(k 2 2 0x8290d)
(br 45
(k 7 21 0x136899171565f92b0839114646a99653430d412762224948c94129a4bd5f13138c2268890725e4eca98991a2568649190f624c4d96b15627c3792b25e9184191124a3a50b0ab0c32fd3704a992192858d52462e4628d126a2cc748d728423250ccb2223a4918689ae5549a8c51c64688585697e17caa88f1423548388596e868b091925e24c4d8ab132504a791714e42c8e8d519e41c718bf41448c8b88f1324c4db)
(br 210
(br 15
(k 7 25 0xa98ad1562869e9352924c4628b91a22fa4185e9414944a4e910b354355071652a6b0892abe38c38c32511172aa89593b43444c38cbf4dc29e868e319e30c688e923442c8393b2b253c538e341445c6a8b71a227c5c8e921a5549b8d714a414a10c320a264db)
(br 33
(k 7 16 0x15519238c888db0e31b68285ea9e2ac74898a1a21648c6d92b26c42c53cc34644bc2f519107414988e323e284d711d1c62b438d311434348394f2fc2c44c8ad2aa48c468e321a4dc5091f1a2898a68ad1374348c9551b62f4b9)
(br 27
(k 7 27 0x29241c3252f12a234629852c250c9d94d1d22e46b8a6a62262a7898ada0fa9b8d11112b44648e95f43441c6d90d2844dc88a6a14d4748390d4f4234a78e31b64f4869411a2aa85f85fa264348b8a125642d2510b246464979111aa254538e314236d05)
(k 8 27 0x24644c4c8e31b6216618748bf2ac2dca71135ac42c8994f14a2e4988db46447c7192f19e8b832d1d1aa4bc5e94d2aa4d4888e311a314c90a512b47486942232688144d723a41c6d8e341430a8c9172524146a93b20ea088392b27653ca19a1262614ba9350e355426cad08ca3a314b0a4a1074753d13d17e38c74891a4a4d4b713524a276aaa3e19253c588a517a354a18992224956d12323e42d4d1a225223a9e9551aa4944d8b91a235d411111192463449295a9b87491925644c9a85b95a2323893712342c4641d12953c4dc71abe36c4649b11d2ac36c8caaa2322dcc918a4186b95518a38c9491a26e4649e9312562dc6da1a21a2166b93b1a229c718db4144641d525262314689371d25545690d1b64145c8d728419))))
(br 15
(k 8 29 0x23a8b8144bf44c748e30de4bc2f471a5657c2268e95614349443979196354a695f1c6194b08c50de232949352765b47492f4442fa91888a2638c9792b5544ed0d0c34dc1968b90726e5549194f06f2f4465411322a66288c9866488691d24a5b4979352564dc688e907535c5054d17a85822232c6894629456a32314a6860a1a21a558d5119222748e32344ac5995f11944c8588ca4a4dc748ad21a5546b9420c347c8392f11e33c4989b1231a26b8a114e38d0512322e464db)
(br 33
(k 6 22 0x9491111324641cbf22e2ac8588311347445c55a8222650445d113244dd0d1292165acbc94f1a25049b97d2da4ac42daf14f2268b856972246aa874a7a23a988888c941c4ad0d1b68c86b91f2823449d8db09538d05)
(br 27
(k 7 23 0x554475230a24dc7187b19618a474c9113284475411074ac344629861ae5588d1d21866d864a161864dd0d0d691a3a4629491312b4ce9751235f4b691d10b4bc48d3d1134ac445550c941c504d10b713e30d2511d2262dca112b4346da321863448690b28253c8b8a71b638d05)
(k 8 30 0x464959373226144c8a7514a793b18a28ab088fa2e3a4a497929a1922b5311a226eb6888a824d435a5f96d49448cbea7a23220e91865a1644c4ad251c68e88c92322649468aaa1664c4464ab434464648ad1b6434a112320e47485883923464868db1c6828495112524748582911f23a2fc978db2228c8979435f42fc6f14f0fa6482568c992b589b9323442fc44cc92164aca68e31b64ed1709f1430b74945893520e354718929365f92f15547c3785fafa192a6864932345230918ab2868c85ba4aa08618419ae32caf93b2aa5048e89918b31442d4919222e989350bf43444ce310b3448d0cb2822625f8592c24dcb697d1362e48f93518a23a898d114a3a45690d1b635ca1083a4625e858d129a5042fd171aa29c6d8e341419))))))))
(br 42
(br 110
(k 3 4 0x14e504a18e9)
(br 115
(k 1 0 0x0)
(br 170
(k 5 15 0x11115a36c8c89da9e3a47196d2264ac4452514f4c44d53d1a22764950d)
(br 96
(k 7 21 0x4947493102fc954153d2fa4742fc948fa2462642d1374344483e8ca17e5688889521a414628678fa19e5f8651b62b51910b16e3449b87127a3144a87d1aa36c5694210747430d191c6534c91370de18332ca189b4ec60cdb22648c3e8c19ae1145689ba565b4718991a225ea08e92341bc3e899192414bd)
(br 81
(k 7 25 0xbf21636c618d50bf504718b92c20c32fd370b70b45045d0bf5b441c9b9351c66485f97a15a468899563a429c89855a2e9888e8e924a948d111720e9e894a1a17e1668390b1b62f49491121a38d051292822d6675232564c4978a119241c9e850a3a19e929050a508333ce912536d19)
(br 15
(k 1 0 0x0)
(br 51
(k 7 22 0x538b316e24c4388991e464678419861422348ea5e19e5586b86b8f638c898c31bc41c6193e1963446d94a2e427c558d124a5f8528ad18a2f44dcc30ad36c5c8d71c6106598828a11945b8468a15fc1bcab12315630c6b99e0de2849f0e311144c6b8b912330cbf0c31a22cc8290d23a29c3286594235c285190a12e4bf88c956106234828d733c48d1308d1424f85386519633c418db23c3545e9051c62e46197ed291616632c628e3186294c9)
(k 8 27 0x22636c6787b20e344a78c323a2265f8719921c68b8a717a1928888eafa5b42853d0c9504948a69561427490d10d23a19e48d110ad4945c84f91e192838558833a46da3225e47c9b93b1b6534b6850a1a38d0515f2461368394125e1c68b8cb1422466d88ea162be4c4a78bd282649291132acb688ba7a2467485685fa221f49e92514236c474c94642f49d8db2325b471a0a2524dc828db16686b4a1053442951717a27a41c8f93215a4348e94211d15a50a4a5b426492a563a450ca70a70ad2643e8bd17e344650d117e3a44190550438c749191b642ca189d97e246379471054bcc30d120a4348c89b1562f43a4cb1c62465691a0c5444718e920e4c4538b09a249438cbf21a36d3708d216444829231864d4a68e33245b))))))))
(br 12
(br 109
(k 4 8 0xbe8ad183464868508f65b4738bd)
(br 45
(k 8 27 0x618e92b64348389d96e57c56d1329a2cc4c46499e1869b883a0a18647489a461194c4ad90721657c2f51329a1d2324cf1112cc9b9050b948d750b315a32c839ae20a71845cb72262cc554e910b41c658c90cb444869370cb414196899561423248f14e0bd33c8b97e23a1ec9192f17242c528cf1d2618828b31963b8869071d24f8324cb4ac5e4e30ab20a30c719ae518264830b14746a8659924444f5051055341f49b1c61171f4718cb2fc204ab0651aa4150d0894d441c6894d156434748bf1c65b84d8d1111494ad0e3314414bd12b1424348283b9ae44c48d110bd2b45b8d51133a4628e3234c10b7107125445230e94ac8f89da2e32c508749aa2cc444c311d4343448f91921a828919c61534748990713e35c68889a7624c618b942c44c7197e1662325f8c31c66498e39c29c8e90521a344dd)
(br 115
(k 1 0 0x0)
(br 210
(k 7 24 0x48c9491d12544438d1f11332c48d3716e2226a85f9864bc9585ad2323a38d1712542c48cab10b2267486a93d26e508a9885a6e868858c52264446199217a26cb68b71964ac44cc9142166858e918a2fa4f49496553c86850a623444a8ad11d1d24aca51292625c83e94330c2225e8cf15a6ba3223241c9d85ea7a254468b0a522762cd0d26a216689591c68287190523a344dd)
(k 8 21 0x2d62be5551132229c4c8d114224a47471a2e4dc23a5096d42c1428e91750438cc31412ac48c505293a4474a08c332454c9ba1a11148c9588b9494744a5311725b46b90d04698648c8e9472564bc475171a249464a1625647492979246345134641a28383e99642c8c92926e232b691108d53435cbd0cb23a8688595638d0511d1c63a4dd09897d27a8c9251722226a8989d2256868839234144149d90d1a24c5550cb20a2fd3710b13232c688ad35c414e310505fa8a30ca78cb46432d1d1114ec32d3114f22e3451312625e558658bf4ac4a4a09d221621682937434142859132562f5250c538cc1094a464ec6593d28220e32c62a3a4ac48d370de38c558839d22164f4a11072226490d14312544c6195325629c688958bd23a48d170cb2942f4b91294c43253d08323a4445f8c941c4450d0cf35d190d119618686865a162cc5591929e35c71a0a5188f90d2863a4689133741f)))))
(br 45
(k 8 26 0x9793b23a42c958e9135554474a6a4a1d250895a1a22e1928990d16eaf86890707b35d23107276828888598a51a23145c8ad19e8c89b25617e30d2511d4ec464a11113a444c95a1a19648d055d450c54d0b20e48d3710538c4ec958cb11e6d833c83895464af8c91134ecb288cafa19297828a622829a86da0a12a4150d1410bd2fc82ada17e41489a7a21a2223a51919238c8d113125344748419729186a90511a1aa868d72842768f8e325636c9191324aaa8918a51d23148993120e2cc718db10d2e4414bd0c32fd370891a22846a8b12462ac5395a5185089ea2643448d0529a2acbe94f1114642846a91926e2ac9b10529c48d1710b25641c6d8e32625286590b1d2a08868e31b642cc30b12e442c828c311e4c4839ae0fa27a4c88918a8e8538c51c6354748b924a5e8898e32fc2cc5f8e321630c5e992638e70719463a4dd)
(br 15
(k 8 25 0x26d19226444a78c512629c9b8b317e32435cab0d7264688a11ba1ae828919052164bc9b98617e43468a2e262614949b913647ca695f2223a4509252aa2625f868ab619e86864a6e276828648a11aa2fc53a0e658889c620a6d8649191122ac748c51724345e85c8892fc282a692a23a168688379022f4148fa1aa434a113d21aaa8558a10e2568648c51aa4ac658e91362b4508991ae42c1950d1c63448d0ab0d148c71868a32285051051d26e8569371422568c9b6518e7)
(br 115
(k 1 0 0x0)
(br 81
(k 7 18 0x2f28e888a461728b96b282246748d10b5a469285b5252848683e8d1a2e2945c84452330c7487115a41c4745e9294944ad0d0ad344508db4644649886aa4a344918c926a36c9eaaa13d47c8c8db21a2c4a08a710b5b456d4f11135c5e8e34143a4dd)
(br 99
(k 8 19 0x4c5230953242b5551d234448d252da15a50883a7a434444869171424f4928831b63245fa3223a30c9d89da1a36c71a0a21a564494a12462b45c9310e31965f93d19225636c859231868c8889055b42328891724a3451313d21a4651d10d24a41c478cb1424c4569aeba86b8bf17d48cb58d10ab56448d0529a0a14153b12324a8e88590e10e64833c9913e4ec748a730c234558a11925285f97223a30c898e31922e5170cb1192ac7488320e41464a82338dd)
(k 8 29 0x42c504c92220f6af91711d2acbe91f12515aaa846a621929b8929861aa868e90bf38c45cdb0a718648c3e91f13623c838b71d20fa568529a236d191072464dc949111564646d8e34142f42cd0b22622664864a5648c47cd510b23c56841a0e264688e913d32292886a0a22e4148694217e7189892b36d7512f1c62fc6588c8e24ac4c93511e354989071d2494474831414f45089d92b4342f44450d4dc44c6d9431115056d13708397e91a9a2265f486aaa23235c6590d1b638d050d11d21bc5588296638c328d71121964a858a6244c504c50b32e435ca109b25638c898c32fc6713b13742c918b918a20a508bd0a13a42fd2b0e92ac2fc918e9444564a29b620a718958e315633cd70bf23289aea1722d65586597e35428a8c91348c2ac991a2568a191125e314a68e31aa30cc922c3a4dd)))))))))))))
(br 195
(br 96
(br 12
(k 7 22 0x1254448e86788d42c444d10c930c4449892b5042fd070c94a42fd1f10d24a2e46d92b0e238c85a2e17e42c468c92dc20c8390b1422348e8e31563a49aa4626e2045b8b923e26c5288d2622826592b0c94f45ac959174a49a88592b23e30c9191747433c42d112b4444db17a8c88394d119444b095927a4a4464db14d4d45ea0a39c44c2ad051ce3a4dd)
(br 72
(k 7 30 0x4948697e6242868699224a9194112326c958e915f4149e9350cb20e3a44da3a17e2e46b8b310e5949a94113e294329071961d48888895a30cb690521a8c82e468a463a4b70d72f416e929c63147384d91d21a2dc6a90514930c689231323147191a1134d4dd08c8f22e46592f1422ac6490520e24a868c523a232748991ce3750b10523245cdb)
(br 60
(k 7 20 0x32c68a222dc4d91d18a3a455488a4a222a08b09c61ae5b47198611a38c5b871a3a2e46ea2e2821aa5b93d15a4345f8c52225e49b96d41c44c9291f2462226b8a125626c8b9071134345c8c31d239d43117222494b69b60fa2865b93511a22e618a10cf2b423cbd25219e4d91f0b74ac5996d1ce414444db21a8c83e8d715a2f48e8cf11d3a4868c91ce3750b)
(k 8 29 0x11918615a4748d1424f46a8919c626a6d8569d211a2856d0db19630c749172be55889aaa2220fa28446a1638c8b85d50414446a9a12b4650d17a26a2168c9110db264ac88ea82232538d11ae27a8384a8b948c5ea0a2165048e9492b24a4898b726a2f4a69111c664850d2b2524dc8f925262254678b11c635c568b916627c628b710526cbf1ce2624a4749ba22e22e8c9291722c45e8b718a26ca08dd23a196958e91ce22e8288babe41c434b30e7136928d515b13b30c959071665c44d9352923a46e8ab48c2223e8991361749b8b115641c564a4a3a19e9e8ad25248c6b8b91662f4748b0a1a344628dd1ce8986292529a7185c8a122241454d232762ac9797121a232648b0a564a448d130cb26432d171133146e8e91ce8588289292b464af95536c55))))
(br 81
(k 8 28 0xa115f33c5e84454348c44c9b28219e45ccb25e42c17e89956314344b725219e6b8858a11964bc8f92920e2fcb314330c42c8ea5623a44ce31432d654c5592f2524ac859132465247191a10748ce911d22657c9e8b325e4ac2ad0b22e8689891d2824acac979142524949234d46d856c5b8cf444978468c327a5648e9964d48594925638ca08a51664a4919922b64ac4bd352a648caf91d2164a46b8d51c6828918919d229c6196b0c72cc42c6f0791a24d85ea562ca45ca193518a29c8891d28e4ac6196e17a468d720a20a2a6618ad32c1966193d2ce48c45d1314e2dcc90c319e32c47c531362dc59907282414bf12513d50ca108291156cdb13725686a3239c3a4dd)
(br 186
(br 12
(k 8 26 0x8c88e88691d45c979965546b92316616e618749562323a5111114d432c388a12262645689b1aa4688388c9868285998a39c4944a9c61d26e8658ab23a434828d50bd18a64865a0e3a4738dd42c22e959b62322fc8f89f1622849189b0b92cc5e8c31ae44c48c5b91323435cab1132469a886a8614241486850a328b8749ba0fa2f4868e923a2325688d1923750b10b1313245f93d28241c5098a1425346e91d14e2cce312536c7391609da2265865a32196598d710d57c628e708299661888a6a50c4649595f15648c8ea2e21a6e82a65999e354748d715a2e4628dd1ce8985b8c512a374e30e736c2dc5e8c5186246354ab05a2263d9171074bc4648d1d2324738dd42c9d)
(br 78
(k 7 24 0x2952b11141c8f8b332c41d230b32e4464d718a23e61888a6a50c2be4ac88959156256a99964ec91a2e39c434dd11128e4ec498ab2da2645e94323a3a42852518a4346e8e744c284829072264746e9c6135414db11123a45c9790d2561565b89916219ea08a09ae53435d2320a1c4465071aa2b2569291052e441ce91ce3750b)
(br 72
(k 7 23 0xa68989374348e93515a20e5b88698a1114dd6d02a4f444cbf0c921a4a48e90727a48c6d9171728c845d1d2c25c4ac935162534b68ad134494bd0a9a224dc8390b10b464558db25e4355511d21a36c928ad2844644453119e294918d51c6468d1085a3241ca68e3222a086d9172324a4889231c64745ea0a39c3a4dd)
(br 18
(k 8 21 0x8f8a096e32e95895a322649a861a461865994f1a257ca18989192be2b6619231ba8b8888bf2622f46a8dd1d235c688e744c32ca68a0972434569171323a473a1623a1426a89938c1f45e8ad21a554508e74946d85b88d14a24a9890719e26c5988698638c4354308d1c61c4a111716e4d523074a464ac4450d0a54744448d14244c56a3221a2225f8a120e2b49e919314738749ba27a6d85c82f4b92dc4c88d1aa2b46e8e91ce859162da4aca185c8ad11a8c91f17e1b6af891a1624638d411234bc4ac5f91d21631452a0e1aa50889850a3248d170a5186534678db25238ca985d2465f48e8bd414292b6883a1a4f5550bf16e38cc91ce374c7)
(br 99
(k 7 23 0x559191b630c9888ca8638c898d50390f69186192353427c6a97e11742c6d9532622cc4654317e38c898a6a4621a928b623212630c67a0a20c5995f2a6232a18bf1c644c535230dc7488588d29a4c4748e3246a087492320a5e88ca7a1c64f49b9052328e8509252324c48693d5542fc7199239c504dd)
(br 87
(k 8 24 0x4ac5695b1aa4f486858a6e2f4a69050ad48c414a510514a314a0a0e1ae508448a51566485586aa265f8868bd2cc434dd1ce286072858e917a48cc309916e234e313119e2568c9430ca20c4495b20e2324acbf1c617230c55a461c621ca10cb17e388688ab2468984c8619969b85f96627a434898a51aa48c9799239c3a4dd07c38cdb055a6e1328291718619e9d94314244c14a959921861928997e1ae2e52308310d3245096639c3a4dd11124a48c6a9c636c5b)
(k 8 21 0x8697e14e265132824148c8b70589ae918918892e42b4418ab27c42c9189b1565985594a20a21a5c8bf41c23a7194223a434c906197e42c8ea2e27a6d8e710b1d26e88990b2224148e85b95628444cc90d110532c8d27a23a3a48297a1868b8749ba22642c959311562b46ea1a19242c5998a2863145f9c624a6d8e711320a42c27d190bf2b4438a51c631444c748cf20a474ab0cf20a464d70bf20a8f8829194d438ca111926a48c9493d16e33ca690d23a648749ba14d5cca18bf16644c7193624a6d8e704c8b)))))))
(br 133
(k 7 28 0x5acd98ce986584a698320a24cbb95f29e5c4495470f64bc49482a56282465531aa2324454314f44c44c30d192826486b88e97732c89a6a2a64ec9a92f2828b8888a111d464be92f0d7504b89652a64d482a460c9464678b74a453c838cf3a4738dd)
(k 8 25 0x74a464bc8b8c91171c695845d2314232c5f8e2554469370e33148f84accb434444989071d25849292344c3a4dd1ce12b524aa96729e35c6e93721a47c47d112a6828829114a447c869b61254ecb59831664c4a794716e20e1925b8ab48c324c50e326c495550b347c618dd1ce1c6829410e34bc6dabe25e59c2fd17091a627197d252226929731d22469b92b08ba468f88faaa41c3246a9425e49e8e750c47cc19ad2ee534a394f2d64bcce8db2564a464897a0a54ca08e72464746ea6a1260cb54d1714e5049294f20e1669188ea6e196ad89f2562dc56cb69552ca5ccb395f29e624b593728e6185b96d58432c9b1ce196828959b60cb44c48d073a4444a19072522b430ce91ce8f88e91743519)))))
(br 207
(br 186
(br 45
(br 109
(k 2 2 0x1f519)
(br 12
(k 8 22 0x10d12b464508bf2262cc7188ba861ae216a08c31c645d230bf3144742dd0d13144c71923162354c90cb1d22e4628d124a20c5f93120e28482a6e39c6e882882a464acb684ca2651c2e52f2860b74648d18a1aa5084c8c31ae2dcab0cb1c648c55a2e20a48c658a117e41c59a6e16e464468c53243a4dd1ce5188891920a474918e90cb0c626d3d1292b45e8a18bf2cc3245994317eb688594324627c5891f0cb30c8d10b232284a19ae1422fd250a138c464828a11c42acc51ba39c42c749051ba2843188f14e324738ab17e20a598e32dcc108d17d4646e8d523a38d35)
(br 78
(k 7 20 0x2265049187199226c26c83156286868711074dc38cc51ba39c48d050dd20a6252b15311750c919851174ac6150729239c8290d15a8c8739111aa53471ada1ce414558c3246284718d51ba4688c8b918a33c5689924a3a4738dd42c48c445131c63748291d15a4bd35)
(br 72
(k 7 31 0xbb99247c618b117a564a69471aa4bc45d232e64dc4d9552da504494a792f22e47c61889a323a5110bf41c3248e88ba2648ca10c341430d3b12f2463a46596e19e4ac619232345348e9c624a628e71ba26e3244c90520e5048b92518a3a46e8e742c4c46e856a3247535)
(k 8 27 0x344598bf12a30c1686f1563245e88c98a20e9e90d11917e9b8a093621aaa88c90d414434a110b2324346aa8639c29cdd10d17e284648dd1ce1968286ea2e1922245092b12a13486a321ba7185e8b91622944c8e91ce8589e840a323744c92517e8e95e2322fcad07d19e464748ad1aa42c8883e8bd41427682a1a20a2228ca3a0ba2f43e99239c6e98e222284264c51a24145285ea46354568dd11138c8d071913444a18d54d44a4749732b64dc9a9232624742cd111ba14e0c94651729e4346e8d11ce8985f8a141c32c4d93541448c5052b29e30ca18b725e0be86897a522921868c90d1d22dc838e71bab591742c30c8b9c62fa434568dd2524f48e8e918a9d8568cf1624f45e91d21a38c378a149461)))))
(br 15
(br 12
(k 8 25 0x2323a4a78dd17224d0b1562162acb717e20a4eca714f44c12959c834941065f8911dc6883245ea4633c9790514a2e4628d727a24a56943125434538d12cc2225f89da0a24c3d88d142324558dd0c91ae3793a15633c5ba2e17e0cf48d252824dc464e91a229c958d7142324264dd013a26378899561132fc98a2e518a094326a4bca391f25254c9e8d1031a3e9d89aad6132928869561dc345171d26188f90523a3a4988b6a562aaa18c505d49457c6854f23e54ca493720e2b51932c45c4952320a4746e9c62326d8e7)
(br 78
(k 7 25 0x9d8d50522466189da221ec9788ca162ac958888de156748e30cb1431451313520e42c8e8392da1c46291925e32891888a4aaa90d1112261bc859194dc354a11171862b69b8a52be0f67194d11348ca08d51326485391919641c888d522e38c4ca0a16b464a485fa1a504508a50f642c4786f1c626c6b8c51323448d1053746d8e7)
(br 72
(k 7 27 0xb58c325235cb991311348c689171d241c558a1889a2223abb91f1365849290714a27a748d717d2e4324c51115b46893515a8c89290d23225691aaa17d4ec20d0b256344988ab29a2f541111123464324ce8d12be5644c96d50c5e94d18a4bc8e8d5234156504c91aa5088f8b30c94ac6792317a828a691d38c38c869ba20a6d8e7)
(k 8 23 0x2c28c9111a24ec6e8d510b3a44654326238c53c6891d44c4753d07d27a475070cb2d634461a1a1ce434658e327a2f48ea4a22217291898a9a474958bd1d217e9286594220a7184695a17e465130bf20a32c598a14dc38cc927a39c50cdd0cb19235c618dd1ce868fe17e252619231c64ac32d1d0c1374858e745c414db061a1a4649885ea461868e88394e186a1888932232748829c62d6898d108994332c498711323549786596e42d1707d23a434378990a2285250c31964945893b17e26cb3a6e2326d8748e33747395e10729e4950b1d22846e91314e24a2ccbf0dd45c6886a8e91a2434c314323e232af8bf2aa44c5090512b41c414b31054dccb0dd20a494e31ce2321a24450513223a558bf12a12a8684a9920c9434b126a1d24354d0e92f41f44c98a0fa508388c51365688c867a1a2949492315a5f45e91d1c6468749ba39ca30ad36c25))))
(br 18
(k 7 21 0x23a53c474bf12f57cb59172824a44752511126250c858ab27a4d48e8e948c42cad885b1613a8884d8cb44c42c871112ac32d3d2c25b486855a5626e7485ba0e192508ad1b68c86b90723e4344ad1926a4446794d1a22a66d88b9c62f50510d1d26e8e7)
(br 12
(k 7 25 0x4dcd190b2be4f48e8c32f2654b59172824a428525088850cbf2745ea4a4d49e94d23a3a5230b9186684988bf23e4dc9195b11713742d1120e4f445c4da260bf45cab0b75b4868584c94ac4a464a9226a4a4ad0a9a2e508db4644dc9184d8b94ec9491f256292b69351a22566d88b9c68288e90d1d26e8e7)
(br 27
(k 8 29 0x5e97d15a5348e93d26247c6e8e921a23a445131112264acd11311329488c84fa163a4c30ab1ba30c6889f45c5045050b18617e8f8dd21a29c6891329e29ea1868a2e1962ad2b1d23f89e87d1a2504269372c24bc839ad2da2328893b1861a2a692b11911941c9aa3a2225e8ad16b25e1669593d2924c4a191343450cdd0c33a4910bf15548c9b86f2da30caf9412160e4c58a149444ca68dd38c23e928c52d64bc568b91ae20c688cb25642ca0907192474508ab21a20e43456949226285371d21232fc2fd130cb2464697326e2844186595614a959071d22b51910b2322169d92b26a295050bf192414e31053749d12526e6d8e7)
(br 115
(k 1 0 0x0)
(br 72
(k 7 20 0x4348c89ba1636c748e327a6190722620c508d111d37450c4f52f252314749792da4d4b3891a56344a38dd5ac30cbc91928638c6d93133a2b49e9072262f46eaaa0c3464828e91c6a78858b6a0a4745e8dd50432c20d0b1862c45595f17a374718db45c2462c45097e41cb688c9062b49b90d28242d25)
(k 8 24 0x85a324ac8f91722641c9b8a11b638c20cd70749566184451943414a44c61877106658e313e2dcc91192226889d91f1064acb98d514236ca989326a4a49797d2462f5050b73743a48c91111a36c7190d186172534868e323a2f50512344c414d10cb45c2f4618991aa44c918b73243a4dd22c33c8694f1ae444538859862dc32d1f12612b5cd070c319e598d5067a3248d431073a44751312b3441068c9052be48d171ba246718db2bc16e8c85d18a5b4868ad0a224c4c9592aa4449b8b117a38c379231b62cd25053a26534ac8b117a4d4889531a253cb58d520a1625c8d711338c38cc30b5a4644c5e8d124a30c7195e2ccbf))))))))
(br 96
(br 12
(k 8 21 0x29e4346196b1a245ca08e915526e928af9254a46d85f96e17e8386a88d1c624a45c9597e4d4618c91563a52314326e614b3885a2e4f48690710b44c958bd0c3324494cb11d07d42c4d91f1ae4d45688d2846da3221a0ea2e88d1ae2944992f2525f48e93d17a8288e8e9374738979130c3474718e91554942fd1f15f45c948599170b71c626cbf11757c9786f08d42c558c948c445350cf156172618a0a461568b92b0b73a4b0852a0e1062dd2505f19e6584f94316e494a14646d84648d12b4348e93d2fa29a6d89317a828828e91a26e8e707c50c2fd1111a43450d17156504749051114d4414dd0dd4742ac4f98a39c11e898559922345e8b326e30c8691f20e2c2828e746441c828c322e4bc868a711e314648bf1ce3747196e0cb1728c90d23a44c625171321429285b98a0fa748c91ba39d0b10536c5b)
(br 60
(k 7 20 0x12325226a8291d19641c628e90c54344456d0a738c48cb6a4a1d24149290d1c65b8b698624a4ec9a8cb17239c6ea2e1aa26e868649622845b89f1ae4ac5e8b31c62945c8c31d2375431172566d82f87514259c9291f1311725b93717a2cc32cc325639c41d0511136c86a320ea16227d1d14a19435cbd11a19e5689918a1867490d08d21a8b8c91ba39d0b)
(br 72
(br 109
(k 2 2 0x5b445d19)
(br 76
(k 3 6 0x4947d1a23146e8e7)
(br 110
(k 3 3 0x156276a08a7)
(br 115
(k 1 0 0x0)
(br 45
(k 6 24 0x2324ad170bf33c928ad1ae216a08c316e2e4978899664ec629551d2142718b5871a4a45d2307d21a688889172568f833c71a4a4442294f1a25b48692b41c3448c8599062845fa6e2464648592b20e29d05)
(k 8 26 0x2464341dc9320e2b4628e90934943a4a51ae0fa4d885a0a16e598324cb1ae2dca712326e4948f93b1d2618509c619622e5f4b3a32554a085f9ae11145d230bf2dc628e90bf25632c6190b282928a08cf41c32c6a94221a4ec9589597e828509c61b89e892a1a474528ad17a1920a47d18a2322b46291a19638c6189f19e8b89191926e2c452815052196468469865e45f5412aa222b688895a2daa68bd21a16e42c958e33244c47490d2225049d956256584869071668286e1964ac9b90512542c45d2306530cbc861a1a32a648648fa18a4754117a24630c3e9132347188620e2346a8a51c644c64864a1a2b4a15a448c9a90721a494d10cf1964ac528a72463a45c8b31aa24645cb70cf166858649191bc42cad0bf13e0fa65942282688859860ea294569562f445c8c88e99e27c5b8d11863148d12b2c2354979074142fa44c95a3220c8393121a17cb392517e284d70a138c1f))))))
(br 42
(br 109
(k 3 3 0x18a2fa8c96d)
(br 180
(k 7 29 0x9284951d284528950ba5e45c961252444829551a24c4192a189f3122dc858ab4342dcc526a186494a187d4646b40e8ca24a4645597926a4144454d5b44dc829234f429c5295a23a7485b54d2fa4944951d50442c4a488a8648c9593b1174746a94d15a5047191a1ae5e8e710b14e45cdd)
(br 45
(k 7 20 0x464bf1313245588ea5638c3248c94d48c4dd3d0b73a41f48cada27a474588991aa828a0911554324618b31562dc928b94342543e8ca17e5688297a25e2f46a94d21a32c2bcc916e2ac568e32344ac9890b2b247ca09071aa3445b85ba4a35c718ad284738b690b1a229cdd)
(k 8 33 0x4dc8c9411424a42849892b26e4184d05a2c4558558bf1422825b8a499222e86820c81174588e94749a84c83a992b694d0c31922849a82d0a138c588ab1443255520a1d2534a50cf17e30c82a7a0a11f42fd1d27a6a84c84d05a2c4650b1222568898c92f444c959231aa2dc6b90b132216618899433445e861a8238c8d11d1d26e8e713d2be4bc9b8c314a2c48f83905a1343d85f8a114141c97a3a4ac9a96d2622329485fa9a2ac2ace905f8a2888a088ca7a475051055544748c94d3241f45091112a4150d04d0fa328589112b444c6497a192414688a111d2fc4d8a513e2c45594114142c5e8d513b534344ad16e38c4c91a22648c6b9ba39c1f))))
(br 45
(k 7 21 0x742dd3d0e222424a8e9423a438cd50990ba255411194344356d0cb15630c30cd71b648c7188ca824688c90d22634492aaa1562846d98a1b630c4c941246104ce8a09435b45c93d1941c63a52326e11a6188f19e4f4208290ca36c868fa0db156a79252b4414bd11d1d26e84ac85a3244ca69232223749a93b16e38cc91ce21a0745591919e1c4738dd26a2b4598c513e2dcbf)
(k 8 26 0x32c38cc91ae33c2e94d15a4c4948af97e36c618e91252621ac689530de30c6d93b216474a0a22282558bd27a24a2fc648ab48c4449792b23e2345b8c317a2ac6493d5544c49b9491b68689a92b0ab45c9b91f046a166188708d48c45d3d0b741c26d131112b445cdb464142658bf1ae216b69191264a48e9072465f49e8bd414534749ba39c136658b91a235c628b713e4ac678b3186504858ab1d21112fd0d0cf15614a6496716e2166188e8e948c474a10b7495190b3142838db10d1b657c8c89325e4a49190723a4f4be8bd414414749ba39c371130d1234888889564ac464e91194dc838a109b1429288ca1a22e7188b9b61a132ca689d9a221a5c8d723a4f483849a465f45ea0a25e23295865a225649494120a4d4918e316e648829ba1961368c96d18a27c5b8b31ae38c9b8b91ba2468297e39c1f))))))
(br 81
(k 8 38 0x1dd2323a2044c89f162564a0a4a2dcb693506a9170ee8991d13e8888998e246284b325e0b333cb3a0e20e858c50cf35c44c494a132c52867892a465e841a6e11f22e9d93517233caf92917a5aca493d30c4c44c8c32ac41d2b11338c48ce913719e4750d13729e5048b8cf2f25acac9491421128690b2564a47191a36c4c48988ba3a2dc9a9792fa21c4c4e314a5549b85f98648c949413245b443483a1657c9a9612524446b8839b635471a0a22e11326ccf196222618659564dc32c9895b1866488b96e47c56d2b0919728585694a24644ce910b2464ac89b1624635c5f5532924d4648b714e438919170c350d3d0cb1565089b89291114a54c33cd148c9a8a125632c538c92cc47485a1a22e8288598b26250c9b9a320a2b6a491321a32c53a0e2566da321d26e8e7)
(br 51
(k 8 28 0x49523125504838cb17220c8988399e282538509a22268f8c311e53c4945588f28223e659491c627c44d0723a3144947196e16e5e8b918b30c9597e17e33d0d1232565b49a8b718636c48ce341443438d132621c69792914a504c909b8bf494898ab19221657cc31255e4538d113750442d4f15b286a98b910b2949e891a622165dc689232829a885a56222868598cb21683859a3e22241d0512b36d190b71724bc4f94d27638ca09231a24ac858cf0959965589e93236d1710d1d26e8e7)
(k 8 34 0x8995306bd5f22651ccba4a919671234dc235a314e3146494f2f24f45ad2f15625ea086790743441d2b0e9374738899114a42dc91a3e1374ec9195f1c66188993b45c374838e3414414db14f23e4bc9b95b20e4ac828b718637474882a821366d8e75b42625f92512324c4d88d2aa4ec979792c25644ed2927a4dc6184f8ad434508b3925252614e318b26e8f8509321c662894a9222e95891a0e20c6e8e950c2643249da2248c2fd1311323c38cd517a2b48e8dd4d43449283d99e4dcbc90714e53c2accb282156958929b639c4dc6594730c50c6d8e747c4a42ad3127a5ac9592324a36d1715b24a57cb994720a20c5c9492d62b46d93529e5848396e2224dc958c2a0e2ace94644dc584cb26a3545ad111722229193b1494bc2e456a521421425b8a4a322465e86f11232c6a89199e1429594d4944ecbc96b24a868949373a433c8c86594a535171ba39d0b)))))
(br 219
(br 133
(k 8 26 0x52453d370c71232dc5594f15929e57ca19734dc41ccf17a35463cb5a260ad35d110c530c3142dca159d250c523430d0d097a226489d855a4a41c2aa434a99892acca96b444cb1112569a82ad254a4474e915b2d624a5953717353c53c9ba22256748a094741c53d0d06ba9e48c53d4754c0a26794714a284838b9226b38a386b9254dc7492927c65c5092916b48ccd98321a59ca994f57c1e4468c5a9e14c3250d1425e54346450c928bd13227c588a11565c46a92f29a1eca08a52b28b88c8b91ae5548689b2e654c9d9232822462e69b89919662ca79532ce4ed070b9534948d54146e8e7)
(br 140
(k 8 32 0x444a994719224c4a8a118d16508919d4c49d2be284b5a2ea18ab12517a9580b597e51cc3444558a148c659616b44386594a2865c88fafa196b68ad8cb4f44ad1d15a26c628a9891906748d714315624aaf9660b748d07091a8e45ccf041d232863444e8ad2da5f4b294f196888558cf166b39494dc2d659d1d10616751ccf14232457c45d7f54c4ac4a55353c53d35074aa6bc88b8c910e474558d7196468d144c2226591d4347383052b16b2849e8cf20e828445371254acdb)
(br 154
(k 5 12 0x1c6226a488fa0a4444454314345c569290dd4c4414a99b639c44541)
(k 8 33 0x28e8896b0834ec9896729e4bc508d71d2312718cb1174ac48d291313249b8889562d6898719ba2564dce08b119e26caa8dd43458420e63d2b22e30d59222504a790d1c682847c6b9311c6234538c533643465a224ec648a12920511c632c459671065552523e434688c527623a9b8a7192898c312941438d2f0444bf2262855b2b22e4b08bd14e3248292f25238c5590d1968b8a492954c0cf2fd1326ea79411baaf8898c92aa59ca69411114dc9794923e41c6e8889d24f44448ba0a23e31445d2521a95ada04f8c326226d852e233ad196118a8894f29259cb68c91c61c6624b89652b25845c94f2d220c6191f29a1866892945c4943599624a6348f942064a2e98a1a2a65c5550aaa469d92b08699638d2f091a22b9861835d2525e594ac8b91a223456a4632c509492f238d370e341c47d3d1ba10631ce950c444828a6a3e6d8e7))))
(br 30
(br 81
(k 7 27 0x9d2fc508b90bf1966a8b31a227c528d71622f46286890b17e5b88892330c162888c522642c5e8cf1aa2ac8d08596e2f52b1234d445ce31b63a42fcaaa1a25e45c32d1114a38ca0923252648868a0a1648c4ad592221726d8d51c6828be9250bd1922e450ccb45c5b9610c347c9b8678b741ca488f91359c24a8993617a95895a1a41449433c6190d0a6a791742c22e649422566da321d26e8e7)
(br 51
(k 8 23 0x196162354bf10b3145e88e96e38c5c85f91930c19685942232868a08e318a1045089914e6486b8cb1924bc71a6e21a6e8a789918629c71a0a1c630c858ab23a3751706296e3a45c8979ae2645385b9a223244c5f91d33c4750d1c61d26e88c8cb57c2dc718b91a24f49890d1ba508869113244c4658a7a4a38cc30bd1a23a4648cb14a1922fc91a224d48c8b94dc32c618b9276374678e3414344719130cb2ac8e8dd45c791ce1864643153736c2ac1ae85a4629e8989197e282538679a217e8686b913464254869191a28286590b0cb344a51052e442c5591345c464db0e314e2ccc313125e354c91ba39cc7)
(br 110
(k 3 6 0x264558899d247c828d1)
(br 115
(k 1 0 0x0)
(br 231
(k 8 24 0xa98659562e66d8e30d72222be718e926a3452310b17f48d1309591326a30ca0a463a589113222a185c4afa464dd550c347c48c68a2e24a53c8b9412f41d241c8ea46a6891a524f4b689892307f49444489a2e2dc6289b2562be48d1d11d5249e8afa525f84dd1143422e8694f25638c528989865049199220e2468f91d21a4a4888469b61a29a8b69c6828275112d64dc8e96108f4945389f2562b6918419d22dc82891a0e19e4145b92526c2dc9ba1a09d32c628bd11e3a4469411254450b0cb24a5689192520e29ea09611a24d48291714c44c74a7a22e324a10b336d19)
(k 8 25 0x9294120c42c9b9562569788ea6a4f44453111a36c7183a53744c4954f1134a48f8749862262ce38c3189f44432cc32fc284a70b32264ac9a8cb1866887185591323a5fa2e17e5550d11722253cbe886a5e1c69b8991aa4a4a092332436c5595f2b6474918c311f24636d3b12320e858b69c68287483911a344628b914e27c62cc917a4f45b91f2561ec24a8996614a494a38cf2e65ac5998641453c9293742c3a5410b30b35044995f22e30d230c9284284db0cf1722cc538ad17a19646883a0a14448cbf0cf30a44865a2e2e66d8a114d19))))))
(br 60
(k 8 33 0x28230c7188925e254688a117253c558c926e26c658d71174ac9e88ba523a42dcdd262314868b591725248c4d8cf1ba475130c488ba4651c9d8ab1865b9532228289d8444d148c4d9832a620a618b31563246e8c521aaf889883868a3e434a78cb1974ec9496725e2945acc91c64dd111724f420d250d52844449b18a37420ce950c45ca9861a766d85693b0ab36c7192317a474304dd2869a8e709d2523a4598a717e5046b8928d72f4a48c512535e314539174745c87494a222af88893e31a48ca39861a245cb389b47c3a492a7a0ad33cc58cb41c2225f89b11730ca49351963145c96e28650862d174ac7389ea0a4344acdb46424a508bd286234948929292864dc4a4c7464494ab11944c224cf14f4d44951119248c2dc9f12b43444cc515f4ec48c949254bc33d1d15f0cb286a792f1193146491d30c17a8291908b33c464a114f5e42f88c91e1324f89191120a4bcc335c33ce91ba39d0b)
(br 45
(k 8 34 0x55a6e2fca798513e68c6a9712524bca98d10c513627d1f2565249e857cbf45c29e85a0e2cc98857d1738c5acaaa261ae2e48f8b30b3444444d111150c5e93d2525ac618ab22e44d2311f1a245c5091a1567484dd132164bc4692b22e86845c97a1a5ac8e93b156524a089894338c898c527a42c919293244c4858e34d433c41855b16106298d114e30c44c7d11332429e41a5611332d170a993123a8997e43444d3d0c12a64c4ad88350c3245fabe22245c689412564c46791a1964d48e9671362dc95a3e2262e4748d148c42c295231961ec4f8a7126838a196111d1928591f2622cc918d720e50a322be464db0aca9a32c8e851a0e1668692919e2fc559191352766d88b9c624656ca79ae0b34ac9d93620e584b591d21a4648b8c313248c6aa168285b85b9c616e749051a26e8e7)
(br 115
(k 1 0 0x0)
(br 180
(br 96
(br 110
(k 3 4 0x2824ac94905)
(br 94
(k 2 2 0x42cd7)
(br 72
(k 8 23 0x5ac8b90d1671946496d2f21aa32430d190523e871a460c945cbc8a518a9e85f8cb1862ac4f8a516238c8d13150433cad1193443449917d23a1c4868c52562646a9412aa0fa4ad231621aab694d15a9288e9492c253c9e93123247c6d90d15a344a10c92be27a3791707524a8c8c323e2646885686520c24a5592f17e0e85f8c91f430c528c92dc474b691923e3449a90d15a508568a55544ac6d93b17e4d50512523aa085f98a1ae314474bf26e18aa68648fa264a08ad1a2468a191922244c8b90b1251d2a693548c370890fa27c0a88e942254588d50e9294329552824144443ea1a27a434c911123236c5590521ab68558a11b64146a9364d420c648e926e3549497126a47486a9a1422fc8c95a17e6286191328642c718b12344f)
(k 7 20 0x105534628890ab20a1d51908a074aa8588a219e5685691d2563a4538d50a5174aa85103a41862932156415410ca11e2fc4d8891b63544c8fa226156919ad27a554529352625b49b9191b65088e99222642c9594d1b630c92a1a22e4348291d26e5e45692b29a5b47188e9325048d10512b20a918bf226284d1))))
(br 21
(br 78
(k 7 30 0x6884ec539865046888f2622b4ad8d52fc9793706541c508c905fa86898899561ec30cc50b912544c6491742c748dd0bf186868898b326c2dc8585b966264528e92623446e8a719244d2b05f2524d49794d15e11c8b8c30cf2aa56c651114c41488d1191c4a08b90e9294688a120a0b2838678a518650c6896611930d1f32c17e928cb26e5c4b090d1ba464508d135c3744a8a1222718db)
(br 42
(k 8 32 0x8914244c3884da92584748d11722944a8a698a2be5f828b12554474c911d6b42645091714a2240e94117225468afa17ea1855a524c4535051052869e8629255b42e4508894349a8888b1112144c492b1422646a94d2344342951d14236c9a88d46444c838cb17e3547492b1b6284ad0b30c92844c4d514348ca09051252b2434a38412c24444c8e32525b8919a21923884a8d11642549b0993141425ba7a1aa568db11d4647d0ab1662e4554e920a504718c92f43a4dd)
(br 12
(k 8 22 0x5f9171d226c50ccb172434978d725637420c559371ae374918e942c2fd071113242fca1919216374598d744c504e30bf19638c6891f232508db0b30d532c868a71423243a54110d26c2acc30b728683868a2e2be50c5996111d1868c86aa265b48f8c511126cbf0bf38c27c618e335c3a4dd11936ca30c314f44c8e9251c64f46d83da521c646455a2e262a092b0bd23c48d2f0c31068f88e8bf41c3546d94217e8685092f22e4ac9d8b914a44c67a1617e648dd31c32c1750729a354888db1ba38d05)
(k 8 28 0x22e2948291923a4ac558d51d21968388713622e868dd0ab18a264468dd1d28582952b32432cb691921637459a261861568591335c374929c61a22c4598b71964d49590b20e1868c93717a23a6788714a226648e90cf1928688693617e30c4c8cf14a26c65a0a18617e8992313e2dc748b12ac494e30a19864147189b35c1c4dd28c1aa9290d2844dcdb0ab0c52fc64931172344568a120a20a2348e8c51428c8618829922545c8a124a41c529611362b47d1232165e8dd0dd3a447c8c89ba163748292b1428684149923a22c988a10fa29c689ae282284e311936caf))))
(br 81
(br 109
(k 1 1 0x105)
(br 110
(k 2 2 0x8f8e9)
(br 42
(k 7 28 0x2be196858c2a2250c4189514a6b45c885850a3a20c5594d5f49a9611a2222569311234a4aa842d111868c88ea0a216524988d12344ec8994e18a534c91072269e8e918b0d12349283914245c388b310b35443856a9a3249eada1423a46a8b728235c598c51721722846a97e24a9888c9a21aa9e88c94e11a354388cf1f42e4a0a521a22548ca0a26889892a1630c9e9050c94ad0d08c97e3a4bd)
(br 18
(k 7 29 0x19245c8589f0a21ec4d925156294508b323e2c45e88596e21647c539864ec4c5411113442dd231192b448c509723a442c4d8c517232d071c60cb2bc618bd1aa3243d8ab19e38d050c32324146292b1c626c509ae08d48c8c87b1ae524988c915633c378b326e192958d50c944c47d0d12b41c2cc9b0c331444d610b738cbf)
(br 12
(k 7 27 0x444678a120a53c8b8992c250c588d51922ac9a8ad14e19e658649234c42e4d113126c344a50ab3a432433cab0c92fc508b12aa35450c85a4689844cc5136718588cf1c63144d9ae2464648293b2163a4c308cab64ac3d93526231c2f93715a2c45286f136314838831ae434599131962851f)
(k 8 29 0x24a45c33d190c52fc3547d0e92dc4d85cad626246892a76216354a120a0b141c5c96b192414469351d291842cb923a2f4828d55043a4929322942e48989b34442c918c914e45c6885e8b9226354bf13628253c6890d234354a10b92168286e24a71814cab1c632c4d93d21a6b8828c50714648586f14e4c47490d19217e5b98614344c8c96b15619e6590d256196648a70f6294858bd18a47c588b71723a42fd070b72cc2fc648919aa5086593b246828508c538c26c719ae17e54c8585fa766186a8bd22e26c9592319e4ec568d11d22dc5c9071662840b2a195f1562dc6a8bd0ab33c32d7711358459867a0e19e4d8b92fc1ec9193b20e5e4a093519e8288288e97e7189191325638cd70dc9d))))))
(br 110
(k 2 2 0x858e9)
(br 51
(k 8 31 0x1b64446a91d27624c918c31322c48990b1c63a46b8419232cc38c9f14e1b6568afa822f4628599132465586d9234dc30c658e322626cbf056a3248c9791f29a474af8c52562f448c8722e32c868b72822e432d050b31f432ca512b26c494e315336c4648b94330c23c978cf20a29458a166385b8b3112294b08ad20e3542fd131c64c4a111f24646482892a9a4f46d88ca0e23e4449796e1628e8889054d436cc50ab14a3150b10b0c32fc828e32f457c2e4ab45c2945596126e35c988e315a2fca10b918636d0d2442ac5f8d511a2e4628b725e4dc958bd1c626a4650511930c30c89a1a15632d171b616e26a6792f11e2947486b96227c3788d17a3150b0b71c64c4869424e89192910d4c46194114a4bcc9)
(br 42
(k 7 27 0x5b8bf1a212a8c8e31b623a6188e9562324748d10b6744945251d21c4ec55b5e53cbc8a1ada2be5392b29a4344446193b2464d4be94d12b4747189596e2646a92932441ca690d2324d49491d414464569d2162294b688d20aaa8d9867a8644c5287d37e324919a31c636c2652b14e3447494f4dc2768f9070833a49a9291c6a089595526e314918e922620a6aa7a2322fc829171c6324bd)
(br 78
(k 7 20 0x458c908b4342ad1320e20c22c5592b2628c89b8ab25e5386d88e1564bd2512f24a6188ca2e1ae38c748c920e9189191320a45c718e92da324b1055a4a41c71a8219e20c468c31c636c648de1962cc619a215648ca08c91a2508688829962dc898a11ae36d1f10d26e4ac8b81d12b5b45b90712323e5dc958a12c28c85b8b357c47d050b726c44cab0c34ec2dce30e3314bf)
(br 94
(k 4 10 0x1170ab42c4bc8ba4a4ec9e90528238c748c9)
(br 72
(br 18
(k 6 14 0x56a223a45b483a4a2868689b28210d3244d8b14744448e8db1a28c85c8d121a465050a1172294589611ae3a50b11d4d456c8588920e4c46d98a2824a4559051ae4346493726a5c54d)
(br 12
(k 6 18 0x24a4c494885a3a11d32cc90712fc50d3d0b72b42dd6d10b5544448691a24a44485b1217e4d8434b70d15b485929414445350a51b645c828c4942344928812522e5190c31c642c65a82232444508c922636cc5)
(k 8 28 0x444928a6a1a4dc858db14d48c4dc64afa4f42fc9b13d4a444486a0a16d4449488ba4ac48929315044ec858e911a8e88e8a51b641447511464474a68ad4d4284649131b66289289328630c988ab17d35c9d96d21a2b46a89b19638c6dabe1313243891d1622944942ad0d5341c53d07d5b44d88e89a4d444cc50e946430c3e8b919253c628952da09aa684da1a2ac830a09aa584a10ab18a2845891a15636c5095a22e41c8c9111924142dce321a22256871a562266297e1b88895f18636c9589b0ad4c4979293122228c88ca3a1869a8630652dc38c91a2e1aa0a86191d4142b55510720a36d3d06514a1f4aaa1620a8685f91d50438c5b9353241bc5b8bf3144940a23e9aa1c46d8ad2842ac2dcad14a354718b12344f)))
(k 8 32 0x17e45c918629663a4558a12622e48387495a26c32d0d0a121c4dcdb0c5186718828e335c6249a96d28635c4d91944c47c9792b12932cb99050de21c50883a464dc234ab1230ad2dd4d11919e598829362329a88291947424c658c321a5044d89da3aaf861892a3a628508c538c464db2bc26462971172584a094d14a2c42bca10ab3a50b0bf23216e9192b22638c6d95511917e9b85b956232cb8c198a16e3545590529c50ce9123312a08918d528416e5c8b11aa23c3793714a3a48988d14219e6ba1621636c678b31aa2945c8929062fa569310656b432cd111945c3447b18653c42d2b14e3a43a541171534868598e32fc465551230b942c8c89b252828538e920a9e98e2d6444b097929a50498a6a1894349e94d18a4bc5b8a532445c51d312a647c8394929a4f49593512b4648695f20a38c6dada0c87f))))))))))
(br 110
(k 4 9 0xa190d1562b4898949d23449e8d7)
(br 130
(k 6 20 0x9d2925b9722768e9791493444a8bd1555f448c8e9174bc4ed0d1561c64d88f91136c9e8be888a465251912b2765f49a94d11a4356d0e31b6498608cb0b71ae838931494bcbe8d52764a50b)
(br 140
(k 8 24 0x42c958930e92c24948eb1630c8f8c1b362fc33d4314345c68492abe262a98d0ad626e4746195f56c24aa78c333657c4f8a72a6504b595b17e5588b9b62a642c8b8bf35e654c792961424a899314f442d771172562545989f21622c8f856c98a2242caf94930c5288b96e1565c88595a5042fcd119e11a9a8e948c21636c833168386796b2c245c748a991732c4687b09b50c4f91f0cb2dc5c8899ae28e59889a564342dc67a0e22e618db14c45c5590d27a4c44f9372262fc50cc924635cb090723e36ca1)
(k 7 27 0x22e2be5f8cf186282558e929236c8993d0cf2be38c439412564bc9a8db2169b832d5f19e2ac5995928e2dcc49492a64d48e93b0b342cb69912824ac9e888931554be895a26648494aa9712c22fca12924c42e8ad29a4f4b694321a33c6d91141c2fc898e94a42dc6791d2925046a8bd17d1427185b916276898a08e32d6474a491a1172fcaf93130c57cc911d4ac55889911142324a0a1622e9e885a6a3a523)))))))))))))))),
(br 141
(br 96
(br 162
(k 7 36 0x33c7194318a509851622fc2e8ab1b63548997929a30c528b91a25844956d26a18a8882ac8d24636d3111123a948558db2b45e8509923a450d3d04d97e48ca091f25e2e4bc961256524988a11d24f483aaa17e2765591724a4c4628db172868508858a52342cc56a222fc314b714141c284c927a216868a097236d19046986294a091926a56c5f89b2b2106958528ba14d36cb92521b64ec5ba7a41c465230475f44f51d17a828e71411ce3a4dd)
(br 171
(br 146
(k 5 17 0xbd0cb162678ab18a2dc688bf17216e8b8d51c62868990d0814646d8e7)
(br 63
(k 7 17 0x2264142ac830b11064d85ea861f46885c9051ba474930ab11332c678d754c2326b8dd48c748448a10fa3445b8b92cc24c5990b226354688c94343a5170b936c71865888a3248c6b88d1622f4898ab23a22e748c91c639cc3)
(br 99
(k 6 25 0x4745b87b26a4a4988c51ae50c26d1123e20ca984d9962cc6e8e91b638c53d131492328588294d1ba39cd111d1362e468a1a2564747394f28237471a2e232344af88c8fa5345e91d2263a4558c91c639cc3)
(k 8 32 0x13d25250cb89612461f45693b292564988e719e354a684646b9362acaf9591323151114d2cc35d0b1c626283873a2627a5e8dd1d22d641c898e94741d46a89520e57ca190b18a5f442c7d1193a4468829ba2763755517d444a68bd1c6a08988d71a2868619b616e1066d8ab2164a4a08dd1d238d1713121a41c8e8c523e42c4a4b91ba3a44a488923216325190d144c2928e9051a223c4190d29e54c898a735c35c8989b162264688b92cc738e304c94a6d89a8468a54648886ba3a2cc35cbd1c62b2748c91ce6186e23e36c718ab17e32c8e8e920e23e444749361ce62898a9e20a1f4569721ce5549893d50c41474a161864c49ea322164148c9432224d4718989a22625fada14e28eaa8e729e898739ba0cf26c6591317286830d6d28646485863102136839130652cc2c48311e2e46290d35c4f))))
(br 189
(br 99
(k 7 20 0x11a5044153b14e2647197d1d21366b8ad17a37429c6b8dd1d21f4caa3a14e4f4a7a261724750d0d717a36c6a9131ce92826d112b235c9b99b2a64bc3e8b921644c598e9292494739a217e42c658db1c68b829d3d26235c8887d21a2cc8e88696221e8986891a0ea6486896e2f4558e91c639cc3)
(br 63
(k 7 22 0x136a087d0752e48b9130cf344928a713227c2fcd517a13e24cb714a17e7185c852a9e6d85e8cf20a4948990b1966b8418688ca1a23a88d0b332c53891a2e5648e9131aa11a5584497a38c748898e926e4bc9889ea322347d30c32c7193523e2fcc91ce21639cdd)
(k 8 30 0x678cb16e4bc5e8d522e47464886956314415070d148c8588e9ba3a420e6790b464434538d144c474e31ce1726d8a084da622e4b31050950fa27c53a3244c345352b24745e90b11a2dc748e31ce6184f81d93632cc194f0fa14c30ca70a71ecb988f22620c26cb30514d4ac8bf111162a18c509f42cd711d1c62e46d9131ae39d2508fa224646b8dd17a19e3e90d14e2e46492f0d144c6a859a161ba5585b8de282465291323a444d250b31d20766ba3a10e226678b924a42c5991d14ab585f8cf45c4749d8d722629c44cc916620c558b924a658e711338c45cdb1051ae2b24d8992162324988c8fa14a468c911929a2f442c6f1922349f09b052a0a8c8ee1c65b8e730c43)))
(br 63
(k 7 23 0x16527a4a4aa8e31d24944a4b90949868c89e8ca18638c8c8e95f42b43ea2619e26cbf1251b62b4689171324d4a113d324738b691126a465050c310f44c8297a2924646d85f93642c628b94342ac26cb314e3a49a91718a30c718d514a39c82a3a19636c618e915a44c5f91a18e6e88c8bd27a4948690511a264589590cf50c508bf1ba314d7)
(br 99
(k 7 25 0x5344d446a0a36c4d55f111624255290fa2b45e91d1c63a44c48ea0e0fa4446d8e725238c558bd2dc44468a261566e85c8d143444c6d8cb1663a43e8e20c350ca08dd23a4d4958bf1c68b86b8ab23a4345c8dd1d25381ae52a0a4445b8ab2be41c3e90d1b652464886a6244c568e74645244750721a3748b92942c2dc719131663445f8b91ae46456a4a10f2321f4b70ab42c898b917e3746b90d1b639cc5)
(br 45
(k 7 27 0x23e41c538b117a3246a9291ba4348c8cb21620a67886a26222598949d226441c41cb71668e8e711d38c1ba8e85ba0a4648890d1ce33d6b14f36c4ec6e91d21a8b868864a3239c4650519e232378e0a5222e292d386f2dc2cc7b05d4d421c4f91a2faa09592164745e8e91c6618618869621f43d8a72562cc508bf10d33c568dd17a314d70d111d42c33cd71c64345f862a2e4c46a8b91b646525)
(k 8 26 0x11113b42c41d1d1ba5b91321a2166586894a196958658ee2824948e9052163a4cf1112322f46e8cf1d2438568bd14a2ccd709ea3a17e828cf1d243488ad610633d171ce17e7188c9b628226426ccb0ca2dc588bd1d238c4f43e8771265983e93d22e474a708d1d25588e8bd0f6224468c594e2dc438b11563786599239cc3065a3a196889491661c48b9612b223ea19352264a4414bf1ba23a7486189ea0a2343e8bf29e44d1905c97e9288c9b638c7384d95313d27c6d86324a3543a85d0fa1725991d17a102558dd1c65b88c8a12b248c6e87d17e246588cf2864948985e9666b89288791935c504c323a3a46e8e742c4948c8ad20e44c6588ca163749e90d1c635c6d8e731437)))))))
(br 69
(br 110
(k 5 15 0x2464a48b8d129e5045c8bf15a584a9895a0a3a4a190b)
(br 142
(k 7 23 0x284558d52b64ac9a8a718635c3a51311a2dc659111c613e1e44698a1966482c53720e23c4d8d521635d0d0b9a1a97874a2e20e38c9ea0a1563a46786f20a4c4508b111a19e8686b9860f63a5131aa32c26cb70cb32441ca51c6878e7)
(br 162
(k 8 25 0x32d050b94c44a8650b929c62898942264224838618fa9d8a6966186264a190b16e2cc9a9291a24c48894a1362851308891a2e450a3211a3544c94d142294928e95f4294468a735c1f41f5191055345d0d518638c749191322845288d48c5348c8d508d5f46787711e224929231d22cc5c956222464bc96122e42c9591332420e48c35d194146291716644d3d11921621655888923354464cb1d235c6d95a2b642c7189ba4a4ac9e91719e41c9185ca0a3a4bd059a224ec978a10a133c858d710b2e49285f95a166839171b6868e7)
(br 171
(k 8 27 0xb920ea789b26a17282883a761662f54d0bf3144c89d86f1665dc4ed6d13d554910b1172418928aa8e92e4949351c69183e8cb1a21349194a0db4f4a10e31074ec749251743a4ab0cf14a8c85c8db216568838d54342324354f2344ec689531724bc948ad19633c8b8e914238c55888a1a41c1aa509b622e29a6d8e320e5283454d20e91843db92529e8b68ad21a33d19062a9a464469115053113b1195b4909292b24d4414bd1192b42953d10b41c33d25262434d714f2322c4538a12562f486861ab2648445372862644092b2ee53cb597d17a524ac8c928e494434b32324a49e95b20e898e7)
(br 144
(k 7 26 0x354a516628462881252444a090509b262a7888a261aa50c61afa1866490b0a714a9d88995623214a468d52fa324b70b322639c5093229a1ec9891122623c8b8ab1c642c838d524a588468650fa2948392b09aac8659190fa23c26d0718a2cc858b71d2494449132e42466d86d9964644ed0b1362cc899112b41422b4838fa6b8629130d72fc9b92b19e41442d0711a48c648e31d25e8354b90b3324898c513642c8c8d727a39d0d)
(k 8 33 0x53c889132522e491834471a9a2e46a90722665ca494315636c749652461745093d1ce464cea6214d4c471a6a29e858a69551aa48c9e97d2262845c8ab19245c859074ec47c9d8b924638d0513b252ac88882847d464898b320e4c4949ae0fa928929191b62fc7395a2762ac35d0522244c718e91925e8588ad0e236c958a19723144d90b192464564d727a494898e7434434618d117e32c8f8a790d21683867936464949411c64ac464e910d2325944353b2523a48fa224d44f49d8d51b6284be96d22e1342e90d17e465250879115345687d2ca29c1f44d97e5043552508d21c445290c52ac194aa9412e44946d9423a49e88791146445c2451123236d0d4c42b48c89aa524f49290d20e56d1313d19e1c44c8ab26a4c45b43891a434568bd0b3494899ae39d7b))))))
(br 60
(br 177
(br 110
(k 1 1 0xe9)
(br 45
(k 7 26 0x658db22639c678e313e3a46a87186191a5b888852a9a39d3108d35c3141d16d1345f83e82e8d529462972156328d103e8a53541c89908a5086890510635c558b317e38c898a11724944c8d50ca5f4b102c91a3a86a86891a1c4738e91324a8928c31263a4719052225e84ed0f29a4f45e8c523e41c42cd7246464749251192e46a8bf1b639cad0a709333c6d8d52263145f8c91ce45d0d0e920e3144190b1aa32486917162294618e320a39d1d)
(br 99
(k 7 20 0x13b1c65049884d0fa46438d2509b43456856a9e3a45f8bd09913641cad93112933c73a261d232c4d91323236ca713116e39cd114d27a434568db1122f48c8bf22639c599720ab464868b117a44c988b335c414588c914e254468d70d72646891117a33c8e8e31d2354c3)
(k 8 29 0x32c748b720e4948b94118a42c3e8d510f2f4648a51c623a829232322465f88588923248c354bf14a2ccb90a520a6d8e70bf09b2c49294323229c628bd35c5f4a692317e39c8293717235c1c47d156194a0882a7a3547185293d4648e8e92162f4c3088a1e4f45e8bf21a4bca09252463547491920e20e5c8c512342c648a7a0a1a232c5f9074ec2ac678c91d28e85fa2e17e324e31ce161294829b628642c42cab17e48c5e93d232314d708d1a232c5b8bf1ae0e44a53d18a5048b90b1c614a8c88c8ca4745e8e930c37058a6245c6a8c914e10e5b90b13744c44ccb2762827191914a414464bf0b72464c4528b32e4584db1ce10d2cc828cb35c1f4528a09724f44f5191622346a8e31564745e8e930c7f))))
(br 162
(k 8 30 0x568db2524d48e9890e2314a185f2ee5345b8598bd1263a4bb94928623461a162163d88891d33c3547d1a22224c4568e32565246292517a2e49497e17e3451710b2225288999214223a858db1721749896d29a2f5071374f41668e93b14a2e49e8bd11a324949311862fc5586ba223a47193522e9186d88d1552fc8b8c943411a688b71721d28590714229ca08c524a2043a90d1b64f5191110a527a8394d0f614a4690d10d33c35d2305d5f48e8b091d38c2e4bd414738a496129a4a4568bf2163a4dd)
(br 144
(k 7 24 0x14e4f51d12a1c66289e9961368695511d4c48b8e923239c444bf10718a174889432aa2545f91f23253ca68e350439d25085a7653426d3134414aa68892464f45e90d17e39c434929660fa9897218533c7194327a5546a8bf1962f44454f0fa32433d351113446292517246473a2621a29c4c9252824a429d1d20a1f42ccbd18a4f4d70d51313449e8d72264745e85c98a18a648e70a6a3a5586a93d1f438c6893d2dc8589ea3212a8888c9d2618dd)
(br 189
(br 45
(k 7 29 0x5089e83e96e528ab29a36c294b303e94a1ec748d55f42c85288a1341749f03a3444784d92a1263287518a0ba408c90c5264174b114d0b14449d87116e4144c84da4644c6a8e31d24685551129a264928a71b639cad0e916644c719292225e88289b22639c8ba1a0c32cc7191718a564738c90c520438d29125504435111aa16674a3a20a3a4dd)
(br 99
(k 7 33 0x4c48890b2ca4a49e9051b6354648b12da5643796b10e4ec528ab13145c7489894e4944a44a54d21a2b46d8bf1ce5c85c8a51255354113d2644ec5b85122e29c588b314abe85297a136246928e30ba54c6a9112823a51d0a12862e44d53723226c73a2622215a92841a0a26c9894317a44cd70529ae38c5b8d119244c5e8b912a2646a8e930c414dd)
(k 8 23 0x20a6b91111d41c8f9352624a46e8599d22228c90d1b638c29c62a261ba19e8c8e921a2e432c9b18a2dc71a9e20a33c5b8d71d239cd111d1c642c5b8d71b639d250a519636c738e345c2c41ec88a3a39c8289f1562e45b8d51c60e28c8bd1413a4c30b708d1564348e9361f4748dd09b41434489a321d2465410b72e42cc838cf42c5285692308f42c8e9051ba4f45e91335c2fd170b9232414868a719244c6891732c7388e8bd17e718a69b61621ae8e8e720a27c558b91aa42c5b8e30528f68c8bd1d2618861c642c8f89894a32c4d8cf1a216674865a1a172295191172fc32c43ccf1c62349b919172898e711936c33c17e589364144dd0b17a32cd70c517a24c4d89f0bd1c4648e31962545c8d516126a2c4991563a4c30e93747f)))
(k 7 24 0x9a93d14a3249197d29a494738888e74643250509b262268718e745c535411130e9314678b71aa41473a3a20a44c7391d22e8688e90708744cbd14d15a5b45990b1423148b907292222869252321743e93d196414445133444346593d2924a46d9311d23145051922639c24cd12e45f45251920a24a868859065044951d27a1665e91318a6b8988d7292504628e322639c828d50fa4a4314bd27a22219256d134744f446a3222e7498623a3a4dd)))))
(br 94
(k 7 21 0xb908d36c4d94323a224648b326a4a4888e307f314568e924a44c3a4264d722e29ca18b718a30c6d8c916638d0f0469d231c649232524146d8a50ad35cab094a4a19e888b92464145b94d0a741c8b8629c65f85b891a522b46295517e50cdd)
(br 62
(k 8 33 0x6191a31c44457cc32264ec24489a0e33c529231c66489b11934431cad0b707f294748e306194e224c5105344868948a519e5992543c19c951720f62e42dc6d8b92b43a91705c9864f91d09492232c4f8e332441d0510e35c4d8d112a41823a838cf22e1066d90b2dc4486a90e434218671664646488d0cb2942cc98a3e35c898e312526c2cc530d71ec6885b89f17235c418a509136c718b32321eca705c96eb088e9312462e43d8d71b6388639d22265694219e0d2598a124638c444c30b94142b4d70c526c6485689f126254508c511126c8bafa1aa41492a1a5f8e7)
(br 97
(br 134
(k 6 17 0x6283d9621a48285d0464a71052c4388f63249b889196468988ea27a4649b90f1362fcb312a27c2fcd51312e41eccf)
(br 142
(k 4 13 0x3a464898a1e1d2a08cf162534529231c62dc73905)
(br 46
(k 7 23 0x3546383454d444719132622ac858e90c94647384c84ca7a25467a0a0b728248c9b8cb262a6864a7a1c4445190b3314315c11433547491300e11a3149e8e728244c8c8e91546b90b7340b741489a7a33c9886483f92a31455a9a39dbd0b70c75348890b1d21c48c8c91ced6834471a9a3145c8e715646438d2319e35c4f4b31d24c59d)
(br 116
(k 2 2 0x5b48d)
(br 182
(k 6 16 0x598cb13b36c5c8ab43c444a697e1b697868a2e42c8286288914a42c5c8b32c2524909ae262678e302fa22898529311b61d4b08b317233d19)
(k 8 23 0x990cb2943884098a15c718a695616631c65162192314739412be444344738bf0ae38d4d1560e28c8989623d84f8ea0fe5c84685394a2e44d8e323239c6482448d2c4438be9261722c46513d2641c4752dc14a4693d2262ac9a8e321631cd515f0db0a5444598cf2463250f1112fc718ab1ce21e948468e32ce5f5050e744c1224687146448cd711942dcd08d08d1124c8d11722542349e94e1ae588629660e862847d4d234688e70a5324294b90bf0d426c71091192378489aa07a328629321a258875216168a785554d4449895922e2ac6b8e3216252898e713d465bd13d07f122204858e35344c46508d2543a8828b927a4d4d5046922388a696211a4cb5a0894f46883518a2c49887512a1922628795f1ce4149b8e35344f431c8d19e38846aea2aa44c2953d26a38c639aa0892349e8c71a22e4255050ab1d41fcb10210d41d0714659d))))))
(br 110
(k 6 23 0xb1a56256a48504ba96528e5ad2b1ae8e8a0a765842ce63a521aec184da4609b29a8ea622523884991e47ca991315a3a4a190b)
(br 134
(k 6 16 0x1070bf44482898a9e3444451711750c62865a1618e42c890b92cc8c823a5999623a6399220a6d8e704da4a2fca18691aa3248b84da2621ccf)
(br 142
(k 7 26 0x19259859887132324628672ce1422f96e1229b9110c912289833c3f94220c658a726c102658cf2264f4649561329190511a12232489a5610e44c638912c43145392538c2dc468b120a3243d8e345c224314991a426c22467966748558c525e33cd706aa62414649171c6528e7)
(br 214
(br 70
(k 6 18 0x26e4d44d8d71a22daa089929e51c484cf1312ae8985b94130a4845291321638ca3ab62323a52913556418a8c90b1b61b69b8509c632473a8a1a2465230a51ae8284d8e720a2ac314db1c642d4d)
(k 8 35 0x9e80a2878db244b587b26a24a899b913e29c388a11662c4628991a26949d95a5046483d20a099222568d513e284408952765045b92310ebe90b0879321a2589192165345f93d1ce4149b0ea1a216e6586da3248c858e719238ca506520a2524c53d1ce2bea086a94244c134b321620a8c8c52e427656898a7a42c264c510b13637843ca553c244749451c69b88289aa563a4ab1314645f8a091929a1d4828bf2e426e88a26b684d81448c9221a4598d122242c3a4991721323894d24639cad0ad3143549890e2042842b4991a22e4408e32940a14c49294f32287885a8a2e4135410e21725f888a2615a8c826a0ab68750b433c7482907a694438929561448b8811b61c43a8d52164ec628859722c44c852afa324738ba10b2321c44a9111722fc5388f11944cad1961568288318a504d7))
(br 158
(k 5 14 0x4c46a9171b620e414414db23248cb726a0ab31c9b1661326b913071324628e7)
(br 182
(k 7 17 0x16219e45c6890524a36c910a51354644648310e4146894d1626381626b8a523448a8220a464b70a09565984d9133144eca091926245c355131665089d91923e1b6629071d238c42cd709b1ae689250a51ae36d4f0ad1325988ca26878828a124a4646a97215a122a685ba32414234d70ad4941fc3d22e2e4bf)
(br 46
(k 6 17 0x2344884884894e14e89852932568539ae48c295170d73442448ca4a31444c5290e14aa08a68b117e354b297229a14a5ca0a39c314c9)
(br 139
(k 3 6 0x20a244cb08d36c748e3)
(br 222
(k 6 15 0x4ed0733a24a85891a2244c26ea6aca4a415646a820aa92553ca0afa8c86aa6a11a2fa5692517d4646b8b920e5f88991932473905)
(br 230
(k 8 21 0x44c53489a8a0a718a38d4d2269d84d8539222225295a25e30e2454d1ce2853115506292228652871936252b597b5342beb588894ebe8b5a2641573038d111ce136828c9534b18a089a4848c9135e411918a538db4c4234ce9071c6529050e92644a453a26a78294ad2e42b4d711942c53444505226226be8e923239cd1053426a625397b27635c8994708995a2bea69071c635d4f057d1f5cc52888b0629a7192308397b2b51314d6cc26d7951413157ca71ae44c2c6a697d1ae44d4f14d2fa504a7a8acb88c8a795a136a6848a3eb581fc9b2326882689b4142349909b11ac484c4db1a2504438cb0c6134528e32dc2b4658931d2858de0b92b4408750ca44c738a123250525)
(k 8 25 0x25209144d7d276222a694120a0913148c8bf1ce414678a133a2cc588678b31965693614e14d26c7f0f41225384d14126c87071a623485088d1c629aa094a136262a08a094a276b58e719228239c749322223a47192b20e464ceac60fe39d1320aca88885b8e91c636c858a143c15a9897e3244a453a261292b5191534154f1311551ce41464a9a2cc2688fa8242c838e31d24848c9135e42b43a53b14d17e989131ce688678c5121344d704895a5c8538afa9a3a4738db1ae26c2349919e111534a38cf24641c6b97e15a5c8a08e31325b8888e32fa36c748d7312b58294ad4641350b02c4bf16e8885ca16354649051d21726d887107294718d753c26c659051ce688de0ac95a878a6a162844391922636c6a8b90ea39d25)))))))))))))))))
(br 144
(br 69
(br 110
(k 1 0 0x0)
(br 134
(k 5 14 0x16644c29ccb1424945c8ad1b619e6a85c4db4c48386ba1639c30d19)
(k 8 33 0x264688b90b9414718b716629c254ab17e2c43c8e714206d94a24c3494510e4dcaa8954f43c90517e264588ab2162dcbe8c31c66a86aa2619e2949b06d8ba2e45f8a12da39cc50629866483d8ca0fe28438c9f20a286658871a230c4d91909e9b626c6194a07f32cc910f2da38874a1621630cb305c90541c688e92221ec4d8bf192172b696e14a9884498a39c7d0cb14d31c9b8b117e48c4649b14536c618ab12344c948811c62aa6a89d9d21aa31458a624686589795336c899112562d6918d10b742c628b30a51725886da3222648c838c711e4dc8f91925627c948b12fc5595a18620a5293d35c48cad85c9aa2641ae85a4a4ac4d8b710f3a430d4d1232346d8918db2563785f99e21e2265fa2e25652848d1117233c6da0e06ba1683a0a112718899925e84c8a70bd224508d52163143a4c313b26e888a51621d298887a2e324324e31ce4151d)))
(br 90
(br 110
(k 1 0 0x0)
(br 189
(br 87
(br 171
(k 6 23 0xcf21627c529051623144088f1aa4ec928b715644c618e917217a30cbf1ce2b622e9898522641c41c8688eb7285886985262a189495a2624948391d20a23c86a9a26ccb0c520e718db)
(k 8 33 0xad9312462dc618e91a235c628b323241c5884f4cb32430d4d0e92343256d2561666789b1ce4143a4ab10538c49474a2236c2b2658c519e30c6b91942c33c3548d1322e4948bf2464dc8c8db2b43128394d1aa4451d0ad12653492856966284838a713623c988e71b6868264d720e36c718b71d24a4bd09923a234a685727a156868d118a21a61931232204478b723e41c6a8a71363a45c8e70bd1ce1266197e29a12943447889172354988b743c4954110b1a2528bf11d2229b864a3208133d050b347c4d82991341ccb12320a718db0ac5348688f2624f439d250ab2dc2dc8695a2462acd50cf41c4349d94126e21aa69252e654c8c85f11929420d0718610b41cb09a344c4ed1f0d54c44f48c94d11a8b8d19612cc2dc9b32c414e30d71c65e8db13b3a5b1))
(br 51
(k 7 25 0x47a1a2325585d093234a68ad27a2644f8c50652f43e84c99224a5b8558479ae5288c89d9ae4aca18ad18a1f44f8b70b326c35d231a22fc570cf14a3245889f25e4945b8bd2462642acc520e2fc810cb15a988568e914a6a8828d52e47385e891a26718db1311722228688891a2c44083d956264918bd13e132978b71d217e6a832d0f2164c49e92317e45d4d0d538cc3)
(br 63
(k 6 18 0x13635c8e90d16241426cab0b14c448ce31231c63a4679aa31417cb91921565287196e39c6d88684d9962545845e9322e46a89f1b642c5b86a9c6196a68ab2323a4c3)
(br 33
(k 7 28 0x8706510b2acd72462344989b16e3a4628a197245c6a87d0d51725f8558d50f641ca489513257c2654320a1566b8cf0991c435c8327629c4648d1194c442d1d17e31441c9b09b2dccb1ce136246899c636c32c888888b31328992329a27c5b8db1d22262fcd50b738cc3)
(k 8 23 0x10d22611e6a86894a4148e94d11349430c52a2216e438e915a0fa30c868db23a3885ba0e20e4343290516e17c7188f262504739361124348297226e2266188990e27c5c8db1ce628888e310e9a8618cf15a414d708322624c618e942c4f4568db1d28c86191f0b732c959430ee17220c8f14e44c2f46191f16223cd712618a30c7b083abe4bc8c8c529e47c4796611e718db1ce1665348392b1c627cbf0711861964691915a14a5b8db33c2b14111a4d46288b94a42ca686aa0e1d2294bd0c31ce5b8739364642e43e95a2166b85592944436cb68cb29a8289d8c32164645b8cf15636c7493115a564a6aa617a44ce309b09b5548c8db26239d0d12b1862dc738ab1ae4ec71911475b1)))))
(br 201
(br 33
(k 7 21 0x1965283ea562e4748e70cb2326b85ba2241c598738d716e629350cb1861864d8c51ae46473a2607b44c5c97713b4446b89b17a2cc5895313e4d49792b1ce48d430c32521ae8891317248c4c84995a1727490716e1aea98618b73544a4a542c4d46194316e718db)
(br 177
(k 6 25 0x1261965b4859860be5c93514a464688c52463a48b90729e29c35467a264c45b8e70cb2fc30c6792b1925983e8871862945892326a39d1d14120a718db)
(br 21
(k 8 22 0xb724650c8c897a1a16e8e88ca0a186629071372cc30d6b04d99633c988c517e39c91a564d420e658bf19e35c569191ce8989490d1aa27c27d2f2768588991d38c6d85b861a863a48c865a1a41c738a19664142946b8e711a95832d3b4749a8c50c311a4d4628cf17235c8c8e744c4746b91925641c8988f11a2dc61a160c344c829c636c4f04399635c2cccf21623c408930e92ac468a52321ae5c852a6a314988b71ce0ab32c5b8d513627c5284a9663a4c307d23a2f4a69c636c7f)
(k 8 30 0x26253c738a19ae2f430c21ccb11a3a53b0ab1d241cb709b4749a86598a10e2fc5388f1aa324468c517233c6b9191ce898324cb18627c6788d1323a45b86b8b713ea98659aa1ae91a161aa33cad04a89f1566189926a3444792522e2b45b9231d24649892b14a2e47387492335432d070c319641c6ba0a1ae1d26187d1364c49e865a861561f43b11e1869a8b92563148c8e744c27632cc31722949190754c2cc9d8869ae2e4529531aa24c5b8838d54750b1fc26e65867a563a48c9311ce2be8e8648b347c24c558e945c4ec73919222b5874a4617e2865291d1ae4ac73905246a9865a0e2224acc526a10e30c4d8cf26a5b48b9230c94f45c88b98a2b48c8e744c2cc3a4c30ae194408a10fa21c5286baa61d26aa163389891326a718db))))
(br 94
(k 6 16 0x3546d8d70c3524858ab16e534888e310719e38c2cd0b0d72ac5b8db4942c64d8b73a444c5f8cf11a36c438a71c62dc52871a3a17e9a8d72164145b)
(br 62
(k 7 26 0x6190d1aa194478b90a22844092b20a4c4858a514e4748384f4529aa4748288ea1a14a5c84fcd52b43553109b30c4489532c30ce303d88714a5396116e464918c323e42cc90432622943d8e315a4748593e19230c528a18478a518c298832262b450d31142414838c312a6585b93620a718618a522444c5b8e348caf06594a6b8e70cb0c34449e96d13621c4f9251c648c4950b2322168387115a598db)
(br 46
(k 7 22 0xc31d2a684795a226169590951a430c7188d28a44cc50e34c46889197218a2353714a1d215a41ccb1a22049b8c512a36d3d0cb18a2e45389510e20c8394114a2c4619ae29a648e70b94143148985ba625348890726a38c528931aa2c51d0b918639c5b8db1c6226748a68c342c39cc515a21632cd70b187b11a4c44089f3146a8b11c624c52a3a098748d117230c989ad2261b644d3d1c64dc2bcad0ad35c62862a3a324738b614a32519)
(k 8 28 0x4f4d5192554738e316626c6d9350a11a25b84ca5e21e4ad4d1133a4262658e957c2049e98a11a2642d0e90e234426a161d233c47c74a9a1568b8651b638c6b826972b68268d5226928268d505a42c528b91b644c6ba0e11a11a748cf1662946b90724a345110cf0bf354628b7246126a286baaa1ae9b88584aa265586593615632c8d2621aa5c8db2b423468a0a24613d3551328231288892a163244946d8e918a38c4a4748c544c5c86d84d89a38d6d0ad42c44c929ae878e708f1412ac898c31024a4718d51d246846a0ad688384dd5f099314cb29a1965b91104ca562228995620e2ad312521134c4d51c68e8748ad464284539610863444a81c48c91a44c33cad0ea284448d12bc1a48596611933cd71432e4354bf13e2c42c66596b262224839431262fc4f8b326c2e44149513635c5983893b44462919216224c31ce36d0d)))))))
(br 87
(br 110
(k 1 0 0x0)
(br 177
(k 8 25 0x1aaa09052549b8510b93141bc5394a18a648651ce28417444cd512a3249e8db0a1294748710a126c5b4c51ce3e86d90b4d4324838b718632c74a320e31f4648919aa30c498750f61a44f57d2223a4388c519e204a685a20e588a0932292534829171c63142951124642c38d1305d464534e9071a9a3a53123425e658db10648c628b30d742c43d290b323c354a70db4645c84997e5684ece90db48c528d720e3245f8b318638c8297a2263a4bb92f13d324628a729a294599352be1329191126245c7390518638d1d06499653c828d10c928442c9b10536cbc8ab0ab4942ccbf1ce4650d)
(br 189
(k 7 23 0x1312222225f8e31552ac6d94d2160c942c529312863447191f17e9593d1251b6295170cb08f3250711120e568504cf2162cc648b717e0e93549292b19e4a46b93722641c59840972658958e92ac4c4c31b638d0f0c31a236c5c8ab1ae38ca0a4620e32cbe94d0ba2e4888d117a828e71610cf2b4174c920a2e4a09251d28c8898db1112fc8291d216344254c318a29e648e710b4650d)
(br 94
(k 5 12 0x35c6d8a71132fc618539d229424cb31c6113256878b728642c91a0e16e64905)
(br 62
(k 7 23 0x1491aa3a4718db15f4dc9e9232322dc35c7190b23244474a820b7285250c930c11264a1a3445c8618db1c68283a93613e628ad10f20a07250931252444444d11ae2fc8989514148c6288e9c60be618319922cc830878ad1922048294132c4a88c98a44c5f85fa4618a7188c9d2468e7)
(br 134
(k 5 13 0x20a17e989071122cc36ccf07142c688c51ce29e648628cb30c41519)
(k 8 29 0x12a11e41c5f8e326a12ab6a9a26c294234db2245b87109b11a58852a7a132748d10cb22636cb68b31625c8528db0e91b61c48d16638c5c94217230c598d71423a489a1639c11a5099225644c988b31c629a2dcc327a2e47398a2625345882914d3248b9231723449284a8ac91a35cbea0a3149e8e767411a449310cca1e628b120e4dc688a6a0a324508e7095142918b927a2cc1d0628d124a2e8951721d4b69054642346589908d36c1a91124a41c598ca1322da508bf2223a4498d5192204838b308d294928d10d514a2044ca7a2e438cb10b41324a44c4d511a29431d4f1663450f0b336c42c6d88348c33d190659aa5384997e568b694d05b841a164d44d97d1b60a462a1e48c5f95a27a64897925464175410ea39c42c6d8d50ad48c355131c618a888e9234235056b432c899292764dc979352da29c588d714a5343253d18a4c4618509aa4447191710f3a51d)))))))
(br 63
(br 110
(k 1 0 0x0)
(br 177
(k 7 21 0x2dc6492b20a45c5f8cf0cf2ac6d8b1063294688748cb42c3a48f8bf23236c3e9112cc504e30cf16219e558bf0bf2f43e8d122e42c7391944c38ca093726221a87a4a196294719412323248292f16e42c6da9e0d517a2fc4da0e24a6d91712a27c528a70db2ac899231122cc73972216444918bf17a414658e32324f4d710d1aa2e44450514a3444753111f45c414e31322f42f4d70b31c66d86aa8239c35d230db4644650b0ab3a4c3)
(br 189
(k 7 20 0x2b433c91a223a45388d06895a659170bd1f432c439aa17e7184d98a36c738658bd1aa2fc928d115a53cb711732429c688e72942866d8a510b2cc5688924644c7397212544c2f50b1c63145c91920a32cd709f16e2e4294d516238c354bd08918a2349193250432cc91ce19655846a323a4c3)
(br 201
(br 21
(k 8 28 0x48c9a87197e29e8389b9a22aa928b719145c3a51d0e927a2ad410c30bf554c50a142c4f51911717ea685888d2324750d06d92630c5585d1321324692317a38c8ea0a186314598e314a64844cbf0fa3544dc8698654c2ad1d10e35c948b914a41c30cc90c338c38d2f1374ac41c6ba8236c3a492a161928b8838e31ae444a68ad1d2918408b094a3251910d1ae4ac35d0b1b632c7191d4143d0cb09b33c4ecdb0b14745f92b0bd3146486d96e2348c8a52a648c36d350cb50c4750b0cb2266b8888b723a4c48c8d722648c6d90b30c71a1e39c29444ccb0cb2e42e5052463245f91d1ce1966b89190b23244474a8214e9888c8b909f35c6d8e74944745c8a545c44c6b91d38c3146a8c914a1c43d8bd25e2c48e8408ab1c62f4990ab3a48898620a20aa688d2224dc9a93d34479)
(k 7 28 0x19636c414a08a54ec378658f6234294ab0a222436d1926e262918c917e39c4ac879551924149a91916e174a088d17a54c6d92310e5ac8b97738e53ccf1412cc20c5987495642c5893121a45d1d1c610f42c8c9051962fc718a735c32c718bf1622cc6b88894e35429c7d1a245c2ad2317242c8c8e744c4ec6a8db1ae3148587117a38c29ccb0c52242346a92a1722f49b09507b3144bc891ce324990ab3a4c3))
(br 45
(br 213
(k 7 21 0x2ac4d867a1e3145b8930cf2fc42cd710b2e48c8b992b41435c7b11123a4a43e8b923227c558b72cc4acc910b14e528e70b31d245c568d72269184c94f1ce6d89191d1ae7189495b1564bc8e8991ae45c6593110f44c828db1c622235523143172a090b1ce27a4bd190ab3a4c3)
(br 159
(k 6 20 0x898bf2821268e85b932216a78511134ec2647499e1622e4d10f61729892322e20e528e70b914a2cc918cb36c50c9193b35c35c5b9c615632c6a93111944c7390523a5b44650b0d748c4ed411132645e85b9c63a4c3)
(br 195
(k 8 25 0x4b36ca091122e1ec2e50b1964ec3a51d0cf14a5584990e22e2e46788721646473a262164146da9a28226d2311338c38c859231966b83d94315b32c9794d1b61965993111148c3a86595b2dc2fce31d26185c85e8ad23a678c5091a165b88d27629443cdb0b31365f8c91ce2267188e8e321632cd71051922945ca3228614e6592f0e2264418b723239c4688695617e718559d26181a20e44c928a71a232c8f94f15a5544d91d26e5b4888c514142c295191194343148c8a5324284d706798648c6d8e34144ac598ab19626c7197e39d75)
(br 207
(k 8 24 0x11121a2b45b97e48c8394124a53c9889197224a8591910d1c653cc9107294474918bf35c4c4529231c68b8db0b71aa41c6b8cb2224348ea0a19e2fa9b8509c627c97871a0e5049585591a20c41cc911345c3a50b0d718645c71a4619e3250d08991a4349ea3221630c918e341448c5e94d21a6d81a21a35c2b6619252d642c8b88d44c30d2311d41435c3e8b710e45c8590553c44d1929a246528db09b18638d770e356430cc90e91b638c5291d4ec35c6a8a54c42568294117e44c948b32465cb621364d49792911a33c41d1122e324718db21622e4745088d19238c9e8ad48c2fc658c94343244693d2264351916d0fa5f42354d2224348ea0aba8e7)
(k 7 18 0x15b27641c5c8c326a5dc41c56a462da28848d1327635c9497a33a44d8514f4c4354928e920e9e8748d718a4c4598a722e8e8688c329e41c92a1a1361b6619232163a54d1c62463a46d94f1ce2fc6590b27621632c6d8e71665c8418e74944749193522e3145f8b921646473a26246474e311321648c659ae0ae354658b912f2ac2f49b1353147190b23223e3447391917e38c8596e16e4bc8c96b216a08e930db7)))))
(k 7 28 0x878b31a20d26587d18a1d25b8c910f42c2564d97e23a8291924623a29c9d8c9294514db0d514a2f46295f26e62c358ab13e29c6389b2b64c454cdb2762fca191722648c4497217e2166890517a4949189b35c1f42f49b23a71882894a1e196719311562228685ca2607d262538ab172294d509942c38c5ca8225e8c8a09d2618e7))))))
(br 60
(br 110
(k 1 0 0x0)
(br 189
(br 51
(k 7 27 0x20a3a44d8892464448390d262172494db15a26426cc51622f46491d0db33c6882e54310526d4f17e1922fc2cccf44c7388e9c620e4642c51342c53c838cb0de494a08e31721f46893d35c4f4a687d17e27c3a8d51622dc718bd1d2444c3)
(k 8 32 0x5148993b17e4d46291920a1968585299e1ec4c8748cf17a4385295621a988a714f36c23d170cf474738a091d38c1265e9051c648c678d135c32c9e8b711a2ac8e8bd29a444504e930c17c598990b953c528cf1a217e32c8591919221d130859a24949e8c535c48d3114e1aa8e8678ab28629c898bf5ac295171ce17224c919b61ae474e308d27a3548e8bd29a444749861584d8c31d233c649070c5234535310889865991d21a39c444bf0d51862cc888cf1324c46d8c932c41cbd13123a7185e8ad16230c538e30892e47391944c42c82883a463148c9431c66bb6216e4648291724642c8893d24a47c6486596623c5891320e4346a87d18a21c44d1d17a10e7484d90534444c9197e20e3a4868d116229c5e85596636c8c86a97e3144d97239c45c8e9c624a5044c91d22256c4193b14e26c6295328618a718bf22648c689ae12a264b693d2c21b6a690b2322f4888e930c43))
(br 177
(br 99
(k 8 29 0x1948e93d0de29c4d5231d25cc6491917e39c2350511d654aa90d11112f434738bf27a688649235342e4588a72524f48ea5618638cbd0c31f444c988c31c639d4f0e723a534829232162fc5e8e345c2e44d88b97e42c8ca4a3124946a91129a3a43a48d1c6a082b49b10e42c5588299648c2766594a2627186494e4946d8498a799636c748bf16639cb90990ab434568bf23223c9e9ae0f6444748d5216618262824aca78db22e48c7485ea4a1965649913138c504918cb16638c9e9ae17239cd11111d22ac598d727a2f46a8e32166186788722e48c858c923239c71a262185b8db0db4944d91112344c618e316129a4c91911925e2cc619111ce36c7193d50c31438d1d2162e48c8a51a253c988db27a8386d9aa1562dc6d8d5172294599311ae4f4cb13122630ce96c4294918e917a4c49d8ab14235c284ad2864749e90d11d31448d130d52fc1f44499226a41486a3239d57)
(br 45
(k 7 24 0x1862264c8a71422fc9e856a4611a4f5410c31aa3151d19239c8c86191d4144ac6da1a15a2e4868e727a6888e8e318a8b82e4d127645c4c88794e324a091d5342cc558e918638cbd0a1216354718bf22e36c8ca4a0a52ac598b126a23433cbd18a3245352313e18a9d82950b1d25b832d132644353113b29c324bf22e0b333d1d1ce0cb1665292336c26c469c629a29c3d89923a2f4888e930c2b)
(br 27
(k 8 33 0x43c6b92921a21682919246504a6867a764f45e88d14e324324bf0cf4d462859849a165b891a6219e8b83a4cf4747385389922e2b4db09b38c32c718bd1aa36c8890b1d2618879592c24d43493d1aa2f4438d70fa5548694f19231453cbf232414918e711d2dc2cc5397223a534888e91aaa089d9b617244c6b8cb494495310569621d44689518a2fc739a224644c5291d45c474e308fa9a36c858e92da474718bd30db106f0be2245393122245c4c89f16248c688988a52dc5e8b30bd44c32cbf19221a678328cf17e48c6d8d51324f474a761561f49e8c517a6b8a7a6a0e933d1d1c623e35c5e91d1d242c7198639c2345690d46557)
(k 8 29 0x6586d94f2dc988d118a2f4588b323a14a678a0a323242e4bf0a199e2fc8890b2e2464648a722e898e711338c2945692322632c3e8e327a6b81c8b911a3548e93d17a3a4c310d24a5b44393720a464a087d1052942954d27a2f4468c90c92fc9a8c50d50a5564b71234c433d170e94747382dcb921a354db0d738c38c6a8a0a9a4749e91117a3a4c30ac43c1f4cb16e26c888db2462ac45ca514f24a8589da8232429505091a1650c3e8bd1c6314d727a4d43a51d13d29a2f48e91f1d242cc31ce1d22b49e90d465570ad0fa3545c8649963a49d8ab232294738888ad27a6b89d9b62827186b8e71b64750d10f1c64ec8991949438c92a621ae2e49e8c517e1f4739a223e2da6d91d1c642c888bd1d2618618db2263a48f8e345db1))))
(br 45
(br 213
(k 8 22 0x9e8d50c544cb68bd24a2267486d87141c235310a50b72e4ad12926c44c9185e98629464a2209b444679ae39c1f45c88d4143a49292b42c504264e92223551d05d15a4f51910b14e3243e8e726236d0d14120e36c2e52314a29c8891723a324868a0a0a3445fa9a17236c4d8e717e3166586dab245c36d4f3122da8e86da6a35c3a4658d742c54c558b3314474859231ae3149a9171ce465130bf19639c858d750c35c8e9c61aa1aa9d8db22642c5e8e32223a4c30ac14a9d861a9a564b690d15a2522c46a90514a5c873966286838529354c44c45c9071863a5231c615a2aab690d2164f47391944c41c628e31d23551d14313615a3e8c507b4749e9ae18644c4c93518a3a4468e32f5b1)
(br 237
(br 216
(k 7 23 0xbe9551d24f48c8c505d1d2a185883a1d22685b86a41c1f49e94e23a2c4538e2132b689e90518a4c4b6ac22c2a7874a2218a4c4859592564754d0992624649b92314e5686491319636d0d13512330c4451317e4646b87d1ce4f4d10991662ac748c31c65e8508d51c642c8b8db1ce46525)
(br 231
(k 8 21 0x2e44387d1363145b8c90e3504325170c924a8586491323441c6196b26a63c898a6abe45c9ea461b633c5fa1a15632c618db1c64d5051ce11a4d48293d21a8c88385ea6e20ea08d124a2fc9e91729a216344a091727a918748b69563251109b0d148c628db2b436c444bf4342ac658c31b638c9aa0a39c2348293521a4f51967c2dc5052306350c468c527a2468b88988d1322948397a24645d4d0ab1112fd551134d44446aa1a36c48d0b0db18648c6b8cb1c682831489087434c91ce0fa234528ad27a8cb0e26e474918d10e330c9290d22e53c2c4b58a51866483e89b2fc216a08bf2e43a48ea6217e33c559ae2562ac718db4142b482a3239d3f0a507d2ccbe8ab29a4ec4f4bf16218a5c85c93b18648cb70b9136444ad1354645f50b0ad07d2e4a6ab22221f4d708720e35c628c31c65e8599131b6868748d718a29c7190b4750f)
(k 7 21 0x26c32cab16628a6788f0b927c5393b0b92fc4ec33d0b196414629ae19e98874a3a14a3a45c90518a42c3d88e90eb588ea2e39c48c24c872766d86b91d38c2646a8cb21638c5e9111d26185b92316632426ccf123294688bf2761722fc9310529c444d72621d28e8558cf14e2fd6b058a268b8e714d36c35c8e9c61aa132b691d17a534888e930d3f)))
(k 8 23 0x2da50ca093517a234889170b91365f8aa9ae1428590d0b711a2f48e90d41444c43505464648e711922e38c598ad1b639cc50bd29a1323a51d21a29c978a526253c4188ea0a494aa8bf23228248c898c523253c5f9312e444cc90a51922fd171171b642c8e91317a44474986246444978c3196464a193d35c73b6e12b41426cbf10748c2f452a6a16b48cb70c310541d0b149324415170c93144dd2511d2464144dcc31d22ad4105d0a52b49e90d464738828b91864949a93710744c8693d1061c645d431132fc2fc9aaaa1c68e8839ae1964350b18a20a18a8392319e38c9aa820e22345690d4642cc314c314a648e761dcf)))
(br 201
(br 33
(k 7 23 0x678d111d42c21ce9262294738bf03154d0d24948684b0be23c3ea1e4dc599052aa2fc6491932c1965b8db2462cc688e921a4dc5f8c51ce4649897238c32c48c9b1c645c5f87d0873248c8e744c232958ad1961f45392322638c628a0a3a1666893d35c35c659051b6354898bd0cb38c8c90b2223a4c3)
(br 21
(k 7 25 0x748829b639c5f9231323166584d8db2463a53b0e734441d0b06297a2c4678b91a26b820ccb1ce35c3254353c1ec9291723248c688991ae33c73a2611a44c8e9c61961c45c8d51c62f4a69111d26184eccb15a19e4d8a19662c45e8c526a2765b88d12b474156678cb1ae898c90d746435cbf0bf1a29185291d45c32ca191326a4bc58a9e4c473867856972354db1131ae474e308d14a2648e87b2322625b9111d22f4254e330c4f)
(k 8 26 0x16e4142e4a515a354688991922c45e8bf1134d444cc50b342c8e84eca533c7388e9c611e2545390d14a4c48e93d0fa2e4689ae162264468d51c62f4a69111d2618a68ab1962e49e8928fa1347498918a46420cad0db26c4ed0513b1b6276559315b43a51117a262838658db43432c6191917a2950b0618fa2f46288f27a6b86b9c617e2f46192315a35c5c8c918a42c8c8e744c26c5b8619d24447191729a4346aa3a278ac88693620c599192622326d86f26e2fc738c913b48c294418e924645cab17a1323a48ba3a38c2ac4d91709b33c859232322e473a2609342c42cb32464dc5f883226474a18c523238c9e9ae172344718d714e2ac4a8bd23a444748d530cc7)))
(br 213
(k 8 28 0x4d8e92622d68e8c521645c2aca50d536c4652513b2fc42c2dd0f24644c988db2322245f8c52e444c598e926233c5287b1324ec8e8d222242c929231a26b84d8b738c344235132624646b91d1c62f47498639c32c8591920a41c888d5156474474e90e91865e8e350435444cc31a21ec6485d1622ac748990c353442cc52324d44d83e9b618a36c8d1ce1d2678528c320e29c5f92b27a4ec7489b2dc4f4d713b17236c918d718a4645295a0ab44c749051865e830ce916e4446aa3a11a3149a8b723a7186b8cf1963448e8e74344f1131ae39c618d5196224648648fa1664a850a322522ac5b8d529430cdb0d519e36cad0db1863a48682f9aa1c4568e72e430c8397a23a2f4e30c91c636caa9191122545f8a115a39cc50932263245b8a513e30c2b5290d74344088f42c67)
(br 171
(k 6 16 0xa784396620a5c89b09b2fc26ccf0a19252264350b232314d709b4c44649196e216528e706796626c6b90519244c839961364dc918e736c35ce30db1963545591922642c888e917a38cc3)
(br 135
(k 7 21 0x246344628c314e5348b898a9e16ea39251235045ad370cb4f43152b1c627a48c9591318a434738e350c38c6d9134d43442cd2542c32c5b9832a62cc9a8c522639c8e92311f2266189296d42c3553d1171866d8e30b93a42ac3d8b310e38c4c8c314a5eb6217229456a3216e26c739891ae4649a8c50d714a4950b10b47432d6b1b638c4744f4cb29a444c313b24636c718e945c67)
(k 8 23 0x4dc9a97e38cb594115636c2ad0b0cf45c1a267885a8227caf96b11345d230ab19630c8f8db2da38c9aa0a15a4349e8e92268c8598cf16e504828ad15632c628bd09b2fc5291914120a464918bf1b64c4b91133244ec6d90b23a44c5e9111563a4c310b2224345e8ab24a2fca191927a6bb6e2465ac8288298647c478472aa2cc2dcbf1062ac344b58bf29c48d170c332445c5f98a1074147194353c2ad250c924a48c748c31c6a08748ad21a4f5190d716642c898db232222528a795614a4385e93222691891a3a10b2cc559191d2a08529922224747494d17a4f4c311919e4c4719132468bb3e338e7)))))))))
(br 201
(br 33
(k 8 23 0x1055b4918d712350c5b86babe1c66488990545c9289da9e2fc2ac5fa6211a4947490b5044dcc50ad192435190bf20a5c8a0850a2645c8c8c314a444868529922fc48c5087b18a27c568bf1f42fcb91072464649a8b723e33c718bd415c31ba39c4ac4ec6b996156918a0a1617e2cc7d0cb5ac42d250cb2e4988a192b29c4ed4f0cb136898888d530c50c9d9231868b8e343c2349191909b1968989da6a24a4987396617a4152b11331432d4309924a4748b8c32264646ea161967187a26239cdb)
(k 8 24 0x558c31b632c9d9732aa42c568a50a550444c711232e45f8558cb35c2acc514117e4d85283e99224c4a89b19e36c86a3218624c4795326a264468bd23a36c71a0a1ae4ac5f9072aa4dc495132d629c689172622e46187188d1922dc5fa46192868989411928c88397d21a2f46d8e319e4750570c6e8e70a72562cc619230cb50c29ea1923256b9895ad618648c6e8e718c30d3518a1d226c738cb1aa30d130e91ae314a196b54c3448ca1638c6da1e1564144150b2463a48391309b2fc2fd430d14d42dcc50ad20a8c85f907324136838d71112ac8b90d23e2fc32c85a0a18664919105256a784689da6a42c5c91918a26d130f46e8e709b16e4d48c883a4650c6e8b30e913639c658d518689891aa614348c7b18a1969586891942d0f15b0c35ace30e736c2b))
(br 225
(k 8 27 0xc91c64ac9b8db19630c5c9132622fc42c899352865349e8c917e918568c921a2051905299641c888d523a828898d722226c6d891a1630c8c86199212636c8594a17e5c89d8b717a41c888d523a82b3e374738858ab1d24345f9070d2374528b90de1f44193114e1368986549b1ce68855a9e5ac16e5988920e6586590b1562dc4389b1ec4446a9862164ec918c345c718619b6878649230e330c928d114a1569896d2e620c4791f2aa44c44d4f1134645f823d0b1c632c8c8c335c2fcb90cb222354838cf1c6475051ba39d57)
(k 8 27 0x21d1315638c6190d0b73246b9070c920e434928cb156858618a550444c710ab31435cbf0ab26c42c4092f1b64948689b464284b910b1b635c6194f2764745f8cf1c68289b90d1b64946891729e4ac858af94f14aa09732aa30c4791f11f44c5f8b91ae1a245c6d9072169184bca51928c88c92b21a41c8f8cf1b638d056946e8e70a19d24346e9071964644d873a563143a4738c91aa30d130d124a858e313136d0f089a464dc6a9410c33a45f8cb1364149584d8cb2dc64838a0e31435c3e9c60de6d8e71ba15a4149a8c3136204868c946432c5989f1862ac879251925049d8dd42c3d))))))))
(br 159
(br 177
(br 63
(k 8 34 0x13112921a27c588bd18a2e4748cf2862946b92516687888a6e12253c4189314a2e46190d1664bcab086a3e2228e99221e5f843d1d5044752b08897150d1912b3747388f91916e8288f861a8639caf88f24a53c558dd2d68b85f51905ea4a8891723a354748dd48c47c9898b2fe4649e93729e2acb5aa618e26caf89f1625545693d2c224a988bd16a23c9b94f286294868b317235c5f91920a8388c8bea224c4b68ab17a2b49295320a47430d3b11e3546ea6a11a26c889231622be5994326a3145e8b911135c48cc70cb29c6891717e3748ca262764a48695516253c5e92f1192e48288c98e1728b88c94a172568d12264d4918dd1ce8589b91712f554829411ba71853d2526239cdb)
(br 99
(br 96
(br 45
(k 6 24 0x2f4918b929a474628a6a5653c568bf1ba264838ab1d2166868618b329c658db1c614e898529312b23a459913196524d113b1d242c558bf1c636d170ab19626c5b8e31b62e525)
(k 8 23 0x8c8c31a22326b847ad61bc5291717215642d050ab4ec4653112b29c45c82a9e2225348e8e922e38c5ea8219638c6192311924689891a7623c378b90db414464829ae20a36c8b91f2464747194a0985291913744c5e94d1862269194f11935c48d3b21a1ae828868a12e44743e90d15a354559061b8bf10d324738859ba156434828c311f1d2918918fa2fc4449a9ae2826289ba2650c48c6b9134644645c9051b6a786d91917e3153106196638cc91133747389193713726c8c88ca261c644c4709b5cc464d70de2fc35d0511920a48c6d8e329426c6ba9e20a48c859430ca284a48c517e5c86a8db17e5053110717e648dd1ce0987195f13644c44d2311917c378a51234ec284d717e17e35d0509b53c36c748bf15a434929721aa36c5f9414c442c898a53246e8e70dc3d12f11f4ecac95b11e2fc9e93709b4ac599131aa41c918e90bd2168889892b494658e311736d0f))
(br 60
(k 8 23 0x16e48c6293521a26a8989ab162ccb69190cb50c48c930e722632d2b13136c3249b9c614a4745c8c31ba39c8ba162be4ec5292308d30c9a91916629c4d88b8c350c48c930e722649465a561ce6d8659c62862ac6a8cb18645d0b04c26c598cb25648c2dd1912f50c9a88c8e72a63449192f22e30d0b0bd1aa928739b624a474e309b19642c5c8bd1624c48b8a723238d1310c47426d0b17239c2e50514e1665291726a23a9188c8cb2b62ac4da262466b88292538c4c4db11913235474986375b1095a3a1d2918bd1ae1f45c883a32584b9888aaa24a464ad1112fa474839432324188fa9a5b44dd3d21a20e3446b8e31b6355050d52fc434c91ba39d57)
(br 135
(k 7 23 0x32c4650b22e264a98c31d235c47c6ba462f46e8988cb22e30c889252a6264748bd11135c4ac92a46374070cb41c32c748dd47416e6590b3144d45651d232898988918e92fa45d1d1724a4688d71864649590b17e4347385f907226648dd0c321682b621262dc9191326a46448cc306b3144748899611d4650b5d4718db)
(k 8 22 0x2ac4c87d0e948c839171172845f8d106da0e354479111328283a52322e2845f8d11071aa36c88899414071051ae20c5c8a111a2328993110547432d5f17e20a38c5f8ab45c430c311a53c8c91720a27a5093b1724c45f8829a2ba8828829a22ac8b9191495e44147d0d1232aa8869422fc2e46191353c4653155c36c8c94e22e48c5b9194944745e8c511a38c2ea82186414688a724a45ca791326220a48d4109b2fc30c528db4642fc9ba8617e628889051c641c41cb71374346d883a1618638c8592326a535412863142dc6192526244c6da32d886191916644c95889a164343786b8e92ac4dccb1052fc718db55c1f0c312b216838e3324738dd))))
(br 45
(br 96
(k 7 30 0x16a2f432cab1ba19e5689a9a219e5889513210e2892312b5645988e93e2824948c97216e8b8d51311ba4985b94e2fc4ac6592f13e42d430b71ba3a48f8bf4ec4745c8bf1962f8858dd41442c649172b61eca090523a25e9d9532462f47489930c42c828d112641c5e8ad19e528e70689492da4c4b08b92b66190d27641c4792b1966b85b91738c45cdb)
(br 90
(k 7 19 0x11128645c978c92565046e8e72462269a88e8e92569d861a32186828a18c31ba718db0a520e30c474b71d248c6e8e742c11e748629c64348b8dd20a4649585c89b2fc3a45f93e48c30c6e8ad35c3748699e186252658dd20e858e71b62564ec748dd1c61c66490517e39c918db2ddb1)
(br 60
(k 8 18 0x3245f8cf1ce36c918e30e330c30ce91aa18a41c748e319644c6e91126438c888e92322fc62a2e0bf354888bd1ba9a8918db2764747488ea2e186828dd1c605d294588991ba318528dd1c645c9a97a5b8889050e2464838e93442dc354cb1ae4d45f92b1c64648b8db4943a4658db13239c5f88fa7635c4ac658e91aa4154111144c7185c9131262c43890d1ae4d45f92b1c64646da4a27635c5c8dd17e39c829a214a3745f8cf1ce36d170b70d14446590b17a38c6a8e930c2b)
(k 8 22 0xa10a245caa8d117a42c444c90ad1bc3a52320a1ae414508c94d4414bf0cb1862e46d9231d238c6496e1421f4858b9504284888c91b61a46b8bf3145548582ea564d49e92320e44cb092515a36d191ce1a235c678e920a39c4346a8e930c5e8db08716e29cab14d38c8d1ba24a444749051b620a618b296d4c429c478bf45c5f51316115a8c8a08a51864c4b28ba1d2186828db13244c62a7a21644c6d8c32f42dce3088986354858d71ce86841c899962c4498b322e3a4918e320a39d1d1ba06848d110ab4dc564a117e38c868db2162463a4688bf1964ac898e32861d28590d43c4448e8e332441c508d11b62648e9114147388b88ea1648c898e71b649456a3237575))))
(br 27
(br 96
(k 8 26 0x618ad18a5cc509430b948c598ab1d22326d8a0a621b66586597e186464d70cf17e898899c61864449190518a284928e320e36d370a714a2cc5b8bf20a38cc91ba39c5849b8629562cc42ccb21a1964788997e3542dc494ab1962ccb911329c32cd71ce1a250c6590b2b24dc6a8bd30c50d171c622e4ecdb43c1668e8e924a444475072da14a5684d91e4143e8db0ad1231b6528e718a1d4b90c320a2b4650bf3545e865a1a23245c928d144c30c5e8cb35c474e31ba3c84a8ab1864344d93514257c9189f20e1565b8ad1a22e46e8319d2226539051132fc32c3e8bf2622e4b31ce2464146788f2266b8899c636cb5)
(br 90
(k 7 24 0x19e25e6194325641c5b8619d21568286ea3a39c3548997e1ba314e3071a3a434435112522228c8bf32c2e48990519e30c918dd1d239d0b061a222da868e920e44c628c9065a268e8bf22e0e932d4112923a9588e9ba2263a52312b14330d191ce28631689a6a1868288e8b90c52dc618a51ba3a473a1620a4dca68dd38db11232761727490521633c8e9251aa41c898dd21a18644cbf143216504838d7226494749961ba2f4e31ceab8db)
(br 60
(k 8 27 0x10f18641c8b92921a35c5f90509b38c24cdd1ce24a3a5231b620e3a46d93721a32489a22262434719291423246e8db1cea1888867a2636c9d9411c6375350c31b639c89a322462c432ca519e27c618dd1ce858475371865049d8a10b754c475232c22e436cd5061a223a55516d4f4445291922da868888c950c5f8e70db4146e86586598636c73a322223546d93b17a3744792f0cf44d35092a3a374e30a516e4ec8e8e918637473a16d886a8cb2161a29194120e44c354bf111324528659ae3742dd190ab19e8b885a0a29a474888d51963a4c31ce0b9534db0dd38d57)
(k 8 21 0x3249b95f1c644c9a90b1b61d22fc858d748c4dd430bf31421a8591327a1f4568db4642fc6a88f13241c718db4144d49192b0ad35c9d8e924a4c4598af90b232838868d7172a186190b1568b8658bf24a465131c62626daae2264d4a493d085a1a94886a3a25e658e912323a35c899254644dc8ca6223a252959235044ac30d1917e232a188c90b48c42c55a2e2164651310d17e46482a6e0cb4ec9792322e53c898bf252414c96c430c30d1915635c8e92514233c74886996282598658bf41c32c5f90521a648858bf22e35d1355c414e31112626d83e39c29cdd0cb23a4ac739231434d4af8e91ba1a282874aa6464292928d123232d130c31ce3a50b0c31ae4ac5985fa462629a861a864642fc6ba262822dc958c523250ccb11d1d239c828dd42d7509792b42ca993b20e2cc748839aa2f49289d90b256918dd1054342fc6ba26ab8e311736d0f))))
(br 90
(k 8 22 0x6186196e45ca995f1d22566290716646432c5291919226c7391750c48d3506289b28645cb0b3a4645c8d744c2fd0509b1724d4678c31d239d0b0bf14a30c6e9c626247c47c9491d1062ac8b8cf4ec9e865a261964752b0e349444cb32462264ed3513d2268c8598cb1c6a183e8b92864bc9a9052be374678c31ce85b262322466b8e916650c8392b1ce2fc35c4da2620a354839c611a2946189b17e38c8c94317235ccb0b725e33c619231ba3a473a16ba81f4cb14a2e46e8b31d21966b86aa6241432c7493b30c30cbf0bf2164446ba26226374e31ceab8db)
(br 60
(k 8 19 0x29c42d4f17e4646e8e920a39c464db1c616e918838cb2224c46a8e91c6a084d8b923236c6ba4a11e35c5c9051ba3145f8e73442ac718dd1d2434678e71b68b8888cb26e354718bd1d2618748db29e39c5f8659721ce32c7490550432cd71c623289848cb91364646d8d749424c538bf19e39c6da2e1724344693d0fa374739053442fc8c8d71c642c749861588793b10f49494865a22434828718cb4ac45c9ba8624a6d8bf1ba39c5ad230db1c62f46e9134d432c6d8c32268c86891317230c6e8e742d930cf1964346e8bf14e39c6d88fa461966b9131c61c636c8c91d4942ac748e31b639d1711321632cd106aa4647432d0b1d238c5e93d30d57)
(k 7 27 0xa71862b45b9431362e4749311a253c474a124a45c5594108d38c6d8a0a161b630c5f8ab48c48c559ae11d32c9194315a4c4898d71b68c85e8bf1863446b911132475050a737430c8c8ab2462326894f1232dc2854117e2162ac74a2e1423245fa0e36c44c4d9c61d250c6290b2325c85b8d71864444c91d41429cdd07c738958e921a4448293b2322dc8588e86494e53c9294322635c6899639c2648291921a42cc30bf14e8b8e311736d0f)))))))
(br 189
(br 99
(br 96
(k 8 22 0xa10b346464861a0a374738bf18a14a5588293621626c8e8c51d22fc528a097217a6b8dd1ce13642d050f40c87390b2464ac898d520e3a4829252d610e558a690724a4d885a228784691d142354948ab1d2156868bf10717e648dd1ce18642d0511d10d30c9d923226494434ab1aa41c748619234450f0ac29c898a1166434558e90c34145f88699239c6e8fe17a4749494d38c294414b936c42c6d8d717e6585589b1132cc7490d1a241c5c8d722229413259a160d74648e88e9664a45c8c90ea2dc738ab1d261861835a168288599618a7185c9b60f8868b312b474918e920e41488883a16494658619c622e6d8bf9111d22f4539071ba48c445431962b45ca260c348c8c8dd17e284b090511e38c838cb35c5b)
(br 72
(k 8 23 0x26e216558bea9e30c3a488a4617e48c8d10d22230d550e92646886d9071aa265051111912fcaa8e32329285b9071c66485e8c9172234a68e350414e899071422fc6d89595642c38d1729e25e53c61925464434d10b722e29c4c8d125642d050c50fa2f46b8e323aa085552528247c2cc7d1132b45c889a7a4a444c41d0553c44d370929423a462a3a136314a1a1a1ae44d1913b1ae38c8394a20e2fc7199226e4649e9554c5b10d515645caf8992163245394f0cf4dc35d4120a2263a48c98626e464cb09929a718919b6ab83e24a48c48d1d21a3448b86b0b72ac4c54119e56ca99290a13a48c92b20a38c6d90b43c738dd)
(k 8 23 0x4648713650caa9231724146d8a78b3156528509c614a468c90b31d238cc309b2fc4644452320a6b8494a1222344354bf14e45c8ca2637473885891a2630c8c8ad0b714252844d114ec30d0d0c31c61ae5590b4144ecbf0c31962cc5f8db1f42ac9b8a12329885f9071c66482c48320a5c855868a4644c838c91c63a42ad250c94344ec8e8c30c332465117232324529422fc38c619ae15619e8c88ca829889494117e5c8718db25642d0507c47c658c31c6246898db2564a4858bf0bf4342fcc90bf41c294618db46426c6d90b1c68287a1566e8e70cb246286748dd1435b43595b21a3142ad2b1234d44dd0523223a48c9a89b1868988c93742c718db43c670a51ae3a4618a126e5649490717e324739190e74ac6e867a1a4d426c6195b25641c748cb22e4646ea26186828658d11412e4618d520e3748691742c2848291d1927188889922e48c3547d36c79)))
(br 63
(k 8 32 0x6aa464c49e9492b25045592f25645c94856a325343444d8e913e9d85e9131322d4a98d523e4dc8b919474838c90b31d25b84394142c50cdd067a264948b91d2168685994a16e5c89284d97a2046888d14a53c479071254ac9d89913e6b88994e13123a5a8bf1222ac9b855932286538d108ea4aa084389127a514a19114a421c89a322163456110b222a789290b2e4122474b747c19e8e8ad26c2b4d732c2fd050598a743c8c93708ea328984f8cb42c29cc51193444c46597e11a21e8693527a4c45f9562224a497a2e1965c89b93222282844d191724f4a692925e9185c92908d2ac5e9552464445a89f14a5049a9aa2dc45ce930c7388c8b6a62414918e736c4ac9190526a53461891a2e4a45b53112550441cd7117374e3)
(br 51
(br 96
(k 7 21 0x19635c6189da622ac474e91aa2e41368791128635485a1a156354a10cb2fc186869921962fd07111262aa85b9ba16644c95a4a19630c30cd70ae4a4869610a52ac5692b0fa2525c91f1362fd191ce23a41ce312b0c348c85a0a1c62e4db)
(br 90
(k 7 19 0x1365b8cf2322ac748dd25619e8693511123226e8691713227c6a8e916e61835cc32fc32d0708898619e8e91914e23c4c8c920e3a4928b91aa898e71194141c4678991aa2945689f16e41c749231a2374828e742c354838b71ba718db)
(k 8 25 0x17e929191232ac5c8a11a247c6488e92545c6a85f96e4ac748e312336c18a30d191d28584d8bf232838718db1a242d050c317241c5693b25e2ac8292b1aa35c85a1a1c66e86d8d7186474858cb26e38c748d119223e6284951728444c9b89f292324958e31565f82345f992314688b915a36c92a321362fc8ca0e19657c8c92b43430c718db0e234485a0a15a6e83e39c1ae6592319e39c30d1d2b654c53c929d22763a495a524d48289aa3223249468a261964ac6e8e942c718db43c3a4888e726a5ac2e4ab21632c6e9051c629e83888a320fa868658e329c2fc538e317232c8ca262d66d88e85f8cb4446a8e31b62848c8e74944942dd1112a29c4f94d17239c829a21962946e8bd1b638c73a2e222464658e316e354a68e930c79)))
(br 33
(br 90
(k 8 26 0x226344568dd18a41c6a8b71d229c4d8678d52fc2944ad1d04e11ca7853a2657c45c7707717c628692761bc5f8b71366587490b2e4828e713b0f642c9194d10e27c6a8b71d26188e853a2641c8294938c1362e4cb1ae30c9a8958dd1d29189597e27632c628c30b329c508990bd26c4aa2639c47430ccb16e2e46e8e91ce85885a0a29a26ca18a51ba71b620cb2ac918e924a4d45991911d1862cc8c93b19e35c53a261ce374919264142cc434c32264ec5089313e2dc73a1616e48c95a8620a3541f52520e71b26186076264d72864f45e94d17219e568d520e47c928b72523a46e8a1a1a29c1f45c8c32fc474558d7071324618d516e49474996226374e31ceab8db)
(br 60
(k 7 16 0x43c858cb21a48c74852a221ce3a51d1ae29e7185b8cb17a354748e350429c748e332a4c48ca2624638c5b89b12336c8693523239d2510d11135c5c8dd1ce414d110b12932c528e323a3742accf0a51ec48cdb1ce8b8898bd0fa5b49e8e313d32c5b8d529a3a4c3)
(br 135
(k 6 20 0xc322641c599432163a46e861a1a39c1065b89317e56c478a72322cc9590b14a50c4d8c313b44c6b99622e6d8e3)
(br 115
(k 1 0 0x0)
(br 110
(k 1 1 0xd7)
(br 45
(k 7 14 0x1861b65388f9922649794114145c504b5a4608d27a30ccb18a2b483a323442b642cb72222fc9589941450c9b89326a48c89919494226889172163a43250d1b650c38c6b8b926a26c858d11929185349796e4445f92b1328288992f2464146d94317241c92a320b73245f98a068a19412324146188b9c636c38c6d8cf0ab2dd3b11d2b238d2310b2fa48c4691944c4348c92320a2dc838e3325b1)
(k 8 22 0x528cb1863a46b87d0d72b438cbd16623aa08c5061a1636c82a3220a1b6508829562cc5e97222e30c7197e1b6464aa887276505311312464dcbc93d26a4748c8d144c4dc5587114a2046a88f1324145b9071c66489294129e3a48390d26e3144acbf15a2348889d94a2829885ca3210b504829231d28e88f8c516e41c719432462fcc90c323a3a4b0925172434718d144c38c8289918a30c659ae17e2f4648b094e216619411aa26445d1f16e226918d11231964ad251d20cb33cd71c617e3250711936c34438c498c32dc888d71328281a2264dc8891f24a2ac918d111335c958e91c617e465071131aa42d0d1b61c641c888d71324750555c1f)))))))
(br 96
(k 7 32 0x9950c8e92b2162842accf23e24c9193b1aa2f45884d95a1567489f26a2dc42cc520e3743a4869130d223c30ccb2cc1aa8997e1d232c5b9412e4474888ad2462326890723e52865a4a39c48c8996124a2e4ad88f20e434958539964ec629ae11d45ce30d72162fc6ea0a17a45cdb)
(br 90
(k 8 24 0x2464744dd312924a4928e922e1d2a08dd20a1aa7189ba0e12630c7489f14a3750b1b639c2f46a8ad20e4ac6597e1964c4568d127a2fc748c31ce23a6e8db2dc226618e924a38c6e8b90c335c27cbf1b639cc516b1132468896125e50c2945f14241c828db4645f45e96d2924f4a696125e4ac749072522e44746a91749448c839c6286868dd1ce1c6828db12323a294568b913e41c6e8e742c32c4d8dd1d236c618e70c3414b70b08ea4942f8a127a414838db465b1)
(br 72
(k 8 26 0x994942fd0d2924c46796d2be474748e30c941c6e8e70d54146d867888986414558e71b62b492a320ad32c478e713e8585f847a2642c688dd1b69a827c5c9862f4508d71b63747398a0a138c858e91b61d238d2313130c7396e0b915a294cb16238c6d861966354688bf119136284528d550c294588990e21f4508c62865e8659432263548389927657cc909914344c6a90b1b69a86588897e4646b8a11b6628928db126414918c31d217a534e30c5324b71ce19e4dc26c811561ec2ad2914e2946a8a19c62c47491a3740d094a3a35c4753d2626e42b5552b2594555110878512b4328522265f8498b90ca4f4408d51f4475410c3172a683e91d1b61bcaaada0e91d4474d515a508949113247386d8659564a46a8559d2256a691a1b630c6ba0a1722ac9497a24a414e30cb0f624c5593b15a494829071ae35473a1a375b1)
(k 8 24 0x6591326a50c8892327629c8b919192414858a50a511e7188997e39c354db0b30bd3a46d8bf1ce5c853ccf20a38cd711919638c5b8d51d2534c30e3374166948e717e35c6591914e2226d93521a2a6978598e94743a52311144c53ce30cb16e48c9b8bf1ae38c6d93523239d250b7162254628b91ce414858cb34444c528dd1ce36d170d113232c718b916e354a68e930dcf0e91b641c869191ce2e45f8a7196196988d706aa3a4449891920aa085391944c7185c91327648c6b8e31b646473a4a1374c46b8b91ba39c829a229e38c6e8e717e44d171190e232c718b916e354a68e930c2b))))))))
(br 201
(br 33
(br 90
(k 7 22 0xc3196354af8b726e41c9e9292463a4928b312b4644ac5ba0a4d42646789d98635c8c8a71922f4408d51728986788b9962dc438e726a54c6192622645c9592350c29a8b9051ba7186588f226264568d525e4ec8388c96e374749051ce858db)
(br 72
(k 7 19 0x464d71c6474a18e910d232658c508c9ae5089597e0c348c689172be26a8ca2622648c959052224ec838991c6504c90b724a3148c8d71d25c85f90d2565549e9194c43a4dd1ce1d21868695b27a24c24c41d112dc8292b16646432d252461869a865a86292464618991a229d13061a323a45e9051ba858e343c464878e7156264db)
(k 8 26 0xcf464918d10b9434618619ae1429d907107324354bf1ba39c30c85a0a232374418ad1aa2e49891f286344354cb2461f4a78e910b43432c55a2e29c32c4da26232234648e90de39cc30f40f49a8c5232928658859361ce5988590e35c5f9232d62323a4ab09b1ce9286597215632c4f87b246378a70cb136898888d530c53c558a71868ba1e2d67188c9b61963a4918659c623ab68b32564346d89da4a222235130e92b24c4494e321a36c7398a1b61b69d91325e9a8658b72464ac718db1cea18a791d20a30c839251ce36d190e90ad464a696d14a2e49495920a374868e742c79)))
(br 21
(br 0
(k 8 26 0x6e84d8dd3a415663a224a48c90d0fa41c31cd110b24c5286e9722222f4d714e13657c628b729e4d4a193117a42c494b90b71f4528879ae29e6496625648d0509aa264348c92b20a5f8e711725e41c5f8d538c4f46392526239c719b61b624a899792a64348391f2524ac859432aa45c5b91914e0f25284995a14a29c5695f15649443a762fc4a48b90b18e36cb914d344294c91ae6585b89a943246889372262acb690b0bca1a4746499621a2dd190b913e2f48e8c71322949a90b354254e30b33a4c3)
(br 60
(k 8 26 0x204c317a294558cf1ae4945b9071724ac7488f19239c828559b62262e4d50bd20a7186189b9c64a4a993b1d23551d0e33744948b8a71624144f8e74344745c8c31d237473a162262cc6588898633c2cce920a39c26cdb1431565ac5093d20a4942ad351b6504630db1669588e8db246324828bf1aa3446e96e2864d44758f16e718748e30dd284a18bf0fa41c254b317229c868db15a39cc511128619e958b71ce36d1911123241c658a52524346e9051ce858ce16632c4d5111ae18632d190c350c9586aa0e23a44d0b0d729430ce30e318a8b8719ba1024646492b1c65389e972172688438cb1ae31e7191949430c7190b4142c426ccf20a3248e8d713e868989b639c7f)
(br 135
(k 8 26 0x8f13630c30c899561d23d89192622659865a861d239c3d90556c3a5530cb46432d2b1191ba85885ad629e0cb47461a2648c9892b27654c2ac899661969487d0c33542ac9496e136478a517237432c89a1a22632c2c4c335c21a6190b414738fe38c53c9289936c32c53ce91a241c91905256374898464c319e2cc688c54342fc26ccf4947384d8a51ba2845f88f2b64ac658b335c7189889b36c4ec44d1d28646485889a5645c9183e9d221a42d051131aa4445ca4a39c354db1c63f89d8ab22642c738d520e494918e90c321682885a2232c718db31cc1)
(k 8 21 0x25642c749070ab32c48cbf1b638c21c8c8b944c2ac468a10e927c538991aa38c478bf4dc33c6189914e2e4628bd20a6b86191d24638cc9085a322ac6d91d29448c8b91916e314838cb1233a432d0d1172e44352b0c341432ce31b610e30c82a1622e414838a10fa42c86865a322fc494aa90d2da4f48ca2615a38c598b135c2ac618db1c65283e8c314a64982638609130c14645f8e325636d310e90c720a559ba282414558c324638c2850d0c321a4686da3227a48c2b519172435130e32322346d94a18a44c8ca6219e38c599073243a4dd0c315632c2f49b20e2cc958e32fc4dc8992317238c438db2329285090524638c6e9ae3f8e7))))
(br 99
(br 135
(k 6 16 0x11924630c4d94315921a465131111aa6588c8dd42c48c958e90c343443474a5218682861a6a4644748c8c344c4649b8c342c6713b21644c8e8e71aa41c929231d218642d0510b4446598238c2f4db)
(k 8 25 0x22642c8294f18a2fc2fcafa2e23a30cc91134d4414d11132469286491d18636d190b30ad48c508832aa56c4988c94a38c658db0ab26c2566ba0a2325f85fa7620e2fc719923388982acc3474918db1362946493b11d41448c8c97e142464829ae3f88b92320a32485848a32295410db24a434598c31d22b4b908997e1868c8e32824ac6da6223a1a29a95f16e5cc52832d3b504389430873144ad3112335c5f85f8db26c2cc6288d15a48c5f8d719636d190bf14a5c89d90b1b682861861a1632c748e323236c5589e925232898c90b10c32ac918e91aa1f48b8c920a8e8a09191424ac6da623f87a0ab4445b51317e45c255410b317e838a510742c15a8890b19e4946da32252464b910b2328689d861a1638c6a8db4144f4869923c86093120a6e8e7))
(br 63
(k 8 38 0x95925222434c589f1a25549e92f2b64c49b91f20e216598b710b3245046492245c5b54f10d37447485aa64d421d1914e262a18a197e1252ac9e91d14f4345e5371114644650b1373444f49914e17e8b8dd44c434928bf2e42e474a4629e52895859a2629c5f89f2a648cd70ab1ba828a196d11d42c898a198a3448c89baaa5049e8858d12769a8328ab54c4653111945c32cb911141442d230b690b434d50cb2625b92f0cb2642269b9d26188b93523a26e839051ba7189e871a626d8e7)
(br 30
(k 1 0 0x0)
(br 51
(k 8 24 0x1d24dc9893b1ce2fc5c883a0a1d2465290cb2466b892a2622e6d8648db23c2fc6d9aa1366e8678c31ae44d0d1c61ba53426d1d24a1ba7193d09b50494871a0a36c738a191d48c30cb593b1b62f5350619d24148e8c91ba38cb71532264dc718a117e374868db1ce6289189aa264ac869051ce36d190e90d1464919532764a4868dd20a39d0b1e4354648b728616e8589f11d2cc9a86b9131563744f99e54c2cca50b723250c2dd0b24c4ad310b32fc2ac74a461aa5c905091a321628690b2262fc4f8991aa4bc5b8e930c23a899071ba718e71b65a88890b1863446492f18a1c44c8bd0c335c45cb70994142b4b910523c44c929aa3a435c5fa0e16e718749ba2324945688f2524744f8d520a4ac858d71ba8688c9b639c91)
(k 8 29 0x276859112ca5349a93110b3a44651304d99635d250cb192718888599d241c478b725224c718d54743a4dd10b19244c9891d24a2c44fa1a11333c4789f2624ec918899ae1d25b95311320c35cb91aa45ca189309b2864ec5c8d51d22dcc314e09b30c598b72fc4446289b16e30c5291910b2564dc8fa3a2263553113b35c2dcad32c4c4619051ba7196a25619e8993129a4bca18a1aa647c5b8a09d248c5f8d120e2261d28ea6e58447861a0a354414b914337423a6191311a4ac4751918a42d0d0c32862ccd704d99653c988711722cc6a8c549444c4d8d71867198239c26c2e5311ce38cdb14d13555442d051294ecaf92314a4743148c8b91c63a4c31a22324dc919291c6928569194c44ac41d0b24638d410cb1563544792916e38cc90bf23242c9b9051ae8686b9ba39c91)))))))
(br 45
(br 213
(br 96
(k 7 21 0x1868885593d44c8e8dd10f3a44753b0e95b42224da4a31444c39cb34ac4ad0716b2764ac628cf4341926189914a354478e71562fc7b0cf0c921e6196d20e3145c99617e20c5993720e26c324cb57c2dc30d6b16b2cca090716b2864d8dd25639c930c34142ac30ce921a444838b722e4bc3a53b08f32489868a464d46e9051ce858839c622e38cdb)
(br 90
(k 7 24 0x28265865a3249426cb71a22945c8e908fa22598899432925649591d35c2dc8b97e21a4f49a959276475290cb08342d5f0cf21626d371412163a48c93141c434dd10b4142dc8e9171ba414e31ce1ba35c748e716e38d230ab17235c5995f136504838a71622f44ecbf22e2946487496e23a6e8598b71d2919051ce2324ec8985ca462c49896125e3a4c314122e4146e9c6d88db)
(br 72
(k 8 31 0x24aa293122226c628d126e23c9a89f29a1142dc8d1024a44a8990b32941924146d9314f47388d1743a4b113d0fa2da828b32e4534e30889962dcab0538b31949484d9022ac8292312538c588d51d239d1d11325e45c8e93b25642c6b8e7434434354b927633c8988897e48c6b8a11a239cad05fa0a4646b9310c350c568d510b32c45ce3226093414718b341c748be84aa3212aa68e92621f46a85d44432c2845899e344a68b922e41c628e316e39d25032a2241c829890f6174a688126e38c9484494a264588d51d239d1d11325e45c9d92b21639d0d03444c45ce912950c43d0d2824ac858a190b2262e51910b226344628a717e294a18d74dc42c465130bf4ec959921868289d9b639c344568991aa44c564e91b69189290538db108997e2dc618db1c65e8dd)
(br 63
(br 216
(k 7 24 0x24a4dc87a2621e7486aa0e1ec3a45e90e162a08878bf4ec42cb708c9370fa899412cc47ca51722266b88593b3243a4dd1ce19e35d050c31132ac59a461562dc528dd38c414888e32822ac4ed1326e3748c88896639ca70aca3a44c568b911d264988d717e344538e720a14271a562764c4db)
(k 8 21 0x26c1bd4f1061f454cdb16b24c26cb312b20e2b274a3a38c1aa748a512638d410e34bc54c2c5131963a4739a20e31d2a0a4605f2cc4c8b70b724c6a8bd0512ac5c8bf1c62466d8e7494374918e917e39c858db45c56c6590b2762dc2dce30d548c2545b96222638c9914d4bc5e8e930c3a44d8a71b648c6e8bf1ce172598e30678cb474738bf1564d45c91920a38d4111d19629d130cb35c4448c8e720a294d10b32261ae2dc831562e44acbf1c636c73a4a1a244c6e8e917e39d1710d1114648e9411564145c8e721621694888a4623a71865a5e2f4749860686584750f44c959231924a4528dd123226374e3064996869051130cf26d1911314a3750b1432625f8989b620a36c919131363745997228e33c9196b13e6b8e711311150c8592316e4ec3d8868d55ac978e930c2b))
(k 8 24 0x5ac869131d24948e8ab282414b686e9c6624355351354ec838899431ba39c7488f26c2cc659131c6958db10527630c8e88e9d226aac8dd2dc26a718e92625645390d15a36c7398a1964ac898e71b68c88885ea521868e94d21a324828e709f48c6ea161861367496d1c641c868dd20a39c2cd2307b2765ad3506793632d2b1b61b648c7491d0c338c648dd2dc3a438c9ba3a2846e90d15a36c7398a1864aca18e71b68c8434b91863a48e8dd1ce8585620e4bc8e8d51d223288888a9e1062648987d2b431429d1d45c32c6d9235343a4568cb29a39d0b1ba0c54746e9431d223a8892f16d464ac96e2263a46e8e32f433c8b8cb4344444d5192924f4989071d26884a94315a3145e8b72322e46d8e7495b1)))))
(br 96
(k 7 27 0x12943ce914346486861a7628648c930a1a1ab68a09194142ad2512523a39cb3087196838869172ca41c9b93124a504a394f2b221c528bd15a474af8c515624a47451d1948d1113b1d25ac738cf08e53c4790717e51c628ab246a9829c889864ed3511924623a9897127a5b4b0935276524838e92b24ac62a2621a1968e88e9d241c6892f2564ec898979922329a9231ba41473a162aa41ce3050a2e38cdb)
(br 90
(k 8 25 0x5392311e5ac9593b25e2b448cd513622630ce91ce1d226cb709ba2251cb28b7192564a092923e4bc8b92b2d656c5299610d30c89935256324749171ba46473a8616632c9ba0e156828a18c318a414a99231a224c5b9071ba3a473a16282234be94d2464a48e90526a718988cb1d24645c8dd143434b691d0b34ac32d071114d424a5651121a374748888c9465130c341444c8e8c31723a4528dd1ce858829131ba71b6218618686874a46374b6893262474958a1966196839351111372328e917276494494bd2862b46e9231113a4a4a261ae8284d8a5172474749231ba39d0b11320a2846e9c6ba8db)
(br 72
(br 216
(k 7 27 0xd54f4a49651325f42e95515a4d4b094f0ad50c7490515520a5f54d14d23a2aa8c9054441174651d15a534a18e95b42325c8c512a2b47390b0ae26c39d4f0ea1ec408fa2465349d931256a08618cb1aa3a42c4812a63244dcc52342268891d2fa4a4bd13138c2866593b20a2845c8ad20e35c6a8e7434434739a215b1968794311148c9494116146443d2b1ce41c5e90d1c6928dd)
(k 8 24 0x30c5f889a6a3144188f13648c8c92b11325648c4c8d12cc30ca711324a48c8294d1364ac748dd33c7385f8b325629c8391712623c6a8ab2dc4dc4955f256344a79172d62dcaa95b28265854d191324ec919b629a494e30c310d2cc2b97720e17c9186193623ca793114a17a6b92b1c636c284b91ba39d4312b0b74648e90d1d237473a1613630c4c8b11565845f8d70d12b436cd51662526588b9c644c256828e317e2cd071d21325f41f4a724645ca68c3282324828d50ba88888888aaa284a49192825347384d16241c71a4a1074946d8e32f44a4599111362c4628aaa264ac8290b1ae39d0d10b12544c9d90720a48c718991aa3a473a3a3740d08ea6e53c6b8b72aa4bc9d9251112fc9492b28238c6d8648d129e5050b14345c4446d8b719238c85a46186324c510d23a4ac89911246494838ad1b68c85c90d17a2346b91d1c6265051ce37575))
(br 63
(k 7 28 0x1112fa2b49e92f24a3545e8cf14221e7488ea4639c4ed170c519655874ada22e48ca796d23a56c55a32374354658b329e2849288f15a5b50d0c521a32d2b1432229a8878d51a34ec8e8a113224c598dd29e2b447aa61968386188e9d223e88917246186a186590f43444519172375131111aa37505074a3a232948b921a3449793b1922a630d0522e4d4918dd1ce858629432464149a9c614a2cc918e717a38cdb)
(k 8 25 0x129111264508a51c64d5432da26ad098b20a4342fc30d431c62b9071351568e8898c31963a48390557c6d8749721c633c958dd20a41c738e926c2224ec91a1e4148b8c317e5648e8e3192374b70264e91c68e90d15a36c7398a28644c738db4642e4898b719e45c528c31d24746e8e742c26a898db1112b63a432d0d1b6a18a194220e3a86d95b49415691b1211a718659131d241cb69051c64d88690731241489a561ae38caf8bf4ec494888919b630c949170e94744c4e31112fc648dd2dc474838b91d2374868ad1b639cc511128644c738db4644445b8a527630c5e8e90c34746e8e742dcf05f923444948c909b4748696d25638c6e8e720a2be3a4ab0c32d69a89796b1d241c5c8bf4ec2e4db0db24632c618bd23a3a4504e3192374b710f10f3a48b8a11ba434568db1ce6286194322639c6da320ad4647491d20e374868e742c2b))))))
(br 60
(k 8 22 0x19622245d130b74744756d09b4d4af889a16226918899430d245c9189f2162ad190cb294828529b62a6232859232862fc74959226434539312e4232888cb20a6b8648bd16e718889132c2354a68cb28642c5e8e91c6618719ba39c2dc678dd1ae464988a7196196374a520a2fc738529b626245c8e9250c53a48ca261ae63c5b86e936718609131a2314718bd1965345b8d51d26188c87d1aa4146d86a95a2f46e90d226314b919c2825991314a2e46e8bf1ae1d235c658b913692892a1a17226c6e9a2196538748cf45c8284751922e48c9d90b172354828e930c32489889a6e374e310536c738fe1061367195324635ca18b31d20b738c748d510e8e8528d726a47511062a3a4448ba2612a3a4898b91c6414c30e337450c958dd20a868e70b5a461568992b1b639d190a11d2464468d511e4a4658b920a4346e8e742c4f)
(br 96
(k 8 25 0x9b46430ce919e434528c91131924646186532c44cbf1b617e284d70bf35444c618d738c354858b718a5b48c97210b30c6da0a10e2f44693515a2945b88c9a2314928d711941c6a8619374346d8619c62fc30c888cb1b64d8858db41445c8290d28644c628ad2e4671132464ac528cb1c636c9d8bf1232326b8529722762ac6da0a22e30c9d8b942c4745f8e314a6498e0c72acdd1ce25e4744bd3b2564a4599231ce564504e920a23248d111252626d8e30b91862946e90542d0f)
(br 63
(k 8 30 0x5291911d26c2cd23186156a0883962246a689195a15a5c889874a464a4a192b20e5e88c9ae2322349e94d5542ad0d0951b630c6889b23a35d050b70a1464828db08e1365e8c51963e88b91312a23c838839364ac658e32fc156619191c61f4858a53243a4dd091a2223a8c9291194d45c96115a29c4654f0e94c448c8ea4a2265e874abe282b6855a9a27648c508b714e5b49597e1aa9e89d9922162fc4ecc92268688c93524a2f4958ab2b252497855a46504494e9262aa8a092323a264748c945c494e30c924a44c284e317e35c8ca0e36c2fc918ab1b638d050e93743d1250949d28e9412464ec8596b17e17e6b842cb3196688898cb53c32ca70bf45c48c9d89a9aa44c4c8b730c54cdb1c6878e7)
(k 7 22 0x88843a2642c6190d19238c838ad088a466b83e8c3464464508c929435cbf1b61562fc9b0832e430c6d8e325642d051ba39c44ca1892a565044f8a52464ec4648d0cb53c2ad3521621632cd111326c44ca72d6222354c30cb14e8b85c9b638d0f1432b630c30d3b23e4ac5f9191ba3247390526a5ac6d8374ab2563a4618db48c4748390d24a3a4a18cb1aa8983e9c614211a688cb1562646190542c3d))))))))
(br 162
(br 69
(br 195
(br 171
(k 6 17 0x65865a5648c838d50833a42cc9b0bd4943a4ab12b276868dd0cb1aa48c838e923a28448cc92b6554868dd44c166559232323246192f20a2e448cb71aa20e748dd42c57ca08c920a48c6e9c625e6d8e7)
(k 8 26 0x43455426e8f99219697a224ac838e9113494325170bf26c5b889a6a36c4348e91142c25e7190b20e3a54105fa4a948858619a238c8e8e926a9188f95f21636c918e34142dc435432464f4325130cf494b096d07d3a46d85b8a52b430c648db19e2dc8d46473824ce937417e17e8f96b1c617e92864a5e88898a2e3a457d1d15341c4352b1b61d285833d2522242c5c8e95042c45288d262534af94126c5045f96e17e36d351414a430c7191d26a3a52309ba224c44d89511e4949488596e3a4838cf15a11a528a110736c294b946447c9589321633c918d51c6828e705b9d26e81a0bf44497888a1a2228b89b1072dc9e91d26a36c43464a1617e8f874a522163a471a4619242c42d1124649442cb91d241c688ad14236d190d123254c5348e90d4ac6d9231c6828e70e937575))
(br 60
(br 171
(k 7 29 0x24a36c6b8e90db2b4659351c64ac98852a9a23a4686298647c12a6197e4a447492a2624623abe8bf25e2dc9ab3a23a48d17067a6e4ec9790b26ab68354ad11a38c958e9156aa8928889ae38c4c8e920e4d4bd27a17e868568a510b19e4699d27a4745090d4641728585ea4621a658ab1b638d051110d544c529921d26e8e7)
(br 231
(br 110
(k 1 1 0xe9)
(br 115
(k 1 0 0x0)
(br 207
(k 6 21 0x8ea163145e92915636c618cb12344c41c5f5132fc24abe8e355444c88ada17e8f87192345c314c927a10e748508c94344445288d27a4745096d21a36d190db1c65f48e93d21a2f505)
(k 8 26 0x26e48c42cd71d21c46889b1964c48388990b284494b732e166628a98af9c65f85f874a9aa193d11124a2ad6d1132464f48e90b18a8b89e99217e3250d065a5636c859231c68288e8bd15a29489a6a2223a48e8a10e220e5688e91a50cb096d1b64351906a9c636c6592b18620e858d7226534474c50b918a5f85693614215a44c8397e3a4a6a8622e9e85fa1a14f41c5b8d119644505082a2e22e898d520e4f45690d1b6b68a686291a2b48ea6a17216e5694118a474509612da36c86a3228229461992d58898cb1c636c85883a3a4d46197925e18aa0888a3e17e48d171171b69889b8e35b4444569792b25249896d12347c95961554314c927a0bf494719414a447ca09d22223250d0e915a474508cb20e4f4868db4645b46a91123a4f4868bd0c35343550b4157b))))
(k 8 26 0x3a43a51326a4ac988831c636c678cb20e19633c919422226888f12553c2851f22e13635c618b725647c9a8c527a45c5c97e1b68688891d15a294a193d20e33c868db46432c2dd2b21648c71a0a1d26e8a08a51ba18a619921c62229194d1564d45051727a22e8e88e9132843148e8ad1422e46da3224628457cad19e5350b11115a464858cf29a36c9eada20e50c468b70ab314749352f44650d0cb25642c918e34142dc8892911e354c90e9375ab0e308f42c508d11d24ac948cb1721c68b91f0a144c4443e8e313633c838959ae5f90d0ab18636c74a321964ac859231c6828a08c314a648749babd8e7)))
(br 45
(br 186
(k 8 19 0x9d92b2223a44c51315547c38d0725236c45c898e948c246618cb1c64746da0a1862349191d1424dc6792b172414868ad1b68c84688318a35c678e9192858e70e93744942cd1d2ee4bc678959924c45348ea820a28b874a5247c838978e908341d2311311332c8594320e36c748ad4641728385299623c888991aa36c71a0a39c3a4dd6dc4bc51c8b97e36c959411d223a9292911320e2e474a462fa1966492b2465b44a8d11722846d8ad4641969588ca1648c718991b6828e70e93759f)
(br 231
(k 8 27 0x718e927a50c9888325644c494bf0bf434948508ab45c38ca191a17e8f87193b2524aca099218a838839131c64d48e8e948c50c444c9113624928b724658442cad20e36c74a3229a42c5b91f2824a49a9191324446da0a0c350ca688f24622e6588f96e2849596125e35474891894a3292891a8217e435371532768284451914a2f43791d1132848290d41c30c9b8e92465584452322e5e48988f20e4a44d9c622e6d8838c70b72b4748d719e3250b6ac44c5f92b2161d2a089892545c2fc9290b32a53d070b71c624a38d0715650474a4617e28464a3e1492fc6488d4a423c4690d13732c679071d22b46da3222232c4c8d51c647c6da0abd88593b2864ac8988997e2268b91f1064f42fd0d10d3244c48f8ab21aaa86499e216505071414a441c748c926a38c8b85ca16918889312522946792520e2e45b8ab15a36c74a3220e354284e318632c4c9111b682b3e39c3a4dd)
(br 207
(k 7 22 0x1252fc494e316e3a49792b2165048e8c927a26e8682fd25156435550c933c4746d8b717a43488a0e22638d290e322e3a4a090b0b741d23089a2242c9583ea8641c5c9610b94949e8ad15615a748db46441c5accb107354a690d1324446da0a1d26e8e7)
(k 8 27 0x8885993144c8b93b19e276af92f29a504839371131d2918a50cb2263248d11923a2949b14d414414918c942c3a4dd11321a494a088313e3745c8ad1622cc4993b24642c5f94218632c508dd11e4bc928ad35c2b45b8d513237444c8f1d229cab0a9abe41ca19351923144d8dd38c4ecdb1ce2aa42ca08e91b638c8989297e222988504bf10d325170db216838a0a5223a44c838e948c4446290d0914745c8ad12a294508658c519e468db46454c48cc31aa38c6d86ba16828749ba39db70c91b61d2a08e31a244c4449297e4a4644718c945c474718db16e42d0712520e3a444cc91562848591748c30c30ccb19e36c47507156494568e946435c838d11962647191f1b6828749ba39d7b))))
(br 225
(br 115
(k 1 0 0x0)
(br 171
(k 8 26 0xa126e4ac9791f1b614233c5292f26a2350b0db68c86850a3a2fa36c618a523a3788c90b2ac445950ab17e56498af21195f48ea2e11142c8b90d1b633c4c8a51422c46a92f2b2c886da7a24a4c48caaa0e32849889ba32a08718be9aa474618d119e3a5230e31072fc86a9a22630cb088d2a645ca692f2b238c6290b2924ac4c90716e4f47493523a504bd0b330a282678b72462f4a68d514a38cc90cda3e41c2dd0b27a29a958659063546d8e34143a4dd)
(br 51
(k 8 30 0x11311148c748e31b64bc9591f23a42c2ad410c514a2b48693d17236d1912341c42c718b92842ac9592329e42c71a0a1d26e8a08db18a38c918dd45c57c285411c616e2fd2320a11944c7490d19e294ab1b622635c52a1617e4d8828bf1563a49798620a24c6191315a224918e31bc4645b87197e30c898ab20c3a4dd0e317e4bc8691913e32c6da6ed58558e910633c378749115048b8cb061a265f885a4a38c868918e325e35d370b341c2fc9b90d1622e45291928432c618d71c6828749ba26e6db3e17e44c4192b26e2944c8a72d627cbc93d11e33ca790d15626e8392f22e22ea091f23a42c2ac6d8e920e2fd191250cf4748691928432c618d516e47c9790b4143a4dd5ec444898bf16e32c7194314a354c9)
(br 186
(k 8 19 0x3e8db12342c3791f13b45c315111554342851d08323aa08a0a9a25643432d2f0f648c4c8b71aa294a09351c66488e85fa4a2dc749072f422e719190b14348589898a2f45b91d1a22645691a09332c45c830b930c8592317a3546d8e34143a4dd11d20e1aa899170d5284718db1192ac4650b29a2222ac568e926a38c85a46222222659131aa4a4719353242fc718889563545c8ad1d25e86589196e156868cf1c61c66a89915a4685b85ca462ac658db1c6828749bad5841d1923a1d2918ad11d4dca691121a23a44432cc516e48c719353245349290d2da4d4718ad2fc4449293d23a504558b915a3a4bd11d2222f27192317a2645690b21a4686590b232354838931b638d050e93759f)
(br 6
(k 8 28 0xcf14344471867a5636c44c74a162aa55850a821c62fd1714121683874a5217944c718c92922649e8e921641d230c92fa444869430b72b45593d0ad3a51912b20e26c7186790624c30c71a461b66a8264d742d050e937448c9b92b14241c9d9130e22dc4d8c52824f48e8db21622e64889a6a0e348ca095618b5f4a493d192948e90cf1172fc6da1a19614a889071422ac8988f27a2b46d8e946436c8691f23233c838cb0b74ac2dd0b4143a4dd6ac324a089595647ca489ba0e17e30c528cf11a3255527a2224dd311b60bf38c38cb31862ac858cf25e2dc8f94d1a2918e913717e8688b88d282325291610ab444928e915a36c36d0746447c839231c62e638d2b0b742d050e93757b0bf1a22166494f22229eaf898a2e2625596b2823a42fcaaa4a282948928e30cf41c5b8d126a42c9e8e948c324678b31964ac4dd0d2264f4618ab0ad3a51912f19629aa99111aa24c718db12f4d5050e93759f)
(k 8 22 0x2fc9ba224f43251d2823a44dd251b62868b892a5221644c8b8a515a41c988bf2da4343a53d26e26a6da321c626e898d123e3a438d0748c1ae858cb27a5b4718db14d4d5050e93744dc8e8b6a7a4d4a690d2323442325790d29a444689052342346598620a48cb710d2322e85b95a15e3445c8db186264598b70ba2b4830c3142628678e316e30c9d923226354c907b256186659070e33544456d13b2dc5697e16638c978d712342c47891a262467496d2ac2b46a89920a2dc838e91925e8749bad588e97917e2848f95525649455864a822823251711f23a83830c7189923a2ad1119e4bc7490b20e9189285fa22474858e9192948659231564342988f256226a196115a4947490746447c839231c620e38d2b0b742d050e93757b))))))
(br 171
(k 7 24 0x2ac4a8b90fa2463282d11a156234ad0b920e3459d05295a2e51911f0d54748c8b9262344a113724a504bd0d515a2345e8a130a5c495931554276889a31a241c8f87d22e55450ada1069e858a1a2262328b8588c54446a8b71c6648aa89da4a674a0871a9a524688889ae47c5c92b11e26c9a8b714d32c5b5191554349e9072fc20e658b70c34ec2e50b11e264559111aa36c71a0a1d26e8e7)
(br 189
(br 115
(k 1 0 0x0)
(br 51
(k 6 21 0x8595630c42ca11aa2e4688b719636c48ccf23e1c68b88891f32438c8391316e47c5c93d2fc748a19551b618685a1a0a2194469414a4324558a51422b45c8db46441c918e31b647c9790b4143a4dd)
(k 8 22 0x11e8593b2264ac33d412625548f86a8e32fc30c658ab45c474718db216145070d114949433d0b1c62349893d2823249a8ab1d2918888ab1929484487d11130c508cf1d2294444ad24a41c4d4db46457c7192b2324d45b91f11f36c38c9b0d542d05064a1a2228e93d15a2221c68e8e948c4444ad0d2ac21a648ab5b48b8618c925641c558db2c24f4928e915a2e51912f1d2a086a8c923a30c5b8e942c2fc748d120e2942e923192434bea9a156444568711d25e8b68bd2b25e4b592f15645c6794914236c6490b2564a44451d23454c959231c64d46d895a3216e85a0a068749ba18638c558b726a0c3444988e322e5f8509b61ae5250b0be9c624a8591d504166889792c24ac618cf216aa86da7a17a38c8b99212544ca0a52246748618c92aa8686491124a3a4568db46441c718db23e4bc38d2b0d542d050e93742b)))
(br 207
(br 115
(k 1 0 0x0)
(br 51
(k 7 20 0xa142c718c315623a898e91234442954f0ab5044f55525247c8b8aa91f32450c9d8d71c6324619352522e49e97e18632c959171b618685a1a1924744a8b914a2842dcad1b68c84d52b16e41c4d8db18648c858e34143a4dd)
(k 8 23 0x23a44c3249ba222dc6891f0c945ca08e910b4944c48f90d55436c8594141c5052915522647c719352a65c4b2892a2e5ac618d11d29189291110e284474cb20e48c2dcad27a36c74a322be4344ad6d2322dc464db0c326c41d0b41419e509410a21428c9172da1232ad4d0cb18638c8999d142464bf0811aa2fc7d0bf4344443884353b32c5b8d53242b48c90d18aaa86190d20e9e8718c91723a4bd0c30d742c54ccb1b638c2e4bd26a8284c482a2236c4448ba4642ca091d1924a48d0343a4dd12b24623aa395332a59c505310b72864f49593156c5048f10d33c50491aee41c48ca0a5e222688919052843a4dd1071312dc6296d28638cbf12f276af897888a463a49593d2825e441d6710542c48d13111282a38869bab58a091114147c7489593126a8c8bd27aa7832ccf1c648c534b713b2944f4d51b642c6ea2e10720c8b8cf1622fc5e9311c6434568db49575)))
(k 8 27 0x22626e8f8bd27a26e8e8ab1134ec678a6a2e3a417eaaa4a36c24a8e92f26a45c7491342c4948b9431c62dc7493526244d2b0bf4a4494719791723a43e9352aa4c48f8bf50436c85a0e0b3494a094920e4c46499712542c7193d0e34742cc5b9564d474a462464745b848c678cb156224913244a8d11722942b4a113536d1909309332c1369d98635483861a4623a7184992318685a0a1d26e8e708995a222919290568a52ad1904f499194464c50ea3547485d4744649eaaa1424748b8509aa3e8988ab50447425e8e98a4f4c90c92fc2b46497d1422ac2ac508c94649eada2321226488915a41c508db4344349293120e224c889b8ba13491851162344324d515a42c5c9350e95f45289b5343245f888aaa1c6328b728241c7497a17e2849885114a2b494898a1a21a678db0d148c36cb70c542c8d0db0bf1aa9189b9c641c6585ba5626c46491a16828749ba39dab))))))))
(br 189
(br 110
(k 4 10 0x2c24c4c11c650c388ad22623a7491f)
(br 134
(k 6 18 0x558b599e4bc4d8ab94d2aa4bd3b2c256444d1713b54c9e897a862fc44d1f15923a5cc9d90716249497865a9a958af9374c42be9d91322e26e8c95530c6d8e7)
(br 142
(k 7 23 0x24c41c9b92511e444b31aa30c2f4ab1134f44691f13b32c5381a895ab2828b592b26a6485ac5ad114dc9595b2a6654bc93d24a2848f853a0a41d1911924a8b854c7127a948ad8658b325648d192f247c828d527629ca691750428416a32a4a7182dd2b24a2f46b9171865fc9e95318544c5053b13738c8f92f20e628af81f4c1464e9)
(k 8 40 0x9189188d2165b452a222c442d411562aa3d8b918a2226588891e2228f97916e29e8385ad11134b8885a92264ac9611aa192978e712f20e48d05141089a22315192b29a82ad114c45b454d1936c4448b9c622611a718b32e66148392f262958e90bf21638c38d2317235c17e6aa262da2fd170b51aa4c59d0e34dc504a11b646473a4a035d2548d0b0b510b2ac4d8b72c24c42ad9d14f33c528529322266885fada2861a29b95323e4951944442c978b123e2dc918d54d42ace915b2326d8e72b444c61856a164945f415a8ca26294bba22182749850e94c4648e31ce4152911111103883657caca464ac9786ba162266a8718d21c68b8b74945c8559d23249a9052f42222cc588bd19e5ac468929c69b92f14a3449a9051732b29595322e30ca189293148c32d2911124a748c91cea68919051565844c8b320e4ac5e93b1b64945692f1aa2dcb986db0a554988c51d239d3d))))
(br 45
(br 213
(br 96
(k 7 33 0x8e8cb13b4446a8dd1ce414558498ab07730d2312349450c4bcc32768b89d92b4d43a4a1911246344bc94920e5c49d8cf29e5649b91f2c24c4aa8b115a232b69251073544a4bd0d72469a8dd16d434628e744c48c48ca1a4a2849a92938c4ac8c93b36c24a658a12be21cac9352525046393b1924bc4f84da862e4498c31073a43a4b711329e27caf98a21a82851cc31434dc839ae374738284d715a5349b8dd48d0b)
(br 21
(k 8 29 0x2848e90b11d2ac5688d1ae30c41cbf12345c48c5fa2632445d3d0d10c95b44ad2555444c7493518a41cbd0c943414a658c31c636c3453541442c50cad09b0ee29c7d11e2fc234cf18a474504a11b6435191ce1d26e82fc9b1422c45e91f11a27c978d516e42c8b88710b2e433d0519220a475230f620e5289889b23a7189d89da2648c48d6b17a4bc8589da1a3a4c30e93744949191920a32c6e8889a26b8598c336c738fe0a511950ccb17e4dc559231232cc20a658bf276838dd11909333c554bf19220e91892a8629e3252921a3751307d24a24a9191313e18c4c9170f630c74a1620a2468993b20e374bc9c61c66d8e72bc19233c4c9961443591716627c33cb717e2e419e8993121c4745994a5ac3d8494cb16e2cc749562568293b0cf1d2498869ba23a4146e87726c33c8589f1ba4bc829ae39c2cc9894314a2e447c859962dc6a8e930c2226b90716e374748e748c47456d0720a4d46e9c636cb5)
(br 186
(k 8 22 0x919111862848b874a825b42345689514a2e46da321d2a68749372f48686189b1aa2dc568b92fc2c4434b924638c4c88d23a2f50511d0c34645299217a17e889052862b4659ae2aa4745550d19223aa0864a1641c234ad27a172474748e348c1428994324a584868e90a541c68894972252568db4641363e90d11a38c68a0a20a474648b71c65e92239c3a4dd12922243444d5b094996648a194a5dca68a1abe1569d895a82142445070cb1aa4acbf1ba39c535050c925e24ca188f1723146b882a0e534748e742c15a2cd251ce414619171ba918898dd27641cbc9c61ce6d95e22e48c5e8e920a22e8c96d1114746e8568cb222868899432844442b5191d22e4478898be284868e72cc3744691d136718db05b9961324d92926a314498ad2fa524588e91ba858838cf15636c5988f2622be718b90bd4f44f5430e31346288ea1a126b68ad494b5)
(br 231
(br 90
(k 7 25 0x14133c5b89f25e53ca6883865a2611e858a0afa19e9b94d2bc42d0510b57c4ac58a622944c5430b32fc15a6597222250c4f9ae2169d85984999e4ec7495614a35c5f8b721a2c48293126c434dd0ab1663a48ba4639c4a44c8b71964c455865a5e2e46a8e930c48c838dd20a718db)
(br 87
(k 7 18 0x12f2161d2a09250c32fc9486896b17e8985fa2e23a8393d0d51562342cd1d15f38d2306da4a2fcad0b70f61c444ccb27a186a196d21a24a9586795a5846d8e946432c20e65a16232958d50a236c71a0a22238c2b4c520e3a46497a39c3a4dd)
(k 8 28 0x9e91d2da23aa093518a32448d1711d1d28583e9112fc48c748c917ea689192517e568929111d227c8397a1b63250d13d1aa29e838d12c226c8885bada1863454d26a8282b5111025049a8a527a4146287523a28250882ada0d26d90d464738749ba2524445590d29e45caa9352be50c9790b0a14dc29c871074ec42ca514338c1868889b1aa2dcbf1072e44446591935c4ac20ccb0cf30c71a0a28642c978a53243a4dd12b14a6d8e70c31c62ac6e8e91ae2b6598a0a5620e1266b8ab42d231fc0fa8894d172294378ab23a23430cc90a141c5f44d4ab44c9e83e889a3a5347493522e23468a461d216e928bf2b430a898ad11d48c95885ac241c8694312a5b49e8db1d28c85c8db1c641c688994142fc618b71c6324bd1ce37491)))
(k 8 26 0x658e32262645289515a2c4868e91a21c6628558a54642aa8997e1964c48988914a2cc5f97219621c918e33242f44656d23a4f46588ea9a414465611135ac8592f13b4347498620a4acdb0a117e4146586598638c4449191a6b8918e925647c4690714126442ca10db53c538c31a231489894894a265f89189e97e8b86da1a21a4ac8999224636d351852624949194327a43432d2b0ad584295071b63a51914d1623246a8b91a22650505ba4a38c838c51925e92239c3a4738d717e6e88b92b2824ec50c9d98657c97861a0a1969b8ab0c348c738dd0cf1562aa5f8c91422329190d1ba39d1311919254c588bd2862e4568c529a294918931863a473a161aa2dc829071ba5e4e30e336caf)))))
(br 225
(br 195
(br 96
(k 7 24 0xaf9191d24346a91714241430d3514e3246e84997e17e30cab04455b44cb315f32c5b52b1191922fc8b8d550c7381f52538c4ac494e320e2e4748dd20a5b86786b9261864d8ab2524bca1855a1a3a4284b71ba39d0b0e924a38c6b9132aa2fc868dd15a4f48f9371ce27cc50ab0c3464db)
(br 186
(k 8 24 0x2824dc8290b0a74645b86a9721862845591220e528295112cc6d85f9c6156284678e91729188388f11a464828ad1966b8aa91914a6488e9230992b4889352aa3149b96d1235349e8db2161564747191a2aa4650d091972284718991a28288e9292462c49e8c526a648889051c64f48e97a488e70e922e6e86494126e4149184da0e20e718dd1ce2463746490515a39cb713514a286648d127a2b4868b91ce8c85c8659ae264568e91ce858a09191922cc8391f27a4dc6e8e73146d95e1174444accb10d44c27cbf12f1f432c8311124c47886ac2354a1885a0e14a216839361ce434b31b629a474e30cf2fa5b4718b91ce36d2512918a26c6aa7a3a42649490b2b4102898e911a21c5293520a35cbd131374b5)
(br 231
(br 90
(k 7 23 0x41c8f8a6a163a48b82dccb1d253452a222349891d1924f44ec95a1a2169b8859ba2264356d1ce24638d0506795a3248e96d27a4145f9172268c850d3b1c62acb691725e5ac8592626238c8394313221c9d91f1662e46b8dd17e4f44f9371ce628828934d42648c8b713132c6a8e31d2618db)
(k 8 26 0x2547d1564dc5288d13229c8b9552da1365f855a1a0b75f50505c96ea082acc54744448e89918a584749861561863450517ea686aa7a16630c5299239c3a4dd11124635c838c920a374bd11921611a678b71114ec33ca10c3354979170c34142cc65a562566d83d90514a5585085c8c34644690513245d230bf196648e70e93744445e92529a4746e9c63f88c8958d544c5093525e23285850a0e1bc8e8ab11d48c3a499071ada828829a223a8b88b91920a8688e88599638d4112320a504718e920e36c41a9a1aa36d3d15b27642c5b92325638c588a532438c644bf192414bd1ce374910cb2323a46d8d51861c6559230ad35c38cb307d2e46893d21a0e357c569372325f85f4bf53430c858cb1b638d051191d24948693717e50cc51051c64947497a1862cc5293520a4bca692319e648749ba39caf))
(k 8 26 0x11d38c4d93128644c8384d90612626cbf10b2e42e433c8b97e2ac890c31c626c5c96617a30c858b929430cdb0e30ad1d25588d27a9184d8ad20a2846588f35c43452923216186659922da11abe91d09538c8f8a0a0e36c4448322e3a42844688117e8c8468ba17ea688ca1a1c636c41cb91ae345050e321a44ca18a511932cc90db1aa49455a7a2822aa5f8c920a5e92239c45cdd0d717d1925dcb591f11e5349b9052fc50ccb1364d474865a3a20a8388991a36c738dd1071d230c6d8e72dc344648ad26a50c948b927a4346da320a62465b9c612920c898631aa24c5689922e30c748e742c494444bf089474718e92324f4a4864a1a41c6e8e7314af))))
(br 207
(br 96
(k 7 24 0x8c89da4632cb092b1234c474886a925646a85997e16e3a5292f222692874a8215f32ca08c51868b8889071423545f8cb4dc35cdd1ce2b256c9da0a186125554a9a2641450d171131ec3192619635c6192f0cb50c30c930a154c628b712b3a46e8e742c44c9493515648c5e88d142474649c6156464db)
(br 186
(k 8 25 0x4448c8899564bc828b912b42c30c9f0cf48c4c4b723a38c38c870d120e528858c315a32cd70b91862949792354c464434a11132fc5c9661a244c8692b216475171b618a434659922324ac9b90717e4c49499513213b30c7189941436c82a3e16e91862886a0a48d1711d0b74646d92321a2b4a11053444648ea822522525f8bd21a264588e32469292239c3a4dd09591932c619230e937432d4316619648d0711117a474a18e9123494869371ce375130c51234644c91724a30c748e742c5e4929c620a6d95e19648c959191d223a48d110e35b438cb70cf3522dc8b97942c42c658d51d24456b0e350c42c898a14346145f4cf15a474a491721a38c5c8e7494294678dd2822dc9b8b92169d85b83d8b74444bccb1aa38c7498636cb5)
(br 231
(br 90
(k 7 24 0x29e4dc9792b2c247c5b923107504718e91114a4988898e921a39c6592b2164dcad17d45c18626d0b1663a471a9a14d584a4a6a1d242cbd0e93743253d059a3a2b44d8ab10732c8698517e8c8928839c62b45b8e9232b68598e926a4ec71919216a18db)
(k 8 26 0x3251128245c9b88ea4627682852a6a1c63a4b696e20a6d8e70e937444c444db27a30c748cb11a50c86a3212535c678c322e39c6ea162164ac9491d1d21863a51914e1866d8e310511942cab1191a254c4694312b29d1316b48c344dd1ce13b30c658e950442c9b85ba462fc718db1ce9288989795642c6d8dd45c7f0db23223a6482cd131c65f8648de0a74648d11d2ac4456b1321c64750512525e41c98a1a20a688868cf45c23a85a8220a3246aa7a11f41464a9a13e54c6b92b22e38c598c948c4946b8b720e5e8e71ba488649112822b46893b18a41c5e8930cf2cc5b8e9143434464d70a14dc6d832d074141aa898db1d2618688c95347189b91f2564943d91720e5f8929531c62cc6492b22e918749ba39caf))
(k 8 26 0x19e4d90b1862e4978a0a5247442cc90b941444c7b105186718858e91c6434870e319e264a68e915a9187190717252856888962314538bd18638cd716b20a48c9294125642c3448745c30cdb15f2324dc4697920e5ac268ab13248c6884ca822468b841a9a1861723ea0a14d414468ba0d544cc911918a5346a8e314216e928e94742c488907262868618c91aa4144da7a24a38c8397a488e70e93742b4a09290cb57c988a120e5549e93b10d4bc444648de264324a70cb4dc26e418c31c6828718b91ae918829a21c66e84193728648d25131166414194711aa38c8688f15a3748397e39caf))))
(br 60
(k 6 18 0x27648c738bf1563a46292b20e23c6a8b91ba4344a48e93d2f25848696d0d54949593518a37473a26172464a691d21a33c568c51d224653cab0cb45c6e8e742c4448b90711a2f4e30a9986494db)
(br 96
(k 7 24 0x9d9052d648c7492514229c648dd1132cc3a4ab0d52fc2328992362c494888c932c44c8b8ab1ae1445f8b320e4bcaca561610f689a6a2223246a91750c738918c31d25b8b08b6a4a7188b9111ba4f4868ad26e27c7398a1561868c9b608333c9589b986286918b919221a829411263147488c9254a4a98618e92dc495171ba39d0b)
(br 186
(k 8 26 0x26a4746a8b10e3414618bd1192ac45c679431c65f8828f61424648e9125345549b91914438d3b0db29418c7197d2aa2244a8c515a2fc6f0a1a322ac8d0e32323a54111325e33c7490748c2344790515a32cd70c31966484452311a11a8c9051254742b48e9962326285697e222aa8899191194ac988991a24956d065a3238cc90b31110f66592515a41d0d10b23a35ca6a82192554918d74f44148e8c91c65e92239c3a4dd137192504838e31b61928593d10b2a647c9e94325636ca4a3226e324bd08312630c6d8e3414284868bf2b4474598b91ae5349e8c922e918e70e9374af08c9d2494cb91d0b311e4bc5b99e15a19e8c9ae232b68aca6a20e6a8e70959665f87492950c8291710d2261ac5c93720e554829961ba3a4738c322e4bc9310523a374e31b6226444cb9431aa4bc5c907292172498b11d22b4528dd42cb5)
(k 8 24 0x10b0c630c468c516e2ac9a88891d32436c8eb225f44c8d11115049489894145c2fc62899222434a68bd3125b45b94141c41c41cb7286264749171a24d5230c915a2945088d1966148391717e434a193d1b68c842d070db444478d517e38c4ca0a39c6e86192b1361424dc8c93d11a89855a3a17d2fce31921929d85f9721c642d050c31d242d410b31422e4a193d11a3248ba4617a30c858ab172528a187b11a2b45088f1966b8749ba2766d8e71fc28448cbd1b62cc315552da50ca68cb1062fc48cc927a2b47490d0db1aa2c45e91118638c5fa6e11e142558ad2da1964690d2864f46d8e946426448d071aa534888db1c6828749ba39caf))))))
(br 195
(br 96
(k 7 19 0xa1855a26504988e71aa26eb0891ab24a4828558e72b643497aa621a9d8a690b20a39c6a95926a4a45e91d30c3748e9d215648c57d131965548c8e74941868c90b20a2f4a98ad10b24c558c924641c5b8bf18a8886187d11e2ac9589b1723a48390d18a2dc7396622225eb69c62a6464db)
(br 186
(k 8 21 0x2c49b17248c568a51c61562dcbd0e32345f8414a11362947d12f36c2e4529660cb4648693d15648c5e91d1c63a4c31191252b448c7d27a4353108f0bd41c828ad1966b85f8c51c66482fd1105d2ac9499133a1949e8a111a32438d1d10b2b47488b8c9434324284478fa234568b921a8c84350b1b623c718991a28292239c4c4749ba22257c948e72820bf19e898e74944a50518927630cb7232232434a68bd15a49489ada17a2b44da6a29a434948b91ce988b28c91aa4a53d0c31c68e81ecc31362ac478ad2866b8988e9374b5)
(br 231
(k 8 24 0x928af9561069b91d1426b442cc517e6749e8a0ae60b748c9e894abe2fd8914126e28e718db27ab6842d112264f55511d4d432c5fa1a18633c839231c68289e90d324738569292822865c90511218e469171113449a8650ea20462853a3a20a294a121a8c8749ba222292929431c62be5f93d1114dc9a88ea0a131445550bf226948829232568f882a1a17e294c91111922fcc50bf1c648c3ea2e23e6d8749ba39c44c618e70cb2dc444db2c243474a3213241c48c9315632c8e92b25e4a43d86b94a3a48b8dd42c7f1251422acc88ad29a4f48e88d1922be24a838e922e3449a90b48c4bc8f9771364ac8390b27a285550c917e868528bf14214a408ad11a2e486a3213b30c8592311e38c68a0a39c6e92208ba26658ad1ce4bc30cb71664d4748a192f1434dcaf8cf14a46448d1d1614d448cb74444356d0988b344c6e936246828598cb21a415070e918627c678e714335c6ea1623a4a4a19c636cb5)
(k 7 22 0x14e0ab474cb08714a5b8b909b2fc2a6558f61c61a25b92611a2945c8e34c43a4869112cc294c910d2764745c8889962dc858d51c63a4c30c336c4742b50b186284414cb1c623cd712512544c8888d23a3442fc9ea0e222dc8a0b22112284568b93224748588d14415a88aaa22264846911314748598c94344c53509b11e2fc648b3172435190c321638c688994142ac5c9b6488e70e92162fcdd))))
(br 219
(br 96
(k 8 28 0x50ca392f17e63cbf9cd2e66ec8f95f0aaa866595b27a2165fcada6e26a66ca71c620a9588e8e3264534868e71aa3a471af220a38c9491f23a4bc6190b1a2444b395f6fc6d84bc749861aea18b718a42c558e31b69d830c7920a4bc9d8619051964688e96e1560fe8294e1aa508539922264786a97e39c6e88992f1aa41ca19611194446e8e9167256868618cf4ec6d96a23a20a959292462f46e932b58889191563a4838bf16638c5ea8209b444659732622cc5e8e920a36c71a9e1ae136898c517e4a49787b16e2225985f99638c9d9311721566a8db1ce9288c94109a232868c51ce48c8e8e317a37517)
(br 90
(k 8 26 0x56c928bf30a4a4a7859a3e1d2a394310b534978c7aee126528dd0a698698885a0a31e2cc65a0e1561666b88c98639c5ba4609b44c5996d26a2266b8858d716691865a862fc739054ac20e859431d2434738bf27c3a48697d23a2e45b8dd20a48c858e754c2166b8dd16e4c48e95317e0b135c5fa262a62cccf0d74ec33c5b8bf1ec29c5f8cf14a498e70cb12f2cc918b714a35474891a6261856232434444cf1d235473895a3a232508748dd2dcb68628dd4d4535290cb4144ac8c849a0e48c738cf15a2946ea1618a5642047d0a250c5b8bf17239d255d43148e93528630ce31b614332c9292322657c4f90d19e3445f8e71ba36d17)
(br 72
(k 8 26 0x23e4946d99129a42c2fd0d1922be8e8d111145c1c68ba822165050725222224a838d71c645c6893548c26a8990b11132c8b96d27a434b094320e20e6d8e94644646d9072162fc71a0a07d4449e94311a28464888a1a474a48e91c636c3247494142c2fd0725217235c718e926a45d23094a26444919431d217e8389a95a2525c89a9b68c85394f28245c5f8e3132345055d44ac5f96d0e22842fc71a4a62442d431063146891f11a2dc6494113145c3253510b2828392911320e38c4c8e922e3449aa4618a2b45293d12a1742b48d0811f419e1995510e254358ca36c4a4b946441c5c8d117e38d05034738dd)
(k 8 28 0x2ac2ad0b2262fc9888ea3e10e8b8889924f4325290c322642c2dd1d22e4a4749351c6918558bf43430c5292320e54c71868a6a828e710b2a6216898e71865b4958db2c2434a193d11d3a5190e93743a49a8db22654c9595528620c8f87d17e19e5688d111324325171174c49e9290ad23a1bc978419d2284469171924d471a4617e868658c31b638c345354142ac628bf16e2945c94311d30c444db21a8c8e70e93742b06aa26314658931072647186f0992348690514e15638d3b1412942328990d18aa788ca2e14a6885690620a32c5997217233cbf0b10fa2947190d29a2345ca620fa21cc910536c50c9b90d2764146d9411c61c69185ba161725e8e930c41c8c8ad17e284478cb35c738718e93747f))))
(br 96
(k 7 20 0x4748390d12950c748e7098a264d468d372aa50462a2222e1262ac418f63a49790748c2ac8890d4ec4d465a0a17e33c658e74941868890722e2acb70cb0c346430cab1922d6a092320e24c34883a0a20a434b92a62dc32cc51d237473a1617e44c919c620a30cdb)
(br 186
(k 8 28 0x4a49b9191624d48886f1562aa8688ca3a15a30c3e8b9194a685090d23a265050ab216474658e950441c828e32f438c434c322648c8d09317e26c538c319620a508e335c4346591d1c66485f53726a54cc48b718a50c8392923e20c508bf11148caf891ad665448d1728219621aa190718a2e4b08db1d22b5191a21865f45e94d21a828a08a116e2644f8b12462e4859551c643525244738749ba2264648590512b5b49e8ad17a2228e89ea862fa748dd0cb22241c9793b4342dc899420b333c6b8c517232c5b8e74944146e9c636cb5)
(br 231
(k 8 24 0x1112462467191d186504748db1414a464891a2e192868918e31b6828e70e9374234528c322e2dc5c8e720a0d26d90d464414888e92321f45694f21a18a8b841cd74743a5531ba8584650513b4449892912f5ac4151d1111564c8ad93119e8988291923a41862d111aa2dc7197e216294c911948c344dd1ce2462ac658dd1d2a08918ab1b638c6e90b45c216919132324a4888bd21a2fc8b8871c636c73a4a3f88e89597e5048b846a62674a68e920e17e5693d2522d63a46b8e322e3449aa462be2fd0d1411924449a92910743433d310ad156918529b62525ca321ae1726d90b23a38c86a0a39c6e92224644c48d0b25e31e9b883ae665c6294f23e2b6b385f8b714a4bc8f8ab4ec494770b8abe53c7399723e4bc9e96621648d2b2622229a8858c31d247c91aa620a474658ab26a66cce98525645c86a321963a56d11129a3a48c90d20e1966a8b914a4c46ea862aa374829c636cb5)
(k 7 21 0x10b2463a48890510e45c5284d9c61c6468c909196e33c528b32262c474a3a1112dc858cb26e4bc6a89911138c7498619e224838ad43423c888d1196414538c31c66b8828a536c3541c51d1622ac4c8559232b4748354ad44415a8c8a11bc4f45d0ab142a08889552f4a6858a1a17e2aa6591324638cc91a31ae314aa8d51a248c7191a1726d86b8959b642c8e8e321a8292239c3a4dd))))))))
(br 195
(k 1 0 0x0)
(br 213
(br 90
(k 7 27 0x618e92624a49296d2325242cd0713b414a7859a1a2da9591712f0cf43418d17166474839960a74449294f2b65648f9611362c46a95511a0cf2b54327a3147489e97a15a9896d21a23a6e8e744c1d29486f17a2b4b88928e9444164d71422224696d14a172828c316d24a4a488a321962846a8930b333c5b8c34745dc9592526e868a68a19ae9a86b9623750b10726244c9a9051ba718db)
(br 60
(br 115
(k 1 0 0x0)
(br 39
(k 7 20 0x15f23e262888bea462f46288897e2845251d2523249e8e90b309a6885f885a4636c5b85fabe2525ca4a12b5b45c9250ab5345e8c523a3a54111317e56863d0b18645c50cb92264ac8f88f29e216b68bf0c333c30c5591a20a658db46433c898c913e2e46da1a29a3a4dd)
(k 8 21 0x928bf09948c5b88598615a4685f942222688a194e1c6a7855a2e1b6868918e34d448c6d95f2164a49a8e34144f4c910d23a324c507d14a5345e8c523a3a5410b915a4f4a191313d30c5f8cf08d18a8e8569420d26d90d46424c749ba1112ac8b8dd1d2344a0855a4a26c494a1061a22286918b72fc37495a0a0b348c509051ba8f8828c541c37495a1a23e6d8618a51660be2cccf16e1c48690526e36d1916d0fa2f48694d13e4745b86b9863a46ea163385b891a1633c6b88d1072fc2ac8593714e9d85c8d61ae20e438f610b2e4898cf132418c91ba2322fc6b936216828a09051364c44c8d71926583e94d17a3244c8cb20a474978d51d26186287d0a52344d8c9186374e313b36c7f)))
(br 96
(k 1 0 0x0)
(br 30
(k 8 25 0x4449b9252264649590d0d72fc5c86193636c38c55a2e1b62ac678e34142fcc90ad1ae44c978cf1868583e89195a3a49788891a1428e8c51131d25593d1114a49a8db0ab2828b8c908e9422ac748c9186858678c94342cc858cb14e2e433d0722e26c898db1d28c861883a1636c658e34147f1ce16e2ac749ba23a4bc8992b2621f4b993d21a30c4ec92aaa3a4538d110b192a088e8bf1261bd071b64a48b88b8a689bafaa18a111a5045b8ab1c64d52312322633c46849a9e29c6893d21a11a61862a2e36c5fa3224630c658db1c6828749ba39caf)
(k 8 27 0x1f51317226c618cb16e17e7188ca5222297867a561968f861a1a36c18a55a2e1961866d8e34142fc719921962cc4792f19e30d0b067a322dc528b911929c2b5231a230ca788cada156a08b697e4f438c448a520e5e8559235342ac918e323433c61a1a18638c65a0a18648c4399211930c89a2e10557cb99b616630c4994120a1865c8b725e24a44c6b8c332c32cc91d2858fe39c2dc558e9374324619371192ac5b8a525e22257c978b748c2fc91a5617e32c898b918a8b89194221a6e89b94117e48d070ab246828929190cf2ac9194d0f641c828a094f24c4656b18618686852a2e3a50b08d09544c828dd38c1c6829b639caf)))))
(br 171
(br 96
(k 7 30 0x2945c82045c94d30cb50de2c44184096e23c2e4d50ca2b45083e8e933c4f4568aaa263a4bd0d1234648bf0c51d2558829ba0b142cb58cf4344ac9496b1263a4ac94d25e4ec9b87d2aa5049286911d264b693110b26c6b88592b4145288e855a32414c320e59c464c532c4945e94d38c738db)
(k 8 27 0x22e1962cd1d1a23a49891f27a41c8885ba0a23a618bd13115a414888d12342e4464c32fc4d4888a111aa1865a1a18648c9d8a144c32c8990d1aa414918bf324534469c61d26e88888c99e232598b71aa47c688e921a0bd35d1311d3242ad0510b2944f48b895a0a3a4868c917e6585b891a22222898cb2763a4c310b3744948b907226718f20ab33cb58d5222414648b70b7314748dd17e29c898508c917e264b311345c6885f8c51d2618468ad21a2dc9e91f1aa45c529290c953498859a2619e838bf12b414cb0b711a534e32bc20a8f9b639c2ac50c598a51422b50b23e3248988118530c5b8a71263545c8d11113a42e5171ba11133c59a1a1362ccbf10b06f4ac619431d22924150d0a12cc98898a2619e8399639c41c899c636cb5))
(br 207
(br 96
(k 7 21 0x10d1662c427c5997e2ac5e8d51ae30c82898a6a3a48e8c51ce17a474e311708a1bc408bd15523c6e9411a221c6790513e30c8d0a19c622e6196e1426d8528be93632c8b8ab0cf2b49596d1ce41445cdb21a8c8a08c321a264b086ba4a14327ccf1734ac4bc61ad6256a385c8c353c35d132a612644d1716e16e628e91ba39d0b)
(br 90
(k 8 24 0x958749564ec474e312656c38c6891a11330c5c88714e35c21d3b17e628718c326c738618e323e5b8678ada3a57c444ad20e2dc2fd7d15f5044d96d0509c68299616b2cc9190729a33cbb98f13559433d531ce2dc30d171ba858aa8dd1ce4c49b91f24626ead9190ee2cc38c2ccc326c44c4f896166464631192ac38d051434342cc718ab1d239d2b0e31868b89488ea565b4978e311950c8295b1170de8f837a6e6589d8d72fa494678ad1d237452486a3239c5b852a2e85aea10e2165b8559ae11e4d855a0a2e44bc378cf21a6185997e0a14dc8993d2625fcad97717e41c9d8b723e658528b910e375170b329a374e31ce338db)
(br 87
(k 7 18 0x508619232fc558919c61c683855906216648e913717e8684187d0b73244685122e2ac5fa321566d88592b2a648c4d8931b638d050e937444c9185fa4a5aca78d122e186a08ab1d226e2fd0d0329422dc648c30a245c48cab2922fd1911736c434618930cf32c6d9071c6828749bae783253720a38c3248c9051d233c719863444645b8d120c2acbf11948c344dd105222196468bd23a375411192be30c559231b6375170bf2462848ea4aba8e7)
(k 8 24 0x7190b0a52349b8618e33248391306a91a474868ad284166539061ae918718db2264ac65a2e22247474859a1a4f4988afa5241c8991f11920a4dc678db2842dd2311920c2ac829312468baea1924ac53d371375e44655520e132898718cb2265086da3e1c6918464cb18a36d1710522e3248319c23261888a2611a7190521a4ac8397e20a42c2353717e38c9d8678b344c4c8618e32266484c86d94e4186a86f2d6508b5a462461564451920a2646d8e345dcf11920a68895862a3a354be94d26248d410a116e2cc4c8b117a5347192321a16e8ea4a1d26e8e70cb1863a4988ad2f241c8689191944c48ce317936c4747482f97a2b486a1615a36cb690d18a30d370c31aa4153d0918d14145fa9a23247c6795f13e554978bf2cc44c619921d26e8e70e911a2be8892928617e92885a0a4c49a86b94a2465c85f8c31c647c9b1b620a324859411d25b8528d718a30c5c90520e44c6da321d26e8e719c79))))
(br 96
(k 7 20 0x26a48c8290d088a26b692b06350c598e916d38c3a5410e341c6e8888dd21a8e8e71231d238cb708e9c62dc4f8e7314284db11d2562ac4d84d26a39c9e90515a234a18929b6435190cb17a24632ccf11930c5590d041a6e9d8b91194145f492a522324954116e16e628e91ba39d0b)
(br 60
(k 6 18 0x6a8b710536c5588725e33c8e8c924629e718bf0e317e33d13092a9e27c9d86f14a48c97a160cf19625e5993742c8994318a136719ae1963a48896d29a4c45e9861d26e8e7)
(br 90
(k 7 21 0x918718c326c1ed5325245c56cab0e34bc18a35cc315638d3b0d71c62cc748e74ac44c8392b0a14645b96d11338c4354322e25630d0532c21a9d888b522dc94865a4a5f49183a8895c44a43e8e221a5c935292186588d507d3a4568dd42c17a858679562dc9b8d51ba3a419e85a1a4145c86a8e90de2dcc30b32fc474b693d2fa4ec64895a0a23eaa94d0c34dc8399620a2cce31ce338db)
(k 8 23 0x16b0bf4945348e93d45cc89790c9264324830bf53c48cab1d23444454110b282838b697d27a2ac64aaa26e2fd0d0ad11a20c648a51966145591721a50c9e89a9b68c85b88fa2e29ca08d125623c718994143a4dd09b21648c5591d1422468389aa9e344285170c9156a088e91a26e2fd0d11122623a9291f16e50c444db0833a447507464186918db2564bc718991a2828749baba83288320e2844c91d156344445410bf314345170c31c66489b8bf4343243a57d15a2ac30d0d11324633c8d0c94f44750711136d1911120e2dc8f9171b638c68a0a1d26e8ce21a4945297d11a5349a92f0c54445f8ab125504325291354c43251710d17e8386b8e321632455a46286246558c916636c618e920e2fd190c321632c6d8e34143a4dd0aaa1a2fc5594111345c838b71111c69188e8b719223442d0d1b650c9e8e946442c658c31a238c6da0a2462fc8695a1d26eaea578e7)))))))))))
(br 171
(br 69
(k 8 28 0x2cd1129a17e9498514f4946a8929961d28b885a1a414a9882a0e16e4ad5b0f62324ac868c917a54c7490f1562fccf11138c4dcdb11725e2ac859111d214a948c34ec26a6d9111563a48c9291c69186193723e21e749432a62528c89d97e21a95895aaa28636d250b138c3446d8e91c6918659111c6a0a621254447192b0bd1664c9312322162ccad11e20a65867a1a4f4d712315f33aaa91725223c8f97109da4ab092b18a30ca994f11a43c9b855491a2245cbeaca252a4822e5fa2286855a16252648568619564951927a8988986b98a17a6791708ca566593112b2944650708ca565385996211332c85986196465050ab19e2f45891f2b62cc88a5e19e9184d8cb2dc324d50c715648c588a12522826a9173a51d1ce1433a4dd)
(br 177
(br 87
(k 8 24 0x2221ec445232762e47488f8b926e4ec739364ac558919ae19e17e95a4a3742cc50cc14342fc2ad231ba3450505ca468388e88e8cf21a4a50519257c628c2a3229e5f898a3e2cc6a886a8630c8399625251c9e93126e374aa9230d54944a4b11ae39d1312b28253c2f5432a6584b68d111a594524e912341c48d5520a20a5250d12944c32c869921254aca188d1924153514f19644c6b907464738419868589491120a374e312b13253c6186199629c598e328639cdb)
(br 99
(br 96
(k 8 24 0x21641442ccb1862cc718db0e919655855a26186234858b315644d2314126e1868c886942136838918a223a48d592aa1948994f0a135c32d3b10b2e412a468cb13236c55a0a1e86a97e18618a468a127a534568b121a3545e85c8cb4143a4cf0a136c30caf8cf1d2558bf1e4474898e33246e8e70ab085a32618e9196276474a51051866b8b310b4446d8bf1c62328988c8b326233c5691323e14aa691d48c4ec898e33246e8e704c41423ccb1862ac748b31194348888317e38c6d89ba2617a2b45594d17e44c8f91d48c474899923747388621a264a68d50ba1424a8750ab23a5288c8fa132898ad13b15a5352317a20a434a6885a821d2919552da246568918fa44c42c8290d4645e8aa2261263e8c31c648c8d0c317a38c658b327a2b4868599626b86a97e276474c91ba39c7f)
(k 7 19 0x9d85ea222cc749072864ac658dd0e74344dc738dd24626d130c34d435ca091926a33c8e8c32263246e8e742c16e3e9c614e2b4869b62764c41b65088d48c858d122e2e46186890b18a44c9e9074643550d0c3324464d71171aa5f8838db0cb35c619111aa475051ba39c7f107216504718db11944c618858889ae4748b91348c4644dd1321641c41ada1d241d4d17a2328686a9172fc2fc618e332420cb90b727623c888991aa475051ce37491))
(br 63
(k 7 24 0x6ba4a47c9b8b58bea168c86795a24a5989902b91a3245b8bd29a8888898a246465071072fc8e85b91e354558dd0ad96630cc79370a745ce911d17e42d0d11716647485a2639c4348e9252a621c33d372aa2fc3050529e30c4ad1f1312aa448608829868c86190d15a50c8f85f16e354989722166b89892544c30cb304da0a8388e88ca56649961253544790d24639cdb0bd11a186a691320a374e3)
(br 27
(k 8 24 0x10b43c5093b15616e8c8c92263a49e84da0a19e8e85b9aa222474948991aa3a4c31ba1aa3750d02dcd50634ed0f29e35c618b90c944c4750717e658e71c620a2645088d19e29c739b616e22e7485ca325b49a8c50e950c9586ba4a1ae898dd1432fc1566b8b34347384153b2864646290732c4349591919e2825c9072463248991d18637473a161ba718a78c3172414918e736c790c31ae27a8c92519e4746e88ca261aa5f85fa0a226868e70b6a56464898c52866584f8b70ab33c918a50cf4745c94f1d244c3a4c31ba39d0b0bd29a718db2d42dc5e8c92863448f8d511f196948dd20e4342fc658c91aa898a51ae39c618b6a0a16e324618d721a414568e746439c2ad231ba4153502f4d72a6619134442b49d8b90cb41c868dd1d22568c88792b53c47517226232618e742c4d4e314f24645c6792536cc1)
(k 8 28 0x6593b1ae2fc928b32862f432d2b0cb41c35c689074142acdd0cb4342e42ac5e9431066b8c31294746a90d1d23750b0d521637498911232324688a722e898e70dd38c43c5b8618de39c679b606b9568589b10b2dc74862a1a47426cb312b29c26cbf0992163a49290721a29c5f9311926588c8cb13635d131ce1aa4448e93b1d22cc5e98611a374e312322e4ac658a70ee33c24d2f1ce6d8f212b4a4a49412624945e91f15a35488861a463a44ad0d1ba1968388699e1863753517e39c33c738c322259895a8617e26c6b8cb1ce898478559ae41c35ccf2d648c8b85296e53c464c322637473a161ba30ce31b65a86784da762e48f8a710e27c5988297e1966b9231aa232618a1a2e1aa26c6b8cb44c45cc51ce1ba29e8793b2862ccb711920a37495a6a14d30d110d119e1262f4d71ba3a48c867a3a23a5285ca2e44c4648e98639d0b13529a71848c9b16e1bc294cf36cc1)))))
(br 189
(br 99
(k 7 22 0x26e22224aa0956324718db17e11a47c5fa2623a958658e317e2ac8592b2268b8b58a49130d74752517a2e46485e97e4a44689d9c617aa094d1d20bd4eca6a2e24a534d148c30c32c6291f25e29d1d11e4aca188e9d241c6786895a53c4753d0cf4343049190b28241cc924a8c84749ea321969595b2225242849929a156868b71aa33c42d0723e36c71a0a2166e8e7)
(br 87
(k 8 27 0x1564ac628679662327488584d9d25b859a3e16e8b88c9a20b333d0d1ba166464bf0949432fc9e89910e41cad8dd29e5249b8c523203b4449b23a17a598c92161ad1309597e2dc68a0a39c226889492aa5b4a689a9a2314ad92f1134dc8289da162dc748d515661827641a4a524688ad27a4c45cd0d1314ac4dd4311d47c5349ea9e256ac88697e0ac98233ce924a1ec86886a86264528b319226e61a1e156434d70e92322045693d21a4946aa2624a4ad07125232aa85250b29e2548b95925e51c9d9413464f45b89b23e829960fa2344a50518a41ca68dd38c276918e320a39cdb)
(br 63
(k 7 21 0xfa23a5992b22e42c42cb914a29e6e88888111e41c9d9ae25e42d0d0599363545388729242c8e85e9ae3748c89944c2fd050aaa224f45e8504c1474978992c22ac6294d0ab216749051192e45b8d530c35c24c24ccf4ac988559d210e33d0d1592244c4d50c31723551310547c4342ad0b18647cb30d516e2169da4a216838a088ea7664894a86658e712f2b648c739b62265b48293529a374e3)
(br 33
(br 96
(k 7 24 0x4646492b21a1265f94d106354828ab19e1363068e88ea26324aa95f28256ccb098a1aa18619d223a17e649662469a8c524a39c30c2e4e92dc44c44cc3166315110ab21a33c32cc318a276749591ba41c525130d74947383a54f2dd0b07d11a718a78b91aa38cdb)
(k 8 25 0x1c64145c8e90b94942cca11054342e4bf10f21a3a48391f256554928bf16d38c30d2310f4f468871a82988c90cf29e30d1909316620c4d855a4650c868cb1864f4719ae24659435d0d1921928c93d44c32c6a87b10626c4f90717a196558b10c33a46789916e25692885a8241491a3a39c3a4dd0b72763a441541252374b094308d4644651326a4c4505111112fc868e71c636c4ac4d5191d238c6e8e70e3256828979b6a786b90d2222fc354cb1b638c73a4a21a1ae88919196414628e734432c5c8b723a33c6d87b1ba39c71a2e13248c658db16e2f46a8e31d2618f211135c598e91ba494839052861362946b8c316656c8394332c35450ccf43417a5f86196223c438d7196324234d51ce898438b31531ae478c311a28432c6192620e4f874ada21a4dd2f0cb14a41d3b22639c5b8dd42c44c6e9c636cb5))
(br 96
(k 7 20 0xc31233a46593d22650c8f92b27617a32d2520e1ce5c833ccb23e30d050c34444647489b18642c56865a9a4d49291117e196172618bf2462b51317a375290c30c34645f89da0a2ac4a52b18a50c928bd09f1ae23d0b1ce9b85f9aa166192658cf1314ad0d0d72267188b8c3172414db)
(k 8 23 0x988c320a47c958d11c63a4156988ad1172e52512b43485842c6b5234448691f19638cd71922624945693d44c234568c927a3a492a3224a4349591f2261aa618559d248c82a3a39c3a4dd0b720e354b08cb25253c33d0d26a1f4888e90cf4641f453a6226a7188888ea1635ca193b17a4f4659051c6a08db0cb17a1ae718889364745c8e74942fc678b710229c4f8b920a32c739a217216e529131b638c6e8e745c4444448d0fa474a18b71aa38c5e8e930c7910523a45c414c32322b44a48ca222e47488f0e93546e89b89d9968386a8cf286868648c313617e588d50d64ec4a8d725639d130c519630c748ad112354868a112f1964786196e186499131ba858899c636cb5))))))
(br 201
(br 33
(br 90
(k 7 20 0xcb4646289b26254c6b8b722216e918bf065a76618e726a21a39c888c32cc4446a88e98620c948d70b92cc8c8e744c22e65a86226374839c60bd19e928d120a4dc898e716e172618e91414645256d12f0e74a50d09b2863a4498c32c49a8869ba858db)
(br 60
(k 7 28 0x65abe2dc6d97d19239cac89d95f4dc4455520a2be44d291496243445ba5e16e9e874a821ce9286d91d2629586e9c62263a4aa8cb24a38c6d8e731447431cdb15638c6ea6a12932c718dd1b639d430a713644c598829422e45688894a14a5b93d28639d1902f4ab4946a8a51122e43796b0fa3246291311a534658e920a37468894a1a123474aa8b92da5ac8992924a8c86ea6a14a21d171ce2dc35c594a0a3244ca693530d0b)
(br 96
(k 8 27 0x13b2164aca98931ba27a464e912b47c10665a0e50c474aa8e744c256648bf2162b45e8ab1ce598b091922252485a1a0cb464284d70c944c4190717a2c45b84194e2b46a8b918a2fc30c85966232988e710b374284918dd1967484f4e92ac4ec649131aa31485a1a1e8a69c60c370cdb13711d3a4899550b34d49e9430e94ec9589590b4146a88c91d2ac30d111432262ac59a1a38c20c4c8c336d0f10b1660ea2b43e87117e678d504d38c738db27a2f525)
(br 87
(k 8 28 0x7490b1c630c8992b132284918bf29e27a475050e92825f48d0c52223a4bd1112b43a471a9a29a4748293d4a43a4dd0cb434464959231863a46e865a268b8858e31ba9a832d0521a2846e9a217a2ac9a8e30ad42c59850a329286188999218655907136196a08bf0c348c9a8749ba2468289196e1922cd4311d11d1669294d20a5b4494bd21a1728b865ad62dc618e915a1d223c899232342b4d142c2565e8dd29a71b862264dc619251062ac4d865a8222e5f855a464d426cdd12341448cb70b724a2cd431130a54647490d20a15a6b850a4a4d4494d142c4ac444ab38c3d12536c7386a8949d24ac6b89da0a444928bf26a1ae918e71232dc4345991150c2a695895a4650c498e9186858469b638d0f)
(k 8 22 0x24620a618b3156284a791311323c6788e9921bc36c8e94a2fc32c8c85695f2ac388c528620c5f9ae1b6196828bf1665c88c8ab10e162988c31922468984d91e33c3789d8db2945f85f8959566b86489b1b68685f9721a214a658c323e33c6d8e3415c309b13b2945594f0bd1566b8598e921c5f84c8b144c718db13b3242f42ccc9156618828db1425c87a374738558cb1d22628c85f96e18642c888871ec2848e99e29432c8596638c5f45e88307d4149893d35c2ac65a1a10b48c868b1232898509b62164148890d0a741c7199214f44caa9411c629e748d110b2264652510b23ea6885a6a1562fc6491945c4653d0bf1928389891d1aa44c748e328446464a1a1ae23e6192b11e20c7189923a828829b6e18749ba39c23e6d9130db4344352b1134a4689250c350449494a4615636d350e72264751913b166445431ba38c2f4ac94d23a39c5b8c30d74449d8d51d23750b43c91)))))
(br 21
(br 99
(k 8 26 0x23a2842b50b19244c2bd7326238c6b87b0e348c48c9b0e34146d8658e909b2cc6490514a33cab1132164644d90d20a324628b31b63e88297213248c5b8d51d2324718db30c32c7196b0f642c598c30e314232456a4636c35c898a721a558a223a246929292626248693d26a2dc48d430a15042b4988c32268c8529722f46486621a2265586b2aa1c44093d105254989232322b43e8918aa9414945b9191c636ca10b0a0a5c8ca2be2ac8589318645c8993d28253c9a8b718a2628c8294cb4ac648de16638c6589b13e2e4bf04ca1632457d0d1722823e88598634442d250c945c2b45c8a51428c8928ad1a244c20cb920e38c6d8c948c44c44d111c62e48c97e0d132ca6891a2235486853a0e53c678db2b638d050046e8e7)
(br 87
(k 8 25 0xbd4949d8c32ca4144456d26a4f47484aa3227a988659130cb314418930ab444838a09663a51d16d27a41495a9e2464154d11917e5688c9111726889291926a42c558bd23a23430cc51d28b8749ba22e24c988ab22637459a1a2161ae558c32263a46a8b90d543449442d1d1924349b9130d541c464959074144955532c6e8598cb2fc4946e90738cb514f36c738af8d70c9314b99192ce27c7388c96e24ca992f18616e91891a6a196a18739432cc2cc739134ac32c35c931863a50b08d36c71a1e25e4446a9172623a4ac86ba822da929291ba222718e711726e504b589483b4eca98e357c57cdb15f0b72ac6da4621a2cc618db1ce3754308f1b62ac719051ba9a895861a2648c988d721a2e473a3220e434aa96d292564bb8ab12944c3d96124a50c918931a21a25893516e39c3a4c342c3d)
(br 63
(k 7 23 0x474658ab16e2166e8a511d136598a713b2fc4c46e8bf2e42324dcb318a2fc4192335c4c465a861aa32c4c8870bd35c6ea2622224c538951622944692f27a2e44f4b71021363d8bd29a264558d50b53a4c302d13130c4d4a529a374e31250b948c8688f1c66d8e7)
(k 8 21 0x1862468c8cb1d247c32d051ba41c3b8b30a519e2fc6b8e72462cd2b15f286868b38cb0c92cc8693b22e4ac73a262761668e89494a23a4992325e3546191326e4d46ea162267183e93b26253c32ca52262fc6e8898cb35c2dc85a0a07742c9d92f11a2dd5f10b33c42d350cb1662f5430cf17e9188f8710c52646a94d16e3a4c31131ba718e713c6d83a53109b4349285c9b639c30d05143504494bd1ba4f43a51d0e71b62ad3514338c474889051b638c6e96e2263a4538ad17e50c6595524a4346d8e73143a43a51d222584389252da2b4869051ce8c8618b30fa39c5b86594a10e2f8598c327c41cd50e723c23d131ba8588c94d1d229a88888ada19426c8f1312ac234d712927a8988297a17e39c6ba4a222156748b726e33c8388111e39d1d1111d239cad0e736c2b42accb19e36c73a1a2462948991d35418a6b93138c3a4dd13c79))))
(br 99
(k 7 24 0x4453b13b57c554e927a2dca485b5054ac4ac9b18a1569293523e246a18c920e2cc6e85589b43423a558c31195544d94320e48c6ea260a118a9290520e34486849a7624a5c85c8ad4641563f8b732c41ccf22e2322e4a68b71aa50c88986324265131ba858659c62466d8e7)
(br 63
(k 7 22 0x4bc829230db4d4a086da22494558b31d219686886a522624ac5b4c346430c748b742c24a4a53b1d2524a98b31924bc8c917246294828db33c2da989c615a4a4494b920a4c42048d0cb4349e88f1c66b845d3b24630c4a51910d4dc9e8e344c30ca3865a262644944f98a26e8388f1aa216a993516e4bc8f8315254ac26c959d215691886a2e8e87190b1d26e8e7)
(br 51
(k 8 30 0x2cc888929ae4c4688b918626c5f9890bf314474b71c626e42c468c9252a18888d71a232c95aca20e9e868a6a11a7482e87d09a3a433cad20e23c5ca3218642c7189923e475050c917e3444fa1a15a6e84c8ad10b2265586598a2dc2b88f1aa45c5c9231a211a7488b9251723a4a11132465f8928d517a4f50713b216828508b738c2fc6489f4343a4dd70c0ccdb1ce26e222475312862869493d25e4944c52b26a39c5ac9aa461866d8a18e71b65c88890519e2948e8dd2dc2dc468dd38c474264b314250c9a87d12a2fc5c8a7196494868db15a39cc510d2863a49293d15a44c73a3220e30c748d11ba4343452522e44c73a163c857d1719e3249194316e42c2b8589ae2645b46526a1ae8885c9a220a478d50659ae3a4a19354dc8f84d8d741c2dcdd17e11d32caaa2639c41c8e92b1ae142748bf1ce2e4b30d729e3444fa1a2267189191736c35c678bd1c636c5c8e7494c1)
(k 8 21 0x16616e618cb1aa264928cf15a11a748469c62222b49e9ae1ae216928e32f44148c8bd27a83868858a6227a6b9131112f42f4990bd35446844d112b4748469c62322ccb90d524a6748288f19638d070042ac8989f11e47c6192f1622346a8b71d248c82a3a23a6e8648cb21627c588dd4344c4619b639c23ab695f16e36c5b46dab62be9494124618a7185b8cb1115b46da761c69289586aa4a38c6d8e750c26c6d8ab1c6375350bf0d130c5c8a520e4dc478d720a33c6590d1ce8c8628b7126354648bd1721ae979231962943a5172be39c619131ba858f219642c898bf10b2e432d430cb3142fcb710523a50c9aa5639c50c8c90b35c32d25043a16232618d71722fc7396619635d0d0a51726d84eccb1722dc6b8b305b9724752b26226a61895a3e3745f8658c317e8988f11136c9b11338cc1))))))
(br 60
(k 8 25 0xdb57c26d252da554a484da9a3245284d98639c3a5411ba20e3a53d15f4145b4899231d28e8828569b62ad3513124a4d4e30b312336c8f8e91c62f48e8dd2dc33c32d5b15654cb58d72565b48290d1ce8c8658e91562dc7192517241c5089b21a11a6d8ad1ce62818e6b8bd196928c916e344898a520a4d46e895a1a1968b8e710d33c43d610d721a978c30ab1ce53c5b8a511a32c898b92ee5845690d464504929132762dc6192f26a8888c9113a435c5b8cf28219e9793b09950c3d8caaa625691873a265ac618b29d2196528c79ba1d28b9354a50b)
(br 96
(k 7 26 0x8991d2da30c475311ba4f4b08b30c326cac9411d248caa845ccb28648c6b8cf2562b483895a1a26d1912b24650c898d54944ac4c98a39c374598c32dc46495a0a29a2cc30d2318a8884ac9b0d748d3512526a5242b450a626d89d8bd11f534e30b994318e2c49b18a2f44aca194918e658b31aa19660c598872ac2ccb711730c4ac595193a42b4869722325246199224a898e71ba1862f435d1d29a37455a462524345e9055850b)
(br 90
(k 7 23 0x9b28630c475191d20f6888e720a37426a6b8e923224c8394348c32cc1865a868681aa98996374ad86593639d1305e9ae26e6586595623abe855a7624c9191311330c4d5410a145c535531ce1565b8e90a52e4474d51772925344d9413724d4588e914a948dd42c5e4a68dd166718db)
(br 87
(k 7 29 0x9291d2324dc5e8bf19247cb586b13654c558b31ba21e9586aa0e4d44990522230c3748ca46196276a198322224d0d0cb286464ad89b1ba898658cf18e4bc3192b1ae26ea185ea4654c5991310d324618e91291a2494a49411722ac648c34644ec59892a32314be9291d2166618a0a2e276a386ba6a35486a3a858559051ba41ce31430a148c828e32da6d8e7)
(k 8 24 0x13724638c4acab22653c6887d11345c44d7313720c618719922fc2844d9231928384189b1ae44c618bf27a325190c913621c6da1a17e5c8688cb18647c678db1c6828dd1ce20a43c9491714a1d2618650a51864691f0b31f42dd1913b48c20e5c8b30a548cad06d9722b4a112b2fc43c9d8ab1664d44d8c325638c6d86d9170fa6b4a191926a91a6217e2acbd0889191a241c3ea4617e59905106434658c327a38cd713b32410e91888aca43464892a324f5131372161868c8e90b32163a48b867a4a4350f1174ac4ec628c323ea09052468e8e70e937491)))))))))
(br 63
(k 8 39 0x749112864941d9492821944ed2911e26ccb26e53c5c8ab06a9d23446290d20a2f4648b10de374ad86b0af0cb3a4688c526e3744ed0d0cb23c5e8b118c3b87492621c33c9b14a2e40f6474e92ad7b13e29e4dc659662fc0cb534aa9432c29d86aa222e4828bf25251ca795928261894a2e4d432c9e8ad1a241c5f9852e25249a8a51922e48693746445d6713120a13224ccb14333c59a5615630d230d121a23295aa639c2223183b17a56c839250b348c9588f2326b851c5ca624dc8692b17e24a2fd3527a314a18d723239d1309aa321aa929290b9534678c325e4ec4a4e90cb474918bd1ba858e313127648c318c323215e9a88696638cdb)
(br 87
(k 8 30 0x928e92e25949e9490e91aa8e88eace1ae3b89f12524c5c9371252ac4c50d159222618e70559d24346b8cf1862fd290c929e8c83587390d25226c7b2cc29c9da2e1364a48c8e74ac2562644690d4ec6b8cf2be30c6ea0a18a4ac8c9254d44148692b2325ec6e9072d6a9859867a4a2e44c4ab1ba918c484da3a354648a72a653c8686a91a314749430ab464688e744c5342da92a9e29e8c8d70cb4445b5052762f44a4e91864750b1c627a494a791918638cdb)
(br 99
(br 96
(k 6 19 0x7396b25242c42cab246344748929722946b93b21a4148885c86ba0a658a79b638c4ec5995322235c35d6b09b42c918db15638cc3)
(br 72
(k 8 22 0x11a988c32523244c8bf1ae2ac5288c8e924a9e89e89491a39d130952c42cc9e8892da5c8a78d52163a45c8e71b6344ad10b1b630c7197a18644c6da1a24642c4c8e922e30c71a3a1aa534889592262642e93d1d24ec8292514d27a5c89e9ae19644ca796b1d22e4738db1a2568558db18638cbd0c32264c46da1a0cb42c7491718648c71a3a218dd0cb2463a486883a3225626c7392344c44465a862462e48e93b1ba30d0b1c61866d88992b0b34d4af9231962463a4b70d130c30cdb12b45c32c61a8638c4945c91d22e4ec618dd42c26c4f8e717a42c6d98a03b2624a2528c93d2222f48e85e94d23a9a889a1a36c2e4568a120a23c738bf26c32c5c8d115a264a79171d236c2ccc317a5b8738bd1b64c4c514114132c5589924644c5394f09930c7191a37575)
(k 8 23 0x4649188c93b30c6e90d12b56c17261ada314264558e92628985b8a7a0a354cb1171866d8e30b92464d46793b23a37461a160c34ec7490d24a186a19192b624a4d8c50d6136434949191ce48d131110a54146a99629e30cdb1c617235c8c9352764746e8c342c1311f24a4c4958db1863742dd2316644c48c6d9131aa2fc6ea6a1b644d190e7196a18e311924a4d49d91d1ba30d0b10c4c448cad27630c898a1ac25ac268b92520db4454d13141c5547d08d4142043ea4a0a541c628e34742cc6d9134344ac558c34f4474619aa23a748629131d238c6197a375b1)))
(br 45
(br 96
(k 6 16 0x1413a4678bf14e264688d7222414738959132862cc538c932c5b49e91917a474a68ab21a32c6a9861ae44c688629964645b8bf16645d251c622e30cdb)
(br 60
(k 7 17 0x10725632c6a9131d22228c85e919494718469b611935c738c342c6e87490b1664651d11124a3546d8bd1ba38d350d51862049283a87d2e42ccad1d22f48e8dd2dc45c30d1d1c6434738db1ba628598ab2162329590d2861ae8985597e29c2cc558d714a44c4c99614a8b8e714f36c718558cb0ab5348588d23a3545e8e330c2b)
(k 8 23 0x35c6795317244c7393b1d21ce8e8ad2464146d8e30ab17a4744989f186858a18d520e2ad0d17d15a2f44453711e3445c90521a39c718bf26c6e8444ad162324738db17a3747191a30a41488931156534528cf11a4744ec7492314a94865a0e20e36c8b90b3545e96e1b623c8e8811724346e98a22632c33d0b21a4ec6188594a2926d82b52548c48c6d9614f42cd1d1c611a748869111114c4468e327aa186d9612a642c2b881172628648cf19636c6b9051c62fd0710b1ce30c918db1c6a689591317e2cc6d94318638cbd1bad88898cb2864645f9051ce2a66188e8cf13e39c6e8c342c294d10c31ce8b873a461ae4bca194d1aa375351c636c2ac464b92c24d43a5112764146d8c30e927648d290db3545e96e1b64c4a68b91024f4868dd31575)))
(br 27
(br 96
(k 7 19 0x1050bf234cb25235c9591918a2dc73895a2e22e32cc309b27c44c738b70d130cafaa61722ac61a4622639c528d711930c50d3b11e3746aa6a17a50c888cf2324747393b1863546e8e942c718418b313616e6189ba7633cdb)
(br 90
(k 7 19 0x2dc828cf22e324738d51192944148c90d2da618618b954c30cbd1ba1668e8a189315632c748e744c35c4952923254c6a8e91ba858888599d243495865a0a21c5f91d1ce1ae4bc6a8b91962f4c30ab186a98678d71963a473a261962ac61887286354748dd13e858561d239c6a9111114ec8286ba1a27c8b88890d232618389230b730d530b3474474749191a239d131192523a45c8ad1aa3750b5d4718db)
(k 8 24 0x55a4620a958e91b622298865a5222247474b122569b894a261d26e90d10d1b630c9898a38c45c888c31ce38d430c312b3146892917a44c5f8dd1c69a88992b1b639c86a322324949a93b1d230c8e8dd42c2046a8cb17245cad9292561945988f0b32ac30d5f1ba25245c958dd23a9184d888a764ad351254342ac61aa61aa35c678cb1ce8986a93b1862b4db1c614d2ac7488713e30c8e8dd42c2b067a4a2cc9896520e2168893b24630c7489a9b62da828859131b6324618c52f42ac659112a64146da9a1a24947491922650c62a7a1862cc4c95314e31474917474718838ad2623546da1a1d26e8505112624a4a19131294649e8e91053442f49eaf2246534748bd45c5f49e8ab4944a48c8db1ce4ecad1c61294c4a68b111241c59a1a1862cc538e922e4d45e8e34743a4dd5d491)))
(br 96
(k 6 21 0xcb4ec26d0d1864bc6a9172464d423a898cb494a18b31d214332d110c3464628e70b31865b84d92b1962ac6194725e27c9d9431aa37474a1638c10e6184da4a264db)
(br 90
(k 8 26 0x1865b9232622acc496d24a434a992b26a2cc629190cf256a186197a37426d1d04399e56c5989b17235c73a262b648c688a518654c8c93b2863a46ea160c344450d0b1d24349584992b136898e70d723a41c959132622cc6789d986658561561ae6591d2ce33c374b729e1dc48d3112b45c4f84eccb30c35c618d52e4738bf0e72cc1ae658e713ea18598e913639c9891944d930b310530c748dd21a1868e9190bf19e39c6ba261364ad4311d23230c628b72866582e5252322b4a18e91aa3750b5d4718db)
(br 60
(k 8 18 0x678d116e42c8b94f17e294738db08c99644c7490d16636c7397238c4149293121a4649e9ae13b4446d91d18a464858b317a38cc30e937442c2acd716644c358bf10b4ac44c9b09b3441661dcb90cf35c8684d9a244ccb0bf45c7386b90b29e59c8b8d511f48c5f8b330c7184c8c322e6d85631e59c8b898a5648c314c326a2cc8c88b89936c4d4889a2246928628db2324bc738d70a64755b16d18a4c46b91914e39d1312b276a18e30cb19e2e4738c316e3a48e8dd42d93)
(k 8 26 0x2522e48e8d5232216888c516e1427488d19237424a8997e17e8689a9a21568285b911216618e70558c516e318990a626c50c7b15a2e467861ace19e8985ba0e17c418648ee22659885a562fccb1c622e1bc679b621644c4d8e90d52fc30d050c3434738648a121a314898ad0ee2e45992b17e6585b8bf1aa44c8c8b321a4147390615a4748890d23230c2b5231662dc224e9132558e30c336c36c7492325638d170e9375b108ba8626c5051d1ce41474911113186918e30c336c32c4bcdb1a24947491716623ca196e222324738db1868c8888bd1022844c89b91a324898e71ba6285591d2323a4738d51ba30d0b5d454c68c618c648c8b96726a4ac599191171326d8529a225692859855a5636c3b8cb62c4acbc93d107504689250a6ad86b91d21a46473a262564ed431c614335c8e8d52763a46e8c342d93)))))))))))))),
(br 139
(br 101
(br 110
(br 136
(k 7 23 0x16e4fc0b61146687952cb4a6e2c44f55d14749c2dd3130a1323986294e03ba625295e1b42c449d3125450ca585ba9a28657cb7a7a458a1ab2232314b59872f657ca794308f5d49386d12a5bcb48ca1162747505ba7a26e4a96a2de4f49f8cd18a49d2d)
(k 8 32 0x13f204b296f342634c89812c2528a6b0e26eba86d0f252427249d2928e5788c8f622c2bca712924c254a108f1942942349488c88eae84655d0fa1b43288a2ba3892324e1549f9492c44a4c10ea2525b4af8a927e5349e92318a96857ab209f1625497527249c308588aa1cc9686d0b122c162528af1942b86294e0e6498294a7126c786288a1624e4a197514e27d790b11d4204cd0af1623885794218a60a3a07d0a4ab65485497122c4fc5789d2b69489ea9a0e63c88e8625bc1169489d1521e4b799524e48c8111213f4a5612943343c98a0ca3085896f1125644e9611d45952d1710752c4711425b8314a51524b42dd751125844a9591624c84e4a715242829d1912a164ad94727e3143195924e534369230c2304968751322a4b5))
(br 142
(br 106
(br 82
(k 7 23 0x2c45994d18a8c858a525748a8cd2422124886d14309619c598c629ead85586f2a42d233a1616c0be50d3d34c23c730d349c328c291924e4b83b83ba862162a4a1a9e52c5089fad22d2ad9272662723146992924e5a48ca7a24e11e3b88ca7a4cc55969534af)
(k 8 33 0x19127e53c14f2be85a6256c4fc5325e2629b9812f24cc4fd8f0ea52c145252121a4908ba12e9c84fca79575ac6506389f145290975344842e8721392d642d31098a9e9f9572964cc53c85a6e15e9085794f6a45a49b8b32d64cc9c97165c262b994b2b64cc949971c42ba5353125263c4b95729629c9995b614328de0ab4c4598a70e244850d152ae2d29f96206f3145f4af162968a194f0a9494a113729e50c98a8205783798ab883788a30a5cafa2c53d0988939431ecaf13e644c094118a2243a8851628c8284ab8694f442c42d3f3269c87321212eb497713d5344bc93a4a2b62fac0a8227a478b4899a72b58638974dc5cc47909282a7848a5a139302504a78b134e5f48595e1a4448c546481))
(br 102
(k 8 25 0x14f10225c498408e661cb71324b4428234731542f81dcb72ccbb89988aa165789294216e3184dcb71c41414944b84d0ea5c92d2a4af88a8af49c24c2946709661c938850aa2cc2345c95e2644b4578a916c8498a15e23427c259ab0ca29a9994b27e0da5796e16e49927127284428a19660752dc3292714268853d250654544b88109649c57899081134ca875089314a931c2e20529e91a684294650e214a9884090a264234751314b42a541142129505250993449d05b8c51320be4098e15c3785b8e61724f4509591a24f8398ee1ec13c3388d23c0ea5b9251261dc3997725c2dc57c971c4204528a118e4ccaf0c0a864cc1cc428932fe59c4b8b314f50d3112565c9093709f3450b09d27e5dcca84e98a27c57859a5a18e3d81949d25a4b8529872624fd252a4ab)
(br 98
(k 8 25 0x14a29c9103e93e4e82049d2ac4e4552961228a8890892640ea204938ce34c5388924c13a698c61940c44c90614a14a6082f9222642b8b60ce5985c8c20ee2048f0930ee11a4f8d30a71f48505c95627e1dc8324e4b4699521321521dc8a8c1294538930932e429c408850c22648d22c2e42444090929429c8b302504598832dc262538c11521524990925a16c5b89e8b7234418650a92242e45b9660d22cd191566380c24f85b13a216548b30c61f448afa2623b9830b32520b3274770ca1bc1f08109f234948652e453c3b96e3060ee2057309618c328b70ec55c294448811524b48ab06d38558b90ee60c2052923c23cbc9162b6998464a784314f5745486525a4bd5b2860ab50d3311e63808d102a7afa49c999571668588318e274459732962e42f085871224408632e61dc5c86506f1f4174a913a23c258ae29caf)
(br 82
(br 148
(k 8 22 0x15602f2bc56c5315b344b713d4c415e9e8d160c2348b0538af10cd30478b712e154488475b429cd30b727c3184ea96358b30b714e60c770d36440cecb8af0b734c4b8ca1a6498454c115734c5994d2d62bd2704e9754f43b8b949452c9fa6613e2bc9995b3021045089118226e409390ca15e599210733444dc9f92e34a5cd5709d4943052742c13a2cd770b356cb6840aae19c98858ae64bcde82fb5634c52cc114d2bc5744b15b5fc4dc2754b53c6152715b4cd19)
(br 147
(k 5 11 0x8a99727229c478538b493e14e4b93314223d3d2162bc8c925)
(br 155
(k 7 18 0x9f0552ac6886313a27216c4f9212dc42c6d17725c21419c8d2e442c5086f2cc53cc109d12e13a5c88c9562622c448881172484d58970564ccb730e54835823cb10dc8b0b750c2dcd311918b12ca18d329c2a4459212620d62a4a18672c4508458de60c4983b92e24252cb394f67c2849e9312e4464508989563457719f11e538a18a734c73)
(br 79
(k 6 23 0x1dc4b90b16e20c0815f43d0d624cad94b013c5f4e4319593261acad94b11a2e41b89320c53ca903211a4288588d0fa2a45b8930d64b85c8af5dc9d10b1bc152288b145442ca1)
(k 8 31 0xa48d623c4cc9e93f0a611a8a8908ca56c62d432e45dd910aa18c6982ac194d1116204b98b10656440ca689731621b94b091102b895f31e2cd8b2dc5d44e8d311660cd38d112622a9f8b1182a78468af9a65382acc8b1656d2502ccab214458910e625ca10b30912748588f4640974f440943322284ac949212c5925106216328892320fc3687b12622c2394f1622cc2a85c91e34c318be2bc29c2088113113153c64d3d296214848d32ac2a46d09894e42cd10770a72ac9712116b16b356a194b13d56c5495661c848538be5dc6b0ab0972dd3f15b16529d2f13130211c31836a162dd250a9262c181450b12e29d150a924c27e2bc848a7126a78689192749292f23c29c8b05b9562bc2ac8f2cc25c3e8af22a24c3b863216608cf898b165dc9295929e22c288a79772a467d7108b34c4f4c12e57d)))))
(k 7 20 0x5a41ea6292971091344608a10911852dc750b727c166929620af2dc8d1251a6564244b70721c4468928e625c2c4a90d11543a9272422e8928ab29e55c8c92d10668c4886b24234c4690225a4650916b2144945997d1560ca25cb711e49c908a9212214930d3050a4a34d8527a234609710b7114908710972a425caf0b127cb9)))))
(br 138
(br 102
(k 8 20 0x172224224d514d1aa3b850d59194564ab1652b2c28a199128e42c3a8711422345298127e5e49c8d553c48c909c11566142288916a2cc5649114249c5292f1aa9e855899302a48be96924e29e88885ab230eb7ae229e242939751491dcc48b69755c4bd8a498a42c88a520a3aaeb98b724e5fca192f2664442093f2b62b635485885aca0b35c4d2a524e54f1295244cca3a7a2e229e2ad6927a6155914f28e4e446975292594b68c530a4f52d0c722531)
(br 147
(k 8 25 0x14d07927c638af2e4654d08a78bea8e988693126a8534a511a20cb689f1264445b8c72ae28e9888910a908a7ae21a64c49989314e31c17d264628913543c9331720ee5289f2bc96a7a30425d590852c41823b85314a25c5384f912172329711325bc95060ab242cca97131652cc48b15242245c96a0a913d2fa5b57115d49420d8925a3145b94912a2c2ac8b912f534af0d5142314911490599624954761c2645c8f228e29e98a22478988989612bc292469a614e488a4a6611a328b9aae08d312a48d551c2452d25e29e4b4c112353529)
(br 152
(k 8 26 0x1bc4c89f84f85592f10b5c41e95d27e579771dc2e45495d53cd50af5946943057d2541a65c9262fa5b85954728611aa795d1661e5110b695e1446289310a2dc6081c4c5122152888b7182468791740512e44c8752ea4ccab9a930a584149a52d2214d50f24459d04a8ee588469290de1e4548c71325f4d295b0da2dcb68b910a27e88b1a0af16e4457d1522c4b48821aa5c4b688534a24c608b11a62dc2e4999a52864bc608b12353d2b21a623c428b118250c948830298478ee85857b1e4842e5bb1062884a41ccd3172ae8a7166694290d51612d22443986716e858c125c23c574776a4216289561565846283e9723c823c7728e22c1dc1ac5b354c696518f3765cd1114f1f42e4950953041dcb10a48ee9091a0d51f450ca78b126655ca4aba5648896910444418ab99335c4609a524234c3ca7a5282a4d51591aa2e6b595e1f4608b11662dd2d055a2231c18a289aa1565c4951111a46086a93256489)
(k 7 20 0x4f8a542c484a90e22526980d24a8ab53c2a4a516e578445292642c4851113141624aa5a16b0b9304968b12e252cb29395249191a11a23c389612e26a82c4b710a4bcbb8d32da624be96118e264628b49aa304909714f427a4a444442cd510a9285792a1dcb889498216e91a9e1cc9102dd2544489))))
(br 146
(br 102
(br 147
(k 6 15 0xd51265bc9694d504354a396b126524a12b234425ca384baf28883c8d230e5a8b494935a4c888a6230e2bca5)
(br 167
(k 8 21 0x1411724a4664c52ea4c45a4a512924442cd105495e888548b6a829f83d90b154156c5a8615e1e44f888a7e5d4c705495e6a84c8449023549b8b34b42949487b18e1a442859a161cc5787d0ab2e41bc890ab15e1e4d50a525a498448aa28824c47956274529290f2328a68af2165a84e82944eaba13a2e56912915e9888f1e4a09390a091110239aea38644844a5a14a328bda7e48c5bc4096622227c688810da224ac9410861cc1a45527e2bd4b16a5b8578731692b25488f1224f4a1)
(k 7 26 0x1311430994c4ca9592965258b1261aa4f8c2a822e663844a6e18e688470ac87728e1ad8b2dc6654d06896e1ec4b89313e615111ab15e4fc9189329a27d3d05b83ba165797226e4bd6f0ab040a820d26890b0791dcb70f64bc5244c84b8ee548b69aa3986a85ab160ee578c617525c0c6c291118e1e4478532bc6888927a2d45f05494b2948893f137534a086314d2824fcd527abb82dd752622625787927e948295971122d43c8445315ccc5)))
(br 147
(k 7 22 0x9f0a6898a165c87316a2cc5b8a728e5cc58897ade2bcd398b2944c8a698e62424c4f8995044c4978c494d51c9e8ae8a550c284c0a3227a2d44c4d34e4484a394325e2c448890a32a584c5471122945acb396f535511310af4f541354664262528695cca794312213abe85292a13e698af25a31d59)
(br 90
(k 5 13 0x8888b23c194972e44c8598d33824b44e8890fa6a8a7162484688b7)
(br 66
(k 5 16 0xab13e528a11022c4329192820b923c4891953c4b8c727a1f439895)
(br 158
(k 5 15 0x2042acb71322324e9510d534c5448896f1a64e43c8992ee354c50b950468a9e18a91897)
(k 8 31 0x888d50ee4a45587d1a62ba4fd4d0a57043145b8d3694535690a50d550c295391125050b0a113f34c204c50ab4449d029e2ead21449494a12e3a84e8da29ed48558aa17c398b4b0a6543086291209b8a225c579852945588932a185910731a42bc288a91f45a4b10ab0970babe87d29a156c88690e62c444922169295111296949681b51131c0a2ae93f2b65b4a88a7aca6544b85794d32a694cc95f2b615ea894f106604aeae62865cc56d4f16554569252224d50a88af5744e9770da4bc4f8c512e14a4a85291223c574b49230fa1b4449112446392d0c23c86a93f5040f45892922268a6214a2d26a8be8a51162a45b893156262a68a20a9354bc9510a4348812421025445b8f22ba5086993f2a24c4c28ab12ea082acd52c4314588a92721d4488a12425042093a2965bca889d1a620cbb8a50e625d110a92162c4148d313aac8ac911194b9))))))
(br 150
(k 8 33 0x966a85b82624e5472ae5dc379890555343c81622888b13e29d315ac4c50925e28e999aa1665a86296e578934642c53d0ea264a082a4c54442ba848fa266ac855a92036ea3ae65e4cb93d354af0fa5b408d2a4979a52925443e8b71025048896d2bd5b4845b46a85516e56499a5218a4653714948c4a49f849cc553415288a622849787b12e2cc558254939aa848b12b24884e88d09889f144478771492ccb70e611a578971123444445b8732f64243a87b11225ca49911a232894ab2284234b511149c314a08770e6444988972f657c5792a3162dd2113d24e6a82cc62a624bc3d889272654a094924e204ac8d52a4cd)
(br 158
(br 106
(k 8 27 0x464812945c8c2a525bcae8c729e60c15e2d44b86949c5c9832cc4842e94326e4bc7d1191bc20417355cb0a4e594b395d30650cb329a5d49ba8e30a48894aee14ab4852a6656c4493f1210a72ccbb8c511656c558c748c5f415e90a321843e88918a2c44288c8b110649c3e8c713e228b90a5574948aea8214ab48529224cd310a3a624ccad92314a1ac32969142224428911662745589395f1c4318b50e61e4c09752ee53ccd09d1312322ba9394129e9494b127204999512fa50d6d)
(br 88
(k 1 0 0x0)
(br 92
(k 6 18 0x524205850c149c698b50f26285ab2a24e2a8650e613f182948d32a250c14a888b548c545370ca98a4e8b8a72a7857b8a0933148536a5649089b94112e304d694924249c3d92f10a53509)
(k 8 31 0x2dd750f249c63852860429531244234a72964e46085c4a68d327c478b71669388b4a42629495619ab686d3140a513a62827c9f98a66c2a96e2cc3d99a194114aeaca5dca88d32323723c88b12e29d1101e4cd2ba4bc4588914a629770da29c4b9a50b749c314690aa2ccb48a126431541062a62266575192920711062cc9c98a22c3b8a12f6194cb82cc9f9410e2304a6931106629492ea2ba2956d1422182f0cd262a38a71a694888ac214a4a52713257824e9488ca9a628a1027a325583153144452c34d272a25d4918c11a21b44489d2722854f17319ab7b0a1290ca4cc9896e31c389431cc0a693e578630a52dc2bcc70f61c44ba525049b8d115d2de4e43989724e4e89f9820ca2a8a11f4294a0ab219a2baa092f296156999491a2464ac927102534315374242dca689fa52264c491128290849ca09310fa1cc38959116304698a14a48c8a72124284b88d2721a29496113a4643352714e2bcb5))))
(br 98
(k 6 16 0x4644bc9995e52c49d431721f455c20488a9e4bc99888a4e224cd08ca62a8846a92127444ab96f0821b4449612926049f9515b42668894b2b6544b0889232a08615194e4444b5)
(k 8 36 0x2da53ca509551cbc9330aa5942fa294938891a55cc2957711a14a2c4b39732f25dc5588d63cc0a5e5ac0ad470af2fa424c895b2e61845cca92ee326147484b59932bcbaa32224112ad9092e6ab857a4e28e56cc71732c5311732b612a84ada08f30257a824fc11951d734e42729892753c4c48494f28231c7d127162918a8823531484b697913e56ca78532824fc9c972172488216908a924627d3128256c49c5311231c4798d27e4e45f5472f266898a666a82b6979734256f0b59aa4c45a4b794b2b64cc5c941126234b2aee4e53702556d4dca1a222fa2229b884a624bc425272322fa529391d410b574ad8c72344a96d24e2ccd08b1131644509410b2a625cccd32e0774c49f94131ab089394f4645d481242948988b4a22ac849d1911e4fc999412724a44995916e2544248ca6e444b51291292948495916a1c4bb8a913349d49))))))))
(br 115
(k 1 0 0x0)
(br 89
(br 146
(br 117
(k 7 25 0x5b9530d52ac2dca508a504354a916a21c0d5274544a531470541152224a70d549c23c5392615214735440894b125dcc524e2724dc5a8cd112a9b5206254f31466a52294a08a92ee2e693b7616ac286a92e24e504650690c527258cd6977294b499512e604c69272fa5b5190a09273351d0a503594a8e9a213a152524b38632948c91d2bc49c5e49399a4f88e82e9524c82753f13e5b4a08b512a8885b8c52924c49c9890b7504b9)
(br 102
(br 133
(k 7 19 0x3c94125c4395929e46c25dad09717a534c38b9604204a509f15613aa78fe0f26a81dd390e25644e89f06f4c45e8a3a820ca4983792e1aa5a832a420ee4495e077272c98274a4614d692914a53c13837a36298b98ba8862aca598715212e4e96e0fe284488a90ca2f44e8ab0b71e4d1)
(br 147
(k 4 8 0x28e3548e94127a53ca6967)
(br 141
(k 5 14 0x5048e92d0a206a8de5cc3598e548558d22622f8b68e21dc5045a9290ee564af14a0b64f8bd)
(br 85
(k 7 24 0x13d2dc259630b617c1fc8f18a59c5481195314116a4b4b495914244498ab668450462a3a2c6ba98b0b70ac58cbaabe2c691943386a78ac85327c0ca5b95f24658ce385b2ee2a4970b70be5dc3d86b2ca31c6288713e2d4488a10508ba54857c8f294295290a99022ea528bd24657d6f3441264785492e2844389f1dc11e5d43c8fe27423ca90c52be17cc708f59c56c25a8606e10c2f94327c11ec599b31e29e9b8772dd4b)
(k 8 21 0x509692922f44f8b9abe1429e9410c5694c28a9a8610e5b8c9831a862a4528aca7a1bc5b8ca14217a14254a82444488713424c464d5f53c27c2bcb7abe5a83149f17a2dc4b8b1a8668831ca9a864dc2f88f05f57c25c4b06b2dc918578de0fe5a847b6615e2dcc52ee12e2dc948d114a23c5787f086314876ac15e23ca905793e2d4c517a07958ca78a913a2949f8810ee5b84dcb72822d4508491020dcc59770f6354478970be2865785ba523f8548b710a2444a95f18a1ecc70bd2861dcbb8b512e274548af0811222d4c50c71ec3f95f24d4b)))))
(br 92
(k 8 21 0x7916e1164e84594a2546a8a796a15622d1d08889c84b504445510931454f12220cc511512660c62d472b69889f05f1163544a88516a1bc2584594e21c6b0bd0962d45592e2b62d44e8531ec2966285b97a0cabb85d35618a8e845a8629ecd85f10e2384f5812a217aac91d46c1b42724b9a52f45051d16e4a42dc5e93a45415e3c98a0da23ca50af2d42bc9f11d6a42d452ab28582848b2b22445783d10a2745a8650a11625046a9214f45502988b15e2dd4f1062d43289d12e15b53d3f2a442c1dc6a91d162445730790dcb18a5b4e2d41d8a5a9e19cbf94327a12e358a549c3143c8c294f274c7)
(br 90
(k 5 21 0x11e53cd552cac86a94f2223f88713e24c354a7a161422186b0d522cb792926e46c2bc8898a34455897)
(br 85
(k 7 23 0x1ea7a68951242444a68bd08e98a5a4909512b2444a913117aae88b294308478be88f2b216c448991522c51d214474d512a454968988d12324e84645ba722a43092d2442449f12e11d232438970e24f45b92d13a51c539152b2254c7)
(k 8 22 0x528f22a446ca710603ba622c42881dd3129c4394a18a4088310b49c1d8fe13a3148a92213227c528b722a2f43144e8bd1bc259632961ec8f14b26220cd50b194f09621c6a91b2946502751d52c18a8ea36354c7043844a6253c369412a24b48898a1bc288b12b21944e8d50192f48b03c86f24e14749d5309250494a96106988274b719445841a36354638b615b31c07a5284b0be2444c95b25a1e463861152214d128421c970a789d0f2236529532f4158204bd0bd354ae89f13a8e82f46f14a4c84e8c63022a82750b30222c888a52723028d9294c44884186f24e4448c863102154348912b22365292925413a3795212a8a8988a90a229c4489f2222441c4888811224e88f12623a4c5290a0a7a1dca390b2a662ca891120c52459d4b49c2048888e9064c4c70bd1520f4308be94a4b49ca3662837887116254a10d525caf))))))
(br 138
(br 117
(k 4 12 0xb72a6949892ca27c4c8b116a474568d5)
(br 152
(k 8 22 0x17562c17562d5b13f067315ab152558adb0e10e0ce4bace18a6085b1291aa27caf03795e6ac2bca905b61c2a56733e21c7b0892c22a4a394360c1e4c9afe1523157304f8cb98a12aaf95756c5d5691522bc6ec7b15f5cc9ca9e07b56ca7865252356cf8af316cd8314a18f211e4bc3349f11229c4a86294a5844c8b10613543351112e3042946289f2e4ab58c0d65485296e06f1e45291114e628930b75b48b24e12e23a4a47915e2523a8b90af0f4295691322c4314669aa08b2e45788735649ca391e17260a1615f2acc58489751264e51d3062bcbf9732c229e638de91649d2d)
(k 8 32 0x11d023a629221ecb28b50c2c88711e4908a105a98a6243a985695291492ca534b48b52e29c84a4cd2d256d6d1295644e49498e1a44c911162185484669aa1594752f14948c56c62a5a12952c8897f29a59ca78948f621c624931322c4be92f0c5354b798718e51c3392d49c071524c08990ea2a4428612d2484588a11aa8e92f2b22548b10b14d12a5643154930e4b5275842045b8a492d1428e8939626080a14e458a861263552114a30a5b8c51828e9612222165b45ba522b25a8a1a460b715e9493919a23a628a92be27ea18c716257488a9e15e42d272e42bc67ca78af2da444cd116304474b90c11e43345cad213f4e4a78e20fe9780ca9ca3a6289796a19a3143fa462da5852d0af1aa2c2b687949d3d)))
(br 142
(br 106
(k 8 26 0x5091b0870d649cd98770f652c8587f17a12e31ead99a40843a623ac4e4b910b042d434e49e8a1ab6409671325784f5772323aca189910e2b49888e1431435ccc29192049889895a264628ab64446c57a9e24e152b991e0b92049c92721221c3b8adb1611c7588923653c5593129c4649f0cd15e14156c5c9992125a4978a952c2e5372c614356cb795f574314870a9163314ab16d49c2b65c8e227a2e69ba9e4b418ac08ab46421c9ea360ae98a53ca197556cb1837a3222d3104fcb925c4e87930223c21cc523249d0b1d6be85c8872363ad290a90fe424c086d24222c428792d22845789e85f3349384fa8624e8c86294e2c4a5)
(br 98
(br 85
(k 7 25 0x17d0ee0ea5290b0439025343c95325a52ca706712c58d4307f17c418c1112274204c708f26454c4290b0de23c8b0a514e3485297f13921c859ab0ee1fc9309e94a27a498c10c2848a088f18219422c932e44f42ae5c96507a4b44ea9e0f243919302264448a0a1219a52858c7f10e6888498e1162e44989d296424c12dc21c4988f14a274548cd09c8ce1b8668b6b380fe4090e2745e8991411a42052d2122e49f)
(k 8 24 0x1995d2e2c98b91524bcd59812ae4fc22d8b0cd2924dc5e8b70d612c4c9190812954b0c727e2bd3108b21c22c5785793e17c214b942c4646386395e9382d82e8574654e42943d2324243785295213e3095e33e9b86b04794a458578a529c22ca089910e2246089f62c24c4391b31c62cb713d2165fc9c94349c8309f12658c5e8ad96e2445791b4b426e6685f0e20ec5c84e8ce126358d10af1bc24c4893131c294891062ba458988b91222b48f10b21c31c8d87a14b0f49914b1024c44394e262204bd0639024c43b91932a2b44e9092ca1642e4bd1121c4850ad165264610aea1616cc58c725a264bf94349c79))
(br 82
(k 7 26 0x1392dc1dc8110a57c2dd3130a2724492f2ce50c50caf1af5bc2bd3d1393028c89ea4e10aa783c85107a49cb908b2a416e4590e0b94c48c88127c588a112213a46c2ac7f13f16e1431fcb193f52c4f51b0f41fca7ab61221631fc4f87a4642b08f08f2aca913d49c4fc9c9d66880d612c53d0b197112274eb03d19d372dc23c4fa9229e9e8a1098aea46c859632caaf84394f50c5bd8505517c42caf14949ccd)
(br 140
(k 4 9 0xd10de24d651a12143457d087304578eb)
(br 42
(k 6 20 0x11e09099ab28ad2dca483aada20cbb8a10a12bc0e26694910646c85abe2a4938578be19a59c578d13ac1d64290218e4886692710224431c851163045789921c3aca7)
(k 8 34 0x2122148d86f2be24c9887119714e2bcb689f0e2344af9d65e8a1152244438329212e2504dd8d102e134508472ce5fca780ea2144083b194a68894dc4f8a129ec89cd0bd674d486314317cca8adb0a10a9e853d5b16eaf8ce95215623c1563296e1349e88106a0ca228a11c450caf0ad8b8a6e6743d85f15e27c4795f594948eb1432148d84dc971d62f42f94f23627c57a161349ea626681955b0de2aca784889d2dc2744d2be2bc4196d14e638c298209742cb913d49c122174218930de214cd0911e42f9951424b48d9091432045c92711642c578c11622654910b04392d29a5a4308ea4f4a4896aca4c459521142668830ab17c50cb113230a31c329952924f44ca1222c42cc10b710622c20c9724c4dca90b71a22843c88b182489270cd3ac578578eb2f4ad))))))
(br 150
(k 7 24 0xb28ad8aea8e48c499ab0ea13a25440a22628504c55bc2ac970b15243352104c5112eeadabe2c63d85e863a9a2d440821c97355192a205b2222d51919a1aa6295e09b8c5444cd1322c4a915316e4644c4751a22bc608c51624249108498a3046389d1aa2d4574af06925c8b13118a1fcc69792a21843492f2a629ca389f2922c45a8bd27a5bc6aa362629c8524908810b72445a8a792a2846a99a1c43d88b2a25643089723294927)
(br 164
(k 6 22 0x49c9f91b2ea594ac89395e1271022849ba9a54c2dc628bd27c9091b3344f5390a524e26e62a1219a49d2f1272d43d8484cd57c53c93aa216e4a49915250c858b1)
(br 158
(k 8 25 0x66afa584424ba9114dcc5898b5621c16c832ee25c588294bd22c5083588b4842e4b50bd4bc047afaaf8fe50ca995112116cb08c717218c7b1194e44852302944f8d6668af1062d45087b23248cac8972729482f5310bd19a2e52135418a2143892316a5e89904298a889392522442ba6294a2120792ea62a524c42dcbd17748416ca53344a4d50910bb97a84897464ab24e17d5b45796f127286848b72a6584608c708b2e4ba9370af19a2e4c50284cd5b56516215654c60971286444588c726e8c8da96d3546548896553c2b62bc458993b2628d54a40e217c4b99a91857ccd4e4314a19612a25a4508a7132534589392322e4849272454b0cc866a22304c085d2c25444887114e20c53cb93149884194a1fc4c86297a14125e2ac498b513251cc519a54cb288142458884ab24e42bd2114f3551b)
(k 7 20 0x16d504204c7a322dc9194f16224450ca528e4fc08590e6a94b14a84a6e12e2dc2d88b29658c57a522ba465391915642ea9ba2221217d3346acaf119424d51625043c91108719ab28919161722dd294c44a49b93f2165449795d2862a4418b52322bc4588ca7252cc514349c2749489899a2d45089106d2a41e84d0691749389c902484569410ada625e8b9162444eb)))))))
(br 83
(br 117
(k 7 31 0x2bc0a396b2f5313544c52311e1e4529532962054d16e29a9b853531374c486aae226418a92a8224aa486aa421ba5c8a0a4e564588a3a222628a82d40a211623cab0fa928af16aa78832b629e6e98a49c428a112a11a354ba9270fa8a89916227d2915b474314d1)
(br 105
(br 87
(k 4 9 0x9691d28e444408b116a2629e8a5)
(br 141
(k 6 26 0x2e4928949aa2e22724a49b9821cc6a92526214aa997525e4ccc09652be5e454a3a18e30a60861326604b78a90e659c688955a44945ca464848884c51d4b45a89b96742449489)
(br 85
(k 8 22 0x1222e42948ca3a424b79532c26ec608a9a7a0a667d4d0a5224046102608d6a5230a9e95d4744a8b51aa494234b591d4c44c48ea5a2124485c83ba6264caf93d24a2d4528954542c6455a371c2049353c2624888a8be424449330ec0233449894138e24c5896315a254428d50ee2e54f16a31c4b5091ac4f498896a4a9186a822c5d16a5289891a2748c8910b91349083553315a53c2949cb0a57417c13a2a2faab94908b0c557d6513e31c39a3a0ad475790b9444304a6a12098a7a67cb29c73425e4b188d15a49439851474d150c0c50773554f24a5c8569622244e89112a27c4c8d12b22d567)
(br 69
(br 189
(k 8 26 0x6a82e4234529694c440979131079474475254f438e60a324243552d5cc1734e51d282424d78896ed4f0034bc4545f2d627a999970609af204568b524a274494908284412f24e51d2125c4b90b91aa9884395231d4312505284e1045ba861722f8b51cc1a735e4c4a097150cb92de6ec5b953152bf8484999411124b4989290c62f8989212124b5730ab8a6b395f152c585c91d22a163474398c708517cb78b184b5742e5512821382fafe38eab9b314162c474bca124a40f242446889262a18b70ec4bd5372c12c8306b5310414f44a919102504968b9843a4a8e96b0ee24d4f14f1cc47496a125e42e4a918b57c4252f2fe4cc418162864f523)
(k 7 21 0xae9720ac97252a2a2245687f12a31c609570609726292125a25a8484e4c29252925a45f2de58c3b8aba9e2dcb99531528e8122528ad18a1524653147426e8ea52252b288ea5a2868885c96225423a4644192122a2f2545736b45489f1022c4d50b90b94955908e8a62e4c71252d444899898a2a4b49b89ba522c4489651025e4c10a7a629184e4a895753cac8911122b49996512a574ce8b11252d48c8c159d6b))
(k 6 17 0x5c4284b906d4745c5151260a62443493217c122988fe1324a84c95a11a6388a8a90ee588438914644c4d111d2dc29e408a1a4e18c988ad24a13a6894a14349cb5)))))
(br 179
(k 1 0 0x0)
(br 91
(br 85
(k 7 25 0x22cc10498c153d1526e5c8672ea594929232b22465e84b1422644483148891a5948c88923a4845088e982262ad881030450c771e44495b2da444ac89e4e43587f21ca513123a594ad9410fe2844c8890a52047302351d24a0941e9330ada3ab19512a6529230c268814aad8550e6284b49311328e8512ba5344088d1724449111d2de56c889212ba494918812c61cc4493a18a9689996f2d258c5a537242504988610e64b491a1218248cb5)
(k 8 41 0x1cc4e8c5013c9495f2d24cca49391294c4a88912e22c4a09722b43f9212324243751d0c22a44091a4b49283757b3161aca584552923a4642885d212594888ad0c513e5948e94aa78891e4374bd11e0a52e46e86eaca0ec3597113a3982b41375aca513e5042197a1f4e38e648cab9152e22448492d3765ec3f88d2e63148322c22c630408f210e458dd24c09e5c87f0dd24d5b0de1ba5089484543488322c4984f17a1169b8610e60f4a097217224462a4a18c4c8a591e1ac3786293a0fead8a911d1164b4989120ee508dd12c2125e92510e48c969150c627c296a695d1524e45888d2524948a88714a4596a0e62d427a52841a3aa58a910219c1d8910f24b4919a20791720d2164368b521c9688922c5e89d2b2144848670460ec318459ba49c378a12b620cc1))
(k 8 22 0x4647b06a9291ec6f2861e4d18a10bd07b29e266a19aa8486ad4d4dc2a49118a29e9185e9821111624254f2e41e44948312e23435891147444689291622b41229294d29e1ccd50ada5a8c8918928f62644694750c354465092ac2ba629392429ea620b11061cc389722248c9211aa4289887b29a1ac459850fa1723892d1422acba92912a24484ab22365d40faad86a9522e44b8f629e358adad612e4986aa6e162b28418932d646cb1897214458bea8624a3c8a586b13e2644198a097354a11192ac0f64291a8e83549488f2e621491891a96304494791ec508d0afe2624a8630d60d6b585e90612652cc549c4c448846a3a49c1ec6f1821169682bd4f14f24c2f9430ce304ac87356c49c9714306b182a78892842c4499722ad15)))))
(br 117
(k 8 35 0x859024744941842284e9020d64c86291a5841ac5291218a28852a3232e908529392626e89107914a5249095128e53c4488d1224646e95a2e53715311a3748b1dc19ca116a14a5485951d2f424a2ea4799a2a4508b92325443a8b51cc3148e87356c184630a098a2d4ae89922242c8c88d15a558928be344588315251626a84947714a374b890b1122144a9191a23549f2ce0c21166a89516a274568991625648887b1725789896516227c6aa2a1ba4b883)
(br 179
(k 3 3 0x13120c2e4d5)
(br 155
(br 106
(k 6 21 0x1020892042e95d15a12d1d11d25c31cb120cb1863cb998e58d6b12d51c23265c5e9732c2639090c75dc3e8ad1621744f9634c45a8a529e3345c877)
(br 90
(k 5 16 0xa68211062c44594f24a4fc438a5216478dd1a6304b7)
(br 105
(k 6 16 0x14a0ad29a6382949f10224cc10294ad2d2859430a522c9f96329e274b709e94a46c4c9630d662a3a14a534bb89327a304328c50a546c9889511b31d090a913d2944285f12a46c4997225a224ab)
(br 91
(br 59
(k 8 23 0x1163a862d6537453c33468a16484b186b27e18c508474d1222464a8879242224418474892f44e867142558909161525a4a889d2e40fe459ba5283a8449569680b920da51a28e88927e334968dd12636823c4494a16cd59830fe10c6893f2c60432e4478da156438458d6244498498ab14a6683c8b91f42e4a10cd08b2e49d4944e45c94b3041432940b642d4f0963583b3020ac4595610e22d3904694a1189f11218c58c9313d1b4144610a7a3a4b4b189f21264cc102e46b53d4b106374c5)
(k 8 30 0x29424ab199a274a884ea322e44f5090cd4b41fd3f1634c4b094d0ab53c4382951d42c58c3349d12e5440c53f0f209e8486890e4b42944308d6ec5b2e60ec14aa58c623a3343c97525a18c3a86518e2046b12523a3346389f25a18e358632241722589704b94a4743f8a61ac8b0104a5494510c7116344858a917a10e968511566acb995a0f20ca5288b15a2744f8633141a22f4295091723982d99a0ea968632e66ac628da0988ab3661b47317516c3583c89622c10e3a98e2e40d64398a2a69f8c14742f415652a3a154a88a129a244638ac9732e421cc527e9281d462a3a3052d12d10e304a688115671c2389f13d11d5a473424830cd23a2e4dd14d15620c508b91ba0892642290931452c368dd1222e45311d19a8588b12e30493))
(k 7 25 0x965e85490e24c588ab18242408720c5495d2968e8bd08b1263e86d22212c474308ab13e445312c6152a798a2543882f455a1218c9c89729622c4987d0e62545086b162055a3a418bd1422c4baa3215aa78a910a4681265e98a5c82e8c5212a88474ad0ad314388a912a4886286d0e625ccd05f0c51844696917251c4a91117a1cd43)))))
(br 59
(k 8 33 0x4485c98a4244f843142578d31222fa4c414a45972454488a111a398558529725685b15923a314810810d32e48724e23a23a1cc8891928e574a68bd27a424a994a49c489150532525781cc510ad2bcb91250d64581a44694a52ccd0b9116334430b90f23149286f142368144b924d4f1490d61cc45a5a08b23c51c10d0b2e4698cd5cc42c3a89f0b61fc4c9892ca34c424c50b921216298a9e5fcb991958422410c8b2742e4629ba5b8d50d51ec8d897)
(br 71
(k 8 28 0x1523d9192121d46a89d12a2844c8552e646c14b4941d99a4984b08e9264384f8860cd234398692323584f922262a883d8430d65ac8a94949c0a924c3999a234848431c41ec5691524e5c88e856a2a52c8d92527e2446a96209317a2044649c8733548891a2a45c82d92a1268d8a124a578c191608d2bc268950be52c8a93f1aa2444c89f0d6296548469722b4c503446694a0da508e61e42882d82da4a5e8928bd22419a929392a22745e8af2d42524c44ea3a2fa578529728588ea1224a1d45a97b4b41ac388b53143340ec7318a4945a8a10f20e65c85ca1612d1508e97a244849272524c41ccb525a1ac628d14649f89e8a92a65a4a091922254446861126574a692d07f2f42a43f95e4543c8ad16a04354cb28612622e2548549a2234a083b1261c4cd131424454b92ac2043f8a905b2f4dd0ad14a0e65e83c98a0de3287f10b12c1ccaf16a2ac2f4dd22cb7)
(br 47
(k 7 28 0xa391122a5589924663c5fc8eb164fcaf9590c649c4f899b062e44b8474af5ac4744f9160d62ad2505793e2d98e13e424571330af2ac2349109148c318b90b65655b04cd1d2121e4699591726384b15b1ac938e18c615a2ad6b12e2945a90e24c3f90b)
(k 8 33 0x25c45afe304468532ea5948a889142264568910ce2d46285c95e22a21cab0c108b4c4c585e18c4545e93f1123143c8b51262842e4af0ce16c4b82f1823682b4b92a422abf8c138e2b48893923251c90aa60b9454a096d15a2d48c921152b082951d2962d4629a211d0d13153d0ea48c5aa122fe9385789992716e13c0bc731ace197b01949316c6bd272a23042ba9615e4c48b04695e49c3984f24409ebf8f608908922a178a112a1ecaf15a5fc05c91212212474c7923354354aeb6e264ab0bd15e1ecb931c1ec4986390b6cc2e4dd10e354470454c50892f4338b515a5583b0b62c43186d24242c9386b1a23f818a2c2858d104618c2386b05c4c83980e0d6adb2e0ac1d81b0ae24c3d8cba4e2ac3f8870b64f822ca98ad2dc2b84f0ce6ece39471263049397b0fe2bc02e578a522a24c7b13e11cd3)))))))))))
(br 144
(br 110
(k 1 0 0x0)
(br 106
(br 181
(br 101
(k 8 27 0x9889888998e49cbda8e48c94941065474a684b8a90ab2be6388158451c5452731e5fccb9632be4e48595b1164749488125a44ca0829a46aa89888b14e494cf0a9091a4e31ca093b09751c3f8ca0ca968b099e19e9288a94e535430c485329ab09292824749f2ae1315cc9f9271d69b8a3893a2a5fc494a6a862c2af88b2ae5e4265232ca123585391474b484867a82132544ab94342c4b4a6a3a2629f8b0a522629b89382bd552a21f48a8bb1725749288b13e59531226172918aa95742c848a8a7e28ea69291614dd730a90be5589285588d0fa2145d8b914a334aea624e4bc91513124e8589f23a23a458538d31165d4c58791bc84867a8222a918be9632c29f863a52c28ee29a4fca889511514c9689fa4a42c4c9412ae4dd1f08128e11a678830f24244f85f0ba284c08930afafa7044f8a930669ca50af45451c6f1732129288aa264dc22cb51092ac85857a823ad19)
(br 83
(k 8 31 0x1161164a88a9022648e89f10a2a43983d25a5d91b0aa045a625799e2368986392612a1bc7108986b31c8e90628e49c499292822143e89d0aa50c4591323a438418bb12e5c83187711649c7f0c714b22c5ed132341ac8393725a46c8e91358c0835348f99e48c5291526e474938bb1729d84184f8e62e44587f0c74eca10b914a5a8254bb2ac22c494989232ec969391715e4b29291074dc4a85cab617249d4713146c4744651525a2bc2aa761160da5c95a1252e4ab04f9374ecb513b11649c5699e0d646c9298e698e70bb152464a985799e49ceb)
(br 131
(k 8 26 0xa908ea824a49f94d28e5ec5e90911e57951262143116468a92f657c3b87f2320b63e88f2b456c8708f49c5285789629a49cb913f11651c2bccf09649cd315f29633ccd0730fa3341c84b10224c528991ac758e70951512945e8ad11d172544792b627c1168e96524651c698e2464668e71d612d2625788b27e474bf82e97a52c9b8cd2460c64b89892326e474a510a29a4f9270e21a65c8e742422c7395215a152968d32ca28e5eca59510964fc8f22a1f423d1d1511c448c9f264bb0bb11e2f449c9f19a20c509632262bcb5)
(k 7 25 0x1310fa474af276424548ab0ad93f424988cd23a454928a911d2843898e23a212569a615e4ecb916a39c4b4988cd2521a64c51d15b0eea186994358459452a7612e50c8d07749c8c8eb4dc2f42bc1e4952761bc1c4b91525d88d1062848c83e95a29a968c2ac62ac2eceb1252d473a3e15e25a569a923a1168a98524a4244547d17a1b498863961123554952e624a425191675ec4541accf49c4948497215e528b3abe22a478eb16a39d13))))
(br 145
(br 132
(k 8 30 0x18d0e719e31cb19572ce46d4729632ce89b92b64b45bd1d35a4bcd083987f16f49cb1a9a2e6584659752fac486382d54d3222642891d29cbea764fc5543f8770c6234be9772c644d4104a8bb50cab9771962b49d9ad0fa2e45e99d25e58cb395b27e61431d1d2ea5f4d0851296bc85a9551566445c94111a1946587719e2aabeaa216a2a2aa94d5940dea685531a1b45c91d28214e2b54311a2d49699334c2f42f4b512e2e4176539a639c27c538d326222cc705f286cd8638d30bd22c5c8b562c19ea8a960fe296a896629666cbd95549d07)
(k 8 26 0x4f96a22ccf89718ea68a5a0e5e4ad93f2ca4b422cbc93b2962f45a93f1791ce2f4991152a5130cb33432ceb1134a4196a68eb25a44c63a622861dca6a721152be5bca720e52c9f8b325a44d1d11d08e8a50de25cce9671565388d654759311ce34c6584f95117a9384f93231cada7a17b2262a4b517a68cad8ab25a5d48d93f15a1dc398bb0a522c2f4cf0b9474738c715b34ca893155413ead9551724fcbd8cd1071a6b38adb1259434ca911a4ec418ad8c5af649d131d613a2b64ec3b3025bc2a88d17a1a69e889aaa69c56d4716f63444d2d1b55345bd2712d334534eb296a1849d4d54541))
(br 163
(br 89
(br 132
(k 7 22 0x2321021029297a0c2968348aa1765288718e2f69384095b3349b83f91917a42c63a8626426406c9d19a19a3b84e902214710aa8e22042a9720792161894d13b20c638970de69cad14106f1ce5d94b12e232b286d2a21541dc8719e10252885057a16668710ad2645f4ae97244c44d27127286282569072265949d8bd69c4715310e2320e225a5a1fc1a88512549c54c9dac211e5288396133442cad1252e4b5)
(k 8 28 0x472ca59cb995b20e15249cbb9672b6624759075049792926e58c2a93b1410cb49d3d2ea2829689daa24e49883f850a4e4dc9c8b88eb4f49498907f5e43ac5514358c4f56528246c2e4438551d658c8d85d19654898aa22769694e01d29c49d3d4542aa5e93125a1a44291515a226438a5464232578ad8de2ac438972962ec154b92ce3ac8393d5348582a43f95e0de4f4cd0bb3ac2f49e932132bb8b90bb2a22746586917a27a5c8a190e33432ceb29a9386255d13a4e4a19311425543089917a8981965293a5345e92d3028c8578bd19a4e42bca51725e4ae9672b60a6c2a1692846462d3d11e9d95338e4b4aa8c8a9615e1ed2513d56cb39370af276898a19720af1ec2b1272866685389d0a715e529372861bc5c89932c44cab089a328d84397615a49452955544276a689b99a2b4969520fe21c970cd23285850d1341cb5))
(br 90
(k 5 18 0xca4ecaa87d0be2b48c94310e2ce2e4468ad44c938830b929c838939a64f457909)
(br 99
(k 7 24 0xad855a62538831262649d8cf10e2b4509391522864c4cd056a126985384b156578c3a2a52c8d92707307d17a2b49d9371568c88a85b50c495310cf22a9389891e8993f04655b21225ca18ab29c9c88c8e629646c771a621c938cd1ec4b49e89daba2744a8cd2f215e44d3f28249c61c6692753450c9392e2eccb)
(br 94
(k 7 25 0x3d82bd0714d25c9f9511194c4399532ee4f44fceb0eb1c429ca92ec41875a161264696327627a5cc89a4e12a6685393a2e424a5c927089932569091254644e88983989907b2344a8932bc1388489e2128d85497221456c970a924e7594e12e9f89b8a90a624cbb33c29a8c95d19a2e45787595a504ab)
(br 84
(k 7 25 0xaf1131bd2515656c43892a3e19675937106156478d30d32364fcbb09d19a4c8a6a325845688d8bb30a56c8c8d312e5dc4193729a3ad55099172335150454b49d84ca6239c2546794141c13a534af20e4b44949684b8cf20ebda620da4985795a15e5d8988b921c2bca11061966991b04f12a44c5d9794ec738988553aca7)
(k 8 25 0x21232c3f93b13223c4f4b188313b24e284d32962124c91b196538a6a0e3ac08a5c99a39c9689d0758658ca1d81d93b29c89961216106a98a994d2269388a90909d49c32cbb1d61fc4c8a11dc32c3b83f976478aa92527a47d3f0bda762169390934c34c50ccf1d68395e196214469412ee5e4ad96720e21c13a67a124dc455131261964193b09e1f447a3205313f23256c49d4d2ce5788313a4c457ca712612e334ab04c95e1d99654c29c8c9412f63349385323634c3d99e19e5692d053a9a9d9090a741c32ceb1ce14d2324b43b93b2bc6693117214d1e4a510e29c09ca98810e213c5c97719a3ac970712ac68d3f1ce2b653459d3124a1b4528cf1722129b883aee46ca993f27247c65836a7649cd30eb15e5e48c9092aa50d0b2ec95))))))
(br 190
(br 55
(k 8 29 0x11529a0faad85f25a5944c53f1312e4399072a255c8d9792a612f15732d4d2aa2344953f14b41c2bc9d0b92b432d2d12f46c54473424424cd1252d44c58b10916a25e166a69890fa9295149c47c8c8cb4e447ceb09fa6234c938aaaa24c857c59d2f56c8a898a4a296a99571514645a92d30e109464af85f5bcbc9652364e456d1f1393aca70b52a69e8989274dc41c5555d2124dc9690b4744e49295f44c46459d272b620e6988ea363346591f14b15356d131073ad41)
(br 46
(k 8 25 0x4bca518e335151d657d2726e42450d2d15d5dc2b4b0a760a923eae92d4c428692a164fc42d39161272684989090a94944554b26e42d65034c590ad14e548790c22e4848bc8b91f55d27e42d1d0a5a4a19e9d91524e4e45c94323a655d11a154424e614989796e48ea7a1272d4226458528fa3345e89d574455791151e45c9192a216a2953d2122557112d0654746687d21223461d2712547c8c90b0eb4e4575150aea3ab893f0b94f48103b99d0fa2b669a3a4944752711d1a62f2d392731a47cad069a3a9f89baca2b68c9511d623a2e53d0b923541)
(br 73
(br 160
(k 7 29 0x9f2f463a8621cb31525444687d1a632c53849d3d6348c9091ce2865552f15b64c5549ea6e24eb381fcb319a4248c8e713d32dc118527ad38574b325a2545794d0c74647388d1a6bb9251270b356d130c097a226568b915226e4e88d1432aa49c9ea3a33450c684ad26e4640c892a9a3085c996678a1853a3a54456cd317a2a452d2741c49ceb)
(br 151
(k 8 24 0x12521255431c658b90cb22c838cd11914d0e50935ad086583924a5a8a194d02425c658fa55c56c84a6e26e0e565098b421f53913716ab0856898872474738ab25a29a5a96127221c93846a2a5388ca7622a52c50d5b15b584b293b0772c233537127424ab9320ad29c5a8cb29a4b43e8b9544684ad9572321f4928eb272424a894b22abc82aaa1a3a2baa693b1d62ba9893915d45441cb514d4245348489d464475375c41725546596150c6697724e61c49d2511d4dc758b9a764248c95702e525424668eb5344950b1194e481)
(k 7 24 0x6584698e39c4ed570ee19669898a962fea896709513293aba16644c6596a11d50c98a72152544a691e15a4ec2b4b52f246c50d1d29c194b391d424aa85550942c276ad9431668c8c38b8a6223a96a0e16a29a454b32623acb39072b64e48ea7a0792de9386516a2aa9c9791321d69e92d22646d251a10a52648488d24e464538aea622d4c385cd1d5c49c9512aa4953705793714a9d91330a46c759073424e4929152aa52d65)))
(br 64
(k 8 25 0x12f1964543e93b0bb4b42886785797634c4dccb12a2c25cd3b11a0fa668eb17a22a89856c9912a968899372f64ed2711547d5d04e9131d68ea7223e3347592d5344553d06856f0eea18d32f61768f93719656c41c668a21969e8418e713a2544b9791f420e4c9976f4624598da1522bc4eb0a27a2e48d5042f420a3207750d0b07d28616697897aaa4dc9f93918e1fc49cbd27a14a2e45e8950fa31d4d0af2a447d0b25a928464929272ce9788ca1624a3b8d32fe24ea591b23a20cba98527644c25e8393b5849f8d0af224e9b857aaa11956d4142408d1ecb911656c25d1d25a4648d87d0458b325ccb09731c33c511092644a84e9d61d649cbb1091fc49c3e8a69d64249697a23a29a7595212e5bc8e88cab623abc91b4bc2128c93725a4f4d3a7613741cb087723e4649695527a212a09a639ca7)
(k 7 21 0x458938a199a4dc9d96a1944a85115a4743e80faad93150c50d272e62e69b8738d311a5853b2965448f96513b1661525d8b914e8a8d3897a4e5449d96aae829d3b4f44c45745930e116c68a95344ed3f0b31432d50b08f09f32c1b4988652cc0e4950b3065254991274f41944193f272554758951324dca9965232548b94942aa22d0b2a20b28c8a8a4e29ac483c9314ec54d1326e0ee8e84595126509)))))
(br 199
(br 55
(k 7 32 0x29c929151a649c0c7464aa86b346604af92530ead96716722a61ca8ae621c6697553430e989274e4418eb25a2cea98ad8eb41cc4865a7e4f46249ea6e2b657cc59372f63ad1f15118e9491b12524e464969372e21fcaf8cb2628985ed5d2be41c32cd327a49c9b9094744c50b)
(br 64
(k 8 20 0xfa19e1fc464bb0af56c22d6f18e6586b0eb15b2ed0702651d25aa194b11a2742bd8b2ee10e9d865b2a4257911d17654c5296f24e4551306799656c8c94d17641ca90a914a9b91f1090a134c3591f10933c858b98834947397211f5349e89d2f431c5e44b5092ec46869a4e21225c529154648f9131ce2862bca599e24e4dc8991d32c4e4eb0ada9a5745c8cb23e4dc8e86797a9d8af88aae24b48c95b12e41caa94d23a9e8ad8eb2264b45c857a7a39c9c92f494a7)
(br 73
(k 8 31 0x57c9d89395f27c6385c8970a691a2b43489d9a66784ba5e32c758e729c32c2a45ea864b450b1213e14e9d96a14e196638bd2645744eca716a5dc558eb24a32c8304252f5345a9853265ccd69512ea6849892722a2b6aa8a1abe2642d56331255c9e98732a8391b15d25a4c5371071ce34c6386994e624af8aaaf61fc4ed271431dc575151432b652ca687f24e2bc5da7230a658aa9374c455d3d4745544ec41d43574af8aea622d48488d2324949396144c58cad94b1422b4ba8eb1a63344c95126e6244191b22657c9eaca1a624e4753d11d41c75863a262aac39514a432d0b)
(k 7 23 0x19615e50d4d1d615e698850fe6b4b28698849315348a9760cf4945d09d85794eaf85b0b94243e99323415e4a93224a574ab06d24a1445d95212742419e57a4a6689d0a90fe2645393f2624dc9c9852aa5bc8595b0cb61d1d13b4f429c1fd0919a5a84645c8992524595a1962ba1163c9762d429ca12623ac8e91b19a2b4084938539765c8429524f8e7))))
(br 82
(br 217
(k 8 32 0x690651274f55d2b69d89eabe6649b9390b55444f45114360c5749d2ee0575a74f4b52b6c49a115d5c46145527e1bc4a830e538cf5bcd193f0a71ccb387712e5dc838ab0de0cb142ca8bb12a1f4aea4e3ad4d0cf1725684bc8faba4dd8d073a7629c9899130e4c8758c3a9aaa82a4b329a1dc9f89f3344c4b789b9662e6ad91320e2a43b93d4744f47585ab264744dd1327e56c8f8459a69481bcaf132554989191168582fea196f0da62c4c8a912a938ab23656c9f9a12624e41dd550ca1275cd2f0af5944f4b90cf4642eceb26e39c89a4a0b342c898a72be50c6452f26e4ec49cada3a19650c9f15d34c1dcab11a13e21c4b88d15634c268bb0fa2551913f2864dc468652d4083084939662ac698bb226624ad0e720e4949793f26225c8587713e1a61088591a544b9046a862329786519a4949f91d13f5548993720509)
(k 8 26 0x8e95311d5bc334598cb594948495653125a9710a199a5d5951712ea8a88d232212569511a921656cc696530a4c454d252e25449c850a3e2628a88aac2ae8aa9651552e6216b28b9494535071556c49b8a6a72544ba8a8ae26945348d09891a41d951271e4594651390cd5cc898b926e22cb51274a442ca995b23e2724c54d14d32c8a893a4a24ac4823531594899291294dd5d0d3115204458a92168e855cb78950de9391f1164e4655314642cc5c86929a1e44c95a32216a4bc9d0ba322668ad14d47456c5693e3229886791a11a4085d8cf0f22accc8831662b49385d2622741b585322604469952ea595191750f24a91326e84b422524ed3d))
(br 73
(br 208
(k 8 25 0x11929a14d50c65a4a20c8d8eb23a4dcbb8a8a5216a474d59871d68385aab623aba897af213729a52c9391519aae91b2b63ac98ae223a898af88d26e2aa56c96a5e49c8a8b525212a898949d62aabc82ea4a538a68eb19a4b48d8b52264dd6502bc4ea6292a16097a8654492aba2d48c9992ea5c42e69799d1676d4859851b5095464c28b90ee235432ae16f59c85a4ea68c29752a25c53114369c1045348d16a2e69688517ab291b1714dc89a120ee12552d7312f41c4a8a722a262568a197a44c50d2d26e4c8a694b11a2e4ab99d2fe5e4aa9252ee17550c5e52d44c20ea1a3a102978c299a19652c65d7b2ee57cb191349c494aaa3620e9488388724a46484a6e1131045ed1d07f4244695110734c8c95a20e10941c3d98129a2cc6695f56cb788b15546c34d6515632c4754b14d234bd92524e15a8c889a52308474a93ad41)
(br 89
(k 8 23 0x13b1270a72d4af2364dc5c4a699a1bc15e4654d49449d7708ca7624a66aca19a9885a91619a8989d9d60ba29a6697227a41c968eb116948928eb42c132a193b1061bc9e8a70624c49b94d1964e45087f21603a29cb914b3ac6689f4742d44e8b999a44c9388ca7608e968770a5a9a8385a8aa16a4388513747433c8e95a0960f2309132622b42a97a2760d28e9320cd49c4950b2e5090544af19a1a9551565941fd3d19656c2a48713d4dc2a4d38961963b8af8a95bc41cb925230a57d1b0a95ec2a4eb15f18559c2bd4d10e2b4bb93720e3ac5d91349c4f444c8393b2b64f4af46541)
(k 8 28 0x32cc195f2ae4c54d0b54f450d5b15b5e429d250eb143425670cb55432d2d15b4e42b6a1a0e29a2ac578bb1d631c73907106a58938ee212bb884aca2e62a2a1884a0e24a4c4a8ab63ac604969514ec18e34b5a16a9c86596f2b6ae8ad8cb20e1dc8113b2a2bca5e2864ecb3977106624b8b4e46c4ed371431375742e4a70a96244ecd32f614e939151430ee658aea622ae50d3d47433c4e51520e3acaa9092625948c92524e898398cb0cb4749693d0cb49c928cd26e20c43883aee1969d86395e10e89852d0769c8d86d0a73ac3ac3b89f19a2549b88314e5683d90734c73a8223a22a4dd274a432d0b)))
(k 8 25 0x8e856d2f29c9c853b2a49cc2853a2a464bb89cabe2ba968a9b122ba758cd24a2aa4b44e52723e33449d255345353f2160bb1962f4669891a62e4468650ee41cc0a8642cbb8658b92ba5dc839b51256052f0b7a5a8e97911d4dc232ad90b2ae64cca9ad31a46c669672965e4af86517a44c9b91d5c45bcbc9372ee6148d971216ba93f4244b4a988aae24c841d5d22632ce69bd0da2f4bd88d11d37a329191952b6a692523e1dc96875aea24ac688e883ab654ca58aaac62aac09952be4944c92f12a1523f856d132f4469191d6bc8195850a630a65c771d64248e94d33541))))))))
(br 142
(br 82
(br 132
(k 8 19 0xfe059a4eb7b5e234b295f23623c4fc9d897853976a19752ca1663f84da360de4788391abd8b288d9762e8bd9562b6578a189d9722ec478d7a6e2aabe893aa6091a861743e97d2cab7a9630ad08a194d634132a19375249f96e2b650ccb13b25e46c9b8b715a49c689a614e3b82dc4ea9626ca98bb15b4ec2dccb0b72ac8d8aaa6e17b13e5d9a634a5345098d10a23cdc8990d2624aa86588319e194b198d1a22f45788d1724e93749c41cc28b934e62c88a8608b2762ec659492a69b95b0b723c9f8ab0cb26c1a45596750c1969ba4e15e59d1b6053d11b13f2e4d28b396516e5ccbb94d2de599752ba49d0b)
(br 104
(k 8 30 0x25c378d321626e52c3b8cb09d49c1b4a116f46c9c87d12925c46982574328a913723c33cad0e6136668eb11309b9130c622c7d20caa8470a11dca98a98d666c44d85129094218cf11319c2a41dca9a6e55841a7a1134a49e88b2624d83b841a6e4eca9a8611613722c8315620ea989b2c6b783e88b1520bab78890ee10c4d83a9561ac5091e0e626d0b0650d356c478679522b65590b32c4a4558692222644688f29cb71ce06907f29c8f08f42c43834a8611b20ca924e19e4d89f03a9524e84784791633c5b86926420c5588f25e21c3695b19a11e3f927107274650aaa7a56c988cb27241c8991239c272458b7246334559425989f875a5e4ec1dd3714344c9388d92742c1453915f4c411e348651124bc599112725241dc51216558289b14f4bd)
(br 158
(k 1 0 0x0)
(br 181
(k 8 32 0x2de5397334225ca499731a60c8595b15e4ed432ce16f1a654d435743788f25225265854a6e16f50c9d95d366ba854d4326e8385245496e6344998326e3acb7a26196b289b96f2b62de54d4315e49c8597a081216524699152363e8d1b1614eb3857ab6286448c897a4dcb2a722929f827e5d8a74a4478a10b7554758cb1a646caf9231533225245bd5550c2ca2ec549434dc65aba16e2dea18891425cc9b8931d62ec50cd34ec524098893766a4c89852ba22aaf94d11e54ca1a7220e58c2dc7313f32c378a4a7646c6085f0b713246c5e96f1568985e9111fc1fc8f16f57d4b08397632caf09b42c8b04e8b72862bc8b33262c668c1049b425c83323497d22c7d2e21764c85bab61b45fcbd0b942c8da6239c26e50cbb19623c9393111a11a1e4b90772a4568cd17a3ac22c5c87715b0fe538658de33498853aaa49cb71ce1165784a4bb19a39c5c95b41c9f)
(k 8 24 0x4543992715a06f26c3f96f1b71cc6996e0fe3b8cf07f17a2351b0ab264c185e9d61ec578e709932c4e49496f23639c8b0b99325bc578930861dc5c87f1ce1965d91319e3342dc8983b9762524dc5790b32c32ccd13a4089b1562b426454caf13a2ac5d8b92f423c578379962ec4d8ab2cc33c5e85e9021bc4f8d31362ac5c88d1e40f25c8cb17a1664286792e0bd2645cb0e166509831ce24e5788d1371fc758658b934c296a992710a252579112eca713728607d4a4b912627c4785c94e5bc2dd1315a26e5bcbd15e15e44ceb15639c4a49b89932c30aa1b061432e43786b306554498cb15669832c699724dd311291154ec678732626b4558a929644450d372de5d82cc98a8626d0b22d5d)))))
(br 102
(br 174
(k 7 24 0x9d56c368bd0ee2e4408a11262ec4d8af0c22ca598a1a12196c388590933c75884a0e1a24dc679532be614c49412769684b56530a4ec4788115e26ca18cf17a899310508ab2042891326e41c5686922230a4e987132234614cf262166379651872f4274c721459445)
(br 155
(k 7 22 0x2249915a0ea8487714b49c24d83025d091325b931172284658eb5ac5ac41c812141cc938de2829484e8a111a2f43acb71942dc46b5213eb28938cb2363ad3d5540ea2a6a18b31d62ed550bb49c5084508d1948893d34420e25c6388926259459aaa2f26793b236114a915b2ac2a589)
(br 138
(k 5 13 0xab0a909f906a18ab246524a5865a5eaa84996b2849482a53f5942ad31)
(br 161
(k 7 26 0xab0b317d1562966382aade5b8a997618e67840b0616e9e84495e16e2644d84b15e238234b70d42a49f0af32c4f42a6a096e2ec6594d2e25f4ab92f1cc5ac850a98e61c831c9924c5bd230cb1a22044b8a113627c598bd0991d49d0ab0970d22bc4d96e24c408cf27a5c44e8ca27e344578b312632e24c6142c2bcb905987731660c448ea2de638a109d2144c97927e41cad85597619431c930ab32c20c658ad13e214b915e13e68a12aa845)
(k 8 29 0x4d83f93e49c638cf2e6234899072724c444c126a489f96e1dcd0a8232eb38bcad61369689fae65345056f14160c44d2905bab657d3d25e075932af8b732ca58338b72be32c3f94b4241362fa9f9232a6424d098309b4a4b7a825cc4fd3d25a4bca58ca13d2e62f4bc9290d254c979663ad2705b9234249392f25283816ead923166a4859a7a25e5585b9965acd10898ea1553155432c2464fcbb9a52cea4865abea094d0cf5bc56d072d61329694b25e282938c0a625482850962441c224194a913a2645082acb71d627c8d3122524d9a24246594d0548ad12e2845d90913e26cd11262654908d4f45e430a5b8a4b1e9f9a10cb2a46053125a4a427e4ca5e27e4f48396f236918afa2625ab5aaa1661365d8ab18e42aca09f3450b)))))
(br 138
(k 7 31 0xea5b8a72e4508286559532be2a493ad634cbc93d20e4bc2a669ab6116538234551a42653f08d2e48898e1132dc5492615227e6399e3ac2a49b05499e07b2262255b14e4f4a58cf31c49824c8d2e4af03798e60822d5318e2a6898c117233c498692ec11eae85798e5995a32cca881)
(br 83
(k 8 31 0x52c7595f1412f24d9112d623c4687f1120eb5ac4994b25249c52c8b2bc4385798218e848889230fe2a44396b3445084d9562042accb1ceaa8759092cc9c8aa2ec5c85d0fa17211a6396b0fe2046584d887172558990b92cc498eb17639c246248eb11b1e4156919761113aca592f24e224609070224c4d0923176aa8aa9112260feba93a23c5548115f2cc2aa4d88d27223c408ab24e5c84e4eb5ac49c4698e1915947d2f4850af20e4a49d97326e5745c92717632c3e9a604d85689d3ac698cb18220e52c9b9a21965bc811ce2a856a5227c1d64e966aa85d1721f4b7)
(br 94
(br 170
(k 7 21 0x2e4378b70f22ec6086795e4fc4e8c723623c18454c8da7a23c9fab62369b8ada2615e1bc9189316662c48d6f41c49cb39373ac3025b87f2962a65d88519e62cb38a1898a267589ea364dc4f88391331c0ca898eb25c9911309956c859072e61322149b1413ac1889f5745e42746389f94d2e4aea862f29b89b9d6594246a093f1765dc759734f44789bace4c42bc50d791d64fc3a94144c26c678c741c8b09d1d62aca491b09b27c4786520e4dcd1)
(k 8 24 0x4fc9e87593d0b59532be3ad435bc3791111e1769191b27ea0863932344286a99571d69b826eab833d4154d792be5ccb8a261264e55b14313926ca088d08d31d5d049a8285850d410a1ab6286bca122deb9a5a2165bc9da9a063ab62bc5bad6988264688a99768990718e2cc9b84dcad8ca54ca58cb9312b69c94d0918ca0f5490d157c15645ada34a9e8b32dc5fcb68b725a3421cc638ab0f22dc2aa9284833c559361c46390a1760ad15e89932548a48599368583ac59b1229255c9898b2de89889abe26e3acbf89b25e535730b741ca989898b5ec5250b57565))
(br 78
(br 170
(k 8 26 0x2a48716f2642169395e52cae8850891cc4f8398ea132284399021272bccb0650ea2cceb11316e4d83a9371ce34c639721362dc194cb2da4bca582dd4b2de3ad6b20e2a41c4678852ca0d44194b0f62a4b30349d65bc838871662a85b8ea27c738614b931c32c4d8fe1728585c9422040caae9a6172568ab22c10e5048b08b2dc4d8d324e32cc10c716e19655823c751964f8a11360a98d24b49f8e246cbe91110617c9b88113226e658c7216598658e60ea286599720992ccaf42426e638ab1962cc39c9b1d61ccd1)
(k 8 26 0xb58eaba93119652cb8832c972524dc5c49b9522ae458458d11cc4ed6f11354ca588987d2a61a4678c12e257c578b320e56cdca72b280ea4c8d12465c57550c262b29372b6234939530568ca6883e9962e488881286ae94d025cc71a63445d4cf07a2ac3f8c12162cc7525249c34d372ba2a4e694b15e32cada820655953d06542433c2a4b91361424695b1562126588113d27cb58870cb44c7584448d10e63832d6d0e22a53710b4c431c991ce1f485))
(br 64
(k 1 0 0x0)
(br 101
(k 1 0 0x0)
(br 86
(br 170
(br 66
(k 4 8 0x4245585999e3045c88998e226b58eb)
(br 73
(k 5 17 0x2ec6f0bb4dc3b85994225c2a4b709934c948ab09e9764585b91a1563485990627c2ccc10a911322cb9)
(br 145
(k 5 14 0x1cc5bcba90e1565c87708349d432e64c462d070b326c2dd130baa824249e8d12f2be91b)
(br 19
(k 7 19 0x5988490e2e421c6f1d45042d0638ea2dcab0b70551a450c7319e0ca8385b88e1d65482d1092844f9a20b91d4438eb1822ec579290a22240e8551a22ac450ad8ea8995d05798e2dc848630d61b43f8ab0b734c194bb0a91dc46c8713e0aa688548870aa5983aafa3ac99)
(k 8 21 0x5784c98e18e4389b8c72ec31cab0ab0841a6968d2212168344cf114ae85591a27c5c850c9921652cb98ad83f90e83839a2608321c3590b1d41fd091132ac4f84fc939a24d84d90b11621656c319a21fca589f2cc75835839a6e42c2cc1ac5524e42c8708a27c4d8af14144cae8d20ca5c96e12e2bc638478aa27c511821362cc23c5591b0752cc871a630441cc70d327c1d4b90a92bc56c63a26152ae88989f22c0e68988311e26c688979664dc4b50909b8e64389391227c990652261dc5986d1121144f8d237841c6f0b32dc4dcab0a250c4795d09711e2cc838c122c11e3a8188972ac21d652921562f84511a27cd108b44c15)))))
(br 132
(k 6 17 0x1724294d27e54c5ba0e0ab18eb79a731654d430bc8ea9b85b4c71823441d55b2165e4a48aa2161d4a685a14320e56d4129a5249688a4f45d4651372648885d)
(k 8 31 0x5d410a4588995b26e5242dd0727a734b582d13e236918428f64b493a824395d0ba4440b32221fd412d627c8517c308991131262369892d1a65249e95d1824444f52326c22c4dc25a3a8930fe1dd9710e4fc44d7b29a54ca496e25ab695f21617c4fca689f12641c9b10734c6086383283a8f2689662ba27c194969a23493d15d25a29241c9b5e42ac8559431c8988b10a5c82ecd13ac1a4678c71a620c44c4d96e5789681884b9534b47587b24e42c3f9631d42191b0f20ea6989b09722c25ca90184b74b45d063aea34c9f09e8a90fe34c4589b13eb2a462143682ec992964ec2f8512165347586d1521ec2288713622cc294313eae84dd2d44434c930c72bc1163a9723047d16511e07f149252898e61b43b94b2865b95f2161ec2dc7d0c72ac0ea1f4a698e2243d90b19e3083d9521525986790a24c938689363ac264af0b7136698678ab30455)))
(k 1 0 0x0))))))))))
(br 138
(br 152
(k 3 4 0xad047ad6b0925)
(br 136
(k 8 34 0x14d14729a9396d2de3ac55979161161644c298d2fa1dcca98b30258cbc8b30b31964a8529022ba3284093221654c8b08d2fab684c98e2a6758758fe2ad430a69725b4cd87f52c30e3ad6127691857458cad3166344c96d112a184f9a651c5594b2c2ad827cb51272646396315622d5515d15315e2144189316e34c548990ca224c485d1d61f4c2979093972aea8623c558c749416a5745748f95754ca387f4ec4c97d2de33cb3845996584558771531d6598c724a9e82e46385d94e2d46996331256caf88b50ca3a0e08d4f44f53b1275844097120e5ac638552da0ce2bc289071062b44a92724a4c99a4a4b28b593d24a4a4639872aa22d3f)
(br 188
(k 1 0 0x0)
(br 146
(k 6 28 0x5c9b71322ec2e4d311620cba8af0495acb98a9a3e57c58ccd0b95249f93914d42c65cb9a8e166328409565dc5fd5b2943358b0a192f2943e91f1962149e9d62da898c7)
(br 102
(k 6 20 0x498658ce478e719e2ec534ab05296a5786587612432c570ca2e43e8810af05995e41c2b63393e2b4b588d0865a8cf1021f426cbb0b52dcd1826c5ad491f4cd9774fc85a520514a4550a3a26524c7)
(k 8 26 0xcf254254cb0b90549a63e88f18242c378c396b0d313f26cb90fe2253b0b31764a85388f15d4ecaf0d31764ec478772de26c658c19721fc73053a86aa837a7a528478b916a2ec5995a1a623c524ca9723a82953b1130a54ed5359444cab09531c0b9966a68cb232264b597127a5dcaa96720e47cc58af0ca23e3994a584558c70bb44c8b0a6aba204b888512a2cc5353b1964f4eb0264c70c716ea38ab1823a65d8b50b528e59867af616a9ca2653429d2f27e2761045585d96d2c633c2ed1308d31d5d0d32d41a6aa8b50b444c5517327616aae95b33a1144f8d317642ca6ad62ee2c6a68b72b65ac5751335a2b42ec751a642cb95246143e85d96b2c633c639572fa9d8a9ac262cbf90713b4e46754b17b296aa8bdace5349793f1a642c8b07d3ac654a586348b1132549f94716631c5747752475885ab624eaa84d32d29))))))
(br 146
(br 136
(br 117
(k 5 19 0x294b73345d8cf23e2bc4f8450de29a538cb0fa2824c84d92a286458a90a549c55489)
(k 8 23 0xad8a9a9a274bb84d8b795b3445a8551535341dcaf0ca615410b3a9a2cca99a905a8b726c2f4891a631c4c86550c50cd10af11f3344499e37254caa8d132633ca597729465c68a6e938a9a7e1533325bc3e95f18e3345d8d349ca8ae616d21626d9131657c4dc6394d28e5bd41594166c58bb2d625ccb9992e65dc6395313f4dc1bccf29a968c989b9535dc5955b30a4fc5a84529a2953d1530cb2cc574b28ab344228478ba1663886893e25a4c85285d2541348112d1d42ac264b316e4dca697710e4e82d5371963e84f4b52141e427cb512e24cd297d1761f43299d12a2ac2e972316578a989b14d2dc3f96b28e1363d9931535dc9389b85aaee7349f8b95442cd0b2f42a6534b52fa2e42ad8534c2cc5b89b14e34c6596524e6789e8b731c1564d99339a31cc28cf1654fc5e5b91472dea68b914d6944fd9112d5b49393733509))
(br 94
(br 190
(br 137
(k 7 26 0x2e4cf0f2524a588b0fe23c8d8ab1412ec05a19e4d87723223d411cca385c96617650ca3a7e1662f854d432722cc6796d27e5284e4a514b5056505ca8e33d8108c8e622c8d92d27e54cb9845ada638c086ec2132e4fd4114a5ccb2849a7214a938a99411144fc571414b4af1652ba8489c87f2d62645c8a51392dc5389fa8e3e826ccf2de23c558c72e63364b51964c54c4e96d2ba5bc5754316d4b45c97757c59531)
(k 8 26 0x14328e5dc85856c4f9366a4548ab14e1525281095e2ee2245396e594294d10b32653116d46426d3d04e9272b624e25e42c3927a4987b336024968992cc2898910b20428e59a8615ea9ae62b626225e4d8499724f49fae62ce558733364b45491e28e262a698927e4b4a187b2a65049ea3e2ce64cbb9870b333d6f0fa13116629caf2ec8d85d82bca74c4c715b0b751d3714b04d8bb51c988672962e55b11e1fc9f87709393622cad80f65288b1765dc4191ebd84e95b2bc465651472b62584e8be27c5ecb91275b425d3f09352cb305da8e20c3b97f2e652cbb94946c54cad87f25e9b85395627a4fcb594d2362acc7054d3d4dcb714b097176978b515649c3e95342d09))
(br 92
(k 5 17 0x1130de2a611333c5993f29a62c6eca991b5b4b1a8227c9b14b31c286b7ae60e23c8529562aad493d)
(br 152
(k 4 12 0x594545373a266c4f8b98d14bcda90b13646ccc9a9)
(br 155
(k 5 14 0x8316309d504b725e294db9750a962c5385f232544d0927)
(br 178
(k 7 22 0x2ce2a217b4b4b987d464668a92bea388ca7219aa090b059a5a654d6a5e28e4f58129a27a44d771535b44fcb9ac611329419a5eca88a93026bc8591e2754711363cb591b09b684a09775bc4bc44cc592d32a1c43996f51cb390b29a166668a915e55861d1328e604b19972ee42ca096e2823348c889aa62322f87b05396d32a5459712a54ccf13f424af94d25e4f4c7)
(k 8 23 0x1971792da31ccaaa68989329a4f4cc96f14b42454c26d270c71275b43498114b4244588497615e498a996aa6857ac613689a8611642426c9d0b1aa6af8898be19a328af316598a09133523449e8b72e647831d412d6664a1a7e1632dc5d84ba261ec2dea097b2725752747c54c939092965dc504b342c56ccb9832165bc8f93d27e2cd1b10911e9785dc65c4da2619e1e4ca93d16a8da8223642cb315327444c693325cc44c93ade2e6d48448b34254712716e232599732b658c274b51122a42a4a18773342a4bb07d1e48f9912942cc51c5b8bb1a22a4cd096aa689868a7e27a8d86698e294ab))))))
(br 160
(k 8 27 0x89176ad9532ee176899270bb53424e1dd8539a27e4c98e29a9e8e70b58d6ab66149e889204e499d25e1fc1fcbb04c85ad084f8d2534b299e1126899a29c25a2bc5489d11629c4389f1324091b2c60d40a9372ca59832e2642298e5348591f334ad822458cb91324e4cd5bcda868a6e08f335651425b820455839c59902168453343e840976594538a9214264598d13ac04caa68999a1b43e89d31a0b7b2a224cd49c595632da2a6604478c75343184dccd1fc698a923219a6885d25426c5bd9727a5a813689976274a190b23234cc28c719e534ca8d11523ac5cafa11326475)
(br 82
(br 76
(k 5 13 0x344a98669521524e87f0eb29c2a49b0a91162ec5995d44c4c4898b554425e689315b44c4d30a11f452d0b)
(br 166
(k 8 28 0x5fc539275bcb309d24e334aa97f2b6284b28832dc47d9109207a6794905a99a5585b8e62862866792754c16e939a628e14267aee0e62044595b32e32c8f9472ee5d850c1dc8595349da12c65c85988124e2ecc394301092727a58cb915262447ade47c2d4cd10933c65c8b10934d811434fc58c47d2732206d6844195f50c9fada127153334b70f212e6588f0cb2ac3344f96a21269850d272125d82aa54d272ce56c4f90b1564088310b284a88b52e599059aa62dcc08d319658c1526597f19a2ed271565784f99719a5bcb28a1ae6464eb021626da103a1fc458bb15e23c2684205436afa0243e8691c30c42899119a2a531)
(k 7 20 0x12aad8b315b334424cb2961368d866aee4e4b685991b0fa9883b8688bb12a5bd471fc34d370bb1964e49b95f464322c485d0a25484e9d613a1d6598a919657819a5995d4c4a4884a9654d0b1392a26248c87d09d4c47396d44c3ac4fc9caa62a64dca894913eb19090694f43e9311ce42cb7)))
(k 1 0 0x0)))))
(br 150
(br 94
(br 132
(k 7 24 0x54ca716e176599112464fd432fa594505131435e41d48c91e0c5a8e50d6f41c50d310b34f426c539072ae232979232762becb8468fe136da96d34a204a49432de0396a4a4a9a444a0ab60e65944c8a70732545509516f57c4688f23227c53826cb31d4594c72861cc5b93a13a09719a4d9192cc5cc89aa605f23cbb29a254538a98fa28e2265b8e61565796a2ea44537)
(k 8 24 0x19a4ec22c2ccae91b4c49baca26253853a9a6242da4aa82099334c713119a3e832e47c83a824d8ea16e25ca08af13713aa194916f4646d51f20e136538594cd71441c8f94913aa68a195b15eba96a19116f3359513728254ca88355945684fd6515e12a5993720e2dcc485f4ca96e62cb791b1664dccb8a720e5a88108b31c54d755b4334b2a46021102574950ea2d51906555319a5a8ad26e29cd29892ea48da9018e3291936a2cd651a21546696d14e11a4dc950f69da6215a18e2a45d4bb2464c4ca85aa363a8329a25744c49912a26248ca70ad2bc7d44c5949f9470a94dca988b28629c898812baaa8655430ca9a2264cd26e55511))
(br 152
(k 2 2 0x84869)
(br 64
(k 6 24 0x156282578cf16654cda8a09072da8899a1844c92a4a422639c8f8cb18e23483a824445cd4d0fa1365d93d654509191a62dc548234449851662a4bc95d3355518222c53975)
(br 136
(k 7 22 0x5a92a0bb2d42acb70cd2cc4a8c72e62342b50742416a848fa286132669960a996aaaa6e5442d4a90a999a4dd6d0ad26e254aa884a0e5b4b59531091a633c5d96f1162a44a9552ee5b49493619a9199523629d6515d18e2ca6693a107334234c2a862ecaa9a50aa12ab68a92ee46caf18509f0cd2cc56d4338a264b526e30ad293f19e9d84dd0913641d75)
(k 8 23 0x669652348386385b4bd93f11e6155b156574afaca132a894923e8989d9655bc59509048d092b4839135d444c9d95127a56c60aa612a54cb795123623c5b91f196594ba8a71423045990727aca84b8baa7e2ca669852de46c50d231ce29c2accb182156599072d43345489b14e32ca191f12a5d422c578951665a93a02d4a491aad99a2e65986911629c2d45ba0e0ab27633c8d4dc58c67a3e32a16e18e47c3d8af1965746889f92a33d6d09f2d4cd10712e48da52ea4c84d85b85105a96e6887b1422465d8af3342dc7711616e6385ab0a15aba8fa0b73345a93a2f61653355b09b5842dc68a9212e4a866a6e11a56da9165694335550c11362743887f0c72dc9d87b19613654cb30b7154254cf5b513089aca1a222c578599325a85519633c3b8c713e16a4686dd13274d2aa234d290a0a122765a833c8d2865945d8c705a91a33d071415dc2d4b31854eccd0cb47d4d)))))
(br 158
(br 102
(k 8 22 0x2ecbd1632de54c7580c2aa97a598aa9274dc5559504288d16eb189d32c8f833d5513aa183788aa0826c56aca4a47d0408de50d850b289923642a2253432ca533211e2f42cca3aa61cc27d1f2860a52f4ab1674dc5c8caa362ec738949965a85b4bd4fc166b29853325545a85953f252529bd0a1504554692220b52be524b72626145983984488f0da6595309a5285a8b71322acaf93e3ac7389198e13e1665289911a39c6390ab185b4b346cd10b714d0832cc8d97d20e14c5584d94320ead86592716e50c3f98927c19d4909a528c7041d5f166ad8c716e50cb69491725e82f4b52642353714d11232cbe84090a1942886908a594568b50212f450c8d0bd4dd4105696a264429850559a2204a51722342a6d2a6e11ab68c744509)
(k 8 31 0x33c8517d2953b056d3b5bc13c5b88f2921cca50ae16e3289db0214e69c8f95754c9c96a07354c7d08f2ec294810b1aba5d53709b94a8d82945aa762a64e93f1025788d82348ca8e535650279272942a94705f24c6788d0845788c94724e1142b9a511a5b4af93b6a429ca387724e41cbb09b2ce2ca084ba9492cc5f55f2da63c5a8595192ec59d4d14d544a091111aa98938bb1025b828eb796646c5b99b11ab98ad85296629a40a8614a2fa33d530bb51c348a3a822cd3705116e27c3c9116341a43c95f372504a18b711a464a695a848595094c40ad295092e2286a697911a16aa09a51474dc2865b8971cc535951532822ecca8ca59c5791f2465584688894a5c8b298e0478cf29aca89f3022bc9b1672e46388b1762acad91b0d12ba5296522254c9baaa1662345f49b2461c41fd432222ac5d8af16e0aa2e4329315545055d24e5343e9d65e929))
(k 8 38 0x2d4758cf26c638a189495e5985a8862863b82bd431f42bc5a99615e44859ac22de54cb0aca17a252b1ae610256c6f1432941cc93a0e00de9496a4447514a20c578a092a2841848d26c758892c233c25c5799631c224770771123e90719c16e9488916323c5c88109b33c5585db0a29409e5a9968f85e8a1a8209f19c2f4af1432ccb5032c5da4e4a9890ba07d2348115a6d549185294525651d6ae8b591f196504638b2963172504c2a923acaa9434fc1f49d12727e2b45a93b0b32e45e859a5e15c4e8ab19e12a4fcc711e5f450d4705990224eaa93f16aa485097d2aa6582cd5517654c888bd11e5f46584696a60c638a99122b4cea82292294aa93b2162ac888cb282b2a1211a644234b2aaa2f531534cd10a4dcbc8d111629cba899))))))))
(br 104
(br 130
(br 132
(br 164
(br 64
(k 7 20 0xcf1362f45388d04725c48cb718f2a64fcbd85d0be1ec5889513e56c8995616e6385b91314e214ad87b53c7384d85294e69853cb71a656c5d85d23c2ac9b96117631c4749b32c1362443d10a0e29e88e93e1368d8c711d25c6592325a2ecb3)
(br 88
(k 6 19 0x1f53d2ba2f423d0b09b5ec398ab18e196998a7ad657c46c638bd49429cd315d50c5b8bea460f654c9189727e0fabe8b316e4dd2d0b711e2cc5e89728629c294d319631c918639562ed1d)
(k 8 31 0xab50c328a10d65cc9e96723a1c43a8910be1dc3e88d1061764d85da7e44ca784b84ba3a4bc53a6e12e36829d2334c11a4ec5126e0aa4893310a2d4b892f24646c5e9130ca528429511220e43687b0ea21c528afa2629c3888996e5844686533c7385a96d13e33c8988512a4b48e84da46658488ab2a20e4698c51761f4508cb31c18a5e8a72a250cb68cf1ce25c5b89e92227a3c95d0bd194558368ab0f633c4f89b10e1bc2088b17625c1c87917a14416a3a23626852a462365092d18e598294c50b71561ec678e71a627c2e88d08d31c9e92212e968288c71a61ec610821244d84b94216e25a474912fa4f4208490a256c731960da136468412f418a16e5eb42156529132a232c544b327a1229283108212423492942ae86387218a31c9e92d2ba0e44d8cb0ea564598e22ec21)))
(br 184
(k 6 27 0xae8a5099a6eaa97925e29cb389b1a62865997d18e17650cc29672b22cca9ade32c2969bab68e88ea362d44a88511d2ae5545889514a2046086b2e65ecb58cb13661454d4329e31c97a4e5a4b285ea4651cb0913)
(br 179
(k 8 30 0x26628eb79770b319c3995f23a11b475850a752c23d650fa23aac8cf09a236a888329e28e6385da7e25eae8b7a4e25442cad8cf12e1cc4688d98e61ca88952d62369794712f0cf2b69e8952ed370bb14e4bc939370ad8774dc3d87330a5a44d93329e858a586d27a4cc9f9470ea57ccf0b51c44a8e70136ad96a9e9a61ce26e5d8ba13e22c3c8b5176628938c531d2502953749c858d318e27a5a89b12a6584395324e4f4a389e9a639c97a8628618a63a2648c4dc9396f27e33c6387d11a48c8da222365f49395928661c4a94f22648d61)
(br 101
(k 4 13 0x10a08f1b5250ca174558972944a9130974b46391d)
(br 169
(k 8 20 0x24e9686096150cb489693616b56d131135945f44da9e13e6988f1435644dca51ce26e234cf23614a99851d5b1ce5dcab9432f262451d1b0712cc2ecae94b0e620ca78c0a3a4b4c50c74cc6045295926647467a6e2e650c9ba229e86051d16626ed88bb2c26344a91110aaa8adaa209b56c29c2f4cf61c22c3925e1542c4712362ac1c45596a0b52ed0b13f21625cad8870e22acaf89f23c51c4f4a534c2ec29cbd156554950449765443986d14e24434ca516a628e70c531d25)
(k 8 31 0x564b7474b595f28e59458d7d25e5442ad1b1374942ed5b1375cc3d86b2762864d896a2626e234c705593752d4f113136428e705e4cd9932762ec9e96e51c53a6e16e9689f316614b484bade50c0e652a4e13f4dcab09f17c9795b08d0834fcc70c71ec7382aca7286698b08b726c4fc9696527a52c31d2f1375845e4a732657c8895524e6785952d0c531c678e744d5d0574b78cf4753727a5b44d8bb12e2f242c4b95b2f44289eaa223aa18a896f27a62c6289b11246d2f159236a3855aca1568988ea762ee176b7a4e48c62cb786d5ec25e528a11122dcc79472ca56561062aaa3a826c3c97a9689b91b2d457492a2231cb3))))))
(br 137
(br 142
(k 8 29 0x9b85ad071ce4ec3d8cb19ea498d08d60c9f8c11662eca581529198ead95f099099524448c128655ca593f31a60cb891f0a92ac7398a0fe2ec59899156314c899524a4bd650c5356cc856c732f44d85956b166a985e8b719e19e9b8870ea1fc508912be2a463ab225a54d7d04593b2464949f89b0f68f8ad8cb11a5594a17633c73a3614a1666288d29e52c918a1a4a292b298d2ea19eae93b2e239d6f13b18e16e4591b0b72acb38ae94e54c3089b0f614a6585b99e11a6084b9660a52b25b8c72ca56c609410cf18246a961662956f1072ed29)
(br 150
(k 8 23 0xb115318a2d44b97612e598549561629185599641c5b8e72ca15319ea49234a412e658bb18246c449071ceab8a987312e2dc56d232ca638b58aca82938838b716639d4f05e8b714933d771822cc348b12ca9b8ad833c910fa39c6386f1662f45a8a998a08b46c65abe34226551524a09274bc31c73a7620e2b65b8314bb31c2ed3705ba868fa7e0692ecaf8b509b264208b316e2da628e71620af96e1bc3285a1ec5891a2a65e85084a99e25c544bd31e1ec9f97903d564b08e71f416e4685f1662ac5386d12e33c2ec951a15643d8e72455d)
(k 8 29 0x54c5c4b587f136a899d0f25a433863b0a24e58ca5a8e2da4dcc11162baba9491374fc31ab68bb16a5649b9752bab08ab13746c21d5b15b4ecb28ae8ae91b3160bab8995292594cea8e0fa5ea5e20e29425e529490f65943989b16225c5a87d10a2925d9610b7382c985d8b62555d05983b0ee26c990572dc4aada16e658a88b72ac1544885b94a1ec8d85b234234658bb3045b4a09492fa4dc589650e652c2155d1961364b826c8d2dc294588fa3264a8429271822dcbb33c2145b4488a72346285b98229e558b331c292ab88b2b65bc5754114153c2354b0a5314598c3a4e2da8d842afa33297b3a948a58b718a6746096f24e5c5231290b306d33c5b8e7067a524b8978c531c2d221a4e1ce3c8a8aeaae8678ab16e5e8558c72a21222046d4fc33c314c737a5a4c6867a524fc5b9495041765e92946d25)))
(br 142
(br 148
(k 8 29 0xa583b96e4096f09723c2dd0b0b71cc6794a0e6594478a113e53c8708a0a11025b9621822e832c3b8a125c3d85f216328d38c123e56c2396529e1ec4797b0be32c4f89b1fc2b633c9f93b1625285f0f6838418731821ec3b90709f26cd30588cb2364b44f87b18217439845204a70b708f13c939661621365b8a718415649c47c9392e34c2cd6f0cb0ca678678e65288725a34864cc104b1cc7105089b2922c4b719659c939a514934c34d531d413307320c4d87729e1063394a2ccb72ce29c4f84b88b13e29c3f92d32c59d5b2a612e5893202b24e29c559664b42b29b81524e4ec1d96f25a26ca78aca665b9221961364b46586116327e4b84d8da52c2444b9160322a96e34a9e8fa0b11f42ac8314e3044788731c5d81664c8b796e27c5389e2a65d80ca5a1764d9270a511e1e83f8fa24e638ae8a717626cb893d0a52cc910b70a522c2885f18e2ac8d92d17629c7309b122294a091f304c5)
(br 160
(k 7 27 0x5fc8d19656c4d8cf342304548a71762cc55825c8d2ba1f4678b31524dd8b04791ab798d0b896e1245988121c13f1f48d13623823c6391a36821c8d13616818e4c8c121c1822cc872ba4fc5d95627cd985b8fa26c5498a26e2c43995b18229c678b33420b45597a2b68d84b88f54c62c41d6f2a66854b0f62a65bc2e86d1063044085e9372dc2f4b309b46c658bc94e34c1025e956194638871422a559)
(br 99
(k 6 23 0x2a42cc990e627c6587d2462ec508b10f625c3689191a33c315375240a93142ec911421ec368970ee33c46a92bd85b88d1964fcb88c12b6b68ac9a612d2ba46a0e16653927)
(br 188
(k 6 20 0x13741c6795913648c5897d23634c658bb1662b623c2ccab3154931a5d408b4dd492166143d93b29e26c4492314e2ac5997a2b2b88ac8bb1625f553)
(br 82
(k 8 30 0x14307715b0a5aee3b96e5c5372ae1568f8be8e60e64b8a1a7a26cb395320e13622c9f18f1665385c4b711e5fccb09b96e608c3a4e13752cae9271362ccbd1ab24e59d6f09f06d54cd3085a6e8d8e705748b27e6dcb395310b27e5995b23627d3714e304cf0419ab2fe1dc3386b29e48c928cca7e1168f823d37694b733a16ec389b067ade5392f0b74f45bc8592f33a5880a6aea6e27ab789bb56598e711f32c2ad5b0ab2fe698858cf13729d1b0b7a5ea997112f0aa56c26eb195b4f4918b7a7607a4ec9b8cf1a68d85983b85d2a40d0a90a95bc678e709434a9b93d52c6c44943d25c2fa5491b4fc2de5b93f27a4945397b13654c7392f14b0472a4b319e1025e9231963682969fa6e47d5d60549)
(k 7 29 0x2de13e2650731616e4497a46c3d89b99e3e85f0d234c3a8a909719e4bc3593b0da56c2f87b23634c8d16232ca98c5246304598a71560bb12525d530f633c608831622a43c8a10fa34c3a85995611e468cb1ce1825b93612327a5bc3287d0f641c6789726e1b458a92be84b88f1ce1cc8d88d8e729c06aa48e71f46989b99e11a559532ea3049102ecb312d2ac4dc6d08d1d4738839a62842acb119ea48628fa18aa98c131a5d487))))))
(br 85
(k 1 0 0x0)
(br 147
(br 169
(k 7 21 0x7908f10252c564bb2cc888e71a618a18a369125545b42ccc54a4152529621a6468698e72864dc968bb2d42cc5453731c2ec7d0870b326c5295111a4b8a18b6a6e6089493b41c2ba42d472d6176ac98111f2345988f0fa58cb696716d4dc21cc716b41d4108f9362cc3c86516a53ca889f0b323c2ec730fa41cbd)
(br 94
(k 2 3 0x2d69b971)
(br 184
(k 7 21 0x5b40d643937176a098f2be48c64d5909bada53c359222b2ce8cb083266528a093628263894a9644423eaea8e20e9789ba862c64dc4f99d3124bcbd8a59372fe47c53959584638bb06b2524dc910b521c2dc4f8f216332cd30d306d18a4cc8f99d29eb193650d3d)
(k 8 32 0x4ec41cbb19e42c4a8812be5e45985a97f564978bba962f247d912d251ca78a50a5554698b4a8626e65aba2524d99d1632762be19626c8128e25a9d9435845859329606932c9da6e3121a6aea529e85989b16e6744a98730642cb59331824b4a79472aa52ca18166bb85d93e2355d21658ca58a598232d375b44b455448d3d4a49994b13b2d6a18c6b5627a2a8c09821025b4aa92f286cc8a78f2bd89e84b53d20e4ccc696d4a4575690b350d8504ed292ce8394331a88859c4f452d772cc588794dc5a52f30a51c23ca392f62c59cd325a26cbda4a2da13b21c4b94312f41c419690ce34d5d1824b4bd8c396b25a5ec10243ada4dc60959584658678a916a29c5b96911e2ccb39591124d94b50427a598b39512b25ec3594729e488d3196304c7))))
(k 8 36 0x2ed294fc698b0a7a1ec448c10b72cc2cd2d2ae2baa18a914946c4f48d94923e2cc47aa6123524cb1ce4da762f4b7937008896a1fc9baba0944895913f64cb714934c234a70512cc22c5bcae89e27c5383998a11a699115b4a9a523053b069a52252c98c119e4dd3312946cb49a5302065aba9494f1224cca18c119e46cb6a960524a8a5227d6d1a641c8f9cd1ce50d3b1295543e8c119e4292335a674c68bd034d6f4ec6592f1774dc18a9d9292a219cc2ab60815857b18250cb39710731cea9865a9619647c5994326e8885ba662b62cd5911f53c1fc73a364fc918cf4f454897294928c7))))))
(br 142
(br 98
(br 115
(k 1 0 0x0)
(br 105
(k 8 29 0x8f89b022d6f1025291b26e63c4c898ab61dc69423937332a992d14329e4dcad93b15f54c2948b27211e4098f5744e4c111110230852a4e538529520a29f8438991226385bc29539332184a72362b4c993f1529185aca510e5043e8770fe14e4783b0e2132ad93f0b68385c4990f21f45689b2ba654309492460d4939531163043b85f1225d829eb289d122204cc92f28647c2384594e5dc8d82369b9392344ea625292d0a51bc22c9ca7e14e3b83e8c20e68884c95623e29d230a991b29c478c715a4dc308ab5bc4ed27088927294aa94125a15c4c8710c22443b8a72465489889907d48cbb08109d0925287f0c62ec48887232232322a4a5a1769f80f5811764658d3049f)
(br 99
(k 8 25 0x13712d2362124f86b04fa0e45845976568811070d620e1ac8b1761f4b70731224486710706b20ca905f20e2049d1091322eca708b0ce2742649123629c2886b0b61d4849660be0bb0ba2dc4183d0b652c8d877264b309922c3582f8e629c16649c87096932488ad0fa13289a460994c5070ad95a4685993a464848891e408314e8489127cc113111317c44c9893a13a4e48915a2ec2262f91610923416d231cc0d64e85d10e5984582593a4241a58116652c4098208b6ac9f02247521ca901cd1317c8889f1161670be668b7b024cc5488920c5993229cab)
(br 93
(k 7 26 0x17c224225371322d6bb96717a15cab16e49c8f28612d264a719544c1a88491602dc8956c6f26c27e5590212d1326142b9572ac17cad0c659c4086928644c4dca70ee2f42248b0fa218988892442aca904795b0ee1fc54c9b1bc42439131174224812ee49c2a48713729c5b88b2364f81412056b3662dc459565f44d8910fa1242b91b15a6086087917a244b30ab10e2fa89a4626e1dd07)
(br 141
(k 5 12 0x848c11162923f884b222449c92d28214a504650bd1e41dc9b)
(br 91
(br 85
(k 7 22 0x10e2cc194555992324c4a51714e44dc988530d647c4794125207abea7e24696858ca194a2348f88f226a489f9530e22f4ca88f09664cbb843b0a2345bc690c21cc9892d57414e50c8b13f234b88cd292116918710f28489f89c9161d813444c8314e4e40995b2625287906110c8f8ce0e619cae8a510629c2d83b2724d89c941232694a49550ce1024d82a94a26e4e445a5a14a1e8b78d210629d0908d52cc1)
(k 8 27 0x3c842cb307922c22d7114e0ed3707956c21d3f0990d422c47a0e11e2485996f08b1e41947f0fa3789d8ae14a10b22c3193b13e1fca483b22658c9685723e11653a6e10cad97b1cc9184188b25a1e4890b330457427c4594a56c2948930a5ec9f9231824684fc6f1060aa39819ca50ac9392d04f0e629e4695b41c0e6aeac63321f4539822de49c3e849182a48418399221e820cb333529094a0e3043392311256c23c7f0e650c194b30733343c8d611f1cc6085290229ca187924622423cb326c24422647c53916116468561323c893a5a26cad84b48b25219c490c115c4e49385706449c8f0a51361e83e816cc10fa4d88f15a244448671842b45299a20e20c539370f247c998a483530a1c43292513620c89aee07a4e4890a50f2ad92d1cd53))
(k 7 26 0x3491208b2744f93f1020ac6684e87a58c5bd0908f224a50e221c3a84e95a0ce3084e93617d24622c3a90909e5594b15a274c111119412c559270d618cb191313648ca092d0c21d4438712a419c9104491e3c81bca51065042f8810d24b42948b2ae44c488872460ce5387926412723c3a94a274389390a51943094125a63c4f88124644c3c97a10e2965292919a24507)))))))
(br 82
(br 91
(br 169
(k 8 25 0x5748f8858a111a19e27e859115546094b2b69b81a685a6e9388f82626e194af90b16f34c9389498233450867302424928a92b647d4913f3025c4af96d12e52c6090722629cb795b5f45544455d29204c5252750c4cc50d1f22652cb795b4642521f48326e29ca191318725256d494ec19a3988b26e34c678b796656c9f8c1045a3e56c9716f52d3d0b9a4a44c9f96b2669c8268679062b219ccd8a94dc42d2508391627c7713b29c22c548d625c29d4b032916898458a92cc1cc4b93610229c8594b3044714304599e9b90729e3341cc672c65b44d867a261074fd5b1331422a9090b8916a48a18398d64f49989b90733c4789b2260e6ad91a043a6e4194930a272839a627e2cc4645d1192f4668551360e650a4a30423c4d8430e6234419191a655c9b8d5a261164495608b41c698c10ce424a796f2864fc92aaa05611e398c129d65)
(br 148
(br 184
(k 7 17 0x34c27a69b1e156bd89b12e326608aa93eac80f0d35bc4fc7d07727a458458cd2c64ec8c9271225bcb311f2b608e9b93324e196bd89b14e38e8988b29e3380e88d272574508650c11f45bcc98ce52466aca083564a495b0831f4564b31496146984193619a244cb0970942cd270cb34e1acd596f1365ec5588719c4e44fd7529252c52527232268ac8d32de398c287d4ec5b)
(br 156
(k 5 17 0x216b2a7e33c609a51a511c6997527a5b4e8991296094b7927)
(k 8 28 0x64368acb4a61c4896d2de1163983f84689e33848b7249c0ce9f87a2ae8caba11a698c10650b98ca19e49ca5a6eae90714e0ce8996d13746422c4b8fa0cabd829ec294b6943d2664ec234c10cb11a9fb321a52353d1b104eca594f195b13121962621cc8b1f41644694961452498922ae8ae9a6382cc9b913146460aca0632de2c4208c11021254915469419d5d27e49ccd0a4836a9e32d8514e4cc9d93719a5b4b29756441166446509719a338d32de92857497156244e381fcadabac28c4a962ba9993b27a49c698c12de154a109709e1cc338a499641c89839a3e067235311490a46683049fa921e852d4949c52c41d4913f53cd88d299a19c459311822cabeab20c9a92d29132966d55715d2de928ac9315d44fc33a7ac684fcbf88b19e49c6689704155c23d4b15a1f55d2b2644251372d656cab92726652c478c28aca6234c66907664575870672deba8c12764f555)))
(br 155
(br 184
(k 7 20 0x5bc6957f2aa0b64693f13e1565984688f156ad856d3144431eadada14b0ca4455b6344645bd5b4f42aca59430fa304548998b623c5649893929255cb996332cb587f20e6344f8ee27a9391313d4ec2b698898b4a28434cba9a12da0951908d0444644914e0ca678235135241cd3d09ea32634d2a222bac886959f2961a466aaa1075759959434c9d98f27a72c6084ba7e27d1f)
(k 8 28 0x29e55c8b2d6624b78ab99e2868383bab210c848d30c611c41d4b14e0fe106d190727a52c2483d1772ac538c15242aca106532cad8ae867032a9219c34911266465772ae21641d3107326650c538492ae69846ab64f457509182c78a488b232444938a127a56c8f0ac95650c668a90ce44c0881f2226ac9383d14223c5756315d4242853d11963cad966045a16a490935653c938c114e58c52d6f2b64cc9e9115541a622c24aba49c9f032c77574b793d14949c8387d22656c810ab2964e4ad84396620c8589994b0cebb82cacd966a78ac9a62b625c45855ac66586688f2ba4c4249092725ac2513909e58c6083d14225c408fa2b242c574bb87f5549c91124a07c4cc4916333c8f9520ab8531fc988cb595134fc59411aa1aba1f46093d1132a53b))
(k 8 25 0x13d0a15249280eeaaa624444b83d11644c8f9cd1550b34c5431654944cdb9125644555ab091aaa47d6f16f4f450c5253d0a90fe988c11132444c49e8d22628583b9126dc4cd092346953927e0874fc5fc469a515b0ba122d0aba9889fa460f41dd390a4a3e1dd7115919a2453d04883595298885a725c42453d2cc07a2cc45a9247c4e55d5bc4fd095f452c5d4770e64cc9f95d284ab08b1630a704a5dc89916424698c12ac9d83d08b1b43189f31e8c87d))))
(br 115
(k 1 0 0x0)
(br 117
(k 6 26 0x3f1dd3717f5cc8f2866ac1a95f2ae54c23c6710e4ec93833a26598a9ab62348f83f92e232558a18ab1664d89b95a26e6689f)
(br 105
(k 6 19 0x10e32c358609361592749b92904e464124459652b64dc8daa62844691129c9f95d0e610e1cc938671361b43f86b11a22249c21d532be5385dc9f2ae8d9621365485ecc104f1fc3995d2ac3288f)
(br 70
(k 7 31 0x24e0548ee4ecab86b24e1b4b12862044493a1bccb1222ac3d8470ab29c0e65895f216674a784b0f611c3788115627c1591122c2787f19a0cbafa4a48c95529269cab95b08647cbd9671364dcab1620ee4089f09d29c8487d22223c970a75bc8d858aa641c438ad)
(br 71
(k 7 28 0x1561dd7742c2384890e18c21c3b8ce16c42c6f0be16d4dcc5863252274cb23e0ce1fcb107f0d64ecb795b26617c8f84716220d5f0858fe4ec9786f2de54cbd0a941c3993d057413d994dc5583f8ee21c1bd092c65987330e05e8387d4642acaf86f334334ad041a164cca991f20e1acc39632de9382ccab11b20c938ad2c61cc4394e1662743f9871625dc9b0b327c50897)
(br 141
(k 3 7 0x2be55ccf1061cc558a7)
(br 57
(k 6 24 0x4713a678990832c432c7725c3185521612e3f87b07712e4ec359530c626c9f1122042752920e06f08e679272fa1ac3d89f29226c409292a65389119a2a406b1dc972ac438a1)
(br 94
(k 5 11 0x5984188c814c831644c99e2de3d90b2740a6679360fe55849)
(br 86
(k 4 12 0x15f2cca190b2a63044589f14e3344d8ab)
(br 102
(k 5 18 0xbe9523b91126e42c1c8470aa4f43192732c5090709f5bca9849)
(k 8 28 0x3b93e0f44c87d1120ac2586b0939224644484c829c5d1714ec29c632b61ac109552164183592719c9f93a1190ce4e87e14c2247b07b0de1955304e8fe0fe4895611609e6787b2c629c8703f9430a24dc9486d10e2642589129c1fcab27622c2d8652164083d85b112204849630d21444886727cb307f10233c16c3d0c60ce9390b05b27ca10751624b88c9291621944490b0fa248438a70c110653c3aa5225cae8949621dc3d89913e19c559360cf10710e2ac8b0b656c489632cc239330d647c4d87d0f61244f8832a4166aa95f04bafa4d86314208103a4b81908a1bc2d84e982174358b31422644188912252c9b95642c0974dc4c87527e4e43e8a71364e85989723252d7d292284cf13724e1bc6505f4972aa4e8450ba1448c8470c61bc0889b0f61b42a81f24e1244888910627c4595213a0ce5982b08e1543486b0da1ec4d88129229c2748b2c4cb))))))))))))
(br 62
(k 8 32 0x22215a5d9592fa204438991422446092916231c4a45e97d0e6004b70b705099ea0929132444588aa1e41bd1905ba820c2568812340bb2964444496e2825e8472522c53f0be154858990c62344885ea72464b38ca0ea4e89f8bb2da4e4989a6ba8cb1524b49e949033c5e8792229b92d0d615a478b12ec4d85da520ca54cc4826e9685527ea9911312252838d292d564195313024f49195a5bca48711825b8398bb2520949f09b96e6988c865246c68e70750ad5d43c88d27648c9e9290c095a9892d2124e48c98d31c2c425c3a8ad13e3048c8a131c3c93a18265aca16234a5e94127a4a44f89b1961744097d2d6444ac8c15c417a2c44188d13709741c338771220c23989903b2eca784b9072be898a11625b89b9a60f6548e701a4549891165685d32225c509850be16e468512124e4b88ca4645898e04f2726393a16e88aca47c4f89b1962055d)
(br 146
(k 8 39 0xcf2465f4bd92e1668c8530ce2444485511e24e419360f4229370ba1946586f18e27c538791592641022cc9b2122643a8451891e49b89f1421940c82c4970ba4dc4fa3242c2a8c72ac1d4678cb11223c538452a4136678451221e43789f102398639a60630589065488b31c33c770aa49c8588929e47c3f8ad9a60ea4d88f1021e45390e1664a4679193ac7393a2ec5b949023c2cc9d1132dc5d92e4fc49c83099106339361768d826c97176558b7991162225090aea329b82ed091e42321fccf16e4dca48398f22280d24b8cf13a4650916e3297a16607f2741a8510d226c5d93e166508910e61272cc6591e2168d85990e10e4dcb792313a4c850a523ac2ccc71522a64442a8599021a4174c709718e4c8eb17613a3885491e26c2ccbd2ac4fcb790b2662ee949650ba2c6ad93d27221c564890da4c4dc89b1535544e43ca8217a4f81a83693f554991592a62289f8aa11131d23067112549092dccd)
(br 174
(k 8 35 0x2446994f2fa50c3c87641a9132be64c9993b27e0e5913626845489b8b311933c068a92925f416a624a4b89392dc0e87119a18e08741c8986b2be2a4558712dc3d86711e20e669091a63ac8d06791a508b5833c6388f27e5696e5f4288ca8eb22c8493925234250816e3495a684bc909272265530e211e5482dccf0f63ac34cab2342ad7117442ca19b30fe25c258390d21c4558bd03f8ab072704ad1522f433c5d30e21c0e4a110754cb714934d590b7096424b111919e18e438a90e62f4464eb1ce20e6993a0b333450cc709d424b795323252d1103488313a2222dc8d3348c86f11628423c5f21218e4c8b119e3ac5d99632aca1b440808f1325690e6240e9190a21c4548bd096234097204bd18e08e468310e6668b8a120e653c5487117a33c83a2212e33c4c84b0de22c58871102262468bd1a41021bc4e9564ec9386d29e2cc2f9191162ec508b113233c889963285d9d6aa89b)
(br 170
(br 50
(k 7 25 0x4dc8387b0ee25c5981d8ea2842b45f0ad1624fc699062b69190e12c54d1110222438810ea190711e2cca598e4e8a919616e13a549070724b431c9886596e5041c8510971c4838a0952468469122ec5099a15a33cb8831c9d11a4385111232c6688142454c25ccd0be0ec388a993211ad28468e615ab3855a1219ab888113732c448b1116348569673ac1664b88320e1cc8589d116264588ad19e464bd)
(br 184
(k 7 25 0x9b4fc988ab0f60f28389fa4646ccd1ce3046782ec9b10e1cca708f13259833cbd15617a5386399a39c9d0bb18e39c5b94204498e6c4a0a7e1148d96b1a622c5389d0e22ec598cf136144ac9520a126cb10cf17632d110a7099274eb15429c668cf20e5243c8d31762dd09)
(br 150
(k 6 23 0x43a7e4644f8890be4c43996b24650c888cb04a0d45e8989073344649b119262c2898943316464949272365bd7b21212313f564a9866a6e50c65865a5e4a44a52715b1b4b7849159212588aaa4991)
(br 42
(k 8 25 0x26d3f0ce5bcd89a52462cc678c10a98b326cbd1621422c5070cd11a1cc4d8bb19e6148c9232222c4a90ab2741569f8bd1533344d97925246491b3211e758c08eb29c4dcad92731e1fc1cc19a9f96311a2ac5488b0fe1e45396e439192d62de8885f15b26c759232b45d47582dcc719e5b4a58bd22226c7594f4fc7389394e46449d6b246a182dcad1313346c4bd092204558a70e716e4d856982107334730c748c5883986687310ebc95b13b2b6bd855d5b48c48d2f0cd52d8152427e568cf0a23045383791a0b4408890b987320e4ccad286284918ab29e0d4388a719e3044088911a5b8bc93a84821c678de1663044583792321d812ea2242649d0ab2048884e96219a49c6088b0e620c918cf22241c9b8792f431c8d06392320e53c4589d11e569752d620466a123ac73ace05b98e204448bb16626c5089d1754a48499a3accb)
(k 8 28 0xad1532f43b8c7252276479272322343985690e41c9b89d0875d44dd332960ce4eca095b23642c938b2a624cc9489baea274cd13353c030ab2568ab4dcad97329e5ec608a10962046c48d1372744d91123222491a120521c44c9962b67585bcad96318261ca096b0e6a4893a6e5642748712731c8c94f2463028388d09b33c7383386693a658c0a2217675849d3719e46446923425670a4aa6334658ab2b65044dc4dccd2a62ad810ad464b58524ad1422ac40a122de9791112748c49c9d2665d5430ad95a4dc46979096204559b11312743084689b30232d7509b424a582acb719613e6388f0f22241525b94f0a250c8d159274275092ea13a1c85b8b3212408a1a4618e8d8d59532eccd19913e5945595b2f25042582d19a2645889b23648c691371764eca585f19e2748d9232f433c659d613a21d114fc75)))))
(br 158
(k 1 0 0x0)
(br 184
(k 7 38 0x19a4c4af91f2b653c938bd05b99a32c2758b1422f539162469110334b721656c678cb1a62445989d1421a45d8b15945e89c8de444c2b4a11a2f4508cb1761a44c8b1316ba9530f26448d85ba522cacc839a324246509a204b597d0da5b4a0959)
(br 160
(k 7 30 0x9b2dc970f631cb788599129e47ca199a52c42c8c89b59c0d64b99e0b72262345088f10711c298c713e1ec5584b2d6a98811124c48889897a334731a619e3344fd6d17a10ea987b2225d8468ad3ac6144e8b31822c4759963aaea56c96949)
(br 150
(k 7 30 0x669132729f96e4643349f91ab282b4b798d32669cc38c72d64fc38889132b2b2248c4090903d99a8883353f2724e83997a13a0b7444cd212bc859539342694ca999162464a902a5654fcd324e16556c6597f22647ca7919332af82b42f89fa6eb297319627e8986d17a6948f95f24eac8ca26cb6949)
(br 178
(br 50
(k 8 27 0x2d654d431994bc9987f10e26e5b9750cd42c152c69a5266244559754c412e668a227e3482a49d4441fcb105599a46848976167564bd0b7152bc85e8334a9564838b11ce2b25ba720cd4e43498922253d5f13f4a432cd308712232c5d8a116e5ad1909b850d752669f92f564af8a91a6624b399108396ecc9851315ec0e45bcb719a948a9a321431562dc69a6e4ec9f9952f24c4bf95b11a2e923087444ad0ad0245232acc89853342a8d29522b6c6846a620a9252c6b62284678b12722165ea9219a2f509)
(k 8 30 0x1592666349b99129e4ec9181d332144144bd06f2342342aa9217a5b84d95a2c6c089c8a14a44e57d19d1432b57508d0ad144cd0f2292849110889812345b846ac65f49da6203c96e1bc6042d0b7124da95a284a99891755e456466b3a12c4c4bd3222742b4c8a522f22e80158510b334949372ea6740ea720b75e49886a33acc83355948c3354909d42430a564c7332644be937252424ceb1a15a1424e8bd2fab689b8552ea275114fc4cc9893b3022345e8cf2224245b85531a50c2753946475))
(k 6 22 0x1624646785b56b1625e83a8b114e4683a96e2b694a72714d097d21244427c54c9b96d26653cc98cd4fcb794b13f4a41d5390ad4c48882b53f5f40cd42cad14218c888991622884f8b72f45f499abe15a69ab2ba949))))))))))))
(br 184
(br 132
(k 1 0 0x0)
(br 137
(k 1 0 0x0)
(br 88
(k 3 4 0xbd16a4a53d)
(br 117
(k 2 3 0x4a4668cb)
(br 158
(br 72
(k 5 24 0x2dd4b0c54ec8d88b2461ec4d88f18225c1e8bb1962cc2a9594a43c8cf1566e4b48a1)
(br 136
(k 7 24 0x9b81cc8b3148d89d0a52142cd3109b2626986295632c2d4bb2ba33c6389704a49b96e5a89910a20c59933286274478c72da6e49891b33419a5a8a506691e47c538669362148d1322746785598e14aae90e26211a1664f99a17566c8510e5b4a99ad30abe8948cda6247caf9ad232624bb9792ba6558d04d96a3c89192923634c98ab21752f555)
(k 8 30 0x554a08b512912949ca98511291f4558c72344a44a49b264978890b52625993f0d6a62555651a3614d898d302544b498a4e49991b2b20ada5eb197f32618a1542945a8ce284aa8bdade5f59736652c4a49d30a5a43c862a7e2ba654b2937362614c094b5b45d45bb1214aa7852a722de5b51b0a516a1c4b4985564998948cb2aa53cc29692722ec4ea4e5e4af99a50c5e8a88294c52d26d4c29751435553b2ca32c638bb1a61e41554115625c2c69491b11a34c4e87924e25c678bb19631d3109b9272ca4c4a396329e25c639292ea5990a2840f62ac8d94a21c9496a8c858c6294f31a29e468b523e9485a9964cca09792be50cc09692a22f523)))
(k 1 0 0x0))))))
(br 146
(br 179
(br 94
(k 8 27 0x7b028a161ec5d8378d24796658c0dcad97d2c64cc9193f1164c44193608f0bb54cb327e194458692fa25498a9e176334810ae1764dca390b0ce3b8598f20ad9692465249b27e4ccafa124c43285710631e9389f26e1ec5292e0b6aa65bcb327e48cb297d0f253c5288350c26c7313147c1ec424bb29c2ccad82d93a15d130424aeafa544938b7a322b6b49551434c44c89f27e1449b26e52c4244d916286858419660475bc5986714e2f842ca51940e64e8f62ca49ca0931226348379372eccf0858bb232315090f244c66a360d226c3c87119a27cab)
(br 115
(k 1 0 0x0)
(br 102
(k 7 27 0x13a224a986312a26c418770cb236254a48830ee60ccb87b10c4791f27c2b89704093712225c9f14a23cab0aa16625e85a4e1cc27c949762162ec479321c41562cca50992748d8452a446c3384f93a1dc9189128e2a45d8919561cc4c8793142ec2a4670ab1e4509410ca14220c810b61cc58d430ab25c4c91f13a438505131125643d95f19623c4b8632220f625c4e91b2a4328b30f22849398e0bb264eb)
(k 8 38 0x11e16c679090ae1cc548d30949392864fcb195f29e5bc4096644c2cd091521e4398d328e4455d08f1ec34c679362b2a9853a3619e0a72946795f28e44c88aba1e499062a62b282cca52524f89708998a558508c51d40f623c888c55749505bcb30b344c938732944b85995226c1365994f21249c8886513e25c488de21c558988b1232698a10f24e829cb3212444948ab2d40b523c888cf25225cb303b84d29e29ca52ac2749f10b26629c6993f15949c20d312262acb109d0da4a9960da5d8ae98e09913e2d439adaa085f4b312e29ca591b29e464628cb0d248c888790a52a62a6888490ae24e4e86926e46c9f9652465a8bb18e5044c8ab2529e84e840a8233ceb))))
(br 159
(k 8 33 0x1312942f52f0e23144389f1a66245d88130211e32cab13954c46d4923ebe85e85ea2654c2a8d3196a085896a11ea785b5532dc54c691532449e8a98a93321665e85d9412dc989491964bccd1ce05e9432dccd4dc09744d7d16e91862866cc5334be89d0c52a4af9510e234ca19332ba4f44898e18a7583ac33499314508cb16a1d616a65cc52da32c6393e1564b9850629d6a88711a62c4678c296e9482f4c51332dcb59972a257c9182dcab44c274cf2862b69b84397639c6591b18e84814f32c2f8c71761ac418b3594918a7ad629ebb99d30a4f4a395d0a508a2f4bb93d28e575892f61ec2ac8f99f0f62eca1977106a99b52be6689b0b75f428e2dc51cab54c2f4bb0c50ea63862afa1564d95f19e26e6587f4243124b454d432126742649d1431e44dcb516326d653020bd624a1aba19a9e97d262cc86684d94a645290a534d11)
(br 169
(br 117
(k 4 9 0x18a9494a0baa089927a5f43a8cf)
(br 102
(k 8 22 0x4b4971021e44896e4a44f84789125e4a425c9b0b7314548450ba0d620ca521613a445271370812dd4114116e4396611e25c4e91b0ae21c12e598550e23145b90244842c5b9471060bcb311104096e5290e3363b85591e44c8f85992e17a4a44793613e8d8952823389785e92e294559322b64dc25c6f06e2c6b68a909b50c26cab0ce42c2285708f21c2dc7710920c25c2dd5b13652c508a912a46c6d09727c898e60872cc7b0c516e16525c9908927c3d8a9252638e7)
(br 158
(k 7 28 0x25a5898917a3144bcad8a25444488115b14ae2879163284085191092fa67817d26c738c710e34c5b8ab0e2205890d250cae9952a21e50916464cc591125a4cc5655b29658c9baca16f3262ac4b94b294638c52321e98d0c5244594ac96323e6254927226494941)
(k 8 27 0x4f8a1b3213a4d94a2547385ccb323ebb8aca5a2245d8c716d314ca85a89518aa08b699e25a4e45284da9e2749796b316136a18a496350429c830b542c3c9372f42954b097aba48a4e5f4b29292b611614a2cc6d0cf274274972925042dc33c730732be4e91b0b61e4bd03d8b32f4bb0adab22142c4cf2925045d90e13a33c6b55d4a4292104b292f2720e6ad85b2f4b48554b44b41d4bd2542f4528a731416eac9650a72743c89525a25c5d92239c4a4ac8b112a1ccc744c2b2858732c65d4bd95f16e25c9389b226654968a792d2f664cb995b1a6216ba91951cc28444a3aba31cada860349662dcbd19e2956515d5544dca1aa22ba42c8c95f2de554c291124ea5816657cbd4b4388d321650ca8a922ea1a69688cab631ca8a6602b16a88b1a04d9665dc679270854448591912f5f4bd0bd2545088712231d6d03986931222c3a8b510a5dd112aa174a495d1112942f49d31509))))
(br 174
(br 117
(k 3 4 0x1dca513a1562ecc5)
(br 136
(k 6 17 0xab0b3262668852ee31c31c5d0b728e25cbb91956c678698cb1632dca50a391e5a884aaa16a9e81dc6399a2d54b0c729e93819cb54a42d57d)
(k 8 26 0x2c439c544b114e4e49d0a221442d371132d4b58bb18a2dc4dccd0a54f4dc8194a526e3481526793a6e4289370d270432c5d8c519a2ea8e4b42ca2ca979661cc898cd12e27a5f49c9510e65b452a8e5ac116be90b33c424669132dcbd14725e408a7889a8e1b4968314a48cb2962f4aaafa9793d1693344093249c286598cb24e2864cc23d270cb96e5d43489912734c5a4852ca3624ea6e13ec989517624e5a87b1ce85865885a6e39ca1a5e10917a2dc54a6e296a391f2866783d9096141474dcb789b2c62a4c297b30647c9c9432957d1391471964ea260c389f2ac698cf3721b4938b28cd0b165c1e9a14dc4a8e742c5d93334a1a45e95125a98ab21626381a41dc27cb75641dd9b4c438833b121568983398a184d296d04e99a508a3a3219a5fcb50a116e9e8aa850a7ab7853d3127251c9995b61464ccf05b94a4c45aaa234d29)))
(k 8 30 0x1560912acd0849132134c688b1a629c4286d13e27a2dca88d311663493ade528bb23633c7389c9552c4122ac94b2724c4d08a92866257d0174cd26541047a12594be8ab2862a4898eb2622886649905a174848910a25f4c704d88d9326685598e29c488cf0ab294504738a12dc4f57d16240826248d413347597d1314b43698a42c3a84b87b04b96656cc78794244c8950c622c4189c8ee0eea191f0b744c9885997627c44ca7165282334898e619a8d83d99e09e9397a10a14a5b87112a31412e669d617b2648da6219a5a87516222c858d32a25f529)))))
(br 150
(br 159
(k 7 21 0x2ac54c6296633c5d931292204b08cb1a631c9b8a928216a2864c4cd0b731483865aaa2549d89d15533c408988ab2ec574335071665e427ccb28e4f4aa8668ab2ecc70b718a33c4e85a9763e83e8c52f409b50cbfa12564adaa614358cb58830fa64c6785b99622c5d9591625dcaa9534dc69a224e408d2ac222234b52921546285d29e48cb71662745089504e93e29e558cb20418a5d8b7264cd30a34d29)
(br 169
(k 8 25 0x8988123e29ca88d30ad2345882345894923e1b4652dca789d4a4849692fa09544ca786d2aa49c255092f4129254cf26e1144246529e2a4a88d35645545889d1092f44897d15259819e26d5512a24455a5225cd28a90c71ec6995f286544b497d17a4c82b44ba862aa9393b1364f5110953042ec569432fa564888b717a2cd4111110925c9385494e23ebb9392a24641a52907b5043684b9622325b88d0ad88323229cc286f2d64b9651665f4a088d1528989388d26e2ac9d93930411a609a639cb514713e4ec2184c8a2166235a12321b4304b28452dcb58cd0992da88888ad2222be8bd111424c50212ad9762cc548b5444ac89719a22226c388a70fa49ca093d12a24eac9652f426cc122633c489392a247c89)
(br 148
(k 7 24 0x2ed13088a4e22c8c96d1131135ecb71a62ac6596a69425d651075d441d551191ec63c4d95156c4e8308a48cb15a284918692d4254bb0b709941c5513a12a2285a8ca66841c9f0e21b44089914e20e5688b12a15a6393d13a2c44d8cb1a69d86688896a59829c69927574918bb09d1f448c1a4cd24e5b8599020e649d3b1361b48898a12a12a668ae82d89b2346998a1549105ba4e608a491909149ccf)
(k 8 29 0x2556f4445a85105a16a2e85ab324bc4093757452488845282154bd12f1491072b634c5495124e5a465a8e33cb110248ca093b13a4c488ab20b34249daca23217a8492311a5d42753b44c0d32b50908a23491941232204b298e2440ad25418ea193d136b28bb16a2cc2348f0c741c9788893a4255d0b316a444bd1494dcaa99a21212e424ad86692a5d469d5516214312a56cab94127632afa26c2acb510216a5e87d27a889392a25245049d08a2228c9230aac28849312da5249389d19a244438d31ce31c8898a063821254b29c52266a44893718a5545eaba4c8444568b11665cd5d16e0b40cb2355d1622ccb68891825a9512be4bc9185508a264aa8c52cab091b))))
(br 158
(br 98
(k 8 27 0x598379514bc4c51b2f4464d3282234738c71372dc4c5330bb47c669391021661312cd9926e6244653b2c25b4a097d15b0ce468b506d2a6698989761366089898e1669ca5211f5f44dcbd19a1a4638814fc4fc4a45d91f25e09b23e948be2cc5298d302989532de50ca89691122f49913118e2dca187117a5fd2317513f30257cbb9472da53c22ca72362aaa5855976695310512d4a98710bea7e5b4d28d316e54c4495514e9b88da6626e8f866a8214a8c86695b282918ad8bba3250d3b4445f4a08b50f25a49c85297aa48a092f2325ecaf86b26e2ec9d9232924245e8ae96e9389185d1024fca49532322eceb)
(br 102
(k 8 32 0x2ca54c9fac66244185748d2ce54cc493b0aa1fc4799b5d48d8a113a52856858c8d15ac99232ce1f44f91b1425a82dca52cc2285990a11a7585b97631d292be2f40855ed290cb47c9b88f84a4cb2949196d1665b95f0a54c45ed1b09d0b523e4c4b71662ecab0ad966b38c74442148d9231c42dcb69812f22d4c288132a1774a5752a657d390a526218e9192f2aa5d4a993950c2cc658eb1066245d9852722745ea4e17a49c5281b52f2aa46c389664dc7388d16e31d090658b32369487d0e2614508c690a2b4b28bd0f25a4758bb1ce31caf8992824e549)
(k 7 39 0x1370a74bd0929e444ba9552f49c85293f2964e48c96118e32ca7abe0a9a125ea8e14ec2804b97a528791425b417a4e96a5dc56a5e53c39883424565310bd2acb0898a36544388c71a623417a849624dc65ace1768f84c51923e4446396126e2844695516aae92308f9592fa1064289d2362fa6787911a554a39692f42f4b12464c463a7605e94a9794f266584638cb26e34c5b95152444499046d112f54104256f2924c4bd49c51c919d621c48929)))
(k 1 0 0x0)))))))
(br 99
(br 174
(br 101
(br 106
(k 8 25 0xde4b49b862a1251c4fc989151622ad1313b2a4454848a94142e2654ac9052aa5b4589276e45b52d1428e8a7961544af8988988da4e43e8989554749f90522a51cd305a54d53ca39632264bc8e90914f4c49484a96257ca8a4a34e24a25e938825fd4308ead24243e9472b23148292712e5c4aa859a72544a08cd048ae634c8e94f2a29289392d23a3d8ca27e0ca8a91a2625b48290923a5545495f24a2621229baa2152564929654bc4757912960c5454f17950c29e92a8e24e4c4a1a2a22a3345d08a9521c43c89891a49d131474fc2c4bb0cd0992bcb30cd14347423513212408ee069a2a4bc9389d272544a09290631ecaf06f25a5053111524c49c9716631e114cd1412053d)
(br 130
(k 7 20 0x25ca682a49d47424c2c44586f0a2285252e41c489a2a1252a4b314917c2cc8a8971a420449c992bc22a4a89d27c2753d09d29a15e5987322a318578692ac2bc0e293a12a883887910212e3e96e24e2bc3b83e8b131e24eb09712228a8144b90e24456909d1a45dd370775342bc8e8da468a092726629ca889f0fa12a8491d0be1844689915e454c5)
(br 88
(k 5 16 0xa912d50c2e4d30ba1ed151220f68c8410d31a42888a8fa1322f8489661028493d)
(k 8 29 0x4c84a48e9220f42cca71314f4204a928223a5c8598ba628698f612d475150c523a5781a48e98a454408409722bc888a92dc508474c50f65588a849a3a1747305f1221c4a889f1421ecac94127a4281149916e174ac94d102504548a10651ec7d0a91324b850911226424a498d2724ec979812e24c4c187d2824b4b09512de51c2893d10a4544c8da26213e4c43085f1561cc38a2a62ca087d04898a1f4579412642043089923a3683990a1ec474650af4f4508a906f10a1ecb922225c8d0584169432bcac85d2e259426446a262223294d0fa1ec4fa2a284489192125044e8812542626294329a4cc89827e9494725e62a5a6145c41bd412664c418a3b93242450a3a12716e8e929564252598992542864aa2213f26250c4a8ab3160ae62d3316527c25d6f4445095b0770b32b6554b70b32b6a7927474978b2a7a31431529494cd))))
(br 131
(br 130
(br 137
(k 7 17 0x4c84e92658424d510d259435a4884895246848a72296938a599e1162964e96e2b62754115117227e5b92d142282938a5ace5245ed6105d932b689695211a2e54f1f429c5f09916e31a6288519e354338a91cc4e4c09412f42dc6044898a2a4a892730633caf)
(k 8 28 0x3e840848adaad83eb0a14ea485b83295250850af259caa829c314bb244418a110a2743d9bd09158c4a8a91a693810a4ca4e5989d95b1325f44dc69a4ea785391d2f24e4a8848ab2504389772c653c88862966348c09412f423a9d929222284b889daa22c2a68b9a7214e9e941045a524e4a096b54cbb85ec5b57318a5dd3b4bcc581ccd39532ee5453b34634ca7a4e59cb193f0b1a4ea5812c4592a4f4ce8b72e227a9796729625ea4a660a72963d8932d634cc89a360c5644f4a791d52d7f13b29e4bc9f8a487152c24d1d2a6276948a12f62d89389533caf15b0d2891166949794ecc589daf616e308ad9422763893d0c5454a989da6613b235110f606756cb597b30225488952276af95915b1266988a99e29e4754b09f28252cb196f266126ad8d319e9784dc5ba8253c9e8712224ccbd17613e4ec4f54b28229c4f5bd0a72cc5d8d349cb9))
(br 138
(k 8 22 0x9885c91a1328885d08d0ad91a2d87b13e2b63785d0cf5342344c94233216d132b4235710471722348108d25225a938d32322288894d5844457904596e4744b8530ad29c258bb0ad1ec3e89f1321144089324427c6789324e4284f8af0d62a4568b70a7a524c45c8ad2f21845356127e468b09690821449e8ad24e2a45d08d19429c569612642bcd31766281165794d2f6948234af13e244a5932132b287b0a12ec6784096e2a427d112f22145c8e213e1264685d34225c378810a9276c8862a9a2e2bc84c4991f41bcad1314a44ed81127262b088e8a9a4e0fa69913152508bb3545ec53c5688f2caa597510a4fc358bb12e2e44591916e314b3)
(br 106
(k 8 27 0x2862824a4af09622caf92715b34cbc96f474998710adb225e4a59432446844118f26e4bc9497b29a1c4504d32be50c475272ca4cd8111d16d5047d14d2aa2ccc096d082b088988993b58469187126a78408a58de66844ca12861942ed2d3161eca5941276ac8645415f44ec2642997f0f21bc3e9272bd51023d6b2346691325e49c5d94f2b262ca595f2862a4be8d325a988474ad849af2c897d2260842f45129a13ab086291a2cc245272aa104c08398d315950c3e95f24ea084754118a254b088d24e44c6114159412d310bea6238828aa284856d3b1765653d)
(br 170
(k 7 21 0xb58b731e5c44988103488d504b89612a21b45487111d20429c498994a4152a087129e4e4ce9731946998a2e2474bd13b262888409422fe4c4b59332b64bc389290af544408a12c2968409611424cc9e8bd3341bc668bd22229c8504522242495)
(br 98
(k 8 24 0x4c453c899092fa1c44a52f2ca2cc5d95f03888119a57c5691a264bc9652d29d9912620a236a469295040a2a097a968988811663294b03caca5347057927e5f42e84ec8d30240898ad24b42443d1091162d8b5ade36a595910b71840e620889902a081cc790a72124986b144a584880ec8d1cc1f48127e2ed5b049a8223456c9132e5e4c18813165ecb78a789322c3b8530d61265994b1bc2ec4985ba620931ccc79321442e5090792f4208988c22b60c2c888b5046547416163cc29652f69d93f3626048c89da821725d88b2a253c2ed312122825e94b0ca9e82e4488af24cd3)
(k 7 29 0x15e56c8495f1422642bd652961ac6145e9752ca5d99a14e8e863040b0a548b31a61852e466909274a89190bd0b311d4449d17217a3e85e9511728484aa82204594991944b431826456cd314257ca7913276234a08ca214668bd5942224aa4e2a4a88889414645054d06f17a4b49f2b40bb244b78530d61f44989729223c30859474d088d2665c4a891103a54c9c85093a2cc388cd2825b8215191653353d))))))
(br 137
(br 138
(k 7 20 0x1743784ca5e0994bc3897d2a69f84ca9651c20c132b691e1ac598a72e25cc21cbb1261c53b0a9286a78355591524bc98a4a0ad2a69686715e25a8296e021cc7876634b98a75b48d12e0ee4184695652c5d8b34a45ec2353b1625642351d16e14c6b43184e1312dc948822869289da5e15a4791615a276a79911694bca3943199143354338b9afa5dcb892f2ea98898849a8696894a4a4fcc50e995e53d27015a57a8e9497525a50d19)
(br 167
(k 6 18 0x2b20de2ac66a3a2de929291715441c49515a15a8c8e72cca388e9712722c45e965332584849530d54a48c9471cead8042949692a682971029d712cd1d21251c475250e7464c50ab23452d27)
(br 103
(k 7 18 0x1412a2292358a8a7ead9473164dc4a54b15b2a24a498aca19a2f45694109d414b70579091cd2715b2a29c8988a58ad9522daf62965049c96b25ea180caa5a3a4b5190870a924c8c83e96e1c4bb0b71aa2545d8b31521c53b)
(br 89
(k 7 23 0x35465614928a112a184539091621c4b685484714b2dc771415849486aa4e54456c9293125e5449392926e2eca59474642ac0de8e9265949d9471aa544205411ce628b28b12b449c8480528e2049f99710a2549286a88e21c9908b2524943145490210e5b895087184b889d1191ce1dcaf0e21ce489510ad2c4194b90c524a6686293229cb08ba17622c9f92f3264ecad92512a3144742dc388de0e2928329aa07a3b92914ec289912758505)
(k 8 23 0x1371723b86a91a2a2988a894e3142623ba86177415272de13f2ca1cc771aa5a54765c9d95b12d0b10d224c5b85315650c9f91d25cb795b06d13924e494971562546a8ca2a29d8a898a2fa4ec6aa6226253898a52c28132328514742a4852822541b4d505d17c2dd6d31a5bc93898a1254447496a5211d1294dcb18d5296184ba92f24e50c9f98d30698898a125bca898a51cad0b29294944e55326e18a84896a762a29f9055cc28296826497424b892919a2b46a896a6228e4c543152b089684c45ba868e99b24e5dc595532a24a42a6ada821654758f29625e52d2514b51d19)))))
(br 89
(br 167
(k 8 24 0x354cd22a379370be12a5c9510938de828a593d0d556ca89290a395b24d0515b4745445f2de2a256c6b1769280992746f1264542882b2bc3c8bb29c2744c9220491769393b4240ba388a12624754306f07b096214ad82b1c42a48e9761325686b21c20a939430a12e4b110922c1e51905652509a2544889d2965488b2322642f8690b6286849292a22b4ab1ce09119a39c40a4a4543484e95a1564c892a1222cb70af0d21522149392628e24e439322125b89895610e10eb8a3a0d2474b917123a6683c94b0992ec3592239cc5)
(br 46
(k 7 26 0x24e334438a599e19a274a58d561494a4a184335490a92868e832ab665c2e53d27620ab091511d2b4738348d52c4125334a92ac1628ea3220a474668e731411e4e86f15a334b7057a765941dd1d1273143149524a2ac990c505598a33c4c8b115e8e9112b25445b91620a3544e86a99e4543b89908b474588952322aca7)
(br 156
(k 6 19 0xc546421d430812bc4dd7725e5b45894712a4149489299a286ac866ae624a988b9892aa2938459294ec5ec5c88b0e22549d8c51314f48c8bb12e2aca7)
(br 35
(k 8 23 0x24e19a2ec4a8d391650c53849ada9d8928cd2824148a8b9a5e4648e92752c18a48ab621224a669aa2c61515dc938ad29a54c9689927eb98a5a8666c849b35fc116d38cd1ce5dc6284b1761bc5f16514e2ecadace1aa2c4829314dc56c6687b22a354378a724a4149689697623a4c866a1211d0992b4c52be2a44dd270932e4a18cd22216e8a8a74ed9108f13b2b620c932b218a5387715a0963546f22222c12516c932321dc5683f1ce33d432bc4bcb1911296534c39512a61025785d87b12e2645891123258c488851272b48a8e730ea1850d090a72146289323a0de568cd2829d8498d509a458a894325e39d5b16e2324f49696f2c254d771431aa564739772be12c378c517c102ad92729669ccb96f14b33c24ca71ce22224c99127564378bb59d7b)
(k 8 27 0x15e9785387041b51c5891d0588368c88490215ea8ab62cabf86b04b56551c409762323895f1195cc458c297328e9d86691d52c56d3f13d19a2b48c8978364fca998b23ad38548cd29a54ca393f3122b4a091d2525b4af93d5641ecac88e8d50ee22c5687b0932ac104870992848a8508991c4a48354712556512523a4082bc43aca5488ea321024ecb150c2ce17d5b0d60be559a711524ac896f05b5fc9f95308657c5c91917622c6f143125143335651254b421d5322a2549493f0e2544459051435cca593b44410615a1e8a913a3343baca5b84749119a9b81ed4309e4546a97f14e2bc29d6320a23c4b8e70de2dd27)))))
(br 83
(br 87
(k 8 28 0x1ec15249c98a4a2b4a191507b5949c93b04b3142f4ad8864189912a4144654f10522a4c44995b053c6d22223c3087712c2f07b4648d0368962383d8ad27611e49cd507b1aa9883da9e0f63c8a7a0a2886a90517c12c494554d513a4ec7b0f229e8285ea320a66284c93918c4a8de1aa5089491d16752c488932b6074178ad15b4ec8c8a5a2a2765087912a67856ca19aa4442f89520a6984f4d522a53458871232204928bd0de15218c7b04b3144550510622a5083cace3989d8ad17a5648e9052721dcb39255ac4ec9e9252b22f4a690908d474234499594c41066a8a219e3c87b1592b4354a108891a5449294d4148b)
(k 8 25 0x10428959132096ad8378a12ec53d3b14f45424c610a117424c829592c4232a687715b454811672b62ec2653b096b5833c53c298d61dd1d27a44453c4c433a768a88aa320833552512d0ad4ec92a4e11123a9687710a5d83792a11d454a10c51e41266285114233c4a91122c18a3c8d552c27c458679064e833d3711a5ecb48d323a56c9d8a6a9e828218791764b9220ad4c4354d32ac63c46858a3220c7b0a7a2211a82822d051224e92914d19e8e8a6aea2ea24e92a6224aa8846ac220a6988e9112b42a42c49e8cf34c9293145414449d152761049e86d3145d9722a20ee3193b13112e0eeb493b13153cd508b2626984aa320a392aa6931292544319192b4aa93d1734144f4c5098a5a1ec4c5251514f42351d11d46463c9798aad82593b0bc95aad91933d09))
(br 155
(br 59
(k 8 28 0x18a15a489391aa335312ce5a45acab2e654cc7835a7e66c3784314b17c2441cccd10626252c4b27e2ac2ac5f03999acdaee0da15a9890e11d5ac6292f24a5e4a893d2e474c2e49892621c9f9390be10d9f0465312b2a5a9e2960d320ab58792f24f4b19511749684309374c9c85f10653d271271274b42b4c52322a4334b709754453cb29514c417c3689752c4746291618a5c97629aa38a894329e58c9ea121975944086f0da5542e9251334e46a8bbaf25444e5052a64f44c51928e2ee8494f62c27247482b5a1aa2e85f08e644668730bb64c6454b212045a3ac590919abc8b187316ccf)
(k 8 22 0x498ca4ecb702e9322dc4e85d93e06d2b4d509f494c505f2764586313f09f4c47116213b1b4a9109234234a10848da82849493ae62b49711d29a2aa18a8e95a23a428b0a0a2a4730ada7e16e9897315b49445856a122e4d30cd172594b186311a4bcad94f21216e5a48b18a34c4993b4f424c5b96924e1b447525093122b293d28e8c8b982e93d424a08ad0c54a4998a68ad4c435484ac205b425190a9a4a266828c5262938679310e249c5e8b916e2a4629054ec232989561aa2c42826693e2744c84b9522765e84b16517a5548296e18a4988113f284558b947483))
(br 161
(k 8 21 0xb733c2aa3d96b4749f8889412a6474b79332d6a68a10a122c558474468991564c46556c5ccc2a76156254989aa1aa4c53d08899a3556106a9312228483d8ab334234bd1162dc8ea5a13b254ac91d4544545ea3217b1a62342b8f612a3590909522c22c3db0e05d65c39c6b19e9d834d2d266ad84451d27a8c857877266264424871725646689da4ea382e8392ac29a8a88d05d194b28459322625e8c58ee0ca33c450732ac8496e5681229fa3a272989271ce212a982fa762764c4bd11d29ab288c91d27a4e42e969212a089d92751cc5)
(br 138
(k 7 20 0x34c19c4b4989a69d89126662c9288b0b71722a4c512527a4cc489113163544c93114c2a45c8b727e22c4b04c91a2b29e9311ce578459a32e662d5f15b0d322c6b08eaf627a4c4d51624145c8951222b69f88b1ec2c498a3216293826639caf1aadd93d24a4654b0b90a147493919162254bb)
(k 8 19 0x928b0a924ed4d27a25a0b934d2507b5449e83998a23a17a928c510a8c8535252dd5b08d0af2a43984a93f2c4508b915b27e4647113f1acaf8c516e258b292523a4cc34da12a2c584fc82ab6a58369252e257c889832320d64f469a7e4582544949c5ec9498b2ca2228e94b2a22aa9e95913321459525129354738b985cb166982648b1ce5dc2f062a76664b092921216ea68851aa4f42dd25162ad824a578b719a684b090956ca893d222594d388e8d52324f4428b14a460cb9ab21721b46b24d3109898a0fa5e8a684f98a2f87b0c52e4314cd12a0f6bc86295217a3347107b1521443297912a6a8b10ad284bb)))))))))
(br 159
(br 132
(k 8 25 0x2b48e85911d1f4b284530a5c418cd560450c558b724a22c4797a25425c628e24b456ca785690e26e5b8388d6166d98b90965dc9d88f19644c2dcbd20a0de4f45052d22650c114d524a13e2c84c8ca0d2504bd09f414244b90bd2ac4b495314bb09e92d1428396305c59f17cb197325a6584b2ee20c32caf57c11d0aa4193125e46c9d88b29e1dd8118144c8391a0b22f43888d37a525510b7020c9715e314a7a861064691309718a598b584b31a33ccd98320e44c5996e48c57d3b0629aa565471255440c26a996c08da1964e82f6568f62f45596b29e504258a10ab4dc8988f2760e25c855835a765b8474b7059594b694930a2bca08b914256c3287112a354cb0d516e4948e941276598898ae22667889a3615a2aca484f97a1c45985592a2e4509760570d64cca085593a888bb0ca4f4ad88d0f21b4b69492aa5c42cc4688911e264aa949474c50d551ccd)
(br 146
(br 137
(k 8 26 0x282a39aa4b4a916e14109122585274a486a92a2365a4b286b286106679311322ec5599a1125cca09430be22c318bb2f40cd225412fa3542258112a4158d0a39124bce099913250ca989520a524a11892c450c5d91b19622ccbaf605ba824492310e2645c86112a6ec4892f2a6644508559625ccb69a95e42f446c5bae62c450d311c417acb8911414146a8a0a36282a988d8e232ea197b3522c46648d8d55cc4bca3a623b8224b717a3545885f2862cc2ed2353c4c5150a920a4bcc6aa21562fa1324756553c5c97922a17aa886ab7616e988a0aa62a2d492f0b34145054708b08f2ec6586b5ccc5)
(br 101
(k 7 23 0xc88d52624a4979512ea18a56caf12a2629688e90a29e3e8b114f194265110b49332a49c88512e1dc9d0c51aca38889ab5cc53c2dc9d1025cc5d89528e5c8628b1139355150699aa444a88c54f44ccb59110888ba2ec509392aa5256518757c4a8d52b623a97899a4616ea396d0811aa16e53d6915e0d6b195f2da51c50a9a26ea08b995b3724f45099b4a4cd)
(k 8 25 0x1321761dc5315209c4a85f2be09f0b721c8f3141ac4a95130e6cc83041b3ea1862ac61522ec388f626e6981dcb995127a335372c61ec3599e1064c4448bb30a1124894914f2545e9561c934e99855a2a544a097d25234c2585b2a62863d9633264e48d94b2e633caf25e19a1ec5b8628a90b753ca48b12f68e8ab15e0a7a3a1ac4488522a4785b95e6992f2be162a185caa216b16ed98ab31e5b4a88af0d650caf92f4c42dc3dac6ad94714308930a2822c45c9672a55b2ee19a9b8b1ae64544743555b4c448c988e22e6948504af9a72a658ca9236a389791d4f41ce2a4872ec56c5f2a21aa2624e95129a44491895286a781764c89d474254ab0b7244578b9314b3)))
(br 160
(k 8 21 0x4b4525652e2714da8852b634cc2907262354a893b4a43351114f0d512d6d5970b4afac29392be2fea989ca3613b2cd552d630a6585c8cd16e2a4aaa6e27214f1f53741c4ec9c95305ea6ed092d2b62a64ed7b13734c1aa9da0e0c55b4be97b1f44b4a79851965256b12d30a5d4a695562456d5f1551375d5590e299a88844d850f646c698ad1aa91af218a1765c88510e262a78839aa2bc66a5226e196cb9552b62bc9d88725a99a3a26e22c2dd3315644c318bb1370ee2bc9c91b25e5484796b252b2889aa244446d470b75ec15296854a3a534a892f25259857abe2b66042051312941c4a54b1375945495126651c8898a25a4cc9797b2362ac9d8af34d05)
(br 153
(k 8 22 0x2b22622b28e84b4af5345e899162354429561aced8548cd0bba3a2dc21c629564186297623a2accda9e1428285b88d9065c823abbada9882adb350c245514dc2d65593d20a6eca786b58c474bd8c0a3669863c57af6204af8f620a46c3d91515ead93b08b1761ac5499309e9315645c8b111a12ca88c510a0d6408a89162dc0665b8bd1322c4bb53c1eccd08720c8f1291154744c4194d51154f4a495e0da322235150f23489692e15642858d31254554b289513d4546294d29216e9485b8fa2c2c28a11433544dc44898b4e1f44c91528e48c9788aac2524a9334608668d52625d84c5152c44a4629370cd25c9794311a2146a8c1162664a888b1224e85448929e53432a7619a2745d8a910a4bc3d8952e4cb111056d3b1062c4af4545b4a792d25e59c9e89d4144542dd3b0c5184b911164c4289707b0d523c5c4b73342e49d97619a3584b5112f507)
(br 163
(k 1 1 0x115)
(br 167
(br 43
(k 5 11 0xa99051652f22ad1d0ab50c4b4af17946ca88870c51168387b)
(br 93
(k 7 29 0x23a0de989812e25549e9612461ec4094d2524443897711633419616c8f1551e4a691120e23a3b88e9520ee228569165b8474d527a534948ad2ee1a43d91112222cb302dccd26e3541c9964c43888507b2a42d88720e4f822a2993d19a1e46f2e4444bd12a2c4474a10951422a54308b1324c4489432aca88e7)
(k 8 31 0x23a6582185251d15e4543899f1bc3383d8be52c6686993e4dc258b29851aa5ac8a87b1622a4bd987276524cb1cead82dc94ab655865a8654447434c8aa524449d8cd03888d56c88956544a1b2e13243850ccb0cb4a4770ab44c4b454d3925223c9b9812a22ac8b069b662bc558b70568b71722c4259a64446696b15650c564ad996219072a29884c856cb711618a438b1131354a888669c32c55aee13254857a8639ca596611619623cb70f61620c532c234b9474a893e11e898ad90e0b71524b4b193116650ccb334738cb8d3122558698b72625445954320eb5854cb71162c4a8931276888d60d332e478d52aa5ac8893716622d1b0ad8ab1bca88b934e2bc6987d2865dc7388b0bc196a18ab25254523)))
(k 8 25 0x2be9883044a83b346585074ec5c93936650cdf97310758c0784b16360c9b8871510b71625446b5dc2ac2f04ed072526bcb99670eed585097646c9193909621c5713733c23a564a682f50c9d95123623ca494b0ae5784449da5a1020b7204bb10756c3b88d1622aa56571083976a485d8a4ad2568969528e84452d5844741a660d1d12a32c3b9021749e84b0bb48c56d694bc4442ed4946ca8825822c6595e2191b17648c9b865aee26e4396311512d0838868eab69d9515ac584989492464f441c698871431525693d0ab3151d22212ecb9512521782922ed1d29654d792ce23a9791b11348c41d3110e10257883a7a544948ae16e4dc598711a656ca89291374c4cf0bb41499)))))))
(br 179
(br 101
(br 106
(k 8 27 0x2244744c54f3221942a4a12a226294869a4e1e4469472444747b11d2ec614ab12525448c49c7d11a51d1311323a27cad9510be2ec46892a4e1e46d09123a349551134140f24892e29a156338a79232a4458bb16234c93a2a2cc0e40de9492512a58c1bd1d25e50c7724e4cc0a8628a914c2a4410992cc4749290214e4cc8292f2ee25ea38ba24e44c8e9552a2504408ca1294755b2bc24c1bc929152fe1dc454af13213a418972a43c87d07949c1025797527a1e53311a08306f1dc4c84112225ca92c24f4ab13d1c49483c97666829c6d0fa2bc2245999a2745884114347449c770a68da4c5511551c509)
(br 130
(k 7 27 0x49c8983789288d3145d82886f10a2042396d22a25ca48550fa23449ca114f564305130650ee56c979523323055f0e64989793d34cb903c98a44cb694d0c627a3885f0c234ca48bb0e62843ea12166304388d32ca24a4f854a9225c8a84ea261343687311a4a83e89d12a424628b32644bca493309d4f49295e24e0aa8e92509334c3493715e51c49d132a227a88827527095195092c42749e849a3a5344b92326e214ab)
(br 88
(k 5 18 0x9392515234c2ca8a8af0ba524a08812224dc9499d29a4f44891a42442951)
(br 102
(k 8 34 0x13a4dc9793d2be50c24c450f2929092ea5544a8550d22122a4c52621263a849ad6126a7888a8e1263783389d15c3e892a6618a948998e223a4683289509d2a49e97510a4a4378b18b313a1e4c50a915427c8d0e25c80de498ce8a84f5252c21f49889522a4242992924e444af10914149cbb04ea665e49c95b2de51c2cc504398af2a4ad8972629293725e0ee9486906f58422254a2a08a9e83287b234389561062345849ea4e15e94846a224dc2347113a27a5585591124a454c5092a624bcb086f11a0ee8e95b2a499)
(k 8 31 0x2744087d03e93a4c8454a19492a256c4594103a4e44087d29a27caf234474690a924c4543b92224a208274772a2104458d30e2204b91274f42850910a014c4993ea786d28e48c9992f11d4c49b8de274bb815caf2a43a8a78225832bc8d0912ec27d6316f42429c730af49c4cc84898a4a1d4d30912cc2d28e84e92234c4691526414c44a26014c5f2b63790930a58c9794326e49c2053d1275cc9f11d2cc4e84448b0ee468469a65c8928992263c82e8a909a5bc389472524cc4949d0f224a4a87510a27a4689924624c53956628a083789913a2ac22c8d1428e8971820994751512a1f465)))))
(br 93
(br 98
(k 8 23 0x4c45e49b83f2121948f2860991bc8a91b116424a703788aa2641431863c8994e2f93221d2311d22650c8a8912240f2568811dc8385241c8129022b42e932414c28568a21b4a687714e5982641e51d2b48a9072461dc928750e22045b0b325421c5e91b2a2414b094f29a4f43b95615a23ccd037843a4a264b30ab33449c9521241c5e87d0ee1cc9311d0ea24a4082d22a292828372e420a28292aa241c8a9520a72122e5511122048a88b20a21c8d94320e4f8e7)
(k 8 22 0xd50a4a3a4e4a388ea461aa2652511d2045b49517219f18ccd09311c4954f08b45489a862123348986f1565e88f20a4a4504898b11722d28e8952622845c4cd13717b11c978928d550c8990712552422463105292a88a6a6224a9ea12142428614d51494744a8a13321744295a19a29a848851424e47114923a4f48993910a50482a52455270989aa49c4286d2724dc1cd1310e12663d1d0b10b12548ea4a15a17a84a7a1133544aa520bd0de848ab20424d150ad244204a14642b42369296b2860dca793328239cd513328282833d6d49c35473125534354a71132f42b4b920e454a9))
(br 141
(k 8 20 0x1313022aa6a5374748c9290892726143d8d5252272989112469e8a78305812a29e9374144c4116a785391a8e95520a26e2f853cb91ec29c8913321c8514f27a27aa89193565e4a3a96126262a795f2a229e8c95325218a699792d620ca39052124789e9511091a92a53728e23aa4899a0a4a442519296ad85e89f16210553c578991622542049109d4744757913158c34d09232538ab26e9284943155b4dccd13927a4a4668605390d5315250e214f4749ea622c42a511092a7a65c2a54f4143542a505544262548a727a22ca897229e1aa94885156444588c546420466a1259822cc508293a5ecb68a8a522ca8e9832a63353917a1252255b0c526429d2f26e4244244a52546422c82899212468949192a24dc4752f4c513)
(br 85
(br 105
(k 1 1 0xa7)
(br 83
(k 5 13 0x12513a02a8e68ca3a15a8a88a91a5344553d115444245590915441c905)
(br 137
(k 7 26 0x4e448c6097f082184c496d2a651c289652aa6286282ba720e4b29475042a9612b20be272628970992cd291291c415e48d412a45bd371054bc22ab59470714a53112954456c53d292c24bcb29552d2544c796f28e4549ba3228228265ca992f28e2bca914117c48862ca59668c88c9621524b8918b11c43348e9654c48a82248c95223a628710992c4a493156c115510c52321312bc892f525)
(k 8 26 0x1194cc4a88b296264a385f2a225c3888a8504af1530a910e57a6667c91a3a4142bd2509d2d62b58b2ee15a488445152521e49199a22a1c8315311c40a967d431122b49920ca780aa548c122a4e4a59754744b89515a17c4e95f09491d504978498a92221ec6a95f0ca6ac2195b27a9299a12a348b19532d25d4889471064dc9493112e4e4a591527a1a44a89d464a886692209324a4e4c505625c8a9532465643484d2622544e95f2a265ca589122c354378e2264b305d4474af26e53460923184aa9290af464bb87702f22c56856922414832c653c8d))))
(br 69
(br 197
(k 7 21 0x825089517a5f45995f04290247a3224aac8154c28956849ea8229cb5838a22226918919a623223a8895f2925445992f22629cb59592465685391325e2848e8429722550514f226415150af10507948c4497a0fc6988713e1322744f91311360c428b31bc104478751724444f94f5bc29d151ce628445412a648c44d050a72268e89ea120e768d4f11120414e17d2335665c679192a64bca094b21220d5f0754dc8d)
(br 189
(k 8 23 0x33e0af2d657cb992620a34d591732042054b057882a199f13e01e13eb985334650c3996b1022bd4f29c5448c92f2e64786f14f4446cd232ee21c1261bcc507398a2326a95e0af1bd310c544453c71091274314b914f4244155908292633d230992b4b305e9725345696f1aa22284867a3a4142bd4f41c049a9e75cda9772f2595d31ced9849b4e5ac4692f2c66ac16f53c9360c5384249309d4a48c93114e2b5510a598a2a297a4620aac849849a3a0bc62892a8224a538bd50d13)
(k 8 24 0x14f2621bc2a8712c2564bc8c691d15a2f4aa94d29e67d23212444a0951139414254a698733a4552514f34c5444e4a74a44e4a891e23a3044e54f2ee23d53029d1518223aac95e2744388f10a25c849232ee998495772264145cd294dc1114553123a54491a0e1221126a8508af262454998e21621c50716b23c5988895a2a25c820ca0abe2bea18a7af21d49b9131135442f5112e62b49491a14e29aa192a098891a3a539372264687911e194bb849a0e2246084490727c44c6f05d10a4e8e71320c129c9995a0f21bc6a85f1060cc739666289489526e1f44754f2aa282899790910b34745889749412a5799e13a504949795344c5154654b083892a2627cc529a1493140dea798218a2f9291132da2a89924a8e848913464534929195449b8465135e44e453d292a627aa19112da464a693719e3886296d28254c609074cd6f)))
(br 61
(br 189
(br 131
(k 5 14 0x2ca4744315b5e49c9292662b26a8848aca663549491533c3e8a195b5f461d2312713e4749789941452cb3)
(k 8 32 0x1474948a893a3a5dcaf90510953432a98a5228eb189294127a5dc9395f62c2522729291551c50d7908721249d6f1826accb90519e61d7313d2f25bca88971825946790529a4a4a3a9628e4755b25e141106938414aaa4e29a9295b0d54c43552914b4749793908f1444146aaf25780331bd5509a18c4c97a3544528611c2745f0548de24c4097224a1c42a8b91e449d630d50712e44c8e617a4b84190a13d4649491d25e5f4848852344744987106f3542f48d12e09a828c110a2e47d07325412a1f4274af08a3789725e2e44282a4af0e4ad0c11728a94e28653423c4494d4948291544423a2f4304b088d0ee828951aa54484854a4a13ea194e3346997712221d2314b2e60af2a4a59aa4bc2f90910e1aab192309d06f33433d2911d5bc488ad10e938baa2a29e4bc919630d25dc6a85f10e52413a9395e33ca39092b6828465090a94155106688728e3c98708153c8aa8639cb3))
(br 173
(k 7 25 0x19722a464c0857a3a4244c8286578972c62351d13d2a29789791d424494b920a538c392562c52d29041a862e4669152724a5470b19190af2744085688a15e8a98b0e211a5c90529c66a665dc3545690e23a15aa195f1a667cbb89119a21d23054a8229c4792910a1d4348951322c4a89470a94c41850924613a489050e22825c8504a933448c870af61cb3084a464bc50d790b94cca89390d3414265150cd4a507)
(k 8 25 0x2c4931432a42bc9d1115444b94d18258c2f48a8ad282354829cb25266ca99772be1bd2708f17cb79230ae33c2e4828938aa23a0ba6a94d2725d4bc8792ca2728295e172262a7aa2123354ad105304114414609722224e90a11a2f25684912e214baa2a0892bc2a8578ad0c63c8e6254a711d08126491024d43252d999d0ae2a4b18a1ae233ccd12551c4c4c896511224a6685f0ea2141269397211245495141304b786a8829722546697753c3346116d23a4c8ad0cd2445054709d2c4739661714c4a092319719e829511aa464335551275342824e95522a2ca5787947507)))
(br 173
(k 8 23 0x1494bc30a50ca5a3a2c65452911d26421c5ca6e17244d2317d25257c979373342bc8993728e57ca894325eb4a8227a4a51504c84f942232a095e22661c4c92313e25cba95f2c42bc3e8be17aa889e9720af2245e8669726289e86311e64c870598af24d630791324f444ca113e2e4731532b2414a694937665c919472fa28e329991535445452f08cb025449197d30ab18599622e4a90b1152224aca6e9288e9b525253444ccc8d513a2e4589291669293711d34a634b29553324a48c94d11a23cbf9752a264c9c91531ec38a1951272b5a621152e4839a623a4c49292f2d6594ac94d29254c4bc8e91a18a6692304bac644c7388d13e20d430d52462bd0719957c24a26e47b0269821cd526ea88598d30be20cbd859a4620e20c730731bc6295311921c525135bd09)
(k 8 29 0x39c11d1bc8288d1422f54f1622a45d5ab2a250c3e91914f0b94748a91941c2a2478e6166b192615c1f42a90611d2524c49e926126bc81b22a2be2ccb5ba61cc1795e2262cc5483d33c9b8b59312525445253d16f53c455790974144c53709323c0bcb32644a4a093d26ea382cc2bc5c9522f43896d2861f4531ce0cc0d93713e25c12e298e615eaf8a387a17c2cc770c61312da4987d23a0f4af85f09f3343181b27a1cc8313d49c15e8e85f13e25cb79372264551904c8b90be2c4b30e648c4188ca264c49baa212a46457044b3a24c4199e9280af13a1f46f314932f2204738bd1622343185719e4dc2f87710520cc1))))))))
(br 164
(br 130
(br 98
(k 7 20 0x29e4a48988a9721664884f51d2645e814d150a72ac5e8a7a7a1949789d913122918538ee2264185c99629e39cb312f23a4c8a7a4a4083892317a264309250992668a8a21232450904caa615c3e85d17a27c46aa20ca2124c8ab13e9b8598ab1ce27c4c86111a2f541)
(br 89
(k 5 19 0x5c91323a58c8a9290a9494219750f212a9685f15e12a3884d1164249e951)
(br 105
(k 7 25 0x548b115e4944592f0a65443d8ab2821724289f0cb0b12e4950469963688a8952b647832caf2da58c2988b1ce1d43d86f15623c5f0a72446782c4bd8b753c978af41c215590658fa2442d96120e1c44549526456c8712314f0b129d4d19e848658659722648e853a8e41c83)
(k 8 24 0x5085597a2261964dc3685c99e14e558bd17141c41c9e8832a24b48d8cb1564fada22658896a464688e8b1a9e46c9689da5e25e4b54124a14e4c8658a72e625c4289118c5dabe09529a2e68397115620e51d1317a272a88cf234af2b208a92aa782f6a0a5a898b93124744bc29ea08931062449b9134b453d332464683d8b915e5e857a4a08d12a9686592344c5d8b929c12a968a095e188850a715b4741ed2512d48c43856d7b44c44d2f26e22a558ce11324c2a89110e2644f8af15620c47847a9e48d1b08d24651c9b94b1762ac8d87b19e4cc928852fa2f457aa22e6474c58bb32e44ca58832ca51c659232b65bc9b99911d58c255152365453b2a40cf5b44b95f23444c9517632d09020c4785c996ad9371294cc57833c7d1721542046f1221e85783c8e63083e92d24c504ab03d4244591a1721722bc99a0e48c559512f4b7))))
(br 94
(k 8 23 0xa914e22614f48d412ca628a0aaa18a5b9270a729a56c5ca8628652c3e9412b649ca6906286b78c10b915e2465354f05322c4f8971564bc4a84a91319416353d3123c29c89943262ad8989a52de1ec5b8628a924e214369331dc66853ab6308c0898a9e4bc7114313129cb2897a26b984bc7729e12a93962545250c5127179474a74f425418d430951545595b09519a4696516e14c17698925314a8862a7a848a784b5412766245bab62124b4a6a864c4999472ea254b28c11274f4a895a2824f49792315549c554c10654e45ed4d2661d49892d1553342b63aaea24e4a87141c2e4a387d20e3149988ea9a4e4554b4aca5cc6093d2a225537)
(br 102
(br 76
(k 7 21 0x1068e850a4e252969750cb15e56c488832829289494115a5a4504791291744c492a3a4dc20d071095f44556508f15a5cc9995328249438aaa22ab896e16e44c9294f0f617c509292ac25a4a51523415a8e9711965f4c88c082a584b2892a82234558352a42dc8aa7a24e4289488a95e1d4838ad1765f4b292a15a2f24189f11e2dc1851506f246489370e22a4c5)
(k 8 34 0xcb61c5089749424c4f95246c5596d2ea4bc2bc9510a5549b85ba525cc2dd3d2fa055a829287d15e1b4aa8b71ce4b44f8a90ee194c50b72440ba5499931a5d44897d30a534a1937564838c0a2a4e459418c2a4b792725e4a48113e09119c5c8af06a5ba4a0599264098a185205810a14543153d1412b4838cf4740c22529682a4614754120e4544b48a9692f2184ba91b2c621c3d8b30ee39c329221024b9432723a89391b11d11d454aa902252ba963286b888a818a94a5a16e8a862ad618c812be50c549395845041d4b720e4f49c9252869985b84742cc955045ba4e34a568ab2ca315090932823149496d26649ca19094c43885b8950e22e49b89108a95e4249b9230be41c678b61428d84b08f2824cca90b91ac41c4a8f607d2a4978952520da509962665049714110941c9f12922a12e9b9432ac8d))
(br 172
(k 8 29 0x15a1d56f32a18c1d4bb0ad44c1f5271222bd2d0ad57c2e93130a4f4b29431522044285784c99625c438bb09523c2c5131562cc2cc6f0b129c49d5f13350cb2812a899270c250c9d9312c4b28a12a4ca93d0750991744c4a91562665895a1322c4510ad2142648b10722629c658851665c4630750ad2c45094b27a48c938ada661dca18b31960ea298ab2e2304b70b92262ec5595514d29c5986f0ca22c4c94330e654318b71521b49e88520449c96af28a822c56c992120de6991b0992a49188513760455858922262af93d07526248c9eb0a246a1850a4e2629785898226e4f4bc92d30aa0829ea994b26e504b724e50c5d05522ab295a2051d05352d12244cb68a7a5250c95262654c28512aa2e4ce9652fa4249e8851c41a64a92930a2dca199d282214be93d23a26525)
(br 98
(br 142
(k 8 25 0x4b43982f2de32d4f2642653d3021f45c9850b31720a25482994e4bc11659ae20bac0926102578e70548852ccab04c90e6042cc48a7a1f42c64288f29cc28b915e39c5f01bd4f14c9f0a7156468598910b95054d016e4789353cb58cb14f29c53c5587d2b654c4ca2648caa92929649d7125a184a1840b022f29ea2a08115642445a8239c468b70fa0e61f4990ab17c1f49f3023a848d2d11e2bcb78851ce27ca696b16e4dc9484c923244ad0870832bc5c8910cb1dc5983a8378ba498898fa29e50c8986f26e34c1e49115a2aca713d0835bd093042343e89b929182568e71722bc32c5693e13254802499156538cb87d0ee2e45786b14e6142ac8d1ce1324f84ca5228856d2322a2cc359850c24a49287d2dc2a49187730a22cb88a71324a46091524d31)
(k 7 23 0x32c4b493a9e4bc11a2cc5791b10a49ca5a9e2b4b693b182a088aae6276a18369232da1c4b09511223049d971272be93712544c9896513222a2b4b28af13e1dc5c94d27a204a082dc4f91a0cb49d2d0b891a8988993215aca8968f211e3a84c96614b15e9ea825954f18125a61c9996b2ea594aa94d58c5c424e2344ca829e92f0ea5953b069a9a265251132ac4943aa62948144bb27a2e42e9550ea5bd09))
(br 86
(k 8 31 0x1625b98f2f648cca846a665e4ada12ba9291222bd2d0612543295f29612d28e4aa4e624a88898b9282aa81bc558b9276b799330248cd310a59413115ea796e20e3b98910614c2dd2708d1823782dc8b44c15ea694e14e49d230af0b144c989321ce59893a865e51508a9629e8a6929262544a186510a594aa93d5f45485b86f05796e2acaf8d324e2a49927a1f45a49e87d322b28a785acb12dc918b31562622dd1309930257829a9649d1511529c1624c4c8aca13229e459a13222c5150b129c9104caf297849d4f14e60846d5b16e162b7a120731d4848550caa08aa8730a22443e8a729e264329655f4244538ab03d94e4689f0fa42850850c9195b29a5a4afa5a4ec9ea2a29cb68a90b7a2ac08a798249c849411751d)
(k 7 33 0x17218265832cd32bc5d95f08f49ca5a9e62c22ca5a0e1914b49493356c9182856d24627cb88e71522645d8b12be19441d274ec4a4b3032cd32c4af94b29c49d4305895e265650b10fa2849105556d4a4969a128657d3125408d15e2c4488b92e2a7975254a593130e18cb28a92b64e49d92332a5e49294344d1510a2dcc49092fa4f4a091d)))))))
(br 131
(br 69
(k 7 20 0x29a5b49c9512be5f4a186f1325045056b15934c5b8b7a2217215e8aa661726788997a25e4cc5e96313944d1911927a848354a717a2345b95917211929c6988d16eb184699e53c2d253a2a50c29c6991518a1bc5ba720fa29c9709ca9e58ca099b19eb789e9112b25949793752d1d)
(br 105
(k 5 12 0x29e8e8b71064cc9790511d49c4cc4cc9c93708147497ab649c5ad0514e4785895b2e449c4b)
(k 8 22 0x27a8c84e5793426349496529e424ac8b708356d1d08ea764a5272d65bc14156ca5a3a33446458c7342456d6b20a10933c94a4e5bc60cb7a9e2d81aa5382d9669d96f2964e494a5e1194ec20cd521225c5b94f342334b5a661aa1625383996e2a4568950b116ea78cf12e27c53cb330e16e16cc3932266b58259828a85653327a53caa94d23a12a2f4a711a464245851052c4cd8538ce2a4a1899ade27d110828589aa478792861624b8810de23a6788291d27c4cd1508294e3548d0b11513548a95213e6088494f2665b86a93a11a628398ad15266819a8490520cb31ac35425ed08b922a29a2f5330cd4a45847d0cd26481058a3a8484e4812524653d09994d252c7909174a886aa824144549e8b48b147449d4110523a33429d154e57d0d523a4f482a9620a2b68a88ea8224e9d899a5224ea19752125449eab215a414668bd97a14e4f94111d4242bd194447b)))
(br 137
(br 138
(k 7 16 0x16d28614216e588b0ab21628ea5a23ac090514f17b4e5290d51614a48eae223a5c4669892da264b09595e45ad4b14b51c2762bc3984895656ca38bb29d2f0bb49c4a45396b286564829270a720cbc98216225aac8cd15231525)
(br 103
(k 7 21 0x791763085d8fa1bcbd8238a6176598a0a96232282544bb1063b8adb1e03990e359632f652d6b1af1752ed4712d424252a0a6e1062824687725e21c2995e1094b49c92f23a4a53b08d24e1c4990a10ad1acb70599522828c90917a3348e87d1325acd788d0a68d88c8244d52c62546b17a1cca7)
(br 96
(k 6 13 0x8e8568b722c5388e97a25a5bd092a21ce2341a4bd16b2c5050a717aa38a092f0ce2dca187d2ea5b49d95926e46579)
(br 89
(k 8 20 0xd482c52d53c8c81ac9388b0ad2ec8705b2fa579aa1026686a91958429eada0a39c46ca796311652c9b85b0ee60c378a70d6558ad8929371324ec50d5b6acb717715a4648486f14e69c5d48926e4bcb29390b650d470c0a3a584629270e208123a6aa82102b884596e31eb295111d2c42dc9114f2a28288490551c4745042c52528e4bc53937286548630ad49d591092e45048e99ab48a088ea4a424494cd0a5b565b89493960c938a09761225f50510963c33437a8e0de5385b9722b651c5395e39d85)
(k 7 25 0x15b28e4bc9b9391225acac8971324492919a16925a449370894bc5ac9db0a282a1811d5b1762ac4596f2ca4dca1a720a7912d0857a824b4c7a3216e94a3a16d0b7614bf9432325d4b19272a2a094b2de4bca387132219a56c5e51d25cb28558e70a9354c882a4895a4b295112a508274d516e2044c9a1244275290a72c5250aa89724ea096516e2c446d592a2112928a093b0c2604b88b12ca5ea120b149c4c8b0aa25a505)))))
(br 89
(br 167
(k 7 23 0x60411d4949921ca18af0af2a415e6a942152af83784ca4a9386a96d26e594b085d127252a692d24a214569150b747460857942445190b720a488548a12e410e49ca12c42a46283ca126042d95613a156354a904a96f2ac579392be0ac489153149e87b0e2424a189ba761528d927176668e7)
(k 8 28 0x56862941236ad96311626456c22481424061314b2a6e2bc4790e09d2245784b2c652c489651542128caf61414b48d96f2964549c9292c6a388c909444314579051c439d7f033a3a5b89bab223a2bc8d9252a44dc739721092dc5489e985494cd09da32276be91b132af8849372b22e457aa223a24a8c92d1aa938458bb0471ec678a722a2126a9250ee1324b8e71562aa35205e3349eb5e5fcab2762e4938e706a92e5d8738ba0c6194990ab1dc5fc7b17921223ab29161769c90e0a7152bd85b0990f2458e722257a860d564435551302304b09372322dcbe9712ca25a5895b23622c9e882a760b14b49289ba0a314a891b09d4f50913d2e442410e92a4e8889d8b1454948ce9090c52de544ac8a92722dd2d61c0bb424d51ce2c42e8b72224a49ca9a2324b4a6893a225689b97922a554a193d2e26049d91133573))
(br 83
(br 103
(k 6 18 0x4b48aa862b28e88aa4e4a44654120a27a9986aa12316929630828e64644ed1d2524cc9689dac649d3708b232a585685e972b58aca8e2328d823a578b912a4149bab64546f)
(k 8 26 0x4b89f16223452c8322a62c4e8d306a8ad1b4428a1a2a1226282591a0831a662c6d26e25d271152651d2362ac2a29388ea9e448828d529a63c7b08b0915356303d888a9a29e8aa3a5a4aca7624ab984750518a1ec4a98206f5643b92f23263c6097a20a3144b89295111a314a19272f422d150c5304b90aa8954ecc586aa4e096a9a8c9592222c469a9e28eb18968e231e4c8398bb4dc9e858a4a28422c8d0892442ac9d15b12753d050bd30417d1b54d0f6304929472362ec7d0bd20a5c8355272a25946088d27a2ac9295b09658c8292e31509050d1d08ca9e468890f24147b06a8bd1ec2b07926453d8b2c6424939150e6061272ad88aa8669c3984189622493a761066096b05717a0469628aa865643d9110f23048b1a652caf))
(br 71
(br 163
(k 6 19 0x1190ada7a554d515b4945b84494258c9b9051cea7845456cb71325ac9ba9e504848bdad258c8d8b65441022248a8950665782311562c059271722dcd310625ca5863)
(k 8 25 0x2b69d89520a634bc9653025c4aa8712363021c53d27223a4244ab424a4a085d90931249caa9292ca0a4a68714cc46438a2222a5a44aab2176152a683dab62741ecaf11119456d051052841f45791622249c57a2a39c39cb14944948a90514239c3d91b11a49cb912524e2bc15ead88622a5b8424d51ac2b48b0e72e4d318b18b49cb294b19a23449c6690512a2f42dc4b2320b92dc388d522c468a925c9d99304629e4749d8950362e55b09716c0a627c5e8d52665d8be896a689d94b20c0b64255b24e3188492718a18c828d50de0b7564cd1ac2ec266938da424a788b109224810628bd5a4419051723342ec9694b53421c6344456c4ec8934d3705d9124a4b285b54d12e16e25a424bb49c0581b1062e62585b2c6312458438c616e698c5aca29a49d4f0d30d34755b056a665ca6e1ce8a91b2f65456b))
(k 8 23 0x564c88a92d60965b8a8a7258c1ad2718a16e0e2459122d62d84399a51c318355271522844583790e1cc828c51725d85d84a8a11cc4baca19e24e47456ad6698548bd18a2542256114d2b421ca12ac50c8c9290892528e8c5296594939821151169d8ac8cd27622a3989f0231ce63c669561ec4c8218b6438cf8ae2761722dc730f6678495876ac6bd110cf02f1ce9290922257caf16f60c56d471091114942dd1d1dc60c359150f62644ed091ce2389d95122a494299472d6938a584b45b2664b88906d4245dd8b1823526ac4f825d5907d1025c51d56c232bba961bc25c4495116e8489998209f31482a4e358aa86b2a24b49e9652529d834c408c21622b48c9292a2cc89d1415fc494ccb165945c49913b2f49982da96254cf01dc3892e1221b94d4cc3789f04b06e2184c99e304cf867a76458314549090e68e8cd2ad3720c2ec508508849563549e88d1a62eec191251c2ac849822e54f))))))))))
(br 94
(br 169
(br 117
(k 6 23 0x20aa093d1390a52be2dca725e49c9d8ac84da264c8b9ad210a9e84ca2227a2b6bd9395044f46f1111363e8a18a71734dccf13e26e6ea3a24e5a8978a746c4bd490b341c51c889132ca58cae8bb27e4dd4f)
(br 103
(br 130
(k 8 28 0x969252125543889c94916d51c525672ae49caa8b4a862262c52d04aa4a6744f8a547c9b0d48e28e826d59212212a891d4f447c9691b2d6254aa884a2650c4248b30427a53884a2622c858b324ec083765cab24b4205132be50c50d27216226b184da3a1e54114113663cbe83296214cbb8b32aa1dcbf9912b64f4a491d0e5a8220493ab2294286c397154429c9eb0213a6084b92758c46d090a8a4a3529c8a5095564495491256449f92d0a72c44947123a2a25ad1b11b6042049c91d2cab8893a12272504c144d850b912723a504898c12253715d1395c4b49493325d43c93f14a4bc96840a12226609512d615b29c458b346c4b51f07710929d3d0938b12da56452aa26c46c4814957315924e4cc8f893a262ba52853afa4bc49c5d28e5ad07)
(br 110
(k 4 9 0x9514a2043a97510a5544c933)
(br 132
(k 7 18 0x25e46c9391304093646525113162b285896633414e589aa1025acad8a519a4f54d13d6042942c439474475711191e41d46aa8218214a9e92f41c4948c8a6a823042951d25a44c6f0752ca41c6689f1710a2604899513548d)
(k 8 34 0xd52364bc9b9d10e24ccb688b2a22a20ee4081bcc3820aa218d412e62a28c8610612c412e4d95120c3896544c9b861c8c84daa220d412e613658844a960f62d8b31512ec9b90b13e938388578b92c44588917434e5c8a8936464a687d0e42746c4a4845614cd0b48612ea5bcc3847504a596514e22c5993f27230ea19911510a2184ae93f35610cb28a716652d131596a49b8caa325cc564712dc28252c8588b2c5634945048d0419aa9d85c9414f43c815e408952ba2dd556042bc9e97d2ba255710af26e60858c89aa2304b894a034aea2829b98513a464a492d2ba29c9c9256841812dc99aaa1664283909b2c424e4cd5525a538baaba16e5252525eac85baca2f6c784e86f3045651b054a822cc9689f3224e4af88321650c8c8791626a84e8972951d))))
(br 93
(br 83
(br 110
(k 1 0 0x0)
(br 90
(k 5 11 0x4ec898a7a5a4948883da4e0e6144a51a546c534d509b184424b3)
(k 8 26 0x205192bc970974245052d27644cd51820c64a84288a0d511c318611cc1091bd194f40c4a90aa2dc2bcc50972861545b84718a544a51130af2a4308c12924dc2254327a64c62a0a1795041844092e5cc9e94f08a4dc5991d14a928464af10a25ca8837a122a4315052860e62b8950a515e9391b4442bc7105783da122dd5b0aa2b628656d8f294224610895042242044494a3144b495076a686d05d25c2bc56d1125e544a38b718a47831e8e9024bc8492d06350c249250c24dca89112cc3145286116e63c9b90920a8981ed1928e2dc9391315c1cc7111d3042765987d2264148e857a5a1cd1b1e442449406e5ba3a23a429052944a83913e23c44c2b113314388972ac06610215e49c9d912154848e625e8e8ad13225c6f0ee22c12e4086915a264b28191162890510a0c247456d1324e4ec288970ee2bc4a88504b22c2f04b9022548988520a544848ae0de60892a361c49b)))
(br 71
(k 8 23 0x2a22da29282859a3a3b93d25a2541dc711132322b95b1272269b88288288c9aa4092d27a4b81c57133410920abe9a11a94b55129e20aac98123a238ad83ca3a5b8aca4a0794945e4810aa2a44949b28e29ebe85a87d42c0f2408f6125204b311d4dc4753d1254e42bc4594d2a24949c9b12368c82693705244c4aa1227a044be92d2b61744753728e2265b8a213d2cc2654923e30a3c96b1524dd0505ba3a49c8d87728e4b46a88492e2ac1885d15d4644a95aa08be87b14f2bc9385a99a2a25989b95a15e8c84945796e24a938772ee4144b9361472bcab04dd5b0ba10c2986687637871127216464b528e2543b8e68881b88513e174a78b50f605d25c8b07b26456c7d07b15c2cd370e6588dd)
(br 89
(k 6 21 0x20a1a412e8489924e03f25c6310922c25ccd2042b6928de4ec11d08b4141885d1324b8c52043c8ad12a8994f09716222c4716a162304a093d4dc1dd1b0f60cd3549f09b0772bca78472762d44f9374442bca5)
(k 8 30 0x4b88e88f9672a24bc84a4a05556c9385731e4fd1311d12ea489910a1c4b288496a4d8d50ee16e5691b03b92e9b83b96204492e899560fa5480ab2253715a1cca485b89a46c7723e102899652942124d9270c64b46a8791164dc5a8ad23229426d111624a8928a0a264fc548ad12a1c48d87716249c6a88e09b424a697724e42c238b714a2ac42cad2366088f8f612e2f6254255390651dca789c94f0aa2547d0811441f4470a6594548990811c42dc2d9124d87b0f205b03296e59c4505e42c3d8812ae4487112a136a69272ee15c7305b8172320bd130765a4a68430f61441b8c121615cab0409125284d8a0a26254ad08b3542b6a682b65b8de0ee558899024ec939121e452895314af08fa3649ca19090ae5244a8938cd4dc5a8bb8391825595b2762dc5285a8e64f8dd))))
(br 89
(br 133
(k 6 15 0x109137045a6e338a0a7226c4e4af2ce1aa6752747449cb513946c22253cae96949c8e91914f56c9c8b11aa424544459412969b84d845a9e28e5789f50d25)
(br 79
(k 5 14 0x17212729ca516e304294b514b60c52c97156111274c50ad96e66825d5b2bc3889b)
(br 83
(k 8 21 0x10251c8992f24a56444cb705586922c3689b93a2764f48112523a4294a28230842a7224a12f1a50946c11124a62abe24a5b9472360f2978928ba1b43d86f04f2941e444c831164e97204b2945c82e51d14a4942e54116244c2194b5ec6aa4e0f22dd2d18213a294889192865a84e8792364644782746a8de41844b1e2544582b13924e464b508f29446447463d3b29650d270562f2c188b24a4b48d95b20450cc10a191d49c8da2210218a938c223624a8c8082c2a2656c6307b4bc629091820569e86112744457493a5aa395e0929372262591d2724bd4b172444cd98b20a50c9681b2b62ac97)
(br 163
(k 8 21 0x4d92729e1ec1b91314a46c1584d84e57b1dc1b85a84e8de8d8b192e16a6684647708e9395e1054bd070bd87b26c669650de1c4838611822944f0a50c61a4979630711e46683f31629e2f64d8830c62f6c095105608e8980ed7b33424ab3a96578ab11925c62cb714b4dc2648492516aa189ba0e25a212a09811822329c93725e50c89ab60385b888a1219a2a8a527e4e4979131aa5445c9050ab0928b61d4c990527a2e49c8c5a5e5ec9708f1bc24a4b96e4d84d8810de4451b11327a53c8382b3021849c92d2222365798a04d8993025c57b25e2c48291e25c5b8d52269385e11949cb28b52ba334495410ab59c9f92f29241c9e94f0a5a4a5b89792556c2dc9391920e888578ab4b459c55a8646c43)
(k 7 23 0x9708caf6b784795618ca18cd0a0a3a2de929190ee20cd589713b50cc585ca9629e039072265b8c189706c20e6295e1ec2764fc0de669390c2a789d9324648996e2d4849670972bc1592f0361ed5b05b95b27e4b425cab2ae2943187b08919c4c819ccd11614159c972ae3784796a16725d052221784b95e1dc839360772fa1c4898af23c3094b27e4ec968cd16a5045291108655d1b05b4dc0de4d89708f4ec3b98b15e52d27)))))
(br 136
(k 8 25 0x99893889057a7a528794741cd1f13d282c68528791d44f4a0a120ca4f55911f25c4f44f49ba9e2bca086118a41c4f58113752d7513b23e5a81951d0c2604b694b185464b489728e2bc8495929a49ca093f57423c0f2a69412863a83c9272d4cd05bd3b47d510a52de286ad9832162ac4753728e2869f8b55541f41bc9f87d27a19a2991e29e5c8812320863b87930e1362d84d98750c23d3714f14f2e650d1d30e34a9b93f22c49cc509b11d0fa859512de44841a1230e56ca717724e58c8c88952c2246bd6f12e26c53d6328e2e49b94b09d334ab4942669e92718a6e84d95512e15ea68790aa4fc26d0915b47456d3719a3752d)
(br 150
(k 6 18 0xa0a862b2a789392e4dc1c51327e0a7424939650ca608cd0c147427ea08790aa1f4668630971cc58d1313e4ecb28b526e1c4610c10cd2b6929270e24dc8993b14e154628dd23240955)
(br 142
(k 8 21 0x895042de116309122bc5c8218b191240949314504970891c450cad937082282c08450e21dc62866a0e44c53aaa2de4e4550c292e334a593927a9282924095d132aa856d551554dc83a8244c6653d23e29c1145491927e1e5250470e653c9c8aa368a78c53743756504715e42c2d93722652c9c84513e4243c8971162243e8539ba6083c8a790913a4fc8c9330221e4b18ada0e4dc8993d1693626083c8ab47c1f4dd204275650c12ba4cc5686517247ca7a16494a5)
(k 8 30 0x23e4e49381d43483cab64b87714e53c4582e4b693d564a529629e8c85a8a52ac216a095b09b334558a72964488c96f42416aa68e292892b2211f2c69289b4fc464be9413261846296927e644ad94f1024ed5d0b541c4955509ba324e581109304304ae93d1026e8d391928e58cac9491824cd650504939732324b854b5a5f453955494838a518a52466881332634a185e54113a9c8710a5574849372766046096544c4644f453cc52043889baca232838312ea4fc375392b25548992729230571))))))))
(br 174
(br 117
(k 7 32 0x44c26d4323e27c5294b2722ac53941474a894f11319114a33cbf9692b2504ad96f09a5544f96d2968ea0a20a83947276136a684595120e53c9786520a9b9491722b29e84d99a23e888979392d44bc8292a13d4bc529472164ecb988328653ca693723e62807f4dc97474538a52924ec8394f13e2545a8cd28e5446293d2cc4c49b89d95a1654c51314e5248394f1722d46293d2dc4c4dd)
(br 103
(br 106
(k 7 20 0x564194999555c425c5c9624ec41d2729a15223e5791327617c6687d106254a6a8215e0f24a8fe2b69884e89924a1a4938791023352d1310caa884a90542c1bc4990b0f21cc1895a282468a093725a44c4b53112749485a1220a24e494b919a4c53d)
(br 92
(k 7 17 0x155444266aa847ca52aa8888892e31647d3109b13b2623289f6641a44291a10a58a3a51c978be95b15b4449894b2a22d6d28549315a45653d4942d252a9a3742da9284d95b4bc565112f62dc4f4a0a3e2668384f89eb02272b884d89d13ea08a0a224dd2718b136554a49370935049793f29666452a3a8283b8610a6504378471164dc3e87911a4ec95)
(k 8 25 0x5642be98aca274a0881276554a492f24a15950ca09310fa5244fa4e17d27513111424494889662824ec898a74742551f0b293a9e826c8993a4e4aa94312a5c49992f28260444c692da5248f87d23a828a09052622bd07041d115bc3488d0f25cc9e8772122648f8b333424a4749b0ee5044b90909d204288bb13e3349e861162212598b7a0e1f485026d310d22f68e9510ee4e8512944645895a1315cc8386b4b3276474a50e220a3e8494a514e8c88ea9a2769689290564c4fc8488d13e684a590b08a1242b9810a52145894d2a2568b8893a0a9e89f8a52544244c52533424a5395237537)))
(br 93
(br 110
(k 1 0 0x0)
(br 106
(k 7 22 0x59a2650d0515647c4f96929a1f4ad85792d41c44d3126e13e6684f8af2da49498857a260de548b11568e85794e14e5a81f44705318c504cd2b623a838589072544747f25c50453cb31074b4538a08de24a18d2707727c1455114d4c42cc98a161730ee44c650e627ca796212a55a121694145a9371165d49694127e53c589314f41bc1f43ca820a94c4c082108223c3c8512bc4a8390ba51c588ab2a24f4ad)
(k 8 29 0x2e2599810f61f4ad94d20e4ec25c2824792730a5a4ad8b712d41c23d4d2e2b7a124fc2c48489b0c5504b8889b024ed7d125294095232578a75f53104f91e26c5989714a888988af1131445a88120a4ec29c7b24e1b44d8e6082ade53c9d94b2ca5243895515b1942156916f20ee184db6a16e62883b322de9287329a44c3b91e0ca5293115e4fd1d092855a22424599310e226c8f27e66828e414b32d65dc41d3323ca593b28662c5787327e14e52b4e00c4a54c5252ea624a396d2b26843093b2e25049f814a3c8a725a44c770815a4598cd47450475d1d25a1cd0503ca3a2952713f2c41f452aa209f4ec66a7a29e5c44ed2713e2b4c894905357d495312824642b462a3a4b415624e4b89f126478630fa58896a2618a4c50742537)))
(br 89
(br 106
(k 7 20 0x504314579594745bd2729a29658c278ab2b622c9b88527e9e85ca4a12550c9f92f27a4ec5688526e4e5510712c413716d2725c56c9299a0d24e50b0af18a5449391327a5045ca622e62c4379851272161944ba4a23ac896518a30aa08a39372b62149d92f5442144ca6229a5688ea0e8485050906f28e62892aa21c4504cd1562c52d10727a4e49289ea622b6628ad91d24a29d4b0af0ee2b5511622ac9f)
(br 155
(k 7 25 0xbf8b711d14d29c479712b25548296f28e52856a5e0a542d1911d5a45955b14f4f44253b0bfa3a8986108e94352d2714129a4143f852a3a4f8b99050b898a294329252da0ca429672822c51d12f4f44955114149ca39722d41bc1dc6321624c2e93911623a5b9192aa44cb28b525c4c52d09527a4b4b28849412dc4c48ea4a2d4cd)
(br 92
(k 7 21 0x2fa0af1c42bc9b09327c1c45894e68450d5b09b5bd25097a7a9d8c532224eb889ea6228ea88529690711e4459a53225c49d892a22544b7a9a19a0d23c88b2dc5bc49c98a7a5f4a6a8212f494ad8dea8e644b893b2824c4aaa2624e20a92a7206f49c2c49b12f1c46289da822bc9f89d94b27e49599083b1649d1114f4c51d)
(k 8 22 0x2324942d4aca2226224a12e96936334af89f04db162dd1109b42c539562a23342bd4f2b25e4ab94727e1048488116aa6841c8f15e54426cc52966545a8cd4bc24abea720c54253b1110b54952709788116e624c093f2b6156a394d08112c93a4a4f45a93b082444a5096857a4a604978a7a92be93d2825b49d86920e828ab92d28259c50d5b27244ca5a3a0af4c48c94119a24a24a51d8b14e1a49c99915a464ab1414749d90769c16e26d412164ec2129691d56c205912e63168394f0a3a828284654320e2329eae22323889e9274946548392744c4246109704ba4a27ab28954248296229a56cb397329e58c4f9910c241c8992d3356f))))
(br 110
(k 4 12 0x12d1632d62051918a56ca593324e4dc89905)
(br 155
(k 7 29 0x98853d1d13e42c9381e54d23a50c4e9632b63982e92e4e432a4a24a8c9072e218a19c4bb4a0ab2b28eaea34a899470c588389f4753112e5acad96911a564a394b276b28a6aa20b9204a897142451d3d1b52caa088394f2de5e4858692fa544a39412264e49eaaa2d44fc22d0727256c8593b29e2ac2893d2a223e528a7a6649429d0910b49d0511d11d44d2d12513f23c8593b2822d49689314127ccd)
(br 183
(k 6 16 0x82814a23c839028e93d5c49685ca4a1845ec8f892a862349390719a0ae9e83b25a2768282b96a8884d90716a4ec8595b13b23d410a509b14a11c56a2250414a22d112e44b86127c2944588f2824b44655b23e0ecab)
(k 8 33 0x2aa131294209490fa1840ceadaaa1e4b947419950c8f94931a8eb4e4e425da5232424bc9471594f423e494b92f251cad9550b94f511147234858b4a9a0c5a3a27d31132624a49792e24e49d88d11e464859472121842893d31468d65111232234b28c52164ec2e49b11e4fc4983c8da5349d062a3a838b511f11f27629eb1972172888c5a92156309390da828194205250d22acb9125534b495927227420e8eae22228290b2ca2d48c8e22ca42c3693f2aa414a6aa212e96813698a4a22c8f93b2a22d4aa85c9514144098128e262558399392a2524a3881302464a18ad0fa4fc9da161b94c4389492b244c829190fa41c9c93b5944648d1115c466afa163414415072325f44f5b513d594474cd0b642c9693f29a2d541))))))))
(br 140
(k 1 0 0x0)
(br 159
(br 103
(k 8 27 0x4b8af0b71311255ac9993d25a5ed770b72aea190913e4185c86e302b185cace08c5685b0771ec4dceb27610613a4ba2626e282354a892544c7593b2ec15e2ec858ee4dc9d8eb0ce22d1b11356c20cdd08d91f494ab91129a50c4956731a1d6a893b07742c2e4a0af224a2e48b14347447c9911b4f42e53319942442497ab62266e88995b212969360530f23463796d2fe22c9d95746c8596705c93627c1b88b2ae42cbf87f69ca184d93234e42c830a1b4e5b88993b1360f88e92523642c968bb4dcb3)
(br 117
(k 6 19 0x11d1362545c87d18a3349caf22aa415410af47c505072920af4e54f1054f4504564859475553110715eb584d8b73744754d)
(br 93
(k 8 26 0x2f84c8a915a3148f1f4a894316a2546ad1309697312c8999a0259124c4588955dc6095b2862b46289f0b518a2f913424314409669b84452d29a19a8f9552725049192f24a2a57d2762bc25c3343143893d26622d371dc548668548a62d48f2b60892ca2d57d0d22a4b715a5585991310527a4950927655c1c51f31e23e2cc9f0a78fa12d3709f2d4668dd46c1dc8988993d14f1dc62a6e0de5988598227ca5096965292554c09c72b22a5892da50c8289716544d0709f14d113474c50c54c42bcab16220e388cd13720ea1884aa215e4750b0ab2a41f444ca38b32bc668a94945a817da70ae272859310fe4b9aa20a3749193319a56ceb97f27a47c8894d24a50c9690716e25c9b)
(br 89
(k 8 29 0x20a928a79432ae61cb297916a44ca094715b0c21fc1dd7708530aa3a4abe828e9285449b2c684afa2dc4f94b15e1a44c88b2824b8a39054e49d889a462462e4cd17d0b94254d17d42c42c5ba3a1852a2504c395f296a38c515110c44c7f24666cac911262474bf97327653c0f220c558ee2b2b3aee27c0ce8e94755c222bb95742d1b0ab3365ec3095f0f622c389490ab44ca793b286286668c54b40564e4af16a22c278578ce1844f93b0c544c4288eaae334a183f92e23a859aa1aa09d3344c88b4b42b23fa3a2e50704750b4245c85296e14ab185c8673142e484a6224a474d51250de2d4cd1094b4a18858971561dca586aaee2588491d44d37)
(k 8 21 0x4cc4787712523a26cb927607f266cc89b53c5a89d12544ca088489e9512f2a591311d2e42ad3104b4cc604b88c1262b5844d1d64c16cb1ab6045a3aa7a169b89e822c7f27610d1d41c2264f44d90b1372f250460a9e8e93b28e2d5390a936e64ca395928244c858c51392945a94f2768f88989b14a204218b52ca4cc8f84b8b92aca390b2822749d8a591218ccd1092224e48e8c12ca5042e5330fe918989372b62ad2d139082a722984c488a3e19ab593623e5c53b092b06a58b593b61c6087f13156c2e4929412ca418a58a0a629b84d84d99a2b43ea5a1254c4849812b22b49184d9724dcaa9430574f44248d0973344c44317741451ca0982294ab11142d7d)))))
(br 130
(br 117
(k 5 16 0x6292f0c548cb69892b233ca18bb26e61c4bd411664ec838b7)
(k 8 24 0x4dc4ec604898aa1b4375372165d48109c90248cad9472165045053d15e5d484ae22d422c5108120e4dc9da662de5f49b99947c96825cb916a4e4528951230a395e1e89183d2e420e5c92e4092d1710811fca093611b37ab794b2726949686d0fe2d44a8a513c26c26c9714a16a388a7214b30b90e64bc9689b2362ac8f9231ba2945385ba0e4f84d8dd25a1c42ea839723082369d85f26e4948f2661cc3e91f2264b43d9231ba16e4b86151b2bc55aa210a1c44d9621661662363745594e4086e8b35445051f0ada82228558c212e2ccb111316c4ed0b07750c4243e8dd4dc3745987726c26e8e93314a8397612f44c538dd07d1c4374b10dd4dc29c9523e26e418899660811068491d2265289e8b30e25445f14723e58cbf9732964cc9e9672862ccaf0b317b08da4a2cd4126c505852462c422d370851c44bc549435cc44c97a72212162429414744244da1611f2153d2e42e489a0e282494999094b4cf))
(br 110
(k 4 9 0x2b209b2dc2585891627c4c4af18246d1d)
(br 142
(k 8 31 0x2e45042cd6f58c97889ae216e3787d1322dec385ad4153c25c5104b9661858d0b74e413d23d6f156234a08c54242ac770599561665289b1fc9684f4ab66416e47c2ad5b62d312ca1252e44292d0b326c5487d1c4214644a525a65430955262838a79792aa12e1c5651555048492d4dc57c85a361372dc2651b13914a5c9990792ac8492d18a4f8c692727261c505090f641c9885b8da2b4549990fa1fc968552ca1723982ac85116594aa87329414a62a3626c4689729c1361b45290b0a75043c98f1668d88d8a511eb79770ca2de5b92720e1563144c4a54dc4249b87925c5545596514a1dca193126e46ccd039a6e969761252e42a89914e1cc968a0873554c391b0fa5accc93711a594b10bc8e231aa08c391346c308a0959494848468832de634b10a7664494b725a17229d3704d8b729c849795945299e13729c14e529562346787525a2ccc100de5396626c6790b46cbc91f16e2acaf)
(br 117
(k 1 0 0x0)
(br 184
(k 2 2 0x97975)
(br 96
(k 3 6 0x4dd3d16a254598ab)
(br 146
(br 103
(k 6 14 0x30215b51ca19590b948d7d0a713e9784081eaaaa693d25a64408b2e4b396f1cc5992d16348c4fa8259429d51)
(k 8 33 0x2e42884b9024b448d6900a1723e84099aa090914a11f53d0b0ab6440da1415d49394d1449c8a5072684b92b2172548cd13298855aca0660c2334204b725a26c459390954c45aa9e264a185c92e11eb985c93e1161fd1b08125a97825c9b22622c27c792e62886683c97225c5f12713e44d7903dab62ce8d92f2f218c3f95e2620e5650af17553c339652368584097d09b2e48d8b525a264d295942423c4250b0f62dc5789f2ca2628d94a19a172314612ca56493a7a03d6049c96323651c3182112a4b4c890907b3345a8a50f20e498b0a5984c84249b2acc385ca4e18c5384f8fe20cb10b907910225d411321f425c8f14a1563093116a2084d8af09f10a5c87b2de22c4c51b34a4f4968b10791b45a8e20af2865389f13611318a2a49e88119a558b31363b9770cd23c14129c815bc29cb50772c45052716e15610923c4d9022bc529310c24b97616746c614ab13153d51))
(k 7 31 0x5cca79772d652ca397526656c2c4a0a0e2b65591314a4792312d50c16a93a6e0b349ca714127652c9394319a2955f0c62348584dd4115648c8584099a52cc89652265b825a2dd752ca5593d24e3085998a0e63342c53714a6148596513298856d2f2ae5d4c2aa22da2951b0bb29625c8394316244c989272da4b45b95e2362549192f216194468af32225ebe8b12e44dc9791324649c668b72161849887512d534cf))))))))))))
(br 89
(br 159
(br 132
(br 133
(k 6 30 0xa0833222488b061bc4791b0cf5fccd9572b6cb8c5282524ae86a8cf2b44f8ad94b53c53cb7474b0a6e6144744395550c4bd5114926c50caf11d4ec46d31)
(br 98
(k 7 27 0x10c3382f11b1ac5d95754c2952f22625ea4833a6226e128391571112ac3b30a5c49d89e9710c1524ae84f86f6151d04dd7d475410872264949889513a2948893213e594b896125ea18528992a250498a0e23a294a08aaa626a83384e9aa2b46693b51c574a390715e27412a8899a9683fa460ce2a292888af21244796111d0d29e93113d2824452d13b51cb7)
(k 8 25 0x5799a2f254ca78af47425cb28ab0fe928b0a622ce9784a98215b65c9e96156491a865f45651b08115e5c8528bb1724ed070aa39c479471810512b219cb093b1fccf11d11b33c574b915e41cb69611ce2ac3089712a4b45843696a19e4e89689d15656820488af616a2543a93e236474559472944750711d25cb699a0bb414589824d8574575111429e89128244c9d8cf2465842e5512621844b89b8ea4b46097911e20e24a54c838ae8814dc9d8b947413c358da1964c93a226a386695a5b81fc5d9022ac5a8b924639ca888e8722862a9652fa33c23aa194a1bc98892a8e504d5)))
(br 146
(br 115
(k 1 0 0x0)
(br 117
(k 7 21 0x1fc114535532822ee504c3a9e58c5451306d4142f2bba3a5b89917d3545785797619a0a92bcbb0d62542987f1564386ac558864a48e87f19626c32c53c8f6fc4c8bb1aa2bda70a5086b38c38c4b36474a98471aa63c57ab62b60663f94f282224d68b19524f45089513214a6a83f90e2ed3709d08f2225e4cd20a2645d8d51362144a8b50a559c9f105153187335111ab474ad937132354b38bb50c2645b9a927a2ad47)
(br 102
(k 7 22 0x1a133246c9b9470114cf204528d544c055a92da23a3554f1912448a93d1732824f4a3a9a14746d491411224f4a79432462dc9b9890d252565062aca5045b9374c4534a9858c5495323ac49810da5e44a94d2829b8af15b2861fd871895dc27c6297623aaf94719e4c5110a511126cb295d16e3229884da824f4508988d55b529)
(br 142
(k 8 20 0x2b611e9b9770ca3629e85d93615267b120a52a4c18cb3324a4a98b113e2ec3fb0a0fe2945789b3562a6679052ce21c414bb2523b8a093d25253cd51832964e45d98519e0ab624a969c2a49717715259cc295f059594bc93d16726c4dccf13728456d8f5b460cd88bb0813543684eb0a05e274a935629e3f8b3b4e25d7b1113024dc6146aa621fc4e49b89721c33c6a8976642e5492a6a1826c3f93a23c5589710e2a425cb90cb1022ca6789ca7a23ca50cd9414dc8997f13663ca9ab61bb44d5f1775ecb7)
(k 8 23 0x5b4bb89d3062fa628d54a4828a909d1aaa094309494a2048895b2862eea995e48c46c15e275471bcbf88716d2dc5f4a8aba1aa449a92862a2a78888bda523c8ae8b7194274ab4c4504a392933c13a5c92e29e968b28a79514149789b0671722ca3b8d5274c49410a529e29e6a8cb06f15662882936b68be848aa6968575531722c4a096e8988a9490bb15e2ad295340bab06219722ec1b4969432d25749c94931456cab1771acb687f2a29e825262905152504a696310625c679721512e4629a731e5dcd58892ca46ca9ada50d37)))))
(br 90
(k 7 19 0x1324b4584a19aa5444b53d0cd44441428688977272524828c1132969562164b5470a99114b54109f4dc57c6289f2922a4568cd2aa8d85091b27a52810c56cbda224dc21d590fe4f9511d61155241b85d13a19c6593727a4c83f95e2f6544758cb15e4dca504dc9f53caea162a26a897041d2d5f5414a41ac4b87f276264a3941226918e7)
(br 160
(k 8 27 0x10e08e9135744098a52c548a11062144b932254204af1ce20a3149f0b712e254899560652b4cf04d9824e8629d632c274829072e42e4828ba95a534ae89516d172949652a256c75a6e0fe32c758b90724bc1fcbb20a18aad92328e4a4a89aa33404aab654d114b45252905b8c54c46795f30630a4a567175302aa898aae35453cbf9671d69b8a7af2216a98e715341d1d08f2528d898a5e25a46d2304098a23a438af12e11d2049d14232c25cb917633c4295913925a6a8ad23648c9788ea62254b29472a28988e9530954a4738b0a6e2528395128e10e4751b13b09944d2f12f53488a0a37819e5b898aae21c3b89db9a60c739670a953c838669554dd1d2ea5944dc548cd4442a6aa8cb2364dca79612ca858838a9292a69471132229188393722646c678c1162284ac88e95d354b09ad28e594919554e42628892a4bc3345b9471d656ca79654a461)
(br 163
(k 2 2 0x8a92d)
(br 76
(br 130
(k 6 19 0x17625a2c25dad242c5851515217642d2f2aa564a8949096a263148eafe6ac23a6294f26e3b835496842a5e17441ca513a53c3baba3685da7a4448d923)
(k 8 30 0x5d81b99647a3a48c9d91528655c898d50948b6a3a4448f08f19c459232862144a8a521c2049d923222554949532c22c4c089b15a18a9696e2841768a9652da50c5ba0e3ac2ec8595e39c0bb9aa69c5b9654c4c498d20e09898ab28cf1315d4c08b112e214408ad9aa28456d5519616e75a6e5242b46aa5213b26ead89b1025246c5292a657c75afa0b7136628912ac5a4989a73326cc6a8b11422ec3152919e5652f13125214a628ad2a633c54d131ce41c40b068e8558989aa2042bcb69314a51513b17f56c5094312a2ac4d8813422d2979532924a41aa8aac2968678851362ec858a525254c75a22ae9510a5ae22c45d9111aa54c54c9b2c252466d3706b48c8d8cf25e25a94898abe5453d09d26e52c858ad17131453c859875a45589b2c21962ec4789b22a684858ab18a5852f24616141d3b0cb17615262a262264dc95137216a485693b1aa8d85b9d654579))
(br 69
(k 8 27 0x4a52f29a32c628ad1aa1721e42c46795715a978d3a5212e65883af22869c89d09d296b28c18af42c2e4ab4744745baa62fab0854d1d216aa84383714b42c659511792e42fa6e2629e8828ab2a650c4a8ad21610e6a9d62be13aa18ab27a2b51119b18a3544a9612a6968cb8bb2a642c658cf4ec41454cbb0b760ca885da7616e358eb1568982951d2f21c43689b2a24f48a842c42d1d2a25296e1ec13cc105e1fc5692d12a2ee11d2e49193b2c24a45c44d1434143787f2da524898eb2dc2dd370772a4c511d18a5dc368910f6214968791422544e9960a52a28587f1293acd50a50de4b418a5490e5788e91510b414968558ee55cb382f10e13a608cb12a1ec428d51423382943b92d11e2541aa438ca579232ec0fc5b96211d16ebd85d94b6ccac93b34e1ec508b918254c58a0ea78e7)
(k 7 26 0x94b2e52d372a611c4b4bb2f64ecab85d83b91b334569051563550b08f19a38913129544314eb085aae57842d3730e284968bb2ae2a8479672a42ec9b0549762bc2eca99372945590e1d63583149b8ce4149d8eb13644c0ec871fc2a4a88bd89b0ca5fc8993717254c4798a21c6a8eb41c9188988e88909d204b095522a54c3b8871532a44f896a52669050672e4608444892522e4cb0cb2844d8628b6086478829d65b8e7))))))))
(br 169
(br 146
(br 102
(br 136
(k 7 24 0x1792165a4ada860c63ad4714f4dca0814d6525c53c6113752c1153d2dc4281b0ba2d43d8950b48ee4f49f17b0f61022a4ab17b17459d5f24e2e6a591e199314af96728649c8e8532fe1ec4a8478c227c3590b26c29462852a1657896843a9e26c9b88f12e51cbb)
(k 8 26 0x2745286789f204af8910e21424b8ab684348c515223c9b84f94f28e524b70a798a5ecb69c10aa194d499b362564c98970c642cdd8cf11e948ac848855ab25291b15e33cd08610f21c4a494d0de09114c478af0de33cc6889204848858cf2849697928e09153c4a96d08f314aa8b50ca18c508cf4a41e4939472162bc6792d2f24246294d1a5911912b2454978792c657cb69553124b4a6857ad26ec8492915953c4bc4a9bb14a164368af29ed08a193e6a4479aa2b22b242cba92d16a2b237b0a25a5b85d8eb23642ca597f0ab1aa17967356194678975bc102c291b16e8e8d0a5258c59c4486318a2dc4ba8ea0805e27c5d92716c5288719e2242aca11493ac2dc972049c87b1872bc1dc47aca674204950af4bc9b0244b72b24096516a2846799d1aa2ec9795f31e2953d))
(br 98
(k 8 32 0x11329e4e88114f4a4308b50de1c40b62329b8b9a92528871522144a89b32a6a4534af16a2baa38892ca4e4eb07588b24e20cb715e2e87508c9290ba7594925e4dc4d95626410e4584394e0da4a883132224d5113113464b991e2269685b8a68d0b2a5f54f232a084d9511564a46a8912e42dca79471b12e4ae89131e264529514f425abe8a516e4a44888327c6b43a9af3265a4cc895156264d08b72fa594a492d0419224ea122ce4dcb98a0a9e63cae919106102274a525e56c38a3a2962ec42cd892d2869384295611d1bc5595214e2bc2b06d09f49cb51272dc53d1514f23a294b389f58d11)
(br 103
(k 7 23 0x2e91d1325349494711223ac88c890244c5494109d04e13651c9e8ca5248d9291720532951d14756c1951341424e5088b13a504d511d2525051909d2dc113545853265349b8a6a124f45056d2b627a5455909d2dc4c8a0a3a3783554106f6457d0116574a51b49c9493624b42e4d5285a112711327442c1747b212184af0ea2924288b27a4183397516222d1502bd272844a49d1624b42ec4154144c45850ac64a8e7)
(br 91
(k 5 21 0x53c2ea3c9290ea194b6959152889552fa2844f84593a4e4a513d4745884e9220d24b941)
(k 8 27 0x222859052822c44188b12216d11e574a50aa50c850ca1c44b8af05754f21c21ceb05390e1525089725e1a41748111d1945587508b15451d0b2e40511b4b50f25284b9626a92d05aaa29e82c4a522250ca38852821ac57858a0a4d89693d26424e5a94f1362c42e48f27449c13625c308a12c646c3396a2743b8911d62bc354431731364dc3ba165c86310a4f827c8589d09f26c2a8a91020bc504d51562c4354970d515e329724a84b8258da448369414642322bc2e9271362245494a46c49c6528216a4a48d8890ca2129b94713614e4392a236534848ea2362052d05aa2251c4891e16a4249709111944475a7a12e5889385c8b15744f8a911e2548504bca70ee21c5dceb10b27c5c94a25c5488f2822c51d0eb0eb5749691929a53ca08548b92043ac2e94a5f44b5132122362e452a3a08c95e2644b8eb5049e8c223a49c2a8a929a44ca785d14a27c9e9190b6589aa5d8e7)))))
(br 132
(br 150
(k 7 22 0x1270da51c6a8de176a1a821764884d9621325244889f2045085789f1ce6086a8e21aa4dd4d0b0a0ab282750526e6782c4409aa8c84f8d53344dc5248147431427c5d99a8886693d2264445586691e3555904c987504b2947102284b088e982444588558aa33cb7)
(br 147
(k 7 24 0x14b5345694f13262cc696f044d47286574d51472ec5298d1824dca6aaa2826293b2f24143151116e20a4d88899a13aac89ba161713354904458f50c5c4a69194ec608b8a5e286ac8a1a9e2aea08b794d28225e6a98b26ed081d93b26c1b46a8bca863084d97125ec68664a512e2b447937524534b9911326294c289b15a14cbd8c142c414af13752d1d)
(k 8 23 0xad2da614c696f18a334b295d2b2444a19492aa2229e8574a1a6e594b79791821323893d10527a2ac4e8c119a4084f57d5b42baad88150441c30a62a7a888c786a897574d88c12225048d8af14d55cb79852ca858859652b655c8393d5242ae50d372b6305590cf16359ca785ca0e4da3a2765355111b44c2861e852a3a18ab48b9ae25444f46d12a18a4e8ad0a52d42ec8ea9a14a83856905304464408e733c34a5b4a1a3a14a628952c22645a951684475590a5286314cd0710cd204ac9aa9782de828cd4f4858d52aa444a0a8e0c50ea5c4668692323045683a89e94a1144086d2745086286b26e2d84e99e8e89728e44cb7)))
(br 90
(k 8 26 0x27a2745b43a98a27a50d150c510c4f49b9321542e4a19551121949e89d09da7a4d8d251c4151303897d0ce51c3a91123c8d84927a50c0aa1c4278950d24446f26c4ea5a226564ab0b922c4a4eb09917283827c339720852e48388b1125386515623c125512362749e94a1162e45592e14942caf0c51292361e44283a93641d111122840a48994a15449caf12e2a48587133429e5e4b89372ba454b099528251c3a8eb3142a9132da295190a69724f49689b14d2ac8d8af3042824e54318522a28653882a6e1c527127286b889cabe12949ca0a0e1434b4a885ca8229a9c8cd1d6548ae9152941c53d23626e858568549425442bd711d615252889af25049da326a8e7)
(br 160
(br 48
(k 7 26 0x4aa5225aba93723641c9e95f21650c4297d0cd0cd2dd1d15219e51c9e895464889390428ab11e22c1e46696e50c5491b0692651d0da5d44a853d5b27a9695d1d6222578a7a2623a8388d8a946447454a7251c7398a23a49c9d9952725744a8b9222ac82051915a1b48d94727a23a968952ba4a4d5)
(k 8 30 0x10e5c8c50539193145d8a12b242c609021723d94724e102948408d210e9688e8bb18a57c938690c630485a0a152464b1046481354cf1052364a4968cf1d45f49502e50518a4648e86911657ca72fa23c4b8751822c47593a18a5686285c94e8888e93639c2e41e45d90e3ac9f0b908e9721b49693915a19c4f89b13a1d4408eb314a394b15233c9396e12d1362ac56a262269490723a2b29b93d155047314a596e2b29d8a3a360c5474ce8cf15261ca88ab08526c9391b13a2557d09498ad0855a223ac9919a23227ac08c115a2dc4c8cd2361135ec2dd4f2765748c90730219aaa862a7a3ac355a708512a2e8668b710a3ac6a93e94896a221aa4a53912729e4e46a97d2363ac549132e44b5590b0a4e564b694f36225aa484ea0e24e9b883a2218a9e94d216828a7842d7f18a5b93908e2ec52c9f0f61065784599e2ea4c860a0a2322f66292715657ca79aa2269691b4746f))
(br 83
(br 188
(k 7 20 0x4144f91d0550bb474a388ea2223aa68671822a44e84c9223ac5798a39c23a4e93d13e58c9d86910e524a6899122454cf091272584a888ea221445095919e3042e8a92dc18a2451d19e455191621131754748719e13b5645f4ac906264a78e712e2ecaf12f0e2314588a7a361549e9612a25c862a8e23a759aa09d1375350509d46495)
(br 174
(k 8 21 0x2847389716210a4095214a15240a3215e2325d8e21192849d0a923c2ec9115623a7584e91d0ba4a4588e713e2ac2147911623acc8af94a5d4b19512e423a5ca221729e88e85d90e4449e86906a976528e70a10ce2641d92d12a3c89711e3189491524e4b47596e1814ec8997d2aa6c4614a1971474308aa8e22324756916d302d0838b2220a9c92d12f58441551137286274b188323209627a4e04b294898712a21028e89110e56ca38bb2bc7389e9153acc5)
(k 8 28 0x14208e932284bb20a1c42e8950ce2a4a58b116e0f6678509290f619c239590a2414309111621749691640862a361273148e8b71622bc5291e142608369871824286288e8de4649e91116e22c6093a16e0f6529060f623228462a7651cad91b08715e5d9810bb2b2a785d9192c6274459052864ed6d0bb4f446c50a3a6a8e70c529a4f422c6a97b17b5bc4e8911028e95620a29a8a8bb1562dc5889f1294f488939236474eb027457a72a791514918a2dcaa9054a4c495f2da13aa394b05d8af5344e91d2be654a493728ea188e94d1aa63c889052c2564a197d4ec2dc4449c8612ea2bcc51ce51d3d2a229e5489e91d46c50caa9372a22ac4ea5e5c897)))
(br 76
(k 8 27 0x25c5792d28e50c53d150d24f4a49511362c446ca107925427a6a8af4148889f0d5214739761aa758ac94711e46c4090524408e4d8ea094976a794b2c622c8d8579272369d93d1362ac339510ee20c9b90725e23c8894a2742144e858caea3a3c92f30e4b430247a0a58444d5106f44453c7711d0692dc6a9612a24f4a390713abc8bd93b067604a5a4e17d17d1bc8728e444bb0bb13619461ca50d616e26c8b11d1dc4a8b615d23c3285d1124444f48720c26c53d132ac2449f1ce62805d45496a5250c286ac8b14744b5911292aac0aba2ba9e951236524cf)
(br 167
(k 8 34 0x2924ec758d512956c5798312751c5346a91d12230883a220deba88aa7a50c1ec9390b2864dc238614e4828a197524e15e1bc888cd1435d50b0eb27c22a5b91d22250c9e9750aa5dc338871aa3585bab61d65ed472e42e56315523a4f51b0ab1112dc8291d1421acb792713e50c48a5a464342a49072ce1dcaa9690cda3a9b894a7a59461d470b720e9387595e27c3a88e8851444f4d513d276be975094a2ab094313d23a9c91b11323a4551911523a4889b91d184129255614b419a9691d22a49cb191b28688842c9dafa4a48892d08594a458ab10b27c4886b2b68298a0b92043c91314222442c951222145691b17b56c3d87708b21c2e442c8b2aca398214a0ee4f9432761d49683891256c608529524dc4888506f2b427c408eb14a1943c8ad1222a44d83f28e0dc5312a1aa334508ad12a444a38c25dc1aa22c8889f2bc8708b13e4797611e588e7)
(k 6 18 0x25225e50c4653747456897a2a23a9684398a4f42bd3b16f14356494867aa2286358c50865848c88f12e44d070ad23223a949612a261d0b0bb4442bceb1ce20e44c8c88ca6e4b413a8e99e444b7))))))))
(br 130
(br 98
(k 7 18 0x8e94a3ac4944f92f1b48982046d26c474b92122124745289914428e4da5a14aa896103d13214a36a7a1262e49e82d2ca2641363c87a2165284090627c911712c248cc39790a528e1b4474a923cb284ca7a2e4a082d19450414e5c902282378b51160ce4f840a26194145512c216e758ba29a4b44ed2f0a54748489f16a0e21dc8586512247426972578e7)
(k 8 24 0xa50c0972928cf13946cb086655d4dc4c8679252365844b9712ca51ca896d16a848a884791d1094dc5594a46cb6a5e16aa0822d2f0da53c3889b0aa1e4b18cf2364249522a23a09b23a5d92510b33d5d089aba4749928229ca78750e2135290ab48c29c528408a908d9392128e97225452836892678174b90da47897084a3a194b110b136494ab09b26414c558eb32a1763b93e11b1162845897726e41d1d53c1b4b52140954bcbb2464945588f09790b2545297235642cb510b1c44749b15d4554d11d14a1092e4579152c607a918b38b946c9b0bb4a49b858a9e23a168625511353d0aea3a0de2bc458a72a4b084dc3ba5e4746322a12e9188ea52085424710af14a5a87f27a3accb08d9612464a444d412545a9471614245594f23a32d2d0474b92a232c5883f94e1964f8911ce528992824b4b7))
(br 92
(br 152
(k 7 27 0x494ae89522a5292915e25c1b8c10aa1c4488929150f220c4b8da12a229710c216e538744791822bc4a89112f1b48a85293e184459713144754111d21445462ada11d33c4a8ca14f4750707511d1bcc290719e4bc9299a424294b1)
(br 156
(k 5 15 0x24a314a392f29a144ba89514e24a5295130e574aa8b5)
(br 148
(k 7 25 0x284609272c2214488c50a217601949316c790b710e1b4508865b4cd14a19a2948506149c488c10c52bc5382dccd0c149c3d86119c1bc9720424c6789f0da49c83897182294b68a10ba4a84d85298a458939622825a87112542c5b48592728e624334652aa29c574b50aa2aa5b871122216628b118214a8ea2a0a129551)
(k 8 31 0x6283cae25e439c910628bad2853aaa25c22c651521b458ca514223a0a18da60479116a69752360ca9e8508ba144578970c21c448951494474b112533449424cc52a25dc4d86091642ca395920e25c9790a16229a56c9790b27614220c1c8790da528911628e96d2a22c29ea121624a808a3c98a085314ae86715e0ba2deae9bd13e48c790af2a51d03c98a369750c54244b8a112a56446c11d49c548450ca4989295e1ac24a5d56f2fa5849b96e12a4f84d976408aa91d1d40de4986530a5849e84525e4dcbe923040a3a5b97515e424c505ed6f204cf33430e2dcb799720e44ce2975286c0897196254ab96125e226939550ea5f4b69692ba42c9ba8e2c445a8229a24e2a48597532a1d43088518a5b46d15e3044584589a1168e8cd4541b44591b2464dcbe8a92124f44d96d2a25c4b5))))
(br 142
(br 103
(k 5 21 0x9b8b89412361a54dcd38cb2820e49e92332a614b2a121325b81fca522c504a90e216e928ca454428a7)
(k 8 23 0x5285795a49442852a1246c60852a2a14aaf82d0e714e1bcab0e20ea46c9b0e72a421c8f16e10221c204308ab2b60f24d87f2dc5384088f21421c9f08708727c2f65594e424af85b3042acb89632a41948309289314e22c2f95610e4dc990b619423d0946c1068d95e08b4c42886f24a27c5d9ab24e4f4538ae95e6048494a16f01e50cb72363048483b1272bc4992313e0b4911ce628126478a52ec9b8a710a1768d88da4a4245b8da10e2045589f14e2dcb109126e152b188b1824b4a084181a13e2bca122a1561423287f0aa0ec408c125a505290651562045f05a1b44b99627a18912358cab106284ad8bb16359c4b9274943a86f0af9411bd2d03aa82be8a0a6e13657827d5715259ca78a546c11e8d8b712e1e4204a106f4b4b884794a14a5792618a5c49389394a5944b8a12362bc5bcb7424cd))
(br 88
(k 6 24 0x12d14d4a49387512e19425c8f2ca4e4bc92f09a4c42ba94a4a424428ab2fa4dc8d82ad590ab4544795a156b886792924aa088a9252524b53d)
(br 152
(k 6 20 0x17d574a522a23c49448845334574851955b456a521854941bccd0995a453d710cd564264612ac9b90909f46c3349390b28e2dc5688b2fa5a45790919e4dc8d95d1525b5410e726e968c1)
(br 156
(k 1 1 0x15d)
(br 96
(k 4 7 0x25c4f94118122a40a521028d909)
(br 86
(k 6 23 0x93818a848ab504578a524646c99216544c485101fc9f1562649b10e2dc458c515e244ae93d2762946795114242d291912c25456512d1322e853c50a525e4b28cf24639d15)
(br 132
(k 7 27 0xa199a4097927a48c32a4e104288610e25b4558584a393727a40a822145a9650529372da2145a9653352f12244c23c66a4a46c4950b05d88f05a32c2893d19e2dd411421c4c886d2aa494be89126e2d52d026865264288753422549188515e6041686d19a554928912e262951)
(k 8 32 0x948558555150ca3acb6a524f4495412262269798a2a2b28929152144955906294a1e92d1251963a88a9420754a4b50859274a44083d0a50578a74a44a8a94549183b1b497832a5a4f48d93711e5044a44a4a522a23c3a8651255949683d16a6297609396d4a430859082584b89150ba4ec978c527c4887126e4b4255412862ac5484d85fcab07727c3ad2949427c9314112c2c69292d25e9382524789f5046289118426cb69612be4b4494c51d64553d20427c47937156b2894a0e1521bc970450655048a8712dc1291e49f11e164ac9371564b43f94109f184208af28625c628a90e25a99a39c46c3349288994a94892892a5239c2945d0a25e429d5d1221c5590949252054d1291844593733c50416a8aac2226312315271a14eca093d02a9762949e96a948ac87a27a28294ae227a455650aca5a9b896a362ac99))))))))))))
(br 84
(br 140
(k 1 0 0x0)
(br 164
(br 130
(br 110
(k 4 13 0x11d29e4bc9d86f1324fc99885172314ae91b)
(k 8 25 0x2e44f8b713611e2c4a52a207d494eb1ce2bc25c528b51133acab0eb1cea985288f34c1729d9391a625c2ad2f2266749f8a7aa6468ae8eb2724bc4d99e07d3ad230eb13b34c9f8af1b444d3723623e33c6592f1410ba5d88d8b90ba5a841d412dc3889f8a7a664dc8d9732846849114a1374fc979335c4a8ada2de22a5d8eb23e46c4c87595648c2bca713b34c29e75b3a1d6b68e73144bca79431624e4d095127619e8d90712347c4c97126e564b6afa28233c5cc8d1225444788d96a41cbe85da6e1cec888a98a2dca78559a6968ae8810c22442885d0ea2848a89f0a099e23c1dc6f0ca2044989914a0da294838cf0fa194379365d98509353c418504852fa53cb185524a6644c8a7302658478cb2c432cab12e2bc73822ccb1725b92d0970b712e2de679720e65888f0cb4b49f8551322ac29c679a61721729ba0e17216265b32172a98af0679728d8e723414a4545dae2494558990c239ca08a73151d))
(br 142
(br 88
(k 5 18 0x234ad9152de2bca991b0cb34c679952f24944b8ab2821844c8a7)
(br 152
(k 8 27 0x650ad9a66288330a1f45785d94a15a3d8750569766788599625c468a79ba14a9290719a39c2945748996b14e1549c9692e2b295b25a494a096e05791e2dccb1ce1d42646110b2ec468970ad996314cd2ac14a1a632d7d0c24b4a08752ac3e8850da1ec23c4c89b2ec468a719e41c56a3e0a523c7386119a234a1897169574aaa2a00c5a547ca52aa4bc9b95b2167448d9952d65a453d710da1c46681dc698cf1446698d4943154114e19e568851220a519e4592f23e0f43a95b10a2ac5b86f0fa334a091a374b9)
(k 8 28 0x2bc559230f625c3a8cb10a46c508bb2a6235811255e42ec8b29e29c5c9022a66348596f26e22c8d8d317641c13746c458d32b5811551542885d11a1f4428428af32a2ad5d25aa08494cd1c432c668ab26e5742892d0ca2145387d29e2e45692215ab2832c5d85c89c91f53c489130ee0771958508b6d48129485865aca11e429952f20a5194cd16b554508668e233c539415c4136528a10cb334cc95d1728a8679ba12d0cb1765584c91e2895d24a22c264a70fa2b6328b7a2a09f294910b922a3886595e60453cdd15a39cc5)))
(br 110
(k 1 0 0x0)
(br 155
(k 1 0 0x0)
(br 160
(k 5 22 0x16e2bc3285c99e1728d93f33475a4a0b4988c5169102334588cf5f4494752ca214b09072da574468ad)
(br 184
(k 6 25 0x13316a4c45892306594a065a4e5ad152662ecb09431a64fc5596222a66850af248c28481302a68b688d27e54499066a662045351f19e48cb696124e9c88a8e714e44c9198b2c2204c525e2e48d97d)
(k 8 32 0x1893ac5d91f1965a458a9a52854ca531a5bd9113221496a4a704174a793f382b29b116933414a658b927e2bc5d82d1251346988b3621744947d14e214812364e4d096d2c21563229693b0eb534b681965891f0bb49d4d2ca5b45649914d42c244610e71d4919395842bc244cb33423c6692d0aa22c75ade0b1564b284d2765b4d30b692a4b4328852ba2dcca9890fe3346596533c2eca68b099a408b94542a66047594f27e2648d92d494b6857aca4ecd096119a4e57d14254429e17d25ec599a654a69511161945d8ac89a1d4ab10a34c678a70da0a6a4aac85d2e42656d1151f42fa92a361152ac58a5a0cd0da22c539a52768ab42988a69311d61945a82d07a6842e88fa2a544b69392c229c968cd31422a9698d2da41c4b90b19e4ecb292325e0f4ae9552fa144c09312b4095065ac2668cf684ae8810b12954d0b9244538b095a144e0858b6222a988b5115264c09512365f48d)))))))
(br 115
(k 1 0 0x0)
(br 101
(br 138
(k 7 25 0x528288aa85125e114ae97114f5f4a54c43292d142172294950cf1845e4999471334c4cd0528ca3e86286150c25cb514f13625c50c4453113129432ac24ec9914d1312e52509894a898528472ae33c4f8b70da4ec8e9622da574ab837a5a42c5c9b911a644c49652f24e44b55929a2849d83ba2648c53d1f12d4cc265470a51725a897899494d5)
(br 176
(k 5 17 0x47c4793728e2e4da8eb2aa565110974c4b69512264bc9c8d5)
(br 110
(k 2 2 0x47447565)
(br 142
(br 106
(k 6 15 0x6682ad3756c4dcbb15e50c56c9709122c50c8993733c1063ad7926453c56d695cc25d3115d097614a189947c2650b0970ce11e5c8470972bcc08cf2824ed33)
(k 8 30 0x131494aa8a11622acb2840828898a6e2ad4f0832c44946512516937a1943e96753cc295d444a505ca629d85e4b944c14a1765b96d272a79131064b4508cf1544dc59458a9e4881324e87d12e2e57d0aa578c29d60ab2743a86f10a1f45d89913e33c579360531760b72ac4fa9e5294111e22c6786d25a1842847d11a4cc429120459d65b94d0e25e4919b52e2184c0875a222444d86f08b2c45c4528fa28426d2d0b693a4684e90a13a408b90b89315f5850be93a5e55505ba4a2e28898129e4c45cb3226e5dae60831422ac1dc9704f4cc3789888a312898494b75cc58d434dc29eaa9735f45f58533405c4372c69b8d323cb392f13614c5d8b92943a95725a5043f84c9131365dc5781f2ae5584181ba6e58c2bc408cd13214cab1a60de4d93b0812749f14148cc5))
(k 7 23 0x50c4dd3130a2ec8594726633c4092309b47c5793b1723acaaa225445293925e09d53c5a8bda622e46a82c6b6afa2dccb8812ba624a6a8e28453cb106aafaaf9792a24e428e5ca462ca274bc989172534a8a5e18a29e6684b8ee33c5893136aa08978a3a828982e45a8975f49b0af15d13a3b8c53ad25)))))
(br 117
(k 7 25 0x3b8cf1422c41d4ad05097653cab8990ea26c6f0cf1f43686b1050de2b49511623415e4d93a0a52bcc509d27c504988ad2dc354830cf20a286a69722142ec2dd252d420aae94130a224428831532745888d0b92dc2dd110d547423c9916a26cb09561aa838dd)
(br 105
(k 8 38 0x22220e14a5cd3122226ca98509612b654ca388f47c574a798a2b29792314f4e51514d20ea08355410d547c3e84da9a20ca18750af4145f5114942349894116144482a5a107254b109d1aa10547cb916e6782e5254dc29e19f56c29a3e1d43199715a4ccd39990ae1dc3596b0b923e8594309610723c9290e2a64196e2844449b0a20b92165298a1ec2dcbb0ad8a09768392528642c459aa33a1c442c4da3e23eb984d90655497aee0a52e45744e8d524a56d1f33c21c2b421c8f10622c5d9632dc6286d55b41d37098936604418bb26e8d8989370c51dc408a122a60488857a3e23e2b8a796e50c1d49b2ae48cab0d50438ee5343a8813145288d2461b447cb71422b44dc4c9061ec1dccf27c274b147423c5596a0b923c29e4d8b723e255311aa2b6419532ae5853b)
(br 103
(k 7 23 0x10e1aa2149d857224468cd28619414a378fe2c45b814c4dc270fe4bc968ee4549d9162642bc9504ca2ab081ec43a3a4445b9432b46e8298950a08d512a2b5131ecb59611162dc51ccd2841dc9f17b07744c255371622245b8472b64b850cb919a2dd33075105204415112ca1728a84e90a08a4a8990a12ec4ec2625c877474898cd1325286694158408e3795a13a1f4b11313749b)
(k 8 34 0x4548312505b1bc8f0fe2c427c6b0cd0de44c8d0e241c3684ec6f224504b090722a53cb293311e308294b91d45f463113115474b895122c1568e9320a503a9024593724a504b90ee594448fa14a5a82222885d28233422c972e4ad08f94a1549197d24a4549c9692821750510511e41c9d1422266e89b8379563752d1470a50a092d2bc5c8511aa15e5282a9222a63681f2368f87509f1f42bd4306f18a9b88b0ca2c47713214a428448a51aa2643692a2263f89b8d62b42644f93613b26cb507715344c474ad2dc53c488b90c21ac2988b1054942b8230965dc1324397906d4943888b2ee2151312a1f45782d96227c53c359132b2534578910ae194a384383098a448ad8f62c4889050a610a45895132558569361aa2b49689916144c3e8b12d44b41b42acb98a28e88b1321f44a8ad16a2c489a6e2624745896e4785a8af15a4cca79152fa5349896106aa0a5ca0e15a16a4f942374bb))))))))
(br 101
(br 91
(k 8 26 0x7a1092764088e93a58458c2054f2c25c8b491e5443b94a3ac454478b926c1d64e85291523c3e8b9244294b09121a616c4d96224a4c8a7a820f253c4790915e584a10510e223a4895109ea9e988af14f5842bca10ee26c758611321d43f941234494664759725f4b090b13a564a193712525c2756511224a4a4a51374244953119107d4a5151255546141bc914740ee5c9060561d48a9372641d41d4b91d627447899234cd075136234949154b466c07c454528dec288f876264334948611321fcd88a20a24244c87f11e4185d86110622c3f86d1f423c48d294b42bc23d4f1dc11a5ca8612d204890911162e53713a6284e87152923a3ac990da1e44d8af1161165289495d60cdd)
(br 59
(k 8 23 0xab84c89d1561026a9871d615684855a86162888fe1ac60c6e94a11a6788e98214f23484972069aae3e9762864b8aba1607155c859311bc2e64d8c54941fc2181acc5262888cf176564176c1a1614a6e92d1a650d370a4a9e444848a7a624bcbd92d24a52c918eb5041bc5d82d8f219c07cc110625c698b11632ac554589592824249e85d94ab0853d3d0cd13a294c393d4c40ed25282e38204c51a62959f1aa06ebb8eb19e19e42434c174408cd12a34c589430f25d89d12533c355152b258c3b156306529112bc60d3705b37567)
(k 8 25 0x28612e559151421f414c14c97082334af95122211a8a90b2123ac9d9721164f4528952bc354aa94f5040ab4dc3788b28228457a3a47c9792325a3748a91209ba1253d1d12a454a093b1ba6089b1410a511f1bcac9692163549195153c2945c93611d1f53d14f50c0a78fac1ac65ccaf943055a9e8583eab627a67ace08f1f48faee24613a8e8d54243745c87d25a185371372124b85044095e15e849121312344e8851aa4447593b25a4243146f1ba25c3f91608b276629372825e44b89d1ba424c119c2240e26a95e2544d932033ab648cb5ace5ccc186b0fe22408f53c671a611c3e8950a61acbb85f0fe20c4d8af25a628cf12e92817c972ec0dc32e9b91d1044dd432f614aaf8950dd26c26d1506742cb1)))
(br 115
(k 1 0 0x0)
(br 117
(k 6 30 0x26c26ca50f6224458450e21765a87d15121c4ea4a41c2e53d10a14a4a8669562c427483a0a17247c8d0bb2bc9888895a11e6a883abe20a858dd1251ba354af88d16e8e86a8b910e4182351d2b6494cf)
(br 105
(k 8 25 0x12a26c23e54ca196323a42cc52bc4c8a116e3b817c4a8851dcad01aa8fa9e58c2190b13a264772c408123cbb21c5244a85da9eac84750b05da9e4394a0b747c4590611b47cbb99e08f47426cc511d244568b119e65ca19630be136b38af56c20a1bd1d22a22c418a52f250cc116a1364a44e91f10b234cb91119e54c8d85f2ae9d8cd91b08f2dc47d5710e2ec5a8ae16e1325d94115633c608b112a4a43152d23e224294ad08e94a0ba5d8813544c4569254442945d9551aa4444aab22d537)
(br 106
(k 7 25 0x50c0768e9b325e4245598a3b89909523c0ee5588f2a211c3e8992b2294872ec50d0708f2c46693b10726e3f84dc205092b248c52a8652c558992821f43f9772c64b8ad1422864245c90620e544b193b1561fd5f03fa0e458479092d447c8d)
(br 103
(k 7 17 0x1422ed2515b24a5eca89590a88922e4534a41fd610812b2444b19055042e45d90515c47d1b0832ee9b8294b592526c8b05693646c5d9322524544c88b2c246caa92d4ec0ec8d9371672043ba121431322bc3f94b2ee22c9293b20c9d)
(br 93
(br 110
(k 1 0 0x0)
(br 131
(k 7 22 0x25a2b62e5291622944085a8ad93b2ba624afa2250c29ea697147d150cd564aa8a7a7a19a9b88aa5e16c3349728229e4ec5cada0f24450912d26e25d3112d0b94a50508a9725043f8c50b72da31438a520ee5a45c95f2851d)
(k 8 24 0x46c06f26c88a9e56ca184896e6685085b82926ca194a03ca9e3b95f2a256c2f8870763587114311142c3896d22a264af92a29e0ee4d95b0e20b6529511165c84dc448ee6285c869111494588711322dc8284398a4b49d96a33e504a79770fe55897059d1d0ea224588872ee46cac94f1dc4c82e47707926ccd1310be0fe4586f0c616c298c529409b314389022949896e07729442942062ace3b88b04656c3f86b2ee14c488b1132284429561311e450cc52ee46cb68472b22945093b1324a84f49283b0fa4a49185299a2645b9363142e4ab0a64b45096a0be224970ad8be50d3747c2dc828c50379532a250c428872c2a78b914242c3885b1432546093120a4d93b12e2b836847c66936424575510f65a8892be1dc829310b542c17c26d311374444085b89d96a4146d08727a53c29ace11f1bc7711f2764498a2548f)))
(k 8 25 0x8595e264849252ee23e11aa78c120a4f49292d1123745a82943ea0e1724a4b1a3e5ec4ecaf16a0d68598a4583f89e0ad22c9708385353cbb8b515e54c6e925246a589d99a24a18a4449192d24a4243f8c122c4c8cd2c62d4a78418d6a1841caf0c2454668ee27616ca092511ead80b916cc510633a668a507119c44a3e05c16d9f09e0811e46b0490d65a83c91e2e24142350b050cb94541d83791223cc516a3748b08288d47cb68cd1422d49684f1061723342796356c38a0e0dd114504b929a2ee69d6311e1c453d0b1160d8444349051061c46f2862041bc7d0751151b43899d0d223c3089915a1444191a0ce668a10712d4448dd15c54c8588586b0c25c8bcac2252828b11422d4388dd4e445408b16c8d1425643892d0762c43094906f2922c43b95b0f252a9e2d4bc941212374c126c4a48f85b1164249d84782698a8394b2863188f84f27422d37))))))))))))))),
(br 115
(k 1 0 0x0)
(br 142
(br 105
(br 143
(k 7 19 0x9d29e0972a4b904ba522dca10d71fc2745495e10729463060d57204a79aa2321aec38cb4dc32c26eb999309d55c9a9492c657ca527c2747708d07727cd11852829f84689fa825246a8b90a6194ab86894a32c8391926e304c51d62b495953)
(br 107
(k 8 24 0xc10b71372321826893e4aca7899a4e1e4a509d2145653509f26420c650834543447104585296e608c310629e439212e25043183f1625c89895607d27ccb04c46f13e6046888c8d126641c328b92be4194a1c4a095229a13132ca52bc53c608ab16232c5c8b70e609c438570ce4644545f05f19483827cc13445483f2844948d94b0ea49c9089ca0e3b82ee9b84b1865fca50ee14a4283ea2a2bc959092423f89394b25257c5589d0d116e99894a2a0de5c9071414c44d44289d1fc53c588991521dcbb97b2624ccb68b92ea8d89895e484ad)
(br 131
(k 6 22 0x1065a4a482dcc5a9e204a987129663c419690c52bc9b95f23252539045a724644e9421422bd21060a625689c9151fc54c1fd372fe4fca08c30ee2724e89caae52c5695f3445252b)
(k 8 29 0x2e45296f2be29216e13e5788312621415ea793a63ca093f2529c9092424cc2dd7f14f4dccb0cb25c1312325fd5329a484469351275248483e93111a5dcb594953cab93732c2385b89726e2988b2de1ad7304fae68a82e56905f2944e857a622be50893ae62ae9a865a322bea0857cb7a92848b8b1e5fc9b89a90922aa78454848531565c9161964a49f4ac274958fe0eb2dc61509242454af84c5152bcad12b19614a49c8d88522a52ca092113a4e4989732c653c4887127c3389596e4fc27c7f30427c274a493126e3044988d12e424998529aa4844fd2732c20c6b1524544590e03594a2e52b2e653c4387f30c2942742be9c93f266274bb8eb0c346c92a6e1bc9590623632c55a6a1c42747716f1acd108304f99615e46865a32194a0a7226e928564cb534232419822929392b2960a299860a1209f32d151161acc5))))
(br 140
(k 8 29 0x166304bb88734644ca78d118a69cbe8cb18602dca5204a78a154c24a6b9564c46083b98a1cc618a999617a9a95e0b717a214af8b35bcb69571a230c62a0e196c5832c55d132bcba9311132de534af86f52cd508994b2bc4598b29e057996ab8c361cbaa861820659aa5ccb7aae1c4af2ea22c6ba3e0a1274598ab12e30c7f05d56f2bc3628997a6f4bd8d123e32c6191e2ea29a6b8c329e3542a8d114f3053704789595e4dc9c95f0f215e6085f294498a992e08f4dc6593a0d72dd4b0af50ca086b90a3442be5298b30c5053515326a5a4d509499662a6614f2dcbb94d26256c838b696616f2dd372523545087911e25ca30b72b42ba5a4ada6a57c505332fe15ea79571334aca196515b62cbe899aa62a6658d529a84834665cc39732dca6a7250cc797f33262cb78ad2be3541aa2f4c31823446289d47c41ca995f31e574cc96726a354a1a964a4ad93358c15ea58d515a4cceb)
(br 131
(k 5 24 0x22617a599a536662cc789f2ee57ca78c99869b9154e4568c51aa1e4bd9632ae35c57921)
(br 101
(k 6 22 0x4fc0ee274ab2664c43a8851130ee2bc97614a489a95b2d25d54f2563444fd3713f5942bd7324e1a29289fabe2946a915)
(br 143
(k 5 13 0xabae617b2ae2bcab24a284b714a354b18589d626eaf8d7)
(br 155
(k 8 25 0x2941822948b36a2345688f46cd70b92dcae85b95f4cc09f2ad651cc2cc568cd17a23c5b8fe22611e9992e2362dca79134fc1132ad6528c5bc4ba1214a4245b87f10913e4fc9717a0d129e4f86514621c3fa366185a45e88b2cc46ca51263044b98714612e5b8b78a1afe9985b897234266668a530c11253cb72362b425cb34fd750cd27e19a6d45e89727c12e5e91e09f46c9894a14264cb715b1ae304baa86182ae855a9e9a88d8d7050a36294ab0b32742ac7f11b1424588db0e28c5b94d2ba9285bd09382274a99bd35661c4386f1464ac5593f35453c5695f2e623c2d8672563446193314f46cc504798627e598a991a5fc998851a52743e883142296568a916207f2dcbd14646c68859abe354eb)
(br 85
(k 8 29 0x2262cc3b98729a5dccf94335e56c2d8295490d5a7224a8d89f30e4594d08b4548499f2866b8599632b69f856d3f166424b78c11622f49291b0e63547f1d6a58a58d714b23cc3050a9e20c569465fc1aea593f14644d5f10e15f50cb49792ce62cad8c11aa23ca48a508917259c948c28ca6197316f2dc44d2513e4b83b868aa69893302851313e2a4bb8b113a14a6b8c529a30426a3051315227d4f17a242a98b912956c2946b9431723149495d2ee56c9fa922426a8618c516e3351513542435d1b0c31ae5dc4c8a9172274628bd162604ad89749435d331d6a59312bc226ad95f23627c2b54f0b315a988a795e242848a1a6610a7586691330c0b7a965ea6a44c68a922262dc5994326229e8493331456c4294f09f4c4998eb15e4e8479312fa28c4996318a20cb996709f11e59897226534a18b74954112518a574568b31092dd2b)
(k 7 32 0xaf44cac9792fe5044496713e21c688448ea5349996d16223c9a850c0ba4f88925650cada4a1543284f90aa093f2261f4468830ea23c518689622dca48c101d58511e3445b93f14644d412b4b29421132bcc322a1666a89c94a0a10af33498a8230cc793f2924b8c5))))))))
(br 138
(br 105
(br 131
(k 7 25 0x4b92b28e4e425d310930b9294399ae574a79530af1dcb88459aa4cc2e53f0b0a5e524a393f0b14c435457ae64cca79862640c3534c78991065acaeae615ea78a7a924cca98770b93549fa520974bc5796727e2646a8eb29ea583b98a1ae5a85344695d2ce2dea7ae61ac1f8b98de5243b88315e262a395326617c9f90e17252ca30b52623544b8fe13f52cb71812b212e4c4534952b228cb90fe2dd69)
(k 8 32 0xb786596918657c9f14d2564e4b693326a24aa4961102234574264a52da1f4af8c316a27c5488112b354a10a15f408d2e6be9336bc4183baba4bcaf9974c4af12f0cb27d670972b44ac61afe12b27c4704ba5e30425cab0775744c57d15a22c618b390651c530fe2de57c6b044a621124096d0fa22c3b8ad2dc2be2ac9493553427d6f25e4e41ad4f0fe21cbf96d15a304204b72c659cbe8c517ca580a52e56930e6652b2c62569992f34e2d24ad6f24214a92853cb96544283048d0fab28aca6215c564651651ccc4858ae211a5a8b8a3614a2c54b1690954ac6597129e484608b54d417c609711421b4548b50fe2bc4f8732364d4ad0e986b0fe2bd4929a94857d3115646c9c82d42848d2c22a4568cb1242b45709f2ac1bc5895f1265c88d8faa482de94a9e52cb89615342b44694d4bc2d4af5cc26a9889288d2e215e1d529102a7afa6b93f))
(k 8 36 0x57ab622cb38b316f0c34c44c4b71494d45c883a5ea785343a88d30e5f4d48b74a45353555c41d530971aaa389895a1614bd210b69872cd2713523661cbe87d11a2b45593120c4bd330ac8a18254a4a861424695e11ab088314f30c449090a619aad93314325e1844889f2de2dc39ada5c4588294af494429ae1ac53c8f0a11fc4bca69660392945f4af16254c3f8d51821ae5349a96e2cd5d0a491654cb89611aa2c4a78c518256c5995a0b7186a1a7e2924d46a8c51821fc61a3628c574eb0b919a4b9562520b6a4a2a466a9e4e4a50c20cd15a57434b429a8951321ae5b88d0d524a909710509ae388c697d2ba6086ba9a14f2926b96215a484b68a11aa234589251d6418a48cd2ce494468a52c62c4358b725c50c892d4484668599ae53d0752c958cb))
(br 146
(br 141
(k 7 25 0x1a2282579472d4b30be21c55a9e4c4b388326e65c4dc4c84dc4f9412f41785999a5a8a790e17c5081fcd11b417d971592c453cb90fa0f617a2cc6514a5789b8b513e5044107d0d12f4c30bd14a989ae14f13e6144e88719a4c4498792943789b9661fcad8a60ab2cc4a9771aa20c368559ae1565287d1dc1566688317205e8caa08772bd7304796a2ac8906b9a23544489315e2ac5c86b2e6314d3)
(br 147
(k 7 24 0xbe832c644a914212f2754d2943485c8ea4d41cc5c92a26268852a962a64c87734c628be97a2a6478cd1021a606d0f61f4528650d24bccb9961cc6185f2561bcaf1462045e87f22608f194b335432c2545e95e29abe9131ae2cc5c88109d172668c5262a0977)
(k 8 23 0x16d35c4c8a130a22458d132bc2fa5b81dcd72f42acc317228414c3b8651424bca091925c2ac5c99a54d4b06594a2e4d31133540cb5f4579aa54c2e4654c415e166558c32da2fa5e93718525c2f4891622fa9a85589735468844caf26e27ca3062afaa0a962da54c52cbeac628c5894126e8c8cb12905596617a6b94f0b50b92cc2cccd2bc5a4949971aea0a9647c688a7a56282af9930b132c2d437e284af35c4b8aea6a15e4f8b12828c852cd758c6bcc39932d2504af91f28c6dd375bc17d52c5bd211222c46894a28c618cd16f29e598669720a5464a12522fa9b8c52dc58c1564dc5497d302224659511725285293a345590d213a948752824d453cd518a6982a42746a8d113e8f8d70d2196288b11874dcd318a1b4668bd4c539)))
(br 154
(br 140
(k 8 32 0x1610af484bd2e2284608d11aa32c1210a6a725295d2b65945494118252d631125789f2f62dc598d730c2da9caae13e2bcbf96f2ae1ac418579664aca30d734c1612956d28632cae8c14cc2dead95a29a1a452a9e2442262953914d53cad98a4dc32c11ab894329e6a89f08d23c23c5b8599aaa585e8d54dc2549088d0fe3444f8a516e304a08a161c2bc2f4ab5ec2dca311358c305330bd1a2354ad0c126629a2acaf15a244509ae2da2426a9a610a226a598a2ae52c5b8d72d232c488d31425c55d42494830cd526e5740af2354b34620c9b94d266629d614729e5789086aa9a53d6328635d31)
(br 132
(br 105
(k 6 18 0xae96d0c52345697d2964dc909410c5282a78a11823443f8608a511253cb50d611620cb706bc8d4dc328ab15a1ecd7)
(k 8 29 0x34425c16a35d131662262f8898ee6a44fd970ab27c2ad992baa59673165e8468bd53c52d4329a14d35ca18d12b423411e2ccc32acc502ad7329e5d4b59272aebe97f2de62cb486d1ae50cb394d2dc04bafa5596e224a69670e635cb98c317d332b48abb166685c8b30a52aca115b2c62cd310ad1ae2942d4628a5186ad85a9a2334b388927e8d89884b8b72242dd3f04b2b43448d8c22e425d410b714b2ac8d0568cd4fca30c114d27e5bb760b32ad970cd0c135c5c88d284156688b512e574c313f236328568618cd4fc508ee3722f463cab262534a48d753c2de2366b88991e44859b7a57435da714a2b4c58872fe53d73053cab1a25bcb72ce56c8d86898662a6e0b30ad2bc9ba966a89385a54123c2d29995656c988a51466646a9574ac15e53c9992716a3444499a26e3694d14a354cb))
(k 8 30 0x13e34d3115a0ae99b2a22644fa7e30c12a9f97a8f9272b2224568cd2bc2bc27c65a522b49388753c47c5c91e1d6a48236ada6253cab8a52ce19a5249f2cc2e62f53123e5b849c9ca9e5a88f94228e6b91328616a49c2bc418478af0af2e4b895d1028985c8f21564682d4ad4a42d450ccd2c66185a8b9284938575133552126646c758a6ab224ea785b88f3141829395952469a9616350c5f42e53f23e49c50a263ac4fd312362c6a494f2c22ba628d350433e5989711e5744692f2ce545690b54ac1d69f94b1a25bc4787598a304698ad1422ac658d713e46d37)))
(k 8 43 0x58c2fa9885b57d2c21e44088d1311961e4c32de27250a32574a895e29e5888915a2e2628bd12226217cb90c356c57d490d34a457c6b2d20a52426185b0f25ac9491e23e41834cab94f11a2f4619472bc55a1208f1a61ac4197f2b6524b490930c7f11611947ca31314aca18989661962ccb50c34dc4dc98a6626e9f89b8b352c5249092911e2cd2709ba320b32bd310ad484eb058cc328e284a197f2524cc5a88f484af96f0fe5a4b693f166242242529291624c4b58b31332f4378c53ac4bd4b1121d6a7a0e2b60ab2825954318656cb79531463acba8c552c9993909709c98a20e3a8ab0c5234c59731a22245a8730eb1fcb710707f2dc449864bcaf8a593e2666b8bd4dc4e54f24e1d64a40ea75a6e98851c9726249ca18a310252c8488929e6a85589096649c9993929e4c4af14332c5bc9fa3e4accd))))))⟩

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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1.H2 := by
  intro c p hlo hhi hc hr hb hs h3 h16
  have h1 : 109 ≤ p := hlo
  have h2 : p ≤ 109 := hhi
  have hp : p = 108 + 1 := by omega
  subst hp
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl
  · exact one_case (by decide) closedAll.1 (fact_or (fact_or (redAt hr) (redAt (p := 114) (hq (115, 0) (by decide)))) (redAt (p := 57) (hq (58, 0) (by decide)))) (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt hb) (blueAt (p := 118) (hq (119, 1) (by decide)))) (blueAt (p := 112) (hq (113, 1) (by decide)))) (blueAt (p := 147) (hq (148, 1) (by decide)))) (blueAt (p := 84) (hq (85, 1) (by decide)))) (blueAt (p := 156) (hq (157, 1) (by decide)))) (blueAt (p := 165) (hq (166, 1) (by decide)))) (blueAt (p := 75) (hq (76, 1) (by decide)))) (blueAt (p := 174) (hq (175, 1) (by decide)))) (blueAt (p := 183) (hq (184, 1) (by decide)))) (blueAt (p := 66) (hq (67, 1) (by decide)))) (blueAt (p := 201) (hq (202, 1) (by decide)))) hs h3 h16
  · exact one_case (by decide) closedAll.2.1 (fact_or (redAt hr) (redAt (p := 114) (hq (115, 0) (by decide)))) (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt hb) (blueAt (p := 118) (hq (119, 1) (by decide)))) (blueAt (p := 112) (hq (113, 1) (by decide)))) (blueAt (p := 147) (hq (148, 1) (by decide)))) (blueAt (p := 84) (hq (85, 1) (by decide)))) (blueAt (p := 156) (hq (157, 1) (by decide)))) (blueAt (p := 165) (hq (166, 1) (by decide)))) (blueAt (p := 75) (hq (76, 1) (by decide)))) (blueAt (p := 174) (hq (175, 1) (by decide)))) (blueAt (p := 183) (hq (184, 1) (by decide)))) (blueAt (p := 66) (hq (67, 1) (by decide)))) (blueAt (p := 57) (hq (58, 1) (by decide)))) hs h3 h16
  · exact one_case (by decide) closedAll.2.2.1 (fact_or (fact_or (redAt hr) (redAt (p := 116) (hq (117, 0) (by decide)))) (redAt (p := 135) (hq (136, 0) (by decide)))) (fact_or (fact_or (blueAt hb) (blueAt (p := 118) (hq (119, 1) (by decide)))) (blueAt (p := 114) (hq (115, 1) (by decide)))) hs h3 h16
  · exact one_case (by decide) closedAll.2.2.2 (fact_or (fact_or (fact_or (redAt hr) (redAt (p := 116) (hq (117, 0) (by decide)))) (redAt (p := 133) (hq (134, 0) (by decide)))) (redAt (p := 139) (hq (140, 0) (by decide)))) (fact_or (fact_or (fact_or (blueAt hb) (blueAt (p := 118) (hq (119, 1) (by decide)))) (blueAt (p := 114) (hq (115, 1) (by decide)))) (blueAt (p := 135) (hq (136, 1) (by decide)))) hs h3 h16

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1.H2 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2.result
