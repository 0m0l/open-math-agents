import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R2.H4.R1.H4.R1.H3.R1.H2.R1.H4.R1.H2`: the innermost unequal reflection pair
is p = 109, the pairs inside p are folded, and the colouring extends one of 3 partial colouring(s).

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
The reflection step (`foldM`) reverses every lane.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2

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
    ClosedState 109 238 ((Nat.lor (Nat.shiftLeft 1 108) (Nat.shiftLeft 1 140)), (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 129) (Nat.shiftLeft 1 118)) (Nat.shiftLeft 1 114)) (Nat.shiftLeft 1 116)) (Nat.shiftLeft 1 110)) (Nat.shiftLeft 1 132)) (Nat.shiftLeft 1 104)) (Nat.shiftLeft 1 136))) ∧
    ClosedState 109 238 ((Nat.lor (Nat.shiftLeft 1 108) (Nat.shiftLeft 1 115)), (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 129) (Nat.shiftLeft 1 118)) (Nat.shiftLeft 1 114)) (Nat.shiftLeft 1 116)) (Nat.shiftLeft 1 110)) (Nat.shiftLeft 1 132)) (Nat.shiftLeft 1 104)) (Nat.shiftLeft 1 136)) (Nat.shiftLeft 1 140))) ∧
    ClosedState 109 238 ((Nat.lor (Nat.shiftLeft 1 108) (Nat.shiftLeft 1 117)), (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 129) (Nat.shiftLeft 1 118)) (Nat.shiftLeft 1 114)) (Nat.shiftLeft 1 116)) (Nat.shiftLeft 1 110)) (Nat.shiftLeft 1 132)) (Nat.shiftLeft 1 104)) (Nat.shiftLeft 1 136)) (Nat.shiftLeft 1 140)) (Nat.shiftLeft 1 115))) :=
⟨(br 115
(k 1 0 0x0)
(br 117
(br 109
(k 7 25 0xb94b49a95d26630c5485110f284b887d27e33425e929852922a4b896b0b730cae93d08d19e6688319d24a554a797943c2950b1154d54d052a5a2ec6692a26a2bc9f9371a489829a91a6e53853a3e06794a918831761ecb587f13e23c5190b25e4ac3e91f0a52bc61a3a11d3345687d14625457887a4a47cb310b23a1ec5193f25e2148f85099e4089995d29e30c5396127207547525236204bf)
(br 112
(br 139
(k 8 30 0x4e92d3544689519a314ab8334bb26a1e419c9d1161c44a85d93e1ec4786690a2c4274b50fa538968c528a44c6692125c14a5992d2b43355d1222bc8785fd2d0d552c90833a0e1c43d89684a91a1ec8394644c194b110a1264785252d2de66853a7e1663353507d27c28c9185d0fa4fc488b116a61a722de41cb906294626a578ad4bc4e41fc9f91f28a5fcbc96f10e4bc3e9aa41cd305288112a2ec284b5354579212ba678478bb0bb3544287b07925a518aea5e0fa5742f25995a1bc4297f0f64bc499a618a438b78bb25a4accb98d30663ca495b1465fc9187b2764bc4b99a12e9a8ad8d526a174919860ad5bc3d88518a2044392731e55c5a8bb0bb23cad862afe4bc9a949186b28b694b28a948618ad43c2e427c4aa724bcab8910ee4acbc9630de2cc254a509a2d4a4935095174ad92921e25e5d83d91e2042b4d31865785a94b25e43c228892f22445d92115e2e4cf4943350d)
(br 154
(k 7 28 0x6288d8a30a34e46989314a11e6792a2724083aac619e95897a3e2726588f94e12a6a85784d99e418bb010e4d8da5a8ab2ba29c9688312634c26cbb122224224a529e25c618af17223c518cb11f2749f0cf43433c4e84398a13a5a85286194e6a9391534942da6a8bf24a94847aba2eaa684ea5e10a908cd43c32c5384f9562d49590d2ca24ca98c329a4942fd1b1462bcb3)
(k 8 42 0xb197e5fcc68752722144a97d14624c698cb14e1966a8911760d52ccc30a33145585d09a14d41c9d11a27e5684ecbf22c4fd5709f53c4ed1f11b2bc27e56a8a24e9085faba24e968535252ba1dc4a98d3065e4b791f2ca49c9c94318a4c50f06a8a72ba244b89554fcaf94327232ca78972ce55ccf0bf12a5b49994528653c8f8a696227e3553b15a46c5192d4ac15a27c5ad3f4944ac838ad1466284ad251622ec6788524e41ca511a274ab84f8a515a4b44590724e5948f8973552f11f20e494ae88fa760b18bb272b58cf354488ad18a5553f1161554ed7d2429e8978598c325e5f85099e1dc5399a27a47c9289599e91809f12a8392d27e27eba9450ba23cab996314484af2ce05d2c4bf0c513a2bc8119a24e698408b330c21e6583da0ea188795624e5f42e94648d3b0ee21c2b4a719e46d0d)))
(br 133
(br 98
(br 106
(k 8 26 0x8326e4eb3a45459ca5897a7e10630c4396b04d1bca29074844c49d534c68a78b35f42e2458c310643c8d08b254262568b3106968655210c32464ec53d2f29655d4d14f54c4bd13146186438a6a6e5144a97d1f42343ea3e13132a614b28a926e54d072fa454419452724d533054a5e47d4918d17d15a8f8b713f44cab92f2524cc535370ba9531f4c298314230c5585916e1135f45691a52c9093729a1b5391571a62ae534458791522ecaf332194b304a91a4dca491f4d42345694d41c4dd7f18129ab88c68898a526e2dcbb1451d450949106176238294bb2241a49a9312929c814cbb11630c5095b13720c698b30ea4085dafe176b8a5a1462b49d1912b65fc3e8ad2fa4bc2349543d17)
(k 8 27 0x23622e2aa0ee23e22c9510e5245c8cd4e4a303b9465f85190a4cc9f90f13646d3522a2b44bc8b93f2f22d48d8bf53422e9a8bf2668688ba522365982457126a0de5d841c9314611aada2e1169193313550c122838bb58c4dcbf03c9225984dd1713a5f43994313646c9188f25e4b48a9631724cc9a94a16641c5f9331372eca2a5222e22c998bf0be524368b32b4aa816666a6e0b9334b284d2c6234409492aaa78bf22a46cb592f2862d50f05591756c338bb21e53c43c8b9072e4998291662fc294812929082449ca2e2d45d8cd0b3554978bf27e454b8a265b82e8a313346c5a8972a41174dd3512f081129334b343c43d4314d46c8a97f0812a443d6311714a8394512920eaa85547548453445d371494d45c8bf2e29c82dd3713945d0d08385ca2e17c87a7228c9485b85c92941c912341671dc2385f19a9b89aa1a48425cb921e5d84793720cc3))
(br 95
(br 144
(k 6 18 0x2589993f2f28693b2ba16ea79350854bc8784d49513a6785107b16e5b45695610d22c9788529e4cc1c9671f4408b8a2a13a61965)
(br 88
(k 7 18 0x2e92a4543aa5a2044cd350b353c378a69072ba5a94508da6a948c311b28a41cbe95214216656a3a0b720e9c93304886d2b53707d28a2298f06f28a2e44885d2145c49d0ad4b42e49ba6a08db1e9988b15a4d4bc95d29e2ac95083ae216a9c89992aaf8af93727651441cb52ba8f84e89b96e67829e5691b22c645332f2454ae86f19e30d7d1392aa4d4378cf13716ea68c316a5b4af91f4750d)
(k 8 37 0x244c329e684c7a6e1ec409330de2cc4389f15643c9f89a93f4e402444d98131e624278a1262a19534fc6993b4dc9c96d09ba1a244a90750695349f08b2ccb28665434cd1d2aa252a28568b313e8781d51d16696859a9e454a488e8474aa8ea8696313e0ea9c88696a26e87899a925b48aa6a06a4349b8a30428ba54c378a31561dca787926644c9d1521669484d0c324467915204b72c214916e19aad8a490e1229b8ab2669a9150fa27e4a92d2be2b4a7a360974d48e89f166584b3a3e0c316a2ac698b922a9a87d04d4cd1d46987d534b283aa922b52f0b50c333507)))
(br 148
(k 6 25 0x266b58b52262a50731e352529aa34ca995d10a30c16a4cd49554a58839461768a85893e2ac2a51d11d14a4fcaa96e46c9a90f)
(br 92
(k 8 27 0x1d4af08f27c4b9231466146684e5372fe58cb0967152484a489d2dc618ab19e45c9893f25e09c9628389d19a96842aaa1392dc4b8bb22e1dc5489f25e4fc6691a2d4a290f0cd21a1392dc3683a93e4c4b291519a8388d95252c5181f5154bc09122cb10ee28c9794914a335370a52aa5985b92f43c16e468a299a8b88a96a28a96a9a14f2ac1dc4e44dc914344f8a922a29450d0f2dc15666a3e1554348b9154cc21a479861174bc8f94317643c9b8cf19a254b508fb2a1865b93322a8d88d91726e4180cd0cd4e4b145c3296e46caa8bb23e2ac998c316a2bc8a9669a88394d02c50d10a45cb28cd0ca4584354d514aa886a665b825d172ec8f8a921e0a692321a2a43b9131569096e254518bb3128a8af0fa2d4ad)
(br 103
(k 1 0 0x0)
(br 135
(k 1 0 0x0)
(br 97
(k 4 6 0x1170cd41c8a86694a3545c569)
(br 90
(k 6 28 0x10e2269f9450721a44e86b23e174c686f12e598750ad2ae5351710233507146474d50cd4345589f25e2549a8b1)
(br 85
(k 6 31 0x15b022d3f1522949882f31e5b96512624440887266254b78b12be8987b11e234b197f10647c5192f15e2ed17)
(br 154
(k 2 2 0x8b895)
(br 87
(k 6 20 0x21a865b8439662744189310283810221d172ec4687525e4a845aaa1bc4b456a722968e8309072844d9aa4344f8b1)
(br 79
(k 5 13 0x19a10a096838712b647c5d8810ad254b291514a5988d)
(br 166
(k 7 26 0x6a89c8fe294b712608b2b56b1061664b95f1460e25d8a910245434c5f04595a8684f08b96e50c5da5e22eae814a5550729e598fa0790632c4ad2be4bcb4877122204bf8a913a2848f08b1072ec8d023d17146554ab96d2b650cb747422e598cd0d521c2cd2d22a0ad2dc2cd3f2fe1d4d30b74bc2cc770cd5743548123a234610334b325e5744690d15224d0726c20c6f)
(k 8 37 0x1210968d3354be95f29e2144a8831268b827e8e88f2dca78a92ce44c4a95f4dc4b803f41cb711e4586312a20c2dcbb2c48f8838fa28c91847826ec791e24c518a1122144ae88719a3165c4459951a659cc196125a5f4c39792ee50cae90d27626e4e8914fc8a9072aa5b823cad2ec16e8e92e09da3a5b90209341c668fa0b74e4518831222eca189508ba725cca1933434be9152aa46c4542b44fc7f0e6454d541c23a11d2dc31ad66a91e2de2dd5d05690e3e96220e15a6a91d236454b2abe0bb066ad66aa0e8f823d132aa47c418454b72aa226a2962a796621a0b33543387d10624c488692ba28c408bb41caf85992a2a48f9361451768b90d2342a434d174bc1762dcd523e574a99392aa4fc5191502ec8741c037aa68e96e4ec9094f29256c4a8831768b9152be47cb31132a4a5))))))))))))))
(br 131
(br 139
(br 106
(br 86
(k 8 20 0x2d2598b119508d28a5d9210fe25ca506294ab2847a9a31214a5d9530e620d250b36342ec254a494a22caf0669331668f8c529a59492afa1763344a8f604b2ccb506692d24a5999912d60c2884f0cd0e45888b0f620c9f05d94a538598b10ea69812a4197609ca98c52265dc5a85d5fc52434c1fc458f629c59a8a28ab68a4b325f43349693f2a2064699455346540b2a28a2534a90591b406d09a459622344494a1371dcbb047a9644c9f9331634b45d8a2afe2343909d93e4bc9b852a66296c18772a62ca898a906b2cc4b4d35c453468d454c4b7)
(k 8 27 0x669665dc9094d0cd2c52d2a625a9d8af316604a791f0fa4bc5a867c9f0cd1629f95f0de55cb789722652c8f8b506687d26259c388a7a42594a58a2a4a65c4953b27c28a6686d0cd4b4458a916a53489a7e0cd4b53311363cb7866853a5a2a440a3e194b31452545a49f9a612d0fa47c5343e861a5a5390623e53ca993b226be88d25e2c45b95eb185b4b71522c4448a112e4dc3e91f12a19c69afe1d4628478b30a727c3f8750f61cc234b504a8794b4a494509a6ac5b47d12e12a46858c6318644cc50308452925952d28a1a489294106314a55fc54811a668b518a5396e12a0a528a62a9628a8f896aa25a416696a921632925a44f8c50f2a5a4a09f2946d14b4bc545bd1520da5a828aa594a5a4a496516a494908a967425a469690fa2c841afe4082d438a962342c87316e14e618d1afe4bd4d06694a534b102cc952da5345a83925e2c4468a9106b58c3634bb))
(br 74
(k 1 0 0x0)
(br 102
(k 7 33 0x27222ca70be2742e86b3145896d11e1541a91a1c43e8b90e628cbe8389ae1865a8a1166a692506286ba4a25a539332dc16eb192d2cca48b128a5c4be87d142948670852b426e242428a318a24a28d4b0ad29c3389b8c32929c84faeea6850a5215a6b8a48821ae3785689a2424a57d23e14e328892941722e256894a925bcad8892dcae8c512976c2e4910771b4c19572fa3a827c9b94b15a25cb72662c48f9760b72150d)
(br 88
(k 6 28 0x5c9132ea21c358ea5c4b689314e0f623ca51452144684f9ae2cc2085694211a2c8868ca0dac288117130c3e8b50ad166154428a52c64849d0b52ec54929)
(k 8 28 0x4bc2764e435d4b0b21aeb0889976296ce98d12d5f442836ada0de408578a730c35c978b918655c9d8871024eaca2a4c4835c5686b966524548831764a4a51026354d49418d710fa09798652c6b8619461865da4a5c44393e167296a696531a6249c8c3514242b197f17652ca286d31a35cb888124c2dc8994b1064e4c486d0fa2b45c96a176468584a516e29a0b24bcc311e2ca518ad8fa4ec899330a55ac5757d23e634bb04094a3689d0a6a4a44c969ae2720de529161215943683db121025d8d31d451435d250ba47c428a54a4294619390633124cc898518b730c2c8295754a52d08b5ac494a597311a4cc5c91335c08e6bb5a16ec688524404b30d4d2ea5dc584a6887294535210a33064cd4b12944c22cd75c42a6a695a09c96eb29292cc2eca931426e5194b0c535c418ad17227d0d)))))
(br 64
(k 5 16 0x1521bc9f16a5086b18a18a3b89094a1942748912123c2949b1212543e8d3)
(br 98
(k 6 24 0xb354ca89152aa284b5a1e1f4a28a529a254bd86d1250bb5352f0c325e1ec6711a6349697d0989523a8988a529a494288392b44a53b)
(br 151
(k 7 24 0x90a4a5b84fa6624c3e8bb02b4cd1624f9330d24c44957b0ea266b8890a9213e3b89992e13e438af29e095494bb32c2bcb505b93127ca486b0ee2d4c30ad0ba0a29886914a484a90a529a8a85d9672a630c9f8ca14a32cd3)
(k 8 31 0x54c5b9b311e26c53a7a1942693b11a4cc2dc29c9f274ba8a51a61f42ccb50524790b25c45385527c5a9b32fe234c3027d3d2cc5b90e2764185288fa76634d689b0fe2c43289f8a4829cc30b89863797306f57c5350f4fc98ad616652859b5a4f87b02e8b527cb733427c5b85b9623685c421e5ba7a47ca19660b2d085bb1e2bc7709f0a49ad2664c4a786127ccd0cd21cc286521e4f438aaa05d19a9f8871062a6334b722c20c1530c620c478471bc9d99a1f42e93e24cc688d1622a643c669432aa9e87b1a64a843c1669f96e9e94905b9964f89514a554a90cd2aa24c438951d40b592a2d458a766b41c96627a5483eaea0e26197605a96d34263cb89692aa2c44a89d19a2955329e4ccb58832cd13)))))
(br 89
(br 143
(k 3 4 0x29e654bc929)
(br 138
(k 5 26 0xc315e22ca995f0f22ac52a6a2a4c494313e284588a7242654bc9672c24941e8ad052a6aa692b)
(br 135
(br 106
(k 8 31 0x4f452c9487709d9572c6a79250aa2bc2dca910e2ec5d4a789715e5b46a4448590e24e822a8646c60c65a4a18a539860e24f8ab4f5351294ac0d22753d1124855332a09aa7a65a9a14b2751718f1f4534308a68f2754de9a50aa0f45493b11e5f49094a28427a6293b1171261f44789f2da4e92a26a58892852c592564843092732a1bc2e86511261857d350ca2549d95b1424ad4f2f26684281e53531a604b295b0ca5e4aa87d48423c4b99930650c871125f45d8931174ec5352913e13a4a96d1623346d029c934d45796a10e1f4aa9272ee55c46d4f0da684478a526252d130a516e56831a4a4ad9272de5cc9b943494b89312a22c4ba94d2dc4b8af91e294c18af1762b64f87d0b719a6193b0af10e30cb892712e27cb5062da330d352ce45d1d)
(k 8 37 0x2e2594c48ba534928a713b0f2408659372a621c4b90d14e60c479951534948508159c4f53906712e4dc9390d31e54cb50fa0a685399a5449894912e5ba524344581a5292ca5f42a91e2ec214b91ae2248e8af1522840a124a1dca494f2aea589a98a24ac195b2625b89292927e18cbc95b18a668b92742e49f02749b98a5449393b26230c448a92dc8e8af12e284b68a6a1a5244f8b10be20c534b917418a6691d2f217c419272765242056d2622a44890d1722c4ab2ce4840d6334d72ce4845d89f172388628c34e43e86296a5851712510a56895033424aa685d1533343298a22c448851422b465cb7a3a2bab096e2a29c89aa420cd2dd57256112ad8bb2ce2bc4188f0b72e44f8669622d44aa2e5291b))
(k 6 24 0x1390a23286f13e224c494d0e21f45a8810274ab8912dc5c4429792b635c9b99a588ab0ca58c5d80cd5d53926a28c1a96e204699650568712154d1768e8abac21f42a8c516a2551717e4ac5791b))))
(br 137
(k 4 10 0x5b8af2565c4438ab2ca4a4a796b)
(br 134
(br 103
(k 8 40 0x5a8592ba174ba8350ca5cc4497d136454b293511e0b148d3308aa9aa78535235c455c6451d1d4ad85fa762423b838aaa2845d85fa1e22c1d45aa865b91f25617e023423c0d2d51d11d0d4b697d22a4d54d26611e2e96b13e5888e8650aa4c420a7a2ea2fc490b51c42c4510f211a1d43b85115230c498a69421043296511d4d424d6d2d64c49999d0f229c3893a13a16e11a55c368971069188708b5c4498772d42d4bf0ba30c9997d2d634848ca16245349a99524e274c093d2e21548108d484cb17f0d2484508b146c47c6b8b513e11a8d98d1425c4b3ac20b146c7d024a3a1dccd04ecd712e56ca18a12ba16e6588f13e28c4996a4d428d1f28a1f499a7205a9465f4b885d0d216a3e88923a1dc2a86d4e43c89313a4cc22ccd45c1169e9892ae3349c8619172725887b2aa2d45f87d2e413532c95a4643caa9b111e4e495)
(br 74
(k 1 0 0x0)
(br 141
(k 2 2 0x938b1)
(br 143
(k 1 0 0x0)
(br 139
(k 8 23 0x1464cc5c865135312589832f25f435c2e95a2a254c5c9490b92c4bcae216a3a89aa9e9c95b2ca15a0b52a66b8cd262524bc93729e27e34cc48b909f4d4b111d2b5390b1594a70772842669c90f3142c48785895a2d4514c51451d418a23d672765244997326a5b46990e1392e54f03f91a5185c99528a2145a84998a2a2698548c64c49a8a305d4a715a2e43791a4581e44391a3b9ae1272ce568a598a4ec4796d13a1041fd310d753c314a35e4234588a28a296d16a6b95152cad8a12041d45a82c4d309315a29c218632141d47114b2d45cca335cad8c34754d0538c55343b94f0e2684c49712665f42ca6ba6a524ad9570d72621629392d26660cba9392b5612dc4192b)
(k 7 30 0x16e22c8d16d122224a885f2664d443cb513d24e11a1625450f26e2444fc9ba7a27a458878ea2d64f96e54c4b87705a8b2244aa94327e4d4a2939085134a893d2fc2d48709f4cc57c284b126a1dc278bf10e5384fb06658938879966682765b84ea86234cb14e4dc439532bc29c4f5272a213c3b85b95227ca58b599a9184e8b559d1d11d24e9594f09f2e432c5388d2721a45c8b126a53ca313531427d61))))))
(br 92
(k 5 15 0x12653c928c98a913e9a9830d7544b71062545a829454c8a8cb4d4619510fa3348ba5e27ccf0954f4588ad)
(br 139
(k 8 29 0x29d4d2de1cc4995327e524b695d2f214d3554b2ae2a6ad82c69aa6e97862c5694d35ccb8d515315312135d3712e24c6318b2ac05335cb6aa655cb597b12e23d7f32660cb982dd6356c3989b9060d74849ca9e2964dcc309318655c5d8a7a9a5b5354944f8cf09318627c5287329e20c678ad1aa5a85349b9aa58c3152f10a524be8932da4c460cb1a6a574adace2fa4a854c2bd2f26222445847847a5e4d44b9862146b98a29a9c897aba1aa12510a62a96278544d5174314b512a5b43d89f15a95804fc9b94e35d4d26a18c5a98a2143a87b0ca27c770e2224b725623c508ad0e630c6a8953345883b80e49d10a26ea58b517616e66aa623c1cd7326a19a2a6568a74e416eb292926a544538852e62d4318cd11e5289b91659c24cb130620d1d)
(br 86
(k 5 21 0x4fc95943494b38a526e54c4388f1762c45aa5e47c4198914e1f4a78ab)
(br 106
(k 8 26 0x9785792609d12f295211372a49497d30c3685792a32a24c7712108f4d4ab23e06914a6056b27e4f4499370a21dc9492b13d29a4a4a90fa5384096e242494948a72da45422c538cf1762bc5945a9312da25ec08abafa13f30ca7831af60d6539771874dc4b8978ee22d3d0c325e286679612aa275252a453c908c52ea5ac4f0f20af33c954d4053d992d233d3d16e9a89aa5e204a59525c43ca9a13a08d4d42a56d13d60493986242538938aa2da508951764f83296205b92929a5cc4a95f4fd3d2da25c93b2a0a9276d496d16d254588caa9a4c490a5609aa526189312a2844b84f30a5ec908532562ec368770e620c1bcb12862d4cd32c25c15e21d251dc5585289eb024a4ca94d24e1f49594e14a5b93b54c2c62c461a7e19c9b92712e14216a4a44ecc30c3a86b894d2a4589794f42c44f8c3142538588a13351d)
(k 8 31 0xbf049a6a3023486d129234c19431294c4b899617ea98b716234217e4286584f4b503585d30ccb1225b85a9261bc8f84e90612654c7706b99e43a7e1862885a8cb2aa3489b0c329c2245f956085194b105a9962848d2ce1f51d11e12523c5ac4b94d32c0fe4ea964ec508a727249c6794f2a647c558b123626c9589527c224a50b6a6a295490654841969a8ae9713265cc9d9550da5b4a586f2545388114335ca994d29227c3e92545427e16eb99272764bcae86f1362d4b391f2b68e8731262ac8d86d28654c3b8a5162524959211ae668c5))))))))))))
(br 144
(br 168
(k 1 0 0x0)
(br 112
(br 101
(br 130
(br 102
(k 6 19 0x1762bc479160871269c85291230c3896615e8d83994b27647c5d86d28655c4991b11e1c44288d20c20cb115620e868bf)
(br 78
(k 8 27 0x15e23c615171561fd272165242bd232a615eab8cf1072c48d819a9613e9a89aa3e2d652ca18cf19245c9ab5204933c9390b12624e4f9434cc172838ab99e2aa4f8af12a5354f11b106a08649354bc35241c5389a8e24f9172fa13e55491a8a09f18aaa9352461041c56b14a1348b88f0712e464a721a63245c8cf0e623c3f8c61922046290615e328514c9106868aa89f1564349197d14e5142bccf236598538cf23647c6490764c5f0838429172e5392aa48c0a52f09f47c4e4b30952c421ca70c13248b18d14b29a578ab96f29c49d5b116166a793309f47c49d0d4ec2768f8c315648c4ec7f13b23c14a9d93e514a793528212e45943326b184285c92630c858409822962145c94a22ec28978a6a768688594b1164342199214d64c6081b91623d6504097949c8391b30abe85795734622c6194133c434b126a077204a990d48cd7)
(br 70
(k 7 16 0x28629e9c8a994515346c2e533246236c085149f5b445d1f22c272ae833a8a5b4a691b17e2ac8fb261162bc4f8a717e47cbb15d0a763452c5d8a9a66b68732862ada90ab97624ca198b28a8685c87707b22d6302ac6712a9c8792c62ec4fa4e16545c8f90d17e5b53b)
(k 8 24 0x4bca72f242c9193329e24c4b8d70a533c5786b98a1451744f828c8f15e19e9c8b791f19e2bc5d13918423d5513e4a82bc4d09389a608a717e0a7254a28a33240f4b312e4088f97611628c4f98d2ca23cd753422c698d206790627c4b98224c5282e9ae3c8710c108b12a46c4f84797e5948f90712e05d324a353485021c951644ec852c4328838c117e2769c8b12c612a2366096f15e2c49f0cf2365d85b49a86516224c398b24ec579ae1ae2545d8f209f254710c922423c4989f1124089716312f3022548baba628a6a4e0d713941d1b6346d09508508112aa687949c528830a535c49ca9a3e12a67823c6d25c174a716655827c518af09f2543148b1a61e4b689a24c3882ac8588912eb78b12ca4285d97e0d75344f8bf26625c4987110683917166194b908509f19235d0724e116a68a696331449c524d74ec24e9da8a12a4eca299311652ca994910658cc19332be56d4309f33d0d))))
(br 102
(br 89
(k 6 25 0x2b44cc8f8a7296a985d26a58c5d823ea29172964cc9a9712760e69c8448ae49c45c8f0b65784951729c49d2313911e5352f2940de97a3602d8764a98615a8683193a14e4983395614a29cb1)
(k 8 30 0x42c91891a2e5788918a11708fa1645cb894b2aa56c3daa6578e62469f8931172fc24d3307749c45ca30c64b412f24e348932549d083a7e4bc9393b43445d0f045c872bc8f022e9a8b2315390c628c8385d0de4349188330c15e5288d21e1a4a693511228a9688f2ec21e8b8852c612ca695526a20c5d97d2c42a63988514a2349f88f10619c878da11f2bc2ae4a88d12628cbf21e2c51b11b08748c3787b0d22249d85fc8fa8a5549788d0ba5c4a688505da5e8d96329445c2952312f54c8da720ae51822e2247312e4fc3393b11a58c89aa627a9194e0bf18aa29262a65885893a028ca516433a72478174ad18a27497a1a20c8b05193911a5f825d230da2bc52a4e2728f88f8a718c1dc8305bd27504568a52ba55429d252161c455d2f25a2ae9aa1e2c4ab))
(br 134
(br 133
(k 6 23 0x9fb0254cca89f88d35a624ca92341c4bd5d2e25b4c296513364c5256b29a29a9d92d1534c425d4308d51415a4689d13e11a2c9a31621b4cf17d12f4fc9509513b2b4bf)
(br 145
(k 7 21 0x15310213a2f96f0a741c274af0ad1bc164cf17210a5885f4ad18c1dc8d0c51b455d3b06d2fc4ec938c52e26546195320e15e49d552542b4255072cc17c46a5e0af2b441c8527625c6791618a24e4ec9510e2cc3145695e116368c695d2746b99218a10aaa89319e35ca285fb2617cbb)
(k 8 26 0x34c9f06d11665c3f9871861a63149f0ab23c22c671715e450d2725a879452a629a59853456a4e578a494d4fc254a69431022cc9998528a27ccf1650c55344f93f312684ba8b1049a9a429ae13143c5153f0a727c3688525a5f8a68bc8bf7146846f2a6192458535556d45e5ad0ba524c499d15b634192a69895745bda506494d30662c61a1e4a8878c3302b2893ad62fe5bc999832e635c388793025c4ab8b113a6c4bc8ad165214a1a7615319e4fca4885276c0979087957604aeb1e6b4b294d5d4534a495308b5546b9832f22e59519b02e992b797910a2ec5884293e35caeada2b65b52d0a69922ea56cb28b32a6b58bb1ae98a5e2ae49c55ca709f614bc93d25a35d7d)))
(br 98
(br 162
(k 8 22 0x12536633a9a93945c6256b2ca13f54ca19891ae554bc89caca58cb588d68461856a4e2aca6856d4d24e45c45c8fb1a524b99791ae494a18a6aae30a9e86ba5a9d86ba3627627e8ba1611708d54db32d683815e8b95a20c6493d2c61fc2e4a317646c9393f1ae918558a524e5aca5891a821bc2b4378bb18621c13ca31720fc40a2e0ad22c4094d10a1cc2791b14649c5910725414a439660d748c9d8fe246254839390d724e4083fa962cc4b86b8de1cc518bb29c32425d1747c25c8f8c34d593)
(k 8 21 0x13b47cc980f627c9d5bc282a5aa64d4618a7a461bd3d09aaae64c5688d0fe28ca089516629cab18712e5c8a6a1e15347c54d3b34e5048d88da1e48c4696f20e9f90b0c6b029784fc54c499231664fc4f8c29464e86f26a9e885024a7a568bb3323165c90f45c2048782cd3b2e443cab18622ea99352662a68f82ac9f96b17287a162d616f52c398bb21ed093527e978538d744c8da5a27629a4fc6b95641c9c9572ca30cd194b22e938ad85c8d712e156ab86b90a52c9aa9a25e96855cd754c54ca709f0f44bd3f0af2a628c52855a7e2e8a9a7a1ae5685c92d2cc534a9a0e21e8d8604b945d25))
(br 145
(k 1 0 0x0)
(br 70
(k 5 14 0xb923e33cb1839ad65349994321e0ee8595505b4bc8d8ab)
(br 86
(br 150
(k 7 19 0xb3514be87311f54caa9250de15e5288b89d6242cd0b0b311f22c4393521e2e4a18ca16658853c9d1722249da5e1451944bc166a2a2e575352aa1bc084b91c425c22c16cc9a2e4fc5faa614a5c8da14515d11487a6a5f49285894a4f86b95613529ea58bb1265bd1b)
(k 8 22 0x4f8d719e558258d345c2ac4ccc954c2a62ac9524c28d83024c3da8a4bc678b592e2ac9535a32802110650d7d08a2bc655148b03991212a33d4512627cb31070398964489209355c998972ca27ca692721e2aa9798f20e156a988b057a8a328ae12a45c8789f4d40ca42c648891564a99b26a4bc6790f162039b526499b1624d44989754c6b8ba1262ac879070de27c6d0d720e49c85806f1953927a56c9f8cf5146b9a945c429351272ac2ac8b86d11250cc08d724e9786996243c4f94a1a145c9c8c0aca2da4bc5ad3f22650c2e819afa54d41033534558a186f126294cf13f4d435d330bf0bf15b5951715e4bc5b4d74ec27c578cf2a650c168c1062124218b11ae21c41c8942cb906499e54cb191315643c9a9870ab35d1b))
(k 8 22 0x19e4fc938a98b92721574b4648ca43d1710f4bc35c35245a7625a8b8c92ba4e487a962764fc8789d9274bd4d0a686f1349792a2ae20e2e4a690b25e33c3d2cc134979172ca0e832847a5a5881ea820b22ac8513d4d44d452d650d4ada44cb593d1ae58c028ab5bc5b50b0b91562de9e9274ec97897a5a33635c9688513e1345c95d54c5bc4aa9a08212a2ed531561084f8971a61bc25c9526a1028987b0cf2cc2687708624c4287a10e2ac44cc126634c3992f0931568792720e2c45d8b2368878c91562245999b19e24e3246528a08b194d710f2e45d0b690f26650c8987333c35d6f0cf41ca292d0cf4f51b))))))))
(br 107
(br 94
(br 131
(k 7 20 0xb78b52ca2b4aa94d18657c1e87110a2e48592f2660b7a5ec79451176849e8bba8209ed98b78de22ebe840a1e21625e5ca662a634c8799292897a4e0654f52310b25e57c618ad08f2aaa494d18a4c442d451554fc4f93d43430d1b)
(br 96
(k 8 29 0xad21657c4289b27e53ca689351424e3d89717657428a4b4af9132625046510a134958bb1622b50b23c1762bd0b1ccaa857881266574af8bb09e1cc93a7a1262146f13d092af25fc9688995a2c45a91e0ca52c408be90a634a495d2ca24d453128b84588b8e64f8aa98629a9191b11b1652da2daa695d29e4c499aa627c6185d0de48d2f04d8a70ca5943a83d0e613629c5887924c5684da8a9284793e5542e91b2463884297d1175148916522e5348d93d2862d44995510a4e855c29c579af262c794d25ab299527a27c655232162465e5451556841957d12f46d0d)
(br 145
(k 4 10 0x28a9a8ab2aa46c8694d2162d42b4c5)
(br 86
(k 7 20 0xb91535e4b784cd35554b28c52ba0d29e89aa5a12e4ecb1092992a284d46d1c417645d3f22455c52c4291e858858e61565bc2e8c52ca1bc5284d499a7e505252861ccaea5e12f5e4be94522e44c859332de5549ea6206721452892972114554551274f4a289298a4d54d14d2fa24c62a1a26a5949786f0852951b)
(br 152
(k 4 9 0x8d9992fa50ca69454d49e90d)
(br 208
(k 7 25 0x24aa2a7e6c4de89f91b1b4ce9830a7534d28c9075594a19712aa0812d4a29171921b50b31a2748f2660329434d41cd330f2524a69272369289d8e227c61887a160ca714b28c92aaa28858fa27e8b8a6b3a6348509d90a6285a9172164cca794513a3149a8a54b44490d)
(k 8 26 0x13d27e15e2e41eca7097b3a55885b664089f0b7a9a378ce9261a652827e428c32ba57d4d12c0c7972a692e6cc998bb1a643d8309a25e42cc50b971422c4290b1561345787332454c49d631621d45d8428fa24c26d3f0a5324de8d315ea0812e2953b2be43c39aee21c8595514108f25c850e24bc650af049ade9fa2e1a55bcb2a36928890529721943c88938a50c4984b0e253c5d85297d5348da5a03256f2f225c4fc811945dcb91a630cc18794944fd4318a6f4ce94d2ca05791eaba16225450a6aca1749e945149314bea1a04792e2c45c94112f5945945d979082529a509a575250a9a4a634711793144fc8913a6f49e91b29a51535)))))))
(br 134
(k 8 26 0x2148112f63c3b90b0a330c4793a1643187506094e4f841461b1e28c5396213e274930c11942746d07b126578829561625d84093b2fc2364fc3690a24c3187526625e838969af27c919720838850eec793a24c918c10ca2ec7d09306f1b41dd230ca1741d48b27a4ec48d452b41562b5552ba4c4c89070ee4f41554916f1748d8274af1b41464e8ab18648c858832aa18c4f84ea36a28554ad1f4b68568ea64853d2f0a349c6852b0c124c6193312f48cbc83da8a4b454d3d17728a2e48394d42c2664f8934ec1025790b14641812f55cc6902594c113e19cba8c929c5698a0ea1232b49d89f1566142e90a5544092d27a15a519492363257d)
(br 69
(br 130
(k 8 26 0x7d05aa363682c982192448b90c93144b892926102838c7a2e08319e5a85347d2044485198a0ca314c109d0a33244b8bb21433c930d496312e5a8bf17633c958b92361d43284d5b425e46d4d24a3683594f2be2bc4b87f23629ca98bb19e1824985193a20ca508129a838648c131a4951712f0593255d16d2764acc695d2e627ca183685d4bca595f13a1023996306345c33d070c124c2745a8679062e47163d6f0ab98222ea79072362de978d31bc9a8b789f90745c2ed1b1564d44fcaba76be85a8ae93b294be8bf07d55c0ce529761024d8930855141945d0a52bc2e4ab0ab112648a185c8e69785c90731429425d531265143984f192172be8851564ea1628a2de5dca59455744bd3515d214c686995d5f4314bf1532ec33cab13546d79)
(br 98
(k 7 21 0xc883d8932749a9991761846488705d22e4bc4993528c2b4ab13d4e41e49a8518fa1743789316a1d464a4a0b9304a98ab194304978ab1cc44c9e90212f2caa685f11245c6093317242845d2d13a0fa40896a5e5542e8ab2722725698529e3250b12f19d24cd09810ca53d0708589d204494ad25a28c649410c925a5297914d4d4ae93d51429454c56a7e28cc28c110241d1b)
(br 78
(k 6 25 0x67a5a46c5189f0fa12d534b91131ec5696a15a398490a22249c8a68d216a9e82490e1bc4988115632483885)
(br 68
(k 4 8 0x4bc9a8a512f2ec4fd132360ea60917)
(br 90
(k 8 28 0xc117e18c2b9b31f46991719e2ec5789f14e2ac9a84f93512e3689b14d036972528ab09a42a4a29a5181ec67a4a1e44284d13628c2042693e0b90b2368a30fa1eca5040a9a44c519560a54955523c2965e53546c31646d2516f45d3d027225d532ee13c8f15e928690f21f4428a318226a8d8ba0ca4d48d8b951402991e45c899331a62fc4d8a313e14a5c9310ac4bd4d10e1748da962ac0fa0413044d93d26a4794a2ac4389f25c3487109e1cd2d04d87b2663885c92e5685182e85f14a50ca287310b1949c93119e28c8f13546c6081ec7d22e2ac3690b2b4c9)
(br 158
(k 5 17 0x16f45ca294a60a4a2ac8d93508d94a648690f219ea094f01298283824d2526a5f855)
(k 8 28 0x1822ba534359721260ca198870e21265789f0621fc3044b22e2164bcc997625e304358de0c119c38a9a13f4cca1843af21443d94d2264ec8b88f4d42e48594534c24c9f860b721bc4286133e11e4b97e2662e45286541c3049b2b43045d8f20830835b48997240810c998830c61e4a517214e4389309e1fc2b49f22e1065189b05c94a698bf056a9a4fcc289b2ec42c731f41041d45782b1132940ca6090a2ac28d3f10e5698507d5349986910217cc90bca6a294294428733044087d134534b7a3608f0bb3046d33c0b942cad0208fa1ac5d9450da53c4984509e1cc4f9820bb4946117e0ca6782b525020856a16528bf13e24c3e98212e398ea1a44fca69431823882b56f28c54cb28d30a52e43987114653d2f09313b3721645789b19e28ca59432953313327e9a87913546d2d023d25272528a31a625c499070d21e4388731023048d9350c11f45d)))))))
(br 79
(br 130
(k 7 21 0x6493a2a641d8f14e4942ac6d1a646c304b506090a10a4485a8fa192378b117223628cc5216172839c516523657cbb94f63d4d03896a45c8394128a2e458ada24e324a193b1435bc305175f41cc4b99e10225c4e91b4fc146a590724e146628c123618c308478da1464b8479a62145389b29413ab78c110a41c4790b0da54c1b4af14e34ca29260c518229c9d06d2d4164a509d46cc2af20a327535)
(k 8 29 0x2d82b43e94654c538831365286f0a549c578928e60e6bc8d31252fc495350a533c14a5bcad26249ca093920e998c307d324304850b7a5e2dea0a3615e0da5c90222e26a1bc8d8972aa514ad11232461a7a24a25cab1350b924c9d04794d08f2ad3514a12e0ad4cd352e48b895a8a08f494dc8b10e226c5587312eb789f90a09697234c5387716226c4293d294c10c91722ad270a541c3048385c9462144e90225e8d96a25a1921ccaf1562144bcd311e53d0b0b92de49428cc115e27e8d90b09aa369785293f4cc2e45192e156568608e629a28c5e49d27a2b52714117246c4e89fa8a838978b929cc5))
(br 150
(k 3 6 0x294498a30bb4fc9a94f)
(br 98
(k 7 28 0xaf25ca71252d43793508a15cb284b9862fc5d89193621c168891251b48d88da5e2764bc9190b10e24c9d06d2942ec4eca725e1748283d96a3e860c428f64f4878bb1264ccae90b2ac54c6192328a838a29350c30f62ba499655343e91b09a5c90210a518ad)
(k 8 31 0x518b112613a4483e94a19e32852a7a02a685b425a95d2fa33c698ba26caa8b794a10a1744998216a8b8750ca5941d72d48292f10e1bc4d92e2ec2e46094634c44d3f0aa24c7d10748c14660af21462d53309b156c684eca513f23d3d0d319e2bc4387927e24c2de6092f28c528851564e84fcc125e54c9d85f15534ca488f0ca1d4558b90fa2fc5d9120fa2bc1e90713a28c609230af224c920429a5b4528874bc9197919e30c9993d46c24611e6789d2045d8c92ea214be840a0a2c45c94d4d404bc8f0f61e5252365a84d0ea4087d20e48c3797d112324498c104190b246414b51a65f4678c11763243a86f126224af07526c26a92a7a05591e42c8387b1763044d8af1a624d251174142c94a2c46d05898d15e5dc6986f10a11e51935494ad)))))))
(br 105
(br 134
(br 135
(k 5 16 0x1315d49dab649c4994f27e15b4bd4d04b5542f59513b3046051b2f210e5d985)
(br 130
(k 6 21 0x598a72862ca4cd770da13a3a8b118625e95857b0251452d3f09325c30c598fa58c4bc4b93e4ec14e978c309f99220d0749c254958752e41824f96b24e5f8bb)
(k 8 28 0x5689d881067847a0e979924a89f883176b58aaaf24f42ae3783d8978de1dc45896064a5e4a90221c2549f13146c4bcaaa9a12a13e33a4e12a618968a229acd8274568970f618c518b916222c95a5e2fc418bb23627c7d5942ce4f88117217445b2a20e27650c4b86d1161dc9688327e5686793b2745185d15e3124088706f27c56ca19863268d858b2a3a80ea4a99227c5f8b92c62ec5752b1620648ce979550fa4b43b8972ee2fc5895a25ea1843a361332562ecc0a5eab8254c929a4f4618b91622bc5d1554fc4ad9554c4fd7d14324e4982b438856a5a4c4a68874bca18392a62ec41cc310612c2bcc91460c95951b0c927c2b4c10ba684be8932f42aaa588b29215ab388129a58c325570a34b4be8932a617d2b42bcc913e2ed3314f4ac2bd3b0ad14d3022ed2f4fc20e5e8c919eca82b50709533c4f85694d2ae4b8bb3050b1276142869d85dd65534a789fa0e46d45)))
(br 130
(k 8 28 0x254b30528b906d2044b91b2c659a0e26c4983b93e4ec1664794e2769382d6aeaa66644997d45c1664a8b92bc6185797e2ec20e3e9620ae94a2e88f0aa2fc4d89f11f46c588bb0f21d4b297505faa62046d2aa194c105d09f1b47104a97242c8b83a97e518cd845c8392a47c42d631744f89b17e0bada85c8ea46c648bb2aa195450af19e4fc9a91f08fa5629d4d0b358c2e41653941c14e8393311647c6193b24e1d48b8a994a24c579922ec1f49f0478fa4d82e54d20e5f8838c128624c24cbf13e2ec6d0bf20e2ec4f93946cb5047c9f1f42049331e25eb594524e0fa8b8c119e1349ab3a145216a68b90ada724ac5d1455b4bc9652aa20e64b1a23630464847cc129c304b311f2c64b860a4e24e5184091f0de12aa094b2865dc0f6a994a2c6b588fa9a2d69f8bb9921532e44b9262729392f41c21c9393e1070cf2e451a7227c305271535f45fd3b27e47c9a9432e232454d2f45c9d)
(br 94
(k 8 23 0x26212525627c8791e2ba64cad93111e56a5e236a787727a51452c9e89f47c56d3f0c32f247cb395516a2c49e95b14a5144f8b32ec55d3b13b07b2bc408bb2aa23e4f89310e30c4e92e25e52c5d97d0ee47ca293d1c42ba5f9460ad21e21ca789d102a692f42c4bca595d12e6089a88313f4944389f27a0e66490f0972ec408569461664ea2e2b6554bb85ca865c49996529a2748f90f25e9381728ba4a11ea097119230c1e8b6a5e43c9388113a46d07)
(br 78
(k 6 19 0xb30c147c8b8a30ad4bd2d09f23c52d1b0ad4e44d84d92a21c2d49a94e09f182a99173265f440a1e11e528538a516625cb912d4f483927)
(br 90
(k 8 29 0x14a2e8790f6ab99e10e5787d17e2c44183d88d90e4a83d93615a21c9f13113e294ad94d24c1ecc308fa36a2897a1613e388ab98207d21c498c129c4fc9a853a726053b009f43c730ae2da47a6a1ec45883102524388c154c46d4518621c538ee12f2fc4f9460e64d48fa2e2362ec9ca7a49c8385151735a20e29aa298f18629c294a1a5e49cc58595393428b88b93f25e2bcc90cf22e4fa9617e12a418af095216498528c921c4bca312f24ea6b4613e4ec529362a655cc58c32762f2878a322e5349ea6a20e5884e56d46d25)
(br 64
(k 1 0 0x0)
(br 158
(k 5 24 0x13b11715e27c518c132aa289b0ad2ec3c8b113b2fc3687d2c6504c794d26a4fc5151b4948f8c3)
(k 8 32 0x304731668b90f15e14a6796b28622e2729d90705784e4950a52e4bf94116744c9694317629ccf19228c33c9314b63d1711609533c968bb29a1268ba7e16354d0f13b2c644c578572fc29c5151749c42d332b40ea14a5799e2ec648bf14630c4389b2662684b90f10f23c9f89b1864cc5f8fa14a534578c331a4ec22c3998f12a674a694954c4ecc92ba166da9274bc33c25c14a5c8675fc1cc6f35219ecd89b0ca2bc42d0f31a574ad1662a660893a5614a58c878bf22c2cc8709d95a4982cca51f433cbb1b52508f08b99e56cc590f2c66049897726653c9f91f11f2ca24c5295b2ee504a694329e4fd4524e568790ad22423c7d1464f845ccf28228ab293926653c9390723e534588ee21e04aaf292867ab615c3b86793e2cc8994f26613e8f95a28c0da92a2e515351412a612a0ad99e4aa0e59c9693122653cbb95a30d1b))))))))
(br 103
(br 86
(br 134
(k 7 20 0x4cc2bcbb93129e9792b2ae1bc302aaa461fc4cd3d0af5342ceaa90b2ee53498a7e0ea3269f9675144fc4fcc0a16694b292d12ebe8998aa8930de57848d552d66942e8455743f92d0da4c49e99a12e4bc5353f19a9d8c98cd14d4bd1b12f0a7aae1b52329a5d810624c955350f)
(br 102
(k 8 24 0x12e16a2163989a9412461d4184930d20ee5f90746c41824d1b2bc43cb897d2622d4650b514a1d4c3aaa06f1845a8a19064d49d91f07545c5f8a70ae1ec558c95140f6a28831fc1a4398ab0de2949709aa3648c9e93328a53c8f9072164ac5387f25e25c1cc7b27e4484b91b0831a48f0ab0d21d44981509343c3f89195e0f41a84d20e05a4d841d45194448449921144193a4a92d08f2ec49419c282a2833a6a8d87b0fe2fa3292a44c0c92551b4fc9688d8730b8a364a92b10720c2d87f13644ca51352465a8a291b2ec14146d3f25a1fcb393b26a4984e54545c1d43280ecaf2ae52d550ba2c49792d22629a9f93510746c2bc8327456c3b93b13945c5e45da4a236af9072962742d88d8e624a5dc4a87320e46d6f25a47c4198323c4fc55c7f0672548f92d2acb3)
(k 8 24 0x5927c750a693e388bb2ae2a6599651534bc43c4c50b16650cb79451434ec9582749f1dc294a711e55c5d897a2e968b683da9a4a8a28498b34b46505989f0b943c4e92d4d4528c117655864c5d85990e9a97d20e8d84fd392368983253522e9e94109314143cc182198325a1754b08323c2a65dc339832ae4aa36306c08a0a56282296a2a862822ee8d92d2865154d0bca362e4c094d27a56c47a6a03396f43ca592a89833a6612e2825bc4b8b90af45ca192a53424c9f11b13ec0849a8a0ee99a7e0ba24c2184f85790612a9f92d3368b8c91364ac99a760bf4d4a692d27613354cc914a2a68ba5e135192979132765044d88f12622425c3389b1261dd3f2363045292d0fe558579532ec5bc272a2a2e1769f94d09db16574aa9653066bca695f10e5dc8590723c23d1325615323c57a5e0a54bd331674d46049696516a66c9ca3607f4fc9d9332acb34944fd23)))
(br 131
(k 8 31 0x15d16a29a17d4e49d11a1622e98d2fe5c42346722c494c927a13307548c9294d14a19c8b334554278918e617464a1a30c0e21e444a1a25426c8b0ba534c68a6a621b427448d0d2ccbf8649021265294128a0f64f820a41aaa3243a9820c9434ae95729645c4aa7a0e221a6685d14a505710a72d43249993d1266343a8950da928414712825949788b12616c2748d2b647c6854b0cd4cc9e89f0b22c46482c96a2a69285a98216652a725782d43c8cd10d235332fc0cd0714e4b32bc868c90af27c7f052b4254c8f0af9812ee8290d13e246a696b0cd4f45155b13920a5dd712da266928495391924f433a828d85ec5145791b3025f4aea724945c49ca668289c9331b44cd0d2e42a629a61a5e33454c8b31e5f4378831262950f)
(br 96
(k 8 26 0x10d27e12a4187728245c928538b653ca284995e27e919131231fd6f2364cc528ab84f94128a45c8785d29c8da960c31532d4988a510660c9294322652d0f2665142549293e1d4a092325c27c6952d0a61b49194531a46cab91f1cc27e2791b1562bc3a88d22e52c5a99211b3253d086a5e2ee67cca98b12648c41ade282ae91b28a1b152d1f29e0a52e4928a71362664e92e14e8ba0a08b33a8286714e47c38e6d492985414369492ea8b93f1055f44bd4d21e14ab693d2369c891816d1948b13e5c95b1065f42fa0a5748785fa9e1d4968828da4f41949e945494989130a545cbb)
(br 83
(k 6 19 0x19216f2862ac8b1724b486a5e2564ed3f04d27c2cc6489f16c54d1f0b322e5d49687913e16c5590d60c16a1cc8b19c4988309530c43913)
(k 8 31 0x4584a8324b3335570e652c5c824a44c8b96614a4499a30ca18711021e414a1849a966604a196a25e28619a9f8a68598b264aae45cba8792544189f08d9665d89791a226ae89d09f2aa398458c19532ba4b44488d1625c51715727422d4d08e50ca291b52c2ec9285c51752cc3841aee0ce9590d08d46cb923c1dd0f0a592f2fe71ccf97b2d656caf94f11754c959bd0ee5d44994318644c8f88595b27a4c4499c329e50c8996f4fc8d91e4cc878af4e409f2fc4f4534c9162598890ea4b44d4cd11a24c5789693a0e62e4a508f19276d4f0c950411e174b355c0bf2d53543c3350d2462ed1b21c0e2668458478a513a25e8696630c5f87917611e4693315e20d5712f2e423855d1b1024cc4590e2724a82c90d43c9b0494b51569c92d08d2ec4d4cd13a2942749b0bb43445d131064b967)))))
(br 95
(br 131
(br 135
(k 5 21 0x16554cd59272ce65cc69571722f2205252724c49f98b2862a643466ade186be8a9ac656c8f91b)
(br 100
(k 7 29 0x4cc9f94b2be5dcb196b2861b427e4a96614656a1a33453897a4a2144e49f93128655cb18a72662155316b18c4fc9992721c42c54caf24e534930b310d14e25460aa63342795f0c63982f93e21a6188685395e266a495b24e2152313915a494b2856a661cc938c329a3357d16315e3353d14314d48c2553d0ad4c51b1252164bc4fa8213d2bd17)
(k 8 28 0x12a3344787d05ca0a2542e462b2e2bc588d096a6b465c515051645986d0af2a66696d1230f654c589651265051b1452fac085ca7e19a414378c115357c859c52ca5043357d1625b5550538618b22c5234f4236669172ae504498b117219a8296d182c783e83ab1e2d4b6866a9a4f48f4e42da9c97d49423ca092f2f42545ea1a18616608b4352f1712e49c845a8a30cbe90224c478409462c61cc6f0b95042cca0a4e2fe8d826cb51a5304c695d0ce2a64b8c31461bc6055f09350c588c51335dc8f88f98112c57d270ae9532052f41428a28d0518a5ad171332369e93e18a18a918571662544c40843190b2f2694a29772625fc5193324e2f642a4659462a1a18a268b52da1c429642d4149454c1bd1b2f649c8693e0858864993312563c4957d13348c22ca1af62d4b906f246314434b31469783d8a725e4ccb692511e12a8690b3343341bca58499669289296a63c6292345cad)))
(br 96
(br 130
(k 8 31 0x10a9d8a693e11c8595312748c49d2f12f5b4a784bd271162cc7509f0bb4bc918ab89611e2c94f06d1d477042a7e286938af0854cc518399260745c87129c2ec2c45933a2cc6849f0ea1624bc5983d13e63c8595329eaea720bca565b492957684a98bb0955f4634aea72166858578bb12a42c59ad612a134a70810e42344b0a31d4670979652c650c9c8852543685188107a2247b1162ec5789b12324cbe89fb1a25e4789f15d4ccad8ad86d54c8d82695642c3a9922825141cd4d1668f85d90d13e24c8f87525c24e2ecab16347c4b89507a09714e1762fa9a8682ac6d4e453d1b08d1d4c505c91a0da5d8c545c5145c93f1664ccce9530815b425d0b23e45c49c9309f46cb5)
(br 134
(k 8 19 0x5d8a694b25493885058a464ec5c8a31665685acad2ac53cb1b1e0ad48c9da662462ec58c9194e2b4c512f09625c939630ad2cc8d89392f5349f13f2765245d9632da5957d13f0bca4e9d8429765b4930ab25e5b41ed4f2ee24cb3827c814ecbeaa611a27e116398b2859a761fd270ee15ca989f2966348d92a16749c5d94b236634a7a8a648b283189354c5599731a4c4aa849a865e50f12723661c5895713e59461d632aa54d3d04fc9513e25ca589318ab384b95a57d0b)
(k 8 30 0xe6116258ea0da24c4b92704b50f23e4fd5324e3e939125574268ad13927e8b96a1622289391715449c4991722610cc689b13b0ea9690b23e114ca97213e0fa40aaa04b1465a83a9264684fd252725e4b29952ba53427e5a91a49ca791f51413e92859926554978de12616249d6b12e2bc2ba821262cc9395627645c9c91f11a5553d19d2149184689dade4e4ce9550ea0f42ccad0fa27e4ed3d14547c14e91aa65743369ea2e12545d2d0ab43c28a40887a5a4aca092342c4ec2a6929772ad2f3142ac5d93d29a2769390b04789f2a658d2527a1542ca2e25a879551b721491afa0e61022d64f91705895a5944096f29a5049f90f24c1d4c508f42c5acb90ad1bd25073234515232541f445c498978a242c998ea1544f88512a6488783ba5e48d1b)))
(br 86
(br 145
(k 7 31 0x14d2aa5e4ad9414bc9e9392260baaae2cc66a5e2c4cf84d2d65dc988bd31a4acbe94127a44c5593b2864e49516a3142f5351752be5f457d8114d49cb59332f229a54c5e9774bc3a9410ab4d49d8c515544c2ad392ae2d53f0b793d534ba98d2ee4ccab95b2f24d43a8b558c50c938bb9162d4628bb2c655cad8458cd18a578732724d54515729a4f4a08c546c4f517)
(br 100
(k 7 20 0x9f91e1532865bd3f2ac2628d8a72ba5bcb2abe12427ea98af2ca29c5714153c4d5390e608da4aa093d15f49c95a9a27ea281b4952be2bca28bd47c127494ab12629c27c4591e2bcba82a8733153b0a727e8682ac53a6a4cc9391f08d8af2ee4fc62a6a338a689a15eb797513f2a62669da4a08d94b594951662ca5acaaafe2bc62859a6686a5e0ee25e92a1606654cb89751534f4c58572164bc8f9350da31517)
(br 55
(k 7 19 0x39855a7610d4fc5715f46c59c9f0bb29c2e48da6619346c46d3311e494b78b907363cd990d0af29c2cd4d4bc5042ce9799a314868bd11a29c3190e29a21c928b5a5e85858cab18a224578b111a21c58c9f25e4cc98a4e2164ed1315f0a724e9d89f2164cc9312509c96649c579355144fc6d26244cc58cd18a4bd17)
(br 73
(k 7 22 0x17a5c85acaf2ea52c9fa2e2be5a8c593e1dc6293308b9722b88ba9e26a56c6d04342c1b433492a1e28c43d2d0fe2ae5d9332ac4d48b94127e4f48593310a22e9285a8ae4b8b30af17722e514c584a95e0ea5a89f2be9f8929662a6a692d25622e9d887ade15b45cb91251768591e15e2e4a093b49c50c43c9fa7686850d3521e53d1b)
(k 8 30 0x23c14c18c1ec8f22c4fc9f2be3143b88b82aad81b12a10c21c7f02715c0a19164e4b92a6ad94e0c65590f17759427e50cb944ca68a1a7a0cd18aa995f3262bc8b92f47c112558670ae4e5330978c51722d4a288f0512248b12e15c348752ec2f425c8f8a9a1e52c628af4d443c1509727c2bc879410ee5dca68e621e89855a4e0e65dad627e4bc55946025a7e558316aba6a59cbb93324a28c4ba5e07b12c2b8b145c9396f0a327cb30054ab1570599572545d8b14bc9995b0ee3984f08709c3d858d5723c2acbd1631166049f1671531cd0f16728c2acada8644d3513f25ea0a3612e13e8ba1627e29d0d)))))
(br 81
(k 8 26 0x55a4a4f448c2722ca369a892a761664783397211a30d0509da4a4b86194e13d57d0d0bba76a685e87d1674343f8b325a156669871721bd0b0ab84f9554fd0d1665944791b30e4c4255772b64e4388918a796d4348595b53415e3ba4a4b42ce8692d20455cb292d13e46cb39254d40f6409232d44e49a85a93652c428bb1125c84089f08123c4352325c5d4958c326a4e45d88107f1765ac9aaca5e4ad97729d2f0b30c941486885149272918a697213e3e8829252d427c134ab5044ec4088f2862ac4b886a465e8b193b0ee2cc82941123434cd09297a15662905272434c305eade2cc29664a1a2d4415390852e40f664b0e27e4f8794bd27011ea199a069324bd51427c7d09f4b42f52f2ea31517)
(br 141
(k 8 27 0x2cc9a8bd0e667cdb97f0ea2e4b694518658c878af05e8f61234e48721e4d8829622ec958978ee08b21c6048290d07b4e4850fe10e408b11121623b843c8123447d4515358c204790828ce958918711125d9561162cc3c87d11a2e4388592562c4ad8770ea2ecb183aa463789f92324c4d443c4e430c9995b162b6a6a58c8290e09511e439921263b92b61ca08ad89a99a4b4186a69750e64942ac8f21e2bc469921bc868b50ee1d4af8b7a0a12a4c52f02f8cd214628b316a5d822655a7e56c989050c353c9309a99a2ec7110d1534152b12f2662ed2355c4cc47d5b0d612f4fca6ace1bc59d6b30a26a56d6308fa7e2b8978731dc4489aa620ce598c3061a3e4348f1265049f)
(br 145
(k 1 0 0x0)
(br 146
(k 8 28 0x9f09f0da49cb796a3320f6bb93d2724eca694125c2f54502be3d93d52c3696a19c950a2126218a089f1174e45dd2b176598968a6a8a4fc2a93d71427c12a3a95ec798d07d13f2d49b0bd15d2ec5e50f31a5349ea6a12a55845c93a1e2aa9fafa0bd2164bc3e89617a499621163785992726a2c50504d4b51ec559050a212a5887f1761f44d19219212c4591715343c3790526a2ac368bb3340431ec4996316626c3390b18624e5c95e1fc43c9707927c559050aa2ec8903698a15642cc08c32765b4be89327c6487106d3342f92703997a334339122a65d83353f5144fcb122e0c9255050c91f413f24d0f10222c6484d12a2c48f05e9024b8ce87f21e4d4b901c4970e629c6189354c4a84a8f62e42f87d0713341d5452d485)
(k 7 17 0x32eadaa626a8f8c91052ac2b6a999a5dc938ab8bd13552c9f84ba0a49cb30b950c2d50b0a9a6abc8c784a992868598a697a2f6648cd5bc20a5c826a6a144448b310f13e589311573344156f24e2ac2c50d0890b3254c912c2ec6f))))))))
(br 93
(br 135
(k 7 19 0x5c85389b4fc12f29cd397a24c204b911627c3b89aa2e49c8f1172362ac4691f2942f48b95e04494e47c8f21a6688d93f31423d0b085a4a28646d2f12562c8994f19a27e53cc591317227ed3a6a25e98889b2e0b94951724e434ad08317230c5694f34e052a164d94f13e2b99712f29c62897a4e4c424d1312d45cc1)
(br 139
(k 8 30 0x24c40aa63245bc2ca969411264f45885bd632bccda4a4c4bd08128c2c44993e2343343989f2622353904f49ca9668c8f9665c4988cd2d491829d251664e4a516324a62824d2550c10e57c85861494668b32ca28625c608852949193d1861824684b8b318238860b361e4648634b311a55ccd8478de47cbf88522423c810ad2d43269294930a23491a7228c25a9f8a994a2ccc691f26248c9e8668c94e40ae5e98228646896aca17a6194e18223c4293e0b230411a27c539824b48131545056a729a85394516d54d050b316d4b4588bd0de18c5288518230c989431463149a851a4a978304ae98d11617d5252d4944694316a4e45886d26a0da428928e247c4149a88d2fa3048f09716224c379230fe23caf95a20a25c5388f0ca1c4494ad2bcb9)
(k 8 24 0x15a18a5145a8cd48c409392ca0c1234918569162944b4cd16a9789393e1232249f8a7414588aa93129a3343a8b913e414a187126c4344350521452c978b113620c4382f4418b310e938ad28a69cbe9052265385a8e246d25082a5e2e4a30cd18a4349314b16226c4faa61062cc6693f0ab21a3045695e4ac8d8b10b327c4d9131264784bc434c117d4943a87d26224d2708f54c588b517246ca789b30c29419cc142c2f43145e96525a568c313e2ad3505388d12f2b50d2722d42fa91a8a15e66860a5a0c3305050b59a1146415274948595326a0832f45a91323c1bc9b0c30854bc5189326a42c5697227c970bd045a824bcab02bc968e69790e20425aa98b92ce304b30a998214e97a0a1064b8978c61826184bca68a2a364fcb18b317a5f4b592d59c3893511e4f8a2840aae1dc428b52aa4142b52f19a4c49ca1610e2e48d85e8ad2cc4bcc51062159710549d1f)))
(br 131
(k 8 23 0x27e58c2744fd0d5545885397a1274148308d2c62c686a8a13e628aa96a0b94fd251630af29e2d5232a69e82aa53a4e668b185ca8248c5f50518a4fcc59532e2ab8b188325e29c9b0b906f5f45f491aaa5188f89f34a8d8be82e48f15e19c4d89f18a0845986341415742ca9a0a9f92f09786e918af97d27e54c8f92f5542bc27cc511e5a88b91b49442c574c520455c8d8bea7e9e857c9794d19a3149295b415274e425e4fc4f86729c8593d23e55c3a87d09519a4e98b0a315b49cc50c146c4289b08d99a28cb692713a5a85952f21655cbe93916a45c4d9022a64f5253243140fa8693f24a614b195729ca794316a15c8d8b912647d0f)
(k 8 29 0xc92d4669552566343791e2c52511730496847a0a4d43056b1531823d94d2861393049d2360968c1236598bd13e25caf1462541786b21649d2f0a313e5580ee6691e2348b92f12e2c4aa89f11b4e455847afa49d1f139051a6a4b49294124e2f445d0527c3395525646cb912513e4288589f15e4b4be825d2523c988c119a87893897a3623c608b110a2e50d04f93a33e1255155f45c2558f15b54c2f52f0832042f4a295609f2f4b912f15e4b8304469432e24b4b18bd56c5192b29625c408b91534e53f1650478c122ebc9852ba4b43e88125e5345ca4a8782aa97abe25ea4897b066544998525a25e919450af4144b52b0ae29a418a4aea276b1882a7e5e50d04a84aa1a6094514625c48d3f2a65c49c84526a9e84bd0d22e2f44190f13e2ccc51531533049e94547ca706712e24a5c90513a0b943d2f28a43425c55cb2a4a3349e94e24a9c84fa3611e27c5390e18a3b8b324628c9b))))))))
(k 1 0 0x0)))
(br 111
(br 131
(br 109
(k 8 32 0xa93153b16653cbb94b2ea574b59632f265c41a3a33c504bb18e2fcb2895142a296f27a14d2ca648408a198a174534b317e5d4568628d22c6648a28792ea1b56508b33c595254745249f8c718a3248ea8211719a2345f8b313e29c4d97734e33d1d1171ccaf88e8afa8a51c4f94d2d63254129eae817e62aba2044a8a12a2324754dc0fa2b4b89850c75941f55508128a1dc3998a18a64a3a2844aa5a26e4ed5b0ad27650c5988b98a31c3aa7204fd2526e4d8570e62ed3b22631c5fac21390a1046ab6a0a8a544599710fa3343ca76276a18691451d4968bf27a324639860c50753353711d3248b87328e31cad88d1862fcd5)
(br 145
(br 134
(k 7 31 0xb594249c1e49f15e2042547516322cad8b1a96314bf8973544c4bf28e1a443971146176468ad04c4cd3544b8bf2f48b84393d19a3545f87d3242fc8b8b324c28624eb082d1265d43391f324a79221553557713d17b28e5fcad8a6aea334518e28d6315630d55545ac9f35e2b6488bb1022665e8629926181bd6513d314429550ea4dca39612a255c4089497e60ca58cd22e6584c4335912f545)
(br 101
(k 7 29 0x4e446851d4129a20ccc93d2965d4a8a8a11a5684697618ab889f0a28b092a9c94726e314b8a0a24a41444cc514d30cae99223e11a618c56a431461b2a28e2fd2908d1291622fcc32e46389c87b10e5c49488912e2545689118e194cd45caa96329e49c9891d)
(br 139
(k 8 25 0xb31e45e93d0a34e4a294b05e9662c2618972e2828948795fc19a61a8e22416251cc3296334b913d1454149b95b2d651c2e4a32962eaa09420cd2cca588b354414619760952ec2f8872720ca488bd15e3348d0a59aa1aa30c4392911a60c82ac6418668ad8949412b64588f85447b4cc6ad3914d2bec58ada823544954758cc31665aca5858ae21aa5d97e1761664f8a9306604378932ea28c2e4af19a414cf0bd0b92c4ad0519864f45894b19a2fcc90bb17a624ca8af0f2334a0821cbb2ea1e45796b29650424c9d1465f840afa176bf84e98a33c2f4ad0bd2e42821ec2b9664f4a187531231c3986910e2a4468950b32fc5687d142418628589722ccab95f2b66185d8c52864f4d50bf20a4dc6a8ad32431c4e45f96232455cb95c513)
(k 8 26 0x14b19a2ec4397a23aa29752c254417a67887504488489512c2928a286399e4f84f4b930c2454d0ad11a3a8638cf4a41861fca097a21c3395b11229c9493d2a22ec4f8912142cc28cc313e5d4a884115a2a43892a0c32f44c54b15a2a49704394e104638cd1862443a85992a2ec29ca92a21f44486391a27d0505bc792e4a28af282124b092918e30cba9513142f45c93128218b2f51d0ae1ccba9510d62ecbf0598c318a5bd1311a28c3c98327a5d430cbf15a5c42bc61a6252c348730fa18a4886393e54493093172508668b097630cc9))))
(br 130
(br 137
(br 139
(k 8 28 0x544bf2ec24d6b19a18c24c8716b204194cf27e2d69e8508ce19a3a858a760cd2cc4b97112c63c6f0cf15e284830bd1761a4469332d6d985dafa2964fc3888d27a2c44e8a12d66a85e89128c4e44898a1262fcc309995729657cb68852c46697d1865ac62996091514d994131e28aab858a9626e62859a7e4ec6d55114530c2757d0cb33c4dcd547427652cb495d2e2334e28a31422c2be9b327e545390c75e49e96b35c166a589d962284af93f18a574b197d2b617aab85d97e19a52ccb27a33d2505498a2f4474d716230c5f85d98e354c9)
(k 7 21 0x13927e2a2af8bb27a4cc638524c30b335c5d89f97a27e998ad86f28a32cbf8bb5853b09d8debb84ec638deb38731615c4b793708e9862ecd504897a35c6a8c726e474379512044fc588cb1861765e9920a5a3a17a13a59aca2bc52d41524194bb09d32c15ea492a6784885d95f4ec4d97114217a6196718a35c6590e1862bc33cc728a22c9f861abeae8545492e258c6489da3a2c56b))
(br 99
(k 6 26 0x388bd0821a44686112a2a4588732ce45c35c938629461cca114e32c5f4cd1366cc258810bb3542f4c92b65c4ae8cf)
(br 101
(k 6 24 0xcd29e5941928b87f28e29c5d88d1452c44999b0b161c2cd732be141514a91174dd3b14552c53ccf0c9292ae8b093758c5156f0468c94cd291172725bcb093717652c938cf56c4a571)
(br 163
(k 4 12 0x18a4cc4a8831365c4a08a119e2c45f945)
(br 95
(k 6 24 0x58c57c4fc514bd2663346285b12e2849395d0e62c56b12a1268b8b58931ec47822cbd106ad84589ca2e1bcb691d63c4fc9b0912a4c31760cd23a549270da24cc9)
(k 8 32 0x116a1853c16cb094524cb287312a1aa4745d24e59c5c55d30c525550bd25d6b16219a3793714545cb30b314912a45c9993910ea184ccb30f626c43ac62f4555610c2be84184b97a2343988f35c30ca316b24e4943a93f0d658c589023245ec2a4c327c2c4bb02c699a92584398d52feb595f1161bc4f88711a28c5893718a1ae5d88119250858d3324ead8a72961550ba4e44f84fb1e0a26a97b28a17a3896727a126a48a8afa184c30b32ec2f45d97f0c22743788724e408a889128c0de2896112a1c46a86112252c408af1764d8204bb29c46830c4e97a59c2e85e8de1b4409ae12a0a2a487522e21c2ecc511a28c2588114e5085088d146166be8bd1ae6686a86198a648468a2a2e9b84786f26621c4f91717659c398d511a4dc648812c53b))))))
(br 139
(br 137
(k 8 30 0xbe81e53b504b793d2a250c2f425ca88c704697ab2a762e424cbf26e66c5f57b4e4594830a317a2ca1fcbb9832a266c419661465c8a926e5bd1d093142244bd95f0f2234cd98d2fe0b25f96210224d6315a0b35f4cf0932fa2cc6788d1ae20c5f8a11bc504928cf56c2f40a3204a0aca1026b8cd15a54458895142d0a9615716657d4118a4f44ed6512a334579331222666b8730972e45896f18e4dca58bf0f21bc569962ca284998b11525d45689992a12a378968ea296b7ae216518a9b93319e106a28d725a5f4595611425449e8cb2e2b5820d6b11a2c45f9432ca4fc998c528262cbd95b27a4ecd50650912f423cd714330c4485992525a1048e8a31222a4349a310e1f4618851424dc810e617a638cb18a2e406c46889354234b117e5d8658af0b09526b8a89712b42748d0aba4a398b10c561418aa08d72f417a5690618a23c589252ec2a49297e1022fa928c530c52ca88852b62ecc70bb354c9)
(k 8 29 0x13b1761aa1625d97235c584ad8a391661cbb83aada27c6b8a389c85c90e1d4a083c922b384b83c9625986b13316c2e4a30b30f232840aea12227c8d0a335c3553d0d724d3b16357c2548308d2ecc30b31725f43a64bb0612c2d95f0d6234ba8409ae2ec568b38a1aa250456a8e4dc30ccf1061866a96b47424a2ce354b9096176ba89313b141252494a335c599861472e46386b14621c4b9372ea2bcb109da8e9e96b2840c30ea16ca68c527c6b88b1462445d23a2f4a395b11a6685eca393d07b17a998ad85d244c315a2666b96b0c32cc8e97e19a1aa5c59728211c6f16b06aa6635cbb23a50c50a962761865f85d89dab651861a7a2c4b594b19a2b4c90c928a13a4745699115e1025d56112613a4b8468de4dc494c59921926282757335c43a7626e9e96b2de13a1928ea9629a868c7050962314a59722fc9484cd47334cb))
(br 101
(k 6 29 0x3241924c4538872be3152917233430c9d4fc3c93d0e64dc2c53319e2fc899650972762243687515e244bb9b331e27cb996b2e22b4509631464cc668792cc0c54ed3f56c4fc8eaba152a6864a1a254a58c7)
(k 8 28 0x5243785499224cae82a49d9924dc2e879314538ad0c317a4fcbf0c514e5248113f1764586198e15a13d524639866789d9332cc5ac1869f96631ccd13f2c45442f40be8baa899e244a08a944c4d85dad6252544b29922e25045387917233485524988a4aba2266a8bf068cb352413b28c81166638bb15e26c488519522cac785e89b11a438cd11f24e504a89571aa2ce638cd2ba378599261435acbf167122648a198a618282a4986a382745185ed2913a514a916750c244b30915e4cb84d9261268988998e27628d410933621f4c39b3106354b389117e63cb98af2d62d6a188711a28d5130c2a5470c3324a5a7e05507128610a5c93915524a89a7e618cf1aa324a38ad2962ec539621970862eca88c759c2a46492515e224b18911724dc4187b2962f4a319e2b4538b30b33345893e8e82e4598cd1462da22cbf30c12e6494756c30c2e56733d0d))))))
(br 135
(br 109
(k 7 27 0x852a252467a5e23cb08c326e2ac5491729a1924d8950b187726e598c916e3e823d132b444c8d163226095ac6a698713e5b4499612725541d48912e1dcb30ad26c658b711a3145499a12f2844ec8f19231c55889a6e13d32581594314618cd18e3545f89ba2ea388993b11e15a8b8d518a30c690ad18a16e4496919a3554f0999365c49695d24a1dc4196717e4388985491312a554668ad1422ad3b0811a42e8752da53c91)
(br 139
(br 101
(k 6 17 0x10212a4696b28621492867a4e0672cc1d45c99e2c29286f2c425cbf0ab33451c67a5224e6484f4b335c29649c8131435c629121922e44688518a5d4a0ab618649d2b)
(br 103
(k 5 26 0x3549d9722c43587d28e324b594b16e1d4b292511a25c4888b1263349b8ad23a2ecba877)
(br 187
(k 5 18 0x18a28256ca88d705c986a58ada764dc4b86aa3a1ae5686198a081684b14ccb4859a9a6ccb58c9)
(k 8 32 0x1225e8c29723143e89f2ea27a6a86b8ea282669661724686692e99893a9a12229a2f45c87311e31c214bf30217a9397314b4cca182f47917e15c349712e650d692d66b95b1414ec6284892a25c2442acbd3343149493e2824184096512a468bb16717e4e4949332a2334458bb106504d54ac2e406d4ec3552d2e4af92928252c9e95d13b2664a4a092d49ca187524a5d4b296618c5d88715a51cb10629662e44b88317e5f4a89472d658cb4a3a04896664c5b859a761cc4f8cd11d2c44a88712e5d53324c059d632be5242592f24e3da9a9591d18a2ec498259ae4cc4ac58c8eb420d552d332822969488f08e9026b83c97a2664ac558d70b74a45e94110c4a499892b0ab382dc9da96a685b89f11e0f2558fe058cb935551254d985c862cb4a86979295f41ae9d92924c2f4cd13b4f44945b96259824d430b31aa9597b12e5f8a1a8e6188e8cd1ae494c9))))
(br 101
(k 5 20 0xa599e2a21862cc6b156534639470c32fcc1975474349330f22968687519a2c495895)
(br 142
(k 8 25 0xb35245f96b10e20cb494b1162763322ca49c9d91f524949664c463d3330c282a491212ea38cca9a15213b26e8985897a4b4459664cc94875156678c5858d8b25261d5d28e30c1728993719e23455a765ac44ca91625b89989d93352c558ad14e2c49b93e06b9666193625a30c678b90d64cc5f8b12ec2a230c97324ba8574c28a89725d452d250d71ec308cd262226589862ec4f8a715a1542ecc50d71132e4538c515a52c4face2864ec6b936186b1889992186558bf31c30cd5)
(k 8 34 0x1ae0c322cbf12b1b4a597310624c435330ee2564086b98e2c44a89f2862525c8bd044cbd1264dc3a94118e4352f2cc17a2e49494d256a4a7622a628678939134bc6b8bf2ec25e50c2ed512ca22c58ccd2da86859a9e44c56d4129a4ec17eb194305c854a5e284408aa96247c4e96e17c998bf2cc0b165ccf98336e4bcb095b1522244a9392aa25cb394325a4dcb95ac17eb590617aa789793b3142e45449883f0e217d2f0f620c378bf13a2543a8631f422c5987b15620c4789d2ce25c4087919a2fc9d98f12a31cc305f986a08ab93b17e5ac5c9150ae276ad93714e898988b72ec44cc924e95897899a965349b9266a85d89515a5cc6793b0c350d47)))))
(br 137
(br 109
(br 142
(k 7 23 0x33d4517719e32c488af16e9f96b16750423d173162ba2d22dca1a8a58c33d3f0cf2ca204c2837ad25dd1708f0e65f8c197953cb5a6e0c910a1b42886f29e5748ba6e0fa568732a22ec6682a4ad2dc618a790e638b3863ae245cb584baca9584d93709f92ea28a4ace5ac53d430c526ebb82b5452245bc7911732c369850b75553b0cf12d4dca284b90215a4482e85b90233ca92cc2aa0a26298e18e648bf266244468b32761d52f09f96629cd5)
(k 8 31 0x161059ac261cb698d05fd5b0e659c5e4b389996622c2ab262c29da8a634b6a2e5dcc597d27a11a10262a6e455412de0af1869d89da825a5890a8a2e11a325452d221d650b0a7ea78479451d411a515174e427a8aa5e02d0f21fc45855272254a111a4dc1cc4a966104348810311f411a5a43f94325e22c9b93945c3a8b73343683d98a2721ecc30b327e4d8931760bf18ca70b711213f1e4b34ec2543988d16e418978bf22e1cc618bb0bf224c9046a764e45b8810893351535445c2fc539aa45445c5d90230c4398e0ad4ec378830b25e4478bb25e31c1945449788910e56992192aa8cb0ea2cccf14526e2fc5d87b18e2b52d))
(br 139
(br 89
(br 106
(br 93
(k 5 17 0x9192a2a42a8492ea2143e88b0ea2f4830833461bcaf0e212c588bf)
(k 8 29 0x48cbc822ca104499a1f4590b1ad614265430aca142bc8b596f2f25c4ab95e20a9f9062e25f85948b28a28c67a829c845a5e0ea938a4855d6315e9c93f0e250447a660f65255b17116b4e45f8730815144e43982d22c61a5a1421cc4586707b4fc968b92c4284a587b2824cc59420d4b22c5b03396f16f164a14ec4cc2fc1d46f0812c22fc22895186224830812dc5489995b16456d91276a298d1611022c45c9574b49795f1414dc5045952d52c594254408fa504969a919aa485c94916d1f44b5331624bc2962aa824ec66ae22ca06f1f4a12e2504668dcad6ba8a48b8902644519372762dc58b0a0a114b2ae5e4b69675c5650a2b0ab0850a5e6cc55cb72764b4a0a722de55c30c8b15e644d593b15756c5889d29657cc685c85794228acc8c516219c2e4a90dab285c85e102c28af97e1e5234ac0fa2923993a23c274be8e22149d8408c21725489b91622422c95949296a0a3a2ae524142b5ae26453d))
(br 80
(k 7 23 0x12f35c3d84085b98e514db9a91ab66c4153b256256ad9861aeb18358e6256514cb12b1264a8bf093334b79371760bb09c8751bc7d03b9762b85d97e5ac5ba0a17c2c95728232c2e89313a4ac2146388293a6183699a588928429865c8ad)
(br 130
(k 8 24 0x244c318a2249d0c728aa0848ac25ac52ca31021ae398af0dfaa21bc3d8492f25bc3988f18e6682b891aa223cd08a590210218a48b0226e6b8408ca0caa2847b2a2720b2488c35844e527045a6e24ea2a825e84984893a19c638c519a1bd5b1450f618e0e49d11e474b79610c52047d028d392441cd410c62723789315e1f4338752d24f46392a091102be9652ba504204c712a4f4b78c55c41262145e4b092527423c890f25e89712a12a108b597e24462d7127a31cad8e216e061b265ba8256cb895208303dade5145453916e4dc3f8950d623c9152c3985b2b62bc5c4cd1392a4cf0618a912a2822c8af0e64e96f2d63144486f1021e4cb0488245612bc5183da465e84b10a15e378499ae2fc638a90ea1f4bb14b09123a2dc3e99a5846789d06f2544e4669232b622cbd11d32c2749c88f30c4f49b95b11e31cbf085342204c78bd2ecb1)
(br 94
(k 8 23 0x224629250930f60ee1645d0ea1bc9d09123c314810d713a388518912e41aeb28ca2ec5ac1463d85707233c2e46f59427433c915041224e8be0de5d84091e172244b5b1213a1e44485b19e22c5d88f1225782b92715e49824d8527e4b49b88b15e6b84e9864183c92b0570f6418931761065c8cf0e22fabb8c32541e4b10af0e6126588b71ae194ad1231225dc9f96129668cc484ea6624624a172288650ea5b448d45594584b2a826245053f20c514cd4e46ac35695895ac2a08a30c32e45e57d2de5ac0de5c92d27e28c208ae25648c619bf0915dca095b5442e52f1952b448cb125c594928275651dc3d8ad16b51425d950408ee47823c91356c783b8ad2c41c4b59461062d6a8972302544b7051ace4dd4114133d1d)
(k 8 32 0x4952b272514548a32da23c498550eab28274be9450da1945915e59430858952186488a28e25dcb5812c4896e06b2dc9732e5dcc18cd2e45e45ca6e5bd1d0cd16c2041d4b11bc11d2da9296530c5487319a5154106b13a504d70b9081274830a099a4f4ad87b2ca274398d70f21223a9610a24485c819668497474bc92b08524cbb9232b61024e98649c9e89f9461025788e8de62820441972122628cd1ae2a563040946133174970a22bc498b10c52743a8358b14dc9196f1655844746f1f40c3475452fa4dc4754119a13a628890ae31cbf17608b18e5c466962194ad1231392049508e93a1062e8cd28a56cb58a91722c4cf)))))
(br 101
(k 8 32 0x10e10223c3689d0ae548342549055849e8a2aa255cae9712fa254b2840862a8a21c3b8cd11a62d39095244958bea3a08522cbf1452c2285690a31442749591d1ae5f4358f63424fc8f30c244629051ae5acc2a6e2c257cbc9852ae6ac1b4c927a4149b96b2ca5a4af1892eeb789996f2245dc92832a8a568578872ec504918548952d21529c93315e2ec4798515aa2861a3a186488cd26e1ccb103893a5bc324a911d192274b89610465a4b58a32b4234648d62542bd0508d15a324b10a911c47854840962618648af0f662c2d94b0de23cbb33c48c678653422fc3c92b15a2244b96b1ae3141bd7d2e4284c7)
(br 107
(k 7 27 0x41414130abc8a91865a4a495d20a1d4d59162c2a59710c92825c44494b25e66d511722049d85b98b15130c368a92ba52d1d09d8c724d6f09b9612c65045ed792ba17ea28b71372fa4ed8b18e2a4932f4336b0a669f88eaca5ac958bb)
(br 98
(k 8 26 0x244282a286a8a09452ba61a5658c1ec6f07b5bc56ab631c25c244bd24c2051d11d26e2bcb196f1aa8286a9760870b71462bd410fa24482ab62749b8cd1721268e8509aa4484593b09d55caf95d106126a58b909d17261841ab612617261ae22de30ca90b72b42e4a102f49127a4ccad95f28c568b71022b6514af0fa11d514c332428a0fa6396e2443d8a10a114652cb78813245c9121462f62f93d0c356c449aa9f8be96f116614b29770bd31c6687b1aa2e46d058d7d15a4dcae895544308a11aa65428c6a82ec408c9214ba89f9aa2c6a586a8de37257a8a4f456c40aba061205371371b5410a093a5d4ae93727ad88b28816f42d655c5695b0d558cbf92b5141bd6f31a5dc9bb4216e1924e8c31aa8285e8a29aad48488fa17a638cd0651aa4e4439890d22042f4c32e431cbe8b95c523)
(br 86
(k 5 18 0x5148b24a49848c93284b291d1522f42b88f2562465c89518e16e5d82c4935a4234cf)
(br 103
(k 4 8 0x4742545897623a4b86a9521e4b58b7)
(br 68
(k 6 15 0x8b24c5189d0ae4745c97e17a4b819a518b92fc8e8652ca2dcc71055a45488112a14650428cc90bf22c348510de1c42dc8113a2f4d5)
(k 8 25 0x12e34220c1944187948cbe9861bcb589cad22bc4cc5896e58c2dc58a56186b38b893f2fa50d5b16333a50c9e91d27e2c4d508509591d25cbd23c1f413a1c43e8a25842748517b6241266498e4585e97209d5f428cc75c422c588761921cc5b07d1ec272518389166a8162162bc82896e52cad8a2a8220c66a46458af0f62a44a8b917a2826aac6045a7e498bd1522bc25ca31aa2e51d03f98647413a28d5b1222c4c593323a2c86197a4dc638b94ac192618b11264797e08730c5b9691062042460f69c97e21c4fc6196320c11a419522722f84196e2563389199231cd50c90ce204b10a499230cb887512a23cb49260b21868296f0d61fc4396b0de2dc398af0ce2445749319a31c4188125ca1048c8b08b4fd0524a2dca582c97a23c4a87b1b42c41bcb901f48d1621c4be96512a1b45c97e15e50cd504997e3d86b102050aca588a930d2317a2dcbb))))))))
(br 130
(br 101
(k 4 8 0x678c32ee27235cb316248c93887)
(br 99
(k 8 29 0x9d824e288b10ee334b30e621c3482e8f213a408274b716216c6a8fa1024284d8a923c2cca71642a44e99e2a22c43482c56d0e6162c188718623c278652ae5246789b0c2177545410b329d1d0e22584397a18a1949505b13918a2053b26e58c23a3342f8810fa599161cc439150478de4a89c8870d24d84994e33c6711a0c335430ccf0cf29c6686911a1ac4d8bd10e2dc8305889b2cc33c5baba29cbb1231861cc2e8831361861f4354832761cc9303ea721664d8c32462ecb696e21c1625994e234a10b111d2ec48c1169fa7221422cbb059274628cd136499491062f4bf05992649cab8bd19a234628bf14e2ec3688115717a8a97735c08b2ae9fa5e35c478a913652c29d3b1062ec5b8cf2ce30cc9)
(br 94
(k 8 24 0x1861ec448a4a5e52c24d3b19e04b22c2449d15d1942445f0a09166685511d1e46787117d2aa29e9c91d28aa886795e13a6183d95f35c5246b95f29eb08475492c24e5711772c29396606aa92598b599e4744688f0b36842bd8f0cf29c4384b96e2a46493b59c524678a312a29c54887186234648b72ec2ec409452965e4349552c25c48ea4608b2d64893b0ca2a42449d0f621c28c8f3520b324449951474348c31022a2918e8a4e2deb89671aa654c512717e2dc3b93711a2242fc952c251430c8f1aa1c4678354c511e22caf0c52a423c810c529c2046191d192454bb94116e4bca292726e6b8b0812cb714e25c3b93a0f26b8bf0de28a3286191e2e2244a099a19e24c6192f0de2d89d923146204d507b1ae49c418972bc9b88e9450bf5844e55b1aa459669f828c2fc912d62549b9662bc5388704b9864989fa5e0e24593b09a2ecb1)
(br 91
(k 8 24 0x9b9ae13abe81f49cba2214c484e9ae03d1f5a1524525611991d41f55d30a14b2743a8790ca5b4ad88b2ba2924289b122408a08510ea57cad87b2964ecca98a14230c830bf272494939612965ac9194f25e314b28735540724e8a2a828e861952037ac6a093b1ae474978a0a8a282b083290a124cd0af91d2ca52c3e92324e2046b93d2824e96d19a2a4aeae209b11652c9ea7e27420c9fa721cc1689fa3a2826282099a6a82283d8fa0f29b89d8de1aa3a8378760fa4088512e1aa50962598bb)
(k 8 23 0x2e21aa274af94903da7e52ccf28227e5bcad95f2cec793b05d29c4e42beaaa7e48c93902266b58b5856d3f1dc4086aa4e48c53a5e15b49c4189123a2044e9262d249c5398a13a2ce4e5452de1cc408c525c524a0840a3a9b825e4dd3f335632cc4744fcd532433c4788116b4dc24cb108b48c6296325e1cd5d14126e584be88d19e324618952ec0ea5989111a2c4478a32c24dc9189f8b31bc3f96f14e12e4dc3b89f9aa20c931231ecae8bb0ae1ccbf09f97d274d7)))))
(br 142
(br 99
(k 8 30 0xaeb324b49c8a4b4e26cb398514e32c6296f0975dd712042094526e2462ccb7b021269f82f4539ae1f4419691722fc18a18a2597a19c41a461025b8bb19626c5c42762c902598ad54425c5683ca4a588b88c20f2146589aa27e162598da0a75444089b1465a4598612244ec5b8ad1721ccb392b17630cc78832825d4be9230bf355310599164ac5b8bb0d22f42ec8714e2342f44397e25e6b8cb5e42a2538bf1061845498130a59c918b12562ec4d8b718664820d511365046a8a911a29c6486113b2c4cf)
(br 94
(br 93
(k 3 7 0x28c598a719e35c588c9)
(br 89
(k 8 24 0x1ec619552f22aa22cc78912745c4d71265b4b196513f1232e55f05ca7eab8619655ac398205933022c49898f2469781ed9327650c9f8a759c1025c8912dc30c8f1790b722c9d96f3542665acb2b162bc5685b1ae25ca297e0b90de4fc2047b19d65d6f1862ae2e58b0b94bc0f6b7b361869689d92f35420c4b94627eb384b86f35c55cbf12d1313544896e958539231452dccf0a2891a5e55d6b1852dc5154b0b733c2e58f08124c5f88f574514c096d102163514d594f326624bb93f574a096726652c4fc5c8d525a6849582fd2b2daa096e2829d8b7a9233d37)
(k 8 25 0x1fc43a464c424a919650ae1bcbc89d2625183f81ec9d97221c97ade5acb2aee32455c8f08f24c274d5098a462625ca6e24624caf0932625e4b705ca7ea484acb9286574999650be5dc9b8932f21aca48c90b94bc5b8a58871644794e0122a88c621cb92822dd232621b44795a13a13f106519722fc5b89fa821cc4fc5bca29413062fccb95748d2b0b923c28ca70513540be4aca312b4fd371790914fcb89511aa4581169fafe29c259771724ac8109f9462dc28a92628a093112e11e9f91213f48ccf0a313f2dc3d8d528a65c4789f93132ed098f137324459830d529c4dcad2de1b4468cf112b384ec5b98f272634b69312ee52d3f292292b796525e5c4b392b1312e4d7)))
(br 149
(k 7 22 0x18628c5c9aa48c4b9492a21525fabe2a25056b11a1235445d8751575e58b11e51425c3788d16258cb38a8abec18ab94f11e664c19675941ae6189716e29ca28bb4ec1169d95f3244fcc19510d512362c649865744ba5e2923249dade0b75149694b2ba4cd37)
(k 8 26 0x4997d061a662d23062664986f0835ecd5196306a29661462a53b09d1aa1dc4688714e478618a928653c9895d11ec68599222aa5146292f2ba2455103c8d528a2a46b97712e998cb14e1a45f88d2e409d2cc1d57111a21c6a98660d231234dc2662dd9b3161ac2e53b14e2b4928cb292234a28832a2678cba969f89dad6322544c29773421b43b88b2c6574479431264949c97d26eb2809d5456909734228c9789116e58c578a72e4c09411525998510e234bb835659825d334ec5c4d51066186b0772a24d88d29629d3f05a4545451aa59cbf9864e8b91492bc544cb13628cae8b71762c41f86314e21c469164dc8105dc53a7e214a28b91525985c9060f2978a4a762b433d371765ac4095710e3146b95d12e2356f16f26e282588d519e594c9))))
(br 100
(k 7 28 0xbf4552b0a28a295217e9b84598a9596f05198a5e8af86d27a2c49d9aa24c438314a90af2f42c9431423546185e8e6075515950a321c3153b0c360466a821555857148c4acb88b119a1ccad060c439510d22148a94529e584ab8830765bd230ae4ac4d8a94fc5e9650de638ad8cd52424ccf11e256b38d7)
(br 164
(k 5 19 0x172959a95c4679aa334c0825a4ad392cca10504b3354a907d314498bd0d52eca889715a136488d7)
(br 99
(k 6 27 0x13b13903f9429d8890da2a44a88f35430c9b05925c4ec930d218c4388d0672565f85f97a29c19cb90bd18641859aba1726786a9762b4658d7)
(br 106
(br 93
(k 4 10 0x315413122c4c78b930657c9d92d)
(k 8 24 0x2f45081392dcb326e2464597e194750892463c89794e23422c2f4a716e4185097217aa582cc2e53711a26e5f93114255d2324e136b884e8ad97e1e4a092325a22c4688309793f2cc4d92726e5185e94e2bc18cb92665b848cb724e2f4c305392332e5bcada7e53ca593317249c9b92d57d2b03aa5e0f6509913025942c8a29372665c4af9271454fc9ca8227217a654de9a91721f4afa46408873142cccf15b16f26e22a284b74acbb84fd234e42e29594e52c4fc5b17223443a762f622c57c97a56116bb88306f16e9b84ab0a142538508af12a5c88f0791424985998a33c4e495ae22341265b92711a29c9b93621c6701123c8ea30d5515727262ca786313930c9b89ca825bd2b11a4cc3f85999e21c5545098a29d670aa94f1125093925a5b46649b12629c9b96f2662566293d0c359432a5943f9663146546547520c22c2d17924c5389591a4f52309f906504630c521c6782e4832f4a9))
(k 8 29 0x4a96613a0618832cd6109faaa315452c62ec538ad25e5e92b0b08bd9952ba2dcc18bbb1652d3f19a599631762c2958ad28617a5fa820b15058912b05d97a53d450fa5c4bb8a715ab285c52b0b11462744fc5152b0d64b8bf2ee2bc5b8a72f4b18ad14219c5d972166b7a462c23984ac5b9450b25043e9a72fa224508570ca24c51a4604a97a2fc518af14261a7e1cc6b89b14e2b46596f2ce46848c5f55522a5989b1965fc5c52b157594568bb0b9314b78730c316ea28d74ec0b930c5f8b32f22749f8958bf05ea8a9f92f504c196f27a919522d6594a589b2769b88f)))))))))
(br 143
(br 145
(br 134
(k 8 23 0x33e4dc9598927e0d55454f17652c53c5e8a79869486190229e978aaaf2155355750a5986b4852d29574554c4a7a1912966048a8952aa6192f24429e10e5c8951632fc355b130c644a597f2de5e4b48bb2f4aa862992186b08b198e25cab9371172cc538b75342e452ca193f29e554ae9792c22ccb993330cbb93d30260c584cd5140693224bcbf98a2aa5c9751631632849515b16e8a8b32ee4ccc0986b885d4a88bf2ee27eb18b330cc1827eb19869e8cd2e265820cb315a30c558cb252324cf)
(br 139
(br 86
(k 3 4 0x2e24a4588cd)
(br 157
(k 6 21 0x24435466a5621c0b319cb1266654bd09128c618c52e43a85cb0629aa58c1a8e5d4245050b32ec414a59832665ac544558b92c260c9f9332d652cb11764e4629772de65859a7a122b882bd0527a334c9)
(br 98
(k 5 17 0x409aa29612927ed0894b22545752e66193717a2ba544be94d2e430cc90bf5dc9e85da0a186668cb)
(k 8 33 0x5e8af1aa334599753065ac548a89631524e4ba8d5534c598912a1830b330c6699930a164d50a21864143691a5085c97614d58cc927a08d2f4c58a912a3259112b1512fa0ea508b93365fcc883925660d45272324711631a31729caee1725f430c82866a6e1545c86690a1563a8650bf3124a882aeab184eb362ec20a5f8570ea33cb32442fa4ad83204116649051021424a9831761865c8b318e5f4cb071172017ccb0fe1dc9f8971666196326e5fc638b917619c32c912de17e5e8a399e17e64a9a186829330c95dcc1a8a334584c196b33a5dc8289d2f2614ba8a32a26a93d2c420ab18cb1372a2574c2a8e17e5d858cc365458cb32864ac17e6aa72c085c84185455b32e64c9f9872865f4bb97f1720ab644a8ac6618619762c62e4af14733c6a8669633245444897aa2816ea28b9604ca99d192614a68bd2ee4fc9b951574614baac21729ea522ea41571))))
(br 149
(br 106
(k 8 22 0x9d8d58508b317e2ea4a9722ae46859ac212ebf93b0ce16653a9a14f1024c4618bf2c65cb2a2f253c5cd6151c0952e457ac23249db1219a1572f4c38c913a51cbf92e2a51d04093125c4496313a1f45785cd470ea4a8771660f62fc578830b2274668c911a2549796329ca30284790da598a92764745d5310ab2bc4e96e1722a4bb1450974c45f96f34e58c4bd5723a2a22f4b914d4a452cb70bf2ec56d4731229ab0898a761022858331414d322624b32ea5c89513a2bc548bb2c4147334bf1424c4408b116e4ecc7)
(k 8 24 0xc58bd08a825d15142a78952624ec329553026197231e18f2c4cd88314f284ca8bd1752fc534cd30c32c5f9812f2a38ab94e0b12e45396e29a64832cb496330c5a4b329e6054b08e992c1a8a28a5684744196b62c6499928a3349d9832ea62803e97258aba12e4a83e9023226c4cb5342fcc90c96042766198e19262c5b95e315890639914740a697256c9fb3263d5532a6148a8c906532c628750c52aa55cb18b32f49d986b882f428651972334bf99131e624c19852761d460d450b931c5d9754756f0b90bd0bd514aa94f0c62ac9f8a752cc08730c358c1d46496e5ac2c4af0c53349d898aea60d610af03c85c962a69631a7334518b197e29acd9811570b758cd39870f228d891515aca18a28ae99aa38c09871475c54f0cb4ec5d4c730d29))
(br 98
(k 7 24 0x1471863d84b2ee21cb18ad26e15d4744390506197a3d9224ec22d7f05c9864a8a70cd31c47452c52c9720a16c414af28a9f8c710e4bc810619aa3085c94514e2b466ab612264815c5c9224bc8e8c70b93544e9520b952c639290b6988a29311865d8354b9192544978cd2622dca105192e324cb)
(br 93
(k 3 5 0x8e84198632c488af)
(br 152
(k 5 16 0x5595512a4dc338ad30e2bc3a86519e17ea297a4a465975)
(br 101
(k 5 13 0x13d0b930c63a7e2745786792a214a912933430cb310e13733505)
(br 86
(k 5 20 0x10a2969f87713a8e8c72b653cbf27a2bc678b89462a4be87522a5d44a929)
(br 74
(k 6 20 0xb195620c2966a8910c314751438897102544b888716252cab0b90ae458b5a0a9f82f8871225c458af61223549c95b2e253c4fcc310216c5995e1866786aa76172638a7)
(k 8 28 0x8e8418a2a6e5594f13728c13a20c5dcab2964e59128e23a9b826ebb97a53c2b8772f64f49c95528e52c3e89723425ca311d2dc4a44148e956668548a39565c48a95511264852c4b8e26a82a5610ab244610bd1372746a9629f8354ab31c1cc5147119231c4487d56c33c296b89872ee53cc89372b662cb097d29a5e9292ea0914a430cbd2e24ec2dcb114628a6a96b05ac9d94d2e651c4e9572f4baaa2624be86d2ba554548a5ae22c51d025c5897a0965587d1868e89d17e51c244a904b31c4583554b20c5c53d21416b2f45f86b4749e8a91225c42cccf10e31c670d523a9ca7e15d2f4c093d2721066aa2a10610216b644bd116162b4939474c48a92c25c49e8aaaba4a4354cf0d54557b2e44e45888311231c1c41025e9aa4f4ae85748511a28c3c85522a31cb125221cc09721aa3085e96e172b885e99e1626485e95207d2e49129c1066a8c91624143546498e1d4a1))))))))))
(br 101
(br 99
(k 3 3 0x2c62cc20d5d)
(br 134
(k 4 14 0x12b45ca196b30cc09891664ccb897d24e102bb963)
(br 74
(k 5 20 0x2c49c99e0db922588672ee5b4b78832d628c5988d2aea6841a565f42bcbb15a33517)
(k 8 24 0x2244748288ea966788326227e25c3151d262334828cf30c2ac25d0563c4748297153424e6188ea761869e8a30cd4fc414cf1051443a8c515a59819e548cd475330c507547482a8e0c3474b10ab0c512e11a1524ba3a35c1d5310b12048a8b324e61842ac25bc368794ac43852c5489715e64969097534324ab13933435c510d75acba84e8c91522eab88b915a186628ba97e2ba186a594715ac197b0975dc3156b4743146493f15a2ecb897556c4746d04ba761468ea0a18652c369751222b45c8cd0e6414b10812c255ca887910e4f4ad98529633427505162998474a9142162489391762e4204d718a4a42586191d6844cc7308120c3686f2d63d8828a911615c3d91215630c474812b62ec518ad19a4a4b308d162414949711332bc0754757d1761bd752d6183296a29921b4b68ad33c51430ca32d62bc22cbf1ae29a449750b12cc6696f4ad17))))
(br 103
(k 6 30 0x1330469762cc669310ca51c055a76409761dcc19732662bc5986519a8b89da3a1aa258b70b31bc4e8bd0c309b3547913b4544744749b22e4b82dd1d20c28a2ed3b4a4b90639725688e94e28c64905)
(br 97
(br 138
(k 5 16 0x55a5651ca197f116254ae8c727e5249d8b91063244fcd7)
(br 149
(br 142
(k 7 19 0x544644a2aea0e26a8a898a18ac0855571192534a3b0a17e354478b734631c62a625fc23c3584b88514b3147913629628d4f191194514710c1a962ac548b34fc4bc25cd528e988a291a28e2142f4d52fcb91292d6354648bb16e234548ab1914c41e49b18e11a1442e8b32e43148116b1aaba9060e268ca499a02e87d2e4850ea2a44a4592fe31cb115514652cc59290ea5144bcd51623345f)
(k 8 28 0xc882c25c9891422bcba8cd1612fcc19330b93554545c378a8a9e2dab5850a5e0f648851d2f0bf4fd7114560411712c558832e45e8c72aa614b49b31222744a92f13625e21a4e44e8bd31e2ce4a886a5e8b8cd0d52fcb306f102468a6ad62d69fac603d972a28972c42f44a8bb31e3564e985057164638b7152988b18a317e5c45b8988a911e20c4a8abac61848b8a4a8a14f4bc81354b48a7a7e334c50b598a4bca382a5292da1469792e2046385f324938628b327e2ac938cd11a2c425c910de3253b058d291723d8710bd2ccaa9310ab4fcd7))
(br 152
(k 4 14 0x13f1aa5c93d4ec5085caba2c45f95b12a5dca692f)
(br 153
(k 7 17 0x3549f95529609d98a8b9022dc4d96b16713f2cca589b09b1dc53c5595228a555853028e8558d55245d8a493f0bb0c5244bd56c25e5f91d16e1aa49cae93d2cc1d441942514bb8bb4144fc5f92f22e588b588e97a6b85f8d511e35c1ec813241172ccd530a4fca294f1ae5ad0d)
(br 157
(k 8 20 0x2a211c5f45145f411c973151d09718a6b85e8979ae558bb6443144ab7a2a250cc298137a23c25c9f8952ea8b91a1ae508238a912e31c31c35cb31750511d12a5884153f156284b887517651c4ba520971ae408b12a24144a96118e2eca3a9e0f60be45cc505d25ca799208ba8a414910ea31c73149062a9a4fc12e17cb92551714b162598beac233419262a5e1ae6388b8ea555390c50a93244fd0524e2cc3992f2aa4e463ab628e2a45b84f0c6524a88bd09f98a408591361ac598b38bb0d626c2057f30a2a45596d3028e85e8e231cd5)
(k 7 26 0x117052ca695117d911451744d99b17e49ca7864ad613929e2bc972fa22e1d4ab13666c4e58f09b24428c6b1452c4668bf1173251d064a52bba7e2929788ea8e1634a55b0bf1162ac53ca11ae0ba5ea0a03156345d3f4341ae8b89b18a2aab5ad21392ac58c2e51d2044d96b25a4f415d2711d31c322be88ead66b8a589f9872962c44bad69482ad3f272334628b118535c96b7a2b65252f16b18e2d62b89525ea7845c811774bca2a1a598bb))))))
(br 134
(k 4 9 0x4bc2ac9797122e959aa13345cd708d312a2927)
(br 100
(k 6 25 0x2c62bc9795645c3e88f142354a78a716249cad93b18a95835d1d0ee2a44088f0ea2845895b11a4bc828d510e29c629461ae49d3306d33412f2ad2b18a17c9b12e2b48a977)
(br 95
(k 7 25 0x9783549b8bb12e25648966174c19774744a88b0d22c4548c714d0bb89d15e5993727e5a463a3a16e6b895059a56a28b945c2c54311a51c47412a6a85ca8a172448a88d50ba2dd1d0259aa9f8428d54c52b24e131354a395e23abb85c97616b4746a9622568a9560cd354a28ab1621848e93124e2e446afa04b23a524b326c4bc23a519452b68b97127a2ec4a94f24e82887)
(br 77
(k 5 22 0x1fcab0ee3784ad492dcbe85b90223a3d9370675dc145432e44fc75354b328e2ec4688b10531c4395d)
(br 93
(k 6 12 0xa90a92f53b11d2ac45d2b26213335ca112a0de524b904a8a59468b98f28e21c8293d20c22a828baa564ccad8d512a468b1)
(br 67
(k 1 0 0x0)
(br 99
(k 4 11 0x17260c5097512a33446a2e35458947)
(br 81
(k 8 29 0x4182242dcb3354354831165541aab58489565d4348488892a4c188b8e28e8950bd1aa9792704748345c7712f1062442dd1d0f42760732766aae2534c09611425985993b5140f65990a16ea79272ea25445c9125251c8122a5c80832e5173541172e4b8aa262cb793930650cc288baee53c9b9450794ec478a8afa2561729d97526e9fa3a1664a895942998948d51d445c0f24285b8968e9152c41068e94e23426e48a0a04752b29aa597f10629c629152624dc349772dc468b935c45cad)
(k 8 30 0x16e3544e88f112284a188115a1722a26a97130a5d4508ad45c2449514d1552f419cd522a9785147331e12a6a88f22a5884fcc29152b6b5a660b9145245172ba52ca79312aa20c8287515a49c2769f87d2fa2dc4194b14b0d52c49f89d18a414aea2e22e57a3a047a3a5e97535a614578a912a284a48d51062b43a9053345740ea5ba2e5f4d711d17212f2e253c579a111e4ec419ad2ce4a4c4ade6148a81168ea5e629612f40e2554d71d445cb10408a788111519323a4546696e3c8398de61c4ed3f0ab10c9692e0b7284a72e42c8750b92a42046295e1023d883045d632e54b0c523c4e927354058a8a0de6aa2e20cb92d229c6694f24e4aa5619a17428a8b80ca8b96f0fa9597726e574a2a3a4544757511d0b65157d2e445d291331d49e817a5ca566290550cb30832865a4ae9892e2584319450d54a44088b22a2546b8b98d745d47)))))))))))))
(br 109
(br 142
(k 7 26 0x2e619ea1aba15eb28c5ada5acb18bbace296b489f9061cc5d8b71332fca692f0cd08f2bd2b0b495a324ae9af26628ad08a2a7e20cc294d4dc6145b4ad2cc58c2b4b32ca4ac5d8830b2234439855bc5a4c30af1864085692b31c06550c6499e31c31d2b122534408fa12250c32c972e659c3b92b0f22fc6187b30a2dc5d84089b9262b4518b71865998a087314d5)
(k 8 34 0x334a182a4cd01d4ad2bc9f94d08f2a43ea8a6144299219ab684697e0bf2849514559411a2fc2e87f11652ca18755143c8579564ec448690fa2145b8c70da2ecd50334750f64a8470960743b87f0e2104c09b533a5949e85d2da224168551332141ec7d0634ec5d8b72cc41812e20c2a9429598d2fa4f49292f2665dc498bb2765845194304a8f212a5795110619c2a96d2cc25c650d2324548c730c4fc4cc4492527ea293b29a43825c0faa295e1ec649421865182d16e1b4b093f19e31c5589591e1429b864912104548870d22148113719a488284598a3152618958cd0b7244bd8bf0d2a085f90e5bc639370da4fcc50234958a6992525452bc598c505148d25cc310a31ccb))
(br 101
(br 103
(k 7 18 0x598a1a7a5784fa4e11cc188e88152c2bc598d613f28cb094b2a44750508120a4a8a1851c9549c3891d0b3274b10b315a13a6484a9621bc7304e9622d64a8790ca5f4379470a19625692514560c8e9720919331669d9272bc5909283c92a5c91e0e228c548ab0c22443c8770d64f427c9529a11a4084ea520b228e2bc3b88b2464a9052c4514b285892a474b930c49d0d)
(br 100
(k 8 30 0x3a84f9222048917e15a2f8489160bf17ca911d15a2841a9621125450511d1cc218828c51916146d0ad33a4b89e847a0a4a420a9393a4745f88d0959120be91821976194a395b10e49c48d3d20aa28b794727a5dc829730da5b448d2767422c43838912144ad051d235149583aa664ecb992e57856821c5f2c4958bb13f2a5830588be0731232745f1061162184695e12e478c50438428e2414958b127a20c3391623c398d08ea1624095d28425c9f15b15250ca59475354508224425d6d05186b16219457ca689128e5e4a0a464f482a8a1a85f84090a2465894d1223b850c58a7e4cc219732764ad1d04ba7e288a289d17e18c4196d11e4742f95617e60ca194b434514829572962c45589d1222052730c21423a548a12da21c5848513a0be568a1a8a4dc868ab0a92042ac9f4fc4f4628da112828a195e23a5049d8c32c22a4c1a664acd7)
(br 97
(k 8 25 0x5342854508d17e23a2666684597e4b93d12952c4a849a9a9f8a1b0249c08f474a192e9d82344f92635d7704b9562a45fca312a408b08a108119aa69414ac276252a292e5dc2892756c27c2749341428aa39391525885884794d22c548770a12042544095613d53565093a8e19a5891d29aa088e8d623a628a5a1a12b514938812ee1dc4fd1d4a45344089fa3a27494afa2fa828284b935c7b0af9332ba534b6afa5dcb98ab0ab3344896110552c6848109d1e45449525656c868b927a0a2a562842d8932042f87719a4149c91d2c449c8e8d08791425b4811ae4f495a525984ec4f91a11a66821a8a1e44a8830c52045f893a9612752c49d3d19a50c928c51024ed4714519a1ac204a11665885954524a4ec629510ab335390939725d462ccd1064357304e545284628b119a544b895b4140ab2c54532e20c52cbf0f228a2c45fb2228a669ab4ad23)
(k 7 25 0x2c42f88b21c4cc3d860523284c6971058a46938d72bc39840912286ad8ad8af306504348732d2ca850ada10e2c4c712e1021bc4987328660cad923266654b697112a5985886d2764cca8891ae250c3986511e1423d8a30ee2cc4dca288b4e431c599ae2bc4b8893341d42bcb12fc091a4e558890b1514b68b32bca595b11624cbf95228a5d859933071071274ab1128e8c5))))
(br 97
(br 107
(k 7 25 0x2842054b0d6434a093b0204710ca2525090d24c2746b1332ac2849f14324427cc8b6610a5485453b2866444199b5f425218e194b6a0a214931f44ecd5929093415250852e49e9662e618ea58a3156234c793f2a23d89c9921452c24ec9e9650ab4cc5f5ec584a28b91522346ad4d0b34cc6487321a4a41f4832dc284a5971122494b086287f5349494133e2fca196751c62cbb0a101754b1e45c9451522525f9662f45185195617aa385091a3252b)
(br 95
(br 145
(k 8 30 0xb18162bc8bfaea334e99c737262cd5a9a6052b04189a1462a44e8ab19a674628a130267cba8bca56b1a82282928504a8906414cfafa2fe9c8bc95b2fe434c598518552d6505055b58d970a2a565f4508792822bca88cd2f61ac5715b09494156c5995d5142b8ad99a2543d90d24c4ac2e5ab12665c6696124aaf85e5ab4fc172ad856d635153314d2c24cc8293f272b88668c294d28a2bd5b0d09414ad9f51c244589512729e8d583d95e52c599632725049f82bc911ad2709d24a1c4d79792a215c5c90d12e68c9e855c2a53356ca593d24e25c869a33249f9390c962d770c528a28c5e84d24a2545c893a7251c22c970be4ad43)
(k 8 25 0x3252b25a57ca6965122a2ab62b6b489323a2f44a85b1452660ec9287112a68ccb95b2e25984baee23a59d271a10458c95149712a49c5c9690c956d4315b23a4cd7d15b1220258e69587f11620cb70ae23c4a85a49393a0962b895092498488764356304785d0514c91224e88f5ed4305d47425c8e8b62666a9a711d4e458d0d06b5b4938b916e9f82cd7d2662c4418850fe52cab0229691aa18c6294d145073474bd12b59451495169434144a28910e25042b0a14b49e93927e4b85b15649cb193351c0d629225ab698314556c5b8a911d2e459d6514d435470ee3065985ba669585792d21a59c5991d0ee65d2714d4e44ac548b30ae21c418af21a2ac47895122b18dcafa2b6bb866a7e24c7b))
(br 89
(k 8 29 0xbe84b0ce3549185f1162bc24e4a87f1161d44797d1aa1f4428510961848323a13a978771521946693d09d4142bc9f0792dc2c24888327a2a5290d51395145e9293564744752f0ee4f4828cd25c085284b118a23c2dc8313e1944e82c44188b27ea5a462564b82052b18a274588b097a5dc338589223c8244b128a25c419394cc204342429832e24cca29629d82e8588628f20d6559028e852c8109d93e6a8478972c4950915f42c42be4891d0fa408b8afa23a99858a5223a9c89293e16256ca10b712e0d6508ab2b66a84e89992e6284cd4b15633c4b4bc2c4515394f4b914327222cad81724bc816849c85d31e958919221a1594979272f41acb706aa96418971655149ea1a18a0f28e84ea0a254b695b0c21c40b71ad4b2e21e44a51d20a418b29422c493)
(k 8 38 0xf657c4a40488d6644b898f2c213a3ea46b183b9622ec4ab166344a491ab629a96891aa22b647814223441aca63c4a9692f65c447a9a86886a4e1511edaf52c2c54306aa961e56d0ad9062ec3386559c1ad1d4ac4749712312e9d852c58a565dd3308f4fc24a5889fa96474cf04091d27e4b8c795f08f4ec948bb56c9997716533d8305196359d7d04b9692b64787b0832544ad270cf4ec9988724658c9fa8e2469e86845b91d2724ec7b4bc1414acdca8a0c90a10f60ee284430f255ca491d1ac418974aca385f11e2554b0409471925cd2b60c515330a895b52d3f16311e4384795b4144752f27a16e28ca389720a17c9eb0220a1422047b27e9382b62844b99d1eca397f1924752b59c1d4cd04bab64fcb085f29648d3b08b5dcc5))))
(br 93
(k 8 25 0x5f8ab1422549d86f21a21c5e8b726e35c4ec55895952254868a69ae083534a112b0a32e49f11d60c50c5cab613b35c4f8952f48902a4b911a4bc5590d276504488d74ac2a4c517a27c5085e9623d86b9260952f4a195a127514a58b121a2e49da6605c8af08e9aa378a120ca187558c1187309649ca093d25e4ec4f8b11222fc6b9660932cc469691521dc4a88319256c534269562c41625997e8285882ac4187b0de52c9b9632e4629793542964f4588670b6214d50ca598910ab2842e53b1261724f8164af18e1aa414c528652c5193b3243250d0c52f45b85c95a918918b108d4eca596d2824bc20d2706f474ba8c920a28ccf)
(br 103
(k 6 27 0x9b84744886519a1bc2452328a4945e97208e9aa274c1a661d49297514622ca588f28a65c9b96766c474af2b6634829665fc6488695a14649941)
(br 89
(br 149
(br 106
(k 8 22 0x3a8e20ea5083897a1845589f16e644b0831a53466ad6a898b11e254a284a9421562845187711e17c3d90a06f284610a12dc335270a2942b09722b618ab08714ec17e91a822925449c96129a5942a87324656c578a58a351448d3b09727697941029651ac65c8b70b2296b88b38e6504639061c42f9752042e46692924620c9b8b6aa28682044281d17a1b4b914623c2049f099b0a10ab694b2725145092e2740ba4b88f14222c4e8e22a42ac950ea164b1)
(k 8 25 0x28a15a334418ea25e0c23c88b0e631c558d70ea2a235c9d0812a41e57515a0ba668bf0911aea0a3a11d0f299a4e035a523a8c52924ec938b960c0cd1851d0752445444530a1442448108113a1444f972282c188e9061029288ead248c7f12956c2dc9d88ea8a2c227c2e4ab25e2c2c68ad09d164334571251741447512f0ce429220f22a23349197e56c578c550428a2fc4bd1d276434938a23786b825d2f2e4938af05ca8a4ec8e94613a28c4ba824084348317e56c9d9610579462ac47825922b287913e172918cd1c4bd09dace60cb487117e49c978cd2542da2e5290d650848849c9189d28a16e9da4a08f12e3390a0b70d51d03382b0f628c9687128a0543c97a27c810850f4b8972164474ad1252840b72e4970f62ac5487d1462843787115a128af92725412a49c9d92d13a559290ee28c2c87915a5048e8aa0fa3a83398e5d4b1))
(br 153
(k 8 23 0x61452c26e48a7e604544d70816851d2c215652c41a822529194912725e4ec9193715e28a6687712f2e4628a30bf145214a88ab8de6856b0b588f24e4dcb197235c8109116726ea892324e3354b06b84894518a5faca28d611232da296a293750449c20c559725044f87115a52c952f43149482965c8a927e2748119a2fca0a3a27eba9235c42e6b593709d0a158ca885b0c29c85790627e2da2fd510b6514c09a326e8e83589ba962594109f09f33427d1d1062fca09562da4e49196114258c1cc9f0ea50457a766a84885b8ab08f0ce48c9e8a112e6a89d28a1aa9c97217a4a84a8b20e23a8a195a5882749119a314578b6a4e26e3149e92712a6a8bbae652c49d3b13e8285785e8b1102584a59772d60b74a4bea4e0b72e53b2442c4ad1753555b)
(k 7 26 0x15129a276514b2a720b72c49124a162b09790b956c9e97529619a9485ad6327a4184dc9489f19ab19751392c43bb365044e49e95e1d43350504283da8ab187d1625846a93d2fc3346aa861773358d0a18d54e52716305f94149cb75c44dd0d0308b12dcad)))
(br 73
(k 5 15 0x1270e64942b8950fa31c578228c919a414508572ac21c6696e1425887b2fc4f93b)
(br 142
(k 5 13 0x489721466b94319223c5c58519a2c46a8a192e2c656933)
(br 145
(k 8 22 0x1422bc4acad97a19a5692718e5cc8282ba862044f82f449d4327a4a48307b2fc285ab2e66bc2fd9d086a8a285372ee5c4b90419024349389d1f42b4870ad9063349588724e5b8b10162c58cd0d54352b2e66bca399d12b50cb897724e4f4b90c5ab617762ccd17227a41863b3a122584244b943456daf0c950cb885e9632e22545095a13d2969f90d0870d61c4de93a356b189c89d4cc2f48295e9385fccd0e62c45159f32229aa189d2ea958a28ada9617ac893d24a28456cb72ea0af5143da0a1426aaf25f9561630f61d4832ea52cbb82f4af2fc6e4c90075fc49d433565cc6685ea0a21cc50165752bc8688120a2f43d94b17e49c49cad12b27c588871dc11a519431622b46484aaea62d3b)
(k 7 23 0x2c617e1ae2fcb915e27c545692f416ea69465d4b881acb93545152914d4bc10aa6871334514970bf0bd10228cb8a964a449d452ea2bc6689723c2fc25cd525435cada8209117e254bd16b0de339620833543688125e504588c714d35ca194228e65493857ab66482dc6b94662c25d430e6284ba9411929d84889721a35cad))))))))))))))
(br 168
(k 1 0 0x0)
(br 142
(k 1 0 0x0)
(br 84
(k 1 0 0x0)
(br 112
(br 135
(br 134
(br 139
(br 106
(k 7 21 0xc3056ac6a58aba8e3341629897610a50cd316932c5e5810975dc34d6f0aba625bc4098d30252d3b17556c276ab898a8e6786195b2de979530a594730cab8ad14b58cc99731722c45095b28654d3f18549c4d4a18b494b2da20c699912ce4ec5896133254d654ac2a658d4709753cba8b5a5e59c66867a6a2b69f8c34b426a5acbf15333c20ccb13f34c52cc31534bd29)
(k 8 23 0x5ac4194717633d650b156c9f8cd2ce52c5944b93f19e4c4c193b08f50c27e4788154cb784788156d2f05d8c62524989491617e2982c4bb20c24caf13134c594c305f92a275490b5aca2046494755c524949ae0952fd7d17260817e29cc14bcad94f15a13a498c92c65b49595d2625f4a38b5aae4d5a505fa62c284bcab9270a620ca189d304ae8c3314314979690bb4fc33c49ab64c4a794730a4d52d097849a96b2852d731491315953b13e57d750d718c2e4d309dacaab83ab0a08519a55c934fc2546698a2ea595791491a64185bc679812da52d3b25ec18b095d296a382ca9492d2ba9798f2fa4c42e89319a51c584bf1626189395d097a4e194ab98356c9d97d1922fc60d4719a10ac289398a52c4bd8127ea184993f2862966194925251c33d834d4cb))
(br 151
(br 105
(k 8 27 0x2da6546a84a8af14e55c4393f0bd2ed8f2862ae5953b1491652046a94d28655d2706a93f63c63cc115a968408618b941d5d0d502546194910e2e4a717eaa8911424a4811162ec254bd0bd2bc2546d2c257456b020c32de4a8ad1073557518f2522e9310b112a17e604b69295243055b149276368d79722deca84086f2ae27cd50a192a988b6aa625a276ad9954fc29c5897627e584ad09dab654cb88c32c255ca1881174205790bb2b65ead605694e3049f8912545088b0da24e5784d97a35e4f8bb32455cb6810a43aa6584ab8af1862eabc89b15a3244787b1332f455577292c08cb18135c35456976176a68bbb2a4c535)
(br 97
(br 148
(k 7 19 0xba8609aa5b4678870ce31a9394d2922fc628b496530e4ecc09492ea83854c5d5492c23156b29a2053f1475745785244097a9683045f9022c45ac9532c12e11a6090a57441c551492f49689d149594af883aea2d6958af23c0952baba8cb29c558bb15e2fc33875067314c9)
(k 8 36 0x3325a40bb5a4812d65dd2717e3549a9870c146c6489398f5345a57512729aae860a5a14b29c93a7616b57531149049d695248f2ce54c5d8254c15b49a85dd494b4534d529614b5dd8b065852da119a2092e5242e44b97619c53a7e1aa32c525a5316334cf13f0bd1053117b27eae816d6d2ca1cc4c57b0c15dcaea0e13e29c29ccb3142da4394919e2445e8cb18219d1b51c0974d42392b2e660c4f81f2d6654d50aa21c4d9a720e35ca38b6b16182bb8b115e59cb89650d528e8d89d13f0b6a6aa98b6a8e338bb8af8c1354baa9a09b554c089110e32c4486b17e3342e8b1192314510811ae29d3b14d2969383154d2aa2ec588cd13ab085d54d5741824a8ab1762745786717a6c463d4d2c2594ae8c94c579))
(br 153
(br 154
(k 7 18 0x1692da9f85c96d5ccbd86a98159c605652ea30259c3348733665c42abe0bfb0e439670d525ca38b4a5aa9812aaa99ed2857caab02274679ae1532e635d6d6bc0952b4cf17627593147065a8e67aee12a25cbb85f94e35c4d8b3a3619e5dc538bb177354b3a7e0f6354488c517a2844e8431362155f28e4485dccf5245dd4b)
(k 8 29 0x6e17c331124fccd93e34a5584303725c359530971563993b08118c22c4b48128649c4494b21c2d2429362ca1947b1830f626c3045e8d52049684086f1824b4ab63c06f32e31b1e182938b486351cd284384616d51c330b911a2f44da5a1ccbb09513a61c9386711646c32cc11362da29cb90f641c58840a761aa43896176342254812bc2ec5596f05c9aa305a10aa302bc850b4a28e5dc9d19a2c49d8ad33c32c40841d6d51c93aba0975b4b088127652c579812ba524428ba14913ac792d14949cbc93b31420edc9495d46643058108d99e41c254c12865757524e5b4cb84d27e0ea578cd17a1965d88398a648136838c1324d7))
(k 8 25 0x9f04e99629a568838f6678470ad19c2bc972963145e84b8de17a4792709d16217a6496b26a6b85d85d95a1ec6b8a121c49d3b0851b74fc5d8cd2ea26a4e84eb4a2d651cc118333a55cb796129ad889494726a46ca48b58f613a60a5a1ae41d5d08f0cd1ccaf0a72ba648254b289f94e1832b4d73269a85fd3f58433d671792044fc972ae3245c95d16952c61d292de11683842969524ad84d8812f260b020c9594ad9b10ba55ca69751572b46aa76a989698f12718224e5744d96720e524ba94b19eb5aca192c095515b0c949c32c7b10e2fca690225a302678ba31e3469394d4ec1654ec7330219e649552ce1629388518a3542049f13124e5dade1222fc3043c97629c3054920e11e3386598a2744589b16f33d471814d543))))
(br 148
(br 131
(k 8 25 0x18ad29b705fa8e4c499aba1ac5881d4c3524b295505fac6554c393f30264c61a760bf4ed270b495d51cb7b062eaad85749fac649c989ad2e614eba96f2b6a68555332ca5cc419753266043d9272b63c812cc31932c4b49552ce5bcc194757c2c4d719117e578524b113e2845c86b0f25846a8bf2b62b464d3b2d64c4af887186534b495d33c18651c57acea785d45894d34a1ccb7ad65dcc19552b649c2c53334c10a5393f0ae9812c29f9555d44ccd70585812fd3b09d92a2eab496110e354b595d33ca681264aaeaa48c0a9e1635a5470932c553)
(br 106
(k 8 21 0x26a6583892653c585730772545859d05fa8ea68baaa62ee3796713b34c4fc5cccb33c17a3d8d321c5d419eb392e126428c50932c4af84b9960cb4d54b09f49c2fd8909710e49ca794b1bc2fc584cb51c5eb4e1965d85387715f4fca595b0ab17733d4d1756242c56117a12e478bb64c14e5853b09354c27626a99aea116b09910de4accf17a49c52cbb5fc5d4438c094e25c938aaa762b6c185fa9e59c2fd4718a57c2c4939561a624c938b12ec54c6987b10e29a3995b17a20c4b8a70d32ecaf91e13e27649a960954eca39bb09f52ccf8b190660c69996b5817c950a694b2a621c4192b29cc1ad60bd5ac6319e4b452cc109551c01594e4a8c55ac4b8870aa4b41f8671966249f17612a558304952d6bf843ac21a525c678a71756042543a8ae12e4992717a3145587f2fcc3)
(k 8 19 0x17613e2acc50a72c4ad8d32da12e5bca38499765fcc98b1a4e28e52da50a72bc53cd70de28e2fc871475742ba5f8d715e5d4ab5343055f0229351765249f89527c24c9393f0a693e574b0a8e14ebfa9619c28ec18ee0b5a764faea0ce578459ae15e126b587329a4b824d6b13128eb093f2fc2fca39273223144b83392a5599629a12a5392d14b49c338d70ca0955ac9a8a5a4e51c6b83a92e0cab08b132c1acc510e6181966192a29a498792a6614438d32c21969a9652561629984ac952fccf)))
(br 174
(k 1 0 0x0)
(br 154
(br 141
(k 7 25 0x21cbf2ee2ee142b68cb1472fc5e9713346b812a5f8c315eb48bb2e25d4ca98b2da1ecb595f19ab38a388758c58d4918150cab855cc5ad25dcb3aca2c45dc28e61a7e524b295752c2ee17e3694351cba87b19e35c59d932e655ca48b153452d31)
(br 106
(k 8 20 0x2c619aa18a99694b451c215752a625cb69ad29e59d570792ea2fd4b069ad2c08a386697555c51d4b142bb83c85da5a53c4585f8ce59c479c76c42ce61a7e16d5a4bd99327e6946997f25a604ba8b2852b084b9b10a5ad25845d9830a4588cd19e4fc229961772fc558a72aa57c4fd471a32da2d65a4a72fe154c31750792eaa595532c4fcb68baad25d851ccb14e2144089f1a630d610ad09daeaa99471962c4cf5e413e2f5532aa2ac2a65fafe2da2ea5dcdb96d30e5f93b2e612e9f98319a67833abe045ace678bf50ca584eca73065dca59962eca3a6627e14e2fd4b06d12ea39872622eca7861ac66f430c5d94f6942fd6716733c60d570bb34d4d)
(k 7 30 0xa389f0f66ec9f9771ae6b4bc9810baa9a57d4b19a0b697951cb9a9a14e9f8d30e62ec52d93147306c68b5aaa2d6d698125a66c17cc316313eba8a38c357c554cd29227e51d610b9aeeab89d9312fe57cb08b1306b28c1a86658698ab67c157605430921749593f29a5e46699e13f32ca3a662ee60567)))
(br 192
(k 5 19 0x33cd55d448aaa584c48c90c93346298531a5e4b296f28655c9596b)
(br 150
(k 6 22 0xb18a70d517e32c6b9620e21549f0bf2ac578c31221aa5c825cd51e4284811653045946505f9aa5e8ba93a61453ca198a0bf25d550d52eab68cd)
(br 149
(k 4 9 0x29a938d30c1634354c31ae4fc6796f)
(br 176
(k 6 24 0x17ecb94b18632cab8c91aa134479472d613eaa8c994b18651cc4a7e54c5ac52d0728e5f4aa87b1922ac4b8d71863184289f1a12b461b1a10aa48c18bf5341d5910bf2ca5f45789d0ca1d452d551929389998a15a66881)
(k 8 30 0x18f30a26c539935340c63556f5c4d6867a6623d750adaea558db95e34c5c4d718605fa9a34c6188f1ae2bc5bc97326334558755d4d284a9925f57917a0c2a9a6b4998d32be53cb597d2e2ba93e51c11e5ac368d33541964a88613e2eeba8aa19a5e8a38ab68c5d4318ca1471566a9162e2c6883b4220e30464d4d1bc5d47505fa9a55c5895f38a6e43289d17a334d0b0acc85d56f32635499aca19612a30c4f0d718c4789f16b29662cdc9a12ca64c39933186704bf0bf3346990a1a141d3f4c4628a58b292a6946b8d32fe2c66a95b2de93824c99a96634b295b30612aba8cf14d2ae61ca198319ea38a5916116558baa7e2055505d49319a51c6788f28630d072de314b594d52441d53))))))))))
(br 154
(br 109
(k 7 20 0x5e82b5250f6173494852ce19321457ac29f8730ee15324a9f89f15e4b899afa24a634b0a9a30c1cc0ab54d250ca2e4853140c519c9711e658cc856a9a554a38af14234c5c97134a21c6194917a96847a2e13f54c4d98732623c5789f97234c3d8c322e25492a7210a16317ab69791a630c5f8c9112694c689529a92b0a0ee2965788b22e1fc4b879122324508710cb2accf)
(br 94
(br 106
(br 86
(k 5 13 0x498710d32548995f25e45c3786993e20c224a71560a22c4bb)
(k 8 28 0x2962d6b496d24a1a49713e23c2a86709da963d9872362ee97854c4b98b2fa9f9770aa46c3cb022d415c4982b9333163d88f0c31261e42056913e144970c989789f604850f24948907b1544946d08946c214b52fc1ec4b8504a72143687324a5c833e19cbf21419c9718160c458428aa1b45a86293a2c4ab0ab14e2e44586d10624c9293325e6ac8d89d694162254c593325e17c2549733e5f81ec95204634368833264484b8410be67c279830ce20c9d09d14e628c0956cc8538b694b2fd1302d2448448b192e21d3f30c4fc930411ec2882f8b21121ec8329cbb91b0da4cc3c8b5162668274a58bf10a62c9f98646c3688b106164dd92f1b72e44f8b506d2c42fc9333e17e89842a5217eb28bda3e9884484398a2e45f9a510236e4f8b516244d2d02245a80b52f22e5fcab94b2a647c9490a9f94d29c9886d12653c3c91b13e2c4bb095116694418bb16a4c4d3))
(br 141
(k 6 17 0x16555c5b49f9812ca17669943162b38b3a9611e899771533026b86c4a494b5a4a6a5e4c427c55ca593f23d5f16710a2ec338d70bb5946698617e10a448a5a7e3341a6478c52865d91311329547)
(k 8 28 0xa3956c596525a29c698b929a045b3251c998c30a992e44c6697d13e0ae5f93358cc38af5dc5d8d30e216717ec099928628623c49a2615662cc297317624cdf9b528211ec39a114e2bc3d8dc9ae55d531a614b25ec09991162c44f84297e5c8186aeace6a4cc97315e35c5d94b4a454cafa669f8bc9992ae554698ab1764bcb68cd2fa654d0967292a6a4a17728ed8ad217252d310bc97e5b4a592f1632ae4bcb691709a27c538952762bd3f0bf2c65fc9496d2762bd6909797e89827d5334c14e2acbf17d2beb385fa5244c8b94b0ca3d8cf8928952bea689725a20c898a695e45c60d5725ebb85d895252528a39294c40972ad2f262c5825d4714a4ec34c930de276578a3a2e12eab89b0b127c5391f2e4534979431332e457c9329629e1725a4c18d34bcb18c19673024cd7725a302a19132caa98a9aae2529d894a2e6b95a13f54c9d)))
(br 139
(k 8 27 0x13a0cb6744fc952c62249c96d10e29433c22cb10552fc1ccd30b1294594b514321cad04ecbf1eccd09531428656947116314b68d32ec62c4e9866a85f89507b334658c91262c6618334ad2944194915e17e4f85684a97eba86a98a2ce92afa2be16d1cd4b09d55cc086199a50ca4a5e18a2545b52f2fa4084fcb51770d52fc678672e64fcad09f8b119e6a82b4cf29e4fcb187b30225c3793e24450af211e6b8af19213a6286599a09f1066a9761ae494930ad13a698928d513a408da196102a397526217d32c9d2d22555d0bb10617634caf95a32c196b68cf4944955d13a30c6297217e33e59d6930a16751c579752566793f2924bd2d09f849aea30c67a4a354b28a3ad20aea4abba962eeb38bba5a11e958bb94b53c354b1a6229e5d57f12552529)
(br 79
(br 86
(k 8 23 0x154b129659c0da4585712a23c3b95d0ab06e4286a9a65f842a5e0854cc87013ccb12a2aad21964b8458d325a4cc338ab10e20c5385f8f63984494713a34caf93b10e1b4c91360ae34ca98772ce4b44b87310e1fc8d94a28e1aa5fa6203a872054bf26215c2d49327257c3f8988b551c1ccab14a12e8f89d1065c86595e1a61fc418b395e05c6a85f8af0dc1cc5792e0e63584b8af52c4946ab1617e1cc4f0bf14150c288d521c574d28a1a9634c65a622722fd2d0af26c35425d2d2c428e19cd525a9d8a58498872d45894e6785f8a510e2bcc5)
(br 106
(k 8 28 0xcf4e44292530209ca661cc5597224c4783692a1dc42ada27214d254928cf17220424cb507b52c3c8da4b4604892625f81c45c97e51c4484a9060741686725e294498ab0a38da2fccb0a52d42248525c04d0620e414969082144408cb1b45a92d272224bf24a1e4988a51066989c93b2c258c9694b1564c4c087712e508928b925e294c503c97224c5888514a50c358891434c4a785891e1dc1e852d4732c534c52ec52c5d8cb26265c19ea58bb33e4bc988673024e5472ea25c629860ba99610ad288720c52c9692518a5f48d8b14cc20c4958323e4cc8d8c536ea98d285aa964981b4968f6398969560cf52cc304d34cc0aee08532c4a89719e1cc439671862d49d0428449a623c6595f07330c6852f33e116988c5266269750679864e49d176604a7)
(k 7 25 0x5582fc850ce8d9430b932c13634c4996d494b497505598a6582fd252ea22455b4a2bc2d4c311b4e4678b908324a32c7b1492728f85a9252ed4d0b1060d5d2821ec4196d1a62c48519636afa19e0572fc408ab172368e20bf214678731724b86594e1761a60b54bd472964e4488b90932ec648da2c4558979865f4448cb23c2ee97a5a09525c9792d26229c5287310e2143c8712ce34c52c8f16233c9d)))
(br 74
(br 101
(k 8 27 0x9715e6187b2ee594cd91b1161dc50867192204ba93a0431b409e4fc3b8670f62ee899333344092e1345dc5d15a1cc594bb94d266928998972bc2bd1b0af33cab08d8cf2ac6189d18a4986487b11e534508af14e224678c312e204b297e2c65882ba96266494a1a5e14a2fa4b8ad17e5c8b9963055a8e898832764fc6985c916106318b18de2262263b92612e8f85f8b90fe0f4c30ab23e46c4e84d0b618c1086b0b21fc498891061b45284995a66820c9711615c1ec590ee2748f0499a31061cc4e89d99e558c50f62b44b8ce09733c33a6627e11330d5f0c655cc187719e47c6293328e2f25acaa96528e52c3b92f18a1c4568cf1024cc4583d8ce4b85d4ab0c616c4988117e4bc108650ba0862c94b30234c4586695a4486694a539aa15a0cf2b45886318d29a5393f0ee294d50ad5f444d6d09713b29cd39472264c44990a12e628aa8c557529)
(br 98
(k 5 16 0xa712e04e94e2fcc33543382725dc4d92525ea695d2143a8c912e3685f96a2e4528af)
(br 82
(k 6 16 0x93042a980de369726a8568ba15c4081ccad1161e42e8af2ac4cd2f2ca19a64819c730ad24c6988b46c574b133c3d88f)
(br 103
(k 8 24 0x1a655c1dc338399264bc33457276136ab899a3e20c19c3789b21cb285fa5219a3f8a991b2bc24c46c7b15e1dc438712d41dc438ab1224bc6514d0b521c21c732e42acb10930722249d2b417e2e49323615c21c7b0d64e439806ea387b1065d4b391f266669562042e4d314d22c52c9c9621566181565687f10e668b1274d5023e9f8b11ecad05599a4e92f30a22c5a82e4ad2fc3c8c30ab12c30ca115e26c4092e0ad2fc4b84b86f126164308a11223244c4550f26692915e204354b109730c4955d07710e5a80912ad53334508b50f222c698811863258106a95a2752f29c2ae5a84987f12e0f65a88913310624cb909744c4bcaf0b515e24c872b43545f4a715a19c5c8af122224ae93a1aa1725745d54d10e2744895a525290b507b16a588c313b534ae86b116116498af1c45d)
(br 54
(k 7 30 0xc903995a1743f9330c2574b591f0ae3340874fcad2ae614a7977262498b90ce29a21c9c9651620b4b50b523c1264393116247caf14224a3a8a78960ad24c258790ea284630b526c54c7b1a332432e50c670d513c45851c034e42c619c2999a50cc993929e4a54d1721aa9887b11b0ce1cc9981b88622c852ac0d52ad474ec1aa22cad30a6f49d96926234c3f8b90ea32466867136448298b524a26c9792e5f89d)
(k 8 31 0x1ec0e41ecab3345a8999264a4478970ea2042966a85fa361aa04365c2f94e20c354ab06259c0a725d99142a384b8218f6be855b162a65a810ca747c1ec5523666807c10c4d08e1e44b9aa4496505f9aa949860558b48f666aa64a4beaba08546c9b01ec8f3342fd1b252648978c32c44bc419472ba46ca49a60965c846ca3871252a6829a6196a47c8f07b29c9d8ab2d25f4448ba03d8570571026e4b592f2ce1c4cf92e25215c1507b142af8afa762264498662c4193335446cb51221d4648b91161a6498ab0ce26c9d0ab13b0ab4941fccd07317415d311253247b28e0d52d69f92e1bc5d42b92612e24c5596a57c4189b2b412e4791f2664ec37887236224af))))))
(k 6 16 0x929ae24a58c998850ea5745a97e0ee4bc8d8b51362c5771a606d354cf0a715a4e86a8ad4b42946b85f95a3029798a07b1566b91e3062b53b))))))
(br 146
(br 109
(k 7 23 0x2a64fcb394734a554b292b29a172969330b911e9785e8e217a42847a720bd2caa9aba2ee628ae92d17a40847b022c212e978cd32c504499650e64e44194d0854cc969812ba55851d2d15ebe89c836ac25f4668c50b929517)
(br 139
(br 187
(k 7 15 0x282568bf27e3346a8568bf2ea524528c154c2056307d19a6189f9632ba30c94afa1292fc2b541256294bd17919e5bc958b10ad304529ae1864fd2f1411ae1269f86699e5cc978cb186304af0bf2b6574628cb25e2b46a9832da5952d)
(br 103
(k 6 19 0xb90b915a6a92928650412a3692d294a4856aba0714a5750948d6a8251c24d395b42e86ab0a20461943292ca869864aa630ca194925a978354a99750becf9b325a574a493f28624c648c31ae3e830cd5334608b1)
(k 8 25 0x2d4b18d52ea10eb29613524a45854732a4b452d6d0d719650c5e97d0d721c6997525e2c4968cd08f2bca519f14758c9c92d2da20cb98930af32c971412c64b4ad0b117613e698d762c56c478b11124bc4a8bf54c618498d79732ea5fc9692f173334cb9862c425c8b0bb1aa2c46d14a2b62aea3b162baa184a8bd06d4bcae9750e262cd30bf0d32d4c58b10de294668931863d85c8c32bc2f46196114b2da4e5535e40fe3184a47f34cbc8d512e33421cbb0ca4b49c97331650cad12912914aa996331a30214ab18f62c41ec8535c34c6a94318665a7e2b62ba5785dac24b4b18d718634d2706197a5bc528b52c62864b4d718a34cc68b912a1725697d1961274b4499292a65d4c08c92fcc1)))
(br 94
(br 133
(k 6 21 0xae8979435349994114310aa485f0ad2245249f14356c4b499ada62c29225e6b92e33581149156618ad9772bc69852cd715a4bca5066a9a958698b11864acc118118a2c4a697618256ca198129a34cd5)
(br 151
(k 8 27 0x30615b51cd30d35b4b9897176504c986994a50cca94d0b949c534d712944c08b51c5797ebb8329822262ba939952da968a494d2ac2d69498619a35d8b1291550d35ac5d8b3a66db99b0ce2944a4650bb56c8983395650c2e52d16b5e466a7e0ab524698af11315d5b52932434c9f96f4ac13ea392d26644c318731160de6996b34a594d50c7ada55c64d4b30631e9995b3720cd14e188ab15b156db841d892f629c55a8e2da5d98714a60cb99570b96744a4ad95736661cc1b5a296c994d57420e34cc1aba57cab9863124ccb797333a61cd28c167c102b6b1615531664cbd96b2f24cc1eadaca816b62cb38a715e64d995b4b78cca66174c49ad1625352d14d04b97e8384b94a61c578d30e62d65d95b162214aeaca52553)
(br 150
(k 1 0 0x0)
(br 210
(k 6 22 0xa59571295bc399ad2b6296a68b519a5cc51c5f94d52452c2aca999d226324bf10624c3d8d730eae8bbb1632e578d31074cc56cbb18f0c16656d15b2925356717b2ae58cb99ad2de1ec99b0249c2fd2b)
(br 216
(k 7 32 0x23db73229489341cc394b1aa2ec44973182a395529a2c4b69570a39734a4be8ae94e2baad8af18134c6b8bb1563543286aaaa5b45dc2cea3a8235c54cbf21428ec5a263565cd4d4fc5351b058cc314e62cc79ab30e22c5d94108b604588ab22664c6087b2369497f2e635cab96d60c51d6f24e1071a6a38adaa63049fa6650c5dca9a5617666979)
(br 93
(k 6 17 0x4f82fe9490a354478af9292668990e302bc8c08e227e6092b0a5334575830c11ae2bc4495713e334b3aa649ca68b1)
(br 169
(k 7 26 0x33a524b188b5dcab99f2b627e58cb2a8e5f88514144c2fd951821572fc7b14a1415dcab09497eb384294e62c1a6ae9072ca59cc98a71562946095729a52d6d1620b5aba44cdd92e2246092b2865cca494d31e684be9652ae5e4c30a533456ca593318250caf1492862c4998aea96214d7)
(k 8 38 0x27e030d0751c4b87b36a294872fe6ecc797b0c359cce90a3558119264c58c58c4b852d470ca1e449a7e1cca08671aa6185385ecc32e6644a5a8e2ce5749333ac089f9620b134c6d0871ec58d1b14b304528b1aaa06d2fd5b226147226554c32ac282354d31821ecb99932aa25ca5b1e948c08b5a7e59ccb8c91aaab8a59ae28eb79270bf1aea18a5af213f27c539733765bc4b9a714a554898c12962c4558d54cc57461aca1869588d9b72de28ea597325634cb694332a49d4d11b33430c46c569792b650cbf1724ccaf0cc858b1229d5d1631a664c53ace1072fcc98ce354b787b11261c5295b18235c8d95724e17e998cd11650d83028ec0986949652ae22cb192b1625345785394113e22d4b0e660cbc92719a50c6a95b2de4cd5f))))))))
(br 102
(k 4 7 0x21633c4cc4b24e5bc6491b)
(k 8 29 0xbb9411632962ecb98b91565dcaf9531864cc6b5550a52146146496a2a64085687d0f206d20e2b52f12e4397732259c6dc952f2324b1861a96ccada0698c3605415f4a4825c94b32a6814aa9b1234ca18c32ee36e15a1fc7d15e2ec58d4d19e34d290d30a5a52a692a0d2be82ed2919e34c4797d1963689485aada188ab5745b53909f2960e627e29c9f4bcab8a5aa60d34bd4d16d0daa0897b1616b27d630d70c34bcabaee1414bcbb93327258c6a85f8ee8585dc772c42fc3544f8ab10226c7709334ca58ae9622c65c8559920e64789994929a13eb194129c2fd5705692642c58881156304af0cf1993245887b061304479392946192a13e93a5618d33265457a9a3545683f8998c36dc52ccb2369f84fb161266b9752722ec13e4cc4cd2f4fc2e8af9ae2364acc3216675810b949c8998a021cbb9aa60c569912eacc9610a5624e098535a50c25d491621ccd296f272314b293e5f4a691324e58d2d)))))
(br 150
(br 141
(k 5 17 0x5e96314944c2ad4f14955c54d7719630ca185da8e25e354658bf13c308cd1124c467939)
(br 109
(k 5 18 0x13f08f4bc5092e53c3d96b2fa54cc38a99632faa395d27211e4bd0b16129a408569722a6b3887)
(br 139
(k 7 21 0x5a8499292fccc97110e1a62b40ad27c508c55ac34d572c65f85d8de15a52855c5697f11e2fcb122c28e4f8f227233d671866a8a98b157420c2c4d317242c2952927e1aa4e8588f2524498c318a65805729cd516b314499770b08825097e2bc284cb0d6274529022d651c5d8d32ba5246b97a17a1022ee5ad5d2926989daca56c27eb09a32765bc608b154c628d08b49aa304c34bc18c5d8319852ba5249c97719ea989318a30ccd)
(k 8 31 0x33c17604ba6617661ada57456811eae8af0f6b69a69784b9824c43554f2769f943097a7e9c8b6996276574a78bb14e594ad883262a6862d2f5242b5630e6694b78684bf49c9f02b69fa722b44bccb07a694b793e1cc938d727418250ca492f27c578cb1ae1e4c50574a9a8e59ca194913f58c399a52de2ec51d3127cbb8d52ae35d0b04bcb519617e6288f1b73543c88315d34c439a52de2169c87324e4f8ee44c3262c54d2562bc64430d133044a583053a9a5f844cd71e429253828e5dcc193f554c315e534699822245a5650aa1d42e8b593f35c0de6b88f1765285b54722614a6985d2b4628568972fc28e5f8c312e194628529ae5ca5e11617255ca191f0bf42c55933106a98a713f2766185f9021bc30c30d5330650d470b12ec1865c8892ca304a194d1a65bc3993b14e97839a5627e898b2a4e6a97a13f14e2c4379aa614418af136294cd))))
(br 139
(k 1 0 0x0)
(br 98
(k 7 36 0x4ec0ce6043c87f2c653c63d3b342614b591b30c45a7e44c4bc7310624c3324fc3697a948a3b3a0da568504bd5f452ccb12925eba8be85597a999270b8a9a9c8a506097e1b4378a115a274528b910622d2b1812a644c939766a8af1ae524ae8db)
(br 133
(k 5 25 0x25c2d4558931774ac999610ba5f88113a2942fca10c333c255393546d89b15e5d4ae8cb18235ca489f)
(br 174
(k 2 2 0x51cbd)
(br 186
(k 6 26 0x14b4a4a1865ac655cb894f5340d552c8d95f3365ed4d25e34cc98b6a526e4c59132c655cc0a822ee4595b2664c44a4b18c31a656c9998115b5f53b06dd292666a96a5253f)
(br 86
(k 6 15 0x5f8a189da565f4b284512b34c978658de2ec27e5d93b12b34cbd0cf04f926a096523e29664cc0a5228e4acd30bd2ec97aa619e25c658ab22621cb28cd1765285d3542bcdb)
(br 109
(k 1 1 0x12f)
(br 82
(k 5 15 0x13e29a678cd1761ec478bd4ac4d8af1960a595b2664bc9c93e44c6691f3545ea7e604a48d7)
(k 8 34 0x4fca088da5625613e0a74acc30ee1cc4b84e9562ece0883ae22564cc3c95320e25c5588911e2548b09f133234b94bc25e6359951c4ac9330a31a18f634a3a7ea099d16231a59d7d13f10260cb38632b65f48f96f24e4cc3988b10625e5585fa8217e25893b5a20e3784596227e1869797217e699a10c324c4bd2b12b296b589f9765e85f851ca99670e658cc191f30cb592b1265e87916a33c5d8b13342a641c5897a23410a8397e6b4b086f0bd2e52912f29e0bb0a593e5f861ac6948a98bd12a22d2f28613e6989799a1a69ca7e20c17e5e92f1062ad3b057ca7254948b52761e43395719a2ac3687713b2a64a43391f2ae29cbf1162a65d85f94b684978d090295827c4792f4ac4482b97e51c4b97109741c2fd3b106334a109317725e55d2b15f51c3983692b4eccf5345dc9d9332fa5048f9312522844e836a72659aa0b7a5e5f4bd23625ea08cf27232d49)))))))))))))
(br 141
(br 134
(br 150
(k 7 27 0x1572c25d4cf0668439765844789d102678a304399ea79932ce1669398f2961025787b1270599761c4619aa60855cbf314174a3aee2442c2b28629821473056d0ba6b86795b1775a5750b699a1425d94b17a314568d74d52f2c628ea2931)
(br 130
(br 131
(k 6 25 0x2462ae2453d19e2ae17ea495b17223c6194f2d22664f89119a214b6b02266cc891a8e58429ea3a8a1232fc678b92da23c4f96563410aa98c929e28cbb9472d658461afe19269853d2735c49d5f0a69929f94b)
(br 107
(k 6 20 0x44820c97a8e6093509f30c4886d19218251c618af48c3a8518fa4fc214bb04686d534478a693e2746094f2c453c958a5996628a69355244d4b292b33c33213e93a9ab786053527e51cbb94f28a196938bf0fa2c53d)
(k 8 36 0xc102ed474fc4888f0b954cb095f12a1eccb971112304a694325628ea28a6b0653c6498d2ca58c08551c9f92a58451d4549c25430493a5ebc851d273222e4c697f2c21d45d92b16729ab69635bc1cc9386d1621f4468d52d25c4354bb12751d3d2fc4fc6098b29e1dc9388328a3244bc9d34c0da54c9596529e59cd29331675d4b198d0a9a7ea28afb022d2514a99814f410a5d9a54d4bf08734c51d8527c2fc2541dcaf49c2b86313e2ec6093f30cad861aee14d4bc699832da514a99490a5992ab852d2f2ecc385ec4fa4ea38bba6617e9a95b32c53431aa397626a2eccd27a5145154f05da9a514c1033a8e4f8598a113a648284b7aae5349e87330e27c7b09d08f2ec2669a957604a7858aee1663893d29a48c870c92fa1bc618932be584a692326a64ca194532ccf)))
(br 145
(k 8 26 0x4a9452665f81672fd3d0849395a6145245698a15aa78bf93d4fc28a5f96f093b464bc9f94d29e9e89308397edc8b7936196515612ee194319921072fc9f92f1622ae58caf9612dec687117256c2bc650bf5c4b309529a6a8978b096f2fc75027ab592a5e43a97f26650c4594f19612a2f97e166978772b618c3ca620cb2625f897a925149e95b30e5d85890720c19749cbd97f0f25bc535432ce5e4b88b4a7a614a98a993d11aa286aa9e5f97751c51c5fcb48952ce57cba893af25ac51c7326260449d631622e4bf10656c18a6495e20e4fcbd056c955d5711766180eab78a9b024a9451572ec6345d9aa12a3552f1452924f54733c15ec082e4659c70bb524a18d514966d810ee65cd98c333e62cb88cf2fca2865b0e56cb19774d460441c730852f40ca9ea4e10aa384d8bd2ec314c11332e41949a96210a1969a8cd98a1f44d94517e568156628831dc5c8ad28cd7)
(br 131
(k 1 0 0x0)
(br 164
(k 8 29 0x5949f88d33cb386a982d09bd12a3144bd811335d4ab860860535356304a7aae59c3f88f12660cc697129657cb7b5e50c0e65bcb89654bca38c14f4685531a149c0893025f8cf1a662c3a8a3142274399352969796d2de1ae938a3a7e17649c41966b4833c4da5e2ac19ea797e57c6488316650c9f933126c981aeb28a39aa9793d13a26a678c512f2544d4912e225eba893106324b5a9a0b48b698223451d3f2fc4e8594bf31451c951675ac6358114d3243249faea3029aa5e2de49c9f94b2a69e8209272863045998111e5589398625eaf84bcd50732bec099e4f8a3ab632a4d44d56516f4fc63c9aa660f64383d9661674f4c319e12a4d4a792755c5955f2b650c4995e29ab1945)
(br 151
(k 8 23 0x1650d71a660c9f96f13d55cb396d081256a693316729a6a9532b6c789e8712ce4fc5bd4b172204a995f2b6b58bb8ad09655ccf017a4ad99122b68d717660cada9a53c6685fa4e17e55d8d2a64cd47055c558a1045334cf2543a89f1652bc75d4f07d56c6052728e27ecc860afe648c097729e2b495899a8e29ec697f2b662852c9f9772d25bcd295329a989272ce4cca38c5102b08a582c24596914617cd714229634235d532fc6ab022a62be5fa6217e5785f9662c25b55713f62cc9855d335dc4fd67065aae59c4f8d71765c53d1792be584b38b6aea6945c9575343555b0a5b3219a679692a60bb5a53351d35)
(k 8 25 0x1965fc5fc4a9792ca6789eb16534b689eb062aea28a6ac61664fca994327a2246594d16551454d8351c26651d3f24c5a49fa962d635c55d532ca34d6706a4a3b466d4509751ae2e4cf18a2f4588832da32cc9847a9659c69aee1922da63ca9977176a39831661766794327a58cb288330c2ec50cad1aa64c99ab619255c26667a8eaf8a3850d3f2ec33cd73065dcb184fcbb4ccb285694757cad9a50e64f84a8cd2b6594478a313e30ca59670bb2fcaf)))))))
(br 94
(br 107
(k 8 21 0x12f49c9189398a24ea2a920b54bd6d060a925d85295a18a5c8a495344c49c3052f1c451496893a5eb289489eaa64fd4b0568c525e5fc89b022e4cc9712ca6349f94d5045152b06d0f608f2946087b27c588af0b12ac5bc9e94b1629f858a464b525051c919332fc5d8a2a961868984fade4ad252d22c48513d14d10a979872ca34abb8a494d59c17659d3f29611e4d92f0349565f8cf8de2964f89f8891c42953d1621562e84f93d2866048985d2b54707148c1cd3114b10a3d84294b16222c52852a8218c1996727a4cc2eca48854bc2147b0bb2bd570ab0571ec9189f30d35)
(br 95
(br 154
(k 7 25 0x8b0f258cad96115623c30c912cccd12f19a3d83d90a0b3334379292ca4cd2b0870cd514c91672b44989f861b0e8989f059cb590a8f897b0e2c6c586d0514c290a4486d51c9491369451c11e598cd27e978d517d27c214c303590a068a3aae6fc51d8d08524cd082930a504b2929306c082a6459674fc579571575345187b2c65154b0ad2ae27cb19451564ad311492ae918b69412264f525)
(k 8 26 0x14313d1291234f54749c51cb7a9e24eb296d14716f2d65b4c18c32aea6a3e4cc04f41c9188b0e61b4558b5162a391329661c64a4a1d44a54509124649cb18b2a8a23cb68c55fcb484286454730e57c5696727a2ccb7a5255cc989294548c9884f92960448ccd13d12541cc922628ea787354c14d5f5272ce29ab69252260da10751c6a97d2d26348516d2be6f4628b32266b4c6933116a09530a0a4a3556f192c09930ab2ae354a68af3341dc33810c9b0a65bcb389327aa382306e1362584d916172a786692730c2c2a396729a1249496b2d22cc9e9271622d44090e172494af48c252a6864494a826649ea4aa5a7e12a1692554d13f31a6aae2052d3f51d4114d47cb49652ae958a38a3a4e968398a9ad249cc98a3a7e02c8912cc899334fc969932b663c3a99a1124287b26227a2443a87b48c48ca695a5fc3352b0c53252f))
(k 7 25 0x2ec4388515aa389ea6a5042157711649c57a3e28c9f0256698de1ec5194b08f12a4395e2ee6a85d86751c428a4a4e9781bc2cd352864fc478a327c56abe24c55825e1cc52d472cc9a88547c5d98613d2ed2306717666859a4a27a30ca294714752cb38cd12748d0703da4e354a38a487b1464393530648c9791310a41cc508f18649c9f8ad18a5c4958ab25a48c9a92f0b347cb9)))
(br 89
(br 103
(br 131
(k 7 31 0x9ec399331e65cbc94b1815bcb596923e5845caa6594af8cb1395043354d13d5dc54d25414c58af94d2d6664c28cd5144f427ac09692fa26ccc95728aa994d2822d52314f2b44144153d5b4255311814a45158d04f96f1cc51cad2d21d4ba99b28a64ca794b1296343093114948cd5)
(br 163
(br 106
(br 51
(k 7 21 0x24a24aaba820d3266b695328a2e45ad492269a8a4ad20e64e466a5e0fa50436aca2929685b4cd4ac5054f0cd0cd226226a9a6a19aa299109d4a43351f2561f58512f27e57cb78731265ac95945186a68a69692ae594a99454f454d2311f19a82838866a5e4148989ab0226a39895a664f577)
(k 8 26 0x1290ad8da226afa6a0da3e856b225a44089d0cd5144d44106d4b43354d01313f665051812ee514a689a95a4b56529e1b34bc4b59f20a34c6195f4ac14a6684f96219a5a85da9a53c5b52d13aa480b45da925945694519a55d3d0b68fa334388530ba25e9c89c8bb534a28a494b25227d3d12f1769685d9292b46cc0e63685899a1245c8791420b2528a58ca4a56d26610427d4508b174698a5a9a28a9689327a5dc61a6a43819a9a96f0ba2d43a85f25625457c930b60be4eb661fccd873156252619230734cca78c092529e24a5694554c4e43a96f24a53c95a5a3029e82c8b529a4a4328bb14a4ac2d8511392045c88925a0ea2e89d52447))
(br 130
(k 7 15 0x4f94128a1741b94a9a96f1251d41cc950bb18b334b78438e65945855304fa7ea494f0bb5a43354523c16f23d6d19d4d4bb94f30211f4bc9a97719ca285dc8f162929236842a62549e89d07334ca691e5145f5a109e9c852c8f272334c887323e51491847a6a5ac1cd4157c27533)
(br 145
(k 3 6 0xb88bf25e534c2949)
(br 164
(k 5 20 0x26a091624af95b30a4acab837334699a326625e2d55308a26a4f85da522c4b2847a4a13533541)
(k 8 29 0x668438b28cd19cad2de204c289d08e66c95866a5e19a6185d0a095a19ca785f172614cd86919627c949650952c253cc292b25259423aa65bc4fcc89652fa19c9e8a088f19a32cd08a593e19d3516a2c29489a96226aa9a4a09514a5bc3394f2c25043b96504a6449492b19656a5e25e6044999b30a54c5d13527a4a4b796529e5c4b0b3a5a419a0a25689f2a69a93d35e53d39065a5e16a9494f2722c4b2a9a2746d0c30c352cb48cb06744cbd96f1356043354531266cc886053f504a7abe24a27aa9836855d252b42ac3a845162144cd0b154c2b4931729a94f0b519aa283346729e958194cd16a27c1386f2ca66c499452de28a948811dc1866698b274658e2056a72b692b4b45349686f4ab953334ce9a52f25f4a696913e4f43354b0b54b458a6a1862d55f29e12aa089690e26ab285aa8a4a44116d08995a9294519a50533)))))
(br 171
(k 7 28 0x5b419c952b4c89b72965e4b793d34a66ca985f172614b28cb0c68b69769a98b2f24ccdb9a92de52c9895312f66c9e8c33542c54905c4ad4d47513551426a254a995a66cb50bb49447c97a9e0cd5c42d58d48c49419d351335c44d52d12548ca294f24415b26a4a96129e29aa499119b51456d23334b289aa4a32cc90bb06199a23e6aa6a6449996f24a52d2b)
(k 8 25 0x2a627a9f98d12d27a1924e4658b24c45ad3f4bc4f4ad12d594325250d5066a9e2ed051924b54d13d11e4b45a96d24a40945092abe535c513924c254928d519a24a49b2204b4b68915259b28a324bb4a43342e55f15f52c4c49fa9a27ead945066a3e09e164d51a69c8a4aca272498339861a64fd530ad29a47c989452b625e179653241aa4143dada3249894516a4b49f0bb4a5350ad122918498ad135354cd8752d631a57cbd9332d25843e9b73364a48290e192928b5a7a4b42d658487514b2897ab632ea588294d53c4fc9791f31234c949653229589e89fa964f89794d25ab789a8cb22619a494569b728a3549691f21c3994154d77))))
(br 131
(k 7 23 0xc69c965326504948a523e5b4a589d14713e6a96f19a27a414c996f16a5949499b4cc335270afa72a28494bf1921814cc6a94124a0952fc43a7a27a9894548c6cc3f8370e658d4706697e3c9770cd53c24c7714a2528f84949323c18a4153d2725342bd2527c27c3f8c617e51c6a92912947c9888292628e92986a98928bf29e6984e5051795b4a6861a7a4c4a289e91f49c99828e9e97529253ca68c231469a520c927264c459312fd6f1473353f)
(br 95
(br 147
(k 7 22 0x53c951ab296a3898abe0c34158112511ebc84aad212551d451ab3029484aa3e20a28e9eab62828981dd5b4bc17634caba8e58c1ed2307b4e4b88751294b45f49113d139354c316229a4a56507b22666827a8228e9286699232a57ca08c92ca4948f123515490d519a165504b38b12c655c6492a584b49812964e464cad16517151c712622caa2866a924b52b)
(br 143
(k 8 28 0x4d42a63392a1bc968c113512a5158704a86a905176438cd19323d491822b4255532965bc4d4af25629a255571574c496a5e13e2ae5349526667c9892d2964f4a98af0de5149582e4fc19a22c949050cd0f23992a4b43f9560c5255410d51dc12a3548756c5ac9586a89c9562c4c387507323d352fa2ce948978f626a10e6a93e25e26a5a90225e64866a0a38827cd512f1ecb193f11e1d81ccd50ae1dc2accd296156ad84a95a13e0781ccb192a1184f8761aa1aa2d53527a414648a5942244254ad056adaa289aabe15a6290e1aa254568b529660a8e19a19a25a3a89f354588c90292441cc2e98a16c578668af414c3)
(br 159
(br 163
(k 8 28 0xa086d2b49992b2ce584b789b3125c4c29ab0be15a0ad2722ec34c951269a8b215a949912566acd509aab61dcb086730a2044d895314518c116a1266ad4d2920bb5b42accd14682841433ada15cb094b302634478c115a4a47d06f2a62acab86691e2d49489493524ca2a7a16f3323226697d1a6a094d27a167604b7a5220a588a0aa61269c83695367c54c81094ada9a8a08ad5152517928a20a5149b48c16c4141b4d55b4087254588a116ab69354942d54d13d19c4f4c515a0ee5194527c0fa4f4d513e19c5885a99a244c3)
(k 8 29 0x1760c91356352f30a58456d712f24aca498955cbe9450e3a5e5ac89956504505250cd272a682dadaa662d4be98918a44ca49250fa4acc69392b65355f1331765344994529e8282e29795f2c20f6b690e0dc25e4393617c4d46a8c51dca494d29e304a292520a0f6b396b356122ad92b61c59d29069ace2ce3393e0ae1920fe59d391644f9413226ac9592930c29ec68c516a2aea68751924149c9ab3162ae9994548c54ca494113e494a6a9619248d6f))
(k 7 17 0xb38ad96f5ac1bcbb129714d98b68b6a7a54cb78c5296335470bb1a654da10629972de52d9331a5044f55b324604a0a46342ab85d8a4ada334448b112211e4a9231921e462a9a0b4a9ab69394ac2b69e8c928e314898a7a9a568b49471531dc6183c8bb14d15a6a8ce0e63f815a4f48761d1314b2669686a94131461c3d8c32264cccd181102578b6933316ab8d195748c2ecc699315e52c51d3918a3244fab69a8ad93d15754d31))))
(k 8 23 0xa38bb05d8de5245896d1a6127534535491634154714a5d49c8a3a5e28ea986192713d2ec773540ee97a5a0a0a4e8292f0ce4e4ba8b11272ec8f0c91ec1026a92d30e5d43c90532c14a2041e8952626a9272721cc628a9a82524388c90722444148f0f64384e84e9aa58c9c8bb25a21c64a8a1754e42d4b390511e4f448889142314bb186186bb89c93a9a8254d30b115c439272b430c414b6a7e27e6595329220a1dc61927172254628c159c0ba9ca5a12a928bb92733430c668d355c4bc66cbb92732cad09f0c32ae9a92758c30c5ad2725e4cc37a5605290e1bd2f12d0ce568c124a5d84d49e949149414c28a219c5a9452de4952309f98648cb2882a564a4968ad24caf))))
(br 145
(k 4 11 0xb393d60443a5e5f94519658cbb987)
(br 149
(br 79
(k 8 31 0x9c94b0b488face52d4d3542c4a699e5bc4d5633020891769aa8a5049886a96f5dc4bc6198a18a5785a94535c59ca294b3029f85f8a498a9382725fa7e49ca499d1122be4fd4d06b0afada9499e16d252c696224e579530d730219c3c8a34d5250584bf0e628ca58b116a69c525871725145dada11ab295313a2da9796326a13ab48c32ee182578afa4e1023049f8182698a3292b689ab3aa38b68de6b82c29f8d551cb287b18a30cbb9412c62ecb39272722247d1920c135c4a8b11723145e4bb1922bc939392945a451c9325e5cca98830e62beb197b28a30c35ca305d90a3f86ba962a624e5d91f1a620c47c9502724c3f8c330434c4985c912338d292f2d228c4a94a176578bb8f624e9f84d94b33c59539535050bb14d52d2d)
(k 8 28 0xb691e2bc428c92ce11a1d4b288290a2d4498a7a5e5f8379361761bcad0ab093286678ad2a6146979a32724d4989633541832a66797314627456ada4fd45010c9b126678a3a5e5148f8811922bd9112f5fc54c5f92f1465c83d89331433ca3b2e28e29e979450ab47c4d88e25e23cb38ae20c51c24c6715654ccb87b2ce58c56a4a09333d2d15761c23c23cab87b296679632661ccb385a97e3145182fcab2961ed3f16526a64c9f8296b6a0aa69314bc33c7d15325e5684bd731bc1ed2d35c19a2866b86327e6792f0de28e1ed332c618a324a312f19e578558e624c8f8835dc1dc524a29532724a4b293513949454c4155707b4bc9ca9a14d51ccd10518b24cc10cd4c4bf14a0c25b452d3524a294a283b8d528a568c91475341859313514124c4d54326630ccd2726792a1830a69652ac468cd5acd9882a8e4c46097e29527))
(br 154
(br 79
(br 107
(k 6 17 0x528b0a7e11e2b45a85f129275471472144bc9fa9a24a4159b14b1cc4f456861a96144cf09cada5d52d13929aa289292f27e1c4568cf2664b4cd88516abb85694d2c62bc5f88925ad284fd8150c33d31)
(k 8 27 0xbb4fc2ec69843b162749483b8e624a618b692650c2b4671654f452d0551c4b47b02d8c315617699ada2442799620ad286785341e46593914d23c94ada5f434cad33c9e8928a22da828a310aa3854c82834c6d27ac78c327228d6d4fc4487b2fc2ec3253d0790e61fcb088f0cf0fe585251462445d83c94a1765c8c913f30ca2a8e15a414851052758108906715a28e9e83ba5e30ca6a7eb38368b4a5e9896305890e1866a8368c24b421cb51561ec2746995a57c498770ce3257704f5250e61344294934261581314534678bb16752caf069897b4aa693f06a14454d810be224558c913f32c2e4a519e2bc6186a93a272186a698a0e69e84cd6d10a0d491e354b18750eeb69452d4648a5112244508cb18a5d85287712a1ec698830e60bb14a2844aada368c513a4f50512f0d312f2fd472ce969310c316a2e4568c55dd1f))
(k 8 25 0x47c604b18b117234c6046494529a5c48f9630ea1926194b55c1d42d5575a49c8ab8b9272498b482f8b585589b16a204648a3214618b20741653d1724a53f18f5341562b48927e8f8829a615a2722c926a38ab95309790e648d34c4bf14a186bb8568670b119a2d42fcad0bf26c618af0a9b0e4992913950c196399224385686488f8e631a47cc587519c57893186668d3172ab81dc8992f09364c3f89b2fe1d49295a4e46105c92516a2ae6a90ea581229295a3025dc3388f192698791166f42c50514215a5c8569391a624c0e84537a2e4a528a1433554d0ab1723549e96d1a613c1e8911362b49d18615a324b505fb463243a87916a534498872921564788b033956508c33354733c2c612f2144bd3914650d4d2ae2c6668932964a4c086a8618932ae2c83bad657c335330ba266368b906d34c47d4d0872b4605432529f97e29567))
(br 130
(k 8 37 0xa49461995328aa38c90de2e4509bf29e12c2fc9b0ce1a63f82fd8128a53c938a610228d5b0d60c935c8b0d71ec66d671815dc4f57314717e68d070bf2acd586987f2bc54c2fc872ce5d828e648c5282234324c11726b8b7896634a289d2b61bc558c61531535f4b385f51c338871163143d8ab15e5ccbb8b913a8f89797703a9a6176be869a4aa38ab1535cc6488b1421826b8670f6678153604bf2922842f88d13a514518b951c4e4cf24c5354314757c4f4c692f10e2bc4bd671a635cb697719e61854d8715624ca38ad99e5bc8f94f1462bc4f5072ee494af89d08550533)
(k 8 31 0x24c604939a630ca997529a30a6b94949446893a3e31a4e85f8a3a4e47c46a8a4c42545fa6628e2962c45d99e30cbb8bf94a1bc24c18622cbf196284589911331f5470f6294568cf14752c36867aee29618d5b4bf28a928235452926b45186d5fc524afa4e6a85a9023165dd7d0cf27454c4387b1462b44e9752ee2942fcc31966289295e0bf10a274d5162294579252ea2d4a6a0e0ad494ba8a594a1c4494b529a2344e9451866b85f8bb8d7494c08d33252911f1ae2fcbaa720c0ada6a86d26618cb98d32625d44e97714a27a658a699e35d2f))))))))
(br 147
(br 109
(k 1 0 0x0)
(br 139
(br 107
(br 94
(k 6 24 0x2c225ab29822045c88528a14e5942e8ad3061ac215452fe2945fc810d35bc304b117e27e978b9494514514c150c5aca1860a8a3389793d2244a45952d3462145cad22869885698a1822924294543430523)
(k 8 26 0x28c65859427ea293eb093d4342152f12f5a43189692f192214b528628a0d09853049f192285610f6141574a531a6f4d79931615a4be93d09f4bcb5a0a0fa2d49fa4a1720e21a63e88d0da82852a5a24abc93d125514304c54e45f48296525e51420ca3105234c983d8a54f4949a11615a43149d1050e244897a1a2fa2744150d13917e0942798a1743c91325e2969e89e90d4a451432b1216a619824084349793e3245094314a4e53103d8b50cb5149f18a2949c943226494ad10527a634a486f2c243460d8916a4e4d694115a2c52304f865946828c330659c378b10e2214898bf09d2d4b2851a4a1969685191e065494ad0e6286246588b55a4584295694bc28a96a5218a51491a1a14128623c579ad0ea5f50517e5ac5053f29e644a4896a5e2b44fc528b11652d4828c52869285288516a2b4c294925a3154504e9629e8969614a4524a293d0c34bd0d3044349c93d4c477))
(br 95
(br 134
(k 7 21 0xb35946497928a1ec29c8d19a2f4324952e258c48c60a862ca28d570c11222ed3d09d92a18aa28af176568324618fe27ca182cc9524c358bb2c2478a192f2e412a4f88f1265e46489691a4fc9186916221c598c351c25427c8d15e4b455d3d19a10a4884389312a5684bcc1324304568c94a4cb13f3064bc9d94b18650c2e98131a12e584d28c114727cd49674a458d491471a62cab190215758d2304aa8e598a48b30b32b53d1a14acd5)
(br 106
(k 8 21 0x44c9f9632e231a28aad8ad8de2965982cd2d5a45fd6313f5c450d395ac1b428c6f4145146090557c56c5d859abe21d3d05696357c3684e06f2ec3c91314630c428378fe6289ea9217225a4f4a30da2144a8a113f14e2ec4f4c112e342a58c515b1b44293e06d4b4268fe14e58c8d17a1ac810a31bb2b4b08ada5a6949289fafe1a6d9898ac6414c28812926845d08116b4b52b0c148c21c4288f12e50ca08952926842585d97f5145085d2c69484a8a2ab615a9f92929e48c2caad9634b4958c11454c4a193918d5a430abe94117a3e8af91a075614cd169262b884ec5e86d25a928cd5242ec5a52d27e2d6518a49a648c618c399650d3d0b1afa4f4388871960ea698cd41547)
(k 8 28 0x2ca59a5a58ca3ac248c388ad282524b882c2a3b125c4a08af31659446aba14728a2bd5d41457c23cad5e423543060a0a9e811a409715ac649792929788299633a0da469250fa524851431664c46589725a614469413342ca24aae95f262614a491e18228e6695f30a524599255159906d125514619851454146089f2e25249e88d5f416651c958c915a928d312d2bc42847a7e2c2a09232625a4494cd14515e34c96969262654919412caae89f94557c3252f31624a9e97a27e102578c116a27c335391a632cc59650a316727a234c1414595490bd324950b0a5a4f44692333630c978bd3140a14bd2d0bb2044892314351c4a8c918d514428cb4a424a28eb29632f44a84fb42504c58494ad13e30ca088d2ae614a1afa5c427d2927209327c810bd10a1144a9a14ac2d4bb08d12557457a0a48cb9)))
(br 105
(br 83
(k 7 25 0x671764ac92891081324618b112625651c19ca32d413a6a8b11422443e8930f24f49f0a286b0b6274d524a1021f8439125745886712e24c488790814142e94a20a574850979b710a4e9651761026a92b1265ad0d0b10d5294354811260c16850532c16227c9687d24a6088508625c5a9060832562ec498c32822c45c9254143b84096a5782045294513a2e29f92b10d2c44f547252a48b520a2bc9504f9062bcad)
(k 8 22 0x2e48683689506d24c9795a0de5285c8bb2042e451a0a0571251b4869452f2254ad10e274d097a05e97244c4e8a312a1465ad4715a4942b45727e378772cc2f45690603a9aa32c498a54e4588b90d61b44190d17a2f8978a516a524409a10528a4b42b7a5a5f4a18c90cb24c2fe5697a1462b443a8a12f27aa497f0572b450c832c65ad8317d18232cbb0731424a896868d3d2966a96151c0b34f4658c31822ecd54e44e4274cb2821cc6a87d27a434294932865fc5d93f41413f2245f58513f4f44a89e99612a569aa3244995d4949f0274cb5c45285295a12a5e886ac612a2b5ab0b910c28d2b10d24c20a294cb4e414a969052d42f4bb0b9494af))
(br 101
(br 87
(k 7 20 0x43a724bc4a88309d19a5296516225ab0991296052867282b082d19a14a5893d10627d39414ad85294b1892cab089f1625d8b29052fa2c44e9724a427c9189d12a2c448a1a2ee52c4e9610da2e48695a272618414571122cc609310ea0ae5289f0a598aad89e90d2b46a5250c525e9488294b2ecc9)
(br 83
(k 7 19 0x1492ec20452a5a19a828c30a53045892913f274204c90c1162868649055fc5bc4353f2965c43c88d10a334589291aa4a866861a7e5fc588d0a0a3542f858a5a274434c951c434929452445242944ab424f8ad0c30c12cc254c90c11cc3c89111a2c4124ad10515a355250872ec12a4e84785d9669f92f21a6684f4a28bb3465ac868ce2b4ad92f16252c9f57c0d624cb088510e9f8b30963042b87b0b34bc21c5b0872ec5685989327cc5)
(br 57
(k 2 3 0xd6978ad)
(br 39
(k 5 14 0x4a89f24a414668d504993e16c948d510e204c522623c64823c971826184348113a13e4991311e5c8b1)
(k 8 26 0x5c84b8146628c327cc99131722c459b329689f8ce41431a2b49f9311925f49493e53d4112d11317c828ad12a3288285acc5b3e66c9f96f2725fc9f51430c3145292214327d4109721c588489469e86a85993a254cd04e89527c3385990e2e427cad16220c25ca314b324d7a1a1464f4355250a34144146757c2ec0c352c9f2725fc9d92e1aa2f833ade57c218cd25e0be8992305d92e176d58c90ce10cb30b31222d8b107c1021224f9472cc3593b24613ea18c309724c668b110617c12525d3f0c615c978c310613ea78c119213e2da9614b10d27c1e4bb1134b415c5b18613e608a28814e49706687925c4189d2443905f19c13ea58a59864142b51319a43458af61662189eabe178598b5a5e2ed5703a9861646086913e234258a11572e4438632d665c2e45994a12e41897ab619a4888299213e2445b09f1ac294b10a324c244bb23c14f24c9f22657c9788324630c4785f1622cc7b)))))
(br 93
(br 83
(k 8 35 0xd09450ca5949781a49691e594978af08f1e56108a1c4bd12220c204770d6928a12524e4468b90cd4142e4c51650d250c468c92d42f4618c51724a44396516a414850b517ab4897a6212e4c4ad04b25e4c459a1a2d62b49ca4615a204a509711a2b463042a4a4f843446902092a7ea39312f4204772d618c5247f139092a7e19a96b42214988828a315c5684b91a3783798a2c62869f94a2c64c57f09ca7e978b58b32c63149f03784796663c98a7e1662b8390b3294d589f0a3414c18c333259439abe19a27e5195748c1669682895a1f5a912359cd502046f02b9023c88525e5e8910963424f8c914a1462f461a261aa9c8ae8c314a8283c8c62b4c1)
(k 8 28 0x791624145a92921a334468494b51f424ca49712245c4a396327ead9432fe1aa5286b06f1493144497f07e5185190a15b354ad09c95a4944bc569453546188d16a204710b344c4e48302de2598f6143397a1b4488811465ac245051063725a83795a0ea19a379620fca188d1864784fd2514a149494a19230d6414d510a5145890d0b31242048d15a504b90cc8af87729e15ca196928a30482ac2519290a38931024e52d31456c7110523c9882e52d0b223c9c94b2561025a8c114a2c4a1905354324608790ea4150d1312564686a8c54f430492a8209688f1662c5990e48697d28a4f482a7e0519826292211e2443e88d12e294948c10972c456d0d087224bf849479162498324b34bc619432f44293e11a0de214334b115a24c5289f25ca1056a8624c282598b0a5e92894ac611e82882a4625e8685688d272205a308f524314b913e2c41bca10cd30caf))
(k 8 28 0x1724e427c5093d51c3f9632562444e8cd524494829712c61742e50d25a2c4958cd6840812e49f22434a58cbc90505e27c9716a3b850a5e10d2e45aabe27a9884bc9f2f41d58f0bea923d814c5c42b692a924148f13e4b82c24792e2087325616c27c828ce6dc4e52f07f57c4987b2cc23c9297f1261fc5890d1422864f9061394fc59a461666484fd612721348988324a1944089d09f1aa5c8b32ae1469789f8f62d4c5051ab64944f8488793043049515b12627c9d12d4a4af09f1454fc9895f10613a3348f0974343d8c120a48c978731921fc8503388315e504b89135843f88d12a2444e8c90774149886289d4f42549e90d27c18a92a5a192978c29651923152904aa0a2cd3909521a668668408c13249587301f1fc3d93912523c3353151458c166478ce2741f83b93913c27a3fb1e28e2589fae20ba8290d25a31e9595b25228e4f92f354a7))))))
(br 134
(br 131
(br 145
(k 8 25 0xa307709118a6195e18a5987d0da1964a8aa8de2141bcb7ac616632c3c96210a2de4b99a15e2cc519a30da59c6689519c6a86297a19221c7f17219221cbc96f07e12cd197b0d61bc6184a95e0ea2f84394e2e4658b39260338f61e44b96621449b565f84a99511a14e648bd1aa3145c97d0932fcc11550af29c5c84e966324cf9831463342f857ade1fcb39060999665f89309763c6a85cace67cad05bcb317a2e45889d58c278a312625c2f94537e67c3c89133261c60856a5e63c418c619f554c694f1332929493113b6146353d058a7a828bd95f514d7)
(br 151
(k 8 24 0x29cbd96f09f060a7a50cbd94f3066187535666c98861afe4fd6b1731fc204af2660658ea0cc2494d10a56c608c30ce27e538bf554b38b9142698a316b03d93a6344faaa5345557106f6645ad316841ec5e8bf18628c28d8318a0de5c8572666b86286ba9a2e82545987f5ac538d707b32c4399f146534ad07b15a334468953061fc1d44a8cb28660cbf0599a6538378ae14e32c6989d21c594770a31966b83f89527c28c29d551662aa6342e8cb274668ad8ea6185786ad654a430c59a9a4fcc698a1a33042e9671425c42fd4d13a52cb08599a62bc2fccb09fa9a628579ae1d42cccd414c9)
(k 8 28 0x30624cdf97914e52cad9731660bf13e57cc28d51629485faaa163524aaab65e425219967112234589b134a27458d810b3b02b28b3a9a574534a14f412a6495532657c50cc531e5e4910b314e2fc4918d0a4ac694a7e2ca5ad3104fa7e2fcb28a6a6253caa9795fc57d7113d2d66b89f84aa622caa48c51aa554b89791d46698605f93e25c579865cc174b131e55ca596f19a4cccb1a1366a283f827d3319c1acc10a4992498a29721263c8998a30c92c65987332c13e6594e13e2962c6a69490ea514bf1020ce3785faaa1264b84309f2444cc60b3e23c630a714625c27cb327427d8f01ccbf1265ccd3afe6bc1bc3b31e14e5995e1932fca695b4fc24c8309f14652cab94539e2bcd785ad7929ad193d0df97e9984f8bf2c62bc6f11e2e6af827caf63c146a2a7e6b8b2864967554245790af4f456d4d17a11e2bc830055146b85f8649461ac3989715e5144993e2aa2be9e84fac660d8f30d3b)))
(br 107
(br 101
(k 7 22 0x25e4f8c32c62c2b58593265345198512614d27c1464fa76102278ad0c36c49783fa5aa593113b18a3684bd3f48c52d4512f25248c4696208518a24c9f28e235052ae2aa0791822892d4bc4f50528a0d34149ea9a162c98ee1314bc49af613b2c4979692464a4969310ea4fc3294514d4f463)
(k 8 24 0x4eca584928e1745895f2ba4a49e823d552f24f428cb393b534b585e8d332a4145f84f97259d690d31b45549f95a16928c4ed4d3149985182bcbd102aa9ab3320ee82a46978a5a8a61428e9797d4c441817c9d09da9a2bd4b18a1863784486f11a1121c4a394d52c3c93d0a327a234c30c318a1693e14e29a408b212218a4f8451a62ec6d0ca1f429c4f86d17e428214414a28f64093d186918518c627a2c248d491dc18a554a2a765ec24d470fa18c3b88555c2e4519470ba55c9e9230ee29cad1552ca4f4619b5292174428a5aae5e8aa89f2ca67cda99108a6545952d0ee4c49e95d04293e1c50517f4a4a496213e0c928c9d11a2c428c7d15a14e5e81ec5f214414bb10510a31829c9f07410ab390530c314a682a8a7292aa8920e696829cbb09d30c6509f1654143697218628cb589ea0a3153b4bcc1))
(br 95
(br 151
(k 8 23 0x27cd310227e204bb30628c27c519821829e828cc9aaabc84f96b30c2d6b4ae217f595311490d35954d0d52cc55460a660d525a0cebba92254a593f1571466293131625ac189f8f213f312a49660732926a8b910a368554794cc27c9984a966244a188f305471490a48cec38910de2e29687b2662bc18c851a6122608ba165286b58bb29a2141d8a318a4b4698b92aa29c579332b429a14ebc9822f29e98d0c112c1a4790f619a6597113f2b44fc304bb14d2b4af1a120a17cb315519618c5c9491493547514715e618b393f21d2305694d2964a83468295528c3e8b31566085199651c2cc39059495305832ae2ec5944095e2926683a8a3aaa4ccbd028cc126652cb08871421f55f15a2343054936a694b28bd13f2662b443b0e20a2f4af13f27c9894e29a1dc4086d1a16344a977314c9)
(br 130
(k 8 21 0x147166276c196710a29ac98c195612a9185a4c189da7e64cc3a9a326b284ad992ccc098d354438c30b584f8ab146a396114e608d5a7e6346188750c28caf88711e55c27c4116629c234af1421d4618cd5145941b5472464eccb13b12257450d4707b32cb09812aeb183264983da4628e519822ca628af0812461a4618c9162b08958a30b2214538b1176469630ea33579177276998b18468a293e2c4c11661f427cd52662ba514b49b94fc234af1232ed3d03544b4ec598872ee1ac5d98314e4ccd3)
(br 145
(k 7 21 0x1ed614fc9e8cd28659c1964a9455343355710a14d32c7906d19643865b4a07950cc509e996b189e99f2c4598468b38538662bc9528e14e558bb15558c4ecb10b134251ca2b4a1b4554589661766298213f1a3254b599667cbd9671666185c8c561429c19caa96106f2cc2ac4b12e30c5349351c2cc752d61769885a5614cc51d3d06727e4c4cf95a12a4f58107950cd5)
(br 101
(k 6 18 0x27613f30c7b2ca51c999b71564c412a4b93b1634c4998d327c67c468be2be1ec2c45f1dc34c9da7a15511a594968852961563fa76608508d512abd89f9a31b466957)
(k 8 25 0x518b112a6fc18217a30e4fd4d0c15f45f14ea386090234c9f08718c27c57cc11a62cc0c128c9f24c6f0bb2d6508314c11625dc19ca19332c624c429aa29cd695614d2acb1ace161286a48951a660caf8af2ce172989860b19aaaf8f60ab14d51cc124428c249612ca2f46a91e15f304c90a72d618a428951922ccad16b0b912a2eea4a8e574750958ccaaa4a8bba920cebe86649558c2558125a3262c22549e87d28c578d31622ccb18a49aa29212614624c4b8733464f8d314758cc3a9a4a45255509f28e2ac598af12d9912b55c969821a64cc499552ae28c514a68af4ac354698bd11a2bc4b12e334a708d12a2cca49223222c6332b7a9a59c578312ee0964b8cd50c27c19cd52ae0c4aa87f2e42cc5853f1d45545354530250cbb9610ba4fc618a49662ac508aa8fa29ad288f0da6345e8cd15e1d46299212a29aa386b126166af96114e2ee998c52b53b)))))
(br 87
(k 8 26 0x609861063292f29c3689f0a12cc19cad2ae1860ad4bc329772622a85d32a4145086d28a48c609920a329c8d0a13342b41d44690548c478b11865d8519560b134c498c113e5c8918919026143387b2ca5dc4bd430ba4ecc512f2c256ca287511a254cd8c514224d5f0830a29924141d4871dc5c8a12f64ec598bb0870ce56855946091234c302c98a4f8b08b495530a0e29eaee3024e8a717757496862b1a1922ed4506119410c4914213e6185090e29a2c8829461d481087276276a6afa0b208153577177304218ad2540e24e8950ba27c3696212230c968c918f614afa962aa2ec58905334cb)
(br 65
(k 5 16 0xe6414414d30ba1fc4f5230f228cc12de55c5d8c511a33448cad)
(br 101
(k 7 22 0x14215f30ca682e98a9e88f04095619c5f0c32542aa2548130413c931451864c4630773544286086092aa583395f4144fc398f61221926289306918a338570f659425469a0a11eb189e9aa598268a58b32546a90510a0a2b589fafa4cc304c50b30ce3d88d0671aa2f8a59264f84bd8713341431976091254b10388c51422c4b30912548287b33412a9f97b10e0541581d18a1244f84f8ae18cad)
(br 171
(k 5 21 0x2aa1820696b28e4b4bd8771aa21462a5e13cbf8828fe64c9587b12623cdb95f)
(k 8 26 0x4e84f9432ec27c23c66a923149d84b2461464689d0c52442e8b106f16634c5e85d3264ec3e8b113a6083792a35ab582cc2547d14258446a923142e8cd0bb4149892313a6484eca185d162234918cd524631432ad2f08508124652c4488d28e50c2d82d90e10e2f57d12f33416d6b2ec9d8ab25664cd514924c3d95f10528e27c4a897891a9a15d254cc99215c0e88293d25a4bc9f06f2f42c547065124c109527a5554504f88f3046484ba7ea1859c730fe3d83784992a12e3244f0fe19c2548d0951f42924a8c63343b8af97a1024294612f2f46688920a0fe919762461ecc515f2f6594a59672b613eb594314758c2d6a39634ec25c51d3f2c6158d31614b428c918ae13eb884b98a24651c3f89f1822923588f149334b58c52ec4f42b8d227a57d0535451cbc9434acc300d27a182ad8a10b651c2ecd094613e9d86aaee4c45543795d48c5e4ab0d3214959453261a6a18930f657d3309518a6dcad))))))))
(br 94
(br 149
(k 7 27 0x2ba5144e8a516f2d25341bd6536663c648448bf51c355431621cc2de5f8b92aa4b4a196559c1bc6a99f2de112a38a7096324368b127c52a7614951cd08a332e5e4b294b31e3244093114a5342b86b12620c4e8b913b2b4999a61865d82765ac9697e6a8cd47c276929ae06a354588d32762b4b492d1ae574c1)
(br 159
(br 95
(k 8 28 0x2d649451c491020d592d5acb4929316978c329244c5599312a4791f14d28e9d89492618d4bc9da0e0ab495a116f2526489e836a4a574899555f421c9ea8a0da2ac94a822265245a8972c24a43a93b48c146929720c5514b490a2ce0b351d3b28644cb78b592d4bc276c3ab629ab88a3ac61664085353b55452469a3e2c256c4397125a50ca691314151d7d1474f427da114d25e16a9e94548cd506a9662ac438a70cc992c989dac614151c9e9a130c3251312628ebe84bca689151c4386b1265ac6495d48c24a5fca69a151d4512350c3550713d2bccd)
(k 8 28 0xb0a4a478aa9729789793a5144f89798619294835894a7a6282b4d335430c30c94a0e324569260af30c9e8c547c558578ad2ec5ad4702cd6b4bca084b0e1a4a4a49e986294b19452fa05730d67051d2f0f2618872ac838ad3260bb4bc568a550c10e5d8c520e1745a8a5146578519921ec4993b12a2c4a70a28468853545897667c5ca460d24f4619892ba2b4be94109e684968b913a8989d82f94914329c5ca5e2b44bc23ca39a69284ba2616a494bb032a5e4289692610a2ac49a8214a918928853141a6928b913a4a507149514d7057c6ecb096309ea494d0bb48d4712f11e2ad6f16f2ced08a51262bca705da5ebc89793a156ad8d0a8614e6493b0ea47c3d89512241ccd))
(br 174
(k 7 21 0x5fa4630c5d8d328e334c594d33255cb0829cb397e2ce5d8c319a2746b8852c29789e9562e42bc9e8cd1a651c47a8a24630e56afa12f1565694319a968528618b39ae58cab94311e51c2f8bb1569e9612fa5144298215b29e524a385c98a9795f20e48c751472c2324c39792664f44b4a69432aa61cadade294534ad8b934c584ad9b9162214698d72ec5cc21cb7b32b284796130525)
(k 8 31 0x47c5f41ccd525251cc312951427cab10748c968a328613e5c92f0304b896527a9786f2826a9631565f45c9a1048cd52ed290ab5bc2f8bd9431062785d92f12663c668b52be61d2502d2cc95b18a3045aa8e5bcb0a5e5f452a5a1768f841a7602e9aa4b4949650d659c6712a28c628b91024e84a92f0be21c5887b09d51c5293e24a64866a0e24a2ecaf0af1764b4aba8a538838b91aa27c5d92d12651c3b8c334c27a9d82258327a252aa92f1022e4d31222c221c244a39a6928bea0e0e6648ab0c516a5785ec558ce1d4cd0d1a8e1aa94ac624a08f4ecd315e594b48c968461c4a55551425225ea19bb51c5587b34224d2d0a3857a7657c6689e3254114d48c18751d3b47cbf0c327a51caa8a52c66142e54b2262fc558dbb4261c948b11474b44f58d13b182a296918d48c28e9693a314d7))))
(br 89
(br 149
(k 7 28 0x20a12a51d3b1922844889318620a5587f15e174bf185514518928c54b44184ec518b15354917218a538a492d4e423e6a8b916a524629572f24b4a38932744143543394924a2c429a764b4998af27269828c8f1565145c89d1a6284ab8af25aae85194a1aa30c5199a28e4ec3f8570e257c998a523e15e4995d1065684f82e453a9a24d051422949c863146514ab92d15e2b4bb)
(br 164
(br 106
(k 8 26 0x27a554a594525a28e6586181a64f93a16f2554d25a12a558a54bc9189310e2c42e87b0a3a9a4943295525a314a58b114a24c9199627232ca316a16a1463e8c122648cbb0cb13a0ce4a8a31622d44999a14648d4529c12a10e2c43d8a32ca2947d29c969810da24c2e9454a414e09e25449a8e28c438ce2d45d8d30da4b8968ea0ce2ae48c558931624a461833a762463d9411a612a2d4498c535a2ec588a3a524f85a85aa685d094b1a5a44092525e2ca9c8c6a4627249a7a12f0f55505519f634750c30f628c498978ea55cb199a5141d42d55518a2243d8b12fa9697e13d204be9230ba58c21c9314a34d07)
(k 7 26 0x9f1574943293d12e284648b92d4554c3028cbb2723243396f1825a94e1bc55a5e023cbf2d47d1869d86192a1a624c558c31ec8f9410a30ab0e64a4bf314a285a93a18630e4b462a5e2c43a98f0ca2bc4bcbb0bf514498a52fa47c4e99a25e0a393a6149ca7a13a5596128a629550a5226968b10a514e0592ad4717621ccd13b24ccb0a393d334978b91629189c88f99a4f43356f2464a507))
(br 95
(k 8 20 0x3347f12a27c2d8971762bc6987d0ea4145a83484a93e2b434c1b5614942b5130ad2c4244c30ad0da254ab0ad19abe860a8a4782444998221cc297124644c4a9ad186276a298a16a19a4794604f87264c49505664246338f60f66bca314709348d1317628e9785697d07b4ed5b06d20a4eca691f0f6699aa1312545d8a325e6e44bca39671af23c55a4a35ac08b0afa28e4c4a78af2c2cb8928ab18a48c2faf21aa8f8a6abaa089d9611b95bd0714d13d2ceb59230ea17c4097d095314488bb1474bca09612ba32529)
(k 8 23 0x25e32c608935bc4bcbb0b8a5a554ca9892be5755b27a176be94124620aa28b18b54a4554a28cb19120a5bcb389127a20ab48b91922ec52945534274ab09f4b413e8296a4e51f09e89d14a14a44d2d282514cb1622e430d050e225e3048f12534c2747d07b28c19c6089f0a69232e4a2840a7a5d8978b12944149d09313e6286589193a4a8559391741234f46713e52c4e50505b2549684f8ae619aa08f57c1766a92536a255a10ba2bca292925a304628931561ecb529c35418aa394b16218c3d8c31472729d99628aae9230c34f4828751920c6354bb0b89aa314d398b2f2176b7a5e1961aa61a3e1925186d33419627423d2f1a62d44995e568aa9292e22946493915a574a593d2be28c27c7f12634c4f52f13d5e45752506f1aab78658d35142749c96f2e507))))
(br 145
(k 1 0 0x0)
(br 102
(k 3 4 0x2de5146a8a5)
(br 149
(br 79
(k 8 24 0x2c4149534d50ae12a628af9925744e86ba5a25ad094620c998314a697e4cc4e8e6060a9a52c9987913a51c478e65386a8c130c1cd1f03d94e15a2ac99a8e186d083d9021865a89d12633828cc525a52caf1250b2a9a6a9760b94ecaf9330e647c6a8832ba2545794a14e3222d60daa39aa504bc91f33e6849997e27452823e6aa7659c96962574ce94b29e30cd314705c97750cc18af304594a08c589a295250f60ae89503e58c9286d3054d14d6344193357c0e61725194d35c9d1250be59c4956f34c5744e96528a2ac57d4d4e412a03e5f87b14a62c6b965534928a10d31b4535390a31f4b7a7609d96551c685432be60c508ab534b198f0850fa47c53976112618a393a1ecd541428d31)
(k 7 26 0xc103c8fa258204d519c4897e294648b528aa68a68c51563545d0d557c276354828c92fc2fc6d26662caf96f49428a8285f9aa51c2e4a0a4a17e5a93130c0b59aa1c45a95d26651c3a85f0e65f88328cb787f11e2c45c86d09d97e6093114a3248d0579864e859cc18674943d8ab296574ad))
(br 167
(k 4 6 0x1aa1aa6185fa8a4f4529ad)
(br 37
(k 7 23 0x354d094b03553b534bf2e6574568df88135c4ed7d15e17e8f9a60b52faa398617e558578bf276ad86a847c4ed47354d315630d630c35e42fc6191e2762fc1765f9aa2b54510516f354c29bf2aa2de9297919224ca297d50c4bc514d34f42b414e12e5f8b52762aca125a17c368ad1766a95d3525f5290bb09d30d5f)
(k 8 28 0x314c10f25f9310be4943146d0931f45885d9425346652d1072e465862a3e1965785c8cb27430c0ea518a10fa629ae18a2eca709318628c30cd51762846583924a33296855a7a4b82acd51ec5a821c51cd513d204bf1965f4a68a70a7274a0836a0a16a6b8af03ca8e4ec8f8a1a0a5f4488b112a274618a315e35c658508a2db828c951bcd3062a8e4ecad0d316a1b49489d15a52cc91850c505a1765885a97e4f4615470ad1bd2d23e2544289e862ace2d54512f57ca5894849a5a52c569852be15aa293d0de2ec57c9d8930ce4a4a71473323a8978c341c59d7d3545bcb995d2965ec628b914768c5d8ab14d4f4b195f17d30ca190714717229d5b14747d055a430c928829462d43049d2522b42b494a5a06730cd520e192354a288112d24ccb0c319618a53a7a0af32c6a9074bc7f)))))))))))
(br 153
(br 131
(br 134
(br 105
(k 7 18 0x2522b44394b0ba204b898b2ee4bc33c6dcaea5e52cbf9771d433c5d4aa826c4f4a4af18225e309921422f44289793a2b4bc92213a21452cbd35c54d3128a58c12f63c409a15546b8579920c66057709322c508cc9810d75d57d0a12ca5d56104a992ae8a9a622aa25c2555d0955f45f569091184c088515535453cad27e948aa8d75150b)
(br 107
(k 7 17 0x568a310e182a586097e0ea648214ad35ad2869555654524b91552c4988ab85fa463249792907755413c8b0b915e2fc58ada60d7527a17227e4e8a395a48c24caf51412e588c92fe196578852962469e8813464c4a28ca2de15a5f8c90ce48c9f9291261262fc949232bcc1841a7a0ca58891a5e5e8458949963249e92317a1965c86710a26cc5)
(br 101
(k 8 32 0x60d6328c9f2a648c2313f15a3144e88d19210c918d531e54d3b06724c328b1aae18f4ecae9774bc418588f6122598648bf0de2cc4f04f9161eca706f0dc2c4770960bf066428b314627e498c90a31bc4bc5989d48c58897a964389d88b64c15a458951265ecc78c930654c1987b14eb78518cf95a5bc6289d1061dc5899a2c627c28e1c8652ae5084a9822346685998a19a31491093274538338812e43548313f25e51c4984b27a52cad25c51c3553b33c10e33c4e916204274a38912cc518608bf25c5542752924c51cb889330e2c55309319e648598ee0c13249785690a1dc598c519a61c4e8498f23541bc498ce28a3d94e1464bc4bc8742c2765fac63989895510b25e244aa92a58425d452ca2c4a584a90227a4fc2b52f0670eab89570ad594a294b1bc5bc066568b1254cf0b08815bca593a33448c648813143243246f18a33c668aa96252d0512927c13eaa9312921d4b28c528a204a58cd4ecaf)
(br 95
(br 100
(k 6 17 0x2aa0c126c2cc304331cc438c0a76182a592a1b42c6ba99a312508af09213eb084a97a14e6289d9992ca60449851b46314a595a0508e629d7518218529)
(k 8 30 0x4992328a123354498c19620ea5e8c10952044ed6108729d5508133c6841cc930de42c2cd3b13b17a2549706f57424ca327c24c514812e42164fcbb84590554c58caaa764f8af246be858d2328a24c5d02ae5548b1223044b8458de338af06367c51a464fc555292ca276858c0a5e19348c9d9432e44f98f19e24ca595a10233e12e214a327c1cc6d04f90a5e8314429461e4750a30bd4fc4bb1217a26cbb89509f1cc2f93b10a33c438ce126356a28ba0f225cd5093172568b199a2da2c61e4d5182598859770a70a75b4b298912a5fd4512f4a433c8592f17255cb294929628a82ba24ec254b319a14542c9493f1aa52c871576c458c5749f27e2da9792909f33c4989490eb48585454c409a829950da5944395514e10a5c8a31125a4589610fa36e4a8675452f45bca58a31545158908516218c591453141bc4f9aa0ce678dc9264ec25cb313b2b59922d47))
(k 8 24 0xde4e88d12613a554c918125206f2b41365692a2744096111a21d5528a13a8295e06f126204af5fc13a6497f1b45847907935419266942123554b119951c0712544694706f2c4ad9992c2aa97f08329c2485d3021ec8b08b0f24a4b90af15a06a13656aaa51422d471471e42548297258416654c64983554988ad172594508eaae82a64988d1ccb08790732c49783983b95a2042d87920a12ccd92f1924d856895192579821822ba5c87513a284568609922c49f)))))
(br 102
(k 7 19 0xbf27e52cb790b16210ea986ab7226c15e2b4cdaa62aa3548b0f651ccf051d53216398b114a32cb8a72125524524a558420a3993127a18c3c93f1b448c6a9472c64f4588a514e4fc518af27433c29454d231cc54d472e24fd5d0cf08b3544193b0da574568de12a5e856905324b3)
(br 94
(k 8 27 0xa3822c8709742cb187909727c27caf28a9284fa7a15e9189293d24c588568b30811722b4448712960ad25c630ba1e415a3186b29c588af04095519cb3122324296a38de9280724ec8b2961e459a4a4f82d52516660c4d9262c626c408ae09f0795552512206256857125204b88f65a454d3d0750870b2ace3a92e28e116aa8871364949f0975c42c8a288b2b448c5aa7a34251d4b354bf1251ae0949362fcca98b1aa9290e58c9897705fa4a17c4ea1616a21c930975a424c858d709e53c2f8a50de5dcc897f23ea283a8911ae5885c8d552c162948aa926578a993f5044bc6ba7a69822d471a6554b198b2b655ca593d02fd2f4953f29e24a24a5990e25e5389795e27e9d9410bba4a5bd232d205f5746082465fabab187714729c4389295e53c4f53f2ca5054513f11a1f4c52e2274a3)
(br 89
(br 169
(k 8 26 0x2c64142d420a5f92551c419755b4a288927220a5084f98227e33caa9714f43049108b2e455425e399ad1aa9292933a4ecc504898a5c45890513653c4a8d513e498ca92568429282858d5d2ea2c52528a2aa9e8a706292a9c8b9106be84583193b13eb18832e24e4aa94b18247c628b11365681f4ae87551c4086aaaa284a293d122304354ad0ad1ecd30d318a2b41292d4b094b11226c7333cc903e8d506722c2e9451394f44899e1dc8f93f14727cb18c90f62b46294a1360732b555040a5e2fcc91674a410e5f8c958c2d452ae22725c8c107b314af0415772765844d8af12227c9c94b33c33cad2da2929e93f18258c6289727414a4080aa3994a3692328e0873249f9631741b4b92525544f5450751064e8538873541aa4383392a274970a51aa4f858858a0a4984a8cf067494578c52b4cb)
(k 7 23 0x7d4fc122698bf415470bf5541d44993a1264184950509d554cf0bf20a4f82948296551c6589d1b42ba5f95a19e0cf23e1bc4d8859a653c53aaa4e92515a2924389f0aaa9215a584ab94124a514d499b0e6b694b2fc2b45d0b6a4a36851c9758cd50b0a4a4a4a289d3140cb5252927652c8299229e604b695528a48c9793b17e9c8354a49614fc5557d26252c5853b18a4e4919655c4594918c91495c53d))
(k 7 20 0x12518112e32c49897a82db8c92fc2fc9514a2c422c498951aa2c4ad08714a2342b9712824bc409462740962ba18a4a2c4a088d13a6b828db71b7354a293b0de325050bf1022e45884b13a24ca712f2bc1aa5fa7a0b94150b)))))
(br 107
(br 156
(k 3 3 0x29e4bc5152b)
(br 134
(k 8 23 0x18a42c9882f8b1085962608a395752c27c8717eb0818cc510a32cb4aca1552ca574c134a6848119214621455cbf48c214bd09198242c948ca35a9e89f8b12969a84d46c4c517e1f58111a156a38baaee26a5894f0c53041d46314742c5546293d2ea1d49a8de0ee0b910e1753529e45865162314658c11551d4ad1554ec4d4554c132418264b2615615a5d8790ea1f4604588c91562ec9d8a391a6588133c53c4d8c09462b465a4610a3043042b5235542f93b0ea314bd4bc51ca594f2464d545)
(br 171
(k 6 21 0x26a1352acc98c94bc2ad3b0ad24c408a785895e858aea464c42b49fa8609188a2ee1cc8992f2ca3482fa1624c588d34946094113f50cb493121424c9d2f4518cb)
(br 94
(k 8 27 0x4bc9f9552e427e5252f1432c4899953043982e52f4d44082944ba6a64cab12f0e6af89796a25e628a7a621569e852cc15144d419d2f0e220ca485f34264c529312143052302c4852a64a53f2961bc25cbf0e657c5788593d304b7845817e9a8ad2f657d612de10a1c4651929f8732762bc6094b27a116a489f9990e6a98d34bc3425dc9e913305a716528e21460a8610b25c4195f2962fc3889f12608514a4396309742c3886d13e4587315e5c825d2f1a658c57b4a27e27e91a8a21619c2b52f4b525)
(k 8 30 0x4b49a8a3a4a54c4e89a941182518a3812c2e535282554588932b44686293a9f96911205889f8ea5689b18a4ed2f24a6952d13f135574b19412d251d430459966783c8b1a5a60897a7a12949545049a5a4d44b4c127a514a9a921752e467a9614642822c1c95a2342149d13f32c6486f19e55833cad27e20ca48af9470fa24cb49463054f2621824944696d34e26a9685590a9584b4c112e3993e10a09f4952b0a532c89850c3ea4a9784f93a2d29e9020af12e17c4684d53f12b2acc50ab2143993e0de1534fcc50ea234858871622d42e89306d325770a32044a4958810ba324258650ae18ca093d0de6099309f12e2ecc98671026793112d10218a4e8971762ac3294a3b923)))))
(br 103
(br 106
(br 134
(k 8 24 0x1810aa84497ea796f19629eab92e4ac17e51c43a9e5d84ba0a20a20a6987a17e2a93d12b12e2ec5699a1725d4438cb32627ac089519a4ac2d88e12e6085dcabafe4a425d472164f52d1750632ea4b8bb1752b49e8ce1764a44b92d1cc27cb694715a4a49e949256584d18732b650cbface09d92eaa93530221ccd8668da4a43c8c115721629e9199b196204bb17f27c5845698f2ae42cb69055dc1365fa8e1694d5432569f85687b09f28e55c9191621c3988329c184b79570e62aa4a5472562b55f0bb02b9292aa19cb489691a5d8a10fa5d56d09f2540ab2ec9f95510e9ab0210260851c8712e3a8338ba12e13e459932debb85599a14725cad15728e2b52306097613e4b96f2ee1d42e9a64ed2f)
(br 89
(k 8 25 0x12f12a19ca48ab0f619a4484bc9a89da3e3393a28e4d81964e88712a4bd4729c2264194916a2e443a720671e420cb524a21c368ad2fa4b49f0a399a5149a86d14e0b221c378b914229c4d4674e455c9a93a26a1b59d0754b427eaba56272256ab8f60ea19ccb0594f455c19d4720c20cab92f26abb9160ce0fa24c9f34e4f456806e3383116a1d4ad1160ca06524a568230c220c3c881164a482b27a224a512d2e454c8598f28e2e45a817102414499491f48711f0794bca392d2624f4a78bf55c14a4399a25e4fc1e49f2c41f41641646d08e4c48726c51d2b2ec29c3389f0f61265d8b628e04da5eb69452ec4198f020aae9a8a38a526a2c44a93e27e4d4949451063c8ab93a26a9e84e8f607b275390bb2a617ea393f13e5dc8f8ab93abe84bc9d69c2d4ad12d4acd3)
(br 79
(k 8 28 0x5f8c205f9969f8a29723045a8b0ade41418cb115610e3d84bc498ab34e50c31a7eb388325c0da3089a92e1423e93d0974b44e91613b0c2b794e2ee12e9a87b17232c2c8a70f415a56c976945bd5f0a726c59c274968ad136978e609d24ab68ad2be5149d93d0f659c65a9625228e30252c6986727e6dd7f14759c9e97118335e2aca395b4bd350935bc25c5f9311562e4a28c10f232c4590511a10e968c2a784bd2d2aa31e26c43a7e4f42c49d16f4ec5854512d13a5bccd9470ea4149ea9e6954904ecc089b2be1e57f2da29cd384b93a4f45c5872aa9a94b47c29c968674ac1b44d43695a29ca29250fa4144693d4e40e64385a46d27e3043a8a51474ac1cc7d09f90e1cc60936b68978872344d53d07d25cbb)
(k 7 21 0xa3836845845a724944e46d4ad6d0e621c4e44e9433265d45393f2aabe92d27a1624e43689533422c6312b47c4e44e92e2da4e49e9964bc2764b92928e13aa182fa4b9674d53f0730cc25d2504ea6aaa8928433343353d14f0614fcaf95319a594929472464c4a093d2f2ab90b0d34bcad10514e4d4969021d419cbb))))
(br 101
(k 8 23 0x15a09ea7e54caf10522c9c81742b20a44c1e8ad272a387907313e4e89314919cb317f25c22c22652a7e12f274a195724a356b699909f5d4a2a0a4f427d2d1811254fc599572765149c95e9a82b49798114757494a6a2eea49612ae1849fa9e1660872b52d15f55c4fc8b12e2de82976234126ba9b913a694b8849b2a13e50d350e620c13a2a639a5e4d4c90af1bc0de439620975549aa8e26211aaa97628e17eaa9432ee6445dd2908d2ec4986f15d2c56513551426a4b8c98ea24c6496f2ba11a5d8978aab025b498aca64448d455842ec4ab0626a4fcaa9232764c4a2a7a1492ee4d52f27a50c5d9454150d15327e55d1f)
(br 156
(k 5 12 0xcd2748f85aa564bc1d4b91872a69293d11620482949)
(br 143
(k 4 15 0x2fc968c917252c9d8cd2fa5044588129251495905)
(br 90
(k 7 33 0x9a80951ed931a6569bf0f217c21c750fa5bc9193b14223452a5e4c44bd2915d514418b8a7a3245bccd20a0b354c2ad3f28a2844199b05995aa38599a626a5ca4a15e408324a393528a9288d13a53cb89430b34b46688158429d490ad14e4d52b04954754ca793f1621e43e8752e234c9596114a2844689d28625c96949102415571760b94fc8b)
(br 150
(k 7 27 0x5588306d2ec5f96d4d49893b28a3042fc932265688d0de28a528cd24a26a2ac8697d26224c9d97728e514418d32cc2c46093b2a64f4978af0bb27c2089308313c4487922612e43859a4a21a468928833345303aa1a51460889ae2234928ba17e2cc4e8978e614a5d87912f4f48988d19c0874fcaa83a8971824f87328a568b311a1bc928f621aa4856a5621a45881)
(br 176
(k 6 24 0x15e34c59a4a66c434ae99d54c4d55726250427686aaa52c8989299a64c4d4aaa8621ab884bd0d53c2ed2b1355144342e92b304ad14509f17e5689d14a468a485d2044348b)
(k 8 30 0x12f13a0ab92320ca9aaa2aab28a3a5e106ba8c08aa1b43e8c90195810f2654ad95d29cb696912e2e4378b112f19cbf8832865dc730c928e2fcba86f16220ca793f4a44f42a97612a98a1a086aae8298b1761b455c8d0fa5fcbb90b2a64c494a561623a85052b2942544fa4a13f4154500e63365796627c4baa651c5ca5e34c949450d316651c13e928a70de48cb889325c4a47727a13e558a297612eaba7e0ea60869a5612f2549d0b353c1669186649783d84395e27d8150ca984a8b92fc334932569a8589350ada5e6454319220d3d04f12a2fc5889d12e6993b15325e60891aba25e8589d8bb51c51c9d8a12fa2eca795d26a2fc4d53f4a41674bd430c9aaa9e86324627a4d5570c9aaa33826d81574858aaa76155604c1193276574be8bf26a94875176398a1a62256a2a1a5685c84f97e2ac55ca71062443e8650a72745885d0734f45d91319553c3a92b28a52d49))))))))
(br 143
(k 8 22 0x2fc2ecc39632ee274a282cc9c98a2e4cb4d425e629b626a409990cb2c2b88978db5242c266a7e059a465f8db2d49584f4731b65e85a9a627255c649a12825b45a8d3304336a982ccc119629cad9752aeaa8adae258c9884f9355dc9f89794b36cbe9452569684e95712f5b4408c11721f44693f256334be94541429cc389532619cb18c127e4c432e4b92f4ec14a1bc42aea4bcaf8790ea20c588cd20a55d7712f13e5e8294a70de09f5c4bf8b916a554418bb10a4c4670ea0ada5e4f90226a5e95734c91825d350c127caf97d24615b27c5597d28a624ba97754cb18ba86f0ad4d47b09f32c25ca71351562f5571232a65dc3353566c13e21caaa6a2f459891b2666cab86f1569f85384d89f4bcbb2fc19c4ecd327a64c438ab182166658bb2629c8698bf4acd5)
(br 109
(k 6 27 0x12525a52c3d96928252432d5d12a4f44b96f11a314aa881067026c8b494c492f2829f8972925a44696f214bf29e50c2045c9462c25290519a4e4be945)
(br 95
(br 159
(br 106
(br 93
(k 7 24 0x59816d2f2524f4be95f28666c9f19663c4b826c96a8e5d4c98cd54c5682d48142c57c4baae53c4bc2ccab8ae9184bc9b0672cc18c9f11665c668ad09b21c6f25610d55cab15728e59c9292b32627ca18a31964984d8ab0de0c64389729c28d13)
(k 8 24 0x28e06151c6f08624ca185990d2ea4b4bbac226c1ed3506129c434850898ab51c5bc25eb7a8e10ab393e2eab884aa6a30229d6313b2b428e9d8c510a2345bc171822c427d692862543a9131845dd4f09f0ab11351c8521c1842ad472cc8b0bc86f0ae51c9789508b2acad1261e4608b517aab8c095714e2d4608790da2045e88710ac980f65388690e4b4598891260662b95a6e44d84596a1e4428a111a1465e83d33433428d0516742d2b030ade2b4508431360b64348517a18c21c5316628c2b4930a31d48587b28655c959a60b0a765c4a093e42ca990519629eba8409666dc1d5572864f410e2cd6d2c260421d532825d49293d27618d2f0c08dcac24f92d25e55caa8a72869a85a8b364c2d4cd15320a514518cd2de2c49a981174126a38cd0f64d49793d48c33e0f6b19715dcaa88d29e2ee2b8870cb51c9781b93e2c45a8932b497))
(br 101
(k 6 22 0x51c54c9190b2be2bc648bba8e24c5a5912c664c9d99f051db76249aaae2aab089193b5141923395533e55cdcaea8689aa4a24a254ab29e10e2b4348752161b44b99f15e5dc9d8a30922accd)
(br 102
(k 6 20 0x26a5681752445f0955dc9d89b28c468b54bc4344910e13c116254568874bc3895e156a9826c954945d92b0ad2cc28c97)
(br 96
(k 7 22 0x6285d947181654859311954a4255a10f624cbe9631870a75d45fd5558453cb18378b642c3689316682882992868869235144152b085a1a2d297a8608120aae93d15a5a85992f20a5d4428c91625145c8ad15692824c4bd694345a57d2824ec1884352f1925f4a2a0a1774bd3d02fa5e2acb30975d4204b51472764a45a8ad4944a49da9e4f8ba8b529e4ecab8ca966102aa83a9722a65585a91a2c2a2862a4a4ad2d)
(br 89
(k 5 13 0x18421a1e93d3269788695a10b4bc4a52310e2c44995725c244ab13b07b4a44f051a4a5d90505e8ab124c5)
(k 8 28 0x19d815552f28e4ec989412525f4b689e9492ee5c4b19471925f49894127605c94946246e88b504bc8517248ca98af09e5f49e89792e5e84b8ae2ec4bc12f254b1b0256a1a0b697226cd68bb4bc9e96a4a49da6a29233e9aa8a0ae9572be5c4c58a12fac096331e5b48999f2b4859412764c4a489aa522d2a29555d415a44d2f085adaa39312c663ca297d12654c9da5a24651c4bd35102828a389197209cb185d08b2049e92d0de12a05a9162c45e92a26c3a8932e44885e9020b925c6993e4f53508126a6285fd295142b42b495095244ab12f0974d4310bd1364f43e9920ae57858c9f1021266dcbd2f22ba5592f12932425497b260ce15a9498a1f49e92d129514a304d4851233245597a51c18a9a8da2bc16d51c9486f0f61f46493b28a48c2e8b12141d8911564593d25a64dd10b908527d050a320a54c5dcad28a302918932261ec578ab276b786298120a5da4a10d57c745474ac4354f))))))
(br 134
(k 8 23 0xd5176166a397f17229c318ab13e13e09f20452547082a8e4b83a9a6156538a39830724a4968ab0de53d7f1a1156334429472da5d9aa28ec48aa9775d56904096624828cd2ad22e87b16932c32c599772442ec204215472ba1b4ba93e2aa2a8a38fa2aa68453c6f4142f21191a066c98af10535a64c5788b24427d3b085a8e5e5770ab1744ecab87b1561bcb317f13651cc53041694d4952522ec1d94f17226ae98b331e4ec6595a29605992a608e612a538750c23345d84a89a3149a8cb10e6484d8cc97553cca8de9492a6b387918b15f664d51976acbb8aaa8e14e09553d552ae608bb94932d23)
(k 8 24 0x13e0af12e569610de2cc518aa82d47909a4f9390b52b45dc8910a6a85c8d548d3509f1f407d1b4d5135284609232ba214489022460b55545d5711229a92d4f41825a43052354c6588541455c91ade16102ea5a1f4d52ccad8891354f4918518f625a5c859a4a146ae84f99624442a9209f28e9687514e0ee6087d2c25745788509114e5684f9461ecc511a0ad0b308912e51c9292d1cd5321c4699a16612a0612cc8b2b44d8790ad304255050953146588d0912144d49f09528c408af1765585bd5b20a1532cd250ad304c90a324a5bc12e2c26552349459848d252e42d23395acc8c39236ac494c503d8974d4a793b1365dc8586f1662444d4811565785c9a612e0cc5a94b136244c79531029685599a1812b496a7a1355a40ceaa825d774d4a08cd51c2059314716425cad08756c4d523354bd059ab6354a38968a38ae8da7641a9b5276354a09652f5770d55a529)))
(k 8 21 0x2f225214e1161b48d06b204b68b1434a9976274558869921a64f856b5210b34cb093b13a5dc53923067176295710f62e44396618a2749e8c916f0c920577097174166cb8511bc5bd7f05989d15ac784e88d18222492992538b799a0a73625994a03b5bcd08772a621c9f8ab116ab827e4094f292334aeaaa5fcd9a5a3022aa9f953282524a797f48c56c4b55d0e62ec6689512e2cc4fdb92469a9960a72ec414c115714f21c4d45cada27c3d93b19a5e97712acd82e4cb2de34c5a8ab2c29c84a55d2ee2d2b8856b4232cc996f15d17c5846593b18a5294b0e63344d53916910ebf8c10d329c61c7715648ca3)))))))
(br 156
(br 109
(k 7 24 0x8f05799a494a795d16f2b414a92ac248c9a8569728b86691f59c495470ad21445d2f0a594a48c5c89713e51c9694654c5582b4af2962e56305799a54c9694d23e2049189f30c29647cad2fc47c5f98a0af2b425c9297e1ec3f8a711a19e668850bf45c45ca306784aa2e66ade0b945c650bf19e2350512d2044945698a0cd48d1f4fc07345c9587f30a215250cf0fe21c388a14fc23caf27a5bca791f0ca534488c310228cd3)
(br 139
(br 106
(br 103
(br 105
(k 7 22 0x494c68bf13a0508ce598339161161136f41fd752545905e50c44ca715316c4e88f8a730c164c14f4285350831169584192e28a182928ea2ec5f4c69721661064b92f2262fc0a87f16a2ec2b87d0b12742fca10b25684a85916a2c4268c117614e61861a5e1665f83a95a15a9a93e1422744b84d51312e408bb0ad28e5385f93e13a1dcc31754c52d)
(k 8 36 0x4f45085f80dc9535661c9f92d16aa58810ee0963a8b91421063e9162764f81f48b274b311a25c6089f94b14f20d430b98fe50ca795a0b352c4b94e13b20c6b08d08350c5685b25a6582849516b4f41fd0511a27c334a70b32b45c96725e1ac6585b18260cbd8ce17e02c8fe6cd6d53cb48cb0b65ec530c608355d2312507b53d5304791662c5a88d2862fc2a92d182106538538972e44ec6708b2864f8658a7106bd89689d2b429c4196d19a19659b662a63f856a46398408598fa0da3343593d28a528598a18da569232ec2f84f4b79660bf1ec2a64a88116a25e509832d6598b921626a968a58c616cbd80b1fca18bc91a1ac2eca50e63044e8cb14e16241a2609688314e2e86713a4b9751821cc27cb908148c2545ca6a16a5984a8b22ecc3))
(br 95
(br 105
(k 6 25 0x1d409a408bb0fe1bc829254fc5389e98222c524950952c44b9310951842842d1852d6ba8690972e42cc62c4b8a11465f44fa7a3e85984b92a5688f88128e9a82856d18220885)
(k 8 27 0x59aae29c5888512a6142cd6d09628e2c97520a234368ab99a14955d4516b4f42049e98f0da4943052d13d27c4f56952c63cb589f16925cad03d9162c64ba6a06690a584a30de1d43689f1574b53102c99a25cc69ad0da4d48f8c127a918a585ac8712d30c52d252a648d4704129227ca714715c48cb6b5a0d08ad18632cc6969286cba6a2046287d292304468a725a8986185692d2cc4f8cb2463051f0ad4bc32e9a9492a60daa0aea1022daaf94916a52c588898de27c164afa8e3040b22f94f5ac12ca792e09f5ac608a719662cb897b47c91a7a2c2182b18ad13b52ca98c50ad1b50b0a71422d69e95f2d235eba9630da25c1eccd28227d054fc166b194b25a9582d56d20a4945184d27a27a608368c131459862c59a7a27cb18851f41b5350b33344d4b105992e0da378598b228e9892327a29c469452b4bb))
(br 83
(k 8 29 0x8991a2e4969ad2da1dc9888719a2d45089d15a5c49a82c6469431721f4929352ec568899162844185d0d19bd28e2e53f2fe214a295f23e20c8708b1cc4789d18252828a7613f21c5a8c123e0872ec8f1461bc628b92761745089d2cc1645f0592c44fc598c51ec32c338730fe51c829351022b44289d1622cc4187b0be4ec9f08f1764b85092319a05d8594f451887204b191f0bb33419d2520a9f94b0a4902608a297211a9884f49723e21ca59662469585fc9720c4fc9f30c01fc4330c5920a58c8f88526a9f96f2961ccb48c113a2940b2458c313a12cb31621bc958ad12e27c950d98ae10e25e1bc4393f44c0de3e82d2ec4ba7a14ad093106f20c4fcc316d5fc55d1f13f4ecb18b7a8a4d44fc28c1462c8b916a4390225c9893b2ea20c2847708130c4bc690c347c58a5a20a1424193a20a0736053d28a20a9d93126a30c3052d1064f85289f2b4d3)
(br 154
(k 6 20 0x32c2c6599725cc4782d22634c5186593a134a185909d28427cc50a517429420cbb13e13e598698f644c60c899630b24388f2b40d26599a176918598cd12a164428d317212e518bb0f648cc3)
(br 162
(k 6 21 0xcb0432c21bc8f8c098630e438418ba57c459662945a88d09a2e427cbb13116427c48c8d2ea58c2685d182628598459965685c8bb0c32745691e1422b4cd)
(br 75
(k 8 30 0xc692d2cca49852ca06f0c65987a1d41664c52d31a614ba89530c4282e96228e5a92314a1061bc3a8b114a23cc10b9166928419251866144789558c6288f8b12de5e44792314a314a397d1722549ea7e0fa4586185a03a986504919665ac378a518a4e84f42747511e598a116a8283391a0ea6686d0c50b51f446829021c814b4be88d2e4619760b325e1b43d14622cb686931a5d46185191a2e41b4bb10a14a1689d08d414284cd32c3349e8d31622e49286992a262d0832c950dab483696a48cad0c51662c43d90528212a698619420952d6698a19422144686d172a385d94a2b427e4954b30a1aca193105a4144286f32c9f)
(k 7 19 0x28cb31964c44288d13a1462c415c8725e27452c7328632c46a7a1b423c5c4ad22c4fcc508d2e41cc5b4a797d1464bcb49662144685ca62314bb036a5a4c5a104e87d16a599ad0c61344588f1423145c86d11a2ed0508130c1065992d16a22c428a511e414468c312d2e4c1)))))))
(br 130
(br 78
(br 101
(k 7 22 0x14a2542c4cf26a12614a399020e6ba8631162ae5189f1661852ca20c619936044f5532c21d425459a8a4d428ad5b1a31a4b8a28cf5d451c53a7612666a9626a2c48389a94ade8b78c32a6584429871629181624a87118a2ca40a96574574918b32e4c105196619c918d744c20441cb914f304c285796629c6486093e30a4bc6312f44cd3)
(k 8 21 0x13f3041dca71660a533caf0b11665bca104599e2bca4a9618251c378b12d6229710b31b433ccd13f11663d2f10b58c9a829ca128c27c5c90a0fa5245297f2264fc81053986294b188532427cc504fc62a92519230e633c0f6a48b119e8386488a28e9a8678da19e408850a33041469fafe0a32fa9fa261821eca187308d28c9a97d28a48c5794e27e619ae14e1726b8539664ac304910ea1023d9350c1324588608d7102498609860c12e43048125c1f44a90a14625435cb91340e6388b294e2e4af17d0b10e26093e0c329c598851262945797126a5f438949194d3))
(br 92
(k 7 21 0x59b124bc85835ab7829c8d44c518c51a653d5d0aa14a85ac219e21c858478fa4a8518d368c176a3869b5a2bc9296a2ae23465864cd31f41f4bf1861825d90b10b1764bc61a92428468a3196588518d318632cd69712d62ec4f88130a2ccd196115e33c60aca52c504116579070c61145389717628e4f86510e30a9f895234304c52fac6935)
(br 71
(k 8 21 0x16622cb18852fa254ab90711a058aae4b97e20e618a70a7142294ab93b29e24c4f90710ad58d70d70cd2cc5cc9799e27a5f85bd5d5842fd0718625e468aea169f89796110a57ca194b089ade1625d89328654c618bf4fcb49070932357507d0bb5bc4689514a334a30bf0da11a13e369ae30c598bb3045fca59632ea334648b314b33c5da8a06d304b088d0ce1465f8b30cd2eccb04ec8d304438911862ecd08a11923344f46b93b2c628c4994a2c2be83a9624d4af)
(br 102
(k 4 8 0x1bc5d8bf0b1166579631cc6793f)
(k 8 25 0xab949226ae8a517634c9785255d41c928c6996194a581545a8a519619581122284ae8bb11a57c52caf16b246294508651922ec2fc678c31062d4648bb1ae2ccc1046b262fc5d9492d233c9186494a2cc3489f32c37646892a28a588b1b458a7a14e2349a94b12e28c8518a27a5bc2457d1f42265fca4aba2d4519650cb63462ac24fc1943894519e48c594cd98d13e6a45a969372614b88b285955364c4f8608d3614b497160432cc52269e8a4afa27a9784ba4a346057a96c088714b62d530c12fc515b918a1b4a786f2765850717d4fc0e2a597d2c2314468fa18ab18468caa9217ea28b09ae314314584c154c3726094e185584cf14910c58d251492bc5845192f1bc5aca797d0ea44c979530b21b4cb26aae8a296124a5f4438b30ca14b1822cc9786754cb094a11a51852ac611ac68c90ea2d413eae8fa5d82de27eb19a52f2594a11225a4698c919d1c46086992aae86521481)))))
(br 146
(br 92
(k 8 20 0x2c609525c618b514e21cd31ae2bc59cbb27e11612621c4795a35c5a8a39962c2b28cf1862fa2e856a168985d93f15e4f85d8a51462c4b31632c20cf216d996538a2c64fd4731235a9a8a75b4a294952c5745a90b302584a58b0b5a67458d6713f5b44fd350af174c29492fc51c19e528c10e2174588859962bc6d0a528c1883695a6245741d4b40cb4b4a29070bf5b4a187314e2544110a25a2e89695e342b38c103d094174a30518bb12aa59a32be27c5f95d05a584379a132a5f47d2042deae92d0da2ce1293512a52cc5)
(br 86
(br 43
(k 7 27 0xbf28c3d8b110e4a8a52461648986d2a64b46b89195e11e4585fa7e11e678d31761ae54c3344787b0caa28cf2263b8a985da8a2d46984799e5ccb309528a146ae93f1142ea4589d9952bc6092d06d5b45144508f28c6553f1a62bab1baa06d2ec658a288f33c9189f08f19e226398952cc69b164d42fc1264793544c23cb115359c23d4b09a9665284ec6d27ed78a9a462de4fc8995716a2bc519671dd61)
(k 8 30 0x16b1472c6324c79652267443a84910a59d8914563451523574ec8c108f29454d411676842da478da2c6bc93515d10b2de54c919796b56109f8b6ade27c519792e650ca395312a58c8f28aca85f8a991e33c54cd30ca5045746b56755c54c47a8e4d458d6116f4fc514b3a7a1aeca8d6adabe85bc5bca3aba27c2ca89aa64792319634c6e46255d342a293562c19e19e17e4a89f23c20ccb1ae194518d31575149ab5a2ae839232c651c24a7608985a3349e92d1a658c5daa61bc2ca47aba1676b45da8a0a5b56a296511e58d951652142558d16f2bab684789209db5a36ac24d5d50574d325a33ca593d17611e89aa66541ecd08d0a766e4ab8c6a8227acaa8a4d455cb195d48c05a4aa7e585c1))
(br 98
(k 4 12 0x4fc44c9f85fac26049d9455f465860a5a4f4a5935)
(br 190
(k 5 11 0x4f4af06f55c5053f0b358454c6086d2bab38851132ec23ca326a19627a5d88526a30481)
(k 8 24 0x1a115d10b5acb1a8a2158917417425455d4b16f524b395d14b30c52563176a28a396a186428599626689f0d71663e8d095d1d41463eaca0d7594c10ca99666cb387d25a2c4b28b29ae58c698429762cab695d294162b28478d4858a7622660b42226625b30b551d2d165254bc8649654f42ec96b2a14b17460a8a0594f507040a5a244ca895142624bc8bb27ed18c295d2f2658c490a0c933c5ad3f14a57c294bb20e05d23caf0952fc15e4fc85869122c298912a30c4395f17e24c919963722c55d335530668489962fcc68b118234cb285d25541042d851ae6f44394a30c698bb27e28c5f80b244d8514641cb530234c5797507ab2885a9258ca28852ba654a0ac20c297eb29ad24617e839952820ba5284992d17e0d62fc9f85d15e334b5166508b10bf30432852847a7a684d70b32c254c294b09762145f8c11626581683042d23c951535746d0b516523d35)))))
(br 150
(br 86
(k 7 19 0x13525c51d3f0c98d72e42c88f29423c3aaea1141722c2a997e1165d8d32d42e45a96130432c2ec5891e2944f8711a65981768993523cbf8cb14e11323c399062bc1ccd333c4d427cb12c254c9e85517526a4f4478e60ba9884b84a0e65a88b08729c1d4cd172162608a593535c9d13512e11e528b507332c5c8c119424cc5)
(k 8 24 0x5c9132ec34224c3d84995e17d6f28e314468a39ae1022eca526a518a7aa626a28ca98c530c11e54cb198512651cb52fc2de5199a11e2c45f8a998a19a9d847a1647ca386993f53c5c858aba2a6b485ca6a226b28b28a35845bd6d32c0b25a89d08a2e4a98650da98816a9e8b2ac21572d4b6ade23e9a8d315e9799e16f44c9896318a594588a311e2444686d15e2ec15e5acb389114e1cd5311a5f8c3044c2e96a4596b1861bc499ae0c51025a89113a4f8cb09e94914e28c4f86d2d4b79ad2ea23cb289116259810c6254923e5a86d28e2745286f14616ab095d2e42bc4f85c9021c4418a3226234b78910a3274588cb14a3a817e3e9022344f9672ea1d4208d714a28c3289d5f4c1))
(br 92
(k 5 12 0x12e2949f8ae8ad1a6679231852ca52ca291f314a990b2de2c43e88d)
(br 105
(k 3 4 0x2ca33c398a5)
(br 81
(k 7 23 0x9f842a6a6292f0de4e8c10b223c52c9a96a30c23c9713518a234af0a297d26a214c527c2469aac20973349a97525e18ab791309d4fc3e861a7aae8a28618971ae9a86691e3046309f2ec23cbf04e9962fc5d8c12b415e2fca499a27c3d8b12cc164b78488e63143388308f324b289f1352d43d86192e30432cb30cd2b4514a525427481)
(br 96
(k 5 22 0x5f82349709a094598bb106a2913204859752825946592f0971964a8a514527c5688992f12e4e961)
(br 151
(k 5 14 0x22c89ade2fcbd8678e65944f4bb28253cab8c319d176b094b)
(br 64
(k 5 19 0x63447c8384e96648c2e8c31814fd3d0fe15e5f8a5ac24ec2fd6314b2ec41c850af59c9a84fc9d44cc5)
(br 176
(k 4 11 0x578e6634b6985292a291316215a4e8cb)
(k 8 31 0xbf27ea58772de18a192164652da5388f1570cd13d0b308d2d6399310f622c5bd23186668a093a27d4532cb38b597e0a532c8f0c51b4af08f14a6b44182cc6283a8b590e244bf94718a4a8931230af54d4917e658630cb23c52c83986a289f25c06595e30c4e8456e4bc9692925054532a5d49f8c51451bc4faba2c41866696a2a630ccf04599a4286b49e96d18a44cab9bd10b61c634cd9ad216505c1065b1250458aba154cd033caf126324cd162b78a9ae211612e678b10da2d49d08f4fc4f95a11320e2bc9d35c29c4f94916655c6196b0bf23d6305685f4ad4f4a088d162294628a733433c9713e20c17e66916214618651fc32c0e61dcbf8cf1aec295d05699a1dcaf8670e230ca095d2bcb196717e2d54511e4fc4f97620e284c2aca12351417952c47a8a4fc5157509744c5f8a28e6658a0ac616633cbb0cb27c5a82d4678d71965b4898a52b4c2aca2c535))))))))))))
(br 89
(br 131
(k 8 25 0x21c6794913a23c8597b29e20a97814d414cb342325532da4f54b15315310b52cb089b23e53c82ade32425d6317e17e478b7afa51ccd14930c35a9d9232fa504494b7ace51c495831255244ed712da5549eaae0a9a8a4bcb288f2da65ca094f2bd5d082a8e24cc69ab29a53cbe8a72625b4a093b14d08f4957923e25eb784149d42c23c6291619a568a506532d3f1451623046487d11e28e5a92315a5c4b38c528c25cc697d2ba28c579250da5b43e93f2e4147605052c65b453d4d147574b294515d50458c2c89e9a34bc588ae97252c4e8978f629e8594d0cf216534a789b514294aea824c55315a47cd3)
(br 103
(br 87
(k 5 17 0x2b41429694516a47ca589114a19a0593a21c4094924a2e453905)
(br 105
(k 7 22 0x12f14e4f4b389d1925a90528e25a47c831025f4a298b0e209592a3389eada4fc1f4772b615a2389d94e0a74d49faea0b25b49a8a70e64389e9470ce274418a391e29d133540f651d3f0574ec4d4834942740fa414aa9aa674ae8c687a534ab889a5a3252f3164949594508742c42c7b0d528e54c5f94f16f59c3d9454ec255351251c549)
(k 8 30 0x9a855451d3513a4794f1475849696f16144c44c471132b6b384a9135f46589a9022e42d9054fca2825eb68c589b1864f415d3b55c19cb913b186a389e99629e2395b17d25a5b49ea2629e44c774fc2ae48c8292d2de9fa5614d25a1f48293d4fca48b66a825411611627d2f1969f8b220cd517248c5a89128a23c870cb1cc8f86584085a8fa3344385a9264d419620c6d2ae4c4a58490ce1043f9130c224c4f8b902c8da438352aa4f44094a6a84792219a389451422262da2d48712d55c24c4191f2ae338571421c424c489965149595a5d8254d39930f6554a995717922c5f9492b62e4ae819d5714144c8f0b6ace2b8ada0a4f53f29612a52c9e90532c5f4b39932d66bcc19650f6504af90b25655ca9ade0bb29222d472ce57c3d95719a42cc990e28e969750e65152502c9aa4d49692f10230e2f8a5a8e32c4fd3127a21c54c730cb414a292310647ca7)))
(br 143
(k 8 28 0x16f0cd4fca72f61ec5f8d317259c6084092314d0f6b395f25e2745286192f29c438cb02fc674fccd0ba13e59c6d13f52c296a497614e2fd3d16d51cd5066ade95817d27c478e613e3f8bb01f4618fe4ac4392a5f85d0918bb2fc6d27a6a827cd327429cb969c27c2049e97e2acb50cd2bcb084e85799a51c2ea8a246051cd34eca586d5244bd672562ec4fd410ba6a9615c41966a86a89716a23ca296118a56cbf2b46d4b08b6a7e9685f8cb030c368a10be25c5289d1fc568cb3553f17212e4f8334cb2bc15a5f8a719a5885fb0615e32cd304e92d34c1c4ad4bc27c578a728a15e668c92ed35)
(br 162
(k 1 0 0x0)
(br 92
(k 2 3 0x2d4438c5)
(br 101
(k 5 11 0x2de13a6292319227c4888116d5840ed050a714454cad)
(br 83
(k 2 2 0x518c3)
(br 78
(k 2 2 0x698ad)
(br 79
(k 6 19 0xd51764b47d12d2b612ea695d182a497d0d53143553d0811aa3984aa6a182276a68712824d4ce95d2fa0764ed2d106a98a9a164944952b14a27e17e6995a25e618ab)
(br 151
(k 8 22 0x5349a87555d3f12a11e5a8a3ac212a828478b6156b38a10e616a698458c52965244090e12d26a5a90527a284628d32462b44392e25a5843d9460d34b4ba9871824f4b7855d3d29a33436a920fa5187718b25c1d4c30b12b4858ab2462ae604ad82ba1661c26c91ace1dc5684b04a9a623c5a8a121c558b69612965bc3394116f44ca98a3a162ea699162da4b83398627a98855a769f92b35419ab087f13659c508a3182244528a998a29211eb08ae11e85905057254af089844cd50be3e8af19215a668712fc6296712225ab08a114925cae8a3a0a0a2244508d34d45252b113136314a48899aa28460aa6294bb)
(k 7 28 0x13b24626a24a9d99f246a38bcaaa156a68ada5a226b784992e2928593d0b0a162c4558c30f68285f4ad2c2b385a8ad2821eca303d8a125a4f43e8b12962ac5688b32624d6711e42c2782923d8ce4f4a32b610b292494b198f5b4970afacea0815d3b19f51d571471dc51cd310b2ec0ea2ec9e94112548d470c62ae618928f634c859052aa4b5131674acd501ecd51fc2b4489252ec458af0d525c918ab2ae59c87)))))))))))
(br 149
(k 8 25 0x28c524a70a33345a86698a14e8298321629ab295d11f216574628c32e43f8274d34d415e67aa60a7a7e13a699634145696d19ab78568d514633462a8a1235bc55a4a0c10da1f44ea0a1670ae1dc418a129c5d95f1721a64eca08fa4144686d3544ed2d0d52b45b54f05d99e4d47f060a7e6b8568c33141cc2991f10634c619352bc5bca5a4a08d2da6b8ad25a354a29351675346186aaca42c989464f8ab8cb9234945bc55c9197e316cb86aa9e54c4e9630679aa69af22ae324c506aa5ec38204bf2bc8f9450cf4b42e69789327654c928d32963543d94f0d533d351490678d36052f2ba53455d4f2c6515050cf0a34bd0b09194b2fccb89d25a494db88f21647d8313507d33c305055941825346052f2c633c6153f0da494aea0a292a7833cc124aa289295a4b44bd3535c8b)
(br 154
(br 74
(k 8 29 0x4b829d3b25e56c354970931b4ab84bcd520a2d5470cd2262f843b8a48c409430a391eae889836a8e24c619430a748c6595628e5ca7e2eac197e51418615a30d23354458b138669cc58a50e6382a289f9562e4b98b513e20c29c5f9a61965786aa5e8f8978a39aa0be9d8a513a5154b15b5942b42fc4b8a712604a398830a722c34c5c8ce284284cd1866a80b29f9130e66a8551a65947b05689b37a22c12962334ae88a3243885f90228648c8992f08222c4889b11e614498670aa204648c30e229c5c93a0a68b21c44091e5a89f8931534bc919130e65588f94f29610269a8a1a68282465f88312e6a8c31562b4cb0a989fa764b9652962e4af8872ce2040da3353b1a6284409aa1aaab856a469285689d19a414af33c2ae0860cd1ecdc9aa25c5c9234fcc188f2fc4e96528a294a3)
(k 7 25 0x15b2b4b99832f230c5d8731a6204478678ad296a385f94e2140ea1c4ad274a285b52f10630c6989f97e1725082690a274d50d558c12d4bcad2bc162a394f15e5e46198315358cbe94510a614658d335c15a9f8cb12230c5289d15b4bcb294710e6286793f15a58c5c86994a1ac4386992e1b4628478409aa5d85f9861aa418af47c28e23c4598308b29c398af1a656a4a13f4ec5796328a4945d8d341433d43))
(br 143
(k 5 16 0x186186a09475343388f16a6b44ed551960a39a69d8b52dea59070d621c9e90b)
(br 103
(k 6 18 0x25a574bc93d35267c6b98b12d30ca69a11920b129c3549709d162b98570d619629cc30bf19c4b52f12535d3b12f4c44b54f21613d292584c297524a5f58118682943)
(k 8 31 0x14e4b4c10fa2b44b5311925e429c930f60c63686990e1a69e8c50a39a6db86713b28c16a1b5472aa5350b2865f8b18ee05f2fcc308288d0962b4ae86d0d531412c82aa61aab58b192d0b15b54d2865f86a9a64f44e8ab25c04a8971a61c4ba9552fcd0a765744e93d14ab496b282b38b1a4a2e206a97516f4b58f0ce28cbf2ce6ccd09474ec6497d2f257485851c9d94319221c538d30d3354bf4142ba5fa625344e8b69674f43117d0a4a7620ac2a9a57441434cb1ad2575472aa57c34d3d12f12c61943069a7630cc596317251c98aa60c1196b78c524c6b4c284b494535411255e4d70a692d15a32cd72162ac6a8fe2a60ad18232d6f35c25c67216324ae96b2822bc3b88727aa7818a2045a8c915d51c7d14a2346b87f13a0bf2e58d414b685f95a122a6979092aa630cb6a7a17e5386295e0ad5048592f29a65a0e16a1aa4c4618a34bcbb))))))))
(br 139
(br 106
(br 93
(br 103
(k 6 24 0x11e1d4ad13e55c9596b0461ac2245308634c2cc8b0c6162a99471132a652440822c658ad53ca528a3045cb4a0d241859cd325c2b45b0a542c4685991326242c6ccd32ae398c3)
(br 86
(k 7 23 0x8b2c46692558ca28710ea12e4384b91a29c4784590628c235130e60da162458bf4c412e3797a0871bc8988b18a28c1bc8d087294890a517a0a8a38438de28e418cb07544c3987114a5983688b19a28c5295322614a538720892343a8c50871b4164a50b32f44b)
(br 137
(k 5 16 0x2052f26259ca5844ade539652c64a4368668519021e44585291a1d4478c30dab889fa6a5fca78b1)
(br 83
(k 5 15 0x1f8b696352c278c32de19c4b9310650e2175294893342f4528b30d69e86188928c1125c97e166978c1)
(k 8 27 0xf259c5f86b08f2c4494a511a5fc294cb15b27e5c8318d314c5ed2f1630412cc9e8b10b321c22cd305a9663a82c46d13418c8d06f2f56d0a514b58c3586f3149f10616b306494b328a2ae62d4711e32c468a79826a4528b5afe16a2e4bf0a38b321d530b95c45b42248718c29e3789790e32c2e44311a2945a8438c61125fab618d2ce5986b2e26282b90616207e668a508faaeb3844aea30421cc529606f2cc8f0ce2b692ac64b80cd27a4bcb32f46082594f1e43585317e16a388329625fc5292e13465826a598da14ca297d17e0f4528599621ac8688f2e41662fcad99b2fe1644790e2c5530b320c46b2616a224c301bc752c41b4c10712f4668b191a2d4528a390630d311630c12fc5998f08f5bc27cd30ce1669799318655c41889196398684a511e4c4ba8bf05ca925d45998220c6283a92e172588629862d421c8d19a2f4a3)))))
(br 105
(k 8 25 0x58c0a527cab8b92c413e3889d0b1284a709f32c448a39460e64085b57f4bd6f09794e358b7a261025f81fc5192f27cbb95705089f14a9f95a2ee958b1b262ae5dc83054d930d618c3692f14e568c31162043a892a8e4accf52c03d93f2b4b109618cd694963c6589f17e125174b386f292224a385f1421422083d8eab5864cbf0debe8589632fe27cd694720c5f4a30b917e30ca287729229c658410ca28c274a11129a8518b929417e4f902147166588bd17e17c2597f23e22c64d3f0634f420c811866b5570a58cf0ee568d614628e4f8ce16b2e2294ad0a5524a7a5e4b8a597714a2ee2fc5093e694988a78ce4bcbf99309f28e2fc5197f2d24c4ab84f29c87)
(k 8 30 0x28c2b99924a3141c8970e214b25c870895fc4d4b10b351c62d0d0de18a5082c91a1721a4388892f425c25ca31161163054b14b1ec25c391d452c81039a8e0c52521e45f92e14f2cca10d64389d0ad12c5c88d14a13c25ca991612e2b8b98f618c0f64b8ee15a2c85f91e2c48999605f85615c8b28e19c6285f86f28ca58bd0822045994929c17ea598323e1cc6093129e1dcb497f13a59c5393d26a06755ccd252618598a326a30c358b111e1ec458a513a21cbd87334a2b62c6684bf2a60d647d6b15b24a2f4c48b56a406592e15d6d4fc45a8e30447ca398610e30c458b309e5bc528e6a586594e1fc0fe9f8a70e62fd7f27c52c32cad13e09fa965d47f19a32c3384b14e5242f9770e6599830cd1571d4c99860ee52d1333c51c1e427ca332cc98518cf5c41dca709713e2b45398f22c26a4f99311e4383c9860c355c7f33612ebf9132c641819e12c8b1061cc619470a33054b2d619d2b)))
(br 101
(br 102
(k 6 14 0x97153186a38a297631449453c592bc9a8a99472e21ecbb8b123e4bc9a95a15a1cd7f16b14521cbb8590b318c4fc770754c421d7f0911ec58a1a0a525c468872fe2c4458ad15e4e8bf8b5a8e494bf)
(br 134
(k 7 16 0x5854b28e56ca496d1d44fd310679ae54cab9b316d182a3a8a17e33d3509a9a61629fafe13e13b5acad11a35d2f097a6a2b4b094927a54cb788d09f5f4af1492daae89f85bc9f1164fd4b1714bc25c4f14735cbf8b095e6c40f29d98b2ee21c6117d574c504b8ea35c328c513e126678af26a4bcbb)
(k 8 25 0x9483996620c678cdad624c4e83ba6a1994a58d24a568c293551420ca78c310e15c94a8e07311626a9794515e569ae112304bf0d72e409a8ea2783d2b4488458a50f221c488c22ec9f11e1aea4827822cad10e4ecc686f29251c6b8e64d424a2bc8b1665c83997e23c6d051a7e5843992f19e2bc369132042e447c4e90b17e28c598b5a8a27c5d8a2a522e4515252b421c8118609d1d4d48bb18623c40a5e4b8898b914a4a42c4bb0e6514418ab9460ca2e4a29a65ad7f02449f1824e88b09d25c274a58ca27a4bd2916651c54c979761714bc8108126a5849e94909f5fc6ba8a1720f24e8228d642c56a7613a205131131022ed25314146528af0da5bc4bcb886d1461dcb78b093ad985d0e617627d6b11e1824084f93b10285862a8a13a4988993d2921b4408898ee10251afa2ee4c4a29711c48d)))
(br 96
(br 163
(k 6 16 0x58c18b59433d6f21ac89831852fec497d2e6ab8a2ace0d1a62312a297324aab9952522cabea7a312a48c895b25258c989692ce35ca4ad6322ae94f)
(k 8 26 0x25c2fd0d2fe23c5387d1a616b4ac6796a2f44e85e95a15a5284349717e5185da262d228ca284897e33d7d0b930c2fc6992b08d594ba82d4bf5fc4e85a9ae1465283d0ca2445d97d05184697e56d6331a66c2cc5193e2c66b82953f5f4ab86baee292b392b2ca14a2d5450b917e56d3b31435c9d97d31e5a4bb93123e53c9f9832b66d4bf9491452cc618d32f45dc2baba97e60c9d9670bf52cb285797a5685d4d714b2b5130a594f594274b507d24c2d46b83d13a2eca52c5610c695a54d3d05293b4fcab86f0ad34c22d0d0a32f45acb31860d31bc529760c56345e8b52052f044cd717d2ec8f2ce14e4ac6789f20430ca31494bc5f82fd7d31405d97ac8913684c69672fa4bc5f8e61ae9e8204a525e2fca297207d5257503289f294b5058ac25689faba2765bc54cd72b625c568c5ac64f45d95d59525))
(br 146
(br 98
(k 3 4 0x6f14a5c8d7)
(k 8 31 0x161204a28830ba0b32fc5acd085993e24c5897663c418a3afe5bcbb85f25647811e5d93b2561bcc589325e12e24c9f2cc2885f13f5dc1cc6710608f25c4194517661841972146458650da5e84fd632565bc418f614b5144996f0ca2e489023cb30449134fc58d6f25e27cbd2ec5f8b11425dc3d89129c4ac27e5bc8f2f49e86f13e578d304f88b23cd709f0bea92518d33425281ec9711651c9e85c97611e6b85c8ca17aa29730538b91ec24cbb44c288a593d28a2bc2f4bb2242bca30bb1725288314517a2949d9472de27c6b8a314725c7314734c25c2ba4795b52c2bc23cbf25e44c589760e669895aee2944f966568a38b3113204cf93b05995a51cbf93d1ae54cdda7e176ab8598f61664585da920b352d7716d172698af04096aa299e3122bcb182ed5328a1a4439890625dc588932b44acc305d1c423c7b14611e5f9ad0ad2ba22823cbf0c325e63c3d8bf1265398b15e186958a52f4cd))
(k 8 20 0x14a6b8bf19a1a65942ccb89530bf4346b8a319a2e453d9b5ac44cad97a17134ca509f94a53cc7afe1666295a1691ae59cd497f0b356cad12262ca491f4d41dcc305f93e4082cd6b09a0de3888d27e2526788b13e2525e8388ce14a408c314f102684a493f19a898205492d453cc50c51022d4668a54d42b4a990d19e5244f8b30e2314b92ec15a10e5d8cf0bb4344e8cd18635c53d1f4d4b793b2a605aadaa986796f16a5993b0d75cc4d45d92244d6b02cd5b4d4b293e0bd32a4d42d56119e22cbb11a408568d72948f)))))
(br 107
(br 134
(k 7 18 0x3293f17e5244ec33d750ee658a584f53b28e18ac8949304b48a32624fd5726a2a62a61d5471a61825e825c7127e33c6594714e56829c651a932c9f88a0c12f4c30bb1545ac5d16509752c5da6a196304318a72de4fcc514726a5bcc99462d6314a98a30ea1753b4bc6452b)
(br 133
(k 7 30 0xa391e5845c9292ca4eca2b2227ca58093162a58a50a52c224d772aa4789f262534b497a11332660a8634c3f8cf54c4e86b14d21c3b827cbd2261bc3f8cf0d6568c88bd2fcb89750bd59c4a489a5e0a3889a4a4acb891e17c55961252534438bf1125e89f13a5540a56dc8f2525c44487b2c25352f1571dcb19752ce515490af25e628cb)
(br 94
(k 8 29 0x1531566d462d131062bc629452d259d6f0a74a4339a511364c52d4f2ca50c9e817e4b8f659c5c8ab07a27a5698d2ca5ac3794714713d572e229a9aa76524ae812e5693e21c4e85257729e2948f18b1ec34caf1252922ac2acaf0a522c5d09d24a12e478de12925c5a8710ce1ecb28c514e618194b592e89852c4ba8e9a86093f0e21ea5e15d2926dc2b53518a2bc5dd251255ac525931472de2ac948ba979311263982b44d471226978c11061cc2952528658c989451265d92b)
(k 8 33 0x28e28ea181269da962d4c39452ce5eca696527a2ac24d6f05fa7e4bc7b13b3046dca5ac6172928a591e30c418928182b787b4bc419252d4618cb2ca4f42d48707a5144b9a62dea184956f2c64fd2b12f69414b14e5bc4b85b19e2e56d3562acbd8569470de458c51869794f5745c451d3528624cd288330a15ab289a98a2caae8c114b4ac5752527a5184b8e64f82fd3b55c051aba50cbd87329654d2f29e32cd292528a58c9f52406128c4b8cf1864c4a794512654cc9a7e58c699571dc5d913))))
(br 103
(br 109
(k 4 11 0x4b9451722ac4bc732b43f85791647c468cd)
(br 134
(k 7 21 0x1292162162764f92e51c4ed8730613b42c41953256b3895af626a5dca3aae09f2ca2cc5d9622fcb792913b59ca394953c2b4870cd2bc17e25cb79474fccb27a14713e4fc2925d8ab14e6946698627e59857354ba84ba7a50c4fc5d09713a694ca8cd2ea1ed350598a13544e89f53c21c4b86aa6a1f4d08a70f6174d30d54ec32c5c88734251c4f85856b28e9f95d19a0765d8a72b427e554ad2bd2f)
(br 96
(k 5 16 0x2762522964087329e4f45d95d2921a6978ad0892748f9a52164f957)
(br 89
(k 8 27 0x10e0d526cb3976244b2843a5230ca29312765dc538b693f12f56c9e9652624eca2897aa629c52d295540bb1dc13e6a90eb68a70ce17c61836a764c4a2a8e20c05d9495b4d519a6552f1965f49496129a29ca28912ea20d35051c5256719a27aab9762842e85d9962752f27e24441a9e10e21611e978cb2ed1306aaaa27c7b0858b79766aa56094a6a8993d2ba26a13d21c14a8994b1429f9761752f29a03546521cbb32c988b3a7610e2ed4728a4ac2d8a79065dcad0910a39b308228e59d494bca69452ec9d8831cc1aa4392b0da1aa5a8370d51dc419450ba274354ad0294872eccb0ae11e5387b2625dd1f02fc8f13e26c488a14bc2b4aea4a25e5884193a44c27c494ad27e1025d897a2665c5385eca9adea385385752c2ec5a8b12aa2841e93128a65c9f97714e20c8590e6a82ec5389d3542e84f2ba24a56a566984d51f1350cb27433a5e106669451720da928810ad42ca492b0f229caf)
(k 8 30 0x5293501b4a697528acc9292ce50c49a960a6a761ed2f12e19c2da6990e2e4298cb14b1b75fc4792650c354c34fc4bda512f12e398a59060ad13f3543c8a5ace4f44794325e9da9e34a1a653a56069a5e1ccad153494658c312625ea1931106ae93e25e12f2b469a7e4ac4d8a710257808e9a87d11a15cba89727a5bc948af28a4f93115a5d86aaae02349e90e2aca998329a53d2f2b65bc50d2909aa5ea589d0f64f8af2ae515490a98c32de26c5384329e9f8632625144788124a24c418731a655c770af12e524bb9571aa8591312b1474fc989771061cc578959495344fd870d532cc995747c4d4cd)))))
(br 143
(k 8 28 0x644bb2ce2bd530bf34c26aba99620c2ecc30bb1cc2fd8316b4f454ca38cb15a4c4b697152c18a5da5e10b10e58c9f86f28a2c4508912fc3d88315625e4f85d98a274334a70af1352a66289d0a751c9490b32c15e3352f27e2aca389f16a34ca508725e25e19c3788f0ec148a71965dc9889aac6274698a493527a5144794d10e51cc39631635ac9f93118652c5385d93f296514b18c30c532c529354a49f0f62de558509830f634c33a1612e419aa17e0b890e6595e1966986f1352945586a8cb4fc4789e906569660c30a727cbba5e2e4304d314a14e56885a7e2aac2894a8a25e6284bca4aaa58c539852ce3149f9452fc22c5d8ad13e59c51c64cad34ca2869ac64fccfa6a2ee06f27e1e4a29762b46985d0972fd290bb204be85f85397612e69a6a1a614e61b2618f4bd6f0751a62b50b07526a669aa5e8858bba5e6d84d4732de51c13e5d9aa52d2b)
(br 101
(k 8 32 0x569a610c6194b0f21dc4784b91229c338ab06d15629c7f0e625e518498a12ec27c97834d2f51c8b0a115624c4793b14e58852d2f53c4bd570874942254909f3044884599a086aee13ea788f4d4588ab12f4fc2e93d13f4a42cd6f0cd42cbe95e0868369aa50ca68450aa1dcbf122554ab88694e0eac2857a8a9f86519a314a791a0cd37e29c48a6a4e88589f15a2ecbf94a05dcb32bc5249fa4a14a538d328e978c581b49f14e28d2f2166a80f259a5e295570c5274810a517221cb18cd36c4d513)
(br 154
(k 8 28 0x1472b4619532ea584ab95b1b615b05c97a38949102434bf2c22ce698b0b06674ba8a58d313628c668a10f2204d514729c5285c96727e15a6a8478bf434434b09830d63542b89722c17e5694ebb825d4b36d2f05f823d7728ea596914a0d88d55b4599432fc699672d2534ba86b2c21fcd5a7e1aad28a74bc948db27c27c2c45a90d1422e4a496629c6189714a28cbb017ec68bd13e584ae98319acc94933661caa9670bb12ea38a4b2636d2f252a7866a8a2b664d630bb8db30e5952f1768992b)
(br 157
(k 8 21 0x15a6d96f0204d305aaaa3145697e294970af0972b4b98c31462e4529b617f5bd674bc31292ac61021b614e25c4797a2d4bf1531cc56cc353421a5e84890b14a28c86a7e29cbe97f2c6ab8831251255bd471471452b48697d14a20c6d99a15a12e52d2f53c51cb7a562de36cbaa862d60da15ac590d18b51c52c62d4759c5bcc54fc2f4a707515a2ad4f16f4ac17a6694b256ab9aa05f14e494478a314aa585a9472165d4b58c50698b328a1bc2fcc125ca398518a1a6a6ade16f23c6a87f49459cab0b59a624ca703129e618a54fcdb92b0d336c9f)
(br 151
(br 109
(k 5 19 0x27ec996b1161dcbd11a2846694323c29cb928e27ea98c318a27c8994f)
(br 82
(k 4 12 0xa984baee28c668c1252274c585e94e314a78ab)
(br 46
(k 6 13 0x354668a10dc92e2acbd16d166868c105e92e34c518b895e434a795a2d63544488d10253c458b22e2ba851cbd2442b42b4bd44cbf)
(br 95
(k 8 28 0xaeada1aa11e4386f0f62bc51c5198a3524f84f942176588bb9221aa66889aa6a48a497759c51cad15608f27c5d8b909f10e1762ee2cc1e93e64c592ae29ca18c312e1865c9aa0ea52ca111207727c7d0f62162cca305933448828e10e3797716b2bc4889f156598c10f6b68a714634ca195a06f63c5da260970bb6dd6d14e46828cb328e29cc54fc1aa1a6a989132e2b4a59752c230cb3af65dcc98af156334ab95553c50c5354903788135422c8f1565c4c99434fc1d4518b91126984095e2ee30c22c6f1020ea6284bb1629c558af63c5ad130a30c520491053ad63d844c3a93f1bcad14753c354a3aa62e221ca78ab1832d227ea69431a6a38ad06d1bc898725e84f88b04f9473549715e2442ccbb1771862ac578913165bc39953176bf83a8f62fe5186a94e0bb18229c438bb9622845e9aa1ec598cd0351f56d0a72b50d)
(k 5 13 0x5e966284810bd1866084795a2d6298568bd1cc55453aee102a185989f34c2b47b0810a72f4a3)))))
(k 7 24 0xb7a92a39430d51a65752b06aa8e60aee0e25d56314528ead8a39632ec1662f4d51561341d90d2b404597a5692b0ea6a8b52e458c5c8872fe524314a1ace23c9f05e8d33546088692e12e1d8a38ce1664acae96113e5547714728c4345f4c41472ccc99711475242a656d6b1b4205630972f4b78b1a5222c2b44bac228ebf8b3a566a89f2aab6a1612e2ed131b629cab925))))))))))))))
(k 1 0 0x0))))))))),
(k 1 0 0x0),
(br 131
(br 112
(br 134
(k 8 34 0x2f52b514ba8cd18a2c43d847986147514cb8a98fe5f85157f25c2054915567c49d8f0cd08f5244fd8f494a78958a4996878928b34dc2b255cbb93f4ac5555131e10c4a93721e2c4a59652b6524af0479661fc4f8478d34942969595331a5d4b392527660cb295b2ae2ca6bc4c89d13ea888733e578b119a16f514a389d19a2c4c31452e234c66a9253c4dd1b0af19a9f8a493b2442de3193f11e568a89372565658f45c09fa764a927494b49712c6234a691b18abe815a9f89b9a646c5c88f29e27c9da2e43caa84fa4e2a253c9398a234a69671361ec12a4f9962c46194317eb582fd272ea51cad8ac95e4dc65a7a04f9269386ad274f4b98cb09f56ccb96f30634cb18a710e2569b89ba8e50ca990f29a46d5f09f1663145695128e58c9f94f4cc33451c8d8a12ba60ca88578b32e428cc3147334958668e19952d62e5475151709f32c998a3a964f42ea544ac96127c5e87b2fca692721e98921)
(br 146
(br 139
(k 8 29 0xaf10222c1e8632d61e44393f0fe5fc5291f28e24421c4fc4b8a51f4b785293e2a2479412ca10e6186485a122578792cc23ca91320909661bc3d98a3692f0c325620ca387f1162a43c8952962cca110a27e30cd504a457897174b334c56c0ca28cb31534843595715356cc909f25415d450b325c1666496a0dab287b25e354698852b45f48f85688112a4e4af0ad15e5243d885186a08569a625697897a5214b0861e43f966478569aa147272be89108213c358791424bc948da26809f1f4b3294a58710ea2d4428af0af2b425c7b25e30cb904998a2a4408d50ad2e44f8c329c244408a88a39512ca4eca595a624909492ee5bc5386910218f164528438ce47d391492445dd2b0692a6648c32cc3d85dd6f14e2ca51c9db1e17c3d9460a54e44b87f1422444292b0f628cc516f4bccd)
(k 8 29 0xa38af186498b9292214948791462d44788117e036a8e5a835a5989b4fc2ccbf27a2bc42949504408a324243861d3d57430c6f08f18695827a5aa5647c378930b220c4488f2d621ca58cb1470ad21d3f0f226c57854cad1874a43c96627a9089e9870fe1e45794227e5c93e11f12618c519650d527cb315e4a8698c92b65149494d15a204ae89512e23c3d8b515e52813f12e63cb354c958a724c2f9770de47c2ba2b4b312a134af2962fc5184a4871722945695d14652cb3a8e62895827ea38a925654c6497e2945186b15e2449f05d24c2e47913f2563784998a18a2a49f98615a2924f92b4f42fc3d93d29228ccb04a93e30c4b9aa9d854851d3f1526585f8ba2e44b9933062044d8a696a5249588f05aa8e3144c946146578958a91926344294d30c30c6f0ad16a6a8549a618a484648b92952f0bf2564ec3b8b516621cb58a718651ccd))
(k 8 32 0x15306284594714707d1246197d2f4e2a36674b29452be4bc535274f48b885142294aaa5259c04fa7a554b30535474fc3b89710a234418912aa65a523142ccc311252c47c544998a527c3d92a23e54861a5e2b430c53a565c415b27d3d54cb38599672968b9aa23645d39017ab19a332628cd688d25e1d4bda2e54ca4859a724ac5fa8a554a6927334252598bf1274f4618a322e2bcb89672a64e4a6a7619aae8668c52922c45c89b12a4e4578bf43c24c2da554af0af18660ca71594bc254b313a2b25690f3520be6498f13d5acc50c533430c4990f1061d4c797d2f257591046a52c28aca6215a19ad08bd2b25ac5495b1068b85991734263cbe87f17e23c4d8a7132234408a913a2549892f22422e334a6883252a294a13d2f54909c9265c84a94127d21)))
(br 130
(br 134
(br 97
(br 91
(k 8 26 0x19a11b2ea5c92d11a3342e8af13e4ec29d3f132494910478a31dc1e8b115e26422e4894e4ec3148b1511724fa7213d18ccb06f19a4949c8cb1260b258892aea544698a312e22c5788f0a11d555048a4e4f44fd3927654410a8d9514cc335211724b43a84598a494bf1370b94e466a8a15b0d349d5526e67456d250ea514a8850a426348b8b92a423c4b4b11321226753f1721bc08746c90ae25084998a54445897152514b307518749c5fd2526e07127c928d317e3145c87b2ba5454d1496748b92125a4e89684b4914e4b589d2760712755515b4944e52113f14e8b8af152298628cb0f6514b5045caf1614fcc513e2d45889719a5d85ad872e25dc5653d19d60c4fc531435cc5253b2a228630ebd97309e27c9c99d49c46c1b4534950f)
(br 73
(k 8 37 0x49c1640a41522a97a388670c2494028691250be4c8aa8e61b4a70ea17a3e96325a0994942c85d0f61c4ba96727658c3392d0ee1d43e8bd244244a311617a8583893a13e2f4970a91665784fca72c40f4274691042445990f5ac04a1cc328591661dc368870d21f4a72245acb506510b0e24e8610ee1d45185911a4783b8a912e21c8589f16a50896823cb32ca6041b97125a14ca984717a9387716224411a9f87129c23ca311610f4fca90278bd27d0b0593024b8b190f5acb907114e1325087554413a13aafaaa5445a8aa92e1dc43c8d10f5ac4392d32c43c928972ec27eaa8490ba1ec338370ee2f44b93913a23c3a8af2c6698a89792ca49c68d532164cc9d84681615eb896f2be12c3b826e379662d44686d0ea4789c95915954c8708713b0dc5903b91e0ee3a88b13a12c2fab614e15c4e8a11722f4d084f1660fc2886733a56c8792221e4ec9709ba1e21e9fad611e43c578a92ecc5)
(br 55
(br 199
(k 8 24 0x61c2661e95227e4dcc518757cae81ea5a6345357f16353c54d250af4e43169c88f42c2a55511b4eca489093925a14e6297d13b2eeb194916349429ca90b942c61d6511b5fcaa88356c4fc5485393e07227c8f0775fc4181395e2b65e8b310e388ad939196a8825d5b30e272538adaaa21cd303683910a21c5187a938a98bf0d35dc9b96b276172858cb90b1524e4b196624e998af2a215210e9396a21666846a5a2a64eccb5142bc2c83890628c6588f16619c0e4d4a564ec21d5f11b43c10e59aca27c1dc4e8a923628c4faa237e8589686591a2665490b17e34c4888798a2aaa284fa56c58588a72b634c4f83e90a1242e8cb0c52a46d1a44cc5352b24e5ac27c6d2aa544a48578b913e96853a1e1468d85089f2fc28421e9390a224b306332d71)
(br 190
(k 7 25 0x6749c5a8b91272d6b898d09f58c4ecbd0ada7eaf90f0ad91b0fa4ccb58892d22c4b8873146938971162bc46cb52c69e846d272769c89393954427c1b4a721e32ccd0850ce6989298a2721f4b58af14e2e45ea5a2b6334a79492722b65c89d8a64b475)
(k 8 23 0x26e4844acb588796f54cbd8a6aaa58c4f854cc54e5591590534849ca9226ea88939212da34ca8aca1a324e46d9d292af89c9552f65a4b295d2a261cd98c513e58c5ad2742c0ee4e4cb9631774acc39792aa272a8965565a113716b29d2d0af9274f4b694f216484a4b061374f49386b34218a9089c921372594aa94930eb78b5aa22b29684e59d29e14c9b9272aa61d0b4fc27edc9372d642ca79632ca5245652d16aa285345aca88c54f58729e20c5fcaaa1629ad09611835249c893a8a4dc65d2b4ec29ccea4a1062d248845ae2514938b34cc1524889f11a28c26e488ee1d4418bfa5a13e5e88b27625ca48b8ad64acb1808a5c52713d4fc5351b24208a9c92d29227eb1ab24ccb908d12e4cc419964955b)))
(br 162
(k 6 15 0x10619449c4f90a4e44fd2b15e2c46984f9521645d81ac4789594e5ac2e4bb5642c8b1234214b586522e2345d8af1620e47504b1663e8b5)
(br 46
(k 8 27 0xbe428711960e2668a913213ea896f0ea2de8b99709a2a28785989ca169088f0852e44ed250b8a72628524439660b323d970cd2842cc832de1ec61c20ca10824aca79170d2428508ee21657845946106368750710854f4bd1a616f43ca909713a2165f89f2e42148d16f16f46c9092d32c2744acb794262ab21665dc9384d372544458751961c4548971a6314214bd4cc2a41724f84d2c6ac88f11231427d3912220c9f85c97aad856cc511e234bb0b20bf43c8591b0ce3144798725a24459848ae2059ae24388d30623c419420a63a86297656d6b)
(br 146
(k 2 3 0x176538b3)
(br 101
(k 5 18 0x4e45988d0b24ec5188315925c4586310e2bc3b89e93e2a446d49095ab296933)
(br 37
(k 8 26 0x28656c2aa59ad654d2715e17cb195d3422c258d3908f2869090b17614e5ac9c869b725fc5553d1762be9582d0b22c487a7e27211ea195b13957c4f49f0d1a725546990b2fe2fc9585916a2c457a7e8d82f9532a25dcad85916a2c4518631723145e85897e2e28587715925c578bb4dc23c9f84e59d46d1709fa4227c9ca922a62dea193f2a242c3195b1762a29c850a5628c2849f11223c42c9596b2ccb185ac5da42574b910b5245acbf22e09f2fd1b63c2e4214a11392642686d2d61f43a8bb12743c46d511a62d4629175f40a6172ad89f94e60cb5ab2544b284788d5c41dc7535a14e418b592e2b2be8489622e23349f16b09e45cd592b30656caf97f29e27cbe9d935abb86297614e16a5a2e24fc8d8a72a65fd33)
(k 7 25 0x27e0a1166d1a725f4b69633622beca95d2d62dea985382e31e1a44e8a93025b45c95b1768589c89cab6a18215215544dc9395d286b985096159410d5111b2b65c466a9205ca429bb0e2569d84e49395f2762728788624e5c49c92b2be428428a113ab089cab610ab29494f46cc4e5371325444e8a917625c5852b1724ecc39652b68b84587705ca164f4a889d25656ca112e20c2f44e94e13a5f8ad9321b52d)))))))))
(br 91
(br 139
(k 8 29 0x4dd752be56cce9890f65fc4f82c4b34b45245911e2846285c462a5a1c4a7981276214cea96165524b38c51324ec4b54b4ccb4857d7129e4ed6114b2e24ccc48992c2ae8a58b9a8e08b2453313e574b493f2c22d54d0cd5442a2a38c54946445397111223cb79a32e6164b49612ba5458d14717aa282688f27e2e2b0823c912cca492509127ea793328a9c84e49d8972960a92453728a68cb903f89f334b309f19a4e49b86f31e9989996a398998b495125a264c494e0fe518b12ec2b29c98d2a22a44e896a9e494a29a62b224ab0969125544275492361bc428b529a68cc18dfa722e628d3b16225a08a928331612c4b30b9514d7)
(br 141
(k 8 26 0x8a15525a4896224c3d8711122a4164bd29c3f8b489985390a564214bd24e2bcaf8b5a5ab89212e42443f94211610a5389f1465f82e25ca6653c388a11d4154489321a62de53cb59472e49f8b5aaa1462389956c132bb899a8e2bccb1372662844c8cb0a71643a8b92a226e9092d13b63429c458991fc3d99d15e4e85a49128e2e6bba4a122564c513d2d413e51d7927e2bea78af14f1d448837ab218caa8535772a2554a7a6629e3144989f1663f93b13227692a721265ac5394f14f4fc53cb50b34f4485430b51329d86f0c61772cd2543c34c24ab28b92cc4d8af0992c43a86991a60c628b514728cd7)
(br 144
(k 7 18 0x57c2ee9695d2c22cc9ca8e336a794310f61c4dc4f93949c49cd313953457d3f19d09d2de61c4c8d327e55442a9a29a9ca6624e4ccb698917707b4ccc527e24c518d349422c998bb0d1916878a290f2fc43ccb159554c998308d264378878b929c698b35ac272a18931394cc1cc4993e17e51899aaa34c274b31322ed0b)
(k 8 24 0x2fe52d5f14b5545dd7327e1662fc62a1650c5549c8a6aa259d331332722725f95f27e9d89d9512d42d4498d327e4f4a79ae1a6126a294327e29c998751522f56b0c52c22144f95503ca7a5e84f99a54418cbba722d46bae216624c4fc8b053c995654715128c51d49093048b2662a72196c185186b96656c3d89f2fe60c4fd0b334264598de08d27cb597a1222da5148b50c57cd3066aa29989999b2b2594ca85d30e5e4d68792c22c45e8459475ac4f8d7142266c4ae22665d81799b27e50cb58c1a8e32c2ccb11764cca74b450ca58a68b54ecb5a1e0ae1ae0cd11251d6515c879372ccb48a5a722ec0a14ecb327c3347b1691d452c43cb331427cb50cb56c4b432c9ca762d25fd6b28e9989d8b498a08a2ccd70ee0d728eb59724989d89daca17613a9693e4dca316503da7e524d734d25))))
(br 146
(k 1 0 0x0)
(br 94
(br 95
(k 7 21 0x3d8de2e2a3a92242266a3a7216aba8b589607d5245d1392ca57d690b55842a499a7a27242c4d98727a4ec5aa6e514172ba9892764e52d13912268527090a8e4ed0f14728c27d2b2b2051a422c69ca16204379591274ec484a913628e4e52d06324249c379590fe26c9514325aaf885893a72a989113b43c9585e47d27c991530a61fca7)
(k 8 31 0xa984e41e4d32bc63c9f87909654c4b84d3026285cad25244ac59051cb91465787b3024ac4a96109a41a2e43c29d2110a26414e19caf2aa5149e90e14610e539760a72ed6b1172d41bd331470c528e55c9b9593025b45496516158c9595f2b61e51708b95e9697113243c5a93d242554c39332d68d85393617222e8595527a18c9995f27c2161c53326e5ec4b95f2f22164dc9088b2bc378d318a50cc395914753c53c9114f13f51d6b0a38fa4f44983390e5e47f02bc994b46289f2ec51c1bc9f29c24c27d334ac2729b8b10de5dc4b84b10653c4f9810f25acb29632da1475253b04f90e29ed2869165216c5895879162524532d62652d1494cc2763fa8a0de21cb584b2666984f92d2965da2e14f2764ac7f28631449a1e5988589c9452b224c9993e20c5189b10e2d49d853a7a29e628aaad613b2e2598632165ad2d14f1ed27))
(br 163
(k 7 23 0x5c8a9a6e2da96a2e2343d8af1ae1764c8b588d32c3349c94e25a5f85fac24f40391664e48508e24ca28971762350b19a4b4658a74cc2fd4316b43c1e446c96939286599332aaa78a18214a497e29e5c9452b6858a33062bc6b8a711a32d2113b32a28c348991214cc469452a25482a4bf21e2bca696127a284a18439965a8af8b0ada50d2b)
(k 8 36 0x4cc9080ea4289c92a13949cb52fc4d8d70914dc5090f133484578a329e0854cc5a99a408254bf2645acbb04f9026584c8cd11a0e43f8cb2be5c4578d72ea53c4f9394b49582cccd1a68b84089b29c2fca98b32e427c4ec2e44f891276634ba87f26e5144584893a85961136544306bfa4e0954cd7111b2e24f49b9612ae5d49f9510fe9c8b5abe1332552d1334acbf08525ca789390b3342764c9ae1728b82142144e9612fd0b34c45c699461a6334a715e23446c58cb6a164dcaf89714e2bc8792b11a28c8b96a0a727c9996b32c6f02e50b2cc49ccb2c228c4b88b14e2345785c8a734c4b4699ae21e29c5d9322d493))))))
(br 98
(br 94
(br 106
(k 8 24 0x28e21caf13a18c498d490210c672961644d8c31522dc14f5751527655c2752d21655425a57a7e2a68d9270930fa53cd314f4cc22a579861522ba5792e0b7505170af4ac9105f256538538c325e1249f85396e59ca592b0a72c28b89b89513629cc88a94844bd332ec4a44dc9593b0ba574c32260e25998d12949ca194b09346c8a8bba8e2565d8ae9a330e52cb5a5e2d6a783ea8209314e9492729e4ac978910872a44e8b225229e4896e27abc8bc8538b31f44e8554850f)
(br 56
(k 8 25 0x11706f09618649a1e15e4892d0934f45ec48ac2252be812261a5645c53ab204b5ec2110f07f22e56c9b8af2d24bc9e9612f24849588e0c45848b83164499a8e095a525e4a192130c8b97d129564a39330f4244aa9612f22f69593322e4b45916113a2346189119c2aa5793b2c242c2451753c1169783d29646c968af2f21e44088d0b2226b384592d22e59c4093f53c0d8312664845396e12616ea7917117254252a797924e4ac439464f4c9094a564f44a50f1745749789507d147244be83d14e21cbf2ce1b49f8518fe1a68b90f192204a784896e4cc2a829c45aa618ca596114653c615172162ba5f8b71865981165390223451af211a5c84dc9125657431955252122a788108719c3789486f30c51d2f15d4f49088b94f12cbc84594e2aa4f46194b2f22e50f2bd39)
(br 91
(k 7 25 0x11a1163d86f22e1fc4382d8ee0ee599221162082994a14432826e308530be56c948594e4bb059a2e4543091b27a4a49386d0d425e8b992272272aea1e0c25388ba6626645c87892216504979692ca6448a88b9794e4811171921bc999592aa4a48793d14e2665d8f21761360ec490522725c83d0be14eb08c9484266528931722e82451727a49c379792d25643192112644c0692921e4cc9d)
(br 51
(k 8 26 0x53d0b34d6114f21e299372b617c25e25a8b93f21ea79292bc0c46313324c244578770be2744592b1266182497625e24c7f0911025f824c97ac228e9092719243caa9291022aa4eaca09346d3d1212824389f837a5e15e9b88b2762428788da7a21e6193310f49c25490a2a12a324bf04113d675292562e88b92b28e5381f4690ee53c21cb30ca12e30c9d94f1761ec5993f0fe528b094e14a368258258d24685956126c498528b09662825f92214a53c998a70de30d5511b4f426e17c8b8bb0ee1ec3487f12a3093312624843c8ba8e17c43ca71262c8ae84a9372ce8b94f28212a2f8932bc10e8b87d2b62fc999921860c232461a6e43c43caf14129c499a90bebc86186f2b226c4984d8f62343b91b21e4f4488630d24fc3f8b314113f45caf2e407d25c3d85f164498bb20539)
(k 8 26 0x5f12e4acb295e27417cb927224c4d82f8c944c324ac89313a2945495328e1744b849afa266248c334c17cbf0a51164ac950a91644ec584585392ca2e4c89221642b8958b325c2785f89217c4e48592b22a226498b311530ca5aba15e17c771411fc1fc4e4af09e1dc1988b0be46c8aa2e0950fe5788d0ee1e84dd39226438d4a425f41ac3b897a42164c9147122234458790ee0be3d85d0fe5f49084889d15242cc90aea794608b4e42f94e12642c4ec7b0c62cc4d889851a2e5ac1f90e1dc618430aa4fc0be2695e4cc4fca71170740be3d86a12e28c492ce5d90f)))))
(br 139
(br 106
(k 7 24 0x25e489a6174409332fe58c21cb311e1ac318578811222252b12d5f42bc2cc973025344949d3244b4538af1228a84694217151c7b06488d51c50a42192618324c308b0a11dd7116151ca886b166484b70af12a5e4750b310238231979242454a694111a4cc5b8c3097224bb0a096b2fa454a68a72ec64891181484a9)
(br 100
(k 8 25 0x9259809290947584a51616446b84dd212bc1664a96d5444b55902546b8c30ee2eca52b22bd610be44c18d914e42bc3a87909a6442c98508f1f471021d2d584b685f32235c579221222548115d03f94a654b6912164ac8715e425e9684ba722ec2cc8f1ae3684dc968715b51501692e1bc3f8d31ae24c578b31155b4408590be1c54d0598af24430c9722a614a696e2ba5a83b8b712630c898952741b4a915312e4e4478bb0d24bc528a88a88ae0af23c4b8fa4ec0fe2e94f51c24cb5122ae835ca51a62ccbe9752da2452d0715344e4aea4208aad825ca51661e45a8910b26180fa29451aba1142a8a890244af214a5442c8c312a4849d05d0e21f4a90c32dd25)
(br 97
(k 8 33 0x34916ae81dca89412b6b08430a5052ac234c5a84d19a6143c92d1dc0b86218c43823c859330d25289310e6148b2b2338ae81227221c4b88a0675351513f0672942d1391642ccb70a784fc774e445266146a0991035454114b309623c5292202191e95ada25a634a8a4a05aa9a4ed2b282494c79512fa164494b76b421c28c488862941689715d5044e45915d56c928ea2ba1262452d2c646c999510b24fc92b320ce1220b22786b10e224af89d12e5b8b516627e4e4a70a54ac19c8f0a51d4295770be36822ca50751dc5b85927e0eaaca422a411e10d370d6494b38495631215849fa5e14c5381f88f16ead89b9614ac2da9bab255c24c590168ee369332761614fc33a3bac64ec4b8b6146bb83308e57cbb)
(br 82
(k 8 23 0xf618c9d8af21621c0d31fcad8a122c2d86d0ee242578950952ee1b5250934dc2d09114f0b4b30469a64b89b8234af08e16c2d13957c1849704a92e299852665d93f11e04a9465783f0699ae4944a8a11fc0b422cd314c4785188f2cc2545088b21c2545c85325c42c911391ae368498b326e25c254a32ec234508652ba28c438c39ae1e42d8910d71b4775841fc579530792cc6994e11618c58d610b62cc4b9331025b84a8b68a780b35ca307f2ec254a792b1ec42c499a612a5386b82d9764085d8da22628c18c752dc2f25795211e598e08b310254c6989311228c54922a585ac8b0fa5349095314e34c2a6484d71223d85d2c21123189302989714e6992a0af254a309514e2dc6d0b709128c7703692235c8f15205792a1745c93311222c4990b11e28c23c1f0a61123f88590e338b72cc6f)
(k 8 26 0x3f80de45a724fca5a2617c578a113a1442e88f07a0af28ca792f27e52c478a12766b84b9851463a840a6608b2344ea4216c0973348b2b235c5083d0963589f8af2be16c4b9a32ec0a65186b1764cc4789713a2846309104d1ad2446693928c15e3187f2ec408b511e2c635c9d266176468a793929c770a3a9a1169c9250c65844b8da0ee2722297f08e174af9130968ee48414915282175371a72742843d8af25e9283b8a112c12c3716a13f4e4a705d5b411a12c1985b2be44ca108e5d84892e15e5192602289713a3f93307223c2890b244b3)))))
(br 144
(br 97
(k 8 27 0x6f172508af05b50f174239521ec21e0f4a907d21c3b93911a4b44792604bada43c6f0ee1d45c8c60a91722752b04e4e44688715e61c2983d56421c959591b443ca708f02d08e43cd593325a9781b48f13a5b49688d0f224c518a117211e2690f02209c3e8de0f4358531252bc5394a12656408e8787a1c43b8af10f14c23c448c621e138bf15321c295392d65983349d0ee21e448b914d1729c92d0b92345096e10e5d8928929121344e83c9962dc2248f2b628cc9)
(br 91
(k 7 21 0x998da5749492d2b250c4693904694a21e5c897a5a14a6b8574d756c658968b911ab683986325c2b2a39260e60f251a4a1371d53322c494878595542945fc6d0973341d88d2ec5e44492d29a5641e4b914635c1ea8219524ca1845b0256493845a9e0e6c183294618c1e93327435c294631721464685308b1ccc196d0ee0f44e90f1bc2845288d10f12c668a32ee2ec9994e16d09d0850f19a4b42b966081494c9)
(k 8 25 0x14d0671525342a50b1f42bd4f1552b64785996124a5356d14610b4cd5912529a6443692d146224b089292a978928c228e2043d88926e2e435ca792a24a34c8709b1dc1162e9460ba4e8928752a415222d2535a20453d4d2d623caf0aaa5e175330952ec1ec34c549a31ae5fcc084d0812552f137614ad8b91610f65fcaf8b9092bc84a9263e852ca0a4a116a693f2e253cac84ab1257cc29614b454c2549329e1344e8a31724ccb30b08b315e1855d2f25d4d698d29a2741664a9165045ca161664ac1468599227e5d8d75b423ca7294104a688789d11e2bd8132a0ce858751760d32a44e88589309634c3a9610b21ec5d88b0c23e836ab20fa5845d10f29d5d057ab2508a68cb14e4bca38aa0775e52d35442c4587b3465fc2f87113a28422c4090b10b564af0d529c1f4cb16b17649c9982d2825e42bc65ab24989988b2e442ca698567412e5288f14e2bc658bb0eac8885ada4682ed2516623ccd)))
(br 149
(br 97
(k 8 26 0x2940ba528458528de2356109d0f4494751222ec5a8ae9461ec5391e0ae91226e4e8912ccbf9530f605c169a325e4984988a08f1b5590731646484bc508979725b424d3b10f57c5991655c968632b2324c18571764cc5392710f252088a98a64b850831ab225c5a96d0ea236518a70f65f8928379250933068a887a724fcb79412b24a4b30cb4bc495772365782de45a2a4f4a1941252164ab892a662fe9c8d308f46c1652714e4fc7709792e0d6579772665c43d8a30ee4fc25d2709d2f65383eb4246c2748dab214e3243ea2a294a9)
(k 8 22 0x1b40d71bc3d8a322c3b849a1eae857952528528459ae40897976036895574c296d19a5292d27a2ec6119612916128c409390af4eca512f5e424cbb28212654871093152534398bb1a6504bb91e1526583d89308123c6bad29284e52f13a5b4a99471461a4378af13f35cb508f02baa66496608f2cca986495215d4bc3d8c7aa646c8a92d29a5b4b88a1122504af0935642a44fc9351cd51251254bcbf10f03d8932942c8a10972e48d9162ec478b5196468878af16a2a49f88f29c1a622cbf92d29a19c4d8de4fd33))
(br 70
(k 1 0 0x0)
(br 69
(k 6 24 0x930a71470d51472447f13630d3f0ba1aa2588709114e504478cb172348b1ae22a64a848a6621e24a618ce1aa96810e37aa65ac9989125a899661228a861a160a70de3388f1a627e6184b16e5287b0914bc6b875)
(br 159
(k 8 28 0x17e21e2de24da31725c4ac9270ee5044895530c5545fa76087a4a4996f043324af1130fa3f89e9330fa14c1f4bf21e2d4a793621e24cac8812aa26c3d94e0bf1262bc5ca5e564a085314e4789783b9865d85f450a528594712528e2a29790b2762daa0a9614152c4d94a0b5324b29610fa2e408799234d6d0af13c871761e43f92d2549c85b0209924488dabe2fc24c8f15d0a94cd0b0d50c9272858b921e14c9b0af2743254f0bb15253cce94d3025645789d5042a4a707d2445845787725253c999cf10b23c488a729412293849a7242ca093b15e2942952911e4cc1c52d24a12621e479a30e20e26485d16161c2c8bf1b449494aba13a24ca901e89d43c859332e249cac91b25a6a9861712aa4ec8989c9474945851b1394a45f92226e28e92a1e3545850b13621e37933061971244c92dcb3)
(k 8 28 0x1754a40faa389e92612634a4a17421c10e10ea3989254574a92d29281c93a6a959093534254bf02a45ca7a87986192a186a8498af0931fc348cd13a4ec5ca4a44caf8cb97e5ac30cb50a9194aca6e16a30d1516f06f11543c870fe5652706b53c09524d0f29a0de6194e089912274355251721a4408b529e87a8218617e43a6624a30c4b8a71723341644b89b14e2e47d4e416124cc796b2de4549993b19a18cac94f15e2a4c30fa1fc4a8812442ea34c8a92e24c6a8cd13a51c8d94d28221c324af42c0f24394621e504cb812a3390e5798329615cb791524e0d4248930378ce46c5486d29614c5d07d24e8594f26629ca5))))))))
(br 92
(br 94
(br 89
(k 7 21 0x4b80f94727a0a4ac89303ea5646c8b8de0ba14e3f8538fa25c418951220691f4a549c9993e14c458af06709c8de4b96b2664fc5296711620c489a613e4d81c51707d14a4fa161a60fe4990b21427c19c279492c63893912e13e3185312222cc3061a162954304f5472724f8912ba44c15c8b266272ce848ae25143288521e49c1e52108b294b7)
(br 161
(k 7 20 0x42871282a494f12d574938a7ad61620ca585474842442453908eac9530ce2ba5253b0504b727a899450b19228a9272425e433a5e053272998ba12e2a446c9121e61853d0b14f0ae5745d2662c44b8670ee1fc2c44b1a630c7d09d8f69586190f16e4fc858772942dc4b8b12662bcb096528e4e4a7)
(k 8 20 0x4ac4ad1725a2dc99895a4e43c34c4d8a31625d4878c314e27c214bf0b11353909315225c618379461711e49f0c312c5c56b0a329411a618ce14642824d3907f2943d87109320c468a90712bc589a61221a6244930bf19c24c831a91ec458cd11709f49c428835f449c5fa1e0912bc5f9451211756b10b1a62a43f94ace82f88594629c1bcc304b9a630c539262161749f0bf22c66854afa14e5284f8a943c2fd2762c7d01c49307220cbb8bf06a2c4c31a617ea382349f2bc24c698a942cb58588bf2144d849c3892d22a5248b97b2da42c4193e2661266193a2a44d8b213e53caf97729642c9f89b0fe43ca509e93a1e49988514a0e2548970770b24f82993619445c7f0910d4939212dd67)))
(br 97
(br 89
(k 7 18 0xb88958b24545a8a525a45c49c22aa6a56594a292d484ae94906f0691424295221e23d6308f1430ae95879086284548c616224c91085242494c289729218c8b847116574968b54e414a9082156b2be9e91524a21e2984ea2e0a543d6d187574969452dc11c908b513f2e2484b70b75141147d09118c2754927c25c4f8b71222750b)
(br 84
(k 6 19 0x2341ecb7164319591121424186903950c16491050c9292122e3d8932dc4b8771741a45093e1432f24686a32e6044709d08d2dc2e9431221dc11a5b90a3a84f96a2ec50ca509f8de20c458bb0ee2344e89713e2947d)
(k 8 28 0x318a51492444e47527e1162948f22a49c45d252da2165a93d17e11e4e86985a8de1749f95902685922c8f14249d2b011e528fa2443b9161643793d0ba0f44992711a4182dc9311e4fc2ba1e142538bb0b69392fa294acb0a4ec3892f28a4b4634b0aba27e9e86152b4542da95a1e2fe43ca0a4a09988f2dcaf87d106115171174fc5b4bca1e5ed710498b25c49c92d28a4fcac8b717167423a4e19663c32c59c8791525ed983e94e4f43891a5f4acaa616e29c5d8a51170745a87d0ea494a112716a1992349693b2668b8a313a2950b0b386f29a17c23cb71770cd6d00a2c23e8498b643c0bb2346714e24c3787311e5284514225e5049595324e5f42295d266bc83e8ea4e44185b8631062245090b11e4581648d08a3723e92e11e5183a8e211a23cb395d1a49289598b2752116112f1645087d0861bc2dd85256514338b55249f)))
(br 91
(br 139
(br 182
(k 6 18 0x29435c9f2f22424693b09a4ccb384489311625c269662449b8a48b251c5e46b8cd24a4dd4d0a713e3886b83d94a3284590a08f234a9)
(br 188
(k 7 21 0x12627c2681448b13a4785883a91e318650a311611a4f8239260cc5286f22613a234d30a518c5884589d214d7011c9f0a6b386a11a24c29c9d162134a109f12613e3f8ae94a2144b88f2cc1a64e8651422c4c597129e0f259963171334a281088d5842684f86a1422487104511a428388b10ea1dc4f9251429c8b208f27ca9)
(k 8 25 0x8d08d6148a8b328a1c41a818585294488451216d44848528e13a9b93b08513459c13a0e83525a2849d82e94a6b8b0a8e0ccb593705d1342942e90b08a5042c89d2cc0d4269221a5134a290aa48112528590ba4542284591a28442949584a287519a3285985d0a51dc2697d25a574508458ea2144f98b4e40d31dcd714a09d1d49f25e1aedc96b0664dc3789709d28422c5089f1541ec34c8b2ce504508ca1ae429390d70d71d44289104e2e81641ccd7104cd02899ad68c48d723c23cb349406a4687702954d1344fa9209a0d45d12d5f46d4ce99a0b2524228969ae184998668eac2842c6995f2965144497d52442cc2a5a5985288d4844b49c94728a484cbabab883a89f11a674a9)))
(br 82
(k 7 30 0x2360698792da5044f9ae2248b0c61241a87326626c1943b89b59c4b86f14e23c50a4221428c5088f1749c84ea1e1250a21e44293a0e84f8572d612c199712724cc4d81bd4105257cb593b0ca28c398370a635c8907922c428b108942cb302e96659ca188b13e548b38d723443c4d)
(k 8 31 0x8a598531160598de2e952134274b107b33429d2d28a1669c82cc8528a5749992f13e4b42eae20b3282928852b25c4d70855b422c2765dc5489b624a3a4a5c4a2859a721661166b8489525c4a28b8a7226c6f05392227a8787f28a9b859a5a12227427d0f2c4334bb92d21e1ec5309d42c21450c9d2e242ca292d27235d2f11b4554914903123c88926e26c478550fe4ea4a074a28652cc5495914913e388275251252ccae86f0f2ce84906a5b426842d4913e2e9712721dc5113f28223c2a50f24e35c4fc6f2f2454a29392e2134668ea27a574a292f0539264f8d7234104668a312618c2a83d29a5040215e48b1460d4614d707a29a9684e8de23c5789b125504d28a11d4598b10f2224166878d7174b88458b30d721e6690a10a99842a721122749f08529c1631e541143564589710ee21427c22d0f0deb08a111e2ea5491a09f26646943072494598d70bab6a422c648461)))
(br 158
(k 3 5 0x4ac5396b12727c50c85)
(br 82
(k 8 41 0xafa2e24e28222e02ea8218c9f9450d23e91708224c5385b276574238a112a1cc6711e1555f2660fa4e8b527c13e5049c91324e54c1993728d0b2cc54d25053216574b88951dc27c4a9360c624c8d04191e5494310b1ec9785191610b4849289322e2cc549a625a10b11a8bac2494958831a66345a88b09313e3383fa9e43c378699362745488f14e4b83f82be908fe0bc9784b47f1eca316a1264e85307f1744183f08b1bc8788f06f1264b8458aa03392623cd32342553f27611a5d825a3f88309e3389513a174a396f24a43c9f93b2cc2ec7707b11a5049f93b2722d49788324a2cc9093e25624a28c9f49c2d54335c2749390b28634c4d89711713a50ca09210ee29c879251364588d0832a485)
(k 7 17 0x23417e459a649cb6829c5987f45c1fc498de50c9390a22e34ca1927614084468b2266be84ea7611e2cc2cc9d42c22e1f48b292194be96d0ea1252d0a39ae23c2588b33424c51c4e8de12c29a4ea1626c9f06f2364ac9789324e29e4fc1ae698af11e12e2bd0b45c4dd2b4b45ac4999613924c23caf1174844d8579a612c458cb2342fc85069a924b533037ac26840697d09122c9587d3125a49989327495))))))
(br 146
(br 89
(br 91
(k 8 28 0xba0b62294d6246984d244938a494124e4e48b8b25442749f0244895245507218615c7103f93e6a84e88920445c4889f089154a693d14624cc905119a1549c9472ba27c408d50fe3689d8bb8ae45cb288128227d8109f9612a26694d27a50436ada0fe334850bba1e244a914915212643c5485717e2046a89f2744284e13f194d689f84d334d707106530e35c9126424452435c61b2a604948d5274a113f0cd27c6990f1ae5280a64e9170661640cb2a604ae8a9057334224a5192534274d505330c294a10d55ad21)
(br 97
(k 7 20 0x3e87116927e4e49693d306d984e92b484b68912760b48d224d7d31e574a0949112112ce8912a414da1037952b58938548891f42695d25a2446a99213a29c3799a0c907124c44aa659cc196b2aa112b186d292a881bca9132524274549265449c866922324264574a919a6a8ca09124ca10a908f6cca5)
(br 106
(k 7 23 0x14d5446989d6cc21c9531a4eca78698fe18c479890a95b4bb8cd09527c4d92713d0af0fe34c45aba1922a94d09a1b45bc699962745084f96d2d40ce3889609f26c5909f93e6684fa4e14716a2844e93d27e18d5132a5f46694143c0ba649521929daa619226c4f899a4e95825d47021cd32924a8992766486d0b229c1bd2b152274408a10a92d41fccd07f27c25c1b4a92ed17)
(k 8 29 0x2c64a8cd544a48af33212a3f92d1224f46592103334c2d4a30168d3574a683887f1321dc1f8891220d2478fa194579790b53351702792a4fc3494907a1fc448cd1764f822e5493319aa98692141f4bca4e17b54c9984f93f49d3b08709ca824fcbf94f12a6982baee2d42a4bb13f33451c3f8d22843349f0a92142a48f31249c3253b2941324cc028710fe21c5a83ea7a649360a9842887a4e3e81ead66241fc570a62da9492a484478af12e244a489396a648a10da2eca39170ba2a4a089d24c1264aca496b2549494707257403e4a9a61946689115222851d5109534c5a84d93e49d65))))
(br 107
(k 7 24 0xfe16e2ec2dca3177294a989352c319a50b620cb6866889897aa24a49c93b0ae22ecb8652ee296518912da504b727a4085b97e49c284518cd27c13b27c5f9924847d0631461cc4b89b15e44c418bf13e64c5095322c4bc27cbf4ac2942751719269826d2b27e2844196b0fe34c658930bf4ec8b8af1512ec95)
(br 101
(k 8 34 0x8d809f2743d8af12ebd8770de1a47d3242e94114d49c448a12a44595109d34c29c9313d2dc43819227ca9274438a71764089695d29a4c82dd491b4324348ea0a14acaa9511324b4a695d0821f4d51270aeaaa274968a33244986b2a259cc58a110e4a81f4c492b1a63544a82d52493b021535ec938548c3274a09650a153453493054986c092d28e15e2fcd304e8aa224b74841923e89510e22c4095d2761526a8af176252a38b75b42fc458871322dc6a96a0352dccd)
(br 77
(k 6 22 0x25e44c518a98b6a42524898485535dc5189096e2a63589d25225ebc992102b589e92f11e4b49389d1469597e2845a8af1a624c6a8a5)
(br 74
(k 5 27 0x2a4a496d276544448630e21344b8991761fca38ae97d5549689793a28cbf1a662c498af16a2846a917)
(br 83
(k 8 29 0x21e2a24f8d214ca48a10a956c2849330c56c5ac6a8350d652c4787b10e548531b430c4f8ee264528cd22e0949861bc3593728e44c5190f06d24d5b0ad9aa2156b0d50cace8a3a2e1424c939117334334d99760949424f94a5b89f8bb61c0ca4b42a87d13254cd519a29424e3993e3f85d96a152578a886a96a16e4e9390d62265287d24e214a99022422a451d1722c27e4f4a913a1349687d2f66845a88119a2643f8a5116958524c328e4ac8b9a613e1524292b07234c3d96d13209d284b719a2d4bf)
(k 8 26 0x892a427a429221525087f2ba0641684ea421d430c2a49d10430d6d0938448a12dc5d9392521fca3a7e064ae9321523484e9490e2134bc92132416909d5244b88f324449790ea574a09892da264a909d28e908978fe2ec578459422047d013e2749089714654cc495d6f4d489db2a5b4c911e54947112284d086d10295857861aaa1864892b34c4fc1b4224c90a61344896e1c43f8a1256668324a910254cbcaa20ba4a44c86907243c9c9a12ce1492a57d2a223c2385496d2dcb5)))))))
(br 80
(br 176
(br 74
(k 5 16 0x15d0b145cd70a527c5188f14329c5accb29e35438858a4e1969e89d1450fa5f8b5)
(br 89
(k 8 25 0xcd51c32cb725619a258390b7174335510bf89395127a5893ea993b13a1468b9431361c43185baba24e5a84fa1626449845cb12ec264bf13d2fa1226684389f20c6582294e24e3895d1794b4a882993a24c10a93833a165285284f90a8b83e8a526414a9691b24e26e90939276514b713f0c62a6298270e224ca293b2925748ba561265ac1c8a522e10cb530c26e6183f94e574389492c621ea19472d644c4193b2a226c20d0b22e24215d0b49f2dcd5)
(k 8 36 0x14748451d4325a20c488b51762945b82948d29a1864886f126564c18991aa5aca38b12a657caa90f2865389b2764f422c5fa5608d12d2ec579211168b86f132214b594f1462743e85d96a14aa488313650caf93d27654c958cd1962fc589ae42c93827214ea7953302af9af2e625c879872ce55c5d8ada7e454aa8b8a7a09c57d452924ec97986196588af1ae2d42dc9092b19a51cbf2ba1aa2949b0b7186b1830d4d2ba2c45785d2c62d43e9531aa8b85393f28e45c8305da5a46d5108542c9f)))
(br 164
(br 106
(k 6 15 0x2a22661c432c498fe2dc9e9150891749f03faa241830c7750c20d0b0932443a84da560449962e89530a5543b9ad14e5f4a68659061d4a9)
(k 8 29 0x2744f93d14e43c6592d07f14351ccd14a13ea88752b24ac3b8af0ba2d4388a90cd09112e4f44194f25e23c852722d6878a692125a4bc4793957c4e58911b5444bc2751b42c4857d1590855f4658cd3124b49f035075215290274a91bca706f2c442ca530c32c9792b0fa4cc5f90b2ba2d4388a920453cd704ccb1166668bf1525649b0bf2724cc8589d2ba1c4548b52540d71fc3d88f14e588a338a63cbe95d2b26245788596a2744a8a945c2a2659261ae2c417e33a1629c478a31861022c4cd27a26c54976027d3d214488a30ee164268de16227a56d1b2425f49485993a6189f8c24b4ae85f8ea1666b89093b25e6543293727257496a2e2725a8428d751422427cd721e5749793716a074409212265289e97624213d1b51b22627a9494525a45c5549d29cb7))
(br 139
(k 1 0 0x0)
(br 107
(k 4 11 0x13e2dc5289399a204a888d27e5ac458b5)
(br 91
(k 6 26 0xc35c4999224a4a796b061ae2c09474f43a8b513a0babe88113d5444bc4124213d2146a89f2c644c8593b28e43c27d211022423a88d132ac89f92f574a283694a27e5d84e99613abc92d)
(br 93
(k 3 4 0x12119a14e528b5)
(br 82
(k 5 25 0x48419c9f2fe4dca283930c238312a251c9d8992ba2543f90b12e26c4392f0f62bc3e88b)
(k 8 31 0x6199a9382728e538498fe1624fc0851f43552130c8d87f1961b5272d612b27661a7a27aa384b87f24cae89c83e9aaa88b888510e5aca79532ba2e824d27264b30c314e4e8a3021c4f8831fccb1864589f91a24e30cb5057ccb2c49b061a7a32c9095e04284b2cc2e9792564bc4695b30ca38b50f6a188993915e1144993f22a2444c95d42c0851bc6a93f30c4889f28a3061834ad272a622c999430c328aaf857891174355510b325650caf9c50ba94861a761223e84eafa2565a92f4f41f47508d51ca911b27e4a49c827ccb4acac9020b34849589f0155592144882e93e13e909a10fa152544a293963c24e5449c8de42c87af2166b598613e2c43f94e0fa4c885b0a1523a92d08b3341f4812ba12930c959472d4bf08304857d554a888702aa425f9621c48598d0ba2749592d07f5745188d0cb2bcac8a916a24495))))))))
(br 74
(br 164
(br 107
(k 6 21 0x27c544b33244791314a4bcb58a890e20c1fc631262da1c4948cb27a23c4992b08a6983889b19624c4e87b25e34d5d0c20fa2d4a315e1625d81ecb550c5f88b)
(br 101
(k 6 16 0x54cb32562fc518bb15e126539330b31462bc5393919252c3a94f256698578b12aa4cd2f16a4ec29c648d52ce548b692d0b34cd51)
(br 95
(k 7 30 0x3e8598492f4449892a24b49e873042cb32c48b08525c3f812258a664d8998ba162258409765745782047d28c2f587085825a364bc2a86f21e5e96a1472d4245891c42d4588751461629993a2ba9585a92907b166589871364f8378458964785a952266ac80f81f4915742f553112164548b113a242b084e55313a50c851334f45199215227ca7)
(br 151
(k 1 0 0x0)
(br 61
(k 1 1 0x9f)
(k 8 28 0x21654cb598f276354a288f17d2160d54b55103f97a2488aa7627495a2e28e13e8b81fd3b32423c6488593e2955d129256878b089489e4f48daa23e8338bd21e2a23c8a52d661c9e89d08b9a50bd4a49c92b2aa21c3693e4f44e96b0c62955f12b2ec478aa06d0bb1f412c971514dca596f2fe12ea7809027aa2378a78a612ea982590e2750b4cc0e2a893f25646c5189d21e53c5288f21624ca910b0d52e24e51729e1c4b390f0de544af12b21e54c8d89d1522944b85700e2c4a894e15e45821d1711b06aa9e96833a5216ca294b1063793d0874fc1bc0cd392bc1024384b1242c48ba6617a25a53c4e93d0fa4fc538912c48b0a990e1b49f93325229ca50c914a478a98af4acd313312e23c589591a63243195314e43cc3a865983248da162365492b0c945c42c9304f54423cbb1625a88583e8672b63548d95303e93f324ac98f0da4b54f0c620c9985da161242d4850c24f89692e1265794314634c9b))))))
(br 139
(k 1 0 0x0)
(br 158
(k 7 24 0x136136998a88b509b2be5747d11e5983251b2566a8a31531aa538aea8e28e5d93e50c5488d153059a765f94711a252af85da264385e95e27654d6b09d86496a0ce3255d0ca29c8a96623c2cc999472762a447a56234518b695e498899a60a733a959132a22568d83d95253ccb15d0b5324a897d0bd5ac9989329e3552f029cb54ad2709393f0c62fca392f2d66495d12622cd7)
(k 8 23 0x9329cb588a92928e4ec9797d28634ca893914a2a53329e09f11b0fa2da8a8a521ea9a5259c57452b120590e294ad22e2c09611615f4665590d312b575392a219634cb590b2faa289391b4fc24c9d2cc2ec4f8a3834d471f42fe3ea162c6c6849b0e53c0049f03e9920da4cada2da2696509f274b325e16132c2bc9d06a1245d8992725889c89c9922643897e90827453818ad64fc95a8e2ba9d83e86f2bc2fd871215949c8ae93627234d3313b5646488589128e46cac84b13a28c5386b0fe4f8a512653c21621626d332be4fc9f19151c298c890e09f57c9b90b5ec19c8792b12245851d53122654a195f352624b0aca11c2669491314e654ac9272c259539085a6650cafa76106252a39331225149dad614e2663794712e4dc4588795e4e43258b0a64ed4f2cc2ba8589b2664bc3d9765e89f89c94f2f661ca189f27e1c52124e28eb58908c235222438a5622cd7))))
(br 68
(br 76
(k 1 0 0x0)
(br 164
(br 89
(k 8 26 0x17622e2489b2a64ec8d8930e22146584d96a2fc9e88b89d1962145f87d2a46185293e25a6b82eca52442444e81889d35c9e86d10a2a4408d52dc1745283313a30d2b09d0854f4aea1e23645c489471515d44287121e354cd0698572e20cca1aee58466866aa64ec4d88b93e594335471260b25b90f16a1b44284527a9c824c52ada2166196721e4ec2295d0d52044b5410d54f44f85496e15248a2a1172943e89f14722e5d8bf19616e6186d1893344999d2c21c45482990a9089093f05330c4f89b1a654426d1b27642c89890afa11461d331430b727c858912ba34c6d16a2a6574710428da8a899842a369e85b49e85d2a23348d8a61fcd5022a37ada4ac9989b3544989f09f1f42288b98622e898669460da8593d4b4c9)
(k 7 24 0x13d2dc9089d10e26c6487d09d16e17e5053d25a53cae8910ea5b42446487d2a6544cd2561864193e1925184f9ae1964986b9022bc5286597614a2dcb50668a32dcae92b13a20c0665b95e0bb2dcb509d34c3687d45c27c2a490aaa0a22c9430da2042dc9d0b72d42d47129c22e538b50a3ada2dc4d8bb33a5f49e92f0ea2442e952324d5))
(k 6 22 0x2564b89f27e4bcc928e186548648fe13e488599462ec2cc9b1a62bc4cc5a94110e574a3842952204bf16b1aa4b43693929c2d46591a1862566493a2fa2cc8b09f25e2bc4d95d28e4b44589d26646c5a90f2dc27cd7)))
(k 8 33 0x14d10a2444596125a12c9c8b51020bd95528228ca88a3aa62d6ce83946c979130bdb6253461a1e5487f0bd204b09392fc2da30c9d92f2f54314721eaf8b591a27246c539a61392f4bb0bb1866a85e4a197e44d2b06f0fe25c5d88d27212c2e95d2a221cb58d532c32c618632ba5ac4889d0fe2ec5a92609f90f25ebd90a5849c92d1762bc3b8812265b4a79511aa2f4998b528634c499920351925487f11a24c8f054ca4afa12e649861868a87f28e17a89887abe0fe4985e8874b4958324be93929e46c7f25a4cc5a93e34cb30ad84f99634d2b0ee1fc5e86199323656cc19133361dc518d324c9994f0c329c409290c91ec4392f04f91b30d7d0c35ad270932d608f2d4939c5252674de94d152244b592d10a648378c924e9982cc5e992574ad89711e28c1c8d32d6a7849a8213e588810b127446849cb31266a88b15329c9b0930b3324d7))))))))
(br 133
(br 134
(br 94
(br 190
(k 8 35 0xa7845c8501c9061c4288b50920cc2b84192622e3f8bb1332b4338772be3e85a8831624cc872cc29845caf0b60ec8b0852345482cc7d0fe4b88b8be15a69857ab616a25c4687b0c624c3a84c46911a4f88b9760ad27d330999662d4458af18427d4f052d4716a5994632a1f4b10ad34c9507d069254318511620e44d03aa2e2a4b704aaea214b28a595e2ca5b98529a2d28a92713316e909720e228c3349f30c30c4a8699871525796b29a152a589714b2b49393331425c5c8ad16a4d84185d4952ee214b294b25aa49272424cc19cd30be1fc6198116e2721c48a94d2425d9630b326c3a9020a3b2a4587929a614ba83ea2a1fc22c9392e2662684285d2e44c4968965e4266a396a14916a4f8b90a61c85aa7203396a4a90210a25cc30873142d4af06193e5489b08a8ba61c418793025189993b29647c8a927272aa84cc9530e28c9393907a5e425a99ae2568b68b52dcbf)
(br 184
(k 8 24 0x1324844193926627613b4cc7d2de4dc5b8af23664c2dc8b121264b3099a420b327d2d0fe2d68d85b16e1d44f11b2d413e998630f628c5a85a9269385692d16e4cc4a89f17c4ccd30b912d2bc3f93613e5245c8a315e61863d4f1866281fcb309f30c5ad4f57c2d4a7890ad68f8b584cd4b2ce334588b5146bc8b70b21fc810b79692c66146285b977106254909630ba8a9811152045c8cd4cc4842051b2aa12cc31334e428e90b2a29a454bb8692da604b194b2725a83094d2c257c9b8a32725b45c84b286a28b196128a554258d310650cc38a30c5204618330c35946555f1729685ba4e0815e51f12d14515522cc08960c69995307226c4284c96e5a4a689694b6149389689694b2d222c9b9495145d143242214a69552d254ccc94b5d4122a398a29220c2549120451cb50a1a5a20d1f5acbf)
(br 166
(k 7 22 0xa3aea9b8c329e5a45a843a9658452d331174c4c189984598621d2111b242b385852122e52c4fd67266176a798a10e2cc314af20424c599360a39161d5332765245a84b33a1fc9b88dad268cc38a3a724c4569792fc30d2709097e2cc9b89089f88b166299792d22b49ba8e2ec51d452b60754844d8fe1768b859a2a1a62fd275ac51c59d172964544fd3313615a4e4bf0bf5542b49884d10a4c88b97627e2cd2704d2d4b7)
(k 8 34 0x10a4fc61953484af94b2ae554ad94328a4ec9b94913116413e998c311a8a94f07f2925c8af0c328c5545c92626c5d89098a2c21215d4aa8bb26eb59334b408a92a1945dac21844d98f2f23384a9262e58909f15e3d851cc51725b81c9a508b4ccab98b176568554c349c1862cc4193f51c4b949147624b39832660922e49f0bb58c684a495b27e254c495a0852ccbb95723658ca58c325a66a2e28e314514519272fc9684db124084c456a662ec4857930a0ca1c9171861312b464c2548b2ccbc8c35ac2b493045966b48810ad26c5b896a6e56c99))))
(br 88
(br 184
(k 8 26 0x1172ec9b8b524e4a8d30f646c4c84590e5544ed150ea26c518af29a2dc0de8a97532a54cbe881096544a193923e2a624ea289906f1769c8455330b43489ca3e22a5b8a9a865a899972564bf14f16d24ea299a14223ca28b333234c8a94717645c4898628651caf95317212a4f87528a5d4ad95929a12a9ca420752545c86f0d317e1443a9c51742556102797e4c98504a8b922d750bf4542cd3904c85d1724a9851024e4ba9152ec1952ec459b12ea11c6989b2549c8fa49c518af2f22dc61a5a02e84b34c9392e51c518750fa26c4784796e27c4cc5b83a9a60e4ac91f2fc2fca2a2a0f64544893224c0da2582592a24c5b9765684784f15e534c286f0ad34c4891510a15e5b86d14621c4c8c31022d48d)
(k 8 31 0x13902b56731a5d8b39a653cb095b12d5b4bf9370b35d4a9856946166c291b15e15a5b89d0b313e42a2e27e9084f8d30b72b45788722c22d5513f2fc484698af1765845f9452868a92704a96d30a214bf1795144e94311a46c8a94f27245c518af2641144685f90a61856849c5ab0e67414d150d22449c8ad0991fc9097e2fe8b95b08505d0b21f45183f97e568af1862ccb90d317e2cd451332422bc5b88113e1d4bb0ad0da26c3e8831762a4b08871462d4578d32354d11f13e08a4397d32a53c45cb71362ec53c750b7264cd))
(k 8 30 0x268ad052d390b72843f8910431e44e8670c327c27ca916a26656899234aa85b8ad2fc30c4e9570f654c5489f122409635341d44f99a1723182963144793931e5b86b10e2b45a87f2348f8e609a09a57c8f87f12e4687d1122843b84c8c62a44094911e2e4a309920c1864fc8d0fe2e49691f13e26c5f97613f2dcd301a68d8bb22e5fcc313226c3c8832344f8b923e4b45f95e03c86f2be2bc479720f24f84695a18ab195506191a5d8b514616e4089b10ea692608a95a09a4897e1f4518bb10659895)))
(br 138
(br 139
(br 98
(k 7 22 0x21c5d8b094f26226e564a59315042bc5913429e619a93064cc585631a64c449a5e0762bc1705ba5ebf8358a50a40912bcbd1c41ec5b97226251c950c305b97a518d312a2a4478be0b35042f4932b42ceb693112f56c4c52105b5fc2cc5da6e6a8988a79764dd290a3116484548950d618c2c8b312634c6f12911e29e989412fe2965c5370b7322254a58be85353c52a5e25212a989850d8a62c897f564c9)
(br 92
(k 6 15 0x13e2b42bc2cd670b72422bc9f0b72c62158317952c97898852af22dc5195a5e84f8a39466185b8ad5640bd2dd6315e1bc6982552151c5096d14a468294b311e0b2568951862bcb108f13e5d8b5)
(k 8 30 0x1665d82760de9893e1dc17446c952fa478691872d4b30ea0ee4682b4b32da1bc4089111a2c49795e26227cbb32419256ca793b30a4dc97875122514b28b5176504ad2642ed4d0bb1f41fc254af0b28851752553129a10e9b8255750865789da5a6e4524389453124dca094d25a615a317f4cc2552907e13329298a4215a588b2a9659857b1613c4c45f0bb4bcad97a16b04b86e6495a2444496d1312645c4b292110e4681dcad11a12cbb0ca2823e89891e534378815e4484478c92965f44586f10224252c2f97a296448b525e6a81465d95a15a5e83b8a495e5f45d9913242786f11227647859a4215a9992f2522d4a50b114a0f22944b9662622585312228c3a85693e0854c45f09f11c278428934bc578648430a6294b48b511a1d4b189313e4783b9761bcb71310955f46a9410de23cb88b710a2944894d13256458ac230c2dc579212961bcac89314628e6187510258c4792f1324a44689f176254a1)))
(br 144
(br 98
(k 6 23 0x12e204ad97a1a652877136286174a68bb1526443388111251caf0af2cc998a097e1764784585c4612625e96e15e2c82bcbd3241165e85d8fa4a84ccc91bc324c3172296266564c91164c56d)
(k 8 43 0x1492e42aabc899a9210a14f6344b9670da1164f823b5621453cd30852dc2945d1434cc2142514957453ca90b952cad02a96e1445f8af26d410a62924a897b522f2388b8b225e8a6ab21a409f2665688f0ba5acba99514a2bc5b853133534a19455240fa56a4e254b892f0bd6a4be96215ac282944aa66b68a089711e27c5f8950674ccbb0b31761d4b1a5217a408598af16e5c4d485d0925f41496d0b22fcce8852ea114c906495a4485b87d1bc2dcac871226266b685d2522aaa68671061d43e8b133a214c28c9264214b695f11221c949712ba28cc28991922c45d8952342cc5d8a6825cb92f5330bd2fc2cd5d16e2244cac20564d3324990c21d4458872fa6542cc7d02bc99324bf17d2ec19144c9796d0e22e4a59832b4b70751bd310bb0b12fc468b928429424e51972324b68bb30c2ec3e94d11e284a19632521bcb8898a8e262998c319256cd5))
(br 94
(br 169
(k 7 21 0x518d32aa22c578a4a8e6b4ad97f27646c35e5bd312fe51c64a2613e2bcb11735d42263e8599169484b9872d415a2e4b32ea4a448881192314b1abe1162bc525754dc1492bcb495512a325312de5f4a695d2be3149b97514134d4b0c393e9984c5411492dc4cd7d13132444cc514719238893ab62969b81c5132b627ca487d12a948a4902252ba81c5312e4bf)
(k 8 34 0x13710644cad8713525ecb299129e4cc28d991656045294719256834afa1aab49890c92541fc5329a1469481c4b728e5344097e097a96d488b5c42b57714f25a24c25e50454afa98ac22aabc8a7824cd315e4b54717108e1745f94f14a534ad0af25a5fc339910af53cbb12f15e28c4b8bf28e5ec2e94b1765b82393125ea08999926285f8a395e354b505d85d946244358a53145987510627cc3096851c7f4c4ce9332e467444cb9162598bb2aa5140849510217e5ad711923541169694113e4eca28a284f92a998bb93b11c13e99af22babd8698b72965ac9ba9e06d116074548bb31e2dd411aa988529925683e881145624648e21922dc3e87112a34c2dc64a9e9385c85c97e6185786aa625a822cb32fe2ec408a52c6324514b728230d2952444c5ad552ce06d0c256b7252cc48499aa534595412ee5c451d611315e499))
(k 8 28 0xad22c1aa6497f12257c3f84c88153c4383793e15a3548506723628cb50532ec2364c97e192254a50c913b574c508722c5757d0a491b2b5410bb53421ca1044992968458324a697f2de5d4a494f0fea991b14a568459aa4b42fc530de5b96617e6186a8af2ea22c8993125a5f49492f1465044a89f17e3e8a49720ad0a529a254ba8d328aa484514122c254a10c953cb30de26425a5f53314a5aca78fa132295610a995a6a8af05695f1aa5997625a5c8c316a5888d))))
(br 150
(br 139
(br 98
(k 8 22 0xbd0d323e05ca59132941924796512659861a7e1664e97f05e94612e5990e12e3d84c54727e30c649aa09130ca10752e44bc4393f1aa23cad0d511a51c5c893064913276334518b9126598a525c458751423784e47712656c30d4714706b06c9c97a1462c84c5392442b24e4528912e64c4698ee5b4908591266484388b44c324b28b8a7247c508a504330c810909925b44991314a448258930c61bcac88f1124a82f5371921bc989130a5224498569aa5989c972578296e096612e6491f08f28c32463266234568518af24c47c531134bcbf8578972664ecab9472ce11caf8532fe6189b9420ee2bc4dc7508e14c5094a2e4bb0a31392c213c2c8532b6978578ee15e37851b0614b44d3f2e61222ecb98ad2da5c4a39374cc51c5186b17217c2786d2da25c948c927e618498c30de2bc8f09f91a0d69b9472ce11aad877186408b388127e51cb99311134dd7f0912ccb7)
(br 97
(k 2 3 0xea4f8cd)
(br 86
(br 182
(k 8 22 0x4685d99127210e5297a14612cbf83517a154399921763b85d87e0c65c9650be059aca23ebe9771925e9712b218caf08981b92a1e4bb0612c4544a517a6a85fca297a56cc6965266564b197111a458062484872cccd0af0971845294511a1f4b39512e2564a085e99222c4dcb134c14a59859992564468952ca2c4b88b919a4f84fcb308d22cc59670be27c2c5450ee4c4b709104397a24c698aa1f4529312b23344f8a296e2c4990d088f282b28891625c416e50565184514698af2e22ec478632340dc234d51dc2f49f0589aa5dcaf91f12e28c4f8951663348b0fa32459)
(k 8 24 0x2e4bd1412b65b828cb1262235751495f44c44c54519aa685b88f3425f44386310624cae8a315e2ce5e8cd176528418b91415251f0b12625982342948b2dcae8cd2622ed590af07752c5886d13e34c5999216e2cc5d8a511a16e478bd0c2292c88aeb7225e4b88b073634589aa06a9162c86d3326142e87531a68c16626e4fd131644189f2422444597a16e979712b6114ac8a5594149514d513e34c184d097a29427cb11163342ecb92ca4a8be8af2e256423cb111a3342bcc91451921944a88d28c2bc8b0af4bc324d32cabb899))
(k 7 32 0x952da6242886d29a1c4949492cc409592e22743d89928228c9c89311a1d4489630fa27c1a4c494d02a8b951451410d650b22cab695d2c255ca59892524a96615e3a82524a966a48be90213151c389aa2ca5e4b391f58c2e49494129a1ec3a8912c62ec4b94a28a30a3a8a52921ac6a8bb2dcbd09523c6f4524bd14a1843b8b715e6483a8cd1aa588b88c91161ec9c8a494a58c5189f1a61f44987511a26457941224524a1))))
(br 144
(br 98
(k 7 20 0x4fca383c97e12a979552b212f2dc51d3f11e554ac8a612a6488916d11a114da98933a44cc28812b22e4baa822f2578254c91bcbd82cc5f91f06f2dd470bd057ada468a314a34c4991f142568bc8b223e16e9988e4a415ab28a5504449160bfa8e21ca18a51462fea6aba5044488f2524cc7d05e4a6a8e5055b27e68c9896d112584648b3172618458b715a1925989790247c73)
(br 160
(k 7 26 0x2da47c418bf0c61dc5185c97a0d489a8a174a495a1b42285b86acb908a1a4298992f42694a0ad11ca19891622642e99d30a5242c88f0e620c6516d13e50cb3887362624ce85c94a13e5f94d09f5243389911e1cc4d8fa2045b42ba5293e164b305297a5d84c91219b0af2f56d14658cb898b2b2114ca8591762dc2986f11a6744c8bf3244e8c3)
(br 86
(k 8 30 0xb2955372d58b6abe44cad95905894709a57d79296694c28cd14a354d198705b48996512d7125e2dca3b562542e8711124c84589f5342f46a8ee5743565fc27e69a9a458bb52431a51c8b2aae08b58b71a646852d5d30e254b888d2fa4fc6a9592ca6484d851caf9492aa5e8c6a9a5644dad63248d91f0d55745654b1451923ea620a1aaa694ae9772fa234c2ada534d484a8bf16e9894709891aac84a94a322978ac8a55245547d4cc5546494605144497e6156b11a2bc369165345d85d0ca266528b8aca4c4b9)
(k 8 26 0xa584586a9325943aad604192a5e8598932643a8cd1291aaae8254cd1bc2655b5541a44c8d50fa4e857422cbf2f43b8652b225ca1859a9a4a44789f9aa9988109fa665282bcd32841322fd5536a56c51962262c2822c989652f458ada17e2ba9493128a17a5888f0b326cb194d2b2324378a15240991c5312dc1422c4d50ea2f4478815e41426a89d30634c5188f1623244f96d17a1d4ad9862342ea13e52d611465e86f186524bc95909997a588bb2e42fc89))))
(br 148
(k 6 27 0x25432499857c9798934615e57d6d13f47d5d2262aa4ec998a516e56d3708b5945b557314a194532214a3254902ed491f4525555ac28c9798614a2e94d2f4554b104598a6a838932113165410648d516eae8c3334524a1)
(br 97
(k 5 19 0xb314aac8971765044c8af17e4bc5188d31a5dc588b911657427e9888128e634bb85c946574bd)
(br 147
(k 6 20 0x16e2ca2b2132b89395043888919211e6289d1025253f0a4a82234488971022249889d0bd3147d0a61bc5085692a554668d5)
(br 94
(k 8 28 0xb1a6250c529452ae634589912ee5acb08b5ae25545acafa922ca2fa3ea962ba1f5371492aa978b885955d4e4aa96b5e424c599aa17e298a4972052cae8911363fada1acad2b66449c84588720cb08b193f0a495aae89b1d42b617c97aba628b88ad5543145d8b3292174528a65146aa3e2aa29421cb08530d226c668a317e4bcb889f5749905c57b5749c8d534e32422c324aa92f28e2bc4c9710335dc1f56334e62d5d08b0c906922d5d06a27258cbb85d316515712fc18abe85d262264d31492b46aa3e27eb28b92542724d96527e0bc3f9450962febb852d3f14a174a498d504b083c88b2e4574992dc50460c7f2b68d8644988628ad16e5dca5aca5ad1312f25c2b4b914129a5154909527d33)
(k 7 29 0x133554a097f15e34c3b93129a5d4b28478af1a65284c9aa568264ac966284a492a1321aa64aba1928d8530de20402597e50ca38270ee2bc3f91b0ca1449d9672ca5342b9412ba24c5295a59916282574458811266282829f8970d257440a2629221c349122949887113251c4e94d27627c508af25e27e5744097e5b85d9462345c82651f16e354cd)))))))
(br 106
(br 144
(k 8 26 0x5683e8ad2f46442f4569472cc17659a660692f44c95936a98aaa0fabc82c6be97ad184c9930b322c9986f5fc2b4645310de1f4d192e0a2913554952c412d5b0b131249c53d292b24cc4086f11ea4899898b220d311a20d310f25c5a31555dc2ed8d0be0b44286f0b22c42b497057afeb095b5341064a89d176204588a50972b4cd04595a4d84a495095252524bfaba184c9149106618524334830731f42e89d155574c184b95a19434c7f2cc3d89b2c623c3a9420b583fa9225cc89132e245898a2e5685e8ca13a508aaab622e2f85693614c378c3192584b714725e0512b4c88954c4b0856ae229653c1d49fabe322bc8a1ae628ab299316e17cbb13f1bc5853319208b2cc22c6995a3242f8568c925c2b43e93615a4bcb589d0fa5784a55d56c53c1f5a92d6644548b72ed5514711a2b65e8caaaa5643e8b314a2746493130cc5)
(k 8 28 0x4fcc516e54c3788b1423244c8b5122016e56aca5d4a78b51665e88fa8e2a4a6a8a2269485e99a5641372f4af86f1422d51323e9784c94d34c51d531223249397f4c4226ae82bc992765e8ae9762ba698caace53c9988f1335946695912e2dc5d4588cd4a423c568972ba5dc4d8a51132dcbc9612e21e4ac8cd1624ec8b13f16e50853c952b62d4589132962849f88711e938aea5e2caa889f9332ae2669394523e2d439889142544a91295341bc44cb38b115a3e82552922c97898a4e224508b72f2a4aaa19217a9792730c4c43145991f0b32bc2f93729256cb88598b595e4a87955458a3622612e4ccb18ad10a47c2c2598a129a043966534548b75148515aa3983056ac6978598bb3342cd511515fc19a5987516e37891192988b123652d17))
(br 164
(k 1 0 0x0)
(br 100
(k 1 0 0x0)
(br 88
(k 4 9 0x1661724f9290ad2aa5b8c317a5d45a881)
(br 152
(k 8 29 0x3348d03718a2ec3596e34c578a294224c478831362b54d2822fc5989515205d92f0d2628750fe26e5b9912960ad45c998931522d43145d2c28982fa568af45c548b50fe3883492a22e096578931461fc5a8ce26c314b917e1432b4b2aa612a4189f03892f32abe8c3126126a697926627c4d8b916a52c5f8514e42b52751445d1b01c4bb28e20c4f84197226c45cad0515e4548334b953d452661a52100a32b49984b1a68985d27e53c61961296534c50c52c28ba8a5048faba18a254166a2ad654c4991f136245292f415aa28a11122545a9172b24c8484aeafa2a6a689b14d0d227cae8892dc508ad0de0b5534ae9472645753f152654b29590ad50555)
(br 90
(k 4 12 0x12e5ccad9371862f44a8991062a45293f)
(br 74
(k 5 21 0x2e209322e21c19c3c92e2146988b1392fcc508a185292c2252b288312f51c4f85fa662e44c8ad)
(br 79
(k 2 2 0x5c8a1)
(br 76
(k 1 1 0x117)
(br 97
(k 7 35 0x9cada6bcaaa9e1d4c78d32ca50437959126284548a50714fc23cb92b62824fd47484322bca5e4ec9989ca4e15517c2687133428a9494725e504bfaba22e9b98a244418ac817a9ca8a2ec2347119c548b916e23c5f8692aa20d6102ed41314890b746c4dc9d)
(k 8 30 0x948a3314b095515a2f45f9371061f44885c81645693325c4289325e584519550b703aa42554af24e0b6a522dd3945c2dc610a08792bc9795a146299332f418421d171022b4319332ec51c5b9330de16e498ee4dc25cb90948bd176134b094d19a5644283d1261f4b5a425545686726c2b45d8a0aaa5498a11a478155484c530a1741e96d09619c25cad2c2155574b088128c9997a23c5d97e20c09b2f451cc295a5549b98a20d3f514484226252388c88f22e419c810c547c9d856a4e4ccbd26ea296111e20c548912cc234891db2842f49d02ec226204af0af2ec4486f48447d3f08734c2b4b32c20d2338291726283a9524dd4514220ca5))))))))))))))
(br 139
(br 106
(br 98
(br 138
(k 8 23 0x4bc2a86186191f2eca50c32f48d85291610e11e5487912e114408bd116578578b20ba294458ce5cc2953307b51c21c4585917a15cb99470ce12f18c4898308e5fcaf94f0fe23cbb59c32425ca934c2dca10b690e176b093714a25a4dd710b222cb313329c2e2598d324a0aa5485b9162da47ca092d2bcba8a2a6229cad1634a44dc574a09765cca595333a2842dc528b30e229c2e9473525685db2a1412b5251252a651ca0a9a4a451d331924c5210bb0bd34ca59472622bd2b)
(br 146
(k 8 27 0x10ea3819c872422049b9870861aca588b08710210c358ea18c5952f2bc2942242cc950f610ea58c651c4884729e102618a92ec51c5dafe0ce27452c911bc1a6438970af0fa2743d881254978fe05b0f65d8a50de18c8f06f14a30c3d94e0c62045985da4222cb7047d2114e644c196d2ae574a88ce2d63a8a7a9623c5b97f5cc2c2b3844a964844847554c254528c4aba25257890a9a1a6978449862824884d08dafa5b4a902a4a52523588f05d30c3c89112a2244093a262244b732416e3b8bb12e23c8f8a592114a598bcae628a55c750f64c414a4b9a629cad09d92a2f66542bd414bc5ecc325229d2b0ad2da2ca15257a824acbf8bb17d25422cb71411454b4be90224252d5d15d4a513)
(br 150
(k 8 23 0x5784894e4a86d17a22c958750c22b42b85e8bfac2204a09512622b43b96616d2548d021c971843b88f11a3aea585f07e56d671311ec5b8df85983b94147cbb057a3e69846b2e2ca25c5b9672a268c25cd3282c182ecc195d5c4b0b224a45955b18c2cc6994b4cc4dca784aa966249496b0631bc3a92b0b332456c948816d42b6a2b52252ce89f89f96e99a260bd34c3b8b711697856c5ba5e4c4c30c31024cca58c914a284ce8a6a8e2b52105990e2daa38978972ec21852ac21ec484b708b1d4584bd102166378184ad1a64cd4b16734a5d42a99214e294504bd44c15ea5a561020d64588f14e17a5d85789716e2ec25ae22242ec7705eab6204539864889086f192534a395d4c579)
(k 7 25 0x349764a8a929aa2829d131bc5b8a113a2c2ae86b30646c1662f4618ae98d1635c4ad91f296a387b0bb65412e5ea82535452a614d2f2a3a7e0de9989d4849d8505214bc504c914d54447c254c8a8e0b353521113574c192f1925952909b8d311e29cad8b8a269091b2764ccb6897a3e544ad098859a265743d99b3064cc539371bca08c91022248d94b4ac59c91))))
(br 86
(br 146
(k 8 28 0xc9262244a381524387f16a274649471222ec3988991ea585cc7316c9884bc7311c514b3167504b708715214127e54a965743c8955b461c1dc9583594f654a993f25e2554b152a88634a296e6243e8a111e5bcc99a32562c6648a59660c6b685bae62d537051132504528910fa1cc648b525c29a5b94e0965a4489450c241818c770632a44857f2764bc30a3e18d0ee24451d130f213a9096e25c528830fa26418c2dca51061f44b96625418d1f0ae29cd30c91370772ecbfaa229c5a92f2264857709f11e0c6116b983687111621c448230ca514b312f2b6b196e0d62cc971375dc55d1f0772ec5cca7226264cd)
(br 168
(k 6 22 0x1763242cd312e22c45c4b70ca96e1a858b2216e1dcd34b4b488d2822ce2cc45838b2a2963d8af28227c5a80dcb33245b82d07f2c42cc589a6b68b1a5e5d4234ca8a733a2845a95d2825256529a2a4c2953)
(br 152
(k 7 25 0xc905989f2da63c58d5f12a4b5a311f3245785b91a2c864aba26447cbb012d1fcb39af594b986308d61cb70ae2265d98f3062a644d6f23e2c84e92125e25c4a94d1666982c992dc92b14551c28a29ab38b222c5389912a46c909472ba54828ea2ac65249d9335f40b71445e8a932a4cc8f8b20a296e5b5b95742dcd312a4ac4c9472823242d09ba5e48515)
(br 194
(k 5 21 0x292a29952ee47c1492dd152f20e4d096512a6548f89f5ac9f97d14a3248d92b11a50434d4d)
(br 84
(k 5 21 0x9089096f14e20cad97928e1cc4889d23e4cd4b2565f4a09952264fc4a92f)
(k 8 34 0xcf96e2d614a514e89c50ee624a99ad2cabc83b91e13e5085baba1f44b4cd2da1162f44f8af0b22843ea2a47c5a8bf9212ccbe92b28e16a64a922925d89692a0b73124548d87d11528a52d37192a48bd14956c8f89f1762924a85f14e2bc32a4b5490be2548d91f14e6983190625a898a4a7625a978fe25a31a14e23c3093f2f25892d2dc2cd7715e20c2422454914e698a9a5e514a5a9a2f24680b14dd4909a20cb30ee59c5b53325623421cb52ba4bc5d82cc1dca5ada5b93313220c4a84391a16e6986992e1222dcaf0990c92345393e0b3634635130aa4585d8c91a6bb8a284584f87916620c6106d29ca48995b45d83092a284b14b4524b38b388f28a1842c99d2f258a9a485710458af2d615ecf97f2ee51c8f8c913e9695329abd88a8c48b6b1a2445096e16e6481cb22264468e205ba8a57d492765049592f0b223569))))))
(br 89
(br 146
(k 8 28 0x5b41f4418c925247c644ae94a12a4c864ada12aa584194e1e4d31021a62544088b14e2a64b912129254590d34ac0723f93e07d34d4d06b038ace4a92926e504b48a5aba5344c97629634c544871b40faa394f25647c2c94206d2ec529412525f46986f2a6224268a10b220c0de32471534a912b2745442ce3889f21cb506f19207751c6492b2ca54caf0fe23c4e8b517689890986147192a586510e44c5496e005c9f5446486f11623c4b84b8761343e9a50b22542556d2264ec4e85094e3f9632ae28a0ce325892624fc4583f0c91fc9d94d13a2842c8e24accd)
(k 8 29 0x4fc9686984f8fe0a50871fd6d36a1a61e49f88b0d325c53caf08e23c4f834c351fc9504a9a6066258bb0f22bc478630e24a44d095252624650d32c42549d0cd1a65e80d49f16334ca118619a5dc508ee9684faa6242a682997f504b4a9215d089524d319223c618b529a2f51514d112548438d310a2745e86f13e5940de4f8fe2521a434cbd0c623c5449f1324a84cb1e28e2a637a9a0e29589687f15e214a089912d34cc90c94540c9534872a40ceb195315e15eb587f19a23c6189f10a274508698c62a4254c94844acbf843a8e23c5d8c915289a6204f99a21c98912534a287916244c32929242284b7))
(k 7 20 0x27cb728e9892b2a209f0592ec89131254254bd28e4ad2d2a611a4182dd132d40de8995e11a54857cbd152a68b107328411a245310cd16e2a4a1106204c30c32626985fcb72962d48f867096a2625a418c312e5d85495e2261b4d30c319a958698fa255251331332ec6993108130c1c4bd2562c515))))
(br 100
(br 98
(br 138
(k 8 25 0x2be16e2ae2a4a317c5d8b51662bc4794b2ba0af2f45995d25647cbb9d93464cc565c52964dc7115d14b2eabc88916a1b42e8a956c4b59d07162452853ca94940e25e8268bb2a4478ac94f34a604438ee1592a41b141294578a096652c1885d0b26745a92953453498a422622625e8ba93105d494ce8c2b12ae92a0a3534534a91667042c8b53522242e8952eab889497511e52c4391f0954dcb398116a4ec26ea6ae21592352d1292e261889092aa6534a5a422ce575791752a64849b89b8ba98ada10e06e6b9330da2e24b82929e54c548570612cc2ccb71312d4ad)
(br 150
(k 8 25 0x34c25cbb1862dc07d57589226234b89b515a38a9089995b5045b5750b0ababc8ba8b215a36828c57ac25f4711414c4890af24a0e25b8b3204294518ad09d255590714a44fc1dd2f534254bd0410872944885992e254978699ae1465b45995e2c25446905f30c2eab696e08d0fe2bd6d1c45855908714644c9789514a2cc3497a1895744a8a5494534619514c5390358772dc6993109d1fc2f4a50fa2243386d06f2042dcb315a254bb85191e14a6ac2c86d17a12e468330de2b43b89d15c15b4849485a05c40986146254d753c1371dc3795e18c30a16e3c87f0c215c1dcbb2f43488f15d30c4486328c24297a4a15e18c9d077186528b6a260ee568b68b20e23686184b91e40821ca30c657c5e8d30de1760bcaf13a1a68f8388fe44c568d75dc4c4528691ae1f44389d2557b)
(k 8 24 0xd2544a90a94a42a2988528528ba53c5aaba654b69210aa2424285985aa68b09311e4228a68b2097174810bea964848912224c1a42286f0c62425741c96d2dc4b85709730c25ca90b744c2bc619a64e852a720ba2cc2b9890872ec3189132a24c6b92a0ee23c2187f12244c198528ae1c43781a4a99662449792a0f22bc6304a90e3582cc8f24c254438a534c2bc5288a14a4e8a98af176548598b511e1666989d2146b8fa1261665b8570b30ae438529a62b6898528b707d24cd70a94bcad)))
(br 176
(k 6 25 0x1a4b316923cca9532262145d92f0d728c498971862bca91891944492d1530e669a4a16a5b86d0b5274af88d)
(br 107
(k 8 28 0x54c6108a264ad25e0bf92a8a9620ea668830ad2a64bc711414c42c48f0294ad1fc255151062649f0ad2bc13e0ea9691310e3344c95a2a4b70950b24e8255312d44bc651511a62647d05a95a45457ca52b6204549511315b441a9a0da34c5894125a2dca88a513a1f46694d4a42cc53433453c552de47c9788f2f644c579a9146104ad0732d429a9616e2d44714a16d2d4204cd0b64c4504a55442cc4fc8986311e5485b15e3e8c495125413a548a50672bc5b8cd1bc1f41f4b30a32bc8308512a1f44fca915e14c418b302d2648f86f10e244348504b3294979a622a274898a894a6446699b25e10669a529284b49895a5049c89114a1b44e9290ad2d4668810fa4684544a89f2b43a9531264ec9788f11a2644e93908d3345797b07f11a5043a8af5445246689d2dc335310952d489)
(br 70
(k 5 15 0xa90dc4384f9312dc4a88a8b72f4519391411d42286110a2d43e8a5)
(br 74
(k 6 18 0x2c42620ca928911fc42899094aa227c712421a45a8bd06f45427c969772924fc34898aa22d55f07f23c494478928fe294a906995113e569625992f)
(br 94
(k 5 21 0x27c1323f8751592dc428a91312bc4c5392fa292a68cb96b226ca95a1f4bd86994a1a6b692919a2ec5a865)
(k 8 27 0x1fca50faa485499111253c308d303306334caf10a1a69786996227c1412a6a591b05a4cc9b842a620c258816a5e8a8592dc15442b0a1143e9392a212d1a63f834c6d30a4dd5122656c9789715e5281129696610a9899a5689693a4a4194154a88668df8cd52cbb8870934bd891692a2bd83fa3e28c2dd312b417491197214534a515b26265d2122a0ad2d65e4a39510e24542999529a5bada0fe0b732aa58a514644cad33a14c8f86925e698598a88fe56c4e8450a623c378ca94d2621bc2996e1d43346990a65cbd88322a1a45909095a56c4f8530de09f2b47d10615c34898a5e2442b4cb97b12220c3e90a12f2b41d49313a14c4f8830d234c8703b8212b44f86923c2cca32a4294bb0cd30c295294941522b421c8f32e5ec4489314113e5b83495e0e26192f494b889892f15e225152d40e20635444b89f0fa6692d0f224cbe845132214a0a4a45481)))))))
(br 94
(br 98
(br 134
(k 8 25 0x12d27e2ec959331631614fc9b8a72de13459c9115a0e4408bb23e4cd3914d2665854b1316044fcb08852364cc56881296b285d97505129628e53d6727e4cd4d312a2854c37a4991a1a43d8a913a454235b51862b459c871394c4af03789257c6194e07e2b4b709636a2ca5dd4b2ec51c9d977272488af8b717630c6989887b1864e4af0bc2ec56ad62f2c089594527218642843aee454a5a9aac82ec510489a66041e4bb12d2cca9ab22b29c8519864cc97)
(br 138
(k 7 24 0x5289b9761bc45853c5d9465b89515228e2be6194e1531bcb3094946578538b721447c97b1217643826e519212965643585f1261b43d8a912a21d6110a1c45b8ba29e47c3f8b395e6984a48711a0bb21c9515269c5b85192f24453b2e1614c42425da9a2dca29410c41bc8f87f2961ac4a8a50b7079276a591f30e58c2a9765cc2dd531a6bd8578d312656c5b93316602ba9ea0a6e5682ec59ab21bcc19672962bd2b)
(br 150
(k 8 25 0x870ac9672421dc4089719c1bc348e25041f9660a721cbb13b1162826994a17621d2f0bb10e46cad8a72262444096b2664689c8198bb28c7b051a5e0be1c4598951fc9317914a24c5d8ea11325c468a50ea24cb90a71462c24b8b330c25c2f8d334e5ecb093a0971fca589d1a62cd2b0bb07f52c9998712e1668f8592624bc2f8d32b65684689306f12934c348930756142c8bb186505471974c410e5191312656846ac20aeac6388b310e24c5c96112f534568bb2446a48981f4bba525956d15d6445294d2b2146a0816c7f1ec28c8997213752c8d96358424451c7f4c4564c31654bc2ea5197d172294e48339021c57914712656a7228228c89a56578578a306e27e9c8972d629c5284b8a50a314ea58af2ec4e46f189272504c293106a272b2849048a822ca2614f44ca694524256497a5208d44cad03f879244b31654ccb7)
(k 8 24 0x53c1bc17cb706734c548a718629a5794f086989771390a0a26b68b230aad8a79472625d837a7e4ec9985f4bbac68f814ab22623524c57526e5649ca56282595610bb0862dc2a48515e164bb91f2564ecb09332d62f25acb08de204ac8a54bca58a38569393222962969c9672625d49f8670ad644c389710abc89c972b2898b2a2b629ac4ac215b584b291f30e52d590411392ca5b428c5995a34d7929aa084988b1461bc4289714e2b459846ac25b85d91f4a521))))
(br 92
(k 8 27 0x3a96e06534c348a313e57c1642b4651465b83c8da27427ca51221a6194998fa0de28aaf8b7272244b30650fa23471044c58af22c857a6220c3887d3123a829c7f14534d1f4b42fa1a4a49594b41bcd30f61f4235310349a6174909615749505ba9a428a905989f12e17c4992125e5b9b533a2c45391f0b21f44a8670379470a225c46ca32b652cbd93b25e2345488b27c488fe1463d84995a16e578a385f15e15aa784b96614a8f9331a34bc4c45334c2bcb293111a65c5197b16629c4f90609f2f2ac97b4ad1505889f33a20c3b8b3454548a50ba1c42353f2726180f24993e10a266c494d15aa393905b8aa334b30b75b45883c92a20c2de958b71062448d99726647cc193f2964e4d30b713120c4e46f1392c4488a6a562cab689f05351caf14b12a59434c5889f10a15e5696b2be51c5389696eac8832d2468c304d2a50d)
(br 86
(br 134
(k 7 19 0x752bcd302290a2649683f8ea29c9996e10e548518c6a9655c9593b26651c4983f90e2d654a2a1a60b20ccb715224c2cca30d30f25dc9d94715253c9897b23e57849a7e20c2dca7514ad82f88d0ea1044396209f0beaf97b11a0b25789914e4a820c99899a9a548b312a2c4bb)
(k 8 23 0x972924dcd307f21c294930d316621cb2a5a27e3b89785b92b2825945284b92a2144c9664f8a5a6626656c59a2623e418c182b91334ca30b3113166969630e219c499331061dcbb0afaca11ca797d29a1dc4f8832342cc0b4d311a1543899d02aa824c4b712d645210a4abe2dd3904b5652d654c97887164459a313247c428698b729aac8832fa27d7b0438b71fc21d3f09515c2dd7d09929451c5f14147c514712ee176165194b71062443e88b1465dc8f91a03e8831fcb327d6d13111310e5b89308217c3e88514a52444c7f29c2625b95226216e174a58952fa2649094d2b2624a49770fa53c4c45254b2563d869a3e2b69780f93e968a49522ccaf))
(k 8 24 0x2c45b4d997b1224ac5d9ad29e53428c59abe1a6a0a621d45283e84b8af2ca51c1ecb294e59c670b22ea564bb087244176329061a6428750b12d50d15f4a419c1bcd30ea2ec48877069a8e2ec4690e13c2f92f1312bc3d97b45404b23e214a994e9898921a1d448854d3121a4bc2990e11abd99a012a59453a5a198868332568a88a8922a65accd03792a534b286a2622c8a52cc7f26656c2f8771065ec5793e27e53c9c8bb0ea24429c830ee2ca2d4af13e2949794930c454498a30a330c2c86510a2d4459521660b328cac8bb434b39130bb334454912424a4a092f14a1d4b7))))
(br 74
(k 1 0 0x0)
(br 91
(br 134
(k 8 23 0x4f8652c4448a12ea08b2e45d9390d714e5885c8a715423c9b9672723b86b8e20ea968999321623285d8b12844e4a31124686b96633a2144c83ab125d4244b30aa272328710751dc28a268590e24097d1126680d32148d0f654d5905c8489ae57cd694d11e2a69faca5d42153917624cb1058a6e13e9687727e668498d35141534dc3b969594b894d13e154389660a7514328d309f62c4ca66568568d70ac95a54c6189d1722cc99a9a335310bb12d2664dcad0d2264618b89ae28c534812622cd150588a335c498c32d42cd2515913f1d44e51b1762e66b8ad09d4ccc5)
(br 76
(k 7 30 0x8a8a50650a28cd0e65cd4b11244c9789f1162965295a2961a8a32369296109f2842445696610c494a096d06629c4f9151bc2965691a21435c5a4a095a6a43893a1ae24a56a620ad26230c9c9415348a96a0cd534a0ae219a15a8aab209f2b4669620e228529)
(br 138
(k 8 23 0x10a4687333a2ed410c535ca58892c2494598a11312a4a4899891029c6d382225614b4a495d1412b434c8512d5b4948ae8ad494a50a517228c598c30d215a469710ad5b43884dc998a78c322c285530932b48d0c64942ec3186f2a630c488ad294244b331414a59a9226e59ca7891146174349412c2524928810e22849795214294a9a1412425c422c5995a29c29ca10b94dc408a495b1461ac4492111e5c4a98a726eb08c30ad1864ccbb2949493159411e224b90be29c358a112625c494c30b321430c8d0b928c5d9292621c49f0b908b134929292961dc14c3bb3e0ee52d2d0b94dc4098511a4c47512918a2b45296a04b96629cad2c217c27c2b48f1665c8568ba172328c311a1145d88116a2a4b1)
(br 146
(k 8 26 0xb91662281fc4888a0825684797225c458720da2882e5653222744fba22a20a25c9611426542d04fa964489c8c6a9abc828822ac242835c23cb9176645650b90e4538891a61a127cb32c229a50a420bb4844fc9d92f3022742112134c1446d0a694225c69ac22257d0908ca1662e442a961342249f1a42cca91652a2a480ca29c50a96b289d09a25c619020f61721dc59aca2844f96d0a12442688906b29c6f08117615a5c8c308f0d6398d31211724285d91211e35ca90b3112b0856b565254129444ca99452c24e41ad2f14e08b4e4910772ec2056d1462c2618d6afa0915b4979452625845c885112544348b507a2ca174968b529e6b9ad27210236875146a089c9a52cc2cca095a628bc88962416613f664ae98a4884894a1873349f89335c12e4096a166548334d72264e84083489110a8994d1c40de6ba5e27c2943154d2844bc4295d1d529)
(br 176
(k 6 19 0x2948d06b06b294538bb0198431ae46a6625e28c908872be25cc30a70ee2c8298219861fc3788b06625c6d0bb18c22c934b423547314114b32922a44f8b1)
(br 152
(k 6 21 0xde252a29212b21b425e19a3b89315e468972da29c5d4590712d4a08628a7514234a12422c65d85a93e28a56a9a524548b3)
(br 90
(k 4 12 0x408d70ee2da4b8a75144e86d25e2c45489f)
(br 64
(k 7 23 0x25a4a42446195914ab691a0b40f25d95925e4dc2088714ad189c8469594b45cd4d0921c4a9af21221ac6f14d1b45747508d17417696859334534d73140a75b4be85d0da5e44898a4282952d252514509662a406a214c52744f8b1)
(k 8 24 0xad14916211a5ca8a5743880d35e422c1553312628429cd3166535451651944895a1b4229621c43488904f83588f14221c3d85c93e0d6bf962172ad88d14e17227c478891422ec730a49666e44497d11a595132b41686f29414e2cc498d30ea22c2295a3ba5a0d752c1e46156503d9a65282391a5d4b108d1dc1645c8ca0b65da8227266c139226a091a0b52d08b2744e54b1393344ccad0921c44dc5d1411a42946d0ad68c22c850a70234a36143695926652d2d0f64bc2425048d0b25e4c30ba126116518c31a43349f9415b4a9a9a052d5b11497a5a30c3d8c60ad5e4b3314091164529732b20595349c97126e2742352d0ce91aae89ba42b68458d21223a8a2b4626e5d8c292d18c244b3314c68b113e948a9)))))))))
(br 92
(k 6 29 0x484770f20ee12122a2795124a1b4128368824b8170aa272698790775dc4293f14e11a4194a18c1dc711251744e8b315204bca54548d27c2947516206d2350d)
(k 8 31 0x6694e584242204178932b24b897922121204a70a72846684690e14e4e88b16608d29c204852c24948f0af19a494690a11d4548a315316115222c19d251665795f12d2422a4929390da2052f04892e2a4af9461669f88a92523c4dc598f202e0b4a702d334a50a68a71dd3112f1855d4b896527208696828ec284694623db9262ae8d0ada25ebe84099a0d228e9896525aac83b88f173494a54a411524a338a2a724b5210d60b26692f10e274458469462a45f314334990242a28a319aa685354551c2e9792626345998a2642a8a2ac219a958831292443a862a4a2240815348d21429c9d02141dc9c8470ba218972c26144e84bc432045191a62ab204e5489f1c41022be28c2ed2f11a61498a5219ab398a24a448978cd284455611062644f8a52d42cd4903b828c8d29c2353f5344188908d23c4f8753062d4668b3434139234548590d3284479151761d45a863434b1)))))))
(br 134
(k 1 0 0x0)
(br 106
(br 148
(br 98
(br 144
(k 8 26 0x9326e618878a68c08ce1264e9432ccc797325a0ce4681f4a7a1e5e91f51c4cd590f626c4fc1f50f15e23cc7899ab29584a8ea08751c499760ad88e578cb2ca2152f0a39454f487b2218143cb70b3324154a10bb3222ba3a90f0aa548368b713a43c8f87d0225745394a09521ea389583ba8e2bc930a91d453cbb31e05530c8a96526664861ab229a51c4aabe14f51c8d03d0599863e95913647d5d0538bb21c598630c324c478971360c85089d2dc284a699129585)
(br 91
(k 6 21 0x1a454c6f11e25c4397119221e0af2448b136122aa85388b21443d710931641bd271134b49f9450969163a8bb2f4122a9854c9122c4e93f192ac84393f226998a510f30c928a1)
(k 8 32 0x9307d09314ea389e843d532ba47c4294129e4b547266378a39860fa3c93b087564254ae99214e494bb2cc51c7b0bb2343a89108727421ca513613a978a105385389d0c4aa84730c4d8950e653c2e87f087192599750bd1161ec4a89b0fe488cb0a713f4f4bb0872ba2ed132a419253c4695b54c4a8d31965c45393b0f64bc528a123e1d4488bb25c4f4a79452b24c46191302ee879454f4898751225046594f51c59427a27a928a72ca56d6d30e5ac26e89b4a5341654143ca29511451d4989262366e5591b94ec1bc8aa5e12664aa62ee3d88a88daa64d869a3e28e564a994d25a53ca088b28630c97a7e5785989b2b2478549750952943c9132da4f45d823c4b8579161e4508a52822e885136096d38770e64986584e95261824c57a7a44cb30af27a5e84bcc3226ac933044ccb24c4597b29d2b)))
(br 101
(k 8 24 0x2451327a1421ec4292709343c418bb18626ca68b109e95e53461859054a4a26c5da5e5cc418cd14f2c44f5270b1142a293327c96a7e1062a51f066a92454ae9250ca2ec3b89523e44c3594e0de4b8878af10f27c5382a49f674a08c32a211327a29c4a94230d251a62828fa5623e4948707d0af17654c9f27a2d44589789a27a618b710e33496aaa0b10a0962af93e2a429c8d0a11c43b897029c9557c5488d2ec554c906195257841a3e2a64bcd309f11a13e2a96e9085894527e644ac8a4a5a534524a99423344e893893a9e4ec60ca9aa257405aac89d1924ecae8e22a63086313224e9994127c24d13027d5f28e46c7f2a69e8968cd0ca32427c792dc2dd250b72a443c6495513254c284cd152494c301fd4f00ec7f29258c9f12618c4cad668ca0abe142618b596e14254a42152958a993d27e5249589d34cb3)
(br 151
(k 1 0 0x0)
(br 83
(k 8 33 0x9a4b44e95124e5985da4a21e2cc8988d17a524b705ba1e358cd16216e9082ecb324e2a41e9250b62844b86f0f6334b294f1362c4950ce29e48854c5b8511fcb195d2421ec9988f10e5444d8931162a44889911a2d43689d13d2f45d8a38bb17a58c9985ea4e26c528b1126234950cd4944193e02a9422c48a86b116294418af97a4f89316a0bd24e4f8934f49287b147234a189b1f4234255431521269892514253c4d95e11a26c2d4af4ac2dcd305985ea621b43b9491762443e90e4ac2dc938a49522f52107d334b283588d12109c2592d0e228e3e893342294aa85096e21ca893e0cd2343889eab2294aa8d316e2a4969155b40b32a46687d1229e89f494c3)
(k 8 30 0x1b327e14a09aac9271364c4699421fc4783f81c48730c5d843a8634c4d9270873253d0992c428e5099a0fe27a24c50a8e2746692d29e23d131652f611c8787f0e6174a88a127e3344b9a311e4aca484fc874cc4e8909334b41fd3d06992d0b23349990e45899b0e53c9504c93646c498aaa662842289d1494b43091529a0e45a85521e5049f84fd5f0b6284939c528225c879594f412aa988e0e29d8998990a149c2286127643c555512826446309551c2f44b97b15e274a885a53d24e5142552d071184a895d27e4ed4f22a326a08fe2a22b2a993f28a0de668a116a5248a85255521e93941132988484aca4e4c4438a528e334c307f20c9f0a10389868782f2ba324898651494ccb688b2825b89e81422aa7a4cca89452dc3e89519212a12a4f85910643c8f88f33412a1f44389923e4f9361525d84e89f4ac28a4ac499490a69e9862569d82dd3d2aa274a992b34d25)))))
(br 101
(br 137
(k 5 14 0x1952dc5145b8ea24c9992722a0fc4c9a72e257c96887)
(k 8 37 0x9293e1dc9b95f27624a4f443cb19552c265ca08ad18a2545894b2be9f8c651445892a8e28ea98b195356c2b8bb0d626c254928a590f28a1f44a92b1361bc6188d2c657d3f1323149302dc4aa4a498fe176494a292e06f0b12dca0a7e12a4b97114c2a47305d9520c32bcc545406f4ad2534c5545953149c27d330cda7e22cbd8af12554c6986312a4ac4ed452ca192af893933504589592e2a489997b4b40a934d312664b48aa3e0af43c57c9f126504648b117649424ca695a24a5ac56b2e0ad16e2bc2e91662827c56a9a9985889995a2a5270548ad5347708b1361fc378af162324d30a114d0a26290224a26c1bcc523e60c5485790213e4284b0ad1dc398458fe2ec60c2dd5324c4c4af8c523430d2708b34c6304b0de30c498d31024c84f89912657c9548415d57c5d89f484a48a9af623424c5d96e13e8a890a6624427d271212bc204530af30ca88d323e2d487))
(br 149
(k 8 36 0x52829a5449f9472962549daf6929312e205ea9a359475849e91323e5544951517b564af0a51cca09a70932ec22cad314c88891620b195e2b4c514a4d83e833a61a42504245250791532a4a517b204428ada3e1a64d89292a1a6568890c34c4c519a2c45d92e24a2ec99069d2530c8f8d3a2a186648cd0af2f42bd3d2aa52431531322116398579762245649513644c4c8ee2d4554a28750c315a275253525249e861a2a22a4882348b24a47ca494a2269889292a26c3e8991623345a9422424f943)
(br 86
(br 138
(k 6 26 0x4c4a198f1524ecadab25dc4c5b92e21648b26e1432dc9b95b2cec89a10bd594a6827c9eabaa093314d49415d2bcbd9165ac4494f2261cc548d32661164b843a4a23c4d98a2f65d8499322c4648b5)
(k 8 32 0x242049a42544af27e1643149709f5242452522ca587711e1844d94f006a4a282262a68b24f4b482ca8a564a39372e2554495491212f4a885ec54a4a14f5542a52509a4ecb594122c1650f1225449eb1a2ba494a78d33165449eaee242116698a53164eca18914b41265e8caa4a898498a92c623ca79430a91ac5ea9609e50c9f95127a4b4488872264d96e10e4a80d65b89f14223c4d895484b109296e648d09591225049e8c910e4b4898954cc1312f42e95e0e48995127a53c999250da23c588c91f422c3289121e44c9999a15f2f62445889529226cbd15221c929760961212bc5d92622c5889f2a233499060c4487d1321c4bd8874953f13144ca189b12e2bcb896a0bd24c494d32665dc5885a86127ea590f0fe11c2a25491e1624949709f4b44d8990fa2552704d97650d1f))
(k 8 28 0x9709308d14a1f4358512be275210ee15d484b29c136a644ba95f2e26a4b49512fa4f4812768785145044d0fe5488911a1943e8ea0812bc39933226478950a18ae952a38a534c2343a94d2dc234459252c257c4ea5a0de4d8548c192a2dc898549865d8a78c32ca4dcd78951765448f90f2261943094102953f35254a4a1f44693d25a4545b99224a4889089d0d61791595552106b34a8a88aa7a2429685857b58c454a295544c1f54104350c8f95e1551d44a96127a0dea793126622c484a90a949c8f91534c07530d211261268a91f24e3b84587d0be8579a657d5d11c548770d653c7f0b0a4247c498a91222549694f2665d81c49126649c908194af0ee4689d2dc14d1164895e2ec5b8a7a664843e88726cbd)))))
(br 150
(k 6 26 0x14f554a493b11ad897138a5e9651626545293d0b1b529096d2826744e86119a0e26184a8ba14f2f45b94327646c89975162594ca97128229466a720e2a6899)
(br 146
(k 8 29 0x872549d94f3224c44d84554cbe94d28230c6b89d25e2bc174a096d2a24fc4a84d90e4cc21cb309d44c9884e926548578b328cc513b0fa166498c312b4bc54da912228c81044cbb1962bc4d8931f4619910a99669889d2d44f49789930a25e4a91334c254479a915e262a88910fe34d490a90d32cc3152f12630ca69912945b45996e2a25ec4e89922a1c45d88f27630c544a316e32c9f02092b13f16625c2549b10a3e9910635f4b28548971466189f8b35342a49d3145b89f2925f8b692f09f12a264478bf544524b727630ccd)
(k 8 25 0x4c862859862a9e5dc710854843159d2f451c5bada2c4a097516d53428e99a5609997a38975114262378992ea35c8d4540593154d30c4e86102cd5d17a5444e9754c4b50b31f45744982ba578fa16a389c52fa4ec5188529a09c8fa53442aa65999d0b52a4c50ae895a5e628d32862568d8eca8e49d410b55242cc4699a272a7854c27521314478d717e334b70b51840e25d451c54ca905f484204b75341641525e5c42297d07a234c50591dc2cd271535942a4b5272574a49869e84f4ba94113227a5d4b517551c17a2643692a1f44f4cd2ea14f2ba26cbd2563f84a9752424aca08b51558714d1364f51b106598af18627411549cbd19a5ec308c30852742297e17a5489891a17a5b8a51965449f08f82d55f152346628831623e96b24e17a978d329e50c34cb70548b5314598af16261a7a184a09331322953f)))))))))
(br 135
(br 106
(br 101
(br 149
(br 145
(k 7 22 0x2699d0b522c2c86529e65c50d2523e13e3e86794209d9312ae6796a6185db0e1862383892a3142ecad1620318eeb391f12e5788280dc264634c4588792264156713155c55d290c545458c4b8cf26a928cd15c57c829151294c4a19970a94948985311f6244c492aa225244c44d050a26294e2be15e628ad2b22848f93513d13e8a82b94119d77)
(br 130
(k 7 19 0xde28619e4a95524e4ecadab22365d44c94d346574c3850ada16ab0926224a0833d6d0de928494951a449c30c929263e83b9273241664ec9332a684318810aa2ec3b97729a274508a908d2bcc515f18a1f44f45529a50d2f1250a127ccd)
(k 8 22 0xad2ba334469132722c69e81529eaf6ac8aea864dc4bc494cf12f4c4c3861d314ec47c9929e15e3c8cd1629a8b3a426244bc4d4c55c42625489a95e2c425cad2e21f4ac93b242a08549350da0baae92712a1ecb68ad13e2c49099212128618645a5e08b4bccf1762bc4d44693e49c27c568cf24e3c8cd53424a27c932ee5985894e1574c44d4a916622c12e9795b2964fc8996a15722698aaa4e4bb861a4e53c4d54114eaf85486193712e6282e92218a5786194e27c1f44f93b0e229cafb1e0c33148a94d24a27c679515b42a462b4232a27a4eab233416a324a0a7a30c8d13d18a495350aea5e4ec9a859a9e60ca088b18698a5216d12a6543e94d1164844f8b314229c6692749481)))
(br 144
(k 7 27 0x28462ac225e3b83ea6223423c631474dca19410a153c3d89793719a504b70e2152234650b72b48e89896148cb8846a522aa2dd5f1230caabe1dcad97d2e250c49916504bd9671662f28e93711e25ca69351869e89e99e19e0c633c9327a2b4a79712b257c949232549d81049e99e8f83b8b715a1f45992927657c4689294115a9e8c323a48c9f)
(br 130
(k 1 0 0x0)
(br 138
(k 4 11 0x26252c4f4550da13c3394d0ee22c97879)
(br 184
(k 4 9 0x8f8a09132d624c9787711630d1d)
(br 137
(k 5 13 0x28e08e1dcbf8a72dca79610a726457c8f26e2cc9c8e1)
(br 88
(k 2 3 0x4f4b0895)
(br 69
(k 6 30 0x5693529a3844ca4a13c418711422b627a27425c5d11a534ae8712622845687f2b615c4983bace978852a45383a8e151ca782ea6e4e49d897a5219e0ea578ad11a1f4368852764a8790952ccba959)
(br 60
(k 5 16 0x125132254508ad04e8b707d3246689924e928711062841fcad1862cc9f1355642cc81)
(k 8 28 0x12913d4d426a988c60d65a87347ca1898a3a26a628b715a204a6823ca912a50c4f53714e2d4aa9890a209f2bc8e8690aa30c5b8510b711e29c4b8c499e0a2448a593a27ca9063314938b54d43e8ad0a91d44c8e129a0a94f54105692a3682e833cb6b5227c9c8534d43e91d32a53c4c8e12f2534814941762bc4c94b4d48e88116a30c5b94329a5557502249f16e1022746048924e38423d3f1425494d494474b52b25041fd290fa2ce4dcc50b72b49c833c7093f09d1ac39875494175ad1252ba5f4aa9231b43e88d0a95342b51d27a98a5e09527a32462a6a176538918f623c194b50538a58b518a4a5352a4469261123244e8af27e8e8b70e21f456826e498971232dc8d94312304c398832a43397513c2244a8ad0e22a49f2b23b8928b733413527ca78b72c2a394109e1444a4632860ba619752ce534359592be4ecb3))))))))))
(br 98
(br 97
(k 8 22 0x530fe1a44491720c2962988b82d14a165351c248c9489195322e82843ac21f4a70811221024e8ab8c620a3691b0ce1f4908890f2958528a922c4849a96e2c64849591e22e558368812ba2a414ca192b28251c9d0a94849883c92129449c959812624dca187d1565ec39882a9ea68908a52a6584c18a5912242aea6a29a2c29a8811655a49c87d28e484a08a3b029e83c88b1b31f44b84f10e2949882f156415292cc11e09723caf0ce5bc5da565f52f494468bd)
(br 139
(k 8 19 0x3588114c569373062242ec770ae26a4788b12b0a59394ac9b8d64843f85d90e26e4588918c23c4399d0da2ec3f89112e60c5388b2dc15311623c5d93514ca70a9a0a2a43cab668c449562a6b98ae92915d0fa25d0523620a4e8b68f214e35851d6721c56c57495ace53caf16124e53c8296e2ba4c52109d16148459c872623242a5055341f45b8a9aba49cb689508741452c9093a4ad730870b714a24e90a96164549312b4b305052b18cb597d26a2dc585374bc5044e56717f4acbb93148d25)
(br 149
(k 7 23 0xb30ce15e5389493d22a978c90a548cb095112f4c424d2129e49c3b94d26a12f26e55c2cd212bc419770b31dc2cd351c22423a86d04e849aba0d6c19770672cc4195e5b4538750da3247092a10222c498b334e53c8291324e2465386d0ea0de489771121cc24c832a425e53cb68ad1dc5384b96650c9f9769283ba3e1764793b)
(br 137
(k 8 44 0x9e89e8a78a085ed1b4f43689112a624c790514a5386f26e5fc5796f27252c1225baba166abaa629ecb85989d5dc2356b05b9162ec41ae62852913949c50cb58ae96e55ca0a46282bc882ad213d2e65ea2a27a98851c43a7a2aca1813aba94311a2853d2dc2dc3191f2e656c338b310e4dca196b45452853a6290816e03eabebaaa63253d0af53caba52284bcae21292cc1bc5397a54829c8da0ab3816d4a49ca7a5cd5349415292981125504bc97112514c9b9312aa2148f9214fc24c3189096e568e105045bb46634bc9772e2ae9532d24e49489524a9788909ea524bc8f)
(br 146
(k 8 26 0x9d0a12dca71122862745b88926a4c45289e8295472ba1f573534b304b96629c9509ea6aa0890a9e0874d4c1857116224a793f20c52c1f53718c26e499350b32dc4197f1bc20a24c528690951f42546f2fe53c9096656d7708316eb584a8b347c26a5991e1d46844e85504e94a604b4943272484254aea6214ab6a6a26aa0825d3527e23c8909d53450841857a8e23c9e9532a4ab1350664b7274c08972ba2ba368790fa2a64a8a52625988d90620a4f44ab522a655855cab296a7846ca947c4785cd4b5ac2a5974a4708ad0156b3aba9a93d32a1f45687529a24c5b86b20a9189a823c43a6a4849ba8626e3787312648d2f)
(k 7 30 0x18329e1dc11e419562ec12a51d57282584bf9392ee135242a3a3618cad8a592142c5053b2cc2ba4393d14eb9852a86098aea9aa4630a408ae89e8de50cb58a78a74849d9528f82d648d352ac4c5412162045494359ca6829c918e147c9085515e5344d4a925242d150ae90e29ca68242598a747cb994d2ae2a4a7a521bc9fa6e14ea98931164bc828b7))))))
(k 8 37 0xa112f30c9494117618624ca192915619c4592b29d250b54e41869797d116989752b214eaa8cd08b93f4c4bd0cd13a9a8790ad254588a088e85da860a129cad9952526ecd48624a19392acca9290ca20450a4a142b885c48945454d5d17560ca78a3a0a65cb712559c24caf09ea3a564c29414843e8bd0a92540fa9e8ab1121422525b83e91f55c8d89529d5f19724247c5e43e9952ca454aa8a130e1845a97f132af844aba59c4aa622be12524c5887327a2244e8c90892622748a94313d57cab32e284b71521f44c8b526e56827a2b4b70ce47d5f24a1f44a94f1254148f2c249cb30a74ac3d96b25e48d13)))
(br 101
(br 112
(k 6 15 0x12726e47c5793f06d30c6292f06f4942fc54a8e28ea086194e17e2b49f0bf24a4dcaf9591265346187d2c22344198533c4bd29)
(br 86
(k 7 31 0x57a263194d12e292978b7286649a91222e44ad591432546553915127e2dca48c54f49381d5254c42568aa761155346b8b924e1f521095a2a46a461aeaf813e22ca389730259493879226564c916e48523264aa8b11660919521266b93728615b494b706a18446835ada262af8b30854f53f22a13d44d2113d4ec2465b49d9790ae1ec9e897324b50ea2c4aaa3a29c6690d)
(br 130
(br 113
(k 1 0 0x0)
(br 134
(br 103
(br 90
(k 7 19 0x48c9595f3466545b8e19ad4d49c8c397749c58c7b17b50c56450d235744d56b13d26ea489a9270f60f650d6b4944d42bc498c6524ca9810694944d5ad2722844d56b09d49d8909724a48c4d4a88ce0da938af30e1268d9860af70c48c1f46324e0845b8918e256418ca10b72fd971256051d09baa209754449a3a4acbb)
(k 8 24 0x25422c2547d2c4498509861cc4b8bf05748b2343e861a4646ca39725544dc91ad618629d3509a97250d250a71e41429291d2ec2e4b70c314e5548e92111d2425a4a38bf1364f4aaaba524389252a41165c8bf1062dc4d88113e5d44b85c92a1342185b94219c30cb108b26e58c5bd35272b58458b71252e4298c30fe11a2e47713ec385f8b713730c498c624a29c4d8a111a1166185f93e2aa3b84d187254550b114e3c90a0951e492858aa293858d2515950c28692a3a26ea487b30616e9189f05bcb94953513532a958ac8aea8ebc895a7a24607d256a68b9574b108119748ca719524ed689e943095a7a4dd552d60b21d8aa9514d459d490ac8fe2143388318c2e44b85d15260c5ad370f61c48b0a6a564f9861e49d))
(br 97
(br 181
(k 6 13 0x1371734842f6b7a864d41952329611627853b062464d48eace0632745488f2be24cb989bace52c9a93949c24e5f95f125584469492960fe22c8f24629d51)
(k 8 22 0x1269b852c7f2864ecb71520feaa8478d62be319670d1a860fe4b9496ac6052303f9525783289da7a614b188eab263cb093513b46c9b9271952f225d771352ca9285783685916663c971774dcd0a5629a4e4929512364dc4598f3665c4b392609a0bc1fcb748d970565272ea4e9611422644288d35e2dcb286b2a2256b693e1612a29d91b3164d43793713758ca5845aee49413d2316127c4949389aa8646cc38c7a6e52d2b0a692e50c10aceb7809a918a13024753d31e286334a687d5bc909490af52c302b096d2fe5ec8eaa25d45d53912b2465249a895a72584bd895a4e178368a628692891a364dca709591d2924849c9750ce2bc1fc8b1212569ba7649419d1b1250aeb189f2ce6ac5397e04e56756419d814acc59510cba6a9296504116e9089e89313e1fd1d1515dc5356311b4ed83))
(br 91
(br 146
(k 6 22 0x16132a484cd8b92b6534b493931215551d1d1471365dc50c9c99d29a2e4cd8271dc51d5b0a623d7313922c22da3081524535831434d41ed23050927474b292623a49c22d6b4dc2a28e9660a72749f)
(k 8 29 0x9189ba424e4bd8b32ba27c2a44c9732e226c46d770bc90a9c8a1abe10a588548b21364e4ad9160ee918539428e8b884ca722cc53059afe22c2cc534ec22c5085a1592346f08d604272246ac88eabe539812ee4ed3d07714e274a484e8538e29e8a91620d42345913b48448c6f05aca88e8a8af64ec3d9491661bc4848b13eb68b59231045ac0e48d2e44e48d96913e2e43c923242668544a72864dca38b94d40455849d09d2fc2853d15925c4d9812da10a3c82d09d2c4274a904f1d4208539213349c8b949c14e468b92ee334c513b2961134753d26a14b4f5230772969388e88e8e644c91b465244d4a593923a18c4992715c44cb98774dc28eb08a8ad657c9d93529260d8f16b16b49cae91324646cb09352925b54307b116334548812c4b5))
(k 7 17 0x13e27648d2b07d2466b94326a2ba24e4fa7a13e4582a44aa4622c9b95e2fa4d577048cd71269e935272334ca96a1671949386313ea38a197216a2542d4d713e49c410b0a7624653ad62fa2faae97728622cd093512729cb59131364789588b2ce10c9387f0e65ac4d93722629cbf))))
(br 149
(br 103
(k 8 24 0x14214235d2304f86e1524d46b93a18448c7d07d50448c9a8161814d46b8421360f29aaaa0f2269722ce35c508790a618c278770c227d5907d2b2368ac8aca865f83e97608b4d4b10919292be35c5889358cac927286648164a926a3784943893a224a093920452427ca129c27422ca91362c4236619270f25d4a707d2465649f12503d9165c97e14e48c548ee1264a4449232866485f9024284682c95218c9e8472865646b819c8b284949271765a84bcb526a16126ab19592aeae849a362c25756d1952145dd3916d1721a43e9234942752712f50c95)
(br 64
(k 6 20 0x2d4649394f44493509d49427ad491324e4ecc097129e2c46909ca7aca89190a2f225e3e99529e2cc5798a2ba4698d07d334ac84fada2464c941)
(br 102
(k 5 18 0x13b2822d40629264e9662fc318b5162284c32b21d4468990f64bc3b923)
(k 8 28 0x2741f43da46548b118f1633242bd3b1520f64e8bb2b65a834b1a24aa68086a19230c656c589924583e8bb24a2c46b92617916291a9e2c222c8d0a127a539410458de5c8589660de2be9e8539395743088b0951c4a088907d2e42e88d24a4f89d8b55b414d4947d26422c9dab22be11c9b849b0613a5a9772ae15c274a70f61d43e98f24632423c991424bc18a4589c82ea5e564ab88514e1a49324e15c2992e13a2969b84e8ce1f452d2709e0da4284509d29c3d8752463244c8fe0fe5645092f18c2841bcb92c432a4dc4b91529a9a9812da1d45a8b114248c379592bc0fe9b97e1321120fe296389232e44947d09311c9493a2849f0b90274458a119c4b9724a44c83327c368a7162468578578ae27c5392712e12e0dc5f8c924617449463112314564af15560c224a719518a948c192324e1fc7d27427a5091a236234b52a4c3))))
(br 146
(br 142
(k 1 0 0x0)
(br 62
(k 6 19 0xc318712a2ae6794d28656c34867a8219e30c9e95d2269786497b286a384f94e4dc30d27132548cd0c32ccb6893)
(br 102
(k 6 16 0xbb92f040899484ba8792ee13a2ee5c8c310a1b44d4531025984d17714e26c9492f1123296e26a5a84cad628491967)
(k 8 32 0x15427c2aa27cb75ec3c8610de26c2797213a24e4f9392a24a46909d18c16e5c8ee02dc429430bc6793a0d21744f8b2224a686f1065489b15e1e4c091605c9864e85a1b44d4c098a18a4089e94333a5082de53d355dc93813aa593724e56cc082d14925d7728e4a4538632dc292a39270d2498a12ca1832749f0691b460d671025982cc8513e3066186d085534b096b252b683122ccb70f627c349131363149c9726044082d2daae81525acb3851ca9554bc9132743c88f14226c629392e416869112204750892642cc23cb92d4246109292861b43496d2544d4254692862ecb68349665742744113513a628990ea2d4a69920c18d25992312f3244d09d1125f42825c8831863143795218a2743c8af1442dc2dc678633022ec4788b2a45d0c32cc5046793e0cf5b48116d5744c8a192a29a6485989a1860a930c5995b1262042a4c927433c6d2ca19eca8991a521))))
(k 7 23 0x2d52f31e5ccc991335ca08b713b2cc484a709a916204538a116eb58774dcaf9470f648c5489482e52f0da458a72725346685046293525e5b94d46c2cd3b22a2769086108b2426785b92f19e5345c8cd2d444c7d15d48d490a12646189f)))))
(br 102
(k 7 26 0x4f9324a4509270ea2046b8bb1729188696e21a9088d0b75dcc194727606d30cb10c64bcaa8b312524e2ec5a8b314219423c4e84e92e28e5082694e38c928318752be2649e93e868b28e30478b750c8d95725e9e9212b64dca694113244c8f8d713e5889b4743b895)
(br 103
(br 134
(br 142
(k 8 28 0xc322c4b93124249c4687f0c61bc2fca101a4bf09a4e8450b21b4378972141281cc3193a1992309d20c4846b1260830d61a49884594242a7a26a2fc9b13d1c413a29d4712e2bc5d89daaa4f44d97d0d624c918fa0fa0a122cc310411a5b8711362bc5d8ee13c15150cb72fa58cb39350d62bc16e459520d24b858ab256c3792309d08b2849c9790a21149a8974f425c4193224c4f48d0971c4b50bf1432dcae8751351643086f0c3264498830d61c4578b293515258842a422ec3e8ba0a92fc9c8a10a14f49f)
(k 8 24 0x1864d416a5084d5874f44d8588ca1792351513e0d63884f05396222ca885d0e227c95564175a30b113d2546905091a35a4ab2a0ba1ac3496b1542b26a4b132a11a5ad152565e4a4a4222a30c22cb12ae5c85a8c324298826cb12a21c4ab8b70ee204c48652621625aaba16222c750b913a3c83c85d9352864a84a8d20f24e82b2b092a5885890a26a50c285894ac2c4c30952d4990318820958eaa6aba1746196b1325f4358530ee1946251512a1e4ca9311f459525))
(k 8 31 0x48ca588913a50cd49925945f96d23a1545b8712d44c80895444c89d15e4c4c297312335c4da3a29ca082bd1d4a413a8e9292924c4538712562e4930b556416e1dc632fc474c3129254a94fc4949f0a92349d8549624e40990ea26e979432a4649952ea5f4a09392c25b4a48914941525aa621ae9e94d098a3a30c7109885d29a97a561125c84ac48c3992a988a730e5ac61985282224b689b0ca4684e88d27a53529064a4a4f8b14d43c92102622bcc94ac308754bc4c9892d612b2d652d2f584b28a71862562ec3c9272762149b89932a30cb5859242588c38af2d648c908b12e42c555165524a396d12b5345347d28226212a95a5225e4f84a52b24e1b4a089f2429291d4543244c89d12a6f4b692712f32a524ae94d4d4ac87127223481))
(br 74
(k 6 27 0x9709e89748c2086924a4bc1694708d24cb50a91fc4bcbf09927c5987d093314c90b51b41f49e8c529e4944f86d1422e4579231bc27c979250da48d7d09ea7631436ada2524e88a96229caa90d)
(br 100
(k 8 24 0x618fa548b12760af06ba7a6a44888d24cb59431869787926a4ec535210932ec5b98a12b152063204af0d226cc50af1ec2bcbb0929523f86724e0932a42049d35c484b7162918459212244f84e8af16e49c9b94309a44c3284e84f8c31262dc4789b25e09d1945f9329283fa9a57c1f4d71834d49d9522ba9082dca92ec274b11311c444c718b130a27c6d1212351d08d08b113242948913144486d23a2c44fa2a27a4842e91f2b244c348b113e2dcb3)
(br 142
(k 8 31 0x5909e96a0b5204c18511161944789f14e10c4897e0ca4682c8359526549289111e27c3e8ba8682d4aaa7a388494a91710ca0d6388b49312e62c94113d2349d13d57c5c5594d42a44f01744b93728e4e92514e674b384f4f4b303888d34a554c290a9081474dca184089a494c193504ea4aa889f2765c49c9312fc215210e213d0d11a4c832a5e02dc8516a3592114e16e1ac09c8b12e29cbf4340d68689e171274b313e4bca109925e448e330c0a10bf3064e8c191e2a44d47f05b93232847b3a2e29c84584e97e5784dc7f27a468e330c1d4718de12728e6193724c38c5ba4618653a1a14e908c19661a4ad92f13627cb122a35c8f913)
(k 7 28 0x4844acb129231414e95ace13c2dcb526205aac2869671124c4278996044b8629164e41160d61fa1a1621685894e4e49089f98a053162868a29e858ad65049788684ca564f52513d4a422c791c661825c629862dc3f8868b229c22cb128e49cb3a2a35c31811a9a8bb2ca18c8f94f2824a4589254f49f48c3b8b3)))))))))
(br 91
(br 134
(br 109
(k 6 19 0x13b484c30c34f43b95b28e49454459a7254c6685f97a4c429ea8a6a2b64c49b15a1868a8cb979242544559492c24c492a462464e513)
(br 130
(br 107
(k 8 24 0xf627e4f49a97711e4844d5575244c88d2da2e4ad9371374741c44744688527a26d4d24c0e24c8934e418a498af1362d49e8579832344dd1b29e458b58b593d16b46d1d2468982b63693623c5c89322658845c46ca78b4a7a9f94b2c222453d5722649d2326e4e40ed9329c2c2cd9812922e44d94f24e1cca693519e45c0eeb29b529a6045a91d1725e52326e9281124c9512924f43ba262445f84c9360ae6285a95e1163d8b118c1361dc2655b12649ca58a7474669352924f4b084104c8ca24caf84127a5249a93a139194911392242647114f2e4b3)
(br 98
(k 7 22 0x14c2ca5cc5749426c770d657cc9890b062ca37846a6a4ec10e9f94f29a5c490961312334a8846a6a62c9da4612515c8f045aca4f49a93b2fc2d608a4ed232a2b2892ada2e543044a4a598b08a392127a23cb583b2264dd6516d5449d8a88575dc9ca4e166494b59573065449a86311e11a9193945c234b50328cdb065349d17629c194910368212e24895111424c4f05d22c578b51420532448d0a111a1ac9289316462c6306d1d4c3)
(br 95
(k 8 20 0x2764945098b2fe26e4c95d2ae5ac5645ac929514746794f2da1163d8a89624f54314764c46ca1b060e62cc4499a11b24a2657327e1149b89f1622868e8272d44942c5432e40bc08a5084d5345c8b119a64ca7143116043544b4a4a55cbb8aca765ecca98119a286b6892a9260c630a123a23aa19472722e43d9712b22f44e5371255e44dc9c9832868d84e51d2d4474b109d49c49c8ea7a8984fc9d04ed6f2151b0a65c4c789099a4e449d771275442144eb0614e5a49f94f2a25ad351952fe5a8539374746048e8b92725e41fd4f24e5445a937494c3)
(br 90
(k 1 0 0x0)
(br 76
(k 4 11 0x23a9c97a2748d89ab0e0a6a68a1a4a284368ab)
(k 8 25 0xb989a8b28a59869295f3349e88e96f29e1453911d2041e4429272c42e626a9a27a494a904ea965081fd3d0965748e91724e6cc5595b15b4e53b1210971c49b92516210cad8af94e14ea38ab13d22c40a8623a22e9c97a23a284938811365843692519a0ee4e8b684899a4494d1624f82f51d1622a450892a9e898c48919161ccae93b2d64e4378c311e116bb8c194b2725ccb30c349449c548672361e4358452ae5ac2c9470ee234918ba1230bc4789b1ec65c9295d2d6624af923166898618b350c2342084285e26cab96208b17145c8993b2342354308d5dc598c191b0a62acb59571523785d24aad84951311a4849d93512648c2c54322e30c7509293566c1454d08a1dcb887b12e23422c9b1621d4ab8930c34e49f09312753c9091719326c45d730a64ec53d231732cca197a22e1663c88f2ee25cb593b0451bc8993715624a3d8b113648ca1853334b9))))))
(br 139
(br 98
(k 5 13 0x2040a7545352722e64e49d8ad24a48c59927186a686bac23354b)
(br 107
(k 7 19 0xa788eaa656c9891511660c938a98a7a365444589915f21cad94b22a59854d1d4944946055314c4d454d1b2624682251d18c2c42643a8b111a8e926162564a496b11a49c8a8f2162165494af88922a2c446a6a91846d590714d4988795844fc0d63ba962c45a83b90e2b2b083baa60b11ec5c84f2c2454410776444ec49d4f08d4dca48872e64e4989532b54d)
(k 8 32 0x535590b923c66866a7222414f665352a22bd4b0852ae272a994e26a4ec8d1422724c4ad15726a91852c588cd2ccc38ca0a755ca9ad65fcb08a6ab608556cacaca26a2924d5650911722741b93b2724fcb584d0d623c539531522645088d0c610a569611862c491ab223a4d5953068d854d6508f4d47515923a5a83c94f1125845a98326221c57a2a19a0fe29cad8ab12e27c569710655944e89908e8ee13434a9a32e8a96633c534bb13718c1949a8a61734c49aaae0bb4dc598d62924dcb117330cb08c99532e64e46185e88115614cca97d2e2264cd0ea2d4a58a5a6aa7815a429352cc8d94d0ee2ec3a91516a2348f09c99a2b48913f48c2cca15d41692a28e86952cbd8a5aa65accb8a12fe15aad85129e19a408b924660cc497d0b9534b08b50811e525)))
(br 167
(k 1 1 0xc5)
(br 98
(k 1 1 0x14d)
(br 92
(k 4 10 0xee4693529c6192517a2b44f913)
(br 157
(k 6 29 0x1861345e9792a246cbf2964f4a68618e21ac6b9394742f4750a397e194b50751021c48f0bf1666695906516a35cb122a13727a8ea6a0b896a5f9952d64e4ac9422342fcad0cf56cb0949)
(br 163
(k 7 24 0xb3061913194991562d628615aa98ad89248c59893214334c311352c5894e2ae56c6f0ea16b132634bd04297a5dcbf0de16444d7904394e2648d1624589895565461d350992866782fa5f87530c8909097e2cd5d0a88a750c9b94b12648cc58792b644c59a4a18730caa8990ea2b4a109897e5b4b98a9a6e2a2899390e22acad96a8e971)
(k 8 36 0x29a5fcae9492de5ac9a86324e1dc4d95726262cb984c8e227c4592511252c508bd2860669862d5430b58a70e62a66699b0ee2b4c797e5e4a585fa729b89b936286a8814ea197e5ac468912a25cd4d151272165312214b783b50c2084d26a14e9cad62868d86f153264319930775cc4dc5693614e6797a26e5ac710bf5dc4dcd70a9a6e17ea194b32a9e8618b297a5e4b78678bd54c46ada0ad5cca187927a2c4ae94b56c27aa195329657461abe2d619a6b9261435944499526a134bc82a4d74f4ae8c348c30cb695b1365089b91e07114d4dcc327217a539660b694d2ba679392e646c2fc9a96b4dc38aa626e568c3a8624c598b5ab626e56c57a9648d570298908bf594bcad6554498bb08e4f43b89e94315a16b2b43495230e5555f16548ca70de2625984e96a89832eb58cba861a4bf0618651425f889272244452fa0a92fc4c88908930c4d8a15945cd771261e49195b22613a598ad4951d)))))))))
(br 109
(k 8 23 0x2746686928e8d8bd2cd370a660c55c55418d154bd132a6a0885aba20ab984dcb92e6484ae97d2d65948a8690ea2b45295349424a414b912f62c9e8bd11a4c44793b0c69a81dc829530ca58444a2a46c9a92519e23c991251252cca988121611e8d9152fe4c4978650ea234c315304eaa69286f2ae2ec669412362646199330658c8993b53c46c4dc9289b1561fc2997f2b613ab989296644c9c9211132f5052620774d52f0a0a5e4d51512f2625697e2724949e86f2c65644857129213a9f86322654c9d9310a54bca111327a49523)
(br 79
(k 1 0 0x0)
(br 107
(br 137
(k 6 30 0x4c8ab2b2484a09a711a4c51d112152af97919a28257c9892132e1b4459661d4c19052aa2948a9710a9524504b9149284ae92918a5ac5d8a7)
(br 146
(br 139
(k 8 34 0xb28414508731dc558bb2de29c47a9e246d48870c622c9b95b2421954149314f24e5d44398b54c19434941262164488872f2534b31412a62681dd4b2a6be8629291c42cd150828872fe9196a07b2a6b0ada312504989492d63249a94d1562649187111e6683d94109d0e2668c92521d4b091510a2465a86689d0ee2144788b0c6504a5082a462cc4d0cd0cd2955361420a295632a64dca49353169784c4528ca284828c94741761ac450f629c388cd04d4c51dc358850771c49309307b48c6516122c53473082929262264398ab19a2852314e23c9088b53c9791d65c2a65a89794a5b48e9212a414158ca494f14f2cd0514a14a3486d12f54c2948295319a919722962622294927216652821c4c8b952c66953116a082290a19265c9b97d2d614ab28c629629418d5316a2152f0932a63a8c58631ec2b6a585347412f22c4799260c324b316454c4c9b504d2cc3244c8c62a6a48a98ea1ec730c948cad)
(k 7 21 0x9b82852311d2b45f873292454ad98f242294a913722c2ed6b0f603996a48c5282f0c65acc799e2b4628cd0b1a5e82a862b665c649692a255c3d949246bb832a4e8cd33c5696b23a19e9192624627a8e89309fa3a5349193a29c4d9491222945094f17231466aa60ba0b69a94927e2848e88eb5a1c427a0b266aa615a4585686e484a493509a1e49891512260cc90d2598a985f8e223c4989113a454668a118a41529))
(k 8 22 0x19e0ee24e58ca7a9a25e9a93914d22d17022d1d48456a8613f4748b8c519a5a86694d08e95a648b92cc4a4a09352da29ca794911d50d150a955424264a7a13a23a24e484b91924c54113229c948539422345a82253125224c9e8a71422e4a915d2b42da598b52724bcb0949102225530979166289091b27e2a4b195353c45456ad6115236598a6a6a2a43192916a47422cac91b2b45653114d31497818c8294b2b24a4a889d26a97ac654d1701625ca2e5a4309570d249cb32a64749e93119e4a45a94313266a6e11d2a523)))
(br 158
(k 8 38 0x20aa093f094a9e504b086290a2a41165e89790a5c85c8a949417932e8287134a5d4b091b10551ca8897abe54d49125574b693a0c5244610d25645885f8c528417a584a195751ca71052349391d08b2b24e45395a08f4949795d0b3286554ba88728e584b89592ba4dcd693a184bc8a71762f46295f2a62b53f0bd3344bd150c90ad4e462d2548c139314c92be584bc95d14e49491a42898549252d42863241e9666193b094855a825994319a1a4a992f2469a8599412ba988cf)
(br 144
(k 8 44 0x294939410c257438861912114d49970c65844985bd4f31e584cb93f06a60cb597910251c4dc571360e25386197e18430d272fe1660855b09d115050a0965294319a912625d5314119a18c3b84550c60c15d4d1d4414a114d22a2fc4e953306978c69352145b423c9d32453c0ccb32b48998a1a44ca4a26a9888d19e42c548bd24615f32a48d3122a3245288d0c21bc479411428e80e49a9972e62844b96125e24c2ee524bc9612b64e8891361d4979a514282a4a5f4679232e2564568691624c4468a917a2fcb9)
(br 86
(k 6 27 0x52c28e4944795f19a1749ba3a57452c8e94a17a4c9662a44dc928a72fc52c4d97b2ee57d550ae1ec2f4b0a2a19aa689895324a45d2f0335248593b246234588b9)
(br 169
(k 6 33 0x14b29c0a55249c88507921cbc8ab126669a912925c649668b8631375848989b17e22c3a8992469293b25e50c8e8a926a5546790b)
(br 152
(k 5 22 0x2ba264539832fa57cbd1662347111248ca48c524a2849d94d26a45c6190b)
(br 142
(k 5 19 0xa097732e644c296d1623249c97e2ee668a726e26c9195f1762f53f)
(br 84
(k 5 19 0x32410a13a5c95114e5cd9d35a2d41b56d4945d91509a634504bd24e48cb088d)
(br 80
(k 3 6 0x9194d25e30c8588d)
(br 56
(k 6 18 0x12922e598cd2b24bcb095519e48c4688b94f17e1dc44a0a26445ca711350c4d845d0502ba92899720598d28b8c313650caa8b920a33c2b87b2162353f)
(k 8 38 0x19b16330cc1830c5590229c2244888f2945b55707760c5455d52d4f29a14a52c93852ccd2365b4ba9393369a95d5cc648972cc2cca0afe08a438324949665049309365c129335732da53cb58bb1869b810e36966b086a4b68cd186a58c64bc58c8b45c898bf13226d2517a02054b4946191b29a2254f48c3295528633c8584953928226e4bc6194f584c29430a724aa49712aa2724d816491a2650cb094d0d60ee8d8a712f2fc6193b24e5c83b91e26e4492909c98a2ee14b27266a262928ba8217b1fcc314160c5054d11b50c46d7116257c9390b2765985c856cbb9512da534c284c97e186bd96635a3289b0ae1ed2511a4ec979231392f424a45cab9872c251cb88b53145795b13218a538b92d657c919291361ec5888d276b984944e4a0a2e628571625c4ac8cf2d6524468b92164a53712550d3f0aa97a8a829eb1a82544ae94d12665c8d9732d648cce94325226c2b92f4d505))))))))))))))
(br 86
(br 107
(k 7 32 0x24a4391315e1145a88d0f22c436a464f4c096d14a5644f53b2424e4478bf19a2ac494950c22cc458978908a98ee2ac4c84f0631e44285491e21c3992308d952598598fe16693a4a2544bd59059a4e668b111a38d171251ec12529656c3693d0fe2da9b9272cc8d8b50ae57c1c51354c98898a7622626e9da424bc4685a91f0499329291511a54854ad611b5dc2c8850ae234478a8aa62ac938b11c68b810e928b52a49ea462823da3a6490d)
(br 109
(k 7 23 0x5482a498a4a2562ae8fa46604c90a92ec4bc8d07d4ec4895912f226af8a697246c9c8ac864a9a9e8b306716b2bc438b324647ca791b272544ae97a13627646a1a256b684a99a14d504a7951123494598bb28e2bcb68992765290b)
(br 133
(k 5 18 0x8f87719a48c3088d24e53ca9917292584ab91b25e2e46294d)
(br 112
(k 7 23 0x2b9762fc45cc90b39264ac5286626c3185f8f62aca18a19174c452d7d49454d552be25ea39591211c65ccb188317a24d4d0908af5353b05f92f28ea693e22e538578c90af2a6908b122647c9391b17e242559590a951c45d3111755cce95f2764bc4bd432ba2f54115312a4c4aa8bb15651cac95f25e4ed39)
(br 113
(k 1 0 0x0)
(br 149
(k 5 28 0x15345c4195e49ca189b2722ccaf89511a2649d87b13e43443459ab229c588bb0b34c45c95519a4f490913)
(k 8 30 0x4a89f11a5ac9185794e2ec3a8a9011604e539792bea38b311324c852a22642d29b95731227caf9275541c48b8ea868aaaba1392ce5a4b695124e15961c392624fd4747c165214bc94b24e2a4a894e2643e91f17691a3a24e50d15010a53955434549272724dcb693d15d2fcbc9174743a91512a908a69370f620c5d14a13121cc505f97b4744f85d29a48d41006624c529668b8752fa15c2ccab28626c9e8bf2265952523e17e2425588f14a2345791f24645d1d12a2262fcbd091a4245c5e93111a8a8574a5a2e524ad983153484a789b2ca51c9e8bf53410ea39252a623c4b9271ec4f99209f2cc50d1514347c918469165049e88b94e15d21a4fc2f55151c2e97e5885f8ae97a2544994929a2944d94116a23c5d91713e978b28b291f2364845d9432da8e85992a21a8a94127a23c528b525e3153b0b3334454b9)))))))
(br 141
(br 66
(br 107
(k 7 25 0x9b2d43b87b10e274508b90b9262504a71061fc90a461924842a50d14e21a5a88d1428e92b0b519a8b86696623a5284a8ab10623c52943166484669620ab14e2d4b684d4cf2543a86f09521c4c8a51069296b12f4ac9d9230b345c45c7f0678ab1065ac9d89525eb79232f256c2ac712e42d433cbf43419e5c89a956468598cf14e53c4696228689a0a1172acc5)
(br 113
(k 1 0 0x0)
(br 109
(k 5 13 0x14119e1160d22e421c8b2a48997e2824c8598b92f455a0a3348688d)
(br 133
(k 4 14 0x2625f9372425dca39572c21bc448a519233c2fd41)
(br 143
(k 5 17 0x9ea52294b99772761cca18b39362265995f14212b384cf1725545390d)
(br 112
(k 7 33 0x1524acab8c52ce2f490860c254b3a8e5f8cf055a625243596118651c4989d3343f8a51624844488311e2e53526e19e8b81653345e98118a5a49522e18c488c311226417e4a95224c4e85f93e1c441a6a23ca793729a4ac5c96f2f2484ad8a14344d52f)
(br 145
(k 6 27 0x548414314bd0ae1bcb287f09e21c53cc30c51b45489529c29c5f0679721bc2e8871dc3a88114214e5886b1328691d14a324b989f)
(br 151
(k 3 4 0x4c9925f91d)
(br 100
(k 5 24 0x54a4a45c9b8b116a2945e87b20a6248e8a991d28253498a864d49586b0fe24c4686f2be4ec6789f)
(br 82
(k 1 1 0xa7)
(br 148
(k 4 10 0x17a59a264c49591711a27c678b1)
(br 149
(k 6 22 0x9a95f2ce11c2b95706694e4d5170ee254bb86196f1524789a93e17a4086794219e5653d31e26c62830d352fc4d4ab96d2c61e49095b29e50c9e94954ca0913)
(br 134
(br 98
(k 2 2 0x5e8cd)
(k 8 31 0x50c414b30a91661dc9296716255c4887d0f62422d64dc52490a4a5493916b4d5050a90a921c358a38f644c30ca11662e4668b592a1dd6f04e54750c9b96f276a783f89b9524743d87728e33caba7a0cf27aa3af25f84096a1728b8478b357c26a1fc418b30f62ac488a39720fa2b8450c255c28e9b9325f861a9e1164a95f0de24c8987716a45cbd02d5474144489119a57c4186f22e23c498b911c1865c8e20cf2741fc548590f622c3e8ab0ee5e8892f22d42a62a69a97e1ecbf94f15656c89865cc31532b2c393716a14951d2550d05050a3a33c168691222c4a78992f22d4810a3956388a7abe0bd53d170c32a62f46f0c31622d42c8bf0ee2a430c8b97a26a2286793d2acb907117a33c4b1051724994e18b30c41947276254478a11622ac3889ea9e33c499172b64f82b89c87220a9e8b52625dcaf8931664dc59c82a6a4d8588bd18c2424d4cb86d17a5385d162614499731364c48993b0ab23c8d))
(k 5 23 0x5f9663154716d23a4e4668b116a2f4ab11a1bc5c8931054dc479212be4c4a689f2764d467917))))))))))))))
(br 76
(k 8 30 0xb510530c8f9291921fc4149b25e48c858414a521a6d8cf0ae05526e4ac9284e8bd1fca68a10b7a6a5a95715221a588928c31f410c908e226d0519e4bc4152909f3840ca2f4268af1661dd0d0cf2a4aa87b25e2ac4f87d20a3243525496226c3890b1428e97e10d4d45a92f25620c3993b12644ca094d089414949231213245e89d13527c8f86311a42c528b13342bc5bc6196129e56c3e8790d62ac5889d15259a2e17a0c6a0a5e830cbf2be45c44a6a20ab08619560952fcb113533c66a1a26c9488d14a48c8f94e0bf33c2d46494f25445caf1314848f88322619a44d0511722433d2b1251f4538b10929362fc3985f96a20c318bc8cf24666913434324458952942c45f94226a4745a9666b8e3)
(br 71
(k 8 39 0x9093719559c9598a29c3d88d2b22c43b8951422e40c629c508cd30c0f25594326e1d429ca515726e2948910d21c4349312a2a44098a5cc0b3434498a5142618ca1dc294d713616630cc90a79372c65cc30d430c35a4c51261dc4d8ae24230c498af19a5844d93523414d45c8698a2346b89b2b695814a544dd9b330a8b86ba562a44698a26caf93b286a08868f612a3246689b2c5050b3862a6e5f4a19832ae2c4c30f62045089319235c4d8a74f42cc86a6226a3251d09a9860ab5ac9da0a2543997b1661dc459312565f8c18d710e5543b8bf11a4749889b27a57c5393b1629489fa2625616a2ad134bc22e9594f0d65ac668a12765cc3191d1520e25989b2ae254ad8ab27c4f51f1c621a13a5c8c317e1dc978e338422c6192528229459c7f23e334979b60b34dca191f2523149093122e4750b)
(k 8 28 0xcd14a2f44a81534ad352722aca393d0ab0ee54d432464ed0d25e294b9075d0529ca392b186494529412764a54f14744c3851f0c321c6490b23a1560fe16d302a9ae6678832261634d58308b4ec43597043a1a1f46693f16a5b49d8cf13e2a49aa8e276618388a926a4944d8cd0bd14e2842e95627d1d04faa61fca693f4ac1fc679c2156384c90bd5044744153d27227ca692126a30d2f19d27230c66864a7a53492a521068f830a165f8434e1175246929291924bc8593d20a474aa9470fe44d7715712f44c8f9b626a12125e9a99e07333c05333d0d256156a1886962a98678b518c2acc91064bc4ad1327682882a46116254a506794e4945f8ab14a8e84345599e19e53a2e6b8e3))))
(br 146
(br 66
(br 112
(k 7 24 0x13e4ac6697e23c488891261f4508b90b52a6978c90aa1e407908247c5a99a2045d5391169a9290ba584448b92ac19a5598a30c25e47cad98314e6149397d1721744f956909410204a72c24bc478872d46489f18a8b86495212f2561e42e8a72e46494a18a19a29ca197e52c619830f64c44c991312604b795b2f22a4908a113e5350d)
(br 109
(k 6 22 0x2ac8f0b0a6a4f43a80505a2a66494d105104c08b6a8221a5c97e1352cc9709589b0ce255050d225c4f899192678368b329426c7d05c97e23ca122a1364f52f0b93342e523)
(br 82
(k 6 25 0x3388f414b91273244396b0f622ca192f25251c9184793625c45ca70da0a933c598c92ac408cd23e27c61889)
(br 103
(k 8 28 0xab08109733438a6a6b8a693526245c9185fa3a4f4a90a72444486b93212226422a414d72545512626a4f85498628616b3425f92b2da1bd0510645c4c9232842fc508fe20a264868a722a2848e93628635c9e86b92a4bc4189349c9485489f2e650cb38a722a23a8692147c0ca3244b87119a8e89f05d2244187b09929c22541142584a492b24225440860d0d2424dc6686525620c3d89b13e50453a0a152498a19860bf4346694d0f6484a089919229c9896d13eb592322e4a49d09a8a9939434a39b91471a42c630d0d28ea18ada7e242b693d136505050da47cb9)
(br 79
(k 5 13 0x28e2cc2a69a9864a42389b2d6284434a90f61fc97923)
(br 97
(k 7 24 0x9094e1564b90d314b48b5152265170ea26a8e84b8a909aa3a4e97e22e4848e8a719ace93d0bf22c096434c50f222c439211322d44b96927a3489f89a97e82854a5e105434a1045a0a5c84d4b593718a4550d10255ca387927a5046492f50c45cb492117e4752709e9021743e899106224508751924749790516a22d23)
(k 8 33 0x8e812151c9c97e524b187911621a3893d28245c6495617e9f886ada2d49a92b02fccd2923249e93f2ac8b8c38de29e9a844d535fca096615b4349b0ab2822e48692126a1bca901165d44e9630ee4fcab51c4489b282484358869425f8971521943e8b52561bc8b93226a91864a5e828918a7ada1644a8731021543489127a26c5498a47c14e434ab10d49c3c80c626d230de1c4be85d3243e96d24e45c3691521a29c95142122254b909b22c3f85a95202a9921c43f88717228453a0a4e8484284950ca1f45c8992565ac8686b0fe8291516a5f84e917314d704bca904e8cd2fcab324c48a9a6a1ec4d49925645c91a5211d2ac898bf0ab1174348e86b12e21c398b34142ad2914226c4e8648829ae45d2f14e478324d726a314315290ea2649188b0ba1b48e8a90629564e85994d1165c8a715343493)))))))
(br 145
(k 6 33 0x93324be9412521b4418b5156548bb1026b97920a4c435c550c953c318a11172564147f0c916a4149b0bb50c8a85da1a1928e89a99a5cc4d51f2262244f8c3)
(br 71
(br 109
(k 6 23 0xc304ac9b94b30cd596b12a4e84e89327a1b43c8952e45d8990bf47c1dc7f4d44dc5f8871765485d8fa2049781d4979632e49b07d13a6484e9424542e4cd)
(br 112
(k 5 16 0xbf19a20c538af0ea4ac4997d1431564a9170cd13e6182d52f5342aca50a55043350d)
(br 143
(k 1 0 0x0)
(br 79
(k 3 5 0x2cc59445d350e2474c3)
(br 89
(k 7 27 0x21d411350b95441fc528298318fe25d050de21c2a260d052fa0fcd492927a66cbb83e9921bc4ad6124c204a731449d1d30c13d414c51222e45f98323a264bd8c912655824c4094d06a1bc9493513a164c314a26c548b517e2ec108c9132195650ab61c5055b12a0ab12612a528cd262624c522a5945c8958b792b1054d413a9aa7a117414a70a71bcc5102618325052a41fcbf0c326445d291364746910d10ea1913)
(k 8 29 0x4982ba274a582599a53c3346d2ce4dc52d2730c438771ae0932bc5d952628016a798624cab45c398b909320c4a821cc54345f84ac938b51728b84ad17294ad96b0ee2545489b17626573286256898898f60c945c58c9793d19750c3986b92653cc50d715d30a274955ac26a45c978771221bcc504b2d49e87d1322743991614a9587b08126c314a10c92425f88b92f0e626c4c9763065349a8b53365dd0d0990c5294a704a956434bc93d0e65c97317f09598a4dc3693d2a218a2ac970ab5b450862a864595710e24c2ad270b229cc302ac5fac66287d14a4ac5082acb787f14c2c87d50c398559765cc538992a417613a5f9522e4938a71ae435134141025f8b51761643797712626c8987725e4f464c8999229d1d))))))
(br 112
(k 5 15 0x8689b12a14316554ca892f1869a9130ea5f83693e19a5386685093ea68528fa14aa08af)
(k 8 32 0x630722a4ab15e454438651221162543c87b14718c9b8870d61943a8aa1525aa1a12e18ca989527c5987d0a9324bf1055341565f9365042cd2925624c5282ed0528624233d351263241dca510517e59859a5215333c4849d2a42554f0648af24c548b5286958474cf504d710d13a1fc5089b0a3a1aca8cf30212a9896d0fa534a08c922a6d833c2ec4a8af16a5284a99a0a52caa8a520ba8e8668b512a0fa5497e1762ac6335c4489f4bc51ca18430de24c9785f9921929585f8fe17e4d8a399a19a5092144c26a8698d2d61ec3294b1362545d92b0fa2a45786f10e24c474cf0cd35ca71351b650c6787f01e8b30fe51c29826956112be89f0ba2045088e9353342d42a8ea2c21fc391055344d42e99e36d0d08287b3922ac3f83529a484b0a1a5488e9471f4654712fc6494114a4bc949860c91660e25587b0979929592713a2843685a8af0a667849a3a43453ccd35c4388918625c4f85994e5cd17)))))
(br 151
(k 8 24 0x16550ca487d2fa574c191d1265342824d4c182fd2b5550523a0679528e8a12aa5249592928264d3109533423d1735c60c709720cf1312d4528b12f2554d71054a42d4b923ab182e97a0bf4dcbc87b292644bf97d2862343e8a510a4745c95d19a61850cd71864753d09b19a4148ea462924749e961272172959311c22f466a2628644c499611322e423cb12825e4aa92114254c5289897a27c678a08bc9326d855a2e30d1509ea261529590b12b4842a4770c965c2ad6111326c44cbf0e650c44cbb186628e3)
(k 8 35 0x33a6a47caa95b29e5ac61859a4223c3a8651426d8a511250c538e126e49cbc9172462349487d23a4c417a8ea261352765055535c45c5e91f3344143352b216324678e124e47cc68b522e5b498ac20ca19d50d1d1125c43e89f05549c2d44d06323c8988e92726a5882cc50a0a5595b12712124ea192a14d2f4958e212a23c2f5350d649d1707124e5385e859a0a2acbb05fa0a22c9b0bb35c28656c4489f2be8292722e2c43899a0cd12a6b99e03d95126a49cbf142828cf22e1c42fc9513e3f84a8a697a4d4db13516a4145391a868e3))))))))
(br 130
(br 107
(br 137
(br 139
(br 88
(k 6 16 0x16e23469a7220c518810a52cc2dcb908696e4bd490652bcaf82050d362674d292d1325849598924e2e46491e1724a96d)
(k 8 28 0x2dd4506696e574b099d1892844ea9257ca09270fa16e69822c469371762d4b787d146b08498ee2c293822cb707f2bca3859156524698a32fa17428c9519a5bc5a87d4e42dcb32e44b4112194a32ce52c2c86d0ac95d5942054125e14a379492dd391392544e4e331411a624b743425e234b913a14a48d4921454466a3a12f2de584428d34e52b0bf93f15e594529412dc4a92b1a62cc9793214612d3152f10a2648e8d313a6496d033477324a089114a1f4328a10fe29c4fcb315e1a62bcb91610b5324850b91045d82bd4124e0eebf8a0823ab65b48e88f2a262491a7e27e2bc8e8653125ac478cd14c2946d11d29c0f25c887045194b683b92218c4593914e1b458485146474274990772bc5aaca0775852f12f2ca4e496949312474a113f2ccb71532829585b89d38c38c648b731525))
(br 134
(k 8 28 0xaba4a4b4538713149397727e24eb094b10a1bcb383893224e4691d2ac959370bf2c46585754711a3f8d309957c15e1b4b11324fc3fa4627a4781375e4990ea2d51d2be132938af1394fc2bc9f8b361c4dcb38932f228ca596124e9189117226e46c9d137272a485189391b29c248af0ba1dc91a7a27e27e8d8bf22c4dca589d11d4fccb8e317e2445c95527a584a4aba28e2ee1025595b3122e48e8510ca1025783a93213a5a8a397e29c59a7e2ca9388f1475ac71a4a0994dc9295b2462bc2355715757c4fc7b04e8b32726249924a9384c9629684e4b51474945393d314b7)
(k 8 32 0x15614a9593f11a27e184a396e544af86f011695aba4945597d2a22fc9e89d3022449698a1165089599a2e413a6293f16e4acc94bc5889585c88712a518d30e23e84ad252144e4a70c52d42f22fc5d8da2564a84f116224a995125a2044693216e4e49e94117e2ec3f8cd1264bc5095112a234a98b916a3b92728628e092a72224b0a7e5e4a295913a50c9686f2d64a4589412dc49d531474dc51c9f9322bc2655f0afa925192b2cc0e25b8892ce4dc958a10fa16e5887f11a2ec6685298a57c5c85295f28c5a95124e50d230a092629c5a88b24a264578a390e1ec1bd5715f4bc4787716e65834c378a08c389e8829f96e2923e8b513227ebd97f0ab14aa981bd5349c1562dc8519628c4c87f18c0b751d3f59c959662bc4795725e1ed1b)))
(br 149
(br 103
(br 101
(k 7 24 0x25e5ed5d24a9b9272be50c6329e52c18c3313a29653826c8b14c2544855f66c4b84d4b5137254af84a96223c5392713a10cc1a1a21a50d7304596a23ca191d28251c3f92f13653c08e4a8812bc5384b10d57cc185a92e52c2bd211625184689293a4f85745392a1dc5a87f12d272564389725142925aa6a1363784aa4a12a9090d48c2745092526a204868711461e44d8c914e21493)
(k 8 24 0x4d44089f22e4f42a89f8c928e22e9a92d13e66c9b94b49450c7f0b92341ed270928c64d8a994e27a27cb109b91e4fc8b94709660ca792708e2fc3f8a713e54d1b06607f13e929260a6b98af0b52ec157454a7a864bc9c9211262725d91726a26a9285093612a45c2894d23a23c468652944944951b49c57c26c9d14e21493aaa1354e432e5aab218c3f89b0ba24ca38bb24a868389271162344d99a26a26a9293d24e4b43c89d1222941c87f0ca5544d99221a29c6489f0c64b4970318811161c4b50560e4a092125a1224f84582fa4e4e82c8950c64e4308fe0485251ed43272564c498f24e1d4a10a126c09b2548b2420e2a495523a1342c97913d224409925f81f50d14245c53935292589460ae92a644a693714328e9285309d29c4d8b128c9091721a2e523))
(br 100
(k 8 29 0x4f52f13927c27a5a92746c27e4aa4645c4f4af13225e25e5a82d52727c255230bf1fc25e4aa6a12326c4892111e4d4a18a30fe274cd0cd23a2743f87d45c28c651a692826c7d2862bc8a86d23a4f466aaa1250c6518cf88d81fccb4948a91712d27a5195f2549f91d29a24e5a89e9363349f09f27a5b45789713632c3f0a650cb304aa362d491842a4a1ec4c8652aa534a1857a5e52827c42a4a57c9193f22e2743d92f11e28c4485794a49828eae8912da2749695724e4a48a93d24223ca193b07e08f4ec6312512a9194625e4b8459960da274810b51164d8658de13b23c5792607f15e8b88119626c9e8d346c24a3d97e628b092711b4e432d3d2ea0fc248610a62364791729a28cb1)
(br 88
(k 8 23 0xa146c518255392928b8a997612613e24c37a2e5c84691b17e26cab8719324784a93d23a5ec6989aa36264508814bc1f45a83da36254a504aa1a4bc669372da2e49ea760b90a72544085ca2e4b51b0bf6c4265570b9534ba851a1a1325088d16a4ec498cd17657d47095102a18255431364d48a86f19a4a46993d1729185755f09913648c951791364f84c9a650c57d27137524254b926a1425b49492711a14c28494a9250c398a30af09a5c88f53c27c4788529a2e48a853236334469350a11bc8ea5e0a4a723e9022ba0dea79662460d53d0cd03f92a4f83f9665bc2541e50d24c5788f1931423784091a5389785790d0de9196a1724e48d881504cb)
(k 8 34 0xa589728c0cc9f1362ec4c86287f1bca50519722049d0992bc5383196a4f42651d10a1726984d8bb16a1f43893514e2e48e99a09a93a4f97e063494af96609f4950d1731a62e44793713250c578c546c12d12528c5792a4844bcb929e1bc4289d2944091d29a33426a5c93e4345a93d48c0af23c27296845a9a58c4e83f10215f2e48d9662ba3e86291e47452c9f09f272918628f625e669461bc46c634b90f623c4090a17238c5095f246254578cd18a23ca712311e5a8579321424b4bb2951705789b87f22ca18970f638ca513634c9186f32256c2f8a71722145a8bb0e22649e90d2342bc4c81214e4b90792542991d0fa0a69388d022c7d5741447704a6341683d14b2742bc8d19a2729682ea2a49c1f4aeaae0eea683b91e0fcc5294408a1132164a313607f264bb1252142f8711932cc1325294e498cb))))
(br 113
(k 8 32 0x14a9c92d11e4fc9b88d25e57c9185288f314588a113e5549e84c82748ea7e4b4bc9372424a49c89a932928429625844354d11d14a50891ae65b45249f8a556c9e8265250bca463294523a53427d5b27a9780bc32a4ab189e89d2ba2c43684e94aa182949ca4a14a9f8378614dcc514921a5b44e91d0a52648909e8bca1a9192f234aa8494c5504b704ea4a29c3e95e18a25a9c8a111a2c4a792325e9d88b89c8b73144a88f2864749e87d095112598b12aa648bf)
(br 134
(br 141
(br 103
(k 8 23 0x54cb92da2c455c4f9963344e83305449a96b65d532e61f44e88712a27c7b03d89f25aab91e4dca781ecab49c5f87f0cd0c64944e95b0e214e6588f26e2549b16e0b125a8b88717e4dc47863d5349c54c9b30629e4f85aaae16232ca7a8e24e53ca71cc2ae29ccd2a61a44d4af2da13a8e89f0fa23c318cb07b13722c5591d13e23c27cbf2d41f44d86327a51cc19532c21fc19962518a885196218c3b87f11d0ac9025396e1465785394945c968a39962ca2544f8cb1654dd2509faa245d350b72e523)
(br 91
(br 105
(k 7 22 0x594449610e223c9d11a0b23284117e1729284e9560b35949108928c578750c60d61bc599551461fc3188f2b65dc558ee24a2b81bc770c62fc478ab1ec08529c651721bc45c410f629e518bf0c62bcb103b11e14e598cb2e656c9f)
(k 8 26 0xe295705907127c5589b10a488b29930a39732fca79373261fc4890a1cc4789f2642ac16cab87311e1fc9f2e4146a78f61724944c89f0f655d7708b047a2e3993f27651c7514f0ca1464c93d136204b116f13e4dc4d8b113a3789d9470a356c2186f27a59c9fb0614653ca699313660c9e9572ee4ec9f9470de4689e86f0861cc2b94f0ab64c4789f11a1ec4d98329c4fc4f8cd1624f46306d1472fccb8b98ee27c4dc6332629c9f96a11607f45c5e54f0be2fc9395708d51ca327e628a787724e59cab83b9572a25a52511a26c968cba6a306bc89296a4f42c449c9f51cc8853d252642443fa6e2ce6583791d0431b44fcb113e24e6689909b13e5a8b914f224468a329d23))
(k 8 24 0x4f85aa7e07b26cb133434d7f09116220d1711612534c9d1122764a8b998a16227c5f0d318a518ad8b524a4d44fc8b0fa156318429661ac09e5594e0ce2cc458de27429cc52e413e4ecd35bc10a4f8631362642547b1fc2742544588107e519372461f43789b1a61ac5387f0ce2644f8b32bc51c49d832764d4518c50c522c3e86b2de34c3f93716a5f8578b10ae2144d95b0e628c2acd30d65bc3789f0fe2648d0630a727ccb0d30fe4dc459252d645c3d8c514716629d3f09b0c52accd0a39565f8628e20fe5190e0b94d45889d0a33142c45b0ab2042e48d13232c5f87f1361ec4fc870a314c1dcd326e1cc8f)))
(br 139
(br 50
(k 6 24 0x588b714e594a296d2b611aa78590c616e488893025a4b088b0ea11e34c6693a11d19a5b88b12623ce39912fe17c388b32ee20cb69732c654c488ee132ac84e8cf2bc4a8c5)
(k 8 23 0x11219a3154f0b329610227d4914e5b827cb734c2e49388216e3b827a3a29e5cd3704f88235a44b0616a2a2a98b933c2ec628b915b14f594c89792ba5444fc49c535b434d671594ec53d4909d29e9b8458775144ed3915b474b70d31f42b65b94f14e5a814c3b96e47a9a15928a51c9d88f2965b4ad89db265cc9c8892dc418b30b134c104bb25a1f44a89c8410d258ca989f0fa4b44a99eb08428b916b2a2a485c9462ec6982098a11e43852c605231dc5989f97229c4893923a23cb709513a31296af232e1a62b648cb74fc5185ba72b48488c509110a228cf2a65b45a87d146b08559610ee156244a31a4172a49392f254434ca710219e48cb50fa2cc6288714416eb29612da29c2b91d0f6214a98a30fa254679260ee2dc5d89f26525))
(br 69
(k 1 0 0x0)
(br 147
(br 91
(k 8 27 0x26e13a0b526c2754f122136178a896205e4c865112918cd29cb682789f28c29cb913f2cead85a8c629e51cad8b51dc264588539725985c97b0a72f2544968b92cc4f87b16a9c840832932172429260f606d5ac4d96526451d4b24634c5c8b35cc264499470c627c1fc4f9661dc5a89b0b233c5c9962466044896d04e8e2a695b12618cb98514a391a5a8a38a713e104cb13516ab581b4a728a2fcb109929a1049f9662d69cac20e2196918d310228c5986f0b52fc9e8b94ec28e8e98529e5842cd65082164488b90cdb064f827cb34ec2cab591d34c678b549427e5388129e174928a32e64e4c5)
(k 7 32 0xe22142184a853c33aa660cb685527a2244196727e146ad96a6781465a99ea689294e2340525ab461562fc9c97216b33c8f0b51834944e9a30f2bd83e8995cc27d5f0bf12a29c5a962172a5828cb14ec2acd30a395619c9d95f0fa2d44c96613249923081051aa25ec3f86309e664968d31065889d19a1d43d97f0be23c4f89913d24c928b92762cc3b9962ca28cc5))
(k 8 27 0x4b452cb297719a292a3963302ab9831590cf4dd510fa2d44b4b123a2c2a289b97329e9d857d5128aa68c08bb2a65aca48ac9464dc6785891a16ea68c515757c4aa6a1375149d90a2d29e84d4c091d28a5fca38a2af25749daae5344b56b1512769285b8b128a18aa696b36e54d370caa8e9e99616253521032e3ba8e11d29e6a4629471dc4d89910a65448a4a2c4235371491775842754f29a2146796b3465cc6682993617c4693716227d651374f4114b911218a1221025a89f16426ccd0b52c426d5f13227a3284d96113e388c2a8e2e45148929c29d212dc26c5fc594a71222641b5470c61026696e20c24ab282f1066246990a2a29e8b913e2c4ab12a1f53f)))))
(br 155
(br 139
(k 8 34 0x4ec6783f83f94a146388599722a231851b4a1762e57b49458d91067aee1c5790a54e4b989793529a454a39532caa4825a8d92a5889a8a091d2a692ada08a46ca10b91354bd5f11b1464680dc0525288725a0cc4889508e5243c89d1724d4bb88d1060ae6451b22cb6946534928411422d42c86d10229c5d871314584648b316a4c853c498a733a584aea4a5b4a68274b917446d7309d1d4114851922640ca5994a23c114890892045a8710a704528cc508948c5cd2d08914e2944c8a309a8731951b23422463022859a4ab28da29a234c492d33a1cc3196d2844e43291b2da18c9185c94619a298af19e1844c8b505e234479620bdac249450ac6524a78bb0e668d2f0b3474b7)
(k 8 31 0x15d25e2fc33c5c94f2420b52752711a1255744e97b1bc32d4927e242b692d0a32945b47d2724a89196e272a089093222c0a55041cccd0da0da15e628ae12a648a08d22c450c334a32043e8bb94e90861ccf2d42e4508b716210e4a8a764c10e9d8a127a1cd730a393b4845aa9219e4eca38952c672d4f099282534469512ce4f4369931021cc5aa5e2b22949d831ab651d6b12120c33c4aa7e0588c65ac4c8534d46f09e8a32552346c08d48c2e51b126324459791355745187d14a4a8ae96e534a0a2a47424e9d8a505c82042eaf61b4ac96d2a258d3d1121621b4b689d1bc5f92d13619411253aee1469a853a428d846cb90de6688d8ae4a44c8710a51464f49a857132284282b098528663ca789b14a938714944f4505272768e96e16e32d5f2ba54cb3))
(br 139
(br 59
(br 194
(k 7 21 0x10633423a648af28c28cb90e624c33c9aa462fe5d852a4e29e5980f4b903c8ca1bc1e49f1922644093a1b438859a3a2ac274a10a31d417b504a39ad32e2ec3188a2c63a91b27228c49c6d25a475650328ae8f69f935272135230cd2d4b707519233c4c8b954c2e40491d13e5043e8690b7324d3)
(br 203
(k 7 19 0x19a25e5584bc571a352c3584fa46272a385e4a51323f8a584e5184cb1624e4285189923a1f42ac9d34c13e5c9262ec58ca783f8a894948c5846333646d3f19b12327d3507b13f2e43196d09a4e4d325e474b703f9922bc28c9f1321b48e8d31262ec8313f0a327ca797f14f46c4fd2f23a15651d5324ead816e9f95b13f595631061a4a594f23a27c3f85ba4654c9799e0de5945b91d33646c24c2eca316e4749795653c8f)
(k 8 24 0x2142bc9d0a094a2ca5045747b31a27c378a52746496e2baa882dada6b42dd2d0a504e518699321414b4a69815e42e434899082294d696a2820c6648fa14a13aca869a4e56c428591562543e8692a62cc628da14624c559761262149199e10a09d2e44087b116284b189aa464b45a85999a134b70a116a2545c8c507e1d48dab60f6504a51921924c8578ab20c978a489190aa982aca51062dc9194616e1eccf53c2ac2ac939830ae1aca30961ec3f89317633c5b91d0931cc4bc5b12746c8f)))
(k 8 29 0x598b93348e8d30da1c41fc9d0d216e3d8379321d43e88f0a52bcbb8cf0cf2542043e86d23a5d85c8b34d4174978a98b328252491891126528528f20f6318830b72842dc850b92ac2dccf11e0a525a5c93e0ba2e4bc9512da388528b31725780481fc8f10a5c8b32545fc678b191e368678a516e5a8678b91f427e2bcb32644d459976b08126478d21144e82c65792f14ca98d322cd098a05798a12a5989f16eb08cd16a2148e881324326598d30fa06f1f4c90b733c2dcaf0732465a86988b2e413e4e8a50fa324750b73141424292a0a564c918af25e1ec298a116a5949a87f19a2dc9910619e1165b8a70fa15c5994660c26a59ab612a2e41bcb30b92dc274488b61725382d8da214650b926a5bc5297b24e31445891aa20ab3144faa616e6995b10610a4a8c91044d4b19650fe334c996d18a28ca882b87f14e1bc3d86d14c5b86523d4f))
(br 174
(k 5 16 0x16a9f93d1362044c95127c648949462a2529a52f6314a18cb)
(br 141
(br 144
(k 7 23 0xa993b1430b7aee5b96112a54c50cc91061bd4f15366cb3859aca58c2caa7b1e2a6c18ad8a516e698ada6a1a659456cb727cbc84e8bf142324534a50ab17e1a522c5996e174b914d16ea781c5352ca1a561022c9d2dc5787f05a0f42685d132324369ad2ca328558b71465846498a16e14a50afa2863e81c49f34c2ac6492a2822ccb289513e6a4a48bf4b54705953f54c5b8a325a58cbc84fa8250c9b)
(k 8 25 0x8f1922e46587f0de2fc93894ada0a32ad890c948c4c84a8a30ee0e24c8a716a2a63e81f8478e616a9d97e32c2dc519721232e4cd09b2849f12314626cbb94325a474a996b276264458af16e284648cd15614c328c529458c26a544a489d2825f95662c244508a093a09cb705f992438699534ec2dda308eaa62fd7f15326c5bc538652525294314916e3f8c5967286bb8af05b99a3243286d12a2d4529530a71f53f29e10a22c1dcab14220c5f89b1024745a8690ae25428ecd8d31364f8228ca1f45b4698e2156254c914732c5b09f1562944c98f2d614a9d8bf2da5dc2954313b49c3289b64cb30274649562bc658cd17e2e42d86f4d4cd92316e53ccf))
(br 69
(k 1 0 0x0)
(br 82
(k 6 14 0x678b704fac2296a797225427cc9141314485972461212dc6509f10a28c9196d2ee50c9488118a334d4a6a12d27d49)
(br 76
(k 6 21 0x8f04992a55c3d8a314e2d43b87554c2ad1d1964bc3252316e1941665b8c906a204268b512a9a85fa4217634854d213342bc7d)
(br 103
(k 6 21 0xa32d43a92112114e2d49d13f284498b6a864749684fa4612a328af1763421264f9721026684fa9226a3b827d272924e4269512da26c518a71922d49691d0da2ec509961425b87d)
(k 8 31 0x4f1469a9564a8b70bf0a70e61dc4d96e5984e8a130a65c3c97f23a63cbc9651061dcab93927a52c2dd3b25e4b4a889b1bc0572cd3f0ea1f4628971364d4418772a628c4a8fe16e658558a0a424784fd3d48ca482464e9721b4698bf2a64844d85596a12a4f4519213242d51d196246668215232843e85f9532cc9f0b3123059a7ea58ada425b8c51a627eb59932c650c5944f8909024a4a7a761352fc9512732c2425bcb194326a34c3189f1465e4b715e2ec6589a9722d43487510625c3e8956144d490aa604d49d2144889f49c2147b09f4bc3a8c91462d427c909292da5449518a5585ba9259d470c28810e21741b8af25223ca49a90a22929e93a32427c6499a1d44d89aad616eab95313d13648c5086f1762bd2f0fa3141bc9508113d23c9195609d3242e8970f22041c87f1a63143285329a4b48e8910fa1ec508cb14e2bc5d8b719a4859724c27c87)))))))))))))
(br 113
(br 139
(br 91
(k 7 27 0xb289126e504b4951226674ae93929a564c696108251455d6d09697624a368b326e4744794a2a449459d6d23a1324748f2d41126291d26e3888991a11a5e86488e9126d4ac94511a2f4b399d1372cc85089a72474a11621a6292b895f29e544ac84953f2be545232da314c6829d3f2a25b4ac9472ce8e8999765140fe8d93307f30c494c528a34c58a7228c29a8e91a2fe2f42ec8d4b50d)
(k 8 41 0x12d27223a4ccb896309f51c3a88111613e4394d2be1ecab89309a5ac9c93f34c46c8311230c23648ca994523a5e95b24a5c47f09918c6cca50a48a48bd34d1b1325ecab94d0634952b13b18665ca293f42c12527c959332a251421a1a6343596d14a254518b32a423a929560a494d0c2264318c313a8da1a42cb104a9a62f4a68548fa17aaf90b2a259cc903f94e4788696a0bd29c8d0894dc628928254c928c5888f2a2186869572562a44692e08f314319671222c4a68b52b655c4684f9525d88e84ba4a898548c52842552f))
(br 95
(k 8 28 0x30c9b87711629c5888314142c5a8bd10e8d9152a64ec4c82d43788110e53c5889942c951562aa4f83144dd612aa20c3a85925a5249a8c916227d1b2d254ca292951c2762548595f46c7b0bd47427227c1fcb728e276c3a3628eab85eaaa2ec559532c68685545088d98a514b71394a43e95312a42c55a2624a9e84353f0c32d45e93d18a50c9a9531469582dcb532c2f44ad610bd13223c508872541f4b528213a44d2504c92a5254509d12b4948909caaa3149294929a244324bd17659c4fafa18a4ac554952fa274a49255e4968a284aaaa4dca48cb24a2dd4309d474574a091511e5f44f8b729e494a19354f52f)
(k 8 21 0x3a8bd2562d41bc4f9962ec2f4698712422a4a093529a5744e8b52648e8628bb2429284c8a148c0ea628bd42c284192ac995314bc8428da192b692d0c54f4468a2976282264b688d2444f84ea3a030c5913e42c8527e50aaa08d2ec8591b25a2748e9471a627ca508e96d2245d83299629c478c508914e1dd470c918a2145386b1769f86296a1124f8b3494125475370a72b24e89b94a32c5d84eac253c4684e98a1234bd4716623c9ea862da10e5297a5b90d)))
(br 134
(br 103
(br 101
(br 147
(k 8 31 0x928b90b92e26a49e9612b29a85fa8e4e9b11356542e46194527abc85cad618429c710b926c27c928a7284274730bf1fc12629c17d252744f8a1a4223c3e9450a751c4a96b2a427c8e9452c21a4a388354429c811954e427c2852512a26c438811065189c9611869682a40749f30c3e8832720ca4ad792d62044a89b28e46809c8d1061cc4a83132a5ac3a9511524b44e9350fe588a184f2dc11e5c8a1053a6a5f4bf0e22342748116e12a588b38588c328e4fb0e11d1864e87d12a154d897d28a23ca928608559ca99475ac9ca660b6a8e28e28e4d4a294d61cbf236a98ab9254ac2c2a3b2a1434ad7b2ce24a5e49b9332b2059204ab99b2e2b498d2a22e424d1d27406e9593717e0524789730e59c5484eaf620895861a366049196b2a29e8a38812d628e8e906053a36a99431865ac9e97b12e20c999670f69c89c89e5a89584f93a5acac86312a2e479)
(k 8 27 0x2ee30eb094d2e2594bca365244ad1d2b22569e9451330a95f5570fe2665b895a8654428699a424e4968a49392c2292d69332da544b9a4a28a24aa192d15f4ac99a4611a2744a92d15e266958f216a16a919332ec25caf9571062fc3e8b52d2584cd94524655499aba12d5b431e9c91d3025155f139564a48b19492a4c385daa22dc9a9210b9abaa184e52b30c1f4c09214942e230d1d36e1251948ea8e31e278a704f4e44f46194d25a4849c92526a9583b91d14963d2306315f30c3c9775ed1b4dc58d6b))
(br 95
(br 141
(br 91
(k 6 21 0x7522c5385126e21c478811462a41364284e0f4588ab8472e22c450ca72744ccbd17111d51cb50b111629d9d17b13628c9f88b28e11655a7217a3f8448a734c5ac6d93711628c6f)
(k 8 22 0x1531a62a64749597a21c588399721a64d46055323a15c204a710e4dc5e8772d64e8a79252c621c6d87728e2993f0a11b434d3311d17a2ac3a8530925482c44aca34dca38bd0e621c5491619a27c4387730c2049f88b11d4dc8584d1b654cb5847b2e29ca396a2864cc9e9351865b42a456537474a789508f4ac186549461472b25494e28e9c854855a7e4f8a387f19c28c5393914f27cd312b13e4749b0438ea2fa8e8db1a654cb189f42c54c53c9f26a4ace59970b22a6a3895a860ce4ac4d04aa8e2a4b91251023a82ca6e2e65651d09f2562f8db49c8506f03951c28e55d554ac2545d0a722c4f88114f6045a90b0214a90fea390e4d46d8a78a91a626c99ad609a53cac9631b62aa4f92b1164cd7315f15c5649a8ee0bd5f4508b916226c458b521655427d5908729c42d4f0a74843789c9025ac62d4715f4ad3f09aaae0e69390b23c7b))
(k 8 31 0x29eaa88b05ba4e22d471674cc9f89f12b27e2e64acab9332eaa385dd5550c50cb7127474ae8409531b6a88b492b10250ca79472a258451a6a92813a5b8865ec1a8490ba1dca393f2ea22d3717625651c29aa89462c4458b74e449c49d532ca27c5d8b92662c52d1250a351c484a898d2e25e4cd93d30653caf9610ba2044f93514351c2a6a3ad636cbd8a1a5a24a95a4e1a654428cb70be4744597525a9c821495a4a4fcb892d2a257cb5a66286bf8bb1ec50c26a92a562568e8d1ad62fa5b8b123ca4860d251774fcd095958c1494fc50d372dc1725b91d4e44dd2d26a59cb085193349d0b))
(br 147
(k 7 19 0x4ac3a84952b0ac9363a90a48ca385397a236a185d12e11233826d392dc6d86d97327c27c2d5252be2c41c8970de1363a93712512553c9516e1524e4b38b72ca6989598650c8f2e42ac4f8b528e1446181c93a4b4a888120cb08a3)
(br 65
(k 5 23 0x5c93927e204b89372b245d2b2ca4b426a929331024fc8f1364745d8ab0b948ca888d17a2bc5890b)
(br 71
(k 7 23 0x5549c85115218c4993d26a29cab81a5772ca9294313e5c8c31214dc45d2d162584af84ac4d4858ee26a4dd390618ee4983bb0e5ac4e4b715719c4dc5b88e11a5485889329c2acdb10b1264f89c94f13e8b85dc750c34ac6d9a65c88746c8e8a3)
(br 146
(k 6 22 0xa9a2e534b694313655c1c95d1694cc96921292144b289f2e40d626a1ec698429525389526e30c0a63d83d94e5943483d9362dc18c5ba6e16e2e8511dc4f9728d8a191d28e524b095113e14495a462045d8a3)
(k 8 37 0xb70a129c2b8692c226e5e9452725cc53d6b2f21425b4af9472c234cc19532c650cb59452e65348b2ba16e858ab26a2421434e49b97309a8ea9987f12a18c588538d2272a984692610a2669b8de1263e85396a26eb18c346c2864f41b95f05e334a71125cc3e8b52ba30cb59492664b4a28b127e58c3893513691846cb709c8b125a4cc5929c4b2e45d89f09b94e8e83c8b9053a465845d8b51dd670a70a70ea5b8952c627d170b912e2545789d174172918a3835a9e57c6991711224d1b0ca24650c9face2545196123a27c6714f03989b2e4618932ae0f4258d330e21cb197313e8d87514645c5d91d1ec07516e14e2dca39551934dc998c32869c8631552a4bf96346c53d2d2e44a8a313e45c5d96123aad85e836c4595322e4e4a18bd0454d4508a79361fc408b113e28c850539725ec4f95f112284579431621fd4709b2542ea361330a927e498b113e30c9a8a346c3f89b08e25c7b2c22ed2b)))))))
(br 139
(br 98
(k 8 28 0x9c8328ab05520c5396513942c2ac7b07721c548b92d61441b48d139204378cd23c2cc9317a0674e44e52b0de2723a83b95656c2f51313721c4e4b30ab5346685128c28c5912b2b22f4ab97d10e26e9c9232d624c898b32921bc2888124413930d1b5fc2ac53895122b8826a57d39362224bf9461bcb59612ae4949f8590ea53495a8e1465d84e44795d24e55c378ac88f4b4558590a21e4a325c14ea3829a488ee1949f92d226b283ba721ac2e58911329e0eeb8a1606d44c8905583d0fe29c3b8634e44991e49429e0a6a3a2629c4e4bd2762ae999352365345186511319c53c6b0c628e448771ec23c26e3b8a74e48d98628e4e56113f2c22ba42c6188917a23ca78a68a2494910de624b303b92324a9b8bd2ce14c479a90ca44cab8aba1611ab08479132bc2247b2ecb7)
(br 89
(br 93
(k 3 4 0x9f2f457935)
(br 141
(k 8 21 0x338a798628c56c858d310b0fe0fe9c9224fc42d7308123c56c5653709d49430ca929a2851d2dc29c1bc2dca753c4795628e2f41fcb098628d7f04aa7216e8e8ab264b1827ea793511e618710852d43c89513908523ab997a16e17ab987d12a2ac5a9721224081bcbd34c2dca315f1565cc9909118c9f04794e2724889f10e4cc4993726a0fa20817242a9e33443a8e1864c84794614cb191d2c417aad85ea9e13e1e4478b112a4c8a308f2e49b86315213e6988720c27c4d4a69864cc6984f84f9a6474618992c430ca94ac53c5192523a20c9a8771261869b861a5623c44895937274508299722a4af)
(k 8 26 0x5b8338b70712be9f8c89465e85b99a16e5c8578961342dc910b747442dad0b916e538c292e0bd42c2dc48a9e27eb98a15ac09a4c96a0a78a65cca313e4a8630bf96e4751301dca782290a5c89c87730c408a903b9868e853c0d61430d6104d264b716a2bc3ea9a17216144ca997316a2553926656cb189f2ac16e5c825cb73348f0244b727c5a51d2c616ea39a525a2ca939791535b44d4a69472d654c898a30fa4dc4a939156a884889f2726989a84c93a2545a8a3584544af49419c29d2506194e25c8f2d628cb984495e34c209062722729aa562e212629c34a5b922284479614e4b18b9a3a1f42449d0c326434c8314f27c0de51a56254b1)))
(k 8 28 0x51c122938af2665cca48a911e4fc53c9f16217413e478ea11e358a3882a69131370bd19b1132c42f52d2dd4f2be4fc54cb98a15bc5bd3513f30c41853a562ec5ad6307b0b722c8f03b91a2f43e95e25644c630d32be18c5d85326a23c950c311e0ee8993b59c6145a93e4cd3908524e51c51cb71350852dd390b510a618a6a564dd2504e48b2be55d710c628c358a917a1ec4f8c32565fcb198709f1a44acb113751c2bc5e9062542545e8a60b99229b92b56c2dc4f95611626e53c6196e272358448a611a418691471ec24ca314f4ac30c8f0c32c430ca90bd2bca707716e24c3c95f0d61f4578ab27e1ec3a8631622f44a88334d1b)))
(br 147
(br 109
(k 1 0 0x0)
(br 95
(br 91
(br 190
(k 8 25 0x4c83683b96b264858aaa664f492a3a2a29c84e4a11742657b08519ab88448a230e2d49a8cd204112474772e264c9985328618c50d7b51c134475571a65343d983216494224bca8e142488ea08a4e43d91d2a2099134b798326644c488ab2ca27ea38511b418650a162a25192d0a42848e93312210a284c30965984ccab102674298511221fc9a83fa72266668822864cc59885ada59c8996518662833833853922264a8853134134750fe5884747512254828c5c4a126a1fc5488f112174770c329e8585125a2c4b90a728e144408a9336264bb98324a1d4209731330f49d90b1722d49f09906f2e4bd)
(br 34
(k 8 28 0x9f84f534c49212f21220f4358731565389726627c29ca18be55c898d3161334284cb11b22429842a4a0a313e1442485d1dc3a9252421ac508ab0a6514c48590e618c5888912e5c8650770859431dc9f8d3474594bd91327ea38378892cc4d4929220b324431889584588aa8972162c42089110218c9f93e2c25349b8b90511429287530c9d18929a2a2a396105f27cb509d059214bd14328e25c3a8cd16244c9a95909d21630c7710227e5a9610852cc55c9f14760c5349103690e328bd2642d61225993f51cc5)
(k 8 28 0x4b43b91b6c4449861cc6982449944c30c7b04d14411d5c44d2c453c0a1245372dad884b0a65985093e19a2c84f9721861622842b13261ca28ca2a453c27cb88cb2f66543197326a4ecc32ae4e8d88bca266548114f2f21465397a29a34c2845cae23324d4909551324e8ab02b2f4a885309d334a2a660cb214538992363065953f22614d43189026855aa25e49da3a594208650a214e6184c9422e43f89f0ad251711622f427c5cd1b366159452d422630c2b0ee1025983797a6287509f31627666c5593a13c27ccd23659c62c772f6276b989d8a62765a8b79474fc4dc9d8c614761c9298950c51d1304fd1d61cce8ab15149427453a6610ab884888114c3d89996a0f62053911d1323f8998b5132624cd9131462e4cd5ac27e538a312e2ae4c84b13a4dc208b90ba5841649f226244bd19109d4cc898592da29a6987b1392145ea1606f42c538b53145f)))
(br 97
(k 8 22 0x26a999512ca5fc4f410aa693d166aa92d1592d29a83aaa28d8494852425357d12b18c2845d0a7085264508bfa6e1f41f44885596634d6b07b18c5889297212e5a9454e40da4788516411e9289d16229a4295f2b22ce4ed550834f42d28d9515b4a285ac990de4ccb993b2a618c4e84524a9b83fa568e846c5bd254e42cc4cab22723588ea664ad431252a22365ad552421746292b2a4272474650851f46284d1721ec4b97a0da1662ac9689d42ca19530fe29c1f4bd0852e44dca98eeb88bd8c0aa64ec23c5d0c6346b589a952152928a993b5f4b98b599750c69c4b13957ca30428a946cbc87d11b2d43196b2660ea2d55125a08a1f4428871061528e93a65855446cb94d41f4cb07d20c53c5908528432c47ab212b4d4c094e11e28c928a11bc9f)
(k 8 23 0x10e5344d83584c84c962a389b13a5a89d8fe043a36534c196b51c6994e1062e89d89f32c4ec2a65393e26489abe13f13e4c8bd1390cb50cc38d34ec6309d96a4782766584093e1bca19629982a4731a6a79251250ba2420aa244992e25a5472b229e59cb8a6a44c9694527a10251c4888725a4eca2971242584ac93d50c2d6c095316218cc58de2765e4a293527a2d2484b095913e5e4bf9452ae62d472a23154d0b309912546ca6a8e4f4ab92d18a545390a91221fc8d88729a2da27c9f98724221c5c87307729c3188da261730c6a3a4a1069d853a7a4289d97a3147b037866932b591e0a7aa62cc4f9351224e52517f23c28e92afa30e9d8428549323da66558548c506f19b51d2525a18c1649f147156264bd1432d45394601fc48ad64ca72214a692115651405e9515c51b5acbe94553cd988da6a132ac8bf91325aa384c9392b28e84c84196a28c8f0ab4cd0b)))
(br 83
(br 101
(k 8 28 0x19b0c327c3e8b512a1a44684fb6616e5892b09919430c23c34d5927c89896102c7830c714d427c95a8e09d5ec8705f27acb8618b211a4ac30c518fe13e6687916251c5a87d06521c2dc4f902c284b830d3d09f56ca58732f24e45a8a30ca44d5f09f51c6cc9510eb083f8588ca3d8588255790cd13d23cb708530c89abe2d49292616629852d331a613e618ee1862721fc24c61a3a15c4f4872cc4758f1475842c84394734629895058a722044aace31eb78995ac13a186c38d32b2958498ee2d44385354c18130d7f0b72846684b09a1644a8b10ca0a10fe9ea3a4dca191313d5ac4745318a2d52313919a1dca69250e22144c858a3a2a4958b513a3149b)
(br 88
(k 6 26 0x668b90851342991d1a64b4188428a25b85b94654434c5087f0da3c87b13209a40851cb31f4ab8590ab2f4238a912a26c468b5)
(br 145
(k 5 24 0x27a26c448cd10a50c53d710794cc19d1326e6245491b2dcb58c50b89726198d10654420d610c328c8e899)
(br 76
(k 5 20 0x30c551062443785f2a24b4368498f21c4298ab11223c1f49d12a28c4b8a9)
(br 98
(k 6 17 0x13f0619465e9250b92ca29e57c49913286a397714d2869f8469251fc1229f848877234d698113a144c306d1ec4e4bd2dc4182353514212c5b91e0de6985b8a39650f65dc6710623c23cc32a626cab)
(k 8 37 0x508711722a4df98331e57cc30c324c30c6903924460d2b2cc30c4b05327aa385c9a60fc2c81668d98626c3c89d15219c3f8ee1562b85c96a1ec2f88d2145189510209b334519670f65442f97a21c2be53cc190a51cb394b26634c4093e17aab824a598571464284b1a62343d85f2de1665ea86077177214558930d624a449721862683509f179494cd03b97213e4e8e218627c498870fe4b4299252a24844494209f90a22a7213a32830c9d19a368228851262c8428f62a41724f9392f42442741e4bd2e4508a9112c284e93613e13e53c9f9392263b8a3abe126b588917926c5491a13d112228429422a51d04f8711262ac3c8d30ca2248513a51c66ac21262148116a5b81225c434d392cc46d1d0b94ac0fd430f6234852ae0ee5188128e17d46c5583311b4e4a89572f444c8754c04f8a25b97208d2e4a186d2c25f4349864e45086b10e28c5a8cd12a2048f))))))
(k 8 24 0x9f14f1722721222144d13e12e2747104890a5c98609d1952509d19a04f8a21c4369864891219a0cd475252721b4a78114a1897274c30c342c4089c9622988e8d32a42149906f28653cbd2cc2a48d08509123a27c3587b30c3289911a44c409421d41865c8489372c2564a788f2744086195226e3a8228b30ba1fc4f88123a5083353309d494b093913366c618a61334e48d0b92b2898489322665e89ba463b8a689cb1e48caf93f06e50cb0859a4a1664f8931322142151d06f2849b04898127e1391d48f30c12223caf85d2a2b8a662f49298a0a118a2ca4c87b53c4f88999a1fc1225994f13e14c5c8a91421ec4ca4a122bd85ca7ea384d9132960ce3d89c8ee274c096d2d40b99664e88d90a0ca4683b09e8e96f0651d44e46308e93217c499330f23b97113911e4d8b99392d427424c8f4f457c3198f2de46cab94329a1649e8b524aa39610af98613c6705c8414944f4c327ccb))))
(br 149
(k 5 16 0x18f11b0a11965e559132514565613064ccc31a651c34d2526a26a6d943)
(br 75
(k 7 33 0xd597f0fe274a49510ea234628b92dc2fd2d0bf2444181725b8cb2fc2dd2d51c4746f2c6216a9896a761965d83fa460992dcaf13924c2fcdb10b53416e89a9e17e48ca30b91964743b9862469a8859232f61844c8db0ee54c3eaae484928a7)
(br 95
(br 150
(k 6 20 0x1b68d9530b713f11e26e588b742c6d9354e436d332c60b716d5ac9aa6e59ca28a72ae53c2dd1350c2dd6124a26e9d85b8992ce1328d8a729e4cc909251b655d471431ec51ccb1432ac254519251965d89f)
(br 171
(k 7 35 0x27a46cb19894749b8bb2aa5e4bd8558d195f2d61ccac98f3124f4bd9552dd512e25841d48e9372b2584991b62ee51cc79933062ee9298d2f62f4b59632a65e4ac8db2e2584b788318c594a315327c44cd313f59c15f4fcb72362ecb88a32c2a18af996132588929372e25646d9535245c46d9632a6a68518d327a50c4fa9e29a9d855a7224a46cc51374d44fd45)
(br 157
(k 7 29 0xb70a386f5244cc9f1662ce9b8618b72d44c8b3a422ea9a899abe5e4a98a4a7a54451d6113d6346586193d58c9c8b085ba725fca3a9e16e4dcb3ae68d89a95150ca28bb13917f5451d0aaac251c908a32a6634b191d2720fc399432f2928db)
(br 155
(br 133
(k 8 26 0xb708516e28c548a693a2649109113c214db0fa3144a8489622d51b14d29e54cc29892ca6049aa7e29aa89792ba05f564aa9792a6114b295d332544c08ca29e4cc419772ce54cc097927e54446dcb08a594bd0b75145d830c42ab211627e6193a0a930ca315913c265790911f45e4bd16a11b1324fc9138a2f5332a616a2f4b114d36d1d0b514223c998951022f48e8992de10a46d3f2262ecae95128ab6815e2f5712be194cc96d2fe5946297946ca881845e8a346c458af27e1f4a889d55426c519062542364887d2a22f44a9622d421c14cb70fe5654708516e6d94517657549)
(k 7 25 0x1d4214910ce4fd6b30c2a51d09615930c990c332c9c8a3aa22d65184798a254408db14750d1b0db18c36d2513627228e1621468ead653cd884b16b23aba8b50c3a4257c991332be59c4593f66c2be8eb3a14d4758909d14e6d84d4911465548e93f13f57cc311d1629ca36272299451755fc18cb589929a28c2595928a2d64cd1d26a48461a863661326da4a5b86192129a4fca29392a218c8e8a3a865742a53318a0ee5192513634953))
(br 154
(k 2 3 0x42ca3973)
(br 71
(k 6 19 0x13348430d390214b742cbb93953c4195d0afa862269ca3a1865dc9f0c3242c3885ac61513065ba4a2ec27a42c5daceb580ee8599b2e646cb596e20caf84b12a2ac308afa7a2a29296317627c87)
(br 141
(k 8 23 0x3793d27253c9293332e2c41fc266c89325349c93d0a94942ac4718aa384c85089924a53ca922650c6289b0d60fe3385911625450cab29c29c9f0ab28e2584c93d15348451d3905329c2b84b0b327c698832042a4a39492f6564b095f2865445e93913924a2547f18a14729a99a1653c5d1471471324f4ac9390ce584539432ac0b328e429562d42c9b132a564b0a1634c0ba2443387f27a60d8732a53c9293914d29cc796116a12cc318a3b8485472d65642a53d2c24e444d2534630ca798313653451cc51a657cb984758750c7b0265554cc484caabe2d4b09392a24f4595831875ac29c379562cc2aca193330ea48b5a4a44c1fc558b32de5ecb598351c6dcc389f5ccb7)
(k 7 32 0x428a388e89b2d25b4a38cd544b71769296f216898544b7524ac8b128a57c5e8c329a5ac5346296517a34cb699b2f658430d3931654cb18bb1062552114759c027513544c29952de286b296e524308b90d2254b394f33a515771865ac5894d24216550c2e54d13609d5346f30629cb3aaa57ca98832c62ed3313927c4cd3d))))))))
(br 146
(k 4 12 0x8d88daa2484b78a327e2ecb68912720fe8e97f)
(br 133
(k 7 28 0x8f05c9662345189a8ee6194d2ae30a292449471764e4b99452fe9985d93603d314af09fa662bd13008e5945797251c911363151b0911946693f05ca9a13c3a865554535db2ba52ca88d1b5e2365e8532ae5149aa9e1864cc9a8999364fca894548c2ec898772641421863296626c9996d17a2ecaba3a27e44cb5)
(br 137
(k 6 21 0x51cba9431471492f6b89553125746585327e52ca897f286b29231335144c85d571312968ab97607f46c6d8a795e4fc4fd2d28a9c8af89915e46c9c87f11228a4584794e15e5e8c79764fd1d)
(k 8 39 0x14d46c9f84f51b0ce1d45e8a91262bc3f95b1965d4ab94327226c9f853234a595d2e45349c94b27eac88da923464cd5526a334594aa8c527209b4e55935a90855d5927e2bc6697609b0ea5c96211e53c90a762ca59848c4f5593328d951296574b297f29229a1944493d1665cc2995b292a3868d4d60446ccd26a24650c999492fe57521059a9e57c478af27e194bf9812c41bd551432ed770ac8b946c448a90ee554998b319a5fc604bb30c61d6d15f09d0410c311e234499730fe42859a722244d8b12e42c49c8811866684697a8d851d390de56cc5181292ab8b79852da604b297f2662ed3f13215f18a8d93916650d590c314e2349f95718a2eca38b12922bca7a6a52c5355d244a2822428c23ca39661e95f46c4c8b515f32c48c9b11624657865aba0bb5c45994219629859ab652ca281dcc31763345e8a32fe5bc4494b28a5747f27e8e8a888f27a272ac96d26a4ec5ad472ae13351d870c32bd2d))))))))))
(br 137
(br 139
(br 76
(k 5 23 0x5791d256698ab2b654ca093f127295251251c415692aa242c5497f16e17caf88f0c92d45d8bd)
(br 98
(br 106
(k 7 28 0x298bc9911562845baba52d391792f43625e4aeb2aa08a0b1a27eb68a084896e2d6b881d17608d5e499a569682045b8a94944115d1a42da5d54125ec083787d2ae654388592ee56ca59652f26045592710e4cc4e4b79332be4fc1f5bd2f22dcc09570aa5384691e2722dcc08da6b4ce829afa272b8891a92274b6b0a08224489)
(k 8 23 0x4946f0ca1a40b88711a24cb697329629e24cb98b32da52985064a5e544a388d0c69a311a334a512b1225ea725dc20c598fe0b34dc2989721c1bcbb1391222c892a4e1664789784b8de2245d95617a5745587552ca30af296164698bd0a50b220ca386d1025b4651ec2cc558590ca234a385797a2ecb894e14125a4cc9b94f15b49c4690b2042499d0e2624b58378370810ea1fc3184b07a1546b32a564c48b904b885916668b20de2e4a5a4a5253908124a48853c911765e84dc22c55a9e194c48b91229c8bd2c626e5d9254bc5cc3344cd652b2624af9630e2c28a7ad64bc0b29c971112a496d0914944e86368c2444fc3288919c4795f0665989692f324b7))
(k 8 37 0x6689d16219a046a5e5249283f1621bc8b0fe2245186327e2853913a11a1423b9222a4244458b123c59c35885282274318b129451c39e45a7214a248350e22922e849b3a2724284591a3a96e1250b913ac28a914a1c45096b2161392e56116257cb72cc3e84792a0912dca38a32bc2e4830a34ac6151d0cd5b42dc938a90fa4cc9689511e4749585ba726a85b8a121c1565c8d52d42945b8a49aa2acbb034d25156598a92e216612d1164fcb289d1525ca9e24a478929421331dd570671ecb70ab20caf89c89d3546151d15e1612cca896a1a61026aa5606734c5592a14a5d94e0668698b222d391225c8122a78391641a8b31394bcaf96e21c2e4af2da3545d91d2f453ca485f2c22a4a295f27e42c588af23a1b42248e9aa2f4c9)))
(br 95
(br 101
(k 5 18 0x5880fa4b5493248e8632862845c95d04295258a5e29c524b519a26493887)
(br 149
(k 5 14 0x25e25e9b87712e314a99590a351c51c8d99229c2f49917b494b6927)
(br 109
(k 6 15 0x4742744789b89b96e4e4b69532151b09ba364c81bd1b27e5989ba5a12d2747508f2364a89688d96eaf84dd1b58455c8d89c9532165b43088b08e1ecbd11b4f547)
(k 8 30 0xea3122ee92a3a172a0a7e49cbc8a729e5b88ea6e5ac4a88eaa63143e88317609fb3a5449993a12513f2a247a5e49caf93716e9e9921371169ea8e63416e54c9ba7e204648a70fab68978a091d2dd5d1252d40e2254a3a4a6445a95928a5045593226e2d4928bb2a251850cb723a8585a4b89452b24292d29e504494a086692d54d2714657c9b94918a0a14946297129242c4893a574478628cd13a28446c4748d91614115b4748518a2752528a18aafa7e1224c96e10e3e8b52cc4742644fcab085284bda362d45252f0b323c5c84e8752ba22c5a96e588a991b0b92dc292a39410ee4cca190b09b0de4bc5988b4dc2dc8708b2ac910c52f25544389d10a938a48174b72445589602e4388b250c969392dc9114e5145a8954fc28c5b81bcc52ae1dca1a9e2149385ba662369f8938851f4c907b16e42c3341bcb70b722c9f922146244a887a1392e5335742925193f20c4bd1d153264bd))))
(br 147
(k 7 30 0x1669c8b946c3395724657c4f409129d873461225e99546c3e88725e204a1855939314a785b85b494a285992a9f8991461226984e58323c16e598bd18a548cb0afa8e95834c4c83f0a653c4097125621d3f0f623c629061d424a599921564b8db)
(br 101
(k 6 20 0x8b1361cca7831844aa648c574951363789592e1923d8548be19c4bc770951fc4bd6709723c9289310e05a9765b94f2fa5b44b8b125a3344cc6718f4e43e8950d54ac22415257a5e64854aa621d490b113a4b4a7)
(br 74
(k 5 22 0x6a6a8de24cbd11a5e4c50ee19c1bca52c22ac8d92514225c4386a9522c45a899)
(br 149
(k 5 20 0x459aa9b9672ae53c55d2516a1d4448a10a32941bcc90c51ecb08b112e19c4c877)
(br 169
(k 4 14 0x27228c4b957314a29510ee18a8d93f24a224508b5)
(br 71
(k 6 28 0x46c46cb32e61949e8334b3224549290ea474334bb0e2324474d525e9b82c8598de3b88e83a0a536ca10c91b44f4811491424d85398a2645a92506a89d1064745995259c468611322d4538db2bc2e4ab)
(br 146
(k 2 3 0x4fc8e89d)
(br 76
(k 4 10 0x548bd0ba46c3a94f10a2744d8b3)
(br 80
(k 5 20 0x13f28e1d4298db25e9b85c91a27a4e88123a14e5d86d16a314b70c225c3e88b)
(br 62
(k 4 11 0x14ca48a328e4fc4b8671625843b889)
(br 91
(br 90
(k 1 0 0x0)
(br 68
(k 6 27 0x850a71b625caf8931466685908a1d48e88d0da1225482a53f22c2e46d9360ce3347f10213a6a8bb06f3244f48e8c21b6bf85f15e4bc4fcc5)
(br 84
(k 5 15 0x1d4b927a172489452864bc214771432e65b43b8ba27a388d51922ec9491d)
(br 69
(k 7 29 0x18a5548d8a50f2214a284b2e4649332f4b6862ad65e426e5ea866141f86d94e0f22ac6494509629c378db2861d41b86727ea784fd371ac334590db5cc2866d8ca0c52aa5042e8852f21941a8a70d6324a291d2f41f8d54f45986d93f1aa1ac9c91d1fc1b65c92f1661d451cc51921742087127a3548eabe0a38268ee488651921acbd1023542e91d162294af)
(k 8 24 0x429b62ec318a312221c498104b914a244648bb1261e424c7128a5e85c85e17c2f47f15e0a69781bcdb1434fc12e2cc428670ea5ca9e0d4b684e53f13a1d46daaa0530de1d4b952414d6715e0dc9b05e8429b610a48972354a1a7a17a4086d05e4bd29217426d9506e1148129e5a45184b0e2234aa89f9722741bc2bece8292726dcb391b0e66a8453125d43894f2e61949105526e648753144dc6d87f0be1b44096d05dd492f4c515d4f45793f51c5844e446c9192d36ca2915252474b695525e0ed3709c94f4fcbc8c91629e81fc6297a5e4b582f18c4e46d0db51c09b244bd0e23543148d12f28e53ca292923a5849e8711b6244650ea2c55d0c52041fc628711b61b65286d0921742f4790ea0912e48512f0f618c36893102668b1524610a789d28246ca394325e17a1bc910ea5c85f053a6e3f89795e20477)))))
(k 4 15 0xc9282629472c24fc3b86512e5e45d91d2f45a967))))))))))))))
(br 151
(br 94
(k 1 0 0x0)
(br 92
(k 7 23 0x2c24842a54922e12648828ea68a094d15d4d43e891a4a51ccf14234c6299629a4949c9452dea48cd22e2952b067925274a299d2ba2bc1e88d90a18933ca915d25417e53c6986f1362449d49c4857d22a334588ab14a42d55051c30c97162658bf4ac488671562dc938a52164dd4305b8bd834a2a679962c4559274f42dd3f)
(k 8 34 0x1862ae0faa899e15215e16a3d837a4659c952822963545a9672ae4d52502b9623549f08b13e4483552325c2c44f8972844985354f149574575551774949e8af91a504a38474770a325caf94b282495431954d4cf06a94929ea394109b494448c91266981bd5b0971fc2a4cf0a124c3185091a13e9a84dcab8af2a52530d2b10e067aaa9a82a4bf2d25445a9924752709f2aa1d464866a42102325492dc544051af64d4ca9692a62a4c596352cde8458a32252b12b53c53d5114b4fc63c649360c953d2d27a5785d92b122ad844aaa4cc25d430c927e5f854c3193d2ae4fca18932bd4705795251cd30bb21c1465fa4e28e22c5495609bac2524912aa50ca38bf2dc524bc8cd2c253c969332a2294558c90e21eca388726e91895809b5744ea42584bc93d4acc912b4d49c84497628c8a8b5142256ca88d12a04ea4a9583ea424f49b91512e1fcc09aa1864791b12621c6692732cc5)))
(br 146
(br 101
(br 145
(k 4 13 0x4ac292549431f45b8b90aa1a49c867a6e4b46691d)
(br 164
(k 4 8 0xc08b92823244ad892a229ebb967)
(br 87
(k 6 21 0x19e135116678b692a23c3e86f1aa1aa4d81a4cf2866489909b27d2b2a22e6438d32d61869d8485372dc628b3)
(br 157
(k 6 21 0x908c79390fa52cb496d23a31eaa84e9924b49e94149c5bc8b0a925413e939873062eca38a11a658c4a92d4ac2564dcbf0de4a4a098755c4dc4b49f2de5d4b195723a284a09391764a46998f236a98939aa26aa795d)
(br 147
(k 8 33 0x9955454ca385c8c28a388311e1f42e9432e46493a1523685f902354b68a116a31a2049e92a678a0a5a13e9c864b0e2cc69a5613ebe824cb310e59d7b2ca1e45b83fad654418616933d55634999ad2c22ccce97d05497e648bbada0b319e604c3152368a0a8e1122e4505472665b85549d5442742cd5553430ccd0b73142dd394d42143e8d319a30c4a8c904aca917208a4f99e2646a8c514130c27cb712b13ea685f8fa1726681f5472d65993a1a6b682e44f96e3c85489f20c9ca4209993d5a52b2ca56c508d316e604c396b2725451d)
(k 8 31 0x28d4f4d4968c909b2eca68691355044ac5dd351928d95133c26c5b94e2646a84accf2a23145089730c8e8999291892529b86d1062ecb291d2fa4f49a867921176a088ea9632ec19512a44384b9332ce61ca893e12b50c1292fd2b0da335552e656c9694d2ca58c4389f316354ae9792ce5843549a85f8b750c3e8bb13e9097b2964e4a88d318aa385dc4f54730a574be96529a54c9b889172504b39791355849c92d16e6797b18a34ca898355c5996b))))))
(br 147
(k 8 24 0x1f4d50b32ac1352d64793d30c3b9390ab2564089b1061563547b29c1668b8750f651855a761aa1bc478c921c0d21ecab28e156518bf98607b3252b0ab034992204c0979272be9b106617c2295328e5997e2a24fc2ac8f0ea20c4d9370f63243f92611e29e4e49089b2a651c3b89529ca505393f272409372aa244518c304d5552440ae29ea08b621d4717e1c45049c9ad2044489e8bf5e41449c92130c274d5091324b31391924cc4987b242478752dcc510a2646789f)
(br 76
(k 3 6 0x4b426e34a5648cb68a5)
(br 81
(k 8 39 0x484122599372a25e438875242284ce8529161f40de4e8cd09e1c45c9390fa284a084b0ea3f8349a617c504830af23cb28348f626e498bb1c9053674a88bb0771fc4e98613a2cca49aa0ae0ee1746689d176618631aa4483b8c314abf8618b21662242cca51a630c2385f11e164498bb2fe4385787f29c25c648bd94a51c418b356c6b4a78b6af21d4528649861225787b2dd1709098615cb28a10fa5aca997e0ee56cab12b14a5498a14267829453a2e6045c87d08ba6e2cc5d8ab19e50c6992326a2a44d8b901a2d4be88513a29c908971a49e9292544089f)
(br 98
(br 75
(k 6 20 0x93730c2b86b1762449691e24c6984a95315657834c7d11e16e4886199a2425c84e54f1dc53caf2cc0eea794e11e3d85782d26a95a2e2fca1933)
(br 61
(k 6 23 0x2ae102bc93f25a1fc4ad392ca545172425fcaf176040a721fc458a9246a79565544ac8da8e1164383f92622e5b9331921564d943)
(k 8 24 0x4e85f88f07a1653529e1472fcb1a421d4244c92925b85995610e4a95706f26a9584dc4dd2b1162948f14e61c379571262ac4a9472bc548d52a648c4e4c185d94e56cb988f0630fa2544386905a584b307710ebf84186f2942841dca517654c5497f08b48cc314708729cd30a52242bc619510ea204b28bb0ee4982eca08830f25396d2363342e8b916a2a45288106692d29c9da721d44495616628e1224e573504918c30c32c2274ad98133a5f4b694d2ba284b292353c2458907f2da6a87515e18647856cc32465d96e0c31652cc2cc52886186cb939244b782f24621ca386f0d62722729b94730657823c1e4b32dc932ae1414e4ab1a616e5d8598b920c5bc275352a648ca692d0ce55cc7a56b185dc618274b18ab23cab92b25a34c23d4d2463b847a3629a30c35106578478c25fca395307d14f2564e8893544a95b32517)))
(k 8 27 0x172678950ba23c3a8cd0d22043d85b9422ec4193b1362cc998c319203029f9411a69e953050a7e67921214d18a691d18634c5c93a54847aa22661ec398b30fe30cd19472c233c9096e19e204a3854ada26c4a8d31869597e0a72a47d12e0549a61e449a7e51ccb97b2da0b49a9511722a64d49d1361f4668bb0fe2ac618b316e4f8334a71361c43a86d0fa2544e87b1862ec4fa4612a5788d88f112544a091d0fa4b4408a117713e5b8bb16630c5786d12a1eca5))))))
(br 139
(k 1 0 0x0)
(br 98
(k 1 1 0xc3)
(br 147
(k 7 26 0x49a7a56427c6793926a19e27d5f09c87d26e474a087f0ba5bd5f30d1b11d2724d58f0b91862b2549452824d499aa62b23d84a827aa393e5889e9aa152618678c325a5f861a6a8a84e8791a6224a182849d33c33c9527290858a760950cf4cd3d32451c668ee09b99e59d1b204cb17a0b108d90a4b4488890e2274618b09aa2d49f0cb2645e8a529c9f8af91e14c27a658951322f4969a731e60c9994127e9c8a32861bc9d8b92cd2b)
(br 163
(k 8 42 0x46c8b14f1612ce4b4a88951462aaa18bd33c4858312d5ccb58a1aa62366989f0fe1a65f8af1265384f42dd230fe2bcbb89f2ba5449694e388968f613729e17cb5a361fca28c90a63e8a19232c2ab95b2964d40a69ab16229c468bb35a6e5212e629ea48a6b0224215e6aaf2121585951125dccb2d22864f52d2ae292949450fa2d4b68584a69575b432ca7a8657d151551555e496a3a12132d41029d8316a6585338664ca98770cb16c9ba3628653cca98b2825553509e94128c3191d0a355c9a857495454b9851a8a4b45e54d2fc2fcd333d2b2760534b68ab94d4549699e6599711b4d469a562dc32d1d2465ad330b911b2fd0b00d5704a69793165545fada1965dca0865a3a11c29a86678a715234d2b20c57ca88d32764d422d0b10656ca18632669c85f9661b642c990c393329a264c594115e22c4196716e8d9772964d49685fa7258cad9730fa48d3f)
(br 101
(k 8 25 0x29a5485f967145197484a08b6a5a4e4b90b922412e90aaa286284aa88955c455351924a423425a48c9c88f13a5c848cb92da908b10ea0fe508c922c4547d11555d371234f4cf0bb85dc6189f1dcab972152cd8b11372fc238a10ce50caf99e60ca9a3617e0de2644f943284468b127a2eca71590ba94d236548b12826788d0ee32491a3a0a927a55ccf14948cb387b2864744f9020a4a724b4a297b2da0f265d432ee55c55cb0891ab28a850d4f2aa23d351554a458491a7a2be09650d4f27a4d4a9a36678992542244e94125a53425a9197213725420d2122a4744f88b0a930c5a942172a184eaaa4f4274c91554d45f95e2429d8b3)
(br 81
(k 6 29 0x29e3342f216eaa8bca466789d1325345094526a0de619532962369c92b0bd28a2244895e2f654ca18fa16e3c8bb29c2f22b97256c5049a92d28a47467a1620c58cb30fe23c9d89f)
(br 149
(k 5 20 0x679a620c4994e1f4c3933132272b3818d5f4dc648c346c8a93516619c91897)
(br 141
(br 79
(k 5 24 0xb390a9f8ab2ae22c9689d2a668c3587d11a294668b90ee1cc918831262cc618af)
(br 65
(k 4 6 0x12a34c4dca90d329c3f87b)
(br 103
(k 7 27 0x11626ea082f477112284379532a22441ac4dc239391424285b10c5585315206e6996b13755434c8f08e9531ad570ce24ca71922bc50c7b1532541ccbf053a6e172478af1f450ca98af0fe21c50d1d3065cc6995129225430ea18bf2c24dca49513629e87b1594e44747d1215ac29e6991e1a6a086308b24d3f)
(k 8 32 0xc22cc2744f4b710b22cb193b0852a4a487f2a20c26989989d2f442c950b35940cc7b16154c2a68e89912a584a49371534849c98b25a538bf8b9859a6ec395150413d4fca0a66ab8bd9392c62a57913326e54454d392824b4b1a9e29a274ca9612d254d5f0b71332a4732fc5287d11a112194b097306658c4787312148ccd12611e16e5f85391a17e598532fe1522f8691266182644a86f0d6137264b31422a4bf0ea4745287d11a1ecbb82d2bc2163b81442de3b865234b72a62cc448d329c308731421a42984689d22c528951561f44982dcc30ee1ac1bcd31661f4338a70a61a43d89515624c8f14f2bc3f9720ee30c9f85c96628543))))
(k 7 31 0x6194126a5849c9671dc55c9f8b09430532ca2ca1394926a54417233448a9a2ec8d14319e4d490ab219ab0a6e5dc3d94e17a4c8299861325784cc9eae2af8678a74e426c594b79612ae4cd372ba0d65485393a1bc4c87b1862bc3d1432ac4f84b4b299e5444b54309a19e9e9492165dc3d89f1862649992153c3fa460c34dcb18851a64785cab617a59867890a6653cbf2dc4a93b)))))))))))))))
(br 133
(br 113
(br 91
(k 7 22 0x8a89f8979374e44e5131172726488b8bd4545349d314968a51222c24bc2b64c97a314a384527e4e4988592b428c19c89a7e5c4bf94b28a0bd1133153930e5e4a586291b17e5685a9321592b56513930c4e53528a93844c851864885152755c8a89ca5a48ca19554342148a93525e2f49f)
(br 97
(k 5 25 0x21a4e4bf28e1c44387910a8d95d2aa504a193712e4a4a592128a48cab8a525a2368b915)
(br 139
(k 6 27 0x8709d93125a0ee3a93e49c9092928c3793f29e2c4ac8a51120c92b4b09312b22d490a3e23c1065e92a2645081465e9672c64c44ec8324e868a9156264448a111a294d31393149b913086946a292f)
(k 8 38 0x2f40f25298f2d648cb296d12a524a99592965449093116a56886a722444189f27e1452f5471625787b10a4d42b48f1455342f4d316650c4b927095012ac88a32a62c5392925fd4711e1dc4b82645e9474e43196549cc385aaf2122264b99612c65dcaa89f14759c4b88b2f2a68a791b0ee61d4315621c49d132ba4c50d2824849494525e0f61465598a25e8a84c8c54dc10ea385a89947c3e88fad63145594125e4849b95a5f80ad314a886d13a47c9c97e53c9f91b22c479670c225cab9270fa2d44299225e1220a2a8e4597a4a4508ab2fc4bd151550bf2b47d0ad294479672ae14947cb69572b62344e89529a4f85f8a1aba868979a615511e4a4a191615a504af13624c3b95714a2925549f142434b38d346c23c6f12e49d2d))))
(br 134
(br 141
(br 95
(br 147
(k 7 26 0xc1ad6322ac8254992c433c810bd5f45ad1d18a4d45fcb49510ee554b994f26e57cb38b30bd214a383daa60f6298589321063785491e146678ad2d460c1bd912ac4dc4dcb329e54c3d9471725b8ac9ab34c33428e4fc8509f4d4268872f4ac8a488319c2fa41962204214530b513e8e85091d23c23d910b39064c85c96e23a2f4448a129a2c44c966054a6a4e8b316228c4082c97a2f61f8772721355644e51d2be28ccd4dc2449b98a618db)
(br 155
(k 8 27 0xbca8e554c32d64e424413aaa8b5474b696b28e1865e52d272544a4ae223a5ada705d57c5553304e96e16e4d499534564554af95913a0a32656d474b593933c51c5a86511e2a44d84f19e0fa488a3106408c50992542d4ad0ad132254db0db1390fd4f0db08e93a618b72a257cbc89529e1f4d31354545646788f25a19ea6875099254254910cf4d42da5a9354742dcb90d316e4cc4ccb92b4b10a30ae2441643e8ce26c408950c309b61cb5191264989510c5b469c8338a306ea78ba94f2624e48e91f12a644b385196a3b8db0b5132544a79431a65b8c091d1471f4ad0952ca6e45491d25a4e4989512d22e4679a31360665b89908e90a254db4ccbd)
(k 8 36 0x474554b09852d65b4a8a665a49c95902156530a2d4989512d29989923a68c3589b2aa534ac93559c5b5531a610e2e25e93547c276a396323a534519160b089a97ab386f23e5353f0f62c45a9632a628c968b210e23a0c55f4d098f3065acc595126226c5691d2f4a682ca6a9983f8fa1bca989f13529a5a8909392ea1bcb495916a5985593f16b2f4c989f16634d1f19c4d48fb4e11d51c9a9832921743793923e5c4b294d2c634cb585e946cb8b28a3afe28cb892d2c64ec5a4b52a64c42d4c8ab22aaa6b0e0bd2d4bc8ab1a61f8c38998b932654d6757c265730bd14d2aa998a350c172aa8474a4a66a193b2f65aca384b3361bca99392dc5c450d392fa12c378ac96e454999651672b21bc4096b2faa693153c4b4db0a1a9e5fc53d332de254af8bfa3a47cb189f08723a198a333c16947423ab6a6a10690841a6204e8beb38b327c2748f159242a38a38b752451c5a97228e9ca7e2ceaf85ba9e28cc3)))
(k 8 29 0x5645182ea3ea9e8f89916a2b245c2549a8a7a3e22447cc50c6604aa93f0f623c2f54d2b216a5c89b5d4bc9212bc2e56711f1172cccd0ad19a26cb596711e8e8568428fa1668f9550f62642cc6b0ad21c458a10ea166669350a61944d8b926e15e478b52c4335330b330c6d834c9a955266598518d69666445487f15e0d31d4b916b29e51c5493b56446a6e13e618b514226445c66866a6e5686689ca9e1fc57ae619a19a4289f0b22643a8a122a2345a8af15a588588ad1733148714f22e1669b89916a3148f3061722ccb98ad112194ce86936c9088b847a6e4fc4dc9928e315672dc18a30c6d8af0e62cca38a30fe5ba8607526e06f4dd3905b9232f4771122729a89f8fa47c4d4b50752662842386f1121f4468b561c36c9faae2aeb1847a4e11e4f8479861128b97219c5188123a264cf))
(br 91
(br 166
(br 95
(k 8 32 0x1756641d4bd1362c44e8514ad215370de266644a38a91422b4bb98b32a28c4fd792862c4b995955452d6702cb325a8cfa2a11d1694fd33132132509732ce5156d1452669d88e8a9a7e34cb596f0ce5642f97314659ca893933cb094909984c8be9fa4208b4fc2586f0d2244a38b553c2c41664dcad2644d8a31372f42f56d10a2da5a85a8b212217cb68991bc264264b30ec4cd490ad34d2706f00d25e9454fc4f9474849b979146459722da0b12d440a3a1fc288450ba594908690ea13b284d3122514c19151726188e88b186264a78b52920dd3104e89949c2753716a5d44595127e4e4b994326224ea3a6a08b2f4c5)
(k 8 27 0x1352e605685c8a64e9452c49c8692421548a9310ee26a408519271165ccbd2cc5a48d16a29e2f45d98a1724cc9c9360d349d67061a4e4c4b3a3a2665545d9473225a4439872964744da7e30e918af2860ee0bb0ad314999431dc2b5150998b552c9a86f1862994708f5cc22c9b2344fd4f0b917651845d4b28e5d4b89552d622aa78b52f4454991152c414c399552d650c4795d2662d458a3a0672745c8a3a6a14b214bd0bd5142b5151593144d9662a60ee2b5592ce1864cc5f0d64743f856962918a28c329e544db4dc11a2c4b9137274919610ce4545d91d22e2d4cf))
(br 156
(k 8 22 0x1b6939170514b945cb10b55f4349210bf1626685f9215d422e569312a21942e9661721b44f8772fa2d4678a12342c4810428753121944c94544c908699712429397a0b549d5505acad24e50c378912fa6142fcb9112204bc89f97a3a8a116630d2d0bf29e49cc5096b9a24e3d89915e2cca194b0b319a2c4c58591761d4468b545d350c28d32dea99b52866545fc4dcb30c32fd7511709b8ea5faba11a2de8b9ab51422d6d03f9454dc598c316a50c4f96d2e22e25fab22ea26e52cb5a7e5bc3b88f0de27c998999664d85a9452841fca295e2862d55105f33c2b49faae2a254d270ad0b52655b1174d51d)
(br 176
(k 5 17 0x9a97a59889a7e22ea78cf0ad5749194355c448629361bc2cca11162ba5f8c3)
(k 8 34 0x1312f44cc08f554a2a664c4ac82ba568b329656531312554a2a7e9b8af047a6e2964fda715e5a85fcaaa66a885e8852ad1d1335249d8989370bd5c52d15148c2d49689185da3a4c94913f2f5570de09da3a5988e88516a5649998311d5c4bf2922ecb492330c2865e8af45430d2106f13e938266a18db24256915112574ac86f11d23c5a8851a627c588c32342aa4c53715648cb793b28a55c9091524e2345789f2b21bcb905fad617e8e86f2a24c49192715e654998bb0c316b2fcca95113e48c99a7e9a8b993523a194898599121a6508bb0bb2bcb388991e8b825a9ba6a2b44d4bb17f4fc9092731424e4542449b8b513e555350bb24e8b93b286ab899a7e4c45f8dca42a785c5332d25bc518c316a4d43f88d1330bf4d58715e5e4ca95d2fa56450d1d22e1bc2de8b93e2b69f94f51c2ba514509312d25249a8732a29b89b2d60ea96957242266a791524e162379170ce2eccf))))
(br 86
(br 109
(k 3 5 0x2f44dcbf23a59421d4d)
(br 145
(k 1 1 0x8b)
(br 156
(k 8 30 0xc18598b912d2ecbea2e5545a93729a0ee2c42449f94d35e4754709949c9993716a5f8c50684955144894d0ea214aa83aa3a1f4d309f24c5788b84a83ba9e28e3e91709525cab9851610b95d48547c45d3116b4dc3289911f514bc89b85d5342fd3304aae253442a4e1220ba2443931425c5792628a2bca195b1564fc9989893e2fd1d2aa5e85d8bd23a56cbc95d1364fc938b526650ca6937146314b58930c5126698a395e4682e49528a214aa8cd0d3045a8e484a995127663c2457d0a31f4329450954fcaa9272fc49d4d2621168e88985312a8b97a23e1d48eaba12d32a5f92708a1163a94f172214ab8a35642cc4393723c45c8d05892a554478c52ae5d8b88a3976578932662d44b)
(k 8 29 0x23ab59a1165624968474a397a45493ae2545370f61155fc9f03e94749d4f16a45c146a68d3584358a194f1dc17614f51d275349682fd2726e28e49c9713344ca792125a5e8a585c5372661743f95d16a27cbf474b31360912fc5e94f2ac2542591e23a4c422a59a4e2d45c8c513650c9092d56423a1dc8995d13e26e5893b24e5e42d659a8e28e9992d2fc5aa7e0c62ca5c4bd1461ec3b93122a4845a8ab63c17a96931075484a792712e3144f8850938c5534ae94f51c8b8b55f42c24fd472bc2424fcbf0ee314a28ab28e17296825a5897d3022648b23a5649d94f18a5143b89d956b88b547c5d4ac97f2b64844789b2ce2ac9f92624e53c5a91322a4b49993755c47c8d))))
(br 88
(k 7 34 0x10e0961ac2f84d1061f4598850ea1949a83919c4f850a3a5344883f8392aa2bc4389129a2d49a94f2f4bf1264c828e18ca18b31061f49985d0de4d4bf29a2448e8bd264bb05a97e618470b51662842092d0b21d44d89513e4b826a58c4592a27c488972fc8f2ae26a8b8d31173342bcb94e44e88d)
(br 89
(k 8 29 0x26a17e474ab8890fe5842e82ba9e17a3ba3e23e9385fa9a0a68b84d44a9a60fa5f92d29a3143c92e11d194a194d24e454628791422a44489b21cb29592ba1bc13523e9c94d1262548996a2ecab9170fa30e5ac36c2d430d472425549f82eb2e5f85fa6a4cc9894d05526a8b82fcb52aa55c899210be1cd270bf27c15457a9e1024d4358770552444b8bb1b624c5308b1b61b6579369c82bc20d1726a9c8330a61e4712f426e45c939af4e4ca82d29a26c4885d2c247cabab21863689d2ca45499013227e4a8392fc4b87f26649c27d171261c4bd1b62e4668c54e43c89d21410636d3922e47c8f08b12e45cab)
(br 139
(k 5 14 0xc51371ac4188711262cbf85ca260ea4f9611425cc8e8cf)
(k 8 34 0x2860bd2463345d96b51d4f30a14cb98891365643388f10e474b083198a5744b88547c5ac6794b22a5349896734623a0ba61857cbd2929695126217aa691322a9b89a96753c4fc4fc18c9f86f29634c488bb2d6225371361324f84d47434d4f1454c42d4a11274cc4fc5cd2733c53d4906f2e447451a2617a4dc3da5a12728d2104c96b10a10228cb52aa09a9a85a8af1222c89b92726cbd1122ec20c5a89927c4d4b91425751f01465151f51c428872fa34ca88cf2622a29392d09b94f2c25f44392119eb8979262ba8b58b52264849892d25caa82ca6a5e93327e0af2f57711f1bcae92a0b52845dc4b875106104146b6877134bf93723a678af1275342649f06351c48913172ac847cbd3141b41c82694912a6785d0d22445c8c510a27c8f4e40a397925424ea78c3226cd9331354741c89129a4c8874e4ab0bd36cbf033caf25a594408a129a4744c94636d57)))))))
(br 137
(br 95
(br 109
(k 4 13 0x2652f12f47cb088f192564a09450de53ca3885)
(br 151
(k 6 18 0x14916b2ba49c42896a824542142e85153f292568b296b2e4244458a35ec22d391314a4b7096a926485ca9e0772b4519272524c80e451a5a4547d16a2aa574cd14920450c629632ca4c4bc8c91725449c94951cbd)
(k 8 35 0x2ee4755d2824c4314314c90b72b4668555392e2214bc96f2961324a8c51311f42dd8713947c2e9491394a4af8b2ac2116a889689910a1dcb794b19a61ca89313242dd330b2aba8a864a8216e5a8629025e89995d37269c949692d6564508c512a224b889d166544a59529b8ae89895f16a564a089919a4753734e61d450c905baca69c3e9512ee2ba9c88129257cbd23e2a417a2b4b70b75545097d1021bc3e8ba9928e8475312d42dd414fc2869f9332be5ac4e49722a9085682f462aba25a9982844482f5432b4b71028e86f2829f8a925228c8a95f2ac4e49fa9e0b34844e49f84c53928a4ccae95a8e88112a2a4b8898a2a2a6b08afa92a38ae84dd492a6b59152822e49491d2425e42f48a94123e4a4908950bd4e55510a17d2b4ac95f22a214a3ac226e4e94f1522d4b10ada5a2a25549093f54d27)))
(br 138
(k 6 26 0x3540ad2dca098a1f42cd5712f21c22d5f12f51cc29730ee5843faba2d4bd1722242e4309335244c88f1532ae938a494226690895)
(br 75
(k 8 31 0x62866a9e5b87d0ee2544b45989314a1f4a32e60b328a6495a252508b109c94a224a78af2f2274a38911062cc428b518a5ca2e55417225e52a925b4bc95d2be1f498825eae95a16e0c1a92194b295a97a5a22e93897ade22eaf88f8ba62817d2ca5145895f2b4ad9792622dd174b4a99551365bca30cba5e9985b99a15e2552913916ea78b509489496e6290a5e842858a3e514aaa3a08f85652f30a2ccb89728b93313a2846682bc52a2e5ba5a272a9896aba21457555192b085d5312a4062ada284ae9472d65648e953514bc931292584b297d2e68b93348411a524af16159ca78b512a214518cd25214a9095350c1363352f36c50c45d1d19a2c4428a524e2dc99)
(br 91
(br 142
(k 6 19 0x668bd0de554b582f48b9394c4b2945296294ab9411321452f48b9512422fe56d391392ac6488ba625686a8de0d54fcaa9432842942968b9aa514a1955132449662bcb98b5)
(k 8 32 0x3f95a056ae2459590c789694b4fcad0e217c428bd13a28d17354028a5a9b9aa648448de11726e5cc44a8a52cac86f0d52cc5dc13a448a515a28c4bc8b2628b8919360bd5c5331170de2944fcc91465988bab29698a26626227e6a9730da2051717a66827e968bb45ca192f2841164e414a23c4495a2351713a33459a5a2444289baea1bc25e5e98a25e23cac95716217a9faaa5c89f92f51c5fccd8b117f5c491937131324c39792d61aa48897a7e1924086aa8e136378968b31a64fd390d554caaa4e08b88b97a324a98cd5843a9752f227e6286f15e2ae49c8113f22c58d491365ac292b09790de57440866936979314b4a39372865554104b51717a55c2998a5cc97a520812baa292f2923344894353c093823c50a2e2ba37a9e22e5e9232e69c98a59c4d8772c21fc4e4cd1174fc96a8a0de2f555286908ab9322525a82382f4ad4dc4b4b30de284ac95d36c324a9))
(k 8 27 0xd50b8a7223caa88b2b22ec6495a969471292d44d94f2820292969aa4c4ad0ca8b850a9e1174b53728225a9fa8a272514508bb2aa23c6a94f16a4a54311224c6d96614912d3543551f152569412461aa948968ad0ce4fd4316a1531574a43794127e11c9198726ea2a9e23ea386a9394c43545193608f95a8b91212945c9f92d1365598a13919254c408bd2425956d0509971222746d8932ccb2a6255436c9b2821b6a19730db2251d0354bb03c8651222e9432825942b4a52f445d472cc36d550de1ec4988d05995a648ab29e2c56109c91d0ad0f24b4aa93f2a653c459aa27422e9c8d52f445ca30db1aa4a8254d5116379661aa508b108f95a5a9320bd51445cbfa5a5449f8574ad55c508558d523c9486aa9e1aa548a78ce21ca38992c21dd2f0db14623c4a81468b89b2f49318a484a394f2aa1bcac8ab1622d4b9)))))
(br 138
(k 1 0 0x0)
(br 143
(br 103
(k 6 25 0x53c50c4d4bd0955c48d8712524c8a913a2243789496aaa8ae8fa129334a1282022ccd0de1f4548d326e4b4a30a346cbf16b4a4a0a6214128c5aa9216a5c89fa3a55c16a4e91e45c6a8a5)
(br 142
(k 5 15 0x2da5544f9272b45a8971390ad5b44d92712e514aa97a55c5297b26a59c8b8d5)
(br 79
(k 7 24 0x334564264458b919a5844bd551021165888f28a1168da5a14526296a8215a4e8554cd4a46d97e282428a094a0bd28c3992327e2cd4f16a2ba2f404aabab38cd2e62e44197e584325271669888d9122763d85fb2e17e4c5470aa99a9c82644497e9689714a23d350cd28aab917)
(br 102
(k 7 31 0x1312f44892d27250cac9410ae49c4b9290bd1dc62829845a9e2249c8611764a8ae8fa5183496a1069f8a112115d4c49396727e12a8d84d1221f44d4a189713a1f494a5a284a0932131192518ab2cc324598952b41323142c8bb1062253528a2b4872fc4088d14a2c46d8d5)
(br 95
(k 8 31 0x4c44c4b3851a5e458a92522624bca19320670ee25c408c62649488528250c43979514bd15d23c3682f5472b261cb392710e1749f92f26e5689099512252425c7b1430654e41f43a9552921c41d43157d0e4614aa8d21ec1a4489924c55d17226c4c49ca822ba58d6728a0954e4c893209517250464a72314aaa7e1272c6a4a365e84e44b27e17443899236948978b35640ee264938b90b9504a297a2ec5983a91221c47a6a18a40a5a11b08e4bca08c529e5e88710a2b49d0bd05ca8e59c18cb38b327e23ca0a5a20460d3122c8d8478b4a864383257726a46d2914549c2cc992ac282274a31bc1320a19164a97a1f4ad0ea284329450ad4842f5c117215aa0897941274938484ad46c46d351524a4a79622364d4a28c925e6d828c2ceaa9471468d9452ba50c478bb2723145ca6a36cb5)
(br 63
(k 1 1 0x14f)
(br 90
(k 4 14 0x4d4568811662843e88d1722944c8b117a354af)
(br 92
(k 5 16 0x1d44d420c4e5170c646c4d8989215045155528cbd13a5645686f14a2c43148f)
(br 170
(k 6 22 0x8b0a30a328e21c8b1aa5e89093623c192ae947149354909572cc2f4a915d4fc5c5590bd2ac5c443a6a0d51f46f3142ee458ab28e6544e8d32e255c378d527e8d97909c98aa08629422c44e499)
(br 77
(k 5 16 0x5e8ad11e2344b91b1aa1462b49085196625c8d87113a354c90d51bc558b106f2ec50899)
(br 80
(k 5 22 0x29428c5f5832b229422e9c9565fcb586aaae2a422d2f0d65cc9182726aa5a6989d2bca191b0fa264598b1)
(br 98
(br 141
(k 3 6 0x4dc2f54129e4c49f8d5)
(br 87
(k 8 22 0x30e11728cb689cac64fcc38c2831a924fc4bc5f68c1d97303b916a18978fa0bd28ca1ad626a9184a939156418518a510e1f4c88792422042b57b2cc1dc6f4b42f54f18702e8a3324aca724b44097d2465042f5470de2429a856a5e4fc9b8325212864d5492aea281164dc20d174e4a492f28cb9a522fa0a79469c94128e4d4b09215149f9294c40752ba275216149b8614bd29252c5493514557458d3f15f48531097aba484c497118426a4dcbb95f5d4a397d11e4ec56ada2c62b4ad92f4b4bf853cb6a52ab9432d614625a9094b15a3282287d5cc2a55904b4295395f490859a8a8b87d30e1664b4a19232be4ec5b49517c4859512113f4d4969232f44d49693b2f6c9898ad628a54959584d5)
(k 7 21 0x5e8ad0c60954b4649210c928e4e5450bd34cd50ee22c3d85e95229e4e4752b223c978599020ee4689d0ba8672ae53cd18be1ec4785149d992979731572cc948478a305a34d392ac55c6983b8a928ca517512125a28a1bcb313b294949aa2c6ac92f1632acbb)))
(k 3 5 0x254528650b328aa0935)))))))))))))
(k 8 38 0x17e09989b1221ccb71262cca585f8892e6324499472ca8d8bb28a1bd3705ba669895b0bd50c3fa3a5844cd212be23aab8a31372869789794a11d4dc3795e1f42f4a692f30c17e2f42fc568a32751d5044bc95056a6e91897a7253c26697826d2f1a662cb996711a50c9b83ba46264378c32dcab843a722244188f12a9a823c5f94526a2543e9610de57c4c93925e9b94f14f4849712f1314749f0919792b6214aa81a65fa6a908972ce5748e97a50c378891062844a94514623ccf0534aa94526c5996e23a5683b90e1fc378c30fa2545089713e20ccd))))))
(br 134
(br 112
(br 139
(k 7 20 0x4c42548d892a5657c719465acbf947176214166518c31a62ec548b929c5254f0af0a321c8d8632263345e95f2d22c4ac95729e5685385395a9f85c8c315e2744088d1624789aae218625c669322ea24a5689d14760c254e311a514524850b959c4d54b14e2046188f1322ec9f07709292a95897106224538c317624a2049a88b0ea2744a87b334cf)
(k 8 40 0x4a89f18a03394226cb2827d47132544950ea5f833aea1c419a938771ec4b8bb0a131449c4f963176a5893a4228e314cb09911e2ac872a692855a9a2f44e88d1264dc2c2588a285554719a4c5331364dc254832c221d2529a4845d92b2be679131471270bf2da534b393d17a5a42fd611c649c629491661c5474d44f53715e20d1b04fa4e24ea6893abe554b197f2b65bc3f88f2b225c314cb28655c89849c6f2c657ca388b16627ca68939969d88317621c499460668792662a45888712a19627d470f660cab8489464ac5ca4e24e558bd4d44955312b33c418bb15e4848994e236a780cea396712e1c4418c519a1ec5c9711464f4a887525a32c51c9393224a98855aae17e2b93309f4ac908bd0ba2ae58895a8653d3b0ee1565391b2a62344393712656815732d4724a054c9521458a8e5c89b19a1325d99e286af8bd14724413c3f95a27e3d86594653c2ecaf0994ad23))
(br 109
(br 86
(k 6 25 0x2665b95f13213317a8e9152d63351f2761ecb088ea4a11a9c82fd1d2c25dc5787d1321ed1b0234d32be5444d8a331255d371765acad8952c22ac9c9430f65144792553c2dd5312325c4749f)
(k 8 44 0x11430a0dcb922a5b87132a4c54d0ca2244a91a29e9a84694621c2645b95e132348910fa204214046b025387d25a5444aa9e264cf0c65e87f0b726a26cab0772ec18c5e93a14f13a5b93333429cc312e05c93d25a574ca91a2dc5d8cd33ca110627d2305589f2fd3b0f623c09993a51cb197e30cb28af0fa3351b12615e4689717628ca194b02f4a194e9b99e0bf46cbd9630fe574b68a3296545671365149a95b4742ec4dd1b4ac23a14e51c852fe57c6987d2a22bd1b12a5985e93529a104b68c099a5e44494511e5ac9d95d58417e2e4a79652dc9a89519e9289aa7217e17628c5985715e514c39334d44787d0694943a85e972204508205254742f44099a13913a9a8b927c1562f5392342f57111d24a91834a368f855418f46c66a3a5b91528a234a89652ba51ca995f4dc4a8b915e53d13))
(br 139
(br 141
(br 103
(k 7 24 0x4ac5885892a2bc548ab0590d329e3394e11e4f89c85182488d08d18cbb8752d44e9810b52ac28ca719a9a95329a11a3e851a3a0e29986697211e29c58d2b30e0a928d7309506f23d6115e0c63d8469721023683f93e11a0f6208a72acb104a91a2e45d485306474a48cd1e40f23b85389948c998631722664796e6b8cf8af03d94627c3b899186474aba6a2a69584c91e1e4a7912165564a1)
(br 74
(k 7 34 0x6fc0d2ac96616c5658b07f6945652307114c644538aa27ec19370ca1664184f07f2bc565350af21c154770a759c4681dcaf31429cab05449f0872cc0b4af132ac9970af5ec2c8912b4bd1420ca38ccd15213e4d43288925622c418870ee4dc538ab0be2843d863152234568c52d4214b109f2e4051a727193332e11c328530d627e3b9151262b49596710e5e9371424949a8b918a29c559a65c4478d7)
(br 87
(k 7 30 0xf235c538a91422d459ab24740793142c93910226a4f87d0f65444acd316e2342346514718ab281e4b913a2043e8ea5e97112335c2f51d13525629c5c91d13e5a85c8c6284a3051856ca71666cc3a951256ac97a5c43195a07b10e4dcbd0d62cc4485f0c6498518269352f43e8891424c88f05192b11e204c516e56c2785d1425c48e89930c35ca395617217a8a85eae620420c7508223c3e8a92ea264b08651422d4b1)
(br 98
(k 6 19 0x409592a62849c96117a59c2f4a309b96ea788f13530c4fce30cd08f21c5992508d4dc3a8ab2ee34c5195a20cbf9632560592f4569331a65fc419631ae4ac2b85f4b389a618930b710e35c619352ac56d3f19a23ca7)
(br 113
(k 6 21 0xaf83490a09f1e43289315a2dc1f46f1420ca4c86986e10a2f9460f24685b8aa1a62dc17a4f90a65c3184d10617c870bd2c43a85196a16a1123f98613a47925)
(br 97
(k 5 16 0x26e2c4b317a21c958530cd16e2244c8a11022a4b384f11e2445189d29c4188d)
(br 80
(k 2 2 0x568b9)
(br 149
(k 4 13 0x1a6c98b532e134518c0aa21d4c196719a1a65c87b)
(br 83
(k 7 27 0x2be4d4a68a92cc33413c4983c93e3b8650b328c2981e90e1ec5497a60c214b111d29e23cd704f8870fa2c4b35845644984e9ae2c45487f2642cc890d70fe4742f49f10e20cbf95f59c1dc518872344fca795f31a5c44f88123a26e599a60530be2444e8a90ca114a88572ca4dc4789f2c647449873106ac8d306ba2a1942f95123a15c3e8ab165334b113216e4392516a28cad)
(k 8 31 0x4fcd732e57ca78992c22a4438b12725b80fe4744dc995643d9330e22e4438bd2dc8a95f24a568930d317a14cbb899051cbd564194990a61dc851166442b93913721c0fca79222a4418ad03b9371462f42b8810bd21c2b54919441aca17a35d1512617a5c80711e41c47310eac8518d2122358438ad20cbd1ae0d65888a9722049f24a598a694f1f453c27cbd09e21cbf85910614c519561a64486b85c96247829e57ca38bd2465b9770b91bcb19530c215a4c8430b734c498ab0c62c5590fa14c4188923427e2c4d71591724f96a0928ad0ad594245350ea8e856d1d0ea4dc519ae0ad194479622ea2154f0a329e54cb50ab0731bcb28b12462b41dd372644d44493930a4945994f2e413e378652f4b73341351321941947f15919a1625c8b524a568b991e6b88923a0b923d3717a5b822cd721c23c6bab65fc27d5f15620d67))))))))))
(br 103
(k 7 24 0x58a7202aa729a8450da4543e87510a0a64e91d0ee6b84d4cd4945649cac20d72c52b0cd1942e48905192b09b946449ae29c20cb112b56415b2643a9ae3b8534a32a432892ac21624696a07126e9c8af2c628c9189308e18c20c15c9924611c49463204a98b0aca1d4348224958af0de5e49926e1c48d0b149c264a917202f4ac3bab24a858aae19a5e8a1)
(br 146
(br 92
(k 3 7 0x274698c310647c958b5)
(br 102
(k 7 29 0xab04896e598498b335c4f91f0498568ada9651cbc85b26e4ec9d0ab1b42cc911311e427589069214518269321325a8598de16a2cc812dc1e4891511324b8598914d415a5993e11e9591f4741351322d46196e2b51d29c4a8a1)
(br 97
(k 5 13 0x52caf06928d3512e29cc515227c8e89914213221cb3)
(k 8 34 0x478890fe2644885d13a49c408932de34ca799f28e60c4fc2757f27251ca78d310e5bc59c62a6a0a898ab2a9609d11e6b8870f25cc5d88910a4dc9c8ea5b87d05d48f29e49c4c96925a51c3f98313a29c6992310a2b4d72541ec6296326e4ac8f9910ae54c5696712a44cb509c96e2d4ad91f0c52ec9b88325618a568a70d24b8274d71a62ec9c8b52bc5085b9132965981ad3511e2ec5587d1422549f054d6d26253c7192308f1c65d8ab264408a10fa2146286ba6a34cb192b534044c69b2e5fc7714262cb9866d132b4b5a7e2a2a28b4a6a2d2939572760a635d370d729c44d470a73025bc3989f16668c63d3156c4fce31125b852cd312225c4fa7247c2acabaf22964782963b8e3132296568ab26a20c599ae49c9d9372ae23cb18892e647c4b8af13e439830ad11e2bc9bace05bb0a4acd715a5182dd130f25bc958972ce2bc8f89f1664d4519761f51d))))
(br 156
(br 91
(br 113
(k 4 7 0xbb16a18a89aa24fc6992d)
(br 107
(k 7 22 0x5d45bc4295f13e19a3184c92619a51a3a23c21428c8d5e42d5350992442d45796213f2c4b31721161ec9f98d2f22c4338af15960c4895a1325b4488851722c4a78b35342444f88b22628c439a64b44d444c5795314624c69a3a52434ca71356149b8c195a16aa684c9622e45996154434c2ecb11722da668912de10e4286691644d3315322652cc5)
(k 8 34 0xa32b25c58508d5343342ec2a6ba94b07721cbd96b2fa5e92725a57c9f97129aa386b0935bc44cd31132c444d8311318c2f453c775444fc6d26611a4f81651d2c22c42bcb923c2c447545654ad047a9e9a8335752241fc57ca78690c623ca591311217a2b44592254d7508b2c45cca695929e2245691313e2c53f09f97a5c85898616227c4389a946224d31ab4cc969512cc2262ecd196129253cad09910ea68c3162204538a30da2cca1087173037aa65145e58944cb797a26eb88632660d2244b308723c0d6539334d411a245590ee4d4508891865c4a68b30c65185999a6284f93f11d44c27d4f17a2c4b5)))
(br 70
(k 7 25 0x53a262ec6286902598a5792b16a5e8b90da27c3584c92a11d28a25c314610d6254958692f45c94d112c48194691bc2e88108f8489762bc1cc28abb88525a62844c7134c34c511674c434cb924e56862aa228a4c8b52f5592e205e94e2bca310e2ac8f89f4d40930a65444195634c3a8b51762043793515e5e962284478d7)
(br 87
(k 7 26 0xa998a15a488568fe27e6997a17a348890ad2543d89914218a5c8698c527e2ec3a8de5c41892ee5689712a5b4a89311772646191d0c51a4bd0ad2e4146628d3176a288e8bb27e4f8a15640870fa2243d88314229c8987518a2e55123a3896a1464088995604d23a30c4897a5dca48b912e20cb38751a61ec628ab35a9a88996218c6b88f)
(k 8 32 0x1845698a47c4b4912ea1f438c4cabe5e85eaa20a88c52cc1c8ab2f46906f1563a8a98992045086296a2a2314a59721320bd1fcad17249822c7f4741fc71a7e18a2e4598aa18c31449844c5198a0ab2d65e9310fa534c2aa257c5ad1d1260e32b42886910224459a7e2a25a86b09a05684529a614418395443e97a2d48e86f2eca70c52e471058d7734a5e444d6b23a23e5994d10e4ccb397a08447c4d0a363c1c871926204cb86314252c9f9a60d3266629ae0992f4428552e218c6285592e6682b2698210fa14434d970ad2acb38692da1d45384988338c38d511222640dd272565e86b0bd2ec254630bd2d41fccd1422e46b93e12709595a44cd31022b23a8e32f45d4cd2da544508514caab216420801122694b892a264318b517635cb10b330c14e122474a312a25cb32ce1ec3a85e98a4fc22c4a90a1462e4b10bd34c12a598b110a4fccd15635d350c50c530c8f))))
(br 74
(k 1 0 0x0)
(br 88
(k 8 33 0x598ab2c61a6999710d34742ceaf9232965c4c8a4e1d4318bb1ae23c14d4cc918910da1663344886d27e9395114544ca492d32a0851ae4f88f0ca2fe598ada26525650355d422653aa610a9b8a2916568a30b224e26842942085534969720b35342ccb92ea6548989123a164ae95115b4b49d0b312702f55d4f2c229c8e8654d4274e30a71a62bc4784597255c1649125a29a8e86bac21948d0652ec1464cc4894909f34c35c56a6ea691308f5d4268899422ec668651d408f09f266539755349b8870d72cc968bb2b5152dc2ccc31271ae5a84f8d714e23d2b)
(br 97
(k 4 7 0x16a10e244518b30ce628b9)
(br 91
(br 113
(k 5 15 0xa3862a262be31a5d86729e9885e9222b29687f13127c3784f946176b884f9a62ce6b91d)
(br 166
(k 8 25 0xad8b949c988c51764d46b8752e20c51dc564b314e5186b90e4dc0b92f4a31224fc9393b2e227c6baca09893eac95a17a17a51aa618a0be5689302b58b1462445d8535646b96112759c28d4f0ce90a5c83ba6a10e13e5c4ad68d230ad1469d81dc53c6b961262ac9512ca9199b1ac28d5b0a326ea991a15a1ae438a34742cc8f1512da5c4ad89f17a2844d4b312247459cad2ba26aab88529eb993312708d28a28a4cc790f627caf92713356cad06b5b40f234c578ee2f49f9b732e5c899a8e24e4fc6990e26e9d856a4619b6149999326e9a828e9b9ae4fc4f95b2da2665a8bd26ab98474ac95b35c410b88bb122454cd8b528e21d372841325681fd3711d56cbd26a598a28b311e5cc1c42645793f0f654c489952b4234530d2104d75845844d44787b24e2bc918ee1045686313f2f41dd59166628b085991d1dc9395f28d4b)
(k 8 24 0x176096a7e6351319a52c3159b14f1bc244b311354c3497a2d25b4aca3a23a2a65842c22f9492964b49998331a54cb995a8982ca569612926349697a334408910d227abe132b88a78a796621ca49734d42f49a846ab6b782b58d0d25c56702e64d5591e4668569321a4518812cc335671764f8634ad3121a44088d2e24fc4c9472bc2b46295f2fe5246996729e13a4f912262264a103bab65cc4b8a30a652c2b56712208544c37ab213e44d4f11214eb89722a22b6599352da4ec989492c253c3d8a118a2e48f)))
(k 7 23 0x22aa59612bc558010b224c3a88512e0f21b8e32f4a78578ab1a62cc5c8564af52c29d2316b24ca30af4fc31818a1ecaf12e2ac1e54f2662b29f8752f44997635c47854434d154aca493324e4c452cb90c64fc3a85990e0b42c8565272464ac458452ce2a43a88d21453854452d2727e5e85d0c6234b893315b474698990ea5588f1ae4f8b5)))))))))
(br 142
(br 103
(br 107
(k 8 29 0x1965491b4ccb88710f211b2fc9586711e20c9088d31e1ec4995d2461e455c458771252a65d51b0f2574b70852c4574890b71c42c47d08b28c8f8ae95e4e95904cc8f1944d87729a5149a8751211624283b97e2ce928930e220c5182fd37256494af91611a8f8548a31f42345895926a48c3893e4c8548429352c42649d11247c958559161f45792529c21c58a7227a11a2e626e9e8992a4ac8518e28d851ada14612328d514aca289ea3e5745653913d4cc9284c8a917932e59cc888306a5f420a4a5f8164a910a10a329390da2fc4c9620ca4ac4788917eaf8a99330c486b1dc5589e94e9186313d22c54cbf11b28cb709e9962dc4793310626492819408952518318ce152264890a91c41ec9d0c29396a11e4ac518832be2728f85597e26c2ad270ba29c498bb95f0ea4ec2987b10a14e2197f2ea4e45cc7312554c4dca30c65b89288948c2d49f1250ea1e4bb0b72c4cd)
(br 101
(br 90
(k 8 19 0x5cc4954508f9525f84ad4714325646cbf54418d3903a95299824c7513c4dc8f8bf0d613c2a8b712eab8348509529f8348a1834a3654b2e1161a4958da17e23c499911061c43083a8f69383e89aa563b8478a923e4ac1a83d8aa4d4458931064c43892311a4c83289926a14e46c7124e1043191f14228c8703b8e214d48cac92725647c4984ba664c46907110ed886546b1b41a431a7224e4ad7902891a274452e22853d01a8c88b2a688711e2a22497d10a4e45083189627293831ab20929a89906d07323c438630b2328a889906d194999392dcb1)
(k 8 21 0x4ac8d8bb0aa0fa2a4508b98d61c4750a91642a42c8ba266264514a9484484b9aca139214908da13214c8713f27c27c22cb126c2a4594389390fa5d48f9425144589f4f42a4358871dc1862c44387f146508352721f426871139164ca86349c1949993d17632a58a6a13217e5484c90a26c2fc4110e1860ca4c96216e2286305493d10ea38fa1861324dc3aa56458aa858aea8f82fd2712656448cb127c136ab8712ea565350a392b2a45b95b1264c491a4a05321c6187123e4ac9a89f132538ab88b26a0d29293714e5185493d2bc4aca1895aae5744cc9195217e928ee18628c5f8a911e1524c9770ee55c174711360ce498264ac87f08a5d4650e226c9e890ada5b8b885b947555950c32bc61c999372e29a830d3f2c656c499232ee2bcb485fa6e928618a924a93827cbf0d217e5b8af2b61c4a746c9d))
(br 141
(k 7 21 0x50c132149896519a30e348750c896e61cb497d4943e8b10a913b2649c85d32a4cc3a92531e28c28c7f2be5f57f0a70d228c56451d251462dca911e5c4495272d429c29cac853a8e1d43ea861049886f07665429d2b0fe5e861d3124e68d350c794d2dcab97d0be2665a97909a1f45e9592be5fd730a3952554ab9732c623c3f830d33096af86b14649c2dcd31361a62d49ea560b510da314707f63c5d26a28e92822d714ed37)
(k 8 28 0x92aa25c4909912f24f49f955316514af8a71392a21ecc88bbaaa0de53979366684ae93d28a1631a628ca2a4a59d8f2e257c2753b47c27236979316a9855d255d44d54309ca6a5e83c8a9a864cc9d95f2722722c8af8be0694945e85f18cb70b728630cae9631165d43b9254dc27aa189ca3eac80c6a19272f24c52517a17c47ca726e1fc5b8c392154c99a8e037aa22a29aa4a484575591624c4b88bd4ac6b447afe27e05aa7e4f49d8991a62be9996e27c9587d49c4ad472724c54d))))
(br 97
(br 87
(k 5 19 0x13726a32a1371fcb893a20c3b8b533a2acad87107723c51cb31428d83f9c64e446923)
(br 145
(k 6 30 0x2969395f13508708b274388412761d4288fe0ca5882899a0bd3f13f13c1dd471272842c4509212363789396a2be4b9962fe5185f0cd4942749f1511f4448bd2de20c5d92b)
(br 75
(k 6 20 0x3883389d26a5f88309929c2fd250cb97e479390b72345e8b112511e32c4893917a2c419ca72cc37a4e24a719752c622c494d3)
(br 113
(k 6 23 0x1274943a87d2aa5143d8b515f2b25549d94728a9a8a11162acbf0e224ea5893a8616e5885890a24e9c93327a2366589f)
(br 71
(k 8 25 0x65c1fc18d6f1026fcb197e1732742dd372ccad84dd3f29634c449262de958bb15628c234a708d97e458af84197e4f86ccbf49450c2765accb49c9c92508116e9b859ab624e4694515629c95a6615f5bc5993314659c49d3769c16a236508b129658cbf126514518ab17656c4593325629c59b3627e224b79432e259c958bf8d330e16a93a6e28c2cca7081514ad89f63c162328591122443d84713213916b495271972dc3a98f2be24e9b92b0fe24ed89632fc2dca73343b819a4c89114628442855aca135296244bc8852625a45597e174cc88b4cc9d96f2b6928d330e32c34c9387f2b68d96312623583)
(br 94
(k 6 25 0xa326e4fc06694e5c4488b10b12cc558811a62d5972144588313e122229b1098b0e554419912644fc4c8a908a1d44d04528d1b0549314dd630be5f871)
(br 147
(br 55
(k 6 22 0x9d09d0754dc6990a10a9e9551255b4419b127213a4897d0fa1ec0764089d2d45184ea562c4bf0b756c4988d)
(br 81
(k 6 17 0x18c8d85bb025544dcb527227cbf0cb5f419c3f8570fa63c4f8715ac204d30a28a72fc5a8632aa1c4ad85fa6eaf8b115223443893)
(k 8 36 0x1125b84284386b2b25943988513e4c98929c3d84c9560538672dc228530a71ac2e8410b24eca289d1565f8ad93e11c3193d1434ac2899a13a32c83052c929511125f93227c208591dc1326589d1d44984e8bf19414e668e209f16409a5f94e0ba9e8ab126a682e8651121122644887713e5f8a710e598132929212e211c9e89129a19a6587b085554a297d0ea34c21cb714e5f94213a5343a9b125629c598328fe5884f8134850ea3f87107e20c4495b0f61425b8ab0225484f83a87f0ee20c3889f4fcb992b234334558830fe04197e6693e2cc4d49288d29c699454e424a538452e22243887b10a4849e8a10ee2a4598b10811d41fd45362174be8932723e8073204870ce12c0b82d26a1644486d152067194449322cc46c850bea7e0ac228b12362749b96e0fa2dc9f2fcad8ab126234b5)))
(k 8 29 0x4fcaf8772cc28629d3f1a628e685252e24d410e264a916627c5887529a1dc508b68fa54c2ca61d3f28ea181e89b8fe54d5f16f14e2443b83fa8e518d1aa21ec13a68c598771429f94327626a3345d13b194a989b87f51c194b114d1d4b71312fe92854c538912749a9711434ec21ca11461ec3b8a60af9522dca3b0e494e484fb665442dc372d4187204298512c62c4b52a65c4488a314e1fc5355f6742a43f95611c4fc4fc872e22dcd346c4d49ba725f88d))))))))
(br 101
(k 4 8 0x47c4d943246568a712624a46cb7)
(br 102
(k 7 32 0x3396e1bc4cd570c26c4ca9872f223e204bc8754e49192b106124bd08d8b70e2174b3322104c3a4e1665a8590f60938b227423618c5911b28c4dd131021d44193b0a61043788b2144897a16e124ab93b13449c9f13f13946c9d9b14cc1392dc8d87f13a29cbd0d2c4893a5647c2e97e32238c898bb23e4ac4d8932461d4428b51622ac4f932574448a111e35c56925)
(br 90
(k 7 26 0x5994609ca7e28c9b8632f44fd1f16226ca99251125f8a115a0e326e0a68b24083190a0ea4c89b10e938939122849283d95a5f96e14349c8f04d9372d64e4ad9432fa2c4448a12dc9285ea3e4fc478ad13728e2cc5897927256cb895314218c5688f46d3308f9432f43d95e016438c9913f4e4bd10a5f82ca7a2245087111e2b43595b15e5b88d24a47d130bd16e5d85e8655272e2514ad94b1024ec478bb14647c9293e4dd2b12648c558d7)
(br 93
(k 5 19 0x8fa4615ab589750c2092b15e4c4bc89f26a28e4fd390ea38c6b94d13f494564bf)
(br 66
(br 143
(k 6 22 0x5f89ca8e2c4209790e22244d95715228415a4f9660a72669c8970ee146bc89b102224548a116655c2e86f2ac4e92311e35c69925)
(br 181
(k 7 27 0xbf8ad8a18bf27226c1953f30e1042289113f2ce2c96e0b729d1b49c17e49c2c96e9b829d2724c2365385b8f625c318831362449d8a316614c3095a0832fc8b0d5a8e5e4b189d31e5949986f14555c2dd1b08b2c646d7f2de898e32f4049a4e9f86d2b6484598911625385309a1bc448a914228c458992265589b92734c121162569131162645096e46824226e5c42c89f2d25b93129cba8b122622c299351a61bc3e8991465ea464946b88f)
(k 8 31 0x27c558b33468d9434fc9d97905fd8517e1bc4c9452ca4d420b0e4e427e48ca99555345f95713abca4e2a650cbca265e85e92e35c2f4d311e49428651c9a86f06a514af8712fe5a42589f2de56cbd16926e12c5885fa7a624a595b2fa5dc2fd4d26a5c4a2a6628c0bf2625ea26a98bb9576c429c8d1a62be9193b00ab0fe27c712b461d7112628c614e3382286d48652f41c5212ca2c4a71122cc5088f05894e6993516955c4ca4e17a9c859851cb3a6654ca72f65cc4c93f19944c9893b2424e42f57511613d26259c55989102539750fe28c909130de2652311223c5891b5e429a29d272466b89f927494b7)))
(br 70
(k 6 25 0x52c9384d8a2a4e4c54313e568831334e43e92b02bd4328ea2a3e053a4e26c3796e4ec4193327a484589310fa4e4958a353449d1b2f4ae88914223c9a8d7)
(br 107
(k 5 23 0xbf22605f9325b94d10e4ecad13e4ac699672d657c8f8750fa5c4ac95128a22458939)
(br 174
(k 3 5 0x5ba4a534aa943)
(br 87
(k 5 16 0x388a1a8e26cca8b329a24ca72722dc4f87526a34c55925)
(br 79
(k 6 20 0x46c5b9390e248c2dc0b71e54d048cad2dca72362a4958ab12247c4e8aa4e5270bf4d422c751c65e89391f34c2b525)
(br 146
(k 5 18 0xb75e49c9352d64eca197e5d4aa9452621568993323e4ac91893)
(br 153
(k 6 20 0x14d06529a26417e2a68d95727634a4896e51ca5aaa2a8268938ca1c495923274bd05b97a4b8569135142fcb12721552fc4593928a2c45592b13648c5089314e6984ea6a17e8f88f)
(k 8 28 0x329790ac92129c236c3a625440ca53848ca18ca8ca2042651329c498a312e26c55cb32dc50ce3256a28c386a1329a8c38c25e85f8fa4e410e1472fc8d86f26a1042ca4e4e4518910bf25c8987113624c2b43c89d1020ca518b2a260732b446c2fd2714e2b4399231943f8352642082a865164488898a727e2982364ca6e286104ad93d49c568910de2282a86526cb70bf26a114ab1c65ead617e5e51f0bf2ae514a18970b744c9d8ab23e2a43687d09397e55c9591328a47d79050c5f93732a0d4228612b45887d1060b58f25b9320b72fc9d12e166518a98ad5e449c9309ba86a2859a6a5e92b14747ca75543a82ee204bf0be1470b32fc418a72a658ca294312144c9ca6eb5889b2a18744c972562728f895af20932dc4d92328c7197a0898592b4988a327646ca68690de2042e9351121345086d14d274bf15225c919560ad2f4b122c22c8f13924646c3e95723e49cd3)))))))))))))))
(br 145
(br 103
(br 94
(k 4 15 0x15329cca9792665142e89516227c61a8e4dc4192b)
(br 101
(br 88
(k 8 25 0x990ba132548538de0a72546d0f21aec0863102152998579160ba1b4be86f14e2141689a5342c850d2b2c226c5754d1f4194c30b0a8a0165452b2ca26c26cbb03a15e2744286d0ce28a908a90a92ec318ca1061f43189d1326445d8a11525f44d86d2a2595850c0a562dc328b085a8a82986d0c622c328ea0324ad350b24681ae1f533274548af1461fc3086f2b2136459431764ac4107d0ea20c2556b29a30c4ac851a421c19c810da2a43786508511a358518320c6258358ea1644d42040c91a4184683290e2dc1697613a2a4408411a44ac544a929257c93853a7a0a6be81d0ca3e96a0a61166189b2d635c4d4bb2e42144d8a926a49c9f)
(k 8 25 0x4183b9762e4dc85b90a11a6b89f05e28e9584104ca8a3c857c54a561049394611a2e4ca8b527449cb09451f410a469020a3234939a31d42348a88524a2e45488126c0ab95221caf88310a29c994fc26850b5a18c455812d61325a80e25a9150ca468c312ad981d44ea9a4dc534b52d62544db2e28ea185495147c1b44a89b8ae2d43184c90227c264610a91bc9e8772ec50c6ba4e03a92135c9914e214318a90ce2e29e8339025b83c972ac85a8bb0812666b8a91720d75cc8a85d93220c234530de1764d88b0d74cc5384c93f28a104ac9430f21648a96f58427e5456724a62c989492865bcc6b064a8b293357c27e6b9431724cd1f0410e26345c85d2622ed3d18d15e4f82d4952ca57cac93d5c422aab96f26e958b193f30c2d4a989b2ca634618b749d35))
(k 8 26 0xb12140e22a426c6d1262241e48513a538468588ca2d49914924217c7703694e5c86315309eae64dcbfab21042a84c8a71a42c58109ea6aca8bc8539625784fd5951c1643893729210498a9a14e5c829c8d1312645a89392a16e908bf94627ea891553d1b0429354f4274b124220c2149512e16e2c4b51761c53309b11a2647d02549959c578b50d25143e8b94942dc588470fe1c42c8a30b720453d2508518c3493d3342644e8264710a92c4b51362fe468cd2be2245c93e6b84ca3e12a958428b150c2dca1)))
(k 8 37 0xab25426c9988b0fa5694509553cb785ba8e1561e4930c534c65a4a12d47c8711a544af9670578579329298f2be21c8f94f2a259c698cb2661f55704a9ae9586b92e2d49e8c30d75c426a1f45d8a91ae1a44889d16a8f8cd1565949093e23eac82d4e31322b43f89729e5882dca29312a24d4c795f29e2c49e87d15e254d729ca191b29a0a689122a5cc328c519a1d427d3516a658b11121bca78e330c418951362b48995706335d270b126a5c8659460a624e46d350b72c44494f08b2e42dc9712728c65c9927e494b18832569b82dc1e4ad0a61843e9752f224cb58b51a622c618990ea514e3136314898911462bc5c93529a58c5d92b26e25cbd))
(br 107
(k 8 33 0x27e24a5f86f11e454a895927a4e40b72fd250ae18c599710ea184ac95f0de23c429391269389a93925a4f4a495d2a21fcac94710e8f8898bf12a5c43a88727a1fc4d95f1274e42dcb311e53c459812b24b48a91f0994ecad1472a69985f95e15251cc0841122454968ad11e29c4d86f2b22dc495532ec2dc10a5ba4e5885945396e28c3395122a5149c8a3a4a4ed4d1131f40b74949ca4e6983789d8a7aa616e9f8770c65dc439334944582bc5f85f31e558610de5c44387f11e5bcb391f2be898a7a8e6289995306b5345887526a2bea78939a65744996b12a28c578bb25a1843e9151164ec8f91a24a24c468c52be9582b48fa4a34c9f)
(br 153
(k 5 17 0x19cb715a3145d8c322a5ac9d8379964949692b23651c8993f)
(br 143
(k 7 23 0x8b2b4a48ab29e4e49f1622cc5a87b1361fc9a88f016a9a93d296244aea7226c5488d27cbb0ee49c574870ab2762a493a4a50c2725e4ae95f21c4d42545a932284b893d0f628c9f3022442a44e91549c2a43908e0aa276929562c450c9397a29e27d5909290e2d4cb15912727a2c45ea8e56826a2ad3b264568bd2d63f97e15724e5591b11a2b4658b52be25cc5)
(br 87
(k 3 4 0x17a4ac658ad)
(k 8 36 0xc311b2dc255352a64f4a28ab0950ad272272898b1296264b713f29a4985e4a721c19c9c92e28e4188f0ea16e488244b734c9d84e48d8a71065a87d11e1e43f8a90b73142649d12a272438a30a3186c391314d5e4a582dd4755c19c9c88f27628d430ac96a51cad0a32ac264a39225fa4e58c46c618ab55451c654c389c85b98a618a394d1954e4ad0ea15a488ab49c51d4326a5ac9d9634c430c2b4bb96e8a8bb08d96a2b4cb127126234a191b0938a746c2088f0c61fc46d430ba13c9c8c52961ac388851264f44b98695817c699490c6a69392a232c5b93527a254988ab28a4b49f2ba026851cad07954cb711e2542b53b26a4e5272d61d44e49f147554b197e17ea785b9460f255828e1ec3f9552fc3b8a32de5fc4a8850fa2d44589b2c65142aca7272a988311e5ac3aa2634c44c9311332c12726a54cbf1ed2b0c52ec1fc2ccbe8a70fe9387108216a5b84f0d63142749709d27c5588530d25))))))))))
(br 137
(br 109
(br 102
(k 6 24 0x5045051d2f21aca99230de2e4aa88527a4843f94f28e1414bc9e94f4fcae8595c427a5383893a1d4488a512e5e8811665b8c9)
(br 83
(k 6 30 0x2fc065d872dcae943474a89334fcb396f0be1fc48d410fa5e8a515e57cb094f22a23a2a25d95d0fe1a4408d32aa8f88f1372645dc9515d4e42dd450892cc2dcb9)
(br 75
(k 6 20 0x28a2fc1362fc294af4b44a88526625aaa8b0a8a4c42f659c3e97a1b4228711922049595312a8a8590bf4741325eaf2978699421bc2dcb3)
(k 8 32 0x50c26613f274568ab2a68d97e5145d84da861fc468611372bc50a3a2649c87d12a53c2fc0a8aaa4e87522a0592449b06f2342fc9995a5b839a3a03f97edb87715b2b4b199f30e15c9f96f14f4cc2c25fa8e0feb383b85b97e5442f95608e4c43b9674748b1261162442dc468ad13a1d4b90e24745f95e5e85e9762042ec8f0755142bc9507129e1dc3c88111226c9985791e5543789d176254428ab32422a5e85e95e5ac8d89311e4fc998c92a24e4558bf2fa19c4489692a274455550bf5144293223a2e42b4bd29e3e8569429785680bd584b92b25449c8af0f22a4a48911022ec4288d11223c4c94523a9784d89b92327e1d44d84da924852d22a5144795a5b8b30fa21c6494a1a72be4fd2317626c5c8a12f25ac3793329e264ca98512a214aa9450b895e282b59310bd52450d590bd55442850cbd1524c8a123a29455d334bc5d45f8a12aa4dc47a722cd1f))))
(br 112
(k 8 35 0x11f08102a5251424c4bb11a264568a31165ac4994e25414a355250da4c4b68a914265c1fc8f95a1a42249513a2e4b30b92c42cd291921265a94f04b4972cc3488d0be1bc9f9492523542989510a62a2e27eaa8928f61aa2a44094918a334a193729e918cb093a929e893abe0bb2cc518ad19248c9393729e5649491b19650caf95527a908449212ac162bf849a7e4a44287b2be69ca7aa61562ec8b94f10a4848d97a12d2b25da5e1254fca793d24e57c548b29750ab4b492a5e5244288113f24a6281529f95aa388f897a4e9489e96a2a657ca3931334bf0a394e4fc272aba5a2ae9886aa965644b5531654dc3d89526653c4fc96a5e57c559230bf2f4a1897a7a16a2f46aa5227eaa88ba4232d5d)
(br 138
(k 8 26 0x29d1b2b5412665d4ae9212d6474a289ba4626ea993d0fa25455854cad256928bb0abad65dc959672de57c5387f0de1f4459ae2828f82aa5691d28246cb727a1bc4991f0ea1f44288d12a34c324c52b24a43d9953066584f4aa88917e2ec9290e2d42bc57d371bc2f49b10a32c4f4d308e15a3d85499210e5582fcc519c55c314af23c2b5271271dc498bc8aa9412ec24e4c95a4a44888124a1dc57d3d09916a31869933474b717927a0c621d371963245d89b31e19c9994f32e1dd1f08515a1c45492711a5848e8a096e0a55752504598a49d3d35d2f)
(br 141
(k 6 25 0xa5554ca96d2621325f88d3061444c4bd0bba5ea889fa425b8bc925266438979264a44a961282524ab94f18a1269391f)
(br 146
(br 98
(k 8 34 0x15d29660c4d92328e0d723c9796e53c4bc8b95a13a25c5b9921463e847a7a16e3185689b29635c52a7e22e22e52a3e0c611e25cb72fc14a4395e13a17e2242786116a28c4b87f0f253c8b9ad09a5b89b302164aa8bb1064e42fc5d8da10420d5d045a2e4bc93814c7935c4d86b8b25685693131253c9ea460d7214690791122a44a86b902134262beaba1a48f1535142dc274418a91461a4d712a26ca50d72bcab035cc92b4a38a92466744989516a26c2fca313312145c938bf25c294af1963a86b96d12e1c45f85748f2ac5a93d19621529)
(k 8 29 0xd61b4548630b65bca788511624c5589715e23c1532ac9389fa4611e5493328e4bcb79ae2bcb985b12e28c4595a20c4a8164b70c2244548830ee22c4b86f12a28c978bb32412f2b449c8f2dc49d7915e5a8648ab47c2b42ac388832a6274d725263c438952de2bca713f15e2ac9b0ad1f447ccb0a3829c6d13a08cb73122442789792a22c54c939521aeaa97703196e478b585483191e0b49593229c5a8c9116b689392f1f4ad12f47c9486f2fc16a15b2d5170ad2fc9993d28e21c5284783895a2042c9ae1172b5a50d711e4e85152f4a454cb597729648d7b2dc3e91f4743242fc47852a5e2249e8712dc3a8ab196254d3))
(k 8 25 0x428af87d2822f49785f94722c5d5791394cc4f42d64a4ab22c9087d35c16e368bd1262b43eada6289c94e16b4e435d575944bc9cac227232c75025e6289314e47c578874e53d1964a89c88d45c51428c0de9e96e2424689c912204548518b7117234bd0978ad2bc7d0b715a4789e996262ba98a244b0aba07d152628a10aa244b09411395144489c92a2142dc8f0bd4cc4b85685b93f1129c9892ea55c498611465b42687d35c1b4cb14eaa85b96a2d618a5b93a2c45b4146b68a497a9c975136234a51320b702b4652dc9b8af4bd551374e48f84d8ea51442897825e9f88511e4c83d95626e948812dc3e8bd2d416e9c94e1762f4a508525e6b81fd652be3243a87d28a0c9544b292928e4cca28bd2d5170ad0ad2147102dd514bc5393328a2948d0af0b732d8505b89fabe21c9994514a4dc8b8d74bcb6af20e64c4d309995a32c4cd2f23e5e438a7a27e2f4998752751d))))))
(br 138
(br 106
(k 1 0 0x0)
(br 109
(br 143
(k 7 23 0x13e1924a8292a1869a824cc6252532a6487d1432ec234b91412fcad14117659cbd86f10a4cc5fa3a25e9a8564a4a862e443851d4310e55cc48831366b4af9553a62143997b504b58b32f42e49299e0234bb2f4be93510a51caa88f066294458b919e494698b350cb895f17e5389989797e6149597b25a17aa49772c2346ab8cf24a50c3b94714e2e51b)
(k 8 28 0xbd19e0264ad48c5d87f19e1bcaa9311863b9592dc264aea565cc2dc30d371a65f8468d30fe21c4285c96e4485f96b15221c4b95d1922d66792a1864f850d372aa4ac9d8951864c4b5891a4aa385f8ae95aad89d8ad20c17a286a08934bc2469299e1bcb989f2b62fc4382dd3755c48d5f0bd5742c9552621f4b589526c0af48c3c88f1a6324ab96b30651ca295a56c4987f1761bc558a513e33c518c347423c4749894513630cbf2cc13750c5f97a0b74dcae8c325a4acac9410de1f5231761e4b588f24a06742da465acb892128a4b4af8af2566789924a9b9552da1ec448ad2943f89f12a53816e9b97a2e45597f0bf29c4a8a527627c4d89728e23a6997325656cb69434cc4ac50c5b94110626c28291b165346185c94a9b85911e4c4a396b2662cd35))
(br 103
(k 1 0 0x0)
(br 152
(k 1 0 0x0)
(br 92
(k 1 0 0x0)
(br 112
(k 1 0 0x0)
(br 143
(k 8 23 0x9f21c08e5e8c54bc3146f03797a525230c5494314b512515a648518979964d83151b2cc32c7b0bd0b327c670c508b324ab0c910e1ec598ab18a4782648724a5d86588d18a4b94305489921c5189795626e46cbd09959ca789b96a29e2d492aae09155cb693e13e264972fc1321325e8b510a2944689b4bc5793512e524b68ee16a495271251253240e218cc914314f4bcc50fe2a44d8af1664d440916091494a1aae12a308370629562287d03ea4a284a486d0aa4749692308b0c652c4a927136568519662bca50ad2ec2da6493e1bcd714125e4749593326e524968bd31257d17)
(br 139
(k 8 29 0x29c4f86f2522ac5d8a114a1e41922946995925a1f437877322bc87b17649c8d87f17a2d447a5e25e2b4871322da2c29796e25a4b89d89755c15697a9e29229c6293712e4a84bcb70c53246189913e28a5a82a94a46c314d312f1e4bd869a4e25c14a97a5a25a4a8a72da1f5250978d304792e1a64f8b725e5186d0594b4a7a4a0d327d1b2ce56583025cc91761942a8d74944284d0ea1e4538990fa0ce58cb28a71162645d9332824bcac95a15aba8d30ad27c8e88d17a28521)
(br 79
(k 5 16 0x9597a32c598c91862d4102958b52fc9989b2f65b42d45e96e4d4a48a7)
(br 107
(k 7 20 0x3d892a4608f24a55a5e1f42952b1162bc538568872ec598ae8a113d0ce58c9295d31448cad29e24a53897b1e2ccb712725e21c3787d534254528ad0fa5d4b1892aae59cae9492be2bcbb96b26e21c458a728c0ee91896a5659c3e88b14e2cc93)
(k 8 27 0x17a3142b53d0c513229525050a7a5d893a5a34c4951b125244b191d04acc512b4944dcab963146af93509924a5d8670ea17a4899714146c32cd34bc5588323a30caf0c524a2549582d44c96e56b0a19224e57d3727a1f44a96b2764ad6d05b89598a132658874bc5d8c92661ec618ab2864f55512f25624e648b704ca5e5e847459932224578a31062549687d1164ec95851992568488bd23a5581f52707d28d3d2fc13628cc9156254498a9a4a1d4b1864a7620caa8bb15e2466592b11630d4909785f98a224ae86d11a649551764742362ccb72b45288b15e5ac8f04288d3245294d2aa58c5d8b52764ac2b41f449cc315e22ca7aee1ec2c9352ea584bf2d657cab8629962549708ea8646c5089111658c928b312332caa89311e34c958bb1862bca7)))))))))))
(br 139
(br 113
(br 146
(k 8 36 0x18a07d5bc4f95b31e67c9baba46c2dd1d1752d425cad13a47ca69460bb1922dca34b44b53f15b2a651c5a8d32ae9385589513e21c3148f2564744489395a14a9687f1322ec5a85287913a2b42d99b34a27ea994d29e32261c4fd7949c16d8328231a96896ac628a9b8d32dc49d571c29785d94e1ae5b4458b084e84ea62b68b6aca20c9c856aba15ad49410820b72746d04b5ac5b45ac8f2244fd473141c4190ab1d410a6489d2a432435c5687527222cc51542248117d09f8c51569896e25ca39412ee12e3792615209d4fc9c96eca8a38209aec08690498ba215450568a32dcbb0ad2542aca725a1f4204e11610f622c4a8930fa4c8649a627d2103f93a23cc3)
(k 8 36 0x5e89595b28e54c5593327e4bd5f0ca1a66b8afa5a49ca896d2ba0cab289711e1c25d8a94c4a487d0ad2541d4a10ad11b474a511d30ca284a45d12e2f4c5046c8d4749796a0a3023cad1948711a146b593f0f20e29789c91210a4bc9d02d55b26e634b6a3a10ac288eaca2242d5512828da623145894f29213117a2e8b507711253c8d14e27c548b114a475452dc0b74dd5d10a2f42dc8d139134485590f65d4c189cada2ec4a95b1065244e52b5844bc3e8a1256514528b12645342b5390a35144c91b25e15a4f8b555c5b435c5b4a31fc708b1142474b089911a2a4988c516a2151f))
(br 146
(br 103
(k 6 18 0x9308130cb08ce12929d2b0ea142418910952a44f85b4952e42244aafa1429792d12f19a1bca396b2a618c4887f126354918a51065d85295e172908c9)
(br 87
(k 7 25 0x1772822cc528a1122604c50f6204b280ba3b87f2522455d30c698a7172518a913e2ec65c9f85094a0e2a596b0ae844a422423a94a1c42c85189316727dad0875ac9f99225c2cc4b9212ec2ec2c8b529627d65019992548648598ae6984f88b2e425c7b2b428c7915312e2ec5a8870be1464f8c31424d4408b94bc1dc484b314229c5292b25e22c3c8a31864d44f8812642cc5c8830a50ea2ed410d26044b87b1864785689c98a34c95)
(k 8 36 0x5d82b4b331427885146438752de48c258b99022942cc4c885116255211521665085f17224c2cc6f0f615a6985198609697256a5e12a62c9096b0da5841785f0ee204488a91321ac3c8871422143d88f1aa1f4968b505aa8e2844c88912a2962586f2424d44088f2b624c0aa20c3e9452764e4ad2425dca08390de47c254870952942b56126a15a1692911e074c905e1463b8a3a5a2442b46a8da14a2d44897611e4b4790a51125c96634a2ec8f86f16a214409350ee2552f1612562ccc327c4ec4e45d8b5354a09232a631423e5982d2b44988506f176518990f60b26192f33413f354870cd30c4c85988711e22c5a8810fa528668f214b2046b05914a69821cd527c295211612a423cb90f62b64284d4c3166628668a316a1644787b1224a821cbb2b4a7)))
(br 150
(k 8 26 0x4385e88b4bc9587530a2cc4089f0b307729c4f8d30ea664ae8bd28a272a89651650da4bd37322484ad95a25e2f5490ad22428c9d056c959393144f85694f5944095e15a388b1a5251c13e569660ad2f4d303d98a5083a9621373148746c2e45e92b28e30c3e88914229c5da6212f25c2ccad3345245791e13e3349905388f2ec3c8710b09665cd1f2620b329ccd0b34fc2ccb10972842b4b38c61ec2cc9f0cd18aa5827c7f0de4fc28ca725247c389310d66989f8c529623c6693130c2ec56a5e6a83548b13e2ec4c9852621b45787d0cd1dccf)
(k 7 26 0x2928d9462146788f12e29c3e9912962c428a2545e99a1a4a99410da2344389d33e6444f9592ba1f43c8af4c44485d94924e12a4192b12246c9c830c448b315220c5d85394632295a622565ea8a0bd5d49f0fa1a613e8f95a1e4254c507d52c49cb12ce6a8214568690da234598951325cc8f881162324699494e46787d11227c5ea422365c8174ad31a5f4ae99f2361b43e89d172b084ac9c9465845687316a264478cf1a628498898a6a3352f))))
(br 107
(k 1 0 0x0)
(br 147
(k 7 32 0x14730634c5a8ad09517a60c5089aa7a18a648b92b24bc30c3252f4c430c56d4725e6445087d4a43152d0b55fcb88a395a5f84fcab5dc17e9485f89515a9897f3224dc6a8b92ceaf84f8b31fc499c212d13f2fce112a23cb692514238c6289b1269582b54732caa95327648c8e8cf16e29d1b)
(br 83
(br 148
(k 1 0 0x0)
(br 113
(k 1 0 0x0)
(br 101
(k 1 0 0x0)
(br 98
(k 1 0 0x0)
(br 106
(k 1 0 0x0)
(br 97
(k 3 5 0x57cb714a9b93f)
(br 95
(k 5 26 0x1a659c9a90a47c489651122b51d29e4e44c84096e514db11d33c3e89516a4dc474830e650c668a3)
(br 109
(br 87
(k 6 21 0x14a4d49887948d1f2aa5349e82b49896d2b21bcaa97a5d9652365142b49aa3a24c295250952cc50c9d11e34c48cb9)
(br 149
(k 5 17 0x1394d51f28e34c5c8a527e5145093d29a49448d2111d3349b91b)
(k 8 45 0x12315550cca93118753cb597a5b4af9511a68d8a50cf02954361cab8a19792c257ca7a6e11d2f54109e9431362048532a5e49989d0f21bc5095713e57cb095928e5057148c33cab94f09fa3aa1859c1ea3651d4d05e51d112504855c4cd14d544ae8348bd5542f5491554c414a9f8a613d2aaa194929e246a68a11a64c4ae852a662862996b1435844fa425b87f010a9196e6695619a9c895023a9b94d2ee68c3f93d29e594b750ca09512964cc4a9394d4534909761ec4780665e8cd2669f95f1a64c44795a2ee4c81a5a731e51c085474a533c4c93513e1fc4a921494a280dcb71724dc2dd5712e19ccf98f0a557c46ca31364949a85ba7e5143f89f2721c43d88f1762745693312a9685e8d32cc28a4d543046851ad62a53513a2b43e8451432544e49195715a4294b26670cd6821d3523a9f97a15a474a513549428a234c2a3a6685c91e34c25a5199e46d1f)))
(k 1 0 0x0)))))))))
(br 141
(br 109
(k 8 32 0x1c425e5b96d4f44a8c31a655c558b30c321cbd2fc4bcaf0fe17c0bf2f4b70bd2647711a2c247823cb72942f48328615a9289892f2b22ac518811922644694333c95892a3e1664bccd0ad1064ac599470b75049f0cd24a2749e8cf2842fc9d91f4fc08b24a1bc959592625444787516b5d53f12551ca0859cb70fe5b4a896b14216e479255542dcc32ca1163d97e10a648af1252d6504988b30c25689286245e9311225f8891712843096e5942dcbd9712b4498a30ad2bc2dc61a5e9b87d0b72342dca50b309d1bc559733344949994750c2bccf47410a5b92512a33c5495f1561fc9f8cd25a27d23)
(k 8 31 0x26a15f03253524a9f9565fc5ab0e4ac6193915a15aa0894a9a5bc2b4772fc9687f02ac850872b427e9293e27ec8892b061bc5e8cd2ca534ac97e172968569aa25a6984a49f4f4214c30d525a5c4cb961172534a98c519a658a351c2828f92915f27c8f0c32bc47c27d2953c4949e8d525a4ac628cd0f64844795f2aebb824a165392ae2446492b2fc3e88d13a27c528bd1463542fd3d29a53ca98ad59c499230c893f0634ac6194117232c4095b55c489712fe5dcb393928e1869485e93d15a54d2d15226219aa4a421722d4b392125a4f85a9aa9789893d4dc13d51c489421d4b289911223c9a88113519a4a895aae48ca093727213e13e4d54711224c9c875122252618ab1922bc9194126e9289493a0c93344f936162658b91252942fd2d0a5484cf))
(br 91
(k 5 11 0x23a0ad474a189925a286a789991d4bc9b1434d492967)
(k 8 38 0x2a43f8710da26c428951a62acb34943d92311a4bc1dc2764f9511232649784e9562763a8850da52413e8eb0a5c4af88d0a2aba1e4a4941242a189297129434d95125254c9092a865d857ab25681572a4a39ab0f65145cd511568e8992f648497a4a5544a8a8b2a1fc4297113657cac823c774d44082765c43fa3a4e881132254350c25f823d252e51f12125c9e94d02752f30654ca389d90a1f4a1a4a2ec4694529e48c968a3097a3a2145286124626ca79712b24cca08bb2da2ccaf92d1a6234294992b423aa1a3e1954bca1a6a2e44aa56246294aa93528224c12148cb5843aba2344c95a2549893b2aa4d5430a54ac4b54d1862cc9e88f97e5e8246be8b3312554057895264b314a53c458b90ea2343da3e9a93310a5e8a0a4a25c9b96529a5149ea7205ca3e9292312a5743893d11a1ec5191d33c172294cf10e2b40c25688b1722f49b16625ccd))))))))))))))⟩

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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1.H2 := by
  intro c p hlo hhi hc hr hb hs h3 h16
  have h1 : 109 ≤ p := hlo
  have h2 : p ≤ 109 := hhi
  have hp : p = 108 + 1 := by omega
  subst hp
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact one_case (by decide) closedAll.1 (fact_or (redAt hr) (redAt (p := 140) (hq (141, 0) (by decide)))) (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt hb) (blueAt (p := 118) (hq (119, 1) (by decide)))) (blueAt (p := 114) (hq (115, 1) (by decide)))) (blueAt (p := 116) (hq (117, 1) (by decide)))) (blueAt (p := 110) (hq (111, 1) (by decide)))) (blueAt (p := 132) (hq (133, 1) (by decide)))) (blueAt (p := 104) (hq (105, 1) (by decide)))) (blueAt (p := 136) (hq (137, 1) (by decide)))) hs h3 h16
  · exact one_case (by decide) closedAll.2.1 (fact_or (redAt hr) (redAt (p := 115) (hq (116, 0) (by decide)))) (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt hb) (blueAt (p := 118) (hq (119, 1) (by decide)))) (blueAt (p := 114) (hq (115, 1) (by decide)))) (blueAt (p := 116) (hq (117, 1) (by decide)))) (blueAt (p := 110) (hq (111, 1) (by decide)))) (blueAt (p := 132) (hq (133, 1) (by decide)))) (blueAt (p := 104) (hq (105, 1) (by decide)))) (blueAt (p := 136) (hq (137, 1) (by decide)))) (blueAt (p := 140) (hq (141, 1) (by decide)))) hs h3 h16
  · exact one_case (by decide) closedAll.2.2 (fact_or (redAt hr) (redAt (p := 117) (hq (118, 0) (by decide)))) (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt hb) (blueAt (p := 118) (hq (119, 1) (by decide)))) (blueAt (p := 114) (hq (115, 1) (by decide)))) (blueAt (p := 116) (hq (117, 1) (by decide)))) (blueAt (p := 110) (hq (111, 1) (by decide)))) (blueAt (p := 132) (hq (133, 1) (by decide)))) (blueAt (p := 104) (hq (105, 1) (by decide)))) (blueAt (p := 136) (hq (137, 1) (by decide)))) (blueAt (p := 140) (hq (141, 1) (by decide)))) (blueAt (p := 115) (hq (116, 1) (by decide)))) hs h3 h16

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1.H2 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2.result
