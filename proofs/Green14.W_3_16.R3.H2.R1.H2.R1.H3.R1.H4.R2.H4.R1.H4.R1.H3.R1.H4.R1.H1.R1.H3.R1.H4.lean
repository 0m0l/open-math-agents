import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R2.H4.R1.H4.R1.H3.R1.H4.R1.H1.R1.H3.R1.H4`: the innermost unequal reflection pair
is p = 111, the pairs inside p are folded, and the colouring extends one of 2 listed group(s) of fixed cells.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
The reflection step (`foldM`) reverses every lane.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1_H4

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
    ClosedState 111 238 ((Nat.lor (Nat.shiftLeft 1 110) (Nat.shiftLeft 1 100)), (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 127) (Nat.shiftLeft 1 118)) (Nat.shiftLeft 1 116)) (Nat.shiftLeft 1 112)) (Nat.shiftLeft 1 130)) (Nat.shiftLeft 1 106)) (Nat.shiftLeft 1 136))) ∧
    ClosedState 111 238 ((Nat.lor (Nat.lor (Nat.shiftLeft 1 110) (Nat.shiftLeft 1 115)) (Nat.shiftLeft 1 133)), (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 127) (Nat.shiftLeft 1 118)) (Nat.shiftLeft 1 116)) (Nat.shiftLeft 1 112)) (Nat.shiftLeft 1 130)) (Nat.shiftLeft 1 106)) (Nat.shiftLeft 1 136)) (Nat.shiftLeft 1 100))) :=
⟨(br 128
(br 115
(br 132
(br 99
(k 8 29 0x22e1152b653ca294309b1cd2f2aa08f26d3d1414b454d291296044bc9704bace15ab7a9a34426c5bcb197b2b5170ad8d66082b48b936304969521834bca389f34a514b094309f26ca68d12c62cec98a912e5ba264fc26c30426ca930247c4b84b16e345132625748b94f27e8781cd1311e43c598c10fe9988f9331ec0ad15b28c9b44c23c9517e3449e85199e28e5b87f2ba4fc60a4e23226e5b8a32ba4fc98889a4e15a949160b71133042550f14a5988792728c5953f12d226ad81166091e50d3711327c2862b9362264a4a093f13e56435a2e1dc8f8bf2be33c55c7f073142498968a993f49c4d9592aa5045bc9f96e544a293121e4cc8f8cf5ac26c568f285842c51a860f28791724e5d8548a39650aa1c43585d0a90ea1e4a517a11c2847716f5fcb994f0a315224c9716f54c3f854a3e0ba8a88997e56d2f0f642cdb)
(br 96
(k 8 26 0x32c85885848cb323c28d4d2b624e4b4cb23e41c4b51312630c2cd3309327c4c4650b32ec4c48ca2a0bd1cd5913b55444c47a7a0d64b50f54c2a62a6b096630c3389715e2fd4708c93314647a8a25e1768f89335a52caa93d25a454ca8bd20e2cc93923123564a3a7e1162c65d9972165ecb49453125f4aa94b2764f49691513f49c8392f22651c61a6e04aa669b89912e2b48594310611914ca715355c838d715e29a48c2ed612fc2fccb073196978a19192cc4cc2cd0b0c227c4992315e32c42cbf10e478368368af4bc4a8bd23e22c919530934dc3a86544c2ccafa2a2621969e87f49d17)
(br 101
(k 8 24 0x464988b691657c9795127e2629386515d4f42151512f1cc2ca85af611e25e49d5344c99897afa22a8385c48f43c5d849c398970a96241b86d4f4b49232e22664fc4b90f2d29891915a565171315042665f49885e4a18c229d170da28c44d5322a42c8c8b8a5a4f411e68913594a9097a2e4ec45cbb2ba2043593d10e36c4b91523242c8990a174ac94151413f1fc3993b25e41ca2832a6623c2b8498370b619c4fa2e17e5689796622e4fc9713f0ad22c4b94e0fa2fcbb08b27e49ca593d14e6883e96515a5b4aa93d10a514a992744ca904c8930fe23c4082d12e4c45688b2a4598598871861c4408b25f46885d0ea51814d0347f0aa4f4519bd29620428c99b4a29c5d9520c42e8ad2da0f43a97a94849)
(br 93
(k 7 17 0x13745c8f8a6a7e52ca886d8948db25a52c1253f41c9396f2a61524d87b50c2f44fd4d23e4f44fd072dc22a5b44fcbd2ce52c9e93b2a28391f0f6998248732cc2cd0f026c9e9674a54321e52c9b8c308a614ae94127645d45)
(br 133
(k 5 17 0x6d85b8632be16e4c8bd14f36c610810e64998926e14636c8f1ae2fc2f4a70bd5f432917)
(br 69
(k 6 23 0x13f4a48f90f11e5acac93d28a51ca093b13e26c0b72cc8b95229c23c3f95314e4ecbd13e204ad12e22e998730a934432843cb724c618db)
(k 8 29 0x53c918498b08c24651336c23c17a47a2e1fca59234cc56a5e56c17a5bcb291e48c5687950c17a20cb38b328630cbf8cf11a979234a44a53f08522a2b4a30569332aa9487b0fe93845c8f5744f81fc9395128a26d2f3443445e93f43c27c51a0e07f4a4c495d26258c9e91928a26ca8823c3993148cb789b2524fd2f12f4ec2651707325c2cd0f07f49c08f45c398a69460e68794724e9792332a9982cca312e2f45787122e36c2cc732961463d84c90a13322e4b9472f649c87840aa61ec4f8bf31252c5e91e89868817c3989b143284c9a52252be91714e23c29d3b296554ae9510a329a6245287329696851a3e12f4b52336c25a5197e4cc8785fa262bd070af127049a1ea993f1272a6949662625387f0f65695211548c9f93329645ca19270d114649c9f8932bc61a6e0d10d12bc4aa4620428d3b2d243cbe96f0a95143f95312e30cb7)))))))
(br 135
(br 113
(k 1 0 0x0)
(br 131
(k 3 4 0x22630c658bb)
(br 99
(k 7 22 0x598a528a28430cad146226a595d1a229626a5343992f44d6b11356c16ca904594744d4f035a265b889936113344a5a2a1434d51f04b54d304a889f32a4bcb587324e266548d12d215aae9751314542dc9b4ac12f34445a26534ae90a24e4d48c91511e26c388a92d653d170bd15a45c458a18b0a2e2b49889b25a574b28731a2598b742c50cbb)
(br 64
(k 1 0 0x0)
(br 71
(k 8 30 0x22c8591f28610b5bcb32461629396b09932c2dc770c20598cb59ca295330625c7d0cb194568992a424e598774bc53cb598d2ea51c8f90b2865844d52f52c22c42c6514b1d41a496ade26aa98610cb4bc26a7a1161f44ec951ec17c9f0c321c25a618d618632cb083e8c24998226c24c548b78970c14cc5496632c4f89b44c21c8988b2a61fc858730f626cbd12d0a584b4d45e9272264a8b321627ca30cb2de2de2785d12a21c2cd530af44c3f87309530c1846591615e30ca312e36830cc123e53c998cb032996a489b45445c8588922a2342e8730d62845296b2262a48f94f13e32ca892d16e26c5190a574454d1)
(k 7 30 0xcb2ae1cca69522c46516e14e1ec3e8cb30c8f87722621ca18851a223450a8a24c4d8618cb2165745e8d110a5192d2462cc2a45185841947122a184a89590da5d43599611a4286598221c3049525a26a1963994628411a5844d87d1944387925a4ec2a4cb142538af94319e52d1f0a314e59a8a22a9197608b98642c4d9131a22cc51a8a574969320a71ae50c938570fa284468cb152a28850f624c918bd1a226c968b34bc4b8ad))))))
(br 166
(k 1 0 0x0)
(br 138
(br 183
(k 7 29 0x24632d5327635cad89715e0cb49cb2a8a2b448c49c28ca932c5689190e25e6b825c6b92d262474a386329231cb693b3045b08b2bc48c7f23c3595f2a22668f8db0638993051311a2465b84fca32829b8899361968385c5132762346592320e2bc8f9860a344c9994127e15a8b92729622c81)
(k 8 29 0x12b0ae1ac33851c5f93f2ea525272466585f5574cc2a49715e039a46ab94613345cc71451fc8e89314530cc111a26c49c89a6e5042baa29491272624ccac832d3103f9452b26096d15e5ed2b26639a2e28c6d92d2462a6618b28f65049b91d18e5d823c44d4723a4aca293f0c745c4689b1b6ab93b2825681764ed5748c9895f12e2a62652713b246a099915762c44c55d535f431d470b398e5786391e226a296e47c54c0d6518db2be1ec4d8b32a62568b88ba6622ea588f8fe3441865046891d5443383a95e4b4ba94509b28a288a92be5b98e1469d89995358c9f8b192b0fe6588d1130fe4ccad87b11731d27047d7131c30cdb2824ed3711927e23d234bc0de3445f8a34bc26cbd0ce22c55cad0fe52c6d86d1524cc9f856a2e25e939020608b74dc7315e2644989b0b620c658a326630c4b88111e44d07))
(k 6 24 0xa911728a8993f16e1529590b1161164f43124d43d9663a96911351445d752ca26e8e859a564c4a191f2320c29794f3044bccf0c125626c688b71414bc54a5a0a316e859121823f822cad2822dce30b726642cbb)))))
(br 96
(k 1 0 0x0)
(br 111
(br 133
(br 82
(br 99
(br 154
(k 7 20 0x51c930a659449cab24222c5d92b18609e978b18e650c50c9587b14e1168f89317e4347907936426c23d0723e2ac5f87b12e50c4994625e28c539430932fc95a060ee2924d828aea59c5689714e1cca185191e1ae23c5f86e22c3e89f514264478932841f44790714622c50cad2566441dd1f27a14b0cc3e91704a5089691f2fc20e198e62ed13)
(br 144
(k 7 18 0x59c8f92f42452d591534fca194912f2966d424d852862b2289030c66b88499e19e0c2a494b5f447c60d2d44c4245d57d45c23e6192d11e1864b8891462b45089ea124fcda83099a214a9a521172be33c9e93f524cc9b51424a46950949c1574f4c092d22633cacb122ea9f8a39615a48694313f1ae948a1afa40d95)
(k 8 22 0x9eaae44c154a10f20f244d2d30214e668850bb2fc25cc494624e514af8cd0f251c9f8d73644b40894b456a3e949072c25444a489a7a25ac48d912d5945954702ca5a15a94a7e23e624a393f22616430d294ac132c4942c282749b09b4b426cbb12657c958ab0a1a5a8f8a0afa10a8b8cf9774a4a916512b5050312b25a25e1261863b8f228c5f92b10a11e568a14a4ba887b12256a08478790bf4b414c30cd728a9e8618e64bc23cb394620e6781e5291f46c92b12f285270d70bf0ad49d29186544b4a3ea48b191302aa8222d2d1654fcaf8899ae334b092707555cc08abab20ea4989392f5248b89f92f28e5acbc8b2a928f97d127146112668bf4a44b49487b20617cb387325628ca193f11649c668f229249c44d3f2b2504c08cd6250d)))
(br 79
(k 8 24 0x3d8731ae0e64b4c493f26a11686a2621a3f8145131964e83e80c5351ccb11734f44782753d20e564a590321235c4185525ea382e8bb2b2286478734841749707712e1166288f10651828c6d4bb1544592126a4f4174a91629485145d13a4a44848f2141ccd90cb21a22c6b95905a2244d86510951c938730aa3c83f8bb29c434948b110a11c538891ae6684e835c712923c84e8d240c3990d11612622c9a94614632ca88530d244ca29031445083e9b221a668868cd1741fc49a420e63648f30c0f2226515434d4048949134842289099a23cad)
(br 84
(k 8 22 0x9a86523c9792b1324f41f4ab10d40c49c8513a2be45c132a293a136ab96511722c2ac8514326a26a14a762662769a8ce16319c2fc9d10a22ca192b19e4ed490f21615150904e9ae4bcc49652561062c9454f4434930bc95624cc098947c2ac3f8bb9761e42ac850ab15ca083190624cd48bba766ac4594321e96ae632231286a424a42fc3b89088f1452fc418a0a262426299622e8184d8c60ee4349309326444c4d86587640ccf0ab9ae40c418791261ec958349362748b03891e0ee659460be2769081aa7a35c518cd2ac9712711e24e86855ab62826b847a7a1325dc6513d25e8790728625e66855a3e4842fd2b08b2868486b8cb53c23c6588b0cb4ad3b0830bf13641c42932156479461361ae9daaea384b85d8ee2643d8cf013c8f44c9b0fe22c419491561162829f92d10a5189399a1f4d9)
(br 59
(k 8 26 0x44c1b2a286ca2622c9ea2e1e4a48d71963349f8a3242176588a712e6243148f051a525689488f2fc4a4209452262c43c8a495a2641e444c8b2825cc8f89b2760362c45f9490e6a283992e32c1945d45c4aca303ca2e4bcd9117334c3047a420f2948ba9621944bd4126a0ca208cd5bc4d42fc971164b445d732926244c8d91ae29c5193a0d714547c3e8a14d459d4119a485030308a0abe15c398668fe1d4c318a1861d4a30a32264c88b92909e5cc3a9270e61ec4589b1464e8074d719a3c8458cd28452c45d411134b44b56105332c45d4915f51455025c5f92b4b4508cb0e61942b8c21e44493f0d728a628cd0c323c3d87211e32d5712919a40ca714129227430d3509692b30c90a525d820d1333d0d)
(k 8 27 0x9721aa28a30ae58c1fca729661c52d470f228266861ab245c3352112b2429d83292135c1454ac94a7a47c2b4694c32860894a43d36a126ca849aea2fa348baab268435c8f94f19e2844daa615a428830ab2ec2a82c98a1862ac7348409c285214d4515030cf25a26c8193507329c2092b23e588948cf1460834a4570d240c588d710a3c84f4b092b2ac655290b2594ba94128a668478a30650ae0a26195f25a28c9fa8a8989685388311226c3d99a52489899141314505032b20c214ca30750ca1a4618aa1363142d8471421ec478990a60a45188314e25c184ab1120f889aae17d2522d9031e42acbb43423c6b87d27e2ac869031124a4428b112b2eca48a72748b)))))
(br 107
(br 42
(k 7 30 0x53893822d1329231426c8d0fa2050d0f64ecb381bd0d112978898e61744f8aa99a13641866a521e4504850cd29c25a4da420ba5096e18c368508632e227c289172521dc899530ca4d44289d31c2dc21a378bf21e57c4193a1dc948730c65743694b12e31c9087930c6585088d22e30d03)
(br 84
(k 8 23 0x4a56325a2fc6c87130e47ca08c193349c63894aba54c4b5030fa10611a13a818558da5f8a70458451f52112124c104cb09d06b22c3893628a97813a2295317ec0a7a9a8b083648f9164b4cc86d09d32c22d3b4d4af84593255d1305952f5144592d12d49c116a2a2628a8f8ab9834843e90a22e3c86393d3344ec9496521a624be89eaea21ac28898ab0d92263589e90724e9d95708b2268f88f8fa12697a6a13a23e4587d0c744c4d55d0ba3484a54527a6689789aa2e1169393b5046049989aa26574a991f0fa434cb13523e818a090a06918eb995f2d25f48698508617466a421263c8ca13645c9092725a242659754244344a4a0963524c083e86b20c3195311722c1052132a2522750906359c81822c6f25a264849210ae40cbf12144c2766252132cc5)
(br 129
(k 2 2 0x8f921)
(br 59
(k 7 31 0x43513044d0d28a49d7308ba6a4592d2524ec22c6f09355c1cd0f27444c5d10d1e44f96e13a3d86d0d910d2fc83049a1a3f84e9122846692109d28a15c9989f2ae20426d4125e5bcb292d0f642850845a1a584af93b13e26cab94b25e484c311e32c4b8c7)
(k 8 29 0x13d484a0886a5a6148928a60c289292e259c8b94910227c1a93504d94e4c89d2a644c4298e30c5a49783588a59c8388f14b2245ec97081514a9849c754f431824c752fc1d49e85d092544319432a63982e9420da29c638970721a43886311e1f42e86a0d2274c88930e629c9485b2864ec4087d14245831d2f2a21f4a992d23e4283a98109a9161ec3993a282449092a21f42e839ace50c4093d1964ec9992910a328328a288526a97886865174459512a64f8aa83d26a2e21a4854846695614226cc511a14144c22ca39574d4a7845a7a29c5585d04e86528a4ec5389f1324591349c9985fa522262747304e98624c2b89f1fc27c7d0751e44a49d84ea6a4084f91304d92d2743a85b13c2c93d17e4a44184f98a978458a713e6684d89f116524c291f27a4281a44985b2e24a49a9161fc278cd13627d21085284b7)))))
(br 102
(br 80
(k 5 21 0x558a309b27d650ba0958d65589f0c481859242156c290a24c168a09625f4868a706a234618a9)
(br 134
(k 7 22 0x2b91f14111645cbf09b4a434653a8a5d4127594692a45947109b2042a44093e0ea47cb994708b484c298b13f514c389b266364ba96e30c0e2b292923e558b28690de6b4289952aa25c3a89f22e624b889316e106948ab1863e81d4931e41a845)
(br 170
(k 5 13 0x15748424cc723e146a9842a7a242b7890a060d424240a122ac54945)
(k 8 27 0x750c32fc4715608998eb2895a760a190a13663aca2869d80e9650da6c883a2e2383b9025689495226645c9302829dace18e9e9294ac4d894a0e2be8988488520e604b98790a957c94b1627eba8a188555c0ee32a1e045504c588545c59493145276998d608d15a15aab8ab92610a8b8bf06b365452a628a6386a0a94ec6c98b22e2fc618b21650ab59c408892de54cb097d4ac215332263644999d614136498a190a1432b4c732a54c2c8353025cc6c90f1291d4ba91326615a8b90930a545790594890772a5291f41451522ad2b17d27e5194b08d45c5149312b25c3c8850a72242fa5698e15631c750aead2ca863a1e949852a28f8504c715420455a420ad29ea287715226c5188d11227cb993d126252ab826d4513e0a89484a28a1a839b0a1e4908552c414ea08b294f2c24cc9d94550c0bf28cab98b0ce2345393b5044fd3318eb39792a643c2c87d23e61503))))
(br 97
(br 98
(k 8 27 0x142869290de584a587111e1cc9080c24c8750824848b0e210d22d812de584ac87310d23c4b9461a41365f4aa92d124a292b0a2504498a30d21ccb109b13220c6312d40c22c4ec8f86945c8197d28a5942e84d0ca20c40c31126524514a111e1b46c90d204285090811f4162408690fa2fc8485d0ae194aa88f2ca5245197d1e428c8b8bf0c623c3486f14240c3c87d1064e851896a262846589b20e52c4792127c095a8289a2e2e25050d2ba524b092908f28c2087d24218cbb)
(br 154
(br 42
(k 7 20 0x2845445092d2c6998518e61172850d12931c40c6385305344c2f89f27426c26ca35241f49099109d2c420a3e1461d4570b7162ba844cbb09f28d070409623885b91320c2048189f22e65828cb111625c418c60f229644c185431ac508469072c46052108225251850a0611626cc708b47cad08322e1dc5883924240c328ad0e21e4bf)
(br 34
(k 7 26 0x43cbf2649e93b2dc398a29564b4368c70fa0fa5d8690bf04145c4993b12e51ca194f11e22e5b89b17641c9e84fa5e2264085598e14f2925f8bb0fa20c9793d4ac20d570bf32c52d0327423d2107d13a3c824240ac20e4d492925a654be9450a28da95836a065881dc8b0ea1c43389d07f064408730660b4968412060d2908a593d12d44cc706d0e422ca292d3024848188d2c4ad)
(br 26
(k 7 18 0x18e09d28a5d89e25c2563e9621263a83e882162358cb0b123c0ca4597e28a0da4587524218e2086913b40c4695a18e5143487d17625c6303593a164388389762844b8d927c27c2090318e58c1648b0ca1c43b85b96218e5086391e25ca30ad07d274639291e42049786717e1a458c508c725e5183f149106458970b11f4ab)
(k 8 30 0x61cba9670e620c4784593a4345b8bb1812ac1ad3d06b31c0da568ee18c4f84a4a31642fc6906d0f4274349b208297846b320d62489992f54431c45d4511f49ca8a2611f4ac8b86d21a50c3896f11e27c9e87325e16e638ab0459b24ec4991f20627c3989d28c032a28ab13e339320c7206519272c644c3390d37a50c4f8bb11a1b4209022c23c88988b8ab5cc7d0249562c49e8930ee17e4c88125e162898792421621b4a88792fa4348d077284274558990f223c4090731c22c3b84e98131cad10d206518aa94b2066043e95d26643c58887889a4e264ae94b45c13c230cb5bc3c951127116ab8a5a422ae568a1a5220655cc756475))))
(br 58
(k 7 19 0xad31c4587712f40c2ac4597e5e42b48b91e2068f8818b214145d5509d17e18e4c96e04c946969750d26045ba1a2762ac7d05698e1f4ae92b4a42b44a4b723455c9691f0fa25c5b90d32a4ec948c74844ec658a7a0647c5bd2d252588aa88484c95f4bca398e52c24d3d1092e290886a2e196818ad0812c4a1)
(br 144
(k 2 3 0x22e468b1)
(br 186
(k 6 21 0x574a48ad3025b4ac86927a0d41032b4848835946d0810b4d699508102a4e85d0f21f46543e94927a265330635545892d)
(br 88
(k 6 15 0x1292264bcca92731619950415a2e2069684b93328e26c4995911e49c8b862d290da4088a282af88ba7aa2879)
(br 150
(k 5 17 0x1b44e828c4c8bf13aa28250991b4b2ae21049e8b2847a7a5682285d0d4175410454a43c9ad)
(br 78
(k 7 22 0x17e8f8a325631c2fd292ae28a9e8298bf2566c8949424ec08a424b994b226024aa96d2c2a2baa62425608a8995723e52c978a114614216e8b88b1364689e9292fc32a2352b2aa5b4b4afaa2ae2256a89030c70958ca4342356920631c64595113204665590810b5450bf49c9ea82704099665c520610449d410869462fc20941256469ab2a2a48898c72562844a48b12b47c11aa2a5e2565f82793325686903614d6879)
(k 8 23 0x13d12b28c5d821a10647c8d45cbb2ba1fca493d0d621a5189592725e19c398970fe47c508329064ca8a14208b284bb1b40a31943585d5145d98e2828184bc9e88b14228c992ac264948248559322295d14229657c2c86d2ba5244b8aa5447d0128932843e8970d640c4f88494123e24c948a311e25c8b1561a8558518434af91645c479510ce4c8691942a8350ab40c4b97e18e29228c1dc1dd2b12947c5085091a524658d618e12b4ec0951f14249c8b10230895a06a288b926568818f230e097a1a5d8452122fd45127584478a312f31c558559320da9e9512061e555)))))))))
(br 132
(br 57
(k 8 25 0x30a22c16e4f85d92f2ae8b8104b754c18889ab2a285da7a14544c418d61e4ba88baaa2aa3a86504f84c9365b98a0831368b95627aae89e8da10616e9f8810ca50c9394613a538c484f8753145186d0f21f4479610ca29c4697d2ea90827ca195b29e1044519e32c538ab2a60c40b71ac8b4acae975035a8a4b4ba90249c1ad210f21d449ca32b44f43b9672aa1f43d88f0ad22c4987912d28c1545589b15a332a29852842b52105d2ecc709d12d2b4d1)
(br 104
(k 4 12 0x8f89d214be95d2ea48426cad10228c46855)
(br 52
(k 7 23 0x13a19436a53cb6a821748f8852c2654b298a57432a17e5485d15a31d71161114be83b89f15218a2e95325a2b4508932c2c28b885d2046745c51f57419459c899521b44783b98e54c408451424b56513b52d45062952938628b8a8a6542e9c130a5743692d0aaba8a19c12ba2768fab22ca3c80d655aca164a095916531c47863a4e28a8b8a14f431c958ea0ab21521)
(k 8 22 0x13aa284695223c4c8a112b2143a8a712b3143294f24e2ac4ac4ad652b211ca7a5e17653c2a88b18e54c3a87725a5844acc54a4ae83294f28aa5897aa21292a52112b5d41429588f06520c639550aa2aac2827c5490a96893835aaa2869589491e228948428c70854bd2b126c582fd5545c4a44a45f94f14e2dc9928e6844a51709fa264a53b12d43c16c518a190a614ce8d917e1dc898a12fa9581dc468822844786229617e9593d575450538b72648b8ad1d42043e82333a5e4c29272ba5542646b27a24e5488f5d42aa418a90ca6846388f15a9084c8a595254cae829c6528c5951311323c2a4bf2b25544a52d1291612a5213149b))))
(br 77
(br 137
(br 134
(k 7 18 0x1a4b68991463143644bd5724e065364a0a6aa295915722c4cd5512726a9685d9261524f97d08b13a25ca10bf0bb2ae5cd1718a1ec3c8a319e25c318aa48431c7514509955c2653f2d2106a08968992241d48d15745c45c3a89718e5089faee2d213e99a9e106264a28bb0a145d270d9171264cf06913a1e4c5153484b7)
(k 8 23 0x2668b855d3f17145d4510731c5157913350c11c18a7a2e2d6897b0a2aa4cca90a12caa987d11e5bc10217e22a7e2a6b793315220c55c8507d2661d4baa56282514c513f13f505074b42a211545102604b788b18e54c3e9431941414b4c71964ecb9831d454bc9982a9755f44589f2de4f445d430a91ec31c8ba56152a7896aa69a8409352f22a4b293b2b661cc799d2a222c9694f18e0ea2ca8386510645d3f0aba5aa989aa56b08a592d25e0d642933256688a98a0847aa69698725e1325089aa2e256428cc98a4cc2c4479752aa11c508c55142848b9a54fc4d53d1353452716d1592045c42a53f554555872a211ec293d2ea1942b2408ea155214c703aaa6214958652a26149e8c72c2c48ba8d22aabe8aa8518f623c509434d521))
(br 157
(k 7 26 0x539032e613d4d429d6528e5dc8b8791291d445c8550c4f4a491e146938978fa15b2e635b0a09aa8aa49421035142a9290ee344c294f0ea588c589ea4eaa88b8aaa7e6aca896314e4b49386b2064bd3329633a4d5211650aa95245cb1159214a584fa4e28d0712f0b128629c5493312e909732ca514be95516925ea08949216444bc650909521a48f2922742da90ab225a5d84c87b12e1524794628a8b894a1e146a5854d2140cc5)
(k 8 21 0x4bc3189f15252c9481cc7d1e454c548990c65148f08f4f40fa979064ac4bd730ad8aa5089a9072c45642a5450aa22c658d125620c4c84128c514ac818d4f4d41f57320e1429589f4cc152479412aa1d42a434475102674cb2fa62c23c9ea8a2aa4f81f54925e28c3a95531c1f52d256ba8554cb14228c63949089214c19294841dc968812da5541dd750752244c87d2d226a978a12ba26a94856d355644cc2a4bf32c29e5495b0aa2aa0f26c8c72dc2e82a9462ec968a71962cac58a15244fc2289f11655c564550ee32c50a8a4850d06f1322841dcb71762a6408b114e5fc6590710d22e958868e61764a5591072564f8a4929484c5)))
(br 95
(k 1 0 0x0)
(br 62
(k 7 25 0x6588924216c47817cb725c3187b2961212dc8b14557c4c82dd352844d4652a225a32d650a11524188f88f33c22cc70511172b286831d830ca5149592d28654c4788d15228a4b53b2969a850aca13e23ccf05557c284d91352769097605d9422a4478329162b222a6a25cb68891325958904fa1a4b44b9892b254432c8b8514d44484faaa2657508f2aa18e274bb28a5648504b96e24c7512115525aa9945132194c5)
(k 8 27 0x13b08b2844283596e1626882a8f6434198470b666c2748306f12e1322844347520c344b109d314a30959b24b4908820de25c3186510a2b42d87508e12e3b8831a428c4b87732c3444189f0d24bca29171b22648699e15a23cb49550ad224199570b713e24c509162142398e1020552a2508ba594228651450949e9210556249a83b92611c27c2e98a22411613c8308e32c49b3e22e31c4f89d2dc284498cb0f61c4638b70b6198af88223c6049d90728c224cf09aaaa16cb104b42e9551548394224c348638b66c976065a1a25c15c835c4839270a145c1065b8c51d42ecd10c6020906458ad1a22846287b2de4c8508ad12627d5f19e12e2b4c70811162644987b12e32c318d118e27c838de19e25c6292722e1ec418990f231c5b09f16e33c1549708b3143a8d12c573)))))))))
(br 139
(br 129
(br 144
(k 7 19 0x1994dc2bca195b4ec2a55519620c61cc30f254c628ac93b2042fa9d953332554ab94d2da458beac215e55455a6a13e152328bf186284529ae1121e4b696b15a638528a915e5ac568ab1332c497aea2c2554cc8ac94b0462c232a6e53452d332ae5b513)
(br 138
(k 7 20 0x55a5e1620ee22d3713e5cc838cb29228a4384bd7d26e8f8978f2292b695e12ea988f9332f651c5695b27623e9a94930c5557509d9564dc5148b12f20c0c87959c4ec6784dc9b2bc6192f0bf2ac2ad1f08d56430c8108126e1b42c9892ce47c839712c4cd066a5e6382344dc893343f8852de5641d8492ce2742e8791963144088718e30cd7)
(br 98
(k 4 7 0x9ba9a564619491132bc274bf)
(br 140
(k 7 22 0xb09130ad0ee13e8984f8ad15e1dcab93620cb58899960af44d3b0fa116b3866a3e2822fcab19ea28a289f56435c2a48d15aa58a0959226204558ea13e2ac678350fa11a579622b24382bc2bc6689f162ba94934a55cb893b30a9996311631cc3)
(br 164
(k 6 23 0x8709d2fc878a915a15a50a6a14530c8b03ba66578638f20d6d3861ac64fc4d4aca7615a238890ba18e58ccd2ce26a514b5a5e156428668a55b430d1f)
(br 154
(k 8 23 0x26c4dc284cb56c5596232e438830a5a765e50706b5542c57314550c8f81184f35c1265e4af14b30cb098113625c3089909d2a435d550460e4ab8ad937136528a59561ae6397e2962948f8ab15e1569b87d13e50c9d8ca1865545f8af27e47c329992ea5e431d6316352c7908fa8a50d2f13315e0334cccb15f60cd598715b47c2752f0ad1965153f06b58c02ba666593a1022bd5b30e4bcc30baab658c8b0ad8ca26d6f0c0a9a554508ad14a2fcac95b28a16c45ad61631ac1849b31c50d3b1450a1282639592c65554b0af2c266c9d96f4dd13)
(k 8 23 0x17327666c669972de54c638ab316164555071ae29425e559612a635c4ec9d50c2fd671161551ae2aa35ca299b0a61fc5485d2fc8b1455ec838d10ee1520852aa4095d3342fcd697535c152a28d256468936116136b198d2a6534ae84dade9d86b85927652a6e1371aea28a52a62aa35c4d8499165f88118e33c43ab615627497a961ae08d60caf13629426c4b2a62accb0578ab29609b44d750c29988119621cb195311631c83059d335d4528a11ae56c2ad5509b4ecc38c72c622cc3)))))))
(br 137
(br 101
(br 134
(k 7 24 0x1853025c4508deae65bcbe8a0a96296c389998a296b49ab057a66a6850545424142af9730a952cb487517eba852d352c257ccc975286424b4aee624534282a2ac29f8a1ab22d235684aa617e30c549415542eaa699d30e5acc49532b251557068a7e4d51f14514b57caa969312564b695728654d27)
(br 143
(k 3 4 0xca5a4a5921)
(k 8 28 0x13d10e296514be9592e24596b2be50c5794d17e0b3a56a999b2ee564258a0abe50c59c47ac21bc5154d2ec59d830af33c5853f0af29a9d86b126614b7811ea0ac213f65d5f1455f4b38a2a9614b1956f0b3aded593b0cbabe958a296160c1aeaf94129a52d3d4d454c65c52d454acb593b0b8a82b094327e4f44994d11e8485f9351024fc3598d2de24ca590927a5349d9835541025d9892e21acc189329aab8a59612ae35c358933065ccb59432ee28abe87527e624b89852de4ec9e94d46426c23cc513b0bf23ca50a50ad54c6891950c4fc2a481554565270815f45853548430c13a9a93e19930d4513d5541424fa9a13e31ea2a8228a2585f84ea8a4989da4209f5bcb9879232504258932765481f48f1bc2b4730a0a8a6884d8970fa35c505450de484479021412765bc4ba8a5cd3f0b10ad274578a51810ee24d5f0de26c13a548af15a1ac971754645054515f23c2c4568a952c344bf58533)))
(br 97
(br 134
(k 6 20 0x28a1735b4b08b6aaaa697713359c5f866abe142a58aab0e18152c8f89322c84897ab21452bcb696149c49d5312f14b4d4d913350c17eac89b29a56d690368a28ee578c710261c4589b2965a541)
(k 8 24 0x6c89991e484c0973055c81504b78752664849e94224c12b514a10fa484284750bb5543c8529322b42dc9331c2049396f242628b9a6a1b2b085f8bb27454c2054515a4f45288f2c25bc848772aa4cc9aa761764ec9988115a2751f15e29611a50cad16e1f422c8f05557c2b4830ee2ae2d82a99a1426c86c97e0b106cb089b0fa16e4e97625c0d6408832661dc3684591e54cb78bb0ae2fc470ab97622c6c85705725c4c8bf1741b24794a1b2424b09532ae1352852725e6144b83e94a25e4995523263822c772bc4ec97955266294848958812749087915e5bcc55ec6f447c498771762fc6b88f5144387915e19a2ec4d8691061045789d17e1e4a50fa1a7514810a511e4c84c87d1022345b8ba30a8c82745f9531264582398e23c2e91f0ee2bc750b715e2948f98a3284e899ae6484ac95525e50c569532de55c2bd3b29612c4d8a114b31c49c8f0a114b55c579762762bc424810f22d8284bb1dc9f))
(br 93
(br 108
(k 6 22 0x2a84594a43419907284638650772bc3686910e0832bca91120da4784588335a6344793d34a62449887214515851450af2a4bf2b214a24c4795920e2fcc5050ae2584408a91f41f519)
(br 196
(k 5 10 0x242429412ea14b4dcc51274d48f815c8f2bc5050d09daaa47d09)
(k 8 25 0x116be8c395f09d957505b51265f5450592944bcc72a623c282ab9532d25843292b434514dab0226643457ab228a9e85f8a0a6659c6288b1524ec8393d5541554ecc39772a624caf99d2deda89dafa5649e90d2ea58c998a54dc282aba4e18a908514162a29556045153b29649c90b6a5653510910d1ac4dd350af554548b12428f81a43149d26cb18a093b1cc4ec6508763c33820a120aa49c84aaa1454647d1455d424d0d04933249c1a8cc90a5345486926e5a43e90928421aa28a947c215211832569a90216f47cba832b02302b392b17d28aaf8be9692124dcaf977256b192710952c4d5ab08515e9e8605835842bc95927296ce8bb8a695f4bd5709aa6e9089a86910d55c8108128aa984f4af46433249c5510267452c332a62ead59693521ac5552f145464b68aba7a4d495937212a088493720e4ac8c8a092b2de5c56109d29650d3d12f55c6f5332422569a89b82aa8a294734ed9f)))
(br 77
(k 8 26 0x5513517308e49c4b921554154a10a120cb713528abc89da8608533ca913323c5558504b942ba82dd551423a861d4526e13a4dd733025bc8489da326283a84dc6688b2dcac9532125bcb496329649c958c55cd0d04cca92124849a97d2d26143b9614ec4e90d19406f2742396e3144188b10a2a4a5886ac25bd8f04fa8a2dca195a137282a28a2a1221a9582a50d12614c6794526e9a919135484274275351a23a813e9aa1a938678a28fa428505374f42744f87527a2a49088528449c9088b3142c4a088d31e49cb195b23caf06795a4344e8971622e65494a12f0ea16e9a8855cc9586520e2945698e0a5152868c52fc276b7823d214f4a194b2fa4ac4ad452aa2b254d270b713a9984bd4d29629a959612862fc93a1a21227cb493d24e344314a9116334ba88514a31ca295350557)
(k 8 26 0x908ad93703ba6e2c48b30e2a4688359122aaab85483e20c0d6a29612a64849a95a5b88f8b61526382dcc72842242343e8d633c369331a21c44184b20e17c2d89d10a0e656877152314970b70c589fa6e4585b5ccab8a2a5e4f814c9f29447cb094513e1d42a4850ae35c4e89a916284868971621b2a0852aae14a63a9609d2dc3a8831121c4468cd10a344368c714a14a12d4b0a52644784595a5f8a685cd3713d224908ad2865ac8c846a3e314a28a296255c8b0b14cc1ac4688b56c3449d06b4bc1ac8699e15a4795e13a2944dd41119514aa9351375849e89aa0e3444cc33d8523e4d43a8a510e25c5b95a116508579552244d4408b71dc4cca284ba5e2c29b96928612e84921145194ab85094a1bc730a913e3169f89d0e64784dcaf16e4fc27c8f35c26e15e97a8a4f4908bda6a35c2dc9d61d3b)))))
(br 101
(br 157
(k 8 23 0x4d4a99554fca2890a324543985295a2eca081523b86d1769988b24247c5cc732c4295670b9a662acaf12150c26d2b13f12154ca090e0559625785daa650d270588af15a9a8c514a5348c9150ba0a515a56cb48732a622dbd1e49087730c2e65146b90f1422e65a4878d710e46450ade4ac9082149f2ac54b7a296a99434f423c13a568a19532c45d8458ca238378ce08e21840a1e4fc578971412aca59730b490e2c4931534f4644b39592e624c618a2a3252d8b11526a2bd2109ea9262c79033986274a591f0bb4ad6f61c534679411072ec498909452962951f0a549c208514c31ac49d550c51e509)
(br 153
(k 8 28 0xb59591dc939832a6224508bb09624c338ad1562a443c869670ea5cc508ab24e5284e93e17e688810af041a4e4e8618a109e5254526c27413a4f94a2a44b88552c24e5286189f2bc4094d07a14c4d90d1e424e4784f9270b1514b986f59ca18b99a2284a6a7a0b119c30c791742045889e8791422c43a85893e578448fa2344f54b1ac5d4618618bea5257a420bb9451ac2750f232554a08754f4be9290ab356214de88d52c4d50d0af2941e44f8a531459d211ab2045f490aa627a484c30af2845043588d1121cc508ba6b82c4a095e524258732a604f942b69772324a4ac94114a6b83c9261d53f)
(br 149
(k 7 21 0x15352c9a8629862c42d24e99929a5f441843b0e5d42e85da1a1628a90f0c34642c5270835054504b8a515e2c5452fc54c76cc34f414a5148708613d274509762ea294ab15228a5789e8e627a618a28c5104504294c32fc52d194242846296f2865f486ae62ba4f44090d0d22345897528e454a494d1614d479)
(br 161
(k 8 38 0xad4d4cf8a1176534c58690ea314a98a51362144d53d2aa27a1454d4871624f8618822ac27d971290e4515152e628a8c8589521629f85d2822526b84a5351523c80d66193522c6ba3e2b226aa2902054a7aa290f2ea554a597322a5056d0b0953102ac93d1562149f89e9522ec2c4af48451494a1a14a3148695d2aa5d435890a7a47c8ca122fa424d10b10e6574162aa8c5204218d90872bc4296719e1365d8848f22aa28a4f915232be84a56143426c438ba2965488a8b115659d7316d0cf58419e529730da204558a90babe8a9a2a2ec8ca421552a422a4fab24853d15534527)
(k 7 19 0x14a619352ea59c2c42b48d0bf295450a91566b8a6aa6212b08ae9354fc5655509d46460c5254528220c8c9752aa55d3d18309eb0684a422aa59c6b8a55b454c9aa0e26a21a6b8853165848c8c52a630ab6ae60ce2b41e4c50c311e5885149494154ca909f26c5f84e95618628e15c5693a314529a321c27c3c8ad14a6c82b8c3906428948c52aa848c59764fc5cca08c62a61e4cf49c17e4590927e4646b8558bf15a54854a1a3451f)))))
(br 97
(br 149
(br 157
(k 5 13 0x16325e2c5450ea1429a883ace136528af0bb12e3b8be94d26a8f89788713e43cc51450f23347d)
(br 42
(k 7 25 0x30a16252c5f82959147c9785c55729254d7511f4342fcd912f31ca0a8a0752849a98f17e2b42850d0a12744d8a1894a8aab8c0a1e302b985f9b26242b519145454b08b99331622fca2a8217e27439a92b185686918e1369a8f20439065243e8ee1e4268ad12e3344e95e2960c4b98d916e4544184d57511a979070f22bc9f1450af504a48cd49c1714bcc38bf0ad176295910d213e6c94121ea2852a1a5cc274750ad624c0894ac246509)
(k 8 31 0x252434ba96f28e364b493d2ba504938274568692c26644c8b712e2ac4a4bf21ea289794228a58850aea28aa481089d4641292fd45142848084a498aa0886a4e00e6693d13d2823a86693d21a0f46c91f13a2c45f94a23e252848f2d384e95e0075f4c487927a57c57a2a2c6302869294d41424e92f1b25244d8a2a7a28a8a86c8ea27ad385588f90e20c3645593218c268772661c44b89b0992bcbf097a8a3e84f8f21762dc8108aa3e2bc47c772c426c5099a29215ea295a11f4bc588cd24e12e5f94a1d85794b0cd4345085096255c174a0a9213558d2f0b121a628a08810ca1f4468772c2314c090d15e54d4d1614644d4a68f20cd31d3d09d0c5434409a52ae6144f4c723284810d2727c624b491947d73)))
(br 95
(k 3 4 0x358af06b1e42bd0d)
(br 59
(k 6 19 0x58c908990da4d55b0508cd12e4088f4cc2b8af06b04761c57a3e27c4cc7306b43447c2bd335cc2bc9aa5214d0e62c4b895d2ae424a086727a4d49096112ead916173294d72be09b4ccb085721a4a44c89f08f2954b)
(k 8 28 0x8e2c4508732f627c25d07081334284591072ecc0856c16c589164d88f14a2b422ccd13e1ae15a45942156b386b9262ec15640a0e2e63984da129d8998a111e22cd903fa66334aa90927a46493945116484630cd0fe15a4e94511623c628999763685d90720c28422cab09f26c5d9571622b54b0c52f616c4fa52156578c70454812ac4f44f45d19a5142a9423144b86c8a12944f4b104790928a29466942568baa321422a628e509352c49987f0472ec2ecc70ca1425285089d2ac4d46326c4a4999352768385d82ec8113a188bd95a14a0287312135c4b81890622c9312f19a4854908b04d8ba41cbb19a2642049d0fe116498839b2156418a2a1225e628669072941b2348931e40f24a49a941142528d935c9f10719f22c4e841a8a57a860ca2dc5885314241c639351734cc5785093a26656a3e2ea035ae65091f09b3345ccd911a24c0cb942a49365648f8d92ec234af50cc28e092f35d0d))))
(br 107
(k 1 0 0x0)
(br 153
(k 7 24 0xaf07d49c1549e83f2a62c60e61242fd0d2bc4f8578d223ede857aea0d63e85785297ea493b51428a5885497eae8358b12b62fc2fc58aba55c9b15504e8de2ac2bc55aba5f94331e27c9da4e0d62fc8687d2966c89388393a409760670ee9382a94a2644785293e1b4548971741565796f2a64dc8f86b4842bca299a6ac3c93f)
(br 82
(k 7 26 0x4aca0a764a486897aae4d4274b12da2bc9f826c13a58c578853062acbb0872a48305da5e59cc18e62a65884f87315e3649e8830b22a44ba8695855ab62b6498b189327a9b88f5143c8b18a0aa65f84288b3341f43bab25cc0e62922a9352c6958ad2b6364b995925223d2705f8959b25d8cd12e2b42f88f13631921)
(k 8 23 0x4f49d858ccd29a2a68a93d2522fa534ca93d20c2fa8f92950c4fa8a2922869dae62863a8a2a4e0734ec3190d50449c2bd4119a28a6c82ea922fa8aaea2762e6398bf25e50d3514b2825248f8a110a1ac424c505fac6425450ab29a27cd9833143364c189b29255d2f1691b2624b095d29a454a08c517e55ca4aa63024dc939532c423c509672324bc23c9d2c611e5782bd432b25546b12b1f450d2126a10e26c772962aa4d40b1515631561944288f08b454af2a64f426d214dc1dc21c8f1b452c9a8b49628389787d26a21c9088b1562422748f10a49844a3e12662c9e95d30a21cb190714210e4292142421ca586324224cc54ecbb))))))))
(br 160
(k 8 38 0x1621435c49b17625a868a196d08559c8709362c2b4cd04d8ee2c4428ad1523445196b2bc514a89695f44fcd90a90d1234ad93d2862c45692d2aa9a828c6b07b24d0344c0d659caa94333d3b05d8a915e56466a1a1ec9d8ad27a5289d1562aa539494bc478bf1ae32c619532560ada1a20c5d96f17331c568a711e679952c24f4a995d1534ac314c3050a5655862a8609f44cb38ad17e5849e8ab2a650c958cb32a9697511655509025a59ccd82d89b5ccbd8ad1b22ee81a264ecc595b2924a52f18a29c4799e22c9f8cb2a64ac61a9e55c50c6692b51c04f8a918a579992aaa297515a898d910a15ab38a29a21a2a894314255c9d95d2b622c9f9492a640d37062a26524a992b276938b394925634481a3252c31533)
(br 148
(br 131
(k 7 22 0x4d42ec968ab19625a9384daa6186a1884a7e2869089b90f4cc2a6848fe13b32cd719a4649f2c613b2943e94327e48433695a12242a989da6626a4cd270a994a6b8cd2a426eac9530f20d730c5295326e9093f21258c30d2b09f50c668aa0a7a424b4b29692ba424c30f658ca988526e6145f93f24e33c6698e0528ad12b28cac94f19a6198e214658a717e2bc468b110e51c9d9331d426654cbb8572c61eca694732c17684a5625627cc319e2fcc5)
(br 143
(br 101
(k 7 18 0x2b415ca516214f4ecb387d0a50fa51d4b0de2b4a9149464116a793530c2948917e09d1462c42892122c428971763564ec485092c65285294e2a52b1211214244491933c53ca288925a4648787b2969382c4c32b24d46793f25a2242996317e12722c83146464af06524246457857a5630cab14717e2a69594924e5dc6795926a50d0d)
(br 134
(k 7 23 0x2d261a561769695d27e0c09860fcc79530ceb19372ae29c4996b28ea584acc314a24c650ada5e0c351d6916b50c50d6d19e2dc2dd4f2ae4fc9b92d12653509112061a8e5756912658cab94927e4b49b8cf2bc2fa619534d460d592ee2ca938d7)
(k 8 31 0xaf2424242bc25e2948c99533629c5b94b3b65fcab2ca54d4508b4843c825cab2ae2dc22d472f62bc90a12154d38a3912152a78458af1dc21c9094711a1ec5b9a710a154810a2953294c70af16527645845962424cd4ac2129092649c6b84b5350ad0a2a9e1f4a68810de1fc2846b1546dd6508a0be3a850ad214c6692f14f52c54c9a81daca41a560551622045186b4ad190638f2284b39852764d4588a325e528438ca35c51c8f0af26a5f8116b69bd26a52985332524ae8bf0aa234368812fa42496a420a514623ca489913a4643296522c5f98a2ca2944bd450908b70ca45a762764845b95e2424ed490c74642569da6a5dc968ee014d60ca9a8a106b39161e4a48aa1146692f17e1163b8750a99655154b4ac90822c5717628c388ad0fe18c938d711e2fc31c7729422d69232194124af25ad39861435953f)))
(k 7 23 0x2ce4accb26e29c5f83e95215d2ec4acc30ce1cc499362b249d0d1590c22ec9da6626618622ccb33a25649d6b302284ab83caa65659907713330c4f53b256b1822d3b18658c86b0e13b25e528869864f49b9274b40aa30cae8ad14e13e5187912e2fcab86299658d2b25a24d090bb2120c654897ace1fc679473061ac538bf2b6134b18459424344992d24e438658a49522dcd719a09b1321745194f2be334a1212214c7)))
(br 85
(k 5 19 0x58a2a4ec4b9552b234435a0612122a4ed0312e2dc9a93f13e5792d0a64f48c95b2124dc4d927)
(k 8 30 0x21a28cafaf64b4b594b18e05b52caa9752ca57cb996728a1eccd27a276314a98b118e8a8812324dc87890a1226cad92704f145344dd9ab30a4dc9e8c515e47cc596708111214a15c3689f2f25c52d15e2c45c451452a5a5497611f126365095ec26c5da2a15e8c82a40ca4d95e47c6ca8a1042a8b118e2d6569bb1516acc482bd1556420ca54d417616d2d0d64244d56f0d15b454d3d3165f43291956c3441953710226a5b84396256c2a49b0e6224628f609b9361e4a18d929a1ac4396721225caf14621e498364550f25d4939352dc2ed1f15556c5152d07b5ac1065d94a31c6449a83ea9a50c529c108d47c26d2d065344c68a32aa548a68610f26243a8579b22da968a522415e4d98a2ea0ea578bb4550d06b03ba1a0ee5488a92e14a398b993e336e38194a931c9b04b59cc5a7e0f62b44b8a340c17c1125186892640d450931dcb78549361764f8a2a6e4649e9774ed13))))))
(br 76
(k 1 0 0x0)
(br 107
(k 1 0 0x0)
(br 87
(k 1 0 0x0)
(br 132
(k 1 0 0x0)
(br 138
(k 1 0 0x0)
(br 102
(k 1 0 0x0)
(br 135
(k 1 0 0x0)
(br 113
(br 108
(br 131
(k 8 24 0xa62824cc2e94a124584870a526c3e91b09394a9686252d1542542749694a46ca098606f2b5b1081a82ce84cd4124612a96aea29e2545d8ad2da4f4538c34844ec9fa2e2822b47517557425427cc31c44842a9172964fd4d0565272964dd3d0e2294979032ea42c8b9492364843a87d1941fc30c630c3194408528de27a50891b0a6549d8bd07f154468a316e5544d8468923123e8a7a9a1c48ba3a17626610e3790b44c5288da7e5944d897a4e14f4747d13b57485)
(br 91
(k 8 30 0x2261174748724e28249c4399d117474a1845ca090e2be8e8a346c44c57d334fc6bd4d11325e4acb094d24e5cd21514b6825e3994f44ca18a7a4e4fca0a7a07d0de28c3090a2aca185689d1464388ba4e5b46505d0fa234e291d27e5350d12f10e2c242845286714ce98929aaa81f51d22e49d232ba29c49d0b0aaa3a6544f80c25e93d36219ca6881142234568ab0f28ea66266988c08de10a51839a8211a29e5e97625c46d27216266ae8a707d24e5749884528229c378ad1949b14529a2b52d0af85390e9795706a18ca6a6a0a113a8d82e97625c45d2b25a20445d0b2460fe53ce288f13a0d42888110e154d898949caa98628609b21c49d1326e4c451a3642c9695526a53565)
(k 8 35 0xa289511b25a51c5593b3125acab9032b2584a289d1274bca511b32caa856a6a2a43381fc4e88d95a19646d0307919c9b94b1764397e57446c9b09b10321c6104a82fc873120fe52a361d49a88d8de14e47871226938cb2d65747b052a2e44c8b0a1a2e484baa6612f2fc8691d2162acae93310e50c4594614a14a9993514e1ec968a326e2542ad271364b84b8bd0f63e86592121413b4f4cb11717697839a56504a894b1174843d87d11e48c859372ca574aa90d26a4b45193e22e1f54d0528bb4bc4d449a2657427d3312f52c3d8a709f26c48499a4622e4588ea5a14a49d0b1551f445c4bd0b0ae24cab92d0f640c3189790ea288ea9a24652c45caa94f2e258453c8b9612924ccd2aea52c2c293a8228a214a9042a3a45d8921a2a249c498a74c449c714bc32a5fd1d246908bf13328c4c48b94542c40c938ea10e2a51346cc709511e31c459132b24f4ae94b1765d43894d12e27c999370cb484c3)))
(br 129
(br 84
(k 8 20 0x4bcc70cf28d412422aa2423ea0e28a9996b11b4c44f8a091612a24e21c9b18e2f49f89f19e1369894e13131c8389f2145f829c9aa4e568839961965540830e22149f32c5989512e31ca53125845692745c2428b93f05532c8ca9a14d29e8392f24e284b68b682fa42714ce98929aaa852ad22142a2a0a362b45f88b0cb2828b81f5174c445d190cf59411732c3095712a24c9d86325c438c710a4cc22e468931061ec428870e62749b8c727c32c8b51513)
(k 8 26 0x25a8389b04b41988329e9790721612f21d3b1565383c99e938439161c42ec4d84a94e33c970a713a3485189b2144c44849b45c33c8b9962761c45591922e28c41c852942948389d0a528c9f08504d93a2950719e898528a32fc25e2151d09394e10a688bd29a5042949d14321c67a362368c8a7a2615a998a288e94a30893aba10b49caa94523644c1ed1d4842b428642c8c95928a2ec8990a90a2e0bd44c8e8afa5a8385183a93a3698e1131a224c2953331c5993f23632cae86899e514588450a329c28c6128210a2949d10b1261844286319627c6d9361752b51709d2fc1469688725c458e625a214214b326a44c7d))
(br 99
(br 141
(k 8 25 0x53424c45ca909d0da508979331a251c8b90a29a448898baa2893aba1d424c5094d2925055509b14a5e82dd4509b5543f8a72ba3128b9192862a29787521648cc29574842f415528a1bcb396111e5fcc496b126c08a312e9094914a49c5990a2b436a3a15724c484a130c53c8c8a30ea2fc4c52322629c6194159415a2144eabe15f29e3ca4e14a168af8c369c57c6b0c325e288a287110ab8883b2a11e90847a6210aa689099e2625e849c99983214678a71b630d1d14d08b14a4294614b2b4978bd1462ecaa8da15a5f8aa8458f21364294505550430d4d25e10a48ca507b1862f51d21c14ec492f28a674a09331335d4a68ad2a52d)
(k 8 26 0x54850854aae5b94b25a16e8584eb2a22c4b89196608745d430872fc3a8a710b2b448d6512d4744b4c307b15a2a4b294a16e44ca302752f0da30d2d12d2660ea9a8f2604b483caca5646755d1466546789795244d0716515245c308752265e89f93724615547426c4e88b2d68994b2a24649b9232145555708749c2281bd431d463c6755529a1e44e8a72ae4c52f05baaec2842a5a13649c3e89325e9a82154325e858a189aa9a142aa9861122aa4d44d4c32845d96d0f62f46042f4854741f5570ad1d4274a70b71e426a48c67a9e968998bd07d27c678ad2a45749993d17a5449f92f23a52c3ea4e8385b9070c24bc548a70fa1269a85e88b0fa4d49b23a3280aa21449a2e22c53aae2fc9b94b14d5cc8e87b25aa288391328d21))
(k 7 23 0x93825479152274c4a5a434519511965544d852a3a5749084da9a1969f8529422f426c8509515528a5f49195d2825242a8951624d84289b57c4ec509862a45f8a545c2a4908cb1428985453b24e4742544e8a130c484652ca23a29ca508557507))))
(k 1 0 0x0))))))))))))
(br 129
(br 113
(br 101
(br 132
(br 103
(k 7 22 0x2160611f4128810fe194b284086a1b40be3088a41c45c850228c25089294e28c0d23087f1461dc4f832aa20cab282512541c8b85190a4895203e8aa214148411461143886514254965054aa2128988652a24ac3b8a71062f851a16558a895a20e3a83e90b0e646c459171065749091d3141fc87)
(k 8 26 0x5aca092e0772ac6c93e0db47c9692507e144379670ee474458972fc1462b45f86314a8f8518961eca281dc9f474b385289f92d2a2ac94141c504db23628241d1357c394731070a3176184728a108394655a3e5149890e15623e2acbf42c42c75028c2f945242a89561460c2838772422724b44a97e4c48d95217ea18751422be568730aa96512a2fc31a3e44c870a959c7288f976a6885854a0e53892892a162825dce29b532a1d4428e524a8f87309f21c53d2d1134cc6293123648483a6e1b644c9b01524ba7e5587b2824849993715a12525c439371fca293125a3644594317642c53aa612114a629430c542c39889936077314412ce13c37844cc51455e44197620427c6294109f2acaa92d0de4a8244971523c850cd92b42a412aa69b25f8be85498a4b4a687915a2446c86294a2684b85f94a12c318ab0ca1dc4085290a12e3c8c21b2194a70d92424e44d90e06f2ec438631562b4858ea39517))
(br 137
(br 114
(k 4 7 0x8d13345c2fca926a2845187b)
(br 154
(k 6 27 0x23626633d072f60daa785f262284348a09332f65351f02099e5ec988b129a144318691422545b17622c1b4bf2ea28e22d450bf4840fa5fa6e19e978678e626ca910e10e13692946242378d9)
(br 108
(k 5 20 0x4951f18a2fc2353f45c1f8510ea12c9786310e28cb295512f54421d0712526c21c7b)
(br 93
(k 5 13 0x2fc22c9f484959392a217e9f8838bf4bc41d5f0bf11a4851f11f242628a888d18a3d883845c912fca9)
(k 8 29 0x9709533c408792aa2243a877162494910e627225c9b85f2621dc9290a2fc1565b48f86511a254428b6a723e836c970f62f85943c8950be0b47d14c2c25ed252da114328810f23084b94a4bc2ad070530fa5ecaf88111a5a433c9f93125e45ca2a4a4f848b02156ba86794619e4c4535392ca4dc8382d0f62c4258bd0a218c978e613e58433d31544a911d21c266488a3a8a45d190cf08f8fa5d4518612a633c399452a43b84b97e13e9b8489251bc30639a2e22443a4209299e0fa838712ea5141f5170da4bc4291907b1cc3289514228ca907d1e427c690de62827e3e9071021ec3985b1461842f9524748c84fa4246ca8841c9f24427c1f08a0fc278d10de4d85142fca695f136589412ca28c4695117751ca986106113e4b85f9b6144a905349f0a2548ce1372a4850e61b40a311c9f0c62542785f8ce294448612a64887507e2d23d8770de21c8b)))))
(br 103
(k 6 29 0x552ae46c8ba8a28a9c94116728e9696d08d57462c4d1515545451902a97a8e8928c224ac285891231236898aca254911651a43446508a1d421c5490a1e462935)
(br 142
(k 8 25 0x4a8464650bb25447cd12441c4a52664944fd4511925a8b821cbb2342869c92f1a42eca78a39164cc9287b28a36c5585d92e45c4904b4a89228384894e3093518a13e4d8978a511721c5592528a42845ca79352ec628bf1569087d14517528a8b85f97927eaa8bc94e5942284bd432942b453a0e0ab1fc5390749451c22cbf4d445cc512507d27c9b08b896999b207d14222d4f26a4c4bc94b23661c4a8a50e2234a391f23214e5d8bf11945c51848a6612e629ca15a4bc6d85f9ca2c46289b0c61ec73)
(k 8 28 0xbf4648d88b10e2ec6c88528e137232bb8a110a2ec4b87b1b627ca796710e55ca388b1371524e49698b0be54455d4f0ab25c5d8a7a8e14a4385291617e72a3e0872fc19d0b12e18c45a3614d36d330bd11468a620e5294730a7a6e25ca38871769082a492a6227c8587295651c9094e26c17950d252160392a42945494311b42c229b20912a53908709e1e4851391d53109293eaf8514a9554628152588891062ad452ce5544e46f0c22144a88726c0f2988549b23144a92e0d95144c4bb2865749989527219cb386d5045541dc488a72da2fca2897236548d94845044394925e14f49429c859629895f12a2243aa5a18a1522c42a491295190bf1b22de2864f91f25e2fd252921d42a5552665d42a4c512ea6850c4b519294244a910e3149c9ca8b907)))))
(br 131
(br 132
(br 142
(k 7 23 0x4ec5584d102569650ee1f425c9112a15a4f89b16533c2acc52c229c294c71ca1b61b64a96b12e2944f8810db28414a6d89a25a1c84fa760c2b68c691a36421d471591434e43396f13b49c4faa22b28b88b89daa2584c504a90e4fc9392d1424d9760db276a88912ce52c508e52e4234684d11722be638d915a92921)
(br 146
(k 7 18 0x15918a5296b2c215f56449cd11365d85195a48415a5e4a318a4fcb7aa61f41f454cc52e411abd97929c2949312110e24c628a733c1f436cc513e242ac85d89a0f66384f84989f314cf07b20c5689094e1943143907112d5e43f92719e57ca5959244174810852424e82949d953314438392aa244bc8a713ac895210e484d9)
(k 8 29 0x43a728f8c711aae9550a0a4e17b2ad1f2aa2822854311a29a49d3b0ab4fc4d9760db1ec5c8ab29c5351309ca3e4989399e276276af92709a5e4ad0b294a6289c89c9763144693e276b584392727e6c85d5272caa9828d391365b4b289511a2e48994d51c4ed3717b113136aaa6627229c6c8870f2294ae8cf1722b49b89c98e8b858468aca4dc5083f8636145c88f94a10a8b88d18a4e8554a38db2ec678a197531c19551143214c497b0ad98e9b8a88aa97115a54d432ac628b914349d2106355314e33c1753b1472d654c5389b2769988ba7e1224a89ca3e5345448b8392764cca191b2c2a0aaa6846149d11b1c4255270ca294bc9521a2284ba9552660831429389386d9a2439332ecb59210a531c50ccd94e1b64d89309b2ca5b4afa8e11f51cb927633c1563a95512a51c9096b09a5681fc870ad4844a85d93a8b8c089d14a684208a70e2254a0952968e5)))
(br 137
(k 8 27 0x1264e40c2518299526788b92e1dcaf93f1b612e45cab0971b62729f97624225e8b9352f228caf8a12de33c870a8af25546296d2be4f848aca12113a1ac388ab2b4488870ab2f44d8b118a61c2ac972f25ac8b8de282484999b22a28c84fd3339418e6c921099af60ea9a837abeaa84cc6b1cc57c231392c42b25884b9362f4c51952b431c2c4c529427c555212723145293f08733c4e8d90d42c459172928484d91694e4645251ca8e84b8b193f1123144684b1b64f83690e1522e855b0e46c36c7b0638ab4e5810c71624e82aca921425c639410ba254628a510a1442c8911122e4b6aa22a2b289323a23a4cce503b85498e2049f09e1bc8e88710a4d91903b95229e43863a2e1bc8e89327254ca383f09e908d91f41649c87d24e0c7544bb142214d1)
(br 142
(k 8 29 0x1a20c724458a5a4d4ba8368a72aa1845297526a518c52c24944940e2518afa4a50ca79851364889f09129c3444896105227c3487308e31c2a8bd0c2368a118a9c868852a5a568488a7a9a584928c76544b42a92515a4d5790c70e24956b0911361e56909b2722282ed3548419c3892518a1b517049cad1465289795f494d904e4872ec908db25a33c22e6c92131c939192a228c850a318e0a73652512a4d429443a5a4842449296714253c9b14f21428cc50439a255897a2e378b09210ba544539351b6294928339622544b8871a21c4628ab1f414e4b8429222ec3889330e51c4f8589b228ce5)
(br 147
(br 109
(k 7 26 0x284a328653c2747b11a47ca685d0e22b4245650a71b4244529a21e48c850a4230258463937232484af91f1d42446791f2541465c90a0a14d4a90592423444b88f98e29c4da4a0a326cc51210a90a91fc9b3426043a8952a2694628890ee594588a719e2446895d1723e8a086112f27221ca73940ca1e4a30ea2544294f24a1a46287d0ab3946f)
(k 8 34 0x1ca1dc5d83f0ce5598f15a1e4588d12662e4929210e620ccf93f2ee26c5192d0ab29cbf829ca696d1365d96714a336a18852722446c853a4a1f45ccc399b27610e96967122214999252a40b2518de2864e4e54bc2745093910a3946c94f0fe2a44895b23626c2b87d07290e2ec5893f1461466883ea4a2b4ab57c2ec21c8524a2c43c85d15a0bb156438ad4ec228530e613cad91b136146214569250e63643e91b2b626c6f0ce10e3d93f11c6286892510a53c2d99b12a10c3e8a926a50c3392147c21c1043883892a0aa4b4a30b92c49985d9a22b43395610e8d8439364845392e25e25e969250fa4845091f0966384a8672764942984f0ba2b43c8b114e1ec8f89b24231c631650ad21447d250a32ac508b292a10a2a4b28e61a42147d14114e9a8c7172314cf))
(k 8 33 0x9093a2444298e13a2ec2746110a6d8ad0bb1745589716224a4384845328c1f56d0a507f4949b93f28e54ca08733025dcb18cf0fa5b4d109d07b2ec569651362949f95129c50492a360912eca1842aba5ecb68c545c0f629cb093f0aa19c42971292244af9652ec8d87d1a245c6d11f3941ac2384bc568bd12e4fc558bb12621c1857b14153c28c6f13e14a5393613658a4a18326ca494d0e2a881c48d94a628388b259c508d105a49c96557c3c9a12ba18d2a57118a2c26c8b10db29d252a23e85549b18e4bcb395d04faf65d8c51b2524a0a2e152314aaada146136378a729a4dcb69591565244f92f50c59c5094313e394b694918a5c8ae91a29e14a9f9753022e4a892d1ca9a89a99e9d80c72946b08e27c5c842a3e50c228754b42452126a5044eca886512a174a70b118a3789a8fa048ab296a4a26a368146a891b2e5770a32a233c6109514a5b49a95218e5454d07d39519)))))
(br 81
(br 115
(k 1 0 0x0)
(br 103
(br 72
(k 8 29 0x1c40c4470b30472749085b10b5ac4f95f494498a10650544951d08ea4a4c4a88a14ec1c5130388ba9c8bd0da0724a88e84954512a4c45e8a8a5a484c0a4e47cb591346417e57c59a4a4bc898ea072a385153f2ce2cc8f8931421b4a3a1209f2fc0623885f8b311c650b30d62fc4186a1668c89282a08e9683d8714e427d451252ac21c5b0a72c41c49311b51c368bd0988e23a81bcbd2556514d083062928a292a51c49d2f1664745149285d34484893a7224e424750892c4550bd232c2847d25554184929551621943443c95529c3885ec655444947513e4682fc8b08729c498bd2261b45089c91328646496892a4e4cc5386d1844a9521092cc27e92a4e2544490b0bd12a224899a22a485)
(k 8 25 0xc546c26284a4e5bc24e84a4a24a504b3abe24a979351270ad44c5152f4cc4248d95f2aa68857d2514149c56aae24a8588da3227e53897a3a52421429ca102d8ea47ca595a212468b11312aaa88892922363c8989254ec494651310aea4e9c9255140aa568a727424e9892b4bc4c4b38fe14e494aea6a092a3e849311122c49aa3a4648711d1274c4aa935232a1892824a56a1214e8d8bf12522446ca11454748f82a51f0469aa4e4bcb5839aaa4fc4a90b4b41e4aa9350a947c47d532de30aaf96b087584ac884a5610ea293b1551094c5250850874244e9351092a4358951123145f8ab44c226344874bc46d4921610e8c8272a89a218498919226314448954744754317c44c29c898a0a8a4c42b50910a06e9290e4cc97884a3a5ad21))
(br 99
(br 151
(k 7 20 0xf624c4894d0ea4e49a85f8e65386f13e2144845149b10b4b426ca90b957c4e829c731361bc24ade1365d93515f49ca6a4a2364948704891b42c1847528e60c4392d2e25449a967272528a1a6606114ea186f0d94949a9492728e814d250c28f89988da4e2a42a49291d21c5353513689847d2523a49c9c91308e936235451274c4d1)
(k 8 25 0xad12567c42c2755957ca095126a2b28c8cfa9217e368bbb0651c99884a9a26c27c379b69b8a109b93e9091d06f0bf4dc6894b2662de2b2859411a2274a5a4a24a6d89b89293a4b55f12128e8d892936a1892a26037a36a3925242475390bf23a554a584f2ea5acb09090bf46c5bd211724e44d9331b644cabace0379669293721260c6d9212ce2fc2de85a6217e46ca981b0a629c998d124215cb394d1b6ab8a10db4e4a386da8644d2702286d8a65349c96b0531b6aca4a5541ecd111926acf8689265b43451d13e1254e44e4a50711422fd4315a262504c5a362868e836c4f922a6856836db329a2a8755550904b4cc52c5ad1b44d1f))
(br 57
(k 7 29 0x11a15cb68812b25045692d2865448da7e8484844846293e5253b17a1d49a94d1254649c9132369b89b9254bc2748497226e4649a95f24a1dc338c20934251d2fc2fc7f11349c4d90b12712f26c2b95726e0dcaa96b0932fc3f90929c4bd3307917225caa96b21257c4f8a507e44c7b09399722627d2f21c688db)
(br 95
(br 83
(k 5 14 0x810ea2747286d12a126a68378ba4e4549220fc2c8bd)
(k 8 28 0x1528583f2a227c5589511a0ee12e1269b8e247c254570ab49c1fa121d47288913b2740ee9d9270bd4946106242e871242208a936e465370da5344198b04713142d27098a4e5fc95983232524ac97713e4b4a69254fc89892a3a1774945712547c42427d2555c28693a7223e50424a47c9f13742d091395344dd1b11b49c2351357c52449c3b875292af91924220c3698b28244c8e95729a23e8d93922c2a49c94b23a1bc494710ee24c3a88d28659c4b84c4c59674fd3b23624a85ad624e26e0da93a8655c24e9288312ebb89dabe1dc2b820d2d2e21166c9812d24649089d2a25fc9fa165ac4954527211f2ac8c88d26e8991d54c9110912123abb85dd252a64d4369212ae5253731613524abb8ab50442c9f9352424753b1092b424c9ba360ae898bb94334e57d272e415d5dc52a4a5d4b493517751489855aa246c4d4a2a7248496828a908c24b44f972172295670ab06f4c4a1a4e4752f))
(k 8 30 0xa189288e936464849655345c8caa162725ea4e538552e205b12253875127216484a3a6e424b997129620c25e9390b1bc4b8be12c498929212826046d94b26e14549cb395b2964dc508db23a50c4298f24a8d84b52746449c9085510a494a59191b61bc372aa22c6889321225c870b957c4649f1560a388b24450c8e94710e5c85ca820a4d98568b91ca494599472722a462a122128593e24a9784f8de67c228611a249c8da3e25e262928611a250c2be2b4548c527e0c49f4243951908f93e234ad9552924ac8c8ad286494b38611a28e88c9561d4a286da3605f27c9721626c9394a0979191524d49593917225e9293f49caa94e05949c8301228dade53b364c40454b5272324c4aaa3a2948489721612c4994b15627cafa760a0a8e9c92527e24c46892a5e314494b92364644d95324e4ed13))))))
(br 86
(br 108
(k 8 32 0x1430a726a4dc9082acad93b32a294872364752549c2a829c528823f8851162a43890b12628459857ca527c9595509f47c49c45cab14e2950906326c49c84884a2e4a884a9626e45c46831121041a4a57c4b8598ca47d272aa22c84884a6e4388baea1274941527e0e6228a089aa4e4a8939415941a8378371d4bf04393724e5f843a5e46c8488d0f659c358a114a26d13037a764bc294b391323e51c34a364cc0de9d88d1cc44d6b15352c1bc7b0a51144c4a707b10625caf86329644c4393726c484a591742c47c5f84fa424949391714a2aa89a12638e7)
(br 69
(k 4 12 0x6b14e1cc4f85f36c5987f12642c8b8e7)
(br 99
(br 132
(k 7 25 0x8d5d449d6d534a18ea42ca893723e27c44cb695107550c85aaa57c4ec898da08d154bf1130e48e8899212de27caf90b26e47c5f91d6840492fd5f0562262a93323a528368752a2bc8bc95123a1044086d2423285f89b0a7484af8d10f650c3288110b1d52505290e4845087a071242929512a421c9d)
(k 8 29 0xb889c89294ab295126610e5991d04227c25d211311d4418311e42890b14324242d170522044d88b91325e42ca88a534425c46c1acd121c4f8a8a264741c4511020de9089c9362c24c48e92145c45c68a162248508726aa083444b5172146d91312d4742a898a425049a94214246817c9b08525ca093523a25ab28db22625a9088992f1364d4a09210a2174328815444684d8db2a2234670862422a8859122fc4503a8f24948d8a8a3a14f4846311749c4bd671211fc5f85292e0ea4685907a2245c94e2ca584b89410871d4a48a117d4844b4310451a42421bc8b853216988f22420f2688ca136c0898aa212725e5446789f23e98a7209b45c9091f5b426c495655342725b4a896b0ce1a46313e24a2aa2614f50c2e53127249c4946f14226c29c92a1647d3527413a8b84ea6a14c45c4ea2647c4384bc4393a5944696949442c8b91f5e41cc5396d544a9))
(k 7 24 0x9085510a505310cf50cbc87121ca891f09394e2544b843af22623996706e42c8f88d2a25f9550d62842289313e4cc10e274d094b2d257ccf17e6144a98132a5b49a899aca0a61c9511ce898a6841102284a096d25a63439d550e609daaaa682aa4a1c49685d0f22041a86d0cf1141551b28628432885134d08908852744aa12092a4227c49d8d27e5a49b898a5a59ca72ca544358a12aa424898e726c1426789290e39cb3))))
(br 95
(k 1 0 0x0)
(br 141
(br 115
(k 1 0 0x0)
(br 66
(k 7 31 0xa584d90e0d12cc928510c620c4b8858fe57ca785d0ae28a29e5c91f1ec2cccf1452868b85c942262294a90b31e457cbb0911bc152a7919242494368a7a2e4384196749c28ea1850a424c497a3a6385d90911646492a262540b9484c707d2a45089523a25c689091166d83991725e47c3e98a11725e33cc72ce1514bd3703ea26314d0a4e4fc24c418bb47c2246f1a222c4a8b32f42cc3f9ca13131c10e2444e8899522ecc722e42d4f116424d9)
(k 8 28 0x18e31ea784e41f44da621e4c717609d18eae9872f224e2f87f0c72e4a786f29c31d1d1a24ad2f1374242724249a98e49c2d86f23a3645d88b13666ca4883043b0ea191951c1362ea5ca5e2c46d92625eb5842d37212474bd93518a49ca3925176464a1a760e515226c43872a5e53c92a4e2e44890b5bc53c9d92e12f1664e43c8a128e36d3708e22c5d8b910625c8e85da324249286f216254958b157c1726393526215217624c9d1221523e8c536c85859d4725c53cd11422545888b0de8f9130db0aa884858c7d51c98a261a4a186b14747c9092e08a424a111324ca923a09da9e8488ea8e24ecd9730e6254a70972c413544c939392ea0c458952284278370fe4b43c8d11123142f87323a2e55f17a2be1f4b30b94bc3782aa4b8fa152598b123a3443a8b913a2245086f244cf)))
(k 8 25 0x1122eca523a63863972184408d103649127c52c979450913643651d0874e44646712f1e4c72cc126598d94840d6484124872722243c98e27c348730fa144408d92748486389f29e5549791f44c24253caf94b090aaa27c5d8d114a27634493a5a08e3d87722621ca7a5e0fa4e8295991e457d3731c9f9360de1364f98a12f0fa21cb089d10648452d1310213a1acb284d1b24d98e22c629092a42165c83093660c8e9091022944b93f1a2314db0a90a252c3092109f0cc21c359b22be278439b649cab0979131b6226b092711a1b645862a42166439524745c857c2e5432166449c89f31c4493a678e7)))))))
(br 115
(k 1 0 0x0)
(br 132
(k 1 0 0x0)
(br 111
(br 133
(br 134
(br 104
(k 2 2 0xac925)
(br 80
(k 5 13 0x6189599a1412945193232c2aca72ee13690890a9e14a6284596313a4d4af9692da4ac669722823a8a9)
(br 108
(k 4 11 0x59cc319631c3e8890772fc5485489935cb092b)
(br 144
(k 7 34 0xc694a3b86d1966843e86b32258595396694c29b9136136c189f12d14b61d250f215935cc514120457d750c728c8a8ac91a17e4482447529c01fa86ac92d256af89b2e45046b97d69c22c61822d5f2a4978b92564cccd12d24647ca587d12d22c998613125043a8c32c21944892b19614a338a92ac12e33496ab25dc3d8969565849198919628c9994118e2a4cf0c899a584628d717229e2e5750f24b571)
(k 8 27 0x58c14625cc38a94ac6b4a38c348d4f12b2ac67a825d451d6912550c60c4c866ae2584c88cf2f22acba9772d29a95d1431ac52c91a6629eac85054f45428d2d041835d6312e20d2b504a18cb2a60d7504a1a9e5dc5054726614935c35cb0a5a4ccba94319aa28a0a2a48d5f0b192333557029429ccd4ac4ad4712e0c359d2d2aea09770b3983504bc9572ee998548a55f45051509b17eac896a960c353d354fc52c8a9252e4286928a2a7e2249aa3e0a701dc992562444499a23449863986b18a30958a759d3f0c3ad2a18af8c329250c9d504334cf0a225650c811752e42451f16314a224d08a928696a5e1ae1ae47c9114633c6389915229479)))))
(br 146
(br 144
(k 8 29 0x54c9985c841a2e5ecba8a911f2ac5f8a70b931cb78cb2c252c2fcd711f4b4619335640b923ecc8d72e2554b796125aacace2b2af8aa94b4bc25aacb1228627c539170ee59c658d723e19c9682864fab266961312c585bd1719e5a4a595f0c54b4c69515249585c951155050d772e57126aac9a72de2a63b8750a22a6af94929615957ca5ac21729592f04594e244588a52c257c548a32965bc6599e2663398953c54c6b89b1864b4c68a12e24ac45a822ea54c2687528235cb09492564d57d15f0a1ab231cd3967256154be8be8d718a56561322256c488b94f1125648aa924d57517519c55c959832b653c549692f65bc50867162a09af0d752c2ae4d853afa5bcb092b26657ca58a12ac28c3c94f2d22822ac672961726285cabe18a4593561c172959612965644d92f4b53b)
(br 108
(k 7 20 0x26ccd50c162ac8c72928f8a1a8258418eb1a5618628ccb05488358cb495918a1d43e88929225c518b12fc2faa28a199ea786686397e26d530b115954c7907917e12e5892f14654c678830ee2a49d028a97936a094b1626bcbf95907353c8ba760d2126a29591060c64089109e1743d8cb0408912a46393e3143c8c303d99a528a88e6284d7)
(br 164
(k 8 24 0x22e0289465cd7118347c8b8ab0865c8558ce57ca08978a1851a9e4d97f22e56cafa7623e4ec399162829689dac609b2e2a791f14f2a45299925a54429d632ae27ca189310657c8b8f217726c9794515658c26cb099113e295592826185c9752a234429d4f05ca3e3c83cac65049d8a91512765044596314a0b94ed4f0de18a3195b21e1564bd171864d8ba1466585f4545715149a9410c658c9da560c61225c8a28c21568b8b1a8214e2c25cab229e688a918e5f8b8845cb94ec18ca72864d49589d95a514528568b912e30c4986314a5f8a598e1222e848b324b42fc4ea822be60d510e6284d7)
(k 8 26 0x825bd3b16727645d452b657c5152b0b12965f4b791729e33c418572be24c4f93a22e2acc30c332c342669ae1ae32d530ab25a5bcc395328d410a72e412f4ec4ac1c49b11a224cd504654c305499a5284bd4528c8f87d172638a29552ba5fcb995b196282959632465e4334a121e2b68b8a58a5a2e296af8ab24632c5192b21e3592d26a4cc6287d172b083baee1670569ae4e8970ae5e4a18b114e06b2a4ab246a098526a2be2acc70fa22e528b92ee574bf0a785394f2aa50c8b889104158cd0ae19a6b8cb0618a65fa8220c6293308319a6782fcd757c3346886598614e5c9562765d4af9791862fc6ba8a5741acb9ae2ac826650d4f18c79))))
(br 108
(k 6 16 0x4acab15a3345f88f9ae2c4515410d758413a959490c758cacaaa1562a232af2256a19151454cc2851711519a5053b)
(br 164
(k 7 27 0x909ae3164853b15360cab89aa5e04ca5e5ccbf98b2be959212a651cb68af9ae25ec19435444bc519ab2da43d7722e4cc9f9590ad8bf514ac85ca4227c979430e626d2d28215f2fd630a886ba5654cae97e51c26d2f2da33caf93b1614849993f28248895824495a1e454a99693064ccbf0ba55cac8cf27e4bcb9941242a789085f9891a2684bd969322234be9652e4a7ace2c6242449511225f4b293f1a253d4b)
(k 8 28 0x1352e44d48329657453d5334262c4d52d18a264559232ca2749f96328a31605457d2e5211362c453896aea34450c28456cb94842a2264d126cb3a2a1a24bd551211f4584c518b51457cbe897a82528544b92453b090a7650416b5a4c89230a357cb6a422e29785127e2244e8b12ca6244c972514548a553c484bf01165cae21029d989282908c712122431c7508b454b289913a514d719d2861d5350aa84553b29ea88890a2574528751332aca0a4214162cc716d11262cb78c722ac09652ea1e49f9453344ec4b461a8257c6b8cd2aeb1a562aa30c6b98b30a594a79430c74d4678cd15648c9f94513227559)))))
(br 139
(br 140
(k 8 24 0x1371412ba998c3276282b89610ad2045b55b0d95342ac9ba42266968564ab15e4846890a31c1622b46a54114166c5f59913f2ad33181266bf86193b10631c438cd56c1966ca461375bd630ab26e44c8b1331629c92d0931b22c5470a92866785886b09b194a38bf10e3344295ea281945f983132114d89a107715e5894b15a3445484090aa28c70ad334334d70d7484275710ea8f811a589a11020543089b04a5241a89d18911f2b25888a13abea8a19e329712e4334504d70d927c9d9713121d4468892ce25c3346c95a17e588c31712ac3e889ab22b65784597226d251131ae58cb59712ae52c9d8c31360fe26c4b9132044c8832fa19409b514ae93756c5153325a5f427d6f19e1628f8909065c8a28810565372c2a58af35c8989d2fa5484e8c32fcc5)
(br 144
(br 137
(k 6 29 0x2ea14b19627cc996711a5a5592c25bcbd9772be4d4be9752824ed372b633c2c47310e102418588c52a64d85898618626c15caf17e21c4f96119e5f4b9067ac25046593719433c4989b17230cc7)
(k 8 27 0xae4489f2e49b8a914a1590318ad5dd151021fd370651021fc6b11f2844f88f95220c6188f97209b5d4c712d16c56d47063a5a27c4d852916a59ae1594dccb1595841122bc8a972558b6824abba2a2daaa95d26a9b8b90fe13627c5493513724d590ab4cc47d4711526a1fd0733410730cb92461364f9370de1d4b588312632c5482b89f1025bc4992525a15e508a5106454998b92e2172619ae2fca698a20e09ca2a5c9a929a634c195b28233454d330cd1d49685c94a4d44d56f1356744e5372c20d6a3841cb926e47c498bf3142accb564495752c42ac52cbe8b11852ac298458ee344b7883ac256c6387315224c65ab2678b48b91a2504588ab1852fa34456a86584a58316578d718a8a9471854d4528a91721dcb08398ab0ee58862ab20ea2ad7d4dc3152d19e4cd3b))
(br 156
(br 143
(k 8 26 0x17126a5c8489495149b8a90ab66c172ac9553224fcab88728641d770ab2842e4928c19892aea28bea925343a8c514a28448c7725e28aa5857952c584bc469722ae244c31260b9564172b88b8afaa294d09d3142fc55aba5258b1852e252581061962186a58af19e24c7715213a2e45894a0ab514b38c50ea4943c97d10e4d4a48a92aa4bd99055ab224537061b162aca158c0bf0da5589d2e42d88d0ee1e4548a55ec4549a9555ac0a195e58ccc9562b5450b61d44696b34408d2bc61969514cb04893a07722cbd8831125c85b1966b89b822cab8a52fc2a54b2f62742e86b514b58489452ac132488d12d65742453524a2946289795e5c8ca1a230c4e8b19426383685c861a8a59c274830c5284cd97b0ea4957108b13a224b6848a8a1bc3b88708d20c5149329a55463048b0a9b8a68bf2a452c5098e1169a8638a116c52cd104e92234421cb132d13)
(k 8 31 0xaf2c4d58bf22655424c2d6be90f2cea2827c8d26c32ca515534ad58528f22b2584c52a616227cb90bf15e418ab4cc16c25d6733c17229444ccb2822c435a66196678528e631c558d941c1aea3b0e4fc14b5e4639b25745589b1a255441cb958c4cc750a184eaaa2d6a596911661cb18c72b24fd131569a8344d6a6e8a82fa488a518a51ca68a1172585375242664e8a11b227c499790628a5a8a4d5330ee61ca9a264fca496311631c8a9860a944c870ac8bf4dd2314514b25cbe87920e4fc13a9997254c4cd2318e2ac52c8988718e6b98729250c555152c622d3b1374b465c4d8c717e5cca58c30b659c419491152ad2f0a5186454c289d1421e4ac835cbf5c4b095d17234421d3b065a8a2749b87535a1fc4387d1722445295d1525884e98a22a679130b14d525))
(br 160
(br 146
(k 7 20 0x2fcd726e27c6688d1024ec2fc6b8a924c33d6f14225c35c6589f2de4bc8304989f2766c8ad31c58c659451ae524c6986091334ab1432265789b08396256ca199918e1362b4b899a30c2c55914922430ccb1061964dcd70cd1862c4bf1492a6d682449b1962c4249a28a86193b11332c6b86518e2acd49711362fca5)
(k 8 30 0x14514515b6543a8b084d84d8bc99356ca189f274a58cf44d350d75bcc896d4cc4b5471132faaa94922a54c4d4c71692ac458c58cb8ceb065ec488ab266554a69612eaa296f15d51cb69592269b8588ba0d62fc238832e6584b68a126651c96a4628e59c87024c3697b0922644883595627c2ba2a1dc4d4810ab634528ce962136a39132b25b4ae8a94dc618c729633ccd04cc6b0cb624a396f4d4c589f2ce21c4dc4f933316668bca9648c528ab0cd524c896d3641071a29ba2a5f46394329630c898d915a1944294514a2a4c896d2de4ccb09494ec286668d90d25e4358cd93b5144e8a52b244c419912da52ca48cf1864b52f))
(k 8 27 0x22a30c2a4bf026c454ab29632d370a14b4628cf34230cad88fa66c093f25e15654ca5b2228abe88a9a21451a28f88117e564678d70a517e2bc508cd1ae204ad8b91a24898d15919e4e85098a26c344aca2a4d5251152b622a9ba7625a4dd4d52428a16735cd926e5e52529a5546894726650c96ac209a9721728a85098e58cb692d1a24ec4cd5326e5345657d1b2a486cac28386183b8bf5149d9152c44d4528a9827491142344b199126a8f849a0e4ec28a8a88fa5a9989293b3141e4cf11f0c22752f13536549133145276928b919e1c49192f0ea668929911a24cca397b13e5b44d93b1ae41d431352c42fc6cac2b889f94b26e1bc4b8a92c64ccba88520e264398cf12635c244bf2ae2946388318a1063884f1125b513)))))
(br 77
(k 1 0 0x0)
(br 145
(br 102
(br 108
(k 7 23 0x5fa6e31c61492a3e62c544a70a72c429d3b13b6845659105f889564ae965342a28284a59592765dd5112b47c53b022aa1329b89ba4a33c9d99d112a08408c71512ac87050aa25854d13526e26a958b251c4d440a2a155544389472c2b889b861a3e8c82a5591025c47d0a323e284a392b2e2838564bf1352a4448a70c22850d)
(k 8 30 0xada822421561c4bf1726145095f2b24ed3734229eb8991155282b688a95a2aabf9351375cc53c5fa4a14258814e9093b332a39750f24fcb29633162fc929354aca684d4c2a5656c5c9812ee5cc5f89bada58cac9452a624c4d525544156554a997f11a2b45c9632ea2849b885276544a6a8eb0895a0e086a820a950483ab6538ab33c2c47d067a0e43421a9ba82454b594b2a253c9d8792ea4953323e28a09b97e20c6b12541d8b18e15e2fc4f92b2d61c4b88c315657c4c94b0fa2e4549852c2574ba959434434b8a8e21a454c599e2ba2a4c099515161448a3e14ea685151f21519))
(br 97
(k 8 33 0x2b42e45f86511928c9915e2849285c962132ca8abb0e28a2c4958a130eaf839a9a1d47713a11f1944e49a97215d0758b09e364870928ee4ad611515bc2fc9caa60be55862c9595b34e4cc9f8752c2256c38c52be54caaa7253c6d08c9992c2ab93e10e2ae25643a324b4810990d921d0d08c8ee364528ab0da3381ac9590d2fd411ab0ada8a359732b219cb097529ea382388691f232438a515e2b28a88c98a10eab82b8408d90d64387d2c43c84e97e0dc2fc588ce2824346d0a314a146628b11dc2ae56d452a61574955f0ab464339474e4cb14f22a156bb8869969084e4b90ee2ac4f88f94224c365152b6584a092131c2c4518c52fe07521c7718e5546ca7606b0932047709d2bc4f92b0589022e44fa760ce26a0faac85f274ab04089d1d49c89914f4d42c5591532ac5c8350ca2144f90e2668689ca3e1262744c8a515a13a5789f21ab18365591412acbf0d931d07)
(br 92
(br 154
(k 6 22 0x28d994e447d0727614c4f89295623e2b65897e2e6b289c98eac858ac24ac5096f22a5e447c5655b10e184b2979276614639612c6a289da6e4345554f)
(br 140
(k 8 24 0x52c5f9ad47cc297128e7056533a4ec58828a8f99d2722c56532aae8e289b933234b89a535a6544f94f27656c11f21551122605652da21c67ab22caba858883b16345250bf0b12564dca893947c4ad3b0f65d44fa2a1451454ac9c9712be27c9daca0bf47d1519e2ca928b28928fa2fc9f94b35a588a7aead7866447d9128e274a59a10228a311a8f9953454511f2142c5852765d4b8895a4a585890b29252ba4e49d95b2ea5144586d28c22cc49592c40daac95e33cc5056537514c497505588b0d2245452fcb8a1a171574ba88311a21c558cf0c54cc9c96d13345521)
(k 8 31 0x28a2acb188d14522c8a8832f21f404594b47cd12f631c99957494629532c26144c95f0da2aa494af8bf2c29b8b0858a4a55915047d8322c5592f07d23e244439994942f955142604c885596122a5f94b02348b29615ec896347cb09253454511f2ca418494ad8c725e52c55a3e1845159108b5e4a38a130a15d47ca3953544b29615c5390b28d3a3e9c9952c251d2b0a52a221cb28d10ba314ad95519e6e4d695f3420452ca2fc99a8a31c68951142b896132ab682fd15296a784956514a0a713a654a79a928e2644196d14a8f9552f2585593123152d062ca74e53b125055a4a62cb88c530a4dcb086d0914ec3e8ceac69c97914253c494852ea8390d0a70a5a0e55c979390d656c9b88313b57cc517e2844384199e2ac26e44aaa2da1624eca598a66c9ca5645521)))
(br 87
(br 144
(k 6 20 0x5543e8c54dc3986b17e26e4ed1525e5bc1425545114e1ac8694622a4188a90e18929c8687324c8389baa613b2b632ca68832726284ec659165344388325a4e47d0d65549790726a4555913b4cc678ab)
(br 151
(k 5 15 0x1dc629531262724dd1f12b20c5dc4b0ab2fca786895318a4cc418a762c468cf514c396b)
(br 60
(k 3 4 0x19e4548f939)
(br 157
(k 6 15 0x1370a71424e8770fa10725626ec1975274678d6256554bb9452de4fca393712620e059152ac29c8b12b1562486293f29e21ca39350ee46465)
(k 8 23 0x8c8a09594dc9995b0922b262845abe2b22fc4e8832d65ec99a721965089995b494a98bb9372b63b85899e28e14e6590e2b60a72ba9c8bf4dcc98bda4a2849a8a6a665c49696f27e54d1f0d124a1a28a9711412b2cc8bca6aa882c5191412a44395f25a284b895526a434a3aea2725d4cf886a8220c3b91f4ac2243e83b88c93a518658be5ac1dc8b0b10f656c18c9d29c464cf12620c3451f068aa24650709917433c838e611a2480c6c199f232264a69594dcb59a723e4cc4195b1165f8a38a0919454838c4b623122595d17523247c548492b432d6112622c871072f2a985055b2565d50d0cf2665445f8c51954f177086a8229e8ca8a2c44c87b29a27eb58a7a6a28a9997b2722321169c94156c17ebb8e621aa9865abe282c3858a5616154507156c882a61dd1f29e14e5895f1594dd4535a08aa6e5fd4512611c8f8a760c5dcc51455d42ad2b19e162434a9a8e306c386592541d63)))))
(k 7 19 0x165255448f8612e22444188f9562a4564c50498ab13e1426588f94619c284c728e2c69b981514a8a7226a4ccbf20e4342661529292b18ea288320e28a9c94710d33c434bf50429c5b53318e33c3e8c523e41d2d08b1262b4998ab28e56d21)))))
(br 165
(k 6 30 0xc70624cd5b46295d3065ad2147cab97127251caa8908cd102684b494d5f44e85f2ea4fc9a94125a172a996f2e613aa2866ac65dc8793b)
(k 8 30 0xab11f14d1ecd1089a721943e8c51521a2454ab2aa50c96a8a04e4ab126bd88125aa295728620c5f0af5049a831c25c638d49a250c832ee58c2f8475acad0a6172538a08b90fa0eaac81268f8a34e4438be172538a2ae250c40a1a0f66c88f99a18e57c5c8534ec2b45895143c1125585c8ab15286a4228a3449c8912825b434432a425cc8793b5241f49d9731b2164a0825cb92044e8a90972bc2d8558f631c438a30c72b289a4a0af21a29c6c95f10d504238f6106628c70a74848785799a27c2d87324a62c5493b15a2c4770869130e2484628531225042ce5ec830961068f98707e0dc5045305615caf2763d84193e17c5487315a2c420ca30688d92763dabe13e29c498b6242668bea8609d15e69c2b93b2a63d84198e16c4f87d18a2a4568b10e63b853a4a62d4f0c7152434a5))))))
(br 144
(k 1 0 0x0)
(br 146
(k 1 0 0x0)
(br 86
(k 1 0 0x0)
(br 99
(k 1 0 0x0)
(br 97
(k 1 0 0x0)
(br 107
(k 1 0 0x0)
(br 114
(br 134
(br 133
(k 7 19 0x26e2e4958528cf4bc998679b14ec348274a51f429c8d99aa08ce8464a70ca4ac9d8ab1664c9225d450561065a828e829e2cccd0d64ccaf8990d21cd411966082645194e2cc5097319e58460877196a485c865922938939a2159474d9)
(br 142
(k 8 27 0x2045f84c4a708c94e9388d304254539460369764eca593153c309792bc28c8c883a4e6d85f8fe2cc28ccf0c11762ccb594529a8d88c8bf06090e1622946f12628428ccf13918420d1906f1fc4b86097e52d4f1221466c8af1665482c46da724ec7107d146af88f8a70cf17628e8c8a314e13b2ac5d2568389d8bb10e608514bb19e468b303091a6da8219e11a5d8b288919a36cc114146c47c53af2292938a096657c898f61b614e838bf2be44c598cf0e21848d98a29e2fc958bb23e45858860c46a722843893b152608c528e2266786d8f619e59851a5e5ec5352728a998898a08c2234958d92ca3149913909c91b0cf5ec4889fa6636c61133134b48bf504585452b25248f855a622662a455b1a1334e455abe116938678ab10eb285249c8c25049904cd192aca0839152234a71492d657c4ca5e2e652cb48a917e33cc093114761caf898a66464459b21334c4b5913314cb)
(k 7 26 0x2ad4f0d1514515411454ac2a53b0a52be518afa2a0a94eca2a860a911a68868a4e4ed3109ca4e9984c99a0cd2cca7898a568d89683f8a183f95e4c93b2c65641fd270a31552f1071ec4b46312f4e419e2652f23449d3718229e29e53a6614e47ccb14151c50c47cb945453d3109ca8620e939311721fc6591f46cdb12f0a787336c36c53ca74ec9596128c5489d956534a387b1761a4838cb1662bcc50cb3645f919)))
(br 138
(br 137
(k 5 18 0xcf2362a24d4b69564c4b58bf2ae9c96f1822e4c695f2f624440861)
(br 102
(k 6 15 0x36c989190bb14e2acc12561c457cbf15e1fc6784c8539b61c4ac9470914ec5f95541c2fc95a4617e2ad170a72cc29c8b)
(k 8 38 0x184196a7a2e20e4d44c8830438de55c3b97513220e9a95629c4f92f0cf45c5e8b12b62cc1328d96f4ac2456b1822be2ccb695b0ca20ea8a722de4e49595e8e82acc592f18a5bc4bc3c96f27e9895522e658b32b64ac731410af2648b96f4ec8592308b92259c429390ee22e4389911256cdb05391b20e8e9762ce14cad82a51b1174d4b69511354fc4fa625d445d390914acaf9232fc23a2ed311b61b68389920418227e5f9352b228cb295525a2cca896f1b64889929242c9c92b50c0914c4578bf54d1f0af0af28c9190b20e4e846d1d1675045f97913556c628b30af29caa9431225744590b22e47d7d0cf19625e57871102524a890b2466882726d9432bd370578ab2be5f4a49712da564ae96b20e5d49c9571329a92346429c4bc9b94923a2e698860d1d47cdb25653c4dd0b24623a4c4bf2323444c5170a32ccb9)))
(br 142
(br 101
(br 141
(k 7 27 0xb1b4256d2b2f257c538db31a2eca296749ca596909910707d5e4ad88717ea08a72a6968bc94a29213535179594156959b21522ee3e88b2ca21c53a6226a9789a98925e6344395345c33c5cd171662ec4c8d920e2acc50504ab41c5e8bf1662a4b28c5055a0ec38a725e22c6d94522e29539054a9e8990b)
(br 85
(br 131
(k 7 19 0xfe55c528872be52c8984bc7f2f652cab89106a16452a9e2269f89795317e55cbc95f5ac5ad2b24e2f25845e4612964d4a892b50428412e3e89525649c518bf544408309512565783f830aa2a09131272957d17907d24ea7b162a21794e46b4641ccc5)
(k 8 25 0x1425252b2a612b2a6a89412a4228a726a0822449594110e5345383b92b544b589aaf21844d14109429eb596149c2ca585492d64c8a88a122429a9887f296184be8a9a6a6c86042556b2846c93114a6943595329a5e4630972c24bc9aa2e133545392be0524af1bc2086153c4c9271023649c91731629cc516142c5441fd332820ca2663f89712a29cb30910d4504870b5952154348b217f1ac810b3152608938870462fd6109f96617e33cb094962c9c88e02e92258d5108a255310a510a264a4b520fe262999270b2578d298a8c825caf06b46448848a62232958a3ad61124654f0b357c9f89c83499e284d9057942628a8a9a0deab8578278af4d4871312fd13))
(k 8 30 0xb582326294d45c448bd1422fc5d8a326a2c243902133584cf133194464a51b22329c88b95e1022ce204679472be2cd330ca2b8a9a0e20e2048ba4e1b64c451a3e12e2049891f14e51c7b09c8a553cb097d1322049f9971765ac9991f4bc41c9796b52451d2b0b30cf31422eb098b1765d4194b314155c408438a71ec33d39464b3857942081504a8a3e08923e5388312e2543e8a12926d89c94aa282beb090223233c5186322e1bc53a8a2ecba85714a8582a28c851a7247d530cf22e294b395114f2846c8c551455c8394d23eaf85b5534c513)))
(br 109
(k 8 31 0x28458a72538142a48fa05589a4295726a5a4bea82122c48538ca141214451515d41aca8aa62c41f4810b914c4bca30675349c8710488fa21409aa092d2049789c8ca47c388de0cf176939692f65949c8890b099e9a97f31659c62a3612f1f47b053035956144388a51025a43d89718a3e82394639a0e0498429220ceab95619e21cbb0cf1ed072b60fe4b82ac9da9e24c3d94d5ec56c9f91f2ce21ca794e10a978af28a3081bcab021c3b9565845898b10247d07236464488a353c5789f30447c8b09c94e99828d1b0e24bca89972da5049a9190fa4cc6087315698917)
(br 103
(k 8 36 0x519322265591b2929c8398509561565b4ab8bd0e246d4f0d895648893953654545a3057a722f23989c8c22458713519465c1858117e58455cbb5244e4b109336414a2542a9672d21b4518308f61a42bcb12ac4689f12617cad8870762f2398508af1c4284530ca1dc294bf17612215f67c8517a362578bf13e21c208530309563d85912a23414255b1a1c44c825072194498b095b23652c208e63647d504272a798a83817ea78c546d3102ac584b317628c4ca365b4859672a2535412329585f5191612268d95117ea282ed0713297898855a822925f8958d661ca9873132514a88892ce20c8c87722c44c44d5110a284959571222c4a085317e534989534cc26517)
(br 76
(k 1 0 0x0)
(br 89
(k 5 24 0x9591329e254468bd2625344b85f15e184399821ec4f8a7a8e42c5392f17247ca28a3)
(br 81
(k 6 17 0x4ac2928d89f23e5149c85f2462a25c94111f294bf1510874d4b68c50c61fc8c87312642ca70a50e22445c95e0ab14e59cbf41c2ec538c11564cc4488b2724bc508811722282fd39131304379452361cca392f21621c53)
(br 162
(k 1 0 0x0)
(br 69
(k 2 2 0x3d8d9)
(br 151
(k 5 18 0x15229cab18a6c427c490a95ac2b8651074e414e60a362348b8712a62e44291f)
(k 8 29 0x46c06b15706f1b455304910565343f8a518a2a44a9392ac29859c2ce558aa25c5798b0810ac989530a646cc112a2f45888d91a5343f8a524c152608e247c5c82324d45508e57c588a911a6098b06d5e48f8c50fe1244ac711b214d070c59732ac9d9312b65248f92b1622e48d95f29a9181b2368393042992314a2e43f93318c19a5ac359820e6378a7272314528388fa2e49f17708503e9563346d02207c5442d23e44c1f4af08d0ec2844a89260814e4f9272565591f1ec1825f92b15c2985590718429c650851c4256b498d18a24e8383eabe44c85a360a70a71f4a68c514a558b62ae1572d2a08c52164c4712e44644c4810cd14c8d8651728b84acc129e294af9131312bc8f8b908114c329170559821942490abd97608129c2fc08e0b794ebc8c11f4bf142315070e65fcc594f14f4c4ab28e2d64382f8c242c8b88b8bf44c26253a6613e3d88992647c67))))))))))
(br 133
(k 6 21 0x14e2cca329e4acb696302ac538d62d646c5396622c9189d172a29670a71641645397658c3e88d8f614e2e4db10a344a518217646ccd)
(br 150
(k 5 17 0x14554c9893945c49c8113e51c668690f64dc29d0728646ca88b9)
(k 8 32 0x41c236668610ce8c11f41823ea624fc308710c65e4bf1072942f42fcb3a825fcb695927e6243b88749c41c7b08daba6888d94617645847d4136d2311b29c4d45c95e26a2bc8f9331464fc99049d0726a9199e0aea8222c4986b2e25fcaf96f296524b19592ae20e9a87727e47d2311b266314439630ee4fc599724ac519475ac20e9bac21793348f93153c1312364ac8fa462f4af86f2d65843e8c1594c48992e25045386096658c5d9472fa53d39037a62314cb07f060a6248a8606794a2ec4487d10e26523062564a197d11b18465844ac213a2bcd11020a0a6a5ac4e8921b64c8d10a32cc3895717e5849111b1332fcb586b2ae1f45d9591665c8b9a4e334b3951514898899392ae1743387110a22cb78a513a5b4679451572ec4e42953109d55c36855a261162eaa09592d644c5f49c9a258444a8a0a944c810c4a8a2045589a85ea4e4c88518228ab0922658ab99a2e517))))))
(k 1 0 0x0))))))))))))
(br 115
(br 132
(br 93
(br 131
(k 8 33 0xbf4cc254548b73625a45f5512ba5546684927a43c4f53346c3b9590a11529d89d982276a59374fc17a4cc5ba362851f04fd4734e2344a85d2ca8d97b0ee1249b8cb1821d9411290e243c9f0b71069292d0672e46188da46252194ae9892e230c91869d4346c96899a822364889987f2e42521856123446d5f11b2666588d95f3051708da2e26e9992328211750c50d232769488babe22ab98c313b2663b8a189f15259d6d13d152ae845c9f2be5c8b7094952255511cc2144a8a894217c3e8a512908514a5c4389171260ec5ca362d2a08652b6096504a32461464388d9231cc7f0b916c1423f94125a25451922236254308592fc0a43e87327c28ca7051a522844a51f0e64ec46d3d0fa16c5ed2322e4b4a913d24606190a10e5488fb3e5a44b8e21cc5ea5245c8aada2861469d9690e65b4a789f2b65ec928952b24f48b923234db)
(br 101
(br 148
(k 6 20 0x28623650c5b89f22e15ca90ea1741612a4715341743e97a262248859664e41443894d2725555113f13e28cbda4e39427a8d849a665a42d86b14625c248751849284289f27239541)
(k 8 31 0x4dcba88729e56ca296b27252ca68b792754c4c446d0f4ec1fc93a66236245152b20f205193b4c51b2da0e6aa94f2b64dcb59392a66349e94b4fc4f4518bf296624ba93924e8a89fa9a15cac95217e0de2f45294d28ccf854b22262ae85728221c939750d68c887a5a16e42d25153051aa64f48a9592823994d0d621ca5867a4e5989f9272322fcac83b0ae4dc3f91614142c9b92727c09eaa643d310d6564a68e621cad94b28616142c9994313e9b8a9885a66554ad94b0c2bc826ca909350c5149513b4fc42d5f1168d84dcbf2b28c84f4b794d1194cc7328a5e52d09ea168a92745c5748d8a197e29e2b899a1e22e9b832ab22da42c45d1b16eb388d87f2b2418b996d2a659ca194f26e52d3f48c72846c329222144a92d2822863a8612d22bec681ad235b49e8bb93b29e998a1af6276a88a796e494e3))
(br 96
(k 8 20 0x7718913e2325943a92a2448a90f0bd22eaf8ca22e22a45d192be398328b30e69282f5392c257ca087527ab683996e12317e4ed3728e45d2706730c49412a598e64dc4fc5f13f2fcb98494a11060ca5987d12552c5497a47d0b05f11724a59491a8a1acad8c6a6e30c5153324e51c878a294b19a1f43aa3ea1845c8a94e244508b395357c388a9a164cc4dd3d1671525b85394617c938c1a8621452caf9332ce8f8cd0859162bc3984524e4642c95f2862664284192a1ec498a32fd1b)
(br 91
(k 8 34 0x2a8c589205d12a5084f07a28c2a98324e3343a88d8a11fc3d97506359c8790b26e63863a9e2362b86695917a52c7d05198e3b8931162bc4282085e93f20ca584f0ee548418c72de57cb391b21e2bc278530be52c3e86b1160a320c3e95d2f4498cd1cc2540450fc8789550d3f2765042f52724618c4987d10f1bc3b8851162bc9b0bd0bd136234668c310627e51a361cc46d0f29c2546693e39450450c5854d23e9e824a621acae8468aa23e4294513946c968a2a461462557113d494e3)
(br 81
(br 146
(k 7 27 0x50cad915322574988912462869b8a70ee2ce5994f32e6247193d19e27c2fca187f27e38c2f52947c17aa189f1c630c3b8a71664dc4d871922bd88f8bf286998918b328a2945c81d08a1646d8598c231d190bf23e0ca5eaa21225348c87f2862f4508aea62938a788faa628626cb3a3610629c429a94cc1fc4115324420c7124e2869b88f98e1662449f13b0e25fa160e62cc50d230b21c4a789f0ee1ac8f8a72fa0ec4995929a4fd0f)
(br 156
(k 8 27 0xba86385c51f4eca2886286d78948ba10e3b89f09f9425e89fac24b42a427c9da529382289b30c2768f86b28abd88da6629a14a8f9c608fa8a544419330832864cc4f8b330a6d84919138caaa7624c968adac22e4a79222e213b534c892747c9696127a1fc8caba15217e38cb095114214c6789f16650c9995b4eca792d24e9885753f27a4c4a696729e33c968509c624d530e311a2942495d17aac93704cd194eca591b23e334b393f27a5650f0db2364ec5289b24e24e9484197a252b09312a65d49989499e27e878398a927c5f8418e217a9ba4619e1b638ca593f2528f847cdb48c564398652f49b85158524e9988fa2aa08e5)
(k 8 26 0x2a4ae87126e4f43194b27e276b884192a2e51f0671743f86da16136b387321e48c29a5d4398952a43a80f092174a7054a7e5d4a698921e5749e93723219d5b042a522526d95d18e4649b90f0ec57caa9892b663cbf92723e718528aea62154b89291722524d87f09d87e488a28e62149184c49f94526e4644293d4ec4c5291362621f92313b574a92fc4981fc8f93f0d65e83593f2aa215290bd48c1bc21d0f26625c8f8912cc4a4bf1272165c88593b26e54c8f93e12754d41133216388a9887ace10f4b4a8b4e5dc26d2913e2768f88f9064dc43d2717f5eca78858b90d69f8c31294ccc71292164ecc288fa9e27658c9993112e1729f96615b4fc8fae20fe4fd5f08307f2e45311b27e6381251f2ba63c968b903e4fc2b841a4e30c99af627eb38104b927cdb1ca28229a9e9332ea5644fd832e21364394512d57c4fd3113359c4f49f38d43)))
(br 160
(k 1 0 0x0)
(br 152
(k 7 25 0x15b2664f4c494d27248c3a98d23e544b28bd14e36d1b1251b62fcc694f27e45ca993d38c2d88b93b43c28657c9c8a72e247ca885d1b62f51b13f38cb291951420c7198e51c18e5c4bf10629cb796124614e5e85d0e61dca789f1362cc9f9172a68582f55d1ca54c9f85fa2e9b84294d18e2e26d83da3e25ca793716627c538a11ca2f529)
(k 8 24 0x3f8f610aaa89322a4a4bf0711041ec5102a4a50ba194bf0fa18ca984998e2e49111545c5e8a292a25c152aa86326c2e2aa95117a38d5b0af09518e5f95313625cc086d91a071515170d61b65c8549c612336c7194b0764fca991712a26c4194a2f54306129c2464eca393329a584d086b0ea184854dc54424e3095121e3da7a0e32665f8951063349e90b2521524995303d94a54c1953b27a42c2fc932521f4db17a0f64b85d04929c0f6528712e51f038c2cd235843e95123650c85929126164850e212663838c8797b0ee3d8b35c41ec8b0b327c08a0ea3d8858e220ca503d94a5788b12e27cdb0832f4584a70829282287f12205393d24ea393b07b42ca195336c9f88f9c631c4da3604946d2922a11f36c5389b0ee27c8a89517a31c5d11b19c10a6d8e2332ac84299a45ca1))))))))
(br 113
(br 139
(k 5 17 0x6113f4f41964cc394c44f52d31217e46c4d13e2cc639525b45094124e1d44c4ad)
(br 84
(k 8 30 0x24605196f27e1c51b594a287711a9888514b544a395326e2369380724ecae85f8a268c0e48f10a9897b2de32ca3a364fc2689f2aaa694f091a622469396e29a309590956345ec28d434f410e47955102284a992316e5641f54d1454dcc796f29e27c4f53344c2149e87d322604528a6a4e1084386127a968a881954d16349c9f93d29653ca39532469886147c052a4e51a7621c1851f09a144318550fa51c0d228cd78b2b8a5153b1161fc5386313b146c189314521c9b95546c9689992727e91832d236b423e49ca324618c28b1a0e242851a7a18e52c594cb2365b85293b2361685191f07144c56c5526e4cc93955131604ae8a125a6354d4e405528c4f94f2aa51c8f8a697e9881a51b59cac92312a44c1092d082284ad)
(k 7 24 0x5d42342351f2fc4ec5185317222c4b8a105f946a6a4e14629a8d8aa0c23189f9361fc2fc8d8b936c26236d274b424e4c4a354c2761465f8b32a64b53959c2fd451275045d44f92d23e998518a895aac892a7a2d646cb705b91b2c255ca9a7256c4e5271274944885511a2ae9d8a8927504545450ad4cd13)))
(br 133
(br 114
(k 1 0 0x0)
(br 103
(k 5 21 0x668234b30672b25693112234452863a5a43c939462e4a7883132214658a717e52d25)
(br 102
(k 8 36 0x2fc4988d81ac2e8712fc8795d15a25c298a124e55ca30e61f459cb731c2dc950b754c2766387d47c2fc2f8a1136458850bf15c2cea19710e215c3097f2de2fd1314326426c49a2e18e54857cc716e3f87709f17e418499ae14603e91f4fc949892a4ba8a10ca2e42984915a1743da365388f9b12ae45c3e87b11a584146a1936264428a70ee20c7508b04f94e24c2a4bf23e126a19174fc2b4753041363f86f23617c3591314e5bcae88b12a53c4b89f09b2a4db1710bf464174469722843387f0fa1466d8518b21e44c88501b0c61fc3c95a17e16e948630f613c329833321444289922c5c55d18229d25)
(br 99
(br 109
(k 4 13 0x17c5fa364543995722625c23c9b152504ad93f)
(br 73
(k 7 16 0x4d88d91322a2397126e4b40c6a193e182454731151131d4b70a09828f8a1854a361084787516e122608398aa1824f85f8513443ca4a0b71463448d0ea2545486d4a42dc608a312a5ac3a8a51251cc294328a246c2d1432262fd17)
(br 91
(k 6 13 0x4aa3245423d250c227e9487724e27a564b3a3e28626d370b323e25c4d81cc8aaae64ca194723e26c9f15289826cba9468d87f)
(k 8 29 0x18223d251a2574494b89290f22953712a45caf90f27e46c23d1f1720aa3044683babe0ce27cbd21e47c528971725184ed1f1ec12e5189522659827c9d95f08f2f48f9461c460826c8f74c25c7b07344cb785987a2b54309391711a5443c966454948710ba2e45e8a505d2b4aa8af90f11e8d88b049ca315a26c8f4dc2cc519652a25c49498327e17cadaf62c2c885189ea868f8518c12b62cc2f96f23e27a45a4a1dc62c49ca315a13c2085724a24e8f85f136898ea0a522c3984aa862a6568bba661dc7f051a861f43b9132de454b589b0ad1021f43c8d14942b44b8712342b4a5152ac8122bd93123e4f4b993328e50cb78b949428ca531617c899631366044a93f04d894899a768a8d62e44a8a528e17c1583d0a664cb996328611928cd399112a0acb996322aaea360911acc113327c23e4dc2b9514944ed1b3060cc218530c64ccb985f22658ca396f12a2791724e2a4bf))))
(br 92
(k 1 0 0x0)
(br 84
(br 83
(k 8 19 0x6d2641847d11a1941f47331216e1a82dca30db25a4f5612a2085750512540e65e8b0a7e4f423d170fa24cc105b9464fd4b0a32aa5686091647c54c3c8d111a25aab95123e2b50f0a309991e16c9e9b60550d45c4991b62845ba7e14636c7f01e49da7e9891743c584ad84ca7a6752915a22a5949e92a1b68f81f53111e1ec4189323e074919372fa464c491508f2f4c113d035584d146c22e8d89127e2642055515a0dc28c7f0ae4a44d84c83c92a27c3b87b122194cb0571f4bf)
(k 8 30 0x32c32d510661f4be85f26e1dc0464097e624ba88f13f12950c2faae51ca5850c9face9189fa2a1b69382e69492707e6585f3442644a8ad43c0f236c16837096244998690ca658730fa5e8a123e13650c36c9721e52c5f9ae17e28cb71160a32fcc122e06325217e4c89392e284db26e22c47c7b0db2f45695309928c17a5f87d1420fc6b85126c32c23d15262688568cb2dc2641cca32ba51c4888d051214569531a24a81348a9c533a51d652fa184a885195a14457d754641361cc2f93f06d2049916e43ca88a11a201132c8526e0bf2157d16151d3d09714660823cbf2f63043193303625d1746c3040e623d172e228c4f451a1e5943452313344ccb16f0514cb6bc4d8654c44f53709548c3d91f46c4fc4fc5989e5b85b8b991b28a2fa4293115a1ec4b996948b793f26648ca39591332b251d750c654436c972521dca5832d1b28cad89b13e53c898d71162845995f45493))
(br 137
(k 5 21 0x1532de564c297b2e259c308ad0b65148f26e1165b95f1461ac2f49f2c626e998bf)
(k 8 27 0x6b09f946494b28510fa50d532de5f4096236ae91507523c8796d24e4a97a14ea282544553159c8f96124e4959101d9430ce2ae4fc928d65e88511b54c5ed2d4f443c154a310c1225bc8787b3022156727a49c2513d09745451aea1151ac8f90f04a5c4b7ab21330ce598128bd24e19ca32361c4428ad0f60f65b872081286518598911acac96f0fa2689686711617a0d69f85d4f44784f15a2143e8c207328c1ac812c61ec29c8b2de43c4289711e49c9f13d09522c2f49f09f28c15a6596f10aa1835a4a3f85193f23e50c5849292d24e43cb796613d166458458e62b25193f54c35d1b0b30289852f4ba9592822549694e36859a6657d4b08a9025f843c8117e15cca8971464dc8d87324c08b46c21e8d93f05355c950fa58c5f91f0bf20ca708d97e1cc9313d17e4f96b09350c12a538bf29624c4896b2864c824c952844cc1cd532de47c3692721e0941994306e10c1cc67082514be8612cd17))))))))
(br 103
(k 8 38 0x51c51451a5e598ad8da25e544c597b59c3b89f0a33444b82cc51aa625c56a1e2a643c568971a228c930f62044796315322e9993b12704189695e56866d2f2b608709b24438a5e284aa84da6e5042527a47c2a697897a2a47c9bab22ce9294f2661331456151908a84aa890f4ec0e22843b0de244a788f26654d6d09b4b4a309b1412b5270ce12e14297a2e11a4ecd10b924d132ae1ecc70af22c0a9a52579452da5043ba2622cab91f22e4bc4088f276a585e8d141c3f83188b4fcae883857a7255c98883922272ae889a1e4cc9f82d62f4a795e504989321744296329620c9393327e2b49b8774bc9d8399164943887f0b30b324a949450fe41c1d9890ca464989371221c42bc9f2765188106734447a4612926e1f4d127625c4990757c658e5)
(br 137
(br 114
(k 1 0 0x0)
(br 109
(k 7 28 0xa888d2bc6892913631cb197b10225465825e6386913621c3a85f1324948f1421cc23cb911630c4887b10a25c5983889caa226450d6908211a3d88528a132a693d0a908525e23654aa2665330a92442e449533344af1290af26541061c2546c4f9951166582bd2f19a214aa8912c622c4c89745c9309b55c83927)
(br 153
(k 6 19 0xea22e43c488af17e30445c9f11b18d430af57c28c8d0b099647c5190f12220c5095222e32cb312911ea8894a8e097a8e578b317e32cd124c5e927)
(br 139
(k 4 7 0x5690719658d2912952c2fcc1)
(br 73
(k 8 40 0x518489360ce214518af2a228a4e4a395224440961153554ad8a3a3215e9297728641c51d370e68d828c4798e53426d372ee41d3d15b53c1460e65ba36af8991530af31cb904297b172234af0ee204494cd0ce2849e8995bc528ad0518d14bc4b88f15a294c78850be041a526395e57cc30c722c3443b8c3011a3598e8d96e51c10c8f0c722c3d96f10a26456a3e18e5f82a47122a18e28c529a241c398bf1322b4950d116e1b44b8a90f6214569072be244b793e2526581ad2f08f2bc488991161ec659660b712a639190c72a4578992be6089494308b2dc16eb38a511e5351f2be18e8c87b0c726c65a820d12bd2308f91b344e09b1302584a8837102504b488a922304668a352c5350f)
(k 7 26 0xbd31c3687920e1ec6696d24e3221363895a25c4289909b17a4a84dabe0599225791b12a2b442a3223454c62c712dc26ca1028c5731c508762c61425b8a0a4e4f4af9713042dcd1025aa996e6395f12e464c307b10a3345105732c2bc67))))))
(br 157
(br 161
(k 1 0 0x0)
(br 99
(k 5 23 0x11b08d8ae95330c0ecc10a23a88d8ce2be9287d2b25351f25a4a49390f22e26c1d4db29e464548bf)
(br 114
(k 1 0 0x0)
(br 148
(k 7 26 0x5484c46698528a4948fa7e6a43388f28c4aa3648c2369c93d10e32c4a9a22e43880aa5e8d10fa8d8672de51c6596e27c22cb31861ac11b584a917e56ca792f09216129caf84f13e838cb0ba494388b90ce1cc359b621411a839670c222c5691f17a504688b90e21ac4f8b316e4b927)
(br 92
(k 1 1 0x9b)
(br 147
(k 3 3 0x26e182a9917)
(br 153
(k 7 28 0x60821e9fa321668f9572be49459c1cc28cbf12a4949794d4fc6887b46c6688f847c2653f25e1bc35ace5451b2825345eccb1662fc929b625a8394e1b661827a48c8d88d97a1662995257c0b1a365495527227cabace5645295b29e2cc5f88b2466d92513f41c5687b29c3986b18646807e41c4c8c10ee2b4a92aa25c2988d0b62849894119a5386310630c5991f0d68b871)
(k 8 31 0x11b2dc838910e257cc102ce9797f1161420aa60a3e53ca095917e2ccbd08f8bf2aa4c55d20e53c9692528257c46919136c39462444b86445e92f23223657d6712a4b4928b328c8394f296504a995911b1824c4a094b12e5651f2c29f84d85b45c27e4f4a9a3e26d0f2b6166a389f06511a2ccd101465c4a39528da7e6688f9072c251c8b848cab8532a6194b99072a4af8810ba0d1262464a696125e5484f4a6b528f9462951b08a8bd0c21d49ea3627cad94f0ba458519362fc5992536c464399171463444089b30ca70838ad18627c3d8bd29c878b30a902e29ca3e554ba854a7a4bc4f54529c3886d8bd10262cbaa3226d1b2c21a29b98313943c4f94f2b62cc619461ad5109194e25c45d0f0aa41c43cb72be1c44d9510d612f12230c9194d14625c9c95112336c6886309116e30c9189b29a584b4ade22e8790724a1528c854a7e152aa87d29c3595f46ccb))))))))
(br 83
(br 114
(k 1 0 0x0)
(br 104
(k 7 22 0x2106a234a89150f64e48f8878db28c459470db11e838490ba4944d83a8235292ea6542354d05f51c5d4950cb45c398af2a42e8549368d8978731665b8c30b294d2f62dc268cb32a548548422542a8b91022f45287508b2342489b0ba49523)
(br 109
(br 102
(k 7 25 0x46c2628d95e1fc9f86509254cad94f23e22c46c46d2f1321248a8770ea4b4a30a114656c3287f30c11a50a462364bd191332522849e94f5842845d09492359c3789f2b62a29794f0fe3d9250a90992363085492e104b6a0e26c0da4cc8d8a32a2509721721728f91750441c2a41753126451)
(k 8 31 0x9488b846a62af95b29e19614d4cca295727e4bc2995310624c1083515e10654c5f821ace2da3656c45c49a0e0b64ccbd84ba2e0cc3289495e4c88394b1962cc9694f2b64cc7b2a42a245c4ba366249695b29e2348b099a625448385d29e2e4a99220b2a664f483a364b4ad94f262a388392f26654d6d0a396159454d751160da2496d2ba454408b9aa223629822d475fc28a8da7e2664c47b06d17496959161534a795b1968c94109925e28e54875116236264a694517222c2e895244aa87b1421192ae57a6253cad8811962629490748c4a491919494266548999312be5352f1234a42bd5b0a953c4a4aaa0e49446cb914d4f4a094607f25257891a2a41c9e95126c142204a30be45ca39890b622c2f64397726654ca38d746c53c46c5f10e4b48f08b5bd1f))
(br 79
(k 3 4 0xcb0bf20e244a9)
(br 139
(k 6 25 0x12c0f23988d86f11e0742f84f4308e68781988621ead8af92e2c2b688a9160812be4f44b9451e5291832fc919962464380e906284a91413342626191a0bd122304479330da22d1b2bc196b696619a8f85852f19a26d19)
(k 8 29 0x4bcde97f2aebe8512aa4e457d652c24b4a599529a548b926e9f827ab397b1022849f8b90d632c8c88323e0aa13154ca2a2a5fc2a53d27e35cc588c95e6083080e9524d8b391f4cca384b0c68d97a5644f42369e9472b29f859d2f534b88989475745652d11b494a791f43c458de8988ada322a68f8b92cc5687f0b321e2325794b2f40ee5488b24a2e5470518a952cb70af1523d88c84788cae28a93121e2dccb05e8af26251a3610246c194bd15e1ac3d89523422a5e9369180bd28c5b8af0e62f65b47f3052312e4f4af951136a0897857a4651d070a89a30a22fc499ad3325c45b94730a1b4bd85ea0e0c29295546c2a428d3f48c55483ada16e598152b793d46c3d8b70bd52cb69410ee9789892a0369528d92e0a35eca88bf2be4bc4b94b47d290308a128c4655129e47c9b8372de41c4985128e1949899a0f643cc3))))))
(br 73
(br 109
(k 8 29 0x12a65a52038a3654a5e4e44195b29e0bea194128e25e8f87d0d62943b8e514f31c31d250772842e49f0c730c494b31252bc0e222c4c86d1222042a89546c6591f2fc19a2a45089947c3f8b1a3617c3988f93e07131c3c87310a264c322a2fc6b8b304a4afa36a18d729e504af14311b31c8f8bf22a35c5986345c22e4f458d3314653c968d72a4cb0a12664543451f494186388a92c60c347d3309e6bc3d96124a32c398af0fe1476bc5184f0c647c43a36a88a389917e2cc31d4112f46c4bcaf2c62366592d24a45d1923c11b50ca883913e13c5191e20ca791516635c9295b04798e394a3a3e2363d8a38c6468578c726c28656c4a8832de67c5089b28e9488f07346ca58a511a0fe8b81a92247d07)
(br 114
(k 1 0 0x0)
(br 101
(k 7 28 0x4fd2f0d12549198d2d219c40833a6622c1ba3630c1334a4af86d4fc3e9252d248d0712f29441d5d0812b41e49f0812524b9410194128e619c2f94f2a41e51b099ace17c6d2be22c4f875186464529691368b84596625e28a3c9810ea1549688b1862945690729e4e49289f12e4c4919512328782cca92445f86b10e09fa669490f11649431868a46464ae8870ea504a3)
(k 8 29 0x578548671462e4478d70b911723c949252861c49b8b71a2578358e61523fa465442fd1b1414f43d84cd4d0fe2bc1d47110e09546c4725a4649295d2b216346d5322a304a091713e1cc5b93729e6389f8c71a2a3856c8f9665ec2b8731721aca894716e31cb593d0f646d0f12341c50c4585b86d18222cc720e14a8d85997e07f2bc918870da284598b734421c9708d1e445c238b718e1cc528d12545048a9292b61fc8c8d717e1ccbd94b20e48c8d9466188b85b2362bc35835828d1f2862fc3386b28e45d1b31c3d88f91623e8787729e35c4189f3340791a2244a903d9724543e89512221c508a531c344b714330d1b12322a5990713e43c9b))))
(br 138
(br 89
(k 5 17 0xaf24ea98b7a9615423c9b12e4a4a88b71ca3a872a3e2a628c8113931c54945)
(br 63
(k 8 36 0x19604d8a31ae12c999634c49c94b0a35549e9372a43588f1422525b8508c651ca9a361dc3d824e544cb0be97947246504308811221965f87b13926c508d722e5e828c452ca21ca39173442a45951b2965545b93313f4c49e97514251ca08d122e45865a4a2a623c5f95d22e20c998590c61b42f4549a25784a5392d2594b69592aa52c654d11224949693d2ba51c8b93715e50507032d231944093e11a6184dc949650c64ccb3a362fcc70c118e8f86085195348ccd1ca05fa360bf245232a228caf19a31cb18772a620c4b8cb0a356c8f895097a625b4ac89b196464a9898b12296ba898953312a886ba8e25e9e81c53156c31697a3e146232b18a393f2966245195719a919332b254c9e9552b631c94a7209546c8f9a21ae264409752b231c8f95b26226ca5a2e5485f92349447c6393e15b13928c4788d1534bc8f94b13f45c9693d2a4488bd282838544af30cdb)
(k 7 28 0x25e63a36ad88f11622e618b704dd2f25a4fca5936b392528e15e4dc56a4e1dc1b615a6189131c8b91924e8f846c9288513245d5b4a45f5330db1466b94109122e9189b8c30ee4cc4a91f344a790714118e2548b98224e658e51d44f8a9)))
(k 7 30 0xd72a4a30a946c529472829f88f066a5220412928ca941ca388f18e494528949860a350c52a8223649c619252865f9b62f648cad0cd12548d330cd18e58c99861aa620c568bf10e9784bc63a3641c910839524cc918b9092174928ad28227c9788f2f42945688b17a2445089f1528b88b88b304146548910d62f45c9253447285192e8f846c6089f152394b694147c918bd2dc578fe26c598cb))))))))))
(br 135
(br 113
(k 1 0 0x0)
(br 140
(br 141
(k 8 24 0xa98b113b0bb2c4cb28e52496842ca729a51c4785f2ee152b1ace2e6978b7096a3e61860ab619642861a8626a32c9b05187329a4e4b892f28e5387b1364944c86451f30c2545da8656c2a54933428caf1430630fa3350b09a9468f8c8a76276c182eccd17c9798e15f42d75135162898ae8498cb4d4b9865a5a50c8f88714331c4d51318b4bc989ca023ca329c3990b2a44d8669621ac3a8890f622c618af35c47c57d3332a5345697116e2146b8cb13260cd089b2b65452b)
(br 99
(k 7 20 0x286a89760e28f95b29e2044885196618692850c9293518651a660954cc6185709a4949d8959126084491e44c44c4d8b3256624669254548b8618cd2b44944acc30499669994d17a45d2f0912b64ccbd9310f64ec8b8930be1dcae91f0fa22c9599e26606b4ccb189b50c668244669362cc5e8c12ee9284d8b30e62ed2b1251f44587716e47d0b)
(br 92
(k 6 19 0x27c2141229d9762942449912f3944685111e2565b9661224d9170539ca8588b99a071394bd0e52041bc2cc9122e588c3)
(br 71
(k 7 27 0xa921645c4a96f17a47c1274cc28d5315e6094d27216265858a2e2662d88503ea762146123e21649828ccb4bc3d85d2cc4383e8530de5444c88917a32d130af09142c2c5570e627c4c8ad16e1fc4486d29a4e44cccb10a24a4e5150ba1ac6b82bcb31968991f22cae815d2ccac97b2e2659352ce27d612ea266a2865a862bc50ca32a617a60832cc145c45d3123e19645d2f10e72822c538b112e234b31466189b0c322e394cd)
(br 162
(k 8 32 0x11a28e494a1917102be9312c227e51d4d0a9292d085d0a94d432c7b06219cb18c327212a2a45996e22c5e8991942ed890cb2864e458aca13316b2053b2fe47cab92b0bf902538932a64e4a79252861ae5244949893f5f44ed2b13b184585651436241fa1607d2a4490b114427ccd0a326428cbd06521c2765998614632c57028cb342c458bd2fe4e4ab89910e30d6713b0bd4ad4d13b09d8ca25d330252f4438af8c253466a6a0bb0ee4d48596218443a2e608244588710b14ac28cbd0b145c1b5750b31ec33d4d10e146669762165b939186264730ab96256c9589b1964944c8bd19e8989a8c115a454a889b28e578264cb22e304c695125a51c5791323e4cce5)
(k 7 24 0x16716650cbb09693f28c9c887494619631165348b8991352bca3857a5e25e335130b3395530f62ba4b4cb15a2c228c25c3e87b1261ac959662544384b9862ce8a8b085f5ac2f4b0a4a1669784cc58966a185986b0a31d458830b026584389521421c4b88522a3b84ecb322a42cd715147c15f2cc4b8b7302264a7a924c4968873124743d88922e47c95a4e2ae1ae5188914e2da65865a5e216a8885a2a2f47292710e47d6f0a99664d48e93344cc1))))))
(br 152
(br 141
(br 114
(k 5 16 0x16e14e1263e9431a21d44585396e26aae89e94a658b113d47c32d330cb1ac3d8c7)
(k 8 24 0x8b8544958c632a549332866587b1422bc0da2c45695251854a3e23e4d45506194e2a4b73044f46b053a7a4d89584d93b286204958af28a49461a6a45ca495f266668589252665148f97529a1cc4292d2725742c52f246095544929391325c48e94d5242bd1711a27a4d8fe09b23e4cca72f447cc705f06b31c5449fa6a23c31d490a352c3353309d9968b865a860cd2dca58990fe29c9b0a72c429c5d02a4c10d231a461363986695108b26432d491174ccd71332de2dca187b0c728c6b9752ba1cc4d97a8588b8c11865449985f16208d2540a92547329c378378e226a3584296e22e2e85483ea2e5885f32c29ccd061a2e5cc57d3310a9589192b2764b43781ad674cc48d5b24a30c499431ec1ac9590b47c1ac4d98e1522445089fab65dc9d8850b216e4d49513947c918710cd26c245251864b4499430c331c5bc6b28cbb0911622a4d1))
(br 99
(k 8 32 0x52c42d332ccd791d17a21c6693f494312594c194b19a8587d16e58cbe95927a2a28e8c126a2bc43a865345253b092976a782cd0b49c25a4749d97110e23c9393528a598a929e688304b345c2ecc305ba162965d9172669589d94b1ca59c689832c630c9f92b47c30c475332569c812250d0b1ca2f4a319a24c3892b08512a5d99e099a8a4292d15221ca58cd28e30421659a4a23c8f96535e2c2458c317a53cad0858a3182598c316e474a79172568a830c8b96724e28c54a2a33d2f)
(br 162
(k 8 29 0x8ba662461272c5172b62d2a498d2fe1dc5188725e4fc958c312712f4ac92aa210230ea89474cc53c48d1726649ca58b127251d3d17d25e62495a2a10b2cc0fd352561242b8871acc11515348f8cf12b0cb23ca59ca26c0f6858a322a4cc8f8af14e1dc7299a2ec14d2ba63d5b48ca193d0de344428cf25e16e4c88f1350a94e51f149494286524478710fe58cbe935305170a1a7a6195f12f5444bd1512328699891a8e19a29249c50d8924a608b7132858ca12b39449d23136214548bb12f5442a4cd08b176618939234cc4ac97a2a12a574a48972a22a49597125a19cb096327e2869a88b16e16e4c88f42c73)
(k 8 33 0x11d4ec9691510b1629391f126166b389a8b135c5288710b48c4d826a6090249497896a7652c2b92713d48c3053310a13e679395842169aaba0938b193323cb114e13c6188504f24c668a4a2a1163f850d3d48cc104f56c6789b45c24e2764789da924cc8b8cd10a2169f91f30428cbd1334544989b2ba4e4651172bc6883353f0b145c3d94b10e28c979512ba0369334f432c999652fa534a38d72865455913527a5943d95729a544a3ace52c49d492724541f52f13348c518cd10e6089197a5746891e47c4d8af2a409d952266478751661526094b5848a99672872823ce51174cc579395846793b2d630c4d90b2fa11e668d71cc958bb))))
(br 156
(br 99
(k 8 33 0x515352be4941332866089128e2be9289991653ca2a6a2f46895d27e2268e82dc8952c2dd7b1528f9492a60ad1accf24e24a24a44c458b724cb30a6a26ad82cd3311347d3d1350fa1e49b19f14344c9f975306564ad85ba3a4f4938a92a626d2d0cf0d144c3aa5e067aa2688bd0f622c2a289a4a4b4a591d17153c4751f2be2a49f9494544545acb729a53c21d1f1512b492a5627e304da95b2ba54c344618b34d44cd4924e2a433d4311326c44d2d12d23e95851a8a266b091b4ec08747cc185f22a6194b27a59cad84d8a32a65345487b26a4ed1b0de22c46d3329e0a54cc770a326a598b394b4acbb)
(k 8 21 0xb30a928a5391513e2669585b8a322ca894312b44c29c7511226a67891ab622a4ac539360851cc599272262843685391e28a54515115146488539132a448c8aa5a246a1aa612323a4b4ae8a720e4d4cf0da104438bd0f226a998a32e43449692b1528d8244872a6196598b708d86f11529c9128cac8b38549832ea8d9435449e854a8e2e21469a9595842365153522a5089193527629c4d5332e427a524358c310a4ccb0a368e85194525641c3e88b16e29c2883994232c9f2ec47411b61d3d0d71669994e27a52cbb0bb11eb5865a9e1462cd2511d10e4bc8913d27c524b29432b64f5450a90b323d1508e94e9f85dca79594d51f15323e5851308f30c1768d9152669598217619444ca90912e444c710b94fc12253a3630ccd))
(br 164
(br 138
(k 7 27 0xc08c148c2ed0b04a8ba184478910af5c4a882e82a12a168d1152114e285397a1762b2928e618266a8a0c124aa2b32055c8b42c499512d64fc2cd2b1862a65b8d724e60902047a1692a8e25a51493ade0b742c2354b17630cc71254cc18ea98d713351c9f860a8ab2847a762ae8e907)
(br 142
(k 7 20 0xb30931662ce5ac9295927e4f50b0c3b02918b091b30c494c70cb49cc100d74f496a36564a594e53cb78c7304489522365786088da6a4b4bc86529a4eca3861a7a2ccac97628e9786584bca7276304318c746c919ca09117aa892f1ca48c4097213b244969a212531ccf)
(br 146
(k 8 31 0x5885c4caaa22f417a57d512b659c3788b2561f4659071625d92310e0ea9692f29a2642ed1728e48851ab22a29e84acb11040598a6a89224082f4638671ae4fcad92d25641c4788114e2bd7113221c99899a6a5744d56517d45ca6858a5e51c9e8c226a03ac683a8bb22e22e8db4a20442c9a8aa1915f4b29172b40aa50d0b18652c519331944f55929a1769185ba5e51c4f45950b13d6546388728e2c4b88a591b216684ca94369452d8d08b2eca2aa210b54c14685ade2fa998c309751c9786591749c24cc713d48c5daea0ad25c25d3d13e0ea6388db2a4cca294d24e2ed2d30428c6085d98e66815f42c3a966489a216631c3f92725e4fc2286f13e224688af266164298cb0fa1dc538d7256264838489722b4cf)
(br 154
(br 96
(br 99
(k 4 7 0x12d2ccb291b1434ac938c3)
(br 141
(k 7 26 0x45c9985898613d09559ca72ec0d4af063176518658d715a28ca198142c2668b8c59762bca68874b430c28c8b2dc1810fa14c3daf211c5d94d10e28c91891a2e53891ad64ac839431674cc56952151266216a992a1d4368aa12b5452f05e4c3a7a2058114d4cc9d96522e668b38472d64aca88999ae50c3e97a26617a8593b2be45c32d7f51467ce5)
(k 8 26 0xfe204438430fa41c6b89716e2bc32c39431a8a5384ccb12964586595115c5446b10b1ec584999261625447512f0a591640943126a98438978872c449c750754b4a31512ca5d88b95109e2ecc305396225e4994325615ca98a32be2f49d94d20e2664b8a890e2ec6110b2244bc96a8e0a70f454d5720e3353d09da6645cb099716122c238890c35bc2c4cb16e11729e58858a465f4a98a312252c2b8bd11255cb793b42c48c9daca266a88a9a8e0b0a46c08cb12e51c9d9892fa5bcb494f17a196ab86d08141ccf92f2a29e845c9ea161969994d1121eca586d10e4b4978cd49c8f)))
(k 7 20 0x544a710231c9e8e52e234459441cbb28a32c7293319e53c59899a5a1969391711b1969186192350c59d4d15ab0859c8b94f584ac8d106a394a1979296858cc9812a24483348ba362ec6192b2162cc2a246d6132c2ecb914f166728ad0ad204b1))
(k 8 28 0x54c5b4a317630caf8aba1632c42cafa8a31cb7872a3649ca18978608b3535470c7102344489a313229c5696319e30cb692f2468b951095a1658c91899040a165e4a28c70ea25c669822943049111b2a6b789ea4e1961968da8e256a68cf08b28ea894f14741c31c3052324e51d2f01f54d57461a86c486688589184525e45d1b286334c112330c678bb1611cc6b4d115b244585d12a209198245d1b2b22ec39891654958a1832cc146cab9070c15bc304750762ecada8e091584b90ca85a2257516713d32c9588b9660d45b885af250c6889b2de14e61858946544ba851b2a2e4679022ea304c714a12f61cb59175344f5455c42864bd4d1026ccd28d114622eb68b0a1654533)))))
(k 7 30 0x5b98e8a93529611f2ce53c4d95b0ea5c44d51328e2265b95925a21c6187931c2c5454945389692f4ac42c8f0c355c4bce512f2a42cc518cf23e49c9990b4ec44ca390b25a4ec3689696e30cb29332fa564b0a860245352b62669f9465ec4a8a931cab87122a30c5ba3a05ca168f92b09129c5e8b11528d867a0e25a584cb))))))
(br 114
(br 133
(br 141
(k 7 26 0x312344528932325744298722e4cc24c8e982658b90f60c657ca30735bc14a658de22c182539761271fc4b95d232304a293314e22c5c8b10cb28c831421463588c9432dc50cc702648f28a4d4cb0fa1c4b58d112e2926086b1722c45b8bb22e22c638a163c58d5b)
(br 101
(k 8 22 0x2a214e4ccc5a3210c9384ba2a14eab85308f44c54c8313550c9688a9a22661fcab8970ba224a0a521524a43f8398910d61d436a324b48a89728a5bc930910fe4284791d2320e6af9292a22525153303e8ceab82f8a61454cca712934423ca7aa607712ea2a7e12a2665049f92b23a4d4a89226796622a0d68c8c4a86554898b311e302a289aade25c1cd2d0734a4574d110a13229c9e8a1a523448a957276549461662324783788f2448b93b2564749b89e97a29c2a4972941cc5194508d29c4b83884baa2505292ec23c4b8408bf87128249c7f12e23cb79322c24989d8da12b264a495d26a5d49d96151429e4b8b30f623cbd0498fa4ec3a8b32325441d46f25425cbb15729cb7)
(k 8 31 0x14627c23253ca310a5142dc6f25a4ec9e8610fa29e1025cc678db19a24c3087d20caf9331412cc28c974a428d49135246c4a8645428ca722e0a12cd1d123059a521bc3f93f2660e6358cf1b617c4fd23176a188b2be1168a8b0a3a45c9d84fca329d670ab946ba84a53f0d10c228653ca096628425c810b35ccb709f9452cccf2761669991723a23c459151b629c9911513b47491ab649c4cc0ea64d1923c4088c85f2c656c5daae302644ac9a12d2504b88b12c2a28398cd5444d51727a2669393b0599330c257c8b95b176b089a9264ed1d06f22e63891a2a608608688c12ba9f98f1b65044584f2a618222c498de16e3f8a1ad61ec678c74ac119584c119e62c689292ae12c5d88b0be4aca7a6e1dc1452b251835a52204a793d10a4d4478a90be1bc6694b28e1324b89350c3087d22e22d13)))
(br 137
(k 8 25 0xa9166658c712d0af19633c8f8bf1822e42e45093b2b64dc638c153d1d2561529187d0c72cc34428d3b50c6153328a06528cda9790a231c31cbd0a146c6087d166266308b687b15232cd14d4515274e417a6384697e2bc5992b29617e8d8a893328617c1245449528a28c265431454d54f05f57c12a5999e146344bd87b1161d44985f2fccb0b349c58a5218e16b4e43d84cccb5844895951c4095f1725142a451a6e28ead8a8af62d69589c8b90f69382fccb4b42654316508b1962a53328a9a8a795728a50c50d7930e4ad29031d614cd1b08b28a564408bf2524d42649348c166514c11f5190124a93023446089132c4b91f0d633c4d49495527a534ac91e21ca28b91422c44f8c715e20d17)
(br 143
(k 6 28 0x5d85528c6096b26e2644c52f29e45cbd96d2fa2728e89caa225ea086da3214636d2317222e9594529a2465992726a4a4a1933)
(br 145
(k 6 25 0x15516b1b69c92f2762051512f4dcc589bab616ea484c98225e8e8932562ec9a8b929a50ca288b8d146c2366092b4c446c4088f2523e933)
(br 153
(k 6 23 0xaa952b08b3a62152af8979a21d4459450a1a6a5641cd291a224c1b97e4eccb13133c4f4428bd112244c113f2864f46891b26458541172284588c70932bc4f92b)
(br 157
(k 7 23 0x2a97e5ac4f93f25e20cad95128245c3b94f4545a44883722e236b18970731b4b0829a6e0e64a4a31025145299611a4dc6311526eb6820cdb17e1842c8d11421eca794157c2524fc4189923a1f44b8a5102658b928a31c67a5622e2dc5094549c22aa99292e6524cb86d146194bd93728231c4a4b72da106af92728a2e4bb11b50c50d35)
(k 8 33 0x1570d6654b39792722cc4f88f12b264578b12be949751225ac244732de1324c4bc88536c12929c36c8f10e548a116227c57a6e26e1cc2dd3922c4a49c9762561b698a3a2041329794619628c418b316e52d5b098a562045998218293855cb72ce5a4bd9490cb474588a12be25e5248e9464dc4756b12f4644c55d0264d117e3048c93932d471292ed1b04bd4b32d410db2366388d85fa621dc6895b14e53c15c5d89a94a24cbd8652b216c4d49494e1dc2a4810da5142a4988a523c4385292e49ca58bd32c152659322862865f8bb0aaa080c265a864ac54ca513e2bc9696f17231ca29632ce8c8a28cb1521762a51b1421fc4f8c711e608ab8c19274c44987f2da4d4a091922d17)))))))
(br 102
(br 69
(br 166
(k 6 27 0x5885891b09f1645f8a316e26a5492b4a44a53d0b70ca8f88f89312263894a2e2329289c93361449d412e238d130fe29c678bb2ba4c4a493f)
(br 156
(k 7 25 0x12d0da26228a8c86d85b8c74dc6b82dc8944c50818aa20e24c45b9411d5710fe4cc1b6a0a3e06384cae238891062564288a10ea3696561448c2465b8da9588d88d4a42fc91a920910ad1c571176554948d72622843f8a326c2ec2651b14623c544db2822628c94918222a2a0a736c194a329e4ac8989927a4ccac9290fe1f4a92ba2564cccc96d2823044894f2769a85b86d49c718cf)
(br 164
(k 7 19 0x13149cbb12b17e14e54856a2e0d6a3a361374fc28ca9256918958c72d64cc4f88da46564a088da2eaa845d1b0c730c8f15126e6244c854a62204a09170c65b43f88324e56c29c9b36c494548910f6564a08b718224c959ae8a961)
(br 133
(k 8 32 0x20d6104c5152fca78cf23e55c4b9510b24642b87d1422c46b8a70c736c958bb10619945c958bb49c99896aba4d5250bb4fc4b49292b2625849a92709518e3a96e117494b084aa3222a244c71b62a4428ca0569b61f4509020814959908a16e36c998ae1b44ad3f16f0ec224650ad45c4a8a910a5849a9274a40be538a918e56c298992e60518d61d4c71320a68b8bb0ca48c5497e18e4941b53547c162548bf24a4cc4c85f1022ec8305690629cdb0a923e2dc5f9ae8d81f4408a70372c48baae4c46d9352c235c4a8a115224429ca784293e6086d027a7e8d83798e33c73)
(k 8 29 0x8fa8254494a2a2261713328a87f266a88652625b4a091f1228c9b60572b49516e56426e8d809f28d150fa25255cc31152bc498a122454d270aba521f46d88d2663a89144c4ed310932fc4ec8aa3e24a3f8cf31c24a16b5c5472bca796914e1fc6793d27e4c48f93b24e1f4969412b29588f8b10fe26c5089113e4cca08db24e5d83991b23e60825636d6727a5142dd55312232b68a111e8a86d23e4cc4a9272364c5230568c10fe5a4a795923214e49913454a92ba16224c5f89123e4949b94f312304a29272829a85685791e53c5f89516e52c938c7182b084a49b23653c4f8bf14e1d44693127a2a44993523e5ac428cf2da2ec998c12328b8e3)))))
(br 138
(br 109
(k 8 26 0x8c9410a9a829984894128c4ccb112e2a6ac97d24e2824e4c71272044bc2c51f21649d51051a5e46426c3daa261829c8ba5ea28978ad24e28d3115123215a9390b2464ac4bd3313e30c5389996228d2929215e11e6385894649c23d490f625c205290a342c35c7f09729c2464798924e4dc7908d01891a589710f224657a8a15a11e57932928988588c30a491ebaa762caa38b5ae25e40b45495a1529c88991919c30d2904961c4ec94a4a094a32a88bc9862a47b0a948c2c49c87b4cc30c9290210685809211a9c94e31c3387b2a4911312664e4710b149c62423d492f642c95a2e09529cc688328a14e8f8910d644c3097b11242c938539462049946c2764bca32162a4be8511224dc524549810921b48f89146c4ed4b2721c50708da3e29c4385111f2444985192a4ac1fc7b13e2bcbb)
(br 99
(k 8 30 0x2bc8587f54cb98832624fc44c4509b4dc2ca4a49c488951522fc3d89b80c219c41975234a08ad494bf11e2ce899390ad1645786d12a2a4494b70834fc4952728c5051f10b17651cac8a924e47ca08530914953313308d1022ec9f91f28224444a4a14144cb724c0c25186f24e4cc49a9e04ed2546c9497ea484ecb72169586154129e47cac8bf08a24aa99390fe2a49388326652c9587b2624fd2f08f15e0d62b48d88f28c1848d12e1069f88ca921465089d9132b64d8978f61fcc308f0ad30d17)
(k 8 28 0x17642c4991f0399860a92544893329c5d923049a6219c5fa168d8771291522bc9794f41c4792528213630c4ec8f0ce236568d719e2362a4bf1331fc2c52705b18691842d3130416caf12350446c839768b81528d89129e4cc1c4bb2a6164bc91f2924a94111e1dc92842ca90da2ec3b92524d190ab98212a2443c8e60d44685b8ba1761d8928ce1763d9290948e6838a907326c4089915a20c4793e20e12f2625f4a711e2b48f92729e41c4650b2b22849498910212a6087112f2524987f2a4a092506f2ec619461292a44da2614611b0415c4a320e624ac92930e304234bb11e47ca70a111e4c52529e44c44d33089a5223c979472923b9410ea30d39)))
(br 152
(k 7 33 0x29c518a91ae36c41837ade1328fa3622e968b713e53cac94108122e2a263941252244b494549436c644588cf0fe27c5da2e2dca0969091494a7ae202343294e2b4368810f21f433a365488d9b61c4678bb18e15a4285396e27ca79592824b53f14323e53c5f88da2e608949250a75144f8cf0c145c20d43127544a79692829a8a2a56858c32ae53497939)
(br 164
(k 7 32 0x1022643587528c6191711722453cbb0911b43f93b24a2464f8770a311a26cba93b22e574b48bb2b61fc4f94f25e2862344d8372fe1fc97a4627aa58969226d8ae82a51b2de58ca398712a56ca19372965a45d89136c998af0fe53c9789f5441b6928afa2e9f8cf41c2a245c9989925e59467a0e4fc9493d24a62d2b0db2469c8c728a50493919)
(br 141
(br 139
(k 5 18 0x53a524f44c8d717e31c2658d15e2ec1369490715e49c852ba5d442d253121c460891)
(br 64
(k 6 20 0x6185191a49c18e5fa1635c2549b27e2526d85190b1365c92b0fa26442d071820c22b44c96e25242ca992b18249c3887d1362dc9a9621b61949593d16e31c4d952244b595d)
(k 8 32 0xb71510ca38cab92b30c3487510e1444949b2d61ecc70ad1bc4891215e2848f88712228cdb0fa264b08a90998a10b91451304d5332f2a895a54c4b89b0db2a45f8b71330a34945092d1330da8c939152144284411292dc3287b31c266a8ad62c23e8998e226a4888c93213324a33e6389b12e4dcbf93d122a88a10be38c8fa56498232234c32e22a460d33256244db1ae2dcb127e5745d8a7099036d190ba5189906da32b093716e1eca711f35c264bf07d23e1acc70db4f411959d7133226447c630e2244589892de5749aa4a858509512ea59c3e82a5290a130c858b111a2a22a24e53521635c469466d855c5188536c4d87d13216444a5a1b6ae96b1512729285d8e214e2a4910db4ac2fc3d8d74cd071331266085d85194220e538752e25d44a52d0a71044896b0a31524a4b884116e60489a3226638c7103d92228d5d1351124ec9698d10e514a68c32560e4c127a26495)))
(br 159
(k 6 34 0x6d8948d6902518930ea4f4449324d4ca96b0a31b6998910a72c41ccc123e858bb073574a694f10745c9c927282968a198e25a918a1923272958c325e54471925)
(br 133
(k 7 29 0x24a16e28d352ea2a44c92b22e1e431c1745897b29614131ccc9690d220c5b8730f22ec450c72ae95a4a2543a889a6a13e3e8a0aba23e308a704912b504c11522c64c85c96315a8b823e6da822dd2909716f28d070b723e93a5a10718245c5c88393e9a89326e26e6389912d4ac6d896a4a53d33)
(k 8 29 0x679170cf09f18e26a2be99946534ab92727226456d1709b4f45b9372de9694713512745c588b384da2e4f8990a1a6a9984d8931ec4d5390894ed2912922e5485853512d33c4d9390da5c4549412a251d1913512913e9995b18e2449e8498ad1721dc4084b93620c4889f2c49c85045897b2b52728e41cdb44c3f88b94e00d64498627c4898e49c4b5332f62a44c894a2e8987f27646441cdb47c16291976051a4e31c9d94d44ca193728a24cc297122e5644b5191394cc9187f14e2ec94a4a12d26a4bc3093b0fa2fc8394f23212626c92a5225a8f861893893a6aa0850ade2828c8a0a7a276a795712f5d4b18a08c2304a313215e49d170af2c42c4a944c2a44b51928a4f4a58b136c5387f1764cd532ba2762c424d410ca19e408588e648cac8a725e1fc8f929176958e3))))))))
(br 99
(br 138
(br 141
(br 148
(k 7 28 0x931065f8952924ac36c4195a1263d8b388f17e688254932dc3186d89b12a6181363aa4a55414c890a130c988831761bc3689311e2a4a312b4cc2d24b4a59732ae594bf99d2bc8c8c32f22049d9451792344a92f2aa1165083597f5ec5e86db1e2f65f8a926649d13)
(k 8 28 0x9e815328d0b2ca2a4bf23a5cd490754bc43885a7618c1363444395b2be5cc978930d123ca34dc0d65743f8a92fc6f09b45c28cdb09b20c4dc8e9252842aaa4a5615e25e498bf44c8f8ad94910e20c5785ba264ac8f83f92a234204ad22e24c609861225d93303a88992f27e524a59450d1625712dc4888d34e36c5f8a397717130d511462f44395f0b711f22436c7117526ca48bf4ec4ec28ca12ec34436cc31fc44c44d831868e84746d4cc3444d9529c89689791724c45cc326e42c49423946062b9861a6609b59497897a2e216b388354c2a43449b4e424a518d11422dc4d8a922e20c619334ec0a342d2512e284b38b72b61368b92b1865d8568518c31529da3e9885184daa651c4dc99a765cc21c931062ce95816e49a4a89851d1330c21692af215a4ed1f1392a25745ea5e26630d3107f2a519))
(br 146
(br 133
(k 8 27 0x33c23cbf25a56c898412662f49b84f0e21bc0e25f81d48f0d2ace10c57c6724e44cbf2441672cc9111a678852b2282968338e65183792e1664987f1121492fcbb0a0a7a224a493717a1225f8be05197e45c969872448989308b2ec449591424f49f05f1664dcb711313713322c378610f624c8b94923c3f83f8752fcc113715f26cad87f0822fc9995a26657c60a5610a10a569b60a30de1465f9712b219411c8d14b69cb312e151644bb035966bd8519261763f82fcbb27c2fc710db05944c5f8a3075574ad0a11cc44c890a315144cb705fabe1669d91726e4ac2f87f30455)
(k 8 27 0x1362dc36d27127524cc82aaa21b624842a724644889394725e998a08b73041ad2b09da324e411218220c59d712dc5689123233c338bf28c50a82282464bd28e28e2822aeb898912227c8c8bd2de5794503a9a2978830418eabd844a7619b51c9d93d2d252ca099e4d8a8867a729584e4a08abae25b887055464c30a3a324ec9586723434e28e154b8acea09452560ea9c8650a209121d190a7af647c6311a2324e56f0a333c999262563452704295a5e48f8bf0895442b47517a6d8b884390230a9d8cf1422345c53908536c5444917aaca2612b544a093b2966745f9790812cc5097b030a429361242eaa22a25188b15130c2c8bf1d4224408932dc11a3a95a1191024497b17e6d84d97a07514215e4d957544bd8bf3441064d8af25667826ca115a339172924dc5d93f26657d29))
(br 93
(k 2 2 0x4cc42d3b)
(br 151
(k 8 30 0xa98ea9d89730c66c4485317e36c51a96464a788717a1c5512f661c8ba3e24c6793313319c57d3f2ea2bc1d5271521862cc958cf1a224c5b8a317e4d8c293b10a09484da761a48f8771060ec890af24cb717e6888f12909b344248af30c1848d0baa825ac298a8a72568619b62a49385b857986254548bd15a33d190c31269582d87317a06b30cb71b62bc4886ac75186344a3152272b78671bc5d46d8a925a99a2628226659815e8ca264ccae94b1425c4a093f30c989171531c4378a930416e4ccc326e2fc7f)
(k 8 29 0x2cc94a9246423c0943393d29657c5695928cb9825a4a48b59ca39191194dc33a2649c23d6f5044fc59d13296554598d895e49cb795f11e2a4d116753c15e2855313625cc317e4c452c688a0838826c6b27627ca78aa9865b9121365e8911821868f84591a2828c85e8949124654709b47513152525390aa9130b323c44d3d2328594f1522269385107530c5e8870a892d1d49b91d2322a468a722fc6f085aba11242cd12be30aa78a78d12326191f4ac0e23688d08a2fc5e89b256524988911526d815e5ac9596e304468912de47ca3846b128986892b1225aca5ada4745ec8f8c10f623c5f8a3296c188723226c5495f2924fc6d92623e2b442c09dade8593955c9eace5eca99491594fcad94f2561dc578ab97e24e3d88318624c5491f30494a661491d45f8c345c2a2345130f64ac3394927e24c4599e15a42c7f)))))
(br 93
(k 7 27 0x25a1469991f2b212723211f49ca34943693f1522a257ca188912663c4b96f19e27c9f8a12ae4b5330852cc45a1626a4b54111b5346194f12926e53c8f96d13e534ac9192822a51708ba5a22ca89672b647ca691924a30ca79414749585186b1065b939)
(br 142
(k 7 24 0x42ca88272a8a522fe718912163041ad311332a26d9352be1a2a4849a56216304499792664e49497e49c42c94a2e8d889a7a24a0c28b88329a21cac8db28e4f45b92925e504958c3272256998fe2724a48b87f2a4344938a929e30c5992d29a4949792b2824e53f23e33c54519)
(br 141
(br 96
(k 6 23 0x4eca58c88ea49ca692f0c221c9c9461330de4bc932846192b106049a7252ca30a12dc939532ba4ac9f9121465e851a920c347cad10b4f444ca915e1263f917)
(br 113
(k 6 22 0x4282f5190d6554b494929a4e49f9311191224e4a18751124c4a34cc244b91194944952d0f213b464bf0bf14a214969352ba4584e5332b44e4c317524a64517125272544b7)
(k 8 30 0x8f89d8b909695b0fe4893f2764dc6897d12a1331a22f44a94b12e48a6212a6d82fc9122c4b5715444c4a116e2b42fcb289316e24a5c8ad10aa284c4854f45242fca485f9a2a88b715a4f53542c4b52f18604795a26a0914d4278bd1c468946112468a147c938b71369c8494378b70fa4289b03892544c5084b4c19930aa52cc094712e13d130fab884b902186ab86117a1ec9591215730c9292b17e284a293f22cb0824a389330e416e4bc854ac858a289e5843d896882204509264c49389584990b06d30c4d8ab89e9688d0b9514af93f0b747c224a117e1ec3a9a21422b4458791fd29059d0b494b28574a3244958830a1a1624c5f8af4cc2447d16347c619272728c85f89b91e8b8898a30f636ca4831262464b2818a2e1290d22448f91e20c3e8ad0f64fc5e95f22e68c5f93b4cca9)))
(k 8 27 0x1a233c5d52d12a5ecc180f268840a5a23ca099e22c5b84894542d1327a0915455d27e28a56d49085a828b84c41bc6888b28ccf11e47c9f9490f62dc29e3448ba261ec894a44944b4aa93926a1c4b293d2ae2dd132964c52b12d2825ec33ca394f4a43683b27a52c8fa862525253b13525642d330ad2166d867a320a0a4a8c896828c91544a7a5e2dc5694b27a28a899352721e44951f142718928ad0398ad2fe4ac4b89f1422dd2542c6d9292723f87185b92d4bc8996b29e4e4a486f1a24a4a905052512a4b41d4bf27e17e4b5490752f6594479732661cc2ca3a9530fa9b859a8e58c8989f5850b05989522e55ca787b0e61665b8a115e3a83a8c62f42cd3314621cba8960b3524969514ec4952b29a4bca1883272464c1)))))
(br 156
(br 147
(k 1 0 0x0)
(br 150
(k 6 29 0x2aa50d1b14d47ca79b64c4cc96f2c25649492b2ba4d451ca194f27a47cc12a61dc9f85b9165042ec9f1c62cc0ea6091b25236ca09611c62e49894348c47d2f23222a898d1)
(br 149
(k 6 28 0x15226e14548c9b8e6124678571321825995f27e30c285290a736c4b92f09744c8f854a368a853a6a2e47194f2ba344a0933)
(br 104
(k 1 0 0x0)
(br 137
(k 4 12 0x17114125e244a28992b22a44f97a30c3291f)
(br 151
(k 5 22 0x5ea36a987b126538cb2b24ec2f53320e2248e87d26e53ca08c32ba5248f935)
(br 89
(k 5 19 0xb7171312a494f28e4ecb693f30413f46523244508db23a4a41cc8d26257c4d951)
(k 8 29 0xc11425d81466d8c11425d88509216cc49534944897b27a4cc3794316e051a6a244b1873292534568655e4d089327a23cbd8cb2a64a417e9a88f1ae9995217e4cca98a11264947d0a727a4a4ae89324a578928a926c494990a314236c6b8af05d97a0532a49f1292342a4d707926cc48b695e36d232620610d62444487528c3f85f93f2a25ac9e8d1a3a4cc4ccaf9b61c4bb0a32645ec5d8a10be36d230919765b86d8a91422dc4c95e4a448c6d929312176578d72f69285e9368d854846ca932c8f0db07b1821fc5b89330625cbd8bd2c62651b11e8fa2a1b647c5689b1322ce3995713b4fc6589f0bb2bca785da82152149594428750ca6098948c28c8f46471841c8c8a32f654c478bf46ca08af30c1371365e8490ca1769d84dcbb4fc48d3312635c1822a499a3627c6789711b4fccb14556452d41054a36518658bd23c5b52929e2368fa2a30c2324288aaa25b4db2ba4d48b))))))))
(br 138
(br 104
(k 1 0 0x0)
(br 96
(br 140
(k 8 26 0x13f05155d27e9193355c988a49454944fc98afa216494bfa560a297aab96721c55cbf1452764fc95a4e2caba92f02cc998bf2c651d2355caf97f25e266a795b07f24e6592d2622b69d84ed2f2a448caba7e17a13e57cb327e4c4ad94f24a2fd0b01ccb35d4c196728e10e918af25e9589f986a985788125614657d9912a1122823a97a30c548a792e4cd1308f08f59c958d715e21c5f94715724a918b3b1230c4aca0a262169892f4dc28d1f0af0b393b26e53848a16494bd30612f14e5e9965e46b89d94747c10aa29514fc204a4962132204388852fc524930bb4ac4bcc312f44d1b)
(br 152
(k 8 28 0x2fa1669f88f0551ae5756f15245cb187f42c16329ebea1652457d652822eca3823d6b18d494a395528252c5f8af2b6a991d13f22e5245788b2961dd374cc2de55c6593f495a505895723c45d25296196a497526e2a432d3f05ea164fd6549c29c515172de2a5971272ae0cb2a53b0ca204afb122b22b249d574ac25665a5e27e2d69392f5442cc9396e24a8f8ab98605f4a92542e8630ea2f440899624ae9712ca16c49853917474c688b9224cc0e632cb98970a722d1709e8e64c88f11d4cc3a89fa7652c29cbd08b12e6b8a99335bc29c5d97f57c5fd3704ccbf32a4745e8971328b8b129624c9142c27a8b95e0a75e40e8390c6154ae95316224c968910ea4cc5bc478832b62442a53f1162fd0b08e1743892528c45ca895d0bd57d2f08b11e25420d0b11d35c4ed1f1492fc968932dc1172eca89652a42a52f1022dc99a5611617f60c958d72e68b96312f28c4bd6524a9388b8b730d1b)
(br 164
(br 141
(k 8 33 0x2fe1464781bc85afe49499854b1e2b44b84eca928c495510a922c439962dead8858be2ce4cd070f616245c831452ec21c21d1714e244929332fc2a4af0bf08e474c3a7e25a23d5f0a92a2aa82164583712e28d8923a4942bc9949c42caf8b38bf0fe12a2f8af10e146569552a4839515e4146858d60a72a432d172662b45f8a31174fc579ae12a28c588bf2f24943296e1464744b88717616c578bf266244aa8548990a21e43489115e554a884d0aa3f8750d62dc9306b9461cc2d89716e1540765189110e5e8b10d745c45c499550d64ccbf12a408515554ac45cc3)
(k 7 22 0x570d72ce1522ed370bd2cc4b51719615e6185491eab9993162f69286348c4dd070b357c489511175bc4aca5891a8a2fc9d85d8a9a96654514bd2ca4ad2523a0cb59d3720e17a146ab89f17e20c498cb2c641c8f1ae0d25149742c45c45c658aba8211e838d728a2829b8b79164ed0b24a99822ec48bf42c3d847a9e58caa94b24656c505372764ac4dd1d08f5942aea096535d27))
(k 7 23 0x2cc8598911e4749e96312e2bcaf816685a4a5d8a382f5534952713f145494c48af23a57d671862a6999552ba25a4f45f95b2aa53c575371534fc54c9e94f26e938c355c04a9289297e27cb18950bf48c1652d18624c9ba261464fd1f0af1962669fa0e1375752f12517e49c4398926647caa93d12524e4f48f98914e2bc3fade24c32d0726e1264955f1864bd17))))
(br 141
(k 8 32 0x13638ace136488a30952c42f85eaaa0d66d858a2e0d61365e86d14629c3509b5e420c4649b14e57829cdb167464bf1071461b45f88508b24c578bd164214ae94914e292555753124cc254b12a459c49c2a62148d10e49c339525f9192a207326e104278631261e445887266548fe52cb588baba0baa496513f4ac52d5f1864944fc5497a12b2a4ae8f619629c9704186d4fc3286b136174428c317e254a30bf23a28c9f9b610b24e8b9490ca174b595f1864946d92b2c44ac1c4bd25217c9296e2521528b8c31b629caf4c454420c9f8b717a989472568f82568e90b29c5e5290fe4dc8395d1b14cc92842a2e47ca1)
(br 131
(k 6 21 0x2e628caa8af25a24cb19794a41b95d29608ba525645096299858cad94f55ca393b26e524ba8af0aaa169f997053624a58b75044acc30a0942538a4922142504aa967122574a48a9296a891f)
(k 8 26 0x5042850b0db1422c42446da825442144893e2f4aea4a27eaa8469664cc1252147114e2c4998bd1522cd19125216a4816259a162fc488b714e142244bd18629e5494612b14129d571b64cc5f8b31223d85988522e55494a4e085aa61249d95928e2164288b2e22166da4a5d4949171864ad3114917542c26c5389397b45c3789391658c494378a717e59ca787f2ae998859174dc5d56d16e04f45ca49524747311714955cac9535542d6858bf23a21429e85a2e5c4ad8ae14e0ae9291d116a88939532821fc8e94752c29e4fc938e61952b1532b222c9299128e1224c54510e2fc54ca0aea8c85ec4cd0b10b1bc4cd2729229c9294755d291751ac4a4b6989045a6ea48a7122252495451371ac5157918956425259a32919962a24cd1f)))))
(br 104
(k 1 0 0x0)
(br 87
(k 5 19 0x438c25eca90e21d4448b122624c5089924a244618a341c9888b)
(br 137
(k 2 2 0x5892b)
(br 151
(k 1 0 0x0)
(br 164
(br 148
(k 4 15 0x12d59d3314e554bc92b17a22c61971262494a293f)
(k 8 32 0x25a13d5841262c44a9614b424c5f92709132c32d572868b84a9992ec2a58516f5a49d84f4a931a8e8b5aa215f1528b93b2a24f5451812a250cbcafa0a928a49d2d2b445d3f15f5944ecb716b2622445687f2f4116b59462de45d333044c45e97f2f22fc9e9175d42fc4cca3848c8b0c6b3831ab61ac3989326e17ea18d712e05122cb70a913d2ce5885f94e658bc93328c5acc79172f4c14d42be45c2c4a887531a2453117a24ca58969466089928a4f4baaba0bf94e22e658b714b1ac1cca317660a4a2ce24a5f9b68592b09e8254a92fcc10a95342e87b14a1522d86715a27a4b88baea0bb304658fe2dc32c991ae22e4d860986152ae8afa560c12ecbd13354442c5f8bd12e4781b9b625a21c3797d2ca2c4a993b17618229abca6a30c6d8d728c29d3f0bd2a228d2541c24459428c4ccc1aba6083eaea0352ba304bb24459cbaa462d6c49710c14d44d52d03536d0b30e13542d251ae30d19))
(br 71
(k 6 23 0x910cb45ccc8b72ae1944b9512c4428792961b43da1617e5188595a2645085fc950fa216499811622dc3094b22e21cb794e1172a6162ae8a32d6858610b12329985eaa251c1f51f13524c8e8872a4448c3)
(br 96
(k 7 25 0xb12f24ed3508b306b285e93b2a254cc182f4a717ebe893342625451614b42f49924a048d670ec9f93366c32ca309526a2dc4fca324e5bc28c57ca71fc9b91f1ae54865a864b432c4fca72663583a95d1f42f450d3f1aea58998a3054c9529d352fc4d42a4a724c0831cd3524658851a4a15259c2eccb2be14e3f8458a7152194b126e126a1829d3f1cc32c971535bc22cd745d3142c6192b)
(br 55
(k 6 24 0x232658a31192148e8b726a51c36c508b114a1d4498b90e2224428591065c436c6d0db1f492842a2e1522f89b1168588b8a7136174d39652325ac92854aba21c398b117229449829ca928c2c88ba5a0f66d97e1b6958bd)
(k 8 30 0xa757cc18351622fc50d0b0b22668f89a8fa5c43a8872528c9692aa26a8b88ca9a1529e854a3a0b142c9e86d8a75844891f4b445d2b14d0ba5949e97913f266b097116129c286b49b617cc6951054a2e4291f41c2148b94530c36c858b149421620e9a91d0ea1ac4a94b27a2242e9955a4c498d2a25d4b595d24a464bd083883a5a9485489e25a5385f2564dc8f96512d4f4b58949865d4ae9250b1514488f20750da538530be284938298998f617507329ca932c1fcb70db6240d4bd0ba1c496885036827952658db45d0b1170bd1f41eca725628a45d3f0be534428f205d29d1f13f49461a6207d0652fc388570e61d4498a124a1743688925a3d823e859332a4952de25c528b127e26c42c852a62dc42cbd25645c8b))))))))))))))))
(br 96
(br 132
(k 1 0 0x0)
(br 107
(k 1 0 0x0)
(br 97
(k 1 0 0x0)
(br 77
(k 1 0 0x0)
(br 146
(k 1 0 0x0)
(br 114
(br 102
(br 109
(k 8 32 0x57894a2a54cb489126625c87823d154dc9588793e254398464610fa59899ac223ea28810a79668d823d152ac9d8a18b196625c958bb20c4650b1420fe554269950d65c4439650aaa86948ab1062443c931176204938b12be4dc1c83f93e1122a89505307f09a2ac308fa5983195f12a3885955f1122929393727250824c8c9661264fa161061ac99a768685cc5493d28e4d48c95648d0709a91e58c9d92b1192248d86b24e20c9b90706f54c45c8ca1a2e69189508d2cca890f21629a4f8989190634341fd0b2ae4eca88ab4cd1d)
(br 93
(k 8 27 0xb2a561cc2b91f117204b485f9565844793724e514308a291d4645049c9492328d8418154a129d0b0ab15e2147d08c89e8449310f24fc9e84723e1a54529a204588a155c93a2e42c9d9510f64551308f05155707611c9591f10e2ad1712a5cca896d166454a4a321ac8ea4615e4ac8591f14e1bc8d9495742f65392331a5a43093941c0af17e51cb592f1662d88f26e44c9fa525a415e3e9262768b87117b47c3b8a128a14e1f45b93126e2cc8f88f10e254948b110b45c578bf0eea084754522616eaba725b44ec8591d49c4ec97a9223a0c68b90b4650d)
(k 8 39 0x4c8094aae50c8685342d191412545f8912cc9c8a91321cc4393102cd0b1529495127a4e4a691b4ac9a85f8990ab1849893929a46c4b88725e8e9491122364792608f21a5b96b10e8785ba3e1dc17e55a760b3434b10b31264f8a111d2bc838a08ab8992828c93b14247ca293125243c2868c89f252224b28a110e4ec9c94911e4c48f8af24d2309514317e27a598492624dc8f877142a090f1228a89991d07d4348aa2611d1134644887329a1fc3893926a49c8a85795225c4648912a23455c9f0b74ec8f9432fc858a145c2fc498771622849b91f2861568b89f15e3780f24a854a162641484d0fa45c46c958e6156478859624988ea3e244448771422bca7)))
(br 87
(br 111
(k 1 0 0x0)
(br 142
(br 81
(k 6 17 0x7b24657c32c5144c8790d05145441d4108d0944e43b08924c4eca71191b648cb58b11224544695f0e2b784497e2f42acb7)
(br 109
(k 7 25 0x21a21e584b595711248442a66514a49390cb2722ad1910f1bc4cd2f27a26656d1f10d4ec4652b13b4d4262c49351122e61126591f464244b195712e3b8a12428b886887a32a989983ba2e9386244289111a1dd171174645093b2da49c9b9530d62cc589515049188f9370de4ad15)
(br 101
(k 8 21 0x132266112a78630e23e88544c4d44297b4dc3f8b58de47c11e55a1a21a1f5270891471424343993123e4ac872342ac86a3215f4ec434ab2561fc9e86d3125b49a95110a49c8fa820890fe226359192ac4690d23e83821d0d29c5f49d92b10e2ec538a12522cc4293122a5ad2f0248f62444489710a53c47a1e21a29a9593b26644c2151f27a2449888693112e548869132622242255f27a214a10a98891220d41e84d21e8c88508a1a4258ab0fa1064cca923c1f49e91f11a4c46c9154d517)
(k 8 33 0xfa45c24c4787312e0bd4e49b9532ae9a86129a49c3f8a92ac2586b046a2686854aee152af889a7608f44c9912b26659823c23cc72e656c4295f1528993b0e65248c9370fe1dc26ace89112e49c309331321fc509562264384b0d6b588b8de26a4f895a5e13531d1509597e1bc9392f23e454598f610d4ad4114e2760a94352f08729c318a08f615cb589b95657c9a927089464a28c9a2616751c8f13e08f26a1245495b2564f4b4a2629c8f94d1422329793b1572762c53106d18c28498abe23252c94935272a09151134844656b13d49d172ec0a9156514638b120c8a89994217d2b1325ac4796e2824e499a4618e4d44f86f2ae29ca791512e2a48b8b725e8782640fe4ca465b8bb13e08729e508c21bcb181fd4129e2446c88d24c2f8890e217614429e9d873112145670ba25c4689f3a64bc4399d20c48dc10ab2fc1f495a1a2828f82ad4123c28ea7a2629d07))))
(br 131
(k 4 8 0x2ec7d5042453313231c5193b)
(br 134
(br 91
(k 4 13 0x418498b10e21a43fa2e27c4786b1464cc50899)
(br 89
(k 5 15 0x53d2926626436d272263e84cada60432c95921504235450d227c488a1)
(br 93
(k 7 25 0x9ca860448a60cd1712647d5726e0be97927242276a28a79b622e4784494e12f08a0cc538874a4a48730c61b49392128a46421c890ae066498db15623c7d05e44908a4685711e29c3188728a464939210da658a18db0c650849d171264c41f8ab13e5149b88ba761ec90a261274ed6d)
(k 8 29 0x25632c948958589b6988a715613145c4a4999532ca6da3214353d632da11a5482868b95f2660ee2b84b9b65943f9963125343b9562249b86f29e47c53a4e23e1b6534489290c6096a18a71521dc559969d82453b1ac145234368c21dc4b8910d61fc8309492745c8a96d28a22e5493124224435a2607d08f11a5048a9772c620c9384b16254a2e16c9d94f0de29c3f92b0d622449c912fc1529481ad3b264898b11422242acbf0d2244a28f61124f86d92923e29c3587b1064ac9d98e11905f47cae94714e43c99a861b6b084b0d61ec22e18cdb4ec5054d11f5b45581d91357c5492626629c468cb28c1964c4185332a621865899162284449371cc5b54f1291ac22493044a2e4a5191562665483f94e2764189c8db1614a436d5b2321bc5388929e9385591725247c9d8832be29cc70db28d2f))))
(br 138
(k 6 20 0x135282484ab13b196196558659462643590f4a4a588b96e15c8f83084523c2fcc713b44c50423cc725e2ed231132465988b89149c2769b89324654c8f8c70892644d48f24e2ccdb04c8c71cc3288912223ca7)
(br 151
(k 5 16 0x8b8cb2965249e95b14249caa84ad1925231d431454ec4653326e28c59923)
(br 143
(k 6 21 0x4984a4db0cb4842a4830a144c464a197628abb96324608f46495a6211e5b93b45c16cc70d61ec598a311943c9b927)
(k 8 30 0x1212861ecbcaa68993316227c5653d15336d292da252b282acab93926e8ca8a0fa9385597614237889a7621ea68b71294c4ae83984653929a5845f93d14250c31845046a322b8a91565d93315311e1dc234690e22a4264478c613315c898a12aa5349d9350fa2aa349972ac2ae4488a658989621124f89d89c9354643887f1524cc2f92628623c4f98e2dc11a32d192b61dcaa94d2ae4f4558a18d249c50d3308a2c49d9b6089a32478a92ba5349e865a96196a18a19134c423c9909a9764984688a1765889f0ab31c5b8db4a44a43ea568b8899332722dca30126aba5232cba9892865ac9ca321a42285307d4c49389f2ba534b308982acbf4642d8a12860bf464a28a1276534aa88ca264f4bb1192dc24d2b45c44c990f61ac5990f14622e6d93748c50c9d93718e2c4418a31262eca70cba622ae4cc9189a604b192b14f4d4be94b28a28a9c8b0a4e272c293b2aa53541))))))))
(br 111
(k 1 0 0x0)
(br 137
(br 139
(k 8 30 0x13e2724349093b2322048f9572ec0a65d97e0962f92b13b2961f42d92b0c2438990890c21d43893121a24caf8bb32c4e43992111a2fc319191024b84acc717e1cc830474161474334e42ed354642444918e1d4c39231425a4af88e0e4196245192e25a4cb95f26a31cb0a7a272318584851764ec4b8a124e4e4a2a6209123d0b1311a442c9f2aa53459c9f89397e23c3a89708f2ec2284885e91e23a268a12763e84c4c727d210d91228695617a23a514b59692aa4cca6939242694418c732e57c54d4f2ac8692712e2ae858ab89f2fca191f0be2652905542ac3755cbb19618c2f89f0e608f32d3312e24ca90910c25548f95711f21c24d0d24e42cb1)
(k 8 30 0x3988790e2f51926418c7d2725349893b0a3a7212607d24ccb216a799529a29eaf863a5211e3889108f1ec1cc63a3247c9888790b27e9989883b98e9da3a16b2848fa4608c8fa4ac4892609e9d82f0e617c83023c3ea168c91b2d65343493b27248c9393125211e278872ac1264c4468731568e91925223c5307711e54831c2169486b0c6252638be43c992d610e8f93115623c3d94605094f42c4395f0be1d441855a761ec53c21ca1286464479263e83ead6196878a324647d211621324f89095f2161d4ab9290159532e647a320925482fa761522e91f2aa5d8999392f61c4a18972f25c4589530734a45d89095657c11e9995211a4383e93f4c493a1a0912ac3197319647c9483ea6a5345cc73286254869272a62342f86911d2a44cd3b12e2c45189f22a48cbf))
(br 142
(br 67
(br 145
(k 4 11 0x2dc4c89f14636cc392b1124c487919)
(br 135
(k 5 24 0x14e13d26214d1b2da5449a91926e31c9f86f23e12cb582e94645c3b85b53c36d070db4ec3587b)
(br 99
(k 5 14 0x57c7d132232498bd0de2565591711528c4f85b91723c2dd3b10d1ac45d1f)
(br 76
(k 5 15 0x1643e88125615ca091f11e0fe46c9ba2a4a449c3e86c9668684f52745c14e4accb4645489f)
(br 140
(k 6 19 0x8911e1cc4688512a25c45cb714f2cc5f420d571665d9390b336c2dd9307f2a42dc53946146838978831b623c55865afa21a51851b263645b892296a889f)
(k 8 23 0x53853a1a2543e8b30598b482f29d0d11e57cc9895ac65cc3096e29e44830a7a14f2ed1f01b4ab2fa2e6a88a31265388d28e47cb495f32c2ac5392716e1acb791f16627c4787d14c6d83e89399609a9263e95f2c64dc588790c623c4eca716e14e2dc730db16e5190d23ea7847c1f51b1b65654f2425d88d9b283851c9d96b41c399632b64c48d8b305da561850d0ab05da1a16e5591b4ec41d5f11b18ca388696620e3e85e049976868ee1661974ad0d54c6bc8691511b4a4588a911e29c558a627c2a65849b90d41c4356d2622ccbd92905da3e8a91b26a49c4f9b6a085d8a9a7a2828f80bcb71762248a87f4ac25623cb75cc282549452526d86592b14e6757d06125286846c94ae64ad270cb57d1703e8890a718c4689510a24c1ac972ec4f915122364588a10a609e2821f4bb1b627c478989525581f4a713524e5146312945c469962821f44693d1522449a9512cd4b))))))
(br 62
(br 139
(k 7 18 0x21612e23c4acbd1964cd2910b56c9d89588c88d5149d935272308478a747c46c958cb2fc23c8f8ab2644acc712b26631c418cb36c2364d52b1962646391f2242169d91f2d21961fc5b89312e29c28a524e4ba9451272244c8c71b68685392b2be4d4b49592624848f94226224cd9)
(br 133
(k 8 22 0x931962c21574a4a395b26a48d1920e1b26593b107284464a4937166268ab8525212524dcab82984a23d8d232514d08af8c286883aa2a08545411b29590f0276b9a0e484949612dcab84bb0658c2acb995320e29cba8a94642329496614e448378c621a6d82244b9532ec3fa6e1664ecd91411122faa495128a2a6b08d925255c4fc9312758c478b332c1065856316332c39953157434d193b3060fe6da56a78208a0a5614c6c8479192ea2846c86f21e4fc9d8e4a9e5b9b729636c6385854125253d1b4cc1531429f9960765b85dade1811762143d929152658c648c0fcb31472465ccbf92b0c64dcaf8a94642ec2f0cb4cc484918852664a43d95b26e20e9598e07e1bcc59771126d832c6f11923c23cb310d36c8d849a0e14e9b8538a20cb29c630cb57d4f10d25257c8d9372464644dc46cb72cc2ccdb07331c0e653889236364358c72647f11943d6b)
(br 145
(k 4 10 0x2dea09564aca293723636459931)
(br 131
(k 7 25 0x9a96e52ca3937122318d09b61b6498bf2b258c26a9c94f24e58c4b94725e20c3888d15236c9f8d0ad6134cb03689a29c4497613546cc6a4212126ac396911a2a46d9594ac19d2acb188d17e59d4927220c5b8bb102156484db11ea8846c5ccdb2ac5f893a7658c498b70b723636cbb6548c83f88f16d5444ec8c89a1b68f89596e30a8da82126234d9)
(k 8 25 0x998a78bf256558b2a92484d085ba522243b8499b22ed0d13524e2a44288da92504db17a094a1a599320d94cd3905982f2ee23cb70822f43b94e14e4aca893524e9d82565b8bf14949c4c8c70b729caf8d94346d89361c43424c2cd8d1b223c3096e22457c7712b1ec2ad3710d2562ecb688910a364bf10d36c9a9515ac43c95a3e1264dc3f8ab2361272ac4990f4cc49d2b1495b46c9351335444e51f112276a78434b3156504db32c090a565d84c9968693709347c478548ee25653cb314f11a6c88d98e1614e4949352b29988912736ca8a5e0b9a5622443cdb27e499410b0a1aa498123e13317686aae2aeaf8d917a4e519)))))
(k 8 33 0x368a342c1fc29c5d12b49c4c5330d922e8c893a7628429d0b0a718cab0a1216468951332f4434b10ee25c41cad85f10a45c4a93e21a4c86391e47c1cc8588514f43c4f91512e49cb309311b17e57c9793b2961cc2e88912e264ab0991fc434358aa2344a84b9661dc2164790d0a643cb383523e4c49793b08e1543585b26660442c67023a7e23c97919126398938fe1024b82e96621a3b86f0392ca4a82e91b454a710b21e4ec4a8931421dc4b8f60a70fe478550ab22e1543f88512e5085d11a2565e83996611e4c93323ea7842ca725e1dc389350da2249988d28ccb0b311e21699a4629224c4288d0e21dc4f89523e18e5044a95110a43c858a0a0e1266589708d524a111753443c8b89723247cbd0498de2c4a310f2cc45ca8927454db)))
(k 8 30 0xde2420a72c211532d0742c8d86f1624894d27214e8689f26293898a8628c14e27d0b4cc6383991524c4c51f04dc9ea16434a194d2724c5272cc4c5190ab0594db53d2712628c54883a6a21a9989094e4ac4c93d27247c1462acdb45421a454db30e4d4548931464ac99a32286638452ba1852f0ab166234548b113e5045e8850da4848f91b4a45b8bf1212ec4545d93b2422cc5f93318e4a4a2a461964d453a1e0af9569893b1122326c87d12a2625087712e2f44c8939350ce5ac9f88f0c65389f0e22342445e8931b24846390e0a991921a19848a5e53527048a321d48a9061142b8a08d91a49c87d24221a9d88a8e22565e98326a23249826a938751264bcab2961c53311a2ec5499606324e538891b22343f8bf0ae48c5e89913e2c5430cb47c13154c41996948868a742d17))))))
(k 1 0 0x0)))))))
(br 114
(br 142
(br 131
(br 83
(br 113
(k 5 13 0x638fe0fab792716225c5c87907f2dc2f4870b92ec5181747d2320d491)
(br 109
(k 8 25 0x1c91b12e23c219631621749390b11a4885888718c1224bd3b19c1f4bd0530630bd21c4f08619c499521223c8548ab0a920c4b8fe0f219d390a50872a47b07d08321cbb08f9061268c9632a61fcb90a117a24ca68a50ce6380ca479520ac1e89712a0ba584c50a946490854a721194e4a0891276204b925e23e3144a88d14223cbb0629520ac1e91f1761fc9093961c53ca088125e61c4b9192f4a3149272164106b9a3e1042889c94258c2847b2761dccd)
(br 101
(k 7 23 0x48818a489a557c8c93f1bc2583f1121fca88afa422ec5e8a68869522a68f8890b20d49c8a117a254930f60ad83f0f6548318fe858399763649093908624c7d1412c24e4af0578a31264dd3b12d126ce9190fe4384e5632e60a11ec8a88727e5ad530af18aa884393b176409211469781423e92d27a4844094f27e534978409526c84311a254498bb2dc454938318e652c97824c7d2f64ac8692e4645f8c510e2dcab)
(k 8 24 0x2925ba365188713e4bcb58ab04787b05528c24a16264c183911a464b78cd10609954cab25e5343f98e057ca92dc5287d2ee23cb594b26e49d1b12e464858cd5cc12d18c9096b11e5b87d26e52c8592714a3344b92f306a782f89f25e52453c9b93f42cab92b12f1ec5e91f0869514ecaf84fa165bc5c93f29e4bc8dac62c68c819c8314c42c8f13b28cbb15f36410e31c5f93f0832aca9a7627c479210c0a361e44a8cd0fa1763194b31e27c479510c22acb716224d39086a76484af))))
(br 167
(br 55
(br 113
(k 4 10 0x4793f28e2dea68bd0cb46c898509b231c2c53b)
(br 109
(k 6 22 0x9e93725e4fc3153b10a644ac9a508db129c8548fa09754cc8ada2829a85499a2a6588b909749c584879414642e4c713f292a885c8ab14246c9a90d0fa49ca8a4208f33d0b)
(k 8 33 0x46c2cec481dae614c3189328e524c991b0ab6dc1cc8d8a331620da32c61e4cf0a363c0c6314cf4dc97849a1a18a4385594914115f4e446d492321429a93d32cb292f0ab0a533cbd90f4ec46c3b05b04c4848d90b21aa38cd23e1526caa613c226559893165ac858a94fc1f4489510e22849096123647c9713b0ab24c8c8559221243292f11b33cbd1132762a46c91f1064bc810a999609e8d8558c518c18d631463343c96e14620cb10b12165c855859cab0762c4a893b2f68996b0fe27643843ccb31e2989088e1464192f12625ab78710960e6278a9ac62dc8f8b921a57851890927216314ab9562dc5e893b0619eb398b1061cc4b96b25e4fc8f08115e21644cab10647cb788f1622e4868ee1564642353b21a23caf92f0fe2dcc7)))
(br 88
(k 3 5 0x5c90b08f244438af)
(br 62
(k 8 27 0x24e5e4272558c71b621eb79631221c4cc98b54440842c47d5f614b683689115e2361b62ad271761b4b489a15207f32c911765a42510231c67c610a92649688da7213b20d575e424e17ac6af22bc5d9572fa684d4885b1216e639b123e4d44b56d132da836d3f5441846344d43419636c5b0fe55cc550413954c8d88f504a88c717a6c82ec4bd7309333cdb2a631c9c89915e2dd1917915e2a26389ca32615130ca84295614448aa2614e30c192f26a4ec612ea4e4665532165a42698b089724ac84794121a58c176a49421c4c5b1a31a31c5b989272282c98a0a6a5ecb190f5e45bc30aca12236c3f97b2ae43c408c754419e6d9932a631c8789915e2dd1918d1225ec2acc744c4e49d8bd26a7188d93b1392ac18ce3315610a107732c318910cb25e4d424d5123644cab1272e436c4798e0c246cb71b21392264b98a0ab25c509612d231ce31472bd21)
(k 7 23 0x314cb0488e655836c9323c5d8678bb196908a589da165c83152123ea9836cab19e2ae5d90610b24c6594b2762ecb70a53642ec8d98e29657847ca327e52cac92f15627e858cf0f223e5288f09e94a548858b954418caf15346428433d5144c42ccd05198a488678bd15e434419b211a44c6798e4c8e3))))
(br 160
(br 55
(br 99
(k 5 20 0x19e2fc399564fc4f98307620c5bd2b11b2f45b85197217c42d630a323c1024f8519566d830a1a2366c8af)
(k 8 32 0x2551b07612c5e8b10ca2fc4ed6721649c2c9371021062fc731724fc0c25596e2362365b8392563645f8fa2722dd0d0ab2766287711b21c57c970910a32843090d1625784b8910d66bc528af127122524858b714a46d2b02757c2ac3b0a363cb584f0ee3d867848a16b18a894d2b2454535531b25dc54c86b0e15654ccf25a326ab867a6e2564089f83baae63c9b9c91534543f9b342c3024fd3b2a24b4d98b72eeaf842915126a3855d3b5841f4558a516e2be9d89718121c33cbd46c1ac6793728e16cb089aa364341c4af25a2dcbf0c4a7657c9b8af26a51c9f9912a25b48ca726585586321625c5c8872ce5ac5b93f23c4345189347c4f84ac55cbca6e9f89fb5e624da9992c21274ac3595712e23d6f2161532c6b7a361561563988f0c64dc5191921649ccf21a15124ea9a3e23e5d4b10610a32041f82912646c8c90b2e4db))
(br 48
(br 109
(k 7 20 0x1570a5956142939224ec2f9630e623423c2ac7f17a63c2796327617c2f45287d33ca907327663855927216464b785f11e5c8aba1a0cf2acc50ab92258847a3e14a1c49b8871022c43b86b0e643431c8f0ab2e46291f2ec0e2464930ab23c438cb1b432ccf92e35e524868cb17a2ae2445098a24d21)
(k 8 27 0x46c2f4b724e4fc4ed0b0ee2c4398a9102122338639322ce4795658c0be4989115e5c8318b70b731c408429322c4468a91724188712e0af2dcd58c72162462bcaf85599e429631231cc2851b272908558af4342bc9d8b712e1fc9384b0e621c529630be3d89b855a422e48693b21612142d5f13b4fc29460c5c94263857891ae658c6794b27e478c79633465ccb792110e4344b8732568d97610e2dd1f03b9764fc3d8b11522349594b2be4ec3f8cf07342c488993142dcd90931612dc2f2489565ac54d3f0c54dc2ad0d0c51564382ac7f2c617c4b8731264dc86983132234629422ae4846c93d29425c54c8d9265e89090d2ec13b54c7312b4dca390d296578868bb47ccb))
(br 88
(k 1 0 0x0)
(br 62
(br 28
(k 6 25 0x364284284a92ce2544b87709333c54d3f0a90b42543b10e29433caf0ca47c5e50d32c4f82857936c4dd232a221663831c992e42846d89f0509066784190e0943186d12e254499212ec42c5b8b913e36cc5)
(br 18
(k 7 23 0x30212e1565488711e2e423cbb0712944f92b21633c4d16e6842bc5b8bf2462ecc50a909f2ac1c4bb10e25cdb05b9964b43493708223c9189f14a2e45e865926122559391fc03b2ec244db161104434cf0af1fc2445482b2ac4d132248388678bf17236c910fe164348951324e46d185484604c70413643657d)
(br 8
(k 7 22 0x4918d2bc428c50b224c1e895132084408429b60920c8214a124e6646d8690b26c40c98d11a1244a89916cd08508ab04d27cb78558a133c2acbf12a264911752ae4b49a848b124e49d92b196142beaa22c23144115308247c678592325bc9189f17a2bc5f9b20c5624a89391b2908b390d0424e45d97904c86723e4dc6d9755e4869492c250921236104c7)
(k 8 24 0x21a2ee5d8810b22fca885d9721426d88d14a10aab86592b2bc32ca90a1126558548821722ac4098a1b6248bc88f9421423692b2ce1512ac7f2921041c4c51320e24985593b13e4d45e8930ce264369b12052317905595249c8f9b613ca88558a62343b8cb12e13e498b90ab12617cb188d2fc4c832c4d2465792212e4e44990d4842ec628b715e0a118c7b0909769188f0bb23256cb38c506c32c8caa20c61fc9309118a16c368af14a6784fd970a124c3b8af19e0da3f85908a484628bca92104ab0912647318d13b434b096710204b55c2851b21619648836d1b48c46cab95f17e21c6d5e49080fc490b21c4958fe1422449584121a679060baaf24fc9c88729620c5284131224c328a4a36544b685798a47ccb2465bc8c88f3642f4c7))))
(k 7 23 0x28ccb0ca0fe5b93f23248c3d87712a20c859670c52565f4b793f23648c4a85916e54859ccf2942551f0a54344f88f0a107f32cab0912366384ec31c9342c8d88f23e5c89188aaa6156bc850a760e423d3723e31c6c893172434af)))))
(k 8 26 0x5ca164eca686584ec3f996558bd13e5bc8f90d18a23c5c9220fa9581969594b12625d6b26e42c6688f21a5082a655a9243c4f87b26e10648a4619e3145e89f1062dc9193721a6c86788715e48c5c8d921a2dca3032c5092d2964d49f98914a39aa24345c8e20ab1429186cb229c85090b17220c21c529965ad1b15310e2dc6692b11e46c9189f1562e4810630932e654c8784f10661cb388118a4348d9961692dd2b0a516e2bca313e07128c9d8af13e5643c89133d610525232844a81511850b524508a527262c930951ec2ac8114614623cd90ab1224198e02bc714e42726390f1464ecb4b02624c8865ada5ec272659692b21f4a95e4af8950cf61c33cd9123284ca88d0cf3140399b24e4cf25a51c9f84fc910cd284ab2f6bc88c902276ca88f5445c80915e4cb0c71f51912a314668a11726550b0d920d13))))
(br 101
(br 87
(br 134
(k 8 21 0x36d3725e55c598832a632e9391f0a2a822dd2b0db56436d1916112f1b61cca7166a5848a260914645b83893b1412445049934a0e29c9752a4272c89a52ea4bcab91a29a4e53116126218a9c88f14a508584a91ad4e4ba82dd9753454d8328a19e1d8770774ec614db1394bdb107d48436c9da4e9989d80984687e2ac5186b16d2be464912c2a0830a9211a9488c8aa0a76046453924e908a09610fa525471272664858d061264245590a72666c8ca0d914e9d87f2325f81394c4d95b44bd7b14152c2dd850d92fc1334ed7b2964e43694710e25cb6ac22668794501d57c55caf90f28a60d890a59812eab095928a3025cc95aae2e69c98946427638a4e2562629d89729649c1bd1908d1b12447133a62418539226628ce8a08c8af2244712b2364990cb94710e184488a723e57c9d94514cb0829a622c2a086c92b55c14c9928517)
(br 135
(k 7 24 0x99a6226e2cc51d190c625c4887306d23c5193d2ae15745d5b58445d8113325268d510bda624656323e1515851311726e44ca10948b75853b13b2969a88b96126aa282dd6107d58c488cf2ae4bc1eca72622cd4904dd6b29e5348ba762cd21)
(br 138
(k 7 19 0x9d8242a7ada4d4388a94dc4ed2913b49c54cb71b647c9884dc62a9e4a4598db296978a591e27a8b88f937504091214ba93524ea994b322242be9512522264c893a8222e98956292314548b3142544988db0e66249c89ca5245ca7)
(br 83
(k 5 13 0x4e4a98bf12e4c4b98630a2284478b99af18a244a296729e4cc8fa9611e6d921)
(br 139
(br 143
(k 4 13 0xa08db0ae18cb699d2262a6b498925e4e4b58a1)
(br 144
(k 4 8 0xb086ca6251444d3d13d08f44cc5252266938db)
(k 8 27 0x12b0ee57c4d1334f46292f1762345a4d91811cca593524e1352a622698ac2235390a9a724ccb488d24e4d49793b2b658495afa27a1566c8a9a66308a98ab89135eb085909aa2656ca7a622344c4731b64ad1908994b2a659c1c92b18a4889925e5345ad3911a5a599018aae49c969390e65a4418891394cd290898308894649d92b0fa2e653c95a52b0969135364468ca2524d4be8db1224bc4695b2962ea9593b31257c62b061334f4be95f0508b70ee21cc68972ac9494f11eb082b0a94c44ac631612da96850a4e2624a4391574d4468b098a0da2449493117d55d19047ac2c48999574e44c58350464444d390ca53453d410735844e4958c50c6c19295142326bce0979584448bcaa61643e8a098a282515671131135854f11936466cada6208323c4b0a2ac22444192f2b6505831452729d86f17336c54c8ca5628214744c4292b2ce4f49c95f0e649c5cd33584979454a471)))
(k 7 18 0x50894aa21514d45085091a438692b22a2284ab13b3141c4cf0992f64ac629534641f45085488f18462850a6e22c468711294ec34828539232a2a6626e988584992ae4ac9687b2624cc18c379564ec3e92226e314a288f25254c6048748415699843916a68a9899ac21a4bd9692ae5145f454851314af84391a4dc284478e20535849c9571569494d13903e9332ac3198a4d4284cf2c2908bd8b3464464558d92454f))))))
(br 82
(br 139
(br 93
(k 6 17 0x491390e246c42d7924e4193d08b44c4486108624c47c8ca8a2364c52115321a464a79131214c47309714e508e3)
(br 69
(k 6 20 0x18541262254419452364d4938a091a27a3183b06c9332365491e21c16123c67863126104869524892114229c71889)
(br 80
(k 4 11 0x17509790a2f2b09561c47191f21a4e49888d)
(k 8 29 0x9e922634bd96d2a6224af91323e4344f454c1acab0724894523e6a486a32282948558c2256504d90912721c48d92b23e434631274ec4f52108f0ab99e5594f24e1568d8b09131061c44892e12e868ab9b25ad0b02f92930225d194c4214949132564ec869452724d44492712e468106999832e647c869130ee5a4be93b2fc318670fa0c66786111a2642621448c92f4cc3894f23e46c2f9266044d45b41ba7a1f429eaba820998920dd3d0712f624cb683726a1f5570114491c4378851b61f4a78731260dcd4b16b08770615f48f022913276988933322643097d30246c3e9b208f17e4654125e44c17d3108f2762691f23617e86839131364498868ee4882fc7321a4648f81d11e44c9885725ca90611331b247c9889734617c469832e6488bd048a7a2349ca4253824d291292364d53112912931652cad957584218895ccc892114e2f46ca1e2b2514a793b1b25a49691b2724c4e3))))
(br 133
(k 8 24 0x8f1211414dc5052709744c9590f14153c94ac21243785448f2c64ec898bca5212a504282678898be1ccb1883464c390f584c484dd575d4504970971f45852b12953ca90c08ab8ee49ca90e625d0d0c591e0de30227eb18a8a262245190d26e47842a9e29e2aaae11e938a7abe1cc4b8a08fa25255c868465573025492707725c464a0a7a6789b88f28433c3798121a50439897484ab086873252b093f0925d860487ac2244319332fe4648684929c2cc14ea08730de9e90d21e36453c8795f17a27a53a428d84c8a08319330f64c94730629e4fc6f21e11e3b86053f434c38690972f4a911212e3e8bb10f24c1bc86abe21a5382b9292cd6b)
(br 135
(k 6 28 0x434930479293265fcba93728a17ab595f4648f93d14236498a6653c4cc67b0e46c248db0fa152262585330a944c469211422cc8b12f24222c9707321a9d84797e166538e3)
(br 154
(k 5 17 0xfa28428a4fd1914248847a962ec90846444ac2104719214e5132ae4bc4cd1b3024c4a08a7)
(k 8 34 0xb48ab2d6514c893f1324e44654124228448a6618c33c710cf2341264596617c1dd271a51421cc489872d69589590e47c4cd1b09fa661ec418ab9a52ac2f981146234488a128a4848f8874ec4644688324e4c43e85b10e2849088b25c29a9987d0aa18c1c92108a52cb692712e5f8309651414a4bc8a124249cbb434a88388679522d6488b59b21662fe4fd511b263c2fd3113f2442fd972f6262584c8871166224a5abe2722e61dc9888910a28d612366791f4cc082678fa2324381dc9322c2fc47861116644598970fa2443195310e468bb14212621ca289717690a2612b4348f8a130e504998631b22ec45951236538558bd2a22a48d93f2666d817d290914846c93d2625448da5e1670ab16d31225d61236534cf0ab8deb5848aa60beaf88d1164ec5142d8771126443188b1b22347d1470c22c85fa428998b23e2845394126249d4f)))))
(br 72
(br 89
(k 8 24 0x15742cbb8350ca5585f11e21c10e1cc18d0b1742351929c12d26ea085142d8305f2828683184790e3888591b2f429d1f1192566788aa5e0a7aae49cab1462543489328a4349791b17a2425093109329ca5a6614117d4d098a6642caf8cf17a8784989394133c8f95f2d62d68691624222c23cc09534644a9150be5649889709321d13012d5b13d54446d0f08f25c6c8329268585050d21c8984dc478a72d625c86a162ae4391f46412686a5e11e3d811c6126e4ac209130a616c3586d0f629c318852ac25a4cca493d2565144693f3028c8851b20d65592717946c8a88a9272664ad4129a4bccf264484a483f21a22c8784f23e17c33c6722617a2ac8f92e0823d88f1611dc544b38ab0a617c8f886a1e44c9910d4bc7d)
(br 85
(br 154
(k 6 17 0x9923211e2c267a161244651317f2c257c9f8cf09a1f4398c60cf5246c8530d21328c84d12e2fca911224e0e84387d1fc5083f97a15412531)
(k 8 28 0x2c290b1a4c42498910a264a4890b424ac464d913b2662a44291b59424e8c8c64f46788929e16d13d5ec8c899ab24b44b952152af8891194ac08f4f56149c58423ad6152214931611544652f12f1269885f9c64851709713221ca087329e2f43e8491fc46c25d3b2b6292c4830a4e27aac8a7a5e224b692b0a62924c8a712f485150a093f1b2358651062ce4792f29249c3f8891c657d4d1332ce1314552b54426433c4994b45c22e51d192ce4ec498554fc23cbf1175348d8bfad614c4488b8c6232a795f0d92848687d242455131190aba66478a73264b41174f519226514498462ee679672761811852122a25c33c7314149c4f55b12d36433caba6e14158cc58531121cc8c951276a48b0a560a723c3511357c4554f19d2f223ca48532263e84287d2764fcbb8358e624c8b9130a6092538d906a50810aa09812ea5849b93b0fabc9af24259caf8d933a8d844c47ac25d46c8a14350b))
(br 84
(br 138
(k 6 22 0x26ea789baae5f57528e2eae094b18a59cad951362564a491f1496254125e2a629ca594f21e47ca392f0ee2fc3d93f15336c9da6222e95913)
(k 8 24 0x2da28252c44d3123d172c651c938b0a1e5ac9788b9134ec44d5108f1ec33d490734ac43c9b8cf28214c9587f14e6d85392616144c8797d10629c33c9f96b28e58cbe93d0d2998db1612f45ac8d08f50445cd28c611e3d847aa225e49a3216b2c29b89393708355c9598912e4fc96a822a6a88479b228e106c08beaa25241cca708f58c5845f15153c6049ba828c88c82faa64ecb387d0d2285131268584cd0b0f625c4987f0fa28e87898a962a69393b17e21628ca989353c45d2b16b47c42d3f1332829b88c96117e28cb189344c4dca690f12b544d90b5a2e9788c90f282061585170fa2ae8f8a8a5e2a66753f5f481033c4f5495050b26261424e85893262a78b4a5e2fc2fc19e23cbe84d5cd3d0a70e4c58a7aae0c62995f2ce262ad92f1610851714922e54c3092f09a24d2d1814ac89a362c21b142c23d615046c9651176845857529a27e9885391627622c7b1612629788c87b2fc1dc1087124d0d))
(k 8 31 0x22c25e398410a21248d93253c988c51121343284c86e43431533043c8c91f2a26948691711752c992ae53437847c3788f45c3987d2a258c6114d36c25d2f14d10b29eb08479b65fc8d8afaae6245cd0f14b4bd8308728cc51c64cc4d4932ea1242e88d91f11e36c978550da24c2ea2a53838c398812c25e90a22a3f8314978db216454ba87f0ba538712542824993726610e3991f29209a4789794625c538d9262434428e328408f42c8f92f21a2828b98a14e4b8bf0993648c8cf0c620d27))))
(br 62
(br 134
(k 8 23 0x624184c084d1755944b8989b21330feb092b4a44c44698914e4e4372a4282948612cc1524b8631292043d84b30620ca28398fe2ec4ac4b966388364810a91848f14121c0c259926025cb708b2cd290220e5612da5d4c484cd292be6249c8974c4104bf0ee514a48c6a8229c951291442cc585294845a44b88712629ca286d0fe1449095628216e8b89fa161fc9980c69c87f364c69850f622eac96118d504a49520845656515629ca10b4a564a443ca48492725e4dc8a158499)
(br 137
(k 7 22 0x3096513222e948731395e42a4d90a955c5850b0b3152428a7a361666284a48f0a7a725849726a264548a119e558af91f27e24c9a8e325298842c8f1320b32541dc8f2a4508d912622d330ab0634849990b11a24c23cb316163cba8378822643888f90260447c3f0b328423c8f9b22764590f5ac25233c479730dea793710246c53ca90f6142459312ec5444088b0492ec4485124224cbf)
(k 8 34 0x22c53087a2e4cca927e23c5949497e1424289d9761525582ecb74aca28948c22244c45490f3644c5211311167188792b15223c5d9592422649f82ad314bcc5046cc689a364ac96326651ca593f2da23c3b8bf4c4a98ab161184a29352ca225750c51524cc9aad618158cb99751c62855104188b1b21b44287b11e1dc4385b94258c538932969895155c4c49492111e29c71a6e2364cc6d9661324c4bc8612a256c4998910aa48a091b49c5446d8b728a5244c8510c25ac718fe25217d2d2948a08bb0a29b9810c22565088924224c87ac22c2a28c09b20c21444091e1562049fb122ea58ca89452424b821e9bac2a48a0937242ad84992933649c4296725a64c264b32fe4cca997330e12e0a24788128e0fc35a6e45c2155f18143d6b07312e29c33c6b0a24ed1b42c2ae8b9512826245992f1c68f89995318a4a4a294b13b50539)))
(br 133
(k 4 8 0xb0919117484408a108f3645d93f)
(br 135
(k 4 10 0x4656118a4c49088f1422f4458bf)
(br 67
(br 139
(k 7 26 0x37a2638c94899116428a08a147c8a92f12615647d1912f49c2425b8e60fc2f93511a22453853c959161168f86727e4bc398ab2f422c6d0449422541acab06d1c4284d91130e21ac9f98a17a2f850a3e60c16ec09c64b8285131c62f438c6f24e4a46d91b23e1c4468732b618c8f09920c2548f8e30d664c428770e22244191311e24cbb)
(k 8 25 0x2be12e17624ca31472cc2eccf316a78629370cf2cc2653f102bc8a7a960a34ed1f0a596647d2b24e1765851b0fe4c4a0852c8d8c530e56cbb9130a5966a396b23e4586f27611b2725648993d2925449f9422ec1cca325224c8f88f2f44488d89ea824ec2891f11e25c9945419e26493966132b58a122661c3793b102868599b621a57ca597310225a9394f11e38c3f91923621a6d8b31b253829d150a74ec5e93924e52c8d9870c2584409a30bb4346c85d90a978544992424c4a784a91f132184970920e63f84c90212e8c8a11b22365388f17638c454478730ca24c4c9611024296e2320a31531028994b112a789729a584c523622a5b847042a2a3f92721a0a14544997f2be28c9892b12a1bc9a919504ab))
(k 7 23 0x2644e49994f1670e2b096b17ea89a10518de5ac3b8bf484484410bf20423c4c92e032952bc88d18a23c6cb0222c2a48c87145c2a46c92111e1b46101bd5126e52ca92a64fc4cd5f3122668c85b2421b42a45312b28c8d89726a315310972842843797609533c4b86911a18cb58558f6184b3))))))))
(br 141
(br 137
(k 6 26 0x9a93129e17e28a9087d0cf276989351355ac4babe16653d3903f27633c318b129654ca790f0ae1c44689711e0854847d14617c508911726289c92921c4a4315212ec4a4991c619e264c7)
(br 113
(k 5 15 0x14e2842853912a5f4999472f65a4a28a51224ec938c5)
(br 134
(k 8 27 0x29c53cb388d1522ec438a7a2e478992b61f460c998ce19e3888598e1492247b28414e508bb2dc33c538d610431c6517e08f152a485f96e4cc5286d94231c53d0b0e2348152268420a68a62a4938a696ea489397e29e2097526634871132194b3169162484938892ca958668910b70a528cbf2f60b72c52b0b31c43385491e26423c6108f17629836d4f42c5248924c0b1194468a936664cb189308214c39a9e5ccb39371124ac5f87b0c22be3e89c99e45c2ad33216264d9)
(br 133
(k 8 33 0x1760be1372cccf5049488796e2fe9091714e0524cf23cb585f22c282214b336219c588a112e22a3fa6e14a3795f22e26414133d7b28a595530af966938b9a4258c4984283e91723cbb1171322aca711720c214a487912a2a4b28cf1325b853a764cc48466a52a78878a099e3582ec6796153c8902fa8252cb29332d6638a496124258c938bb2762acaf96f16e242a78cd3221f5670489492ca6454f2d619e8b8831724dc63867ac64d49392d56c29e14f33d412ccc396b266224d9)
(br 135
(k 7 26 0x17e4d45287b2d64dc308710fa4cc8b88513211648c9795b0c225cb587d22e264538b723c6395f25265cbd8d90a98912c2514cba9e234d399531e1574c45487f11a18d770a757c3e92d26a1ec9196726614c979371292666d8bf2cc524cf)
(br 153
(k 5 26 0x4ed311b25ec9a862a7a0e63f95b112294308912425dc6d9562c45085b94e63c6392f19e19c38899)
(br 139
(k 8 32 0x25a14e9593b35e67c6684c449a9e49cbb0d6176978b0abe28223c56d2d27667849b1614f2dc53c1786517a4b45889124214c629972c65dc4491e584af9275cc5cc670ab91e294af85328a1ac7104196e6c82c608f5cd4f242558d912b2f4398b12dcc587111a49cafa52053a622146c8733163345e8932dc6794524e9c8b49212524e4338735fc27210e29ca90ca224b59b32521c4468cf17a479630d624c3392736c0de11e16e418a51220b720c365732a42dd270cea797f2b657cab0e23262c64797625635ace2c6364948a726458c5f02acb725217cbfa5636caf98e0b92425b89114a1f49382ad894ac469350ab31449c428a614a3897e2562fd83)
(k 8 20 0x146a096713123c5240e2968612925b8c517a4ec5f92703c97e2855f53c504d88f61751762cc9391e1ecb5965256116a493b0913025e8a797e9b89b81e4b31522243796b22c5ec505270a61fc4695b1274dc4484598a478488bb12e2a45997e29e9590a1490c249c9d9635045186f10659c44b1212627621c509165042cd890b73349aa720f616c2eca102da62284b712d36c284bd09896e2f52b1391524aca09265380ca4799e0c72cc5bb020c75044894e6c4958891414e49902ccb725629c6688d4c529))))))))
(br 93
(k 8 32 0x18c14145c45d5712a9593d12918e5051520c2845f11f13e5844290d162668548a112a18ca708d1423985a4bc8852be9894b29218ca08fa11622e4ecaf906d18869314e44bc22d2b5cc55c585532ea25c319652a25cca0a3223cb73060a0a3e23d0d02852b29a2e452906256b38a912b2144495f23260c339212728b87b2d61bc4587724c5f93704194e1f447d1736c599130388b484394e4fdb125a29eac9351124f52f34616223e538b9434256d89695342c5610a74e410e869b611f4e54113b44c25e5850d4640c51bc8c9722342a8b72822281191bc9ba5e44c4f8632825c85514c1528694a2aeca844c389192624dd4f1395046d95b102bc9461190b747c4f86721cbc85f0e61ec519732ca5245094b2765ac458a522671845a460a94ac5889f2d664c5192327a29d0b)
(br 91
(br 113
(k 5 15 0x12f29a1566bd3129247c6052b2a22662f4b294929eb08b10a129c4ac792961ec638a3)
(br 156
(k 5 23 0xa6998af8fa2e4a68b0a522f43649914e1844cd212ce4d49f96658c435532920e29e89e90e2bc9d917)
(br 138
(k 6 15 0x16b14e2ea22ca59891262cc539562a25249919145c4850b14948d2b11f50453c5f91f0a14ac20842ca593b55c9912e282408711874c53d)
(br 87
(k 5 22 0x3e926284998c50c625c29a2e534a488ba82234459512429587116217c8791f)
(k 8 33 0x45c668870822f45053b27a25a2f4b293b0beb0871162484a88d911e5242566689593f0ab03f20d4f0be5043785888d21a10440921292284a70cd27c5e85999e26647a161514ac4f8a71324844084126a156868fa0fa3356313f14f1062f4a6a6657d9312b13f29cafb0229eb784ac90aee1668585335e11c3794927a57cc396b33e58ca095b51c09919e31c54a7a4650b34654ca39c130227c999613162569895f52c2e6a788b129302958b119a4c44ad330948d94ac6689f1164fc478d6256ad92116367d1705592b42ca7a76081117334908b14acbf16b29e43aae2824f52704655142ccf8693226043d9631624845098b14f4c48688717e4ed0f1292328f88b8bd25a3644790f2923988592b48c584142418730be5ac25c6b1325149fa56484478b114e22e5c88699a1eca88b98a143c45d3b29247c91a5e16642c5350f11658442c9993127621d5717e29ca3)))))
(br 133
(k 1 0 0x0)
(br 95
(k 5 15 0x99aa28997908b58423d191334c4544b91314343f95f14e504598e3)
(br 145
(k 6 24 0x1370469190fe4c98531c3d89d8e2684a09492422c47192f0899326e4af93b1132f4628a90e2244408b147c1664c8fa5349892b32a36c9990f)
(k 8 30 0xa785c8db4cc308a78de2a4a593b22a4d49f87d10a45ca8853d19031a8e2a26786b264364aba2e17a9d8b90a32a4434550932342bc5cca315356c7108a99ed088c8638968c2bc895152c08a885198e428b49734842649998a1562a4518f6146584284ab10a2e4b49375ac2ac31c4297d1461549b86b2962a26c99e6842ad810ab5ac4b846916484b32620de58a260131420dab693f2a6584db2a24d4a5917232a08579531563148a93b22e538999c649c119242869310d65ac4188b94b19a4d4a71332a4a48a5a522c25e8b0a7a2cc5347b14b4dc5355310a1330fa52c54a9e29c398b310a5589495b43c9395136c2628c98f2d252c6d87b35653caf99d25a5249b91f38c4c88c86da1a9588b85892922e5349a96f12e57ca29272962f496ac213287886942484a893d2924c4c383ea6e1ec4299e272484988cf29e1b651a2a0af36c468850f631caf87d24e43c8b8e34ed2f)))))))))
(br 134
(br 133
(br 108
(k 5 22 0x13f08bac24fc55a26156a28a12aa4cccb18e52434921232574a788b20e46c588b7)
(br 102
(k 7 24 0xc71564992d053c5324cae93f22e1265396d2b61265052b093514938a092b0e6514c59772b249d2d083104504b8a325b8538ee4dc4cc96853a764dd1b0b718924c6912b06d29cc489112e1343389d1522c4458bb1061c45994244c4cca195741c1d575)
(br 137
(k 6 24 0x19e099ac2484b89554a4a38c52865ac4a4b30cf2ec9f89722e658691162446f86f97225a6386394f2e22acc48cf1328a945)
(br 92
(k 8 27 0x1b60e61fc99915102184a79324989f0ba25c2ae2e97612f2eca28e2146249270bb1215d44c9553121c41848392150435a76038a0e3b8991264188b025c8f0be1cc518ac98e979661321c447823cbb4bc9993724e8d8244504c70fa45c40ab24a4688b7a762c49098109950c458970949465d883943232388a294146c93a5a12f23c690518ba5582d2298a30e66049320e1442e8410933445887907912e52c998c728a46cc49072b29d89d12d12425c4e8d218124d192ea1735d4aa93328290894a4e2422c5492dc4fca59552864ccb296328a29ca7896a526f88388a8518a711ea28a0aae52cb8a5e28a2822eca5a9e454c59812ee25eb1a364cc564528a0ada2ec589813165dd2d33a49c594df15f484a1)
(k 8 34 0x1a26584cd4513b2f26595d22e2be28a9f8b097656c638b099e27c3f9191465640ee2eccb2e6ab97f2d64844ad435044653716113232c8f13b13b1dc514a309a31c4f87f0ea224478b113b50c710cb6740e225c184c0956484cb18e6745da522b66883084ac9909595645d452ae4dcbf95b286a08659a22cc5884ead22768d8890d12c29088f232978659331664dc8da4e1bf15633c95a822840c25398e152689631622825d87f33a36c8ca0e52822c3088f1222846244922e344a51a412f504990948a08ee60c498a705da8a9587f32c4f88b1b614a24cab9432cc178c75842ed891894843285311224e4784eca546c2661fc49899a5a5287115223c4c8db2d2838529a24647d0b35d45844793f0de4b4a595f13e25c4595b26e224ac865a0ea481932b629c9128a194449891495f43a94b1169393f25e4acb888122e55cab1175042a52d149314a18932526f8a093b1764a4174db1a237c93919292a78b7)))))
(br 139
(br 111
(k 7 28 0xa2971284a08691261e49f8cf0fe25c4c93313e226548c516e18150489865a4e1a4bc97123e0cb4e47113e56c4995e4bc2844cd272ac32c4cd5312b5043e98929ab08899412aa5e45b8bf141584389951a256c5c4af2669688112b24425647cbb2665c84cc5ca8a8c850d195644cd29)
(br 101
(br 137
(k 8 22 0xaf08f0fa548c489c89c942b68989a2514365432aa1a29486507d20424c9123453494abe07d2a56113121c5b4af93112a584958910532a47113931250cb0929296296bd95514a256be8548af57c58498a9a2ee11a5fa6611a2fd451334b4438ae0b995f55c9c9430af624624790a91c5312aa1525091f1a42624acaf91a11a5f899114564365892be558508b0a5a5f4ba94329a554535450d211a4c496a7219e99812d312452701bc8b0ae21c5595e08714c3594325c2bcbb11e614c5)
(br 147
(k 7 23 0xa52624b4b79552b657c9d93f10e51c369752da1a4a2891052a864b4948a1a62232ba89795527e4c5ad16164d590a52625bc9d88110e2454d155262cd8989450fa51c408a12f25bcb395d22a5f4af92d29a5549f96b2364ed891330a15f4584d926266cc491b10e9c8584a594714550d592f215e515391434c4aa898a9a29a6353322a17b2bc1c4d94a553)
(br 152
(k 8 26 0x208bf01b97e34887a760ea6882b8ba06e274ab1422442843313329c2ac2108a14d2a4a088b14e2ec208910a91748a8a123412654aea12b23214c879524a4b888114257c468e212606e2442494a2ac688751422ec2aca74bc50c29c972662745088f31409d4e55928214a6058d25a5145595f2ea3e88c8c1922438b73123863122e62f8a6464539ad2ce3025f82697613a9488f0631dc50c508e22865284194328e54cae8a9a9a5052b05e49491520c8d0e21b44eca114d2c2464c50a92dc4ac7513b29c106a192e2ac106454632741042995f16e514558bf1f45cc870831dd9f0a90832744388f34451c9d94530643caf8234d91473154325a1428a85291922a2349d6e42341f41c48d25e9596115612b1248307d1424e88c9a22e63b99e0c62a44554329a48850c8d122464db03488a2ba5b88d4ccaf)
(k 7 22 0x2748d14a5353917e2444080c54ac5f8de634d38a6b125783ba5e5fc96957236266b0a8211a498579a20b8a6626668ada5644cd451576242a4628712f2564585890991cc4691507329420c4b93f22a534a595916d06d2dcc491518ab9a5e1522dc6289722a4fcc6a3e133145156cb95e25c4392b3129c8b6926312ab91b5044e54315325e70c46899a5a244d94ec27254caf3128c929))))
(k 8 32 0xd614e49c2e665cab1622341ac930b3aa6b790f0af4bc2ed4f0a960c2385594e1564585c8d112a234588d914520d4d13915e9382d24195e55cdf92f28e5fd434ac504a6a665b8670be23c2647714d2fc2ec4c4cd0a91c44393b02fd313121564099a20c3488d0e22c4938a12d2344a196e5846ca36232528910a717e2345798e16e28623c9c8872ee2a4aba8219c8c929172294b1a3e14311e3151b2b647c958bb2c22bc3151908f2342b8a19625649482c471252674be95f312284968a18a0a664b47f2ea296b0866aaa534286adab20fe9588c88f4e4a29570aa1732325795f12e58cb791525656c418912342ecc508d4ec8da5e1260a68d8870e61dc96a6225e939b61b231d13)))
(br 148
(br 111
(k 3 4 0x25632ca1959)
(br 101
(k 8 29 0x5840832943e88f5eca19953021e4558a0916194a911a0ab29490b3a1522945b93a0e21412ba9892114eb092a3424cd6b0c08a52bc4aa722661cc7f0678aea5e4cc9095e2546746797e276318db07717e4989b8db2cc4ecab04599d2a4b709ca82b588f93358c3fabe08b1a25483f92f2354d13b14d2dc870379522742748b11a4bc53845b3a25468a322042a409228c3088b5ecaf8450f229cbc8952945b9a910e234a49711024c82f6a9ac22a44c8d10e64e49d8548cf173262464af17e194468529a22dccc852a429985792f262484d916b19ea18a686c94358490b0212a40821c7d1b63fa4e04ed0f2bc8c88d0fe21cb4939344a6868a4e4841a252ad62d66d8b39315745845287f1325352b102ac812e2bca99574ec9c94d28e49ca90af4cc1524594d13a5f88f17b2d25d8a31332cc4c4a52e203d0bf254cf116a183b8bb17e498b590e090a4e65d332ad13)
(k 8 42 0xb914108b1062cc4c98d2f623eb49632925949693722a52c454a5a5e1724793350c2bd190816a4455950a34c450ca7aae0992bc5193b58429e4b5191cc27251899232ac82bd390e61bc4b8951544845c93b1f425c9c84f256184a5873132a68518f66d88c90e04c9665799e12b33c4c91a2a40cf11534499a8651a2602863095e2e44a89d13e25c9c8814bc599911612c4ca98b0ce564c09312ae154db1164ec5491333413b344a08a71164ac57a865f819a8c9410cd4aca58551529787b29a4c49d8bf2265580e224c3a9492e48c89511a1065295d0ee29c294a928cbb06d93b1564c91349c133334408710714c49313b2865d899a1e3222e51f12b5341522352b2ce1068f8418fa0fa2f99723243c4793313a2e44c95e57c2ed2d0bb23e9380b6598af2765c946364b7)))
(br 137
(k 1 0 0x0)
(br 109
(br 157
(k 8 27 0xab047ca3224508a189f22c18c9902aa2a4884c86294613c831560a7102519212ec5043898e14e0be41a6225e4997207128c4892f2622ec4b89b94e5782e4a74cc18412128d390ca1e44488129c388951061ac3b8c523619c5d9072344ac838e618e3484c8fa2da41c14128c499074e51f0538993151b21c2641c42347d09d2642a877504909332625289c853a825144f92f2b24c4cd0b0a0e4cc9ca4e26614118729c9c91a1ac256a08e2524bc96112149c49c3e8ee21e47c96a6657847c91314cb)
(br 102
(k 6 22 0x2bc4792d2b241c3d8910ab09123e284504ae8a157c465492643c8af892554265590a23f84887f19c4093901dc4795e53c67932554465071c447ca1a8a2c241c9c881166938479624c42c64c87b14247c9892b46c41c55)
(k 8 21 0x2664c4cb28a47c4f943025ca728633d272624e4ae86729e264b30911c41424891e2626389397628214e2724c94129433c938e22b650c8c92757c32d49119134aa8bb1192824784649328643c968aeab2b883a96214d53c5595f24e2faa0a4224e0fc8c84693223c7b07119e1151d4a724e1bd312bc14e5984b9322c4c50bb156838504378a715f4e44895e14453d5519e2ac1cd191414544c8c512e1e4504a52d62eca312d0fa1243094309e55c4892b22a0a34e4998490a313a4c91f14f5343498a2be50c5d15903123c408629222ed1903ba82338478508c529c3ea621321443e823e2f98a2e90f15611452a8a11950443d450e4232224224c514a244a30fa2a84649883f91926231d5f53c9987d28643c710af49cb9)))
(k 8 29 0x1322a449c9893b0a92663442ad271312cca283e8d08825d9962c44ed072940e68d96e1a24c4a308320e25c1150a149cd107d2a42dc7f2323155314a292a18418862564699619620c4f0d1264264ab15320e9982ca9d8974ac989b73462accb90709e4dc4c9335042ec83a9e31c4f8998ee15332c4f8e6133232454cb28c41c931331414ac938930d12644ad4f0532ecb32bc0b6266559662ec5085f26e26e0a6508f620ca188907d4ac5793b0ee1064c85da0e668df))))))
(br 140
(br 137
(br 141
(k 6 18 0x16150ccf17954c4396b2ae2c25e4cc9912564d54b0cf29607d265356044cd471654547653d067a9ea282a49310a2e4d10a51453448d262948df)
(br 111
(k 7 19 0x49c959732720bb2bc51850cbb2744082ed6513e5c84f5652144ac1ecbb4dd23091976c19611232ca6797d16509195e499372c2b58498ac95115128caf0752fc2ed8f30627eb89672fa584afb3609327d2d04dcbb48c4b92d19e54867aee2b2624cb)
(br 131
(k 7 31 0x24c9911e6387b0ac8be5d8d9085044af251d3f2de57c1f4cf2422f4266638ce2ca4a8710cb1ec24465b3a077244a303e99e254a90cb344345430a326e4ccb9042a664785e8d1172c389709999e6284d4a90c52ad4f10626a4b4518c71964f45e86793e5da1626a5ec558bb2bc32d6b1c61792ecbf)
(br 101
(br 133
(k 8 22 0x17917d2d62faa18a1aa24ac4e99e132af8a18d217c2554f09d24cab82e64dc9126a4c8529b216c51945151081264ab0ab1a453d210a31b44e91e156132548b208f26e1d4be92b242514911462acc50a322e5d8245511524a457c5f28e53c3a84bad612ebd84b94655c4296622e51c9f8670f616cc395f0de326558a318a126a184c8a928e1acb336e515330bb15f26e599a208f5e4514b30820fc948a88331cc4e82ad211224b4b29632be5449493762c5d8278a78ab27e28c2753723ca2a661562cc550ab0ab45c690b33440b6364a517645c4e852a421a4408b217c77)
(br 61
(k 5 23 0x1451044a855344a8881156132b0a52314479310ab29433c5d13321451c9992612645869122624ba939)
(k 8 26 0xe250d4f28a2a65f446983256454b89352be4f44ad452b2b58468a8aca9985188720433d3104692b0ea214a505d9261dc578b311a3986788d0de4393134421c5154725653c99aae948948528378c26042582119e5642a831262104571292622293510248443956624ba8910d24e45c49c8d11762f4969432524844c49115e16b2ae604c49214f455d9d36213d2953932a14aba8a19570ca22c4a8bb2be53c5f81591e5b4b78992b25e462afaa98b5a6a14f54ca593f26a274a18af31a5d4be89158455c0ab54c3313ac08578ae5e4c89350e2294228d116f4c42bd9b27227ea185297a262b0a8a0ab54c488528624af18c8f16f2a638822ca54c42625592a156718478a52f412223902122214ce93917a254c51212ec5c42ad352a455c4895917d5dca293a152688d22622fa9c89caae174b8857922344c48851322045e8a923517)))
(k 7 26 0x14b01f95e5986b0f627c3096b10b08525a27e27cb915f624544a509f2cc4886309333c214af1675d44a53521e688d917a2d633d392560752fc4693314a1ec4892b16610a8591617b50c6895753c5c4870a188d14333c3595e2442e50b2e625c548c504dcb3172488a910a22c499570de21c4b97a1664a442ac21723443d897106254810ee4c94613255822d531568b8e3)))))
(br 102
(br 131
(k 6 24 0x9ba160e6998b707d2e44794f2861b623d2f28e46d2d24e58ca98bf2ae14e5d8998d22929189995e18924497a3e312388e3)
(k 8 29 0xb70ca1cc63ae61ec6788b42d43025285ae64986928249c9a9664c42826d91e22a3b937021649ae65ba562fc2dcbb0a2a1643d8124612922a564a78b74bc6793531e544a08ab24e4ac264a1a46514c095e0c7a9e56c9592d36c988773025ac5d92317e2aca2a2e0c2a486d88f2562cc4b5152624884cc96a5e8f84783895119e2d6919792b2252a293d07d4bc1f44ca1e1632e6498872ee564aea8210422d310611a44c485a2e2ec5054912b2bc2569895147c5c4ac9314b425253c610e24f4a09312462fc4791f15e9996e25a48aae0af5049881bd15266978275414ac50491aa22ccb0a7238c2442e859a8a063aba8598119e2fc478a7a7a1295850f14f14f2cca192b14e4a515161514132859222822449492f28aa49264e41846388711e252878bf214584a79354b48f847c7d11629c999532465049689aa2a9888a92949d1b))
(br 147
(br 149
(k 6 24 0x9c9610e6a29964cd170cb2142bd7304e541102245172acc78659b65442dcd91395b432cdf29247c5ac9c8df4b43d8b32362f6b2915)
(br 113
(k 5 12 0x711f45397b1512825e9210a0a7a488a0a8a2625452d096a0ebc89792d45c5051f)
(br 139
(k 8 27 0x2242bc5705ea864782b95213215c651022744a8770af2625cc408990964cc8305731425cbf14e2422fea08c52ac54c9e96e316584af93f28e53c989431775144696f14354c911452ba29c559736242fa6293114c14aa088d1025b4b795314312214ca0a8a0d25b8a98691022244a8bf08c2a4471562ba2c8c615e164b78c52c26d9961f40e2b987d26268cc99832724f46f96321c5c828aa193d17a578a710e14c3b8ad9065b4b387d17263cc19632ec37d230978d15cc5c86913e1f4b39313062fd2d)
(k 8 29 0x25e65a9605c853a622fd2917636c9e96726e52ca48d14551b0d20b346c6d89d17227cbf94914e4891f02745ca5e2dd1550c3e82654317a60cb989d11e21c2155341c4a48395e15336cc19632e62ec3b88f166ad828653d2f4545c8624b346c32cbb12f1dcad8af17e1f5471652f61dc4dc23c9495e5d8429b61b65ecb917320441c22cbf1a211e6792f18a1dc910ab17e8a9310af20e6545498312a1fc8d891132a181844c90a344578b72cc36c5593915e2ecbd48c15e5645c8b348c2bd151152f48f9612fa32d2105fa4627c6792d0de3445391f15e484658bb2946c850d235144c4978772a65ecaf8d10ab2a62fc2d87b2865ed41137564a396128a5f4458db1664a533))))
(br 92
(br 167
(br 111
(k 1 0 0x0)
(br 156
(k 3 4 0x83ae297941)
(br 95
(k 3 7 0xa354c8b9774a499947)
(br 139
(k 4 12 0x12f17a286428a72621dc5795d23e31c6d92d)
(k 8 36 0x2425995d2624fca395323c4c8a51222522a69784f4a387d25e584afa1619cae9451510ce4f5652cc9893f0b74ac4892615746c19f46c249592149087d0ce5749888128a5b93f256418498559762685b85844e96e498a508596e558b60a090a4787d1a2144318a532a4fc959452be1c46915121c07f24242a1651c9584d2e6518c685cd3d24cdb0a28429664a50b27e2ca9584298a2423e8429462444a56152424c4e8429466384bc438e2244638ab08b4845295d27e4ac4b86f2f409923c3f95742cc192b26258ca9a6e04597a858db2622eca708f18a5c4908972922141d8470ce1f4c99312ba3b8c0a5a1665791f04bd65093294db0fe51c5597b13a25c4bca325a5f48a95727e4f436d2113f54c438b296e2928d85d5412e2b38af41c2cca592113d3449f9292da47ca292d15e64cae88d9b699862894aa651c2b86927e5d4a19212624ac5c4db25a4dc8f86d8be5ac42ca712d584c487715e41d0f)))))
(br 172
(k 8 26 0x38c2150b04b50b55c286ab92d594a285989e2165386389d38c38d4b055a2eae87192e10a12659885a5610498a5212114e85a1e5b8598e3244578429b62a221612231cb31062eea59894b45594113338cc28a8afa1c68b9232864acba8d886daa2ae8558d114e584a094b252b289092e97838ca31565f88585d5512ba4848b8c54bcbb14b0b5922504a5a5e16e9995725a34428c4e8b2839946638ce8c62826d84794e2caa18830852ac62a1625c2acaf0408fa5f842842aa25d859d33282584e310b1561c653a428384ad0b15e2ac2f9872b61dc9094114320c8385b9664b450cbf1762466d8a70b5a162f45042654318a4b4db0992cc5da5e09790aa092114155c5f92b16e0c4ae85114e4b4492621812652945415641c6149fa6e4bc2bd4348cdf)
(k 8 35 0x16b264a08632be244a5a162d616e8d947282624ab961092244bd17e4f4908ab0bd15657c9e94b38c1328d90f36c4ac6916b2829b8a088f1662446d8c717e918bb161574505331a228251c9190f4c44a4aba3e282978719411dc578979232142ac4b9432b622c2165e8ab514479230ee2bc8f8bb1b68b85f5451b65c53900be95aca5749f98f2e6204229570ee2fc418ab48c3496122e6f907095a528a82dd0b0a195127e57c5f96e55cad937256244a394b5ac5d8871564847193103994b5acdb2e2344429332ba1c68b8af2da4546f9072724bd2d)))
(br 87
(k 8 31 0x2cc4c4cb08aa560978a71a251d2b26e5e4cb0cb52c9a961054a2a4593d4c43ea5224c4f88789914e6d91f1314cc544b09575144bcab09715615318911a4c447d535143795d50c50d932de11a948ab1450992352b2c24bcb692d32c234a197d2c243ca38992da31c96ae6176b18b09630434c4319b617d50c3296d3264b4a58d12c255c978c71562b850cdb28a2ac9302353132d3313e8b86794b2b658ca88db26e22e22a122a5a5e9892b2b258432d3314f5b4a2a821410db14132d452e65c41c4b8a860cb514bb0a295323e5bc558851065b4b99964cd210cb345170ab8db2568b9334c49b89796628d3904e4a28bd2425d88fac61742ec8516733c29a2e17c3b9332d631c9b8bf1664bc6da460912a25ac538c52ce1f45cd7717d0e21a4c489317644847932176afa8a45cb088b9962dcb88655653444f8a299e16526633cb0929514a389f282a192125e6f907)
(br 164
(k 1 0 0x0)
(br 145
(k 5 19 0xbaa362ee4c91723e4e46c87710e528852da58cac92f1be2dc8a907)
(br 62
(k 5 22 0x42c4998e36ca510ea288310a2627189d18a2de5486ca5e2525f8639562ed1b16e37c9c907)
(br 152
(k 8 30 0x38c29c558bf26a1bc6894f13a2ba175244e30e32a69992b12b5bc2152d0ab6742445fac214a4a88d0ab4d42ad4508b12e4085f85fac210a5593a0ba0be9e9350426744e94e8b829ce31b64384ac910a1922214bf2ca2543f89d29643c45b126589a8ab17e51829ce331c2a429cdb26e52c679572ca47c9689d13e1ec9988531450c36d2f2cc45c3889328627c124a718e13a908ab07133c9b95129636cbb12f1a229d1508aa5e14a52cb38a0aa6574a296109124ca792d21e6d8d910a8d84ad1726629ca888bb2a52c6885d12f5944bd1b0715144d54311b4f5291572669c8b7)
(k 7 23 0x34a2e22e9085da3616622c6394b0925bc5d84586a45c14e8d94f5850b08b1062884d5171c42eca302f265b02274c88db0fe28c5e88d98e18ea589742c8f91726422c1bc598a79322ec4599647d511354cc42c8baba0cb42d290cb04899628cdf88b0b61663b86595658463a162165e8638733645e4db10e2f28b96723ea082fc558a1a4265a7227a2744692927222cc489f0f646c4c88728231cd1))))))))))
(br 102
(k 8 35 0x2864f43f8a90c61745591e26424627aa79670ba4789933cb49592a225e1314bd3d36c24697a6e1174c4c288329e57826eb1a46a488908f1dc4c5291294ac29c0e24c9b6504bc93529253c599312369c89891b47c14e31cba93714259caa9235049c929256152388bb29e132679314ec24ca88a113e634ab8b316243c488bb2d24c5131412364dd0b08f22e5f8418bb156144ac8479025c45f8b304ca82918b10ada3622e9588316698895aca1914e44ca5213b504309591623484188f2bc14e8b94f11e2e43086f17e2648d88347c1769493d27247d492dc5241325cc3ba9258ca787311e538cf17e2dc244ab2b21a4579470a21c4408a122614e97a0e8a95d266584a6885)
(br 138
(br 92
(br 109
(k 7 23 0x13d25e0994f51f25a0ea595310c51dc449214ec4dd2928e2ca4bc8d9872a651cb192926e4f539166282ac8574c50e2958af9870ce43c8f87111651c8d95d12f5047f09923647c5053948c2649c91e28246cb399d2da58c9092925611e9ca2e0ab15e9d92b02f92f47ca311e2cc8509791f2564ca4e1274bd0b15909b98525e4b493a829d8214638751121e45da86ae88f0a1a823f92112f24e30e90a160c714624c58a822ec7114151d07)
(br 133
(k 8 25 0xa0a5e2765b9632422c44b883a9e2ec35825c9320c2dd1713e16e5384854f0b7504b28ca92d27623c95a0e0a7504bb07f5e40b7aa29da5e4844855b0ee242a48a0a5a1443199d0fe23cd128c0879a245caaa5653c4796e4584843028392d504b72f245c358a72ac4ad230a325a4acbc8ab0e2524a7a6e25653c68890a822ec479372cc17683a4e0bb5042ea50cbca9e2d6939892fe9e85eaaa29eca9650a731c5053746c29c5f4b498538a1569d8a70ee2ed2b2c6256ec9912f2674479272369484289488f2b24ac3452131c4b98715653d13)
(k 8 32 0x47c22628c5b9792da4f5512b253cc713d05b047c6328cc391627a59849a962dc3598e276ae89ca9e1bc58a860b991f11e518b32d24dc9e92129257cae96d2b253cc755c3487f26205ad4f2dc24d3128e56cb309944c37863a761a52b0992469789589892f4a4ab11312312e2744892d26e4f4ac9492424c49c89f2ba4ac30a762522b8558fe23c589752fc2bca70598bd0e25bc9494b3624bd432925d4ab9392c64dd410bf2462cc9795f0bf13248c452ea2529c8911422625886912952448d413128d8215231562525fa4e2462a206f4ac3189314344c369234a4598af13e276a096d1423892715622c0450c6949412b66245089750d1b14e5d4bb09c85b842a4e5f8bd46ca19212525f4ac8af246139176559290be1dc4e8a71a2244589430a6958670a72646391f08f1c51704852b1329192717653c988a712347c9b9132fa62907)))
(br 87
(br 131
(k 2 3 0x1a2a992b)
(br 101
(k 8 23 0x344958ab846a9e43cb19411572d69d83aa5e29c4ca522624a4348c516e5049d1292ac4849889d2f24d4538265294bd590b36244dc949792921a4a09812869c84ca7a19e4dd270ab2622242745585bc9d4c454ad215320ca184355c4c42de54c3894f132b4a7616c2b97d62c5049c92b1942ad8d12149c10c9592243c4c5290aba82a5a2e2620ca262a788926a26448aa62a2a5937146478525372525b493893a6a276959390914c42b83f9272ac50d1715323cdb1372721ec5b8572ae276a594f0aea2e0de9ba862cc9596324e8f86888b13250d13)
(k 7 29 0x5981e9352ca5641a2639594e4a495d1132864844186b0aa5743d8e62740aa458994a46287f28c1a289a9e18428c6f11323c98891a5e504538234588891321311225195126aa085529cae8a913b1c44ac7b10a6d8678db2ac244a087f0de53c9c97e1324c517099062a56484a895d13a1ac4c9792d6524a09292ac6896e0730a112625cad91f20c20cab13a3144796e48c538949b64dc8997624647c9591312236d27)))
(br 131
(k 6 18 0x171344c493d2ca564538412ba264a49410db1620cb2644f94e2ac2aa50c628bd504478b110e67913126126688c717e4886d90b4bca3939)
(br 171
(k 7 35 0x20cc51421dc3a88711a27410654aa665854c979b6538b126e24c3889f0baa5e5e4a30db1ec2a46290a19e6889a98e0ab20c2b8b113e31cbf0491b62fcad99525661c6397929e50c4296644d3104d4c48830e26795f2865e4458a74c59d12f544912924e446ca7a5227291894932166858b7)
(br 137
(k 7 20 0x4c88d88b0d62cc308cb1512644792730e24e18ea88a921d2905d9162649ea6a11b1962aaf207328d6d09498750d0b16d18926a4dc91851a5225cb2a8621c2f821ca88b2aa64dc94a462a4b48cb4e4d49752366889082fca329ea18b1156488215434c432c69)
(k 8 33 0x26e0a1996a0937097848a2e4d54111767c2f54317e8d8d49765b4286a0ab29e92b11b0da27a6d93705cc4694307306f19e8d8ab12654a2e28ccb23e2c4328772964dc46c2beba897854a363153d50432c4bd1b45c11e4d53d1c412465b2a104328588ee1891562985d2865b4938410ca314389356c4db15518919e4d43b89323e979651b62c52b13d1ecce82accb21426a1ec389b645cc70378ab32c4987111e5f89796648a6229e1630b1a3633c8b9969e89914f14d411121dc9788d90654c9595942c4bc09942cb32ce254cf2b625c459652a647c9594314323643c3a8654c442d3b13e2044e8c717e0a90ba29d3123e1c44f89918e8b8b11172ecd104bd310ab5ac5f8c724551050cdb1664bc2869792b27a3453132c5f8c717642c51a4212b45c9e96e0bf15526e5253d1125748b8549a220d1b242564a88b717691846c1b4854c4ac89924294939))))))
(br 135
(k 7 24 0x32c22d3536c4f8cf1a226a9789aa6254c46c8f0d148c2bcc50b350c17e2bc2453d1262f4cb0fe21cb19532468b8629720cb51423d1b1725650b1c611638c42a2624608548cac9a21bc215291c615e6594512e21c21d4f0af08d22cdb096a162c4468b32de21c7194e10a2e52f28c2c4958b8842a529e98910b564b689ea9a28a97894ad62fc678674d148c9a8cb22e22e9896e1a253d0748438899)
(br 144
(br 137
(br 141
(k 5 16 0x65833c732340fa469661662543e8aa266294b10aba9e214bb4a43489117229e4382a9566246f8c5)
(br 111
(k 7 30 0x5c85b0b90531024f49188507e1ac3b81697d2e44794211aac83993b2a253ca186b2bc2e2a187a27aad97617223c3a8830be5854d0c613e4389108715e1ac4888f0c4a165d82453b25a654959722a2276b09552b623d7d23e5180fcbb29458448c9eaa63d89d92d0d154ca793d23e9a82565c8a12da1a43e88326a5cc47a161ec9708117623ccf0af1731a5370958578f69197e1164ec8588124c176478398a517e0ae579b354c2eca326e4d4cb)
(br 131
(k 6 23 0x13f42ca19392d6aa95b1a2364ab94d2be31c5e8b917e2ec4f8b9a4617657885a5a2169e8ac89696b2149a9270c24e4a694715e2fd33)
(br 133
(k 7 25 0x53cab8689622f40ca33aaa94514a60c5554f03e8691224293d28a275570774d4ab0f228423c3d97606f4cca308f5ac4d4c5033c612acb312926a2944d54f1762cc5196b1423141a92e13a11e52933146a1822449ac22cea785e95f55c518b32d6c48c3877344cb1722766388b)
(br 153
(k 5 18 0xaa94315647cb99312ae244bd92d18a57c4a4cb2da4f4ba9270aa8e323517)
(br 145
(k 5 20 0xd10398c72522e4d10d617c478a11b255c234bd27ea1818cbf2cc588ab1430734d4cf0428e65d8c5)
(k 8 31 0x578af85712215657a4e1ac3788705525c49ca10af4f4c195754c498478aa9390892dabe9972e64f4294a149cc19571a4122c6833c438971315ec5cc6315949c51465122578931164e85f9b2262c48811c64685285f59b2b2204ab8b686554cb789731238c8d27a5d8a988d2f5171666592d06c8af26229ea388b26e204688a1146658c719e2445e8b336a4f45588b86929e4b4a1b12584a9a6a2723d9771625444f84ac8d11612e14a2cc249551462f4578a78fa22c8d32cb08116498491062cd4f1721ec24cd10fa51c9d828c635842bd870c0a6a9caa629e5583446327c11a27ca98950faa190a0fa344b59372ce50c4a91f17e4f4be8cf49c18c6788713e2e48f0870ee174429591165cc5f86f0c615415c9710224c4a8a9885294b08bd1568b85d9395dc32d5705da8658a5205d86511e8b96b0c633c11a4e95e2542bc7d26e3621146795128e57c9a93b2c6558a332c398b917e2ccbb8b10f627cc5)))))))
(br 131
(k 8 31 0x2e215737c33eb098b2a253457868a8e96899a5e2fc3446f97658c4cd530df4e42bd370df50ca78a195336d590d3a5a4ccb19435044b855d754f4b92aa4d465848cab14a33c294df13536c18a8599605c94223d412f436c5b8bf1a32e6a48de0cb2aca48df172314478529762fc5b8fa0df2e54323e3642462aab9a8256c9a8d912e1bca78a72bc48c9b953216688a4973055a16658a99722042acb717a47c2bcd917e99a4e1be0df504b9a4e25c5b8931461769a8a719e47c3594f1961bc870b72fe5044396f23e2fc6892f28e58c578cf27a9582f54146c49c49c5d85319656c8d9690e651c99a9a29a2152d08a0ba3e935272554e3)
(br 155
(k 1 0 0x0)
(br 143
(k 7 29 0x4e8db30e57c4b8bf11637c0bd1292bc4bc4b88323ca096950c9886c8ca5ac40a2e14c3d8a292664c20c489391b660c3295118a2f4978a28de2624989716e2043d95f2529d9961b699835ac606589c8b718e36c834ed172c624caf97321c958b91c628c59927)
(br 67
(k 6 26 0x558a7a365b8db2b24fc9d8af04c4af16e2843e89ea6a5f4a0a7626aa295f2a21fc4d53f0c536c1a56b2c6658cf1174a4938a31665249192b)
(br 113
(k 5 19 0x16e13d214498bf14e50c6c88b19648c96a625649d8bb11a49c9c88f)
(br 62
(k 6 17 0xb70bb26217d555272d622ea184695e18a9a9962aa42842ca2ab228abe99d15e2fc5d8db2e41569893546c9c86d92b48c3d8529be05d555290ac9290ea4ecc49391b64c457a5651549)
(br 111
(k 6 19 0x1472ad2705294e2565587b015afa5c4a08cb28c99a76216a985ca924d44eca1a5e23c49849d2b0b929c479470d624cad8cb2ec9189d95e2825f959)
(k 8 30 0x51827a5c575276724b49492a22a6b698b32a6c4248aba52584b7a9e31cac8215434b4b933a146c4853c6f2661ac2f93f1a2658538a34bc32d351410a132cab8a70a5312a792933a08f32c5e8c48922d6b08cf16e17ab893b2529ea8a0932be50c504c49351569e862976262398af8aa2351b2b211a9d8af098a9e5b491959276276a185f2dc06698820c9d15323c3b86f0ca4b4448a9956154af0b694a2b855a5e0632864e91a15ec185348d46c2952905293d50d350318852ae57a8229a584aa92d5643144c4af36c0a528e989892fc558bd16e49815ed29434c452a6665815667a76236a7a168b86591b0a74bc7b02cc51cafae658ca9a1627aa788ba6a654689b117e66c5f55911a22c9c94d15e29a98895a820a15f54332c2ad4910b4a445d230f64bd27)))))))))
(br 141
(k 8 41 0x22e29a594a72aa32ce325e4ac9b95723e2f4a39531164ec870a924444cbf18e0478cb45c6154531271898a4e5ac45d472ca14e3d9132a648ca694a14a6d816e508db4c4488a717e47c9d94511e264688bd20e504b902fc244cb45cd08871065046c45386f2e4e30da4bc9989923e41caf8bb1b64994905b8a10ea12c448bb1162940b92dca3a2e5fc6388f21ca59c62629c9651455ac8f93729224c04b96e51c5d88b2e46588912a2a4479c629a51c5298f18e16e47caa88b18e4dc3653157cb590e24c51d651314e4a48bd53c32c538c724438d3314d1ec51d430a694e6d97707194e32c6c9391a22dc5f9314eca987193928a59ca194948c978992c244d2d0e322649c3f8692c6644a28811b2504a48992e2344979171224c53511328c598ab19e4f485929)
(br 92
(br 89
(k 1 0 0x0)
(br 152
(k 5 15 0x1171174aca58970b747ca087d24649cba94311629c48951)
(br 150
(k 7 23 0x1412722fc519490910de29d2722e54c4793304f2ae8988ba3e22e48cb71852a6674aa93d23e45cd111724c4c8509430d6314aa88f2d247ca99332762649c9711a29786d9134dc21c839174ac056899432766245089714a29c5592742c42d4511358429d29)
(k 8 35 0x9993925e0a2a52518bb29a21cb58992ba29c6895506a1f4638bf0fe314349591424e52b20e2bc4e40bb21c0f23593e9c87d050a724c95f44c5b4c188f0ca4ac4288112228499899146ac8285392ac44cbf18e4bc3f8b72164a52317a13944c419692664ac7192f47c12b139534a396137c2e89f12e226478812da1a29e93f2ec3884acdf0b147cc496d19d1a45f4a118a204b0847c3b8c50f25d9591023449d97d4f444c8f2bea2823e9c95f12e23cbb4bc998a718e1fc5b84ecdf2ac8589117a2144ca2e256204b09890d2564a99332ba5ccaa94729a5145793910e2849b90723e38c5591753c1be41c9e8811a229cbb2e64bc5f89713e4ec3f9331322dc284ab2162f48f8912a2938ac97d28641cae9552e22c45094d24647c9ca9224c6d941))))
(br 148
(k 5 15 0x12b2161968f8a185523e1ac51a4658429d3b29e54442c7d102564a4937)
(br 133
(k 7 27 0xd785585585492250963102a0985135674505590ab5e4c586b18a282aa8a0a9e1944789393a24c5e46908345c9782ac4cc9125629c56d3b18ab097116e4bca798b28a9e82851328a9185857328e7149a9552a61544698b2faa4853a862262ac7d)
(br 89
(k 1 0 0x0)
(br 164
(k 5 24 0x719592965ac4f93f28e4ec8f92f1621bca187192229e6d89314632c998d113233c9587d)
(br 145
(k 8 29 0x4dca193d04786b2ec529b718a20c4583497e2c49b8a9ae662c30215432ade22c479592da4fc9b9469c8a99026f8629372645582a462caf1c69c93d2a25ec23d131272f42049907311e51871a5a1be498a88bb26e14cb89550d2504479a21c6504968d117e4f53b41c56cb709f36c4ecc7023c5949d2a604ca56c49592e2276628bf5bc939374e462424cd10fa2942ed9713e50cb88bf2b223d351026f8aca5a2f4638ab5140650519a25c45148729a54458a725dc47858b1254c21c8137d1313e574638b71b64cca0a3e153504688a2a264bc6d92225a6c84ad451455049391f02bc276a297656424d8918a2a4b99be2f42c4bf25a2ad3944c1762944f8812b6244df19e55c968bd19c1be1f5391a250c5f86319e244528ab26a2f44991e21447cb713231c6c8db45c2dd31)
(br 168
(k 6 22 0x2662769c96d2a647d1311629cae8af9471b2a68b725e5042ec8998d16e938cf0978db28625e5293323e6a45096118e4ad074b427671922176a284fa62264688af)
(br 139
(br 109
(k 1 0 0x0)
(br 76
(k 1 1 0x93)
(br 91
(k 5 25 0x24e15f282344aa8af49c5d9731274e49f871a7a2f49a9572d61ac4590e4eca58bf12632c8f943)
(br 154
(k 5 11 0x8988fa8a176958ab2fa1563a85889d294ac8a591e28aa093d)
(br 71
(k 7 23 0x71893a625597b29e1cc8f8932c650c5e94126626647c8993111317b4c4408718fa56c628251b24bca917a6589f0ab29c44ccf18e272b5896976139226659472b6578364ab27a1ccb496328a31c5392719e2fc588bd18a2bc969220e2504508b117621c408d11225654b)
(k 8 35 0x294df06b2bc2e8772acbb89395d29a52cb9ac62f437cbf18a234588a090225ab492f0df4ec4b8d12860578d11425753929651c3588137cab8bd054cdf4e43e8c54b4bb0df2441be2043f88d12a214b98bd0faa098929a2447119e24d2b2b21be8f8a7013a6f95324c2592b11a1ac418a917a49c628cf0ba15313e294589be5843385dcdf49c37c6b15950c5494b18a1c49694712e5d8ab10a9ca26364a793113d09d5045485d10a1443881c69da825344e98b2f25649f9712aa344af9310ab9c6274a912b49c6c94a152a782a4e324c2ae719221394ac4a95f11650c2b93114e24ca2a663140bf295312345bc4ad3919429453a5e0974c51f0a717e4083653128a2f440898a5a2ec328c513a2bc938fa2be2bc9393121c286a0a9615324e1944e89312a2a4b894d2da1c45e8c52862e6aba724c44c44e8c5234534810a92ac2954b16d1264ecbe9692566c8bba6627a96a26658c7))))))
(k 7 28 0x658a518e57c4cc8fa9e8989caba146a289a91629c28d4125a36c48812d41c23d392f2504872661411425594a16e3984bca7a0e57ca997927625c3890a51c214db17b2ec2b6969673222149e9612664ed4d0a724495897a862fce313547ca288b196938d10cb4c44c8af)))))))))))))))))
(br 135
(br 109
(k 1 0 0x0)
(br 142
(k 1 0 0x0)
(br 144
(k 1 0 0x0)
(br 152
(k 1 0 0x0)
(br 87
(k 1 0 0x0)
(br 111
(br 133
(br 146
(br 132
(k 7 22 0x59cae8851963358b1a9684ba8b9122b88a9b0613a628a2a9e25e32ca2abe256b0857cc74f42560fd5f29e334ae945284146479231531ccb894312d31cb784e97e5f42752f172688659612de48cac9512ae2a6b894f4a41d54b12d2a6514cf)
(k 8 25 0xad99e22c498cb29eac86318657c528bf2c228e8b89a9ae28ca2858c911a25c45391f0d126c172689452a25c4cf15b33ab28638cf4d409b2a25c99e17c548932ee49d2f1572be244458a726a2dca88b92966b8a295f30c1cc1e4d70d1174a18c33222b6b884088914249826d434bc1cc6b8ee2ec30ccb45c1262446ba2e4cc5195108b2865c8c32fd49030d2f2e656cb1953514af8a311749ca788b8d118e48c518cb18649cbf2ce364ca8b14ac35c45cc360c2a25855929e4acb88ea1366685191715152c56d2f0c32962a26b8d918a32c919573164bd63065a92b089f17117e146b19651965846ca5627a2a2a29622ae5254f0b94cc5244aca79ae52c53c9f32223e5c4c30814cc31c710a328458a6a0a4ac661cde88b29e59cc19952564d4a294b17e4f4d71422c43d8bb24628ca9099ac64d426d170ce5148f8a333529))
(br 143
(k 8 29 0x2ec4c861a7a66c3494325a1f4529270e22a228d0910959c285830b75f449c570b71435444689e9670c64d44c8970f22b49189330c264bf0a349c252a883cae26b8208ea0750a1424329862fca887b14e2dc23cbb0f2b28508d22923e85155128651cb392730633c4a4a32125298e28a252428ad94a50d4b14b1425485c8a58a5a92424c72042fcd913513514a252a29472d6306a18a72964f4a498eac85094526a66828a5191623c2e45153d2a25bc4e8cf52491033aa795b27a55ca987d14548ca88631b250c969162952b2c42445c85c946212b28691961d4d1)
(br 161
(k 6 27 0xd91962c29d8d7322574a994f1a20358b094635cc08bf4ac584792465bc5c52f16134447863aa625abc951425652664d44bc5fa923428b97d149454a58b10a133448d59)
(br 158
(k 8 26 0x9d92d1511511515c4548bf4ac56c911674ccb188f28e53c5d527093a8a4bd6512b17f6255312f2e26053513324e6884c9171714ec2a2619ae3140c222d8529e264a113e5c8958a519627cd294724e2a4ba8d698a3452d524388b10a89172144899518635ccc8a522a5149aab20688cb2a68b95b31626a9588b94a284244852a2a485298a1d4ca868aca25645cb195b26660c9d9712ca968b1246b0861cab89311e32c5284d98e9d9352f259c31c9aa4e136388639452ce4b4919272ae584b91452fc29458ab21362e45fa2e162a784789d8b3ac6958bf30c1cc509652b2654d08752e2614629450ba4bcd74a421426d3529e4ac5f9173342564f8c305ca564a48b0ce0a6548930ea256126529a115235cc712d06145c1469595225663849a8a5d5610ba94562491097a2eac8398a10b9214d10c596729e5d5850ce32c5f89354509)
(k 8 31 0x545350514589463595b09db065b48b1760b1514c588b26c548630f2146528a2a6a1629183baa628a9986394552455d4f14e13665a5218aba86297e2522a4a496d2ca31c4d49d8734bc365831963140da5094922c3c9751f4136c59a20b18a31865892f2be9497d2ea2aeb696517e18c28a94a661a44cc5199628a55d151225cc53cd959c31461a5a15b4ec544b48c5ae214262c8b9674a45495b061aaeb6a5e364ba8a29674b4674913023444ed6109718c3e97307d0d6918b3aa62ce62c6188b0fa1343a8d96445154f0c532c13a32d452522e4a88c71a25f84b53b1e5091351335852703648b30ca88430a62445c8971422949d87709731c998a92a62523187b14e32cd712913514a6148aaa64bc4a4619331725b4c291533a35d4f28a5d4cd)))))
(br 139
(br 101
(k 8 26 0x13d14a24a26a9e8791524344787d07927a5149a9ae11e9386192526c4f4308ad295610a29aec0833c9b11e494a29233441b2549221894f45d1124540f24a49394d312604a289f4f44cc4e8d6204c50c32461cc3a88913a24c494ad22a508359432ec28a9193325650cc48a3a4e1b4ac8d106d30c4897e09eac2ac98323233c3b809d52cc322c48a8a1bc5d89393e24c5cd7f13659c398a284f4c328aaca862528a848ad62c2515331291b2ad8c18a294a9583b8d110256c8c9295bc3143a9332721f45099d286344b48d922a2949a88aa569d84d53b4dcb1)
(br 93
(k 8 23 0x1528c8b114a14a9ba6630c939390934244588714712729a9e95b25e4d48a88aa6e0aa99a860c346454b0626e524ce8d930255c459451374b4b08b124e4a4b394b266a9850d2f10e8689c8d92929280eeaba8a56c508589865d4c991913d4ec30d491571ac57d831450c6a5852c84986298b385b0fe21cc98849751dc689834bc56c9ea4e0a12928a90950c49c9d9b225a5d5334ac4ac9e9291b2294ba97724e56523092aae14aa48a29494ac4e5431334641dc93212364bf)
(k 8 24 0x11913b1424d4a4a8624a4092d09291950cd90a15bc9483884d89e98e508630e62043a87f08b3644884d94a2ea56840a2a22a668514a69af33a3142ba525cc3c8910fe49c9d92d2325885887f25d2b08f08f09eb06959471ac2846c8732b2408bca921026b92d0c55bd6704da524550d0668a130240959162102498d925a1624793b27a9984b53324a2869e92922a364364a50979025b93e25265c8498d21a584b797931e4b4b993b28e5d46c895a7a56499a4605153d24e58891136264a486514562cbe8baaa64342c5291432b45c88518a4548b266294bf)))
(br 145
(br 132
(br 134
(k 8 27 0x2b65194d12d0b0a8a6299f2ba51ccc8bab12b296f12b4bc668bf0c529a898a392255c18aa29962e222653ca18bf0bb52cad8cb13aa294d19a8f858465976ac84e896ac255ccf1612e26c8a69615e45344095d17e5642692b2f23645357560451c2ae958bf2f2564a698552d290538abaca5745b9770ea604c4a3e584ac92725e33c6cb2206593a4bc3488d15227caf89699e51c5b9571425e545344514968b294528624d590d1624515792ea2846685da5e176c88d90a7ae2624a18d9142595130bb30cab8d39832f257d7b11332c5152b0cf28eb083455928a3145956152c53c51d614a525)
(k 8 19 0x498b630c24c8f88f2be5d8619b24ec28ca70678bb1869c8a119a44cb697525a838614cf9a10c2976265515149286255d3321b428c27565276b885ba3e28428ca9314276628a31cc2968f90213a584c08814b421c8395756c2ec2848f925544c713b08152cd916508b30cae8810fe1f46c86c9762ca5484599623e9d8ab98a54c196c196d27c28ccd4a52b09299e10e2ca538cb172614bb9130d28f97b09d54c50cce88f14e5ecae85c8a747c8384888d13a54d3908fa8a9d8ae9420855948f84ea0e4b492a565d86588514231c568ea688ae8992c257c2ed7512d41d4d))
(br 148
(k 8 20 0x5309f0a716e45a561466386392b674294548c747c1469a8fe16247d7b09691f2e49398b2b6ac89aa4a33421c968a528e1ac8f8a111a5949587917e3350d03d12714ccb0a124e56c9293d25617e668ada0e545531770509592ec3589f1621944eccda561769288698a5c84f996142668458bb2a57106b0a50a331d3b24c28c53d3d1871760bf28c9d99b2e440a5613e31c7d11f24c4ad2508532c1c4a919a49d450ac90711e14665a1a1e4a282c23591627c65a5607636423d4b31c47c18e9591618e5349d1b232c1c47925a9e88392b0aa1f43c99a0871acb107f21a55cbb89328e41c9e92d2fcc3)
(br 156
(br 101
(k 5 11 0x18a30c93861a0e14b4d4a68d128a50c6792744cc5947)
(br 102
(k 2 2 0x9a879)
(br 73
(k 5 19 0x1b71324bd350c752cab96144c62861a3e5fc41d3d2da11f2955d0bb20e54ca5a86226ad85197e13e488a7)
(k 8 23 0x4d42c4b788725a8395b23e5b44593d0b786d27a5b4cc9722849991534433a31d134ac10e6392b69c684b70c612b344b095d0b931c4d4294c71152e42e52b0b91ac27cc54ec162314c38cf34e9d88d17e29c979473324885c88996e5094618a18a4d44597654847cac98b2e4a69850b9584b68692ca2563e89594a27644c730d1146ae851af20fa5bcc59151322243f8b70a64ac6c87311629c5293e13e44c3287523c294a91ec22c898c549c2ec959350b945423cbf26633c6294315a574a3889a0e18aab84ccbb5646caa611f153284c71515744886b12f3643f8c508a91665c2ecc720e5bc54d3d1464bc3f91f4ac2265c9622fcc30a119b14318a33e8f94b2c24f52b2ee5942ae95aa633c8b0bb0a111347cab93a6884ed1327c314a90c705494628453a5627ca513d49c1a44f8c72c210e27c22cc71325098619d45))))
(k 7 28 0x930b72262265c49588f8a120e9d85f1351f43a83baa650c2249907318c2868999e22aa385c95a2fcd107b29c28c8f0518b722a5b42987d47c478bf0bb19e22d1314e63817e899250b111318e57cbb19e29d2d13547c47c589b728e55c50856176b28898a141c47c318a1116488af9074ec274993446190e1762fc9354413a89a1a1629384f84789d15a51c53915316574a2aa2658244cb2a41861fc43aa227c5689599629c3b927152528cd))))
(br 134
(k 7 32 0x52c6b10908147c52ccb1121dc9794622a5ca5655ca494714e2a4ad852cd919647cab9492ee51cbb24e19649d3309f5645f8cd12f19c3c840a5a04093a2e25087b28c8a8c71332e43c8cd2b24bc5f8771b2224538a92b6b18cf0b708b28c5d926948d12861672b64dcb9a121b29c88928689891)
(br 163
(k 6 25 0x528c327a5b46294524e47d83136564c5850a925ac4b454ace18ead90913b3345f899a964bc41d534a4a18d1)
(br 148
(br 101
(k 7 18 0x52b3a18a0f22e258a76284b3952292a2828d3b4ac2561c49f30c3986289d98647c3e8a142425615ca32b22769a96709e56c998770de1ecbb9ae0c327c6b89328a13e26a54a7656c28d4919e9e8a4895a762e8a489f212358bf)
(br 69
(k 8 36 0x4ec68c2fc09753cb12ae524b69092a254d1f09d26c8a87f09b14f2fcd910958431c428d94ecaf8c507d2052b08527c478408bf35c0a211a128b106a2929293d1853148a95714a11f2c47d1b226c276639769588f0ce5092d30c0bf16217c4ba562846392d2b249ca795330c4793714a35c4d8e618b2ae4d447d6713257ca48c5149276d58c19ae438d92b25dca58276c18d647cb70ce49c2c59702894659c1d87b27a294ac87924a6388f1360d73647f25ab186b8b61dc5395b0bf14c35c93053126548cf)
(br 88
(k 5 15 0x25a9988719e2dc6197624c5194b0f247cad96312b1262a53b)
(k 8 30 0x9b90930e65ca7853d5359c448b394626ed183b9b225c285933061024e84d8f21764ed0709b4f466a5623c538619260b71094ec4f94247ca798314e23cbc8d9ace49cac8bf13b28a5742854f2b22942845516f13460cb3ac216c524670ea1ae26c8c92616e274d924e1672851f1454242842854f292295990a78d74ed8112529e6bccb97f2ee66cbd9150ae24c47835d2b60c5bd072b247d510d912b1ec4d85b2f61364bcbb22a56449aa625e59c6b91f11f5643387919a2ce334d912654d6b30c30c514afa5629c33a962322ed2d31c28c2842050925a9d8a524e5486152b26a26a1e82852b1ae62cd9172136529150853149387f17eb18838c328a56c8c9371494ac6b89599a1045f92f0c215296a660c30bb53c5451f31c97827c8485f186364544a113b41c2e5b10fa5d94f23e2b4284a94ac6b8bf04252b2ec9b0ce14a1fc628f218e365630a892f2ed330c733c71))))
(k 6 18 0x1191a29d85f2ce16d4b48c84294519d5949e98b2865ec8c83b89d1722864da76688b8881364594b11512729a84d44494331c9344c1194ec9b524628a7)))))))
(k 1 0 0x0)))))))
(br 141
(br 107
(k 1 0 0x0)
(br 138
(k 1 0 0x0)
(br 148
(k 1 0 0x0)
(br 76
(k 1 0 0x0)
(br 87
(k 1 0 0x0)
(br 158
(k 1 0 0x0)
(br 102
(k 1 0 0x0)
(br 113
(br 108
(br 99
(br 137
(k 7 20 0x5a4a088323a21cb708d2945191f11f08f30d350871462945f0b71463782dca114a28d2714526a21c9d09289b2a24c4a288f21c499952e260c14d3508a16e9f9332a416e4388b26660c8495a17a16e319310934ec3a83f2f61bc9a9375ac2a44697e0de28aa089aa664c52f)
(k 8 32 0xa29392ca1d49299507d2824cc928852fe22ca19360a342c28c9d98126a5844686910256cbf16e28497897a9e50c568a730615a8b8852a29389389b1252dc4c51715a9f82f685a629b85189b25e234a28b70c24d456851942204a88854744cc508a7a4e524328938a6a3a52c439224b44095114d25e474aaa621369a88526eb3828567102244bf9370ba2148593f14e2ccc311d0a121c92848d1729e51c9b9861ec5193b1529088b92507e1bc52c8526a18ca18c314521c4dd391314743d96729424e274b398524428ca52422dc9794f26621d1f0474aa90a9094921a4b4a092521657cb287515252c9d892a4e11f28c911211a42165194a13b28c6b41c2ec1949b0a3294368790a31c44847d10259421c9107a1765f8a6a4e27424e51a4a2b509))
(br 95
(k 8 29 0xb115716244cc792b2d6494a389310d4fc9d2dc5d85899614e4a8bd09128c28d410a322c28a2c44496e5842985d2722f44e5250da1d44589512213a478bb45c32c928c514f0a3505130fe9b849828a2621c448bd12238818a2043288b23c38a2e0aa5b851a265485186f0fa254589470c218628cb093549c184b742c45c6182716e1fc9787d28e0fc2b86b0de24c458672c61229892b1174749b8a32cc4bc0e62cd2725e614b295526a19c9b88b21c9193f2165683385482a49149d0d13163c2cd430914ac29e97a2630c458f6186274588bb24250442d251412a426a5549292727ea38b744c30ccb030a4e5192f12d2aa234b893925e5349aa622b51f0b312a5149f8b729a15a4e89392213a1f88b13b0e6064b58b712757ca30911842045112312728cbb13724a06548c7f16e514a70bb13a474568c545d09)
(br 131
(k 8 25 0x4954721a54496b1e50c939772665ac18c4792114257c6283b286294c304f041976294849210b6618618de28d6704a986234549274fc162618589228584787111a21462839a162b4848bd1520cea4a439464857b02fabe49cd18632f691842cc345c0ce588968f24941e52117624e548849465385195529a3f824c8114e24a11e3185511a14e529621464ecad038a868b8438a531429cbd0b3a9e56c9295527268ca58630ce5ed2311714e3fa3a1550a0a9a84a424949c896a4e04142432a960a23486d07b4745a49094111a49cb295a10245cb38f22f449c9990913a5043186f27e09c208438f257c9b061a424248f87f2ec2141e51d2a25048692d0d21fc928ba15a11727e90850a3a434b2925424ca89306a24a4e8790c20b64d8bb1ac494a71521652ec4987d29a6545088d13a0f42ed631525888ea260a757cbb93f31e17a4d90b23e518aa9135c4b7)
(br 81
(k 6 18 0xb125e06f49c49c434bd4bc13d410fe47c47c1fd274242f52b0bd4fcb709d244424930ea2be59ca89692e6504a19374ec2f50b08723c458a5)
(k 8 26 0x8b92f049c9291e5d51729e57c0f88325e488932461764bc4084527e19c4713a1624bcad08d22c45d3714d48413145cad18632c4a8fe0a521c7b12d24a9a9510245451968b92b2424dca901da1a4d828e29e3c9231668691d21ca0842a9a1acba834a4223e1cd371520c323e55d8325661c8e98f29e13c47a260f2474b792b18626e848438a0a4e61d131132a459abe1472be534b788529e48d2756c2124dd6711e184b5921145504142439664d44251d09d30c21ca71525d47f0851135157104da1a5e85488f92b44c434630fe13c3587924229cbb08e8c52a25c4a686153c2f430a664c49092d26a5052f12723e858909310418c548509093474424ad14e4ac8692d195494272a291d2c45f49292329a314a090923a9382c4baa3a978b38619425d8a945cb7)))))
(br 99
(br 132
(br 143
(k 7 25 0x6342722a541594295a52f267c6759106a282574490db62449c5d13944cca8ad13955436caaaa228eb3804736c619672955d2729883a94315f49c688af927504155ad061abeb39132a251d4d0ad1722cccf0a507104f5553142c69d211792dc31ea68cf2625ac9997b14d57c595a124e0ba9b9393222fa14c4dd5f2aa5948988151c2a4aa9132f6082859372be49c6da7634525)
(k 8 32 0x47a765144686b50c4595724e0e25d84b97e2e44e8791661223d93710e17e2a86d8ce0de2fcad1450a12349394649428cc193627228a15a939428986d88f1fc29427e2cab992723c5b1232e6a287114728c568bca0e2f2af9370438d2595551134cc0aaa294245ca90aaa620b651d3b22e2769b89b8d21350b1130898c22a88f09a5b8aa9453062fc9f8a92164943d8b70aa90b28492b1a908aa8a3a8aa88478a50de27e2e4db08f1fc2999326e13b36c908b4a8e5454f0db5944844d9130ea678a895d3261d4a28c31723883d92e0e222e3e87f11e5743696e2aa4843a8db6040db5149299e2953909d152294870294970d255cc0a761c49c86d13a1fc9f91710e5f85f8ae9721526785f91d2945b88728c93))
(br 137
(br 144
(k 7 17 0x19e544c493313a23e06a15a8f973275351452f426c618f228a488a28999452724c54d21455c13ab895530e14d1f0a36244d8914942a25ea3a2722ecdb0854ec1265b93313f30c5e97f10e2fc9b8db19e8c8a888713660c5e89128a55453c9c85d1222f4aaa82232d095213621c3e8b92b622475)
(br 156
(k 7 33 0xad9365b90a284ba84112e514988a33061426888b0be2ec5681f4b296e25c508a324c214870ea23e928a78d223a5285096929e714c30b7504142c089b96b2ce4ccad907594b991f5ec2a22f49b4ec26c9117e2ca37a928a51224bc3095113314ca29892a4494529b619e56c5f8a52e62f451d2521a17a97a4e1521a45f98117628c5688709d0d43c9330ca5448e84994a142a688ea4a344284c31454ed35)
(k 8 27 0x4b8b713628c568a92ea1343495528224d4720e4c428a9d84654526eab9552625943aa7e27e5082a4214b7514ad95514551c3a92520e142938ad33c2dc49c3501a2765484793b1a4249250e24dc838ad4d45044997e28a9794f17130e2ec2996329656c999812ce1a46cca117324a594c394f514505470a94dc939570ea4bd6913f2762fc5154714555c978bb24e0552744888d2ca23c3a87114a174a1434137214b0a8a8e814a3e8531765d456a3a1bc389712822828c9270854944fc8b1421521d49293b4c4bd048a4a33a8685317a654348751722d25287910a21a33d331a222c6198d15a4c51f)))
(br 131
(k 8 33 0x24e26c8c94b0ca4d49f91f1022344e94660c3d85f2a21545685e8a713a528691762be5c85c926127494b70b924e5443f8b72d64744dace53c918858a88f23e9171860d090a8e88e96e53c4755114f48c21465151694c492526a464858a34841364e4612421361ac9d2a25aca792326614c538b722e54814f1d4a09729685c94a14e9c836aa214e3c955052a728e84ea4a24a428ad2420f62822be3487934e2141a4a1a763189ca9a0d2138550911c4176938a714c2f231b0e27224e8fb060e2b184b53b0c2b88c1a3a14f14d5114348429d0b08f464c30910ae94a308a72a4db)
(br 134
(k 8 27 0x53c27457c488a2a82548bb52c2a42b09117a2cc9c84888f94a54857c9b1e52f07d15242c4b8931165f8488584352a4832661ad294db0295392451d08d2324d44ec9d09114e9385f13609324450859936858db19e12514a24c612a42824e53b1428f9462ca6441d4d10d12c23089312714650850a3a25eb8867282b483e85053b3121d43c92504788712e29c5d98d4ed61019a5ea789786f0e259c59946274c08d11b64c44ec4d35a528268a549c49c0fc4395229c5e8a30be4d8598498692a4cf03ca7249d1d0a924e1e4969711161f46889d47c7b0479220ca548670e211d514a32aa36836ce091e4745fd4f0de25a21c688711362852729609d91e1f44191926a49cdb47c598478ce45c9f986262284c69651a21043885d1122345e8a9079494358a32aa474b7)
(br 133
(k 8 32 0x518bf0d114b23cc89671421043687d2a260ca491909b29d3b0a5a8eab87f092a966792314b5046d85ca421a28f89d87930c23e5753b14523e928a928248c258cf136c583695d17f246a3aee13b292284b89432aa5e4b2a8a9f85f9372ae4fc8f87514530d350bf0a5494a088f97f4b46d9210d114e59ca48c323e5c8b70fe26cab8cf58c0bf4953b1864fc9ba2e28a694c98a932248cc59212c64652f0c5aca1524942952d4ec122689255dc2a4690911f4b1869d2d28a5c89fa42189244388ad2ee4d5910549654fc9b023a42554a2a2e054491574472e651451521172978b298608d4bcaf8b948c4d492a96988274b92f22dc478611310a128c9110a131294a913125a4d8ba9a245c14a5f83197a214584db09d2e45849b09b2965156913b64468a4a10a0f20fa478b752cc31234bd27)
(br 140
(k 8 25 0xa5852cc30b94846da3e5dc4d48f14625a4849d94129648d3115d28e3789a9311fc2ca9dafe12d57d250a52fc2444ed2133c24a2753b4fc30a9da5e2962a2979252baba84b5311b429c5747d26a184909252a425a0364290e1f4918410ba25a6d8969522fc23ca71a212d2952f0a925a92a4e2ea2765344187d2821bc4989714e4b4494a936c494870a32dc51c60c489652824b4db14e618289a210e4d8a393b13a2a4ae88717a4dc2e49d9369085e8871fc2ea5c99e12551c2e5212823443fa961462f4a48db2ca22c3e8a713f2a43692d13a484bf15f0db5049aa620bf4eca58db18629ca48619512145d5311794b40b65245e9732be2446da76928d149d45)
(k 7 25 0x6a410a5e9122b4ab81fd5730c4ea426343a84ba4a5cc4953b25a2a42424e8754c411e6193123a56c9f88d09b274c692f24a2a57514a28a694b89852d25d49f95d29a23cc895729eaf97b09d49c49c969695e44dc5a5795242a4494528a911a5684392224c9b9210ad4745c97e09b474a09732be2745495d25a294a493127651533)))))))
(br 93
(br 131
(br 91
(k 7 19 0x4282558d1b4474898d26544b42d08e8d229c928629869088987910417c9991306d4fc5508babeb189f96747c4748d09516244c9088d29629c9d1251fc5484295d2a247cb88872be196ca8caa465945350d12147418d39121494184a90908d22544389b235090b390e1351b4c315f47428236b1e0fe9184293644d2711f1134fca3)
(br 67
(k 7 19 0xc310a2a413c2f8849521646105490923c4d8b114a1f861876346318348a79222142a46d0854841d8afa4a2684e9212960e24b95706936c30d7109d2125549a88d0c61c448869254244369522ae528a347c2a457d1f13629a518fe0a3424cb11f2f418c90834a862044888c91e28ca711d11d4b46290924a48457cbd16232d17)
(k 8 25 0xa10d24b81e4a71654242b8fe26c548a307f21430c908912128f8a78ce1868b84689d09d15f424c514e17c8c89d9092a46347f16212a2045883f8ea224929221c12044684b26c244a324e4783148c8a90be144358388ea4744247f36c8b845c6d91e2b89b1462c4938b914a09824a4891d23c59c23cdb2c64743f8b924252c8989b14a348a309c0714b44d90917217c5191325c3b02b92e0a15349a9211066d94715218a8b861aae14a51823ca922e26c359652665444ba7630e6bc8b9572e62129d87f08f11c5894b14633811eaf98f36c4d96b22e258a1a3e9f8cb1132f419c5448f88d24e214d1849cc329e29cb98a52124ec9989128e47d3f0b393b24a1ad1f1ec5249da2e0f63f92e1621ec5f17a24219c27a4632c63)))
(br 95
(k 8 28 0x4b812e848c24384b2ce0dc6286d0fe1bc6595706908d32d17052a8ea8865a464d48c8378a54bc22e5288d24a5243486d24223c4891915c10e6591929c2868b88f4741b64851f2ae23e2a46106e1cc5886f0ae22d131090692ce8f9570764ac21d1725e1521a4928b10de25c5395736c10e8b91f2329684247b14e3f84a87b51436c52a2693842422ca911e2751f2d648ca2839a5e5249691d0ae1bc538ce2422c4b90cb2924743a87f12e47c224a70be2e4588a54fc1eca3)
(k 8 27 0x8f9130e648c9f896b064bca28a2abe26c2746915248421c850aba264c4095832d629eaf8db0874bc44d331365243f92125aa691d025c485412be2ce3d92b47cb723a36c91945424434751574ec2145497a2264249693b15248c4d9962945c837922262286a298d2d24cc5089ca7e5041126593b09d254b788331a12e3a86593b315210851fc2626187130e32c529692ba534a08a924e57d5713f2624ec528a92f42625bd3905b88f0dea198d26653c9fa8aa482449d1271d52d16f0851964a84b8de9585481953129c2dccb2764b52f12f12f1342126592a1969d8bd14a8682dc9d0da32c48962143276908a708f4b4a48bd2f21c42629099692a2e2422129385f0ea23c57c8712e36c9d92d1432148f8a51965181864292514e184168255451a4368412dc6d8b11252a4998349222ca89843a3e28e908cb17229519)))
(br 103
(br 166
(k 7 21 0x14e2e64294b5942082127e1289fa6e6545144e8812eac289898927e614408550448380956543415f4c4b098b082204999b1595250a1554554388a12625045389112e2fc2a89a23e614a094f2aa908a887208f274610db2620729282aac228a3491f2ea274c08a12ca21579)
(br 139
(k 3 3 0x24219648545)
(br 66
(k 6 24 0x24c3c81669ba765cc6588b2ca2342b8b729e4ad451510c451490ab62264ac9293316e56c7107a13f5147d05b24e3484e90207248833a621fc4dc13cb71424ec938911b626d0b)
(k 8 29 0x9d96531471266694a58b724e6249b98104e4712764ccc5584585a117b09daba6288d15a2dc93a6224a1443908f27413481125244314a08912e224c388c224a4ed2104cd390ba494b298a51c469710fe2044892120e2b45baaa18a2c6988910da1fcbdaf21472822d95b07a52cb887f54426e4ec988551461c4c52ba2749088d15a0d43e8912841cc5053f24252c5ed4713b174478628b9a6e544b195b29651d131575d49c8b9955434484b889d49451d4f51436c4893b071574908ad2ea2623489b93b4941b4730aea3e32a160aa07b25c9f86326222c3985f0f255c11e508971c43e98a1424e84586218a8f8398ca4941944d0a1244495790c51fca8abe26e15a4b84b8d217425d0b0694944fd5f07d47c14c570934ac24c8b14e126838a0921296318b71250fa17491125204cb))))
(k 8 27 0xbf16e0844690d1360b640824a8fa4e4fc11f194bf0e21148f16eb288faa212aaa8b08c201a4954fd6513628c3099613724e2dd511365d45511f6841462443e9330e29288faca24a9389894e604b0881123184ba85f8cb02aaba8f89d5344a9515e41ec658b75140b71844389d5151708f14d2ca4e9271462444d84d28445c9b895276134329551365444896524c0aa3092509a2fe16e8f8722562549893926624c90a2e0451849d2ca276938659b616e5185094e4b845c9393710e15c2762da3e2ea5189d2fc319330fe24ca507d08749c9b9470da28e3c93313344c47d2128a42c2751707328c8505991f0a0a3e3d82d946484919172fc3187f136284428cb1266285544287f21ca6937266494bc8a0a1a11e5c4ca9752be1b4ab941161322928a0b42134194ab97b0fa1a4c50871eca79334ec1f89d93618cb59231550c25389fa2e2742144a92724a5e4869412dd07)))))
(k 1 0 0x0)))))))))
(br 102
(br 109
(k 1 0 0x0)
(br 142
(k 1 0 0x0)
(br 74
(k 1 0 0x0)
(br 150
(k 1 0 0x0)
(br 111
(br 133
(br 108
(br 132
(k 6 16 0x24a156508ad312604b894b2da5f410440a820568da544288710fa958595d41324597e56449411a408ae95a5a4a89714acbe9850b2aa85b54145c4951f)
(br 148
(k 8 23 0x3095a1043693511a26a588990fa29e2c456907062144a912b45c70458a3e24a8689f9712a22644f92509b1465443b85496e5b52b22e41c638929864d43a9a922a1640fa229621544290215224c4d88d1325f8588ab0ab22e4285504681d2c224c4c86130c5594a12b2144d8931325685589f22e24ca597d2ba19c8f8551b4495350c723e19c9390729654ca787712e24c4da1a0350ba9295250841865181040a7eb29ad2d21d4ca8292da2942955d0a5584a19510814942aa5645541)
(k 8 30 0x15a30c7114a2c43c8911024ec2c87313620c9996129ea88639572c230a2354515344c44d3b1529583991f5e420455d5156435d0d041ab253c6793b1325a489a4e23e2c4a0a869a90710a3162043c88520e49c3187d2ce2842ad4115928218c9f10757c3b849c9987b11657c3e8a510ca91512be958655510c75054506393618e568890fa514cf0b20c756453d2b2d2ae81356108a4bca195f0ba86a4a23e514898589410812ac55d3549483a2e16e50422c498672a4204548916242a51711a04598e4ec49979594ad1511544ac793024fcbe97119413556492875136bc9a918e1042c8b71121e44688995a5a4504810e22c42c50725628515)))
(br 132
(br 84
(k 6 15 0x4989d8958b628649852d3b1f56522e0d49086394a18e3484952b2ac4851f07d15a53c2b94b0ba2048faaa15d5949195528e624979b129e4ecca94b102484a1)
(br 99
(k 7 20 0x49c8989f22e2ad411ae13b2563a89f2b45f8930fa11a9089084d2849183ba522e44851f050a7a14e8f89e926264b288f97e5f4165131365d4a51a11511429e96524644cba97161411a24ca717e1465c87f15a15616448d2928430c4d18b1024a43596747c0b69d9530fe2acac84d5d455c4ed5f2e6574ac92713b4bc3f9532a2554770afa7655c8995133d25)
(k 8 21 0xaa1322fc0ee2148b2b450ca50d203a1a4409422a24f4c09852ea5ccaa97d0ea28c594ac4a51f1570a12b2928928a315a33cb88458ea565550fa2340e64594a2be44d3b0851028f84985f89f2ad3d0a568428456a5290839852956144618810e22fc3e8b090a234651292ea27a5098507514a204ab0ab2fd170558815544c8a11211544f57508a14e3282853d6146d06b1460b74ac2b8d729649ca789294e6645453d22c4849496d2fa52c9f93d27c6143b8fe1711acc497d28628c4ca262764f57512b47c16c50aa608d1026d45686d0fa146429274849eaaa45cb9)))
(br 144
(br 159
(k 7 20 0x9dafa12650c8baaa6345551f0ab56453d533125045285b51f4a40ee9495708227cb08bf2669a8a195514624ca9a2a15a4d4aa98528e5c42ad894f429e9e98d162294a90ab14e14689852a3e22c5f9272b24d4c71c91566344984494a4a4ce8c343410a5189e9062e45f8a113e29c56c8922a44d07094aae2264ec94afa2faac8b48825042ad0d0ab24c9e8aba6a52c9b)
(br 69
(k 8 27 0x47c5c53d1121948a90d3362ae958c689aa525044a53d21a51c4a4a88752da294428732ac919131295c48a855d272462042585f0e61dc4b8a31362b41697129e2142886b1122a4898c328453c5599e4184996d30a48ca394b34e6244f4a522a1dc0bf44ccc9265654107749c5057d1274ac54c448b92b2544be8854ec4f444a5228e86b4221a4a455cc29714f4938548ab0ca2b45393d5044f4898ee27aa38a78d749435d510a72fc10a1d49eada4a49297b2a253ca394124e958539432a22866b8c30d754c3585ca26564575294ed5f)
(k 8 23 0x1265389112e59cbd86d29e20c40840a262fc4f86398629e83850c31c552464bca093555c2ac4995725e50c9aa7651c92894a9e5645f81dcad0c32c45b93326a2fc5ca260a113e1dc8994f0fe1ec9e8a755d07057081126b693b0ab56424cc317e0624ac7713d19c5cd4f63c3168a93514a518af86ba261f49a95524a2fca196720e51c4354430c545290ab24ca98518c30972ac5f58b20e6386d14312260c89a2e8f89190722647ca9067085284b08b91122943a8cf09312928455d7715753c939130ea112678aa102319810a131c8b8638822a445c638814ec09d98e3392f2c24aca595328e28c5c88161c938a910a27c9985510c9b0ab23e30d0d)))
(br 160
(br 157
(k 7 21 0xa98c71575c4c5854a8a225252560c44bc6d12b49c998b4aba173256224b6ad24f49995d58c45d59125154a88af8b78af886958550ce6548a9274a4a785bc8514a5d49992722e5553f02155d4aca98ad0ee35c4946b9024545d51329e2c229d3f0812249f)
(br 171
(k 6 22 0x9194e63ac6514a78d716e8695127a28aa992709921a8985090a0a52849e893a6ab38a1aba2beb78499255d4434328948ee548929430549165c51315611686a2e1131dca78692a630c998b12b229e538852462b53f)
(br 84
(k 6 18 0x930a18ce35c94ac612689832a9e21a459532660ce28517093125065594248b12aa1ad632ce45c9995314622c770114a3a6a5bcaf92612694849a6659caab024ac0d52711326649c5f9672aa4ad3f)
(br 158
(k 6 15 0x28e12331c4954b2ceb992b2c2594999270ae8a131c9593324e18e4295308b45cab1132c6ba8afaa210a9494f)
(br 52
(k 5 12 0x8685092b10d594ab0ea33c2849292b45c4acc3075058ae68ba2622eba818e899269f885)
(br 186
(k 2 2 0x45c4d525)
(br 137
(k 6 18 0xb717e4cc9395f29e59c1069f93322e26c22ca114a61d0d09358c24d5109327c9584995a18e428604a12c457c9f84090a50c67ac214243553)
(k 8 21 0x2c6215732a24a49396716308bac65094710d24aa293508949d2b09329c29c670b9a8a594c596f29611764cb09892aa21492ac648c21ab9a5e126ac89297ead845492926574b391730260c999272a64ac494a135c4bc958ad8d719e45ca9a4a1654949597e4a424d6d10d2ca574b39555644ad276742c6b2895a6a28e45895a4e5b44acbf2a657486959028d0d51c9796d2664a4ae9532a2498afb0216d1165557328a8bb1e25630c8688516e29cb095317ea784ac9482ad0d5cc5685297e2e6929792c2b19530b613e4ad4f10d564494a790a26a6ba861630ab434a785594e3369394222e30c2848b9163b8868a724e339590b1a1a4cc4f9261632464bd0d3024cc948472ce49ca7894a565fb562c249408b51cab2860c718648d654a45155f05335ca12b224c15686a2a24a9389588915a494ac9271622dc5f8d745d870c716e0855bd2b17e49d3f))))))))
(br 80
(k 8 27 0x1862be45c2d84095620c4487f0b925c3d953266959070ab35c224931172d24d8558c32869189f8ce52c5185a453a564ec4d4288810ae25c3e8b11122b4ae953136458a8ade4bc339271432ca2ad3f16345c0d453cb699d1544095d2ca2142b4a50cec08408851432acaf92341c4981546b30c9f04c87b04a25c9396128c4486712605558cbb8930fa27c3392704a41cb0956574a58338b94948f85394a86848c5582a8fe19c8b06b28c4984ba7a11a1285a5355841fcaf90a22a4c835a0e2242ac209360e60c255897294116a88a8a0e2468f83f89252c4b84593e10a4d95a23e21422d2b0812ac4b82d87d12e4d835a962949198663803e84a219172c255c3d87758d250ba19c5399912e1263693f15a204a9)
(k 8 21 0x8f925091b2253c9d97d19135ca5a6a62ca18851452864cc469355c4ae855d4532a594af9692965c48a93b6745f56d11f24c0a94acb892513b4d42a44d13527e49854a0e2244d4a5184ae89f5842c6ab93f4348b822c8394b26ca798b0c319e49446a3e1366b87b10612b26c2b50729e18e8f84298620cc594623e26c3e8b91065583b89b24e10a0d6aba0e15c6b87d1062249f03b91f1ac47d0710635c3f95208947c2a49b15a8b85187911630d0d12513247c4585511254426cc711f30c518ad10a4549320445c29c8b82d956134548a31261d4448da41c58d2522a54441c22d2b27c55d3311f48ca58ab89357c1163991f294b1))))))
(br 137
(br 139
(k 8 28 0xa08a926a2948695517254c929690a2534b78234d94e424c9113e27206c92616ca90932b44f8855041c4af1222e4cf0678a295e9c8b6a32494b102bc8f1ae4994317254caa89ba824d4504c74f456c5053d24e1269c85712231c478b922c5cc869020352664345c8af27c6394209989993686a82464a685916244819ccf1420cf54c4793608f4fca0a662e463a4214a36431c4fa825c45c93310215e364a2a1a2de90aae086a829988b2a607723c869b209323c45a4231c8c9862824f48c927242172429571864e4bc92b116285090a113930c5c8b715e29a30c549373124d4998af17290861861881484b10913651f)
(k 8 28 0xa915a544a293716e2e49f89f0ee2aa5045b86c93b286295510a92b4578498af4349b0771523d85492226a5891f04186521a1543a8c30fa4991f242454448850e6244a88204cf23e2846395a18e528b90a92fc0b647c5095f26e5689aa76454358478930d6318b917e30c5b8b5a1a0934552128c30c3644c90d2425b93b10d55c48849942242528b90519b25492722c484508a91ec22a20ca3306244b78a921a2b4528b92ae1f430cbf29a18c83a5611224c2aea0a1a5bc678a923e41caf040849a6e5bd2118623c4dd3b1522e43191f19e5884dc0e69093f454868a924c26e49b2e31622aaa90d2dc1ad4d16f11c24c8f10d18c24cc7132126678c30c72149390727d23))
(br 97
(br 151
(k 6 20 0x12647c5c4508a5364554514812f25dcac962102a18959451365053d45c142b88b212663847c58a2e9d88ba4220ca894f0c748c45d1908149c1dc9f)
(br 139
(k 8 23 0x45926465432ce4ec2b51f21a4cc116a193b2443884a4ad1dc4850708f0ad47c8117329647c9d8812dc24c7d129102508204930ee25c558a112259c5f93607f2452b12902b529204c292150c2b8af0754f43b8ad94b252504a1a661b42c6285290a28d65544d963282459750d25cc9393b15e95815425c77284ac93b24213b4ad5b12616cb98e609c94214c9fa3e484999412762444b84591e26cab13515f1dc9da0e1560c21f448a8a8c96210226c3f93e00752b22cb10712ac438b99262564289593e41c8495913d2642c48f91a13e4349587d2441565f5492124a4428931940e255a321625b84788b0ca17c9594a1161c4bf1252525bca994b28a4cc9182a8af4ac209195044d452825ca508b2c44886710a21c4988f0d6508bf10223e2d8b71dcd9)
(k 7 25 0x27ca522a53c3ea56104bc9454a42868a94524a4f4bc84e494907544429710fa9182952322a22cb6947129424a286d1565094b31c2648aa321021c45f86d2322bd610a323e464a294b13ea4850a6a2964981434549a942949452321fcb0a1a09b284a189f1564ac9a91f49c21a4592210d4a5210509251564649595114a4d490a529984fd0723258941)))
(br 147
(k 5 18 0x90a12173484ab05395e9a851a1a1e4215632ea45c51519282455230af26c3b8678d722c9791f)
(br 145
(br 144
(k 5 13 0x13b22a478bf14653c8c88321a2249585094e10246493)
(br 140
(k 6 19 0x27612545c42a6e53c4a4a287f17e2154318e2242acd90b14ac8695114e0ab2c4ae9a122e1c45798121a66c4894d3122151f0f623e418458ea2b24342c94f31a5b44993927a66515)
(k 8 31 0x4285d484a8222ab198515a4d4c894524a52c9995723c5651f1062126387d17229c0c5916589373021f4a684dc5f0a92843a8b914c3286b45c4f5712b65940b922cb12129587b25e11ea089e93e22a53867aa631d390a12128684aca6ac6514a186711654cbb8a2a3e0da9e87b2ca0faac895ae2194515411064ec53895a129482a86ca821164286711f2bc538b92524243d92f2fc364574a998ea896104d4cf28e2148b87b27a4cd3b1620c74eca10810b12a629c8f04620c2048510e2451f0b12bc5457541c10731d1f0aa2aa6c93d05ec9c9652de8f98e24499a4a24a3128fa1a08947c4594a045172234558a141c2847b1629d88689da524984a4c7214a2853d511162c53515109ca6a95a2a29a4f495aea16e1623649993e434af282518a284ccbf1711222c4999352522b4b2b2220c539511094ac869411151624f495a6e4bcab13e5853f)))
(k 7 26 0x57810e5796225240ac635c9e93b45c4ed3f18e22ca888313525e8f96111f52404c88b2844886313e3fa2e41c9f8af2c25050d10729c9091909087115e1a4c293b1025551f42431c8502043f8d61d428227cd722d1706b43422d1911718c978bf27e544295090814cc4b85092228c45c650f61c4538831366c8b184d95e35cba81aca128e47c4d9b228286894a8660c1fd332e628c4193f2a229d45))))))
(k 1 0 0x0))))))
(br 113
(br 108
(br 131
(br 132
(br 93
(k 8 23 0x1421ec49c8712747c31d230c71fc2145093e08f1d49e8550be28c3514345c0aa5088a14126c6514e2420b69697310652c9d825c6193e51d1f14329c50d2307f0e25b4aa9470aa505512ca44c2843fa4e1752043991a0ce4d8a58a11368684f9464a89081e8c3284b709f27a4fcb691f0e24ccaf93b2ca27a2552717d45c2354121a62818c851022845352108a286ac842a4e122284c69752da13c6388106a114c4a7a1e405290828c8514c2291a10e328a725a8e832c5d1425843f93f13e0d4584d09810f25c42c90a54427ca3294136488a314e1ec245230821fc5b92d29a0fe4b49f8c220525)
(k 8 27 0x2b448965023c4185b0d66193f18c1f97122e11e2389b15a528568ea0f60fe56957122294951332142b5130ad2466584d9460a30f2638a52c25443b851102244308aa0ea1cc9096d12e49cb88792c25444a8911022148d0a352c26c710852ea26c318770fa254539250a21844089111a1465096514a43828c8e94a1fc2492513e254368670f2274428410a2544389213141471364b8231961ec399232141284e85a24e47caa91324632c3d92557c1ec3513f154a083f86328e48c3d843a4e26cc50a0a4e2993315f121534c714b28c2ee48c51a4251caf849d21604b59330a629c2749b0d224a638a20cb4fd170855c4b7))
(br 147
(br 146
(k 8 22 0x13b21667463d2f0a719c42d99272a09331412743c88598656c5a49c8c50f28982454154c274518ad136294cb8a72b62ec86897a7630c3c97b06f47d630a91c431c5e8bb0f2226618ad07d2ddb109b09b146b189730e6548595f0ce4ec56cc322618a1f49d14ab082f51307d06f5052f07f52c4bd3d4fc26c314cea5e4e49f93322626e54cc327a5042a8a597f2c22ec30d3f27aca861a3e27ec585ea16908af93b2c619c1389b2a661c07726c6f08e9794b0a342c1bd3f12f2ec4b83e88f1465b8518c347cb1)
(k 8 31 0x7b0a4a1a4b4b184509708f2ec9510d47c378a713b2943c91327a61861aba1fc1fc868751869185ec479864fc89a9e061294c70a529e4294b13d29a99829c95087294b0a8227a254898bd1521bc918872a2274c50ac94e2943c95b22652ca08c754c12a96a1609dacaa09460a5574a694927e4b43e94f21a9785084d95b2f6524b0862b022ca9e90d1629c87925a44cb715d17a604428550d21f4638a71864fc3197d0a58978c30de5b98a2154d4841422a23c82990e6185294e14a918628fa17921d8112d0e20ca568552c4176a7a4216ea58d2a5e28d1d))
(br 137
(k 7 22 0x2dc14f24a63a7e4cc658998ea2822f4bb13328c398a0a2e2aa4388b8a08d29e8b6a6e0c545d1d484b293b0b713a2e217d3f0bb51c54c2f0c716e2ed172ee16e53c3f17b0bb3144e89f9526948f282155484a08b75b445ca79412ee9b8338e61363784ed2528c65c4ed4f4cc4cc9f9715453904f48c5049991d2de5e4b591724a9795f)
(br 144
(k 7 26 0x18a3e85bca19712dc4f97b27e624a891d2da29a4fcc50cb45c3395712a14d10a4b84b92a266b995b08520c919710955b4928b12ec18a4b8ea27e8585b89529cc317a16e3f82dc4d89f11a2a4978a724a5d87f0aa274a990e2aaa58a3)
(k 8 26 0x18a0c52ec548950fa24c4187715a32ca888f0de18a2a46384b0ee4f8a72942ec7111a42c48c4ccbb0be58c4789ca3a24a4e44b51d31c31d3f1261bc859360c711a45c538c517b4cc43a7655d0d0c724a5b847c4f8e24fcaa8b70968e24fc5ba7229c5289da2e0ca3389da822aa2543195f43409f27e2dcba8a52ec9b89d4e42dd2310e19c3c98a282244438b149412e9989193e09c48c3792a4dc4953f2a24d8272588a510a27a628810d61e41e9768e81d52d29a4348e85b9511364944e8714e4c709f962184ae8b742cc30ba85d4e4928870e21843e8a9b421e440853aa23f847d3316e42c136475392665ec26d610b142c3f8b7494a3024a9693625e3e891a6625429a7614110e56c3f96149431d230931148594a2dd4b)))))
(br 139
(br 101
(k 8 29 0x5f89094e15c3796d0e645854a264ec6190918a25e5b8870ab15a4aca08692da57c45873030d3f2d622c3987713e4ec56a4224a8991225447c21531282474315210ee0c4308814242b45ba6609f89f3148f88f0de1ac3996e10c3e88b12a1d4a107124a5f8a70950e65485492207d22c13115634a724ec189521d42849510a2443c94a27e13e998912349707112e5b4ab95d25e524a690d24a4e44491d06b44c2886110213e509210872dc2dca71091cc5885295214a44c3c88b14e21c910979220f2528a717e23c3394f10e4697615228a6184b94a9689d896a5628a9b91f2922d69882a52115a928aba1a2350b)
(br 91
(br 50
(k 6 14 0x89a422ec1624849d1212b42ec5594e28a8e88d49c44c4eb0a10eba89398a0fe9f824a5893949ca08890e2204358bb1266184bd1317630d33)
(k 8 30 0x23a5da4242c176a68958bb4f4aea1223a3e86390e5249c812e84a7a89843a5e2b69f9271572be5a4969492824dc9994d24e21a618a09272624b49ba1612e8e889a5e2269c8998a1a4e9582fd2721c23a4395604f11e27c3f87930c3786909fa26448872d6474a692f17a11e548ab14e5da8a2161791024b84b2862b4478b315229d271274e42cc3b12710cb593107d1ac4bc6198e0c342d5b0b60b130c4f9762ac2f43e86b1522c45688f12612e5589d1275248707318616c558691262f46386a1622be898bb15410a8592b0552ec0a8fe2262fc9e92f2725ac558b14fc2c495a3a9285086b1761b4868c0a724c455d0917a1dc4188e8c612c21c5f11e4fc17c4784188f0be2fcc5a7e09e2d95b0909763b84b90e1123f88593a0f29585da122c62585d8d661820c872340fa4b8ab10e4ac9309f986274b58ab25699828843956348938c31564bca095b0d223cb30bf92e097284469230aa5d87d27cc5))
(br 98
(k 6 26 0x42a4e1042f8690aa24c9f88b04392e4f4898690ea66408941062144208812561ac3c87d1262fc4e9862625291d49484933)
(br 86
(k 7 25 0x1cc9d89749c4582b29c963474af96b28255c3f85093b49c27a929852e24852d0e22728989c91305525a52a5e12d2950b12d28219cc296d2d25ac45885342574c891d2e258450b2a24e23d4d31c2a4a1a6614321cab090a86234438bf143242639274244c49693313d4e44694d17e4bc9089086d13a438511525381c53314149c979391622948992a13104109eba913294468a1162484388551752144a8a929a2fd3f)
(k 8 25 0x2944c48f9753425143e9220791622cc244bf09d25c18c670a544c1624b95613a3f858a169389e9165d48f09e8c393f13a938c728a24e9891e272a090b50c2c44e8a748449c55010e5992e1553927e42c0c4bf1021e41ccb11c42149e9212624f8898338638bb2444f91e2744386394a2425989394e2264b9521212cc56c2fc9d0d65d4b587f1262ac1769288d1269f89f17514a99855a1624e9091e97858830c6391d0f242c8f50cafb0a0639864c50b25e53c294a90752ec4953929a624b6887085a5e2c44b8bb2924343c85892f2622acce8ea59c20d3d0e26244c539092962d2897a8a285272664752d07f17e4a909)))))
(br 83
(k 5 15 0x2122ec5492f09391d212868bf26a21c32897a664dc9e9212dc63939)
(br 133
(k 8 33 0x24e2744f8771062346289787926c5196e2440b74fd0932c2dc8f0b71f428d3b11627e2dcc309728e1520811bc309462ac5ea4e09d19cb113750c568cc893a125456108f5acba93f1252dc28c6189f92e65825d1f22c13a254969229797e12e4eca5028c9b2f4730a513717a988811425c4a883c92d15a47c2a49d2a29393f05748424a568de13723e989160a1a425692712547d0904c46f13b424c094625c2f94b2aa234448bd1252cc49d892ea114548610911f4b588b27e2b424a98a865849192126a5f82f4a8a4e15a849832ea5c49b93f0da89824a4d8451522b4518612f48496e16611e528a130cc7)
(br 137
(br 99
(k 8 24 0xb717a5d4b78bf2a20bf0fa43a5e16e9f82d86b27e1bc258a523c24a518ea0bd484ad09b25e998438c6136498c304388f54c4989b0c31d4998ad23aca890a461764bd8314725eb58a391626a9d8544c496d55c8697b5c408b21d1f0e65dc2b65ba7e5c4a985b8de2a65f892a7628c26a5ba5e28e4bd330a296e2f44392530625e9d88b23c5049292f12e28c2d87527622c5286f1252a45f926142554a29252da4d4a893b0ea2445288b30d390c199549d09)
(br 91
(br 147
(k 8 26 0x671460ce1dc5493f2ec2bea293d1cd250a60515ec7d2a20bb2f5390a9a4a1365eaca1694945155327e584a8923654083664ac8a0ad2514d593f4948689297a5457905d90e26c398bd2a24fd4f08709b4949c8532461ec21c978e66553509b1462585db1613625e3985da7e544339232cead83e8612c64fcad94f0a654491a961362ae5d85f8ce6189c839a4a998af89b2ce2849989291e47c9f8c60588fa514c393f49418cc34ac10a19c4949d21c868312a248c0ce979232a6a79332564fcab0b2ac22ecb686715943509)
(k 7 25 0xaf92e2b492a12484518bd8bb0c9a3e8488f21c2ed3913610e9784cca32f42eca91090bd26c548672f6484928c313c23e438fa0bd4e48e9250be4241d96307e4d49597b12660c9089724621c7309290d2ca63ca797728e4749190e1f46193305596d17a50462a3e3492b30e1cc27854a7e4d4ad94552c52c8497e0aca7e1842aa7256c258bd0ce2acaf88fa122b24d9470fa32c63))
(k 6 18 0xa932c5ea722ac22cad0a92eca288d0cb244af84fcbb49cb58458ad4dc3989f89d12a2349d9512d653c958930de9785da1205592219ca89352129389ca6e51c45897126234b08ad196484a3)))
(br 151
(k 4 9 0x1271621bc9597114649498891)
(br 149
(k 6 22 0x848ad03885f8ab32c214b70ca8485f8b730ca08ad0854c43a8618428a30fa5b9492826293547c435272ea16ea689aa722ae5283fa6e17e92873)
(br 153
(k 7 23 0x14b0a1a4a2b446825c6918e1e4ab8ab09e514b70c7176244528ab4fcba8abace0971412dcb889125a31c31d2547d59048a4a32c8b06592e4a89b4242dc7312551c13d2dc558d226c9d9872b65144aa4e4e45882ac6389725a5043d8b315a54c938b7424a3)
(br 81
(k 7 21 0xaba7a2a69886f1164ecb78c71522442ac9d84f97631c1d49111652d4304245318e4748706e1143788b17c26292a5a09f50c9504a8570ee59c9b9772ae5449f0ea5543793111ab584aa7e4e4244214508ad0ea5344aa1293862a824d4314a5)
(k 8 30 0x93849d1d058a4a618c0a6a25c154a113531c12730cbf2462343894f1423a84398a5c44aa3e24ea2831c9c87918a554b18950e2284b889f47d3b12726c0f4a68750ba1c4238930ce1dcad8cb0c2214468a112a24427aac87d2be4c41aca123a196a688d0f64b4489410ea2549714a15d2b44798e26c23ebd95b136214a5a8e2960e22b43192518e4b86b11a18e314b717e23c15d31d6323a1dc279231ec47d472b626c9f12112512a13e2ae1d42acc332c972be51c91a3e2b2a288faf62945984b8ad2fc48c4f18e0bf2ad6114b5342dc9b2b69b8568ab9961ec50c9710a1966285f91a26c8b0e612314a2cca39531568f83896e31c3a8811362843148d11f25431d612ec2ec5591d2be55c5988118e2625694d186244a08a124626cb29610ea56c5289549c19609e9964849f09290e4786728e504b3976274568389212c663a3e18a9f82fd2549cba893ac218eab8638e624e4689b4ed09))))))))))
(br 99
(br 132
(br 131
(k 8 26 0x9d8bb17212261c9ca7a2dc548a315a28448d1308d0a349c5c8aca7a54c30d410a31272b4cf1594cc2829ea2614e14e6da463a85551f24c9b84e5550aaa769e85513a2e4548b721a8b81426d87114614eb89172822e2568791d45044516e2a52d1551462dd1d04ed410a627c1c51f04f9429c8a713924cb89b645c9993709b14245c9b8ba09136c8b9714b41c50d2aa13b4f448a3a12d0ee234538611894f4db0a94fc4e50d2660d68b83f88d2b245c4da3a2669391e2465c43891744c24c1888d3526442c89d0ea5548e89127a29c790792265684789f23e2b4a329450c28ca127e2349995724e6842aea1a7a2868f8a916e23ea885689b1b65c45d99d1144ea4223e13d57c7713f1614ecdb25a2b41dca311f09b49d2112125a5b85185693a6889da2614a4ec6891f12229c3e9652ae1d4618b924d25)
(br 91
(k 6 17 0x55c44c55089a7212ea695f22e4d8a68b6242c08498f6474b28b288b92355d0b13d13a9682a9132ec42ca19211468f9270ab87b0de16c4395f266a39370b593103944c6b13d4842a50b47c44c4f08748c26c1ec8d2ed25)
(br 86
(k 8 19 0x2f627225c47d2d24612e278a192d49c4b438927242ac8a30c89235550b04da9a49d130aea8644ca11d42729888b13927a8f90b2e20e2b081fd3d50489850d3d1e48e8a12940d69e95d0f22843d0939235d48f9390e25f48e84517e194519131b41a4a902da8e5c44f527093a422ae858d98a310e68885ae28f89b92756c51c8faf223e548b89312429984e51f48c2765492744d2509c8792ae48c8994a5b48e9751521b44094d242a88328750654845484d8752049d)
(k 8 34 0x12328656c3f87b0e624cba92d2f238881216584048c4d28ab89525d4458e268447d3121616c4988592e204135612fc4c448a4e2c2ac82a51f4f42449d10b2de25cba88b24e1cd2115f24e99847c5ed3f16153cba95217b4eca6aae4cc2a52744c5846895f12211c388438ca4cc9f86f13e1cc3f8972ec51c48d2d0fe33c939361d413a21d1f2ea42c289611b60e29888fa2624e908931026181591f161474b310b12114a9694e0b8a16928488a547c4948711333caf853a6e0732269288f9521f82994125a50d0d04ba163b821d132be27c67829d2527249ab61361d4b087329a44ca89372ea9091d11f11f07742c6793b11a1ed2508750c13a4e12617e4dc9f95f42c8695123a595452665186915f23e50917))))
(br 144
(br 131
(br 137
(k 7 20 0x173141494a796d2462aa9c85eb4214642c750a92746193312549ca898526e11e9e8ba8aaa8246442d2526627a6194f31254453d2755c6d4c699724e2749b93d2848e8a793f2965ac9995513e13929e1f49d24a5aca59335cc535190f2246e495119e4f535)
(k 8 22 0x24a4290b2962668f93727e4f4a88ab84d9425045384309b24a2ec2c88f1d43e899a3e69454c85a7e13f4953d0f254527091172b683e9a514e0d42a9231364f4a896d14250d2d0930931f45088f09b2dc1851f25a2b4399391521e53518147453c5eaaa05c90a4493d29e6248c8a92162743a87945c2e655c852da5049a93915a26c3093d25a13a0fa428ad16e634b69890855445b49111ea795524a2a43c91f6140c63d84b9b64648b92711742c5345c9360b747c611251852b4c187724e2248e96d14412e8faaa10a554359ab3165cc1bc5b12736c8f8aaad622e858428724f4a108524425a3192529c49c155350a24e4aa9433420e4a891914eab84884f89b122284855c424e2744d8ac8d242823ab624e929232ae464bb0a70b942c2249b0ee5dc174a788515a5084dac62e62b5270a724c42cb1aae15a26c551d4c3))
(br 133
(k 7 19 0x13b0a3a6213126ca70de55d4313b2628b84d91e1f42e4b713149c8f8d097544c4ec13a2b496aea5b875122618214b915229c5f8b328611e2dca18a717e2cd470554bc25c7b08f19e51931042ab22749893d4b428e5b98617a13a47a4e30e4c44e8a718626c214b91971ec28d6309d4bc598792969d85c8bf11e22c44cdb186262969631660ae5ba3e0f655c55d1314e634a082ea5a10a4d8a912d4f42e4bd2b525)
(br 81
(k 6 20 0x67899830a8a5b88508c97211e5489d17e23e5b85c9762624d9554944cc2a5252b41bc2e54727d131452729b85c8db19e544598ad136459432ba4bc8e8a7)
(br 61
(k 2 3 0x5d4a292f)
(br 151
(k 6 28 0x93a4a48820cb98a74949b1731d449da115b694b5853575272504b5aba24e5b892a9e276a19832da11e969850ad35e2dc5394f3062fcb6972262a2937145474464c2a6615a225550929228fa2e4d4a8923)
(br 137
(k 8 23 0x12721429a8fa6a10e27c47c3229e91f0f2624b091e548970a92b449caba621221dcc311f0d65c84c4a591e4d832ad6093274989af27a9aa4a0ea1125348bae64ecd291f2d62f4ab93127a5091d2aa09393a26c4693d4d4aa865152b6854aa229a17a6793f0de27c9288f12e1e4548b9850a9a27a504bd266a58aaa3e0d6ab84791f077181185392464dc8e93111d4cc61d3d1395b4aa9352b6b58ab94554447ca591912651448d5b34221c9d0ba9421a45491d2822343984d97a1523288ba4a272aa83790e0ca8f9352ecb7)
(k 8 28 0x14524a02da4e1fcad11a4644fcb70890c3274348bf1661cc4f8a72da1945e88d23a5d8568871ac2b66192714e2ec349161863e96b0b704f46b214a791d2765145b8bf50c9385d2da5c8428a12da1543287312662c3a9730fa142b5841a762f4468870a1474458a71851704ea4a5484fc2f44fd250b92e627c892144948f06724ac685e8ea24a248b995a033a4a42a760ca4944304390a4588e9431e44652d1252a42dc9986b2751726c2621d4ab8c311229c5c85524e64c5d84648f2629687913a2868fa2e58c4594b26e4cc91047cb708f04653b24e4e893b1ac588b08318b4b445ab631ab186723e27a5ba4a5acb68b6aaa30ea189386196e21cb593b28622448861aaaba85693f31a5ac5d8610ce2b8224b713a4f493a660ada4e56856a863a89891f4e5171b61228e95153448d35)))))))
(br 131
(k 8 27 0x24a4d89a8a51a2634b193d25e1a22a5250a61fc3456510d5240ea1f4c08ee4894103ba5e8caba33a276928a927a464a0a3e26655c9788f23e524db94f14d5049e8cf07d6343caa21a44f44d4618a5574a11792f42e45191f14e8e89e89e8619b65d86d94e2ca5046895a2b25e8ae99e12e5b8678db28c11e618a326653c138bd2822449b0c8a7a348ba9591612f4a7852ae6978b28fa2ae89830c7914644c8691f1b69289289294a2dca68a12a44ec518a89b62828994f1412263486da7e1b63f8afa3e4bd354e423ca09951121543786d92f294a68b917a2dc568978da15ac0845020c8f9866d92f2321443890a0712444103a9223c94b0fa0db505350c311d1722953529615a9e88e99e5342e94112f204245952caa883c9a22821225389b08a474a8836a6a294a30a51721cc4d87d08230c6d879494504928a52a52d)
(br 91
(k 8 25 0x28a55c5ea7213a0620ee2f4218d14e49b44c3685e842a2e4dc515491023c88b8aa2ca55d511175042264e92f22e58c9f8bd46428a8c92f52c44c5e8aca9264445cd126e2c28c94b14b1dc4094149413a9886d16660c918a12322464953d3024dca89672865945194b4b426c7b13d26219e28d2513f30c899510ee25a5ea162ca13a8c9391421ed1f16112d4e51d14d2ae4949ca6a0aa13a98896a4a19450d3923e2345ea1a10a24aad83b2a24d45045d92544c28c450bb47c4bd0b08fa96b28988a32a23285da661eca9)
(br 86
(k 7 33 0x125092a5a2a48989b4c4b087b1b60f29d84d8d1524348a11495f4a593713150c495690d16c44488bb221944c4a52ca1654f49b92516650c4953111767444d5713d5241368b94a25e968509b61ec9da7215244c4095d14aa084c44b49b4e5231396046cc45a3e0a72825852532209b4b45c88512e2fc9e96114a989131426050b1650fe50c539232f253cae949276504ca92d5445045487924a4c4a890b2769a91d)
(br 81
(k 7 25 0xde0ea92a5a274ab85f89633c549132a28594d2722c24e4bd10e2a642c9694205b14260c9e8a930258425d6517a5450b2ae4cc54d394c4262969b60a5494598f61314b537092a92584ab93b0da2a46d82452529c998871425349ca1a25e8c9430298bf27a50ca68b91029295127252c998d11194ec6789ca268f91d)
(k 8 31 0x16c1bcbb2924ec968a293b14e194af8bf1528694b17509d4350b0bf1522cc524872941362d89690e2ae2be5cc4b89b45c9d9651174b425a439a26448505610e13ca589b17229c3f04790e5e816d2d17a5f885843a5a8683c82147942c5d96517e434531b61522748b953122534d09692fa204689412ca89812c791612fc898858ae0f26194d1b621c7709d92d2ca5999d0ee5e45f8bd14e1c4a091312d2a42c90d3222e83c8bf10622c5d93b17236c4391347c4c42985489b2b6479490ee4ec45cbf14e10a59889a1a2268f8db4e525037a2618685a6a13912d4bd174740479a22a4c894117a2fc3e896a7e92821cae8811229293a2bab193345c4596529636c33d1346410a89aa215f23a4645e90e918504a2a4a4c44ed390978b68696311722c9b95125a52c6d92350c262968850a088b13a929222e4618db10e58ca191923a6042f55129a4e47b)))))))
(br 84
(br 131
(br 93
(k 8 21 0x11f0a6a3e4f48692d2544d8a308317c1fc3497310a1449094f3144f90e1369f84293d24e4b4175252fa23440838a820d2204468c51fcc08ceac229a9091e0520dc968410aa2944da6604790a48941125584939210821c42a8950811fc528a610a12127d3d15607a1749507b27430841136154a102ea4a23e4a95113a2a22848507328cb70628d22749685f2be45c2b83496e16e42896946574208348aa19c468a513622821a4893f13645c3c9132424f87f24606c1b8450c220c4a9962c2504a893d24e2844f52111a4344ec6513e45ca7)
(br 81
(k 8 29 0x5285055d0a5494c50a232cac8850e6604d09791d55844d9551023724882344394147c9fa7a18a214a114113d47c0889f10a968bc92d0e626c62939082584390872b2245370a3a3e23e6d8a716e1fc4993719663c4f93f1221cd2103927228423d3d121102659670c56043c83fa5a50486855a3e6789097116e57cac8a10615549b9412da898af9672e263ce09532da51ca09b127e2b4ce95513d484bcaa20c516c4b95114a254494db1564fc16c47a3e1fc47cbc83ca7a4949f90a15f21c7716e938b082eae26c4c09752822b41c8851215444b42ac912554d0cb06510a488a514e484276bda4a2a2a390d28614a628428cb26c1852d0fe2dd33)
(br 75
(k 7 24 0xab0821963886306919623c4187315c508929022b42e87912544c5344b4ab26c2c218a929412ac568954844683f8ab2ae3d8268a10aa4380fccb24c484659392be1cc9d91326e4b4b1a2e22e53c9d88d0ab0c53328e090a96a9835ad657c3d9270cb1254844987f2ac1843fa2e1ccb7052ccb32a58ca68ad554929430e636c244a50c54cc468b727c1eca7)
(k 8 24 0xaa83490a0f4b895b18a10e9d8650d64fc4fccb23e55c498ab052d271912c221c91a4a10a6596e26ca086522e314604358938c5484cf09399eab89308713f1ac494429360d6329563f8b095124255c9192527e47c3389699624c4f8f2047a761dca3a6648c9295f27e21c4185f13e24cab8ab44c23e4f4928cf1fc5352d28e4ec4f4cb12625a2ac8724616cdb1552c221c1287f2a2504a190d126284a713d0fe24e6d8b70fa47c4e98521a554628cb2542ac9381f52708126ccf13e0b44685315121c5389528e1544992211f21a9f93722e51c899230ee1ec9d8cb08749ca5))))
(br 91
(br 66
(k 7 20 0x55c43a3e3f83f92a1b41fd3d09542c24a20ca893347c5d51749c2540a48748c3c89ea2627aa281f47f17521d210aa13a0be1f44a8fe1545d83909a5444387116c49c1b0958348d62ec43a3e32c278ab28a42c11e3f8931421f44849d23e8b89595744c21c5b0690fa3d852c7f33c3711f28c19e9392b26e1ac51491abe0d2a685ac8f11a2844984d2e22751707b21c0d8438372ec20ca31271f473)
(k 8 27 0xa21c42843e8710510c2204ac93d2c29283f8961261e84c51f24624c418a1484451215741262558d07a2084b8a58fe4845f07d13a2849e8cf1961284947d19e8589989d45c1424b84d0c21fc67aea12624e508da14212e1fd2725a24e8b92309a1dc4990e2a224a07b1845d12a21c95865aa21569389293a12a2f831020aaa2746d25c550ab2964ccba83e84e86b0aa0e4469510e24a9211330aa928348be24a4392e48c4b49c853246504aa8bf21633c8b8872ea184388fe28221c4984a2d84ac25d1717445c7106148cba94d27227e9289284a52c45d3310e0e22843093124289a8a10e216508770d41c412a2665092147c692ea29a50cafaaa26657ca68a74fc6589c97513a8b8494691424fc4f85f2c25d48ba2631a4944e8aa196a297612d0c25444513a28a3484d2ea5941a9230ee27c46885a4a1963f82510e24a154930cb2ec13ca124e3985f8cf05d47ca3))
(br 101
(br 103
(k 7 25 0x1a4b28732a257c9584848baae4948f95f2721545687d12124a268abaa25d45156505526c24cc525c36d7b0a2a2657cbb87d2f655d4b1170940e653c9293f44c8f87d2822823284b9b62f69083eaa212e4083e95655c5383ea5612d330db07125c7f09b13724c859460c52ee1cc3fa962f81ec5523e1b43289293728c6344d27a5941283990a1dc4cd1711724a458a712b1fc91)
(k 8 23 0xdb05193b2e24f8a50970fc4aa3e12e3d8630184bf28c4287d14a5587709f48c5388f97626c399530348574f40dcc513612a4883f0965ec22c6304a4cc4f44841953d3142ec9b13d2444841a53d63427ec389611625c4186b0fa1e4a094a4f860c97266624bd8c516c27a2666292e18c2d88109723c25c670ca2144d0650932946297b2663085297926e56c4289b0ce1dc9983c92618c730458974f4a745c12d0914f43c881242ab89f9375851707e26c9d8a30831cc1a8ad10a494bd84f49758c5389d89722e5fa160570ce42c5194115753d1f2a617e9185f0ee23c2ac4512e2545389b0e63147f))
(br 139
(k 5 12 0x2092d09a4e498aaa1c432881142226254498871164289d)
(br 83
(k 4 11 0x9da4e858a3126284a69391764cc4953f)
(br 145
(k 5 19 0x4f8ad0bf1dd1f276514369210f64ccb389290e4dc2d8a112626c39927)
(br 146
(k 8 21 0x5d80dc85a3e24ca993b4c41293d0c25844b88588f83f27c4d8ab10e5189da8a2f699813a21cba8c523c2392d0e65f8854842be1f51f4dc4c417147d571c49b88d17114613e898388ce27421c4d14b4f485191084208518c223e4c42690210a49c42d3b126b08939574fc0d247c5187711a4787d1264b85185993b49c9697129a24c9f9331cc4f49094f1fccf0a311a52c3f8518510c21f4968ab2fc31893042a2647c1a48b0aa234268478fa226308930ee1fccf028d5f19e8f90e2be24d3709f25c4f52124407e33ca34ac33c4dc2cd2742ca188712147c2748989b0ca1ec1c87f11628c5f90b4c42145c51f5e4ad)
(k 7 27 0xa68868a509110e3b87f47c1b52b0734cc2ac67a4e13e9b99501563887f1b633ca6a72604b8a3e204d49792bec284d9420e64a94624eba96124218a0e252a861469682048714a1845085688f33c3e8910284a32624fc498452ca1ec4598329a54c6da722ecba94f11e51d130a54b45352112aaa9450678438912565849b8a110250c5312a514a30fa26c28c7324219c2b5270fe2cc5d90a0ab2fd0b))))))))
(br 131
(br 143
(br 91
(k 6 14 0x16326648cbd8ab13a28457d3d0439552549ea820d227a2156952c1a4a68c890a9081ec951423f83b9460f64f525)
(k 8 30 0x204358a08911175a43d9670ee0941c9472c620c2a86188f2742744f143294950c51021c4688f20f6bd88b8c51069080fc9752c1a523023c712546585d0d61e4429231061ec5287717c314349b612725c670a52e412e5594612245c8d04b8ab2443c8a3172294b18fe1a2122508a18d25b4244cb11e17c2940d8174278a12443f86924612c951461e41483b8aa234710cb4941545189d0a2494428db2426286897228612e0e24886b2ce13c9692a36c9082fabe48cc327c5046c52717b50c5c89725a5a449cab0fe156518544a094a29a4a85292228665c9d14b2765eca32fa14a3c9b62862764b4a1abe63cc98672ee3145ed2327c27ca1969146a385dcdb36663ccf99312a4ecbd9a128e6453d1431412ac4fa422762829192145c49cc301b1462e428ca513b25a50d4b2ce2be8b89d24e484244c358c87))
(br 101
(k 6 20 0xb798a57c0e24f9711a22049289b14218ca089121a4b48ba762425453f06893e29450a4618a28c3d8912663f8909332a2284a702d8908f2534af83d254968730aa4943f86290a17cb7)
(br 150
(k 7 29 0x7f10d09523ab283ab1a29c3084d1652949e847a4e0951c5a93420ea209792443c845165214215551020612058109192a27cd118d04614a6843a92213c49d3d08e2862d85d04f26c5181fc7529ca109f09b5c5250911461ec388790975046884890e254550a711e25c9e9414cc4f4b894110e072428a32dc286508c697268492a4212a246b29892824e40d59d22e43452834a4a5b49d)
(k 8 18 0x60c48a7a30c1c53913d27ca39131274ccb88d102047f474a393348c315690910911c4688b918a9289292312250caa8512d21511725e4c896367caa97324a51cbd96927e8e87228213a9196914d49cb9862a2628c2752104ea9a9e8618ea0fe16ea78a19b648c9e8c213e5581d46129c2eaa68ab23a45c4a93d2ca2148f14b24e2542aca314e274a394131e5cc8b91357c4741fd2714157c4e89b26644cb984f24245c9128413650c938c517c9f8a794e24e1dc7b1414344fd130a74cc53d2304f45c1ec1951d0772449984f24614d49d4129e27e898afa4a29c21c9b22e08563caf96950c8f123062b061945384d922345251335044e4510c50ce8e851a1a2828b857d1d50c57ca127d3b))))
(br 83
(k 5 22 0x254af9232622664ed4311e674c09270fe2e44689d45c50973143262968a1a5622ea396524a11732cbf)
(br 139
(k 7 29 0x928f92a5743c8810812744e4772c229a9089e8712144cd750e626ca28315612e21e43142d94a474a689886255427c5113d34418707c9f28620d7b1611a2b489ea821232824aa4228627c810c510a508228b70ee1e4bd8651023085b4b718a0ca4d91e1cc1364ccbd93e488508228de3a996041a9a8f91a27a1421e4c50a1234ba9450e63f857d6b11d26612a9596e58c4e84aa9a9682552d32a93811c1f06512c9e87712e2729f8834ec18cbf)
(br 58
(k 1 0 0x0)
(br 67
(k 7 33 0x659530d25eca384f496a9a68420ad216c1288f1692ac4592a2343b9210ca2a62acc51392745c8b3027cc528e4344888d166b19412ca54cbd92728c57c8e9390fe6186296929a9d8a19b6146528830a52fd1f03faf6919450b75d424230e6d8710c557c8e88108f2445c84299620c49c5588d2fd1f25692961)
(k 8 28 0x12114d146938a384185513a5ec3f9312425c430812aa68f6428790318f69289291a5b93b1662fc51827c9894649c558632942149d837a4e234288632442fcb947c44d61034a4e4344d91314a5141841dc9d10a5154d1224eca10b59412dc488bf3062aa9d95328a48c929472c295865d4d18648c3f8b9122434ba94527a4945282dd1f2665d4c189105ba3e9294527eaf88fa565b49d89b4b40b484fa9a4a92511d1e4624a6a7a48d1f2a624a55891a9e11f2549e87967c57c9ea5a14f33a5343f92a2343c89f5ecba88f94d18a4b5213061cc4d9451465b8bf0bf0f69d84f8a316e48c4b83f16958c28d5f0a260cb793351c5ed6750c1fc50c5085528a494690ca13e6285f14605753b0aa4c48691d27c9688318a8f94a18ca985ba4615c27c770e626ccb)))))))))
(br 133
(br 132
(br 137
(br 144
(k 8 30 0x15aa095918d5842287d16128424d551252344f9c907550c25c408aa30e9f82347530c5049faa20a1b6aaa9a527642827d3b27eb7847b2a256c285c5533145f8da82d2a42a44f87315322ca50afaa22b262a9618a344be8a56845c49693b062ae2c69a114a33cb90beaa22a4d0975286172528528ea5041ccc519455c35cb097723cb58b91a26ccc3a7a27a28225a4589b27aab81d55714a2ec4f9734ec22c5d83a94a5644d83a89a615170a5282d08cf14149c61caa93d4fcc7)
(br 139
(k 8 26 0x10a1b232c4d89f1522145c85057110a5846127a144bca8a25e32c7514556424c9d8e22821763aa4e065a829592731418ea097160413a5c454961312685450ad49c3c85d1555645c9021221c45c4a947c07549c2e9690d9515412de5acbb855589126a9854a9628a8f8938aa4fca193b25e508284c518e2e48f9616b418e10a54a82528364713425ccaf94b2f2126979ad2b2294c09896145c45681d42389b0fa52c4fb8a4e850b422e2ac85b575504504c505d32a5c81ccad13a2a44f98528ab081654114252a5a13a194d1)
(br 104
(k 7 19 0x14b5c45a567286564c48c72fa53cba842a5609b13e2b53b13b55c2e4b715f584958570ce50c316b89532c233c9598e49c5854b1594f5250b3aca15aac89296e584be856a3e52c9392313d4ac750851654b4b0a7e27a50ca593b2fa4fd51)
(br 99
(k 8 25 0x1c4a88b88a913aab8b8ac2285450ea13b09b5c52f2c235c4788b2a6a0827d2d50c2569683eaa2aa84ad2d4f41d413eb88a32c22a53b12f3642ba4a2a64ed770a29860a130d3b5bc514bf0a98b91521f5571469189d9590771bc5f97616e2d292926171264a98a9aa24ec15d433028f82649b1454b45298509b4ac5d85daea136aa895a7a2fc91b060575c46313d07559c408bf24a56c97a4e0810b715aa0a5e1b45d9972a649cc29612aa2769286f27a48ccf0319572da0e262c4989d5c46456512b5040e22945c932cc85199e1415c441081585450b8932584c69793826b4c2a5a2ca2aa969792c26945b8ea136548a087d17e47cb28711163642a8da0a51d49d94515250819436846902a28cf15226cb69a50eae684c9514f53f)
(k 8 25 0x9689b24e1f4489790ca25aaa9523142a44d87d12254c2a87518a1ccbb8a3186b8854942282c884d8618ee97897aa21321846287509f1442096e28a5f89686b1425c85e55547c2c25498511654c8fa7a1725045f93d08125a2844e8912824c8285452c2cd87d12714527d530c62c21dca917128216155d2d27a0d925c3b8cb07727c5d97318a285450bb16e4b5874ec142ab87d1022fca082753d57c5496125e32c1f9ae13e2ce2a4a32a62fcc38d724e55d8b0b90ca1325b8a915f10a5c45d8a515c2ed53171314514d70b096e1645c8a114a4e89ea4e2889683eace53c6b8c527a294489511d52b0cb0ba11e548548bf26c499770c335cac8bb5bc2d29d89d8959572a24f9652f2285452b252c4ad4124e25e6787511e47d7d)))))
(br 143
(br 144
(k 8 22 0x5393b27a5c8bf08114e5d85c8a527a5f4968814a422c430bb0a7142a786b17e5f44892616e0825dade1164a45295127a2a410662c92af61b45489e2fc9d8a992650cab0418a10da458aa8509165d853a861ae6283297214223c771744f427a45aa64eca194f3165bcbe822c832ec5f8628da61c53c93aaa1562ecc586d17e2182948b64c470a52fa50ccb0b497d2b2545250da554d10a528e6149f9832aa50cc70a59165c45c92f30e172aa8488b92aa1d45b9562042052d07531ca30772fa129314be87517e458bea4a1b4315710638baaa84590a276568a385d2042b4cb1bd564c3)
(br 104
(k 6 15 0x2a6db8a9b422fc4b4235a139a25e9e8cc8ca24a5d96f2e4c283a93d17629c328bf25e3489eaa205fb429298e1724b41e49127e12b312564a3ae69e89697ec58ac8fa1834ed7d)
(k 8 28 0x2a22a232617d6155115695a8a2946297e204aa86386397e5cc4e95516e29cabb062ce50859cbf51c938c18a1b0e9d84ac204a30a130c6b8930518e22855d51450c754bc5f411a0bb30c7718e9794336256d4514a32ca39732aa8b85c45c9460aa5f9c135a214628a505f88f13a24d7145d2d05fa5217e6393b6040bf5c43e8bb1c4b288515d294c088b18a53d590684a10da56ca18971722ad2f2e62b44a4bf52c49c63aa633e59c8b9472764bcb788f13a15a2fc3298e52caa8c51e40c31744983498e0ba458a50ae98e9783a9460b2a894230a229594f45c4036ae2c4a8a2e25196725e2143aa5622e508a508b5e4e09592a24888b9452a617e9f8791292a64b4d089d3145193d07d2f26046386928452853ca5832a56a297316b4f45149eab231caa84513a605912a42a6a8820a5e2d29e861ace2fd25)))
(br 146
(br 104
(k 8 20 0xa78ab11e4d8930ae1ac63863a5e29e0f6639af1769e84ec9116555c3392150c2cea193b0be1cc348a18aeb883985693648c358c709d4bc7716e2ae2b29d863aca316978810a198eb389d9615c431c7725a1065c49d29e538b88214254ec1d96f0a20b62152d2425c829d3b28e146ad853a422a6b3afa2a61524285193d284398b18d228e9389e9474b42c29eaae27a90a560a70f2146238c5a7a9d85195610a4f5211575bc54d4f24654462d4332c2aab08b3ade31c2149b12b5f424c8f05a11e3485113d32cbf)
(br 144
(k 7 27 0x5cca797b56cce95d2b2c48c69c532c629992de654256af93d10624c6baa6276a595135a1465cca8a8e5545a4ac8a936a664408a1169584dc9952aa9694315929653c548c54bc5855715927a31cb48a52ae234cab420916d4628a397319655495ac2684a8ae231a2b6b09712d220c6b8bf2aa22c17ebda8e27c6392b2b2be83b96125e52c9e99518d4b4b9)
(k 8 27 0xd09429785c54317129cb0ace1264782ca7a25ea884bcb8ace6b86b861c9b28d5312d2fc59cb0854a7a20457ca1ae2196a296f0baae22e29d93d2e63654713d16151c968aea4e1f4b79856842beb8896a8e13e4b53d28615f4f4b496f286658b0b222c26c8f2155594a28cb0fa5bcb9aa22e225a365470ee4f4c88cb0ab244bf0a955c276204a894253cd693d2ea60ca3850aca276c4850b621a4594850a3664488b38d708550c418ad2fa54430d5718a244349475c43158f15748c57428569332244919b213a595730c72522744a4a127a54a5e958b08a717e5749e8a8a86ac94b)))
(br 158
(br 148
(k 8 29 0x50cab8592d656cbd93b2ce32cae8bf2c245d2b3021573159536a144d28a9a5a0732843b88f1361c43c89d12b30cc70af92f5749696915a22c574a129418eb28c22ba25a42b0a53c5754b09f1865745b8bb1266dc50d4f31a1b4314a709dabe958bf09f2ac55c6515d2b46b824cc514a5484286194a27c3f99622e50c958630da2b4508d71d41265098e908c29992ce53c5f89b0ca2942285386b31e54ca794318e63495995484658c295a4bc26ca92ba9f8196c898a21545)
(br 162
(k 6 26 0x25a5ccb398314a51c8b8a329657cb494f11a174bc9c537254ce892f04b45492f4aca8b12654b3b420c42c95d0b4a56c8959)
(k 8 27 0x10a13e90851a4e2fc4989595225652849c4f8a32be95aca1414b42a5650a90a906d2ac1b146704b184708b1cc659ad06b27d2b12b22e29c5b8ad11a30c5188b12224c3a89f10a1cc328f225a58c49a76256ae83981fc85594d104794a51cca8d72ee6d49596b30619651a42b081485284798a2e86d126242558ad0a918aae86288217b29e61d21312aa8a38a8956518568a91e456d3f1512aac285589159428e5193a2ba2aac49a2a981a245d5531a58ca3ac253ca19512ba54d5904908527d2f0611570a750c4d94a35c2ae90aaa0ea3684692d2c64ec4d84514a505651214fc1b527050a56978959a204fa564fc908ca548505550ba2644e8a90d11e452a2e2825f81d5275644844aca13422fc978d72860c4bc8413021c468965614c71271a22c6b29432a2654664c292d2c25d4489911a22fc4ecc28ab17e644328359a2b2a5608a5285298e484b9)))
(br 144
(k 7 21 0x3aaea584574a795f59cce9551ae5b421543055afa5553f1552a65cc0d64fc638d714e63ca7923615292da6943a9432845c46913f32c54c2d2ae93f4a4ba98928e554c5042ada1475cd550a1a76205751522fd410b914a968658c2a7651c2e57525a345a1)
(br 104
(k 3 7 0x28e4ec8528667cba9a1)
(br 151
(k 8 25 0x519652da14c4b89d0ab50cc286c94a638c509d8ee6184d8d72da3149f0d91442824f92212e26ca88a35f422e618d955c574b28d220c20c2ac5187913a4f90a282544ab8558468972ae6195151445c8303693eb2846946508b289da8a5044184f94228a6c84e86a28a2a88d06505d1544e82b90abe9ad1571e4514c2aea2ca3a90214a594638a70c750c5f99b0fa918558b8a8a1d4af95b28e48c31ca51655b4ab883122214629855cc1569d8c729e274b98a114150c08258ca19362343e8d72be9492309b55ca9)
(br 79
(k 6 13 0x1c467d412da172295653220e22e4288ab18e49ca3ac214aa884e8d9286314a08a0952276545650812154507132c4b459ccb0ee51cc307713b1ac91)
(br 84
(k 6 16 0x31c628e218415c5949f94710a968510ab0fa294cb2465f8658b29564885f8a70fac88659020be1dc528328de1366395f16e2ad3b04e97e644ba8c7554ab8a1)
(k 8 27 0x25a54c8b062965504b79950abaca2349d8490e61d43297d172b386298361452ac217e2e8c1aba17ec89510cb07728e2cea786296e1b22c85bae61f45589fa7614620d9128615c274971ae156245171672848b2aea285f8514a08a322c508a53645393b19655d2908b0504bf252204919832de53cc58595143e86d3646595727629c508750bf3159f0488771651b23145387f1225f95722c3a85194a645ad05597e204d69650e616528c6508b294be8752ae32d7504fcc199159428c0ed673648b12d51c204538ba28459d3b24614522d750e655c558d625a2525f95111750ca39750e6274488f21430754b45f88d28c4b4d09421fc3e85093a1e411529143194b986903894617c4086d0ea2b42c8a10d6174918af98628a348518f235c3e9b20a3144968c32e60ecb787d0a648cd69751dc4ec9694a55cc7))))))))))
(br 144
(br 137
(br 134
(k 7 23 0x5c89f84fcab8bb146e4a5a3a9850a331414a968c647c2a5550f22b667867aea32c28c2848f98660c2849b1960a52a4cf14325a5c89696e23ea78a0ae60c51d55761c18a15f295412ae5552d4ac504a18970528ea348a111f19e284a0b0e56c2dc63b0632c2aa3a94f2e632c1e9252ae6d4a58652b66847713f4ac4fd276cc2b6508b91522442894b2c2ce855c54a82664ba96124e47c5c85116e6b8a592d4cc2842855714f57c3c8bf23e2e571)
(br 99
(k 8 26 0x24c564c32ae0518ea568568c20c2408d11121f428cbf00aa765c81dd552dc1ac9f0f212654aea17e2ae1597619b14a1a4d798717248cc08775d4cf14159c61d1f13652c55c569550fa5dcb393f2e22e2b79611721025482949362c2ea9694627a684b894347c0f49f8c58aa28662c8f94b146635a12462a5591710bb1465552d28441171172284ab8a90d095a2fc2698d15211635a2e22e618b709f2ec8a84b8ea2e2518cf15c3228f98317633cc092305750ca596722a2e69da6a1165d5271570508ea618a917633c5188b94b16126c33ca32de55430d3f0a2142a1a5a15129696a6a1712ed7308d08b9865287d12e1cc45c891524982fc930892b45c8c318d07)
(br 92
(k 8 28 0x142458a511e2dc4d830a4594315abe98d2e24f4b08be9352c425c8508b494529ab0b731422abe93529e295750f69d85093d26a294478b713612e5c46b83909e4ac3d8baa4a2944d8c510a9d91f6545f88f84b8774ec4f8bf28c08b25c5b87723e644d0a762fc9e8831364483525555913510230c1c8570c263441ae22a83510a65c568ac94a2764d89e98a9689d8b726a6884b84f8c311e1cca785b936116628910975cc22d1f4ec13e318f648c49c8313b3442855f60c13e1f89daa249cbb1530d6a7e9694b1254ec32835a7a162528ac98a12e17e56a3e0c32c53509698a4d4a119f25a4d4bb45c25a25c811a220c528ad12247ccf)
(br 71
(k 7 21 0x6288d1365d89314656c3c8850fa176488508ad1462c88b9121365f8d715113e528284c50522b4ac8cf2a42ec41c9b14616c498cb04b9622289f0da0ea5086513f23427c8519d2aa4d4b695a12622c4f94a176a184f9ae25a32cbf0baa6a4b46b8a532a54ac212209122a4094619411a589761a94cc9b08131428d9111216228ca112d6042c43c8d222a1861688a90a6049a8428d2568488fa13e528529ae2fc0a49a8294b15842c8a12a56f)
(br 82
(k 1 0 0x0)
(br 64
(k 8 30 0xb72c21162dc4b89f2c4508a33322aa10a28c544bb54c509360ba548ba991714d684ec3696254535155322d085b83d18a2ec284c88a61654105098726d7d0cb1170f5a70a32c231848829ac20a69699e0bb14c428a30d61041d48a8c510a5b8339223986287d57c5445b96114222c8f9573522455b13522a2a6928d20b158416cbb1062845d4c2b122a22c57d01cd532c43e88356d8b09f13628c584cb0a920c2c46b2b650c8f8593222248a8c09422b2629a11815f434ade0c0b32aa9252b22aa2ec5b8a92ea194c69a903aa0e5d49b10a20c50ac2352349a122a5457107514613c32d352764b46d52b1852141d55108d5d4c30932c25f4b78751866b8ac86b91224ab08692a2214ad026cb712d28c1548b0552143c9612a2a985846d10a5d8aa8fa2a64883d044ab25857530e1a4454d71866156d)
(k 6 20 0x2765d850b124d49f8630f22143a8c515a22426c930b725c2eccf09b32c0fa1a87511233caa94318a214498792443143b89356c3449d94612225cd7)))))))
(br 107
(br 69
(br 134
(k 6 17 0x51c0a74b5472ac3b95f3020bba5a9497332aa5894ada2b2928b99151261d57d12953c24c5652d504b887312d4ac47d83)
(br 143
(k 6 20 0x13b18624c329175f42ad531a525a5c85cb6a18ecc94f1025544ac9dae22a653c419593325f5251551b44eca7a6a2a6628558ea1060ad2942955d2246189396d64450d4f09718a2e83154f52d29)
(k 8 28 0x429472aa26c5c8ad0890fe4a46148514c6ac732a22523c853866276ba8bf0d627614cc509d912554a08bf29e0cc5b1731dc2e45084298a6185685b18a102428ea2fa1a4a985c8ab21450d990e64a46313b16d5052d02e58709750d290e6454d387728e14a6189106d4d4aa8bb9875cc348aa95f54c6149d8936242e6a9893a6aba850aa222e1262becaaee142938292d24a5990a521453c18ad5a52a48208a51530e660461a5215a214b915651caaa5a14a156ba94f05761ca899924e4d48a9555042144a44ed5f2e615aa9896b120f24994a2828a97113b2e4aa856a6a0baa3839a4e63a7a5642144787713b2e42e47f08f2ae16e618d229c4ec2155350c102a992610a14a619352a61acb88810e62fcac82d9726381746910a24cab0624a50fa2087326a454a897d18624e4185d28525)))
(br 150
(k 7 21 0x9f16d2ee29ca1844b0a638b0952152b885599614ac0844ab20bb94a9e9612b214a478890aaba8568e613b2825b49290723e282a195931c751252da694c29712ea868544c32e4504654d2a1a2b4a193d23e4ec5584b9969485489f1b45642e88955426c1685494a2245f8b71861cc5c98a20e5dd35)
(k 8 32 0x1531260ba4887f18a4d45b8ad1720811ac2784d4b093d2443a88f0c625c3e8a52ac5687b16e2844d8891611fc42824ca11122a4c705d18e3986388910213c4b8634a423c3f97b29e32c6287d10625c488b724a2acc30a71222a4204cb1b45bc8389316e4a48f8ee23e1dc50cc70811ac978b0a9e18e94b323384cc19d490625642192b196baa1a1961745289d8d63149a93e0c7524a78b71722a44291f2fc1542a4a495949415cc50f61d4448409262520934a43a9861ec628cb152434a512213e224cc90a0c357c9497e18e2a4568cb47c0aa1a4811525b83f897117294428c52e479028485204479291071fca99350ab1369286308550c9e91f12e122498a513b08924c224ab09e28450c9b31c24c4287520c2dc8f83c95530c5586b0815dc9e91524aa48559950ca1f4529962922da504932fd51)))
(br 147
(br 159
(k 7 22 0x6311f13560c8327a4ac53c8ba9223e33da306309c47d4736664c5043d11f14a6ccca8bf0ea6e45c929129674214a995610ac18aa98b20450946091624a98cb1a418a519354ec2525f4a492b47c9e8b915a2c4a095f13645c4f9610d217e6593b18e618294ab48c28d2f)
(br 186
(k 7 23 0x3145f4a732a35ec492f2464cc9e9352822561495cca73325ac8b9872be136a993d153505670772fc19ea4a9e5540b94957d29e5546287535a684ac9954345043b86727a5ac9195518a6549a95f0ea83827c5f86d32aa382669295b51c672d21e4678acabe48cb585643b88f2446791754c51d4f0c09154cd670434538aa19c91a8e2f84957d4ec59d351614f41954105d21a628d98ab294cb)
(k 8 24 0x2a65644d8772da584b391516257ca092b27a1865f89ea5214747cc091525253d0d1412526289e90a0a723ea38acb064f48b8cf0a54a462a92142d989ea4619615957c8f9161163a92326a336c18cf149116948ac95f17ea08458b9246504c0a7a282d885089eaae4a4af8ab326634a997b28260423ccb45c2e6284a71762b66184597e1564289b1495a48386199647c918ce2ae9789292926a0bf32d072564f442a66cc811647cab2bea387922e60c3b850a6a0f29e8869350c32accb19d21a9198b0bf98d4f52925e22e32c459352aa494b995917e28c95a8228e2855361c22c9589598e504b094915623c9e9351c329c338cb0e64cd3b)))
(br 157
(br 97
(k 8 19 0xaba7a32c2087729e01aa9e478c51564546386b2042045525209e1435c53d22c2b6674979695d4639292faa48a7aa23225bca79411561969684954327c458adafa52c9495126c31c5bca1abe0fa6dc2e52d29e50d5704f98ea385cd7525a5b89689b2ac4a4cb4ac22c6585b4c516e544a08731dc6391504f8ee0bca3abe9f8a38368ba8ea24431c850949026284594a0ee31c9f0c72ad2b19624c9ab0e14a5f44996f0c52042ecc70ea4d42e46b1964951f)
(br 92
(k 7 23 0x494948a19250948c55a43b9a722ca58acaa611f5643e8f62ad8707758428e92a922a6b98b48e615330655c22d692ce286be8bb16928c50c43256928652da2ce51d495d41953149b2be0695f4da9a718a538a12da0ab18e2dcad87714645a5223d1505386b0bb4544dafa23c3e9712b2a886148b3025eca895732a5cc8f8771a252c8ba7a2a627a2a6b4aea52d3512527a214628a50c556494a5a2da2de958a722a4d53f0a327a53d33)
(k 8 28 0x629af3562c22842a6398bb152116298a712662862a86234810929122b4548a13226acc70c552c24a3155332a52c082a9ab2614b6b0e1024286292518e3282a831d8b32a614659434b4508a92ac31c2b46911628c468adaa62143c88bada0e64894b29e9e8a983eae228ca596f23c4f4548a122a24c9798b0f24b4468850fa5652902352518a56cb4aea4f549092a5a204a0a660adb166743a9675d57d09eaea9a8a38b08a198e2b62ac5687d24c50cbb11e1dc9994e14224ca48a4a7a22c2847711e1cc999360ab176a1a2e0a723cb109b286548a9a9e0ab1124ad7532c23ca18891b354c9f0ac91e62822c53b0e6f44988515a4d425ccaa5a23c4aca91961464f89eb164bc999494a4a50a31365ccbe95f15756cb694f0a54a426d2f2665c42853533a454acaa2082294628911569f8538bea8618e518638ee53c548cb0a323c4fd53169326a8820ae64d51f)))
(br 158
(k 6 32 0x25c55cc34a49998332a2b4289352ba5549197328e57cad86729232c09f30d291dcba81daa22525f8459261a450c9106d50447d53316344c48a9)
(br 97
(k 8 19 0x4683f8811161434ad572ba4bca59494a45b51f12b62422d550948bb41d35040996ba8b89574942da9197328220e51c8f23e4d419d8114a6556f0bb23e25c61c7716e234b09491834fcbaa1a30255c52933306584a38c0a464949a9552be5ccba9492e42ac8f8af9722fc11e16e8fade22c1f95f286a7860d252fa50d4915f31c1a4454932ce6341accb23e1226292d0fa12d314a543422aa18cb45c14a869832da2e4999352922b48aa5221a1d44fcc525a5256109109f12931ca09512942446b0a345421a5298a2fc4a45183598e5688f8cb07a5043492d04912e11e489411dcb10e0a52434638830fa26c5f92d0d2b48588a52ae5585895722a214628bda2e22a4f8c72e44a48a8ab25a2e4528ad92924d4941d59)
(k 8 30 0x4a49f9752c251c528a8a6a3449989b30227c8390d0d252c9195f04485b3166286394a1a447caa8ab2148a82251f143544a58458448be25cdb9a92e251c3d85d67c17dbd25e9289f98b1dc21a55442a5a2b435853a8e2fc97892a864d93514711f4fca599f5ec41c9f13f15341c8b9553025442ad431cc24a2ad6727e4d46299b29657ca19553029986bd713065dcb598d14a5b44291513e59c314a89852524553f2ea1468393525e1cc99845b0210a4d9472bea78ab95b48d59123031a3eb8a5618a22c3152d14f4fc558390c218a94845b0a35aba842a2a22aa892b52413e204a8a4a6b49183194a314399491491dc41d1706914a6554308b1365b43190a2a2be9350a788322c51cab19f5dd1f256b9809f50c97ad247d292c25243e83e94a4d4a39252aa5cca1)))))))
(br 148
(br 107
(k 8 25 0xa490d2822240ea508a54f447c505491125742745598e4cca194f04f16758d3d0d914a2a41c46187b1dc49a1a97863843499902504838d61545291560431d5302742dc6b30d2f0ba53c5499b12e07d17221855282a19ab0a161c318abaa64cd2b10d2664ac52d635840811964cc2e88b15a1f4a922e575250565712050d0468fa30840ada1722a8868d928652852a7a172328389614ac4348f85532a4ac9e8a51d48a8f225e0ab4ac389b24b430ca10c747c6586309b24c55d591064cc52d532c253c54d075441163085d0411d4368792b21f44689711250c104710652a62344e8632e411ca50d922a294a09560c63d84481888931c9326628228230ca54345048f9610d64cc5295215253c868a2a821345285b1261b48312b14a2ca53c3195224c9b2fc2fa172116a8a3e41c9390d05298e45c86a5a52cbf13e55c4348127a28535)
(br 97
(br 134
(k 7 16 0x2e458c53d6713a61c2055928c58d2f14b09d4bd1f12f19c2c25956329e2caa0a7e2b604f26d2f5dc3644bca112647d6d08395928c419a923e4d46ed4b14b6152d18332c1021028a96114a25ab6865046518831969382656313a49c5c9590b722cbf)
(br 99
(k 8 21 0x10422c5b8ab13e50c9e88fad2358a58ae48c2044d897aa23c8e69a16045254114958450c69d1f2821b48f08f8f223c559320da0da1bc514ab4bc11a35afa15ca498133625c91a5605c92b1acac8d91262ec3e8a5246104b0a864bc3babe102584ce85304a0ccb384f282019565711561045c8bb1428383ca4e27e47c3b88f11f52483861d1f0b941cbb98115612847cc8a8a2942788f14441d5f1261722b55912b2be92850c9798129222d3b2b28a8a892b584286b289324aa084ed872de524b18c2a7e2ca8f9411364bd2d13f48c4549a8a527e14ca089b25e51491a4e52c13a4294105a4949a87508223ec08a52c249c5b5594f4a3)
(k 8 29 0xa14f461459c1dc9715650c4d9622c65f8370ae9589f8ce0a297e4d53f2665bc9695729213e9e925142204a59592dc1b2358358ee9797707719951458caf9414ac2c295a924fc4ad3d0142a2a82584aba562f6b69350b1a56b497d296c08b18498d625c9f97f2c22849f02fd25644bdaee15b2c4c0ab2292514cb0a54b40ee132408a105f862588b197628a4bb22306968cb47d1706751f0fa5e4628930772849d89b22c2c5250b157c235492ae2041e52f19623ca18570ce5dcac94b27aa7822c9795f2826344f86597e47d3d49c13e2b44949a9622142c4b89434f45d95d26647ca4ab2156bb94124614a9d84ea9e49c958bf41c5644ed3525617cad89d99658ca28aca4a20ecb8770ad18a2e4479451591dd671362fca5827d2b4f49797710749c1ac458b918a5144789b17e48ca58a21043091f11f27e314b7162284a3)))
(br 92
(br 134
(k 5 14 0x2ae1dc791331549684e87738264496850d8156495a6a0ee35820581454528ac8a36849f8bf)
(br 99
(k 7 20 0x9b09aa0e27437837aa25184d8a3294af9150a8961565251252e2a58b8a562ae5653d11f026c854ed714bc23e51a4e27625a50ca32a652c8385314e5085191f20e918a18918a74ac294ad11f56c4ad8108f946a583fa7a0fe38895a6a13f2a2b4839916146a4851a9614696815d1f18c2855f12b4d46b5141512562a883a5a5192733e1cca98330de25ea592308b4f4bb15925a49c9a92b23e125185490712ecbf)
(k 8 30 0x13a50a2e594a893514e0539632c48ba56544af9233064cc4788310a52c27c95a4a6b41ad4955c22c791435640a722c5b8458e69586309e54cb288f26620ca494b27a1754f057c9d8ee52c2f89d27a23cb12ec14217d27cc38aa9589d27a102429334bc22c2853d1029f82dc9f035a563b94610a45cbf0a54b4286518bb2ee56caf9231065b4b1850a564f42d94f0a34fc0fe4f93f15625c5193b0b64d8bf10a83854445c91a8a204a484ba762562f9772ae4b48b1174f497845a961622055912f1465da3e09a8a359c5b8a111645c9f14e2fd27)))
(br 134
(k 5 14 0x55102564b69462940ea294a31c4558c8a5e09b564cb1351f48f8b28d92fc54d15)
(br 139
(k 5 15 0x1629591f1962fc9f92d27aa293529202ea5e17658a8a4d4a12c21e4a5)
(br 82
(k 8 24 0x20c4f11f24c99a5e1564b85252b09698e25ca88751261dc5052f13a0aa30a7647ca30a09454acb0854a0e2844bc9f3644ec47c9e952a781dca322c4ecb09532a24fd4b0c71e422c27e28c8b4ec548bb09f32c968930ce23c5151f0530aa8396223e2a4bf15d14e314c094328a494cc8d49b24f4a4838ac2ac812e51a560f2292a298e276c08aea821462084590723e32cb105b2fc5095a25623e55c9294b5449e94314220e58a6a14131ca78cb1610b141d351b252441c610fa1625089691647d27)
(k 8 30 0xa335e25c4eace62c2a662b0a594559250a326499a761871543e92b10625ca7a0e2862c4559331069a8428794b426a838cb29e27e9595229ea583e97e4f44ec548bf29652440850c3ead228ca48bf29653d350c74944ac5522a2566289e91528652c9a94924a2fc4191620838809f585350a93153b2a618ea194f41c315850aa2148a94906857131d25143544a5ab20c3a869799d2ca69cbb8cb2ba56c33a9fa8256445854a4a55c93845afa27e5898b12654c9694b26620c574a592725aa48bf29e4d545)))))))
(br 160
(br 137
(br 134
(br 150
(k 7 24 0x5089345c2289d18a594519761ec30cac84498a13a9a9650922a6c08ea1ac45c4493e25c9f84e8c518118a594129425b8630a3264224bf03a9420c4208610c6204690a113eaf8d71431ab314a9024c658bf11e28c5907525c638a16246193537a594e287328645c18871092274a5)
(k 8 29 0x27c0a622e488c522a5a4ac8a52da4e9453121360e68b86729e1ec528c758c266515172b252cb992329ec08cd93e5d8639321262844e8d730653ca90932c631ca28d712e27c54aca22e2ae22e53c2049b25e5b4a113e3144493a13a4c8a906f4b095313eb987524cd72dc4bc91935256154b689114a9f89f8509522d81dc4994f1a22044b8832dc5953f18a24424ca913f27c126548730f65941f97158c6904e92e24431cbb2fc2945495707e1ccb392b30eaf86b8c633c1264fc4d8915944b96715233caf98714a5184fca92aa27e6184f8a94ac2a4bf09728cac9532c62a69294307555c2fcbb22a48ccb0750b99422dcd594317e8b98909348c55c6393218cc08b9a6a12618d3f1174ac8b))
(br 99
(k 8 26 0x568aa19c45d453361461164b88f14519e5d99b132968aba4624a9793f15917628c3392f45412e5b9260ab8d61a11ac4159c428932a622455c472561952dab3a7e2aa938928928828b8b8a7a5e44784f4472644544c9420754b41552541c24a2091505b5c410283a5a2eab992b25e5d9360a122e1c59927e25c5684d8c2528568b09b2082508572861368b84d9260ee3685094a12d2b45297d11a54cb9a0e14214245caaa0e364979432ed3514b1262969a92d2a225a39892ace294449152563228392f24e6b88a8368b8a4ab3826c654a11d53509b4ac26c5eca11b28b9230ad1424f88b86c9364b84f84fca10c4919260a328445c838aa4285c56d2b22b2239450da274991170826b83a8a31322048f12510213d2b51722a2c841cc48ea1dc3093b093214a50a1b0e24eb986f11752c59c591671dc978a5a46142958a52ecc309b0a3136968890a524c24cd70da344bf)
(br 169
(k 8 24 0x9f1525143997911e554ac94b2462dc1cc4089f2f2634aa8af996938a5a0e1964b4cf12d1529f896a7a132508919262569d9432ae33225aba88514227a33a52855654284c511225ab686504dace4096111a50cc897912255451417ca915723c4b425c9b2f256c6bd5720eb885147349c26dbd0b15644b449c732ae634d58555456f481045b3e25a498bda766b83145f91635c4e9430e65c49108f102a58a592d1226b45f9712ae41cd5ac6928968da8b89aa2a1710ea39891125274564b1096aa2568b9a7a6044fcb1a6a2868a8a18ca22ebc8a917e5b4d1)
(br 162
(k 8 23 0xb0852a7e67433d5b2e63069588b848af22c445c590823b29588b92d1c4105a908baeac888b926312136bc9420c633cc8b6e14b16145d6717e5cd3309d2b62845289f25e25cd74d44ac508c516e29499032c8d1ae24c4d8bc8b21b24e86594a16296a6a284428c52a445c2749f2c2314a897357c45d3b14f26a24c93a2a256b689daaa0891a12b6e28ebaaa152ca9612ea0cabc8b11835c4114cf0a92442b6ab9a11b2be82b4590ee528b891a8b97311731656cb994b34257d3b29e54525)
(k 8 24 0xab99524e0d7204618ad2e24d4308d11426b41286597e4fd173025443453313b22e9588b93533c27ca52da11a1d43689294a284a18451575545d59533a53c3297d2ca2b20ea48835ca906532cb49070bb1d4ad8a120441d4307565449d23067a4ea785494a22e2944b8b71162b42a8651ae19eb293e9a8489a212295840ada08b27655d1725a58d3d0cf0bb13512e50ccb04093650cce93b266aba2e24e688b39575c426d5b167044a4a8ba961072b29a97524a3452d12510a2449992d2ca53cc306b1625a4428489462a4ca93e0914d468865b2a5644298b4fc1a46b995102b684794311735c4f8bf112214a5275610a116e30c5f868a768a899)))))
(br 107
(br 95
(k 7 24 0x2981fa5a51c469512ba1ec618590c312d296929164cc498299452ce574a89813065cc9792d31c0532a4ae8d25146fc7703b94a4cc931634ac265711492dd0d0593222456d0d953c14c8b92d2ca1d46fd2b18e93831d2d12d2a58b12d50c50c93a2a0895244687b12236418493266164434831862b4b6a0e0488d20fd490b21dc4984998e53d3d035a5a41c71096a7a494548912a24cc8381fa4e18e468968b218e8a8458ee57485)
(k 8 26 0xb182b45b8ab30c498cb12f11727c0d66198e1cc9b07720c31d6116f4ad252e618c9989aa0e53c1229288326a49ca789789e4ac658632a432e8ba2a083495432a60428a12ac0ba529861365694312663831d1710a5486392d2b25ac9a96328e55c3395d13eb08544ab26a48855aa69e8a99812760d68b84913a24cda9432b26644b561152204a897d2aa5749a89daae2b28a92729e5148b044a5a25a4e8a491a12e2d89318e09d4cc2ad250fe25c3d8432ce0ee1fd2d09f1cc3183a8c520c5156d16329cc188b9162b2494b70ab30c6b0c361c8a9531964ad0d))
(br 97
(br 134
(k 7 23 0x20e9688b18e1465095d26648c8b8690b288f32a3152d2bab39731631692fe28cb69232ad4b12f2943284b497946284770c707f4b43b9174ac32c5083f2965cc4d91724c58c58d2f1165d8b892f2be146c1917302564b994b51407552d5b2dc23c19d2f0a324d4f0770c62ac4c92f06d524338a509d45c928528414b41a48b16753c4d8b99492dcbf)
(k 8 26 0x1830ab495352de57c9d9450ba52c13a20cbe94927628c5093d1564588109750c3585186e62cb784d9451062844096e1cc5152f13d17e2b851a0e13b514774ac8a83f89713e20c1ac8b302171494999351252749b0c55b4a489aa4e12f50d5915b23c50d4b0a28ab4ac4783928614cc595909a5f84e89722a4fca193529227ccb04084b8e6ac9711591742056d03158c25c592ba5244284e8a12765b44288311e3697d41c0ee4aca596909f49d610b20c4c08b0a5a9ea2e0ce24ab1897aa24fc28c928a526a2c69ea5a1364bc45d3d564146969510aa564a489694a194aa95d5b452440a962961029293f0c247850a4604093641d594543a64aca30d252c97a4e25627626ca3514c7))
(br 82
(k 8 27 0x2ce0ab434c199655ca589914222c5895b13e14718e9692532228411696a2e13297a5631651d5f08533c49447a7603ba5a22c5589b0e65745088f2662b62e8cb13e33c8b93b2ea2c5455b432c95a7a2ba4bc9a95712632cad94b2b24f4a71452ae28a9293d53c2a4428645354ac57c8b8ee26a1dd3d1352564ec4d98e2562a85f8ce18a45896a5e196164a712527a508518cb5741d431a9e0c71653f49c2c54316715222ca795b25627a628a11630774acab8cb14256ca782fc55a4e26c978931065495912719c28ccf063a4e53c548a31052512f1464f94321aa482fc33a4e18e9a93f2a218e24e519434b44f5172de2922a4ab13f5744b56d15348c2a49fa9e43507)
(br 134
(k 1 0 0x0)
(br 147
(k 8 27 0x45cb10772fc978b0a7a24abc88b91e05d17e48d8b1b24ec3b94f20e4d4588ce2ae458959175f44f49794225662862cab0650bf19d612a414295a8a1964553f1450408318a31044715223c4ad072f29293f08f53c45ca9a2a17eae8959074d428c9919b0630a651ca78992fcc592b52414c2ed0752cab858c812ba364a787711627ca28a30de3981056118e41ca78731634ac8ba7a1750bf23d250bf1569e8995cc4ac8b94b27e41c4f8d120c4ac5193d31431412268a4a0ec339070a32a49a89929252ca78832845f44f4c70a72ad2f0b3ac245c14258a56524a994b0b141c45cbf18a28c979454cc9b)
(k 7 22 0x6a458c8a94527a5cd711712864944ad454bc16292ab225a2c63195222ea5892973286498b88322704474949e8a92aa5448a88f2c4a58c754c52c9594528ca78564a98893024e8911520e62a52d10a2a6458248aa24aa78a3296544959a208b8a92c52522a2eca58a70ca1cc978a329e6283592f2a64ac63a92256162b1a7e1572ce54d172fa5bca29731464bd3315125e4555d)))))))
(br 164
(br 107
(br 95
(k 7 21 0x428928928c263aa252cae845a4e1a4208618ee0c249844a2e20c979331354340771543d88d2562649e9160f652885244116274939224f458c8518a22e5b89718e2646d0558da28663a2a2c2114208310a24bc8f8a503798a2942e89926c42952136116958a91321752d)
(k 8 27 0x24a2ae359750a13145a49f15114431ca529e22e998a28a529e5a4a9092abe48892ab2266b2a7a554be855d332046454314313d4b51f1512ae9a89e9612a21e427414e1ad3b266b08c726a156a8945133175251514b445ca1286a583c82a4998631862b452ac22e4d087318e1363093d2565a455a4a4b4aa9453022849aa4e27a54450a2a026a488d60811222ac6b5d4d59af2da8b8a72aea595f29e47c938a528e45496a1a0a719c13cab2e64ac3c9690792e4d084ac9294f10652c629ab14e126548ad286b88b9274494c71a12842843c88915a53c6385d49c2751f0b493a9e820c9f09e4ec30c9326650d511ad2b2684a185d4b52f))
(br 97
(br 134
(k 7 20 0x4896125a6a4bf96d2be4cc3229394328e2649294b2664d44d83f94727e4ccd389918c51d710ada4ea284b5072aca30b1a86b981024da86574938c70ee57c5c52d27e6a52f14b25a49d1f12f23e49cc08632e658c9fa9e24e294083154459561fc978971362944bc771175c49108b4541dd2d0be1169282e9722dcbf)
(k 8 25 0xb085193e4d4cb9833165c4358a38612dc4f45b9421422dc810c525c625574ac4955907923c14651496a6a57c2885d59ca58a78992764fc969274bc58c544aba56a18a295734e2a2be92d47c4941e52714b12b27e58d712be50c5f8a526aa2825658d712b62e9ad17e23452b4e12d4f4b39252e650c4094b142b08cb0a2a56624bf9612e61e44d53b2c623cb394b1964f86582e89b27a2fc62922ac825e4e820479126baa4a5a46c8cb1422fcc091f0bf13a6048f9332dacc86127ebea2e2c20bb2e4a32e6554be96f17e1723ca0e16f0a35152b07945c4fc9a9420eec5845d453165bcbf4542863092523e2be9796d24e56422a12e9292d1b22644d8938b62ac4991f28c3e8b989da4a979022c2a588f9174f42564091529645c8f9252e2208a285a52f2aca596d06b45c9e92712b57c4c8c18bea564bd3b04293d6050718909b4bca51351354f515284c7))
(br 92
(br 81
(k 8 22 0x14b2be5452515f51417e1dc9da4a614999511615156512712b276b287f28a4f4169334544bca28ba98ebe824a688ee2848115f29e5156f11f14f2de9282ea76315711153222948391f2a252c99a8622a27a2052727650cbe92f4fc0f64f43795f1026889914a3149f94522aac8928538c75144ed272aa56499893a2a302244b88d12643454b4d42be4d4c72b25e4308ac9a22b2448a508526462a5a08915916e1f87f09a45456963344ab03ba4a04662d272aa0fc41d2b18a1a74eca389712265c259592ce23c6b27c1365f44487725e65ca79711442455912d29ca18bf14f14b5c4a18bf15624e44a3e2950d)
(k 8 24 0x4bca19450a1624b188f8c72ca50c625172fca8a4a1420bf22c8ba8a54c22c910ab3449988b8d14ed3d023c1f87d344bf53c31c4bcd122e6657d07713d2765c4be91f28652c978929714cc4c892a2e2acc09a227a9f90728aac84bcd10f22848a91710647c459072b24fc8115107708b1a48389d3449f83ba2e13453c2953d2844bc9ea4e27a8a93e0a1050a5eb88c714a4d9071164548f88f97e6050d159312224558c4af225ea885293a22c62a5a0a7a5e92848ab213a8697920e24aa891f22a2ce122cc868ab29e83443451f22c8b8c72864cc5149b25a434bf4d454423c4894326624a51c58d352666889ea8a286345512fc5089f1330551744184ea7a47d2f0a12a234445a5a09b494144732763148b91f26640828a2a0ba24e5f94f434bb))
(br 147
(br 151
(k 5 12 0x59c13648a1ac88c70c5a4a688a525a1e4294bb0771a25f94f)
(br 64
(k 6 20 0x1361361fc9d8992be164b38ac8910f4a310d3022455b10d25a32c56a8a3022ec9d8b724a2e8c514214295851a3e21a3448395617c5848a95f0c63487d)
(k 8 22 0x2ea4955326c4ed452be2ac3e817e47a7a6749689aa563140a92aca525651ce895b316312519a918a515250a928561060cbf07d0ee22cba917132454bca6a5949995516152c6108b8cf13227c9b20c56c794343128a87d25a514328689464345d02ac62916154a32660ecb987d22e19c22c2a40fc832ac154a3067146af89aa9606511621a2a9562345287714c20cc4a2e5f8154a318c4ec58cb0aca51c454d14fc45c628f24884b44f8d128c638792d20ec4597305d19c3e852a2e3982a4910ab2fc22d1713e142d09bd1916ac314670f231c3993f09f1174341a4d585f85508e605751844ccc52da2b69f92b0e6285615f44941562a8aa95f2fcb297d09d45c0ee5f8d92f25954514a1164f8a910a0a92fcc509b14e28d150868da9f8a2a7a14e3c92229654cc71754b40f24885d24a4fc6388518a514968a51f559)))
(k 8 30 0x2ea9795f15d06b52c574999465b4c094512b4bd3b27e1424ad1f21a14296862cb18b72ee1ccab89113e60cb995f286a29752da2be4b4b4a7a5549994b27e495511512ce28d710a59334bcd0961302544458c0a0e5b49f9020ee51cd10a294b244b89632c2604244bf21a4fcb68999734f496a2e1452de519af2e620e55a2a11e33a2749796d3025c48395127a9d854a3e4fc8691553c20e4bd2508faa24346256122e22ca52e23447d14f28e28a9e89ea664d45f8792e213b52c9e9472be2fc8f93a664ab93f1634345c4a796f33220c5f93528647c86a5e0c887926c9aa763e8b7a2a4b559)))))
(br 190
(k 6 17 0x214839a222c8f8bf28a09b2845bd2b25e2e4aa88f1ae50ca291f44c3453311330ca58585171522c49393f13f554454c70d951c4354f12722e52ca193f41c55c9394718e8f8c0a8a22a998b95644bca5)
(br 108
(br 168
(k 7 32 0x5289692559d2f0d754c28ab38cf1565d43587926aab94702954522c3b8d724a2ac8f89297e644c19430f22c497a5624447c63957604a585596728a264a1aee2e21d56d1a711331cc199116226a9794b0b251c92ac62ae419331470cf4bc9f1251574d4a582fcc74bcb68b3a8e2c448933286ac8958639aeae895abe04ca6a45a9e0c3a2626a45a5a51ca793323e644979754ec0812b2969711ae638b141c44ca595529e4ed3f)
(br 88
(k 6 22 0x528658b09752964b42a53b28e9297107327ccc8ae92218655851d731965845757511a4096d45c51c55a8622e24a61a2a20e4d86d2aa53c2e68994b2aa26cab9432461b448c9f15630c30d7523e22d35)
(br 150
(k 6 20 0x48cb7274811352a445d2544c5589f11317630c3c92f2961c4a3a1a21a628899ae1524c828d132b42266397e1612a45f8ad0e68383887d47c1ae3890718626c4e8750c45546b87d18641c3a89d18a288a5)
(k 8 31 0x4e96311659c2a42a48ba6a57c5191518e55cba88b161152a78ad44c3589a856a26a1850d1335c49c5d0b08558a92be9394f244ae97e0b393a2a44f9432ba54c8b9852ea58caba8ad0824e2dc8a9852ba22cab8c761cb1a8ac894714522e9988ba761462fc4d8672ca53c9989a8a33227346398b18a5bc4597524657ca58488c7514a3854a66b0a4a1252b46189a96e53cae89aa1a4547910d17e35c9d95b2aa53c3689f4bc5bcc584bd1316e2b4458a95144bd171452462dc6397f2de2b44d96d29ea5886aae51cae88aa7654c4d533135585710bb945112314a195b19eb088f29e31c9991722a2dcb888698b26cb494b2761f456a7e1275849993f41c27409d245272ba6a4ab86395a9a9a11120aac888518a0ea1dc8ba4a16e3e89a8f226a9fa3e2c2574519a13024fca5))))
(k 8 32 0x2ea5cd2b050cafa9e9295530a6d4d39612de52ca3867a661769797b14754c47d6327e23e4c97520e23e2653515726c2b4ab16f4ec53c5fa2a2be28647d3b27a959722e65d4ca96929648ca7ada0852a652c9189f09626c399332d26744e8678ab5949a972284bc96130a50caa96d2569684cc48d071162846589329620d35316614ba8752863e8495530c71161dc8f8cb1260e41f47b4d415a2aade15a3285d89f18e4e89295962c07d41d3527eb08af95928c5643e8b731655caf88b136588bca7a10a286b2ada13b27e50caf8aa8a88397e20e2fc9992f2be21459c50953494205150ce48852c2da4a2349e82652d18e4ec264b72e655c468bf14322c59c9b19e428c5867a4a2fc6514b2864ccac9752a6bc896a6a08b4b47d04ca6a22d1f2e513))))))))
(br 139
(br 101
(br 137
(br 108
(br 132
(k 4 10 0x615892b24b44347113d2448c85c5455f440941)
(br 140
(k 5 8 0x6d2bcb88a295a204514515610c55bcb595230c514b1)
(br 64
(k 5 13 0xcbab25842185513a152998790e621c618c28b7a4a5888b)
(k 8 27 0x2ae5accd97731654c629251534f45ad913422e28698d2d25b4c09ad11225a5b49e9330ea1169aac24dc091274a28d641c428c508b2fc23c7d08b13c568890529520af11e48a6a35c428ee15e2863996723e18c3a93526e2289a88508a26a5884891a388a285d0ea314428a530c0ea2ec9113a86ab22e247c5494216218a9c8a11594d5890b229608d1621cc9115a13c6b8298b126624cc32daac957091272674b48932ae114ca96d15a314968ea54cc48611612844d46510a3685e525266294ba93728a114b49812c21649aafa26a26a2c44d4a90a95144d4735e422851491644244428da2e2be89a84228a9b824ca91866443984b4cc274ad1251374f43a88510e1cc968b10da3089e82226a2a4458822a64dc9393925a1cc4eb1a18a4482c57926a2c8a59610da4cca988f28426abc8c488527a5499b0e626ab88ad2562729984517916423d2d02253d17e4ac8b2744d57d60d41))))
(br 143
(k 7 16 0x4f49c8a12fa6144489d08d2422a415d530bf654a69354dc4dd450a51773125498542424a514c7953274909a2242274c304391a1265fa1a11e08d514498c54e4848a51861c422c9e88917e5a492aa63282849b95924aa98529355dc1948d18613a5895a26a15a4494513a34481)
(br 158
(k 8 28 0x24226e429411412943a92526a1762c45694218a9595528626e1e4d70795c41d4929572865553906521214290890a820d66b857aaa25c3c8ad22c62c30d432ae1cb1624d46791e4b4cb8ad504298a094211e9c8c38a14246bac225a11e2ecb79551142f8478f21768494316f35c2c4c314265c23c9687915e50c3a99e2b55302a4c51ac928870ea2941f8bf18625c5048b1764985bd5319e2ec465371ae3989b9a227224a31418519122c485d1865c430ca518154c6248c8caa28495712c2122ac9a9112654508d12ea2661a42a4a52aa4249384b4751b4628310c552c6a56915f4dd410af17e50c618b1464186b886b352664d092b2ae5b4ac84510a1b4b490926e604aa89717e2b4308b132ac28a9836986425451714d49d)
(k 8 23 0x514908588bb2fa4dc5f5192445659d0a95a42952d1454d418a2a4911392ec4b96921a42496a9a0fa3148686b2e26249a88d2bc244b8aaa2b41a24e97d25a4dc314b113b4d454d2115328a4248f2321c8314a2921534569352a6328b088d14a0da5d49f0912c41049b26a0fa838408bb24c59c971552b4194c552c59c4d434ac22be4fc5d8bf2c28683aa9a296be886aae21ac685d8ad13aaa852a6e2c24284e92d296554c51611455b4c894d2ae4dcc69555d45353b0a126a2e2a685309f314315370b994ab089a96150453545145162aa8aa8aaa825cd3b4e42244e43b93e152498c30752b423ca11026b82e24e8d728a27ca58a926e26ed585798a9c8812ea35296ab20d723caa89a9025c430941137314584c348427c15a2bc7516f2a57517e234a596d24230a428c325a4e4504aca8a11e58a329988b))))
(br 132
(br 165
(k 8 24 0x36413a95a8a534584a512b2ec4dc931455e49e8b49455044dca099e21a4f5570855b43649127219e294550311694f55509ead23a8b496f1695e5750ad2a46285648525a3649c8c48c3514b68a915b2ec4a4b88c55dcba862aaa0b08f2619772943649097514318a95a823525549cae62463649484d90647ccf67428a4883894a2b4408a29a230a9084f8f214a5146897e13e514a9145256ba8a29295044f43c8ea10e27a9089e90a2443589d052aa61a479186628ca15313e2ecc51615145149113a13a1164385d2845149bb1215251494a8228aba82baaa09f2a448a1a15a2a4bf08513a6889588fa8a4843c9551525d46c85d2044a44e8ea0c25049087511f204868971225d46c8c530c4dc8f93d19e54c54843a8a274868bf29583)
(k 8 29 0x8b0ee18a514aa8a51760d28f83b91f21c3c92624247c2ac688c6a4247d3d11f27ab38c320ea988c8b0a7a6c82ed3d15a4e4bb854845a7a9485928a2825f89e9562524389e8d226e368c30ab49c3a8d12e21764089ea3225286828a8c8d15649b87917e4844f4a547c22c9e85fa6e204d950c4dc9093b33a5a454c6517e10c4195732660cc4ad60792864b53d1434845fae626e4a408356c9d09a15c14cc521c558a18a52fc1a4378631563a8438bf30c3142fd291a23c89eb220ad2fc529b21b210e628bf5d43445fae69583c89e8ba27a4e8cf0d75bc2ec8712b30c0da2a46195f4f49b8a1a4233c21db12fa24cc51195e4214439432525e4d927c0a9a6e6288115a9092d27251464cbf0d92522f890a862b64a48b0c52845bd550871d4274ad85f94a8692b1590bf276b88a98bf2445098147d23))
(br 107
(br 144
(k 7 25 0x1532522943099b24e27c1021bc328408fa25a2b89314a5485496d4a424c6d10e16d2a4a109f102938ac90a0a122c338550f248850c6511e49c2b99b2e65798a05793e998a0a9621c3191f3363587306b09347cad05493d2b6628ad30a5d49a8736241528f8910e62bc6911f0232b4c304ec894dc4cd294541a43e8630c21b4c495b2961cca991f10e13c4993525a1ac4a4a9186294ab)
(br 158
(k 7 23 0x266488468d650c3a82e98a11a2ac6283b11e4b45049d0c64cc268850ea1b49308b136528549330a226c318a52a650c4f9061cc04e8611aca90e6a084e92218c95953106294770910498c227c9d2521cc7906b1166180e8ab21c14a309452b4112184438851164fc338cc8da30c5d0ea274398932722b4a1)
(k 8 29 0xab25247c998710a921a5291513508750c91087175591474ac2824088925a1c426e4589d075204ad0da13a1dd330ad47c1848d0712942246c8f20f262827cab23e20460cc52442ac5d0a092d4cc9292b26e09324a3592d584565291195c40d6498a08ee04ea66464771949b92b3366244d9273141ac4f1332524d44654506b314939062e24e55309147ca185d2a54b11905dca093a2ee5c4b99612aa51d7530e4b43152910e35846a6e66c26a35b121522144888b27c6549392930c4d9530912942751f52c8a855a8610e2e855a56c081042793a1844497518a4549c92d14a1cc4884e8c522ca10630ae50caf)))
(br 147
(br 134
(k 6 17 0x21d4b2522b655543091174b982f0af1e4525150532849c8430ab95352ca197f2e667ca48c497e1748a97551c9582743c8a511a26cbf0ee27d3307133c4ccd1)
(br 140
(k 7 19 0x6251547096286314bb14333c48c408d10c52c49296d312ad8a39572fab5823ca1a8a16261a76276b98578c54cc2fd2b14352c51413a629252fa438ca11e4a46284f2e633c2fcd96742c43444f8af2b25242ea8a5f4548b20d121c558cf28252c328a2a7aba8928a695d31521)
(k 8 21 0x998b12a617e1622ad674e42724e8734b45049093b08a85594a314aaa824fc555590c54a45654550c9a89c85883115b485290ca6242849d161504504908da28a6885491503127ca58a18ca4a4ab15b4d5231432522b6688e61a2282b095928a524565394cc13a1d98928a20c4689f2b62c4d39931612252b0cf22a2949a97f1415549c95918ab9a7a0b1504811470bf1b2186ad8b12d24d54b0b10c65045d8474ec484cf13b1cc62ce29b73524d4b392b176314aca7a25656433c731868a93912108662cb38bf1532ec3e8a504eab25884198a36462ca917333c22c730af0f421c618d156c56c688a9962408a5a7a2b62854550d25)))
(br 157
(br 97
(k 7 23 0x18a4597528e47ca99624ccbe8852de26618a9195e2322c89313e478478da028539282164515192c4be89f2924584895e4e85289f25c2b65889103e21c238a114a3984f458873514be96f08b54c3c93315e4844f95a0d921cab047c2fa325892b0fa1c42c48f09d21413c9b0ee27c5095d061524568a4a6a25628258b0e08b2c52106c8e65549a94725648442a5a13a4b8588d91e481)
(br 87
(k 8 23 0x559152d21bc5697d0e65255912e0e6a98438b79331ac678a998a47ca182495513a39891a321a92aa3149597b1a260ca49535048ca6e087505691955140d6488a128617c3987115a114d905f2664b4a28a5286524a688d2a6b0a7a24a2a6246358cfa869b87d28e5845091f10e14247cab1534cc478c548448c5cca99191b21b43e86b18ca391f30611ea193308f2ac1ac51c8f0da6884f43d242294468592ba19c8c8912244583f09d0e22723e93e1162ec3990e08b1cca18330ee10c318de5889084849c99e3989d1534cc3884f9b223c79)
(br 93
(k 6 15 0xc6439210e628254c1741f9474f44993614a2a822a9b823b0e23c159352424d86d2c45044e921159155930b3a964853312148c504909471b2126439b12469686b)
(k 8 29 0x6294a4fcb089d1263442084f08f1261c4aa8a085250c1f9450fa09d50448b12154a389baba4d44ccc59672865548392b23e9c84e93521c57454a462b223c3a92b1224d4d90da5882744f98a3281522c49d22a2449b12e27c6c8870921c4458651e4464a18a088f24c5bd531431746888512e4d4a48792042aa998d92b651cc98548861364992323e5586b0c51431612948f27e1244089e8a554c08a6283356c2982c48f48c14aa38fa1261ac3e9561231562453d4cc2c48714345411e52a5a2a68fa4208b19e18c3b8590fa4cc6884d9335cc35852926364368872c47305d08d2c46c8850b22041048b0da14a6284995247c3594213621c4087928e2242c4cf09d4dc24cd90b146432833c9b13e558528cf4844cc4844b9371ccaa94728622cc388759c4cc590d647cad))))
(br 162
(br 97
(k 7 25 0x1690aca523643286d21c1293a5e421c911164cc468af0ba4541a445a7a13a4644685d22a4fc9e8c223238811a578da5f82753d31417e3588d1dc2848c93d2a60d63889b10e4343b897122498a48bf29420447c568671362524093d14a5349d26a2729597512b50430a4095d2568c8478e21024a4c50911dc27a9192b156274af08aa864a4499532824d4968ab15f56cb78af1cc47c9e95b2ea19c9f92d1562bc629150ee3689a8814ccb1)
(br 82
(k 7 22 0x524468ba1f424832949574308438e21422c8690592fc2285f95224ab0821d2b2b652cae93308f2a54126a2e25243887317e50c2bc5f93f4a42eca919ecd89ea6e0772e208f115852ba1bd251774dc1bc5f14222c4386c525164a693512350450cb789d4ac2853304d952152388923463996217e0e223cb113d524438349428f84f84ea82284308cf2662a50d)
(k 8 21 0x1a21762869c9472fcb08ad8ee246ca838a561228c850c690e2b38a488a33c2140e2438650ba0bc548cf2444491a2a65f533031ace4f835a520653646288513a224c89a13126545c4ca922524625192c24a53d05f9150e2468379a21ac244ab08d1a424444919174411372b64cc266494b397e868165674ac338c513633d410b390e1b499975152266a494209f286949592d630e9e95b2c257c998c4aaa2b29686d1332729b89b8ee26e4d492a820a923c9589f26e33cb0846a8213e6c846892244438a08da26a558584772752304e88f54c559350d650c9b8e60ac8fa21dc529a4d4d11a90a922c16525464b1)))
(k 8 23 0x409493221c4bc9350ad143494af8af25a1c5291294e4a08b7ae613650cc5058a4a6c86d0a1a3e5bc94871126314ad8a52e686846ac22de5547720e1612c455a3223e4e4949194f41ac15452cd92744983c94a5549089e98a4f81dc5891e20e9483e93a23240858a962fc1c44095647d3312908695e488b14543564394b17e1dc4787127a1b23c8c5086b265788694a22a274850ab4642749a92d27a1c4a091514a2bc368932b42bc4e93d0691e49f08f13e9c8275532f24542fd0d0b88224344689d26a4542748a84e94852c6756c5fc8122c156838c548523)))))))
(br 97
(br 99
(br 137
(k 7 27 0x20e9692f24a2c2908c3a7655c8f97628232997041a829584db0a13a47cb909d4655b2725cc4b8a5852c9a9550e23a8850ca494529765643c945121106848909350e2564b92e613a9c8a6849b124d4aca3e2823184285926a4849709d4653d09d26410623c4d89a93a5d8651721848c84712e264810811412f22c24acb723e4f44953914a41ca123224a3e9590e26c85289d10a4f8a0881142464ad)
(br 149
(k 8 25 0x35e25229636545055b221d4c0a3e554b98d61742c627d4b12e5343998b2725b452a9251c10ab8a3213614352d635042926c947232ba88f8d935c1b22848b12e5342844f4f40b91754b27235d2d08f8d64f48c92d12f5044b92328e9d84e49d0b194235d812ea55c47cbd9910ba1cc810bb4b42853b11f1fc47c7121c2846c8610861548c9631022744da4e28a4f46c8a09292e2204528ea8481aca12924d425d3b03f4b42684e90a2b4529295841b23889e8d95847902ea924a515)
(k 8 21 0x35c3aa7a47c47d3913d17447d090a123e4e4ac8810fa6c9190409aeb08710d724c35c790ad23e6144f8730f21f49a885172584a48a52329084b5870a147cbb09ea5a4d49c99b2e6205071411574f4ac9750a127a21cbb13d63c2845b09aa7a8a89eae610e25c9ca762964242048747c20414c8487d2844690712e264d91411764546c8ad9ae25d2f10d1094f4b9892ae22043291f115264839191744649293d08147c6c8fe0fe2825d94a22a5d4b69070d635c8485da76154c39470bb4a49c8528ad47c9fa420811fcbd87313e364908f21161ac1c49d8f25ec3990d13e4544083310625c4c8870339764ec4589f0d62049d24d430a193d2844f4aca0e10e4c89e94a1e4294558d91fc5689e9212e619c1945d4541424384b2325cc838bb27523)))
(br 79
(br 137
(k 6 20 0x3145da424d4bc99925625c2e48b2ea1e457862a1224a3284b9095142bc5da322764e8c092d1191348109313328a5d8af2422b4a9a8227e4b50d)
(br 107
(k 6 17 0x18a156454479b24083592218a2d89f8ee26621c850911562e86c8f21b22445289b22a2149e840a823f86c8e20e29681229e8a53644aca19294bca107f14a245210910911e493)
(k 8 29 0x16149c918a509b1066286ca6a22a948af0b9464978ad13a1364989e8a4ab224c4d88c92365c2ad670b60e2274470d943452c5325e5d85c8f20ee0da1dc2e92d1225b442a965fc4a5671565cc1ac3b12911c9393b1364541722ac488ba10c458948af0c54246b4f42e44a4c522a03e5787d15a2844a47f21c2964f46b51c4b83f86c86b4f4a391510249c439061b23c8b38a598a20c8a88aa5e1e4528af15a2e44293a9589585da5e23c4989d25a14b51450c6ca7a2dc6b0f258cbf85d8ee4ed330b91090d65d9332521e5210ab25248c568569972929e85db061765093310918a9085d98726c2e48492d0d65245d2e618aa985d92613a3c84e90d2526c8a389489d4f52b13b24a4ac508794542769191528661cc199b2be2844192b58d07)))
(br 59
(br 137
(k 7 22 0x52891102102929621acb097526a2c299848a8a0f2578588811d495857a32424a082848b4342446510a2721429e8588a12e4ba890a1223e1c833a1a33e2c4750b11346d4589022f225a8493b30e4d83390d2f24d45293b15e4b497a8215e4349c92d1729984b56733a2bd192ec14267c752962c4c28490752045f81d4a12dc2ea424a11162bc4344b0f22a8a093212511a1645d95e3284c88a16e428458488a116258545294d9)
(br 149
(k 8 26 0x5f81f82e85090e25c434bf3143c86b3228f84b82944d8fe189621762c56924a2c69a84d0bf25e3a86254556c24a5357107f24a58a322124b44d8a126a1e49990218a2845284890225c3f8ad1332c45fa821622fca089c93528299ac215e14a49ca68d71225842c93b26a5ca7a0792445083c8ba21c4e5612824bc578b0aea2969985c97ea4857c41841a5e134439761425287f2e625c5f8d721a2647315308e20cb9923066142a58a297e17e4b89794a17eb08398f20e6294368450ea1fc8f9191221f4b136415f4bca10c89624bc428972e42c4790ae116328a28939169e9751028a8264c504390a1b4b69450be1ccd3942454154848d91329789795e1365682148308e5281cc550c505111a369162969789aabe2465796225c2348a89b2da2144b92f18a264998f216255c4b94b2e2928919253829e8b1a921362846c87935c264568a52fd29)
(br 145
(k 8 29 0xd9322ad81fcb126a54c9490912620c258588588d65689494a15a2648496e11e1724c89316e294bf47c49541096ab6b08a5892916bd84595b14b425552ea1531535649a8b70f2534aa9332de8f9732822e6ada7a17e8682fd5b15b23e5888fb16122258d98e22b6ba93d22a57c5b95e0b1244498a52ec244498488bb2ba2b44c95756c8495314a8383154b14a2442ecb12822d85794b49c4d45689c8b910a204569191262bc3294b47d3b09ea3e54cbf8930e6364ad8810872b62c6a591524e4252911f20c1ad0d0b1584b99412ea508ac94127e52c9393b2a6454505292aa4f521)
(k 8 26 0x52c5d8d62424182ed4b4ec2589d92e14b1b228a5048c8d6998831226b81625da3e2384185d11f2044b8b60d74bcbaa1a2325cc5c89349407f4f440a66242174b494b133176484498aca961d51905d49423c999215055b16343425d092724d88a89e8b10ca629492824843a8d915e24c2586b2be5bc2e4830b621d070bb0afa425048ca665cc498cd93b4e46cac227a2668384b8b62bc2b88aa3e24c5047f1b227658c849762764254b13d0964948f9ae1ae86aa623e16c9e8bb24a0cc56c972965cc5544c96903e1445d9353361941997d2e616ca58439ae495910b11743a9611264588c883a76364979152a619425c83899a8a9e88b24a266a590d5ec4cc16c5d93b2bead8e61621e4a592107f35d291612c6564969532824a4398514b118a24d19272434bf))))
(br 69
(br 137
(k 8 23 0x5b8b125a1b45c4368328414d49692b12346423d9111915cd90692e49085289d18a2e4968a125660c238c28624844999704726cbb17117448c62b1a1364b42d8af25649c918931b2a9855d5925649cb489a83693a165411611422b5210691213144e95925a48cb917126a328508ba2b2a28214b90ba164c8a329e86c84dab225aa0a1a3061810ea0caa2a7a28a92ae2534be850972172aa8b0a4224a86835a6a4ed390c292210a0c55145c9222dc508450ea24c2b29e93ab885f8cf972588274a12b41944253d1644e53518b2a6174578751265f456a421391950d47c4645146296226c4b5530d925c9a8a9a4226426ca1018a325c8a0a1a176285090ca2b481)
(br 149
(k 8 33 0x10e628a591f0e64ecb99411022966b92305e0398d63096e16eba93a06912269d4b2ec5285095627a2385d07f2e62dc4293625c27a25c5d20c0fc204850ba13a3489b2ea2945f0a2906578a286b06b2844e85b9026c89c92913247c3989115e2b4790a2a3e15cb498915648caa82fa6a34e3487f2e61d4af8bb24a584629472824649695b18b24a4b4d39532c2504629474ec284d904729648cb092d28e56ca08468b92841f4d90694643a85098a1b2af8d60c556d7512914b24a54caba721cc558d90ea4d53d0a10d625c628732bc1a5272c448c8f95f2a62ac4d93d13b524938b9906204ba8d710a5f5150910af0d2314b11352526c9092c22c68c89aa5a1354a55b15b2c2a483152925aa093d28e0711724888c9350e21cc559612525d4629622b454caf0d94943142e8af5244252d06cb3ea0a8a08d3643886c93a6b85c9361491a462a4e2c20c24e915214bf)
(br 145
(k 8 26 0x568284ad0ac95a9496254cc8a3e6648a98121a0d6489730f250420c6514b584ba8a283586ca52585250a1962604b6865106454428611224e8239561b2c583298a2e40cd5517f4344349c8b95cc4a52d0ab0712c4428ad0d62345149d046a8a32855a1a15a198429728f97e05f8389622e456ab26d4a693f62c4d450d4510a2e4c7af62f6508bb17152c5655b0bf23e198495594642fd410bf49c74d611194ed3d0b10ca2e45085b4aca3e5688fa1a5ccb09752824085fa4230a2e4558589452f630a8a96126a49c9d92117656ca0a7a1723c89e96152c2ec3c8ca0ca4084295a09a962215852fc1624e93d0ba0fa5592910a2e45689901d15a5084e153172575710ea294ad9610da1649a915102504909191fc28457a1a1022391e1422c43f86510e0ba6c94b12643467)
(br 161
(br 134
(k 6 18 0x5d92922a4644548c92529a4a44b8c526a5a450a3e0bf144652c223eaa89314a2b62ecac95e2921acb396123236573)
(br 200
(k 8 25 0x512c45c8791362b443856942121176508c2aae11e284a08ad0be578ae9621b2b88ab9369e82146c8b915d731250f2a48558974ec2b4364b12fc20c5885697e4845b0570a5314d7055a4a4a42286d0f21f4408c511a264244a51fc2c455c32881292949260d95149484127661c9c9812da49c5c9214544f42e5594d45149e8c522a1d49a83b2924ec4ed692a65cc46885242106528a103315c2841f9721295658b0d915e31449afa1292c43a8ab4642e48114b0914f4358b91951f)
(k 8 28 0x514848d71294648a92124ead8909766e43399f2e62522822e649ca128a564b8a7a10a568650874642c45b0831192c4af0c512211c5882f2fc424ae9453644f5350b924e6b8569212e625c578a124d7b09b17d51cad8934ec4854923e04518a5cd1f11f2946c9792be1d4a38d08232c652d2501189ea962b5712be9484f4c51b4a485292917e57ca489ea4a90857d7118a4885cca2a7acc890aaa27a8a85588a97e9a8a5871172328494628a52da5545ca3e49c9d9670f2142194529814a45d89b075484285155f46145c98115f4a45093b21249d5309eae28c89292150414a94ac29c8588a103126c238588b63645ec8329224c1b2bd9ae47c81)))
(k 7 21 0x24e6282394d2b251c9a85d25a908bb11f2c44557d0d75044e847d4914a2ec558ad13a2c5450ab5ec47c23e9e89d14a4792d1624d4d90971aeb084f51f25a5c490a1223e16226cb89212ea49447d7d64426ca2a7a2b6b089d4641e48f88c97223e569211352c4b089b2a69c873)))))
(br 158
(k 1 0 0x0)
(br 64
(br 137
(k 7 25 0x26a10a4642c49d176141274328bb4d45c823a5a9992308f18a4d42594524221441933090ac25d890b224ac328bda3216e4b4470b125c25cb90b926424c3143125a2749b1252322642b24297212e6c89697616eba8baad80b728449869504c489911e5d49f89156c328b90b75850d04989b08ead86d0f225c14c9d16e84832a3e133274ad)
(br 149
(k 7 21 0x1231454240874a4629272848c8971043145d0c51a42ec94a8210e244a0b222523c83c92924e51c284c55245257512f28e9d850a661061065b9b21428a82ae47d6322a4cc9d0ae234488972da252a28559b231451c8caea1fc938792c459c3147f0e626d2d)
(br 161
(k 8 22 0x28a4d441c84ab22b4929632ce60c9f8929592da2c5291234543647925e11ea58ab8ca3566b9331362b21264945690e15616c939624bc24d211294245cc9390928424c790a12e456448d252aa4d4a29092c250483a76bd8929452e64ed1f1152522844948389b2ec4657511520e2e8358a14cc4a46ca5e24a2ed211072762c45d9720b14fc3f8b947c4947908a90a56b2214221c8387f0ca2448c909065296464468990ae1f43985f0fe314c189720e454d916113a284628d224d0d)
(k 8 23 0x91119504b121a12e1fd2f13327452d2921207f4bc0d68c91526a2845692f4ec9490912e8f886aa612e2f827455a9615c478b915a11c3f9ae25e26c830d3a3e3c86f45d89315a9d8ad91f465211191cc2c42c4ab1b216c5d8a10b092e464a391f0b661c558bb172574be9352929d83c9ae42486a0e162464559470ca1f44c89111e47c314b915a2744982e9764389982e483a768c8a12aa484869292ae4257b0a295921a20cae92709d4fd190ea584508565853222849696121a949350835045655522a28e42450aea232092cc9150fe194a28ad49452c790bb1066c89293f21a5548a935282285730bb48523))))
(k 7 26 0x122284479071550e223c5048f875126614919590ba5243e88f20e4885f11311e5095e11e20c3e94911a365730fe13a24c9711f14223d4b0650a64ac4e8489ae41c3f956141266558bea562348f97e046a5616c13c6b2849492728a144a49590e621c3e87f1ae1265f96e1b25d4849492521c43e89328a0ea838652645cc5152b0505792444fc510e615e4e97b0b21242f8410fe25c498b711a5fa2a1561426052b0fe2ecb9)))))))
(br 137
(br 93
(br 108
(k 8 24 0x914948686d2d25f4b088d0831149a87510a1528c862858922a080ba4784921a1848c916214288810e233c338ca1541c41dc5f88f07124c911351442c8868571b40ea4d4572c41b43f09108d1528687d162438256869226283b99e5784888691a3982c90d2241f49b8831124d4a50811228481f4811625b85296112663819c5b82a93911a3b8418de23c73122102368514528af0da2444792527aa0a6a28a424cc9394dc56cbe92526a1b50d0af2a42f2106ad93720ea093925e24c4798e10d514295391f4a1)
(br 196
(k 8 27 0x27c5145486d10a1363091e162b393516d6745c89087e5543e8a098a09da429e95f2ae49ca59352ce554911261222a90d13d2a6154a590d12655cd115724e4b5792c613b2bca09571411852bd451351546886897206295ec094554c504c707d24c55d0d56c3144f46890a1cc6383f21a2e4228628fa24c5548d091634126488ea0915bc550af5e50907509b98a2e53d33a1b4b890d26a494b08c095b2c249418a37a764dd210c0a8a52c9a8aa282b19792ae0ea96942032aae4b53d0ea154be9672c64d49293b4e45d4848a0919109284615211212c44852526aad92d13e4084688f0918d6548638d12844dd530a91222845c8b74242dc3f1392c4154931092051f)
(br 64
(k 8 31 0x2448495509b0aa55cc69992e2534a99610c54344692f0ca1d4315192425d448555153039ad2a294b30a5d4435611414643ea4a1122757d1914d4276c397711a5d49797b2de58c4183b95257c93890a962828cab21065dc978310ba5d4478651452a50912d2e423c274772124d49156c13a26d5b1224243985d21424a9d93e06b504be8ba9455844794329a5545852117218a2750d10d4d49ba661451dc448d147c0ea13e1d41d50d1574941da82124388e65a41a86b11e3149088515518a5d450525096a824356114122c68969075424428a293e4d91f05852d5048699124a1ac9d91f4d425e2788928a4ac999352ae3e8b6ade2e4a1)
(br 207
(k 8 27 0x22c911a22c51f16e9c8c50e626cb0852d1f10a284c093b2ea998b894526a5853d1872ae27a6046393a4d4b194518aa084589b0ee4ccb78834842946888fa762729ea1226666c504d11724ec9795e28a274a190d11257cba9630e62bc1dd2327c2424244bd39284b188b0332bc4d5371572125f4b791927259c5bd614ec15ecc9191194ed9b13d33c2852333a16e2bc5150947c6b2a61260934347701dd5723e2c53310a4e89b1a215c9d9ab0771374e4af077494a989c98a27228a1bc328ee1064e50d24e6782ae37a663449293727c275750cf26e8c827c269412a615c58885302674349ab2324ea962824343d09a926c38c71771352c48b0528d147cb094142455)
(br 218
(br 53
(k 8 23 0x50856c9e8de584b786d21a19c234b76cccd8a08b1272438c714b27c66caf19e19e9b8999830a098760c5054b29a96896a6e2b60cc9eaae2325881a93d2bc4f4cf0cf12d56d2f14130652d9b00c3b84893d47c1dc504d112d4844d4a91356049e852d9b0de27c4258728427cc519b4e45053715b33c23497a3e09d1dc96a322580ce21d450d25d462a824e4605712de28a4e53526e47c6789f48c1629092f13e2c2a094b19e2d2a28505454b427cc289b8ea849550a0916628aaa3e2fa9a8b89212aa1cd331414e53b)
(k 7 24 0x4945349aa5aad8cea7226a5f4a688d2ce554c0953212b081dcaf09d0370772bd0d2c21942850726ea097730a5d49d8854cc0c743468a82514dc9852a65bd570590d12bd1918a1552bc8483b9428f88690906f4e49b95307733c6283ba3e15ca504ac57a821a48c886b7a1449dab62b6638b91191b4dc93730a212a9892b5a1422b96126a4e48b0ab9414cc4889d8fa214504c51161443b91910e4249f03b93a47c9b83b8910b26789f15b464b1))
(k 7 20 0x27c5892118a25e4f557099a762bc3b8be90d13e268448874b452c9b18e4845853d1335d49ba822761521a24eaae2c2c096921a2bc50457a6627c58a9a18a51407756d414b50906886725626d452424dc4dc8690925aa6884afa1415149b97d5e45b8be8af2c61f4968b9494a108b10e26cbb92f29a52c9b8b72763029ea6a1424b49d9574e42b69688f33c274458a296225e6890910a5dd1f))))))
(br 77
(br 95
(k 5 13 0x12d0c513a6255b15b2bc10c3f0af344cb81d4b14cc2dc931791546390d)
(br 103
(k 8 24 0xa907d28a1d4d10af0ea1a49d0a21e44cc568c224a428514af4244dcb88b91524f45288f15a388b10830792dc8106296e2b49a83886b18a578ca1252bd9d0b11a25c440ade0689722749b95e4889b8b90d6908b38a6a6e60cac96124a212a292f1615a459d6d1594fc19490b3a50caa890a82081484675612e6554a694116f4bca288956c2c2aa89e26e494a198e27a10ab39a215e9a82bc62ae29c82dd752724d49089f17226a5788ca7e272aa8d14cd3b099ae26b4a99352960ee848a91a24f4504c70811749b8b90baaaa2da478c548416e638812242ce278c5464212ada1a28a3156f16b4e52d)
(k 8 23 0x4788a344839791262a4488a10af1d4568a513e1721395c4548a591e9e8810a0ab6a28b8ade16e27c1425bab60bd2108f1025149331423d0d18e0a08c75eca28a508611c504730c795e9c8c54f42585490e22c314b714b4d454c8121a4e89a8548a298a20c18c8f122a092f0c54f48697711a12c504498de224528aa8c50ad4f4528968912c45792f11925aa285791215a3c896a1a4f84849f26a214b90a91352bca291912e214868611dc2c4578ea0a909ba1a5b85b8ca184428c514aa083792225a5342987d25e3144b4508de52c70d0d14125c9b87920424cd1081224bb93a1421271725798a1cca5862a762744b84696e28a284771633443c829945181504308b99a22ce8697d2969a825e3b94315a52d352aa3a8a54e5330488710ee1949095e2e4398d118e2945b88115a23509)))
(br 95
(k 6 20 0x15a2b6a087d15e554909161dc2b88f0ad52c2824593a26a484a0922121282a58910be5292f08b286274aa8350760ee8f94b14a15c4796215e274c526623e868d1)
(br 157
(k 8 20 0x578b1266358908a0a6623c9f09f152258908ad204316a293528668821c4695e2444b87d142224399b222c2963654126e266909ae15e314459431b214a549551a22850909717f48c1d85f1ae1dca989f29633cb70d92462844f8a52aa1d43e8891160ec3998e18a13aa087314109d315711374849a8438712123649a9430961cc15a3993e2948f047a424482746b212688a29092841225797155423c27c9d28a564d709d0d72844498e9e8a292112123c408b726a2c49989d47c33c5785b93a23e639410a93146248b057a665882a48f0af514a18b70a9274d90cf54d39)
(br 79
(k 6 15 0x15a2846281f53316e2596f07315e4944594108b142588314af0e65f4408c711ebd857ade266274910fa3584e86515a23d090459521cc568af16c1e4cf)
(br 87
(k 8 20 0xad8d908b17c22c2146b15c8386c95b14c104224869163444dc9111a26e5884c94a1685044889b962434ad9164cc688459ae1d815c14c7d22c630572b4314389211a247c998ad99e2342f8ad95a328689061623641b5892de4d41951f08b3128688690633c99886a822826b84591a4bc3649e99515b4349a8ad99e5bc8f93325e1da8a08522c14c8f86d2425bc9985b1f448d5b20e13d4dc868459b23448c88688b504469120571ac631372b435c8314126e34499845a1a25e8c88d24232b1612f3444893a0ca28a4cc4f5212b44dcc51620d668897032a4a22c9c93311a8695224a282464848751ac8f)
(k 8 25 0x13a10ea08568832423442c4d907d1e4428a918e4242c49ca3e3588694113aa996e0c7296264a08691ac4789d15254ccf06381ac9d14131d4b15b1cc9081546b4cc4096e2a45883528419e4090d10e2845b0813141412b42b4870aa234b70531f48689189e8ad11211a2b4a98e6c58bfa1a0e69c94326a6c82f1554dc48509040a122c51f11f26a1c44caf2282548a10be458629220c08ca28a4cc349250fa224399371849790d2dc2dd2d0a209aa824255b2de4091f0ad48427a5bad61b2628710a096e1cc629422442d9ae15231ca5)))))))
(br 60
(k 1 0 0x0)
(br 93
(br 157
(br 131
(k 6 20 0x13d2ac8a85b30626ca48771022c2a58464b12e4be82e4a09564389ea1230eb18a1a6e1621552c54b11216c931370ab4f41ac871cc584a39392663648f82c5614f49a85d48c4f4c7)
(br 77
(k 8 30 0x23d3d05ca565f4a69592ba3146789315249c84b0e4bc1988126a4b454c5753d3464d4b086b25a9b8959392ba24d4914126e5259b11513d50d2105658326a574a48cfa2a5b49e9874dc9c9672564b5470b489aa868a9492b24256309352c5ac515632ea55cb896d2825f4a68a1b5e4ad191210d61f44796716351d6f0a18932ea1124399126ac394921259c058472424bc11c33a4e5bc1629b94958c3b85489d09d204238871161dc6f09308c2a62985d0cd5b058c92921284b0a8223c504b0a864d49c88a9374ac0a90916f25ea4850cb14644549b9494f419eb189ba2a3441f93d29235822a97a6e4848c93d28616c478af24c730588771bd33)
(k 8 24 0xa60560cd5b292314318a088f13a5f49aa2a51cb7856c8f47c42423141232b18282589212f639ace162c18849631192bd430d11020c68f88fa124384dd5d29457458d390ca5248488113d22ab3a5605354cb1a962de24216cb78e64f46291f10e52d2f09108b08f26a5c8d92c44544acb927c62c8d0af5242ce95a8223e848465435d450c425414f44f4a188d22a31c409352922e53711f1722344f98325a9085c89ea6e5243785793d47c22a57a4226e848578b63b89b836a46a584f42bd1f50ca58772de978d613a14a908873460cc5589f1621a2578588c713e205432fe49823cd10af1dc48ca54cc2a65048f05e08c298a6b3651c51c5d0be91eb18412460cca592f0c64cd27)))
(br 145
(br 132
(k 6 17 0x5f92b23e49c1165f95e2e42bc155452342fc96aea10e1d4ab0c513a248488ab36420d5306ca964f84388b29423e4396e26e1263a92d1229082a91f24269ca1)
(k 8 31 0x2aa3b89295518a54cc28a526e4593d2c231c6885fa5a9c9a92b62048c88532626e9084589ea72554869072b6214408d114a55c8c92160424a0e28f95e0ca3b858b2e23ebf9a932643449428658a525d44ea561524288f838a4ace858b1e4b42bc3593d56c3143986511a2562fc7d0ce294448459066c88f8662ea308488771064d44f90d18a1f44907d2dc2523b93d2965dc638932842b6272c28330ce33ca695eb08388b10ca27d19102272534d10af5042bc1dc8b23e2042bc249623441986c9414941dcb713d2853710d17e10e3b919336344a091e2562ee26a358a12a68f84f5392bc15e95b0613947d5909aa722ac3490d10a5f850ab60456053710214d2c42bd814644f4abac211a4e4d49a226a96972a28508a18458a14f4af10236455caa8ee1b25650d25a2dd27))
(br 153
(k 8 27 0x26e2b22429b91f0b1284b914520c47d0d13541c4dc55a560a284f2ae578c522a5545b9350ea505594f42849685d1454a490a961624985583b95e574234a91b22ce15e27455972ac85788d434498752fc12c3292f27aba85f8322ae95b39663caf28e2046c9635f44f93d2be1494f41565c97e51c408d95644e49e94252c364b113527aba88686b0962846795925ea081b4c511f514d6a320de2ba3ba421d4910770a9a564dc2fc9aa3e3644d959296274ba84ea7a282318b10bf23e6f42a8a11b224850a5aa28752425280492fd4525a4f42e46b3441249f0b11dc0aa579292842c4b72ea2945152f1373644088aa422443a8e603b83795e18c3891510abe99517f4d4bf1421044d4b131e52c4089e85088f2c54116119cac9292b6282908a28c52428c84785795220c408a50aa17e3b94b36527)
(br 132
(k 7 17 0x282a185ac508b0a86c0a7a282c786ca960d660d6315b27a43858d4527252c43a5e1b23b8284ab23256c5b9670c651caa93d47c51c628a50ba364509392aa47c9ea5a35614b21d1f26e5d447d3d11f554689612fa27aa093908e49c3652d05092d4f49786326d53)
(k 8 26 0x419492a62c6a5897a2a244ad9891532fc6896116312954d41050ac6244689353125551f0a98532bc399b21412bd2d0bf16751d750c4b024a53d1693025245f8d92ea24468961097a521a51f50c2bca39290e65d4b39414642aa50c868a098a5f841ace1569e8a49422822989e9b210e4f8ad8ee3128aa4e2d611f37252d2913a584408b92ea494d595f26e554ce9812ae4b45055b1a2b1847d4528e8c89391f1292ba26c9b92d2bcba87522a2445c93d2aa55cb0aa641cb1018c488832963b8bf0d626c4386c98a274365812ae0baa49970af12f20c3b949302312a99371b28a8525832964dd3d09a9622dc5094b25e8f9275145144a4d917147c8a97d20e6b4a0a864b539)))))
(br 149
(k 8 28 0x8fa724b45cc6b28651c91826c54c9197d4a4af10a58c2c58f0b14ec12e588c710216c99a3e31e47c9b93b4bc47c7f0554b12ce2f93b10a56c4f89d22c54d4925a5d44a4458b152c54c264b92d256c5694705c9629492f0fe2149697ea289cac228a0b947c999752c51911f2a63a8418690912c43a92f3645c44bca11225284e85894510651c2fd332bc5284d88e434a1a821534e49e9490d909993d25a4d8d92c442a825f4c48c4ab61624f85722a93822a9e9631225089b0fa1b24088714310e23e9796f24e08747d6325a56c3991223e252a992d2ea4f454d4727454c56d2f29651c8f89e094a822447328e5f84f84297e9984089f152358a092913658c3e8912764b4399891025bc4f91f18cd712f14a22c3a8a98ae1a42fc5097327650ca391f2a64f497835c9f2824289e94a6c82952921c1a4b9afa55427aaa92f28251c5f8d916129454ca288214a349ad27509)
(k 8 27 0xe202ea7251cad8752bc1896211e5088c9520690bf17c338a107523caf0e618c91177434638479021721724943a87f13a4dc549629489c8b920c2e423c2246d0fe1725f8730ea2b44e96252c3088121a464450589450aa57883296688418711426c8284388632c24d4ad88f26ea28a91452fc8693b2942664545f91e55c969532aa4a48ca420b14ec43858a86a0874499962364418cf35a17e8a8a508117e9493531217e8695349c08f1744e87f50c2e48727c2e434815221cbf09eaee2e4948cf47caf0af5ac4f53b2ea52d4501529e9575ec5c97524252d7750c5ddad09da7a5883490625a4089f1ac55c4f45886518e52c9ba76534999292da214aa9210b92429a8a541c0d223ea9a8a5d42b4388a10bf5dcd920e1d452d5535a4844845f94a17e484aaa822aa514cf10727d09)))))))
(br 145
(br 131
(br 97
(br 95
(k 3 4 0x196504498d9)
(br 99
(k 7 25 0x2520a324c44c9e92923c4f95910d274b68651211f4428a52ecb583b97b2ea4f4a993b2ae5b43296b14a5642e8b6146958990f61464849e89908f27c3d8412e44f51f1291e41095d4a321a4e43287b10a2644e8792a65649e8a53640ea274a68672c64e48491f1b212ca10f65644c87913e4a48315a085484ab)
(k 8 28 0x1461210ee5088d0fa20c3488727618a578909562941d9762b44c8484a796315ec788692107e2845796b07a4f93b24c0be5187709f15e629572d62ad5317b0aa588154cb1720aa5086709311e58caf1092ca464929355ec588425631dc9d9220b94844855b2ca494425911562429489929a4d49c93b4ac4a424d352a64b53d15347c28c2668693e6c827c2285f15e908a515a09e49895972256a991f1b2428484959092764944c91f18a4082426593e4ec9327a3c86289a8ab9765049597531a54c528ad98a9084f8c514a4949d90a5e424d3d15e365131430a32128692b2262669e8611422c49d)))
(br 101
(k 8 24 0x44c2c4628ab2b651c911411510a55049da6a574b88711b24642b41acb14a4674314af2aa9081fc5728462494b1626a4dc939020fa16221c4e95e5593e2aa121544114c527c529651292744ad4b151282ac89d9b21b4ad8bf2f247d09043aaa3156f09aa264848c8ab0af49c94842b1610a84824d792944251f048a425343489d10244c2f9a9314294ac94f4945048f92914a424c5a765485784397652cb791918942490844cbb204ae97117954cc584fa661625585d85d95e21d2704ed27564cf9830d21243294b2ba2048c90905d2ac2ac6b15144c27655ae2484cf06551c4ecb788529e4d4a9a3e688a589695956caf9751522aca98cf26e2b6908a5b52464282205094a45f8489b22568f894a662822bcaca9a1535045795936e244a59a30af4ac468be10e4dd2526a51d0d)
(br 93
(br 134
(k 7 17 0x21c9a823521092578518872e42e4bf09e31c484a50af2840ec9f0a364c48541056c8753d252561ac2948c91f25225aa397514355423ea1a9a0f69b85287715956c63a82242154c192903f31c688a92845549f12d2e2574949911b24dd250ac9225c4a194109224a125290451d4508bf31509)
(br 104
(k 8 26 0xa12446784e46395f29e50d1326e204a58fa4cd3503e8af5452b0275512728986929655cb696326651d791134844b4851134948f89d91e276aa86795618e8c8518b8a966442458505fa72c491929a24a638bca262964783aab24849ba1215b4d4b28c7286665270c4a4a5c4ca91930a534a09350bf2bc4d442a4231c53c51aca2c2a5aba2b22b22c44e5614d49b92721252cae82697e27289847d392e21b44388921251d2d13550c34892a321121465957121444d2b135484b9)
(k 8 23 0x13944c21c548a51371528987f10951c5055b23e95850a9e28293884ae21134e48f0a8b3a164b685d29e574a58a32865e49b9470773149e97213e6c91905792d14224c9f2560a54aca31b251c15295a7a4245fa522c6464b894d11e364cd9772b24a4a0ade2262825484797247c6c91920421c6284505093e5c96d0352444d4af0812b22ac850a717c226b09292a455423cc50c527d0911315e328948508851262bc9f26e52848831aee3a83a85f07528494a4e9089a8a103392633d132520fa2e48123e36452c550a361cbd851aba26a44d3b0b949c2e49dac617e4e8898b94ac11e24ca325a07d14a49a421265f8cf08d3645651f424c7)))
(br 85
(k 8 26 0x33c5895324e484498a73444e87f1522ba4949695715a29d2b2ea05ca5a28c9f1272bc9285c84f9274a53b1294ac12b4ec9d34454d1f1261025684994b2a62fca0921195350b8a7615e95893152b6814293899296244d128e464a893d2520ecba92d1261fc518ea12149c678931428688f90a2425282b4a9a52504c7014ea3a969586312649c3995b2762bc55428475272369912a233c1a44383493e1424e8af12668827ccf256a9848aea1a224cbf1252a45749392d27654529095a3e5281ccbf31c428528c715333c3d89f48509)
(k 8 27 0x16c568a918a4dc54d3d17e31c6c85289321228e52c3b868a3e5944f8d90a962c2852726a26a2a4908d11428984359324a544c50a990e2f8b60da12c588a924411f21c31c8515c3f89f16217cb98a12e40c52e24f51f2f61fc4f9722a45286890a2c456c931b221a489210a905f2e4a109f44c47c3f99b24a52d351a9152938628ea3d82fd091b247c948d624e07717e17c7b564c7805b4347731e67c4695116243a9e12c498cf2861421ec318da27c4346b22657826e8492914221c4887b574b093313a52c5c4a709c9a25c85ca5a4f4628b122626e272554baac24f4a191f09f4a5350d126a548689131ac8ca7609110e2e53b28e52cad85ca5a364538772421fc5090d12120429c1d4c512213a9d88517e2b417ca910d284c089490214e2b4d913b15e364568772b6284538bf545090a11092caa39a214b4345f95133e644b795d11a5349a93d16221294a3e0f647cc74aca3)))))
(br 143
(br 134
(br 132
(br 104
(k 7 22 0x2baa191319630e554aca5a5bc5c54f0c7644b194b26e6249fa4a0774944588f11a679812f21b4204438bb0a32345784905a2dc4b59514210e2345588132a2dc5c8a16242355909d4942e45d88d1154504889d1d42b2a192d0912a4408b7142b29ad08f1142448d2aa15e2847d0b2b125c4c992d08a2846d24c0eab286525e5c457a322e209798e29c579892ae3293f594c09592aa4dd4d)
(k 8 24 0x978aa5ac9b93f2ae5b4515712ba12f4ac898531c41d4b898a2265284689d17253462a9602aa8ab889d29a595550c997728e164d48a713aa28ca15552c595432ee114529572ba4dc32b023125c462a9e11abc85954b26e5e49694d052946c09a12da9481c5715642e22ae528a91c4539a934214e408c330a25e5594b0ca32d2517e1865cc17c0b92fc9590e45a8a19c978811732a456418d711dc24aa292f51c4bccd87d14e1245c9322b22ac564574fc55c538ea0ee55c899592aa21d4d1424dc9115929a29c618772ee51c31eb2a5e31c959373822dcc086117e68519))
(k 8 25 0x4fc665711122dc2443148718e2dd4b07d1292e5810911192e4ab028aa69868c8c71845c44ccc34bc154518690ce24c9b8a718a5f8b28cf25e688a90bf09125e4fccc98129a4dc5b95524a4d496ab20bf1a21245b8c55654535a2b2314388aca2a4cc94b3e2a4af0b91e418a4dc9495919e2dc21c8111ab28691195dc155893364bc49b0612230210e488bf30c3c8a932c302618b928414d25a4d57156492830c3b9710ca4893516e1854531209a922ac87129658c9b92b266c08b8a52186509b215e122518cb44c1c4a5))
(br 104
(br 132
(k 8 23 0x5d8a91421762042b8a91424388f13a13ac58ad0438929722fc9b95328cac91318c28c5399e1f41946908a1764bc538328a12742ecb290e24aac8452ac2264ecae9535144788118e2845b8451761a41945387d2a6558ad06529a4392625e4fca99131370ae234568c72724fc4789d316928791d42b42b4650ea14e5d89d0fa24a5753732c44c568bf1722843a85193a4285c88733232a2a625e678a114e4fc9caca17e4698522610a154342328c899e17e1993f16e2056509311434ae2a28a2a5a2ca275591391d46d0ab2a60f654ca8824c9117ca35541769282ac635bc55c8527e2b28c88ca9a2dc2accf26e26e3a85bd71554274c5a5a25a958a192f29a4dc89aa617623c518a714215644c5348715a4ec9d0ca93a92a8a08b1562a4568ae1a46787517615a89855a5e2264bd5324caf)
(k 8 29 0xc88c894d26e1d51902fc9f95119e67d19514bc9350f2554929724ec9685c5950b92e28c92b29a4d43a85c8826b53d336055a8a465154bc1ec2bd4f0b892b27aa294d0ea174518875444653b2ec22a0b2972c1a564fca314d24c9a8bb0ba1e4cd9ad17e2aa978754e44f45c8d2276468a29651f40dab299d3025544488f2f24f4b88a29550d24dc9e95e145224452ba6b44689d8ea4b49289ea6a1f4a6962145594a893b14f5c49e93f0992154b14508a594499711561d55913554c082638bb02a8ad24a43a8a1f4494b2972172274af0870af28cbb8b716f2ed350934fc1f40772c45685321c5b8a99125185b99e15a4ec5c98e1725f8a98ab93a5daa230e29a9a85325e54c4d47b0b74ec3496b4dd1315303189d16f4fca5a26226a983f29a0f69d97713f29ca395d09d465451832325dca993b4dc464a995663c0ca4e4a69835152b0af0b1226a28932664ec4795353ccb))
(br 88
(k 6 20 0x9aa2613a5d8c528e204605372a65745592913905c93b30a8c8c32a25c54527a4b459457a522baa6861aaa1724f45f98a1d49a96f2a62952b)
(br 99
(k 8 26 0x52c9494d0ce2ca5757114e2a43c89d12610aac92d1394fc3a9552a63061762f22e43f8519b229c5da8a2741c4750b90e22a84ea9a30694959232b8a12171226a992f2f64fc328d92962129c86110a5748cb620848b910a388895149e859571464425390ea1725b88c93a30253b221522b44e8a727a9284fd132944e49d8b93066453508cae28a8464b9095a324bca986ca260f6518568a61d4c31132323b81ecc323c28c3f93b57428c711652264485b8fa10e4985197e12b4642fd092ec3125194e17e22cc289302d9468992d27a3649496d14e2eca5061a7e574498bb17144ca9a2a06522a4ed391b22043d95714e4ac9ea6aa8821c3e85486920c61a1252c9e89e8a309d21d190714ec424a711255822c5da6a5b49d851a7e22a5c94f2ba25e2ec9da12212958a71532e24d4518a52ac4249693f1b22143e9352e24ec5291360c4ed3d2964a4a1)
(k 8 33 0x571562caa593d13a23424430c0aaae28486929a4b44e916a38458bb644245832de2e4528370ae5f98709115253843a2a2dc22c94942212454b292d27e28c5b8ee11a10a508464b692d514285ad1525545294d2ca0ab424a688d14ac28b696e17130c5c8a5142b19162324a4a69450ca8da488a52742856f52c2a53b1394f44652f4ac27247a2612211ebb9154d45142e4116438b908b28a8ca961eca688d0b924428a618ab1ac2a47910954430ca8aaa2129da562123a89598a4949791526a409370146a399103f91632c87176958b72265350929e336979771095642452517e4f48a93726a54553)))))
(br 93
(br 134
(k 8 25 0x29612526a53c871262e44e8c716e5dc548a50d94b467ab25344f93708706049318ead96130e27ca28a518756454aae30e678a7a5a2fc53d6505790e6284399628a0ca1555719652d4d067a2a9ba8228a242a79375bc2b6a08abaaa614b6824aca2e6d09751414b44b42f141624dc96f0a514227c28491172b887d29a49d2f14b03aaae8a9852da2aea28cf1414b455d651450cf4552f15731c28897921534485590cf4dc9396f3442bc968a79654943654317152c28527127554908ada821274bd4d08b24e628548a129a60cb714d4dd09)
(br 144
(k 7 25 0x2e216f674a593929a4ec328a956c359c10c750c5285355b55456c528a12e6628a9a2a18e8c8cb15e11e554bb99d2be6544b571282282a99510894eca182119d25aac96155c284b796130a1945c89f1524d4578a516f2c2af9091a42dc23cc30c318a4389307e1ac57c771962bc8ca7a18e678a88544c54648a86291524c4655f11526a678a52aa9b85093722a15e2dc7518921c54d570a531c534cb21233d27)
(br 140
(k 6 18 0x674958b888b3145b8a30b8a56a693d286564a08958bf26e0fa3b98e0ea5886cac218e498b89522fe28c5887717231c468d15149388f)
(br 104
(k 8 24 0x12b55cbb8931355055b24e2049b84509121455ca6ac22f2ac95f19505784e9771f4872e61425ba6a534534c72ae1149b9c135e1454b48503ea6ab289aa72a88ab85b95326e4bcabaa21a4b68a8a7a26a638658af24e55cd78b75642854110a3a856d7914567493a1214557ca090949429a4d4b28711122344989f16e2a47d0b71ac1654106b4f49299e0e617118e4e95f2ca1a5792764dcc4850a721453024ecbf97118e1ac9c93a9a8911352e495a2a2e20d24393b13e32caf97b08e2bc9c93726a2fd43)
(k 8 24 0xa09251094b4212364c71712a41f8c3a7663cb794d4ac494cf14129e9e81d49d98e8a843afe212544678848bf3652f06d0774bc549790c721c4188f18a5fca59432769c82562563a92507e31431c654e57113916e9d830e95a72438a911502754541306256a6aae050ae231d2b32a224c194d0b22041dd2f2c22a49e94f28223c6793e02e250a9e6194d2762744386914523c5c87d26e2829c98e2bc2845e5412a44dd430cb27d350771570b22a6aa87d0a323cc715526e4586593e60ca693b1352ae2253918aac829e6187d31c438cb2c22e4b78a91570575446594b2de56c9baa60979422243e9571525649c9a1306639373648493b18abb89b89596eaf8364c189f31c439152ea22c578a0a1210e548c527a0c73648499e57d27)))))
(br 101
(k 8 26 0x1622943293d05711509d28619e328678af919274848b2624b28588fa24a454a161c5dd3d344618a50d14ac5f90e27247858a420a321d0d08b0ee6c89591911e2044f8cf3141466c9520ad0a1a2a0aeb787d344aa88a94d4accc8a517e2566193a5846c8578509b28685f91e0d121c8690221a548364872824fcc50812c24352155c2be4d4468a11264f85795f14261c34a420c527c23a760c52324f93a54c454624474fc4d54d12109f4541f8692563b875115306424d115911931424cb115a61c5294512b4e4a987529a3453d0c52044d44e89e98a27a5289315a204a903aa2a8682bd210d2294549451654e48490d1f42562b89f926434d901311e2b44489116220468829ece93d64cb996526a6ac4d4908a64649c93e21a27c90b6e27e464408530d65184795161c3444faa6272434548d158c0c51ad214ec3a89333d370b291533c8c9390ea22462867a422843148111619ea990d0cf36527)
(br 88
(k 8 28 0x23ca68750a145448448a6a5942e53d0c61cc4e85096d3444b4bf12b27c1ad3b1272a218c9f94d5142853730612d2b6594c19595dc959390ce102344872ae2fd6f08f33c2e43995b2de54c4392705616c2489d11e55caf073276514438489020fa2b4d10a317c578a898615a5f8438b616e27e3449f15f484ad8d60a524a52c489355448a9552f256d5908723c931430a526a60d512ca26aa287525626a408409864946795913b2e233d390c349c485575841a24dd152ca2e4b09451865343a828c6b2b627c9ba5633d1915713e24c24c4787314690925121464454810870a3144d103518c1266184a0c6528518ea3d8092594958b94dc6b10e55c6184890217c5f84f91e2429398a2a61260872aea9a422744794522c4fc908a31ac314a895b52c4dc750d133c14240a5627e24251a7605721c7b0812ca2445792f24e55c359352766189eac2a08408a50d12bc459520b730cc18cf0e62b4d9)
(br 97
(k 7 21 0x29e4e4a993f08b093aa6518b71325142aa5682d8691392744c94224c53d3b11e638908d60b61ac9f15e27e27e9092b43415e8697e2568c89c9728a85155b2a607d4ac508452ee4859712613e478ada4e08b2425b91524e2562be5ba12868498484b922c8109f12121c86ade628868a194607d0be4e4ac95724ecb81b0ce2349d98e116578ad8ada1a41857c979464ac4308b0c728cab93b15e4984e495946b784ecc7294434c510d2fcd9)
(br 73
(k 8 27 0x454ab862cbd98722cc50b623ca597715c4084ec8910d1cc9083517e1643e84846b21a5142f8691022a24e8993149a96e0af224418ce22a5089e94a0b73165bc478909572bc6b0961162985b08b0eca986893a20c408408af17c518bf2962948495a09d14613a1d96e12ca68752961ec1ecbf2121f4528ee14529e154aa88f21a284408a327e4ed1514a12155c9d98a4bc870651214f4408b70ee4d4529520b71428a98e16e28a28a439371aca78770734d44e89b8964bc4887d0a9314152279372bc15e9f8b62942125ba1a54c4f85498e6785784398a1224dc388a14343b84395a2b66048a8a3232544a093518e2846789118a408a508b2fcd9)
(k 8 24 0xad12b1a23588f2aa2825083d89c8d1594aa9432a64349a89c971132434a11391d4ac83d93b5042b44ecb74842845b90d17c2e4bf09b9724889092b116504a98772b64d43a88f21a5c4439a72bc214908af49d150d38c756c1d57732e1ac5b1271453452d15b26e10e27c224b722c1359712113e428b2ade25a5084895224215493b1e2b64dc4dd6f4ecc50938bf2e286808b15cad24e4392f2121cc4c8bf31c5b93b0b74ac435370af1ac31c8482f2de464a18632a222c813644ec52c2761a85313b10e4798e65cc3843a865685482d883214a50ad3441f820cc736423c9126e1ac4fcaf13b31429eada1a21a2b631c732dccf))))))))
(br 148
(br 143
(br 88
(k 5 12 0xcb41c13a1862dc9da8a20497a324d452a562e450d21)
(br 101
(k 7 18 0x13d54cb297710230a2050d1474ac35c8d06294a2ac569864942a54506190d12124c8b1092a4bb89ea6e234a394252451c9da0e27a2fcbb965086aa6548ab1022243a94729241ca2a5a01864e9028686b952c093d18a5151904ec618cf2b2458bf2ee84aa221a4ed35)
(br 73
(k 5 14 0x90a1214228c5b9091214f4328bf15a1dcc30bf4d450cd71560c550c568a715e1bc5f8771562a507)
(br 97
(k 8 22 0x41c31cb883920e6143592510708d0d0ca25e4848490215a53c5f94b292ab82ecc713a3153b0c7159435350c7544594a292f0814ec9e8bf2ba19462a322124848c8ee0ee14621ca127a1ac3c83c9162fc20c434c5484a48be94b5444343152118c12e63a0e06b1462644594205a9087d1b42746297d30a2345c8ad09a1dc810c513a2946508b2fa4f4639912141dcc393d15a31c8394f4ec17e60d6525e13b594c746432286a6a08715352cab94722c64519147544424bf1694bc59d3d5152b)
(k 8 23 0xa7052aca25e849462bc21a5946b8c51125f49d9194bc4bc2ed0927641c31d1905fa5e3b94724221a378849522bca308714646a562761025194722c2129790d12b5959b04bc28cb2a12558774ac4588d0f62988c831c4ec8b2ed6526a41c869472426b4631350b29ae49c5c92d26e5188d2dc1eccf1075dc21a28e16e5d96718e1564389733618c8383e9ae8494f2769593725aa98908870b218c368b92d21432050d0c0a1aa78529210c63b9511091566384bcb1a1a5784342baa6234a791628e83828d4f46483)))))
(br 101
(k 7 23 0x928558558b10ab24c594810e69da7e15690851a1a1462829990d2be5a55313b1ec4cc35d2149c2a42bd2133c1622a41e4814ec4cd27127142ad8b5a42435350972be29c8713f0de4cc9090d15656c5898626a9e80a31c49f1026b858d674ec9e8909524dc2a4b19629581ae5c55f2de1f42b8519029593721a30a9087317115a54cb792130c21c5d90656c28cab19e24ca79272b2848bf)
(br 84
(k 5 12 0x83063a764ac4ed0918a266908bf08128c2129590e5d8ab94954c284d7)
(br 95
(k 4 11 0xab18621a308da1444d89310a544388b1)
(br 97
(br 88
(k 3 3 0x29e4ac4cd59)
(br 99
(k 7 21 0x4246c81ad2526a53d3d24e13950c86861c5b424a781bd3b2a22865dabe4941981ac9d08d2ec4705b2ee4d8a19254f4276264468b90ae26d5b25c102ad89b49c276ad86f2bea98af8f613a284ab28c69c2ce5193d1bcd789dabe53c9383310654d6306b5ac0ea6c86d30a2b45c89d14a2763b9572da2141dd0d2924d44ed150fa958a78a79761e49f86b24e42521)
(k 8 24 0x939510419762aead94909f0e64995f15e17655a421ec27cad8ee14626a505274ec55c9688a8d918a59c969612821c43e8a127c6b2c61365045a49f8770f62945795f4855305592113f1ac9f0832943b95b42430626c418ad1562845289d0f24f96f1ae58ca48d90fa1d49a86b9214552b13f13b28c4ad5f1422ad25055aa26644d96b092364a1a321414b41464094210e5d893a921569982846d484286508412565b440a2a0d62ec3d96b14a26caf92624214ac0ab209b2565187d2b25ac5d9b216554ca496b26a4549389329e564bb8ee868358c3a565c4558d913a4653d)))
(k 7 27 0x28628c5599b0fa2bcab93e8481125193e2c43e8315652ee524574b197759ca099b0ce30e4d84f84fa12a1849ca521267896a6a2ce2044e9630a34d4a4ab22124988a9621f44acaf0b188528c4ad4321cbb1674fd3b07d20c61c848d754c2ac95a660af424a795924e868790968cf14a644be96928257c939761dc638d72a642521))))))
(br 83
(k 1 0 0x0)
(br 85
(k 1 0 0x0)
(br 165
(k 1 1 0x153)
(br 144
(k 2 3 0x2245c883)
(br 53
(k 8 28 0x2ec198ee25c2b873167059d9b2e625c3c936ba84084127a1e4d9167224c585710a1b4c70639362a53523e09b3441d93f2bc2042eca918a2b42b8689721cc5790e17605b26c2ec87115272224c721254462ace25c9f05498e17c409260971022dc9b1ec1a213c2b96307c398b72de1dc2393f57c2b48304d12d16c4b85718a4fc5889f15e2a4499972de47c2f89128c2822ec5498e4ec8f8850f624c488b14dc2a48a96518a22420c594688bdae6ad8c730627cb5854976455410a31365048d08d2e46ca1a89949)
(br 161
(k 5 15 0x2e4578a0a764d49f92d0594833444b5412ec4ed1f2aa1366c8ac9520af50452a1a1b2282868be89949)
(br 137
(br 93
(k 8 22 0x2a208131c2face3649e8890c70c4a7261d8533e65c9e8890a5364b98a92aa49d53115464225411222c45cc0ee848c747c9393329a23e968969022b24b4591674dc9e88fa2a25a9a83e83e93a4dc63a7207d5cd1908510ea084e87e6883451f2a64b4c68b8a9e2dc4255b0ea49c9a95511213e99841a2a2ce5045057118e27cb19551260a5650b90d147cb79352aa4558712d22a9b84e86110e234a08892aa5148a86887e1528f89326e9c8d943414627ca298915296851a1262c498b9aca0fa9d9412aa3655f)
(k 8 27 0x1f41121d8853445681a21d8f62a4528b118a2b49d92754c0553441eca90ae19c93af62b45f07b5ac09843ace0be238868488f62dc8308115b28c270a90971ec770772764f8b38a94fc4ec731720ad1064343487d08ead8b71726385c83a83e94110e5453b31c1cc5b0d15cc99899962244518a515a27c0941dd910ca5049b89baee6bca90b920c345790b3941344528ad13e5cc5490a24c4f4588b71724b4a99855545545052d12d344bda6a06a2a42742f9a24dc5b95e07d31cb797d2a64d49b8ad13516eaa8aaaa20ac488b12662bcd90990c21a44488d09d0ea23444a8224c2a4c713e16e288224971c44b454902294274b91b286825ca93149b))
(k 3 6 0x848332a6434418a3))))))))))))))))))))),
(br 132
(br 94
(br 166
(br 114
(k 1 0 0x0)
(br 90
(k 8 26 0xec328910f63f9ae26c46d3f07b31c6082641cc9136c9e996252a784a91e1ae1224490e12a26c21d3d18e87836ca114a51c4d8a59122a46894e28e5584fd51087244458991e413248c7f11b23c3192928224a658b70825f844a2621e5985b8559824f852d6f05b9ae4598129236c9e89718e2fcaf89f22645c9486b9372364a48b94327644d3314127a52c6d91318e634508d122e46c94a4e2a651d3f1ac49452cb3913244508c733c27c358cf14e5185084487314a2ac3488b12e27cb711f2444d831c9132c2dc410cb2a41226590e2cc1cc328ab2e252447cdb28cbb)
(br 99
(br 186
(k 7 22 0x2625b94111f05f9968ba022022dc4908d28c4f50f0bb46c23c448f22e412a8b9672b60a44c5432f654cb68b92f2524e294512722e23cb48b919e224bd9332a6524a0ad623628cdb11f5c42fc8f8cb40450480a26236a392228e44c575272fa5242dc8f1964cc50d170a343cc1)
(k 8 25 0x11f2ce21ea29132e258c5294709127c44cc593140426ca90a32e44045d88b0f61e44888712a294928e60ae1e889a660a12f6ea8bb143244db0a928a5f828cdb16eb28b59451672ec3a8a516e65827ca12664dc9393b0d645c3d8bf28e23c5c97b1969e828c899170f659c4f4cb1541e9473044494904d90e3062dc2449b28c0c62a56732c28d9f15744c44d2709551c4c49392523623c518bb36c2ec8097317b226569712a651d371131b632c8097eae82444790f28ca38ad19f11b36cbf0d211f4c49b9472f627cb787321eb38b39520db32d010a346404a6d96e14a2666d94233e60c8f94528e11e28cdb2322dc950a330445d1313f11f0fe1e48d8751726d93717e27d290d396e32c878790bb5ac5294713e142254c14f58d))
(br 92
(k 4 8 0x36d8d1222b47f0a128c44945)
(br 148
(k 7 25 0x14623e5b96f09e4943388b15a12a4689b0be5f46789f0b72262626d97b0b71b62a9332be5bc5f82dc7f2ce4789f0db084a59452860f2568a2a365485092e24e15cab97b29646c990a282b89b6345f96e2cc658650573462b42486b28d3f06d93d0ce2a87d286a083d8a945c448d1)
(br 93
(k 8 22 0x54c50c51860949286a9aea1963c89bade2a6b08ad21e46450c5195626e9f898a9613f47c998791962253d0a10c12545694b45c072518874940e65b92505b91f14617d3730448ccb21e26e8b8ad59c29659c878a5a3e609512321829282e95a2ac255470a11525ba8a2625145188b14a15c4389512e19cb093314e2cc3c9431226d850d6727e0828f9330a11a763454a7a51c1441ba46262a588f923312144c097116e5acb192728e4dca994b1175149eaea07f0ce8f88f94648c999b60a328654c8b89b28421d0f0ce3045493f15a32d5f0951962dc608a9296b78b89492251b)
(k 8 28 0x22c22c9b844ca58691322b44396627c8f5741290f2662ba2b51b05b9164cc8d9ae4f42e85383996644c49cb72fa26e338ad08b43c4baea27a44c9f91b20c14e9b95d23243c6b91b0d620c7b0398ae94e5f443a0249c4b86713e43c56853a36244479460a720c9385f21e14e4386715a2446b89f12e0ea28c8f28e2a83584793e29c87859ade35cba857565266a59175140d651851a0211e4f93d13722448c990a329c87891a362d62b8b595a6585184fc4790f26649cad8d71363f8519965cd5307a2b40ad28c7f46c25d130b715332c1ae3f91323c47c670d21dc2625b8c21b64d89f5bc2a8ba96727e2ea518ad5140e65b91352c24e89a6e112232898820d727a294cb1e44381b615a91a3632c48d3720228c8b93f098a36328fe53c4f97e11b36c0ecbf0db28c43c4c83d13e404650a33041065b8e62668b94e5485188998222449c6b1a2494bd844a7a4cc515170c15245385b94a0ba438951172fcab)))))))
(br 190
(br 92
(k 5 14 0x1462dc5f91723e48ca59331060a955cdb1562cc878e5)
(br 141
(k 8 21 0xd715616a4589726658c2d4790732dc4f4cb0548a727a224afaea1749286723e1d4db0478feb089495a0ba9b63f93b266514ad90f20c2b42b47f21e4dc6d8d10d61d4489460812b53f07b2c229c3c85d4a928c48d371362241fc519711065682b53f22e5244d8d70fe2e830a1e146488549960cb244548831361221fca321cbb09dac22b4c48590d621c2b4d70ba1241fca8883146489252fc13f244878ad0ce4f4a315218347d3713d23c3f8509120fa28c8711f36c22a2a4a39632449397e6383f8439ae2b4b193b053a664ec3e89115a2a4174a32de878a110f23c2046b0a35c428c9f94548cb58b728e1ae2eca395b13b43c9196352cc1)
(br 146
(k 8 30 0x638ae84894731c31d651272b44195f0b2a76bf82bab2a8e4b94f44c9493126e0a9982a3a964cc116a38f2196a4847c3a8cf3124cc9394f2964894628ad8852cad6144ccd111529627c5088912e4a4b994528e4cc6706090e26663a1e18215a4389f1062dc658ab2522964b9ae10f1aecd8d122a284a99b14f419cdb0891464cc6394516a174c28790a32662243d8b509225c4d8ad15652c638a524428ca128e4f4224ae8ce1426d8b3a525d85192726620ca58d70d24a49e8db14e5f8e5)
(br 143
(k 1 0 0x0)
(br 101
(k 8 26 0x504c12764dca48a490136e03a8a95b0c14f4204a90f227ac084093b2822b43591203ab289e872ba88aae214948d5d093aeaa8856a3227e4dd9d14103e86b2f236d272449e8b31ae5c45051922a18e1ac438db27a988518a92ec918e50a32820fa9891527a2a4c10ad0b32ce809792c623c728d70ca1023e89217631c438db22658c9e8e51e4454988a911e1ca2a5195456113128222e8a96f1b658c5d9852ce394ae893a9e46455d3721ec489b915226a289984cd674c4528b72a25248c8db1521529e845d334045f854c9144c4f45b89b22444c9999d2f62ccc298713f3044f499a2e54c5d8e51b635d2721e1763042a49f1125bc3390f48d6b0108408bf1f43f9710b2514989520d42e8490d72d444a522462668a91725243cd1)
(k 7 22 0x12307f2026d8750d623c4d88922625c7289389f31c225190493442961aca39562844b89f096174918bb2b62dc157404a322a27c21cbb1614f452cab08745c8794e27a45c418938d643c8c92335c54c479375ac4045748094727653d611334dcaf9672325bc9197144c53c48d37514c10a09472324f45589f0a34cc9898229c358205534fc67843a1e182b7860a8a394948bb0f2598bf))))))
(br 148
(k 8 25 0x2862c64fc63a021ec5f94b1562ccb70b71270c72dcb512a28c3c99627a8b84f45ba024cca58ce16e32c750c7494514928a28bf2965b9012da25c8b95a13f2dc830ad0af95a644b4946254a593d16a8d84954b02d53d10e5843c8ad07f32d5346c5f93312e6b84fd431166745cd612661aea28a9a364c4a0a460b71425188728231c338790f632c928b391257ca59172ec2c2b29891760ba408790a746c694550a0976b685f9321b4175450189010da1f4438892a25484c8c22045087b2da2cc248548992dcd70545430252dc8d83d2a42845d2821542ed452da1b483047ca19320fe4b8b313629c5d87b2be2fca88a935c9f96a2368a81165d8a32844ca4a2e4db0b2902688e5)
(br 178
(br 141
(br 93
(k 7 19 0xb38a4a1e47c4954b09b5d426c2ea7a1422dc8916b21c1ae29c7b2923c96f0c1097294cb10f45c14a538cb2e2304a5abe0a328447c912666d84c4c395328e48d7514252c8a87927632ca291927a43c6095213d32c8f8b894e6e53f)
(k 8 26 0x4a82046d8fe2ac449272466b93b1232a6a3835c7f11eb185aafe0fe2dc8b0c204ca6248cd724e5fc8f88b2761ec608ab2965485a94e28e3a847cd712e45ccf95b2865fc304ab08f32c99a7a1b651c6096714e21d5f27e27a25c52c0ec970f645cae8a929c3a86096e878538b731614e2dcc2896164a18670ea51828e4893d1525a8489122844086114e1d4878871464d89f88b8b3a46988b727a13235835ca94cc5383f8b21231fccb1562e45197e09e946d088f96e32cb582e89535c1fcbf0bf294654db172123304a10a924eb081aaa20992a423cbf27aa388b8cb14636c9713d4941325492241836c7518927a4c460a1e2fc4546d8d62a43f88f8bf51c43d3324e0fe4f49887558cc7))
(br 101
(k 7 22 0x1171170c74cca0963286b58a994a194408ae88f28a9185ac9509523c51a1e1494cca293146459c879176a448cb70a928645551091a9e4655710f4f44ccaba760a54ccab2262ae56cb19231a22dca795113d4c4998a0aba36c729531612469f8ba859a7a9d90f49c54c5184f4c72ec6b91317e36d25)
(k 8 28 0x5049885c45c9892d636c9d95d51447c5750f684808d130a504b091905bade988e5123312b38a09315442c24c4a3172394bf95312e504af9472d2544558c72c65bc9da92a18b3a2a1472a6b094b1522d4638db17e394b190f4cc23c598879028b8a28e5152574ad88b15631c4b98914e4545054f2325449d93d55c2dc8fa261612e653cc117636cad94118e28c3b8b913644c5f91f2a293844c26c912925a4c395f2b621c8798e33c5384593211e598478b752c27cab13d19c31c9394b1662e45597e171276488b514a1e42ad7f16e48c3f8a715334427a6394251843ca398e2cc898a11a24cca58992c213331c8f1ec4181c9492e2224224c72de5d844cc723e53ca58bb17e28cdb0b78a154cae87b2c26b89d8b59310ce5194b27a18ea394901caa623cd730525)))
(br 160
(k 8 28 0x31c49c5750114619d371235bc6b86b90e13f304b317128e5588a96f52c9d8ba9854cc6d8404b74f48b85d43e8438ce6248c8a30246b38aa8ab5228e898bab7a6b42de8ab2a15d1f44f94f27e5bdb50d74f45d5b109545c29c3ab0a1234541555d5c4c1202b0893aa227a5bc33ada0ea0752cc538ab13620c1fca30d748d1523e44c2551713223244893a0226ea896d1372ec5f95a2322ec9d93d2ea2668b861d3d47ca9860a622326d8aba46a1848c28c35a2a54c5d8d72d2609c92a22d48fa8a05aac650c5192245c4189909396144c5f96d1b64ec30e939335ad010b191331c9bb5218e9e94508922e4cd150b5a4e2dc9e94322e5d84095322e36ca19ae132b88489334642ec809452c2176b5a461ae48c5688908150c8a96b07d2ec5b571304cb11f24e5c8e5)
(br 146
(k 7 21 0x438439022643a92313b2625156f2d210ea8ace574c78b70a2ace56c60951055c732445591b18ea184fa2a19e9d84fb0a26443cb728c2dc729722860cb2f64097331ca78b71ca8988d9a21ca13ea996751c2e44c9b628e3043387b1061ccbd96916a2ec458e524646c48d4915136c6890f2242ae27ca31762ce8d8751725bc72983157344448b728e9b8ae8a3302454598831161a428d4914e2dc6d8991a248cbf)
(k 8 28 0x1452ba5d4b18b50b3a2a9f8bf1152965d4a34c4454db2a22e49d985059c81182af89511656ca58a1b1e2249f96b1432fc2b5511062dcb18af8891825bc5b9672962d53b07f2865d8d713b51d1b0b591931e575372be51d570892a2b68514baa6287858d750a3184458309221ca5682ce51da126e30a3628a1532c6c6aea608b0957236e494b1a226e4c4b7a02099102304728d1634a58ad04d4ddb50b715d3044599530abc8328c1296344b39014fc46c890c11d453c55c524c11ae23665851976394b7a6e344a595d2b68a8a28e52e428a2a644982404ae95b17e3956d0b0a368ca4628a898989a12ea50c9b9192460d4898a5855a865ac5d99d2324044497f2ea5455d0c15b4a38d109936d1f)))))))
(br 148
(br 114
(k 1 0 0x0)
(br 99
(br 58
(k 7 21 0x136a194d24a4f4d988f0de15a658274cb34459d1316615a1bc408ae13e2865684b09219c8b93f08d1bc8d8d10f64046d0ab11326c9b8cb0a11fc598a32022868f8a6ade2024a8369a219a9f96e14344c939172be4fc999312e61e4449250ee1ecad893a3e32c8a85ca362ecdb)
(br 40
(k 6 24 0x5a6d92726e4fc4a8b199f24c4d892aca1b6b093e2863496e2ac2b8bf2be4cc5985484f895152409251666586589216e32d4d09b0bf32cbb0b71962351b)
(br 52
(k 7 19 0x2fc17e0cd7d4045d9961b60fe274408a10e63896e1764686d14d3342dc6589308e1cc2c85519a234350998cb2ec498812d416e808921010b21b45a88b156508ba1a144c9988d1132ac8f8770b75342a56111e2862dc659361023188996610e8d93109f2fc32c559271764fc584bf2b28095a0572dcd1)
(k 8 25 0x2ae196a98631561524987b1575cc5984915715c32caf98732aa188095f17e2e4458b30ae16827d57286655a10951142744687908a2ac508cb126928af8a29572fe4042a4712ca0541a8490ae408db28c28c2dc6d8970d62fc4985b9424f8b514332c5d054a2626c0fe409720814948f2621ec2dca12020d4248b31b450d3306bd13262224cb0da57c8f82344b8db2de595b13b271436cafaae2cac491f15f4fc584c4a021562491750d631590b728611750c4cc36d4327c71143124a984e85508226c4790116e2cc2e8b9142b08a991a40854d4316a22aaa16ea685497617e8d8448378b72844a89b0cd15550cc091b0c249c55ca1ada19a9691505f234929021433348d8da143204184a32e42264494324a514a69610e22ce584c89515543c85588b11e26c7f0896144b86112a33c5d901174ad))))
(br 102
(br 93
(k 3 6 0xa68ad2361e4928db)
(br 146
(k 4 11 0x34446a864f4a6937236ab94b2661324ccd7)
(k 8 31 0x264569021025f8650e647c5a88d0d233c5389b0ad24c9f0991962b5310cb17e29c9386911a0344195712e1244292a22c2b4610a95342865694d45c04c93132ca6a7e22cad1e429a8ba3611b26256aaa17e534d70ad54409f0ba4091f0ee22c2dd4113629d3f27a2d45484910a554678d70c25348d9122ae2c25497d27a2148d917282534b908b95a50c4688312a29c5c8a32841cc8d87f15252c9989d0b08b92fc3b8890b1a865545b906254548350920aea688728c508a588fa365382b85ba36124548d216e24e4195604920427c4389529a1fcbf06a146498b70952144485d32c2dcb534427e5ec368872e653c3991b0ce52cad8aba2622c8f93224c32c9b11b34451820c8123647cb794b22e59c65820c814fc0f4970a24c428cd111f19c6ba8612a2e4a91424cc2dc458b1a36538ab8938b7a3626ca889f14e2a4d714624cb5028d31264aa8cb1422365a917534db)))
(br 70
(k 6 26 0x13e24c3387b0ad4fca92022dc2a856aa65a43885b1121242b4a111e31a688a18da17e4c82e4d155c2dc408ad11b1545d94606b9528d8b314655c6893a25c67925)
(br 93
(k 6 24 0x348492844493346c9289713e24a4e94d0f21141d4850951525384e94632a80851972146599b61122a4ad1170952a45192532c4fca18db2fc224cf)
(k 8 25 0x1430db1712962fc809ae0fe4d8ab0ad24c5985999e4c81b665a6649c5c51b13d4fc890c09ae9286794217e5c85b89f8ab93e409a21b122a4cc599a20cf55d250ee29c9387915a13249ccb1361145088917236ca691b17e5182f828a5ba366b93310e2ac2289f14e2b44d85b9662244984fc36d1b0db1cc9911b23c2fd170ce1ec4983f93e0ce558b332c5344046d88f1361f4428b314e27cbf1264fc8b08910e0e621c268652024c88f15615c1cc44a2e2cc538a12d46888d8d717e5144d84516a5349990111b2ac5984fd1b26456855d3f29a0fe5f89f9662541029993d35c2dc5f8a746c5a8898bf1665699617e46ca589b08a4cc4ccd71562cc8b1a429c5f8890f624c5688715646c5b8d128c5c95208996e2ac4049e88714e36d170f216a534a78852c259845ca949c2dc8312a20244c4993308a1e4538a3156b191b079132568808ba049a864c92735ccb1724945085599e4b875))))))
(br 82
(br 178
(br 114
(k 1 0 0x0)
(br 99
(k 8 30 0x8728cb785f3161d4c1a1ea188fa762548095517e126a384ed5d61c4957b13b44c5eca69534f423e5bac624ab089291327a93847943202555570a397e58ca993b21e1432c65d946224ab9271420bf18354d310814f450a3e2ba51c938bb26c28cb746c286928a12022440ea8d8b74c44955936c11ea189b45c49c5b91f4fc204899435045548b82fd172cea185196625c6796f28249c8993f4cc0c212a2cc51922131245191311c4bb13a14635898b12292aa848902151524892b217ea082ed174f45586d8ea12a68814d1727c5d49886b10e1d4558db0ada7a5255549c45ca193b2ce4f5130bb10e144408894944c48993d404cb)
(k 8 27 0xf6404bf1060e2c188721e27c7f058cdb0d64ec4f8d12ba5f922286a99570a912221cb088f23236c4a89f2ba2fccb0ea196539411492ba264a0919236254ab0cb1b65fd250878a332ca38b717e574538752cc2a49285a9b62fc3f88c96146c5b8a32ba4e8658988988fe548952ae574a59591424f42750f0ea2a62ad011015041cd1923e27d170a313a2cc559160a72ac4e92e15224a2dcd12e434245c5388b46c2a4cb14d2541885d27e0cb25446c7f5241cc5113a0424c53d0511c44c5891512244c451c9993b23e8d85146432c0c4b94941c46dab250432d0118928428cab0752dcbb0b30bb32c28c9114e55cad87f29613221e2ec8c9512269287f2744b88f0cb2ac5c8a9a7e584cf)))
(br 166
(br 114
(k 1 0 0x0)
(br 99
(br 90
(k 5 13 0xd1196196a89812a6614a49411422dc46d470d127c1fc8f)
(k 8 29 0x2ba23647c9f88e36c4b92726617458549152604255311374043a9430a927c4cc7309391b11b5ec5492247c389890a2564399136342fc879510c4851872ba85da82584268bca32282a993f15d31a55cb793f282c18932443a858da12764fd672b21226d854a02282899960308ee5688b9962ea8988d1c51c4a38db0f25642884aa02146478a905146c505812242c24c4cf97f2ce5a4b195127e6591f24e504a391b4f45241e4b0aba55ca893330a36c9e9590e2605250ad0b2508989191464f4388392925d423c4487319644c59952112a08ab2dc5d4a48751120e4a09720892c68d95913e1228f865a2e44c5fc9ea4a27a809a22ba175095245514648b9b10f25841e8daa4e4cc9e8b1942634c08b0a920fe988ae9312a29289e8bf10e44c519a21a25c89216e2625d8910bb23243ccb0cb24c678ae912286a382695d202224ad0912263a8489674942b5410890bf69c490d12e52d))
(k 8 35 0x7311b25a624b993108d8d253c9f9812b24f4a9919524248548e650438810e9896f2664fd1b0a2564a094f1666d97622c5085a9a207350c9f0bb49429c1528f9765b83f91e1524c8518bb2ac2dc2851b2e44c4ab9332e64fc5089112a2644988b17e4942fc5d95311f574c6a3629c32cb30989a24f4248a723e214458b32ac2fc8f0cb27c3590607332c1762fccb13655ca92823442ed631321a25a8b30852e42a48f0b51724489f2fe22d1708f854a8629c4d93346c9b89f0a923c4c8b305da9255a8e05f32c5b850a360e2448b91563a81cccb0bb1a25194b27e1aca3a020892ec5a95113e2cd0f0ab1764b8aa8bb27e25c559632021fc8785997222c4c99e1372fcad)))
(k 8 33 0x639470a318118e5bd0f2e62fe1e892a9627aaa843cb551c43d1709f2fcae9a20a23c8971552ea524969231461fca91561525d82ccc49372e644c91952464929475844ec27c5da5a47c6d9232dc43c990bb12e25a5b8892a21768f8cf24a418e50892b406598e2d49b88b45d3324647d011250aba4a6393f1ca5544c91724650865848824cbf2d61c4ab84530a54cac84892a59ccb27a28c28d1f31c45d3f065976598850bf0fe2245a91e22c13a5d4c727a5741e8a71662143995716a2b44793e0bf20247cab98e274428b311e29c5d9b60a21d41fcab2dc6145d8ab0ee074ba96116a4fc5994922e5c8519272964fcbf96b0fe22c4496316e26217e45c9f880ab22549e8898ea6588996e0cb45c5598513a4ed1923e638830bf27c11e57c8f98e29c518b31066d8639724085d85f96ea386388fa26508658912ae4c89391314627ccf1caa091b)))
(br 84
(br 172
(k 7 24 0x2662cc28c898a710f2cc2ccab12350cc116a16a38887a3e0c1655370cb2fc468608a35349917631ca885f84c94612e6590f09913f54c5599a35c5d95118e394b706593213a409912f2224639512b42ca3043050f0c14b412a9688a3343884e94b22a5b94714748c35cb194b19a4ec8c90f50c4fd3704d22a2759513d5347288a95a2349918e2ed61099137102668e51361326b8a71662d409a4c8cb2fc264ad18e2ecbe8d216e508d1)
(br 68
(k 4 9 0xdb27e4f4938669a22845c4518ad084808e5)
(br 76
(k 7 23 0xbf0db28e184da91f2aa43c4c47127e8d85a931136398b09314f435ccd14928e27d371312ac8b8e51fc2fc5592219435c28ccb0832fc3083095a39415ccd1232442dc7329c254398d710e0d426879146166428b50b52c2668650e2244728479b64980fe5b85186929c4b98224643ccb0f2194468bf06096626c6d8cb18452cab08f2b501)
(k 8 25 0xba868a362ea51c488cf9331848791706731ca789f16698831cb74642449889a2362a85388b2a2568e504897e1b6638b31421854508b1a409a5f8d121428a3f86d97e31c568691562cd430550730d4638950f235c348bc90a634338538b30aa35c311312b41ae36d3129619c2625691b10a36ca8ae214436cb71755944d05697e31c598c2284729761ae3346385b91e23e8d9131564cc8b826a322b4930b905997663848cbb13e53c338ab11e5f8cd302344508420aa1ae1763996546c4f88f8a8a4e664209653022848786bace524a79132dc23e46da14c53d09f8bb2fc2dcd11ae19501))))
(br 76
(br 114
(k 1 0 0x0)
(br 103
(k 5 16 0x2024c41cd4111e1c42e85b0ce1fc44c9713e1465588b2d492961)
(br 102
(k 7 26 0x8f89724e274504b91312861cc29a6da3e26c9f0ce51c9990f040996568931161721cc3a8592ce47cb894326689898a4a28420cd709993f19628c499b65a828cb715327a9f94d11624c5085725436ca7156126204a18b945c102658930ce52c5192528e35c55a6e27e47caf90f46c2748b855a861168d94724a5f88d850c59ccb2624553f26e51c4fcbf1ae2845393e2acc1)
(br 141
(k 5 18 0x6342dd7128e4f45088f21e26c498c1172574558ad0c21d4538a3)
(k 8 27 0x13308f2cc8fab221c36c970b72243387f1360e6498a2a9a196a186b9561262dc558b3296a99371161165f8ab93e21e5183587309104e891505530fa2929391923e4cc2a651a020e6479471262968789993f2de13c5a8850ce35c9395912651c13d0f5345bc9e8a09464b8398a38c252c47c9d17e44c8a8399594049ea8a5981d4731fc2fc899561ae27eb797f09559c2e84990e14d2ccb529e0732cd1f14644c5584891e04f22a9f94b24e47c6b89312a23c5597e4dc318890fe4586b9130d724cb893f296282204b308f21c8785589d22a594808999434f429d3713d5348f97f5642cc534935ac404a689f14e32ca18ab2fd17304514938711222acb095d26e05113d10e879661d44485194e2444d8712622ac9985b0db32c3f859a4ea9a4a0a298225c478e643c3f83991613e559370734944d8a310236ca108b16e56829c2144b92309e946a091326621e939172cc5596317e6087715a36cb9)))))
(br 70
(k 8 28 0x1cc6d91f0ca4dc3499a25c23e0d66885f12e5b86893656c49513171464c70b735c6784189f2fc0753444f99a53813eb89a225c5d8892ac28463892142478688f21765990111b286488122b898e254ad18d1a25d466a2e18e2844aa8a0ab99a28d1b0e627c8b84928a2cc568ab11e4043c8972140d127c8d90f0b229c5d82c90a6688f0921e4558b312e2448b85d9172b45097206f1721a491b1a5e4246c6947362ba8db082144c096527a25428cd111e2dcac901112a48e5)
(br 114
(k 1 0 0x0)
(br 101
(k 7 21 0x27c4f51709e89e2c69389712626c3987d0c212727449d7f24449c5d31c22e49c9d2caaa8aa9512e25949892d27a224b51170c72665544ea264645b8ea24e4188b9ae0ab17e2ccb58a349c56893a622262d49693f2ae99893ade465011270a32d5231270b5274db0969272b4239332c6584989230ab9129f8831ae36ccd)
(k 8 32 0x1560da22cb30b65145b94717f2a613c2e98b2be19cb592728e2dc4a88319a9f89316114e4f49715727e5148c95f24e4dc5589f8ce47c5387d126518bfa864cc24e8bac6608584c11515c4a38286598932c6609465c8a1051c4e9662ac9baae47c3b88f0ab58cb58b72d450c5994719a56c5ed132d661c9f8771361822dc3045c5434b426e608b52e65bcad8a122c9e93f16645c2dd2728eab8a19672be4fc3b919142b1828d6115a4fd310c14cc15d61c47afe8f98e15a22a4dc8991f2461469994b14b2e49e89f9062c69384f8ab51c28d6b0d5ae25fcb33042ccb72fc4f499917063a862248a9232b49888b97e49d5505693726257c8b93f17e1468f88f31d0109726650c5b9ae16e6d8cf)))))))))
(br 128
(br 131
(k 1 0 0x0)
(br 135
(k 8 27 0x52413a5342747d2c4a884ea5a5d44285d16a15cb288113511aac88911723c3a8989326584b4428992744794a16aa9840829a58996a292d33c16a24553157264bd17d3445685e85e9712ea52cb2a86266a695910a26a4e8b713322c2a4969a214b2a5170a19965a8b3a8a638a594d12629cac8564b311627c5184ca9e2b2658b398e47c5bc688b515a214549832ea5644ba864786396e24e4b4428bb1122a4a599931a5a4ba9452745a4ba8d224e26a4b43a8910fe1ac4c89327435c9514f2dc2444e887092518ac9662d45388b845ccb26625c5389d4d44d5191354b413c9514d47c2cd5307d0ca6b8b70b324c5a91e02a4a75248f25611723c8f85f2e64ad351232cc438bb22cb10990a32a45709a9175bc4c9230ae29c5b93d12328e50d530ca174524a3063ace8c8bb2f4c1)
(k 7 17 0xb52f428427aa4a6a57c2ae9ea3a2a4c11025149894114a4a45445a84791217a474c11131643e8b5a5a5149897905911e1f49684f16655caf9521561564495b1a25184c49ea6a3c88996126a9499617a5049693328a4c4948cf2be47c5f91d11345c9593f60c17e8e9471492f54b)))
(br 104
(br 114
(br 148
(k 8 28 0x3125982d82182f834a7e27cb30a6ab84da86116398a198e1fc1524186b12d29c599465b84099e13611e6787b0b72142dccd13a11e5383988518e9985b9712261ec4d8a31722e2428c713a59a4a2961c42cd252d42662d45494e14f2dca32261642c4cf0fa31d9f0b396e31c2149b0d22c429d2b1322664fc3787753c8984e8992cc1fc598c711e2d4afb322a49307f2868d82643f87311e4948d84d0d61661ac852dc2cc7508f16c3b87b0a929c408932be1529989b19e21c5188913a31c286408a92d4cb)
(k 8 34 0x91896a82254149534ad90f2c249c659354b49d96e4dc2c51b0791d455c8d9430e22e43d8850f24dc658911a419643d492562e48bad21465a83a98e1624689390200e6ca9329685888d534a59892824ecbaa924f44288122e53c89ae2196196ac8a6a6a5243a97d2e2234a0aa213a1663a86f2ba49c274b108a5342e8710f65f42c8791494d43f8cd09928c4485990a46c07f264b919a0eaa48612dc12226c4f9435bc658cd2b22245c8851a455d3709d2d4264a10a31721ec658851225255104294e3349a8cf0d22842c4891962748d961122184248478912643c90209b1665a49da82524c71370b32746391a9288b80e499081564448790d29291324646c5349a8b512a1f454a926089284c94f0b3196284e0a4a4b4ad8494b327416e9293b1424f49695d2b634955504c592b26e1e4448a92365f4a88c74542a42345c97529a264b313530565))
(br 172
(k 8 33 0xb917131ca996a4c4544790115a4368694942d45899614e166b7982052a4a0646093d2d452cc727450c52cc14d4294a90a92342629d96e13a1722793d10a5a4990599824949e8a914b29cc089d19e234528b15840949672de57c3c9354ec6094d22e48d2d55c1148794d2fa594d294f2464f4b09351521e460a7e252b195d2ea2c29892528621e63853483a5a3498108f8c70d64c49d93ea898d14151c2c55510f4ac21e65865a562c49b94d10f28c948aaa0e2569294329e99887a96234cd)
(br 102
(br 135
(k 3 3 0x17946c2a535)
(br 148
(k 8 34 0x6349995b1962644387b22e1bcc78b126e26ca784c91657c6356f30e41c6346715326ad28bdb3255c23699a2a20eb48998fe17e55d4b17b2d24cd4d08111247c428b731c26a988b4973282654b296d2b65449d8a74548990711b27a96854cabade454bd93312648c2f93b14e1352e64f5272fc63d5f05f9465a43fae218754cb8a9eaa88d9421460d644c592e4831711512c68d95327e52d43098ac26744a8a113a2ae2243589513a518659521465f8b48ab2644dc7309b2e43d88f8b0a6a59ca987322eaa84c91f22e6c49a9550aa946b09530d648cb998913f58cc6a0e12d2dc8512725a5a89f832a4e624b19312e6a6851896aa21a45389aa0e26432c3127e2e454a663321322ae5843f0aacf96f36a5544097331258c5a8851424c4a8ae219624eb098e18b2a240a864f8ab8994ac4ad25)
(br 160
(k 8 25 0x125182c49121cc4e8912622ac5a448c305270ce45cb89472960ceb4851a4a24a3048b454555812644c52b15557449d510994fc4c49b94d0d24ad331332622c4aa9470c145cc09511125348faf231c5c9430ab1ad1224085714e4ac58d690992c4a88ca93a29a29c891430d629cad96f2964f427d2525645c9f92714347cb914351c26444979102244a392b196338bc98e968156ab89b92732c459812da4c95d2a2196448c729a50c5c8ea0b9304929552e231ca5860a7e1ec1d4b730250d35)
(k 8 25 0x36c5b8832ae2a29387f1561721c9070cb17946c8d14d0a955cb10c152c46ca6a7e1513525ecd88c717e5e4d29432ba585352beb882c493952cc8b18b10e647ca796f29627ca393f1272ac990a89272c6a69c53625d4b089d29629a9a8bc9712649f8c74b409896226a5b93f49cbeaa22656912d196554ce8932ea4c43988b0a21ecc0885286264b89072fa9585884c4589356a49f94f27aa68968c10a226495b7229ab4a6616917246cb129624428999132928225512d22742ca2a1a41d411f1228d9332c244c2e50718932c2e479544544210b94942a6a890e4ac2495d22e9a8693324544c90208d4c49a98911224a5c98133229abc844d3524ab090728622a9f94b27a5c565))))
(br 99
(br 135
(k 6 19 0x8f1662dc276449821e4294b923613e3484a95219e969150439461f4988951422d48d87514a22c1acb31962a25b89e95233c26d154742e48d)
(br 138
(k 7 20 0x16722616a304248a122614b4a49547455423cc11962aea3865922a086097e0c23886590a10230450946182ba89491315621c4e8910ab949474c11264484745189119eab94b17e2cc4e8a10ea2c84f8a3902929310752aab4816e8e9264dc4e8ab46c524a9)
(k 8 30 0x11d17e5f44d9790b909697248854d8925a2e4b08b33042ad1b49c1124b5270c2584c6a9a26a4e88508913e5a8968b914413e5c91d1221229a94a0574d496aba05fa968eae23122e46911d19e1724f8f211b10a5c91a2ba9884a846c912e416e8d98226a0e628d1d10e33c4909d594474512ea09397e1ec4d87712622c6787f0e6558b31722dca50ab19c1125193e23613e608b31e44741851b13e5a84b5270b52954d0c123a5cc3a89694b46c6908913549c8d0b51829f84f4b394b4d492a6625a4f44b5415744f52b5242ea6586926229a3f824c448852765542aca316a528791b9234b889d46c60952051d41292969551821d4c4a4e1525741a4448b90f246c468a949c3045596e2bab892b29a2ce96a6a14b4d5431495944b44f8bf236574988792964cd255a40ba29a9688d474b087127a5a43a88722624e9985494615527c9d09f2145857124a4ad29)))
(br 180
(k 7 27 0x4394712a18111b52ca71664ac49c9f11b32c52cab17e44caea6a608b128212755c998aaa365244ad2513e8a92913313528e5745a86746ca093f41c0f25a94624a4a52d10a17113e5895217aa682e4750f2224b28a92524e82e90f264468a5)
(br 96
(br 84
(k 4 7 0x11b24e27c4546921e29d1d)
(br 135
(k 6 26 0x1320f24792d2ea59c4584d2a25e4508a30cab08612cc44827c6b0ea5c87f0599728f92b0990969164d4988990ca2156122e53859c8127aa988fa361325bccb05f26249c959432de20c146b799612554cb32f45249d)
(br 149
(k 2 3 0x2928e931)
(br 196
(k 8 32 0x17a26e156254c895b0522fca794b2ca58ca888da622369d88d8bf1e4a18b35251d0a4a3634851aea23a24c9f0815e45c85fd1d18d131524d58b58b76545988ea76166bd851aca45ca985197a1574dd232268a8abaea2ae4f9322e258d5d23e11b52cab9831662a2a19130a348c418ababe53c8f8a4a2e5d4a98a5a82594aea7a2142c2598524ab2b622ca88b929e47d1d15159448c9d9964c4a997549c46c44ca491b29e939511494ec4757d11b5c44756528647c98979172a3814651d492e25845095d604b789d23e5e424c2e4bf26e5ccab88327aa8a6a27a4d54d)
(k 8 26 0x12217c4e8b310e1461fc9f23a4c869504504bd26e4942f40bf59c5856f0fa5ac8386328c2c291b5e29659973474419172764943425f8b71962c2599532ca4952715724e23c9f15719f32c505614fc5bc93af2a497d03c91d49c5fa8e1631072fc9e8b19966dc665a916144c9b8b3504cd98d23a4943c97d4cc08e887126194c6872166999952ca705612642c8bd0d222c27d2511d1e4a3a62126171474ab28e4ec9b92d29a47c4e814622cab122408408bf1221453513a2542058b13f07f57ca9947052654be92612608f0fe29c8947428947052b8879053a3a0ab474938d65f46929a05b946c594b16313d1acb787d25a62c4a8a3276b38c0a862e4a683aaba274995242e45447523a6048ab720722dc2ac694a48a4b1a4ca3a5f49a855aa29888a80e653a3a2dc474a30d251c29c991171d423c9106b2ad4923e5e84c4911471065245444a8b72c296a6a654be9155e51b)))))
(br 166
(k 1 0 0x0)
(br 66
(k 4 10 0x20e38a9994b24e28d2915250c5c91b)
(k 8 37 0x16e8e88e92b27a1e4a59632f20ce09207315622c6799920e24a922243f88b8e227a29c678b32c63c8a8ae28e92512527c46cb113d43c95b128a82928ea522525453b14951c58ca88f22a2588be8c4a525b4b2b4a1074ed7914b2d65e4b29632aecc894b1a4aca1b2629627a8d9711422ccbc8d222a23a9b84a43396b1268a94726e08da2ac4833a525f45d16227d4911d50caaade11d54495aea24a50cb904fa52548b79372f22e5810958b2a9292aba23a02dd290f236c92a3a2f5892a65c42f448aea5751b1152a53115724a11d0faab9461a465a8215343c9b99538a1a4b58a92f246c989292822de08b2242f4792521021fcae95326236d1b0791a46789d1528ab1225258898aea93828d292ea9f846d1d0bd494ab9070e22a4a09294cc252a889128e574b586930250cbc931292494a0a5a044a764aca79992824fc9992d13a5e42ea2a2ce5c9316744742e48b92d276a48bd10e2c4a5)))))))))
(br 140
(br 114
(br 96
(k 8 22 0xb28ab9121561252ac8f1351ac2acc709728c9f84d48f2264ac8716760c29d6b2be4085393307332d7913550c4acb71652cc316ab8acac22c2a28a29414948a8751415bc5642e8750ab59d371452dc0e4a088950c43d89264286a09630375dc4391326e4d42cc7548c55c51d350c9aa2505331334dc55d2314f4ac31d3f4742ac1d48746c1525395f2d61f44c91722647459d410a74fc4fd7913f2a625892a8e0faa18b72560ea132b295122a5981d4b348c27c478b31569997a16716625cbd17246c29c6f106564bb)
(br 92
(k 7 26 0xa310f04f0c24785113e129584790a3244c684291210e5998e1a43aa4a1bc52851932274558a719922e4b850c7312e21452a360db184ad0b72a4294349760caa522744498b12e27cb48ab25a4c8752da5f448951236564cd)
(k 8 30 0x5b827c5b87b0ee4ac4b8b309b0912cd4315a5e8a91060a3494a70a736c499321d4a88950b72943088513a25a23a10a948592ba45c244bd2a4ac8a9a82252959350548ae56848afa1292643487528e5045e8a526ab78a0a8a494294a1a6e26616e3984b19e26cae97d2d6294ac8b5a564dc4cd2522e22a4888711a4d49d0124b72a42dc6b17a12e518428a6266a883594e11e489021661d44889d28a1611224c97a17abe9252b23c996252514ae9472664b4a48659220a29a8af93a2951b15108f12229c959351665049295132c4f9561432f44e8a195a448518388925d80d65699627c208850fa1d44fca098d2d2574b590f28e48c5592b2dc8d8792fa5649a88d1122442c951176668c7)))
(br 135
(br 102
(k 7 20 0x11a2744489117619e0ee20c5d89b2dc274cb0a9194b38a9ae21961f499a5607d2752509b0d728a658a912e33c5da2e26a56962286494309332ce33c5d856a2e5c863d3508b93a5898216212d2c42b87b15a56ca71328d8304b91b42646e44f8a925645c3297d28a564c12542a4c7)
(br 186
(k 7 28 0xca12a2de47962599820b331c5ba3a46c304b914e1326584c8b124417236b0235c3984c90a1165d84ca2a574604b78c727e2645b8d725654ca494522a22a276538c71252dcaf8599ae12e8b88ba861b46587310a2e5592ba4085d8d2234264a5024a168bfafa31d59146608690e21e43096930a66447d890b16843695d25a224c895111a2e44893a11712a5dae22862b43d8ac9962e43696523a204cf)
(br 99
(k 6 16 0xa523a24a51417c204873043489291a151294cb11d2543e8b75642e49113b09d18258c9da864d48f94645445d5d16122c28cbd)
(br 103
(k 4 10 0x15a50c274cb1172543e8bd0da4544587b)
(br 92
(k 4 10 0xa68929330854fc5da3a2a42a5353045889d)
(br 96
(br 179
(k 7 20 0xa7146117204ca92d2d25345ea6a47c448d71472ec14e4388f46c28c990a31ac1522148a89729c22cb31764981464c9332ae5f4a704c8ca534a89662ed5905d90e4e8998932de33e13e4788b2ae28a409661ae5d828ac1ab22644391f13e35c9d0890ba8d8a28a908f5bc2ccbb12b634bd08f236a88ac99512b4cc98a2a588254b315b28c448490ae4fc8f8bb15129d1d)
(k 8 21 0x390dcaa62bea4854a2e09888a45c4fb1a175612861024b995264154cb08f53442ab20fe5e8b1a362ec29e4cca993b30627e8f9310c197a1852511f1914d49992525c24422c974ac2ed170af9175649d5142a49591f28635c4898908f0ca4b8929760c245c9d15965455c23d4d122275834b455ca694319151462d2d24a11eb08a6b062f42e97d5a417a0429a9522ec6952546c564999832762b2958a992b0c25fcad8992a258525159625152c42041765bc4b58b32a54c665a51325f59107a589150bd5944e98110a3a82deac88523d1d))
(k 6 22 0xac845c92861306152469962dc8a8a50fa22c5649d2c42747506f54c8e8c19171162244a9252f45647b1592141465489159c494870bd0d7274ad)))))))
(br 138
(br 99
(k 5 20 0x51827c8f28e2f499a8260860b361dc5991b13618265860a5619ec68bb0d24a446971)
(br 102
(k 6 15 0x4ac3884a5614c4993125f43a95107d5044891b0309451129492b2a251caf89f122234929b62ec36ca794115727c2666da3635c36d8508b196958b89412de28c8d9334945c48d8d71964e8b88cb2acb1)
(k 8 25 0x1672cc958d717e1528d83783981cd252cc569621ae3a8bd0bf46ccb0519624485f85ea4a3e86d8f62624284a4cb5942c48b094a362ccab8acaa25386d8d717a5b856a8216109f264658ad17d30a21d414fc205490a24b4505ad1490b369cc18ba2c6ca8658b323c54d3b0bf1472cc7515332a928c19454ac1474cc2386b17e24443875332a98a32625585db120e69b82c2a38912fe55c990ea4dc5daca46c5fc658990d6039a7ebe851a464dca489bac22acd09892c45256508154c5b8a0a8e176262a388716e4ec918a9a6e49429d7f08f46c2b46b1ab2366b8518b34fd67099a8e58d1313f18354d2b2f4c10d712b12b2ec28ea9aae5bcb18970b30a382d25a585573062fcb5ab24dd3f342256c486130435d7119e28213259996256b285391a46c9d)))
(br 160
(k 1 0 0x0)
(br 167
(k 1 0 0x0)
(br 99
(k 6 27 0x34617e4ed431434d43b847b16276bf894ae224aab84897a17aae97318b2e66595b0a54dc57d4d17507f2b49b18d4fc2b4c123e0a94cc529291264947d46c2148b13e4ac8e917)
(br 76
(k 7 29 0x5b8ad0fe0ec5c9b662436895302236b085741da36b889f2b22ae0e632c5191b1725882c4a30fe25c958590ae2b44e92211b2c48b0da254514458e260432d314fc5852513f45c2b236cb10db46c5c8914cc57445d4d06a2743084e8b12a4ca8a31721b4c49826688114a52428cbd0bd5945991d)
(br 92
(k 6 20 0x7529c2d69a91724a304a1a5a66844ccd2e64acab8cf24a9985888a19a36896a922a44a42a4a72348e8a517a23c408b3)
(br 146
(k 5 22 0x9f2565d9852de25a4b9492664d4b123a234408bf8bb2f4948bf91e0b146d4502ecc146ca313a214528b3)
(br 141
(br 82
(k 4 8 0x58836ca925a2f5330d722c428a7)
(br 96
(k 7 21 0x5d94e4cc17647c4796f59cad8912f4a185390614ec185196e26655829cbd32c5dcb198b13a5bc8f84a91e50c658ab51c2c4d704185da3e588cb1ae1764389308325421cad2a43222cea396260c6b84a90e408a986144a9471262a44885ea765385f59c47d6319635d650274574a726667c5492a1629d8ab4d46b97e0512ae2c5353424ccaf8ab072174cd)
(k 8 29 0x9a85896e2ac2dc538673121c45697a2ba3697515f32c2c5490b18a72ecaf9471ae99828d3f1374cc41899a8621c3351f0ad35c28cbd0bb1c42ec7b0890a92ecb707d17529c7f10a6d88f02349489d584568d70e223c4280da9a26c4397b1b62dc4cd230b15ac2ed712a42625389111e26c498d21b42e87517a574bf05d4589236449b943136594238732ba2743c89a9965ac448850ea3345e8299225d92a162162594308710730ae6d92d2ec334bf0da1624e8468920569525d8f262414e5888d1a42e8668ea0bb2e226ca917a94858912214194a311e45881)))
(k 7 22 0xae288830ab4cca19692ae25c518890422ae1c869342286c085d262544b88db2b219613e32d6328e26632d2b09f4a4304d707f0e66d8671331c429c970771165d9710a3266584ad06f0fa45c9d0a914e28a4a45d9462ae4596e32a29a146b08db15a32d5d50cb1)))))))))))
(br 148
(br 92
(br 114
(k 7 27 0x4fc4fa866d8770fe21ca987306524c5148313f4ac2b51311746c5493329e29c296568a913e48c5897a17a4b85891b2be1d49989f15a55863966152236929570fe29c4b9462d429c568690b117c4b91b1664fcbb0871b6194958ad27e1bc11ca32660c24e8378ba20c5489709b2dc5994f14e2ec5046911b2ac850b71360d2428ab16213e08d4309b1fc36c9d0db2b45a8710cd46c5bca316623c99)
(k 8 26 0x5354105f9712b62ac5baa211aa28b12f220c161274b793f1561b44d97613a5089745c1845094e14e47c4d8a317e2ac5b9812a25488b90225a204b546c28c9f13213223e1fca708a1dc36c9f8bf12e1fcad0812a2838568b220e5a8498db4cca788d88995a8b8604ad31214e969170b253ca914122e9382b455428cc724654c6da665052d0b56b4b884529e29c5a42293245c5093e15a2665fcaa91711a28493a6a53c428b51325054d0c709936d2501d48115620d1b22e18e5089f2823699a15a26c226a88479b6638970b528c5388d1562dca089f1328e822e569271352ec9f86d334cf1662665e92b))
(br 84
(br 114
(k 7 25 0x1021961325b93350c4f89989910e25c3b89b22e22ca68a73342057b0a78a722e255612663e80fe4097a479690bd27e1f44288910e24c5b89913e1bc4a94623655cab08109532c438ab11e22c8e8a20bd0bd36c7110e5a8591332cc14e2b44c9963343e91a0e206e4d428915166184cb22e3346911b0bd50cb103799646c3e96115a16a9f8b113e28cbb)
(br 102
(k 7 24 0x8a96e55458444d270f62741025199659d4f12626c4fd2d26a16228c9894e102a194b0834cc32ca79560a74fcbf14512d4d447d631568d89696a1968b82d58732a54c2088923e25ca791711629c8a92709902323e8da622621e46d89d12e1a88d83523e3484c8b2284ad0ad1961624cc65a362342042b8ab1266045391b26446c6706da36398938cb25c2d4a7ae222e46c83a2a6b82248d89d2b44994d31c164a88a11964c52b)
(br 76
(k 3 3 0x15a2fc1cd31)
(br 99
(k 7 18 0x1b61762f44d95a15a8b85aa5a5644cc9315130e5a44696108145cac94d47447c4486e1b615a45c8114c32c5d8a126e2c6498732262cc6f056a361966d9131768a84791f0db2b244c4e92d32c7d1431b65b8498bb2862ac5e94629a03893ab095132c5a8b727c32d2b)
(k 8 27 0xbd1fc710cb2c49f8ca92d0de544a994910719f1ae9a95315657c508db4cc2fcb88f647c2fc99899ade57ca59531262c29f8498de2341b65888d2fa4fca2a9a0f650a2e1230de624b110736c61d510db35c598a14544cc8d86f17e2d4a68ab10e36c5e88b24647c4fa620cb58432d151875449694e5d812a6589f97e5d8b321417e21c5a846801a2a1c43d95117a8d91f1425d89d13e568970b123c16a1565e8bf29226a968ad10e26c5991f16916a1bc4992d20ec38db2ec459462621334c428a084518a28925887b2e22b48f8c48ad1ae58465a622c28e8850d74541a4a146c5e976bc81b65cc5e97656c568d746c2eccb15627d2703786912a0fcb985116a6592310e44ca5927032cb12ed5712e2fc5088b17aa7846c36cd72fc958b31264086d92314609fa9e524c49622b45389310a2cc29c48cb52545185197a262bca2a23a5852d28616a5248fa9a1b64091307d2fcb7)))))
(br 114
(k 7 21 0x13a09b50d1726e27c8987f11e28c8a95a50422cbd0a34cc22c2accd26422cb30abace13ea18a311e15a1164789713a59827cb322624c4189d146c78b38e20959325994309728ca89370b359c2cd1509d50459c9a8e20922744688114616c4487f26e4799e0773342b4bd4cd250bd24a11ca708f14626cb504187507f2044e88b334538b514623c5996e15f3351b)
(br 89
(k 4 12 0x2b227c9394125a6588bb1231e568310cb274498db)
(br 102
(k 7 20 0x5a0b228c678cb0ad20449a7e2565d84fa664d4c48cca9a52c5cc2b53326a6245d94b13553489893171495171352ae2be8ba4e20e25a65953282264a69251415fd6109aaf2a182eccb13f17d1b01532dc815049faae4ac8f89fa0e1992ed1714150c32d3311f27e4cc6ba365341ae3b8a11964543e88124e26c9996a29c4fc658b717650c5197f0a747c9989f2569a816ecc82d534b0a9e2a246c4e94d32a4d4a791f494db)
(k 8 27 0x254498fe5aa0e4d44fc65a660932d436d451162f4c795345c57c9f89e17c3785a94608b1ae6da3e13a568b705e9251574ac9686593a36c8d97620419e2b28b94111736c1754f1172fc45ccb2361565e9761b651a0e1262d42d52510653cd79670f20bf17a5d8db1c436d9d2624584f8249b62fc8d96e0951f4988bf2461bc4591b14228c6d89f2821945b8cf9612745aa7e1464784c52b16e4c8438951162f42fcdb156568998cb1851508385da2e1432924fc3797941c5b88b2c24ccdb14d55436ca30791d51b11e20c4c8ad19e5144fade22a0b72ec9b85f13629ca79b62b28b93526623c4ca960bd2ec9f84b44f94f27e839b616a5591f26a2dc5389919e23c9706b9b61968d9612f22044788b0ea20c2dc9f16153ca691711b2b42ed331324d527))))))
(br 176
(br 80
(k 7 28 0x504639353046b87909943c488a913114726a3c9270ea31c4d97a18e46c428a532260ca58bd3426346b94d18d474549155a4262998c75643043c8a921e50c9295914a2345b8ad18e5d8b4a260b314e2ecbd0598c717a608ea44cac885102234a319e36c5886d9351826689d12522a7281e51b18e2dc9288519a1246d96522aa8907)
(br 172
(k 7 37 0x2292316645c4a89fa1e195454c293b022a4fa7ee289f996674d293d2ea65434822aa62ac5d88799a5045057d04fd7f28e654558ad1ae2ed15594a5857d3f22e146a793b28652c6b88f1cd3114948c8985051721e4ec5193d19a4cca4a4a4dcc106931c5c84c9ca1caa284b4266a09a508a52443d5f2fa5b496995454524c722648c9b8b9304c28e528a4945d04c51729e8a94b2ae524728b720e50c928ad2ca5d4bc8db474a688d12d4d452981)
(br 52
(k 8 28 0x32c6b96721e57c4c8aea8a28aa582c48b8b32a5150a95d4968a5a661525f88b89aabaa694111527a52c93a3a1412fc9e8b322a44cc730422a152a697128227a9a89f1162ac22c27a9a9152f44f8b30b15c4a091d21e6086096e9888da5a36c639761271ae5fcc58cb16e2ec9f8a797f312598c70a5afeb385ea7a0ba3e8b3a3a17a45d950174d72043286b17a26624c5691e31c9f09726e23c99454b696926a2fca1a9209e9694c4bc95d2362043c91345ca690a03a9332c4b317e44c5a53509f2649d1721255a4cd)
(br 36
(k 8 36 0x1172a428e39445d1d1ae4fc08b2cc5d9530bb35c9e93318e654728af93d475150caa4e53c9f9372662ec6b9632ea4e8728d70742cc9e91d45ca1a9222aa2872af25b5412fa23ab49350f223a8d88ea1e27a194a29152a44c4638e52d252428a9a6083a9721470993945c8c72465f4ae893a6a66cc68d726646c878791411728e982214c4a4a05ba92265411625344751b1665542c50f24636c528e526a968548db25a1f44c93f10244c9291518e1327299a16253c9693324a4fc6d88118e455510991314d4aa8bb11a2948e89d22a2f4cc9511ca52565)
(br 28
(k 8 33 0x5e8cb2a426a8d90f0cb0f20e628c998bd2ba0c51b0b148c4f965041a3643c810792b4a905197a638ae8bd4942e98211b2a4a50bd47429c85282085474e511507282fa2a28cc10c12c4a59452ba2b45fa8235c6783f97a0e5266608a92362b46b9550f2594a6aa62624744fa5a10e87853c27d31504a395720e5149e8791525545690f25a50c5294d2369f8db2640bd574939a135a17eb29a52da5f4c497515d5145694d24a3946b91d1252e49a9822625e52d2a21328788d9760929824098e15454b7208e98928a2aca99252ba3726394f282988851321c42e8b9304468a51414b48a94d1cab486393a1652f46b95523a55cb894d14e1729a84c9ca1354c52514124acc9430bd46c2a8c693523a6848a863af2b48bcaa223a4a89aa1e1843e88d0c117a4546397641c162bc8a70ee2546388d0c236c7295a2745283995248949)
(br 20
(k 7 28 0x48a2a1175c45b93502a4d72f42f4cb13d4d4a68ab1661742dc8a9321674d44594d26615cc194b2ea8785888127c2c45d97e6082768d9830ca2ac2b96525a549752be4949991512a668bc8ea17629a5491a1462364d49399a6d86085897653c4f9472ea57c9990f25a455690cd5042f4c74c4204b914a08d88d94e43c4a91345c5b8ad13e1acab94b18e2ec288b91662f4c124e544bc8db47416633a9218932ce5)
(br 12
(k 8 37 0x11512745c1892a4b128e5f42a91d08a93242853d1726628c5589128e2dd671795749188eaca27ecc84191b29aa98650b29022e89f24e0a92c42ea6a0b1254939650621569a976152468588992b42a4db09f860a6a2aca924a1352c49698322a3c86533445d410a931d310b32e429e92935115474e5049c72a2a4dc8b93b2466c4e494d24a5d49684509a184a193f2664c89d1ae154b296d26aa48027a1aa2a5985b27645c9884d26e4b466b121fd412362749f98d04aa2a4c4b1141494454c2947246654cc98d3021140e9332ba4948791b5e4b297d11753443d35304305511b633c5d8c712d2e4468ea146b48a5)
(br 180
(k 6 31 0x1672ec4f454a1e9a93715636ca796215cba95f11b4744293319a264a0a622e44e83a94131ca688e9ca031395490994b45048da2a0f24d48d0cd22a4b455895084529a1)
(br 196
(k 7 24 0xbd1170b19152c42a55129a52c54ca595126a53cbd13d22aa29821526d8514a915f21e8d99912a5948a99a22ea0a625744e88a88794f22aa89812823a85498e2e410f18e609661522e4a293b29655caa9070ba43c5d91345c6d9352a296846c8793d2ae52c9398231ca894f2f236d1d12722a72855d2722e6b4be94d2da574b196729e2ba918bd2764dccc8d728631c6549e9a14749aa920f2928a5)
(br 164
(k 5 23 0x132ba88b15a2543e8d72862cc638812ca274d89372465b49f93326a5748a92d)
(br 220
(k 6 31 0x98a2e4d43b826a334ae97d09a6a4049832665c4a0a622e4c1204ba8184d09829693d1355444e8a09b60f25d8b317a1726384ca2a22a7288d14a2828e8a9)
(k 8 36 0xc22f4c11b609399a46cc194b2ea57c6daf24b47910a21e3345582468d96249c2f545122114830820bf4d44d4bd15a254ae89110acc98d06050f2c4cf92729645d7d11b5441968b91b2a6244938588cd17e2b443ca71224190221e334570b157c5c5751b621e46da10304b146d951174b4468538a217a4b46d8b329e45c992a44d45498e4cc36d414c40ea939720ea4f4e502ec5f45895f17635c3789328e3528b8b321e608db0a2234d09332a45c579282495312a239463a2a29412d45c17e43ca913257c14532cc145c96a3652c48cdb10a18216f2c487a364b44a99a5044d4b34c4638b927e3954d021e334ba893a2abc8bb1a346c3593b2de4cc0498d282988b93047292511a294a8aca0264e50991d491943664c097131a1e48d90f25a4d4289825948a9511b65e51d))))))))))))
(br 96
(br 152
(br 141
(br 94
(k 7 21 0x478d7494998b50ba5a42ca53492893abaa49355f428d6b0bb48c5b8278b129a4d45b97132222c950ab15335d4b1250e42e2a29152ba594b493208f5acc3b1229224657c7d1155fc57d5d16e54c9f94e2921624088326a162b4a2e1691568b8c72ba54c5a53f4f42ba9a86916a52c5b95f1324f51f0a31332c429c7310e1966b96513d0965d86593d2962c4291a30cb5bd2318e1025585d91f2dca9)
(k 8 28 0x16204b5715e4a896b23e2dd0f135574188730cb2ec5a4b5a3a23a2924caca176a98b3a661025685889910e6b9522762e8de95d0fa3a85fcd70a712723c5d9532be25c9e8ad095474cb0d722c1ccab0bb2fc6443103aad2286bc88e11d204b50488ad14229c87a6a6d4c4933286674c197722a4b46454527a12a9d8a4abe5f4a98ba1452ba9a96916752565024ca74741fd8f05fb1e659321712c4cd13516b524548990bf54c658ab27a5f54d45c28c22a8e88b9524984991611d2fc998b51420e4359561028f8bca9a2dcc7))
(br 161
(k 6 28 0x12312322ea29c910e214669bb35a4f4c193f256194a5848c5f56f31e4eca396211e9a96629a23cb71492ec35ea29521254d4c701ed4927660c9f9022f49a93d22e8e8baab287873156504a9937)
(k 8 27 0xa485a459a2e4756b2825449a95d16e2fca5843ccb23e4748a893a6a6388a94b08131d590534b12568793f23a2ec539521595349912b05188a91e5e9232be5344ad2717e52c63ad65a453463a6a505450b105356f43cb892327647ca591e31c9f9414b445c9a94d1415e4cd0454958bb0732f4a68bf5ac4f8c70ae1fc9199619452d35102a9831c8e85f1ae23c5f8b723e564b497311652c35c8ea6649c9aad648d3704c99a24e589560bd0a797a26a598b3aca654b895b23e35d6f0a89672f5453060b595f2b6b79628b8c09455350f2822ac9b9530a321e5140754129631c9b88bafa8a828aa4962968454811625f8a48c747431c4cd5332a2ac5d5173325a4a896529a2969a93756452c8f93b28e48c3989f14629aa29332ba072a993714149c9910f33525)))
(br 114
(k 7 20 0x117292ab94d2a65149b859a4623a998a6a4e27e5352b2f219652c439172be29c2cc52c5594723c65851daf49c8a94553c29ea5aae15f49c830834ec2cca3ab6166958a314548c28c659234dc24c4098e92853d4b2a232c5d95d2c654c8b93326e48d43)
(br 161
(k 2 2 0x99957)
(br 154
(k 5 16 0xb496f29219a5c86949435d57162938bfa2e51449d3f2e25642c907)
(br 92
(k 4 12 0x4dd492a64aca388349c5589317641c49d17)
(k 8 29 0x1892d227a2fc23a45ccb0de2dc5091f26e2de5e94f1062ec6b9124ac31d6b0c71a432d5d12b2c44c92349cac93f20e1122b254c5c48117a35ca7851d3323a08b29d1706390229d3716b35c31c6f15348c4dc6b8b12dd491270519594745594724e6399d10648ca793344c50aae0b129e12d52caf94f28e2b2918b9a4e4cc6ba925441c8a1226ab9452cc2cc59c659732b6474b78ab26e29c3780f091a925b8392c625c4494f142ab93317145c99096aae53d3f0a996f29e4f49d96355c5252714f4fc25d1708131c49cbb1574cc6baf20d222e27a1a4bfa4e52c54cbb08131d490bd5e4a88a1117226448638e2063afec28a13aa244d48752e22ec3911735c49c9949435c52d170c72a644c9e9172fa5e8ab2ba5c4c495f27e3129b893a465149985ac39264b1b3226622e2ec9face4ec28d370bd1ac5089e9ae03abc88b94b49427d2d41d151911175e44745a53f2f245ca99452ba2649692349d4d))))))
(br 86
(k 6 23 0x48cbb2445b92d10229c4baf24acc48ab10f56446c9911b5c4a085d8aa04ca36668c21a45e8aca2a236334538bd21e5188f)
(br 102
(k 7 25 0x2dc731364dc9394f28635d3503791f0912d54d0fe4fca7854a664d4db13f27c2dc811564544fd2b2b226a9282ac6ba3627caca2e14e3c89f8712ea51cb594f26657c96824c3b9371cc2495326610f2a4a710e1d45d85945c3f857c9f8e651ca787f36c60c8113e07f54d5911b2ac9585353513293821e54ae249436c87a2e4cc4fa2a65843c9995d2ea624468750ba5f4732864d493ad227e57541)
(k 8 34 0x1435349687f2b64ecbe94724658c5193310249c2e9964949b8ab116236146039936878ca91523ca38a32a249c43996a488b26e2ac8b97a286389530bd0e29f8659495a422a658a687910e22cbd0ba2ac990cb36c4f86250f4ac22e5251515250cbc96f04897a2d4a993f1b647c1663c91515224ea499614696865a6ea2865a6a1335344682d2460d405d1460b450afa5c44b96a45428ca92d65e91f11f36c47c2f4a91941fc48ca935c1bd170a90ca45d351168d848854a9a5a49f92b12a45c45892236559760cb1764549f86511a20ca912336c4f9351022cc458928ea28c4b96e0e60922652527e1549b9751022ad410b1827a1e27c5993527e4dccb28636d5908f1322dc5984c9525349a96b2862acbf))))))))))⟩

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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1.H4 := by
  intro c p hlo hhi hc hr hb hs h3 h16
  have h1 : 111 ≤ p := hlo
  have h2 : p ≤ 111 := hhi
  have hp : p = 110 + 1 := by omega
  subst hp
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact one_case (by decide) closedAll.1 (fact_or (redAt hr) (redAt (p := 100) (hq (101, 0) (by decide)))) (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt hb) (blueAt (p := 118) (hq (119, 1) (by decide)))) (blueAt (p := 116) (hq (117, 1) (by decide)))) (blueAt (p := 112) (hq (113, 1) (by decide)))) (blueAt (p := 130) (hq (131, 1) (by decide)))) (blueAt (p := 106) (hq (107, 1) (by decide)))) (blueAt (p := 136) (hq (137, 1) (by decide)))) hs h3 h16
  · exact one_case (by decide) closedAll.2 (fact_or (fact_or (redAt hr) (redAt (p := 115) (hq (116, 0) (by decide)))) (redAt (p := 133) (hq (134, 0) (by decide)))) (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt hb) (blueAt (p := 118) (hq (119, 1) (by decide)))) (blueAt (p := 116) (hq (117, 1) (by decide)))) (blueAt (p := 112) (hq (113, 1) (by decide)))) (blueAt (p := 130) (hq (131, 1) (by decide)))) (blueAt (p := 106) (hq (107, 1) (by decide)))) (blueAt (p := 136) (hq (137, 1) (by decide)))) (blueAt (p := 100) (hq (101, 1) (by decide)))) hs h3 h16

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1_H4

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1.H4 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1_H4.result
