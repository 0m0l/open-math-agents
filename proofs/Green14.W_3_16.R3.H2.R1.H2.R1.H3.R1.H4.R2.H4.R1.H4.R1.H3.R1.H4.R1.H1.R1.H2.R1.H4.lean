import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R2.H4.R1.H4.R1.H3.R1.H4.R1.H1.R1.H2.R1.H4`: the innermost unequal reflection pair
is p = 111, the pairs inside p are folded, and the colouring extends one of 5 listed group(s) of fixed cells.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
The reflection step (`foldM`) reverses every lane.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H4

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
    ClosedState 111 238 ((Nat.lor (Nat.lor (Nat.shiftLeft 1 110) (Nat.shiftLeft 1 112)) (Nat.shiftLeft 1 135)), (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 127) (Nat.shiftLeft 1 118)) (Nat.shiftLeft 1 116)) (Nat.shiftLeft 1 133)) (Nat.shiftLeft 1 139)) (Nat.shiftLeft 1 136)) (Nat.shiftLeft 1 142))) ∧
    ClosedState 111 238 ((Nat.lor (Nat.lor (Nat.shiftLeft 1 110) (Nat.shiftLeft 1 112)) (Nat.shiftLeft 1 117)), (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 127) (Nat.shiftLeft 1 118)) (Nat.shiftLeft 1 116)) (Nat.shiftLeft 1 135))) ∧
    ClosedState 111 238 ((Nat.lor (Nat.lor (Nat.shiftLeft 1 110) (Nat.shiftLeft 1 112)) (Nat.shiftLeft 1 129)), (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 127) (Nat.shiftLeft 1 118)) (Nat.shiftLeft 1 116)) (Nat.shiftLeft 1 135)) (Nat.shiftLeft 1 117))) ∧
    ClosedState 111 238 ((Nat.lor (Nat.lor (Nat.shiftLeft 1 110) (Nat.shiftLeft 1 112)) (Nat.shiftLeft 1 132)), (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 127) (Nat.shiftLeft 1 118)) (Nat.shiftLeft 1 116)) (Nat.shiftLeft 1 135)) (Nat.shiftLeft 1 117)) (Nat.shiftLeft 1 129))) ∧
    ClosedState 111 238 ((Nat.lor (Nat.lor (Nat.shiftLeft 1 110) (Nat.shiftLeft 1 112)) (Nat.shiftLeft 1 105)), (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 127) (Nat.shiftLeft 1 118)) (Nat.shiftLeft 1 116)) (Nat.shiftLeft 1 135)) (Nat.shiftLeft 1 117)) (Nat.shiftLeft 1 129)) (Nat.shiftLeft 1 132))) :=
⟨(br 151
(br 113
(k 1 0 0x0)
(br 128
(br 93
(br 134
(br 154
(k 7 23 0x514b70cb2924f8372f6292d49312960b71ac5d0395d4274490bca8ad2957024879584c1b7a0352a5990d15645e4512aa2f2524b89312562c809240889186b0953142534ac87f3242f2b09432965d44b54917a324ab9590a213aa695523c28a2949113a388d5)
(br 132
(k 8 28 0x2dc6585b8ee2266a86514623c27ca19732964e8a726e49c33c870cb1bc33c8d0a294d2e6528a12441949b14535c618b993f2e256c4b873266734468611aa4dc1c49f3126283b97533416eb988f2ca6485b98313e578b99750aa20c2788f37654c594294c285115c6a85b9061cca58af0855d4478bb89b14a3e88d08710a328379221135d5591423254d14d192284b589b2b24f86a98616e6297a0c628c1dd1b0ba5c52b1653441065e8a52966844e97318a07744ccb1ae2bc5ccb70c349c33aa6a6629a2bd3731a948286b089130a5d4ca85d514509732a62a659cc7a663445e93708110a2e6a2995524584c297526e54cb9ab61462b6ca9892a69f850cbd2923345089d0ca4fc8f4b406f1065e485594c28a5a526742a9372a623c2e99504390a28c2e8cf11e54d4514928a4cc4e95313e2042a92b2524dcb7153624a9)
(br 106
(k 1 0 0x0)
(br 72
(k 6 14 0x29ccd1a22f4619790b214a4e852b3229aba8478794b4214478552a41a2a28a914e5346b8c313a2b26694617a534c5)
(br 102
(k 6 15 0x2b2294449492045388f15e5d4368b119214a5245898919e206ac84291e08523ca105928c5657916928a154890a532477081206618d1)
(k 8 35 0x165052184aa82f52913f5942865b95e1748d8b0a92152caad206151494b1a10ad489f9453524ccb08a293f54ca18949555246145a545674caa5a2d2b88b085143c9a5106554898cf214b689b05a614ca9ad0af4a4c69522922e8510c20b7514d10b22f410a3c98a2c579032952cc84a4ca93f0f22745145d5a4d48a28a28555854918a2482d2b295b145524c78a1214a59a113a5c4caa620ba1275542157729215eab854aa64fc10a54ada144214a10af2c45245908514a328abb9210a2f5b105d1852d3321244dd3118ac4854ca28a292932ca519e30c1dc9498a2341e4b10c54ac274d117a1242c86d2625e471062903196b49852ae4c4b896138a6854d14510e614a69a92e2684c78c3332584aa9313123445e89d12d52458aea0a309f5348d8cb2a62dc50a8a5942e8628bd0ba1e449262634ba9293121c4c917328654c329692f24acba8d117358559))))))
(br 129
(br 103
(k 6 24 0xa28850872d46888d3125a40f29c92227e56869112272a88a119a2bc968a90a50d54d4811455241626aaf2089354711455bc64931)
(br 150
(k 6 15 0xb0a4e0a72054514a1524e85388f52421c294ad18c23c570a2b424b85e8524a52d22a4cb27c2a452b1e2c22a535047a4e9c8b698754c25cc795127254c328af11e4d537)
(br 102
(k 2 2 0x378ad)
(k 8 30 0xaf1bd354628508af5145e861312524d28811491860f23661865386a92e9a8af0e218647a72654272a2a9a2dac483cae214e408d127465c1aa32c5ea6abc9892929f8528534af9534e46a89b10621c529553125c46893a2c45eaea1a15248918f63427e0f24f95326e55d3510e4aca48309391242c97109baee5d4a19b32ce5bcb8a9a08a4488d3125b4ac8bd1a2a88628b15941861224f89b0fe2bc478409122c45ea6a0c243844ae2162b28da12b27531061a7208f1e4cc95727e25c419aa08f07930d3510625c564d121c1dc5d14e0aa5e84e4d52941e48131213a4e54909d634275312d44e46a8379a21b4274628a50b21b4bc93f2a2a288917a28a4090a0c326e2bd392ca2146588d1a22f4c48a51024c4ad027c44a6a1bc9d09630c3289b0fe174a99650e264824468a8a354588bd1122046494d2a2b489c827c9a93f2da55d392a25a56114a6249888117a5bc1964f9920c69b9531352b4a9))))
(br 104
(br 100
(k 4 7 0x9d51465885143234448bd)
(k 8 27 0x24e091342146b29332e64fc958690cb1bc525711522b50924e15a5252918616e20caf2aea298f05710a1772dc652aa55c23c6f12949c2dc54a8a0a31dc4783092e544810210e24485486588a6b4ba8b527415754d691694fcb0951272568379492452d149096354658cf2ae468a494315e2b4af9732ae20c619652564cc9f94b23654c899511aa5e8658b715a10a5a985312040a8a674c498f29216e9c96a2ce684c79892f2334ad594194ba8a9a9246cb0b2a15e48894b5a102468569652ea544a48212e25e4c48710925e84acaba8a4fc9498f2e22f4d55b420c1491dd2d15255cbd8891624ac9c96e2aa318428ca234618d519e244568ba0911aa215092da2d650ca9a7e5445695715e2c45eab21492d427c43922272968b999f2a4244af0baa922a4a99612ae092438359aa30c4093a05490e185390ba18c678b726e204ad1751022b45d52d0e22c4448d51a4354a98892f535))
(br 103
(k 6 20 0xa28b754c0f4ad2a44255b2ea15c118294a91ccaa826a3b8b72a4cb12e1c4214d529a10c13f3549f066234d98c910e26ca98ad1424a48d8b744c61883)
(br 94
(k 7 27 0xb25a89b8c2a92204aa94d1922255131a32cb791b10a16e0c6a3634a949511862bcb8ada32c4784288db12695851292244a4c7a4ea48ad13f1c45254d13f2528993726a9682a64791b214af8c514a30c4f8a6aca16e2785ba2626e9495b19659c46ca30852b427cc916f564a58949494fca8a120b54d4b49aa2a25a4648af236534568854c44d52b)
(k 8 37 0x899273543496914e4c428d49286658a2a120792266587f11a2045889caaa5a4a8967286534515095844256513514e62d2d10e0ca4b4b70a72143996f0d54a45a937059212514b79290a35249b8b7314618af1420ca2d4588899964784cd4525226a5288726e2c4968c3224286a293731e30c274af2e61c45188d142594b48a4a6228a8499214e23c6a9372ce1aa42aa60a494628a9f8ee29c508378a52145789a8a528a29c51447aaa5b85b8ca2121bb5252916e2729a83993527e18c4788316160ca1a8a12d5cd6f0b746c10a4f86313544c9d09ca6a4a58f32c5842dc32d3352427d3f14621c28a1945888d10eb096910a2491228a28a28ca593723621c4288f29255cb4929584c9047a92514b991307e16c509890d721423d3f54ca905188f2a40f22443b8af27d3519a3149b0b72b427c2922c240a8a534438832dc2e86290a55c668d52362b52b))))))
(br 102
(br 109
(k 8 21 0x989462a4b694518a21464895868a8a0ee988a98c30d22a4999451e420d991123324096e13a146a288932c9f8818cb94625cbd8339864ccca95e2725683993133c5bd091395841135ec219932de4cc618a32dc204a486908a3445493a2445dc6189b09b1fc3a891292292ba85d4c32e626c3b92e29251962284194114752b4204a48790d214c818830e61645185691e244508d1214584a485915226c5096511e2e64cd9732640c6195e0ad20425d3733c5b44195318616e848911421c44dca33144dc29549165584a69712eaa2a5a11e0f24cc8993b1625b8274795e4518c331216e554c48552ca2144a8a518a185490c29492264ac4a96e52cac8c34242aab496d2964ec275452f21848488518a244958d21222745891211e508a98b4a26678b983b9962dc2188f33e292c493107b4cc3894b12e2069b8cf1865784c4af3250d)
(k 8 36 0x910a7274c787114229441a065643c8770ce25a0771eca29731866595e0c66286592e11e9c89c90a26c4685090e1a28d896949272164344af14e26c32c8918a5b8c901a444ad21e43085d2b224450a1a32481057a1a3682043b8d14349ca12206214aa8af4c4272434b72545a86885b99656810a3c94912a5b8490c2164348890f60f2588670fe284648731862bc8186d2ce4e4cf05695e30c8d8869a24252b0c32064b4564cb0c323c409095344348194d11e1cc4e9531022b4648b527225495a7e0814342dc5d2ca5e484896a7221ac7889a6214a8193f19e26c4b45b95a21c1ecc912a2d4a904490d30c628a528a0c64b9670ee4fc4288693127e2c41c8b510a23c9b88716e5384395e2b468857a9a324224950b512a535091894e42bc53a562a4a3))
(br 90
(k 8 31 0x579861864ac3f8d120431840ac213e6284f8ae5542bc6196e25a30d291394dc15a9a93a4cc135264509863985b81593e15c9989d0e63d81948321428425a6195a5543e89698a1dc2b93706305e17c3e87b142254aa94912e4e88507915e418d140c2b49a92d0fa51c588328c60bc5b83689a4ecaa88114214240c9f1351c48f0d146c58414b30ca1a062b44783114513430c810ce9a821d034ac4d5510c35544e5571352dc3b8d127621494868a124c4d503d2365483b9ae4fc0772c46891e32e5b97a0a91ec6a94e13913208f0f2b08a62b42185685e24e9d9862c2b387b1374ac5b90925213540c568572b64cc5295e1dc428409522e65e8a727e344a30bd050d4726e4a4c34b4a299718a2b2358368fe1dc4a87313a2062585714a4cc5485e96e4ac9f8a715e3449b)
(br 87
(br 109
(br 103
(k 5 17 0x2720a51cced95721444842a1226ca889695a0a6548b3a522122a4d72562445b937)
(k 8 31 0x55ca8969212d29b714652c9c8aaa52b085b4b39772b24ecb294b585492564c4c98b385489a9926b8658ee6dc4d5932aa14698835d672f2594a69850ae9c895a5214a234988ad0461acb393529a244c29573564ba8a2525dcbd83b2625ac3d8a92be55c9596e1314e4b111e06b23cb39972ee25cc3065192534df9971125544883246b2f610ca596d1a24b42be324a5a6a29425d551a24e5330fe4ec9d17761c5888f06b30c98a061ab30ca89772ae52c32465c6737e518a92061964b89a9aec58a497a173266968d132a1334b4db8d74a44a8c911e554c593156c0990852447721210a2388d0e21d43f8570b38a54ccad93b1616e4c289125c294c914655ccb12a64c9589b1121925083c9292b25ecad93b19268856ca325adb8324d752c4248f04a87128cbd16208628c4b95711e14cdb96e0d661a1a0a5a062c45b9712565ac4b8a92f6cb93935630d37))
(br 94
(k 2 3 0x424518b7)
(br 103
(k 7 26 0x13714a26a2a429c434792942d8710d14dc1cc9b12aa2825aa20994d4c31031964888190d20c244514a92b412268886a06ac8568549969c810ea28ad26e214a902c2a28ca154428872a4ab95b0ae564c994b18a124388f210ca69752d26482a44b1924fc2a4648a725627c68889142314c188310a86a120868e61ecac9932aa534a594527227d7325634441a521521ac4da360ca50cb7)
(br 77
(k 1 1 0xb7)
(br 84
(k 7 24 0x7709cae61545689127e62d350a509f0a525c5393a099514259670c25a4469928195b06b1fc60c9987f0de11c139571ae2343b9060762d8b58a54a403e0ec3f8ee35cab95b1062984286b2dc29c8f10d27e8d99607929c4488d0fe1dc6b8e623649c3993111e1965b9622549b887)
(br 107
(k 4 10 0x8316e1272dca30e625c4a94b434a193f)
(br 150
(k 7 19 0x6896721a5248d88f10d09aa4e2141e42992e4f89c86f0c2214b58a320668858aae30ccb04ba061dc9391b1463d89aa6e02653554484ac215c32d432ae434949490974cc9f95b1b42c2938832920dc8d89763c30c9996e1354dcab94311e0d6b38b721c40ca7)
(k 8 29 0xa512e056499435732d65845699714e81886992234a5a8a09d5153909d4c41dc37a120f6a185dc7729665ca18a28de55c939a2077434b71062ae5185391e1cc2666894b11a28d291351391e484893a1a13a1ac5dccba06314b5835a960ec1ac7b05616c3fa8a24e9489c96e12e2989986f0fe0e4a327c1463ba3626a55c539590e6594a688f2365889390d0a28c952d2b1455c4c797b29a07f2f66886b16727c9b87316232c47a6a52411eb093129613e9b93b2aa344ac86889f65c58967145594a48aaa9a11e86a062f62720151ad034d46494d08705f1941c8c92b24f84ea621a29491b0cbace868ab839425ab12b2dc2dc9714e27214d13559c9d11e25d450974248689909d12e5b91b254c3))))))))
(br 170
(k 6 22 0x4fa721321053518a61895096986b985704e93e438489122928694620c3b86193613e5287b1611964d49b9530ae434438992b227c5287711e5393110a1525e8cf)
(br 168
(k 8 40 0x17730c5389b274c595722666ca693f26652c9d989584959692b25945494659cb696f0a48c5584a3a5a214a18514a34c417c49c7f22612ca68731130ea5b4c30652444185386e4e46289a8ad0964e4a68910e63147712d13a4b85714923ccb056a8a68a061025b81134b447931132324a192b06a13c5494625cac8d11314e442a069b884aa60968d89c9270ae20c6298d32a5d4b896f2ca5149993b2d259cb694310a224d512d2f41928192d33c2dcd7)
(k 8 37 0xab93a9a84e4a4a6a5644d8991a2a298d2d22929684b5455bc23d65135122132a29aa11e4a84e4a1082184568671752721e44c93a5389c92d1aa6249d92e6193f152818a528c3487710a2dc514cf12726617c9d9391b644cab96725256ca58731464fc30c2c52d29a19423c4b45249d27e534ab95f2965d4b12b2284a28619aa21a49ca287b29657c910a75b4a1a6a27252851ad225a1b8570d525c98885054a6a145584b28a54b424e4ea725346a95a33d0332c40c28426509024e819965485510e524508950e6214119710e215c4493e54c4d89f9092c2214cf10d2dc424d118605697110e9a83c98626c42a066846893a21ac385494aa291b11e28a9489aaea5642754d3242ca65ca196730a4fc9488d5144349919e5b4229710db194c49391894b4d7042a121c43a8951aa30cac93129a5d42a56926a5e89686193a2f2398a709d26c2752b12d624435691351b644c3ba6e0c34e4d509d324c5)))))))
(br 132
(br 103
(br 134
(br 93
(k 7 28 0x2dca99a11861d4258308ba5fccb9670a525c2e665895aa60ee9290225659cbaad628a6885099a0b751465952196ad82157325aac8a290e30e28adba3610a10a5b8c32ea4944187535c21c999aa0ee2cab68d518613a438972ea082cb91b51c2146a8cb28e9b85b5651964ac57a7e26e13e1cc5793a6480872756515e5c4ac94d19a65430ada1d4ba89f24a294cc85b9a610a29489186a48b28d71aa1f44489b1251c4ba85d15e3248d)
(k 8 28 0x9d13720e4d83b90a5bc26ccd10e1a6538812d651c3183188119a26634ca928e1ae538578710ba484a692924a2242793624a6485ad5326426c21cd32de51c4c8d65b86486310a52817359d592a4a28cd0da5349f91b13a4cc1365786d23621cc91cc1ec429a214d28a4ccb72ee62c2f857a765bc3185793659c3384c8e616e6b94720e324db0d324a24a54a262ca3343592910e29ca483a95e5e4ad93311a16e3683f28e2644d8811a2274830ae8a5152578d328e5bc319131064f814caf0e62a4418a711a46c3351325c09b20c4dc972dc468538b72642dd130d614a3989f09b41cc50264998ee1a4b596f2a43a8710fa2045b9b7346534ae86b18a0acae65743487536e68c538b72bc970a960c5089f10644c31996252618d5))
(br 109
(k 7 22 0x1dc1428992d07f54c9d9572565b8ab93632c494c90b51942d4730a914a30e292484bc8d1192a28ca1962b8ccab61ae0ee4c8712ba26c9d1222b6ab82d4730d657448aa226654c6ba5213a958292a98a65b95e1252d45793e0e626c4488d1962444e86884c8ee1944489b19675c9720c334928a51366285a82785b2dc3384d8e60e66286b88618c65a0e142204238a928e17c468910e60ceb390713e26cd3)
(br 104
(k 7 22 0x11309da56584ad9490b54dc514af20e46c468a293aa9859da1292998578ba2b6524aba8e1492d4838ad294514cb1450652caa99131531122944b9aa54856c830a3a5aa99330ea5e4b29510a54ad830c284e9aa20c51d652361c4bb0bb514909572761ec54caf09d29444c9b9965255d0ba9452da2444f8a52caa99333244ac9b9472ae4ec2e94919641cc3)
(k 8 25 0x15b0b53062042ec41a4a354594838c62b24c8ad4ac3994d25a32c14d2d54916e56cc199d2523149d95d0c32bc60ccb02b5250f64099718a32d2d48413d332e60bb565130a293725a44c9994d2b64f94915e2dcd309f93e44cc916f29225cbc96d30a4dc6989d3342ed4704294756c4f8b714a25a15e46cb68a72ba525730122dccb20e4dcc183f88744c32c5b93730644c4f89714e3189ba5624a10a529362b63d829457a926989492d15134d210528d34949f96a10a32c699aa0650d6a492525260c69937153484439475146748d8b51025e48389c9ad31a6745289916aa48948a493721421c2ec6493640864a0e1765ba4a256214a493f2666b41a6a2b8a6556d12520e4ec578ad27234ca4aba0a665892a2619634cd50f4a9))))
(br 98
(br 117
(k 4 4 0x1452f441d6505789757529)
(br 109
(k 7 25 0xb55845184286b0b751ca895d2ee2346195b0b72d4b382b92e28a83ada149594948b54ac9d85a92210a2644a9492de4ec25c9d2ce1a437875192234619512b6ab84a49b07728c4c885192234d71450d7494669071cc4a49091320e32809e66933434948650e644ccb09918527494895076244ae90d28428e25c770e641c6592b0655bc9095b266528bd)
(br 102
(k 6 25 0x524a98691821fc4487312a2849b93b27e55c41d5b12e61433a1a3b83b932234434c30928a496e15c328c15949995b16a1dc468da19690939)
(br 96
(k 5 12 0x43427c449762340c68692112a4284f8d22ca9585189b1065784a93255c9d82656b12a15c8d89d0ea29ccb)
(br 93
(k 8 24 0x13354c9596707e10ea395d2366144895b1aa4849b93f1655244b851ca48832dca5085234648b98a332c3986a826896b065192b16e4dc5394b1920fe5084f0d213a5789998332c16ec78a32929084cccb1942dc9fa261224d93e0b994b28e9489bae21cd5d050a4a25237aca14226e5bad228e8d82494a5d452ca39372da634ca8a52ea2cac49712868685cd0d2ba4dd491491aa5b4a891b1862e8650b711226c2152b1421243993715327e5c45d17352420d1b0b7614328a55144a48686f09b16e5191b0ca648a89293565cc9f85d14a494a28652922252105f1065ac6b87314e28c6484f9331dccb19119151c2c95316e284d48a2b0a10a448650893545d5494b4bd)
(k 7 28 0x16e1224f94620caf0d71cc899530c621c2dc0fe868868a324a1c4a1867296959490c96ac0d6868362ca2528692525a46ca487910e55cb70951925e4ab8910ca544430ba25caf086a520baa294325a4944da4213e3182f30c2249f89129409f2bc3794621c318730fe54c770c32f435c6186519220c3187713e538124b75bc13e14c2524b50d24e5ed8327225c8d95e64cb984b0cb1cc419132a618c5eab609f1ae324a995e99947))))))
(br 93
(br 79
(br 148
(k 7 22 0xfa17a449850bd32cd515f182428a38ea5444b5390cb2b6a5825a169aa5853708513332c388a30bd5749c94a10d5949b15b0d14cca58a318632d3f15348452cb295f4ac2dc6595e0cb434698bd0853449584f284534b094b1aa2a6b28b3a7e4acb51652f65aca585eaa615e958b5a7e684595331336e4a3a4a053594438b724e4dca398f14619689886b56344c908f0ee2dc4b93328e4b545)
(br 153
(k 7 21 0x449133043058305365c538a48c61f4304d32b218218c53a7e1025081944b95929650ccb11214c51863272524a506b0c64d95316a032a1a659592a229cdc855272214a39533243069696f2b25445945ba8a4e45a9752a62343a9a21cc494bd9752da59ca99b931e564a894512521a28ca19130d69693935453417c39a8a26cbd)
(k 8 26 0x32c5e84d9923549f96125617a3249395d1962dc3a897112292d28a493ab28a99251dc324429422a63553926e33a4dcb68811655145b85a16e6754d0b5959594649832420a44887726e0b4514a11965ec9cb561655258f137196112a9868b3a1a2ac8c5b1e1a2648969595944844b46599f09e5b4c9877434af98b17a24e699371d6cb8a194d584494d5aa22869f8aea7221a59d49039a924849baeead8ba85b93750c12530c51aa2a49930b754c3485bb0632c9c94552c1dc25c519272beac9a10d11ac60d8f0be324508c1086a4e478cb1364dc5ba260d116d1a28689d33a4e52d2a24dc2f54d086acaa49bb14d5844b4cb96a1a65282ceb286b0ae6897914e5844354d2a234cd505b4b3a1a584d1376a28a188515358430c9b19734c3c8619469286094d167514a89392c25758308714612728cb0951142524d111e3b8a992d10e9f863d8331654c479611a289a8e16e274658d30c31e4388871821ccaf)))
(br 97
(k 8 22 0x25d2d1424dc93a8e3542243294e5646b88693f04daa629c28cad09b4fc2148924ea38204afae6478949ae10e5781e4851aa30451886a7e2b44fd4312d4dd59021d7351cd4889524434ce844a5a35c578a3a922e97a02c90a2842091b14635547684106538439ae434d49492de1744e871342958429472ca3346a96e14e648215670a9a925ec8691e2b25789b9922a68d8a39790ba1d45787f0e221c9b8a319a25c6492d2dc106428b73542921da4e68850c9293f2a62049597a5cc869a116e614968c948417a2eaa4961544b99130ca1aa5250d025d0d1924e4438d52145393f0e23042c2a48ea35c89aca0973545957515a968a896a4ad8f)
(br 55
(br 104
(k 6 15 0x5e8cb10246cb994725214250cb70b71362529394615217a1dc973542b4578ca10e698524d99212725457b14664c3292915f1dc6991e0a12dd13046d955248992913a6ac435651aa5cc75)
(br 94
(k 8 21 0x14720c12e94a264dd831462be8d8ae92d50c24a94aca26c44ca891b0cca285ed5128a46d21167066324ac98f56c514d98c8a865652b033286295491512869f864894ab22dcc797529234ca39430eeb984b8891ae2dcb298f0760363b8ad4cc62c9f88729250ca28a189e0ec3291b1aa56c7584384f286418a89ae21a21a2154729256cac8a51062dc938d74cc2244d8a310e524758851cc35cd318c50ca29293766a4a390d0af1dcc99491270c6698b3ae61671aea89731465dc868a54ac54425d674fd6b)
(k 8 22 0x16513a4e4ac8a4a8a4b466cc91aa292438ada522949b8a296e12559431ead84da8e9695d29a2666584792d0d718c508a309e29c658ee28e9b8d30a72ea20c1f95912e494508cb11ea18608cb10e23c5ba8a29a0c6b29951460c118c7708133443860aea13a3a99b28a152528a117332d4902e9524a4438431a64dca68832bd0d08f13714325c6ba1a292698a4a725145b92915eb5896842ae64dc4d93f0ee26e524a312934cca9452ea9084085954d14d2dcb98af2ea2b6969252d62cea2a1a29a9b8b9a8e4e5830908d31963249c84518f1949f95226c6a8ad29aa88698af10650ca48a131e4352b)))
(br 67
(br 148
(k 7 18 0xad9a10bd20c908b505712d20cd10bd0d115d372c251429d2b12b2a65ad4b0575cc6485babe23634c388d115a20caf042b6e3242f55f0bd20ca283991b2bd650c904294e2a6478d496e10a86832a7e3545697a92847841a1a584b389728e5cc6b84b1a24e513)
(br 188
(k 6 14 0x292354bd21a5cc3245eb1e2b42e6869514845956116529a5cd3f272292a285b8810ca2d4a29a217a2143449d0ee2e6538651a62a4dd8830bd1524484bac22b547)
(k 8 28 0xa397a5844b55929a64c1d4c6a421a451da127251456cb09530ba514528b75242b48514952c6486b8d517a4846108510d6149096160c2244b5a1344354354d121a294a29831924e8a188f13a4fc2b4a52bc59cb09432ee4fc8d94b092aa63542f54d1611b74fd2d2720a920c5794934435c7156c61c9b594152478a714a35413cb734c958b299d11a244ba96d1921943988f2b657436e23c25c652f468aa61464e8c1a6e0775256115314e69854a3637a51466ca93549c8a48d32a62052119d242a68468731a62746495e1125682f4a1b0a28c958b52cac7aa225a14a4fca397a2b49c8d144c3422950d2d659c5b8ad10d3548d945031a8e214a19130661cc2a4d754c46cbda4228ac183b9432264e49095d2ce60cd11474fc54d5f15e4ad73)))
(k 8 26 0x2ca1dc688ad152a98eb0a749c5086896d544908b699618f031545b715115154d691532245ed9d0d22a6b2879047ad23b8d7a360ccbd161161544a9b060530c6a985e8eeb98758771ae4e49091b28a4948697328cc98a992121a1fcc79a60775346984f19657cbd8dba4a89858418d7302f46309e3b8a91aac79432968697107728c17abdafe21a68945031ae66b85494e316a98ad1360b63443599714657c56973286c98b692e9984d965292274549cb4ac2a25e87725a5944e8a51534344cca90494acaf0d7031a56a996d27210ca38d78972da57ca6ae66ac35cd331e153535131254dc2daa98831aa594a69732c2274a28d34b463c899464cc59428c4d8ae0bd5344d8bfa9635cca8d54ccae8a6b420d65749290629a578a9ab22a69b8b09854b45956b0d551d0d0d326644ccb0b9a8a5344b53748529)))))
(br 117
(k 2 2 0x4493f)
(br 102
(k 6 24 0x2dcdb33616e16e6d9531a22252d0a52a4bc8a4a9a1964a8c915a0aa929752b24e5332364dc478b514734c95921)
(br 97
(k 8 23 0xa69aa514ba925305a526e09692515a5e96113e608c649c9c96f2861a62f48f13f55c5195d0f22844345753708552c22436cc126e2b432a9a6540a734c9514627cd5053a56a28868a31fc2145392e51c1aa60a5a0db2849696a13a2b49b8a316c2d43053b4fc4ec9ba421426884f88515929cbd10d28a6585e8db13e14e56443aca4fc6487116a92829c38a56584d58b994b085564a993f11a2f50d09593a585831975ac1822f44e89711a86951272d88a69592563284e4ac9852da95a8a28a5a89fa5a0752dca68bd4dc1ac6d9830fe2b45aa4a13e5142c8db2b2494c92bd29)
(br 148
(br 68
(br 67
(k 5 15 0x14a698a39523445195b08f27c2f4a70811fc3993f29627456897)
(k 8 32 0xaa5b98232e60c899332b63042dcbb9132b6b997a14aa5860a4e1372bc9519d51c4cc8992e16e4087311a03297a2bcc113b4343995221a36c4f9331521cd070971072bc7f0b746c5842bcc124a1ec4eca9a6e1b651c9b2965149093f12e1cc8f09d8d25385494614d0b74349093f2562a42a495b3a5e9372c216c2a8690ea574519ae17a36c528731464dca393f14e27c9d8ee10a16e5e8d712e51c9f9454b410a2bca3869a4a26cb70a728c494550b6114a593f12e514514d72842145193a04f8af34cbd152274514c12265845192512e4fcad015cbd18241c4191b2e62a4434a734c575470d214e478868d621a5282dcd3146568772961fc3989d12e4fcd50af0954fc4cc9d09e20c4ccbd30634c6144b945102304bc8db1469089296e30636d131213069b9962a65749f9992d20cb5842295915d12ee29510b7675850851522a85e8ca2ba388950af1132dc838a5a56274b395127eb2895a8a354d1))
(k 8 35 0x5bc36ca29924ac46857a1a49418221a35cb39512766cc4289729d653423449699528a564a388d0a72944fcad10d36d331aa27e4cc9d98328e5e8578d714ea986d94724a4ac468a11aa344528bd15a4185e8a9982234528d118c21a594c128a3545084fa56294d30d30854ac5e89b0cb2bc4b8d10f62666d96e1062665b8c911a4944f84aca134c36cc11a22a65e8ea08f32c4ccb38a711a294839832b2544a994526e4ac9295e25c32cc11aa34c568698c615e4d86d9063f8214db44c1ae4e85ea9a51436d2b15e494b50cb1921f44d8b52561426b87b11e25c4689f0c136c8d86d8fe29413e658d716a1ae5b88d24a3046995e14e6a86d9371aa234409470db324d10732f4a30a109521a1b48987713628cb59372dca593f17a51c4b8d115e32487))
(k 8 31 0x5ba926d8ad94932c6984b4c129a4eca489114229427869945296174112698a32dc4c8609ae1e4468a512e5382dc6d99614a3789b24a224468d31825786d86994e30851a8e868538db98228d3f0af0db2a41435144e94d15e52c52996538b72b24e4c9060a5a4e4698ea06592d36caf1cc2dd1b04496e52ca39592a24e4a287312e32cd515a21a0de6b97a0a9182658970db2dc2789b20e254538938c644ca991b15a28c698bd1ec4fc5792d146224938869b644cac951272494a98d51a60b72748da922b47f04b8d716e1fc9388515e609432b229492873236354548d317a5a8b394520e6b4c596f2a6054996a2a1a46c3187511a204a389b1aa2b4d14ccae887))))))))
(br 134
(br 148
(br 144
(k 8 28 0x2ed4d27e4dce294b162154d88a70ca2b26d8cf1732142aa2bc851922c4ca98667466c951bd15e6282746489519e619b33262f4ad8a51aebb9a314b0af2ecb792d60c2f45254b2e6938b98bb14d49cc19a332c5541cca50cb2bc6795214d5ccbd8c92d6146a59b91496ac30d7715b4b42f462a6e1869f9820af2942bc5d95919e5755518a61c182b688931296aa615360c398c318233c4a9594ec13a2a45cd2d176ca9a515561441c548a34fc609270954ecd3)
(br 150
(br 105
(k 6 18 0xc6214b38db554555530e265c54cd116d56c5555909b146998b9a4e292b08899775944dcd51732a64cc294a99b157456c1d5615bcac8294549125645396d3542c4204b736c4dccf4ec28c6b8a72665253f)
(k 8 24 0x5eaa630c519611594fc54cb299e38a998a499626627ed89a22b20a933cbb89f1622f4538c319660d3b0d1654bd96716928c30c2a4999969f8a995914630cbb995332a495e266112a493b6742ba9d99131a5ecb796b2da59c28d3f19354cb48a90b39765dcb996f1534fd891776742bca9ac2c285e84190a33ca98b71890b41acc30791c4714d108f10a548d2b9a56427595332a3828caf2924cc6d9470ce2da9f82790a26e2bccb362628b08618af2ee1146590a59c14eaaa6e26e6283156156c5b57b1535a40b4229775245dc61a7e0c3214628892ee5a45ba8e15330a32947065224a497a654c105b4a351c4dc68aa64fc9985d9ae2663985198610a538a10688b5ae649c9b9762a49713322660cd4854a6e658ae899aa6b0854a7665cd5))
(br 174
(br 84
(k 7 26 0xbd9a615ea994b042aa69f9832762a6c48bd9061a649533146176694408cf1ae1fc6887d12e26c4488f09228c1e48724a2c56113b0da4cc3b86f10e664b294b0774fcd50538890ee284d50b42bc9503b95e4cc34d27332254a4aaa0d121434c8f20e2c4648cb0cb1ec5189523419e9d9331ae54c65a2651c08f0fe659aa624a486a8922e595)
(k 8 25 0x52cde95e15e9f9130db312c390a2de388550755541495558966436cb293f1925ec30cb99764c489b6216b595a50438bb21479071292ca8a48711495943398a1472ec648cb23436c59420d771965a4c526266489a9a0922bcb106725409f1e43090a4fca994911a6643a96b05c90a2046153b1964c5b1041674078214791440a24286a2de388b10428b120eb28a70ea21c658531422bc950b7a9aca8428af2ce5dcca96d2aa524a6b1212a2e59b34c314648bb10a33c10a5d86295e5b835caf41c3e8698d115e6594a18f66c34ca59a32a630c4699518a44ca69470af325850db196295731620d36145d8671d404132cbb14432d6f0e78c3176c298728e5bd550fa52561))
(k 8 22 0x17a2aa54db113f32c5b57312e4c4af93313f1652bd4b3b214b084b698d67452caa93a17a594c19732a66549391326232cafb1214b2bd610cb13a4fd47095324192bb8585271464ad4b2662e6296999832c24acadb1e1b669869a6e2c29f8554bb0d657cdc88f32a4fc4a8b92c228c6aada14b594c294726e4fcca89b1a63547f09d4c449cc29951925b46584193e18c3d8d71653546194e10a1ec618db192275530bb44cc10b29a217a6a9420af2dcc5))))
(br 153
(br 176
(br 150
(k 7 20 0x2e22ba5a413208466a8a44cb6a6a304d48d08b75245a4a48d72de5ecc69ad22628cae95b336554db09a94326571274524aa97b2ba5bcad93f362634698bb16228a5245b8b295b16ca918ad28a28a2932574ad8c11a62dca18db1c41a66baa61535953b)
(br 162
(k 8 27 0x14a4d4a193f10a5a4508711a22646794d30627e284c913f5e466cb38b3b06578518578a12dc4c82ecc9304594850b7182a3ae60548f218ccf32e554a48a516e3d84f82a46693a25c698c11ec1eccf07b1fc518bb0ce9355e44898d0419764e885173574a585499ac185d8b713c324524c15bc2ca5497530e5253f32c34c608d194e3346b9b709f33c19e64a7e9d86784e9923442bd65122294a48a11960c15bccd0a216e19c689a66d85d84f9965249f86310a30432d470831366793b14936cc50192534cb2bcb786f102284792aa2ec9f8d10bb51c6688918a18c9d99b13604f976938d112e51865889122d08a390a09d19cdb0af41d03)
(k 8 29 0x26a2a626aa48a114e49c8193a7144296516216e6646b8c92a666c6d9822946a8304c9494355bb33a29251ca9b4a26a52d790cb0bb4d4910af5c40f62dc6d93a68458851182294cc81324ea4eb29252f25bc6a9b11793323cb2a2d28982ec678a496d2bc5ba6a354ad94b2a6292c58a714749cce8852a415e354a19533065fc53ad22c55505d98265c36ccb0f24fc4295f3065e4898bcaea24e698b695e2da81889b5a292b89991955a46a866aaac6832a5d97b2ea34c8191b10a65cd29791aa4fd7730654caa97157436cca832449cc51b65e481aba5544c935274589652daa6854c6fcc12e2674cd94d1925dcc593f524ae8a4b226e43a8a698a65cc18d52aa5e53b)))
(k 8 22 0x5285799e34c31453866aaa2e457893952182b68c915533c5ddc30cf4fc5558b0929365282a5c32da2955d1a51365c53b6a45b4628d3182494ba9c308555436d8f35a14a9a9cd16262d2d1675146585b8db1720b7514c12d204d9822c49d2ba2946317a3245b5ad09d3349a85d0632762c45c8bd28e32c578c95d45dc5299e0c149d251c316d12e27cc11964945e98a192294a3a7e2da574baa9ab984d4cf03395e4e9ad08534cb48698c619eba93f0cd324b884f8cf534324910a73045c8bd0698cb334b141c2741622f4a288518c8198233428c1944d8bd18cdd8852963242793e34c304af09f29c59d1b07735c5b46699e24e65829c9f09e1748d8cf14635c331a954c15e14693ae613c4089b077152224649453762bc6505cd270d62bc279bb63dc710634c198d71bb54c26ca72dcbb))
(br 103
(br 183
(k 8 31 0x6b8968b130ea988d1591b45489f12d494bb8658e612e898929a65d89509690a5c8269650ea5e49d8d112a2c4710ce29c34cc30c31ec242a987b2f64ad1b19231414a9696529a514348db1921dc4693b1863144a8a7152308368a295234ca485da5a4841dc8318a30c448691b62e4648a70ce1ec9d93a09d30c588b72e6838176b09731a265c399672ae2c44a8a120e658a294e1ec6d8c517230c1dc831a64ec33a061453249914318a20c4b45154954c0ee96a4a60c265130992845250704d87b2623b94e1628184a9a613b2dc8990719c1ec2e88530c29258a3616e2644d95216e64854cb716259c928892065d99a2361124eca18994b4d5)
(br 178
(br 102
(k 8 24 0x819132a6262b983c9a61369f8acaba1329285b91216ecc83eae2175264a28ac8632e65b9535843484d8a996e6495506d0996645ad6917356c9d87716940ca983e8c2a485b8d31b1555350958f24d4649251424fccc8a216e16159d49099564928c926ea18a49591b62549a9712f22bab386314530c3e97b2aa1375656916932429d2518a2c5070b70ce1eca992b1495851b0856142923d8871624fcae8732aa4d44a8aea4a264a9054d592dc5497114236c5149f99928651cb98a11862a4d49324dc5ed6930a46d2d)
(k 8 25 0x143524958d120644c524cb20e0cb20e204b59471b6694db9932748d854cd32dc4dc5b9761b12ec5118aa282922ed4550c6d30a15e284094d35640f613c4482511a625450b084f145564cb194124bb2ae19c3189b8bb13621c852362dca9854c855744c5130850b7514b387b34c264951625485d9313542dc9b94928e9286a83c9372dc6d9d13266943482ec6d16e25c53943312136579520a92dc7b0a540c2286104b9524e85b8ce1aa618ab873286294538a916e26c309691064dc9914546c1031dd612762846b8b722655ca38a7286184b48c332c2b6ccae23152d))
(k 8 20 0x2762bc34c26d73147262ab98313f4eccd1691535252d0a9a5a574a693b27e55c5cab230ac98ac93b2a627ca4a4214934cb698b13654cc19931494ed0705b99a48454d4915b264b4867226bc84fd5d2866586589da5a52432d310d35e4554951474941ec2684e9965e44a92165434d1326a26ca9161514214c30c316236c5c89f40c2bc4c5471354b45c8c91535e42866595724aac8a9a8a15228aa392d5cc2422955b28a2e471089a5a2bc225250da66896a0619a13e549a926a2344494d2f22b29289b2425144ea9216b1a69f8b6aa63249594526a2dd1b2ec0bb28e43a5a4d4bc931186534d5)))
(br 163
(br 93
(br 176
(k 8 26 0x18a06d40c9f9732ea3140ae5acb994623cc910619b5cd8b0cb52d4509f2dc13e9a8b713f196a29531865cc6298d19b5d4aa8b9b12336a6854b4255caead20c9152a2a4a2268d89a9aa0c1996a28c51aa52c1897530424a9890a1672e68191b2b644ca195359440d590cc95b2eeba8c92d654c8d98b10a5654908989b10e28cb58632b2594b98ee50c23d530c34fc50967085292664478cb0ee52c9888725c524a708726a30cac8c52ba0b4aa94510211e98a062ae14e50903324274588a1344cd)
(br 152
(k 7 22 0x8f0b28a32f65346a95928a18c4bb2e3b8c1a06172618a290e17c594334b7175564334cb3725c4e29951694d49289f29a2f46a85d4b4877594cd94d0aa13e429791722a46a9821575d4b7a8a31ad0ae628a28a5e8c91aa298548a2aca4d42e84e99a354d11590d150c274c30c144c5c9494dc30c1864d94340ca7)
(k 8 30 0x4d8b986d21420444a0611e4385194e2ea5b49f1752f418a1f4c127e46c418872ee574771772a45741e49f91230d59175614cb8d106d12240c3c96d10a2a455ce6946274628ac9062e6b58bb98213630c610cca92dc8c58c35948d8acab61750872f421ccd564488c52362066a98518630430aa62ce56cbd9973125b43089d18a3056930618aa180c66ed0324a29ccd95304b2dc618a9a6eac861b122746082e925185a115915b664b689d2ca305714b41552b696ae65ec4194b286064ad25645a460aea55c298a312219254896b8a2ca92ae656c53a92614224a494b2b6ae8aa9a260d270206628b9aee4948d8b93049395b2b2a4a9a3328985e5252aa2a6968a319655cb290326e4fd4502e8cd5d535)))
(k 8 26 0x28c588a496e23c17a59cb6a9255c42840a5a54cb4982262688418ee173136214448771224e8550f20c513124e61aea609692a644c5255d1a94b4db079182a28c917216e5489685899630c9f04b92722616f304c32c49a9551224b427c96ad216128d5d19211e5c9451522f5030608b11862dd6141c4b46584ba061994b4c320e27c4a8d529a2f559041d033345e94521c0ba90a51565196334c105e21c5188925a574585272b255c5082ea4489510227c3049b0892b25198619ac28b90ae315031060ca224bd09aaea09226430859142294648551125c4428812b225c588b940c4187913e2f460a0e24e62ca91031dca7))
(br 97
(k 5 20 0xb784527ea493530a3548993736239264892494a68e1a5a5c4b48a28c22c2bc95d)
(br 83
(k 6 22 0x2b20cb94d56c818892ec518af18b2b63b8d3aa635c524d32b20ca9dac20ac8ee50c5cb0a30a44a422768384196213e64d312562864d87b)
(br 98
(k 8 26 0x579920cb594c386727e214579c52ae2f4488d729a27d49083ab65dc286ad99636c3396f30e46c8996d1aa6a55d13b13b2e6a49772265b456d615d4524b28bbb12929351494b407712e2dd611ae41c9d16122496a8a2da16e28d6116527c508a5206292ab92b12214956c9a9972daba8c93064c8b29215a420c60972053565132c1891336354c69692de24e92ac21451b655cb5ae6a48b0a0654c89af217919225aa49b317a354bb0bb25c4d9a30b950ca986b9495141065b95e44c87)
(k 8 29 0x4849691310e63cd78a527cc596d1062bc3b84f0835ec12d3f09fab221d672ee2d6ab81dd3124a684419ae08559d53090b0a102564909a25dd370892baa68344b9a5a5c8b598224a5342bd5d19a46c388a5089304508cb32409f17a939772ae13e31ae625c4199328654cb3a921a24c463ca693118c535590336dc34c9f050c2f25a55caa94d11e34d271ae2bc7909f64c50c6b89e14d58496a260a644cc90d128c262c19611dc31e518d35cc50c49d7b13e1dcc99b72ae12c19a920b4a5a52559226a996e11e10a6096717a564224b997518f50d2114210e49ca914d3063b855d312ee49c5b99a2ba2b2a6aaa24e5652d1272c218c5ed7752434c5ccc19121948983ba426b821c57a861dcb29772ae53455d314dc6f))))))))
(br 153
(k 1 0 0x0)
(br 76
(k 1 0 0x0)
(br 144
(br 148
(br 150
(k 8 29 0x2ce1820bd564b58a526c2ecd13125a4ae8c554c5557709b68c624a92f62ce5a8a98e61ae29cd49a6292a682dd6b1a62bcb498918229ca697f346518d4a7e2d654cbd95d362664c899d36a5a4b38aa94d2ba664da99d176ac830d49312674b38af332644a6a8a4fd73069ad6cb81756b15d5dcb99672d25349fb0a28a6842958532e69cb99a92d210a2bcb6ab2342a88a931e28abb95d2b41675ad4516e65cae9693525dcb9b064ec534614d31762a45b4c133262cb78c2b265cc5dcb68756742da5bd9735664c6899f16f6a4d89993225fcc59672f6e28c298f4fc4ec5aaa618ab49490b55645255556c176b585b8a534c6d85a9514ec28da532a5eca49890d49992d6654d2ada625530b6aa630469ab2276d88c28db31660c6596f2f64ec6b8bb67408a408d106f27c5b8550ea36c9d9863062ecdd8c331537)
(br 162
(br 164
(k 8 24 0x30c5b83055906f2b2205c316b3443f8b596e2a42143d0b3ab2938d594aca8db15f09b305bf04a869304648af1ab36cce8d110c2ec2bcc10d26744289f1b64480ca609762d4758a914a6dcc497a2ce316b58b39a657dc50c913a61c528db0fe13a5a8eb5bc5cc61b920e29823245b8a528c578eb2a62f42e6b39bb30a4ac124d72ee49c529762a6538ee10a10a578cb33c2d6254aa8a3172675950212f46d8c907a294c50b39762b2b98449b608554c630d7236d18539963ac46ccf11b7145d)
(k 8 25 0x14a2bc6542e8218c116f2245694b0ba658b716b2e62b5a309e1732bcdb08931414618528d7311a2b45b84f32c77041c6f0f630ccb29cbb81886658d2a2ce8c52ba5eaaa2e69f8b98b9a0ea9854d556442e6aaada46c9d815ec286b5cca88688ae9a60bd2bcbb1d61a654b3a1763ad6f1392762f4c50bb2e6b682b851b3a34ca70b71fc304579b629a52cae9510bb2349d0579b617a698eb1592ec5cdab29460c2a4bb14a274ca8a735652cb7aaa95854d3b1a62ecaa94d2361dccf))
(br 166
(k 8 23 0xbd2546d8a50c32142bca70d31fc4e831e4e95eb686098a33c2bc8d88f15a63c699511021552f4b7b1a17a6084daba6144e9760d72bcac89f2a62046d9ab2de25c67a0e17a75856caf49c2bc2a98d10a1a63993f085314ae94b34649c2bcc30d36ac56ceb32c2dcac8d319e2da644bd17249cb505bae636c698eb19649cb78812a6ca88d869d6f30e6acc8ae659c5799517b1b646c679ab4fcc686d8cf2f6958caaee0feaa8d29bf19633da32b609b5545790754c554bd95b256186ac9061935ecd30b39a60a6c391b2b6ae8629d62ee1821956f49d49)
(k 8 26 0x52c939773724ac54d7315b1832d4a595339e6c4c481f06a0e4249a50eb31453a7616a5e8958ad29454d8718f41cb38b7a922968d8568b52a66c41a9a532aa882bd8514a15e4ecb715b36cca96720e0bb544c3a920bb5251b15332a5488d99e30a5249b996428ce92b2762ec758c2b7a5e49389d18a0a5614628871763ac42ab646d3906d88719e1b66189f0c154c548b50432565ac6d95b13e57a96326b695d1533142f58718f196698519d617632c1e4a70bb2a44285793a05d2c4db0ac95e618cf13e31475a7204332d5f0af0b99969c9870af6ac418cf1d6176c98ee2722da574cb2e66e4d594b60c34c679831860bab9aee0674af5cd4b34664cc18c12a615eb68d330e5bc7592765460cbb92754418625c5787b13e31430c9b0ee24e258b78db61c1fd2b07f19552cbb16d5445e9821532bd9d0af5dc5bceb173574544d352555))))
(br 168
(br 103
(k 8 27 0x2a605ba925bc538d72cea98c1aae0ba41a8a28a9d85a89518aae895aaa4d4276525535d420ca1a9a0832bda307b19c2a4a492b0ee55c2ec57aa692846c54aa63989a8968b52ecc3057953276ab99d0b94b4254b514b1742bc490af27c4ecc913b2a65484191b08618c3989b346324772b4494b59452563441cc7b1066d8344af26a2545ecc31b646c409960ad11a0ba5c8d132a15a54955514a48a28db5bc15e56a6a2f2a995940c564aa8a2996152929352ba5bd070af26e514319031352ba4dc92a0e2063c85b9034ec2e46727e2ae2dcbb0af46cd3)
(br 98
(k 8 32 0x1ac08927cb6aea55c4a85d0c9534428830ee1ccaf2de0b492a8389f29c4d84e85718c41c8713b2c430cbd09736c15cb70c32d429c4f97216ea986d83c8492dcd70c30bd2bd250a19963283b907106408618d746c36c4b5371ae28620cb712d19440cb90cb2bc8d98212b2f4398514bd30ca19770810432f48da9217a9685b95314673427d2b3529288d88d89f2dcaf08149c2dc2149f3042344f8a324e2f4cb0851825c8c49351925acb496d2aa30c5382b8f2524525a90c12e4a992b40cbb)
(br 141
(k 7 19 0x2f413163ca295259c2dc439671e49b85e9a64fcbb169172618c92a61a22a4b496f2ba9585b8b132c16d2ed8f28a68cbd96b2a69685b85dad663cdf96f2b64c46255d192a482a54525631ec284b91a28a234c78cb33a52cb7b421824e95d29a1543a95b22422495)
(br 93
(br 86
(k 6 13 0x514819832a63322f48713516e698b90ae2861cc4d85e90e15c1bcb92da96825cd732c11225a5c902274819860831bc5c8a290e2066984498617a3a8572bc10e5789aa5a30c819451962f4d1)
(br 91
(k 7 23 0x2045354cc188709b20c318b124e5dccb98513a17a55d2b14327c274c314528c54cd316d28a4ac4f95e0af25a4eb1e28665856cba8b556450d85153524c19771463066193118f25a688a19962de60d2b12b51537068aa6146958cb053524478a995e554204479575acad9272ee4c477)
(k 8 25 0x4b4a728c10a409ae27e4783252b54c5aca99a614681828cc915912c969550ba25cd10c131e4b4614b3857a6e658b116a2ba5e840ade17a3983988128c1cc51865a066489697225a28cd112525a534a2aa64f83044dd572ee5746bb06564086a1b366cc3452d01b524578cb0960cc1949689d18c262b5821cd13525b5572ce56423d432ee3069b8a1937614554c12f632a5552b14520432d4d40c27c4fc8f1cc6ec1a84f15e4acab8b12924c4bb95949414e2bd6b1ae28aac98f20c3045792d2e42d68199f2ee2f4d98b10fe27c658d715e1d4c79a63785653733a324cc95529610323cb91032aea992d29a9a8e68479752f41025e90a104298608a34ac1024293a04526cce9971ae534ab92b11e49cba97232e26c29d2b08f6145ea0608f2e53509397a58849d0332417a4948f2bc11e428c931e5649a85d1552e4969a22d4c3)))
(k 7 16 0x578bd0af2766182c96a2869689f08f2a4a68c79572761dc9694954c2f461b060924b4d10248ea818989592a6494568a90a32f4538d74d44d428cdb2de4eca685e9ae27cb912512a28c9d9a513540c54c9a92d15e40c4a8a9292ae8538e6554a68a6b3249cd30565251b63045c5354dcb499925a524a695527649ccb)))))
(br 154
(k 1 0 0x0)
(br 141
(k 6 18 0x10628c699670a694b56cbb18629a969792a64fc2ed492560ee534698cf1364ac9fa622a6cf866b2a3acc5945)
(br 173
(k 8 32 0x2bd552ba624a59572622044792729ac184ed5d1524fc608bd3324b49295511e4c4ac96d50c2ba75b5225a438478bd18a2bc730578de5bcad03b9d6d187b0bb91269813a4b4bbb0a6a4578bd1a65d9973164fc3b87b0af254d714b10a2742593f292624318653442ec831271ae304a696f18b20ccc87307327c664d31624ec758b70f62f4b90969590a5096a6e68aaa4e4629766242f5250d1524b889d1d65349d87b54c0891823b9466d81bc2dc224bd2b4bb1a627ca48aa92d6143d82ec9893f50c6988f13e6585bcbb0ee60d272762c44a94e2a61b61eca68b70b720d3b2ae15a2a6a6b32137564a5931286534ccaaa0b92dd6f24a17b54ca1a9226e14a5695734454d8b14332ccf0b6b1e62cc99ab24e564699490cf54d070b92f61dc6085daa628c318b70f636c9d8cb20e5dd73)
(k 7 26 0x2ec929593165d46b9773062c4539571432d49d85d9062e42d4d113e36c2047312d30c2569d959356102274538974b420ca519227c6d95a12d1763185532660cab93b0ce548a18c310a838c383d93a4b4618710fe1524f8db176818a295725a3c8a285d89f40ccb))))))
(k 7 24 0x27c549351821944d92517259c50d3f08f56cbb1351424493b131524355530bb20654c4395e1ec4948198630e4952b1452ae9c89502dc9b1465d9253462146593b0305532ed4912b274304959121cc25c5b88130c176a48cb1fc16e4da2613e54c529312b61cc4a89b11e32cd1a7e9489581c49594654c5097a25c4a4bb11b2042dc7912932c4a4c32c22249f8b92724d4c5))))))))
(br 148
(br 128
(br 141
(k 7 17 0x51cadaba16730d4931e0f2958771164fc658a90871524244788b2561ec6989554c7185a895952344425471765b43b9491a661c9699e2926b86892b16254c9c9092dc29a968d328e0a92a65e8b52964c46b87919e4249caba27513)
(br 156
(br 105
(br 109
(k 7 23 0x4d44ed652da5346b54f07b254198a315e2cac48b2a26312aa82549d14212a54962162e49450a1162ac96e26c49823ca284e8ea254ac8a12dc2a4b114619c8488727c44d6711f11e2b42b45728a2c43f89b12615aa386709b21c21d670b71c451c9b89b2ce2b4b2a5a618588a90c2424d1)
(k 8 25 0xe32d46b87110a234658aa92a28453ca38a31aa588999760b727c6594d56416a2555915edd860d5d0d6d69372b610e254ada7e162564468a911e2b29a9a20f232c9686121226a4e8af11a214458a90e23442e86b09f28c4a8d759c058a761fcad96526e4f96e35ca687111e514dd85a90a13eb393f1524b5530b71762bc548b133c2dcc794d0e62ce2c48723e6ecd68af1461a52dd3b13623429cbb1a227454a5614660c6884a96a146309091522ec254cf2b41cc27c2dc4aa8e564564d10a393e63cb999b196b589b2ca9a8a390e2d69b8589ae26ab384d99e5ec5da260d128c28c790a3274319530b61a44384acd5284968a393b1a22851309d2c4c3))
(br 109
(k 6 19 0x23c30e3984389326e5641e5452aa2543f895a12618a50b74cc7195e13b23e56cb72564dcb102dd332bc4a95335c15e688831420d4528579ae24c428ad27e10a6589728ca38c5)
(k 8 30 0xa916e6792d27e25cc18af13a51c9988f0cf296658a322631461851cc321226aa592d0fa2744788b11a1ec2d4a32262149f8a71872ec5285d823cbb19ec384114e0442985d8fe2b4d504dca330c5395f28e59c338872a62149f8d519e6295b0b71a423c3d99d16e4ac348c50fe588998c315a1264e8532b651c428a322665844c849962d4a295326e61c5192b2b65493e16225a25a588a52dc8f85d9961ec1626795e13b2a53311e1092141cd1f2766a8266b394712e66cc48730c615c6a88d27e6593a28c514ac8750fa234aa8b12a651cb28578b14b4c334416e0b29a8a712e3444e91328e6186711e09b22625c848c52dc7911a2c42dc691161ec186274b7212a988527e3545492a14f2ce62467889aa626c469526b8e3)))
(br 90
(k 6 19 0x9388527c51441a5658c9f84f8da2dc1e56127642438d5506790a6891f0b11425545b86114e38ca597a1455ac71afe2764acb998127e15cbfb122ba458d7)
(br 54
(k 4 8 0x8f9762b42550921a38c6b897)
(br 166
(k 8 35 0xb70c909716e32cb485b92a4e9652da6d98114e06da8a2146795a4cd2b08756432c8b0cb19e3146b94b14e9f84a9621960972dcdb1e459c428b22ba4b4539591061dc4587923c30c99a1216ea482dd09434424bd1c60ad4244e92d0ba1aa8986a99e13e44ccb01e454d5b186274b0a5a5946b9a70428c54b57f31a8998f0d621c2753723e22699889ad257c6796b15e61c9896f2925149596e1964b4b12ec0c517a5d92b31e58d8310a212ac8aea2652cb388b29226a1864a9b635c7186d99628a6a85ea7e519471091b610a47c518a10c26a8aea8a09d0921845e9b617a518d513313a8694926a1869596e0409b64299e0a29b644cb721a26e51d090c2644958a727e234b38f21aa36c7304293e4245e99610d44caf9532d651425a8993a5d8958db35a30c6594926a43451cbd56412a4e8c31b62f41e865056594aa8ad3022ec4b5692c4d3)
(k 8 21 0x3444d4d30af28c868bd0932be2c4678a5292548b3a96306276a5a121524245d15556451c30cac93e2dd450b70d72bc518c328e1dcdb0d324e2dc428a71455645197618627c5d9b51773445b97d32a30a899471a627651cceaaa13a51d6d0d11525882ed8307534d35042a1ab284588998329e68c389634ec3f8cf27e524b38c34b44349fab213f26a2ba9d933071294435691332145195e314a39b6b08c28d10a3ad630c398ad0fe33c5385e89f11f2949997614662869aaa10ebfa124d459c5d8cb2742746291614711628449931266564a797f5744ed0d29654c9aa260ad1092965d8a15758910927e4b8b58b72c4d5))))))
(br 132
(br 109
(br 96
(br 146
(k 6 13 0xca27e5e8308da55424c7d0a95142f4b716a28a8f89f89f10d2565b8b51522041dc8f214514c511f17a2a4b0a8e11f2a539)
(k 8 25 0x25a09f534b50b55143686592a12a514a90a92145843698a14529a15c938c332c3d9531362d57f14527e9d8b08a323c3152b0a9ac22145486d256484a28b09125b84f94718622428a9096e4ad1f0cb14527c428751361529d89d98628a5a8a2aca3143084ec9728cc092741c14b12e4b43f8391654cc8532a51c1685d29a1545196e204314931962544ed070ca868b294d0f644cb395b28e5b49691f336624618b514632c3a97a15211225c9396b214a98b714535c3b92d11e1866586d0bd1d45a8a309329625ca988f0fe5fc6193f2764ac3a92a24e8f95e08218a0e2b28a688f24c1c51f0932bc9509d5145485ec9d2ce534578b3a3e12a2a84e94612a5a88f8e229e9f84a8ea174254c55e42a56105a88a24ca38b70621c52d05a973152969a91922543882eaf23682bc619532fa4ac9f2c235c6489b12e1524e87519539))
(br 94
(k 6 28 0xa62e66996e5fcb591223c2a8811422a4cd98907b21c2294724e35c2145b92e0af1269293b24e62433146112618b515328e30c4b85a8a32b619c3d92b24c24d3f24e126308d72761d5070970af2dc6909332c968c5)
(br 105
(k 6 19 0x5a95e51d251652a616a8f88711e49c3088b08529a112ae861272528998ea5b89b0892a4284c31070e21dc4488f08533c5092616e214548b52542d4a38c328c2dd3b02dd391fcd1)
(br 90
(k 8 24 0xc994d2e66249994b2141164f89b089a3e53cb707f2853924e14d41d8f16514d30c3388131e13e9396f16e278428c30ce49cb787d136398274cf23e27c7b14716ec08214b7a566bc908654ec29a44cadaca6046794f2764b883939584204508971860971b4c514a1c4314b705d26d250484c32dcaf0a79422dc3b8af24238ca69460b72841cc9f12e548274b71863142dc678c524aa29212aa2a4d70cf05b99e1424ea7247cd114d07754c578971ae514b695b2ce4fc908a913653c4fcd11c61952d)
(k 8 29 0xcf0a90cb0f65b92729a999890c621c2bc972c644ca388f12a20c2dd1f133014ccf2dcaf28e20cad87512a59d5308f41ccd841ca393b0e21dc22c899966799216e1961d4af35c08391e26c578a12a419dad24222c368750fa2546b87710e4343894d0ae6492638c2a41614cc25ca923e53c9d9272d660caeaca66c408632c622c4ccb713b15c8999619ea98831262a62dd0704490732c32caf0e620c9f2744e4b092d1420ea4e51f0b74ec9593f097494718c912661825449ccb1265784f25611ec38618f615e30c8714d2dc1d4d712e51c21c3b89728e929071c6518c5)))))
(br 137
(k 8 30 0x9c9766a86894a58c4a89313932c629732ca47c4e52715356caf86485488913a869692b6314568b54ec2b29d97a13932d5110d2c24e4758b552c2a4659615542dc86a8e04f9aa618ad9a632c5a8c51765b49c95930412617a69a1a624bf88b2f654c5a8eb1764e48f14710d30caa8a12ca47c358c914607d1aaa395b12d54c354c318559cca9552ca5d8b50bb3ac304698fe1824e89b99617aaf89b99e4e54d1371aa5944b50d35c30a33c658d117a5b43295b32a1d4548b51ae9689526e315210ae8c532a5a4c89792c233d47196484b2a360c58ad2ce56cbd0bb1948f85d951272584aa95d13ea98b519734cc78eb19ea38d719692816e9299b11a3446a88b29e2746485dd732de2a4a584531e66c4d9552ce56c3f88d13e4dc5dcd72ec27cc112525c34ca305ccbb2dd470d32aa9da1a3145691b16a4e533)
(br 144
(br 157
(k 4 13 0x62830d3732e255853225e4a886924e514d193f)
(br 150
(k 5 20 0x176698d71522f4688e353c618a33225b4c790d19e2aa9b861a7e186628a9afe14d33d5b)
(br 131
(k 7 27 0x2145a8d315e0f44ba3e344ac96b30c5ad9d29e05396ea995215e53453ab61fc62a8a12b30dab14513730ccb01c54519660cc32be534ad94f152152b593e1962f45ab1e29e575810a99912f25a4a79ab2be56c4589b6945696314623ec998121a294c78a94fc2dc4fd5335c71847c16aa9b265642bc618b72da565a52aa152b185686190a9599d2d6a29690e363c54d5d0cb434b78aeb02534cf)
(k 8 34 0x15f0b9adaa98c293e2becb85d98a294648d147c54db90c31a6c88082b697947cbd1c635d4514608730d2b0a99910ee4acb19790c117354d3f1c68f96f24e28cad89f296bb816e8da3e38c5197915224c939632b652dab15129ace98f30215b57ccb0152b688d96361458d791968f99d2dea298131e67857d5b5641866a4b18e3146644bc92b4fc938b717954ca5ad623658cce98117a60cb98d727e2365d8c114638d7f04b869029a634bb5b55339658c959512f25b99730e1ecb399b0bb2341465d93e36e27ccb19d35d452965fcc09591c6a796905cc5e8d32f25bc6594d46ca898f24e56d9d5742ec65a1a16e9b852c9387b14a6dcc78a32b658cb695129e104498c535620caf88d1522d4699772a65cd6b18251555))))
(br 165
(br 67
(k 8 25 0xa296ea997a20cb088d2ca18f54c3544eaee9588da7e5d8a30b74e43684093e58c4a84284a91e17a5789d1461262d4ad08127caa9611594e42ecc90af434434b7093354c301065d95512a1fc5387b4acb714217a8f8af1924e42eca32c64fc4f9521525145198f33a4dcad8b721a554b08a151c46c4989591f302a98430ce1ec418339866789f84997718646d2b09f97ab58958cf17724c4793f12528a5ec4789b2a4b096718614c6b85baaaa985e8c351c26c548c50fa23cad86915e274368a143430ca695b1aa51c8692ab984ac5193f0832ed392ba2f4d11c617a4aceb)
(br 53
(k 8 29 0x15ebb8d71aa5bc5398f0cf554254c313e5e419d671550d754d6112b47c46d5f12e5ac46c30c4e4b7554af95d344555330cf32c938aaa8e12ead8ada7e2ba9b85b84dcaf27c63d6710a5acb991f07f25635c8d8958c630c6a99e3ac59c349961264b8554998cf2c664c5097f4ac60d372ce5ac4acc311e25c4ad53196bb859ccf1ae4dc758f613ea3a4a2aa9d830d3728e2146a9652e61c68f84f91654cce9451ae0a727c952b6554c187b16ea68508cb12a22c6889b0c62a442823cc32ec29d6112e2caa98a98c32ce25d730cb63c304d50999963d829cc316e294508c509f8da5798f12a56c4b92615311628c2b9774ac3d8499862ecd715f2a6b5829d6524e354bf85b95330c9b86092a5dd3b28e38d0d)
(br 104
(k 4 9 0x9f0af21a6193b0ba1ec2bc5d96732c718cf)
(br 60
(k 8 30 0x6b97313628caf97f11e30c4b8a72f6236b389f2b653cac98f11b51c998aea6e1534dc4d9953225ccb294529eb58a68ae9aa9f85149b9aa46ca789b12abc85cd5d15eb08a6a720a913e5d85b9ae1733525d93f08516e9595b0b72a66b85b9465e854c5b9768f854d2b27ec7854c6a97a2a42a46314620c4d95f16eb58574bd51c30c7b0b73ad250bb1251269f8cf0f66589282dd3959424d6114625c409772ba2a630cbb8972ba5791f2fe23ca396b29a32d550bd4ec54c9385496135c6583dabe256214538bd1965785b9461ae4b8afad60412bab095518a2553b28e38d0d)
(k 7 25 0x51c2569291f2c260cbd89baa62a6539471471962ed4524e618958f6256494b70c35540955345cd552c22ca5d9861a4658a39421b44ac5b84fac22ecaf05198251c4f4344ac3f829a6e17aa38a7081514ad8950f654c65aba10d4fcc79531394ac434cb2ba2ecd713910d17a2d4a328e13c4b8bb27e45854c9317a4945d89f1962bca905194d2dcb596731251c5a8630932ec9297b27e2e81965193729e869532ba9d89593f3ac718cf)))))
(br 179
(br 67
(k 8 27 0xd512d09304d976518a116a1a44aa8e2a68f851a6e49c338a9952126af97a2749581466a9764946297b2561a6a98730ce47c50963102254569071064f8c910d29c1262b4868d12b24b49b97f54c5196b2bc41cd70f61761766288912a16a5085e94e28e25c3f8c519c3d8958bb2b447c9d09d3443442365ad393029596124e4dc9694d24a19c11ca30bd27c868a70f6578578ad20e2044e4d1324c30af18651c9f88114e25c4d88b0732a422c3392620e6985793f4349689f92b1525745390d18a6a869a9a25a1a256976678e3)
(k 8 29 0x9389ca0e57826e5e986304671920ce5a8b593a31430c7f0c3434998a9a3609f34caf86996a1dc358c92722747b1160ee354bb0a29864b84347b29c434cb0c921a6792d05391f25a6049c95d0d6274c317609e69a8e16b2bc3566191f16b25c5295b28e1965391b1aa4cc951162ec67a7e25609733c658ad1821ad591740cf3548389709f32c4950d15951c7913a46ca90d515a4e4ad86186195e9586197a14e1fd250ee1824b828a5ea8e186b09392b64ac2f4ad8c324eaf85e94e5d861a3615e838af91617654841c61a7e46ca792726e25c539961862f47b28c09395eb59770ae19c2bd3712e54cb7842976618b58c317612a699072a6af84fa8e17609c3588b0f618c4196325a30cb991f09641c529533548d85d19e688e31450711422a4648c515e2d45d94f1162f49b87b4acb195b21a49c998cf1336046583c8b529a22c578bd4fc54d250c31469682ecc326e4e4458a9574d7))
(br 172
(br 67
(k 7 24 0x4b414aa9907354b197b0b52bc5184b49caa65b95f18549c57547093494d599d1535ccb289f84199e614af90756c51d450a2a4a6749ca3e19e3555509c95e24c418d312a2a4758b597626e61853abe15a6b8a31652dc224b29aa31e28a674a8ad65e85ba3e53c9fa5613723e9f92730653ca38b71255ecad973534494a994f1aa5549396129a4b42ed3f2e65950d)
(br 81
(k 6 22 0x24c1129dad629cb294513b56c63d270575fc514bb19d2a2928838fe1962ecd113b22c63caea5a276a7861ac210d4dc9695f53413eaf93b0bb4dcc392729e56d390bbabe998929612722dc75a8e3862be4f861ac664d3f)
(br 104
(k 2 2 0x4fc32c89)
(k 8 30 0x5cc58d2b302544c7aa649cb58929814dce28a8b3a57ca7883a760bb2f46b8c35fc2c6aaac2137354cf28e20e9f892af65b44fd2d12d0c341ccb0e228e14a6aa9a13714f08b224d50922ecbd32a59438841cd32c62ed2b10729ea989b96b2565344ad451961fcb29734944ac5b99eae85d8b720e32ca793b15d4fca38cf13f19e1c54d2c230cc905799e276699530a918b19e32d3b116234bf9631652943f93f29a6a85b9652e65fcbb13b5844dd2d0d535c535470a53245aca9a4a8689b82292563c584c90934fc618354592d43894d4e42ba4ec35cada8a838c90498a7354618810ae25c5796e1fc4ec508c90d32150d1d62ba544ad9652da6589d916322555332f621aa386b8579863ad3f16a1a6434a38c353432ca6937137256ae9550d54341ac970a73ac5a93e19d0b658c648cb2d65b5070af5351f09f98f1164ec6597a4ac5a8752f6554868eb5fc2aa2dca28b524c2565094e51ce094d4e495))))
(k 7 31 0x15d17653c24c8714e2f4b49812c65fcbba56614c7861a4a2aa9b91b24e4b4998a79391864ec2b9252c629c9695f266a288b13b32c27d5b1371070af30d3b29e868ad90d5341372665b84f98616eaf92520e868d10bd5149c91b34c29e2ec6297a1a66886a9394b42ed731163ad471c62b62a4a78eb12a3145387b1c630c9993725c0c25752b28a266548af12e49cad94d26e32cd7)))))))
(br 176
(br 90
(k 1 0 0x0)
(br 156
(k 1 0 0x0)
(br 134
(br 146
(k 7 26 0xaf94732c61427e49865a6663d813042145d98a54c32d350be9824ccaf8bb32a3142a55328ea4816ea59873365f4b595b12e608afa7e44c4cd8b10e33c304d326a54ca4aca0b296b5449a9763142c4cb5dc4fc6994a32429c6994213301795236d5f6042c5772ba27e575531465785458d19e30cdc8db2ca98959)
(br 172
(k 4 10 0xf2a9a6a56c428cf1b65249d8af)
(br 96
(br 100
(k 1 1 0xcb)
(br 106
(k 7 22 0x588bb1860520fc2a86b1861dc479310fa314b720e1764b86194e1261162c49384f11e53ca9871262534b711a1dc4b9671866b8698a905395249c3e9ae22c4688f12e59c25c9f0b72eca314b68430c6f13151c51c8388318a25cb3896aa61bcaf8d698629d69)
(k 8 28 0x14727627c362c188d07a306b296735e4acb689594e2766990a0792264288a079594369bd31a5b4d097d28e2262e9d56a458827c2bc5d89f52c658469a62fab3858986b29130ba51cb48ca1132143686f0b12bcbe893292175c50851650771ec5945788930ce292b1ac2ec5796230a69b4a1852de2765897d6042e87d2e632c3f96d2aa2041952b13a534b483528e4c4a489336c15e274d888d2ce27d651626f44fca499b1764eda50b75f4a39692da614c50c186d92712e1e4aa89310a5ccb59a32fe5dc44a762a45d8a731eb28619551262c5c50ba0ba899492ce4fd2d0932760aaa76c199d352694c08aa25c578a7292306968d32da1ecc69460a92bcaa83e9810f64c4cb29223595)))
(k 8 31 0x1d40b74ecb189f0b1354d325661ca78a7a9a49c62c998cb21443b065243554b02957c306ae94f30e21ca4a8e30610e274c38972a65d9a21271425b4a795329a5dcc08872ed690bb30c678c90cb31417628ca918a30d6705b8c2962ae815263c9d32ca9aa2174cd8ae94624caf04788934c6d0d514a4fcaa87f29e2244d8a314e23c678c88a71914fcb69272ec28c8517752421cc509d3062a4b395e30661a5a0cf32c6a94730e26a9694b04ec6797d32a1d4aa933574b71a226ca884ed5132c2dd5f34c13ab692e27632ca395f28c51c69986325130938d30ce6c44095f12654c6796b0651aa4eca913f214d296f5446484eca794d60c9f9495742bd8128e838a78cd92d29649ccb30241c6486518a1b4db))))
(k 1 0 0x0))))
(br 134
(br 146
(br 87
(k 7 17 0x52c9595f09330c3b8c907919c30cdb2aa0ceb19530bb0658b622452d791a65b86993e11a649632ce548ad99e256438499530b70a8ab258d53153324574692aa5496709f30c126c09b62962a260b4a18a296548b29b6cca6e09316ec094618254d3f)
(k 8 25 0x4789f0650b10c324c30d5f0b720c3c98f2b61ae2ed330d728cb9b02192b182f57351c65a9610a32c0bc649265346050759c18627c5db025382a236aca0c2bb8b98b12f45389b99654c52d4714b2ee42b06147296b998f332324b196b17354c3397f2ce28c6b97931a899312aa08326662c52c62d372665b8aea924fcbb0bb29c988cf08332c56ca315359caf96309b9071965255115d1969f8c10b728c54d3332a26e98843b06698a98608d752d1302f42dd7311e29c49aa22e64386d2aa4cca488b2f23243289b2b6304bb31e65c83a8e5482ec5b88719eb996b31e624c88619131b633d8126a554214c0aca182658a105e9826042a8d710a29c678ee28e8386d2b257497))
(br 131
(k 8 28 0x5dca98c12dc524998cb5bc4f8e313716749c6a92b3224fcc19351355a4c30524d349c9596927eaf89a9212924fc87022549484718792564cc9f90a0af484cf02aa698cf126a493f484b39332a233a59c8526a1966a95216e4d4718cb12e2144f93f1634dc9994616732c58a8e19631230a5895e9d8ad92b2d64cc6999529e54cb39850aa314679912be294438cea6a0a959d6927e27e429490d295e25c518c336a5e4ce96d30a3152106119ea6b02069a6e30c648c512a67caf14232cb99652d657c5194d16b49cc193b1374ac59d3327e51c6aaba15d0a99514dcaeb3a5544f9b138a549651865249f93b12e1c4a68a328eac85454917a16e4dc9393b256194544850b12dec68a497210ab48a397a608a4b261622ca518c50fe33c4384293e6544b949142c09590855745254d26a294db)
(br 144
(k 6 23 0x1765ac29cc307715e6d89f9965554d1492f41dd37304548659a61b69688713f33c3a89f94a030caf5cc52d8114b54cb58772de25cb695b0c153c65a9a44c938d30da2a4969372dc6153b)
(br 166
(br 172
(k 1 0 0x0)
(k 8 26 0x73c266e7ae659c8996527e58c16e2bda911a1ec958c30c22ca448b12624d44a829172a8852c898db1465b82128436c6591e137266d486d8cb24e54c4489b30a1969b8615746152b0856441093527e59cb49a609595b594bc9353225fcbd9312da5a4af196cc8658af32436d492aa036d5313e1a43791220c6488d2bc6045a435caa995262a584f27e315a524c2bca737e16e6a82e84f92628cbb0bb44c2ee5d94b29e2544ba8e34c3540c2554185650fe4984f24e25c95176114254650d515e2342884f0c62ec4090a2ca3498613727e6b422aca3144689d0aa4c4a39136641aa6046292651caa96215e15e42ace1121046a89f0b28b289f29628d830e2684dd8d09aa9b9ad0d551c30d3f176d286daf24c41465d8aa085355670d51b6898bb8b79b659c229631aa27c154a3554186a59670ba1e45b8bb2622c4a72f428c589810772542c4410db28e5a4c517314e6149d1132a25d93132c54c49d95524c1))
(k 8 26 0x17a05493e2142b1265d9132961265187d12a17a5c8698b10d225a498bd09aa5a14ccf9a2644898b90fa254a596e12612651cb29761eca591e17a4b4a709f0a713e23458b162f53b15d17258c438bd2d24b434d3106b54c1554b2ce14f4b54719e41863d5d57c4dc9894b2ce2344793f14633c538bd35c5ccc51c60a7214c3051a9e4d4a38589a2072c88a71c64b84dd4b31a554b68b4a262269681dc61aa22269694f4ec24c8998161425ac19692a2698bda5628e5449bace6083b89d8552e64d49886b0e649c3aab244c7187f13e4fcb395f18b2a220c4f87f26a4fcb399e2f4618b12841495cc27d6915557cc12b210a615b10a336c12aa896227614e608ba13a618a4b8a0c515218a5dae664cbd96f30258c30537624292608419a65652d1651475a4711a10bb4b4d50a395b2a25546153b2be6093565c2b260cb394910a2ecd3574354418cf344cb)))))
(br 144
(br 131
(br 154
(br 117
(k 3 6 0x2bac18bd53c9b91f)
(br 81
(k 5 17 0x8b12e2a43f87715ea784989f36c538d71c646d7331e32c9f937)
(br 101
(k 3 5 0x6793a2dc5495f)
(br 56
(k 7 25 0x1b115d0f6b5857b062a68d97b19e6193704fa9e4fc49b56126bb84fabe1dc126578692b257ca78890fe2942b45a93e23c4b8b90ee2c5811362042bc8b0af2dc20c619b61265e8a998310e68cc599b12e36caf9ab18646cd7039a6e49c8f93f12ec78e3)
(k 8 27 0x9d3265ecc08a709d3445e98657c4588f9b618c23e23cb51ae3986191f1a22f44195f0ee22c4b8db0fe2c4ad0338af09e25cce9860292d4bd1922dc5385b1162a66b9262a471824d1f1b614c3d89fa722c46b89b2ce21c2a4b715e5445dd7b2ba5ac2b42dc618498c34e4294875ccc59671395ec4d86195e152bb85497a09360c45aba1262a4bc9592aa544a289d17a54d6b1c6a78c78db2ce938618ce698a782722a5531b626d4f1532f42b86b34cc793f14e01b8691265487f316714398af14a29ea685ba72162939a64fc5388718a5ac4ba3e1a6b38e317424cac9a52be5f4c29672aa5a4c39510ce2a6b593933c1a6042254b487f1122f4ad0ad59cbf95134aa994d08b4e4718971ae15330d3f016e54926a9ae65751b1532d615e5689f1864fca887f0a72d44e8971c636d37)))))
(br 162
(br 169
(k 8 21 0xbd2dc1ccaf06d0a92dca498b1366986d92e1262a46b9d312e2b4870b73445cc6d8bd37e2bc688d72d4304850db3142dceb0c127c16a5e9731d6224358d315e6fcc30ce8aca9256c6289d3266457f2c6554c395f1a636c9c96f2ce6785b8cf1d657cad94e38c27c75c535a10ba5a8bd1a2126528a89b61fc16a4992e0a245845b3a62416e4998219e64c46d8171c1444993a12669834a234d31022945d16a30468869b5e5484fda556414e25cc35bd1f)
(k 8 33 0x24c4295f14a574df9970af49d6b0ae1cc3f8aa94e5bc3b86314f20cc588b15928c57d5b2c62a48f8b586296e7586196734c34cb38cb46c57430d8113e294b19930fe3045496f4ac59cd71c61a357cb796734e32ccf09319e56c1522b6499a68f8ce98625642895ade1866082d51f0b7186524609a6af8ad861ad6db8618af07756d2705e98aa78b592b0b622c5495b09396ac9867ac64f85e9d638d770349120f6498e310a33c62807a49a9e618cb2b229238c3d8cb27caa84989f04f982c48c347c2decd8d34ac2145e91f49cdb))
(br 166
(k 8 30 0xaf30ca98e318a33c30c5c85b955196698309260c23b86994654c6b86997a3244f96f524524971850853153f0c30d2ca8538ad0b11a625cb710a14c3f8710ba2945c84f98a11e28c8f87131e294569672ba27cbd9552c6314ad87724e29c34cb72de408a991603e8521e49313e29c5b97a2922f4d70429161cc8d96f18627ccf1c65a85dcb595534c6485bd491392bc254d330c555530b515e654cf0c316a54cc51534fc9d0aa97a2be658c53ac2e426cb511f27c16a8f9862b4648cf04996a5189708735cce82997a32cdb)
(br 159
(k 1 0 0x0)
(br 168
(k 4 6 0x2b2c795e34c25cdb16d33a54d49)
(br 190
(k 6 20 0x9b8af1164ac6d8b53365dcb39952be2562ee9b96738656c698a5346625491396d457d730bdabe5ccbf8af33a5dcad96b2de8f9a53025a4b191b)
(k 8 36 0xdb2f62f260ccb99333a15eae84535e6a453999167614468c9185182ac8a55cc47d8f1d62d29b849a3623ec59632d62f657577047da50c36145a8c54e52b31264415530d2b06daba66464a9e5ecad963236624bb96b09354d6d0ce9a63acbd94f15d224428c313e1d6538e30eb314b198916a5e869b2a0c3554ad849ae62dc698a5336624182b589f2da5e4cd8732b628c6998f3126ad3723658ccb0db1b154d810c3061b8a59cad8a32e634c5895f08512e0969396332a2c6c798211f2dc9b89f322654bdaa60721ae58c535dc214871265755515d29458d895241b638c6b86996eb98cb3363acc78aaa9232431ebd895aa666d590afae669c6997f23ecf8aab16624305770ac8bd36a62cc338a5dc64ace29e8d9810cb1722f464a4e1b654cc09892ee5b4a52c6654b5b1a16a36e1c40f638d8f29234d5d3129b96f0af174b395f2722be58d1f23632ccf)))))))
(br 141
(br 103
(k 7 20 0x15b2fe5e49a8e3095aa63024ac4ac5b4ad4fcb197917d56d7717952c4d56913f4e51f0c357415a345531362942ee8f89b18a69ccd8c3312a296f30a9688f85b535153514a8aee62ccb95d2d61535155b0e21529c89b12d44c9f9a616a6b86996d31658cca8d10b76142dd4533623461a922ee5b49f8afa3e35c89981136c38cb)
(br 97
(k 8 25 0x932bc12e1263147195e2e4bd1a627460a8a17abe9950932d4bc98505685a8b12ba2757724c5e9970f6304518d319630a15c698de4a8378bb34432d130952fa57ca699552447d870b599730e12e2d57718257c65a9e2ce8984ea3e2d6524c395f2a63f97d1c62b49590218a6481a24ba3e2f29fa6a0922e44a8c11451822045d82f2143888f0af4e454c6d0af2b42be5351f302a5857d2b08f2bc8993915a18d5d0c126c352a996d4b4614d112d1d45b5351965b86585d86f2f4d7)
(br 113
(k 1 0 0x0)
(br 101
(k 2 2 0x2f44d4b1)
(br 61
(k 5 20 0x29a969a65bc2d53936a6142057701e9a62a54509e15147d350a9304a58579164ac428eb2dc4b967)
(br 70
(k 3 4 0xca97629497)
(br 179
(k 4 6 0x2e618a5785e95a2544d869)
(br 91
(k 8 38 0xb5054a9217657a8a294d31492146481a41a5735143a89530422cc50b518a26cb495d1822943e8d30bb1a4b797a0d35dcc19932f215e6556d14a2542d45488b13a25cca8870ea254692f65bcb59692728f85ecd3064d893765445b58131a0bab58b913a224c1819ae6654cea8a34428a5d95b5243a86994a17353cc52f65a4cf95d1a55bcc3aa663d2d04d8d392622cad9a31a65d85d86989312e3046497918a224d1a8a136318a7a5625a6891f5dc5dd8f14f12cc1853c932bc9c89515c2eca30a98bb916294b595f12a5b54d44cb18698218c511e2b44a86b2de0a52ec3588f15c14a1dc33224ca87f15b2bc0ccd313aa985a8d20c6b18adb0628c8993935c12aa68d72725886b86b8931a489895939292a98b152c524eb14b12d12d23e254648af2beb98d11366c4c3aa64e4518b12f258c03754d771536dcc2939162544c38d710e574b59a63ad35)
(k 6 23 0x5a8a52ed4d12a04b8b90e21b44e8a9112294609761dcddaeea284bb4e05d8eebb95a52c9c85da6a1764d856a2628a95949)))))))))
(br 156
(br 101
(k 8 25 0x4ec12aa79863045189d9a616b53d7334622cc78b6abe14534c7706196e898a711f06993e29cd187b2dc57c7731e01f2dcb1116aa93f0d30b715527d5f0b722c5ad9b33a2be8f869a762aac791349c0ee69889a766b8a68a3063d552745289335c6293f26a2dcdb02bcad30d6709f15212a5b87b14a1f4274852da25c6d88d34413a698c32ce57c1a6a7b0629e898c18fe5bc498c594eae8b695516b2dcbb0c11815ac648a31262dcc78a93a26b4da9a514a2ec698c531266c9fa6e09d44ccf)
(br 143
(k 8 30 0x419821270eec18608a957c9593f34ccb86db0e66c6256b11a32427c10c4f88310a2c4898d11c92bcb727e618698ce1a69b818228a26e4a986288b91523242dd35051336af8c28ee5bc3385c9064e86d12716e4d45793f1161dc338a91fcad04f9132dc9304f982b384fcc31062c424c4e92712a4fcad94b26e59c4f97b116294548c90ee2e4468b11065790e0d304330cb74ec0c10a49f25c6143e93f12a2944389d14f2bc4698a0ce2dc4593b0c362c5787b10e538eb0332d626a6188b33644c27d672ec1865a86189f31266c469a622c5d85d9a2678e3)
(br 87
(br 113
(k 1 0 0x0)
(br 154
(k 6 15 0xa981b57b30c6896e1b69383bace324124c51d616e172324588c554cd717b65c1525b96713e30cbb53c33d8f)
(k 8 24 0x18636c9f92b1d624c4eca712e1466b8bb19e09d514be9690db30aae88b2f630e53d2b14d6044acbb19e1622dab9abe5b86180ecc32dc3289b0ee2ec6b8cf3144ac6145da9e5b56705d09b2dc23c3d94514e5fd5d54c24cc293f2f65a4b588f1455b4549671725f4958db30466c33c5b8b11d6a68c51825e4c5869ab259ca59272a6c785cd4527629ccd867867aa666d8714f5b4b497b14d17228c6799b0ce6294b15359c314ada4e5f4302a78a72ce35c6997f1762a6678b3ab22c4648a90cf36c68a561b31925f5451b66085755b63d9d26e2b21a717f2ed530c5b066d8c19876fcc799714e5f4b68619533825fcc799730e5b56b0c332e62cac9992a6314539cb2fa5e4aeabeb982b5534dc29e2ecc1ae63145cca335662cbe9672f6ce8afb5a2b2ad89b9d6186a28a98a9ae6314a28eb52c52c564b733c5cc5ecc349d55)))
(k 8 26 0x2264f87b2565ecc32ce25c548a72b61826b85d8a722c758e30ad0ae28cc19a61a1554c995d3125f4ac9971d629ca295b14f5b55f06298254c699b60b52f26144699b186c3834cb50bc8cf1865a96e2344a83b94aae97d18a022c4318a604548d12d4b74d434ca985719e56cbf96f13627c47a262264adbd12e3ac2dc468c312e3146d9829d87193b18a28c5d8a51722a4648d11d636c6790a4dc24c66d4d4fc56c30ec186194531218cc08b90ee35ccb89db0e5ec30d6710e38c1aeb99b649a9e060ae6498bb2b657d4b0d74fc16eb994d0ee4fcb390a2aa66c59d454ac6792726ed5819e34d5b4ec4d97d10e3ac5d95514e304b395f2562b6a685d90a25c226cca9629a9f92726e6058f))))
(br 166
(br 101
(k 7 33 0xd311f30cb70555352741e88b182564c498131a5a4b788514f32e2b4c7af6574525a528a5fc5ad5b49c2dc930b725c14cd29b616d30d730299b66b8afa260a2b4a5b8db1462c4568c137e5542985b92e29cad9b7226c18a785798634d2d093a6a5ec89831b1e186afa9612e5ad3f2ce16217b08113a214458ee20c4792753cd98eb0e62bd5f2a247c2751309f52c9688d27e29c4b8d72ec44c47c58d4b2bccf)
(br 91
(br 150
(k 8 25 0x608cf0194bb44c3d95915e60cb585dcbb34c43a3e2e6618c2a922a66d95d2de3025bd631ae61ccb89b17b0bb3145885291275ce395330e0c32ec6089e2e43042746134c2943485d0f21843b8551722143906197634c5190e18634caf03315334c314448d30d25a5771721a6588ca2a63d8578971461864e8d28b134c629b62ba6ba9e14a2d226c5782a64d8af3265d97b306b9a9e292b5845a3e2b415cc096f6241ae4d8d20d21bc9711327c214c10f628c56c519a636cae88fac629cbd)
(br 154
(k 7 17 0x2e60c35ec5ed733961d64f8ce9451a635c4e95d2ed4f34633c2c4db18363c2e64996b0448c553cbd1ae322c389d1d357453ceb2d2544c7aa614f2ba5da2617a53d63060d4f162274af49c2e65b4b49766acc99630bb0bb614b18aaa4e698544b55ac2ecce93a15330c9718133c10e54c6136d1f)
(br 162
(k 8 23 0x304b9a9e499512ba17669853c9f12a2f46b8d30ce61caf15133a574c08950f619d7f1d6186ac8578a797a3acacb8e33c186a79b6112b78b68b9ad636c5ad833826447596f2a233cacb5658c0edb0a574c998d13a644479955cd7734e33aa98cf33258cb596f52c1265acd998353ce09a32c634c618332c097a2bc699c12dea995d57c56cbe97f34664cbba4e2a229e186a89cf0b564d9112e5bccb9831b615ea584995110a65ca59062ded599d1825643385d8a79c3326618ada96c28a999e2deb18af88315e698a797f49d1f)
(k 8 21 0xc086b95e5448f9592c63021aeb998615e678c09b62a65dc2ecc52f458c6b9ab18a5dc2bcc1953352c0abe1770db58c618bd49cb98932a62da1af2145a8a55ecae87b15f56cea83b8c12f6d282a99932aa985797a13e3ac670a996a3ac54cdb13a25c5189530a49cae8b9aee4585ecc330222cd695d71447cb5ac6a786b8c31365ccc39772a6aa84089513a2ecb99932c622c2bccf18754c5e8db0bb3046ba560690d413c5892a294c68b91852242ed1f08912a3285daa61022ecc48c32ba1dca7a4e1246095534d49))))
(k 8 24 0x11f2d41a60f85a90e05d2d4ae89b27e14a5799e3983b9b613e6496f0b531e30d2705294e59c6488f24e36c611160a730c6d8b90cf14e4088b21421c4b48905334ca30969064b8db9620a719e2c431877146438db12e324458d324c7184e8930d2254699ae19e57c6989d1462943b89312e35c5788b2ec12a15e4fc4d8672142988f30c6d8e31ae5e84acbb30e59c5a89f2d6136514524498a29764b8d729644c958578952562eca5aaa2924ac3883d09e2f4aa8aa0fe35cb501590ab39861ae458a98931463b852cd70c624c4b8a583e63c459670ee3d824c4097659c378a30932bc5a87b12a29c3914b0a62264b9b61862f4c796323e938328be96b2ce63d2734cc1)))
(k 8 25 0x4ec6fceb1892bc1044192e4fc25c5551316e6d8938e612727c4b946137276ad86112a3045187f09f23c3993f34c2bc5b8db314145624a49a62143994e0c29454eca491323e53cbd93f32ac48b1234674c48850a60e42dc971b649858ace0a315e4fca49b659c6995d66c2bca48a31625b4ae8930f224e6fc2bd3727657427d8b12728c49d6f27e24c4093a1f424e578931623449f8a723449cbd0714b42b42da2dc4693a4fc968a72bc4085697a28c8509d31447c7307124e9a8225550f43145e9d661827cc30730e4588b18f629c5b95b33c13e5884f8931624dc4693f2cec48cf0e628c1a66745e96d15a69d452ba4d44b93766cbb)))))
(br 150
(k 1 0 0x0)
(br 109
(k 1 0 0x0)
(br 179
(k 1 0 0x0)
(br 104
(k 1 0 0x0)
(br 103
(k 1 0 0x0)
(br 165
(k 7 26 0x4c45cd3f15e54c1266596e2d4ad9451825fc6286a97a0bd2dc531454ec2f45793f1824d85b87b53c4fd390a796e54c278a713628c5a88517a304bf92a24a4dc43a927588b09f24a65c5c8c519219c518b71aa95829d4d276524ae9350d632c4d89d0f62bc3045c97f1426acc089d1964ec8f94f3548985394613e9c829c579252f44fa6e29a938ad09d2dc4a98625c6b91b)
(br 146
(k 3 5 0xa52565249f953)
(br 88
(k 8 33 0x53d593541e42f4959793024dc5d1aa4cc9fa0e08397aaaafe0ba2dd1b07d1271a43288d1122545b879534524ac93b16e4cc989890924fd8d0d51969c8644549d5554644d52362dcc68615a44ac4daba0ba27e6a8da08f92b2aac89932c67591b2ba4e4368af0bd3143ac5b96a34c6b89a93b19609c3695d30ca9b762b2276354a695f1ae34c36a0e16e8d8350d54e46195d6b420ea89272624dcb793328e5fc6198d2d24aca993f1896146257d0b746c56d392bacf83d93a1c45685498217a3546a4ac86a8551734acd88d75442dc8b1a62d6c385b8da5dcc09692c629ea68a69811425a9272ba5fd350cb1aa8f8a9a360cb4d45491b15e47c4786527432d790e356c388ad12b30499937262c1913)
(k 8 27 0x32c608af24c9594727e30c32cbb2c61265395d226ac850b5a624314564c120e5249a8d35341132f4958af27e58c41c7f186ac8d3176544ae90a0c144cb505d95112a176618671372bc51d9f11e5e85da562a258c628af12a5a849a7e35c6990e2b254c285072762b2bf88392a2b2478ac93b32c2aaac90a2566098928ac1829e26cb999516e56ca396322609341d53564448c53ac21d490af4ac698898952d4c4b222b44ac5388b12a2dc6b8d318a324568cb27e2e4bc8a94e4126aea362744ec58cc499d31e57cbc93115a35458d4f14f515830a73045356f13b56c29a6193b5fc4ed4914f5ac1869da7214f60d271594dc9982f4c78c493e758a92d626a61959292214cf8ad33a4e4698c151c4dd13020e75ab6a394f28a5249aa364fca3))))))))))))))
(br 154
(br 113
(k 1 0 0x0)
(br 128
(br 150
(br 156
(k 7 23 0x49c61cce9432e630ab696b0fe4e9d11871836155109d29c6b89db2e4fcb282d6a78971a629cab97f60c6b96534e4fc2746d96e43844d6b694544cf8a72ae65c9f8d763c09f30c2f87731632c30c8f36e63d8314e35cbf94932e5cc9f9655d42ae6d8e633c30c2ecd111333c152899ae36c35cd314e55c50c4fc8f51d5309d19e32ca68c2b0651d67)
(k 8 29 0xba8578a716e5943d8970ab89994f276605612c6578d336c990ba18429e27c8f9552922dca395732c698cf2fe4345e9520a9264590d22924485482c25496e69a261529b85496a09736c872a616e61ca995714e35ca38c317a2bca4a8615233c9b98f28e54cb5ace0e613f14940caf14e50c498cf3064eca38d332c4b81a64eb325b8659121a4ae816e44ccf90312603451b3226e6dac25485a9671742dc710a916aa984895a588ab82a4a384e94655cc0913126744cb10e4dca98cf0b11861326d9532ba3148996e225991e440d4d09f1462a6a185ba921c4bb))
(br 143
(br 155
(k 5 19 0x1030792ec23cd314e2f44a84895aba869175224a29aa2a22754d1b6132579990db524648a9)
(br 106
(k 7 28 0x2ec2986728a5fca684f91e55c20c970bb294508af9572ee49cbc9451422ea619630ce2724b9472a28186895a13e19c4793210e5385893a3141a25a88314e314568a10c2274b710332c49c3384196e4ac618ad0da174a897f2ae29a478a728a1acd3051d392662dc398bb2765fcb51a219ca993f2c6534658678b116e2ec4786d2fe69a2613e176a8869ace6dcc99a520430c3c89d2542ea40d3935225c9d88725659c408d224e5e8a288716225489)
(k 8 35 0x16e44c4fae623c539a632c44d5f33e6449889ca921c425cd118a2da5a9712c630eb39772a6332ba86189c9932ae699752ee54c588c512e58d4d112be8c91512725d93a5642b469b0202c4c314a314264b514e0f64aafa4e8cf12e2ec3c8893025645492216a15734c079274d336c9d84e8b53442d5590af24453857cbc94f60c8f4e4a98b18db2ee1ec459531842d4534ad1cc1749709f16e53c4494d1b61866893f14e23cb195321c5285e4b533c2d4c519229a36cab99616e21cbb036d3934c5a88f17654a8a22656481021c4a8891922a42c4b718340cc89770bb24e674e09473225c498aea54c9d2c6be98119e204ac9130f22d56b)))
(br 137
(k 7 25 0x1b640c206ba9431a2254498bd2d662cbe8cf2765a82d4c314714f254999672864fcd305a93e26cbf94b18a40d3b0cb3446b8be9b624c40cbb19e9c8678db1cc534ac90222405b9324f8db1ae25c678c532c2750309f12a2dc699862d4449651262845e9595442d45ccd54c42ecaca1a35e6482664e4b5881a8e6043988f27e25c6d8a532c4385d92650d6116a4c46795209b2d440d27152224649612a29b953)
(br 147
(br 106
(k 7 26 0x34c0d64f8c517a29c6594b57c3489912a28c3789703c9462ecab9991021348685a9223143489513b34cb394b14e0d629ca11a232c5e98613e2ec1a63b96a2f4b70c316a2c4a58b709f34d470a8a066b8588618d74e44a8a716e3065d89da562a2c8937262554b394b2741624ed5915940c89)
(k 8 32 0x1468189c9a21cc3488914a314648d715932cbb96715905396e2ec528b394f16e51c508a329229e5248f276618c51ae9c83baee2b265851902325450a31768686595219627ca38c31a62b4b113b1529b827cab89928e4ec65a7233aa88af96b5d4988519571670b127ca38b71ae22caba722a4df81eca32ae2944b8a72ce162348bb31622c5b8d71122a455dbf192c1851d8326625c53869152344b38b70f6cf855d7d1a264cd78a91926b53b1755dc16265b22b08bca1a4dc4e430635c5793314e18c6984116e22c688a54e44e5bf0ee18656951262518cb2be2ae3488909f324a4865aee196c889ca762a54527430d4b))
(k 8 26 0x14655ca88132a280bcd315f22cc197b0a758c998b5aa25a895145224d51a22f4c08af15d0af2d45e95aac8b18264b52064eca7aa24c4b08696a430c9d0ae8bb50cc915936c2ae5a83c9aa2ba6985b1426045886917a2bc4494d0c236cb706496e548a6a920b534c538488b53065345898613e5d85393a34433ca91570c328a568c519e57830c4cace33c71028ac196530d672be53cb69a7276c38538f609d2ce3544f8871a26194b17622c3b8a928c30c0f26a98f2beac8c515a2642649d0d22a45896e15a2ce55c9d2a64cc274b70ee33c548c536d39)))))
(br 134
(br 153
(k 8 28 0x46c838afa865549f8bb93e0a944d470a759c2ca669462269d9530d499654ca39072865884b5532c6514b38a319627ca785baee52c9da9202e6a298119a1d4b39a92bd772d29687d2f2324af86696e4eca389336c32c5dc32ca95845c8bd3622246299b16235c6d8bb49c16e6da9a15e24c5b8b88f2324489b11529282e65496e16228c5dcd98cf1265d4179491a26584531e2e4bb0cf24a3d82756157c16e588ba16ea98990d324a236678bb0cf13e29c3389112e65848aea514a792b24e578b392a2a6a585cd472be52cc798117a4aca992513233c5ca9a16e126698cf41c35ca585894d34d3b0b725a6d86d844d6151c6293f2be6c4a597533663c17689a9a53c9d8932a62f45c92b40d511272ce18412616d512865345397624aa585b8f61626793b12740c4b5751472be4ecba89944cd5)
(br 163
(k 8 36 0x16259ca589f17a1969384c972758628d529c2925b8659631d6588a511e0ee5393b33441c8daf224a2ea938b91aa60ca587916719a46c4e96d29e2e5792ec0ee0ee6594f286668d11725444f8bd1aa1d64ea6205ea4a24e6591b2ec4a8cd0659d65b952176648758bd94949c585732da186989532862a449cd514b24c3ad675a449c2ecc315227ca584fa6258ca9a8a2ee12a8d99e0cf49434895192274a28ab9272dcdb032d512366ac528a10b719e549431aa224c79762e416132ca6976545690652d2b285497a36c6293b44c1311aa4f9af12a524baaa25a4648a309e5b45e8b918a29c3788929e54c324910cb30c9d88712636ca294b19a26cab907286818a48cb2861768d9c50bb2a4b28b59aa1c52d)
(br 193
(br 102
(k 5 12 0x14518a54d1b2965a4938a1a5a2a42ae5bab22b29288f)
(br 100
(k 3 4 0x9d24e56545)
(br 188
(k 6 20 0x28a49c9295905886893e2645c85b8951a232c9d0b130caf11b514274a98993145396b1b62a66785da2653c1522c4af0d35cc898990af2e4538a998a514a792618a9d82a4bb2f551061a4e31503)
(k 8 30 0xa9963354ab91b2e2674ba93b14641ca194f29649c3892526269417a4dca794b2c49394d0a92e4dc9692562d2618a792b3ac2dcbb89baae59c16ebba3611b2dc819870a64dca597529a23d531721aa4f9761572e53b0d529c1a25882bd5930c75824cb114e2bc9d9531aa4acb941c3326189111e15e6b95525a3544a9690f22a46893225a146819b626e1aa2bd2b2360d12a4990a92546d97529a678a993b13e2645889320689824c818a70aa1ecb193b1025545196713e5aca922652ccb0332ab96b2c64dca597d2ea30d1b17a588d52066e44f8db0a944ca693b12b564a785ba4e0da2c85897229d310b112734c3e855372184898790ea23c6a8810b12c216e6a85899e5344ada53926e4b39131465d9710a3296cc82bca92e4ba85d9220b92a4a10b72f4244589861624c8db18a92aa20bb2b25b8cf29a264a188f1b652c46c9d94b32d45))))
(br 146
(k 7 25 0x2c262aea6045e89f1525649880f667861cb134a52c4796e29ca90fa44c2a8790ea5d44089117a10623c2a6548a706d34c5e96e59c354912ea32c898a32ec1125e9860a3244a10399624c8354578bd2a4b90a32be2965b98aa88db)
(br 137
(k 6 21 0x27ea894329653ca98a985b9535451b0e2206a6854d6127e0f4b195f26e4ecd28610fa30c4a8a12625d44c9aa31454c910db19a35527)
(br 149
(k 7 26 0x584b11866b5510a90968d0976ac89535a30d5135410e819a120e57c508c35a42ec6192225a5c8c9067a0e354759321864e8758d30ce58cb497f67c38867a9a2aea1854a3617631e2dd0734a4dcb189f29a2746051b3725a4a318a0b59572a6ac8eb29e58d5129a2a24e854b022b2a28a9a3650c64ace16e3acb48bb28655cbb94552c34a5b8d52c250ca2a6224e6d841c2dd5733c9891b29628ccd)
(k 8 25 0x75a922642a619630cb13aca58ba8b940c6b812648af23ac49cd71965782dccb1e42bc664eb0af244a29320b91ac499a623698aa216132cb899a1992926699e15e6486286784a9d6a89031a633498ad223623652c489535441c4cd0cd33c648b92ec34cd501a6ab94b2dc354cf20658c2f4a5aa624eb393b544669520cb2f66189f0c52dc6694e0af28c669b62762dcce94d20637a618db28aac8588ab8e6843a9e6a899564354c515914f54447ac20b12d24dd5128c59d49061ace4dd1b0af0af55cdb0b0aae6687111b0b1565750db276d0a5a145584bd97131e5a47596330253c9889f14e52cac93b1aa5ad43)))))))
(br 153
(k 1 0 0x0)
(br 98
(k 7 30 0x16954ca79550c31531225d851a0636c204b5049275511690af544cb15327c41c5b8e250c5442bd1b29e50c9295d14e4ec818d71963ac6d8cd16aa68195793320443884929a588a888b13e1166587110240c5a99e0a98db12a534791124b481aa2124388b218346d3908fa0e16e28d4f11f32441d3710733ca994351423e1744d8a70e22bc2ba0e204a98b11ae46c5e8578b540c9d92d28619e5b8eb1765ca421a4b0949132354b2947)
(br 163
(k 4 12 0xb90a99524989d2762f48189523e3348d8b1)
(br 106
(k 4 13 0x28d2523e549391222944e8992d24ec4a8b1)
(br 76
(k 1 0 0x0)
(br 176
(k 1 1 0xb1)
(br 178
(k 1 1 0xbd)
(br 164
(k 2 2 0x618b1)
(br 144
(br 168
(br 93
(k 7 16 0x1250bd1792dc968cb179332ce8492d28d861a8a1864e8a2a9a2065ac9f057262344589b12f22a4baafa12646cb904991f2be2f4812d60bd30d250ee344818b71962a4ad055c7f4945dd6b12526c19123d2526e5359d2ce5e41aebb9672ae8d8bb9795144dca29a240d53)
(k 8 23 0x1b61526746955334cb714e24c9d89f0b95342e5250c312528a6997a1724949705c98653503049c9f2ce63ca785722624c9d2b22f29d99615e4ecbb8c34dc32c63cd346c0ae5b8d115723c5e86d9465a44e86d8d32e4494ad08f0b909257ca31ae8189296a11f41d7d1255341a656b322061574dd832d657c5b8d332c2bcb48d715f2a669a365885c85688d8ad2dcb39551632629295230a2a57711f27c2257509f19c2254d186236ae82b577089b22a99450b9664aa93b4b4054ae95506230cdca0e11b2bc4fd250ce41d4b13713a46ccb058baa514b193b2264c4a6a0613720e5788128a19d2a55716a5d44955d25a32c41d0329aac89d93720e55c54ca915347c898549a614510225cb193130a8fa065547933c092aa615a8f9310ae20e8199e19c494a693e15a5399b24e13e6595e15e6b89297524446cc311e28cc9))
(br 88
(k 8 28 0x1e82a6b9a4a25c7f20661c988950aaaae334ad392112cc89d048a6eb88acb9a0cd36d9705d91e9f93b12509d2b54d09bab2c28ac8a68a9a6e5bad21a6a78d49a20af1b63ac699031769b8cf0d25f4af89d09fad6b494d29e658ab84dc8f196929c51a25a44e9520cd54c34c732ae0a534c759724fcaa8698eb19e1a42493a32c5dd7d09d2b43ad712d21a656467a9a2fac28a9a4a08f54c4e9528382dcd319e29e2f2bd93a2443b85ca2613a61a7216754c658ad27e6c4be87712a724af9251535e4a6856ad24e51b)
(br 78
(k 8 22 0xc34e45c88b10229c4f8970924b44e41b6be8ad30c184b926e19aa996e2a62e4890579b619a2ecb73247584985c96e4b43899e3445549c8aa93e548aa9572ce58c9f93b29e3340a6678b70d2a688f26e29c758ce13f4e4bf8be93b27e58c3c89f534b89691694dc4dc890db16eab860d4553ccb0a28b7276a796326e54cafaf22f22a6b48bc8b9aeea2847a7e116a68c915f4e465a3615a19ab48670f653c3c8d1066aa65b8cf14a047986818cf12e3443886729a5c85b99229e5549c98b15333ca915324e57c5b8b927c55caf94f06194f40c4b87f14e2bc3388b1a65c94d1a22729396a19a5b45493933e62c45a362aa60cbd98b27e53c4f9963ac57cbb84b8ba9b12ae2a503332a989106c59b30c678e253436d3951507)
(br 188
(k 8 27 0x2721266d89714e4ec679692ce5f4aa89fa4a58c66830d075644949baee32614e1726786998627c19eba95e17abd8b70c30f45d4530a91fc36c8b0af664172578e225c2a4cd0819a6408bda4a83856ac61b69f8498c32ea25c4f87116e2bd6912aa98ba96b15357c2895930a344a79761555accb033c4084996a334122448612b423c56952a993941c9393727632cc18bb2c6a281260ba2bcb72b44791310721cba88b0a928a6885bb361c4344972ce12a1fcce8af1a26185699aa99251964e49b84595f58d1b)
(k 8 28 0x54cb498529e41c0bbaa6839c93164dca29a63ac5d8172309a629c5d8b529a2544b8cd28a5b841c2bb52514a699e054b3a3346887f54c9b94546c9d8538b70fe1b43c89730c0ad6a4668eb1b61487119e124c88839723442b46699138267cc59131d649caf9b538a5dc750668c2aa88d9524ed69019e5692621c538eb12e236b98baa0e2446112a5546688396a0c21c9b130acc846cb929a4ec4d0a989141cb193b3164dd596846842e4c32d646c26a7220e4fca78bb2d64dca993e272334c91530409761e4751221592e5392361592e5370d32f433c9c89a15a9f8cda9a16ee48cd15932454a4a32c5645142b2c099954d5727e4ecaf94f2ce1452dd851595ac294c90b90b97254d0baa4a59c9f0ac93e19a61996554154a289f27619ea99552a417519a495a15645498b2fa3249f8aca8a8385b8cf19230d1b17528ac88ab91b29a29aa99755a489)))))
(k 2 3 0x4c48f93b)))))))))))))
(br 146
(k 1 0 0x0)
(br 141
(k 1 0 0x0)
(br 67
(k 1 0 0x0)
(br 157
(br 134
(br 131
(k 6 16 0x2f22e4245495449985ca962a4b88ba8a9514ac82a48533c524cd12b29a84849cc53ac5445c971212564a48cf1826d947)
(br 106
(k 6 18 0x1510c19ae644ba89f12a608912b22ba12d624488b924e589a651c809130b733c265310b118218235d2d21249ca59332a41a69694d32c4c579)
(br 101
(k 8 31 0x16e2bc548c14249b8a72c634cba94305728c314c305ba1234d131016a49895116233c30d5928e968690186b09432bc518629822b2588a39093342bcd14b49907315b334bf9b914644c6b88d2fa51c58a665e428c618b726e33cae8c55346494914d18a14e1dd4728a28a8086d9922c240432a12101584d4965322564314db0a8ac2ba94d17551caaa922ea5646d8b731e29836d49296254aa8c51615d4334b14cc1ac4cc9d3452708d05499e3b8c113e0ee58852aba2b6a68bcb221c4989490ad98ab98ac83b952524410c550c618578b134521)
(br 96
(k 7 27 0x5441b6a88d48b15345dd270d2264b0965058aa2224ad9214b45841b93e1452dd0912d51c4b513314aa89684ba9a2a2d695314d35d331270939464893727e554b68932d62f54915123c312a696113255436d2d2923248495e18949c9094e25a3d825430a329621b45785325a5cd27242618ba8a929215490a6212106736c8499f15e628c34ac1624aa8615e30ceb14925a2e62a4b889b1464c533172424898932566149085528a23cd3)
(k 8 38 0xde6193714e204a38a512614e9692122655cad89086781dc20c579b61ec64d971a2968c905b484cd0cd50d571165e4242abaa252424d4d12110c4f86324e0b64846d9592ea6194b01d4428d130caf05755c3c9492425184b56519a988525011b6b581869699a1b4d48b92a25e452895242524a696219e4b4939430a3334b9ab625a25aa1a8e2ae54ca19d613155ca710104990114c5e9312ca2aab08f62149389928e52c4e8a714a27c5886310628ca91931165d4a59512ae4c5132dc334334a38a92dc8194d1d64785385293e3345c8672ae22c4784b49095914a254d499e2e456531049242ba8908e225a42927121172a68a8a9225a84867a2615554579055d2b5649691317a344588cd13a6a49897912b534a4a025b9a6067a425792d1b628c55cc514e52c2796f2020b16242a8810d657ca59490a6162ad89598a18cb9a4e202b58a898644c214628da6b880884a4e5146495312e52d33)))))
(br 132
(br 150
(k 8 28 0xad8b0aaa2c2b295d28a54c4c8ad3120b72ca1cd5918634c56868a7232c6699e5342d4334af18628d3f0c31a6a38c10b7a0256c608d528a2bc6197a1a21a2ac95319a51d330a71a2ba828d2b17a6282149d1362843487312e514458911322a64aca78332a453469a661524f83a9465d428c9995e2d42bcc304fa0258cc396f56c16e28c61aae22c4897517a1949995b13e514c505b98a6086292609760c678af18624c518911a6194398b2aae56d3915549ca39b60ad15e4dc53ab634c479532862dd21)
(br 137
(k 4 12 0xcf0a9a425c454a3e28c999432ae58469937)
(br 153
(k 5 17 0x11f1393046297512626c4b9b633c568344cf41c514d31532f4518d6ac23545353f)
(br 144
(k 6 17 0x24d57514668b52e623c52456865ccb10630cb98db0ee8fa9a2ba698b9a9e4ac55c5ba6e182574c51752f2a98a31452a656d43)
(br 166
(k 6 26 0x5241263b92713a1cc3350136c335071328f8a299e17aa58b7aa223ea3849cdb32c30ca715a354aa8a2a7e1451495bcaa95336c568a74e4a19611494dc5195d)
(k 8 31 0x1590b9a8a2b261867ac66b41b6549512c629c4b8af3025f4b29ad54d1f0b531466a0e5bc6b4cf85959f35a5bc6a8d312e29c5149fab28fa720565450c164cb18cd2e262c6aa0e0b55155331234d1f2dec88a295935aab86d9572b25f456939182b089c8d514541c56aba50c0a295a28a5b8d516a5f4b0ab22ae6d9774ad01049a8a15c359072aa54460880a72518274b0a7216f344ad9511aa36d5d17a9384054513e5845e97d18232cd69552a650cad8c524e9b815d2dca295120222d392b229cbb88126e0b530cd51d6959570db2c2938bd60c4fc9c8b09395249ba8e14930a28ab986889f17a59449aa63ac564c32a24dcb598f15a8f8d51534fca79572ba5854b0354b50712f24a8eb1a61aa658a2aa2694b598f47ca79572865845153928e3249b8cd14657575))))))
(br 178
(k 7 33 0xa91030e24795d161534b4855c4b8795355316a9697d12751460c16e409534b52b0db4c4a5895ab22564c4d50688a94e51f1312c2bca021573349894733e5f450d452b632c938d52b252cba9072f247d6312d17112a2f4d195d2dceb9c935a2d454ca933e51c5746695330a5354310329c40cc514d4acbc91f296564939751aa514838cb4dc54ca295d3225645197528641cb096326e4ad4919227460933)
(br 106
(k 5 25 0x80831e5b98330e2e46190313a67c628d72aa9593f1a252cb8a724ccba91317a3045492d)
(br 131
(k 1 0 0x0)
(br 96
(k 7 30 0x4786291a0b705c92e6191309754c23ccb47c47c7713628c54c629852da53c9894916a24caf15335cab86d85e96e1dc6b86d95ead85d52734d4d040aa65a4658a99a65acb797969c1a62bc5a8cb24e31447d6f32ea68b92d655c6b94e1d436c65a5a2a62d6a2a8627230c6bb1609d2343aa6e5f5210a6a421868f8db1525e4b12c2554a3933)
(br 76
(k 6 22 0x10322649c9991f2d4a58cd19636c4a8698cb2e25a4bc97d28e4dc9989523e202988cd1722b495aaa344628ac9792b65449394726647ca698918a20465971322334a593f51449ca28b5286a4975)
(br 176
(k 7 30 0x12d0aaaa66990313944ca58a993936c64a024fcac97d29a1b60af314aa9132c64dc315892de345a116a27254896ae2256be85b912534528b92963255d17d51cba867d3909f49c9b8b91925dcc494d27e3454517d5e41b6c4aa21a29984e5010db624bc94d29633cba8c931e4dccb1451b6a4931)
(br 144
(br 143
(k 8 29 0x12eba9591755c4d28624cd0b72743c9713222945e84e9a62b2658678cb1b664a8a1a65c8d49452d42756f16f28a2b2c395f4e428a2bca9a9a5a4648b930e29cc50b71a625cb8997097069963274a496914e214ba9532dc525a506696e12824caf0e432cc527e53cb7a9a145275772b210a515510b897d2dcac9532a25dc5c8a71525a8c68c561cbc8755b41752ee2754512a3145ab0a29a9c9690c36a434d4932252caf8ecac65ccc597949c2dc49d852deb5937)
(br 156
(k 6 24 0x22c0d7514ad32e36ec58751626a42b4ab96b2daae8a518a3362e58518729a5d48988b5bc5bd3105ba864c57d2924ac4d99e3ac15ea29961b62dc6b8a728c6188f)
(k 8 28 0x2b627cc513715b28a2a2ab8eb314ac97d0eb12a30cbe8d330a2d4a28691925654d0b929cb70538b119230c4dc9f3146899612a5681cc890ae2ba5c95f2ea5dcb68c92d26a4ac9531432ba344a985c96aa8856d575e456cd715734a9582a4688a51364ad575bc6145bca2a865652d1a52b6988bb96f2da4c4bcad62a25bcac8cd28a9b8668b535e44c25cac9372d630d451622ead6864ada5a4968da62c514c18cd2260f6254d314a31458849ade1512a4b515b2a252cb18c5292344d18db28a44cbba6e1431e46a58115155c898579a2a984a92d1495145a88314534c34d1306113a1d4b4913172a98a19131a226ca48af1b69b8d2153514574498772ee695511435bc988bf99a1b6b58a9a9244d792dc0e65755b2964fc1989f30627e6183990662ccb33c5d48f)))
(k 8 38 0x1374b4a2985684be850d0105ba5a6156924e286a297d6743425548996d35a54cc29512fa2d5012de49db102146d8a51535546896e32cbe9594046295b28ac4832d8914514aa192735252c5882d52d574d697d2b2554ad2660b499a808892a25148193f12d2b4d489530a2d493a9a2d68f9791922e447d4905151f03399a1a636cd696e9586d96209d1865b96a2944acc5127554678d712729a564cb2064fc0a523caa92b2dc2c8cb16a1b4579031a296893a66196a584e96f1a24cd1340415129a61c6b8b530c4995728e5b4a795b116294968b71a65542dcdb1552c4c48a91963444ad5935a4cca58bea26809492e24fca302493a1b4549711a24b5311729c975))))))))))
(k 1 0 0x0)))))))),
(br 131
(br 148
(br 79
(k 8 28 0xaa88496e53c9f9170c6222999272c621c978939624841625e95605ba5ea48ab25645c5892126a448498c147c1ac9089314e4186093327e29c908af1624e8608e61822d41c4af2a221423d2f12e2ac5b85148933a15cb995f24256ca79464d4938a116345c29d590b512e2bc3e88725e28cbd30c4bc5b93324228c558a70b72c47f0388632666091f0fe2ac4385925e4d4908a11629c830c4e8d52e69f94f10e1fcaa93316247c9d899a5e24ad78609631dc47c88a8e25c484830932545186a8a31472c5350b128e2dcae8932a621c61b1a0b29c8a994224247c9989396228c8497a23e2429f8a92bccb)
(br 85
(k 5 16 0x3388fa4253c4e92f10a4ecc508312e5e87f1532bc4785e9862dc548c1)
(br 84
(k 5 18 0x579828b906214a38cb0ba354518970c61064395f11e54c5b8b5)
(br 101
(k 5 12 0x30c7508b4fc5b97a16e9092f045a421865e96227424cc109720c484af)
(br 105
(k 6 24 0x1ed532bcbd14651c528630bd25c3696309347c4084a8ee2244e8a709522e60cc10c14e43f88f1170b10712752117a5b84a8af0752f52f0af1aa45c979210aa8792dc369491062f4b123e22459)
(k 8 33 0x8b8794ac2dc28a3c83a9124f4a68b724c54cb125e58c26c1d49550cc51421dcaf2660de3187304289087a1b44686712b2842dc93314589460bd0f65796a03a8793145288d0ee284af0c61cc60ca30ae18a8f8670952c43e88913643822caf1465ac428771534ac978fe12a4e82542dc5eaaa0bc8f9450a628cc513a1fc3b92e20c4781266295e19c3f95f11e28cb19330e61dc4194e236a3828654d2b22e2c4b195e1269f94711e60829cc50af0851d42587124e4f414e9591a20c8893f2f428c6d16a15e29c5097f2be1b4a38a30d24e4930a318c4acb116e1066088f112274c30af0425112665e8a129c3f87d11e4e49788b11218f23e6a4b296d2aa4fc9aab212a518a297a362c88a28ba3629e895a9a1169298a0a994318629c9aae6254af25e47c368a33029080aa30c9793b27e6295e2f4b106197a24c831641466193f13a22c4a8c525e14660895a4223c4d9020932f4458a716a2c4d5))))))
(br 136
(k 8 29 0x29d331255bc20ca9a2e57c4794f28626a9793b04bc518952748921255ca597116a30253cb88c14fc459252663343c8d316e4d4aca7a28e2acac951106554438cb2764bc61afe33e32c618a310e55430d3f11e274818952be1334845a8d5182264af93b2b48b9261214f4a193358c15a4cc9a94e9c8182a390313e4d4998b529c4d8a525e2e43f91712a9584e92f25652ca18592b2304928d312f1dcaf05684fa56539172f44cc9789330664c6a9732da5949a92b12f45c2bcd319a2ac5284f96a14b4f49f935242124bd14b2e51f)
(br 132
(k 7 26 0x13b0f654481877272292578ab0fe4f4a38870bd314698c32a62dc5195d26e2928d84ecaf29626caf9330fe34d2b0cb29c1474ad412de56cba895141186a8a1a0af40c6092b1a663c5294715628e628b517a50c518c316e54c9f95d4bc4354d)
(br 134
(k 7 21 0x4398a18a29c579861fc698a39965e44d56514113529c5493b49451d5b1252ac51c971354cc504b729e23c4ec9a97512a5645789d1864f89d8a398a4944192b13652c3787f11e27cad86294928a5b95715e8b84f92b0b74cd270c525655521)
(br 97
(k 6 27 0x13f0ce2449b9612825149d8b929218c368970ea24c9792105e91729a494408b709158c9d97f23651cb48691726294928a4e55b15a23c4192b0bd1035053d13e2924e951)
(br 85
(k 5 24 0x2be8f8b71462bc5c9ad11e116339491069096527a9c8911525444f8ad28e4ec608d5)
(k 8 31 0x32d21059cb5996204a28cd4849f93d2ba26cb2a5e04f90333e514408a51aa8f8bd19a2d44d9654bc4845c89d2ee99a6a26a2664f94e16a2c45c92f19aa68a312f54425c5a8cd2c64cc51a8e1a647813e8f9969d8578b110228c508a52ca29ca18d51522d45e94721c25e2b4a986732cb193728626c5196f11e5345c93f57c49409f4bc9a925484608a117a242bb9634cc4d5472864ecb70a0a6647d1b0af4ac5544842b4b728a4d53327e25e9c9650ad47ca892b2769380e29085699a2bc5896d2ca4d43d87f34c4395b2062544089a8aa9265fcb197a5745a83f96e23c2bc9f1552746a89b45c22e3a88182442dd554844a92f2da5aca2ab659422d4d2a24f4af04ab1e3543d88722e6048d96524e4cca895723e9a8811591221c4a69412c65e85eabe04ccafa4247c590c628c50a722422f49132c564a9a5622e33845a8e4ecc5)))))))
(br 139
(br 143
(br 87
(k 6 17 0x17a13e2c44488b13725a4c49314548c4e529093166889824d42e61dc794942f5210969822c4c50bd1ac2f44f92f12f4444797625e24c870919821829892525e444568b910e1ac99)
(k 8 31 0x2ec2d44e9290119310b6898432ae25e4e4529352fa0cc3e97940c298732562961fc3188d07e21c2e8532ae2b459cb12cc5ac5891e0c65482cd4b29c91976254d511624c44c588572222d43e89d15a514468259121bc3b84f0b528aac881a5e14c2e644d2522248cac93b0ea1bc9791e17453c4e8a90ca14c950b355c1e48b304112254c116a4449a9212d22845ccbd2564e45685a87721cab8e20a52222b45896614e4988925e4ac6099a08d25e4944589d2265ccc116a4d4528b115a25cb910a0a730429c951624c80ce23a4a98220c2043f0d625c489211165388d11d15a48441afe14e5286d1420ce44cb90c12a44e85496218329c3396603394e6089d0392c41e49312a4f8254469820ae5692113a2c4408a51263345c8971fc2ae5894b12a1bc0813045693e25c670d66a82d89709f2a52f0b314c25c9a8d52f425c6334c13a4f84f9623543b9570932f47b18511624c4a88512525c4492f2421ecc5))
(br 148
(br 91
(k 8 24 0x2963a8af2fe0fe1d52d0b30af2542bc4992324e60ca392d14f2ccb10af142a5833a6e18a3282c8ee0ca5383ba4a9c8a5a8a06295e9c8a52265fcad93728a4b4a488111218a4289d1529084e565075444a497f0da494a292d1022a52f0d518a5e8574aa96b52c16cb124e4c4a095903591230c2d88f142194aea5e2b2538978ee0d3444a392733a9a897a8a0729086a8b526a5946095514e214578c34e4284448d324c2c6a580bd552fe25c8922692829cc114b24c9b1212f49f09ca9e8d8b98449452821743599110e2d52508931e978549aa19429cd312f1dc9391b2422f51d0929422249a8d512f2745a88709698289850a72226528968773143152112f12f44cbd121125224dd850a724988992148c354b10a12a4bb)
(k 8 36 0x11e3545a8b324e22c5497324a34c4e91309d15514a4fca094726a24ca48812fa11e508650bd5ac92823a56296a2861a7225e23c1e87f26a515592ec3549715222c4bcd327c3545d0d514a174498a911634c890a908923ca70b32542f4458951524e4698a74842cd1b027c3a8bb3543183f0d51a450ad64ac9c88b16a46cac92312630cb1046cd32f47b0bb08f14e13e40a2234c4e8630fa2a4a489797a0d327c4d91b27230c47923126588b50ba1264a89291617a2ec5388b0794941f8b10ba14c8d9662724bc929490ba2548d8ee6085d89309529cc50a913a1fc939452921744a92d29e21c30cbd2fe4848993925e23c8d8a518a2845a90a0a130c1e4a926a2944385d97a16653860a722d42e8529a610a4e84598a25e4a8b113912f4ac8e93127e4d492a3625e2545491d272614a285e94a2c462a4212a22cc89210ee5643052f23caf))
(br 163
(br 83
(k 7 18 0x609391321aa9689f9391dc428609614c48689c8c144452c194b3494cb8378ab9669588909f0de334bb02f1621fc8189f2b40ee9f98613e1662c64fc9895726a224c31e43784f19a0b627c3784b13a20c4583c9662249296b5fc1e4bb07f2b46a85989c9824a8ce1aa24c919352921129683289aa968885d96f55c1953109f2b4204a28448b94b4939574941fc1e49f2924c44c55f131254888bb4e42726690d28a4d48892d2ae21c499231dcb7)
(k 8 35 0x21c4987e05aa724d43f0b116b4b4d512a4ac868aca622969286b17f2568893e15c10621d6b1bc2c41c54f14c1624f93a46c3045f08d96261885125176628771492363044c91d2d20d327c3886b0f25c4608b52ca2649b88710a2543ba7244c5d844c7f494a295929618ab781fd1d18a1d44492327656caa94517617692926236514cb85329e86849cc117251459cc52362b4ac94f5842cc628d54d42c49d0cd4c42b49ca225b8819272724c4888b2a363155f0b11750929768987e9f85b90d24a13c6193519a52c9587705bac227427cd529228416ea58a14942988310e25c4d51113f1dc9583b95a334bb0c117c4446688924e584a090d1aa4d49894553c4a91b1a63385886f12e52c5692b10634d57))
(br 105
(k 1 0 0x0)
(br 149
(k 1 0 0x0)
(br 78
(k 6 24 0x21a19a55c618c156c438608ea4fc2f87f15e11e5383e88f27c2dc670a7244588608af1622dcb90f6214568a90c5226104588a710e254c48a93544c91b)
(br 89
(k 5 18 0xd514ead8499313043545d0c51c4cb8672ec355390c15cc2989296e26c444608c30ce26c4a95e46c56899)
(br 73
(k 6 22 0x2ae608a10c144c5a8872ec5289b1572bc428a7122254495390a7334484ad04faf2485110c524244c4a88717229cbd1572c44c91b)
(k 8 33 0x21a4b4bb12529c3887b11616e4bcaf11a2442044b4629552dc469412d21fc489312464d48892109095e4b4ad0ad29c2dc8730c04892d26e234398832944b976ad88193623c4388515a0d65388b23a4c4d50c51aa2144588d10e29c2ec9b2aa4744789f24225c3c8d2254314ab89f2aa2344a88b1222b43d88514e445590ada4a2229793112a22c8e8af2d440ca90b714904fab65b8650695a4548ac95a26c438672ecbd04f8b7354b112518644c81a722b61ec97a3626411e4f96b2ae4bc528b113619c3d89910a46c5b8af27216e45881a262f45497208192d15e524208b10864dcbb152152298888b118c5a86188f0a62d437972ad87d10a20c3987b09f29c9c88b0ba2b425e5b9362644a9820614972ec488ad27e5cca99030e6ad88d10a1ec438c12222c4314a711646c2ed3912a264cd)))))))))
(br 143
(br 141
(k 4 12 0x2722f45692b29e4fcb99371162ccaf963)
(br 83
(k 8 37 0x47415134d4729220c55c2c6a39732569e877132598d395f4e4478292baa7a5c4cc9672ae6245c8992d21bc9c96d2a260c20cab0e657c44ad613e8e8698d61964accd2661ed1112b50455ca92620cd55c4744589532c628a540c11d51cab8892562e5032664dca084a90a334af95914a314a493f2523542ac6096d13a2e45d93912b354428a52ea1fcab8cd4452313113919a9189f2523049f8d52bea28438b31622f4ab87b1121a64f8ab1aa3349492b4b42962acd68cd31288a4213210e4446aa8e1e444465a724b4988a91724a49088f09f1524487b11d1125589c8ee56491a6a0598b916a5c45491d0ee2b427883292a393e2122b48718a5043d8cd24248d25)
(br 89
(k 8 29 0x5ac9e94928a5d4939312be4749592126a34e13a2ec176a38ceb5893abe1cc458438de1342c45712764c3084749f1fc354930a623c51d872fe1dcb3a060ad2ce14c6693d19623d3f2764d490a4a0699aa2f4ac8bb29244cdd99324213a0fc908af12234c38ace2649f09e9332e660c488ce34c9a8cd2423f819c2749f8bb29621d472260a41f93e484c499628e1784fafe02c8874fc9c95f1323386123a2ecad0c093f2764e5a72421bc439631a6134a88610fe1a48e98319a5fd2b1471dc484ab0a623d1126e08712aa388d2822f44991d14740c2e89915a2c4668a3a261dc908888cb4ec2988f25c62957)
(br 105
(k 5 23 0x24a4f49f23a5946a9350de2645092f14a274408c10bd1dd112ae09c95a4f8a526e55d091723345888f)
(br 98
(k 2 2 0x2f44952f)
(br 102
(k 1 0 0x0)
(br 92
(k 5 20 0x30511276564a78b10f623c9b93112e4b4979212460c14bc49897246485032ae51495935)
(br 90
(k 5 17 0x25e2f42e9132064ec9187b0d52ac588a91162144c8ad12a25640cc1)
(br 88
(k 6 26 0x3585488b27253d4733e28ec499608e558531261742bc9915a08e4bc4b4ab1266084592f23c26a65a4259c3549714a819232764a49b957)
(k 8 43 0x2260bb31644448885132284cd83735656cb58a944cb19c3306206b994f0a94d4a48952562c65683b51c2b92f2764cc2541c4bd13e2ecb99352c613e819210c14bc5084f996578731572762a4830b197a24cc193312a44c4c93b15a31828e8192526a2449c91127e4ac3188317a284ab9232422b4bb1dc40c7b0419822f49993b49c0892421f4488691324a43c84715e2a4939964f87f23a424a49032564d45e8772462944a9161aa02597651c9f1064449d85332c3f8730c615e3d95725c2bc6a9470c64944a8a127255c4c87b027d0328e4fcad26a35440cbd32c29881a461cc4288b1264382b4a909f2ec8f09798214c3388b27244413d4912f20cab8a526a2842bcbd15a1822e89324223c4b8952ac206a398f2fa2045296727e22651c9faaa1523c8931132ac458952be0872262bc4a9332c624c9f4249d92922225e13e88a421113552b0979aa58c49947116294b393b1562653524655c9d))))))))))
(br 91
(br 147
(k 7 22 0xb082553314d52c598a3286286c292129c4d5732b223a284aa8b9865ac29d962133474b59670b12bea8a4611d1948f0b153d0d12d4e41869a9253149e8a3a520cb5043b9832a256cb28c52ce48ca39571424949692f272898ad)
(br 154
(k 6 25 0x6993e176aa9454bc5559904953c2c8a70f22642668890d17624c458b32d257d470bb5645c92315227a12a978bb13e4451d0a3a1a6288ea764c44bd2524258c9c929)
(br 142
(k 6 20 0x24c22499aa61dcb7899985435371211bc252979331121fcb79392425d85d94756c4785d95e25e9e894aa222c4f89ba3617a8889b9292365d46a93d2a251c9d8b511627cb1054d334dd57)
(br 156
(k 5 20 0x2424bca88a12e6514a688b2ca51c9693b2ae4c4538bb24a27c84911)
(br 89
(k 3 5 0xad21252486929)
(k 8 37 0x86848d0d25ea38b1096a5e14d25a5d4a19612965a5135744c5570c659ca0897a4625ea396f0af92f4dcb093d2822521dc6186328e1c49190e17a65a12274284931372bc928890b11fc25e6148116255cb08650d2274368971121fc9e93124a4a4a0a92102478266624b0a5e314a89752964f40dc4b4b69790e2584ba9632ae52d8944cb79712ce554a490d2f45789d2821fc47889262a78a4a425d889825cbd4a49510d4ec0c109b4b49e855204a395b2c2334ba95724a5545a84b87727a508ab15e2244e87f11e5da2217a2ec9f0a30a292532ca38b51462946989912e1ec4794133a63cb295710a4a52f0f2282868872c65544a93d16225e89886a6221a9093b2a42f448d5f0c64b49086f25e4a4a785eb6e58c8889f19c444508a50ca1c4368d328e25c8987b12a5a44293113e2e4a792115229cad05181d45ca5e34c6087913c1f95f0de17c4e8b10fe54c8892551c5489ba428d88b))))))
(k 8 28 0x11d2565ac48cbd12e554428b526a294ab95b09d1352ca2ec9f1422145a8d313255c5283c97a2e427cc14442068498a23a988888bd23a304950c546c445250bb48432c608972a413913243a3a5545a8c318a564528c12425885fcaf90e2464744349914655cc32660cb1622244aa1a4f89f9562069584f93f26255c528b92b448d431aa2469c8bf93f2669288691e27250c988a9292564a693525a9e8b793d13e5949993926259cac8a527ea089e9234852704d53d2bc628bb05daa24ad232a64c4928811664843150d2764cca3a6e17a10e8893b18232c4bcab2661772bc4aa7e2b69295311e2a417a8892e46c4bd1d0a54dc458811664d4919474a489893))))),
(br 103
(br 105
(br 131
(br 97
(k 8 30 0xc089d0ce53c1ac911392d42694910a21c9313d2643c96b19f30e5fc46d772e65bcb096729e12a4e96b09212a329632bcac88e8ad2c42b52f0b551c21c7d05a9aa124a1117204564630872e41444686513215c508850ce0a126a8b9395145c89d28e538508ad17229c4e84e92f26a579591029582748712f29cac8cd22e2b6908af4441644c87d10a21ca28491024445c94d25e2422d4978891212e45d46710a568790730f24bca7056a42a085693a06746c6a95313951c4746f2de1b49796b2b216a888812448f0b912b3349085ca3a8688d8a09264bca387910e1225386690a5644756506526425e3696a16a214b395925e508810a14342b5110ad35509)
(br 88
(k 5 14 0x9094e38c1ed1b0b51c49589d28e15a418a51724346a88b)
(br 87
(k 8 20 0x19c434b2a5621a4851b0a11ec4e51707b2d42a48d9531724d45089d2c61b51f0aaa5642884932142274328e32444bc5f4468499120ec245391412faad9510735ac12644a9a424152a289211a328499172e45ad2f484ad00dc0dd5324ca5b2e73c2494d26a0ee1ec5e4ad1425f452d65090a8a46d3d6044d4d690e04d10ec099706e21446921334a784253d2a238c86aaa1262846854b12a4f42a94d10a1c45346f1e452d2b0494bd1d14121a1cc4184a9221fc435832f256c5688516a242249092de5944e94a12f2745293923a2e511)
(br 92
(k 8 22 0x2ee8f91113550c8b8c69392c21c4508990da3545288550426a51428a4790a2b5390da0a950d2106d2d436c9087522c4ca3a10e36d65121222958a0ace24245c9c890a565055d12b5642a4a194928a26a908a1132204b58a52c22c2cf9412b2444b79652ba9785649095b2a653c931b65c48892f43411d51d391aa594a2ac619f474ab94b24220423e4bc732b4ae9592224344e497a8620c48488ac62c6a3851c6712620c4ca561b628e4791113a5749092f21ca7)
(k 8 32 0x50c54d352365944289d1021fca38890994bc2650922e0e6bb84b0498ad4741ed2109546c1c63544c94d2925551d2dea188ea120a712147c932c61d4a38872de584388490ae3544e8814f44d56b0874bc1649088e92220c2b87527227ad983328e53417d8313962ccd96311d26412a60d1d0f643853d4732217caa95d29a29e9a95f2961cc909872de62ca1aa617528e8ea5e0b20a91753d13d21c9092f2aa53445a125ac4bc811091264844c88ea721aa9a8979028f91e1532d6634b786910a499612ee594a3856a3a4d46a89925e1c5172d42d40569261d44c84790e15c9a8a71493553d08f4bc2596a36c31a3a0942d44d2a2274458892b245ca10388a90674bd212941474d44396a2742b443a5e4851104986a9454749796f2c6484b54aca090d)))))
(br 106
(br 139
(k 8 34 0x14b2ae8e88108e94b11d2cc9e96751c5286112a234aaa721b44293f2ba2744751b13f1114e52f11228e244a90bb50453c1472cc794f41949f0d60a63e95d2ce2244e89522c4f54512f28e23a9d91b2c62244e95d5bc29ea396727a9683d8a911a294b90ad1122ecc30a39792aa4bc2287d0e28e88528a284548b92ce30c9704a96620c458b938c2265984e51127c3888928222c358970b32e446899152514588955942721c45693a4742a49111211a3b8599161b41528e92e2224f830972176428be986828b189a94755c3689d1392d4a993f2fe23aba8b1a5a2ae9788114a8f816a588bb29252c2c579099162598811129a98d0b1504309672361669e8c313d51426abaa3a0b54756911b2542ec851351b501)
(br 163
(br 142
(k 8 23 0x3e853d2f1b4164831265f4244952562cc10643aae29e4784f49690e5091f06d30cb18488a944c22623c4388d91309454c3f4e4b78d3ac64ac4149caae5148492d0b1256a885892a3b8258c35fc17252c8702e44b4bd4f0ad30c29ea897d25a1d480aea25e8f96327a2d28985492a26a488ce10e4583387918627a3b8b14ec0a913e589221165a96f09755d430b526a4f42c4ad9222e4368b0a9626a2447917d2865d4b0952554b78c6aa22969589e93951452d090a8a969684a92d152244a28b52aa978a48a91c12cc5c8b14ec47)
(k 7 26 0x5d8212a2966a78599391522245089312a294c194b09625d1b0a92e42b4c30528b94e4548a144c2ae82aaa23e28a8da7a40444cb509ca264bd350b558c18684a5a4ec4e4a885a8b91669687920a17521d3d09ca7a898ba889a724b4a893a28646c2851327a4ac96a6a16a275810ad25a2d50914322c4f56313d2269da220439762cc898a146c4184713e2028f9351162023c8b52764b4b1))
(br 143
(k 7 20 0x13531e2ae9e848aa25144094b14a16252c2ae5a942544cbab22145484e4b11664a84a8b909123a9a8ce26a8989d157424204aa93d1454d4898b511d5dd2f0618b51265542b4674249face2122a64bcbb0ad24cac8b11454fcba94115163d051772ce1dd2d)
(br 151
(k 7 23 0x5ac2d4529391422cacc85d92e1425c84e45369d112a622614cbba362aa5dd5705aae23284b95a16a9d8b5967172524ae95753c4e45da8a11b2944c84fa2655c5493915a848a8859a228e8e308891319c475775bc2a22ed572fe67c238ab9861ac4457706e38c2ed6f13e9585dc3689511e4446190e5349a8959662cac1854b0e5c46a45b1095e423d572aa4750d)
(k 8 29 0x9c98709e94946ca095d2aa534479454fc46c570ce2828097f2b259c5948da1a424898cb94316527e5d54116520c4c9a12925444797f1c64f4a291b29a1ad2d0a188d92e1b4aa92d2825dca6b1e16a4987733e1fc809a728a19c95a3a1772ec5a8b905d2c461d6b212204ac94b2cea9833b0609fa564743f9452264f48890e59d5f04e4a8a3a4043395329a5acc099f0fe4fcae94553c53d2d2fe46c4e8bba229a8434b12aa534ae90127a4e48493512244c5a9452229d846c8e88ea5a3b94b28a50cc393d2beb785444ed3d11d5543394d3424149fa9e12e8d9a7336524bb88daca57ca989da82204b58a512b2729a95d13a564564b29812fe5dc9d9354444754510d42557)))))
(br 136
(br 139
(k 7 18 0xae8a3a6a62c4484c4c589ca6ab293b0ca584b91572729e8aa8aa93a968ae85c4b94b4575491894f42484eb02b78969991725249a98b2fa4084e83aaf25249c9220af264cd0b55a45749a89ca6227eb79812ee4b4a3a362722ae8da422364c501)
(br 144
(k 1 1 0x11b)
(br 151
(k 8 24 0x13b5bca710e5a84f2d21643f8568b926a1ecab8b50fe02a4c9861726d8618b52ee4ac4c8479021ecab8573342b46d05390523c3d93e1422e4bb9572ec10253ace2bc44c3d88f2cc2e4544312ca5b48e9a910e2a29a9850d4972369890b9524ac92d2125a413aab844c8714e2443293b13d1c4ab96a13e6186713d2ae5d85d91209d51cb913b2b42e4db23c5245255d26a4b4bc84eaa2424b4aee172544b499521215a89959292b3826423276224438119862ec478969422a25c86196a1ec244b489aa5627c2d485176224570b51c48158451c618a88b92ec9c85c95a29497157172256b291315a0a511e2e4b313a30a5a88995a1ad4712e0ce10a4e99f14a0e25991d19b2b4bb15d2a2bb8a49574c44f52d0479762942b8b532e1ac399775bc5dcaf46c2944e9490b94b50d)
(k 8 30 0x5a95920259c595392962ce9e9972a25bd2b22610a2ee5acb514a414aa9392fe98827c9c97d0874f4808a532e22caaa62c385a95713946cb18912265bc8695529a544d39971b657c8f0a8aae9d8b49132ee4c480a6a09933489866a6256832eb0aee4ec6d93d07f434b79394b42869585aa5a30c5684e99a16a9a93915e11e15a5a97213a8694e1674b42e46d2d22728d95113155c9714926218d4ac5a95753433423c874b44ac9695750c425050b54f4262b79492aa59c3c90510e5dc4e8ae96f4ac4502a99a50d3512b12b13a5456127c58cc6a264e42262e4b530a5fca894b0cd4b4849392568e826a6687129221cba885139274a195123c23cbb1021a45a52d2566242ec890bb1f44b44c8ad0c3474849420766048496d0e22143286925a5449c89d2961d4930b51762157717709d2b4970752725c834a0a19a5281d8ad1421bca88b919a19a5298913a59a36a387b))))
(br 141
(br 139
(k 8 23 0x53d3912610215e9c866926a298f0cd15e6189706f2c430d474045d42a42444a96a1e437a7a1721b543149334335411650b32d4a49574c42929c90a27a51cb14743344b84f0f21ac58976132322a28912825f4a3a7e15a2bc44897172504488b128e214a5aba274978a514913d0e25243e8c31666042cc7b1622e452a7238c1ed4113951c4e4a39654fc66a0a1571665e49785f474a593f2fe51c5d95d4d4474a396111260c4e93d25e5252d05a82a57d2b44b8491022ae9a87511d1e4528514ad2242c5494f521)
(br 163
(br 66
(k 6 15 0xc310e0b67188291e23a898910470a6152899762fa5288106708e4ad090bb27e4ac968ee2542b4cd12f11d4e42a5092d423d01)
(br 86
(k 7 25 0xfe8e831a0a20a09144c6191d424a28a909350c53d2b19c2cc529422f644c6191d54420a01e598ce2c45b09313c4e44150919a378488a91ac11c4b10509e9528e95d089a3a30c82a722044e49d1dc2728294f2124b82e5050952828eaee27a19a425412a22c45c84b16a30c9ca3e0da57d3f12b1525744093f2ee132224c323e8088e88e99a30d2d03b89d44c5a9432a624c9689c87f30d35)
(k 8 29 0x772cc16a4388e8b52a21d421ca10ccb58630b504e6191f0b51869688927e1692d4ae94d2a22249c91f27e808810de4785992f2a219c5492d34e1bc4494317647c9f92b33410e548b517657427a4c8a11762cd1d0de08f2d4cd0a94ac1183709644c23c754242a5770548549322ec379770e28e9260952a42587f12638c5da8207523c10e2651d1865a8b30b55dc38d2d112535351750348922043f976244b087129a0dd05082b1a55cb69452864f41e9770962849592d16a4e82cd4f0824ac2648716a4d44488d2ee4b4a509a90e5888e89925c2a414cb525a1043292b13a38cb9)))
(br 171
(k 7 25 0x9789791e11e25d0529624c618951662c45a891212122b88849320974bc9895a20a9e884afa5fcc7862c8f4d42a29a8530e612c2e97929a1c4be89317d2144b8771668e8594a8a6a66c4bcad0ae1dc378811265f4c790d2fe3d8544ad9832a657ca191d5c42828e8b563cbe9353365fc95a420618b527e5aca6b1ea78a0a6254d01056a6a12e528909262cc425a912f66c2b53d1494fc2ed311355fc2b9011354ad1f)
(br 183
(k 2 2 0x1bc2ed31)
(br 187
(k 7 30 0x30c3b8b116a4849a95f0b92bc4982fe504af94f47cbe96b14a52c2a69aa0a1515058d2ba534a1a421729f96111f424988a896b4bc4fd9b2ca568568bb2cc224570b295a2d45089d3122c47195f4ac4ac8295106e16c5a93524260cbc8912b65c47190e21247c9893228a2cca595325a47cc788725657c2e88116a8081dc5d86692644c9794d53cc78870fa1264c85a9721315f4b326a57d1d)
(k 8 30 0x4bc7199b2d659419c5d92213d28223c61a1263ce39b729644c5889505289527261caeb2e2a29794d29290847c338a965c618850fa23c5c8bb292828a093d56c4e4b2b4e242a192e0af25c5702424e5974bc84a9e2728f94938e69cad9435fc2b49ca6225eaf80c323d0515a9c9411392ecb589929257c9892f4fc0bb4854f04947d2d09792e8680baa992e15a2ec579cf35e67ccd95f5ac378ee24227e9e90d4d41c61622557d2264b4a292f53c6356502ec8f12e2e4428e31625958713225eb984b896438a9b06126bf99b18769c2b8672be2cc37a3a02a44aa7a594b094d29219c3ba3a214a291f34e4e4b5a9e4b4a095f27e8092b))))))
(br 134
(k 3 5 0x8e82ed1323a36d65)
(br 86
(br 151
(k 8 25 0x3345c8a9a6a5c4484751420eab38990af4e44b85ca628f96b02a5450972e42588107519d2110a2649c93f5442e46695128aa3851489172528a299d12e4e4a097511e2943a9a923a644b69852560a951d512d6575090a52ba36c9a8399454e4b592b2864eca092d2ae45c98a7a0b50a951c9a9bb474b588ea5a2ca5c9a511d1c4b39512ba504a68811474ad610db2a226a5389aad61a49d0971726345a91713a8986d9092a25dc9d87322645ca096713a2056f0244a5152166848c35149c8bfa6a2422a5530cd14111290ad630a60cb999b29655c53a8e5845a45c8a914a2051311f10695866909282b7853c8f47505)
(br 132
(k 4 14 0x2429e92d29e5bcae94723a2969c92b2c25ac40913)
(br 156
(k 7 26 0x2e68b8b8aae5545055b162242a6a3e50c4753d1175ac1b65caca0549729096b29659489a6a29e595050b957c0c32e51d1662545893d31a2d44e91351c45c5a44f4b551c45d452bab0813a8b88ba429e82e51751cad95f54c28ecc9534b428644c37a3a23ab0aa212e508ab8b5a7a57cad94f2a6544b296128e4b56711d11d23c898b131a54c4e92d2ce9d847c7326a53d0111f4ac414262bea2e59c4892d25647d3f)
(k 8 34 0xbb1535e4b38a51622042488f12e909050a9164b195f28e2653d0d256c5c92b25a594172a39455454327e1794148ea3e28654cb38b1153334428490d24fc969a927a6244092b4045048e90128a4ac9f9171724f44cad205e4a945d4313a1025c8ada4229a4c88ea5a4ac9f98b23e988162a7a86b785a54d12e89814ea2a2e59ca094722653441490afa28e47859054a2ea985f4a389d33256c3a94d2cea1889172348a29321dcc588bade29e9d8a2a5a57c9f92b2aeb589a94728254cab9452564144142a436a8e4b4899710ee45c3996947561))))
(br 137
(k 6 33 0x1474745c8152b09510e2254488cd28636c2b87327657ca6a3a104aa88927a5744090513a1a34f498ade4fd2f32e4b42757722e59c80921)
(k 8 46 0xa9a9e11e17519a11cd989914e5143f88512e2446185d942479770b31cc21c27a539432eea384388e28ed28b30f65a82307a12a388478ae8e8af13512c23c9eab236c5896b09f166528894bc54c4754f5f453ccba020872cd0504fa9e908bcb161010734f45092d514a394f1122951703682a414f51c535d4dda3a36c2b8711665acac8a515148451c8913229c8f082979170ca5c84780e2a3a3a32ade09f14e4d4c5a721ac4786f2c652c4395128623a244b12ba4b4ac85aa4225c498af172414849c60a94844b96317615c969432c21dc4294714545c9d1211212cc29cb510a21c4e96f2c22ec7190223a0ca294a893d15e36c51d6f2b22249896126a4144e85a9c62c52f2024854d1310b51c151cbe8550de2146d8cd27a1944bcb9474449214ec1528e96f13a2e440a5627a4bd3f))))))))
(br 102
(br 131
(br 132
(k 8 26 0xa69471655242d485054a7a2bcbd95b306664b7aaa27aa587f2465642e24f4a4a76634b694b2de614a69652f61fd511c62045289d242055a462345493d13260c649612ca1eca3aaa99851d3d11e30c4e9992428f95d0aba764850d16728e2de51ca58890c6234918db474ac856ada29a4f5651655744e88ea1a16a5488e94d2b25948695e29a4845299227a484c54bc4f4908528c2a7a8885aa9206ed388715713a23444887242618aab322221928eac216a554449021514750d4ac3144794b149174908c91025acae91f14a48d1b)
(br 134
(k 7 23 0x315450da30ca4a7621cbd88e9492f29a82d8ab2ae51c4c90615eaa8919925bcae84c88b18a1e44489d10a1242d87514a28a57a36152b48918fe26aac8cc9511352bc5142dade274528b115226a64a562222ca64a660fe51ca286723c4cc5489195e3143a9690af4ac3151d16297834841a5e4743d84498a1245bcc912b30c5488f16256d21)
(br 136
(k 7 23 0x13210a274b293329c64864a6a5d46296104e89da6a5944c8b692b214a784d09d26ac09922a24842a95d30c23a53551266575690851fc12a648ca2da61d591350c94bc9eaea1514ac8e98a5582442a9564d43a88718a40825ec5956528a49692ba45c9792b2664849a89514a29c5596a27a2ac4087514e5dcc49790ab3142c91623a22c8b92325611e4093312a564528c91e41214ac649333022743d9562b42ac990f222caf)
(br 142
(k 8 26 0x994d4a72922c4449432de63c1557d11a1bc548db0a72d44587f0951472d49a99925e5144d521058adea888f848ade54867010d5331e20d5128a5691e12a6488f89e93528aaa84289a1e49d95e29226461836c8f1e45bd5108b314508671922b92b0918a4a9a244992d22a2a38631b611654459123484248b095136225456a6a28a484a90991223162b8a109a152b099233232471042aa2ba95613d584cc94529e534a397115a254a88b0a561a4625230951d94d4a18752ca26a5a891a42a485a89515a5482ad3525664a361792a42e8b091208f51c58a920c52acdb1754bc2a4790671861c456a460e612a55992328e3)
(k 7 29 0x29a0ab324ad1525644399f0ad514a48bc94962413aaa986156544548c92042d4294ad23c292534a197128a2756f57471a5e4f40c954495956274a49451496245448f0af56c2b53d0b12a523042a462463886728645891a361234f56305691215e5497f10a564a486d8af4bc648e311658d1704cd552fe0af2b5b154c2b8811565443385d3b271454d4d2b2156c58e328a2fe8d88b0ad24451497ae22e2588a99869aa42584a393b)))))
(br 136
(br 139
(k 6 16 0x4f5592360ac91e5d88d92f404b99652e2a485da0a262a385d8714d451c9906910a6486495a25e4c5691592d22749a8b489d5952d)
(br 163
(k 8 21 0x474b28a512f18f23c508b514a5d8a70b522cac84884295a2ecab9230ce5d4b284894e4acc308b3246281245d9810c68e89d9861869f91301707e998c28429435952b13127a574a492d30a979562ae154c6aee1221024288495a15a4c92323a2ea4f4918852ba4149a830d231325384e8ba94e2b44c94314320ca7a5e4784e98a1226484c84d2ca2924294d2ba16a3489a93a15d1165a9312ea9e8b291d19430c4fc2693262853d492b258d052ad6105084a91e5992b10a15664830ca16343244295a2742b43a89526419c274b312423c6494f22c9685598a0874bc5594a2461669592f149256ae8ad26a4b4b515714929e1668e8ee48c53d2b0823245690925a5d8438ad2125dc24cc931230a9792307729469d2d16d1b09895d102214712b22642648993b2ee254ac9350e2474c503f93224cc3099544312544ab274248378f20e2114a510e10a30c458b31925383f8992ae16c5291e1422744748f2ed0d)
(br 151
(br 83
(k 6 18 0x18b0ca2ac254c30e64787714a264474c502f21452480a1a242578410ab15e9582d8912742545799216a1324e88f133324ad)
(br 87
(k 6 16 0x3b85247725a4848e87359c5984e9061562ccbb94a46c46cb510d2642845295a0ee6d84848eace274418ad2364cc95)
(k 8 25 0x4789e8c92a21ecb323a404b78b08e610913a568829925d43a93518a27a1925692a1e40da649090b64846187965c23d0d01293a2849a89513b4349096618a4c8558ad11e528ce0ad07d0925999b2be33a360f22cc8d96a16a0cec58690ea67c6183894a3242ac6d15a5d817c3884f16a2b4d78db1325bc9daae30d770c9316264a79352b24b49e91d202244164ae97611e598648b32924d4ae9212de4b50d1011664744e8913144749e9313324b45bd1329e2ecad09d1492ec5a87920213a648c505596a31499099176314915845242149921a4ac584a112a404c310d2c20c6388911b630c3e89513221a3daee15a0e2558b3186424968558bb61c5e434a028d8ee0a10a13365d9331921f4628ad0649569d85b08f1ec324950a136cbb8528e6ab8470dc15d2851b24252c4197725a1f4a18732d232442856aa2564b289502496a2849913a0fa5d880ace16686823d1b29487)))
(k 8 25 0x95819d7714a2bc3f93a4049e9331332d22bccfaca08717b1549d2e65fd8713d23c8e84ac9e9092f64395129248c96a3626259c8d9492a22ee2d86d22648c1dd3b1514d40dc3da661fd0d13b2d650ca893d2924ccb295623a524312baa6223a524ac9212c69e88dad6186a690513117686895af61754c5771db2565dd651994d44749892134a48cb096f2b25b44993b2ee9984ec6750d5712b1495949d90132e5e4ad95127a1569889126a62415d2d2460ae4aca492315a8d85dc3489132e9592d2624d5990b58eeb785d8b30b312a1b43f8632be5ad6518a24c559672a24d415d494342d436c8515716a2049508b5bc4ad612ce2c25684593a2284e8930e62ca5594e11614e55cab16a236498912641a49187f31a4c48f09190e19cbb9570a496a988568915a4244a705aa125a4428429652baa891b1615dc96856a0a14e868b19775bd2b30d3f))))
(br 141
(br 139
(k 8 24 0x28a0e3515312464d48283c8af2243a8a48ab9662bc6d07b16c96824a425ec4d48098a11e5889a8ada0a4e88094a0a14c45251d2d41dc4744d45d23c4985986a202338af2a423a9687126a27a9190551c2142d42c48095d10250c9f98513a5043791e2546284792f41442b124d4910a293509a912ad97d10a2d452a4226a294b59532fa51cb2a0a104ba89095e4fc9796d20248c5992d26211e2822f2ad9652024c4730892bc7185783991e3d9525680ad5ec5da4215cba93f0ba1c55b2022429894911a2464589125e64838cb794f1354f51d31a54c9793f2d62045292325a1494754712632499)
(br 163
(br 51
(k 8 25 0x4243c89d14211e54847a8a62424cc909118c23c8509611e618568d62f6514568912ac23e50cb095a9a880a5a28a528c09450f22745289126430c59a1a38c2cc8b0a53145c4ae93521a48cc496d2864ac96909189094a497604995a61830d1d2ac47d631164d4178c915238c30cb321a166118424c32022a4598be11e30c5592215624c47a0a12627a598c903b30c0d82305650c2544b13222c7190eab8848c31492cc3c82f91310e5489919215a358e31163145b)
(k 8 25 0x8e8809861a42d4592121d44e8a511241424c16a438866344894506f3242564392322423a49a6a23a9695a15a1580ca5a84792215a2d9450d21223c83f1090b6389570ba3b8c92cc16c21cb5312244ab9450464d41583f25a1bc990498ee09c0b97f0c61e43242f0ad4244f056aae2044e8a49222945a9453120912b45d0c64b43882aa12324bb0ab93a2644a8a52562a43184792616d0d0509762944982f18a2125685b1922642790a16a254528ed952324628b306e13c5f08719f06e2045e4bb2b4388479321768985f09e358e305d90a4240949925a2a45a9561662ec718c311a52413d8d1452746289798d1024b49a9050ee164ab1454342142144f1c6314991054242447187d0aa3143c86d16c1662d6a2a7e4b4039c30d607c559091c6548a289905b13221c618931764795d0994b44293f26a5a88e0872d45582591e2822d847922292424bb1922cc8b))
(br 171
(br 51
(k 8 25 0x166a08bc81f4b33247193d09626a1f4b79862d680a5e186378648ad26a58cbb98117766c8286f0e621c8116b25e30d3f14f5f44bc5598a10225e5591d0de414be9352c6af84791614d5ecaf91d24c58c499311925fc5053525620a5088b13240462a3e282484a48791122648690504215c468c52940ca254b32be474458552fa4d44993f14a2be828992a4192a08618ad1569793523a1e4bb13d12b475430b5899122978ad2021bcbe8a51923142d8951521ec7188b09e95a4996360c30ca796328a4d453c9895f13166cb997b0e6504b1aa260d23)
(k 8 26 0x1261dc2424d51f24614c988c925e3995a22c868619352624c83ba3a073424b31c604f2645f0ad05cbf89e85990e2d48486351f30c4f456a6213120a39b164d4869210c3474bf882ac617c5591e14226a47cb79632024792b27a30a909970e22cc26a2142e8931dc408a50e24489095a2468e8c92ec2ec176a08ee4248e90513263c17d2353c25e54c43909026478919665dc558e313f30c2cd1f1921c447c7315c4d4398649566044798f0965f44bc810de24c7b04bc8f0de3d8598ae48c4249304b1cc8f8990ea214528e30371664589782b96629424d352465a8c507713227442857126618569922d824d4f26a50543))
(k 8 30 0x568404b55b4294568ca23e38c5b1160a52d48486d21423ebd92f19c2d47111d33247cafa4215a3247188b176118a48bb26a38c8f8931922a406ebc95a50c4053f24456ca189127e2784891d26420238c8e9212123252f2b6c189e9351ec0dea08448548631ed4512f5342bd0d0568de254af9532c62d44892b25e2ac4090a1422125694a1794bca8847ca69051c69095125e1c4c48855045a9652c6152808a2ac2282a185d8ad4c42ec64aea20aae8bc8514ad17664a7e11f484509632e652cbc9012b6584ba8b51514bd090599928690e085324618ab1762b85d83d9529688f830d1f1c65b4b094321a4ac8727e5fd3506495b4344350916a4b4489320268932624b4c386f1ed4f09309a29e5995f1222a47187330244cad18a2c45a8849765bc2a4849455f453c991314d453cab47577))))
(br 86
(br 151
(k 8 29 0xb585d50129a554898871454fcae85d25a0ba909992c2414690922840da8289e9752824fc8b8d24c4254bc85d2d647ca88432624b4898313328091e12154c249454d44d49d13d11227498834a0a4084c490a8a6a4a09532c218c95839a3a51c8f84794e11e6d95215e23ca510115226690905156918a89310870f4555750e22842bd2309a28a2ad4109d156b0855821d212754f15113a958538ab47c25450883102504a69232d68082556b2cc0ce9094a20a9f8254ab13a89842a2e64829c618ab2de3987708e51c1846715115247890a5a2048b8b225a2542255115e4c8284bc9512ac9e87516a30c1dc7b1662bc549670b5142b08a715323e438409121942468088116a5749684b4a6aa68f93d14144c2a4a723c2428293a848e3)
(br 159
(k 6 24 0xc289929e23cb6955504919090c58992ca5554d55cb086d2be4cc958c2a0a28a9d99730e51c9e8a6a6a45c4d531)
(k 8 34 0x54c2628ba8a20c589753324d4af94d192594a892d50c4391f15614311754c969692762aca2a424c5411a93324d4bcb1626429c23c3993125a545431432ac2a6a790e62cb4a3a20229e6497d48c23e9092325a8488e9310764b4cc95d1024d42a6a09452a22c447c8923a909011dc156a193b0fe5ac449172464b45489d202515471c6075454a8e11e339990ca325431c65a46194b0fe48d1d28a204a989d15716748d211474244ec7b1471dc4856b0aaace578a1abe1cc8bade15719c918af0ca274409090fe04350c3f93131a5a4ae8e313aa3896a961dd610aba12324a388116528e2ec418871221b4588591565444491d0d2a18e31215bc50d35246585050a70ee55c9198b2762bc718732ce998cc91f0aa62cb79612462245786725a3164848296f152b49b913238c84a56167242a78732be4cc0ce3b93527a4cd1d18d23cc595317d27a4cd1f30e45d13)))
(br 139
(k 5 15 0x8f514a985d2b22924149e9592ba9892108f2745d4db26a276968baa3a2bc718c9)
(br 144
(k 4 14 0x65cc38ab10650c3294f0e247c5a89d21221a5d8e3)
(br 61
(k 6 24 0x23a2ac4795d11d4f4b388ea5a192a480331a14ebf97111d174959412d62c24ac2056f226574968870ba869090c92142868e8c925644cb3896256325591594046d905)
(br 71
(k 8 26 0x3996f0399352d6564b124612229cb355c2186da5a13b29c718ce23adb85394a2ae9f89d0b31628282050523a5d8918a71022ae6d86d1522cc8f89d1c6c3880848cb355c30c5994e5e50d0b30671768e8339224ec9f90d13b29cab159157474565231c64f42ad3f2d42cc8e8a48a4a3a5a8bb4248982cc77226264368a92ae07c1b8a103ba3a5a83f88711d30c5a90906e52ca188e0865585b04707f53d2314e0ca2345085b10e29c8289514a2a46706516229c8314f36c30c891130ab474988790a11645a8712b213a8494112220ca19230892042846d2ec29498a7a19d54cac858a0a2746d8a91662ac3398747c0ee0bda716655ca8843941154918a723e1062d85988719c1dd1313d21aac93f14f36c44a0238d47)
(k 7 17 0x244578ee2d45292325a1fc2b8c910229a15e8e87d21a0ee4747f12b23a47c4244919c4cd2311d2544ac6d0a8a3a9e8912ac254a90830e619c325551226d83387f106274bd9330b6212398531122451309515e324528a9102438e3)))))))))
(br 90
(br 136
(br 106
(br 137
(k 7 19 0x5753d0790da9c96f04392f11ea394f4744d46509146c118d70f60da35c8e8a12ee2049a87228e28e9c87b27a998b48d712f1dc4e8390d14f4c49334b44f4349472ca2024e49e8d12b63c88114a274c4a2e272186509913122944089d2664749689206d4bc5298b2be1ae998ab2aaac89687513f4e46b93328e474b909fa5a4bd09)
(k 8 27 0x9f86dd3f276106a1836b062b2ba9a14b48d89d8a390e8e84fd2b23aaf85748755c4e5330a39932fe5ac3d96f564a79830ba25c8e9752ce4ec99a920c7abaa79bd2de55c9f8311024cc9d88eaea4b45ac4787b29e50c99ab2286474b28812b263499af225a4fd814f44ec4248741c27a3c9072929184b9392ea55ca1981246574b4a2e0b94e4a49930be2849d89d2025e44f51d0794cc4e52d4d42cc9e8619390ea4f93b09f1fc41c6b12d0f24084f90a2de286bb98b2b259c4e53d09f53c959552ae10c4890612d284ba91e276398a792d25c21d4919904925c9588f1225d8248a11668d84f4a11861025d8d217213d4b48da725689e84b89f1225c4c89612de5e4aa8b30722b49987327a4ec4787126a2ea3caba4b49d09e93955c8b8c9aee4b4a485d13d51c3183f8d61cc83839ace13a4b53b04925c4794a25a13ea49654242924e8278721c4594b91471ac839092ad2f))
(br 141
(br 151
(k 7 22 0x25c808bb16564c4e4c99493224ac56a7a2ae2b473165634145090388ea48459a3a27a64d8312a29e21c218470ee0dc398630d60e25d8a7a2e2f88b94f34e57c9f873336578ae94b29e6184c4a7acabb89eaf21321665288515aa382ed4f25651c968b4a3a12e8095731627a9895f1315dc1f53528423c8b92b326484a592d2264fc285472eeb78ab)
(k 8 29 0x2929884e56b172524cc9612125a4918b5a42272ae94d2de4b44f484949332b284754d1165f4c4971246aba9e14f47452d6550c53c4b54b2cabb8a5957292534b593d4ac4f53516b0abad6ba89aaee4ac55d092469f8b98aba7a4ac90b3623a2cabb9012ba5343b8c7a725bc6b99b2622b69aa262424f5831212724d55f0b297944c3497111658c3b9851a255cb790112a50ccd94911d53c4e53d1396244d53f149296848c2aee2aeae82445692a6ac84a4610e4752d04727a95a8e0924e4c49230d230616b29255d4f6253d0a7a7a9689a9394841d49c9472e517))
(br 92
(br 183
(k 6 19 0x15712135c0f24fc574bc4851711744c18d4b2ea2428e8ba8ca51c2422d92f0f6332484ae9592624fca794710a8b890ac629e628538920ea2e8cc93224247a5a18d4fc8b9472fa5d4abb0215d52507)
(br 197
(k 6 12 0x8baae4ac41c4ad4f4d421d4915b36c1e443917272988a7a462ca5746baaa09f56ca5a7e2ca8985793523a4852f)
(br 170
(k 5 14 0x35d2b58489983276524ae9232421216a4a493929e8b8baa8e2ca97979)
(k 8 31 0x26a13514e58d5d1ae45c14d9b1e4c2845c791ae968adae228e1c92b2ce0f24b51d12d6a44b43caca1344b4c511d52c4b58931a17623d490795645688bafa13a4ac65d0727e53d3911720e9089888130a5e450d216c4135594a195d5849d93f15d4cc9192128e4e58115d2262b68b86daae21c4d53920e57c4e45c49caba6149891333697898a4615d5952b13f2ba66caf907246b18979432c6524989132ca6a5471751b662822d391351d45956315e8e86292f22e44c9f96316348c9595b2c226567185139595590525592ee0e46889d36a6746d9790f6ae91726623c4c8ad2c22ba898b0a6222ead9756345c4bc95d6042ae9a8c336233a8b8d13366144292325e4aca49594840c625c598b893a4ac53a6a59c594311ae14b56d1706351c21c8b0870f629c979172ce63cdb2b20eada82747b15a68868b1a1a24282b47520436c42913314215214b599))))
(br 176
(br 132
(k 7 28 0x344a489d27e36aa688712656491859d4f4b427a8e868a7ead81ecd144c4f4978a71632ad2b09ea3a4b489aaa2b2534b48db2e252cb19552765bcb39af3061ec958b296f2b236c3aa9e5e4af8d703f4f45395728e41c919492044ec8395725652585)
(k 8 27 0x20e4bc4d48f10a0948b92325607544c8b92b26212eba932099274c31356a44d4ab13560412f5e48f32622c6d97d2ce1d44d4ab134072409751a426a3a89226a62897a0211e0fa3c94326652cc08c529a8e98d0bbaba51cb39331b65a4408c531a1744c847a6a535490274994d45594959430ab48b4a6a1a4b398d29a5955504c579574b8889aaa2eab18932464048b92b31a1248e9a915a9e8348791234f48eb1211e07710e4087b2766148b80e51723cc19232e21b499041ad2ba8ab14b1a4538a189d2e2574aa98326a10e3a94b2764cd2f18d1355c4a791d2aa6d89f9ae6249ea5a02ca3cb3258c2e9c11555c4664c31651ec264492045d46d1653452d0c5534a487128e55d59))
(br 183
(k 8 27 0x4b4275132464cc55d2f20e4ac4251d084a5a45cac96923a41d4b16961423cac92f2464cc839572ce4aca19791b411623d092762843894d2fa212d4931109564264911892b22bc490d11ccea8acae225ac29434f41a2968ad36c4ac968312623484f48f2f2132ac85108241c508d11b61a241cc28b28da2b2a693d0e6214793121a2248695d423a4796531223a9d9593322b44898107248c149072864cc4083c89d4bc9586925414e4796522e4b4b49071472d24b4ac96720e978acb122b22492b15aae84884928e4fc5d82491e1b68488529a2ae8e88bad2a48aa89589f4f41574f5792663c9992ba5a42752d2b252423d2f08f45d2109994923aba89d05548420e9e94742412aa49215740aa9d92315a58c539b60d6968bf94311e9f83b93125a1ed13055d0914e9e9472262668e9312420d2ae92d4bcab)
(k 7 23 0x6927a2b4b3890a5e25eb288387214eac8aba920724782bd392c64c89e9232624ec4f9094fc248ab93b27e2bcdb0255574f44f22604ea860fd3f2762562649ca6626a4c56914b27a838bb89ea0e60cbc8c30e427a988e62924c481069484242c4a46242ad89993f12110e959234242744c8aba46478255571662ae6d96314325c898a72428eafa11d5f5011ae0a4a6a9c8bb1222aa909991495741a55b09923c2643945ca3879))))))
(br 106
(br 128
(br 142
(k 5 12 0xa1850a5e2c258ca4a6a26aaa89aa762f2524b117944c5251b0a4ad29e84ca462f255459)
(k 8 34 0x13f48c292605172be53c20d630ca1ec388992d255d3d2ee644a28a49394bc1024c8821624bd6708da7a294c89812f24fcca8812e23c89789e24c4bca395b2ce5846b95d52c45d1f12f11614545d3d30257449aca27a4386152f44c4f44fc52a5e624b49711025dc4e487296272a28d728e524ae831116aa897a86047a729189312e5153b097a7235cae97729655c8f9450f650c4b9495644f52b08f9172da56cab9232e20c42a88b2baba88f84fa9e50c9d89156412e8faf25545d54b0870970863321444f86b2eac3a3e22653d172860beaa829b1630ea98aca4607917d610898aabe85991711e584af9572aa48d3f0b19222644f9232b444d3b056a2ea588b94f296458e34e414f2e63c9bf4bc7197d27622cad9432c229ea5a8a4f460c1aeb1aea5ac22d472be5dc9d9432b25e45988728a4bc8fa9212f47d2b4d40be2b22956709751d451161ec2056d2de58cb494b27e3268d89324635d09))
(br 174
(k 1 1 0x139)
(br 139
(k 7 30 0x54a8e1ec839354f45a55b356664a4851d391495a51b1691c45856f0c28e852c898ad33a9a9772a65f46b9672de63563027a9c85e1158f29256cb487150c0f28e96322656ca9a3e15b27a09f1a29e963272baa3a35d3b1755544f5451390b151cb09b52ce4f52d27e4bcb596514a27440923)
(br 132
(k 7 25 0x1340e54515a2449990712e5b4c78812fa24c8e95509723aa38b29595d41354b0a5868a925e4c29332b21e449a3e4acb288eaaa35c838ea14b2ee474c7a3e5642087712f134be96b11d51c6b88725aa693f2761472f255c23d074bc49a4612b29421d471262729193a2725242e91d0ea51c918d746c1ae2d69c97f2aab38930d75dcad95f29651c9987b2365e513)
(br 78
(k 1 1 0x79)
(br 159
(k 1 1 0x11f)
(br 180
(k 7 21 0x4f4b198713d4cc4389a93d29621c54d0751c1631e54744c9584e4b16ac17254b1a1d46acb1a9228e968a5859a7a8d84d5472921d52f0b114925e25ab3a8ecc84ccb91844f4c892f13d24c5255b25a5543c86131e4cd71474b2959)
(br 162
(k 6 24 0x27ab0a3a524999072d6204528aba460b0a3a5252f6641e51f13d4ec2a5bd35613d2928eac60ba4592b13d2c24ec9992f25647c408a52d61c54b0b0a3a524b18d711621d3525a134b2959)
(br 131
(k 2 3 0x2968e955)
(br 176
(k 7 23 0x26a58af221cc093d0b134256c4583c8724ecde94d2ee272d5989292a386ba4630e4f46b83daf22e4c494925e162ccaae1261a2a39552923a8bcade1492de5354f4b51d023c9aa8e64cb397f2ee5bc9d93d4756311d4ac26965)
(k 8 29 0xab9230534286d795b44d394741c87f2465bcb595711352c44d352664ac474a49892464b4b795733a614c892b46caaa8e149474c29910aa97899ae20ea29a0870e6535392ceb68c689e5dcab89cb42674c88552aa8ea3e564268a58575941672769c8b6a5e624b899d32224ca5a3a534999652aa47c59c53549186162a798932226ab89773025949d9331354bd2d0aa56497050962524d7015265d433826a4adb1e164a99832be0596a4470a792eb393323e312ab87314735c9792317d525393224d53d00f29c87725ea38ba95b2a659d1f0ae5dc51cd707912e9994d0a1a7245858ae25bc4e43c971126ab8ad0a3a725f445971356644bb90e28e2b6898d726a5cc569772e25bcaba3615248cc085535a22cbe87137a6c44897126a6343ca7a5551d2b252d79)))))))))))
(br 131
(br 132
(k 8 29 0xdb1029798f2ea5f44bc9f09620c568c52d64f4ad8b3a8e24cb18d72de4ac28a9789798636c4996f25631458d2148c5156105e5234846daaa099a46625211d454d6511f0514bcb093d2dea591b03aa7247cb79b531a514484c52f263c558d688b2fa28e10e49b3609ca6849a562bc1741a49309e1dc23c5106211423c590e21b96514712652d49092045a8e479a131e6b4959832ca485810a3b6628eaf859092534b28420542a6d697d19b2a4a484929a1c831e90a36258585532ca60cc785729aaaa7a25654d6712b48c51c51d454bc0f2628a127a6d8a48db38d1d0ba96129a5c46889eaaa60c2a55b0fa48c62a3a59c9c8a5aca19b0e2534918d14754511d0aa6d8a59c62044e92b25e4cd3b)
(br 76
(k 7 25 0x306718b92de514b08872864ec1351b09309551c578e323628ebc8b0a8a21c46d492aa11e1c4aa8e32f29a821c47a72534738792aaa196f08f0f25551f47451455d3564408f46c174b183b13e9ca3a2c645c9a906236c187b0c78792c28e92630e9d91f15e2753d02b8f29789a93d2c62749c91b4ac9996b10229460cc38af25e2c44e963266918db)
(br 144
(br 107
(k 6 21 0x14a2543283913a2b4b491e1869c86915214c57a7a1023d89f286172294419692aa53ca99811629a88ea56106998db)
(br 42
(k 7 15 0x1c6979712b6272918bca666545e4b18bca725d48b825174312ae98a0b4926ada3a172514388bc91e2b43a85caee47471a6a25e4d4918348c24754d023d794e4c48c2a9a5889191d4ac6442b4590652465ac52875102bc8410791c4a689d1d104d5f491891a8a11e5283493a36c55cab12357c3028ea9a9c8e70ab4d53d)
(br 78
(k 6 19 0x4f8ad0b915a0ec4d093344618e71355ac2e45314a27226abc92f312534712c60f69e8718750a60ea17c71a723c8ba92f52423e9a8ada46524978712de22c5c8ad23c2a69caaa2044f52b)
(k 8 22 0x3c8c34d4919455548d9632e227a1ec4f453c8f1535e43b2c60b91221d98a08b4d4b38e32c40f61d8ea11b45cad4e44e4718ad27c9588d89ca462364f43b11b2e44f4ad13d5240ecaf03b1c42a446c5244b254c18752f2382568ab172be89cac623648ca29991e41621e4c08a90ed35056a6a7186248b1c62ac3c9b62c695a3a2461c48bade29a45c850e329a2c49591d15a2a4c4a5e08646c27a3891659c54848d3d6a4578610a9ace4d4458b11354f57913931446c1948b2ce5c89a9392462f29e93313d5bc7513515e7184a8910ea27c528db29230c498174ab0e63d88d8b20f654836c7b0ea5384f8ae1b627c4597215e298569c626a286ae89324666c5691e0388e9234ac12313945d754f4a594335666454c558b94d466cad0bea7a14e3c8b93365ac528ab2bc4d49ca3e28671891a6617d2468e8933324cc4ccad5bc46d2b0eda7))))
(br 174
(k 1 0 0x0)
(br 142
(br 164
(k 5 17 0x34416c2a4558950ca55c489952862f29aa364789ea8a1565783aaaa27a1ed6318d256428e7)
(br 192
(k 7 22 0x718b48a59ad4f43091e4aca28952e215b1ec0912c4abac261c61d650a58f24986128a10e4a8588fe479ab1c609f0e230d6158c24d670712bd3903dac24e4db02e89515e9c99926a184a69231b6624bc8691225544e5692de514244a91265581553d0e358cad)
(br 198
(k 7 24 0x4f5452ca254d68a2a5e1c412a2ea5885b2ca0e4cc91e344ab84f01dc8f2c46b8c31ac23c6190e1164f82a92616221c4989f52c2e4af06b15e66c4a979162114438551ec23d2f123126b38b29b69c8498bc8b12ca55cb499125e514b79432c65848f5347392b)
(br 154
(k 7 21 0xbc91e35cc893d28a2c230e9c94b2ae36c9ea8625e5c9690488951426742da72694a2a2e15b28a2445093b4e48f8ad12a2ac0ba9ca3655c53d4b1615a463ce327a3d8a28588614e45695227a4982ac3d89112647c5c8951429c9831b652c718254488a130658a361522d81b98a3e955)
(k 8 27 0x16f5e4b2ac206d12a27c36c5b1e4278d106e11e358c30e611e498ab4e427c49b0e25e1883c88f2c2a6829d612d22a48b8e303aa722c54718b47c6284394d24cb7849a8a458b395e28a0a74e4b08ab186a38af13e10e49823d63254c889c9b6be8b19750792c651c54c30d4722e61c61c930965948f2ce9c8459b62a6585ad15e9e827a60c8f08b51c488af2ca0f649a72162cc991024d471c653c4895b4e54b13d332a689e89e91e644aba8a29a03e1d4688651c65bcaba8e3ca3602448f4f4689ab3321474f4b496525457a7247c7194d05881ec8f03724ccb84995e9e8914e42c5991a28d99113d59c1723c91f3325a45399727a6d88dade08f4f4a79432de46ca69751b6abb1e08f2c4bc99928a272688cd95a2e21f47513d10a4989eade0f2344690ad3324bcb794562423c558852a5231ce1472d29e91f0d74eccc8950af4bc1e54b5542e52b)))))
(k 6 30 0x2362da3068f87b0e357c5d55518362c5356731e2941ccdb3362da97a722a423d4317254c4296f2c251446d172c64ec998870e24ac9193d))))))
(br 141
(br 128
(br 142
(k 7 25 0x4c8d70f658c599452d222e399910b24bc3444112f0dc4f49510a4aca1824ca92a635c978994c427abe98933a50c4c92f262a484997633651c318491221c4958af1321ec978f22125852314928e35d2d1690b791eba9310bb4bc6b92b2ee11eab87b2f257c8b8712c453d13)
(k 8 28 0x14f14f174ad8b32ae1625296d10229ea389c9435153d13d2d65c4bb9474fc4e5630b113d594a9a961654f4beac20b10f64c5391a553cad9572e254ca1963525170970754f45d8af0f60bb15e9ea2e03d4c4811a15dc4f45708f2952f0ab1028f8312c89492722953d2ee4388b89ca7a1ae3d99110221ca5aba28e9595f05257527228eb18a48ca0d6d789c8e22bc98a7a21c4a83295a664c195f25e55d230d0a8a1028b94731256c255432c222ea48a3a3e4ac6b95f10e48c850b104c8ad48c4899153c398ab1262cca596528a1ac8f8b69474bc5797714f2ee428970f69684b9472ee8986454528e6b4b79690876244f46b14f44cb195b13d4fc4f5610974e415d2b1165f451d650a15dc1cd5f29635d09))
(br 132
(k 7 32 0x12e4795734e66c388c30e62bcc18a395a1ec90a7a1474f4d747423c4287d12652ca68af0ae25cb887b12cb28a38f23224ac8700b25486ba421cc5784936a9e8572e25943c88729a1f42a46b47442b1e28e21c3b8d729a344d69452e2614cc94913d54cbf92b3069c97713957cb588114a44c2ae439770a151c5bd1d11d1f44ba5e2725acab8a927a58c4bcad25628aa383b1268f89e897a8e5fcad94f28a55cbb94b12647c6ba7e23a4e523)
(br 142
(br 163
(k 8 35 0x4f44c8e31862ac59a6a22cab9631621c48b8d725e1f45d59b2965bd611a2694c494d28a254a78cca8621413d1fc3e87934208493186664c48ce8c207216847aca3141dcb10d21a22a43e8920aa4589a8d10be1fc438771622ccc488b1d41acab08f38c5c8548392144f4994e411e2acbf92f2a65844394d2fa57ca59690b15d4d28b928a2da584b48bb0e4b2a72c689c8558932de34456a7a9184c8e329696856a561392ca1653d25a38c1d4bb2864ac9788534e0f549)
(k 8 31 0x1761ae4842b6c484f48724c55d2129a4b58f2ee2e40eca4aca4ac5f48553cc185ca6a1392a6624a28312ae484b48599524c4b18f60f64f5350d11a40ba28447a7a0763589092a5244587d24c09517491162c689a834afa3089c893594484b9049aca0935d4a29891ae254a19392a653d3d1e45247540722e9429c97709227a9a9650d21263c89c9623a84990a8b8ad8050c391ed3945cab8bb1561253d5f4438d72ee59423cb910a388a496105d53d174a913d2b4388850d74acb294d2861e4968b95bc4d423c1757d45ca694508f4e49592d29e5bcbb8a792644c9904853d2e669c2b8b12922e863cb0913174d70934e453d7514f594cd9835e456c5bca6a424f4b094526a60c9ca4622e12145c9338c0754d55322e174c694d2ee53ca596f1c69789193912656d5f))
(k 8 31 0x14d1354e48b88128a57c2b54707b64453c8ba5e25e428588af2f25dc951474ac1d557047a2e2963d89c856d172625ec499432baa78a7afe2e4b4aa613d2968bb1e27a5f4919692fe3889188ba721c4cd94325a5fd870ae854a9e28ac98b314f5a452cb4afa29e5a58f4f44c52d2feb88a990e2729a89eaf22a68f82e53513545d570d115b2b57711725a5f48504c45b53d45c63175292cd8b1a9624658957286b789a93957c958a29352924e49595d4bc55c9789aad2a688f9170812b4429c6908a3897a7252d61))))
(br 86
(br 151
(k 8 23 0x47d2d1391c41ccaf13a51c8995529a5742c97916924690847ca295708ca69332f225ca381dd2d242b78578714f50914509d4e53511e09726a21d212e45488b8a738c4f42050913a534b79231014c45c8e32aa5749a84e9234843d0b48b90e62bc429791522052112e59c8b98d2ca4f48993f28e6d85782bdc31b65c8ab2022a48493b14238c479474740aa2a5530752e414e3a95e092a28a284aa42534b491d59c2e42a9562d61d41752d6341749189091e848439d50aa29c4f8ab51c1b49e8552844f53b09f12a1d4508991726d8a387328a2e46d96b2469f84743922e404e3036cb911f69d2127575)
(br 156
(k 8 35 0x54d7513a13aa594f4f4c78a12768b95b10e2aa6d88baae1b68f8491172e4af88984e88b97255d1f4d45f4d709f4ccb28908862269f84ba8e58430c8fa5a1aea68909564ac4042193f25a47c579451722746b8db48c4b5091ce05919d5e43988513d585750a712450899172262b28b29615b42ac7114f23e11854a8a2440b29e91312a57ca28851ce35c8f872064c694f4168a110aba89926a6845c81a55c2e61654714e27a8f9530c24ecb38db04914e4ecab0432e451d651ce45d63133156848254d12bd1d16509547c25d2106b45c958e7212404e3)
(k 8 30 0x47c26424c5cc4ec9e95351c1d4555d4b7a862bc4f5450e347c50ca71655a428e9ea128e8988ee1094743a9650b0a86b18a3a02514ae89d55c44c8111f1b6b589893d2d22751713d0575b50ba5d45d99945ca295525a53443a86164b798313d5e4535332be47c45ca908742440a4223a9582422047b50c4c89d212254b288725a4cc9591328e16c358a19765ac619ae39c48417251543352574b48d714f38ca9ac62028b9331172bc47471a5a22e4e92b23e9a896880a6a4253f11d12142523)))
(br 149
(k 5 22 0x578a54bc55d351725fcb587f1165bc4e9632c24ec9f94714548c4754d1ce35c96943)
(br 151
(br 71
(br 186
(k 8 24 0x23a2b28b83caae14238c2da8e33245d6f05d2ec1e47f11725c4047189913e4a81e5351c62ec5592d29a1b830d2d0544d44b94714e3587185e49ca3a2a95d25a1f4b107123e0d1404419492ca5749e8bb2cc4b8e718651d6b1594ec154a50e72ae1863a82e8a938c9a897176475210a2a3a28eb088b9c6484528b91ce2581dd570f229c73a4626a13e8f84051d2ba294acaa6202919210ea1cc1d56121c4041d53912e64c4751729a4ecb795d1ce898ab88f87b2843a99315328e8e9130a72ac285611135bc9d88ea428488f8751c64f48994727427a8b850a2651c4393114e274a693b25a30d3f)
(k 8 27 0x10629c3b8370d615510a8f9871234742543705f484358ae4fc48c909763265588e92e2ca5c853a8e043aa62b8970ee2ec538ea14ab7852a762125bd13043a4629d6115738c7380dc6650115c9a8bb12e1728e89508fa9e9082cca2a022ed3f13a44d17186162166808e620210130e8f9472da2743e98b2de848b7a424ec405171454d4425131932acb08514571571dca38e722e25cb08a14744242c8ea23a5c82cd1710e51c6199310944d3f1c41390b6a99610ea3c83ca26694c696f2965140e24c4792da5cca191f29a0e28e9132d2634a3b32202d583714a23e2ec8991d0ea8495d0871769683aa420ea3988f87323a44c971012124848ea7620230d3f15938dc3))
(k 7 21 0x4b94522e4d49894723a48c6184f5452bc20c570418ee25c739564fc48cb3826a12147424aaa3e45c1e48492d23a47c9a92328e21cc9a025988f90126a0b31dc4ba5a4fc25d1327645cc504193e3a8a10b328a36c5589510120c584792860b34249aab25344253d0a14c4565171495a48105313e5c85d47915e28e8e9c610923e968712865bc8b9312aa4d49d))
(k 7 26 0xc31265f49a9ab12e55c8f0b991e39cac93b58c45ca3a6211e39c9aa464cc26a8e91727a9687388211e8f93f04f454c7723d2312e4c43d88513e2460e943123104b2847a5a5cc0f647a2622ea791f0a7a2e4f4b395f28e4ec43953515011990791ecaf12313b23c23d1d4244043b89ea3a1ec739560974249d09109755c3d9171ce718b9))))))))
(br 93
(br 106
(br 132
(br 130
(k 7 24 0x47c4aca2a5e48c5ed3911e28eaf8bba7e4cc4cc4712f59c1dd870812449d23a0dc5fcbb92b1334bc4388fad646c1dc911961224795207d51c1dc9d2ac15b48c899332a2548fe2ce21c5708f2726b8ad93f25c12eb889d26624c4689113f25e5dc4395227e4bcd11391122c88f92f20451d2313f2466b8a3a22568444ad0d14ad69)
(k 8 25 0x59ca294d27e61c475472d21fc4790e17459d2326646c0c65296f28e1641863b8872d64cc4b45947c3f8529562ea2788f11f3441242f9510ea4080fe4394a5981993e10228a8f8a2a8e5745c52d2664e847c1ba8a4cca90911512a51d13325623c6644f84f25623c55897224468490a9504a68d10ea4750d025d6747cb78b313e4acc984f8921d559059d4f1fc9988330e0dc5589114713c2ba46978a482948728e979552b6122918970fe4cc8e8ad2ea888919ae27e2a625a43aee534be87f04194a2a42a48107f2cc4e955126b389c94d51c5344b56722299846d4735d13))
(br 150
(k 8 29 0xac848a7e122a395329a0ee2e52f09f584215510b925ca0889a2e2261d4a092b2ea568d112f46c9191f29259c548b10488cb044a8e97ace2cc4789f14925e5544ad6122250ca68a1b122ce9c8b39ae39c4bd1f097af62cc498a92e5510568dad483689117c524ad91f1264ac549751ae5dc2f8b625e5d4b4b6214d53d3315b23e898a796725e8b83088914f154998d71ce1948b0b192244c2e58f16624c569113321147508708f63c308752464444b8ab2151d054a5e44c999bf1ae2b24bc4d16264c4cc970b1286a885888131e48d671331165983c83912e3a85493f24659c930a09523080772c46d58c229560a910ea09231064444b8ab21444c2929796d2ca184959412a43c94a8681224188f1562cc569514453d0c6a5e534b096b2ea22c9197f23645c308a52ca4f54509ca222263688b2ce2c4a094928a2449d)
(br 156
(br 130
(k 7 24 0x292a38d732e28e4bd3d091922568870a639c2c691a2e25ca18a48a915a0592b49125e1f51b04b27c9981ac6910e22c418ab12e1d43e8912928e81aea491b1dc4399709d4f4c589ea2e4bca184fa264cc2a51d0912b420962028922274a285f2aa478488fe18c274870690742748b11d25c244ab2b224c1e48d06e25e4fac22c2524b91234ac2ba3b82c95a5a45989f2664acaca220a92745c96507746c9986d25624485)
(k 8 35 0x15459c67c58a7a44c319a525e08e439526341a57508f1623681f09e19c23c7f1861221523693e0ee23c2387913e4984983c93e5c82490608f2c44192e0da152489560b124475474162488fa1562444f88b0ea25c852565645285549e93529220cbc94a1541e49f09e1748982c922166268392a25d44787d0d22ba3086d1a22ad1108512e5444588f2565743e8370925243684784d4a50565241646d28a2148988f08b1f41485887225ca88ee2a24f852a7a0aa2492b2441e49318b18455c4f96612248c69156345010a094a184368b323417d1dc1b5670493441b55f25e2344048708e0668889e90610e5481551d25e444a0aa22222c933244338b3aea1d4ad04389eaae4cca894744436848a3627a8b9bf19344cbe812b520a4b084111647ca28a92ce2c49d))
(br 128
(k 4 12 0x29410cad26a1e4bc89793e15aae9752b2164598b1)
(br 136
(k 6 25 0x17904cc7931a2ba27c44935072104aa8695252f0892a25f44598d32e2b49fa0a292d4882a2e20ac489eac627a45d8113d44c9d087089544498ab2264284399931248ca39172948e836ad21645c959)
(br 78
(k 6 17 0x256141514cca3e6a455d790f250c282a2923352978ccac228aae8a287d24427a91b024cd051052c635c458b129e8b913)
(br 174
(k 3 6 0x514911662b48993d)
(br 82
(k 4 15 0x133434979870d615caf8832ea2c4a691727a52569)
(br 168
(k 8 27 0xad0a20e44f88f83d062588488c26a4a497547440829248912828a4b122345990d0978ad166bb83f2fa63c4994112f31e5f41b4a0a8e04c47c3712f554ad87f41421c8d12f4cca184394f26a2388fa7a14f4cd0d13d58c55ca388d3229588292f48c2668e891a7a6b952152434b90a927a1fc998972864bc4f92356447427ca92ea43499848ace0ba9782c48747c2a5230a922c2ae5495623a4b8830a92b421c9ea8a25647d5906d1843a8b30fa2144088d18929246cb68345494bc918ad30a282ac846ca94f44bd4311b5a486a0a21a5c8564911e449)
(k 8 29 0x2928d828e9597525e22c49a3a54cb2967286147414a1a8a28eb088eac62826b95206f2ae27d1d332204c386d2c68b85352b4fc29e58cab9495050d11b28ac08b3a2625e414898812929988293f2c646ca692f47c1528293d48c2561668f97927a4cd0528644c5892f29aac81632925149996125619cafa8e64cbf96b2861992c55708722e26636a5e4fd69102564a94d43a8b2816cb197928a35c739574142a52f12e13c598755a48b91f16248c610a39574747393f25e184b28b122e44c55d1f2364341522f8a39a910e2e4618931ce53d1d4d42487529a25c79))))))))))
(br 101
(br 134
(k 8 27 0x123274a18652664d448c58aa22484e91a59c4f8a52226a48e91332e6146880ed230a24046891b2225a43faf22c296836896a8a504a188d56425c528b22620494bc1aa4646cc9097a2635c5884f8d74b43394316914222cb38792925641a8a528a4142c2b4a3648c9696b1674bd4712f22619c370898b124646cb39970dea388d1ae2386b83ba462043394325e565571312264b4979a2548c282356f2ae9794948414d44d2f113149294c28371a258caa9752b29687f16f4844bca12a256c4bd2323a35d09)
(br 141
(br 130
(k 7 16 0x31e2929a8a8a5e48c51d3911f16f295691211fc6353d09725e8489e92f26a504b488521219ca393919256d450ad2ea624428a2a725bc9798b15e28e459212a46149a8b9a2635c8e9432aebb8b498d31656c9a92f13d5b42bd4509633ea1890aae5dd17)
(k 8 28 0x25e202294b09632fe5dcaf91f27e4c464a8a48c2849799928652464a8e202a0864aa2122a695d13a3525dc1029792e35c21d1d0fe1bc91a120974f4918d722e51c468c92622744f4911d414a9799f15d2451108ea7a9a810e9786f222a7843a3a47d2d081085102509650ca23c468a917d40468888a120a923c331663242449d04890e52a261522024f5451921e44e95d55c11e2bc4388b9221a51d06a6243894d15a1e4468a126226a9c95d13a122529620c231e47464a9e4c42a2a2853d5715e4293948c53d7f0d75bc2824f4c49692ae5c4d497d11eba891993282a28a2a6214a9c8a2a3a8b85a5a13125c4b19430875045691d2a2968286529aea69110af0a935c55d7f10225c438792729a8c58a529e978ab8aba6a8f85bd2f57d21))
(br 78
(br 130
(k 7 22 0x36aa25144c52338a0a951423539282a3889b561415855d1575f4bb890a12282b2832ab611c9982493d3525f436847157614569331528f850456a3e338898af0c627c479472eeb78b18aba8e5149096f282424459ae089484b986327a52499a8625e242b7a220ca15ea297d2d654c5483930256ca394123e2b6908d70af48c5853114555d17)
(k 8 27 0x648b78f25345283c91748454d5715d27a2b54523e242128a996710a1543a8ad2c29c83188311647c330459229f856a8229e44457a4629e50c9e8752ca554be9611573249f94123ec48a28755241a4d708fa8a22ca895d0ea594be93511a28254d2312f222a19872ee08e6b9130fa4fc2456121c5482729094a28a4089ea266945ad850da4fc9995114515a5d4b9a4615a328c90aa5943a882151222535892ce1b49991f2925849f8752264e52d04ba5e2444e4be90e5844cc52a2216748555040a3ea283494526629e90a462266ba121c155c634852e64fc6b86913e21cc397709e4b42a94113f1d53115d17d4d4b113912d1e547))
(br 136
(k 2 2 0x23c12491)
(br 88
(k 5 17 0x14312245d1d24647c9893f0f25741d5390a94144156f12d23ab2846a42152308a1)
(br 86
(k 5 18 0x81066474ab94726aa28a508114a9791320a16420a1548091f0d6a291a1524487507f2844b939)
(br 82
(k 6 21 0x908978970654d4b993d27e4ccb58775146b8998ae2125152312f50c4bd131214c42044397d2621dc2b94324644c428d74142c6408d713e4fc809135bc5154713f03c8a9194ce90514224442a8a8b939)
(k 8 25 0x28a45ca10ee4094110e4f4898af26a47423a11a58d0527e1e48fa8a4c49684090511242840a1222e1fca108ba0a5846b92d0814048494122ca9035a7a50448c8712e564205090ea5343c95d25a44c5095526a48811d4bc3188125a5ac6524655ca39050852344b93d142a29313449c84bca122610a82842a3a194238771052020cc44c82a7254445d8714357cac87f2de0ee9788baae4fc54c33a3e2265144744531e47c8d0a9aae45c6b92f202919522624e49709f23a9688291727e47ca7882a261d4969660de8488723c2824746490a424438af0ca2b80af25ea29432a4899390e220c4b48f45c58c23c4b2deab848c829572a4b309692f2728b95724423e5790e28a6b88e89f10e4f53512e15d21))))))))
(br 86
(br 132
(k 8 29 0x27e2829e8af13d54c4f587105584419752de53c999552ba28e35ca084fd054e54d13948c5052b25a30a4e4a897b2d263cc39332de57ca6854a0a47caaa3a0a2a0a5a53f1265fc6b9792025bcc896128e20cad94f306574aa97525a5ec9991d5dc5340de5f43a90523a8d8270962945596311e4f41262ad1f226554478d725c9992b2bea088eade4b4bf88da469083a885102414998a513f30d111051531415151f2264ac9991d59c2442342e8af46c5085089606346ca993327a59ca514548c21d1109e9011425bd5f2664082348723619cb3169102c384cc958712421247727a244ab0872465bc408b315651c1d53327429451c5290e4445583b88744c8308723e20c99833a424748991110a1569690125c48c30d4727a5ac4b985011b866a4ba897414898c2a22b0820c54a8e44c8888123d2f)
(br 156
(br 92
(k 6 19 0x21409a469522b6235211061c44853107f1d42744f0a2a42688548ba10a52890a6a23a9682d9214445cc9f8551214bc4e92d47c4b4b108b9112744b822a8a13ab28710fe1545583a90a2a46d08505d44551)
(k 8 31 0x2ac152a3a4611ea793f10545c99901097a3a5548b93320a10a1184f06d1564749114a8988e85d48ea264796b2b640423a47a6a1569693314acc844d2f16545d8b12f4ac4b51f08f20a2fa54a8a28a3062ad054f4117155352864ac8f86925a2949986d2c428e44d0526245c4295d1a247c968a927429e45c6b935186bea2217d514149831625e44f46915e50c9990514a23e3a8b18b2049a7a4e96354c274d714356d2110504931a27e429510474f54703a91a4bd1710535c52848a2210e104bc96323e534528af2be45ca796d34a5d4b287f0ea6c4590855744449792b23e1d4a8a6a0914749a9510ea4142d10506b1dcab0592c498854852922968244a2a0a2bc989172745150111729e56d2106d050a6a2949112f214165650854c49f91f12f4041d5110754b44148891d25e47ca3aa20d21249d25d1b))
(br 92
(k 7 26 0x16b12d50c4d42e8b385d23e3688f19963c9583a94a57c5449315135c8b95b11d5bcbe89aaae2d622e499a29088b92f1264145288d27e51c2a8b223ab084388fa0a12621d212a420a978baa42295130a916f485230a3a0a54458818c8708d25c959431262825ad4f2460c66b833ade28a1ac5488d2a64bca189745c6a4a54844b467d135841d53146c234a196727e51c5452f2c240843836a5e44c18c752662ac40868926226c084ea0a29511)
(br 84
(k 8 30 0x48447c90a5e154544908494d49593d30e35c4158912145c35c9786622ebe84cd054c415e0ccbe96510a5bc9f9310d224ca79555dc6b9572662342ab521351630d224255ca186910a43a0a24ca78d746caa9310aa285690a10b690e58d512de5f43f9552664f49593122ea383483311a47c978ca12f46d2d11f043a5e4acb4a424f496ace151514aa9472624b4469892ae5bd231352624843f8d72ce45c2428da824cc2152d44cb0897850d130851269089ea0a4bc1fca111a8da3a0ee194918428578d68d88da26808d48bea8a0968291f0494bc9f8c9b3244c665012c261ca384149789226a414aaa4225e4c4a08690ce4d51d5a4968c894324206e66d2f17544c9e92d1434042d28e935246c383b92211c44cd754446c46d0525e44c6b92d2848f)
(k 8 28 0x28a3442152110512424c2d9531d45088e91118527a11d5449f83d01a14457828a224f482a6a2949103e0aa169750922ae2822a2bc8a8a8644c2154f1755345a53d0632951b2ce9088288503b0ab415210711541b53d05559c4bd2d06d125450ab077485892244844788da8a5985589aa364f41b424905244591051121d42c8a288514a9088d20448465045151514509672ca0544842429aa3645c2492b11b5ac186c8a462a2888279560d2408914145e4a2aea08a968bc8aa2141243184a08a204412264e89085a47512159c9791229e898a12fa544b0864cbca6a0a12248514a11e3a97d4440ea909620a12a246cb38b12a6504a291210a909756e40755a4a393f266624979120b44e8a12a25f4b0b520a8a221d4a29121c890a62052a36b489d27a4fcb29472a24cc989611244459957428a4bcab9115a44b51314a0d24088f22e25ebc8b10ca4d501)))))
(br 179
(k 1 0 0x0)
(br 136
(br 46
(k 6 21 0x4b4156969352ae564a10c22444395512d2944088b19215128452a0a1052448ea7a25a6885c8e207725e5288f1a22052108f142244b317520a4844389327a5544785594a34509)
(br 132
(k 7 17 0x95942614ba96515e324528959551330f2a393927a5f4204908e228e53c8993d2942793f1212449d09f1022cc5787f1924848711325ec5844c851925549e8a509e53c909560a110a9793d36211ecf8d10853244e92146c414d7)
(br 56
(k 7 27 0xa384e8da09ca8eae91d15661c275651ae9987f25655c26a4ea420f29e88109d25648850d212242de90895a7251c9e8815544d56909f25655c9085c93a2241ddbf3521d4b78631022aca51131223485c88909e0a43e89093a4f42a8822aa1229096121aac822d7321a204479171124f46b0be8b911e22c368930f22249d0aa5348e8690d6204b48ab34444c8b99227a2444f87713d48487)
(k 8 26 0x12282969226184408930722cc5592109f9312a251d0511727c4352f2742742246d21c2721d4796141224f89318625c8e8ab554554d109a8aeaa24e8aea7e2ac55ca105b4c4ac96908d93a9caea25e4e5650911ac272488b91a25952d0be88b4e44089c8119394145b097a0a998ae8aaa7235c1b98d5b45442d86909245c9c8b910246d1311b1723f81a297aae0dc8d9130d224c619590c62044b8af13e1fc8703f94a358be8da236b48978a510e10e649222ca5d4aaa3a2362b2999230d651ca18af15617223c578ab2865a52f10e4fc4e843a562452d0ab8872a22b86b1121fc5782b92e4e4348c31262ae4781dd2f45c8e82095627c48a42428ab8a4942604d48d12fa2fa9c9590284910b5511564b53d))))
(br 153
(k 1 0 0x0)
(br 141
(br 66
(br 130
(k 7 16 0x2265a45454513f56cb28ada8216d5cd1f06d24c504a492322465d210af19261c9197928e6896f0b995228a6344e942484194c914a2c25c8b08c30ea1fc8911f2bc1f4b092e145284549a2978b29632da8b89084eac2a188e86baca28a5a427487122635472c62d2ab8a2a9a17235c43a424e52b)
(k 8 27 0x5ac9595f2a647c23a2ac5089755ca696b0c62052f15756c55c54a0225e9c8b7aba2d69682f87728221ca50448971224ac4e8c905d2e43884590e908a8a86584809830b94c425c438f2bb88f85052125658caf9612865757723a1fcb79231ac4b58712b142a385491d14ab2891a7e1934bc4b8105210f24e854aea16355d231512de6243c93f2ca5c84387551c51ca10a909656ca195129a5d42f92317251ca49872c635897a3a868404770f211c2843e92e25eae8a3a7e56ca4848b0e0a51dca489d0f29593909747453d2312f21d0913911d2a24b4a914a29a8492113a89821c484a95049c96b08b474578a78ba1acb288ea8e2ea5090127e6b8282ad8a094a0824e8ad9a24bca1a424e4a39012c228517))
(k 8 26 0x27422e4845d20212e359410be0ba619311214b44f54711a152598ab90e0f24e824c791021acd99a12d22c2a3857292868ab9411222349f947202194d75144842e9391121ac7502ad212c224c9892d2eaa29720ea2729085d0754b4229010aa2a4b112f11d51d1305ad2f5149087542412f24459943474cf8871724f49094509155c6b93f12f0ee2426b95f11311c1548708145c5053f0fa4e44b4352a42a51f1212f24e4cf94530e4fca39492262449793a9a815d4841f54d1663b90928a4888d08f9572ba249172c25bc33ea495f25e58d23141484a18a2a6a034bc81ca722cc9d1723442724e92613a22e588b90ae344970772ae2e8810c328e122ab9562c603baea2490e13a21c5f12f45c9e843a7214289848b0e5480424e887524a196d31a50407569161714d893d0a96a45053901dd391125a53f2de2cc1b9220a64b8489a2152908ab1b505))
(k 8 24 0xa896217548ca78692ca4f4a387112147c9d22628e868a8ad221a9685e4b10b14851d0b12ac40821d215640ea908d108a154c4947097414b0882a3a2424297216220a488850912464e96b23e14c8b92125a23a689594e4808489451561fc245972428489189114d4e48e838a8e28aae855a6a12e45d2d04529a55d0d1352742ea102a2a8e8482289d212434751450d14248091d25a2445f2844e49e95511d54435823421d99154d29130ca2ac4f9591a514521d472f2ba889a7e2745d5212822429684395728a4850d0870fa8482e9230be1a4508ab2124e4d496f13e4f440861551272245471470cea0a0a20a1243289d2425bc9690d2c44148e840ad6484b795945ca9))))))))
(br 87
(br 131
(br 144
(br 113
(k 6 17 0x9a92f53ca68cda8a2aab78a290a15a0baaaaa65eca5897a7229e8e8a598f46cb18bf93956c4d42b5550ad574458714cc5aca99092da29c6294523a4d53d)
(br 101
(k 8 27 0x6512a2c436849155234234a907b35c8e86f222152648a2a6a58c4bd3905d29a4d53307b0ca2f82547310e544224c9092538378a5244a786892f15a9189793e28a10a6493515d26a34453aa61929189195208a4a899a221090723dade2466186491a2ba344a514d2c418a3d85310662c259451e49d11f0acaaa4cc5499f28a9788f9514d454d89133574167174a8983212978515550aa2346195d54c2486f0ce53d6f1335f41ed8f1492d6888688a90da3144e8b112a5e49a9390ce514a48491395f5231892720e2a08492124453d13d474ab05156f13e246a78870f652c8f8ca574999160a09ae2b44294a246a68a7a9247462d4514f544295970a932448cc51974d4bf848d7f22e2aca69412fa52d390ad1928fa360a94cc2941a436992b795113e4448e96328a46d0d)
(br 61
(k 8 33 0x5695d5bc168490c91cc5bcb90961c45d50d23627cbc886ab61946291f0a9aba75c8d9a136617486aa20852740ac773666845885d18aa693915d05a1d44886529aac85bca88a0aceac8452a656d4509128a274b3a2e22c2aa13a20cc91561cc5c864b0a19486854ab2096a29175044585d1534e458afa1672dea195b29e2b69c8a1a565343290d3663142eb1e07f13a086418ca972002655750b946c1a2a28ca28a8686b09d245410ba1e4629260910912b4bc91f2664344ea822c4628de09a1225688baaa1e4458b10a895a548ab29a9e8e70851121dc2245695228a3781d87229a2589c9a22c4314c90a912454c24d412e41e49f12b18a86842a5e1924882e8c92ad1d0a593a664868ad0d10daa194d27a53cad9330f22aa489394440893249d2725645885695213e574b911f53c2b4274c556c1e4a709f15acc8418ee09d2c4549562d22a4a691115a564cc88324465c47cacaee4bc7396b51535)
(br 66
(k 8 22 0x564a289f2ee5ac4890d0ca52c2d68d8732aa2e42490d14a2363b8c3504514aa89f106958e70448e62e52f0d11264e4a68c512a27c3b93a25e888a798329630cb3a2e2861231548d91d29a24452a8233e978978772565ec488a5236568564a5a825e497897a2e294a482a8ba50d4509d14e244274951ce2955d0ad13a6189794d2863cade1532aab79493061262f639ab628246c2596b28aa190d12328a1e4aa96b14a958ca92b068a36a88c52aa434889835dc73852a5e30c6b0648ee244514a90a925486835895534738aaa220824f8b3a3a22c475792725585555323653c628a530e5eca5839a5e0c924cacb1658c46d391720a55049789d29a6846188bafa2e45691b14f1bcb1a8a8f81e4918e6041154628c92ac5048b0953443451115a068aba29a56aaa29420c792743286297239d33)
(br 51
(k 8 28 0x236328c52224d5512c627aa58a297f2ee46c7325e29a0ba548b395a2468d92f18a3242a4a55bc236a092f22e8f8568a50ec16724c1985f514ae9a9244434b38ea0ee24c4a8e70874bc4689f27212a348ca9521e49d03c89a9124e86b09f434538978e66181ac910da1064e85284e8d24a84a91a1434e4a92ac1453443cade1645398b2fa2349c8770ea10e619352d246c3989f2b23242acc50ab2fac184fa1a1068f8a91242ba5a4549592545686509e1d462855a6a1043c8e74cc1125482093a21c3c86d0d120cb9)
(k 8 21 0x13a2aa2743f9220aa4187510e1622448b09d35c2443687927c1b43c88312239c4f9262f22c55904592a1d45903a93a3484ea1212a4683c89d0d72ce244369260ca11c9f11b1ac234490950da2e83c9623022deaa82fad6474ab0ea628254249561561dc6113a1e4a504593e1064e8d108916255972145039a8a4494d30ab58849262fa9c83709d5541264e5450ea688aa8610da4a8aa8b20bab481544faaa648066aaaa64ac3783987f2f22754510e1ac488892a45442249d151514248c34d42d24a80e6a88761943f8ba274d49af2f61d46b86b0932443b84946c10e549350831d4b9109294ad))))))
(br 132
(k 8 23 0x11d14514d26632559256574b596f2c29784e85ac5856f5144e84e99628a9c84eaba0e68ea5e2a44988b09ca8a24495ab22b2aaa4623a19224caa8a2a464742e8a0aa2959332b65d50d1332b29d85348e96f282574b5a5e4e49d8bba56a581268e8a131656cb587113aa293318a5bcb095d4f44cc9d89110a5ccae9c60e22a24752329a63c6489ea9e2469c8b5ad214aae891a8225e9d8b9a66274869562de4f4c58428ba2ba3c81bafa8889596b13d3148f89eaea4344f54d28a48d1b)
(br 134
(k 6 19 0x12a12b2deac94923a2564988eaf2a298304aa464e84ed452de324c19792b6524c691d33e5d56715109d5149d9434cc25e54ad22a2594b4a6a46c2665497b2c448d11)
(br 84
(k 7 19 0x2a28ea962969584aa46024a3a9aa5e2966489a91b0f225eb3af223a0bcb196219248c4749190e5445883512a45c9588ea3612a6888e97926a5443f8ab1920d5754e4474a296331a4e5552b22a24d44a94b14567cb18a295a4ac1151710e22e8d855a72236c7a7a274998a5)
(k 8 30 0x1ac918d122222c4a8712acc0888ab20cb544111110ec48d6709e1e443933296124b19221cc5c84a9450e30f24bc852b24ccaa839a6a26a24c439890aa2b4999592e452829495444244b09452fa95a7210a2461c44593b2ca56cba94118a4d4379672fa4f4b58a52b2a28ca06d4441b4851c65a4a59412a65155d13513511d5454b27a48c8f96f2d6294aea3613d44419b5844f56f15a29455a225352f0a48aaaa25f491989186535110820774447f2a652d670ab1395f43899910a1fc148791c654c9513546ca08a9a3e5149d0c511d5144e5652c627a8f89caea60cb38a2a762e4b792309ca6a9795913a4444f45c96f1160ccac9410d65a4a991b28aaea2e0790da34491a722ac4a9750ca1cc388b913a294b1)))))
(br 115
(k 1 0 0x0)
(br 101
(br 139
(k 8 24 0x4e49a93d5149895512f12f54c4bd6f13d041a7a12d6b29e4bc5b56f12a48c9d16f57450c504d487729e48c9d56c29eb58850d7224b49592923249192f194286a29160db50d1d17d2869aa421451429794b23a48c48498a3e56413aa29532d25754f28213a9a856a7a25e3243253128227c8e9520daa1827d3d06e24636a728293f1352d6564b488b2622ccb29391534f4ad8571325852d0651414bc8f9392624f427c711662850103297d514274a50715542752327e0ad485412b24d4b4961071404911212ba5f4649771325949892d4444e4a289caca28a979112ba0da4e9530a948c2b44f539414444a2a62116b78a493d4b427a528ada822a6a48ada9e116a58b8a7230c65d1d15b12c888ad96f15a9189ea6a116c785292e08b53c6f02fafaa192f4851b)
(br 143
(k 8 22 0x2548285ed415149984e84ea0a29a4f84152f5143a8259222d69c8bb8912ac14a97a021221d4379011775f51b12f4c41e42a4a50ab4142583c93a22c8d84f08b17437a12122212beb0e4b855a4628a25d1d09d1450da8495508292d59c9aa4228a2b9231530ad20a164918752e2b393115914a285094bc42464841450a5ea289ead25d44f93f26213e9692326ad3890b0e25e1b82c6b39351b625ebba8a48c91039a424bd391090b34bd1b1672364c4344731454e4b59872465f5011670e648cbe9394748712d25e09d244568b3a424044593523a415851536a49c84052f2fa4744908920219c3a8492fa4e45712161c48c8297d4f4484485535aca7)
(br 151
(br 83
(k 6 19 0x14515a4e498965099afe8e844aa221a3a98b14221c5fd0914548c2b48e9392c288852921192444438a12a2b48a2b3628a9e8b48a2a3a44491a0223a27491)
(k 8 23 0x918a48808b10ba60d2d12a4d44b47510948d0d2a21454746952d0e24e44e9092ac1b6b392213a266bb94f23a4c4c59592125a45250d2728886495914a0fe91933122a984251146c554324aca1a0ca4352303693a888648cda62366a7a364384e8a295325a65ccd98d2de14f15951477122aa8348b110e23856af21a2a185bcc9096254bca1a1975bc3590d266344a18b315c2ad1d2fe0e69cace46d2104b12d242152324468a52da2548e886a6625a418ad0ab4f43249d0ab242a78ee2de48ace46cbfb7e13a5085151d10e14a8d9432d623a99843a2202e508570fe48c909530dc46c8296b2b213e4742752d2725551106d54cc58b99432a65550d0cb955545210a69560d61ec419432aa4b490b2e48836cb5b2e2a28e93920269c9f95914a435450ad2d253cd094d30a4e4869591b659484880a224f4554a294d0ba214418870e64851d59c97))
(br 175
(k 6 17 0x2225144053924215cd38484828a7a2291a7a16f48ca98ab27a8494b2862c25151d11d65ca086b88ea8a9a91b0e621a42577)
(k 8 32 0x1561ac3c8952b2444772ca56ca990506e15c9098f2fe4d498823523242424bf90123a514b29352623388e8a79110ab4e56714f534bf855b1e515330a8a7e404b687b0d61e4588570b14b49098f30654c829312ca4d5b70e62ce2550d23628226a9f85489d25a61cbf9332fa514ac96709d584236908ca4d41fd0d11a33e80890a0a9188da721ec564732d629e8882c44d474d71091234fc9897b2422ce8091d2b65148d90e10d48ca708e88da225043d8ab1925543396130e59cb29591b660cb593553c35d2d65c0ce2825588d2024342486d06e15c5895b2a629e2424e90d27a4447733e5152320a63c8d9311674cc27ea99ae5accbade1564044453f2aa4c44a96f21a1334fd412b2415771210c30e68d91d14ea588890526229e8d87311b2accd84452d36c869590db504b592109e94153c4892d54c35ca0ade29d43)))))
(br 136
(br 139
(k 7 27 0x2364e81862963da724bca195b1122bac68d714a66c98a369e862a5a2364288d992192cc853caaa7a4ec4294b1ae58c5699913b3242493f13d4b4525315bc4f49a93f10a4c4a48ca25a4c95903893a414629750ae214328732925644cac22b6b48ae94b4042141e41ec7f2de4e96914e1941fd6159426a26aa19590d221468905292909652462b653cc993f2764bc8da5a13a4c856a624e4b9)
(br 151
(k 8 21 0x9582e56116b27e4e88dad24ac6d13d4e44249cb162cacc9b508315610ebb92213b0a553c974cc3f85ac46cb934ea78711a250caa92b2762952113312b2e4a70bc9565dd0101123d8ad2744c95923a4b498aee1fcb48ae8a726650caca422e4358711862ad6f04b9062563b89914e2626491d2aa4043fa1a2aa14a13a688952f6b78a7aca40410aa49514cc2156127a2a29f8428ab5a4434990aaa42388aa92125a4ec8ea722924f5090771b66643a96f12a3148e85d14e2144b8a52445449f93d1395544a8a52b567)
(k 8 26 0x2664ed211432be544dd899326584568b90b92fa9c98f276244848bb9932e25344ad651b64e84c87e30c54496ad6b3931019d0d484266d38ab4b4b18d3a3a404aa90927223abe89125c274908b297243824430d210ae4cc8e90959c2997f48c4b42453d33e57450c9ea426045294929a5949887f2be4ac91a3618a2565294926a4c44c82ee42a420f24f9551325acb90c52548293d27242448482a360f6489ae0b08794b4488951661fc3893a1869196f0ee2ce244989565a456cbba360b90ee584b328622c4b43b9565a49989f2369589c9ae1865389683695921c4cc954353f)))
(br 141
(br 107
(k 6 17 0x2c40f69a951484648368c931e4d44ad6f2a28282728295345d6b0a113d22c5c8771e44f4ad8ad2023588b90529429645afe242548828994fc25c548e610a4a923)
(br 139
(k 8 22 0x1632a4448b925e58428a255210932741c4790de2fab6890b1e4bc9f92314a9c88509c95ab28828a52ca5856f25a26411212e56a422649793d2ca09a1bc3b9520f63444a96518a2842b4375f41529e8688f69c89c8a924219c4a92f2de53c378771e41e44c8890ea5bc4a8a10492b4710930b91748547407f2b55b29e4c4c90a116b2b6629352ba4bc548b48a11394145495a0f6b189190a242968c91322d21e49693f25e294628c9132b79222720991e54509925442824a5e272ae8c92462c501)
(br 63
(k 1 0 0x0)
(br 145
(k 1 0 0x0)
(br 187
(k 8 32 0x12b25e2949889593216610a9099210a3a94304ad455acb895f1161d453d7d29663cb795328650452a0a4b4bf96306492b1ed35054d351922145358d12a6ecd682a48758c484670bea42cf96514160c5ad2b0b9152968a992b42454c43aea32e5aca68a54bd1f2965bc07531e54c61a420ccbe8c90f652d4107b1669796f2ca242ae85ca5a25abfa9e256b08b2a861a2255312b41168281752b424a996f2b650c9892d242214570a0a3e5d4af8e32de5e4b09432ba2c44c92f26a4c53f03da56868978a51264b4ad9432ba14aa787929a254588588de808908a08e34ac589a12a628a9783994a2644853125a28a8696309112b2a4ad92d21a9a89088f8f6b881564c94a2c43d88540477018a1b4971a2424931225146492f1622ad4f2fa29e958a5a6a5bc4aca98ee6051d)
(k 7 21 0x909c62d647c9e92d2b650c3c8f6242c787190a4c44bc8494123e56c96a7223e15a9e9395f44849c95b2869a854d3926a56c9892f4fc1052ea1cd6b0e256ca188b485631212944e49921a25e31e49854d351e44c8d133660cb198147450501))))))
(br 85
(k 6 12 0x9c84bc9508a5488091d10148c5e50d2144b4b19234fc3889c93a0854e45294526a2ce86a9a13312e474918654bd0912b23aa1891)
(br 86
(br 128
(k 6 16 0xdc4bcd1514d68a530226ab588b8fe0c947d4d1174fcae88ea121524749f854a3e42473046a3e4c4ae94d27a6041b8a529e4fc4892d2569c923)
(br 113
(k 6 24 0x2742562454d152909650958873264f49a939535052b62d6a9848a3a23e3683f2de10e978b5a7625652caa9792de574b28372b654c9a93b29e65d7f04854d2a65dc95a3e848978fe12e99897abe26624d3f109584484a7)
(br 159
(k 5 14 0x13921247c12a515232ee4bc958d75346d8aaa2e1172a53114b4b45c943)
(br 92
(k 7 16 0x998830a908d484b7a2e0832661ed214bc2868baaa14e6bd2b08312f36d1f0692141fc25e8ba0aca85391d28620c430538c20f64d43488907b47c3f9392a44c8751745ac4bca8a6a2649ca5a0a72a25bcaf9330a947c45d8b4844389093941445c7f24c0a94bc9aa8a4b4ae9392564cc419312be1544eac20e61b523)
(br 78
(k 8 21 0x47d4508fa8a595172de2ce29a6486489d91f5acc089a6b49a80b08955450d7d03251713d5ad7d2b64ec9aa722aa2aa648ea0874bc3b8d729aa88be9173444bc8b94f0fe22414c224aaa5e3d897a7610e3b95210e1d46193d13e4d43442109a414c08691522246d8b3125211322fa3445486d2562aa48d452ba1554855b0ea4f41ec4f95b2be30c3989327ab78d712f4e50904392f484b293922e2468f8db26a9682cd051654e46d94d2864ec9592d2b64cd61)
(k 8 28 0xada8647d8d484c08a52664d43697911f5042a43129e96910a5bc3b9a90ea2ce8f9330baaa658ca5a769095f12f504731321a22d61a2ba91f1324d44853b2be242a083d2b6a298754426697aba16b14a25ea28e696832422443aa69092d132a68a892225a00520a8b931514a6891302574a8ac201851748497a8a594ad9a927622eb092d117414a8a7231a25e8fa561451529788fa7291827a908e65ac489610d65bc968491b66b8649210a0a5e5489925aa782945e4548972a2978a727a2fa25ea98e68f8b5ab65541d92b0734749d93914548c47439ade08e8caa2ac235d09))))))
(k 8 29 0x16612ca593311d14e12442819c7b344508890fe6489113a2945152314536c48d394bc4744050d12f424989632b652c8712e0c91b64c4b4880a6a979232b68b89789d2e4202a2aa235c36c849352b658c9f92b2aa4f49991d034465212978731ec5989312230c5153113a8f83449a9412b2868b3a3e63cad88729658c246809661011b697a7e0da5092b13547447cb91ae45d2d04ea462ce80ad609d1b610d1ec9a89d0e65543f933324529391229789a9864fc47436d7f10e14d232d622c499771ae45d5305147b0894d52f09d48c4a821d0d2cc4bd090d11126d8d710145c4bd7f06d21a5c884ad624c45a9e23a4d42454d2ee29ce302a4730ca2747b12a36c9f88b2f6244b482663da5e2449593f4b543))))))))
(br 101
(br 100
(k 8 24 0x9084e89f51455c9091354c9790721225e5a56123a1324842848b4342948686e22e218338e623e3788b92a2424d44bd0d12f514408912ce564918732ae1741cd0512a3b8458772c211c8691320e4bc218731ec4744bc56a425444848693335c4bd470d748c5156327e15a8f82f88eaa28389a91d06e434919690e68089089923a2c68f907424a7080a46484238ad10a1ccb590725e3f81846709a21a8994928a54c9087320e109484a789f14251c8ea5e4fc44d0112f28e21884905095484808b088a31697a4613e1bc2fa3e5584d40449527e294ab09a564aa8492964c42ad051ae2743c88394e45c4f84ccab0ad5146887323a4d5210d723eb285593f44d3908b246504ad91f29e5848493f2624048686f08e44c21a4591725422d2112141c978ad46c5a49c91f1234248e92116122c132a293923a8b91b15619c5088e92215646c8b90d2542041fc39414b3)
(br 88
(br 85
(k 5 12 0x4841cc3542c8fe8e8a385e20e2243d13a23a4f81aaa8a3a50c9989d25a8691f27e2d259d01)
(br 130
(k 6 21 0x2363b8792461ec9e87f0961bd3908f354b790d13a11c50c9c93e29e0d51dc989432eaa387313a5bc9091f5442cd77045a3ab3845d3923650c8f93d2d2c48a7)
(k 8 31 0x544bc82ae2448b9aa1f4a090d09a594468122c38d7544650252541944923c16c2a8a8ac61b41e96521a2a2355750921b86a96125e9689aa362a235c7f2ce0191bc478998ee1cc1cd1f2c20b68b84aa1a458a88478d716c4a823c8b58c1bc471391fd8f47408b244544652fa4e43496514e4351d0f21b49f93111a178368248d29632f263c9989911e6a97d27213445a3a1f49893e13e4e8bd93314e1a84505d0914d48984b2de0690ba1248691e6b81759d2242faba92f6243c86d11a2744e49f25a615210908ba4b43589f1aa27a9c93323e4fc9794720e59c3984d53922ca503707755c469331220ee3f90d2424fcb784bc3f88d2ce22c399174756108f29c4e96625a2344c83523a5d43686509225a46cbb91d23e11c53b2625a4bd692ce43501)))
(br 86
(br 89
(k 5 11 0x550de469012424244e8a10899021948094123a1dc2e8ce0ba488829170f624495)
(k 8 33 0x82812450d512264fc9892d113484978964b825839274a981048918c05a4f84b19412c44ace06b46c9109d21444c3f8e609f4856b15114420e4e87336c3545d04e8fe1cc4a8db122348112a8839ac646cc993f51446c3293f54c428378fe1741bcb59aa468898a984b18358c489791ac4a93225e2fa26a8e9571128f832a8645c5f49d0fe13a8986aa5a0e617d0ba1bc9692e57d452a61ac4cc7f22636c4496f484545071ec0963587316544cab8b48ba13e338a2a2e07442a0211f272b586a9052be1dca79075f46952d27e12e89837a360e64149d10a84820890a2e414484d71b64092301bd6b0f60de4089d1cca396124622e6b839839aa68e8202584655143729c274474d50db0da2146709d1dc348951222642e90127e424398398de48c2191b0cc0414146a93125a1128e92e0cc918db0ba26a2a8d71222148388d102404a1))
(br 107
(k 1 0 0x0)
(br 89
(k 7 20 0x46c99a0a43490867c8987f1bc3d8674741a43293a0ba528474908a38d21ec5bd1721247861082294590d50ce3c81ec9d2843548111d2644148d04307d19c4746113a13d0c22749f92119c7f2aa0ce2990d25419c4083711a194a709511b1022ac4c8ba1dc5292228a22e9896721225e8d9232820ee8e83c8ce236b191f03326a12252a261220824088f29d01)
(br 131
(k 5 14 0x8f81fc891212342e89912a8e8bc9214d44bd7731e0ce0fe19c378d61f461c9515151c9113a4344cc9f)
(br 51
(k 7 27 0xc6820a8a1ec489132665d4082b3ad22ce96847aa210a23d0109502c124228ca2020e8808ee2261ac9713d0ee25557123424133545130bc5048e8951b623a07282832424178860d62f8bc8770454cc33050a8e2ae9c9092742744a8e625a27a8493512a9f82c64c55151cb395924613e4e92d0e68689e88da724143d819a3a27d21)
(k 8 30 0xd15440645284d47f4744f9590aa4f49c88e85e2547731e47c1cc08293d2268e90125a20446806a395311f04c3d87f11d1cd631414fc474a0a1264c0d128a8ea8e5644088d0e61ecab97759c41417b1e1132452f07753c1cc2e96712a2a248993262164528690aa25a44c9f91f58cc78321014749692f4349703293525ca2835a0a164999570db0d559c2a87b2ae4d41587337e4cc1b9932f28e9230662848485f11423aab89c88923a254bc9091331749e92e9088691d11f25e62c9988e8fa1fc2290d27e1cc2a28ea022c6968475050e647c9f92f38e8d89c85d484970662842f88602a92e208330be4149d))))))))
(br 100
(br 69
(k 4 10 0xd124c4d4b311b264358371ae1dc4f8a7)
(br 131
(k 7 21 0xa493b2d22a2a093925e564b089f15112a4cc9591f236294909560944089d0c20fa504c69590c2274508a74240550c21e44699514a1fc5593a2145a551484b09472762721cc2b52315652d092f210a58453830aa62b426a3a205550264b09554744eaa2204868a895a5e535)
(k 8 31 0x5b4ad452a227c43484a264e52f10113a9882ac4ea5e4d51f10d1fc59d170950514392cc425010c245c1cca709d8cea898d4bd1d09524c1ec06da2e59d0150cb796528e5043f9512661b697a8a124439230808814bcb30654ac5151f117102898978b3424514438a727645ca193a568438932262448485514a4d48285d0ad14cab98710a0be4e84984725e3290d09912425463067126508248935dc3e82f8b32ac0672ac9582b51c3787f1ac52c27e49aa2074178850c6344c98490be1265090d0fa4bc5b08715a3988084995a8b815666d2f26250c49863272339130e63d8d746c03d93a3392b46c3585985d0d6308d70560dcad93325e0ce10e9794e1dc12655cad16c2b47f09d2fa1fc6b9176342543908513416c8b93e11b2664e8b34e42b4ab8490be544c28870a657c9789f1661dc7321a2ad21)))
(br 92
(br 106
(k 7 23 0x24c634a08a8a7244c3f8a3ad2a595728610e958899ae2928393308716644c83ace2269d93f0598894743985511a204a096b27e13e968a54bc52c458b325e8b8bca4610e10e89829a9286822452d5128629699a3a4ac52d5727e2728f8b3a8a3422688eaf20f68b92325e5947912f2c62269689720e48cab9492f24cca293923eac88e93f26610e9582a86527c51442aca6042c8a295a2560aa2b4614e505)
(br 176
(k 6 23 0x43836c8541c215390f24b448c9992d2242764284525656c568971562ccc792d17450d651451ac215131452ae11324d6546caa842844aea25d2f07b1664cc4589f1071945d52f4d51d06a2622a89d)
(br 131
(k 8 24 0x23a9a9330fe5ac8d88124624c9c89c89c90a1f49a8810e61b49d89f0fe45c4746513548c4e9b610eb38350aa5644ac9c836a6a1341543985f11a4f91d0f210e4d51b05522c46c59024d3515446c850ad2342143d11b22c0e56d0f21146712b2044d4338450d222c8d96f35d210bca8a5d44085533a4cc9d93525e6244fa1a2f20be185210ba2428698f1121ecab09792119c215391ae52824c20423a422ac8506a2822a89d8db1e446ca513956424d0d07922c2b47b08b08b2ea1e4db28e1564745d12f4344849d4d48f)
(k 8 28 0x20a8e89c91d484204850d129447459a262ea968b49130671172749da724ac38c438a711e1ac3993b2fa474c69392de57ca28aaab626a8fa4226214f4148ba7218819c448730fe4293528aa8845d394fc4848ea5a11736c36c4694e12c1945d07a204a389a92e4fc89a5e036c8d4bc9d95b2c6266a188529e59c21850d7525e4b897a5a90853a5623e89947154ad11d09d4144852f0d12cc5588b48c19c9096f43441408225ce311a51424c7b2264bc3695a20aa38a2849a6a8e89c91620a5985f0972ac274292505054745148d2a20ce9086d27e20a569310aa20a2c92d23c14ca50baa8e86816c17d213364fc3f8a38f21c64391324c9784495608919d63214414414850f2434a88aba424bc559394ad1b0850db08523c214870f229d1d0d210a2a824cad4d42b49ca5a204528a193e434d7))))
(br 66
(k 1 0 0x0)
(br 89
(br 106
(k 8 25 0x25e48d4714127e25491884a1a95833aaa13a43430b3e0ce55d831355dc2821841f93951d2d03da5ac385046752c1b424a362b228e8f93b24627439aea09521cad12d16451c5050d44c4b4a3824d4525655c2e8253125551f24625445ace13955d3d09545c544b104f4a28ce919490735eca58b3a7e0dc8988d92f13d19d1706725e2590d0368ee45d1f1450be52452491a2e2d83d94121c5ed8712f5a40ce9198b2269984e93908746d2b12b0ee2ac458790ba2344384684abb8b103d8a38729c93311b4f4958b28282d93d0da11f4f43d96f2464ec2d84a0fc8984ed755dc55d4f1234141b41face0ce3983394f10e55c7f07f06759c1f9772561cc2d88e12a3369e94b2261cd1b0308ba0f64a8a397d2ce55c4595b1bc9d830a5a8b844c1ec950931e44c8ce22c9e8734cc116a396f2ee59c4a9172362f62c89590e0b23f9332c428e479332ee27228ea892a4ec1e8a14bd1d)
(br 141
(k 8 23 0x1e83d8428e84745d12a47c3b9221242c93927e28a1dc91a020ce48ca893527e8688094a06a848b2a261224058701ed170721653908b91e489772565ed051010b2138244b789345c4a848a2657c4387f0914fc9588e25a26a8e90505d51419c48aae29e4590d09144c3f8868c49229f843a02a389a88491d1941f47910e0925288e8b20fa115011352c40749c90d04a4a8958348d14744b4b494a2456f26417445d3923a272498811561bc29e66c8f96b1742d6a7a7244c408f609153d2314f2721252f1175dc4bd2b13907612245cba9130d11cc7b25648c45d770d52101547768c9194b27a53c498338a24840f88991e26aab8338820ce4a8a889091d04a2a2828238662189a957132489230f606f1b4488a119c51490901124870fe282544ba9872624841dc912ae1cc96ade2424149e8379651244993545cad)
(k 8 28 0x48c2b49193b14e4788eace4cc9894f0924254527e4acac8b113b2ac4049aaaa0ad5851308fa2e9088ba5a41447c9f92d21255c3c84512a2c4a388d14e4e80fcad25a4ac998e093147ce310129411e29c6513a48c509210e61fc469010650d44888295a1742a823d47122404828b4aae484a50a545c2b47b1014d49c84c92114e45ce303d08f5d49c9352c2264a083d88107a3e8a526627423c96a1a59c264a755423a3b9011a91424254720a4e4909672ac11e45d6f13a0ce5590d14e4a87191d2ca1843c88107a1f43690d12a2645287b0fe2848701fc7b2e61e49f8670732656b15621c24224a3e564a388109fa025289f92d24411a4c88f2768484c92126a5649f8a74ac264a3a1a23e9981254714e4e419d0d48c0f23293515616c3f84792a2344887b1424ed1d5152f)))
(br 106
(k 7 35 0x2a247c4f89d2ea122b48122459391a21e5470915e42984309123c8f87325e23e3d84bc8f41c1163ba464cc3f81788e0690e6ab9331221b43fb1e0f62445b0970f64f84790e8e84780ba48a3a48c4b916274ba96745c194474ab0f41170ba4797f28618c3986b25e46cb782d0928e845a922641a84d08a0f4ba8a52f61fc3286d2662541dcab20e564590abaa21129991b2460f497a1a0ee958d7)
(k 8 28 0x15613202f46d1d0922447710e35c448e300f624a3626a4888b27221c12446c911551d1321fc1a8450baa5a4ecab88707d4e438c9513d0aa4b51b4046b91e0fa23c9f07b1c611e9c8398ca5380b22a9610da0f51d1560daba8d709127c9996f0fe8384f93a26a26a45c3ba364b411d1a43caea6744486523e0aa4898d25e4ec2244925a614b788d23c7189d08f27c1658925635d2104d50714e22d57266614c693f11d484968d7202868b7848a364bc8694a1354e427c48d1d1161161f49191326227c558e34e44e91e4ad05))))))))))))
(br 115
(k 1 0 0x0)
(br 107
(br 128
(br 106
(br 94
(k 2 2 0x27cb5)
(br 168
(k 6 21 0xa323614630c2f94713a23c358a148c24d3323a54c9d95f0de1765acb894d26a564ab91127654caf96928a4cc9f91d0de9e88da9623a4389f)
(k 8 26 0x30c3c91117f2ce1dd2329e9c94510e4cc5288b23a2149f8a58cca3a4fcae9370bfa6a474938c32aea493313d48cb385251d10e4dc9f94629221d791373324cd130c31368d8a495d6242ea91ab22ba27a3ca2227e27c970b1236564b38a31674dc2b247a4655c28d2708f17c48c285174fc29661abe1064ec59047a2e8982587b22c1322843f9830b29a93d0722263c83fa6e4fc519592b64f889a662364ba725a846cc32462c41fc7923a214c51232244744dc9c87712227c5a887296514c183ba826196f29e57c999532261bc62a1208f48cbf89f28a444899331624981bc1223794123a4d5170e2588c52de16a2721994a204a28c305a986518489174fc478438be22444c5190a25c28c478691122049a89b24c11a21c40946848278ab93f48c479331172de5351b0f228c2f9272a630c4981e53944c8493a27a4d44f5272ae4242f91d12e5644793322cbb)))
(br 101
(br 105
(k 5 14 0x2744091d10e4d51717a22e5894725a24e8490d06f1528d911)
(br 93
(k 6 19 0x42a4615e5293118a2a448c9895710a379330874b448cbd040a46af89196216227e53cb29530de9c92d26649d35145162ac8ac92d43421d090379528e8969394444fd13)
(br 87
(k 7 23 0x9ea8a16136ca293a1452728b93f24e5453515d52ca6832ab21b6848a7a664b424ea2a3a25a52c999091cc4f51b14f1bc36c4ccbea465a43791d2c422eb5ade24e13d1aca896f2861e46493a36c3f94d2664b48e93e11e88811e6da9e294a59392de50c8d9272225190d)
(k 8 32 0xcaa293d2a49c8b11220baa4651d3926657c9f94f2623245e91d04f4a30cab0aa20fea990d0c951535065594474452364444d4a2a2e145194aaad209aa72588c929408f1629189f1511929a87114a4e8ea1133249e9312ae184204a290d11e6d84f93a5348891b0ae1b4ae87b10e4e48b08b0c613a6d98a14f1d4508c514a15c30cdb14e44489851a1a11b2c439865296274899455fc28d6f09f9469386f0f62465e8a394f222514628bd27c1fd5315322d2d09c9412864cca31924fca79530ca146a28bd29a21d090c521a2a45884f10623c4386f0f65bcaf96528a54c4589f22e3c836cbd08f48c8b9390ae5643d88718a42836ca91133148d88713a54c97))))
(br 94
(k 6 29 0x2a415248d1b14a0cc4191312a30c5085497629c5893b12636c8f111152448588e211e3d94d10910a29c4f0a517caf88993e222424af2f22a2ac8c9)
(br 136
(k 8 26 0x4e425a2ed5112a5d4b4861a721a42b25195e54cc52ba34c448790ca20445c0e4698a31162549a92d28e4393b04f047a9e4d43ba7228ca483fa3617cc309927a8e825c4a87f2ce284c318a3d84c8e630a2542551b5fc34c750d357c57829c8711e2545186b0ca0e66293e17925a474995bc2b24d434cacb32524992bab0830d5d20453c478730924ecaf86327e284458af13b27c574a71372ec236ae9611314744c937246408751e4b502c93d4e48b89f132528c9)
(br 100
(k 4 13 0x2360fe6191d2664d4498db2765186f13e246578a7)
(br 142
(k 7 24 0xf21315d452509092132b08a78e25141fc9b1714b4c3106314428a92d44581b4264cc9492d48485a92d5fca098330c5488528c0872d48f186544b287129a504a188d0a3514629130c322e5885f2ec22e548de8d8a71172bc4f95f)
(k 8 26 0x4c4a393714229ca0932294a693325a16a0ee55428c951b6618a527e09527e5198a1764286f48c23c5aca344c49caf15213a2b29b9472261bc4995711e504a692d34c5ac9397f06b2bc4388d18a1bca189314e36c9d94d2a629454933176a2a722048685d82ed390c55244e454c9f98a434b10c51a4525091129188b0a52044fd470a32642d4950bb51423d6515728a5494112e0254b51325fc8699123c62a460f20a2368892122440549d04e2124085f21a314a32de514b284e4ae8870e21e44096928a5a8c52fe50448c9d45c28c9730c27e519412ba55cbd95111e5a48496511625ca996f28a2bd4d16714a45ca684f30623c5a9452ca54c4c87b11651c4a94b15e25c8509c96a4fc579411766984f49197637a3614f28a069a2e48c9995714625c9f86193a5a9321bf1464e92331453ca114e294578919769c9531024dc8688695222535)))))))
(br 98
(br 96
(br 79
(br 130
(k 6 13 0x1430734744dd211212e44ad3f0a8a6e2e51106aa4e47490a7224e484a712154c29c4e49145c445131471264348e9530e65f43486aad221a25962172474435210734f4af)
(k 8 26 0x52453c51cd5544b184ca665e4474a6ad232cba82652d1023551102e52d53cbe8cb29aac844a261728395d1132868b8c792149c5344ad6b302594bc97522649c6590730a144ae86913b11129a5a51d296a4888a5a868524969aa4853d04c86d9728e86d25a21490a722423542053d1211b652c89a1a3283549ca3a848a588ea724f49694d1cc624ac9332d25749c9090e2534409992da41ca48b490d4ac939174fc2928e881081554b886d2ba0c68685186e29258c328812a6534b49812ba4e54f2ea29a5893f11d4b4ac9175844344e52125a4f49d06aa7a51c4452d13a4ccb288d2ea5346d871121266bf888a8645c4ac358db27652cc195b2a6604be89e9aa2de5394329a3d89088132c2be908a9a5a8488baba49c5248992d1aa32c93a1a58537))
(br 87
(k 7 22 0x12a2f24b4c49212d249c534b1434485431534e448d0909547424d0707b1dc8d96b0ad8448954dd3d2aa4b45a91d45c4842344896f14e828ca08d0ae919050b2594328450d213c9688b16226e9587724e1ec54d1d2365ac7312123a1ac3484509e4141c85d2d648cb9)
(br 55
(k 6 25 0x1431231625bc4995126ea78590ee41c9d89513210c3388b94e5ac29ccb0b11ec26cdb1161cc126b793a26e20426d231324ec6dabe13b36c97)
(k 8 34 0x6346d93738632c9399f16a2743c8bb2ae918b91021462362ec1792d21264c0fca713a2e40ae8ae3188d13a4894725a6bc9596d14e2c4848a6a1a5184db3e0a32645896a55c99a469f8518ce1360a718c6d89e1623b96f24e4b45a91d0ea32d170588ae4344c8530ea1c4369570ce49c6589d1722d45190619645c8b07717c4b497015ca314e19c6310236c588430d622c4b96f1064f48ea7603f28d5f0869512925849e90927241429c3b89948c38886aca0d511a19cb49652b64249687e9b88997625c349531362c43549da569f833a3a2463985390227453c4c89d226474af97217617d1724c05753d1717219c9989714e0cc9d8589b614649a42050c9b45d4f1b632c4b89610d1514dca32c62d4b294b25650ca991703ba461a48ba7a2042f8671720ee4586b16f4ec498cb12e29c7b))))
(br 93
(k 8 34 0x26c4b48493311a4dc898a528c28c9686a8ea54c9b86b13629c5285d0921a428c5717222c408b54441fd21111226474908694e44fd431672428d8424499462753d0a30813546704985aa223f8961aa2da15148d3f2fe09130c8ea72112b789311b5141fd370889332de56cb293d29a0e53f3549094328c630c30c3484a396513a1469e86923a2d4a983285d16a475134d44343f86342c9652b651c8681fc63256594a3a364dc899274fc072358da2e4a31022944e884ade48445a0a13d1fd1705f2221fcaf84285f24ca1888a2e4cc6a8e207f092518354389222d45c87913a28e5dca289d23a48c8d10244cc30ab94f35490aa650c13a6aa2e12e30c4b17a2788892324e4b48691d2b21fca785d22625c5287114229c908de14a21a4e4a321245c8296f23a0deaf9130a54842589713a6588d8cb0791bcaf)
(br 90
(k 8 34 0x1862753916b1554e491a0e137485330732c44096514326441d4702e4b092750c9b92328d2d22615b27a4c9530c313e24639a0e84823a2e913242284459351fc58a3607f20e519212a6204ac90911d27d6f12145c4245148da3a0fe4754726c5388da7e05f09e55c8391d0265994fc5dd2b28c18d7f24225a4856f11b26cc30ea1a426415c619465fd2303f85f0922848397730c918f605536d5f10622c2e53b0254572651714e2420cca7e5c8992d2244ba97f2ee56453d331864ec28d3713f44d2d14e25a3d899abe2144a844d375344d50729226a4851714f554226564aa972a385c92129a4ec9a87b4ac53d1d10714e1a53d27c1a4898aa9724f4814444cc8487323a1944e8458359721945889d4842e92312146caf)
(br 139
(k 7 22 0x13d4b4a498d3065e4b79592ea50c3885d1722c43c9072ba274a28162ad8f627caa825a5288517a8d8c954c37865ade56414eb39114dc46c9b1260918f69e9711925649aa0e2365c8a1a760f646c528ce9084e8cb4141e44291b26a27565)
(br 81
(br 109
(k 7 25 0x31e1ad4354f0e629431230c7f20a5c88398f0bc4e4a71055942753d25a1728889301f8fe998939052224b45f14f52cb78a7a6e29ea1832c7f272a3890a760794e41fd2d2865f451d6f05c8fea28bf8e628a2a8a74741454ed0d20a4cca59370a887d2444dc9d93a2865ca4221a58893a8e2148e93e1222229190728a9f86183f8a748ca194f13e44509)
(br 97
(br 79
(k 6 20 0x9684b50920a4e4a68310aa4d44b53d2ea8884492b0fe1d43e94b1964f49398329a57d210b59964e89da0e24ea281147d13a5c8869112428989b8889094b49c90a25a28e8491124e4e49a93d2262e51d)
(k 8 33 0x21a29ea288da725749b93b13a13a8287921244c35408946c468992443c8852da524355390d519c6495729aa886aaca25c9b83543ba4649889ab629c424898752fa52caea8e0d54245f048a464ecac92714e4aca693528e07cb288890913d0d1722364d4b3a8a13948c959271324ea7e04f4fc3b8451324dc3d8a3a362b62229f8a38c6274659514343c90914e9689681dd5f4e431a3a2222e49c93727a29c8d93b48412d23a27a8e60cad94b2ae5748993724e41415d211265ac3c89d2be4ed6f12b23a10a354952b211a22895a6e12aa691327a1262e44487b11a5bd110934141dc848f21474e49596f18c5d444c5ca2246d2103190a27a1e5234b41ec9d0634d43549c9052420d6888a390a0c69689a91124c4456f1b47f))
(k 8 37 0x1dc4b5110f62e4a289d20e28e8e90524e286908bb88b21a21a838372aa4fc5294d08b4443b95e13a12686ad615e13a9092a0e65142945f20a4743f92118c2782c52112a2342a22b8972665dc15d4f10d4fc9a95d33e644a593d2fe534a29431324e44f4d50e648896a2613b26e9093a121434a193f27a44d0514327a272af96125a35489a4e272c18a893d2fa24cb297726658495a0e2223025c90513aa38ac89d2924acb293d0e65449c8af1725144ec578dab589f82ba7620c4690724e27464896a9a5ac8523a4f91b03c8f61fc46c572be32c4dd3903e0fc295110af4746a8498760da228578be0da9f85890d51c435330af23a4a86a9722a24d44ad2d2764f41c9871224e42c53f2665dc4e4a28b951c4fc470445774fc7718c1223187715e5541f89e9189188888b26a49c4e94512b4353f29c16b1269196527226e8892d2662229e91d1162468695e51c4c8868c635509)))
(k 7 23 0x424474488a486d33e1acb296927e2a299a224d42252d2128689aa862769c88ead609993541c65aa63984d5532740794ed070d6274b90cb04f47b082174a49771722543387110a88943266545214dc127286a887330624c4893b27c5c86727e4acb2a0a46c0f2a894927a32c1dc5e92727a20c6586f12a4ed212c2242aa96b01e47b54448a0a2a24345c91b0da88832c5ea6e848369374e411a4995f24e4dc6591d4cc49c65a5a4fd23))))))
(br 93
(br 97
(br 168
(br 142
(k 6 20 0x9386088a26a9084797229c23c810b917c55ca114d5144852d03fa36b3853d2313c4c49eaa628a2045e46d26aa3828c7f18c3048d8a78fe5352b16b2ae20a1469385f304509455bc27a49c8f29e5e8a48bd4244e513)
(k 8 26 0x5ea1a1fc988b90f25acab83caaa4f4568b39aa91886aa6242a6840a1224eb78a6ab20d55d448d6725a5a43c96f3065acab9312b2a391312129e5246aa6a4e453c46c90a6e242918e6a7e1aaba8a797a1aa3053d06aa7a146c186f25a4d45e8870a32b4550a309e1bca11752364b49fa8e13f2151344427a484ad2ae51cb28b10da44c9a8c157c444ba94d24e55ca29912ce57c988795fc4d4b895d2d224ca09492a644c2b2918da26a21a524a68a493a9198f1355a43055912744c98a7e2b249d7f18f1494fd110b11aa46c7f2de26a57d2108f1261d44395f1625dd370d51392745f111212434908908964c4630594989391b491aae5dc3055f03693523c9198f2b229d2709e18c1b47f1bd05))
(br 173
(k 8 26 0x4288d22e3f8571932422f4868b122e4397d11120abf8248224a316aa792e15a28c911262424e8a705721a4d446c4ea0a51c8493710549c4e52d14545d3f02047f28c28c7757c0fc6a8484ad46c3e89713a29c6f0af946b784fca31122144995f28420a23a4e54522e1c43489126a1b4a1162109284438592d45c89e93a15a328d51053043046a8692821949a88d96a1725690911313d5251d1622757d0c11234245243ba0a3a8848b106644c8ba5a28254cd399b30644c23636a6e5641fd1712629e204c10d60cc2fa8bade29e9395f12714f1254d13509288a421821b50d11d11753c9095727e20a45d37212c988489094e2849a96528a1b45a888ab24346a97a478af9390064b48699320a05c2791712322ebf8c107f0fcb59571474fd67)
(k 8 27 0x142304142352554b911a2445685a9aa8888105f3049394513a424be9461d417c508ad2720ac5e8c159c43541042a223782851116a898ba89ca262244e9454d41025193957c2b51704f12d0b94acbc939262272525272122ae919462725bd1317a22637a3a16a1469c89d1223045696203b9422c44691e11e60975105424424b50c610923c51ade2d695882a624b4aa84448f14e285370b553c424bd0b52124083c94908f2d48493929a57d210754d44249ca8a1822b45393116a4b4ba8ca2422b428451a724244e4c125a4e84495d0774445e8b525a4d4a289d35451c49d550ea62c5c47f11b53c2d5210815f49a884aa62bea48848ca0de2d4d511b51457c2854f4e44849c97d26a355174753d)))
(br 139
(br 158
(k 8 24 0x2363483a975224244a50b152432c7911b28ac4a425acb08d51420bd5145a55508f4d451445032a722bca9abe29e2d89314128a54d210d51451aa23d391fca90d50a54856f1211422b4b584f14a5a8c7921304ac93f08b1024c45e8c68a73045747526a10e2d452a421025086a88116a1b454d212b51114327224c578752de19c608a527415e1624785e2fa2d89308a21ca9856a6e524658438479626a857af6272538b0a8a2842bca505735e50c698a7282244339310ea1a4568479aa3045289326a204bc8488d51e49d09115a3fa0a0d52244e4a516214a5086d1392d432852ad25144e94915259d2d)
(k 8 21 0x2ba282608444c10890af24ea1a422225a87729ead8a4860a0ab288295d242b7856ad626a54890a8a2ea51c2754526a53c5787f16a2a56104847554c569772260c6b294128a1944e96b32622cb38b14b45144fc26ea78a7a8a5fca1847a6a282b78a997f4152156c5049aa922b649d6715b444135504a29472d65dcb0949142ada5a20a59d6546c5844d5112826a857d050a550ca48a4a6216912250c492c44157b16959c5a96d1315145153529e4b539047a725bc60d352aa16298858a5a20aa28b508f1fc24263c4688126a414938a146c5386094525ab089311b50d5b14744d1d))
(br 145
(br 142
(k 8 25 0x139175079142234658c12a45e8b921a204848aba36a38a3a8a4b41314e46ab1e5043b8892921468492b26a6449694527aa88a09532f21dcdd9852e65349594529267c9ca4221a57c9086955f2b45387f49c0daa38b11722d457c8728229c279532562b8af2ee15116aaface15b57c9ea6618c23428c8909323c242849361a44393d29217921cb51791e442496942242578608b52c451410eba8b527a10a40832af28d8c12662ceb08af0b52c42f22c4192ee30496909354a908711b15b3062daba9571fca31824cc468b12e54f)
(br 49
(k 8 24 0x1551750b5212a4a7e15128d2b11b67c53d8f0f228e4acbd95326ea6884884aa2a085181fd4f424cfa8a111545390a094611c1f9632baad83a8a92c44fd351114c42364fcba9471828693909fab28885f4b428ca893729282825a5347f2ce26d1b484236a08a6a6e304aa88110d3541f86a8ce444a28de1451522d46089329253c9690917728c58a8e161415110b10588fe519874dc424829362b64e4968930ce1c46a8c115a58cc189b59c6a5215fc16d3543547f0b515c5c85f2822aa609464e437837a4227258a6629207919690953182a79591525849c85693f3543552d08e51c504be88d1bc3293528a2926dd051214c428c5f4f40fe658869aa4241fca30be146998bd0a329c349412424f527)
(br 55
(k 8 24 0x9c92b15b24e4d48489ba425149689083e4784f15e59c2f43b88109e55ccb1571fcc986715f26a21c3a9492ee59ca092d5ac28aada3615e8685289090a3549a9551214b4a2993142444b3a9e0ad085354848a11824ad5f236272c78a4a622f45495915717a46c9594711e8892d026c8f63d0d0a90a955d210af0eea08a489d25a2b46595526a514438a08871962c521222a7aa226e11e2bd271021fc1b54f14f484a088897a2aa548a48a94b4a2a7a20a29e6594d0e22844989690513a4d4d5105234a28869472364dd9b08d2b43551110526c415090a29aa4085150d62413c579670d629c4d9375dd7f0d50d5434bf8869962845388695e2745694512142533)
(k 8 28 0x308830750a31411522d4a68a52a65dd2133e8d92b26aa79590cb59c2f8ba9494fc3129fa0a2a24855f09f895a0a30a7215211b43413c9d2424155117a1743888e1493222f45c9672b29f9216cc58428c4fd0533e2d4a2a3627eac89fa7257d470a790546c548a311a50428d6b13f5845554d0ce4b49a9594f42f45487f17217cb095929a51c829394c40b54f44891e294388852b22e4ad8a30a7a8ebb88d2a28882c5210b94c4b390511e57cad0b90a89120f23b86517a1748f06513f28d7d0791d44186a8a319c4143328684725a424a317a2942f1422a2b386a9091fc4e40f2869351064e48f2c428c28d0d4cc4385155f0da53cbf94d2824cc589352624b4ad056aae4cc4cd394844145894f2bc21a5197f0e223cbb8af2a61a4439212662f8238305391843f93515e5045e93129e4b454a7a146087146ab91e1023f84797a2665c85189128428c5f14a0da414af44493))))
(br 147
(k 1 0 0x0)
(br 163
(br 73
(k 8 30 0xa88b6988aca5a5e4439410b94145bd0913a22244d0d26a1514b49890930656482898a2616944d3d63c4449112d2223f85442f88512e5343e8712ce2858f2222443f85914a1dc4e8b90c622c96a722aeaf88892d5fc4e48895953ca28bf90d2c250cc799f20a504a295f0be5bc6aa6e2ae4345088117228c5647f27e0fe9e90526e5144ea56286474146a186d1224dcae94521a4fc4e9aa4d43c94927253c9892d2b2102434a79530de1466a9431368884dafe998a8850c2848f2a51d03fa2295847a8a081474428410ba25c849332566089e8a6a0a9f85c9394d41fd2d162274ad)
(k 8 24 0x5148693707517a22d1102e0fc2589caa62229f88519b17c2924f53f256b59a70b514f504488a511d2c42f9350a327e8898346c236a4a0a1464353111d17546c9f88ea6260c53cc19414ac4743f1622368295a2364355709fa5a46c8e9960a29522c43a85f09e5ac9f90d13d66c3e9b325a8d93117517d2c484a864dcac8518d4a7a2e45695144427e4e937262244888b94148f0a186aa7a5ec4752b14a4dc4b51126a4c4354b12b260c65a9e4146f060cd527a5652b20a4dc4e94519623c9cabe06d4144453526220c55d1d1831bcd789a9964dcaf89f94642513))
(k 7 21 0xba0baa6e25c86a422e49893f1420331d53d0aa12123d1312155c2b4a54444dc8d1620a8a6e11eaba4227e96a822222a215d2141420a11e9e93555caa90d28a15a30496aca1c41fcaba6656cb5a3a0fe27a8e9452a2274848ac9054fcd5))))))
(br 88
(br 130
(br 92
(k 1 1 0x9f)
(k 8 23 0x3368d98627c8b8932de54ca395709934c21c8b81fca330c45c9f27414e6989313f28c731471868684f8e206194624c348991dc4a89f23c4484ec494840da1bcbc9861464e8990d2568909390de2944989f2a651c9dad22724b8d51232ae1d448d671412d28d84927624e898574b09431aa6153921a46c90848d0d2420545794313d46c4f5811215a498824d234e424c9f226bcaa2093a7212caba7a50cbf94f13e5a44f51b23a434b79216844749b8aba462446a89b8d235a9389cb0a12acc95d236434249212de56d7d0a0a1a24c8992b2d227cc291d12a4c84790d06f46d6511d24e1d4c087901d5eca09312d22d29d8990928b828c93336614a18892de53c4f917139504a8847a3a2ba4e5691694ac1368ba362461b50d13721a5bc27c91af245cb4a62a380fd3f0950b224c8f1232c24ad5f15e2462828b9611bc228a6a1a0ee4fc378af22e988ae9515bc24c9f1315a4134dca422ba54565624c1))
(br 134
(k 8 25 0x27660860a8227696896ab2182988608ca2baa68a4a6a41c2921472648992d25646c618934d446caf29a4e8439aa06a548ab86f2f4224ab8685231b43098214e26c4b8d3126182bd88713e2bc3f8c31940fa6a89da5a3c848ca914e0de4d89711a51c4387515e30c4b49312d15e6d94d1a629a5e922054a4646c16c6d25627c489822644ad7b15e44c9a89d255510608ab9790fa27c2a46d2f66a87f15e34cb294913221c61875172535514742543297908a1e45c8a31b6564a088d86a535211491525349894a28235432c4ac609aaa895d2922929683fa46196578a50c141c5fc8e95f1464ed2109925a6d86089714e182b78a50c14fd5709d2e533)
(br 159
(k 1 0 0x0)
(br 144
(k 8 24 0x11d1794f49323648c3058913a1525a84915a17a0754f42e91708f474c114932c51891a361525aaea26e2ae5a91724616a839411966d89bab226e41c4e8ba95146ca18b52769a85257516a664ac97f15a5bd2d0e213a2d43c9591b64d54d1671262d53909e9373046585bd572625257513757455d4d2b21c456865985286534aba720a492a2a4a0a7a534328a48ea13ac2891af22a29a8712b283afa24e55c5389b12e24c568b51821829b91d27699828d431432e62b49888718629c47a6a15e8d8519432364b92b051a6a4ec96b0a20e3282eade1266997209d045d231bca19412a62b4a689d0af36c5188713127d3d32c5052d12e236698750b927a9a93b0fe2d4a5)
(br 92
(k 4 11 0x6a83686a8650c225c4caa24cc3888d9a645d2d)
(br 153
(k 5 20 0x18237816aa78c1354ad9730564c4a195f2de64c568609461c46592727c6d8af)
(k 8 29 0x5841b49c9aa123354b3a9207d355a52a6272388993049a86508926a08f2729a94112a53c5b29219646d7911b594236b49a52ca0c8d31674b4439521b60b66095712e54c918c314634c368e625a3f8304cb2bc16c17ab084934a54c38965304968c30fe34c8d8f21aa11e45c5d2de1992924f86d15209f1e4bd0a92922a87f2360e29688b89f18c698478590ca1429c98608f30c9d9612ea1e4418d312a3045d51c46c6a861ac2524af8bd1a69a823d1718250c45c9f1aa398af13518655c5184f9aa26430c8716753429d3b1ec27ab08d525a524a78af48c6d96a2ea2544397934a65448ca393922e5a9490b51825488d85aa723285a8c34d496a6204927c35432a4f92d262064bea8e4e42c86a92a264a496530449ccb024cc10bd5f09d9823d8608e61fc5791b0c125a2f423c8d8b6918609b60bd35451a9a0d52a4870c112a4d4c303f8af32c618c154c46c46cc134d51)))))))
(br 90
(k 8 39 0x2a64dc13123cb5832a2e21cb48db1e4a482546da7a9c847aae888851461a6569451172464e84f93724641c8996525646c9394f28a5acafa121469a836d43222214b29532ae48c838991025c8204c111e28cab93910e48cb38db1724451d0db14e3f827a8e82a69e9612d29893526e2e48e9670822551129c4745d2561dc2987105393e569132ae0ca918971092224d81e4c10c20cc2583f2d655c2e87114a2e48987512e48c438be13d2924e4a98ad25648cb3a229f829cc14cc21ca32be53c21c4449f24e44c9994d21212c2b9571fc2f4db13241c8da8e35411e9c93b1aa284b589928e4d4c3)
(br 83
(br 158
(k 8 28 0xaf0f29084098622e4849a88b10251c9688713530c9d0a295ecf856b5e1bc4453f082a464b49095307e17c3f9171261bc5292215e4b861a121864844693124e45c2b8618de21c3c8a51162bc4e9a61092b445c6d9232b25ecb096928a9b97a13f48ca193b25a45c4c451969292b793325649c27654cb38baa2eb79234844850906189dade4a83d8ea2049f8992f64ccb489daae504b285e58141448d590af0f45949fa9a13b4849c95927e9385792b4245955d0630ca96a6e1021bc8493a0c345ca98c4a462bc459652ae4ccba94925a4c45eac2608286848a987516f45d212562229f888aca5842450530434c4e49b96f4849d2661fca293e137484a092726a48ca393f1212724d49195e54834d0906585528e5a45146b21219cbd1322bca922215e5187905bd3b23c54cc308f67c82893902049ade479432665f42b99f6dcb392322e17a13e16c755844c8af3051d)
(k 8 28 0x9182ea9193b3051127269c90854c4dcdb172888a32aa5844696528a4e4a189096150413f48c9c92627437a124d49d95e1b629291aae1b63f860a3a2de93836d272224dc9f08ea122a48284a8b91b61bc4f90a45c23d430a9212514891220f22a48b90532c4d820425465474829920c32b49d0319965e888a1a0b4a0a5eca096126e1945b16945c4149109212a99927093a0a848bfa4626e968918912ae86865ace13329a8e882a2e55c84a9610212a619460829464b48909d26c5682d8ca20a4882550d4cc4b4cb2ae9f982a3809d59cc194b20a16c459a72d60ac209821825c8bd15a6849994314327c55d1d10921a3f93728aa39212722bd2b))
(br 153
(br 145
(k 7 32 0x17528c5692d2a62f49894526a294bf90724218728d110fc9c91d04aa0e4fc488a52622b49693922217a848c923a14c484649525645b4572c24f4518c08da2a69a89ca8a2424e95e2c25c85e8be14612a23a5195a41c4e89127a5047f24c126608a311d2e42f84f35465832c32d092bcdb)
(br 157
(k 7 21 0x4354d0afa2244c328a123a2b44749a9652aa5c8b093a23a548608be16117a869654fc9316d222484a092d14a1f945017d1d2e454c9d4e44749093514a444279390932e45eaae2ba4fc8986328e2b4ab84f0be27c9e93514a594aa86f1d427c1f8a793f10d224a09460be3384f97a4f44fd5709f20c2a4ad13613cd51212721e4528d52c293907)
(br 73
(br 78
(k 5 17 0x55c9a89aa724f455d090b9294b0857a9a26a8393f0f210927d13089a1aa38899320a398286a562ca988d5)
(k 8 31 0x1470f2484af89503928c57a3a1472e53104752150d2d2b20b91aa4f51d54c4893706da424f4a29312a6a08670bd4341aa8eaae1924c89b9575349f85c8868a89720e49e83395327e26e4c49e91d0ea2994311a5e9350b9594af28e55c408d54442225345e94351c5789ba424e49ea561412bc6494727e1bc2b8d541c48451c5494617c4b8db1221bc25cbd0ee4f5130d51cb47427a8888894d51c6d889aea14351cba8a3a1a2141f983147172bf85c9b621abb8c90e64f51d0a097f224418d492a21a6d8ad2b25245c9312b64f439937272aa8be9771b635436d4f69c4dd2d13714350521011c5b06e5bc5e93d26e4ad4f1374859327c5449b09f0971aa298951225bc4d9410e6a98594cb895444aa9410952725d5212bc2bc6715341c5355701dd0d1aa19ca18889128993d2a62fe44d2d1114ac83a7e29e17536d371aa51c569071bcc1))
(k 6 20 0xb789c8afa8259c2a55326e2bea18a6aee26a3a88148436d6127e242ab890a5626a969311271b6868bf94141c6a86a92d28641d47))))
(k 8 37 0x524a68624af584849574141451465796b0a211a308692ae82a7254c418971162544089f109096a089c89f2921e52127e20a212534909232925d4379b6594b595322e6089090e21227c9312744c3051b1234ac09528c3484a8fe1d44c8a7a9228a9f89f89e1bd2306f1b684828d0527c50513155204a991730c4e48b94b0c154ca196f2da4ac9f91b2ae5053104f887484a909b861a2641ca994910946c9193130454a8e20a2643a849262304468871261e4a488b9022a4d30918f609310e828db1022b49887f2de519530de44ca391720e5d4698a90a9504a11232429d832d512425d43493f26255c27ca94d455484a5a22e27c548570a22349a94d0f22ea4492d2361d44c94a2461466189f0de45cd5))))))))
(br 131
(br 113
(br 106
(k 2 2 0x8f8bd)
(br 141
(k 3 3 0x13621c47517)
(br 154
(k 5 17 0x13931450cdb10e54423a50caa98a23c67d1f27a9793727e15e99862a4e23a9d8830a351c548ad)
(k 8 42 0xa288114a524438911a624c2f53d0a351c5c9332b25749f9372820f23142d61bcad94b266aa8ad23a5145b427c2344495d06f66c348ac8ceaa8a28e21348e97a65c258378f2306d088f06f21c214ad4bc9c95e1464e4b111d544474b92c608f4bcd311617a156b596a0933149705692628d7d1029089cabe15a2ad2713928e5acac88526627223a5aa5e4dcae9413442d49f9371224cc528ad24e1ec5194711f34443a120bb89f0de60caf474c795102795e27d090bd26cab8514bd24424c97292204529592ba18c5145a93915a574848971021a2424a32b263cab0b51ec28c5ea7a28a5c94126e4cd3b13f12127a16a8e93e3444188f25e2b45c94112221cdb069a5e4ec99890946524a888b28225c9e8ab27e49c6d8912124e4a71210a725e5a8b945c2d64f44888f0ce9088714e4245193b1393445694722e5049d09797109992f31a135591262d55513a5449c8b11022b49e8db484a9))))
(br 109
(br 132
(k 8 40 0x9e829a8e97a4ec0b8312a619454a5e2442f57f2e258ca889914a554474d308f334534c92721fc4e8ab196538c112f444af8a1a4253c25e4e8a521a3249093e25e2aa306c08952e26643984d14a54c9f29614f2a250c9e9562f51d0ab29c4bd21032a3aa28cc89551c51490a1a1214bccd11d24e4856f31425e9c97d2a62a4ad94511e1fd3f069a3a15693a8223a09f314a293953c9f95f2de34c5494111e24228c5a93f29c9304792129c870bb88f2de71cad8cd21a59caa9630a95049da8e67caf94f182918338d323a05b4745e89130c24e538d32d42d4770a927429c7f1a20852a4c90ab152658a08aa9924f84f98a27e2f462cab3051f)
(br 134
(k 7 24 0x47858d4f334b79430be574499450fe2466297f2d226a4b81bc51a3a324aaa4e26aaf8315512921e4b495d27c48cc10b150429c9b9654445449187f11e294ae9272aa524a694123a51521033a8a53c4b96918a52c325272224852f0a321c1ecd3)
(br 136
(k 8 32 0x27cb0aaa2d615a0fd9729658cab84f17a4d53d0b94744bcb50a1aa2b789ea462765acb19672ae48c2b56f23a3789d9672960aa94627c3598aa88be67c5557f0c557c0a329d2f33e57c7715f27a4984dca760c0931469e89f4849192f53c17253cccb1e67cc58772c25fcab94b14f27a57d372de48d5b04e93916a9795d2ae53caf9630f256d650c54fc2d4908d112656c918fe050986448650ea1244a8691562f44c95912f142564248650fe474558994e48f0c329e4fc870b516153c3787325e5a4af95d2de1fc4388f1728b89a84ea426986291d2ca2d4419692fe274608791922b4cd)
(br 144
(br 67
(k 5 21 0x5d4688cb19a3244594d0892ac3353713e564a9866aa204693a8fa821863c8a32c629e335230b52e46991d)
(k 8 29 0x3a91d08f18657d3529a624ac94916a0794dc9f1922469c94b0b126aa189a9374bc29ca511d24ccc885151029ca34bc9a8c94dc9e88b0fe15127cab10254cb184f58b2de8e8b515b4e46698a2de26a2b5232ba53448d3912e67cbf8c92b2be85d4608b51524f88311d23ca48ad2725c84dd511564f4418cd1a22f45688f11d2a45c8b789d26a4bcb51a6a2853d3d0cb5546086514e5bc429455041821524e9894f43c963192564a493933250c9a99f2be13abe8771025145a87f1a65fc978b945c27c498bd29a504538274c30ad2a4539492b2534514912aa2ae378830931fc3b8d117a2d4589a613e6284f99605f23cab0479866682d45f33e2b4458d313a12d7f0b915669c4095f29e2d456d452925bd2715526a9e89c8832be56c1b84b0e653c6585899a8b82b53519a64815aaa98627cc59272722e45a8c53051f))
(k 8 25 0x4891e5245c848a7211e5494d12a34c4ec4e4224cd1626186710a2a4214bd0b626a2f4a4a8a102bf8669390d25687f19632409e28cb79490bea386990a10c458bd0fe324b90c92aca70d319a30c398b912653cb50b127c254a48b18e62ac549821573049c87905456113e5c94e172ad855a7a0ce4883c8ca16a408a2ade334c50b789f1564a96126a2e4429450fe67d4102a8d3086a388b26a2aca292716a1bc3f90e15217a34c9c8c329c3689f1922c43a85489f3043044f956314152538fe0c334c2e4a91e43049c8ee0c14e46996a2824e4870c313934c10a698930ea2c4b912213e658ab0c334427cc929a192438c554430ca8889152156648b518211e588c53351f)))))
(br 105
(br 134
(k 2 3 0x1262e51d)
(br 132
(k 8 30 0x9789782ea60aa69e8478f61dcaf8498e667cbb96324e4ac9ca3e444688cd1361452728f8a2912574b29572ce5541225142d87329c3688fa8211e5ea7a23ead85692f28a908a3ac235427a568851325951b2564dc29d2713623a8898608f4bc112979832ee6185eab663c9393719a474b59112bc03a91d47c9592f2d6514338812b43c84a90a23ea384512f19429ccd13625cb093730c30d111aa2a468aa207523a484c321c29ccb12f15e014e53d5331e49a7a4ac579770f660c6a8cd25e8ea3e46c9396a12629c7f)
(br 136
(k 6 15 0xc08204b49862de4bd1712f2d43f86097222ca71172bc2e42053d474af84f45aa5e4fc9b830c4ea8e3187b1121fc4995f23c2da8b8934844755b)
(br 147
(k 6 19 0x12f1570c116130c9598b1622bc5c97f29c3d95b0c353c5455f4744d49d2ee2245dc4e84eb0658c8d8d52de8f8a5)
(br 142
(k 8 21 0x25d4f28a23c14e5c94514b23d2f0b122d471515bc18f23d2f2be46ca7917334264af0f60a5a8e438a39861521fd1b06a96a32c6195309730466a2e0c351d390a88de4e4a488b5153d11b1aa514a185f0c323c2bd172961ecaf87f5f430c5a8c12042bc2e4438af2961cc3053d1aa9788b4ac15e46cafa7a4bc479454842be53c9086b1aa204a28cd30d5b1471aa46ca28478c32bc2c551152344484b910a14e60858a562f4930479262a2979752fa2bc959350a7284688b51174e415c7f17d32c5e84097214e24d4b0b91522d4b10bd18645c9592f0c12c4d507f14726a2c5493351f)
(k 8 22 0x23c499352b60722bc4bc9a91e1b4abaa662c1353909ca8a328b11351892fa9c86f2ee3049d0930ad292979020f62fa6187f16a2c460ae215730d1b1350a596d45d392b616aa985dd535fcac8a0b1a644a49722aa26a5149c926272be86716d2ee9795953424c29a619394d55f0c309c95e0ad54d1f13a1bca495717163ca0a2e12e3f8608812d613a578c327215c3f86f11763cb4aaa2924795f14f2a65b5350c35353d13929a2d44986711e2f49a90e25e25e554c315527a9a897afe5655111758c1265ad4127a57d2b))))))
(br 97
(br 132
(br 98
(k 8 25 0x4445595728e24c51c8885f09e4fc572b6519531aa0712544993a6645555d09f51457ca2a1a1454bd21121222368668519452de51d2f13624ca1085146264b50572f41464f89d2a651c8e851a5e4b91b13d47c5bd2309e95625ea29211214dc5553f2ba1564bc488a749c9185589da3a2fe9b810cab19c474750a324264836a721e4256908c92764e48e892245511512468683996f2764348f89191d5155b13f23e4f4888b79452a648c9f91f19aaa891a1a4e8ad9532a25943395d2fe5dc8f8c926e4fc4753946caf)
(br 143
(k 8 29 0x514b38c1194a38488ea55421c9d04ad592e22b48e93d2d6614649392bc2bd691455d45958714513d2f14512215c4086e15e1e4a70aa14e2366885705695e1c49319228a5e8a11022ac15ea08614af4bc408c928e4e92a04a92f5144791b2bc112a29552c64e4649470eaac83b8f227485060ab224cc289914229c4e92e0ac94d14e9795e324275392aa1543a8810da51c2bd1d1242d81b51d3343344754713a5549194927e4e4a2aae0af0c12a25bd5517d5145558f09d29c4b9592e23254119a9086092b1565c48d9632d23349393f1234e4979212d42d4d5)
(k 8 27 0xad01d4954ac9796127258c17881244519530b655c4b85728a51c51c919572de25e2d94d30a28e49ccd13b5948680ed4725e544558a39635bd1d14721a3241d4249824881e56f5fc4bc4bd47274554668a34ac28caf091946a294e1462bc930932d428d1b06f05bd41274368bd23a579454844acaa82d6979474aca99690ea4dca29632369ea7e242af858449c5797b2c254c9c93f25e1949d28e25c1d4672b29e89eaea256254a99852b212442951594a2890a3a4346a93e047a8e23651c9d4f46a9592be4fc4ed272fe48d5b)))
(br 134
(k 8 21 0x544514a312b33427c631375bc4b8c091135ab296b09f2229f975053a565149d16f06f28a5d4c519a23c4b9672c6a38ac89d09f2444b97524c17551d6f48c5444aa36246438ac8cd0578da1643184c8c513a524a399a4fd3533e1493358d12323a25c57aea254b112b0a288919251a8e5248daba1912b213a91a8a5c4c19792aa2e4649492222569a94112e47493a5e0af48c18d1111e554a092f4842de28e9194e46c9396915e2144f8aea5e162ad8d50da484c1)
(br 136
(k 8 27 0x4d4a31aa554b18c112f27a13d544ae92a25eb485455552463d651512ba4289f8ae2d2ba85bca32fe918165470ce6685bca3534256489471945449fa6a32ead8518aba8e56d3909106691ea3a2e11226a47a42538908d522e58c91844982a781e48f2d4139554ba8b52ca4e828c5693a2642c8ab2c2958bd2b219c9a8772bc27a4ec8f0ca5f4959390cd584558b90cd4d43357f15e4851d09ea5e284b395b2c25f4146539694dca69352ba484a78af1263545a92e15515b5ec2b64ea421225a8a329e61428d3512b14945c9309d2646a95923a9e93e2b62d41475452f2b258c8b85193d4e49095b27c2ee9b97d2b6584a715924229d4d2461472ac218d54741bcacade15122421427d210b2124b78a88ee2f55506113ac08b58da2de1b84eaca2569f8ad8d21565a84f53f042214224371942ac9d8a11222de6143693b2c2285515a4485592bc27ea691713a14e9a91d29e48436881334c5)
(br 144
(br 143
(k 8 24 0x112aaa822c4498565413042b53515527413aa98f209154c60a9226a5a9391772e216a9794914e57c4d4ad5145042d5395f426a524a7aa62924e9a71355f42b9273164e4750a0ade314c587912f514ab95f16a958ac8933166143e8792de29c3a85726a254c914916a40856ca892b18255c93aaa25e568b51626685bd5531a6249594928a4e53d12f27a66cb98690f257cab94f13e102488c5162112568c912f3345a8c1a722ae9a95b45c13a1e4609532924acb52e42e29a8c51414f44e8971724e4a496718255caf92b19a8d963)
(k 8 26 0x15526e0ce89598a1cc8912b1e4af0ab2b224d4f04a8f254c2c4cd29c254871a22b5510d20aa956519920773145710210e5c8b5048caf63d390a357c2a29b8b91021c4b595327245cb18af27c0ea8e98912e564b196d25e5348f09ba6a192192579632f2a889722e3344388f15a1d4a08b5274a48b49822a652412b2551d22e5889c92222e4e80af5d5390c64a9952f22ac5e87218212ab59122d6a682c51d13e518cd08f15a27ca6824d3913ebe96a14e3c89c96955429d450c122e40845caf11228c6698a03a91d0b2544950da478790af32c4d9791565bc4495509d2b4408bd1390ea5bcc5179096cb82d56d35e2048b8672de2f444891256654aa9822566686694e918d88a7127274be94d4d53d))
(br 98
(k 5 14 0xa285399a19a4c8c913e33260d392c62723283b9632d2214b78952d4272578a346c5e85a90235418cb9)
(k 8 26 0x26a29c3346155f27a224b796528c31e1c4b11026084bc51957304971571942e45b0b91b4162a891b2445a4669412722ac43866a6a2445ca9e2922649c8389490ae4bc4c89b12e588a30f24a8488539824982493e1532542486d12346c228650c12ac245350a32a26695e0c15443052f24e2bc48c9eade182a08669535d43044a9022a2be9391728f88f82b45ea7a5049589b5bc304ab11f5d4224490bd28c01a9462a93527a334a72a6a3aaa3026a82d2978d52aa8f95b27612295857a821569c96108128c85045c292534b1abea393b16963cb796525e03f584a489e2a68f84885622e4b89c94647823c7b29e1f44f47125e5ac6096f0ee4a824d3d2de46cb08e61492de4d48b84a92611e3c8bd4f4af2c4aa88117227cb502895e102142335512925388f92e24c5c8538a34e44e5671752ce5a91b0af50545))))))
(br 132
(k 8 33 0x2549d4849f85710243429d370266aa95d28a90895504b290d0ad49cab88fa7e4dcab1373149c83043f9733365944f86b3064e4ab9212ad1d0f223a6688eaee28c2e259cb09370e6504428a715a5798f2da2049c9652d615a9e88f9921d42728f9452ca3251d1332d693847d1d304ae890a1a14e51866d3d4441568e8c128a4843a9372de574574c91aa434c511d06f47c6299a9782aaa987312f514ab96347c9c95b27e204b08d526e25e9385721a12227c4b9451928e897a2228c334a717a4389ea3619a28a2b23d852a1a29a6496d07b5548e84eaba5791b1aa2045e85398213a2443f83698a0ac2bc3711f20c2088e99a2b4338c12ac514630ae0c514e579461752bc9c90e9182428f9524bc5193f0a3314a68608c5444554cd23648d5f)
(br 134
(k 7 21 0x47428d2114a4d4a291b19a5bc9f9270c148caf8539471fc544750b18a52c48e8c92bc07648c458ab13e2a25891d2bcb595f1ec4bc970b1a8e5e80f69186f2bcb58484c94bc42891ac61a4b487523a3045649915951c28e9784b0ce58c409210a71eccd31427429cc923a1925585292727cb18632d6246a395f27e2664b91b2a42a249c9f97514746cb117a48487)
(br 136
(k 8 28 0xc69691210a12545289929215c3182ad6d29ca384698222c51d350c1564b1a7a13a25e304ab07e5dc4585728e1bc9b85399a9982a69e93a2acb29852b25349a93f0908a714a5dcac9376c53311625c3e96109d28e4e4b49352c28b93e09508712a9e86f2bc2b9471163052302a94912a20c558451161b4329332466096514a4d481063156554b798d192604bb8a728e5844bcc128c5e8a3a3a0999565794d27e4d4304a312125c535992fa0309565793f54c458519351531824e4229650da5dcb586927e29ca688b2fa51c4c89527c3193a14d2ac730909568e96111d3344e44f52113251c458cd2c28b84e902628d5)
(br 144
(br 143
(k 8 30 0x4e9563243387902a55309f62d2f28213e8b88d0a911219c8b85d25c1c5890489561c57109d4e42346495a5784e44e9563985286b18c2b8578a8a8a56c3c97d1bc26aa98a98da254c50554b5a5e5597d15a2756f17a2922a49c9621412bc398bd29a15c3191628a27c9385793a5382acad334324558504648550c65349e93a1e4458570e649c54d355543257108b4e44e4b117a29c87056a6a1c4a691711621c810335552ac4098b1624e4939820a52a4a98c52aa4bcbe94d19a5bc39abe58c3051b)
(br 67
(k 6 22 0x9c8a711222c6684896b12a5891d09d2a222cb48b12b41747310217c3785709d1fc63cab2be15e2ac5894615e33a7a564648bd)
(k 8 25 0x9a8ad23a054535194af2c622c3247319a19c8e98a504408555373048d8224a6923312a896328a19c418ad0d25049d1234e4a48978b78bf89f0c55bc448b126a13ea8a5e5f4338a726e5588b04f9512fa5a41d95924625e151574512ac3294914e4dc59d411625787d54c0912acaf13e22c6f12315e66a660558c10f21bc4e9373153317a1fc5396b2c656ccd9411062b48e86725c2bc27c558c5182bc8ad12e334224a3153474dc88ea922461bd392d29e89b820cb127218c4e49f0ae29c408bd0af304295494f497a2e2aa48c588650c629ca483f0de1cca588109d4dcb791b2d645ca28569450ad27445c9f08346c15e8b92e27255856a6a9e88d8579565151d0ab2aa1ac1f83319a29cac873123524b386516f2043186f34e4dc8e9454bca913522e31418760d4f07f49ca328a65d5f)))
(k 7 24 0x2a627a2924e45113e0943e8544ab2a48b9625544bd45091a361fc4b89f56c3048110a10e27d471aa29612f48c5ea8a58c6a8c91494d425c3994d10e0e65785784b8af0ce124568d12461789514e5346695615264854c6a9522887d5442a466a4e15a19a559020ad15ea298b2ca1d48ba7215660a3e10e2aca39651a25544a8570e64bca2881182214a30990c14e43288926a2f43348112346c4e517192354c5)))))))))
(br 139
(br 83
(br 113
(k 5 17 0x2d49693712651ca093d2c60834bca91a6184458b912e1fc4889d)
(br 128
(br 101
(k 8 21 0x1124f455c448aba46314a1aba15a3284eae219a88815ebe91f25e4ea720db274a99112ca5a42752f5841945917a27a654be8cd2ca5b4208ad28224e329520b10c32749e9591a6b0a6a27a57481098aa68e85792f0c2214b385710208c398488a149c49ca905d17c458be89147421c5d95327e8f84e53d2b26982152f3344f53113d26a1529784c9221b64285da721925689c97d1cc4d4d31860ca4bc47a3a27e2ce57a3e29266856a62128b488712f274274cd09d50449c5d8b64c4143274af2a69c84384608a2f8578e65642bcc506da726183989d11e598548ac97622cc912545)
(k 7 24 0x4fcc92a4254cd2a64744488512249c4c8b113e2f407b3342d9b64d49f9610892b41ac2b8a50c623c3d93220423d530cd26c418970ad2ec4288e9552f52f0124af23c3d8a112618c2c8570e654c5893f13e22c528851529c8478bd2cc628328ad1422c4549692ba2145d8cd1026989c89f0f62bc598c517a5a85d84a9861b6aa8668e6262648810cd2d45e8619662b24dc4c9a608f26e5aad226e34c5d92f0f29a86293558511))
(br 130
(k 8 27 0x56ca188727a6593e4fd4513f334888b792220427c9e96923a176a99652b624c3d8cb30413e5d93f4dc5149c95313e4dc7317216622c4a96914a2848893f15a4f44b85f0e62a42ecc12762e48f14736c05da469e91d26a5244c8771362145693719a489450f632cbf9861861a66596219a244c50bb11134c7f0cf986514458b32ba5ec0c4c12de5d4b48851523346496b2862ec30cd311d32c588b92bc2ec16ccb0bb27427cc111e276889350bb2043f8b919213b4f4609865d4428cd4bc27c6d8ad186908484c106695a19260a5e214514910912bc324b30ee5ac4384493727a30421d450c65d8698fe36c5fc658a0982618618698b9305730d34fd1f)
(br 136
(k 8 27 0x18621c9893511e2749c8b512a32cb394b19a5cc978adac217c9d8730ca19a4d85d96634c17621c574cd0876345c89d96a969350cb2542d56151c20c458909662f44d87f2962549c92f0f624c1ecc31a62d4af12f27e6d8a395531a2243d89f1a62b46349909f0e66088118d6049a94b05292296832d790c15659f14b52412a48afa1495bcc4957484524bcac20d25a86589d1860fe478b3292484d798f17636c6296d4e425a658b898259c33896ade2b22a8cf99a5d43d89c9554845a84ca5e2aa67c97a76242569474dd3d)
(br 144
(k 8 31 0x3d86f272b59352824dcaf32c23d5716f2cc648b517a27a608a490a0af4f5bf1391762785bccb2c410a4e4c130c1965798a1961d45f09ca96196a993510649c9d99310255d9f16f05ad3d32cbb27c27d7f0fe4bc0d491e1cc4187b2252f0ce5fcb18489b64e4be86186da5e1865d95b26a58cb595a1825989ca7a2723242a4ad16b2ce4bcaf13e30a608bb04f15355c5790e658619395cd1f065a72204548793024c4a49592ee3045f53d1595fc15aa291264c32cab8c131a474bb8812fe2258b0ad58c4e4b132e26c9388f9765cc9d8514aba3e2c44f87f15e29443893272a984fad669830c30d2f0ad5fc52a3e1864791d18a23eb58978ce2bc2b4db0f623e428b116665cc289b2e40a90de2d45e967176cf9352ae5a46d98f4f46085d91e3146bd991622e49b862afe4bd43)
(k 8 21 0x55cd30de27a4082e8599026087b15e27a47847cb51162bcb38ca1864d4cd17a3245145848f2964e430cd310e58c6494136c2d6698db2c43041824798636d470a592f34cb90952a616d5b0c113e2f4649632fe1ecab8852b623d430810b523ca492d10a5bc4bd1f2b611e6684f92f304648979725d8c515725e5d496897ad228abe86081552f1825b4234af2a4589530a95945d47510a56cbf85798a4b5611411454bd1f08123e98827a17c65514508c925a54c2b89e8e630462a7228628ab5957334cb))))))
(br 87
(br 128
(br 141
(k 8 23 0x29219a16f4f44e8da1dc4c91d30c4e46693d2d23c83690a222458669a2294474c50a51ac0ea6199214a11a378c918a4444c8b50f69785286d09c9412621643597115b3444594a0cd45097a8264864a3a30c4c5110cd48ccb0791225745a96224624c4c9452825bcdb9630199223f898a3a4a8bd0a29961cc3f8bd11e0d64294b19a2543d8b310e5481954502f2d42283d91d1d42f26695a29e6589c90a196438358cd08921c2d49907b2c56b0cd13a30c2724c4932b495181444d3)
(br 78
(k 8 27 0x9a99630626a619222544d4bb1662945f4d113534c8f848a6e315391123244d54915d4c42b47f19a2aa2658d10a2c21b52f07f2a42a56f01acb0a5e9a96b2625f45494314b23e53caa834a7e1dc3252713e0874d44c89f0ca9793132c2629783ca7246832461a8268897a7a196584648d111a27c9e86f126ca84c8712944bc9502298659864825334628478ad14a22464d350de24c294a91925d814a334c28994bc9c88d2ea5744a89332a2ed412141864c8b399669819a6d89514220c4d8c51662b52f1fd450990b315a4bc4a9865a84d5390b5186a489a93e29659931069254688c504f324244bb0db27a294a18c9296c686da5e33511)
(br 155
(k 7 25 0x918d34e4aca7a56cb78bb2824fc2b29c9435949896310a3340d658cc315a4bc2b4db1122a44284c48f3345654327e1bc5284e57d3425642b97616a2b5350a90ae1e4498b3176648c55143443449919a2a4428c918a2f4a18d317659d550488919869c9312b658cb788911a36c508a515a3245e8c527e2ec4299926a5a466a2216a5155d)
(k 8 27 0x11d1162ec698c519412459c9c8a5122358bb07915a4389393d26a4c4baafa2ce23e979923142b84b8990ae114458a913e234564bb0653246295d14a1e49f9312141c464899224224a132c4a8568932d42542647926a314508b50cb1ec6498606532c194a507324c648c316a1fc628bb0ae668658792cc0db24e30cb18574e49ea8a3345893b046a8a2b44a96f13d33436ca91629789c92f19a528932460db2a4568bb13648cac8b11269881b55ad2f5151d0ad11252436ca91629a80bccb1623355d06693d2b2a299926a2342195d08d2ecbe89507b2b43a8a29262c417665a72a1814a688a112a2b54512628a284c31624c8ac8619b61d4be9611664d45295d24624c4c8fe15a56415c49ac256cb796a2c25e91e13f132988a517a4d511))))
(br 130
(k 8 31 0xda444a4865844432cb28da5ac528b59a61bd3909f5e457427c488d34e444ae230630c528712aa6244e4d32923a83595214a418489112f626c41943152498a2ade28630cad18d2c49d2b214ab484998215a306658584791120c4bc8492f66084509c8da2956929215a14a2b4b6996a284e9a64d45a4528932a65046086593e244478872a4bb027c950ae8730de19d3913e5989b1062b4248489122724c8771624e88b1422ec548fe0c35a4d10658bb24e9c8489825548e9890fe224ac9493153d10a3349089a8124cb169324d08b4a6a2926189b8d0a8a5dcb48bb484294732e6322a988f14f26a4f44cad69784c97225e609592c64fd1f032c9889ca8a2949f95535e624448889225249d28234c3fa7a50c689692c6474648b9182484db)
(br 136
(k 8 32 0x19a3a92102346d0fe2447509e982aa86082b97a4e4978c3484b289099a4785994a2b627a32c648bd10a224a50334a54f497a428d85a4755845ec33521192584979394d41762aa1149a8b884ec8f554ca89caeabc88d30c2958d0d11242943a8f60c34e5a903126a11259c9ca426246884f8da2aa6189092a5944e42ed21312ba8b787214ac685b5211244848d2b631a989960a54e52d4f4cc81fc90a7aa48c69323242eccd27415d4c4a79ab4e4b5090821a724fdab089234a192d19a32815cbb09106548456c908d62f43f8931369b87b10a5944a85c4a492227c5d8852aa594c31595842b64dc4a8b312630c8d9772862149d9354849686925e4e88d99231a6688d96a6289c86996a32cb787f2b6224669491cc4d4ae92d3022ccc687b10e67cb394b16a4e4b90d39962726193f15f244ad94915f634604d32c2574b7890912334db)
(br 109
(k 7 27 0x27251443a3e186272262186304234891d4be981126aa8a7a5a4f4a28618c117d1f08f8ea5885699a22c5acc927658c8ea4214927221d1f5940a29554e55f484b799324615f5f4ac99712a4d49696f4f417d4f49893525e475211624fc968c95ac2b8752ca6582b521112ad84e49d50cb0899)
(br 144
(br 92
(k 5 21 0xa288508a48cac96f26a234648c50ce5d8c117a27c1a64988718a9c87b0ae2d45892f)
(br 143
(k 7 25 0x15a53ca5859dbb032ace23c59cafafa65a8a0deb19730e65ad3918214b514ac95b182d396f2a62c444847a5a024a6eac9712ce66c4b86736627c398831a6274244418c513a1cccb27209759c988c334252cdfa8a28a5683125d971514aa97313a3785697129e4e437ad60ad514c90bda6e9aa5e04eb0a53cb49a12b64c4cb0cb224be87f1624d4399a711e1d4488659865bc498ae15316b0e64dcaf97d2942e9962e6618c12824d53d)
(br 151
(k 1 0 0x0)
(br 96
(k 5 21 0x12615c648a917a27c4a95511b4e4618670f6564588b5049976478491392cc2d52d0c31cc3156b)
(br 97
(k 5 16 0x11a2f4629391662d44a8498f611e5893546c6582c8e629208f19653d392aa2ec44a7a2c44f93a15a64959)
(br 141
(k 7 25 0x32d7153c8e85982c4a532c498cd17a47428654c3b8591525ac5e94a24c53c8f08b24660c5e95b5141d4cd2ec474950549769a83c8592d41629cb7e9e85d98a0ba1962346987b1623789526a23c62b5e2825c55f18f58c1bc438731665ac3f875126648968c295d5049888e95a1764e9630f64dc8505e93d049a7a52852a6266cbb2be1492ed3715d58c2ecc908f2c44a8b52961ed6f)
(k 8 25 0x3485e8cd26a9e88911a294b785b454caf93131e6257d14353ca0a7a2d66489c97d5749a92d15b16717d2864e459c3357cbb08610ed78c529e10e45857d3d15c50c5f09d15a66a8a13d59ca08c52463346f0bb16714557ca9a7a53c448cd4dc1dc2ec655bc10656c448711752ed3d13d3448e85f2de1065288b152479961fc0cb2eca098f0721a2528572763349a93a4dc3a8a19262f4b487f16a69809f5f4378c695921d6b26e2545f457192504cb16b10c3a87f12659826e5bc8eace22c2488f4f4629352c45bc4f84eab624c73)))))))
(k 8 25 0x9a8b54f46688f8c30bb23447c378d116a2152f13e186498be932196a08bd13d5854509ea6a5889a98a1266082726198a5049897510e334969691521bcb5832c618bd0ea9e879162504988c10b14b4428a299a14556c969632729a8688fe31453c9aa5e5d86296a8d85d4304b4a7a8d89923eb7833446d354f4378b32fa3985ac4ca3647c2b5a116b12446c4f9962142ec8dafa0ee2ec571432729a9a61a611e9797225e2b4499272864ec9a9412de1e4b09312aa5d46087311b334c9))))))
(br 102
(k 1 0 0x0)
(br 79
(br 113
(k 6 26 0xb515250c5c8bb1021362869788904ea5e58c1b9492822344c91f2cc9d83ca6e102294b509e1768297d1472f45c9aa13934c9516248429559085314498ad)
(br 105
(br 128
(k 8 22 0x9909ba7226e2655302f23e50c938f6574b51315a41fd450b52044484e49d13944ca387513247ca58852b25a4cb0812265485a9862f432cb10b11392d4448a92de47c4995328a568428b525452412c4f44fd474d4b50da52c2d5372821bc4a8a389ca2654c9e989296bd837b1a17652d452de0b517b4e53528e6349f8530da1bca089d27a2147f10211326e4ec56a728884f54710a504bc87110e52ca28bb10212c88ad22f60f65a945312644a98812968f8a49430b2664b89413124d4b08a49325e51d145224d5)
(k 8 33 0x61c3394327644c3f9632f6254a595d18649c4b8b34e49f91126e12f23a11d1bc528712c49b87508e95225438a4e574d50da9e89e9021364154509fa6e2044a89928a1aa828bd5945153113d162968730afa7258cd09492fa204a989ca5e4fcb78a52d2564989370b51762f4529592624b54547c152a29352ba264619112242220de224a50aa2c49aa7a2546187f0ea2d43992f4842d4408a92224844495a08941432ca29370bb2c2249412620e41123c8b34453d1451a428e829521964e51f1452143d8a29212b454c8f86f1021b4978598ae4c89e92128e3f8444ae8a66184c8bb1862c4ccade0e2484b509ea222729091f12130c9389ea6a4c4a18b152444c4c9214b49d0751374c44142ec829221b4b48889129e82ba4225415a4152f2728f84bc9b474484b501044d91f0926a8de564b1088b2e5ac8e8e660827260a7a2b43991f1762869b94510a19c93))
(br 101
(br 98
(k 7 25 0x26e2f626e0d69e89ea8649d210ba93a154a396527e13a968c126a4151113d27e978888ea27a24e575055f4bb049cbb2744292d122b08889aa0d644c208c120a52d1d186137484bd0c28891224e83729e1dcac92d27e154be94a2265748e94930a1dd010812844a8b1)
(br 136
(k 7 27 0x3693d27253c1c8810de5649f89ca5a1543b8c115b6bc27236a8e102b488d132254448968552962549a9212f459480811a7a0dc29877112154a50ca1ec29e62c89969135404295212ec4d5470c12240ee4e87111e438a11920c125a478c914a14c4b97a25432899244618ad)
(br 58
(k 4 10 0x15d1824c4a59490d54749a85da5a4044151f)
(br 47
(k 4 12 0x6081e49e9524e8bd2022842b89e96613c6a8c3)
(k 8 30 0x2022c4608a3858a020dd390b15744f48096109a5649f92f5142c49125a18247c47c47cc10f22c442892162a1a420de514528812b61ac4d56110e354968bd22c11e80942179272304968c92a43551f12e5f4a2921474224588ae1622780ca9ea420a79415d4b797f2b2908925940e89ca3e15425d3530e28a0a9292909131432265b4c29532ba5949aa724e89ea62be89aa7e2aadf89a81224d56b08a50521102594c493a155a9135031a7aa194f23e5bc8b13d4dc49c4f4124b12a69c88b28a6a81bd3d13d354428c92268e89f95516f4f52f09c8852264d452a02508354af9652aa2d69ea7254cad8a11025a4a28c910a11e27450a5e5649b931584214c116f2b64bc9c8d515b4dc5089e96f25e4e4a0a8a25e8f8b7a4282820ab0a4e47c6a96f26a4dc4e531045a0aa284294253c5489127ea3831a9089709e1e44ea9e554b297722649c9b93f2fe6fcd49412c24bc5295927251c4848b4b4bb)))))
(br 76
(k 6 25 0x25e03f0723587f1114c4790791d4628972d258c3153f062304b51654b48f88fa3a202274a29023242d5470a619c44905)
(br 61
(k 1 0 0x0)
(br 130
(k 7 27 0x4e96f18a11e9b84903693a258b91632044e4c90cfa725fc4483caea5bc0f267ca1a8e2046f2c22e44f48e95f17254cc99435a4d51435642e4628fe27aa286091d56c26ecfa9213d4e51109e98211ea3847a863249b87d14a2e43f9454c49a84d53d0aea7a888a510a978479425d82ecbf982908479410fe4fcd984923a54c5c9492621aa549931424849793514a58871061a5e8f8ad)
(br 98
(k 7 19 0x899012ea2e44e97609e908c914a2845e8b30908b92c21fca29012ec412b22d41122426084dd3d4e44dd590714bc355011395942729e8d5104102ac83697226a909471429689ab322f4bb0c32422042ecb92925a85e85aab23248094729242a2252c4a8b1)
(br 100
(k 3 5 0x1112024749a8ad)
(br 142
(k 7 19 0x1650754f4ba88512f47cbe8b512a1ccc126a1528087f09a8c30ea968b51820afa6a6bc96976a388fade28e47cb30c15f4a289690252c4a85a444aea61c408bd182176598449620e49a9412969e83c8bb404d5161272498ad)
(br 84
(k 2 2 0x808c1)
(br 88
(k 5 18 0x116274a180ab26224b496f26e4849895325a25e3a8a517251c498a1)
(br 106
(k 7 28 0x25e4eca285727a234429471421d539282222a48bd15a14c3397907d25e1e41164d43298308f5ac428b34e4378812f227aa481dd9351426d7d1350e50111a504124a51111c45e8979825d89ea5a0753264044da7a17c4596327649c2753528a5043f8a51062845691f2244e44ea9625e5c895)
(k 8 26 0x2b63a93144c9784115547c485a713d64c4452d2ca08f1824dda1366126ac93b15926a808305215f4484670b5594ad94709f96a4bcb78b912e1fc4484fd3508f4e4b192111a27a5749d25a22423d552ec0e29eb260e25545313d2b4304672da8898627204e93727e6187514a225132da4bc32a2247c4449515b4b4598ad242bf82925a90130cac8a128258c4f54b24e1422252d1662b44bd395840ea90ad612123c5c92f13651c329312caa1815ac194b4d4b78572a656cb093b27a2043f89728e48449a8a0ae0ad8c11363aa224bc988550ca478b514a11e2c9650d247ca28731722b48097a0969214444b89d2765245a8a130613c4394110652d5b0fe4e45689514a5945754728a40485)))))))))))))
(br 113
(k 6 19 0x14a568852ec4b51b0629050d66a87f274508515052e44b4b11260b146c7b13209913a699662549085c95223c5a959)
(br 128
(k 8 36 0x9a96a2740fe16a618752c24fd3512437835916075354b30b5162c489a8e22cebc8588c35a43541249d1e4174588b213a4685a9892ba5e41c88d2261c42c88f0f24084098f22446d4708d91e4c89304e51b25e1e4449692ba618b30de1fc9f94328426a5049888116626c4493d2ba478675641649511d2d21024d87511a2243494b2261e45989516251c498993443548504905d90e2349d84d53944c9e89130c4f53f09d2ba348591a31e43589511227a6888544413a8991d13523a574bb2b22544dcb131425e47c872b2234b483f1421bccb0429351e42c8b51021ec588952e623c6889d13226ca50274368b521c2e9470ee24c599654e48988f0913442d58912a1d4468a52761ec294851325681e5452a42248d97a1452b4689b623e4e4244b31392644a848a9e11224ca99520833542cc912c42ea52d3f1961ec204a38930f626454a9e2ba5889a8fe4e8ac8a1214264c311b2f4d3)
(br 130
(br 109
(k 1 1 0xa9)
(br 98
(k 5 23 0x13d1224d48fa5e13a9086b2b622c2f9471391829f85d8ea0de528a10fe24c588c30e21ec4c94f)
(k 8 27 0x6e4bcb398264c15a60afa22c51c4093111e21ca4935124a287f1722144c49aafe1268f8588da32c9088f94a10a5089085c95a6884791f1826197653c31247c5693911e304bb1421aa5882251f19617c9d8a10e62944a88b16c4fc989352924d8a296623e3185da421ec4989a98626447cb929e1fc9d05d82c54713a598a50ab8925c8cb4e41022498228e4fc5d86e1764744e8cb26a1fc97b3e0bb09d2b53d5140ea55c45859126174528cb4e44c8ad182236488a393912453cb963c2f832c97a8a564baa3e0c151c4e88911a294ab87b126204688cb1865142cc978d12ed7f11b2725749d8c125e4282b4aea7a368378c32c65f43d8c1484d305a4bb304408870b1354359210ad3442147f09d524398832b22844c8a50b492127e608992cc3d86093724ca786aa3e13a304b489915a1ec618a532d5b09d12650c8d82ccd32b4219390b1a3ea3856a7e26c2646b1221066888f2b61fca9)))
(br 84
(k 5 21 0x2aa4f4d326a2f45289b0b31823444a9210be5544094517222456a3a5944c88f2b607b122909962d49f87f)
(br 136
(k 8 26 0x1fc908c311310e142ae8ac92113a4d4978ea292554968791865649aa7a13a5c83a891242bc83a8c15944bc3697908a56c2f4791222aa908b9090ab64f5352b22b2244ab8c11544f12d1863f80d29e8790c62b43893a0b6609592d21fc9089112630c18ca510a2e430ca126a9c88d89c8da25a908b91472144b4a526a3548b2ec06b04944c50a7a56c9a85289d136908930c117409e908d50d64d48b28e5d87b13d30c4c8953142044bc278772d22e4d524230c1d5830aaa9e214568b90ea51c2f0d60872ed5b05d87e5985f0d51fc2e48f13d2945e87b1262644a96a16a1fc5e95b19634cdb)
(br 159
(k 1 0 0x0)
(br 109
(k 2 2 0x2b451cb1)
(br 191
(k 6 23 0x14708ea3e1ccb39372a6274aaa72514ac95d2b650c2f8a39392b25844ea5a0ad4852f13b26c46c499862b25a8b989b28e47c3798a14547c3d94f14223e4e96528e30ccb0469762c44a92f2ca26a4e87b13618c8f)
(br 144
(k 8 29 0x9e89e93a4d49b8c331e5643997d1720ea2c62754526a2542b8930f628a2749789b98254cd30b130c196ba94a8f82ec9d10e1e42e959102254488830f60fc308a509e2245e8c30be5748e89b0fe4289e93923e32c238630fe26c5291e09347cad8bd0c32c4b5056c969272ee1c46f2ec9a9792d65cc448b5a7a18c498bd10a4745c87f16226c3d8b518662854d3d31e24c5a9692b25242f9992fa2e49ba860be9869e81a615a449494f4bb186a788508f32c1bcc116b2cc304c50be4bd1b)
(k 8 33 0x4bc0349225892d2921ad390e21f45e9aa5544686a902122a28a12ec2c88f972182b2847ca7a721f43396511a254408bd1423c87b07f2144c847cb318611a5d8bd0588951666a873304409651474c447cb90b59aa3685d90a69815a58ca79892d21c4689762041a4b311650c3d9aa2e4b29311322f46096a13d47c8d8c1058a7217aa296315a22c969552fa234428a398231e504428b5354a981d4d547c4bd1312f2e4bb23c1692eca2a36354a48baa3e5e4a1ab6095304a48991721fcb594314217697945224132224b92ea1bc33943056a72a2869a364984e425a9c90e4c489857292204478429425d8c132c2ec46d3d19644c5898a0b551c59c16a5ac449550bd3058f2a69e847ab6204304b92ec2ec93147214204c50b51824bc2d4870be1bc499661392d2a793d0e6cf82c46293953d2d0b11354bc2f86d10a24c5c9a613934cad8c11326589793d51561))))))))))))))
(br 143
(br 87
(br 141
(br 113
(k 2 2 0x9a887)
(br 130
(k 8 27 0x19c12d370cb1b35dc458951722a48730619623c4c97d14a32468895116176598470ee12c9fb3626ebf82ed2f25c4bc6492209719623c9b8c127e344bb16619c3b8912fecb85724e12f3049f97f19223c93937153514a789926a524ab13558c5252b12f34c4bc7b1350e61822658508a2d6568bbade09c278c28bb05dad61d89915a1563f89aa8a3b8bb8ae1895ac3c9092924d52b056ad630a5bcc1a6e1e45152b03c2d2a884f2fa5141b4911a2938a892128a304849922425043b88d26a2844389928a5989590928a4d4951452423041fcc913a23c304950892b4510b3032abe5153712a13c324488951621d49e93f296544d12a64981766087b6144a89d1262cc3689925cc3)
(k 8 28 0x1453445986715664a6e53ca99650529964394912e1664dcd316a1dd2f2fa5b4498cd2d617631a5fcb18498972b49589aa5ebb897a72186478c118532c338618c126a559490af9451722f22a4ad4d4be93929652537056a6e32c9c8c129224cc9064b4a6345c9c52da28aa48a9256192524a7a726643257b0675bc66d690d113a4ac548ad0f6a8ace1774d43392f18a57ca59491752144d47b256b5a4226e12632c9c90e1dcc186592e08f272a298634c52d7d2d64fc5aa020ab18930c3b9832ca26465aee19c598cd0b4976544a49532964e45a94508e15c4b9b734e65c21ccb4bc32c61a6a26a294958992924e4d31214dd2d1452ce5344aa4e0a91864b94b34e534b787b0b495ab39211265c425d352c64ac4ad2725a9e815a9aaa21fc5a9732724acb193f29256ca594f2ca504498a58324bb4bd4517754c938b5a5a4f531)))
(br 151
(br 113
(k 3 4 0x3697a4dc2ac8f)
(br 128
(k 8 26 0xc30d12d61fcad0a662c668a28cd1b65ed371372c44d4b50db0dc4dc6495904e1bc918d11621ecb38a70764383c8c90326a28ca619a25acaa8a2a6614e528438e215a5a86186e2c46b0c913a4286dcdb09657cc18a52f65aca788723c4c4324ad1a22541b45490a1c413a4c889124479750ad5a48e9092724b4488ce29626e6d97a31413a4d44795a30ca29761a22b86489b89906d1dcc3077214528b51372f41dc7b18a26e5d8572ac2ac8308f0bb4dc9985714e5989b89ba964cc4296718a294970ac8ab10e4b87333e48c344439331061cc6d8d657ca596b0655bc295b714f23c29c61b4e0fe1258908ea8a4d49c89c9a22a93114510e4d4ad09761ccb)
(br 132
(k 8 28 0x5592e12e5bd1d1b629c304c90994ac9c86289713a5d88e82456f17657cb594f0ee25d8716a4e42a255b2e6dc4e91e13a27a6195a08f30cb306194e27c378672ee59cd30599761e4508c51060ec52815ab388938a52c5090e414b785d1521a2378c315148ccb04f93a2b86592e0be699a1097196398658a916a2f4648bb256344d39bf142ac8659b61232ec6d85d9663382ec628a10f625cc31dc25cab13915a4745d91ea286146195917a224478bb514d49410cb15f2b2a294a15105e941544b6adea29a730e60ccf8b52fe15a5c55f2ce54d2314519232cac87535267c5a9514e45bcac8acae29682b4688752a62eca51b54b45396d34c57c699594f537)
(br 130
(k 7 22 0x29a4492109d2a45ad4926e131304c90d11922a5450479869a8c6945264112908cba8a2d668854cc19122b856ad24f415a9b88f29a54c57da72d659cc399f1829194f09f0764b8b5b0a658b88a71324acaa85588f5ac1772ac9b945484c35040574c4c928a19ca08830e6a5843972196324908bba6a998b48bb27a53c3b8d11564ac32cad11e1fc4894a07b514658cd2a22c4cc9531862e4d3)
(br 105
(k 6 16 0x514484cb061912a584bae61bc23cdb06f12e398b105692e36c2b93a0ad484a70ad2e495856817c9732c4d47b1b659d530ad5bc42899)
(br 89
(k 6 25 0x5e860c648d129a52c8e9312eea293314a5acb799648c1fcc30ae23c21c7b052d4526e6594e2422b47509113a5ac528c31061ccc50b53044c8b9)
(k 8 24 0x972ecb4ace5dc3294b2ea5e49a8ad14e08aa29390ab2d6658559b60e633856842983246123344ab2965ac289961e45a9390ce2a4870a72ea478b386594e25c25cc115c59c7114b0bb54d310c1087192569721b623c559b732e08f25c968ab15a61cc3036d6d28a568c32722a657d550db304305834dc5bc468b134e1d4669991921ec398a28b92b4304c30db2be1ec559492b24b5375dc0de5385149725a61c55986df8a98ab0998ee6d9bf0bb23c4ba9a28a4dc3245d8b10f625cc314a4385d8c50f22c45a87512219c9c8570f629c4a8b915a4dc528419925156715505d92e274b5ace27c6d825d534d425cab11e2da15ab388e02759c3305d91e282a286e2ceb7853c47b524e4328d1089514571390a959c5d94e37a6845649ab0a28a568d129ea8825a68ace5654d0c902c9565bc3d8c959c5f1372a29885d89d34e156b3b7e10e2eccd32d21)))))))
(br 113
(k 2 2 0xbb8db)
(br 156
(k 8 28 0x7313536c36c688f616a30c9f0d1324186c9a124c41863d90a4b41cc53a3a24233849c40541135242be9862c4a58970ae294ac8afa124f49892d1274748f061a421b4af8b51626bcbd8670ee25cb293d19242498ad6061a6e808a92d619cc19590db324988b127a4d49691d48c3449a8971424249886f13e19c6491d2ac62830ab393512149d452d60c51623289d0b14043593f09525cab05644e897266a28575044054b12a1e43a8b1097484db88f12123a939873449892d0b3a8a49cc395f15a8482ac8714e56c9693f1674252312315929c9089d18a5949892d4dc24e48d452429e9962ce2b49093d1622ac8089f2ec2429b8c5262594a691d3042b45387f1324b45d8c51622ccac92b12134cb9)
(br 92
(k 1 0 0x0)
(br 105
(k 5 14 0x1dc23cdb25627cc3856a4e1862649d29256448449a6a4dc30c6d8b10f25a4a49594045a91d)
(br 166
(br 101
(k 8 26 0x1672aa324568bb16f1561569a9453069089092e29ec38b49a22ce9182829093a5383294b0ae2ac6889f2669b890977116123176485092d2a29371373449aaa60998ce4dc539b666c4dcc30c952c438831555ac5d96314548c53d352a615124244935182564688a20ab485854142aa90890b1a5a4ac8909565c4b19352469e89a90908a1b6615210ab1645053d12e2824a88b1053444d53725a58c5d8762424cc918bb2a629c9b8d115a4b5311050a2186b79710764b4ac93513319c415631563986acac971292344b196921ca58a70db4fcaf93109148c4d5870db0dc2b53312e8089e8a2a5a49c42843ad63044ba3a18721ca287f1090fe5593704e2ec8291d12e15c8f)
(br 89
(k 5 17 0x30c12648c3b9352426185d91e26a8097712e568672d628a4f8c50c32745151d)
(br 61
(k 6 19 0x568db28a1052aa474489862949a96923c5887f16a28a0ee4e9921824584789d344424809351a24cc5a87f2643044e93e112558c5)
(k 8 28 0xca2744fa821091bc2e81595621c175530a724cd095919225cc309148c9a89aa020d12d2d89014dc274478c92021fc9b9b60fe0809224c42c95a478ab12a27c958c911624c991092d49989086d8c14dc6288321218a2444f9564d43f8ce1863349a90116a20c3788b17a25c909272ce5dc4d4808bd36c504c913e54d450aaa125c49594925a48cb29312025bc528b50675142b57f1214d44243f97f2d62944293126a2d49916215a14e4c8d113e0ecac92b162828c51052122d49096b2561fc4b9262ac458830ad11e54cbb05c1b6224ab12664ca289386d89329c8f47426ea092331a4c49088318a2d4484248890891cc3f92d09d1225ad010db23c36d2705aa6e918590d22fa8484fca593d4dc988db1454044dcc914563457d8710920abb8b50894d44dd692420a2b58968828c926ac28930fea998625cad14547453))))
(k 7 20 0x872ee13521c66c4852736c3389aabe2a44b93a1bc61caa9532ee4f91d09f23a2c61928e9592ee9388eabe27ac389e92759c5f5092ac4243f89148c9f88e8589562ce9087f1b648c1b9870ce49d2d09d26a26a96a0210e538c38ab13523a5649693f2029384fc8736c4b91e12113e5dc969312c64fca7a4e65cc387311e30c1634f52711c1b9230de54d6f))))))))
(br 141
(k 1 0 0x0)
(br 83
(br 101
(br 86
(k 7 23 0x9196b2624bc8293513a1fc4581bcc118622c528990ce399471534744252d055a3ab183986e1564b839a8a21c21c9a89111206f1cc3a8390a24a947135274475231412aa9b8449b62122946526222c5499a1b651c9f92d2fa2629ba721521cc938c310e1d4a68a512e2ad0104490227454933043a8a119272ec58cd3)
(br 158
(k 7 20 0x2a44bc9f12f2465d85290e49c27d6b0ae1cc1821d51d334338a483d153304ab12f34c48c4f94728a4e8618c112f55d3712310e2746d87315630c9ba7214a424304c31b65ac91ade23a54d3509d4c452c3395348462c9396328e48d2d)
(k 8 24 0x10e5dc398cd16255461a5e186608378c30ce1d4c19772caac88299255ca38db2461762c5011275ac2a6a6a6a122558558c30e62049992726a8e8668b12640871952d2d255c19442a8a12eaa857018a5a61899066a82399271451454b46186691661c54d6317b49c2cc5708710439a3a2b224e4796931625c2b84113a1cc4c8cd1869a89aafa0e62823292f0db5bd050cd0aa15244a6e24e4bc4b8731864b49b8874e4514319630f636c9388729a2de6189717728a23cc593f2b658c4756712f1046689708f414939762ae29a528911b64e891a7284822439a0a4b49c94923a6089787311221c4f95b2d65f49386098658d210910fe2944a9450ce564a8852a124dc4049d13e25c6495520a4d49c860a4255b0a28e1bc5342f9570e65148924e474d3)))
(br 61
(k 6 25 0x20a4ac568971564b49c8959664743b88117223a2498227c16c24a464d4a29330248e62fe9089d10627c649050c61662d9b32665143389710e9788b2021fc5a8c5)
(br 96
(k 8 22 0x31627a2d6245050c5474849332ac16c9393e27ab1858cab0b64dcb912f51cbb11626e1b819f2aca3821aae1e44287517c2d86b1061dc5697658d5305d8558b927d2f2c65985644e93e39855a461530ba1bd2f1055fc5645daae3244dc9d12f26ea388114948c5c85cd2f26214427c9130a4f493a3a3329585c897b0a9c84089d1221f4bf95725a0774149c92d23a424852ca5582e89784962c26557172274bf83791e0ee176ab9652964f49f8990771d575090a9a648535214c45345552f212a48909554b4554810a68a891e489310be1242cc750b62e51d1b323a0eea6a46b798607e1ac9188b0772ac4189f1660ac2243289f27220c9191e19c23d2f15c3664786496b28e4cc30d3d246ab9390ad2e43392b1662ac93)
(br 84
(k 6 24 0x1761bc9889f2e64b48492116a2745c88b162132698cd0821dc958c90371a611a2644a9012ee2444488510223c5e8b536cad12f1769186996619a82893)
(br 89
(k 5 24 0x4f419a5d9331022d4194830fe25c3346f0bb1242b8488161cc67cd32024849583f9565dc5c86708297877)
(br 166
(br 149
(k 5 15 0x1010a29a651c588bd2022021865148913a51cbb0cd4c42c9231925685da721a6338b5)
(k 8 26 0xa997a2ac66880832a3a25c9c8a117627caa8bd26a122969211591424d41e8591225549e91d12a0ca669126185e8ce2ae20866962324628c596a18634c419570ce0dc9b8ab1923145a89d17a6d9774bc3b88e86684094512a84931175102909864cc418931160851022449f98622c3709791d30c809312422944749313a2c4d30d336c212474c31374bc918b14e430c8096b0de48c4189314a36c55932116274c912e10e5a8670459565145a92d2fa316b390913e4fc5155b26e51c98a4e12d2625a4cd1023245888313e2f46992158c08733448a8247455c8113e2c499897aee2744188b12e2d41596b15648c338bd14a3984e5211922ec5ea6a5680634246994526a144349312b4ac9490f226a4c8b112e6185f11619c528a119217615a4387911a24c4c88e9b61ccac9491922c44bc2c9231264fcb49092821748e8bb26a564a485690a6199a05698669a7a31505))
(k 8 29 0xbb23a0f227425a348950bb0cd4b4890a22ea4e89126617a4193111d2de4c93909d2e45bcc92b44f8db0cd2d52f028a4a99a9795526a0ac458b540412d26228a8e8852ae2549a93730c5d8372422049e83593e09b9470ad7527a474278551564d40790106e1745697a2e42f4b510697809e4289d25a4844888916218cc3a5e2e46d85d99a16c3993f21c8288b2c649c8f097976338378c30d62c44a90510622c208770ce2746289315a4b813a3992b29660ca9a5e0ad19a9789792a3a6908568ca5949a8105212ec9888502b46314225c3e8852962ed2f2c62c4208811728e852cad4045150512f4ac3b98608495a9783ea3a404828db10622c528b127c1725696a25e338568b924cd3)))))))
(br 151
(br 113
(k 4 8 0xa38bb8c38b55ccbb2661fc628db)
(br 128
(k 7 33 0x5440e24254f14a1049c97309d1dc589370d644c244870b32d4d525a2a64786a8665d8751321222d49689d28a2cc3a9a911e52cb48cb30c3546dc8f0f215c339420ea398830f60f21965284093a0826284f12a2643987b106324851392b42b46aa8e0b54dc528b118a2f4648cb5bc04b5449c92d16a1a4bb0e21bc4094712a2c4628c91322b4598cb14219cab03592e5cc958730ce1dc568872a4544db)
(br 132
(k 8 26 0x618c96a42944b8a6ab2324c38c5ad6226a384b9861124dca293d21c9997606a99652c648876a4238950ce23ca88990f620c5994553c5152b0752b453c6a939292294b5137061b1e1763296b12a2f45a92b35444c8f1323243d88315ac9820a478b514a4e4388c51925d93d2562b44394229e25ca587f04754c1fc319861762f89b94a18651da711e2be8985dade2de35433977226ac8bd8971bc1532f48915c399a620a1372ec2ed775445585d94220c194608ab14a2d4971471ac2259310e1cca902586f28a5bcd09763144a88283a8d62d44e83312a6084eaa21fc544a91421ccac8a519220c3d89915a3b847855947304db)
(k 8 27 0x18a5443f84082786b10e25a9c97505f1e4d50e207917c35982332b485591e0b925d651425d8c91971962383ea620d521c4b9520e6186a99a615334c5705d9a62f48996b0ae2ac3d8950e628a4e4b908762c62891132324568ce2a62a45985dc2cc6d0fe2d4958910e25d94508e254d518a3247706595234c51cc136c2ad6f0558ad2a44a86b1625bc618359372be5acb79932e64ac299762cc6d8b50ad19661cd334e08e1ac4187b1b65157706614f304670c51cc53c398ae1861864dc5dcdb5545493528a3b84acc31772ec30c770f62945a8db1a654c9a94517c1126590e10e2ec8f0c11b632c4795312ea6a420c7aa6a88c91a60d528a2cd5151cc387f2565ccaf834d5153c51c9b88e176b78608a29a6908c5a961cc32469986145152a88c912a1c4398830f6264528b30cb484568b918652c8714717b4dcb797329e2a2a294b0e61ec6714f1829986a8355772e64ad47192294770bb28505))))
(br 106
(k 8 31 0x51428e6183c9764dd3913519c5593f31a4cc1a69aaa628a658a2aaa5244a94d1122264cca2a122721025a97728e314449912a6212a692216a2c42c49525c4cc84aa212a60860a5a162a593d02ecb1172315392025bc95860a822f6a883db1a5149984e4bb4b41e49994516a21cb304754cc18850bd2540b12ec3389510e58d471564b9090bb1822d4c309e9412d60dc33a8e0fe4393352c2ec5c93312abb8a493912a6584d4b50f632c5c8c12d619cbd96f1124cc96a268e844c698c34044a82d4d32c619c65a8e1d4b2880aaa224a894525652c9e92d1824e82c48993310254c49c5ed4716a5144f57d29254cc98b92ec44d772128e89732260ca5937151564474a893d32696817d1d226504d3089284a90a297b306615471623145c8910b99769f81bcbb30c4fcc1037a8254ca8a6e0bb4dc931474ac24e5da6628a40899a922b29ea0a0ab5dc438951372cce3)
(k 8 35 0x26e29a20a9088126e4e9310974b45694530e2fa6d857093a0a698ab0b5aa636c558939528e9960892b4c30ee06549c8e82ac8e8792a24c52718b4843988f16213a4a95912631444c810ab18632c698bb16357c58893414a982acdb126564df83f0a65442ec5251d5acbf856b2615c598a99a60ee618cb10923a4baee12a34236d332d2324248c52b25249892d4dd4d0ea2e4c11772d4484b594511d11e549371322d53505895254c9a8afa9a5146d8d326e80812e21c8083730e4fc5693d0ce1e4cb18270d6b13a5145150526e4245c8b551c2be548d313f4dc15a304a493f2d256ca693718634d272b2544b28752e669cdb16261c34c52a0226e4b88713528aa3860947135404b3099156484b518a4f4988a0a5a2261966498f2be2cc478d30ae5ccd3899162126619870ea314314c14740f28e97212e51c8490111d2acbb4e4264e3))))))
(br 73
(k 1 0 0x0)
(br 147
(br 106
(k 1 0 0x0)
(br 83
(br 101
(br 134
(k 8 28 0x1454042ec4754725e28eb59050912c44bd9f03da4662882b2625ec597b5849083da664dc2deb09670b380a17c9aa8a4749094912f5ec30c9f1476bcc994d3164c49b8a3ab618651d510c310919a9797729a3044e8bb0ae4dcc51231ec21c4d45152331a4757725e5783da663b83f89d26a4dc4fc3f8ee484ab19b2aa48ca499f2624dc1ed332c656ca88a4aee5fd57066ac24149a93763c5ac156aa93129218a6493710e3b95b07f5442bd63077474c78a38c55fc4f9b613e19a9799714a36ca292d24216543)
(br 132
(k 6 19 0x146919752ca47420533105324475512b62f62c2aca7a27a3249198631413a9194a1331ec4388127abe8aab161a62ecac8a527c12a578bd1923144f9b626614a8094311e2444bd3d2ac2a2919571414cd37)
(br 155
(k 4 14 0x15e2ae15cb08b1282b79632fe9193f13e59496977)
(br 142
(k 8 23 0x13d27c27d2f2ce13e0869782a52f48c278952042a440a5a1cc4bd2102f9523089699a17924263c5998b2fa5492e1b64b43385f28c27a404b295b28e2544c8a1514968cd1b607cbe90e25e6984f982085514668c131e56cbe8db15c4042b93d30c4d46d89a90e30c9995b2466bcaf0bd06b1664f9872ae73cbe85731e2929196333618261851549202d78b5ab612a5785e9615fc2e851ccd15230463034a023d821c919395acad96362c8f1510cd28e514cf88711eaa8a4a0250cbe8baa7a27cab)
(k 8 27 0xad0c31622ec2f98b5ac514295010a2ade9e94d27258c5548293928a2f4999315842bd4914d5fcad8579450c54bd210a2a0a6bc58897a0222cb381f2c656c8706324213a80b16139274529754fc55c404829334bd3518f37e4fc09e5790e0fc415455f5230a8851a7a244d78672fe534a49732fa0914f4a4ac62ed2313d41421d3f2ca50c9895b0bd5148f098a5e4f86486492f10e4e52118a2c49f94536c13ab085e88728c18d8b2c64d4d8a5a2662c4730c913e4d4b196111e594988b2a724f45887f2024b4ab139199514b08c112228aab9a32c656c6294926636c9f94125a30d47)))))
(br 113
(k 5 17 0x8f146978ac97d1022d49593d26a4e521156264528b90fe4fc848db)
(br 109
(k 8 31 0x19221a618bd1724dc8286493708ea869e97f2623124bd2313d2ac50cb90b951c2a52d2b41924f4c29490ae1525c9051861d51d14734c9a95d19a4dc5589796a2742250d2624b5610af21a5884752f24221acb93d3144bc448be0af4848e8654e410215e8692d282414aaac262cbe9394242246183b98a23ac2857a1256c314b90de4f4439051fc18a2b4a30ad26e9ea7e1864f8a39492824c4969552fe5449c905147224a189ca7a2729b8869022c450cb91391945489f15a34c99)
(br 105
(k 8 30 0x1435acc1a5e0992b420482ac2504545490ae1dd4725611e30ccd054a722445d8b53165f42d4c109f50c23c5d15e13e2646195a11e9aa7a0a1a5e13e82a8e0ad28e9d88d132284ba86183c93e5d4a4965152b08a54f44157d09f16c2d5390489865855714d62c57a1225e5649c93f2d60925985b26a2bc5088495a2945a8e617f23d2113d15a4e84ed2129a9b89097211e0a2a3a1d41793536a5643e9990ca2d6a190514a4b48f1721cc429314bc4e92131656c9f93721c58830d514344e501)
(br 93
(br 96
(k 8 23 0x23a1391514342451d414248cd27ea395914648420c4495114723c1ac9d1515642247509f3141bc5599213e2241f46b2046a44e90911e4e4c29312c282862820cab2c2998cd1921b82749f15623c3285d2b231459869442ac223c5589d2049c92d212488204868ee518c18849212acad1692122cc4149d18a13a328cd165564969314f456499972978998378b19564c49693951c6485d2d612f5bc9597d27a908a31724dd4108106f19a5548912f23c20c8689d2922e49b9411125188b12f2de27a565052440ac922408754bcc52723244353f15e9188e95119f27eb595b2fe194848cd121414485391475ec4853d0795942043e8790d615c9b87509113a378b90ad23c9c9466188e82ac628853068ea5e5949c93116130a4ad0d0ad23c30c409314f430c5599a2eebf83487526e2742f8379021866488f12f0cc548919464f410297b1e1862049e8ae102bfa0a22d57)
(k 8 26 0x1a4c30bd424508a516a2a4a48b913a15c3c9592023256f11d122684a4921021ca90b5424329755840d2358b7902429311094842a2548792b24d4988a1514bd1451fc0c6a89720815848499205e484569092752f16126e2f8ba8ad2929f82a52f2bc2862a4bd13d13d4045587f2ae4d45094510950c489310bd484a483c8a92245a8b913a979391164148f023cc30de164c28b309d1523b98b26621452943156978978892f50d06f06551448c848671864e86193508a23cad0651640a38ee4cca34bc30ca10a119c918654349b8a50ad2ac2745288d1564dc85116668508c31662041994927c21a30c208b94bcc5))
(br 98
(k 5 19 0x1fc218911dc5249091d09e164a68a3b0a55c4bd452e62744bd3d28c5e92b1721944089f)
(br 96
(k 7 25 0x1566484529a524acaaa4ac23d5b0754b44a8650e64c48288ea422469b8959632ea60c579472d64fc095245095bc2aa1e435256094ba86915a27c4a8891bc9182b48f41427e9ba7214955ca6a4220a55931161272968414911953d147109504829652a2324b593125a27a9789eac24e89797230a4bcb090543447442463d1d554a68a388a4b44246526248449)
(k 8 29 0xa32ee0ad405231094bc5e8c909d59442547017a9787715a518c94244f54d0ca24459ac207748c571092723d8808919464c88497d26e5948112f25c558b928a21405e4e947262594848851011923ba1a21a23cb113d047a1a2c4989352461465a49f96b30a164aa84aa121e4488411834f45bd7324653547067214404ad1011222543c89d324524b32a29790526e6688494756c43428c2248f1561463b8651666684249a9451324785b2fa324328ab2b44f47308f12a15c3b87321a2ac5988119258c849221514bca28852d6578434a128a4b8b913d212404408b91e428c9e8c931e2ad394741092bcad2729089f))))))))
(br 113
(k 5 19 0x9d98a2625844793518a2ac419491322369c8ad27a4cc9d848a3a5652f2fa23a2c4db)
(br 128
(br 157
(k 5 18 0x64a5e264c32aa0de358c506b28c258b526a15cad8a510a4cc91943)
(br 105
(k 3 7 0x32c4e88f16a1bca191b)
(br 101
(k 8 27 0x9e9bf25a524d79092fe63c4e97709e4cc9c8a510928cc59432de2be8d8791624344b4b79a9082624328d12c24c42598f32e27a5243698f2c24e4a8a12212a187f13d156b584f8c91564351d10d4cc27812cab5040cccb94f1760ca3fa362c23244b91b04e61a5e13d57c6689d35e5bccd97f2ba4cc989492864e4c7977236be89689121a6449e8c92ba4e44ea6a1560b38e24d459a5e3346498f26258cad95d2a2869392faac8272112b59562946b0a93342ac8d11627211a5596212f27411c6521a4882ac9119a478c685598a61815d3321a3c86289146c25a8d83ba5e344b5868ac211a368b0a6a0d65585721c2145283326a1e41f86d071244868b78ea2344d487043ac229e9991b6bc5988b28d23)
(br 79
(k 5 16 0x11d21a1fc1792b15a2ecad9862f4588a526e1ec42943)
(br 89
(k 6 14 0x8f46c46cad0cd17aac861896324628a50974d45a83c92f15a5f4a293514a31539046cb530cde85131a2942ed550c35142d49921c998a3)
(k 8 29 0x234176618cd0d62146889546c9b8439566842ed7d1625646f21a5544789916a09796a02a4a95130c424ad0951bc46cab071244aa8831162a4424bd0c33444bc244bd26e1e48503a83b96a25e4a9372ce6fcad9862342ed2d10a9ca460bb524c50ab12f21256c544a0a46554a284791d5a4278aaa920471ac588de2d24249c9370de3c95930c5148707f08b15a5d87b33465cad91b25a5148698316b4749912f141344850852f42ecc512c1565d87f075132438a918a554ac8548f26484bd452940a494127a54523584b194f2aa254ad8bd2fa4dcc34d4998424c921a2ce4dc5554148c5bc1dae61235bccb99321a5cd4f2560fe9c821d6b26e66cbb8d12aa594a295956c4bcacb061a24e4668b118a4bc4bd6f19221c468de2365e88496f28a324ad12f4d4a308691d4bd43))))))
(br 98
(k 8 29 0x25c6686488d88560c289552d605128c7f1761ac5e89eade2129189f11d0c18bd4751b21227c868c94bc53c86ab2618474ab246608434bb12f5bd21018146d1d2aa2ec648ee2723695908e2f44f92130c4b97711620d5b12f50c1744ba660570e21fc5e8cd46c258730ba20c4589712a28cb314a0c90a127d2f336174ac864aa258cad93f27a4e4be96b13348c485351391553021b4b99394848693f2ca50c212aa8970fe65cc093f4f448482ad60774e4952ac434484415092a2558e627a56c3f8bb4b448c518950ab26a4f8bb47459c5fd2111d435450a51560ee9993f1764e44246712e50daf1211450f64352f24625c9112320a485370c91394bd1b12d0a32b68e90d064a3ab288e8ae2b2545350912129e864ade35e4f4cc90d26a5bd0515112228a86937484c332c4e44249d10a089304ab26a56c2ac5d88b17a1951d0c148c3d9370c12cc6f1832a25345e93727a4353b)
(br 93
(br 168
(k 8 32 0x1965a44f430c0bd12247952438b309142424479192978b108d3343447f1b132d1d10910aa69590448a92925646497f196a2a420ca1d5311211451965848d90e4e8489214dc34cb90cb0cb1834bc8f1861bc5713d08482e9a22c48f19a3252f13a28a1a88da9a4c4ab02586f156022a8a4386f2ba63d212d2324a0a5e5bc8497d26e46c2ba862120ea29242b1a2743c9311629c81b41dc32a5e2c49e8492625593926e46cc102c2b594316634cc1a5e5342b97d2be479350de5646482256f3164f44794d1162ccb097d2b248cc10c14dc4dc84897aaa50c25c6d0652a44e95a15563456a721a26bc6999614527e5bd2f1964e5314142f45894510e5dc568cb1824e45c8cd4b44bc5591d2869980d48e8ca4c450d052c24b4618979562849c897a122e49f12323a51430d352424cc6595913e50d0d)
(br 134
(k 5 20 0x152978cd2562c48293725a266a497d27e50c3a94514a4d44d4cb0a546cac887)
(k 8 26 0xba8669430f28e95516224623a9c8a50a52128288b3165f49b8424be9454143c84799a564c34f45f4a913d1524e45295926e9a9310cd2ce4249ba5a061a46294ba94329a524389354f49d066a3a4282d6438a68ac996be8a0a6e919772fe4bcc59434842422469e9962f44586590546c9688d8cb0ce2f4458c94741a29190a2b65094315c25e20a47421ca90ea1fc4292d19a8d9311234841b497905274ad28615c6f0650ad08f4bca495908e618c913d29446c1b12f0cc4286187e15ca18cb5bc11e9b890a7a46c15a3685f2b225c4584911e829822e434450cac95d2464bc849753043894919a5144e9392624d4968a52425589e8b4956234a196114f51442847460a364dc6f2925dcaf8a52b20e46493525a63498aca02250523a2442f8834bc1f8672ac5693513a32d331592624d49e9430a55acad91d17d51450825a6e30c9f)))
(br 132
(k 7 28 0x15f25e5bcae90d27e4b4a492112f534415511466bc489961bc6692306d85843a99625454a7a1bcbb92327220ca8aaa4bc64a8225e5989193d30a5749695a23c8d92b09516b0ad5bc9b95d1465f5051a223c5bc9baaa484c30c325e3253b14356c30cb5)
(br 89
(k 5 22 0xfe0ce5bcb597f2f6504b191b1226589515a524ad89f16b2724cd2116b28c5a89e99a3445c92d)
(br 105
(k 5 14 0x11d16a2e42fa8e9322145688911e4c44f93b28a0cb25e5149d48432d0d)
(br 150
(k 5 19 0x1491354e44e93730a504ca98929aa88452b2304b489a9b12ea3297b14a2d4b1)
(k 8 29 0x4858916736cd6890aa2112a694948c32c9195f1495349ba824d4b08991c54bc485310573449598304dd21324688711424d4a28990a1434b093912a1614bc2dea089115a5249b93d2fa53caf8a49515352115f2469c89084693948c67123282988989055dc43462d214d4cb2569984391e15f0ae908b789f36cc488f1213244c9832ee344b094356c48c56a760cb1452fa9c93148c9589f27629aa493525e5844c9860574e4194cb46c36ca49513064acb593914530cad941276b28b5064a425c88e8a930a1525589c85283f9524fc1fc8f13d65ccb17abe8b084a1b15844eb0627a4855b13d08e9826196527e27a9786f5bcac82ea861062de5fd214c465c4856f62c4e44e49d12a1d44c9b624232d3711d12f1b64d48e8b548466891a62584ac8bd4cc32c8e8a6ac650d0d1394ac5c84e57506d122334458b91a25a50502245130d650874d45294315256c9890d46cb1)))))))))))
(br 113
(k 7 29 0x12105556708329d2125a224569462844e82563c9469b89b9664d452896962156688294c54145d8809370b11dd1b09626454846cbd15628a5295934252c2595326a264870772d45c80de4ca366980de9b97a1345a84b172414b593f1762949f0b136c29c8f)
(br 128
(br 109
(k 8 27 0x19a2aaa893d2624d43283b94a1969f853a720fe2e6b385493948c9d94f13e284434c307f3444d8584b294b4343894f42419686a6663ca6a5a0264cb4b44da1a1ec730a91a28e89c95a23a48c448ad23c23c9c9651a2244548c323a254b485399a588968a92a230c475092622b44b48f65c54426c4fa3a0ee294a310d424c909199610a6492d11e11e6695621a11e5397a0a32b29184315a2a29895f33e50ca294b32e5a4a793b4dc554544cb33e194c68852d20a75448f13713296865a7e27699850a1a19a4fc71095344334ab0892f43349998d2ca2148e90d2d2649394441332745289129a26c508ad4b46ac9994b15a564bca8a54432ca8a2262c5453709d30c588a29524e497)
(br 101
(br 83
(k 5 12 0x4f486859cb587310a5351d14a3b81dc7b0de9183ba223a66188f)
(br 75
(k 6 20 0x524c48872ca2ed0d14959c848a12d25449c8bda3629650c9985e5772922b448ac24e5111831222ec3488d03610c2b87b26665c3c86d16627c2791d186a2959)
(k 8 28 0xa50258bbabe15623a6613a488790ab28d2310947422486ad22349c88696f2a2a28649232ee61813d1d65c0f28693e25a6682755111a5643c96927213a9690d444474888e6122146918133366cc8888d2824fc1ac4b29e65c418c346c564888831454b412d231fc123214ab0855844688308327c27491086c385288d19222441859c91b0614c5981301e0dc41aee09c0d9110be5ac6685730e13ccb89d2ec18d2aa2149a8ee544588ad2964884251b29e474ac98b286124a596b11d325450a293a2c4648a29322781ac5d8c91dc591454e42a2a29a20dacf8468a53343a82ec2b94a5acac8c923a2c4558cd0dab48a1065d676dca318d11a28c488fe19759c3f90d2cc4346ad110ad5149f069d0d244ba8cd2d24749c84e8912acc587314627ecbb0e438419230bb1ac8f)))
(k 8 27 0x5481522244d8832f4cfa365242593914211a46ccd1a227412479214ac85eaaa19a19a5594d13748c5384292e2348f02928d99ab58a726e3154504b2c42f49f0ad4d448c435370a75dccb891ade1a24e48494b28a1a2869322d64dcad0919564344b17623a2d69191e2c2634cf90d28a4245a96909f28c8709ba46124b094b09151448d09176ac86459735663c2ec8712a60ca581fd235bc28c1b17a8d84795925c1b4a489518a2aa3144a93a156b489e99a2d423c9ba723328689cab217a3443286892e5bc86a9626e2ce9e89929252cbb89746d1130c0ae21cbd28a314a501954521a5945187514a8499b0848bb14e554c348c2b4cd06d4449988e90a2f4549920a546c1fc4ec96a6e46d1121213a4c886a3a1761b437a4623a4f84e8f628a2eca593b132df8618bd25c1865695914a15c4f8995bc21a244c311e5384ea6628cb3)))
(br 158
(br 136
(k 8 26 0x9c93706d0489564245290e31a5249d33613a4f86f14f46cbb07759c1384888e13a1674149126a6186585d85d8c3245371372ccc51671965184dc9d09f0e2488a32ce264314890f62b8658c512d1dc4f84f92a25a4c89b95a1962b8a50a33343344e8489965657b2ba2ce68862b1a3f806d59d051462943b8951a24e84917a30430c244a314a27c248c1314670b693a13a4253734c4dcaa8d136c10e558570ca1cc4e84fc9d08613a5d8ab32c1e4449592124e49b9a60912ec244c546c31a35ace0d66d92e18a1b69b8989a62f4b50628489964b96f4cc2744783f8cd36c6284896650c2499b0cb8f66599f2a61225d85da6620c294d30db2d4a7)
(br 150
(k 1 0 0x0)
(br 172
(k 1 0 0x0)
(br 154
(k 6 32 0x5a4a7186614b8871262594aa99f1464ccb98b565cba9a7282534af9492da68ca198b29e4fc9b88da465744e92b)
(k 8 25 0x28a5d89127228a61861a9e9182ed1b5ac635870875a44f811e5385390e658538cb0af8b9ad64391e27c53443a365d8a28559962b85448d9765a4aa895146244a28ce19699832d6b34e63c5a89f1452ecc50488609761e56b15269c998b525d1d27626e5749d8b527e4cc2645d8cd13a2f54511d314b489b8c363c4b82756719621d1b0c119625c4b16d61c4f9662da0c32ad1d16b46d2b1515042a2b593b29e50cb794527e5748da621314e4a505e9650b39961fc9594a2f66187b46cd989f30e09611b2ec658990f61cca0ace294b7ad64cc53a1217a31482820a1fca29763143584530c5982590e23a1c8398b3956614ba88f2d2658b495361c30ca705da12c588da561764e8a52deb59370bb27d970414b11052ec988b5037ad617c2b99f36e63d0946c4789f0bb61c59d2b2de1452a6534589090ae2e94e4dcd304b8a728a1cd1d3164dcdb)))))
(br 153
(br 109
(k 7 21 0x324a794315a5549c93a222b39591524245a8a192115265827427c970ce485711362b52d111334594c117a2765c83ba3a21aa28568529924ecbb82bac2172a4888aa60ca2151d14d4244254515519f0c9574a30ca29428a648d625c324cb434a7)
(k 8 27 0x2224341d9391920972ad210a2156a189104ba1a0ab25d110831942ad671960cc569760bb59c2191d1550cd6f12d05da223244c89b2ad5314312d32c7514932e53caa8791ec524a78bd8cb434a98d115a2644da4614a2844d85d92e5345e8712862923d8991461384347711c15625cc119c3f84f8bb027ccb2ed0d28658844425ccb2ec448a315c14a424a187f27e558ad0ae4447301126492d0ce13ca19762942c99717a28c9d895434a7020c1b2ec2593b06f25cb311d0bb20a52429c5da1a25c1dcab2b227ccb146a2829859d2d086a5a2a48492e15a91939056ace64851086aee2b56f0c5a9e514bba0a15a2226494e6584f946192338a490d1bc9d1230ab444b9))
(br 109
(k 3 4 0x47a422429a891)
(br 168
(br 93
(br 144
(k 8 27 0x306a4ace53c958438568a4a8a2aca090516225c98a3655425c8d982332b7843996b582a4ab5641968d8ae2362364bb1e15619668aa61821964395313630cc91454d45dc32c2148292d46d6b2a610e9a8b11825bc2b95965c46c4ba2215a6344b97228a2741dcab27c4d43a9052aa478918a911a2f466c8f172186246aea36324628918b7b3611e0a8230ae59cd0897286a28a483790e3242b8b111e54ccb06f2864f92d123192524a78cdaba50c1d9531051925593117a4b4324c311e2864b8b930463c918c318a5545c8609562d24d8b117a3364789725a2e8bb8b325a26c6294f1a64ac5e85589d1922cc828a191e4b55517232c2f4ad44423c6095325644496ab21962f4479752625645759d2a69aa6e26e21c648792b2524a196b0ea2244d92b32e54c5983ba22152478c11862e4a7)
(k 8 26 0x15d20a6c408721421d2314e848b911b10e658ab11e336a086496765c324c32b2a28a294915ac6865aaa1965ed3516f2f698943042a369584dd4520a5dc588ab13623c9a8a9262b48989824b45d42b48703b8871663444dace28a568972628d88dade2ca6088d98636a9a8a7b1e2362f9871432ea1dca788d17a5bca692323c0851b43f92d1526646a553122b58489966cc2f4959554d42b58f1825bd9706085e91eb59350ce284548d12560ee3056729a324ab047a46344608cb15c2b41d97226a2a45c94e8e84b93e2d22f40da5e91e3243a86593a66c2449f1b51962b8c6a4626e5a46d44d51b1964898d1bc2865553713a4ac10a44b6a414ab17713904897aaaa6e10a438bd93a2ba55495b1a2484f972077244a70a713e21c488cb15a46c5c98d1fd11))
(k 8 24 0xab214a996b0aa8950f25853724614c28ab39371421bc3c8950ea2444443d1dca313710c3294d04727211a0ae4e81e9223b89501ba6e4f996044aaa4fc3c9964e48489125c0f2358912f42423296125648c4e9662e41674ac489391fc3d94d12a1865999b2de4b49a8bd2ee25c2ba3626a07aa294313e5bc6092b2a62443c91b1662e45ea3a06532c2469b8ee20ca192b13a3044d8b929c53c53d3926208732c485492ee11e8d9430d125c344c30a75bc21cb91235351d0cb11e29c8313556415c9a8972d61ac9f11d4acb1))
(k 7 20 0xc19761943da222b218242446a225746699625a8d96719225a25a88a6a26e5553929a13e11264a0a0c3334849392ce95825c5dad22f4598952ce4e51d13f19646d4511d2d4192414c791159cac935077474968bb13e2947f11d1922ec5293907b0ee3245da222e44189b16a304a7))))))))))))))),
(br 107
(br 105
(br 134
(k 7 28 0x1074cc9b9521f44689713627c27d250e223c4885b99649c898948514bd11a244aa97512e1c533224978404b729c4751b12f28c342948a496e24a29e999570de498949210ca1bcab94f2925057d22613e5198209f4045184998232d6b092a523d85e8a5a524385b8fe12629c21c979630a5a665655312916c225212a44b8949361fc2b6978752aa494b59012a24897609f2f4c3)
(br 94
(br 128
(k 5 14 0x8716e564248ba96a2144f91309332c2bc4f9431965644992d2962d5491475c421d6709342c4a45d)
(br 90
(k 6 24 0x13e097a7a1acb88650ea21c8f10a59c459763048992711b25e60cb39592961946088b4a417d2b0a121699823cbb48421c9b20e1ec57895)
(k 8 21 0x13e2a62b29986189313e29a439630aa25a99a8a045224a38b618212656a5615a248a994f4841ad254a413e2bc47a5255c8992709246c978998ea5b89baea0f242851d2b0a91862b45086f256124514af1750925b860d4516c5d4aeb1e9789592d12b49ca991d27aa083c85b92b1362bd2f09721c5155f22649c9b8754a42dd33056aa256c9e8c31434a4be92724a4744088d8ca908999290de51c932ec28e06310e42a5e4cc6585496e24c1d52114512f23d25073284bb13e25549023cc30ea11e5788726615423c5796e5d89f0ca23a40895a5241caba221964bc928610811ac32823d3d1964991107925e3a854a2628a9089084ba5e0941987706b54cbf8978570ca60c238670ee22d6f0a3aba2051308f53cb38412b423c4989725417d2b127075444959251221043993325252c2594508f254494a59472922b46092631a8992127d0b)))
(br 144
(k 8 25 0x12b13d4b45195110726e1529799615a4bd572924441165d8ea1222a52512741421624cad26e1dc3a94910723c951250754a5330bb2bc16e8893d0bb1a43b90b0a75144447b15e5a842c9693720e28c539492fa1ec438af51449822c5488125e2a96e1f42ec750ad254155110ca414489120ad4bc24a4bcb72a51b0bb25a55c4b92729224e859862be4dc444bb049abe858a9a5e1941968593e2aa2d493a662fa29eb98aea2242c9792d14b2d4204bb09f49d2912946cc1)
(k 8 22 0x11d254a59672b216e9784ca1628c9982648729c29c2d08ea5e574aa90b14e4cc2a8a306a3043085aa7a4084288713241ca7861282554a990b09e2545190115e4684093e1822148908117624a8592609794e4f89504dca74f45d853ace1bca785d89ea6e9789eab2574810b70fe2a52520a5044dc329251261c453c8b0fe5acc89672b2414a0a8a26e9386192f13e3984dca722412aaf94f1491029788725a1dc5085389f25a21c5693225e0a74bc9530c4f421d2f2ec32655c5d9028884aaa613e2ba161822044f9651464bc4385b8871464bc2484594e5084a96a2de21d0b0a12a44bcbb0ad286a785a95e94826c5b95726628ca946d2b))))
(br 96
(br 133
(k 8 30 0x25a1125e89095247847a5e25e9285692f0fc4bd1112115c12e4bc7329c4bccb0c62220c22744491e6189312f04b91e2742689352c5f1431b637825c930e632c6184b96a29c7f14f09736c3fa5212129c4e8d52c268cc18908951aa8e94f252af8a78bd25e4f84f894a9ec38539451aa5bcb08db29ebd813e92943242a58c322218c39ac612d28e4f49725e899230494732ee52ca7a5e18c3797f2be22cbd89d14f12925d2116152436d47125604275570a935412ea796f2be55d530a91251026d9452523f8b089f44d3309717a0c92f49f11e18c2795920a44d3709e92126c4a8d528a17c3194725253c604a74ac214409212e6152ab83f0f6534494a48951b6658548a4ac2538b296130c4ac3496a15a2a4b2a524dc6a89793309e30cb78a48921b4a78911572a45749f16a4844bd292561026d97a93852cb792525249c95a5e17b515210bd145174ad2a61523f82b92123c09e2e9162744851308b414bb)
(br 98
(br 109
(k 8 30 0x948fe434472fe1445a97723a24649c3b9472662654f09919c24c5f07b4bc24e2b9130e622c8310d18c428690931d4b7812a2743d92b0da2d4a34a4a49890d6126a39130774bc624730d25bc4bc899592821649591d21a2443aa5a4142d51110a4f88691a1bc51cb794112d0de4e8ab87f4cc28d4b27a1062d851c82a4e20c319132b21248392523a4584ea52444b709796e1ec3788d1264d827c5aa521742447b0de26c468992de2148989d25c1d4b28ca13a2244cccb0da5241dd2f0ca26492923122234b78ab96a16e4284ea5aa284b49f1225143b96528e574c08571361f4a588910a5cc11499097aca4e899a9220c2dd571334343d88d19624d53)
(br 134
(k 7 25 0x15e8388383584d2dca491b52c9695724a1264882551d15c4c88d11b18c5947b0de1330c65ba5e5ac2dc57a4615d24c4bcb712290854caf28e48cbeab614e2bd7512d14b07749cb72fa16e918398632646584a89929651c458b729e4984b92205d59c3385f30260c1584d0b625c3084f29622c3192f28e469461234bc5194b2ec48c5b89524a27d13)
(k 8 23 0x15720e12b4a42bc11690aa68d95f12149c8988d92b4dc475330570fcb70930f622c828be12a378519aa16a1bc9907f15e4446aad609594b28c9396e2652f0af56c49c278979462d45d86514ea38518af4fc54c8d0949462664a82a69ea2227e4cca28894a44cd634ac6585044f5534fcb1aba27e9694715325c42899a3a057a529591d1964dc96a961964b494a4e0574dc444d513a56d05111524286264ac8852de274c993316a194a98a74fc4cc9b106978518cb44c32c1d4448a312a8884489625eae8b7a3a15e28d3d1331bc2869492f2225b8399262141bc9d12d51482a424f85752112b2dd23)))
(br 93
(br 130
(k 4 12 0x12113748c4d98124e354468c315e5945b947)
(k 8 28 0x1234cc8d82511e4acad87f0b728c9493f12511e4984bd3315b48c9489ba8a504ba865484524c305b94518324ca90ea9e821422a4219492895a8e3549f88d22c186909290814451307712d2dc0774b4b711a30c4883b8548d628a408c32ca25c539255241dc224b728c044a8ea48ee27a5e1022dd210c352c13a5192d2ea67cb298f0de5bca588f24c28d130a7a82458494930aa9481bd2f2a66583288d2bd0d08f0852d229c5ba5e17c2dc3f0c315c398a285714529d3d15248c29d5b09b4cc2a4af14525c1ac4b05249b2524352f0ba2a45792b0e64dc4783aa462d2af94f16e20cb19270418ba25d3311637813c4946f0be978af0aa25ea58752443065a46a8a3a8a5941752924e97891a6609b28a9798709e2b49396f0fa2343a8550be29c4b8d622c4bc4d85524a16c1ac7d1060fc2f8851165b83549b0ea17c279223189308f1260ea9194531a2dc4fd3d0a727a114c32529082f8b744cbd))
(br 148
(br 141
(k 5 15 0x28c4a9232242a92727e112618618fe51c255110af1962f4750bd3545a925)
(br 73
(k 8 24 0x13f1851aa0e625661aca13e549461529e86147313e57433a4253cb7820e9f937266585671fc27c9712b20e12aa78a3b1eaa8a3afa266534908619474ac4fd235144cc594a349420e4853326e4944796e15d2429f93d2565551113f4b4514368d52f40a34fc9ca8e2dc9086f12e27c8b07305192a27d2b0ba25c5389fa420fe5b89988b2f44fd231d417a99a261330aaa789e9852c21f4549254fc3d82829f94728a51a565bc2549b13f444968bd2266d82de4a84aa4236c4f8e632686815d532661a4109550a61ec5189f22c15d4f16e0949286d89523c2245688d2e64b41d5532ca57ca794552caf)
(br 87
(k 7 21 0x65061296515332d650c4bc4911e21a266b789729e49cae88f36c514378e613e46850d2f1ec27c5b8db28c16ea59271b61844b88d21a1cd5522409f1ac1bcdb0821a49c8ca324478b72a424e9990726e5542e88d1465cc5b8751fc16e4a88d28a4ac3da460de1ecbe96b1922f49183b11e6549f8652b4928b5)
(k 8 29 0x1462864bca096d28a24e8393308128a4bcb09525bcdb1452b41124bca312e61840a461462e8630de1ec484485454b40a325441d450e616ca584aa424f8274c32e6978570ba0b68ea26628c8932c4d9b651c9188d4fc5544aa1a1523492b0a324627c9794d35e4b4b788f0ca1ec99a2208125ea29372c66142b9270f61164f8c32262549197a2661165e90d06a0eeaa96e11325e9985a4bd49c3a8771461fc9f87d12a13e8885194b4acd524a0a993f6b4909b651cb50c90ea50c514bd0de2d41969787f4849981ec390de96897a8e174458254c328c17a4848b2dc28c9c8972ba2ca97a2224e2f29f92521a58496a4628e52c2dd334aca7))))
(br 130
(k 4 13 0x9192522246c6da5625cad89f10a2bc908cb)
(br 153
(br 87
(k 6 22 0x12b246554a189f09f8e6888c68a9aea4f45d12128c435651235849308a0aa926a99231d45a8a989f51448c6f1730ae6d8b70921948d92f)
(k 8 28 0x1b69091d55c968a493e23a2be5bca492d4354724a126918ab8b285baaa5655f24a36ca49394ac54d070354932a4b284b2de15c6d84293e4f4a194d4fc44c2dd2d0db32cb2afe1261aa8e88927e52c9ca9e0fe27c65a4e0a349d2f020ea09269f88111222c3196f2fe077504449b6474978e612d2dca38730ee4bc918931bc3541cd2b44444d1b0d508b474bd06b0a9926564a90db28c28d1110a194388498fa1b6bf86d8de1969789525c32c4b84994919628c53c97a42548bd20c27c4e84929a53c2b84328e0662547f0ce2248892f16e25e5188b12e4d888825d1123aa9863095926a38b392148c27c9197a1232746f25e5682f87f13e5a822c4305b9461944e85b19625c3997f17c3792707f18c1cca393e28227d3f06f0c60fe9fa4604f8631324d93f2461d41b9570be398b7196222518974bca7))
(k 7 24 0x4849785aa9213d09e20c9588b13d254868cb0c34841bc8549c51ca30a306194627ca19632a695a2210227e484479632965e84b21a1bc318a386f0f69386b13d28c4c8a91164b94e1611861352712a6d84dc3f89f28c9f92522236ca789720e498aa98125a54d1303daa65788888324e1a43788517a1ac24c8148c4ad1b)))))))
(br 93
(br 94
(br 151
(br 87
(k 6 17 0x448299230662442b5431244182d0ab0ec3281d94e10a2b85588090a2b42d91e23410a5b84f06a29c349250852444688f2a40ea5b8f20791bc4689b11e16c73)
(br 91
(k 8 19 0x7910e1dc35921165086a8a318c50309aa2491214518c8509095211462826123284c79b725646c428462a619890a4e123236cf85b2de49c3b91e10ea5823cb50ce5743086f10a21c4492114e16c8303b87930608f67ca10de18c1e4835ec5ed7315a18420c5b39e4ac338a623689831818ca90ea1e4890a620c569bd0772148986b0b64853304f0851241982490e4a4868ad15d08550c998a7252408751420d250c2794b2a663c3a96a0c61846f11e20c9b)
(br 106
(br 85
(k 6 12 0x2145cd3311e124928b506307313c13c6f17b0ec23c41aa64ac9103907d1122145d25c1bd650891064cc3787724a8984453328a468618358650d2de88d0fa2148988316a59487)
(k 8 29 0x1430279120c63487d2161cc4094e05d06f22413c6910a1ac492a60bca59652164d85ec5b2a417b1862793642ca592727e214398a90ea57c19953256488122cc82b0825142e8672ca2149b152224168610a61cc7706f14e41825c4925648c3b89117c898790ad1361cc3384f1520c31245487309ebf9650c30e650cb285390a19c4d84a44c418378ad1522d94b21c0d609242827922594549360ce2888306b2b448c5b21649c1bc3192729c3f04b8488491124dc3392b2ca4d98614c398378a70ee16d2324e0e6a58279060de549130dc0de4d88522649c8e8830aa16c1dca914e47821ca708726c208c689e1443583728a44c3c8ae07510e0ee4092e122548408fa2a653827a160baa784da562862b8792d425a2c2a487919616c4890b48cb284dae614918cb512e0dea391115a54d33))
(br 153
(k 6 15 0x12129a54d1b14232d2318a15cb28228ad51c4b4b29492422846593d4942a6918908ad2ac948cb2e25251106f16c32d0b)
(br 101
(k 5 11 0x21609e378831222b4a59530c49131062444f2364384848728a5253f0911dc44c97)
(br 72
(k 7 26 0x18f16aa885d216154a396d1062a65b5490e4a0890a9a12523c4d2ea11e3a84191207551cada5a11e8689590b25aa288697f0555158d09b16a8085448514263448d4d16a5151b1252169e84288708526c3e85f1062a43a8428ba308c5)
(k 8 25 0x5252312d2ea4dca685d54c948ceab227a2d53f08f6dc4a56715d42c5ed0d037af6898a2a5616a2ad270850ba16a52d9d13f15323d4705d4b44f4408ce186378c8a2621a524a98a125a91816c16485092328a156456a4a13728e16a5d5532b2434b291e18c16c4744916a428bda160851dc418de23ab38a2a56b48b28b515228a2d44b8a91232b45cd891696cc871450dc50891a9a2469ba3615a5cc5a99524a4a424e91b3a2a28d8c5216908438a98152de435750ae5948988e9472264f49395d2ce4ac9f90d236618908b51041865ab1a2f64858b0c30a90de2851b0b6a481ac8f14c1d4bc93d21a4a45d06191ec2890a1610a4f4d488d112284ab0870b510a6185a9422a6cd843b0615c8584295610a30c6306f484b2ad22d262b1e2f623c8d96d23a6144756911a114c68790aa1d4508508792d4214a71213144945aa7e2422d52d1212b429e5aa524f511)))))))
(br 159
(k 7 18 0x16c5351115344c2153328e1aa3c9270559371425954146ca2894ace09330c21d1119c5e4a6a422525148885b28e4cc9095a25259461a7a1864a418688893266a99472ca59ca58889aa1948d9452d69288991113d4cccb08d0b544c57d21282564514c51aa2f680890a66918494ab2665042151112148caf)
(br 147
(k 6 16 0xcb2362dca08ad1562bcac9290cb24a908658479aa4842f91d2fe25c5791b24a3589094f18c4845b8cb2b250c6a9235242969492124a2bd0d12324259492845a162d56716b15e2ad2b)
(br 155
(k 8 22 0x2465640e649aa607950c2ac1e4b524250cb1aa648c3991b23c1cc1d986126b786303312353c8712331e138c78af2464444f52126618c6a8be0a9a424757b0af4ccac94957c0c3444a68af0a6bd84f282354a5804c8f2dc438cb24646c318d6088af6908632d651c8d95d29a2be8e8bda46434ac8de2be2d4908ab28625cc397f2364ccb784789e89863c398de13c898872d642c918a293324250d5f1432442bd5312332c5a86359c4f423442a4a244a296b31e53c53d1b12552c5a8d510e2852b)
(k 8 27 0x2a65145696729221c27aa996f0a2214868912460a898f48c19d772528d85b99625c54d6f21615658d11055a3662a4224d4f1214b451c90a561412525249e857484be890a2263cc196b3264b4c389325657821d4f5ec2dc6194352c24647a4a17c4f4a094529624659d0b2a6296a196f15eaf85151b1ac0bfa5a5054748ca1ab227a8981e421453447491a361e44996e50c40a4227aac88d28e32c6a9452caa78a6afe28a68d290be52c48495abe504898378d642d33)))))
(br 134
(br 98
(k 7 26 0x998968618ab12d154238b2a7e1fc8912e1e42e94625e24896a4222cb789b1dc2462ac4d87f2141c8459233121e4388d546c5389d0961bc61085116354bf8c314e5244d0b60ab12e3b94b2bc4845188714e274910919463542991d0de25c5393732c354930790de24c3f88b234156244b191b2a23b92714e28ca587f1265fc48d3f2524dd25)
(br 72
(k 6 20 0x1754b41dc468332965049092d121204aa925196a484393a152354931162bc28c5714915e554498479aa22c3894d2ac3a8c3)
(br 68
(k 7 21 0x16c898428fe4bc16c770ab1472d65442dd6530648cd50b627e4987d11a5183284296ea2896a4211e5782dc851460eeb38492745848b08b15e48c20c898de194478a310e11312f2ac852422bc2152306f1aa2686a8aa23aba89791d2824ac5d0d51944395230c46a3605b86f1dc2d88f1142a8a709e52c618510ca21c51a9a0d52aa5354908a40875)
(br 160
(k 7 26 0x850832ac438615945789312f32c12c2ac5b8873125845792123a5482d12e11421ccb126236328ee1472965642b89308a1846a90a4586aa6e154248978ba0eea684ac51d33594578932340212744b85f0b223ca487f14618c458512148e8490ba24ca68450aa2346a8611f432c4ccd55541163888718624c379372465acc2838b1214475)
(k 8 37 0x4cc32c5704293314613c2285492d0fa144408ee25c47969594b882295e164ba8490aa0b4ca8968ba2caac8518c625a90890b1e061514278a92b22bc2e86f14618c53996152204654bc61821d4b19e2e6a385b2464cc9b92108526c2e8cb0aa8e8968ea10e214659aa0579334bd6522663c518490ea554c08d523432c4fcd5242498548d515e133146b28592b213cb89952421242e8632ea146468b0a4a9784694e2c2594ad92714e52c909512aa4951d5240898ee404d69214bc850ea5547106a865584248711021f44689ba4a24a57846a5e5a411e978ea4852913f23a53c6a91324e458a283b9690772caa298f2b69796b26e51ccc9492aa29c3289325222d4d)))))
(br 84
(br 149
(k 7 20 0x29e48c678929652862dd2f1534f42145a87f11a1cca114b4cc494918c7a5e51897a7229210ab2a8212f5950b12527a16ea2a5215650d2d0a310e1029795a2ce2dc5695525242c918a12742b48d8ca13727e42c3f89b1745689d2ca15a3294f24249815921c5ba9222c9492d1263182091d59c57c4fc5f0d64bca31511224b4b5097ace5385ab6a0f228c28c934cc4b45195a6a89f92314f50c14d1b24e4bcaf)
(br 144
(k 7 19 0x408ab14f27e4296708521d1b24e49496891892a8a63cb98a29960de57a5e1792a2428cb2524f4a30cf10e10ea193d24e4cc4957514f42cad02bc890ee44c3e97329e5f48eaa24cc928a2a5a4f49496e2be54cad90b27a33c94aaa2a25cc3287709a4f4569292d40854749190b50c93)
(br 164
(k 8 25 0x1569c96157cb29452ea4b46594315923c858a9a4a10b4953d26611d4dccf16723a8d849ade0b70c2554a32ca4046790b2664f423d432365bd411252bc2dc6790b52c5648d9252964f449a7e1516144e849d5128e6a8a8aea64c4385aade62c9b96d2965948d95303b9aa16e31e43ac233c5588d07a10e2ac894746149191d51435493a16195584ac96514e07a85927494236a292511a28c585752da2823b96f11b594ad9274cc48c6748d92724a32c96861202518b09251aa0bc23c832de2d85cca314c4e9531414cda910b28a27409eb296a9e83788509d31e23c872824da5e2a636e9188d95b145544b2a3a58c2dd271164fca088ea96185214a5a5a2caba842ab214614697aba25e858a2a7a5bd4f)
(k 6 17 0x4bc92a52122938792ce52c8985596326ea08ad236236354c791348c4bc9987f29648c3c95e0a75ccb298f11e2446a9022464cc8993d25e658998aca464bc1fd8f13324a4a5650cb244968978ab2bc23cb533c49487))))
(br 80
(k 3 6 0x4f450d050ce524a5893)
(br 87
(k 4 12 0xb702ea3a4145694124e1e46588f0d233d21)
(k 8 37 0x2dc6787148525a1134fc53d2b252634b68a1a5a46c99816e408752d44782d0f29e89eaba16a978cc92d2aacaa2214f0b29e8852524bc96a9a222ba84294d0f2a286508141402baa21c4ae95929a524419332042ad3d2168896725a46d254842a68896f27e5254715915a414a59aa09f90a53492a4223c53c3f9221549694724c09e4daca0850934448b2240518674848119e1bcb897d2be4ccbb9652a6584a090b28e13c0de8d9aaa491327a4a4b59390e224c5692d12d1512665546192d27a5046a961272a496528e44cb711e4e89083b88b05ba424ea929386793303a882aa25693325616438949112665112ba4f48e9294dc10a4145b95525a4f48992926649c3893f2461a421d0b2824e84b09d116538978cf25c49d7d12f2de50cad9332524f48e94146c204632b244422c5d2ea1029288f0fa1941844e8a324c37892885244cb14f0de1fc6791a0fe1aa3792710a29c4445592548451d3f0be32cc5))))))
(br 87
(br 103
(br 65
(k 4 12 0x2150d121274829232724943151116a234488a1)
(br 145
(k 7 20 0x145079194c086d83f214266a4a720ab0fc9b0db56c13226d7316a494888e624a21a9faba26e5046b0a910d4bc5aa022b426c559512028d89fa5211b136559290e22dc54d5d0ca1a4538750ad90ac082c992152488b515a908ab8be94d2721d441062164468548ba498978359b66ac2d87912620e869834ac23505)
(k 8 21 0x24a5cc8295f2f655d931b61329788ea92256c189f89316e60c929374344ad210db4444347713f27a52c909160ad4f51b06912f4fcaa88d29224224aac94f4344956b0349969486490710c4a47b16e24c27e86a6e2363248b14f13d126435572d64e4a086b2aa4a441d6f4ac2429f93e1211cc949411294fc5252f16ea584f51b12b27d051452b61994fd252aa52445854a9624c9c897a3a53c5b9052826daa60f21922a4928934844f9590c1aaa2d4b29452e652c92a0e2529f8949250a916a90a5e25e555490b98854bc4951b12f3144ba1a11b60c4a52f2be8882d494ae64fc4287321a494435571261964b84b93227225d1136d33)))
(br 98
(br 94
(k 7 20 0x16e2549e86b0e64fc5389724a2661343993f23620c4b8a74bc2dc7513724a4f8b29330212149e91d12a5ad0704ba5e4847b01b842a7e524b59561d45bd2926e13e39a2211227e42a4612a2148d07b1e412a8887914123a48c9493d0ce8392620e46c5ad2311644491)
(br 134
(k 8 23 0x1461061922dc4b49f28c2dc2dd292aea993324629ca4a5e14616e1bc6488914e5252f1641ac2dc998c910627e91a5e544a493a1294bc9294911a1bc9187f126348448c22525144988947428c3245ba6625e918930dc27c5194960454c1dc9b10615c6591b24a1844291d0b24fc538970e624c7913308d48c1c89324427c4cc2a2428518e25b8c0aea4482293a1849289119223a49a42112514a492d24e4fc928cb133214648912b22ae519162be28c28c979372961d4b71922441cc32c7125e234244a32be4dc9f08b1744cd23085122234615044bc4bc918792dca89290b732c2dc54c930de48ca8a0e25e2149f0795d495)
(br 145
(k 4 9 0xae92923a46c469451514fc82901)
(br 144
(k 7 23 0x9b836a520654742144748b26e25c5d24e4fc2dd4108a4149295613f2ad2f0459565a82e8b71ec12a518f2129236214571d415c9d13325649c929070da266978790ea25c2987b0e6378910950a321406d25d2926e1ec518b72ba15c8294b10a49c20a979564489108557c4149d09d1cc9293e1512149988b0ca1b415d54c8527a1b49998f3068384aa5213e4e9051224949309f0b25742286b2b60a4474650ee4f4369050ea1e49b89d252104c9)
(k 8 19 0x26e4bca1a9626eb784f8ca16e4e8b996f22267cc79831464bc4ea0e2665588e90555c5bc7708885726e4986f2ae2724cc8895720a574ab25423a55a4e25e2aca79ab2fa234649512de50ca981b0fe4cc29a360932ac4f86d24a2ae8892928612a0f2ac9050f6b792f0a6b589781cc428bfa6e4f88b4444e94512f0ae92b20e3893e54ca58509961e5290a30cca082452f2e69381ac4987f20e54c1c43583892a284730ca26c9f0f2414339730ba32c29ad646d3f)))))
(br 90
(k 5 20 0x952024f40951dc4d91b15a4e8a10ba1652909d1d436c9911e214418bd14e47445911)
(br 130
(k 5 27 0x2c25f49d63cd78652ce5bc3993f2b22b4b991b11e9385f4a357c9b9492a64448e92511624c4192f)
(br 101
(k 8 29 0x16e0b74349d27e16e9396b0f615237a5e28a9187f2ea5542dd4b2b221a51823c4b86b1425d4be90a0ca548429232aea28abaca50c25e35a4e4f4db0a91491ad1d0ba1b616e15d48cdb2b28093709f4f4ba91b1924747522209f12e08a3d8ab16e4e9110e20b28a31d45493a8684e9421642e8834a40ea6d9160a914529a12e429b64e9711295744889494216449c6d14946c3791d11627e52c9996f11646c4bd4515d4a493a0228a2e9110ea448286428b7236574c487b27a4e836d295143688b2ea2452104844ea524f84f9922dcad24a08927a1452742444288919533222474948918f66d8732422b43248b29c2a40ee3487f0db0ee1c494873106284ab038a524f8868ea24eb593a444378a706f26495)
(br 100
(k 7 23 0x9b86d85755324c8da4a43424d2911d1b65489790d1bc494b71332ac3b89993e5043690108a2744048e90d29a5744bcdb08d4944e43f92b1b614e998a308a9485588f445650cea4a918695331374a436d2313a1dc5589f08a4055512308f46c9c93f2561b69486d94e4845688b06527c234bd0db24c36d2526e0db24294b3aa28569072724449392b0de1ec5b8ab11e2226d86da5e26649c9d23657485)
(br 146
(k 6 24 0xad55cbd90716e1b4429211220790ad474b294928a4345594d10625c932464fcb892712341c9797f0ee9991b2f4518a1)
(br 84
(k 7 18 0x25e36c9521a4841e44186a5b8ad1451942749913313a1144f8fe12a41c32a3a0b087748c9591d20e1e44796e5748d95b09d4bc85055ac21b45e80d61268392f27e46caca66244ab214ad82acb70ca9484293e2349e8ad224214a7)
(br 80
(k 5 14 0x4281463b87f2544480990a2b48d93a23c4a45313354c4f883)
(br 76
(k 5 23 0x28c0794bc3094b15a41c6b236095330e24e9370b20ea3688f2864f42152b13624c45895)
(k 8 31 0x48c939b699853146272ae81fcdb1d49b851a36282908ad11e21a948b7a5652ca183b1651b49d27a1642668693d23a444939290ea4f84f92613d36c13aa1a9e5d44cc54c99a528394511e2429b96b292434275570ad46c225591892e6514ae88f12646c428590a31e413a94a0e5249c8348ad4f4a893753480852c3087526e544ab8850a343449cdb2d64e88f272524ae92b27a979110934740c225e3593706b13cb69532362b4a295d2749c92b48c9510624224c8b00b7604a0aea27ca69430e625d332364bc46d6b2145ac7b27e10ab284d12f23c4cd3d0db04908f1b52f27a16c4a861242174888ea10a10a8d89f2a63284a91a16e3c848c3da2253849a8a24683824d3316e4bc3d84d2d646c48c6d11e56805d246ce9912f24f44189522436c7925aa29332ca27c1ecad0ad24c23c328da0c25b856b1225e468c28d21d4b09112029497a2661eca589311e1743c92115a5148893d08f1d491)))))))))))
(br 84
(br 100
(br 128
(k 5 13 0x1414344ccbd28a24ca18519b628a1534cc8d95f1328e95d13f49c52d0d12744c13e99a1665929)
(br 78
(k 7 25 0x28419e8d84c8fe9f895a9620c2148b21644c93921055a4228a9f89511b4f45b88311629c50d0b27244c93aae20e264db099aae86842846c6508a50ca79512bab282d35a4dcbe93908da5e9e8999b621a3f8551136544fd552462aa9386d90d2548584a885484cb)
(k 8 28 0x998a10db1292464dcaf86f16e42c4fd532ba4bc5687332c9085b8db28e48c948a32544d851a565384787318429d5507f1dc32c9390a25612a5953f12329c8990b10a27e36c27d1d28e5c4859232420a6a98a99071074ac6d89909528c5b8fe9992608b1b6999271465591b032921494458ad3025cc298b727a41c8591d2ca4bc5cc1548b1361961ccb994115a4dc3c90a4bc9c8a9a0e20e32cab16e9991309fa4a242a2a3615a1364bc9190a2ac53a5627e1166592f2262841a8871dc44cb294123a36c9c92b11e2dc83926678484a288ea4a999272362669786749b94132c4bd654a424c9505b8a355c2e92725e46d4743429ca383b8cb4ccb582faae1963794f093a4a478938cb4bc24cb720e46cbd)))
(br 101
(br 94
(k 6 20 0x15623c24a4b8ba0965386f04ba8a4952907318c2154b15f2dc29c8b0329124f84bc559274a46aa7e29e41c368912a22149e92512548425d1d2ae1bc8998f21623c9304590a4cd010d548c226429452964f51b)
(k 8 27 0x12e12e4952128618c4a90b25e0949b628286a665f4a482669784525d2514f1223389ea160ee25e4b87d0974a44a89d29e90836d572be53c2052f474204a12ac12e9089d25e242408950c6264a703993f2525589f8ce216318a729e93855a461334fc9488108a2843791d24e29c7f11303322667a960de2669789320c5ec8f13f13f4bc8e867a1a52c1fd2106636c3c8d527c29c42c9f16c29e5589f31e36c2296b2ca18c9784fcab1aa9489928c5f44b93f0fe0c6a08830ab4a451894a468d84843793e13c8b09ea8257c418930b6564918ba83fa1a16c9e9652b236ca091324e1411a44c89328a354b293a2ac1fc909591022ac9e92522620c4994f2a6c1833aee27d3311b0fe24ca989f24a9485dc869074cc36c9391b1aa9489394e4592f2dc28c4fd130f21549e9450b731e5ac2a8db4bc28d2312f266ab8215135545152921652d01))
(br 94
(k 8 26 0x52c4386f26e4a45689709727ca793f28248c1e5270db12e97849936126308569122ac1cc3c94b11324c266434ae8730b62d4378ab2d631e978774a42250b07349c9292e2b42161bc86923126449360ba49c4394e6a89784493e24252c9791e1169f89790a1aa2ac4286713e24c9f89f916998d604794e9393f0974dca78af9371361bc238ab29e4fd5709318499836ca74bc4bc892829e82e6a289324e36c90a525d4ab91d24652c5a88541c2f25144098f06a9488726e48c4792f24255c5a9250b62142864594e5b8a292f2c217490a3625e26c10a23cab0de22cae8d627c4b95709b29c6d84d0c224d01)
(k 8 31 0x3b95611e22d1b092a5e9f83ba5a0e446d0108b134948ad12a28433c3548729c4183f93649c518116c9923274bb8b52a627c48d450224949b86b102474418499aa09d10227d3311250c2148b1aa4dc4994e126484b885b0ce5f4af8a125a5dcc184f25627cb29271b65654f06f20e1acac9532465584589d4f441c6a93715649c36d2d4a44849e91e2661169692b2d625617c9b95720e23c1fd2124c204db0db2844754952c1292ac6d90d102355332c64dc918870d644ccf0a1a9224c6d93910e44c94a0214910a458909134cc4f4a193a24e418a114948c94a360632ac899432a64ac2ac4f2524b45389f11e224a58809069789682049992925a9794103f90a6a94e0fe49849a7a12655c9e94910a13d4f0999264f84bc892ae5591b11b2ae49ca883f2aa24c3f88d8279272ae50c998b514e979555244f95d252808948a736ca32dc524458d514e26c518a124236c97))))
(br 128
(k 6 23 0x16123653c4d842c8125c4f88d9222369488b2e212e6a93309f4fcbd0f21c44c863c858870e24dc4ea5e9687f1464e4a2955)
(br 109
(br 94
(k 4 13 0x29d2f0ae57c8524e1343993d2522dc8394f)
(k 8 27 0xab84f92120e13a9392512f204a30d627249c7f15654c49c8b0a14746043184d0eea496e1cc284970a125e244329132ae9f8938c314e9184cd2f25a4c85088383d92710e518508b70a31c52d1072544bd214a42dd53093a5a8e838aae2ac54d4912224e0e6918871161fca396f12f44c269320b648c6507f0b74bc4bc4b9334b44bc50a521c41e4508c30aa1c4a312951cb889c92a4849d31421c458ab12f092a5e5588b0fe51c3292d0730692ad1d12f132b798a4280da524ab890a4a4f48e9561443f8451861d42b84a5331a4c18a70a32843d8913142146513311324629ca89251864a44a93d29a9f894a9e1ed531020ab314b744427c2ac318431131cc9714229c41887055aae4fc508a72a6458b713351c54d4b09951425c9d0a116e4b4a59534a40e6388990d620c4389113a22c7f0b74ac1fd230971ec8399e13e4449494f28e26c618a28c522648c9913a49d0b))
(br 94
(k 6 19 0x459491854bcb3a1648491831a664ac2f84b95927ca784b89b84baa62550b2869e851d2f12a1e44388b4fc4fca394f24e19c3d92b2429484bc9710e30c9594f13627c9f8999422ae4892944451c26d332dc8391b)
(br 133
(k 5 21 0x4bc4953329a50cb992927a2969689b1869089d1571fc25c7b26e51c4bc950cf2b44ac56a4e2224c8d5)
(br 144
(k 7 24 0x13a13a3b9110fe24e4a89b0f619e9486d09499e5248b12910aa297304b88b2a6679272969e84d8cf2a25143b8712528e88708320e52c3d88f12f29ca18a313a4f815a9999e48d2d0a693d204419450ee2dca186b2b257c3a94b25e4a48e89b2e628c9392d13e6188889493e56c3b92713648c9783892a5443289112941c8d891a8a0eaba93d1110d40ea88a4a0f22e845a92274c5)
(k 8 31 0x9787524a134348a10ee16c3289b11652cb6888a26254aa9450a312a4f52914e49cc5051a22254a594928e49c8393d29a5144c8fe2b44784b1aa25e09493e518a494352cab8284429255bd1b12915651d3f0b595f1225251116e4ccb994f04fa66a39452ae54ca5ab209f4fd2f3142366285093e938978be9581a52907225c9395529a22c49d2d2e208b4a42529693e2646d2fa44cab93a0a723a4bc42873186959020f225e25a1f46a8ad25c4385b2561e45088b0875ac2b4398fe19c47a7e4742844b9132924bd4b0f655c8d88333c2aa51ca30a351523)))))))))))
(br 103
(br 105
(br 131
(k 8 28 0x25619a2657d12610a2429781952b4749c88ea9250419d551c6126868a12a4194a512b20caf0c6204889471b622c4448f12119a1d4a58339b652426e2a47194e2a647853a428e84a52b444524959aa1aa47c8d9371522728e8fa1520be6da5e1263d87108e91e4c82528fa421c43a84b0fe20c428a1222568a595e5a8958e312b32661caa88f2de53c9782c94a4cc45a523544993719a2525488893246c9087195e0af0ea20cc08931165546aa56494514a529a524a793324246cb88cd43452451c549b61528d9372ea4bc4bc54a1a292264cd22214257854a428e8a58cd10a4bc8895a11e2a44093929a494e794b2c6214c59450b9a52cf93313946c2b8d50ee8f96e12b4748692f28e2944088b1b628a9091126c2b45a885236474a093928e2bc4c92b11d334c3)
(br 143
(br 109
(k 6 18 0x3d9520b319d25129112284ba9332f654c53d9f14b494b70c98b74949997b19a2057d0a9054a8a92b0e24a278478b74e425ea785b86eab8598e624a2d4a587519a2a45289f11a24c489052ae1cc4c95e14229d11)
(br 144
(k 7 22 0x11e5a8b712612616e8884f204618970da2bc4dc9f0bb1dc554cd08f46c2bc8911a14125e5d89f256204a90a909f2cc468971ec5f41353b25e1d49692914a1665b8bc9672a6409a90b511ace8be8932a261d3d2d217128a97aae12651446ada28a55d5505496ea08928b512226e40a221662dd0506520a2cc999410aa1225a96927a27a3a85994a4951b0bb081294498a716a0e24883b93e13e57897534ad)
(k 8 28 0x892a42cd0512659c618af16e124a68712224e42ec850b725c15e44425236488a383b89e4c85494214b1e4378610cc2cc2dc792942a4ad02ae1baa62dc579662343388e93211ab389da722368888910a668a292522c13d290ba1aa51ca597f27658ccf8af1862dc4e43c88528e30c9996306727ca70de24c3b85d9292724f51111120a5158b12f174be852cb3126ab88893922c35427d2f54c414498af1425448893925252c6192f46c2228d99a9585249291b20a2562b6bb8af15a97857ace5496918635913)))
(br 151
(br 109
(k 7 28 0x1429490619cab92114e474a487d24a1291048512b224b70b72a40da1fc208892665242492b24216c5396e214750ca2264885491a27c13e8993205390a4f87b054a525b8912d44ac948b544424aa391d2222845a85ba56668b79360672cc7309711219c598a71362a4468751321cc4f8912bc336959732d253ca08730c21d4948670f6484bc95b266534a489b12e16e2151d2e20ab90a5b94a4b50d)
(br 134
(k 6 28 0x40814a5096e1fc9097655c3891b0d21cc5393b24a5c4668508da0c24d86a96625c3548f0a10972146a8cd4742149586d1d41d47b08716623c3487b2764f84b8a12764684acb715227c5295e13e1b4c3)
(br 89
(k 8 25 0x9587b12b11d1fc9996f12d26cad12d54c8d9732ca26e6a88302699a4e4b29452365ac5a8831aaab888a8e0b527a958910f64b48711b2a446852d1105a4eca89412664b4a691d2ea124929851520ce4dcad28a0eca10a529c1d46a8cd24214254c968612422a4ba94a5b8268cd23a51c88855c9b99a9d90522647815c3991b1c4a28a90f62562b4419052a64f8889362345395e0914440723352523644421cb523c14cb711d4845d81a48141415d2b0a11042d49d9591061fc5b87d13e1d4529aa11b4444f1112bd4908114b444594888d212c4d83107e16c5093b0872bc3996f0810b746c888f244c99)
(k 8 30 0x8f2a42496721c3d85a8fa1b46a8615249e8710a510a13e5a9214ac294892ae112484b704796a4885a9650ea59c2dca51aa55c8e88527a4e4a39114b41cc47a7612d2ec929612de4749c83f1221ec6a8850d251c830a925c16aa48204d516e958908e625c4489b29c16e548bd8b723ccd08894a2a48d8b72bc2a48d08f14e2565a9321022224a49984196a46c5b8810ea90888a0a24a414cd22610252896976222429470a75ccad11101cd7123a4e4a395a23c8288d12221c9f1aa25c669861520e25a85d2a607a5b97514a59c4ac578bb0ba1ec5ba4a102618990572b4a1))))
(br 109
(k 6 22 0x4e5291290ca5dcbd94151c8296f29216e8e953149272998810ae1cc4ed0d11d28eab8868652bc9089d9472723345790528215c214654ac8890b)
(br 137
(k 6 28 0x5698544461ca52ea5c4c08cd11a9b90b28226e9d95d20a5ccb296f10a5845091b1373544c88d9524949c947)
(br 133
(k 6 22 0x2960a516a1fcd511e174ba8b39769b9412664f42569ba921ac828cd12e20a5685091115a3354d13747461921)
(br 155
(k 8 23 0x7e888530b32dc354a908155c2954d28a0a52dc54a7a1394f49911d23cc18bd8d557451d7509ea22a484f51d2ba292a29752828d82dd1d0a94a4478c32222e855c8722251c528b52ba4a49d93349463cad0b715a554a685b9665ac4495924a24a2dd3b12b5045296910a0d288888902668c08892b658ca895d2a62940ed391aa11296975282564b3895a525a4a68949024446b09490e14266854a3a868ac96311e57c6697f2665445d8af2a647416a494ad9522cc5151b21a205570bcaae2d55513b294a492904f57909f2faaa8412565245b8712d44d84f94a25c294cd0b31363349e8ad4942048944521)
(br 86
(k 6 25 0x20a054a0a2952128a20455d2b28ea784f46c428a125a2429d8730a94a42cd3915759c358d52ba166414ae9a12b6534b18c34944f911)
(k 8 29 0x12910e256564488b290e5d4969aa4f4ab90d19a28a9089091d53427a9c93216e82828a5ba562849494b16a54c3a8991225349e82dc6a9525d4ab9054744d83b89ca96294829661054ac9490223a4ac5aa422a64b895a021524ac5997626686a3613d46c29646d2b21c9497311b5244952d09b4cc5284c8e324a2944299a1c623caa89725229c9693310a4e54111b2045242cd2b2ec4946693d2e223d11025c791b321c33a961c69e94929e5349c88f22c4cc47499aa649496aea11b3358313d27c444444bd8ce2ecba9532d65049c94d27a5bcb189b292b38252514d54ac9292d27a264ab94111eac89484699a1c64a4a29832ae354ba94b4753b06a91d0d54a453d1b11b2ec1b5110e226d2b11e2e82a45a88146c968bd91b3548882a51b5dca69631ac29c17653cd509a0ec2d93d224b189b0fe2442484d8ca204418970b722c3494d0e216e4789f222176528528d52cd0551c19cc3)))))))))
(br 102
(br 141
(br 144
(k 7 28 0xc913312f4443d9712a626c4fc929b5322674a592325e1d459aae0e223d6d15e25cad0c908b2ec8512f5745752b2922564948d0ad2a24bca9044b0a5249b95d256528a4a1a2d4294958754f42a45694d20e27aa8a3a112644b69890e248cca8b70894acbe95d29212e4290d2c655c6151d1924f54108b15d2dc429490ea624bf963246444598b514a494c5)
(br 134
(k 7 23 0x16e0855051d29230c9f8369132a2a387d11e25e508811790e210a4dd410a21f440956256b88958ab15e48c9d2c628e23cb31495d41562dc3d98d0922cc3c98a8083a9922a455c4dd334944fc3897524a2cc648932ec55c0ee5b8735044acaf14916e598a0ac616464925176124a5)
(br 36
(k 6 22 0x9e8732724445093f0a09492725995e1652bc6d0a51542cc4f18a08f2cc889574142dc648ad2048085ed4925638c3687b156314670b73829988503da7a2943587d1862ac5b92310a264b508f0f6928388ad2ec8e897)
(br 166
(k 6 22 0x2720d224c8e8c923c8f8af13a2844fc4095a4144749ba4a0ee5253305251f68c9195d2724cc3d91d44454c9f8af23ec484e96e598891321ac83885)
(k 8 24 0x2ae0a69989b16e204ae8298528ee17c9f84b15e4989989b16e2b8430b718c18a498a12e2438b7867282b18e34ac8b12b41c478ad12e4dc9192f14926604d4ac9fa4a6244ad6113a24a51d650ad154808959925d45944cd4927e4753908ea722b4b512b5b45242986315a154ba8732264cc9fa7a15a4fc5ba8224a1ec838ad5742d4a52a42948e95d18a14a5b85288d11e3a90516514a48cb897520a2ec8ea2211a9c88284445b27e5291d137544445390a55242a82d8ea14f4ac8094913d47c6491d0a52b4279372dc444c55ec2ae9191d49415a23423c5b4149e8569115d416d490aa15a55d2509e20a1b4495570d25b85245b15a3a8bb1493154708ea6e1265b9110b752427ea8aae24a5253d4cc0f68e91f25e5244dc9e91e29440895a7e27a38923123494b687d2d4b3)))))
(br 93
(k 8 27 0xb309325a12d24a4d8831261024848f2ba2e619c479471244b4692cc4b8892b4204a11792142cd4910514923c9d14f15a558a99232da24c224692dc4dc2e64b44295a40a5616e2565b52f14209796695a4a0e48e9410ca11439965292136428c62fe4bc338b711a2784ac810a54844b97d16a5bc55820c8110e1024d8930e62741c8972b4478478850fa285494442b408f4b4ad26660c2792b0a5444b989708f23426e56942594810b316e5f49b91128e2bcba8a152410e4088d142318b20812142e92b0e22bc6484da4a554918b31265d48e84794286888853c5a91f32e42d652424742664e8ab5dcb3a5654cba94d09d2cc3986511e23ea090d22c0734dcad11e5244b88516e2ad39)
(br 87
(br 159
(k 6 27 0xb50870a11265043088293a9b84e88e1dc1f89b27619c5484d8da25c44852a5e568a98ba36c2b4990732144948b0db0574445489725e19c9b95638c0874bc9943450501)
(k 8 30 0xb084d96b2f6484b325e5342a4774dc4bc9d20e5688b056a4aae94912b43422c434a9264434db10d2147189281fa0e4bcab02969b8c9484b30da20c2c95f10a47c5092f32e2643c9852ba5eca48a512e41c3b88b4442b4959772be4949790712f58467121256434548ad2dc25e07526c1cca54dc618a711226e49897106568671371052b49d29236c274850db2648384c8a926e20c3d9112ac0a66d96e25654c8092d12615c3297312e5044c91f1b6414888b3152458998838c90fc5252f2b22e63392d12e12e9b854a0210a41c8308e98a14864aba27625eaea562cd0d1c6ab82d492886a0e8e96b20a2a622d2305496e9685b83a91690883895907434830b7246434529592a6274828aba76504b58c927242891a0213241caf94b13a1cc670e3246a682a49910d2dc368a50ca4dc558c320e9789784e9126d84152107b494ba8b50ea214418a52b44bc485371c65981dcdb4456f))
(br 153
(br 57
(k 7 30 0x10526c3183b1921848f8932b42594111a294448990b225c5388b10712120e1dc5a88b23e9295236c9c9491071d436c3a98a20e09b204ad20c2651d0ad13636c5296114e47464a2224a868294408a923a4341d5552ca414628790fa2349b0d2524bb91f14e20c4443a93a22cb3)
(br 86
(k 7 22 0x96aae28455c598ee2dc2a8890b71662244c8c21025a8978b61663697709351c4288288525a4e8a711141c4945a9550de11c5b87b20e4e4538891265491f0651664444094d28e48ca0859a1629453888a7e142494ab90714ea989089647c899774dc7193b)
(k 8 25 0x9294f17151c6d89b21a2749f85292e1d421a5392b0ae4844345592b29659c919212a6ab94d16529aa78a093a4dc8396e23a1472650d4bc1c64587d1262849791324a27495a7224224a4c992075274b308e835132114b296e1169283b1024fc9b8892562828292f20e38c328a113616e5a95205351d2dc9ba9e284a492b07e2048394120a4b48584ba4a44c978f60d22a24fc4297d5949c87b16512b2dc564a50f6a4845a420ae4f4c9095a7e2d43d94d42c9784b9b61428e9374442cc18cab27e5542d52522626c10a434c50ae38c9f8810a61ec4b097a1a528598b51d451c95a0e222264838a521a6481ed1126e504468a524c4b4a9024c25e869664e86d10a2d47523a1322944e98a1166488e9521644b84e9121574349789716641854a0e2562a4812dc7f)))
(br 86
(k 7 27 0xee242494ac92b0810ea274aa8570c24f4b98892be2644289ea4261855d2554c4f50b28225c48c889772d6564a39411529693b4fc38d1f11320a1dca592527a5a44291108888f1fc3b86131a24cad95124a44cd08834848e93b23ea684796e12d1112cc8093d2265cc55d2b152102af8994fc9b93b23e97855d2124a444899470ee2d907)
(k 8 28 0x2a624a2a65b84b4c191f2425ba5e42c8992e38c2d537090a964e852cdb284242a593611e25ca708b1c63989da0e16ebd89b92f10638c499131365ec919071fc38c8e95620e9581b6484b74ec8592526e1cc4951f0fe44c91886a5e4049598a16e648909860fe53cb09661651892cc9c90b23a2ac6d87324647c8b242888398ab89d102574628c1a224849720238caa9632160ea9b8c904ea229589098616e5989d9534344ad0722648d6f0731660d25a82ac4d89313a598850853242cc8f11f5dc2cc7326e8886492b5a44dc459321662d47194e192868265232264b49593b23e5ec54cb5216504a908f16a5044488d2aa3245290d14e3a850848ca708d24c8b0ea38c4d93714a13a5990d3144449298624a44c3f90b11e30c9b91f31a2a48696925c2d44f423cc944454a4216627236c23cc94444385590a16686864932272628a70c91665492114b4ac25c2d4b31122845398697844cb34053f))))))
(br 93
(br 155
(br 104
(br 101
(k 7 20 0x2aa3a438b4a22534ae90d25246c3c8bd88f8ea9786a88d92232886849a524289493d23a1745085321a1cc4903251d30643879514515230792469985d4d515a142a68c92c21525857b2d628a97856a228286a95d17b2a4868a1222414488752464f5130691534bc4e84eaba434968730ae17d5151d27a4a44bc9f2aa44521)
(k 8 25 0xa4a5e2b44bca596327e8f85bb1e4f423c5b8b309e23a4998318942c4bd232d44753305692318697a8a11f21c9794910412243856a5e5788e93d1335249585bb1e8282992f0af2dc7111f16e63c7902251d5343c97f2d25ac4290d25627291b0213d4cca28a2975524b48a496a8d85b9052462462dd2f1221d43891b44c25a9784d9666ac9f82f91f23a534a896f6844797d145564c092311358c14d8f26624c82847d2f05614d4912b25aa582ba82a928d8478890f21d44087d0e247c4d8972dc21cb18932f65a49991b31e2528992309a2aa82889b0260c9595a6a857cc78b316a8d8c7a4654cad91d2664f49487115d604aaa420b721c4d8ac95a27a2752f27e25eba9330ba2565089ea2610a5250508509d0e646cb525e415211052424485a91e32511))
(br 89
(k 8 26 0xba91a444478b528e154a2856a5a0e24f87d0f207520a8893a043a421542d95a2368987928a4cc2989d2941c413c4451b2265692609d2662b511204648be95112d494528b50be5482bc828a392313c3784695224c4e8810825688f23a8f82d4db98711e1fd111290eaa988d11347cd5053492945296b592d2b5671051522045a9452ce2de978330f2508978d51221243c9250e2414c784891e4fca298b57423d0d0829525342491126653cb486527a4844887505313c5a8a515e18450a920a286511b4848713a528438ea30a8684e91e23a4987f0791f40d44390213a6a85795226610e909452ba505050928732445489e12214a54c4990e4144095a24a2948285506e54c248d513e274228590ea16c1948f0fa14a868319521984f8578f22984e89e96141440a9209f274484810ea1943787f15a2bc6488710415c3c89d284cb)
(br 84
(k 8 19 0x1aa8e91b27a5045255315a20a858858f229250850a5244c5d52121a05b4345098b2a244cb3945256674d591b2de48d2f13f25a4bd250d491b5245256b27259c568a09254848992f16e8f84489298f27e569611054e41264496e10a50892ab223654453d212ba1ac91967202584ac93d5044f84492d54c4e5291674bcaf1452664f48592938e5dc3c94f1534bc4f53f13f44c5ac3b92516b2dc4943725e44d210890ca27c4e95e292085485412164bc35513244cb)
(k 8 30 0x2952f24a4cc1865dc9e94b25e4cd1111a5248f83f99624a2249712519625ca512508f4bd0d15e4752118525e494a4a9a24a122494ae9452b24b49995313a32c9490511a194a690242d3f09d112a0844452d2f2925348113c5ec14a48d7b434a294b10d4cc8f9112c624c4946916d2d48e9411332bcb70498b514a4bc8595311a40844a921f4294af4ac5142148132416ebf9992662bc65925284b093903b9964b4d50a51412521fc9094524a2eaae90532c47857a72216a494723a15520a4ea222341214444991e5a8a089294a22438a1a24a4442951f2921ac9691d35425a444a526c444a491d2821e444ccb06e5085ec6484e98690a5e15e09b30c8293d35668cc989329688a564f863ccb25630c469252ea47ca494d12b4bc828911923545a8ad14251c8e9112964f51b))))
(br 163
(br 104
(br 106
(k 7 24 0xa28094489392aa4ad4547cc798d1592529696911d1fc4b43130225a99847c870914bd49054a9621a979051341124348f9292f65b44895220c4cc7912e5a48509310e20c9993a23e214b487f0d25148e9812522b4868922528988faca13a554a488b23a8889995312f2a252d1d0d658c9f897a4612e8d81a4930d648c99a5244cb5)
(k 8 25 0x1670d254424d1d2562568d94913e5a84788d922828a492d6345345a93d21ab48ba97d2b252cb392b2265848691d25a4e45aa6615a0412b48e94d2be59d1f10624cb596126615a5348ea5a56c23d0d1674e445a8a27e1428d8ad13a20a4290d1d42d4475056041948eaca17329246c64a5e52c2251f03948c279131234145b5651532364b4c698f20a5ec91a562ea564cc8a4a0a29a899394cc4b49595327222c4b98f12646cc088da920ea34b065b88992f15346c419333020d25b895aca48c7103fa7a5648f913133534918c313327a9785aa722baba92d12b4742748995620a479294442465a8ab20a5fc4789123e4cca990d28a4fd55))
(br 134
(k 7 26 0x7906109b2a43a82dd492040f252a6616e1561e4a505b19c3a8549024fc4388313625c8908727c618529669784291a0b649816d5044090a544b4aca89848d49534594968872744742045489d524618b311a44c4992531e8d844d652561acaa98f24a21c91975252474711492b2478c90b2a2611a5248d8812fe1a54ad6509e1343a8c90ab2264e81e47714d6643387509e16c6305b9024b842a822ca3884295223c4f8b34bca1)
(br 75
(k 3 5 0x3e88509d224cb93d)
(br 89
(k 7 16 0x4aca99454bc0ec872e6152828228a927410e62c9995d24a1dc4695a4089eaca1e447c9f91e2221244788e08754c9f8814b41fc4bd690ea2d549033ae63425d51f12b4bc2d51107f5744bc494874b44ac46c15b169f84389f13315220443a0aa481fd4914547c8d02c89a2ce3c93329447c4cd3f44cd5)
(k 8 31 0x2ee2ac9e94f19c25ec585081dd3f444a59490959aa8294f4ccc186a9260eeb18872d613a3188991e11e2d4444a12266193e1aa2748296e12b10a60c9f32452c4386346c2145b98b2fe44c9192d09690a9789292d11c8e85b906342b588f2ea4e55309113e23c978c30835a4b191b2265155d15a13327e284c4b325b45a89128a504b59832ea5649686b2c223c2724ccc68b725a2748e96116a53ca0a92918a49331aa2dc8e91f4bc9484cc4e8979652825b435b52a498123a65cb094f16a5148fa3620a27e9791b57426cb192d10e568b1a7a24a5bc50408e4da668288d88f4f446d1f0d50a8aea97af62669f89995aa994b1512ce3c88e84e8a49aa5cc5691f414949610499aab394f10556452c1b96b1565bcac8d51ac274494b294954c9693f2f69e83191f2de9789794916e19ca78d548d2b12f0b08d52153316a48c9c88744ca9)))))
(br 143
(br 91
(k 7 20 0x7d15a2844ac77076124274ab2263384084e8ce10a94905484355530372942148d83386ea088304bca95b48f01a24989d226cc8810e42b44e933112908a114a242a084086f0ba19cab1211dc24c8367c23c508891a25041dd1b26652c9588301c54c102a9a4247414c688c6504970851052f6558710f21d42d88712e20c2495e17714a90899a565b44788316a0ab4ad1127248c8e89c9a24948b)
(br 75
(k 7 19 0x34448488844a0a1264444695325a56865942cc89e824cd12d6524418cb2e24b5776bc15a6bd0527a4e5970d51862224f9221aa2b43588f2e661c222db85d2b227c928a114a5cc772ce20c20d4b4bc4cc88a3a08915a44447a428588885a87d27d6d0b6aee4e4b391d2162344852514a2848b045a4221d41)
(br 67
(k 8 22 0x9127e1664fd774944a4158b38913556b0d11524e86594515e53c6197305615abb92329249415ab394913eb18a59cf54d4d0b33925c5110a6a5228a5dc45a5a5c4918b1a5649488b3a2e21a45ac88af6478b392327e5ecb591156c2d42d51d2469c85c54527e5ac648a527a2e24e8a7b5e49447434511166a486a93f123524a906709f4fd2913f15ab6b0e1455ec2792b1920ce8888511e6accf847b0e0813554913a1aa8992318654d2f09f95a444388370ca124b48cb11e1211524146592f5dc8892b0a93544782b2cc6489d0412d44095f1255251b)
(k 8 26 0x2a4a2893282354949011925949691d2aa23695868ac64f40ad4f52130e345110d50832b4a698b5ac4bc45883214266428ad2bc23655a4a133444428412aa354ac9292c65ac30caf2169f8a093d2224b49793f1664748f133059a0a6a96352413c5782b2c6242274ce94514f58c3457527248c3552b0d55243458714b5a44e5330b593e4ad2f19c48525065aee5ac5a9492564949c9232669f85690524567013d2923a5043084100e5ec24d3f0d61410dc8f15e24a528710f259c6cd1312b35449559085325770814bd53033b3244c9193309210519c959aa54c20a9996b2c632d7709f0eeb686aa2224a5583291e2a64ad1b0a912159cb4a8220c3542a51b24447))))
(br 151
(br 91
(k 8 21 0x10a9996f23a0ee26ccc91310e25c53460d4513cb284a4a128ab68a293329ea082a99210a266409290792944393a86853c5f040a924d8872ee2bc54c4b8a6445210524a5142408b520c0b2a665dd67204a095d27a44c4cd7308c54c20ca7a1a21a91a562f612b2a55352c102919132662bc388972ce474a58c92420552144b9134a4594a287543425cd510e2a60e48f10d2a44146a945224d11210a4b0e4f4b692111e6bc5b490b2e24291aa650465d2b15e2468885bdb709657c9086715632c5787f12e5cd331135dd1b)
(br 75
(k 7 22 0x16d54c5a971122274ae96727e4441a2d093f0cb93e88a2627e59cad11a27e43856c5327e5cc4396752446d6b09d0a6434214a111e2d4c308121a4448304cc9f16a24488a265286a88516a59c969251114fc5088895a294630279422e8b38b3a663445a8c311e2b521)
(br 67
(k 8 25 0x529135dc6192111223430cd10b32a4b990d10626c4449d17b65c214478d111a26ca28a90feb28a4868a26292888a494a15f4fd9723a1a227c54a5614a869aa2bc2bc68868a2213a428b3a4225a5495a2e627e344b311144c1b8568fe306909962423444d88d15264c1cc599654fc9588f0d1444c90ad24a9195305fd652da4e4968ad0b54f53f30629288901216474594969734a4418c30b0a464f4d10b353cb48b995344c1963fa1a2522266a8850b332c1a23aa2214aa483a95127c44c2f95248ca2864a3a1654b50d5ed8706593d136504a51224444688511223c4e89f95a22654859aa24ac619230b34851b)
(k 8 24 0x173089925282598c695624ab896b0912bd3f3062e2524d11134044fc6356b46c5251d04fa22222578854ac34456850a566188892b145494a4a4207f2cc5787d08120c4689f09d15225244cb313618657859a4a2344fc32cd127c354359bd2de27d490d547414a5689d0cb2cc4f8d116a47521256102508ee0cb5ccd592102e49432d6516a3889293f183202514928ee54c9591d12b2a62752314f226474aca660ee9090a0cb27c46923106274598712a633a9089b25664ace1aa11d2141ac4f89b1a22ac3a9aa3b89d0920dc8d842a4223c11e3b94217131a3b94d13653c6aa6603f9962bc773250d04195a0959024e9110ba2141024e84907e5743f9050f241925136166488a11110ba568908d61425949691113c32d1b16711a24459cad1a2578ee14a5583c8cb15e1042789b11a5243590516a2849280e63b88559c2990206b1dcc92224f88991e2b94b))))
(br 167
(br 67
(k 7 22 0x16e44c0b344465865216a585bac69494521a5044454d05252b5dcb594d19624c90a7e11eba8af09fa264b8338b721a2bca49752d660cb293f1224049e9454b44b587088a568e8485292b6514a092b15243488a461294ad3909311128a32c5d0ee0cc9f8548772ccb082a521244525730862424fd13272252c389721a48d1b)
(k 8 27 0x474b72ce15332cba8af0ae1dcc988316648c5253f16b4b4c185b9754cc302579495dd211222929584e89129223c9691d15a434970a49a2c3846c4e820872082958c914a90891444b08b3a723545b429ab6896ad69197511e2ca8586aa1a474035112ba23a57442a5629a4858328a08b2425b888a3a5d4b593f216a588591d21a0728892e222475390a2a424cc9c859a568d847488ada133194cb4f413f11e3ba2248c4851d2447904293a4b4aa8ad5040aa8ee90aee29aa99871665c49f8bb9222a6328598972428589093f65c20c9997527eb38a99114e45350d03327e485410771672825744897521aa693f48d13))
(k 8 26 0x1862d28989729622c4f90d2821235245696916a32c4b9412228d854d1b4844153310d4a4252c38a91664cc90a164ac4a44842498f122504868b51864ad1b2ca07d17f2b52b30e8889492b2844149590a242434972c6222a4894ab20b5524a29411492144999711e6a89093d2e6898a299615e524a690121a54ca29294b4242888558b34aca98db93d2b25ad2d19685844c245112824a4445051dc2b57f25615a4acb09251961e4af1aa99aee2922521aa5855548cb28b2a7a56c86896a2625c2be89a4a282354919050f29981dc7f16a5c44896f15f2466a93327a484ac92d28242d2b01e5292bc4ad5f2924144b95b4e567))))))
(br 87
(br 159
(br 101
(k 8 19 0x438a99250e6157515234bca08a08a708e0a6a98b9a660ce3983992e4bcdb0971331dcab0730ab11221c48a5e4053d1334444a48897746c3242952328a25e429252665550d13b1b6a585682289790a435232663143444cc911b619c2293d29429453153555210a993924a0d6194a51b644421c3389e2993e2465144bc7312f46c4e53d276444284194a08ad294998a94a40cc97a1a15a15248a4221a2523293e091a364c8ad10414a3b87f27429c48c8736cb306510a1d4a593d1112443157115a494495552360562cc8da462362b46f15515a9084fa1a174c3)
(br 86
(br 113
(k 6 16 0x5d0934149586f28220aa689090a4a4534a095f46c4143916b27a494af86f2524ec4b06f15c484a712159c48459d4d2d448559)
(br 89
(k 8 23 0x4389126e252b38438ea5545292112d0ac3788d0825149d80f55114d31a4b497a4a4f43a9290772d452813c775146512113d4e55704f15216892aba0b524a0da82a364cc2d8548de27c5acb38fe4ec4bd570ec24a55c48a423083b8870b21c42b89f0992d421c7f1234143a8671364ec308a51cc4bc0e697852a522d44f539282438410908e64dca89010de09e228610da26545046a4a4d85292512d52c8096f2721847f0871a24850512424c46c2992f0ee828611222649d)
(k 8 25 0x3449302793e1941e9732461644890e52c248279052de184a59290ec9985d1051b42743294b2de90890ace14a124829452e61844289124248c6b0929864bc1195714a2244683f28215c27c671cc30c30c9d46c2d69086d23655c970ac8921cc3f88d92213c9085d11a3b83492f15327c359730ba2644689312e4d8a7049a362369484c86913e39882a82584ae92d0854e49d95916710525d4b090a3643864a5e10a2364d92f27454c4eaaa20a16899923114a9)))
(br 75
(k 6 15 0x14a2d4628a90ca92833230cd10713145093e29caaa220ccb2e5b49f266504ab8a71525cd2f0e346c27c6d8ab18a3449109126c36d01)
(k 8 25 0x344245051375c4cc83f0734842cd611931ac24c9b09d36c4ac94aba06759cb58db5bc2244889346c1ccb7a6622c30cab06925215d2ccc32669188d91111124a54d370ea23413e4494a1654ac9b29a044b6a829110f25944eaaa156ac8b50571534dc929593244848898a21a21aaba5e13a4bc8da7212638d4b0d136c222498911b62a44f92f0710ee6190e18625e4dc494c30d65cc9ca5654c3451b0828ee6485493a52c1362b9b638ca112f2ae1ac918c90ee0ca6891b06b2ac344a907336c46ce319c85091a4a4bca69372a624c39839a7211a7189d29c80814e868531ac4988b0732cc0f25988504c48c8698647c1e511059ade5545288526647c459811524e5590aba5e47c919252728d880888a7a9b82cd3752c31a929110e62ac719b625e4e44454b2ce29c28a599861864f8db13a438b784f90a4dca58c32aa2964387322499))))
(br 131
(br 144
(k 8 23 0x4f9411371cca69531371534cc3594138c45888b3e266918cf9562aec4895895a464949e94929aa284cd5b43454c9199f2224f4a2b4a0ab56ca898313752c71a3a26e544c794f29267ca69452f62acc697930e4948893d2a6ae8998a98e6978d2a5225212628a2b5532a4a698d2e20e63b89b09b4ac5450d0d118a2949591621a99845923152274648d10ce5143a93316a2988e9c64951b09f157574958c530c116a093d0f25149b85292260c4e8126568ca4946d4ab196548558ce52c1672b4a91cc8892f0aa95a164558c516a22c9597122249497a6623a2928689d1d44dca08175534cce30cb1290b229c929521e42099212f48c998ad2964189589130c28a91875292534529832222a69789b99225e5483a84516a8e88b23611d24d4b0e61552b5333456f)
(k 8 33 0x2761b4a99451534dd4b1534944956f13d4cc4589da56444918a516f4a412b2a64dcc782d0ea19c528c93222143298a26c569261dc998c30e6534b59233065d51b1562724e8a28e32aa4a4b79672962b44880bc4395a009a8ea4a95a3619ca095d1c64488506b10e538c0aea10aaa832ace0b45589d0651e4529261122b4730794cc21d232a414a99a5e13728253c9d94918624695a5e2824391b4344744ac428b72d6594248a114aa28ab93b38c9189193a57448d6f22223a9b8ab1594341564456f13a21c8691d15214d2f0a6a3e44486a66186274b99334a44ad1b3442d64ecb097713a4ac9b9332a6a583290e61c1f8a29491c68e899b3e276ae895af610697835a222ac1e52921a30c9f))
(br 143
(br 141
(k 7 25 0xa984cca095a5fc5595b2a64449788b0ea34a64a424ac4ad492522e61dcab9371292cc41575129504a484988524545082a56b289b877494494398978ce1dcc694926e9e93917324a4dc5486b13724c444732724a471a960d124c4ace30ab2a43b92f0ea5b824ca91163449c92e14b4ad01)
(br 153
(k 7 19 0x1cca0a424bca288315613a5b83b92538c38c658f25ec1748b0e7a42514b32560f2b984492b10a6d83c93217f1924ac3ca424bd111530ad152928a9a9a1dc418659562dc2dc8b0acaee8885493a156bd81952514e244274cb36c34a55a5e25e4944dd112cc5542a4ad5145f48891d28229ca2a561534946d8d138d05)
(k 8 25 0xcb0cb344618659665242485689b95954c92b022f688868830c570f64944989727a9ba721a21492cc54d0532c525250ee12e2a52f0f212688b2629210e5693228a414db16e4ac19248d5310536c1d86f2e624c618830932cc36c9917d15a4151117325c9d07b1531cc4c8b722c0a52dcd110552448d2b24210a4ad530f626425ccb12b20c6195615a4f4a094d24a36c36c990ad16ea99c60658c32229083307624c9f0ce4e45395724a15c2b47304f996444509395244c97304e92654815c49a6e15a234508730ad2940a44b18624c5490e15a4a4670c929c4bc4393230aa49390ad13a8883dae6242a78aba56598398ad0da1ec5a8a90872445089d1532141cc8892e0f64982c897a5233830d112244a5733444942521ecb30ba1d4458a925e122a988d6244c97310a6d8b70b720a2643a891152214ac824cad27c1d91d1392cc458e0a5613e928ab8b72e2af80ec974ec6d95338d4b)))
(br 151
(br 141
(k 7 18 0x214ab95d23a52c5688e8b791d296ab9a20ee2e8598529965489096b5dc54468a7215721a26455cd12ccc993d27210e5498310a6482cd234cc0beb98a54ac3449e93326e1cc9c89b2de2144c8894440851dc4e8c90ce1fc258662ba5587b10e4acb71b725c2dc4f45491d13d266684918c35bc4f45490e0ee4b94b55d53)
(br 183
(k 8 23 0x27c3d89709720c2dc91aba1964946b12330c5584e8e60538e62950d2ee0ee5b93713a0f24b86d15365c5596b1864c90508508327c9989b16e16e958c323a908998d1a562951115b1864ac998a510656841861a222028693923aa48868972e24a46591d0ea2d42950108696e1d4c91521944f891096a524ccad05b95625c4d8852ce8882188915d1e49d0ad28a32cc30910f62b2568b51922945b89b4dcd11231450cb3250d24227c8893d10d47410d2b36c65c474792ba344265232d64a44a4ad0c929a90848cad2d44ac8e90d2525384e98a0994349094a196828122278a5324b5923494b3)
(k 8 25 0x16514a5cc4cc30caea52688568e623aa486193a14d33aa589b93b29a66ca798d54c6189da3a196a494548413a6594f36e624cb9772e619cae97b16612e3b9b616636c3c97b13a15c9916715291859a561254ac9c99b12e1ccc29672e2474c18a5a4215d52d5117123a544c29675844958b29248c9ea220cb2224b9561b609932491875292504bf92d5cd0d0969b6144c29713062a49188e956574a093d0ad19c3a843992494a48830a94341d90126e4acb71371393446d8ab0ad1b6224558e624a958688db296888808535234dc5590a2725149d0ab41426e8e91125c64c998c92560da1fa1a36e90848c4357359c558c5a421566d8b3a8a15a298568cb5ec66c475b719221c4e8c9a1a4845694b54c132cda56165194b592110e4cc9283994a599522b644432cdb1a226e91864a422b64ad0d57557)))
(br 167
(br 141
(k 7 22 0x21c34553252214b88e324614a09122c5697104952c4b8d1152d38459561bc55d7b1361561bcae8970762b4770a9a824dcbd9335fc3445498113a52cae8a50a95c48917712ec68459c69086298528a604b29931c667caba562563445993d2922d6499410b3256c989596e16e26695916166ae88ea4625624d571395cc1c44293938c38c97097256a9a0a23a524a68a528a3250d)
(k 8 28 0x1110aaa424b4469652822428e89daba292c99052cc4188e92920ab088b15736c2ae889294ac32d451372ac2cc9913b2565b89b95738c4f490a9a272b98aa94d28a5648292d15d4dc80a4654c27424d3b1372cc4450511111116ec19411329589092b4a44f5532e636c15a0ab55cb71961e49b95d066908a69665cc2745741f88628211864a8a2a4599b62562350548c5349c93b38d6f0a6865a726d8ad16619c63d3711d1e44dd3d055a3aab94914d11d26e12e9496e67cb38e32969088e93216e9584850516652cac9512ce584be9652562de9693d0794744dd390b54a5114cc5144e93712123a0f448cdb26e0ecac84292610a548e355d0d))
(br 141
(k 7 18 0x9e945088b06a48a52824ccad9512e2292ba95d2462fe2ba59891a8a2eea894b2924ac2a4599414f42ee8ea22908ae9452924455f042a82514a495b2a286855caf97147486a4a2ba2cd4d0ad1c6534444910ad1524491d14915a3085998a57431579149166a88659332a255c750b32945348e9922929e85454d0ad484a488519257452c88871abe958a534505)
(br 153
(k 7 23 0xd115127a5548e953126909292c2174918475055344aca928223a4a5390959450fe294948ae5b8569532ae71882882a3a3249e96113e444215392525584b93215a5048e8529a25dcbd92d2520fc4b91129a5849c99612e4ad490cb0f612b24a828912522945dd1125a24c3b95a296ab8992cc55d0d)
(k 8 25 0x48c598cb59cac83b1ab11a9592508ea466b4af9a311a4b4ac9111864f492a422ce48497090a465355d123166a084f4c324625c68a921664ac8e89e9a24b553039952274ae911097485051213062aa9e87325a56cb39510f2264e315314d276aa9712b64e4689490b30ad54c2649324a5fc5b85b9c68e8ab9832e223a3da565443445c48e9264ad11157196344ae94511112b2ae71a425c49c94d276525590e32aa5fc958c514a5aca989916e4944e53d27696a962a2494a995d4344745ba0214a32c4289318a24288861a56256928b708524a71a5215a19604e96656a42524358de1963449587b44424a569922941dc5d11121441460d210474ac5594d2922cc539260c332c24d112822344486b27212292a462462cc990ab2dc0b7484398992024b492aae60c35929186474a6a1a04f1570435ad2b20a2cc4f8ac96e9295f03b24224c2dd254743c94138d6f))))))))
(br 90
(br 141
(k 8 30 0x21c38c21d472ae8e9710e625c9c9492e62928383c94729a4dc5989d2526889284baa68f8a4a222525fca89712022844896d29251c2cd114fc14f10ea98b3474c196b29a624bb9331862aea597b1026143c8ab8bba969582525dca94756512916f30a5ecd15cc2b49c92529a61c61a3e1292ee51d4b2f68881669ba3a39811d2911127295a7e11e344b291123e4fc974f491847c55d531a24fc9186905152421ca10f60f63f85691d444b79662dc2a65b8ba0ee5583b92e15635a5e16634488a2623e2743a98f2de4448995b26e4cc25c58c63d1d2da514a88a94dcc191f2a69e88ead24fc4449e91d25e2154d11148c2569e8a910a23cbf91d12b5152904787654c9797510a5fcb193f52425c3c98a49521)
(br 153
(br 57
(k 7 19 0x41c4980f653a421c4812b213e204d12725cc4852f27e25e6a81166a8f2484b30771aa2a44993925e8984f88325e5248e83309e54c990710ba484970b3ae258c6889727a5542382cd2f4e48e9b620e4945587d18a20c9c91d25e36c8508889f20e29c42a5e0f615c3385395614c58c7706920c2462796627a388929520ea718279074a427a6044f2964dc13d07275210c68ee5549c93d2524dd1303a8ba2ac55c9325cad)
(br 69
(k 7 17 0x4850725220e4a5112be0f24854d0e31025648512949438c838ab0812a488a3e2424f438a7e0851a2154548e3484b0854a7a53db50a90e31e57308891d4849292e16ea383ca722521dc5b91f1a22449e89fa221ec27c8e89153c4ec5b902366718a391117c27e558e329a2049936c41cd5)
(k 8 21 0xd117c17cdb10727c155210fa0671f4a90991522784e94214717c8105d2b4d986dac603c9aa274d11024fc354a916e38c6d85484c9b6558960f6292558e32424dc328509022425690a1522222f83d24a4845684f2cc2b429e909260ce5987b1c65cc230b30ca1029293d2e62725684096e27e6a8a395624d1314727642c10255a4259c509532722dc18a898811262dcb39530fa056a5e6890627890a9229c2224944f8632ac4bc90869292418ee2ce1024bc9ba420b4c78910fa55ca98b72923d856932156264a90b727e214888831322e89f85b93953c2c61f51128a2ac5baee24412d4714e0ce51c2b97f4ec2ce888430bc3455707b24c53c3b113264db13b28e4e44c89ca9e71813cab35497)))
(br 159
(k 8 25 0x16651c25e4f8912561b44094b21c544d105993e2943f15619c548b38b352415a2990a09e508e31210675ac9312323c0ea888e3246494b394912d2be48ca4a4225242d2b4dc25e9c8851562a49e899186484478e31391e5570e313921ca2896a525349d94b0a49aa2ac4ca160fc48c8f07917427c6b0ab47c366888ab2169e84392311e0fea593b49459c5988f4848b08f1c62223588727a5388889da421514946d0e355c27692b162d653438a6e2029c89cab22da55d3d07510a628719321c622d0b1534bc2ac6886889324a1746d242204478a944c44c27a8998a1749094b11e6184bca10fa2a46884715a438538d135497091925264544948731f45994d0328d12c64e49e94f0c64b85710e24c95923166166ab84f8a624645a2212e55cb68911c6508408e30911949592f29cdb)
(br 151
(k 6 22 0xa7894894a424f492967054354859250b25bd4920c5385d09936c3546b35623ceb8730872a4cd8ab2260a6b98c3)
(br 145
(k 1 0 0x0)
(br 109
(k 6 20 0x4944445cd070ae272718a392e20eb184b8e21ec25d0b52c2986315724247c8e96e20e51c438b79261ec9c9b330e56c2994f216a98b315608747c7310b1fc95913)
(k 8 23 0x5dc8e9731c62aa839534aca28a79774a41f85150714e52459a762e6a68bb93b1c64042787f2b629d2d1772a692838d1f42c2dc3f8a92c25344c8a4a4a276839392022ee4a52b2b61a2c48abaa69e811e9d9522dc8892125235422283a5642cb78e30fe3583443452952cba99111d10455c5d1495bc47435a22564928771162928582266888b10642c2e85b9c64446194f2aea5868868ac627c898c32a614c4190b21c38d2547c4948e8a911630ca98e311127654471aae5145545555710e1c4ba94f2925145451147c38c88a1624a8984e98a4a42b4969295352112904f95552ca68c333654c52d3b076909492b26348089b868aae8e88e95222652539094a228582769096b58cac94d2524e4b29132de928994f497024c2fa562e6ab895ae2256358458c61fc60c832d623c4ad072c620e9d822d2920e61cb888354c5444589ca0e4ac259c616b38d37186a58aca9244d47)))))))
(br 100
(br 141
(k 7 19 0x5b0f610a498ae824d2b06d2cd4505554c47d2512b214b712919c19c344b748c1965b89b4cc0fe47d2b1a22391308708711eab9131364f492a420992cc21c4f557142498ab0ad26c2be9294f2824a5651969f847849aae214730658b34842a86514a23a4bd2b12b4949f8a088e47d37042a824a4a38a123e4cc9c93d129495071752ca4bd0d)
(k 8 27 0x6727a13c208912ce27a8284592328253c3b9531661cc859964ac9b89295a1163c85294524a9083f93d2644846d05391613b1952516626c9b8538e642c958ad52c26c4283715636ccd8cb4bc48c4722613a1252b44292f1fc8713910e126928f641c5846d8b327a2aaba98d0850fa2cccb11a1131dc9909fac22389fb022c24953b055996b28559421374949f09b1211fc5683999613b1dd0d1b61ec2641dcad2cc62ca14bc32c4fa9e1361363982f06e5fc2383b2522744f8b61212144852541c20e908bbaae4ec899610351e42992b090a0e4d8990b653c598a11b6498928ab93f1dc5089b2ea4586592526e1a25688b1b69c81f88120a4e49b89f95a41c9594e03f92928a24c1d9590a65dc7725636c9da4a4e4a789288e1163393721a41c89a8e10a32d1f4cc4ac568a10ab1f44bcb307d344ae83b21a23cb7))
(br 89
(br 141
(k 8 26 0x21c2929c95b414948a3a6649447492a7a13c27a2a69ca0a4a4a5b0223a4e42787b252b28828c0a8e4f4b9a5608724d770498ce9f89e92504e4d54154f14f23c9987b10513c4c87327e21c7712b1aa264ad9532521cca294b47c27a43aae10510517c5291d11e21c6713914a3549989916421c4e89e1cc4da5e08723c4c92201d51422a0210e9080192129e5bc1dc4992116e828264874bc1dc9b0871ccad0289260f25b93f24216e978870e65dc5688e05b11c398b71aa1495ec9590d2428e8a38a154411cad13a4048f8165052ae1845d52113a2425688fa0221c774dc14228e99a7e1ec5b9372522446890d2428985b9492ca52ca293f2ee48c9785ba0225e8e88eaae0b72b52104f244cb)
(k 7 24 0x82a6e26e474a79471b75ac2b49fa2615a2dd2f04f244808fe09c8fe8994728a2840da13a9987d1044091f414928a5122338508930cc135570919261f4978811422dc8f92b05e0844d84147f4742588d2023c8a70b723e0ee414539aa2448b07f25a15a4cccb066294538b71161e48ea420911fcdb03f82c95a9f90e2c612248442cd522c6d92f15a44c3988723c19c9b86d27e44c808a510e2b499))
(br 91
(k 8 22 0x4986b0b258c47c9b90514c1566894921aa38718ce126458db25c0bd2b045a725d4bb8e32d61fc515372c232c2f8c6126bd82ca0e48c55c9c81dcab51c948790852043f86d93953c22ca98cb25647cd507f2b44e4959291029b88f9291b67190d09194f1c65dc928a72762955748443490a0e9985286d83b9294749c8d510229e5693b05364c2b5070635dc53a664ad2f13315a2669ca2625e4a49e92512e504415230829411c6a39291234bca58ce54c8687193d1332825088f9a257c3e84cce30b18961ec630e31ac1ac5914a266458931a28295325e958429050ab51c214829262966a8b9abe0fe9b882aae20aba8a4a4607a9782fa6626686a3a0ce5751314508b0f64cc8523e28a11623c8512e4483193a1125283524a38c89a4210e24a719571963449186891d0d2584019772ba4a4a991f24a4e4a390708723a4286b1aa49882a2656a3609ba8a3190d12659c6d8370a644d01)
(k 8 31 0x13f242a095f0c617c3e90b25248c4fc858fe5ec1f489a6612ea78a10971dc2424b93e0baab8a79134146046888da4217c319230931fc8f87d1420ee338908d668c4fa3a07f25d0113315309da6e42c3b8de244948854843594b13218c4cc9f8d993b23a1944486729e63494a420aa9e88293a4989f890a4a4151306b216474ab9053544852303547f4fc8104752124c25d4b13248c6a9131371424949c93d28282a365687911324a4a48e84baae6d8ab88993e868528898aca7e4e4b5848aae27252894a022668e9831011224740e94f2ce275731424b97b26e52c31840a3648d2f13715a52ca78908ce4ccae84f08da426893906e27c8693b25e1e46d96341c1ac2e86f2262844086306648c838b61051574cc948894844f89920e1ac4e92f1025743192329c2369c95512217c9d82b0665dc6d90113e11c1fc4312e4788b)))))))))
(br 131
(br 113
(br 84
(k 3 3 0xaf14b47cb7)
(br 106
(k 4 8 0x6996e2b54b2b23144a929)
(br 105
(k 6 19 0x14f163177236bd85795f12a53ca1aa64a490841b0623a52c8dad61492caa7a8e0fe2bd672dc2dca488d13260c90b1e14a378a38ea55c33891)
(br 144
(k 6 24 0xaf0b528a619412ba4f4939332ae20c2bc574929592a627c1e9435c4ad125634124a7030d372b253c4389309e59ca693d2824fcaf13e4cc2bcb7296aa849cb728a55d7f12322c30cdb0af28c4e963)
(br 145
(k 6 20 0x5145083891d3145288d0872b45a95e13233813caf23c45859c55d591322d4af0ca1ecc184aa66294851362b2558ab8751fc539470952b229c3d88d0e62044c8a51560ec3189b0fe22c999222ba4e8db)
(k 8 32 0x60ccc83148e93e53c28c4994f29629e5b89b24a4b820c1195b1322949fa965796a29628e9490d132b684a95a03595ea595f28e19c378632c636c41a3e1292dc9293b4cc3146512950428c628f60da3069492523a558315391842dd5d0c523a4dc8f84fa7623e578e62960c52dcaf2724cc3986728226c3a95f28e36c3dade2c609f36d3f26612a5593d2b24945287b15a5048b06d96aab8a58b723c2524e45694128e16c2796e18c0fe5b9464fc45a3615623e6d92233266cc78ab122504c195721c36c628731162645787b2ae5245290d24a5749e8670ea564418a592e18a9d94110e2452709f27a2b49d14e15b0d3a725556723a23a9b93b2a627a9f8b888fa721e5590b5a3e4f8488568da9295e25247cac89913b4f44ec40a4e46c54c870b727427d6328e4b89492736cc3))))))
(br 109
(br 98
(k 8 28 0x4e4ab12b1561fca393e9f844a9609a55d0d10a1dc1461dc4893e9384f8ca13927ca394b25612c3b8558cb49cb995727425c9b0a1a4e5b85b93f5bc13f56c868910b64ecc19461463b89b0861aca38630ea55c3488511a194b794358c2224f91d16e13c2d8770ea2449596354c2ad1f24612128a9f94f28e09f12454c4288b12e56c4a9452724ecb685087924c27ca724251d3f4a41fd1f12b13a4854b11113f4949091f4bc4848f9111941fc4992b242b78518971111cd5724612e28cb0a3a2724a44fd2530628ca19210a34ac29d2f12f5bc28d1d24655828d670d61cc4f52b17b30c6153f25e49490a4e5a8aa93927623a97895a7e25648cabade12e31897a9630c53d6323e23a21aaba8e21a328a5aa62564bc8e8e613b19ca395308a48c868b712e4e85950d1d4cd)
(br 143
(k 8 27 0x54c5a84994e6cccf97352c478a996e61cb792915618c2dd8319215666855aae182398c319d2422a411e5b8b61d4255692ae1b44ac9c8fe23a688990474b729ccd0ce2440d667ca72d417c8b0b5194608214a72962a4379411a2052608a50fe498549292f42f411e9c88119a5c445955037294c98990c22a4b7122a782947f33e4843d86717a254c3865102259270e66981564f98221c5084997a1bcd98cd060aa6284668fe05327ccb086324538631869f923)
(br 165
(k 6 20 0x11d097a3a5bcaf93f19a27c6889799255c4953b0a724d4708f50429d210cd1a68889f93b12e608958e643427527)
(br 148
(k 8 28 0x27212632c304ab28e4f87713623c25c2241dc550be50cb685b27c9294714724c5a84f89316a5485910a518c9a561ec5281c48894710a4f88f1264ac3d9a21821249087b14a3445189d2222d4a392b2dc28c32c8893e4ac5b89da4e6bcb78651a21ec4d8a51d432ca111121c2845b89b0de1dc4788908f09527225c3b8939124f8b71421644294610643893ade344c312b12b24cbd0bd28e11e4fc889532ca2943a92b58caa9390fe2746189f29c02494eb298133225e5287b1265092112f24e6044388916c348938ee14e164418750e2184368892544d8554b7344378a908f12611eb191d2f424caaa9e2d250d11067d2f10e58ca392729cb50b528e5bc4484da5e3f83a85494724c24c8324e1fc9792b16a609a60a94ec2e95323a1ecca85399624c5084a98653492830aca0ee1fcab10e1265e84f94a1d4c9)
(k 7 24 0x5389788f34c9587313e48434ca312516a274750979a63f8ab0a50ea648979961465e88e91217a474930555214fc5b98227ea78c795f25e9d85589f13a22c55c29c29c9f12a2a4ab93a60d3b11d1fc3984e93f25cac88729e9385544a93a29469a8212f13e274a72565bc448d127e04bc8f2aa5c4ae9a61dcaf89d25617c4f93f29cc312f2f4498bf9451222745a89f25653c5ba762865589ca822c6868c151c23d23)))))
(br 105
(br 83
(k 8 36 0x3b88525247c4ac4ad1f1461522d87f0961d44ac8b2724944a4490ae24e4796e55c2dd11095a7a0aca562da3e51c8886f24c47c8e88fa56b880d2408932dc608a326e4bcad05ba3e55cac86711a1949599a14a5785799623e51c6692924e6194d0214d54acaf87f0ae23cc795b29a51c8892557432c24c3e8cb0ae18c468b514a2dc555813563344b99f2b2534c39270c356c2a5630a29863798325e282a592547c32d1d07f4dc564c7aae27aa485bafe08f30c5295e26e4a42aaaf9870ca4dcab99f2ea494c697114a4749312e4bc468cd15e30d114845dca694515e15297897a52256a3a6612f2ca50ccd88b3065b97f2a616e49857d29544ad84756530c479712c6244a48cd2ae2bd0d)
(br 143
(k 8 25 0x15a0f65e891142264528a92364746695e354408c116a22c10a5e8772923443444bc81254938cd095264504a903b86318649c6895a20c5e91e25e9c84a88f33625eaf94710a2643ea3a15228a959aa5b84845483f95a0fe6896e244cb0354b72f4a098f0e2534339552722443d8d10bd1d4618948c31294bc548674840ed1d25c0ba28e4b96e13c2dcd125e2645a8ae15a25c9c8992562d44584f48f097256948958ad5142251b0bd3544ad2f0d14e4b703448f2721129496e16e5e89112930c4c8448ca0ee2f47b0e6578a997727a5543385b0e658ca915315e57c608990ca3544587347412e5e92b25ea38d62420b7302564b7a5218d2e21dc448712aea98850964a95a1e4a5933155444339491412444a5471294943453905494b4f4c18811aa4a43897147429a8e9410b61c4aa8730a9a3652c48a42524379332224e4af17703c9862bcb70b651c2bc7f4ac93)
(br 148
(br 101
(k 5 15 0x4cc9393710e12a51443a4229e8e85b8fe29410e499a21bc5785ea5e4e4868a3)
(k 8 28 0x354ad08f494428831465b89515d28451cd121a594958438be22253d5514726c28c9791114260c4ac4b0ce0cc1ec514bd2b42b4a510e66c4695b2bc2dc4294711e444285252c612aaa8d530c2b44b94f1526089e92b12b08f5552112b24257c4b88516a1e44397a16a09620ca788510e1d4b70ce25c5f16f302214508bd1732d4484b996f5151d0b723a2d423cad1366084b87528c28cc095d2b65049b95923a434608a11021e49e8b50b3ade5e9210ee11e2d4908bd57c46c4790e25cc309596e4853313d14625c478689869c82f48f28a28caf88b2664acb9a8e4984989296e15e24c2b4b727aa288f06d25c224b794a17a2481264a92f514d11472562dc5b08f3042dd0d05baee998a30951262a4528c109591258cad93324e604c78752f48891d4846f09709b92620cb296310d4cc958690ae35422d1d2dc378a7a8e272438869474bc7f))
(k 2 2 0x46caf))))
(br 97
(br 104
(k 7 34 0x12b2ba4e859c4995916e949230ad1b49b9491224a88fa7612a198b288228a25e9489e12a3a85d14d1e40c9274aca5224cc79491224382d86d4444bd0d15910e2755504ea5e47c9bb0625e8e82b4648bd23e5552923a4aca48792b22452713928aab91b12f04a820d452756f13e49c8e8c91731d49b8bd4a4ab981484224475553344fc978932361ecaa9462764bd752bc1c48f84a85584fab23551f13a4488114215c4ec9311d46c5b9631464b947)
(br 87
(br 94
(k 7 23 0x948468891492361d49b93d254499270da32894a4228c1128e91e4344a4ab04694e23e4384f15625c518922d40964a8a711a19c2d8a30ea124c50c511b47c0854ad1b2b25ed2911f23c4449092e24293892a7e092ae8f212b2248688f2f2534b292f18a4f4c787524656c4b8d215a2de4791b2bab8847c27e35a524491d1594344193d15a24c5193e11f46c5588f15a57491)
(br 141
(k 5 14 0xb39264a495292274bf9391921532d603763c5bd6b2ae4dcd98a08ba4993f1464a8cd4ac48c2f)
(br 134
(k 7 26 0x4956c4e811a6498a2246d1271dc6089512b2dc4fc934a49184ac6b26e574adaf627e9284fa9a5243149293b2928e8264c923a5397509490a654da9a131a2246094929a5d44e9250ea5e52113f5142fe9f9221231b57109f9294844397727628c9389088728254c9f132a88909735545bccd)
(br 164
(k 5 12 0x4fc9e93914213e95895aa658453895a8a2729b88f91e0e619477)
(k 8 24 0x538751234ac6543a84a49e8755bd2b27455cad91f25e59cb78aa8b2628a88a32ce48cad92f23e4889e8abb0a9d894aca15a18f6149d122544aba9a25220c771295fc27a4a49d4e409d2529ea565545453928212b4a5592769f9710b6a528e85556f0b59771cd2b09320c9b9232e255c628971224e420d1d1422dd45073094a865345a89fa8a0ea4e93d3060ea5b899122b793708ea42574a68831222b4a097b08648c8f97706eab939326a981bc2d4cd1c4448830ba10a4e88f86b3020dc979432a61065456f12b4a49fa42142488a3132558c788f93b1c4ce9271944ac13a4ec5bb1e47ccc8d6534ad92f11f4a44f4aa95d12b2fe9484496b5043153b19728c24a4f49c8d6484a69454bc1dc378670be4dc3286b13a5344c8ad1221e4c912f161324ae8358de554a2b56062a4215d5ac951cc4887933663c518dba76224930c51121944849d26e264754fc9f0b78e64a44a57b12763c5553f2e21dc8f)))))
(k 8 28 0x77121196938c094931e54cb9894a424ec6551109535427d252aa9f84f4a325654c8e96f09f49d650908e62d69f85b47c2529392f2a616cb705393b28c57d592824444898f0b65ac8f95324c12e5ba36051a7e4fa8e06593e26c4197b0ce1469788f4a4368ab2922444296f12925ca29750a74845b91b43416b484b793f24e4aaae12924e10e222428910d25acc5142222a491d27c2742749724e215211212dc2dc7513f5bc4fd57013e628764b8910f24e43593b2564749197525e8f84849da7e63c8e92307e47cb792627e4ad1b11d13e4796a0a312727e62a1a4844853d16a25e2d89196f11e16c9daae08529c9088713a3389590224e8f88ea3666828c4b84f4a304f51ca98770da26c8f08f20c1f92b12628e2f85395609557d7f16a60860a3e1214a49f0a74bc2d81b729ca30a35648696713d484558b52ca12e29c9093e47cc107511295a7e146438509221e410e94a36314bd)))
(br 102
(k 6 13 0x9093a14a49539157554b896313315a9185592319c54c91a3a0e6294438ab29c4dc2dd3d3144949ba1a18a47c75)
(br 96
(k 8 23 0x28c1cc54853146558830ce28215cb794f0de5dc519260934f55f08522c4342425585f29c2b86d2ce22c7f12913b4cc4592a0fe2ac6313f24e1948d8ea1264e824d0d2c65543a88b3142044e8ab33e3149484b21a28258c949b333e2acc1883266908a9a9e0d68e8a9aee1069783306b2b257d27097a9649c9d90d12624e9e8a92922f44cc434c5244bb94602a93a224a30b629c3f8208ea12e5e83faa64a93e12727c0fea98734fcab84f98ab5822d3348c0ce2a4419391ac428ad0ab24414c4f12928c4589492a1d42662249f1bc2e87323648c4c8c914e434af)
(br 84
(k 8 25 0x14e2723244f85b89f28aa09591121744b891a7625e928a31634f43c89297a2b53313346c49cd12ba0de5053f06489313e2b4409714cc168bd0ad1142a9852ba294929454842244f8ab0ca0d4c48a50f2354b08ae97a28a9e92512143427c9d94e2c614c979730e629d3f13b25e2e8568b72544f454d5524c25c5594607924d3904ea6649c418451562142ac3f93e46c5785794a64a520a2a424bc5190d12e9488dac62524f8a9aae52c91a3a09e95a3546485ea4a0e6aaaa65dc29e8dabe4e44fd3b1452425c49c95513aa58908932544ec9e8952be204398ab27246c90a922a64cc5685d5454849c8634bc27454c7f1121e4274af0ce174488c93442dcab84492958c538bd25e8e86895548d1f)
(k 8 29 0x2a22dc2424cc9d0ea49c2c83f24a2b49b95d1331532ba9fa524f8991332842428f99246c9c91d0ad5c45349094b2ae4dc218554511222b44f94516e56433a6649c13a99ae62523a841aba15d2742756748c4cc4cd2f2b25442e86f2465191b153474d108f8d151454d1d1461d49b95d2363688d92305282496e908a34a48b05691d4844c8c90ea398c2897ade254554b71555443694b4341532ba324379110fe68d3f090aaa99855a4a27e9393e5cc28d1d23628a14a1d86f16e242ac9252524cd0d0c92722184890d48c0a52445b8954356f09519c22c648e66289189086290e5ec9f8662742189923e21a3994e1a227c4e87524e4e49b8730aca3e4b91b24a4fc8e95d2e6434538a352427ea993929268cc98430de4bc998a316f1065b97714e4ed3d))))))))
(br 143
(br 91
(br 113
(k 8 23 0x26625230c46c4b8688d69c959292a684b9553145b47903f9a225d2d0db49453496a422725343680e4b53442d4c6a5a256308ab98a0394e52928216a93835a66306534ab8494f412e628ad13e82830d392568d84f8b510692893862a72558a6856ada27262a3a5780c248d392aa54cd112a58c3c90528e20c5691b0f6494a508f13e25c2b4693542d446d2b2664f4535392a658c9192d28e2946a93a0ad2c69986701629ebb9291255e4c894713327c258545052728d92b24e548448c329a2ac4b8ad0e21dc4e8a51423145044e96d28e48d050a14ac4149988f2568d85ecd521cb486192548418a3fa7a344bb)
(br 109
(br 105
(k 8 26 0x11d28a484898fe184599552fe29ea69112761bc458830ce28a528474669551fca69212264ec8891e0c223c4284499a5389e8a591251c3387f27c2249ea4a102224a914528e63414ea2af627c549132769c8508a71322a44ec8f1135049ca0217b2961a224a7254c0f4810564accf89db2613915444c8114e1023588f31a51cc9a5e12a368a694b224214448a74942bc50a22102254c10d10a7254419472224943688918451cbd0812a42a4688bd40467d214a448527)
(br 87
(k 7 20 0x18614b254b793a0ec27449094a7247861a8a2560fe272479862584acc3116494548330864484789d1ac3380531fc4292d52c688771426193e2725581d8a598648c9c85595215696823cc364c33847ade1561186188625235a3a17314148d1d09d4e44faf60cb2564e86891e14ca28ab17a8089589f19a2a49291d12b2acbda0a0aaa7a4e92b49c2224f9392025cc6892b1553042025297a11253c3a91d2563059911d28a5bd2309d54d33)
(k 8 25 0x8e862a22294ba9570cd4bc6881f9962ae8288091d5f4274b508eade29c1b89d1531d455d010fe1a25489f22c1d42551d2024e45f01b8a6d985589f5dc4ec4f90127217c958d119d333161529482490e15255c5390619a898c312916f0a0b6a624af9574e48299b17b51cbf9825f420c4f53909d44ccd1572f44f53307730c51c4849f2245ec99a3a2526884e49d1865acc18b528e4ec4198b4ac2ac4e4a932c19cab91d29e27c998d1152204c58cb1062d84498b4952709d94754c8f)))
(br 105
(br 104
(br 141
(k 6 16 0x9e8528a5a8e1869e9850ae44d292ea5244ad050971ec4144a9371d4415710c34e454c31850a7228ab88891661d48292b04295a4aca504297520a5345688f1fcb892a15353c89854ace55c61a8e97901)
(k 8 30 0x1422943d89f2420ad113285290aa27c2ed370ba24ca295724e14b284938851e41a4cd12e14a309022ce2853907712f2a6554b292b11651c948c31fc214a128a1ac938ae1029d85d8aa8a525c3497127622c8e81fc7927c498ea07524c5292f14d1248997a097a5651c4f94a5145d86d04a0bb1243d89f28415c971471e4669122a425e3f9852ca5c4c69552924cc3c91d19a25c1fcb507f55c938dba765fc448752542ce4a8cd23a55c5e84916a32c899751524e50112f1762cea6a0a14d12ea98a50ba30c568632ee254ce86911d5c45a54713d514908a98c89452ecb99932ae51c54cc32ee9789e87114a214294614b451490a7649c2763ba7203a93d2843e8a91861c4bb0a924c5293b2422543b20a09525e214aa94754c4bc7524e2a49ca5207f0dc8b0332cc2724a9290ea1249088b25e4149f1290ba1d4aa9052225c4ab87f2245644dccd4048f))
(br 144
(k 8 24 0x9284494f1524f55325a12e16a47a8a1162489788f14d444a514519c6184b92f2542b49293d116254750c69954f4ac9a73322f6a297d2ea2bc5492724a24c3a92d27c102979112925b4c0973089534cd98d0ad23c3b86119a4b49393d15c2ae52c97a8a1d4112a2a6ea084dc9f2be564458409824cc9692524e33454895332534a2aaa2c65ecaba0a152444308cd2da4149392d4ac2aaa997734e6749d96d05528a2ec4b8a513e2aa3c8415345786d1662f4c485348916a978c08ad34a2d41e97b08349cc486d0ea4ac951529482b48f0f21a44b822505204a685288f15a5d42a8612f45a85492a2563f85dada1524987516617929aa28a50ea2b5530ad25688856a6e12a4ad3d16716d54cb495f0ea5344ba524951b)
(br 149
(k 8 23 0x1010a51fc2483712630c5e91114e4ecb182d93e22c5984145b07117616d2f08b2cc5158b12f4ec30ca9ac6408a591b13b4bc358c315c0a912a30cac8b529252d2f694568992766ec2b91113e5782052f20a4442484b15e30c54d6325a15caa94755c4152708311629cc597d24e58c5992d20a4457f0a2a5e9c88d93925e13e55d452da47416c9c91125e5390109c8b64985a8ad1c4224bd0c12cc969aa071112294812b25f49d91113b22c968a7092414aa93911b2a4cd)
(k 8 27 0xc63694514a24c538bb057a8a1b44984a25e998ab9162641b42ed451320f53d0b61765a8cd0a795a3f8ac8ee0ba1acc10928a52f4569411322d43bae225e112358b30ae1dc808762c610429cad2aa5d455d0125423c5d9012a4176978a90965044a94b1471fc2f8cd20249461a36112304268a70ea2ec4c86b2aa4443786693d17a5c44a8531124789ea8a28a4942f53d46c11e6694512a4587f08d92a404b308f28a2243a87f28e828448aea48514bd27a10a5691d0bd18c2f46d0bd2942ec810f61dc23cc110627a1dc508a55249c9551553348089914e06b5148b12f14a5a91320a24825e5eaa60bb4bc378270ce06f20ca90f605e568a991e24c40820a0a554890a62941125554915a4a899a0229c3f8a48b193b28a569052cc5245a87f1dc899aa11e28e4943a91d25a4f45d93326e404bd15e15c61829e54a0a2d4248c352420aa49020bb1025243faa64147715a44c9f))))
(br 101
(br 104
(k 7 25 0x2945d86192a1e4b191324621c3188d9162cc3e87b11e354558810af3241aca115312e12e5988b12f46cab8448860fe8984846315e2cd2908f2ec9d92312f28a809522362b45087b0ad20a4b88b24c13e6a8ad10a23c499132425e85088f12a55c45845ae224c2ec9717a3a89999308618c1683b09258cbd86729649ca488b1522bc4488123629423c8da0212a558aaa422eccd)
(br 144
(k 7 21 0x2664e94508930c3e88111e58c1244e8a990258c5589708656822a261163185789d2941fcb309f10223c8d83f2c6418a988326646cc509515a4984f97a15a24ca70429524149294d09d10e4f4928ab102254ad18a648208318c522423c830a6116c28c4af62ea294ad14168c27caf22649c535331454f4315630bd4442f5250b5a82829760aa92a1415549d1261121f95a20a54861ac631422ca712f2eccd)
(k 8 28 0x41423a92a7a282af882aaa20abf83548914e9d82a63f97625d6b05d53c5152312355c0aa29cbb2464144c89714a2ccaba5e27451501272a4952094198808f244ccb88715a24a1b4154a914a46c5382ca5e1521328e88514e1d44e844a02a48a7a4e20a57861a722eccd0998a526e4b86a89312e2044192313d1534bd332ec0c54a4978b351424a3649c4bd570bb2463388e8da2ae8997a0571863f94f18a29c5589995524ea486325222c192a9a3623c578a493a2f495013a4ed331ac479392a4428330bb1e454c8b0bb53c598c315e1529391315a2549f)))
(br 97
(br 104
(k 6 25 0x4487f08d92907f54c908ae1ac2548f07741415c792965784a8c6236958870478fe42815c568590d623c808972961d4af24c648648923545248114d27c2042b52b2ec2b47b16624e21c4a8971261eca1)
(k 8 27 0x3342024b92a124318851120854aca486d28e64cb18810922648894d19218c6085b2746a81fd2b49c4a4b51760159391764b4af28e2052b0bb49c2d25149d8572c695a0a44cc985b12e4f8a984e89312b1fc6491312e4a8a111e0bc20c4e87b132449010c62d45da3606b1aa18c3d8872a62d49d07e164428a704a89d4ad292c64dc408cd11e64c2cd1b08616cad0568791fc254b515e23cc98430b63347705da5628a1843b95e10c2d8975c427c10612a4f9821b4498b513a4b84ba361552d4ad0939826485692913a5246292d24a514828532764bc3c96614125d73056a4e334539452e24b4498611dc1128da560f60892e24f92b52c0984f8b610c2543b33e13e9392509593aab8828cd0fe2b441a36095a364a8ee0c24a42492d24e494648da08927c970ad23caf09314e27c608972362bc4ac968932c646c579110ea2b49d2ea08262941095a2249462a0a12927d272ed21))
(br 104
(k 8 26 0xfa17c9312e12b4449c92f15e21c7113e4141ac959aa0d6918790ad2142aca905d1aa448498ee2566485592914546c579422ea898ac93725e4e4bc85b2e22ce1a8af0b52b4a484d28a4842287720a1854d0b51921743785a90a2b4559211166bc918af08644c3b88708725c49066aa648c4489f23c4bc4cc9708651c298932c64449e83c94222c14c8f2462b45792726e1aa9485792b2ac58c6a92721c44415699a5e1d5690ab28a4bd1b05096a2e85352927a898a6929484bd)
(br 144
(k 8 27 0x19d5042254d2925e89d02d4bd25658d3d2da1d511141614aa85399213323623c8524e4ac10aa0a8a4dc4093d3040668888512e5fc3b99d2aa6283148b0bd514214c12e228222894b3a564bf84227a252a68812824f8a295308566cc78a794d0ba1e4bcabe2041a8450852b49393727a1f45e44f8c52943a8236428ad514696241a45054d5ac2ac0bd5bcb897f2e65ec9396726e304af955225410c51f414aa6ad6236568791111a43a8b55d428a24c9996b504a915528a2d4c288119a96846c8897d4ccb58811068289b89baa617a9e8a913d23c2292d28a46cb5a4a23628a53c408a91912942ad250bd2b5531515dc2942314e50425c9488f1332057314f4ac252a993e4dd2f)
(br 149
(k 7 20 0x334608ad1562a49688da0a152a091d13d27c564d5055a7a4cca091d1aa27c82abe5fc5ed6b16323635458d6b4e446d47066a7247523054a8a5ecb9a5e10e0c69e8792fe57ca495928e4742d51125e28a918a295e23a9992d2f44e527)
(br 45
(k 2 2 0x6a8a7)
(br 79
(k 4 9 0xf223c52c3c9aa44c4997a4143f881)
(k 8 28 0x12f0a6275a930a23c438772da2669e853c2f8af4bcaf824a3a51c4789983c93d534b59751334441251b0a7a665ec8d96f1062b4548a514e9783595606e2148f12f29e4f4a588f06e128998998a6578124124375148754c52c9e92614f6dd2313d1330dc21c1249710610e1248091b1ac2583304910c0dc9315ea98a9a46305671230771ac4384e44cbd0a98a982946b0aa53c830d50a11022483d282318235141ac330918af12e52d4504c3b8a2837094298439265e8cd20a44c3b03704486e06b10e3093712650410e3082552cac84b893155530ce2663c8ba91e5e89d20a44d710a58b491b29223c9b8975142de9786915696842a4a29a888a78ce11b54c339692964453d16732e296a7a3a10e53d7124e5e8cd18a2b4b512f20a4949c91b11e20c5a96d0d22844993d0fa27a3b8fe0a291b0374f45a9331452acb885590e565531714449184ba265e89d0fe4e48b)))))))))))
(br 87
(br 113
(k 7 32 0xad08f11b2da09c39847256504c393d0954e45b54b2ae0ee4c89292e12e47ad615c438929572d65bc3b8970baac824a4e61830d4d2ae13e9c92715921c52cb5a4ae2813914c9352c9589ca7659cbb855d3961cb788f0ee1a2438390de5ec9992712b46c54b4206b4e4939332ca5244ad1b2824749e82d44f95a1bc3b89709e214ce97111292afa2b24749990548c2b446cd11525d88d0992ac528670bdb0655c8d98a1322d4db)
(br 109
(br 130
(k 7 19 0x11d2243043264887724634c8f0e6274324608eaab8a6911192b38a28a98ab13d324af923242ab99611e324a709d1561dd6b1111562226593e2ae4fc5389f93a484428cd332504338a91265cc9194521c55c9f81fcc92acc589f0cb29d250c319230527153057192ab8a711119c8e94124e5152b)
(br 97
(k 8 22 0x12329665c5dc39a22246c3847111474c593b19334c97888ade064a824b48e939089514a586f0e640448c68ade658b509513a5d4aa84ac9d2d41cd3f0968889e9391dc51449a4a12b54c5150108697aae10a27e658530ae1ec809971a62f44992f11e484b7a521121d48e84894517a4748f2425542965ea4a23a5081899211e2749912f27e4942d94b4f4264410c911d4f5111b71dc25a4ea561426994e2de0a58feb595b2769492125627a2254123a55cba8b524a9382248f0771122347325249c2242d9532964f83b86e24cc1)
(br 147
(k 4 9 0x2743f88934660c4289924a27634533)
(br 53
(k 6 14 0x1115bc5a84490e10e929391234a421c338cd1122f4a292559c13aa989f0e64cc2188f2de6583b91134c2224949313a10c9587709909d325331292d423ccd0b534ca70959122663b98217721cab)
(k 8 31 0x4a4284528751a644425e5287b1a64446089191a0a69e87323c5e83f95611e19c9355c08f2cc198bd0cb10c32d0119414a4799a34ca71574ac92847849457272284429512664b4be9830298a51fc5089517a3452313d504214890ea10a48814cc11cc49577256404afaae28a0cab3823d4519a1c4c5a4a4043a8a71a652c671674ec57c4fca74a44a56b13a182193514ca97516a4944e5712ce1bc428448e62423a84795662c66c8e97154c04c6986eab844a5207b122598aba722f442859a7a538428c95dc2252b20297ae611e06091e4bd5711261c958ab1a2b98230861563387117a34c3047303b44413c7b2664a4304a2ace404538ee059a8a54c9485994e2f58922210c62493152166398b5111202474b999a43899)))))
(br 105
(k 8 23 0x26609f2b4484a94ec4c9392de55c1760ca4493e9785da5246c2b5a314e23c2a43d8b50a515711e25c8d92627cbd0fe29c25c9554c254445211dc46c25e5d8569264444297f0f61268e9012f45a89f0ad1c466939142264c30978349761fc5648d8ea618a5047496aae25d532722543583b0ce13c930ad12615a4292714a4f8488a9092294cb34446c29c4a49291b30c4989ca92236548939334ec444cd068a5e65ace0b7a8a9d9210fe4cc9f132378658194cb24a18927d210bd55c6709f54c2be8891e0852b45a9890d65248284999a40457132242538338eebd83f83d84ba5e19c9393e46c3089914e23c2953b2cc2763789f22246ca9824d1155c344c30ee49d2b)
(br 101
(br 104
(k 8 25 0x12914c7f0ae2455327c415230298cd54c70d231161662b4bb14a15c808891534148709f08e4bd3314d24621c9f8ce10e3592709b8a50f632957111274b792727e19710e298572ee5bc93a52404971330b31224ba7617648c4fc651bc4fc2ec4e9664784b90124e19c9186f04621c9c92911e0ac3f9890976acab12310c4cd1b1331cc1fc4f89123a2ac5645d2fa48c4289f91e46c12c9d0954442750109d324444b3a4227e61c9396f3061ec278571ac28a4e9112cc48c6486f0e646cbe9111275bc0e24a9232761ed592b4254a286b284c3)
(br 144
(k 8 24 0x11215322453444a696b25a4f9850ad2cc418a9a9e1251949b95729ea28a992d29a49cd9a521663788f2361cc09692552c9727c4794f0e61ec14a4f83495a254870bb46cab9334bc0490f655c895644e85d0ad5f42b43da2213a598a723623c254569226185ed292221945d8a5152494a293b09f4cc3691b4f421c9b95724e4cc6182c95a18a514528692761e44288f1064e88288229cc904f53314c8d95711e21ca78831862a25fc950431fc3995627649c8b)
(k 8 34 0x24e32ad64e48db0a55452c9e8668488c11942084394a2844c84f93d274b314b1710e6554c317653aa609d4f47b09ea7e5bca58672ae15c4791b08660cb3a9e12e24453d3f4ec10a1ed534cc548618de57c2544dc5489122223c4e94529e2ec8d955105294b31331ac54c1d03f9862084fa7ea4821d532ac16b27a554a284b2762953f15913f4f4ba96714a15d5327ccf91b0f610c399012be60c82852a5e474890b312712c2ed110d2174528c90f61bc238670a62245590609f25cab89510660c3795f16629c439161710a4a988281454fcb7b121bc2913a2a661861a925989f8d6c293311291830c4e92f09215d3704e1cc8d9332be61cbb95727649c9682cc873244189711225246caf8570d24bc3987512c2e86f14a48c1fc8b0a52ec548438ce13e8084e8f629cad)))
(br 93
(br 96
(k 7 17 0xab0ee15646c5bcac9860debd84792624a5953f2965e8998ce24204b5ac24511224b38a90ce1cc6489327c4bc30c9f4ac2a448a4612e24c8b14d1162429493349c48c23cc329c44425ca493f09e378c912220c458a91263345392723623cb3)
(br 86
(k 7 19 0x30c958bea8a2945993315348c19c9310e5e905087126668a68328c3244499112662528d86705a1c423c7324e0ca4b8a134430c2e843a4625e5293908733404a488a134448c9fa021862943295520a1d49f9250e24e466ab211e2f45648d14a25c5386712c490b308a4e824443a5e46caa90513a4e45095206524c8b)
(k 8 26 0x2f43b85585f4828ba24e6492d30cac97b23c5285e8de0e654846d530de1dc830ab4cc17a4389724c5ad1d0b9a5e338ba95348c23c48c3244dc8f0894852f11d4f44756724e4cc9f9292365ea4a2ce23c9388311b1dc5392322c4a43293e1535152b11b08f4bd3916b12f19248c4991e4944f8e209090521cc92725249684397a3349f92712e2741dca78d148cb306190a1d44f8428de26668868ae210abd8978ce20c244930bd48c3445b0bd4ac3f88b04897a19c9188311616c8708f29c2942d8912665989787314a4ac4885e8711a26193319a06b12e4f93a1a22f4668a52ac5dc830a546c3383889f0de19c8296622c4bca748511)))
(br 104
(k 8 21 0xa984883984fa6e5bc248fe1ec4bc8f14d4fc508918aa8a121cbe93a28a48c2ea5a5684a410c7f0ba2843d8870b6568ee10a1cc5545b5dc55c4a97726e4bc80a3610e59c9794b1ac23a979012ce21ca589f27e4ac8904f1664ac4dcafa365ac1389f10e2d654c4315716c2521d4b395f2561ec8d95aa58a6aee4ec9304e85723c970ad20a5c416630a9a1649594913e4f44ac8912e5d45e91d0ee19a126b395314246c9d92129252c9c92b10e25c4f92a888254aa9650ea948892724ec8e92b29240527)
(br 94
(k 7 25 0x11d04ec9354d4b14b4bc1251130e2ac55ca2a36092c681bae212d24c214ad2ee6348d91e29641811e46cbb8ad55c97aa62344182f1660950f2a992f0ea2a64194e4dd6f04925c11e8e8ad1b42ad2707512a25c3088508eaaeb591b52446c514959110d24b4ad0894944ba4212a5a84a8438761e449927296236958b32440b3b2652c892b446d2b2ae25c93844a762a6539234fc5c44ac8531425c2542b8794dc438c524e2ac3989327c53501)
(br 89
(k 8 26 0x4f84f8cd11a324498610762648728a23c4e849aee13a6aca296f32656ca58ae12921d730669264b84a98a2465387711b282cb84ba761320ea11e25c398da3140a68e95128a5649514b4a53d13a5c4b789e8c52469782845746c11e325730f665c4e8649324448d8608d4992444c087319a1058518527c6507f14e55c8d8ee2b212621c5099a27c9d9451224bc164ac815b0a1842783488733497a964b4b78270ee56aa612f22227a60a7241414c32a3a1041948e9064ec4f49f11d0ca6047b1851dc8084caaaa482589f8de60c3d8c949c5c4aa92d122514a08a9a0a5ac24c8711127c4b82b5575cc3b88299224a3a8c6837a0a5144b8929928d888a760fe9782451131424a9e94e908948ab84925e4b4ad1225dc508cd2de40424cab93912228437856b868d8499321325384689530429c9d11b49d2b)
(k 8 30 0xb7ad63349493b29646c55c20a8dad6714af888b6629c9394125295888aca252c68094499112b49da9a15f4ac2b8a7304bf94512b6844451d2460874a49d94124e29c4e8c14e4256da88293d29a5143c92359c9b94b12e978a2a022aa27e4a4aaa5649c555371212ad59015d1124e9594d52446c979270f22ac3a86d26429aa998724e404969831925d49c89e8a695a49c958c12722dea485682e26427aa6815a72244444ab0ad1946088896a4ec62a7e4756b048511132b788712e9781226098d1112d4532ce3259327c29c4bca695a3868891e326194c18c1ad69287b)))))))))
(br 141
(k 1 0 0x0)
(br 83
(br 109
(k 7 29 0xc90b61fca385eae64cd252de55c2b84910e458b329a30c629271012ac1266487513e5544194d2722cc4392718a30d3d1272441fc9913d10a11620c649472e6484cd27497823c90957252074bb9522245288524e698328d313a5c49089f10222c5e95525224444a22085444a38ab13a4fc668bd24e5a824e4296a274771111a6244a2840a5e102548bd2522d52b)
(br 105
(br 144
(k 8 20 0x24c52c4495a1125295711a20432d2d13b4f4958134c113b23c564968ab839a4a4cc3b8b52224ec4592b24cad16758c294bb11a2ee2ee2a44f0ee4ac9f54c2ae4a9860bb08132d453324b4928409822962ec6193e11e32cb312b63c6685695213e88a5e24e2b43a88d2b224ca5885895089514a0abe20c32d5314169c96856a7629a6185da5e0ad4bd2b1452a52915317f2229d860a5e334468b325a12a618979764f49485688119a1dc4a8a925ab19410c355d37)
(k 8 24 0xc11aa2449c9472ae4144a4488a90bb0cb1055249393e51caba7a2926a85dae20c14f46f2cc42842842996448858ee33451c6a99f35255c528cd0d61744296a182354931575cc56828e6a929304508bb2be13b4bd531391dc1aa9795225e5688b09915c28e2d94b079154b50979824092717f58c49849aae10555c21494a5e1666a86a97616a3549495220abf92d24e858cd4ac41427c30427c9517b2a697a7a2a427d7119a598598de20a448932e62b48f1571635fcc3))
(br 101
(br 86
(k 7 25 0x1765e95f0bb07f12a3989714a9087b06660ca58431164cc1cc2786312122c8e90b10e4985d9334bc1166055328a4a45712f354414ab0a927c3042049d88b1cc9d04593725e9087f13a2ac4399a11612d2304919a6186690b27e5d4ab8929523549c8bb49c35501)
(k 8 27 0xe620a9088893e30c2a45d0a99763185d8f220a3549f90e13354c8e94112e10cc193b1862f57d07924c2ed2308b11249c9f84332619249832a9a60c558c124630c1e4b30bb25c48444a0a122224d513f19f524b487f1923148292121c27d110c92745253904dc598a92de5daa659c909392ee4ecd198330e30c91a5e1124e4648bd10e4fd5761406549cc111624c9187520a32449d1d13a5549509c9661d44991d2aa404998a93340a49662f4acaa6216a698f09f444bb04b25c2cc6f0f628a176a9a5e60c9c84305d93e9989991624a938c493313e4155f0a49529d8459391124fc930b31332f4ab037a3a554448bb3342c6858a531e13e42c3188714aa9885b061529d83292633521048ac6224668c909747425cbd30d3d))
(br 61
(k 3 3 0xfe25c4ad57)
(br 102
(k 6 20 0x23c49c4e4972549285d15a1211cc5989091e224318c32ec484b78c9222294b386315617433957266224958c115a9786088b1dc4c8a9)
(br 96
(k 8 24 0x1cc5585e82b4bd1225d8978ca242938a5afe618b50b617a27440852c5253f2425cc9730c5596624249c2453f2aa4742d9391922b5570378ab4844852f19c4bcab89512f2f52b12108123c1d4950de0959865d89d2ae2552f08110c30c831aa26430c5995619c7f0a985e9864e4bb2c62644a8a9a7e49c7706f2a451c69cab22c2f44bc6f1164ac9b95327e2cd330b308f1cc484bd4ec17a524bb1669184a8bd07e484570bb0bb13a3285b1522f45a8990651fc3b8851121120b62cc3f983276c28774842cc6713d22c0ce9ea6614b30cbf9452f658c9c861a7e64ca38398991025988b27649d2b12f25449cad1064f893)
(br 171
(k 1 0 0x0)
(br 76
(k 1 0 0x0)
(k 8 28 0x24212f30c28a27855890a5e1064391d0fcad12f6a407e56d536141252ac9791d28e48cad19c4bd691215241e43392f44430cc9a7a59421cb52f4598c917b186404c79471162cc828599210e656437a7a444a0827cc32246144498f2824457124e244494a113a1661252cc909114f4c91231521064088b2b42a613c4456928a5e8591525049388b13e2cc4e90552442c9694b2b2514ad87f2462a4398c915a2cd3f23c2744bc514c305649c4593313a56a56159048d452f6a9a5e2e6a3897a962f648cb4a9249c615410b9a5e8e896b522822962ea7a2425149e8a9a469b8918872fa5645a94930e49ca3a9a10a61ca394b26610ab4a225eaea4e42449298a24624654c52888a5610e4487e0ac1dc144b32222945e85dc6348c2cc6f1935cc4b8c292b61c2a691ade2ac2245993e25661816d494cd2f044a9230c224bd23c2f44ad2324e30c828ab2b430c3390b24617f26648ca587e0ac339661753f354bb)))))))))
(br 105
(br 93
(k 7 20 0x4b937145252112408979522945aa424ac25cd508e1823b860a4e51c42842820a522a4194d11865d48e93928e4ac2fea99112726a9270651aa1fc1387116649c33a4a1dc7909704492e1f4514c1142278c328e11c9387710aa48938d50674bc608e623a54c9e92f15f4849394923c2cc959112fa52452897897354659271a28289791127251c9996f1aa5c513)
(br 68
(k 7 35 0x2b52109088b106ac87f12215a3187107919c299130d21bc4a89790a42c54cc31215f4970ee252938930f62424785544f0f624a444c10fa1d43b8910f21944a8aa12528a6a89327a1ec6585511e555490d541430c2a4cb20412f52cb191324e5ea8e26424ca10a5a5e9584a4c125e6d8659110f61c4aa8db0aa4144089534432ca5)
(k 8 33 0xd11020fe5090511a53c658950d104b4844988104921442c4702793925e3f91329e124b5276568204b32942cc42a9226410224c9720a166979653265bcc084d22657c9d88529219c5a9393040e690aee1a26183c8952f4344568c32c625ea98bd51c3444452128e53c828852de26ea491e15a2223f9052724bc269133541212ccad326194898909960b344c828913442f93b2ee23ca387918628e484568672f4570a397a2849c8671a2524a909c92a2cc89a021474bc619b611124c52d2f4ac304a49251aa51c494a920a4ac42939079344898499b616a808530ae2cc770aaa4236c8289ba4a24a4286d92526e158888db5bc4c8cb07f19620a3d8264971e46d89528ea98948b51b69c89b98629248453090a6e0fe9485f2ee44c9d8569862425e9054bc52c68839a5e4e4909872ee1dc8f0971550c61ec9b8b50f244c7f3542f5011d44a527)))
(br 93
(br 113
(k 4 10 0x4141e4b50fe284b493327a48462887)
(br 106
(k 8 22 0x2660b518c408aca262ac63c6f152059ace495592f42cc870d144439a5e49c4e56314a24e2cd2b12b326524afad6087524b899720a1ac3b9870b60d123d6324e24e958a91122ac48a8e2ee64c4dd3324c2cc44cc54fc4b4948b516619623c889a210e97849b265dc4142d54b4dc64c77113282444b597725e2f57b1132eea78a694511e494b5a7e12e41497ade25e52c2f9052821cc345774cc95aa6282414675450fe58ca38870e20d110e1949110259d4b0914ac6089d12f31414ca4a7e17a5a88e949226204414d149cc3)
(br 101
(k 8 23 0x12627412952c8eaa64cc58d6f59c9c899a2209d54d6b09d5241ac898872d6bb82749728a9f854c9d414195a709692513a5349e83898212125c890c4a5218c8e86b52d532665142b232a0a5bd3704b8c10d61fc64aa610a508a914a19425c912042269b91e19c44ca29330d10ce20a2669292f485372ee10ea48485135bd5f053126c384a52126e9389b93f27a414a488712958ca297b1632429392f16704396b2221bd7b0ec1583c90210e318b5a4e14cb311323c29a5ed672ea2448288f28a4949313f61d0b)
(br 96
(k 8 24 0x258238909111acc30771cc54ca90399865e8928bd27e8983716b19c26ea9a660d6958930e223a5988898a07748411e619530e24cc6b28e52c59a5e0d62cc428812921c41711325c5253929e13744c548bd29212ca79872ce1cca389302f52528e9b93f2924793925e0ce5fc9788f2cc958c313c41456425d1128e4cc3781d1264496d0b230c399390894bc4bc6509724e4a42a85f03a28a2291d26e19ca39850b224cb312b1472cd49033885224498732f42aca910448430d1128a474325410a9abe445051131c46293925618644d2f13f226a381c5532cc33)
(k 8 26 0x4dc32449843905524772264789728e31411c524a99861fcc389492e41444cc514a27443867102448979210bd54c4e9411929e8978e2292296a985b2422d41997b0ce61cd10259a2274b191308754cb31974cc23c99a4e07365c828c28cab38619974fc5c4a9a9e1523453925610e4a4af83253d153614508a50e62d49f89e98a9b8439b529e2cc4492b65c21c97b0e11e1cc958d641454c5e9130ce4fc2acc5126a383893a2c61cd49075047a7a4848e86b15f4a41f4ab0e65a89eb0a5544752b20a6881c487226414448a111e1dc8107714927e42c2785a856478b68e2242a5847b2e20a68843a56056a383b93913a4a4a393d2a64ac43a5e1a22145e88f20a4acc392f0d613c5330d11)))))
(br 113
(k 4 10 0x2d625cc31b61326287b2663444388f)
(br 96
(br 149
(k 3 4 0x3f98635451533)
(br 94
(k 5 17 0x6f2ac948acad223a9988316a514565470892a46a92e1cc648670c324c24cb3)
(k 8 31 0x4a51358c49c30d6b2aa5141cd3b11e19c62a7e0fe2d97b29e1ec18690a96186bb89fb260ab30c9694520c4fc933060da24a2d64e89da6e5552113b5142d84956b0b5a4e9f84b92623cc32cc494a9121222998504618ab0ea4dc998c549ca2893222af89091322c4cd2f15516908122224ccb0e612e44945192a58851565ec1662424f4c795932c971372b447a7e15a54897a9e0889962ac54a7ebb861b4e26613c359132fe4bc448ad59c25c30cb32f62a4b396b25e1b88b54c4fc9d840a4e12e8591d0834444792f2d40991fc93a7e23c244891dc25c59a8e0b4a6e3328898620cc58d528a54c32d4b0ab53c4980e64aa7e40820a6607f2cc6707f12e548598ee0d64594725ea48b393b25222c6194f15613a2824146488d2164746247512a5985590662c6288b1521292cc99905216474418c332c5257f2ea29a448c1a4a9381dc628a929eb38890fea289391325e27e5594f51c4783f93f54cdb)))
(k 8 27 0x15309c8b588b27e5d49c8d12b42b44716b4044148909d23c6a8bd10615a0a49391325ccb16a17a9795205ea4a5485e9aa196428710b54e432cd10cb2742b4c90ae5348887728e23c2d92600fd3f2a65692b1fc49815a298bd25655435a7e8899314b27e1e4489451325246d8bd326928d525e284479860c30ee8892b09d1164942b93262823aa98db292484958d10cb2749b856a0a2d4a90ee534629114cc19649c8294716a4bc4b87710e2046a8892a4a504b9334943f8d12022746d889ad61126a829a5e1964188f11651c3b8870b1927314358bd15a354899331163443d88f25e5a9560ad056a7e49493ad6354c31111241c5931324bc688bd0f623c998672cc07713d4fc1589d2fe2042643b93d14cd796d30c4452b1aa294498499272b4b511e19c9987b1161874449992712e354d125e2f473)))))))))
(br 147
(br 91
(br 113
(k 8 23 0x2bc57d392566894714929a4a4b294146ca190d09c95e4344b96328e52813ca114729e698772565a8688699422a82844196a23d2d0d308f20c524af26e4ac868a5a3a2ac85089141294990a523a928a89392522569295728258c4c8971662526d94328e6285a8c548c2945594b11e1fc4b84aa726a86293a2be20cbb88f1b648ca909695e354ad09e91b292495392964aca083d88da566651d28658c4ac534b527416c6d8491121e459d1b24a48c908de29c58c9728e6183b84b90a0ee4e88915a34434ca90852842bc5b16a0a31dc1d98f0393444b8a91fc30d2d089256a782f97718c21d2311e484bb)
(br 93
(br 134
(br 149
(k 2 3 0x40499947)
(br 151
(k 8 28 0xa54042b88f13a08c998d30e220c508c50632f22862e653c559132460cc418af4cc528a911e46cbd14925223d2113a28c5086a9022029684298a4482244190a0972f43b1422e69284d0b634c224508c60766285495e0a91121146497a8083f89d32c410408c62982244b97a2bc5951325a16c214a114330c0ecd313332c70c898a60852f4a314f28628ca69256142f48f05512e2744298a13318a4487d19623d2114e4f850808a998be0ec648c510e28c899232f42247f07f0be9685b09f0722983190617a479af09f29d471830bd4a4524b289d2c229cb7a66574ac899a9a3242745245954d2de20cac96b24a5e88f08913a23c4f8c30e436a5cd7b11e2744fa5a2e6918c185eb1ed78bd94ea384a4a49ab53c4489d2c223c3f8a718617a8989f11d5ac05a664a32de48c538c34b4525334044a462a423b812e30a4b4a32143a8ba90e23c214af0aa2ac5097a2fe6987f1522528e92119a324d1)
(k 7 15 0x50cb293329a2465792529229a3064f899aca524408d111d53c4a52d0e43348992123c28ca11212a24cc4f82715e2d6bf890ade26612e908830ba21c5591315e1e82d91e5e8474bd2264b4a48a7a4652cbf81191617a4749f51c0872d694ad22d69b92d292484d316f06f0fe4497f14a10e6a92511e2aca7)))
(br 104
(k 8 33 0x2a414307258ca88870134f4b50ea324aea524dc99811a9225e5783aa46224a39751672a251cd50232a5832aa474116252509330de4dc9eb065688f0d50a48c92461e48091d2864f44b89f15d0eca31292844482d52920c5682054914220c5692916c898af4bc20c9191e0924bc25c812ea354478d20d54a43d051a3a9b84bcd52ca5d5332f423c1c84095d60c4b95514222c5795626e2d4949554842841ca0a14d29621d292aa2ce27d490b62a4ae905242698a18d517a2852b0a31471691dc809391526c52f23a23ccf98d27a34c2850511d2d42f48b1494ad1b)
(br 144
(k 7 22 0x2866095d4a4618d32fa54453d2f0c2a9e246aa91d2ea33a1a42098d2f22d68e95d2ea41499a8634ccb0af4f44f4ce97a15550c7517d2d42ad2b1335244a4998919962f5371511232d630c5752f14e949052561829e98a26e2ad25)
(br 149
(k 7 17 0x27c4488717aa088b0a3089116a094b3545086aa4a4e44f51b0832bc46c7f0830c91aa5484f4a32f4668b52ac2745948d9390b2429372d6236508d54141fc18c8530c4948d8d520a2923f92d09f52cbf94f19a60c6188e91656481)
(k 8 31 0xa398f0c65bcbc93713a1466090107721c99865a7a0c192d20246c9b94f1dc1385f1825194b27a08728cb196f0ea146428c629aa18cc92e0be0ec3183f20c1d4518d510a57c0984284e1130bda92c19a32e64b4b593d24a46c9b90128cb796318225e17c1f9633465bc830d23baba10a092b48b0844d2f4a480852a7a4948e83f26e17ca304a52f23a4041bc8128c899aa1789e87723c12f57543224156584a19412ee5cc2ad3d37a9794b26e2c291a6608f29615cc698b0c62d95a2ce16caf2f418c50c2044188711e25c55847a3650ca5a5e5e83b8fe274628cd18614cb50a30892f45393d0fe1464089d11e1e4948c320a44c9f09992e29446c6a95214e2d9a326e2bc4792913e414d30698b52b248d491aa27c4f53319a1e48989d2524148b)))))
(br 105
(k 8 20 0xc313e13e6d8829aa10234892a4227614e535671672f496840aba5ac4845a95a2c2a384fa3a4e46aa5228e2525391d27297818c268a52044484fa5628ea095f26e28eaa9215244845a4908992ae4491e1124acab99b2925344a4db0b9a669d94f2d65fc20d2f11e60d0d13312a578a3a3610212a2154115705b5048f14155455ca48a34744dd3308e9752545d4a9322284a78abad659cae98325a44caca1a0a314ea18cb26651c9c8ad4a44a42554109217a518ad23a6a8a48a329e4cc9d94709555c969391aa554b39292d501)
(br 109
(br 98
(k 8 25 0x6152d2be5fca389759499829eb0b0a5a84a9424ac1bccd242286a48bd196272ab816a5193a252b78a719a30cbf9574ec4b5230608ce8292505aa7a224a789498244c9193312928c2c89c8ea14e418bd2424952f05747424aa391d3521dcc6816a6623a9592111d5444b52330a25a4ed294340fe1f47710a4744382aa609251dc8b07729c9e894867254528cb17a28428c53d1d22432c970a72de5fc9d0829412d65dc928ee1a4bf8bd1424ec1b8a54acab)
(br 104
(k 3 5 0xa914a554b1947)
(br 94
(k 5 18 0xb2912948b295e51d1d34a654ba925246294898b308920c5a92b01d5614bca3)
(k 8 33 0xc10a72aa294a192d24a484a494f2a24f44b91316628cc693e66ca39631022645483399a4e4254ab06709512e6084d03b8feaa84cc7735e66ca18c327242894afe2caa78999460ea3352d13927a828a105fc890ea618a12665784f4b32942722aac695e224cd92f2fe13ea78550cd13e22ca504f8c32bd051393362596332c2c2a390d0ea538a389993e29c598a11392544e50529e5493a19a2bc5913d055565304a4957132294669122848300d260aca63c4094727612a3a8cb242948a125a55ca48cd474304b50c10b34e4a092f14213e2421dcc331a32c0aa25e9c9960fa608908a358c9d0854b430ca116f295291292d455827ca929c4845495112a16c969492ae264528a127228c5a9060c32c6534ba90512a494658a11564488129255d1d09c93a66b0a0773048281fd332142d8af14215ca88a516a62c2244093320a6692523a4352b))))
(br 104
(k 6 24 0x8d929254c31063242bd6713e25242933404598ab1162ce548204a523aa4854a1a19a25c4089f0f2324ba90d25a534828a110a1fd830cc9969094725628c5e8b5)
(br 97
(k 8 31 0x1922562d49f03b13e4e4a18cb25a18c4ac772b26fc8e94d24623a80a6e12b31449121204cc85792d5941bcb325e165272958b35242042965793ab08b78b323c12a3352b11e8d8d50418b793e579832e632451857a5e58c598814a42cc6aa8e2762420d29593a6084089d1493342d86053d484478d52521e48094e15e51c335010478a64e8809120ee584a709d95e9594d13b2566086d09514313e578b309e5445387726e12aa698d12e4ec224628a72e6519474a42aa315294850d)
(k 8 23 0x4348e84e8af21a534a797725e15e92853ac24e44bcbb875525330a94f4252909052ca4f56309495e18a4590d2ca5845ad3d0ea4e44f899a92a18869632ca27c9eaba13e2044791b21a41850c9197524a909992364346302b5292751307f15a59822ca721a5e825e16ca19632be5949691d246358548fea49552ba44c5256912f564598a710e80816606a54a0250c9294d0979529ca92104b18548994741dc9517348448480a7a0c54854f09d2364485797d2b4cd)))))))
(br 83
(br 113
(k 5 25 0x9295e5943287712e6188111a2cc4e89914a3544a8a927628c858b50f610e918ab0ad4844e4db)
(br 109
(k 8 29 0x5549e90512a66c5088932c2c97f23a1333145197d12a1d418697a1a2bc5985707532c2bd1d3344f8668aea7a648658648a50894bc2e859242474968ea2152909d1291d4274c919a3144c8820525392bc3e88710a2642749109d25c449630c642c6289f32c650598c92ea27a828850ba264488a332ca903f946958629334944a4bd09d27a17c5789f0825bc668652d425e5a805187d2521ecb5474ae85f4bc6496f27e5e92b12227c3487f09299227ca18bd2ba48c5195532c828a513ab088921a30c810a3a5e55495861a7262cbe86513e5bc929a60991961bc4392127e48cc50c62d4598bd1922444589f252224ab)
(br 105
(k 7 23 0x27d61272494ab8a34ac25a6aa5e23c23ccd09f32c2c211e598554c11bd490ba0ee469520a3a5a555491422243b8cb0ba216528478de2b6be8b0abe4046690e18208521cd506f23c5087710b32cbb1572b4948a688ea5e908b08859aa23cc312926655c4a8979124aca884498640427c77133196afa1a176095434c306f2ccaf)
(br 101
(br 134
(k 6 22 0x12309121ca88c508658c998690fe0c69d8670e6304304598872b23d88084357c474cd12e19a558c3189186578950aba3a0fe8097b2aa58c9f9330cd2ac438254c127c27e918872ec77)
(br 79
(k 7 19 0x17f5bd210c54fccd98f0b32ec5289493f36668c528d511e2743ca5e0f2bb89292157c1aa5da8620a4286084a46728630cada421e452859a5e198324999824bcbd097a4257c40899a76548978890ee64cb189915a1ec428951864cc3f8b60bb4cc8b)
(k 8 29 0x1662aa594a69252ea5648289712a8585d896304ab811e07a922647f091a7e0cc4b8c10fca19330478c62f40ea609254fc4589e92a518858ae21611d2f45cc52862a4621654a922924e8d9b165d89198210b305a304397aa1843a521669986492a978478a48bd26e2744b9690a32cc24a1655c2b8a487e29499a765bc58c1cca90a321c2188b266af85e90b30c1fc574bd1ec0ee2a54914a668438809864a45285d2be57842c438bb14a4ed7d13b17c9f94307b5bc978c523a102618859374f45544bc811862f46495d26e4f49d90b18a295290c35d43249e8c310e4bc428cd1764148f137495210448b318a214c111d2f45693914209e488a510519a4e83392a21cab)))
(br 93
(br 151
(k 8 29 0x27c2a52d0a91472462249986918208528c2148729a124b489116a409aa5bc528c513a10a3049f08730c2cd8b0bf9aa2e8cd52450d2909f284494ab0a52bc352478a8a861aa0ee4fc5997930a2945790127add8b62023495b14259c92892a6630448c23cc30d521c998c528c08f5854924611e5596a29a5745791d266ea828d7523a2d499b6a08f174518a530e2928589f62c24a324528651121e42d8af10ab088f20c574c796727a2d4ac933192295292f414a156ba98b23a4cc4197a6746695a13e62c2ad2517930410ab79232ba2954931a28d210cd14730430d8f29618c649230ea284087594535971dcac98528652c5ec929865186193e2f61948f0c34fc274668518852f460a5a0ee524618c909d284a594313e628608c50ea2846686713a234a589f11e5985e94a2d216c5a4bd9861cc3b95b0fe1522f5230bd4cc2a45e93305e518519666a85e88f2bd0d)
(k 7 17 0xad88597f494948a395d292a18618bd21613a559821524ad3916623a3c86099a13e30c50a0a08f1868ea1a15a9184385e88730c2e843a162ac3b92335428408f524a394d4b50b10a4f45685b17a56c3b8534c128e4f49490518a2b44b55b0bd62ca19254fc304928d52164ac54abe51850c92a9228c3b8ad0869122f2569252f521))
(k 8 26 0x11d09527a5688f2ae5543f8911422aa4f5212fa142928c913217a484b32722722cc5682e97a2bada85eb32554be8d50824dc448568811ac4a90504797a9081fc8e9394bc358952424284f84aa7a2cc3d90507b484770aaa429489096104a97a685291aa264a30489662f4af08909225e9293b0ba2442444494661490a1a6085545984497a2864f8950952bcc10c143460c4f93b4e46aa5609513b4bc5998241427d7d06548c2524a8814844ad0d0af9826484a8b606f2bca31424e8648c112f12f65ca897f0f623ca192b30a8692112b21a21aa384b1564a8628b311e146a3ac212a9189b95a5f4cd))))))
(br 113
(k 6 22 0x63c6f0d25f4928971b65944c84c96a618928ea2ac468a50b528c2b2295390851bcc515f15a5d84389915622c5997723c2b468a461234e4a493f28223ca592516a1ac5288d1468d8d3)
(br 93
(k 8 27 0xc3344492b2434be94120ab489d07f3245288d04fc8f13a9794923634c468a50ee4e42c92521c11b18220c490ee1c44e8a119a5548ead2186869052ac30c6889d0f210d1a2978ee504558b486197a9f823d3d414910ad12f2ca5e92515913a86b1a06490a4389d0e2404418ab18a3043f8a52aa09c3c8cd20a918828bd069b52478b62363048290d4ac344699960d148c8b0c110e19c5698d13a1564791b19616c699520cb0c492246d2f25225c548ad0de19cb48a525643891b0627421ccd18216cb301ac869412245e8d130c4e98d1a62842d8b30f221a21c9b9050fe6593e0ea17a4290d12f2a49588b1662521865690e282be8a899230a4bcad9732925f49ba461869e84293e25e6286889f1665bc9e8d332c4bca5055afe4352508f19682a4212527a182c7a5e5f44bd5926e25e948868bd0f28e8d11434142ad2315a4ad33)
(br 128
(k 8 24 0x2d4aa96f18a5649f89f26e4a44589784394b18614aa4852a52122295591331464749f32e6583284e98a294c914946c4494f43456861861a464a44f4968a54bc295650754749b91b16a688266529592d65f44cd2910d334ae97527a6591b10d266264a89921a28e8b528222cab0a3132474a08ac98669861891929574a091d10a234aa8990a327c46d0d18a4fc5292a04b2662528684fa9252ccb05289e8cd2accb2d60d66888d142b985592e46cae8ad1922cc4a8872a42ea1493022d57548cc311a1a42585715927c184449560a3096618f62149993f192294bd13921a1868d8851394ec529334ac0955749598627c9d92f1564b4869492aa31421a25446cd115a4ac3d88d0fe4e4c310622c998b328c4c88514a4fc6f)
(br 105
(k 2 2 0x5689f)
(br 153
(k 7 25 0xaa9821d4a785e92e4843f8a52924f4ab8a11662d4668d11223249c925146276060a9a1d55518a50cbb8a327c928ba8c54bc2ac8309f1b68287f0ba18a50d5909d24491886ae629a1222ccc53242424e95a16f4bcaa8aaa5250c928c915a4149195926e505390db29e584688b321a25cb989115a26464a3a6592b)
(br 101
(k 8 25 0x28610a618791524f845890892418a68ca6bc4f4b58528c92769086d20a0d64a83da4612a282518652421b4649b64e85283d9b65982de6daf655c9d92320a9c8535992820db2d24852915a3249d9412464e9252aa9f8264ad0db3242c84e9062180ba535211924e4b28449469490524aa884a8186428a3166948db173194d19052ae1b64e4829735049d08512a919251fc4e436d552366545692214a2ba6493b12a48c51a1a12a1a22726d99916b554518aa91225ad7861aba0b0aaa6d92f142324459b11825cc569391ed2915f4145f5571221b65549c9570f64353b06548c929411d450c418c31a22845692d4745954904b13d25264859a3a1162e891aaa52427c9d0a31660f69194a19210a27c52a42242474b094f20a5fd375ac13ea192332e28c27cc309f25427d3f2922b65988e8ae2b6aaa761661168ea3604faf66353f4e44fc868c906509643456cc927c2482bade10c3f9392acc5)
(br 96
(k 6 18 0x11d10d10a619232aa186554bf93d246908968ca3148929a1b64fc918ad11e2a42f88b0ea3f86d94646c6493916a2cd29)
(br 183
(k 6 22 0x9513e5f44293a4bcbf9590850d148caa95917a59462a5243492862a3a25e2e8db30c5a84e99a13a478aa89f2b22945e91d256494b308f15a22c599920de3146d8d107b4a41b64e90a15a488b52a255cd89254e436c99)
(br 53
(k 7 26 0xa185688e93d2ba535214a4a497d2c24e42869e8b524247442a561743d88f1b66184749597d1b6554c3434458a9021cad0d2174ba96520a1d4c311e0e44891d292434958ab344528244c315a5e8628ad3342f486a4a1b64c91b)
(br 203
(k 7 25 0x28c9485e87f0a325e90892afa4e428d2b11e0ad1224e885156414ab9592c2474959a22524ac62a3609f159324c52a2534cd9554346b4991b650cc30bd1a22242e90d1b655c60d2512946c4594f0bc2744a427e4ad3d2522249090d17a5188d9292b428c948c91d446c5d06d2762f4909575f41a22989708e178ac91b1dc4a4db13b13b5652530c09d3449090d27e564c325a4941d8fe13a9784e91e264458ae0de28c8d8990a26c49695910e23cb3)
(br 213
(k 5 16 0x5f464850c3d93a2d4aa8bd21a9489587f3142e8db05695527294ab210a929861b64c8a9)
(br 97
(br 76
(k 2 2 0x258db)
(br 43
(k 7 19 0x5042aaaca520a136c272ad93e252688b0a562f4a31291dc36d570c94942f4959571b6be86d8f616124aad87f4342f44f4d12465643392112936c3d95713f50c86af223a09f252414a095729a224851422d44a8bd17f36ca35945985e82b5834a44e456a7a2723b86daae49436c7b09194686862afa2cd510c52464a4688ad46c4f48f)
(k 8 23 0x8d8554ad274a09050ea4946484f98a23655492b6e21a4a51d14d09f0fe4e8db2924344b87518acd86892555c3152b14d09d07f46c46d854f42b52d2b2c68598db25634430a9495a9c8584ad07660c3b97520a2928d862a3a12d4a54d19218a2ce9e88e27e324b59491a21fcab0949925344aa1a25c435254bc13a3252923c1295345e91d2b44f51b2925d4ab88698a41456ca690a5644f4b3894a3a524828ad91b4344ba5e25e4ed2512123d79023c9d24a518c197f37e3244b851a4a5052f1250c928c3795613aab86fca321abe8448951562cc5e94921a4ed4d12b07f3151b5945f456c9495a18ab08ada361292b4959551b6c289eab24344dc86a4a12913f4bc5e98a2b4828d12aa5349c89594d27255c9d2146148f544a189e89f2521dc519590c52245e90d12923c46d250ba36c2f)))
(k 4 9 0x668829924345a88507e25c5e925)))))))))))))))
(br 151
(br 133
(k 1 0 0x0)
(br 87
(br 93
(br 104
(k 8 23 0x11e25cb48a109d30c9580ba9493d09e25c3492d2848288919a5b84a44ead28d9230971232740de429422366187127a1a54508f2ac4146482d93a5d48e92d1568884142dd1b256a283790e20a3a8a2ab20b6919110b714226c7f07f1944e95a11d2ce46c652b24ac4e49592d20246c8513d2d68288d92e1868692213f5445b8850e256c8885b9110de4fc8291b1a648cb795a30c1252b1560599964a4870ce444348ab1362dcc948428a2249fa364343a9292b21e4b28cd1922a44886513a9982cea29962666486f0ce50c698b70852842dca910d30c4f5051564f85bc4295b484242a89595249692b2224348093d0a9b0a1dc6191b15a2cc4183d25a9483a8b64cc21d2317527c55826c851921441246f06f1e45589f21a4dc9e891514bd)
(br 94
(br 79
(k 5 20 0x3a8d6144348772222a46085b15625c2b8650e623419cc31251822dc698731364282796618248887)
(br 91
(k 7 21 0x2a64794f236106b38a2a520ea2782522434c34c851065685b09749420c3785b26e25c3c94a2ba2a6495454f423c438851523b844a4640425c2a4ab0971242ba6604a52150c1991b2244848310d4cc484850ee48c438c90d24dcc508315214c628ab0ea1a42a4850ae958214490ee16c3788325615c9b)
(br 43
(k 6 21 0xc203b8deba98516616cb2b1e26c1986711e10eac8511565142c82148f0b626cc90ad2943145988f156488234ad28629c4d8912a623cc1)
(k 8 25 0x48a46044b366354924a25c8f0911bc26e51421489544ad0a75cc245011532a25849f98d2565a4a29015646349096f28a9685cd1b23a9e891a660de628a28438912b4a511b59400d51b1bd5121424442a464b49e891a025941bc5b0ad4ccac85692314e5289198ac7846c3a8851524048f26659cc90c30ba28a8d88da4226e919333041126185490e4dc4692118508d06f25d4530e24a619375ac4849b08763c214c91594cc4ccc502d92121c9294523c54c1bc850ca4cca54a430416c214a712219c54490a6e6342453d136314528922b4cd8378c324a4b88ea66888ba86f08f30c106ada4210a99837a3612d1dcc39372564fc4d98d48c4cc6728a2366288d94a2ce80a1a06b25c1a43b854c9704930c64842a461446b09e4786f26610e628670612343989b86f0ba50c9986192e608479520ba24483125294ab))))
(br 83
(k 5 23 0x7e1dc3491109e50c9199611a9e84113a438a11362242e86590a4ac21ca918230c338ad)
(br 89
(k 7 25 0x17309e4dcc7905304698cd06f46c2c8611224048d0a61e407727c8d1a614c388cd0f2888b293309f514444b9922314c91252844e8a90c127e2844888f13a54c968cd2b424443420d1b2024a44f48f08a25cac87f0f23342b87329243864a22284378a932c27c670910cb0ca1245693d07115aae92b0615241950d0cb404548388ce4389d05713a194269491420ccb391a414a5)
(k 8 28 0x5b824986484284670b61843149d0831e4214cb0891fc2149708526c294419220a62b86291a32430cc10e618a3342e8c90ca2343889708d4cc6095608514c2849088898a244a2850a926186293a0f28683b92109e15c1187f0f24a4b394326e65828a4e9051330a65d4889250ea9091228414a2c24e91123a0cc9e97529a448449424143482590a2485b0271fc4d8c918215cb713d10d14a5090534c30421412cc13145084da6634c34c868f22944e86b1cc9f04848926e1e40989f19216c3496e1944cc770fe16e4186991b19c4d89fa4623446c648b713e6083b8e616e5595207710a30c418790e23046696e2343054d0b62744885b8d219cda87515b1242b93f12e4785cc8d13a4b46995a0a511e404a7891112869933064ac1191b2460cc23c432862a42251116e15932c2e88d12e19c8888f20ca584f9a62b487)))))
(br 109
(br 128
(k 8 25 0x294434c98a695b0c2aaeb08bda72b7951047ac29fa462eaa182192e594192218b30da6152909499639821ac299f48cc993f28c252b298612e32c25d2910d5354b10d2ac2ea2243894129a868528e652c468a915629a43464969214ac9512721a24e454a520868862cd2d29a5445e89b25c5256d4cc2a452a7a10a14a535290c2a52688a327e55c488c911aa28219230a14cc23cc90e62cc618cd18d28a4680994608d23c4485b1964a49987119a2847547434a3454d1661a22f4b72962a40fc5190d33416ea694927a62d7510d5144a5392544f45bd4508552d2b0852466b4c288f2ca6dca88ab16112e1dcaf88913619cac92b16e30c4b5651755244354d2a2b78950ab4e430c64a962a4b58b0a7e4f499)
(br 149
(k 6 15 0xa715d5851109d0c92de53a52252928c995313f224b7945544246b78ee13a4c8b79820925b8ab9564342246089d52c0e22f4548731362d459a5269977)
(br 72
(k 5 18 0x4b32c4f8d317a3053310d324274572ba2a44288f10d47423c97133224908ab)
(k 8 39 0x21a2342dc0952dcb09a52243a8790894943f96d152194ad85391e1cc5185316632c29ca116a3451d16f66cae94f4a40c32dc26c5587325a2a43c87b11e1b42c865186484bd14212a6889f1662945aa524b8494992ba2848888f32423d3902948f17a2d424899146539114f459c0fe30c8f2ce10c4d8b5266514908a310a224a72461cc55a7e09911e2545a88917a2154514630c3aaee0214b39124851d08a344c68b30ea9497727e27a6493916aa884445b9414f499833afe2665749695b50cbb8948a5152538aea920ea9185b864ace8685ba424e85848892519a2d45e8970ae538d10cb27c558b711247571088a5229c222494c91a232c608cd4cc1254a51d2244a5890670e65c4c3064a525249092357477046a3a4a4d312503f91e8e99321a5443344289d24630cac9212924b4928ea10a4494b33e2664b95d2e20ab4f49691d29e294a2a726dd57))))
(br 153
(k 8 29 0x10a09d2b6104d49412a65fc4f90a52c30853286868730b71611a54843c8832b223a4493e1a6b395125c4348e92a11b514a592d2da254ba9652b2544a790527a4945691d2e25488d95312e414a88ad23a2ad570b784b98f4049194b10655c314750fe09e5ba1a53c9e88915ae485050d15a2a4cd27209694a48d01222564435293725442756512a5d43a93d27212a8e89c9013242dc7f10155c829a212e3142f686a024e49291b2ae59ca8a92252202202ac92e3243f85293a44454d6f19a48caba7e20206f264a910d254a593929ccb13911b404ac8cd24a106628b50cb2548e8c12462b420cc912226c3f88d0ce598bd)
(br 43
(k 7 28 0x21a4044849f28c4dc970a35243d886a464e414621c558c94043d95d12e61c4f9533444056f1574f448c430ab10e27d4308d8ee2424a8e634ccb07729c264404628a32921949494a132b78d30fe25c908b512a26c4689113e2b44049d0c530421cd10ad13e26c4a89d1bcb30c52024e434c9f2924f44d8a32dc294bd0a713e21c668b51669593f)
(br 105
(k 6 23 0x4455303392102496e9594f26e29c890731fc29c870ad66cad8cb16a2cc4ac5a8c34e5291225fcb8837a3a1523d83f93e06726e53c9d8a924229c5999b4ad0d)
(br 101
(br 165
(k 7 22 0x6547421a4b84a4872745b94529e1fc28c86a6e13a568a8a924f8428a515a324d113f4e427d712ae11d2e24f9391a2524ab94f5940d64ba0216e21880921101324569391a24948e8da153274809732ae1cc9f9521865386289494e444688ad13a53c29c972ae20cb3)
(k 8 28 0x166061a7e2cc9d10628460a5249491864a421643695729e5c48e83280ca48ade868c11422142cc9d094a7e5248693710650c5b89727c4344fa420a327cab0b31cc5ad1d3142cc4ea360c9236949572465c48e9520c94a45395a0a34fc3b9252e2244a488f26e48c398432364f4ab8a723a4484e4c50295212b4a79371463145591d4a4b886293e13e2945493913931448949094a7a889232e29f8b9a1a4a825cbb97f274225370a527a50c5989121cb892330e2dcab91d34416f0f69193b12e20c7707e12c399733460d65594301bca31dd8f30e5ec48c8e91b30c4341acd123614c9196e21a112618fe0861fc2784e0c31dc2183b8de5982463ba1a5383b82d8b325d3f13f1525942ac4b8de514b59591b43445249f95916e19aab9870fe50d0d14e1733452921c2dc5bc9727d01))
(br 128
(k 7 23 0x4a92913a2356f19a594a4939146264478378b746c46d712462ce9685b9232925646487325a4a4b2a9a13a2565693e0de48cbd12329c2364a4c92924b4255230de0d65b887146868649372764b412d492ae29cb88bd52c2dc97)
(br 98
(k 8 24 0x4a84f90e2443284927a46c145494850b593e5e453844477324488952469f8539112741fd1b09f1956709521a9b84fa960922745dc4183fa1a1344293e25251894a365449e96b0861e4b71671c34f5571290b722227ca5a5656c9f88726e55c53aa6222124d6a9210a2ba5bd6724a2ac5bc4e8922ce2185194e296338b79925cc4a50d16f2362564e96e634b8a4206d10a948f611a256694a30d2224a589f12230a8d9712f42440e23f95b12a888a72cc2428e91b27227c27d2521a2dc97)
(k 8 30 0xa584fd2b26e52ca689f137124adab24e46489b93a15a3289fa4a2d447a5214ec784e96e14ea4816521c418890e22ac9d1371bc4a87712e5652916e244829a223aab89492b15a184b591d2cc16f2752b17a0bd59d2909517b4a4b89691945a82752927c4acb32920be29cad9a525a4946487717a59c328958b524a29c2d8c91466d52913d2cd3f09123c3444489215d1249693952d112462de27e4e8b793716e21c4dd4b1ac2155b36a17ad289714e2d52105b92a23a27c851924fc9686543447459c28d6510a474214a58732244fd250b313a6485392e2d5290ac89d29d572463a84ea362ba10629c2c9591a2b386111e1660a7444b98c116a958c90873452912d3342cd1d1714942749488519a27cb888d95b25227d674dc4dd4b246132a48649374841242364eace20c929492dc1244c8b519a194479711924e4598ee12a3250d0b2a52564b891d5347f)))))))))
(br 93
(br 104
(br 94
(k 8 24 0x5146324620c1982d8810dc4390a1063384291e4d84f0f2154898909450de59c2086326e4a41d44f10e2048992e0c2a52404418c38ae4b4852962369987923a4f4a307908127a1f49685d1541a9132844cc8995d1454ac15c332d6226a988911e51c9e9491421e44cc7523a5d5650852a6404cd8790ea4ac5353d14d0f415c8f2ea5c4a484d84094611e69840a664dc53d531614051d04b8ae5452103d48c54d1309b29e292cca365a8908492665d49b84291e4f43a92b1420cc2e82289e44cad05196a4848987d12e5581444b891a9a2664086f0a344c439452142788911e10a4f828c850ba23c791651d48e83a94248455a1a05f1ac9b94313e48c2e87706329614417c9990627ca30831d417c8f0851022baa896525219c1a49708117c5d46f11e20c3a8968ba4d8278b544c50c0c64f82485d63d331755143b91311e44851956102568bd88515625c8091321cd5)
(br 100
(k 6 34 0x8c9595d4a45498508a4286107a1c4c78792ea48c8d84d0d232c4785d0aa4349091d2224f42782a8ea21c4f83915610a1f505)
(br 68
(k 6 25 0x1654aca49232265341185d24242847a5a2ba8887710e1a4168811560e4278558a91492565742493d1541e88f2d2484a288507234d0511d0cb5d4a28438ee594949aa1d4388cd)
(k 8 25 0x852a618c4790510e4b87710226c558bf93928e44c8e879173094414752222221e4cd9232ea47482949614868a2a7a081214a391d28a2ad652840fe658ab31e3083a87210621c479aa0d228a4293324228c439490851468d8a29564f4569520a91065349c8ad10e47421d4507a52c38a524841c8428c2134a485685d072808548fa1652148989f09e484439a64f52d1052ea6688097103b9467044cc51a5223ab889e09e108ab11e266b78ccab25ac404a892d48c25c94906252b989b92928a2dee0851a925645cd235b41aa9697344c29226cd997108d1b11d2ca535530a489ea582849e97309f67c478be2b489887152544d303ea922ca1f45488f13e0c4ac8a322234ca484d4b4a887205d28a534b98750ee94951484b51a51771652e626ca985d0fa949231454dcb515110a8d84294543490887035aca6a84a56527aae86a95a2ac515050b53344a4435652a52b))))
(br 94
(br 47
(br 183
(k 8 25 0x2661029e84b95d2921f54310623c2864a49ea8a5745583320220c525332240c6a198f2664d9231331dc2a2d4a4204ba664858f33eb98909233b657c0bc6a8ab0fa224833265cc69a56025d0d18cc785b06699b16063214bd89f0364acbf86109e10c2e99319219ce587731616a9187d0f266c25c831a6b38428e38c623c3a9851921843b8428ba67c525a910116c4192126612961ca391d4f420d2b10148c124a184da424cc26d2327adb86588f0cc4f4d31211e553)
(br 189
(k 8 22 0x18c3716a4d8ae9060b526c8703b8f25081b93304a5481b95623c0dc2487619f26c508330d623c1d8b633e5383b89b1424f4c58ab10653c168570370ec3094610d44cbb98b16ab389f09492d35660c918a7a1a524998796dc3b94326e5cd2104395216c919211122ac628610751ac48ca70b5142318538ee1129982493e08f6249996762c8989b146278808a194910e76cc794b2a24dce18bba465cd8729e62c69a5626e29c16c508ee27c20ca308326c9997315662c67)
(k 8 34 0x21ab9a6636e5a4a28cfa66524a183354c54c4da6e2d221a9991205b5848317348426ca309b18b5cd6715348c0852ea094a28a5152448a709e3196b3066dc198a324620c4795d5dc18c87063146316b388f09c18c3b0518c6485a903e899912b089b10a23ca193e24630e2255364c2c2524a32d22d492883614144428890c221ab984da4227c7718344c1a53ae66cbb95125c548514cc18f25c528c50aa9984b8f22143e899ae63183c8b65ac4cc330971bc18ca5a8610c8992314612e558db90621c26c772ba1461d93711ea78809114f45141ba562561463b8ab19225c4385b26e27c671532ee2949993d081125252448c78a64dc5153d2ba2669092e2423784494f0ae4184b90e06e19d2b13344cd3)))
(br 137
(k 5 17 0x4d89e26e1795327a124b395107723c1dd5d13309c06c3b13327c59c3312e12e69923)
(br 197
(k 5 17 0x1472363122d4928d514a4081d14b25c25c9f2de04913c5493713e4488509f1e426d732561364188f)
(br 167
(k 8 24 0xb6528890c203b10ea28a52a420c410a52d420c249730a63b83b83708f324a117b10608c3b9560c650c9193605a9230bc6715235403c8f1e405d34c3b10632cc19430f204c1189b0a667c2d8b530e4b81363b85e0dc2363192320c5355315314c104ab1a60f2199934cc16c4d86f0ee3544795306e18c9f04ac102018ee4dcd98d55ec670ea67ca188518301cdb83b24664c2ad33019d1b0bc9b13e2664b94603727d4b04a5435ec2d5890b520428cd506e1124f81b91e5944b8a987d10e25ca198334c2a64d8658ae2ad3306708925cbd88f52c4dc4d8cb10e0bc5684d0fa34c218c628a0ee9995348c4f)
(br 79
(k 5 14 0xa890128e1a45dd330d660c9e93708910a51d4311e1dc3c953)
(br 165
(k 6 19 0x31e408ad18a13631e5a8550c23145484d92e3e8750f22ee449ab08732c26c8f13c21a4d8831465dc29c632e650db30a30ec9596b)
(br 77
(k 8 26 0x24a05d18c298a285b1115fc9b9532ba408770ce0de5d4ae88908a4dcb29252523e8871066a813c351840922044f1a41f4251420de11b1246324628c3b88310e6282795a14614c75057294428428538872044b8830a61bc1b8138ce1061dca98ae10a19c0f8c60c61dc2e8a326e6a81f44912e16c568810815141e8a124a2784a48509e2526a9591b7524ae93d31e6085e05b48c48c853563b6c39690ae64c8d95310623651a560821f45083489e1dc5188310e144528752d409754d4316a48c8f)
(k 8 30 0x48469844a6628cc98a4a7a27a568b3ae62ba32e90813c9088228e3b95f2d60cc5288319746c28dc311b6cc54480a46cf9731374f409ebd86e0ee2f69197314ab3829c5293767c2d92354c484919430d620cb991b0832259308323c0de529a62425fc9195a05e4b90e05e28628c9b99321c2d84f1a6338d788d83701d17b6244f15a22435813c4354c48d670270c6418179a60ee4790e4cd8717b0d31566ac3b8a72a240419c6f06f46c8702f2852b09986e24621c4f30e67c3b84787746dc713d11225d6f))))))))
(br 134
(br 59
(k 8 26 0x2d625a0a54b4ba8a9665835ec4b4c329a47428d131473140fe30d2d18a534aeae617b664a794d48c5a44916f32c182292529aa3151b11325aa98664a9a8e32d4524214a32c32d992a62ac408cd4cc5c418a4492924253454865a025284f23a23c8d96d0b412d5ed472025bc5ccc523a5084cc408cd15221c4282f96910e5aca7a8e96896a0232cae8a3ab225a5ecb495d54c29d251015342144f88130c61cc98baa9a5dcd78a728227cb48b9af6a48a689990a898a094f4a44cc54c619828e82282d092474a685b04a29c409130fa1863a8a5285650a28d78a2b42a3862aee4a44392529eb2a5611d404a084d19a1c4608ba8ea314c9)
(k 8 24 0x60851c9b12127c8e90a08f1061f45390a2d825c9b0c428c2e88705d2826083b53c1f47904f90a6986095924210a2d87f07623c8e99a13316c4f04f94a29894814aa793e13c5f0d623c438c3082334c28830a616c188b20c351d2b06184748559529282266969750814945954526e10a4e9490490b29024297525227547284594c911309685e474209373542f26a90625a408870621e42989693710e484d314223c165214c11022944f8870a63e850a56274649520970a613e4e8c919a35424a94913071214118d5205610c62942a48314e23c439960e21342089b2922149083794610a608c9196628a491b0492846684f88311e21c1c48532c2a4c911331501))
(k 8 34 0x4146aca51292a68894916a304648d3051ca0939274b09532be62c4d87f28a958c51454945951d11e0c66584482c90a948888cb32448418c82a225283147d14e23ca696a11e67ca78c134c8993e0cb91d4444a45a8712752116c13e428b51923346292322620c438d511e2ac4b8ad196348a495314a304648b546c2b288892a9253d330d30f206e214c320a3143f94229e1fd730cd16d29e949371a630415cc54b459494a021492048087f13a4453d1511aa4dc54414644a365cc20d4b0a534c5588f0fa49446cc11424f54913a4043546087f0fa4dd29092aca6482f94f2364dc8093d13a658558429aa9984754736653c439332029684dcbc9410d21dc2d89d30a6cc95a92266509731925bc5250110e91817ccb2522d49289d14f214608a799232eb98478d24ac43a4244ca9))))
(br 105
(k 8 22 0x14a3893b31e51454a562369e897087284a692d1960da5149588512a17caf86b0f64ec6d97a29a12a4b87f2b459d330a517a90827d3b39a9b89e84a8b0a769595733e5c4a488889da522a4b89020958b52864955321c9689f29215d470b34cc1fc2491225212a9e9390b34aca39570fe102cf9b612a27a6d9862525684092b484a70448ad2a4608750922144b86d16a30c475210a653c21cbd1a21fc8f09d8b4887166b285b2422f52b2fe5c46689743451d13)
(br 109
(k 8 30 0x2ca4e4a184d889111274c50891a4958bd0ee08507755d472fe4e495921334474810b316c13a1ec3e8830b2254449592928697923a29e4b93929a5bc89a021ac18c9d9792724744190106e5384eaa20279970fea581f12e518cd2a65a8a18a32a42d44ea7a12d03b8756542796d2a625a3f84b94f12a124c52ea80959334a58898ce544a288993e4449092512d2769493d08519a4f4808791a22841129492a8e89184b93a44ca908993a2de3f96a0fe2f48094e20244c9ea729984b8a288098a184ab889a729982050d27421529066a662b8ab8a31a23382c894a3a608519012ba2044a8a907f274b593d252344508bd51c4e48311d18a4482d454a3a4a4918835bc2752b14e5584355714744c929210d618c8f)
(k 8 31 0x5bcad1863242741fc2786b2ee1652a4529490c62f8b30a51d41b91310e8d820c5295214a6892e30c6a8954044349f05596f2461dc4089d13e44c888991aa4945287515a254ae9964484aa8e2023392b086a0251817d3327251c4f8672ba4aca494e21a51d4b0b33042752109991b29a2952127a494b28d10ea2a6808a10c14343386494651c5391111b4ad2909c99651c2686913629c3b933202274254a319229646d2b0b319c948a514227cc51332f4274b5))))))
(br 113
(k 8 25 0x2d40b5534d333e1e4574cf9464f52909552451c8e8578c28d88e91225252827cd350c2d49914f19d2bc51cc0a365649e98a09c95e8da4610546c8ea5615e908242c08d30da534a28bba964b49e95e46c3e8812c6264a3a4a0af4e4c488112e554a094d12a48c48c4b96a2566891b55c0ce8d93a1252421268d8d128a16c2484a8a129a25ca896a11b28499252578a292113e37855caf10c24246c474d12549495d1022cc5389912e3f85aa5a2364e94707f58cc309495e15e5e44e93d03d4844f91d2520e29685794215e219630b661861aba4cc4b84f2b4146a489d0794b4d51291aa4948d854d2b55c3f89695a48ca9)
(br 105
(br 128
(k 7 21 0x15f5249d87f2cea088f25613344d0d10227c689392a65545a52d0434bd1a2a68aea765f454868aaa4b49e854a7294945094a7a5a8a98a2a3660455d2b17650c2bc8dae22141572924a8a915e6892b09229c2b99a29e2aa5d4cd17a4ecc28d10a928d0d04aa1a4f84a9aa8e83f8cd1571e4898aba7628cb3)
(br 93
(k 7 19 0x1a21713451d0a513e95913057d114f52108f2428d89e840a66448408335113456f09e9a21125e88f2bcb395d09ea5628a8e9335240f24f9aa22627ce494550428a9e9520bd4949e94d2ba1fcc39450cd16a908d15442d6a094d2f28682f48915a17a6588f0888fe6888994f61c4950d10d256344af852a265084f9213041fca791d4b429e2852b0d23456f09f21a474aa8a92bd29)
(k 8 25 0x5dc958bbb1e1ac8d86a8810ae6cd5f15a0ae2b4af3062562664b5211421b4548bd07f2144a8ae9aa2569294d14325a5743b9a90fe276b59811422f44ed254345042a55525a4cca599f3064859d18122214652d3b1522d44b8c333e4b46582f9a214b54d1d1434842564f95a256438548d12bc931669489e91d2c61129087f16647846cb5a5634447a720d10d113b2548993e17a4ec8f07f4b423ca94a4b88b3292a397f09090d57c9c89e95232cbb94d27618c4ec4a894a4232c4853d27c20490a222de4454912913d57c8f0632de1fd7f09f51c1e43f89910e23c549665382bc49aaa4cca6889aba2baa89712fe4e4ba91b0cd2425e4a39391a21851d28a2720a55ad212ba9e8b329255d4f)))
(br 101
(k 8 28 0x14b02249993e0ec9d18a2528e95e296b1975082952ab8549561526492511e27a8d86299a19a40a424e42bcd10ea2f446c53c48425c9f2a4b389d2921d464939246998a48a7a666bc43a9613b25d6f18a49862857a6646c478972fe8689194e27a4842f52511144c54d4115f52429ea98d12926bd2d11d2ee8d8bb98f5bc54d6b11b57425c3785c52127cc516b4341423f9551520fe908a524a286ce8b5a1a9483f890ac62bd232ec46c1fd3318a18a8e8c92764a4378a711e27cb3)
(br 89
(k 4 7 0xcd1212743051b1322844f8a7)
(br 104
(k 8 27 0x29260c8292128a51c428c91291391ab5253d0ab48c524cd12344c23a44c9e9522b5052ec2365d88512a294828a90fe4a56313328a1fc4391317a2acb492916a5083341d53d2aa5b46488988f2b4508851aa156829712ec44969042a424cc8e97519a1b45e97112a2945a8ab2bc2ec899050bb46c9e8a512a59d4d4440a12425a8c397a23c5784491d5544a58511d21aba888a0a2a6a489c91d5c45255128a5da9608f1aa222448a48c216ca296f1334842697610e578cd0bb22651d0108896a2f53d14a96861c1d43ca7a0d2899232e21128283ca8a27a9097616a5d4aa90514a214249693662ac4a86d1434cd1111115e2145588912a524cd26c2bc7b08d95e564c19531363244baae1712221c4308ab15d57c428948fe514918a28de292bf83c95209e4d8889924145dcaf94230cbb14a25410a4b4a187129a30c889764488899a55c5794609f1461246a8c9404428a128e52d3b)
(br 128
(k 6 21 0x21a10d53ca313e2d48e96f0f25545793928a4f40b65e8b52a4bb10d2de58c9e9392924ad2d11d12e2d49511d55c2364a9612724cca991329a4b4cd0cd51c4ad3b)
(br 93
(br 94
(k 8 22 0x90a3654cbc98733eae891af64349996f14d28e8e88e9332d4474790d552c51c28d412de23cac92151446c4cd8f2563053d0cfa822468695316a8988e88eb3a928a4a5a14767460d712ea46c9194f125179675592d2614be8b8ada2ac4b51d171534a4853c5304e5bc8d91d13e7242ad492429e84b5211254f44f8d53044f5134441335652b21a30652ca3246504b38a58d228ea193d1252965ed530a329e4b43496915e23c448850ba4f4c10ab26689827c6930e23cb511148529)
(k 8 26 0xbb95544461925192514a196b0c112b3143c88913d28e4e97514a16a28c4e9832ce6a93919250c51d6b27c0a3a929593e8294d2822929189e82564fa225f4568a50c54f4c09412465ac8ea4294827ca984fa7a664b494d272525111112acce9672e25148d888a8eaf88892928a48c8288893e478888315212da60cb39132b24f8ab28e60457d3d20a514a6888a465055105395f2de1bc4f9aa12b4cca4a5a4a4478c927a2b4a909998a12925616c9c8c90ea2a44987727c9d24626c5684295623caf14914948c4952125a5a4a2aba12913d4444793e1126285d282534a191b14648c8994214a314609752465aca294729e46c314a89235246a8a48d514e514949511425492b0c514d4752516f192408b59854b50d))
(k 7 24 0x4eca69052822aa2562753d2865ac8989093d2824743a9252724f89b3146a895892304478306a19a90fe4f8444aa9252bc608d52ba57c9da5694827c9718c28c95ac614d4f51b06089d2569489b29246d0d02552913e264af1260c5255392c623c771290850de46cab94640815e9e91d2361e49511e1b4bf90d33446c86a8e0cd1dca7)))))))))))))),
(br 144
(br 131
(br 143
(br 86
(br 92
(k 8 29 0x2da59c1984d1163449f8b11024bcbe8be83d9b659c6887f11614e4089706d09d1125496d1164e4b708f30c2a4329052a22dc459260a9224959390ae24c2687f1164fcb6854a523448d0368810aa5b4a92f427422d2927225c2dd412ea5445e9712b2daa8a6a414e1ed7127e5b4259272a65fc418690fe19e338af33625c5e8b118645c9486d93a1521164489d24c06d1eca99290d2548b51162748b88e9a86886da7249c458a8af620cac94b1d42dc4d4a729415ec09270a924e3087109319e468a518666cb189aa2e1fc29c8b1791864d49397a2b23a854a722c52506d8b524c5e8971a222c939590432754d)
(br 148
(k 8 29 0x9c92b30a504889894f48d9811555a45e43d2e6302b69530d2674038b1aaa8b12fa2f4c28a94f44099d0d25e5b518501f554c098731649dbf13956c9f9512b21262d44e84e88d09d1a4588810321fc39897614c08492b2a689c9171b64fc5e5b52da544ac98229e54ca08da2aa9782e8bd2be58c5045e97d2a464cc317923424cc106a14133c608c34aca689598111458cb519b0658cf62d5f25e9c8b9a4e15b2e60f8dfaf654cacaaaa2830c6793f18b45caaa72564bb8a92a64f436a6a1874f4ad92f27e504a688935e4d4a5)
(br 141
(k 5 14 0x15ea988f2a45b8bfad24fc9598d0afa6a9c89aa7a14b4149aa9a1263f897)
(br 50
(k 6 23 0x62a296316a4cd7936a614ce89d17d4e44e5251535c43454d27a17f4d44a8b884997f1b619ec6aa62dc4e9350b25449395f514275332d24ac51539145564274a8a0a2f24d52f09d20a689521454e471)
(br 156
(k 5 13 0x5346d8c31175149d13557cb893d0a54bc5895922216a3046689716e30c59)
(br 169
(k 7 22 0x3684099a11e608cf0e2124334513362d4db8610812828b84d3122965885884d6044e99327a11e11e4989d12a0e6335170a88e6ac8bd053a2e564478cd16e408a68b8aaab48a29173362bc5e959494890cd1770693049301d19a678bd17727a5b8668a899e1342493f2bc335250b7344a9073093544528cb16e1524e8bd15e53c97)
(k 8 33 0xbbab65ec5dd3529642caa9a111709a93a45c4a952104c198129642cbd9751416257d09aa8a2345aada14f5153d0a94acb184d4a788112a114895c4102bc8e231230cb18cd49433a53d4526adc96918914b1792a4be9672166d416ebfa4e6e4aa96d2f658c9fa8a4ccb492b41414a859695345e4b4a2226a514928bea2e4aca0abe30e59ca5a5e0bb9124f485905514b69a926a5a42746925e0a44912f0cf12e2dc6348f2e258c57912094da98507f494204710622f5591a212625423cdb1521fc468b715b4d4224810578a926a25d792b28b826895614b68225174f45915101457923c4e8950821c42244e90218256555159244112ac99a11a544491a2a289598d6245654d36a6a4c296d04b2b22f52516a5a599)))))))
(br 149
(k 7 24 0x24ccf0a69723055f25e339390de58c938cd0e619e5787723627458822ccf1c45e81f4732222a4458bd14a534979630cf2bd531812a6204af9572a25649f94917229ca28cd25e4e4c30c30cd1525a8b10a9222604aa94d186499271722f50b0db1823f8a6953282444aa8a5b2a2e424d4524e106828db2be15e978979455ec4a4a08ee1724582bc951fcb7)
(br 156
(k 8 20 0x4997308d25c2bca745c504608b10f620c9387f57c24c939b61f419ccb17312e2bc3d91e15e0b52c4830835045c96e28a19e6da5e0ea618334478ea30c6d8b707a514d108346c2dc418672362d4588b993f22e58cab9592aa4bca68cd14e2d4a297d0e66188ba924a85b84b97223c29cdb0fe2d42d52f0b530c2e43b8b51a230c4992f1b6334ba9252c430ccf054abe8d86791b14163c2dd4512945c1d4651454bca492a444590c308f1262a4af19636c608b12b244491)
(br 141
(k 3 4 0xc10f623c604c3)
(br 92
(k 4 9 0x52c54860a522745896d1334149394d)
(br 72
(k 6 22 0x8114a444a694b0ea1a4b50c329c2d4930fe564448d10d11525792712e186668cb04093d25e4949994111230c3b89529c24c6f0953349389d1b6234c104492e2bcbd0564c119e398cb15e2a4b1)
(k 8 23 0xd292705ba5226a58b260f208925cb70c234457af22941cd110a792e49cbf99d1266d4ab87d27425c694c152430493b4e12e49d7d1532d46e45a97d5d44fc979752c669c9a9412665f55911725e5654b15927e4f49a86933422d251b73121d48b8678b712930cb497d2eac989ea4a5646054d08b3346248ba9612942cbaa4e25224ec29891295145497513a4a90526624e182a091129a2f29e83ba6a53ca597b2664bcb485489ea8a56464d2f1254d4525411634cc2bccf54c0fe2a4a58c30c325d5333e5045785724e1dc5896e34a07636ca294121625c58867182938c3a2e076d392f0671864bca999b64c60c9315294aaa24a2c6414ce9812aea99832b6204a794b29a62454d412d24449793326ab88a58aaa6649ca094d26a2aa514979c9524c49691526bc32afe4198b)))))))
(br 113
(k 7 24 0x23a5b8474b727204a5a88d2bc3188b1022a64e49327e17a564750b72e44e83c93917a3884bc938951165e8f618154c9cac61065ac7709707f2dd170bd25e3385caae0bd20d0b08f15e4885495709caae1d4b517263c3d89d13623ccf)
(br 133
(br 101
(k 7 20 0x18207e0735146f06f24c3d95a13c418aa8be29e338a28a710217c248570e63b8539460ce25c9286d0f653c24cc11fc2b57f09125e5885190e05f54c5e97f10e8e85487710e29421cbd23a4a421c830ce8684193a1262b4d7)
(br 136
(k 6 17 0x5396a224468cf11e54c16a9e95a2ba608bd13f25c55486a5e25e9289592f27e58cac86f0fe274398a719e2b4a513f2e449421c5aaaa27eb191d52c434cd)
(k 8 26 0xac81543a87d1122954f1571826b8832aa4ac1fc6086f25253d5f10e0e22e4d10b12443b8b513f15353c9491e13c9309733427a4ac28c54a7e25c3c8830ee244d9847aee21caa89f96a4988699a2749484f0fe538514ad16a6781729f9452ba0bc4784f24c668cf24e4349498613f24cc68971461452d49289713a3b86796235c29c45ca59ae0d24792b146608678c327e28c5b0d711e11e498a6a565c83390d24e4cca98cf18229d7f023d4b25649d9514e25cc294520a554678588d28e84890524a5fc8e92b2aa34433861946294495242d46186d4bc35c53c2f856a5e5349705d21c4a4c314528cbe98f0791752a49481ec8f12656854902aa85192a21a2a44396228a23c9f97208f63c6da4a14611e498691625a81d50d06b4a4568b91120c24992b29412b434935fc35ca284a8a34a423d530a32e423c5195a1265285688f2a435d2f57cbd)))
(br 148
(br 136
(k 7 23 0x64cac97b2c62bc4192e24caf8cf1175755529a4cc9f85545b8b930aae8c1186958aa849aa6234658d11866945ca7215a4e46515f15e615810da2ee29a6055d0a758c4e47b0b74cc4e48f09330c2753f25e5a82f5531552dc978b932a6146186d16a6b84e4cd9952f630d431172bca895d0fe33c545372664fd35)
(br 101
(k 7 21 0x53c14a4d53928a67c5558d2dc3989f94e30a4382bd332366b86b95566c9382244a96e5142dc9d2f628c5ec8727e1fc538ad4bc61493ac619c0be1fc930a961497a3a0d7254c112f23a35c4bd5532646cb19351263785692f35667c9395b14e64c6086f1264fc33ad62a653c4489315a504a48d728a29e8d858a7e15e4fd351832f6378a79674bd17)
(br 94
(k 8 21 0x22e4dc589430d714a548ada9e286998b50a6a6a65c9b95b1b62d4a2b0210e1725684ccaf35c5a899aba1bc6d86b91e2ba25d37236498152498612826ba7e26a16a6b85792e6182f94516a16e2d4af4ac63c2a4ad16236ca793f3062d42c4d726693861c9510e23c5189b15e5a45495d0aa294d793f04786512a305975145a97b05491229451a569785b98326e4fc6194f30245c5a95b58c4ac54d172da56c579c911e46c9b98f25e49c45d6912a58cd797b0932d51d)
(br 87
(br 134
(k 5 16 0x181254cf15235c4993f0ca952978388ea29aa49851553445c8499861b435d9d)
(br 104
(k 6 21 0x2540ea9c93a0e25a8419621b45489c8fe1172a69c86925e2c84e49d1242b29cb1a272a698907f13ab1841912514535490a9a725344e4834ac338aa8b51528e82d49317245c9392f14a30cad)
(br 147
(k 5 12 0x4dc2dc30c6b59c30c4f2c60bc2dd330b565c5c95b16b4fc254a7)
(br 164
(k 4 8 0x1a50cea68211ae2d4aa945)
(br 75
(k 5 13 0xb191d0f655413c9d2dc9f87711a2b66185692611e538a5)
(br 151
(k 5 22 0x574430fe234438b11526542e9a52543287314e2728e89c96a4fca2853ab22e4528cf)
(k 8 28 0xbb96a2728e87134a1d4ac95332a17d22e61c5a97b2ee54cca84511a4e8a309323cac8548951744e4b134a2a624aaa2725284ccac8b15546b93713946c4e5a50569522493f33615a36a6a1411623084d48daa62243397708335ca099b1534aca90611c49993f09558c5f49aaba0711a4b50a98cf2dc3d86f30645d1d1390ba2b44e45054523a2c49a96e3369993f1dd8104a83096e4d4cd95a2d48b856ac61268e93f0cf2c56b15d23a614a89412a634a2b6da89d28267456856cb72faa291d2c6c093f6245acb387311235c2c6b3a562a6999590931ae544b3aee19ca193f534154a093f2c64acb686510e5744e58f2e40962b4ac95b5148e9a516a65424c8f26a124c304ad3f30cb197b30663c8d87717212a12661a2e28a3d8a514f08f1552a4c094d50ca29410a191d254449951774d424d4546c56c2b11758cb714d4cd73)))))))
(k 8 25 0x5341dca92dc4686093622e4b88d94629a478590c119c53c750b722e36c518754745552b09d4bc2742dd550b11a44904793a26c518b616e998a514f2a64e43068e8fe29ecf89c8d763cad89c8de13c56c970592924789c94a0b261c8d8972b667d3504d48e8c26546b83d5cc398a512e4349e99f1d450c8e9062ba5cd2b043ae6694c594d2b61fc95aaa0da9b93324c2865a82dc26a9cb26b98d71861c44198f26e4cc369262be1759f1494ad811530a910622c8b9532f661ca188f02faf658d2b0b66bc3f8390d26754925e5384d4a18da4ac3795506d45c9995a02725c8ad5cc8f3162e64e4a31532d4d396b31e1b43890d27a498a492b304b18b9a2e4bd3f0b103b2d4ce88d0da64ca28a914a554cf)))))
(br 103
(br 136
(k 6 30 0x9b82e5372c64f4a48790b221c538671061a5772ba4cc2752b0be972cd840a5e26e3b8ada7215a2e51d0812442d49a99a25e5282dc9d22c58c4bd2b4342045693615a2d4c316b45c434af)
(br 151
(k 3 4 0x2aa1a48e951)
(br 87
(k 8 30 0x46c1331d53929a244b58b514a1746693509d2b4418670e64a88b8cd6241e5791815144f5490920f28e9590449392b55b030a72334588a70f24949a883112564369332f22c84a8890714cc6511d04d1351cc6684906f5ecb389a8ca564828dc86f45cad11d524474224ad2dc2b52b14114126a569552b2998a295b04324c9d2a428299841a9a4743aa1a153282474a910645c2c92b2e450c9987925626a46c9298d2b258ca194d1063349992b23a1e58f29252d51)
(k 8 26 0x11d06a20c3f96a4e42d55b13945c3883089d0d227a9c8790e24ac7726609e849a2e4dc469528e9352564cc23c9d11d1a5c11350ba4ccb91330ad334891170a924c958de4942555f2b20ad2564946d926a68a195f2b245c9595315b3350513d50454ca513d2c41ec4e4b12b21e4618a511229c5c86926c11d2a44e8810da28a3496e30c56cb908dab65a8a69394ac528498a914a244618b528a9285a8ce27224d175241524996723a18c2493303b2d45889999a15a828b729653551))))
(br 153
(k 8 29 0x17d2a64e8a1a1a32c5e8588152578671bd0d14a5642bcd10af1fc274cb4bc2743fa6e55c888a992f2044bc4bd110b92f46309595e4442820ad4d4b911a414af0592c44d85796a1fc4888687e3044085b996102504bd0ac95e6b8658ae15ea482dd81444172a086ba6a204db8c1296bb89a94d1dd5333e1bc9303f8cb434a994e2562fe15e829771022729aaa626a6b8570c61bd1b09302f4af24cad05735c4d54f0b92745a8c114672412ea9b6e196304db94e334694752c64ad3f)
(br 92
(k 3 4 0x23a24c6d88b)
(br 151
(k 2 2 0x2744dccb)
(br 136
(k 5 11 0x9322e1269f8c30b536c2dc618811261e48b8492742d49fa922a6578bd)
(br 71
(k 5 13 0xa94743f8d70ee504448c124c2bc9a8592be20c3c93923a5b89aa36126a28bd)
(k 8 26 0x578a7a365b87f1774d446d5f24a49c4ad3727e0572364ad8f13a474af9862be30c9f94f19a49c3788955c4342b53556429e499b65245a457824caf1945b87f0c609216e548792ae3349c8b51824e86549d30c1fc570cb126458539b62924aca19370378c329d5720455d3f0528cb5043d8570af1fc458810654746db0219618145d5331663cab832d174dcada9e0ee2a49c92b46c504a4a9a0cb2b45541ecaf0ae46c3a8832dc6d8b51861642b5710f25342bd1d24a9a8bd11731e05915e32c950ea244958ad0922941dd350af0f64fc439529b8c08ad26a4e94d0a91821cd411b719626a625532b66aca694123a5dc3789babe25cbeb16049b6a28c56abe53c37aae07327e4a9350f253cc30ae27e45cad87b29e1243f8a996e4583b93f22e6d857c9322e5e85e8cb0bd47406f1acaf14625c3d8871866b95706ba2ea485a8af1fc9586ba7e2d25685c4a59690ee578cb2da534be9254e51b2c53d)))))))))))
(br 107
(br 133
(k 8 22 0x25e4f82a45e9022522f43a9531a417aabafa6087f04a8d229a5f4ad10e1825ec6f23c27410512aaf8a591e256a2aae6089f22e498a484997f15244c8b97510d63d3b3025545e97d6cc304a6a5a29a254828609262aaa290d2a6ac8948ee0ad24c4387b2562c4b387f0932566089f06f1264ed171594bd2504789f2f45a8bb1265285155f2fe55c9e86093a2b4cf8870de1125cc2745cd45194ad98f4bc2751315f24c25e86a661fc524c491d2ea504a6893112a788688f13e204a2aa612f294c598105d2aa2b4a698b27a605270ee1fc4bcc0abe14acf9453265f4499532c6948b989d2fe61c4995345ccb0b511e4bc2e4a509e18c9e87712f434368978932f43049f1334a511)
(br 148
(br 136
(k 7 23 0x10e2dc4997625c3c812d2ecae91225c4189b2943287315d4d44fcad11e5e8408aa1025c8388a72724ec568af0a723cb503d95357cad92b26623c9d91607b1361fc4788b2c6aa9173042f4c303996a4bc9c89717a272aa8a50b22bc3889b87914a4493e17a554770af08f1267143d95a28c4f84092e64c8695d25e6545c8710f23046d)
(br 157
(k 2 2 0x58985)
(br 141
(k 7 19 0xa285e8cb4bca885192a2d43b88e865a92196478a32ee15296860d4516a5e96e13a3a84bca29961dc4bcbd30617ca98b559c1125287b11e1d48b8a31362546143893a1dc5a95e12d15e8b8fe0b5097294af0c15244bd4d25a2f4b109530c22e52a7e0b3a968b95d5f450d35)
(br 156
(k 6 24 0x26a498578af93e14aa986f2749f865a5e10e5c88f1461266085b96a2be2bc5c93f1fc22e5293516a5d816ebc89312a8b84f8f64ac4d8ad1765645cc898ee26a088578cb1645c9531822d4be94d146588c305aa2e5151d)
(br 81
(k 5 17 0xaf554658aa8ee30c9593723a2ba49860a7e1d45a94526a2b4a1977)
(k 8 39 0x10d14f15d01552c999514bc3059313a16e2b4af10e1fd5514b24c9f897a8a25ea489794962412a5145d35a194a48458ea22e529776142f4b514b4d427a24d1728a525c90a2b12c088b94927c2f4868a72666145b4869962b4ad92b6bc3045745a4b9a9626c959332a29796312f5dc4bd531265f44356d10d64c53d3d049a92a28c4b020ba5a93565414f5a4bc9532922e6c396d45c5f5453028e805d5554b3366dcc599934a654c796945c2f4c10af61c50d5326e15ec297d2da54417a38aba1769a88bb2656c959333022e631e97a3a6bc29660d5528a24cbe84aada4dc9a95b266659491436259d127196898ca845c49b2a574c495f01e6bc5e84323a25cc126a44cc30ee25e25eaa90d31625ec4981117614a289326a9685e897a5a4fcb697d071574c298133a182a48cb14e2d49e94526a4743f8771262b48f04f8c114f25e564b717252454c931861265ea1a2b49a8b528a4b54d))))))
(br 153
(k 7 23 0xb71532951115232c474a892a2a25885ba9a5044ec9d0a527c9c85ba860ee27c9da2609f54cb50a6a1aaa82e511086a769fa4a14a3054f0a72769385c9534d405c9792924b4cdb3e5791d3926fc4086f36e5348895d256ab93926e28d1b03493a276444810bb69428ca90b72f4444b90a52c49c85dcb724e0cea789112e4e44d8a55d42551d09514f2e65b8c11462751b0b72d49285546f2b416e8da6a5652f)
(br 92
(k 5 15 0x2d4ad444968a50e22bc414931461ec9d88d97a2dc45917)
(br 162
(k 6 27 0x22e8d8a4852457a36a98bdabe58cb992d15f24c292a9a4a56c57d3714f30c45d770a7b02274478af93e30cb992d50c958afa4e2929f9574f48294d0892be45d411d74bc152a8a6a2b6ac93b)
(k 8 34 0x4ec6189f125414a69530c346c18c4487927e54c4f8a72aa2752f14d26aac82b6494a192727e554bc94d23a5eaea2d45244bd0d4142365b95206f21a2dc538af20a9794a1962dc548b51822b4a68772865455904395226cb988f2ae5ecc09632621dccc98b2fa554a193f23a1690eead93754ca692529e49caca6a1868988b0a9a0a4dd5f2ec15a408af0871865e85685e8771846092b2dc204b51168882945450d2829b9051054ec9322e09d0dea185d452a9e2d4929871534d453d6908f4dc3f84a8f259c15e5285892a26c3d9350a95742a4ad24a305170a7a2e22ea9a7e8d89fa2613a4dd5f15326e4f85886093a6a4b492d316524930810c0a86a994e12545ca7a7626e2b42dc2c62bd53294569351865d89f0a72d5114f42a42e64fc5d9ad1821626582d53154c6e58924e15e2d4be89d604a484a8cb2922ed1d45c1262b48da2e6188f2ae5342d5112269e843a5e4ed39))))))
(br 103
(br 91
(br 139
(k 7 20 0xa795ec78418ad28a54d29262604505570af1625d857a4a1552bc6914358c0929e835272a4857a5e3128891312526e9d8a785694f51417c8314558c2b454ca0aaa5c8a2afa2fa9a97f2264ec5f5110af4dc5153d0b90b911256a4a15e9481d4b908b274498954e51f0578772621e51b26e44cb18752aa524968b310622c9d89ea8a2e51d0830834b4e3)
(br 143
(k 8 21 0x2520cea68668a91414e49aa3616a4188d9764dc1265a89d17622c5c93714a2ee4ba2229e4454b14f1765644197f1625559f08da2692856c8daeeab83493712a4d45495927255ca284581f272494589451eccdac612a4d4b8aa605b53c339a32ce36c598a709617c928832aa978a49512b22e49c94b1522c4a994f2824b4a2a5626a514949374ec0eea08b50e253424c950ea4d49c93b25e1ec4b963106554af0671771724bc2d95a14e258b10ea15e5d84acaa9312bebb9b324a67d7d0af0ae418930a79522bc4194b1ec1163d8b958d05)
(br 155
(k 7 21 0x2aaa78a082250d14a2555b2bc5dca29251622ccad0c191d2bd3d09a8892d64f51b4b4ac85da5e23a718bd98f4e44f5490ad2564d4989592fe54caa9495444f4ad95109ea36a28892fe494aa8872a6294acb664ec525292c644c2ee958604db0fe56852b121dc524cd1554e44f51d0812d42b4bb0b524d11)
(k 8 27 0xaaa92444d18b32964e4545051292b44598f0ee2ee15ebd9332ae9584750d2824a5a710d24c0ed8128a5f425ea792b54c4ac5251d25e28216c5c92529aa881b55b57c505810775dc63c24d532662a21dd7b11d4acaf26a0369264e4388ad53c479351769488292f204252a492b32e6045287915a5988692b4451b05d89327267ca09254ccbe94d28a52ca1853d2f2224e54912f20a95ace24a444a09351725144bc53cad46c29529054a36524544b547454ca09352962e4a295723abf897aaa4ad2d2c61932665150d4ec11d4b52918726a9c90d2368981269587116625c4795d2f256c8ea3661cb19532ce4c4929430ee236ab9c614155c474af25a204aa9351c64ed3d))))
(br 86
(br 136
(k 8 23 0x26c2e48f5e44f89704b9122d4db1221723485543b93e25a155112bba6e6d8c321626a36d2f2745e5050c31365a51b0b914b2249e91b45c1c424c816e417224cb512e4144f91766445c9b89b2ccc489789b88f27c5998d23a5748d91726a4f53909a8554dc5986931227c329051642d5590770da1552d48131a4ac9c85a97616a5c84ecaf17630ca885110224c5a93a13e978554b51c426cb30c325e2e4408b21370ee4acaf99323e4e92f2da5349f93b30a2041a86d12e2ec6905ca6a32a52112184a506d13e5745d98916a3344899916623d25)
(br 143
(br 141
(k 7 25 0x26e2bca7969504a907554c2b88d16230c234bb14a6642346190212e5144914517d414690814bc1dc349412cc5a52b0776342829ba721312554d0a88972be2d4ab9524943686729a4ac529722fa614b48b530e52cad93514a4e529)
(k 8 25 0x193176bb9bb27661d29097a5212956459d932da4fca789caae58c5a8650690e22249d2624f54515929e4fcb18a51122043a95355428a2a497a729aa2e29e44c398a725a2944983f2b219ca98a2a5eba8a293b2b652caf96925a5644ed5329abf8272548710f68b86b08e1b452881067534b90a90bc854aa65c5171171a4d09512b24bcc78db2b657c7329a4d422446893162294b94942ec4a4b30cd29c29ca90771ec1cc9f1291122b86692e07b5c4c692b16a554a793f12a4a452aa615225cb91250892e44a8bb0ce4bd7f04f9b64ea161451b62950b25e25ca688911325e5c88993a2ee25d2926a61c4993919a4784092502513a5c985030953494a912f2fab48a2953565050aa82525c8f65489d0ae1b46189793e2945dcdb17615e5fca716327654c369690ea2a49492d13a59815c7b1dc29c8126a4f51711e55d37))
(k 8 29 0x24a5c9171433326244089323a534a78b913f4acac84c48e96d29e9ea7265d57356172ce8a9aa22d69b88f2b605a945474588ee4aca994d20a152414959792fe9f87f06e6642a4bc9051665fc3f93d0b229e8e92a2d6338b90ae2942669c8b514a544449250934d42550509214f504cd95d26a4f43983311a4e4a993709724c8e8108f65488e88d0da1ecb90ae19caf13729e408334b486d2a6578ab9520c49288128a8ba3613f53454a1644c1454f47326e15d2969292b2fe4d4409632ae5495b23a274349592d22e44795f2a253c9f84fc3b28619c5389327a514aca9a4e499a7602591b5f41ed6711e57cc993f29a0eea884963cc093521644d2915111d46c9989f1b6204ac92908117285a5e1452a45c8b38aab2629c9da525043a94d27e36e959332625444fcab87728a4955b26a3129e8a687744c9b91d0545372ae53da91355a49489713d45c2e4750cd29492a3628244c44d2950d2d)))
(br 71
(k 8 28 0x3b86920a65c2d90b085aae8f8472a46682ed571862d43890b23e4e89514a1764b85490d10eb198714e14a1dc2d52d27c2524d4bb4dc08da6a27ca91021c4a687511a4a4bb19a2743f98712a29c5a8a52aa4982cd2f17624ca18978ca4185aa7626a4bc1128f877135494225870d2334a1ae21251dd0531a29c42d5514f14146c4a8a514ea489709d30c42c9f0a758c53d3b2440b94b45d8979665f4afa36524a698113e29c6d90b2768e81768fa364ed1309e91f46d3913f07927252440ab62ee0e21e49f4dc4b8409861374e4459220ee668ad89213a0884b8fe13a29848936216528334b31641364e8a71a429d2f0c311624c2c8670ea29c8906d06d23a4e49b2e511)
(k 8 34 0x49a9a0a9255390921c49685484b46f2c4599361c64e43a9720a91dc5a92f15e1368b8b912c448810184b313e3a88d89b10e1941a8a6534458451764ac4092911b2565286d10d15414a27c43a524bc35897a3613e9b96a15526d490488e21dc3f129256148408b21292d4c309c94a2d4a8836aea5c8a683aa1a474968921365448fa0a13d4dc9493925e1668fa6a1661dc22cb96141022ae5290510622c869662e467027d351061dc828b910e4e91b21a0e2398970b218c408931161224d8a50a52ec294670da4483b8a529220ccd44412e549390b90c42384d0ae21c2d8cd0c6204468a792216a5891f0598f23343092d0aa1d44086d0615d42e58526a30c0f6488932d5110650a91268d8ce058a363d8ee11b1ec8911f2545d02a42969ea728d86d2a636c4592f0ca434b18e32aa20c7b1112e45289f27e928a7))))
(br 139
(br 113
(k 6 21 0x17f09513e1f4a28b31121fd4f26e20c13953d5555c3792f0972ec13e448952f455c494bd58c9396e1dc9f93b)
(br 133
(br 191
(k 5 17 0x9d0ca32c339850de11a194b91024c49d93f13f5ac1c4870a63449794f)
(k 8 26 0x2254520a49c9d97d226172a793d2ba1222b4388a516a2cc5e98917328a27a17aa995a23e25c891cc1cc7f14552429c4b8a295a5d8a488915c06d0fcad0a62f4b911f63d2509727411f5c4a4a8a0d229cda9a731e2942d9764ec5ea5e1672ec27c9399d2c64ec968a7ab25ac4e9492621d45a95d304b697d27a408978bc92551449d592a64f49faaa18d514ae86916a30e27d551552f5290ab89724ea28ee27a8e88709f93129259c9399b2ba53d452aa4ec418568bb1069784f13b15c29e488be29e4ec670a719a2545889297a43852496a7e20cc392716213c9d8ee2be4fd7d0bd1662942b87710e57c408bca7e254aa98754c276555451a253cdb9a92d25249e8a4b362c557056a3e09e5d93a17b4a44a433ea7a8a2556b24a4b4a094915f64c4951f09894923ec994125261ca795554c29e5256b4fc4bd3b27c5ac525451292922549f474cb))
(br 143
(br 91
(br 92
(k 6 21 0x296564cb96928a4a4ad0974e41fca998d53cb68548974bc4e49d0d295a55d2d1256540fd05083294302a08b126e5cc274c32a65fc564a7a5eaa85393930454c928834442b4d114f2c6274529393264149a8528ce1b475)
(br 50
(k 7 20 0xbc9992fa5649280feac95f2d25b44ea6e2c56312a20c4953929253c5a4a795f2a6654ac9492c6948ac95f4d45c44a8bb2044b55709f0349764497f0af4946253d16a3342e24f57b4e42f8929262a61b45a8c133e9493b18533e5389795a3366246d92929e3043c84fa6a2242ed2f129654a98a52754501c8bb51505)
(k 8 29 0x3685687f0d65793726229c609111b65245d85152f2241fc7712f13537e63c5552f2929485ec9ca8aa08a5ab21864d511124504b189d2965c4369932be898a2a7619313a9c9412964bd7315519536a5049a9452749da7a2aa51428a9789d4a55305b52f2758917b28a67d7f1c51825ccc08b32aa254899111b61d44d5a755c2940714e54118657c27d110a55a4a48a4afe0e2658a08c227254854b362bea989cb124eafa061ae259cac8978bea29692da1843a8aaa525ccbe85da7a2b288894a6a3364d51314925e9b889afe26a9d89493558c8114514a4f44e9350ea2aa9b92913e96855ca587913e4ec978c127505113056a6e4b99f2e66dc2a553302276538db2aeba925)))
(br 83
(k 8 21 0x54c089204514db12a5683f93e444949554bc54d3f06f58c3b85a8aa8aaa226b4378d997660897a520ae5288d19c25e6082ecad564be9351b6445570aa98d28249488a964a49d93f3165f4c98a58ce4d4b1ae6056926295450ea2c461856aaa444b993527e55d390608ce204bb91127e2c46194927654caaa7a0c992912f2ecad2044f88d14a4e89c87d0ad1894e4888bb166398b89022c459ca98571662044f8b11934dca4a762a65157f1b3296aa89da5e00f9a924c7355c24c25d5314527c338412522f8bd8952bccb03f1162948897713a58c5d89c91a2c46184d4ad204418889393264ec5282aa6a4b430454a4a12657b5207f2b4468a915e49488a5e2ccb9)
(br 87
(k 8 24 0x28a15a1fc2249787534e20c598b527c2e85698636d4b03f89d52d730de15a498568928bd222244890cb0ae1d45a87334e4e49f06b2ee4984449f0ee254489891b6334378b91264eaf613b27a15c6d9a7152624444a52825142a465a724b4225251111fc0d656972a58a5ae63d86593b0895f46dd532e6494499810f6ba89493924ab189b8a5a7258819d5f09f4bc27c3317224c8894b13a3869b99f12f54cb18c32ec444a9a7e13d1bc3f89d2a64441644a98615a3a84e91115c514889b628a5e84e9262c42a42ccd12e557)
(br 75
(k 8 25 0x4bcab89b8ae25ec79852721c43482e8771a25cc4994f0a5a4aa993d15955c298710fc55d930cd18215c598ce0c12b4418f624a9a82a4368bd11a56856a5e1fc9c8b32e428a568de17220c2986b28a1224994a13e408a9937274224224298a5a5e20cabaaa6149c89ca7a6642e5354442945c8cd27a2244f89528a2044e45c93a524274a9093176254bd186be85e92d28a204338690ee5f44996326a6242953d12f44529073061112568bb10253c2252f09f15a294a49553061ac6f17d27425e5da520d22743e9371521e427c459761ac4aa7226e8984989a95a554a79130d62947b1350ad554409251252f497889aae2b84449f2cccb)
(k 8 25 0x6093d15a0734442b4930fa2541dc9eaaa4bc529354dc12660a8a15a548688672ec296888a927a2b4810652222b48914529e6d4a983920a2042f53b2262c4cb155272624e29451555642a4c98ad4bc0565aafa15a968aaa9215a4453519312a36a520ad24c4e4cb2520e630c555131fc30c892a62522252f04f162c08ae0f22241cd053124c46892f2921bc444bb25a166a29370fe0e432c9303c8f65a8979862725888893928a6089a888ad2224bf879312254569020c3444c394525e4dc32c9311130444aea26a5482eccb1522243f8b52949d)))))
(br 148
(br 91
(br 156
(k 7 16 0xaf8cb054da124d4f17629455511153514196514a54bc6145896d2c654caf8751822ed1d1b61621dc8e89f28a0d65685d09d24c5d88313d09d5149782923a4dc650a53445c858d551061fc8889ab026742e424c658b927441b0a5648e84ea8a1623c8aa578688b68b21dcb195d2b254ca29550d64bc388419592aa588b994e2ecb5)
(k 8 29 0x2b41c4194ad1862bea795d2da3029e92d04a14a4ea8a14ac2835056a8a504ae8b10fe4bc4e8aa15adb856b5244c9b94918258c3a856832c978932b49d0ba2f42b45e94a0ba3f94519d0ea32c790ad14e2ecd09520ea2f4c1292aa8388ad2d42be2bea987555454d5d30a30cd798f25e888ce856849abe53d1d2f254cb996709d5b4475632825a4475852ba6dcd49116240da568c310e654c294911d1621dc498a91865d8499126dcd48750af2d51b09717a2042b48913a03b474979370755543b8cb2bc4747f0ad1023385693e0fe5385e98225ea496325409f0f44993d0ee4b4d4b3e6bca792717a32cc79452365ad35))
(br 87
(k 8 25 0x4b84189f12e2aac68aeace4d54b30a1dcd298127a4fc57c5549d4e4554bb444a294f12a29c2723d83f93a4f42545aa8639e298625675ac50c88b3625c548491662865e8a5a5a07514d2f1431b42f4a504e9670922a55526a5d8a993546c092b392d514ad05a95a2c4df8bb474296889635241395143486b59cbe9351a217627cc495217653821cbb31246c1dc5714e25e888258d24e84e92a1528e8a28a50f615cad32c4443a865893059445390ce0f68e88e93e0924485294e2545f)
(br 67
(k 6 28 0xb593a4bcbb14aa2852b5265cb989b1453449a87f0bd2cc2a8c31622e425c7b0612542ed630da2a45a87507b46c139275451621765292f1521662e89caaa2545a8b90ea58c2187f53c32d1d)
(k 8 24 0x4f1761bc2ec2ec5697aa28aa8d61dc3d853cbb32c515390368aa46c3292613a20c8e86523615c5f14f17a528528bb444b185d84b5554bcb19391fc524ac96325a1d49ca7e17a32c9505691b22230c3f9769a8b980a4bd12620c2b8b993a6087b0ee2ccc092d02f54f2b21520e2608ad09a2256b51415c5f17d0209492aaa2ad62b49d32c3f8326608658ca17a56a8a1549c97323a17cd48968ea9781125d8f24b4458a915a2f4a512d44c5a824d3935e67c9f86d3021e45d8bd2c69a82ec790aa96a2ec9d30a4d42cc7b089126568cb97a1263680cc3aaaa2ee9793f2c61e45d865305110398cb24c5e8a525e4a834415ccb24c529631762d4b127c0cb27cc99895cc2793931e2aa978248de0ad4bd2d093abe3b8aa8cb4dc57d810fe15a32cc59812724f43787f2da13e9aa222e64e4c092d4fc25a9b8afaaa474a2ac6097a8a608c592a0895547516a2941c93d524a7))))
(br 83
(k 7 21 0x54c5ac305ab162af9bf32cb98b8a5a6bc52425aa99969f88e955153186399691124b5571714ec14aa295e1570caa2860a866bc9693b15e5a45709d93e2d4668c308d10233461b722944483116b2aea98ab8cb28a9f8a2a5a5a4ad0ad0812924e4aa92d514b70b70e63f8448a515a4e51131e1114e4c09771114ec57c6715f52432caf0c14742ba6e0ee272254aa8469025c4204b728255c9a9962b43793b0bb98288801b1e16e3f8488ad2bc9d)
(br 93
(k 8 25 0x6588914514532c9a9711368d9531262e29b89c8fe30c2bc790689622b45288b2dc2dca188957c1e4194a52720f43684899a26c589711a243825ccb15c292a28d12aa4d45b8194cb2943f93e2d425c8103095a2d49a8811262f496849912524730a504094a08911a5f5892aa5c4bc85712616e3884f94a09213e5284f05aba85baaea293532c204ad25a4e8c49770492946195713954c294ad24a16ea48b544415a445390e622c408409261454e45288125c4f8b50b55245252d1642cea283d28254c4d88b13a24c2dc4f26a2d49280de46a8aaf98f14111a26c458b10e629856a7e15e9b8630225493024b4a195d5142987327c46c870b7204a909d041032ad64b9710ba2dc498732ee30ca791d272a284b8f219650c8d95724ad591131e13aaa96905b881194a191b12663cab9552a4c1)
(k 8 22 0x5ba6e1115c4b586b2d22249693b1521821662d460a224b44494954c9d0b9a728e85549c93a5689caae16e49d2509f0b114a22c4491116621c578b70971ac569352741ac49073474cb04745296e4fc5a8b34e43d8c115a65492935049095292ba977222504da99526a4e82725b97716a26c968d62f4ab86718253c5695213f5c4ab8bd292448b888e8d12dc8886717a32c3b88907725c9f8448b72b44743f90e49a3609f32c8d98909f2b45b87f2764442e2578a91822dc4f98922427c2994126a304549891245d5495f42dc4f8932924089c84f982244248890de0865787f13946c153294cb19a1fc5a8b71ac9f8448a92b54511b2a657c578244569112bc4187f0ad27cab89c95f5544e4c127457d490af4744448709c9272ae20d5f24a6248d9450ce474a486f32c57)))))))
(br 143
(br 91
(br 130
(k 8 26 0x6517d09a8772aa24d572746745c912568a29412fa9585692b30c089515570892e42c91e2825d8a299615e15eb38b32569785e4a492f514c79595445345696217624c958c32c62c4c10b91768885f4ad49424ecc8cd12e2ec9292f1d409d2a52b0ea2d2a48c10f23344b8578772ec23cb90ae15ac682257720412d830631ec2545d9862be59a360444af29e64ca686d2243b824a4e0eec28792743389309d2b4ac8d10893041485903b2a43a8b124a4f8b493325e28ab184ba224953b)
(br 136
(k 8 28 0x5d92929403c92e9baf6346a484317b654abaaa182ac89ea560d25a8a48a89695dcad9595342526253d6041954ac9b8af27a12cbb57c2ec4f49744c13e5a9862be624cda7214e1849b9b63021d46da7626e6d4cc8baaf25a43e95934a14a40a6618327aaa9392924ecaf8a695569465589056aaaac963226a589c92b15a19452ca52e456cba8b546c124cd1774bc19c5795716644c6882bda91292a6b9894a7a344568bba265d84107915515e4e8592364a45298507f13a5692e15a46d390ad2e42e44e49d36c5a45691b0b2294cd4d46945c83c88f0ad2e4aaa9629c54cbb14a1765a8458c230c89830b0233525)
(br 83
(k 1 0 0x0)
(br 146
(k 4 13 0x44c618bb11636c57d552b24ecb189f25e5145c553)
(br 157
(k 3 3 0x9d14b4e463d29)
(br 141
(k 8 23 0x12a958bb0970a52ed451626a4ad82285d94a254a58bba5619a12aa8aa6152c78614952a69e85db2aa08a5866cbb27a6143e8c116224cbaa822542ec6119acf8548b88a95dd830cd12a25a5d8ea2829c8528bb2ce57d1313919a5243c88909492a958c11722c4504750fa25c5d92d102618af9530bb5dcb509504492aa688318229a598810ad294bb8cd0892a4cf8b8a5a09d0d24088f1525d82926ccbb256255452f43045c89593a6185689d1532ed310bd1825b4b497517223c2f4a56544ac1fc4ea723345496a25a5882ecbd1d52f0bb8b6a8266cad27a4bc5c54533a2beab81d92e176d18bb8c612e2ec9e9291a22554d0772cec18cd14d4e44e45d85da2655c988d128aad8674a28be2f261aa60964e4318cd12e4f4a895325e59d7b1772cd35)
(k 7 29 0x14d14d2746d863c93ab65f4b689cae6272ac8672ce624968bb1276341f95115b58d290b1a72ba99f15b5ec2e5332962fa12a3aaae08912aa697a0b50c2ac6555811761f4ad9590f24f4989332aea68b90e21766099b2e2172bf9892ea2f4a58cd152af836cbaaaa9b8948bb2ae504cb)))))))
(br 87
(k 8 28 0x17a2544f844b064b4ac8b113a2a45dcac8224ad0f6554931522cc4f89525cc384ea7614b236499852922a6aa8bbab22545492d28a5053713b4e44dc24d532aa624a493d28a236a68b92b2236948a929661c9dabe0bb27c6711105495a4e45d8b359c4a92b30e23c4f9551375652f17f049b02225552564e4a687f36c36c5b42f44489d2568d9851622365a9555a4272979662729e9891555e4335411552c62eca08b15244d45dd551625c84492a25e548978568cd4d4a492b0ee96830d4126aa295955c3444e86d28a55c548951626585c8ac9632aa2ecbd15f1dcc08b519a6142ecb323632ca093928a2a5250cd13a2d45287729c9385482b4669b649430d5555ca296712e15a6891b0d12444192f12a0f6598a2a4e25e234668ce58c2b4978b32ec4f8b10a715327ccb07b0ce30c54d6325614c658b6a8a256978b14ed05)
(br 141
(k 1 0 0x0)
(br 79
(br 155
(k 7 22 0x4ba7a2ec30cd11552e2144ad1552c69c85693d54414449a9630aa486dab21551e4248ad0711d4bd0ac95ab684b8d113a1945e9122aa4e425c7b0e66244ed7f332ba84485512e2b4a50c491229c658b33022a63f95f17630c6da4a8892728a4b454941)
(k 8 25 0x23c1824b99659c389750f60478fa8888892e1c4588b50f62226097919514c9d029a223983048f1dc4444495a12e1dd590db12e9c8a916719525c4792d4bc4e5270691b630c5a88f15a8986715315518209532c608bdaaab18aab3a8593513d2aa5045499d44c2953b088a769c866cc19812f26352736c15a9398618244c6589330e3928886d15236c8f0770c12220ee5aa9a29c4b93b152bb84a8ad6245352f05350b59d2d4a423c4489749425e09332d0b14a2f4a48c325c1cc32d4b2e22ccaa8c327e4f4a70ad604216608710e610b304a48d11522d4672fa4d4bb04ecad25c7b12f20aba8608329762b4529551b69284492f5fc304acaee1822768591e19b494b399329e30cbc89d2b660cbb93b1b65fc949350f655456a4e15a112828ee4e545))
(k 8 33 0x2b425440982182c495515223458860986498b317627425425ca490219caa9b325216a342564478953043c8aa92215a3197f5342b57d14d1dc12a609520935142483f33455cb312b09d9592d49387f096194228490aa25c55cc124a30c3795a2ccb903388f152102379824f43e95519a5f45a9252ec204750458a92b4938b32c62ed7531e1452522e4ad2342a6ab96211e61c668790c6254a50ad2750b0528c311a2c43488f0812d45495a29a3b93d2564a4489b608295a398750c6494478a2a76182ac8cd0812d42049512b176104aa9252cc4ec8d1992c413aa29860ce9a8479b654d2f26e4e41828589131254c9b88587e23c2d463129184978c69861bc4a4479b606919c7708125c30d3908b2ec2e4252ea15a468224ad2742b4a513733411e4088d2cd1104ba222c4c395711e19c9396330a27494882849a8a244888a91314942eca508114a23c951712cc49c570a92c50b2724dccb)))))
(br 158
(k 8 35 0x15f05398f1064d45d99f5accd93714555ccb14d5244dcbd24a4e4888444b736c2be898a9216a586da5a312578e3094b625c4aaaa633e4984f8a733e95943057a828d8222bc969292505372364a4a294329a57c8598613e1115c4b195b126524b48a916238c48a6e5353b05c49a9751525a49495d12a256a093b24e19c899331825b95529258cb5a6e26e6d82ed112ea4ed5f28a42ca19575dc09f16a2b49a89517a5b9390ce4ccb48b11529b91331651471856d372925cc5e93b2ee54c9699b31a4aca296b4a4a690b286d78929431bc2222aaa99632ae4949c8889865045496b1b64ec3f9134dc7186f28a42c970554af9713124e5372ce50c5dad624ca68db25a5249998b28a38cbb95327642d4f0888a795257c445391961624a95513e272899294dcc193b1b662ca29531c628a85a3a31e5253f)
(br 147
(br 113
(k 1 1 0xa3)
(br 91
(k 8 23 0x266be92b274a18db1865acad88f2b2474a792f27605da5e5489d2622a2af94f29a2664bcc09124ac57c414b130623c7712f2625389997225eac89997531230453d4d14e564af8775242fe20a8e9629da1a50432d13133226524a798326a4949c96b4dc1794bc4592b434a695d0da184348b52be5f49a9412f432c4a8555b126e544c09a930a2546099d0ee196a6a1a2b453535155524538b52764e48ea5212f2be604348bd23a22ca79292ec2ec9f2fe2e49c9492564ed45)
(k 8 28 0x2bc57d0b05c95e4743193b0e6978bb102176338434af30c0ca21a578b51522e52f08695eaa96318636c3392b21c2e5390870de388c11291962665794f26e5682043c8710b1a1a21a9d87126e2044352929a32853a3a3449a8caa0a53c9c99630c5a8154813045693e10b15a56cb197f3364e48e885ad64d4be93b1164dca788693e6592e09f28c32827c6593a8292526e474a28f62162aa948830ea2168e86f0f614c688c31290bb30c458630de2044f96b2ae42d0d29e2b417f534ab86f25e539251a24dca18750f630d3b272478304548872162743887b04eca727ccb43442cbb10b2b42be4750b29236c9d87b182a293705694e514618970f621c6d9370ea4d45a93b4a4a788f1334e4770cb11d1a127432cc10ad2e49787542cc785ca662c49b81bd252d655c4392f2868685545254532c9ca522769a8ab9b62bc434710ad1ec690bb24a5e913)))
(br 133
(k 1 0 0x0)
(br 113
(k 6 24 0x11d08d8b32dcab89114f2aab382f44a96e9585b8ae18c2ec9f1025652f0b54e42547714f24ca1849a4a2363d89727654c5393f)
(br 91
(br 151
(br 149
(k 6 18 0xa495515517b444c394f3261868d8a70d9863445770bd95e4446908312a5a8a6a8a0a921a448a32f52908da528e853aae4ec92905)
(k 8 31 0xb514a14a579111968d9432625e4c29351a2414bb1462544f97f24a56422441865a922a4928448a909f294294bd2b2494c284e8620fa2d859d5b32cbb09d07508daee5d959224348cb24a61443b360a5274b30829766886592a1768ea1a19f03e2a46a5530ae5653314b5dc9891d30a3444cd795544c4c994b2ae2d454d1b29e47825c4e8bb26221d1b4e414f2a6ad8b52225d95528649454d312b22c49d95a089434659391625cca7032cb125a444c68bd46c5d45e535262414bb27620aa49432b24944f8a72aaa885984e91d4348288117a2a4475112e4044aa2ac8688c4a1a5e43197f2d6bb9492622b2a78b4a3a24a548aca725d93b4dc344bd94951419625a5e8b312a17a4f94a1b4608a92b215432c349492da2f43c9590bd1951e4b6a2232aa68418752541d45d0c23445dcad152aa8d88ad1945a8888b112a9c93b05b17aa282a8b547529))
(k 8 29 0x1770752a258c3187f1865645484494a2b65a8a9a4a51446ca9a8253cbb14144c2aa8e93115f2aeae92d222524ac8a0aa623ad288896a0bb46d4f0474af46c4b95522627d39181495330608ea2b65a94513a50458d2513e44c8f15504b5532ed7f13a614434aa95b1726149298f5c43d8aa92550444cc32722822ecad949272af8aa93e2224951b0bb53ca2b0608114a4e8b136c63d6b0c994b28668cc196b15a474619111021fc6889f2ecbf888a26102538b92b253d350958c252ca899328230a2b4659af2ec869491826944a99d31e18617767caf12a6fc589410fe15ea98cb26636cd287909d57c4450d0ee4ac0fe4495f11e2d496877305551132a458d6b12d624a7850d0d474ae8af9534e52915b1754353b))
(k 8 30 0xa989b1334144a8bd2562b44446f13308929e2945187b15a4cc5aab61ac3f89508e2742b94926212e9c92b46c44456cb397713612ca78a92ec95a1a1622a24ccbb27c21a4784791b25c9c8b520a11c4a89f2562b45198611b5acbaa8a21a46c5989f19c1512244da222b45291b2564e43da6e1962ec4ac274599512ce574b6aaa4ed111552b4368a928a14a14a444bb46c2a48692b19419c9516a0874345d8972c425c5d9372b210e58a7294846c598a9162434829764ac5ac7b13e28a949874744cca892927219c6188f15a444a715711a4944484b8a719a56c589852ee51492957434db)))))))))))
(br 141
(br 103
(br 134
(k 8 34 0x368b908520a4dc1052624293326a2c565312282719252c260483a5624ab7836af256c45d8317f5d42bc50a3a17610a97861162a4895898a662c952141133474449524a84fd6544c20a254af9452fe2244396b2865049f92520e4dca90af2c495aa210e4ac82b1a5c43a824a4d42a9521a45b88f12a2f238a3a0f2428478b61f44088911d284214a50b725e2152b334574a298912f4c4414e333e6444cc5b8a4a622e49b82dd2b2a426d2f04923c2c47106e2cc16e828da5d8ba8b91d453495aa22569a84bcbb20a45cb89355fc5a5070f64e85249999a5342264eaa21643391d44436e2e52f05d45c56d570266369766a8a12fe1844e9621ec4bc67040a9266a5a19a12a5b8a11312cca98c31760775951311a2ae2dcb10854b445d3f0b74ac28254945414a6866a2235501)
(br 84
(br 128
(k 8 27 0x4745988128e5844785d149129574ba849a2e5a84ab0229251d5123e1669c89ea5a16a2928e86f0942d4bb0a4a6e4a4b71372a251cc0836aba5249c86923e4b4cd07b16a588474968b70a65d46696a0ca5891f0b72bcce8668d22488b84aa3a4882d2544932ae4c4b58812da5d49ca9610e9690a0955d4ab91f2da4b45d48e9221245ba820a107324c4748f2d45888515e15e4d8399665045b13906b0ba23ca195b11a54cb995727e2649ca7a27a9888e90e57c8f92d1474a445c8f8ad11d2bc4789752c27a8b97613d4a5910b326e4fc8ba821411b4b284d05a0812b4450f2224468650ba12b2b51d149584cd5148984a8429121024d842aea1744e416d452a225cab8b72b45897916614545c5995d2924fc9ca7a27251c8f04504ba829f8b147c16e9c97734657c5991f1ed05)
(br 130
(k 8 23 0xbb1351268f94f1722c42b4b708f95a1eca99432bc181505353365153d0a9a3e9788fb3a624ae85d8773542a2a390a13f15e5696628e0f65692f176574b288519c4d5170d53125745c99115d5c42e85b95a664d28a0b0215a9a9570cea82294ab9812e22e4b693d10e2cd4519a958124af12e41ca394306715a9984e90a0925d8a784a10a2c82c92244d390abaa22dc8385699a5e4318b322e2ae505472a64ac6053949430259448a2e55c9293319a54495a3a16d14a4f483a566044e4950fa126355470b725c2e53f0a526c234b306723c2cc910b715e26c349621aa27ac0899843a56a29350b1494515392ec2441e94113a2cc318f627a4bca892502d90a5449e88d19a9c88b94f25e5f54547549)
(br 159
(k 1 1 0x91)
(br 143
(k 1 0 0x0)
(br 137
(k 4 7 0x296282a39512be49437973)
(br 146
(k 6 17 0xa3839866a2e28e4396a2a2c08b112e26c9b8af474ae8a991728e574b58a55144753113d13d604449791470cd4f43e88516a2ed492a628ea89310ada6a294b59514dcaeaae23a9992d)
(br 88
(k 6 19 0x292354348da4e4998b50b6274838b30690f45288d07b136488af08e8ee3549c8b304d1644886925a2d44b96b264448bb)
(br 102
(k 6 19 0xa10ee2dc8f0932b48b82a92e26c1dc5096611e328af0254af4d437917136142598b70ca3ca3a0b523c5b8990425144087d06a1549ea5a5ac2dc4acad0aa0d45a89a274448a5)
(br 174
(k 2 2 0x9c891)
(br 149
(k 6 18 0x1b53d0aa149474a8881112a289d0772d49684d9511124284a815451d6512a5451d2e6a590e0c09514f43e9333868e92d1765ac949454d452d3108e90e0874754513a5444488d2d62052f0916449c8a5)
(k 8 31 0xa484f4b563c56885322145474a8a5e60cb5977097a92a382551d2bc4e58111d5d42a6a3ac211d4e55f28612a9985251d5044bd2d037a7a5dc3395f2d651ca08791722b499a0e0b54f4a28552ea4b4a8a6e0933428e87718427a2d4a117655c978caa922bc4289e9753421bc579412ae2b497a8a2923088ea5a8b88913a0382a496e9783d94545cc08af11a22e5157d1392d2498a28de8e9334a45282e51d33625c4e4af15a69c4395f2ae4cc0f24bc4a87d11e21d1d3365c4ab951076524b71395fc24cbb11214f5246f2d611d4e4475753224bcbb88951c54d2d102294a0aca1750c09492ae64d691691ccd2a7a69c30897a72272a58b0973173154309332723b81553d09216c129c936a1f4309335045d4b2a8a13d41c43aa21651662bd3d1bc594a8a5a8e89d1124a53504a8772d4a08af053ca9a7a2351d10e5fc5294116c4294b12f5244e88ba525444f52d26651531)))))))))))
(br 89
(br 128
(k 7 21 0x4444e4af2961a48f88d0491393544a89114b2643d81e90207a3684f176508279111761cc579492ae2043086d26c52c8f03492a5682d4874b44f416aa3a7289848a0a2c43784e47104396a3d9411452343491f0aa2928283d95a1363785a95e2c41ec953344446691710223c5694925a47cb7)
(br 130
(k 6 15 0x1490bb0714e42049127444ca511a2544d4ad16d1cc4382949d2bc2b46aa8a19a8f8578b48bb1228891d15a1657705d917274b9)
(br 146
(k 5 15 0x15e55ca4a7a26e6682854730e4a4a990e09c6cd131491bc5b92d2d62949f91f)
(br 78
(k 6 22 0x790794dc4c87716e1ec4d49108215d4f439a722729581ec791aa2dc208992c21a456a2e1765a4488496241ec89972122a4a224a42b40eaa3a724acc094d2824c45d8b729247c9489e04f4bd2d162254a2953)
(k 8 24 0x8ba222444453511a9c8550da0e6bb850aa21225d852a5211121c5299f0aa1845d97711a2e44c9aa53c26d3112a1222f29e9292924c41a44c91f2a25b49496f4ac2bd390872ec4bd4f0af254b50b527251ca59171aa5943495d2b42441ecb551426a2949116a0e25d838b022221ed770d22bc958a395a2dca794111a254a299a54c0ad1744e53524435488951292a3835488a962643091715a53c3983c95e1dca492911e15eb78bb2d41574d55b2624ac51d5333663ca79172529686f13d132254ab94911e2b4b70338f6524ab91728e1d44448f0a12543788d16e66a3a15a2643c83c9421c44f4d52624a4528b712a47cb1061c39a6a0faa58bb07b5741e41e5353544fc5a8da0c63485a972272cd89c99a888489392d22546ab02272475312822225b92925a53d13)))))
(br 146
(k 6 30 0x4e44f4b52824ac82a3a22442a2e4a424d310cd514b58ee4cca195b29a57ca58c09574dc2ed3f0b2a2e9a95d0b921c8f84e49b15a1142786314247cb10af4b4a8913)
(br 139
(br 64
(k 6 15 0x2ec5a98d186254c0a92112264509111113353d1114fc2ec971112024f53105aa7a33488a6e0b55743c9454a4284b49310cd2645c9294d42b4448b92522dca994529e5252d)
(br 150
(k 5 16 0x2b42dcb113228e9a8d511228e8888528a274771394f40ee58a5254c9794b)
(br 148
(k 5 19 0x2d42d4588a58a12bc950b50de67cc886d11a2b4428931122e5452921392dd2f13d16c8885a93a29451d35)
(br 59
(k 8 22 0x27224415c5b89e95e5082495a13c4dc5d0b52c413d9f0b5644a0861056a8a2d4ab92b16e668668da0961bc38cb72150126a1734e4498950da0fe1b579147244a08b2b1e1490f2215395b435436b020f2ab89ca8a32219a4ca562729a8b28b2ade9b85a94558454ca394f31e28ac085a945524ab8855a51d15d1494f44883d96a1a45e5773024dcb09691128889e8959310d241c3d9375744d54910a2b4a095329e5144a93a13d2226042ed692ca5bcc78c34ac6697915a25c9f84a8710f629e5689318612a5b8588fa445391474d505)
(k 7 30 0x4e42642842dcb296a4bc4d8b11aa1242da721bca39612822f2a48b2a8a134ab86ab022e51d2ba274294568256498752dc428490b61a4589811862949d09d2e5051051129a8528c31622d44992215e5245b93111a30c4e89114a2c45687d112284b696b2ba414cd17604996e5dc399790a116a5dd7506d16a5694b14f25c4889b1863361cc3343b12e604a595e4a856a0a0fe2bcb117680911)))))
(k 8 41 0x55cb74ac9f8930f62344b49b1572c44c90503196e1cc3d89715e26c9d0af2444788090215e0934aca127e23cb508116e2845aaf620a1943a8d516a214a289311223c9f8ee28a28e53ca195f19cc792f08513925e5a98f2d65ccb7981112958592ae28a4a5512261d4a09532624f46683354d2ea5f4a99350a65e44285d29244c949810c62343a86f04f56936a4a47181b88a614379454acc09132f25d49a96e25238c870770fe508958b51c42d47b03b1c69c82653523d1d07b0de4895d0af4fc4e4959aa2724b88093611d26a5784f0de1323989a8c61ecae8d51121d43489b13525cb10b51264d43a9810838994749b96b25e578971365749f98626a828a50498694748288e93228ebc8bcaae574ad056a0a16e06e2bd051021a4588a10a6544618ad19a1d52b04b2d4989292749504ea0a8f911))))))
(br 91
(br 128
(br 143
(k 6 19 0x1670b4945504b39891625452b26228aa993725a20aa48b52721522d49396f2f6594a493128212a9c96d25a948a0a2620a888bd)
(br 107
(k 7 24 0x2ea2a4329572a64cca689b95e4a48e92a2ea4cc3f8790ba534888549429e89e9572224084a93228c8982a55d2c415286aa210a2c454d452ca504998a32225353908e9529688994923c5e84a8af0af11725454a7a13a2bc410ba1023c84cb060952bcb122628c1fd1113723a59c9488714644cbb9272a2514969332ae4445f2d42bc9c8c329a444b29770c2474ad9432ae5442c86311e25505)
(br 139
(br 87
(k 7 18 0x4154510e548b10f20fe292a28c327413254a3a0feae850450a8a8685496f3344f4264951625c4194592ba334b504aa8a3342c87f12e1d85adab0dc13a4a90d0d21bc548c30f660c4194519a21ca18b60792d42a45b0d62641e47109e0dc2550d0525844492611212e1ed451260dc3f89ea721265a90d344254bd)
(br 167
(k 8 30 0x27238c142574791391265a8bb0ad5947f33e176c888907f1451325aaae0c227a9c9453024a4249611022649397112e2ec44a9216a2e82f8810f21dc8715d28a474b29ad33e6442747f1a45d45d5491bc1295254503c9423f8990b6634688ad0792c4bd9910c25944f03ca728281d8751761942382f07e17c37897126224868990892740984a89d0f61bc2e88715a3b89c84a28aab84e8f21aa3488290212a6883f88712410eb391d07e49c178792d48505b28e5145a83795a66827449a8a658bd04192a2842788917608938c508cb292335450952d45e8155812ce32c568bd11225c17c2f24ca9)
(k 8 25 0x2ba12a938334b51662b42c4a11122644e939066aca1a2a4a8a2524dc7f0cd62c24e4397b2ea1e4589372864ac49d292da67d6757c2be668a9149514b4849ca4abeb3a1a1494ac645612860de2d8374141649894127265ca38bb1a22f45686f07f25449899145274302cfa860ad1fd5d1832ca51ca48491322f48882f13959cb50a1a8a51c34a5213a1b89615f5d48283f9323346591117a2565089312e1f81dc24c5f142584939471762b4ababe444689860950de345451454145151d09d0dc1fd8f08297524eafaba2be6185699a0fe5885b13c1fc618668c32553d)))
(k 8 28 0x2822d9872f24c46a96560cb992b28630cc682dad6434ad95f13d2ea12e66a3a12b25486a0a0b644ca493d19a574ada9e20a4ad4505155f125670a7a8a2f4a48898922c52905f27a51cb592d13a4c4c295d2ce4e42f4a4850962274c89134a4b504a47b2744b88f17a1b82758f2d6434958a481bd2b3464a8b316a2f45092d04e56c868c32ceb78868e32b657871a8a61ca3089952544ba93d2ee1fc4f4b50774b49c8cf8a4a7a27aba82c89644cc1857d8f2ee2aeb7939504a1af617563cb58b2aee44cc188972c13a86a222be5acbb05ad1d0f65245dca4a8250c8695e13c1f9110fed18668772722743c986099a92499b32d668c3583b1411fc61983226a389684aa7a44c5d55f2f42ae2f5412d623cc091335e51c5a94529eae80ad2bd1d0af5053d28e9584757b0475472a58f11d4b4888c314560c958c602f93a2a55f19a28a4796611116a4f4a49390fe254a295e19a2755f15249cb5ace9b953))))
(br 130
(br 113
(k 5 16 0xb28a94ac9992526a5445253915e23c15257976126b6859caf5dc83841c851625dc3695116441d1d)
(br 143
(k 7 24 0x4bc9382b4409a512a16caba8e534a4a6a2bc24d2b0959524f4a697115a344b10bb87b2a49d0832cc334750cd63420c790fe08315a57cad98d2da5e4a8a8a59c3a90a1526082c5350893444b88f06630c25d2f08a13a958549021fca68cd1825d844d470999574d55f49430511)
(k 8 29 0x14f24e27251c67c9d165304ab8568de4d41968b90d26a2b4958a349cb111e15d2752f0a79572c22649788f274a491d1a215c1e4932bc2de8387515a1fc5249d21a3055b08e9391072545189313a5886709d1d43f98d10224e868ad182a880da588d1504a495109a19c2a4ad1264484bd2b29ea2820ea38ee24c578b33342920cb24e30c8e8831329ca7a224319250da514978a51028b95726a23cad95121a6b8850a2a2e4ac2c87d10a25ead8c127220c544a499f0f25b4898810fa56c9399b22e4749c8a503b9124395221a4b84b93d256534569a213d63c8f09d2561dcb29b731e6345295722eaf845d5f2925bc9783f0c659c21d2b09ea388686e1fc2bc4388f35c4f4932ec45ca38b319a8885485d89e09e4a91d0bb434319111112cc525470ee23aa78932ae4ad33)))
(br 134
(k 8 27 0x24a4cca496911260c6188f05dd8f2564cd372ec29447aa623a8396712b49c60c2a2c79765aca99072669a818d1414cd8f36e62458a5a1245e85e982334548d12ae5d9450d768c07a524d709d2a44b8cd1a21fd7b05cd4928a5d9371a266ca6ace2cc95a5e1354dc2ed1d306498619530bb4cca4860a3a1a45c95710659c6b8a3444282534aea6e63420ea0935222a892728aaf91712b2922542bc958850de16c998418fe1ec3e8b311e2552f2962f28e8a316223aa884e8651aa4944a88f2be5448eae241ce3)
(br 142
(br 113
(k 6 21 0xa29424cca88d11661945e89a9784292a4d4929072ca0c8a5ab29251514e57512f5e44bc611454dc494b112712a2bc5d4612864b42bcb10ee0ee4bca328e1628393712625e9c8b594752c49cbb12f23cb5)
(br 93
(k 7 29 0x12f09e548a48d2204a68710ea09496a9793725a23c23c4085a8ee5489c8fe102279420f24b83b90a13d03b91e5a9422bc378a292e5e85e8a491e6082f48508f2a43b95112d4ac9c8b50a911e4d4959a211e198412b425e4acb2925284579621821023447f2ee2bc4f45f11e5345e9260ee8988b8b515a6682964c4d726e1bc579252a49c8690824b46a8650ea1c43e8850fe57c318cd2262c49591725e25c87)
(br 71
(k 1 1 0xa9)
(br 94
(k 4 11 0x1aa4949a87512a6345aa7a5445c975)
(br 153
(k 5 12 0xa324cd134625a97853d532cc40897a8e1529a91313935c2cd29)
(br 168
(k 6 19 0x27a152978751661e496854b6a4e4608cd0d15d42a4598c115a4b43baca29292828cc11522bc97a4e25e16a9385794655c5994719a24e968898fe9a8548650da4b4518491722bc5687924a1d40bc3f935264d72c442881)
(k 8 29 0x2bc5c8d10a0952131166948cb26e55c2a549056a8e534a093126e96ad2584255810b51524c4a4aca5d44a42a4950b24c4a48a335a2b53919a2ea305252e220e19ab0a6a1521372921dc3c96a9c99119a2e4d12c426e4bc51c354a945c9a8a3b222e4b110a515790d744c2844c8b51a21663c91319a0f25183b8b319a2bd2b10a2547504a45494b19aa7a92152585351275bc54caf12f2d41a22cc6091333ea398110a2bcaf8771fcab894a0e4dcc29452e2ad82f9020c110e56ca9b1e1c4bb9471aa22e1b40c794945d3932a534950e23043696a588308a69272bd2b03f182ab82c4a96040dc3faea0da28c6f0931aa1bc248571e40e28ba8a1321264a8ea3340baae255cbe94129a51c3795b2ee1d92905a60493962124a29a20ca3543c8cd152978a29021425982bd692ea50c6a8ad14251c3f8b316a9a84a49525e25c438711021d4a29964453d)))))))
(br 107
(k 3 4 0x890ee304bb)
(br 131
(k 5 15 0xb9ace28aba98324e9c8a917a5acbb98f33e5bc4e8af)
(k 8 30 0xb3845d674e4a094d35a4cc5a93153c3f9bb2ae4dcc1858ade5dc4789b95e63c23d9f06f6441ec4e54926a18458951043ace968891022924a81395e1b42848f1392a459cbd13913c2a4b331e55d2f13912f0b224ca396b286b397b33e62c2f98f1662625497728c1314bca494153c8b88bb6667c968af2ee25436ae212d26a534c096528e24caf8af4e54b05aabe28c379970fe6344996b2824bc9c85498f4a4998a7a8e25e215171174b452d6f14b4952b1170958632844085f0851fd2f28e2663783f92e1dc4797626a11e25c3b95d29e5d9330fe15ead94308745cb89310bb2c449c9526e1674ad3912f5dc5193a2622b45c98d27259c958811321dcc08a328e4a4438c31290cd4e45a8c11328b9131692525344c88512f4e43358113d30cb69652a23051f16618615a4f51308122647c5aa522ec9d094a5a14a8b85d93a4482649485d9a29784ea3e2562247908723e4995312b33424cc15dd11)))))))
(br 107
(k 8 35 0x1291622e454837a560672a44bd4527a5f49484796a1366186b0ea1c42a52b1962645090e19654d7f12f1ec518a488998659c3d8a328a8082eca490106f4ac9c975474ae8a35bc2f85d95e25e304548752542c47f0c32249f860a0a0d24049d14a10e9289784155120219d4909d21430d7909d2e4658809461a43c8a51522bd0d02d4a88770be594c30b54f45286f1722b4958c120a5d861a022a2578808f61fc519394441d45d8b526a2044a97d0b54042f5251672149f8429014142a49799625a2e4a489909b3049ca2219625a2b51122426a6593a26e86823a94936404528b50d63d8888be0ee4a4ae89d1220ee8092d0995f42ed111012a42f4a50b11fc868952bd1709d17a4d4948b117b47533)
(br 163
(k 8 32 0x2c4524524b12ca5bd1d2ce19cae95726a344448c78b116a5bc9c9c632c95835860a4e2cc829432ce5dc89824e8095d644609530b12023453d02e22e829670ad8de202a2a7223a3352d10520e4891353cab88e88728c22e5898623c9a92e11e54c9594522e2cd2526611d1862744996b53c9386b0b121c4898326a494a595720a5d84e4718cb17a49cbb893a0267c898b353c2de58927183404ab8cb2ce2cc6192d1bc525331764ac9aafe0b90d52ec568c11012cc5aa2e2f46597722630d3f02c42cd050b3404495571424d4948a7a5a4b8b545c4792b2263f88093f444272588a910a5bc6694b0cd4fcb395d1a24aca288908f38d5f053c4f166808c325a20e09e88125d691fca28a2a0238c5a8a319a52d1d0b167c9583fa6a1c6af96724a444999134dc8f92f)
(br 143
(k 6 22 0x292292688bb1494ac608b92222944dcb30c34e42cd310bb2a4c7863057a0a4fc9302bc9595a9a97d1575245f57131e2ec27a66a222cc98aa61a24450109795e948810808b52ca29458895152514af2f496925)
(br 175
(k 8 31 0x853449889d0bd4bc4a8a916629424e8ea6a11288888a7e24c5141454e493a02a78828c331e505491a14c45a97125e2c4959790ba26265c5152920a2ca9585a8992c49785d2728e85d466a3ab79110cd29221c0ee24d0115c97895a0a32ccb8a4ace16aa78549622e55d111080a8a32cba91a2644156f28230c498618b51224a92f1625949d14a4d51717d1312522024a92615c2d4bd22228a2e8a526aa188e83ba22a984051d56c30d2508b91129653cad94d2825142f4934050d0589865048b8cb17a574a288518259c4894b19a2748296f15a83865d01066a3a4c4931665bc479411012c48694d24e204529352224bc519252a244d370674cc152599573422ec5a87b2d623cbe98f1021dce3)
(br 131
(k 6 19 0x8b9390b52a4a987f3224ac688c185e8c30bd2d45688b99a0ee60a7a1fc68962224bf93f05a8a912a58854a0a4fc9288154429e618a90a932ca893a15e4e53309ca5247828c6089d29e12e45c911725893f11e868e3)
(br 87
(br 139
(k 8 33 0xba5888913a524958ad12f574b389528a4d4244888234b30a54442786d1523c85daea2849a92b0b3514568931a22d4125310b217624d290ad12617c5a8a14746188e9393341b52d10505b334969450fe30c4393207b63c32c66a6a1745a85a9264a41ec7f14a4b4b10932f42b46592a1052ec894f424c0aa4995a264b48910ea2d46187f0b52724a454861a0a2c44c9a21325989c9312525245695728624c4ca222f415a3345e93123a6045886724c4392a10e2b45087513a264178571832c4cb40417a63c3c8cd0a121c5ac4992a1262b8378fe808808cd5bc4151111d4bc2e97d14a23a9690a20a32c2a49587f0da2ec529622f44292d112574b3a4a0bd24c588cd22228a989272fa32d0d)
(k 7 26 0x2ec82837a024943484d5512924750d2b64a44a8214e32b632c5289c90508f4a4b295b30613c9f96b27a4389e95a4c449c2d6598e321c19859b6660cbda3a11e2f494854966a98569350a938c890674cc2345e8b125c4ac7184a8de4b45685d966344988572524e89a8bd1522747b049cbb474c305853d4d4b388914a5444ea6e13a15a5983f8d117a2442cd392ec274598f68884882f53326e4d423c61ab619c56ccb14f54cbb1624ac3da1a97893))
(k 8 25 0xde968932921e4c08c12728e8508d11522b4c186b5143b97b1122749f8a2a6259c4a9430b114a2f45249c982222668589261625685093219a3689c84929e1b4a289326e4e882a6a2ae2f45093f1265488e8a91114e531030449474508a92ba59c4e86d27e9485d92f2244e52d4f45c41dc7f27e9297f21a19620a8886696219a568a28ad0c22644f03799a4289f94f15a334498950ea21c3d89905732c508379624e8588cd166204a902b8872cc2751117c2c4c317a8082cc5da9e4dcb58771265bc9f83d962414e3)))))))))
(br 147
(br 128
(br 106
(k 8 24 0x14621cbf96605993e0f24093510e4e9492ae24409d27c9fa8a5a865a9e081292624949390220e4b293e2b4bb0ad1660fcd39650f6214348de0f24aa2e1422745a82993e56cb109f2761e44a9860c351427cb54741024ea262164784ed55282664a884fafa26ab298d29251c958950955142c48988511e0f24b859b5a162c2967296254aa90523a5257531226aab8812168f816c59d4515f5243092a2b49d82d9621352c4491394cc478588ba92a2145688131222494a3e22e2c4b50b11422048998f1455a4bf84292a2cc2d88f16a4384d51f0895155902483c94351455c5b08b2d5170c24ecad93311e9e8a31494741845091d306584a196b282574448ad13aa88a28588492ae1c4308812ce56c53ad22b4124892264cc5188f2a247caca0a5b8a491f2265746186d21645c308891622b43489512e5e90d)
(br 143
(k 7 27 0xa089caaa474d120a2b212a1520f24f91331658ca099916755cb715932c3a84e93216a4a4b14e45655125a4dd3517a28a57cc9a561a31454ac8996e1865389717a2cd7715728a4ac94a8e1860c28c35f49d26e504949452b29c854aee26e5e8f6272525890ab8891162a4a896926653c2555f296a289aa6e1475156517d5dcc792d17a5bcaa90523a2be505675d49f90b)
(br 101
(br 139
(k 8 28 0x2aa4e81d49c8852ee52c9d949554508ad17a4742e824a1a1ccbe95904920457427294aaa435851752962c41baca165434651392821943995f23a4c4cc89715a0d2548d121a8282e90d245690869524d43a8b4aca2446d17d1494344899a13a06d674b594927a50ca595e174ac88129e42ca3aae10b57c2cc5f45990222c5b8391052a49a8a127c2855909f2d6a584e99a0b70ae2655f29e2ec5d1432b42789e85b93511250d051a22b4a48cd4ec27cd713f1ac06b2dcb09491941d87321a2ae4e8b5a865dca085709152c4fd3508729c3348d2bd45)
(k 7 28 0x4f85245893e538d117a2b44b94f05d93e4145897d31a5d4968852d2334ae96b2bc8985a50d26a10d4742c286a0a5649494129ea296e13e564c78b4ad64f45694129e44d4305788b4345149e93157cb3889132524a09590b72929a8afa2653d570b70aea264fa8e0258391022ec9f3125a4a1a1a9f8204a704284fcb320a2245f29cac86d5ac5189914251c584ad0a75fcbe84f13f2c429c8f08f55cb789e89f2f421ca3a9215a4b94f1a285939))
(br 133
(k 1 0 0x0)
(br 71
(k 6 22 0x13b0a747441535132ab8a116a2f42c2515574f43352d1575744356918f13c3189f0cd56455d132dc10d1dc8296b26a5b8c32bc12a9a95a4fc27d39)
(br 159
(k 4 9 0x4a4564b5a865249684c9ae4ec5e90d)
(br 156
(k 8 27 0x2d46886181dc1285787d16c1b8b52746885bc951a22a44b9454a4bf8b308520a4f44389506e13a3294529eaf85097622cb728e06b2dc9494e1352ea0d2b785ac9d514b72ca23494821c5b11a2ccaf1bc64c16f4ed6910e4f4df95f29e4e84e96a2842852915e0b71a4750972ec3d93e2be256a29c619a2524e8ae13a48a2e09515e20c248bb07922c2748509d2851726655c2b9ae22e5bc5385d12e3985145987509d1e4428912b244c4a84f362226244ad04f30c30ca10b7344588a386b2d4514e345c999321a251937)
(br 107
(k 5 17 0xa1853d1713ea28a326651c55d3b25a5049b886a262d29482a50d4d42d5492dc1e4c3)
(br 137
(k 4 8 0x274584d125216e86894a5a264b7935)
(br 75
(k 6 19 0x4b50d0b7a1a2ccc78920dc9a98329e5b9470da2d22b4a39611325bc29e38c1b4bb50c3596f26a51c3b8b35143165baba16e1b82a49d27d1705ba3a9988b9221c6518a7)
(br 87
(k 7 28 0x5395906f2b22f49695d26e56816c4f93b45c4497f13115a249610ab892a489910d5d455d6b09f13a434988a292a585051595442753d0bb4d4a088b9452b294858a5a2ae8e8ab8438d65a84e8a115c43460c7756c0ee5549a9294345e8990d65dcb58d128c4349a89f4dc5dc9a8b513227cac94128a4a53313538cb7)
(k 8 25 0x14514e56813a248a4a8a14e8e8408ae56d572522f49685a5172922c49f11713c27c5e86e2ae99827c8128a0ecc293528c59cb51c628a2ba4e8b798313a284a38b520a28d4313e6ccc39332be56d4f26e0bca8a1749b9612a4a488715728c4c447505334689591572c42a2b789f4ec55cbd1422925bc4f2522ae9684f92914945c50d6b2ea585690a78a750c3716f26a53c4f9294cd0d0e3183312414ac977282474bf87b1591625383b9c6ab82cca733457c8b85b2d63348eac22f45dc829672ba564a0929292515330a722e5a8aba5a13a9d8a309d0e309d29ccd8671122ec2924e8f619a5155f106ab8348955a44ed331172d457c589592764a4a10a289529e5049e8d12925dc718de519875bc4349e89d22e4dc9f17cb7))))))))))))
(br 113
(k 8 32 0x22e1332dcb79252be9589586f51c9f809996e8686b2e62056727e2cca39769785cd1724422e5d82bc319252eca59331722cc3a89117a97aba2ba43496ac612d4bcaf87711625cbb98315e5345987517a5f49a88111a51c9e8b11228e8a293229e14e9796a25e9d818f4bcad95f24a5351d0c655cac93d2ce2cc3b95d1122945489d0de5b8f625e518a68d529e4fc968972c624459cbb5441225d87b23c1250a510e96a8e5f42144c93d2044fc3f12f63c2585f1471bc1a55f12f2c4a70b54ac5ea1623a1dc859b72ba53c438af2ce22cbf93f12e2a44ea0e1490aea2e4289d1572c64196e292598428a72ca5bc48a5a16a51837a4a0de25e5397610a8e8b185cc4e8b32dd2f1320fc2dca297d26a20c9995b57c9588b14651c4b8771765088ba7e25e9d8b995e23d39)
(br 130
(br 143
(k 8 23 0x9a8b784d4ad504528730cd204a39b61023355910726a4fca395227e2a427454a6a28e4f8915f455cb11452ec2ea4f9aa0ad1aa164bc89715e335512cc2dcab883a6a6886890726a2cc6a96328e4fcb90a289f162335352de6591d1514941b42454d1b667c659332ae2dc8e9251722a4839821522ccbe8a29b61b4ac96331a4cc4f9252de304b48d54c4089214514a92dc9a83998628a4886a9762cc3549f0b72bcc2828a53aae988751620db55c9d05c89d41cc28d550429c608a293b28e5f4b723a27ca6b022622624e8813352b)
(br 101
(k 8 40 0x13116b286152978af20e5349d5a43c84bd312865754510b1aa42860ace1454f4b79a73325f43a94f28e3055911733406d5141880b327c3a8832824e8c09761f40dca516229c2daba33a63cb7b322bac295f29e1475146919d4c48ead228a9a8e588ea16428ae95e8b9891355642161b45288535a8b98515e2c4992ca335612b628aa88274988852fe475171aa5f4ac96110222c6684b982544ad94755c518a2a6628a6882c289a6a4785445393b2a427cbb16b23c4392f22e2a2859970b741c42cbc8d72c6634a18a322e4ec468b12be2bcb2ac21522ec6b982072176a8ab22d62049a8d28682de29ccd9a332662cb39592be584a38bb2860b6ab8c14f41b84f45c0be2bc6699926a53d172ce22c839735140772744a88b45cb38b314e1ccb127629e12425c5982725ea39671432ec9f26628cad9510bb23d39)
(br 87
(k 7 30 0xbb098a7a2ec248690e216604945cb72669c93a20e5881864e87511a27c9d8db5445995d19a19c2e8710d22445392f4340b15450d28c1125b8ae1171392cc6d8711123345193a4cc990bca2eac8b913d0cd2dd1d13327a5145d91d504574a88a32ca4746888520e23a66959172b082a49c98b2c22249a95123a5753d1b61246890d1762e4428e60915446d8a52b22e5250b710d2ec8f)
(br 157
(k 7 25 0x6086f1622e4a692f11e4fc9a853a4a0c1355412b64342f28693527aa885899a0ee18251c2c46a93e534575412fe4d49f9652be4bc618cd312b095b2a223c5c8a32742244bc4949f30c518b91522c424a3b99a34457cb342c04c982ab8b92d2216a28d110b335611523489f89d25645d3913517943533)
(k 8 26 0x998304a6959434689452b65bd5128e5b96721625c2c5071132161412c2434458de4c49cabe4d43d94f45c434db0d530c5bcc78c31463045691e28a22e379252d252ca1860a824c49c8a2aa20cda569996e095216539b609726637a9e1b661854a5e25ead85d91e1766889f85d9524ac0da8598222e668a696e2e621695a662663352510b4741528596b5045055d2720929571aa21d0d26257cb097628c4c8ad12542c9c92f19aa88a29173442c253853a1a6d84cd2b0c328c5c91d1ae23c979391a22dd075942ae50c608a945c45d5d0a949445c4f3522cab989f95d29a28d0b0c1286534ae8609572d23554528233492a5653c5152f0a923c45c859b616e4a84fa6616e68a8e4283782248e93915a53d171062641f88b3365b8a312e16e6d845c9d1ec4785b90e42c8384798656c6b84ea6a3453d)))))
(br 153
(br 143
(k 1 0 0x0)
(br 156
(k 1 0 0x0)
(br 163
(k 1 0 0x0)
(br 172
(k 1 0 0x0)
(br 160
(k 1 0 0x0)
(br 134
(br 133
(k 6 23 0x17c294971166dcd195f07e13cd72621ec508a32a208957c5d94e344958af9660de3b841cb1ace4c48e95f29a6dc958b314212f25cbd53c14a3c8b10f628c5e93e2be668db)
(k 8 28 0x344669632a22a44f8bd25614e9294605295e58c8989527c8e8bd0af2c4cb09f1dc27427ccb25c1946591d0ee608a28cb14a196588bd17255c4292535c2941bc852ec304d50db4c413e0a927c6ab2aa49812762925cc5d98126aaa8a79062e45bc9d88314e6a57913b1dcaf85889d09e22c3287714e6b811260a922e49d8770f2a68afa3a1510ee20ca915e2c42a48912f214a788eaae1aeae8d52863042f2548b14945e54d0e18b11464e8528b135c418b30d636d491511d428ccd0b297717727cdb95b23a2fea59432ae9794f1161dc53d4d2ec5f4a695f1b6aaac2176534aa82a4b1544d1063c9dae652cb295b2d22ba5386518753d2f0c160457d51155344304db12f50cbb84294f4752907519b4d52b2625b815e0c64196e284554bd09d3352f1221ec4bcb12c654507))
(k 2 3 0x1bc408db)))))))
(br 134
(br 133
(k 8 22 0x5f4bc2f44bc514852ec618b11493043056327c9591d18d28a4aca4a621615154f12f55c12a608de0ee224549aa18232c8ea521633045c8b32aa12d4bc608852ec65848b1a09510a36c528b9224224979aa4c4598cb5a40ee524c68cb2ed450b147421c32cbb0914b49d89516958c1f8a287512a3489b9456142945b1621226a832d2f11eab84a8ee1968e8ca1b632c5548928c214618969aa53428cc14aca70b905da4a23c278529729795f0f653c4a89f1862744944f8979315149598225e0792146f11eab84b86593e589ae0c10b0a7e658aaa5e5396f29e668a48b10a52f423cc114555c5c8a29422aa3a8a4ab223a948528319521d45892935c1469799631e9f8aa8c319a304458bd1ae284abafe2a23046695758c28c27eb294e5ccab8834ad07)
(br 162
(k 4 12 0x29a32c4f98327e5bc9287110a45c978c1)
(br 72
(k 6 19 0x8114627e8388f182254968619251b650c47ab21825e8a110a1626a8d10969624e89a8d52a5512d20de27c32caf19a97917)
(br 171
(k 6 18 0x2620954eca49252b25342c46d8a32bc428cb1aa276af82c4b70be5385890e0db4d4a1a9e26a479075442bd2f)
(br 102
(k 4 11 0x2cd2f56c8e8a124a2c451857a7615295917)
(k 8 25 0x4792503c92d27cb71754ec32ca320e2625395f0d50b59760a58425d95253d5b2c64acce8d724a41d3515b534594c100a316e3696254aa2292978c33122e4bc8db0ea8e9170214b7224af87b1662bc5c93b0f22744bca10ea16e5ad5112a41c6b82482844932659c63d3f4bcae8c32a20a72969794f2de60c4b427c1082d821104a926a5d897aba0922a47909a93a254a58891d4b729a12f554d509a93a838aa98220e3056311325eaf82ca354389612ed8d1820bb45d9b12a4d4838969ae3685549693a2f4db5a44bc5087b20e254b1962065c5310e284a7a5e54483896a861426194d15557c9a93a13a3683b8d720e5486b94e13a4b5630aa9ae2f4508cb10a6a4cd98d32e1b4b189f94eb58a786893e2245e8a10ee1643386d20e6d84f9132964bcb48cb1124b45898220e4bc438a12862146a86b952c19460b75a4508b13022545393729a5249d8979466443a8db47529))))))
(br 133
(k 7 20 0x2d614e408a28de53c2c46b9725e43552929a0a719a2f9961aaa8827a53a8a4a49f06f2822f5070c789f29a4083b8de53c1bc54962182b784f90a14e2cca316a1aa96a922fe4a4b7860a2e6d8958b12f22ec9b8b30f252c6d89f2de5042b4b91454a45e8cd2ea8f86a81acbd41c1d4968de13ea382717664451cd723c27cd1)
(br 71
(k 3 3 0x27a47c18cc3)
(br 155
(k 3 5 0xaf25257c6895b)
(br 149
(k 6 21 0x13e1bcbf94310e594428af02a4bd10a55c5aac25d99913d5244a857a0e22e6d94f0db47c41cb91460c112a1b4c894f2a26a9624b4204cd)
(br 109
(k 5 17 0x1e4a115e214ad9251171bc4bc5a56f2c4bf85a96953c544b902e4a112a2455b47c3985ca6a51c4389f)
(br 58
(k 6 27 0x14b097a5a634a3a9e182a4a522523c8589324ec9a9412ea494a19392ae2444a9791491291821625e93b13232d690d52446b85eaea2bd3d12f1625c9072b65448f8cd)
(k 8 40 0x176204379554bc6085a4c11524b87711616e4f80f90e65ca3a5225450ca70bb15c50c730b129253c0b751468a5e5d9470da6597f316286be8991454e4a0858ade244669752ae8b925053d2f0da296968a4b1a61429cc127227268a525d4518cd58415212f2a45ba8a10e29c810e225e1ac5796a15c3d85384930416e4bc4f952304990a71842d49c9620815a4494c11b417d1429c8a5a92a29411624889c8b2ad6ba85393b335174f40c653aa20548cd584a89029a81165494e3455b05893e2544c89109512d4a4a71295142d4ab94928a135390549495a4c68cb10a2844a95712229c9720e03d8ba2924094f45c9d86f28e30c25e254a72dc2728b8b7166c285aa6a5042a52909f2ec524bd0bb1e414e8b94517660a7a22e14155c489912c4a592f10a4ec5552d18414e4bca954429c9789756c519aa12945c5a4a39625d45195b2a25c82c52928a30d1f))))))))))))
(br 153
(br 107
(br 131
(k 6 18 0xc11454bd0d13a2b4444bd2964f451824cc12c49a8978b114a564ba9350c252c42886a565149e9252dc2f54713d4fc5a939)
(br 134
(k 8 30 0x294ab832821627ca90ce29ca52961764095f584a2897a76254459510ee15e2c53f14b5f4cb12f18c13a588712d25145786712a49892a6e12b2c45f53f0ba214d09450de1964749525e44cc10852e65c83c89797a2e4a8a22126252bea9e15212a9d92526e13c3f84d49f274ab85d2222765292f15e214538b928c12d6c47114e53427454b3a25e4a89488213b4a4c126a4c4658bb9a529624c4595326260cca93b29a20425e529131161b46097d57432c751694d5610a994f2e2978951264ec8088526253465129604505450a59491625143aac22e4809352f24c4a6aea29a3b8a696112f694ca9312fe4d4ba88528aaf8ba8b1474695112a211252cba91d1524b537161322958978b149422c9a9512fe4b45794f346162bb9672924bc255530b14ac2951155cb7)
(k 7 27 0x9e9350cb0cb4d4a68792868e8911824fc9c94925616e16e102518808b70a61a4369492fe5a93e1129d8a397655c304bd0a517417a499470fe35860b0613d2f5750b74d44fc9ba2610a2525e82dc9f29c608bb1244a46f15922685a2204a50b444bd11229c9c8a912a2529fa5e2b24bca49352262d42a4bd2e44754504b93f44c9d)))
(br 103
(br 130
(k 8 31 0x855351f12e2ec9f89b2ea27c369472ae4bc599110428d5444a189525e1aa5989591f2dc22283a1a10d4ac7111f4c49d0b71722ec598592b42a24f5111660ea5b8ad44c47c5b962256858a8a3a12f4448391d1c69c82b4852be5bc8f92f27a224328bb26a4fc5b8b11aa4ac3b8b30da38d2505052b29e544588db1162cca48592c625c9f8910ad4bc4f8bb23a8f8a0a7a4c41765c89d2f263cb79471b64fc4d92f1c6ab88e93142c5d4a88b32a64fc2c94913e2ec9aa1a20ea1841cd52b24bca3a4a27e41c5b977102274a094513f4345794f0f64bd5d0772924ac578e34e426c868772728995223e4745d85ba1a26c50c8395a20e92854a5e16e4bd411252cc2ec5b8a72f251c2c8db15a2f23ca221315a4448e21452055927238ccd)
(br 134
(k 8 29 0x4452f2149f8ae93a17f2743d91d2aa89842829242a225d8832e229ca29532764d41e52f23a554cd29e14f274a194d0f625c4593b252494a292f10625eaa84eccd2942d2959b626e5386d92b12e22cb9126474b711a16e4bca905492d1725b91111624c4684bcb72942a47908557c3b8a70e25442a55719c25e5b91d13e2ec9f888a6e598214b71661524c4b92a24dcd506a9573025151d25250c3b97114e5247188914a5344e84e87519a5cc3399f28a6452b10658c4f93f2541121249b8d54b466866a560ea4ad250cd1c42747b2c619a8e85da7e27cb104ea562566690b3065d4338751724bd07)
(br 159
(k 6 17 0x1663f88509b8b35fc9f14e1372cccd0b32e427c9306f50c1b6539162ba2b44488512627caf17f08b15cbb09b14327c6692e10242c77444a28a9)
(br 167
(k 5 20 0x26a354a2a3a54c4294330226e9689315e16e8f8948ee4c4ae9672ae5248392b)
(k 8 31 0x1aa12f2d4ac89b112264578a392d2761ec9c9664f44d51f1352444b8774449b90b2922ba668850992dc2143692f2ae4ac9a85a86642d5714dc959574b43c9490b9136ae897a6a2e26688944415a2b92251cdb09b89f2d4ba91d1aa1229a85c9292564dc4689b2de59897a1611336d2d1621126683ba729290709c8b5276264588f24f46d8cd22c5dd5328a16271850c2ec4f8892721764d84c95a5bc9493b4bc51d5f0ee534988a489c9b14d46aa3e0cd51d2b0a89b69b8604b18913725a4959b6214a3897a6a2946a88925255c66a5a09ba726d9352561e53d444256888b522c22d071624e851c4b8a715a4dc56c9e866a3e4dcb325219aa48264a496a2de9695d0b54a4ab89736c1aa599721b64bc4b8d528e47c5b90a1661e46a94a19a4f46d916888888b72524bc5689b41caa94520426e898a72ce574a393525655c838932922bca909b94747495)))))
(br 131
(k 8 24 0x5ea5e21a4943d82b52f04e5ec4a8912568f92911f4e4af11128c3388b11115e5394712b1dc2a68298f1814953f02785f4fc3f8cd18c554928c127216d4bc9b3164ac888de0a92b45795312f4344352907f029d6f414c38be2a61b82750d1465649e9052bc47cd510d2c425451a524952b17751c62d392dc2b2182888970ce1dc3788317cb784353f2222d45e8232eec592942c14e958c790d444bb854d2b17a8f8a312b2a650caa95e4e4c19410b74a42dd47136b1859d0d27a4d4083435294bd4f)
(br 133
(k 1 0 0x0)
(br 143
(br 128
(k 8 20 0x4b83d89319a5d46d8bb16a1fcaf96727432c4e94e0b12bd570ce13e2726da6e2ae25c4295313f32c6896f17a2d48e8cd4440972cc9a8659764dc9f2ae2545e92d1b62a46690226a2cc3394912a12e5e86f25655cd506d99a5245044ad454144f8668f2102688668688f2328b8a7619a554b394920a4ad5109d444514cb17a0a6afa514b3aa255cba9a92822c53511311d444b51350db28a62cad8a70198d24ac9d92a5249d1a22929ba7213e56436e9d9672929c8891022145e9aa19a2d4275354b44eca99051534d4505452a4b7)
(br 150
(k 1 1 0xb9)
(br 156
(k 6 21 0x11d0b92cc9b829cb90b74dc5bd730af4c4c7857af626e4f88514a53cdb1375244d56712a25e6a89b9521aa5952b2aa1b692945)
(k 8 24 0xbb8f252cbe91308529653865ade26a32cbd0ce1ec3b95719a4ac334359992d25bc19a4ea565642b25253d26a6a8a9a9660c564668960cd17d2f0cd4ec8996e12b29cb90cd132564979751726882453b0ee3342f85a93b19a4087f2266d8b4835aa225c448910ad1dc36ccd09d3445e95e8894515226a1aa0a72a49893b2b22cccb0a75342749127c122598bb18c2b4b909d1ec2bc9306a93a13e5d89310a4fd110a7494514db0b11dc4bc9d9251162e449853abe2769f8770f636cc10b310236ccd0af172304978951aa345570535314ac24ca930663ca88b30991522e5352f659c5dd491354ec55ccb07d1525bd2f0b3a8a5c4959573444ac5497b2ce3058b0b92925bc1e4cd1a2889251490a9544d52dd05058c6d94b09f1b692aa61b6568ccabe0893057f09f34458ccd1751322e51d0db0ad475694445495528a50537))))
(br 159
(k 5 12 0x3792d1b65a4a09512e24a4bb95915a0bb0b327c9d17a5642ed2916a33511)
(br 91
(br 151
(br 113
(k 5 14 0x1792925a545282152949712ee21a8e9472a22d4ac939)
(br 134
(k 8 28 0x5a5612921e4548c10275494b4c69710b11b46a8a51062545e8a10f230425a0bc6a9bb142b09525e44b45996f15294854a4a4f8b494e13a505450a9344254538a912913b65cb897914e5bc5a57717a61c9f29228409d2824ec9f2260943585d4b4b79255fc4b4b11291622c8a48b0a5aba84f8ea16127d4522409f554891062ccb88ce2d22869499b0c655ca58c6a9213aa78aeaa64d45a4cb8c10c604f83e44aee2a4b795306aaba2044b97353d2d08290a6885dca92d253c3c8712f267ca6aea2c2505451291529297628a176968952821768999a2ee4a43054924a4d46895716154c2753b0c125a4a4b694e3342ec831728882c2b49521f43a87f2e253c608951724451d)
(k 7 31 0x17c8985097a33457829c4eac251d2d12a2ca688890af1a236d532824e4a6955152179544969473860a35a4b993d25a5445a91d44ce399f04b264a094909d2e4a589699a4e4176b095e13aa98a92b29a84f96211229ca68af2aa54ca19494a44d48ea4a2e24e49e853a3a2b4a69651124946895512a2a45ea7626aa789aa0a1a25dc4e44e94e28e9495512a2a4928b3162b7945)))
(k 8 23 0x2ee535712a65a4334549571726da3a574c18c1196354a485fc9f1a25c4a48cd28a5d4ab9530ea0d5504a9a022ae344a99772863545c8c147444cbaa9e4b50d0334d12264f4a58579b63051d0bd574ac9832ce4c4a4ac213d4744055725259cac95d4ac2868094d51c36d391314944e49e98b28e5dcac9292ce5449284fa565a417c9e9820fe6689d29212b2fe2f95f1b6a6827cdb27a898bf8bba561822ec8e9311724a5131a286868849a5657c5dd6324a24acf98327251d6f09f2d24a4bf8bb0d6334c18b928e96833434553594344b5172524594db0b94340d6969121b69284f8b52f4344a52bd11))
(k 6 20 0xae4940de9294e32c2ed292ee53c1ed1d0cb2a50d1322b49c84e85f2ce22482866ca993e2b45289b2724ec5c87b0968f66689125c3384e8bb4a48e85994e2525ea222522d559))))))))
(br 128
(br 107
(k 5 16 0x1112ba59c55c9aa2622228c6194526a4a50d13252c6589d843a229f89da8e2269c9490cb16a8594f)
(br 103
(k 8 28 0x11e4d44298912625cada6e51c5d82dc6695516a9b89aa2653d431375ac2b55d0a922454d1f06da764593f0fe12936d4d0b09522b4b31292a61645a94d2ba55ca393b26a9c89c8334a11371b4408b733a1fcdb165584aa86d93b2643025442c8bb1029b8a72ae2dd350db5c436d5d03b08f4fc2c95d2ee29c5b95719a1a4b313f2244594744447c26e5b952a482253723e1024c94126a5245493d0854e4a1a5638c6644d436d1d2dc9d9692924fcb593d5144dc9d9531b65249491305b9454dd4327e18436a1a1662562ccb519a2a50b)
(k 8 31 0x2749a8a709644cb702049d1762cc4b97126a5b8bd2c64fc44a9a1b44885b99a1965894b09d24c274c30b71b644c5793f2962d2a689f1862249495a2923a858cb72ce53c4c8b151c10aa994d5fc29e51cb70e6544b194b1962ecd889729a634668a715e5244895712919a3445d8b1166244ab97526aa08c34e44a411d55ccd0ea2f49a86b10e51cb588ead253415e1350bc8f55c5889f04a53ca394d146264db1751fcc196713a10a50d2916b1572a466a1a4e456c5d49d26a3445684789d12628c2c90d3345ea221329e825c8f23e53c5d87f26a8996e1b448a6e04090a6d95727e4d42a4992ea5241c6a194d27e59ca5a6e21c8693d276a28b384ca3e1672dd572d629ac888f96228c4dd3933e29aa589aa1a4fc9e9434ac514a99710d652c2a44c8b317a4ac949672724442653d04f96ea394b14653c4a48f95e0a29d88893b44d370b730c9f96a16232d0b)))
(br 136
(br 103
(br 139
(k 8 24 0x55452c9b8fe1b49586b19a4f45953f1121375944e4b95644dc1653924456563066a7e4d45ba1a0da2756914b2b225ecc92b3064e4b1b1a1992e4d08cd26a184aa8912722244eaba2b29d85c8b2ac22945d9630823355709b8da12b27497b326245c5691691145a58515557452caa963302134988b2ae25749d84cb421842b49f9752742496a13aab8274993342653d1371642ba4ecb68992964e97530a58c9b8594e41fcb48b4a6e55c4dcb74356f01dd3944c598b512f2765d5690b52e452c6b0494f42e4410d4a2636897aae6a8308b521a6142d9612da4f45ed372d26042488995526e9c93f13d27ecd8c68da2aa5646189f17620d634a426c9e86693d30c9d97f16627d47)
(br 69
(k 5 16 0x51c1765a5472b24389f99a9593b0f623c4ed3d13e1aa9a85c9b64a43350d)
(br 109
(k 8 30 0x2643691d2f6c28d6ac2172408ab8b226e9a95d05549296130a65c359313725ca6e604ae8970b5624d093d19a1857109faee6043399b0c7a6e1d4b39770ce66cc19515ec4192b137262ab85ca3acc8958ab94ecf82e5996345844e4aba6eac8c08cd16a214509613424acac9932ba4e4b398d2a22ba2d50b5a427e9b8adac6948aaa1a1692aa5641e8ac97255cad90b06d474565632521240d2c2a7243415eab8b207b2d42d93e9b886aeab785984c9552729f89b8522725084e95e26eab98915b564911572ce3f88983493a5dc4a481081264274b90a71644f89cb4a5646146d0cd42c4a44c8b92cc2ae9c94324a575991572aa9b84c8af13e26eb498527a352aa8550ad23c264b324a174c482bc6d16a5c85aa72b88bd999286172a58ddade544d2a3a0b927e555712d2474a884ea729a850d554352f)
(k 8 25 0xb092904297613cb389915a2945aa6e4e4ac8b392f1421aa8984e4479325a84494a51c1b5291372b53f09487b21c9d95e26e264b08890af4a45da7a10e584349890ba184b495912f3548589104393911e5a8ad1b51744885387d13c308af13a9f848a7a06923c4093113d354a389ea9610e2789d0f62dc5453525e9b84385aa7a20caa89d226949660af4fc5d9375bc17210a2eca14fc25e5d9632d65d46a93f15e284ad89fab29b8b4a860fe5293b0bb55c29c528b312408530c9f59c4d48315106d5a4ab8490aa24cb38a72aa2945d0b92b29584286d1850d05ca6e4fc498a70c259caa8a5256358165390a5434a3935132584cd))))
(br 107
(k 7 23 0xb4947095ad22850b0ca4d4893325e89ea2e1fc5a93909ba5e42c8694e14e4c88b9161165c8438991dc66c3b88b0bd42c8ba2616e26e9e89f0d22645c8a724c1d40a4a50821ac328b915a45c4b96714e21621c9f1262242c8af0fe31a2d46d11744c2253521a9488693516a214a3)
(br 133
(k 1 0 0x0)
(br 139
(k 8 25 0x1bc2445642dcc129c2449313a1594bc3705d8b20e4af0911253d33a1370925653d0771cc5d9352c243436c811391826a82c9263f89bb3226e368b516f1a44dd691130aea7a4e89e89d21a2845eb122de5a89eb3e1764bd590d2214369992d224c9f0a9a7216a5854b0b7a6e26e978b19b616a2b45e89d13e4e54b05aa969a8428deaa99b1632ce614979772b2296b98c0ac22aab499d2da2f58d10d15a5ccc292f4fc32d470ae87259cb093f2a624c5095928e5b4c08688522242c9851762f53d07f1765a45bd8d2da24c4392f27e4f454d9b13751c6d044c3a8feaa9a92b254ca393f1554f4b48b71131b4b28b51b660a5216e1715653d2ae5ec4fd691a24d4368b5264161182a593726a51d290bb0dc4384d5392bc26e94a7e124ab972040ab22625393721d7f)
(k 8 26 0x5d8ad1825c49a821cbb4344e91d2561392eccd14e14e5984349d27c4f5130bb2262744f96125659c668b31a2bf84e9350da494428b52ae6d8a18a19371a2949571530929e85d8ad1462d49e986129435a10bb1a42ec9d0895d45c841a72252a88949392da6d8990ad27a53852d5567c226949662aa17a344b486904f4a45c9762aa4e9670b50da9e84ea721325980d2b685727421cbb2a2264488b527c4f4a71292a21fcb89b65785dd691395b45ca6a0bb30c2ec8713a1a2ab894b3e1122589916629d4705dab650c4a4b79534f53f04a4b564c2dcd117a4342d54b0da5c448853aae4fcbfa760d10695a4bb4752f)))))
(br 158
(k 5 24 0x12f2a46789314e1ec9c8d10e22c4378750fe2de4e85b93e0e25e93f12f17a48a2e23c29458a4a50c578a3)
(br 163
(k 7 36 0x15702dcab965474438c14e44099105ba6ea586895528a6d8b7ad60fe60c60a9e2244e82c49897f28a55caa9892d6256c6949474d5196048ad6589910b99aaab8cb10a594409451c62746f02d6b193b1755bd1d09e24c2dc718ca21c9a99f14a1aaaa8bab2257464553296589651122044e94527c2968e95d19e514a49911693552909c96eb389cab22ae92a2e2964793f0a5a2e4c45e9912924acd729a50c5192f)
(br 113
(k 7 33 0x55c21cbb13e9796312225c27c15359cc08672625cc8735e24cb589b027a5ea799f085564bdb0615706ea796213b4bc1ccd55bc2dc6f0871aa94820cb71624b813a3f96521c6b0359aa2dcc796311625c4992b13e2742dc4f33d1706aa2e2cc4fa1605d2b26aa7e04f27c679392564fd4b0b725213e5d8912724fc8f04f96e53c4b94b26a5ec9f8a72ae10eac8912e258c498b125657858a9a0af0b795e4fa1a5185b8bb50c5951d)
(br 168
(k 7 28 0x12f2722ec4b94d13e5c4b198b2de574c288913a8994514e59c6a8d726e067537182214a1a1a5b9771860a933c578d128a23c4e9a91132e4b4a76264a493925e535570cb42c4bcb509aaae2dd1f060a1a44c2dd2f4a41ae86a961374ad25)
(br 142
(br 133
(k 5 15 0x2c4ba95309f5ac4994d11e21c2c46086f35c45ccd0a74ac688609b61aa678a3)
(k 8 26 0x949555ec4bd433162ee9a86a836d2f2dcb9881584b58a7a7613553d6315b52c25d6f0b715526a5c4cf29e534b58812962ec3fa6e23e5c49a9a21aaab85d97a35c52c5842b4db4bc2dc6aa7260c379350a48ad0e25046f2722d4a288505d2844584582d46d1aa22c3b9390972a422ca72c429c8508b1ac2cc5390e2845c96e152304cb0651a21dc4d84130644c29cad1964081b460a5e60cc4941272284439b60fe514368970b74bca98a291627ccf4a42961826da5232c930d525e36c354b32c654c66aae1711725b977302614399690d53429a86b2aa296a48abaa618f52498a6e0a74bc4f9021026689313731a6d8ab88526a204658c130a554a9aca12f5254508504292e514a48d50ad1bcaaa5e0b73ae9793e33c6d84bc972825489794e25e1bc548a71b66085b99629eb185a91624d2947d171492c236cb58a59aa958a3))
(br 133
(k 8 23 0x1aa2945388b12f494a589308527c294958c214a6b8d10d72f43d8a48bb142344cb0b92cc21c17a3591e24c9f8214bb1264f89794e1263d92b1661592ce29c9899e44c4986b27652c4b883354a904b9aa17627ca907535cb10979762cc478978ba1d49593b36a112b3854a2622eac8b08d509265c348892964ac2e9621252253703a9969f92225212f2ecd7166204428c30d22245c86f19e4e83785e8c335c4bc9f0912045051311714c2253709f4fc4786b9264acc10c119666853829a5e6d8a3)
(br 72
(k 4 11 0xcb24a4dca784e9ae11e619431822046a893)
(br 103
(k 8 27 0x1b60db145594aaaae5b88f1574dc5853510e4fc8982752b27e4d4aa88750c948205690529521525b9b1125184554b28cd2eab4842a522fe4e9760852e4589b60a923cb304e8da21c24b369788b9492ae594b48615c42dc25c4e8a5094ad25b8491524952f28a4ed5b12f1b644cb492913a2cc23cbb1624f8478b91623d8b29592deb18134b925256c4589f1861a44985910a29c308b7166154339550921120895d4a4821caba5e45c599631294dc498da2ae4bc4788712622c372ec55d550d25482a4438b71160c42e94f2ce094898550c25d8ab8825281b4b91fc0da5c89727627c248ea10a508584b12b20da978b310e4185bd5926e4c4b48854acd5)
(br 149
(k 1 0 0x0)
(br 157
(k 4 9 0x4dc326aa857b0629c608d54bca1963)
(br 171
(k 4 13 0xa49715ecb689716621c9b8d726250c9f96b)
(br 162
(k 1 0 0x0)
(br 183
(k 7 21 0x891525b8c117535c6a9372261820d72ce5cca1b1a13f2865dd8d1621b45b33e2925dd554bc2ce5db020a99674bcac98133ac6af62aaa785b9b616e5eca5981197354a79890da9b82ec6d66c4bc4bcb68cb31653d552865183d8d758c2146aa2694925)
(br 87
(k 7 21 0xd71b659c498b113e45d93013a2c46daaa195934bcb733a58410aaaa964fc1fc274b7296214bb04a49a8712dd2f1b624c6d0b49376c4ceae258c5dc13cb7186bf808727c9d4bcb097b10624c9a98127e32ca301d4b72aa2a6658614bc2c8b48e22c2c689b90a6142847f17224d750439375ed25)
(k 8 26 0x19629e5045c5992aa4dc6354b149304b706d4fc5ca5e29e036a9e5a4aab1a0b6c99765ccad9972ce0fe6d8aa8a533ea482f6354aea5e62c6d949126a797333e0d52143697706d3054b26a8b85db360da304d714b32c2b21b4429732b659ca497623d3f02dd554bd3716b16114a4f8d719630c5395b11e4dcbd8db58d2901865b89e18d2f16624c1fc9f2960fec1868ace32cbb96312f4fc5396b5fc1122c2564ae866164c296b26e2cc9fa5e2e41fcd52ce4c57515b011ebdb1a524bf89f1b713c4b97666c5399f0d1554a5a5ea1853d5531a5ec4796314e4fc10636d5530629ccd93f2f6979461594bd25)))))))))))))))))))))⟩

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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.H4 := by
  intro c p hlo hhi hc hr hb hs h3 h16
  have h1 : 111 ≤ p := hlo
  have h2 : p ≤ 111 := hhi
  have hp : p = 110 + 1 := by omega
  subst hp
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl
  · exact one_case (by decide) closedAll.1 (fact_or (fact_or (redAt hr) (redAt (p := 112) (hq (113, 0) (by decide)))) (redAt (p := 135) (hq (136, 0) (by decide)))) (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt hb) (blueAt (p := 118) (hq (119, 1) (by decide)))) (blueAt (p := 116) (hq (117, 1) (by decide)))) (blueAt (p := 133) (hq (134, 1) (by decide)))) (blueAt (p := 139) (hq (140, 1) (by decide)))) (blueAt (p := 136) (hq (137, 1) (by decide)))) (blueAt (p := 142) (hq (143, 1) (by decide)))) hs h3 h16
  · exact one_case (by decide) closedAll.2.1 (fact_or (fact_or (redAt hr) (redAt (p := 112) (hq (113, 0) (by decide)))) (redAt (p := 117) (hq (118, 0) (by decide)))) (fact_or (fact_or (fact_or (blueAt hb) (blueAt (p := 118) (hq (119, 1) (by decide)))) (blueAt (p := 116) (hq (117, 1) (by decide)))) (blueAt (p := 135) (hq (136, 1) (by decide)))) hs h3 h16
  · exact one_case (by decide) closedAll.2.2.1 (fact_or (fact_or (redAt hr) (redAt (p := 112) (hq (113, 0) (by decide)))) (redAt (p := 129) (hq (130, 0) (by decide)))) (fact_or (fact_or (fact_or (fact_or (blueAt hb) (blueAt (p := 118) (hq (119, 1) (by decide)))) (blueAt (p := 116) (hq (117, 1) (by decide)))) (blueAt (p := 135) (hq (136, 1) (by decide)))) (blueAt (p := 117) (hq (118, 1) (by decide)))) hs h3 h16
  · exact one_case (by decide) closedAll.2.2.2.1 (fact_or (fact_or (redAt hr) (redAt (p := 112) (hq (113, 0) (by decide)))) (redAt (p := 132) (hq (133, 0) (by decide)))) (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt hb) (blueAt (p := 118) (hq (119, 1) (by decide)))) (blueAt (p := 116) (hq (117, 1) (by decide)))) (blueAt (p := 135) (hq (136, 1) (by decide)))) (blueAt (p := 117) (hq (118, 1) (by decide)))) (blueAt (p := 129) (hq (130, 1) (by decide)))) hs h3 h16
  · exact one_case (by decide) closedAll.2.2.2.2 (fact_or (fact_or (redAt hr) (redAt (p := 112) (hq (113, 0) (by decide)))) (redAt (p := 105) (hq (106, 0) (by decide)))) (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt hb) (blueAt (p := 118) (hq (119, 1) (by decide)))) (blueAt (p := 116) (hq (117, 1) (by decide)))) (blueAt (p := 135) (hq (136, 1) (by decide)))) (blueAt (p := 117) (hq (118, 1) (by decide)))) (blueAt (p := 129) (hq (130, 1) (by decide)))) (blueAt (p := 132) (hq (133, 1) (by decide)))) hs h3 h16

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H4

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.H4 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H4.result
